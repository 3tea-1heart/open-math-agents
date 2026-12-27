import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1
-- Credit: @MonMothma1ABY

/-!
## A two-sum estimate on the horizontal segment at height 3000175332800

The first part adapts published Riemann–Siegel and Euler–Maclaurin lemmas to the
pinned toolchain. Source revisions, author notices and license are included.
The proof specific to this step starts in namespace Height402.

Shift both contours to 691008.5. The quadratic phase on this line gives a
Gaussian majorant for all real parts in the problem, after multiplying the
mirror contour by D = (T/(2π))^(1/2-Re z). Each integral then costs at most
0.012. A first-order Stirling estimate for the complex Gamma function bounds
the coefficient by 2 D and its error by 10^(-8) D. The dual sum has norm at
most 691008 / D. Thus the total error is at most

    0.012 + 2 * 0.012 + 691008 * 10^(-8) < 0.05.

The imaginary parts of the two finite sums give the stated damped sine sums.
-/


-- Source: https://github.com/smmercuri/zeta/tree/4704234df2d97563936adcaf0b89e2f8955389f9/Zeta
-- Analytic source author: Salvatore Mercuri, see the individual copyright notices.
-- Selected analytic lemmas adapted for 4.33.1. The critical-line specialization is omitted.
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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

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

-- Source: https://github.com/smmercuri/PrimeNumberTheoremAnd/tree/16a8986210e61636b13d58cec400e8c467441b70/PrimeNumberTheoremAnd
-- The rectangular contour and simple pole lemmas below are adapted from
-- Rectangle, ResidueCalcOnRectangles and ZetaBounds, under the Apache license above.
-- Documentation metadata and unrelated results are omitted.
lemma atan_upper_oma {v : ℝ} (hv : 0 ≤ v) : Real.arctan v ≤ v := by
  rcases hv.eq_or_lt with h|h
  · simp [← h]
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1/(1+x^2))
    h Real.continuous_arctan.continuousOn (fun u _ => Real.hasDerivAt_arctan u)
  rw [Real.arctan_zero,sub_zero,sub_zero] at he
  have a : Real.arctan v / v ≤ 1 := by
    rw [← he,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg s]
  exact (div_le_one h).mp a

-- Rectangle
section
open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

lemma symm_re : Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]

end Rectangle

def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

def Square (p : ℂ) (c : ℝ) : Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)

lemma Square_apply (p : ℂ) (cpos : c > 0) :
    Square p c = Icc (-c + p.re) (c + p.re) ×ℂ Icc (-c + p.im) (c + p.im) := by
  rw [Square, Rectangle, uIcc_of_le (by simp; linarith), uIcc_of_le (by simp; linarith)]
  simp

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

lemma segment_reProdIm_segment_eq_convexHull (z w : ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto

lemma rectangle_in_convex {U : Set ℂ} (U_convex : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hzw : (z.re + w.im * I) ∈ U) (hwz : (w.re + z.im * I) ∈ U) :
    Rectangle z w ⊆ U := by
  rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

lemma square_neg (p : ℂ) (c : ℝ) : Square p (-c) = Square p c := by
  simpa [Square] using! Rectangle.symm

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma left_mem_rect (z w : ℂ) : z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩

lemma right_mem_rect (z w : ℂ) : w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩

lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (x₀_le_x₁ : x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith

lemma RectSubRect' {z₀ z₁ z₂ z₃ : ℂ} (x₀_le_x₁ : z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

lemma rectangle_disjoint_singleton {z w p : ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by apply RectSubRect' <;> tauto, rectangle_disjoint_singleton hp⟩

lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by apply RectSubRect' <;> tauto),
    rectangleBorder_disjoint_singleton hp⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangle_left_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_left_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

theorem Complex.nhds_hasBasis_square (p : ℂ) : (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _

lemma square_mem_nhds (p : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos

lemma square_subset_square {p : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith

lemma SmallSquareInRectangle {z w p : ℂ} (pInRectInterior : Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε
end

-- ResidueCalcOnRectangles
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _

lemma VIntegral_symm :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, integral_symm y₁ y₂, smul_neg, neg_neg]

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))

noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))

noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]

lemma DiffVertRect_eq_UpperLowerUs {σ σ' T : ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel

abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

theorem rectangleIntegral_symm (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]

theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁ : ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₀ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₀ * I) := by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₁ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₁ * I) := by
    simpa [add_comm] using h₂
  rw [← h₁', ← h₂']
  have hcomm₁ :
      ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₀ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₁ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁, hcomm₂]
  abel

lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁ : ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)

lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁ : ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module

lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p : ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈

lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p : ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo

lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w = RectangleIntegral' f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral', h]

theorem ResidueTheoremAtOrigin_aux1c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux1c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (-1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)

theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq
end

-- ZetaBounds
section
open Complex Topology Filter Interval Set Asymptotics
theorem ResidueOfTendsTo {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by

  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs

  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)

  obtain ⟨g, hg_holo, hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖

  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
end

-- Adapted from Zeta/Analysis/SpecialFunctions/Gaussian.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory Real

open scoped Nat

namespace Real

theorem exp_neg_pi_mul_sq_add_mul_abs_le (b w : ℝ) :
    exp (-(π * w ^ 2) + b * |w|)
      ≤ exp (b ^ 2 / (4 * π)) *
        (exp (-π * (w - b / (2 * π)) ^ 2) + exp (-π * (w + b / (2 * π)) ^ 2)) := by
  have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
  rcases abs_cases w with ⟨hw, -⟩ | ⟨hw, -⟩
  · have key : -(π * w ^ 2) + b * |w| = b ^ 2 / (4 * π) + -π * (w - b / (2 * π)) ^ 2 := by
      rw [hw]; field_simp; ring
    rw [key, exp_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le
  · have key : -(π * w ^ 2) + b * |w| = b ^ 2 / (4 * π) + -π * (w + b / (2 * π)) ^ 2 := by
      rw [hw]; field_simp; ring
    rw [key, exp_add]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (exp_pos _).le

end Real

private theorem integrable_exp_neg_pi_mul_sub_sq (c : ℝ) :
    Integrable fun w : ℝ ↦ exp (-π * (w - c) ^ 2) :=
  (integrable_exp_neg_mul_sq pi_pos).comp_sub_right c

private theorem integrable_exp_neg_pi_mul_add_sq (c : ℝ) :
    Integrable fun w : ℝ ↦ exp (-π * (w + c) ^ 2) := by
  simpa [sub_neg_eq_add] using integrable_exp_neg_pi_mul_sub_sq (-c)

private theorem integral_exp_neg_pi_mul_sub_sq (c : ℝ) :
    ∫ w : ℝ, exp (-π * (w - c) ^ 2) = 1 := by
  rw [show (∫ w : ℝ, exp (-π * (w - c) ^ 2))
      = ∫ w : ℝ, (fun u : ℝ ↦ exp (-π * u ^ 2)) (w - c) from rfl,
    integral_sub_right_eq_self (fun u : ℝ ↦ exp (-π * u ^ 2)) c, integral_gaussian,
    div_self pi_ne_zero, sqrt_one]

private theorem integral_exp_neg_pi_mul_add_sq (c : ℝ) :
    ∫ w : ℝ, exp (-π * (w + c) ^ 2) = 1 := by
  simpa [sub_neg_eq_add] using integral_exp_neg_pi_mul_sub_sq (-c)

private theorem integrable_majorant (b : ℝ) :
    Integrable fun w : ℝ ↦ exp (b ^ 2 / (4 * π)) *
      (exp (-π * (w - b / (2 * π)) ^ 2) + exp (-π * (w + b / (2 * π)) ^ 2)) :=
  ((integrable_exp_neg_pi_mul_sub_sq _).add (integrable_exp_neg_pi_mul_add_sq _)).const_mul _

theorem integrable_exp_neg_pi_mul_sq_add_mul_abs (b : ℝ) :
    Integrable fun w : ℝ ↦ exp (-(π * w ^ 2) + b * |w|) := by
  refine (integrable_majorant b).mono' (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_neg_pi_mul_sq_add_mul_abs_le b w

theorem integral_exp_neg_pi_mul_sq_add_mul_abs_le (b : ℝ) :
    ∫ w : ℝ, exp (-(π * w ^ 2) + b * |w|) ≤ 2 * exp (b ^ 2 / (4 * π)) := by
  calc ∫ w : ℝ, exp (-(π * w ^ 2) + b * |w|)
      ≤ ∫ w : ℝ, exp (b ^ 2 / (4 * π)) *
          (exp (-π * (w - b / (2 * π)) ^ 2) + exp (-π * (w + b / (2 * π)) ^ 2)) :=
        integral_mono (integrable_exp_neg_pi_mul_sq_add_mul_abs b) (integrable_majorant b)
          (exp_neg_pi_mul_sq_add_mul_abs_le b)
    _ = 2 * exp (b ^ 2 / (4 * π)) := by
        rw [integral_const_mul, integral_add (integrable_exp_neg_pi_mul_sub_sq _)
          (integrable_exp_neg_pi_mul_add_sq _), integral_exp_neg_pi_mul_sub_sq,
          integral_exp_neg_pi_mul_add_sq]
        ring

theorem integrable_rpow_abs_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {q : ℝ} (hq : -1 < q) :
    Integrable fun w : ℝ ↦ |w| ^ q * exp (-b * w ^ 2) := by
  have hIoi : IntegrableOn (fun w : ℝ ↦ |w| ^ q * exp (-b * w ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hq).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIio : IntegrableOn (fun w : ℝ ↦ |w| ^ q * exp (-b * w ^ 2)) (Set.Iio 0) := by
    simpa using hIoi.comp_neg
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

theorem integrable_rpow_abs_mul_exp_neg_pi_mul_sq_add_mul_abs {q : ℝ} (hq : -1 < q) (b : ℝ) :
    Integrable fun w : ℝ ↦ |w| ^ q * exp (-(π * w ^ 2) + b * |w|) := by
  have hmaj : Integrable fun w : ℝ ↦ exp (b ^ 2 / (2 * π)) * (|w| ^ q * exp (-(π / 2) * w ^ 2)) :=
    (integrable_rpow_abs_mul_exp_neg_mul_sq (by positivity) hq).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun w : ℝ ↦ |w| ^ q * exp (-(π * w ^ 2) + b * |w|)) volume := by
    have h1 := (integrable_rpow_abs_mul_exp_neg_mul_sq pi_pos hq).aestronglyMeasurable
    have h2 : Continuous fun w : ℝ ↦ exp (b * |w|) := by fun_prop
    refine (h1.mul h2.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← exp_add, show -π * w ^ 2 + b * |w| = -(π * w ^ 2) + b * |w| by ring]
  refine hmaj.mono' hmeas (Filter.Eventually.of_forall fun w ↦ ?_)

  have hkey : -(π * w ^ 2) + b * |w| ≤ b ^ 2 / (2 * π) + -(π / 2) * w ^ 2 := by
    rw [← sub_nonneg, ← sq_abs w,
      show b ^ 2 / (2 * π) + -(π / 2) * |w| ^ 2 - (-(π * |w| ^ 2) + b * |w|)
        = (π * |w| - b) ^ 2 / (2 * π) by field_simp; ring]
    positivity
  rw [norm_of_nonneg (by positivity)]
  calc |w| ^ q * exp (-(π * w ^ 2) + b * |w|)
      ≤ |w| ^ q * exp (b ^ 2 / (2 * π) + -(π / 2) * w ^ 2) := by gcongr
    _ = exp (b ^ 2 / (2 * π)) * (|w| ^ q * exp (-(π / 2) * w ^ 2)) := by
        rw [exp_add]; ring

section Moments

variable {b : ℝ}

theorem integrableOn_pow_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun w : ℝ ↦ w ^ n * exp (-b * w ^ 2)) (Set.Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_sq hb
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))

theorem integrable_abs_pow_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    Integrable fun w : ℝ ↦ |w| ^ n * exp (-b * w ^ 2) := by
  simpa using integrable_rpow_abs_mul_exp_neg_mul_sq hb
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))

theorem integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs (hb : 0 < b) (c : ℝ) (n : ℕ) :
    Integrable fun w : ℝ ↦ |w| ^ n * exp (-b * w ^ 2 + c * |w|) := by
  have hmaj : Integrable fun w : ℝ ↦ exp (c ^ 2 / (2 * b)) * (|w| ^ n * exp (-(b / 2) * w ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq (by positivity) n).const_mul _
  refine hmaj.mono' (by fun_prop) (.of_forall fun w ↦ ?_)

  have hkey : -b * w ^ 2 + c * |w| ≤ c ^ 2 / (2 * b) + -(b / 2) * w ^ 2 := by
    rw [← sub_nonneg, ← sq_abs w,
      show c ^ 2 / (2 * b) + -(b / 2) * |w| ^ 2 - (-b * |w| ^ 2 + c * |w|)
        = (b * |w| - c) ^ 2 / (2 * b) by field_simp; ring]
    positivity
  rw [norm_of_nonneg (by positivity)]
  calc |w| ^ n * exp (-b * w ^ 2 + c * |w|)
      ≤ |w| ^ n * exp (c ^ 2 / (2 * b) + -(b / 2) * w ^ 2) := by gcongr
    _ = exp (c ^ 2 / (2 * b)) * (|w| ^ n * exp (-(b / 2) * w ^ 2)) := by rw [exp_add]; ring

theorem integrable_pow_add_mul_abs_mul_exp_neg_mul_sq_add_mul_abs (hb : 0 < b) {A β : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (c : ℝ) (n : ℕ) :
    Integrable fun w : ℝ ↦ (A + β * |w|) ^ n * exp (-b * w ^ 2 + c * |w|) := by
  have h0 : Integrable fun w : ℝ ↦ exp (-b * w ^ 2 + c * |w|) := by
    simpa using integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs hb c 0
  have hn : Integrable fun w : ℝ ↦ |w| ^ n * exp (-b * w ^ 2 + c * |w|) :=
    integrable_abs_pow_mul_exp_neg_mul_sq_add_mul_abs hb c n
  have hmaj : Integrable fun w : ℝ ↦ 2 ^ (n - 1) * (A ^ n * exp (-b * w ^ 2 + c * |w|)
      + β ^ n * (|w| ^ n * exp (-b * w ^ 2 + c * |w|))) :=
    ((h0.const_mul (A ^ n)).add (hn.const_mul (β ^ n))).const_mul _
  refine hmaj.mono' (by fun_prop) (.of_forall fun w ↦ ?_)
  rw [norm_of_nonneg (by positivity)]
  calc (A + β * |w|) ^ n * exp (-b * w ^ 2 + c * |w|)
      ≤ 2 ^ (n - 1) * (A ^ n + (β * |w|) ^ n) * exp (-b * w ^ 2 + c * |w|) := by
        gcongr
        exact add_pow_le hA (by positivity) n
    _ = 2 ^ (n - 1) * (A ^ n * exp (-b * w ^ 2 + c * |w|)
          + β ^ n * (|w| ^ n * exp (-b * w ^ 2 + c * |w|))) := by rw [mul_pow]; ring

private theorem tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero (hb : 0 < b) (n : ℕ) :
    Filter.Tendsto (fun w : ℝ ↦ w ^ n * exp (-b * w ^ 2)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : ℝ ↦ exp (-(1 / 2) * x)) Filter.atTop (nhds 0) := by
    have h : Filter.Tendsto (fun x : ℝ ↦ -(1 / 2) * x) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)
    exact tendsto_exp_atBot.comp h
  refine ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb
    ((n : ℝ))).isBigO.trans_tendsto hexp).congr fun x ↦ ?_
  rw [rpow_natCast]

theorem integral_Ioi_mul_exp_neg_mul_sq (hb : 0 < b) (c : ℝ) :
    ∫ w in Set.Ioi c, w * exp (-b * w ^ 2) = exp (-b * c ^ 2) / (2 * b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w : ℝ ↦ -exp (-b * w ^ 2))
      (2 * b * (w * exp (-b * w ^ 2))) w := by
    intro w
    have h2 : HasDerivAt (fun w : ℝ ↦ exp (-b * w ^ 2))
        (exp (-b * w ^ 2) * (-b * (2 * w))) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (-b)).exp
    rw [show 2 * b * (w * exp (-b * w ^ 2)) = -(exp (-b * w ^ 2) * (-b * (2 * w))) by ring]
    exact h2.neg
  have hlim : Filter.Tendsto (fun w : ℝ ↦ -exp (-b * w ^ 2)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb 0).neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := c)
    (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x)
    ((integrable_mul_exp_neg_mul_sq hb).const_mul (2 * b)).integrableOn hlim
  rw [integral_const_mul, zero_sub, neg_neg] at key
  rw [eq_div_iff (by positivity : (2 : ℝ) * b ≠ 0)]
  linear_combination key

theorem integral_Ioi_pow_add_two_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    ∫ w in Set.Ioi (0 : ℝ), w ^ (n + 2) * exp (-b * w ^ 2)
      = ((n : ℝ) + 1) / (2 * b) * ∫ w in Set.Ioi (0 : ℝ), w ^ n * exp (-b * w ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w : ℝ ↦ -(w ^ (n + 1) * exp (-b * w ^ 2)))
      (2 * b * (w ^ (n + 2) * exp (-b * w ^ 2))
        - ((n : ℝ) + 1) * (w ^ n * exp (-b * w ^ 2))) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ (n + 1)) (((n : ℝ) + 1) * w ^ n) w := by
      simpa using hasDerivAt_pow (n + 1) w
    have h2 : HasDerivAt (fun w : ℝ ↦ exp (-b * w ^ 2))
        (exp (-b * w ^ 2) * (-b * (2 * w))) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (-b)).exp
    rw [show 2 * b * (w ^ (n + 2) * exp (-b * w ^ 2))
        - ((n : ℝ) + 1) * (w ^ n * exp (-b * w ^ 2))
        = -(((n : ℝ) + 1) * w ^ n * exp (-b * w ^ 2)
          + w ^ (n + 1) * (exp (-b * w ^ 2) * (-b * (2 * w)))) by ring]
    exact (h1.mul h2).neg
  have hint : IntegrableOn (fun w : ℝ ↦ 2 * b * (w ^ (n + 2) * exp (-b * w ^ 2))
      - ((n : ℝ) + 1) * (w ^ n * exp (-b * w ^ 2))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_mul_sq hb (n + 2)).const_mul _).sub
      ((integrableOn_pow_mul_exp_neg_mul_sq hb n).const_mul _)
  have hlim : Filter.Tendsto (fun w : ℝ ↦ -(w ^ (n + 1) * exp (-b * w ^ 2)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb (n + 1)).neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x) hint hlim
  rw [integral_sub ((integrableOn_pow_mul_exp_neg_mul_sq hb (n + 2)).const_mul _)
    ((integrableOn_pow_mul_exp_neg_mul_sq hb n).const_mul _), integral_const_mul,
    integral_const_mul] at key
  rw [show -((0 : ℝ) ^ (n + 1) * exp (-b * (0 : ℝ) ^ 2)) = 0 by simp, sub_zero] at key
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (2 : ℝ) * b ≠ 0)]
  linear_combination key

private theorem integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul (n : ℕ) :
    ∫ w : ℝ, |w| ^ n * exp (-b * w ^ 2)
      = 2 * ∫ w in Set.Ioi (0 : ℝ), w ^ n * exp (-b * w ^ 2) := by
  have h := integral_comp_abs (f := fun u : ℝ ↦ u ^ n * exp (-b * u ^ 2))
  simp only [sq_abs] at h
  exact h

theorem integral_abs_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, |w| * exp (-b * w ^ 2) = 1 / b := by
  have h := integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul (b := b) 1
  simp only [pow_one] at h
  rw [h, integral_Ioi_mul_exp_neg_mul_sq hb 0, show -b * (0 : ℝ) ^ 2 = 0 by ring, Real.exp_zero]
  field_simp

theorem integral_abs_pow_add_two_mul_exp_neg_mul_sq (hb : 0 < b) (n : ℕ) :
    ∫ w : ℝ, |w| ^ (n + 2) * exp (-b * w ^ 2)
      = ((n : ℝ) + 1) / (2 * b) * ∫ w : ℝ, |w| ^ n * exp (-b * w ^ 2) := by
  rw [integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul,
    integral_abs_pow_mul_exp_neg_mul_sq_eq_two_mul,
    integral_Ioi_pow_add_two_mul_exp_neg_mul_sq hb n]
  ring

theorem integral_abs_pow_even_mul_exp_neg_mul_sq (hb : 0 < b) (m : ℕ) :
    ∫ w : ℝ, |w| ^ (2 * m) * exp (-b * w ^ 2)
      = (2 * m)! / (4 ^ m * m !) * (√(π / b) / b ^ m) := by
  induction m with
  | zero => simpa using integral_gaussian b
  | succ m ih =>
      have hb0 : b ≠ 0 := hb.ne'
      have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have hfac : ((2 * m + 2)! : ℝ) = ((2 : ℝ) * m + 2) * (2 * m + 1) * (2 * m)! := by
        rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_abs_pow_add_two_mul_exp_neg_mul_sq hb,
        ih, hfac, Nat.factorial_succ]
      push_cast
      field_simp
      ring

theorem integral_abs_pow_odd_mul_exp_neg_mul_sq (hb : 0 < b) (m : ℕ) :
    ∫ w : ℝ, |w| ^ (2 * m + 1) * exp (-b * w ^ 2) = m ! / b ^ (m + 1) := by
  induction m with
  | zero => simpa using integral_abs_mul_exp_neg_mul_sq hb
  | succ m ih =>
      have hb0 : b ≠ 0 := hb.ne'
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring,
        integral_abs_pow_add_two_mul_exp_neg_mul_sq hb, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring

theorem integral_sq_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, w ^ 2 * exp (-b * w ^ 2) = √(π / b) / (2 * b) := by
  have h := integral_abs_pow_even_mul_exp_neg_mul_sq hb 1
  simp only [show 2 * 1 = 2 from rfl, sq_abs, pow_one, Nat.factorial] at h
  rw [h]
  push_cast
  field_simp
  ring

private theorem even_four : Even 4 := ⟨2, rfl⟩

private theorem even_six : Even 6 := ⟨3, rfl⟩

theorem integral_pow_four_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, w ^ 4 * exp (-b * w ^ 2) = 3 * √(π / b) / (4 * b ^ 2) := by
  have h := integral_abs_pow_even_mul_exp_neg_mul_sq hb 2
  simp only [show 2 * 2 = 4 from rfl, even_four.pow_abs] at h
  rw [h, show ((4 : ℕ)! : ℝ) = 24 by norm_num [Nat.factorial],
    show ((2 : ℕ)! : ℝ) = 2 by norm_num [Nat.factorial]]
  field_simp
  ring

theorem integral_pow_six_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, w ^ 6 * exp (-b * w ^ 2) = 15 * √(π / b) / (8 * b ^ 3) := by
  have h := integral_abs_pow_even_mul_exp_neg_mul_sq hb 3
  simp only [show 2 * 3 = 6 from rfl, even_six.pow_abs] at h
  rw [h, show ((6 : ℕ)! : ℝ) = 720 by norm_num [Nat.factorial],
    show ((3 : ℕ)! : ℝ) = 6 by norm_num [Nat.factorial]]
  field_simp
  ring

theorem integral_abs_pow_three_mul_exp_neg_mul_sq (hb : 0 < b) :
    ∫ w : ℝ, |w| ^ 3 * exp (-b * w ^ 2) = 1 / b ^ 2 := by
  simpa using integral_abs_pow_odd_mul_exp_neg_mul_sq hb 1

theorem integral_Ioi_exp_neg_mul_sq_le (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∫ w in Set.Ioi c, exp (-b * w ^ 2) ≤ exp (-b * c ^ 2) / (2 * b * c) := by
  have h1 : IntegrableOn (fun w : ℝ ↦ exp (-b * w ^ 2)) (Set.Ioi c) :=
    (integrable_exp_neg_mul_sq hb).integrableOn
  have h2 : IntegrableOn (fun w : ℝ ↦ c⁻¹ * (w * exp (-b * w ^ 2))) (Set.Ioi c) :=
    ((integrable_mul_exp_neg_mul_sq hb).const_mul c⁻¹).integrableOn
  calc ∫ w in Set.Ioi c, exp (-b * w ^ 2)
      ≤ ∫ w in Set.Ioi c, c⁻¹ * (w * exp (-b * w ^ 2)) := by
        refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun w hw ↦ ?_
        have hcw : (1 : ℝ) ≤ c⁻¹ * w := by
          rw [← div_eq_inv_mul]
          exact (one_le_div hc).2 (le_of_lt hw)
        calc exp (-b * w ^ 2) = 1 * exp (-b * w ^ 2) := (one_mul _).symm
          _ ≤ c⁻¹ * w * exp (-b * w ^ 2) :=
              mul_le_mul_of_nonneg_right hcw (exp_pos _).le
          _ = c⁻¹ * (w * exp (-b * w ^ 2)) := by ring
    _ = exp (-b * c ^ 2) / (2 * b * c) := by
        rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hb c]
        field_simp

theorem integral_Ioi_pow_three_mul_exp_neg_mul_sq (hb : 0 < b) (c : ℝ) :
    ∫ w in Set.Ioi c, w ^ 3 * exp (-b * w ^ 2)
      = exp (-b * c ^ 2) * (c ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun w : ℝ ↦ -((w ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) * exp (-b * w ^ 2)))
      (w ^ 3 * exp (-b * w ^ 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) (2 * w / (2 * b)) w := by
      simpa using ((hasDerivAt_pow 2 w).div_const (2 * b)).add_const (1 / (2 * b ^ 2))
    have h2 : HasDerivAt (fun w : ℝ ↦ exp (-b * w ^ 2)) (exp (-b * w ^ 2) * (-b * (2 * w))) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (-b)).exp
    refine (h1.mul h2).neg.congr_deriv ?_
    field_simp
    ring
  have hint : Integrable fun w : ℝ ↦ w ^ 3 * exp (-b * w ^ 2) := by
    refine (integrable_abs_pow_mul_exp_neg_mul_sq hb 3).mono' (by fun_prop)
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (exp_pos _).le]
  have hlim : Filter.Tendsto
      (fun w : ℝ ↦ -((w ^ 2 / (2 * b) + 1 / (2 * b ^ 2)) * exp (-b * w ^ 2)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun w : ℝ ↦ exp (-b * w ^ 2)) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb 0
    have h := ((tendsto_pow_mul_exp_neg_mul_sq_atTop_nhds_zero hb 2).const_mul
      (-(1 / (2 * b)))).add (h0.const_mul (-(1 / (2 * b ^ 2))))
    rw [show -(1 / (2 * b)) * (0 : ℝ) + -(1 / (2 * b ^ 2)) * 0 = 0 by ring] at h
    exact h.congr fun w ↦ by ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := c)
    (Continuous.continuousWithinAt (by fun_prop)) (fun x _ ↦ hderiv x) hint.integrableOn hlim
  rw [key, zero_sub, neg_neg]
  ring

private theorem lt_abs_of_mem_compl_Icc {c w : ℝ} (hw : w ∈ (Set.Icc (-c) c)ᶜ) : c < |w| := by
  rwa [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hw

theorem integral_compl_Icc_eq_two_mul_integral_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (hfe : ∀ w : ℝ, f (-w) = f w) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, f w = 2 * ∫ w in Set.Ioi c, f w := by
  have hcompl : (Set.Icc (-c) c)ᶜ = Set.Iio (-c) ∪ Set.Ioi c := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    have h1 : w < -c := hw
    have h2 : c < w := hw'
    linarith

  have hIio : ∫ w in Set.Iio (-c), f w = ∫ w in Set.Ioi c, f w := by
    have h := integral_comp_neg_Iic (-c) f
    rw [neg_neg] at h
    rw [← integral_Iic_eq_integral_Iio, ← h]
    exact setIntegral_congr_fun measurableSet_Iic fun w _ ↦ (hfe w).symm
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn, hIio]
  ring

theorem integral_compl_Icc_exp_neg_mul_sq_le (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, exp (-b * w ^ 2) ≤ exp (-b * c ^ 2) / (b * c) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  rw [integral_compl_Icc_eq_two_mul_integral_Ioi (integrable_exp_neg_mul_sq hb)
    (fun w ↦ by rw [neg_sq]) hc.le]
  have heq : 2 * (exp (-b * c ^ 2) / (2 * b * c)) = exp (-b * c ^ 2) / (b * c) := by
    field_simp
  linarith [integral_Ioi_exp_neg_mul_sq_le hb hc]

theorem integral_compl_Icc_abs_mul_exp_neg_mul_sq (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, |w| * exp (-b * w ^ 2) = exp (-b * c ^ 2) / b := by
  have hb0 : b ≠ 0 := hb.ne'
  have hint : Integrable fun w : ℝ ↦ |w| * exp (-b * w ^ 2) := by
    simpa using integrable_abs_pow_mul_exp_neg_mul_sq hb 1
  have hIoi : ∫ w in Set.Ioi c, |w| * exp (-b * w ^ 2) = ∫ w in Set.Ioi c, w * exp (-b * w ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      rw [abs_of_pos (lt_of_le_of_lt hc hw)]
  rw [integral_compl_Icc_eq_two_mul_integral_Ioi hint (fun w ↦ by rw [abs_neg, neg_sq]) hc, hIoi,
    integral_Ioi_mul_exp_neg_mul_sq hb c]
  field_simp

theorem integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, |w| ^ 3 * exp (-b * w ^ 2)
      = exp (-b * c ^ 2) * (c ^ 2 / b + 1 / b ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hint : Integrable fun w : ℝ ↦ |w| ^ 3 * exp (-b * w ^ 2) :=
    integrable_abs_pow_mul_exp_neg_mul_sq hb 3
  have hIoi : ∫ w in Set.Ioi c, |w| ^ 3 * exp (-b * w ^ 2)
      = ∫ w in Set.Ioi c, w ^ 3 * exp (-b * w ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      rw [abs_of_pos (lt_of_le_of_lt hc hw)]
  rw [integral_compl_Icc_eq_two_mul_integral_Ioi hint (fun w ↦ by rw [abs_neg, neg_sq]) hc, hIoi,
    integral_Ioi_pow_three_mul_exp_neg_mul_sq hb c]
  ring

theorem integral_compl_Icc_sq_mul_exp_neg_mul_sq_le (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    ∫ w in (Set.Icc (-c) c)ᶜ, w ^ 2 * exp (-b * w ^ 2)
      ≤ exp (-b * c ^ 2) * (c / b + 1 / (b ^ 2 * c)) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have h2 : IntegrableOn (fun w : ℝ ↦ w ^ 2 * exp (-b * w ^ 2)) (Set.Icc (-c) c)ᶜ := by
    simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).integrableOn
  have h3 : IntegrableOn (fun w : ℝ ↦ c⁻¹ * (|w| ^ 3 * exp (-b * w ^ 2))) (Set.Icc (-c) c)ᶜ :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c⁻¹).integrableOn
  calc ∫ w in (Set.Icc (-c) c)ᶜ, w ^ 2 * exp (-b * w ^ 2)
      ≤ ∫ w in (Set.Icc (-c) c)ᶜ, c⁻¹ * (|w| ^ 3 * exp (-b * w ^ 2)) := by
        refine setIntegral_mono_on h2 h3 measurableSet_Icc.compl fun w hw ↦ ?_
        have hwc : c ≤ |w| := (lt_abs_of_mem_compl_Icc hw).le
        have hpow : w ^ 2 ≤ c⁻¹ * |w| ^ 3 := by
          rw [← sq_abs w, inv_mul_eq_div, le_div_iff₀ hc]
          nlinarith [abs_nonneg w]
        calc w ^ 2 * exp (-b * w ^ 2) ≤ c⁻¹ * |w| ^ 3 * exp (-b * w ^ 2) :=
              mul_le_mul_of_nonneg_right hpow (exp_pos _).le
          _ = c⁻¹ * (|w| ^ 3 * exp (-b * w ^ 2)) := by ring
    _ = c⁻¹ * (exp (-b * c ^ 2) * (c ^ 2 / b + 1 / b ^ 2)) := by
        rw [integral_const_mul, integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq hb hc.le]
    _ = exp (-b * c ^ 2) * (c / b + 1 / (b ^ 2 * c)) := by
        field_simp

private theorem exp_neg_mul_sq_mul_poly_eq (b c₀ c₁ c₂ c₃ : ℝ) :
    (fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3))
      = fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))
          + c₂ * (w ^ 2 * exp (-b * w ^ 2)) + c₃ * (|w| ^ 3 * exp (-b * w ^ 2)) := by
  funext w
  ring

theorem integrable_exp_neg_mul_sq_mul_poly (hb : 0 < b) (c₀ c₁ c₂ c₃ : ℝ) :
    Integrable fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3) := by
  rw [exp_neg_mul_sq_mul_poly_eq]
  refine (((((integrable_exp_neg_mul_sq hb).const_mul c₀).add ?_).add ?_).add ?_)
  · simpa using (integrable_abs_pow_mul_exp_neg_mul_sq hb 1).const_mul c₁
  · simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  · exact (integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c₃

theorem integral_exp_neg_mul_sq_mul_poly (hb : 0 < b) (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ w : ℝ, exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3)
      = c₀ * √(π / b) + c₁ / b + c₂ * (√(π / b) / (2 * b)) + c₃ / b ^ 2 := by
  have e0 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul c₀
  have e1 : Integrable fun w : ℝ ↦ c₁ * (|w| * exp (-b * w ^ 2)) := by
    simpa using (integrable_abs_pow_mul_exp_neg_mul_sq hb 1).const_mul c₁
  have e2 : Integrable fun w : ℝ ↦ c₂ * (w ^ 2 * exp (-b * w ^ 2)) := by
    simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  have e3 : Integrable fun w : ℝ ↦ c₃ * (|w| ^ 3 * exp (-b * w ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c₃

  have e01 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2)) :=
    e0.add e1
  have e012 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))
      + c₂ * (w ^ 2 * exp (-b * w ^ 2)) := e01.add e2
  rw [exp_neg_mul_sq_mul_poly_eq, integral_add e012 e3, integral_add e01 e2, integral_add e0 e1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_gaussian, integral_abs_mul_exp_neg_mul_sq hb, integral_sq_mul_exp_neg_mul_sq hb,
    integral_abs_pow_three_mul_exp_neg_mul_sq hb]
  ring

theorem integral_compl_Icc_exp_neg_mul_sq_mul_poly_le (hb : 0 < b) {A : ℝ} (hA : 0 < A)
    (hbA : 1 ≤ b * A ^ 2) {c₀ c₁ c₂ c₃ : ℝ} (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) :
    ∫ w in (Set.Icc (-A) A)ᶜ, exp (-b * w ^ 2) * (c₀ + c₁ * |w| + c₂ * w ^ 2 + c₃ * |w| ^ 3)
      ≤ exp (-b * A ^ 2) / b * (c₀ / A + c₁ + 2 * c₂ * A + 2 * c₃ * A ^ 2) := by
  have hb0 : b ≠ 0 := hb.ne'
  have hA0 : A ≠ 0 := hA.ne'
  have hE : (0 : ℝ) < exp (-b * A ^ 2) := exp_pos _
  set s : Set ℝ := (Set.Icc (-A) A)ᶜ with hs
  have e0 : IntegrableOn (fun w : ℝ ↦ c₀ * exp (-b * w ^ 2)) s :=
    ((integrable_exp_neg_mul_sq hb).const_mul c₀).integrableOn
  have e1 : IntegrableOn (fun w : ℝ ↦ c₁ * (|w| * exp (-b * w ^ 2))) s := by
    simpa using ((integrable_abs_pow_mul_exp_neg_mul_sq hb 1).const_mul c₁).integrableOn
  have e2 : IntegrableOn (fun w : ℝ ↦ c₂ * (w ^ 2 * exp (-b * w ^ 2))) s := by
    simpa [sq_abs] using ((integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂).integrableOn
  have e3 : IntegrableOn (fun w : ℝ ↦ c₃ * (|w| ^ 3 * exp (-b * w ^ 2))) s :=
    ((integrable_abs_pow_mul_exp_neg_mul_sq hb 3).const_mul c₃).integrableOn

  have e01 : IntegrableOn (fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))) s :=
    e0.add e1
  have e012 : IntegrableOn (fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₁ * (|w| * exp (-b * w ^ 2))
      + c₂ * (w ^ 2 * exp (-b * w ^ 2))) s := e01.add e2

  have b0 : ∫ w in s, c₀ * exp (-b * w ^ 2) ≤ c₀ * (exp (-b * A ^ 2) / (b * A)) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_compl_Icc_exp_neg_mul_sq_le hb hA) h₀
  have b1 : ∫ w in s, c₁ * (|w| * exp (-b * w ^ 2)) = c₁ * (exp (-b * A ^ 2) / b) := by
    rw [integral_const_mul, integral_compl_Icc_abs_mul_exp_neg_mul_sq hb hA.le]
  have b2 : ∫ w in s, c₂ * (w ^ 2 * exp (-b * w ^ 2))
      ≤ c₂ * (exp (-b * A ^ 2) * (A / b + 1 / (b ^ 2 * A))) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_compl_Icc_sq_mul_exp_neg_mul_sq_le hb hA) h₂
  have b3 : ∫ w in s, c₃ * (|w| ^ 3 * exp (-b * w ^ 2))
      = c₃ * (exp (-b * A ^ 2) * (A ^ 2 / b + 1 / b ^ 2)) := by
    rw [integral_const_mul, integral_compl_Icc_abs_pow_three_mul_exp_neg_mul_sq hb hA.le]

  have hd2 : 1 / (b ^ 2 * A) ≤ A / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith
  have hd3 : 1 / b ^ 2 ≤ A ^ 2 / b := by
    rw [div_le_div_iff₀ (by positivity) hb]
    nlinarith
  have g2 : c₂ * (exp (-b * A ^ 2) * (A / b + 1 / (b ^ 2 * A)))
      ≤ c₂ * (exp (-b * A ^ 2) * (2 * A / b)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE.le) h₂
    rw [show 2 * A / b = A / b + A / b by ring]
    linarith
  have g3 : c₃ * (exp (-b * A ^ 2) * (A ^ 2 / b + 1 / b ^ 2))
      ≤ c₃ * (exp (-b * A ^ 2) * (2 * A ^ 2 / b)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hE.le) h₃
    rw [show 2 * A ^ 2 / b = A ^ 2 / b + A ^ 2 / b by ring]
    linarith
  have hsum : c₀ * (exp (-b * A ^ 2) / (b * A)) + c₁ * (exp (-b * A ^ 2) / b)
      + c₂ * (exp (-b * A ^ 2) * (2 * A / b)) + c₃ * (exp (-b * A ^ 2) * (2 * A ^ 2 / b))
      = exp (-b * A ^ 2) / b * (c₀ / A + c₁ + 2 * c₂ * A + 2 * c₃ * A ^ 2) := by
    field_simp
  rw [exp_neg_mul_sq_mul_poly_eq, integral_add e012 e3, integral_add e01 e2, integral_add e0 e1]
  linarith

private theorem setIntegral_comp_add_right_le_of_nonneg {f : ℝ → ℝ} (hf : Integrable f)
    (hf0 : ∀ u : ℝ, 0 ≤ f u) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (d : ℝ)
    (hst : ∀ w ∈ s, w + d ∈ t) :
    ∫ w in s, f (w + d) ≤ ∫ u in t, f u := by
  have hR : ∫ w : ℝ, t.indicator f (w + d) = ∫ u : ℝ, t.indicator f u :=
    integral_add_right_eq_self (t.indicator f) d
  rw [← integral_indicator hs, ← integral_indicator ht, ← hR]
  refine integral_mono ((hf.comp_add_right d).indicator hs)
    ((hf.indicator ht).comp_add_right d) fun w ↦ ?_
  by_cases hw : w ∈ s
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hst w hw)]
  · rw [Set.indicator_of_notMem hw]
    exact Set.indicator_nonneg (fun u _ ↦ hf0 u) _

theorem integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le (hb : 0 < b) {W d A : ℝ}
    (hA : 0 < A) (hAW : A + |d| ≤ W) (hbA : 1 ≤ b * A ^ 2) {c₀ c₁ c₂ c₃ : ℝ} (h₀ : 0 ≤ c₀)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) :
    ∫ w in (Set.Icc (-W) W)ᶜ, exp (-b * (w + d) ^ 2) *
        (c₀ + c₁ * |w + d| + c₂ * (w + d) ^ 2 + c₃ * |w + d| ^ 3)
      ≤ exp (-b * A ^ 2) / b * (c₀ / A + c₁ + 2 * c₂ * A + 2 * c₃ * A ^ 2) := by
  refine le_trans (setIntegral_comp_add_right_le_of_nonneg
    (integrable_exp_neg_mul_sq_mul_poly hb c₀ c₁ c₂ c₃)
    (fun u ↦ by positivity) measurableSet_Icc.compl measurableSet_Icc.compl d fun w hw ↦ ?_)
    (integral_compl_Icc_exp_neg_mul_sq_mul_poly_le hb hA hbA h₀ h₂ h₃)
  have hwW : W < |w| := lt_abs_of_mem_compl_Icc hw
  have hshift : A < |w + d| := by
    have h := abs_sub_abs_le_abs_sub w (-d)
    rw [abs_neg, sub_neg_eq_add] at h
    linarith
  rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le]
  exact hshift

theorem integral_compl_Icc_exp_neg_mul_sq_comp_add_right_le (hb : 0 < b) {W d A : ℝ} (hA : 0 < A)
    (hAW : A + |d| ≤ W) (hbA : 1 ≤ b * A ^ 2) :
    ∫ w in (Set.Icc (-W) W)ᶜ, exp (-b * (w + d) ^ 2) ≤ exp (-b * A ^ 2) / (b * A) := by
  have h := integral_compl_Icc_exp_neg_mul_sq_mul_poly_comp_add_right_le hb hA hAW hbA
    (c₀ := 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) zero_le_one le_rfl le_rfl le_rfl
  simp only [mul_zero, zero_mul, add_zero, mul_one] at h
  calc ∫ w in (Set.Icc (-W) W)ᶜ, exp (-b * (w + d) ^ 2)
      ≤ exp (-b * A ^ 2) / b * (1 / A) := h
    _ = exp (-b * A ^ 2) / (b * A) := by ring

private theorem exp_neg_mul_sq_mul_even_poly_eq (b c₀ c₂ c₄ c₆ : ℝ) :
    (fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4 + c₆ * w ^ 6))
      = fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₂ * (w ^ 2 * exp (-b * w ^ 2))
          + c₄ * (w ^ 4 * exp (-b * w ^ 2)) + c₆ * (w ^ 6 * exp (-b * w ^ 2)) := by
  funext w
  ring

theorem integrable_exp_neg_mul_sq_mul_even_poly (hb : 0 < b) (c₀ c₂ c₄ c₆ : ℝ) :
    Integrable fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4 + c₆ * w ^ 6) := by
  rw [exp_neg_mul_sq_mul_even_poly_eq]
  refine ((((integrable_exp_neg_mul_sq hb).const_mul c₀).add ?_).add ?_).add ?_
  · simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  · simpa [even_four.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 4).const_mul c₄
  · simpa [even_six.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 6).const_mul c₆

theorem integral_exp_neg_mul_sq_mul_even_poly (hb : 0 < b) (c₀ c₂ c₄ c₆ : ℝ) :
    ∫ w : ℝ, exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4 + c₆ * w ^ 6)
      = (c₀ + c₂ / (2 * b) + 3 * c₄ / (4 * b ^ 2) + 15 * c₆ / (8 * b ^ 3)) * √(π / b) := by
  have hb0 : b ≠ 0 := hb.ne'
  have e0 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) :=
    (integrable_exp_neg_mul_sq hb).const_mul c₀
  have e2 : Integrable fun w : ℝ ↦ c₂ * (w ^ 2 * exp (-b * w ^ 2)) := by
    simpa [sq_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 2).const_mul c₂
  have e4 : Integrable fun w : ℝ ↦ c₄ * (w ^ 4 * exp (-b * w ^ 2)) := by
    simpa [even_four.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 4).const_mul c₄
  have e6 : Integrable fun w : ℝ ↦ c₆ * (w ^ 6 * exp (-b * w ^ 2)) := by
    simpa [even_six.pow_abs] using (integrable_abs_pow_mul_exp_neg_mul_sq hb 6).const_mul c₆

  have e02 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₂ * (w ^ 2 * exp (-b * w ^ 2)) :=
    e0.add e2
  have e024 : Integrable fun w : ℝ ↦ c₀ * exp (-b * w ^ 2) + c₂ * (w ^ 2 * exp (-b * w ^ 2))
      + c₄ * (w ^ 4 * exp (-b * w ^ 2)) := e02.add e4
  rw [exp_neg_mul_sq_mul_even_poly_eq, integral_add e024 e6, integral_add e02 e4,
    integral_add e0 e2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_gaussian, integral_sq_mul_exp_neg_mul_sq hb,
    integral_pow_four_mul_exp_neg_mul_sq hb, integral_pow_six_mul_exp_neg_mul_sq hb]
  field_simp

theorem integral_exp_neg_mul_sq_mul_even_poly_comp_add_right (hb : 0 < b) (c₀ c₂ c₄ c₆ d : ℝ) :
    ∫ w : ℝ, exp (-b * (w + d) ^ 2) *
        (c₀ + c₂ * (w + d) ^ 2 + c₄ * (w + d) ^ 4 + c₆ * (w + d) ^ 6)
      = (c₀ + c₂ / (2 * b) + 3 * c₄ / (4 * b ^ 2) + 15 * c₆ / (8 * b ^ 3)) * √(π / b) := by
  rw [show (∫ w : ℝ, exp (-b * (w + d) ^ 2) *
        (c₀ + c₂ * (w + d) ^ 2 + c₄ * (w + d) ^ 4 + c₆ * (w + d) ^ 6))
      = ∫ w : ℝ, (fun u : ℝ ↦ exp (-b * u ^ 2) *
        (c₀ + c₂ * u ^ 2 + c₄ * u ^ 4 + c₆ * u ^ 6)) (w + d) from rfl,
    integral_add_right_eq_self (fun u : ℝ ↦ exp (-b * u ^ 2) *
      (c₀ + c₂ * u ^ 2 + c₄ * u ^ 4 + c₆ * u ^ 6)) d,
    integral_exp_neg_mul_sq_mul_even_poly hb]

theorem integrable_exp_neg_mul_sq_mul_even_quartic (hb : 0 < b) (c₀ c₂ c₄ : ℝ) :
    Integrable fun w : ℝ ↦ exp (-b * w ^ 2) * (c₀ + c₂ * w ^ 2 + c₄ * w ^ 4) := by
  simpa using integrable_exp_neg_mul_sq_mul_even_poly hb c₀ c₂ c₄ 0

theorem integral_exp_neg_mul_sq_mul_even_quartic_comp_add_right (hb : 0 < b) (c₀ c₂ c₄ d : ℝ) :
    ∫ w : ℝ, exp (-b * (w + d) ^ 2) * (c₀ + c₂ * (w + d) ^ 2 + c₄ * (w + d) ^ 4)
      = (c₀ + c₂ / (2 * b) + 3 * c₄ / (4 * b ^ 2)) * √(π / b) := by
  simpa using integral_exp_neg_mul_sq_mul_even_poly_comp_add_right hb c₀ c₂ c₄ 0 d

end Moments
end

-- Adapted from Zeta/Analysis/Complex/SinExp.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open scoped Real

namespace Complex

theorem exp_mul_I_sub_exp_neg_mul_I (z : ℂ) : exp (z * I) - exp (-(z * I)) = 2 * I * sin z := by
  rw [show (-(z * I)) = (-z) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  ring

theorem exp_neg_two_pi_mul_I_div_sub_eq {z : ℂ} (hz : exp (π * I * z) ≠ exp (-(π * I * z))) :
    exp (-(2 * π * I * z)) / (exp (π * I * z) - exp (-(π * I * z)))
      = 1 / (exp (π * I * z) - exp (-(π * I * z))) - exp (-(π * I * z)) := by
  have hden : exp ((π : ℂ) * I * z) - exp (-(π * I * z)) ≠ 0 := sub_ne_zero_of_ne hz
  have key : exp (-(2 * (π : ℂ) * I * z))
      = 1 - exp (-((π : ℂ) * I * z)) * (exp ((π : ℂ) * I * z) - exp (-((π : ℂ) * I * z))) := by
    rw [mul_sub, ← exp_add, ← exp_add,
      show -((π : ℂ) * I * z) + (π : ℂ) * I * z = 0 by ring, exp_zero,
      show -((π : ℂ) * I * z) + -((π : ℂ) * I * z) = -(2 * (π : ℂ) * I * z) by ring]
    ring
  rw [key, sub_div, mul_div_assoc, div_self hden, mul_one]

theorem exp_pi_div_four_mul_I :
    exp ((π / 4 : ℝ) * I) = (Real.sqrt 2 / 2 : ℝ) + (Real.sqrt 2 / 2 : ℝ) * I := by
  rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

theorem exp_neg_pi_div_four_mul_I :
    exp (-((π / 4 : ℝ) * I)) = (Real.sqrt 2 / 2 : ℝ) - (Real.sqrt 2 / 2 : ℝ) * I := by
  rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

theorem exp_neg_pi_div_four_mul_I_mul_exp :
    exp (-((π / 4 : ℝ) * I)) * exp ((π / 4 : ℝ) * I) = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]

theorem exp_pi_div_four_mul_I_mul_exp_neg :
    exp ((π / 4 : ℝ) * I) * exp (-((π / 4 : ℝ) * I)) = 1 := by
  rw [mul_comm]
  exact exp_neg_pi_div_four_mul_I_mul_exp

theorem exp_pi_div_four_mul_I_mul_self :
    exp ((π / 4 : ℝ) * I) * exp ((π / 4 : ℝ) * I) = I := by
  rw [← exp_add, show ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by
    push_cast; ring, exp_pi_div_two_mul_I]

theorem I_mul_exp_neg_pi_div_four_mul_I :
    I * exp (-((π / 4 : ℝ) * I)) = exp ((π / 4 : ℝ) * I) := by
  linear_combination (-exp (-((π / 4 : ℝ) * I))) * exp_pi_div_four_mul_I_mul_self +
    exp ((π / 4 : ℝ) * I) * exp_pi_div_four_mul_I_mul_exp_neg

theorem exp_neg_pi_div_four_mul_I_mul_self :
    exp (-((π / 4 : ℝ) * I)) * exp (-((π / 4 : ℝ) * I)) = -I := by
  rw [← exp_add, show -(((π / 4 : ℝ) : ℂ) * I) + -(((π / 4 : ℝ) : ℂ) * I) = -((π : ℂ) / 2 * I) by
    push_cast; ring, exp_neg, exp_pi_div_two_mul_I, inv_I]

theorem norm_one_add_I : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg ((1 : ℂ) + I)), Complex.sq_norm, Complex.normSq_apply]
  norm_num

theorem exp_neg_pi_div_four_mul_I_mul_re (z : ℂ) :
    (exp (-((π / 4 : ℝ) * I)) * z).re = Real.sqrt 2 / 2 * (z.re + z.im) := by
  rw [exp_neg_pi_div_four_mul_I]; simp [Complex.mul_re]; ring

theorem exp_neg_pi_div_four_mul_I_mul_im (z : ℂ) :
    (exp (-((π / 4 : ℝ) * I)) * z).im = Real.sqrt 2 / 2 * (z.im - z.re) := by
  rw [exp_neg_pi_div_four_mul_I]; simp [Complex.mul_im]; ring

theorem exp_pi_div_four_mul_I_div_sqrt_two :
    exp ((π / 4 : ℝ) * I) / (Real.sqrt 2 : ℂ) = (1 + I) / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [exp_pi_div_four_mul_I, div_eq_div_iff h2 two_ne_zero]
  push_cast
  ring

theorem sin_pi_mul_ne_zero {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) : sin (π * z) ≠ 0 := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  exact sin_ne_zero_iff.2 fun k h ↦ hz k (mul_left_cancel₀ hpi (by rw [h]; ring))

theorem norm_sin_sq (z : ℂ) : ‖sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : sin z = ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ)
      + ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I := by
    rw [sin_eq]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I, mul_pow, mul_pow, Real.cosh_sq]
  nlinarith [Real.sin_sq_add_cos_sq z.re]

theorem sinh_abs_im_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖sin z‖ := by
  have h0 : (0 : ℝ) ≤ Real.sinh |z.im| := by
    rw [Real.sinh_eq]
    have := Real.exp_le_exp.2 (neg_le_self (abs_nonneg z.im))
    linarith
  have hsq : Real.sinh |z.im| ^ 2 = Real.sinh z.im ^ 2 := by
    rcases abs_choice z.im with h | h
    · rw [h]
    · rw [h, Real.sinh_neg, neg_sq]
  nlinarith [norm_sin_sq z, sq_nonneg (Real.sin z.re), norm_nonneg (sin z)]

theorem one_le_norm_sin_pi_mul {z : ℂ} (hz : Real.sqrt 2 / 2 ≤ |z.im|) : 1 ≤ ‖sin (π * z)‖ := by
  have hpi := Real.pi_gt_three
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have him : |((π : ℂ) * z).im| = π * |z.im| := by
    rw [show ((π : ℂ) * z).im = π * z.im by simp [Complex.mul_im], abs_mul,
      abs_of_pos Real.pi_pos]
  have h1 : (1 : ℝ) ≤ |((π : ℂ) * z).im| := by
    rw [him]
    nlinarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  exact (h1.trans (Real.self_le_sinh_iff.2 (abs_nonneg _))).trans (sinh_abs_im_le_norm_sin _)

theorem norm_cos_sq (z : ℂ) : ‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : cos z = ((Real.cos z.re * Real.cosh z.im : ℝ) : ℂ)
      + ((-(Real.sin z.re * Real.sinh z.im) : ℝ) : ℂ) * I := by
    rw [cos_eq]; push_cast; ring
  rw [h, Complex.sq_norm, normSq_add_mul_I, mul_pow, neg_pow, mul_pow, Real.cosh_sq]
  nlinarith [Real.sin_sq_add_cos_sq z.re]

theorem norm_exp_pi_mul_I_mul_sq (z : ℂ) :
    ‖exp (π * I * z ^ 2)‖ = Real.exp (-(2 * π * z.re * z.im)) := by
  rw [norm_exp]
  congr 1
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

theorem norm_exp_two_pi_mul_I_mul_sq (z : ℂ) :
    ‖exp (2 * π * I * z ^ 2)‖ = Real.exp (-(4 * π * z.re * z.im)) := by
  rw [norm_exp]
  congr 1
  simp only [sq, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

end Complex
end

-- Adapted from Zeta/RiemannSiegel/Kernel.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex Filter Topology

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def kernel (x : ℂ) : ℂ :=
  exp (π * I * x ^ 2) / (exp (π * I * x) - exp (-(π * I * x)))

theorem kernel_eq_div_two_mul_I_mul_sin (x : ℂ) :
    kernel x = exp (π * I * x ^ 2) / (2 * I * sin (π * x)) := by
  rw [kernel, show ((π : ℂ) * I * x) = (π * x) * I by ring, exp_mul_I_sub_exp_neg_mul_I]

theorem differentiableAt_kernel {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) : DifferentiableAt ℂ kernel x := by
  rw [funext kernel_eq_div_two_mul_I_mul_sin]
  exact DifferentiableAt.div (by fun_prop) (by fun_prop)
    (by simpa [I_ne_zero] using sin_pi_mul_ne_zero hx)

theorem kernel_add_one (x : ℂ) : kernel (x + 1) = exp (2 * π * I * x) * kernel x := by
  rw [kernel_eq_div_two_mul_I_mul_sin, kernel_eq_div_two_mul_I_mul_sin,
    show ((π : ℂ) * (x + 1)) = π * x + π by ring, sin_add_pi,
    show ((π : ℂ) * I * (x + 1) ^ 2) = 2 * π * I * x + π * I * x ^ 2 + π * I by ring,
    exp_add, exp_add, exp_pi_mul_I]
  ring

theorem kernel_add_one_sub_kernel {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    kernel (x + 1) - kernel x = exp (π * I * x * (x + 1)) := by
  have hs : (2 : ℂ) * I * sin ((π : ℂ) * x) ≠ 0 := by
    simpa [I_ne_zero] using sin_pi_mul_ne_zero hx
  rw [kernel_add_one, kernel_eq_div_two_mul_I_mul_sin, ← sub_one_mul, ← mul_div_assoc,
    div_eq_iff hs, ← exp_mul_I_sub_exp_neg_mul_I, sub_mul, mul_sub, ← exp_add, ← exp_add,
    ← exp_add, show (2 * (π : ℂ) * I * x + π * I * x ^ 2) = π * I * x * (x + 1) + π * x * I by
      ring, show ((π : ℂ) * I * x * (x + 1) + -((π : ℂ) * x * I)) = π * I * x ^ 2 by ring, one_mul]

theorem kernel_neg (x : ℂ) : kernel (-x) = -kernel x := by
  rw [kernel, kernel, neg_sq, show (π : ℂ) * I * -x = -((π : ℂ) * I * x) by ring, neg_neg,
    ← neg_sub, div_neg]

theorem kernel_eq_tsum_of_im_neg {x : ℂ} (hx : x.im < 0) :
    kernel x
      = exp (-((π / 4 : ℝ) * I)) * ∑' k : ℕ, exp (π * I * (x - (2 * k + 1) / 2) ^ 2) := by
  have hq : ‖exp (-(2 * (π : ℂ) * I * x))‖ < 1 := by
    rw [Complex.norm_exp, show (-(2 * (π : ℂ) * I * x)).re = 2 * π * x.im by
      simp [Complex.mul_re, Complex.mul_im]]
    exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

  have hterm (k : ℕ) : exp (-((π / 4 : ℝ) * I)) * exp ((π : ℂ) * I * (x - (2 * k + 1) / 2) ^ 2)
      = exp ((π : ℂ) * I * x ^ 2) * exp (-((π : ℂ) * I * x))
        * exp (-(2 * (π : ℂ) * I * x)) ^ k := by
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
    have hm' : (k : ℂ) * ((k : ℂ) + 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    rw [← Complex.exp_nat_mul, ← exp_add, ← exp_add, ← exp_add,
      show (-((π / 4 : ℝ) * I) + (π : ℂ) * I * (x - (2 * k + 1) / 2) ^ 2)
        = ((π : ℂ) * I * x ^ 2 + -((π : ℂ) * I * x) + k * -(2 * (π : ℂ) * I * x))
          + (m : ℂ) * (2 * π * I) from by push_cast; linear_combination ((π : ℂ) * I) * hm',
      exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [kernel, show exp ((π : ℂ) * I * x) - exp (-((π : ℂ) * I * x))
      = exp ((π : ℂ) * I * x) * (1 - exp (-(2 * (π : ℂ) * I * x))) from by
        rw [mul_sub, mul_one, ← exp_add]; ring_nf,
    ← tsum_mul_left, tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq,
    Complex.exp_neg ((π : ℂ) * I * x), div_eq_mul_inv, mul_inv]
  ring

theorem kernel_eq_neg_tsum_of_im_pos {x : ℂ} (hx : 0 < x.im) :
    kernel x
      = -(exp (-((π / 4 : ℝ) * I)) * ∑' k : ℕ, exp (π * I * (x + (2 * k + 1) / 2) ^ 2)) := by
  have h := kernel_eq_tsum_of_im_neg (x := -x) (by simpa using hx)
  rw [kernel_neg, tsum_congr fun k : ℕ ↦ congrArg Complex.exp (by ring :
    (π : ℂ) * I * (-x - (2 * (k : ℂ) + 1) / 2) ^ 2 = π * I * (x + (2 * k + 1) / 2) ^ 2)] at h
  linear_combination -h

theorem tendsto_sub_mul_kernel (n : ℤ) :
    Tendsto (fun x ↦ (x - n) * kernel x) (𝓝[≠] (n : ℂ)) (𝓝 (1 / (2 * π * I))) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsin : sin ((π : ℂ) * n) = 0 := sin_eq_zero_iff.2 ⟨n, by ring⟩

  have hgauss : exp ((π : ℂ) * I * (n : ℂ) ^ 2) = cos ((π : ℂ) * n) := by
    obtain ⟨m, hm⟩ : Even (n ^ 2 - n) :=
      (by ring : n * (n - 1) = n ^ 2 - n) ▸ Int.even_mul_pred_self n
    have hm' : ((n : ℂ)) ^ 2 - (n : ℂ) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    rw [show ((π : ℂ) * I * (n : ℂ) ^ 2) = ((π : ℂ) * n) * I + (m : ℂ) * (2 * π * I) from by
      linear_combination ((π : ℂ) * I) * hm', exp_add, exp_int_mul_two_pi_mul_I m, exp_mul_I, hsin]
    ring
  have hcos : cos ((π : ℂ) * n) ≠ 0 := hgauss ▸ exp_ne_zero ((π : ℂ) * I * (n : ℂ) ^ 2)

  have hinv : Tendsto (fun x : ℂ ↦ (x - n) / sin (π * x)) (𝓝[≠] (n : ℂ))
      (𝓝 (cos ((π : ℂ) * n) * π)⁻¹) := by
    have hderiv : HasDerivAt (fun z : ℂ ↦ sin (π * z)) (cos ((π : ℂ) * n) * π) (n : ℂ) := by
      simpa using (HasDerivAt.const_mul (π : ℂ) (hasDerivAt_id (n : ℂ))).csin
    refine ((hasDerivAt_iff_tendsto_slope.1 hderiv).inv₀ (mul_ne_zero hcos hpi)).congr fun x ↦ ?_
    simp only [slope_def_field, hsin, sub_zero, inv_div]
  rw [show (1 : ℂ) / (2 * π * I)
      = exp ((π : ℂ) * I * (n : ℂ) ^ 2) / (2 * I) * (cos ((π : ℂ) * n) * π)⁻¹ from by
    rw [hgauss]; field_simp]
  exact ((((by fun_prop : Continuous fun x : ℂ ↦ exp ((π : ℂ) * I * x ^ 2) / (2 * I)).tendsto
    (n : ℂ)).mono_left nhdsWithin_le_nhds).mul hinv).congr fun x ↦ by
      rw [kernel_eq_div_two_mul_I_mul_sin]; ring

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/Analysis/Complex/Arg.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open scoped Real

namespace Complex

theorem arg_eq_arctan {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [← tan_arg z, Real.arctan_tan h₁ h₂]

theorem arg_exp_ofReal_mul_I_mul {θ : ℝ} {x : ℂ} (hx : x ≠ 0)
    (hθ : arg x + θ ∈ Set.Ioc (-π) π) : arg (exp ((θ : ℂ) * I) * x) = arg x + θ := by
  have hrot : exp ((θ : ℂ) * I) * x
      = (‖x‖ : ℂ) * (cos ((arg x + θ : ℝ) : ℂ) + sin ((arg x + θ : ℝ) : ℂ) * I) := by
    rw [← exp_mul_I]
    push_cast
    rw [show ((arg x : ℂ) + (θ : ℂ)) * I = (arg x : ℂ) * I + (θ : ℂ) * I by ring, exp_add,
      ← mul_assoc, norm_mul_exp_arg_mul_I, mul_comm]
  rw [hrot, arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hx) hθ]

end Complex
end

-- Adapted from Zeta/Analysis/Complex/Cpow.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open scoped Real

namespace Complex

theorem ofReal_mul_exp_mul_I_cpow {r θ : ℝ} (hr : 0 < r) (hθ₁ : -π < θ) (hθ₂ : θ ≤ π) (u : ℂ) :
    ((r : ℂ) * exp ((θ : ℝ) * I)) ^ u = (r : ℂ) ^ u * exp ((θ : ℝ) * I * u) := by
  have hx : (r : ℂ) * exp ((θ : ℝ) * I) = exp ((Real.log r : ℂ) + (θ : ℝ) * I) := by
    rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have him : ((Real.log r : ℂ) + ((θ : ℝ) : ℂ) * I).im = θ := by simp
  have h₁ : -π < ((Real.log r : ℂ) + ((θ : ℝ) : ℂ) * I).im := by rw [him]; exact hθ₁
  have h₂ : ((Real.log r : ℂ) + ((θ : ℝ) : ℂ) * I).im ≤ π := by rw [him]; exact hθ₂
  rw [hx, cpow_def_of_ne_zero (exp_ne_zero _), log_exp h₁ h₂,
    cpow_def_of_ne_zero (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0),
    ← Complex.ofReal_log hr.le, ← exp_add]
  congr 1
  ring

theorem ofReal_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (u : ℂ) :
    ((r : ℂ) * z) ^ u = (r : ℂ) ^ u * z ^ u := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hz,
    ← exp_add, log_ofReal_mul hr hz, ofReal_log hr.le]
  ring_nf

theorem re_exp_mul_I_mul_cpow_neg {x : ℝ} (hx : 0 < x) (t θ : ℝ) :
    (exp (I * θ) * (x : ℂ) ^ (-(1 / 2 + t * I))).re
      = Real.cos (θ - t * Real.log x) / Real.sqrt x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsqrt : Real.exp (-Real.log x / 2) = (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ← Real.exp_neg]
    congr 1
    ring
  have hz : exp (I * θ) * (x : ℂ) ^ (-(1 / 2 + t * I))
      = exp (((-Real.log x / 2 : ℝ) : ℂ) + ((θ - t * Real.log x : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero hx0, ← ofReal_log hx.le, ← exp_add]
    congr 1
    push_cast
    ring
  rw [hz, exp_re, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, hsqrt]
  ring

end Complex
end

-- Adapted from Zeta/RiemannSiegel/Line.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def line (a w : ℝ) : ℂ := (a + w : ℝ) + (w : ℝ) * I

@[simp]
theorem line_re (a w : ℝ) : (line a w).re = a + w := by simp [line]

@[simp]
theorem line_im (a w : ℝ) : (line a w).im = w := by simp [line]

theorem line_ne_zero {a : ℝ} (ha : a ≠ 0) (w : ℝ) : line a w ≠ 0 := by
  simp only [ne_eq, Complex.ext_iff, line_re, line_im, Complex.zero_re, Complex.zero_im, not_and]
  exact fun h hw ↦ ha (by rw [hw] at h; linarith)

theorem line_add_one (a w : ℝ) : line (a + 1) w = line a w + 1 := by
  rw [line, line]; push_cast; ring

theorem continuous_line (a : ℝ) : Continuous (line a) := by
  unfold line; fun_prop

theorem exp_pi_div_four_mul_I_mul_line (a w : ℝ) :
    exp ((π / 4 : ℝ) * I) * line a w
      = (Real.sqrt 2 / 2 : ℝ) * ((a : ℂ) + ((a : ℂ) + 2 * w) * I) := by
  rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, line]
  push_cast
  linear_combination (Real.sqrt 2 : ℂ) * (w : ℂ) * (1 / 2) * Complex.I_sq

theorem line_zero (w : ℝ) : line 0 w = ((Real.sqrt 2 * w : ℝ) : ℂ) * exp ((π / 4 : ℝ) * I) := by
  refine mul_left_cancel₀ (exp_ne_zero (((π / 4 : ℝ) : ℂ) * I)) ?_
  rw [exp_pi_div_four_mul_I_mul_line, ← mul_assoc,
    mul_comm (exp (((π / 4 : ℝ) : ℂ) * I)) (((Real.sqrt 2 * w : ℝ) : ℂ)), mul_assoc,
    Complex.exp_pi_div_four_mul_I_mul_self]
  push_cast; ring

theorem re_exp_pi_div_four_mul_I_mul_line (a w : ℝ) :
    (exp ((π / 4 : ℝ) * I) * line a w).re = a / Real.sqrt 2 := by
  rw [exp_pi_div_four_mul_I_mul_line, Complex.re_ofReal_mul,
    show ((a : ℂ) + ((a : ℂ) + 2 * w) * I).re = a by simp,
    eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)]
  linear_combination (a / 2) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem re_exp_pi_div_four_mul_I_mul_ofReal (r : ℝ) :
    (exp ((π / 4 : ℝ) * I) * (r : ℂ)).re = r / Real.sqrt 2 := by
  simpa [line] using re_exp_pi_div_four_mul_I_mul_line r 0

theorem norm_line_sq (a w : ℝ) : ‖line a w‖ ^ 2 = (a ^ 2 + (a + 2 * w) ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, line_re, line_im]
  ring

theorem norm_line_ge (a w : ℝ) : a / Real.sqrt 2 ≤ ‖line a w‖ :=
  le_of_sq_le_sq (by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_line_sq]
    nlinarith [sq_nonneg (a + 2 * w)]) (norm_nonneg _)

theorem norm_line_le {a : ℝ} (ha0 : 0 ≤ a) (w : ℝ) : ‖line a w‖ ≤ a + 2 * |w| := by
  nlinarith [norm_line_sq a w, norm_nonneg (line a w), sq_abs w, le_abs_self w, abs_nonneg w,
    mul_nonneg ha0 (abs_nonneg w)]

theorem abs_log_norm_line_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    |Real.log ‖line a w‖| ≤ |Real.log (a / Real.sqrt 2)| + a + 2 * |w| := by
  have hup : Real.log ‖line a w‖ ≤ a + 2 * |w| :=
    (Real.log_le_sub_one_of_pos (norm_pos_iff.2 (line_ne_zero ha0.ne' w))).trans
      (by linarith [norm_line_le ha0.le w])
  have hlow : Real.log (a / Real.sqrt 2) ≤ Real.log ‖line a w‖ :=
    Real.log_le_log (by positivity) (norm_line_ge a w)
  exact abs_le.2 ⟨by linarith [abs_nonneg w, neg_abs_le (Real.log (a / Real.sqrt 2))],
    by linarith [abs_nonneg (Real.log (a / Real.sqrt 2))]⟩

theorem norm_line_sub_ofReal_le (a w p : ℝ) :
    ‖line a w - (p : ℂ)‖ ≤ |a - p| + Real.sqrt 2 * |w| := by
  rw [show line a w - (p : ℂ) = ((a - p : ℝ) : ℂ) + (w : ℂ) * (1 + I) by
    rw [line]; push_cast; ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_one_add_I, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_comm]

theorem norm_line_sub_ofReal_sq (a w p : ℝ) :
    ‖line a w - (p : ℂ)‖ ^ 2 = 2 * (w + (a - p) / 2) ^ 2 + (a - p) ^ 2 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, line_re, line_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem norm_line_sub_ofReal_le' (a w p : ℝ) :
    ‖line a w - (p : ℂ)‖ ≤ Real.sqrt 2 * (|w + (a - p) / 2| + |a - p| / 2) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_line_sub_ofReal_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_abs (w + (a - p) / 2), sq_abs (a - p), abs_nonneg (w + (a - p) / 2),
    abs_nonneg (a - p)]

theorem norm_line_sub_ofReal_ge (a w p : ℝ) :
    Real.sqrt 2 / 2 * |a - p| ≤ ‖line a w - (p : ℂ)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_line_sub_ofReal_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_abs (a - p), sq_nonneg (w + (a - p) / 2)]

theorem sinh_le_norm_sin_pi_mul_line (a w : ℝ) :
    Real.sinh (π * |w|) ≤ ‖sin (π * line a w)‖ := by
  simpa [Complex.mul_im, abs_mul, abs_of_pos Real.pi_pos] using
    Complex.sinh_abs_im_le_norm_sin ((π : ℂ) * line a w)

theorem abs_sin_le_norm_sin_pi_mul_line (a w : ℝ) :
    |Real.sin (π * (a + w))| ≤ ‖sin (π * line a w)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq_abs, Complex.norm_sin_sq,
    show ((π : ℂ) * line a w).re = π * (a + w) by simp [Complex.mul_re]]
  linarith [sq_nonneg (Real.sinh ((π : ℂ) * line a w).im)]

theorem norm_sin_pi_mul_line_ge {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (w : ℝ) :
    Real.sqrt 2 / 2 ≤ ‖sin (π * line a w)‖ := by
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  rcases le_or_gt (1 / 4 : ℝ) |w| with hw | hw
  · -- far from the real axis: `π |w| ≥ 3/4` already exceeds `√2/2`
    refine le_trans ?_ ((Real.self_le_sinh_iff.2 (by positivity)).trans
      (sinh_le_norm_sin_pi_mul_line a w))
    nlinarith [Real.pi_gt_three]

  refine le_trans ?_ (abs_sin_le_norm_sin_pi_mul_line a w)
  have hsin : Real.sin (π * (a + w)) = (-1 : ℝ) ^ n * Real.cos (π * w) := by
    rw [ha, show π * ((n : ℝ) + 1 / 2 + w) = π * w + π / 2 + n * π by ring,
      Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos (π * w) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (π * w))
      (by linarith [Real.pi_pos] : π / 4 ≤ π)
      (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos])
    rwa [Real.cos_pi_div_four, Real.cos_abs] at h
  rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  exact hcos.trans (le_abs_self _)

theorem sin_pi_mul_line_ne_zero {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (w : ℝ) :
    sin (π * line a w) ≠ 0 :=
  norm_pos_iff.1 <| lt_of_lt_of_le (by positivity) (norm_sin_pi_mul_line_ge ha w)

theorem norm_sin_pi_mul_line_ge_min {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (w : ℝ) :
    min (1 / 2) ‖line a w‖ ≤ ‖sin (π * line a w)‖ := by
  have hpi3 := Real.pi_gt_three

  have hsin := abs_sin_le_norm_sin_pi_mul_line a w
  have hsinh : π * |w| ≤ ‖sin (π * line a w)‖ :=
    (Real.self_le_sinh_iff.2 (by positivity)).trans (sinh_le_norm_sin_pi_mul_line a w)
  rcases le_or_gt (1 / 4 : ℝ) |w| with hw | hw
  · -- far from the real axis the `sinh` bound alone exceeds `½`
    exact (min_le_left _ _).trans (by nlinarith)
  obtain ⟨hw1, hw2⟩ := abs_lt.1 hw
  rcases le_or_gt |a + w| (1 / 2 : ℝ) with hu | hu
  · -- near the origin: Jordan's inequality against `Re`, and `sinh` against `Im`
    have hj : 2 * |a + w| ≤ ‖sin (π * line a w)‖ := by
      have h := Real.mul_abs_le_abs_sin (x := π * (a + w))
        (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith)
      rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
      exact h.trans hsin
    refine (min_le_right _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [line_re, line_im]
    nlinarith [abs_nonneg w, norm_nonneg (sin (π * line a w))]
  · -- just past the half-integer `½`, where the sine is still at least `½`
    refine (min_le_left _ _).trans (le_trans ?_ ((le_abs_self _).trans hsin))
    have hu' : 1 / 2 < a + w := by rcases abs_cases (a + w) with h | h <;> linarith [h.1]
    have ht : π * (a + w) - π / 2 < 1 := by
      nlinarith [Real.pi_lt_four, mul_lt_mul_of_pos_left
        (show a + w - 1 / 2 < 1 / 4 by linarith) Real.pi_pos]
    rw [← Real.cos_sub_pi_div_two]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := π * (a + w) - π / 2),
      mul_pos Real.pi_pos (show (0 : ℝ) < a + w - 1 / 2 by linarith)]

theorem le_exp_of_le_pow {n : ℕ} {c x : ℝ} (hc : c ≤ 2.718 ^ n) (hx : (n : ℝ) ≤ x) :
    c ≤ Real.exp x :=
  hc.trans (((pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.exp_one_gt_d9] : (2.718 : ℝ) ≤ Real.exp 1) n).trans_eq
      (Real.exp_one_pow n)).trans (Real.exp_le_exp.2 hx))

theorem exp_neg_mul_le_one {n : ℕ} {c x : ℝ} (hc : c ≤ 2.718 ^ n) (hx : (n : ℝ) ≤ x) :
    Real.exp (-x) * c ≤ 1 := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith [le_exp_of_le_pow hc hx]

theorem mul_exp_le_norm_sin_pi_mul_line (a : ℝ) {w : ℝ} (hw : 1 ≤ |w|) :
    99 / 200 * Real.exp (π * |w|) ≤ ‖sin (π * line a w)‖ := by
  refine le_trans ?_ (sinh_le_norm_sin_pi_mul_line a w)

  have h100 : (100 : ℝ) ≤ Real.exp (π * |w|) * Real.exp (π * |w|) := by
    rw [← Real.exp_add]
    exact le_exp_of_le_pow (n := 6) (by norm_num) (by push_cast; nlinarith [Real.pi_gt_three])
  rw [Real.sinh_eq, Real.exp_neg]
  nlinarith [Real.exp_pos (π * |w|), mul_inv_cancel₀ (Real.exp_ne_zero (π * |w|))]

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Power.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def slantArg (x : ℂ) : ℝ := (exp ((π / 4 : ℝ) * I) * x).arg - π / 4

noncomputable def slantLog (x : ℂ) : ℂ := (Real.log ‖x‖ : ℂ) + (slantArg x : ℂ) * I

noncomputable def slantCpow (x s : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I * s)) * (exp ((π / 4 : ℝ) * I) * x) ^ s

theorem slantCpow_eq_exp_mul_slantLog {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    slantCpow x s = exp (s * slantLog x) := by
  rw [slantCpow, Complex.cpow_def_of_ne_zero (mul_ne_zero (exp_ne_zero _) hx), ← exp_add,
    Complex.log, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, slantLog, slantArg]
  congr 1
  push_cast
  ring

theorem slantLog_eq_log {x : ℂ} (hx : 0 < x.re) : slantLog x = Complex.log x := by
  have hpi := Real.pi_pos
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  rw [slantLog, slantArg, Complex.arg_exp_ofReal_mul_I_mul (fun h ↦ by simp [h] at hx)
    ⟨by linarith, by linarith⟩, add_sub_cancel_right, Complex.log]

theorem slantCpow_of_exp_pi_div_four_mul_I_mul_eq {x : ℂ} {ρ φ : ℝ} (hρ : 0 < ρ) (hφ₁ : -π < φ)
    (hφ₂ : φ ≤ π) (hx : exp ((π / 4 : ℝ) * I) * x = (ρ : ℂ) * exp ((φ : ℝ) * I)) (u : ℂ) :
    slantCpow x u = (ρ : ℂ) ^ u * exp ((φ - π / 4 : ℝ) * I * u) := by
  rw [slantCpow, hx, Complex.ofReal_mul_exp_mul_I_cpow hρ hφ₁ hφ₂ u, ← mul_assoc,
    mul_comm (exp (-(((π / 4 : ℝ) : ℂ) * I * u))) ((ρ : ℂ) ^ u), mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

theorem slantCpow_ofReal {r : ℝ} (hr : 0 < r) (s : ℂ) : slantCpow (r : ℂ) s = (r : ℂ) ^ s := by
  have hpi := Real.pi_pos
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hr (φ := π / 4) (by linarith) (by linarith)
    (mul_comm _ _) s, sub_self, Complex.ofReal_zero, zero_mul, zero_mul, exp_zero, mul_one]

theorem slantCpow_ofReal_mul_exp_pi_div_four_mul_I {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    slantCpow ((ρ : ℂ) * exp ((π / 4 : ℝ) * I)) u = (ρ : ℂ) ^ u * exp ((π / 4 : ℝ) * I * u) := by
  have hpi := Real.pi_pos
  have hrot : exp ((π / 4 : ℝ) * I) * ((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = (ρ : ℂ) * exp ((π / 2 : ℝ) * I) := by
    rw [show ((π / 2 : ℝ) : ℂ) * I = (π : ℂ) / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
    linear_combination (ρ : ℂ) * Complex.exp_pi_div_four_mul_I_mul_self
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hρ (by linarith) (by linarith) hrot u,
    show π / 2 - π / 4 = π / 4 by ring]

theorem slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I {ρ : ℝ} (hρ : 0 < ρ) (u : ℂ) :
    slantCpow (-((ρ : ℂ) * exp ((π / 4 : ℝ) * I))) u
      = (ρ : ℂ) ^ u * exp ((-(3 * π / 4) : ℝ) * I * u) := by
  have hpi := Real.pi_pos
  have hrot : exp ((π / 4 : ℝ) * I) * -((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = (ρ : ℂ) * exp ((-(π / 2) : ℝ) * I) := by
    rw [show ((-(π / 2) : ℝ) : ℂ) * I = -((π : ℂ) / 2 * I) by push_cast; ring, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
    linear_combination (-(ρ : ℂ)) * Complex.exp_pi_div_four_mul_I_mul_self
  rw [slantCpow_of_exp_pi_div_four_mul_I_mul_eq hρ (by linarith) (by linarith) hrot u,
    show -(π / 2) - π / 4 = -(3 * π / 4) by ring]

theorem differentiableAt_slantCpow (s : ℂ) {x : ℂ} (hx : exp ((π / 4 : ℝ) * I) * x ∈ slitPlane) :
    DifferentiableAt ℂ (fun y ↦ slantCpow y s) x :=
  (((by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ exp ((π / 4 : ℝ) * I) * y) x).cpow
    (by fun_prop) hx).const_mul _)

theorem norm_slantCpow {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    ‖slantCpow x s‖ = ‖x‖ ^ s.re / Real.exp (slantArg x * s.im) := by
  have hre : (-(((π / 4 : ℝ) : ℂ) * I * s)).re = π / 4 * s.im := by
    simp [Complex.mul_re, Complex.mul_im]

  rw [slantCpow, norm_mul, Complex.norm_cpow_of_ne_zero (mul_ne_zero (exp_ne_zero _) hx),
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, hre, slantArg, sub_mul,
    Real.exp_sub]
  field_simp

theorem slantArg_line {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) = Real.arctan ((a + 2 * w) / a) - π / 4 := by
  have hre : (exp ((π / 4 : ℝ) * I) * line a w).re = Real.sqrt 2 / 2 * a := by
    rw [exp_pi_div_four_mul_I_mul_line]; simp
  have him : (exp ((π / 4 : ℝ) * I) * line a w).im = Real.sqrt 2 / 2 * (a + 2 * w) := by
    rw [exp_pi_div_four_mul_I_mul_line]; simp
  rw [slantArg, Complex.arg_eq_arctan (by rw [hre]; positivity), hre, him,
    mul_div_mul_left _ _ (by positivity : Real.sqrt 2 / 2 ≠ 0)]

theorem abs_slantArg_line_lt {a : ℝ} (ha : 0 < a) (w : ℝ) : |slantArg (line a w)| < 3 * π / 4 := by
  rw [slantArg_line ha, abs_lt]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((a + 2 * w) / a)],
    by linarith [Real.arctan_lt_pi_div_two ((a + 2 * w) / a), Real.pi_pos]⟩

theorem slantArg_line_mul_im_le (s : ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) * s.im ≤ 3 * π * |s.im| / 4 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  nlinarith [(abs_slantArg_line_lt ha w).le, abs_nonneg s.im, abs_nonneg (slantArg (line a w))]

theorem continuous_slantLog_line {a : ℝ} (ha0 : 0 < a) :
    Continuous fun w : ℝ ↦ slantLog (line a w) := by
  have hlog : Continuous fun w : ℝ ↦ Real.log ‖line a w‖ :=
    continuous_iff_continuousAt.2 fun w ↦
      (continuous_line a).norm.continuousAt.log (norm_ne_zero_iff.2 (line_ne_zero ha0.ne' w))
  simp only [slantLog, slantArg_line ha0]
  fun_prop

theorem norm_slantLog_line_le {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖slantLog (line a w)‖ ≤ |Real.log (a / Real.sqrt 2)| + a + 3 * π / 4 + 2 * |w| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_log_norm_line_le ha0 w, (abs_slantArg_line_lt ha0 w).le]

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Integral.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex MeasureTheory

open scoped Real

namespace Complex

theorem norm_two_mul_I_mul (z : ℂ) : ‖2 * I * z‖ = 2 * ‖z‖ := by simp

theorem norm_one_add_I_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : α → ℂ) : ‖(1 + I) * ∫ w, F w ∂μ‖ ≤ Real.sqrt 2 * ∫ w, ‖F w‖ ∂μ := by
  rw [norm_mul, norm_one_add_I]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Real.sqrt_nonneg 2)

end Complex

namespace Zeta.RiemannSiegel

noncomputable def integrand (s x : ℂ) : ℂ :=
  slantCpow x (-s) * kernel x

noncomputable def contourIntegrand (s : ℂ) (a w : ℝ) : ℂ :=
  integrand s (line a w)

theorem norm_contourIntegrand (s : ℂ) (a w : ℝ) :
    ‖contourIntegrand s a w‖
      = ‖slantCpow (line a w) (-s) * exp (π * I * line a w ^ 2)‖ /
        (2 * ‖sin (π * line a w)‖) := by
  rw [contourIntegrand, integrand, kernel_eq_div_two_mul_I_mul_sin, ← mul_div_assoc, norm_div,
    norm_two_mul_I_mul]

theorem norm_contourIntegrand_eq_exp (s : ℂ) {a : ℝ} (ha0 : 0 < a) (w : ℝ) :
    ‖contourIntegrand s a w‖
      = Real.exp (Real.log ‖line a w‖ * (-s).re + slantArg (line a w) * s.im) *
        (Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖)) := by
  have hx0 : line a w ≠ 0 := line_ne_zero ha0.ne' w
  rw [norm_contourIntegrand, norm_mul, norm_slantCpow hx0, Complex.norm_exp_pi_mul_I_mul_sq,
    line_re, line_im, Real.rpow_def_of_pos (norm_pos_iff.2 hx0), Complex.neg_im, mul_neg,
    Real.exp_neg (slantArg (line a w) * s.im), div_inv_eq_mul,
    ← Real.exp_add (Real.log ‖line a w‖ * (-s).re) (slantArg (line a w) * s.im)]
  ring

theorem continuous_contourIntegrand (s : ℂ) {a : ℝ} (ha0 : 0 < a)
    (hsin : ∀ w : ℝ, sin (π * line a w) ≠ 0) : Continuous (contourIntegrand s a) := by
  have hline := continuous_line a
  have hrot : Continuous fun w : ℝ ↦ exp ((π / 4 : ℝ) * I) * line a w := continuous_const.mul hline
  have hpow : Continuous fun w : ℝ ↦ (exp ((π / 4 : ℝ) * I) * line a w) ^ (-s) :=
    hrot.cpow continuous_const fun w ↦ mem_slitPlane_iff.2 <| Or.inl <| by
      rw [re_exp_pi_div_four_mul_I_mul_line]
      exact div_pos ha0 (Real.sqrt_pos.2 two_pos)
  have hker : Continuous fun w : ℝ ↦ kernel (line a w) := by
    simp only [kernel_eq_div_two_mul_I_mul_sin]
    exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by simpa [I_ne_zero] using hsin w
  unfold contourIntegrand integrand slantCpow
  exact (continuous_const.mul hpow).mul hker

theorem norm_contourIntegrand_le_exp {s : ℂ} {a c σ τ : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) (hσ : |s.re| ≤ σ) (hτ : |s.im| ≤ τ) (w : ℝ) :
    ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * τ / 4 + (|Real.log (a / Real.sqrt 2)| + a) * σ + 2 * σ ^ 2 / π +
          π * a ^ 2) / (2 * c) * Real.exp (-(π / 2) * w ^ 2) := by
  have hpi := Real.pi_pos
  set L : ℝ := |Real.log (a / Real.sqrt 2)|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans hσ
  have habs : |Real.log ‖line a w‖| ≤ L + a + 2 * |w| := abs_log_norm_line_le ha0 w

  have harg : slantArg (line a w) * s.im ≤ 3 * π * τ / 4 :=
    (slantArg_line_mul_im_le s ha0 w).trans (by gcongr)
  have hlog : Real.log ‖line a w‖ * (-s).re ≤ (L + a) * σ + 2 * σ ^ 2 / π + π / 2 * w ^ 2 := by
    have h1 : Real.log ‖line a w‖ * (-s).re ≤ |Real.log ‖line a w‖| * |s.re| := by
      simpa [abs_mul] using le_abs_self (Real.log ‖line a w‖ * (-s).re)
    have h2 : |Real.log ‖line a w‖| * |s.re| ≤ (L + a + 2 * |w|) * σ :=
      (mul_le_mul_of_nonneg_right habs (abs_nonneg _)).trans (by gcongr)

    have h3 : 2 * σ * |w| ≤ π / 2 * w ^ 2 + 2 * σ ^ 2 / π := by
      rw [← sq_abs w, ← sub_nonneg, show π / 2 * |w| ^ 2 + 2 * σ ^ 2 / π - 2 * σ * |w|
        = (π * |w| - 2 * σ) ^ 2 / (2 * π) by field_simp; ring]
      positivity
    nlinarith [h1, h2, h3]
  have hgauss : -(2 * π * (a + w) * w) ≤ π * a ^ 2 - π * w ^ 2 := by
    nlinarith [sq_nonneg (a + w)]
  rw [norm_contourIntegrand_eq_exp s ha0, ← mul_div_assoc, div_mul_eq_mul_div, ← Real.exp_add,
    ← Real.exp_add]
  gcongr Real.exp ?_ / ?_ <;> linarith [hsin w]

theorem integrable_contourIntegrand (s : ℂ) {a c : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) : Integrable (contourIntegrand s a) := by
  have hsin0 : ∀ w : ℝ, sin (π * line a w) ≠ 0 := fun w ↦
    norm_pos_iff.1 (lt_of_lt_of_le hc (hsin w))
  exact Integrable.mono' ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < π / 2)).const_mul _)
    (continuous_contourIntegrand s ha0 hsin0).aestronglyMeasurable
    (.of_forall (norm_contourIntegrand_le_exp ha0 hc hsin le_rfl le_rfl))

theorem integrable_contourIntegrand_of_le_half (s : ℂ) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Integrable (contourIntegrand s a) :=
  integrable_contourIntegrand s ha0 (c := min (1 / 2) (a / Real.sqrt 2))
    (lt_min (by norm_num) (by positivity))
    fun w ↦ (min_le_min le_rfl (norm_line_ge a w)).trans (norm_sin_pi_mul_line_ge_min ha0.le ha w)

theorem norm_kernel_line_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) (w : ℝ) :
    ‖kernel (line a w)‖
      ≤ Real.exp (π * a ^ 2) / (Real.sqrt 2 * a) * Real.exp (-(π * w ^ 2)) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt' one_pos).2 (by norm_num)

  have hlow : a / Real.sqrt 2 ≤ ‖sin (π * line a w)‖ :=
    le_trans (le_min (by rw [div_le_iff₀ h2]; nlinarith) (norm_line_ge a w))
      (norm_sin_pi_mul_line_ge_min ha0.le ha w)
  rw [kernel_eq_div_two_mul_I_mul_sin, norm_div, Complex.norm_exp_pi_mul_I_mul_sq, line_re,
    line_im, Complex.norm_two_mul_I_mul,
    show Real.exp (π * a ^ 2) / (Real.sqrt 2 * a) * Real.exp (-(π * w ^ 2))
      = Real.exp (π * a ^ 2 + -(π * w ^ 2)) / (2 * (a / Real.sqrt 2)) by
      rw [Real.exp_add, show 2 * (a / Real.sqrt 2) = 2 / Real.sqrt 2 * a by ring, Real.div_sqrt]
      ring]
  gcongr
  nlinarith [sq_nonneg (a + w), Real.pi_pos]

noncomputable def slantIntegral (f : ℂ → ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, f (line a w)

noncomputable def contourIntegral (s : ℂ) (a : ℝ) : ℂ :=
  (1 + I) * ∫ w : ℝ, contourIntegrand s a w

theorem contourIntegral_eq_slantIntegral (s : ℂ) (a : ℝ) :
    contourIntegral s a = slantIntegral (integrand s) a :=
  rfl

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Entire.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

theorem hasDerivAt_contourIntegrand {a : ℝ} (ha0 : 0 < a) (s : ℂ) (w : ℝ) :
    HasDerivAt (fun u ↦ contourIntegrand u a w)
      (-slantLog (line a w) * contourIntegrand s a w) s := by

  have hexp : ∀ u : ℂ, contourIntegrand u a w
      = exp (-u * slantLog (line a w)) * kernel (line a w) := fun u ↦ by
    rw [contourIntegrand, integrand, slantCpow_eq_exp_mul_slantLog (line_ne_zero ha0.ne' w)]
  simp only [hexp]
  exact (((hasDerivAt_neg' (𝕜 := ℂ) s).mul_const (slantLog (line a w))).cexp.mul_const
    (kernel (line a w))).congr_deriv (by ring)

theorem differentiable_contourIntegral {a c : ℝ} (ha0 : 0 < a) (hc : 0 < c)
    (hsin : ∀ w : ℝ, c ≤ ‖sin (π * line a w)‖) :
    Differentiable ℂ fun s ↦ contourIntegral s a := by
  have hsin0 : ∀ w : ℝ, sin (π * line a w) ≠ 0 := fun w ↦
    norm_pos_iff.1 (lt_of_lt_of_le hc (hsin w))
  intro s₀
  simp only [contourIntegral]

  obtain ⟨M, hMle⟩ : ∃ M : ℝ, ∀ s : ℂ, |s.re| ≤ |s₀.re| + 1 → |s.im| ≤ |s₀.im| + 1 →
      ∀ w : ℝ, ‖contourIntegrand s a w‖ ≤ M * Real.exp (-(π / 2) * w ^ 2) :=
    ⟨_, fun _ ↦ norm_contourIntegrand_le_exp ha0 hc hsin⟩

  obtain ⟨N, hN0, hNle⟩ : ∃ N : ℝ, 0 < N ∧ ∀ w : ℝ, ‖slantLog (line a w)‖ ≤ N + 2 * |w| :=
    ⟨_, by positivity, norm_slantLog_line_le ha0⟩
  have hint : Integrable fun w : ℝ ↦ Real.exp (-(π / 2) * w ^ 2) * (M * N + 2 * M * |w|) := by
    simpa using integrable_exp_neg_mul_sq_mul_poly (by positivity) (M * N) (2 * M) 0 0
  have hbound : ∀ w : ℝ, ∀ s ∈ Metric.ball s₀ 1,
      ‖-slantLog (line a w) * contourIntegrand s a w‖
        ≤ Real.exp (-(π / 2) * w ^ 2) * (M * N + 2 * M * |w|) := by
    intro w s hs
    have hd : ‖s - s₀‖ ≤ 1 := by rw [Metric.mem_ball, Complex.dist_eq] at hs; exact hs.le
    have hre : |s.re| ≤ |s₀.re| + 1 := sub_le_iff_le_add'.1 <|
      ((abs_sub_abs_le_abs_sub s.re s₀.re).trans
        (by simpa using Complex.abs_re_le_norm (s - s₀))).trans hd
    have him : |s.im| ≤ |s₀.im| + 1 := sub_le_iff_le_add'.1 <|
      ((abs_sub_abs_le_abs_sub s.im s₀.im).trans
        (by simpa using Complex.abs_im_le_norm (s - s₀))).trans hd
    rw [norm_mul, norm_neg]
    calc ‖slantLog (line a w)‖ * ‖contourIntegrand s a w‖
        ≤ (N + 2 * |w|) * (M * Real.exp (-(π / 2) * w ^ 2)) :=
          mul_le_mul (hNle w) (hMle s hre him w) (norm_nonneg _) (by linarith [abs_nonneg w])
      _ = _ := by ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := s₀)
    (F := fun (s : ℂ) (w : ℝ) ↦ contourIntegrand s a w)
    (F' := fun (s : ℂ) (w : ℝ) ↦ -slantLog (line a w) * contourIntegrand s a w)
    (bound := fun w ↦ Real.exp (-(π / 2) * w ^ 2) * (M * N + 2 * M * |w|))
    (s := Metric.ball s₀ 1) (Metric.ball_mem_nhds s₀ one_pos)
    (Filter.Eventually.of_forall fun s ↦
      (continuous_contourIntegrand s ha0 hsin0).aestronglyMeasurable)
    (integrable_contourIntegrand s₀ ha0 hc hsin)
    (((continuous_slantLog_line ha0).neg.mul
      (continuous_contourIntegrand s₀ ha0 hsin0)).aestronglyMeasurable)
    (Filter.Eventually.of_forall hbound)
    hint
    (Filter.Eventually.of_forall fun w s _ ↦
      hasDerivAt_contourIntegrand ha0 s w)).2.differentiableAt.const_mul (1 + I)

theorem differentiable_contourIntegral_of_le_half {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Differentiable ℂ fun s ↦ contourIntegral s a :=
  differentiable_contourIntegral ha0 (c := min (1 / 2) (a / Real.sqrt 2))
    (lt_min (by norm_num) (by positivity))
    fun w ↦ (min_le_min le_rfl (norm_line_ge a w)).trans
      (norm_sin_pi_mul_line_ge_min ha0.le ha w)

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/Analysis/SpecialFunctions/GammaIntegral.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Filter MeasureTheory Set Topology

open scoped Real

namespace Real

theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {c δ : ℝ} (hc : -1 < c) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ c * exp (-δ * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hc one_pos hδ

end Real

namespace Complex

theorem integrableOn_cpow_mul_exp_neg_mul_Ioi {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-(b * t))) (Ioi 0) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : (-1 : ℝ) < a.re - 1) hb).mono'
    (ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (fun t ht ↦ ?_) (by fun_prop))
      measurableSet_Ioi) ?_
  · exact (continuousAt_ofReal_cpow_const t (a - 1) (Or.inr (mem_Ioi.1 ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (mem_Ioi.1 ht), norm_exp]
    simp [mul_re, neg_mul]

theorem integral_cpow_mul_exp_neg_mul_Ioi' {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * exp (-(b * t)) = (1 / b) ^ a * Gamma a := by
  set F : ℂ → ℂ := fun z ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * exp (-(z * t)) with hF
  set G : ℂ → ℂ := fun z ↦ (1 / z) ^ a * Gamma a with hG
  have hUopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re

  have hFdiff : ∀ z ∈ {z : ℂ | 0 < z.re}, DifferentiableAt ℂ F z := by
    intro b₀ hb₀
    have hb₀' : 0 < b₀.re := hb₀
    have hδ : 0 < b₀.re / 2 := by positivity
    have hball : ∀ z ∈ Metric.ball b₀ (b₀.re / 2), b₀.re / 2 ≤ z.re := by
      intro z hz
      have h1 : |(z - b₀).re| ≤ ‖z - b₀‖ := abs_re_le_norm _
      have h2 : ‖z - b₀‖ < b₀.re / 2 := by simpa [dist_eq] using hz
      have h3 : |z.re - b₀.re| < b₀.re / 2 := by simpa [sub_re] using h1.trans_lt h2
      linarith [(abs_lt.1 h3).1]
    have hbound := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : (-1 : ℝ) < a.re) hδ
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (F := fun (z : ℂ) (t : ℝ) ↦ (t : ℂ) ^ (a - 1) * exp (-(z * t)))
      (F' := fun (z : ℂ) (t : ℝ) ↦ -(t : ℂ) * ((t : ℂ) ^ (a - 1) * exp (-(z * t))))
      (x₀ := b₀) (bound := fun t : ℝ ↦ t ^ a.re * Real.exp (-(b₀.re / 2) * t))
      (Metric.ball_mem_nhds b₀ hδ)
      (eventually_of_mem (Metric.ball_mem_nhds b₀ hδ) fun z hz ↦
        MeasureTheory.Integrable.aestronglyMeasurable
          (integrableOn_cpow_mul_exp_neg_mul_Ioi ha (lt_of_lt_of_le hδ (hball z hz))))
      (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hb₀')
      (continuous_ofReal.neg.aestronglyMeasurable.mul
        (integrableOn_cpow_mul_exp_neg_mul_Ioi ha hb₀').aestronglyMeasurable)
      ?_ hbound ?_
    · exact key.2.differentiableAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht0 : (0 : ℝ) < t := mem_Ioi.1 ht
      have h1 : t * t ^ (a.re - 1) = t ^ a.re := by
        rw [mul_comm, ← Real.rpow_add_one ht0.ne']
        congr 1
        ring
      have h2 : (-(z * (t : ℂ))).re = -(z.re * t) := by simp [mul_re]
      rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        norm_cpow_eq_rpow_re_of_pos ht0, norm_exp, h2, sub_re, one_re, ← mul_assoc, h1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht0.le _)
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hball z hz) ht0.le)
    · filter_upwards with t z _
      have h0 : HasDerivAt (fun z : ℂ ↦ z * (t : ℂ)) ((t : ℂ)) z := by
        simpa using (hasDerivAt_id z).mul_const ((t : ℂ))
      exact ((h0.neg.cexp).const_mul ((t : ℂ) ^ (a - 1))).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
  have hGdiff : ∀ z ∈ {z : ℂ | 0 < z.re}, DifferentiableAt ℂ G z := by
    intro b₀ hb₀
    have hb₀' : 0 < b₀.re := hb₀
    have hne : b₀ ≠ 0 := fun h ↦ by simp [h] at hb₀'
    have hslit : (1 / b₀) ∈ slitPlane := by
      refine mem_slitPlane_iff.2 (Or.inl ?_)
      rw [one_div, inv_re]
      exact div_pos hb₀' (normSq_pos.2 hne)
    exact ((differentiableAt_const 1 |>.div differentiableAt_id hne).cpow_const hslit).mul_const _
  have hFan : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (hFdiff z hz).differentiableWithinAt) hUopen
  have hGan : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦ (hGdiff z hz).differentiableWithinAt) hUopen

  have hone : (1 : ℂ) = ((1 : ℝ) : ℂ) := by norm_num
  have hagree : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨u, huopen, h1u, hus⟩ := hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 huopen 1 h1u
    have hr : (0 : ℝ) < 1 + ε / 2 := by linarith
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hus ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, hone, dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        show (1 + ε / 2 - 1 : ℝ) = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith
    · simp only [mem_compl_iff, mem_singleton_iff, hone, ofReal_inj]
      intro hcon
      linarith
    · simp only [hF, hG]
      exact integral_cpow_mul_exp_neg_mul_Ioi ha hr
  exact hFan.eqOn_of_preconnected_of_frequently_eq hGan
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) hagree hb

theorem integral_cpow_neg_mul_exp_neg_mul_Ioi {s b : ℂ} (hs : s.re < 1) (hb : 0 < b.re) :
    ∫ ρ : ℝ in Ioi 0, (ρ : ℂ) ^ (-s) * exp (-(b * ρ)) = Gamma (1 - s) * b ^ (s - 1) := by
  have ha : 0 < (1 - s).re := by simpa using hs
  have harg : b.arg ≠ π := fun h ↦ absurd (arg_eq_pi_iff.1 h).1 (not_lt.2 hb.le)
  have hpow : (1 / b) ^ (1 - s) = b ^ (s - 1) := by
    rw [one_div, inv_cpow _ _ harg, ← cpow_neg, neg_sub]
  calc ∫ ρ : ℝ in Ioi 0, (ρ : ℂ) ^ (-s) * exp (-(b * ρ))
      = (1 / b) ^ (1 - s) * Gamma (1 - s) := by
        simpa only [show (1 - s) - 1 = -s by ring] using integral_cpow_mul_exp_neg_mul_Ioi' ha hb
    _ = Gamma (1 - s) * b ^ (s - 1) := by rw [hpow]; ring

end Complex

namespace Real

theorem integral_rpow_neg_mul_exp_neg_mul_Ioi {c r : ℝ} (hc : c < 1) (hr : 0 < r) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (-c) * exp (-(r * ρ)) = Gamma (1 - c) * r ^ (c - 1) := by
  have hint : ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (-(c : ℂ)) * Complex.exp (-((r : ℂ) * ρ))
      = ((∫ ρ in Ioi (0 : ℝ), ρ ^ (-c) * exp (-(r * ρ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ0 : (0 : ℝ) < ρ := hρ
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hρ0.le, Complex.ofReal_exp]
    push_cast
    ring
  have h := Complex.integral_cpow_neg_mul_exp_neg_mul_Ioi (s := (c : ℂ)) (b := (r : ℂ))
    (by simpa using hc) (by simpa using hr)
  rw [hint, show (1 : ℂ) - (c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    show (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hr.le,
    ← Complex.ofReal_mul] at h
  exact_mod_cast h

end Real
end

-- Adapted from Zeta/RiemannSiegel/Hankel.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def hankelIntegrand (s : ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ (-s) * exp (-(π * (ρ : ℂ) ^ 2)) / sin (π * ρ * exp ((π / 4 : ℝ) * I))

noncomputable def hankelIntegral (s : ℂ) : ℂ :=
  ∫ ρ in Set.Ioi (0 : ℝ), hankelIntegrand s ρ

theorem norm_sin_pi_mul_ray_ge' {ρ : ℝ} (hρ : 0 ≤ ρ) :
    π * ρ / Real.sqrt 2 ≤ ‖sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))‖ := by
  have h := sinh_le_norm_sin_pi_mul_line 0 (ρ / Real.sqrt 2)
  rw [line_zero, show (Real.sqrt 2 * (ρ / Real.sqrt 2) : ℝ) = ρ by
      field_simp, ← mul_assoc, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ / Real.sqrt 2),
    ← mul_div_assoc] at h
  exact (Real.self_le_sinh_iff.2 (by positivity)).trans h

theorem continuousOn_hankelIntegrand (s : ℂ) :
    ContinuousOn (hankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  have hsin : ∀ ρ ∈ Set.Ioi (0 : ℝ), sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I)) ≠ 0 :=
    fun ρ (hρ : (0 : ℝ) < ρ) ↦
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (norm_sin_pi_mul_ray_ge' hρ.le))
  refine ContinuousOn.div (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop) hsin
  exact ContinuousOn.cpow (by fun_prop) continuousOn_const fun ρ hρ ↦
    mem_slitPlane_iff.2 (Or.inl (by simpa using hρ))

theorem norm_hankelIntegrand_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖hankelIntegrand s ρ‖ ≤ Real.sqrt 2 / π * (ρ ^ (-s.re - 1) * Real.exp (-π * ρ ^ 2)) := by
  have hden := norm_sin_pi_mul_ray_ge' hρ.le
  rw [hankelIntegrand, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ,
    show (-((π : ℂ) * (ρ : ℂ) ^ 2)) = (((-π * ρ ^ 2 : ℝ)) : ℂ) by push_cast; ring,
    Complex.norm_exp, Complex.ofReal_re, Complex.neg_re]
  calc ρ ^ (-s.re) * Real.exp (-π * ρ ^ 2) / ‖sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))‖
      ≤ ρ ^ (-s.re) * Real.exp (-π * ρ ^ 2) / (π * ρ / Real.sqrt 2) := by gcongr
    _ = Real.sqrt 2 / π * (ρ ^ (-s.re - 1) * Real.exp (-π * ρ ^ 2)) := by
        rw [Real.rpow_sub hρ, Real.rpow_one]
        field_simp

theorem integrableOn_hankelIntegrand {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (hankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos
      (by linarith : (-1 : ℝ) < -s.re - 1)).const_mul (Real.sqrt 2 / π))
    ((continuousOn_hankelIntegrand s).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using norm_hankelIntegrand_le s hρ

theorem exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq (ρ : ℝ) :
    exp ((π : ℂ) * I * ((ρ : ℂ) * exp ((π / 4 : ℝ) * I)) ^ 2) = exp (-(π * (ρ : ℂ) ^ 2)) := by
  congr 1
  linear_combination ((π : ℂ) * I * (ρ : ℂ) ^ 2) * Complex.exp_pi_div_four_mul_I_mul_self
    + ((π : ℂ) * (ρ : ℂ) ^ 2) * Complex.I_sq

theorem integrand_ofReal_mul_exp_pi_div_four_mul_I (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    integrand s ((ρ : ℂ) * exp ((π / 4 : ℝ) * I))
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) * hankelIntegrand s ρ := by
  rw [integrand, kernel_eq_div_two_mul_I_mul_sin,
    slantCpow_ofReal_mul_exp_pi_div_four_mul_I hρ (-s),
    exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq,
    show ((π / 4 : ℝ) : ℂ) * I * (-s) = ((-(π / 4) : ℝ) : ℂ) * I * s by push_cast; ring,
    hankelIntegrand, mul_assoc ((π : ℂ)) ((ρ : ℂ))]
  field_simp

theorem integrand_neg_ofReal_mul_exp_pi_div_four_mul_I (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    integrand s (-((ρ : ℂ) * exp ((π / 4 : ℝ) * I)))
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) * hankelIntegrand s ρ := by
  rw [integrand, slantCpow_neg_ofReal_mul_exp_pi_div_four_mul_I hρ (-s),
    show ((-(3 * π / 4) : ℝ) : ℂ) * I * (-s) = ((3 * π / 4 : ℝ) : ℂ) * I * s by push_cast; ring,
    kernel_neg, kernel_eq_div_two_mul_I_mul_sin,
    exp_pi_mul_I_mul_ofReal_mul_exp_pi_div_four_mul_I_sq, hankelIntegrand,
    mul_assoc ((π : ℂ)) ((ρ : ℂ))]
  field_simp

theorem contourIntegrand_zero_of_pos (s : ℂ) {w : ℝ} (hw : 0 < w) :
    contourIntegrand s 0 w
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) * hankelIntegrand s (Real.sqrt 2 * w) := by
  rw [contourIntegrand, line_zero]
  exact integrand_ofReal_mul_exp_pi_div_four_mul_I s (mul_pos (Real.sqrt_pos.2 two_pos) hw)

theorem contourIntegrand_zero_of_neg (s : ℂ) {w : ℝ} (hw : w < 0) :
    contourIntegrand s 0 w
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) * hankelIntegrand s (Real.sqrt 2 * -w) := by
  rw [contourIntegrand, line_zero,
    show ((Real.sqrt 2 * w : ℝ) : ℂ) = -(((Real.sqrt 2 * -w : ℝ)) : ℂ) by push_cast; ring, neg_mul]
  exact integrand_neg_ofReal_mul_exp_pi_div_four_mul_I s
    (mul_pos (Real.sqrt_pos.2 two_pos) (neg_pos.2 hw))

theorem integrableOn_hankelIntegrand_comp_mul_left {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (fun w : ℝ ↦ hankelIntegrand s (Real.sqrt 2 * w)) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_Ioi_comp_mul_left_iff (hankelIntegrand s) 0 (Real.sqrt_pos.2 two_pos)).2
    (by simpa using integrableOn_hankelIntegrand hs)

theorem integrableOn_contourIntegrand_zero_Ioi {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (contourIntegrand s 0) (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun ((integrableOn_hankelIntegrand_comp_mul_left hs).const_mul _)
    (fun _ hw ↦ (contourIntegrand_zero_of_pos s hw).symm) measurableSet_Ioi

theorem integrableOn_contourIntegrand_zero_Iic {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (contourIntegrand s 0) (Set.Iic (0 : ℝ)) := by
  have hneg : IntegrableOn (fun w : ℝ ↦ hankelIntegrand s (Real.sqrt 2 * -w))
      (Set.Iio (0 : ℝ)) := by
    simpa using (integrableOn_hankelIntegrand_comp_mul_left hs).comp_neg
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  exact IntegrableOn.congr_fun (hneg.const_mul _)
    (fun w hw ↦ (contourIntegrand_zero_of_neg s hw).symm) measurableSet_Iio

theorem integrable_contourIntegrand_zero {s : ℂ} (hs : s.re < 0) :
    Integrable (contourIntegrand s 0) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨integrableOn_contourIntegrand_zero_Iic hs, integrableOn_contourIntegrand_zero_Ioi hs⟩

theorem contourIntegral_zero_eq_neg_exp_mul_sin_mul_hankelIntegral {s : ℂ} (hs : s.re < 0) :
    contourIntegral s 0
      = -(exp ((π / 4 : ℝ) * I * (1 + s)) * sin ((π : ℂ) * s / 2)) * hankelIntegral s := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs2.ne'

  have hscale : ∀ c : ℂ, (∫ w in Set.Ioi (0 : ℝ), c * hankelIntegrand s (Real.sqrt 2 * w))
      = c * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := fun c ↦ by
    rw [integral_const_mul, integral_comp_mul_left_Ioi (hankelIntegrand s) 0 hs2, mul_zero,
      Complex.real_smul, hankelIntegral]
    push_cast
    ring
  have hIoi : (∫ w in Set.Ioi (0 : ℝ), contourIntegrand s 0 w)
      = exp ((-(π / 4) : ℝ) * I * s) / (2 * I) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ contourIntegrand_zero_of_pos s hw]
    exact hscale _
  have hIic : (∫ w in Set.Iic (0 : ℝ), contourIntegrand s 0 w)
      = -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I)) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) := by
    have hflip := integral_comp_neg_Ioi (0 : ℝ) (contourIntegrand s 0)
    rw [neg_zero] at hflip
    rw [← hflip, setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      simpa only [neg_neg] using contourIntegrand_zero_of_neg s (neg_lt_zero.2 hw)]
    exact hscale _

  have hsum : exp ((-(π / 4) : ℝ) * I * s) / (2 * I) + -(exp ((3 * π / 4 : ℝ) * I * s) / (2 * I))
      = -(exp ((π / 4 : ℝ) * I * s) * sin ((π : ℂ) * s / 2)) := by
    rw [show ((-(π / 4) : ℝ) : ℂ) * I * s
        = ((π / 4 : ℝ) : ℂ) * I * s + -((π : ℂ) * s / 2 * I) by push_cast; ring,
      show ((3 * π / 4 : ℝ) : ℂ) * I * s
        = ((π / 4 : ℝ) : ℂ) * I * s + (π : ℂ) * s / 2 * I by push_cast; ring,
      exp_add, exp_add, ← sub_eq_add_neg, div_sub_div_same, ← mul_sub,
      div_eq_iff (by simp : (2 * I : ℂ) ≠ 0)]
    linear_combination (-exp (((π / 4 : ℝ) : ℂ) * I * s)) *
      Complex.exp_mul_I_sub_exp_neg_mul_I ((π : ℂ) * s / 2)

  have hrot : (1 + I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = exp ((π / 4 : ℝ) * I) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 :=
      mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [inv_eq_one_div, mul_one_div, div_eq_iff hne, Complex.exp_pi_div_four_mul_I]
    push_cast
    linear_combination (-(1 : ℂ) / 2 - I / 2) * h2
  rw [contourIntegral, ← intervalIntegral.integral_Iic_add_Ioi
      (integrableOn_contourIntegrand_zero_Iic hs) (integrableOn_contourIntegrand_zero_Ioi hs),
    hIic, hIoi,
    show ((π / 4 : ℝ) : ℂ) * I * (1 + s) = ((π / 4 : ℝ) : ℂ) * I + ((π / 4 : ℝ) : ℂ) * I * s by
      ring, exp_add]
  linear_combination
    ((1 + I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hankelIntegral s) * hsum
      - (exp (((π / 4 : ℝ) : ℂ) * I * s) * sin ((π : ℂ) * s / 2) * hankelIntegral s) * hrot

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Shift.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Asymptotics Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

theorem norm_exp_neg_pi_div_four_mul_I : ‖exp (-((π / 4 : ℝ) * I))‖ = 1 := by
  rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def rotatedFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I)) * f (exp (-((π / 4 : ℝ) * I)) * z)

theorem rotatedFun_exp_mul (f : ℂ → ℂ) (x : ℂ) :
    rotatedFun f (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x := by
  rw [rotatedFun, ← mul_assoc, exp_neg_pi_div_four_mul_I_mul_exp, one_mul]

theorem norm_rotatedFun (f : ℂ → ℂ) (z : ℂ) :
    ‖rotatedFun f z‖ = ‖f (exp (-((π / 4 : ℝ) * I)) * z)‖ := by
  rw [rotatedFun, norm_mul, norm_exp_neg_pi_div_four_mul_I, one_mul]

theorem differentiableAt_rotatedFun {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (exp (-((π / 4 : ℝ) * I)) * z)) :
    DifferentiableAt ℂ (rotatedFun f) z :=
  (hf.comp z (by fun_prop)).const_mul _

theorem tendsto_nhdsWithin_exp_neg_pi_div_four_mul_I (w : ℂ) :
    Tendsto (fun z : ℂ ↦ exp (-((π / 4 : ℝ) * I)) * z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * w)) (𝓝[≠] w) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := ((by fun_prop : Continuous fun z : ℂ ↦ exp (-((π / 4 : ℝ) * I)) * z)).tendsto
      (exp ((π / 4 : ℝ) * I) * w)
    rw [← mul_assoc, exp_neg_pi_div_four_mul_I_mul_exp, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    exact fun hcon ↦
      hz (by rw [← hcon, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul])

theorem tendsto_sub_mul_rotatedFun {f : ℂ → ℂ} {n : ℤ} {R : ℂ}
    (h : Tendsto (fun x ↦ (x - n) * f x) (𝓝[≠] (n : ℂ)) (𝓝 R)) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedFun f z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * (n : ℂ))) (𝓝 R) := by
  refine Tendsto.congr (fun z ↦ ?_)
    (h.comp (tendsto_nhdsWithin_exp_neg_pi_div_four_mul_I (n : ℂ)))
  simp only [Function.comp_apply, rotatedFun]
  linear_combination (f (exp (-((π / 4 : ℝ) * I)) * z) * (n : ℂ)) *
    exp_neg_pi_div_four_mul_I_mul_exp

noncomputable def rotatedIntegrand (s : ℂ) : ℂ → ℂ := rotatedFun (integrand s)

theorem rotatedIntegrand_exp_mul (s x : ℂ) :
    rotatedIntegrand s (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * integrand s x :=
  rotatedFun_exp_mul _ _

theorem differentiableAt_integrand (s : ℂ) {x : ℂ} (hx : exp ((π / 4 : ℝ) * I) * x ∈ slitPlane)
    (hn : ∀ n : ℤ, x ≠ n) : DifferentiableAt ℂ (integrand s) x :=
  (differentiableAt_slantCpow (-s) hx).mul (differentiableAt_kernel hn)

theorem differentiableAt_rotatedIntegrand (s : ℂ) {z : ℂ} (hz : 0 < z.re)
    (hn : ∀ n : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * n) :
    DifferentiableAt ℂ (rotatedIntegrand s) z := by
  have hzz : exp ((π / 4 : ℝ) * I) * (exp (-((π / 4 : ℝ) * I)) * z) = z := by
    rw [← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]
  exact differentiableAt_rotatedFun (differentiableAt_integrand s
    (mem_slitPlane_iff.2 (Or.inl (by rwa [hzz]))) fun n hcon ↦ hn n (by rw [← hzz, hcon]))

theorem tendsto_sub_mul_integrand (s : ℂ) {n : ℤ} (hn : 0 < n) :
    Tendsto (fun x ↦ (x - n) * integrand s x) (𝓝[≠] (n : ℂ))
      (𝓝 ((n : ℂ) ^ (-s) / (2 * π * I))) := by
  have hcast : ((n : ℤ) : ℂ) = (((n : ℝ)) : ℂ) := (Complex.ofReal_intCast n).symm
  have hrpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hre : exp ((π / 4 : ℝ) * I) * ((n : ℤ) : ℂ) ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [hcast, re_exp_pi_div_four_mul_I_mul_ofReal]
    positivity
  rw [show ((n : ℂ) ^ (-s) : ℂ) = slantCpow ((n : ℤ) : ℂ) (-s) from by
    rw [hcast]; exact (slantCpow_ofReal hrpos (-s)).symm, div_eq_mul_one_div]
  refine Tendsto.congr (fun x ↦ ?_)
    ((((differentiableAt_slantCpow (-s) hre).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds).mul (tendsto_sub_mul_kernel n))
  rw [integrand]; ring

theorem tendsto_sub_mul_rotatedIntegrand (s : ℂ) {n : ℤ} (hn : 0 < n) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedIntegrand s z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * n)) (𝓝 ((n : ℂ) ^ (-s) / (2 * π * I))) :=
  tendsto_sub_mul_rotatedFun (tendsto_sub_mul_integrand s hn)

theorem norm_integrand_le (s : ℂ) {x : ℂ} (hx : 0 < (exp ((π / 4 : ℝ) * I) * x).re)
    (h1 : 1 ≤ ‖x‖) (h2 : Real.sqrt 2 / 2 ≤ |x.im|) :
    ‖integrand s x‖ ≤ Real.exp (‖x‖ * |s.re| + 3 * π * |s.im| / 4 - 2 * π * x.re * x.im) := by
  have hxpos : (0 : ℝ) < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.1 hxpos

  have hsin : (1 : ℝ) ≤ ‖sin ((π : ℂ) * x)‖ := Complex.one_le_norm_sin_pi_mul h2

  have hnorm : ‖integrand s x‖
      = Real.exp (Real.log ‖x‖ * (-s).re + slantArg x * s.im) *
        (Real.exp (-(2 * π * x.re * x.im)) / (2 * ‖sin (π * x)‖)) := by
    rw [integrand, norm_mul, norm_slantCpow hx0, kernel_eq_div_two_mul_I_mul_sin, norm_div,
      Complex.norm_exp_pi_mul_I_mul_sq,
      show ‖(2 : ℂ) * I * sin ((π : ℂ) * x)‖ = 2 * ‖sin ((π : ℂ) * x)‖ by simp,
      Real.rpow_def_of_pos hxpos, Complex.neg_im, mul_neg,
      Real.exp_neg (slantArg x * s.im), div_inv_eq_mul,
      ← Real.exp_add (Real.log ‖x‖ * (-s).re) (slantArg x * s.im)]

  have hlog : Real.log ‖x‖ * (-s).re ≤ ‖x‖ * |s.re| := by
    have hre : (-s).re ≤ |s.re| := by simpa using neg_le_abs s.re
    nlinarith [Real.log_nonneg h1, Real.log_le_self hxpos.le, abs_nonneg s.re]

  have harg : slantArg x * s.im ≤ 3 * π * |s.im| / 4 := by
    have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
    have hb : |slantArg x| ≤ 3 * π / 4 := by
      rw [slantArg, abs_le]; constructor <;> linarith
    nlinarith [le_abs_self (slantArg x * s.im), abs_mul (slantArg x) s.im, abs_nonneg s.im,
      abs_nonneg (slantArg x), mul_le_mul_of_nonneg_right hb (abs_nonneg s.im)]
  rw [hnorm]
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (by linarith))
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem le_abs_im_of_im_eq_mul {z : ℂ} {c d : ℝ} (hc : 0 ≤ c) (hz : z.im = c * d)
    (hd : 1 ≤ |d|) : c ≤ |z.im| := by
  rw [hz, abs_mul, abs_of_nonneg hc]
  exact le_mul_of_one_le_right hc hd

private theorem norm_rotatedIntegrand_le (s : ℂ) {ξ y : ℝ} (hξ : 0 < ξ) (h1 : 1 ≤ |y|)
    (h2 : 1 ≤ |y - ξ|) :
    ‖rotatedIntegrand s ((ξ : ℂ) + (y : ℂ) * I)‖
      ≤ Real.exp ((ξ + |y|) * |s.re| + 3 * π * |s.im| / 4 + π * ξ ^ 2 - π * |y| ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set x : ℂ := exp (-((π / 4 : ℝ) * I)) * ((ξ : ℂ) + (y : ℂ) * I) with hxdef
  have hxre : x.re = Real.sqrt 2 / 2 * (ξ + y) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_re]; simp
  have hxim : x.im = Real.sqrt 2 / 2 * (y - ξ) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_im]; simp
  have hrot : exp ((π / 4 : ℝ) * I) * x = (ξ : ℂ) + (y : ℂ) * I := by
    rw [hxdef, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]
  have hnx : ‖x‖ = ‖(ξ : ℂ) + (y : ℂ) * I‖ := by
    rw [hxdef, norm_mul, norm_exp_neg_pi_div_four_mul_I, one_mul]
  have hnx1 : 1 ≤ ‖x‖ := by
    refine h1.trans (hnx ▸ ?_)
    simpa using Complex.abs_im_le_norm ((ξ : ℂ) + (y : ℂ) * I)
  have hnx2 : ‖x‖ ≤ ξ + |y| := by
    rw [hnx]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [abs_of_pos hξ]
  have hxim2 := le_abs_im_of_im_eq_mul (by positivity) hxim h2
  have hbound := norm_integrand_le s (by rw [hrot]; simpa using hξ) hnx1 hxim2
  refine le_trans ?_ (hbound.trans (Real.exp_le_exp.2 ?_))
  · rw [rotatedIntegrand, norm_rotatedFun, ← hxdef]
  · have hprod : 2 * π * x.re * x.im = π * |y| ^ 2 - π * ξ ^ 2 := by
      rw [hxre, hxim, sq_abs]
      linear_combination (π * (y ^ 2 - ξ ^ 2) / 2) * hs2
    rw [hprod]
    nlinarith [abs_nonneg s.re]

theorem tendsto_HIntegral_of_norm_le {F : ℂ → ℂ} {β α c C₀ C₁ T : ℝ} (hβα : β ≤ α) (hc : 0 < c)
    (hb : ∀ ξ y : ℝ, β ≤ ξ → ξ ≤ α → T ≤ |y| →
      ‖F ((ξ : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (C₀ + C₁ * |y| - c * y ^ 2))
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral F β α (y H)) atTop (𝓝 0) := by

  have hbound : ∀ H : ℝ, T ≤ |y H| →
      ‖HIntegral F β α (y H)‖ ≤ Real.exp (C₀ + C₁ * |y H| - c * |y H| ^ 2) * |α - β| := by
    intro H hH
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ξ hξ ↦ ?_
    rw [Set.uIoc_of_le hβα, Set.mem_Ioc] at hξ
    rw [sq_abs]
    exact hb ξ (y H) hξ.1.le hξ.2 hH

  have hφ0 : Tendsto (fun u : ℝ ↦ Real.exp (C₀ + C₁ * u - c * u ^ 2) * |α - β|) atTop (𝓝 0) := by
    have hlin : Tendsto (fun u : ℝ ↦ C₁ - c * u) atTop atBot := by
      have h1 : Tendsto (fun u : ℝ ↦ c * u) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hc tendsto_id
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop C₁ (tendsto_neg_atTop_atBot.comp h1)
    have hquad : Tendsto (fun u : ℝ ↦ C₀ + C₁ * u - c * u ^ 2) atTop atBot := by
      refine Tendsto.congr (fun u ↦ ?_)
        (tendsto_atBot_add_const_left atTop C₀ (tendsto_id.atTop_mul_atBot₀ hlin))
      simp only [id_eq]; ring
    simpa using (Real.tendsto_exp_comp_nhds_zero.2 hquad).mul_const |α - β|
  refine squeeze_zero_norm' ?_ (hφ0.comp hy)
  filter_upwards [hy.eventually_ge_atTop T] with H hH using hbound H hH

theorem tendsto_HIntegral_rotatedIntegrand (s : ℂ) {β α : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral (rotatedIntegrand s) β α (y H)) atTop (𝓝 0) := by
  refine tendsto_HIntegral_of_norm_le (C₀ := α * |s.re| + 3 * π * |s.im| / 4 + π * α ^ 2)
    (C₁ := |s.re|) (T := α + 1) hβα Real.pi_pos (fun ξ u hξ1 hξ2 hu ↦ ?_) hy
  have hξ0 : 0 < ξ := hβ.trans_le hξ1
  have h1 : 1 ≤ |u| := by linarith
  have h2 : 1 ≤ |u - ξ| := by
    linarith [abs_sub_abs_le_abs_sub u ξ, abs_of_nonneg hξ0.le]
  refine (norm_rotatedIntegrand_le s hξ0 h1 h2).trans (Real.exp_le_exp.2 ?_)
  have hsq : ξ ^ 2 ≤ α ^ 2 := by nlinarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right hξ2 (abs_nonneg s.re),
    mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

private theorem div_sqrt_two (x : ℝ) : x / Real.sqrt 2 = Real.sqrt 2 / 2 * x := by
  rw [div_eq_iff (Real.sqrt_pos.2 two_pos).ne']
  linear_combination (-(x / 2)) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem VIntegral_eq_intervalIntegral_line {F f : ℂ → ℂ}
    (hF : ∀ x : ℂ, F (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x) (a H : ℝ) :
    VIntegral F (a / Real.sqrt 2) (-H) H
      = (1 + I) * ∫ w in (-(H / Real.sqrt 2) - a / 2)..(H / Real.sqrt 2 - a / 2), f (line a w) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqC : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hsq
  have hend1 : Real.sqrt 2 * (-(H / Real.sqrt 2) - a / 2) + a / Real.sqrt 2 = -H := by
    rw [div_sqrt_two H, div_sqrt_two a]; linear_combination (-(H / 2)) * hsq
  have hend2 : Real.sqrt 2 * (H / Real.sqrt 2 - a / 2) + a / Real.sqrt 2 = H := by
    rw [div_sqrt_two H, div_sqrt_two a]; linear_combination (H / 2) * hsq
  have hpt : ∀ w : ℝ,
      F (((a / Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 * w + a / Real.sqrt 2 : ℝ) : ℂ) * I)
        = exp (-((π / 4 : ℝ) * I)) * f (line a w) := by
    intro w
    rw [show ((a / Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 * w + a / Real.sqrt 2 : ℝ) : ℂ) * I
        = exp ((π / 4 : ℝ) * I) * line a w from by
      rw [exp_pi_div_four_mul_I_mul_line, div_sqrt_two a]; push_cast; ring, hF]
  have hsub := intervalIntegral.smul_integral_comp_mul_add
    (a := -(H / Real.sqrt 2) - a / 2) (b := H / Real.sqrt 2 - a / 2)
    (fun y : ℝ ↦ F ((a / Real.sqrt 2 : ℝ) + (y : ℝ) * I))
    (Real.sqrt 2) (a / Real.sqrt 2)
  rw [hend1, hend2] at hsub
  rw [VIntegral, ← hsub]
  simp only [hpt, intervalIntegral.integral_const_mul, Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [exp_neg_pi_div_four_mul_I]
  push_cast
  linear_combination ((I + 1) / 2) * hsqC - (((Real.sqrt 2 : ℝ) : ℂ) ^ 2 / 2) * Complex.I_sq

theorem VIntegral_rotatedIntegrand (s : ℂ) (a H : ℝ) :
    VIntegral (rotatedIntegrand s) (a / Real.sqrt 2) (-H) H
      = (1 + I) * ∫ w in (-(H / Real.sqrt 2) - a / 2)..(H / Real.sqrt 2 - a / 2),
          contourIntegrand s a w :=
  VIntegral_eq_intervalIntegral_line (rotatedIntegrand_exp_mul s) a H

theorem tendsto_VIntegral_nhds_slantIntegral {F f : ℂ → ℂ}
    (hF : ∀ x : ℂ, F (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x) {a : ℝ}
    (hint : Integrable fun w : ℝ ↦ f (line a w)) :
    Tendsto (fun H : ℝ ↦ VIntegral F (a / Real.sqrt 2) (-H) H) atTop (𝓝 (slantIntegral f a)) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hdiv : Tendsto (fun H : ℝ ↦ H / Real.sqrt 2) atTop atTop :=
    tendsto_id.atTop_div_const hs2
  simp only [VIntegral_eq_intervalIntegral_line hF, slantIntegral]
  refine Filter.Tendsto.const_mul _
    (MeasureTheory.intervalIntegral_tendsto_integral hint ?_ ?_)
  · simpa [sub_eq_add_neg] using
      tendsto_atBot_add_const_right atTop (-(a / 2)) (tendsto_neg_atTop_atBot.comp hdiv)
  · simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(a / 2)) hdiv

theorem tendsto_VIntegral_rotatedIntegrand (s : ℂ) {a : ℝ}
    (hint : Integrable (contourIntegrand s a)) :
    Tendsto (fun H : ℝ ↦ VIntegral (rotatedIntegrand s) (a / Real.sqrt 2) (-H) H) atTop
      (𝓝 (contourIntegral s a)) :=
  tendsto_VIntegral_nhds_slantIntegral (rotatedIntegrand_exp_mul s) hint

theorem tendsto_RectangleIntegral_of_tendsto {F : ℂ → ℂ} {β α : ℝ} {A B : ℂ}
    (h1 : Tendsto (fun H : ℝ ↦ HIntegral F β α (-H)) atTop (𝓝 0))
    (h2 : Tendsto (fun H : ℝ ↦ HIntegral F β α H) atTop (𝓝 0))
    (h3 : Tendsto (fun H : ℝ ↦ VIntegral F α (-H) H) atTop (𝓝 A))
    (h4 : Tendsto (fun H : ℝ ↦ VIntegral F β (-H) H) atTop (𝓝 B)) :
    Tendsto (fun H : ℝ ↦ RectangleIntegral F ((β : ℂ) - (H : ℂ) * I) ((α : ℂ) + (H : ℂ) * I))
      atTop (𝓝 (A - B)) := by
  have h5 := ((h1.sub h2).add h3).sub h4
  simp only [sub_zero, zero_add] at h5
  refine Tendsto.congr (fun H ↦ ?_) h5
  simp [RectangleIntegral]

theorem tendsto_RectangleIntegral_rotatedIntegrand (s : ℂ) {a b : ℝ} (hb0 : 0 < b / Real.sqrt 2)
    (hba : b / Real.sqrt 2 ≤ a / Real.sqrt 2) (hia : Integrable (contourIntegrand s a))
    (hib : Integrable (contourIntegrand s b)) :
    Tendsto (fun H : ℝ ↦ RectangleIntegral (rotatedIntegrand s)
      (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I) (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I))
      atTop (𝓝 (contourIntegral s a - contourIntegral s b)) :=
  tendsto_RectangleIntegral_of_tendsto
    (tendsto_HIntegral_rotatedIntegrand s hb0 hba (y := fun H : ℝ ↦ -H)
      (by simpa using tendsto_abs_atTop_atTop))
    (tendsto_HIntegral_rotatedIntegrand s hb0 hba (y := fun H : ℝ ↦ H) tendsto_abs_atTop_atTop)
    (tendsto_VIntegral_rotatedIntegrand s hia) (tendsto_VIntegral_rotatedIntegrand s hib)

theorem slantIntegral_sub_slantIntegral_of_pole {f F : ℂ → ℂ} {n : ℤ} {R : ℂ} (hn : 0 < n)
    (hF : ∀ x : ℂ, F (exp ((π / 4 : ℝ) * I) * x) = exp (-((π / 4 : ℝ) * I)) * f x)
    (hdiff : ∀ z : ℂ, 0 < z.re → (∀ k : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * k) →
      DifferentiableAt ℂ F z)
    (hpole : Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * F z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * (n : ℂ))) (𝓝 R))
    (hH1 : Tendsto (fun H : ℝ ↦ HIntegral F (((n : ℝ) - 1 / 2) / Real.sqrt 2)
      (((n : ℝ) + 1 / 2) / Real.sqrt 2) (-H)) atTop (𝓝 0))
    (hH2 : Tendsto (fun H : ℝ ↦ HIntegral F (((n : ℝ) - 1 / 2) / Real.sqrt 2)
      (((n : ℝ) + 1 / 2) / Real.sqrt 2) H) atTop (𝓝 0))
    (hia : Integrable fun w : ℝ ↦ f (line ((n : ℝ) + 1 / 2) w))
    (hib : Integrable fun w : ℝ ↦ f (line ((n : ℝ) - 1 / 2) w)) :
    slantIntegral f ((n : ℝ) + 1 / 2) - slantIntegral f ((n : ℝ) - 1 / 2) = 2 * π * I * R := by
  have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n : ℤ) : ℂ) = (((n : ℝ)) : ℂ) := (Complex.ofReal_intCast n).symm
  set b : ℝ := (n : ℝ) - 1 / 2 with hbdef
  set a : ℝ := (n : ℝ) + 1 / 2 with hadef
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have hβ0 : 0 < b / Real.sqrt 2 := div_pos hb0 hs2
  have hβα : b / Real.sqrt 2 < a / Real.sqrt 2 := by
    rw [div_lt_div_iff_of_pos_right hs2, hbdef, hadef]; linarith
  set p : ℂ := exp ((π / 4 : ℝ) * I) * (n : ℂ) with hpdef
  have hpre : p.re = (n : ℝ) / Real.sqrt 2 := by
    rw [hpdef, hcast, re_exp_pi_div_four_mul_I_mul_ofReal]
  have hpim : p.im = (n : ℝ) / Real.sqrt 2 := by
    rw [hpdef, hcast, exp_pi_div_four_mul_I, div_sqrt_two]
    simp [Complex.mul_im]

  have hstrip : ∀ k : ℤ, b / Real.sqrt 2 ≤ (exp ((π / 4 : ℝ) * I) * (k : ℂ)).re →
      (exp ((π / 4 : ℝ) * I) * (k : ℂ)).re ≤ a / Real.sqrt 2 → k = n := by
    intro k h1 h2
    rw [← Complex.ofReal_intCast k,
      re_exp_pi_div_four_mul_I_mul_ofReal, div_le_div_iff_of_pos_right hs2] at h1 h2
    rw [hbdef] at h1
    rw [hadef] at h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hk : ((k : ℝ)) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
      linarith
    · have hk : ((n : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
      linarith

  have key : ∀ᶠ H : ℝ in atTop,
      RectangleIntegral F (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I)
          (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I) = 2 * π * I * R := by
    filter_upwards [eventually_gt_atTop ((n : ℝ) / Real.sqrt 2)] with H hH
    set z : ℂ := ((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I with hzdef
    set w : ℂ := ((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I with hwdef
    have hzre : z.re = b / Real.sqrt 2 := by rw [hzdef]; simp
    have hzim : z.im = -H := by rw [hzdef]; simp
    have hwre : w.re = a / Real.sqrt 2 := by rw [hwdef]; simp
    have hwim : w.im = H := by rw [hwdef]; simp
    have hH0 : 0 < H := lt_trans (by positivity) hH
    have hzw1 : z.re ≤ w.re := by rw [hzre, hwre]; exact hβα.le
    have hzw2 : z.im ≤ w.im := by rw [hzim, hwim]; linarith
    have hnhds : Rectangle z w ∈ 𝓝 p := by
      have hHn : (0 : ℝ) < (n : ℝ) / Real.sqrt 2 := by positivity
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, hzre, hzim, hwre, hwim,
        Set.uIoo_of_le hβα.le, Set.uIoo_of_le (by linarith : (-H : ℝ) ≤ H),
        Set.mem_Ioo, Set.mem_Ioo, hpre, hpim]
      refine ⟨⟨?_, ?_⟩, by linarith, hH⟩
      · rw [div_lt_div_iff_of_pos_right hs2, hbdef]; linarith
      · rw [div_lt_div_iff_of_pos_right hs2, hadef]; linarith
    have hrect : HolomorphicOn F (Rectangle z w \ {p}) := by
      intro ζ hζ
      obtain ⟨hr1, hr2, -, -⟩ := (mem_Rect hzw1 hzw2 ζ).1 hζ.1
      rw [hzre] at hr1
      rw [hwre] at hr2
      refine (hdiff ζ (lt_of_lt_of_le hβ0 hr1) ?_).differentiableWithinAt
      intro k hk
      refine hζ.2 (Set.mem_singleton_iff.2 ?_)
      rw [hk, hstrip k (by rw [← hk]; exact hr1) (by rw [← hk]; exact hr2), ← hpdef]

    have hballholo : HolomorphicOn F (Metric.ball p (1 / 2) \ {p}) := by
      intro ζ hζ
      have hd : ‖ζ - p‖ < 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_ball.1 hζ.1
      refine (hdiff ζ ?_ ?_).differentiableWithinAt
      · have h2 : p.re - ζ.re ≤ ‖ζ - p‖ := by
          linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (ζ - p)), Complex.sub_re ζ p]
        have h4 : (1 : ℝ) / Real.sqrt 2 ≤ (n : ℝ) / Real.sqrt 2 := by gcongr
        have h5 : (1 : ℝ) / 2 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ hs2]; linarith
        rw [hpre] at h2
        linarith
      · intro k hk
        have hne : k ≠ n := fun h ↦ hζ.2 (Set.mem_singleton_iff.2 (by rw [hk, h, hpdef]))
        have h1 : (1 : ℝ) ≤ ‖(k : ℂ) - (n : ℂ)‖ := by
          rw [← Int.cast_sub k n, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        have h2 : ‖ζ - p‖ = ‖(k : ℂ) - (n : ℂ)‖ := by
          rw [hk, hpdef, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        linarith
    obtain ⟨V, hV, hbdd⟩ :=
      ResidueOfTendsTo (Metric.ball_mem_nhds p (by norm_num)) hballholo hpole
    obtain ⟨C, hC⟩ := hbdd
    have hnear : (F - fun t ↦ R / (t - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
      refine Asymptotics.isBigO_iff.2 ⟨C, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with ζ h1 h2
      simpa [div_eq_mul_inv] using hC ⟨ζ, ⟨h1, h2⟩, rfl⟩
    have hres := ResidueTheoremOnRectangleWithSimplePole' hzw1 hzw2 hnhds hrect hnear
    rw [RectangleIntegral', smul_eq_mul] at hres
    field_simp at hres
    linear_combination hres

  have hlim := tendsto_RectangleIntegral_of_tendsto hH1 hH2
    (tendsto_VIntegral_nhds_slantIntegral hF hia) (tendsto_VIntegral_nhds_slantIntegral hF hib)
  have hconst : Tendsto (fun H : ℝ ↦ RectangleIntegral F
      (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I) (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I))
      atTop (𝓝 (2 * π * I * R)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [key] with H hH using hH.symm
  exact (tendsto_nhds_unique hconst hlim).symm

theorem contourIntegral_sub_contourIntegral_eq_cpow_neg (s : ℂ) {n : ℤ} (hn : 0 < n) :
    contourIntegral s ((n : ℝ) + 1 / 2) - contourIntegral s ((n : ℝ) - 1 / 2)
      = (n : ℂ) ^ (-s) := by
  have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb0 : 0 < (n : ℝ) - 1 / 2 := by linarith
  have ha0 : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hβ0 : 0 < ((n : ℝ) - 1 / 2) / Real.sqrt 2 := div_pos hb0 hs2
  have hβα : ((n : ℝ) - 1 / 2) / Real.sqrt 2 ≤ ((n : ℝ) + 1 / 2) / Real.sqrt 2 := by
    rw [div_le_div_iff_of_pos_right hs2]; linarith
  have hbhalf : (n : ℝ) - 1 / 2 = ((n - 1 : ℤ) : ℝ) + 1 / 2 := by push_cast; ring
  have hahalf : (n : ℝ) + 1 / 2 = ((n : ℤ) : ℝ) + 1 / 2 := rfl
  have hkey := slantIntegral_sub_slantIntegral_of_pole (f := integrand s) hn
    (rotatedIntegrand_exp_mul s) (fun z hz hk ↦ differentiableAt_rotatedIntegrand s hz hk)
    (tendsto_sub_mul_rotatedIntegrand s hn)
    (tendsto_HIntegral_rotatedIntegrand s hβ0 hβα (y := fun H : ℝ ↦ -H)
      (by simpa using tendsto_abs_atTop_atTop))
    (tendsto_HIntegral_rotatedIntegrand s hβ0 hβα (y := fun H : ℝ ↦ H) tendsto_abs_atTop_atTop)
    (integrable_contourIntegrand s ha0 (by positivity) (norm_sin_pi_mul_line_ge hahalf))
    (integrable_contourIntegrand s hb0 (by positivity) (norm_sin_pi_mul_line_ge hbhalf))
  rw [contourIntegral_eq_slantIntegral, contourIntegral_eq_slantIntegral, hkey]
  field_simp

theorem contourIntegral_sub_contourIntegral_eq_sum_cpow_neg (s : ℂ) {j k : ℕ} (hjk : j ≤ k) :
    contourIntegral s ((k : ℝ) + 1 / 2) - contourIntegral s ((j : ℝ) + 1 / 2)
      = ∑ i ∈ Finset.Ioc j k, (i : ℂ) ^ (-s) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep :=
      contourIntegral_sub_contourIntegral_eq_cpow_neg s (n := (k : ℤ) + 1) (by positivity)
    push_cast at hstep
    rw [show ((k : ℝ) + 1 - 1 / 2) = (k : ℝ) + 1 / 2 from by ring] at hstep
    rw [Finset.sum_Ioc_succ_top hk, ← ih]
    push_cast
    linear_combination hstep

theorem sum_cpow_neg_eq_contourIntegral_sub_contourIntegral (s : ℂ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (i : ℂ) ^ (-s)
      = contourIntegral s ((k : ℝ) + 1 / 2) - contourIntegral s (1 / 2) := by
  have h := contourIntegral_sub_contourIntegral_eq_sum_cpow_neg s (Nat.zero_le k)
  rw [Nat.cast_zero, zero_add] at h
  rw [show Finset.Icc 1 k = Finset.Ioc 0 k from Finset.Icc_succ_left_eq_Ioc _ _]
  exact h.symm

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Deform.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

theorem contourIntegral_eq_contourIntegral_of_le_half (s : ℂ) {a b : ℝ} (hb0 : 0 < b)
    (hba : b ≤ a) (ha : a ≤ 1 / 2) : contourIntegral s a = contourIntegral s b := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have ha0 : 0 < a := hb0.trans_le hba
  have hβ0 : 0 < b / Real.sqrt 2 := div_pos hb0 hs2
  have hβα : b / Real.sqrt 2 ≤ a / Real.sqrt 2 := by gcongr

  have key : ∀ᶠ H : ℝ in atTop, RectangleIntegral (rotatedIntegrand s)
      (((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I)
      (((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I) = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
    set z : ℂ := ((b / Real.sqrt 2 : ℝ) : ℂ) - (H : ℂ) * I with hzdef
    set w : ℂ := ((a / Real.sqrt 2 : ℝ) : ℂ) + (H : ℂ) * I with hwdef
    have hzre : z.re = b / Real.sqrt 2 := by rw [hzdef]; simp
    have hwre : w.re = a / Real.sqrt 2 := by rw [hwdef]; simp
    have hzw2 : z.im ≤ w.im := by rw [hzdef, hwdef]; simpa using (by linarith : -H ≤ H)
    refine HolomorphicOn.vanishesOnRectangle (U := Rectangle z w) (fun ζ hζ ↦ ?_) subset_rfl
    obtain ⟨hr1, hr2, -, -⟩ := (mem_Rect (by rw [hzre, hwre]; exact hβα) hzw2 ζ).1 hζ
    rw [hzre] at hr1; rw [hwre] at hr2
    refine (differentiableAt_rotatedIntegrand s (hβ0.trans_le hr1) fun k hk ↦ ?_)
      |>.differentiableWithinAt

    have hkre : (k : ℝ) / Real.sqrt 2 = ζ.re := by
      rw [hk, ← Complex.ofReal_intCast, re_exp_pi_div_four_mul_I_mul_ofReal]
    have hk1 : b ≤ (k : ℝ) := (div_le_div_iff_of_pos_right hs2).1 (by rw [hkre]; exact hr1)
    have hk2 : (k : ℝ) ≤ a := (div_le_div_iff_of_pos_right hs2).1 (by rw [hkre]; exact hr2)
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by exact_mod_cast hb0.trans_le hk1 : (0 : ℤ) < k)
    linarith

  have hlim := tendsto_RectangleIntegral_rotatedIntegrand s hβ0 hβα
    (integrable_contourIntegrand_of_le_half s ha0 ha)
    (integrable_contourIntegrand_of_le_half s hb0 (hba.trans ha))
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim
    (Tendsto.congr' (by filter_upwards [key] with H hH using hH.symm) tendsto_const_nhds))

theorem norm_contourIntegrand_le_of_le_half {s : ℂ} (hs : s.re ≤ 0) {a : ℝ} (ha0 : 0 < a)
    (ha : a ≤ 1 / 2) {w : ℝ} (hw : w ≠ 0) :
    ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * |s.im| / 4 + (-s.re + 1) / 2 + 1) *
          ((1 + |w| ^ (-s.re - 1)) *
            Real.exp (-(π * w ^ 2) + (2 * (-s.re) + 2 + π) * |w|)) := by
  have hpi := Real.pi_pos
  set p : ℝ := -s.re with hp
  have hp0 : (0 : ℝ) ≤ p := by rw [hp]; linarith
  have hw0 : (0 : ℝ) < |w| := abs_pos.2 hw
  have hxpos : (0 : ℝ) < ‖line a w‖ := norm_pos_iff.2 (line_ne_zero ha0.ne' w)
  have hwx : |w| ≤ ‖line a w‖ := by simpa using Complex.abs_im_le_norm (line a w)
  have hxub : ‖line a w‖ ≤ 1 / 2 + 2 * |w| := (norm_line_le ha0.le w).trans (by linarith)
  have hZ0 : (0 : ℝ) ≤ |w| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg w) _
  have hG0 : (0 : ℝ) < Real.exp (-(2 * π * w ^ 2) + π * |w|) := Real.exp_pos _

  have hquot : Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖)
      ≤ (1 + 1 / (2 * ‖line a w‖)) * Real.exp (-(2 * π * w ^ 2) + π * |w|) := by
    have hnum : Real.exp (-(2 * π * (a + w) * w)) ≤ Real.exp (-(2 * π * w ^ 2) + π * |w|) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg w),
        mul_le_mul_of_nonneg_left (neg_le_abs w) ha0.le])
    have hden : 1 / (2 * ‖sin (π * line a w)‖) ≤ 1 + 1 / (2 * ‖line a w‖) := by
      have hmin := norm_sin_pi_mul_line_ge_min ha0.le ha w
      have hinv : (0 : ℝ) ≤ 1 / (2 * ‖line a w‖) := by positivity
      rcases min_cases (1 / 2 : ℝ) ‖line a w‖ with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hmin
      · linarith [one_div_le_one_div_of_le one_pos
          (by linarith : (1 : ℝ) ≤ 2 * ‖sin (π * line a w)‖)]
      · linarith [one_div_le_one_div_of_le (by linarith)
          (by linarith : 2 * ‖line a w‖ ≤ 2 * ‖sin (π * line a w)‖)]
    rw [div_eq_mul_one_div]
    exact (mul_le_mul hnum hden (by positivity) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hmodulus : ‖contourIntegrand s a w‖
      ≤ Real.exp (3 * π * |s.im| / 4) *
        ((‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2) *
          Real.exp (-(2 * π * w ^ 2) + π * |w|)) := by
    have hrp : ‖line a w‖ ^ p * (1 + 1 / (2 * ‖line a w‖))
        = ‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2 := by
      rw [Real.rpow_sub hxpos, Real.rpow_one]
      field_simp
    rw [norm_contourIntegrand_eq_exp s ha0, Real.exp_add, ← Real.rpow_def_of_pos hxpos,
      Complex.neg_re, ← hp]
    calc ‖line a w‖ ^ p * Real.exp (slantArg (line a w) * s.im) *
          (Real.exp (-(2 * π * (a + w) * w)) / (2 * ‖sin (π * line a w)‖))
        ≤ ‖line a w‖ ^ p * Real.exp (3 * π * |s.im| / 4) *
          ((1 + 1 / (2 * ‖line a w‖)) * Real.exp (-(2 * π * w ^ 2) + π * |w|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (slantArg_line_mul_im_le s ha0 w)) (Real.rpow_nonneg hxpos.le _))
            hquot (by positivity) (by positivity)
      _ = _ := by rw [← hrp]; ring

  have hE1 : (1 : ℝ) ≤ Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) :=
    Real.one_le_exp (by nlinarith [abs_nonneg w])
  have hpow : ‖line a w‖ ^ p ≤ Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) := by
    rw [Real.rpow_def_of_pos hxpos]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_le_sub_one_of_pos hxpos, abs_nonneg w])
  have hpowSub : ‖line a w‖ ^ (p - 1)
      ≤ |w| ^ (p - 1) + Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) := by
    rcases le_or_gt 0 (p - 1) with hq | hq
    · have hpos : (0 : ℝ) < 1 / 2 + 2 * |w| := by positivity
      refine le_add_of_nonneg_of_le hZ0 ((Real.rpow_le_rpow hxpos.le hxub hq).trans ?_)
      rw [Real.rpow_def_of_pos hpos]
      exact Real.exp_le_exp.2 (by nlinarith [Real.log_le_sub_one_of_pos hpos, abs_nonneg w])
    · linarith [Real.rpow_le_rpow_of_nonpos hw0 hwx hq.le,
        (Real.exp_pos ((p + 1) * (1 / 2 + 2 * |w|))).le]

  have hbracket : ‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2
      ≤ (1 + |w| ^ (p - 1)) * (3 / 2 * Real.exp ((p + 1) * (1 / 2 + 2 * |w|))) := by
    nlinarith [hpow, hpowSub, mul_nonneg hZ0 (sub_nonneg.2 hE1)]

  have he : (3 : ℝ) / 2 ≤ Real.exp (1 + π * w ^ 2) := by
    linarith [Real.add_one_le_exp (1 + π * w ^ 2), mul_nonneg hpi.le (sq_nonneg w)]
  have hgauss : 3 / 2 * (Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) *
        Real.exp (-(2 * π * w ^ 2) + π * |w|))
      ≤ Real.exp ((p + 1) / 2 + 1) * Real.exp (-(π * w ^ 2) + (2 * p + 2 + π) * |w|) :=
    (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq
      (by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  rw [show 3 * π * |s.im| / 4 + (p + 1) / 2 + 1 = 3 * π * |s.im| / 4 + ((p + 1) / 2 + 1) by ring,
    Real.exp_add, mul_assoc]
  refine hmodulus.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  calc (‖line a w‖ ^ p + ‖line a w‖ ^ (p - 1) / 2) * Real.exp (-(2 * π * w ^ 2) + π * |w|)
      ≤ (1 + |w| ^ (p - 1)) * (3 / 2 * (Real.exp ((p + 1) * (1 / 2 + 2 * |w|)) *
          Real.exp (-(2 * π * w ^ 2) + π * |w|))) := by
        nlinarith [mul_le_mul_of_nonneg_right hbracket hG0.le]
    _ ≤ (1 + |w| ^ (p - 1)) * (Real.exp ((p + 1) / 2 + 1) *
          Real.exp (-(π * w ^ 2) + (2 * p + 2 + π) * |w|)) :=
        mul_le_mul_of_nonneg_left hgauss (by positivity)
    _ = _ := by ring

theorem contourIntegral_zero_eq_contourIntegral_half {s : ℂ} (hs : s.re < 0) :
    contourIntegral s 0 = contourIntegral s (1 / 2) := by
  let α : ℕ → ℝ := fun n ↦ 1 / 2 * (1 / ((n : ℝ) + 1))
  have hα0 : ∀ n, 0 < α n := fun n ↦ by positivity
  have hαle : ∀ n, α n ≤ 1 / 2 := fun n ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
    simpa [α] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hαtend : Tendsto α atTop (𝓝 0) := by
    simpa [α] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  have hne : ∀ᵐ w : ℝ, w ≠ 0 := by rw [ae_iff]; simp

  have hgint : Integrable fun w : ℝ ↦
      Real.exp (3 * π * |s.im| / 4 + (-s.re + 1) / 2 + 1) *
        ((1 + |w| ^ (-s.re - 1)) *
          Real.exp (-(π * w ^ 2) + (2 * (-s.re) + 2 + π) * |w|)) := by
    have h1 := integrable_exp_neg_pi_mul_sq_add_mul_abs (2 * (-s.re) + 2 + π)
    have h2 := integrable_rpow_abs_mul_exp_neg_pi_mul_sq_add_mul_abs
      (q := -s.re - 1) (by linarith) (2 * (-s.re) + 2 + π)
    refine ((h1.add h2).const_mul
      (Real.exp (3 * π * |s.im| / 4 + (-s.re + 1) / 2 + 1))).congr
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Pi.add_apply]
    ring

  have hlim : Tendsto (fun n : ℕ ↦ ∫ w : ℝ, contourIntegrand s (α n) w) atTop
      (𝓝 (∫ w : ℝ, contourIntegrand s 0 w)) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (integrable_contourIntegrand_of_le_half s (hα0 n) (hαle n)).aestronglyMeasurable)
      hgint (fun n ↦ ?_) ?_
    · filter_upwards [hne] with w hw using
        norm_contourIntegrand_le_of_le_half hs.le (hα0 n) (hαle n) hw
    · filter_upwards [hne] with w hw
      have hslit : exp ((π / 4 : ℝ) * I) * line 0 w ∈ slitPlane := by
        refine mem_slitPlane_iff.2 (Or.inr ?_)
        rw [exp_pi_div_four_mul_I_mul_line]
        simpa using mul_ne_zero (Real.sqrt_pos.2 two_pos).ne' hw
      have hnotInt : ∀ k : ℤ, line 0 w ≠ (k : ℂ) := fun k hk ↦
        hw (by simpa [line_im] using congrArg Complex.im hk)
      have hcont : ContinuousAt (integrand s) (line 0 w) :=
        (differentiableAt_integrand s hslit hnotInt).continuousAt
      have hline : Tendsto (fun n : ℕ ↦ line (α n) w) atTop (𝓝 (line 0 w)) :=
        ((by unfold line; fun_prop : Continuous fun t : ℝ ↦ line t w).tendsto 0).comp hαtend
      exact hcont.tendsto.comp hline
  have h1 : Tendsto (fun n : ℕ ↦ contourIntegral s (α n)) atTop (𝓝 (contourIntegral s 0)) := by
    simpa only [contourIntegral] using hlim.const_mul _
  refine tendsto_nhds_unique h1 (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards with n using
    contourIntegral_eq_contourIntegral_of_le_half s (hα0 n) (hαle n) le_rfl

theorem contourIntegral_half_eq_neg_exp_mul_sin_mul_hankelIntegral {s : ℂ} (hs : s.re < 0) :
    contourIntegral s (1 / 2)
      = -(exp ((π / 4 : ℝ) * I * (1 + s)) * sin ((π : ℂ) * s / 2)) * hankelIntegral s := by
  rw [← contourIntegral_zero_eq_contourIntegral_half hs]
  exact contourIntegral_zero_eq_neg_exp_mul_sin_mul_hankelIntegral hs

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Mirror.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def mirrorContourIntegral (s : ℂ) (a : ℝ) : ℂ :=
  starRingEnd ℂ (contourIntegral (starRingEnd ℂ s) a)

noncomputable def mirrorHankelIntegrand (s : ℂ) (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ (-s) * exp (-(π * (ρ : ℂ) ^ 2)) / sin (π * ρ * exp (-((π / 4 : ℝ) * I)))

noncomputable def mirrorHankelIntegral (s : ℂ) : ℂ :=
  starRingEnd ℂ (hankelIntegral (starRingEnd ℂ s))

theorem mirrorHankelIntegrand_eq_conj (s : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    mirrorHankelIntegrand s ρ = starRingEnd ℂ (hankelIntegrand (starRingEnd ℂ s) ρ) := by
  have hcpow : ((ρ : ℂ)) ^ (-s) = starRingEnd ℂ ((ρ : ℂ) ^ (-(starRingEnd ℂ s))) := by
    simpa [Complex.conj_ofReal] using Complex.conj_cpow (ρ : ℂ) (-s)
      (by rw [Complex.arg_ofReal_of_nonneg hρ]; exact fun h ↦ Real.pi_ne_zero h.symm)
  have hexp : exp (-((π : ℂ) * (ρ : ℂ) ^ 2))
      = starRingEnd ℂ (exp (-((π : ℂ) * (ρ : ℂ) ^ 2))) := by
    rw [← Complex.exp_conj]; simp
  have hsin : sin ((π : ℂ) * ρ * exp (-((π / 4 : ℝ) * I)))
      = starRingEnd ℂ (sin ((π : ℂ) * ρ * exp ((π / 4 : ℝ) * I))) := by
    rw [← Complex.sin_conj, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [mirrorHankelIntegrand, hankelIntegrand, map_div₀, map_mul, ← hcpow, ← hexp, ← hsin]

theorem integrableOn_mirrorHankelIntegrand {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (mirrorHankelIntegrand s) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_hankelIntegrand (s := starRingEnd ℂ s) (by simpa using hs)
  have heq : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      mirrorHankelIntegrand s ρ = starRingEnd ℂ (hankelIntegrand (starRingEnd ℂ s) ρ) :=
    fun ρ hρ ↦ mirrorHankelIntegrand_eq_conj s (le_of_lt hρ)
  refine Integrable.mono' h.norm ?_ ?_
  · refine (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using (heq ρ hρ).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using
      (heq ρ hρ ▸ (Complex.norm_conj _)).le

theorem mirrorHankelIntegral_eq_integral (s : ℂ) :
    mirrorHankelIntegral s = ∫ ρ in Set.Ioi (0 : ℝ), mirrorHankelIntegrand s ρ := by
  rw [mirrorHankelIntegral, hankelIntegral, ← integral_conj]
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦
    (mirrorHankelIntegrand_eq_conj s (le_of_lt hρ)).symm

theorem mirrorContourIntegral_one_sub_eq {s : ℂ} (hs : 1 < s.re) :
    mirrorContourIntegral (1 - s) (1 / 2)
      = -(exp (-((π / 4 : ℝ) * I * (2 - s))) * cos ((π : ℂ) * s / 2)) *
          mirrorHankelIntegral (1 - s) := by
  have hz : ((1 : ℂ) - (starRingEnd ℂ) s).re < 0 := by
    simp only [sub_re, one_re, conj_re]
    linarith
  have hexp : (starRingEnd ℂ) (exp ((π / 4 : ℝ) * I * (1 + ((1 : ℂ) - (starRingEnd ℂ) s))))
      = exp (-((π / 4 : ℝ) * I * (2 - s))) := by
    rw [← exp_conj]
    congr 1
    simp only [map_mul, map_add, map_one, map_sub, conj_conj, conj_I, conj_ofReal]
    ring
  have hsin : (starRingEnd ℂ) (sin ((π : ℂ) * ((1 : ℂ) - (starRingEnd ℂ) s) / 2))
      = cos ((π : ℂ) * s / 2) := by
    rw [← sin_conj, show (starRingEnd ℂ) ((π : ℂ) * ((1 : ℂ) - (starRingEnd ℂ) s) / 2)
        = (π : ℂ) / 2 - (π : ℂ) * s / 2 by
      simp only [map_div₀, map_mul, map_sub, map_one, conj_conj, conj_ofReal, map_ofNat]
      ring]
    exact sin_pi_div_two_sub _
  rw [mirrorContourIntegral, mirrorHankelIntegral, map_sub, map_one,
    contourIntegral_half_eq_neg_exp_mul_sin_mul_hankelIntegral hz, map_mul, map_neg, map_mul,
    hexp, hsin]

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Gaussian.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex MeasureTheory

open scoped Real

namespace Zeta.RiemannSiegel

theorem mul_pi_mul_I_mul_line_sub_sq (k : ℂ) (a : ℝ) (c : ℂ) (w : ℝ) :
    k * π * I * (line a w - c) ^ 2
      = -2 * k * π * (w : ℂ) ^ 2 + 2 * k * π * I * ((a : ℂ) - c) * (1 + I) * (w : ℂ)
        + k * π * I * ((a : ℂ) - c) ^ 2 := by
  simp only [line, Complex.ofReal_add]

  linear_combination (k * (π : ℂ) * (w : ℂ) ^ 2 * (I + 2)) * Complex.I_sq

theorem integrable_exp_mul_pi_mul_I_mul_line_sub_sq {k : ℝ} (hk : 0 < k) (a : ℝ) (c : ℂ) :
    Integrable fun w : ℝ ↦ exp ((k : ℂ) * π * I * (line a w - c) ^ 2) := by
  have hb : (-2 * (k : ℂ) * π).re < 0 := by simpa using mul_pos (mul_pos two_pos hk) Real.pi_pos
  exact (integrable_cexp_quadratic' hb _ _).congr
    (.of_forall fun w ↦ (congrArg exp (mul_pi_mul_I_mul_line_sub_sq k a c w)).symm)

theorem integral_exp_mul_pi_mul_I_mul_line_sub_sq {k : ℝ} (hk : 0 < k) (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp ((k : ℂ) * π * I * (line a w - c) ^ 2)
      = exp ((π / 4 : ℝ) * I) / (Real.sqrt k : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (-2 * (k : ℂ) * π).re < 0 := by simpa using mul_pos (mul_pos two_pos hk) Real.pi_pos
  have hval : (k : ℂ) * π * I * ((a : ℂ) - c) ^ 2
      - (2 * k * π * I * ((a : ℂ) - c) * (1 + I)) ^ 2 / (4 * (-2 * (k : ℂ) * π)) = 0 := by
    rw [show (2 * (k : ℂ) * π * I * ((a : ℂ) - c) * (1 + I)) ^ 2
        = -8 * (k : ℂ) ^ 2 * π ^ 2 * I * ((a : ℂ) - c) ^ 2 by

      linear_combination (4 * (k : ℂ) ^ 2 * (π : ℂ) ^ 2 * ((a : ℂ) - c) ^ 2 * (I ^ 2 + 2 * I)) *
        Complex.I_sq]
    field_simp
    ring
  have hhalf : ((π : ℂ) / -(-2 * (k : ℂ) * π)) ^ (1 / 2 : ℂ)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) / (Real.sqrt k : ℂ) := by
    rw [show (π : ℂ) / -(-2 * (k : ℂ) * π) = ((1 / (2 * k) : ℝ) : ℂ) by push_cast; field_simp,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
      ← Real.sqrt_eq_rpow, show Real.sqrt (1 / (2 * k)) = Real.sqrt 2 / 2 / Real.sqrt k by
        rw [show (1 : ℝ) / (2 * k) = (Real.sqrt 2 / 2 / Real.sqrt k) ^ 2 by
          rw [div_pow, div_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp, Real.sqrt_sq (by positivity)]]
    push_cast
    ring
  simp only [mul_pi_mul_I_mul_line_sub_sq]
  rw [integral_cexp_quadratic hb, hhalf, hval, exp_zero, mul_one, exp_pi_div_four_mul_I]
  push_cast
  ring

theorem integral_exp_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp (π * I * (line a w - c) ^ 2) = exp ((π / 4 : ℝ) * I) := by
  simpa using integral_exp_mul_pi_mul_I_mul_line_sub_sq one_pos a c

theorem integrable_exp_two_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    Integrable fun w : ℝ ↦ exp (2 * π * I * (line a w - c) ^ 2) := by
  simpa using integrable_exp_mul_pi_mul_I_mul_line_sub_sq two_pos a c

theorem integral_exp_two_pi_mul_I_mul_line_sub_sq (a : ℝ) (c : ℂ) :
    (1 + I) * ∫ w : ℝ, exp (2 * π * I * (line a w - c) ^ 2) = (1 + I) / 2 := by
  rw [← exp_pi_div_four_mul_I_div_sqrt_two]
  simpa using integral_exp_mul_pi_mul_I_mul_line_sub_sq two_pos a c

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Mordell.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex Filter MeasureTheory Topology

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def mordellIntegrand (u x : ℂ) : ℂ :=
  exp (-(2 * π * I * u * x)) * kernel x

noncomputable def mordellIntegral (u : ℂ) (a : ℝ) : ℂ :=
  slantIntegral (mordellIntegrand u) a

noncomputable def rotatedMordellIntegrand (u : ℂ) : ℂ → ℂ := rotatedFun (mordellIntegrand u)

theorem rotatedMordellIntegrand_exp_mul (u x : ℂ) :
    rotatedMordellIntegrand u (exp ((π / 4 : ℝ) * I) * x)
      = exp (-((π / 4 : ℝ) * I)) * mordellIntegrand u x :=
  rotatedFun_exp_mul _ _

theorem differentiableAt_mordellIntegrand (u : ℂ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    DifferentiableAt ℂ (mordellIntegrand u) x := by
  unfold mordellIntegrand
  exact (by fun_prop : DifferentiableAt ℂ (fun x : ℂ ↦ exp (-(2 * π * I * u * x))) x).mul
    (differentiableAt_kernel hx)

theorem differentiableAt_rotatedMordellIntegrand (u : ℂ) {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ exp ((π / 4 : ℝ) * I) * n) :
    DifferentiableAt ℂ (rotatedMordellIntegrand u) z :=
  differentiableAt_rotatedFun (differentiableAt_mordellIntegrand u fun n hcon ↦ hz n (by
    rw [← hcon, ← mul_assoc, exp_pi_div_four_mul_I_mul_exp_neg, one_mul]))

theorem tendsto_sub_mul_mordellIntegrand (u : ℂ) (n : ℤ) :
    Tendsto (fun x ↦ (x - n) * mordellIntegrand u x) (𝓝[≠] (n : ℂ))
      (𝓝 (exp (-(2 * π * I * u * n)) / (2 * π * I))) := by
  rw [div_eq_mul_one_div]
  refine Tendsto.congr (fun x ↦ ?_)
    ((((by fun_prop : Continuous fun x : ℂ ↦ exp (-(2 * π * I * u * x))).tendsto
      (n : ℂ)).mono_left nhdsWithin_le_nhds).mul (tendsto_sub_mul_kernel n))
  rw [mordellIntegrand]; ring

theorem tendsto_sub_mul_rotatedMordellIntegrand (u : ℂ) (n : ℤ) :
    Tendsto (fun z ↦ (z - exp ((π / 4 : ℝ) * I) * n) * rotatedMordellIntegrand u z)
      (𝓝[≠] (exp ((π / 4 : ℝ) * I) * n)) (𝓝 (exp (-(2 * π * I * u * n)) / (2 * π * I))) :=
  tendsto_sub_mul_rotatedFun (tendsto_sub_mul_mordellIntegrand u n)

theorem norm_mordellIntegrand_le (u : ℂ) {x : ℂ} (hx : Real.sqrt 2 / 2 ≤ |x.im|) :
    ‖mordellIntegrand u x‖ ≤ Real.exp (2 * π * ‖u‖ * ‖x‖ - 2 * π * x.re * x.im) := by

  have hsin : (1 : ℝ) ≤ ‖sin ((π : ℂ) * x)‖ := Complex.one_le_norm_sin_pi_mul hx
  have hnorm : ‖mordellIntegrand u x‖
      = ‖exp (-(2 * π * I * u * x))‖ *
        (Real.exp (-(2 * π * x.re * x.im)) / (2 * ‖sin (π * x)‖)) := by
    rw [mordellIntegrand, norm_mul, kernel_eq_div_two_mul_I_mul_sin, norm_div,
      Complex.norm_exp_pi_mul_I_mul_sq,
      show ‖(2 : ℂ) * I * sin ((π : ℂ) * x)‖ = 2 * ‖sin ((π : ℂ) * x)‖ by simp]
  have hexp : ‖exp (-(2 * π * I * u * x))‖ ≤ Real.exp (2 * π * ‖u‖ * ‖x‖) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_neg]
    simp [abs_of_pos Real.pi_pos, mul_assoc]
  rw [hnorm, show 2 * π * ‖u‖ * ‖x‖ - 2 * π * x.re * x.im
      = 2 * π * ‖u‖ * ‖x‖ + -(2 * π * x.re * x.im) by ring, Real.exp_add]
  exact mul_le_mul hexp (div_le_self (Real.exp_pos _).le (by linarith)) (by positivity)
    (Real.exp_pos _).le

private theorem norm_rotatedMordellIntegrand_le (u : ℂ) {ξ y : ℝ} (hξ : 0 ≤ ξ) (h2 : 1 ≤ |y - ξ|) :
    ‖rotatedMordellIntegrand u ((ξ : ℂ) + (y : ℂ) * I)‖
      ≤ Real.exp (2 * π * ‖u‖ * (ξ + |y|) + π * ξ ^ 2 - π * |y| ^ 2) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2n : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set x : ℂ := exp (-((π / 4 : ℝ) * I)) * ((ξ : ℂ) + (y : ℂ) * I) with hxdef
  have hxre : x.re = Real.sqrt 2 / 2 * (ξ + y) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_re]; simp
  have hxim : x.im = Real.sqrt 2 / 2 * (y - ξ) := by
    rw [hxdef, exp_neg_pi_div_four_mul_I_mul_im]; simp
  have hnx : ‖x‖ = ‖(ξ : ℂ) + (y : ℂ) * I‖ := by
    rw [hxdef, norm_mul, norm_exp_neg_pi_div_four_mul_I, one_mul]
  have hnx2 : ‖x‖ ≤ ξ + |y| := by
    rw [hnx]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [abs_of_nonneg hξ]
  have hxim2 := le_abs_im_of_im_eq_mul (by positivity) hxim h2
  have hbound := norm_mordellIntegrand_le u hxim2
  refine le_trans ?_ (hbound.trans (Real.exp_le_exp.2 ?_))
  · rw [rotatedMordellIntegrand, norm_rotatedFun, ← hxdef]
  · have hprod : 2 * π * x.re * x.im = π * |y| ^ 2 - π * ξ ^ 2 := by
      rw [hxre, hxim, sq_abs]
      linear_combination (π * (y ^ 2 - ξ ^ 2) / 2) * hs2
    rw [hprod]
    have := mul_le_mul_of_nonneg_left hnx2 (by positivity : (0 : ℝ) ≤ 2 * π * ‖u‖)
    linarith

theorem tendsto_HIntegral_rotatedMordellIntegrand (u : ℂ) {β α : ℝ} (hβ : 0 < β) (hβα : β ≤ α)
    {y : ℝ → ℝ} (hy : Tendsto (fun H ↦ |y H|) atTop atTop) :
    Tendsto (fun H ↦ HIntegral (rotatedMordellIntegrand u) β α (y H)) atTop (𝓝 0) := by
  refine tendsto_HIntegral_of_norm_le (C₀ := 2 * π * ‖u‖ * α + π * α ^ 2) (C₁ := 2 * π * ‖u‖)
    (T := α + 1) hβα Real.pi_pos (fun ξ v hξ1 hξ2 hv ↦ ?_) hy
  have hξ0 : 0 < ξ := hβ.trans_le hξ1
  have h2 : 1 ≤ |v - ξ| := by
    linarith [abs_sub_abs_le_abs_sub v ξ, abs_of_nonneg hξ0.le]
  refine (norm_rotatedMordellIntegrand_le u hξ0.le h2).trans (Real.exp_le_exp.2 ?_)
  have hsq : ξ ^ 2 ≤ α ^ 2 := by nlinarith
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hξ2 (by positivity : (0 : ℝ) ≤ 2 * π * ‖u‖),
    mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

private theorem neg_mul_line_add_mul_line_sq (u : ℂ) (a w : ℝ) :
    -(2 * π * I * u * line a w) + π * I * line a w ^ 2
      = (-2 * π : ℂ) * (w : ℂ) ^ 2 + 2 * π * I * (1 + I) * ((a : ℂ) - u) * (w : ℂ)
        + (π * I * (a : ℂ) ^ 2 - 2 * π * I * u * (a : ℂ)) := by
  simp only [line, Complex.ofReal_add]

  linear_combination ((π : ℂ) * (w : ℂ) ^ 2 * (I + 2)) * Complex.I_sq

theorem mordellIntegrand_line (u : ℂ) (a w : ℝ) :
    mordellIntegrand u (line a w)
      = exp ((-2 * π : ℂ) * (w : ℂ) ^ 2 + 2 * π * I * (1 + I) * ((a : ℂ) - u) * (w : ℂ)
          + (π * I * (a : ℂ) ^ 2 - 2 * π * I * u * (a : ℂ))) / (2 * I * sin (π * line a w)) := by
  rw [mordellIntegrand, kernel_eq_div_two_mul_I_mul_sin, ← mul_div_assoc, ← Complex.exp_add,
    neg_mul_line_add_mul_line_sq u a w]

theorem integrable_mordellIntegrand {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (u : ℂ) :
    Integrable fun w : ℝ ↦ mordellIntegrand u (line a w) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hb : (-2 * π : ℂ).re < 0 := by simpa using Real.pi_pos
  have hline := continuous_line a
  have hcont : Continuous fun w : ℝ ↦ mordellIntegrand u (line a w) := by
    have hker : Continuous fun w : ℝ ↦ kernel (line a w) := by
      simp only [kernel_eq_div_two_mul_I_mul_sin]
      exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by
        simpa [I_ne_zero] using sin_pi_mul_line_ne_zero ha w
    simp only [mordellIntegrand]
    exact (((continuous_const.mul hline).neg).cexp).mul hker
  refine Integrable.mono' (((integrable_cexp_quadratic' hb
    (2 * π * I * (1 + I) * ((a : ℂ) - u))
    (π * I * (a : ℂ) ^ 2 - 2 * π * I * u * (a : ℂ))).norm).div_const (Real.sqrt 2))
    hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [mordellIntegrand_line u a w, norm_div,
    show ‖(2 : ℂ) * I * sin ((π : ℂ) * line a w)‖ = 2 * ‖sin ((π : ℂ) * line a w)‖ by simp]
  gcongr
  linarith [norm_sin_pi_mul_line_ge ha w]

theorem mordellIntegrand_sub_mordellIntegrand_add_one (u : ℂ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    mordellIntegrand u x - mordellIntegrand (u + 1) x
      = exp (-(π * I * (u + 1 / 2) ^ 2)) * exp (π * I * (x - (u + 1 / 2)) ^ 2) := by
  have hs : sin ((π : ℂ) * x) ≠ 0 := Complex.sin_pi_mul_ne_zero hx
  have hden : (2 : ℂ) * I * sin (π * x) ≠ 0 := by simpa [I_ne_zero] using hs

  have hnum : (1 : ℂ) - exp (-(2 * π * I * x)) = exp (-(π * I * x)) * (2 * I * sin (π * x)) := by
    rw [show (2 : ℂ) * I * sin (π * x) = exp (π * I * x) - exp (-(π * I * x)) from by
        rw [show ((π : ℂ) * I * x) = ((π : ℂ) * x) * I by ring]
        exact (exp_mul_I_sub_exp_neg_mul_I _).symm,
      mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -((π : ℂ) * I * x) + π * I * x = 0 by ring, Complex.exp_zero,
      show -((π : ℂ) * I * x) + -(π * I * x) = -(2 * π * I * x) by ring]
  have hL : mordellIntegrand u x - mordellIntegrand (u + 1) x
      = exp (-(2 * π * I * u * x)) * exp (π * I * x ^ 2) * (1 - exp (-(2 * π * I * x))) /
        (2 * I * sin (π * x)) := by
    rw [mordellIntegrand, mordellIntegrand, kernel_eq_div_two_mul_I_mul_sin,
      show -(2 * (π : ℂ) * I * (u + 1) * x) = -(2 * π * I * u * x) + -(2 * π * I * x) by ring,
      Complex.exp_add]
    field_simp
  rw [hL, hnum, ← mul_assoc, mul_div_assoc, div_self hden, mul_one, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem mordellIntegral_sub_mordellIntegral_add_one {a : ℝ} {n : ℤ} (ha : a = n + 1 / 2) (u : ℂ) :
    mordellIntegral u a - mordellIntegral (u + 1) a
      = exp ((π / 4 : ℝ) * I) * exp (-(π * I * (u + 1 / 2) ^ 2)) := by
  have hpt : ∀ w : ℝ, mordellIntegrand u (line a w) - mordellIntegrand (u + 1) (line a w)
      = exp (-(π * I * (u + 1 / 2) ^ 2)) * exp (π * I * (line a w - (u + 1 / 2)) ^ 2) := fun w ↦
    mordellIntegrand_sub_mordellIntegrand_add_one u fun k hk ↦
      sin_pi_mul_line_ne_zero ha w (by rw [hk, mul_comm]; exact Complex.sin_int_mul_pi k)
  have hint : ∫ w : ℝ, (mordellIntegrand u (line a w) - mordellIntegrand (u + 1) (line a w))
      = exp (-(π * I * (u + 1 / 2) ^ 2)) *
        ∫ w : ℝ, exp (π * I * (line a w - (u + 1 / 2)) ^ 2) := by
    rw [MeasureTheory.integral_congr_ae (.of_forall hpt), MeasureTheory.integral_const_mul]
  rw [mordellIntegral, mordellIntegral, slantIntegral, slantIntegral, ← mul_sub,
    ← MeasureTheory.integral_sub (integrable_mordellIntegrand ha u)
      (integrable_mordellIntegrand ha (u + 1)), hint]
  linear_combination exp (-(π * I * (u + 1 / 2) ^ 2)) *
    integral_exp_pi_mul_I_mul_line_sub_sq a (u + 1 / 2)

theorem mordellIntegrand_add_one (u x : ℂ) :
    mordellIntegrand u (x + 1) = exp (-(2 * π * I * u)) * mordellIntegrand (u - 1) x := by
  rw [mordellIntegrand, mordellIntegrand, kernel_add_one,
    show exp (-(2 * (π : ℂ) * I * u * (x + 1))) * (exp (2 * π * I * x) * kernel x)
      = (exp (-(2 * (π : ℂ) * I * u * (x + 1))) * exp (2 * π * I * x)) * kernel x by ring,
    show exp (-(2 * (π : ℂ) * I * u)) * (exp (-(2 * π * I * (u - 1) * x)) * kernel x)
      = (exp (-(2 * (π : ℂ) * I * u)) * exp (-(2 * π * I * (u - 1) * x))) * kernel x by ring,
    ← Complex.exp_add, ← Complex.exp_add,
    show -(2 * (π : ℂ) * I * u * (x + 1)) + 2 * π * I * x
      = -(2 * (π : ℂ) * I * u) + -(2 * π * I * (u - 1) * x) by ring]

theorem mordellIntegral_add_one (u : ℂ) (a : ℝ) :
    mordellIntegral u (a + 1) = exp (-(2 * π * I * u)) * mordellIntegral (u - 1) a := by
  simp only [mordellIntegral, slantIntegral, line_add_one, mordellIntegrand_add_one]
  rw [MeasureTheory.integral_const_mul]
  ring

theorem mordellIntegral_sub_exp_mul_mordellIntegral_add_one (u : ℂ) :
    mordellIntegral u (1 / 2) - exp (2 * π * I * u) * mordellIntegral (u + 1) (1 / 2) = 1 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos

  have key : ∀ v : ℂ, exp (-(2 * π * I * v)) * mordellIntegral (v - 1) (1 / 2)
      - mordellIntegral v (1 / 2) = exp (-(2 * π * I * v)) := by
    intro v
    have hres : 2 * (π : ℂ) * I * (exp (-(2 * π * I * v * (1 : ℤ))) / (2 * π * I))
        = exp (-(2 * π * I * v)) := by

      have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    have hβ : (0 : ℝ) < (((1 : ℤ) : ℝ) - 1 / 2) / Real.sqrt 2 := by
      push_cast; positivity
    have hβα : (((1 : ℤ) : ℝ) - 1 / 2) / Real.sqrt 2 ≤ (((1 : ℤ) : ℝ) + 1 / 2) / Real.sqrt 2 := by
      rw [div_le_div_iff_of_pos_right hs2]; norm_num
    have hpole := slantIntegral_sub_slantIntegral_of_pole (f := mordellIntegrand v)
      (F := rotatedMordellIntegrand v) (n := 1)
      (R := exp (-(2 * π * I * v * (1 : ℤ))) / (2 * π * I)) one_pos
      (rotatedMordellIntegrand_exp_mul v)
      (fun z _ hz ↦ differentiableAt_rotatedMordellIntegrand v hz)
      (tendsto_sub_mul_rotatedMordellIntegrand v 1)
      (tendsto_HIntegral_rotatedMordellIntegrand v hβ hβα
        (by simpa using tendsto_abs_atTop_atTop))
      (tendsto_HIntegral_rotatedMordellIntegrand v hβ hβα tendsto_abs_atTop_atTop)
      (integrable_mordellIntegrand (n := 1) rfl v)
      (integrable_mordellIntegrand (n := 0) (by push_cast; ring) v)
    rw [hres] at hpole
    have h32 : (((1 : ℤ) : ℝ) + 1 / 2) = 1 / 2 + 1 := by push_cast; ring
    have h12 : (((1 : ℤ) : ℝ) - 1 / 2) = 1 / 2 := by push_cast; ring
    rw [h32, h12] at hpole
    rw [← mordellIntegral_add_one v (1 / 2)]
    simpa [mordellIntegral] using hpole
  have h := key (u + 1)
  rw [add_sub_cancel_right] at h
  have he : exp (-(2 * (π : ℂ) * I * (u + 1))) = exp (-(2 * π * I * u)) := by
    rw [show -(2 * (π : ℂ) * I * (u + 1)) = -(2 * π * I * u) + ((-1 : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [he] at h
  have hinv : exp (2 * (π : ℂ) * I * u) * exp (-(2 * π * I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination exp (2 * (π : ℂ) * I * u) * h -
    (mordellIntegral u (1 / 2) - 1) * hinv

theorem mordellIntegral_eq {u : ℂ} (hu : ∀ n : ℤ, u ≠ n) :
    mordellIntegral u (1 / 2)
      = (exp (-(π * I * u ^ 2)) - exp (-(π * I * u))) /
        (exp (π * I * u) - exp (-(π * I * u))) := by
  have hden : exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)) ≠ 0 := by
    rw [show ((π : ℂ) * I * u) = ((π : ℂ) * u) * I by ring, exp_mul_I_sub_exp_neg_mul_I]
    simpa [I_ne_zero] using Complex.sin_pi_mul_ne_zero hu

  have hR : exp ((π / 4 : ℝ) * I) * exp (-((π : ℂ) * I * (u + 1 / 2) ^ 2))
      = exp (-((π : ℂ) * I * u ^ 2)) * exp (-((π : ℂ) * I * u)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hP : exp (2 * (π : ℂ) * I * u) = exp ((π : ℂ) * I * u) * exp ((π : ℂ) * I * u) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : exp ((π : ℂ) * I * u) * exp (-((π : ℂ) * I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hg := mordellIntegral_sub_mordellIntegral_add_one (a := 1 / 2) (n := 0) (by norm_num) u
  have hp := mordellIntegral_sub_exp_mul_mordellIntegral_add_one u
  rw [hR] at hg
  rw [hP] at hp
  have hB : mordellIntegral (u + 1) (1 / 2)
      = mordellIntegral u (1 / 2) - exp (-((π : ℂ) * I * u ^ 2)) * exp (-((π : ℂ) * I * u)) := by
    linear_combination -hg
  rw [hB] at hp
  rw [eq_div_iff hden]
  linear_combination (-exp (-((π : ℂ) * I * u))) * hp +
    (exp ((π : ℂ) * I * u) * exp (-((π : ℂ) * I * u ^ 2)) * exp (-((π : ℂ) * I * u))
      - exp ((π : ℂ) * I * u) * mordellIntegral u (1 / 2)
      + exp (-((π : ℂ) * I * u ^ 2))) * hinv

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/RiemannSiegel/Ray.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex MeasureTheory Set

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def rayIntegrand (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) : ℂ :=
  ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s) * f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))

noncomputable def rayIntegral (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  exp (-((π / 4 : ℝ) * I)) * ∫ ρ in Ioi (0 : ℝ), rayIntegrand f s ρ

theorem conj_exp_pi_div_four_mul_I_mul_ofReal (ρ : ℝ) :
    starRingEnd ℂ (exp ((π / 4 : ℝ) * I) * (ρ : ℂ)) = (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg, mul_comm]

theorem re_ofReal_mul_exp_neg_pi_div_four_mul_I (ρ : ℝ) :
    ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))).re = ρ / Real.sqrt 2 := by
  rw [← conj_exp_pi_div_four_mul_I_mul_ofReal, Complex.conj_re,
    re_exp_pi_div_four_mul_I_mul_ofReal]

theorem im_ofReal_mul_exp_neg_pi_div_four_mul_I (ρ : ℝ) :
    ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))).im = -(ρ / Real.sqrt 2) := by
  rw [mul_comm, Complex.exp_neg_pi_div_four_mul_I_mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Real.sqrt_div_self']
  ring

theorem ofReal_mul_exp_neg_pi_div_four_mul_I_ne_intCast {ρ : ℝ} (hρ : 0 < ρ) (n : ℤ) :
    (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) ≠ (n : ℂ) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  intro h
  have him := im_ofReal_mul_exp_neg_pi_div_four_mul_I ρ
  rw [h, Complex.intCast_im] at him
  have : 0 < ρ / Real.sqrt 2 := div_pos hρ h2
  linarith

theorem ofReal_mul_exp_neg_pi_div_four_mul_I_mem_slitPlane {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (by
    rw [re_ofReal_mul_exp_neg_pi_div_four_mul_I]
    exact div_pos hρ (Real.sqrt_pos.2 two_pos)))

theorem rayIntegrand_eq (f : ℂ → ℂ) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    rayIntegrand f s ρ
      = (ρ : ℂ) ^ (-s) * exp ((π / 4 : ℝ) * I * s) * f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) := by
  have hpi := Real.pi_pos
  have hcpow : ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s)
      = (ρ : ℂ) ^ (-s) * exp ((π / 4 : ℝ) * I * s) := by
    rw [show -(((π / 4 : ℝ) : ℂ) * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.ofReal_mul_exp_mul_I_cpow hρ (by linarith) (by linarith) (-s),
      show ((-(π / 4) : ℝ) : ℂ) * I * (-s) = ((π / 4 : ℝ) : ℂ) * I * s by push_cast; ring]
  rw [rayIntegrand, hcpow]

theorem norm_rayIntegrand (f : ℂ → ℂ) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖rayIntegrand f s ρ‖
      = ρ ^ (-s.re) * Real.exp (-(π / 4 * s.im)) *
          ‖f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))‖ := by
  rw [rayIntegrand_eq f s hρ, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ,
    Complex.norm_exp, Complex.neg_re,
    show (((π / 4 : ℝ) : ℂ) * I * s).re = -(π / 4 * s.im) by
      simp [Complex.mul_re, Complex.mul_im]]

theorem rayIntegral_congr {f g : ℂ → ℂ} {s : ℂ}
    (h : ∀ ρ : ℝ, 0 < ρ → f ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))
      = g ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))) :
    rayIntegral f s = rayIntegral g s := by
  rw [rayIntegral, rayIntegral]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ by
    rw [rayIntegrand, rayIntegrand, h ρ hρ]

theorem rayIntegral_add {f g : ℂ → ℂ} {s : ℂ} (hf : IntegrableOn (rayIntegrand f s) (Ioi 0))
    (hg : IntegrableOn (rayIntegrand g s) (Ioi 0)) :
    rayIntegral (fun u ↦ f u + g u) s = rayIntegral f s + rayIntegral g s := by
  rw [rayIntegral, rayIntegral, rayIntegral, ← mul_add, ← integral_add hf hg]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ by
    rw [rayIntegrand, rayIntegrand, rayIntegrand, mul_add]

private theorem rayIntegrand_exp_eq (s z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s ρ
      = exp ((π / 4 : ℝ) * I * s) *
          ((ρ : ℂ) ^ (-s) * exp (-(((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z) * ρ))) := by
  rw [rayIntegrand_eq _ s hρ,
    show -(2 * (π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) * z)
      = -(((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z) * ρ) by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination (-(2 * (π : ℂ) * (ρ : ℂ) * z)) *
        Complex.I_mul_exp_neg_pi_div_four_mul_I]
  ring

private theorem norm_rayIntegrand_exp (s z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s ρ‖
      = Real.exp (-(π / 4 * s.im)) *
          (ρ ^ (-s.re) * Real.exp (-(2 * π * (exp ((π / 4 : ℝ) * I) * z).re * ρ))) := by
  rw [rayIntegrand_exp_eq s z hρ, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hρ, Complex.neg_re,
    show (((π / 4 : ℝ) : ℂ) * I * s).re = -(π / 4 * s.im) by
      simp [Complex.mul_re, Complex.mul_im],
    show (-(((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z) * (ρ : ℂ))).re
      = -(2 * π * (exp ((π / 4 : ℝ) * I) * z).re * ρ) by
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.re_ofReal_mul]]

private theorem re_ofReal_two_pi_mul_pos {z : ℂ} (hz : 0 < (exp ((π / 4 : ℝ) * I) * z).re) :
    0 < (((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z)).re := by
  rw [Complex.re_ofReal_mul]
  exact mul_pos (by positivity) hz

theorem integrableOn_rayIntegrand_exp_neg_two_pi_mul_I_mul {s z : ℂ} (hs : s.re < 1)
    (hz : 0 < (exp ((π / 4 : ℝ) * I) * z).re) :
    IntegrableOn (rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s) (Ioi 0) := by
  have ha : 0 < (1 - s).re := by simpa using hs
  have hb := re_ofReal_two_pi_mul_pos hz
  refine IntegrableOn.congr_fun ((Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi ha hb).const_mul
    (exp ((π / 4 : ℝ) * I * s))) (fun ρ hρ ↦ ?_) measurableSet_Ioi
  rw [rayIntegrand_exp_eq s z hρ, show (1 : ℂ) - s - 1 = -s by ring]

theorem rayIntegral_exp_neg_two_pi_mul_I_mul {s z : ℂ} (hs : s.re < 1)
    (hz : 0 < (exp ((π / 4 : ℝ) * I) * z).re) :
    rayIntegral (fun u ↦ exp (-(2 * π * I * u * z))) s
      = ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          slantCpow z (s - 1) := by
  have hz0 : exp ((π / 4 : ℝ) * I) * z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hb := re_ofReal_two_pi_mul_pos hz
  have hint : ∫ ρ in Ioi (0 : ℝ), rayIntegrand (fun u ↦ exp (-(2 * π * I * u * z))) s ρ
      = exp ((π / 4 : ℝ) * I * s) *
          (Gamma (1 - s) * (((2 * π : ℝ) : ℂ) * (exp ((π / 4 : ℝ) * I) * z)) ^ (s - 1)) := by
    rw [← Complex.integral_cpow_neg_mul_exp_neg_mul_Ioi hs hb, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ rayIntegrand_exp_eq s z hρ
  have hph : exp (-((π / 4 : ℝ) * I)) * exp ((π / 4 : ℝ) * I * s)
      = exp ((π / 2 : ℝ) * I * (s - 1)) * exp (-((π / 4 : ℝ) * I * (s - 1))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [rayIntegral, hint, Complex.ofReal_mul_cpow (by positivity) hz0, slantCpow]
  linear_combination (Gamma (1 - s) * ((2 * π : ℝ) : ℂ) ^ (s - 1) *
    (exp ((π / 4 : ℝ) * I) * z) ^ (s - 1)) * hph

private theorem one_sub_exp_two_pi_mul_I_mul_eq (u : ℂ) :
    1 - exp (2 * π * I * u) = -(exp (π * I * u) * (2 * I * sin (π * u))) := by
  rw [show (2 : ℂ) * I * sin ((π : ℂ) * u) = exp ((π : ℂ) * u * I) - exp (-((π : ℂ) * u * I)) from
    (Complex.exp_mul_I_sub_exp_neg_mul_I _).symm, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (π : ℂ) * I * u + (π : ℂ) * u * I = 2 * π * I * u by ring,
    show (π : ℂ) * I * u + -((π : ℂ) * u * I) = 0 by ring, Complex.exp_zero]
  ring

private theorem le_norm_one_sub_exp_ray {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt 2 * π * ρ * Real.exp (π * ρ / Real.sqrt 2)
      ≤ ‖1 - exp (2 * π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))‖ := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hpi := Real.pi_pos
  set u : ℂ := (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) with hu
  have him : ((π : ℂ) * u).im = -(π * ρ / Real.sqrt 2) := by
    rw [show (π : ℂ) * u = ((π : ℝ) : ℂ) * u by norm_cast, Complex.im_ofReal_mul, hu,
      im_ofReal_mul_exp_neg_pi_div_four_mul_I]
    ring
  have hexp : ‖exp ((π : ℂ) * I * u)‖ = Real.exp (π * ρ / Real.sqrt 2) := by
    rw [Complex.norm_exp, show ((π : ℂ) * I * u).re = -((π : ℂ) * u).im by
      simp [Complex.mul_re, Complex.mul_im], him, neg_neg]
  have hsin : π * ρ / Real.sqrt 2 ≤ ‖sin ((π : ℂ) * u)‖ := by
    refine le_trans (Real.self_le_sinh_iff.2 (by positivity)) ?_
    have h := Complex.sinh_abs_im_le_norm_sin ((π : ℂ) * u)
    rwa [him, abs_neg, abs_of_nonneg (by positivity)] at h
  have hval : 2 * (π * ρ / Real.sqrt 2) = Real.sqrt 2 * π * ρ := by
    rw [show 2 * (π * ρ / Real.sqrt 2) = 2 / Real.sqrt 2 * (π * ρ) by ring, Real.div_sqrt]; ring
  rw [one_sub_exp_two_pi_mul_I_mul_eq, norm_neg, norm_mul, hexp,
    show ‖(2 : ℂ) * I * sin ((π : ℂ) * u)‖ = 2 * ‖sin ((π : ℂ) * u)‖ by simp, ← hval]
  have := mul_le_mul_of_nonneg_left hsin (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.exp_pos (π * ρ / Real.sqrt 2)]

private theorem norm_rayIntegrand_inv_one_sub_exp_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s ρ‖
      ≤ Real.exp (-(π / 4 * s.im)) / (Real.sqrt 2 * π) *
          (ρ ^ (-s.re - 1) * Real.exp (-(π / Real.sqrt 2) * ρ)) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hpi := Real.pi_pos
  have hlb := le_norm_one_sub_exp_ray hρ
  rw [norm_rayIntegrand _ s hρ, norm_inv]
  calc ρ ^ (-s.re) * Real.exp (-(π / 4 * s.im)) *
        ‖1 - exp (2 * π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))‖⁻¹
      ≤ ρ ^ (-s.re) * Real.exp (-(π / 4 * s.im)) *
        (Real.sqrt 2 * π * ρ * Real.exp (π * ρ / Real.sqrt 2))⁻¹ := by gcongr
    _ = Real.exp (-(π / 4 * s.im)) / (Real.sqrt 2 * π) *
        (ρ ^ (-s.re - 1) * Real.exp (-(π / Real.sqrt 2) * ρ)) := by
        rw [Real.rpow_sub hρ, Real.rpow_one, mul_inv, mul_inv,
          show -(π / Real.sqrt 2) * ρ = -(π * ρ / Real.sqrt 2) by ring,
          Real.exp_neg (π * ρ / Real.sqrt 2), div_eq_mul_inv, div_eq_mul_inv]
        ring

theorem integrableOn_rayIntegrand_inv_one_sub_exp {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s) (Ioi 0) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hmaj : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-(π / 4 * s.im)) / (Real.sqrt 2 * π) *
      (ρ ^ (-s.re - 1) * Real.exp (-(π / Real.sqrt 2) * ρ))) (Ioi 0) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)).const_mul _
  have hmeas : AEStronglyMeasurable
      (rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.cpow (by fun_prop) continuousOn_const fun ρ hρ ↦ ?_)
      (ContinuousOn.inv₀ (by fun_prop) fun ρ hρ ↦ ?_)
    · exact ofReal_mul_exp_neg_pi_div_four_mul_I_mem_slitPlane hρ
    · have hρ0 : (0 : ℝ) < ρ := hρ
      exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (le_norm_one_sub_exp_ray hρ0))
  refine Integrable.mono' hmaj hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ using
    norm_rayIntegrand_inv_one_sub_exp_le s hρ

private theorem tsum_rayIntegrand_exp (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑' n : ℕ, rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ
      = -rayIntegrand (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s ρ := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  set x : ℂ := (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) with hxdef
  have hq : ‖exp (-(2 * (π : ℂ) * I * x))‖ < 1 := by
    rw [Complex.norm_exp,
      show (-(2 * (π : ℂ) * I * x)).re = 2 * π * x.im by simp [Complex.mul_re, Complex.mul_im],
      Real.exp_lt_one_iff, hxdef, im_ofReal_mul_exp_neg_pi_div_four_mul_I]
    nlinarith [Real.pi_pos, div_pos hρ h2]
  have hqne : exp (-(2 * (π : ℂ) * I * x)) ≠ 0 := Complex.exp_ne_zero _
  have hq0 : (1 : ℂ) - exp (-(2 * (π : ℂ) * I * x)) ≠ 0 :=
    sub_ne_zero_of_ne fun h ↦ by rw [← h] at hq; simp at hq
  have hterm : ∀ n : ℕ, rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ
      = x ^ (-s) * exp (-(2 * (π : ℂ) * I * x)) * exp (-(2 * (π : ℂ) * I * x)) ^ n := fun n ↦ by
    have h : exp (-(2 * (π : ℂ) * I * x)) * exp (-(2 * (π : ℂ) * I * x)) ^ n
        = exp (-(2 * (π : ℂ) * I * x * ((n : ℂ) + 1))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    rw [rayIntegrand, ← hxdef, ← h, ← mul_assoc]
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hq, rayIntegrand, ← hxdef,
    show exp (2 * (π : ℂ) * I * x) = (exp (-(2 * (π : ℂ) * I * x)))⁻¹ by
      rw [← Complex.exp_neg]; ring_nf,
    show (1 : ℂ) - (exp (-(2 * (π : ℂ) * I * x)))⁻¹
      = -((1 - exp (-(2 * (π : ℂ) * I * x))) * (exp (-(2 * (π : ℂ) * I * x)))⁻¹) by
      field_simp; ring, inv_neg, mul_inv, inv_inv]
  ring

theorem rayIntegral_inv_one_sub_exp {s : ℂ} (hs : s.re < 0) :
    rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s
      = -(((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          riemannZeta (1 - s)) := by
  have hs1 : s.re < 1 := by linarith
  set C : ℂ := ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s)
    with hC

  have hzre : ∀ n : ℕ, 0 < (exp ((π / 4 : ℝ) * I) * ((n : ℂ) + 1)).re := fun n ↦ by
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      re_exp_pi_div_four_mul_I_mul_ofReal]
    positivity

  have hval : ∀ n : ℕ, rayIntegral (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s
      = C * (((n : ℂ) + 1) ^ (s - 1)) := fun n ↦ by
    rw [rayIntegral_exp_neg_two_pi_mul_I_mul hs1 (hzre n),
      show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      slantCpow_ofReal (by positivity), hC]

  have h1 : 1 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hfe : ∀ n : ℕ, ((n : ℂ) + 1) ^ (s - 1) = 1 / ((n : ℂ) + 1) ^ (1 - s) := fun n ↦ by
    rw [one_div, ← Complex.cpow_neg, neg_sub]
  have hzeta : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) ^ (s - 1)) (riemannZeta (1 - s)) := by
    have hsum : Summable fun n : ℕ ↦ ((n : ℂ) + 1) ^ (s - 1) :=
      ((summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h1)).congr fun n ↦ by
        rw [hfe]
        push_cast
        ring_nf
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1, ← tsum_congr hfe]
    exact hsum.hasSum

  have hInt : ∀ n : ℕ, IntegrableOn
      (rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s) (Ioi 0) :=
    fun n ↦ integrableOn_rayIntegrand_exp_neg_two_pi_mul_I_mul hs1 (hzre n)
  have hnorm : ∀ (n : ℕ) (ρ : ℝ), 0 < ρ →
      ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ‖
        = Real.exp (-(π / 4 * s.im)) *
            (ρ ^ (-s.re) * Real.exp (-(Real.sqrt 2 * π * ((n : ℝ) + 1) * ρ))) := fun n ρ hρ ↦ by
    rw [norm_rayIntegrand_exp s _ hρ,
      show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring,
      re_exp_pi_div_four_mul_I_mul_ofReal,
      show 2 * π * (((n : ℝ) + 1) / Real.sqrt 2) * ρ
        = 2 / Real.sqrt 2 * (π * ((n : ℝ) + 1) * ρ) by ring, Real.div_sqrt]
    ring_nf
  have hSum : Summable fun n : ℕ ↦
      ∫ ρ in Ioi (0 : ℝ), ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ‖ := by
    have hval2 : ∀ n : ℕ,
        (∫ ρ in Ioi (0 : ℝ),
          ‖rayIntegrand (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ‖)
          = Real.exp (-(π / 4 * s.im)) * (Real.Gamma (1 - s.re) *
              ((Real.sqrt 2 * π) ^ (s.re - 1) * ((n : ℝ) + 1) ^ (s.re - 1))) := fun n ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ ↦ hnorm n ρ hρ), integral_const_mul,
        Real.integral_rpow_neg_mul_exp_neg_mul_Ioi hs1 (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    refine Summable.congr ?_ fun n ↦ (hval2 n).symm
    have hbase : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (s.re - 1) :=
      Summable.congr ((summable_nat_add_iff 1).2
        (Real.summable_nat_rpow.mpr (by linarith : s.re - 1 < -1))) fun n ↦ by push_cast; ring
    exact ((hbase.mul_left _).mul_left _).mul_left _
  have hleft : (exp (-((π / 4 : ℝ) * I)) *
      ∫ ρ in Ioi (0 : ℝ), ∑' n : ℕ, rayIntegrand
        (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s ρ)
      = -rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s := by
    rw [rayIntegral, ← mul_neg (exp (-((π / 4 : ℝ) * I))), ← integral_neg]
    exact congrArg _
      (setIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ tsum_rayIntegrand_exp s hρ)
  have hHS : HasSum (fun n : ℕ ↦ rayIntegral
      (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s)
      (-rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) s) := by
    have h := (hasSum_integral_of_summable_integral_norm
      (μ := volume.restrict (Ioi (0 : ℝ))) hInt hSum).mul_left (exp (-((π / 4 : ℝ) * I)))
    rwa [hleft] at h
  have hfin : HasSum (fun n : ℕ ↦ rayIntegral
      (fun u ↦ exp (-(2 * π * I * u * ((n : ℂ) + 1)))) s) (C * riemannZeta (1 - s)) := by
    simpa only [hval] using hzeta.mul_left C
  linear_combination -(hHS.unique hfin)

private theorem rayIntegrand_mirrorKernel_eq (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    rayIntegrand (fun u ↦ exp (-(π * I * u ^ 2)) / (exp (π * I * u) - exp (-(π * I * u)))) s ρ
      = exp ((π / 4 : ℝ) * I * s) / (2 * I) * mirrorHankelIntegrand s ρ := by
  have hgauss : exp (-((π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ 2))
      = exp (-((π : ℂ) * (ρ : ℂ) ^ 2)) := by
    congr 1
    linear_combination (-(π : ℂ) * I * (ρ : ℂ) ^ 2) * Complex.exp_neg_pi_div_four_mul_I_mul_self +
      ((π : ℂ) * (ρ : ℂ) ^ 2) * Complex.I_sq
  have hden : exp ((π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))
        - exp (-((π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))))
      = 2 * I * sin ((π : ℂ) * (ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) := by
    rw [show (π : ℂ) * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))
        = (π : ℂ) * (ρ : ℂ) * exp (-((π / 4 : ℝ) * I)) * I by ring]
    exact Complex.exp_mul_I_sub_exp_neg_mul_I _
  rw [rayIntegrand_eq _ s hρ, hgauss, hden, mirrorHankelIntegrand]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem integrableOn_rayIntegrand_mirrorKernel {s : ℂ} (hs : s.re < 0) :
    IntegrableOn (rayIntegrand
      (fun u ↦ exp (-(π * I * u ^ 2)) / (exp (π * I * u) - exp (-(π * I * u)))) s) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_mirrorHankelIntegrand hs).const_mul
    (exp ((π / 4 : ℝ) * I * s) / (2 * I)))
    (fun _ hρ ↦ (rayIntegrand_mirrorKernel_eq s hρ).symm) measurableSet_Ioi

theorem rayIntegral_mirrorKernel (s : ℂ) :
    rayIntegral (fun u ↦ exp (-(π * I * u ^ 2)) / (exp (π * I * u) - exp (-(π * I * u)))) s
      = exp ((π / 4 : ℝ) * I * (s - 1)) / (2 * I) * mirrorHankelIntegral s := by
  have hph : exp ((π / 4 : ℝ) * I * (s - 1))
      = exp (-((π / 4 : ℝ) * I)) * exp ((π / 4 : ℝ) * I * s) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [rayIntegral, setIntegral_congr_fun measurableSet_Ioi
      (fun ρ hρ ↦ rayIntegrand_mirrorKernel_eq s hρ),

    integral_const_mul, ← mirrorHankelIntegral_eq_integral, hph]
  ring

private noncomputable def contourRayIntegrand (s : ℂ) (ρ w : ℝ) : ℂ :=
  rayIntegrand (fun u ↦ exp (-(2 * π * I * u * line (1 / 2) w))) s ρ * kernel (line (1 / 2) w)

private theorem norm_contourRayIntegrand_le (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (w : ℝ) :
    ‖contourRayIntegrand s ρ w‖
      ≤ Real.exp (-(π / 4 * s.im)) * (ρ ^ (-s.re) * Real.exp (-(π / Real.sqrt 2) * ρ)) *
        (Real.exp (π / 4) * Real.sqrt 2 * Real.exp (-(π * w ^ 2))) := by
  have hconst : Real.exp (π / 4) / (Real.sqrt 2 * ((1 : ℝ) / 2))
      = Real.exp (π / 4) * Real.sqrt 2 := by
    rw [eq_comm, eq_div_iff (by positivity)]
    nlinarith [Real.exp_pos (π / 4), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hk := norm_kernel_line_le (a := (1 : ℝ) / 2) (by norm_num) le_rfl w
  rw [show π * ((1 : ℝ) / 2) ^ 2 = π / 4 by ring, hconst] at hk
  rw [contourRayIntegrand, norm_mul, norm_rayIntegrand_exp s _ hρ,
    re_exp_pi_div_four_mul_I_mul_line,
    show -(2 * π * ((1 / 2 : ℝ) / Real.sqrt 2) * ρ) = -(π / Real.sqrt 2) * ρ by ring]
  exact mul_le_mul_of_nonneg_left hk
    (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.exp_pos _).le))

private theorem continuousOn_uncurry_contourRayIntegrand (s : ℂ) :
    ContinuousOn (Function.uncurry (contourRayIntegrand s))
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have hlinew : Continuous (line (1 / 2)) := continuous_line (1 / 2)
  have hline : Continuous fun z : ℝ × ℝ ↦ line (1 / 2) z.2 := hlinew.comp continuous_snd
  have hpt : Continuous fun z : ℝ × ℝ ↦ ((z.1 : ℂ) * exp (-((π / 4 : ℝ) * I))) := by fun_prop
  have hker : Continuous fun w : ℝ ↦ kernel (line (1 / 2) w) := by
    simp only [kernel_eq_div_two_mul_I_mul_sin]
    exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by
      simpa [Complex.I_ne_zero] using
        sin_pi_mul_line_ne_zero (a := (1 : ℝ) / 2) (n := 0) (by norm_num) w
  change ContinuousOn (fun z : ℝ × ℝ ↦ (((z.1 : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s) *
      exp (-(2 * π * I * ((z.1 : ℂ) * exp (-((π / 4 : ℝ) * I))) * line (1 / 2) z.2)))
      * kernel (line (1 / 2) z.2)) _
  refine ContinuousOn.mul (ContinuousOn.mul
    (ContinuousOn.cpow hpt.continuousOn continuousOn_const fun z hz ↦ ?_)
    (Complex.continuous_exp.comp (((continuous_const.mul hpt).mul hline).neg)).continuousOn)
    (hker.comp continuous_snd).continuousOn
  exact ofReal_mul_exp_neg_pi_div_four_mul_I_mem_slitPlane hz.1

theorem rayIntegral_mordellIntegral {s : ℂ} (hs : s.re < 0) :
    rayIntegral (fun u ↦ mordellIntegral u (1 / 2)) s
      = ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          contourIntegral (1 - s) (1 / 2) := by
  have hpi := Real.pi_pos
  have hs1 : s.re < 1 := by linarith

  have hfub : Integrable (Function.uncurry (contourRayIntegrand s))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hAint : IntegrableOn (fun ρ : ℝ ↦ Real.exp (-(π / 4 * s.im)) *
        (ρ ^ (-s.re) * Real.exp (-(π / Real.sqrt 2) * ρ))) (Ioi 0) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)).const_mul _
    have hBint : Integrable fun w : ℝ ↦
        Real.exp (π / 4) * Real.sqrt 2 * Real.exp (-(π * w ^ 2)) := by
      simpa [neg_mul] using
        (integrable_exp_neg_mul_sq hpi).const_mul (Real.exp (π / 4) * Real.sqrt 2)
    refine Integrable.mono' (hAint.mul_prod hBint) ?_ ?_
    · rw [Measure.restrict_prod_eq_prod_univ]
      exact (continuousOn_uncurry_contourRayIntegrand s).aestronglyMeasurable
        (measurableSet_Ioi.prod MeasurableSet.univ)
    · rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with z hz
      exact norm_contourRayIntegrand_le s hz.1 z.2

  have hrow : ∀ ρ : ℝ, rayIntegrand (fun u ↦ mordellIntegral u (1 / 2)) s ρ
      = (1 + I) * ∫ w : ℝ, contourRayIntegrand s ρ w := fun ρ ↦ by
    have heq : ∀ w : ℝ, contourRayIntegrand s ρ w
        = ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ (-s) *
            mordellIntegrand ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) (line (1 / 2) w) := fun w ↦ by
      rw [contourRayIntegrand, rayIntegrand, mordellIntegrand]
      ring
    rw [integral_congr_ae (.of_forall heq), integral_const_mul, rayIntegrand, mordellIntegral,
      slantIntegral]
    ring

  have hcol : ∀ w : ℝ, exp (-((π / 4 : ℝ) * I)) * ∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w
      = ((2 * π : ℝ) : ℂ) ^ (s - 1) * exp ((π / 2 : ℝ) * I * (s - 1)) * Gamma (1 - s) *
          contourIntegrand (1 - s) (1 / 2) w := fun w ↦ by
    have hzre : 0 < (exp ((π / 4 : ℝ) * I) * line (1 / 2) w).re := by
      rw [re_exp_pi_div_four_mul_I_mul_line]
      positivity
    rw [show (∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w)
        = (∫ ρ in Ioi (0 : ℝ), rayIntegrand
            (fun u ↦ exp (-(2 * π * I * u * line (1 / 2) w))) s ρ) * kernel (line (1 / 2) w) from
      integral_mul_const _ _, ← mul_assoc, ← rayIntegral,
      rayIntegral_exp_neg_two_pi_mul_I_mul hs1 hzre, contourIntegrand, integrand,
      show -(1 - s) = s - 1 by ring]
    ring
  rw [rayIntegral, setIntegral_congr_fun measurableSet_Ioi (fun ρ _ ↦ hrow ρ),
    integral_const_mul, integral_integral_swap hfub,
    show exp (-((π / 4 : ℝ) * I)) *
        ((1 + I) * ∫ w : ℝ, ∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w)
      = (1 + I) * (exp (-((π / 4 : ℝ) * I)) *
          ∫ w : ℝ, ∫ ρ in Ioi (0 : ℝ), contourRayIntegrand s ρ w) by ring,
    ← integral_const_mul, integral_congr_ae (.of_forall hcol), integral_const_mul,
    contourIntegral]
  ring

private theorem mordellIntegral_ray_eq {ρ : ℝ} (hρ : 0 < ρ) :
    mordellIntegral ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) (1 / 2)
      = (1 - exp (2 * π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I)))))⁻¹
        + exp (-(π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))) ^ 2)) /
            (exp (π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))
              - exp (-(π * I * ((ρ : ℂ) * exp (-((π / 4 : ℝ) * I))))))  := by
  set u : ℂ := (ρ : ℂ) * exp (-((π / 4 : ℝ) * I))
  have hun : ∀ n : ℤ, u ≠ (n : ℂ) := ofReal_mul_exp_neg_pi_div_four_mul_I_ne_intCast hρ
  have hE : exp ((π : ℂ) * I * u) ≠ 0 := Complex.exp_ne_zero _
  have hsin : exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)) = 2 * I * sin ((π : ℂ) * u) := by
    rw [show (π : ℂ) * I * u = (π : ℂ) * u * I by ring]
    exact Complex.exp_mul_I_sub_exp_neg_mul_I _
  have hD : exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)) ≠ 0 := by
    rw [hsin]
    simpa [Complex.I_ne_zero] using Complex.sin_pi_mul_ne_zero hun
  have hone : (1 : ℂ) - exp (2 * (π : ℂ) * I * u)
      = -(exp ((π : ℂ) * I * u) * (exp ((π : ℂ) * I * u) - exp (-((π : ℂ) * I * u)))) := by
    rw [hsin, one_sub_exp_two_pi_mul_I_mul_eq]
  have hinv : exp ((π : ℂ) * I * u) * exp (-((π : ℂ) * I * u)) = 1 := by
    rw [← Complex.exp_add, show (π : ℂ) * I * u + -((π : ℂ) * I * u) = 0 by ring, Complex.exp_zero]
  rw [mordellIntegral_eq hun, hone]
  field_simp
  linear_combination -hinv

theorem riemannZeta_add_contourIntegral_half_eq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s + contourIntegral s (1 / 2)
      = ((2 * π : ℝ) : ℂ) ^ s * exp (-((π / 4 : ℝ) * I * (2 - s))) / (2 * Gamma s) *
          mirrorHankelIntegral (1 - s) := by
  have ht : (1 - s).re < 0 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m h ↦ by
    rw [h] at hs
    simp only [Complex.neg_re, Complex.natCast_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hPQ : ((2 * π : ℝ) : ℂ) ^ ((1 - s) - 1) * ((2 * π : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.cpow_add _ _ h2π, show (1 - s) - 1 + s = 0 by ring, Complex.cpow_zero]

  have hsplit : rayIntegral (fun u ↦ mordellIntegral u (1 / 2)) (1 - s)
      = rayIntegral (fun u ↦ (1 - exp (2 * π * I * u))⁻¹) (1 - s)
        + rayIntegral (fun u ↦ exp (-(π * I * u ^ 2)) /
            (exp (π * I * u) - exp (-(π * I * u)))) (1 - s) := by
    rw [← rayIntegral_add (integrableOn_rayIntegrand_inv_one_sub_exp ht)
      (integrableOn_rayIntegrand_mirrorKernel ht)]
    exact rayIntegral_congr fun ρ hρ ↦ mordellIntegral_ray_eq hρ
  rw [rayIntegral_mordellIntegral ht, rayIntegral_inv_one_sub_exp ht,
    rayIntegral_mirrorKernel (1 - s), show (1 : ℂ) - (1 - s) = s by ring] at hsplit

  have hph : I * exp ((π / 2 : ℝ) * I * ((1 - s) - 1)) * exp (-((π / 4 : ℝ) * I * (2 - s)))
      = exp ((π / 4 : ℝ) * I * ((1 - s) - 1)) := by
    rw [mul_assoc, ← Complex.exp_add,
      show ((π / 2 : ℝ) : ℂ) * I * ((1 - s) - 1) + -(((π / 4 : ℝ) : ℂ) * I * (2 - s))
        = -((π : ℂ) / 2 * I) + ((π / 4 : ℝ) : ℂ) * I * ((1 - s) - 1) by push_cast; ring,
      Complex.exp_add, ← mul_assoc, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  have hfrac : exp ((π / 4 : ℝ) * I * ((1 - s) - 1)) / (2 * I)
      = exp ((π / 2 : ℝ) * I * ((1 - s) - 1)) * exp (-((π / 4 : ℝ) * I * (2 - s))) / 2 := by
    rw [← hph]
    field_simp
  have hPne : ((2 * π : ℝ) : ℂ) ^ ((1 - s) - 1) ≠ 0 := by simp [Complex.cpow_eq_zero_iff]

  set P : ℂ := ((2 * π : ℝ) : ℂ) ^ ((1 - s) - 1)
  set Q : ℂ := ((2 * π : ℝ) : ℂ) ^ s
  set E : ℂ := exp ((π / 2 : ℝ) * I * ((1 - s) - 1))
  set F : ℂ := exp (-((π / 4 : ℝ) * I * (2 - s)))

  refine mul_left_cancel₀ (a := P * E * Gamma s)
    (mul_ne_zero (mul_ne_zero hPne (Complex.exp_ne_zero _)) hΓ) ?_
  rw [mul_add, hsplit, hfrac]
  field_simp
  linear_combination (-(E * F * mirrorHankelIntegral (1 - s))) * hPQ

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/Analysis/SpecialFunctions/GammaFactor.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open scoped Real

namespace Complex

noncomputable def chi (s : ℂ) : ℂ :=
  Gammaℝ (1 - s) / Gammaℝ s

theorem chi_eq_cpow_mul_Gamma_div_Gamma (s : ℂ) :
    chi s = (π : ℂ) ^ (s - 1 / 2) * Gamma ((1 - s) / 2) / Gamma (s / 2) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [chi, Gammaℝ_def, Gammaℝ_def, ← div_mul_div_comm, ← cpow_sub _ _ hπ,
    show -(1 - s) / 2 - -s / 2 = s - 1 / 2 by ring, mul_div_assoc]

theorem inv_Gammaℂ (s : ℂ) : (Gammaℂ s)⁻¹ = (2 * π) ^ s / (2 * Gamma s) := by
  rw [Gammaℂ_def, cpow_neg, mul_inv, mul_inv, inv_inv, div_eq_mul_inv, mul_inv]
  ring

theorem chi_mul_cos {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * n + 1) :
    chi s * cos ((π : ℂ) * s / 2) = (2 * π) ^ s / (2 * Gamma s) := by
  rw [chi, ← inv_Gammaℂ]
  by_cases hcos : cos ((π : ℂ) * s / 2) = 0
  · -- `s` is an odd integer; it cannot be positive, so `Γ(s) = 0` and both sides vanish
    obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hcos
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hsk : s = 2 * (k : ℂ) + 1 :=
      mul_left_cancel₀ hπ (by linear_combination 2 * hk : (π : ℂ) * s = (π : ℂ) * (2 * k + 1))
    rcases le_or_gt 0 k with hk0 | hk0
    · lift k to ℕ using hk0 with n
      exact absurd hsk (hs n)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m + 1) := ⟨(-k - 1).toNat, by omega⟩
      have hGamma : Gamma s = 0 := by
        refine (Gamma_eq_zero_iff s).2 ⟨2 * m + 1, ?_⟩
        rw [hsk]
        push_cast
        ring
      rw [hcos, mul_zero, Gammaℂ_def, hGamma, mul_zero, inv_zero]
  · -- off the odd integers the reflection formula may be inverted
    have hodd : ∀ n : ℕ, s ≠ -(2 * n + 1) := by
      intro n hsn
      refine hcos ?_
      rw [cos_eq_zero_iff]
      exact ⟨-(n + 1), by rw [hsn]; push_cast; ring⟩
    have hinv : Gammaℝ (1 - s) / Gammaℝ s = (Gammaℂ s * cos ((π : ℂ) * s / 2))⁻¹ := by
      rw [← Gammaℝ_div_Gammaℝ_one_sub hodd, inv_div]
    rw [hinv, mul_inv, inv_mul_cancel_right₀ hcos]

theorem chi_eq_two_cpow_mul_cpow_mul_sin_mul_Gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * (n + 1)) :
    chi s = 2 ^ s * (π : ℂ) ^ (s - 1) * sin ((π : ℂ) * s / 2) * Gamma (1 - s) := by
  have hodd : ∀ n : ℕ, (1 : ℂ) - s ≠ -(2 * n + 1) := fun n h ↦ hs n (by linear_combination -h)
  have key := Gammaℝ_div_Gammaℝ_one_sub hodd
  rw [show (1 : ℂ) - (1 - s) = s by ring] at key
  have h2 : (2 : ℂ) ^ (s - 1) * 2 = 2 ^ s := by
    nth_rewrite 2 [show (2 : ℂ) = 2 ^ (1 : ℂ) by rw [cpow_one]]
    rw [← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  rw [chi, key, Gammaℂ_def, show (π : ℂ) * (1 - s) / 2 = π / 2 - π * s / 2 by ring,
    cos_pi_div_two_sub, show -(1 - s) = s - 1 by ring,
    show ((2 : ℂ) * π) = ((2 : ℝ) : ℂ) * ((π : ℝ) : ℂ) by norm_num,
    mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]
  push_cast
  rw [← h2]
  ring

theorem differentiableAt_chi {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 * n + 1) : DifferentiableAt ℂ chi s := by
  have hfun : chi = fun z : ℂ ↦ (π : ℂ) ^ (z - 1 / 2) * Gamma ((1 - z) / 2) * (Gamma (z / 2))⁻¹ :=
    funext fun z ↦ by rw [chi_eq_cpow_mul_Gamma_div_Gamma, div_eq_mul_inv]
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (π : ℂ) ^ (z - 1 / 2)) s :=
    (differentiableAt_id.sub_const _).const_cpow (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Gamma ((1 - z) / 2)) s :=
    (differentiableAt_Gamma _ fun m hm ↦ hs m (by linear_combination -2 * hm)).comp s
      (((differentiableAt_const 1).sub differentiableAt_id).div_const 2)
  have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (Gamma (z / 2))⁻¹) s :=
    (differentiable_one_div_Gamma _).comp s (differentiableAt_id.div_const 2)
  rw [hfun]
  exact (h1.mul h2).mul h3

end Complex
end

-- Adapted from Zeta/RiemannSiegel/Siegel.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex Filter

open scoped Real Topology

namespace Zeta.RiemannSiegel

theorem tendsto_contourIntegral_atTop_nhds_riemannZeta_add_contourIntegral_half {s : ℂ}
    (hs : 1 < s.re) :
    Tendsto (fun ν : ℕ ↦ contourIntegral s ((ν : ℝ) + 1 / 2)) atTop
      (𝓝 (riemannZeta s + contourIntegral s (1 / 2))) := by
  have hsum : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact (Complex.summable_one_div_nat_cpow.mpr hs).hasSum

  have hcast : ∀ ν : ℕ, ∑ n ∈ Finset.range (ν + 1), 1 / (n : ℂ) ^ s
      = ∑ i ∈ Finset.Icc 1 ν, (i : ℂ) ^ (-s) := fun ν ↦ by
    rw [show Finset.range (ν + 1) = insert 0 (Finset.Icc 1 ν) from by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia,
      Finset.sum_insert (by simp)]
    simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs), Complex.cpow_neg]
  refine ((hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add_const
    (contourIntegral s (1 / 2))).congr fun ν ↦ ?_
  rw [Function.comp_apply, hcast ν, sum_cpow_neg_eq_contourIntegral_sub_contourIntegral s ν]
  ring

theorem differentiable_mirrorContourIntegral_one_sub {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 2) :
    Differentiable ℂ fun s ↦ mirrorContourIntegral (1 - s) a := fun s ↦ by
  rw [show (fun s : ℂ ↦ mirrorContourIntegral (1 - s) a)
      = starRingEnd ℂ ∘ (fun u : ℂ ↦ contourIntegral (1 - u) a) ∘ starRingEnd ℂ from
    funext fun u ↦ by simp [mirrorContourIntegral]]
  exact differentiableAt_conj_conj_iff.2
    ((differentiable_contourIntegral_of_le_half ha0 ha _).fun_comp' _
      ((differentiableAt_const 1).sub differentiableAt_fun_id))

theorem riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero_of_one_lt {s : ℂ}
    (hs : 1 < s.re) (hodd : ∀ n : ℕ, s ≠ 2 * n + 1) :
    riemannZeta s + contourIntegral s (1 / 2)
      + Complex.chi s * mirrorContourIntegral (1 - s) (1 / 2) = 0 := by
  rw [riemannZeta_add_contourIntegral_half_eq hs, mirrorContourIntegral_one_sub_eq hs,
    show ((2 * π : ℝ) : ℂ) = 2 * (π : ℂ) by push_cast; ring]
  linear_combination (-(exp (-((π / 4 : ℝ) * I * (2 - s))) * mirrorHankelIntegral (1 - s))) *
    Complex.chi_mul_cos hodd

private theorem isClosed_range_two_mul_natCast_add_one :
    IsClosed (Set.range fun n : ℕ ↦ 2 * (n : ℂ) + 1) := by
  simpa [Set.range_comp, Function.comp_def] using
    (((Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).trans (Homeomorph.addRight 1)).isClosedMap.comp
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap.comp
        Nat.isClosedEmbedding_coe_real.isClosedMap)).isClosed_range

theorem riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero {s : ℂ}
    (hodd : ∀ n : ℕ, s ≠ 2 * n + 1) :
    riemannZeta s + contourIntegral s (1 / 2)
      + Complex.chi s * mirrorContourIntegral (1 - s) (1 / 2) = 0 := by
  set S : Set ℂ := Set.range fun n : ℕ ↦ 2 * (n : ℂ) + 1 with hS
  have hmem : ∀ z : ℂ, z ∈ Sᶜ ↔ ∀ n : ℕ, z ≠ 2 * n + 1 := fun z ↦ by simp [hS, eq_comm]
  set F : ℂ → ℂ := fun z ↦ riemannZeta z + contourIntegral z (1 / 2)
    + Complex.chi z * mirrorContourIntegral (1 - z) (1 / 2)

  have hdiff : DifferentiableOn ℂ F Sᶜ := fun z hz ↦ by
    have hz' := (hmem z).1 hz
    exact (((differentiableAt_riemannZeta fun h ↦ hz' 0 (by rw [h]; norm_num)).add
      (differentiable_contourIntegral_of_le_half (by norm_num) le_rfl z)).add
      ((Complex.differentiableAt_chi hz').mul
        (differentiable_mirrorContourIntegral_one_sub (by norm_num) le_rfl z)))
      |>.differentiableWithinAt

  have hconn : IsPreconnected (Sᶜ : Set ℂ) :=
    ((Set.countable_range _).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hz₀ : (2 + I : ℂ) ∈ (Sᶜ : Set ℂ) :=
    (hmem _).2 fun n h ↦ by simpa using congrArg Complex.im h

  have hev : F =ᶠ[𝓝 (2 + I : ℂ)] 0 := by
    have hU : IsOpen {z : ℂ | 1 < z.re ∧ z.im ≠ 0} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_ne.preimage continuous_im)
    filter_upwards [hU.mem_nhds (show 1 < (2 + I : ℂ).re ∧ (2 + I : ℂ).im ≠ 0 by norm_num)]
      with z hz
    exact riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero_of_one_lt hz.1
      fun n h ↦ hz.2 (by simpa using congrArg Complex.im h)
  exact (hdiff.analyticOnNhd isClosed_range_two_mul_natCast_add_one.isOpen_compl)
    |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀ hev ((hmem s).2 hodd)

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/Analysis/SpecialFunctions/Arctan.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open scoped Real

namespace Real

theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hsq : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := mul_self_sqrt hpos.le
  have hsin : sin (2 * arctan x) = 2 * (x / (1 + x ^ 2)) := by
    rw [sin_two_mul, sin_arctan, cos_arctan, mul_assoc, div_mul_div_comm, mul_one, hsq]
  have hle : sin (2 * arctan x) ≤ 2 * arctan x := sin_le (by positivity)
  rw [hsin] at hle
  linarith

end Real
end

-- Adapted from Zeta/RiemannSiegel/Phase.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Complex

open scoped Real

namespace Zeta.RiemannSiegel

noncomputable def lineArg (r : ℝ) : ℝ := Real.arctan (1 + 2 * r) - π / 4

@[simp]
theorem lineArg_zero : lineArg 0 = 0 := by simp [lineArg, Real.arctan_one]

private theorem lineArg_neg_half : lineArg (-(1 / 2)) = -(π / 4) := by norm_num [lineArg]

theorem strictMono_lineArg : StrictMono lineArg := fun _ _ h ↦ by
  simpa [lineArg] using Real.arctan_lt_arctan_iff.2 (by linarith)

theorem lineArg_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lineArg r :=
  lineArg_zero ▸ strictMono_lineArg.monotone hr

theorem lineArg_nonpos {r : ℝ} (hr : r ≤ 0) : lineArg r ≤ 0 :=
  lineArg_zero ▸ strictMono_lineArg.monotone hr

theorem hasDerivAt_lineArg (r : ℝ) : HasDerivAt lineArg (2 / (1 + (1 + 2 * r) ^ 2)) r := by
  have h : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y) 2 r := by
    simpa using ((hasDerivAt_id r).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have h' := h.arctan.sub_const (π / 4)
  rw [show 1 / (1 + (1 + 2 * r) ^ 2) * 2 = 2 / (1 + (1 + 2 * r) ^ 2) by ring] at h'
  exact h'

theorem lineArg_eq_arctan {r : ℝ} (hr : -1 < r) : lineArg r = Real.arctan (r / (1 + r)) := by
  have h := Real.arctan_add (x := 1 + 2 * r) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one, show (1 + 2 * r + -1) / (1 - (1 + 2 * r) * -1)
      = r / (1 + r) by
    rw [show (1 : ℝ) - (1 + 2 * r) * -1 = 2 * (1 + r) by ring,
      show (1 : ℝ) + 2 * r + -1 = 2 * r by ring, mul_div_mul_left _ _ two_ne_zero]] at h
  rw [lineArg]
  linarith

private theorem lineArg_le_div {r : ℝ} (hr : 0 ≤ r) : lineArg r ≤ r / (1 + r) := by
  rw [lineArg_eq_arctan (by linarith)]
  exact atan_upper_oma (by positivity)

theorem lineArg_le_self {r : ℝ} (hr : 0 ≤ r) : lineArg r ≤ r :=
  (lineArg_le_div hr).trans <| by rw [div_le_iff₀ (by linarith)]; nlinarith

private theorem lineArg_le_div_one_sub {r : ℝ} (hr : -(1 / 2) ≤ r) (hr0 : r ≤ 0) :
    lineArg r ≤ (r - 2 * r ^ 2) / (1 - r) := by
  have hne : (1 : ℝ) - r ≠ 0 := ne_of_gt (by linarith)
  have hd : ∀ x : ℝ, x < 1 → HasDerivAt (fun y : ℝ ↦ 2 * y + 1 - 1 / (1 - y) - lineArg y)
      (2 - (0 * (1 - x) - 1 * (0 - 1)) / (1 - x) ^ 2 - 2 / (1 + (1 + 2 * x) ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    exact (h1.sub ((hasDerivAt_const x (1 : ℝ)).div
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      (sub_ne_zero_of_ne hx.ne'))).sub (hasDerivAt_lineArg x)
  have hanti : AntitoneOn (fun y : ℝ ↦ 2 * y + 1 - 1 / (1 - y) - lineArg y)
      (Set.Icc (-(1 / 2) : ℝ) 0) := by
    have hmem : ∀ x ∈ interior (Set.Icc (-(1 / 2) : ℝ) 0), -(1 / 2) < x ∧ x < 0 := fun x hx ↦ by
      rwa [interior_Icc, Set.mem_Ioo] at hx
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun x ↦ 2 - (0 * (1 - x) - 1 * (0 - 1)) / (1 - x) ^ 2 - 2 / (1 + (1 + 2 * x) ^ 2))
      (fun x hx ↦ (hd x (by linarith [(Set.mem_Icc.1 hx).2])).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (by linarith [(hmem x hx).2])).hasDerivWithinAt) fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := hmem x hx
    have hden : (0 : ℝ) < 1 + (1 + 2 * x) ^ 2 := by positivity
    have hden' : (0 : ℝ) < (1 - x) ^ 2 := pow_pos (by linarith) 2
    rw [show (0 * (1 - x) - 1 * (0 - 1)) / (1 - x) ^ 2 = 1 / (1 - x) ^ 2 by ring]

    have hkey : (2 : ℝ) ≤ 1 / (1 - x) ^ 2 + 2 / (1 + (1 + 2 * x) ^ 2) := by
      rw [div_add_div _ _ hden'.ne' hden.ne', le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg x) (by nlinarith : (0 : ℝ) ≤ 5 + 4 * x - 4 * x ^ 2)]
    linarith
  have h := hanti (Set.mem_Icc.2 ⟨hr, hr0⟩) (Set.mem_Icc.2 ⟨by norm_num, le_rfl⟩) hr0
  norm_num [lineArg_zero] at h
  rw [show (r - 2 * r ^ 2) / (1 - r) = 2 * r + 1 - (1 - r)⁻¹ by field_simp; ring]
  linarith

theorem lineArg_le (r : ℝ) : lineArg r ≤ r + r ^ 2 / 2 := by
  rcases le_total 0 r with hr | hr
  · nlinarith [lineArg_le_self hr, sq_nonneg r]
  rcases le_total (-(1 / 2) : ℝ) r with hr' | hr'
  · refine (lineArg_le_div_one_sub hr' hr).trans ?_
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - r)]
    nlinarith [mul_nonneg (sq_nonneg r) (by linarith : (0 : ℝ) ≤ 3 - r)]
  · -- `g(r) ≤ g(-½) = -π/4 < -½ ≤ r + r²/2`
    have h : lineArg r ≤ -(π / 4) := lineArg_neg_half ▸ strictMono_lineArg.monotone hr'
    linarith [Real.pi_gt_three, sq_nonneg (r + 1)]

theorem lineArg_le_sub_div {r : ℝ} (hr : -(1 / 2) ≤ r) : lineArg r ≤ r - r ^ 2 / (1 + |r|) := by
  rcases le_total 0 r with h | h
  · have hne : (1 : ℝ) + r ≠ 0 := by positivity
    have heq : r - r ^ 2 / (1 + r) = r / (1 + r) := by field_simp; ring
    rw [abs_of_nonneg h, heq]
    exact lineArg_le_div h
  · have hne : (1 : ℝ) - r ≠ 0 := (show (0 : ℝ) < 1 - r by linarith).ne'
    have heq : r - r ^ 2 / (1 + -r) = (r - 2 * r ^ 2) / (1 - r) := by
      rw [show (1 : ℝ) + -r = 1 - r by ring]
      field_simp
      ring
    rw [abs_of_nonpos h, heq]
    exact lineArg_le_div_one_sub hr h

theorem mul_lineArg_le (c r : ℝ) : c * lineArg r ≤ |c| * (|r| + (r - lineArg r)) := by
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]
    nlinarith [lineArg_nonneg h, lineArg_le_self h, le_abs_self c, abs_nonneg c]
  · rw [abs_of_nonpos h]
    nlinarith [lineArg_nonpos h, neg_abs_le c, abs_nonneg c]

theorem mul_lineArg_sub_le {lam r : ℝ} (hone : |lam - 1| ≤ 1) :
    lam * lineArg r - r - r ^ 2 ≤ -(r ^ 2 / 2) + |lam - 1| * |r| := by

  linarith [mul_lineArg_le (lam - 1) r, mul_nonneg (abs_nonneg (lam - 1)) (sq_nonneg r),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - |lam - 1|)
      (by linarith [lineArg_le r] : (0 : ℝ) ≤ r ^ 2 / 2 + (r - lineArg r))]

theorem mul_lineArg_sub_le' {lam r : ℝ} (hone : |lam - 1| ≤ 1) (hr : -(1 / 2) ≤ r) :
    lam * lineArg r - r - r ^ 2
      ≤ -r ^ 2 - (1 - |lam - 1|) * (r ^ 2 / (1 + |r|)) + |lam - 1| * |r| := by
  linarith [mul_lineArg_le (lam - 1) r,
    mul_le_mul_of_nonneg_left
      (by linarith [lineArg_le_sub_div hr] : r ^ 2 / (1 + |r|) ≤ r - lineArg r)
      (by linarith : (0 : ℝ) ≤ 1 - |lam - 1|)]

theorem mul_lineArg_sub_le_of_le_neg_half {lam r : ℝ} (hlam : 2 / π ≤ lam) (hr : r ≤ -(1 / 2)) :
    lam * lineArg r - r - r ^ 2 ≤ -(r ^ 2 / 2) := by
  have hg : lineArg r ≤ -(π / 4) := lineArg_neg_half ▸ strictMono_lineArg.monotone hr
  have hg0 : lineArg r ≤ 0 := by linarith [Real.pi_pos]

  have h2 : 2 / π * lineArg r ≤ -(1 / 2) := by
    have h := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 / π)
    rwa [show 2 / π * -(π / 4) = -(1 / 2) by field_simp; norm_num] at h
  linarith [mul_le_mul_of_nonpos_right hlam hg0, sq_nonneg (r + 1)]

theorem slantArg_line_eq_lineArg {a : ℝ} (ha : 0 < a) (w : ℝ) :
    slantArg (line a w) = lineArg (w / a) := by
  rw [slantArg_line ha, lineArg, show (a + 2 * w) / a = 1 + 2 * (w / a) by field_simp]

noncomputable def phase (t a w : ℝ) : ℝ := t * slantArg (line a w) - 2 * π * w * (a + w)

theorem norm_slantCpow_mul_exp_eq_phase {a : ℝ} (ha : a ≠ 0) (t w : ℝ) :
    ‖slantCpow (line a w) (-(1 / 2 + (t : ℂ) * I)) * exp (π * I * line a w ^ 2)‖
      = ‖line a w‖ ^ (-(1 / 2) : ℝ) * Real.exp (phase t a w) := by
  rw [norm_mul, norm_slantCpow (line_ne_zero ha w), Complex.norm_exp_pi_mul_I_mul_sq,
    line_re, line_im, phase,
    show (-(1 / 2 + (t : ℂ) * I)).re = -(1 / 2) by simp,
    show (-(1 / 2 + (t : ℂ) * I)).im = -t by simp,
    show Real.exp (slantArg (line a w) * -t) = (Real.exp (t * slantArg (line a w)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring,
    div_eq_mul_inv, inv_inv, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem phase_le_of_le {t a : ℝ} (ha : 0 < a) {w R : ℝ}
    (h : t / (2 * π) / a ^ 2 * lineArg (w / a) - w / a - (w / a) ^ 2 ≤ R) :
    phase t a w ≤ 2 * π * a ^ 2 * R := by
  have ha' : a ≠ 0 := ha.ne'
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * π * a ^ 2)
  rw [show 2 * π * a ^ 2 * (t / (2 * π) / a ^ 2 * lineArg (w / a) - w / a - (w / a) ^ 2)
      = t * lineArg (w / a) - 2 * π * w * (a + w) by field_simp; ring] at h2
  rwa [phase, slantArg_line_eq_lineArg ha]

private theorem abs_div_sq_sub_one_le {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a)
    (hT : t / (2 * π) ≤ 2 * a ^ 2) : |t / (2 * π) / a ^ 2 - 1| ≤ 1 := by
  have ha₂ : (0 : ℝ) < a ^ 2 := by positivity
  have h0 : 0 ≤ t / (2 * π) / a ^ 2 := by positivity
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ ha₂]
  linarith

private theorem abs_div_sq_sub_one_eq {t a : ℝ} (ha : 0 < a) :
    |t / (2 * π) / a ^ 2 - 1| = |t / (2 * π) - a ^ 2| / a ^ 2 := by
  have ha' : a ≠ 0 := ha.ne'
  have ha₂ : (0 : ℝ) < a ^ 2 := by positivity
  rw [show t / (2 * π) / a ^ 2 - 1 = (t / (2 * π) - a ^ 2) / a ^ 2 by field_simp,
    abs_div, abs_of_pos ha₂]

theorem phase_le {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hT : t / (2 * π) ≤ 2 * a ^ 2) (w : ℝ) :
    phase t a w ≤ -(π * w ^ 2) + 2 * π * |t / (2 * π) - a ^ 2| / a * |w| := by
  have ha' : a ≠ 0 := ha.ne'
  refine (phase_le_of_le ha
    (mul_lineArg_sub_le (r := w / a) (abs_div_sq_sub_one_le ht ha hT))).trans_eq ?_
  rw [abs_div_sq_sub_one_eq ha, abs_div, abs_of_pos ha]
  field_simp

theorem phase_le' {t a : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hT : t / (2 * π) ≤ 2 * a ^ 2)
    {w : ℝ} (hw : -(a / 2) ≤ w) :
    phase t a w
      ≤ -(2 * π * w ^ 2)
        - (1 - |t / (2 * π) - a ^ 2| / a ^ 2) * (2 * π * a * w ^ 2 / (a + |w|))
        + 2 * π * |t / (2 * π) - a ^ 2| / a * |w| := by
  have ha' : a ≠ 0 := ha.ne'
  have hr : -(1 / 2 : ℝ) ≤ w / a := by rw [le_div_iff₀ ha]; linarith
  refine (phase_le_of_le ha
    (mul_lineArg_sub_le' (r := w / a) (abs_div_sq_sub_one_le ht ha hT) hr)).trans_eq ?_
  rw [abs_div_sq_sub_one_eq ha, abs_div, abs_of_pos ha,
    show (1 : ℝ) + |w| / a = (a + |w|) / a by field_simp]
  field_simp

theorem phase_le_of_le_neg_half {t a : ℝ} (ha : 0 < a) (hT : 2 / π * a ^ 2 ≤ t / (2 * π))
    {w : ℝ} (hw : w ≤ -(a / 2)) :
    phase t a w ≤ -(π * w ^ 2) := by
  have ha' : a ≠ 0 := ha.ne'
  have hlam : 2 / π ≤ t / (2 * π) / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hT
  have hr : w / a ≤ -(1 / 2 : ℝ) := by rw [div_le_iff₀ ha]; linarith
  refine (phase_le_of_le ha
    (mul_lineArg_sub_le_of_le_neg_half (r := w / a) hlam hr)).trans_eq ?_
  field_simp

end Zeta.RiemannSiegel
end

-- Adapted from Zeta/Gamma/HalfPlane.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
namespace Complex

theorem ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  rintro rfl; exact absurd hz (by simp)

theorem differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z :=
  Complex.differentiableAt_Gamma z (ne_neg_natCast_of_re_pos hz)

theorem isPreconnected_re_pos : IsPreconnected {z : ℂ | 0 < z.re} :=
  (convex_halfSpace_re_gt 0).isPreconnected

theorem differentiableOn_Gamma_re_pos : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
  fun _ hz ↦ (differentiableAt_Gamma_of_re_pos hz).differentiableWithinAt

theorem analyticOnNhd_Gamma_re_pos : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
  differentiableOn_Gamma_re_pos.analyticOnNhd (isOpen_re_gt 0)

theorem differentiableOn_digamma_re_pos :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  rw [Complex.digamma_def]
  exact (differentiableOn_Gamma_re_pos.deriv (isOpen_re_gt 0)).div differentiableOn_Gamma_re_pos
    fun _ hz ↦ Complex.Gamma_ne_zero_of_re_pos hz

theorem differentiableAt_digamma {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.digamma s :=
  (differentiableOn_digamma_re_pos.analyticOnNhd (isOpen_re_gt 0) s hs).differentiableAt

end Complex
end

-- Adapted from Zeta/Summation/Basic.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem integral_interval_eq {f f' : ℝ → E} {n : ℝ}
    (hf : ∀ x ∈ Set.uIcc n (n + 1), HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume n (n + 1)) :
    ∫ x in n..(n + 1), f x
      = (2⁻¹ : ℝ) • (f n + f (n + 1)) - ∫ x in n..(n + 1), bernoulliFun 1 (x - n) • f' x := by

  have hu : ∀ x ∈ Set.uIcc n (n + 1),
      HasDerivAt (fun y ↦ bernoulliFun 1 (y - n)) ((fun _ ↦ (1 : ℝ)) x) x := by
    intro x _
    have hcomp := (hasDerivAt_bernoulliFun 1 (x - n)).comp x ((hasDerivAt_id x).sub_const n)
    simp only [Nat.cast_one, Nat.sub_self, bernoulliFun_zero, mul_one] at hcomp
    exact hcomp
  have key := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hf intervalIntegrable_const hf'
  simp only [add_sub_cancel_left, sub_self, bernoulliFun_one, one_smul] at key
  simp only [bernoulliFun_one]
  rw [key]
  module

private theorem integral_unitInterval_eq {f f' : ℝ → E}
    (hf : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume 0 1) :
    ∫ x in (0 : ℝ)..1, f x
      = (2⁻¹ : ℝ) • (f 0 + f 1) - ∫ x in (0 : ℝ)..1, bernoulliFun 1 x • f' x := by
  have h := integral_interval_eq (n := 0) (f := f) (f' := f')
    (by simpa using hf) (by simpa using hf')
  simpa only [zero_add, sub_zero] using h

private theorem integral_bernoulliFun_smul_eq {g g' : ℝ → E} {n : ℝ} {q : ℕ} (hq : q ≠ 0)
    (hg : ∀ x ∈ Set.uIcc n (n + 1), HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume n (n + 1)) :
    ∫ x in n..(n + 1), bernoulliFun q (x - n) • g x
      = ((bernoulli (q + 1) : ℝ) / ((q : ℝ) + 1)) • (g (n + 1) - g n)
        - (1 / ((q : ℝ) + 1)) • ∫ x in n..(n + 1), bernoulliFun (q + 1) (x - n) • g' x := by
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity

  have hu : ∀ x ∈ Set.uIcc n (n + 1),
      HasDerivAt (fun y ↦ bernoulliFun (q + 1) (y - n) / ((q : ℝ) + 1))
        (bernoulliFun q (x - n)) x := by
    intro x _
    have hcomp := ((hasDerivAt_bernoulliFun (q + 1) (x - n)).comp x
      ((hasDerivAt_id x).sub_const n)).div_const ((q : ℝ) + 1)
    have hval : ((q + 1 : ℕ) : ℝ) * bernoulliFun ((q + 1) - 1) (x - n) * 1 / ((q : ℝ) + 1)
        = bernoulliFun q (x - n) := by
      rw [show (q + 1) - 1 = q by lia, mul_one]; push_cast
      exact mul_div_cancel_left₀ _ hq1
    rwa [hval] at hcomp
  have hu' : IntervalIntegrable (fun x ↦ bernoulliFun q (x - n)) volume n (n + 1) :=
    (by fun_prop : Continuous fun x ↦ bernoulliFun q (x - n)).intervalIntegrable _ _
  have key := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hg hu' hg'
  simp only [add_sub_cancel_left, sub_self, bernoulliFun_eval_zero,
    bernoulliFun_endpoints_eq_of_ne_one (show q + 1 ≠ 1 by lia)] at key

  have hfac : (∫ x in n..(n + 1), (bernoulliFun (q + 1) (x - n) / ((q : ℝ) + 1)) • g' x)
      = ((q : ℝ) + 1)⁻¹ • ∫ x in n..(n + 1), bernoulliFun (q + 1) (x - n) • g' x := by
    simp_rw [div_eq_inv_mul, mul_smul, intervalIntegral.integral_smul]
  rw [hfac] at key
  rw [one_div, smul_sub, key]
  module

private theorem integral_interval_eq_tower {n : ℝ} (F : ℕ → ℝ → E) {p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc n (n + 1), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume n (n + 1)) :
    ∫ x in n..(n + 1), F 0 x
      = (2⁻¹ : ℝ) • (F 0 n + F 0 (n + 1))
        + ∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (n + 1) - F q n)
        + ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∫ x in n..(n + 1), bernoulliFun p (x - n) • F p x := by
  revert hderiv hF_int
  induction p, hp using Nat.le_induction with
  | base =>
    intro hderiv hF_int
    have hbase := integral_interval_eq (f := F 0) (f' := F 1)
      (hderiv 0 one_pos) (hF_int 1 one_pos le_rfl)
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    rw [hbase]
    module
  | succ p hp ih =>
    intro hderiv hF_int
    have IH := ih (fun q hq ↦ hderiv q (Nat.lt_succ_of_lt hq))
      (fun q hq0 hqp ↦ hF_int q hq0 (hqp.trans (Nat.le_succ p)))
    have hrec := integral_bernoulliFun_smul_eq (g := F p) (g' := F (p + 1)) (n := n) (q := p)
      (Nat.one_le_iff_ne_zero.mp hp) (hderiv p (Nat.lt_succ_self p))
      (hF_int (p + 1) (Nat.succ_pos p) le_rfl)
    rw [Finset.sum_Ico_succ_top (by lia : 1 ≤ p), IH, hrec, pow_succ, Nat.factorial_succ]
    have hp0 : (p ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
    have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    match_scalars <;> field_simp

private theorem uIcc_add_natCast_subset_uIcc (a : ℝ) {N k : ℕ} (hk : k < N) :
    Set.uIcc (a + (k : ℝ)) (a + (k : ℝ) + 1) ⊆ Set.uIcc a (a + N) := by
  have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  apply Set.uIcc_subset_uIcc <;> rw [Set.mem_uIcc] <;> left <;> constructor <;> linarith

private theorem integral_eq_tower_sum {a : ℝ} (F : ℕ → ℝ → E) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc a (a + N), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume a (a + N)) :
    ∫ x in a..(a + N), F 0 x
      = (∑ n ∈ Finset.range N, (2⁻¹ : ℝ) • (F 0 (a + n) + F 0 (a + n + 1)))
        + (∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (a + N) - F q a))
        + ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
            ∫ x in (a + n)..(a + n + 1), bernoulliFun p (x - (a + n)) • F p x := by

  have hsub : ∀ k, k < N → Set.uIcc (a + (k : ℝ)) (a + (k : ℝ) + 1) ⊆ Set.uIcc a (a + N) :=
    fun _ hk ↦ uIcc_add_natCast_subset_uIcc a hk

  have hcont0 : ContinuousOn (F 0) (Set.uIcc a (a + N)) := fun x hx ↦
    (hderiv 0 hp x hx).continuousAt.continuousWithinAt
  have hconcat :
      (∑ k ∈ Finset.range N, ∫ x in (a + (k : ℝ))..(a + (k : ℝ) + 1), F 0 x)
        = ∫ x in a..(a + N), F 0 x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := F 0)
      (a := fun k ↦ a + (k : ℝ)) (n := N)
      (fun k hk ↦ by
        have := (hcont0.mono (hsub k hk)).intervalIntegrable (μ := volume)
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using this)
    simpa [add_assoc] using h

  have hstep : ∀ k ∈ Finset.range N,
      (∫ x in (a + (k : ℝ))..(a + (k : ℝ) + 1), F 0 x)
        = (2⁻¹ : ℝ) • (F 0 (a + (k : ℝ)) + F 0 (a + (k : ℝ) + 1))
          + (∑ q ∈ Finset.Ico 1 p,
              ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ))
                • (F q (a + (k : ℝ) + 1) - F q (a + (k : ℝ))))
          + ((-1 : ℝ) ^ p / (p ! : ℝ))
              • ∫ x in (a + (k : ℝ))..(a + (k : ℝ) + 1),
                  bernoulliFun p (x - (a + (k : ℝ))) • F p x := by
    intro k hk
    rw [Finset.mem_range] at hk
    exact integral_interval_eq_tower (n := a + (k : ℝ)) F hp
      (fun q hq x hx ↦ hderiv q hq x (hsub k hk hx))
      (fun q hq0 hqp ↦ (hF_int q hq0 hqp).mono_set (hsub k hk))

  have hbern :
      (∑ k ∈ Finset.range N, ∑ q ∈ Finset.Ico 1 p,
          ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ))
            • (F q (a + (k : ℝ) + 1) - F q (a + (k : ℝ))))
        = ∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (a + N) - F q a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ ↦ ?_)
    rw [← Finset.smul_sum]
    congr 1
    have h := Finset.sum_range_sub (fun k ↦ F q (a + (k : ℝ))) N
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h

  rw [← hconcat, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hbern, ← Finset.smul_sum, ← Finset.smul_sum]

omit [CompleteSpace E] in

private theorem sum_trapezoid_eq (a : ℝ) (g : ℝ → E) (N : ℕ) :
    ∑ n ∈ Finset.range N, (2⁻¹ : ℝ) • (g (a + (n : ℝ)) + g (a + (n : ℝ) + 1))
      = (∑ n ∈ Finset.range (N + 1), g (a + (n : ℝ))) - (2⁻¹ : ℝ) • (g a + g (a + (N : ℝ))) := by
  induction N with
  | zero => simp; module
  | succ M ih =>
    rw [Finset.sum_range_succ _ M, ih, Finset.sum_range_succ _ (M + 1)]
    push_cast
    simp only [← add_assoc]
    module

private theorem sum_eq_tower_integral {a : ℝ} (F : ℕ → ℝ → E) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc a (a + N), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume a (a + N)) :
    ∑ n ∈ Finset.range (N + 1), F 0 (a + n)
      = (∫ x in a..(a + N), F 0 x) + (2⁻¹ : ℝ) • (F 0 a + F 0 (a + N))
        - (∑ q ∈ Finset.Ico 1 p,
            ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • (F q (a + N) - F q a))
        - ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
            ∫ x in (a + n)..(a + n + 1), bernoulliFun p (x - (a + n)) • F p x := by
  rw [integral_eq_tower_sum F hp hderiv hF_int, sum_trapezoid_eq a (F 0) N]
  abel

omit [CompleteSpace E] in

private theorem sum_Ico_bernoulli_collapse (c : ℕ → E) (p : ℕ) :
    ∑ q ∈ Finset.Ico 1 p,
        ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • c q
      = -∑ k ∈ Finset.Ico 1 (p / 2 + 1),
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) • c (2 * k - 1) := by

  have hne : ∀ q ∈ Finset.Ico 1 p,
      ((-1 : ℝ) ^ q * (bernoulli (q + 1) : ℝ) / ((q + 1)! : ℝ)) • c q ≠ 0 → Odd q := by
    intro q hq hne0
    rw [Finset.mem_Ico] at hq
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    apply hne0
    simp [bernoulli_eq_zero_of_odd hodd.add_one (by lia)]
  rw [← Finset.sum_filter_of_ne hne, ← Finset.sum_neg_distrib]

  refine Finset.sum_bij' (fun q _ ↦ (q + 1) / 2) (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ ?_ ?_
  · rintro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq ⊢
    obtain ⟨⟨_, hqp⟩, m, rfl⟩ := hq
    lia
  · rintro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
    exact ⟨⟨by lia, by lia⟩, k - 1, by lia⟩
  · rintro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq
    obtain ⟨_, m, rfl⟩ := hq
    change 2 * ((2 * m + 1 + 1) / 2) - 1 = 2 * m + 1
    lia
  · rintro k hk
    simp only [Finset.mem_Ico] at hk
    show (2 * k - 1 + 1) / 2 = k
    lia
  · rintro q hq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hq
    obtain ⟨_, m, rfl⟩ := hq

    simp only [show (2 * m + 1 + 1) / 2 = m + 1 by lia]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by lia, show 2 * (m + 1) = 2 * m + 1 + 1 by lia,
      Odd.neg_one_pow ⟨m, rfl⟩]
    module

private theorem sum_eq_tower_integral_even {a : ℝ} (F : ℕ → ℝ → E) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc a (a + N), HasDerivAt (F q) (F (q + 1) x) x)
    (hF_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (F q) volume a (a + N)) :
    ∑ n ∈ Finset.range (N + 1), F 0 (a + n)
      = (∫ x in a..(a + N), F 0 x) + (2⁻¹ : ℝ) • (F 0 a + F 0 (a + N))
        + (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
              • (F (2 * k - 1) (a + N) - F (2 * k - 1) a))
        - ((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
            ∫ x in (a + n)..(a + n + 1), bernoulliFun p (x - (a + n)) • F p x := by
  have hcol := sum_Ico_bernoulli_collapse (fun q ↦ F q (a + N) - F q a) p

  beta_reduce at hcol
  rw [sum_eq_tower_integral F hp hderiv hF_int, hcol]
  abel

private theorem integral_unitInterval_eq_tower {n : ℝ} {f : ℝ → E} {p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc n (n + 1),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x)
    (hf_int : ∀ q, 0 < q → q ≤ p → IntervalIntegrable (iteratedDeriv q f) volume n (n + 1)) :
    ∫ x in n..(n + 1), f x
      = (2⁻¹ : ℝ) • (f n + f (n + 1))
        - (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
              • (iteratedDeriv (2 * k - 1) f (n + 1) - iteratedDeriv (2 * k - 1) f n))
        + ((-1 : ℝ) ^ p / (p ! : ℝ))
            • ∫ x in n..(n + 1), bernoulliFun p (x - n) • iteratedDeriv p f x := by
  have hmain := integral_interval_eq_tower (n := n) (fun q ↦ iteratedDeriv q f) hp hderiv hf_int
  have hcol := sum_Ico_bernoulli_collapse
    (fun q ↦ iteratedDeriv q f (n + 1) - iteratedDeriv q f n) p
  beta_reduce at hcol
  simp only [iteratedDeriv_zero] at hmain ⊢
  rw [hmain, hcol]
  abel

omit [CompleteSpace E] in

private theorem sum_integral_bernoulliFun_eq (a : ℤ) (p N : ℕ) (G : ℝ → E)
    (hG : IntervalIntegrable G volume (a : ℝ) ((a : ℝ) + N)) :
    ∑ n ∈ Finset.range N,
        ∫ x in ((a : ℝ) + n)..((a : ℝ) + n + 1), bernoulliFun p (x - ((a : ℝ) + n)) • G x
      = ∫ x in (a : ℝ)..((a : ℝ) + N), bernoulliFun p (Int.fract x) • G x := by

  have hker : ∀ k, k < N → ∀ᵐ x ∂(volume : Measure ℝ),
      x ∈ Set.uIoc ((a : ℝ) + k) ((a : ℝ) + k + 1) →
        bernoulliFun p (x - ((a : ℝ) + k)) • G x = bernoulliFun p (Int.fract x) • G x := by
    intro k hk
    have hsing : {x : ℝ | x = (a : ℝ) + (k : ℝ) + 1}ᶜ ∈ (ae (volume : Measure ℝ)) := by
      rw [compl_mem_ae_iff, Set.ofPred_eq_eq_singleton]; exact Real.volume_singleton
    filter_upwards [hsing] with x hx hmem
    have hxne : x ≠ (a : ℝ) + (k : ℝ) + 1 := by simpa using hx
    rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at hmem
    have hlt : x < (a : ℝ) + (k : ℝ) + 1 := lt_of_le_of_ne hmem.2 hxne
    have hfr : Int.fract x = x - ((a : ℝ) + (k : ℝ)) := by
      rw [← Int.fract_sub_intCast x (a + k), Int.fract_eq_self.mpr
        ⟨by push_cast; linarith [hmem.1], by push_cast; linarith⟩]
      push_cast; ring
    rw [hfr]

  have hint : ∀ k, k < N →
      IntervalIntegrable (fun x ↦ bernoulliFun p (Int.fract x) • G x) volume
        ((a : ℝ) + k) ((a : ℝ) + k + 1) := by
    intro k hk
    have hHk : IntervalIntegrable (fun x ↦ bernoulliFun p (x - ((a : ℝ) + k)) • G x) volume
        ((a : ℝ) + k) ((a : ℝ) + k + 1) :=
      (hG.mono_set (uIcc_add_natCast_subset_uIcc (a : ℝ) hk)).continuousOn_smul (by fun_prop)
    refine hHk.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hker k hk

  rw [Finset.sum_congr rfl (fun k hk ↦
    intervalIntegral.integral_congr_ae (hker k (Finset.mem_range.mp hk)))]
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun x ↦ bernoulliFun p (Int.fract x) • G x) (a := fun k ↦ (a : ℝ) + (k : ℝ)) (n := N)
    (fun k hk ↦ by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hint k hk)
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h

noncomputable def eulerMaclaurinRemainder (p : ℕ) (f : ℝ → E) (a b : ℝ) : E :=
  ((-1 : ℝ) ^ (p + 1) / (p ! : ℝ))
    • ∫ x in a..b, bernoulliFun p (Int.fract x) • iteratedDeriv p f x

theorem eulerMaclaurin_sum_eq {f : ℝ → E} (a : ℤ) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + N),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x)
    (hf_int : ∀ q, 0 < q → q ≤ p →
      IntervalIntegrable (iteratedDeriv q f) volume (a : ℝ) ((a : ℝ) + N)) :
    ∑ n ∈ Finset.range (N + 1), f ((a : ℝ) + n)
      = (∫ x in (a : ℝ)..((a : ℝ) + N), f x) + (2⁻¹ : ℝ) • (f (a : ℝ) + f ((a : ℝ) + N))
        + (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ))
              • (iteratedDeriv (2 * k - 1) f ((a : ℝ) + N) - iteratedDeriv (2 * k - 1) f (a : ℝ)))
        + eulerMaclaurinRemainder p f (a : ℝ) ((a : ℝ) + N) := by
  have hmain := sum_eq_tower_integral_even (a := (a : ℝ))
    (fun q ↦ iteratedDeriv q f) hp hderiv hf_int
  have hrem : eulerMaclaurinRemainder p f (a : ℝ) ((a : ℝ) + N)
      = -(((-1 : ℝ) ^ p / (p ! : ℝ)) • ∑ n ∈ Finset.range N,
          ∫ x in ((a : ℝ) + n)..((a : ℝ) + n + 1),
            bernoulliFun p (x - ((a : ℝ) + n)) • iteratedDeriv p f x) := by
    rw [eulerMaclaurinRemainder, ← sum_integral_bernoulliFun_eq a p N
      (iteratedDeriv p f) (hf_int p hp le_rfl), pow_succ, ← neg_smul]
    congr 1
    ring
  simp only [iteratedDeriv_zero] at hmain ⊢
  rw [hmain, hrem]
  abel
end

-- Adapted from Zeta/Summation/Complex.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory
open scoped Topology Nat

namespace Complex

theorem eulerMaclaurinRemainder_eq (p : ℕ) (f : ℝ → ℂ) (a b : ℝ) :
    eulerMaclaurinRemainder p f a b
      = (-1 : ℂ) ^ (p + 1) / (p ! : ℂ)
        * ∫ x in a..b, (bernoulliFun p (Int.fract x) : ℂ) * iteratedDeriv p f x := by
  rw [_root_.eulerMaclaurinRemainder]
  simp only [real_smul, ofReal_div, ofReal_pow, ofReal_neg, ofReal_one, ofReal_natCast]

theorem measurable_bernoulliFun_fract (p : ℕ) :
    Measurable (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ)) := by fun_prop

theorem exists_norm_bernoulliFun_fract_le (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖(bernoulliFun p (Int.fract x) : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_bernoulliFun p).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [Complex.norm_real]
  exact (hC _ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).trans (le_max_left _ _)

theorem aestronglyMeasurable_ofReal_cpow_Ioi {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ w) (volume.restrict (Set.Ioi c)) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const x w
    (Or.inr (lt_of_le_of_lt hc (Set.mem_Ioi.mp hx)).ne')).continuousWithinAt

theorem integrableOn_Ioi_bernoulliFun_fract_mul_of_norm_le (p : ℕ) {c : ℝ} {K : ℝ → ℂ}
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioi c))
    (hK : AEStronglyMeasurable K (volume.restrict (Set.Ioi c)))
    (hbound : ∀ x ∈ Set.Ioi c, ‖K x‖ ≤ h x) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) * K x) (Set.Ioi c) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_bernoulliFun_fract_le p
  refine Integrable.mono' (g := fun x ↦ C * h x) (hh.const_mul C)
    ((measurable_bernoulliFun_fract p).aestronglyMeasurable.mul hK) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul]
  exact mul_le_mul (hC x) (hbound x hx) (norm_nonneg _) hC0

theorem sum_eq {f : ℝ → ℂ} (a : ℤ) {N p : ℕ} (hp : 0 < p)
    (hderiv : ∀ q, q < p → ∀ x ∈ Set.uIcc (a : ℝ) ((a : ℝ) + N),
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x)
    (hf_int : ∀ q, 0 < q → q ≤ p →
      IntervalIntegrable (iteratedDeriv q f) volume (a : ℝ) ((a : ℝ) + N)) :
    ∑ n ∈ Finset.range (N + 1), f ((a : ℝ) + n)
      = (∫ x in (a : ℝ)..((a : ℝ) + N), f x) + (f (a : ℝ) + f ((a : ℝ) + N)) / 2
        + (∑ k ∈ Finset.Ico 1 (p / 2 + 1),
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
              * (iteratedDeriv (2 * k - 1) f ((a : ℝ) + N) - iteratedDeriv (2 * k - 1) f (a : ℝ)))
        + eulerMaclaurinRemainder p f (a : ℝ) ((a : ℝ) + N) := by
  rw [eulerMaclaurin_sum_eq a hp hderiv hf_int]
  simp only [real_smul, ofReal_div, ofReal_inv, ofReal_natCast, ofReal_ofNat]
  ring

private theorem hasDerivAt_cpow_closed_form (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (y : ℂ) ^ (-s - (j : ℂ)))
      ((-1 : ℂ) ^ (j + 1) * (ascPochhammer ℂ (j + 1)).eval s * (x : ℂ) ^ (-s - ((j : ℂ) + 1)))
      x := by
  by_cases he : -s - (j : ℂ) = 0
  · -- `s = -j`: the power is the constant `1` and the new rising factorial vanishes.
    have hsj : s + (j : ℂ) = 0 := by linear_combination -he
    have hp : (ascPochhammer ℂ (j + 1)).eval s = 0 := by
      rw [ascPochhammer_succ_eval, hsj, mul_zero]
    rw [he, hp]
    simp only [Complex.cpow_zero, mul_one, mul_zero, zero_mul]
    exact hasDerivAt_const x _
  · -- general case: differentiate the power via the cpow rule.
    have hpow := hasDerivAt_ofReal_cpow_const (r := -s - (j : ℂ)) hx.ne' he
    have key : (-1 : ℂ) ^ (j + 1) * (ascPochhammer ℂ (j + 1)).eval s
          * (x : ℂ) ^ (-s - ((j : ℂ) + 1))
        = ((-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s)
          * ((-s - (j : ℂ)) * (x : ℂ) ^ ((-s - (j : ℂ)) - 1)) := by
      rw [show -s - ((j : ℂ) + 1) = (-s - (j : ℂ)) - 1 from by ring, ascPochhammer_succ_eval]
      ring
    rw [key]
    exact hpow.const_mul _

theorem iteratedDeriv_cpow_ofReal_neg (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x
      = (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (x : ℂ) ^ (-s - (j : ℂ)) := by
  induction j generalizing x with
  | zero => simp [ascPochhammer_zero]
  | succ j ih =>
    have heq : iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s))
        =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (y : ℂ) ^ (-s - (j : ℂ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ih (Set.mem_Ioi.mp hy)
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_cpow_closed_form s j hx).deriv]
    push_cast
    ring

theorem hasDerivAt_iteratedDeriv_cpow_ofReal_neg (s : ℂ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s)))
      (iteratedDeriv (j + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) x) x := by
  have heq : iteratedDeriv j (fun y : ℝ ↦ (y : ℂ) ^ (-s))
      =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (y : ℂ) ^ (-s - (j : ℂ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx)
      fun y hy ↦ iteratedDeriv_cpow_ofReal_neg s j (Set.mem_Ioi.mp hy)
  rw [iteratedDeriv_cpow_ofReal_neg s (j + 1) hx]
  have hd := (hasDerivAt_cpow_closed_form s j hx).congr_of_eventuallyEq heq
  rw [show -s - ((j + 1 : ℕ) : ℂ) = -s - ((j : ℂ) + 1) by push_cast; ring]
  exact hd

theorem sum_cpow_eq (s : ℂ) (hs : s ≠ 1) (M N R : ℕ) (hN : 1 ≤ N) (hNR : N ≤ R) :
    ∑ n ∈ Finset.Icc N R, (n : ℂ) ^ (-s)
      = ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)
        + ((N : ℂ) ^ (-s) + (R : ℂ) ^ (-s)) / 2
        - (∑ k ∈ Finset.Icc 1 M,
            ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
              * (ascPochhammer ℂ (2 * k - 1)).eval s
              * ((R : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))
                  - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))))
        + eulerMaclaurinRemainder (2 * M + 1) (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (N : ℝ) (R : ℝ) := by
  set f : ℝ → ℂ := fun y : ℝ ↦ (y : ℂ) ^ (-s) with hf
  have hNa : ((N : ℤ) : ℝ) = (N : ℝ) := Int.cast_natCast N
  have hRN : ((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ) = (R : ℝ) := by push_cast [Nat.cast_sub hNR]; ring
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hNR)
  have hpos : Set.uIcc ((N : ℤ) : ℝ) (((N : ℤ) : ℝ) + ((R - N : ℕ) : ℝ)) ⊆ Set.Ioi (0 : ℝ) := by
    rw [hRN, hNa, Set.uIcc_of_le (by exact_mod_cast hNR)]
    exact fun x hx ↦ lt_of_lt_of_le hN0 hx.1
  have key := sum_eq (f := f) (N : ℤ) (N := R - N) (p := 2 * M + 1) (by positivity)
    (fun q _ x hx ↦ hasDerivAt_iteratedDeriv_cpow_ofReal_neg s q (hpos hx))
    (fun q _ _ ↦ ContinuousOn.intervalIntegrable fun x hx ↦
      (hasDerivAt_iteratedDeriv_cpow_ofReal_neg s q (hpos hx)).continuousAt.continuousWithinAt)

  rw [hRN, hNa, show Finset.Ico 1 ((2 * M + 1) / 2 + 1) = Finset.Icc 1 M from by
    ext x; rw [Finset.mem_Ico, Finset.mem_Icc]; lia] at key

  have hDeriv_eq : ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv j f x
        = (-1 : ℂ) ^ j * (ascPochhammer ℂ j).eval s * (x : ℂ) ^ (-s - (j : ℂ)) :=
    fun j _ hx ↦ iteratedDeriv_cpow_ofReal_neg s j hx

  have hLHS : ∑ n ∈ Finset.Icc N R, (n : ℂ) ^ (-s)
      = ∑ n ∈ Finset.range (R - N + 1), f ((N : ℝ) + (n : ℝ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show R + 1 - N = R - N + 1 from by lia]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hf]; push_cast; ring_nf

  have hIeq : (∫ x in (N : ℝ)..(R : ℝ), f x)
      = ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    simp only [hf]
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs (neg_injective h), ?_⟩)]
    · rw [show -s + 1 = 1 - s from by ring]; push_cast; ring_nf
    · rw [Set.uIcc_of_le (by exact_mod_cast hNR : (N : ℝ) ≤ R), Set.mem_Icc]
      exact fun ⟨h1, _⟩ ↦ absurd h1 (not_le.mpr hN0)

  have hEeq : (f (N : ℝ) + f (R : ℝ)) / 2 = ((N : ℂ) ^ (-s) + (R : ℂ) ^ (-s)) / 2 := by
    simp only [hf]; push_cast; ring_nf

  have hBeq : ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)
          * (iteratedDeriv (2 * k - 1) f (R : ℝ) - iteratedDeriv (2 * k - 1) f (N : ℝ))
      = -∑ k ∈ Finset.Icc 1 M,
          ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
            * (ascPochhammer ℂ (2 * k - 1)).eval s
            * ((R : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))
                - (N : ℂ) ^ (-s - ((2 * k - 1 : ℕ) : ℂ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hodd : (-1 : ℂ) ^ (2 * k - 1) = -1 :=
      Odd.neg_one_pow ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; lia⟩
    rw [hDeriv_eq _ _ hRpos, hDeriv_eq _ _ hN0, hodd]
    push_cast
    ring
  rw [hLHS, key, hIeq, hEeq, hBeq]
  ring

end Complex
end

-- Adapted from Zeta/Gamma/Stirling.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory
open scoped Topology Nat Real

namespace Complex.Stirling

private theorem isOpen_setOf_add_ofReal_ne_zero (s : ℂ) :
    IsOpen {y : ℝ | s + (y : ℂ) ≠ 0} :=
  isOpen_ne.preimage (continuous_const.add Complex.continuous_ofReal)

private theorem add_ofReal_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 ≤ x) :
    s + (x : ℂ) ≠ 0 :=
  Complex.ne_zero_of_re_pos (by simp only [Complex.add_re, Complex.ofReal_re]; linarith)

private theorem hasDerivAt_inv_add_closed_form (s : ℂ) (j : ℕ) {x : ℝ} (hx : s + (x : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (y : ℂ)) ^ (-(j + 1 : ℤ)))
      ((-1 : ℂ) ^ (j + 1) * ((j + 1)! : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 + 1 : ℤ))) x := by
  have ha : HasDerivAt (fun w : ℂ ↦ s + w) 1 (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).const_add s
  have hres := (((hasDerivAt_zpow (-(j + 1 : ℤ)) (s + (x : ℂ)) (Or.inl hx)).comp (x : ℂ)
    ha).comp_ofReal).const_mul ((-1 : ℂ) ^ j * (j ! : ℂ))
  rw [show (-1 : ℂ) ^ (j + 1) * ((j + 1)! : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 + 1 : ℤ))
      = (-1 : ℂ) ^ j * (j ! : ℂ)
        * (((-(j + 1) : ℤ) : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 : ℤ) - 1) * 1) from by
    rw [show (-(j + 1 + 1 : ℤ)) = (-(j + 1 : ℤ) - 1) from by ring]
    push_cast [Nat.factorial_succ]
    ring]
  exact hres

theorem iteratedDeriv_inv_add_ofReal (s : ℂ) (j : ℕ) {x : ℝ} (hx : s + (x : ℂ) ≠ 0) :
    iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x
      = (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (x : ℂ)) ^ (-(j + 1 : ℤ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have heq : iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹)
        =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (y : ℂ)) ^ (-(j + 1 : ℤ)) :=
      Filter.eventually_of_mem ((isOpen_setOf_add_ofReal_ne_zero s).mem_nhds hx)
        fun y hy ↦ ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq, (hasDerivAt_inv_add_closed_form s j hx).deriv]
    push_cast
    ring

theorem hasDerivAt_iteratedDeriv_inv_add_ofReal (s : ℂ) (j : ℕ) {x : ℝ} (hx : s + (x : ℂ) ≠ 0) :
    HasDerivAt (iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹))
      (iteratedDeriv (j + 1) (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x) x := by
  have heq : iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹)
      =ᶠ[𝓝 x] fun y : ℝ ↦ (-1 : ℂ) ^ j * (j ! : ℂ) * (s + (y : ℂ)) ^ (-(j + 1 : ℤ)) :=
    Filter.eventually_of_mem ((isOpen_setOf_add_ofReal_ne_zero s).mem_nhds hx)
      fun y hy ↦ iteratedDeriv_inv_add_ofReal s j hy
  rw [iteratedDeriv_inv_add_ofReal s (j + 1) hx]
  exact (hasDerivAt_inv_add_closed_form s j hx).congr_of_eventuallyEq heq

theorem intervalIntegrable_iteratedDeriv_inv_add_ofReal (s : ℂ) (hs : 0 < s.re) (j : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (iteratedDeriv j (fun y : ℝ ↦ (s + (y : ℂ))⁻¹)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ (hasDerivAt_iteratedDeriv_inv_add_ofReal s j
    (add_ofReal_ne_zero_of_re_pos hs ((le_min ha hb).trans hx.1))).continuousAt.continuousWithinAt

theorem sum_inv_add_eq_digamma_sub (s : ℂ) (hs : 0 < s.re) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (s + (n : ℂ))⁻¹
      = Complex.digamma (s + (N : ℂ) + 1) - Complex.digamma s := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, add_zero]
    rw [Complex.digamma_apply_add_one s (ne_neg_natCast_of_re_pos hs)]
    ring
  | succ N ih =>
    have hre : 0 < (s + (N : ℂ) + 1).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show s + ((N : ℂ) + 1) + 1 = s + (N : ℂ) + 1 + 1 from by ring,
      show s + ((N : ℂ) + 1) = s + (N : ℂ) + 1 from by ring,
      Complex.digamma_apply_add_one (s + (N : ℂ) + 1) (ne_neg_natCast_of_re_pos hre)]
    ring

theorem sum_inv_add_eq (s : ℂ) (hs : 0 < s.re) (M N : ℕ) :
    Complex.digamma (s + (N : ℂ) + 1) - Complex.digamma s
      = (Complex.log (s + (N : ℂ)) - Complex.log s)
        + (s⁻¹ + (s + (N : ℂ))⁻¹) / 2
        - (∑ k ∈ Finset.Icc 1 M,
            (bernoulli (2 * k) : ℂ) / (2 * k)
              * ((s + (N : ℂ)) ^ (-(2 * k : ℤ)) - s ^ (-(2 * k : ℤ))))
        + eulerMaclaurinRemainder (2 * M + 1) (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) 0 (N : ℝ) := by
  set f : ℝ → ℂ := fun y : ℝ ↦ (s + (y : ℂ))⁻¹ with hf
  have hsub : Set.uIcc ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + (N : ℝ)) ⊆ {y : ℝ | s + (y : ℂ) ≠ 0} := by
    rw [Int.cast_zero, zero_add, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    exact fun y hy ↦ add_ofReal_ne_zero_of_re_pos hs hy.1
  have hderiv : ∀ q, q < 2 * M + 1 → ∀ x ∈ {y : ℝ | s + (y : ℂ) ≠ 0},
      HasDerivAt (iteratedDeriv q f) (iteratedDeriv (q + 1) f x) x :=
    fun q _ x hx ↦ hasDerivAt_iteratedDeriv_inv_add_ofReal s q hx
  have hint : ∀ q, 0 < q → q ≤ 2 * M + 1 →
      IntervalIntegrable (iteratedDeriv q f) volume ((0 : ℤ) : ℝ) (((0 : ℤ) : ℝ) + (N : ℝ)) := by
    intro q _ _
    rw [Int.cast_zero, zero_add]
    exact intervalIntegrable_iteratedDeriv_inv_add_ofReal s hs q le_rfl (by positivity)
  have key := Complex.sum_eq (f := f) (0 : ℤ) (N := N) (p := 2 * M + 1)
    (by positivity) (fun q hq x hx ↦ hderiv q hq x (hsub hx)) hint
  simp only [Int.cast_zero, zero_add] at key
  have hIco : Finset.Ico 1 ((2 * M + 1) / 2 + 1) = Finset.Icc 1 M := by
    ext x; rw [Finset.mem_Ico, Finset.mem_Icc]; lia
  rw [hIco] at key

  have hLHS : ∑ n ∈ Finset.range (N + 1), (s + (n : ℂ))⁻¹
      = ∑ n ∈ Finset.range (N + 1), f ((n : ℝ)) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [hf]; push_cast; ring

  have hIeq : (∫ x in (0 : ℝ)..(N : ℝ), f x) = Complex.log (s + (N : ℂ)) - Complex.log s := by
    rw [hf]
    have hderiv_log : ∀ x ∈ Set.uIcc (0 : ℝ) (N : ℝ),
        HasDerivAt (fun y : ℝ ↦ Complex.log (s + (y : ℂ))) ((s + (x : ℂ))⁻¹) x := by
      intro x hx
      have hx0 : 0 ≤ x := (le_min le_rfl (Nat.cast_nonneg N)).trans hx.1
      have hmem : s + (x : ℂ) ∈ Complex.slitPlane :=
        Or.inl (by rw [Complex.add_re, Complex.ofReal_re]; linarith)
      have haff : HasDerivAt (fun w : ℂ ↦ s + w) 1 (x : ℂ) := by
        simpa using (hasDerivAt_id (x : ℂ)).const_add s
      simpa using ((Complex.hasDerivAt_log hmem).comp (x : ℂ) haff).comp_ofReal
    have hintf : IntervalIntegrable f volume (0 : ℝ) (N : ℝ) := by
      simpa using intervalIntegrable_iteratedDeriv_inv_add_ofReal s hs 0 le_rfl
        (by positivity : (0 : ℝ) ≤ (N : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log hintf]
    simp

  have hEeq : (f 0 + f (N : ℝ)) / 2 = (s⁻¹ + (s + (N : ℂ))⁻¹) / 2 := by
    simp [hf]

  have hBeq : (∑ k ∈ Finset.Icc 1 M,
        ((bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) : ℂ)
          * (iteratedDeriv (2 * k - 1) f (N : ℝ) - iteratedDeriv (2 * k - 1) f 0))
      = -(∑ k ∈ Finset.Icc 1 M,
          (bernoulli (2 * k) : ℂ) / (2 * k)
            * ((s + (N : ℂ)) ^ (-(2 * k : ℤ)) - s ^ (-(2 * k : ℤ)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfac : ((2 * k)! : ℂ) = (2 * k : ℂ) * ((2 * k - 1)! : ℂ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by lia : 2 * k ≠ 0)).symm
    have h2k : (2 * k : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by lia))
    have hfne : ((2 * k - 1)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [hf,
      iteratedDeriv_inv_add_ofReal s (2 * k - 1) (add_ofReal_ne_zero_of_re_pos hs (by positivity)),
      iteratedDeriv_inv_add_ofReal s (2 * k - 1) (add_ofReal_ne_zero_of_re_pos hs le_rfl),
      show (-1 : ℂ) ^ (2 * k - 1) = -1 from by
        rw [show 2 * k - 1 = 2 * (k - 1) + 1 from by lia, pow_succ, pow_mul]; simp,
      show (-(((2 * k - 1 : ℕ) : ℤ) + 1)) = -(2 * k : ℤ) from by lia]
    push_cast
    rw [hfac]
    simp only [add_zero]
    field_simp
    ring
  rw [← sum_inv_add_eq_digamma_sub s hs N, hLHS, key, hIeq, hEeq, hBeq]
  ring

private theorem zpow_neg_add_one_le_of_le {p : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-(↑p + 1 : ℤ)) ≤ a ^ (-(↑p + 1 : ℤ)) := by
  rw [show (-(↑p + 1 : ℤ)) = -↑(p + 1) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast,
    zpow_natCast]
  simpa using one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)

private theorem integrableOn_Ioi_norm_zpow_inv_add (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))) (Set.Ioi (0 : ℝ)) := by

  have hsum : ∀ x : ℝ, s.re + x ≤ ‖s + (x : ℂ)‖ := fun x ↦ by
    simpa only [Complex.add_re, Complex.ofReal_re] using Complex.re_le_norm (s + (x : ℂ))
  have hmeas : Measurable (fun x : ℝ ↦ ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · apply Integrable.mono' (g := fun _ : ℝ ↦ s.re ^ (-(↑p + 1 : ℤ)))
      continuous_const.integrableOn_Ioc hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact zpow_neg_add_one_le_of_le hs (by linarith [hsum x, hx.1.le])
  · have hg2int : IntegrableOn (fun x : ℝ ↦ x ^ (-(↑p + 1 : ℤ))) (Set.Ioi (1 : ℝ)) := by
      have hlt : (-(↑p + 1 : ℝ)) < -1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      apply (integrableOn_Ioi_rpow_of_lt hlt one_pos).congr_fun _ measurableSet_Ioi
      intro x _
      change x ^ (-(↑p + 1 : ℝ)) = x ^ (-(↑p + 1 : ℤ))
      rw [← Real.rpow_intCast x (-(↑p + 1 : ℤ))]; congr 1; push_cast; ring
    apply Integrable.mono' (g := fun x : ℝ ↦ x ^ (-(↑p + 1 : ℤ))) hg2int
      hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
      rw [Real.norm_of_nonneg (by positivity)]
      exact zpow_neg_add_one_le_of_le hx0 (by linarith [hsum x, hs.le])

private theorem integral_Ioi_norm_zpow_inv_add_le (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    ∫ x in Set.Ioi (0 : ℝ), ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))
      ≤ (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2)⁻¹) * ‖s‖ ^ (-(p : ℤ)) := by
  set r := ‖s‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hs)
  set F : ℝ → ℝ := fun x ↦ ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ))
  have hscale : ∫ x in Set.Ioi (0 : ℝ), F x = r * ∫ x in Set.Ioi (0 : ℝ), F (r * x) := by
    have := MeasureTheory.integral_comp_mul_left_Ioi F 0 hr0
    simp only [mul_zero, smul_eq_mul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
  have hdomint : IntegrableOn (fun x : ℝ ↦ r ^ (-(↑p + 1 : ℤ)) * (1 + x ^ 2)⁻¹)
      (Set.Ioi (0 : ℝ)) := (integrable_inv_one_add_sq.const_mul _).integrableOn
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), F (r * x) ≤ r ^ (-(↑p + 1 : ℤ)) * (1 + x ^ 2)⁻¹ := by
    intro x hx
    have hx0 : 0 < x := hx
    have hA0 : 0 < ‖s + ((r * x : ℝ) : ℂ)‖ :=
      norm_pos_iff.mpr (add_ofReal_ne_zero_of_re_pos hs (by positivity))
    have hkey : r ^ (p + 1) * (1 + x ^ 2) ≤ ‖s + ((r * x : ℝ) : ℂ)‖ ^ (p + 1) := by
      set A := ‖s + ((r * x : ℝ) : ℂ)‖ with hA
      have hrsq : r ^ 2 = s.re ^ 2 + s.im ^ 2 := by
        rw [hr, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hAsq : A ^ 2 = (s.re + r * x) ^ 2 + s.im ^ 2 := by
        rw [hA, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
        ring
      have hsq : r ^ 2 * (1 + x ^ 2) ≤ A ^ 2 := by
        rw [hAsq, hrsq]
        nlinarith [mul_nonneg hs.le (mul_nonneg hr0.le hx0.le)]
      have hAr : r ≤ A :=
        le_of_sq_le_sq (le_trans (by nlinarith [sq_nonneg x, hr0.le]) hsq) hA0.le
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by lia⟩
      calc r ^ (m + 1 + 1) * (1 + x ^ 2)
          = r ^ m * (r ^ 2 * (1 + x ^ 2)) := by ring
        _ ≤ A ^ m * A ^ 2 := mul_le_mul (pow_le_pow_left₀ hr0.le hAr m) hsq (by positivity)
              (pow_nonneg hA0.le m)
        _ = A ^ (m + 1 + 1) := by ring
    change ‖s + ((r * x : ℝ) : ℂ)‖ ^ (-(↑p + 1 : ℤ)) ≤ _
    rw [show (-(↑p + 1 : ℤ)) = -↑(p + 1) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast, ← mul_inv]
    simpa using one_div_le_one_div_of_le (by positivity) hkey
  have hFrint : IntegrableOn (fun x : ℝ ↦ F (r * x)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ioi_comp_mul_left_iff F 0 hr0).mpr
      (by rw [mul_zero]; exact integrableOn_Ioi_norm_zpow_inv_add s hs p hp)
  rw [hscale]
  have hpow : r * r ^ (-(↑p + 1 : ℤ)) = r ^ (-(p : ℤ)) := by
    have h1 : (-(p : ℤ)) = 1 + (-(↑p + 1)) := by ring
    rw [h1, zpow_add₀ hr0.ne', zpow_one]
  calc r * ∫ x in Set.Ioi (0 : ℝ), F (r * x)
      ≤ r * ∫ x in Set.Ioi (0 : ℝ), r ^ (-(↑p + 1 : ℤ)) * (1 + x ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hFrint hdomint measurableSet_Ioi hpt) hr0.le
    _ = (r * r ^ (-(↑p + 1 : ℤ))) * ∫ x in Set.Ioi (0 : ℝ), (1 + x ^ 2)⁻¹ := by
        rw [integral_const_mul]; ring
    _ = (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2)⁻¹) * ‖s‖ ^ (-(p : ℤ)) := by rw [hpow, ← hr]; ring

theorem integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add
    (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x) (Set.Ioi (0 : ℝ)) := by
  have hCF : IntegrableOn (fun x : ℝ ↦ (bernoulliFun p (Int.fract x) : ℂ) *
      ((-1 : ℂ) ^ p * (p ! : ℂ) * (s + (x : ℂ)) ^ (-(↑p + 1 : ℤ)))) (Set.Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_bernoulliFun_fract_mul_of_norm_le p
      (h := fun x : ℝ ↦ (p ! : ℝ) * ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ)))
      ((integrableOn_Ioi_norm_zpow_inv_add s hs p hp).const_mul _)
      (by fun_prop : Measurable (fun x : ℝ ↦
        (-1 : ℂ) ^ p * (p ! : ℂ) * (s + (x : ℂ)) ^ (-(↑p + 1 : ℤ)))).aestronglyMeasurable
      (fun x _ ↦ le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
  apply hCF.congr_fun _ measurableSet_Ioi
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  dsimp only
  rw [iteratedDeriv_inv_add_ofReal s p (add_ofReal_ne_zero_of_re_pos hs hx0.le)]

noncomputable def digammaRemainderIoi (s : ℂ) (p : ℕ) : ℂ :=
  (-1 : ℂ) ^ (p + 1) / (p ! : ℂ)
    * ∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x

private theorem norm_digammaRemainderIoi_le_of_bound {s : ℂ} (hs : 0 < s.re)
    {p : ℕ} (hp : 1 ≤ p) {CB : ℝ} (hCB : ∀ x : ℝ, ‖(bernoulliFun p (Int.fract x) : ℂ)‖ ≤ CB) :
    ‖digammaRemainderIoi s p‖ ≤ CB * (π / 2) * ‖s‖ ^ (-(p : ℤ)) := by
  have hpfac : (0 : ℝ) < (p ! : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hCB0 : 0 ≤ CB := (norm_nonneg _).trans (hCB 0)
  have hZ : (0 : ℝ) ≤ ‖s‖ ^ (-(p : ℤ)) := zpow_nonneg (norm_nonneg _) _
  have hJ : ‖∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
        iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖
      ≤ (CB * (p ! : ℝ)) * (π / 2 * ‖s‖ ^ (-(p : ℤ))) := by
    calc ‖∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
                iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖
        ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(bernoulliFun p (Int.fract x) : ℂ) *
                  iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), (CB * (p ! : ℝ)) * ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ)) := by
          apply setIntegral_mono_on
            (integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add s hs p hp).norm
            ((integrableOn_Ioi_norm_zpow_inv_add s hs p hp).const_mul _) measurableSet_Ioi
          intro x hx
          rw [iteratedDeriv_inv_add_ofReal s p (add_ofReal_ne_zero_of_re_pos hs (hx : 0 < x).le),
            norm_mul, norm_mul, norm_mul, norm_zpow, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Complex.norm_natCast, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hCB x) (by positivity))
            (zpow_nonneg (norm_nonneg _) _)
      _ = (CB * (p ! : ℝ)) * ∫ x in Set.Ioi (0 : ℝ), ‖s + (x : ℂ)‖ ^ (-(↑p + 1 : ℤ)) :=
          integral_const_mul ..
      _ ≤ (CB * (p ! : ℝ)) * (π / 2 * ‖s‖ ^ (-(p : ℤ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [integral_Ioi_inv_one_add_sq] using integral_Ioi_norm_zpow_inv_add_le s hs p hp
  rw [digammaRemainderIoi, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div]
  calc (p ! : ℝ)⁻¹ * ‖∫ x in Set.Ioi (0 : ℝ), (bernoulliFun p (Int.fract x) : ℂ) *
              iteratedDeriv p (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) x‖
      ≤ (p ! : ℝ)⁻¹ * ((CB * (p ! : ℝ)) * (π / 2 * ‖s‖ ^ (-(p : ℤ)))) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = CB * (π / 2) * ‖s‖ ^ (-(p : ℤ)) := by field_simp

theorem abs_bernoulliFun_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernoulliFun k x| ≤ 4 * (k ! : ℝ) / (2 * π) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk
  · -- `k = 1`: `B₁(x) = x - 1/2` and `1/2 ≤ 2/π`.
    have hkey : (1 : ℝ) / 2 ≤ 4 * ((1 : ℕ)! : ℝ) / (2 * π) ^ (1 : ℕ) := by
      rw [pow_one, Nat.factorial_one, Nat.cast_one, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_d2]
    rw [bernoulliFun_one, abs_le]
    constructor <;> [linarith [hx.1]; linarith [hx.2]]
  replace hk : 2 ≤ k := hk
  have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k

  have hg : HasSum (fun n : ℤ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (π ^ 2 / 3) := by
    have h := HasSum.of_nat_of_neg (f := fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2)
      (by simpa using hasSum_zeta_two) (by simpa using hasSum_zeta_two)
    simpa [show π ^ 2 / 6 + π ^ 2 / 6 = π ^ 2 / 3 by ring] using h

  have hbnd : ∀ n : ℤ, ‖(1 : ℂ) / (n : ℂ) ^ k * fourier n (x : AddCircle (1 : ℝ))‖
      ≤ (1 : ℝ) / (n : ℝ) ^ 2 := fun n ↦ by
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_intCast]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [zero_pow (show k ≠ 0 by lia)]
    · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
      exact one_div_le_one_div_of_le (by positivity)
        (by rw [← sq_abs]; exact pow_le_pow_right₀ h1 hk)

  have hle := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk hx).norm_le_of_bounded hg hbnd
  have hnorm : ‖-(2 * (π : ℂ) * Complex.I) ^ k / (k ! : ℂ) * (bernoulliFun k x : ℂ)‖
      = (2 * π) ^ k / (k ! : ℝ) * |bernoulliFun k x| := by
    rw [norm_mul, norm_div, norm_neg, norm_pow,
      show ‖2 * (π : ℂ) * Complex.I‖ = 2 * π from by simp [abs_of_pos Real.pi_pos],
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have hπ12 : π ^ 2 / 3 ≤ 4 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [hnorm, div_mul_eq_mul_div, div_le_iff₀ hfac] at hle
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 * π) ^ k)]
  linarith [mul_le_mul_of_nonneg_right hπ12 hfac.le]

theorem norm_digammaRemainderIoi_le' (s : ℂ) (hs : 0 < s.re) (p : ℕ) (hp : 1 ≤ p) :
    ‖digammaRemainderIoi s p‖ ≤ (p ! : ℝ) / (2 * π) ^ (p - 1) * ‖s‖ ^ (-(p : ℤ)) := by
  have hπ : 0 < π := Real.pi_pos
  refine (norm_digammaRemainderIoi_le_of_bound (CB := 4 * (p ! : ℝ) / (2 * π) ^ p) hs
    hp (fun x ↦ ?_)).trans (le_of_eq ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_bernoulliFun_le hp ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  · have hpw : (2 * π) ^ p = (2 * π) ^ (p - 1) * (2 * π) := by
      conv_lhs => rw [show p = (p - 1) + 1 from by lia]
      rw [pow_succ]
    have hpwpos : (0 : ℝ) < (2 * π) ^ (p - 1) := by positivity
    rw [hpw]; field_simp; ring

end Complex.Stirling
end

-- Adapted from Zeta/Gamma/DigammaStirling.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory Filter Topology
open scoped Nat Real

namespace Complex.Stirling

private theorem add_natCast_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) (j : ℕ) :
    w + (j : ℂ) ≠ 0 := by
  intro h
  have hre : 0 < (w + (j : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [h] at hre; simp at hre

theorem tendsto_inv_add_natCast_atTop {s : ℂ} :
    Tendsto (fun N : ℕ ↦ (s + (N : ℂ))⁻¹) atTop (𝓝 0) := by
  have hnorm_top : Tendsto (fun N : ℕ ↦ ‖s + (N : ℂ)‖) atTop atTop := by
    have hev : ∀ N : ℕ, s.re + (N : ℝ) ≤ ‖s + (N : ℂ)‖ := fun N ↦ by
      calc s.re + (N : ℝ) = (s + (N : ℂ)).re := by simp
        _ ≤ ‖s + (N : ℂ)‖ := Complex.re_le_norm _
    exact tendsto_atTop_mono hev
      (tendsto_atTop_add_const_left atTop s.re tendsto_natCast_atTop_atTop)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_inv, Pi.inv_def] using hnorm_top.inv_tendsto_atTop

private theorem tendsto_log_natCast_sub_log_add_atTop {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.log (N : ℂ) - Complex.log (s + (N : ℂ))) atTop (𝓝 0) := by
  have hsdiv : Tendsto (fun N : ℕ ↦ s / (N : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_const_div_atTop_nhds_zero_nat ‖s‖).congr fun N ↦ ?_
    rw [norm_div, Complex.norm_natCast]
  have h1 : Tendsto (fun N : ℕ ↦ 1 + s / (N : ℂ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hsdiv
  have hcont : ContinuousAt Complex.log 1 :=
    continuousAt_clog (Or.inl (by rw [Complex.one_re]; norm_num))
  have hlog : Tendsto (fun N : ℕ ↦ Complex.log (1 + s / (N : ℂ))) atTop (𝓝 0) := by
    have := (hcont.tendsto.comp h1)
    simpa [Function.comp_def, Complex.log_one] using this
  have hfact : ∀ᶠ N : ℕ in atTop,
      Complex.log (N : ℂ) - Complex.log (s + (N : ℂ)) = -Complex.log (1 + s / (N : ℂ)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsNne : s + (N : ℂ) ≠ 0 := add_natCast_ne_zero_of_re_pos hs N
    have hxne : 1 + s / (N : ℂ) ≠ 0 := by
      rw [show 1 + s / (N : ℂ) = (s + (N : ℂ)) / (N : ℂ) by field_simp; ring]
      exact div_ne_zero hsNne hNc
    have hsN : s + (N : ℂ) = ((N : ℝ) : ℂ) * (1 + s / (N : ℂ)) := by
      rw [Complex.ofReal_natCast]; field_simp; ring
    rw [hsN, Complex.log_ofReal_mul hr hxne, ← Complex.natCast_log]
    ring
  refine Tendsto.congr' (hfact.mono fun N h ↦ h.symm) ?_
  simpa using hlog.neg

private theorem indicator_kernel_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x := by
  rw [Set.indicator_apply]
  split
  · rename_i hmem
    have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hmem.1 hmem.2
    have hx1 : x / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hmem.2
    exact pow_nonneg (by linarith) n
  · exact le_refl 0

private theorem indicator_kernel_le_exp (n : ℕ) (x : ℝ) :
    (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x ≤ Real.exp (-x) := by
  rw [Set.indicator_apply]
  split
  · rename_i hmem; exact Real.one_sub_div_pow_le_exp_neg hmem.2
  · exact (Real.exp_pos _).le

private theorem abs_indicator_sub_exp_le (n : ℕ) (x : ℝ) :
    |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
      ≤ Real.exp (-x) := by
  rw [abs_le]
  refine ⟨by linarith [indicator_kernel_nonneg n x], ?_⟩
  linarith [indicator_kernel_le_exp n x, Real.exp_pos (-x)]

private theorem integrableOn_exp_mul_two_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1))) (Set.Ioi 0) :=
  ((Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)).congr_fun
    (fun x _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

private theorem rpow_sub_one_le_add {a b c x : ℝ} (hx : 0 < x) (hac : a ≤ c) (hcb : c ≤ b) :
    x ^ (c - 1) ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rcases le_total 1 x with hx1 | hx1
  · have h := Real.rpow_le_rpow_of_exponent_le hx1 (show c - 1 ≤ b - 1 by linarith)
    have := Real.rpow_nonneg hx.le (a - 1); linarith
  · have h := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show a - 1 ≤ c - 1 by linarith)
    have := Real.rpow_nonneg hx.le (b - 1); linarith

private theorem aestronglyMeasurable_abs_indicator_sub_exp_mul (a b : ℝ) (n : ℕ) :
    AEStronglyMeasurable (fun x : ℝ ↦
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
        * (x ^ (a - 1) + x ^ (b - 1))) (volume.restrict (Set.Ioi 0)) := by
  have hW : ContinuousOn (fun x : ℝ ↦ x ^ (a - 1) + x ^ (b - 1)) (Set.Ioi 0) :=
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).add
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx))
  have hker : Measurable fun x : ℝ ↦
      (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x :=
    Measurable.indicator
      ((continuous_const.sub (continuous_id.div_const _)).pow n).measurable measurableSet_Ioc
  have hexp : Measurable fun x : ℝ ↦ Real.exp (-x) :=
    (Real.continuous_exp.comp continuous_neg).measurable
  have habs : Measurable fun x : ℝ ↦
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)| := by
    simp only [abs_eq_max_neg]
    exact (hker.sub hexp).max (hker.sub hexp).neg
  exact (habs.aestronglyMeasurable).mul (hW.aestronglyMeasurable measurableSet_Ioi)

private theorem integrableOn_abs_indicator_sub_exp_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
        * (x ^ (a - 1) + x ^ (b - 1))) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_two_rpow ha hb).mono'
    (aestronglyMeasurable_abs_indicator_sub_exp_mul a b n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_indicator_sub_exp_le n x) (by positivity)

private theorem tendsto_integral_abs_indicator_sub_exp_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ ∫ x in Set.Ioi (0 : ℝ),
        |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
          * (x ^ (a - 1) + x ^ (b - 1))) atTop (𝓝 0) := by
  set F : ℕ → ℝ → ℝ := fun n x ↦
    |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
      * (x ^ (a - 1) + x ^ (b - 1)) with hFdef
  have h_bound : ∀ n, ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      ‖F n x‖ ≤ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1)) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [hFdef, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (abs_indicator_sub_exp_le n x) (by positivity)
  have h_lim : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun n ↦ F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have hconv : Tendsto (fun n : ℕ ↦
        (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) atTop
        (𝓝 (Real.exp (-x))) := by
      have key : Tendsto (fun n : ℕ ↦ (1 - x / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-x))) := by
        refine (Real.tendsto_one_add_div_pow_exp (-x)).congr fun n ↦ ?_
        rw [neg_div, ← sub_eq_add_neg]
      refine key.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
      have hmem : x ∈ Set.Ioc 0 (n : ℝ) := ⟨hx0, by rw [← Nat.ceil_le]; exact hn⟩
      exact (Set.indicator_of_mem hmem (fun y ↦ (1 - y / (n : ℝ)) ^ n)).symm
    have hz : Tendsto (fun n : ℕ ↦
        |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|)
        atTop (𝓝 0) := by simpa using (hconv.sub_const (Real.exp (-x))).abs
    rw [hFdef]; simpa using hz.mul_const (x ^ (a - 1) + x ^ (b - 1))
  have hmain := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ))
    (fun x ↦ Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1)))
    (fun n ↦ aestronglyMeasurable_abs_indicator_sub_exp_mul a b n)
    (integrableOn_exp_mul_two_rpow ha hb) h_bound h_lim
  simpa [hFdef] using hmain

private theorem GammaSeq_eq_setIntegral_indicator {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ),
      ↑((Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) * (x : ℂ) ^ (s - 1) := by
  have hpoint : ∀ x : ℝ,
      ↑((Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) * (x : ℂ) ^ (s - 1)
        = (Set.Ioc 0 (n : ℝ)).indicator
            (fun y ↦ (((1 - y / n) ^ n : ℝ) : ℂ) * (y : ℂ) ^ (s - 1)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc 0 (n : ℝ)
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, Complex.ofReal_zero, zero_mul]
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ)),
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hpoint x,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self]

private theorem integrableOn_Ioi_indicator_kernel_mul_cpow {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦
        ↑((Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x) * (x : ℂ) ^ (s - 1))
      (Set.Ioi (0 : ℝ)) := by
  refine (Real.GammaIntegral_convergent hs).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp
      (Measurable.indicator (by fun_prop) measurableSet_Ioc)).aestronglyMeasurable).mul
      (aestronglyMeasurable_ofReal_cpow_Ioi le_rfl (s - 1))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (indicator_kernel_nonneg n x)]
    exact mul_le_mul_of_nonneg_right (indicator_kernel_le_exp n x) (Real.rpow_nonneg hx0.le _)

private theorem norm_Gamma_sub_GammaSeq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.Gamma s - Complex.GammaSeq s n‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
            * (x ^ (a - 1) + x ^ (b - 1)) := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  set g : ℝ → ℝ := fun x ↦ (Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x with hg
  have hΓint : IntegrableOn (fun x : ℝ ↦ (↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1))) (Set.Ioi 0) :=
    Complex.GammaIntegral_convergent hs
  have hΓ : Complex.Gamma s = ∫ x in Set.Ioi (0 : ℝ), ↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  have hGSint : IntegrableOn (fun x : ℝ ↦ ↑(g x) * (x : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
    simpa only [hg] using integrableOn_Ioi_indicator_kernel_mul_cpow hs n
  have hGS : Complex.GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ), ↑(g x) * (x : ℂ) ^ (s - 1) := by
    simpa only [hg] using GammaSeq_eq_setIntegral_indicator hs (by lia : n ≠ 0)
  rw [hΓ, hGS, ← integral_sub hΓint hGSint]
  calc ‖∫ x in Set.Ioi (0 : ℝ),
          (↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) - ↑(g x) * (x : ℂ) ^ (s - 1))‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          ‖↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) - ↑(g x) * (x : ℂ) ^ (s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), |g x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1)) := by
        refine setIntegral_mono_on (hΓint.sub hGSint).norm
          (integrableOn_abs_indicator_sub_exp_mul ha (lt_of_lt_of_le ha hab) n)
          measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : (0 : ℝ) < x := hx
        rw [show (↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1) - ↑(g x) * (x : ℂ) ^ (s - 1))
              = (↑(Real.exp (-x) - g x) : ℂ) * (x : ℂ) ^ (s - 1) by push_cast; ring,
          norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (rpow_sub_one_le_add hx0 hsa hsb) (abs_nonneg _)

theorem tendstoLocallyUniformlyOn_gammaSeq :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) ↦ Complex.GammaSeq s n) Complex.Gamma
      atTop {s : ℂ | 0 < s.re} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_re_gt 0)]
  intro K hKsub hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  obtain ⟨xa, hxaK, hxa⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  obtain ⟨xb, hxbK, hxb⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
  have ha : 0 < xa.re := hKsub hxaK
  have hab : xa.re ≤ xb.re := isMinOn_iff.mp hxa xb hxbK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, (∫ x in Set.Ioi (0 : ℝ),
      |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
        * (x ^ (xa.re - 1) + x ^ (xb.re - 1))) < ε :=
    (tendsto_integral_abs_indicator_sub_exp_mul ha
      (lt_of_lt_of_le ha hab)).eventually (gt_mem_nhds hε)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  intro s hsK
  rw [Complex.dist_eq]
  calc ‖Complex.Gamma s - Complex.GammaSeq s n‖
      ≤ ∫ x in Set.Ioi (0 : ℝ),
          |(Set.Ioc 0 (n : ℝ)).indicator (fun y ↦ (1 - y / n) ^ n) x - Real.exp (-x)|
            * (x ^ (xa.re - 1) + x ^ (xb.re - 1)) :=
        norm_Gamma_sub_GammaSeq_le ha hab (isMinOn_iff.mp hxa s hsK) (isMaxOn_iff.mp hxb s hsK) hn1
    _ < ε := hn

theorem tendsto_log_sub_sum_inv_add {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹)
      atTop (𝓝 (Complex.digamma s)) := by
  have hΩ : s ∈ {z : ℂ | 0 < z.re} := hs

  have hdiff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w ↦ Complex.GammaSeq w n)
      {z : ℂ | 0 < z.re} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr (by lia)⟩
    have hnum : DifferentiableOn ℂ (fun w : ℂ ↦ (n : ℂ) ^ w * (n ! : ℂ)) {z : ℂ | 0 < z.re} :=
      ((differentiable_const_cpow_of_neZero (n : ℂ)).mul_const _).differentiableOn
    have hprod : DifferentiableOn ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ)))
        {z : ℂ | 0 < z.re} :=
      DifferentiableOn.fun_finsetProd fun j _ ↦ (differentiable_id.add_const _).differentiableOn
    have hden : ∀ w ∈ {z : ℂ | 0 < z.re},
        (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 := fun w hw ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ add_natCast_ne_zero_of_re_pos hw j
    simp only [Complex.GammaSeq]
    exact hnum.div hprod hden
  have hgne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hkey := Complex.logDeriv_tendsto (isOpen_re_gt 0) hΩ
    tendstoLocallyUniformlyOn_gammaSeq hdiff hgne
  rw [Complex.digamma_def]
  refine hkey.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : NeZero (n : ℂ) := ⟨Nat.cast_ne_zero.mpr (by lia)⟩
  have hcpow_ne : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (NeZero.ne _))
  have hfac_ne : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hAne : (n : ℂ) ^ s * (n ! : ℂ) ≠ 0 := mul_ne_zero hcpow_ne hfac_ne
  have hBne : (∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ add_natCast_ne_zero_of_re_pos hs j
  have hdA : DifferentiableAt ℂ (fun w : ℂ ↦ (n : ℂ) ^ w * (n ! : ℂ)) s :=
    ((differentiable_const_cpow_of_neZero (n : ℂ)).mul_const _).differentiableAt
  have hdB : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) s :=
    DifferentiableAt.fun_finsetProd fun j _ ↦ (differentiable_id.add_const _).differentiableAt

  have hlogcpow : logDeriv (fun w : ℂ ↦ (n : ℂ) ^ w) s = Complex.log (n : ℂ) := by
    rw [logDeriv_apply, Complex.deriv_const_cpow differentiableAt_fun_id (n : ℂ)]
    simp only [deriv_id'']
    rw [mul_one, mul_div_assoc, div_self hcpow_ne, mul_one]

  have hlogprod : logDeriv (fun w : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) s
      = ∑ j ∈ Finset.range (n + 1), (s + (j : ℂ))⁻¹ := by
    rw [logDeriv_prod (fun j _ ↦ add_natCast_ne_zero_of_re_pos hs j)
      (fun j _ ↦ (differentiable_id.add_const _).differentiableAt)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hderiv1 : deriv (fun w : ℂ ↦ w + (j : ℂ)) s = 1 := by simp
    rw [logDeriv_apply, hderiv1, one_div]
  unfold GammaSeq
  rw [logDeriv_div s hAne hBne hdA hdB, logDeriv_mul_const s (n ! : ℂ) hfac_ne, hlogcpow, hlogprod]

theorem tendsto_digamma_sub_log_atTop {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.digamma (s + (N : ℂ) + 1) - Complex.log (s + (N : ℂ)))
      atTop (𝓝 0) := by

  have hI : Tendsto (fun N : ℕ ↦ Complex.digamma (s + (N : ℂ) + 1) - Complex.log (N : ℂ))
      atTop (𝓝 0) := by
    have hrw : ∀ N : ℕ, Complex.digamma (s + (N : ℂ) + 1) - Complex.log (N : ℂ)
        = Complex.digamma s
          - (Complex.log (N : ℂ) - ∑ j ∈ Finset.range (N + 1), (s + (j : ℂ))⁻¹) := by
      intro N
      rw [sum_inv_add_eq_digamma_sub s hs N]; ring
    have hlim := tendsto_const_nhds (x := Complex.digamma s) |>.sub (tendsto_log_sub_sum_inv_add hs)
    rw [sub_self] at hlim
    exact hlim.congr fun N ↦ (hrw N).symm

  have hII : Tendsto (fun N : ℕ ↦ Complex.log (N : ℂ) - Complex.log (s + (N : ℂ)))
      atTop (𝓝 0) := tendsto_log_natCast_sub_log_add_atTop hs

  have := hI.add hII
  rw [add_zero] at this
  exact this.congr fun N ↦ by ring

theorem digamma_eq_log_sub (s : ℂ) (hs : 0 < s.re) (M : ℕ) :
    Complex.digamma s = Complex.log s - (2 * s)⁻¹
      - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      - digammaRemainderIoi s (2 * M + 1) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs

  have hL1 : Tendsto (fun N : ℕ ↦ Complex.digamma (s + (N : ℂ) + 1) - Complex.log (s + (N : ℂ)))
      atTop (𝓝 0) := tendsto_digamma_sub_log_atTop hs
  have hL2 : Tendsto (fun N : ℕ ↦ (s + (N : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_add_natCast_atTop
  have hL3 : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun N : ℕ ↦ (s + (N : ℂ)) ^ (-(2 * k : ℤ))) atTop (𝓝 0) := by
    intro k hk
    have h2k : (2 * k) ≠ 0 := by lia
    have hrw : ∀ N : ℕ, (s + (N : ℂ)) ^ (-(2 * k : ℤ)) = ((s + (N : ℂ))⁻¹) ^ (2 * k) := by
      intro N
      rw [show (-(2 * k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        inv_pow]
    have hpow := hL2.pow (2 * k)
    rw [zero_pow h2k] at hpow
    exact hpow.congr fun N ↦ (hrw N).symm
  have hL4 : Tendsto
      (fun N : ℕ ↦ eulerMaclaurinRemainder (2 * M + 1)
        (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) 0 (N : ℝ))
      atTop (𝓝 (digammaRemainderIoi s (2 * M + 1))) := by
    simp only [Complex.eulerMaclaurinRemainder_eq, digammaRemainderIoi]
    exact (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_Ioi_bernoulliFun_fract_iteratedDeriv_inv_add s hs (2 * M + 1) (by lia))
      tendsto_natCast_atTop_atTop).const_mul _
  have hSplus : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 M,
      (bernoulli (2 * k) : ℂ) / (2 * k) * (s + (N : ℂ)) ^ (-(2 * k : ℤ))) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.Icc 1 M) (fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simpa only [mul_zero] using (hL3 k hk1).const_mul ((bernoulli (2 * k) : ℂ) / (2 * k)))
    simpa using h

  set seq : ℕ → ℂ := fun N ↦
    (Complex.digamma (s + (N : ℂ) + 1) - Complex.log (s + (N : ℂ)))
      + Complex.log s
      - (s⁻¹ + (s + (N : ℂ))⁻¹) / 2
      + (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * (s + (N : ℂ)) ^ (-(2 * k : ℤ)))
      - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      - eulerMaclaurinRemainder (2 * M + 1)
          (fun y : ℝ ↦ (s + (y : ℂ))⁻¹) 0 (N : ℝ) with hseq
  have hconst : ∀ N : ℕ, Complex.digamma s = seq N := by
    intro N
    have h := sum_inv_add_eq s hs M N
    have hsplit : (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k)
          * ((s + (N : ℂ)) ^ (-(2 * k : ℤ)) - s ^ (-(2 * k : ℤ))))
        = (∑ k ∈ Finset.Icc 1 M,
            (bernoulli (2 * k) : ℂ) / (2 * k) * (s + (N : ℂ)) ^ (-(2 * k : ℤ)))
          - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit] at h
    simp only [hseq]
    linear_combination -h
  have htend : Tendsto seq atTop (𝓝 (Complex.log s - (2 * s)⁻¹
      - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      - digammaRemainderIoi s (2 * M + 1))) := by

    have hcomb : Tendsto seq atTop (𝓝 (0 + Complex.log s - (s⁻¹ + 0) / 2 + 0
        - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
        - digammaRemainderIoi s (2 * M + 1))) := by
      rw [hseq]
      exact ((((hL1.add tendsto_const_nhds).sub
        ((tendsto_const_nhds.add hL2).div_const 2)).add hSplus).sub tendsto_const_nhds).sub hL4
    have hval : (0 + Complex.log s - (s⁻¹ + 0) / 2 + 0
          - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
          - digammaRemainderIoi s (2 * M + 1))
        = (Complex.log s - (2 * s)⁻¹
          - (∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
          - digammaRemainderIoi s (2 * M + 1)) := by
      field_simp
      ring
    rwa [hval] at hcomb
  exact tendsto_nhds_unique (tendsto_const_nhds.congr hconst) htend

theorem norm_digamma_sub_log_le' {a : ℝ} (ha : 0 < a) (s : ℂ) (has : a ≤ s.re) :
    ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖
      ≤ (1 / 12 + 3 / (2 * π ^ 2 * a)) * ‖s‖ ^ (-(2 : ℤ)) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have hs : 0 < s.re := lt_of_lt_of_le ha has
  have hnpos : 0 < ‖s‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hs)
  have han : a ≤ ‖s‖ := le_trans has (Complex.re_le_norm s)
  have hsum : (∑ k ∈ Finset.Icc 1 1, (bernoulli (2 * k) : ℂ) / (2 * k) * s ^ (-(2 * k : ℤ)))
      = (bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ)) := by
    rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
  have hexp := digamma_eq_log_sub s hs 1
  rw [hsum, show (2 * 1 + 1) = 3 from rfl] at hexp
  have hE : Complex.digamma s - Complex.log s + (2 * s)⁻¹
      = -((bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ))) - digammaRemainderIoi s 3 := by
    rw [hexp]; ring
  have hb2 : ‖(bernoulli 2 : ℂ) / 2‖ = 1 / 12 := by
    rw [bernoulli_two, norm_div, Complex.norm_ratCast]; norm_num
  have hR3 := norm_digammaRemainderIoi_le' s hs 3 (by norm_num)
  rw [show (3 ! : ℝ) = 6 from by norm_num [Nat.factorial], show (3 - 1) = 2 from rfl] at hR3
  have hsnorm3 : ‖s‖ ^ (-(3 : ℤ)) ≤ a⁻¹ * ‖s‖ ^ (-(2 : ℤ)) := by
    rw [show (-(3 : ℤ)) = -(2 : ℤ) + -(1 : ℤ) from by ring, zpow_add₀ hnpos.ne', zpow_neg_one,
      mul_comm (a⁻¹) (‖s‖ ^ (-(2 : ℤ)))]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha han) (zpow_nonneg (norm_nonneg _) _)
  calc ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖
      = ‖-((bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ))) - digammaRemainderIoi s 3‖ := by rw [hE]
    _ ≤ ‖-((bernoulli 2 : ℂ) / 2 * s ^ (-(2 : ℤ)))‖ + ‖digammaRemainderIoi s 3‖ :=
        norm_sub_le _ _
    _ = 1 / 12 * ‖s‖ ^ (-(2 : ℤ)) + ‖digammaRemainderIoi s 3‖ := by
        rw [norm_neg, norm_mul, norm_zpow, hb2]
    _ ≤ 1 / 12 * ‖s‖ ^ (-(2 : ℤ)) + 6 / (2 * π) ^ 2 * ‖s‖ ^ (-(3 : ℤ)) := by linarith [hR3]
    _ ≤ 1 / 12 * ‖s‖ ^ (-(2 : ℤ)) + 6 / (2 * π) ^ 2 * (a⁻¹ * ‖s‖ ^ (-(2 : ℤ))) := by
        linarith [mul_le_mul_of_nonneg_left hsnorm3 (by positivity : (0 : ℝ) ≤ 6 / (2 * π) ^ 2)]
    _ = (1 / 12 + 3 / (2 * π ^ 2 * a)) * ‖s‖ ^ (-(2 : ℤ)) := by
        have hane : a ≠ 0 := ha.ne'
        have hπne : π ≠ 0 := hπ.ne'
        field_simp
        ring

end Complex.Stirling
end

-- Adapted from Zeta/Gamma/Growth.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory
open scoped Topology

namespace Complex
open Complex.Stirling

private theorem hasDerivAt_arctan_div (σ u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.arctan (u / σ)) (1 / (1 + (u / σ) ^ 2) * (1 / σ)) u := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ u / σ) (1 / σ) u := (hasDerivAt_id u).div_const σ
  simpa only [Function.comp_def] using (Real.hasDerivAt_arctan (u / σ)).comp u hd1

private theorem hasDerivAt_log_sq_add {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.log (σ ^ 2 + u ^ 2)) ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u)) u := by
  have hpos : (0 : ℝ) < σ ^ 2 + u ^ 2 := by positivity
  have hin : HasDerivAt (fun u : ℝ ↦ σ ^ 2 + u ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (σ ^ 2)
  simpa only [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp u hin

private theorem log_one_add_sq_div {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.log (1 + t ^ 2 / σ ^ 2) = Real.log (σ ^ 2 + t ^ 2) - Real.log (σ ^ 2) := by
  have hσne : σ ≠ 0 := hσ.ne'
  rw [show (1 + t ^ 2 / σ ^ 2) = (σ ^ 2 + t ^ 2) / σ ^ 2 by field_simp,
    Real.log_div (by positivity) (by positivity)]

theorem hasDerivAt_log_norm {G : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hG : HasDerivAt G g' x) (hne : G x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log ‖G t‖) (g' / G x).re x := by
  have hpos : (0 : ℝ) < ‖G x‖ ^ 2 := by positivity
  have hnsq := HasDerivAt.norm_sq hG
  have hlog0 := (Real.hasDerivAt_log hpos.ne').comp x hnsq
  have hfun : (fun t ↦ Real.log ‖G t‖) = fun t ↦ (2 : ℝ)⁻¹ * Real.log (‖G t‖ ^ 2) := by
    funext t; rw [Real.log_pow]; push_cast; ring
  rw [hfun]
  have hval : (g' / G x).re
      = (2 : ℝ)⁻¹ * ((‖G x‖ ^ 2)⁻¹ * (2 * inner ℝ (G x) g')) := by
    rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hval]
  exact hlog0.const_mul (2 : ℝ)⁻¹

theorem hasDerivAt_log_norm_Gamma_comp {φ : ℝ → ℂ} {φ' : ℂ} {x : ℝ}
    (hφ : HasDerivAt φ φ' x) (hre : 0 < (φ x).re) :
    HasDerivAt (fun u : ℝ ↦ Real.log ‖Complex.Gamma (φ u)‖)
      (φ' * Complex.digamma (φ x)).re x := by
  have hG : HasDerivAt (fun u : ℝ ↦ Complex.Gamma (φ u)) (deriv Complex.Gamma (φ x) * φ') x := by
    simpa only [Function.comp_def] using
      (differentiableAt_Gamma_of_re_pos hre).hasDerivAt.comp x hφ
  convert hasDerivAt_log_norm hG (Complex.Gamma_ne_zero_of_re_pos hre) using 2
  rw [Complex.digamma_def, logDeriv_apply]
  field_simp

theorem hasDerivAt_log_norm_Gamma_vertical {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.log ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)
      (-(Complex.digamma ((σ : ℂ) + (t : ℂ) * Complex.I)).im) t := by
  have hpath : HasDerivAt (fun τ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (σ : ℂ)
  simpa [Complex.I_mul_re] using hasDerivAt_log_norm_Gamma_comp hpath (by simp [hσ])

theorem integral_im_log_add_ofReal_mul_I {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im)
      = t * Real.arctan (t / σ) - σ / 2 * Real.log (1 + t ^ 2 / σ ^ 2) := by
  have hσne : σ ≠ 0 := hσ.ne'

  have harg : ∀ τ : ℝ, (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im = Real.arctan (τ / σ) := by
    intro τ
    have hre : ((σ : ℂ) + (τ : ℂ) * Complex.I).re = σ := by simp
    have him : ((σ : ℂ) + (τ : ℂ) * Complex.I).im = τ := by simp
    rw [Complex.log_im, Complex.arg_eq_arctan (by rw [hre]; exact hσ), hre, him]

  have hF : ∀ u : ℝ, HasDerivAt
      (fun u ↦ u * Real.arctan (u / σ) - σ / 2 * Real.log (σ ^ 2 + u ^ 2))
      (Real.arctan (u / σ)) u := by
    intro u
    have hp1 : HasDerivAt (fun u ↦ u * Real.arctan (u / σ))
        (1 * Real.arctan (u / σ) + u * (1 / (1 + (u / σ) ^ 2) * (1 / σ))) u :=
      (hasDerivAt_id u).mul (hasDerivAt_arctan_div σ u)
    have hp2 : HasDerivAt (fun u ↦ σ / 2 * Real.log (σ ^ 2 + u ^ 2))
        (σ / 2 * ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u))) u := (hasDerivAt_log_sq_add hσ u).const_mul (σ / 2)
    have hval : 1 * Real.arctan (u / σ) + u * (1 / (1 + (u / σ) ^ 2) * (1 / σ))
          - σ / 2 * ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u)) = Real.arctan (u / σ) := by
      have hne1 : (1 + (u / σ) ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    exact hval ▸ hp1.sub hp2
  have hcont : IntervalIntegrable (fun τ ↦ Real.arctan (τ / σ)) volume 0 t :=
    (Real.continuous_arctan.comp (continuous_id.div_const σ)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_congr (g := fun τ ↦ Real.arctan (τ / σ)) (fun τ _ ↦ harg τ),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u) hcont]
  rw [log_one_add_sq_div hσ]
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  ring

theorem continuousAt_digamma {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.digamma z :=
  (differentiableAt_digamma hz).continuousAt

private theorem continuous_im_digamma_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (Complex.continuous_im.continuousAt.comp
      (continuousAt_digamma (z := (σ : ℂ) + (τ : ℂ) * Complex.I) (by simpa using hσ))).comp
        (f := fun τ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) (by fun_prop)

private theorem inv_two_z_im {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im = -τ / (2 * (σ ^ 2 + τ ^ 2)) := by
  simp [Complex.inv_im, Complex.normSq_apply]; field_simp [hσ.ne']

private theorem integral_inv_two_z_im {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im)
      = -(1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2) := by
  rw [intervalIntegral.integral_congr (g := fun τ ↦ -τ / (2 * (σ ^ 2 + τ ^ 2)))
    (fun τ _ ↦ inv_two_z_im hσ τ)]
  have hH : ∀ u : ℝ, HasDerivAt (fun u ↦ -(1 / 4) * Real.log (σ ^ 2 + u ^ 2))
      (-u / (2 * (σ ^ 2 + u ^ 2))) u := by
    intro u
    have hval : -(1 / 4) * ((σ ^ 2 + u ^ 2)⁻¹ * (2 * u)) = -u / (2 * (σ ^ 2 + u ^ 2)) := by
      have : (σ ^ 2 + u ^ 2) ≠ 0 := by positivity
      field_simp; ring
    exact hval ▸ (hasDerivAt_log_sq_add hσ u).const_mul (-(1 / 4))
  have hcont : IntervalIntegrable (fun τ ↦ -τ / (2 * (σ ^ 2 + τ ^ 2))) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH u) hcont]
  rw [log_one_add_sq_div hσ]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

private theorem integral_inv_sq_add {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (σ ^ 2 + τ ^ 2)⁻¹) = Real.arctan (t / σ) / σ := by
  have hF : ∀ u : ℝ, HasDerivAt (fun u ↦ Real.arctan (u / σ) / σ) ((σ ^ 2 + u ^ 2)⁻¹) u := by
    intro u
    have hval : 1 / (1 + (u / σ) ^ 2) * (1 / σ) / σ = (σ ^ 2 + u ^ 2)⁻¹ := by
      have hσne : σ ≠ 0 := hσ.ne'
      have : (1 + (u / σ) ^ 2) ≠ 0 := by positivity
      field_simp
    exact hval ▸ (hasDerivAt_arctan_div σ u).div_const σ
  have hcont : IntervalIntegrable (fun τ ↦ (σ ^ 2 + τ ^ 2)⁻¹) volume 0 t := by
    apply Continuous.intervalIntegrable
    exact Continuous.inv₀ (by fun_prop) (fun x ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u) hcont]
  simp only [zero_div, Real.arctan_zero, sub_zero]

private noncomputable def imDigammaError (σ τ : ℝ) : ℝ :=
  (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I) - Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)
    + (2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im

private theorem continuous_im_log_vertical {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    Complex.continuous_im.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun τ : ℝ ↦ (σ : ℂ) + (τ : ℂ) * Complex.I) τ).clog
        (Or.inl (by simpa using hσ)))

private theorem continuous_im_inv_two_z {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    Complex.continuous_im.continuousAt.comp
      ((by fun_prop : ContinuousAt (fun τ : ℝ ↦ 2 * ((σ : ℂ) + (τ : ℂ) * Complex.I)) τ).inv₀
        (mul_ne_zero two_ne_zero (Complex.ne_zero_of_re_pos (by simpa using hσ))))

private theorem continuous_imDigammaError {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun τ : ℝ ↦ imDigammaError σ τ) := by
  unfold imDigammaError; simp only [Complex.add_im, Complex.sub_im]
  exact ((continuous_im_digamma_vertical hσ).sub (continuous_im_log_vertical hσ)).add
    (continuous_im_inv_two_z hσ)

private theorem log_norm_Gamma_vertical_eq {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = Real.log ‖Complex.Gamma (σ : ℂ)‖ - t * Real.arctan (t / σ)
        + (σ / 2 - 1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2)
        - ∫ τ in (0 : ℝ)..t, imDigammaError σ τ := by
  have ii_ψ : IntervalIntegrable
      (fun τ : ℝ ↦ (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) volume 0 t :=
    (continuous_im_digamma_vertical hσ).intervalIntegrable 0 t
  have ii_log : IntervalIntegrable
      (fun τ : ℝ ↦ (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im) volume 0 t :=
    (continuous_im_log_vertical hσ).intervalIntegrable 0 t
  have ii_inv : IntervalIntegrable
      (fun τ : ℝ ↦ ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im) volume 0 t :=
    (continuous_im_inv_two_z hσ).intervalIntegrable 0 t

  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ ↦ Real.log ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖)
    (fun x _ ↦ hasDerivAt_log_norm_Gamma_vertical hσ x) ii_ψ.neg
  rw [intervalIntegral.integral_neg, Complex.ofReal_zero, zero_mul, add_zero] at hftc

  have hE : (∫ τ in (0 : ℝ)..t, imDigammaError σ τ)
      = ((∫ τ in (0 : ℝ)..t, (Complex.digamma ((σ : ℂ) + (τ : ℂ) * Complex.I)).im)
          - ∫ τ in (0 : ℝ)..t, (Complex.log ((σ : ℂ) + (τ : ℂ) * Complex.I)).im)
        + ∫ τ in (0 : ℝ)..t, ((2 * ((σ : ℂ) + (τ : ℂ) * Complex.I))⁻¹).im := by
    rw [← intervalIntegral.integral_sub ii_ψ ii_log,
      ← intervalIntegral.integral_add (ii_ψ.sub ii_log) ii_inv]
    exact intervalIntegral.integral_congr fun τ _ ↦ by
      simp only [imDigammaError, Complex.add_im, Complex.sub_im]
  rw [integral_im_log_add_ofReal_mul_I hσ, integral_inv_two_z_im hσ] at hE
  linarith [hftc, hE]

private theorem log_norm_Gamma_bounded {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, ∀ σ ∈ Set.Icc a b, |Real.log ‖Complex.Gamma (σ : ℂ)‖| ≤ M := by
  have hcontOn : ContinuousOn (fun σ : ℝ ↦ Real.log ‖Complex.Gamma (σ : ℂ)‖) (Set.Icc a b) := by
    intro σ hσ
    have hsre : (0 : ℝ) < ((σ : ℂ)).re := by simpa using lt_of_lt_of_le ha hσ.1
    have hΓc : ContinuousAt (fun σ : ℝ ↦ Complex.Gamma (σ : ℂ)) σ :=
      (differentiableAt_Gamma_of_re_pos hsre).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    exact ((hΓc.norm).log
      (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hsre))).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontOn
  exact ⟨M, fun σ hσ ↦ by simpa [Real.norm_eq_abs] using hM σ hσ⟩

private theorem pi_div_two_sub_arctan_bound {b σ t : ℝ} (hσ : 0 < σ) (hσb : σ ≤ b) (ht : 1 ≤ t) :
    0 ≤ Real.pi / 2 * t - t * Real.arctan (t / σ) ∧
    Real.pi / 2 * t - t * Real.arctan (t / σ) ≤ b := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have harc_lt : Real.arctan (t / σ) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  refine ⟨by nlinarith [harc_lt, htpos], ?_⟩
  have hxpos : 0 < t / σ := by positivity
  have hinv : Real.arctan (σ / t) = Real.pi / 2 - Real.arctan (t / σ) := by
    have := Real.arctan_inv_of_pos hxpos
    rwa [inv_div] at this
  have hB : Real.pi / 2 * t - t * Real.arctan (t / σ) = t * Real.arctan (σ / t) := by
    rw [hinv]; ring
  rw [hB]
  have h1 : Real.arctan (σ / t) ≤ σ / t := atan_upper_oma (by positivity)
  have h2 : t * Real.arctan (σ / t) ≤ t * (σ / t) := mul_le_mul_of_nonneg_left h1 htpos.le
  have h3 : t * (σ / t) = σ := by field_simp
  linarith [h2, h3, hσb]

private theorem abs_log_growth_term_le {a b σ t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσa : a ≤ σ) (hσb : σ ≤ b) (ht : 1 ≤ t) :
    |(σ / 2 - 1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2) - (σ - 1 / 2) * Real.log t|
      ≤ (b / 2 + 1 / 4) * (|Real.log (1 / b ^ 2)| + |Real.log (1 + 1 / a ^ 2)|) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hb : 0 < b := lt_of_lt_of_le ha hab

  set y := 1 / t ^ 2 + 1 / σ ^ 2 with hy
  have hLid : Real.log (1 + t ^ 2 / σ ^ 2) - 2 * Real.log t = Real.log y := by
    rw [show (1 + t ^ 2 / σ ^ 2) = t ^ 2 * y by rw [hy]; field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  rw [show (σ / 2 - 1 / 4) * Real.log (1 + t ^ 2 / σ ^ 2) - (σ - 1 / 2) * Real.log t
      = (σ / 2 - 1 / 4) * Real.log y by
    rw [show (σ - 1 / 2) = 2 * (σ / 2 - 1 / 4) by ring, ← hLid]; ring, abs_mul]

  have hyU : y ≤ 1 + 1 / a ^ 2 := by
    have h1t : 1 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [ht]
    have : 1 / σ ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [hσa])
    rw [hy]; linarith
  have hyL : 1 / b ^ 2 ≤ y := by
    have : 1 / b ^ 2 ≤ 1 / σ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [hσb])
    have : (0 : ℝ) < 1 / t ^ 2 := by positivity
    rw [hy]; linarith
  have hlogbound : |Real.log y| ≤ |Real.log (1 / b ^ 2)| + |Real.log (1 + 1 / a ^ 2)| := by
    have hup := Real.log_le_log (show (0 : ℝ) < y by rw [hy]; positivity) hyU
    have hlo := Real.log_le_log (show (0 : ℝ) < 1 / b ^ 2 by positivity) hyL
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log (1 / b ^ 2)), abs_nonneg (Real.log (1 + 1 / a ^ 2))]
    · linarith [le_abs_self (Real.log (1 + 1 / a ^ 2)), abs_nonneg (Real.log (1 / b ^ 2))]
  exact mul_le_mul (by rw [abs_le]; constructor <;> nlinarith) hlogbound (abs_nonneg _)
    (by linarith)

private theorem abs_integral_imDigammaError_le {a : ℝ} (ha : 0 < a) (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hbound : ∀ s : ℂ, a ≤ s.re →
      ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ C₀ * ‖s‖ ^ (-(2 : ℤ)))
    {σ : ℝ} (hσa : a ≤ σ) {t : ℝ} (ht : 0 ≤ t) :
    |∫ τ in (0 : ℝ)..t, imDigammaError σ τ| ≤ C₀ * Real.pi / (2 * a) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa

  have hpt : ∀ τ : ℝ, |imDigammaError σ τ| ≤ C₀ * (σ ^ 2 + τ ^ 2)⁻¹ := fun τ ↦ by
    have hsq : ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ (2 : ℕ) = σ ^ 2 + τ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    have h2 := hbound ((σ : ℂ) + (τ : ℂ) * Complex.I) (by simpa using hσa)
    rw [show ‖(σ : ℂ) + (τ : ℂ) * Complex.I‖ ^ (-(2 : ℤ)) = (σ ^ 2 + τ ^ 2)⁻¹ by
      rw [zpow_neg, ← hsq]; norm_cast] at h2
    exact le_trans (Complex.abs_im_le_norm _) h2
  have iiE : IntervalIntegrable (fun τ ↦ |imDigammaError σ τ|) volume 0 t :=
    ((continuous_imDigammaError hσ).abs).intervalIntegrable 0 t
  have iiB : IntervalIntegrable (fun τ ↦ C₀ * (σ ^ 2 + τ ^ 2)⁻¹) volume 0 t :=
    (Continuous.mul continuous_const
      (Continuous.inv₀ (by fun_prop) (fun x ↦ by positivity))).intervalIntegrable 0 t
  have harc : Real.arctan (t / σ) ≤ Real.pi / 2 := le_of_lt (Real.arctan_lt_pi_div_two _)
  calc |∫ τ in (0 : ℝ)..t, imDigammaError σ τ|
      ≤ ∫ τ in (0 : ℝ)..t, |imDigammaError σ τ| :=
        intervalIntegral.abs_integral_le_integral_abs ht
    _ ≤ ∫ τ in (0 : ℝ)..t, C₀ * (σ ^ 2 + τ ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on ht iiE iiB (fun x _ ↦ hpt x)
    _ = C₀ * (Real.arctan (t / σ) / σ) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sq_add hσ]
    _ ≤ C₀ * (Real.pi / 2 / a) := mul_le_mul_of_nonneg_left (by gcongr) hC₀.le
    _ = C₀ * Real.pi / (2 * a) := by rw [div_div]; ring

theorem log_norm_Gamma_remainder_le {a b M C₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : ∀ σ ∈ Set.Icc a b, |Real.log ‖Complex.Gamma (σ : ℂ)‖| ≤ M) (hC₀ : 0 < C₀)
    (hCb : ∀ s : ℂ, a ≤ s.re →
      ‖Complex.digamma s - Complex.log s + (2 * s)⁻¹‖ ≤ C₀ * ‖s‖ ^ (-(2 : ℤ)))
    {σ : ℝ} (hσa : a ≤ σ) (hσb : σ ≤ b) {t : ℝ} (ht : 1 ≤ t) :
    |Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      - ((σ - 1 / 2) * Real.log t - Real.pi / 2 * t)|
      ≤ M + b + (b / 2 + 1 / 4) * (|Real.log (1 / b ^ 2)| + |Real.log (1 + 1 / a ^ 2)|)
        + C₀ * Real.pi / (2 * a) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  have ht0 : (0 : ℝ) ≤ t := le_trans zero_le_one ht
  rw [log_norm_Gamma_vertical_eq hσ]
  have hA := abs_le.mp (hM σ ⟨hσa, hσb⟩)
  obtain ⟨hB0, hBb⟩ := pi_div_two_sub_arctan_bound hσ hσb ht
  have hC := abs_le.mp (abs_log_growth_term_le ha hab hσa hσb ht)
  have hD := abs_le.mp (abs_integral_imDigammaError_le ha C₀ hC₀ hCb hσa ht0)
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> linarith [hA.1, hA.2, hB0, hBb, hC.1, hC.2, hD.1, hD.2]

private theorem log_norm_Gamma_remainder_bounded {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K : ℝ, ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ, 1 ≤ t →
      |Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        - ((σ - 1 / 2) * Real.log t - Real.pi / 2 * t)| ≤ K := by
  obtain ⟨M, hM⟩ := log_norm_Gamma_bounded (a := a) (b := b) ha
  have hC₀ : (0 : ℝ) < 1 / 12 + 3 / (2 * Real.pi ^ 2 * a) := by positivity
  have hCb := fun s has ↦ Complex.Stirling.norm_digamma_sub_log_le' ha s has
  exact ⟨_, fun σ hσa hσb t ht ↦ log_norm_Gamma_remainder_le ha hab hM hC₀ hCb hσa hσb ht⟩

private theorem norm_Gamma_vertical_le_of_one_le {a b K : ℝ} (ha : 0 < a)
    (hK : ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ, 1 ≤ t →
      |Real.log ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        - ((σ - 1 / 2) * Real.log t - Real.pi / 2 * t)| ≤ K)
    {σ : ℝ} (hσa : a ≤ σ) (hσb : σ ≤ b) {τ : ℝ} (hτ : 1 ≤ τ) :
    Real.exp (-K) * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ)
        ≤ ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ Real.exp K * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) := by
  have hσ : 0 < σ := lt_of_lt_of_le ha hσa
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ
  have hsre : (0 : ℝ) < ((σ : ℂ) + (τ : ℂ) * Complex.I).re := by simp [hσ]
  have hG : 0 < ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hsre)
  set G := ‖Complex.Gamma ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
  set P := τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) with hPdef
  have hP : 0 < P := by rw [hPdef]; positivity
  have hlogP : Real.log P = (σ - 1 / 2) * Real.log τ - Real.pi / 2 * τ := by
    rw [hPdef, Real.log_mul (by positivity) (by positivity), Real.log_rpow hτ0, Real.log_exp]
    ring
  have hbnd := hK σ hσa hσb τ hτ
  rw [← hlogP, ← Real.log_div hG.ne' hP.ne'] at hbnd
  obtain ⟨hlo, hhi⟩ := abs_le.mp hbnd

  have heq : Real.exp (Real.log (G / P)) = G / P := Real.exp_log (div_pos hG hP)
  rw [show Real.exp (-K) * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) = Real.exp (-K) * P by
      rw [hPdef]; ring,
    show Real.exp K * τ ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * τ) = Real.exp K * P by
      rw [hPdef]; ring]
  exact ⟨(le_div_iff₀ hP).mp (heq ▸ Real.exp_le_exp.mpr hlo),
    (div_le_iff₀ hP).mp (heq ▸ Real.exp_le_exp.mpr hhi)⟩

theorem norm_Gamma_vertical_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ t : ℝ, 1 ≤ |t| →
      c₁ * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)
        ≤ ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ∧
      ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ c₂ * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨K, hK⟩ := log_norm_Gamma_remainder_bounded ha hab
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK a le_rfl hab 1 le_rfl)
  refine ⟨Real.exp (-K), Real.exp K, Real.exp_pos _,
    Real.exp_le_exp.mpr (by linarith), fun σ hσa hσb t ht ↦ ?_⟩

  have hnorm : ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      = ‖Complex.Gamma ((σ : ℂ) + ((|t| : ℝ) : ℂ) * Complex.I)‖ := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [show ((σ : ℂ) + (t : ℂ) * Complex.I)
      = starRingEnd ℂ ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) by simp,
      Complex.Gamma_conj, Complex.norm_conj]
  rw [hnorm]
  exact norm_Gamma_vertical_le_of_one_le ha hK hσa hσb ht

end Complex
end

-- Adapted from Zeta/Gamma/LogGammaBranch.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open Filter Topology Set
open scoped ComplexConjugate Real Nat

namespace Complex

noncomputable def logGammaAux : ℂ → ℂ :=
  Classical.choose (Convex.exists_forall_hasDerivWithinAt (convex_halfSpace_re_gt 0)
    differentiableOn_digamma_re_pos)

private lemma logGammaAux_hasDerivWithinAt {w : ℂ} (hw : 0 < w.re) :
    HasDerivWithinAt logGammaAux (Complex.digamma w) {z : ℂ | 0 < z.re} w :=
  Classical.choose_spec (Convex.exists_forall_hasDerivWithinAt (convex_halfSpace_re_gt 0)
    differentiableOn_digamma_re_pos) w hw

noncomputable def logGamma (w : ℂ) : ℂ := logGammaAux w - logGammaAux 1

@[simp]
theorem logGamma_one : logGamma 1 = 0 := sub_self _

theorem hasDerivAt_logGamma {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt logGamma (Complex.digamma w) w :=
  ((logGammaAux_hasDerivWithinAt hw).hasDerivAt ((isOpen_re_gt 0).mem_nhds hw)).sub_const
    (logGammaAux 1)

theorem cexp_logGamma {w : ℂ} (hw : 0 < w.re) :
    Complex.exp (logGamma w) = Complex.Gamma w := by
  have hf : DifferentiableOn ℂ (fun z ↦ Complex.exp (logGamma z)) {z : ℂ | 0 < z.re} :=
    fun z hz ↦ ((hasDerivAt_logGamma hz).cexp).differentiableAt.differentiableWithinAt
  have hfn : ∀ z ∈ {z : ℂ | 0 < z.re}, Complex.exp (logGamma z) ≠ 0 :=
    fun z _ ↦ Complex.exp_ne_zero _
  have hlog : EqOn (logDeriv (fun z ↦ Complex.exp (logGamma z)))
      (logDeriv Complex.Gamma) {z : ℂ | 0 < z.re} := by
    intro z hz
    have hd : deriv (fun z ↦ Complex.exp (logGamma z)) z
        = Complex.exp (logGamma z) * Complex.digamma z :=
      ((hasDerivAt_logGamma hz).cexp).deriv
    rw [logDeriv_apply, logDeriv_apply, hd, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one, Complex.digamma_def, logDeriv_apply]
  obtain ⟨c, -, hce⟩ := (logDeriv_eqOn_iff hf differentiableOn_Gamma_re_pos (isOpen_re_gt 0)
    isPreconnected_re_pos (fun _ hz ↦ Complex.Gamma_ne_zero_of_re_pos hz) hfn).mp hlog
  have hc1 : c = 1 := by
    simpa [logGamma_one, Complex.Gamma_one, Pi.smul_apply, smul_eq_mul]
      using (hce (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})).symm
  simpa [Pi.smul_apply, smul_eq_mul, hc1] using hce (show w ∈ {z : ℂ | 0 < z.re} from hw)

theorem digamma_conj (s : ℂ) :
    Complex.digamma (conj s) = conj (Complex.digamma s) := by
  have hΓeq : (conj ∘ Complex.Gamma ∘ conj) = Complex.Gamma := by
    funext z; simp [Function.comp, Complex.Gamma_conj]
  have hderiv : deriv Complex.Gamma (conj s) = conj (deriv Complex.Gamma s) := by
    simpa using congrArg conj (congrFun (by rw [← deriv_conj_conj, hΓeq] :
      conj ∘ deriv Complex.Gamma ∘ conj = deriv Complex.Gamma) s)
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hderiv, Complex.Gamma_conj, map_div₀]

theorem logGamma_im_ofReal {x : ℝ} (hx : 0 < x) :
    (logGamma (x : ℂ)).im = 0 := by
  have hψderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ (logGamma (u : ℂ)).im) 0 t := by
    intro t ht
    have htre : 0 < ((t : ℂ)).re := by simpa using ht
    have hc : HasDerivAt (fun u : ℝ ↦ logGamma (u : ℂ)) (Complex.digamma (t : ℂ)) t :=
      (hasDerivAt_logGamma htre).comp_ofReal
    have him : HasDerivAt (fun u : ℝ ↦ Complex.imCLM (logGamma (u : ℂ)))
        (Complex.imCLM (Complex.digamma (t : ℂ))) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
    have hreal : (Complex.digamma (t : ℂ)).im = 0 :=
      Complex.conj_eq_iff_im.mp <| by
        simpa [Complex.conj_ofReal] using (digamma_conj (t : ℂ)).symm
    simpa only [Complex.imCLM_apply, hreal] using him
  simpa [Complex.ofReal_one] using isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun u hu ↦ (hψderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hψderiv u hu).deriv) hx (mem_Ioi.mpr one_pos)

theorem logGamma_ofReal {x : ℝ} (hx : 0 < x) :
    logGamma (x : ℂ) = (Real.log (Real.Gamma x) : ℂ) := by
  have hre : Complex.exp (logGamma (x : ℂ)) = (Real.Gamma x : ℂ) := by
    rw [cexp_logGamma (by simpa using hx), Complex.Gamma_ofReal]
  have hreal : logGamma (x : ℂ) = ((logGamma (x : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [logGamma_im_ofReal hx]
  rw [hreal, ← Complex.ofReal_exp] at hre
  have hlog : (logGamma (x : ℂ)).re = Real.log (Real.Gamma x) := by
    rw [← Complex.ofReal_injective hre, Real.log_exp]
  rw [hreal, hlog]

theorem logGamma_add_one {z : ℂ} (hz : 0 < z.re) :
    logGamma (z + 1) = Complex.log z + logGamma z := by
  set S : Set ℂ := {w : ℂ | 0 < w.re} with hS
  set k : ℂ → ℂ := fun v ↦ logGamma (v + 1) - Complex.log v - logGamma v with hk
  have hopen : IsOpen S := isOpen_re_gt 0
  have hpre : IsPreconnected S := isPreconnected_re_pos

  have hderiv : ∀ w ∈ S, HasDerivAt k 0 w := by
    intro w hw
    have hw' : (0 : ℝ) < w.re := hw
    have hw1 : 0 < (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw')
    have hd1 : HasDerivAt (fun v : ℂ ↦ logGamma (v + 1)) (Complex.digamma (w + 1)) w := by
      have := (hasDerivAt_logGamma hw1).comp w ((hasDerivAt_id w).add_const 1)
      simpa [Function.comp_def] using this
    have hd2 : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hslit
    have hd3 : HasDerivAt logGamma (Complex.digamma w) w := hasDerivAt_logGamma hw'
    have hval : Complex.digamma (w + 1) - w⁻¹ - Complex.digamma w = 0 := by
      rw [Complex.digamma_apply_add_one w (ne_neg_natCast_of_re_pos hw')]; ring
    have hkd := (hd1.sub hd2).sub hd3
    rwa [hval] at hkd
  have hfderiv : S.EqOn (fderiv ℂ k) 0 :=
    fun w hw ↦ by simpa using (hderiv w hw).hasFDerivAt.fderiv
  have hdiff : DifferentiableOn ℂ k S :=
    fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt
  have h1mem : (1 : ℂ) ∈ S := by rw [hS]; simp
  have hzmem : z ∈ S := hz
  have hconst := hopen.is_const_of_fderiv_eq_zero hpre hdiff hfderiv hzmem h1mem
  have hk1 : k 1 = 0 := by
    simp only [hk, Complex.log_one, logGamma_one, sub_zero]
    rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num, logGamma_ofReal (by norm_num),
      Real.Gamma_two, Real.log_one, Complex.ofReal_zero]
  rw [hk1] at hconst
  simp only [hk] at hconst
  linear_combination hconst

theorem logGamma_eq_sub_sum_log_add {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    logGamma w
      = logGamma (w + N) - ∑ j ∈ Finset.range N, Complex.log (w + j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hwn : 0 < (w + (n : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hstep : logGamma (w + ((n + 1 : ℕ) : ℂ))
        = Complex.log (w + n) + logGamma (w + n) := by
      rw [show w + ((n + 1 : ℕ) : ℂ) = (w + (n : ℂ)) + 1 by push_cast; ring,
        logGamma_add_one hwn]
    rw [Finset.sum_range_succ, hstep, ih]
    ring

end Complex
end

-- Adapted from Zeta/Gamma/LogGammaStirling.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory Filter
open scoped Topology Nat Real

namespace Complex.Stirling

noncomputable def logGammaStirling (M : ℕ) (w : ℂ) : ℂ :=
  (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * (Real.log (2 * π) : ℂ)
    + ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * w ^ (1 - 2 * (k : ℤ))

theorem hasDerivAt_logGammaStirling {M : ℕ} {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (logGammaStirling M)
      (Complex.log w - (2 * w)⁻¹
        - ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * w ^ (-(2 * k : ℤ))) w := by
  have hw0 : w ≠ 0 := Complex.ne_zero_of_re_pos hw
  have hwslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)

  have hlog : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hwslit
  have hid : HasDerivAt (fun z : ℂ ↦ z - 1 / 2) 1 w := (hasDerivAt_id w).sub_const _
  have hT1 : HasDerivAt (fun z : ℂ ↦ (z - 1 / 2) * Complex.log z)
      (1 * Complex.log w + (w - 1 / 2) * w⁻¹) w := hid.mul hlog

  have hsum : HasDerivAt
      (fun z : ℂ ↦ ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)) * z ^ (1 - 2 * (k : ℤ)))
      (∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))
          * ((1 - 2 * (k : ℤ) : ℤ) * w ^ ((1 - 2 * (k : ℤ)) - 1))) w := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_zpow (1 - 2 * (k : ℤ)) w (Or.inl hw0)).const_mul
      ((bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1)))
  have hderiv := ((hT1.sub (hasDerivAt_id w)).add_const
      ((1 / 2 : ℂ) * (Real.log (2 * π) : ℂ))).add hsum
  refine hderiv.congr_deriv ?_

  have hscal : 1 * Complex.log w + (w - 1 / 2) * w⁻¹ - 1 = Complex.log w - (2 * w)⁻¹ := by
    field_simp
    ring
  have hsumeq : (∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℂ) / (2 * (k : ℂ) * (2 * (k : ℂ) - 1))
          * ((1 - 2 * (k : ℤ) : ℤ) * w ^ ((1 - 2 * (k : ℤ)) - 1)))
      = -∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * w ^ (-(2 * k : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
    have hk2 : 2 * (k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 2 * k ≠ 1 by lia))
    rw [show (1 - 2 * (k : ℤ)) - 1 = -(2 * k : ℤ) by ring]
    push_cast
    field_simp
    ring
  rw [hscal, hsumeq]
  ring

noncomputable def logGammaRemainderIoi (M : ℕ) (w : ℂ) : ℂ :=
  ∫ τ in Set.Ioi (0 : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1)

private theorem rpow_neg_natCast_eq_zpow (x : ℝ) (n : ℕ) :
    x ^ (-(n : ℝ)) = x ^ (-(n : ℤ)) := by
  rw [show (-(n : ℝ)) = ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]

private theorem integral_Ioi_add_rpow_of_lt {a σ : ℝ} (ha : a < -1) (hσ : 0 < σ) :
    ∫ τ in Set.Ioi (0 : ℝ), (τ + σ) ^ a = -σ ^ (a + 1) / (a + 1) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + σ) ^ (a + 1) / (a + 1)) ((x + σ) ^ a) x := by
    intro x hx
    have hxσ : (0 : ℝ) < x + σ := by linarith [Set.mem_Ici.mp hx]
    have ha1 : a + 1 ≠ 0 := by linarith
    have h := (((hasDerivAt_id x).add_const σ).rpow_const (p := a + 1)
      (Or.inl hxσ.ne')).div_const (a + 1)
    have hval : (1 : ℝ) * (a + 1) * (id x + σ) ^ (a + 1 - 1) / (a + 1) = (x + σ) ^ a := by
      rw [id_eq, show a + 1 - 1 = a by ring]
      field_simp
    rwa [hval] at h
  have hint : IntegrableOn (fun τ : ℝ ↦ (τ + σ) ^ a) (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by linarith)
  have ht : Tendsto (fun t : ℝ ↦ (t + σ) ^ (a + 1) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ σ tendsto_id) |>.div_const _
  convert integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht using 1
  simp [neg_div]

noncomputable abbrev logGammaRemainderBound (M : ℕ) (w : ℂ) : ℝ :=
  ((2 * M + 1)! : ℝ) / (2 * M * (2 * π) ^ (2 * M)) * w.re ^ (-(2 * M : ℤ))

noncomputable abbrev logGammaRemainderNormBound (M : ℕ) (w : ℂ) : ℝ :=
  ((2 * M + 1)! : ℝ) * 2 ^ (2 * M + 1) / (2 * M * (2 * π) ^ (2 * M)) * ‖w‖ ^ (-(2 * M : ℤ))

private theorem norm_logGammaRemainderIoi_le_of_div_le {M : ℕ} (hM : 1 ≤ M) {w : ℂ}
    (hw : 0 < w.re) {σ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hle : ∀ τ ∈ Set.Ioi (0 : ℝ), (τ + σ) / κ ≤ ‖w + (τ : ℂ)‖) :
    ‖logGammaRemainderIoi M w‖
      ≤ ((2 * M + 1)! : ℝ) * κ ^ (2 * M + 1) / (2 * M * (2 * π) ^ (2 * M))
          * σ ^ (-(2 * M : ℤ)) := by
  set p : ℕ := 2 * M + 1 with hp
  have hp2 : 2 ≤ p := by lia
  have hp1 : p - 1 = 2 * M := by lia
  set C : ℝ := (p ! : ℝ) / (2 * π) ^ (p - 1) with hCdef
  have hC0 : 0 ≤ C := by positivity
  have hpR : (-(p : ℝ)) < -1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith

  set g : ℝ → ℝ := fun τ ↦ C * κ ^ p * (τ + σ) ^ (-(p : ℝ)) with hgdef
  have hgint : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt hpR (by linarith)).const_mul (C * κ ^ p)

  have hbound : ∀ τ ∈ Set.Ioi (0 : ℝ),
      ‖digammaRemainderIoi (w + (τ : ℂ)) p‖ ≤ g τ := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have hre : 0 < (w + (τ : ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    have hnpos : 0 < (τ + σ) / κ := by positivity
    have h1 := norm_digammaRemainderIoi_le' (w + (τ : ℂ)) hre p (by lia)
    rw [← hCdef] at h1
    have hmono : ‖w + (τ : ℂ)‖ ^ (-(p : ℝ)) ≤ ((τ + σ) / κ) ^ (-(p : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hnpos (hle τ hτ) (neg_nonpos.mpr (by positivity))
    have hdiv : ((τ + σ) / κ) ^ (-(p : ℝ)) = κ ^ p * (τ + σ) ^ (-(p : ℝ)) := by
      rw [Real.div_rpow (by positivity) hκ.le, Real.rpow_neg hκ.le, Real.rpow_natCast,
        div_eq_mul_inv, inv_inv, mul_comm]
    calc ‖digammaRemainderIoi (w + (τ : ℂ)) p‖
        ≤ C * ‖w + (τ : ℂ)‖ ^ (-(p : ℤ)) := h1
      _ = C * ‖w + (τ : ℂ)‖ ^ (-(p : ℝ)) := by rw [← rpow_neg_natCast_eq_zpow]
      _ ≤ C * (κ ^ p * (τ + σ) ^ (-(p : ℝ))) :=
          mul_le_mul_of_nonneg_left (hdiv ▸ hmono) hC0
      _ = g τ := by simp only [hgdef]; ring

  calc ‖logGammaRemainderIoi M w‖
      ≤ ∫ τ in Set.Ioi (0 : ℝ), g τ := by
        rw [logGammaRemainderIoi, ← hp]
        refine norm_integral_le_of_norm_le hgint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ using hbound τ hτ
    _ = C * κ ^ p * (σ ^ (-(2 * M : ℤ)) / (2 * (M : ℝ))) := by
        rw [hgdef, integral_const_mul, integral_Ioi_add_rpow_of_lt hpR hσ,
          show (-(p : ℝ)) + 1 = -(2 * (M : ℝ)) by rw [hp]; push_cast; ring,
          show σ ^ (-(2 * (M : ℝ))) = σ ^ (-(2 * M : ℤ)) by
            rw [show (-(2 * (M : ℝ))) = ((-(2 * M : ℤ) : ℤ) : ℝ) by push_cast; ring,
              Real.rpow_intCast],
          neg_div_neg_eq]
    _ = _ := by rw [hCdef, hp1, hp]; ring

theorem norm_logGammaRemainderIoi_le {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    ‖logGammaRemainderIoi M w‖ ≤ logGammaRemainderBound M w := by
  refine (norm_logGammaRemainderIoi_le_of_div_le hM hw hw zero_lt_one fun τ hτ ↦ ?_).trans_eq ?_
  · rw [div_one]
    have hτ0 : (0 : ℝ) < τ := hτ
    have := Complex.re_le_norm (w + (τ : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  · simp [logGammaRemainderBound]

theorem norm_logGammaRemainderIoi_le' {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    ‖logGammaRemainderIoi M w‖ ≤ logGammaRemainderNormBound M w := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (Complex.ne_zero_of_re_pos hw)
  refine norm_logGammaRemainderIoi_le_of_div_le hM hw hw0 two_pos fun τ hτ ↦ ?_
  have hτ0 : (0 : ℝ) < τ := hτ

  have h1 : ‖w‖ ≤ ‖w + (τ : ℂ)‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖w + (τ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

  have h2 : τ ≤ ‖w + (τ : ℂ)‖ := by
    have := Complex.re_le_norm (w + (τ : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  linarith

theorem logGammaStirling_two (w : ℂ) :
    logGammaStirling 2 w
      = (w - 1 / 2) * Complex.log w - w + (1 / 2 : ℂ) * (Real.log (2 * π) : ℂ)
        + 1 / 12 * w⁻¹ - 1 / 360 * (w ^ 3)⁻¹ := by
  have hb2 : ((bernoulli 2 : ℚ) : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hb4 : ((bernoulli 4 : ℚ) : ℂ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]; norm_num
  rw [logGammaStirling, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) from rfl,
    Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
  rw [show ((1 : ℤ) - 2 * ((1 : ℕ) : ℤ)) = -1 by norm_num,
    show ((1 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = -(3 : ℕ) by norm_num,
    zpow_neg_one, zpow_neg, zpow_natCast, hb2, hb4]
  push_cast
  ring

end Complex.Stirling

namespace Real.Stirling

noncomputable def stirlingRef (x : ℝ) : ℝ :=
  (x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * π)

private theorem hasDerivAt_stirlingRef {x : ℝ} (hx : 0 < x) :
    HasDerivAt stirlingRef (Real.log x - 1 / (2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) * Real.log y)
      (1 * Real.log x + (x - 1 / 2) * x⁻¹) x :=
    ((hasDerivAt_id' (x := x)).sub_const (1 / 2)).mul (Real.hasDerivAt_log hx.ne')
  have h2 : HasDerivAt stirlingRef ((1 * Real.log x + (x - 1 / 2) * x⁻¹) - 1) x :=
    (h1.sub (hasDerivAt_id' (x := x))).add_const (1 / 2 * Real.log (2 * π))
  rwa [show (1 * Real.log x + (x - 1 / 2) * x⁻¹) - 1 = Real.log x - 1 / (2 * x) by
    field_simp; ring] at h2

private noncomputable def stirlingAnchorBound (n : ℕ) : ℝ :=
  Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1) + 1 / (2 * (n : ℝ))

private theorem tendsto_stirlingAnchorBound :
    Tendsto (fun n : ℕ ↦ stirlingAnchorBound n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1))
      atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop)
      have h3 : Tendsto (fun n : ℕ ↦ 1 + 2 / ((n : ℝ) - 1)) atTop (𝓝 1) := by
        simpa using h2.const_add 1
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hle : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : ((n : ℝ) - 1) ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; linarith
      field_simp
      ring
    have hc := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hratio
    rw [Real.log_one] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hle : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) - 1) ≠ 0 := by intro h; rw [sub_eq_zero] at h; linarith
    rw [Function.comp_apply, Real.log_div h1 h2]
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop' (by norm_num) tendsto_natCast_atTop_atTop)
  simpa [stirlingAnchorBound] using hlog.add hinv

private theorem tendsto_log_Gamma_sub_stirlingRef_nat :
    Tendsto (fun n : ℕ ↦ Real.log (Real.Gamma (n : ℝ)) - stirlingRef (n : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n) - Real.log π / 2)
      atTop (𝓝 0) := by
    have hcont : Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq n))
        atTop (𝓝 (Real.log π / 2)) := by
      have h := (Real.continuousAt_log (x := √π) (by positivity)).tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi
      rwa [Function.comp_def, Real.log_sqrt Real.pi_pos.le] at h
    simpa using hcont.sub_const (Real.log π / 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  have hΓpos : 0 < Real.Gamma (n : ℝ) :=
    Real.Gamma_pos_of_pos (by exact_mod_cast (show 0 < n by lia))
  have hfact : (n : ℝ) * Real.Gamma (n : ℝ) = (n ! : ℝ) := by
    rw [← Real.Gamma_add_one hn0]; exact_mod_cast Real.Gamma_nat_eq_factorial n
  have e1 : Real.log (Real.Gamma (n : ℝ)) = Real.log (n ! : ℝ) - Real.log (n : ℝ) := by
    have h := congrArg Real.log hfact
    rw [Real.log_mul hn0 hΓpos.ne'] at h
    linarith
  rw [Stirling.log_stirlingSeq_formula, e1, stirlingRef,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0,
    Real.log_div hn0 (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  ring

private theorem abs_log_Gamma_sub_stirlingRef_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.log (Real.Gamma x) - stirlingRef x|
      ≤ |Real.log (Real.Gamma (⌊x⌋₊ : ℝ)) - stirlingRef (⌊x⌋₊ : ℝ)| + stirlingAnchorBound ⌊x⌋₊ := by
  set n := ⌊x⌋₊
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.le_floor (by exact_mod_cast hx : ((2 : ℕ) : ℝ) ≤ x)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hax : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxa1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogmono : Real.log ((n : ℝ) - 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log hnm1pos (by linarith)
  have hbnd_nonneg : 0 ≤ stirlingAnchorBound n := by
    have : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
    simp only [stirlingAnchorBound]; linarith

  have hf1 : Real.log (Real.Gamma ((n : ℝ) + 1))
      = Real.log (n : ℝ) + Real.log (Real.Gamma (n : ℝ)) := by
    rw [Real.Gamma_add_one hnpos.ne', Real.log_mul hnpos.ne' (Real.Gamma_pos_of_pos hnpos).ne']
  have hnum : Real.log (Real.Gamma (n : ℝ)) - Real.log (Real.Gamma ((n : ℝ) - 1))
      = Real.log ((n : ℝ) - 1) := by
    have h := Real.Gamma_add_one (s := (n : ℝ) - 1) hnm1pos.ne'
    rw [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at h
    rw [h, Real.log_mul hnm1pos.ne' (Real.Gamma_pos_of_pos hnm1pos).ne']; ring

  rw [← sub_le_iff_le_add']
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rcases hax.lt_or_eq with hlt | heq
  · -- main case `n < x`
    have hd0 : (0 : ℝ) < x - (n : ℝ) := by linarith

    have hup := Real.convexOn_log_Gamma.secant_mono_aux2 hnpos
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1)) hlt hxa1
    simp only [Function.comp_apply] at hup
    rw [hf1, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one, add_sub_cancel_right] at hup
    have hup' := (div_le_iff₀ hd0).mp hup

    have hlo := Real.convexOn_log_Gamma.slope_mono_adjacent hnm1pos
      (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < x)) (by linarith) hlt
    simp only [Function.comp_apply] at hlo
    rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one, hnum] at hlo
    have hlo' := (le_div_iff₀ hd0).mp hlo

    have hcont : ContinuousOn stirlingRef (Set.Icc (n : ℝ) x) := fun t ht ↦
      (hasDerivAt_stirlingRef (by have := ht.1; linarith)).continuousAt.continuousWithinAt
    obtain ⟨ξ, ⟨hξlo, hξhi⟩, hξeq⟩ := exists_hasDerivAt_eq_slope stirlingRef
      (fun t ↦ Real.log t - 1 / (2 * t)) hlt hcont
      (fun t ht ↦ hasDerivAt_stirlingRef (by have := ht.1; linarith))
    have hξpos : 0 < ξ := by linarith
    have hQ : stirlingRef x - stirlingRef (n : ℝ)
        = (Real.log ξ - 1 / (2 * ξ)) * (x - (n : ℝ)) := by
      rw [hξeq, div_mul_cancel₀ _ hd0.ne']

    have hlogξlo : Real.log (n : ℝ) ≤ Real.log ξ := Real.log_le_log hnpos hξlo.le
    have hlogξhi : Real.log ξ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hξpos (by linarith)
    have hinvξ : 1 / (2 * ξ) ≤ 1 / (2 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hinvξ0 : (0 : ℝ) ≤ 1 / (2 * ξ) := by positivity
    have hQlo : (Real.log (n : ℝ) - 1 / (2 * (n : ℝ))) * (x - (n : ℝ))
        ≤ stirlingRef x - stirlingRef (n : ℝ) := by
      rw [hQ]; exact mul_le_mul_of_nonneg_right (by linarith) hd0.le
    have hQhi : stirlingRef x - stirlingRef (n : ℝ)
        ≤ Real.log ((n : ℝ) + 1) * (x - (n : ℝ)) := by
      rw [hQ]; exact mul_le_mul_of_nonneg_right (by linarith) hd0.le

    rw [abs_le, stirlingAnchorBound]
    refine ⟨?_, ?_⟩
    · nlinarith [hlo', hQhi, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (x - (n : ℝ)))
        (by linarith : (0 : ℝ) ≤ Real.log ((n : ℝ) + 1) - Real.log ((n : ℝ) - 1))]
    · nlinarith [hup', hQlo, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (x - (n : ℝ)))
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))]
  · rw [heq]; simpa using hbnd_nonneg

theorem tendsto_log_Gamma_sub_stirlingRef_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x) - stirlingRef x) atTop (𝓝 0) := by
  set M : ℕ → ℝ := fun n ↦
    |Real.log (Real.Gamma (n : ℝ)) - stirlingRef (n : ℝ)| + stirlingAnchorBound n with hM
  have hMlim : Tendsto M atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ |Real.log (Real.Gamma (n : ℝ)) - stirlingRef (n : ℝ)|)
        atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using tendsto_log_Gamma_sub_stirlingRef_nat.norm
    simpa [hM] using h1.add tendsto_stirlingAnchorBound
  have hbnd : ∀ᶠ x : ℝ in atTop,
      ‖Real.log (Real.Gamma x) - stirlingRef x‖ ≤ M ⌊x⌋₊ := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [Real.norm_eq_abs, hM]
    exact abs_log_Gamma_sub_stirlingRef_le hx
  exact squeeze_zero_norm' hbnd (hMlim.comp tendsto_nat_floor_atTop)

end Real.Stirling
end

-- Adapted from Zeta/Gamma/LogGammaEM.lean
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
section
open MeasureTheory Filter
open scoped Topology Nat Real

namespace Complex.Stirling

private theorem digammaRemainderIoi_eq {M : ℕ} {z : ℂ} (hz : 0 < z.re) :
    digammaRemainderIoi z (2 * M + 1)
      = (Complex.log z - (2 * z)⁻¹
          - ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * z ^ (-(2 * k : ℤ)))
        - Complex.digamma z := by
  rw [digamma_eq_log_sub z hz M]; ring

private theorem hasDerivAt_logGamma_sub_logGammaStirling {M : ℕ} {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun s ↦ logGamma s - logGammaStirling M s)
      (-(digammaRemainderIoi z (2 * M + 1))) z := by
  have h := (hasDerivAt_logGamma hz).sub (hasDerivAt_logGammaStirling (M := M) hz)
  rwa [show -(digammaRemainderIoi z (2 * M + 1))
      = Complex.digamma z - (Complex.log z - (2 * z)⁻¹
        - ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * z ^ (-(2 * k : ℤ)))
      by rw [digamma_eq_log_sub z hz M]; ring]

private theorem hasDerivAt_logGamma_sub_logGammaStirling_comp {M : ℕ} {ψ : ℂ → ℂ}
    {c : ℂ} {t : ℝ} (hψ : HasDerivAt ψ c (t : ℂ)) (ht : 0 < (ψ (t : ℂ)).re) :
    HasDerivAt (fun s : ℝ ↦ logGamma (ψ (s : ℂ)) - logGammaStirling M (ψ (s : ℂ)))
      (-(digammaRemainderIoi (ψ (t : ℂ)) (2 * M + 1)) * c) t := by
  simpa [Function.comp_def] using
    ((hasDerivAt_logGamma_sub_logGammaStirling (M := M) ht).comp (t : ℂ) hψ).comp_ofReal

private theorem continuousAt_digammaRemainderIoi_comp {M : ℕ} {f : ℝ → ℂ} {t : ℝ}
    (hf : ContinuousAt f t) (ht : 0 < (f t).re) :
    ContinuousAt (fun s : ℝ ↦ digammaRemainderIoi (f s) (2 * M + 1)) t := by
  have hmem : {s : ℝ | 0 < (f s).re} ∈ nhds t :=
    hf.preimage_mem_nhds ((isOpen_re_gt 0).mem_nhds ht)
  have hslit : f t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl ht)
  have hne : f t ≠ 0 := Complex.ne_zero_of_re_pos ht
  have c1 : ContinuousAt (fun s ↦ Complex.log (f s)) t := (continuousAt_clog hslit).comp hf
  have c2 : ContinuousAt (fun s ↦ (2 * f s)⁻¹) t :=
    (continuousAt_const.mul hf).inv₀ (by simp [hne])
  have c3 : ContinuousAt
      (fun s ↦ ∑ k ∈ Finset.Icc 1 M, (bernoulli (2 * k) : ℂ) / (2 * k) * (f s) ^ (-(2 * k : ℤ)))
      t :=
    tendsto_finsetSum _ fun k _ ↦ (hf.zpow₀ (-(2 * (k : ℤ))) (Or.inl hne)).const_mul _
  have c4 : ContinuousAt (fun s ↦ Complex.digamma (f s)) t := (continuousAt_digamma ht).comp hf
  refine (((c1.sub c2).sub c3).sub c4).congr ?_
  filter_upwards [hmem] with s hs using (digammaRemainderIoi_eq hs).symm

private theorem norm_digammaRemainderIoi_le_re {M : ℕ} (hM : 1 ≤ M) {s : ℂ} (hs : 0 < s.re) :
    ‖digammaRemainderIoi s (2 * M + 1)‖
      ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) * s.re ^ (-(2 * M + 1 : ℝ)) := by
  have h1 := norm_digammaRemainderIoi_le' s hs (2 * M + 1) (by lia)
  have hge : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hzr : ‖s‖ ^ (-(2 * M + 1 : ℤ)) = ‖s‖ ^ (-(2 * M + 1 : ℝ)) := by
    rw [show (-(2 * M + 1 : ℝ)) = ((-(2 * M + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  have hmono : ‖s‖ ^ (-(2 * M + 1 : ℝ)) ≤ s.re ^ (-(2 * M + 1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hs hge (neg_nonpos.mpr (by positivity))
  have hCpos : (0 : ℝ) ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) := by positivity
  calc ‖digammaRemainderIoi s (2 * M + 1)‖
      ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ ((2 * M + 1) - 1) * ‖s‖ ^ (-(2 * M + 1 : ℤ)) := h1
    _ = ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) * ‖s‖ ^ (-(2 * M + 1 : ℝ)) := by
        rw [hzr, show (2 * M + 1) - 1 = 2 * M by lia]
    _ ≤ ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M) * s.re ^ (-(2 * M + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono hCpos

private theorem integrableOn_digammaRemainderIoi_shift {M : ℕ} (hM : 1 ≤ M) {w : ℂ}
    (hw : 0 < w.re) :
    IntegrableOn (fun τ : ℝ ↦ digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1)) (Set.Ioi 0) := by
  set C : ℝ := ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M)
  have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hre : ∀ {τ : ℝ}, 0 < τ → 0 < (w + (τ : ℂ)).re := fun {τ} hτ ↦ by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hmaj : IntegrableOn (fun τ : ℝ ↦ C * (τ + w.re) ^ (-(2 * M + 1 : ℝ))) (Set.Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (show (-(2 * M + 1 : ℝ)) < -1 by linarith)
      (show -w.re < 0 by linarith)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
      (volume.restrict (Set.Ioi 0)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro τ hτ
    exact (continuousAt_digammaRemainderIoi_comp
      (Complex.continuous_ofReal.const_add w).continuousAt (hre hτ)).continuousWithinAt
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hb := norm_digammaRemainderIoi_le_re hM (hre hτ)
  rwa [show (w + (τ : ℂ)).re = τ + w.re by
    simp only [Complex.add_re, Complex.ofReal_re]; ring] at hb

private theorem logGamma_sub_logGammaStirling_shift_eq_integral {M : ℕ} (hM : 1 ≤ M)
    {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    (logGamma w - logGammaStirling M w)
        - (logGamma (w + n) - logGammaStirling M (w + n))
      = ∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1) := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) (n : ℝ),
      HasDerivAt (fun t : ℝ ↦ logGamma (w + (t : ℂ)) - logGammaStirling M (w + (t : ℂ)))
        (-(digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))) τ := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ))] at hτ; exact hτ.1
    have hre : 0 < (w + (τ : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
    simpa using
      hasDerivAt_logGamma_sub_logGammaStirling_comp ((hasDerivAt_id (τ : ℂ)).const_add w) hre
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ -(digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))) volume 0 (n : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact ((integrableOn_digammaRemainderIoi_shift hM hw).mono_set Set.Ioc_subset_Ioi_self).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hFTC
  simp only [Complex.ofReal_natCast, Complex.ofReal_zero, add_zero] at hFTC
  linear_combination hFTC

private theorem tendsto_bernoulli_tail {M : ℕ} :
    Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 M,
        (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)) * x ^ (1 - 2 * (k : ℤ))) atTop (𝓝 0) := by
  rw [show (0 : ℝ) = ∑ k ∈ Finset.Icc 1 M, (0 : ℝ) by simp]
  apply tendsto_finsetSum
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hlt : (1 - 2 * (k : ℤ)) < 0 := by lia
  simpa using (tendsto_zpow_atTop_zero hlt).const_mul
    ((bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)))

private theorem logGammaStirling_ofReal {M : ℕ} {x : ℝ} (hx : 0 < x) :
    logGammaStirling M (x : ℂ)
      = ((x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * π)
          + ∑ k ∈ Finset.Icc 1 M,
              (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)) * x ^ (1 - 2 * (k : ℤ)) : ℂ) := by
  rw [logGammaStirling]
  push_cast [Complex.ofReal_log hx.le, Complex.ofReal_zpow]
  ring

private theorem tendsto_g_ofReal_atTop {M : ℕ} :
    Tendsto (fun x : ℝ ↦ logGamma (x : ℂ) - logGammaStirling M (x : ℂ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x)
      - ((x - 1 / 2) * Real.log x - x + 1 / 2 * Real.log (2 * π))
      - ∑ k ∈ Finset.Icc 1 M,
          (bernoulli (2 * k) : ℝ) / (2 * k * (2 * k - 1)) * x ^ (1 - 2 * (k : ℤ)))
      atTop (𝓝 0) := by
    simpa [Real.Stirling.stirlingRef] using
      Real.Stirling.tendsto_log_Gamma_sub_stirlingRef_atTop.sub tendsto_bernoulli_tail
  refine (hreal.ofReal).congr' ?_ |>.mono_right (by simp)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [logGamma_ofReal hx, logGammaStirling_ofReal hx]
  push_cast
  ring

private theorem tendsto_g_shift_atTop {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun n : ℕ ↦ logGamma (w + n) - logGammaStirling M (w + n)) atTop (𝓝 0) := by
  set C : ℝ := ((2 * M + 1)! : ℝ) / (2 * π) ^ (2 * M)
  have hbn : Tendsto (fun n : ℕ ↦ C * (w.re + (n : ℝ)) ^ (-(2 * M + 1 : ℤ)) * |w.im|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (w.re + (n : ℝ)) ^ (-(2 * M + 1 : ℤ))) atTop (𝓝 0) :=
      (tendsto_zpow_atTop_zero (show (-(2 * M + 1 : ℤ)) < 0 by lia)).comp
        (tendsto_atTop_add_const_left atTop w.re tendsto_natCast_atTop_atTop)
    simpa using (h1.const_mul C).mul_const |w.im|
  have hreal : Tendsto (fun n : ℕ ↦
      logGamma ((w.re + (n : ℝ) : ℝ) : ℂ) - logGammaStirling M ((w.re + (n : ℝ) : ℝ) : ℂ))
      atTop (𝓝 0) :=
    tendsto_g_ofReal_atTop.comp
      (tendsto_atTop_add_const_left atTop w.re tendsto_natCast_atTop_atTop)
  have htrans : Tendsto (fun n : ℕ ↦
      (logGamma (w + n) - logGammaStirling M (w + n))
        - (logGamma ((w.re + (n : ℝ) : ℝ) : ℂ)
          - logGammaStirling M ((w.re + (n : ℝ) : ℝ) : ℂ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hbn
    intro n
    set b : ℝ := w.re + (n : ℝ) with hb
    have hbpos : 0 < b := by rw [hb]; positivity
    have hre_eq : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * Complex.I).re = b := fun y ↦ by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
    have hre : ∀ y : ℝ, 0 < ((b : ℂ) + (y : ℂ) * Complex.I).re := fun y ↦ by
      rw [hre_eq y]; exact hbpos
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) w.im,
        HasDerivAt (fun t : ℝ ↦ logGamma ((b : ℂ) + (t : ℂ) * Complex.I)
            - logGammaStirling M ((b : ℂ) + (t : ℂ) * Complex.I))
          (-(digammaRemainderIoi ((b : ℂ) + (y : ℂ) * Complex.I) (2 * M + 1)) * Complex.I) y := by
      intro y _
      have haff : HasDerivAt (fun z : ℂ ↦ (b : ℂ) + z * Complex.I) Complex.I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const Complex.I).const_add (b : ℂ)
      simpa using hasDerivAt_logGamma_sub_logGammaStirling_comp haff (hre y)
    have hcont : Continuous (fun y : ℝ ↦
        -(digammaRemainderIoi ((b : ℂ) + (y : ℂ) * Complex.I) (2 * M + 1)) * Complex.I) := by
      rw [continuous_iff_continuousAt]
      intro y
      exact ((continuousAt_digammaRemainderIoi_comp
        ((Complex.continuous_ofReal.mul continuous_const).const_add (b : ℂ)).continuousAt
        (hre y)).neg).mul continuousAt_const
    have hFTC :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    have hend1 : (b : ℂ) + (w.im : ℂ) * Complex.I = w + n := by
      rw [hb]; push_cast; linear_combination Complex.re_add_im w
    have hend0 : (b : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = ((w.re + (n : ℝ) : ℝ) : ℂ) := by
      rw [hb]; push_cast; ring
    rw [hend1, hend0] at hFTC
    rw [← hFTC, show |w.im| = |w.im - 0| by rw [sub_zero]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y _
    rw [norm_mul, Complex.norm_I, mul_one, norm_neg]
    have hbnd := norm_digammaRemainderIoi_le_re hM (hre y)
    have hbz : b ^ (-(2 * M + 1 : ℝ)) = b ^ (-(2 * M + 1 : ℤ)) := by
      rw [show (-(2 * M + 1 : ℝ)) = ((-(2 * M + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_intCast]
    rw [hre_eq y, hbz] at hbnd
    exact hbnd
  simpa using htrans.add hreal

theorem logGamma_eq_stirling_add_remainder {M : ℕ} (hM : 1 ≤ M) {w : ℂ} (hw : 0 < w.re) :
    logGamma w = logGammaStirling M w + logGammaRemainderIoi M w := by
  have hconst : ∀ n : ℕ,
      logGamma w - logGammaStirling M w
        = (∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
          + (logGamma (w + n) - logGammaStirling M (w + n)) := by
    intro n
    have h := logGamma_sub_logGammaStirling_shift_eq_integral hM hw n
    linear_combination h
  have htend1 : Tendsto
      (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
      atTop (𝓝 (logGammaRemainderIoi M w)) := by
    have h := intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_digammaRemainderIoi_shift hM hw) tendsto_natCast_atTop_atTop
    rwa [logGammaRemainderIoi]
  have htend : Tendsto
      (fun n : ℕ ↦ (∫ τ in (0 : ℝ)..(n : ℝ), digammaRemainderIoi (w + (τ : ℂ)) (2 * M + 1))
          + (logGamma (w + n) - logGammaStirling M (w + n)))
      atTop (𝓝 (logGammaRemainderIoi M w + 0)) := htend1.add (tendsto_g_shift_atTop hM hw)
  have hlim : Tendsto (fun _ : ℕ ↦ logGamma w - logGammaStirling M w) atTop
      (𝓝 (logGammaRemainderIoi M w + 0)) := htend.congr fun n ↦ (hconst n).symm
  have hEq : logGamma w - logGammaStirling M w = logGammaRemainderIoi M w + 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  rw [add_zero] at hEq
  linear_combination hEq

end Complex.Stirling
end

noncomputable section
open Complex MeasureTheory
open scoped Real ComplexConjugate
namespace Height402
def T : ℝ := 3000175332800
def A : ℝ := 691008.5
def Q : ℝ := T / (2 * π)
def L : ℝ := Real.log Q
def D (z : ℂ) := Real.exp ((1/2-z.re)*L)
def W (z : ℂ) : ℂ := ↑((1/2-z.re)*L) + ↑(T*(1-L)+π/4) * I
def E (z : ℂ) : ℂ := exp (W z)

lemma Tpos : 0 < T := by norm_num [T]
lemma Qpos : 0 < Q := div_pos Tpos (by positivity)
lemma Dpos (z : ℂ) : 0 < D z := Real.exp_pos _
lemma normE (z : ℂ) : ‖E z‖ = D z := by simp [E, W, Complex.norm_exp, D]

lemma qclose : A^2 - A/40 ≤ Q ∧ Q ≤ A^2 + A/40 := by
  unfold Q T A
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_d20]
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_d20]
lemma qbig : 100000000000 ≤ Q := by
  have h := qclose.1
  unfold A at h
  linarith

lemma dual_scale (z : ℂ) {r : ℝ} (hr : 0 < r) :
    D z * r ^ (z.re - 1) = r ^ (-(1/2) : ℝ) * (r / Q) ^ (z.re - 1/2) := by
  have hQ := Qpos
  rw [D, L, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hr,
    Real.rpow_def_of_pos (div_pos hr hQ), Real.log_div hr.ne' hQ.ne',
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

open Zeta.RiemannSiegel

-- Off the critical line we use the same phase but retain the full real power.
lemma posA : 0 < A := by norm_num [A]
lemma halfA : A = ((691008 : ℤ) : ℝ) + 1/2 := by norm_num [A]
lemma radius (w : ℝ) : 250000 ≤ ‖line A w‖ := by
  refine le_trans ?_ (norm_line_ge A w)
  rw [le_div_iff₀ (by positivity)]
  have h : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  unfold A
  linarith

lemma half_pow {r : ℝ} (hr : 250000 ≤ r) : r ^ (-(1/2) : ℝ) ≤ 0.002 := by
  have hp : 0 < r := by linarith
  have he : 500 ≤ Real.sqrt r :=
    (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow, ← one_div,
    div_le_iff₀ (by positivity)]
  linarith

lemma main_pow {z : ℂ} (hz : 1/2 ≤ z.re) (w : ℝ) :
    1 * ‖line A w‖ ^ (-z.re) ≤ 0.002 * (1+w^2) := by
  rw [one_mul]
  have h := radius w
  apply (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ ‖line A w‖)
    (show -z.re ≤ -(1/2) by linarith)).trans
  linarith [half_pow h, sq_nonneg w]

lemma dual_pow {z : ℂ} (hz : 1/2 ≤ z.re) (hz' : z.re ≤ 2) (w : ℝ) :
    D z * ‖line A w‖ ^ (-(conj (1-z)).re) ≤ 0.002 * (1+w^2) := by
  have h := radius w
  have hp : 0 < ‖line A w‖ := by linarith
  have hQ := Qpos
  have hv : ‖line A w‖ / Q ≤ Real.sqrt (1+w^2) := by
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, div_le_iff₀ (by positivity)]
    have hQ2 : 1000000000000 ≤ Q^2 := by nlinarith [qbig]
    rw [norm_line_sq]
    unfold A
    nlinarith [sq_nonneg (691008.5 - 2*w), sq_nonneg w,
      mul_le_mul_of_nonneg_right hQ2 (sq_nonneg w)]
  have hv1 : 1 ≤ Real.sqrt (1+w^2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg w])
  have hv2 : (‖line A w‖ / Q) ^ (z.re-1/2) ≤ 1+w^2 := by
    calc
      _ ≤ (Real.sqrt (1+w^2)) ^ (z.re-1/2) :=
        Real.rpow_le_rpow (by positivity) hv (by linarith)
      _ ≤ (Real.sqrt (1+w^2)) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
      _ = _ := by rw [Real.rpow_two, Real.sq_sqrt (by positivity)]
  rw [show -(conj (1-z)).re = z.re - 1 by simp, dual_scale z hp]
  exact mul_le_mul (half_pow h) hv2 (by positivity) (by norm_num)

lemma phase_bound (w : ℝ) : phase T A w ≤ -(2 * w^2) + 0.1 := by
  have hQ : Q ≤ 2*A^2 := by
    have h := qclose.2
    unfold A at *
    linarith
  have hc : 2*π*|Q-A^2| / A ≤ 0.2 := by
    have hh : |Q-A^2| ≤ A/40 := abs_le.mpr ⟨by linarith [qclose.1],by linarith [qclose.2]⟩
    rw [div_le_iff₀ posA]
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*π)).trans
    unfold A
    linarith [Real.pi_lt_d20]
  apply (phase_le Tpos.le posA hQ w).trans
  change -(π * w^2) + 2*π*|Q-A^2| / A * |w| ≤ _
  have hu := sq_nonneg (|w|-0.1)
  rw [sub_sq,sq_abs] at hu
  linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg w),
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg w)]

lemma phase_exp_bound (w : ℝ) :
    (1+w^2)*Real.exp (phase T A w) ≤ 2*Real.exp (-1*w^2) := by
  have he : Real.exp 0.1 ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 0.1)
      (by norm_num)).trans
    norm_num
  calc
    _ ≤ Real.exp (w^2)*Real.exp (phase T A w) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (w^2)]) (by positivity)
    _ ≤ Real.exp 0.1*Real.exp (-1*w^2) := by
      rw [← Real.exp_add,← Real.exp_add, Real.exp_le_exp]
      linarith [phase_bound w]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)


lemma norm_phase {z : ℂ} (hi : z.im = T) (w : ℝ) :
    ‖slantCpow (line A w) (-z) * exp (π * I * line A w ^ 2)‖ =
      ‖line A w‖ ^ (-z.re) * Real.exp (phase T A w) := by
  rw [norm_mul, norm_slantCpow (line_ne_zero posA.ne' w), Complex.norm_exp_pi_mul_I_mul_sq,
    line_re, line_im, phase, neg_re, neg_im, hi,
    show Real.exp (slantArg (line A w) * -T) = (Real.exp (T * slantArg (line A w)))⁻¹ by
      rw [← Real.exp_neg]; congr 1; ring,
    div_eq_mul_inv, inv_inv, mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma pointwise {z : ℂ} (hi : z.im = T) {c : ℝ} (hc : 0 ≤ c)
    (w : ℝ) (hp : c * ‖line A w‖ ^ (-z.re) ≤ 0.002 * (1+w^2)) :
    c * ‖contourIntegrand z A w‖ ≤ 0.004 * Real.exp (-1*w^2) := by
  have hsin := norm_sin_pi_mul_line_ge halfA w
  have hs : 1 ≤ 2 * ‖sin (π * line A w)‖ := by
    have h : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  rw [norm_contourIntegrand, norm_phase hi, ← mul_div_assoc, ← mul_assoc]
  have hr : 0 < ‖line A w‖ := by linarith [radius w]
  apply (div_le_self (by positivity) hs).trans
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  rw [mul_assoc]
  linarith [phase_exp_bound w]

lemma integral_bound {z : ℂ} (hi : z.im = T) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ w : ℝ, c * ‖line A w‖ ^ (-z.re) ≤ 0.002 * (1+w^2)) :
    c * ‖contourIntegral z A‖ ≤ 0.012 := by
  have hint := integrable_contourIntegrand z posA (by positivity)
    (norm_sin_pi_mul_line_ge halfA)
  have hi' : c * (∫ w : ℝ, ‖contourIntegrand z A w‖) ≤ 0.008 := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ w : ℝ, 0.004 * Real.exp (-1*w^2) :=
        integral_mono (hint.norm.const_mul c)
          ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).const_mul 0.004)
          (fun w => pointwise hi hc w (hp w))
      _ = 0.004 * Real.sqrt π := by
        rw [integral_const_mul, integral_gaussian, div_one]
      _ ≤ _ := by
        have h : Real.sqrt π ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
        linarith
  rw [contourIntegral]
  apply (mul_le_mul_of_nonneg_left (norm_one_add_I_mul_integral_le _) hc).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hi' (Real.sqrt_nonneg 2)).trans
  have h : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith

open Complex.Stirling

def ST (z : ℂ) := (z - 1/2) * Complex.log z - z + 1/2 * (Real.log (2*π) : ℂ)

lemma height_lower {z : ℂ} (hi : z.im = T) : 3000000000000 ≤ ‖z‖ := by
  have h := im_le_norm z
  rw [hi, T] at h
  linarith

lemma st1 (z : ℂ) : logGammaStirling 1 z = ST z + 1/12 * z⁻¹ := by
  have hb2 : ((bernoulli 2 : ℚ) : ℂ) = 1 / 6 := by rw [bernoulli_two]; norm_num
  rw [logGammaStirling, ST, Finset.Icc_self, Finset.sum_singleton,
    show ((1 : ℤ) - 2 * ((1 : ℕ) : ℤ)) = -1 by norm_num,
    zpow_neg_one, hb2]
  push_cast
  ring

lemma rem1 {z : ℂ} (hz : 0 < z.re) (hi : z.im = T) :
    ‖logGammaRemainderIoi 1 z‖ ≤ 1/10^12 := by
  apply (norm_logGammaRemainderIoi_le' (M:=1) le_rfl hz).trans
  have h := height_lower hi
  have hp : 0 < ‖z‖ := by linarith
  have h1 : 48 / (2 * (2 * π)^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h2 : (‖z‖^2)⁻¹ ≤ (1:ℝ)/10^12 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold logGammaRemainderNormBound
  rw [zpow_neg]
  norm_num [Nat.factorial]
  first
  | exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by simpa using h2)
  | field_simp
    nlinarith [mul_le_mul_of_nonneg_left (show 9 ≤ π^2 by nlinarith [Real.pi_gt_three]) (sq_nonneg ‖z‖)]

lemma stirling {z : ℂ} (hz : 0 < z.re) (hi : z.im = T) :
    ‖logGamma z - ST z‖ ≤ 1/10^10 := by
  have h := height_lower hi
  have hp : 0 < ‖z‖ := by linarith
  have h1 : ‖1/12 * z⁻¹‖ ≤ 1/10^12 := by
    rw [norm_mul, norm_inv, norm_div]
    norm_num
    field_simp
    linarith
  rw [logGamma_eq_stirling_add_remainder (M:=1) le_rfl hz, st1,
    add_assoc,add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  linarith [rem1 hz hi]

def u (z : ℂ) : ℂ := -↑(z.re / T) * I

lemma u_norm {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) :
    ‖u z‖ ≤ 1 / 10^12 := by
  have hr : 0 ≤ z.re := by linarith
  rw [u,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr Tpos.le),
    norm_I,mul_one,div_le_iff₀ Tpos]
  unfold T
  linarith

lemma decomp {z : ℂ} (hi : z.im = T) : z = ↑z.re + ↑T*I := by
  rw [← hi, re_add_im]

lemma log_expand {z : ℂ} (hi : z.im = T) :
    log z = ↑(Real.log T) + ↑π/2*I + log (1+u z) := by
  have hr : 0 < (1+u z).re := by simp [u]
  have hn := Complex.ne_zero_of_re_pos hr
  have he : z = ↑T * (I * (1+u z)) := by
    calc
      _ = ↑z.re + ↑T*I := decomp hi
      _ = _ := by
        have hT : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr Tpos.ne'
        rw [u, ofReal_div]
        field_simp
        ring_nf
        simp [I_sq]
  have harg : I.arg + (1+u z).arg ∈ Set.Ioc (-π) π := by
    rw [arg_I]
    have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hr))
    constructor <;> linarith [Real.pi_pos]
  conv_lhs => rw [he]
  rw [Complex.log_ofReal_mul Tpos (mul_ne_zero I_ne_zero hn),
    Complex.log_mul I_ne_zero hn harg, log_I, ofReal_log Tpos.le, add_assoc]

lemma uerr {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) :
    ‖log (1+u z)-u z‖ ≤ 1/10^24 := by
  have hu := u_norm hz h'
  have hn := norm_nonneg (u z)
  have ht : ‖u z‖ < 1 := by linarith
  apply (Complex.norm_log_one_add_sub_self_le ht).trans
  have hp : 0 < 1-‖u z‖ := by linarith
  have h1 : (1-‖u z‖)⁻¹ ≤ 2 := by rw [← one_div,div_le_iff₀ hp]; linarith
  have h2 : ‖u z‖^2 ≤ (1/10^12:ℝ)^2 := by gcongr
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖u z‖)]


lemma z_norm {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) (hi : z.im = T) :
    ‖z-1/2‖ ≤ 4*10^12 := by
  have hr : 0 ≤ z.re := by linarith
  have hc : ‖z‖ ≤ 3.5*10^12 := by
    conv_lhs => rw [decomp hi]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_I,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_pos Tpos,T]
    linarith
  apply (norm_sub_le _ _).trans
  norm_num
  linarith

lemma log_shift {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) (hi : z.im = T) :
    ‖(z-1/2)*log (1+u z) - ↑z.re‖ ≤ 1/10^10 := by
  have hT : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr Tpos.ne'
  have hu : ↑T * I * u z = ↑z.re := by
    rw [u, ofReal_div]
    field_simp
    ring_nf
    simp [I_sq]
  have hr : ‖(z.re:ℂ) - 1/2‖ ≤ 3 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ z.re)]
    norm_num
    linarith
  have he : (z-1/2)*log (1+u z) - ↑z.re =
      (z-1/2)*(log (1+u z)-u z) + ((z.re:ℂ)-1/2)*u z := by
    linear_combination ((u z) * (decomp hi)) + hu
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul (z_norm hz h' hi) (uerr hz h') (norm_nonneg _) (by norm_num)
  have h2 := mul_le_mul hr (u_norm hz h') (norm_nonneg _) (by norm_num)
  linarith


def angle (z : ℂ) : ℂ := π*z/2*I
def Delta (z : ℂ) := ↑(Real.log (2*π)) * z + angle z - logGamma z - W z

lemma delta_id {z : ℂ} (hi : z.im = T) :
    Delta z = -(logGamma z - ST z) - ((z-1/2)*log (1+u z) - ↑z.re) := by
  have hl : L = Real.log T - Real.log (2*π) := Real.log_div Tpos.ne' (by positivity)
  rw [Delta, W, angle, ST, log_expand hi, hl]
  push_cast
  linear_combination (1 - (Real.log T:ℂ) + ↑(Real.log (2*π))) * (decomp hi)

lemma delta_norm {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) (hi : z.im = T) :
    ‖Delta z‖ ≤ 1/10^9 := by
  rw [delta_id hi]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  linarith [stirling (by linarith : 0 < z.re) hi, log_shift hz h' hi]

lemma notodd {z : ℂ} (hi : z.im = T) (n : ℕ) : z ≠ 2*n+1 := by
  intro he
  rw [he] at hi
  norm_num [T] at hi

lemma correction {z : ℂ} (hz : 0 < z.re) (hi : z.im = T) :
    chi z * (1 + exp (2*angle z)) = E z * exp (Delta z) := by
  have hc : 1 + exp (2*angle z) = 2 * cos (π*z/2) * exp (angle z) := by
    rw [Complex.cos, show 2*angle z = angle z + angle z by ring, Complex.exp_add,
      neg_mul, Complex.exp_neg]
    unfold angle
    field_simp [Complex.exp_ne_zero]
    <;> ring
  have hr : (2*π : ℂ) ^ z = exp (↑(Real.log (2*π)) * z) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), ofReal_log (by positivity)]
    push_cast
    <;> rfl
  rw [hc, show chi z * (2 * cos (π*z/2) * exp (angle z)) =
    2 * (chi z * cos (π*z/2)) * exp (angle z) by ring, chi_mul_cos (notodd hi),
    hr, E, ← Complex.exp_add, show W z + Delta z = ↑(Real.log (2*π)) * z + angle z - logGamma z by unfold Delta; ring,
    Complex.exp_sub, Complex.exp_add, cexp_logGamma hz]
  ring


lemma small_term {z : ℂ} (hi : z.im = T) :
    ‖exp (2*angle z)‖ ≤ 1/10^10 := by
  have he : (2*angle z).re = -(π*T) := by
    simp [angle,hi]
    <;> ring
  rw [Complex.norm_exp, he, Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := Real.add_one_le_exp (π*T)
  unfold T at *
  linarith [Real.pi_gt_three]

lemma chi_error {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) (hi : z.im = T) :
    ‖chi z - E z‖ ≤ 1/10^8 * D z ∧ ‖chi z‖ ≤ 2*D z := by
  have hd := delta_norm hz h' hi
  have hex : ‖exp (Delta z) - 1‖ ≤ 2/10^9 :=
    (Complex.norm_exp_sub_one_le (by linarith : ‖Delta z‖ ≤ 1)).trans (by linarith)
  have he : chi z - E z = E z * (exp (Delta z) - 1) - chi z * exp (2*angle z) := by
    linear_combination correction (by linarith : 0 < z.re) hi
  have hle : ‖chi z - E z‖ ≤ D z*(2/10^9) + ‖chi z‖*(1/10^10) := by
    rw [he]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,normE]
    exact add_le_add (mul_le_mul_of_nonneg_left hex (Dpos z).le)
      (mul_le_mul_of_nonneg_left (small_term hi) (norm_nonneg _))
  have hh := norm_sub_norm_le (chi z) (E z)
  rw [normE] at hh
  constructor <;> linarith [Dpos z]

def S (z : ℂ) (m : ℕ) := ∑ n ∈ Finset.Icc 1 m, (n:ℂ)^(-z)
def B (z : ℂ) (m : ℕ) := ∑ n ∈ Finset.Icc 1 m, (n:ℂ)^(z-1)

lemma mirror_sum (z : ℂ) (m : ℕ) : B z m = conj (S (conj (1-z)) m) := by
  rw [B,S,map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  have harg : (n:ℂ).arg ≠ π := by
    rw [← ofReal_natCast, Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [show -(conj (1-z)) = conj (z-1) by simp,
    ← Complex.conj_cpow (n:ℂ) (z-1) harg]
  simp

lemma b_term {z : ℂ} (hz : 1/2 ≤ z.re) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 691008) :
    D z * ‖(n:ℂ)^(z-1)‖ ≤ 1 := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hQ := Qpos
  have hnQ : (n:ℝ) / Q ≤ 1 := by
    rw [div_le_one hQ]
    have : (n:ℝ) ≤ 691008 := by exact_mod_cast hn'
    linarith [qbig]
  rw [Complex.norm_natCast_cpow_of_pos (show 0 < n from hn), sub_re, one_re, dual_scale z hp]
  have ha := Real.rpow_le_one (by positivity : (0:ℝ) ≤ n / Q) hnQ (by linarith : 0 ≤ z.re - 1/2)
  have hb : (n:ℝ) ^ (-(1/2) : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr (show -(1/2:ℝ) ≤ 0 by norm_num)
  exact mul_le_one₀ hb (by positivity) ha


lemma b_bound {z : ℂ} (hz : 1/2 ≤ z.re) {m : ℕ} (hm : m ≤ 691008) :
    D z * ‖B z m‖ ≤ 691008 := by
  rw [B]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Dpos z).le).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _n ∈ Finset.Icc 1 m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact b_term hz (Finset.mem_Icc.mp hn).1 ((Finset.mem_Icc.mp hn).2.trans hm)
    _ = m := by simp [Nat.card_Icc]
    _ ≤ _ := by exact_mod_cast hm

lemma sine_primal {z : ℂ} (hi : z.im = T) {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℂ)^(-z)).im =
      Real.sin (-T * Real.log n) / Real.sqrt n *
        Real.exp (((1 - Real.log n / 27)-1) * (27*(z.re-1/2))) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  rw [← ofReal_natCast, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    ← ofReal_log hp.le, Complex.exp_im, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, zero_mul, sub_zero, add_zero, neg_im, neg_re, hi,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, div_eq_mul_inv (Real.sin _), ← Real.exp_neg,
    mul_assoc (Real.sin _), ← Real.exp_add, mul_comm (Real.exp _)]
  congr 2 <;> ring

lemma sine_dual {z : ℂ} (hi : z.im = T) {n : ℕ} (hn : 1 ≤ n) :
    (E z * (n:ℂ)^(z-1)).im =
      Real.sin (T*(1-L) + π/4 + T*Real.log n) / Real.sqrt n *
        Real.exp (((1 - (L-Real.log n)/27)-1) * (27*(z.re-1/2))) := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  rw [← ofReal_natCast, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'),
    ← ofReal_log hp.le, E, W, ← Complex.exp_add, Complex.exp_im]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    sub_im, sub_re, one_re, one_im, hi, zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp,
    div_eq_mul_inv (Real.sin _), ← Real.exp_neg,
    mul_assoc (Real.sin _), ← Real.exp_add, mul_comm (Real.exp _)]
  congr 2 <;> ring


lemma sine_sum {z : ℂ} (hi : z.im = T) (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m,
      (Real.sin (-T * Real.log n) / Real.sqrt n *
        Real.exp (((1 - Real.log n / 27)-1) * (27*(z.re-1/2))) +
      Real.sin (T*(1-L) + π/4 + T*Real.log n) / Real.sqrt n *
        Real.exp (((1 - (L-Real.log n)/27)-1) * (27*(z.re-1/2)))) =
      (S z m + E z * B z m).im := by
  rw [S, B, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := (Finset.mem_Icc.mp hn).1
  rw [add_im,sine_primal hi hn',sine_dual hi hn']


-- Keep the cutoff abstract while shifting the two contours.
lemma error_id {z : ℂ} (hi : z.im = T) (m : ℕ) (hm : (m:ℝ) + 1/2 = A) :
    S z m + E z * B z m - riemannZeta z =
      contourIntegral z A + chi z * conj (contourIntegral (conj (1-z)) A)
        + (E z - chi z) * B z m := by
  have hs := sum_cpow_neg_eq_contourIntegral_sub_contourIntegral z m
  have hb := sum_cpow_neg_eq_contourIntegral_sub_contourIntegral (conj (1-z)) m
  have he := riemannZeta_add_contourIntegral_add_chi_mul_mirror_eq_zero (notodd hi)
  rw [mirrorContourIntegral] at he
  rw [hm] at hs hb
  rw [mirror_sum, S, S, hs, hb, map_sub]
  linear_combination -he

lemma error_bound {z : ℂ} (hz : 1/2 ≤ z.re) (h' : z.re ≤ 2) (hi : z.im = T)
    (m : ℕ) (hm : (m:ℝ) + 1/2 = A) (hm' : m ≤ 691008) :
    ‖S z m + E z * B z m - riemannZeta z‖ ≤ 0.05 := by
  obtain ⟨h1,h2⟩ := chi_error hz h' hi
  have ht : (conj (1-z)).im = T := by simp [hi]
  have hb1 := integral_bound hi (by norm_num : (0:ℝ) ≤ 1) (main_pow hz)
  have hb2 := integral_bound ht (Dpos z).le (dual_pow hz h')
  have hb3 := b_bound hz hm'
  rw [error_id hi m hm]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_mul, norm_conj, norm_mul, norm_sub_rev (E z) (chi z)]
  have e1 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (B z m))
  have e2 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (contourIntegral (conj (1-z)) A))
  linarith

lemma result :
  let T : ℝ := 3000175332800
  let L := Real.log (T/(2*Real.pi))
  let a := fun n : ℕ => Real.sin (-T * Real.log n) / Real.sqrt n
  let b := fun n : ℕ => Real.sin (T*(1-L) + Real.pi/4 + T*Real.log n) / Real.sqrt n
  let r := fun n : ℕ => 1 - Real.log n / 27
  let s := fun n : ℕ => 1 - (L-Real.log n) / 27
  ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 → z.im = T →
    let x := 27 * (z.re - 1/2)
    ∑ n ∈ Finset.Icc 1 691008, (a n * Real.exp ((r n-1)*x) +
      b n * Real.exp ((s n-1)*x)) ≤ (riemannZeta z).im + 0.05 := by
  intro _ _ _ _ _ _ z hz h' hi _
  have he := error_bound hz h' hi 691008 (by norm_num [A]) le_rfl
  have hh := (Complex.im_le_norm _).trans he
  rw [sub_im, sub_le_iff_le_add', ← sine_sum hi] at hh
  exact hh

end Height402
end


theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  exact Height402.result
