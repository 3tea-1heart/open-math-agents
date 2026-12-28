import OMAStatements.S_mo_469330
import Mathlib

/-
The operator construction below is adapted from
https://github.com/anthropics/formal-math/tree/main/isp-hilbert-spaces/Minimal
Changes: concatenated and scoped for single-file verification, removed unused
corollaries and audit commands, adapted proofs to the target Mathlib version.
isp-hilbert-spaces: a Lean 4 formalization of "A counterexample to the invariant subspace problem on l^2"
Copyright 2026 Anthropic, PBC

This product is licensed under the Apache License, Version 2.0 (see LICENSE).

The comments of the Lean files and the documents of this product quote statements and sentences of the paper named
above, which lies in this folder as paper.pdf with its LaTeX source paper.tex. The paper is included under the Apache
License, Version 2.0.

This product depends on, but does not include, Lean 4 (https://github.com/leanprover/lean4) and
mathlib4 with its standard dependency set, fetched by the build tool from their public repositories at the
revisions pinned in lake-manifest.json: batteries, aesop, Qq, ProofWidgets4, import-graph, LeanSearchClient and
plausible are released under the Apache License, Version 2.0; Cli (leanprover/lean4-cli) is released under the
MIT License (Copyright (c) 2021 mhuisi). None of these dependencies is included in this product, apart from
the short proofs listed below.

The following short proofs track proofs in mathlib4 (https://github.com/leanprover-community/mathlib4), which is
released under the Apache License, Version 2.0. Each carries the same credit in a comment at its place in the source,
and each mathlib4 file is named here with the notice it carries:
  - Minimal/Lemma2Split.lean: the proof of norm_mul_le_of_le tracks that of norm_mul_le_of_le in
    Mathlib/Analysis/Normed/Ring/Basic.lean:
      Copyright (c) 2018 Patrick Massot. All rights reserved.
      Released under Apache 2.0 license as described in the file LICENSE.
      Authors: Patrick Massot, Johannes Hölzl
  - Minimal/Slots.lean: the proof of le_of_sq_le tracks that of le_of_sq_le_sq in Mathlib/Algebra/Order/Ring/Abs.lean:
      Copyright (c) 2016 Jeremy Avigad. All rights reserved.
      Released under Apache 2.0 license as described in the file LICENSE.
      Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
  - Minimal/Lemma1.lean: the proof of descPochhammer_smeval_eq_prod tracks two proofs: its statement and induction
    track descPochhammer_eval_eq_prod_range in Mathlib/RingTheory/Polynomial/Pochhammer.lean:
      Copyright (c) 2020 Kim Morrison. All rights reserved.
      Released under Apache 2.0 license as described in the file LICENSE.
      Authors: Kim Morrison
    and its smeval rewrites track Polynomial.descPochhammer_smeval_eq_descFactorial in
    Mathlib/RingTheory/Binomial.lean:
      Copyright (c) 2023 Scott Carnahan. All rights reserved.
      Released under Apache 2.0 license as described in the file LICENSE.
      Authors: Scott Carnahan
  - Minimal/Limit.lean and Minimal/Main.lean: in Limit.lean, the proof of embed_e_orthonormal tracks that of
    HilbertBasis.orthonormal, and the proof of embed_single tracks the lp.single_smul step in that of
    HilbertBasis.hasSum_repr_symm; in Main.lean, the density step in the proof of ℓ2_separable tracks the proof of
    HilbertBasis.dense_span and the lp.hasSum_single and lp.single_smul steps in that of
    HilbertBasis.hasSum_repr_symm, and the orthonormality step in the proof of ℓ2_not_finiteDimensional tracks the
    proof of HilbertBasis.orthonormal; all in Mathlib/Analysis/InnerProductSpace/l2Space.lean:
      Copyright (c) 2022 Heather Macbeth. All rights reserved.
      Released under Apache 2.0 license as described in the file LICENSE.
      Authors: Heather Macbeth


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

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Blocks  (paper, §2 "Blocks and slots")

Paper, §2 (condensed): "A block is a pair (K, t): K a Hilbert space of finite dimension d ≥ 1, t nilpotent with a
cyclic vector e (so e, te, …, t^{d−1}e is a basis); ran t^k has dimension d − k and equals
ker t^{d-k}, and ℂ[t]v = ran t^k for v ∈ ran t^k ∖ ran t^{k+1} (B). Let I₁(t) = {A ∈ t²ℂ[t] : ‖A‖ ≤ 1}. Each A ∈ I₁(t) is uniquely p_A(t)t²
with p_A = Σ_{i<d-2} c_i z^i, and Σ(i+1)|c_i| is a norm on the finite-dimensional space t²ℂ[t]; L = L(t) ≥ 1
is the larger of 1 and its maximum on I₁(t). Since ‖X^k − Y^k‖ ≤ k‖X − Y‖ for contractions X, Y,
  ‖p_A(X)‖ ≤ L,  ‖p_A(X) − p_A(Y)‖ ≤ L‖X − Y‖,  ‖p_A(X)X² − p_A(Y)Y²‖ ≤ 2L‖X − Y‖.   (1)"

Lean: `IsBlock t d`, `Alg2 t` (= t²ℂ[t]), `I1 t`, the weights `l1 p = Σ|c_i|`, `ell p = Σ i|c_i|`
(so Σ(i+1)|c_i| = l1 p + ell p), `CoeffBound t L` and the constant `Lconst t` (= L(t)), and the
three inequalities (1) as `norm_aeval_le_of_coeff`, `norm_aeval_sub_le_of_coeff`,
`norm_aeval_X2_sub_le_of_coeff`, together with the intertwining form
`norm_aeval_intertwine` (‖p(A)W − W p(B)‖ ≤ ell p · ‖AW − WB‖) that the limit step uses.
What the proof uses of (B) is `IsBlock.reach`.
Uniqueness of p_A is not used and not proved.

-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section Block

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Paper: "t nilpotent with a cyclic vector" on a space of dimension `d`.  Lean: `t` has a cyclic
vector `x0` whose annihilator ideal is generated by `X ^ d` (this forces `finrank K = d`,
`IsBlock.finrank_eq`, and `t ^ d = 0`, `IsBlock.pow_eq_zero`). -/
def IsBlock (t : K →L[ℂ] K) (d : ℕ) : Prop :=
  ∃ x0 : K, (∀ ξ : K, ∃ f : ℂ[X], aeval t f x0 = ξ) ∧
    ∀ f : ℂ[X], aeval t f x0 = 0 ↔ X ^ d ∣ f

/-- Paper: the ideal `I(t) = t²ℂ[t]` — the polynomials in `t` divisible by `t²`. -/
def Alg2 (t : K →L[ℂ] K) : Set (K →L[ℂ] K) :=
  {A | ∃ f : ℂ[X], A = aeval t (X ^ 2 * f)}

/-- Paper: `I₁(t) = {A ∈ t²ℂ[t] : ‖A‖ ≤ 1}`. -/
def I1 (t : K →L[ℂ] K) : Set (K →L[ℂ] K) := {A | A ∈ Alg2 t ∧ ‖A‖ ≤ 1}

/-- `Σ |c_i|`. -/
def l1 (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖

/-- `Σ i |c_i|`.  So the paper's weight `Σ (i+1)|c_i|` is `l1 p + ell p`. -/
def ell (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, (j : ℝ) * ‖p.coeff j‖

/-- Paper, §2: Σ(i+1)|c_i| ≤ L on I₁(t), with L = L(t) ≥ 1. Here: every `A ∈ I₁(t)` is `p_A(t) t²`
with `Σ(i+1)|c_i| ≤ L`, and `1 ≤ L`. -/
def CoeffBound (t : K →L[ℂ] K) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ A ∈ I1 t, ∃ p : ℂ[X], A = aeval t (X ^ 2 * p) ∧ l1 p + ell p ≤ L

theorem mem_I1 {t A : K →L[ℂ] K} : A ∈ I1 t ↔ A ∈ Alg2 t ∧ ‖A‖ ≤ 1 := Iff.rfl

theorem l1_nonneg (p : ℂ[X]) : 0 ≤ l1 p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem ell_nonneg (p : ℂ[X]) : 0 ≤ ell p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

end Block

/-! ## Weighted coefficient sums (technical) -/

/-- A weighted sum of the moduli of the coefficients. -/
private def wt (w : ℕ → ℝ) (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, w j * ‖p.coeff j‖

private theorem wt_eq_of_subset (w : ℕ → ℝ) (p : ℂ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    wt w p = ∑ j ∈ s, w j * ‖p.coeff j‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.1 hj, norm_zero, mul_zero]

private theorem wt_add_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) (p q : ℂ[X]) :
    wt w (p + q) ≤ wt w p + wt w q := by
  rw [wt_eq_of_subset w (p + q) (s := p.support ∪ q.support) Polynomial.support_add,
    wt_eq_of_subset w p (s := p.support ∪ q.support) Finset.subset_union_left,
    wt_eq_of_subset w q (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add, Polynomial.coeff_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw j)

private theorem wt_smul (w : ℕ → ℝ) (a : ℂ) (p : ℂ[X]) : wt w (a • p) = ‖a‖ * wt w p := by
  rw [wt_eq_of_subset w (a • p) (Polynomial.support_smul a p), wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_smul, norm_smul]
  ring

private theorem wt_sum_le {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) {ι : Type} (s : Finset ι)
    (a : ι → ℂ) (y : ι → ℂ[X]) :
    wt w (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * wt w (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (wt_add_le hw _ _).trans ?_
    rw [wt_smul]
    linarith

private theorem l1_eq_wt (p : ℂ[X]) : l1 p = wt (fun _ => 1) p := by
  simp [l1, wt]

private theorem ell_eq_wt (p : ℂ[X]) : ell p = wt (fun j => (j : ℝ)) p := rfl

private theorem l1_sum_le {ι : Type} (s : Finset ι) (a : ι → ℂ) (y : ι → ℂ[X]) :
    l1 (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * l1 (y i) := by
  simp only [l1_eq_wt]
  exact wt_sum_le (fun _ => zero_le_one) s a y

private theorem ell_sum_le {ι : Type} (s : Finset ι) (a : ι → ℂ) (y : ι → ℂ[X]) :
    ell (∑ i ∈ s, a i • y i) ≤ ∑ i ∈ s, ‖a i‖ * ell (y i) := by
  simp only [ell_eq_wt]
  exact wt_sum_le (fun _ => Nat.cast_nonneg _) s a y

/-- `ell (X² p) = Σ (i+2)|c_i| ≤ 2 Σ (i+1)|c_i|` — the bookkeeping behind the factor `2L` in the
third inequality of (1). -/
theorem ell_X2_mul_le (p : ℂ[X]) : ell (X ^ 2 * p) ≤ 2 * (l1 p + ell p) := by
  have hsupp : (X ^ 2 * p).support ⊆ p.support.map (addLeftEmbedding 2) := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hj
    split_ifs at hj with h
    · rw [Finset.mem_map]
      exact ⟨j - 2, Polynomial.mem_support_iff.2 hj, by simp [addLeftEmbedding]; omega⟩
    · exact absurd rfl hj
  rw [ell_eq_wt, wt_eq_of_subset _ _ hsupp, Finset.sum_map, l1, ell, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul', le_add_iff_nonneg_right, zero_le,
    ite_true, add_tsub_cancel_left]
  have := norm_nonneg (p.coeff j)
  push_cast
  nlinarith

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem zero_mem_Alg2 (T : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ Alg2 T :=
  ⟨0, by simp⟩

theorem zero_mem_I1 (T : E →L[ℂ] E) : (0 : E →L[ℂ] E) ∈ I1 T :=
  ⟨zero_mem_Alg2 T, by simp⟩

theorem add_mem_Alg2 {T S S' : E →L[ℂ] E} (h : S ∈ Alg2 T) (h' : S' ∈ Alg2 T) :
    S + S' ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := h'
  exact ⟨f + g, by rw [mul_add, map_add]⟩

theorem smul_mem_Alg2 {T S : E →L[ℂ] E} (a : ℂ) (h : S ∈ Alg2 T) : a • S ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨a • f, by rw [mul_smul_comm, map_smul]⟩

theorem aeval_mul_mem_Alg2 {T S : E →L[ℂ] E} (p : ℂ[X]) (h : S ∈ Alg2 T) :
    aeval T p * S ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨p * f, by rw [← map_mul, mul_left_comm]⟩

theorem mul_mem_Alg2 {T S S' : E →L[ℂ] E} (h : S ∈ Alg2 T) (h' : S' ∈ Alg2 T) :
    S * S' ∈ Alg2 T := by
  obtain ⟨f, rfl⟩ := h
  exact aeval_mul_mem_Alg2 _ h'

theorem sum_mem_Alg2 {T : E →L[ℂ] E} {ι : Type} (s : Finset ι) (S : ι → E →L[ℂ] E)
    (h : ∀ i ∈ s, S i ∈ Alg2 T) : ∑ i ∈ s, S i ∈ Alg2 T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_Alg2 T
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_Alg2 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `T ^ (k + 2) ∈ t²ℂ[t]`. -/
theorem pow_mem_Alg2 (T : E →L[ℂ] E) (k : ℕ) : T ^ (k + 2) ∈ Alg2 T :=
  ⟨X ^ k, by rw [← pow_add, add_comm, map_pow, aeval_X]⟩

private theorem aeval_eq_sum_supp (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval A p = ∑ j ∈ p.support, p.coeff j • A ^ j := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm

theorem norm_pow_le_one (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ih)

/-- `‖p(A)‖ ≤ Σ|c_i|` for a contraction `A`. -/
theorem norm_aeval_le (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (p : ℂ[X]) : ‖aeval A p‖ ≤ l1 p := by
  rw [aeval_eq_sum_supp, l1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one A hA j)

/-- Paper: "‖X^k − Y^k‖ ≤ k‖X − Y‖ for contractions", in the intertwining form
`‖A^j W − W B^j‖ ≤ j ‖A W − W B‖`. -/
theorem norm_pow_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (j : ℕ) :
    ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ j * ‖A ∘L W - W ∘L B‖ := by
  induction j with
  | zero =>
    have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by
      ext v
      simp
    rw [this]
    simp
  | succ j ih =>
    have e : (A ^ (j + 1)) ∘L W - W ∘L (B ^ (j + 1)) =
        A ∘L ((A ^ j) ∘L W - W ∘L (B ^ j)) + (A ∘L W - W ∘L B) ∘L (B ^ j) := by
      ext v
      simp [pow_succ']
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := ContinuousLinearMap.opNorm_comp_le A ((A ^ j) ∘L W - W ∘L (B ^ j))
    have h2 := ContinuousLinearMap.opNorm_comp_le (A ∘L W - W ∘L B) (B ^ j)
    have h3 := mul_le_of_le_one_left (norm_nonneg ((A ^ j) ∘L W - W ∘L (B ^ j))) hA
    have h4 := mul_le_of_le_one_right (norm_nonneg (A ∘L W - W ∘L B)) (norm_pow_le_one B hB j)
    push_cast
    linarith

/-- `‖p(A) W − W p(B)‖ ≤ (Σ i|c_i|) ‖A W − W B‖` for contractions `A`, `B`. -/
theorem norm_aeval_intertwine (A : E →L[ℂ] E) (B : F →L[ℂ] F) (W : F →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ ell p * ‖A ∘L W - W ∘L B‖ := by
  have e : aeval A p ∘L W - W ∘L aeval B p =
      ∑ j ∈ p.support, p.coeff j • ((A ^ j) ∘L W - W ∘L (B ^ j)) := by
    rw [aeval_eq_sum_supp, aeval_eq_sum_supp]
    ext v
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [e, ell, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  have := mul_le_mul_of_nonneg_left (norm_pow_intertwine A B W hA hB j) (norm_nonneg (p.coeff j))
  linarith

/-- `‖p(A) − p(B)‖ ≤ (Σ i|c_i|) ‖A − B‖` for contractions. -/
theorem norm_aeval_sub_le (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (p : ℂ[X]) :
    ‖aeval A p - aeval B p‖ ≤ ell p * ‖A - B‖ := by
  simpa using norm_aeval_intertwine A B (ContinuousLinearMap.id ℂ E) hA hB p

/-! ### Inequality (1) of the paper, for `p` with `Σ(i+1)|c_i| ≤ L` and contractions `X`, `Y`. -/

/-- (1), first: `‖p(X)‖ ≤ L`. -/
theorem norm_aeval_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) : ‖aeval A p‖ ≤ L :=
  (norm_aeval_le A hA p).trans (by linarith [ell_nonneg p])

/-- (1), second: `‖p(X) − p(Y)‖ ≤ L ‖X − Y‖`. -/
theorem norm_aeval_sub_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A B : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖aeval A p - aeval B p‖ ≤ L * ‖A - B‖ :=
  (norm_aeval_sub_le A B hA hB p).trans
    (mul_le_mul_of_nonneg_right (by linarith [l1_nonneg p]) (norm_nonneg _))

/-- (1), third: `‖p(X)X² − p(Y)Y²‖ ≤ 2L ‖X − Y‖`. -/
theorem norm_aeval_X2_sub_le_of_coeff {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L)
    (A B : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    ‖aeval A (X ^ 2 * p) - aeval B (X ^ 2 * p)‖ ≤ 2 * L * ‖A - B‖ :=
  (norm_aeval_sub_le A B hA hB _).trans
    (mul_le_mul_of_nonneg_right ((ell_X2_mul_le p).trans (by linarith)) (norm_nonneg _))

/-! ### Existence of `L(t)` by finite dimensionality -/

private theorem exists_bound_submodule [FiniteDimensional ℂ F] (W : Submodule ℂ F)
    (g : W →ₗ[ℂ] ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W, ‖g S‖ ≤ C * ‖(S : F)‖ :=
  ⟨‖LinearMap.toContinuousLinearMap g‖, ContinuousLinearMap.opNorm_nonneg _,
    fun S => (LinearMap.toContinuousLinearMap g).le_opNorm S⟩

/-- Equivalent form: a constant `L > 0` with `l1 y ≤ L‖S‖` and `ell y ≤ L‖S‖` for every
`S ∈ t²ℂ[t]` and a suitable representing `y`. -/
private theorem exists_coeffBound' [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    ∃ L : ℝ, 0 < L ∧ ∀ S ∈ Alg2 T, ∃ y : ℂ[X], S = aeval T (X ^ 2 * y) ∧
      l1 y ≤ L * ‖S‖ ∧ ell y ≤ L * ‖S‖ := by
  let φ : ℂ[X] →ₗ[ℂ] (E →L[ℂ] E) :=
    (aeval T).toLinearMap ∘ₗ LinearMap.mulLeft ℂ (X ^ 2 : ℂ[X])
  have hφ : ∀ y, φ y = aeval T (X ^ 2 * y) := fun _ => rfl
  let W := LinearMap.range φ
  let b := Module.finBasis ℂ W
  have hy : ∀ i, ∃ y, φ y = (b i : E →L[ℂ] E) := fun i => (b i).2
  choose y hy using hy
  have hC : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ S : W, ‖b.repr S i‖ ≤ C * ‖(S : E →L[ℂ] E)‖ := fun i =>
    exists_bound_submodule W (b.coord i)
  choose C hC0 hC using hC
  let N : Fin (finrank ℂ W) → ℝ := fun i => l1 (y i) + ell (y i)
  have hN0 : ∀ i, 0 ≤ N i := fun i => add_nonneg (l1_nonneg _) (ell_nonneg _)
  have hsum : 0 ≤ ∑ i, C i * N i := Finset.sum_nonneg fun i _ => mul_nonneg (hC0 i) (hN0 i)
  refine ⟨1 + ∑ i, C i * N i, by linarith, ?_⟩
  rintro S ⟨f, hf⟩
  have hS : S ∈ W := ⟨f, hf.symm⟩
  let a : Fin (finrank ℂ W) → ℂ := fun i => b.repr ⟨S, hS⟩ i
  have key : ∀ g : Fin (finrank ℂ W) → ℝ, (∀ i, 0 ≤ g i) → (∀ i, g i ≤ N i) →
      ∑ i, ‖a i‖ * g i ≤ (1 + ∑ i, C i * N i) * ‖S‖ := by
    intro g hg0 hg
    have h1 : ∑ i, ‖a i‖ * g i ≤ (∑ i, C i * N i) * ‖S‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h2 : ‖a i‖ ≤ C i * ‖S‖ := hC i ⟨S, hS⟩
      have h3 := mul_le_mul h2 (hg i) (hg0 i) (mul_nonneg (hC0 i) (norm_nonneg _))
      linarith
    have := norm_nonneg S
    linarith
  refine ⟨∑ i, a i • y i, ?_, ?_, ?_⟩
  · rw [← hφ, map_sum]
    simp only [map_smul, hy]
    have := congrArg W.subtype (b.sum_repr ⟨S, hS⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  · refine (l1_sum_le _ _ _).trans (key _ (fun i => l1_nonneg _) fun i => ?_)
    have := ell_nonneg (y i)
    simp only [N]
    linarith
  · refine (ell_sum_le _ _ _).trans (key _ (fun i => ell_nonneg _) fun i => ?_)
    have := l1_nonneg (y i)
    simp only [N]
    linarith

/-- Paper, §2: Σ(i+1)|c_i| is bounded on I₁(t); `L(t) ≥ 1` is such a bound. -/
theorem exists_coeffBound [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : ∃ L : ℝ, CoeffBound t L := by
  obtain ⟨L, hL, h⟩ := exists_coeffBound' t
  refine ⟨1 + 2 * L, by linarith, fun A hA => ?_⟩
  obtain ⟨y, hy, h1, h2⟩ := h A hA.1
  refine ⟨y, hy, ?_⟩
  have := mul_le_of_le_one_right hL.le hA.2
  linarith

/-- The constant `L(t) ≥ 1` of the paper (a choice). -/
def Lconst [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : ℝ := Classical.choose (exists_coeffBound t)

theorem Lconst_spec [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : CoeffBound t (Lconst t) :=
  Classical.choose_spec (exists_coeffBound t)

theorem one_le_Lconst [FiniteDimensional ℂ E] (t : E →L[ℂ] E) : 1 ≤ Lconst t := (Lconst_spec t).1

end

/-! ## One block: dimension, nilpotency, and "reach" inside a block -/

section OneBlock

variable {K : Type} [NormedAddCommGroup K] [NormedSpace ℂ K]

private theorem block_aeval_mul (T : K →L[ℂ] K) (f g : ℂ[X]) (x : K) :
    aeval T (f * g) x = aeval T f (aeval T g x) := by
  rw [map_mul]; rfl

private theorem block_pow_mul (T : K →L[ℂ] K) (k : ℕ) (g : ℂ[X]) (x : K) :
    aeval T (X ^ k * g) x = (T ^ k) (aeval T g x) := by
  rw [block_aeval_mul, map_pow, aeval_X]

private theorem block_aeval_eq_sum {T : K →L[ℂ] K} {q : ℕ} (hT : T ^ q = 0) (f : ℂ[X]) (x : K) :
    aeval T f x = ∑ a : Fin q, f.coeff a • (T ^ (a : ℕ)) x := by
  have h1 : aeval T f = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • T ^ a :=
    aeval_eq_sum_range' (by omega) T
  have h2 : ∑ a ∈ Finset.range q, f.coeff a • T ^ a
      = ∑ a ∈ Finset.range (f.natDegree + 1 + q), f.coeff a • T ^ a := by
    apply Finset.sum_subset
    · intro a ha
      simp only [Finset.mem_range] at ha ⊢
      omega
    · intro a _ ha
      simp only [Finset.mem_range, not_lt] at ha
      rw [pow_eq_zero_of_le ha hT, smul_zero]
  rw [h1, ← h2, Finset.sum_range (fun a => f.coeff a • T ^ a), _root_.sum_apply]
  rfl

/-- A block of size `d` satisfies `t ^ d = 0`. -/
theorem IsBlock.pow_eq_zero {T : K →L[ℂ] K} {q : ℕ} (h : IsBlock T q) : T ^ q = 0 := by
  obtain ⟨x0, hc, ha⟩ := h
  ext ξ
  obtain ⟨f, rfl⟩ := hc ξ
  rw [← block_pow_mul, (ha _).2 (dvd_mul_right _ _)]
  rfl

theorem span_pow_of_cyclic {T : K →L[ℂ] K} {q : ℕ} {x0 : K} (hT : T ^ q = 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X], aeval T f x0 = ξ) :
    Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤ := by
  rw [eq_top_iff]
  intro ξ _
  obtain ⟨f, rfl⟩ := hcyc ξ
  rw [block_aeval_eq_sum hT]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Paper, §2: "e, te, …, t^{d−1}e is a basis" — in particular `dim K = d`. -/
theorem IsBlock.finrank_eq {T : K →L[ℂ] K} {q : ℕ} (h : IsBlock T q) : finrank ℂ K = q := by
  have hT := h.pow_eq_zero
  obtain ⟨x0, hc, ha⟩ := h
  have hspan := span_pow_of_cyclic hT hc
  have hli : LinearIndependent ℂ (fun a : Fin q => (T ^ (a : ℕ)) x0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoef : ∀ a : Fin q,
        (∑ b : Fin q, monomial (b : ℕ) (g b) : ℂ[X]).coeff a = g a := by
      intro a
      rw [finsetSum_coeff, Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        rw [coeff_monomial, if_neg]
        exact fun h => hb (Fin.ext h)
      · simp
    have h0 : aeval T (∑ b : Fin q, monomial (b : ℕ) (g b) : ℂ[X]) x0 = 0 := by
      rw [block_aeval_eq_sum hT]
      simp only [hcoef]
      exact hg
    have hd := X_pow_dvd_iff.1 ((ha _).1 h0)
    intro a
    rw [← hcoef a]
    exact hd a a.2
  have := finrank_eq_card_basis (Basis.mk hli hspan.ge)
  simpa using this

theorem isBlock_of_cyclic [FiniteDimensional ℂ K] {T : K →L[ℂ] K} {q : ℕ} {x0 : K}
    (hfin : finrank ℂ K = q) (hT : T ^ q = 0)
    (hcyc : ∀ ξ : K, ∃ f : ℂ[X], aeval T f x0 = ξ) : IsBlock T q := by
  have hspan := span_pow_of_cyclic hT hcyc
  have hli : LinearIndependent ℂ (fun a : Fin q => (T ^ (a : ℕ)) x0) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp [hfin])
  refine ⟨x0, hcyc, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rw [block_aeval_eq_sum hT] at hf
    have := Fintype.linearIndependent_iff.1 hli (fun a => f.coeff a) hf
    exact X_pow_dvd_iff.2 fun a ha => this ⟨a, ha⟩
  · rintro ⟨g, rfl⟩
    rw [block_pow_mul, hT]
    rfl

/-- Paper, §2, fact (B) ("ℂ[t]v = ran t^k", with "ran t^k = ker t^{d−k}"), used in Lemma 3.2(b),
in the form the proof consumes: if `ξ ∉ ran T^k`, `T^k v = 0` and `2k + 1 ≤ Q`, then
`T²ℂ[T] ξ ∋ v` (because `ℂ[T]ξ = ran T^j` with `j < k`, so `T²ℂ[T]ξ = ran T^{j+2} ⊇ ran T^{Q−k}
= ker T^k`). -/
theorem IsBlock.reach {T : K →L[ℂ] K} {Q : ℕ} (h : IsBlock T Q) (k : ℕ) (hk : 2 * k + 1 ≤ Q)
    (ξ v : K) (hξ : ∀ w : K, (T ^ k) w ≠ ξ) (hv : (T ^ k) v = 0) :
    ∃ S ∈ Alg2 T, S ξ = v := by
  obtain ⟨x0, hc, ha⟩ := h
  obtain ⟨f, rfl⟩ := hc ξ
  obtain ⟨p, rfl⟩ := hc v
  have hf : f ≠ 0 := by
    rintro rfl
    exact hξ 0 (by simp)
  obtain ⟨l, g, hg, rfl⟩ := WfDvdMonoid.max_power_factor hf (irreducible_X (R := ℂ))
  have hl : l < k := by
    by_contra hlk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlk)
    apply hξ (aeval T (X ^ m * g) x0)
    rw [← block_pow_mul, pow_add, mul_assoc]
  rw [← block_pow_mul, ha] at hv
  obtain ⟨m, rfl⟩ : ∃ m, Q = k + (l + 2 + m) := ⟨Q - k - (l + 2), by omega⟩
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)] at hv
  obtain ⟨p', rfl⟩ := hv
  have hcop : IsCoprime ((X : ℂ[X]) ^ (k + (l + 2 + m))) g :=
    ((irreducible_X (R := ℂ)).coprime_iff_not_dvd.2 hg).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨aeval T (X ^ 2 * (X ^ m * p' * b)), ⟨_, rfl⟩, ?_⟩
  rw [← block_aeval_mul, ← sub_eq_zero, ← _root_.sub_apply, ← map_sub, ha]
  refine ⟨-(a * (X ^ (l + 2 + m) * p')), ?_⟩
  linear_combination (X ^ (l + 2 + m) * p') * hab

end OneBlock

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Notation on `K^D`  (paper, §2, last paragraph)

Paper, §2 (condensed): "On K^D write v = (v_0, …, v_{D−1}), [b]_j for b in slot j, V⁻v = √2 v_0, V⁺v = √2 v_{D−1},
and E₋, E₊ for the projections onto the first and last slot."

Lean: `Pw d K` is the Hilbert sum of `D = d + 1` copies of `K` (`PiLp 2`), slots indexed by
`Fin (d + 1)`, slot `0` first and `Fin.last d` last.  `prj j` is `v ↦ v_j`, `sing j` is `b ↦ [b]_j`,
`coord A` is the block-diagonal operator `(A_j)_j`, `lift d A = A ⊗ 1`, `shift` is `[b]_j ↦ [b]_{j+1}`,
`Vminus = √2 • prj 0`, `Vplus = √2 • prj (Fin.last d)`, `Eminus`/`Eplus` the slot projections as
operators on `Pw d K`, `Vmap b = ([b]_0 + [b]_{D−1})/√2` (the embedding `K ⊂ K^D` of the
Construction), and `sepOp d Ap Am = Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap` (the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` of
Lemma 3.2(c); mind the argument order: plus first).
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- The Hilbert sum of `d + 1` copies of `K`: the paper's `K^D` with `D = d + 1`. -/
abbrev Pw (d : ℕ) (K : Type) : Type := PiLp 2 (fun _ : Fin (d + 1) => K)

section Next

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- `v ↦ v_j`. -/
def prj (t : Fin (d + 1)) : Pw d K →L[ℂ] K := PiLp.proj 2 (fun _ : Fin (d + 1) => K) t

/-- An operator into `Pw d K` from its coordinates. -/
def mkPi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (B : Fin (d + 1) → E →L[ℂ] K) :
    E →L[ℂ] Pw d K :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (d + 1) => K)).symm :
      (Fin (d + 1) → K) →L[ℂ] Pw d K) ∘L ContinuousLinearMap.pi B

/-- `b ↦ [b]_j`: `b` in slot `j`. -/
def sing (t : Fin (d + 1)) : K →L[ℂ] Pw d K :=
  mkPi (fun s => if s = t then ContinuousLinearMap.id ℂ K else 0)

/-- The block-diagonal operator `(coord A v)_j = A_j v_j`. -/
def coord (A : Fin (d + 1) → K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => A t ∘L prj t)

/-- `A ⊗ 1`: `A` in every slot. -/
def lift (d : ℕ) (A : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun _ => A)

/-- The slot shift `(shift v)_0 = 0`, `(shift v)_{j+1} = v_j` (so `[b]_j ↦ [b]_{j+1}`,
`[b]_{D-1} ↦ 0`). -/
def shift (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  mkPi (fun t => Fin.cases 0 (fun s : Fin d => prj s.castSucc) t)

/-- The scalar `1/√2` as a complex number. -/
def isq2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The scalar `√2` as a complex number. -/
def sq2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- Paper: `V⁻ v = √2 v_0`. -/
def Vminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj 0

/-- Paper: `V⁺ v = √2 v_{D−1}`. -/
def Vplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Pw d K →L[ℂ] K :=
  sq2 • prj (Fin.last d)

/-- Paper: `E₋`, the projection onto the first slot. -/
def Eminus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = 0 then 1 else 0)

/-- Paper: `E₊`, the projection onto the last slot. -/
def Eplus (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then 1 else 0)

/-- The Construction's embedding `b ↦ ([b]_0 + [b]_{D−1})/√2`. -/
def Vmap (d : ℕ) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : K →L[ℂ] Pw d K :=
  isq2 • (sing 0 + sing (Fin.last d))

/-- `Am ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ Ap`: `Ap` in the last slot, `Am` in slot `0`, zero elsewhere. -/
def sepOp (d : ℕ) (Ap Am : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => if t = Fin.last d then Ap else if t = 0 then Am else 0)

@[simp] theorem prj_apply (t : Fin (d + 1)) (ξ : Pw d K) : prj t ξ = ξ t := rfl

@[simp] theorem mkPi_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : Fin (d + 1) → E →L[ℂ] K) (x : E) (t : Fin (d + 1)) : mkPi B x t = B t x := rfl

theorem sing_apply (t s : Fin (d + 1)) (v : K) : sing t v s = if s = t then v else 0 := by
  unfold sing
  rw [mkPi_apply]
  split_ifs <;> rfl

@[simp] theorem sing_apply_self (t : Fin (d + 1)) (v : K) : sing t v t = v := by
  simp [sing_apply]

theorem sing_apply_ne {t s : Fin (d + 1)} (h : s ≠ t) (v : K) : sing t v s = 0 := by
  simp [sing_apply, h]

@[simp] theorem coord_apply (A : Fin (d + 1) → K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    coord A ξ t = A t (ξ t) := rfl

@[simp] theorem lift_apply (A : K →L[ℂ] K) (ξ : Pw d K) (t : Fin (d + 1)) :
    lift d A ξ t = A (ξ t) := rfl

@[simp] theorem shift_apply_zero (ξ : Pw d K) : shift d K ξ 0 = 0 := rfl

@[simp] theorem shift_apply_succ (ξ : Pw d K) (s : Fin d) :
    shift d K ξ s.succ = ξ s.castSucc := rfl

theorem Vmap_apply (v : K) (t : Fin (d + 1)) :
    Vmap d K v t = isq2 • (sing 0 v t + sing (Fin.last d) v t) := rfl

@[simp] theorem Vminus_apply (ξ : Pw d K) : Vminus d K ξ = sq2 • ξ 0 := rfl

@[simp] theorem Vplus_apply (ξ : Pw d K) : Vplus d K ξ = sq2 • ξ (Fin.last d) := rfl

theorem coord_mul (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A * coord B = coord (fun t => A t * B t) := rfl

theorem coord_add (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A + coord B = coord (fun t => A t + B t) := rfl

theorem coord_sub (A B : Fin (d + 1) → K →L[ℂ] K) :
    coord A - coord B = coord (fun t => A t - B t) := rfl

theorem coord_smul (a : ℂ) (A : Fin (d + 1) → K →L[ℂ] K) :
    a • coord A = coord (fun t => a • A t) := rfl

theorem coord_congr {A B : Fin (d + 1) → K →L[ℂ] K} (h : ∀ t, A t = B t) : coord A = coord B := by
  rw [show A = B from funext h]

theorem lift_mul (A B : K →L[ℂ] K) : lift d (A * B) = lift d A * lift d B := rfl

theorem lift_one : lift d (1 : K →L[ℂ] K) = 1 := rfl

theorem lift_zero : lift d (0 : K →L[ℂ] K) = 0 := rfl

theorem lift_sub (A B : K →L[ℂ] K) : lift d (A - B) = lift d A - lift d B := rfl

theorem lift_pow (A : K →L[ℂ] K) (n : ℕ) : lift d A ^ n = lift d (A ^ n) := by
  induction n with
  | zero => simp [lift_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, lift_mul]

theorem aeval_lift (A : K →L[ℂ] K) (p : ℂ[X]) : aeval (lift d A) p = lift d (aeval A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, lift_pow, ← Algebra.smul_def, ← Algebra.smul_def]
    rfl

/-! ### Norms and inner products on `Pw d K` -/

theorem zero_ne_last (hd : 1 ≤ d) : (0 : Fin (d + 1)) ≠ Fin.last d := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

omit [InnerProductSpace ℂ K] in
theorem norm_sq_Pw (ξ : Pw d K) : ‖ξ‖ ^ 2 = ∑ t, ‖ξ t‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin (d + 1) => K) ξ

-- The following proof tracks that of `le_of_sq_le_sq` in Mathlib,
-- Mathlib/Algebra/Order/Ring/Abs.lean:
--   Copyright (c) 2016 Jeremy Avigad. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro
theorem le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_le_of_sq_le_sq h hb)

theorem norm_isq2_sq : ‖isq2‖ ^ 2 = 1 / 2 := by
  unfold isq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem norm_sq2 : ‖sq2‖ = Real.sqrt 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem norm_sq2_sq : ‖sq2‖ ^ 2 = 2 := by
  rw [norm_sq2, Real.sq_sqrt (by norm_num)]

theorem sq2_mul_isq2 : sq2 * isq2 = 1 := by
  unfold sq2 isq2
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity)]
  simp

theorem finrank_Pw [FiniteDimensional ℂ K] : finrank ℂ (Pw d K) = finrank ℂ K * (d + 1) := by
  rw [(WithLp.linearEquiv 2 ℂ (Fin (d + 1) → K)).finrank_eq, Module.finrank_pi_fintype]
  simp [mul_comm]

omit [InnerProductSpace ℂ K] in
theorem norm_apply_le (ξ : Pw d K) (t : Fin (d + 1)) : ‖ξ t‖ ≤ ‖ξ‖ :=
  PiLp.norm_apply_le ξ t

theorem norm_coord_le (A : Fin (d + 1) → K →L[ℂ] K) (C : ℝ) (hA : ∀ t, ‖A t‖ ≤ C) :
    ‖coord A‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [mul_pow, norm_sq_Pw, norm_sq_Pw, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [coord_apply, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _))

theorem norm_lift_le (A : K →L[ℂ] K) : ‖lift d A‖ ≤ ‖A‖ :=
  norm_coord_le _ _ fun _ => le_rfl

theorem norm_shift_le : ‖shift d K‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  refine le_of_sq_le (by positivity) ?_
  rw [one_mul, norm_sq_Pw, norm_sq_Pw, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [shift_apply_zero, shift_apply_succ, norm_zero]
  have := sq_nonneg ‖ξ (Fin.last d)‖
  linarith

theorem norm_prj_le (t : Fin (d + 1)) : ‖(prj t : Pw d K →L[ℂ] K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact norm_apply_le ξ t

theorem inner_sing (ζ : Pw d K) (t : Fin (d + 1)) (v : K) :
    ⟪ζ, sing t v⟫_ℂ = ⟪ζ t, v⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, inner_zero_right]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem norm_sing (t : Fin (d + 1)) (v : K) : ‖(sing t v : Pw d K)‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_single t]
  · rw [sing_apply_self]
  · intro s _ hs
    rw [sing_apply_ne hs, norm_zero]
    simp
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem Vmap_apply_zero (hd : 1 ≤ d) (v : K) : Vmap d K v 0 = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd), add_zero]

theorem Vmap_apply_last (hd : 1 ≤ d) (v : K) : Vmap d K v (Fin.last d) = isq2 • v := by
  rw [Vmap_apply, sing_apply_self, sing_apply_ne (zero_ne_last hd).symm, zero_add]

theorem Vmap_apply_ne {t : Fin (d + 1)} (h0 : t ≠ 0) (hl : t ≠ Fin.last d) (v : K) :
    Vmap d K v t = 0 := by
  rw [Vmap_apply, sing_apply_ne h0, sing_apply_ne hl]
  simp

/-- The embedding `b ↦ ([b]_0 + [b]_{D−1})/√2` is an isometry (`D ≥ 2`). -/
theorem norm_Vmap (hd : 1 ≤ d) (v : K) : ‖Vmap d K v‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_sq_Pw, Finset.sum_eq_add_of_mem 0 (Fin.last d) (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd)]
  · rw [Vmap_apply_zero hd, Vmap_apply_last hd, norm_smul, mul_pow, norm_isq2_sq]
    ring
  · intro c _ hc
    rw [Vmap_apply_ne hc.1 hc.2]
    simp

/-- Paper (3), first part: `V⁻ b = b` for `b` in the image of the embedding. -/
theorem Vminus_Vmap (hd : 1 ≤ d) (v : K) : Vminus d K (Vmap d K v) = v := by
  rw [Vminus_apply, Vmap_apply_zero hd, smul_smul, sq2_mul_isq2, one_smul]

/-- Paper (3), first part: `V⁺ b = b` for `b` in the image of the embedding. -/
theorem Vplus_Vmap (hd : 1 ≤ d) (v : K) : Vplus d K (Vmap d K v) = v := by
  rw [Vplus_apply, Vmap_apply_last hd, smul_smul, sq2_mul_isq2, one_smul]

theorem lift_Vmap (A : K →L[ℂ] K) (v : K) : lift d A (Vmap d K v) = Vmap d K (A v) := by
  refine PiLp.ext fun t => ?_
  rw [lift_apply, Vmap_apply, Vmap_apply]
  simp only [sing_apply, map_smul, map_add]
  split_ifs <;> simp

omit [InnerProductSpace ℂ K] in
theorem pyth_last_zero (hd : 1 ≤ d) (ξ : Pw d K) :
    ‖ξ (Fin.last d)‖ ^ 2 + ‖ξ 0‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_Pw, ← Finset.sum_pair (f := fun t => ‖ξ t‖ ^ 2) (zero_ne_last hd).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- Paper (3), second part: `½ (‖V⁻ v‖² + ‖V⁺ v‖²) ≤ ‖v‖²`. -/
theorem pyth_V (hd : 1 ≤ d) (ξ : Pw d K) :
    (‖Vminus d K ξ‖ ^ 2 + ‖Vplus d K ξ‖ ^ 2) / 2 ≤ ‖ξ‖ ^ 2 := by
  rw [Vminus_apply, Vplus_apply, norm_smul, norm_smul, mul_pow, mul_pow, norm_sq2_sq]
  have := pyth_last_zero hd ξ
  linarith

theorem norm_sepOp_le (Sp Sm : K →L[ℂ] K) (M : ℝ) (hp : ‖Sp‖ ≤ M) (hm : ‖Sm‖ ≤ M) :
    ‖sepOp d Sp Sm‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  refine norm_coord_le _ _ fun t => ?_
  split_ifs
  · exact hp
  · exact hm
  · rwa [norm_zero]

theorem inner_sepOp (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      ⟪ζ (Fin.last d), Sp (ξ (Fin.last d))⟫_ℂ + ⟪ζ 0, Sm (ξ 0)⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_add_of_mem (Fin.last d) 0 (Finset.mem_univ _)
    (Finset.mem_univ _) (zero_ne_last hd).symm]
  · unfold sepOp
    rw [coord_apply, coord_apply]
    simp only [ite_true, zero_ne_last hd, ite_false]
  · intro c _ hc
    unfold sepOp
    rw [coord_apply]
    simp [hc.1, hc.2]

/-- `⟪w, (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊) v⟫ = ½ ⟪V⁺ w, A₊ V⁺ v⟫ + ½ ⟪V⁻ w, A₋ V⁻ v⟫`: the operator
`A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` is `½ ((V⁻)* A₋ V⁻ + (V⁺)* A₊ V⁺)`, stated through inner products. -/
theorem inner_sepOp_V (hd : 1 ≤ d) (Sp Sm : K →L[ℂ] K) (ξ ζ : Pw d K) :
    ⟪ζ, sepOp d Sp Sm ξ⟫_ℂ =
      (⟪Vplus d K ζ, Sp (Vplus d K ξ)⟫_ℂ + ⟪Vminus d K ζ, Sm (Vminus d K ξ)⟫_ℂ) / 2 := by
  rw [inner_sepOp hd]
  simp only [Vplus_apply, Vminus_apply, map_smul, inner_smul_left, inner_smul_right]
  have hc : (starRingEnd ℂ) sq2 = sq2 := by unfold sq2; exact Complex.conj_ofReal _
  have hs : sq2 * sq2 = 2 := by
    unfold sq2; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [hc, ← mul_assoc, ← mul_assoc, hs]
  ring

theorem sepOp_add (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap + Bp) (Am + Bm) = sepOp d Ap Am + sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_add]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_sub (Ap Am Bp Bm : K →L[ℂ] K) :
    sepOp d (Ap - Bp) (Am - Bm) = sepOp d Ap Am - sepOp d Bp Bm := by
  unfold sepOp
  rw [coord_sub]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

theorem sepOp_smul (a : ℂ) (Ap Am : K →L[ℂ] K) :
    sepOp d (a • Ap) (a • Am) = a • sepOp d Ap Am := by
  unfold sepOp
  rw [coord_smul]
  refine coord_congr fun t => ?_
  split_ifs <;> simp

end Next

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Lemma 3.1 (multipliers) of the paper, by the paper's route

Paper: "**Lemma 3.1 (multipliers).** For d ≥ 1, τ ∈ (0, 1] there are D ≥ 2d + 1 and u_0 = −1,
u_{D−1} = 1, |u_j| ≤ τ otherwise, with ∏_j (1 − u_j z) ≡ 1 (mod z^d)."

Lean: `exists_multipliers q r hr : ∃ d, 2 * q ≤ d ∧ 1 ≤ d ∧ ∃ u : Fin (d + 1) → ℂ, u 0 = -1 ∧
u (Fin.last d) = 1 ∧ (∀ t, t ≠ 0 → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧ X ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1`,
i.e. the paper's statement with `D = d + 1`, `d = q`, `τ = r` (the hypotheses `d ≥ 1`, `τ ≤ 1` are not needed
in the statement: the proof runs the paper's argument with `τ = min r 1`, and `q = 0` is trivial).

The paper's argument, condensed (with `d` the order of vanishing, `τ ∈ (0,1]`):

> Let `g = 1 + Σ_{k=1}^{d-1} c_k z^k` be the truncation of `(1 - z²)^{-1/ν}`, so
> `|c_k| ≤ 1/ν` and `(1 - z²) g^ν ≡ 1`. Write `g = ∏ (1 - λ_i z)`. If `|λ_i| > τ` then
> `1 ≤ Σ |c_k| |λ_i|^{-k} < d τ^{-d} / ν ≤ 1` (the paper fixes `ν ≥ d τ^{-d}` in advance), a contradiction.
> Take `ν` copies of the `λ_i` and `2d - 1` zeros as the middle entries.

How each step is realised here (`q` is the paper's `d`, `r` its `τ`, and `d + 1` its `D`):

* `(1 + w)^{-1/ν}` is Mathlib's `PowerSeries.binomialSeries ℂ (-1/ν)`; additivity in the exponent
  gives `((1 + w)^{-1/ν})^ν · (1 + w) = 1` (`binomialSeries_inv_pow`). Its coefficients are
  `Ring.choose (-1/ν) k = (-1/ν)(-1/ν - 1)⋯(-1/ν - k + 1) / k!`, of absolute value `≤ 1/ν` for `k ≥ 1`
  (`norm_choose_le`).
* `G` is its truncation below degree `N`, so `G^ν (1 + w) ≡ 1 (mod w^N)` (`trunc_pow_mul`), and
  `g(z) := G(-z²)` — the truncation of `(1 - z²)^{-1/ν}` below degree `2N` — satisfies
  `g^ν (1 - z²) ≡ 1 (mod z^{2N})` (`gPoly_dvd`). We take `N = ⌊(q-1)/2⌋ + 1`, so that for `q ≥ 1`
  `g` is exactly the truncation below degree `q` and `2N ≥ q`. (For `q = 0`, where the paper's `g` would be
  empty, we still keep the constant term; the conclusion `X^0 ∣ _` is trivial anyway.)
* Over `ℂ` a polynomial with constant term `1` is `∏ (1 - ρ⁻¹ z)` over its roots `ρ`, with multiplicity
  (`eq_prod_one_sub_inv_roots`); the `λ_i` are the `ρ⁻¹`.
* If `g(ρ) = 0` and `|ρ⁻¹| > τ` then `1 = |Σ_{k≥1} c_k ρ^{2k}| ≤ Σ |c_k| τ^{-2k} ≤ N' τ^{-2N'} / ν`
  (`N' = N - 1` nonconstant terms), impossible once `ν > N' τ^{-2N'}` (`gPoly_inv_root_le`). This is the
  paper's "`1 ≤ Σ |c_m| |λ_i|^{-m} < d τ^{-d}/ν`" (`(number of terms) · (max |c_k|) · τ^{-(top degree)}`, up to the
  harmless slack `d - 1 ≤ d`). It uses `τ ≤ 1`; the target statement allows any `r > 0`, so we run the argument
  with `τ = min r 1`.
* Middle entries: `ν` copies of the `λ_i` (from `g^ν`) and `2q - 1` zeros; the end entries `-1, 1`
  supply `(1 + z)(1 - z) = 1 - z²`.
-/

open Polynomial

noncomputable section

namespace IspMinimal

/-! ### The coefficients of `(1 + w)^{-1/ν}`: `|c_k| ≤ 1/ν` -/

-- The following proof tracks two proofs in Mathlib. Its statement and induction track
-- `descPochhammer_eval_eq_prod_range`, in Mathlib/RingTheory/Polynomial/Pochhammer.lean:
--   Copyright (c) 2020 Kim Morrison. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Kim Morrison
-- Its `smeval` rewrites track `Polynomial.descPochhammer_smeval_eq_descFactorial`, in
-- Mathlib/RingTheory/Binomial.lean:
--   Copyright (c) 2023 Scott Carnahan. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Scott Carnahan
/-- `(descPochhammer ℤ n)(a) = ∏_{j<n} (a - j)`. -/
private theorem descPochhammer_smeval_eq_prod (a : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval a = ∏ j ∈ Finset.range n, (a - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, Finset.prod_range_succ]
    simp

private theorem prod_add_le_factorial (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ∏ j ∈ Finset.range n, (ε + j) ≤ n.factorial * ε := by
  induction n, hn using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ m hm ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    have hp : 0 ≤ ∏ j ∈ Finset.range m, (ε + (j : ℝ)) :=
      Finset.prod_nonneg fun j _ => by positivity
    calc (∏ j ∈ Finset.range m, (ε + (j : ℝ))) * (ε + m)
        ≤ (m.factorial * ε) * (m + 1) := mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ = (m + 1) * m.factorial * ε := by ring

/-- The paper's `|c_k| ≤ 1/ν`: for `k ≥ 1` the `k`-th coefficient of `(1 + w)^{-1/ν}` has absolute
value at most `1/ν`. -/
private theorem norm_choose_le (ν : ℕ) (hν : 1 ≤ ν) (n : ℕ) (hn : 1 ≤ n) :
    ‖Ring.choose (-(ν : ℂ)⁻¹) n‖ ≤ (ν : ℝ)⁻¹ := by
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hε1 : (ν : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hν1
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_prod, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast, norm_prod]
  have hterm : ∀ j ∈ Finset.range n, ‖(-(ν : ℂ)⁻¹ - (j : ℂ))‖ = (ν : ℝ)⁻¹ + j := by
    intro j _
    rw [show (-(ν : ℂ)⁻¹ - (j : ℂ)) = -((((ν : ℝ)⁻¹ + j : ℝ)) : ℂ) by push_cast; ring, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Finset.prod_congr rfl hterm, inv_mul_le_iff₀ (by positivity)]
  exact prod_add_le_factorial _ (by positivity) hε1 n hn

/-! ### `((1 + w)^{-1/ν})^ν (1 + w) = 1` and its truncation -/

private theorem binomialSeries_pow (a : ℂ) :
    ∀ m : ℕ, (PowerSeries.binomialSeries ℂ a) ^ m = PowerSeries.binomialSeries ℂ ((m : ℂ) * a)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, binomialSeries_pow a m, ← PowerSeries.binomialSeries_add]
    congr 1; push_cast; ring

/-- `h = (1 + w)^{-1/ν}` satisfies `h^ν (1 + w) = 1` as formal power series. -/
private theorem binomialSeries_inv_pow (ν : ℕ) (hν : ν ≠ 0) :
    (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹)) ^ ν * (1 + PowerSeries.X) = 1 := by
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  rw [binomialSeries_pow, mul_neg, mul_inv_cancel₀ hνC,
    show (1 + PowerSeries.X : PowerSeries ℂ) = PowerSeries.binomialSeries ℂ ((1 : ℕ) : ℂ) by
      rw [PowerSeries.binomialSeries_nat, pow_one],
    ← PowerSeries.binomialSeries_add]
  simp

/-- Polynomials whose power series agree below degree `n` are congruent modulo `X^n`. -/
private theorem X_pow_dvd_sub_of_trunc_eq {n : ℕ} {P Q : ℂ[X]}
    (h : PowerSeries.trunc n (P : PowerSeries ℂ) = PowerSeries.trunc n (Q : PowerSeries ℂ)) :
    (X : ℂ[X]) ^ n ∣ P - Q := by
  rw [X_pow_dvd_iff]
  intro d hd
  have := congrArg (fun p : ℂ[X] => p.coeff d) h
  simp only [PowerSeries.coeff_trunc, hd, ite_true, Polynomial.coeff_coe] at this
  rw [coeff_sub, this, sub_self]

/-- The truncation `G` of `(1 + w)^{-1/ν}` below degree `N` satisfies `G^ν (1 + w) ≡ 1 (mod w^N)`. -/
private theorem trunc_pow_mul (ν N : ℕ) (hν : ν ≠ 0) :
    (X : ℂ[X]) ^ N ∣
      (PowerSeries.trunc N (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹))) ^ ν * (1 + X) - 1 := by
  apply X_pow_dvd_sub_of_trunc_eq
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X]
  rw [← PowerSeries.trunc_trunc_mul, PowerSeries.trunc_trunc_pow, PowerSeries.trunc_trunc_mul,
    binomialSeries_inv_pow ν hν]

/-- Substituting `w = -z²`: if `w^N ∣ G^ν (1 + w) - 1` then `z^{2N} ∣ G(-z²)^ν (1 - z²) - 1`. -/
private theorem comp_neg_sq (ν N : ℕ) (G : ℂ[X]) (h : (X : ℂ[X]) ^ N ∣ G ^ ν * (1 + X) - 1) :
    (X : ℂ[X]) ^ (2 * N) ∣ (G.comp (-X ^ 2)) ^ ν * (1 - X ^ 2) - 1 := by
  obtain ⟨Q, hQ⟩ := h
  have hc := congrArg (fun p : ℂ[X] => p.comp (-X ^ 2)) hQ
  simp only [sub_comp, mul_comp, pow_comp, add_comp, one_comp, X_comp] at hc
  rw [← sub_eq_add_neg] at hc
  refine ⟨(-1) ^ N * Q.comp (-X ^ 2), ?_⟩
  rw [hc, neg_pow (X ^ 2 : ℂ[X]) N, pow_mul]
  ring

/-! ### `g`, the truncation of `(1 - z²)^{-1/ν}` -/

/-- `g(z) = Σ_{k ≤ N'} c_k (-z²)^k`: the truncation of `(1 - z²)^{-1/ν}` below degree `2N' + 1` (equivalently,
below degree `2N' + 2`). -/
private def gPoly (ν N' : ℕ) : ℂ[X] :=
  (PowerSeries.trunc (N' + 1) (PowerSeries.binomialSeries ℂ (-(ν : ℂ)⁻¹))).comp (-X ^ 2)

/-- The paper's `(1 - z²) g^ν ≡ 1`. -/
private theorem gPoly_dvd (ν N' : ℕ) (hν : ν ≠ 0) :
    (X : ℂ[X]) ^ (2 * (N' + 1)) ∣ gPoly ν N' ^ ν * (1 - X ^ 2) - 1 :=
  comp_neg_sq ν (N' + 1) _ (trunc_pow_mul ν (N' + 1) hν)

private theorem gPoly_eval (ν N' : ℕ) (z : ℂ) :
    (gPoly ν N').eval z =
      ∑ i ∈ Finset.range (N' + 1), Ring.choose (-(ν : ℂ)⁻¹) i * (-z ^ 2) ^ i := by
  rw [gPoly, eval_comp, eval_neg, eval_pow, eval_X, ← eval₂_id,
    PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

private theorem gPoly_coeff_zero (ν N' : ℕ) : (gPoly ν N').coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, gPoly_eval, Finset.sum_range_succ']
  simp

/-- If `Σ_{i ≤ N'} c_i w^i = 0` with `c_0 = 1`, `|c_i| ≤ ε` for `i ≥ 1`, and `|w| ≤ B` with `B ≥ 1`, then
`1 ≤ N' B^{N'} ε`. (The paper: `1 ≤ Σ |c_m| |λ_i|^{-m} < d τ^{-d} / ν`.) -/
private theorem one_le_of_root (N' : ℕ) (c : ℕ → ℂ) (ε B : ℝ) (hB : 1 ≤ B) (hc0 : c 0 = 1)
    (hc : ∀ i, 1 ≤ i → ‖c i‖ ≤ ε) (w : ℂ) (hw : ‖w‖ ≤ B)
    (hroot : ∑ i ∈ Finset.range (N' + 1), c i * w ^ i = 0) : 1 ≤ N' * B ^ N' * ε := by
  rw [Finset.sum_range_succ', hc0, pow_zero, one_mul] at hroot
  have hsum : ∑ i ∈ Finset.range N', c (i + 1) * w ^ (i + 1) = -1 := by
    linear_combination hroot
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hc 1 le_rfl)
  calc (1 : ℝ) = ‖∑ i ∈ Finset.range N', c (i + 1) * w ^ (i + 1)‖ := by rw [hsum]; simp
    _ ≤ ∑ i ∈ Finset.range N', ‖c (i + 1) * w ^ (i + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N', ε * B ^ N' := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, norm_pow]
      have hi' : i + 1 ≤ N' := Finset.mem_range.1 hi
      exact mul_le_mul (hc (i + 1) (Nat.le_add_left 1 i))
        ((pow_le_pow_left₀ (norm_nonneg w) hw (i + 1)).trans (pow_le_pow_right₀ hB hi'))
        (pow_nonneg (norm_nonneg w) _) hε
    _ = N' * B ^ N' * ε := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- The root bound: once `ν > N' τ^{-2N'}`, every root `ρ` of `g` has `|ρ⁻¹| ≤ τ`, i.e. every
`λ_i` in `g = ∏ (1 - λ_i z)` has `|λ_i| ≤ τ`. -/
private theorem gPoly_inv_root_le (ν N' : ℕ) (hν : 1 ≤ ν) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hlarge : (N' : ℝ) * (τ⁻¹ ^ 2) ^ N' < ν) (ρ : ℂ) (hρ : ρ ∈ (gPoly ν N').roots) :
    ‖ρ⁻¹‖ ≤ τ := by
  have hg0 : gPoly ν N' ≠ 0 := fun h => by simpa [h] using gPoly_coeff_zero ν N'
  have hroot : ∑ i ∈ Finset.range (N' + 1), Ring.choose (-(ν : ℂ)⁻¹) i * (-ρ ^ 2) ^ i = 0 := by
    rw [← gPoly_eval]
    exact (mem_roots hg0).1 hρ
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [Finset.sum_range_succ'] at hroot
    simp at hroot
  by_contra hlt
  rw [not_le, norm_inv] at hlt
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  have hρlt : ‖ρ‖ < τ⁻¹ := (lt_inv_comm₀ hτ0 hρn).1 hlt
  have hw : ‖-ρ ^ 2‖ ≤ τ⁻¹ ^ 2 := by
    rw [norm_neg, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hρlt.le 2
  have hB : 1 ≤ τ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hτ0).2 hτ1)
  have h1 := one_le_of_root N' (Ring.choose (-(ν : ℂ)⁻¹)) (ν : ℝ)⁻¹ (τ⁻¹ ^ 2) hB
    (Ring.choose_zero_right _) (fun i hi => norm_choose_le ν hν i hi) (-ρ ^ 2) hw hroot
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have h2 : (N' : ℝ) * (τ⁻¹ ^ 2) ^ N' * (ν : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hν0]
    exact hlarge
  linarith

/-! ### `g = ∏ (1 - λ_i z)` over `ℂ` -/

/-- Over `ℂ`, a polynomial with constant term `1` is the product of `1 - ρ⁻¹ X` over its roots `ρ`
(with multiplicity). -/
private theorem eq_prod_one_sub_inv_roots (p : ℂ[X]) (h0 : p.coeff 0 = 1) :
    p = (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
  have hp : p ≠ 0 := fun h => by simp [h] at h0
  have hne : ∀ ρ ∈ p.roots, ρ ≠ 0 := by
    intro ρ hρ hρ0
    rw [mem_roots hp, IsRoot.def, hρ0, ← coeff_zero_eq_eval_zero, h0] at hρ
    exact one_ne_zero hρ
  have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have h2 : (p.roots.map fun a => X - C a).prod
      = C (p.roots.map fun a => -a).prod * (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
    rw [map_multiset_prod C, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => ?_)
    simp only [Function.comp_apply]
    calc X - C a = -C a + C (a * a⁻¹) * X := by
          rw [mul_inv_cancel₀ (hne a ha), C_1, one_mul, neg_add_eq_sub]
      _ = C (-a) * (1 - C a⁻¹ * X) := by rw [C_mul, C_neg]; ring
  have h3 : ((p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod).coeff 0 = 1 := by
    rw [coeff_zero_multiset_prod]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.1 hf
    simp
  have h4 : p = C (p.leadingCoeff * (p.roots.map fun a => -a).prod)
      * (p.roots.map fun ρ => 1 - C ρ⁻¹ * X).prod := by
    rw [C_mul, mul_assoc, ← h2]
    exact h1.symm
  have h5 : p.leadingCoeff * (p.roots.map fun a => -a).prod = 1 := by
    have := congrArg (fun f : ℂ[X] => f.coeff 0) h4
    simp only [coeff_C_mul, h3, h0, mul_one] at this
    exact this.symm
  rw [h5, C_1, one_mul] at h4
  exact h4

/-! ### Products of factors `1 - v X` with `‖v‖ ≤ r` (bookkeeping) -/

/-- `p` is a product of factors `1 - v X` with `‖v‖ ≤ r`. -/
private def RootsGood (r : ℝ) (p : ℂ[X]) : Prop :=
  ∃ l : List ℂ, (∀ v ∈ l, ‖v‖ ≤ r) ∧ p = (l.map fun v => (1 - C v * X : ℂ[X])).prod

private theorem rootsGood_one (r : ℝ) : RootsGood r 1 := ⟨[], by simp, by simp⟩

private theorem rootsGood_mul {r : ℝ} {p q : ℂ[X]} (hp : RootsGood r p) (hq : RootsGood r q) :
    RootsGood r (p * q) := by
  obtain ⟨l, hl, rfl⟩ := hp
  obtain ⟨m, hm, rfl⟩ := hq
  refine ⟨l ++ m, ?_, by simp⟩
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · exact hl v h
  · exact hm v h

private theorem rootsGood_pow {r : ℝ} {p : ℂ[X]} (hp : RootsGood r p) (m : ℕ) :
    RootsGood r (p ^ m) := by
  induction m with
  | zero => simpa using rootsGood_one r
  | succ m ih => rw [pow_succ]; exact rootsGood_mul ih hp

private theorem rootsGood_multiset {r : ℝ} (s : Multiset ℂ) (hs : ∀ v ∈ s, ‖v‖ ≤ r) :
    RootsGood r (s.map fun v => (1 - C v * X : ℂ[X])).prod :=
  ⟨s.toList, fun v hv => hs v (Multiset.mem_toList.1 hv), by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]⟩

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1 (multipliers)** of the paper (`D = d + 1`, `d = q`, `τ = r`). -/
theorem exists_multipliers (q : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ d : ℕ, 2 * q ≤ d ∧ 1 ≤ d ∧ ∃ u : Fin (d + 1) → ℂ, u 0 = -1 ∧ u (Fin.last d) = 1 ∧
      (∀ t, t ≠ 0 → t ≠ Fin.last d → ‖u t‖ ≤ r) ∧
      (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1 := by
  -- The paper assumes `τ ≤ 1`; for a general `r > 0` run it with `τ = min r 1`.
  obtain ⟨τ, hτ0, hτ1, hτr⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ≤ r :=
    ⟨min r 1, lt_min hr one_pos, min_le_right _ _, min_le_left _ _⟩
  -- Keep the `N' + 1` terms of degree `< q` of the series in `z²` (`N' = ⌊(q-1)/2⌋`), so `2(N'+1) ≥ q`.
  obtain ⟨N', hqN⟩ : ∃ N' : ℕ, q ≤ 2 * (N' + 1) := ⟨(q - 1) / 2, by omega⟩
  -- `ν` large: `ν > N' τ^{-2N'}`.
  obtain ⟨ν, hν1, hlarge⟩ : ∃ ν : ℕ, 1 ≤ ν ∧ (N' : ℝ) * (τ⁻¹ ^ 2) ^ N' < ν := by
    refine ⟨⌊(N' : ℝ) * (τ⁻¹ ^ 2) ^ N'⌋₊ + 1, Nat.le_add_left 1 _, ?_⟩
    push_cast
    exact Nat.lt_floor_add_one _
  have hν0 : ν ≠ 0 := by omega
  -- `g = ∏ (1 - λ_i z)` with every `|λ_i| ≤ τ`.
  have hfac := eq_prod_one_sub_inv_roots (gPoly ν N') (gPoly_coeff_zero ν N')
  have hgood : RootsGood τ (gPoly ν N') := by
    have hmap : ((gPoly ν N').roots.map fun ρ => 1 - C ρ⁻¹ * X)
        = (((gPoly ν N').roots.map (·⁻¹)).map fun v => (1 - C v * X : ℂ[X])) := by
      rw [Multiset.map_map]; rfl
    rw [hfac, hmap]
    refine rootsGood_multiset _ fun v hv => ?_
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hv
    exact gPoly_inv_root_le ν N' hν1 τ hτ0 hτ1 hlarge ρ hρ
  -- `ν` copies of the `λ_i`: `g^ν`.
  obtain ⟨l, hl, hlprod⟩ := rootsGood_pow hgood ν
  -- Middle entries: those, and `2q - 1` zeros (which contribute factors `1`).
  obtain ⟨L, hLlen, hL, hLprod⟩ : ∃ L : List ℂ, 2 * q ≤ L.length + 1 ∧ (∀ v ∈ L, ‖v‖ ≤ r) ∧
      (L.map fun v => (1 - C v * X : ℂ[X])).prod = gPoly ν N' ^ ν := by
    refine ⟨l ++ List.replicate (2 * q - 1) 0, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]; omega
    · intro v hv
      rcases List.mem_append.1 hv with h | h
      · exact (hl v h).trans hτr
      · rw [List.eq_of_mem_replicate h]; simpa using hr.le
    · rw [hlprod]; simp
  -- `u = (-1, L, 1)` and `∏ (1 - u_j z) = (1 + z)(1 - z) g^ν ≡ 1 (mod z^q)`.
  refine ⟨L.length + 1, by omega, by omega,
    Fin.cons (-1) (Fin.snoc (α := fun _ => ℂ) (fun i : Fin L.length => L[i.1]) 1), ?_, ?_, ?_, ?_⟩
  · simp
  · rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
  · intro t
    refine Fin.cases ?_ (fun s => ?_) t
    · intro h; exact absurd rfl h
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · intro _ h; exact absurd (Fin.succ_last _) h
      · intro _ _
        rw [Fin.cons_succ, Fin.snoc_castSucc]
        exact hL _ (List.getElem_mem _)
  · rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_fun_getElem L (fun v => (1 - C v * X : ℂ[X])), hLprod]
    refine (pow_dvd_pow X hqN).trans ?_
    convert gPoly_dvd ν N' hν0 using 1
    rw [C_neg, C_1]
    ring

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/



/-!
# Lemma 3.2 (step) of the paper: the set-up of its proof (x, y, y^D = 0, the operator S), on which (a) rests

Paper, Lemma 3.2 and its proof (condensed): "**Lemma 3.2 (step).** Let (K, t) be a block of dimension d, L = L(t), τ > 0, ‖t‖ + τ ≤ 1. There are
D ≥ 3, a block (K^D, S) and µ > 0 with: (a) ‖S − t ⊗ 1‖ ≤ τ, hence ‖S‖ ≤ 1. (b) Reach. … (c) Split. …
*Proof.* Take D, u_j from Lemma 3.1, Q = dD, and commuting operators x = t ⊗ 1,
(yv)_j = u_j t v_j + τ v_{j−1} (v_{−1} = 0).
*y^D = 0.* y − u_i x maps {v_j = 0, j < i} into {v_j = 0, j ≤ i}, so ∏_i (y − u_i x) = 0; by Lemma 3.1 and
x^d = 0 this product is y^D. *The operator S.* With e cyclic for t, the span of g_ij = x^i y^j [e]_0 (i < d, j < D)
is invariant under x, y, contains slot 0, and (y − u_j x)[b]_j = τ[b]_{j+1}; so the g_ij are a
basis. Let R g_{d−1,j} = g_{0,j+1} (with g_{0,D} = 0), R g_ij = 0 otherwise, and S = x + εR with
ε > 0, ε‖R‖ ≤ τ. Then S^{i+dj}[e]_0 = ε^j g_ij, so (K^D, S) is a block and S^d = εy. (a) ‖S − x‖ = ε‖R‖ ≤ τ and
‖S‖ ≤ ‖t‖ + τ ≤ 1."

Lean, in this file:
* `x = lift d t` (from `Minimal.Slots`) and `yOp t u η = coord (j ↦ u_j • t) + η • shift`, so
  `(yOp t u η v)_j = u_j t v_j + η v_{j−1}`; the paper's `y` is `yOp t u τ`.  `yOp_commute`: x, y commute.
* `flagProd y x u i = (y − u_{i−1} x) ⋯ (y − u_0 x)`, `homogenise`: if `∏(1 − u_j z) ≡ 1 mod z^d` and
  `x^d = 0` then this product is `y^D`; `yOp_pow_eq_zero`: `y^D = 0` ("maps {v_j = 0, j < i} into
  {v_j = 0, j ≤ i}" is `flagProd_apply_eq_zero`).
* `span_lift_yOp`: the `g_ij = x^i y^j [e]_0` span `K^D`.
* `exists_chain` (abstract): for commuting nilpotents `x` (order d) and `y` (order D) on a space of
  dimension dD spanned by the `x^i y^j e`, the operator `R` with `R g_{d−1,j} = g_{0,j+1}`, `R g_ij = 0`
  otherwise, makes `S = x + εR` a block of size `dD` with `S^d = ε y`, for every `ε ≠ 0`.
* `exists_S`: assembled for `K^D`, together with the two facts used in (b):
  `(y^d v)_0 = 0` (`yOp_pow_apply_zero`) and `y^d [b]_{D−1} = 0` (`yOp_pow_sing_last`).
Part (a) proper (`‖S − x‖ ≤ τ` with `ε‖R‖ ≤ τ`, and `‖S‖ ≤ 1`) is concluded in `Minimal.Lemma2`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- The ordered product `(Φ - w (k-1) • T) * ... * (Φ - w 0 • T)`; with `Φ = y`, `T = x`, `w = u` this
is the paper's `∏_{i<k} (y − u_i x)`. -/
def flagProd {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (w : ℕ → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => (Φ - w k • T) * flagProd Φ T w k

section Y

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- The diagonal part `(u_j t)_j` of `y`, i.e. `t ⊗ diag(u)`. -/
def yDiag (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => u t • T)

/-- Paper: `(y v)_j = u_j t v_j + τ v_{j−1}` (`v_{−1} = 0`); here with a general complex weight `η` in
place of `τ`. -/
def yOp (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) : Pw d K →L[ℂ] Pw d K :=
  yDiag T u + η • shift d K

@[simp] theorem yDiag_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yDiag T u ξ t = u t • T (ξ t) := rfl

theorem yOp_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yOp T u η ξ t = u t • T (ξ t) + η • shift d K ξ t := rfl

end Y

/-- The homogenisation of `p` in degree `k`, evaluated at `(T, Φ)`. -/
private def homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (p : ℂ[X]) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j • (T ^ j * Φ ^ (k - j))

private theorem homog_step {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T)
    (p : ℂ[X]) (k : ℕ) (hp : p.coeff (k + 1) = 0) (c : ℂ) :
    (Φ - c • T) * homog Φ T p k = homog Φ T (p * (1 - C c * X)) (k + 1) := by
  have h1 : Φ * homog Φ T p k = homog Φ T p (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ _ (k + 1), hp, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_smul_comm, ← mul_assoc, (hc.pow_right j).eq, mul_assoc, ← pow_succ',
      Nat.succ_sub hj']
  have h2 : T * homog Φ T p k = homog Φ T (p * X) (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
    simp only [coeff_mul_X, mul_coeff_zero, coeff_X_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
  have h3 : p * (1 - C c * X) = p - C c * (p * X) := by ring
  rw [sub_mul, smul_mul_assoc, h1, h2, h3]
  unfold homog
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub, coeff_C_mul, sub_smul, mul_smul]

private theorem roots_natDegree_le (w : ℕ → ℂ) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - C (w i) * X : ℂ[X])).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    compute_degree

private theorem flagProd_eq_homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A)
    (hc : Commute Φ T) (w : ℕ → ℂ) (k : ℕ) :
    flagProd Φ T w k = homog Φ T (∏ i ∈ Finset.range k, (1 - C (w i) * X)) k := by
  induction k with
  | zero => simp [flagProd, homog]
  | succ k ih =>
    rw [flagProd, ih, Finset.prod_range_succ, homog_step Φ T hc]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (roots_natDegree_le w k))

theorem homogenise {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T) (q : ℕ)
    (hT : T ^ q = 0) (w : ℕ → ℂ) (n : ℕ)
    (hw : (X : ℂ[X]) ^ q ∣ (∏ k ∈ Finset.range n, (1 - C (w k) * X)) - 1) :
    flagProd Φ T w n = Φ ^ n := by
  rw [flagProd_eq_homog Φ T hc]
  generalize (∏ k ∈ Finset.range n, (1 - C (w k) * X : ℂ[X])) = P at hw
  rw [X_pow_dvd_iff] at hw
  have h1 : homog Φ T P n = homog Φ T 1 n := by
    unfold homog
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_ge j q with h | h
    · have := hw j h
      rw [coeff_sub, sub_eq_zero] at this
      rw [this]
    · rw [pow_eq_zero_of_le h hT]
      simp
  rw [h1]
  unfold homog
  rw [Finset.sum_range_succ']
  simp [coeff_one]


section NextAlg

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

theorem yOp_commute (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) :
    Commute (yOp T u η) (lift d T) := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, yOp_apply, lift_apply,
    lift_apply, yOp_apply, map_add, map_smul, map_smul]
  induction t using Fin.cases with
  | zero => simp
  | succ s => simp

/-- If `ζ` vanishes below `k` then its shift vanishes below `k + 1`. -/
private theorem shift_eq_zero (ζ : Pw d K) (k : ℕ) (h : ∀ s : Fin (d + 1), s.val < k → ζ s = 0)
    (s : Fin (d + 1)) (hs : s.val < k + 1) : shift d K ζ s = 0 := by
  induction s using Fin.cases with
  | zero => rfl
  | succ s =>
    rw [shift_apply_succ]
    apply h
    simp only [Fin.val_succ] at hs
    simp only [Fin.val_castSucc]
    omega

private theorem flagProd_apply_eq_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (w : ℕ → ℂ) (hw : ∀ s : Fin (d + 1), w s.val = u s) (k : ℕ) (ξ : Pw d K) :
    ∀ s : Fin (d + 1), s.val < k → flagProd (yOp T u η) (lift d T) w k ξ s = 0 := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have e : flagProd (yOp T u η) (lift d T) w (k + 1) ξ s =
        u s • T (flagProd (yOp T u η) (lift d T) w k ξ s)
          + η • shift d K (flagProd (yOp T u η) (lift d T) w k ξ) s
          - w k • T (flagProd (yOp T u η) (lift d T) w k ξ s) := rfl
    rw [e, shift_eq_zero _ k ih s hs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · rw [ih s h]; simp
    · rw [← h, hw s]; simp

theorem yOp_pow_eq_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) : yOp T u η ^ (d + 1) = 0 := by
  let w : ℕ → ℂ := fun k => if h : k < d + 1 then u ⟨k, h⟩ else 0
  have hw : ∀ s : Fin (d + 1), w s.val = u s := fun s => by simp only [w, dif_pos s.isLt]
  have h := homogenise (yOp T u η) (lift d T) (yOp_commute T u η) q
    (by rw [lift_pow, hT, lift_zero]) w (d + 1) (by
      rw [Finset.prod_range]
      simpa only [hw] using hu)
  rw [← h]
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  exact flagProd_apply_eq_zero T u η w hw (d + 1) ξ t t.isLt

private theorem yOp_pow_apply_zero' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) (n : ℕ) : (yOp T u η ^ n) ξ 0 = (u 0) ^ n • (T ^ n) (ξ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, yOp_apply, ih, shift_apply_zero, smul_zero,
      add_zero, map_smul, smul_smul, pow_succ' (u 0), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_apply_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) : (yOp T u η ^ q) ξ 0 = 0 := by
  rw [yOp_pow_apply_zero', hT]
  simp

private theorem yOp_sing_last (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (v : K) :
    yOp T u η (sing (Fin.last d) v) = sing (Fin.last d) (u (Fin.last d) • T v) := by
  refine PiLp.ext fun t => ?_
  have hs : shift d K (sing (Fin.last d) v) t = 0 := by
    induction t using Fin.cases with
    | zero => rfl
    | succ s => rw [shift_apply_succ, sing_apply_ne (Fin.castSucc_lt_last s).ne]
  rw [yOp_apply, hs, smul_zero, add_zero]
  by_cases h : t = Fin.last d
  · subst h; rw [sing_apply_self, sing_apply_self]
  · rw [sing_apply_ne h, sing_apply_ne h, map_zero, smul_zero]

private theorem yOp_pow_sing_last' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) (n : ℕ) : (yOp T u η ^ n) (sing (Fin.last d) v) =
      sing (Fin.last d) ((u (Fin.last d)) ^ n • (T ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, yOp_sing_last, map_smul T, smul_smul,
      pow_succ' (u _), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_sing_last (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) : (yOp T u η ^ q) (sing (Fin.last d) v) = 0 := by
  rw [yOp_pow_sing_last', hT]
  simp

/-- `Φ ^ i (sing 0 x0)` vanishes above `i` and equals `η ^ i • x0` at `i`. -/
private theorem yOp_pow_sing_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (x0 : K)
    (i : ℕ) : (∀ s : Fin (d + 1), i < s.val → (yOp T u η ^ i) (sing 0 x0) s = 0) ∧
      ∀ s : Fin (d + 1), s.val = i → (yOp T u η ^ i) (sing 0 x0) s = η ^ i • x0 := by
  induction i with
  | zero =>
    constructor
    · intro s hs
      rw [pow_zero, one_apply_eq_self]
      exact sing_apply_ne (by rintro rfl; simp at hs) _
    · intro s hs
      have : s = 0 := Fin.ext hs
      subst this
      simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h1 _ (by simp only [Fin.val_castSucc]; omega)]
        simp
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp at hs
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h2 _ (by simp only [Fin.val_castSucc]; omega), smul_smul,
          pow_succ' η]
        simp

private theorem sum_sing (ξ : Pw d K) : ∑ s, sing s (ξ s) = ξ := by
  refine PiLp.ext fun t => ?_
  have : (∑ s, sing s (ξ s) : Pw d K) t = ∑ s, (sing s (ξ s) : Pw d K) t :=
    map_sum (prj t) (fun s => (sing s (ξ s) : Pw d K)) Finset.univ
  rw [this, Finset.sum_eq_single t]
  · exact sing_apply_self _ _
  · intro s _ hs
    exact sing_apply_ne hs.symm _
  · simp

theorem span_lift_yOp (T : K →L[ℂ] K) (q : ℕ) (x0 : K)
    (hx0 : Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (hη : η ≠ 0) :
    Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) with hW
  have key : ∀ n : ℕ, ∀ i : Fin (d + 1), i.val = n → ∀ v : K, (sing i v : Pw d K) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have hgen : ∀ a : Fin q, (sing i ((T ^ (a : ℕ)) x0) : Pw d K) ∈ W := by
        intro a
        set ζ : Pw d K := (lift d T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0)) with hζ
        have hζW : ζ ∈ W := Submodule.subset_span ⟨(a, i), rfl⟩
        have hζs : ∀ s, ζ s = (T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0) s) := by
          intro s
          rw [hζ, lift_pow, lift_apply]
        have hrest : ∑ s ∈ Finset.univ.erase i, (sing s (ζ s) : Pw d K) ∈ W := by
          refine Submodule.sum_mem _ fun s hs => ?_
          have hne : s.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact ih s.val (hi ▸ h) s rfl _
          · rw [hζs, (yOp_pow_sing_zero T u η x0 i).1 s h, map_zero, map_zero]
            exact W.zero_mem
        have hsum := sum_sing ζ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have h1 : (sing i (ζ i) : Pw d K) ∈ W := by
          rw [eq_sub_of_add_eq hsum]
          exact W.sub_mem hζW hrest
        rw [hζs, (yOp_pow_sing_zero T u η x0 i).2 i rfl, map_smul, map_smul] at h1
        exact (W.smul_mem_iff (pow_ne_zero _ hη)).mp h1
      intro v
      have hv : v ∈ Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) := by
        rw [hx0]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact hgen a
      | zero => rw [map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  rw [eq_top_iff]
  intro ξ _
  rw [← sum_sing ξ]
  exact Submodule.sum_mem _ fun s _ => key s.val s rfl _


end NextAlg

/-- Paper, proof of Lemma 3.2, "The operator S", abstract core: "Let R g_{d−1,j} = g_{0,j+1}, R g_ij = 0
for i < d − 1 … S = x + εR … S^{i+dj}[e]_0 = ε^j g_ij … (K^D, S) is a block … S^d = εy."  Here `L` is
the paper's `x`, `Φ` is `y`, `q` is `d`, `e` is `[e]_0` and the basis is `b (a, i) = x^a y^i e`. -/
theorem exists_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D) (hc : Commute Φ L)
    (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (L + ε • R) (q * D) ∧ (L + ε • R) ^ q = ε • Φ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  -- (1)
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  refine ⟨R, fun ε hε => ?_⟩
  set T : E →L[ℂ] E := L + ε • R with hT
  have hTapp : ∀ v, T v = L v + ε • R v := fun v => rfl
  have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
    intro A n v
    rw [pow_succ']
    rfl
  -- (2)
  have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
    intro a i
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      rw [hpow, ih (by omega), hTapp, h1 a i (by omega), if_neg (by omega), smul_zero, add_zero,
        hpow]
  -- (3)
  have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
    intro i
    rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), if_pos rfl, ← hpow, hL]
    simp
  -- (4)
  have h4 : T ^ (r + 1) = ε • Φ := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rw [hb]
    change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
    have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
      rw [← h2 a i ha]
      change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
      rw [← pow_add, ← pow_add, add_comm]
    have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
      rw [hpow]
      change (Φ * L ^ a) _ = (L ^ a * Φ) _
      rw [(hc.pow_right a).eq]
    rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
  refine ⟨?_, h4⟩
  -- (5)
  have h5 : T ^ ((r + 1) * D) = 0 := by
    rw [pow_mul, h4, _root_.smul_pow, hΦ, smul_zero]
  -- (6)
  refine isBlock_of_cyclic (x0 := e) hfin h5 ?_
  let F : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval T f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨a, ha⟩, ⟨i, hi⟩⟩, rfl⟩
    refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
    rw [map_smul]
    change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, h4, _root_.smul_pow]
    change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
    rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
  intro ξ
  exact hF (Submodule.mem_top (x := ξ))


section Assemble

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- Paper, proof of Lemma 3.2 ("y^D = 0", "The operator S") assembled on `K^D`: given a block `(K, t)` of size `q`, multipliers `u` as in
Lemma 3.1 (with `D = d + 1 ≥ 2q + 1`… only the congruence is used here) and a weight `η ≠ 0`, there is
`R` such that for every `ε ≠ 0`, `S = x + εR` is a block of size `Q = q(d+1)` with `S^q = ε y`. -/
theorem exists_S (T : K →L[ℂ] K) (q : ℕ) (hT : IsBlock T q) (hq : 1 ≤ q)
    (u : Fin (d + 1) → ℂ) (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) (η : ℂ) (hη : η ≠ 0) :
    ∃ R : Pw d K →L[ℂ] Pw d K, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (lift d T + ε • R) (q * (d + 1)) ∧ (lift d T + ε • R) ^ q = ε • yOp T u η := by
  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq
  obtain ⟨x0, hcyc, -⟩ := hT
  exact exists_chain (lift d T) (yOp T u η) q (d + 1) hq (by omega)
    (yOp_commute T u η) (by rw [lift_pow, hT0, lift_zero]) (yOp_pow_eq_zero T q hT0 u η hu)
    (by rw [finrank_Pw, hfin]) (sing 0 x0)
    (span_lift_yOp T q x0 (span_pow_of_cyclic hT0 hcyc) u η hη)

end Assemble

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Lemma 3.2(b) of the paper: Reach

Paper, Lemma 3.2(b) and its proof (condensed): "(b) *Reach.* If ‖v‖, ‖w‖ ≤ 2 and ‖V⁻v‖, ‖V⁺w‖ ≥ ½, some A ∈ I₁(S) has Re⟨Av, w⟩ ≥ µ.
*Proof.* S^{d²} = ε^d y^d. As (yv)_0 = −t v_0, vectors in ran S^{d²} have v_0 = 0. As
y[b]_{D−1} = [tb]_{D−1}, the last slot lies in ker S^{d²} = ran S^{Q−d²}. If v_0 ≠ 0 then
ℂ[S]v = ran S^k with k ≤ d² − 1, so S²ℂ[S]v ⊇ ran S^{d²+1} ⊇ ran S^{Q−d²} ∋ [w_{D−1}]_{D−1}, using
Q − d² ≥ d² + d. Thus φ(v, w) = max_{A ∈ I₁(S)} Re⟨Av, w⟩ is positive on the set of pairs in (b);
it is continuous and that set is compact; let µ be the minimum of φ on it."

Lean:
* `qual_reach` — the algebra: if `v_0 ≠ 0` and `w_{D−1} ≠ 0` then some `A ∈ S²ℂ[S]` has
  `⟪w, A v⟫ ≠ 0` (indeed `A v = [w_{D−1}]_{D−1}`), via `IsBlock.reach` with `k = d²`,
  `(y^d v)_0 = 0` and `y^d [b]_{D−1} = 0`.
* `reach_of_qual` — the compactness: on the compact set
  `{(v, w) : ‖v‖ ≤ 2, ‖w‖ ≤ 2, ‖V⁻v‖ ≥ ½, ‖V⁺w‖ ≥ ½}` the open sets
  `U_n = {(v, w) : ∃ A ∈ I₁(S), Re⟪w, A v⟫ > 1/(n+1)}` increase and cover, so one of them covers;
  `µ := 1/(n+1)`.  (This replaces "let µ be the minimum of φ" by the
  equivalent finite-subcover argument; no maximum function φ is defined.)
Inner products: the paper's `Re⟨Av, w⟩` is Mathlib's `(⟪w, A v⟫_ℂ).re`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section Qual

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- Paper (b), the algebraic half: `v_0 ≠ 0`, `w_{D−1} ≠ 0` ⇒ some `A ∈ S²ℂ[S]` has `⟪w, Av⟫ ≠ 0`. -/
theorem qual_reach (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) (ξ ζ : Pw d K) (hξ : ξ 0 ≠ 0) (hζ : ζ (Fin.last d) ≠ 0) :
    ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, _root_.smul_pow]
  have hqd : 2 * (q * q) + 1 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q hd
    nlinarith
  obtain ⟨A, hA, hAξ⟩ := hB.reach (q * q) hqd ξ
    (sing (Fin.last d) (ζ (Fin.last d)))
    (fun w hw => hξ (by
      rw [← hw, hk, _root_.smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, _root_.smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  refine ⟨A, hA, ?_⟩
  rw [hAξ, inner_sing]
  exact fun h => hζ (inner_self_eq_zero.1 h)

end Qual

section Compact

private theorem rescale_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : E →L[ℂ] E} (hS : S ∈ Alg2 T) {ξ η : E} (hw : ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ S' ∈ I1 T, 0 < (⟪η, S' ξ⟫_ℂ).re := by
  set w := ⟪η, S ξ⟫_ℂ with hwdef
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact hw (by simp [hwdef])
  have hr : 0 < (‖w‖ * ‖S‖)⁻¹ := by positivity
  refine ⟨((((‖w‖ * ‖S‖)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) w) • S, ⟨smul_mem_Alg2 _ hS, ?_⟩, ?_⟩
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le]
    apply le_of_eq
    field_simp
  · rw [_root_.smul_apply, inner_smul_right, ← hwdef, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

/-- Paper (b), the compactness half, for a general finite-dimensional `E` with two maps `Pm, Pp`
(later `V⁻, V⁺`): if `Pm v ≠ 0, Pp w ≠ 0 ⇒ ∃ A ∈ T²ℂ[T], ⟪w, Av⟫ ≠ 0`, then there is `µ > 0` with:
`‖v‖, ‖w‖ ≤ 2`, `‖Pm v‖, ‖Pp w‖ ≥ ½` ⇒ `∃ A ∈ I₁(T), Re⟪w, Av⟫ ≥ µ`. -/
theorem reach_of_qual {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (Pm Pp : E →L[ℂ] F)
    (h : ∀ ξ η : E, Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ Alg2 T, ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ η : E, ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ I1 T, μ ≤ (⟪η, S ξ⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ S ∈ I1 T, 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro m n hmn z ⟨S, hS, hz⟩
    exact ⟨S, hS, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h2
      linarith
    obtain ⟨S, hS, hw⟩ := h _ _ h1' h2'
    obtain ⟨S', hS', hpos⟩ := rescale_phase hS hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩

end Compact

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Lemma 3.2(c) of the paper: Split

Paper, Lemma 3.2(c) and its proof (condensed): "(c) *Split.* For A± ∈ I₁(t) some G ∈ I₁(S) has ‖G − A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊‖ ≤ 24Lτ.
*Proof.* Let σ = E₊ − E₋, Z = xσ. Then ‖y − Z‖ ≤ 2τ, ‖y‖ ≤ 2, Z² ± xZ = 2x²E±. So
W± = ½(y² ± Sy) ∈ S²ℂ[S] (as y = S^d/ε) and ‖W± − x²E±‖ ≤ ½(6τ + 3τ). Put
G₀ = Σ± p_{A±}(S) W± and C = Σ± p_{A±}(x) x² E± = A₋ ⊕ 0 ⊕ ⋯ ⊕ A₊. By (1),
‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β := 12Lτ. As ‖C‖ ≤ 1, G = G₀/(1 + β) ∈ I₁(S) and ‖G − C‖ ≤ 24Lτ."

Lean: `split` below proves this statement, for any `S` with the properties that the proof of Lemma 3.2 provides (listed in
`split`'s docstring), with `sepOp d A₊ A₋` for `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` and the constant `24 * L * τ`,
following the same route: `sigma`, `Zop` (= xσ), `norm_y_sub_Z_le` (‖y − Z‖ ≤ 2τ), `norm_yOp_le_two`,
`Z_sq_add_smul_xZ` (Z² + eZx = 2x²E_e for e = ±1), `Wop`, `Wop_mem` (W± ∈ S²ℂ[S] from S^d = εy),
`norm_W_sub_le`, then `G₀`, `β = 12Lτ` and `G = G₀/(1+β)`.
The constants are the paper's: ‖y² − Z²‖ ≤ ‖y‖‖y − Z‖ + ‖y − Z‖‖Z‖ ≤ 6τ and
‖Sy − xZ‖ = ‖S(y − Z) + (S − x)Z‖ ≤ 2τ + τ = 3τ (using ‖S‖ ≤ 1 from (a)), so
‖W± − x²E±‖ ≤ ½(6τ + 3τ), each sign contributes (9/2 + 1)Lτ, and ‖G₀ − C‖ ≤ 11Lτ ≤ β = 12Lτ.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section NormAlgebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The following proof tracks that of `norm_mul_le_of_le` in Mathlib,
-- Mathlib/Analysis/Normed/Ring/Basic.lean:
--   Copyright (c) 2018 Patrick Massot. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Patrick Massot, Johannes Hölzl
theorem norm_mul_le_of_le {A B : E →L[ℂ] E} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem norm_smul_half (A : E →L[ℂ] E) : ‖(1 / 2 : ℂ) • A‖ = ‖A‖ / 2 := by
  rw [norm_smul]
  simp
  ring

/-- The norm computation of (c) in the abstract: the paper's "‖W± − x²E±‖ ≤ ½(6τ + 3τ)" for
`W = ½(y² + e Sy)` against `½(Z² + e xZ)`, from `‖y‖ ≤ 2, ‖Z‖ ≤ 1, ‖S‖ ≤ 1, ‖y − Z‖ ≤ 2τ, ‖S − x‖ ≤ τ`. -/
theorem norm_W_sub_aux (y Z S x : E →L[ℂ] E) (e : ℂ) (he : ‖e‖ = 1) (τ : ℝ)
    (hy : ‖y‖ ≤ 2) (hZ : ‖Z‖ ≤ 1) (hS1 : ‖S‖ ≤ 1) (hyZ : ‖y - Z‖ ≤ 2 * τ) (hS : ‖S - x‖ ≤ τ) :
    ‖(1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z))‖ ≤
      (6 * τ + 3 * τ) / 2 := by
  -- ‖y² − Z²‖ = ‖y(y − Z) + (y − Z)Z‖ ≤ 2·2τ + 2τ·1
  have h1 : ‖y * y - Z * Z‖ ≤ 6 * τ := by
    have : y * y - Z * Z = y * (y - Z) + (y - Z) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hy hyZ
    have k2 := norm_mul_le_of_le hyZ hZ
    linarith
  -- ‖Sy − xZ‖ = ‖S(y − Z) + (S − x)Z‖ ≤ 1·2τ + τ·1
  have h2 : ‖S * y - x * Z‖ ≤ 3 * τ := by
    have : S * y - x * Z = S * (y - Z) + (S - x) * Z := by rw [mul_sub, sub_mul]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have k1 := norm_mul_le_of_le hS1 hyZ
    have k2 := norm_mul_le_of_le hS hZ
    linarith
  have hid : (1 / 2 : ℂ) • (y * y + e • (S * y)) - (1 / 2 : ℂ) • (Z * Z + e • (x * Z)) =
      (1 / 2 : ℂ) • ((y * y - Z * Z) + e • (S * y - x * Z)) := by
    simp only [smul_add, smul_sub]
    abel
  rw [hid, norm_smul_half]
  have h3 : ‖y * y - Z * Z + e • (S * y - x * Z)‖ ≤ 6 * τ + 3 * τ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, one_mul]
    linarith
  linarith

/-- `A(W − W') + (A − B)W' = AW − BW'` with the corresponding norm bound. -/
theorem norm_mul_sub_mul_le (A B W W' : E →L[ℂ] E) {a c w δ : ℝ} (hA : ‖A‖ ≤ a)
    (hAB : ‖A - B‖ ≤ c) (hW : ‖W - W'‖ ≤ δ) (hW' : ‖W'‖ ≤ w) :
    ‖A * W - B * W'‖ ≤ a * δ + c * w := by
  have : A * W - B * W' = A * (W - W') + (A - B) * W' := by rw [mul_sub, sub_mul]; abel
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have k1 := norm_mul_le_of_le hA hW
  have k2 := norm_mul_le_of_le hAB hW'
  linarith

end NormAlgebra

section Split

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- `σ_j`: `+1` on the last slot, `−1` on slot 0, `0` elsewhere (the diagonal of `σ = E₊ − E₋`). -/
def sigma (d : ℕ) (j : Fin (d + 1)) : ℂ := if j = Fin.last d then 1 else if j = 0 then -1 else 0

/-- Paper: `Z = xσ`, i.e. `(Z v)_j = σ_j t v_j`. -/
def Zop (d : ℕ) (t : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K := coord (fun j => sigma d j • t)

/-- `x² E_s` for a slot `s`: `t²` in slot `s`, zero elsewhere. -/
def x2E (d : ℕ) (t : K →L[ℂ] K) (s : Fin (d + 1)) : Pw d K →L[ℂ] Pw d K :=
  coord (fun j => if j = s then t * t else 0)

/-- Paper: `W± = ½ (y² ± S y)`, with `e = ±1`. -/
def Wop (y S : Pw d K →L[ℂ] Pw d K) (e : ℂ) : Pw d K →L[ℂ] Pw d K :=
  (1 / 2 : ℂ) • (y * y + e • (S * y))

theorem sigma_last : sigma d (Fin.last d) = 1 := by
  unfold sigma; rw [if_pos rfl]

theorem sigma_zero (hd : 1 ≤ d) : sigma d 0 = -1 := by
  unfold sigma; rw [if_neg (zero_ne_last hd), if_pos rfl]

theorem sigma_other {j : Fin (d + 1)} (hl : j ≠ Fin.last d) (h0 : j ≠ 0) : sigma d j = 0 := by
  unfold sigma; rw [if_neg hl, if_neg h0]

omit [FiniteDimensional ℂ K] in
theorem Zop_eq (hd : 1 ≤ d) (t : K →L[ℂ] K) : Zop d t = lift d t * (Eplus d K - Eminus d K) := by
  unfold Zop lift Eplus Eminus
  rw [coord_sub, coord_mul]
  refine coord_congr fun j => ?_
  by_cases hl : j = Fin.last d
  · subst hl
    rw [sigma_last, if_pos rfl, if_neg (zero_ne_last hd).symm, sub_zero, mul_one, one_smul]
  · by_cases h0 : j = 0
    · subst h0
      rw [sigma_zero hd, if_neg hl, if_pos rfl, zero_sub, mul_neg, mul_one, neg_one_smul]
    · rw [sigma_other hl h0, if_neg hl, if_neg h0, sub_zero, mul_zero, zero_smul]

theorem norm_sigma_le_one (j : Fin (d + 1)) : ‖sigma d j‖ ≤ 1 := by
  unfold sigma; split_ifs <;> simp

/-- `σ_j² + σ_j = 2·[j = last]`. -/
theorem sigma_rel_plus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + 1 * sigma d j = if j = Fin.last d then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, if_pos rfl]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, if_neg hl]; norm_num
    · rw [sigma_other hl h0, if_neg hl]; norm_num

/-- `σ_j² − σ_j = 2·[j = 0]`. -/
theorem sigma_rel_minus (hd : 1 ≤ d) (j : Fin (d + 1)) :
    sigma d j ^ 2 + (-1) * sigma d j = if j = 0 then 2 else 0 := by
  by_cases hl : j = Fin.last d
  · subst hl; rw [sigma_last, if_neg (zero_ne_last hd).symm]; norm_num
  · by_cases h0 : j = 0
    · subst h0; rw [sigma_zero hd, if_pos rfl]; norm_num
    · rw [sigma_other hl h0, if_neg h0]; norm_num

omit [FiniteDimensional ℂ K] in
/-- Paper: "Z² ± xZ = 2x²E±", as `Z² + e•(xZ) = 2 • x²E_s` whenever `σ_j² + eσ_j = 2·[j = s]`. -/
theorem Z_sq_add_smul_xZ (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    Zop d t * Zop d t + e • (lift d t * Zop d t) = (2 : ℂ) • x2E d t s := by
  unfold Zop lift x2E
  rw [coord_mul, coord_mul, coord_smul, coord_add, coord_smul]
  refine coord_congr fun j => ?_
  have h := hrel j
  rw [smul_mul_smul_comm, mul_smul_comm, smul_smul, ← add_smul, ← sq, h]
  split_ifs <;> simp

omit [FiniteDimensional ℂ K] in
theorem norm_Zop_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) : ‖Zop d t‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (norm_sigma_le_one j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

omit [FiniteDimensional ℂ K] in
theorem norm_x2E_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (s : Fin (d + 1)) : ‖x2E d t s‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  split_ifs
  · exact norm_mul_le_of_le ht ht |>.trans (by norm_num)
  · simp

omit [FiniteDimensional ℂ K] in
theorem norm_yDiag_le (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) : ‖yDiag t u‖ ≤ 1 := by
  refine norm_coord_le _ _ fun j => ?_
  rw [norm_smul]
  exact (mul_le_mul (hu j) ht (norm_nonneg _) zero_le_one).trans (by norm_num)

/-- Paper: "‖y‖ ≤ 2" (from `|u_j| ≤ 1`, `‖t‖ ≤ 1`, `‖η‖ ≤ 1`). -/
theorem norm_yOp_le_two (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (η : ℂ) (hη : ‖η‖ ≤ 1) : ‖yOp t u η‖ ≤ 2 := by
  unfold yOp
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_yDiag_le t ht u hu
  have h2 : ‖η • shift d K‖ ≤ 1 :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _)
      zero_le_one).trans (by norm_num))
  linarith

/-- Paper: "‖y − Z‖ ≤ 2τ". -/
theorem norm_y_sub_Z_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ) :
    ‖yOp t u η - Zop d t‖ ≤ 2 * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have e1 : yOp t u η - Zop d t = coord (fun j => (u j - sigma d j) • t) + η • shift d K := by
    unfold yOp yDiag Zop
    rw [add_sub_right_comm, coord_sub]
    congr 1
    exact coord_congr fun j => (sub_smul _ _ _).symm
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖coord (fun j => (u j - sigma d j) • t)‖ ≤ τ := by
    refine norm_coord_le _ _ fun j => ?_
    rw [norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ht).trans ?_
    by_cases hl : j = Fin.last d
    · subst hl; rw [sigma_last, hul, sub_self, norm_zero]; exact hτ
    · by_cases h0 : j = 0
      · subst h0; rw [sigma_zero hd, hu0, sub_self, norm_zero]; exact hτ
      · rw [sigma_other hl h0, sub_zero]; exact hu j h0 hl
  have h2 : ‖η • shift d K‖ ≤ τ :=
    (norm_smul_le η (shift d K)).trans ((mul_le_mul hη norm_shift_le (norm_nonneg _) hτ).trans
      (by simp))
  linarith

/-- Paper: "W± ∈ S²ℂ[S] (as y = S^d/ε)". -/
theorem Wop_mem {S y : Pw d K →L[ℂ] Pw d K} {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0)
    (hpow : S ^ q = ε • y) (e : ℂ) : Wop y S e ∈ Alg2 S := by
  have hy : y = ε⁻¹ • S ^ q := by
    rw [hpow, smul_smul, inv_mul_cancel₀ hε, one_smul]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  unfold Wop
  refine smul_mem_Alg2 _ (add_mem_Alg2 ?_ (smul_mem_Alg2 _ ?_))
  · rw [hy, smul_mul_smul_comm, ← pow_add, show r + 1 + (r + 1) = 2 * r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)
  · rw [hy, mul_smul_comm, ← pow_succ', show r + 1 + 1 = r + 2 by ring]
    exact smul_mem_Alg2 _ (pow_mem_Alg2 S _)

omit [FiniteDimensional ℂ K] in
/-- `x²E_s = ½ (Z² + e xZ)`. -/
theorem x2E_eq (t : K →L[ℂ] K) (e : ℂ) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    x2E d t s = (1 / 2 : ℂ) • (Zop d t * Zop d t + e • (lift d t * Zop d t)) := by
  rw [Z_sq_add_smul_xZ t e s hrel, smul_smul]
  norm_num

/-- Paper: "‖W± − x²E±‖ ≤ ½(6τ + 3τ)". -/
theorem norm_W_sub_le (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0) :
    ‖Wop (yOp t u η) S e - x2E d t s‖ ≤ (6 * τ + 3 * τ) / 2 := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hu1 : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    by_cases h0 : j = 0
    · rw [h0, hu0]; simp
    by_cases hl : j = Fin.last d
    · rw [hl, hul]; simp
    exact (hu j h0 hl).trans hτ1
  rw [x2E_eq t e s hrel, Wop]
  exact norm_W_sub_aux _ _ _ _ e he τ (norm_yOp_le_two t ht u hu1 η (hη.trans hτ1))
    (norm_Zop_le t ht) hS1 (norm_y_sub_Z_le hd t ht u hu0 hul τ hu η hη) hS

/-- One sign of (c): for `A = p(t)t²` with `Σ(i+1)|c_i| ≤ L` (as for `A ∈ I₁(t)` under `CoeffBound t L`),
`G_e := p(S) W_e` is in `S²ℂ[S]` and within `(9/2 + 1)Lτ` of `p(x) x² E_s` = "A in slot s"
(Paper: "By (1)"). -/
theorem split_one_sign (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (e : ℂ) (he : ‖e‖ = 1) (s : Fin (d + 1))
    (hrel : ∀ j, sigma d j ^ 2 + e * sigma d j = if j = s then 2 else 0)
    (L : ℝ) (p : ℂ[X]) (hp : l1 p + ell p ≤ L) (A : K →L[ℂ] K) (hA : A = aeval t (X ^ 2 * p)) :
    aeval S p * Wop (yOp t u η) S e ∈ Alg2 S ∧
    ‖aeval S p * Wop (yOp t u η) S e - coord (fun j => if j = s then A else 0)‖
      ≤ (9 / 2 + 1) * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL : 0 ≤ L := (add_nonneg (l1_nonneg p) (ell_nonneg p)).trans hp
  refine ⟨aeval_mul_mem_Alg2 p (Wop_mem hq hε hpow e), ?_⟩
  have hx : ‖lift d t‖ ≤ 1 := (norm_lift_le t).trans ht
  -- C_e = p(x) x² E_s
  have hC : coord (fun j => if j = s then A else 0) = aeval (lift d t) p * x2E d t s := by
    rw [aeval_lift]
    unfold lift x2E
    rw [coord_mul]
    refine coord_congr fun j => ?_
    split_ifs
    · rw [hA, mul_comm (X ^ 2) p, map_mul, map_pow, aeval_X, pow_two]
    · rw [mul_zero]
  rw [hC]
  -- ‖p(S)(W − x²E) + (p(S) − p(x)) x²E‖ ≤ L · 9τ/2 + Lτ · 1
  have h := norm_mul_sub_mul_le (aeval S p) (aeval (lift d t) p) (Wop (yOp t u η) S e) (x2E d t s)
    (norm_aeval_le_of_coeff hp S hS1) (norm_aeval_sub_le_of_coeff hp S (lift d t) hS1 hx)
    (norm_W_sub_le hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 e he s hrel) (norm_x2E_le t ht s)
  have k3 : L * ‖S - lift d t‖ * 1 ≤ L * τ := by
    rw [mul_one]; exact mul_le_mul_of_nonneg_left hS hL
  linarith

/-- **Lemma 3.2(c) (Split)** of the paper, for the operator `S` built in the proof of Lemma 3.2: for `A₊, A₋ ∈ I₁(t)` there
is `G ∈ I₁(S)` with `‖G − (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊)‖ ≤ 24 L τ`.  Hypotheses: `D = d + 1 ≥ 2`, `‖t‖ ≤ 1`,
`u` as in Lemma 3.1 with bound `τ ≤ 1`, the shift weight `η` with `‖η‖ ≤ τ` (the paper takes `η = τ`),
`‖S − x‖ ≤ τ`, `‖S‖ ≤ 1`, `S^q = ε y` with `ε ≠ 0`, `q ≥ 1`, and `CoeffBound t L` (i.e. `L = L(t)`). -/
theorem split (hd : 1 ≤ d) (t : K →L[ℂ] K) (ht : ‖t‖ ≤ 1) (u : Fin (d + 1) → ℂ)
    (hu0 : u 0 = -1) (hul : u (Fin.last d) = 1) (τ : ℝ) (hτ1 : τ ≤ 1)
    (hu : ∀ j, j ≠ 0 → j ≠ Fin.last d → ‖u j‖ ≤ τ) (η : ℂ) (hη : ‖η‖ ≤ τ)
    (S : Pw d K →L[ℂ] Pw d K) (hS : ‖S - lift d t‖ ≤ τ) (hS1 : ‖S‖ ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {ε : ℂ} (hε : ε ≠ 0) (hpow : S ^ q = ε • yOp t u η)
    (L : ℝ) (hL : CoeffBound t L) (Ap Am : K →L[ℂ] K) (hAp : Ap ∈ I1 t) (hAm : Am ∈ I1 t) :
    ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * L * τ := by
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hη
  have hL1 : 1 ≤ L := hL.1
  obtain ⟨pp, hpp, hppL⟩ := hL.2 Ap hAp
  obtain ⟨pm, hpm, hpmL⟩ := hL.2 Am hAm
  -- G₀ = G₊ + G₋, C = C₊ + C₋
  set Gp := aeval S pp * Wop (yOp t u η) S 1
  set Gm := aeval S pm * Wop (yOp t u η) S (-1)
  set Cp : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = Fin.last d then Ap else 0)
  set Cm : Pw d K →L[ℂ] Pw d K := coord (fun j => if j = 0 then Am else 0)
  set C := sepOp d Ap Am
  obtain ⟨hGp, hGp'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow 1
    (by simp) (Fin.last d) (sigma_rel_plus hd) L pp hppL Ap hpp
  obtain ⟨hGm, hGm'⟩ := split_one_sign hd t ht u hu0 hul τ hτ1 hu η hη S hS hS1 hq hε hpow (-1)
    (by simp) 0 (sigma_rel_minus hd) L pm hpmL Am hpm
  have hC : C = Cp + Cm := by
    simp only [C, Cp, Cm, sepOp, coord_add]
    refine coord_congr fun j => ?_
    by_cases hl : j = Fin.last d
    · subst hl; simp [(zero_ne_last hd).symm]
    · simp [hl]
  -- Paper: ‖G₀ − C‖ ≤ 2(9/2 + 1)Lτ ≤ β := 12Lτ
  set β : ℝ := 12 * L * τ
  have hβ : 0 ≤ β := by positivity
  have hG0C : ‖(Gp + Gm) - C‖ ≤ β := by
    have : Gp + Gm - C = (Gp - Cp) + (Gm - Cm) := by rw [hC]; abel
    rw [this]
    refine (norm_add_le _ _).trans ?_
    show _ ≤ 12 * L * τ
    nlinarith
  -- Paper: "As ‖C‖ ≤ 1, G = G₀/(1+β) ∈ I₁(S) and ‖G − C‖ ≤ β‖G‖ + β ≤ 24Lτ."
  have hC1 : ‖C‖ ≤ 1 := norm_sepOp_le Ap Am 1 hAp.2 hAm.2
  have hc0 : (0 : ℝ) < 1 + β := by positivity
  set c : ℝ := (1 + β)⁻¹
  have hcβ : (c : ℂ) + (c : ℂ) * (β : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    have : c + c * β = 1 := by
      rw [show c + c * β = c * (1 + β) by ring]
      exact inv_mul_cancel₀ hc0.ne'
    rw [this, Complex.ofReal_one]
  refine ⟨(c : ℂ) • (Gp + Gm), ⟨smul_mem_Alg2 _ (add_mem_Alg2 hGp hGm), ?_⟩, ?_⟩
  · -- ‖G‖ ≤ (‖C‖ + β)/(1 + β) ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0, mul_one]
    have := norm_le_norm_add_norm_sub' (Gp + Gm) C
    linarith
  · -- ‖G − C‖ = ‖G₀ − C − βC‖/(1 + β) ≤ 2β/(1 + β) ≤ 24Lτ
    have hid : (c : ℂ) • (Gp + Gm) - C = (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) := by
      have e1 : (c : ℂ) • ((Gp + Gm - C) - (β : ℂ) • C) =
          (c : ℂ) • (Gp + Gm) - ((c : ℂ) • C + ((c : ℂ) * (β : ℂ)) • C) := by
        rw [smul_sub, smul_sub, smul_smul]
        abel
      rw [e1]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      rw [add_apply, smul_apply, smul_apply, ← add_smul, hcβ, one_smul]
    rw [hid, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hc0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hβ]
    have : β * ‖C‖ ≤ β := mul_le_of_le_one_right hβ hC1
    show _ ≤ (1 + 12 * L * τ) * (24 * L * τ)
    nlinarith

end Split

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/



/-!
# Lemma 3.2 (step) of the paper, assembled

Paper: "**Lemma 3.2 (step).** Let (K, t) be a block of dimension d, L = L(t), τ > 0, ‖t‖ + τ ≤ 1. There are D ≥ 3,
a block (K^D, S) and µ > 0 with:
(a) ‖S − t ⊗ 1‖ ≤ τ, hence ‖S‖ ≤ 1.
(b) *Reach.* If ‖v‖, ‖w‖ ≤ 2 and ‖V⁻v‖, ‖V⁺w‖ ≥ ½, some A ∈ I₁(S) has Re⟨Av, w⟩ ≥ µ.
(c) *Split.* For A± ∈ I₁(t) some G ∈ I₁(S) has ‖G − A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊‖ ≤ 24Lτ."

Lean: `lemma2`.  `K^D` is `Pw d K` with `D = d + 1` (so "D ≥ 3" is `2 ≤ d`), `t ⊗ 1` is `lift d t`,
`L(t)` is `Lconst t`, `Re⟨Av, w⟩` is `(⟪w, A v⟫_ℂ).re`, `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊` is `sepOp d A₊ A₋`.
Here the block `(K, t)` has dimension `q`; the conclusion records the size `Q = q·D` of the block `(K^D, S)`,
which the Construction needs to iterate.  `τ ≤ 1`, needed where Lemma 3.1
(`τ ∈ (0, 1]`) and the estimates of (c) are invoked, follows from `‖t‖ + τ ≤ 1`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

private theorem step_eps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : E →L[ℂ] E)
    {σ : ℝ} (hσ : 0 < σ) : ∃ ε : ℂ, ε ≠ 0 ∧ ‖ε • R‖ ≤ σ := by
  have hR : 0 < ‖R‖ + 1 := by positivity
  have he : 0 < σ / (‖R‖ + 1) := div_pos hσ hR
  refine ⟨((σ / (‖R‖ + 1) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 he.ne', ?_⟩
  refine (ContinuousLinearMap.opNorm_smul_le _ R).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg he.le, div_mul_eq_mul_div, div_le_iff₀ hR]
  nlinarith [norm_nonneg R]

theorem sq2_ne_zero : sq2 ≠ 0 := by
  unfold sq2; exact Complex.ofReal_ne_zero.2 (by positivity)

/-- **Lemma 3.2 (step)** of the paper. -/
theorem lemma2 {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (t : K →L[ℂ] K) (q : ℕ) (ht : IsBlock t q) (hq : 1 ≤ q) (τ : ℝ) (hτ : 0 < τ)
    (hn : ‖t‖ + τ ≤ 1) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ (S : Pw d K →L[ℂ] Pw d K) (μ : ℝ), 0 < μ ∧
      IsBlock S (q * (d + 1)) ∧
      -- (a)
      ‖S - lift d t‖ ≤ τ ∧ ‖S‖ ≤ 1 ∧
      -- (b) Reach
      (∀ v w : Pw d K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vminus d K v‖ → 1 / 2 ≤ ‖Vplus d K w‖ →
        ∃ A ∈ I1 S, μ ≤ (⟪w, A v⟫_ℂ).re) ∧
      -- (c) Split
      (∀ Ap Am : K →L[ℂ] K, Ap ∈ I1 t → Am ∈ I1 t →
        ∃ G ∈ I1 S, ‖G - sepOp d Ap Am‖ ≤ 24 * Lconst t * τ) := by
  have ht1 : ‖t‖ ≤ 1 := by linarith [norm_nonneg t]
  have hτ1 : τ ≤ 1 := by linarith [norm_nonneg t]
  obtain ⟨d, hd, hd1, u, hu0, hul, hur, hu⟩ := exists_multipliers q τ hτ
  have hη0 : ((τ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  have hη : ‖((τ : ℝ) : ℂ)‖ ≤ τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  obtain ⟨R, hR⟩ := exists_S t q ht hq u hu (τ : ℂ) hη0
  obtain ⟨ε, hε0, hε⟩ := step_eps R hτ
  obtain ⟨hblock, hpow⟩ := hR ε hε0
  set S := lift d t + ε • R with hSdef
  have hsub : S - lift d t = ε • R := by rw [hSdef, add_sub_cancel_left]
  have ha : ‖S - lift d t‖ ≤ τ := by rw [hsub]; exact hε
  have hS1 : ‖S‖ ≤ 1 := by
    have := norm_le_norm_add_norm_sub' S (lift d t)
    have := norm_lift_le (d := d) t
    linarith
  -- (b): qualitative statement, then compactness
  have hqual : ∀ ξ ζ : Pw d K, Vminus d K ξ ≠ 0 → Vplus d K ζ ≠ 0 →
      ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
    intro ξ ζ hξ hζ
    refine qual_reach t q ht.pow_eq_zero hq hd u (τ : ℂ) ε S hblock hpow ξ ζ ?_ ?_
    · intro h; exact hξ (by rw [Vminus_apply, h, smul_zero])
    · intro h; exact hζ (by rw [Vplus_apply, h, smul_zero])
  obtain ⟨μ, hμ, hreach⟩ := reach_of_qual S (Vminus d K) (Vplus d K) hqual
  refine ⟨d, by omega, S, μ, hμ, hblock, ha, hS1, hreach, fun Ap Am hAp hAm => ?_⟩
  exact split hd1 t ht1 u hu0 hul τ hτ1 hur (τ : ℂ) hη S ha hS1 hq hε0 hpow (Lconst t)
    (Lconst_spec t) Ap Am hAp hAm

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# The tower (what the Construction delivers), and the steps "Fibers" and "Splitting"
(paper, §4 "The construction" and §5 "Proof of the theorem")

This file is written against an abstract record `Tower` of what the paper's Construction (§4) produces:
spaces `K_n` with operators `T_n`, the embeddings `K_n ⊂ K_{n+1}`, the maps `V⁻_{n+1}, V⁺_{n+1}`,
the constants `τ_n, µ_n, L_n = L(T_n), γ_{n+1} = 24 L_n τ_{n+1}`, and, as further fields of the record
(hypotheses for this file, all proved for the actual construction in `Minimal.Construction`): the paper's
Lemma 3.2 (a) in the form of the two consequences the proof uses (`‖T_{n+1} b − T_n b‖ ≤ τ_{n+1}‖b‖`
for `b ∈ K_n` and `‖p(T_{n+1})‖ ≤ ‖p(T_n)‖ + (Σ i|c_i|) τ_{n+1}`), (b) Reach, (c) Split in bilinear form,
the identity `V±_m b = b` and inequality (3), the paper's bookkeeping `τ_0 = µ_0 = 1`, `τ_{n+1} ≤ τ_n/2`,
`γ_{n+1} ≤ 2^{−n−3} µ_k` for every `k ≤ n` (i.e. `≤ 2^{−n−3} min(µ_0, …, µ_n)`), `‖T_n‖ + τ_{n+1} ≤ 1`,
and `dim K_n < dim K_{n+1}` (used to make the closed union of the `K_n` infinite-dimensional).  `Minimal.Construction`
builds such a record from Lemma 3.2; `Minimal.Limit` embeds the `K_n` in `ℓ²`, builds `T` and finishes the proof.  Here:

Paper, §5, Fibers (condensed): "For s ∈ {±}^{N−n} let V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n, and let E_s be
the mean over s. By (3), E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64, so ‖V^s v − a‖ ≥ ¼ for at most a
quarter of the s; likewise for w, b. For the remaining s (at least half), ‖V^s v‖ ≤ 5/4 and
‖V⁻_n V^s v‖ ≥ 7/8 − √2/4 > ½, likewise for w with V⁺_n, so Reach gives A_s ∈ I₁(T_n) with
Re⟨A_s V^s v, V^s w⟩ ≥ µ. Put A_s = 0 otherwise. Then C = E_s (V^s)* A_s V^s has Re⟨Cv, w⟩ ≥ µ/2."

Paper, §5, Splitting (condensed): "For any family A_s ∈ I₁(T_n) there is A ∈ I₁(T_N) with
‖A − C‖ ≤ ρ_N := Σ_{n<m≤N} γ_m. For N = n take A = C. For N > n, sort by s_N:
C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1. Replacing C± by the A± ∈ I₁(T_{N−1}) given by induction
costs max± ‖A± − C±‖ ≤ ρ_{N−1}, and Split gives A = G at a further cost γ_N."

Lean (namespace `IspMinimal.Tower`, for a tower `𝔗`, a base level `b` and a height `k`, so that
the paper's `n` is `b` and `N` is `b + k`; sign strings are `s : Fin k → Bool`, `true = +`, index `0` the
top level):
* `up b k : K b → K (b + k)` the composite embedding; `Vs b k s : K (b + k) →L K b` the map `V^s`;
  `Vs_up`: `V^s a = a` for `a ∈ K_b`; `sum_norm_sq_Vs_le`: `E_s ‖V^s u‖² ≤ ‖u‖²` (from (3)).
* `sep n B₊ B₋ = ½((V⁺)* B₊ V⁺ + (V⁻)* B₋ V⁻)`, the operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` on `K_{n+1}` written
  without coordinates; `Cop b k A` the operator `C = E_s (V^s)* A_s V^s`, *defined* by the recursion
  "sort by s_N" (the top sign) and shown to have the averaging formula in `inner_Cop`.
* `splitting`: the paper's Splitting, with `rho b k = Σ_{j<k} γ_{b+1+j}`.
* `fibers`: the paper's Fibers: given `a, b ∈ K_b`… (here the base data are called `a0 b0 : K b`, and
  `v w` live in `K (b + 1 + k)`), the family `A_s` with `Re⟪w, C v⟫ ≥ µ_{b+1}/2`.  The counting
  ("at most a quarter … at least half") is done through the pointwise inequality
  `Re⟨A_s V^s v, V^s w⟩ ≥ µ(1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)`, which holds for good and bad `s`
  alike and averages to `≥ µ(1 − ¼ − ¼)`; this is the same estimate as the paper's count.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- What the paper's Construction delivers (see the file header).  Indexing: `V n` embeds `K n` in
`K (n+1)`; `Vm n`, `Vp n` are `V⁻_{n+1}, V⁺_{n+1} : K_{n+1} → K_n`; `τ n`, `μ n` are `τ_n, µ_n`; the paper's
`γ_{n+1} = 24 L_n τ_{n+1}` is `24 * Lconst (T n) * τ (n + 1)` (see `Tower.gam`). -/
structure Tower where
  /-- the spaces `K_n` -/
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators `T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the isometric embedding `K_n ⊂ K_{n+1}`, `b ↦ ([b]_0 + [b]_{D−1})/√2` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- `V⁻_{n+1} : K_{n+1} → K_n` -/
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- `V⁺_{n+1} : K_{n+1} → K_n` -/
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  τ : ℕ → ℝ
  μ : ℕ → ℝ
  τ_pos : ∀ n, 0 < τ n
  μ_pos : ∀ n, 0 < μ n
  /-- Paper: `τ_0 = 1` -/
  τ_zero : τ 0 = 1
  /-- Paper: `µ_0 = 1` -/
  μ_zero : μ 0 = 1
  /-- Paper: "choose … 0 < τ_{n+1} ≤ τ_n/2" -/
  τ_half : ∀ n, τ (n + 1) ≤ τ n / 2
  /-- Paper: "γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n)" -/
  γ_le : ∀ n k, k ≤ n → 24 * Lconst (T n) * τ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  /-- Paper, §4: "‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1" -/
  norm_T : ∀ n, ‖T n‖ + τ (n + 1) ≤ 1
  /-- from Lemma 3.2(a), `‖S − t ⊗ 1‖ ≤ τ` applied to the embedded `b`: `‖T_{n+1} b − T_n b‖ ≤ τ_{n+1} ‖b‖`, `b ∈ K_n` -/
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ τ (n + 1) * ‖v‖
  /-- from Lemma 3.2(a) and (1): `‖p(T_{n+1})‖ ≤ ‖p(T_n ⊗ 1)‖ + (Σ i|c_i|)‖T_{n+1} − T_n ⊗ 1‖` -/
  aeval_le : ∀ n (p : ℂ[X]), ‖aeval (T (n + 1)) p‖ ≤ ‖aeval (T n) p‖ + ell p * τ (n + 1)
  /-- Paper (3): `V⁻_m b = b` for `b ∈ K_{m−1}` -/
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  /-- Paper (3): `V⁺_m b = b` for `b ∈ K_{m−1}` -/
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  /-- Paper (3): `½ Σ± ‖V±_m v‖² ≤ ‖v‖²` -/
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ 2 + ‖Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- Paper, Lemma 3.2(b) Reach, for the block `(K_{n+1}, T_{n+1})` with constant `µ_{n+1}` -/
  reach : ∀ n (v w : K (n + 1)), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Vp n w‖ →
    ∃ A ∈ I1 (T (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  /-- Paper, Lemma 3.2(c) Split, from `(K_n, T_n)` to `(K_{n+1}, T_{n+1})` with constant `24 L_n τ_{n+1}`,
  the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊ = ½((V⁺)*A₊V⁺ + (V⁻)*A₋V⁻)` being described by its bilinear form
  (`Tower.split_op` restates this with the operator norm) -/
  split : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ I1 (T n) → Am ∈ I1 (T n) →
    ∃ G ∈ I1 (T (n + 1)), ∀ v w : K (n + 1),
      ‖⟪w, G v⟫_ℂ - (⟪Vp n w, Ap (Vp n v)⟫_ℂ + ⟪Vm n w, Am (Vm n v)⟫_ℂ) / 2‖
        ≤ 24 * Lconst (T n) * τ (n + 1) * ‖v‖ * ‖w‖
  /-- `dim K_n < dim K_{n+1}` (so the closure of `⋃ K_n`, which is `ℓ²` in `Minimal.Limit`, is infinite-dimensional) -/
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))

instance (t : Tower) (n : ℕ) : NormedAddCommGroup (t.K n) := t.nacg n
instance (t : Tower) (n : ℕ) : InnerProductSpace ℂ (t.K n) := t.ips n
instance (t : Tower) (n : ℕ) : FiniteDimensional ℂ (t.K n) := t.fd n

namespace Tower

variable (𝔗 : Tower)

instance (n : ℕ) : CompleteSpace (𝔗.K n) := FiniteDimensional.complete ℂ _

/-- The paper's `γ_m`: `γ_0 = 0` (unused) and `γ_{n+1} = 24 L_n τ_{n+1}`. -/
def gam : ℕ → ℝ
  | 0 => 0
  | n + 1 => 24 * Lconst (𝔗.T n) * 𝔗.τ (n + 1)

theorem gam_succ (n : ℕ) : 𝔗.gam (n + 1) = 24 * Lconst (𝔗.T n) * 𝔗.τ (n + 1) := rfl

theorem gam_nonneg (m : ℕ) : 0 ≤ 𝔗.gam m := by
  cases m with
  | zero => exact le_rfl
  | succ n =>
    rw [gam_succ]
    have := one_le_Lconst (𝔗.T n)
    have := 𝔗.τ_pos (n + 1)
    positivity

theorem norm_T_le_one (n : ℕ) : ‖𝔗.T n‖ ≤ 1 := by
  linarith [𝔗.norm_T n, 𝔗.τ_pos (n + 1)]

theorem τ_le_pow (n : ℕ) : 𝔗.τ n ≤ (1 / 2) ^ n := by
  induction n with
  | zero => rw [𝔗.τ_zero]; norm_num
  | succ n ih => have := 𝔗.τ_half n; rw [pow_succ]; linarith

/-- `γ_{n+1} ≤ 2^{−n−3} µ_0 ≤ 1/8`. -/
theorem gam_le (n : ℕ) : 𝔗.gam (n + 1) ≤ 1 / 8 := by
  have h := 𝔗.γ_le n 0 (Nat.zero_le n)
  rw [𝔗.μ_zero, mul_one, ← gam_succ] at h
  exact h.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)).trans
    (by norm_num))

/-- Paper (2): "Σ_{m>n} γ_m ≤ µ_n/4", in the finite form `Σ_{j<k} γ_{n+1+j} ≤ µ_n/4 · (1 − 2^{−k})`… we only
need `Σ_{j<k} γ_{n+1+j} ≤ µ_n (¼ − 2^{−k−2})`. -/
theorem sum_gam_le (n k : ℕ) :
    ∑ j ∈ Finset.range k, 𝔗.gam (n + 1 + j) ≤ 𝔗.μ n * (1 / 4 - (1 / 2) ^ (k + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := 𝔗.γ_le (n + k) n (by omega)
    rw [← gam_succ, show n + k + 1 = n + 1 + k by ring] at h
    have h2 : (1 / 2 : ℝ) ^ (n + k + 3) * 𝔗.μ n ≤ (1 / 2) ^ (k + 1 + 2) * 𝔗.μ n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (𝔗.μ_pos n).le
    have e2 : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2) ^ (k + 1 + 2) := by ring
    rw [e2] at ih
    linarith

/-! ### The composite embeddings and the maps `V^s` -/

/-- `K_b ⊂ K_{b+k}`: the composite of the embeddings. -/
def up (b : ℕ) : ∀ k : ℕ, 𝔗.K b → 𝔗.K (b + k)
  | 0 => id
  | k + 1 => fun a => 𝔗.V (b + k) (up b k a)

theorem up_succ (b k : ℕ) (a : 𝔗.K b) : 𝔗.up b (k + 1) a = 𝔗.V (b + k) (𝔗.up b k a) := rfl

theorem norm_up (b k : ℕ) (a : 𝔗.K b) : ‖𝔗.up b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, LinearIsometry.norm_map, ih]

theorem up_sub (b k : ℕ) (a a' : 𝔗.K b) : 𝔗.up b k (a - a') = 𝔗.up b k a - 𝔗.up b k a' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, up_succ, up_succ, ih, map_sub]

/-- `V^{±}_{n+1}` according to a sign: `true ↦ V⁺`, `false ↦ V⁻`. -/
def W (n : ℕ) : Bool → (𝔗.K (n + 1) →L[ℂ] 𝔗.K n)
  | true => 𝔗.Vp n
  | false => 𝔗.Vm n

theorem W_V (n : ℕ) (c : Bool) (b : 𝔗.K n) : 𝔗.W n c (𝔗.V n b) = b := by
  cases c
  · exact 𝔗.Vm_V n b
  · exact 𝔗.Vp_V n b

/-- Paper: `V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n`, for `s : Fin k → Bool` (index `0` = top level
`N = b + k`). -/
def Vs (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (𝔗.K (b + k) →L[ℂ] 𝔗.K b)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Vs b k (Fin.tail s) ∘L 𝔗.W (b + k) (s 0)

theorem Vs_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) s v = 𝔗.Vs b k (Fin.tail s) (𝔗.W (b + k) (s 0) v) := rfl

theorem Vs_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) (Fin.cons c s) v = 𝔗.Vs b k s (𝔗.W (b + k) c v) := by
  rw [Vs_succ_apply, Fin.tail_cons, Fin.cons_zero]

/-- Paper: `V^s a = a` for `a ∈ K_n` (from `V±_m b = b`). -/
theorem Vs_up (b k : ℕ) (s : Fin k → Bool) (a : 𝔗.K b) : 𝔗.Vs b k s (𝔗.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Vs_succ_apply, up_succ, W_V, ih]

/-- Sums over sign strings of length `k + 1` split by the top sign. -/
theorem sum_cons {M : Type} [AddCommMonoid M] (k : ℕ) (f : (Fin (k + 1) → Bool) → M) :
    ∑ s, f s = ∑ s : Fin k → Bool, f (Fin.cons true s) + ∑ s : Fin k → Bool, f (Fin.cons false s) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => f (Fin.cons p.1 p.2)) f
    (fun p => rfl), Fintype.sum_prod_type, Fintype.sum_bool]

theorem card_signs (k : ℕ) : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by
  simp

/-- Paper, Fibers: "Applying (3) level by level, E_s ‖V^s u‖² ≤ ‖u‖²" (as a sum: `Σ_s ‖V^s u‖² ≤ 2^k ‖u‖²`). -/
theorem sum_norm_sq_Vs_le (b k : ℕ) (u : 𝔗.K (b + k)) :
    ∑ s : Fin k → Bool, ‖𝔗.Vs b k s u‖ ^ 2 ≤ 2 ^ k * ‖u‖ ^ 2 := by
  induction k with
  | zero => simp [Vs]
  | succ k ih =>
    rw [sum_cons]
    simp only [Vs_cons_apply, W]
    have h1 := ih (𝔗.Vp (b + k) u)
    have h2 := ih (𝔗.Vm (b + k) u)
    have h3 := 𝔗.pyth (b + k) u
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

/-- `‖V⁻ u‖ ≤ √2 ‖u‖`, from (3). -/
theorem norm_Vm_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vm n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Vm n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Vp n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- `‖V⁺ u‖ ≤ √2 ‖u‖`, from (3). -/
theorem norm_Vp_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vp n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Vp n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Vm n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-! ### The operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` in coordinate-free form, and `C = E_s (V^s)* A_s V^s` -/

/-- `sep n B₊ B₋ = ½((V⁺_{n+1})* B₊ V⁺_{n+1} + (V⁻_{n+1})* B₋ V⁻_{n+1})`: the paper's `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊`
on `K_{n+1} = K_n^D`. -/
def sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.adjoint (𝔗.Vp n) ∘L Bp ∘L 𝔗.Vp n +
    ContinuousLinearMap.adjoint (𝔗.Vm n) ∘L Bm ∘L 𝔗.Vm n)

theorem inner_sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) (v w : 𝔗.K (n + 1)) :
    ⟪w, 𝔗.sep n Bp Bm v⟫_ℂ = (⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ + ⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ) / 2 := by
  simp only [sep, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  ring

theorem sep_sub (n : ℕ) (Bp Bm Cp Cm : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.sep n Bp Bm - 𝔗.sep n Cp Cm = 𝔗.sep n (Bp - Cp) (Bm - Cm) := by
  simp only [sep, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ← smul_sub]
  congr 1
  abel

/-- An operator whose bilinear form is bounded by `c‖v‖‖w‖` has norm at most `c`. -/
theorem opNorm_le_of_inner_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v w : E, ‖⟪w, B v⟫_ℂ‖ ≤ c * ‖v‖ * ‖w‖) :
    ‖B‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have h1 := h v (B v)
  have h2 : ‖B v‖ ^ 2 ≤ ‖⟪B v, B v⟫_ℂ‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (B v)]
    exact Complex.re_le_norm _
  by_cases h0 : ‖B v‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖B v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private theorem cs2 {a1 a2 b1 b2 A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ B ^ 2) :
    a1 * b1 + a2 * b2 ≤ A * B := by
  have h3 : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have h4 : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have h5 : (a1 * b1 + a2 * b2) ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow]; exact h3.trans h4
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h5 (mul_nonneg hA hB))

/-- `|⟪w, (B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊) v⟫| ≤ M‖v‖‖w‖` when `‖B±‖ ≤ M` (Cauchy–Schwarz and (3)). -/
theorem inner_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M)
    (v w : 𝔗.K (n + 1)) : ‖⟪w, 𝔗.sep n Bp Bm v⟫_ℂ‖ ≤ M * ‖v‖ * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  rw [inner_sep, norm_div, Complex.norm_ofNat]
  have e1 : ‖⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ‖ ≤ ‖𝔗.Vp n w‖ * (M * ‖𝔗.Vp n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bp.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  have e2 : ‖⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ‖ ≤ ‖𝔗.Vm n w‖ * (M * ‖𝔗.Vm n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bm.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _))
  have e3 := norm_add_le ⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ ⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ
  have hv := 𝔗.pyth n v
  have hw := 𝔗.pyth n w
  have key : ‖𝔗.Vp n w‖ * ‖𝔗.Vp n v‖ + ‖𝔗.Vm n w‖ * ‖𝔗.Vm n v‖ ≤
      (Real.sqrt 2 * ‖w‖) * (Real.sqrt 2 * ‖v‖) :=
    cs2 (by positivity) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key' : M * (‖𝔗.Vp n w‖ * ‖𝔗.Vp n v‖ + ‖𝔗.Vm n w‖ * ‖𝔗.Vm n v‖) ≤ M * (2 * ‖w‖ * ‖v‖) := by
    refine mul_le_mul_of_nonneg_left (key.trans_eq ?_) hM
    rw [show Real.sqrt 2 * ‖w‖ * (Real.sqrt 2 * ‖v‖) = (Real.sqrt 2 * Real.sqrt 2) * ‖w‖ * ‖v‖ by ring,
      hsq]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Paper, §2 ("its norm is max ‖A±‖") and Splitting ("costs max± ‖A± − C±‖"), as: `‖B±‖ ≤ M ⇒ ‖sep B₊ B₋‖ ≤ M`. -/
theorem norm_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M) :
    ‖𝔗.sep n Bp Bm‖ ≤ M :=
  opNorm_le_of_inner_le _ ((norm_nonneg _).trans hp) (𝔗.inner_sep_le n Bp Bm hp hm)

/-- Lemma 3.2(c) Split for the tower, with the operator norm:
`∃ G ∈ I₁(T_{n+1}), ‖G − (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊)‖ ≤ γ_{n+1}`. -/
theorem split_op (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) (hAp : Ap ∈ I1 (𝔗.T n))
    (hAm : Am ∈ I1 (𝔗.T n)) :
    ∃ G ∈ I1 (𝔗.T (n + 1)), ‖G - 𝔗.sep n Ap Am‖ ≤ 𝔗.gam (n + 1) := by
  obtain ⟨G, hG, h⟩ := 𝔗.split n Ap Am hAp hAm
  refine ⟨G, hG, opNorm_le_of_inner_le _ (𝔗.gam_nonneg _) fun v w => ?_⟩
  rw [sub_apply, inner_sub_right, inner_sep, gam_succ]
  exact h v w

/-- Paper: `C = E_s (V^s)* A_s V^s`, defined by "sort by s_N": `C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊` with
`C±` the same construction at height `k` for the sub-families `s ↦ A_{(±, s)}`.  The averaging formula
is `inner_Cop`. -/
def Cop (b : ℕ) : ∀ k : ℕ, ((Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) → (𝔗.K (b + k) →L[ℂ] 𝔗.K (b + k))
  | 0, A => A Fin.elim0
  | k + 1, A => 𝔗.sep (b + k) (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

/-- Paper: `⟨Cv, w⟩ = E_s ⟨A_s V^s v, V^s w⟩`, i.e. `⟪w, C v⟫ = 2^{−k} Σ_s ⟪V^s w, A_s V^s v⟫`. -/
theorem inner_Cop (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) (v w : 𝔗.K (b + k)) :
    ⟪w, 𝔗.Cop b k A v⟫_ℂ = (∑ s, ⟪𝔗.Vs b k s w, A s (𝔗.Vs b k s v)⟫_ℂ) / 2 ^ k := by
  induction k with
  | zero =>
    simp only [Cop, Vs, pow_zero, div_one, ContinuousLinearMap.id_apply]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    simp only [Cop]
    refine (𝔗.inner_sep (b + k) _ _ v w).trans ?_
    rw [ih, ih, sum_cons]
    simp only [Vs_cons_apply, W]
    rw [pow_succ]
    field_simp

/-- Paper: `ρ_N := Σ_{n<m≤N} γ_m` with `n = b`, `N = b + k`: `rho b k = Σ_{j<k} γ_{b+1+j}`. -/
def rho (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 𝔗.gam (b + 1 + j)

theorem rho_zero (b : ℕ) : 𝔗.rho b 0 = 0 := by simp [rho]

theorem rho_succ (b k : ℕ) : 𝔗.rho b (k + 1) = 𝔗.rho b k + 𝔗.gam (b + k + 1) := by
  rw [rho, Finset.sum_range_succ, show b + 1 + k = b + k + 1 by ring]; rfl

/-- **Splitting** (paper): for any family `A_s ∈ I₁(T_n)` there is `A ∈ I₁(T_N)` with
`‖A − C‖ ≤ ρ_N`. -/
theorem splitting (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (hA : ∀ s, A s ∈ I1 (𝔗.T b)) :
    ∃ A' ∈ I1 (𝔗.T (b + k)), ‖A' - 𝔗.Cop b k A‖ ≤ 𝔗.rho b k := by
  induction k with
  | zero =>
    -- "For N = n take A = C."
    exact ⟨A Fin.elim0, hA _, by simp [Cop, rho_zero]⟩
  | succ k ih =>
    -- "sort by s_N: … C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1"
    obtain ⟨Ap, hAp, hp⟩ := ih (fun s => A (Fin.cons true s)) (fun s => hA _)
    obtain ⟨Am, hAm, hm⟩ := ih (fun s => A (Fin.cons false s)) (fun s => hA _)
    -- "Split costs γ_N"
    obtain ⟨G, hG, hG'⟩ := 𝔗.split_op (b + k) Ap Am hAp hAm
    refine ⟨G, hG, ?_⟩
    -- "Replacing C± by A± costs max ‖A± − C±‖ ≤ ρ_{N−1}"
    have h1 : ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ ≤ 𝔗.rho b k := by
      simp only [Cop]
      rw [sep_sub]
      exact 𝔗.norm_sep_le _ _ _ hp hm
    rw [rho_succ]
    calc ‖G - 𝔗.Cop b (k + 1) A‖
        = ‖(G - 𝔗.sep (b + k) Ap Am) + (𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A)‖ := by
          congr 1; abel
      _ ≤ ‖G - 𝔗.sep (b + k) Ap Am‖ + ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ := norm_add_le _ _
      _ ≤ 𝔗.gam (b + k + 1) + 𝔗.rho b k := add_le_add hG' h1
      _ = 𝔗.rho b k + 𝔗.gam (b + k + 1) := add_comm _ _

/-! ### Fibers -/

private theorem sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Fibers** (paper).  Base level `b` (the paper's `n − 1`), so Reach is used for the block
`K_{b+1} = K_b^D` with constant `µ_{b+1}`; height `k`, so `N = b + 1 + k`; `a0, b0 ∈ K_b` are the paper's
`a = P_{n−1}ξ`, `b = P_{n−1}ζ` seen in `K_{n−1}`, with `7/8 ≤ ‖a0‖ ≤ 1` (from `‖ξ‖ = 1`,
`‖ξ − a‖ ≤ 1/8`); `v, w ∈ K_N` with `‖v − a‖, ‖w − b‖ ≤ 1/8`.  Conclusion: a family `A_s ∈ I₁(T_{b+1})`
whose averaged operator `C` has `Re⟨Cv, w⟩ ≥ µ_{b+1}/2`. -/
theorem fibers (b k : ℕ) (a0 b0 : 𝔗.K b) (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖) (v w : 𝔗.K (b + 1 + k))
    (hv : ‖v - 𝔗.up (b + 1) k (𝔗.V b a0)‖ ≤ 1 / 8) (hw : ‖w - 𝔗.up (b + 1) k (𝔗.V b b0)‖ ≤ 1 / 8) :
    ∃ A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)),
      (∀ s, A s ∈ I1 (𝔗.T (b + 1))) ∧ 𝔗.μ (b + 1) / 2 ≤ (⟪w, 𝔗.Cop (b + 1) k A v⟫_ℂ).re := by
  classical
  set a := 𝔗.V b a0 with ha_def
  set bb := 𝔗.V b b0 with hb_def
  set μ := 𝔗.μ (b + 1) with hμ_def
  have hμ : 0 < μ := 𝔗.μ_pos _
  have hna : ‖a‖ = ‖a0‖ := (𝔗.V b).norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (𝔗.V b).norm_map b0
  -- the good sign strings
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖𝔗.Vs (b + 1) k s v - a‖ < 1 / 4 ∧ ‖𝔗.Vs (b + 1) k s w - bb‖ < 1 / 4
  -- "Reach gives A_s ∈ I₁(T_n) with Re⟨A_s V^s v, V^s w⟩ ≥ µ"
  have hgood : ∀ s, good s → ∃ As ∈ I1 (𝔗.T (b + 1)),
      μ ≤ (⟪𝔗.Vs (b + 1) k s w, As (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    rintro s ⟨h1, h2⟩
    refine 𝔗.reach b _ _ ?_ ?_ ?_ ?_
    · -- ‖V^s v‖ ≤ 5/4 ≤ 2
      have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s v) a
      linarith
    · have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s w) bb
      linarith
    · -- ‖V⁻ V^s v‖ ≥ ‖V⁻ a‖ − √2/4 = ‖a0‖ − √2/4 ≥ 7/8 − √2/4 > 1/2
      have e1 : 𝔗.Vm b (𝔗.Vs (b + 1) k s v) = a0 + 𝔗.Vm b (𝔗.Vs (b + 1) k s v - a) := by
        rw [map_sub, ha_def, 𝔗.Vm_V]; abel
      have e2 := 𝔗.norm_Vm_le b (𝔗.Vs (b + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-(𝔗.Vm b (𝔗.Vs (b + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
    · have e1 : 𝔗.Vp b (𝔗.Vs (b + 1) k s w) = b0 + 𝔗.Vp b (𝔗.Vs (b + 1) k s w - bb) := by
        rw [map_sub, hb_def, 𝔗.Vp_V]; abel
      have e2 := 𝔗.norm_Vp_le b (𝔗.Vs (b + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-(𝔗.Vp b (𝔗.Vs (b + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
  -- "Put A_s = 0 otherwise."
  let A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)) := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hA : ∀ s, A s ∈ I1 (𝔗.T (b + 1)) := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [A, h, ↓reduceDIte]; exact zero_mem_I1 _
  refine ⟨A, hA, ?_⟩
  -- pointwise: Re⟨A_s V^s v, V^s w⟩ ≥ µ (1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)
  have hpt : ∀ s, μ * (1 - 16 * ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 - 16 * ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2)
      ≤ (⟪𝔗.Vs (b + 1) k s w, A s (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]
      refine le_trans ?_ (Classical.choose_spec (hgood s h)).2
      nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s v - a‖, sq_nonneg ‖𝔗.Vs (b + 1) k s w - bb‖]
    · simp only [A, h, ↓reduceDIte, zero_apply, inner_zero_right, Complex.zero_re]
      -- one of the two distances is ≥ 1/4
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s w - bb‖]
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s v - a‖]
  -- "E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64" (by (3))
  have hva : ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s v - a = 𝔗.Vs (b + 1) k s (v - 𝔗.up (b + 1) k a) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))
  have hwb : ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s w - bb = 𝔗.Vs (b + 1) k s (w - 𝔗.up (b + 1) k bb) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  -- average
  rw [inner_Cop, Complex.div_re, Complex.re_sum]
  have h2k : (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  simp only [mul_zero, zero_div, add_zero]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, (⟪𝔗.Vs (b + 1) k s w, A s (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

end Tower

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/



/-!
# Construction  (paper, §4 "The construction")

Paper, §4 (condensed): "Let K_0 = ℂ, T_0 = 0, τ_0 = µ_0 = 1. Given the block (K_n, T_n) and µ_0, …, µ_n, choose
L_n = L(T_n), then 0 < τ_{n+1} ≤ τ_n/2 with γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n), then, by
Lemma 3.2, K_{n+1} = K_n^D, T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction:
‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1. For m > n, γ_m ≤ 2^{−m−2} µ_n, so Σ_{m>n} γ_m ≤ µ_n/4. (2)
Embed K_{m−1} ⊂ K_m isometrically by b ↦ ([b]_0 + [b]_{D−1})/√2; then
V±_m b = b (b ∈ K_{m−1}), ½ Σ± ‖V±_m v‖² = ‖v_0‖² + ‖v_{D−1}‖² ≤ ‖v‖² (v ∈ K_m). (3)"

Lean: `baseLevel` is `(ℂ, 0)` with `τ_0 = µ_0 = 1`; `Level.exists_next` performs one step of the recursion
(choosing `τ_{n+1} = min(τ_n/2, 2^{−n−3} min(µ_0..µ_n) / (24 L_n))` and applying `lemma2`); `levelSeq`
iterates it with `Classical.choice`; `tower` packages the result as an `IspMinimal.Tower`, verifying each of
that record's fields from Lemma 3.2 and the identities of `Minimal.Slots` (`Vminus_Vmap`, `pyth_V`,
`inner_sepOp_V`, …).  The invariant carried through the recursion is `‖T_n‖ + τ_n ≤ 1` together with the
running minimum `µmin_n = min(µ_0, …, µ_n)`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- One level `(K_n, T_n)` of the recursion with its constants `τ_n, µ_n` and the running minimum
`µmin_n = min(µ_0, …, µ_n)`; invariant `‖T_n‖ + τ_n ≤ 1`. -/
structure Level where
  K : Type
  [nacg : NormedAddCommGroup K]
  [ips : InnerProductSpace ℂ K]
  [fd : FiniteDimensional ℂ K]
  T : K →L[ℂ] K
  q : ℕ
  one_le_q : 1 ≤ q
  block : IsBlock T q
  τ : ℝ
  μ : ℝ
  μmin : ℝ
  τ_pos : 0 < τ
  μ_pos : 0 < μ
  μmin_pos : 0 < μmin
  μmin_le : μmin ≤ μ
  norm_T : ‖T‖ + τ ≤ 1

instance (l : Level) : NormedAddCommGroup l.K := l.nacg
instance (l : Level) : InnerProductSpace ℂ l.K := l.ips
instance (l : Level) : FiniteDimensional ℂ l.K := l.fd

/-- Paper: "K_0 = ℂ, T_0 = 0, τ_0 = µ_0 = 1". -/
def baseLevel : Level where
  K := ℂ
  T := 0
  q := 1
  one_le_q := le_rfl
  block := by
    refine isBlock_of_cyclic (x0 := (1 : ℂ)) (Module.finrank_self ℂ) (by simp) fun ξ => ⟨C ξ, ?_⟩
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    simp
  τ := 1
  μ := 1
  μmin := 1
  τ_pos := one_pos
  μ_pos := one_pos
  μmin_pos := one_pos
  μmin_le := le_rfl
  norm_T := by simp

/-- The data joining level `n` to level `n + 1`: the embedding, `V∓`, and the conclusions of Lemma 3.2
with `τ = τ_{n+1}`, plus the paper's choice of `τ_{n+1}`. -/
structure Link (n : ℕ) (a b : Level) where
  V : a.K →ₗᵢ[ℂ] b.K
  Vm : b.K →L[ℂ] a.K
  Vp : b.K →L[ℂ] a.K
  τ_half : b.τ ≤ a.τ / 2
  γ_le : 24 * Lconst a.T * b.τ ≤ (1 / 2) ^ (n + 3) * a.μmin
  μmin_eq : b.μmin = min a.μmin b.μ
  inter : ∀ v : a.K, ‖b.T (V v) - V (a.T v)‖ ≤ b.τ * ‖v‖
  aeval_le : ∀ p : ℂ[X], ‖aeval b.T p‖ ≤ ‖aeval a.T p‖ + ell p * b.τ
  Vm_V : ∀ v : a.K, Vm (V v) = v
  Vp_V : ∀ v : a.K, Vp (V v) = v
  pyth : ∀ v : b.K, (‖Vm v‖ ^ 2 + ‖Vp v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  reach : ∀ v w : b.K, ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm v‖ → 1 / 2 ≤ ‖Vp w‖ →
    ∃ A ∈ I1 b.T, b.μ ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ Ap Am : a.K →L[ℂ] a.K, Ap ∈ I1 a.T → Am ∈ I1 a.T →
    ∃ G ∈ I1 b.T, ∀ v w : b.K,
      ‖⟪w, G v⟫_ℂ - (⟪Vp w, Ap (Vp v)⟫_ℂ + ⟪Vm w, Am (Vm v)⟫_ℂ) / 2‖
        ≤ 24 * Lconst a.T * b.τ * ‖v‖ * ‖w‖
  rank_lt : finrank ℂ a.K < finrank ℂ b.K

/-- Paper, §4: "Given the block (K_n, T_n) … choose … τ_{n+1} … then, by Lemma 3.2, K_{n+1} = K_n^D,
T_{n+1} = S, µ_{n+1} = µ. The hypothesis of Lemma 3.2 holds at each step by induction." -/
theorem Level.exists_next (a : Level) (n : ℕ) : Nonempty (Σ b : Level, Link n a b) := by
  have hL := one_le_Lconst a.T
  have hτ := a.τ_pos
  have hμ := a.μmin_pos
  -- "choose … 0 < τ_{n+1} ≤ τ_n/2 with 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0..µ_n)"
  set τ' : ℝ := min (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T)) with hτ'
  have hτ'0 : 0 < τ' := lt_min (by positivity) (by positivity)
  have hτ'1 : τ' ≤ a.τ / 2 := min_le_left _ _
  have hτ'2 : 24 * Lconst a.T * τ' ≤ (1 / 2) ^ (n + 3) * a.μmin := by
    have := min_le_right (a.τ / 2) ((1 / 2) ^ (n + 3) * a.μmin / (24 * Lconst a.T))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hn : ‖a.T‖ + τ' ≤ 1 := by linarith [a.norm_T]
  -- Lemma 3.2
  obtain ⟨d, hd2, S, μ', hμ', hblock, ha, hS1, hreach, hsplit⟩ :=
    lemma2 a.T a.q a.block a.one_le_q τ' hτ'0 hn
  have hd1 : 1 ≤ d := by omega
  have ht1 : ‖a.T‖ ≤ 1 := by linarith
  have hx1 : ‖lift d a.T‖ ≤ 1 := (norm_lift_le _).trans ht1
  let b : Level :=
    { K := Pw d a.K, T := S, q := a.q * (d + 1), one_le_q := by nlinarith [a.one_le_q]
      block := hblock, τ := τ', μ := μ', μmin := min a.μmin μ', τ_pos := hτ'0, μ_pos := hμ'
      μmin_pos := lt_min hμ hμ', μmin_le := min_le_right _ _
      norm_T := by
        have := norm_le_norm_add_norm_sub' S (lift d a.T)
        have := norm_lift_le (d := d) a.T
        linarith [a.norm_T] }
  refine ⟨⟨b, ⟨⟨(Vmap d a.K).toLinearMap, norm_Vmap hd1⟩, Vminus d a.K, Vplus d a.K, hτ'1, hτ'2, rfl,
    ?_, ?_, ?_, ?_, ?_, hreach, ?_, ?_⟩⟩⟩
  · -- inter: ‖S(Vb) − V(Tb)‖ = ‖(S − T⊗1)(Vb)‖ ≤ τ‖b‖
    intro v
    change ‖S (Vmap d a.K v) - Vmap d a.K (a.T v)‖ ≤ τ' * ‖v‖
    rw [← lift_Vmap, ← sub_apply]
    refine ((S - lift d a.T).le_opNorm _).trans ?_
    rw [norm_Vmap hd1]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · -- aeval_le: ‖p(S)‖ ≤ ‖p(T ⊗ 1)‖ + ell p ‖S − T ⊗ 1‖
    intro p
    have h1 := norm_le_norm_add_norm_sub' (aeval S p) (aeval (lift d a.T) p)
    have h2 := norm_aeval_sub_le S (lift d a.T) hS1 hx1 p
    have h3 : ‖aeval (lift d a.T) p‖ ≤ ‖aeval a.T p‖ := by
      rw [aeval_lift]; exact norm_lift_le _
    have h4 := mul_le_mul_of_nonneg_left ha (ell_nonneg p)
    change ‖aeval S p‖ ≤ ‖aeval a.T p‖ + ell p * τ'
    linarith
  · exact fun v => Vminus_Vmap hd1 v
  · exact fun v => Vplus_Vmap hd1 v
  · exact fun v => pyth_V hd1 v
  · -- split, in bilinear form
    intro Ap Am hAp hAm
    obtain ⟨G, hG, hGn⟩ := hsplit Ap Am hAp hAm
    refine ⟨G, hG, fun v w => ?_⟩
    change ‖⟪w, G v⟫_ℂ - (⟪Vplus d a.K w, Ap (Vplus d a.K v)⟫_ℂ +
      ⟪Vminus d a.K w, Am (Vminus d a.K v)⟫_ℂ) / 2‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ * ‖w‖
    rw [← inner_sepOp_V hd1, ← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    have := (G - sepOp d Ap Am).le_opNorm v
    have h2 : ‖G - sepOp d Ap Am‖ * ‖v‖ ≤ 24 * Lconst a.T * τ' * ‖v‖ :=
      mul_le_mul_of_nonneg_right hGn (norm_nonneg _)
    nlinarith [norm_nonneg w, norm_nonneg v]
  · -- rank
    change finrank ℂ a.K < finrank ℂ (Pw d a.K)
    rw [finrank_Pw, a.block.finrank_eq]
    nlinarith [a.one_le_q]

/-- The levels, by recursion with choice. -/
def levelSeq : ℕ → Level
  | 0 => baseLevel
  | n + 1 => (Classical.choice ((levelSeq n).exists_next n)).1

/-- The links between consecutive levels. -/
def linkSeq (n : ℕ) : Link n (levelSeq n) (levelSeq (n + 1)) :=
  (Classical.choice ((levelSeq n).exists_next n)).2

theorem μmin_le_μ (k n : ℕ) (h : k ≤ n) : (levelSeq n).μmin ≤ (levelSeq k).μ := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp h
    exact (levelSeq 0).μmin_le
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h1 | rfl
    · have : (levelSeq (n + 1)).μmin = min (levelSeq n).μmin (levelSeq (n + 1)).μ :=
        (linkSeq n).μmin_eq
      rw [this]
      exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp h1))
    · exact (levelSeq (n + 1)).μmin_le

/-- **The Construction** of the paper, packaged as a `Tower` (see `Minimal/Tower.lean`). -/
def tower : Tower where
  K := fun n => (levelSeq n).K
  T := fun n => (levelSeq n).T
  V := fun n => (linkSeq n).V
  Vm := fun n => (linkSeq n).Vm
  Vp := fun n => (linkSeq n).Vp
  τ := fun n => (levelSeq n).τ
  μ := fun n => (levelSeq n).μ
  τ_pos := fun n => (levelSeq n).τ_pos
  μ_pos := fun n => (levelSeq n).μ_pos
  τ_zero := rfl
  μ_zero := rfl
  τ_half := fun n => (linkSeq n).τ_half
  γ_le := fun n k hk => (linkSeq n).γ_le.trans
    (mul_le_mul_of_nonneg_left (μmin_le_μ k n hk) (by positivity))
  norm_T := fun n => by
    have := (levelSeq n).norm_T
    have := (linkSeq n).τ_half
    have := (levelSeq (n + 1)).τ_pos
    linarith
  inter := fun n => (linkSeq n).inter
  aeval_le := fun n => (linkSeq n).aeval_le
  Vm_V := fun n => (linkSeq n).Vm_V
  Vp_V := fun n => (linkSeq n).Vp_V
  pyth := fun n => (linkSeq n).pyth
  reach := fun n => (linkSeq n).reach
  split := fun n => (linkSeq n).split
  rank_lt := fun n => (linkSeq n).rank_lt

theorem exists_tower : Nonempty Tower := ⟨tower⟩

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# The spaces `K_m` inside `ℓ²`, the operator `T`, the step "Limit", and the Theorem
(paper, end of §4 and §5 "Proof of the theorem")

Paper, §4–§5 (condensed): "The completion of ⋃ K_m is separable and infinite-dimensional; so it is unitarily
equivalent to ℓ². We fix such an equivalence and regard K_0 ⊂ K_1 ⊂ ⋯ as subspaces of ℓ²; the coordinates of ℓ²
play no role below. Let P_m be the orthogonal projection onto K_m; P_m ξ → ξ for all ξ ∈ ℓ². For A ∈ B(K_n),
A ⊗ 1 extends A with the same norm; iterating, A extends to Â ∈ B(ℓ²), and A ↦ Â is an isometric unital
homomorphism. By (a), T = lim T̂_n exists in norm, ‖T‖ ≤ 1, ‖T − T̂_n‖ ≤ 2τ_{n+1}. (4)
*Proof of the theorem.* Let M be a closed subspace of ℓ² invariant under T, {0} ≠ M ≠ ℓ²; take unit vectors
ξ ∈ M, ζ ⊥ M, so ⟨q(T)ξ, ζ⟩ = 0 for all polynomials q. Fix n ≥ 1 with a = P_{n−1}ξ, b = P_{n−1}ζ within 1/8 of ξ, ζ.
Put µ = µ_n. For N ≥ n let v = P_N ξ, w = P_N ζ, δ_N = ‖ξ − v‖ + ‖ζ − w‖ → 0. [Fibers, Splitting]
*Limit.* With q = z²p_A, Â = q(T̂_N), and (1), (4) give ‖q(T) − Â‖ ≤ 4L_N τ_{N+1} ≤ γ_{N+1}. As ‖Â‖ ≤ 1,
by (2) Re⟨q(T)ξ, ζ⟩ ≥ µ/2 − ρ_N − γ_{N+1} − δ_N ≥ µ/4 − δ_N > 0 for large N, a contradiction."

Lean.  The argument is written for any complete inner product space, the type variable `H` of this file, with
compatible isometries `J n : K_n → H` of dense union, and `H` is then taken to be `ℓ²(ℕ, ℂ) = lp (fun _ : ℕ => ℂ) 2`:
`exists_embed` gives isometries `J n : K_n → ℓ²` with `J (n+1) ∘ V n = J n` and dense union (built from nested
orthonormal bases), so the `K_m` sit inside `ℓ²` directly and the paper's passage through the completion of
⋃ K_m and a unitary equivalence is not needed; `P_m = J_m J_m*` (`proj`, `norm_sub_proj_le`,
`proj_tendsto`).  `exists_limit_op` gives `T` with `‖T‖ ≤ 1` and `‖T(J_n b) − J_n(T_n b)‖ ≤ 2τ_{n+1}‖b‖`
— this is the paper's (4), `‖T − T̂_n‖ ≤ 2τ_{n+1}`, restricted to `K_n`, which is all the proof uses; the
operators `Â` on `ℓ²` are not constructed (**form deviation**, see DEVIATIONS.md: instead of
`‖q(T) − Â‖ ≤ 4 L_N τ_{N+1}` the proof uses `‖q(T)(J_N v) − J_N(q(T_N) v)‖ ≤ 2(Σ i|q_i|)τ_{N+1}‖v‖ ≤ 4L_Nτ_{N+1}‖v‖`,
`aeval_inter`, and `‖q(T)‖ ≤ ‖q(T_N)‖ + 4L_Nτ_{N+1}`, `aeval_norm`).  `Tower.limit_step` is the displayed
inequality in contrapositive form — from `⟨q(T)ξ, ζ⟩ = 0` for all `q` it concludes
`µ/4 ≤ 2δ_N`, i.e. `µ/2 − ρ_N − γ_{N+1} − 2δ_N ≤ 0`, with `2δ_N` where the paper has `δ_N` (the paper uses
`‖Â‖ ≤ 1`; here `‖q(T)‖ ≤ 2` is used instead, since `Â` is not built) — and `Tower.no_invariant_subspace`
is the Theorem for any tower (`δ_N → 0` gives the contradiction either way).
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- The Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev ℓ2 : Type := lp (fun _ : ℕ => ℂ) 2

/-! ### Embedding the spaces `K_n` into `ℓ²` -/

section Embed

/-- `J n` embeds the spaces `K n` compatibly into a complete inner product space `H` (a type variable; `ℓ²` in
`exists_embed` and in `Minimal.Main`), with dense union: the Lean form of the paper's "regard K_0 ⊂ K_1 ⊂ ⋯ as
subspaces of ℓ²", whose union is dense. -/
structure IsEmbed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (J : ∀ n, K n →ₗᵢ[ℂ] H) : Prop where
  comp : ∀ n (v : K n), J (n + 1) (V n v) = J n v
  dense : ∀ (x : H) (δ : ℝ), 0 < δ → ∃ N, ∀ n, N ≤ n → ∃ v : K n, ‖x - J n v‖ ≤ δ

/-- An orthonormal basis of `E`, pushed through an isometry `V : E → F`, extends to an
orthonormal basis of `F`. -/
private theorem embed_extend {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (V : E →ₗᵢ[ℂ] F) (h : finrank ℂ E ≤ finrank ℂ F)
    (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) :
    ∃ b' : OrthonormalBasis (Fin (finrank ℂ F)) ℂ F, ∀ i, b' (Fin.castLE h i) = V (b i) := by
  classical
  let v : Fin (finrank ℂ F) → F := fun j =>
    if hj : j.val < finrank ℂ E then V (b ⟨j.val, hj⟩) else 0
  let s : Set (Fin (finrank ℂ F)) := {j | j.val < finrank ℂ E}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < finrank ℂ E := hi
    have hj' : j.val < finrank ℂ E := hj
    have h1 : s.domRestrict v ⟨i, hi⟩ = V (b ⟨i.val, hi'⟩) := dif_pos hi'
    have h2 : s.domRestrict v ⟨j, hj⟩ = V (b ⟨j.val, hj'⟩) := dif_pos hj'
    rw [h1, h2, LinearIsometry.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', fun i => ?_⟩
  have hi : (Fin.castLE h i).val < finrank ℂ E := i.isLt
  rw [hb' _ hi]
  exact dif_pos hi

/-- The standard unit vectors of `ℓ²`. -/
private def embed_e (i : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 i (1 : ℂ)

-- The following two proofs track proofs in Mathlib: that of `embed_e_orthonormal` tracks the proof
-- of `HilbertBasis.orthonormal`, and that of `embed_single` tracks the `lp.single_smul` step in
-- the proof of `HilbertBasis.hasSum_repr_symm`, both in
-- Mathlib/Analysis/InnerProductSpace/l2Space.lean:
--   Copyright (c) 2022 Heather Macbeth. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Heather Macbeth
private theorem embed_e_orthonormal : Orthonormal ℂ embed_e := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold embed_e
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem embed_single (i : ℕ) (a : ℂ) :
    (lp.single 2 i a : lp (fun _ : ℕ => ℂ) 2) = a • embed_e i := by
  unfold embed_e
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- The isometry sending the `i`-th vector of an orthonormal basis to the `i`-th unit vector. -/
private theorem embed_iso {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) :
    ∃ J : E →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ i, J (b i) = embed_e i.val := by
  let f : E →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 := b.toBasis.constr ℂ fun i => embed_e i.val
  have hf : ∀ i, f (b.toBasis i) = embed_e i.val := fun i => b.toBasis.constr_basis ℂ _ i
  have h1 : Orthonormal ℂ b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  have h2 : Orthonormal ℂ (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = embed_e ∘ Fin.val := funext hf
    rw [this]
    exact embed_e_orthonormal.comp _ Fin.val_injective
  exact ⟨f.isometryOfOrthonormal h1 h2, fun i => hf i⟩

/-- Paper, §4: "The completion of ⋃ K_m is separable and infinite-dimensional; so it is unitarily equivalent to ℓ².
We fix such an equivalence and regard K_0 ⊂ K_1 ⊂ ⋯ as subspaces of ℓ²."  Here, directly: compatible isometries
`J n : K_n → ℓ²` with dense union, for any sequence of finite-dimensional spaces with isometries
`V n : K_n → K_{n+1}` of increasing dimension. -/
theorem exists_embed (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (hV : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))) :
    ∃ J : ∀ n, K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, IsEmbed V J := by
  have hle : ∀ n, n ≤ finrank ℂ (K n) := fun n =>
    (strictMono_nat_of_lt_succ (f := fun n => finrank ℂ (K n)) hV).le_apply
  choose nxt hnxt using fun n => embed_extend (V n) (hV n).le
  let b : ∀ n, OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n) := fun n =>
    Nat.rec (motive := fun n => OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n))
      (stdOrthonormalBasis ℂ (K 0)) nxt n
  have hb : ∀ n i, b (n + 1) (Fin.castLE (hV n).le i) = V n (b n i) := fun n i =>
    hnxt n (b n) i
  choose J hJ using fun n => embed_iso (b n)
  refine ⟨J, ?_, ?_⟩
  · intro n v
    have : (J (n + 1)).toLinearMap ∘ₗ (V n).toLinearMap = (J n).toLinearMap := by
      refine (b n).toBasis.ext fun i => ?_
      change J (n + 1) (V n (b n i)) = J n (b n i)
      rw [← hb, hJ, hJ]
      rfl
    exact LinearMap.congr_fun this v
  · intro x δ hδ
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hmem : (∑ i ∈ Finset.range N, (lp.single 2 i (x i) : lp (fun _ : ℕ => ℂ) 2)) ∈
        LinearMap.range (J n).toLinearMap := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i < finrank ℂ (K n) := (Finset.mem_range.mp hi).trans_le (hn.trans (hle n))
      rw [embed_single]
      exact Submodule.smul_mem _ _ ⟨b n ⟨i, hi'⟩, hJ n ⟨i, hi'⟩⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, ?_⟩
    have hv' : J n v = _ := hv
    rw [hv', ← dist_eq_norm, dist_comm]
    exact (hN N le_rfl).le


end Embed

/-! ### The projections `P_m = J_m J_m*` -/

section Proj

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `J*` for an isometry `J`. -/
def adj (J : E →ₗᵢ[ℂ] H) : H →L[ℂ] E := ContinuousLinearMap.adjoint J.toContinuousLinearMap

theorem adj_J (J : E →ₗᵢ[ℂ] H) (v : E) : adj J (J v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [adj, ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map v w

theorem inner_adj (J : E →ₗᵢ[ℂ] H) (x : H) (w : E) : ⟪w, adj J x⟫_ℂ = ⟪J w, x⟫_ℂ := by
  rw [adj, ContinuousLinearMap.adjoint_inner_right]; rfl

theorem norm_adj_le (J : E →ₗᵢ[ℂ] H) (x : H) : ‖adj J x‖ ≤ ‖x‖ := by
  have h1 : ‖adj J‖ ≤ 1 := by
    rw [adj, LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  simpa using (adj J).le_of_opNorm_le h1 x

/-- Paper: `P_m`, the orthogonal projection onto `K_m ⊂ ℓ²`; here `J J*` for an isometry `J : E → H`. -/
def proj (J : E →ₗᵢ[ℂ] H) (x : H) : H := J (adj J x)

/-- `x − P x` is orthogonal to the range of `J`. -/
theorem inner_sub_proj (J : E →ₗᵢ[ℂ] H) (x : H) (u : E) : ⟪J u, x - proj J x⟫_ℂ = 0 := by
  rw [proj, inner_sub_right, ← inner_adj, ← J.inner_map_map, sub_self]

/-- Best approximation: `‖x − P x‖ ≤ ‖x − J u‖` for every `u`. -/
theorem norm_sub_proj_le (J : E →ₗᵢ[ℂ] H) (x : H) (u : E) : ‖x - proj J x‖ ≤ ‖x - J u‖ := by
  have h : x - J u = (x - proj J x) + J (adj J x - u) := by
    rw [map_sub, proj]; abel
  have horth : ⟪x - proj J x, J (adj J x - u)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_sub_proj, map_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← h] at hp
  nlinarith [sq_nonneg ‖J (adj J x - u)‖, norm_nonneg (x - J u), norm_nonneg (x - proj J x)]

theorem norm_proj_eq (J : E →ₗᵢ[ℂ] H) (x : H) : ‖proj J x‖ = ‖adj J x‖ := J.norm_map _

theorem norm_proj_le (J : E →ₗᵢ[ℂ] H) (x : H) : ‖proj J x‖ ≤ ‖x‖ := by
  rw [norm_proj_eq]; exact norm_adj_le J x

end Proj

/-! ### The limit operator -/

namespace Tower

variable (𝔗 : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem τ_tendsto : Tendsto (fun n => 𝔗.τ (n + 1)) atTop (𝓝 0) := by
  have hle : ∀ n, 𝔗.τ (n + 1) ≤ (1 / 2) ^ (n + 1) := fun n => 𝔗.τ_le_pow (n + 1)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact this
  exact squeeze_zero (fun n => (𝔗.τ_pos _).le) hle hlim

omit [CompleteSpace H] in
/-- A vector of level `n` seen at a higher level `m`, with the accumulated defect
`Σ_{n<j≤m} τ_j ≤ 2τ_{n+1} − 2τ_{m+1}`. -/
private theorem exists_up' (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (n : ℕ) (v : 𝔗.K n) (m : ℕ) (hm : n ≤ m) :
    ∃ w : 𝔗.K m, J m w = J n v ∧
      ‖J m (𝔗.T m w) - J n (𝔗.T n v)‖ ≤ (2 * 𝔗.τ (n + 1) - 2 * 𝔗.τ (m + 1)) * ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, by simp⟩
  | succ m hm ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨𝔗.V m w, by rw [hJ.comp, hw], ?_⟩
    have hnorm : ‖w‖ = ‖v‖ := by
      rw [← (J m).norm_map w, hw, (J n).norm_map]
    have h1 : ‖J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)) - J m (𝔗.T m w)‖ ≤ 𝔗.τ (m + 1) * ‖v‖ := by
      rw [← hJ.comp m (𝔗.T m w), ← map_sub, LinearIsometry.norm_map, ← hnorm]
      exact 𝔗.inter m w
    have h2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)))
      (J m (𝔗.T m w)) (J n (𝔗.T n v))
    have h3 : 2 * 𝔗.τ (m + 1 + 1) * ‖v‖ ≤ 𝔗.τ (m + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith [𝔗.τ_half (m + 1)]) (norm_nonneg v)
    linarith

/-- The operator `J_n T_n J_n*` on `H`, i.e. `T_n` extended by zero (the paper's `T̂_n` instead acts as
`T_n ⊗ 1 ⊗ ⋯ ⊗ 1` on each `K_m`, `m > n`; see the module docstring and DEVIATIONS.md, F1). -/
private theorem exists_compress (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) :
    ∃ A : H →L[ℂ] H, (∀ x, ‖A x‖ ≤ ‖x‖) ∧ ∀ v, A (J n v) = J n (𝔗.T n v) := by
  refine ⟨(J n).toContinuousLinearMap ∘L 𝔗.T n ∘L adj (J n), ?_, ?_⟩
  · intro x
    have h3 := (𝔗.T n).le_of_opNorm_le (𝔗.norm_T_le_one n) (adj (J n) x)
    have h2 := norm_adj_le (J n) x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    linarith
  · intro v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, adj_J]

/-- Paper, §4 and (4): "T = lim T̂_n exists in norm and ‖T‖ ≤ 1, ‖T − T̂_n‖ ≤ 2τ_{n+1}" — here as the strong limit
of the compressions `J_m T_m J_m*`, with `‖T‖ ≤ 1` and `‖T(J_n b) − J_n(T_n b)‖ ≤ 2τ_{n+1}‖b‖`. -/
theorem exists_limit_op (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧
      ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
  choose A hA hAJ using 𝔗.exists_compress J
  have key : ∀ n (v : 𝔗.K n) m, n ≤ m →
      ‖A m (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
    intro n v m hm
    obtain ⟨w, hw, hb⟩ := 𝔗.exists_up' J hJ n v m hm
    rw [← hw, hAJ]
    have : 0 ≤ 𝔗.τ (m + 1) * ‖v‖ := mul_nonneg (𝔗.τ_pos _).le (norm_nonneg v)
    linarith
  have hC : ∀ x, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 3) (by linarith)
    have hs : Tendsto (fun n => 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3)) atTop (𝓝 0) := by
      simpa using (𝔗.τ_tendsto.const_mul 2).mul_const (‖x‖ + ε / 3)
    obtain ⟨n, hn1, hn2⟩ :=
      ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
        (eventually_ge_atTop N)).exists
    obtain ⟨v, hv⟩ := hN n hn2
    refine ⟨n, fun m hm => ?_⟩
    have hvn : ‖v‖ ≤ ‖x‖ + ε / 3 := by
      rw [← (J n).norm_map v]
      have := norm_sub_norm_le (J n v) x
      rw [norm_sub_rev] at this
      linarith
    have h1 := key n v m hm
    have h2 := hA m (x - J n v)
    have h3 := hA n (x - J n v)
    have h4 : 2 * 𝔗.τ (n + 1) * ‖v‖ ≤ 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3) :=
      mul_le_mul_of_nonneg_left hvn (by linarith [𝔗.τ_pos (n + 1)])
    have h5 : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hAJ]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v))) (A n (x - J n v))
    have h7 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n (𝔗.T n v))
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact le_of_tendsto' (hf x).norm (fun m => hA m x)
  refine ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, fun n v => ?_⟩
  refine le_of_tendsto ((hf (J n v)).sub_const (J n (𝔗.T n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm using key n v m hm

private theorem aeval_chain (p : ℂ[X]) (n m : ℕ) (hm : n ≤ m) :
    ‖aeval (𝔗.T m) p‖ ≤
      ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1)) - 2 * (ell p * 𝔗.τ (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => linarith
  | succ m hm ih =>
    have h1 := 𝔗.aeval_le m p
    have h2 : ell p * 𝔗.τ (m + 1 + 1) ≤ ell p * (𝔗.τ (m + 1) / 2) :=
      mul_le_mul_of_nonneg_left (𝔗.τ_half (m + 1)) (ell_nonneg p)
    linarith

/-- What the Limit step uses about `T`: `‖q(T) − q(T̂_N)‖ ≤ (Σ i|q_i|)‖T − T̂_N‖ ≤ 2(Σ i|q_i|)τ_{N+1}`
(from (1) and (4)) restricted to `K_N` (`aeval_inter`), and the norm bound `‖q(T)‖ ≤ ‖q(T_N)‖ + 2(Σ i|q_i|)τ_{N+1}`
(`aeval_norm`). -/
structure IsLimit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : Prop where
  norm_le : ‖T‖ ≤ 1
  aeval_inter : ∀ n (p : ℂ[X]) (v : 𝔗.K n),
    ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ 2 * (ell p * 𝔗.τ (n + 1)) * ‖v‖
  aeval_norm : ∀ n (p : ℂ[X]), ‖aeval T p‖ ≤ ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1))

omit [CompleteSpace H] in
theorem isLimit_of_inter (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (hi : ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖) :
    𝔗.IsLimit J T := by
  have hinter : ∀ n (p : ℂ[X]) (v : 𝔗.K n),
      ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ 2 * (ell p * 𝔗.τ (n + 1)) * ‖v‖ := by
    intro n p v
    have h1 : ‖T ∘L (J n).toContinuousLinearMap - (J n).toContinuousLinearMap ∘L 𝔗.T n‖ ≤
        2 * 𝔗.τ (n + 1) :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith [𝔗.τ_pos (n + 1)]) (fun w => hi n w)
    have h2 := norm_aeval_intertwine T (𝔗.T n) (J n).toContinuousLinearMap hT
      (𝔗.norm_T_le_one n) p
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (ell_nonneg p))
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ h3 v
    calc _ ≤ ell p * (2 * 𝔗.τ (n + 1)) * ‖v‖ := h4
      _ = _ := by ring
  refine ⟨hT, hinter, fun n p => ?_⟩
  set C := ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1)) with hCdef
  have hC : 0 ≤ C := by
    have := mul_nonneg (ell_nonneg p) (𝔗.τ_pos (n + 1)).le
    have := norm_nonneg (aeval (𝔗.T n) p)
    linarith
  have hlev : ∀ m, n ≤ m → ∀ v : 𝔗.K m, ‖aeval T p (J m v)‖ ≤ C * ‖J m v‖ := by
    intro m hm v
    have h1 := hinter m p v
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ (𝔗.aeval_chain p n m hm) v
    have h3 := norm_sub_norm_le (aeval T p (J m v)) (J m (aeval (𝔗.T m) p v))
    rw [LinearIsometry.norm_map] at h3 ⊢
    rw [← hCdef] at h2
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have hclosed : IsClosed {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} :=
    isClosed_le (aeval T p).continuous.norm (continuous_const.mul continuous_norm)
  have hx : x ∈ closure {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
    obtain ⟨v, hv⟩ := hN (max N n) (le_max_left _ _)
    refine ⟨J _ v, hlev _ (le_max_right _ _) v, ?_⟩
    rw [dist_eq_norm]
    linarith
  rwa [hclosed.closure_eq] at hx

theorem exists_limit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, 𝔗.IsLimit J T := by
  obtain ⟨T, hT, hi⟩ := 𝔗.exists_limit_op J hJ
  exact ⟨T, 𝔗.isLimit_of_inter J hJ T hT hi⟩

/-! ### The Limit step and the Theorem -/

omit [CompleteSpace H] in
theorem J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    J (n + k) (𝔗.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

/-- `P_N a = a` for `a ∈ K_n ⊂ K_N`: `J_N* (J_n a) = a` seen in `K_N`. -/
theorem adj_J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    adj (J (n + k)) (J n v) = 𝔗.up n k v := by
  rw [← 𝔗.J_up J hJ n k v, adj_J]

/-- Paper: "δ_N → 0": `‖x − P_N x‖ → 0`. -/
theorem proj_tendsto (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (x : H) :
    Tendsto (fun N => ‖x - proj (J N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt ((norm_sub_proj_le (J n) x v).trans hv) (by linarith)

omit [CompleteSpace H] in
private theorem aeval_mem (T : H →L[ℂ] H) (M : Submodule ℂ H) (hinv : ∀ x ∈ M, T x ∈ M)
    (p : ℂ[X]) (x : H) (hx : x ∈ M) : aeval T p x ∈ M := by
  have hpow : ∀ j : ℕ, (T ^ j) x ∈ M := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ']
      exact hinv _ ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact M.add_mem hp hq
  | monomial j a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact M.smul_mem a (hpow j)

omit [CompleteSpace H] in
private theorem exists_unit (M : Submodule ℂ H) (h : M ≠ ⊥) : ∃ x ∈ M, ‖x‖ = 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, M.smul_mem _ hx, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

/-- **Limit step** (paper), at base level `b` (the paper's `n − 1`) and height `k` (`N = b + 1 + k`): if
`⟨q(T)ξ, ζ⟩ = 0` for all `q`, `‖ξ‖ = ‖ζ‖ = 1`, and `P_b ξ, P_b ζ` are within `1/8` of `ξ, ζ`, then
`µ_{b+1}/4 ≤ 2 δ_N` where `δ_N = ‖ξ − P_Nξ‖ + ‖ζ − P_Nζ‖`.  In the proof, `a = P_bξ`, `b = P_bζ` are
`adj (J b) ξ`, `adj (J b) ζ` seen in `K_b`, and `v = P_Nξ`, `w = P_Nζ` are `adj (J N) ξ`, `adj (J N) ζ` in `K_N`. -/
theorem limit_step (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (horth : ∀ q : ℂ[X], ⟪ζ, aeval T q ξ⟫_ℂ = 0) (b : ℕ)
    (hb1 : ‖ξ - proj (J b) ξ‖ ≤ 1 / 8) (hb2 : ‖ζ - proj (J b) ζ‖ ≤ 1 / 8) (k : ℕ) :
    𝔗.μ (b + 1) / 4 ≤
      2 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖) := by
  -- a = P_b ξ, b = P_b ζ : 7/8 ≤ ‖a‖ ≤ 1
  have ha1 : ‖adj (J b) ξ‖ ≤ 1 := (norm_adj_le (J b) ξ).trans hξ.le
  have hb1' : ‖adj (J b) ζ‖ ≤ 1 := (norm_adj_le (J b) ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖adj (J b) ξ‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J b) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖adj (J b) ζ‖ := by
    have := norm_sub_norm_le ζ (ζ - proj (J b) ζ)
    rw [sub_sub_cancel, norm_proj_eq, hζ] at this
    linarith
  -- v = P_N ξ, w = P_N ζ : ‖v‖, ‖w‖ ≤ 1
  have hv1 : ‖adj (J (b + 1 + k)) ξ‖ ≤ 1 := (norm_adj_le _ ξ).trans hξ.le
  have hw1 : ‖adj (J (b + 1 + k)) ζ‖ ≤ 1 := (norm_adj_le _ ζ).trans hζ.le
  -- ‖v − a‖ ≤ 1/8 in K_N:  v − a = P_N (ξ − P_b ξ)
  have hup : ∀ x : H, adj (J (b + 1 + k)) (proj (J b) x) =
      𝔗.up (b + 1) k (𝔗.V b (adj (J b) x)) := by
    intro x
    rw [proj, ← hJ.comp b, 𝔗.adj_J_up J hJ (b + 1) k]
  have hva : ‖adj (J (b + 1 + k)) ξ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ξ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb1
  have hwb : ‖adj (J (b + 1 + k)) ζ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ζ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb2
  -- Fibers: the family A_s and C with Re⟨Cv, w⟩ ≥ µ/2
  obtain ⟨A, hA, hC⟩ := 𝔗.fibers b k _ _ ha1 ha2 hb1' hb2' _ _ hva hwb
  -- Splitting: A' ∈ I₁(T_N) with ‖A' − C‖ ≤ ρ_N
  obtain ⟨A', hA', hAC⟩ := 𝔗.splitting (b + 1) k A hA
  -- A' = q(T_N), q = z² p, Σ(i+1)|p_i| ≤ L_N
  obtain ⟨p, hp, hpL⟩ := (Lconst_spec (𝔗.T (b + 1 + k))).2 A' hA'
  have hellq : ell (X ^ 2 * p) ≤ 2 * Lconst (𝔗.T (b + 1 + k)) := (ell_X2_mul_le p).trans (by linarith)
  -- Paper, Limit: "(1), (4) give ‖q(T) − Â‖ ≤ 4 L_N τ_{N+1} ≤ γ_{N+1}" (here on K_N)
  have hγ : 2 * (ell (X ^ 2 * p) * 𝔗.τ (b + 1 + k + 1)) ≤ 𝔗.gam (b + 1 + k + 1) := by
    rw [gam_succ]
    have h1 := mul_le_mul_of_nonneg_right hellq (𝔗.τ_pos (b + 1 + k + 1)).le
    have h2 : 0 ≤ Lconst (𝔗.T (b + 1 + k)) * 𝔗.τ (b + 1 + k + 1) :=
      mul_nonneg (by linarith [one_le_Lconst (𝔗.T (b + 1 + k))]) (𝔗.τ_pos _).le
    linarith
  have hγ1 := 𝔗.gam_le (b + 1 + k)
  -- ‖q(T)‖ ≤ ‖Â‖ + γ_{N+1} ≤ 2
  have hqT : ‖aeval T (X ^ 2 * p)‖ ≤ 2 := by
    have h1 := hT.aeval_norm (b + 1 + k) (X ^ 2 * p)
    rw [← hp] at h1
    linarith [hA'.2]
  have hinter := hT.aeval_inter (b + 1 + k) (X ^ 2 * p) (adj (J (b + 1 + k)) ξ)
  rw [← hp] at hinter
  -- ⟨q(T)ξ, ζ⟩ = ⟨q(T)ξ, ζ − w⟩ + ⟨q(T)(ξ − v), w⟩ + ⟨(q(T) − Â)v, w⟩ + ⟨(A' − C)v, w⟩ + ⟨Cv, w⟩
  have hid : ⟪ζ, aeval T (X ^ 2 * p) ξ⟫_ℂ =
      ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 2 * p) ξ⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T (X ^ 2 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T (X ^ 2 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
          J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, 𝔗.Cop (b + 1) k A (adj (J (b + 1 + k)) ξ)⟫_ℂ := by
    rw [sub_apply, inner_sub_right (𝕜 := ℂ) (adj (J (b + 1 + k)) ζ),
      ← (J (b + 1 + k)).inner_map_map (adj (J (b + 1 + k)) ζ) (A' _)]
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  -- the four error terms
  have e1 : ‖⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 2 * p) ξ⟫_ℂ‖ ≤
      ‖ζ - proj (J (b + 1 + k)) ζ‖ * 2 := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := (aeval T (X ^ 2 * p)).le_of_opNorm_le hqT ξ
    rwa [hξ, mul_one] at this
  have e2 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤
      1 * (2 * ‖ξ - proj (J (b + 1 + k)) ξ‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · exact (aeval T (X ^ 2 * p)).le_of_opNorm_le hqT _
  have e3 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤ 1 * (𝔗.gam (b + 1 + k + 1) * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · refine hinter.trans ?_
      exact mul_le_mul hγ hv1 (norm_nonneg _) (𝔗.gam_nonneg _)
  have e4 : ‖⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ‖ ≤
      1 * (𝔗.rho (b + 1) k * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hw1 ?_ (norm_nonneg _) zero_le_one)
    exact ((A' - 𝔗.Cop (b + 1) k A).le_opNorm _).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
  -- ρ_N + γ_{N+1} = Σ_{b+1 < m ≤ N+1} γ_m ≤ µ_{b+1}/4
  have hρ : 𝔗.rho (b + 1) k + 𝔗.gam (b + 1 + k + 1) ≤ 𝔗.μ (b + 1) / 4 := by
    have h := 𝔗.sum_gam_le (b + 1) (k + 1)
    rw [Finset.sum_range_succ, show b + 1 + 1 + k = b + 1 + k + 1 by ring] at h
    have : (0 : ℝ) < (1 / 2) ^ (k + 1 + 2) := by positivity
    rw [rho]
    nlinarith [𝔗.μ_pos (b + 1)]
  -- combine: 0 = Re⟨q(T)ξ, ζ⟩ ≥ µ/2 − ρ_N − γ_{N+1} − 2δ_N
  have h0 := horth (X ^ 2 * p)
  rw [hid] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have r1 := Complex.abs_re_le_norm
    ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 2 * p) ξ⟫_ℂ
  have r2 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r3 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r4 := Complex.abs_re_le_norm
    ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

/-- **The Theorem, for any tower**: the limit operator `T` on `H` has no closed invariant subspace
other than `{0}` and `H` (with `H = ℓ²` this is Theorem 1.1, `Minimal.Main`). -/
theorem no_invariant_subspace (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hinv : ∀ x ∈ M, T x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  -- "Let M be a closed subspace of ℓ² invariant under T, {0} ≠ M ≠ ℓ²; take unit vectors ξ ∈ M, ζ ⊥ M"
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  have : CompleteSpace M := hM.completeSpace_coe
  have horth : Mᗮ ≠ ⊥ := fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨ξ, hξM, hξ⟩ := exists_unit M hbot
  obtain ⟨ζ, hζM, hζ⟩ := exists_unit Mᗮ horth
  -- "then ⟨q(T)ξ, ζ⟩ = 0 for all polynomials q"
  have hq : ∀ q : ℂ[X], ⟪ζ, aeval T q ξ⟫_ℂ = 0 := fun q =>
    Submodule.inner_left_of_mem_orthogonal (aeval_mem T M hinv q ξ hξM) hζM
  -- "Fix n ≥ 1 with a = P_{n−1}ξ, b = P_{n−1}ζ within 1/8 of ξ, ζ"
  have h1 := 𝔗.proj_tendsto J hJ ξ
  have h2 := 𝔗.proj_tendsto J hJ ζ
  obtain ⟨b, hb⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8)))).exists
  -- "≥ µ/4 − δ_N > 0 for large N, a contradiction"
  have hμ := 𝔗.μ_pos (b + 1)
  have hshift : Tendsto (fun k : ℕ => b + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k => 2 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖))
      atTop (𝓝 0) := by
    have := ((h1.comp hshift).add (h2.comp hshift)).const_mul 2
    simpa [Function.comp_def] using this
  have h4 := ge_of_tendsto' h3 fun k => 𝔗.limit_step J hJ T hT ξ ζ hξ hζ hq b hb.1.le hb.2.le k
  linarith

end Tower

end IspMinimal


end
end

section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/



/-!
# Theorem 1.1 of the paper

Paper: "**Theorem 1.1.** There is a bounded operator T on ℓ² whose only closed invariant subspaces are
{0} and ℓ²."

Lean: `IspMinimal.exists_no_invariant_subspace` is this statement, with `ℓ² = ℓ²(ℕ, ℂ)`
(`lp (fun _ : ℕ => ℂ) 2`); `IspMinimal.theorem` restates it existentially — there is a separable
infinite-dimensional complex Hilbert space `H` carrying such an operator — the form that answers the
invariant subspace problem as usually posed (`ℓ²` is such a space: `ℓ2_separable`, `ℓ2_not_finiteDimensional`, and Mathlib's
instances for completeness and the inner product).
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- Theorem 1.1 of the paper, on `ℓ²(ℕ, ℂ)`. -/
theorem exists_no_invariant_subspace :
    ∃ T : ℓ2 →L[ℂ] ℓ2, ∀ M : Submodule ℂ ℓ2,
      IsClosed (M : Set ℓ2) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  obtain ⟨J, hJ⟩ := exists_embed tower.K tower.V tower.rank_lt
  obtain ⟨T, hT⟩ := tower.exists_limit J hJ
  exact ⟨T, fun M hM hinv => tower.no_invariant_subspace J hJ T hT M hM hinv⟩

end IspMinimal

end
end
noncomputable section
open OMA.S_mo_469330 MeasureTheory Topology Filter
open scoped ComplexConjugate InnerProductSpace
namespace Spherical469330

local instance circMeas : MeasurableSpace Circle := borel Circle
local instance circBorel : BorelSpace Circle := ⟨rfl⟩

abbrev μ : Measure Circle :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
local instance prob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩

lemma intC {E : Type} [NormedAddCommGroup E] {f : Circle → E} (h : Continuous f) :
    Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def avg (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    C(Circle, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ z, f z ∂μ
      map_add' := fun f g => integral_add (intC f.continuous) (intC g.continuous)
      map_smul' := fun r f => integral_smul r f } 1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono (intC f.continuous.norm) (integrable_const ‖f‖)
          (fun z => f.norm_coe_le_norm z)).trans (by simp)))

def rot (z : Circle) : SL2 :=
  ⟨!![(z:ℂ).re, -(z:ℂ).im; (z:ℂ).im, (z:ℂ).re], by
    simpa [Matrix.det_fin_two, Complex.normSq_apply] using Circle.normSq_coe z⟩

lemma continuous_rot : Continuous rot := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma rot_exp (t : ℝ) : rot (Circle.exp t) = OMA.S_mo_469330.rotation t := by
  apply Subtype.ext
  simp [rot, OMA.S_mo_469330.rotation, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma rot_mul (u v : Circle) : rot (u*v) = rot u * rot v := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] lemma rot_one : rot 1 = 1 := by
  simpa using (mul_left_cancel (show rot 1 * rot 1 = rot 1 * 1 by
    rw [← rot_mul, mul_one, mul_one]))

def reflect (g : SL2) : SL2 :=
  ⟨!![g 1 1, g 0 1; g 1 0, g 0 0], by
    have hd := g.property; rw [Matrix.det_fin_two] at hd; simp [Matrix.det_fin_two]; linarith⟩

lemma reflect_mul (g h : SL2) : reflect (g*h) = reflect h * reflect g := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] lemma reflect_rot (z : Circle) : reflect (rot z) = rot z := rfl

def unitDir (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨z / ↑‖z‖, mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

lemma refl_conj (g : SL2) : ∃ z, rot z * g = reflect g * rot z := by
  suffices ∃ z : Circle, (z:ℂ).re * (g 0 0 - g 1 1) = (z:ℂ).im * (g 0 1 + g 1 0) by
    obtain ⟨z,hz⟩ := this
    refine ⟨z, ?_⟩
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflect, rot, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  let a : ℂ := ⟨g 0 1 + g 1 0, g 0 0 - g 1 1⟩
  by_cases h : a = 0
  · exact ⟨1, by simpa [a] using congrArg Complex.im h⟩
  refine ⟨unitDir a h, ?_⟩
  change (a / ↑‖a‖).re * a.im = (a / ↑‖a‖).im * a.re
  simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring

-- The real-linear action written in complex coordinates.
def act (g : SL2) (w : ℂ) : ℂ :=
  ⟨g 0 0 * w.re + g 0 1 * w.im, g 1 0 * w.re + g 1 1 * w.im⟩

lemma act_mul (g h : SL2) (w : ℂ) : act (g*h) w = act g (act h w) := by
  apply Complex.ext <;> simp [act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] lemma act_one (w : ℂ) : act 1 w = w := by
  apply Complex.ext <;> simp [act]

@[simp] lemma act_rot (u : Circle) (w : ℂ) : act (rot u) w = u * w := by
  apply Complex.ext <;> simp [act, rot] <;> ring

lemma act_real (g : SL2) (r : ℝ) (w : ℂ) : act g (r * w) = r * act g w := by
  apply Complex.ext <;> simp [act] <;> ring

lemma anz (g : SL2) (z : Circle) : act g z ≠ 0 := by
  intro h
  apply z.coe_ne_zero
  rw [← act_one z, ← inv_mul_cancel g, act_mul, h]
  apply Complex.ext <;> simp [act]

lemma act_cont {X : Type} [TopologicalSpace X] {g : X → SL2} {z : X → ℂ}
    (hg : Continuous g) (hz : Continuous z) : Continuous fun x => act (g x) (z x) := by
  have he : (fun x => act (g x) (z x)) = fun x => ((act (g x) (z x)).re : ℂ) + (act (g x) (z x)).im * Complex.I := funext fun x => (Complex.re_add_im _).symm
  rw [he]
  unfold act
  simp only
  fun_prop

def ell (g : SL2) (z : Circle) := Real.log ‖act g z‖

lemma ell_cont {X : Type} [TopologicalSpace X] {g : X → SL2} {z : X → Circle}
    (hg : Continuous g) (hz : Continuous z) : Continuous fun x => ell (g x) (z x) :=
  (act_cont hg (continuous_subtype_val.comp hz)).norm.log fun _ => norm_ne_zero_iff.mpr (anz _ _)

@[simp] lemma ell_rot (u z : Circle) : ell (rot u) z = 0 := by
  simp [ell, Circle.norm_coe]
@[simp] lemma ell_one (z : Circle) : ell 1 z = 0 := by simp [ell, Circle.norm_coe]

def dir (g : SL2) (z : Circle) := unitDir (act g z) (anz g z)

lemma cocycle (g h : SL2) (z : Circle) :
    ell (g*h) z = ell h z + ell g (dir h z) := by
  have eq : (‖act h z‖ : ℂ) * dir h z = act h z := by
    change (‖act h z‖ : ℂ) * (act h z / ↑‖act h z‖) = _
    field_simp [anz]
  unfold ell
  rw [act_mul]
  conv_lhs => rw [← eq]
  rw [ act_real, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    Real.log_mul (norm_ne_zero_iff.mpr (anz _ _)) (norm_ne_zero_iff.mpr (anz _ _))]

lemma cocycle_rot (g h : SL2) (u z : Circle) :
    ell (g * rot u * h) z = ell h z + ell g (u * dir h z) := by
  rw [cocycle]
  simp [ell, act_mul]

lemma circle_moment (n : ℕ) (hn : n ≠ 0) : (∫ z : Circle, (z:ℂ)^n ∂μ) = 0 := by
  let u := Circle.exp (Real.pi / n)
  have hu : (u : ℂ)^n = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, Complex.ofReal_div]
    push_cast
    convert Complex.exp_pi_mul_I using 2
    field_simp
  have h := integral_mul_left_eq_self (μ := μ) (fun z : Circle => (z:ℂ)^n) u
  simp only [Circle.coe_mul, mul_pow, hu, neg_one_mul, integral_neg] at h
  exact neg_eq_self.mp h

lemma geom_mean (q : ℂ) (hq : ‖q‖ < 1) :
    (∫ z : Circle, (1 - q * (z:ℂ)^2)⁻¹ ∂μ) = 1 := by
  let w : C(Circle,ℂ) := ⟨fun z => q * (z:ℂ)^2, by fun_prop⟩
  have hw (z : Circle) : ‖w z‖ = ‖q‖ := by
    change ‖q * (z:ℂ)^2‖ = _
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  have hh := (summable_geometric_of_norm_lt_one
    (lt_of_le_of_lt ((w.norm_le (norm_nonneg q)).mpr (fun z => (hw z).le)) hq)).hasSum
  let s := ∑' n : ℕ, w ^ n
  have hs (z : Circle) : s z = (1 - q * (z:ℂ)^2)⁻¹ := by
    have he := hh.mapL (ContinuousMap.evalCLM ℝ z)
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.pow_apply] at he
    exact he.unique (hasSum_geometric_of_norm_lt_one ((hw z).trans_lt hq))
  simp_rw [← hs]
  change avg ℂ s = 1
  apply (hh.mapL (avg ℂ)).unique
  convert! hasSum_ite_eq (0:ℕ) (1:ℂ) using 1
  funext n
  change (∫ z, (w ^ n) z ∂μ) = _
  by_cases hn : n = 0
  · simp [hn]
  simp only [w, ContinuousMap.pow_apply, ContinuousMap.coe_mk, mul_pow, ← pow_mul,
    integral_const_mul, circle_moment (2*n) (mul_ne_zero (by decide) hn), mul_zero, if_neg hn]

lemma poisson_id {w : ℂ} (hw : ‖w‖ < 1) :
    (2 * ((1-w)⁻¹ : ℂ).re - 1) * ‖1-w‖^2 = 1 - ‖w‖^2 := by
  have h : 1 - w ≠ 0 := sub_ne_zero.mpr fun he => by rw [← he, norm_one] at hw; exact lt_irrefl _ hw
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.inv_re]
  have hn : Complex.normSq (1-w) ≠ 0 := by rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hn]
  simp [Complex.normSq_apply]
  ring

lemma det_formula (g : SL2) :
    ∃ a b : ℂ, ‖a‖^2 - ‖b‖^2 = 1 ∧
      ∀ z : Circle, ‖act g z‖ = ‖a + b * (z:ℂ)^2‖ := by
  let a : ℂ := ⟨(g 0 0 + g 1 1)/2, (g 0 1 - g 1 0)/2⟩
  let b : ℂ := ⟨(g 0 0 - g 1 1)/2, -(g 0 1 + g 1 0)/2⟩
  refine ⟨a,b,?_,fun z => ?_⟩
  · have hd := g.property
    rw [Matrix.det_fin_two] at hd
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, a, b]
    linarith
  have eq : conj (act g z) * (z:ℂ) = a + b * (z:ℂ)^2 := by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    apply Complex.ext <;> simp [a, b, act, pow_two]
    · linear_combination (g 0 0 + g 1 1)/2 * hz
    · linear_combination (g 0 1 - g 1 0)/2 * hz
  rw [← eq, norm_mul, Circle.norm_coe, mul_one, RCLike.norm_conj]

lemma mean_density (g : SL2) : (∫ z, Real.exp (-2 * ell g z) ∂μ) = 1 := by
  obtain ⟨a,b,hd,he⟩ := det_formula g
  have ha : 0 < ‖a‖ := by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]
  have h0 := norm_pos_iff.mp ha
  let q := -b / a
  have hq : ‖q‖ < 1 := by
    rw [show q = -b / a from rfl, norm_div, norm_neg, div_lt_one ha]
    nlinarith [norm_nonneg b]
  let w := fun z : Circle => q * (z:ℂ)^2
  have hw (z) : ‖w z‖ = ‖q‖ := by simp [w, Circle.norm_coe]
  have hf : Continuous (fun z => (1 - w z)⁻¹) := by
    apply Continuous.inv₀ (by unfold w; fun_prop)
    intro z h
    have h' := (hw z).trans_lt hq
    rw [← sub_eq_zero.mp h, norm_one] at h'
    exact lt_irrefl _ h'
  have eq (z) : Real.exp (-2 * ell g z) = 2 * ((1-w z)⁻¹ : ℂ).re - 1 := by
    rw [ell, neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (anz _ _)),
      ← pow_two, he, show a + b * (z:ℂ)^2 = a * (1-w z) by unfold w q; field_simp; ring,
      norm_mul, mul_pow]
    have hne := norm_ne_zero_iff.mpr (show 1 - w z ≠ 0 from fun h =>
      by have h' := (hw z).trans_lt hq; rw [← sub_eq_zero.mp h, norm_one] at h'; exact lt_irrefl _ h')
    rw [inv_eq_one_div, div_eq_iff (by positivity), mul_left_comm, poisson_id ((hw z).trans_lt hq),
      hw, show q = -b / a from rfl, norm_div, norm_neg, div_pow, mul_sub, mul_one,
      mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'), hd]
  have hi : (∫ z, ((1-w z)⁻¹ : ℂ).re ∂μ) = 1 := by
    exact (integral_re (intC hf)).trans (congrArg Complex.re (geom_mean q hq))
  simp_rw [eq]
  have hc : Continuous (fun z => 2 * ((1-w z)⁻¹ : ℂ).re) := continuous_const.mul (Complex.continuous_re.comp hf)
  rw [integral_sub (intC hc) (integrable_const _),
    integral_const_mul, hi]
  norm_num

def stretch : SL2 := ⟨!![2,0;0,1/2], by norm_num [Matrix.det_fin_two]⟩

lemma drift_pos : 0 < ∫ z, ell stretch z ∂μ := by
  let f := fun z => -2 * ell stretch z
  have hc : Continuous f := continuous_const.mul (ell_cont continuous_const continuous_id)
  have h1 : f 1 ≠ 0 := by
    have ht : act stretch (1:Circle) = (2:ℂ) := by apply Complex.ext <;> simp [act, stretch]
    unfold f ell
    rw [ht]
    exact mul_ne_zero (by norm_num) (Real.log_pos (by norm_num)).ne'
  have h := integral_pos_of_integrable_nonneg_nonzero
    (μ := μ) (hc.rexp.sub (hc.add continuous_const))
    (intC (hc.rexp.sub (hc.add continuous_const)))
    (fun z => sub_nonneg.mpr (Real.add_one_le_exp (f z)))
    (sub_pos.mpr (Real.add_one_lt_exp h1)).ne'
  change 0 < ∫ z, Real.exp (f z) - (f z + 1) ∂μ at h
  have hfc : Continuous (fun z => f z + 1) := hc.add continuous_const
  rw [integral_sub (intC hc.rexp) (intC hfc),
    integral_add (intC hc) (integrable_const _)] at h
  unfold f at h
  rw [mean_density, integral_const_mul] at h
  simp at h
  linarith

section Algebra
open NormedSpace
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance ratA : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A

def wave (D : A) : C(SL2,C(Circle,A)) :=
  (⟨fun x => exp (ell x.1 x.2 • D),
    exp_continuous.comp ((ell_cont continuous_fst continuous_snd).smul continuous_const)⟩ : C(SL2 × Circle,A)).curry

def phi (D : A) (g : SL2) := ∫ z, exp (ell g z • D) ∂μ

lemma wave_val (D : A) (g : SL2) (z : Circle) : wave D g z = exp (ell g z • D) := rfl

lemma phi_cont (D : A) : Continuous (phi D) := (avg A).continuous.comp (wave D).continuous

@[simp] lemma phi_one (D : A) : phi D 1 = 1 := by simp [phi, exp_zero]

def slope (A : Type) [NormedRing A] [NormedAlgebra ℝ A] : A →L[ℝ] C(Circle,A) where
  toFun D := ⟨fun z => ell stretch z • D, (ell_cont continuous_const continuous_id).smul continuous_const⟩
  map_add' D E := by ext z; exact smul_add _ _ _
  map_smul' r D := by ext z; exact smul_comm _ _ _
  cont := (show Continuous (fun D : A => (⟨fun z => ell stretch z • D, (ell_cont continuous_const continuous_id).smul continuous_const⟩ : C(Circle,A))) from
    (⟨fun p => ell stretch p.2 • p.1, (ell_cont continuous_const continuous_snd).smul continuous_fst⟩ : C(A × Circle,A)).curry.continuous)

lemma phi_open : ∀ᶠ D : A in 𝓝 0,
    map (fun X => phi X stretch) (𝓝 D) = 𝓝 (phi D stretch) := by
  let r := ∫ z, ell stretch z ∂μ
  let e : A ≃L[ℝ] A :=
    { LinearEquiv.smulOfNeZero ℝ A r drift_pos.ne' with
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  have hd : HasStrictFDerivAt (fun X : A => phi X stretch) (e : A →L[ℝ] A) 0 := by
    have h : HasStrictFDerivAt exp (1 : C(Circle,A) →L[ℝ] C(Circle,A)) (slope A 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero
    have hh := (avg A).hasStrictFDerivAt.comp 0 (h.comp 0 (slope A).hasStrictFDerivAt)
    convert! hh using 1
    · funext X
      change _ = ∫ z, exp (slope A X) z ∂μ
      apply integral_congr_ae
      filter_upwards with z
      let ev : C(Circle,A) →+* A :=
        { toFun := fun f => f z
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact (map_exp ev (ContinuousMap.evalCLM ℝ z).continuous (slope A X)).symm
    · ext X
      exact (integral_smul_const (fun z => ell stretch z) X (μ := μ)).symm
  have he := hd.mem_toOpenPartialHomeomorph_source
  filter_upwards [(hd.toOpenPartialHomeomorph _).open_source.mem_nhds he] with D hD
  exact (hd.toOpenPartialHomeomorph _).map_nhds_eq hD

def Good (D : A) := ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ‖D - (-r) • (1:A)‖ < r

lemma choose_parameter (T : A) :
    ∃ D : A, Good D ∧ ∃ a b : ℝ, b ≠ 0 ∧ phi D stretch = a • (1:A) + b • T := by
  have hs : Tendsto (fun r : ℝ => (-r) • (1:A)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => (-r) • (1:A)) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨r, ⟨hr,hr'⟩,hop⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num) |>.filter_mono nhdsWithin_le_nhds)).and
    (hs.eventually phi_open)).exists
  change 0 < r at hr
  let D₀ := (-r) • (1:A)
  let S := (fun X : A => phi X stretch) '' Metric.ball D₀ r
  have hS : S ∈ 𝓝 (phi D₀ stretch) := by
    rw [← hop]
    exact image_mem_map (Metric.ball_mem_nhds D₀ hr)
  have ht : Tendsto (fun b : ℝ => phi D₀ stretch + b • T) (𝓝[>] 0) (𝓝 (phi D₀ stretch)) := by
    have h : Continuous (fun b : ℝ => phi D₀ stretch + b • T) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨b,hb,D,hD,he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually hS)).exists
  refine ⟨D, ⟨r,hr,hr', by simpa only [Metric.mem_ball, dist_eq_norm] using hD⟩,
    ∫ z, Real.exp (ell stretch z * -r) ∂μ, b, (show 0 < b from hb).ne', ?_⟩
  rw [show phi D stretch = _ from he]
  congr 1
  rw [← integral_smul_const]
  unfold phi D₀
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_smul, Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one, algebraMap_exp_comm]

lemma exp_split (D : A) (t s : ℝ) :
    exp ((t+s) • D) = exp (t • D) * exp (s • D) := by
  rw [add_smul, exp_add_of_commute (((Commute.refl D).smul_left t).smul_right s)]

lemma prod_formula (D : A) (g h : SL2) :
    (∫ u, phi D (g * rot u * h) ∂μ) = phi D h * phi D g := by
  unfold phi
  rw [integral_integral_swap]
  · rw [← integral_mul_const_of_integrable (intC (show Continuous
        (fun z => exp (ell h z • D)) from (wave D h).continuous))]
    apply integral_congr_ae
    filter_upwards with z
    simp_rw [cocycle_rot, exp_split]
    rw [integral_const_mul_of_integrable (intC (show Continuous
        (fun u => exp (ell g (u * dir h z) • D)) from
          (wave D g).continuous.comp (continuous_id.mul continuous_const)))]
    rw [integral_mul_right_eq_self (fun u => exp (ell g u • D))]
  · exact Continuous.integrable_of_hasCompactSupport (by
      unfold Function.uncurry
      apply exp_continuous.comp
      apply Continuous.smul _ continuous_const
      exact ell_cont ((continuous_const.mul (continuous_rot.comp continuous_fst)).mul continuous_const) continuous_snd)
      (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace A] in
@[simp] lemma phi_rot (D : A) (u : Circle) (g : SL2) :
    phi D (rot u * g) = phi D g := by
  unfold phi
  simp_rw [cocycle (rot u) g, ell_rot, add_zero]

variable [NormOneClass A]

lemma exp_est (X : A) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) X).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖) fun n => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

lemma exp_bound {D : A} (hd : Good D) (s : ℝ) :
    ‖exp (s • D)‖ ≤ 1 + Real.exp (-2 * s) := by
  obtain ⟨r,hr,hr',hD⟩ := hd
  let X := D - (-r) • (1:A)
  have ha : s • D = (s * -r) • (1:A) + s • X := by
    rw [← smul_smul, ← smul_add, add_sub_cancel]
  rw [ha, ← Algebra.algebraMap_eq_smul_one,
    exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one,
    ← Real.exp_eq_exp_ℝ, smul_mul_assoc, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (exp_est (s • X)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, norm_smul, Real.norm_eq_abs]
  change ‖X‖ < r at hD
  rcases le_total 0 s with h|h
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    rw [Real.exp_le_one_iff, abs_of_nonneg h]
    nlinarith
  · apply le_add_of_nonneg_of_le zero_le_one
    rw [Real.exp_le_exp, abs_of_nonpos h]
    nlinarith

lemma wave_bound {D : A} (hd : Good D) (t : SL2) :
    (∫ z, ‖wave D t z‖ ∂μ) ≤ 2 := by
  have hc : Continuous (fun z => Real.exp (-2 * ell t z)) :=
    (continuous_const.mul (ell_cont continuous_const continuous_id)).rexp
  have ha : Continuous (fun z => 1 + Real.exp (-2 * ell t z)) := continuous_const.add hc
  refine (integral_mono (intC (wave D t).continuous.norm) (intC ha)
    (fun z => exp_bound hd (ell t z))).trans ?_
  rw [integral_add (integrable_const _) (intC hc), mean_density]
  norm_num

lemma phi_bound {D : A} (hd : Good D) (g : SL2) : ‖phi D g‖ ≤ 2 :=
  (norm_integral_le_integral_norm _).trans (wave_bound hd g)

lemma trans_bound {D : A} (hd : Good D) (g h t : SL2) :
    ‖phi D (g*t) - phi D (h*t)‖ ≤ 2 * ‖wave D g - wave D h‖ := by
  let c := ‖wave D g - wave D h‖
  change ‖(∫ z, wave D (g*t) z ∂μ) - ∫ z, wave D (h*t) z ∂μ‖ ≤ 2 * c
  rw [← integral_sub (intC (wave D _).continuous) (intC (wave D _).continuous)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle (z : Circle) : ‖wave D (g*t) z - wave D (h*t) z‖ ≤ ‖wave D t z‖ * c := by
    simp only [wave_val, cocycle, exp_split, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((wave D g - wave D h).norm_coe_le_norm (dir t z)) (norm_nonneg _))
  refine (integral_mono (intC (by fun_prop)) (intC (by fun_prop)) hle).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (wave_bound hd t) (norm_nonneg _)
end Algebra

-- Complete the translates of the spherical functions in the uniform norm.
section Model
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev Ambient (E : Type) [NormedAddCommGroup E] := BoundedContinuousFunction SL2 E

def shift (g : SL2) : (Ambient E) →L[ℂ] (Ambient E) :=
  BoundedContinuousFunction.compContinuousCLM E ℂ ⟨fun t => g*t, by fun_prop⟩

lemma shift_val (g : SL2) (f : (Ambient E)) (t : SL2) : shift g f t = f (g*t) := rfl

@[simp] lemma shift_one (f : (Ambient E)) : shift 1 f = f := by
  ext t
  rw [shift_val, one_mul]

lemma shift_mul (g h : SL2) (f : (Ambient E)) : shift g (shift h f) = shift (h*g) f := by
  ext t
  simp only [shift_val, mul_assoc]

lemma shift_iso (g : SL2) (f : (Ambient E)) : ‖shift g f‖ = ‖f‖ := by
  have le (a : SL2) (v : (Ambient E)) : ‖shift a v‖ ≤ ‖v‖ :=
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun t => v.norm_coe_le_norm (a*t)
  exact le_antisymm (le g f) (by simpa [shift_mul] using le g⁻¹ (shift g f))

variable [CompleteSpace E] [Nontrivial E] {D : E →L[ℂ] E} (hd : Good D)

def seed : E →L[ℂ] (Ambient E) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t => phi D t x) ((phi_cont D).clm_apply continuous_const) (2 * ‖x‖)
        (fun t => (phi D t).le_of_opNorm_le (phi_bound hd t) x)
      map_add' := fun x y => by ext t; exact map_add (phi D t) x y
      map_smul' := fun a x => by ext t; exact map_smul (phi D t) a x } 2
    (fun x => BoundedContinuousFunction.norm_le_of_nonempty.mpr fun t =>
      (phi D t).le_of_opNorm_le (phi_bound hd t) x)

lemma seed_val (x : E) (t : SL2) : seed hd x t = phi D t x := rfl
@[simp] lemma seed_one (x : E) : seed hd x 1 = x := by rw [seed_val, phi_one]; rfl

lemma seed_cont (x : E) : Continuous (fun g => shift g (seed hd x)) := by
  rw [continuous_iff_continuousAt]
  intro h
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun g => 2 * ‖wave D g - wave D h‖ * ‖x‖) := by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun g => ?_) (by simpa using hc.tendsto h)
  rw [dist_eq_norm]
  refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun t => ?_
  exact (phi D (g*t) - phi D (h*t)).le_of_opNorm_le (trans_bound hd g h t) x

def stage := Submodule.span ℂ (Set.range (fun p : SL2 × E => shift p.1 (seed hd p.2)))
def room := (stage hd).topologicalClosure

lemma stage_mem (g : SL2) (x : E) : shift g (seed hd x) ∈ stage hd :=
  Submodule.subset_span ⟨(g,x),rfl⟩

lemma stage_shift (g : SL2) {f : (Ambient E)} (hf : f ∈ stage hd) : shift g f ∈ stage hd := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨h,x⟩,rfl⟩ := hf
    rw [shift_mul]
    exact stage_mem _ _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma stage_cont {f : (Ambient E)} (hf : f ∈ stage hd) : Continuous fun g => shift g f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨h,x⟩,rfl⟩ := hf
    simp_rw [shift_mul]
    exact (seed_cont hd x).comp (continuous_const.mul continuous_id)
  | zero => simp only [map_zero]; exact continuous_const
  | add _ _ _ _ ha hb => simp_rw [map_add]; exact ha.add hb
  | smul a _ _ ha => simp_rw [map_smul]; exact ha.const_smul a

lemma room_closed : IsClosed (room hd : Set (Ambient E)) := (stage hd).isClosed_topologicalClosure
local instance completeRoom : CompleteSpace (room hd) := (room_closed hd).completeSpace_coe

lemma room_shift (g : SL2) {f : (Ambient E)} (hf : f ∈ room hd) : shift g f ∈ room hd :=
  (closure_minimal (show (stage hd : Set (Ambient E)) ⊆ shift g ⁻¹' (room hd : Set (Ambient E)) from
    fun _ h => (stage hd).le_topologicalClosure (stage_shift hd g h))
    ((room_closed hd).preimage (shift g).continuous)) hf

def rep : SL2 →* (room hd ≃L[ℂ] room hd) where
  toFun g :=
    { toFun := fun f => ⟨shift g⁻¹ f.val, room_shift hd _ f.property⟩
      invFun := fun f => ⟨shift g f.val, room_shift hd _ f.property⟩
      left_inv := fun f => Subtype.ext (by simp [shift_mul])
      right_inv := fun f => Subtype.ext (by simp [shift_mul])
      map_add' := fun f h => Subtype.ext (map_add (shift g⁻¹) _ _)
      map_smul' := fun a f => Subtype.ext (map_smul (shift g⁻¹) _ _)
      continuous_toFun := ((shift g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((shift g).continuous.comp continuous_subtype_val).subtype_mk _ }
  map_one' := by
    apply ContinuousLinearEquiv.ext
    funext f
    exact Subtype.ext (show shift (1:SL2)⁻¹ f.val = f.val by simp)
  map_mul' g h := by
    apply ContinuousLinearEquiv.ext
    funext f
    exact Subtype.ext (show shift (g*h)⁻¹ f.val = shift g⁻¹ (shift h⁻¹ f.val)
      by rw [shift_mul, mul_inv_rev])

lemma rep_iso (g : SL2) : Isometry (rep hd g) :=
  AddMonoidHomClass.isometry_of_norm _ fun f => shift_iso g⁻¹ f.val

lemma rep_val (g : SL2) (f : room hd) : (rep hd g f).val = shift g⁻¹ f.val := rfl

lemma rep_cont : Continuous (fun p : SL2 × room hd => rep hd p.1 p.2) := by
  let s : Set (room hd) := { f | f.val ∈ stage hd }
  have hs : Dense s := by
    rw [Subtype.dense_iff]
    have he : Subtype.val '' s = (stage hd : Set (Ambient E)) := by
      ext f
      exact ⟨by rintro ⟨u,hu,rfl⟩; exact hu, fun hf =>
        ⟨⟨f,(stage hd).le_topologicalClosure hf⟩,hf,rfl⟩⟩
    erw [he]
    exact Set.Subset.rfl
  refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 hs
    (fun g => (rep_iso hd g).lipschitz) ?_
  intro f hf
  exact ((stage_cont hd (f := f.val) hf).comp continuous_inv).subtype_mk _

def embed : E →L[ℂ] room hd :=
  (seed hd).codRestrict (room hd) (fun x => (stage hd).le_topologicalClosure (by
    simpa using stage_mem hd 1 x))

lemma embed_val (x : E) : (embed hd x).val = seed hd x := rfl

lemma project_point (t : SL2) {f : (Ambient E)} (hf : f ∈ room hd) :
    (∫ u, f (rot u * t) ∂μ) = phi D t (f 1) := by
  have hrot := continuous_rot
  have hphi := phi_cont D
  let k : C((Ambient E),C(Circle,E)) := (⟨fun p => p.1 (rot p.2 * t), by fun_prop⟩ :
    C((Ambient E) × Circle,E)).curry
  have hc : Continuous (fun v : (Ambient E) => ∫ u, v (rot u * t) ∂μ) := (avg E).continuous.comp k.continuous
  refine closure_minimal (s := (stage hd : Set (Ambient E))) (t := {v : (Ambient E) |
    (∫ u, v (rot u * t) ∂μ) = phi D t (v 1)}) ?_ (isClosed_eq hc (by fun_prop)) hf
  intro v hv
  change v ∈ stage hd at hv
  change (∫ u, v (rot u * t) ∂μ) = phi D t (v 1)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨⟨g,x⟩,rfl⟩ := hv
    simp only [shift_val, seed_val, mul_one, ← mul_assoc]
    rw [← ContinuousLinearMap.integral_apply (intC (by fun_prop)), prod_formula]
    rfl
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [BoundedContinuousFunction.add_apply, map_add]
    rw [integral_add (intC (by fun_prop)) (intC (by fun_prop)), ha, hb]
  | smul a v _ hv =>
    simp only [BoundedContinuousFunction.smul_apply, map_smul]
    rw [integral_smul, hv]

set_option maxHeartbeats 850000 in
lemma rep_irred (T : E →L[ℂ] E)
    (hT : ∀ M : Submodule ℂ E, IsClosed (M : Set E) →
      (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤)
    {a b : ℝ} (hb : b ≠ 0) (he : phi D stretch = a • (1 : E →L[ℂ] E) + b • T) :
    OMA.S_mo_469330.irreducible (rep hd) := by
  intro U hU hi
  have hs (f : room hd) (hf : f ∈ U) (g : SL2) :
      embed hd (f.val g) ∈ U := by
    let v : Circle → room hd := fun u => rep hd ((g * rot u)⁻¹) f
    have hrot := continuous_rot
    have hv0 := (rep_cont hd).comp (show Continuous
      (fun u => ((g * rot u)⁻¹,f)) by fun_prop)
    have hv : Continuous v := hv0
    have hu : (∫ u, v u ∂μ) ∈ U :=
      (U.restrictScalars ℝ).convex.integral_mem hU
        (Eventually.of_forall (fun u => hi ((g * rot u)⁻¹) f hf)) (intC hv)
    suffices (∫ u, v u ∂μ) = embed hd (f.val g) by rwa [← this]
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro t
    let ev := (BoundedContinuousFunction.evalCLM ℂ (β := E) t).comp (room hd).subtypeL
    change ev (∫ u, v u ∂μ) = seed hd (f.val g) t
    rw [← ev.integral_comp_comm (intC hv), seed_val]
    have hp := project_point hd t (room_shift hd g f.property)
    simp only [shift_val, mul_one] at hp
    refine Eq.trans ?_ hp
    apply integral_congr_ae
    filter_upwards with u
    change shift ((g * rot u)⁻¹)⁻¹ f.val t = _
    rw [inv_inv, shift_val, mul_assoc]
  let M := U.comap (embed hd).toLinearMap
  have hM : IsClosed (M : Set E) := hU.preimage (embed hd).continuous
  have hstable (x : E) (hx : x ∈ M) : T x ∈ M := by
    have hx' := hs (embed hd x) hx stretch
    rw [embed_val, seed_val, he] at hx'
    change a • x + b • T x ∈ M at hx'
    have hk := M.sub_mem hx' (M.smul_of_tower_mem a hx)
    rw [add_sub_cancel_left] at hk
    simpa [smul_smul, hb] using M.smul_of_tower_mem b⁻¹ hk
  rcases hT M hM hstable with hm|hm
  · left
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro t
    have h : f.val t ∈ M := hs f hf t
    rw [hm] at h
    exact h
  · right
    have hsub : room hd ≤ U.map (room hd).subtype := by
      refine (stage hd).topologicalClosure_minimal (Submodule.span_le.mpr ?_)
        ((room_closed hd).isClosedMap_subtype_val _ hU)
      rintro _ ⟨⟨g,x⟩,rfl⟩
      have hx : x ∈ M := by rw [hm]; exact Submodule.mem_top
      refine ⟨rep hd g⁻¹ (embed hd x),hi _ _ hx,?_⟩
      change shift g⁻¹⁻¹ (seed hd x) = _
      rw [inv_inv]
    apply eq_top_iff.mpr
    intro f _
    obtain ⟨u,hu,eq⟩ := hsub f.property
    exact (show u = f from Subtype.ext eq) ▸ hu

lemma embed_inj : Function.Injective (embed hd) := by
  intro x y h
  simpa only [embed_val,seed_one] using
    congrArg (fun v : room hd => v.val 1) h

lemma embed_fixed (x : E) : hasWeight (rep hd) 0 (embed hd x) := by
  intro t
  simp only [Int.cast_zero, zero_mul, Complex.exp_zero, one_smul]
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  have h : (OMA.S_mo_469330.rotation t)⁻¹ = rot (Circle.exp t)⁻¹ := by
    rw [← rot_exp]
    exact inv_eq_of_mul_eq_one_right (by rw [← rot_mul, mul_inv_cancel, rot_one])
  rw [rep_val, embed_val, shift_val, h, seed_val, seed_val, phi_rot]
end Model

-- A commuting normal operator acts by scalars on an irreducible family.
lemma normal_scalar {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [Nontrivial W] (T : W →L[ℂ] W) (hn : IsStarNormal T)
    (hi : ∀ B : W →L[ℂ] W, (∀ a, Commute T a → Commute (star T) a → Commute B a) →
      B ≠ 0 → Function.Injective B) :
    ∃ a : ℂ, T = algebraMap ℂ (W →L[ℂ] W) a := by
  obtain ⟨a,ha⟩ := spectrum.nonempty T
  refine ⟨a, CFC.eq_algebraMap_of_spectrum_subset_singleton T a ?_ hn⟩
  intro b hb
  change b = a
  by_contra h
  let r := dist b a / 2
  have hr : 0 < r := half_pos (dist_pos.mpr h)
  let f : ℂ → ℂ := fun z => ↑(max (dist z a - r) 0)
  let g : ℂ → ℂ := fun z => ↑(max (r - dist z a) 0)
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have hf : cfc f T ≠ 0 := by
    intro e
    rw [← cfc_zero ℂ T] at e
    have he := eqOn_of_cfc_eq_cfc e cf.continuousOn continuousOn_const hn hb
    have hp : 0 < dist b a - r := by unfold r; linarith [dist_pos.mpr h]
    exact (Complex.ofReal_ne_zero.mpr hp.ne') (by simpa [f,max_eq_left hp.le] using he)
  have hg : cfc g T ≠ 0 := by
    intro e
    rw [← cfc_zero ℂ T] at e
    have he := eqOn_of_cfc_eq_cfc e cg.continuousOn continuousOn_const hn ha
    exact (Complex.ofReal_ne_zero.mpr hr.ne') (by simpa [g,max_eq_left hr.le] using he)
  have he : cfc f T * cfc g T = 0 := by
    rw [← cfc_mul f g T cf.continuousOn cg.continuousOn, ← cfc_zero ℂ T]
    apply cfc_congr
    intro z _
    rcases le_total (dist z a) r with hz|hz
    · simp [f, max_eq_right (sub_nonpos.mpr hz)]
    · simp [g, max_eq_right (sub_nonpos.mpr hz)]
  apply hg
  apply ContinuousLinearMap.ext
  intro x
  apply hi (cfc f T) (fun a h₁ h₂ => h₁.cfc h₂ f) hf
  rw [zero_apply, map_zero]
  exact DFunLike.congr_fun he x

section Unitary
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (ρ : SL2 →* (H ≃L[ℂ] H))

lemma act_rep (g h : SL2) (x : H) : ρ (g*h) x = ρ g (ρ h x) := by
  rw [map_mul]
  rfl

def chi (m : ℤ) (u : Circle) : ℂ := ↑(u ^ m)

lemma chi_ne (m : ℤ) (u : Circle) : chi m u ≠ 0 := Circle.coe_ne_zero _
lemma chi_mul (m : ℤ) (u v : Circle) : chi m (u*v) = chi m u * chi m v := by
  simp only [chi, mul_zpow, Circle.coe_mul]

variable (m : ℤ)

def twist (u : Circle) : H →L[ℂ] H := (chi m u)⁻¹ • (ρ (rot u)).toContinuousLinearMap
lemma twist_val (u : Circle) (x : H) : twist ρ m u x = (chi m u)⁻¹ • ρ (rot u) x := rfl

lemma twist_mul (u v : Circle) (x : H) : twist ρ m (u*v) x = twist ρ m u (twist ρ m v x) := by
  rw [twist_val, twist_val, twist_val, rot_mul, act_rep, chi_mul, mul_inv, map_smul, smul_smul]

def weight : Submodule ℂ H where
  carrier := {x | ∀ u, twist ρ m u x = x}
  zero_mem' u := map_zero _
  add_mem' := by
    intro x y hx hy u
    rw [map_add, hx u, hy u]
  smul_mem' := by
    intro a x hx u
    rw [map_smul, hx u]

lemma wt_mem {x : H} (h : hasWeight ρ m x) : x ∈ weight ρ m := by
  intro u
  obtain ⟨t,rfl⟩ : ∃ t, Circle.exp t = u := ⟨_,Circle.exp_arg u⟩
  rw [twist_val, rot_exp, h, mul_assoc, Complex.exp_int_mul]
  unfold chi
  rw [Circle.coe_zpow, Circle.coe_exp]
  exact inv_smul_smul₀ (zpow_ne_zero _ (Complex.exp_ne_zero _)) _

lemma wt_act (x : weight ρ m) (u : Circle) : ρ (rot u) x.val = chi m u • x.val := by
  have hx := x.property u
  rw [twist_val] at hx
  exact (inv_smul_eq_iff₀ (chi_ne m u)).mp hx

variable [CompleteSpace H] (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2))

local instance wt_complete : CompleteSpace (weight ρ m) := by
  have he : (weight ρ m : Set H) = ⋂ u : Circle, {x | twist ρ m u x = x} := by
    ext x
    rw [Set.mem_iInter]; rfl
  have h : IsClosed (weight ρ m : Set H) := by
    rw [he]
    exact isClosed_iInter fun u => isClosed_eq (twist ρ m u).continuous continuous_id
  exact h.completeSpace_coe

omit [CompleteSpace H] in
include hc in
lemma twist_cont : Continuous fun p : H × Circle => twist ρ m p.2 p.1 := by
  simp only [twist_val]
  apply Continuous.smul
  · apply Continuous.inv₀ _ (fun _ => chi_ne _ _)
    unfold chi
    have h : Continuous (fun p : H × Circle => p.2 ^ m) := (continuous_zpow m).comp continuous_snd
    exact continuous_subtype_val.comp h
  · exact hc.comp (show Continuous (fun p : H × Circle => (rot p.2,p.1)) by exact (continuous_rot.comp continuous_snd).prodMk continuous_fst)

omit [CompleteSpace H] in
include hc in
lemma twist_int (x : H) : Integrable (fun u => twist ρ m u x) μ :=
  by
    have h := (twist_cont ρ m hc).comp (show Continuous (fun u : Circle => (x,u)) by fun_prop)
    exact intC h

def proj (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2)) : H →L[ℂ] H where
  toFun x := ∫ u, twist ρ m u x ∂μ
  map_add' x y := by
    simp_rw [map_add]
    exact integral_add (twist_int ρ m hc x) (twist_int ρ m hc y)
  map_smul' a x := by
    simp_rw [map_smul]
    exact integral_smul _ _
  cont := (avg H).continuous.comp
    (⟨_,twist_cont ρ m hc⟩ : C(H × Circle,H)).curry.continuous

lemma proj_val (x : H) : proj ρ m hc x = ∫ u, twist ρ m u x ∂μ := rfl

lemma proj_mem (x : H) : proj ρ m hc x ∈ weight ρ m := by
  intro v
  rw [proj_val, ← (twist ρ m v).integral_comp_comm (twist_int ρ m hc x)]
  simp_rw [← twist_mul]
  exact integral_mul_left_eq_self (fun u => twist ρ m u x) v

def P (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2)) : H →L[ℂ] weight ρ m :=
  (proj ρ m hc).codRestrict _ (proj_mem ρ m hc)

lemma P_val (x : H) : (P ρ m hc x).val = proj ρ m hc x := rfl

lemma P_eq (x : weight ρ m) : P ρ m hc x.val = x := by
  apply Subtype.ext
  rw [P_val, proj_val]
  simp_rw [show ∀ u, twist ρ m u x.val = x.val from x.property]
  simp

lemma P_rot (x : H) (v : Circle) : P ρ m hc (ρ (rot v) x) = chi m v • P ρ m hc x := by
  have he : P ρ m hc (twist ρ m v x) = P ρ m hc x := by
    apply Subtype.ext
    rw [P_val, P_val, proj_val, proj_val]
    simp_rw [← twist_mul]
    exact integral_mul_right_eq_self (fun u => twist ρ m u x) v
  rw [twist_val, map_smul] at he
  exact (inv_smul_eq_iff₀ (chi_ne m v)).mp he

def cut (hc : Continuous (fun p : SL2 × H => ρ p.1 p.2)) (g : SL2) :
    weight ρ m →L[ℂ] weight ρ m :=
  (P ρ m hc).comp ((ρ g).toContinuousLinearMap.comp (weight ρ m).subtypeL)

lemma cut_val (g : SL2) (x : weight ρ m) : cut ρ m hc g x = P ρ m hc (ρ g x.val) := rfl

lemma cut_refl (g : SL2) : cut ρ m hc g = cut ρ m hc (reflect g) := by
  obtain ⟨u,hu⟩ := refl_conj g
  apply ContinuousLinearMap.ext
  intro x
  have he := congrArg (fun a => P ρ m hc (ρ a x.val)) hu
  simp only [act_rep, P_rot, wt_act, map_smul] at he
  exact smul_right_injective _ (chi_ne m u) he

lemma cut_prod (g h : SL2) (x : weight ρ m) :
    cut ρ m hc g (cut ρ m hc h x) =
    ∫ u, (chi m u)⁻¹ • cut ρ m hc (g * rot u * h) x ∂μ := by
  simp only [cut_val, P_val, proj_val]
  let L := (P ρ m hc).comp (ρ g).toContinuousLinearMap
  change L (∫ u, twist ρ m u (ρ h x.val) ∂μ) = _
  rw [← L.integral_comp_comm (twist_int ρ m hc _)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    twist_val, act_rep, map_smul]

lemma cut_comm (g h : SL2) : Commute (cut ρ m hc g) (cut ρ m hc h) := by
  apply ContinuousLinearMap.ext
  intro x
  change cut ρ m hc g (cut ρ m hc h x) = cut ρ m hc h (cut ρ m hc g x)
  conv_rhs => rw [cut_refl _ _ _ h, cut_refl _ _ _ g]
  rw [cut_prod, cut_prod]
  apply integral_congr_ae
  filter_upwards with u
  rw [cut_refl _ _ _ (g * rot u * h), reflect_mul, reflect_mul, reflect_rot, mul_assoc]

variable (hi : ∀ g, Isometry (ρ g)) (hr : OMA.S_mo_469330.irreducible ρ)

omit [CompleteSpace H] in
include hi in
lemma preserve (g : SL2) (x y : H) :
    ⟪ρ g x, ρ g y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let U : H →ₗᵢ[ℂ] H :=
    ⟨(ρ g).toLinearEquiv.toLinearMap, (hi g).norm_map_of_map_zero (map_zero _)⟩
  exact U.inner_map_map x y

include hi in
lemma inner_proj (x : weight ρ m) (y : H) :
    ⟪x.val, proj ρ m hc y⟫_ℂ = ⟪x.val,y⟫_ℂ := by
  rw [proj_val, ← integral_inner (twist_int ρ m hc y)]
  have he (u : Circle) : ⟪x.val, twist ρ m u y⟫_ℂ = ⟪x.val,y⟫_ℂ := by
    have hu : ∀ w, ‖twist ρ m u w‖ = ‖w‖ := by
      intro w
      rw [twist_val, norm_smul, norm_inv, chi, Circle.norm_coe, inv_one, one_mul]
      exact (hi _).norm_map_of_map_zero (map_zero _) w
    let U : H →ₗᵢ[ℂ] H := ⟨(twist ρ m u).toLinearMap,hu⟩
    have hx : U x.val = x.val := x.property u
    have h := U.inner_map_map x.val y; rw [hx] at h; exact h
  simp_rw [he]
  simp

include hi in
lemma cut_star (g : SL2) : star (cut ρ m hc g) = cut ρ m hc g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x.val, proj ρ m hc (ρ g y.val)⟫_ℂ =
    ⟪proj ρ m hc (ρ g⁻¹ x.val), y.val⟫_ℂ
  rw [inner_proj ρ m hc hi, ← inner_conj_symm (𝕜 := ℂ) _ y.val, inner_proj ρ m hc hi,
    inner_conj_symm]
  rw [← preserve ρ hi g (ρ g⁻¹ x.val) y.val, ← act_rep, mul_inv_cancel, map_one]
  rfl

include hr in
lemma cut_full (S : Submodule ℂ (weight ρ m)) (hs : IsClosed (S : Set (weight ρ m)))
    (x : weight ρ m) (hx : x ≠ 0) (h : ∀ g, cut ρ m hc g x ∈ S) : S = ⊤ := by
  let F := fun g => (P ρ m hc).comp (ρ g).toContinuousLinearMap
  let U := ⨅ g, S.comap (F g).toLinearMap
  have mem (v : H) : v ∈ U ↔ ∀ g, P ρ m hc (ρ g v) ∈ S := Submodule.mem_iInf (fun g => S.comap (F g).toLinearMap)
  have hu : IsClosed (U : Set H) := by
    rw [show (U : Set H) = ⋂ g, (F g) ⁻¹' (S : Set (weight ρ m)) by
      ext v; rw [Set.mem_iInter]; exact mem v]
    exact isClosed_iInter fun g => hs.preimage (F g).continuous
  have inv : ∀ g, ∀ v ∈ U, ρ g v ∈ U := by
    intro g v hv
    rw [mem] at hv ⊢
    intro a
    rw [← act_rep]
    exact hv _
  rcases hr U hu inv with h0|ht
  · have he := (mem x.val).mpr h
    rw [h0] at he
    exact (hx (Subtype.ext he)).elim
  · apply eq_top_iff.mpr
    intro y _
    have hv := (mem y.val).mp (by rw [ht]; exact Submodule.mem_top) 1
    rw [map_one] at hv
    change P ρ m hc y.val ∈ S at hv
    rwa [P_eq] at hv

include hc hi hr in
lemma multiplicity : ¬∃ v : Fin 2 → H,
    LinearIndependent ℂ v ∧ ∀ i, hasWeight ρ m (v i) := by
  rintro ⟨v,hv,hw⟩
  let x : weight ρ m := ⟨v 1,wt_mem ρ m (hw 1)⟩
  have hx : x ≠ 0 := fun h => hv.ne_zero 1 (congrArg Subtype.val h)
  let _ : Nontrivial (weight ρ m) := ⟨x,0,hx⟩
  let S := Submodule.span ℂ {x}
  have ht : S = ⊤ := by
    apply cut_full ρ m hc hr S S.closed_of_finiteDimensional x hx
    intro g
    have hstar (a) : Commute (star (cut ρ m hc g)) (cut ρ m hc a) := by
      rw [cut_star ρ m hc hi]
      exact cut_comm _ _ _ _ _
    have hinj (B : weight ρ m →L[ℂ] weight ρ m)
        (hcomm : ∀ a, Commute (cut ρ m hc g) a → Commute (star (cut ρ m hc g)) a → Commute B a)
        (hf : B ≠ 0) : Function.Injective B := by
      suffices ∀ w, B w = 0 → w = 0 by
        intro u v h
        exact sub_eq_zero.mp (this (u-v) (by rw [map_sub, sub_eq_zero.mpr h]))
      intro w hw
      by_contra hn
      have hk : B.ker = ⊤ := by
        apply cut_full ρ m hc hr _ B.isClosed_ker w hn
        intro a
        change B (cut ρ m hc a w) = 0
        have hcom : Commute B (cut ρ m hc a) := hcomm _ (cut_comm ρ m hc g a) (hstar a)
        change (B * cut ρ m hc a) w = 0
        rw [hcom.eq]
        change cut ρ m hc a (B w) = 0
        rw [hw, map_zero]
      apply hf
      apply ContinuousLinearMap.ext
      intro w
      change w ∈ B.ker
      rw [hk]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := normal_scalar (cut ρ m hc g) ⟨hstar g⟩ hinj
    rw [ha, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem a (Submodule.subset_span (Set.mem_singleton x))
  let y : weight ρ m := ⟨v 0,wt_mem ρ m (hw 0)⟩
  have hy : y ∈ S := by rw [ht]; exact Submodule.mem_top
  obtain ⟨a,he⟩ := Submodule.mem_span_singleton.mp hy
  exact (linearIndependent_fin2.mp hv).2 a (congrArg Subtype.val he)
end Unitary

end Spherical469330

open Spherical469330

theorem OMA.solution : type_of% @OMA.S_mo_469330.main := by
  constructor
  · obtain ⟨T,hT⟩ := IspMinimal.exists_no_invariant_subspace
    have ho : Orthonormal ℂ (fun i : ℕ => (lp.single 2 i (1 : ℂ) : IspMinimal.ℓ2)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      split_ifs <;> simp
    let _ : Nontrivial IspMinimal.ℓ2 := ⟨_,_,ho.linearIndependent.ne_zero 0⟩
    obtain ⟨D,hd,a,b,hb,he⟩ := choose_parameter T
    let _ : CompleteSpace (room hd) := completeRoom hd
    refine ⟨⟨room hd⟩, rep hd, rep_cont hd, rep_irred hd T hT hb he, rep_iso hd, 0, ?_⟩
    intro n
    have li := ho.linearIndependent.comp (fun i : Fin n => i.val) Fin.val_injective
    exact ⟨_, li.map' (embed hd).toLinearMap (LinearMap.ker_eq_bot.mpr (embed_inj hd)),
      fun i => embed_fixed hd _⟩
  · intro H _ _ _ ρ hc hr hi m
    exact ⟨2, multiplicity ρ m hc hi hr⟩

end
