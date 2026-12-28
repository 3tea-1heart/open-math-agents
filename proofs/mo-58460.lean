import OMAStatements.S_mo_58460
import Mathlib
/-
本文件给出 MathOverflow 58460 的光滑反射构造。
证明中的部分 Lean 代码取自以下 Apache-2.0 项目，并已删减、合并及适配本题的 Mathlib 版本。
* https://github.com/madoka-wizard/whitehead-conjecture
  WhiteheadDirect 与 CyclicTowers 的 CW 黏合、图细分、圆盘剖分和单纯实现。
  Collar 和 LiftedCW 另改编自 https://github.com/openai/math
  0a7d702ba75db81ba09de7600adeefcd637588c1 的 CWComplex/Collar、Cover、CoverTopology。
* https://github.com/SauersML/group-approximation
  Aspherical 的高阶同伦、反射和提升，以及 SmoothCAT 的扇、等值集与光滑化。
  此处将光滑化推广到可变维数，使用正负坐标扇及两次相对重心细分。
* 万有覆盖的路径类论证也参考了 openai/math 的 Topology/UniversalCover。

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

-- 四个中间命题分别给出单纯模型、光滑结构、反射空间的拓扑和黎曼度量。
section
open Topology
open scoped Manifold ContDiff
namespace DavisConstruction
universe u
open OMA.S_mo_58460

def H1 : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [PathConnectedSpace X]
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)],
    HasDimensionTwo X → Aspherical X →
    ∃ (V : Type) (_ : Fintype V) (K : PreAbstractSimplicialComplex V),
    let S : Set (V → ℝ) :=
      {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}
    PathConnectedSpace S ∧ Aspherical S ∧ Nonempty (ContinuousMap.HomotopyEquiv X S)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (K : PreAbstractSimplicialComplex V),
    ∃ (J : Type) (_ : Fintype J) (_ : PartialOrder J) (L : J → Finset V),
    Monotone L ∧ (∀ j, L j ∈ K.faces) ∧
    let S : Set (V → ℝ) :=
      {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}
    let B : Set ((V → ℝ) × (J → ℝ)) :=
      {p | p.1 ∈ S ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2) ∧
        ∀ t : Finset J, t.Nonempty → (∀ i, i ∈ t ↔ 0 < p.2 i ∧ p.2 i < 2) →
          ∀ v, p.1 v ≠ 0 → t.Nonempty ∧ (∀ i ∈ t, v ∈ L i) ∧
            ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i}
    ∃ (d : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) B), IsManifold (𝓡 d) ∞ B

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (K : PreAbstractSimplicialComplex V)
    (J : Type) [Fintype J] [PartialOrder J] (L : J → Finset V),
    Monotone L → (∀ j, L j ∈ K.faces) →
    let S : Set (V → ℝ) :=
      {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}
    let B : Set ((V → ℝ) × (J → ℝ)) :=
      {p | p.1 ∈ S ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2) ∧
        ∀ t : Finset J, t.Nonempty → (∀ i, i ∈ t ↔ 0 < p.2 i ∧ p.2 i < 2) →
          ∀ v, p.1 v ≠ 0 → t.Nonempty ∧ (∀ i ∈ t, v ∈ L i) ∧
            ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i}
    PathConnectedSpace S → Aspherical S →
      CompactSpace B ∧ PathConnectedSpace B ∧ Aspherical B

def H4 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [PathConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M],
    Aspherical M →
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N)
      (_ : IsManifold (𝓡 d) ∞ N),
      CompactSpace N ∧ T2Space N ∧ SecondCountableTopology N ∧ PathConnectedSpace N ∧
        Nonempty (Bundle.ContMDiffRiemannianMetric (𝓡 d) ∞ (EuclideanSpace ℝ (Fin d))
          (fun x : N => TangentSpace (𝓡 d) x)) ∧ Aspherical N ∧ Nonempty (N ≃ₜ M)
 
open CategoryTheory Bundle
theorem injective_of_homotopy_retract {X : Type u} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (h : (r.comp i).Homotopic (ContinuousMap.id X)) (x : X) :
    Function.Injective (FundamentalGroup.map i x) := by
  intro a b hab
  have eq : (FundamentalGroupoid.map (r.comp i)).map a =
      (FundamentalGroupoid.map (r.comp i)).map b := by
    rw [FundamentalGroupoid.map_comp]
    exact congrArg (FundamentalGroup.map r (i x)) hab
  let e := FundamentalGroupoidFunctor.homotopicMapsNatIso h.some
  have eq' := e.naturality a
  rw [eq, e.naturality b] at eq'
  have hid := ((cancel_epi (e.app _)).mp eq').symm
  rw [FundamentalGroupoid.map_id] at hid
  exact hid

end DavisConstruction
end

-- 高阶同伦群的传递、弱可缩性及反射群构造。
section
namespace GroupApproximation.Aspherical
open scoped unitInterval
noncomputable section
variable {N : Type*} {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
theorem isPreconnected_face (i : N) (a : I) : IsPreconnected {y : N → I | y i = a} := by
  classical
  have h : {y : N → I | y i = a} = Set.range fun y : N → I ↦ Function.update y i a := by
    ext y
    constructor
    · intro hy
      have hy' : y i = a := hy
      subst hy'
      exact ⟨y, Function.update_eq_self i y⟩
    · rintro ⟨z, rfl⟩
      exact Function.update_self i a z
  rw [h]
  exact isPreconnected_range (continuous_id.update i continuous_const)
theorem isPreconnected_boundary [Nontrivial N] : IsPreconnected (Cube.boundary N) := by
  classical
  refine isPreconnected_of_forall (0 : N → I) fun y hy ↦ ?_
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := exists_ne i
  have h0 : (0 : N → I) ∈ {z : N → I | z j = 0} := (rfl : (0 : N → I) j = 0)
  have hy : y ∈ {z : N → I | z i = y i} := (rfl : y i = y i)
  have e1 : Function.update (0 : N → I) i (y i) i = y i := by rw [Function.update_self]
  have e2 : Function.update (0 : N → I) i (y i) j = (0 : N → I) j := by
    rw [Function.update_of_ne hj]
  have h1 : Function.update (0 : N → I) i (y i) ∈ {z : N → I | z i = y i} := e1
  have h2 : Function.update (0 : N → I) i (y i) ∈ {z : N → I | z j = 0} := e2
  refine ⟨{z : N → I | z i = y i} ∪ {z : N → I | z j = 0}, ?_, Or.inr h0, Or.inl hy,
    IsPreconnected.union _ h1 h2 (isPreconnected_face i (y i)) (isPreconnected_face j 0)⟩
  rintro z (hz | hz)
  · have hz' : z i = y i := hz
    exact ⟨i, hi.imp hz'.trans hz'.trans⟩
  · exact ⟨j, Or.inl hz⟩
theorem subsingleton_homotopyGroup_iff {x : X} : Subsingleton (HomotopyGroup N X x) ↔
    ∀ f : GenLoop N X x, GenLoop.Homotopic f GenLoop.const := by
  constructor
  · intro h f
    have e : ∀ a b : HomotopyGroup N X x, a = b := fun a b ↦ Subsingleton.elim a b
    exact Quotient.exact (s := GenLoop.Homotopic.setoid N x)
      (e (Quotient.mk (GenLoop.Homotopic.setoid N x) f)
        (Quotient.mk (GenLoop.Homotopic.setoid N x) GenLoop.const))
  · intro h
    refine ⟨?_⟩
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound (s := GenLoop.Homotopic.setoid N x) ((h f).trans (h g).symm)
theorem homotopicRel_mk {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {f₀ f₁ : C(A, Y)}
    {S : Set A} (K : I × A → Y) (hK : Continuous K) (h0 : ∀ a, K (0, a) = f₀ a)
    (h1 : ∀ a, K (1, a) = f₁ a) (hS : ∀ t, ∀ a ∈ S, K (t, a) = f₀ a) : f₀.HomotopicRel f₁ S :=
  ⟨{  toFun := K
      continuous_toFun := hK
      map_zero_left := h0
      map_one_left := h1
      prop' := hS }⟩
theorem homotopic_const_of_isCoveringMap [Nontrivial N] {p : E → X} (hp : IsCoveringMap p) (e : E)
    (h : ∀ g : GenLoop N E e, GenLoop.Homotopic g GenLoop.const) (f : GenLoop N X (p e)) :
    GenLoop.Homotopic f GenLoop.const := by
  classical
  obtain ⟨i⟩ : Nonempty N := inferInstance
  obtain ⟨G, hG, hG0⟩ : ∃ G : C(I × ({j // j ≠ i} → I), E),
      (∀ z, p (G z) = f (Cube.insertAt i z)) ∧ ∀ a, G (0, a) = e := by
    let H : C(I × ({j // j ≠ i} → I), X) :=
      ⟨fun z ↦ f (Cube.insertAt i z), f.1.continuous.comp (Cube.insertAt i).continuous⟩
    have H0 : ∀ a : {j // j ≠ i} → I, f (Cube.insertAt i (0, a)) = p e := fun a ↦
      f.2 (Cube.insertAt i (0, a)) (Cube.insertAt_boundary i (Or.inl (Or.inl rfl)))
    exact ⟨hp.liftHomotopy H (ContinuousMap.const _ e) H0,
      fun z ↦ congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ e) H0) z,
      fun a ↦ hp.liftHomotopy_zero H (ContinuousMap.const _ e) H0 a⟩
  have hc : Continuous fun y : N → I ↦ G (Cube.splitAt i y) :=
    G.continuous.comp (Cube.splitAt i).continuous
  have hpG : ∀ y, p (G (Cube.splitAt i y)) = f y := fun y ↦ by
    have e1 : Cube.insertAt i (Cube.splitAt i y) = y := (Cube.splitAt i).symm_apply_apply y
    rw [hG, e1]
  have hb : ∀ y ∈ Cube.boundary N, G (Cube.splitAt i y) = e := by
    intro y hy
    have h0 : (0 : N → I) ∈ Cube.boundary N := ⟨i, Or.inl rfl⟩
    have hf : ∀ a ∈ Cube.boundary N, p (G (Cube.splitAt i a)) = p e := fun a ha ↦
      (hpG a).trans (f.2 a ha)
    have h1 : G (Cube.splitAt i y) = G (Cube.splitAt i (0 : N → I)) :=
      hp.constOn_of_comp (g := fun y : N → I ↦ G (Cube.splitAt i y)) isPreconnected_boundary
        hc.continuousOn (fun a ha a' ha' ↦ (hf a ha).trans (hf a' ha').symm) hy h0
    have h2 : Cube.splitAt i (0 : N → I) =
        ((0 : I), fun j : {j // j ≠ i} ↦ (0 : N → I) j.1) := rfl
    rw [h1, h2]
    exact hG0 _
  have h1 : (⟨fun y ↦ G (Cube.splitAt i y), hc⟩ : C(N → I, E)).HomotopicRel
      (ContinuousMap.const _ e) (Cube.boundary N) := h ⟨⟨fun y ↦ G (Cube.splitAt i y), hc⟩, hb⟩
  have h2 := h1.comp_continuousMap (⟨p, hp.continuous⟩ : C(E, X))
  have h3 : (⟨p, hp.continuous⟩ : C(E, X)).comp ⟨fun y ↦ G (Cube.splitAt i y), hc⟩ = f.1 :=
    ContinuousMap.ext hpG
  rw [h3] at h2
  exact h2
theorem homotopic_const_of_isCoveringMap_base [Nonempty N] {p : E → X} (hp : IsCoveringMap p)
    (e : E) (h : ∀ g : GenLoop N X (p e), GenLoop.Homotopic g GenLoop.const)
    (f : GenLoop N E e) : GenLoop.Homotopic f GenLoop.const := by
  have h0 : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  have h1 : ∃ a ∈ Cube.boundary N, f.1 a = ContinuousMap.const (N → I) e a := ⟨0, h0, f.2 0 h0⟩
  have h2 : ∀ y ∈ Cube.boundary N, (⟨p, hp.continuous⟩ : C(E, X)).comp f.1 y = p e :=
    fun y hy ↦ congrArg p (f.2 y hy)
  exact (hp.homotopicRel_iff_comp h1).2 (h ⟨(⟨p, hp.continuous⟩ : C(E, X)).comp f.1, h2⟩)
def cubeStretch (s : I) : I := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1 / 2)
def cubeBump (s : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (min (4 * (s : ℝ)) (4 * (1 - (s : ℝ))))
theorem continuous_cubeStretch : Continuous cubeStretch := by
  have h : Continuous fun s : I ↦ 2 * (s : ℝ) - 1 / 2 := by fun_prop
  exact continuous_projIcc.comp h
theorem continuous_cubeBump : Continuous cubeBump := by
  have h : Continuous fun s : I ↦ min (4 * (s : ℝ)) (4 * (1 - (s : ℝ))) := by fun_prop
  exact continuous_projIcc.comp h
theorem cubeStretch_zero : cubeStretch 0 = 0 := by
  have h : 2 * ((0 : I) : ℝ) - 1 / 2 ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 h
theorem cubeStretch_one : cubeStretch 1 = 1 := by
  have h : (1 : ℝ) ≤ 2 * ((1 : I) : ℝ) - 1 / 2 := by norm_num
  exact projIcc_eq_one.2 h
theorem cubeBump_zero : cubeBump 0 = 0 := by
  have h : 4 * ((0 : I) : ℝ) ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 ((min_le_left _ _).trans h)
theorem cubeBump_one : cubeBump 1 = 0 := by
  have h : 4 * (1 - ((1 : I) : ℝ)) ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 ((min_le_right _ _).trans h)
theorem cubeStretch_eq_or_cubeBump_eq (s : I) :
    (cubeStretch s = 0 ∨ cubeStretch s = 1) ∨ cubeBump s = 1 := by
  rcases le_or_gt (2 * (s : ℝ) - 1 / 2) 0 with h0 | h0
  · exact Or.inl (Or.inl (projIcc_eq_zero.2 h0))
  rcases le_or_gt 1 (2 * (s : ℝ) - 1 / 2) with h1 | h1
  · exact Or.inl (Or.inr (projIcc_eq_one.2 h1))
  have h2 : 1 ≤ 4 * (s : ℝ) := by linarith
  have h3 : 1 ≤ 4 * (1 - (s : ℝ)) := by linarith
  exact Or.inr (projIcc_eq_one.2 (le_min h2 h3))
def cubeWeight [Fintype N] (y : N → I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (∏ i, (cubeBump (y i) : ℝ))
theorem continuous_cubeWeight [Fintype N] : Continuous (cubeWeight : (N → I) → I) := by
  have h : Continuous fun y : N → I ↦ ∏ i, (cubeBump (y i) : ℝ) :=
    continuous_finsetProd _ fun i _ ↦
      continuous_subtype_val.comp (continuous_cubeBump.comp (continuous_apply i))
  exact continuous_projIcc.comp h
theorem cubeWeight_eq_zero [Fintype N] {y : N → I} (hy : y ∈ Cube.boundary N) :
    cubeWeight y = 0 := by
  obtain ⟨i, hi⟩ := hy
  have hb : cubeBump (y i) = 0 := by
    rcases hi with h | h
    · rw [h, cubeBump_zero]
    · rw [h, cubeBump_one]
  have hb' : (cubeBump (y i) : ℝ) = 0 := congrArg Subtype.val hb
  have hw : ∏ i, (cubeBump (y i) : ℝ) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hb'
  exact projIcc_eq_zero.2 hw.le
theorem cubeWeight_eq_one [Fintype N] {y : N → I} (hy : ∀ i, cubeBump (y i) = 1) :
    cubeWeight y = 1 := by
  have hw : ∏ i, (cubeBump (y i) : ℝ) = 1 :=
    Finset.prod_eq_one fun i _ ↦ congrArg Subtype.val (hy i)
  exact projIcc_eq_one.2 hw.ge
theorem cubeStretch_mem_boundary_or [Fintype N] (y : N → I) :
    (fun i ↦ cubeStretch (y i)) ∈ Cube.boundary N ∨ cubeWeight y = 1 := by
  by_cases h : ∃ i, cubeStretch (y i) = 0 ∨ cubeStretch (y i) = 1
  · exact Or.inl h
  · exact Or.inr (cubeWeight_eq_one fun i ↦
      (cubeStretch_eq_or_cubeBump_eq (y i)).resolve_left fun hi ↦ h ⟨i, hi⟩)
theorem homotopic_const_of_sweep [Finite N] [Nonempty N] {x : X} (f : GenLoop N X x)
    (F : C(I × (N → I), X)) (h0 : ∀ y, F (0, y) = f y) (h1 : ∀ y, F (1, y) = F (1, 0))
    (hF : ∀ t, ∀ y ∈ Cube.boundary N, F (t, y) = F (t, 0)) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨_⟩ := nonempty_fintype N
  have hz : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  have hs : Continuous fun (y : N → I) (i : N) ↦ cubeStretch (y i) :=
    continuous_pi fun i ↦ continuous_cubeStretch.comp (continuous_apply i)
  have hw : Continuous fun y : N → I ↦ cubeWeight y := continuous_cubeWeight
  let f₁ : C(N → I, X) := ⟨fun y ↦ f fun i ↦ cubeStretch (y i), f.1.continuous.comp hs⟩
  let f₂ : C(N → I, X) :=
    ⟨fun y ↦ F (cubeWeight y, 0), F.continuous.comp (hw.prodMk continuous_const)⟩
  have s1 : f.1.HomotopicRel f₁ (Cube.boundary N) := by
    have hc : Continuous fun (z : I × (N → I)) (i : N) ↦
        Set.Icc.convexComb (z.2 i) (cubeStretch (z.2 i)) z.1 := by
      refine continuous_pi fun i ↦ ?_
      have hi : Continuous fun z : I × (N → I) ↦ z.2 i := (continuous_apply i).comp continuous_snd
      exact Set.Icc.continuous_convexComb_prod.comp
        (hi.prodMk ((continuous_cubeStretch.comp hi).prodMk continuous_fst))
    have e0 : ∀ y : N → I, (fun i ↦ Set.Icc.convexComb (y i) (cubeStretch (y i)) 0) = y :=
      fun y ↦ funext fun i ↦ Set.Icc.convexComb_zero (y i) (cubeStretch (y i))
    have e1 : ∀ y : N → I,
        (fun i ↦ Set.Icc.convexComb (y i) (cubeStretch (y i)) 1) = fun i ↦ cubeStretch (y i) :=
      fun y ↦ funext fun i ↦ Set.Icc.convexComb_one (y i) (cubeStretch (y i))
    have e2 : ∀ t : I, ∀ y ∈ Cube.boundary N,
        (fun i ↦ Set.Icc.convexComb (y i) (cubeStretch (y i)) t) ∈ Cube.boundary N := by
      rintro t y ⟨i, hi⟩
      have e : ∀ c : I, y i = c → cubeStretch c = c →
          Set.Icc.convexComb (y i) (cubeStretch (y i)) t = c := by
        intro c h h'
        rw [h, h', Set.Icc.convexComb_eq]
      exact ⟨i, hi.imp (fun h ↦ e 0 h cubeStretch_zero) fun h ↦ e 1 h cubeStretch_one⟩
    exact homotopicRel_mk (fun z ↦ f fun i ↦ Set.Icc.convexComb (z.2 i) (cubeStretch (z.2 i)) z.1)
      (f.1.continuous.comp hc) (fun y ↦ congrArg (fun w : N → I ↦ f w) (e0 y))
      (fun y ↦ congrArg (fun w : N → I ↦ f w) (e1 y))
      fun t y hy ↦ (f.2 _ (e2 t y hy)).trans (f.2 y hy).symm
  have s2 : f₁.HomotopicRel f₂ (Cube.boundary N) := by
    have hc : Continuous fun z : I × (N → I) ↦
        (Set.Icc.convexComb (0 : I) (cubeWeight z.2) z.1, fun i ↦ cubeStretch (z.2 i)) := by
      have ha : Continuous fun z : I × (N → I) ↦ Set.Icc.convexComb (0 : I) (cubeWeight z.2) z.1 :=
        Set.Icc.continuous_convexComb_prod.comp
          (continuous_const.prodMk ((hw.comp continuous_snd).prodMk continuous_fst))
      exact ha.prodMk (hs.comp continuous_snd)
    have e0 : ∀ y : N → I,
        F (Set.Icc.convexComb (0 : I) (cubeWeight y) 0, fun i ↦ cubeStretch (y i)) =
        f fun i ↦ cubeStretch (y i) := by
      intro y
      rw [Set.Icc.convexComb_zero, h0]
    have e1 : ∀ y : N → I,
        F (Set.Icc.convexComb (0 : I) (cubeWeight y) 1, fun i ↦ cubeStretch (y i)) =
        F (cubeWeight y, 0) := by
      intro y
      rw [Set.Icc.convexComb_one]
      rcases cubeStretch_mem_boundary_or y with hy | hy
      · exact hF _ _ hy
      · rw [hy]
        exact h1 _
    have e2 : ∀ t : I, ∀ y ∈ Cube.boundary N,
        F (Set.Icc.convexComb (0 : I) (cubeWeight y) t, fun i ↦ cubeStretch (y i)) =
          f fun i ↦ cubeStretch (y i) := by
      intro t y hy
      rw [cubeWeight_eq_zero hy, Set.Icc.convexComb_eq, h0]
    exact homotopicRel_mk
      (fun z ↦ F (Set.Icc.convexComb (0 : I) (cubeWeight z.2) z.1, fun i ↦ cubeStretch (z.2 i)))
      (F.continuous.comp hc) e0 e1 e2
  have s3 : f₂.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary N) := by
    have hc : Continuous fun z : I × (N → I) ↦
        (Set.Icc.convexComb (cubeWeight z.2) (0 : I) z.1, (0 : N → I)) := by
      have ha : Continuous fun z : I × (N → I) ↦ Set.Icc.convexComb (cubeWeight z.2) (0 : I) z.1 :=
        Set.Icc.continuous_convexComb_prod.comp
          ((hw.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))
      exact ha.prodMk continuous_const
    have e0 : ∀ y : N → I,
        F (Set.Icc.convexComb (cubeWeight y) (0 : I) 0, 0) = F (cubeWeight y, 0) := by
      intro y
      rw [Set.Icc.convexComb_zero]
    have e1 : ∀ y : N → I, F (Set.Icc.convexComb (cubeWeight y) (0 : I) 1, 0) = x := by
      intro y
      rw [Set.Icc.convexComb_one, h0]
      exact f.2 0 hz
    have e2 : ∀ t : I, ∀ y ∈ Cube.boundary N,
        F (Set.Icc.convexComb (cubeWeight y) (0 : I) t, 0) = F (cubeWeight y, 0) := by
      intro t y hy
      rw [cubeWeight_eq_zero hy, Set.Icc.convexComb_eq]
    exact homotopicRel_mk (fun z ↦ F (Set.Icc.convexComb (cubeWeight z.2) (0 : I) z.1, 0))
      (F.continuous.comp hc) e0 e1 e2
  exact (s1.trans s2).trans s3
theorem homotopic_const_of_homotopicWith [Finite N] [Nonempty N] {x c : X} (f : GenLoop N X x)
    (h : f.1.HomotopicWith (ContinuousMap.const _ c)
      fun g ↦ ∀ y ∈ Cube.boundary N, g y = g 0) : GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨F⟩ := h
  exact homotopic_const_of_sweep f F.toContinuousMap (fun y ↦ F.apply_zero y)
    (fun y ↦ (F.apply_one y).trans (F.apply_one 0).symm) fun t y hy ↦ F.prop t y hy
theorem homotopic_const_of_dominated [Finite N] [Nonempty N] (u : C(E, X)) (v : C(X, E))
    (huv : (ContinuousMap.id X).Homotopic (u.comp v)) {x : X}
    (h : ∀ g : GenLoop N E (v x), GenLoop.Homotopic g GenLoop.const) (f : GenLoop N X x) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨H⟩ := huv
  have hz : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  have hf : ∀ y ∈ Cube.boundary N, f y = f 0 := fun y hy ↦ (f.2 y hy).trans (f.2 0 hz).symm
  have hv : ∀ y ∈ Cube.boundary N, v.comp f.1 y = v x := fun y hy ↦ congrArg v (f.2 y hy)
  have hL : (v.comp f.1).HomotopicRel (ContinuousMap.const _ (v x)) (Cube.boundary N) :=
    h ⟨v.comp f.1, hv⟩
  obtain ⟨L⟩ := hL
  have hL' : ∀ t : I, ∀ y ∈ Cube.boundary N, L (t, y) = v x := fun t y hy ↦
    (L.eq_fst t hy).trans (hv y hy)
  have s1 : f.1.HomotopicWith (u.comp (v.comp f.1))
      fun g ↦ ∀ y ∈ Cube.boundary N, g y = g 0 :=
    ⟨{  toFun := fun z ↦ H (z.1, f z.2)
        continuous_toFun :=
          H.continuous.comp (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))
        map_zero_left := fun y ↦ H.apply_zero (f y)
        map_one_left := fun y ↦ H.apply_one (f y)
        prop' := fun t y hy ↦ congrArg (fun a ↦ H (t, a)) (hf y hy) }⟩
  have s2 : (u.comp (v.comp f.1)).HomotopicWith (ContinuousMap.const _ (u (v x)))
      fun g ↦ ∀ y ∈ Cube.boundary N, g y = g 0 :=
    ⟨{  toFun := fun z ↦ u (L z)
        continuous_toFun := u.continuous.comp L.continuous
        map_zero_left := fun y ↦ congrArg u (L.apply_zero y)
        map_one_left := fun y ↦ congrArg u (L.apply_one y)
        prop' := fun t y hy ↦ congrArg u ((hL' t y hy).trans (hL' t 0 hz).symm) }⟩
  exact homotopic_const_of_homotopicWith f (s1.trans s2)
theorem homotopic_const_of_contractible [Finite N] [Nonempty N] [ContractibleSpace X] {x : X}
    (f : GenLoop N X x) : GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨c, hc⟩ := id_nullhomotopic X
  refine homotopic_const_of_dominated (E := Unit) (ContinuousMap.const _ c)
    (ContinuousMap.const _ ()) hc (fun g ↦ ?_) f
  have e : g = GenLoop.const := Subtype.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  exact (congrArg (GenLoop.Homotopic g) e).mp (GenLoop.Homotopic.refl g)
def HigherHomotopyTrivial (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : X, Subsingleton (HomotopyGroup.Pi k X x)
namespace HigherHomotopyTrivial
theorem of_isCoveringMap {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (h : HigherHomotopyTrivial E) : HigherHomotopyTrivial X := by
  intro k hk x
  obtain ⟨e, rfl⟩ := hs x
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2
    (homotopic_const_of_isCoveringMap hp e (subsingleton_homotopyGroup_iff.1 (h k hk e)))
theorem of_isCoveringMap_base {p : E → X} (hp : IsCoveringMap p) (h : HigherHomotopyTrivial X) :
    HigherHomotopyTrivial E := by
  intro k hk e
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2
    (homotopic_const_of_isCoveringMap_base hp e (subsingleton_homotopyGroup_iff.1 (h k hk (p e))))
theorem of_dominated (u : C(E, X)) (v : C(X, E))
    (huv : (ContinuousMap.id X).Homotopic (u.comp v)) (h : HigherHomotopyTrivial E) :
    HigherHomotopyTrivial X := by
  intro k hk x
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2
    (homotopic_const_of_dominated u v huv (subsingleton_homotopyGroup_iff.1 (h k hk (v x))))
theorem of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv E X) (h : HigherHomotopyTrivial E) :
    HigherHomotopyTrivial X :=
  of_dominated e.toFun e.invFun e.right_inv.symm h
variable (X) in
theorem of_contractible [ContractibleSpace X] : HigherHomotopyTrivial X := by
  intro k hk x
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  exact subsingleton_homotopyGroup_iff.2 homotopic_const_of_contractible
end HigherHomotopyTrivial
theorem connectedSpace_and_higherHomotopyTrivial [ConnectedSpace E] (h : HigherHomotopyTrivial E)
    {p : E → X} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ConnectedSpace X ∧ HigherHomotopyTrivial X :=
  ⟨hs.connectedSpace hp.continuous, HigherHomotopyTrivial.of_isCoveringMap hp hs h⟩
theorem connectedSpace_and_higherHomotopyTrivial_of_action [ConnectedSpace E]
    (h : HigherHomotopyTrivial E) {G : Type*} [Group G] [MulAction G E] {p : E → X}
    (hp : IsQuotientCoveringMap p G) : ConnectedSpace X ∧ HigherHomotopyTrivial X :=
  connectedSpace_and_higherHomotopyTrivial h hp.isCoveringMap hp.surjective
theorem connectedSpace_and_higherHomotopyTrivial_of_contractible [ContractibleSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ConnectedSpace X ∧ HigherHomotopyTrivial X :=
  connectedSpace_and_higherHomotopyTrivial (HigherHomotopyTrivial.of_contractible E) hp hs
end
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X]
theorem homotopic_const_of_equiv {M N : Type*} (e : M ≃ N) {x : X}
    (h : ∀ g : GenLoop M X x, GenLoop.Homotopic g GenLoop.const) (f : GenLoop N X x) :
    GenLoop.Homotopic f GenLoop.const := by
  have hc : Continuous fun (y : M → I) (n : N) ↦ y (e.symm n) :=
    continuous_pi fun n ↦ continuous_apply (e.symm n)
  have hd : Continuous fun (z : N → I) (m : M) ↦ z (e m) :=
    continuous_pi fun m ↦ continuous_apply (e m)
  have hb : ∀ y ∈ Cube.boundary M, f (fun n ↦ y (e.symm n)) = x := by
    rintro y ⟨m, hm⟩
    have hm' : y (e.symm (e m)) = 0 ∨ y (e.symm (e m)) = 1 := by
      rw [e.symm_apply_apply]
      exact hm
    exact f.2 (fun n ↦ y (e.symm n)) ⟨e m, hm'⟩
  have hbz : ∀ z ∈ Cube.boundary N, (fun m ↦ z (e m)) ∈ Cube.boundary M := by
    rintro z ⟨n, hn⟩
    have hn' : z (e (e.symm n)) = 0 ∨ z (e (e.symm n)) = 1 := by
      rw [e.apply_symm_apply]
      exact hn
    exact ⟨e.symm n, hn'⟩
  have he : ∀ z : N → I, (fun n ↦ z (e (e.symm n))) = z := fun z ↦
    funext fun n ↦ congrArg z (e.apply_symm_apply n)
  obtain ⟨K⟩ : (⟨fun y ↦ f fun n ↦ y (e.symm n), f.1.continuous.comp hc⟩ :
      C(M → I, X)).HomotopicRel (ContinuousMap.const _ x) (Cube.boundary M) :=
    h ⟨⟨fun y ↦ f fun n ↦ y (e.symm n), f.1.continuous.comp hc⟩, hb⟩
  have h0 : ∀ z : N → I, K (0, fun m ↦ z (e m)) = f z := fun z ↦
    (K.apply_zero fun m ↦ z (e m)).trans (congrArg (fun w : N → I ↦ f w) (he z))
  have h1 : ∀ z : N → I, K (1, fun m ↦ z (e m)) = x := fun z ↦ K.apply_one fun m ↦ z (e m)
  have h2 : ∀ t : I, ∀ z ∈ Cube.boundary N, K (t, fun m ↦ z (e m)) = f z := fun t z hz ↦
    (K.eq_fst t (hbz z hz)).trans (congrArg (fun w : N → I ↦ f w) (he z))
  exact homotopicRel_mk (fun p ↦ K (p.1, fun m ↦ p.2 (e m)))
    (K.continuous.comp (continuous_fst.prodMk (hd.comp continuous_snd))) h0 h1 h2
theorem homotopic_const_zero [PathConnectedSpace X] {x : X} (f : GenLoop (Fin 0) X x) :
    GenLoop.Homotopic f GenLoop.const := by
  obtain ⟨γ⟩ : Nonempty (Path (f 0) x) := ⟨PathConnectedSpace.somePath (f 0) x⟩
  have h0 : ∀ y : Fin 0 → I, γ 0 = f y := fun y ↦
    γ.source.trans (congrArg (fun w : Fin 0 → I ↦ f w) (Subsingleton.elim 0 y))
  have h2 : ∀ t : I, ∀ y ∈ Cube.boundary (Fin 0), γ t = f y := by
    rintro _ _ ⟨i, -⟩
    exact i.elim0
  exact homotopicRel_mk (fun p ↦ γ p.1) (γ.continuous.comp continuous_fst) h0
    (fun _ ↦ γ.target) h2
theorem homotopic_const_one [SimplyConnectedSpace X] {x : X} (f : GenLoop (Fin 1) X x) :
    GenLoop.Homotopic f GenLoop.const := by
  have hc : Continuous fun (t : I) (_ : Fin 1) ↦ t := continuous_pi fun _ ↦ continuous_id
  have b0 : (fun _ : Fin 1 ↦ (0 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
  have b1 : (fun _ : Fin 1 ↦ (1 : I)) ∈ Cube.boundary (Fin 1) := ⟨0, Or.inr rfl⟩
  have hy : ∀ y : Fin 1 → I, (fun _ : Fin 1 ↦ y 0) = y := fun y ↦
    funext fun i ↦ congrArg y (Subsingleton.elim 0 i)
  let γ : Path x x :=
    { toFun := fun t ↦ f fun _ ↦ t
      continuous_toFun := f.1.continuous.comp hc
      source' := f.2 _ b0
      target' := f.2 _ b1 }
  obtain ⟨H⟩ : γ.Homotopic (Path.refl x) :=
    SimplyConnectedSpace.paths_homotopic γ (Path.refl x)
  have h0 : ∀ y : Fin 1 → I, H (0, y 0) = f y := fun y ↦
    (H.apply_zero (y 0)).trans (congrArg (fun w : Fin 1 → I ↦ f w) (hy y))
  have h1 : ∀ y : Fin 1 → I, H (1, y 0) = x := fun y ↦ H.apply_one (y 0)
  have h2 : ∀ t : I, ∀ y ∈ Cube.boundary (Fin 1), H (t, y 0) = f y := by
    intro t y hyb
    have h3 : f y = x := f.2 y hyb
    obtain ⟨i, hi⟩ := hyb
    rw [Subsingleton.elim i 0] at hi
    rcases hi with hi | hi
    · rw [hi]
      exact (H.source t).trans h3.symm
    · rw [hi]
      exact (H.target t).trans h3.symm
  exact homotopicRel_mk (fun p ↦ H (p.1, p.2 0))
    (H.continuous.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))) h0 h1 h2
theorem homotopic_const_of_simplyConnected [SimplyConnectedSpace X] (h : HigherHomotopyTrivial X)
    (k : ℕ) {x : X} (f : GenLoop (Fin k) X x) : GenLoop.Homotopic f GenLoop.const := by
  match k, f with
  | 0, f => exact homotopic_const_zero f
  | 1, f => exact homotopic_const_one f
  | k + 2, f => exact subsingleton_homotopyGroup_iff.1 (h (k + 2) (Nat.le_add_left 2 k) x) f
theorem HigherHomotopyTrivial.subsingleton_homotopyGroup [SimplyConnectedSpace X]
    (h : HigherHomotopyTrivial X) (k : ℕ) (x : X) : Subsingleton (HomotopyGroup.Pi k X x) :=
  subsingleton_homotopyGroup_iff.2 (homotopic_const_of_simplyConnected h k)
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
open Set Metric
open scoped unitInterval
noncomputable section
variable {X : Type*} [TopologicalSpace X]
namespace SphereExtension
section Norm
variable {ι : Type*} [Fintype ι] {z : ι → ℝ}
theorem abs_le_one (hz : ‖z‖ ≤ 1) (k : ι) : |z k| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm z k).trans hz
theorem norm_le_one (h : ∀ k, |z k| ≤ 1) : ‖z‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ (Real.norm_eq_abs (z k)).le.trans (h k)
theorem one_le_norm {k : ι} (h : |z k| = 1) : 1 ≤ ‖z‖ := by
  have h1 := norm_le_pi_norm z k
  rw [Real.norm_eq_abs, h] at h1
  exact h1
theorem exists_abs_eq_one (hz : ‖z‖ = 1) : ∃ k, |z k| = 1 := by
  by_contra hne
  have h1 : ∀ k, ‖z k‖ < 1 := fun k ↦ by
    rw [Real.norm_eq_abs]
    exact lt_of_le_of_ne (abs_le_one hz.le k) fun h ↦ hne ⟨k, h⟩
  exact ((pi_norm_lt_iff one_pos).2 h1).ne hz
end Norm
section Tilt
variable {ι : Type*} [DecidableEq ι]
def south (i : ι) (k : ι) : ℝ := if k = i then -1 else 0
theorem south_same (i : ι) : south i i = -1 := if_pos rfl
theorem south_of_ne {i k : ι} (h : k ≠ i) : south i k = 0 := if_neg h
def tilt (i : ι) (a : ℝ) (p : ι → ℝ) : ι → ℝ := (1 - a) • p + a • south i
theorem tilt_zero (i : ι) (p : ι → ℝ) : tilt i 0 p = p := by
  rw [tilt, sub_zero, one_smul, zero_smul, add_zero]
theorem tilt_one (i : ι) (p : ι → ℝ) : tilt i 1 p = south i := by
  rw [tilt, sub_self, zero_smul, one_smul, zero_add]
end Tilt
section Turn
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i : ι} {p : ι → ℝ}
def side (i : ι) (p : ι → ℝ) : ℝ := ‖fun j : {j // j ≠ i} ↦ p j‖
def reach (i : ι) (p : ι → ℝ) : ℝ := max (-p i) (side i p)
def turn (i : ι) (t : ℝ) (p : ι → ℝ) : ι → ℝ :=
  ‖tilt i (t * reach i p) p‖⁻¹ • tilt i (t * reach i p) p
def pole (i : ι) : ι → ℝ := ‖south i‖⁻¹ • south i
theorem abs_le_side {j : ι} (h : j ≠ i) (p : ι → ℝ) : |p j| ≤ side i p := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (fun j : {j // j ≠ i} ↦ p j) ⟨j, h⟩
theorem side_nonneg (i : ι) (p : ι → ℝ) : 0 ≤ side i p := norm_nonneg _
theorem reach_nonneg (i : ι) (p : ι → ℝ) : 0 ≤ reach i p :=
  (side_nonneg i p).trans (le_max_right (-p i) (side i p))
theorem reach_le_one (hp : ‖p‖ ≤ 1) : reach i p ≤ 1 := by
  have h : ‖fun j : {j // j ≠ i} ↦ p j‖ ≤ 1 := norm_le_one fun j ↦ abs_le_one hp j.1
  exact max_le ((neg_le_abs (p i)).trans (abs_le_one hp i)) h
theorem reach_eq_one_of_side {j : ι} (h : j ≠ i) (hp : ‖p‖ ≤ 1) (hj : |p j| = 1) :
    reach i p = 1 :=
  le_antisymm (reach_le_one hp)
    ((hj.symm.le.trans (abs_le_side h p)).trans (le_max_right (-p i) (side i p)))
theorem reach_eq_one_of_neg (hp : ‖p‖ ≤ 1) (hi : p i = -1) : reach i p = 1 := by
  have h : 1 ≤ -p i := by linarith
  exact le_antisymm (reach_le_one hp) (h.trans (le_max_left (-p i) (side i p)))
theorem continuous_reach (i : ι) : Continuous (reach i) := by
  have h1 : Continuous fun p : ι → ℝ ↦ -p i := (continuous_apply i).neg
  have h2 : Continuous fun (p : ι → ℝ) (j : {j // j ≠ i}) ↦ p j :=
    continuous_pi fun j ↦ continuous_apply j.1
  exact h1.max h2.norm
theorem tilt_ne_zero {a : ℝ} (ha : 0 ≤ a) (har : a ≤ reach i p) (hp : ‖p‖ = 1) :
    tilt i a p ≠ 0 := by
  intro h
  have h1 : ∀ k, (1 - a) * p k + a * south i k = 0 := fun k ↦ congrFun h k
  have hi : (1 - a) * p i - a = 0 := by
    have h2 := h1 i
    rw [south_same] at h2
    linarith
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne (har.trans (reach_le_one hp.le)) fun h2 ↦ ?_
    rw [h2] at hi
    norm_num at hi
  have hpos : 0 < 1 - a := sub_pos.2 ha1
  have hk : ∀ k, k ≠ i → p k = 0 := by
    intro k hki
    have h2 := h1 k
    rw [south_of_ne hki, mul_zero, add_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hpos.ne'
  have hside : side i p = 0 := by
    have h2 : (fun j : {j // j ≠ i} ↦ p j) = 0 := funext fun j ↦ hk j.1 j.2
    exact norm_eq_zero.2 h2
  have hpi : 0 ≤ p i := by
    by_contra hn
    have h2 := mul_neg_of_pos_of_neg hpos (not_le.1 hn)
    linarith
  have hr : reach i p = 0 := by
    have h2 : max (-p i) (side i p) = 0 := by
      rw [hside]
      exact max_eq_right (neg_nonpos.2 hpi)
    exact h2
  have ha0 : a = 0 := le_antisymm (har.trans hr.le) ha
  have hp0 : p = 0 := by
    funext k
    by_cases hki : k = i
    · rw [ha0] at hi
      have h2 : p i = 0 := by linarith
      rw [hki]
      exact h2
    · exact hk k hki
  rw [hp0, norm_zero] at hp
  exact zero_ne_one hp
theorem tilt_reach_ne_zero {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : ‖p‖ = 1) :
    tilt i (t * reach i p) p ≠ 0 :=
  tilt_ne_zero (mul_nonneg h0 (reach_nonneg i p)) (mul_le_of_le_one_left (reach_nonneg i p) h1) hp
theorem norm_turn {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hp : ‖p‖ = 1) : ‖turn i t p‖ = 1 := by
  rw [turn, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (tilt_reach_ne_zero (i := i) h0 h1 hp))]
theorem turn_zero (hp : ‖p‖ = 1) : turn i 0 p = p := by
  rw [turn, zero_mul, tilt_zero, hp, inv_one, one_smul]
theorem turn_one (h : reach i p = 1) : turn i 1 p = pole i := by
  rw [turn, h, mul_one, tilt_one, pole]
variable (ι) in
def turnDomain : Set (ℝ × (ι → ℝ)) := {q | (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ ‖q.2‖ = 1}
theorem continuousOn_turn (i : ι) :
    ContinuousOn (fun q : ℝ × (ι → ℝ) ↦ turn i q.1 q.2) (turnDomain ι) := by
  have ha : Continuous fun q : ℝ × (ι → ℝ) ↦ q.1 * reach i q.2 :=
    continuous_fst.mul ((continuous_reach i).comp continuous_snd)
  have hc : Continuous fun q : ℝ × (ι → ℝ) ↦ tilt i (q.1 * reach i q.2) q.2 :=
    ((continuous_const.sub ha).smul continuous_snd).add (ha.smul continuous_const)
  exact (hc.norm.continuousOn.inv₀ fun _ hq ↦
    norm_ne_zero_iff.2 (tilt_reach_ne_zero hq.1.1 hq.1.2 hq.2)).smul hc.continuousOn
variable (ι) in
def outerHalf : Set (ι → ℝ) := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
omit [DecidableEq ι] in
theorem norm_ne_zero_of_outer {z : ι → ℝ} (hz : z ∈ outerHalf ι) : ‖z‖ ≠ 0 :=
  (lt_of_lt_of_le one_half_pos hz.1).ne'
omit [DecidableEq ι] in
theorem mem_turnDomain_of_outer {z : ι → ℝ} (hz : z ∈ outerHalf ι) :
    (2 - 2 * ‖z‖, ‖z‖⁻¹ • z) ∈ turnDomain ι := by
  have h0 : ‖z‖ ≠ 0 := norm_ne_zero_of_outer hz
  have h1 : 1 / 2 ≤ ‖z‖ := hz.1
  have h2 : ‖z‖ ≤ 1 := hz.2
  have h3 : 0 ≤ 2 - 2 * ‖z‖ := by linarith
  have h4 : 2 - 2 * ‖z‖ ≤ 1 := by linarith
  have h5 : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  exact ⟨⟨h3, h4⟩, h5⟩
theorem continuousOn_turn_outer (i : ι) :
    ContinuousOn (fun z : ι → ℝ ↦ turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)) (outerHalf ι) := by
  have k1 : Continuous fun z : ι → ℝ ↦ 2 - 2 * ‖z‖ :=
    continuous_const.sub (continuous_const.mul continuous_norm)
  have k2 : ContinuousOn (fun z : ι → ℝ ↦ ‖z‖) (outerHalf ι) := continuous_norm.continuousOn
  have k3 : ContinuousOn (fun z : ι → ℝ ↦ ‖z‖⁻¹ • z) (outerHalf ι) :=
    (k2.inv₀ fun _ hz ↦ norm_ne_zero_of_outer hz).smul continuousOn_id
  have k4 : ContinuousOn (fun z : ι → ℝ ↦ (2 - 2 * ‖z‖, ‖z‖⁻¹ • z)) (outerHalf ι) :=
    k1.continuousOn.prodMk k3
  have k5 : MapsTo (fun z : ι → ℝ ↦ (2 - 2 * ‖z‖, ‖z‖⁻¹ • z)) (outerHalf ι) (turnDomain ι) :=
    fun _ hz ↦ mem_turnDomain_of_outer hz
  have k6 := (continuousOn_turn i).comp k4 k5
  exact k6
theorem mapsTo_turn_outer (i : ι) :
    MapsTo (fun z : ι → ℝ ↦ turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)) (outerHalf ι) (sphere 0 1) := by
  intro z hz
  have h1 := mem_turnDomain_of_outer hz
  have h2 : 0 ≤ 2 - 2 * ‖z‖ := h1.1.1
  have h3 : 2 - 2 * ‖z‖ ≤ 1 := h1.1.2
  have h4 : ‖‖z‖⁻¹ • z‖ = 1 := h1.2
  have h5 : ‖turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)‖ = 1 := norm_turn h2 h3 h4
  exact mem_sphere_zero_iff_norm.2 h5
def radial (i : ι) (f g₀ : (ι → ℝ) → X) (z : ι → ℝ) : X :=
  if ‖z‖ ≤ 1 / 2 then g₀ ((2 : ℝ) • z) else f (turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z))
omit [TopologicalSpace X] in
theorem radial_of_le {f g₀ : (ι → ℝ) → X} {z : ι → ℝ} (hz : ‖z‖ ≤ 1 / 2) :
    radial i f g₀ z = g₀ ((2 : ℝ) • z) := if_pos hz
omit [TopologicalSpace X] in
theorem radial_of_ge {f g₀ : (ι → ℝ) → X} (h : ∀ z, ‖z‖ = 1 → g₀ z = f (turn i 1 z)) {z : ι → ℝ}
    (hz : 1 / 2 ≤ ‖z‖) : radial i f g₀ z = f (turn i (2 - 2 * ‖z‖) (‖z‖⁻¹ • z)) := by
  rcases hz.eq_or_lt with hz' | hz'
  · have h1 : ‖z‖⁻¹ = 2 := by
      rw [← hz']
      norm_num
    have h2 : 2 - 2 * ‖z‖ = 1 := by
      rw [← hz']
      norm_num
    have h3 : ‖(2 : ℝ) • z‖ = 1 := by
      rw [norm_smul, ← hz', Real.norm_eq_abs, abs_two]
      norm_num
    rw [radial_of_le hz'.symm.le, h1, h2]
    exact h _ h3
  · exact if_neg (not_le.2 hz')
theorem continuousOn_radial_outer {f g₀ : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1))
    (h : ∀ z, ‖z‖ = 1 → g₀ z = f (turn i 1 z)) : ContinuousOn (radial i f g₀) (outerHalf ι) := by
  have h1 := hf.comp (continuousOn_turn_outer i) (mapsTo_turn_outer i)
  exact h1.congr fun _ hz ↦ radial_of_ge h hz.1
theorem continuousOn_radial_inner {f g₀ : (ι → ℝ) → X} (hg₀ : Continuous g₀) :
    ContinuousOn (radial i f g₀) {z : ι → ℝ | ‖z‖ ≤ 1 / 2} := by
  have h1 : Continuous fun z : ι → ℝ ↦ g₀ ((2 : ℝ) • z) :=
    hg₀.comp (continuous_const_smul (2 : ℝ))
  exact h1.continuousOn.congr fun _ hz ↦ radial_of_le hz
theorem exists_radial {f g₀ : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1))
    (hg₀ : Continuous g₀) (h : ∀ z, ‖z‖ = 1 → g₀ z = f (turn i 1 z)) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  have hA1 : IsClosed {z : ι → ℝ | ‖z‖ ≤ 1 / 2} := isClosed_le continuous_norm continuous_const
  have hA2 : IsClosed (outerHalf ι) := by
    have k1 : IsClosed {z : ι → ℝ | 1 / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have k2 : IsClosed {z : ι → ℝ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    exact k1.inter k2
  have hc1 : ContinuousOn (radial i f g₀) {z : ι → ℝ | ‖z‖ ≤ 1 / 2} :=
    continuousOn_radial_inner hg₀
  have hc2 : ContinuousOn (radial i f g₀) (outerHalf ι) := continuousOn_radial_outer hf h
  refine ⟨radial i f g₀, (hc1.union_of_isClosed hc2 hA1 hA2).mono ?_, ?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    rcases le_total ‖z‖ (1 / 2) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hz'⟩
  · intro z hz
    have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h0 : 1 / 2 ≤ ‖z‖ := by linarith
    have h1 : 2 - 2 * ‖z‖ = 0 := by linarith
    have h2 : ‖z‖⁻¹ • z = z := by rw [hz', inv_one, one_smul]
    rw [radial_of_ge h h0, h1, h2, turn_zero hz']
def face (i : ι) (y : {j // j ≠ i} → I) (k : ι) : ℝ :=
  if hk : k = i then 1 else 2 * (y ⟨k, hk⟩ : ℝ) - 1
omit [Fintype ι] in
theorem face_of_eq {k : ι} (hk : k = i) (y : {j // j ≠ i} → I) : face i y k = 1 := dif_pos hk
omit [Fintype ι] in
theorem face_of_ne {k : ι} (hk : k ≠ i) (y : {j // j ≠ i} → I) :
    face i y k = 2 * (y ⟨k, hk⟩ : ℝ) - 1 := dif_neg hk
omit [Fintype ι] in
theorem continuous_face (i : ι) : Continuous (face i) := by
  refine continuous_pi fun k ↦ ?_
  by_cases hk : k = i
  · have h : Continuous fun _ : {j // j ≠ i} → I ↦ (1 : ℝ) := continuous_const
    exact h.congr fun y ↦ (face_of_eq hk y).symm
  · have h : Continuous fun y : {j // j ≠ i} → I ↦ 2 * (y ⟨k, hk⟩ : ℝ) - 1 :=
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply _))).sub continuous_const
    exact h.congr fun y ↦ (face_of_ne hk y).symm
theorem norm_face (i : ι) (y : {j // j ≠ i} → I) : ‖face i y‖ = 1 := by
  refine le_antisymm (norm_le_one fun k ↦ ?_)
    (one_le_norm (k := i) ((congrArg abs (face_of_eq rfl y)).trans abs_one))
  by_cases hk : k = i
  · exact (congrArg abs (face_of_eq hk y)).le.trans abs_one.le
  · have h0 : 0 ≤ (y ⟨k, hk⟩ : ℝ) := (y ⟨k, hk⟩).2.1
    have h1 : (y ⟨k, hk⟩ : ℝ) ≤ 1 := (y ⟨k, hk⟩).2.2
    rw [face_of_ne hk]
    exact abs_le.2 ⟨by linarith, by linarith⟩
theorem reach_face {y : {j // j ≠ i} → I} (hy : y ∈ Cube.boundary {j // j ≠ i}) :
    reach i (face i y) = 1 := by
  obtain ⟨j, hj⟩ := hy
  have h1 : face i y j.1 = 2 * (y j : ℝ) - 1 := face_of_ne j.2 y
  have h2 : |face i y j.1| = 1 := by
    rw [h1]
    rcases hj with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  exact reach_eq_one_of_side j.2 (norm_face i y).le h2
def toUnit (r : ℝ) : I := projIcc (0 : ℝ) 1 zero_le_one ((r + 1) / 2)
theorem continuous_toUnit : Continuous toUnit := by
  have h : Continuous fun r : ℝ ↦ (r + 1) / 2 := by fun_prop
  exact continuous_projIcc.comp h
theorem coe_toUnit {r : ℝ} (hr : |r| ≤ 1) : (toUnit r : ℝ) = (r + 1) / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have h : (r + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
theorem toUnit_neg_one : toUnit (-1) = 0 := by
  have h : ((-1 : ℝ) + 1) / 2 ≤ 0 := by norm_num
  exact projIcc_eq_zero.2 h
theorem toUnit_one : toUnit 1 = 1 := by
  have h : (1 : ℝ) ≤ (1 + 1) / 2 := by norm_num
  exact projIcc_eq_one.2 h
theorem continuous_turned_face {f : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1)) (i : ι) :
    Continuous fun y : {j // j ≠ i} → I ↦ f (turn i 1 (face i y)) := by
  have h0 : Continuous fun y : {j // j ≠ i} → I ↦ ((1 : ℝ), face i y) :=
    continuous_const.prodMk (continuous_face i)
  have hm : ∀ y : {j // j ≠ i} → I, ((1 : ℝ), face i y) ∈ turnDomain ι :=
    fun y ↦ ⟨⟨zero_le_one, le_rfl⟩, norm_face i y⟩
  have h1 := (continuousOn_turn i).comp_continuous h0 hm
  have h2 : Continuous fun y : {j // j ≠ i} → I ↦ turn i 1 (face i y) := h1
  have h3 : ∀ y : {j // j ≠ i} → I, turn i 1 (face i y) ∈ sphere (0 : ι → ℝ) 1 :=
    fun y ↦ mem_sphere_zero_iff_norm.2 (norm_turn zero_le_one le_rfl (norm_face i y))
  exact hf.comp_continuous h2 h3
theorem face_toUnit {z : ι → ℝ} (hz : ‖z‖ = 1) (h1 : z i = 1) :
    face i (fun j : {j // j ≠ i} ↦ toUnit (z j)) = z := by
  funext l
  by_cases hl : l = i
  · rw [face_of_eq hl, hl, h1]
  · have h3 : (toUnit (z l) : ℝ) = (z l + 1) / 2 := coe_toUnit (abs_le_one hz.le l)
    have h4 : face i (fun j : {j // j ≠ i} ↦ toUnit (z j)) l = 2 * (toUnit (z l) : ℝ) - 1 :=
      face_of_ne hl _
    rw [h4, h3]
    ring
omit [Fintype ι] [DecidableEq ι] in
theorem toUnit_mem_boundary {z : ι → ℝ} {k : ι} (hki : k ≠ i) (hk : |z k| = 1) :
    (fun j : {j // j ≠ i} ↦ toUnit (z j)) ∈ Cube.boundary {j // j ≠ i} := by
  have h3 : toUnit (z k) = 0 ∨ toUnit (z k) = 1 := by
    rcases (abs_eq zero_le_one).1 hk with h1 | h1
    · right
      rw [h1]
      exact toUnit_one
    · left
      rw [h1]
      exact toUnit_neg_one
  exact ⟨⟨k, hki⟩, h3⟩
omit [TopologicalSpace X] in
theorem cap_eq {f : (ι → ℝ) → X} {Φ : I × ({j // j ≠ i} → I) → X}
    (h0 : ∀ y, Φ (0, y) = f (turn i 1 (face i y))) (h1 : ∀ y, Φ (1, y) = f (pole i))
    (h2 : ∀ t, ∀ y ∈ Cube.boundary {j // j ≠ i}, Φ (t, y) = f (pole i)) {z : ι → ℝ}
    (hz : ‖z‖ = 1) :
    Φ (toUnit (-z i), fun j : {j // j ≠ i} ↦ toUnit (z j)) = f (turn i 1 z) := by
  obtain ⟨k, hk⟩ := exists_abs_eq_one hz
  by_cases hki : k = i
  · rw [hki] at hk
    rcases (abs_eq zero_le_one).1 hk with h3 | h3
    · 
      have e1 : toUnit (-z i) = 0 := by
        rw [h3]
        exact toUnit_neg_one
      rw [e1, h0, face_toUnit hz h3]
    · 
      have e1 : toUnit (-z i) = 1 := by
        rw [h3, neg_neg]
        exact toUnit_one
      rw [e1, h1, turn_one (reach_eq_one_of_neg hz.le h3)]
  · 
    rw [h2 _ _ (toUnit_mem_boundary hki hk), turn_one (reach_eq_one_of_side hki hz.le hk)]
theorem exists_extension
    (h : ∀ {x : X} (φ : GenLoop {j // j ≠ i} X x), GenLoop.Homotopic φ GenLoop.const)
    {f : (ι → ℝ) → X} (hf : ContinuousOn f (sphere 0 1)) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  have hc := continuous_turned_face hf i
  have hb : ∀ y ∈ Cube.boundary {j // j ≠ i}, f (turn i 1 (face i y)) = f (pole i) :=
    fun y hy ↦ congrArg f (turn_one (reach_face hy))
  obtain ⟨Φ⟩ : (⟨fun y ↦ f (turn i 1 (face i y)), hc⟩ : C({j // j ≠ i} → I, X)).HomotopicRel
      (ContinuousMap.const _ (f (pole i))) (Cube.boundary {j // j ≠ i}) :=
    h (x := f (pole i)) ⟨⟨fun y ↦ f (turn i 1 (face i y)), hc⟩, hb⟩
  have e0 : ∀ y, Φ (0, y) = f (turn i 1 (face i y)) := fun y ↦ Φ.apply_zero y
  have e1 : ∀ y, Φ (1, y) = f (pole i) := fun y ↦ Φ.apply_one y
  have e2 : ∀ t, ∀ y ∈ Cube.boundary {j // j ≠ i}, Φ (t, y) = f (pole i) :=
    fun t y hy ↦ (Φ.eq_fst t hy).trans (hb y hy)
  have hg : Continuous fun z : ι → ℝ ↦
      Φ (toUnit (-z i), fun j : {j // j ≠ i} ↦ toUnit (z j)) := by
    have h1 : Continuous fun z : ι → ℝ ↦ toUnit (-z i) :=
      continuous_toUnit.comp (continuous_apply i).neg
    have h2 : Continuous fun (z : ι → ℝ) (j : {j // j ≠ i}) ↦ toUnit (z j) :=
      continuous_pi fun j ↦ continuous_toUnit.comp (continuous_apply j.1)
    exact Φ.continuous.comp (h1.prodMk h2)
  exact exists_radial hf hg fun _ hz ↦ cap_eq (Φ := ⇑Φ) e0 e1 e2 hz
end Turn
end SphereExtension
theorem HigherHomotopyTrivial.exists_extension_sphere [SimplyConnectedSpace X]
    (h : HigherHomotopyTrivial X) {ι : Type*} [Fintype ι] {f : (ι → ℝ) → X}
    (hf : ContinuousOn f (sphere 0 1)) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | hne
  · haveI : Nonempty X := PathConnectedSpace.nonempty
    refine ⟨fun _ ↦ Classical.arbitrary X, continuousOn_const, fun z hz ↦ ?_⟩
    have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rw [Subsingleton.elim z 0, norm_zero] at hz'
    exact absurd hz' zero_ne_one
  · obtain ⟨i⟩ := hne
    exact SphereExtension.exists_extension (i := i)
      (fun φ ↦ homotopic_const_of_equiv (Fintype.equivFin {j // j ≠ i}).symm
        (fun g ↦ homotopic_const_of_simplyConnected h _ g) φ) hf
end
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
open Set Metric Topology
def WeaklyContractible {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  s.Nonempty ∧ ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → X),
    ContinuousOn f (sphere 0 1) → MapsTo f (sphere 0 1) s →
      ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) s ∧
        EqOn g f (sphere 0 1)
section Norm
variable {κ : Type*} [Fintype κ] {u : κ → ℝ} {r : ℝ}
theorem norm_le_iff_abs (hr : 0 ≤ r) : ‖u‖ ≤ r ↔ ∀ k, |u k| ≤ r := by
  have h : ‖u‖ ≤ r ↔ ∀ k, ‖u k‖ ≤ r := pi_norm_le_iff_of_nonneg hr
  simpa only [Real.norm_eq_abs] using h
theorem le_norm_iff_abs (hr : 0 < r) : r ≤ ‖u‖ ↔ ∃ k, r ≤ |u k| := by
  have h : ‖u‖ < r ↔ ∀ k, ‖u k‖ < r := pi_norm_lt_iff hr
  constructor
  · intro hu
    by_contra hne
    refine absurd (h.2 fun k => ?_) (not_lt.2 hu)
    rw [Real.norm_eq_abs]
    exact lt_of_not_ge fun hk => hne ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact hk.trans (norm_le_pi_norm u k)
end Norm
section Cells
variable {ι : Type*}
noncomputable def width (n : ℤ) : ℝ := if Odd n then 1 else 0
theorem width_odd {n : ℤ} (h : Odd n) : width n = 1 := if_pos h
theorem width_even {n : ℤ} (h : ¬ Odd n) : width n = 0 := if_neg h
theorem width_nonneg (n : ℤ) : 0 ≤ width n := by
  by_cases h : Odd n
  · rw [width_odd h]; exact zero_le_one
  · rw [width_even h]
theorem width_le_one (n : ℤ) : width n ≤ 1 := by
  by_cases h : Odd n
  · rw [width_odd h]
  · rw [width_even h]; exact zero_le_one
def cell (c : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, |x i - c i| ≤ width (c i)}
def rim (c : ι → ℤ) : Set (ι → ℝ) := {x | x ∈ cell c ∧ ∃ i, Odd (c i) ∧ |x i - c i| = 1}
def Face (d c : ι → ℤ) : Prop := ∀ i, d i = c i ∨ (Odd (c i) ∧ |d i - c i| = 1)
theorem eq_of_mem_cell {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) {i : ι} (h : ¬ Odd (c i)) :
    x i = c i := by
  have h1 := hx i
  rw [width_even h] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
theorem isClosed_cell (c : ι → ℤ) : IsClosed (cell c) := by
  have h : cell c = ⋂ i, {x : ι → ℝ | |x i - c i| ≤ width (c i)} := by
    ext x
    exact ⟨fun hx => mem_iInter.2 fun i => hx i, fun hx i => mem_iInter.1 hx i⟩
  rw [h]
  exact isClosed_iInter fun i =>
    isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const
theorem not_odd_of_face {a b : ℤ} (ha : Odd a) (h : |b - a| = 1) : ¬ Odd b := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := ha
  rcases abs_cases (b - a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
theorem Face.refl (c : ι → ℤ) : Face c c := fun _ => Or.inl rfl
theorem Face.trans {d c e : ι → ℤ} (h1 : Face d c) (h2 : Face c e) : Face d e := by
  intro i
  rcases h1 i with h | ⟨ho, h⟩
  · rw [h]
    exact h2 i
  · rcases h2 i with h' | ⟨ho', h'⟩
    · right
      rw [← h']
      exact ⟨ho, h⟩
    · exact absurd ho (not_odd_of_face ho' h')
theorem Face.cell_subset {d c : ι → ℤ} (h : Face d c) : cell d ⊆ cell c := by
  intro x hx i
  rcases h i with h' | ⟨ho, h'⟩
  · have h1 := hx i
    rwa [h'] at h1
  · rw [width_odd ho, eq_of_mem_cell hx (not_odd_of_face ho h')]
    have h1 : |(d i : ℝ) - (c i : ℝ)| = 1 := by exact_mod_cast h'
    exact h1.le
theorem Face.abs_le {d c : ι → ℤ} (h : Face d c) {i : ι} {N : ℤ} (hc : |c i| ≤ 2 * N) :
    |d i| ≤ 2 * N := by
  rcases h i with h' | ⟨ho, h'⟩
  · rwa [h']
  · obtain ⟨k, hk⟩ := ho
    have h1 := _root_.abs_le.1 hc
    have h2 := _root_.abs_le.1 h'.le
    exact _root_.abs_le.2 ⟨by omega, by omega⟩
theorem Face.le_abs {d c : ι → ℤ} (h : Face d c) {i : ι} {N : ℤ} (hc : 2 * N ≤ |c i|) :
    2 * N ≤ |d i| := by
  rcases h i with h' | ⟨ho, h'⟩
  · rwa [h']
  · obtain ⟨k, hk⟩ := ho
    have h2 := _root_.abs_le.1 h'.le
    rcases _root_.le_abs.1 hc with h1 | h1
    · exact _root_.le_abs.2 (Or.inl (by omega))
    · exact _root_.le_abs.2 (Or.inr (by omega))
theorem abs_le_of_mem_cell {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) {i : ι} {N : ℤ}
    (h : |c i| ≤ 2 * N) : |x i| ≤ 2 * (N : ℝ) := by
  by_cases ho : Odd (c i)
  · have h1 := hx i
    rw [width_odd ho] at h1
    obtain ⟨k, hk⟩ := ho
    have h2 := abs_le.1 h
    have h3 : -(2 * N) + 1 ≤ c i := by omega
    have h4 : c i + 1 ≤ 2 * N := by omega
    have h5 : -(2 * (N : ℝ)) + 1 ≤ c i := by exact_mod_cast h3
    have h6 : (c i : ℝ) + 1 ≤ 2 * N := by exact_mod_cast h4
    have h7 := abs_le.1 h1
    exact abs_le.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩
  · rw [eq_of_mem_cell hx ho]
    exact_mod_cast h
theorem le_abs_of_mem_cell {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) {i : ι} {N : ℤ}
    (h : 2 * N ≤ |c i|) : 2 * (N : ℝ) ≤ |x i| := by
  by_cases ho : Odd (c i)
  · have h1 := hx i
    rw [width_odd ho] at h1
    obtain ⟨k, hk⟩ := ho
    have h7 := abs_le.1 h1
    rcases le_abs.1 h with h2 | h2
    · have h3 : 2 * N + 1 ≤ c i := by omega
      have h4 : 2 * (N : ℝ) + 1 ≤ c i := by exact_mod_cast h3
      exact le_abs.2 (Or.inl (by linarith [h7.1]))
    · have h3 : 2 * N + 1 ≤ -c i := by omega
      have h4 : 2 * (N : ℝ) + 1 ≤ -c i := by exact_mod_cast h3
      exact le_abs.2 (Or.inr (by linarith [h7.2]))
  · rw [eq_of_mem_cell hx ho]
    exact_mod_cast h
theorem exists_int_cell (t : ℝ) : ∃ n : ℤ, |t - n| ≤ width n ∧
    ∀ N : ℤ, (|t| ≤ 2 * (N : ℝ) → |n| ≤ 2 * N) ∧ (2 * (N : ℝ) ≤ |t| → 2 * N ≤ |n|) := by
  obtain ⟨k, h1, h2⟩ : ∃ k : ℤ, (k : ℝ) ≤ t / 2 ∧ t / 2 < k + 1 :=
    ⟨⌊t / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  by_cases h : t = 2 * (k : ℝ)
  · have hc : t = ((2 * k : ℤ) : ℝ) := by rw [h]; push_cast; ring
    refine ⟨2 * k, ?_, fun N => ?_⟩
    · have ho : ¬ Odd (2 * k) := by
        rintro ⟨l, hl⟩
        omega
      rw [width_even ho, hc]
      exact le_of_eq (by rw [sub_self, abs_zero])
    · rw [hc]
      constructor
      · intro h'
        exact_mod_cast h'
      · intro h'
        exact_mod_cast h'
  · have h3 : 2 * (k : ℝ) < t := lt_of_le_of_ne (by linarith) (Ne.symm h)
    have h4 : t < 2 * (k : ℝ) + 2 := by linarith
    refine ⟨2 * k + 1, ?_, fun N => ⟨fun h5 => ?_, fun h5 => ?_⟩⟩
    · rw [width_odd ⟨k, rfl⟩]
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h6 := abs_le.1 h5
      have h7 : (k : ℝ) < N := by linarith [h6.2]
      have h8 : -(N : ℝ) < k + 1 := by linarith [h6.1]
      have h7' : k < N := by exact_mod_cast h7
      have h8' : -N < k + 1 := by exact_mod_cast h8
      exact abs_le.2 ⟨by omega, by omega⟩
    · rcases le_abs.1 h5 with h6 | h6
      · have h7 : (N : ℝ) < k + 1 := by linarith
        have h7' : N < k + 1 := by exact_mod_cast h7
        exact le_abs.2 (Or.inl (by omega))
      · have h7 : (k : ℝ) < -N := by linarith
        have h7' : k < -N := by exact_mod_cast h7
        exact le_abs.2 (Or.inr (by omega))
theorem exists_mem_cell (x : ι → ℝ) : ∃ c : ι → ℤ, x ∈ cell c ∧
    ∀ i, ∀ N : ℤ, (|x i| ≤ 2 * (N : ℝ) → |c i| ≤ 2 * N) ∧ (2 * (N : ℝ) ≤ |x i| → 2 * N ≤ |c i|) := by
  choose c h1 h2 using fun i => exists_int_cell (x i)
  exact ⟨c, h1, h2⟩
theorem exists_face_of_mem_rim {c : ι → ℤ} {x : ι → ℝ} (hx : x ∈ rim c) :
    ∃ d, Face d c ∧ d ≠ c ∧ x ∈ cell d := by
  classical
  obtain ⟨hx, i, ho, hi⟩ := hx
  obtain ⟨e, he, hxe⟩ : ∃ e : ℤ, |e| = 1 ∧ x i = ((c i + e : ℤ) : ℝ) := by
    rcases abs_cases (x i - c i) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, abs_one, by push_cast; linarith⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by push_cast; linarith⟩
  refine ⟨Function.update c i (c i + e), fun j => ?_, fun h => ?_, fun j => ?_⟩
  · by_cases hj : j = i
    · right
      rw [hj, Function.update_self, add_sub_cancel_left]
      exact ⟨ho, he⟩
    · left
      exact Function.update_of_ne hj _ _
  · have h1 := congrFun h i
    rw [Function.update_self] at h1
    have h2 : e = 0 := by omega
    rw [h2, abs_zero] at he
    exact zero_ne_one he
  · by_cases hj : j = i
    · rw [hj, Function.update_self, hxe, sub_self, abs_zero]
      exact width_nonneg _
    · rw [Function.update_of_ne hj]
      exact hx j
theorem mem_rim_of_mem_cell {c d : ι → ℤ} {x : ι → ℝ} (hx : x ∈ cell c) (hd : x ∈ cell d)
    (h : ¬ Face c d) : x ∈ rim c := by
  refine ⟨hx, by_contra fun hne => h fun i => ?_⟩
  have h2 := hd i
  by_cases hc : Odd (c i)
  · have h1 : |x i - c i| < 1 := by
      refine lt_of_le_of_ne ?_ fun h1 => hne ⟨i, hc, h1⟩
      have h1 := hx i
      rwa [width_odd hc] at h1
    by_cases hd' : Odd (d i)
    · left
      rw [width_odd hd'] at h2
      have a1 := abs_lt.1 h1
      have a2 := abs_le.1 h2
      have h3 : |(c i : ℝ) - (d i : ℝ)| < 2 :=
        abs_lt.2 ⟨by linarith [a1.1, a1.2, a2.1, a2.2], by linarith [a1.1, a1.2, a2.1, a2.2]⟩
      have h4 : |c i - d i| < 2 := by exact_mod_cast h3
      have h5 := abs_lt.1 h4
      obtain ⟨k, hk⟩ := hc
      obtain ⟨l, hl⟩ := hd'
      omega
    · exfalso
      rw [eq_of_mem_cell hd hd'] at h1
      have h4 : |d i - c i| < 1 := by exact_mod_cast h1
      have h5 := abs_lt.1 h4
      have h6 : d i = c i := by omega
      rw [h6] at hd'
      exact hd' hc
  · rw [eq_of_mem_cell hx hc] at h2
    by_cases hd' : Odd (d i)
    · right
      rw [width_odd hd'] at h2
      have h4 : |c i - d i| ≤ 1 := by exact_mod_cast h2
      have h5 := abs_le.1 h4
      have h6 : c i ≠ d i := fun h => hc (by rw [h]; exact hd')
      refine ⟨hd', ?_⟩
      rcases abs_cases (c i - d i) with ⟨h7, _⟩ | ⟨h7, _⟩ <;> omega
    · left
      rw [width_even hd'] at h2
      have h3 : (c i : ℝ) = (d i : ℝ) := sub_eq_zero.1 (abs_nonpos_iff.1 h2)
      exact_mod_cast h3
def cellDim [Fintype ι] (c : ι → ℤ) : ℕ := (Finset.univ.filter fun i => Odd (c i)).card
theorem Face.cellDim_lt [Fintype ι] {d c : ι → ℤ} (h : Face d c) (hne : d ≠ c) :
    cellDim d < cellDim c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hsub : (Finset.univ.filter fun i => Odd (d i)) ⊆ Finset.univ.filter fun i => Odd (c i) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases h j with h' | ⟨ho, _⟩
    · rwa [h'] at hj'
    · exact ho
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, ?_, fun hd => ?_⟩)
  · rcases h i with h' | ⟨ho, _⟩
    · exact absurd h' hi
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ho⟩
  · rcases h i with h' | ⟨ho, h'⟩
    · exact hi h'
    · exact not_odd_of_face ho h' (Finset.mem_filter.1 hd).2
end Cells
section Extension
variable {X : Type*} [TopologicalSpace X] {ι : Type} [Fintype ι]
theorem exists_extension_cell {s : Set X} (hs : WeaklyContractible s) (c : ι → ℤ)
    (f : (ι → ℝ) → X) (hf : ContinuousOn f (rim c)) (hfs : MapsTo f (rim c) s) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (cell c) ∧ MapsTo g (cell c) s ∧ EqOn g f (rim c) := by
  classical
  let e : ({i // Odd (c i)} → ℝ) → (ι → ℝ) :=
    fun u i => if h : Odd (c i) then (c i : ℝ) + u ⟨i, h⟩ else (c i : ℝ)
  let q : (ι → ℝ) → ({i // Odd (c i)} → ℝ) := fun x k => x k.1 - (c k.1 : ℝ)
  have e_odd : ∀ u i, ∀ h : Odd (c i), e u i = (c i : ℝ) + u ⟨i, h⟩ := fun u i h => dif_pos h
  have e_even : ∀ u i, ¬ Odd (c i) → e u i = (c i : ℝ) := fun u i h => dif_neg h
  have he : Continuous e := by
    refine continuous_pi fun i => ?_
    by_cases h : Odd (c i)
    · have h1 : (fun u => e u i) = fun u => (c i : ℝ) + u ⟨i, h⟩ := funext fun u => e_odd u i h
      rw [h1]
      exact continuous_const.add (continuous_apply _)
    · have h1 : (fun u => e u i) = fun _ => (c i : ℝ) := funext fun u => e_even u i h
      rw [h1]
      exact continuous_const
  have hq : Continuous q := continuous_pi fun k => (continuous_apply k.1).sub continuous_const
  have hsph : MapsTo e (sphere 0 1) (rim c) := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hu2 := (norm_le_iff_abs zero_le_one).1 hu1.le
    obtain ⟨k, hk⟩ := (le_norm_iff_abs one_pos).1 hu1.ge
    refine ⟨fun i => ?_, k.1, k.2, ?_⟩
    · by_cases h : Odd (c i)
      · rw [e_odd u i h, width_odd h, add_sub_cancel_left]
        exact hu2 _
      · rw [e_even u i h, width_even h, sub_self, abs_zero]
    · rw [e_odd u k.1 k.2, add_sub_cancel_left]
      exact le_antisymm (hu2 _) hk
  have hball : MapsTo q (cell c) (closedBall 0 1) := by
    intro x hx
    refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun k => ?_)
    have h1 := hx k.1
    rwa [width_odd k.2] at h1
  have hrim : MapsTo q (rim c) (sphere 0 1) := by
    intro x hx
    refine mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hball hx.1)) ?_)
    obtain ⟨i, ho, hi⟩ := hx.2
    exact (le_norm_iff_abs one_pos).2 ⟨⟨i, ho⟩, hi.ge⟩
  have heq : ∀ x ∈ cell c, e (q x) = x := by
    intro x hx
    funext i
    by_cases h : Odd (c i)
    · rw [e_odd _ i h]
      exact add_sub_cancel _ _
    · rw [e_even _ i h, eq_of_mem_cell hx h]
  obtain ⟨g, hg, hgs, hgf⟩ := hs.2 {i // Odd (c i)} (f ∘ e) (hf.comp he.continuousOn hsph)
    fun u hu => hfs (hsph hu)
  refine ⟨g ∘ q, hg.comp hq.continuousOn hball, fun x hx => hgs (hball hx), fun x hx => ?_⟩
  have h1 : g (q x) = f (e (q x)) := hgf (hrim hx)
  rw [heq x hx.1] at h1
  exact h1
theorem exists_carried (Y : (ι → ℤ) → Set X) (hY : ∀ c d, Face d c → Y d ⊆ Y c)
    (K : Finset (ι → ℤ)) (hK : ∀ c ∈ K, ∀ d, Face d c → d ∈ K)
    (hW : ∀ c ∈ K, WeaklyContractible (Y c)) (n : ℕ) :
    ∀ (L : Finset (ι → ℤ)) (f : (ι → ℝ) → X), (K \ L).card = n → L ⊆ K →
      (∀ c ∈ L, ∀ d, Face d c → d ∈ L) → ContinuousOn f (⋃ c ∈ L, cell c) →
      (∀ c ∈ L, MapsTo f (cell c) (Y c)) →
      ∃ g : (ι → ℝ) → X, ContinuousOn g (⋃ c ∈ K, cell c) ∧ (∀ c ∈ K, MapsTo g (cell c) (Y c)) ∧
        EqOn g f (⋃ c ∈ L, cell c) := by
  classical
  induction n with
  | zero =>
    intro L f hn hLK _ hf hfY
    have h : L = K := Finset.Subset.antisymm hLK
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    rw [h] at hf hfY
    exact ⟨f, hf, hfY, fun _ _ => rfl⟩
  | succ n ih =>
    intro L f hn hLK hL hf hfY
    have hne : (K \ L).Nonempty := by
      rw [← Finset.card_pos]
      omega
    obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (K \ L) cellDim hne
    have hc' := Finset.mem_sdiff.1 hc
    have hfaces : ∀ d, Face d c → d ≠ c → d ∈ L := fun d hd hdc => by_contra fun hdL =>
      absurd (hmin d (Finset.mem_sdiff.2 ⟨hK c hc'.1 d hd, hdL⟩)) (not_le.2 (hd.cellDim_lt hdc))
    have hrim : rim c ⊆ ⋃ d ∈ L, cell d := by
      intro x hx
      obtain ⟨d, hd, hdc, hxd⟩ := exists_face_of_mem_rim hx
      exact mem_iUnion₂.2 ⟨d, hfaces d hd hdc, hxd⟩
    have hrimY : MapsTo f (rim c) (Y c) := by
      intro x hx
      obtain ⟨d, hd, hdc, hxd⟩ := exists_face_of_mem_rim hx
      exact hY c d hd (hfY d (hfaces d hd hdc) hxd)
    obtain ⟨g, hg, hgY, hgf⟩ :=
      exists_extension_cell (hW c hc'.1) c f (hf.mono hrim) hrimY
    let f' : (ι → ℝ) → X := fun x => if x ∈ cell c then g x else f x
    have h1 : EqOn f' g (cell c) := fun x hx => if_pos hx
    have h2 : EqOn f' f (⋃ d ∈ L, cell d) := by
      intro x hx
      by_cases hxc : x ∈ cell c
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
        rw [h1 hxc]
        exact hgf (mem_rim_of_mem_cell hxc hxd fun h => hc'.2 (hL d hd c h))
      · exact if_neg hxc
    have hcard : (K \ insert c L).card = n := by
      have h := Finset.card_erase_of_mem hc
      rw [Finset.sdiff_insert]
      omega
    have hsub : insert c L ⊆ K := Finset.insert_subset hc'.1 hLK
    have hclosed : ∀ a ∈ insert c L, ∀ d, Face d a → d ∈ insert c L := by
      intro a ha d hd
      rcases Finset.mem_insert.1 ha with hac | ha
      · rw [hac] at hd
        by_cases h : d = c
        · rw [h]
          exact Finset.mem_insert_self c L
        · exact Finset.mem_insert_of_mem (hfaces d hd h)
      · exact Finset.mem_insert_of_mem (hL a ha d hd)
    have hcont : ContinuousOn f' (⋃ d ∈ insert c L, cell d) := by
      rw [Finset.set_biUnion_insert]
      exact (hg.congr h1).union_of_isClosed (hf.congr h2) (isClosed_cell c)
        (isClosed_biUnion_finset fun d _ => isClosed_cell d)
    have hcarry : ∀ d ∈ insert c L, MapsTo f' (cell d) (Y d) := by
      intro d hd x hx
      rcases Finset.mem_insert.1 hd with hdc | hd
      · rw [hdc] at hx ⊢
        rw [h1 hx]
        exact hgY hx
      · rw [h2 (mem_iUnion₂.2 ⟨d, hd, hx⟩)]
        exact hfY d hd hx
    obtain ⟨k, hk, hkY, hkf⟩ := ih (insert c L) f' hcard hsub hclosed hcont hcarry
    refine ⟨k, hk, hkY, fun x hx => ?_⟩
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hx
    exact (hkf (mem_iUnion₂.2 ⟨d, Finset.mem_insert_of_mem hd, hxd⟩)).trans (h2 hx)
end Extension
section Union
variable {X : Type*} [TopologicalSpace X]
noncomputable def annulusCells (ι : Type) [Fintype ι] (M : ℤ) : Finset (ι → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : ι => Finset.Icc (-(4 * M)) (4 * M)).filter fun c => ∃ i, 2 * M ≤ |c i|
variable {ι : Type} [Fintype ι]
theorem mem_annulusCells {M : ℤ} {c : ι → ℤ} :
    c ∈ annulusCells ι M ↔ (∀ i, |c i| ≤ 2 * (2 * M)) ∧ ∃ i, 2 * M ≤ |c i| := by
  classical
  unfold annulusCells
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
theorem annulusCells_face {M : ℤ} {c : ι → ℤ} (hc : c ∈ annulusCells ι M) {d : ι → ℤ}
    (hd : Face d c) : d ∈ annulusCells ι M := by
  obtain ⟨h1, i, hi⟩ := mem_annulusCells.1 hc
  exact mem_annulusCells.2 ⟨fun j => hd.abs_le (h1 j), i, hd.le_abs hi⟩
theorem norm_of_mem_annulusCells {M : ℤ} (hM : 0 < (M : ℝ)) {c : ι → ℤ}
    (hc : c ∈ annulusCells ι M) {x : ι → ℝ} (hx : x ∈ cell c) :
    2 * (M : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * (M : ℝ) := by
  obtain ⟨h1, i, hi⟩ := mem_annulusCells.1 hc
  refine ⟨(le_norm_iff_abs (by linarith)).2 ⟨i, le_abs_of_mem_cell hx hi⟩,
    (norm_le_iff_abs (by linarith)).2 fun j => ?_⟩
  have h2 := abs_le_of_mem_cell hx (h1 j)
  push_cast at h2
  linarith
noncomputable def annulusRim (ι : Type) [Fintype ι] (M : ℤ) : Finset (ι → ℤ) := by
  classical
  exact (annulusCells ι M).filter fun c => (∃ i, 2 * (2 * M) ≤ |c i|) ∨ ∀ i, |c i| ≤ 2 * M
theorem mem_annulusRim {M : ℤ} {c : ι → ℤ} : c ∈ annulusRim ι M ↔
    c ∈ annulusCells ι M ∧ ((∃ i, 2 * (2 * M) ≤ |c i|) ∨ ∀ i, |c i| ≤ 2 * M) := by
  classical
  unfold annulusRim
  exact Finset.mem_filter
theorem annulusRim_face {M : ℤ} {c : ι → ℤ} (hc : c ∈ annulusRim ι M) {d : ι → ℤ}
    (hd : Face d c) : d ∈ annulusRim ι M := by
  obtain ⟨h1, h2⟩ := mem_annulusRim.1 hc
  refine mem_annulusRim.2 ⟨annulusCells_face h1 hd, ?_⟩
  rcases h2 with ⟨i, hi⟩ | h2
  · exact Or.inl ⟨i, hd.le_abs hi⟩
  · exact Or.inr fun i => hd.abs_le (h2 i)
theorem norm_of_mem_annulusRim {M : ℤ} (hM : 0 < (M : ℝ)) {c : ι → ℤ}
    (hc : c ∈ annulusRim ι M) {x : ι → ℝ} (hx : x ∈ cell c) :
    ‖x‖ = 4 * (M : ℝ) ∨ ‖x‖ = 2 * (M : ℝ) := by
  obtain ⟨h1, h2⟩ := mem_annulusRim.1 hc
  have h3 := norm_of_mem_annulusCells hM h1 hx
  rcases h2 with ⟨i, hi⟩ | h2
  · left
    refine le_antisymm h3.2 ((le_norm_iff_abs (by linarith)).2 ⟨i, ?_⟩)
    have h4 := le_abs_of_mem_cell hx hi
    push_cast at h4
    linarith
  · right
    exact le_antisymm ((norm_le_iff_abs (by linarith)).2 fun i => abs_le_of_mem_cell hx (h2 i)) h3.1
theorem exists_annulusCell {M : ℤ} (hM : 0 < (M : ℝ)) {x : ι → ℝ} (h1 : 2 * (M : ℝ) ≤ ‖x‖)
    (h2 : ‖x‖ ≤ 4 * (M : ℝ)) : ∃ c ∈ annulusCells ι M, x ∈ cell c ∧
      ((‖x‖ = 4 * (M : ℝ) ∨ ‖x‖ = 2 * (M : ℝ)) → c ∈ annulusRim ι M) := by
  obtain ⟨c, hc, hN⟩ := exists_mem_cell x
  have hK : c ∈ annulusCells ι M := by
    obtain ⟨i, hi⟩ := (le_norm_iff_abs (by linarith)).1 h1
    refine mem_annulusCells.2 ⟨fun j => (hN j (2 * M)).1 ?_, i, (hN i M).2 hi⟩
    have h3 := (norm_le_iff_abs (by linarith)).1 h2 j
    push_cast
    linarith
  refine ⟨c, hK, hc, fun h => mem_annulusRim.2 ⟨hK, ?_⟩⟩
  rcases h with h | h
  · left
    obtain ⟨i, hi⟩ := (le_norm_iff_abs (by linarith)).1 h.ge
    refine ⟨i, (hN i (2 * M)).2 ?_⟩
    push_cast
    linarith
  · right
    exact fun i => (hN i M).1 ((norm_le_iff_abs (by linarith)).1 h.le i)
theorem exists_fine_grid {α : Type*} (O : α → Set X) (hO : ∀ a, IsOpen (O a)) (f : (ι → ℝ) → X)
    (hf : ContinuousOn f (sphere 0 1)) (hfs : MapsTo f (sphere 0 1) (⋃ a, O a)) :
    ∃ (M : ℤ) (F : (ι → ℝ) → X), 0 < (M : ℝ) ∧
      ContinuousOn F {x | 2 * (M : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * (M : ℝ)} ∧
      (∀ d ∈ annulusCells ι M, ∃ a, MapsTo F (cell d) (O a)) ∧
      ∀ z ∈ sphere (0 : ι → ℝ) 1, F ((4 * (M : ℝ)) • z) = f z := by
  have hpos : ∀ z ∈ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, 0 < ‖z‖ := fun z hz =>
    lt_of_lt_of_le (by norm_num) hz.1
  have hunit : MapsTo (fun z : ι → ℝ => ‖z‖⁻¹ • z) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
      (sphere 0 1) := by
    intro z hz
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos z hz).ne']
  have hcomp : IsCompact {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    refine (isCompact_closedBall (0 : ι → ℝ) 1).of_isClosed_subset ?_
      fun z hz => mem_closedBall_zero_iff.2 hz.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hsmul : ContinuousOn (fun z : ι → ℝ => ‖z‖⁻¹ • z) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (continuous_norm.continuousOn.inv₀ fun z hz => (hpos z hz).ne').smul continuousOn_id
  have hG : ContinuousOn (fun z : ι → ℝ => f (‖z‖⁻¹ • z)) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    hf.comp hsmul hunit
  choose V hVo hV using fun a => continuousOn_iff'.1 hG (O a) (hO a)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hcomp hVo (by
    intro z hz
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hfs (hunit hz))
    have h1 : z ∈ (fun z : ι → ℝ => f (‖z‖⁻¹ • z)) ⁻¹' O a ∩ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      ⟨ha, hz⟩
    rw [hV a] at h1
    exact mem_iUnion.2 ⟨a, h1.1⟩)
  obtain ⟨M, hM⟩ := exists_int_gt (1 / δ)
  have hM0 : 0 < (M : ℝ) := lt_trans (by positivity) hM
  have hR : 0 < 4 * (M : ℝ) := by linarith
  have hRδ : (4 * (M : ℝ))⁻¹ < δ := by
    rw [inv_lt_comm₀ hR hδ, ← one_div]
    linarith
  have hnorm : ∀ x : ι → ℝ, ‖(4 * (M : ℝ))⁻¹ • x‖ = ‖x‖ / (4 * (M : ℝ)) := by
    intro x
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
  have hRA : MapsTo (fun x : ι → ℝ => (4 * (M : ℝ))⁻¹ • x)
      {x | 2 * (M : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * (M : ℝ)} {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro x hx
    have h1 : 1 / 2 ≤ ‖(4 * (M : ℝ))⁻¹ • x‖ := by
      rw [hnorm, le_div_iff₀ hR]
      linarith [hx.1]
    have h2 : ‖(4 * (M : ℝ))⁻¹ • x‖ ≤ 1 := by
      rw [hnorm, div_le_one hR]
      exact hx.2
    exact ⟨h1, h2⟩
  refine ⟨M, fun x => f (‖(4 * (M : ℝ))⁻¹ • x‖⁻¹ • ((4 * (M : ℝ))⁻¹ • x)), hM0,
    hG.comp (continuous_const_smul _).continuousOn hRA, fun d hd => ?_, fun z hz => ?_⟩
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ℝ, ∀ i, x₀ i = d i := ⟨fun i => d i, fun _ => rfl⟩
    have hx₀d : x₀ ∈ cell d := by
      intro i
      rw [hx₀, sub_self, abs_zero]
      exact width_nonneg _
    obtain ⟨a, ha⟩ := hball _ (hRA (norm_of_mem_annulusCells hM0 hd hx₀d))
    have ha' : ball ((4 * (M : ℝ))⁻¹ • x₀) δ ⊆ V a := ha
    refine ⟨a, fun y hy => ?_⟩
    have hyA := hRA (norm_of_mem_annulusCells hM0 hd hy)
    have hyV : (4 * (M : ℝ))⁻¹ • y ∈ V a := by
      refine ha' ?_
      have h1 : ‖y - x₀‖ ≤ 1 := (norm_le_iff_abs zero_le_one).2 fun i => by
        rw [Pi.sub_apply, hx₀]
        exact (hy i).trans (width_le_one _)
      rw [mem_ball, dist_eq_norm, ← smul_sub, hnorm, div_eq_inv_mul]
      calc (4 * (M : ℝ))⁻¹ * ‖y - x₀‖ ≤ (4 * (M : ℝ))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hR.le)
        _ < δ := by rwa [mul_one]
    have h2 : (4 * (M : ℝ))⁻¹ • y ∈
        (fun z : ι → ℝ => f (‖z‖⁻¹ • z)) ⁻¹' O a ∩ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      rw [hV a]
      exact ⟨hyV, hyA⟩
    exact h2.1
  · have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h1 : (4 * (M : ℝ))⁻¹ • ((4 * (M : ℝ)) • z) = z := inv_smul_smul₀ hR.ne' z
    show f (‖(4 * (M : ℝ))⁻¹ • ((4 * (M : ℝ)) • z)‖⁻¹ •
      ((4 * (M : ℝ))⁻¹ • ((4 * (M : ℝ)) • z))) = f z
    rw [h1, hz1, inv_one, one_smul]
theorem WeaklyContractible.iUnion {α : Type*} [Nonempty α] (O : α → Set X)
    (hO : ∀ a, IsOpen (O a))
    (h : ∀ t : Finset α, t.Nonempty → WeaklyContractible (⋂ a ∈ t, O a)) :
    WeaklyContractible (⋃ a, O a) := by
  classical
  have a₀ : α := Classical.arbitrary α
  refine ⟨?_, fun ι _ f hf hfs => ?_⟩
  · obtain ⟨x, hx⟩ := (h {a₀} (Finset.singleton_nonempty a₀)).1
    exact ⟨x, mem_iUnion.2 ⟨a₀, mem_iInter₂.1 hx a₀ (Finset.mem_singleton_self a₀)⟩⟩
  obtain ⟨M, F, hM, hFc, hF, hFf⟩ := exists_fine_grid O hO f hf hfs
  choose! a ha using hF
  let T : (ι → ℤ) → Finset α := fun c => ((annulusCells ι M).filter fun d => Face c d).image a
  have hT : ∀ c d, d ∈ annulusCells ι M → Face c d → a d ∈ T c := fun c d hd hcd =>
    Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨hd, hcd⟩)
  have hT' : ∀ c, ∀ b ∈ T c, ∃ d ∈ annulusCells ι M, Face c d ∧ a d = b := by
    intro c b hb
    obtain ⟨d, hd, hdb⟩ := Finset.mem_image.1 hb
    exact ⟨d, (Finset.mem_filter.1 hd).1, (Finset.mem_filter.1 hd).2, hdb⟩
  have hY : ∀ c d, Face d c → (⋂ b ∈ T d, O b) ⊆ ⋂ b ∈ T c, O b := by
    intro c d hd x hx
    refine mem_iInter₂.2 fun b hb => ?_
    obtain ⟨e, he, hce, rfl⟩ := hT' c b hb
    exact mem_iInter₂.1 hx _ (hT d e he (hd.trans hce))
  obtain ⟨p, hp⟩ := (h (insert a₀ ((annulusCells ι M).image a)) (Finset.insert_nonempty _ _)).1
  have hpO : ∀ d ∈ annulusCells ι M, p ∈ O (a d) := fun d hd =>
    mem_iInter₂.1 hp (a d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a hd))
  have hpU : p ∈ ⋃ b, O b :=
    mem_iUnion.2 ⟨a₀, mem_iInter₂.1 hp a₀ (Finset.mem_insert_self _ _)⟩
  let f₀ : (ι → ℝ) → X := fun x => if ‖x‖ ≤ 3 * (M : ℝ) then p else F x
  have hf₀in : ∀ x : ι → ℝ, ‖x‖ = 2 * (M : ℝ) → f₀ x = p := fun x hx => if_pos (by linarith)
  have hf₀out : ∀ x : ι → ℝ, ‖x‖ = 4 * (M : ℝ) → f₀ x = F x := fun x hx => if_neg (by linarith)
  have hcont : ContinuousOn f₀ (⋃ c ∈ annulusRim ι M, cell c) := by
    have h1 : ContinuousOn f₀ (sphere (0 : ι → ℝ) (4 * (M : ℝ))) := by
      refine ContinuousOn.congr (hFc.mono ?_) fun x hx => hf₀out x (mem_sphere_zero_iff_norm.1 hx)
      intro x hx
      have hx' := mem_sphere_zero_iff_norm.1 hx
      have h3 : 2 * (M : ℝ) ≤ ‖x‖ := by linarith
      exact ⟨h3, hx'.le⟩
    have h2 : ContinuousOn f₀ (sphere (0 : ι → ℝ) (2 * (M : ℝ))) :=
      continuousOn_const.congr fun x hx => hf₀in x (mem_sphere_zero_iff_norm.1 hx)
    refine (h1.union_of_isClosed h2 isClosed_sphere isClosed_sphere).mono fun x hx => ?_
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    rcases norm_of_mem_annulusRim hM hc hxc with h3 | h3
    · exact Or.inl (mem_sphere_zero_iff_norm.2 h3)
    · exact Or.inr (mem_sphere_zero_iff_norm.2 h3)
  have hcarry : ∀ c ∈ annulusRim ι M, MapsTo f₀ (cell c) (⋂ b ∈ T c, O b) := by
    intro c hc x hx
    refine mem_iInter₂.2 fun b hb => ?_
    obtain ⟨d, hd, hcd, rfl⟩ := hT' c b hb
    rcases norm_of_mem_annulusRim hM hc hx with h3 | h3
    · rw [hf₀out x h3]
      exact ha d hd (hcd.cell_subset hx)
    · rw [hf₀in x h3]
      exact hpO d hd
  obtain ⟨g, hg, hgY, hgf⟩ := exists_carried (fun c => ⋂ b ∈ T c, O b) hY (annulusCells ι M)
    (fun c hc d hd => annulusCells_face hc hd)
    (fun c hc => h (T c) ⟨a c, hT c c hc (Face.refl c)⟩) _ (annulusRim ι M) f₀ rfl
    (fun c hc => (mem_annulusRim.1 hc).1) (fun c hc d hd => annulusRim_face hc hd) hcont hcarry
  have hscale : ∀ z : ι → ℝ, ‖(4 * (M : ℝ)) • z‖ = 4 * (M : ℝ) * ‖z‖ := by
    intro z
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hcell : ∀ z : ι → ℝ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 → ∃ c ∈ annulusCells ι M,
      (4 * (M : ℝ)) • z ∈ cell c ∧ ((‖z‖ = 1 ∨ ‖z‖ = 1 / 2) → c ∈ annulusRim ι M) := by
    intro z h1 h2
    obtain ⟨c, hc, hzc, hrim⟩ := exists_annulusCell (x := (4 * (M : ℝ)) • z) hM
      (by rw [hscale]; nlinarith) (by rw [hscale]; nlinarith)
    refine ⟨c, hc, hzc, fun h3 => hrim ?_⟩
    rw [hscale]
    rcases h3 with h3 | h3
    · left
      rw [h3, mul_one]
    · right
      rw [h3]
      ring
  let k : (ι → ℝ) → X := fun z => if 1 / 2 ≤ ‖z‖ then g ((4 * (M : ℝ)) • z) else p
  have hkout : EqOn k (fun z => g ((4 * (M : ℝ)) • z)) {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    fun z hz => if_pos hz.1
  have hkin : EqOn k (fun _ => p) (closedBall 0 (1 / 2)) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    by_cases h1 : 1 / 2 ≤ ‖z‖
    · have h2 : ‖z‖ = 1 / 2 := le_antisymm hz' h1
      have h3 : k z = g ((4 * (M : ℝ)) • z) := if_pos h1
      obtain ⟨c, _, hzc, hrim⟩ := hcell z h1 (by linarith)
      rw [h3, hgf (mem_iUnion₂.2 ⟨c, hrim (Or.inr h2), hzc⟩)]
      refine hf₀in _ ?_
      rw [hscale, h2]
      ring
    · exact if_neg h1
  refine ⟨k, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn k {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      refine ContinuousOn.congr ?_ hkout
      refine hg.comp (continuous_const_smul _).continuousOn fun z hz => ?_
      obtain ⟨c, hc, hzc, _⟩ := hcell z hz.1 hz.2
      exact mem_iUnion₂.2 ⟨c, hc, hzc⟩
    have h2 : ContinuousOn k (closedBall 0 (1 / 2)) := continuousOn_const.congr hkin
    have h3 : IsClosed {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine (h1.union_of_isClosed h2 h3 isClosed_closedBall).mono fun z hz => ?_
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total (1 / 2) ‖z‖ with h4 | h4
    · exact Or.inl ⟨h4, hz'⟩
    · exact Or.inr (mem_closedBall_zero_iff.2 h4)
  · have hz' := mem_closedBall_zero_iff.1 hz
    by_cases h1 : 1 / 2 ≤ ‖z‖
    · obtain ⟨c, hc, hzc, _⟩ := hcell z h1 hz'
      have h3 : k z = g ((4 * (M : ℝ)) • z) := if_pos h1
      rw [h3]
      exact mem_iUnion.2 ⟨a c, mem_iInter₂.1 (hgY c hc hzc) _ (hT c c hc (Face.refl c))⟩
    · have h3 : k z = p := if_neg h1
      rw [h3]
      exact hpU
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    have h1 : 1 / 2 ≤ ‖z‖ := by rw [hz']; norm_num
    have h3 : k z = g ((4 * (M : ℝ)) • z) := if_pos h1
    obtain ⟨c, _, hzc, hrim⟩ := hcell z h1 hz'.le
    rw [h3, hgf (mem_iUnion₂.2 ⟨c, hrim (Or.inl hz'), hzc⟩),
      hf₀out ((4 * (M : ℝ)) • z) (by rw [hscale, hz', mul_one])]
    exact hFf z hz
theorem WeaklyContractible.union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (h1 : WeaklyContractible A) (h2 : WeaklyContractible B) (h3 : WeaklyContractible (A ∩ B)) :
    WeaklyContractible (A ∪ B) := by
  have h : ∀ t : Finset Bool, t.Nonempty →
      WeaklyContractible (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) := by
    intro t ht
    by_cases ha : true ∈ t <;> by_cases hb : false ∈ t
    · have e : (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) = A ∩ B := by
        ext x
        rw [mem_iInter₂]
        refine ⟨fun hx => ⟨hx true ha, hx false hb⟩, fun hx b _ => ?_⟩
        cases b
        · exact hx.2
        · exact hx.1
      rw [e]
      exact h3
    · have e : (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) = A := by
        ext x
        rw [mem_iInter₂]
        refine ⟨fun hx => hx true ha, fun hx b hbt => ?_⟩
        cases b
        · exact absurd hbt hb
        · exact hx
      rw [e]
      exact h1
    · have e : (⋂ b ∈ t, (fun b : Bool => bif b then A else B) b) = B := by
        ext x
        rw [mem_iInter₂]
        refine ⟨fun hx => hx false hb, fun hx b hbt => ?_⟩
        cases b
        · exact hx
        · exact absurd hbt ha
      rw [e]
      exact h2
    · obtain ⟨b, hbt⟩ := ht
      cases b
      · exact absurd hbt hb
      · exact absurd hbt ha
  have h4 := WeaklyContractible.iUnion (fun b : Bool => bif b then A else B)
    (fun b => by cases b; exacts [hB, hA]) h
  have e : (⋃ b, (fun b : Bool => bif b then A else B) b) = A ∪ B := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx | hx)
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
  rwa [e] at h4
end Union
section Transfer
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
theorem WeaklyContractible.of_homotopy {s : Set X} {t : Set Y} (ht : WeaklyContractible t)
    (φ : X → Y) (ψ : Y → X) (hφ : ContinuousOn φ s) (hφt : MapsTo φ s t) (hψ : ContinuousOn ψ t)
    (hψs : MapsTo ψ t s) (H : ℝ × X → X) (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ s))
    (hHs : MapsTo H (Icc (0 : ℝ) 1 ×ˢ s) s) (H0 : ∀ x ∈ s, H (0, x) = x)
    (H1 : ∀ x ∈ s, H (1, x) = ψ (φ x)) : WeaklyContractible s := by
  classical
  refine ⟨(ht.1.image ψ).mono (image_subset_iff.2 hψs), fun ι _ f hf hfs => ?_⟩
  obtain ⟨g, hg, hgt, hgf⟩ := ht.2 ι (φ ∘ f) (hφ.comp hf hfs) fun z hz => hφt (hfs hz)
  let k : (ι → ℝ) → X := fun z =>
    if ‖z‖ ≤ 1 / 2 then ψ (g ((2 : ℝ) • z)) else H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z))
  have hin : ∀ z ∈ closedBall (0 : ι → ℝ) (1 / 2), (2 : ℝ) • z ∈ closedBall (0 : ι → ℝ) 1 := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.1 hz
    refine mem_closedBall_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  have hpos : ∀ z ∈ {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}, 0 < ‖z‖ := fun z hz =>
    lt_of_lt_of_le (by norm_num) hz.1
  have hunit : MapsTo (fun z : ι → ℝ => ‖z‖⁻¹ • z) {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
      (sphere 0 1) := by
    intro z hz
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos z hz).ne']
  have hmem : MapsTo (fun z : ι → ℝ => (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z)))
      {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (Icc 0 1 ×ˢ s) := by
    intro z hz
    have h1 : 0 ≤ 2 - 2 * ‖z‖ := by linarith [hz.2]
    have h2 : 2 - 2 * ‖z‖ ≤ 1 := by linarith [hz.1]
    exact ⟨⟨h1, h2⟩, hfs (hunit hz)⟩
  have hkout : EqOn k (fun z => H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z)))
      {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
    intro z hz
    by_cases h1 : ‖z‖ ≤ 1 / 2
    · have h2 : ‖z‖ = 1 / 2 := le_antisymm h1 hz.1
      have h3 : k z = ψ (g ((2 : ℝ) • z)) := if_pos h1
      have h4 : ‖z‖⁻¹ • z = (2 : ℝ) • z := by
        rw [h2]
        norm_num
      have h5 : (2 : ℝ) • z ∈ sphere (0 : ι → ℝ) 1 := by
        rw [← h4]
        exact hunit hz
      have h6 : 2 - 2 * ‖z‖ = 1 := by
        rw [h2]
        norm_num
      show k z = H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z))
      have h7 : g ((2 : ℝ) • z) = φ (f ((2 : ℝ) • z)) := hgf h5
      rw [h3, h4, h6, H1 _ (hfs h5), h7]
    · exact if_neg h1
  refine ⟨k, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ContinuousOn k (closedBall 0 (1 / 2)) := by
      refine ContinuousOn.congr (hψ.comp (hg.comp (continuous_const_smul (2 : ℝ)).continuousOn hin)
        fun z hz => hgt (hin z hz)) fun z hz => ?_
      exact if_pos (mem_closedBall_zero_iff.1 hz)
    have h2 : ContinuousOn k {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
      refine ContinuousOn.congr (hH.comp (ContinuousOn.prodMk ?_ ?_) hmem) hkout
      · exact (continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn
      · exact hf.comp ((continuous_norm.continuousOn.inv₀ fun z hz => (hpos z hz).ne').smul
          continuousOn_id) hunit
    have h3 : IsClosed {z : ι → ℝ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine (h1.union_of_isClosed h2 isClosed_closedBall h3).mono fun z hz => ?_
    have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total ‖z‖ (1 / 2) with h4 | h4
    · exact Or.inl (mem_closedBall_zero_iff.2 h4)
    · exact Or.inr ⟨h4, hz'⟩
  · have hz' := mem_closedBall_zero_iff.1 hz
    rcases le_total ‖z‖ (1 / 2) with h4 | h4
    · have h3 : k z = ψ (g ((2 : ℝ) • z)) := if_pos h4
      rw [h3]
      exact hψs (hgt (hin z (mem_closedBall_zero_iff.2 h4)))
    · rw [hkout ⟨h4, hz'⟩]
      exact hHs (hmem ⟨h4, hz'⟩)
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    have h4 : 1 / 2 ≤ ‖z‖ := by rw [hz']; norm_num
    rw [hkout ⟨h4, hz'.le⟩]
    show H (2 - 2 * ‖z‖, f (‖z‖⁻¹ • z)) = f z
    have h5 : (2 : ℝ) - 2 * 1 = 0 := by norm_num
    rw [hz', inv_one, one_smul, h5]
    exact H0 _ (hfs hz)
theorem WeaklyContractible.image {s : Set X} (hs : WeaklyContractible s) {e : X → Y}
    (he : IsInducing e) : WeaklyContractible (e '' s) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hs.1
  refine ⟨hs.1.image e, fun ι _ f hf hfs => ?_⟩
  have h1 : ∀ z : ι → ℝ, ∃ x ∈ s, z ∈ sphere (0 : ι → ℝ) 1 → e x = f z := by
    intro z
    by_cases hz : z ∈ sphere (0 : ι → ℝ) 1
    · obtain ⟨x, hx, hxz⟩ := hfs hz
      exact ⟨x, hx, fun _ => hxz⟩
    · exact ⟨x₀, hx₀, fun h => absurd h hz⟩
  choose f' hf's hf' using h1
  have h2 : ContinuousOn f' (sphere 0 1) :=
    he.continuousOn_iff.2 (hf.congr fun z hz => hf' z hz)
  obtain ⟨g, hg, hgs, hgf⟩ := hs.2 ι f' h2 fun z _ => hf's z
  refine ⟨e ∘ g, he.continuous.comp_continuousOn hg, fun z hz => mem_image_of_mem e (hgs hz),
    fun z hz => ?_⟩
  show e (g z) = f z
  rw [hgf hz, hf' z hz]
theorem WeaklyContractible.of_compact {s : Set X}
    (h : ∀ K ⊆ s, IsCompact K → ∃ t ⊆ s, K ⊆ t ∧ WeaklyContractible t) : WeaklyContractible s := by
  constructor
  · obtain ⟨t, hts, _, ht⟩ := h ∅ (empty_subset s) isCompact_empty
    exact ht.1.mono hts
  · intro ι _ f hf hfs
    obtain ⟨t, hts, hKt, ht⟩ := h (f '' sphere 0 1) (image_subset_iff.2 hfs)
      ((isCompact_sphere (0 : ι → ℝ) 1).image_of_continuousOn hf)
    obtain ⟨g, hg, hgt, hgf⟩ := ht.2 ι f hf fun z hz => hKt (mem_image_of_mem f hz)
    exact ⟨g, hg, fun z hz => hts (hgt hz), hgf⟩
end Transfer
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
open Set Topology
variable {X : Type*} [TopologicalSpace X]
theorem WeaklyContractible.of_higherHomotopyTrivial [SimplyConnectedSpace X]
    (h : HigherHomotopyTrivial X) : WeaklyContractible (univ : Set X) := by
  haveI : Nonempty X := PathConnectedSpace.nonempty
  refine ⟨univ_nonempty, fun ι _ f hf _ ↦ ?_⟩
  obtain ⟨g, hg, hgf⟩ := h.exists_extension_sphere hf
  exact ⟨g, hg, mapsTo_univ _ _, hgf⟩
theorem WeaklyContractible.of_higherHomotopyTrivial_coe {s : Set X} [SimplyConnectedSpace s]
    (h : HigherHomotopyTrivial s) : WeaklyContractible s := by
  have h1 := (WeaklyContractible.of_higherHomotopyTrivial h).image
    (IsInducing.subtypeVal : IsInducing (Subtype.val : s → X))
  rw [image_univ, Subtype.range_coe] at h1
  exact h1
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
structure ChamberSystem {B J : Type*} (r : B → J) (adj : B → B → Prop) (C : Type*) where
  act : B → C → C
  len : C → ℕ
  sign : C → J → ℝ
  act_act : ∀ b c, act b (act b c) = c
  act_comm : ∀ a b, adj a b → ∀ c, act a (act b c) = act b (act a c)
  sign_eq : ∀ c j, sign c j = 1 ∨ sign c j = -1
  sign_act_self : ∀ b c, sign (act b c) (r b) = -sign c (r b)
  sign_act_of_ne : ∀ b c j, r b ≠ j → sign (act b c) j = sign c j
  len_act_ne : ∀ b c, len (act b c) ≠ len c
  finite_descents : ∀ c, {b | len (act b c) < len c}.Finite
  adj_of_descents : ∀ a b c, len (act a c) < len c → len (act b c) < len c → a ≠ b → adj a b
  descent_act_iff : ∀ a b c, adj a b → (len (act a (act b c)) < len (act b c) ↔ len (act a c) < len c)
  exists_descent : ∀ c, len c ≠ 0 → ∃ b, len (act b c) < len c
  eq_of_len_eq_zero : ∀ c d, len c = 0 → len d = 0 → c = d
structure Pile (B J : Type*) where
  len : ℕ
  stack : B → List Bool
  sign : J → ℝ
namespace Pile
theorem eq_fields {B J : Type*} {x y : Pile B J} (h : x.len = y.len)
    (k : x.stack = y.stack) (s : x.sign = y.sign) : x = y := by
  cases x
  cases y
  congr
open Classical in
noncomputable def flip {J : Type*} (i : J) (e : J → ℝ) : J → ℝ := fun j => if i = j then -e j else e j
section Flip
variable {J : Type*}
theorem flip_self (i : J) (e : J → ℝ) : flip i e i = -e i := if_pos rfl
theorem flip_of_ne {i j : J} (h : i ≠ j) (e : J → ℝ) : flip i e j = e j := if_neg h
theorem flip_flip (i : J) (e : J → ℝ) : flip i (flip i e) = e := by
  funext j
  by_cases h : i = j
  · rw [← h, flip_self, flip_self, neg_neg]
  · rw [flip_of_ne h, flip_of_ne h]
theorem flip_comm (i k : J) (e : J → ℝ) : flip i (flip k e) = flip k (flip i e) := by
  by_cases hik : i = k
  · rw [hik]
  · funext j
    by_cases h : i = j
    · rw [← h, flip_self, flip_of_ne (Ne.symm hik), flip_of_ne (Ne.symm hik), flip_self]
    · by_cases h' : k = j
      · rw [flip_of_ne h, ← h', flip_self, flip_self, flip_of_ne hik]
      · rw [flip_of_ne h, flip_of_ne h', flip_of_ne h', flip_of_ne h]
end Flip
variable {B J : Type*} (r : B → J) (adj : B → B → Prop)
open Classical in
noncomputable def push (b : B) (p : Pile B J) : Pile B J where
  len := p.len + 1
  stack := fun c => if adj b c then p.stack c else decide (c = b) :: p.stack c
  sign := flip (r b) p.sign
open Classical in
noncomputable def pop (b : B) (p : Pile B J) : Pile B J where
  len := p.len - 1
  stack := fun c => if adj b c then p.stack c else (p.stack c).tail
  sign := flip (r b) p.sign
def Top (b : B) (p : Pile B J) : Prop := (p.stack b).head? = some true
inductive Reach : Pile B J → Prop
  | nil : Reach ⟨0, fun _ => [], fun _ => 1⟩
  | cons {p : Pile B J} (b : B) : Reach p → ¬ Top b p → Reach (push r adj b p)
open Classical in
noncomputable def act (b : B) (p : Pile B J) : Pile B J :=
  if Top b p then pop r adj b p else push r adj b p
variable {r adj}
theorem pop_push (b : B) (p : Pile B J) : pop r adj b (push r adj b p) = p := by
  apply Pile.eq_fields
  · show p.len + 1 - 1 = p.len
    omega
  · funext c
    by_cases h : adj b c
    · simp only [pop, push, if_pos h]
    · simp only [pop, push, if_neg h, List.tail_cons]
  · exact flip_flip (r b) p.sign
theorem top_push_self (hirr : ∀ b, ¬ adj b b) (b : B) (p : Pile B J) :
    Top b (push r adj b p) := by
  classical
  have h : (push r adj b p).stack b = true :: p.stack b := by
    show (if adj b b then p.stack b else decide (b = b) :: p.stack b) = _
    rw [if_neg (hirr b), decide_eq_true (rfl : b = b)]
  unfold Top
  rw [h]
  rfl
theorem top_push_of_ne {b c : B} (hne : b ≠ c) (p : Pile B J) :
    Top b (push r adj c p) ↔ adj c b ∧ Top b p := by
  classical
  by_cases h : adj c b
  · have h1 : (push r adj c p).stack b = p.stack b := if_pos h
    unfold Top
    rw [h1]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · have h1 : (push r adj c p).stack b = false :: p.stack b := by
      show (if adj c b then p.stack b else decide (b = c) :: p.stack b) = _
      rw [if_neg h, decide_eq_false hne]
    unfold Top
    rw [h1]
    refine ⟨fun h' => ?_, fun h' => absurd h'.1 h⟩
    have h2 : some false = some true := h'
    exact absurd (Option.some.inj h2) Bool.false_ne_true
theorem push_comm (hsymm : ∀ a b, adj a b → adj b a) {a b : B} (h : adj a b) (p : Pile B J) :
    push r adj a (push r adj b p) = push r adj b (push r adj a p) := by
  classical
  apply Pile.eq_fields
  · rfl
  · funext c
    by_cases ha : adj a c
    · by_cases hb : adj b c
      · simp only [push, if_pos ha, if_pos hb]
      · simp only [push, if_pos ha, if_neg hb]
    · by_cases hb : adj b c
      · simp only [push, if_neg ha, if_pos hb]
      · have hca : c ≠ a := fun e => hb (by rw [e]; exact hsymm a b h)
        have hcb : c ≠ b := fun e => ha (by rw [e]; exact h)
        simp only [push, if_neg ha, if_neg hb, decide_eq_false hca, decide_eq_false hcb]
  · exact flip_comm (r a) (r b) p.sign
theorem Reach.exists_push (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J} (hp : Reach r adj p)
    {b : B} (hb : Top b p) : ∃ q, Reach r adj q ∧ ¬ Top b q ∧ p = push r adj b q := by
  induction hp with
  | nil => simp [Top] at hb
  | @cons q d hq hd ih =>
    by_cases hbd : b = d
    · rw [hbd]
      exact ⟨q, hq, hd, rfl⟩
    · obtain ⟨hdb, hbq⟩ := (top_push_of_ne hbd q).1 hb
      obtain ⟨q', hq', hbq', rfl⟩ := ih hbq
      have hdq' : ¬ Top d q' := fun h =>
        hd ((top_push_of_ne (Ne.symm hbd) q').2 ⟨hsymm d b hdb, h⟩)
      exact ⟨push r adj d q', hq'.cons d hdq',
        fun h => hbq' ((top_push_of_ne hbd q').1 h).2, push_comm hsymm hdb q'⟩
theorem Reach.adj_of_top (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J} (hp : Reach r adj p)
    {a b : B} (ha : Top a p) (hb : Top b p) (hne : a ≠ b) : adj a b := by
  induction hp with
  | nil => simp [Top] at ha
  | @cons q d hq hd ih =>
    by_cases had : a = d
    · have hbd : b ≠ d := fun h => hne (had.trans h.symm)
      rw [had]
      exact ((top_push_of_ne hbd q).1 hb).1
    · have ha' := (top_push_of_ne had q).1 ha
      by_cases hbd : b = d
      · rw [hbd]
        exact hsymm d a ha'.1
      · exact ih ha'.2 ((top_push_of_ne hbd q).1 hb).2
theorem Reach.finite_top {p : Pile B J} (hp : Reach r adj p) : {b | Top b p}.Finite := by
  induction hp with
  | nil =>
    refine Set.finite_empty.subset fun b hb => ?_
    simp [Top] at hb
  | @cons q d hq hd ih =>
    refine (ih.insert d).subset fun b hb => ?_
    by_cases hbd : b = d
    · exact Or.inl hbd
    · exact Or.inr ((top_push_of_ne hbd q).1 hb).2
theorem act_push (hirr : ∀ b, ¬ adj b b) {b : B} (q : Pile B J) :
    act r adj b (push r adj b q) = q := by
  unfold act
  rw [if_pos (top_push_self hirr b q), pop_push]
theorem act_of_not_top {b : B} {q : Pile B J} (h : ¬ Top b q) :
    act r adj b q = push r adj b q := if_neg h
theorem Reach.step (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : Reach r adj (act r adj b p) := by
  by_cases hb : Top b p
  · obtain ⟨q, hq, _, rfl⟩ := hp.exists_push hsymm hb
    rwa [act_push hirr]
  · rw [act_of_not_top hb]
    exact hp.cons b hb
theorem Reach.act_act (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : act r adj b (act r adj b p) = p := by
  by_cases hb : Top b p
  · obtain ⟨q, _, hbq, rfl⟩ := hp.exists_push hsymm hb
    rw [act_push hirr, act_of_not_top hbq]
  · rw [act_of_not_top hb, act_push hirr]
theorem Reach.len_act (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : (act r adj b p).len < p.len ↔ Top b p := by
  by_cases hb : Top b p
  · obtain ⟨q, _, _, rfl⟩ := hp.exists_push hsymm hb
    rw [act_push hirr]
    exact ⟨fun _ => hb, fun _ => Nat.lt_succ_self q.len⟩
  · rw [act_of_not_top hb]
    refine ⟨fun h => ?_, fun h => absurd h hb⟩
    have h1 : p.len + 1 < p.len := h
    omega
theorem Reach.len_act_ne (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) (b : B) : (act r adj b p).len ≠ p.len := by
  by_cases hb : Top b p
  · exact ((hp.len_act hirr hsymm b).2 hb).ne
  · rw [act_of_not_top hb]
    exact (Nat.lt_succ_self p.len).ne'
theorem Reach.top_act (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) {a b : B} (h : adj a b) : Top a (act r adj b p) ↔ Top a p := by
  have hne : a ≠ b := fun e => hirr b (by rwa [e] at h)
  by_cases hb : Top b p
  · obtain ⟨q, _, _, rfl⟩ := hp.exists_push hsymm hb
    rw [act_push hirr, top_push_of_ne hne]
    exact ⟨fun h' => ⟨hsymm a b h, h'⟩, fun h' => h'.2⟩
  · rw [act_of_not_top hb, top_push_of_ne hne]
    exact ⟨fun h' => h'.2, fun h' => ⟨hsymm a b h, h'⟩⟩
theorem Reach.act_comm (hirr : ∀ b, ¬ adj b b) (hsymm : ∀ a b, adj a b → adj b a) {p : Pile B J}
    (hp : Reach r adj p) {a b : B} (h : adj a b) :
    act r adj a (act r adj b p) = act r adj b (act r adj a p) := by
  have h' := hsymm a b h
  have hne : a ≠ b := fun e => hirr b (by rwa [e] at h)
  by_cases ha : Top a p
  · by_cases hb : Top b p
    · obtain ⟨q, hq, _, hpq⟩ := hp.exists_push hsymm hb
      have haq : Top a q := by
        rw [hpq] at ha
        exact ((top_push_of_ne hne q).1 ha).2
      obtain ⟨q', _, _, hqq'⟩ := hq.exists_push hsymm haq
      rw [hpq, act_push hirr, hqq', act_push hirr, push_comm hsymm h', act_push hirr,
        act_push hirr]
    · obtain ⟨q, _, _, hpq⟩ := hp.exists_push hsymm ha
      have hbq : ¬ Top b q := fun h1 => hb (by
        rw [hpq]
        exact (top_push_of_ne hne.symm q).2 ⟨h, h1⟩)
      rw [act_of_not_top hb, hpq, push_comm hsymm h', act_push hirr, act_push hirr,
        act_of_not_top hbq]
  · by_cases hb : Top b p
    · obtain ⟨q, _, _, hpq⟩ := hp.exists_push hsymm hb
      have haq : ¬ Top a q := fun h1 => ha (by
        rw [hpq]
        exact (top_push_of_ne hne q).2 ⟨h', h1⟩)
      rw [act_of_not_top ha, hpq, push_comm hsymm h, act_push hirr, act_push hirr,
        act_of_not_top haq]
    · have ha' : ¬ Top a (act r adj b p) := fun h1 => ha ((hp.top_act hirr hsymm h).1 h1)
      have hb' : ¬ Top b (act r adj a p) := fun h1 => hb ((hp.top_act hirr hsymm h').1 h1)
      rw [act_of_not_top ha', act_of_not_top hb', act_of_not_top ha, act_of_not_top hb,
        push_comm hsymm h]
theorem sign_act (b : B) (p : Pile B J) : (act r adj b p).sign = flip (r b) p.sign := by
  unfold act
  split_ifs <;> rfl
theorem Reach.sign_eq {p : Pile B J} (hp : Reach r adj p) (j : J) : p.sign j = 1 ∨ p.sign j = -1 := by
  induction hp with
  | nil => exact Or.inl rfl
  | @cons q d hq hd ih =>
    show flip (r d) q.sign j = 1 ∨ flip (r d) q.sign j = -1
    by_cases h : r d = j
    · rw [← h, flip_self]
      rw [← h] at ih
      rcases ih with h1 | h1
      · right
        rw [h1]
      · left
        rw [h1, neg_neg]
    · rw [flip_of_ne h]
      exact ih
end Pile
theorem exists_chamberSystem {B J : Type*} (r : B → J) (adj : B → B → Prop) (hirr : ∀ b, ¬ adj b b)
    (hsymm : ∀ a b, adj a b → adj b a) :
    Nonempty (ChamberSystem r adj {p : Pile B J // Pile.Reach r adj p}) :=
  ⟨{ act := fun b p => ⟨Pile.act r adj b p.1, p.2.step hirr hsymm b⟩
     len := fun p => p.1.len
     sign := fun p => p.1.sign
     act_act := fun b p => Subtype.ext (p.2.act_act hirr hsymm b)
     act_comm := fun _ _ h p => Subtype.ext (p.2.act_comm hirr hsymm h)
     sign_eq := fun p j => p.2.sign_eq j
     sign_act_self := fun b p =>
      (congrFun (Pile.sign_act b p.1) (r b)).trans (Pile.flip_self (r b) p.1.sign)
     sign_act_of_ne := fun b p j h =>
      (congrFun (Pile.sign_act b p.1) j).trans (Pile.flip_of_ne h p.1.sign)
     len_act_ne := fun b p => p.2.len_act_ne hirr hsymm b
     finite_descents := fun p =>
      p.2.finite_top.subset fun b hb => (p.2.len_act hirr hsymm b).1 hb
     adj_of_descents := fun a b p ha hb hne => p.2.adj_of_top hsymm
      ((p.2.len_act hirr hsymm a).1 ha) ((p.2.len_act hirr hsymm b).1 hb) hne
     descent_act_iff := fun a b p h =>
      ((p.2.step hirr hsymm b).len_act hirr hsymm a).trans
        ((p.2.top_act hirr hsymm h).trans (p.2.len_act hirr hsymm a).symm)
     exists_descent := by
      rintro ⟨p, hp⟩ hlen
      cases hp with
      | nil => exact absurd rfl hlen
      | @cons q d hq hd =>
        refine ⟨d, ?_⟩
        exact ((hq.cons d hd).len_act hirr hsymm d).2 (Pile.top_push_self hirr d q)
     eq_of_len_eq_zero := by
      have key : ∀ p : Pile B J, Pile.Reach r adj p → p.len = 0 →
          p = ⟨0, fun _ => [], fun _ => 1⟩ := by
        intro p hp h
        cases hp with
        | nil => rfl
        | @cons q d hq hd => exact absurd h (Nat.succ_ne_zero q.len)
      rintro ⟨p, hp⟩ ⟨q, hq⟩ h1 h2
      exact Subtype.ext ((key p hp h1).trans (key q hq h2).symm) }⟩
namespace ChamberSystem
variable {B J C : Type*} {r : B → J} {adj : B → B → Prop} (S : ChamberSystem r adj C)
def run (l : List B) (c : C) : C := l.foldr S.act c
theorem run_nil (c : C) : S.run [] c = c := rfl
theorem run_cons (b : B) (l : List B) (c : C) : S.run (b :: l) c = S.act b (S.run l c) := rfl
theorem run_append (l l' : List B) (c : C) : S.run (l ++ l') c = S.run l (S.run l' c) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show S.act b (S.run (l ++ l') c) = S.act b (S.run l (S.run l' c))
    rw [ih]
theorem run_reverse (l : List B) (c : C) : S.run l.reverse (S.run l c) = c := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.reverse_cons, run_append, run_cons, run_cons, run_nil, S.act_act, ih]
def Orbit (A : Set B) (c d : C) : Prop := ∃ l : List B, (∀ b ∈ l, b ∈ A) ∧ d = S.run l c
variable {S}
theorem Orbit.refl (A : Set B) (c : C) : S.Orbit A c c := ⟨[], by simp, rfl⟩
theorem Orbit.symm {A : Set B} {c d : C} (h : S.Orbit A c d) : S.Orbit A d c := by
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l.reverse, fun b hb => hl b (List.mem_reverse.1 hb), (S.run_reverse l c).symm⟩
theorem Orbit.trans {A : Set B} {c d e : C} (h : S.Orbit A c d) (h' : S.Orbit A d e) :
    S.Orbit A c e := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  refine ⟨l' ++ l, fun b hb => ?_, (S.run_append l' l c).symm⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact hl' b hb
  · exact hl b hb
theorem Orbit.mono {A A' : Set B} (hA : A ⊆ A') {c d : C} (h : S.Orbit A c d) : S.Orbit A' c d := by
  obtain ⟨l, hl, hd⟩ := h
  exact ⟨l, fun b hb => hA (hl b hb), hd⟩
theorem orbit_act {A : Set B} {b : B} (hb : b ∈ A) (c : C) : S.Orbit A c (S.act b c) :=
  ⟨[b], fun a ha => by rwa [List.mem_singleton.1 ha], rfl⟩
theorem sign_run_of_forall_ne {l : List B} {j : J} (h : ∀ b ∈ l, r b ≠ j) (c : C) :
    S.sign (S.run l c) j = S.sign c j := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [run_cons, S.sign_act_of_ne _ _ _ (h b List.mem_cons_self)]
    exact ih fun a ha => h a (List.mem_cons_of_mem b ha)
theorem Orbit.sign_eq {A : Set B} {c d : C} (h : S.Orbit A c d) {j : J} (hj : ∀ b ∈ A, r b ≠ j) :
    S.sign d j = S.sign c j := by
  obtain ⟨l, hl, rfl⟩ := h
  exact sign_run_of_forall_ne (fun b hb => hj b (hl b hb)) c
theorem sign_ne_neg (c : C) (j : J) : S.sign c j ≠ -S.sign c j := by
  rcases S.sign_eq c j with h | h <;> rw [h] <;> norm_num
section Clique
variable {A : Set B} (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → adj a b)
include hA
open Classical in
theorem run_eq_act_erase {l : List B} (hl : ∀ b ∈ l, b ∈ A) {b : B} (hb : b ∈ l) (c : C) :
    S.run l c = S.act b (S.run (l.erase b) c) := by
  induction l with
  | nil => simp at hb
  | cons a l ih =>
    by_cases hab : a = b
    · rw [hab, List.erase_cons_head]
      rfl
    · have hbl : b ∈ l := (List.mem_cons.1 hb).resolve_left (Ne.symm hab)
      have hadj := hA a (hl a List.mem_cons_self) b (hl b hb) hab
      have herase : (a :: l).erase b = a :: l.erase b := List.erase_cons_tail (by simpa using hab)
      rw [herase, run_cons, run_cons,
        ih (fun d hd => hl d (List.mem_cons_of_mem a hd)) hbl, S.act_comm a b hadj]
theorem Orbit.exists_nodup {c d : C} (h : S.Orbit A c d) :
    ∃ l : List B, l.Nodup ∧ (∀ b ∈ l, b ∈ A) ∧ d = S.run l c := by
  classical
  obtain ⟨l, hl, rfl⟩ := h
  induction l with
  | nil => exact ⟨[], List.nodup_nil, hl, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, hmA, hrun⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    rw [run_cons, hrun]
    by_cases ham : a ∈ m
    · refine ⟨m.erase a, hm.erase a, fun b hb => hmA b (List.mem_of_mem_erase hb), ?_⟩
      rw [run_eq_act_erase hA hmA ham, S.act_act]
    · refine ⟨a :: m, List.nodup_cons.2 ⟨ham, hm⟩, fun b hb => ?_, rfl⟩
      rcases List.mem_cons.1 hb with h | h
      · rw [h]
        exact hl a List.mem_cons_self
      · exact hmA b h
variable (hr : ∀ a ∈ A, ∀ b ∈ A, r a = r b → a = b)
include hr
theorem sign_run_self {l : List B} (hl : ∀ b ∈ l, b ∈ A) (hnd : l.Nodup) {b : B} (hb : b ∈ l)
    (c : C) : S.sign (S.run l c) (r b) = -S.sign c (r b) := by
  classical
  rw [run_eq_act_erase hA hl hb, S.sign_act_self, sign_run_of_forall_ne]
  intro a ha h
  have ha' := (List.Nodup.mem_erase_iff hnd).1 ha
  exact ha'.1 (hr a (hl a ha'.2) b (hl b hb) h)
theorem Orbit.of_sign_eq {A' : Set B} {c d : C} (h : S.Orbit A c d)
    (hs : ∀ b ∈ A, b ∉ A' → S.sign d (r b) = S.sign c (r b)) : S.Orbit A' c d := by
  obtain ⟨l, hnd, hl, rfl⟩ := h.exists_nodup hA
  refine ⟨l, fun b hb => by_contra fun hbA => ?_, rfl⟩
  have h1 := hs b (hl b hb) hbA
  rw [sign_run_self hA hr hl hnd hb] at h1
  exact sign_ne_neg c (r b) h1.symm
theorem Orbit.eq_of_sign_eq {c d : C} (h : S.Orbit A c d)
    (hs : ∀ b ∈ A, S.sign d (r b) = S.sign c (r b)) : d = c := by
  obtain ⟨l, hl, rfl⟩ := h.of_sign_eq hA hr (A' := ∅) fun b hb _ => hs b hb
  cases l with
  | nil => rfl
  | cons a l => exact absurd (hl a List.mem_cons_self) (Set.notMem_empty a)
theorem exists_orbit_sign (hfin : A.Finite) (c : C) (e : J → ℝ) (he : ∀ j, e j = 1 ∨ e j = -1) :
    ∃ d, S.Orbit A c d ∧ ∀ b ∈ A, S.sign d (r b) = e (r b) := by
  classical
  let T : Set B := {b | b ∈ A ∧ S.sign c (r b) ≠ e (r b)}
  have hT : T.Finite := hfin.subset fun b hb => hb.1
  have hmem : ∀ b, b ∈ hT.toFinset.toList ↔ b ∈ A ∧ S.sign c (r b) ≠ e (r b) := fun b =>
    Finset.mem_toList.trans (Set.Finite.mem_toFinset hT)
  have hl : ∀ b ∈ hT.toFinset.toList, b ∈ A := fun b hb => ((hmem b).1 hb).1
  refine ⟨S.run hT.toFinset.toList c, ⟨_, hl, rfl⟩, fun b hb => ?_⟩
  by_cases h : S.sign c (r b) = e (r b)
  · rw [sign_run_of_forall_ne, h]
    intro a ha hab
    have ha' := (hmem a).1 ha
    rw [hr a ha'.1 b hb hab] at ha'
    exact ha'.2 h
  · rw [sign_run_self hA hr hl (Finset.nodup_toList _) ((hmem b).2 ⟨hb, h⟩)]
    rcases S.sign_eq c (r b) with h1 | h1 <;> rcases he (r b) with h2 | h2
    · exact absurd (h1.trans h2.symm) h
    · rw [h1, h2]
    · rw [h1, h2, neg_neg]
    · exact absurd (h1.trans h2.symm) h
end Clique
theorem Orbit.exists_descent {A : Set B} (hA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → adj a b) {c d : C}
    (h : S.Orbit A c d) (hne : d ≠ c) (hlen : S.len d ≤ S.len c) :
    ∃ b ∈ A, S.len (S.act b c) < S.len c := by
  obtain ⟨l, hnd, hl, rfl⟩ := h.exists_nodup hA
  by_contra hno
  have hno' : ∀ b ∈ A, ¬ S.len (S.act b c) < S.len c := fun b hb hb' => hno ⟨b, hb, hb'⟩
  have key : ∀ m : List B, m.Nodup → (∀ b ∈ m, b ∈ A) →
      (∀ b ∈ A, b ∉ m → ¬ S.len (S.act b (S.run m c)) < S.len (S.run m c)) ∧
        S.len c + m.length ≤ S.len (S.run m c) := by
    intro m
    induction m with
    | nil => exact fun _ _ => ⟨fun b hb _ => hno' b hb, le_refl _⟩
    | cons a m ih =>
      intro hnd hm
      have hnd' := List.nodup_cons.1 hnd
      obtain ⟨h1, h2⟩ := ih hnd'.2 fun b hb => hm b (List.mem_cons_of_mem a hb)
      have ha := hm a List.mem_cons_self
      refine ⟨fun b hb hbm => ?_, ?_⟩
      · have hba : b ≠ a := fun h => hbm (by rw [h]; exact List.mem_cons_self)
        rw [run_cons, S.descent_act_iff b a _ (hA b hb a ha hba)]
        exact h1 b hb fun h => hbm (List.mem_cons_of_mem a h)
      · have h3 := h1 a ha hnd'.1
        have h4 := S.len_act_ne a (S.run m c)
        rw [run_cons, List.length_cons]
        omega
  have h5 := (key l hnd hl).2
  cases l with
  | nil => exact hne rfl
  | cons a m =>
    rw [List.length_cons] at h5
    omega
theorem exists_finite_closed (c : C) : ∃ T : Finset C, c ∈ T ∧
    ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T := by
  classical
  have key : ∀ n, ∀ c : C, S.len c ≤ n → ∃ T : Finset C, c ∈ T ∧
      ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T := by
    intro n
    induction n with
    | zero =>
      intro c hc
      refine ⟨{c}, Finset.mem_singleton_self c, fun d hd b hb => ?_⟩
      rw [Finset.mem_singleton.1 hd] at hb
      omega
    | succ n ih =>
      intro c hc
      have h1 : ∀ b, ∃ T : Finset C, S.len (S.act b c) < S.len c → (S.act b c ∈ T ∧
          ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T) := by
        intro b
        by_cases hb : S.len (S.act b c) < S.len c
        · obtain ⟨T, hT⟩ := ih (S.act b c) (by omega)
          exact ⟨T, fun _ => hT⟩
        · exact ⟨∅, fun h => absurd h hb⟩
      choose T hT using h1
      refine ⟨insert c ((S.finite_descents c).toFinset.biUnion T), Finset.mem_insert_self _ _,
        fun d hd b hb => ?_⟩
      rcases Finset.mem_insert.1 hd with hdc | hd
      · rw [hdc] at hb ⊢
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, ?_, (hT b hb).1⟩)
        exact (Set.Finite.mem_toFinset _).2 hb
      · obtain ⟨a, ha, hda⟩ := Finset.mem_biUnion.1 hd
        have ha1 := (Set.Finite.mem_toFinset _).1 ha
        have ha' : S.len (S.act a c) < S.len c := ha1
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, ha, (hT a ha').2 d hda b hb⟩)
  exact key _ c le_rfl
theorem exists_sign [Finite J] [Nonempty C] (hr : Function.Surjective r) (e : J → ℝ)
    (he : ∀ j, e j = 1 ∨ e j = -1) : ∃ c : C, S.sign c = e := by
  classical
  haveI := Fintype.ofFinite J
  have key : ∀ T : Finset J, ∃ c : C, ∀ j ∈ T, S.sign c j = e j := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary C, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert i T hi ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases h : S.sign c i = e i
      · refine ⟨c, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with hj | hj
        · rwa [hj]
        · exact hc j hj
      · obtain ⟨b, hb⟩ := hr i
        refine ⟨S.act b c, fun j hj => ?_⟩
        rcases Finset.mem_insert.1 hj with hj | hj
        · rw [hj]
          have h0 := S.sign_act_self b c
          rw [hb] at h0
          rw [h0]
          rcases S.sign_eq c i with h1 | h1 <;> rcases he i with h2 | h2
          · exact absurd (h1.trans h2.symm) h
          · rw [h1, h2]
          · rw [h1, h2, neg_neg]
          · exact absurd (h1.trans h2.symm) h
        · have hne : r b ≠ j := fun h' => hi (by rw [← hb, h']; exact hj)
          rw [S.sign_act_of_ne b c j hne]
          exact hc j hj
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, funext fun j => hc j (Finset.mem_univ j)⟩
end ChamberSystem
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
open Set Metric Topology Filter
open scoped unitInterval
def Reflected {W J : Type*} (F : J → Set W) : Set (W × (J → ℝ)) :=
  {m | ∀ j, (m.1 ∈ F j ∧ |m.2 j| ≤ 1) ∨ |m.2 j| = 1}
theorem Reflected.abs_le_one {W J : Type*} {F : J → Set W} (m : Reflected F) (j : J) :
    |m.1.2 j| ≤ 1 := by
  rcases m.2 j with h | h
  · exact h.2
  · exact h.le
theorem eq_of_neg_one_lt {a z : ℝ} (ha : a = 1 ∨ a = -1) (hz : |z| = 1) (h : -1 < a * z) :
    z = a := by
  rcases ha with ha | ha <;> rcases (abs_eq zero_le_one).1 hz with hz | hz
  · rw [ha, hz]
  · rw [ha, hz] at h
    norm_num at h
  · rw [ha, hz] at h
    norm_num at h
  · rw [ha, hz]
theorem continuous_of_forall_right {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [DiscreteTopology K] [TopologicalSpace Y] {f : X × K → Y}
    (h : ∀ i, Continuous fun x => f (x, i)) : Continuous f := by
  refine continuous_def.2 fun s hs => ?_
  have h1 : f ⁻¹' s = ⋃ i, ((fun x => f (x, i)) ⁻¹' s) ×ˢ ({i} : Set K) := by
    ext ⟨x, i⟩
    constructor
    · exact fun hx => mem_iUnion.2 ⟨i, hx, rfl⟩
    · intro hx
      obtain ⟨k, hk, hik⟩ := mem_iUnion.1 hx
      have h2 : i = k := hik
      rw [h2]
      exact hk
  rw [h1]
  exact isOpen_iUnion fun i => (hs.preimage (h i)).prod (isOpen_discrete _)
theorem isOpenMap_of_forall_right {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [TopologicalSpace Y] {f : X × K → Y} (h : ∀ i, IsOpenMap fun x => f (x, i)) : IsOpenMap f := by
  intro O hO
  have h1 : f '' O = ⋃ i, (fun x => f (x, i)) '' {x | (x, i) ∈ O} := by
    ext y
    constructor
    · rintro ⟨⟨x, i⟩, hx, rfl⟩
      exact mem_iUnion.2 ⟨i, x, hx, rfl⟩
    · intro hy
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact ⟨(x, i), hx, rfl⟩
  rw [h1]
  exact isOpen_iUnion fun i => h i _ (hO.preimage (continuous_id.prodMk continuous_const))
theorem WeaklyContractible.of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {e : X → Y} (he : IsInducing e) (h : WeaklyContractible (e '' s)) :
    WeaklyContractible s := by
  classical
  refine ⟨image_nonempty.1 h.1, fun ι _ f hf hfs => ?_⟩
  obtain ⟨g, hg, hgs, hgf⟩ := h.2 ι (e ∘ f) (he.continuous.comp_continuousOn hf)
    fun z hz => mem_image_of_mem e (hfs hz)
  have h1 : ∀ z : ι → ℝ, ∃ x, (z ∈ closedBall (0 : ι → ℝ) 1 → x ∈ s ∧ e x = g z) ∧
      (z ∈ sphere (0 : ι → ℝ) 1 → x = f z) := by
    intro z
    by_cases hz : z ∈ sphere (0 : ι → ℝ) 1
    · exact ⟨f z, fun _ => ⟨hfs hz, (hgf hz).symm⟩, fun _ => rfl⟩
    · by_cases hz' : z ∈ closedBall (0 : ι → ℝ) 1
      · obtain ⟨x, hx, hxz⟩ := hgs hz'
        exact ⟨x, fun _ => ⟨hx, hxz⟩, fun h2 => absurd h2 hz⟩
      · exact ⟨f z, fun h2 => absurd h2 hz', fun h2 => absurd h2 hz⟩
  choose k hk hk' using h1
  refine ⟨k, ?_, fun z hz => (hk z hz).1, fun z hz => hk' z hz⟩
  rw [he.continuousOn_iff]
  exact hg.congr fun z hz => (hk z hz).2
section Lifts
variable {Z B J : Type*} {r : B → J} {E : B → Set Z}
def colour (r : B → J) (E : B → Set Z) (j : J) : Set Z := {x | ∃ b, r b = j ∧ x ∈ E b}
def Meet (E : B → Set Z) (a b : B) : Prop := a ≠ b ∧ (E a ∩ E b).Nonempty
theorem meet_irrefl (b : B) : ¬ Meet E b b := fun h => h.1 rfl
theorem meet_symm (a b : B) (h : Meet E a b) : Meet E b a :=
  ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩
structure IsLift [TopologicalSpace Z] (r : B → J) (E : B → Set Z) : Prop where
  eq_of_mem : ∀ a b x, r a = r b → x ∈ E a → x ∈ E b → a = b
  nhds : ∀ b, ∀ x ∈ E b, ∀ᶠ x' in 𝓝 x, x' ∈ colour r E (r b) → x' ∈ E b
  contractible : ∀ τ : Finset B, (∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → Meet E a b) →
    WeaklyContractible (⋂ b ∈ τ, E b)
def letters (r : B → J) (E : B → Set Z) (m : Z × (J → ℝ)) : Set B :=
  {b | m.1 ∈ E b ∧ |m.2 (r b)| < 1}
theorem letters_meet (m : Z × (J → ℝ)) :
    ∀ a ∈ letters r E m, ∀ b ∈ letters r E m, a ≠ b → Meet E a b :=
  fun _ ha _ hb hab => ⟨hab, m.1, ha.1, hb.1⟩
theorem IsLift.letters_inj [TopologicalSpace Z] (h : IsLift r E) (m : Z × (J → ℝ)) :
    ∀ a ∈ letters r E m, ∀ b ∈ letters r E m, r a = r b → a = b :=
  fun a ha b hb hab => h.eq_of_mem a b m.1 hab ha.1 hb.1
theorem IsLift.letters_finite [TopologicalSpace Z] [Finite J] (h : IsLift r E)
    (m : Z × (J → ℝ)) : (letters r E m).Finite :=
  Set.Finite.of_finite_image (f := r) (Set.toFinite _)
    fun a ha b hb hab => h.letters_inj m a ha b hb hab
theorem exists_letter (m : Reflected (colour r E)) {j : J} (hj : |m.1.2 j| < 1) :
    ∃ b ∈ letters r E m.1, r b = j := by
  rcases m.2 j with ⟨⟨b, hb, hx⟩, _⟩ | h
  · refine ⟨b, ⟨hx, ?_⟩, hb⟩
    rw [hb]
    exact hj
  · exact absurd h hj.ne
theorem IsLift.isOpen_letter [TopologicalSpace Z] (h : IsLift r E) (b : B) :
    IsOpen {m : Reflected (colour r E) | b ∈ letters r E m.1} := by
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  have h1 : Continuous fun m' : Reflected (colour r E) => m'.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun m' : Reflected (colour r E) => |m'.1.2 (r b)| :=
    ((continuous_apply (r b)).comp (continuous_snd.comp continuous_subtype_val)).abs
  have h3 : ∀ᶠ m' : Reflected (colour r E) in 𝓝 m, m'.1.1 ∈ colour r E (r b) → m'.1.1 ∈ E b :=
    (h1.tendsto m).eventually (h.nhds b _ hm.1)
  have h4 : {m' : Reflected (colour r E) | |m'.1.2 (r b)| < 1} ∈ 𝓝 m :=
    (isOpen_lt h2 continuous_const).mem_nhds hm.2
  filter_upwards [h3, h4] with m' h5 h6
  have h7 : |m'.1.2 (r b)| < 1 := h6
  refine ⟨h5 ?_, h7⟩
  rcases m'.2 (r b) with h8 | h8
  · exact h8.1
  · exact absurd h8 h7.ne
theorem IsLift.isOpen_letters [TopologicalSpace Z] [Finite J] (h : IsLift r E)
    (m₀ : Z × (J → ℝ)) :
    IsOpen {m : Reflected (colour r E) | letters r E m₀ ⊆ letters r E m.1} := by
  have h1 : {m : Reflected (colour r E) | letters r E m₀ ⊆ letters r E m.1} =
      ⋂ b ∈ letters r E m₀, {m : Reflected (colour r E) | b ∈ letters r E m.1} := by
    ext m
    constructor
    · exact fun hm => mem_iInter₂.2 fun b hb => hm hb
    · exact fun hm b hb => mem_iInter₂.1 hm b hb
  rw [h1]
  exact (h.letters_finite m₀).isOpen_biInter fun b _ => h.isOpen_letter b
end Lifts
section Cover
variable {Z B J C : Type*} {r : B → J} {E : B → Set Z}
  (S : ChamberSystem r (Meet E) C)
def halfOf (c : C) : Set (Reflected (colour r E)) := {m | ∀ j, -1 < S.sign c j * m.1.2 j}
theorem isOpen_half [TopologicalSpace Z] [Finite J] (c : C) : IsOpen (halfOf S c) := by
  have h1 : halfOf S c = ⋂ j, {m : Reflected (colour r E) | -1 < S.sign c j * m.1.2 j} := by
    ext m
    exact ⟨fun hm => mem_iInter.2 hm, fun hm => mem_iInter.1 hm⟩
  rw [h1]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)))
variable {S}
theorem half_of_orbit {c c' : C} {m : Reflected (colour r E)} (hm : m ∈ halfOf S c)
    (ho : S.Orbit (letters r E m.1) c c') : m ∈ halfOf S c' := by
  show ∀ j, -1 < S.sign c' j * m.1.2 j
  intro j
  by_cases hj : |m.1.2 j| < 1
  · obtain ⟨h2, h3⟩ := abs_lt.1 hj
    rcases S.sign_eq c' j with h1 | h1 <;> rw [h1] <;> linarith
  · have h1 : S.sign c' j = S.sign c j := ho.sign_eq fun b hb hbj => hj (by rw [← hbj]; exact hb.2)
    rw [h1]
    exact hm j
variable (S)
def Glue (p q : Σ c : C, halfOf S c) : Prop :=
  p.2.1 = q.2.1 ∧ S.Orbit (letters r E p.2.1.1) p.1 q.1
theorem glue_equivalence : Equivalence (Glue S) where
  refl p := ⟨rfl, ChamberSystem.Orbit.refl _ _⟩
  symm {p q} h := ⟨h.1.symm, by rw [← h.1]; exact h.2.symm⟩
  trans {p q s} h h' := ⟨h.1.trans h'.1, h.2.trans (by rw [h.1]; exact h'.2)⟩
def glueSetoid : Setoid (Σ c : C, halfOf S c) := ⟨Glue S, glue_equivalence S⟩
def Cover : Type _ := Quotient (glueSetoid S)
instance [TopologicalSpace Z] : TopologicalSpace (Cover S) :=
  inferInstanceAs (TopologicalSpace (Quotient (glueSetoid S)))
namespace Cover
def mk (p : Σ c : C, halfOf S c) : Cover S := Quotient.mk (glueSetoid S) p
variable {S}
theorem mk_eq_iff {p q : Σ c : C, halfOf S c} : mk S p = mk S q ↔ Glue S p q :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
theorem exists_mk (u : Cover S) : ∃ p, mk S p = u := Quotient.exists_rep u
variable (S)
theorem isQuotientMap_mk [TopologicalSpace Z] : IsQuotientMap (mk S) := isQuotientMap_quot_mk
def proj : Cover S → Reflected (colour r E) :=
  Quotient.lift (fun p : Σ c : C, halfOf S c => p.2.1) fun p q (h : Glue S p q) => h.1
theorem proj_mk (p : Σ c : C, halfOf S c) : proj S (mk S p) = p.2.1 := rfl
theorem continuous_proj [TopologicalSpace Z] : Continuous (proj S) :=
  (isQuotientMap_mk S).continuous_iff.2 (continuous_sigma fun _ => continuous_subtype_val)
variable {S}
theorem isOpenMap_mk [TopologicalSpace Z] [Finite J] (h : IsLift r E) : IsOpenMap (mk S) := by
  intro O hO
  rw [← (isQuotientMap_mk S).isOpen_preimage, isOpen_sigma_iff]
  intro c'
  refine isOpen_iff_mem_nhds.2 fun m₀ hm₀ => ?_
  obtain ⟨⟨c, x₀⟩, hO₀, h1⟩ := hm₀
  obtain ⟨h2, h3⟩ := mk_eq_iff.1 h1
  have h2' : x₀.1 = m₀.1 := h2
  obtain ⟨P, hP, hPO⟩ : ∃ P : Set (halfOf S c), IsOpen P ∧
      ∀ x, x ∈ P ↔ (⟨c, x⟩ : Σ c : C, halfOf S c) ∈ O :=
    ⟨_, isOpen_sigma_iff.1 hO c, fun _ => Iff.rfl⟩
  have h4 : IsOpen ((Subtype.val : halfOf S c → Reflected (colour r E)) '' P) :=
    (isOpen_half S c).isOpenMap_subtype_val P hP
  have h5 : IsOpen {m : Reflected (colour r E) | letters r E x₀.1.1 ⊆ letters r E m.1} :=
    h.isOpen_letters x₀.1.1
  have h6 : (Subtype.val : halfOf S c' → Reflected (colour r E)) ⁻¹'
      ((Subtype.val : halfOf S c → Reflected (colour r E)) '' P ∩
        {m : Reflected (colour r E) | letters r E x₀.1.1 ⊆ letters r E m.1}) ∈ 𝓝 m₀ := by
    refine ((h4.inter h5).preimage continuous_subtype_val).mem_nhds ⟨⟨x₀, (hPO x₀).2 hO₀, h2'⟩, ?_⟩
    show letters r E x₀.1.1 ⊆ letters r E m₀.1.1
    rw [h2']
  filter_upwards [h6] with m hm
  obtain ⟨⟨x, hx, hxm⟩, hm'⟩ := hm
  refine ⟨⟨c, x⟩, (hPO x).1 hx, mk_eq_iff.2 ⟨hxm, h3.mono ?_⟩⟩
  show letters r E x₀.1.1 ⊆ letters r E x.1.1
  rw [hxm]
  exact hm'
variable (S)
def chart (c : C) (m : halfOf S c) : Cover S := mk S ⟨c, m⟩
variable {S}
theorem chart_injective (c : C) : Function.Injective (chart S c) :=
  fun _ _ h => Subtype.ext (mk_eq_iff.1 h).1
theorem isOpenEmbedding_chart [TopologicalSpace Z] [Finite J] (h : IsLift r E) (c : C) :
    IsOpenEmbedding (chart S c) :=
  .of_continuous_injective_isOpenMap ((isQuotientMap_mk S).continuous.comp continuous_sigmaMk)
    (chart_injective c) ((isOpenMap_mk h).comp isOpenMap_sigmaMk)
theorem proj_surjective [Finite J] [Nonempty C] (hr : Function.Surjective r) :
    Function.Surjective (proj S) := by
  classical
  intro m
  obtain ⟨c, hc⟩ := ChamberSystem.exists_sign (S := S) hr
    (fun j => if m.1.2 j = -1 then -1 else 1) fun j => by
    by_cases hj : m.1.2 j = -1
    · exact Or.inr (if_pos hj)
    · exact Or.inl (if_neg hj)
  refine ⟨mk S ⟨c, m, ?_⟩, rfl⟩
  show ∀ j, -1 < S.sign c j * m.1.2 j
  intro j
  have h1 : S.sign c j = if m.1.2 j = -1 then -1 else 1 := congrFun hc j
  by_cases hj : m.1.2 j = -1
  · rw [h1, if_pos hj, hj]
    norm_num
  · rw [h1, if_neg hj, one_mul]
    exact lt_of_le_of_ne (abs_le.1 (Reflected.abs_le_one m j)).1 (Ne.symm hj)
theorem isCoveringMap_proj [TopologicalSpace Z] [Finite J] (h : IsLift r E) :
    IsCoveringMap (proj S) := by
  classical
  intro m₀
  obtain ⟨s₀, s1, s2⟩ : ∃ s₀ : J → ℝ, (∀ j, |m₀.1.2 j| = 1 → s₀ j = m₀.1.2 j) ∧
      ∀ j, s₀ j = 1 ∨ s₀ j = -1 := by
    refine ⟨fun j => if |m₀.1.2 j| = 1 then m₀.1.2 j else 1, fun j hj => if_pos hj, fun j => ?_⟩
    by_cases hj : |m₀.1.2 j| = 1
    · exact ((abs_eq zero_le_one).1 hj).imp (fun e => (if_pos hj).trans e)
        fun e => (if_pos hj).trans e
    · exact Or.inl (if_neg hj)
  obtain ⟨V, hV⟩ : ∃ V : Set (Reflected (colour r E)), V = (⋂ j, {m : Reflected (colour r E) |
      |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j}) ∩
        {m : Reflected (colour r E) | letters r E m₀.1 ⊆ letters r E m.1} := ⟨_, rfl⟩
  have hV1 : ∀ m ∈ V, ∀ j, |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j := by
    intro m hm j
    rw [hV] at hm
    exact mem_iInter.1 hm.1 j
  have hV2 : ∀ m ∈ V, letters r E m₀.1 ⊆ letters r E m.1 := by
    intro m hm
    rw [hV] at hm
    exact hm.2
  have hVo : IsOpen V := by
    rw [hV]
    refine (isOpen_iInter_of_finite fun j => ?_).inter (h.isOpen_letters m₀.1)
    by_cases hj : |m₀.1.2 j| = 1
    · have h1 : {m : Reflected (colour r E) | |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j} =
          {m : Reflected (colour r E) | 0 < m₀.1.2 j * m.1.2 j} := by
        ext m
        exact ⟨fun h2 => h2 hj, fun h2 _ => h2⟩
      rw [h1]
      exact isOpen_lt continuous_const (continuous_const.mul
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)))
    · have h1 : {m : Reflected (colour r E) | |m₀.1.2 j| = 1 → 0 < m₀.1.2 j * m.1.2 j} = univ :=
        eq_univ_of_forall fun m h2 => absurd h2 hj
      rw [h1]
      exact isOpen_univ
  have hm₀ : m₀ ∈ V := by
    rw [hV]
    refine ⟨mem_iInter.2 fun j hj => ?_, fun _ hb => hb⟩
    refine mul_self_pos.2 fun h0 => ?_
    rw [h0, abs_zero] at hj
    exact zero_ne_one hj
  have hhalf : ∀ m ∈ V, ∀ c, S.sign c = s₀ → m ∈ halfOf S c := by
    intro m hm c hc
    show ∀ j, -1 < S.sign c j * m.1.2 j
    intro j
    rw [hc]
    by_cases hj : |m₀.1.2 j| = 1
    · rw [s1 j hj]
      linarith [hV1 m hm j hj]
    · obtain ⟨b, hb, hbj⟩ := exists_letter m₀ (lt_of_le_of_ne (Reflected.abs_le_one m₀ j) hj)
      have h1 : |m.1.2 (r b)| < 1 := (hV2 m hm hb).2
      rw [hbj] at h1
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      rcases s2 j with h4 | h4 <;> rw [h4] <;> linarith
  letI : TopologicalSpace {c : C // S.sign c = s₀} := ⊥
  haveI : DiscreteTopology {c : C // S.sign c = s₀} := ⟨rfl⟩
  let Ψ : V × {c : C // S.sign c = s₀} → proj S ⁻¹' V := fun q =>
    ⟨chart S q.2.1 ⟨q.1.1, hhalf q.1.1 q.1.2 q.2.1 q.2.2⟩, q.1.2⟩
  have hcont : Continuous Ψ := by
    refine continuous_of_forall_right fun i => ?_
    exact ((isOpenEmbedding_chart h i.1).continuous.comp (continuous_subtype_val.codRestrict
      fun x : V => hhalf x.1 x.2 i.1 i.2)).codRestrict fun x : V => x.2
  have hopen : IsOpenMap Ψ := by
    refine isOpenMap_of_forall_right fun i => ?_
    exact ((isOpenEmbedding_chart h i.1).isOpenMap.comp (hVo.isOpenMap_subtype_val.codRestrict
      fun x : V => hhalf x.1 x.2 i.1 i.2)).codRestrict fun x : V => x.2
  have hinj : Function.Injective Ψ := by
    rintro ⟨⟨m, hm⟩, ⟨c, hc⟩⟩ ⟨⟨m', hm'⟩, ⟨c', hc'⟩⟩ heq
    have heq' : mk S ⟨c, m, hhalf m hm c hc⟩ = mk S ⟨c', m', hhalf m' hm' c' hc'⟩ :=
      congrArg Subtype.val heq
    have h3 : m = m' := (mk_eq_iff.1 heq').1
    have h2 : S.Orbit (letters r E m.1) c c' := (mk_eq_iff.1 heq').2
    have h4 : c' = c := ChamberSystem.Orbit.eq_of_sign_eq (letters_meet m.1) (h.letters_inj m.1) h2
      fun b _ => by rw [hc, hc']
    subst h3
    subst h4
    rfl
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨u, hu⟩
    obtain ⟨⟨c, m, hm⟩, rfl⟩ := exists_mk u
    have hmV : m ∈ V := hu
    obtain ⟨d, hd, hds⟩ := ChamberSystem.exists_orbit_sign (S := S) (letters_meet m.1)
      (h.letters_inj m.1) (h.letters_finite m.1) c s₀ s2
    have hd' : S.sign d = s₀ := by
      funext j
      by_cases hj : ∃ b ∈ letters r E m.1, r b = j
      · obtain ⟨b, hb, hbj⟩ := hj
        rw [← hbj]
        exact hds b hb
      · have h1 : S.sign d j = S.sign c j := hd.sign_eq fun b hb hbj => hj ⟨b, hb, hbj⟩
        have h2 : |m.1.2 j| = 1 := by
          by_contra h2
          exact hj (exists_letter m (lt_of_le_of_ne (Reflected.abs_le_one m j) h2))
        have h3 : m.1.2 j = S.sign c j := eq_of_neg_one_lt (S.sign_eq c j) h2 (hm j)
        have h4 : |m₀.1.2 j| = 1 := by
          by_contra h4
          obtain ⟨b, hb, hbj⟩ := exists_letter m₀ (lt_of_le_of_ne (Reflected.abs_le_one m₀ j) h4)
          exact hj ⟨b, hV2 m hmV hb, hbj⟩
        have h5 : m.1.2 j = m₀.1.2 j := eq_of_neg_one_lt ((abs_eq zero_le_one).1 h4) h2
          (by linarith [hV1 m hmV j h4])
        rw [h1, s1 j h4, ← h3, h5]
    have heq : mk S ⟨d, m, hhalf m hmV d hd'⟩ = mk S ⟨c, m, hm⟩ := mk_eq_iff.2 ⟨rfl, hd.symm⟩
    exact ⟨(⟨m, hmV⟩, ⟨d, hd'⟩), Subtype.ext heq⟩
  have hΨ : IsHomeomorph Ψ := ⟨hcont, hopen, hinj, hsurj⟩
  have hev : IsEvenlyCovered (proj S) m₀ {c : C // S.sign c = s₀} := by
    refine ⟨inferInstance, V, hm₀, hVo, hVo.preimage (continuous_proj S),
      (hΨ.homeomorph Ψ).symm, fun u => ?_⟩
    have h1 : Ψ ((hΨ.homeomorph Ψ).symm u) = u := (hΨ.homeomorph Ψ).apply_symm_apply u
    exact congrArg (fun w : proj S ⁻¹' V => proj S w.1) h1
  exact hev.to_isEvenlyCovered_preimage
theorem weaklyContractible_model [TopologicalSpace Z] (h : IsLift r E) (c : C) (τ : Finset B)
    (hτ : ∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → Meet E a b) :
    WeaklyContractible {p : Z × (J → ℝ) | p ∈ Reflected (colour r E) ∧
      (∀ j, -1 < S.sign c j * p.2 j) ∧ ∀ b ∈ τ, b ∈ letters r E p} := by
  classical
  have hs : ∀ j, S.sign c j * S.sign c j = 1 := by
    intro j
    rcases S.sign_eq c j with h1 | h1 <;> rw [h1] <;> norm_num
  have hs' : ∀ j, |S.sign c j| = 1 := by
    intro j
    rcases S.sign_eq c j with h1 | h1 <;> rw [h1] <;> norm_num
  obtain ⟨y, y0, y1⟩ : ∃ y : J → ℝ, (∀ b ∈ τ, y (r b) = 0) ∧
      ∀ j, (¬ ∃ b ∈ τ, r b = j) → y j = S.sign c j :=
    ⟨fun j => if ∃ b ∈ τ, r b = j then 0 else S.sign c j, fun b hb => if_pos ⟨b, hb, rfl⟩,
      fun j hj => if_neg hj⟩
  have y2 : ∀ j, 0 ≤ S.sign c j * y j := by
    intro j
    by_cases hj : ∃ b ∈ τ, r b = j
    · obtain ⟨b, hb, hbj⟩ := hj
      rw [← hbj, y0 b hb, mul_zero]
    · rw [y1 j hj, hs j]
      exact zero_le_one
  have y3 : ∀ j, |y j| ≤ 1 := by
    intro j
    by_cases hj : ∃ b ∈ τ, r b = j
    · obtain ⟨b, hb, hbj⟩ := hj
      rw [← hbj, y0 b hb, abs_zero]
      exact zero_le_one
    · rw [y1 j hj]
      exact (hs' j).le
  refine (h.contractible τ hτ).of_homotopy (fun p => p.1) (fun x => (x, y))
    continuous_fst.continuousOn (fun p hp => mem_iInter₂.2 fun b hb => (hp.2.2 b hb).1)
    (continuous_id.prodMk continuous_const).continuousOn ?_
    (fun q => (q.2.1, fun j => (1 - q.1) * q.2.2 j + q.1 * y j)) (Continuous.continuousOn ?_) ?_
    (fun p _ => Prod.ext rfl (funext fun j => ?_)) (fun p _ => Prod.ext rfl (funext fun j => ?_))
  · intro x hx
    have hx' := mem_iInter₂.1 hx
    refine ⟨fun j => ?_, fun j => ?_, fun b hb => ⟨hx' b hb, ?_⟩⟩
    · by_cases hj : ∃ b ∈ τ, r b = j
      · obtain ⟨b, hb, hbj⟩ := hj
        exact Or.inl ⟨⟨b, hbj, hx' b hb⟩, y3 j⟩
      · right
        show |y j| = 1
        rw [y1 j hj]
        exact hs' j
    · show -1 < S.sign c j * y j
      linarith [y2 j]
    · show |y (r b)| < 1
      rw [y0 b hb, abs_zero]
      exact zero_lt_one
  · refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun j => ?_)
    have h1 : Continuous fun q : ℝ × Z × (J → ℝ) => 1 - q.1 := continuous_const.sub continuous_fst
    have h2 : Continuous fun q : ℝ × Z × (J → ℝ) => q.2.2 j :=
      (continuous_apply j : Continuous fun a : J → ℝ => a j).comp
        (continuous_snd.comp continuous_snd)
    have h3 : Continuous fun q : ℝ × Z × (J → ℝ) => q.1 * y j := continuous_fst.mul continuous_const
    exact (h1.mul h2).add h3
  · rintro ⟨t, x, z⟩ ⟨ht, hp1, hp2, hp3⟩
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have ht1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 ht.2
    refine ⟨fun j => ?_, fun j => ?_, fun b hb => ⟨(hp3 b hb).1, ?_⟩⟩
    · by_cases hj : x ∈ colour r E j
      · left
        refine ⟨hj, ?_⟩
        show |(1 - t) * z j + t * y j| ≤ 1
        have h1 : |z j| ≤ 1 := by
          rcases hp1 j with h1 | h1
          · exact h1.2
          · exact le_of_eq h1
        obtain ⟨h2, h3⟩ := abs_le.1 h1
        obtain ⟨h4, h5⟩ := abs_le.1 (y3 j)
        refine abs_le.2 ⟨?_, ?_⟩
        · nlinarith [mul_nonneg ht1 (show (0 : ℝ) ≤ z j + 1 by linarith),
            mul_nonneg ht0 (show (0 : ℝ) ≤ y j + 1 by linarith)]
        · nlinarith [mul_nonneg ht1 (sub_nonneg.2 h3), mul_nonneg ht0 (sub_nonneg.2 h5)]
      · right
        have h1 : |z j| = 1 := (hp1 j).resolve_left fun h1 => hj h1.1
        have h2 : z j = S.sign c j := eq_of_neg_one_lt (S.sign_eq c j) h1 (hp2 j)
        have h3 : y j = S.sign c j := y1 j fun ⟨b, hb, hbj⟩ => hj ⟨b, hbj, (hp3 b hb).1⟩
        show |(1 - t) * z j + t * y j| = 1
        have h4 : (1 - t) * z j + t * y j = S.sign c j := by
          rw [h2, h3]
          ring
        rw [h4]
        exact hs' j
    · show -1 < S.sign c j * ((1 - t) * z j + t * y j)
      have h1 : -1 < S.sign c j * z j := hp2 j
      have h2 := y2 j
      have h3 : S.sign c j * ((1 - t) * z j + t * y j) =
          (1 - t) * (S.sign c j * z j) + t * (S.sign c j * y j) := by ring
      rw [h3]
      rcases ht0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith [mul_nonneg ht1 (show (0 : ℝ) ≤ S.sign c j * z j + 1 by linarith),
          mul_nonneg ht0 h2]
    · show |(1 - t) * z (r b) + t * y (r b)| < 1
      have h1 : |z (r b)| < 1 := (hp3 b hb).2
      rw [y0 b hb, mul_zero, add_zero, abs_mul, abs_of_nonneg ht1]
      nlinarith [mul_nonneg ht0 (abs_nonneg (z (r b)))]
  · show (1 - (0 : ℝ)) * p.2 j + 0 * y j = p.2 j
    ring
  · show (1 - (1 : ℝ)) * p.2 j + 1 * y j = y j
    ring
variable (S) in
def collar (c : C) (τ : Finset B) : Set (Cover S) :=
  chart S c '' {m | ∀ b ∈ τ, b ∈ letters r E m.1.1}
theorem collar_empty (c : C) : collar S c ∅ = range (chart S c) := by
  have h1 : {m : halfOf S c | ∀ b ∈ (∅ : Finset B), b ∈ letters r E m.1.1} = univ :=
    eq_univ_of_forall fun m b hb => absurd hb (Finset.notMem_empty b)
  rw [collar, h1, image_univ]
theorem isOpen_collar [TopologicalSpace Z] [Finite J] (h : IsLift r E) (c : C) (τ : Finset B) :
    IsOpen (collar S c τ) := by
  refine (isOpenEmbedding_chart h c).isOpenMap _ ?_
  have h1 : {m : halfOf S c | ∀ b ∈ τ, b ∈ letters r E m.1.1} =
      ⋂ b ∈ τ, {m : halfOf S c | b ∈ letters r E m.1.1} := by
    ext m
    exact ⟨fun hm => mem_iInter₂.2 hm, fun hm => mem_iInter₂.1 hm⟩
  rw [h1]
  exact isOpen_biInter_finset fun b _ => (h.isOpen_letter b).preimage continuous_subtype_val
theorem weaklyContractible_collar [TopologicalSpace Z] [Finite J] (h : IsLift r E) (c : C)
    (τ : Finset B)
    (hτ : ∀ a ∈ τ, ∀ b ∈ τ, a ≠ b → Meet E a b) : WeaklyContractible (collar S c τ) := by
  refine WeaklyContractible.image ?_ (isOpenEmbedding_chart h c).isInducing
  have he : IsInducing (fun m : halfOf S c => m.1.1) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  refine WeaklyContractible.of_image he ?_
  have h1 : (fun m : halfOf S c => m.1.1) '' {m | ∀ b ∈ τ, b ∈ letters r E m.1.1} =
      {p : Z × (J → ℝ) | p ∈ Reflected (colour r E) ∧ (∀ j, -1 < S.sign c j * p.2 j) ∧
        ∀ b ∈ τ, b ∈ letters r E p} := by
    ext p
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨m.1.2, m.2, hm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨p, h1⟩, h2⟩, h3, rfl⟩
  rw [h1]
  exact weaklyContractible_model h c τ hτ
variable (S) in
def region (T : Finset C) : Set (Cover S) := ⋃ c ∈ T, range (chart S c)
theorem isOpen_region [TopologicalSpace Z] [Finite J] (h : IsLift r E) (T : Finset C) :
    IsOpen (region S T) :=
  isOpen_biUnion fun c _ => (isOpenEmbedding_chart h c).isOpen_range
theorem region_eq_union [DecidableEq C] {T : Finset C} {g : C} (hg : g ∈ T) :
    region S T = region S (T.erase g) ∪ range (chart S g) := by
  ext u
  constructor
  · intro hu
    obtain ⟨c, hc, hu'⟩ := mem_iUnion₂.1 hu
    by_cases hcg : c = g
    · right
      rwa [hcg] at hu'
    · exact Or.inl (mem_iUnion₂.2 ⟨c, Finset.mem_erase.2 ⟨hcg, hc⟩, hu'⟩)
  · rintro (hu | hu)
    · obtain ⟨c, hc, hu'⟩ := mem_iUnion₂.1 hu
      exact mem_iUnion₂.2 ⟨c, Finset.mem_of_mem_erase hc, hu'⟩
    · exact mem_iUnion₂.2 ⟨g, hg, hu⟩
theorem region_inter [DecidableEq C] {T : Finset C}
    (hT : ∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T) {g : C} (hg : g ∈ T)
    (hmax : ∀ c ∈ T, S.len c ≤ S.len g) :
    region S (T.erase g) ∩ range (chart S g) =
      ⋃ b : {b // S.len (S.act b g) < S.len g}, collar S g {b.1} := by
  ext u
  constructor
  · rintro ⟨hu, ⟨m, rfl⟩⟩
    obtain ⟨c, hc, ⟨m', hm'⟩⟩ := mem_iUnion₂.1 hu
    obtain ⟨hcg, hcT⟩ := Finset.mem_erase.1 hc
    have h1 : mk S ⟨g, m⟩ = mk S ⟨c, m'⟩ := hm'.symm
    have h2 : S.Orbit (letters r E m.1.1) g c := (mk_eq_iff.1 h1).2
    obtain ⟨b, hb, hbg⟩ := h2.exists_descent (letters_meet m.1.1) hcg (hmax c hcT)
    refine mem_iUnion.2 ⟨⟨b, hbg⟩, m, fun a ha => ?_, rfl⟩
    rw [Finset.mem_singleton.1 ha]
    exact hb
  · intro hu
    obtain ⟨⟨b, hbg⟩, m, hm, rfl⟩ := mem_iUnion.1 hu
    have hb : b ∈ letters r E m.1.1 := hm b (Finset.mem_singleton_self b)
    have ho : S.Orbit (letters r E m.1.1) g (S.act b g) := ChamberSystem.orbit_act hb g
    refine ⟨mem_iUnion₂.2 ⟨S.act b g, Finset.mem_erase.2 ⟨fun h1 => ?_, hT g hg b hbg⟩,
      ⟨m.1, half_of_orbit m.2 ho⟩, mk_eq_iff.2 ⟨rfl, ho.symm⟩⟩, mem_range_self m⟩
    rw [h1] at hbg
    exact lt_irrefl _ hbg
theorem iInter_collar [DecidableEq B] (g : C) {P : B → Prop} (t : Finset {b // P b})
    (ht : t.Nonempty) : ⋂ b ∈ t, collar S g {b.1} = collar S g (t.image Subtype.val) := by
  ext u
  constructor
  · intro hu
    obtain ⟨b₀, hb₀⟩ := ht
    obtain ⟨m, _, hmu⟩ := mem_iInter₂.1 hu b₀ hb₀
    refine ⟨m, fun b hb => ?_, hmu⟩
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨m', hm', hmu'⟩ := mem_iInter₂.1 hu b' hb'
    have h1 : m' = m := chart_injective g (hmu'.trans hmu.symm)
    rw [← h1]
    exact hm' b'.1 (Finset.mem_singleton_self _)
  · rintro ⟨m, hm, rfl⟩
    refine mem_iInter₂.2 fun b hb => ⟨m, fun a ha => ?_, rfl⟩
    rw [Finset.mem_singleton.1 ha]
    exact hm b.1 (Finset.mem_image_of_mem _ hb)
theorem weaklyContractible_region [TopologicalSpace Z] [Finite J] (h : IsLift r E) :
    ∀ n : ℕ, ∀ T : Finset C,
    T.card = n → T.Nonempty → (∀ d ∈ T, ∀ b, S.len (S.act b d) < S.len d → S.act b d ∈ T) →
      WeaklyContractible (region S T) := by
  classical
  intro n
  induction n with
  | zero => exact fun T hT hne _ => absurd (Finset.card_eq_zero.1 hT) hne.ne_empty
  | succ n ih =>
    intro T hT hne hcl
    obtain ⟨g, hg, hmax⟩ := T.exists_max_image S.len hne
    have h1 : WeaklyContractible (range (chart S g)) := by
      rw [← collar_empty]
      exact weaklyContractible_collar h g ∅ fun a ha => absurd ha (Finset.notMem_empty a)
    rw [region_eq_union hg]
    by_cases hT' : (T.erase g).Nonempty
    · have h2 : WeaklyContractible (region S (T.erase g)) := by
        refine ih (T.erase g) ?_ hT' fun d hd b hb => ?_
        · rw [Finset.card_erase_of_mem hg, hT]
          rfl
        · have hd' := Finset.mem_of_mem_erase hd
          refine Finset.mem_erase.2 ⟨fun h3 => ?_, hcl d hd' b hb⟩
          rw [h3] at hb
          exact absurd (hmax d hd') (not_le.2 hb)
      refine WeaklyContractible.union (isOpen_region h _) (isOpenEmbedding_chart h g).isOpen_range
        h2 h1 ?_
      rw [region_inter hcl hg hmax]
      have h3 : S.len g ≠ 0 := by
        intro h3
        obtain ⟨c, hc⟩ := hT'
        obtain ⟨hcg, hcT⟩ := Finset.mem_erase.1 hc
        exact hcg (S.eq_of_len_eq_zero c g (Nat.le_zero.1 ((hmax c hcT).trans h3.le)) h3)
      haveI : Nonempty {b // S.len (S.act b g) < S.len g} := by
        obtain ⟨b, hb⟩ := S.exists_descent g h3
        exact ⟨⟨b, hb⟩⟩
      refine WeaklyContractible.iUnion _ (fun b => isOpen_collar h g {b.1}) fun t ht => ?_
      rw [iInter_collar g t ht]
      refine weaklyContractible_collar h g _ fun a ha b hb hab => ?_
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', _, rfl⟩ := Finset.mem_image.1 hb
      exact S.adj_of_descents a'.1 b'.1 g a'.2 b'.2 hab
    · have h2 : region S (T.erase g) = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty.1 hT']
        exact eq_empty_of_forall_notMem fun u hu => by
          obtain ⟨c, hc, _⟩ := mem_iUnion₂.1 hu
          exact absurd hc (Finset.notMem_empty c)
      rw [h2, empty_union]
      exact h1
variable (S) in
theorem weaklyContractible_univ [TopologicalSpace Z] [Finite J] [Nonempty C] (h : IsLift r E) :
    WeaklyContractible (univ : Set (Cover S)) := by
  classical
  refine WeaklyContractible.of_compact fun K _ hK => ?_
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c => range (chart S c))
    (fun c => (isOpenEmbedding_chart h c).isOpen_range) fun u _ => by
      obtain ⟨⟨c, m⟩, rfl⟩ := exists_mk u
      exact mem_iUnion.2 ⟨c, m, rfl⟩
  choose T hT hT' using ChamberSystem.exists_finite_closed (S := S)
  obtain ⟨c₀⟩ := ‹Nonempty C›
  refine ⟨region S ((insert c₀ t).biUnion T), subset_univ _, fun u hu => ?_,
    weaklyContractible_region h _ _ rfl
      ⟨c₀, Finset.mem_biUnion.2 ⟨c₀, Finset.mem_insert_self _ _, hT c₀⟩⟩ fun d hd b hb => ?_⟩
  · obtain ⟨c, hc, hu'⟩ := mem_iUnion₂.1 (ht hu)
    exact mem_iUnion₂.2 ⟨c, Finset.mem_biUnion.2 ⟨c, Finset.mem_insert_of_mem hc, hT c⟩, hu'⟩
  · obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.1 hd
    exact Finset.mem_biUnion.2 ⟨c, hc, hT' c d hdc b hb⟩
end Cover
end Cover
structure LiftsCubes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y) : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  lift : ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → Y), Continuous f → ∀ a x, q x = f a →
    ∃ g : (ι → ℝ) → X, Continuous g ∧ g a = x ∧ ∀ z, q (g z) = f z
  const : ∀ (ι : Type) [Fintype ι] (s : Set (ι → ℝ)), IsPreconnected s →
    ∀ g : (ι → ℝ) → X, Continuous g → ∀ y, (∀ z ∈ s, q (g z) = y) → ∀ z ∈ s, ∀ z' ∈ s, g z = g z'
theorem _root_.IsCoveringMap.liftsCubes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsCoveringMap q) (hs : Function.Surjective q) : LiftsCubes q where
  continuous := hq.continuous
  surjective := hs
  lift ι _ f hf a x hx := by
    obtain ⟨g, ⟨hga, hgf⟩, _⟩ := hq.existsUnique_continuousMap_lifts ⟨f, hf⟩ a x hx
    exact ⟨g, g.continuous, hga, fun z => congrFun hgf z⟩
  const ι _ s hs g hg y hy z hz z' hz' := hq.constOn_of_comp hs hg.continuousOn
    (fun a ha a' ha' => (hy a ha).trans (hy a' ha').symm) hz hz'
theorem LiftsCubes.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {q : X → Y} {q' : Y → Z} (hq' : LiftsCubes q') (hq : LiftsCubes q) :
    LiftsCubes (q' ∘ q) where
  continuous := hq'.continuous.comp hq.continuous
  surjective := hq'.surjective.comp hq.surjective
  lift ι _ f hf a x hx := by
    obtain ⟨g, hg, hga, hgf⟩ := hq'.lift ι f hf a (q x) hx
    obtain ⟨k, hk, hka, hkg⟩ := hq.lift ι g hg a x hga.symm
    exact ⟨k, hk, hka, fun z => (congrArg q' (hkg z)).trans (hgf z)⟩
  const ι _ s hs g hg y hy z hz z' hz' :=
    hq.const ι s hs g hg (q (g z)) (fun w hw =>
      hq'.const ι s hs (fun w => q (g w)) (hq.continuous.comp hg) y hy w hw z hz) z hz z' hz'
def reflectedMap {Z W J : Type*} {F : J → Set W} {G : J → Set Z} (p : Z → W)
    (hG : ∀ j, p ⁻¹' F j = G j) (m : Reflected G) : Reflected F :=
  ⟨(p m.1.1, m.1.2), fun j => by
    have h := m.2 j
    rw [← hG j] at h
    exact h⟩
theorem LiftsCubes.reflected {Z W J : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {F : J → Set W} {G : J → Set Z} {p : Z → W} (hp : LiftsCubes p)
    (hG : ∀ j, p ⁻¹' F j = G j) : LiftsCubes (reflectedMap p hG) where
  continuous := ((hp.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  surjective m := by
    obtain ⟨x, hx⟩ := hp.surjective m.1.1
    refine ⟨⟨(x, m.1.2), fun j => ?_⟩, Subtype.ext (Prod.ext hx rfl)⟩
    rw [← hG j]
    show (p x ∈ F j ∧ |m.1.2 j| ≤ 1) ∨ |m.1.2 j| = 1
    rw [hx]
    exact m.2 j
  lift ι _ f hf a x hx := by
    obtain ⟨g, hg, hga, hgf⟩ := hp.lift ι (fun z => (f z).1.1)
      (continuous_fst.comp (continuous_subtype_val.comp hf)) a x.1.1
      (congrArg (fun m : Reflected F => m.1.1) hx)
    refine ⟨fun z => ⟨(g z, (f z).1.2), fun j => ?_⟩,
      (hg.prodMk (continuous_snd.comp (continuous_subtype_val.comp hf))).subtype_mk _,
      Subtype.ext (Prod.ext hga (congrArg (fun m : Reflected F => m.1.2) hx).symm),
      fun z => Subtype.ext (Prod.ext (hgf z) rfl)⟩
    rw [← hG j]
    show (p (g z) ∈ F j ∧ |(f z).1.2 j| ≤ 1) ∨ |(f z).1.2 j| = 1
    rw [hgf z]
    exact (f z).2 j
  const ι _ s hs g hg y hy z hz z' hz' := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact hp.const ι s hs (fun z => (g z).1.1)
        (continuous_fst.comp (continuous_subtype_val.comp hg)) y.1.1
        (fun w hw => congrArg (fun m : Reflected F => m.1.1) (hy w hw)) z hz z' hz'
    · exact congrArg (fun m : Reflected F => m.1.2) ((hy z hz).trans (hy z' hz').symm)
theorem continuousOn_ite_sphere {ι X : Type*} [Fintype ι] [TopologicalSpace X] (i : ι)
    {F G : (ι → ℝ) → X} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ u ∈ sphere (0 : ι → ℝ) 1, u i = 0 → F u = G u) :
    ContinuousOn (fun u => if 0 ≤ u i then F u else G u) (sphere 0 1) := by
  have h1 : ContinuousOn (fun u => if 0 ≤ u i then F u else G u)
      (sphere 0 1 ∩ {u : ι → ℝ | 0 ≤ u i}) := hF.continuousOn.congr fun u hu => if_pos hu.2
  have h2 : ContinuousOn (fun u => if 0 ≤ u i then F u else G u)
      (sphere 0 1 ∩ {u : ι → ℝ | u i ≤ 0}) := by
    refine hG.continuousOn.congr fun u hu => ?_
    by_cases h0 : 0 ≤ u i
    · exact (if_pos h0).trans (h u hu.1 (le_antisymm hu.2 h0))
    · exact if_neg h0
  refine (h1.union_of_isClosed h2 (isClosed_sphere.inter (isClosed_le continuous_const
    (continuous_apply i))) (isClosed_sphere.inter (isClosed_le (continuous_apply i)
      continuous_const))).mono fun u hu => ?_
  rcases le_total 0 (u i) with h0 | h0
  · exact Or.inl ⟨hu, h0⟩
  · exact Or.inr ⟨hu, h0⟩
theorem WeaklyContractible.isPathConnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : WeaklyContractible s) : IsPathConnected s := by
  obtain ⟨x, hx⟩ := hs.1
  refine ⟨x, hx, fun {y} hy => ?_⟩
  have h1 : ContinuousOn (fun u : Unit → ℝ => if 0 ≤ u () then x else y) (sphere 0 1) := by
    refine continuousOn_ite_sphere () continuous_const continuous_const fun u hu h0 => ?_
    have h2 : u = 0 := funext fun _ => h0
    have h3 := mem_sphere_zero_iff_norm.1 hu
    rw [h2, norm_zero] at h3
    exact absurd h3 zero_ne_one
  obtain ⟨g, hg, hgs, hgf⟩ := hs.2 Unit _ h1 fun u _ => by
    show (if 0 ≤ u () then x else y) ∈ s
    split_ifs
    · exact hx
    · exact hy
  have hu : Continuous fun t : I => fun _ : Unit => 1 - 2 * (t : ℝ) :=
    continuous_pi fun _ => continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have hub : ∀ t : I, (fun _ : Unit => 1 - 2 * (t : ℝ)) ∈ closedBall (0 : Unit → ℝ) 1 := by
    intro t
    refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun _ => abs_le.2 ?_)
    show -1 ≤ 1 - 2 * (t : ℝ) ∧ 1 - 2 * (t : ℝ) ≤ 1
    constructor <;> linarith [t.2.1, t.2.2]
  have hus : ∀ t : I, |1 - 2 * (t : ℝ)| = 1 →
      (fun _ : Unit => 1 - 2 * (t : ℝ)) ∈ sphere (0 : Unit → ℝ) 1 := fun t ht =>
    mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hub t))
      ((le_norm_iff_abs zero_lt_one).2 ⟨(), ht.ge⟩))
  refine ⟨⟨⟨fun t : I => g fun _ => 1 - 2 * (t : ℝ), hg.comp_continuous hu hub⟩, ?_, ?_⟩,
    fun t => hgs (hub t)⟩
  · refine (hgf (hus 0 ?_)).trans (if_pos ?_)
    · show |1 - 2 * (0 : ℝ)| = 1
      norm_num
    · show (0 : ℝ) ≤ 1 - 2 * 0
      norm_num
  · refine (hgf (hus 1 ?_)).trans (if_neg ?_)
    · show |1 - 2 * (1 : ℝ)| = 1
      norm_num
    · show ¬ (0 : ℝ) ≤ 1 - 2 * 1
      norm_num
theorem LiftsCubes.subsingleton_homotopyGroup {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : X → Y} (hq : LiftsCubes q) (hX : WeaklyContractible (univ : Set X))
    {k : ℕ} (hk : 2 ≤ k) (y : Y) : Subsingleton (HomotopyGroup.Pi k Y y) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨c, hc, hcb, hcs⟩ : ∃ c : (Fin k → ℝ) → (Fin k → I), Continuous c ∧
      (∀ z, ‖z‖ = 1 → c z ∈ Cube.boundary (Fin k)) ∧
        ∀ t : Fin k → I, c (fun i => 2 * (t i : ℝ) - 1) = t := by
    refine ⟨fun z i => projIcc 0 1 zero_le_one ((z i + 1) / 2), continuous_pi fun i =>
      continuous_projIcc.comp (((continuous_apply i).add continuous_const).div_const 2),
      fun z hz => ?_, fun t => funext fun i => ?_⟩
    · obtain ⟨i, hi⟩ := (le_norm_iff_abs zero_lt_one).1 hz.ge
      refine ⟨i, ?_⟩
      rcases le_abs.1 hi with h | h
      · exact Or.inr (projIcc_of_right_le zero_le_one (by linarith))
      · exact Or.inl (projIcc_of_le_left zero_le_one (by linarith))
    · have h : (2 * (t i : ℝ) - 1 + 1) / 2 = (t i : ℝ) := by ring
      show projIcc 0 1 zero_le_one ((2 * (t i : ℝ) - 1 + 1) / 2) = t i
      rw [h]
      exact projIcc_val zero_le_one (t i)
  obtain ⟨x₀, hx₀⟩ := hq.surjective y
  have hone : (fun _ => 1 : Fin k → ℝ) ∈ sphere (0 : Fin k → ℝ) 1 := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [pi_norm_const, norm_one]
  have hpre : IsPreconnected (sphere (0 : Fin k → ℝ) 1) := by
    refine isPreconnected_sphere ?_ 0 1
    rw [rank_fin_fun]
    have hk' : 1 < k := by omega
    exact_mod_cast hk'
  have hlift : ∀ f : GenLoop (Fin k) Y y, ∃ g : (Fin k → ℝ) → X, Continuous g ∧
      (∀ z, q (g z) = f.1 (c z)) ∧ ∀ z ∈ sphere (0 : Fin k → ℝ) 1, g z = x₀ := by
    intro f
    have h1 : ∀ z ∈ sphere (0 : Fin k → ℝ) 1, f.1 (c z) = y :=
      fun z hz => f.2 (c z) (hcb z (mem_sphere_zero_iff_norm.1 hz))
    obtain ⟨g, hg, hg1, hgf⟩ := hq.lift (Fin k) (fun z => f.1 (c z)) (f.1.continuous.comp hc)
      (fun _ => 1) x₀ (hx₀.trans (h1 _ hone).symm)
    exact ⟨g, hg, hgf, fun z hz => (hq.const (Fin k) _ hpre g hg y
      (fun w hw => (hgf w).trans (h1 w hw)) z hz _ hone).trans hg1⟩
  have key : ∀ f g : GenLoop (Fin k) Y y, GenLoop.Homotopic f g := by
    intro f g
    obtain ⟨F, hF, hFf, hF0⟩ := hlift f
    obtain ⟨G, hG, hGg, hG0⟩ := hlift g
    have htail : Continuous fun (u : Option (Fin k) → ℝ) (i : Fin k) => u (some i) :=
      continuous_pi fun i => continuous_apply (some i)
    have hcont : ContinuousOn (fun u : Option (Fin k) → ℝ =>
        if 0 ≤ u none then F fun i => u (some i) else G fun i => u (some i)) (sphere 0 1) := by
      refine continuousOn_ite_sphere none (hF.comp htail) (hG.comp htail) fun u hu h0 => ?_
      have hu1 := mem_sphere_zero_iff_norm.1 hu
      have h1 : (fun i => u (some i)) ∈ sphere (0 : Fin k → ℝ) 1 := by
        refine mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)
        · exact (norm_le_iff_abs zero_le_one).2 fun i =>
            (norm_le_iff_abs zero_le_one).1 hu1.le (some i)
        · obtain ⟨i, hi⟩ := (le_norm_iff_abs zero_lt_one).1 hu1.ge
          refine (le_norm_iff_abs zero_lt_one).2 ?_
          cases i with
          | none =>
            rw [h0, abs_zero] at hi
            exact absurd hi (not_le.2 zero_lt_one)
          | some i => exact ⟨i, hi⟩
      exact (hF0 _ h1).trans (hG0 _ h1).symm
    obtain ⟨K, hK, _, hKs⟩ := hX.2 (Option (Fin k)) _ hcont fun _ _ => mem_univ _
    let u : I × (Fin k → I) → Option (Fin k) → ℝ :=
      fun p i => i.elim (1 - 2 * (p.1 : ℝ)) fun i => 2 * (p.2 i : ℝ) - 1
    have hu : Continuous u := by
      refine continuous_pi fun i => ?_
      cases i with
      | none =>
        exact continuous_const.sub
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      | some i =>
        exact (continuous_const.mul (continuous_subtype_val.comp
          ((continuous_apply i).comp continuous_snd))).sub continuous_const
    have hub : ∀ p, u p ∈ closedBall (0 : Option (Fin k) → ℝ) 1 := by
      intro p
      refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun i => abs_le.2 ?_)
      cases i with
      | none =>
        show -1 ≤ 1 - 2 * (p.1 : ℝ) ∧ 1 - 2 * (p.1 : ℝ) ≤ 1
        constructor <;> linarith [p.1.2.1, p.1.2.2]
      | some i =>
        show -1 ≤ 2 * (p.2 i : ℝ) - 1 ∧ 2 * (p.2 i : ℝ) - 1 ≤ 1
        constructor <;> linarith [(p.2 i).2.1, (p.2 i).2.2]
    have hus : ∀ p i, |u p i| = 1 → u p ∈ sphere (0 : Option (Fin k) → ℝ) 1 := fun p i hi =>
      mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 (hub p))
        ((le_norm_iff_abs zero_lt_one).2 ⟨i, hi.ge⟩))
    have hval : ∀ p, u p ∈ sphere (0 : Option (Fin k) → ℝ) 1 → K (u p) =
        if 0 ≤ 1 - 2 * (p.1 : ℝ) then F fun i => 2 * (p.2 i : ℝ) - 1
          else G fun i => 2 * (p.2 i : ℝ) - 1 := fun p hp => hKs hp
    refine ⟨{ toFun := fun p => q (K (u p))
              continuous_toFun := hq.continuous.comp (hK.comp_continuous hu hub)
              map_zero_left := fun t => ?_
              map_one_left := fun t => ?_
              prop' := fun t s hs => ?_ }⟩
    · have h1 : |u (0, t) none| = 1 := by
        show |1 - 2 * (0 : ℝ)| = 1
        norm_num
      have h2 : (0 : ℝ) ≤ 1 - 2 * (0 : ℝ) := by norm_num
      have h3 : K (u (0, t)) = F fun i => 2 * (t i : ℝ) - 1 :=
        (hval (0, t) (hus _ none h1)).trans (if_pos h2)
      exact (congrArg q h3).trans ((hFf _).trans (congrArg f.1 (hcs t)))
    · have h1 : |u (1, t) none| = 1 := by
        show |1 - 2 * (1 : ℝ)| = 1
        norm_num
      have h2 : ¬ (0 : ℝ) ≤ 1 - 2 * (1 : ℝ) := by norm_num
      have h3 : K (u (1, t)) = G fun i => 2 * (t i : ℝ) - 1 :=
        (hval (1, t) (hus _ none h1)).trans (if_neg h2)
      exact (congrArg q h3).trans ((hGg _).trans (congrArg g.1 (hcs t)))
    · obtain ⟨i, hi⟩ := hs
      have h1 : |2 * (s i : ℝ) - 1| = 1 := by
        rcases hi with hi | hi
        · have h2 : (s i : ℝ) = 0 := congrArg Subtype.val hi
          rw [h2]
          norm_num
        · have h2 : (s i : ℝ) = 1 := congrArg Subtype.val hi
          rw [h2]
          norm_num
      have h2 : (fun i => 2 * (s i : ℝ) - 1) ∈ sphere (0 : Fin k → ℝ) 1 := by
        refine mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)
        · refine (norm_le_iff_abs zero_le_one).2 fun j => abs_le.2 ?_
          show -1 ≤ 2 * (s j : ℝ) - 1 ∧ 2 * (s j : ℝ) - 1 ≤ 1
          constructor <;> linarith [(s j).2.1, (s j).2.2]
        · exact (le_norm_iff_abs zero_lt_one).2 ⟨i, h1.ge⟩
      have h3 : K (u (t, s)) = x₀ := by
        refine (hval (t, s) (hus _ (some i) h1)).trans ?_
        split_ifs
        · exact hF0 _ h2
        · exact hG0 _ h2
      exact (congrArg q h3).trans (hx₀.trans (f.2 s ⟨i, hi⟩).symm)
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := Quotient.exists_rep a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep b
  exact Quotient.sound (key f g)
section Main
universe uW uZ uJ uB
variable {W : Type uW} {Z : Type uZ} {J : Type uJ} {B : Type uB} [TopologicalSpace W]
  [TopologicalSpace Z] [Finite J] {F : J → Set W} {p : Z → W} {r : B → J} {E : B → Set Z}
theorem exists_liftsCubes_reflected (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hr : Function.Surjective r) (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E) :
    ∃ (X : Type (max uZ uJ uB)) (_ : TopologicalSpace X) (q : X → Reflected F),
      LiftsCubes q ∧ WeaklyContractible (univ : Set X) := by
  obtain ⟨S⟩ := exists_chamberSystem r (Meet E) meet_irrefl meet_symm
  haveI : Nonempty {P : Pile B J // Pile.Reach r (Meet E) P} := ⟨⟨_, Pile.Reach.nil⟩⟩
  exact ⟨Cover S, inferInstance, reflectedMap p hE ∘ Cover.proj S,
    ((hp.liftsCubes hps).reflected hE).comp
      ((Cover.isCoveringMap_proj h).liftsCubes (Cover.proj_surjective hr)),
    Cover.weaklyContractible_univ S h⟩
theorem subsingleton_homotopyGroup_reflected (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hr : Function.Surjective r) (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E)
    {k : ℕ} (hk : 2 ≤ k) (m : Reflected F) :
    Subsingleton (HomotopyGroup.Pi k (Reflected F) m) := by
  obtain ⟨X, _, q, hq, hX⟩ := exists_liftsCubes_reflected hp hps hr hE h
  exact hq.subsingleton_homotopyGroup hX hk m
theorem pathConnectedSpace_reflected (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hr : Function.Surjective r) (hE : ∀ j, p ⁻¹' F j = colour r E j) (h : IsLift r E) :
    PathConnectedSpace (Reflected F) := by
  obtain ⟨X, _, q, hq, hX⟩ := exists_liftsCubes_reflected hp hps hr hE h
  rw [pathConnectedSpace_iff_univ, ← hq.surjective.range_eq, ← image_univ]
  exact hX.isPathConnected.image hq.continuous
end Main
end GroupApproximation.Aspherical
end
section
namespace GroupApproximation.Aspherical
open Set Metric Topology Filter
open scoped unitInterval
section Components
variable {Z J : Type*} [TopologicalSpace Z]
def Lift (G : J → Set Z) : Type _ :=
  {b : J × Set Z // ∃ z ∈ G b.1, b.2 = pathComponentIn (G b.1) z}
def Lift.index {G : J → Set Z} (b : Lift G) : J := b.1.1
def Lift.carrier {G : J → Set Z} (b : Lift G) : Set Z := b.1.2
theorem Lift.carrier_eq {G : J → Set Z} {b : Lift G} {x : Z} (hx : x ∈ b.carrier) :
    b.carrier = pathComponentIn (G b.index) x := by
  obtain ⟨z, _, h⟩ := b.2
  have h1 : b.carrier = pathComponentIn (G b.index) z := h
  rw [h1] at hx ⊢
  exact (pathComponentIn_congr hx).symm
theorem Lift.carrier_subset {G : J → Set Z} (b : Lift G) : b.carrier ⊆ G b.index := by
  obtain ⟨z, _, h⟩ := b.2
  have h1 : b.carrier = pathComponentIn (G b.index) z := h
  rw [h1]
  exact pathComponentIn_subset
theorem Lift.colour_eq (G : J → Set Z) (j : J) :
    colour (Lift.index : Lift G → J) Lift.carrier j = G j := by
  ext x
  constructor
  · rintro ⟨b, hb, hx⟩
    rw [← hb]
    exact b.carrier_subset hx
  · exact fun hx => ⟨⟨(j, pathComponentIn (G j) x), x, hx, rfl⟩, rfl, mem_pathComponentIn_self hx⟩
theorem Lift.index_surjective {G : J → Set Z} (hG : ∀ j, (G j).Nonempty) :
    Function.Surjective (Lift.index : Lift G → J) := fun j => by
  obtain ⟨x, hx⟩ := hG j
  exact ⟨⟨(j, pathComponentIn (G j) x), x, hx, rfl⟩, rfl⟩
theorem isLift_components {G : J → Set Z} (hZ : WeaklyContractible (univ : Set Z))
    (hloc : ∀ j, ∀ z ∈ G j, ∀ᶠ z' in 𝓝 z, z' ∈ G j → JoinedIn (G j) z z')
    (hcomp : ∀ s : Finset J, s.Nonempty → ∀ z ∈ ⋂ j ∈ s, G j,
      WeaklyContractible (pathComponentIn (⋂ j ∈ s, G j) z))
    (htop : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty) →
      ∃ i ∈ s, ∀ t ⊆ s, i ∈ t → ∀ z ∈ G i,
        IsPathConnected (pathComponentIn (G i) z ∩ ⋂ j ∈ t, G j)) :
    IsLift (Lift.index : Lift G → J) Lift.carrier where
  eq_of_mem a b x hab ha hb := by
    have h1 : a.1.2 = b.1.2 := by
      have h2 := Lift.carrier_eq ha
      have h3 := Lift.carrier_eq hb
      rw [hab] at h2
      exact h2.trans h3.symm
    exact Subtype.ext (Prod.ext hab h1)
  nhds b x hx := by
    have hx' : x ∈ G b.index := b.carrier_subset hx
    filter_upwards [hloc b.index x hx'] with x' h1 h2
    rw [Lift.colour_eq] at h2
    rw [Lift.carrier_eq hx]
    exact h1 h2
  contractible τ hτ := by
    classical
    rcases τ.eq_empty_or_nonempty with hτ0 | hτ0
    · have h1 : (⋂ b ∈ τ, Lift.carrier b) = (univ : Set Z) := by
        rw [hτ0]
        exact eq_univ_of_forall fun z => mem_iInter₂.2 fun b hb => absurd hb (Finset.notMem_empty b)
      rw [h1]
      exact hZ
    have hmeet : ∀ a ∈ τ, ∀ b ∈ τ, (Lift.carrier a ∩ Lift.carrier b).Nonempty := by
      intro a ha b hb
      by_cases hab : a = b
      · obtain ⟨z, hz, h⟩ := a.2
        have h1 : a.carrier = pathComponentIn (G a.index) z := h
        refine ⟨z, ?_⟩
        rw [← hab, inter_self, h1]
        exact mem_pathComponentIn_self hz
      · exact (hτ a ha b hb hab).2
    obtain ⟨s, hs⟩ : ∃ s : Finset J, s = τ.image Lift.index := ⟨_, rfl⟩
    have hsne : s.Nonempty := by
      rw [hs]
      exact hτ0.image _
    obtain ⟨i, hi, hit⟩ := htop s hsne fun j hj k hk => by
      rw [hs] at hj hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hk
      exact (hmeet a ha b hb).mono (inter_subset_inter a.carrier_subset b.carrier_subset)
    have hi' := hi
    rw [hs] at hi'
    obtain ⟨b₀, hb₀, hbi⟩ := Finset.mem_image.1 hi'
    have hpc : ∀ t ⊆ s, i ∈ t → IsPathConnected (b₀.carrier ∩ ⋂ j ∈ t, G j) := by
      intro t ht hi0
      obtain ⟨z, hz, h⟩ := b₀.2
      have h1 : b₀.carrier = pathComponentIn (G b₀.index) z := h
      have hz' : z ∈ G b₀.index := hz
      rw [h1, hbi]
      rw [hbi] at hz'
      exact hit t ht hi0 z hz'
    have h1 : (⋂ b ∈ τ, Lift.carrier b) = b₀.carrier ∩ ⋂ j ∈ s, G j := by
      ext z
      constructor
      · intro hz
        refine ⟨mem_iInter₂.1 hz b₀ hb₀, mem_iInter₂.2 fun j hj => ?_⟩
        rw [hs] at hj
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hj
        exact b.carrier_subset (mem_iInter₂.1 hz b hb)
      · rintro ⟨hz0, hz1⟩
        refine mem_iInter₂.2 fun b hb => ?_
        have hbs : b.index ∈ s := by
          rw [hs]
          exact Finset.mem_image_of_mem _ hb
        obtain ⟨w, hw0, hw⟩ := hmeet b₀ hb₀ b hb
        have h2 : ({i, b.index} : Finset J) ⊆ s := by
          intro j hj
          rcases Finset.mem_insert.1 hj with h3 | h3
          · rwa [h3]
          · rwa [Finset.mem_singleton.1 h3]
        have h3 := hpc {i, b.index} h2 (Finset.mem_insert_self _ _)
        have h4 : w ∈ b₀.carrier ∩ ⋂ j ∈ ({i, b.index} : Finset J), G j := by
          refine ⟨hw0, mem_iInter₂.2 fun j hj => ?_⟩
          rcases Finset.mem_insert.1 hj with h5 | h5
          · rw [h5, ← hbi]
            exact b₀.carrier_subset hw0
          · rw [Finset.mem_singleton.1 h5]
            exact b.carrier_subset hw
        have h5 : z ∈ b₀.carrier ∩ ⋂ j ∈ ({i, b.index} : Finset J), G j :=
          ⟨hz0, mem_iInter₂.2 fun j hj => mem_iInter₂.1 hz1 j (h2 hj)⟩
        rw [Lift.carrier_eq hw]
        show JoinedIn (G b.index) w z
        exact (h3.joinedIn w h4 z h5).mono fun y hy =>
          mem_iInter₂.1 hy.2 b.index (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h2 := hpc s (Finset.Subset.refl s) hi
    obtain ⟨z, hz⟩ := h2.nonempty
    have h3 : b₀.carrier ∩ ⋂ j ∈ s, G j = pathComponentIn (⋂ j ∈ s, G j) z := by
      refine Subset.antisymm (h2.subset_pathComponentIn hz inter_subset_right) fun y hy => ⟨?_, ?_⟩
      · rw [Lift.carrier_eq hz.1]
        have hy' : JoinedIn (⋂ j ∈ s, G j) z y := hy
        show JoinedIn (G b₀.index) z y
        refine hy'.mono fun x hx => ?_
        rw [hbi]
        exact mem_iInter₂.1 hx i hi
      · exact pathComponentIn_subset hy
    rw [h1, h3]
    exact hcomp s hsne z hz.2
theorem isLift_of_order [PartialOrder J] {G : J → Set Z} (hZ : WeaklyContractible (univ : Set Z))
    (hloc : ∀ j, ∀ z ∈ G j, ∀ᶠ z' in 𝓝 z, z' ∈ G j → JoinedIn (G j) z z')
    (hord : ∀ i j, (G i ∩ G j).Nonempty → i ≤ j ∨ j ≤ i)
    (hlift : ∀ (j : J) (s : Finset J), (∀ i ∈ s, i ≤ j) → (∀ i ∈ s, ∀ i' ∈ s, i ≤ i' ∨ i' ≤ i) →
      ∀ x ∈ G j, WeaklyContractible {z | z ∈ connectedComponentIn (G j) x ∧ ∀ i ∈ s, z ∈ G i}) :
    IsLift (Lift.index : Lift G → J) Lift.carrier := by
  have hcc : ∀ j, ∀ x ∈ G j, connectedComponentIn (G j) x = pathComponentIn (G j) x := by
    intro j x hx
    have h1 := (hlift j ∅ (fun i hi => absurd hi (Finset.notMem_empty i))
      (fun i hi => absurd hi (Finset.notMem_empty i)) x hx).isPathConnected
    have h2 : {z | z ∈ connectedComponentIn (G j) x ∧ ∀ i ∈ (∅ : Finset J), z ∈ G i} =
        connectedComponentIn (G j) x := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
    rw [h2] at h1
    refine Subset.antisymm (h1.subset_pathComponentIn (mem_connectedComponentIn hx)
      (connectedComponentIn_subset _ _)) ?_
    exact (isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset
  have hmax : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty) →
      ∃ i ∈ s, ∀ j ∈ s, j ≤ i := by
    intro s hs hmeet
    obtain ⟨i, hi⟩ := s.exists_maximal hs
    refine ⟨i, hi.1, fun j hj => ?_⟩
    rcases hord i j (hmeet i hi.1 j hj) with h | h
    · exact hi.2 hj h
    · exact h
  have hwc : ∀ s : Finset J, (∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty) → ∀ i, (∀ j ∈ s, j ≤ i) →
      ∀ z ∈ G i, WeaklyContractible (pathComponentIn (G i) z ∩ ⋂ j ∈ s, G j) := by
    intro s hmeet i hi z hz
    have h1 : pathComponentIn (G i) z ∩ ⋂ j ∈ s, G j =
        {y | y ∈ connectedComponentIn (G i) z ∧ ∀ j ∈ s, y ∈ G j} := by
      rw [hcc i z hz]
      ext y
      exact ⟨fun hy => ⟨hy.1, mem_iInter₂.1 hy.2⟩, fun hy => ⟨hy.1, mem_iInter₂.2 hy.2⟩⟩
    rw [h1]
    exact hlift i s hi (fun j hj k hk => hord j k (hmeet j hj k hk)) z hz
  refine isLift_components hZ hloc (fun s hs z hz => ?_) fun s hs hmeet => ?_
  · have hzs := mem_iInter₂.1 hz
    have hmeet : ∀ i ∈ s, ∀ j ∈ s, (G i ∩ G j).Nonempty := fun i hi j hj => ⟨z, hzs i hi, hzs j hj⟩
    obtain ⟨i, hi, hij⟩ := hmax s hs hmeet
    have h1 := hwc s hmeet i hij z (hzs i hi)
    have h2 : pathComponentIn (⋂ j ∈ s, G j) z = pathComponentIn (G i) z ∩ ⋂ j ∈ s, G j := by
      refine Subset.antisymm (fun y hy => ⟨?_, pathComponentIn_subset hy⟩)
        (h1.isPathConnected.subset_pathComponentIn ⟨mem_pathComponentIn_self (hzs i hi), hz⟩
          inter_subset_right)
      exact pathComponentIn_mono (fun x hx => mem_iInter₂.1 hx i hi) hy
    rw [h2]
    exact h1
  · obtain ⟨i, hi, hij⟩ := hmax s hs hmeet
    exact ⟨i, hi, fun t ht _ z hz => (hwc t (fun j hj k hk => hmeet j (ht hj) k (ht hk)) i
      (fun j hj => hij j (ht hj)) z hz).isPathConnected⟩
end Components
def Incompressible {W : Type*} [TopologicalSpace W] (A : Set W) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : (ι → ℝ) → W), ContinuousOn f (sphere 0 1) →
    MapsTo f (sphere 0 1) A →
      (∃ g : (ι → ℝ) → W, ContinuousOn g (closedBall 0 1) ∧ EqOn g f (sphere 0 1)) →
        ∃ g : (ι → ℝ) → W, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) A ∧
          EqOn g f (sphere 0 1)
theorem exists_retraction_closedBall (ι : Type) [Fintype ι] :
    ∃ ρ : (ι → ℝ) → (ι → ℝ), Continuous ρ ∧ (∀ z, ρ z ∈ closedBall (0 : ι → ℝ) 1) ∧
      ∀ z ∈ closedBall (0 : ι → ℝ) 1, ρ z = z := by
  refine ⟨fun z i => max (-1) (min 1 (z i)), continuous_pi fun i =>
    continuous_const.max (continuous_const.min
      (continuous_apply i : Continuous fun a : ι → ℝ => a i)), fun z => ?_, fun z hz => ?_⟩
  · refine mem_closedBall_zero_iff.2 ((norm_le_iff_abs zero_le_one).2 fun i => abs_le.2 ⟨?_, ?_⟩)
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  · funext i
    obtain ⟨h1, h2⟩ := abs_le.1 ((norm_le_iff_abs zero_le_one).1 (mem_closedBall_zero_iff.1 hz) i)
    show max (-1) (min 1 (z i)) = z i
    rw [min_eq_right h2, max_eq_right h1]
theorem IsPathConnected.exists_extension {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPathConnected A) {ι : Type} [Fintype ι] (hι : Fintype.card ι ≤ 1) (f : (ι → ℝ) → X)
    (hf : MapsTo f (sphere 0 1) A) :
    ∃ g : (ι → ℝ) → X, ContinuousOn g (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) A ∧
      EqOn g f (sphere 0 1) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  rcases isEmpty_or_nonempty ι with hι0 | hι0
  · refine ⟨fun _ => x, continuousOn_const, fun _ _ => hx, fun z hz => ?_⟩
    have h1 : z = 0 := Subsingleton.elim _ _
    have h2 := mem_sphere_zero_iff_norm.1 hz
    rw [h1, norm_zero] at h2
    exact absurd h2 zero_ne_one
  obtain ⟨i⟩ := hι0
  have hsub : ∀ k : ι, k = i := fun k => Fintype.card_le_one_iff.1 hι k i
  have hs : ∀ e : ℝ, |e| = 1 → (fun _ => e : ι → ℝ) ∈ sphere (0 : ι → ℝ) 1 := by
    intro e he
    refine mem_sphere_zero_iff_norm.2 (le_antisymm ?_ ?_)
    · exact (norm_le_iff_abs zero_le_one).2 fun _ => he.le
    · exact (le_norm_iff_abs zero_lt_one).2 ⟨i, he.ge⟩
  obtain ⟨γ, hγ⟩ := hA.joinedIn _ (hf (hs (-1) (by norm_num))) _ (hf (hs 1 (by norm_num)))
  refine ⟨fun z => γ (projIcc 0 1 zero_le_one ((z i + 1) / 2)), ?_, fun z _ => hγ _, fun z hz => ?_⟩
  · have h1 : Continuous fun z : ι → ℝ => (z i + 1) / 2 :=
      ((continuous_apply i : Continuous fun a : ι → ℝ => a i).add continuous_const).div_const 2
    have h2 : Continuous fun e : ℝ => projIcc (0 : ℝ) 1 zero_le_one e := continuous_projIcc
    exact (γ.continuous.comp (h2.comp h1)).continuousOn
  · have h1 : |z i| = 1 := by
      have h2 := mem_sphere_zero_iff_norm.1 hz
      refine le_antisymm ((norm_le_iff_abs zero_le_one).1 h2.le i) ?_
      obtain ⟨k, hk⟩ := (le_norm_iff_abs zero_lt_one).1 h2.ge
      rwa [hsub k] at hk
    show γ (projIcc 0 1 zero_le_one ((z i + 1) / 2)) = f z
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2
    · have h3 : z = fun _ => (1 : ℝ) := funext fun k => by rw [hsub k, h2]
      have h4 : projIcc (0 : ℝ) 1 zero_le_one ((z i + 1) / 2) = 1 :=
        projIcc_of_right_le zero_le_one (by linarith)
      rw [h4, h3]
      exact γ.target
    · have h3 : z = fun _ => (-1 : ℝ) := funext fun k => by rw [hsub k, h2]
      have h4 : projIcc (0 : ℝ) 1 zero_le_one ((z i + 1) / 2) = 0 :=
        projIcc_of_le_left zero_le_one (by linarith)
      rw [h4, h3]
      exact γ.source
section Base
variable {W Z J : Type*} [TopologicalSpace W] [TopologicalSpace Z] {p : Z → W}
theorem weaklyContractible_component (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) {A : Set W} (hA : Incompressible A) {z : Z}
    (hz : p z ∈ A) : WeaklyContractible (pathComponentIn (p ⁻¹' A) z) := by
  have hK : IsPathConnected (pathComponentIn (p ⁻¹' A) z) := isPathConnected_pathComponentIn hz
  refine ⟨hK.nonempty, fun ι _ f hf hfs => ?_⟩
  rcases le_or_gt (Fintype.card ι) 1 with hι | hι
  · exact IsPathConnected.exists_extension hK hι f hfs
  obtain ⟨g₀, hg₀, _, hg₀f⟩ := hZ.2 ι f hf fun _ _ => mem_univ _
  obtain ⟨g₁, hg₁, hg₁A, hg₁f⟩ := hA ι (p ∘ f) (hp.continuous.comp_continuousOn hf)
    (fun u hu => show f u ∈ p ⁻¹' A from pathComponentIn_subset (hfs hu))
    ⟨p ∘ g₀, hp.continuous.comp_continuousOn hg₀, fun u hu => congrArg p (hg₀f hu)⟩
  obtain ⟨ρ, hρ, hρb, hρe⟩ := exists_retraction_closedBall ι
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have ha : (fun _ => 1 : ι → ℝ) ∈ sphere (0 : ι → ℝ) 1 := by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [pi_norm_const, norm_one]
  have ha1 : p (f fun _ => 1) = g₁ (ρ fun _ => 1) := by
    rw [hρe _ (sphere_subset_closedBall ha)]
    exact (hg₁f ha).symm
  obtain ⟨k, hk, hka, hkg⟩ := (hp.liftsCubes hps).lift ι (fun u => g₁ (ρ u))
    (hg₁.comp_continuous hρ hρb) (fun _ => 1) (f fun _ => 1) ha1
  have hkf : EqOn k f (sphere 0 1) := by
    refine hp.eqOn_of_comp_eqOn (isPreconnected_sphere ?_ 0 1) hk.continuousOn hf
      (fun u hu => ?_) ha hka
    · rw [rank_fun']
      exact_mod_cast hι
    · show p (k u) = p (f u)
      rw [hkg u, hρe u (sphere_subset_closedBall hu)]
      exact hg₁f hu
  refine ⟨k, hk.continuousOn, ?_, hkf⟩
  have h1 : IsPathConnected (k '' closedBall (0 : ι → ℝ) 1) :=
    ((convex_closedBall (0 : ι → ℝ) 1).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one⟩).image hk
  have h2 : k '' closedBall (0 : ι → ℝ) 1 ⊆ p ⁻¹' A := by
    rintro _ ⟨u, hu, rfl⟩
    show p (k u) ∈ A
    rw [hkg u]
    exact hg₁A (hρb u)
  have h3 := h1.subset_pathComponentIn (mem_image_of_mem k (sphere_subset_closedBall ha)) h2
  rw [hka, pathComponentIn_congr (hfs ha)] at h3
  exact fun u hu => h3 (mem_image_of_mem k hu)
def LocallyJoined (A : Set W) : Prop :=
  ∀ w ∈ A, ∀ U ∈ 𝓝 w, ∃ V ∈ 𝓝 w, ∀ w' ∈ V, w' ∈ A → JoinedIn (A ∩ U) w w'
theorem LocallyJoined.eventually_preimage (hp : IsCoveringMap p) {A : Set W} (hA : LocallyJoined A)
    {z : Z} (hz : p z ∈ A) : ∀ᶠ z' in 𝓝 z, z' ∈ p ⁻¹' A → JoinedIn (p ⁻¹' A) z z' := by
  obtain ⟨e, hze, he⟩ := hp.isLocalHomeomorph z
  have hpe : ∀ y, p y = e y := fun y => congrFun he y
  have hz1 : p z ∈ e.target := by
    rw [hpe]
    exact e.map_source hze
  obtain ⟨V, hV, hVA⟩ := hA (p z) hz e.target (e.open_target.mem_nhds hz1)
  filter_upwards [e.open_source.mem_nhds hze, hp.continuous.continuousAt.preimage_mem_nhds hV]
    with z' h2 h3 h4
  have h7 := (hVA (p z') h3 h4).map_continuousOn (f := e.symm)
    (e.continuousOn_symm.mono inter_subset_right)
  have h8 : e.symm (p z) = z := by
    rw [hpe]
    exact e.left_inv hze
  have h9 : e.symm (p z') = z' := by
    rw [hpe]
    exact e.left_inv h2
  rw [h8, h9] at h7
  refine h7.mono ?_
  rintro _ ⟨y, ⟨hy, hye⟩, rfl⟩
  show p (e.symm y) ∈ A
  rw [hpe, e.right_inv hye]
  exact hy
theorem exists_lift_path (hp : IsCoveringMap p) {x y : W} (γ : Path x y) {z : Z} (hz : p z = x) :
    ∃ Γ : Path z ((hp.liftPath γ z (γ.source.trans hz.symm)) 1), ∀ u, p (Γ u) = γ u :=
  ⟨⟨hp.liftPath γ z (γ.source.trans hz.symm), hp.liftPath_zero _ _ _, rfl⟩, fun u =>
    congrFun (hp.liftPath_lifts γ z (γ.source.trans hz.symm)) u⟩
theorem isLift_of_mirrors (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) {F : J → Set W}
    (hloc : ∀ j, LocallyJoined (F j)) (hpath : ∀ j, IsPathConnected (F j))
    (hinc : ∀ s : Finset J, s.Nonempty → (⋂ j ∈ s, F j).Nonempty → Incompressible (⋂ j ∈ s, F j))
    (htop : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) →
      ∃ i ∈ s, ∀ t ⊆ s, i ∈ t → (⋂ j ∈ t, F j).Nonempty ∧
        ∀ x ∈ ⋂ j ∈ t, F j, ∀ y ∈ ⋂ j ∈ t, F j, ∀ γ : Path x y, (∀ u, γ u ∈ F i) →
          ∃ γ' : Path x y, (∀ u, γ' u ∈ ⋂ j ∈ t, F j) ∧ γ.Homotopic γ') :
    IsLift (Lift.index : Lift (fun j => p ⁻¹' F j) → J) Lift.carrier := by
  have hpre : ∀ t : Finset J, (⋂ j ∈ t, p ⁻¹' F j) = p ⁻¹' ⋂ j ∈ t, F j := by
    intro t
    simp only [preimage_iInter]
  refine isLift_components hZ (fun j z hz => ?_) (fun s hs z hz => ?_) fun s hs hmeet => ?_
  · exact (hloc j).eventually_preimage hp hz
  · rw [hpre] at hz ⊢
    exact weaklyContractible_component hp hps hZ (hinc s hs ⟨p z, hz⟩) hz
  · obtain ⟨i, hi, hit⟩ := htop s hs fun j hj k hk => by
      obtain ⟨z, hz1, hz2⟩ := hmeet j hj k hk
      exact ⟨p z, hz1, hz2⟩
    refine ⟨i, hi, fun t ht hi0 z hz => ?_⟩
    obtain ⟨⟨w, hw⟩, hmove⟩ := hit t ht hi0
    rw [hpre]
    have hsub : p ⁻¹' (⋂ j ∈ t, F j) ⊆ p ⁻¹' F i := fun y hy => mem_iInter₂.1 hy i hi0
    obtain ⟨γ, hγ⟩ := (hpath i).joinedIn (p z) hz w (mem_iInter₂.1 hw i hi0)
    obtain ⟨Γ, hΓ⟩ := exists_lift_path hp γ rfl
    obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = (hp.liftPath γ z (γ.source.trans rfl)) 1 := ⟨_, rfl⟩
    have hpz₁ : p z₁ = w := by
      have h1 := hΓ 1
      rw [Γ.target, γ.target] at h1
      rw [hz₁]
      exact h1
    have hz₁C : JoinedIn (p ⁻¹' F i) z z₁ := by
      rw [hz₁]
      exact ⟨Γ, fun u => by
        show p (Γ u) ∈ F i
        rw [hΓ u]
        exact hγ u⟩
    refine ⟨z₁, ⟨hz₁C, ?_⟩, fun {z₂} hz₂ => ?_⟩
    · show p z₁ ∈ ⋂ j ∈ t, F j
      rw [hpz₁]
      exact hw
    obtain ⟨Δ, hΔ⟩ : JoinedIn (p ⁻¹' F i) z₁ z₂ := hz₁C.symm.trans hz₂.1
    have hz₁A : p z₁ ∈ ⋂ j ∈ t, F j := by
      rw [hpz₁]
      exact hw
    obtain ⟨δ, hδ, hhom⟩ := hmove (p z₁) hz₁A (p z₂) hz₂.2 (Δ.map hp.continuous) fun u => hΔ u
    have h1 : hp.liftPath (Δ.map hp.continuous) z₁ (Δ.map hp.continuous).source =
        (Δ : C(I, Z)) :=
      ((hp.eq_liftPath_iff' (Δ.map hp.continuous).source).2 ⟨rfl, Δ.source⟩).symm
    have h2 := hp.liftPath_apply_one_eq_of_homotopicRel hhom z₁ (Δ.map hp.continuous).source δ.source
    obtain ⟨Λ, hΛ⟩ := exists_lift_path hp δ rfl
    have h3 : (hp.liftPath δ z₁ (δ.source.trans rfl)) 1 = z₂ := by
      have h4 := congrArg (fun G : C(I, Z) => G 1) h1
      exact h2.symm.trans (h4.trans Δ.target)
    have hΛA : range Λ ⊆ p ⁻¹' ⋂ j ∈ t, F j := by
      rintro _ ⟨u, rfl⟩
      show p (Λ u) ∈ ⋂ j ∈ t, F j
      rw [hΛ u]
      exact hδ u
    haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1)).isPathConnected
        ⟨0, left_mem_Icc.2 zero_le_one⟩)
    have h4 : range Λ ⊆ pathComponentIn (p ⁻¹' F i) z := by
      have h5 := (isPathConnected_range Λ.continuous).subset_pathComponentIn
        ⟨0, Λ.source⟩ (hΛA.trans hsub)
      have h6 : z₁ ∈ pathComponentIn (p ⁻¹' F i) z := hz₁C
      rwa [pathComponentIn_congr h6] at h5
    have h5 : JoinedIn (pathComponentIn (p ⁻¹' F i) z ∩ p ⁻¹' ⋂ j ∈ t, F j) z₁
        ((hp.liftPath δ z₁ (δ.source.trans rfl)) 1) :=
      ⟨Λ, fun u => ⟨h4 (mem_range_self u), hΛA (mem_range_self u)⟩⟩
    rwa [h3] at h5
theorem aspherical_reflected [Finite J] (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hZ : WeaklyContractible (univ : Set Z)) {F : J → Set W}
    (hloc : ∀ j, LocallyJoined (F j)) (hpath : ∀ j, IsPathConnected (F j))
    (hinc : ∀ s : Finset J, s.Nonempty → (⋂ j ∈ s, F j).Nonempty → Incompressible (⋂ j ∈ s, F j))
    (htop : ∀ s : Finset J, s.Nonempty → (∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) →
      ∃ i ∈ s, ∀ t ⊆ s, i ∈ t → (⋂ j ∈ t, F j).Nonempty ∧
        ∀ x ∈ ⋂ j ∈ t, F j, ∀ y ∈ ⋂ j ∈ t, F j, ∀ γ : Path x y, (∀ u, γ u ∈ F i) →
          ∃ γ' : Path x y, (∀ u, γ' u ∈ ⋂ j ∈ t, F j) ∧ γ.Homotopic γ') :
    PathConnectedSpace (Reflected F) ∧
      ∀ k : ℕ, 2 ≤ k → ∀ m : Reflected F, Subsingleton (HomotopyGroup.Pi k (Reflected F) m) := by
  have h := isLift_of_mirrors hp hps hZ hloc hpath hinc htop
  have hr : Function.Surjective (Lift.index : Lift (fun j => p ⁻¹' F j) → J) :=
    Lift.index_surjective fun j => (hpath j).nonempty.preimage hps
  have hE : ∀ j, p ⁻¹' F j = colour (Lift.index : Lift (fun j => p ⁻¹' F j) → J) Lift.carrier j :=
    fun j => (Lift.colour_eq (fun j => p ⁻¹' F j) j).symm
  exact ⟨pathConnectedSpace_reflected hp hps hr hE h,
    fun _ hk m => subsingleton_homotopyGroup_reflected hp hps hr hE h hk m⟩
end Base
end GroupApproximation.Aspherical
end

-- 坐标扇与光滑等值集。
section
namespace SmoothCAT
abbrev Cx (V : Type*) := PreAbstractSimplicialComplex V
def Cx.space {V : Type*} [Fintype V] (K : Cx V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}
def body {V W : Type*} [Fintype V] (K : Cx V) (X : V → Cx W) : Set ((V → ℝ) × (W → ℝ)) :=
  {p | p.1 ∈ K.space ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2) ∧
    ∀ t : Finset W, t.Nonempty → (∀ i, i ∈ t ↔ 0 < p.2 i ∧ p.2 i < 2) →
      ∀ v, p.1 v ≠ 0 → t ∈ (X v).faces}
end SmoothCAT
namespace SmoothCAT
open scoped Manifold ContDiff
def HasSmoothStructure (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M

def IsMixed {V W : Type*} (K : Cx V) (X : V → Cx W) (a : V ⊕ W → ℝ) : Prop :=
  ∃ (s : Finset V) (t : Finset W), s ∈ K.faces ∧ (t.Nonempty → ∀ v ∈ s, t ∈ (X v).faces) ∧
    (∀ v, v ∈ s ↔ a (Sum.inl v) ≠ 0) ∧ ∀ i, i ∈ t ↔ a (Sum.inr i) ≠ 0
structure IsFan {V W E : Type*} [Fintype V] [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Cx V)
    (X : V → Cx W) (t : V ⊕ W → E → ℝ) (lam : E → ℝ) (w : V ⊕ W → E) (y : V → E) : Prop where
  lipschitz : ∃ C, (∀ u, LipschitzWith C (t u)) ∧ LipschitzWith C lam
  nonneg : ∀ u p, 0 ≤ t u p
  shift : ∀ (u : V ⊕ W) (p : E) (r : ℝ), 0 < t u p → 0 < t u p + r →
    lam (p + r • w u) = lam p ∧ t u (p + r • w u) = t u p + r ∧
      ∀ u', u' ≠ u → t u' (p + r • w u) = t u' p
  cross : ∀ (v : V) (p : E) (r : ℝ), 0 < t (Sum.inl v) p → 0 < t (Sum.inl v) (p + r • y v) →
    lam (p + r • y v) = lam p + r
  mixed : ∀ (p : E) (v : V), lam p = 0 → 0 < t (Sum.inl v) p →
    IsMixed K X (fun u => t u p) ∧ ∑ u, t u p • w u = p
  coord : ∀ a : V ⊕ W → ℝ, (∀ u, 0 ≤ a u) → IsMixed K X a →
    lam (∑ u, a u • w u) = 0 ∧ ∀ u, t u (∑ u', a u' • w u') = a u
  proper : ∃ C : ℝ, ∀ (p : E) (v : V), 0 < t (Sum.inl v) p → ‖p‖ ≤ C * (|lam p| + ∑ u, t u p)
def BodyOfFan (n : ℕ) : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (K : Cx V) (X : V → Cx W) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : V ⊕ W → E → ℝ) (lam : E → ℝ) (w : V ⊕ W → E) (y : V → E),
    Module.finrank ℝ E = n + 2 → IsFan K X t lam w y → HasSmoothStructure n (body K X)
end SmoothCAT
section
namespace SmoothCAT
namespace Thicken
noncomputable def form {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ k, x k * w k
  map_add' x y := by
    show ∑ k, (x + y) k * w k = ∑ k, x k * w k + ∑ k, y k * w k
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => add_mul (x k) (y k) (w k)
  map_smul' c x := by
    show ∑ k, (c • x) k * w k = c * ∑ k, x k * w k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_assoc c (x k) (w k)
theorem form_apply {ι : Type*} [Fintype ι] (w x : ι → ℝ) : form w x = ∑ k, x k * w k := rfl
section ChainCone
variable {V U J : Type*}
def chainCone (io : V → U) (P : Set (Finset V)) (Q : Set J) (b : J → Finset U) : Set (V ⊕ J → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ (∃ s ∈ P, ∀ v, x (Sum.inl v) ≠ 0 → v ∈ s) ∧
    (∀ j, x (Sum.inr j) ≠ 0 → j ∈ Q ∧ ∀ v, x (Sum.inl v) ≠ 0 → io v ∈ b j) ∧
    ∀ j j', x (Sum.inr j) ≠ 0 → x (Sum.inr j') ≠ 0 → b j ⊆ b j' ∨ b j' ⊆ b j}
theorem chainCone_mono {io : V → U} {P : Set (Finset V)} {Q : Set J} {b : J → Finset U}
    {x y : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) (hy : ∀ k, 0 ≤ y k)
    (h : ∀ k, y k ≠ 0 → x k ≠ 0) : y ∈ chainCone io P Q b := by
  obtain ⟨-, ⟨s, hs, hsx⟩, h1, h2⟩ := hx
  exact ⟨hy, ⟨s, hs, fun v hv => hsx v (h _ hv)⟩, fun j hj => ⟨(h1 j (h _ hj)).1, fun v hv =>
    (h1 j (h _ hj)).2 v (h _ hv)⟩, fun j j' hj hj' => h2 j j' (h _ hj) (h _ hj')⟩
theorem ne_zero_of_sub_single {ι : Type*} [DecidableEq ι] {x : ι → ℝ} {j : ι} {c : ℝ} (h0 : 0 ≤ c)
    (hc : c ≤ x j) {k : ι} (hk : (x - Pi.single j c : ι → ℝ) k ≠ 0) : x k ≠ 0 := by
  intro h
  apply hk
  rw [Pi.sub_apply]
  by_cases e : k = j
  · subst e
    rw [Pi.single_eq_same]
    linarith
  · rw [Pi.single_eq_of_ne e, h, sub_zero]
theorem single_nonneg {ι : Type*} [DecidableEq ι] (j : ι) {c : ℝ} (h0 : 0 ≤ c) (k : ι) :
    0 ≤ (Pi.single j c : ι → ℝ) k := by
  rw [Pi.single_apply]
  split_ifs
  · exact h0
  · exact le_rfl
theorem sub_single_nonneg {ι : Type*} [DecidableEq ι] {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k) {j : ι}
    {c : ℝ} (hc : c ≤ x j) (k : ι) : 0 ≤ (x - Pi.single j c : ι → ℝ) k := by
  rw [Pi.sub_apply]
  by_cases e : k = j
  · subst e
    rw [Pi.single_eq_same]
    linarith
  · rw [Pi.single_eq_of_ne e, sub_zero]
    exact hx k
variable [DecidableEq U]
noncomputable def col (io : V → U) (m : J → U → ℝ) : V ⊕ J → U → ℝ :=
  Sum.elim (fun v u => if io v = u then 1 else 0) m
theorem col_inl_ne_zero {io : V → U} {m : J → U → ℝ} {v : V} {u : U} :
    col io m (Sum.inl v) u ≠ 0 ↔ io v = u := by
  show (if io v = u then (1 : ℝ) else 0) ≠ 0 ↔ io v = u
  by_cases h : io v = u
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
theorem col_inl_of_ne {io : V → U} {m : J → U → ℝ} {v : V} {u : U} (h : io v ≠ u) :
    col io m (Sum.inl v) u = 0 := if_neg h
theorem col_inl_self (io : V → U) (m : J → U → ℝ) (v : V) : col io m (Sum.inl v) (io v) = 1 :=
  if_pos rfl
theorem col_nonneg {io : V → U} {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) (k : V ⊕ J) (u : U) :
    0 ≤ col io m k u := by
  rcases k with v | j
  · show 0 ≤ if io v = u then (1 : ℝ) else 0
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · exact hm j u
variable [Fintype V] [Fintype J]
noncomputable def chainMap (io : V → U) (m : J → U → ℝ) : (V ⊕ J → ℝ) →ₗ[ℝ] (U → ℝ) :=
  LinearMap.pi fun u => form fun k => col io m k u
theorem chainMap_apply (io : V → U) (m : J → U → ℝ) (x : V ⊕ J → ℝ) (u : U) :
    chainMap io m x u = ∑ k, x k * col io m k u := rfl
theorem chainMap_nonneg {io : V → U} {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) {x : V ⊕ J → ℝ}
    (hx : ∀ k, 0 ≤ x k) (u : U) : 0 ≤ chainMap io m x u := by
  rw [chainMap_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (col_nonneg hm k u)
theorem chainMap_ne_zero {io : V → U} {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) {x : V ⊕ J → ℝ}
    (hx : ∀ k, 0 ≤ x k) {u : U} :
    chainMap io m x u ≠ 0 ↔ ∃ k, x k ≠ 0 ∧ col io m k u ≠ 0 := by
  rw [chainMap_apply]
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩
  · rintro ⟨k, h1, h2⟩ h
    exact mul_ne_zero h1 h2 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (hx k) (col_nonneg hm k u)).1 h k (Finset.mem_univ k))
theorem chainMap_single [DecidableEq V] [DecidableEq J] (io : V → U) (m : J → U → ℝ) (j : J) (c : ℝ)
    (u : U) : chainMap io m (Pi.single (Sum.inr j) c) u = c * m j u := by
  rw [chainMap_apply]
  refine (Fintype.sum_eq_single (Sum.inr j) fun k hk => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hk, zero_mul]
  · rw [Pi.single_eq_same]
    rfl
theorem chainMap_io {io : V → U} (hio : Function.Injective io) {m : J → U → ℝ} {x : V ⊕ J → ℝ}
    (hx : ∀ j, x (Sum.inr j) = 0) (v : V) : chainMap io m x (io v) = x (Sum.inl v) := by
  rw [chainMap_apply]
  refine (Fintype.sum_eq_single (Sum.inl v) fun k hk => ?_).trans ?_
  · rcases k with w | j
    · have h : io w ≠ io v := fun e => hk (congrArg Sum.inl (hio e))
      rw [col_inl_of_ne h, mul_zero]
    · rw [hx j, zero_mul]
  · rw [col_inl_self, mul_one]
theorem form_chainMap [Fintype U] (w : U → ℝ) (io : V → U) (m : J → U → ℝ) (x : V ⊕ J → ℝ) :
    form w (chainMap io m x) = ∑ k, x k * form w (col io m k) := by
  have h1 : form w (chainMap io m x) = ∑ u, ∑ k, x k * col io m k u * w u := by
    rw [form_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [chainMap_apply, Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [form_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
theorem exists_top {io : V → U} {P : Set (Finset V)} {Q : Set J} {b : J → Finset U}
    {m : J → U → ℝ} (hm : ∀ j u, 0 ≤ m j u) (hb : ∀ j ∈ Q, ∀ u, m j u ≠ 0 ↔ u ∈ b j)
    {x : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) {j₀ : J} (h0 : x (Sum.inr j₀) ≠ 0) :
    ∃ j ∈ Q, x (Sum.inr j) ≠ 0 ∧ ∀ u, chainMap io m x u ≠ 0 ↔ u ∈ b j := by
  classical
  obtain ⟨hx0, -, hxQ, hxc⟩ := hx
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => x (Sum.inr j) ≠ 0) (fun j => (b j).card)
    ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  have hj' : x (Sum.inr j) ≠ 0 := (Finset.mem_filter.1 hj).2
  have hle : ∀ i, x (Sum.inr i) ≠ 0 → b i ⊆ b j := by
    intro i h1
    rcases hxc i j h1 hj' with h2 | h2
    · exact h2
    · exact (Finset.eq_of_subset_of_card_le h2
        (hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))).ge
  refine ⟨j, (hxQ j hj').1, hj', fun u => ?_⟩
  rw [chainMap_ne_zero hm hx0]
  constructor
  · rintro ⟨v | i, h1, h2⟩
    · rw [← col_inl_ne_zero.1 h2]
      exact (hxQ j hj').2 v h1
    · exact hle i h1 ((hb i (hxQ i h1).1 u).1 h2)
  · intro hu
    exact ⟨Sum.inr j, hj', (hb j (hxQ j hj').1 u).2 hu⟩
end ChainCone
structure IsSlice {V U J : Type*} [Fintype V] [Fintype J] [DecidableEq U] (io : V → U)
    (P : Set (Finset V)) (Q : Set J) (b : J → Finset U) (m : J → U → ℝ) (Z : Set (U → ℝ)) :
    Prop where
  io_inj : Function.Injective io
  empty : ∅ ∈ P
  m_nonneg : ∀ j u, 0 ≤ m j u
  m_ne_zero : ∀ j ∈ Q, ∀ u, m j u ≠ 0 ↔ u ∈ b j
  b_inj : ∀ j ∈ Q, ∀ j' ∈ Q, b j = b j' → j = j'
  nonneg : ∀ z ∈ Z, ∀ u, 0 ≤ z u
  maps : ∀ x ∈ chainCone io P Q b, chainMap io m x ∈ Z
  split : ∀ z ∈ Z, (∃ s ∈ P, ∀ u, z u ≠ 0 → ∃ v ∈ s, io v = u) ∨ ∃ j ∈ Q, ∀ u, z u ≠ 0 ↔ u ∈ b j
  disj : ∀ j ∈ Q, ∀ s ∈ P, ∃ u ∈ b j, ∀ v ∈ s, io v ≠ u
  sub : ∀ z ∈ Z, ∀ j ∈ Q, ∀ c : ℝ, 0 ≤ c → (∀ u, c * m j u ≤ z u) → (fun u => z u - c * m j u) ∈ Z
namespace IsSlice
variable {V U J : Type*} [Fintype V] [Fintype J] [DecidableEq U] {io : V → U} {P : Set (Finset V)}
  {Q : Set J} {b : J → Finset U} {m : J → U → ℝ} {Z : Set (U → ℝ)} (h : IsSlice io P Q b m Z)
include h
theorem inr_eq_zero {x : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) {s : Finset V} (hs : s ∈ P)
    (hz : ∀ u, chainMap io m x u ≠ 0 → ∃ v ∈ s, io v = u) (j : J) : x (Sum.inr j) = 0 := by
  by_contra h0
  obtain ⟨j', hj', -, hu⟩ := exists_top h.m_nonneg h.m_ne_zero hx h0
  obtain ⟨u, hu1, hu2⟩ := h.disj j' hj' s hs
  obtain ⟨v, hv, e⟩ := hz u ((hu u).2 hu1)
  exact hu2 v hv e
theorem inr_ne_zero {x : V ⊕ J → ℝ} (hx : x ∈ chainCone io P Q b) {j : J} (hj : j ∈ Q)
    (hz : ∀ u, chainMap io m x u ≠ 0 ↔ u ∈ b j) : x (Sum.inr j) ≠ 0 := by
  by_cases h0 : ∃ j₀, x (Sum.inr j₀) ≠ 0
  · obtain ⟨j₀, h0⟩ := h0
    obtain ⟨j', hj', h1, hu⟩ := exists_top h.m_nonneg h.m_ne_zero hx h0
    rw [h.b_inj j hj j' hj' (Finset.ext fun u => (hz u).symm.trans (hu u))]
    exact h1
  · exfalso
    obtain ⟨s, hs, hsx⟩ := hx.2.1
    obtain ⟨u, hu1, hu2⟩ := h.disj j hj s hs
    obtain ⟨v | i, h1, h2⟩ := (chainMap_ne_zero h.m_nonneg hx.1).1 ((hz u).2 hu1)
    · exact hu2 v (hsx v h1) (col_inl_ne_zero.1 h2)
    · exact h0 ⟨i, h1⟩
theorem add_single_mem [DecidableEq V] [DecidableEq J] {x : V ⊕ J → ℝ}
    (hx : x ∈ chainCone io P Q b) {j : J} (hj : j ∈ Q) {c : ℝ} (h0 : 0 ≤ c)
    (hb : ∀ u, chainMap io m x u ≠ 0 → u ∈ b j) :
    (x + Pi.single (Sum.inr j) c : V ⊕ J → ℝ) ∈ chainCone io P Q b := by
  have hne : ∀ v, (Sum.inl v : V ⊕ J) ≠ Sum.inr j := fun v => Sum.inl_ne_inr
  have hl : ∀ v, (x + Pi.single (Sum.inr j) c : V ⊕ J → ℝ) (Sum.inl v) = x (Sum.inl v) := by
    intro v
    rw [Pi.add_apply, Pi.single_eq_of_ne (hne v), add_zero]
  have hr : ∀ i, (x + Pi.single (Sum.inr j) c : V ⊕ J → ℝ) (Sum.inr i) ≠ 0 →
      i = j ∨ x (Sum.inr i) ≠ 0 := by
    intro i hi
    by_cases e : i = j
    · exact Or.inl e
    · right
      have e' : (Sum.inr i : V ⊕ J) ≠ Sum.inr j := fun e' => e (Sum.inr_injective e')
      rw [Pi.add_apply, Pi.single_eq_of_ne e', add_zero] at hi
      exact hi
  have hv : ∀ v, x (Sum.inl v) ≠ 0 → io v ∈ b j := fun v h1 =>
    hb _ ((chainMap_ne_zero h.m_nonneg hx.1).2 ⟨Sum.inl v, h1, col_inl_ne_zero.2 rfl⟩)
  have hs : ∀ i, x (Sum.inr i) ≠ 0 → b i ⊆ b j := fun i h1 u hu =>
    hb u ((chainMap_ne_zero h.m_nonneg hx.1).2
      ⟨Sum.inr i, h1, (h.m_ne_zero i (hx.2.2.1 i h1).1 u).2 hu⟩)
  obtain ⟨s, hsP, hsx⟩ := hx.2.1
  refine ⟨fun k => add_nonneg (hx.1 k) (single_nonneg _ h0 k), ⟨s, hsP, fun v h1 => hsx v ?_⟩,
    fun i hi => ⟨?_, fun v h1 => ?_⟩, fun i i' hi hi' => ?_⟩
  · rw [hl] at h1
    exact h1
  · rcases hr i hi with e | h2
    · rw [e]
      exact hj
    · exact (hx.2.2.1 i h2).1
  · rw [hl] at h1
    rcases hr i hi with e | h2
    · rw [e]
      exact hv v h1
    · exact (hx.2.2.1 i h2).2 v h1
  · rcases hr i hi with e | h1
    · rcases hr i' hi' with e' | h2
      · rw [e, e']
        exact Or.inl (Finset.Subset.refl _)
      · rw [e]
        exact Or.inr (hs i' h2)
    · rcases hr i' hi' with e' | h2
      · rw [e']
        exact Or.inl (hs i h1)
      · exact hx.2.2.2 i i' h1 h2
variable [Fintype U]
theorem injOn : Set.InjOn (chainMap io m) (chainCone io P Q b) := by
  classical
  have key : ∀ (n : ℕ) (x y : V ⊕ J → ℝ), x ∈ chainCone io P Q b → y ∈ chainCone io P Q b →
      chainMap io m x = chainMap io m y →
      (Finset.univ.filter fun u => chainMap io m x u ≠ 0).card = n → x = y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y hx hy e hn
      rcases h.split _ (h.maps x hx) with ⟨s, hs, hz⟩ | ⟨j, hj, hz⟩
      · have hxr := h.inr_eq_zero hx hs hz
        have hyr := h.inr_eq_zero hy hs (by rw [← e]; exact hz)
        funext k
        rcases k with v | j
        · rw [← chainMap_io (m := m) h.io_inj hxr v, ← chainMap_io (m := m) h.io_inj hyr v, e]
        · rw [hxr j, hyr j]
      · obtain ⟨c, hc⟩ : ∃ c, c = min (x (Sum.inr j)) (y (Sum.inr j)) := ⟨_, rfl⟩
        have h0 : 0 ≤ c := by
          rw [hc]
          exact le_min (hx.1 _) (hy.1 _)
        have hcx : c ≤ x (Sum.inr j) := by
          rw [hc]
          exact min_le_left _ _
        have hcy : c ≤ y (Sum.inr j) := by
          rw [hc]
          exact min_le_right _ _
        have hx' := chainCone_mono hx (sub_single_nonneg hx.1 hcx) fun k =>
          ne_zero_of_sub_single h0 hcx
        have hy' := chainCone_mono hy (sub_single_nonneg hy.1 hcy) fun k =>
          ne_zero_of_sub_single h0 hcy
        have e' : chainMap io m (x - Pi.single (Sum.inr j) c) =
            chainMap io m (y - Pi.single (Sum.inr j) c) := by
          rw [map_sub, map_sub, e]
        have hlt : (Finset.univ.filter fun u =>
            chainMap io m (x - Pi.single (Sum.inr j) c) u ≠ 0).card < n := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun he => ?_⟩)
          · refine Finset.mem_filter.2 ⟨Finset.mem_univ u, ?_⟩
            obtain ⟨k, h1, h2⟩ :=
              (chainMap_ne_zero h.m_nonneg hx'.1).1 (Finset.mem_filter.1 hu).2
            exact (chainMap_ne_zero h.m_nonneg hx.1).2 ⟨k, ne_zero_of_sub_single h0 hcx h1, h2⟩
          · have hz' : ∀ u, chainMap io m (x - Pi.single (Sum.inr j) c) u ≠ 0 ↔ u ∈ b j := by
              intro u
              have h1 := Finset.ext_iff.1 he u
              rw [Finset.mem_filter, Finset.mem_filter] at h1
              rw [← hz u]
              exact ⟨fun h2 => (h1.1 ⟨Finset.mem_univ u, h2⟩).2,
                fun h2 => (h1.2 ⟨Finset.mem_univ u, h2⟩).2⟩
            have k1 := h.inr_ne_zero hx' hj hz'
            have k2 := h.inr_ne_zero hy' hj (by rw [← e']; exact hz')
            rw [Pi.sub_apply, Pi.single_eq_same] at k1 k2
            rcases min_choice (x (Sum.inr j)) (y (Sum.inr j)) with h1 | h1
            · exact k1 (sub_eq_zero.2 (hc.trans h1).symm)
            · exact k2 (sub_eq_zero.2 (hc.trans h1).symm)
        exact sub_left_inj.1 (ih _ hlt _ _ hx' hy' e' rfl)
  exact fun x hx y hy e => key _ x y hx hy e rfl
theorem exists_preimage {z : U → ℝ} (hz : z ∈ Z) :
    ∃ x ∈ chainCone io P Q b, chainMap io m x = z := by
  classical
  have key : ∀ (n : ℕ) (z : U → ℝ), z ∈ Z → (Finset.univ.filter fun u => z u ≠ 0).card = n →
      ∃ x ∈ chainCone io P Q b, chainMap io m x = z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hz hn
      rcases h.split z hz with ⟨s, hs, hzs⟩ | ⟨j, hj, hzj⟩
      · refine ⟨Sum.elim (fun v => z (io v)) fun _ => 0, ⟨?_, ⟨s, hs, fun v hv => ?_⟩,
          fun j hj => (hj rfl).elim, fun j _ hj => (hj rfl).elim⟩, ?_⟩
        · rintro (v | j)
          · exact h.nonneg z hz (io v)
          · exact le_rfl
        · obtain ⟨w, hw, e⟩ := hzs (io v) hv
          rw [← h.io_inj e]
          exact hw
        · funext u
          by_cases hu : ∃ v, io v = u
          · obtain ⟨v, rfl⟩ := hu
            exact chainMap_io h.io_inj (fun _ => rfl) v
          · have h1 : z u = 0 := by
              by_contra h1
              obtain ⟨v, -, e⟩ := hzs u h1
              exact hu ⟨v, e⟩
            rw [h1, chainMap_apply]
            refine Finset.sum_eq_zero fun k _ => ?_
            rcases k with v | j
            · have h2 : io v ≠ u := fun e => hu ⟨v, e⟩
              rw [col_inl_of_ne h2, mul_zero]
            · exact zero_mul _
      · obtain ⟨u₁, hu₁, -⟩ := h.disj j hj ∅ h.empty
        obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image (b j) (fun u => z u / m j u) ⟨u₁, hu₁⟩
        have hpos : ∀ u ∈ b j, 0 < m j u := fun u hu =>
          lt_of_le_of_ne (h.m_nonneg j u) (Ne.symm ((h.m_ne_zero j hj u).2 hu))
        obtain ⟨c, hc⟩ : ∃ c, c = z u₀ / m j u₀ := ⟨_, rfl⟩
        have h0 : 0 ≤ c := by
          rw [hc]
          exact div_nonneg (h.nonneg z hz u₀) (h.m_nonneg j u₀)
        have h00 : z u₀ - c * m j u₀ = 0 := by
          rw [hc, div_mul_cancel₀ _ (hpos u₀ hu₀).ne', sub_self]
        have hle : ∀ u, c * m j u ≤ z u := by
          intro u
          by_cases hu : u ∈ b j
          · refine (le_div_iff₀ (hpos u hu)).1 ?_
            rw [hc]
            exact hmin u hu
          · have h1 : m j u = 0 := by
              by_contra h1
              exact hu ((h.m_ne_zero j hj u).1 h1)
            rw [h1, mul_zero]
            exact h.nonneg z hz u
        have hsupp : ∀ u, z u - c * m j u ≠ 0 → z u ≠ 0 := by
          intro u h1 h2
          have h3 := hle u
          have h4 := mul_nonneg h0 (h.m_nonneg j u)
          exact h1 (by linarith)
        have hlt : (Finset.univ.filter fun u => z u - c * m j u ≠ 0).card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).2 ⟨u₀, ?_, ?_⟩)
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hsupp u (Finset.mem_filter.1 hu).2⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ u₀, (hzj u₀).2 hu₀⟩
          · exact fun hu => (Finset.mem_filter.1 hu).2 h00
        obtain ⟨x, hx, ex⟩ := ih _ hlt _ (h.sub z hz j hj c h0 hle) rfl
        refine ⟨x + Pi.single (Sum.inr j) c, h.add_single_mem hx hj h0 fun u hu => ?_, ?_⟩
        · rw [ex] at hu
          exact (hzj u).1 (hsupp u hu)
        · rw [map_add, ex]
          funext u
          show z u - c * m j u + chainMap io m (Pi.single (Sum.inr j) c) u = z u
          rw [chainMap_single, sub_add_cancel]
  exact key _ z hz rfl
end IsSlice
end Thicken
end SmoothCAT
end
section
namespace SmoothCAT
namespace Fan
structure IsConeOfFaces {R : Type*} (C : Set (R → ℝ)) : Prop where
  nonneg : ∀ x ∈ C, ∀ u, 0 ≤ x u
  mono : ∀ x ∈ C, ∀ y : R → ℝ, (∀ u, 0 ≤ y u) → (∀ u, y u ≠ 0 → x u ≠ 0) → y ∈ C
def faceSets {R : Type*} (C : Set (R → ℝ)) : Set (Finset R) :=
  {s | ∀ y : R → ℝ, (∀ u, 0 ≤ y u) → (∀ u, y u ≠ 0 → u ∈ s) → y ∈ C}
def diffs {R : Type*} (s s' : Finset R) : Set (R → ℝ) :=
  {d | ∀ u, (u ∉ s → d u ≤ 0) ∧ (u ∉ s' → 0 ≤ d u)}
theorem isClosed_diffs {R : Type*} (s s' : Finset R) : IsClosed (diffs s s') := by
  show IsClosed {d : R → ℝ | ∀ u, (u ∉ s → d u ≤ 0) ∧ (u ∉ s' → 0 ≤ d u)}
  simp only [Set.setOf_forall, Set.setOf_and]
  exact isClosed_iInter fun u => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le (continuous_apply u) continuous_const)
    (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply u))
section Bound
variable {R E : Type*} [Fintype R] [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set (R → ℝ)}
  {T : (R → ℝ) →ₗ[ℝ] E}
theorem exists_bound_pair (hi : Set.InjOn T C) {s s' : Finset R} (hs : s ∈ faceSets C)
    (hs' : s' ∈ faceSets C) : ∃ c : ℝ, 0 < c ∧ ∀ d ∈ diffs s s', c * ‖d‖ ≤ ‖T d‖ := by
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have h0 : ∀ d ∈ diffs s s', T d = 0 → d = 0 := by
    intro d hd h
    have e : d = (fun u => max (d u) 0) - fun u => max (-d u) 0 := by
      funext u
      show d u = max (d u) 0 - max (-d u) 0
      rcases le_total (d u) 0 with h' | h'
      · rw [max_eq_right h', max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h', max_eq_right (by linarith)]
        ring
    have h1 : (fun u => max (d u) 0) ∈ C := by
      refine hs _ (fun u => le_max_right _ _) fun u hu => ?_
      by_contra h'
      exact hu (max_eq_right ((hd u).1 h'))
    have h2 : (fun u => max (-d u) 0) ∈ C := by
      refine hs' _ (fun u => le_max_right _ _) fun u hu => ?_
      by_contra h'
      exact hu (max_eq_right (neg_nonpos.2 ((hd u).2 h')))
    have h3 : (fun u => max (d u) 0) = fun u => max (-d u) 0 := by
      refine hi h1 h2 ?_
      rw [← sub_eq_zero, ← map_sub, ← e]
      exact h
    rw [e, h3, sub_self]
  have hpos : ∀ d ∈ Metric.sphere (0 : R → ℝ) 1 ∩ diffs s s', 0 < ‖T d‖ := by
    rintro d ⟨h1, h2⟩
    refine norm_pos_iff.2 fun h3 => ?_
    rw [h0 d h2 h3, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc, h⟩ := ((isCompact_sphere (0 : R → ℝ) 1).inter_right
    (isClosed_diffs s s')).exists_forall_le' hT.norm.continuousOn hpos
  refine ⟨c, hc, fun d hd => ?_⟩
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero, mul_zero]
    exact norm_nonneg _
  have hn : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have h1 : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : R → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h2 : ‖d‖⁻¹ • d ∈ diffs s s' := fun u =>
    ⟨fun hu => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) ((hd u).1 hu),
      fun hu => mul_nonneg (inv_nonneg.2 hn.le) ((hd u).2 hu)⟩
  have h3 : c ≤ ‖T (‖d‖⁻¹ • d)‖ := h _ ⟨h1, h2⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hn] at h3
  exact h3
theorem exists_bound (hi : Set.InjOn T C) : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ faceSets C, ∀ s' ∈ faceSets C,
    ∀ d ∈ diffs s s', c * ‖d‖ ≤ ‖T d‖ := by
  classical
  have h : ∀ a : Finset R × Finset R, ∃ c : ℝ, 0 < c ∧ (a.1 ∈ faceSets C → a.2 ∈ faceSets C →
      ∀ d ∈ diffs a.1 a.2, c * ‖d‖ ≤ ‖T d‖) := by
    intro a
    by_cases h : a.1 ∈ faceSets C ∧ a.2 ∈ faceSets C
    · obtain ⟨c, hc, h'⟩ := exists_bound_pair hi h.1 h.2
      exact ⟨c, hc, fun _ _ => h'⟩
    · exact ⟨1, one_pos, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose c hc h using h
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ c ⟨(∅, ∅), Finset.mem_univ _⟩
  exact ⟨c a, hc a, fun s hs s' hs' d hd => (mul_le_mul_of_nonneg_right
    (ha (s, s') (Finset.mem_univ _)) (norm_nonneg d)).trans (h (s, s') hs hs' d hd)⟩
theorem exists_inverse (hC : IsConeOfFaces C) (hi : Set.InjOn T C) (hs : ∀ p, ∃ x ∈ C, T x = p) :
    ∃ g : E → R → ℝ, (∀ p, g p ∈ C) ∧ (∀ p, T (g p) = p) ∧ (∀ x ∈ C, g (T x) = x) ∧
      ∃ c, LipschitzWith c g := by
  classical
  choose g hg hT using hs
  obtain ⟨c, hc, h⟩ := exists_bound hi
  refine ⟨g, hg, hT, fun x hx => hi (hg _) hx (hT _), ⟨c⁻¹, (inv_pos.2 hc).le⟩,
    lipschitzWith_iff_dist_le_mul.2 fun p q => ?_⟩
  have hF : ∀ p, (Finset.univ.filter fun u => g p u ≠ 0) ∈ faceSets C := fun p y hy hy' =>
    hC.mono _ (hg p) y hy fun u hu => (Finset.mem_filter.1 (hy' u hu)).2
  have hz : ∀ p u, u ∉ (Finset.univ.filter fun u => g p u ≠ 0) → g p u = 0 := by
    intro p u hu
    by_contra h'
    exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ u, h'⟩)
  have hd : g p - g q ∈ diffs (Finset.univ.filter fun u => g p u ≠ 0)
      (Finset.univ.filter fun u => g q u ≠ 0) := by
    intro u
    have h1 := hC.nonneg _ (hg p) u
    have h2 := hC.nonneg _ (hg q) u
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · show g p u - g q u ≤ 0
      rw [hz p u hu]
      linarith
    · show 0 ≤ g p u - g q u
      rw [hz q u hu]
      linarith
  have h1 := h _ (hF p) _ (hF q) _ hd
  rw [map_sub, hT p, hT q] at h1
  show dist (g p) (g q) ≤ c⁻¹ * dist p q
  rw [dist_eq_norm, dist_eq_norm, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h1
end Bound
noncomputable def unitVec {R : Type*} [DecidableEq R] (u : R) : R → ℝ :=
  fun k => if u = k then 1 else 0
theorem apply_add_unit {R E : Type*} [DecidableEq R] [AddCommGroup E] [Module ℝ E]
    {C : Set (R → ℝ)} (hC : IsConeOfFaces C) {T : (R → ℝ) →ₗ[ℝ] E} {g : E → R → ℝ}
    (h1 : ∀ p, g p ∈ C) (h2 : ∀ p, T (g p) = p) (h3 : ∀ x ∈ C, g (T x) = x) {p : E} {u : R} {r : ℝ}
    (hp : 0 < g p u) (hr : 0 < g p u + r) :
    g (p + r • T (unitVec u)) = g p + r • unitVec u := by
  have hu : ∀ k, (g p + r • unitVec u : R → ℝ) k = g p k + r * (if u = k then 1 else 0) :=
    fun _ => rfl
  have h : (g p + r • unitVec u : R → ℝ) ∈ C := by
    refine hC.mono _ (h1 p) _ (fun k => ?_) fun k hk => ?_
    · rw [hu]
      by_cases e : u = k
      · rw [if_pos e, mul_one, ← e]
        exact hr.le
      · rw [if_neg e, mul_zero, add_zero]
        exact hC.nonneg _ (h1 p) k
    · rw [hu] at hk
      by_cases e : u = k
      · rw [← e]
        exact hp.ne'
      · rw [if_neg e, mul_zero, add_zero] at hk
        exact hk
  have e : p + r • T (unitVec u) = T (g p + r • unitVec u) := by
    rw [map_add, map_smul, h2]
  rw [e, h3 _ h]
end Fan
end SmoothCAT
end
section
namespace SmoothCAT
namespace Fan
open Thicken
theorem isConeOfFaces_chainCone {V U J : Type*} (io : V → U) (P : Set (Finset V)) (Q : Set J)
    (b : J → Finset U) : IsConeOfFaces (chainCone io P Q b) :=
  ⟨fun _ hx => hx.1, fun _ hx _ hy h => chainCone_mono hx hy h⟩
section Vectors
variable {V U : Type*}
def zeros (C : Set (U → ℝ)) (L : (U → ℝ) →ₗ[ℝ] ℝ) : Set (U → ℝ) := {z | z ∈ C ∧ L z = 0}
def cells [DecidableEq U] (io : V → U) (P : Set (Finset V)) (Z : Set (U → ℝ)) : Set (Finset U) :=
  {σ | (∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ) ∧ ∀ s ∈ P, s.image io ≠ σ}
open Classical in
noncomputable def cvec (Z : Set (U → ℝ)) (σ : Finset U) : U → ℝ :=
  if h : ∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ then h.choose else 0
theorem cvec_spec {Z : Set (U → ℝ)} {σ : Finset U} (h : ∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ) :
    cvec Z σ ∈ Z ∧ ∀ u, cvec Z σ u ≠ 0 ↔ u ∈ σ := by
  have e : cvec Z σ = h.choose := dif_pos h
  rw [e]
  exact h.choose_spec
theorem cvec_nonneg {Z : Set (U → ℝ)} (hZ : ∀ z ∈ Z, ∀ u, 0 ≤ z u) (σ : Finset U) (u : U) :
    0 ≤ cvec Z σ u := by
  by_cases h : ∃ z ∈ Z, ∀ u, z u ≠ 0 ↔ u ∈ σ
  · exact hZ _ (cvec_spec h).1 u
  · have e : cvec Z σ = 0 := dif_neg h
    rw [e]
    exact le_rfl
theorem form_unitVec {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (i : ι) :
    form w (unitVec i) = w i := by
  rw [form_apply]
  refine (Fintype.sum_eq_single i fun k hk => ?_).trans ?_
  · have e : unitVec i k = 0 := if_neg fun h => hk h.symm
    rw [e, zero_mul]
  · have e : unitVec i i = 1 := if_pos rfl
    rw [e, one_mul]
theorem map_chainMap {J F : Type*} [Fintype V] [Fintype J] [DecidableEq U] [AddCommGroup F]
    [Module ℝ F] (L : (U → ℝ) →ₗ[ℝ] F) (io : V → U) (m : J → U → ℝ) (x : V ⊕ J → ℝ) :
    L (chainMap io m x) = ∑ k, x k • L (col io m k) := by
  have e : chainMap io m x = ∑ k, x k • col io m k := by
    funext u
    exact (chainMap_apply io m x u).trans
      (Finset.sum_apply u Finset.univ fun k => x k • col io m k).symm
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul L (x k) (col io m k)
end Vectors
section Slice
variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U] {io : V → U} {P : Set (Finset V)}
  {C : Set (U → ℝ)} {L : (U → ℝ) →ₗ[ℝ] ℝ}
theorem maps_zeros (hC : IsConeOfFaces C) (hPC : ∀ s ∈ P, ∃ z ∈ C, ∀ v ∈ s, z (io v) ≠ 0)
    (hL : ∀ v, L (unitVec (io v)) = 0) {x : V ⊕ Finset U → ℝ}
    (hx : x ∈ chainCone io P (cells io P (zeros C L)) fun σ => σ) :
    chainMap io (cvec (zeros C L)) x ∈ zeros C L := by
  have hm := cvec_nonneg (Z := zeros C L) fun z hz => hC.nonneg z hz.1
  have hb : ∀ σ ∈ cells io P (zeros C L), ∀ u, cvec (zeros C L) σ u ≠ 0 ↔ u ∈ σ :=
    fun σ hσ => (cvec_spec hσ.1).2
  have hn := chainMap_nonneg (io := io) hm hx.1
  refine ⟨?_, ?_⟩
  · by_cases h : ∃ σ₀, x (Sum.inr σ₀) ≠ 0
    · obtain ⟨σ₀, h⟩ := h
      obtain ⟨σ, hσ, -, hu⟩ := exists_top hm hb hx h
      obtain ⟨z, hz, hz'⟩ := hσ.1
      exact hC.mono z hz.1 _ hn fun u h1 => (hz' u).2 ((hu u).1 h1)
    · obtain ⟨s, hs, hsx⟩ := hx.2.1
      obtain ⟨z, hz, hz'⟩ := hPC s hs
      refine hC.mono z hz _ hn fun u h1 => ?_
      obtain ⟨v | σ, h2, h3⟩ := (chainMap_ne_zero hm hx.1).1 h1
      · rw [← col_inl_ne_zero.1 h3]
        exact hz' v (hsx v h2)
      · exact (h ⟨σ, h2⟩).elim
  · rw [map_chainMap]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases k with v | σ
    · have e : L (col io (cvec (zeros C L)) (Sum.inl v)) = 0 := hL v
      rw [e, smul_zero]
    · by_cases h : x (Sum.inr σ) = 0
      · rw [h, zero_smul]
      · have e : L (col io (cvec (zeros C L)) (Sum.inr σ)) = 0 :=
          (cvec_spec (hx.2.2.1 σ h).1.1).1.2
        rw [e, smul_zero]
theorem isSlice (hio : Function.Injective io) (h0 : ∅ ∈ P) (hP : ∀ s ∈ P, ∀ s' ⊆ s, s' ∈ P)
    (hC : IsConeOfFaces C) (hPC : ∀ s ∈ P, ∃ z ∈ C, ∀ v ∈ s, z (io v) ≠ 0)
    (hL : ∀ v, L (unitVec (io v)) = 0) :
    IsSlice io P (cells io P (zeros C L)) (fun σ => σ) (cvec (zeros C L)) (zeros C L) where
  io_inj := hio
  empty := h0
  m_nonneg := cvec_nonneg fun z hz => hC.nonneg z hz.1
  m_ne_zero _ hσ := (cvec_spec hσ.1).2
  b_inj _ _ _ _ e := e
  nonneg z hz := hC.nonneg z hz.1
  maps _ hx := maps_zeros hC hPC hL hx
  split z hz := by
    classical
    obtain ⟨σ, hσ⟩ : ∃ σ : Finset U, ∀ u, u ∈ σ ↔ z u ≠ 0 :=
      ⟨Finset.univ.filter fun u => z u ≠ 0, fun u => by simp⟩
    by_cases h : ∃ s ∈ P, s.image io = σ
    · obtain ⟨s, hs, e⟩ := h
      refine Or.inl ⟨s, hs, fun u hu => ?_⟩
      have h1 : u ∈ s.image io := by
        rw [e]
        exact (hσ u).2 hu
      exact Finset.mem_image.1 h1
    · exact Or.inr ⟨σ, ⟨⟨z, hz, fun u => (hσ u).symm⟩, fun s hs e => h ⟨s, hs, e⟩⟩,
        fun u => (hσ u).symm⟩
  disj σ hσ s hs := by
    by_contra h
    refine hσ.2 (s.filter fun v => io v ∈ σ) (hP s hs _ (Finset.filter_subset _ _)) ?_
    ext u
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 hv).2
    · intro hu
      by_contra h'
      exact h ⟨u, hu, fun v hv e =>
        h' ⟨v, Finset.mem_filter.2 ⟨hv, by rw [e]; exact hu⟩, e⟩⟩
  sub z hz σ hσ c hc hle := by
    have h1 := (cvec_spec hσ.1).1
    refine ⟨hC.mono z hz.1 _ (fun u => sub_nonneg.2 (hle u)) fun u hu h => hu ?_, ?_⟩
    · have h2 := hle u
      have h3 := mul_nonneg hc (hC.nonneg _ h1.1 u)
      show z u - c * cvec (zeros C L) σ u = 0
      linarith
    · have e : (fun u => z u - c * cvec (zeros C L) σ u) = z - c • cvec (zeros C L) σ := rfl
      rw [e, map_sub, map_smul, hz.2, h1.2, smul_zero, sub_zero]
end Slice
end Fan
end SmoothCAT
end
section
namespace SmoothCAT
open Topology Set Module
open scoped Manifold ContDiff
section LevelSet
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] {n : ℕ}
theorem exists_linear_coords
    [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : finrank ℝ E = n + finrank ℝ F) (l : E →L[ℝ] F) (hl : Function.Surjective l) :
    ∃ (L : E →L[ℝ] EuclideanSpace ℝ (Fin n)) (A : E ≃L[ℝ] F × EuclideanSpace ℝ (Fin n)),
      (A : E →L[ℝ] F × EuclideanSpace ℝ (Fin n)) = l.prod L := by
  have hrange : LinearMap.range (l : E →ₗ[ℝ] F) = ⊤ := LinearMap.range_eq_top.2 hl
  have hker : finrank ℝ (LinearMap.ker (l : E →ₗ[ℝ] F)) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker (l : E →ₗ[ℝ] F)
    rw [hrange, finrank_top] at h
    omega
  obtain ⟨e⟩ : Nonempty (LinearMap.ker (l : E →ₗ[ℝ] F) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_euclideanSpace_fin])⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_extend
    (e : LinearMap.ker (l : E →ₗ[ℝ] F) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hinj : Function.Injective ((l : E →ₗ[ℝ] F).prod L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : l w = 0 := congrArg Prod.fst hw
    have h2 : L w = 0 := congrArg Prod.snd hw
    have h3 : e ⟨w, LinearMap.mem_ker.2 h1⟩ = 0 :=
      (LinearMap.congr_fun hL ⟨w, LinearMap.mem_ker.2 h1⟩).symm.trans h2
    exact congrArg Subtype.val (e.map_eq_zero_iff.mp h3)
  have hdim : finrank ℝ E = finrank ℝ (F × EuclideanSpace ℝ (Fin n)) := by
    rw [hE, Module.finrank_prod, finrank_euclideanSpace_fin, add_comm]
  refine ⟨LinearMap.toContinuousLinearMap L,
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rfl
theorem exists_straightening
    [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : finrank ℝ E = n + finrank ℝ F) {N : Set E} {x : E}
    (h : ∃ G : E → F, ContDiff ℝ ∞ G ∧ Function.Surjective (fderiv ℝ G x) ∧
      ∀ᶠ y in 𝓝 x, (y ∈ N ↔ G y = 0)) :
    ∃ (G : E → F) (L : E →L[ℝ] EuclideanSpace ℝ (Fin n))
      (Ψ : OpenPartialHomeomorph E (F × EuclideanSpace ℝ (Fin n))),
      x ∈ Ψ.source ∧ (∀ y, Ψ y = (G y, L y)) ∧ ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧
        ∀ y ∈ Ψ.source, (y ∈ N ↔ G y = 0) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨G, hG, hx, hN⟩ := h
  obtain ⟨U, hUN, hU, hxU⟩ := eventually_nhds_iff.1 hN
  obtain ⟨L, A, hA⟩ := exists_linear_coords hE (fderiv ℝ G x) hx
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hf : ContDiff ℝ ∞ fun y ↦ (G y, L y) := hG.prodMk L.contDiff
  have hd : ∀ y, HasFDerivAt (fun y ↦ (G y, L y)) (fderiv ℝ (fun y ↦ (G y, L y)) y) y :=
    fun y ↦ (hf.differentiable hne y).hasFDerivAt
  have hdx : HasFDerivAt (fun y ↦ (G y, L y))
      (A : E →L[ℝ] F × EuclideanSpace ℝ (Fin n)) x := by
    rw [hA]
    exact (hG.differentiable hne x).hasFDerivAt.prodMk L.hasFDerivAt
  have hs : IsOpen {y | fderiv ℝ (fun y ↦ (G y, L y)) y ∈
      range ((↑) : (E ≃L[ℝ] F × EuclideanSpace ℝ (Fin n)) →
        E →L[ℝ] F × EuclideanSpace ℝ (Fin n))} :=
    ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv hne)
  let Ψ := (hf.contDiffAt.toOpenPartialHomeomorph (fun y ↦ (G y, L y)) hdx hne).restrOpen
    ({y | fderiv ℝ (fun y ↦ (G y, L y)) y ∈
      range ((↑) : (E ≃L[ℝ] F × EuclideanSpace ℝ (Fin n)) →
        E →L[ℝ] F × EuclideanSpace ℝ (Fin n))} ∩ U) (hs.inter hU)
  have hΨ : ∀ y, Ψ y = (G y, L y) := fun _ ↦ rfl
  have hsource : ∀ y ∈ Ψ.source, fderiv ℝ (fun y ↦ (G y, L y)) y ∈
      range ((↑) : (E ≃L[ℝ] F × EuclideanSpace ℝ (Fin n)) →
        E →L[ℝ] F × EuclideanSpace ℝ (Fin n)) ∧ y ∈ U := fun y hy ↦ hy.2
  refine ⟨G, L, Ψ, ?_, hΨ, ?_, fun y hy ↦ hUN y (hsource y hy).2⟩
  · exact ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hdx hne, ⟨A, hdx.fderiv.symm⟩, hxU⟩
  · intro b hb
    obtain ⟨B, hB⟩ := (hsource _ (Ψ.map_target hb)).1
    have h1 : HasFDerivAt Ψ (B : E →L[ℝ] F × EuclideanSpace ℝ (Fin n)) (Ψ.symm b) := by
      rw [hB]
      exact hd _
    exact (Ψ.contDiffAt_symm hb h1 hf.contDiffAt).contDiffWithinAt
section Chart
variable {N : Set E} {G : E → F} {L : E →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {Ψ : OpenPartialHomeomorph E (F × EuclideanSpace ℝ (Fin n))}
theorem straightening_symm (hΨ : ∀ y, Ψ y = (G y, L y)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ((0 : F), z) ∈ Ψ.target) : G (Ψ.symm (0, z)) = 0 ∧ L (Ψ.symm (0, z)) = z := by
  have h := Ψ.right_inv hz
  rw [hΨ] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
theorem straightening_apply (hΨ : ∀ y, Ψ y = (G y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ G y = 0)) {y : E} (hy : y ∈ Ψ.source) (hyN : y ∈ N) :
    Ψ y = (0, L y) := by
  rw [hΨ, (hN y hy).1 hyN]
open Classical in
noncomputable def levelInv (hΨ : ∀ y, Ψ y = (G y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ G y = 0)) (x : N) (z : EuclideanSpace ℝ (Fin n)) : N :=
  if hz : ((0 : F), z) ∈ Ψ.target then
    ⟨Ψ.symm (0, z), (hN _ (Ψ.map_target hz)).2 (straightening_symm hΨ hz).1⟩
  else x
theorem coe_levelInv (hΨ : ∀ y, Ψ y = (G y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ G y = 0)) (x : N) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ((0 : F), z) ∈ Ψ.target) : (levelInv hΨ hN x z : E) = Ψ.symm (0, z) := by
  rw [levelInv, dif_pos hz]
noncomputable def levelChart (hΨ : ∀ y, Ψ y = (G y, L y))
    (hN : ∀ y ∈ Ψ.source, (y ∈ N ↔ G y = 0)) (x : N) :
    OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)) where
  toFun y := L y
  invFun := levelInv hΨ hN x
  source := {y | (y : E) ∈ Ψ.source}
  target := {z | ((0 : F), z) ∈ Ψ.target}
  map_source' y hy := by
    have h := Ψ.map_source hy
    rwa [straightening_apply hΨ hN hy y.2] at h
  map_target' z hz := by
    change (levelInv hΨ hN x z : E) ∈ Ψ.source
    rw [coe_levelInv hΨ hN x hz]
    exact Ψ.map_target hz
  left_inv' y hy := by
    have h := Ψ.map_source hy
    rw [straightening_apply hΨ hN hy y.2] at h
    refine Subtype.ext ?_
    rw [coe_levelInv hΨ hN x h, ← straightening_apply hΨ hN hy y.2]
    exact Ψ.left_inv hy
  right_inv' z hz := by
    rw [coe_levelInv hΨ hN x hz]
    exact (straightening_symm hΨ hz).2
  continuousOn_toFun := (L.continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
    have h : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ Ψ.symm ((0 : F), z))
        {z | ((0 : F), z) ∈ Ψ.target} :=
      Ψ.symm.continuousOn.comp (Continuous.prodMk_right (0 : F)).continuousOn fun _ hz ↦ hz
    exact h.congr fun z hz ↦ coe_levelInv hΨ hN x hz
  open_source := Ψ.open_source.preimage continuous_subtype_val
  open_target := Ψ.open_target.preimage (Continuous.prodMk_right (0 : F))
end Chart
theorem exists_smooth_structure_of_level
    [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hE : finrank ℝ E = n + finrank ℝ F) {N : Set E}
    (hN : ∀ x ∈ N, ∃ G : E → F, ContDiff ℝ ∞ G ∧ Function.Surjective (fderiv ℝ G x) ∧
      ∀ᶠ y in 𝓝 x, (y ∈ N ↔ G y = 0))
    {X : Type*} [TopologicalSpace X] (g : X ≃ₜ N) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X, IsManifold (𝓡 n) ∞ X := by
  choose G L Ψ hx hΨ hs hG using fun x : N ↦ exists_straightening hE (hN x x.2)
  let ch : X → OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)) := fun x ↦
    g.toOpenPartialHomeomorph.trans (levelChart (hΨ (g x)) (hG (g x)) (g x))
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) X :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := fun x ↦ by
        change x ∈ (g.toOpenPartialHomeomorph.trans
          (levelChart (hΨ (g x)) (hG (g x)) (g x))).source
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_univ x, hx (g x)⟩
      chart_mem_atlas := mem_range_self }
  refine ⟨cs, isManifold_of_contDiffOn (𝓡 n) ∞ X ?_⟩
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  have key : ContDiffOn ℝ ∞ (fun z ↦ ch x' ((ch x).symm z))
      {z | ((0 : F), z) ∈ (Ψ (g x)).target} := by
    have h : ContDiffOn ℝ ∞ (fun z ↦ L (g x') ((Ψ (g x)).symm ((0 : F), z)))
        {z | ((0 : F), z) ∈ (Ψ (g x)).target} :=
      (L (g x')).contDiff.comp_contDiffOn
        ((hs (g x)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz ↦ hz)
    refine h.congr fun z hz ↦ ?_
    change L (g x') (g (g.symm (levelInv (hΨ (g x)) (hG (g x)) (g x) z)) : E) = _
    rw [g.apply_symm_apply, coe_levelInv (hΨ (g x)) (hG (g x)) (g x) hz]
  have ht : ∀ z ∈ (ch x).target, ((0 : F), z) ∈ (Ψ (g x)).target := by
    intro z hz
    change z ∈ (g.toOpenPartialHomeomorph.trans
      (levelChart (hΨ (g x)) (hG (g x)) (g x))).target at hz
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact hz.1
  refine key.mono fun z hz ↦ ?_
  have h := hz.1
  rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h
  exact ht z h.1
end LevelSet
end SmoothCAT
end
section
namespace SmoothCAT
open Topology Set Filter MeasureTheory Module
open scoped ContDiff NNReal
theorem norm_three_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]
theorem norm_sub_le_of_lipschitz {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (x y : X) : ‖f x - f y‖ ≤ K * ‖x - y‖ := by
  simpa only [dist_eq_norm] using hf.dist_le_mul x y
theorem norm_apply_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → F →L[ℝ] E} {K : ℝ≥0}
    (hv : LipschitzWith K v) {a : F} {ε : ℝ} (ha : ‖a‖ ≤ ε) (p q : E) :
    ‖v p a - v q a‖ ≤ K * ‖p - q‖ * ε := by
  have h : ‖(v p - v q) a‖ ≤ K * ‖p - q‖ * ε :=
    ContinuousLinearMap.le_of_opNorm_le_of_le (f := v p - v q) (norm_sub_le_of_lipschitz hv p q) ha
  exact h
theorem eventually_mul_le (c : ℝ) {d : ℝ} (hd : 0 < d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, c * ε ≤ d := by
  have hc : Continuous fun ε : ℝ ↦ c * ε := continuous_const.mul continuous_id
  have h : ∀ᶠ ε : ℝ in 𝓝 0, c * ε < d :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
theorem eventually_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hε
theorem eventually_norm_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : F)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • a‖ ≤ ρ := by
  have hc : Continuous fun t : ℝ ↦ ‖t • a‖ := (continuous_id.smul continuous_const).norm
  have h : ∀ᶠ t : ℝ in 𝓝 0, ‖t • a‖ < ρ :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  exact h.mono fun _ h ↦ h.le
theorem exists_uniform {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {A : Set E}
    (hA : IsCompact A) {P : E × E × F → Prop}
    (hP : ∀ x ∈ A, ∀ᶠ q : E × E × F in 𝓝 (x, x, 0), P q) :
    ∃ δ > 0, ∀ x ∈ A, ∀ (p z : E) (a : F), ‖p - x‖ ≤ δ → ‖z - x‖ ≤ δ → ‖a‖ ≤ δ → P (p, z, a) := by
  have h : ∀ᶠ q : E × E × F in 𝓝 0, ∀ x ∈ A, P (x + q.1, x + q.2.1, q.2.2) := by
    refine hA.eventually_forall_of_forall_eventually fun x hx ↦ ?_
    have hc : Continuous fun z : (E × E × F) × E ↦
        (z.2 + z.1.1, z.2 + z.1.2.1, z.1.2.2) := by fun_prop
    exact (hc.tendsto' (0, x) (x, x, 0) (by simp)).eventually (hP x hx)
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨δ, hδ, fun x hx p z a hp hz ha ↦ ?_⟩
  have hm : ((p - x, z - x, a) : E × E × F) ∈ Metric.closedBall 0 δ := by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le hp (max_le hz ha)
  have k : P (x + (p - x), x + (z - x), a) := h hm x hx
  rwa [add_sub_cancel, add_sub_cancel] at k
theorem fderiv_eq_of_shift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F} (hG : ContDiff ℝ ∞ G) {y d : E} {c : F}
    (h : ∀ᶠ t : ℝ in 𝓝 0, G (y + t • d) = G y + t • c) : fderiv ℝ G y d = c := by
  have l1 : HasDerivAt (fun t : ℝ ↦ y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have l2 : HasDerivAt (fun t : ℝ ↦ G y + t • c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add (G y)
  have h1 : HasDerivAt (fun t : ℝ ↦ G (y + t • d)) (fderiv ℝ G (y + (0 : ℝ) • d) d) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (hG.differentiable (by simp) _).hasFDerivAt l1
  have h2 : HasDerivAt (fun t : ℝ ↦ G (y + t • d)) c 0 := by
    refine l2.congr_of_eventuallyEq ?_
    filter_upwards [h] with t ht
    exact ht
  rw [zero_smul, add_zero] at h1
  exact h1.unique h2
theorem exists_smooth_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) {r : ℝ} (hr : 0 < r) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧
      (∀ (x d : E) (c : F), (∀ u, ‖u‖ ≤ r → Φ (x + u + d) = Φ (x + u) + c) →
        G (x + d) = G x + c) ∧
      ∀ x, ‖G x - Φ x‖ ≤ K * r := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hc : Continuous Φ := hΦ.continuous
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hφ : ∀ u, φ.normed μ u ≠ 0 → ‖u‖ < r := by
    intro u hu
    have h1 : u ∈ Function.support (φ.normed μ) := hu
    rw [φ.support_normed_eq] at h1
    exact mem_ball_zero_iff.1 h1
  have hi : ∀ x, Integrable (fun u ↦ φ.normed μ u • Φ (x - u)) μ := by
    intro x
    have h1 : Continuous fun u ↦ φ.normed μ u • Φ (x - u) :=
      φ.continuous_normed.smul (hc.comp (continuous_const.sub continuous_id))
    exact h1.integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right (f' := fun u ↦ Φ (x - u)))
  refine ⟨fun x ↦ ∫ u, φ.normed μ u • Φ (x - u) ∂μ, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hc.locallyIntegrable
  · intro x d c h
    have e : ∀ u, φ.normed μ u • Φ (x + d - u) =
        φ.normed μ u • Φ (x - u) + φ.normed μ u • c := by
      intro u
      by_cases hu : φ.normed μ u = 0
      · simp [hu]
      · have h1 : ‖-u‖ ≤ r := by
          rw [norm_neg]
          exact (hφ u hu).le
        rw [show x + d - u = x + -u + d by abel, h (-u) h1, sub_eq_add_neg x u, smul_add]
    have h3 : ∫ u, φ.normed μ u • Φ (x + d - u) ∂μ =
        ∫ u, (φ.normed μ u • Φ (x - u) + φ.normed μ u • c) ∂μ :=
      integral_congr_ae (Eventually.of_forall e)
    change ∫ u, φ.normed μ u • Φ (x + d - u) ∂μ = (∫ u, φ.normed μ u • Φ (x - u) ∂μ) + c
    rw [h3, integral_add (hi x) (φ.integrable_normed.smul_const c), φ.integral_normed_smul μ c]
  · intro x
    have h4 : ∀ y ∈ Metric.ball x φ.rOut, dist (Φ y) (Φ x) ≤ K * r := by
      intro y hy
      have hy' : dist y x ≤ r := (Metric.mem_ball.1 hy).le
      exact (hΦ.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy' K.coe_nonneg)
    have h5 := ContDiffBump.dist_normed_convolution_le (φ := φ) (μ := μ)
      hc.aestronglyMeasurable h4
    rw [dist_eq_norm] at h5
    exact h5
noncomputable section Steps
variable {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
structure Shifts (A : Set E) (v₁ : E → F₁ →L[ℝ] E) (v₂ : E → F₂ →L[ℝ] E) (ρ : ℝ) (H₁ : E → F₁)
    (H₂ : E → F₂) : Prop where
  one : ∀ x ∈ A, ∀ (p z : E) (a : F₁), ‖p - x‖ ≤ ρ → ‖z - x‖ ≤ ρ → ‖a‖ ≤ ρ →
    H₁ (z + v₁ p a) = H₁ z + a
  two : ∀ x ∈ A, ∀ (p z : E) (c : F₂), ‖p - x‖ ≤ ρ → ‖z - x‖ ≤ ρ → ‖c‖ ≤ ρ →
    H₁ (z + v₂ p c) = H₁ z
  three : ∀ x ∈ A, ∀ (p z : E) (c : F₂), ‖p - x‖ ≤ ρ → ‖z - x‖ ≤ ρ → ‖c‖ ≤ ρ →
    H₂ (z + v₂ p c) = H₂ z + c
def twoStep (v₁ : E → F₁ →L[ℝ] E) (v₂ : E → F₂ →L[ℝ] E) (H₁ : E → F₁) (H₂ : E → F₂)
    (p x : E) : E :=
  x + v₁ p (-H₁ x) + v₂ p (-H₂ (x + v₁ p (-H₁ x)))
variable {A : Set E} {v₁ : E → F₁ →L[ℝ] E} {v₂ : E → F₂ →L[ℝ] E} {ρ : ℝ} {H₁ : E → F₁}
  {H₂ : E → F₂}
theorem exists_shifts (hA : IsCompact A)
    (s₁ : ∀ x ∈ A, ∀ᶠ q : E × E × F₁ in 𝓝 (x, x, 0),
      H₁ (q.2.1 + v₁ q.1 q.2.2) = H₁ q.2.1 + q.2.2)
    (s₂ : ∀ x ∈ A, ∀ᶠ q : E × E × F₂ in 𝓝 (x, x, 0),
      H₁ (q.2.1 + v₂ q.1 q.2.2) = H₁ q.2.1 ∧ H₂ (q.2.1 + v₂ q.1 q.2.2) = H₂ q.2.1 + q.2.2) :
    ∃ ρ > 0, Shifts A v₁ v₂ ρ H₁ H₂ := by
  obtain ⟨δ, hδ, u⟩ := exists_uniform hA s₁
  obtain ⟨δ', hδ', u'⟩ := exists_uniform hA s₂
  have l := min_le_left δ δ'
  have l' := min_le_right δ δ'
  refine ⟨min δ δ', lt_min hδ hδ', fun x hx p z a hp hz ha ↦ ?_, fun x hx p z c hp hz hc ↦ ?_,
    fun x hx p z c hp hz hc ↦ ?_⟩
  · exact u x hx p z a (hp.trans l) (hz.trans l) (ha.trans l)
  · exact (u' x hx p z c (hp.trans l') (hz.trans l') (hc.trans l')).1
  · exact (u' x hx p z c (hp.trans l') (hz.trans l') (hc.trans l')).2
theorem Shifts.mono (S : Shifts A v₁ v₂ ρ H₁ H₂) {σ : ℝ} (h : σ ≤ ρ) : Shifts A v₁ v₂ σ H₁ H₂ :=
  ⟨fun x hx p z a hp hz ha ↦ S.one x hx p z a (hp.trans h) (hz.trans h) (ha.trans h),
    fun x hx p z c hp hz hc ↦ S.two x hx p z c (hp.trans h) (hz.trans h) (hc.trans h),
    fun x hx p z c hp hz hc ↦ S.three x hx p z c (hp.trans h) (hz.trans h) (hc.trans h)⟩
theorem Shifts.smooth (S : Shifts A v₁ v₂ ρ H₁ H₂) {r : ℝ} (hr : r ≤ ρ / 2) {G₁ : E → F₁}
    {G₂ : E → F₂}
    (P₁ : ∀ (x d : E) (c : F₁), (∀ u, ‖u‖ ≤ r → H₁ (x + u + d) = H₁ (x + u) + c) →
      G₁ (x + d) = G₁ x + c)
    (P₂ : ∀ (x d : E) (c : F₂), (∀ u, ‖u‖ ≤ r → H₂ (x + u + d) = H₂ (x + u) + c) →
      G₂ (x + d) = G₂ x + c) : Shifts A v₁ v₂ (ρ / 2) G₁ G₂ := by
  have key : ∀ x z u : E, ‖z - x‖ ≤ ρ / 2 → ‖u‖ ≤ r → ‖z + u - x‖ ≤ ρ := by
    intro x z u hz hu
    have e : z + u - x = z - x + u := by abel
    rw [e]
    linarith [norm_add_le (z - x) u]
  have twice : ∀ s : ℝ, 0 ≤ s → s ≤ ρ / 2 → s ≤ ρ := by
    intro s h0 h
    linarith
  refine ⟨fun x hx p z a hp hz ha ↦ P₁ z _ a fun u hu ↦ ?_, fun x hx p z c hp hz hc ↦ ?_,
    fun x hx p z c hp hz hc ↦ P₂ z _ c fun u hu ↦ ?_⟩
  · exact S.one x hx p (z + u) a (twice _ (norm_nonneg _) hp) (key x z u hz hu)
      (twice _ (norm_nonneg _) ha)
  · have h := P₁ z (v₂ p c) 0 fun u hu ↦
      (S.two x hx p (z + u) c (twice _ (norm_nonneg _) hp) (key x z u hz hu)
        (twice _ (norm_nonneg _) hc)).trans (add_zero _).symm
    exact h.trans (add_zero _)
  · exact S.three x hx p (z + u) c (twice _ (norm_nonneg _) hp) (key x z u hz hu)
      (twice _ (norm_nonneg _) hc)
theorem Shifts.twoStep_zero (S : Shifts A v₁ v₂ ρ H₁ H₂) {x p : E} (hx : x ∈ A)
    (hp : ‖p - x‖ ≤ ρ) (ha : ‖H₁ x‖ ≤ ρ) (hz : ‖v₁ p (-H₁ x)‖ ≤ ρ)
    (hc : ‖H₂ (x + v₁ p (-H₁ x))‖ ≤ ρ) :
    H₁ (twoStep v₁ v₂ H₁ H₂ p x) = 0 ∧ H₂ (twoStep v₁ v₂ H₁ H₂ p x) = 0 := by
  have h0 : ‖x - x‖ ≤ ρ := by
    rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans ha
  have hz' : ‖x + v₁ p (-H₁ x) - x‖ ≤ ρ := by rwa [add_sub_cancel_left]
  have ha' : ‖-H₁ x‖ ≤ ρ := by rwa [norm_neg]
  have hc' : ‖-H₂ (x + v₁ p (-H₁ x))‖ ≤ ρ := by rwa [norm_neg]
  constructor
  · rw [twoStep, S.two x hx p _ _ hp hz' hc', S.one x hx p x _ hp h0 ha', add_neg_cancel]
  · rw [twoStep, S.three x hx p _ _ hp hz' hc', add_neg_cancel]
theorem Shifts.twoStep_add (S : Shifts A v₁ v₂ ρ H₁ H₂) {x p : E} (hx : x ∈ A)
    (hp : ‖p - x‖ ≤ ρ) {a : F₁} {c : F₂} (ha : ‖a‖ ≤ ρ) (hz : ‖v₁ p a‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (h1 : H₁ x = 0) (h2 : H₂ x = 0) :
    twoStep v₁ v₂ H₁ H₂ p (x + v₁ p a + v₂ p c) = x := by
  have h0 : ‖x - x‖ ≤ ρ := by
    rw [sub_self, norm_zero]
    exact (norm_nonneg _).trans ha
  have hz' : ‖x + v₁ p a - x‖ ≤ ρ := by rwa [add_sub_cancel_left]
  have e1 : H₁ (x + v₁ p a + v₂ p c) = a := by
    rw [S.two x hx p _ c hp hz' hc, S.one x hx p x a hp h0 ha, h1, zero_add]
  have e2 : x + v₁ p a + v₂ p c + v₁ p (-a) = x + v₂ p c := by
    rw [map_neg]
    abel
  have e3 : H₂ (x + v₂ p c) = c := by
    rw [S.three x hx p x c hp h0 hc, h2, zero_add]
  rw [twoStep, e1, e2, e3, map_neg, add_neg_cancel_right]
theorem continuous_twoStep (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) (h₁ : Continuous H₁)
    (h₂ : Continuous H₂) : Continuous fun x ↦ twoStep v₁ v₂ H₁ H₂ x x := by
  have k : Continuous fun x ↦ x + v₁ x (-H₁ x) := continuous_id.add (hv₁.clm_apply h₁.neg)
  exact k.add (hv₂.clm_apply (h₂.comp k).neg)
theorem contractingWith_twoStep {K : ℝ≥0} {B ε ε' : ℝ} (h₂ : LipschitzWith K H₂)
    (hv₁ : LipschitzWith K v₁) (hv₂ : LipschitzWith K v₂) (hB₂ : ∀ x, ‖v₂ x‖ ≤ B) {y : E}
    (ha : ‖H₁ y‖ ≤ ε) (hc : ∀ p, ‖H₂ (y + v₁ p (-H₁ y))‖ ≤ ε')
    (h : K * ε + K * ε' + B * (K * (K * ε)) ≤ 1 / 2) :
    ContractingWith (1 / 2) fun p ↦ twoStep v₁ v₂ H₁ H₂ p y := by
  refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have e2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  change dist (twoStep v₁ v₂ H₁ H₂ p y) (twoStep v₁ v₂ H₁ H₂ q y) ≤ _
  rw [dist_eq_norm, dist_eq_norm, e2]
  have ha' : ‖-H₁ y‖ ≤ ε := by rwa [norm_neg]
  have hc' : ‖-H₂ (y + v₁ p (-H₁ y))‖ ≤ ε' := by
    rw [norm_neg]
    exact hc p
  have e : twoStep v₁ v₂ H₁ H₂ p y - twoStep v₁ v₂ H₁ H₂ q y =
      v₁ p (-H₁ y) - v₁ q (-H₁ y) +
        (v₂ p (-H₂ (y + v₁ p (-H₁ y))) - v₂ q (-H₂ (y + v₁ p (-H₁ y)))) +
        v₂ q (H₂ (y + v₁ q (-H₁ y)) - H₂ (y + v₁ p (-H₁ y))) := by
    simp only [twoStep, map_sub, map_neg]
    abel
  have t1 := norm_apply_sub_le hv₁ ha' p q
  have t2 := norm_apply_sub_le hv₂ hc' p q
  have t3 : ‖H₂ (y + v₁ q (-H₁ y)) - H₂ (y + v₁ p (-H₁ y))‖ ≤ K * (K * ‖p - q‖ * ε) := by
    refine (norm_sub_le_of_lipschitz h₂ _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [add_sub_add_left_eq_sub, norm_sub_rev]
    exact t1
  have t4 := ContinuousLinearMap.le_of_opNorm_le_of_le (f := v₂ q) (hB₂ q) t3
  have t5 := mul_le_mul_of_nonneg_right h (norm_nonneg (p - q))
  rw [e]
  refine (norm_three_le _ _ _).trans ?_
  linarith
theorem nonempty_homeomorph_of_shifts [CompleteSpace E] {Φ₁ G₁ : E → F₁} {Φ₂ G₂ : E → F₂} {K : ℝ≥0}
    {B b ε : ℝ} (h₁ : Continuous Φ₁) (h₂ : LipschitzWith K Φ₂) (hv₁ : LipschitzWith K v₁)
    (hv₂ : LipschitzWith K v₂) (hB₁ : ∀ x, ‖v₁ x‖ ≤ B) (hB₂ : ∀ x, ‖v₂ x‖ ≤ B)
    (hA : IsCompact {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b})
    (S : Shifts {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} v₁ v₂ ρ Φ₁ Φ₂)
    (T : Shifts {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} v₁ v₂ ρ G₁ G₂)
    (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    (c₁ : ∀ x, ‖G₁ x - Φ₁ x‖ ≤ ε) (c₂ : ∀ x, ‖G₂ x - Φ₂ x‖ ≤ ε)
    (m₀ : ε ≤ b) (m₁ : ε ≤ ρ) (m₂ : B * ε ≤ ρ) (m₃ : (1 + K * B) * ε ≤ ρ)
    (m₄ : (B + B * (1 + K * B)) * ε ≤ ρ)
    (m₅ : (K + K * (1 + K * B) + B * (K * K)) * ε ≤ 1 / 2) :
    Nonempty ({x | Φ₁ x = 0 ∧ Φ₂ x = 0} ≃ₜ {y | G₁ y = 0 ∧ G₂ y = 0}) := by
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (c₁ 0)
  have p0 : ∀ x : E, ‖x - x‖ ≤ ρ := by
    intro x
    rw [sub_self, norm_zero]
    exact ε0.trans m₁
  have mv : ∀ (p : E) (a : F₁), ‖a‖ ≤ ε → ‖v₁ p a‖ ≤ B * ε := fun p a ha ↦
    ContinuousLinearMap.le_of_opNorm_le_of_le (f := v₁ p) (hB₁ p) ha
  have sG₁ : ∀ x, Φ₁ x = 0 → ‖G₁ x‖ ≤ ε := by
    intro x hx
    have h := c₁ x
    rwa [hx, sub_zero] at h
  have sΦ₁ : ∀ y, G₁ y = 0 → ‖Φ₁ y‖ ≤ ε := by
    intro y hy
    have h := c₁ y
    rwa [hy, zero_sub, norm_neg] at h
  have sΦ : ∀ y, G₂ y = 0 → ‖Φ₂ y‖ ≤ ε := by
    intro y hy
    have h := c₂ y
    rwa [hy, zero_sub, norm_neg] at h
  have near : ∀ x z, ‖z - x‖ ≤ B * ε → ‖Φ₂ z - Φ₂ x‖ ≤ K * (B * ε) := fun x z hz ↦
    (norm_sub_le_of_lipschitz h₂ z x).trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
  have sG₂ : ∀ x, Φ₂ x = 0 → ∀ z, ‖z - x‖ ≤ B * ε → ‖G₂ z‖ ≤ (1 + K * B) * ε := by
    intro x hx z hz
    have h3 := near x z hz
    rw [hx, sub_zero] at h3
    have h4 := norm_add_le (G₂ z - Φ₂ z) (Φ₂ z)
    rw [sub_add_cancel] at h4
    linarith [c₂ z]
  have sΦ₂ : ∀ y, G₂ y = 0 → ∀ z, ‖z - y‖ ≤ B * ε → ‖Φ₂ z‖ ≤ (1 + K * B) * ε := by
    intro y hy z hz
    have h3 := near y z hz
    have h4 := norm_add_le (Φ₂ z - Φ₂ y) (Φ₂ y)
    rw [sub_add_cancel] at h4
    linarith [sΦ y hy]
  have fwd : ∀ x, Φ₁ x = 0 → Φ₂ x = 0 →
      (G₁ (twoStep v₁ v₂ G₁ G₂ x x) = 0 ∧ G₂ (twoStep v₁ v₂ G₁ G₂ x x) = 0) ∧
        twoStep v₁ v₂ Φ₁ Φ₂ x (twoStep v₁ v₂ G₁ G₂ x x) = x := by
    intro x hx1 hx2
    have xA : x ∈ {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} := by
      refine ⟨?_, ?_⟩
      · rw [hx1, norm_zero]
        exact ε0.trans m₀
      · rw [hx2, norm_zero]
        exact ε0.trans m₀
    have a1 := sG₁ x hx1
    have a1' : ‖-G₁ x‖ ≤ ε := by rwa [norm_neg]
    have a2 := mv x _ a1'
    have a3 : ‖G₂ (x + v₁ x (-G₁ x))‖ ≤ (1 + K * B) * ε :=
      sG₂ x hx2 _ (by rwa [add_sub_cancel_left])
    have a3' : ‖-G₂ (x + v₁ x (-G₁ x))‖ ≤ (1 + K * B) * ε := by rwa [norm_neg]
    exact ⟨T.twoStep_zero xA (p0 x) (a1.trans m₁) (a2.trans m₂) (a3.trans m₃),
      S.twoStep_add xA (p0 x) (a1'.trans m₁) (a2.trans m₂) (a3'.trans m₃) hx1 hx2⟩
  have con : ∀ y, G₁ y = 0 → G₂ y = 0 →
      ContractingWith (1 / 2) fun p ↦ twoStep v₁ v₂ Φ₁ Φ₂ p y := by
    intro y hy1 hy2
    have a1 := sΦ₁ y hy1
    have a1' : ‖-Φ₁ y‖ ≤ ε := by rwa [norm_neg]
    have a3 : ∀ p, ‖Φ₂ (y + v₁ p (-Φ₁ y))‖ ≤ (1 + K * B) * ε := fun p ↦
      sΦ₂ y hy2 _ (by rw [add_sub_cancel_left]; exact mv p _ a1')
    exact contractingWith_twoStep h₂ hv₁ hv₂ hB₂ a1 a3 (by linarith)
  let g : {x | Φ₁ x = 0 ∧ Φ₂ x = 0} → {y | G₁ y = 0 ∧ G₂ y = 0} := fun x ↦
    ⟨twoStep v₁ v₂ G₁ G₂ x x, (fwd x x.2.1 x.2.2).1⟩
  have hgc : Continuous g := by
    have h : Continuous fun x : {x | Φ₁ x = 0 ∧ Φ₂ x = 0} ↦ twoStep v₁ v₂ G₁ G₂ (x : E) (x : E) :=
      (continuous_twoStep hv₁.continuous hv₂.continuous hG₁ hG₂).comp continuous_subtype_val
    exact h.subtype_mk _
  have hginj : Function.Injective g := by
    intro x x' h
    have h0 : twoStep v₁ v₂ G₁ G₂ (x : E) (x : E) = twoStep v₁ v₂ G₁ G₂ (x' : E) (x' : E) :=
      congrArg Subtype.val h
    have k := (fwd x x.2.1 x.2.2).2
    have k' := fwd x' x'.2.1 x'.2.2
    rw [h0] at k
    exact Subtype.ext ((con _ k'.1.1 k'.1.2).fixedPoint_unique' k k'.2)
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, hy1, hy2⟩
    obtain ⟨x, hx⟩ : ∃ x, twoStep v₁ v₂ Φ₁ Φ₂ x y = x :=
      ⟨_, (con y hy1 hy2).fixedPoint_isFixedPt⟩
    have yA : y ∈ {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} := ⟨(sΦ₁ y hy1).trans m₀, (sΦ y hy2).trans m₀⟩
    have a1 := sΦ₁ y hy1
    have a1' : ‖-Φ₁ y‖ ≤ ε := by rwa [norm_neg]
    have a2 := mv x _ a1'
    have a3 : ‖Φ₂ (y + v₁ x (-Φ₁ y))‖ ≤ (1 + K * B) * ε :=
      sΦ₂ y hy2 _ (by rwa [add_sub_cancel_left])
    have a3' : ‖-Φ₂ (y + v₁ x (-Φ₁ y))‖ ≤ (1 + K * B) * ε := by rwa [norm_neg]
    have a4 := ContinuousLinearMap.le_of_opNorm_le_of_le (f := v₂ x) (hB₂ x) a3'
    have hp : ‖x - y‖ ≤ ρ := by
      have e : x - y = v₁ x (-Φ₁ y) + v₂ x (-Φ₂ (y + v₁ x (-Φ₁ y))) := by
        rw [sub_eq_iff_eq_add', ← add_assoc]
        exact hx.symm
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    have z := S.twoStep_zero yA hp (a1.trans m₁) (a2.trans m₂) (a3.trans m₃)
    have k : twoStep v₁ v₂ G₁ G₂ x (twoStep v₁ v₂ Φ₁ Φ₂ x y) = y :=
      T.twoStep_add yA hp (a1'.trans m₁) (a2.trans m₂) (a3'.trans m₃) hy1 hy2
    rw [hx] at z k
    exact ⟨⟨x, z⟩, Subtype.ext k⟩
  have hcl : IsClosed {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := by
    have k1 : IsClosed {x | Φ₁ x = 0} := isClosed_eq h₁ continuous_const
    have k2 : IsClosed {x | Φ₂ x = 0} := isClosed_eq h₂.continuous continuous_const
    exact k1.inter k2
  have hM : IsCompact {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := by
    refine hA.of_isClosed_subset hcl ?_
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [hx1, norm_zero]
      exact ε0.trans m₀
    · rw [hx2, norm_zero]
      exact ε0.trans m₀
  haveI : CompactSpace {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := isCompact_iff_compactSpace.1 hM
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hginj, hgsurj⟩) hgc⟩
end Steps
open scoped Manifold
theorem exists_smooth_structure_of_shifts {n : ℕ} {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (hE : finrank ℝ E = n + finrank ℝ F₁ + finrank ℝ F₂)
    {Φ₁ : E → F₁} {Φ₂ : E → F₂} {v₁ : E → F₁ →L[ℝ] E} {v₂ : E → F₂ →L[ℝ] E} {K : ℝ≥0} {B b : ℝ}
    (h₁ : LipschitzWith K Φ₁) (h₂ : LipschitzWith K Φ₂) (hv₁ : LipschitzWith K v₁)
    (hv₂ : LipschitzWith K v₂) (hB₁ : ∀ x, ‖v₁ x‖ ≤ B) (hB₂ : ∀ x, ‖v₂ x‖ ≤ B) (hb : 0 < b)
    (hA : IsCompact {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b})
    (s₁ : ∀ x, ‖Φ₁ x‖ ≤ b → ‖Φ₂ x‖ ≤ b → ∀ᶠ q : E × E × F₁ in 𝓝 (x, x, 0),
      Φ₁ (q.2.1 + v₁ q.1 q.2.2) = Φ₁ q.2.1 + q.2.2)
    (s₂ : ∀ x, ‖Φ₁ x‖ ≤ b → ‖Φ₂ x‖ ≤ b → ∀ᶠ q : E × E × F₂ in 𝓝 (x, x, 0),
      Φ₁ (q.2.1 + v₂ q.1 q.2.2) = Φ₁ q.2.1 ∧ Φ₂ (q.2.1 + v₂ q.1 q.2.2) = Φ₂ q.2.1 + q.2.2) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) {x | Φ₁ x = 0 ∧ Φ₂ x = 0},
      IsManifold (𝓡 n) ∞ {x | Φ₁ x = 0 ∧ Φ₂ x = 0} := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ρ, hρ, S⟩ := exists_shifts (v₁ := v₁) (v₂ := v₂) (H₁ := Φ₁) (H₂ := Φ₂) hA
    (fun x hx ↦ s₁ x hx.1 hx.2) (fun x hx ↦ s₂ x hx.1 hx.2)
  have hρ' : 0 < ρ / 2 := half_pos hρ
  obtain ⟨ε, ⟨⟨⟨⟨⟨m₀, m₁⟩, m₂⟩, m₃⟩, m₄⟩, m₅⟩, hε⟩ :=
    (((((((eventually_mul_le 1 hb).and (eventually_mul_le 1 hρ')).and
      (eventually_mul_le B hρ')).and (eventually_mul_le (1 + K * B) hρ')).and
      (eventually_mul_le (B + B * (1 + K * B)) hρ')).and
      (eventually_mul_le (K + K * (1 + K * B) + B * (K * K)) one_half_pos)).and
      eventually_pos).exists
  obtain ⟨r, ⟨r1, r2⟩, hr⟩ :=
    (((eventually_mul_le K hε).and (eventually_mul_le 1 hρ')).and eventually_pos).exists
  obtain ⟨G₁, hG₁, P₁, c₁⟩ := exists_smooth_approx h₁ hr
  obtain ⟨G₂, hG₂, P₂, c₂⟩ := exists_smooth_approx h₂ hr
  have T : Shifts {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} v₁ v₂ (ρ / 2) G₁ G₂ :=
    S.smooth (by linarith) P₁ P₂
  obtain ⟨e⟩ := nonempty_homeomorph_of_shifts h₁.continuous h₂ hv₁ hv₂ hB₁ hB₂ hA
    (S.mono (half_le_self hρ.le)) T hG₁.continuous hG₂.continuous (fun x ↦ (c₁ x).trans r1)
    (fun x ↦ (c₂ x).trans r1) (by linarith) (by linarith) m₂ m₃ m₄ m₅
  refine exists_smooth_structure_of_level (F := F₁ × F₂) (N := {y | G₁ y = 0 ∧ G₂ y = 0})
    (by rw [hE, Module.finrank_prod, add_assoc]) ?_ e
  rintro y ⟨hy1, hy2⟩
  have y1 : ‖Φ₁ y‖ ≤ b := by
    have h := (c₁ y).trans r1
    rw [hy1, zero_sub, norm_neg] at h
    linarith
  have y2 : ‖Φ₂ y‖ ≤ b := by
    have h := (c₂ y).trans r1
    rw [hy2, zero_sub, norm_neg] at h
    linarith
  have yA : y ∈ {x | ‖Φ₁ x‖ ≤ b ∧ ‖Φ₂ x‖ ≤ b} := ⟨y1, y2⟩
  have p0 : ‖y - y‖ ≤ ρ / 2 := by
    rw [sub_self, norm_zero]
    exact hρ'.le
  have d11 : ∀ a : F₁, fderiv ℝ G₁ y (v₁ y a) = a := by
    intro a
    refine fderiv_eq_of_shift hG₁ ?_
    filter_upwards [eventually_norm_smul_le a hρ'] with t ht
    have h := T.one y yA y y (t • a) p0 p0 ht
    rwa [map_smul] at h
  have d12 : ∀ c : F₂, fderiv ℝ G₁ y (v₂ y c) = 0 := by
    intro c
    refine fderiv_eq_of_shift hG₁ ?_
    filter_upwards [eventually_norm_smul_le c hρ'] with t ht
    have h := T.two y yA y y (t • c) p0 p0 ht
    rw [map_smul] at h
    rw [h, smul_zero, add_zero]
  have d22 : ∀ c : F₂, fderiv ℝ G₂ y (v₂ y c) = c := by
    intro c
    refine fderiv_eq_of_shift hG₂ ?_
    filter_upwards [eventually_norm_smul_le c hρ'] with t ht
    have h := T.three y yA y y (t • c) p0 p0 ht
    rwa [map_smul] at h
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d : fderiv ℝ (fun z ↦ (G₁ z, G₂ z)) y = (fderiv ℝ G₁ y).prod (fderiv ℝ G₂ y) :=
    ((hG₁.differentiable hne y).hasFDerivAt.prodMk (hG₂.differentiable hne y).hasFDerivAt).fderiv
  refine ⟨fun z ↦ (G₁ z, G₂ z), hG₁.prodMk hG₂, ?_, Eventually.of_forall fun z ↦
    ⟨fun h ↦ Prod.ext h.1 h.2, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩⟩
  rw [d]
  rintro ⟨a, c⟩
  refine ⟨v₁ y a + v₂ y (c - fderiv ℝ G₂ y (v₁ y a)), Prod.ext ?_ ?_⟩
  · change fderiv ℝ G₁ y (v₁ y a + v₂ y (c - fderiv ℝ G₂ y (v₁ y a))) = a
    rw [map_add, d11, d12, add_zero]
  · change fderiv ℝ G₂ y (v₁ y a + v₂ y (c - fderiv ℝ G₂ y (v₁ y a))) = c
    rw [map_add, d22, add_sub_cancel]
end SmoothCAT
end
section
open Filter Set Topology
open scoped Manifold ContDiff NNReal
namespace SmoothCAT
theorem HasSmoothStructure.of_homeomorph {n : ℕ} {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (h : HasSmoothStructure n Q) (g : P ≃ₜ Q) : HasSmoothStructure n P := by
  obtain ⟨cQ, mQ⟩ := h
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) P :=
    { atlas := {e | ∃ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Q, e = g.toOpenPartialHomeomorph.trans c}
      chartAt := fun x => g.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin n)) (g x))
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_univ x, mem_chart_source (EuclideanSpace ℝ (Fin n)) (g x)⟩
      chart_mem_atlas := fun x =>
        ⟨chartAt (EuclideanSpace ℝ (Fin n)) (g x), chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (g x), rfl⟩ }
  refine ⟨cs, isManifold_of_contDiffOn (𝓡 n) ∞ P ?_⟩
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have k : ContDiffOn ℝ ∞ ((𝓡 n) ∘ (c.symm ≫ₕ c') ∘ (𝓡 n).symm)
      ((𝓡 n).symm ⁻¹' (c.symm ≫ₕ c').source ∩ range (𝓡 n)) :=
    (mem_groupoid_of_pregroupoid.1 ((contDiffGroupoid ∞ (𝓡 n)).compatible hc hc')).1
  refine ContDiffOn.congr (k.mono fun z hz => ⟨?_, hz.2⟩) fun z _ => ?_
  · have h := hz.1
    rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h ⊢
    have h1 : (𝓡 n).symm z ∈ (g.toOpenPartialHomeomorph.trans c).target := h.1
    have h2 : (g.toOpenPartialHomeomorph.trans c).symm ((𝓡 n).symm z) ∈
        (g.toOpenPartialHomeomorph.trans c').source := h.2
    rw [OpenPartialHomeomorph.trans_target] at h1
    rw [OpenPartialHomeomorph.trans_source] at h2
    have h3 : g (g.symm (c.symm ((𝓡 n).symm z))) ∈ c'.source := h2.2
    rw [g.apply_symm_apply] at h3
    exact ⟨h1.1, h3⟩
  · change c' (g (g.symm (c.symm ((𝓡 n).symm z)))) = c' (c.symm ((𝓡 n).symm z))
    rw [g.apply_symm_apply]
theorem lip_family {ι P Q : Type*} [Fintype ι] [PseudoEMetricSpace P] [PseudoEMetricSpace Q] {f : ι → P → Q}
    (h : ∀ i, ∃ K, LipschitzWith K (f i)) : ∃ K, ∀ i, LipschitzWith K (f i) := by
  choose K hK using h
  exact ⟨Finset.univ.sup K, fun i => (hK i).weaken (Finset.le_sup (Finset.mem_univ i))⟩
theorem lip_pi {ι P : Type*} [Fintype ι] [PseudoEMetricSpace P] {f : ι → P → ℝ}
    (h : ∀ i, ∃ K, LipschitzWith K (f i)) : ∃ K, LipschitzWith K fun x i => f i x := by
  obtain ⟨K, hK⟩ := lip_family h
  exact ⟨K, fun x y => edist_pi_le_iff.2 fun i => hK i x y⟩
theorem lip_sum {ι P Q : Type*} [Fintype ι] [PseudoEMetricSpace P] [NormedAddCommGroup Q] {f : ι → P → Q}
    (h : ∀ i, ∃ K, LipschitzWith K (f i)) : ∃ K, LipschitzWith K fun x => ∑ i, f i x := by
  classical
  have key : ∀ S : Finset ι, ∃ K, LipschitzWith K fun x => ∑ i ∈ S, f i x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, LipschitzWith.const 0⟩
    | insert a S ha ih =>
      obtain ⟨K, hK⟩ := h a
      obtain ⟨K', hK'⟩ := ih
      simp only [Finset.sum_insert ha]
      exact ⟨K + K', hK.add hK'⟩
  exact key Finset.univ
theorem lip_sum_smul {ι P Q : Type*} [Fintype ι] [PseudoEMetricSpace P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : ι → P → ℝ} (L : ι → Q) (h : ∀ i, ∃ K, LipschitzWith K (f i)) :
    ∃ K, LipschitzWith K fun x => ∑ i, f i x • L i := by
  refine lip_sum (f := fun i x => f i x • L i) fun i => ?_
  obtain ⟨K, hK⟩ := h i
  exact ⟨_, (ContinuousLinearMap.toSpanSingleton ℝ (L i)).lipschitz.comp hK⟩
theorem norm_sum_smul_le {ι Q : Type*} [Fintype ι] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {f : ι → ℝ}
    (h : ∀ i, |f i| ≤ 1) (L : ι → Q) : ‖∑ i, f i • L i‖ ≤ ∑ i, ‖L i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h i)
theorem lip_const_mul (c : ℝ) : ∃ K, LipschitzWith K fun r : ℝ => c * r := by
  refine ⟨‖c‖₊, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  have e : dist (c * a) (c * b) = ‖c‖ * dist a b := by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs]
  exact e.le
theorem lip_div {P : Type*} [PseudoMetricSpace P] {f D : P → ℝ} (hf : ∃ K, LipschitzWith K f)
    (hD : ∃ K, LipschitzWith K D) (h1 : ∀ x, 1 / 4 ≤ D x) (h2 : ∀ x, |f x| ≤ D x) :
    ∃ K, LipschitzWith K fun x => f x / D x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨K', hK'⟩ := hD
  refine ⟨4 * (K + K'), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have a1 := hK.dist_le_mul x y
  have a2 := hK'.dist_le_mul x y
  have px : 0 < D x := by linarith [h1 x]
  have py : 0 < D y := by linarith [h1 y]
  change dist (f x / D x) (f y / D y) ≤ _
  rw [Real.dist_eq] at a1 a2 ⊢
  have e : f x * D y - D x * f y = (f x - f y) * D y - f y * (D x - D y) := by ring
  rw [div_sub_div _ _ px.ne' py.ne', e, abs_div, abs_of_pos (mul_pos px py), div_le_iff₀ (mul_pos px py)]
  have b1 := norm_sub_le ((f x - f y) * D y) (f y * (D x - D y))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos py] at b1
  have b2 := mul_le_mul_of_nonneg_right a1 py.le
  have b3 := mul_le_mul (h2 y) a2 (abs_nonneg _) py.le
  have b4 : 0 ≤ ((K : ℝ) + K') * dist x y * D y :=
    mul_nonneg (mul_nonneg (add_nonneg K.coe_nonneg K'.coe_nonneg) dist_nonneg) py.le
  have b5 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * D x by linarith [h1 x]) b4
  push_cast
  linarith
noncomputable def fanRamp (r : ℝ) : ℝ := max 0 (min 1 (3 - 4 * r))
theorem fanRamp_mem (r : ℝ) : 0 ≤ fanRamp r ∧ fanRamp r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem fanRamp_eq_zero {r : ℝ} (h : 3 / 4 ≤ r) : fanRamp r = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))
theorem lt_of_fanRamp_ne {r : ℝ} (h : fanRamp r ≠ 1) : 1 / 2 < r := by
  by_contra k
  have k' := not_lt.1 k
  apply h
  unfold fanRamp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem lip_fanRamp : ∃ K, LipschitzWith K fanRamp := by
  obtain ⟨K, hK⟩ := lip_const_mul 4
  exact ⟨_, (((LipschitzWith.const (α := ℝ) (3 : ℝ)).sub hK).const_min 1).const_max 0⟩
noncomputable def fanEdge (s r : ℝ) : ℝ := max (-s) (min s (16 * r))
theorem abs_fanEdge_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (r : ℝ) : |fanEdge s r| ≤ 1 :=
  abs_le.2 ⟨(neg_le_neg s1).trans (le_max_left _ _), max_le (by linarith) ((min_le_left _ _).trans s1)⟩
theorem abs_add_fanEdge {s r u c : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : s = 0 ∨ 1 / 8 ≤ |r|)
    (hc : |u - r| + |c| < 1 / 8) : |u + fanEdge s r * c| = |u| + s * c := by
  rcases h with h | h
  · have e : fanEdge s r = 0 := by
      unfold fanEdge
      rw [h, neg_zero]
      exact max_eq_left (min_le_left _ _)
    rw [e, h, zero_mul, add_zero, add_zero]
  · have hs : |s * c| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg s0]
      exact mul_le_of_le_one_left (abs_nonneg c) s1
    have c0 := abs_nonneg c
    have n1 := neg_abs_le (s * c)
    rcases le_abs.1 h with k | k
    · have e : fanEdge s r = s := by
        unfold fanEdge
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      have hu : |c| < u := by linarith [neg_abs_le (u - r)]
      have p : 0 < u + s * c := by linarith
      rw [e, abs_of_pos p, abs_of_pos (by linarith : 0 < u)]
    · have e : fanEdge s r = -s := by
        unfold fanEdge
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      have hu : |c| < -u := by linarith [le_abs_self (u - r)]
      have p : u + -s * c < 0 := by linarith
      rw [e, abs_of_neg p, abs_of_neg (by linarith : u < 0)]
      ring
theorem lip_fanEdge {P : Type*} [PseudoEMetricSpace P] {s r : P → ℝ} (hs : ∃ K, LipschitzWith K s)
    (hr : ∃ K, LipschitzWith K r) : ∃ K, LipschitzWith K fun x => fanEdge (s x) (r x) := by
  obtain ⟨K, hK⟩ := hs
  obtain ⟨K', hK'⟩ := hr
  obtain ⟨L, hL⟩ := lip_const_mul 16
  exact ⟨_, hK.neg.max (hK.min (hL.comp hK'))⟩
theorem exists_pos_of_sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra n
  exact absurd h (not_lt.2 (Finset.sum_nonpos fun i _ => not_lt.1 fun k => n ⟨i, k⟩))
variable {V W E : Type*} [Fintype V] [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]
section Moves
variable {K : Cx V} {X : V → Cx W} {t : V ⊕ W → E → ℝ} {lam : E → ℝ} {w : V ⊕ W → E} {y : V → E}
theorem IsFan.shift_one (h : IsFan K X t lam w y) (a : V ⊕ W) (q : E) (r : ℝ)
    (hr : r ≠ 0 → 0 < t a q ∧ 0 < t a q + r) :
    lam (q + r • w a) = lam q ∧ t a (q + r • w a) = t a q + r ∧
      ∀ u, u ≠ a → t u (q + r • w a) = t u q := by
  by_cases r0 : r = 0
  · have e : q + r • w a = q := by rw [r0, zero_smul, add_zero]
    rw [e, r0, add_zero]
    exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · exact h.shift a q r (hr r0).1 (hr r0).2
theorem IsFan.shift_sum (h : IsFan K X t lam w y) (p : E) (r : V ⊕ W → ℝ)
    (hr : ∀ u, r u ≠ 0 → 0 < t u p ∧ 0 < t u p + r u) :
    lam (p + ∑ u, r u • w u) = lam p ∧ ∀ u, t u (p + ∑ u', r u' • w u') = t u p + r u := by
  classical
  have key : ∀ S : Finset (V ⊕ W), lam (p + ∑ u ∈ S, r u • w u) = lam p ∧
      (∀ u ∈ S, t u (p + ∑ u' ∈ S, r u' • w u') = t u p + r u) ∧
        ∀ u, u ∉ S → t u (p + ∑ u' ∈ S, r u' • w u') = t u p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, add_zero]
      exact ⟨rfl, fun u hu => absurd hu (Finset.notMem_empty u), fun _ _ => rfl⟩
    | insert a S ha ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e : p + ∑ u ∈ insert a S, r u • w u = p + ∑ u ∈ S, r u • w u + r a • w a := by
        rw [Finset.sum_insert ha]
        abel
      obtain ⟨s1, s2, s3⟩ := h.shift_one a (p + ∑ u ∈ S, r u • w u) (r a) fun k => by
        rw [i3 a ha]
        exact hr a k
      rw [e]
      refine ⟨s1.trans i1, fun u hu => ?_, fun u hu => ?_⟩
      · rcases Finset.mem_insert.1 hu with k | k
        · rw [k, s2, i3 a ha]
        · have ne : u ≠ a := fun e' => ha (e' ▸ k)
          rw [s3 u ne, i2 u k]
      · have ne : u ≠ a := fun e' => hu (Finset.mem_insert.2 (Or.inl e'))
        rw [s3 u ne, i3 u fun k => hu (Finset.mem_insert_of_mem k)]
  obtain ⟨k1, k2, -⟩ := key Finset.univ
  exact ⟨k1, fun u => k2 u (Finset.mem_univ u)⟩
theorem IsFan.cross_sum (h : IsFan K X t lam w y) {C : ℝ≥0} (hC : ∀ u, LipschitzWith C (t u)) (p : E)
    (r : V → ℝ) (hr : ∀ v, r v ≠ 0 → (C : ℝ) * ∑ v', ‖r v' • y v'‖ < t (Sum.inl v) p) :
    lam (p + ∑ v, r v • y v) = lam p + ∑ v, r v := by
  classical
  have pos : ∀ (S : Finset V) (v : V), r v ≠ 0 → 0 < t (Sum.inl v) (p + ∑ v' ∈ S, r v' • y v') := by
    intro S v hv
    have k := (hC (Sum.inl v)).dist_le_mul (p + ∑ v' ∈ S, r v' • y v') p
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at k
    have k2 : ‖∑ v' ∈ S, r v' • y v'‖ ≤ ∑ v', ‖r v' • y v'‖ :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => norm_nonneg _)
    have k3 := mul_le_mul_of_nonneg_left k2 C.coe_nonneg
    have k4 := neg_abs_le (t (Sum.inl v) (p + ∑ v' ∈ S, r v' • y v') - t (Sum.inl v) p)
    linarith [hr v hv]
  have key : ∀ S : Finset V, lam (p + ∑ v ∈ S, r v • y v) = lam p + ∑ v ∈ S, r v := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have e : p + ∑ v ∈ insert a S, r v • y v = p + ∑ v ∈ S, r v • y v + r a • y a := by
        rw [Finset.sum_insert ha]
        abel
      by_cases ra : r a = 0
      · have e0 : r a • y a = 0 := by rw [ra, zero_smul]
        rw [e, e0, add_zero, ih, Finset.sum_insert ha, ra, zero_add]
      · have k := h.cross a (p + ∑ v ∈ S, r v • y v) (r a) (pos S a ra) (by
          rw [← e]
          exact pos (insert a S) a ra)
        rw [e, k, ih, Finset.sum_insert ha]
        ring
  exact key Finset.univ
end Moves
noncomputable def fanEqs (t : V ⊕ W → E → ℝ) (x : E × (W → ℝ)) : ℝ × (W → ℝ) :=
  ((∑ v, t (Sum.inl v) x.1) - 1, fun i => |x.2 i| + t (Sum.inr i) x.1 - 1)
noncomputable def fanThr (V : Type*) [Fintype V] : ℝ := 1 / (8 * ((Fintype.card V : ℝ) + 1))
theorem fanThr_pos (V : Type*) [Fintype V] : 0 < fanThr V := by
  unfold fanThr
  positivity
theorem fanThr_le (V : Type*) [Fintype V] : fanThr V ≤ 1 / 8 := by
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  unfold fanThr
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem card_mul_fanThr_le (V : Type*) [Fintype V] : (Fintype.card V : ℝ) * fanThr V ≤ 1 / 8 := by
  have n0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  unfold fanThr
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith
noncomputable def fanBump (t : V ⊕ W → E → ℝ) (v : V) (p : E) : ℝ := max (t (Sum.inl v) p - fanThr V) 0
noncomputable def fanDen (t : V ⊕ W → E → ℝ) (p : E) : ℝ := max (1 / 4) (∑ v, fanBump t v p)
noncomputable def fanWeight (t : V ⊕ W → E → ℝ) : V ⊕ W → E → ℝ :=
  Sum.elim (fun v p => fanBump t v p / fanDen t p) fun i p => 1 - fanRamp (t (Sum.inr i) p)
section Weights
variable (t : V ⊕ W → E → ℝ)
theorem fanBump_nonneg (v : V) (p : E) : 0 ≤ fanBump t v p := le_max_right _ _
theorem fanDen_pos (p : E) : 0 < fanDen t p :=
  lt_of_lt_of_le (by norm_num) (le_max_left (1 / 4 : ℝ) (∑ v, fanBump t v p))
theorem fanBump_le_den (v : V) (p : E) : fanBump t v p ≤ fanDen t p :=
  (Finset.single_le_sum (f := fun v => fanBump t v p) (fun v _ => fanBump_nonneg t v p)
    (Finset.mem_univ v)).trans (le_max_right _ _)
theorem fanWeight_mem (u : V ⊕ W) (p : E) : 0 ≤ fanWeight t u p ∧ fanWeight t u p ≤ 1 := by
  rcases u with v | i
  · change 0 ≤ fanBump t v p / fanDen t p ∧ fanBump t v p / fanDen t p ≤ 1
    exact ⟨div_nonneg (fanBump_nonneg t v p) (fanDen_pos t p).le,
      (div_le_one (fanDen_pos t p)).2 (fanBump_le_den t v p)⟩
  · have k := fanRamp_mem (t (Sum.inr i) p)
    change 0 ≤ 1 - fanRamp (t (Sum.inr i) p) ∧ 1 - fanRamp (t (Sum.inr i) p) ≤ 1
    exact ⟨sub_nonneg.2 k.2, sub_le_self _ k.1⟩
theorem abs_fanWeight_le (u : V ⊕ W) (p : E) : |fanWeight t u p| ≤ 1 := by
  rw [abs_of_nonneg (fanWeight_mem t u p).1]
  exact (fanWeight_mem t u p).2
theorem lt_of_fanWeight_ne {u : V ⊕ W} {p : E} (h : fanWeight t u p ≠ 0) : fanThr V < t u p := by
  rcases u with v | i
  · by_contra k
    have e : fanBump t v p = 0 := max_eq_right (by linarith [not_lt.1 k])
    apply h
    change fanBump t v p / fanDen t p = 0
    rw [e, zero_div]
  · have k : 1 / 2 < t (Sum.inr i) p := lt_of_fanRamp_ne fun e => h (by
      change 1 - fanRamp (t (Sum.inr i) p) = 0
      rw [e, sub_self])
    linarith [fanThr_le V]
theorem sum_fanWeight {p : E} (h : 1 / 2 < ∑ v, t (Sum.inl v) p) : ∑ v, fanWeight t (Sum.inl v) p = 1 := by
  have k : (∑ v, t (Sum.inl v) p) - Fintype.card V * fanThr V ≤ ∑ v, fanBump t v p := by
    calc (∑ v, t (Sum.inl v) p) - Fintype.card V * fanThr V
        = ∑ v, (t (Sum.inl v) p - fanThr V) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v, fanBump t v p := Finset.sum_le_sum fun _ _ => le_max_left _ _
  have c := card_mul_fanThr_le V
  have e : fanDen t p = ∑ v, fanBump t v p := max_eq_right (by linarith)
  change ∑ v, fanBump t v p / fanDen t p = 1
  rw [← Finset.sum_div, e]
  exact div_self (by linarith : 0 < ∑ v, fanBump t v p).ne'
variable {t}
theorem lip_fanWeight (ht : ∀ u, ∃ K, LipschitzWith K (t u)) (u : V ⊕ W) :
    ∃ K, LipschitzWith K (fanWeight t u) := by
  have hb : ∀ v, ∃ K, LipschitzWith K (fanBump t v) := fun v => by
    obtain ⟨K, hK⟩ := ht (Sum.inl v)
    exact ⟨_, (hK.sub (LipschitzWith.const (fanThr V))).max_const 0⟩
  rcases u with v | i
  · obtain ⟨K, hK⟩ := lip_sum hb
    change ∃ K, LipschitzWith K fun p => fanBump t v p / fanDen t p
    refine lip_div (f := fanBump t v) (D := fanDen t) (hb v) ⟨K, hK.const_max (1 / 4)⟩
      (fun _ => le_max_left _ _) fun p => ?_
    rw [abs_of_nonneg (fanBump_nonneg t v p)]
    exact fanBump_le_den t v p
  · obtain ⟨K, hK⟩ := ht (Sum.inr i)
    obtain ⟨L, hL⟩ := lip_fanRamp
    change ∃ K, LipschitzWith K fun p => 1 - fanRamp (t (Sum.inr i) p)
    exact ⟨_, (LipschitzWith.const (α := E) (1 : ℝ)).sub (hL.comp hK)⟩
end Weights
noncomputable def fanCo : V ⊕ W → ℝ × (W → ℝ) →L[ℝ] ℝ :=
  Sum.elim (fun _ => ContinuousLinearMap.fst ℝ ℝ (W → ℝ)) fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W => ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (W → ℝ))
theorem abs_fanCo_le (u : V ⊕ W) (q : ℝ × (W → ℝ)) : |fanCo u q| ≤ ‖q‖ := by
  rcases u with _ | i
  · change |q.1| ≤ ‖q‖
    exact norm_fst_le q
  · change |q.2 i| ≤ ‖q‖
    exact (norm_le_pi_norm q.2 i).trans (norm_snd_le q)
noncomputable def fanField₁ (t : V ⊕ W → E → ℝ) (y : V → E) (x : E × (W → ℝ)) : ℝ →L[ℝ] E × (W → ℝ) :=
  ∑ v, fanWeight t (Sum.inl v) x.1 • (ContinuousLinearMap.id ℝ ℝ).smulRight ((y v, 0) : E × (W → ℝ))
noncomputable def fanField₂ [DecidableEq W] (t : V ⊕ W → E → ℝ) (w : V ⊕ W → E) (x : E × (W → ℝ)) :
    ℝ × (W → ℝ) →L[ℝ] E × (W → ℝ) :=
  (∑ u, fanWeight t u x.1 • (fanCo u).smulRight ((w u, 0) : E × (W → ℝ))) +
    ∑ i, fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) •
      (fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))
section Fields
variable {t : V ⊕ W → E → ℝ}
theorem lip_fanEqs (ht : ∀ u, ∃ K, LipschitzWith K (t u)) : ∃ K, LipschitzWith K (fanEqs t) := by
  have c1 : ∀ v, ∃ K, LipschitzWith K fun x : E × (W → ℝ) => t (Sum.inl v) x.1 := fun v => by
    obtain ⟨K, hK⟩ := ht (Sum.inl v)
    exact ⟨_, hK.comp LipschitzWith.prod_fst⟩
  have c2 : ∀ i, ∃ K, LipschitzWith K fun x : E × (W → ℝ) => |x.2 i| + t (Sum.inr i) x.1 - 1 := fun i => by
    obtain ⟨K, hK⟩ := ht (Sum.inr i)
    have a : LipschitzWith 1 fun r : ℝ => |r| := lipschitzWith_one_norm
    have b : LipschitzWith (1 * 1) fun x : E × (W → ℝ) => x.2 i :=
      (LipschitzWith.eval (α := fun _ : W => ℝ) i).comp LipschitzWith.prod_snd
    exact ⟨_, ((a.comp b).add (hK.comp LipschitzWith.prod_fst)).sub (LipschitzWith.const 1)⟩
  obtain ⟨K₁, h₁⟩ := lip_sum c1
  obtain ⟨K₂, h₂⟩ := lip_pi c2
  exact ⟨_, (h₁.sub (LipschitzWith.const 1)).prodMk h₂⟩
theorem lip_fanField₁ (ht : ∀ u, ∃ K, LipschitzWith K (t u)) (y : V → E) :
    ∃ K, LipschitzWith K (fanField₁ t y : E × (W → ℝ) → ℝ →L[ℝ] E × (W → ℝ)) := by
  refine lip_sum_smul (f := fun v (x : E × (W → ℝ)) => fanWeight t (Sum.inl v) x.1)
    (fun v => (ContinuousLinearMap.id ℝ ℝ).smulRight ((y v, 0) : E × (W → ℝ))) fun v => ?_
  obtain ⟨K, hK⟩ := lip_fanWeight ht (Sum.inl v)
  exact ⟨_, hK.comp LipschitzWith.prod_fst⟩
theorem lip_fanField₂ [DecidableEq W] (ht : ∀ u, ∃ K, LipschitzWith K (t u)) (w : V ⊕ W → E) :
    ∃ K, LipschitzWith K (fanField₂ t w) := by
  have h1 := lip_sum_smul (f := fun u (x : E × (W → ℝ)) => fanWeight t u x.1)
    (fun u => (fanCo u).smulRight ((w u, 0) : E × (W → ℝ))) fun u => by
      obtain ⟨K, hK⟩ := lip_fanWeight ht u
      exact ⟨_, hK.comp LipschitzWith.prod_fst⟩
  have h2 := lip_sum_smul
    (f := fun i (x : E × (W → ℝ)) => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i))
    (fun i => (fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))) fun i => by
      obtain ⟨K, hK⟩ := ht (Sum.inr i)
      obtain ⟨L, hL⟩ := lip_fanRamp
      exact lip_fanEdge ⟨_, hL.comp (hK.comp LipschitzWith.prod_fst)⟩
        ⟨_, (LipschitzWith.eval (α := fun _ : W => ℝ) i).comp LipschitzWith.prod_snd⟩
  obtain ⟨K₁, h1⟩ := h1
  obtain ⟨K₂, h2⟩ := h2
  exact ⟨K₁ + K₂, h1.add h2⟩
theorem exists_fanField₁_le (t : V ⊕ W → E → ℝ) (y : V → E) :
    ∃ B, ∀ x : E × (W → ℝ), ‖fanField₁ t y x‖ ≤ B :=
  ⟨∑ v, ‖(ContinuousLinearMap.id ℝ ℝ).smulRight ((y v, 0) : E × (W → ℝ))‖, fun x =>
    norm_sum_smul_le (f := fun v => fanWeight t (Sum.inl v) x.1)
      (fun v => abs_fanWeight_le t (Sum.inl v) x.1) _⟩
theorem exists_fanField₂_le [DecidableEq W] (t : V ⊕ W → E → ℝ) (w : V ⊕ W → E) :
    ∃ B, ∀ x : E × (W → ℝ), ‖fanField₂ t w x‖ ≤ B := by
  refine ⟨(∑ u, ‖(fanCo u).smulRight ((w u, 0) : E × (W → ℝ))‖) +
    ∑ i, ‖(fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))‖, fun x => ?_⟩
  unfold fanField₂
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_sum_smul_le (f := fun u => fanWeight t u x.1) (fun u => abs_fanWeight_le t u x.1) _
  · refine norm_sum_smul_le (f := fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i)) (fun i => ?_) _
    have k := fanRamp_mem (t (Sum.inr i) x.1)
    exact abs_fanEdge_le k.1 k.2 _
theorem sum_smulRight_apply {ι F Q : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (f : ι → ℝ) (l : ι → F →L[ℝ] ℝ) (L : ι → Q) (q : F) :
    (∑ i, f i • (l i).smulRight (L i)) q = ∑ i, (f i * l i q) • L i := by
  rw [sum_apply]
  exact Finset.sum_congr rfl fun i _ => smul_smul (f i) (l i q) (L i)
theorem sum_smul_left {ι : Type*} [Fintype ι] (c : ι → ℝ) (L : ι → E) :
    ∑ i, c i • ((L i, 0) : E × (W → ℝ)) = (∑ i, c i • L i, 0) := by
  refine Prod.ext ?_ ?_
  · exact Prod.fst_sum.trans (Finset.sum_congr rfl fun _ _ => rfl)
  · exact Prod.snd_sum.trans (Finset.sum_eq_zero fun i _ => (smul_zero (c i) : c i • (0 : W → ℝ) = 0))
theorem sum_smul_single [DecidableEq W] (c : W → ℝ) :
    ∑ i, c i • ((0, Pi.single i 1) : E × (W → ℝ)) = (0, c) := by
  refine Prod.ext ?_ (funext fun j => ?_)
  · exact Prod.fst_sum.trans (Finset.sum_eq_zero fun i _ => (smul_zero (c i) : c i • (0 : E) = 0))
  · rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · change c j * (Pi.single j 1 : W → ℝ) j = c j
      rw [Pi.single_eq_same, mul_one]
    · intro i _ hi
      change c i * (Pi.single i 1 : W → ℝ) j = 0
      rw [Pi.single_eq_of_ne hi.symm, mul_zero]
    · exact fun k => absurd (Finset.mem_univ j) k
theorem fanField₁_apply (y : V → E) (x : E × (W → ℝ)) (a : ℝ) :
    fanField₁ t y x a = (∑ v, (fanWeight t (Sum.inl v) x.1 * a) • y v, 0) :=
  (sum_smulRight_apply (fun v => fanWeight t (Sum.inl v) x.1) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    (fun v => ((y v, 0) : E × (W → ℝ))) a).trans
      (sum_smul_left (fun v => fanWeight t (Sum.inl v) x.1 * a) y)
theorem fanField₂_apply [DecidableEq W] (w : V ⊕ W → E) (x : E × (W → ℝ)) (q : ℝ × (W → ℝ)) :
    fanField₂ t w x q = (∑ u, (fanWeight t u x.1 * fanCo u q) • w u,
      fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i) := by
  have e1 : (∑ u, fanWeight t u x.1 • (fanCo u).smulRight ((w u, 0) : E × (W → ℝ))) q =
      (∑ u, (fanWeight t u x.1 * fanCo u q) • w u, 0) :=
    (sum_smulRight_apply (fun u => fanWeight t u x.1) fanCo (fun u => ((w u, 0) : E × (W → ℝ))) q).trans
      (sum_smul_left (fun u => fanWeight t u x.1 * fanCo u q) w)
  have e2 : (∑ i, fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) •
      (fanCo (Sum.inr i : V ⊕ W)).smulRight ((0, Pi.single i 1) : E × (W → ℝ))) q =
        (0, fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i) :=
    (sum_smulRight_apply (fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i))
      (fun i => fanCo (Sum.inr i : V ⊕ W)) (fun i => ((0, Pi.single i 1) : E × (W → ℝ))) q).trans
        (sum_smul_single fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i)
  unfold fanField₂
  rw [add_apply, e1, e2, Prod.mk_add_mk, add_zero, zero_add]
end Fields
section Shifts
variable {K : Cx V} {X : V → Cx W} {t : V ⊕ W → E → ℝ} {lam : E → ℝ} {w : V ⊕ W → E} {y : V → E}
theorem le_of_lipschitz {f : E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (x z : E × (W → ℝ)) :
    f x.1 - C * dist z x ≤ f z.1 := by
  have k1 := hf.dist_le_mul z.1 x.1
  have k2 : dist z.1 x.1 ≤ dist z x := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have k3 := mul_le_mul_of_nonneg_left k2 C.coe_nonneg
  rw [Real.dist_eq] at k1
  linarith [neg_abs_le (f z.1 - f x.1)]
theorem IsFan.add_fanField₁ (h : IsFan K X t lam w y) {C : ℝ≥0} (hC : ∀ u, LipschitzWith C (t u))
    {x z : E × (W → ℝ)} {a : ℝ} (hx : 1 / 2 < ∑ v, t (Sum.inl v) x.1)
    (hs : C * dist z x + C * (∑ v, ‖y v‖) * ‖a‖ < fanThr V) :
    lam (z + fanField₁ t y x a).1 = lam z.1 + a := by
  have b : ∑ v, ‖(fanWeight t (Sum.inl v) x.1 * a) • y v‖ ≤ (∑ v, ‖y v‖) * ‖a‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc ‖(fanWeight t (Sum.inl v) x.1 * a) • y v‖
        = ‖fanWeight t (Sum.inl v) x.1‖ * (‖y v‖ * ‖a‖) := by
          rw [norm_smul, norm_mul]
          ring
      _ ≤ ‖y v‖ * ‖a‖ := mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (abs_fanWeight_le t (Sum.inl v) x.1)
  have b2 := mul_le_mul_of_nonneg_left b C.coe_nonneg
  have side : ∀ v, fanWeight t (Sum.inl v) x.1 * a ≠ 0 →
      (C : ℝ) * ∑ v', ‖(fanWeight t (Sum.inl v') x.1 * a) • y v'‖ < t (Sum.inl v) z.1 := by
    intro v hv
    have k1 := lt_of_fanWeight_ne t (left_ne_zero_of_mul hv)
    have k2 := le_of_lipschitz (hC (Sum.inl v)) x z
    linarith
  have k : lam (z.1 + ∑ v, (fanWeight t (Sum.inl v) x.1 * a) • y v) =
      lam z.1 + ∑ v, fanWeight t (Sum.inl v) x.1 * a :=
    h.cross_sum hC z.1 (fun v => fanWeight t (Sum.inl v) x.1 * a) side
  rw [← Finset.sum_mul, sum_fanWeight t hx, one_mul] at k
  rw [fanField₁_apply]
  exact k
theorem IsFan.add_fanField₂ [DecidableEq W] (h : IsFan K X t lam w y) {C : ℝ≥0}
    (hC : ∀ u, LipschitzWith C (t u)) {x z : E × (W → ℝ)} {q : ℝ × (W → ℝ)}
    (hx : 1 / 2 < ∑ v, t (Sum.inl v) x.1) (hi : ∀ i, 7 / 8 < |x.2 i| + t (Sum.inr i) x.1)
    (hs : ((C : ℝ) + 1) * dist z x + 1 * ‖q‖ < fanThr V) :
    lam (z + fanField₂ t w x q).1 = lam z.1 ∧
      fanEqs t (z + fanField₂ t w x q) = fanEqs t z + q := by
  have d0 : 0 ≤ dist z x := dist_nonneg
  have d1 : 0 ≤ (C : ℝ) * dist z x := mul_nonneg C.coe_nonneg d0
  have q0 := norm_nonneg q
  have side : ∀ u, fanWeight t u x.1 * fanCo u q ≠ 0 →
      0 < t u z.1 ∧ 0 < t u z.1 + fanWeight t u x.1 * fanCo u q := by
    intro u hu
    have k1 := lt_of_fanWeight_ne t (left_ne_zero_of_mul hu)
    have k2 := le_of_lipschitz (hC u) x z
    have k3 : |fanWeight t u x.1 * fanCo u q| ≤ ‖q‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_fanWeight_le t u x.1)).trans (abs_fanCo_le u q)
    have k4 := neg_abs_le (fanWeight t u x.1 * fanCo u q)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ u, (fanWeight t u x.1 * fanCo u q) • w u := ⟨_, rfl⟩
  obtain ⟨k1, k2⟩ : lam (z.1 + S) = lam z.1 ∧
      ∀ u, t u (z.1 + S) = t u z.1 + fanWeight t u x.1 * fanCo u q := by
    rw [hS]
    exact h.shift_sum z.1 (fun u => fanWeight t u x.1 * fanCo u q) side
  have e : fanField₂ t w x q = (S, fun i => fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i) := by
    rw [hS]
    exact fanField₂_apply w x q
  rw [e]
  refine ⟨k1, Prod.ext ?_ (funext fun i => ?_)⟩
  · have a1 : ∑ v, t (Sum.inl v) (z.1 + S) = (∑ v, t (Sum.inl v) z.1) + q.1 := by
      calc ∑ v, t (Sum.inl v) (z.1 + S)
          = ∑ v, (t (Sum.inl v) z.1 + fanWeight t (Sum.inl v) x.1 * q.1) :=
            Finset.sum_congr rfl fun v _ => k2 (Sum.inl v)
        _ = (∑ v, t (Sum.inl v) z.1) + q.1 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fanWeight t hx, one_mul]
    change (∑ v, t (Sum.inl v) (z.1 + S)) - 1 = (∑ v, t (Sum.inl v) z.1) - 1 + q.1
    rw [a1]
    ring
  · have a1 : t (Sum.inr i) (z.1 + S) =
        t (Sum.inr i) z.1 + (1 - fanRamp (t (Sum.inr i) x.1)) * q.2 i := k2 (Sum.inr i)
    have m := fanRamp_mem (t (Sum.inr i) x.1)
    have m1 : fanRamp (t (Sum.inr i) x.1) = 0 ∨ 1 / 8 ≤ |x.2 i| := by
      rcases le_or_gt (3 / 4) (t (Sum.inr i) x.1) with k | k
      · exact Or.inl (fanRamp_eq_zero k)
      · exact Or.inr (by linarith [hi i])
    have m2 : |z.2 i - x.2 i| ≤ dist z x := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact (dist_le_pi_dist z.2 x.2 i).trans (le_max_right _ _)
    have m3 : |q.2 i| ≤ ‖q‖ := (norm_le_pi_norm q.2 i).trans (norm_snd_le q)
    have a2 := abs_add_fanEdge m.1 m.2 m1 (u := z.2 i) (c := q.2 i) (by linarith [fanThr_le V])
    change |z.2 i + fanEdge (fanRamp (t (Sum.inr i) x.1)) (x.2 i) * q.2 i| + t (Sum.inr i) (z.1 + S) - 1 =
      |z.2 i| + t (Sum.inr i) z.1 - 1 + q.2 i
    rw [a1, a2]
    ring
theorem abs_fanEqs_fst_le {x : E × (W → ℝ)} {b : ℝ} (hx : ‖fanEqs t x‖ ≤ b) :
    |(∑ v, t (Sum.inl v) x.1) - 1| ≤ b :=
  (norm_fst_le (fanEqs t x)).trans hx
theorem abs_fanEqs_snd_le {x : E × (W → ℝ)} {b : ℝ} (hx : ‖fanEqs t x‖ ≤ b) (i : W) :
    |(|x.2 i| + t (Sum.inr i) x.1 - 1)| ≤ b :=
  (norm_le_pi_norm (fanEqs t x).2 i).trans ((norm_snd_le (fanEqs t x)).trans hx)
theorem eventually_small {G F : Type*} [NormedAddCommGroup G] [NormedAddCommGroup F] (x : G) (a b : ℝ) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ q : G × G × F in 𝓝 (x, x, 0), a * dist q.2.1 q.1 + b * ‖q.2.2‖ < c := by
  have k1 : Continuous fun q : G × G × F => dist q.2.1 q.1 :=
    (continuous_fst.comp continuous_snd).dist continuous_fst
  have k2 : Continuous fun q : G × G × F => ‖q.2.2‖ := (continuous_snd.comp continuous_snd).norm
  have k : Continuous fun q : G × G × F => a * dist q.2.1 q.1 + b * ‖q.2.2‖ :=
    (continuous_const.mul k1).add (continuous_const.mul k2)
  exact (k.tendsto' (x, x, 0) 0 (by simp)).eventually_lt_const hc
theorem eventually_half_lt (ct : ∀ u, Continuous (t u)) {x : E × (W → ℝ)} (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ x' : E × (W → ℝ) in 𝓝 x, 1 / 2 < ∑ v, t (Sum.inl v) x'.1 := by
  have c : Continuous fun x' : E × (W → ℝ) => ∑ v, t (Sum.inl v) x'.1 :=
    continuous_finsetSum _ fun v _ => (ct (Sum.inl v)).comp continuous_fst
  have k : 1 / 2 < ∑ v, t (Sum.inl v) x.1 := by linarith [(abs_le.1 (abs_fanEqs_fst_le hx)).1]
  exact (c.tendsto x).eventually_const_lt k
theorem eventually_forall_lt (ct : ∀ u, Continuous (t u)) {x : E × (W → ℝ)} (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ x' : E × (W → ℝ) in 𝓝 x, ∀ i, 7 / 8 < |x'.2 i| + t (Sum.inr i) x'.1 := by
  refine eventually_all.2 fun i => ?_
  have c1 : Continuous fun x' : E × (W → ℝ) => x'.2 i := (continuous_apply i).comp continuous_snd
  have c2 : Continuous fun x' : E × (W → ℝ) => t (Sum.inr i) x'.1 := (ct (Sum.inr i)).comp continuous_fst
  have c : Continuous fun x' : E × (W → ℝ) => |x'.2 i| + t (Sum.inr i) x'.1 := c1.abs.add c2
  have k : 7 / 8 < |x.2 i| + t (Sum.inr i) x.1 := by linarith [(abs_le.1 (abs_fanEqs_snd_le hx i)).1]
  exact (c.tendsto x).eventually_const_lt k
theorem IsFan.eventually_fanField₁ (h : IsFan K X t lam w y) {x : E × (W → ℝ)}
    (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ q : (E × (W → ℝ)) × (E × (W → ℝ)) × ℝ in 𝓝 (x, x, 0),
      lam (q.2.1 + fanField₁ t y q.1 q.2.2).1 = lam q.2.1.1 + q.2.2 := by
  obtain ⟨C, hC, -⟩ := h.lipschitz
  have m1 := (continuous_fst.tendsto' (x, x, (0 : ℝ)) x rfl).eventually
    (eventually_half_lt (fun u => (hC u).continuous) hx)
  have m2 := eventually_small (F := ℝ) x (C : ℝ) (C * ∑ v, ‖y v‖) (fanThr_pos V)
  filter_upwards [m1, m2] with q e1 e2
  exact h.add_fanField₁ hC e1 e2
theorem IsFan.eventually_fanField₂ [DecidableEq W] (h : IsFan K X t lam w y) {x : E × (W → ℝ)}
    (hx : ‖fanEqs t x‖ ≤ 1 / 16) :
    ∀ᶠ q : (E × (W → ℝ)) × (E × (W → ℝ)) × (ℝ × (W → ℝ)) in 𝓝 (x, x, 0),
      lam (q.2.1 + fanField₂ t w q.1 q.2.2).1 = lam q.2.1.1 ∧
        fanEqs t (q.2.1 + fanField₂ t w q.1 q.2.2) = fanEqs t q.2.1 + q.2.2 := by
  obtain ⟨C, hC, -⟩ := h.lipschitz
  have ct := fun u => (hC u).continuous
  have m1 := (continuous_fst.tendsto' (x, x, (0 : ℝ × (W → ℝ))) x rfl).eventually
    ((eventually_half_lt ct hx).and (eventually_forall_lt ct hx))
  have m2 := eventually_small (F := ℝ × (W → ℝ)) x ((C : ℝ) + 1) 1 (fanThr_pos V)
  filter_upwards [m1, m2] with q e1 e2
  exact h.add_fanField₂ hC e1.1 e1.2 e2
theorem IsFan.isCompact_eqs [FiniteDimensional ℝ E] (h : IsFan K X t lam w y) :
    IsCompact {x : E × (W → ℝ) | ‖lam x.1‖ ≤ 1 / 16 ∧ ‖fanEqs t x‖ ≤ 1 / 16} := by
  obtain ⟨C, hC⟩ := h.proper
  obtain ⟨C', ht, hl⟩ := h.lipschitz
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨_, k⟩ := lip_fanEqs fun u => ⟨C', ht u⟩
  have c1 : Continuous fun x : E × (W → ℝ) => lam x.1 := hl.continuous.comp continuous_fst
  have cl : IsClosed {x : E × (W → ℝ) | ‖lam x.1‖ ≤ 1 / 16 ∧ ‖fanEqs t x‖ ≤ 1 / 16} :=
    (isClosed_le c1.norm continuous_const).inter (isClosed_le k.continuous.norm continuous_const)
  refine ((isCompact_closedBall (0 : E) (|C| * (2 + 2 * Fintype.card W))).prod
    (isCompact_closedBall (0 : W → ℝ) 2)).of_isClosed_subset cl fun x hx => ?_
  obtain ⟨h1, h2⟩ := hx
  have h1' : |lam x.1| ≤ 1 / 16 := h1
  have m := abs_le.1 (abs_fanEqs_fst_le h2)
  have hi := fun i => abs_le.1 (abs_fanEqs_snd_le h2 i)
  obtain ⟨v, hv⟩ := exists_pos_of_sum (show 0 < ∑ v, t (Sum.inl v) x.1 by linarith [m.1])
  have s0 : 0 ≤ |lam x.1| + ∑ u, t u x.1 :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun u _ => h.nonneg u _)
  have b : |lam x.1| + ∑ u, t u x.1 ≤ 2 + 2 * Fintype.card W := by
    have k1 : ∑ i, t (Sum.inr i) x.1 ≤ Fintype.card W * 2 := by
      calc ∑ i, t (Sum.inr i) x.1 ≤ ∑ _i : W, (2 : ℝ) :=
            Finset.sum_le_sum fun i _ => by linarith [(hi i).2, abs_nonneg (x.2 i)]
        _ = Fintype.card W * 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.sum_sum_type]
    linarith [m.2]
  refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
  · calc ‖x.1‖ ≤ C * (|lam x.1| + ∑ u, t u x.1) := hC x.1 v hv
      _ ≤ |C| * (|lam x.1| + ∑ u, t u x.1) := mul_le_mul_of_nonneg_right (le_abs_self C) s0
      _ ≤ |C| * (2 + 2 * Fintype.card W) := mul_le_mul_of_nonneg_left b (abs_nonneg C)
  · refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun i => ?_
    have k1 : |x.2 i| ≤ 2 := by linarith [(hi i).2, h.nonneg (Sum.inr i) x.1]
    exact k1
end Shifts
noncomputable section Homeomorphism
variable {K : Cx V} {X : V → Cx W} {t : V ⊕ W → E → ℝ} {lam : E → ℝ} {w : V ⊕ W → E} {y : V → E}
def fanCoords (q : (V → ℝ) × (W → ℝ)) : V ⊕ W → ℝ :=
  Sum.elim q.1 fun i => min (q.2 i) (2 - q.2 i)
def fanPoint (w : V ⊕ W → E) (q : (V → ℝ) × (W → ℝ)) : E × (W → ℝ) :=
  (∑ u, fanCoords q u • w u, fun i => 1 - q.2 i)
def fanBack (t : V ⊕ W → E → ℝ) (x : E × (W → ℝ)) : (V → ℝ) × (W → ℝ) :=
  (fun v => t (Sum.inl v) x.1, fun i => 1 - x.2 i)
theorem continuous_fanPoint (w : V ⊕ W → E) : Continuous (fanPoint w) := by
  have a : ∀ i, Continuous fun q : (V → ℝ) × (W → ℝ) => q.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have c : ∀ u, Continuous fun q : (V → ℝ) × (W → ℝ) => fanCoords q u := by
    rintro (v | i)
    · change Continuous fun q : (V → ℝ) × (W → ℝ) => q.1 v
      exact (continuous_apply v).comp continuous_fst
    · change Continuous fun q : (V → ℝ) × (W → ℝ) => min (q.2 i) (2 - q.2 i)
      exact (a i).min (continuous_const.sub (a i))
  have c1 : Continuous fun q : (V → ℝ) × (W → ℝ) => ∑ u, fanCoords q u • w u :=
    continuous_finsetSum _ fun u _ => (c u).smul continuous_const
  have c2 : Continuous fun q : (V → ℝ) × (W → ℝ) => fun i => 1 - q.2 i :=
    continuous_pi fun i => continuous_const.sub (a i)
  exact c1.prodMk c2
theorem continuous_fanBack (ct : ∀ u, Continuous (t u)) : Continuous (fanBack t) := by
  have c1 : Continuous fun x : E × (W → ℝ) => fun v => t (Sum.inl v) x.1 :=
    continuous_pi fun v => (ct (Sum.inl v)).comp continuous_fst
  have a : ∀ i, Continuous fun x : E × (W → ℝ) => x.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have c2 : Continuous fun x : E × (W → ℝ) => fun i => 1 - x.2 i :=
    continuous_pi fun i => continuous_const.sub (a i)
  exact c1.prodMk c2
theorem abs_one_sub_add_min (r : ℝ) : |1 - r| + min r (2 - r) = 1 := by
  rcases le_total r 1 with h | h
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
    ring
theorem min_two_sub_ne_zero {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : min r (2 - r) ≠ 0 ↔ 0 < r ∧ r < 2 := by
  constructor
  · intro k
    refine ⟨h0.lt_of_ne' fun e => k ?_, h2.lt_of_ne fun e => k ?_⟩
    · rw [e, sub_zero]
      exact min_eq_left zero_le_two
    · rw [e, sub_self]
      exact min_eq_right zero_le_two
  · rintro ⟨k1, k2⟩
    exact (lt_min k1 (sub_pos.2 k2)).ne'
theorem isMixed_fanCoords {q : (V → ℝ) × (W → ℝ)} (hq : q ∈ body K X) : IsMixed K X (fanCoords q) := by
  classical
  obtain ⟨⟨-, h1, s₀, hs₀, hs⟩, h2, h3⟩ := hq
  have mv : ∀ v, v ∈ Finset.univ.filter (fun v => q.1 v ≠ 0) ↔ q.1 v ≠ 0 := fun v => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ v)
  have mi : ∀ i, i ∈ Finset.univ.filter (fun i => min (q.2 i) (2 - q.2 i) ≠ 0) ↔
      min (q.2 i) (2 - q.2 i) ≠ 0 := fun i => by
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ i)
  refine ⟨Finset.univ.filter fun v => q.1 v ≠ 0, Finset.univ.filter fun i => min (q.2 i) (2 - q.2 i) ≠ 0,
    ?_, fun hn v hv => ?_, mv, mi⟩
  · have sub : Finset.univ.filter (fun v => q.1 v ≠ 0) ⊆ s₀ := fun v hv => hs v ((mv v).1 hv)
    obtain ⟨v, hv⟩ := exists_pos_of_sum (show 0 < ∑ v, q.1 v by
      rw [h1]
      exact one_pos)
    exact (K.isRelLowerSet_faces hs₀).2 sub ⟨v, (mv v).2 hv.ne'⟩
  · exact h3 _ hn (fun i => (mi i).trans (min_two_sub_ne_zero (h2 i).1 (h2 i).2)) v ((mv v).1 hv)
theorem IsFan.fanPoint_mem (h : IsFan K X t lam w y) {q : (V → ℝ) × (W → ℝ)} (hq : q ∈ body K X) :
    (lam (fanPoint w q).1 = 0 ∧ fanEqs t (fanPoint w q) = 0) ∧ fanBack t (fanPoint w q) = q := by
  have hq' := hq
  obtain ⟨⟨b1, b2, -⟩, b3, -⟩ := hq'
  have n0 : ∀ u, 0 ≤ fanCoords q u := by
    rintro (v | i)
    · exact b1 v
    · change 0 ≤ min (q.2 i) (2 - q.2 i)
      exact le_min (b3 i).1 (sub_nonneg.2 (b3 i).2)
  obtain ⟨k1, k2⟩ := h.coord (fanCoords q) n0 (isMixed_fanCoords hq)
  refine ⟨⟨k1, Prod.ext ?_ (funext fun i => ?_)⟩, Prod.ext (funext fun v => ?_) (funext fun i => ?_)⟩
  · have e : ∑ v, t (Sum.inl v) (fanPoint w q).1 = 1 :=
      (Finset.sum_congr rfl fun v _ => k2 (Sum.inl v)).trans b2
    exact sub_eq_zero.2 e
  · have e : t (Sum.inr i) (fanPoint w q).1 = min (q.2 i) (2 - q.2 i) := k2 (Sum.inr i)
    change |1 - q.2 i| + t (Sum.inr i) (fanPoint w q).1 - 1 = 0
    rw [e, abs_one_sub_add_min, sub_self]
  · exact k2 (Sum.inl v)
  · exact sub_sub_cancel 1 (q.2 i)
theorem IsFan.fanBack_mem (h : IsFan K X t lam w y) {x : E × (W → ℝ)}
    (hx : lam x.1 = 0 ∧ fanEqs t x = 0) : fanBack t x ∈ body K X ∧ fanPoint w (fanBack t x) = x := by
  obtain ⟨h1, h2⟩ := hx
  have m : ∑ v, t (Sum.inl v) x.1 = 1 := sub_eq_zero.1 (congrArg Prod.fst h2)
  have hi : ∀ i, |x.2 i| + t (Sum.inr i) x.1 = 1 := fun i =>
    sub_eq_zero.1 (congrFun (congrArg Prod.snd h2) i)
  obtain ⟨v₀, hv₀⟩ := exists_pos_of_sum (show 0 < ∑ v, t (Sum.inl v) x.1 by
    rw [m]
    exact one_pos)
  obtain ⟨⟨s, T, hs, hT, s1, t1⟩, e⟩ := h.mixed x.1 v₀ h1 hv₀
  constructor
  · refine ⟨⟨fun v => h.nonneg (Sum.inl v) x.1, m, s, hs, fun v hv => (s1 v).2 hv⟩, fun i => ?_,
      fun T' hn hT' v hv => ?_⟩
    · have a1 := hi i
      have a2 := h.nonneg (Sum.inr i) x.1
      change 0 ≤ 1 - x.2 i ∧ 1 - x.2 i ≤ 2
      exact ⟨by linarith [le_abs_self (x.2 i)], by linarith [neg_abs_le (x.2 i)]⟩
    · have e' : T' = T := by
        ext i
        refine (hT' i).trans (Iff.trans ?_ (t1 i).symm)
        change 0 < 1 - x.2 i ∧ 1 - x.2 i < 2 ↔ t (Sum.inr i) x.1 ≠ 0
        have a1 := hi i
        constructor
        · rintro ⟨b1, b2⟩
          have b3 : |x.2 i| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
          have b4 : 0 < t (Sum.inr i) x.1 := by linarith
          exact b4.ne'
        · intro b1
          have b2 : 0 < t (Sum.inr i) x.1 := (h.nonneg (Sum.inr i) x.1).lt_of_ne' b1
          have b3 := abs_lt.1 (show |x.2 i| < 1 by linarith)
          exact ⟨by linarith [b3.2], by linarith [b3.1]⟩
      rw [e'] at hn ⊢
      exact hT hn v ((s1 v).2 hv)
  · refine Prod.ext ?_ (funext fun i => sub_sub_cancel 1 (x.2 i))
    refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) e
    have e' : fanCoords (fanBack t x) u = t u x.1 := by
      rcases u with _ | i
      · rfl
      · change min (1 - x.2 i) (2 - (1 - x.2 i)) = t (Sum.inr i) x.1
        have k := abs_one_sub_add_min (1 - x.2 i)
        rw [sub_sub_cancel] at k
        linarith [hi i]
    exact congrArg (fun r : ℝ => r • w u) e'
theorem IsFan.nonempty_homeomorph (h : IsFan K X t lam w y) :
    Nonempty (body K X ≃ₜ {x : E × (W → ℝ) | lam x.1 = 0 ∧ fanEqs t x = 0}) := by
  obtain ⟨C, hC, -⟩ := h.lipschitz
  have c1 := continuous_fanPoint w
  have c2 := continuous_fanBack fun u => (hC u).continuous
  exact ⟨{
    toFun := fun q => ⟨fanPoint w q, (h.fanPoint_mem q.2).1⟩
    invFun := fun x => ⟨fanBack t x, (h.fanBack_mem x.2).1⟩
    left_inv := fun q => Subtype.ext (h.fanPoint_mem q.2).2
    right_inv := fun x => Subtype.ext (h.fanBack_mem x.2).2
    continuous_toFun := (c1.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (c2.comp continuous_subtype_val).subtype_mk _ }⟩
end Homeomorphism
theorem bodyOfFan (n : ℕ) : BodyOfFan n := by
  intro V W _ _ K X E _ _ t lam w y hE h
  classical
  haveI : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [hE]
    omega)
  obtain ⟨C, hC, hl⟩ := h.lipschitz
  have ht : ∀ u, ∃ K, LipschitzWith K (t u) := fun u => ⟨C, hC u⟩
  obtain ⟨L, hL⟩ := lip_fanEqs ht
  obtain ⟨L₁, hL₁⟩ := lip_fanField₁ ht y
  obtain ⟨L₂, hL₂⟩ := lip_fanField₂ ht w
  obtain ⟨B₁, hB₁⟩ := exists_fanField₁_le t y
  obtain ⟨B₂, hB₂⟩ := exists_fanField₂_le t w
  obtain ⟨g⟩ := h.nonempty_homeomorph
  have hl' : LipschitzWith (C * 1) fun x : E × (W → ℝ) => lam x.1 := hl.comp LipschitzWith.prod_fst
  have d1 : Module.finrank ℝ (E × (W → ℝ)) = n + 2 + Fintype.card W := by
    rw [Module.finrank_prod, hE, Module.finrank_fintype_fun_eq_card]
  have d2 : Module.finrank ℝ (ℝ × (W → ℝ)) = 1 + Fintype.card W := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
  have d3 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have d : Module.finrank ℝ (E × (W → ℝ)) =
      n + Module.finrank ℝ ℝ + Module.finrank ℝ (ℝ × (W → ℝ)) := by omega
  have s : HasSmoothStructure n {x : E × (W → ℝ) | lam x.1 = 0 ∧ fanEqs t x = 0} :=
    exists_smooth_structure_of_shifts (n := n) (E := E × (W → ℝ)) (F₁ := ℝ) (F₂ := ℝ × (W → ℝ)) d
      (Φ₁ := fun x : E × (W → ℝ) => lam x.1) (Φ₂ := fanEqs t)
      (v₁ := fanField₁ t y) (v₂ := fanField₂ t w) (K := max (max (C * 1) L) (max L₁ L₂)) (B := max B₁ B₂)
      (b := 1 / 16) (hl'.weaken ((le_max_left _ _).trans (le_max_left _ _)))
      (hL.weaken ((le_max_right _ _).trans (le_max_left _ _)))
      (hL₁.weaken ((le_max_left _ _).trans (le_max_right _ _)))
      (hL₂.weaken ((le_max_right _ _).trans (le_max_right _ _)))
      (fun x => (hB₁ x).trans (le_max_left _ _)) (fun x => (hB₂ x).trans (le_max_right _ _)) (by norm_num)
      h.isCompact_eqs (fun _ _ hx => h.eventually_fanField₁ hx) fun _ _ hx => h.eventually_fanField₂ hx
  exact s.of_homeomorph g
end SmoothCAT
end
namespace SmoothCAT
open Thicken Fan Set
variable {V J : Type} [PartialOrder J]
def chains (L : J → Finset V) (v : V) : Cx J where
  faces := {t | t.Nonempty ∧ (∀ i ∈ t, v ∈ L i) ∧ ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i}
  isRelLowerSet_faces := by
    rintro t ⟨ht,h,hc⟩
    exact ⟨ht,fun s hs hn => ⟨hn,fun i hi => h i (hs hi),
      fun i hi j hj => hc i (hs hi) j (hs hj)⟩⟩
end SmoothCAT
namespace SmoothCAT
open Thicken Fan Set
variable {V U : Type}
def posAxes (V : Type) : Set (V ⊕ V → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ v, x (.inl v) = 0 ∨ x (.inr v) = 0}
def total {R : Type} (C : Set (R → ℝ)) (V : Type) : Prop :=
  IsConeOfFaces C ∧ ∃ T : (R → ℝ) →ₗ[ℝ] (V → ℝ), InjOn T C ∧ ∀ p, ∃ x ∈ C, T x = p
theorem axes_total (V : Type) : total (posAxes V) V := by
  let T : (V ⊕ V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    LinearMap.pi fun v => LinearMap.proj (.inl v) - LinearMap.proj (.inr v)
  refine ⟨⟨fun _ h => h.1,fun x hx y hy h => ⟨hy,fun v => ?_⟩⟩,T,?_,?_⟩
  · rcases hx.2 v with a|a
    · exact .inl (by_contra fun b => h _ b a)
    · exact .inr (by_contra fun b => h _ b a)
  · intro x hx y hy he
    have hh (v : V) : x (.inl v) = y (.inl v) ∧ x (.inr v) = y (.inr v) := by
      have e : x (.inl v) - x (.inr v) = y (.inl v) - y (.inr v) := congrFun he v
      have a := hx.1 (.inl v)
      have b := hx.1 (.inr v)
      have c := hy.1 (.inl v)
      have d := hy.1 (.inr v)
      rcases hx.2 v with h|h <;> rcases hy.2 v with k|k <;> constructor <;> linarith
    exact funext (Sum.rec (fun v => (hh v).1) (fun v => (hh v).2))
  · intro p
    refine ⟨Sum.elim (fun v => max (p v) 0) (fun v => max (-p v) 0),⟨?_,?_⟩,?_⟩
    · rintro (v|v) <;> exact le_max_right _ _
    · intro v
      change max (p v) 0 = 0 ∨ max (-p v) 0 = 0
      rcases le_total (p v) 0 with h|h
      · exact .inl (max_eq_right h)
      · exact .inr (max_eq_right (neg_nonpos.mpr h))
    · funext v
      change max (p v) 0 - max (-p v) 0 = p v
      grind
def aug (K : Cx V) : Set (Finset V) := {s | s = ∅ ∨ s ∈ K.faces}
theorem aug_sub {K : Cx V} {s t : Finset V} (hs : s ∈ aug K) (ht : t ⊆ s) (hn : t.Nonempty) :
    t ∈ K.faces := by
  rcases hs with h|h
  · exact (hn.ne_empty (Finset.subset_empty.mp (h ▸ ht))).elim
  · exact (K.isRelLowerSet_faces h).2 ht hn
variable [Fintype V] [Fintype U] [DecidableEq U] [DecidableEq V]
def subdiv (K : Cx V) (C : Set (V ⊕ U → ℝ)) :=
  chainCone Sum.inl (aug K) (cells Sum.inl (aug K) C) id
theorem subdiv_total (K : Cx V) {C : Set (V ⊕ U → ℝ)} (h : total C V)
    (hc : ∀ s ∈ aug K, ∃ z ∈ C, ∀ v ∈ s, z (.inl v) ≠ 0) : total (subdiv K C) V := by
  obtain ⟨hC,T,hi,hs⟩ := h
  have h0 : ∅ ∈ aug K := Or.inl rfl
  have hsub : ∀ s ∈ aug K, ∀ t ⊆ s, t ∈ aug K := by
    intro s h t ht
    rcases t.eq_empty_or_nonempty with h'|h'
    · exact Or.inl h'
    · exact Or.inr (aug_sub h ht h')
  have g := isSlice (L := 0) (io := Sum.inl) Sum.inl_injective h0 hsub hC hc (fun _ => rfl)
  rw [show zeros C 0 = C by ext x; simp [zeros]] at g
  refine ⟨isConeOfFaces_chainCone _ _ _ _,T.comp (chainMap Sum.inl (cvec C)),?_,?_⟩
  · exact fun _ hx _ hy e => g.injOn hx hy (hi (g.maps _ hx) (g.maps _ hy) e)
  · intro p
    obtain ⟨z,hz,rfl⟩ := hs p
    obtain ⟨x,hx,rfl⟩ := g.exists_preimage hz
    exact ⟨x,hx,rfl⟩
theorem twice (K : Cx V) : total (subdiv K (subdiv K (posAxes V))) V := by
  apply subdiv_total
  · apply subdiv_total K (axes_total V)
    exact fun _ _ => ⟨Sum.elim (fun _ => 1) (fun _ => 0),
      ⟨by rintro (v|v); exact zero_le_one; exact le_rfl,fun _ => .inr rfl⟩,fun _ _ => one_ne_zero⟩
  · intro s hs
    refine ⟨Sum.elim (fun v => if v ∈ s then (1:ℝ) else 0) (fun _ => 0),
      ⟨?_,⟨s,hs,?_⟩,fun _ h => (h rfl).elim,fun _ _ h => (h rfl).elim⟩,?_⟩
    · rintro (v|v)
      · exact ite_nonneg zero_le_one le_rfl
      · exact le_rfl
    · exact fun v h => by_contra fun hv => h (if_neg hv)
    · exact fun v hv => (if_pos hv).trans_ne one_ne_zero
end SmoothCAT
namespace SmoothCAT
open Thicken Fan Set
variable {V J R : Type} [Fintype V] [Fintype J] [Fintype R] [DecidableEq R]
set_option maxHeartbeats 1300000 in
theorem fan_chart (K : Cx V) (X : V → Cx J) {C : Set (R → ℝ)} (ht : total C V)
    (q : V ⊕ J → R) (hq : Function.Injective q)
    (hm : ∀ x ∈ C, ∀ v, 0 < x (q (.inl v)) →
      IsMixed K X (x ∘ q) ∧ ∀ k ∉ range q, x k = 0)
    (hr : ∀ a, (∀ u, 0 ≤ a u) → IsMixed K X a →
      ∃ x ∈ C, (∀ u, x (q u) = a u) ∧ ∀ k ∉ range q, x k = 0) :
    ∃ (t : V ⊕ J → (V → ℝ) × ℝ → ℝ) (w : V ⊕ J → (V → ℝ) × ℝ) (y : V → (V → ℝ) × ℝ), IsFan K X t Prod.snd w y := by
  obtain ⟨hC,T,hi,hs⟩ := ht
  obtain ⟨g,g1,g2,g3,c,hc⟩ := exists_inverse hC hi hs
  let E := (V → ℝ) × ℝ
  let w : V ⊕ J → (V → ℝ) × ℝ := fun u => (T (unitVec (q u)),0)
  let t : V ⊕ J → (V → ℝ) × ℝ → ℝ := fun u p => g p.1 (q u)
  have nn (u) (p) : 0 ≤ t u p := hC.nonneg _ (g1 _) _
  have eq (x : R → ℝ) (hx : ∀ k ∉ range q, x k = 0) :
      ∑ u, x (q u) • w u = (T x, (0:ℝ)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      change ∑ u, x (q u) • T (unitVec (q u)) = T x
      have ht : T x = ∑ k, x k • T (unitVec k) := LinearMap.pi_apply_eq_sum_univ T x
      rw [ht]
      refine Fintype.sum_of_injective q hq _ (fun k => x k • T (unitVec k)) ?_ (fun _ => rfl)
      intro k h
      rw [hx k h,zero_smul]
    · simp [Prod.snd_sum,w]
  refine ⟨t,w,fun _ => (0,1),⟨?_,nn,?_,?_,?_,?_,?_⟩⟩
  · refine ⟨max (1*c*1) 1,fun u => ?_,LipschitzWith.prod_snd.weaken (le_max_right _ _)⟩
    exact (((LipschitzWith.eval (α := fun _ : R => ℝ) (q u)).comp hc).comp
      LipschitzWith.prod_fst).weaken (le_max_left _ _)
  · intro u p r hp hr
    have h := apply_add_unit hC g1 g2 g3 (p := p.1) (u := q u) (r := r) hp hr
    refine ⟨by simp [w],?_,fun u' hu => ?_⟩
    · change g (p.1 + r • T (unitVec (q u))) (q u) = g p.1 (q u) + r
      simp [h,unitVec]
    · change g (p.1 + r • T (unitVec (q u))) (q u') = g p.1 (q u')
      rw [h]
      simp [unitVec,hq.ne hu.symm]
  · intro v p r _ _
    simp
  · intro p v h hp
    obtain ⟨ha,hz⟩ := hm _ (g1 p.1) v hp
    refine ⟨ha,(eq _ hz).trans ?_⟩
    exact Prod.ext (g2 _) h.symm
  · intro a ha h
    obtain ⟨x,hx,e,z⟩ := hr a ha h
    have ee := eq x z
    simp_rw [e] at ee
    rw [ee]
    refine ⟨rfl,fun u => ?_⟩
    exact (congrFun (g3 x hx) (q u)).trans (e u)
  · obtain ⟨A,hA⟩ := (finite_range fun u => ‖(w u).1‖).bddAbove
    let B := max A 1
    have b : 1 ≤ B := le_max_right _ _
    have b0 : 0 ≤ B := zero_le_one.trans b
    refine ⟨B,fun p v hp => ?_⟩
    have hs : 0 ≤ ∑ u, t u p := Finset.sum_nonneg fun i _ => nn i p
    rw [Prod.norm_def,Real.norm_eq_abs]
    apply max_le
    · have he := congrArg Prod.fst (eq (g p.1) (hm _ (g1 p.1) v hp).2)
      rw [Prod.fst_sum,g2] at he
      calc
        ‖p.1‖ = ‖∑ u, t u p • (w u).1‖ := congrArg norm he.symm
        _ ≤ ∑ u, ‖t u p • (w u).1‖ := norm_sum_le _ _
        _ ≤ ∑ u, B * t u p := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_smul,Real.norm_of_nonneg (nn u p),mul_comm]
          exact mul_le_mul_of_nonneg_right ((hA (mem_range_self u)).trans (le_max_left _ _)) (nn u p)
        _ ≤ B * (|p.2| + ∑ u, t u p) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) b0
    · exact (le_add_of_nonneg_right hs).trans
        (le_mul_of_one_le_left (add_nonneg (abs_nonneg _) hs) b)
end SmoothCAT
namespace SmoothCAT
open Thicken Fan Set
variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq U] [DecidableEq V]
set_option maxHeartbeats 2400000 in
theorem finish_fan (bf : ∀ n, BodyOfFan n) [Nonempty V] (K : Cx V) (C : Set (V ⊕ U → ℝ))
    (ht : total (subdiv K C) V)
    (ho : ∀ z ∈ C, ∃ s ∈ aug K, ∀ v, z (.inl v) ≠ 0 → v ∈ s) :
    ∃ (J : Type) (_ : Fintype J) (_ : PartialOrder J) (L : J → Finset V),
      Monotone L ∧ (∀ j, L j ∈ K.faces) ∧ ∃ d, HasSmoothStructure d (body K (chains L)) := by
  classical
  let Q := cells Sum.inl (aug K) C
  let J := {σ : Finset (V ⊕ U) // σ ∈ Q ∧ σ.toLeft.Nonempty}
  let L : J → Finset V := fun j => j.val.toLeft
  let q : V ⊕ J → V ⊕ Finset (V ⊕ U) := Sum.map id Subtype.val
  have hq : Function.Injective q := Sum.map_injective.mpr ⟨Function.injective_id,Subtype.val_injective⟩
  have face (j : J) : L j ∈ K.faces := by
    obtain ⟨z,hz,e⟩ := j.property.1.1
    obtain ⟨s,hs,h⟩ := ho z hz
    exact aug_sub hs (fun v hv => h v ((e _).mpr (Finset.mem_toLeft.mp hv))) j.property.2
  refine ⟨J,inferInstance,inferInstance,L,fun _ _ h => Finset.toLeft_subset_toLeft h,face,
    Fintype.card V - 1,?_⟩
  suffices ∃ (t : V ⊕ J → (V → ℝ) × ℝ → ℝ) (w : V ⊕ J → (V → ℝ) × ℝ) (y : V → (V → ℝ) × ℝ), IsFan K (chains L) t Prod.snd w y by
    obtain ⟨t,w,y,h⟩ := this
    apply bf _ V J K _ _ t _ w y _ h
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self]
    have := Fintype.card_pos (α := V)
    omega
  apply fan_chart K (chains L) ht q hq
  · intro x hx v hv
    have hh : x (.inl v) ≠ 0 := ne_of_gt hv
    obtain ⟨s,hs,h⟩ := hx.2.1
    constructor
    · let b := Finset.univ.filter fun u => x (.inl u) ≠ 0
      let d := Finset.univ.filter fun j : J => x (.inr j.val) ≠ 0
      have hb (u) : u ∈ b ↔ x (.inl u) ≠ 0 := by simp [b]
      have hd (j : J) : j ∈ d ↔ x (.inr j.val) ≠ 0 := by simp [d]
      refine ⟨b,d,aug_sub hs (fun u hu => h u ((hb u).mp hu)) ⟨v,(hb v).mpr hh⟩,?_,hb,hd⟩
      intro hn u hu
      exact ⟨hn,fun j hj => Finset.mem_toLeft.mpr ((hx.2.2.1 _ ((hd j).mp hj)).2 u ((hb u).mp hu)),
        fun i hi j hj => hx.2.2.2 _ _ ((hd i).mp hi) ((hd j).mp hj)⟩
    · rintro (u|σ) hσ
      · exact (hσ ⟨.inl u,rfl⟩).elim
      · by_contra h'
        have a := hx.2.2.1 σ h'
        exact hσ ⟨.inr ⟨σ,a.1,v,Finset.mem_toLeft.mpr (a.2 _ hh)⟩,rfl⟩
  · rintro a ha ⟨s,t,hs,ht',he,hf⟩
    let x := Function.extend q a (fun _ => 0)
    have e (u) : x (q u) = a u := hq.extend_apply _ _ _
    have z (k) (hk : k ∉ range q) : x k = 0 := Function.extend_apply' _ _ _ hk
    have old (v) (hv : x (.inl v) ≠ 0) : v ∈ s :=
      (he v).mpr (fun h => hv ((e (.inl v)).trans h))
    have new (σ) (hσ : x (.inr σ) ≠ 0) : ∃ j ∈ t, j.val = σ := by
      have hr : Sum.inr σ ∈ range q := by_contra fun h => hσ (z _ h)
      obtain ⟨u,hu⟩ := hr
      refine (show ∀ u, q u = Sum.inr σ → ∃ j ∈ t, j.val = σ from ?_) u hu
      rintro (u|j) h
      · cases h
      · have h' : j.val = σ := Sum.inr.inj h
        exact ⟨j,(hf j).mpr fun b => hσ (by rw [← h]; exact (e _).trans b),h'⟩
    refine ⟨x,⟨?_,⟨s,Or.inr hs,old⟩,?_,?_⟩,e,z⟩
    · intro k
      by_cases h : k ∈ range q
      · obtain ⟨u,rfl⟩ := h
        rw [e]
        exact ha _
      · rw [z _ h]
    · intro σ hσ
      obtain ⟨j,hj,rfl⟩ := new σ hσ
      exact ⟨j.property.1,fun v hv =>
        Finset.mem_toLeft.mp ((ht' ⟨j,hj⟩ v (old v hv)).2.1 j hj)⟩
    · intro σ τ hσ hτ
      obtain ⟨i,hi,rfl⟩ := new σ hσ
      obtain ⟨j,hj,rfl⟩ := new τ hτ
      obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces hs).1
      exact (ht' ⟨i,hi⟩ v hv).2.2 i hi j hj
end SmoothCAT
open SmoothCAT
theorem construct_fan (bf : ∀ n, BodyOfFan n) : DavisConstruction.H2 := by
  classical
  intro V _ _ K
  exact finish_fan bf K _ (twice K) (fun _ hx => hx.2.1)
theorem davisFan : DavisConstruction.H2 := construct_fan SmoothCAT.bodyOfFan
end

-- 将有限二维 CW 复形换成有限单纯模型。
section
namespace CyclicTowers.Topology
open Topology
def incl {X : Type*} [TopologicalSpace X] (S : Set X) : C(S,X) := ⟨Subtype.val,continuous_subtype_val⟩
end CyclicTowers.Topology
section
namespace OAI
noncomputable section
open Classical Set Metric Topology
namespace EilenbergGanea.CWCover
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
def diskCenter (n : ℕ) : Disk n := ⟨0,by simp⟩
instance diskContractible (n : ℕ) : ContractibleSpace (Disk n) :=
  contractibleSpace_closedBall (by norm_num)
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)
abbrev Cell (n : ℕ) := Topology.RelCWComplex.cell (univ : Set X) n
def characteristic {n : ℕ} (i : Cell (X := X) n) : C(Disk n,X) :=
  ⟨fun z => Topology.RelCWComplex.map n i z.val,
    continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn n i)⟩
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
open Classical
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]
abbrev CellDisks (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ c : (Σ n, RelCWComplex.cell (univ : Set X) n), Disk c.1
def characteristicSum : CellDisks X → X := fun c => characteristic c.1.2 c.2
omit [T2Space X] in
theorem characteristicSum_continuous : Continuous (characteristicSum (X := X)) :=
  continuous_sigma fun c => (characteristic (X := X) c.2).continuous
omit [T2Space X] in
theorem characteristicSum_surjective : Function.Surjective (characteristicSum (X := X)) := by
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n),
      RelCWComplex.closedCell n i := by rw [CWComplex.union]; trivial
  obtain ⟨n,i,z,hz,rfl⟩ := by simpa only [Set.mem_iUnion,RelCWComplex.closedCell,Set.mem_image] using hx
  exact ⟨⟨⟨n,i⟩,⟨z,hz⟩⟩,rfl⟩
theorem characteristicSum_quotient : IsQuotientMap (characteristicSum (X := X)) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨characteristicSum_surjective,fun A => ⟨fun h => h.preimage characteristicSum_continuous,?_⟩⟩
  intro hA
  apply (CWComplex.closed (univ : Set X) A (Set.subset_univ A)).mpr
  intro n i
  have hD : IsClosed ((characteristic (X := X) i) ⁻¹' A) :=
    hA.preimage (continuous_sigmaMk (i := (⟨n,i⟩ : Σ n, RelCWComplex.cell (univ : Set X) n)))
  have hcompact : IsCompact ((characteristic (X := X) i) ⁻¹' A) := hD.isCompact
  have he : characteristic i '' (characteristic i ⁻¹' A) = A ∩ RelCWComplex.closedCell n i := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.val,z.property,rfl⟩
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,hx,rfl⟩
  rw [← he]
  exact (hcompact.image (characteristic i).continuous).isClosed
variable {p : E → X} (cov : IsCoveringMap p)
end EilenbergGanea.CWCover
end
end OAI
end
section
namespace OAI
noncomputable section
open Classical Set Metric Topology
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology
open CWCover
universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v} {n : ℕ}
structure Attachment (X : Type u) [TopologicalSpace X] (J : Type v) (n : ℕ) where
  lower : Set X
  closed_lower : IsClosed lower
  chart : J → C(Disk n,X)
  boundary : ∀ j (z : Disk n), ‖z.val‖ = 1 → chart j z ∈ lower
  interior : ∀ j (z : Disk n), ‖z.val‖ < 1 → chart j z ∉ lower
  disjoint : ∀ j k (z w : Disk n), ‖z.val‖ < 1 → ‖w.val‖ < 1 →
    chart j z = chart k w → j = k ∧ z = w
  quotient : IsQuotientMap (Sum.elim (Subtype.val : lower → X)
    (fun p : Σ _ : J, Disk n => chart p.1 p.2))
namespace Attachment
variable (a : Attachment X J n)
abbrev Rep := a.lower ⊕ (Σ _ : J, Disk n)
def q : a.Rep → X := Sum.elim Subtype.val (fun p => a.chart p.1 p.2)
def coordinate : a.Rep → ℝ := Sum.elim (fun _ => 1) (fun p => ‖p.2.val‖)
@[simp] theorem disk_norm_le (z : Disk n) : ‖z.val‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using z.property
theorem coordinate_eq_of_q_eq (p r : a.Rep) (h : a.q p = a.q r) :
    a.coordinate p = a.coordinate r := by
  cases p with
  | inl x =>
    cases r with
    | inl y => rfl
    | inr p =>
      change x.val = a.chart p.1 p.2 at h
      change (1:ℝ) = ‖p.2.val‖
      apply le_antisymm _ (disk_norm_le p.2)
      by_contra hn
      exact a.interior p.1 p.2 (lt_of_not_ge hn) (h ▸ x.property)
  | inr p =>
    cases r with
    | inl x =>
      change a.chart p.1 p.2 = x.val at h
      change ‖p.2.val‖ = 1
      apply le_antisymm (disk_norm_le p.2)
      by_contra hn
      exact a.interior p.1 p.2 (lt_of_not_ge hn) (h.symm ▸ x.property)
    | inr r =>
      change a.chart p.1 p.2 = a.chart r.1 r.2 at h
      change ‖p.2.val‖ = ‖r.2.val‖
      by_cases hp : ‖p.2.val‖ < 1
      · have hr : ‖r.2.val‖ < 1 := by
          by_contra hr
          have hr' : ‖r.2.val‖ = 1 := le_antisymm (disk_norm_le r.2) (le_of_not_gt hr)
          exact a.interior p.1 p.2 hp (h.symm ▸ a.boundary r.1 r.2 hr')
        exact congrArg (fun z : Disk n => ‖z.val‖) (a.disjoint p.1 r.1 p.2 r.2 hp hr h).2
      · have hp' : ‖p.2.val‖ = 1 := le_antisymm (disk_norm_le p.2) (le_of_not_gt hp)
        have hr : ¬ ‖r.2.val‖ < 1 := fun hr =>
          a.interior r.1 r.2 hr (h ▸ a.boundary p.1 p.2 hp')
        exact hp'.trans (le_antisymm (disk_norm_le r.2) (le_of_not_gt hr)).symm
def representative (x : X) : a.Rep := (a.quotient.surjective x).choose
@[simp] theorem q_representative (x : X) : a.q (a.representative x) = x :=
  (a.quotient.surjective x).choose_spec
def radius (x : X) : ℝ := a.coordinate (a.representative x)
@[simp] theorem radius_q (p : a.Rep) : a.radius (a.q p) = a.coordinate p :=
  a.coordinate_eq_of_q_eq _ _ (a.q_representative _)
theorem coordinate_continuous : Continuous a.coordinate := by
  apply Continuous.sumElim continuous_const
  exact continuous_sigma (fun _ => continuous_norm.comp continuous_subtype_val)
theorem radius_continuous : Continuous a.radius := by
  apply a.quotient.continuous_iff.mpr
  change Continuous (a.radius ∘ a.q)
  simpa only [Function.comp_def,a.radius_q] using a.coordinate_continuous
@[simp] theorem radius_lower (x : a.lower) : a.radius x.val = 1 := a.radius_q (.inl x)
@[simp] theorem radius_chart (j : J) (z : Disk n) : a.radius (a.chart j z) = ‖z.val‖ :=
  a.radius_q (.inr ⟨j,z⟩)
theorem radius_nonneg (x : X) : 0 ≤ a.radius x := by
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  change 0 ≤ a.radius (a.q p)
  rw [a.radius_q]
  cases p <;> simp [coordinate]
theorem radius_le_one (x : X) : a.radius x ≤ 1 := by
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  change a.radius (a.q p) ≤ 1
  rw [a.radius_q]
  cases p with
  | inl x => exact le_rfl
  | inr p => exact disk_norm_le p.2
theorem radius_eq_one_iff (x : X) : a.radius x = 1 ↔ x ∈ a.lower := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    change a.radius (a.q p) = 1 at h
    rw [a.radius_q] at h
    cases p with
    | inl y => exact y.property
    | inr p => exact a.boundary p.1 p.2 h
  · intro h
    exact a.radius_lower ⟨x,h⟩
def outer : Set X := {x | 0 < a.radius x}
def inner : Set X := {x | a.radius x < 1}
theorem outer_open : IsOpen a.outer := isOpen_lt continuous_const a.radius_continuous
theorem inner_open : IsOpen a.inner := isOpen_lt a.radius_continuous continuous_const
theorem outer_union_inner : a.outer ∪ a.inner = univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  change 0 < a.radius x ∨ a.radius x < 1
  by_cases h : 0 < a.radius x
  · exact Or.inl h
  · exact Or.inr (by linarith)
theorem lower_subset_outer : a.lower ⊆ a.outer := by
  intro x hx
  change 0 < a.radius x
  rw [(a.radius_eq_one_iff x).mpr hx]
  norm_num
end Attachment
end EilenbergGanea.CWCollar
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology CWCover
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
def lowerSkeleton (m : ℕ) : Set X := CWComplex.skeletonLT (univ : Set X) m
theorem characteristic_mem_lower {k m : ℕ} (hk : k < m) (i : Cell (X := X) k) (z : Disk k) :
    characteristic i z ∈ lowerSkeleton (X := X) m := by
  apply RelCWComplex.skeletonLT_mono (show (k:ℕ∞)+1 ≤ (m:ℕ∞) by exact_mod_cast Nat.succ_le_of_lt hk)
    (RelCWComplex.closedCell_subset_skeletonLT k i (show characteristic i z ∈ RelCWComplex.closedCell k i from ?_))
  exact ⟨z.val,z.property,rfl⟩
def topAttachmentQuotient (m : ℕ) :
    lowerSkeleton (X := X) m ⊕ (Σ _ : Cell (X := X) m, Disk m) → X :=
  Sum.elim Subtype.val (fun c => characteristic c.1 c.2)
theorem topAttachmentQuotient_continuous (m : ℕ) :
    Continuous (topAttachmentQuotient (X := X) m) :=
  continuous_subtype_val.sumElim (continuous_sigma (fun i => (characteristic i).continuous))
theorem topAttachmentQuotient_surjective (m : ℕ)
    (hd : ∀ k, m < k → IsEmpty (Cell (X := X) k)) :
    Function.Surjective (topAttachmentQuotient (X := X) m) := by
  intro x
  obtain ⟨⟨⟨k,i⟩,z⟩,rfl⟩ := characteristicSum_surjective (X := X) x
  by_cases hk : k < m
  · exact ⟨.inl ⟨characteristic i z,characteristic_mem_lower hk i z⟩,rfl⟩
  · have hkm : k = m := by
      by_contra h
      have := hd k (by omega)
      exact isEmptyElim i
    subst k
    exact ⟨.inr ⟨i,z⟩,rfl⟩
theorem topAttachmentQuotient_quotient (m : ℕ)
    (hd : ∀ k, m < k → IsEmpty (Cell (X := X) k)) :
    IsQuotientMap (topAttachmentQuotient (X := X) m) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨topAttachmentQuotient_surjective m hd,fun A =>
    ⟨fun h => h.preimage (topAttachmentQuotient_continuous m),?_⟩⟩
  intro hA
  apply characteristicSum_quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  rintro ⟨k,i⟩
  by_cases hk : k < m
  · let f : Disk k → lowerSkeleton (X := X) m ⊕ (Σ _ : Cell (X := X) m, Disk m) :=
      fun z => .inl ⟨characteristic i z,characteristic_mem_lower hk i z⟩
    have hf : Continuous f := continuous_inl.comp ((characteristic i).continuous.subtype_mk (characteristic_mem_lower hk i))
    exact hA.preimage hf
  · have hkm : k = m := by
      by_contra h
      have := hd k (by omega)
      exact isEmptyElim i
    subst k
    exact hA.preimage (continuous_inr.comp (continuous_sigmaMk (i := i)))
def actualAttachment (m : ℕ) (hd : ∀ k, m < k → IsEmpty (Cell (X := X) k)) :
    Attachment X (Cell (X := X) m) m where
  lower := lowerSkeleton m
  closed_lower := (CWComplex.skeletonLT (univ : Set X) m).closed'
  chart := characteristic
  boundary := by
    intro i z hz
    exact RelCWComplex.cellFrontier_subset_skeletonLT m i
      ⟨z.val,by simpa only [mem_sphere,dist_zero_right] using hz,rfl⟩
  interior := by
    intro i z hz hl
    exact Set.disjoint_left.mp (RelCWComplex.disjoint_skeletonLT_openCell le_rfl) hl
      ⟨z.val,by simpa only [mem_ball,dist_zero_right] using hz,rfl⟩
  disjoint := by
    intro i j z w hz hw he
    have hz' : z.val ∈ ball (0 : Fin m → ℝ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
    have hw' : w.val ∈ ball (0 : Fin m → ℝ) 1 := by simpa only [mem_ball,dist_zero_right] using hw
    by_cases hij : i = j
    · subst j
      refine ⟨rfl,Subtype.ext ((RelCWComplex.map m i).injOn ?_ ?_ he)⟩
      · simpa only [RelCWComplex.source_eq] using hz'
      · simpa only [RelCWComplex.source_eq] using hw'
    · exfalso
      exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne
        (show (⟨m,i⟩ : Σ k,Cell (X := X) k) ≠ ⟨m,j⟩ by simpa using hij))
        ⟨z.val,hz',rfl⟩ ⟨w.val,hw',he.symm⟩
  quotient := topAttachmentQuotient_quotient m hd
end EilenbergGanea.CWCollar
end
end OAI
end
section
namespace CyclicTowers
noncomputable section
open Set _root_.Topology Metric
open scoped unitInterval
namespace DiskHEP
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1
abbrev Corner (n : ℕ) := {z : I × Disk n // z.1 = 0 ∨ ‖z.2.1‖ = 1}
def den {n : ℕ} (z : I × Disk n) : ℝ := max (2-(z.1:ℝ)) (2*‖z.2.1‖)
def ratio {n : ℕ} (z : I × Disk n) : ℝ := 2 / den z
lemma norm_le {n : ℕ} (x : Disk n) : ‖x.1‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using x.2
lemma den_pos {n : ℕ} (z : I × Disk n) : 0 < den z :=
  lt_of_lt_of_le (by linarith [z.1.2.2] : 0 < 2-(z.1:ℝ)) (le_max_left _ _)
lemma den_le {n : ℕ} (z : I × Disk n) : den z ≤ 2 := by
  apply max_le <;> linarith [z.1.2.1,norm_le z.2]
lemma ratio_pos {n : ℕ} (z : I × Disk n) : 0 < ratio z := div_pos (by norm_num) (den_pos z)
lemma ratio_ge {n : ℕ} (z : I × Disk n) : 1 ≤ ratio z :=
  (le_div_iff₀ (den_pos z)).mpr (by simpa using den_le z)
lemma ratio_mul_den {n : ℕ} (z : I × Disk n) : ratio z * den z = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (den_pos z))
lemma time_bounds {n : ℕ} (z : I × Disk n) :
    2 - ratio z * (2-(z.1:ℝ)) ∈ Icc (0:ℝ) 1 := by
  have hden : 2-(z.1:ℝ) ≤ den z := le_max_left _ _
  have hmul := mul_le_mul_of_nonneg_left hden (ratio_pos z).le
  rw [ratio_mul_den] at hmul
  have ht : 1 ≤ 2-(z.1:ℝ) := by linarith [z.1.2.2]
  constructor
  · linarith
  · nlinarith [ratio_ge z]
lemma point_bound {n : ℕ} (z : I × Disk n) : ‖ratio z • z.2.1‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (ratio_pos z).le]
  have hden : 2*‖z.2.1‖ ≤ den z := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hden (ratio_pos z).le
  rw [ratio_mul_den] at hmul
  nlinarith
lemma hits_corner {n : ℕ} (z : I × Disk n) :
    2 - ratio z * (2-(z.1:ℝ)) = 0 ∨ ‖ratio z • z.2.1‖ = 1 := by
  rcases le_total (2*‖z.2.1‖) (2-(z.1:ℝ)) with h | h
  · left
    have he : den z = 2-(z.1:ℝ) := max_eq_left h
    have hm := ratio_mul_den z
    rw [he] at hm
    linarith
  · right
    have he : den z = 2*‖z.2.1‖ := max_eq_right h
    have hm := ratio_mul_den z
    rw [he] at hm
    rw [norm_smul,Real.norm_of_nonneg (ratio_pos z).le]
    nlinarith
lemma continuous_ratio (n : ℕ) : Continuous (ratio (n := n)) := by
  apply Continuous.div continuous_const
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd).norm)
  · intro z
    exact ne_of_gt (den_pos z)
def retract (n : ℕ) : C(I × Disk n, Corner n) :=
  ⟨fun z => ⟨(⟨2-ratio z*(2-(z.1:ℝ)),time_bounds z⟩,
    ⟨ratio z • z.2.1,by simpa only [mem_closedBall,dist_zero_right] using point_bound z⟩),
    (hits_corner z).imp (fun h => Subtype.ext h) id⟩,
    (((continuous_const.sub ((continuous_ratio n).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
    (((continuous_ratio n).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩
lemma ratio_eq_one {n : ℕ} (z : Corner n) : ratio z.1 = 1 := by
  have hd : den z.1 = 2 := by
    rcases z.2 with h | h
    · change max (2 - (z.1.1:ℝ)) (2 * ‖z.1.2.1‖) = 2
      rw [h]
      change max (2 - (0:ℝ)) (2 * ‖z.1.2.1‖) = 2
      rw [sub_zero]
      exact max_eq_left (by linarith [norm_le z.1.2])
    · simp only [den,h,mul_one]
      exact max_eq_right (by linarith [z.1.1.2.1])
  simp [ratio,hd]
@[simp] lemma retract_corner {n : ℕ} (z : Corner n) : retract n z.1 = z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2-ratio z.1*(2-(z.1.1:ℝ)) = _
    rw [ratio_eq_one]
    ring
  · apply Subtype.ext
    change ratio z.1 • z.1.2.1 = _
    rw [ratio_eq_one,one_smul]
def boundaryInclusion (n : ℕ) : C(Boundary n,Disk n) :=
  ⟨fun x => ⟨x.1, sphere_subset_closedBall x.2⟩,continuous_subtype_val.subtype_mk _⟩
def bottom (n : ℕ) : C(Disk n,Corner n) :=
  ⟨fun x => ⟨(0,x),Or.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
def side (n : ℕ) : C(I × Boundary n,Corner n) :=
  ⟨fun z => ⟨(z.1,boundaryInclusion n z.2),Or.inr (by
      simpa only [mem_sphere,dist_zero_right,boundaryInclusion,ContinuousMap.coe_mk] using z.2.2)⟩,
    (continuous_fst.prodMk ((boundaryInclusion n).continuous.comp continuous_snd)).subtype_mk _⟩
def cornerQuot (n : ℕ) : C(Disk n ⊕ (I × Boundary n),Corner n) :=
  ⟨Sum.elim (bottom n) (side n),continuous_sum_dom.mpr ⟨(bottom n).continuous,(side n).continuous⟩⟩
theorem cornerQuot_surjective (n : ℕ) : Function.Surjective (cornerQuot n) := by
  intro z
  rcases z.2 with h | h
  · refine ⟨Sum.inl z.1.2,Subtype.ext ?_⟩
    exact Prod.ext h.symm rfl
  · let b : Boundary n := ⟨z.1.2.1,by simpa only [mem_sphere,dist_zero_right] using h⟩
    exact ⟨Sum.inr (z.1.1,b),Subtype.ext (Prod.ext rfl (Subtype.ext rfl))⟩
theorem cornerQuot_isQuotientMap (n : ℕ) : IsQuotientMap (cornerQuot n) :=
  IsQuotientMap.of_surjective_continuous (cornerQuot_surjective n) (cornerQuot n).continuous
universe u
variable {Y : Type u} [TopologicalSpace Y]
def cornerData {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y)) :
    C(Disk n ⊕ (I × Boundary n),Y) :=
  ⟨Sum.elim f h,continuous_sum_dom.mpr ⟨f.continuous,h.continuous⟩⟩
theorem cornerData_factors {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) :
    Function.FactorsThrough (cornerData f h) (cornerQuot n) := by
  intro a b hab
  have he := congrArg Subtype.val hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg f (congrArg Prod.snd he)
    | inr b =>
      have ht : b.1 = 0 := (congrArg Prod.fst he).symm
      have hx : a = boundaryInclusion n b.2 := congrArg Prod.snd he
      change f a = h b
      rw [hx,← h0]
      exact congrArg h (Prod.ext ht.symm rfl)
  | inr a =>
    cases b with
    | inl b =>
      have ht : a.1 = 0 := congrArg Prod.fst he
      have hx : boundaryInclusion n a.2 = b := congrArg Prod.snd he
      change h a = f b
      rw [← hx,← h0]
      exact congrArg h (Prod.ext ht rfl)
    | inr b =>
      apply congrArg h
      refine Prod.ext (show a.1 = b.1 from congrArg (fun z : I × Disk n => z.1) he) ?_
      apply Subtype.ext
      exact congrArg (fun z : I × Disk n => z.2.1) he
def extend {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) : C(I × Disk n,Y) :=
  ((cornerQuot_isQuotientMap n).lift (cornerData f h) (cornerData_factors f h h0)).comp (retract n)
lemma extend_corner {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b))
    (z : Disk n ⊕ (I × Boundary n)) :
    extend f h h0 (cornerQuot n z).1 = cornerData f h z := by
  change (cornerQuot_isQuotientMap n).lift (cornerData f h) (cornerData_factors f h h0) (retract n (cornerQuot n z).1) = _
  rw [retract_corner]
  exact DFunLike.congr_fun ((cornerQuot_isQuotientMap n).lift_comp (cornerData f h) (cornerData_factors f h h0)) z
@[simp] theorem extend_zero {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) (x : Disk n) :
    extend f h h0 (0,x) = f x :=
  extend_corner f h h0 (Sum.inl x)
@[simp] theorem extend_side {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) (t : I) (b : Boundary n) :
    extend f h h0 (t,boundaryInclusion n b) = h (t,b) :=
  extend_corner f h h0 (Sum.inr (t,b))
end DiskHEP
end
end CyclicTowers
end
section
open Set _root_.Topology Metric
namespace CyclicTowers.CWStage
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {C D : Set X} [RelCWComplex C D]
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1
abbrev Skel (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :=
  (RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)
def skelIncl (n : ℕ) : C(Skel C n,Skel C (n+1)) :=
  ⟨fun x => ⟨x,RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.2⟩,
    continuous_subtype_val.subtype_mk _⟩
def charSkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Disk n,Skel C (n+1)) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.closedCell_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)).subtype_mk _⟩
def boundarySkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Boundary n,Skel C n) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)).subtype_mk _⟩
def stageQuot (n : ℕ) : C(Skel C n ⊕ (Σ _i : RelCWComplex.cell C n, Disk n),Skel C (n+1)) :=
  ⟨Sum.elim (skelIncl n) (fun z => charSkel n z.1 z.2),
    continuous_sum_dom.mpr ⟨(skelIncl n).continuous,continuous_sigma (fun i => (charSkel n i).continuous)⟩⟩
theorem stageQuot_surjective (n : ℕ) : Function.Surjective (stageQuot (C := C) n) := by
  intro x
  have hx := x.2
  change (x : X) ∈ (RelCWComplex.skeletonLT C ((n:ℕ∞)+1) : Set X) at hx
  rw [← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · rcases mem_iUnion.mp hx with ⟨i,v,hv,hvx⟩
    exact ⟨Sum.inr ⟨i,⟨v,hv⟩⟩,Subtype.ext hvx⟩
end
end CyclicTowers.CWStage
end
noncomputable section
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Topology.Homotopy
namespace WhiteheadDirect
universe u
namespace TwoSphere
section Coordinates
abbrev Square (n : ℕ) := I^(Fin n)
variable {n : ℕ}
def pack : C(Square n, Disk n) where
  toFun x := ⟨fun i => 2 * (x i : ℝ) - 1, by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩⟩
  continuous_toFun := by fun_prop
theorem coordinate_bound (x : Disk n) (i : Fin n) : -1 ≤ x.val i ∧ x.val i ≤ 1 := by
  have hx := x.property
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  simpa only [Real.norm_eq_abs, abs_le] using hx i
def unpack : C(Disk n, Square n) where
  toFun x i := ⟨(x.val i + 1) / 2, by
    obtain ⟨h₁,h₂⟩ := coordinate_bound x i
    exact ⟨by linarith, by linarith⟩⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hv : Continuous (fun x : Disk n => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (hv.add (continuous_const (y := (1 : ℝ)))).div_const (2 : ℝ)
theorem pack_unpack (x : Disk n) : pack (unpack x) = x := by
  apply Subtype.ext
  funext i
  change 2 * ((x.val i + 1) / 2) - 1 = x.val i
  ring
theorem unpack_pack (x : Square n) : unpack (pack x) = x := by
  funext i
  apply Subtype.ext
  change (2 * (x i : ℝ) - 1 + 1) / 2 = (x i : ℝ)
  ring
theorem pack_rim {x : Square n} (hx : x ∈ Cube.boundary (Fin n)) : (pack x).val ∈ sphere 0 1 := by
  have h := (pack x).property
  rw [mem_closedBall, dist_zero_right] at h
  rw [mem_sphere, dist_zero_right]
  apply h.eq_of_not_lt
  intro hl
  obtain ⟨i, hi⟩ := hx
  have hi' := (pi_norm_lt_iff zero_lt_one).mp hl i
  change ‖2 * (x i : ℝ) - 1‖ < 1 at hi'
  rcases hi with hi | hi <;> norm_num [hi] at hi'
theorem unpack_rim {x : Disk n} (hx : x.val ∈ sphere 0 1) : unpack x ∈ Cube.boundary (Fin n) := by
  rw [mem_sphere, dist_zero_right] at hx
  by_contra hn
  have h : ‖x.val‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    obtain ⟨h₁,h₂⟩ := coordinate_bound x i
    rw [Real.norm_eq_abs, abs_lt]
    constructor
    · apply lt_of_le_of_ne h₁
      intro hi
      apply hn
      refine ⟨i, Or.inl (Subtype.ext ?_)⟩
      change (x.val i + 1) / 2 = (0 : ℝ)
      linarith
    · apply lt_of_le_of_ne h₂
      intro hi
      apply hn
      refine ⟨i, Or.inr (Subtype.ext ?_)⟩
      change (x.val i + 1) / 2 = (1 : ℝ)
      linarith
  exact h.ne hx
end Coordinates
end TwoSphere
end WhiteheadDirect
end
noncomputable section
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace WhiteheadDirect.Rose.Charts
def time : C(Disk 1,I) :=
  ⟨fun z => TwoSphere.unpack z 0, (continuous_apply _).comp TwoSphere.unpack.continuous⟩
theorem time_injective : Function.Injective time := by
  intro z w h
  have he : TwoSphere.unpack z = TwoSphere.unpack w := by
    funext i
    rw [Fin.eq_zero i]
    exact h
  exact (TwoSphere.pack_unpack z).symm.trans
    ((congrArg TwoSphere.pack he).trans (TwoSphere.pack_unpack w))
theorem time_onto (s : I) : ∃ z, time z = s := by
  refine ⟨TwoSphere.pack (fun _ : Fin 1 => s),?_⟩
  exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0
theorem time_boundary (z : Disk 1) (hz : z.val ∈ sphere 0 1) :
    time z = 0 ∨ time z = 1 := by
  obtain ⟨i,hi⟩ := TwoSphere.unpack_rim hz
  rw [Fin.eq_zero i] at hi
  exact hi
end WhiteheadDirect.Rose.Charts
end
noncomputable section
open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open OAI.EilenbergGanea.CWCollar WhiteheadDirect.Rose
open scoped unitInterval
namespace WhiteheadDirect.EdgeMap
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
abbrev vertex (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 0
abbrev edge (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 1
abbrev graph (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :=
  Skel (univ : Set X) 2
abbrev unitCircle := AddCircle (1 : ℝ)
def point (v : vertex X) : graph X :=
  skelIncl 1 (charSkel 0 v (OAI.EilenbergGanea.CWCover.diskCenter 0))
def path (e : edge X) : C(I,graph X) :=
  (charSkel 1 e).comp ⟨fun t => TwoSphere.pack (fun _ : Fin 1 => t),
    TwoSphere.pack.continuous.comp (continuous_pi fun _ => continuous_id)⟩
theorem vertex_of_skeleton (x : Skel (univ : Set X) 1) :
    ∃ v : vertex X, skelIncl 1 x = point v := by
  obtain ⟨p,hp⟩ := stageQuot_surjective (C := (univ : Set X)) 0 x
  rcases p with y|⟨v,z⟩
  · have hy : y.val ∈ (CWComplex.skeletonLT (univ : Set X) 0 : Set X) := y.property
    rw [CWComplex.skeletonLT_zero_eq_empty] at hy
    exact hy.elim
  · change charSkel 0 v z = x at hp
    rw [← hp,Subsingleton.elim z (OAI.EilenbergGanea.CWCover.diskCenter 0)]
    exact ⟨v,rfl⟩
theorem endpoint (e : edge X) (t : I) (h : t = 0 ∨ t = 1) :
    ∃ v : vertex X, path e t = point v := by
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have hz : z.val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,h⟩
  obtain ⟨v,hv⟩ := vertex_of_skeleton (boundarySkel 1 e ⟨z.val,hz⟩)
  exact ⟨v,hv⟩
def left (e : edge X) : vertex X := (endpoint e 0 (.inl rfl)).choose
def right (e : edge X) : vertex X := (endpoint e 1 (.inr rfl)).choose
theorem path_zero (e : edge X) : path e 0 = point (left e) :=
  (endpoint e 0 (.inl rfl)).choose_spec
theorem path_one (e : edge X) : path e 1 = point (right e) :=
  (endpoint e 1 (.inr rfl)).choose_spec
theorem cover (x : graph X) : (∃ v : vertex X, x = point v) ∨
    ∃ (e : edge X) (t : I), x = path e t := by
  obtain ⟨p,hp⟩ := stageQuot_surjective (C := (univ : Set X)) 1 x
  rcases p with y|⟨e,z⟩
  · rw [← hp]
    exact .inl (vertex_of_skeleton y)
  · refine .inr ⟨e,Charts.time z,?_⟩
    have hz : TwoSphere.pack (fun _ : Fin 1 => Charts.time z) = z := by
      apply Charts.time_injective
      exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => Charts.time z)) 0
    change charSkel 1 e z = x at hp
    exact hp.symm.trans (congrArg (charSkel 1 e) hz.symm)
end WhiteheadDirect.EdgeMap
end
noncomputable section
open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open scoped unitInterval
namespace WhiteheadDirect.EdgeMap
open RelCWComplex Rose
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
variable (e : edge X)
private def param (t : I) : Disk 1 := TwoSphere.pack (fun _ : Fin 1 => t)
private theorem time_param (t : I) : Charts.time (param t) = t :=
  congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
private theorem param_interior {t : I} (ht : ¬ (t = 0 ∨ t = 1)) :
    (param t).val ∈ ball 0 1 := by
  rw [mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp (param t).property)
  intro eq
  have he := Charts.time_boundary (param t) eq
  rw [time_param] at he
  exact ht he
theorem path_notMem_openCell_iff (t : I) :
    (path e t).val ∉ openCell 1 e ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hn
    by_contra ht
    exact hn ⟨(param t).val,param_interior ht,rfl⟩
  · intro ht
    have hb : (param t).val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,ht⟩
    exact (disjoint_skeletonLT_openCell (j := e) le_rfl).notMem_of_mem_left
      (cellFrontier_subset_skeletonLT 1 e ⟨(param t).val,hb,rfl⟩)
theorem path_range : Set.range ((incl (graph X)).comp (path e)) = closedCell 1 e := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨(param t).val,(param t).property,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    let z : Disk 1 := ⟨v,hv⟩
    refine ⟨Charts.time z,?_⟩
    have he : param (Charts.time z) = z := Charts.time_injective (time_param _)
    exact congrArg (fun u : Disk 1 => RelCWComplex.map 1 e u.val) he
theorem path_injective_or_endpoints (s t : I) (he : (path e s).val = (path e t).val) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  by_cases hs : s = 0 ∨ s = 1
  · refine .inr ⟨hs,(path_notMem_openCell_iff e t).mp ?_⟩
    rw [← he]
    exact (path_notMem_openCell_iff e s).mpr hs
  have ht : ¬ (t = 0 ∨ t = 1) := by
    rw [← path_notMem_openCell_iff e t,← he,path_notMem_openCell_iff e s]
    exact hs
  have eq : param s = param t := by
    refine Subtype.ext ((RelCWComplex.map 1 e).injOn ?_ ?_ he)
    · rw [source_eq]
      exact param_interior hs
    · rw [source_eq]
      exact param_interior ht
  exact .inl ((time_param s).symm.trans ((congrArg Charts.time eq).trans (time_param t)))
end WhiteheadDirect.EdgeMap
end
noncomputable section
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace WhiteheadDirect
universe u
namespace EdgeMap
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
theorem path_meets_point (e : edge X) (t : I) (i : vertex X) (he : path e t = point i) :
    t = 0 ∨ t = 1 := by
  apply (path_notMem_openCell_iff e t).mp
  rw [he]
  intro hx
  have hp : (point i).val ∈ RelCWComplex.openCell 0 i :=
    RelCWComplex.map_zero_mem_openCell 0 i
  have heq := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_,hx,hp⟩)
  exact Nat.one_ne_zero (Sigma.mk.inj heq).1
theorem path_meets_path (e f : edge X) (s t : I) (hs : ¬ (s = 0 ∨ s = 1))
    (he : path e s = path f t) : e = f ∧ s = t := by
  have ht : ¬ (t = 0 ∨ t = 1) := by
    intro ht
    obtain ⟨v,hv⟩ := endpoint f t ht
    exact hs (path_meets_point e s v (he.trans hv))
  have hx : (path e s).val ∈ RelCWComplex.openCell 1 e :=
    Classical.byContradiction fun h => hs ((path_notMem_openCell_iff e s).mp h)
  have hy : (path f t).val ∈ RelCWComplex.openCell 1 f :=
    Classical.byContradiction fun h => ht ((path_notMem_openCell_iff f t).mp h)
  rw [he] at hx
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_,hx,hy⟩)
  obtain rfl : e = f := eq_of_heq (Sigma.mk.inj eq).2
  exact ⟨rfl,(path_injective_or_endpoints e s t (congrArg Subtype.val he)).resolve_right
    (fun h => hs h.1)⟩
end EdgeMap
end WhiteheadDirect
end
noncomputable section
open Set Topology
namespace WhiteheadDirect
structure Simplices (J T : Type*) where
  face : T → Finset J
  cover : ∀ i, ∃ t, i ∈ face t
  small : ∀ t, (face t).card ≤ 3
namespace Simplices
variable {J T : Type*} (D : Simplices J T)
def simplex (t : T) : Set (J → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ (∑ i ∈ D.face t, y i) = 1 ∧ ∀ i, i ∉ D.face t → y i = 0}
theorem convex (t : T) : Convex ℝ (D.simplex t) := by
  rintro y ⟨hy,sy,zy⟩ z ⟨hz,sz,zz⟩ a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hy i)) (mul_nonneg hb (hz i)),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,sy,sz,mul_one,h]
  · intro i hi
    simp [zy i hi,zz i hi]
structure Space where
  val : J → ℝ
  property : ∃ t, val ∈ D.simplex t
theorem Space.ext {D : Simplices J T} {x y : D.Space} (h : x.val = y.val) : x = y := by cases x; cases y; congr
def chart (t : T) (x : D.simplex t) : D.Space := ⟨x.val,t,x.property⟩
def q : (Σ t, D.simplex t) → D.Space := fun p => D.chart p.1 p.2
instance : TopologicalSpace D.Space := TopologicalSpace.coinduced D.q inferInstance
theorem quotient : IsQuotientMap D.q := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro ⟨y,t,hy⟩
  exact ⟨⟨t,⟨y,hy⟩⟩,rfl⟩
theorem continuous_chart (t : T) : Continuous (D.chart t) :=
  D.quotient.continuous.comp continuous_sigmaMk
theorem continuous_val : Continuous (fun y : D.Space => y.val) :=
  D.quotient.continuous_iff.mpr (continuous_sigma_iff.mpr fun _ => continuous_subtype_val)
instance localPath : LocallyPathConnectedSpace D.Space := by
  let (t : T) : LocallyPathConnectedSpace (D.simplex t) := (D.convex t).locallyPathConnectedSpace _
  exact D.quotient.locallyPathConnectedSpace
def star (i : J) : Set D.Space := {y | 0 < y.val i}
theorem opened (i : J) : IsOpen (D.star i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp D.continuous_val)
theorem support (y : D.Space) : ∃ t, ∀ i, y ∈ D.star i → i ∈ D.face t := by
  obtain ⟨t,_,_,hz⟩ := y.property
  exact ⟨t,fun i hi => by_contra fun hn => ne_of_gt hi (hz i hn)⟩
theorem covered (y : D.Space) : ∃ i, y ∈ D.star i := by
  obtain ⟨t,nonneg,one,_⟩ := y.property
  by_contra hn
  have zero (i : J) : y.val i = 0 := le_antisymm (not_lt.mp fun hi => hn ⟨i,hi⟩) (nonneg i)
  simp [zero] at one
theorem refines (t : T) (h : (D.face t).Nonempty) :
    ∃ y : D.Space, ∀ i, i ∈ D.face t → y ∈ D.star i := by
  classical
  have hp : (0 : ℝ) < (D.face t).card := by exact_mod_cast Finset.card_pos.mpr h
  let y (i : J) := if i ∈ D.face t then ((D.face t).card : ℝ)⁻¹ else 0
  have mem : y ∈ D.simplex t := by
    refine ⟨fun i => ite_nonneg (inv_nonneg.mpr hp.le) le_rfl,?_,fun i hi => if_neg hi⟩
    simp [y,nsmul_eq_mul,hp.ne']
  refine ⟨⟨y,t,mem⟩,fun i hi => ?_⟩
  change 0 < y i
  simp [y,hi,hp]
theorem star_nonempty (i : J) : (D.star i).Nonempty := by
  obtain ⟨t,hi⟩ := D.cover i
  obtain ⟨y,hy⟩ := D.refines t ⟨i,hi⟩
  exact ⟨y,hy i hi⟩
end Simplices
end WhiteheadDirect
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
structure GraphTriangulation (R : Set (EdgeMap.graph X)) where
  K : Type u
  L : Type u
  D : Simplices K L
  small : ∀ l, (D.face l).card ≤ 2
  e : EdgeMap.graph X ≃ₜ D.Space
  keep : Set K
  mem : ∀ y, y ∈ R ↔ ∀ i, e y ∈ D.star i → i ∈ keep
end WhiteheadDirect
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect
variable {V E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
structure WeakGraph (a b : E → V) (X : Type*) [TopologicalSpace X] where
  pt : V → X
  arc : E → C(I,X)
  zero : ∀ e, arc e 0 = pt (a e)
  one : ∀ e, arc e 1 = pt (b e)
  pinj : Function.Injective pt
  away : ∀ e t i, arc e t = pt i → t = 0 ∨ t = 1
  disj : ∀ e f s t, s ≠ 0 → s ≠ 1 → arc e s = arc f t → e = f ∧ s = t
  cover : ∀ x, (∃ i, x = pt i) ∨ ∃ e t, x = arc e t
  closed : ∀ A : Set X, (∀ e, IsClosed (arc e ⁻¹' A)) → IsClosed A
namespace WeakGraph
variable {a b : E → V} (G : WeakGraph a b X)
theorem glue (p : V → Y) (q : E → C(I,Y))
    (zero : ∀ e, q e 0 = p (a e)) (one : ∀ e, q e 1 = p (b e)) :
    ∃ f : C(X,Y), (∀ i, f (G.pt i) = p i) ∧ ∀ e t, f (G.arc e t) = q e t := by
  let d : V ⊕ E × I → X := Sum.elim G.pt fun z => G.arc z.1 z.2
  let u : V ⊕ E × I → Y := Sum.elim p fun z => q z.1 z.2
  have hd : Function.Surjective d := by
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨e,t⟩,rfl⟩
  have base (z i) (hz : d z = G.pt i) : u z = p i := by
    rcases z with j|⟨e,t⟩
    · exact congrArg p (G.pinj hz)
    rcases G.away e t i hz with rfl|rfl
    · exact (zero e).trans (congrArg p (G.pinj ((G.zero e).symm.trans hz)))
    · exact (one e).trans (congrArg p (G.pinj ((G.one e).symm.trans hz)))
  have factor : Function.FactorsThrough u d := by
    intro z w he
    by_cases h : ∃ i, d z = G.pt i
    · obtain ⟨i,hi⟩ := h
      exact (base z i hi).trans (base w i (he.symm.trans hi)).symm
    rcases z with i|⟨e,s⟩
    · exact (h ⟨i,rfl⟩).elim
    rcases w with j|⟨f,t⟩
    · exact (h ⟨j,he⟩).elim
    have hs0 : s ≠ 0 := by rintro rfl; exact h ⟨_,G.zero e⟩
    have hs1 : s ≠ 1 := by rintro rfl; exact h ⟨_,G.one e⟩
    obtain ⟨rfl,rfl⟩ := G.disj e f s t hs0 hs1 he
    rfl
  choose r hr using hd
  let f := u ∘ r
  have val (z) : f (d z) = u z := factor (hr _)
  have hc : Continuous f := by
    refine continuous_iff_isClosed.mpr fun S hs => G.closed _ fun e => ?_
    have he : G.arc e ⁻¹' (f ⁻¹' S) = q e ⁻¹' S := by
      ext t
      change f (d (.inr (e,t))) ∈ S ↔ u (.inr (e,t)) ∈ S
      rw [val]
    rw [he]
    exact hs.preimage (q e).continuous
  exact ⟨⟨f,hc⟩,fun i => val (.inl i),fun e t => val (.inr (e,t))⟩
theorem homeo (H : WeakGraph a b Y) :
    ∃ f : X ≃ₜ Y, (∀ i, f (G.pt i) = H.pt i) ∧ ∀ e t, f (G.arc e t) = H.arc e t := by
  obtain ⟨f,p,q⟩ := G.glue H.pt H.arc H.zero H.one
  obtain ⟨g,p',q'⟩ := H.glue G.pt G.arc G.zero G.one
  have l : Function.LeftInverse g f := by
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · rw [p,p']
    · rw [q,q']
  have r : Function.RightInverse g f := by
    intro y
    rcases H.cover y with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · rw [p',p]
    · rw [q',q]
  exact ⟨⟨⟨f,g,l,r⟩,f.continuous,g.continuous⟩,p,q⟩
end WeakGraph
end WhiteheadDirect
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect.WeakGraph
def third (k : Fin 3) : C(I,I) := by
  refine ⟨fun s => ⟨((k.val : ℝ) + (s : ℝ)) / 3,?_,?_⟩,?_⟩
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) (by norm_num)
  · have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (show k.val ≤ 2 by omega)
    linarith [s.property.2]
  · exact ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _
theorem third_onto (s : I) : ∃ k t, third k t = s := by
  by_cases h : 3 * (s : ℝ) ≤ 1
  · refine ⟨0,⟨3 * s,by linarith [s.property.1],h⟩,Subtype.ext ?_⟩
    norm_num [third]
  by_cases g : 3 * (s : ℝ) ≤ 2
  · refine ⟨1,⟨3 * s - 1,by linarith,by linarith⟩,Subtype.ext ?_⟩
    norm_num [third]
  · refine ⟨2,⟨3 * s - 2,by linarith,by linarith [s.property.2]⟩,Subtype.ext ?_⟩
    norm_num [third]
theorem third_quotient : IsQuotientMap (fun p : (Σ _ : Fin 3, I) => third p.1 p.2) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (continuous_sigma_iff.mpr fun k =>
    (third k).continuous)
  intro t
  obtain ⟨k,s,e⟩ := third_onto t
  exact ⟨⟨k,s⟩,e⟩
theorem third_start : third 0 0 = 0 := Subtype.ext (by norm_num [third])
theorem third_end : third 2 1 = 1 := Subtype.ext (by norm_num [third])
def cut (b : Bool) : I := third (if b then 2 else 1) 0
theorem middle_nonempty (b : Bool) : cut b ≠ 0 ∧ cut b ≠ 1 := by
  cases b <;> constructor <;> intro he <;>
    have h := congrArg Subtype.val he <;> norm_num [cut,third] at h
theorem cut_inj : Function.Injective cut := by
  rintro (_|_) (_|_) h <;> try rfl
  all_goals have he := congrArg Subtype.val h; norm_num [cut,third] at he
theorem third_disj (i j : Fin 3) (s t : I) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (he : third i s = third j t) : i = j ∧ s = t := by
  have hs : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))
  have h : ((i.val : ℝ) + (s : ℝ)) / 3 = ((j.val : ℝ) + (t : ℝ)) / 3 :=
    congrArg Subtype.val he
  have e : i = j := by
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h'
      linarith [t.property.1]
    · exact Fin.ext h'
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h'
      linarith [t.property.2]
  subst j
  exact ⟨rfl,Subtype.ext (by linarith)⟩
theorem third_interior (i : Fin 3) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    third i s ≠ 0 ∧ third i s ≠ 1 := by
  constructor
  · intro h
    exact h0 (third_disj i 0 s 0 h0 h1 (h.trans third_start.symm)).2
  · intro h
    exact h1 (third_disj i 2 s 1 h0 h1 (h.trans third_end.symm)).2
end WhiteheadDirect.WeakGraph
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect.WeakGraph
variable {V E X : Type*} [TopologicalSpace X] (a b : E → V)
def fromV (u : E × Fin 3) : V ⊕ E × Bool :=
  if u.2 = 0 then .inl (a u.1) else .inr (u.1,decide (u.2 = 2))
def toV (u : E × Fin 3) : V ⊕ E × Bool :=
  if u.2 = 2 then .inl (b u.1) else .inr (u.1,decide (u.2 = 1))
theorem distinct (u : E × Fin 3) : fromV a u ≠ toV b u := by
  rcases u with ⟨e,i⟩
  fin_cases i <;> simp [fromV,toV]
theorem unique (u w : E × Fin 3) :
    fromV a u = fromV a w → toV b u = toV b w → u = w := by
  rcases u with ⟨e,i⟩
  rcases w with ⟨f,j⟩
  fin_cases i <;> fin_cases j <;> simp [fromV,toV]
  tauto
theorem irreversible (u w : E × Fin 3) :
    fromV a u = toV b w → toV b u ≠ fromV a w := by
  rcases u with ⟨e,i⟩
  rcases w with ⟨f,j⟩
  fin_cases i <;> fin_cases j <;> simp [fromV,toV]
variable {a b} (G : WeakGraph a b X)
def node : V ⊕ E × Bool → X := Sum.elim G.pt fun p => G.arc p.1 (cut p.2)
theorem node_injective : Function.Injective G.node := by
  rintro (v|⟨e,i⟩) (w|⟨f,j⟩) h
  · exact congrArg Sum.inl (G.pinj h)
  · exact (not_or.mpr (middle_nonempty j) (G.away f _ v h.symm)).elim
  · exact (not_or.mpr (middle_nonempty i) (G.away e _ w h)).elim
  · obtain ⟨rfl,he⟩ := G.disj e f (cut i) (cut j) (middle_nonempty i).1 (middle_nonempty i).2 h
    rw [cut_inj he]
def subdivide : WeakGraph (fromV a) (toV b) X where
  pt := G.node
  arc u := (G.arc u.1).comp (third u.2)
  zero := by
    rintro ⟨e,i⟩
    fin_cases i
    · exact (congrArg (G.arc e) third_start).trans (G.zero e)
    · rfl
    · rfl
  one := by
    rintro ⟨e,i⟩
    fin_cases i
    · exact congrArg (G.arc e) (show third 0 1 = cut false from Subtype.ext (by norm_num [cut,third]))
    · exact congrArg (G.arc e) (show third 1 1 = cut true from Subtype.ext (by norm_num [cut,third]))
    · exact (congrArg (G.arc e) third_end).trans (G.one e)
  pinj := G.node_injective
  away := by
    rintro ⟨e,i⟩ s v h
    by_contra hn
    obtain ⟨h0,h1⟩ := not_or.mp hn
    have hu := third_interior i s h0 h1
    rcases v with v|⟨f,j⟩
    · exact not_or.mpr hu (G.away e _ v h)
    · have he := (G.disj e f (third i s) (cut j) hu.1 hu.2 h).2
      exact h0 (third_disj i _ s 0 h0 h1 he).2
  disj := by
    rintro ⟨e,i⟩ ⟨f,j⟩ s t h0 h1 h
    have hu := third_interior i s h0 h1
    obtain ⟨rfl,he⟩ := G.disj e f (third i s) (third j t) hu.1 hu.2 h
    obtain ⟨rfl,rfl⟩ := third_disj i j s t h0 h1 he
    exact ⟨rfl,rfl⟩
  cover := by
    intro x
    rcases G.cover x with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact .inl ⟨.inl v,rfl⟩
    · obtain ⟨k,s,rfl⟩ := third_onto t
      exact .inr ⟨(e,k),s,rfl⟩
  closed := by
    intro A h
    exact G.closed A fun e => third_quotient.isCoinducing.isClosed_preimage.mp
      (isClosed_sigma_iff.mpr fun i => h (e,i))
theorem subdivide_stable (R : Set X)
    (stable : ∀ e s, s ≠ 0 → s ≠ 1 → G.arc e s ∈ R → ∀ t, G.arc e t ∈ R)
    (u : E × Fin 3) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    G.subdivide.arc u t ∈ R ↔ G.subdivide.pt (fromV a u) ∈ R ∧ G.subdivide.pt (toV b u) ∈ R := by
  rw [← G.subdivide.zero,← G.subdivide.one]
  rcases u with ⟨e,i⟩
  change G.arc e (third i t) ∈ R ↔ G.arc e (third i 0) ∈ R ∧ G.arc e (third i 1) ∈ R
  constructor
  · intro h
    have hi := third_interior i t h0 h1
    exact ⟨stable e _ hi.1 hi.2 h _,stable e _ hi.1 hi.2 h _⟩
  · rintro ⟨hl,hr⟩
    fin_cases i
    · have hm : third 0 1 = cut false := Subtype.ext (by norm_num [cut,third])
      have hi := middle_nonempty false
      rw [← hm] at hi
      exact stable e _ hi.1 hi.2 hr _
    · have hi := middle_nonempty false
      exact stable e _ hi.1 hi.2 hl _
    · have hi := middle_nonempty true
      exact stable e _ hi.1 hi.2 hl _
end WhiteheadDirect.WeakGraph
end
noncomputable section
open Set Topology
open scoped unitInterval Classical
namespace WhiteheadDirect.WeakGraph
variable {V E : Type*} (a b : E → V)
def complex : Simplices V (V ⊕ E) where
  face := Sum.elim (fun i => {i}) (fun e => {a e,b e})
  cover i := ⟨.inl i,by simp⟩
  small t := by
    rcases t with i|e
    · simp
    · by_cases h : a e = b e <;> simp [h]
theorem small (l) : ((complex a b).face l).card ≤ 2 := by
  rcases l with i|e
  · simp [complex]
  · by_cases h : a e = b e <;> simp [complex,h]
def ptAt (i : V) : (complex a b).Space := by
  refine ⟨fun j => if j = i then 1 else 0,.inl i,?_,?_,?_⟩
  · exact fun j => ite_nonneg zero_le_one le_rfl
  · simp [complex]
  · simp [complex]
def weights (e : E) (t : I) (j : V) :=
  (if j = a e then 1 - (t : ℝ) else 0) + (if j = b e then (t : ℝ) else 0)
def parametrization (e : E) : C(I, ↥((complex a b).simplex (.inr e))) := by
  have mem (t : I) : weights a b e t ∈ (complex a b).simplex (.inr e) := by
    refine ⟨fun j => add_nonneg (ite_nonneg (sub_nonneg.mpr t.property.2) le_rfl)
      (ite_nonneg t.property.1 le_rfl),?_,?_⟩
    · simp [complex,weights,Finset.sum_add_distrib]
    · intro i hi
      simp only [complex,Sum.elim_inr,Finset.mem_insert,Finset.mem_singleton] at hi
      simp [weights,(not_or.mp hi).1,(not_or.mp hi).2]
  refine ⟨fun t => ⟨_,mem t⟩,Continuous.subtype_mk (continuous_pi fun j => ?_) _⟩
  unfold weights
  split_ifs <;> fun_prop
variable (dist : ∀ e, a e ≠ b e)
include dist in
theorem onto (e : E) : Function.Surjective (parametrization a b e) := by
  rintro ⟨y,h,one,off⟩
  change (∑ i ∈ ({a e,b e} : Finset V), y i) = 1 at one
  rw [Finset.sum_pair (dist e)] at one
  let t : I := ⟨y (b e),h _,by linarith [h (a e)]⟩
  refine ⟨t,Subtype.ext (funext fun j => ?_)⟩
  change weights a b e t j = y j
  by_cases ha : j = a e
  · simp [weights,ha,dist e,t]
    linarith
  by_cases hb : j = b e
  · simp [weights,hb,(dist e).symm,t]
  · simp [weights,ha,hb,off j (by simp [complex,ha,hb])]
def line (e : E) : C(I,(complex a b).Space) :=
  ⟨_,((complex a b).continuous_chart (.inr e)).comp (parametrization a b e).continuous⟩
theorem line_zero (e : E) : line a b e 0 = ptAt a b (a e) := by
  apply Simplices.Space.ext
  funext j
  change weights a b e 0 j = if j = a e then 1 else 0
  simp [weights]
theorem line_one (e : E) : line a b e 1 = ptAt a b (b e) := by
  apply Simplices.Space.ext
  funext j
  change weights a b e 1 j = if j = b e then 1 else 0
  simp [weights]
theorem pt_support (i j : V) : ptAt a b i ∈ (complex a b).star j ↔ j = i := by
  change 0 < (if j = i then (1 : ℝ) else 0) ↔ _
  split <;> simp_all
theorem line_support (e : E) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) (j : V) :
    line a b e s ∈ (complex a b).star j ↔ j = a e ∨ j = b e := by
  have hs : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))
  change 0 < weights a b e s j ↔ _
  unfold weights
  split_ifs with ha hb hb
  · exact iff_of_true (by linarith) (.inl ha)
  · exact iff_of_true (by linarith) (.inl ha)
  · exact iff_of_true (by linarith) (.inr hb)
  · exact iff_of_false (by linarith) (not_or.mpr ⟨ha,hb⟩)
private theorem singleton_chart (v : V) (x : (complex a b).simplex (.inl v)) :
    (complex a b).chart (.inl v) x = ptAt a b v := by
  apply Simplices.Space.ext
  funext j
  change x.val j = if j = v then 1 else 0
  by_cases hj : j = v
  · rw [if_pos hj,hj]
    simpa [complex] using x.property.2.1
  · rw [if_neg hj]
    exact x.property.2.2 _ (by simp [complex,hj])
include dist in
theorem line_closed (A : Set (complex a b).Space)
    (h : ∀ e, IsClosed (line a b e ⁻¹' A)) : IsClosed A := by
  apply (complex a b).quotient.isCoinducing.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  rintro (v|e)
  · change IsClosed ((complex a b).chart (.inl v) ⁻¹' A)
    rw [show (complex a b).chart (.inl v) = fun _ => ptAt a b v from
      funext (singleton_chart a b v)]
    by_cases h : ptAt a b v ∈ A <;> simp [Set.preimage,h]
  · have q := IsQuotientMap.of_surjective_continuous (onto a b dist e)
      (parametrization a b e).continuous
    exact q.isCoinducing.isClosed_preimage.mp (h e)
variable (uniq : ∀ e f, a e = a f → b e = b f → e = f)
    (rev : ∀ e f, a e = b f → b e ≠ a f)
def linearGraph : WeakGraph a b (complex a b).Space where
  pt := ptAt a b
  arc := line a b
  zero := line_zero a b
  one := line_one a b
  pinj := by
    intro i j h
    exact (pt_support a b j i).mp (h ▸ (pt_support a b i i).mpr rfl)
  away := by
    intro e t i he
    by_contra hn
    obtain ⟨h0,h1⟩ := not_or.mp hn
    have left := (line_support a b e t h0 h1 (a e)).mpr (.inl rfl)
    have right := (line_support a b e t h0 h1 (b e)).mpr (.inr rfl)
    rw [he,pt_support] at left right
    exact dist e (left.trans right.symm)
  disj := by
    intro e f s t hs hs' he
    have incl (i : V) (h : i = a e ∨ i = b e) : i = a f ∨ i = b f := by
      have pos := (line_support a b e s hs hs' i).mpr h
      rw [he] at pos
      change 0 < weights a b f t i at pos
      by_contra hn
      simp [weights,(not_or.mp hn).1,(not_or.mp hn).2] at pos
    have eq : e = f := by
      rcases incl (a e) (.inl rfl) with h|h <;> rcases incl (b e) (.inr rfl) with k|k
      · exact (dist e (h.trans k.symm)).elim
      · exact uniq _ _ h k
      · exact (rev _ _ h k).elim
      · exact (dist e (h.trans k.symm)).elim
    subst f
    have ht : weights a b e s (b e) = weights a b e t (b e) :=
      congrArg (fun y => y.val (b e)) he
    exact ⟨rfl,Subtype.ext (by simpa [weights,(dist e).symm] using ht)⟩
  cover := by
    intro y
    obtain ⟨⟨v|e,z⟩,rfl⟩ := (complex a b).quotient.surjective y
    · exact .inl ⟨v,singleton_chart a b v z⟩
    · obtain ⟨t,rfl⟩ := onto a b dist e z
      exact .inr ⟨e,t,rfl⟩
  closed := line_closed a b dist
include dist uniq rev in
theorem realize {X : Type*} [TopologicalSpace X] (G : WeakGraph a b X)
    (R : Set X) (stable : ∀ e t, t ≠ 0 → t ≠ 1 →
      (G.arc e t ∈ R ↔ G.pt (a e) ∈ R ∧ G.pt (b e) ∈ R)) :
    ∃ f : X ≃ₜ (complex a b).Space, ∀ x, x ∈ R ↔
      ∀ i, f x ∈ (complex a b).star i → G.pt i ∈ R := by
  obtain ⟨f,pt,arc⟩ := G.homeo (linearGraph a b dist uniq rev)
  have atPt (j : V) : G.pt j ∈ R ↔ ∀ i, f (G.pt j) ∈ (complex a b).star i → G.pt i ∈ R := by
    rw [pt]
    change G.pt j ∈ R ↔ ∀ i, ptAt a b j ∈ (complex a b).star i → G.pt i ∈ R
    simp [pt_support]
  refine ⟨f,fun x => ?_⟩
  rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
  · exact atPt i
  by_cases h : t = 0 ∨ t = 1
  · rcases h with rfl|rfl
    · rw [G.zero]
      exact atPt _
    · rw [G.one]
      exact atPt _
  obtain ⟨h0,h1⟩ := not_or.mp h
  rw [stable _ _ h0 h1,arc]
  change _ ↔ ∀ i, line a b e t ∈ (complex a b).star i → G.pt i ∈ R
  simp only [line_support a b e t h0 h1]
  constructor
  · rintro ⟨h,k⟩ i (rfl|rfl)
    · exact h
    · exact k
  · intro h
    exact ⟨h _ (.inl rfl),h _ (.inr rfl)⟩
end WhiteheadDirect.WeakGraph
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect.EdgeMap
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
theorem graph_closed (A : Set (graph X)) (h : ∀ e, IsClosed (path e ⁻¹' A)) : IsClosed A := by
  let B : Set X := Subtype.val '' A
  have hc : IsClosed B := by
    refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (subset_univ B) ?_
    intro n hn e
    by_cases h1 : n = 1
    · subst n
      right
      rw [← path_range,← image_preimage_eq_inter_range]
      have eq : ((CyclicTowers.Topology.incl (graph X)).comp (path e)) ⁻¹' B = path e ⁻¹' A := by
        ext t
        change (path e t).val ∈ B ↔ path e t ∈ A
        exact ⟨fun ⟨y,hy,he⟩ => Set.mem_of_eq_of_mem (show path e t = y from (Subtype.ext he).symm) hy,
          fun ht => ⟨_,ht,rfl⟩⟩
      rw [eq]
      exact ((h e).isCompact.image (ContinuousMap.continuous _)).isClosed
    · left
      have ht : (2 : ℕ∞) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      exact Disjoint.mono_left (image_subset_iff.mpr fun y _ => y.property)
        (RelCWComplex.disjoint_skeletonLT_openCell (j := e) ht)
  simpa only [B,preimage_image_eq _ Subtype.val_injective] using hc.preimage
    (continuous_subtype_val (p := fun x => x ∈ graph X))
theorem point_injective : Function.Injective (point (X := X)) := by
  intro v w he
  have mem (i : vertex X) : (point i).val ∈ RelCWComplex.openCell (C := (univ : Set X)) 0 i :=
    RelCWComplex.map_zero_mem_openCell (C := (univ : Set X)) 0 i
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (C := (univ : Set X)) (Set.not_disjoint_iff.mpr
      ⟨(point v).val,mem v,Set.mem_of_eq_of_mem (congrArg Subtype.val he) (mem w)⟩)
  exact eq_of_heq (Sigma.mk.inj eq).2
def weakGraph (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    WeakGraph (left (X := X)) (right (X := X)) (graph X) where
  pt := point
  arc := path
  zero := path_zero
  one := path_one
  pinj := point_injective
  away := path_meets_point
  disj e f s t hs ht := path_meets_path e f s t (not_or.mpr ⟨hs,ht⟩)
  cover := cover
  closed := graph_closed
end WhiteheadDirect.EdgeMap
end
noncomputable section
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
namespace WhiteheadDirect.Cells
universe u v
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
open CyclicTowers.DiskHEP in
def attach (a : Attachment X J n) (j : J) : C(Boundary n,a.lower) :=
  ⟨fun b => ⟨a.chart j (boundaryInclusion n b), a.boundary _ _ (by
      change ‖b.val‖ = 1
      simpa only [mem_sphere,dist_zero_right] using b.property)⟩,
    ((a.chart j).continuous.comp (boundaryInclusion n).continuous).subtype_mk _⟩
theorem glue (a : Attachment X J n) (l : C(a.lower,Y)) (d : J → C(Disk n,Y))
    (h : ∀ j (z : Disk n) (hz : ‖z.val‖ = 1),
      d j z = l ⟨a.chart j z, a.boundary j z hz⟩) :
    ∃ g : C(X,Y), (∀ x : a.lower, g x.val = l x) ∧ ∀ j z, g (a.chart j z) = d j z := by
  let u : C(a.Rep,Y) :=
    ⟨Sum.elim l (fun p => d p.1 p.2),
      continuous_sum_dom.mpr ⟨l.continuous, continuous_sigma fun j => (d j).continuous⟩⟩
  let q : C(a.Rep,X) := ⟨a.q,a.quotient.continuous⟩
  have hq : IsQuotientMap q := a.quotient
  have low (p : a.Rep) (hp : a.q p ∈ a.lower) : u p = l ⟨a.q p,hp⟩ := by
    rcases p with x | ⟨j,z⟩
    · rfl
    · have he := (a.radius_eq_one_iff _).mpr hp
      change a.radius (a.chart j z) = 1 at he
      rw [a.radius_chart] at he
      exact h j z he
  have hf : Function.FactorsThrough u q := by
    intro p r he
    change a.q p = a.q r at he
    by_cases hp : a.q p ∈ a.lower
    · have hr : a.q r ∈ a.lower := he ▸ hp
      exact (low p hp).trans ((congrArg l (Subtype.ext he)).trans (low r hr).symm)
    have hr : a.q r ∉ a.lower := he ▸ hp
    rcases p with x | ⟨j,z⟩
    · exact (hp x.property).elim
    rcases r with x | ⟨k,w⟩
    · exact (hr x.property).elim
    have hz := lt_of_le_of_ne (Attachment.disk_norm_le z) (fun h => hp (a.boundary j z h))
    have hw := lt_of_le_of_ne (Attachment.disk_norm_le w) (fun h => hr (a.boundary k w h))
    obtain ⟨rfl,rfl⟩ := a.disjoint j k z w hz hw he
    rfl
  exact ⟨hq.lift u hf,
    fun x => DFunLike.congr_fun (hq.lift_comp u hf) (.inl x),
    fun j z => DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨j,z⟩)⟩
end WhiteheadDirect.Cells
end
noncomputable section
open Set Metric Topology CyclicTowers.DiskHEP
open scoped unitInterval
namespace WhiteheadDirect.AttachEquivCylinder
variable {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
def top (n : ℕ) : C(Disk n,I × Disk n) :=
  ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩
def projected (n : ℕ) : C(Disk n,I × Disk n) :=
  ⟨fun z => (retract n (1,z)).val, continuous_subtype_val.comp
    ((retract n).continuous.comp (continuous_const.prodMk continuous_id))⟩
theorem projected_rim (z : Disk n) (hz : ‖z.val‖ = 1) :
    projected n z = (1,z) :=
  congrArg Subtype.val (retract_corner (⟨(1,z), Or.inr hz⟩ : Corner n))
theorem project_top (n : ℕ) :
    (top n).HomotopicRel (projected n) {z | ‖z.val‖ = 1} := by
  let r := projected n
  let h (t : I) (z : Disk n) : I × Disk n :=
    (⟨(1 - t.val) • (1 : ℝ) + t.val • (r z).1.val,
       convex_Icc (0 : ℝ) 1 (right_mem_Icc.mpr zero_le_one) (r z).1.property
         (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩,
     ⟨(1 - t.val) • z.val + t.val • (r z).2.val,
       convex_closedBall 0 1 z.property (r z).2.property (sub_nonneg.mpr t.property.2)
         t.property.1 (sub_add_cancel _ _)⟩)
  refine ⟨{ toFun := fun p => h p.1 p.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · unfold h
    fun_prop
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,top]
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,r]
  · intro t z hz
    have hr : r z = (1,z) := projected_rim z hz
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,hr,top,← add_smul]
theorem top_to_projection (L : C(I × Disk n,Y)) :
    (L.comp (top n)).HomotopicRel (L.comp (projected n)) {z | ‖z.val‖ = 1} := by
  obtain ⟨H⟩ := project_top n
  exact ⟨{ toFun := L.comp H.toContinuousMap
           continuous_toFun := (L.comp H.toContinuousMap).continuous
           map_zero_left := fun z => congrArg L (H.apply_zero z)
           map_one_left := fun z => congrArg L (H.apply_one z)
           prop' := fun t _ hz => congrArg L (H.eq_fst t hz) }⟩
theorem tops (L R : C(I × Disk n,Y))
    (base : ∀ z, L (0,z) = R (0,z))
    (rim : ∀ t z, L (t,boundaryInclusion n z) = R (t,boundaryInclusion n z)) :
    (L.comp (top n)).HomotopicRel (R.comp (top n)) {z | ‖z.val‖ = 1} := by
  have corner (z : Corner n) : L z.val = R z.val := by
    obtain ⟨w,rfl⟩ := cornerQuot_surjective n z
    rcases w with w | ⟨t,w⟩
    · exact base w
    · exact rim t w
  have h : L.comp (projected n) = R.comp (projected n) :=
    ContinuousMap.ext fun z => corner (retract n (1,z))
  have hl := top_to_projection L
  rw [h] at hl
  exact hl.trans (top_to_projection R).symm
theorem extend_proj (d : C(Disk n,Y)) (w : C(I × Boundary n,Y))
    (hw : ∀ z, w (0,z) = d (boundaryInclusion n z)) (p : I × Disk n) :
    extend d w hw p = extend d w hw (retract n p).val := by
  simp only [extend,ContinuousMap.comp_apply,retract_corner]
theorem extend_natural (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (hf : ∀ z, h (0,z) = f (boundaryInclusion n z))
    (f' : C(Disk n,Z)) (h' : C(I × Boundary n,Z))
    (hf' : ∀ z, h' (0,z) = f' (boundaryInclusion n z))
    (g : C(Y,Z)) (base : ∀ z, g (f z) = f' z)
    (rim : ∀ t z, g (h (t,z)) = h' (t,z)) (p : I × Disk n) :
    g (extend f h hf p) = extend f' h' hf' p := by
  rw [extend_proj f h hf p,extend_proj f' h' hf' p]
  obtain ⟨z,hz⟩ := cornerQuot_surjective n (retract n p)
  rw [← hz,extend_corner,extend_corner]
  rcases z with z | ⟨t,z⟩
  · exact base z
  · exact rim t z
end WhiteheadDirect.AttachEquivCylinder
end
noncomputable section
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (Boundary boundaryInclusion extend extend_side extend_zero)
open scoped unitInterval
namespace WhiteheadDirect
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
structure AttachEquiv (a : Attachment X J n) (b : Attachment Y J n) where
  e : a.lower ≃ₜ b.lower
  slide : ∀ j, (Cells.attach b j).Homotopy
    ((⟨e, e.continuous⟩ : C(a.lower,b.lower)).comp (Cells.attach a j))
namespace AttachEquiv
variable {a : Attachment X J n} {b : Attachment Y J n} (E : AttachEquiv a b)
def symm : AttachEquiv b a where
  e := E.e.symm
  slide j := {
    toFun := fun p => E.e.symm ((E.slide j).symm p)
    continuous_toFun := E.e.symm.continuous.comp (E.slide j).symm.continuous
    map_zero_left := fun z => (congrArg E.e.symm ((E.slide j).symm.apply_zero z)).trans
      (E.e.symm_apply_apply _)
    map_one_left := fun z => congrArg E.e.symm ((E.slide j).symm.apply_one z) }
def wall (j : J) : C(I × Boundary n,Y) :=
  (incl b.lower).comp (E.slide j).toContinuousMap
theorem compat (j : J) (z : Boundary n) :
    E.wall j (0,z) = b.chart j (boundaryInclusion n z) :=
  congrArg Subtype.val ((E.slide j).apply_zero z)
def cylinder (j : J) : C(I × Disk n,Y) :=
  extend (b.chart j) (E.wall j) (E.compat j)
theorem cylinder_zero (j : J) (z : Disk n) : E.cylinder j (0,z) = b.chart j z :=
  extend_zero _ _ _ z
theorem cylinder_side (j : J) (t : I) (z : Boundary n) :
    E.cylinder j (t,boundaryInclusion n z) = (E.slide j (t,z)).val :=
  extend_side _ _ _ t z
theorem glue : ∃ f : C(X,Y),
    (∀ x : a.lower, f x.val = (E.e x).val) ∧
    ∀ j z, f (a.chart j z) = E.cylinder j (1,z) := by
  let l : C(a.lower,Y) := ⟨fun x => (E.e x).val, continuous_subtype_val.comp E.e.continuous⟩
  let d (j : J) := (E.cylinder j).comp (AttachEquivCylinder.top n)
  apply Cells.glue a l d
  intro j z hz
  let w : Boundary n := ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩
  exact (E.cylinder_side j 1 w).trans (congrArg Subtype.val ((E.slide j).apply_one w))
def map : C(X,Y) := E.glue.choose
theorem map_lower (x : a.lower) : E.map x.val = (E.e x).val :=
  E.glue.choose_spec.1 x
theorem map_chart (j : J) (z : Disk n) : E.map (a.chart j z) = E.cylinder j (1,z) :=
  E.glue.choose_spec.2 j z
variable {U V K : Type*} [TopologicalSpace U] [TopologicalSpace V]
  {c : Attachment U K n} {d : Attachment V K n}
theorem natural (D : AttachEquiv c d) (f : C(X,U)) (g : C(Y,V)) (i : J → K)
    (diskF : ∀ j z, f (a.chart j z) = c.chart (i j) z)
    (diskG : ∀ j z, g (b.chart j z) = d.chart (i j) z)
    (low : ∀ x : a.lower, ∃ y : c.lower, f x.val = y.val ∧ g (E.e x).val = (D.e y).val)
    (side : ∀ j t z, g (E.slide j (t,z)).val = (D.slide (i j) (t,z)).val) :
    g.comp E.map = D.map.comp f := by
  ext x
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with w | ⟨j,z⟩
  · obtain ⟨y,hf,hg⟩ := low w
    change g (E.map w.val) = D.map (f w.val)
    rw [E.map_lower,hf,D.map_lower,hg]
  · change g (E.map (a.chart j z)) = D.map (f (a.chart j z))
    rw [E.map_chart,diskF,D.map_chart]
    exact AttachEquivCylinder.extend_natural _ _ (E.compat j) _ _ (D.compat (i j))
      g (diskG j) (side j) (1,z)
theorem disk_roundtrip (D : AttachEquiv b a)
    (side : ∀ j t z, D.e (E.slide j (t,z)) = D.slide j (σ t,z)) (j : J) :
    ((D.map.comp E.map).comp (a.chart j)).HomotopicRel (a.chart j) {z | ‖z.val‖ = 1} := by
  let L := D.map.comp (E.cylinder j)
  let rev : C(I × Disk n,I × Disk n) := ⟨fun p => (σ p.1,p.2), by fun_prop⟩
  let R := (D.cylinder j).comp rev
  have base (z : Disk n) : L (0,z) = R (0,z) := by
    change D.map (E.cylinder j (0,z)) = D.cylinder j (σ 0,z)
    rw [E.cylinder_zero,D.map_chart,unitInterval.symm_zero]
  have rim (t : I) (z : Boundary n) :
      L (t,boundaryInclusion n z) = R (t,boundaryInclusion n z) := by
    change D.map (E.cylinder j (t,boundaryInclusion n z)) =
      D.cylinder j (σ t,boundaryInclusion n z)
    rw [E.cylinder_side,D.map_lower,D.cylinder_side,side]
  have hl : L.comp (AttachEquivCylinder.top n) = (D.map.comp E.map).comp (a.chart j) :=
    ContinuousMap.ext fun z => congrArg D.map (E.map_chart j z).symm
  have hr : R.comp (AttachEquivCylinder.top n) = a.chart j := by
    apply ContinuousMap.ext
    intro z
    change D.cylinder j (σ 1,z) = a.chart j z
    rw [unitInterval.symm_one,D.cylinder_zero]
  have h := AttachEquivCylinder.tops L R base rim
  rw [hl,hr] at h
  exact h
theorem roundtrip (D : AttachEquiv b a)
    (low : ∀ x, D.e (E.e x) = x)
    (side : ∀ j t z, D.e (E.slide j (t,z)) = D.slide j (σ t,z)) :
    (D.map.comp E.map).HomotopicRel (ContinuousMap.id X) a.lower := by
  have hlower (x : a.lower) : (D.map.comp E.map) x.val = x.val := by
    rw [ContinuousMap.comp_apply,E.map_lower,D.map_lower, low]
  let H (j : J) := (E.disk_roundtrip D side j).some
  let l := ((ContinuousMap.Homotopy.refl (incl a.lower)).toContinuousMap.comp
    ContinuousMap.prodSwap).curry
  let d (j : J) := ((H j).toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap).curry
  have rim (j : J) (z : Disk n) (hz : ‖z.val‖ = 1) :
      d j z = l ⟨a.chart j z,a.boundary j z hz⟩ := by
    apply ContinuousMap.ext
    intro t
    exact ((H j).eq_fst t (show z ∈ {w : Disk n | ‖w.val‖ = 1} from hz)).trans
      (hlower ⟨a.chart j z,a.boundary j z hz⟩)
  obtain ⟨g,hl,hd⟩ := Cells.glue a l d rim
  let G := g.uncurry.comp ContinuousMap.prodSwap
  refine ⟨{ toFun := G
            continuous_toFun := G.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 0).trans (hlower w).symm
    · exact (DFunLike.congr_fun (hd j z) 0).trans ((H j).apply_zero z)
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact DFunLike.congr_fun (hl w) 1
    · exact (DFunLike.congr_fun (hd j z) 1).trans ((H j).apply_one z)
  · intro t x hx
    exact (DFunLike.congr_fun (hl ⟨x,hx⟩) t).trans (hlower ⟨x,hx⟩).symm
theorem left_inv : (E.symm.map.comp E.map).HomotopicRel (ContinuousMap.id X) a.lower := by
  apply E.roundtrip E.symm E.e.symm_apply_apply
  intro j t z
  change E.e.symm (E.slide j (t,z)) = E.e.symm (E.slide j (σ (σ t),z))
  rw [unitInterval.symm_symm]
theorem right_inv : (E.map.comp E.symm.map).HomotopicRel (ContinuousMap.id Y) b.lower := by
  apply E.symm.roundtrip E E.e.apply_symm_apply
  intro j t z
  exact E.e.apply_symm_apply (E.slide j (σ t,z))
def equiv : ContinuousMap.HomotopyEquiv X Y where
  toFun := E.map
  invFun := E.symm.map
  left_inv := ⟨E.left_inv.some.toHomotopy⟩
  right_inv := ⟨E.right_inv.some.toHomotopy⟩
end AttachEquiv
end WhiteheadDirect
end
noncomputable section
open Set Topology
open scoped Classical
namespace WhiteheadDirect.Simplices
universe u
variable {K L J T : Type*} (D : Simplices K L) (M : Simplices J T)
structure Inclusion where
  vertex : K → J
  inj : Function.Injective vertex
  faces : ∀ l, ∃ t, ∀ i, i ∈ D.face l → vertex i ∈ M.face t
namespace Inclusion
variable {D M} (e : D.Inclusion M)
def extend (w : K → ℝ) (i : J) : ℝ :=
  if h : ∃ k, e.vertex k = i then w h.choose else 0
theorem on_vertex (w : K → ℝ) (k : K) : e.extend w (e.vertex k) = w k := by
  have h : ∃ j, e.vertex j = e.vertex k := ⟨k,rfl⟩
  rw [extend,dif_pos h,e.inj h.choose_spec]
theorem outside (w : K → ℝ) (i : J) (h : i ∉ range e.vertex) : e.extend w i = 0 :=
  dif_neg h
theorem in_simplex (l : L) (t : T) (sub : ∀ i, i ∈ D.face l → e.vertex i ∈ M.face t)
    {w : K → ℝ} (hw : w ∈ D.simplex l) : e.extend w ∈ M.simplex t := by
  have off (i) (hi : i ∉ (D.face l).image e.vertex) : e.extend w i = 0 := by
    by_cases hr : i ∈ range e.vertex
    · obtain ⟨k,rfl⟩ := hr
      rw [e.on_vertex]
      exact hw.2.2 k (fun h => hi (Finset.mem_image.mpr ⟨k,h,rfl⟩))
    exact e.outside w _ hr
  have inc : (D.face l).image e.vertex ⊆ M.face t := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub k hk
  refine ⟨fun i => ?_,?_,fun i hi => off i (fun h => hi (inc h))⟩
  · unfold extend
    split
    · exact hw.1 _
    · exact le_rfl
  · rw [← Finset.sum_subset inc (fun i _ h => off i h),Finset.sum_image e.inj.injOn]
    simpa only [e.on_vertex] using hw.2.1
def map : C(D.Space,M.Space) := by
  let f (z : D.Space) : M.Space := ⟨e.extend z.val,by
    obtain ⟨l,hl⟩ := z.property
    obtain ⟨t,ht⟩ := e.faces l
    exact ⟨t,e.in_simplex l t ht hl⟩⟩
  refine ⟨f,D.quotient.continuous_iff.mpr (continuous_sigma_iff.mpr fun l => ?_)⟩
  obtain ⟨t,ht⟩ := e.faces l
  let g (x : D.simplex l) : M.simplex t := ⟨e.extend x.val,e.in_simplex l t ht x.property⟩
  have cg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold extend
    split
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact continuous_const
  exact (M.continuous_chart t).comp cg
theorem map_val (z : D.Space) : (e.map z).val = e.extend z.val := rfl
def trans {A B : Type*} {N : Simplices A B} (d : M.Inclusion N) :
    D.Inclusion N := by
  refine ⟨d.vertex ∘ e.vertex,d.inj.comp e.inj,?_⟩
  intro l
  obtain ⟨t,ht⟩ := e.faces l
  obtain ⟨s,hs⟩ := d.faces t
  exact ⟨s,fun i hi => hs _ (ht i hi)⟩
end Inclusion
end WhiteheadDirect.Simplices
end
noncomputable section
open Set Topology
open scoped Classical
namespace WhiteheadDirect.Simplices
universe u
variable {K L J T : Type*} {D : Simplices K L} {M : Simplices J T}
theorem simplex_compact (D : Simplices K L) (l : L) : IsCompact (D.simplex l) := by
  refine (isCompact_Icc (a := (0 : K → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · unfold simplex
    rw [Set.ofPred_and,Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  · intro x hx
    refine ⟨hx.1,fun i => ?_⟩
    change x i ≤ 1
    by_cases hi : i ∈ D.face l
    · exact (Finset.single_le_sum (fun j _ => hx.1 j) hi).trans hx.2.1.le
    · rw [hx.2.2 i hi]
      exact zero_le_one
namespace Inclusion
variable (e : D.Inclusion M)
    (full : ∀ t, {i | e.vertex i ∈ M.face t}.Nonempty →
      ∃ l, ∀ i, e.vertex i ∈ M.face t → i ∈ D.face l)
private theorem injective_map : Function.Injective e.map := by
  intro x y he
  refine Space.ext (funext fun i => ?_)
  have h := congrFun (congrArg Space.val he) (e.vertex i)
  simpa only [e.map_val,e.on_vertex] using h
private theorem contained (x : D.Space) (t : T) (hx : (e.map x).val ∈ M.simplex t)
    (l : L) (hl : ∀ i, e.vertex i ∈ M.face t → i ∈ D.face l) : x.val ∈ D.simplex l := by
  obtain ⟨s,h⟩ := x.property
  have off (i : K) (hi : i ∉ D.face l) : x.val i = 0 := by
    rw [← e.on_vertex x.val i]
    exact hx.2.2 _ (fun he => hi (hl i he))
  refine ⟨h.1, ?_, off⟩
  exact (Finset.sum_congr_of_eq_on_inter (fun i _ => h.2.2 i)
    (fun i _ => off i) (fun _ _ _ => rfl)).trans h.2.1
include full in
theorem image (y : M.Space) :
    y ∈ range e.map ↔ ∀ i, y ∈ M.star i → i ∈ range e.vertex := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact by_contra fun hn => ne_of_gt hi (e.outside _ _ hn)
  intro h
  obtain ⟨t,ht⟩ := y.property
  obtain ⟨j,hj⟩ := M.covered y
  obtain ⟨k,rfl⟩ := h _ hj
  obtain ⟨l,hl⟩ := full t ⟨k,by_contra fun hn => ne_of_gt hj (ht.2.2 _ hn)⟩
  have off (i : J) (hi : i ∉ (D.face l).image e.vertex) : y.val i = 0 := by
    apply le_antisymm _ (ht.1 i)
    by_contra! hpos
    obtain ⟨r,rfl⟩ := h _ hpos
    exact hi (Finset.mem_image.mpr ⟨r,hl r (by_contra fun hn => hpos.ne' (ht.2.2 _ hn)),rfl⟩)
  have mem : y.val ∘ e.vertex ∈ D.simplex l := by
    refine ⟨fun i => ht.1 _,?_,fun i hi => ht.2.2 _ (fun he => hi (hl i he))⟩
    change (∑ i ∈ D.face l, y.val (e.vertex i)) = 1
    rw [← Finset.sum_image e.inj.injOn]
    exact (Finset.sum_congr_of_eq_on_inter (fun i _ => ht.2.2 i)
      (fun i _ => off i) (fun _ _ _ => rfl)).trans ht.2.1
  refine ⟨⟨_,l,mem⟩,Space.ext (funext fun i => ?_)⟩
  rw [e.map_val]
  by_cases hi : i ∈ range e.vertex
  · obtain ⟨r,rfl⟩ := hi
    exact e.on_vertex _ r
  · rw [e.outside _ i hi]
    exact (le_antisymm (not_lt.mp fun hpos => hi (h _ hpos)) (ht.1 i)).symm
include full in
theorem closedEmbedding : IsClosedEmbedding e.map := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap e.map.continuous e.injective_map ?_
  intro A hA
  apply M.quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  intro t
  change IsClosed (M.chart t ⁻¹' (e.map '' A))
  rcases (M.chart t ⁻¹' (e.map '' A)).eq_empty_or_nonempty with h|⟨z,x,_,hx⟩
  · rw [h]
    exact isClosed_empty
  obtain ⟨k,hk⟩ := D.covered x
  have hk' : e.vertex k ∈ M.face t := by
    by_contra hn
    have e0 := z.property.2.2 _ hn
    have hh := congrFun (congrArg Space.val hx) (e.vertex k)
    rw [e.map_val,e.on_vertex] at hh
    exact ne_of_gt hk (hh.trans e0)
  obtain ⟨l,hl⟩ := full t ⟨k,hk'⟩
  let : CompactSpace (D.simplex l) := isCompact_iff_compactSpace.mp (simplex_compact D l)
  have ha := (hA.preimage (D.continuous_chart l)).isCompact
  let f (z : D.simplex l) := (e.map (D.chart l z)).val
  have hc : Continuous f := M.continuous_val.comp (e.map.continuous.comp (D.continuous_chart l))
  convert (ha.image hc).isClosed.preimage
    (continuous_subtype_val : Continuous (Subtype.val : M.simplex t → J → ℝ)) using 1
  ext w
  constructor
  · rintro ⟨u,hu,he⟩
    have hs : (e.map u).val ∈ M.simplex t := by rw [he]; exact w.property
    exact ⟨⟨u.val,e.contained u t hs l hl⟩,hu,congrArg Space.val he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨D.chart l u,hu,Space.ext he⟩
end Inclusion
end WhiteheadDirect.Simplices
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect.Simplices
variable {J T : Type*} (D : Simplices J T)
def restrictChart (S : Set D.Space) (t : T) (x : D.chart t ⁻¹' S) : S :=
  ⟨D.chart t x.val,x.property⟩
theorem restrictQuotient (S : Set D.Space) (hs : IsOpen S) :
    IsQuotientMap (fun p : (Σ t, ↥(D.chart t ⁻¹' S)) => D.restrictChart S p.1 p.2) := by
  refine ⟨isCoinducing_iff.mpr (fun A => ?_),?_⟩
  · rw [isOpen_sigma_iff,hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
      ← D.quotient.isCoinducing.isOpen_preimage,isOpen_sigma_iff]
    refine forall_congr' fun t => ?_
    have ht : IsOpen (D.chart t ⁻¹' S) := hs.preimage (D.continuous_chart t)
    rw [ht.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
    apply iff_of_eq
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨D.restrictChart S t y,hy,rfl⟩
    · rintro ⟨y,hy,h⟩
      change y.val = D.chart t x at h
      have hx : D.chart t x ∈ S := h ▸ y.property
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change D.restrictChart S t ⟨x,hx⟩ ∈ A
      rwa [show D.restrictChart S t ⟨x,hx⟩ = y from Subtype.ext h.symm]
  · rintro ⟨x,hx⟩
    obtain ⟨⟨t,z⟩,rfl⟩ := D.quotient.surjective x
    exact ⟨⟨t,⟨z,hx⟩⟩,rfl⟩
theorem continuous_homotopy {Z : Type*} [TopologicalSpace Z]
    (S : Set D.Space) (hs : IsOpen S) (H : I × S → Z)
    (h : ∀ t, Continuous fun p : ↥(D.chart t ⁻¹' S) × I =>
      H (p.2,D.restrictChart S t p.1)) : Continuous H := by
  apply (D.restrictQuotient S hs).continuous_lift_prod_right
  let e : (Σ t, ↥(D.chart t ⁻¹' S) × I) ≃ₜ I × (Σ t, ↥(D.chart t ⁻¹' S)) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.isQuotientMap.continuous_iff.mpr
  exact continuous_sigma_iff.mpr h
end WhiteheadDirect.Simplices
end
noncomputable section
namespace WhiteheadDirect.Nerve
open scoped unitInterval
variable {J Y : Type*} [TopologicalSpace Y]
def blend (t : I) (a b : J → ℝ) (i : J) := (1 - (t : ℝ)) * a i + (t : ℝ) * b i

theorem blend_continuous {t : Y → I} {a b : Y → J → ℝ}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => blend (t y) (a y) (b y)) := by
  refine continuous_pi fun i => ?_
  have h := continuous_subtype_val.comp ht
  exact ((continuous_const.sub h).mul ((continuous_apply i).comp ha)).add
    (h.mul ((continuous_apply i).comp hb))
end WhiteheadDirect.Nerve
end
noncomputable section
open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
namespace WhiteheadDirect.Period
open TwoSphere
abbrev S := Metric.sphere (0 : Fin 2 → ℝ) 1
def high (t : I) : I :=
  ⟨min 1 (2 * (t : ℝ)),le_min zero_le_one (by linarith [t.2.1]),min_le_left _ _⟩
def low (t : I) : I :=
  ⟨max 0 (2 * (t : ℝ) - 1),le_max_left _ _,max_le zero_le_one (by linarith [t.2.2])⟩
theorem continuous_high : Continuous high :=
  (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
theorem continuous_low : Continuous low :=
  (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
    continuous_const)).subtype_mk _
theorem extreme (t : I) : high t = 1 ∨ low t = 0 := by
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · exact Or.inl (Subtype.ext (min_eq_left h))
  · exact Or.inr (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))
theorem sum_coords (t : I) : (high t : ℝ) + (low t : ℝ) = 2 * t := by
  change min 1 (2 * (t : ℝ)) + max 0 (2 * (t : ℝ) - 1) = _
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
    ring
theorem param (u v : I) (h : u = 1 ∨ v = 0) : ∃ t : I, high t = u ∧ low t = v := by
  let t : I := ⟨((u : ℝ) + v) / 2, by
    exact ⟨by linarith [u.2.1,v.2.1], by linarith [u.2.2,v.2.2]⟩⟩
  have he : 2 * (t : ℝ) = (u : ℝ) + v := by dsimp [t]; ring
  refine ⟨t,Subtype.ext ?_,Subtype.ext ?_⟩
  · change min 1 (2 * (t : ℝ)) = _
    rw [he]
    rcases h with rfl | rfl
    · exact min_eq_left (by simp [v.2.1])
    · simpa only [Set.Icc.coe_zero,add_zero] using min_eq_right u.2.2
  · change max 0 (2 * (t : ℝ) - 1) = _
    rw [he]
    rcases h with rfl | rfl
    · rw [Set.Icc.coe_one,add_sub_cancel_left,max_eq_right v.2.1]
    · rw [Set.Icc.coe_zero,add_zero,max_eq_left (sub_nonpos.mpr u.2.2)]
def pair (u v : I) : Square 2 := fun i => if i = 0 then u else v
theorem pair_surj (z : Square 2) : pair (z 0) (z 1) = z := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
theorem pair_continuous {Z : Type*} [TopologicalSpace Z] {f g : Z → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => pair (f z) (g z)) := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simpa only [pair,h,ite_true] using hf
  · simpa only [pair,h,ite_false] using hg
def first : C(I,S) where
  toFun t := ⟨(pack (pair (high t) (low t))).val, by
    apply pack_rim
    rcases extreme t with h|h
    · exact ⟨0,Or.inr h⟩
    · exact ⟨1,Or.inl h⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h := continuous_subtype_val.comp
      (pack.continuous.comp (pair_continuous continuous_high continuous_low))
    exact h
def second : C(I,S) where
  toFun t := ⟨(pack (pair (low t) (high t))).val, by
    apply pack_rim
    rcases extreme t with h|h
    · exact ⟨1,Or.inr h⟩
    · exact ⟨0,Or.inl h⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h := continuous_subtype_val.comp
      (pack.continuous.comp (pair_continuous continuous_low continuous_high))
    exact h
theorem first_zero : first 0 = second 0 := by
  have he : high 0 = low 0 := Subtype.ext (by norm_num [high,low])
  apply Subtype.ext
  change (pack (pair (high 0) (low 0))).val = (pack (pair (low 0) (high 0))).val
  rw [he]
theorem first_one : first 1 = second 1 := by
  have he : high 1 = low 1 := Subtype.ext (by norm_num [high,low])
  apply Subtype.ext
  change (pack (pair (high 1) (low 1))).val = (pack (pair (low 1) (high 1))).val
  rw [he]
def rimMap : C(S, OAI.EilenbergGanea.CWCover.Disk 2) :=
  ⟨fun x => ⟨x.val, Metric.sphere_subset_closedBall x.property⟩, continuous_subtype_val.subtype_mk _⟩
def time (z : S) : ℝ :=
  (unpack (rimMap z) 0 : ℝ) + (unpack (rimMap z) 1 : ℝ)
theorem read_first (t : I) : unpack (rimMap (first t)) = pair (high t) (low t) :=
  unpack_pack _
theorem read_second (t : I) : unpack (rimMap (second t)) = pair (low t) (high t) :=
  unpack_pack _
theorem time_first (t : I) : time (first t) = 2 * t := by
  rw [time,read_first]
  exact sum_coords t
theorem time_second (t : I) : time (second t) = 2 * t := by
  rw [time,read_second,add_comm]
  exact sum_coords t
theorem overlap (t : I) (he : first t = second t) : t = 0 ∨ t = 1 := by
  have h : high t = low t :=
    congrFun ((read_first t).symm.trans ((congrArg (fun z => unpack (rimMap z)) he).trans
      (read_second t))) 0
  have ht := sum_coords t
  rcases extreme t with he | he
  · right
    rw [← h,he,Set.Icc.coe_one] at ht
    apply Subtype.ext
    rw [Set.Icc.coe_one]
    linarith
  · left
    rw [h,he,Set.Icc.coe_zero] at ht
    apply Subtype.ext
    rw [Set.Icc.coe_zero]
    linarith
def arcs : C(I ⊕ I,S) :=
  ⟨Sum.elim first second, continuous_sum_dom.mpr ⟨first.continuous,second.continuous⟩⟩
theorem arcs_quotient : IsQuotientMap arcs := by
  apply IsQuotientMap.of_surjective_continuous _ arcs.continuous
  intro z
  let q := unpack (rimMap z)
  have he : pack (pair (q 0) (q 1)) = rimMap z := by
    rw [pair_surj]
    exact pack_unpack _
  have hx : (q 0 = 1 ∨ q 1 = 0) ∨ (q 1 = 1 ∨ q 0 = 0) := by
    obtain ⟨i,hi⟩ := unpack_rim (x := rimMap z) z.property
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hi.elim (fun h => .inr (.inr h)) (fun h => .inl (.inl h))
    · exact hi.elim (fun h => .inl (.inr h)) (fun h => .inr (.inl h))
  rcases hx with h|h
  · obtain ⟨t,hu,hv⟩ := param _ _ h
    refine ⟨Sum.inl t,Subtype.ext ?_⟩
    change (pack (pair (high t) (low t))).val = _
    rw [hu,hv,he]
    rfl
  · obtain ⟨t,hu,hv⟩ := param _ _ h
    refine ⟨Sum.inr t,Subtype.ext ?_⟩
    change (pack (pair (low t) (high t))).val = _
    rw [hu,hv,he]
    rfl
theorem glue {Y : Type*} [TopologicalSpace Y] (u v : C(I,Y))
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    ∃ g : C(S,Y), (∀ t, g (first t) = u t) ∧ (∀ t, g (second t) = v t) := by
  let data : C(I ⊕ I,Y) :=
    ⟨Sum.elim u v,continuous_sum_dom.mpr ⟨u.continuous,v.continuous⟩⟩
  have cross (s t : I) (h : first s = second t) : u s = v t := by
    have hh := congrArg time h
    rw [time_first,time_second] at hh
    have he : s = t := Subtype.ext (by linarith)
    subst t
    rcases overlap s h with rfl|rfl
    · exact h0
    · exact h1
  have fact : Function.FactorsThrough data arcs := by
    rintro (s | s) (t | t) h
    · have hh := congrArg time (show first s = first t from h)
      rw [time_first,time_first] at hh
      exact congrArg u (Subtype.ext (by linarith))
    · exact cross s t h
    · exact (cross t s h.symm).symm
    · have hh := congrArg time (show second s = second t from h)
      rw [time_second,time_second] at hh
      exact congrArg v (Subtype.ext (by linarith))
  exact ⟨arcs_quotient.lift data fact,
    fun t => DFunLike.congr_fun (arcs_quotient.lift_comp data fact) (.inl t),
    fun t => DFunLike.congr_fun (arcs_quotient.lift_comp data fact) (.inr t)⟩
end WhiteheadDirect.Period
end
noncomputable section
open scoped unitInterval
namespace WhiteheadDirect
structure RimGrid (n : ℕ) where
  next : Equiv.Perm (Fin n)
  apart : ∀ i, next i ≠ i
  apart2 : ∀ i, next (next i) ≠ i
  arc : Fin n → C(I, Period.S)
  joins : ∀ i, arc i 1 = arc (next i) 0
  onto : ∀ x, ∃ i t, arc i t = x
  unique : ∀ i j s t, arc i s = arc j t →
    (i = j ∧ s = t) ∨ (next i = j ∧ s = 1 ∧ t = 0) ∨ (next j = i ∧ t = 1 ∧ s = 0)
end WhiteheadDirect
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect.RimGrid
open Period
theorem middle (t : I) (h : 2 * (t : ℝ) = 1) :
    first (high t) = second (unitInterval.symm (low t)) := by
  have a : high t = 1 := Subtype.ext (by simp [high,h])
  have b : low t = 0 := Subtype.ext (by simp [low,h])
  rw [a,b,unitInterval.symm_zero,first_one]
def clock : C(I,S) where
  toFun t := if 2 * (t : ℝ) ≤ 1 then first (high t) else second (unitInterval.symm (low t))
  continuous_toFun := Continuous.if_le (first.continuous.comp continuous_high)
    (second.continuous.comp (unitInterval.continuous_symm.comp continuous_low))
    (continuous_const.mul continuous_subtype_val) continuous_const middle
private theorem left (t a : I) (h : 2 * (t : ℝ) = (a : ℝ)) : clock t = first a := by
  have le : 2 * (t : ℝ) ≤ 1 := h.le.trans a.property.2
  have e : high t = a := Subtype.ext ((min_eq_right le).trans h)
  simp only [clock,ContinuousMap.coe_mk,if_pos le,e]
private theorem right (t b : I) (h : 2 - 2 * (t : ℝ) = (b : ℝ)) : clock t = second b := by
  have le : 1 ≤ 2 * (t : ℝ) := by linarith [b.property.2]
  have e : unitInterval.symm (low t) = b := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change 1 - max 0 (2 * (t : ℝ) - 1) = _
    rw [max_eq_right (sub_nonneg.mpr le)]
    linarith
  simp only [clock,ContinuousMap.coe_mk]
  split
  · next ht => rw [middle t (le_antisymm ht le),e]
  · rw [e]
theorem clock_join : clock 1 = clock 0 := by
  rw [left 0 0 (by norm_num),right 1 0 (by norm_num),first_zero]
theorem clock_onto : Function.Surjective clock := by
  intro z
  obtain ⟨a|a,rfl⟩ := arcs_quotient.surjective z
  · let t : I := ⟨(a : ℝ) / 2,by constructor <;> linarith [a.2.1,a.2.2]⟩
    exact ⟨t,left t a (by dsimp [t]; ring)⟩
  · let t : I := ⟨1 - (a : ℝ) / 2,by constructor <;> linarith [a.2.1,a.2.2]⟩
    exact ⟨t,right t a (by dsimp [t]; ring)⟩
private theorem pieces (t : I) :
    (∃ a : I, clock t = first a ∧ 2 * (t : ℝ) = (a : ℝ)) ∨
    (∃ b : I, clock t = second b ∧ 2 - 2 * (t : ℝ) = (b : ℝ)) := by
  rcases le_total (2 * (t : ℝ)) 1 with h|h
  · exact .inl ⟨⟨_,by linarith [t.2.1],h⟩,left _ _ rfl,rfl⟩
  · let b : I := ⟨2 - 2 * (t : ℝ),by constructor <;> linarith [t.2.2]⟩
    exact .inr ⟨b,right t b rfl,rfl⟩
private theorem cross {s t a b : I} (hs : 2 * (s : ℝ) = (a : ℝ))
    (ht : 2 - 2 * (t : ℝ) = (b : ℝ)) (eq : first a = second b) :
    s = t ∨ (s = 0 ∧ t = 1) := by
  have he := congrArg time eq
  rw [time_first,time_second] at he
  obtain rfl : a = b := Subtype.ext (by linarith)
  rcases overlap a eq with rfl|rfl
  · simp only [Set.Icc.coe_zero] at hs ht
    right
    constructor <;> apply Subtype.ext <;> simp only [Set.Icc.coe_zero,Set.Icc.coe_one] <;> linarith
  · simp only [Set.Icc.coe_one] at hs ht
    exact .inl (Subtype.ext (by linarith))
theorem clock_unique {s t : I} (e : clock s = clock t) :
    s = t ∨ (s = 1 ∧ t = 0) ∨ (t = 1 ∧ s = 0) := by
  rcases pieces s with ⟨a,ea,ha⟩|⟨a,ea,ha⟩ <;>
    rcases pieces t with ⟨b,eb,hb⟩|⟨b,eb,hb⟩ <;> rw [ea,eb] at e
  · have h := congrArg time e
    rw [time_first,time_first] at h
    exact .inl (Subtype.ext (by linarith))
  · exact (cross ha hb e).imp_right fun h => .inr h.symm
  · exact (cross hb ha e.symm).imp Eq.symm fun h => .inl h.symm
  · have h := congrArg time e
    rw [time_second,time_second] at h
    exact .inl (Subtype.ext (by linarith))
end WhiteheadDirect.RimGrid
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect.RimGrid
open Period
variable {n : ℕ}
private theorem rotate (i : Fin n) :
    (finRotate n i).val = i.val + 1 ∨ (i.val + 1 = n ∧ (finRotate n i).val = 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [finRotate_apply,Fin.val_add_one]
    split
    · next e => rw [e,Fin.val_last]; exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
private theorem next_of_succ {i j : Fin n} (e : i.val + 1 = j.val) :
    finRotate n i = j := by
  have := rotate i
  apply Fin.ext
  omega
private theorem next_of_last {i j : Fin n} (e : i.val + 1 = n) (z : j.val = 0) :
    finRotate n i = j := by
  have := rotate i
  apply Fin.ext
  omega
def mark (i : Fin n) : C(I,I) where
  toFun t := ⟨((i.val : ℝ) + (t : ℝ)) / n,by
    have pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have bound : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨by have := t.2.1; positivity,(div_le_iff₀ pos).mpr (by linarith [t.2.2])⟩⟩
  continuous_toFun := by fun_prop
theorem mark_mul (i : Fin n) (t : I) :
    (mark i t : ℝ) * n = (i.val : ℝ) + (t : ℝ) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact div_mul_cancel₀ _ pos.ne'
private theorem mark_eq (i : Fin n) (s t : I) :
    mark i s = t ↔ (i.val : ℝ) + (s : ℝ) = (t : ℝ) * n := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [← mark_mul,mul_left_inj' pos.ne',Subtype.ext_iff]
theorem join (i : Fin n) :
    clock (mark i 1) = clock (mark (finRotate n i) 0) := by
  rcases rotate i with e|⟨e,z⟩
  · apply congrArg clock
    rw [mark_eq,mark_mul,e]
    simp
  · have a : mark i 1 = 1 := by
      rw [mark_eq,Set.Icc.coe_one,one_mul]
      exact_mod_cast e
    have b : mark (finRotate n i) 0 = 0 := by rw [mark_eq,z]; simp
    rw [a,b,clock_join]
private theorem end_unique {i j : Fin n} {s t : I}
    (hi : mark i s = 1) (hj : mark j t = 0) :
    finRotate n i = j ∧ s = 1 ∧ t = 0 := by
  rw [mark_eq,Set.Icc.coe_one,one_mul] at hi
  rw [mark_eq,Set.Icc.coe_zero,zero_mul] at hj
  have bound : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h₁ : i.val + 1 = n := by
    exact_mod_cast (show (i.val : ℝ) + 1 = n by linarith [s.2.2])
  have h₀ : j.val = 0 := by
    exact_mod_cast (show (j.val : ℝ) = 0 by linarith [t.2.1,Nat.cast_nonneg (α := ℝ) j.val])
  refine ⟨next_of_last h₁ h₀,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Set.Icc.coe_one]
    linarith [s.2.2]
  · rw [h₀,Nat.cast_zero,zero_add] at hj
    exact hj
private theorem adj {i j : Fin n} {s t : I} (ij : i.val < j.val)
    (e : (i.val : ℝ) + (s : ℝ) = (j.val : ℝ) + (t : ℝ)) :
    finRotate n i = j ∧ s = 1 ∧ t = 0 := by
  have bound : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast ij
  have h : (i.val : ℝ) + 1 = j.val := by linarith [s.2.2,t.2.1]
  refine ⟨next_of_succ (by exact_mod_cast h),Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Set.Icc.coe_one]
    linarith [s.2.2,t.2.1]
  · rw [Set.Icc.coe_zero]
    linarith [s.2.2,t.2.1]
theorem arc_unique (i j : Fin n) (s t : I)
    (e : clock (mark i s) = clock (mark j t)) :
    (i = j ∧ s = t) ∨ (finRotate n i = j ∧ s = 1 ∧ t = 0) ∨
      (finRotate n j = i ∧ t = 1 ∧ s = 0) := by
  rcases clock_unique e with eq|⟨h₁,h₀⟩|⟨h₁,h₀⟩
  · rw [mark_eq,mark_mul] at eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact .inr (.inl (adj h eq))
    · obtain rfl := Fin.ext h
      exact .inl ⟨rfl,Subtype.ext (add_left_cancel eq)⟩
    · exact .inr (.inr (adj h eq.symm))
  · exact .inr (.inl (end_unique h₁ h₀))
  · exact .inr (.inr (end_unique h₁ h₀))
theorem arc_onto (hn : 3 ≤ n) (z : S) :
    ∃ (i : Fin n) (s : I), clock (mark i s) = z := by
  obtain ⟨t,rfl⟩ := clock_onto z
  by_cases ht : t = 1
  · let i : Fin n := ⟨0,by omega⟩
    have e : mark i 0 = 0 := by simp [mark_eq,i]
    exact ⟨i,0,by rw [e,ht,clock_join]⟩
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := (t : ℝ) * n
  have nn : 0 ≤ r := mul_nonneg t.2.1 pos.le
  have small : r < n := mul_lt_of_lt_one_left pos (unitInterval.lt_one_iff_ne_one.mpr ht)
  let i : Fin n := ⟨⌊r⌋₊,(Nat.floor_lt nn).mpr small⟩
  let s : I := ⟨r - ⌊r⌋₊,sub_nonneg.mpr (Nat.floor_le nn),
    by linarith [Nat.lt_floor_add_one r]⟩
  refine ⟨i,s,congrArg clock ((mark_eq _ _ _).mpr ?_)⟩
  exact add_sub_cancel _ _
def uniform (hn : 3 ≤ n) : RimGrid n where
  next := finRotate n
  apart i h := by have := rotate i; omega
  apart2 i h := by have := rotate i; have := rotate (finRotate n i); omega
  arc i := clock.comp (mark i)
  joins := join
  onto := arc_onto hn
  unique := arc_unique
theorem mark_close (i : Fin n) (s t : I) {δ : ℝ} (h : 1 < (n : ℝ) * δ) :
    dist (mark i s) (mark i t) < δ := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> apply (mul_lt_mul_iff_left₀ pos).mp <;>
    linarith [mark_mul i s,mark_mul i t,s.2.1,s.2.2,t.2.1,t.2.2]
end WhiteheadDirect.RimGrid
end
noncomputable section
open Set Metric Topology
open scoped unitInterval
namespace WhiteheadDirect
theorem rimGrid {J : Type*} (U : J → Set Period.S) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (g : RimGrid n) (p : Fin n → J),
      ∀ i t, g.arc i t ∈ U (p i) ∩ U (p (g.next i)) := by
  have cover : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (cov x)
  obtain ⟨ε,hε,small⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cover
  obtain ⟨δ,hδ,uniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous RimGrid.clock.continuous) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2 : ℝ) (1 / δ))
  have large : 3 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn)
  have size := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hn)
  let g := RimGrid.uniform large
  choose p hp using fun i => small (g.arc i 0) (mem_univ _)
  have close (i : Fin n) (s t : I) : dist (g.arc i s) (g.arc i t) < ε :=
    uniform (RimGrid.mark_close i s t size)
  refine ⟨n,g,p,fun i t => ⟨hp i (close i t 0),hp (g.next i) ?_⟩⟩
  rw [← g.joins i]
  exact close i t 1
end WhiteheadDirect
end
noncomputable section
open Set Topology
open scoped Classical
namespace WhiteheadDirect.Tile
variable {K L X : Type*} [TopologicalSpace X]
def wt (a : K) (s : ℝ) (i : K) := if i = a then s else 0
@[simp] theorem wt_zero (a : K) : wt a 0 = 0 := by ext; simp [wt]
@[simp] theorem at_wt (a : K) (s : ℝ) : wt a s a = s := by simp [wt]
theorem off {a b : K} (h : a ≠ b) (s : ℝ) : wt b s a = 0 := if_neg h
theorem add (a : K) (s t : ℝ) : wt a s + wt a t = wt a (s + t) := by
  ext i
  by_cases h : i = a <;> simp [wt,h]
theorem continuous_wt (a : K) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => wt a (f x)) := by
  refine continuous_pi fun i => ?_
  unfold wt
  split
  · exact hf
  · exact continuous_const
theorem mem {M : Simplices K L} {l : L} {a b c : K} {s t u : ℝ}
    (ha : a ∈ M.face l) (hb : b ∈ M.face l) (hc : c ∈ M.face l)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (one : s+t+u = 1) :
    wt a s + wt b t + wt c u ∈ M.simplex l := by
  refine ⟨fun i => ?_,?_,?_⟩
  · exact add_nonneg (add_nonneg (ite_nonneg hs le_rfl) (ite_nonneg ht le_rfl))
      (ite_nonneg hu le_rfl)
  · simpa [wt,Finset.sum_add_distrib,ha,hb,hc] using one
  · intro i hi
    have ea : i ≠ a := fun e => hi (e.symm ▸ ha)
    have eb : i ≠ b := fun e => hi (e.symm ▸ hb)
    have ec : i ≠ c := fun e => hi (e.symm ▸ hc)
    simp [wt,ea,eb,ec]
theorem cover {M : Simplices K L} {l : L} {a b c : K}
    (eq : M.face l = {a,b,c}) (ac : a ≠ c) (bc : b ≠ c) (y : M.simplex l) :
    ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s+t+u = 1 ∧ y.val = wt a s + wt b t + wt c u := by
  obtain ⟨nn,one,zero⟩ := y.property
  rw [eq] at one zero
  by_cases ab : a = b
  · subst b
    refine ⟨y.val a,0,y.val c,nn _,le_rfl,nn _,?_,?_⟩
    · simpa [Finset.sum_insert,ac] using one
    · ext i
      by_cases ha : i = a
      · subst i
        simp [wt,ac]
      by_cases hc : i = c
      · subst i
        simp [wt,ac.symm]
      simp [zero i (by simp [ha,hc]),wt,ha,hc]
  refine ⟨y.val a,y.val b,y.val c,nn _,nn _,nn _,?_,?_⟩
  · simpa [Finset.sum_insert,ab,ac,bc,add_assoc] using one
  · ext i
    by_cases ha : i = a
    · subst i
      simp [wt,ab,ac]
    by_cases hb : i = b
    · subst i
      simp [wt,Ne.symm ab,bc]
    by_cases hc : i = c
    · subst i
      simp [wt,ac.symm,bc.symm]
    simp [zero i (by simp [ha,hb,hc]),wt,ha,hb,hc]
theorem continuous_tile {M : Simplices K L} (l : L) (f : X → M.Space)
    (hf : Continuous fun x => (f x).val) (hc : ∀ x, (f x).val ∈ M.simplex l) :
    Continuous f :=
  (M.continuous_chart l).comp (hf.subtype_mk hc)
end WhiteheadDirect.Tile
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
structure CapPlan (D : Simplices K L) (F : Type u) where
  n : F → ℕ
  grid : ∀ j, RimGrid (n j)
  p : ∀ j, Fin (n j) → K
  edge : ∀ j i, ∃ l, p j i ∈ D.face l ∧ p j ((grid j).next i) ∈ D.face l
namespace CapPlan
variable (P : CapPlan D F)
abbrev Keys := Σ j : F, Fin (P.n j)
abbrev Vertex := K ⊕ (F ⊕ P.Keys)
abbrev Tiles := L ⊕ (P.Keys × Fin 3)
def old (i : K) : P.Vertex := .inl i
def center (j : F) : P.Vertex := .inr (.inl j)
def ring (j : F) (i : Fin (P.n j)) : P.Vertex := .inr (.inr ⟨j,i⟩)
def oldEmb : K ↪ P.Vertex := ⟨P.old,Sum.inl_injective⟩
def tile (j : F) (i : Fin (P.n j)) : Fin 3 → Finset P.Vertex
  | 0 => {P.center j,P.ring j i,P.ring j ((P.grid j).next i)}
  | 1 => {P.old (P.p j i),P.ring j i,P.ring j ((P.grid j).next i)}
  | 2 => {P.old (P.p j i),P.old (P.p j ((P.grid j).next i)),P.ring j ((P.grid j).next i)}
def shape : Simplices P.Vertex P.Tiles where
  face := Sum.elim (fun l => (D.face l).map P.oldEmb) (fun t => P.tile t.1.1 t.1.2 t.2)
  small := by
    rintro (l|⟨⟨j,i⟩,s⟩)
    · simpa only [Sum.elim_inl,Finset.card_map] using D.small l
    have le (a b c : P.Vertex) : ({a,b,c} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    fin_cases s <;> apply le
  cover := by
    rintro (i|j|⟨j,i⟩)
    · obtain ⟨l,h⟩ := D.cover i
      exact ⟨.inl l,Finset.mem_map.mpr ⟨i,h,rfl⟩⟩
    · let y : Period.S := ⟨1,by simp [Period.S]⟩
      obtain ⟨i,_,_⟩ := (P.grid j).onto y
      exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_self _ _⟩
    · exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
def base : D.Inclusion P.shape where
  vertex := P.old
  inj := P.oldEmb.injective
  faces l := ⟨.inl l,fun i hi => Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩
@[simp] theorem center_ne_ring (j k : F) (i : Fin (P.n k)) : P.center j ≠ P.ring k i :=
  fun h => by cases h
@[simp] theorem ring_inj (j : F) (i k : Fin (P.n j)) : P.ring j i = P.ring j k ↔ i = k := by
  simp [ring]
end CapPlan
end WhiteheadDirect
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
namespace WhiteheadDirect.RimGrid
variable {n : ℕ} (g : RimGrid n) {Y : Type*} [TopologicalSpace Y]
def q : C((Σ _ : Fin n, I), Period.S) :=
  ⟨fun z => g.arc z.1 z.2,continuous_sigma_iff.mpr fun i => (g.arc i).continuous⟩
theorem surj : IsQuotientMap ⇑g.q := by
  apply IsQuotientMap.of_surjective_continuous _ g.q.continuous
  intro z
  obtain ⟨i,t,h⟩ := g.onto z
  exact ⟨⟨i,t⟩,h⟩
theorem glue (f : Fin n → C(I,Y)) (join : ∀ i, f i 1 = f (g.next i) 0) :
    ∃ r : C(Period.S,Y), ∀ i t, r (g.arc i t) = f i t := by
  let F : C((Σ _ : Fin n, I),Y) :=
    ⟨fun z => f z.1 z.2,continuous_sigma_iff.mpr fun i => (f i).continuous⟩
  have fact : Function.FactorsThrough F g.q := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    rcases g.unique i j s t h with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rfl
    · exact join i
    · exact (join j).symm
  exact ⟨g.surj.lift F fact,fun i t =>
    DFunLike.congr_fun (g.surj.lift_comp F fact) ⟨i,t⟩⟩
theorem glueInterval (f : Fin n → C(I × I,Y))
    (join : ∀ i t, f i (1,t) = f (g.next i) (0,t)) :
    ∃ r : C(I × Period.S,Y), ∀ i s t, r (t,g.arc i s) = f i (s,t) := by
  obtain ⟨r,h⟩ := g.glue (fun i => (f i).curry) (fun i => ContinuousMap.ext (join i))
  refine ⟨⟨fun z => r z.2 z.1,continuous_eval.comp
    ((r.continuous.comp continuous_snd).prodMk continuous_fst)⟩,?_⟩
  exact fun i s t => DFunLike.congr_fun (h i s) t
end WhiteheadDirect.RimGrid
end
noncomputable section
open Set Topology
open scoped unitInterval
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapSlide
private def line (a b : K) (s : I) : K → ℝ :=
  Tile.wt a (1 - (s : ℝ)) + Tile.wt b (s : ℝ)
private theorem segment (a b : K) (s t : I) (y : ↥(D.star a ∩ D.star b))
    (l : L) (hy : y.val.val ∈ D.simplex l) :
    Nerve.blend t (line a b s) y.val.val ∈ D.simplex l := by
  have ha : a ∈ D.face l := by_contra fun hn => ne_of_gt y.property.1 (hy.2.2 _ hn)
  have hb : b ∈ D.face l := by_contra fun hn => ne_of_gt y.property.2 (hy.2.2 _ hn)
  have he : line a b s ∈ D.simplex l := by
    simpa only [line,Tile.wt_zero,add_zero] using Tile.mem ha hb ha
      (sub_nonneg.mpr s.2.2) s.2.1 (le_refl (0 : ℝ)) (by ring)
  exact D.convex l he hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
private def slide (D : Simplices K L) (a b : K) :
    C((I × I) × ↥(D.star a ∩ D.star b),D.Space) := by
  let S := D.star a ∩ D.star b
  let f (z : (I × I) × S) : D.Space :=
    ⟨Nerve.blend z.1.2 (line a b z.1.1) z.2.val.val,by
      obtain ⟨l,hl⟩ := z.2.val.property
      exact ⟨l,segment a b _ _ _ l hl⟩⟩
  refine ⟨f,?_⟩
  apply (D.restrictQuotient S ((D.opened a).inter (D.opened b))).continuous_lift_prod_right
  let e : (Σ l, ↥(D.chart l ⁻¹' S) × (I × I)) ≃ₜ
      (I × I) × (Σ l, ↥(D.chart l ⁻¹' S)) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro l
  let g (z : ↥(D.chart l ⁻¹' S) × (I × I)) := f (z.2,D.restrictChart S l z.1)
  apply Tile.continuous_tile l g
  · have hs : Continuous (fun z : ↥(D.chart l ⁻¹' S) × (I × I) => (z.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact Nerve.blend_continuous (continuous_snd.comp continuous_snd)
      ((Tile.continuous_wt a (continuous_const.sub hs)).add (Tile.continuous_wt b hs))
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  · exact fun z => segment a b z.2.1 z.2.2 (D.restrictChart S l z.1) l z.1.val.property
private theorem path (r : C(Period.S,D.Space)) {n : ℕ} (g : RimGrid n) (p : Fin n → K)
    (sub : ∀ i s, r (g.arc i s) ∈ D.star (p i) ∩ D.star (p (g.next i))) :
    ∃ (s : C(Period.S,D.Space)) (H : s.Homotopy r),
      (∀ i t, (s (g.arc i t)).val = Tile.wt (p i) (1 - (t : ℝ)) +
        Tile.wt (p (g.next i)) (t : ℝ)) ∧
      ∀ t z k, H (t,z) ∈ D.star k → r z ∈ D.star k := by
  let f (i : Fin n) : C(I × I,D.Space) :=
    (slide D (p i) (p (g.next i))).comp
      ⟨fun z => (z,⟨r (g.arc i z.1),sub i z.1⟩),continuous_id.prodMk
        ((r.continuous.comp ((g.arc i).continuous.comp continuous_fst)).subtype_mk _)⟩
  have formula (i : Fin n) (s t : I) :
      (f i (s,t)).val = Nerve.blend t (line (p i) (p (g.next i)) s) (r (g.arc i s)).val := rfl
  have join (i : Fin n) (t : I) : f i (1,t) = f (g.next i) (0,t) := by
    apply Simplices.Space.ext
    simp [formula,line,g.joins]
  obtain ⟨G,eq⟩ := g.glueInterval f join
  let s : C(Period.S,D.Space) := ⟨fun z => G (0,z),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have last (z : Period.S) : G (1,z) = r z := by
    obtain ⟨i,u,rfl⟩ := g.onto z
    apply Simplices.Space.ext
    rw [eq,formula]
    funext k
    simp [Nerve.blend]
  refine ⟨s,⟨G,fun _ => rfl,last⟩,?_,?_⟩
  · intro i t
    change (G (0,g.arc i t)).val = _
    rw [eq,formula]
    funext k
    simp [Nerve.blend,line]
  · intro t z k hz
    obtain ⟨i,u,rfl⟩ := g.onto z
    change 0 < (G (t,g.arc i u)).val k at hz
    rw [eq,formula] at hz
    by_contra hn
    have ha : k ≠ p i := fun e => hn (e.symm ▸ (sub i u).1)
    have hb : k ≠ p (g.next i) := fun e => hn (e.symm ▸ (sub i u).2)
    obtain ⟨l,hl⟩ := (r (g.arc i u)).property
    have zero : (r (g.arc i u)).val k = 0 := le_antisymm (not_lt.mp hn) (hl.1 k)
    simp [Nerve.blend,line,Tile.wt,ha,hb,zero] at hz
end CapSlide
theorem capSlide (r : F → C(Period.S,D.Space)) :
    ∃ (P : CapPlan D F) (s : F → C(Period.S,D.Space)) (H : ∀ j, (s j).Homotopy (r j)),
      (∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ)) ∧
      ∀ j t z k, H j (t,z) ∈ D.star k → r j z ∈ D.star k := by
  choose n g p sub using fun j => rimGrid (fun k => r j ⁻¹' D.star k)
    (fun k => (D.opened k).preimage (r j).continuous) (fun z => D.covered (r j z))
  have edge (j : F) (i : Fin (n j)) :
      ∃ l, p j i ∈ D.face l ∧ p j ((g j).next i) ∈ D.face l := by
    obtain ⟨l,h⟩ := D.support (r j ((g j).arc i 0))
    exact ⟨l,h _ (sub j i 0).1,h _ (sub j i 0).2⟩
  choose s H eq hs using fun j => CapSlide.path (r j) (g j) (p j) (sub j)
  exact ⟨⟨n,g,p,edge⟩,s,H,eq,hs⟩
end WhiteheadDirect
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
theorem diff : (P.ring j i) ≠ (P.ring j ((RimGrid.next (P.grid j)) i)) := by
  rw [ne_eq,P.ring_inj]
  exact ((P.grid j).apart i).symm
def core (r s : I) : P.shape.Space where
  val := wt (P.center j) (1-r) + wt (P.ring j i) ((r : ℝ)*(1-s)) + wt (P.ring j ((RimGrid.next (P.grid j)) i)) ((r : ℝ)*s)
  property := by
    refine ⟨.inr (⟨j,i⟩,0),Tile.mem (a := (P.center j)) (b := (P.ring j i)) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
      ?_ ?_ ?_ (sub_nonneg.mpr r.2.2) (mul_nonneg r.2.1 (sub_nonneg.mpr s.2.2))
      (mul_nonneg r.2.1 s.2.1) (by ring)⟩ <;> simp [shape,tile]
theorem continuous_core : Continuous fun z : I × I => P.core j i z.1 z.2 := by
  apply Tile.continuous_tile (.inr (⟨j,i⟩,0))
  · exact ((continuous_wt _ (by fun_prop)).add (continuous_wt _ (by fun_prop))).add
      (continuous_wt _ (by fun_prop))
  · intro z
    obtain ⟨r,s⟩ := z
    exact Tile.mem (a := (P.center j)) (b := (P.ring j i)) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
      (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile])
      (sub_nonneg.mpr r.2.2) (mul_nonneg r.2.1 (sub_nonneg.mpr s.2.2))
      (mul_nonneg r.2.1 s.2.1) (by ring)
theorem core_zero (s : I) : (P.core j i 0 s).val = wt (P.center j) 1 := by simp [core]
theorem core_one (s : I) : (P.core j i 1 s).val = wt (P.ring j i) (1-s) + wt (P.ring j ((RimGrid.next (P.grid j)) i)) s := by simp [core]
theorem core_join (r : I) : P.core j i r 1 = P.core j ((RimGrid.next (P.grid j)) i) r 0 := by
  apply Simplices.Space.ext
  simp [core]
theorem core_onto (y : P.shape.simplex (.inr (⟨j,i⟩,0))) :
    ∃ r s, (P.core j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := (P.center j)) (b := (P.ring j i)) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
    (by ext; simp [shape,tile]) (P.center_ne_ring j j _) (P.diff j i) y
  let r : I := ⟨b+c,add_nonneg hb hc,by linarith⟩
  have ex : ∃ s : I, (b+c) * (s : ℝ) = c := by
    rcases (add_nonneg hb hc).eq_or_lt with h|h
    · exact ⟨0,by rw [← h,zero_mul]; linarith⟩
    · exact ⟨⟨c/(b+c),div_nonneg hc h.le,(div_le_iff₀ h).mpr (by linarith)⟩,
        mul_div_cancel₀ _ h.ne'⟩
  obtain ⟨s,hs⟩ := ex
  exact ⟨r,s,by
    simp only [core,r,eq,hs,show 1-(b+c)=a by linarith,
      show (b+c)*(1-(s : ℝ))=b by linarith]⟩
end CapPlan
end WhiteheadDirect
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
def v (r s : I) := if (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i))) then (1 - (r : ℝ))*s else min (s : ℝ) (1-r)
def bandVal (r s : I) :=
  let v := P.v j i r s
  wt (P.old (P.p j i)) ((r : ℝ) - (s-v)) + wt (P.old (P.p j ((RimGrid.next (P.grid j)) i))) ((s : ℝ)-v) +
    wt (P.ring j i) (1-(r : ℝ)-v) + wt (P.ring j ((RimGrid.next (P.grid j)) i)) v
theorem bounds (r s : I) : 0 ≤ P.v j i r s ∧ P.v j i r s ≤ (s : ℝ) ∧
    P.v j i r s ≤ 1 - (r : ℝ) ∧ (s : ℝ) - P.v j i r s ≤ r := by
  unfold v
  have a := sub_nonneg.mpr r.2.2
  split
  · exact ⟨mul_nonneg a s.2.1,mul_le_of_le_one_left s.2.1 (sub_le_self _ r.2.1),
      mul_le_of_le_one_right a s.2.2,by nlinarith [r.2.1,s.2.2]⟩
  · refine ⟨le_min s.2.1 a,min_le_left _ _,min_le_right _ _,?_⟩
    rcases le_total (s : ℝ) (1 - (r : ℝ)) with h|h
    · rw [min_eq_left h,sub_self]; exact r.2.1
    rw [min_eq_right h]; linarith [s.2.2]
theorem band_first (r s : I) (h : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i))) ∨ (s : ℝ) ≤ 1 - (r : ℝ)) :
    P.bandVal j i r s ∈ P.shape.simplex (.inr (⟨j,i⟩,1)) := by
  have low : wt (P.old (P.p j i)) ((r : ℝ) - (s-P.v j i r s)) + wt (P.old (P.p j ((RimGrid.next (P.grid j)) i))) ((s : ℝ)-P.v j i r s) = wt (P.old (P.p j i)) r := by
    by_cases he : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i)))
    · rw [he,Tile.add,sub_add_cancel]
    · have eq : P.v j i r s = s := by rw [v,if_neg he,min_eq_left (h.resolve_left he)]
      rw [eq,sub_self,sub_zero,wt_zero,add_zero]
  unfold bandVal
  dsimp only
  rw [low]
  exact Tile.mem (a := (P.old (P.p j i))) (b := (P.ring j i)) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
    (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile]) r.2.1
    (sub_nonneg.mpr (P.bounds j i r s).2.2.1) (P.bounds j i r s).1 (by ring)
theorem band_second (r s : I) (h : (P.old (P.p j i)) ≠ (P.old (P.p j ((RimGrid.next (P.grid j)) i))) ∧ 1 - (r : ℝ) ≤ (s : ℝ)) :
    P.bandVal j i r s ∈ P.shape.simplex (.inr (⟨j,i⟩,2)) := by
  have eq : P.v j i r s = 1 - (r : ℝ) := by rw [v,if_neg h.1,min_eq_right h.2]
  unfold bandVal
  dsimp only
  rw [eq,sub_self,wt_zero,add_zero]
  exact Tile.mem (a := (P.old (P.p j i))) (b := (P.old (P.p j ((RimGrid.next (P.grid j)) i)))) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
    (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile])
    (by linarith [s.2.2]) (sub_nonneg.mpr h.2) (sub_nonneg.mpr r.2.2) (by ring)
def band (r s : I) : P.shape.Space where
  val := P.bandVal j i r s
  property := by
    by_cases h : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i))) ∨ (s : ℝ) ≤ 1 - (r : ℝ)
    · exact ⟨_,P.band_first j i r s h⟩
    push Not at h
    exact ⟨_,P.band_second j i r s ⟨h.1,h.2.le⟩⟩
theorem continuous_band : Continuous fun z : I × I => P.band j i z.1 z.2 := by
  let f (z : I × I) := P.band j i z.1 z.2
  have hv : Continuous fun z : I × I => P.v j i z.1 z.2 := by
    unfold v
    split <;> fun_prop
  have hc : Continuous fun z => (f z).val := by
    dsimp only [f,band,bandVal]
    exact (((continuous_wt _ (by fun_prop)).add (continuous_wt _ (by fun_prop))).add
      (continuous_wt _ (by fun_prop))).add (continuous_wt _ hv)
  by_cases e : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i)))
  · exact Tile.continuous_tile _ f hc (fun z => P.band_first j i z.1 z.2 (.inl e))
  let S := {z : I × I | (z.2 : ℝ) ≤ 1 - z.1}
  let T := {z : I × I | 1 - (z.1 : ℝ) ≤ z.2}
  have cs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have ct : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have cover : S ∪ T = univ := eq_univ_of_forall (fun z => le_total (z.2 : ℝ) (1 - (z.1 : ℝ)))
  rw [← continuousOn_univ,← cover]
  apply ContinuousOn.union_of_isClosed _ _ cs ct
  · exact continuousOn_iff_continuous_domRestrict.mpr (Tile.continuous_tile _ _
      (hc.comp continuous_subtype_val) (fun z : S => P.band_first j i _ _ (.inr z.2)))
  · exact continuousOn_iff_continuous_domRestrict.mpr (Tile.continuous_tile _ _
      (hc.comp continuous_subtype_val) (fun z : T => P.band_second j i _ _ ⟨e,z.2⟩))
end CapPlan
end WhiteheadDirect
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
theorem band_zero (s : I) : P.band j i 0 s = P.core j i 1 s := by
  have eq : P.v j i 0 s = s := by
    unfold v
    split <;> simp [min_eq_left s.2.2]
  apply Simplices.Space.ext
  rw [P.core_one]
  simp [band,bandVal,eq]
theorem band_one (s : I) : (P.band j i 1 s).val = wt (P.old (P.p j i)) (1-s) + wt (P.old (P.p j ((RimGrid.next (P.grid j)) i))) s := by
  have eq : P.v j i 1 s = 0 := by
    unfold v
    split <;> simp [min_eq_right s.2.1]
  simp [band,bandVal,eq]
theorem band_start (r : I) : (P.band j i r 0).val = wt (P.old (P.p j i)) r + wt (P.ring j i) (1-r) := by
  have eq : P.v j i r 0 = 0 := by
    unfold v
    split <;> simp [min_eq_left (sub_nonneg.mpr r.2.2)]
  simp [band,bandVal,eq]
theorem band_end (r : I) : (P.band j i r 1).val = wt (P.old (P.p j ((RimGrid.next (P.grid j)) i))) r + wt (P.ring j ((RimGrid.next (P.grid j)) i)) (1-r) := by
  have eq : P.v j i r 1 = 1 - r := by
    unfold v
    split <;> simp [min_eq_right (sub_le_self 1 r.2.1)]
  simp [band,bandVal,eq]
theorem band_join (r : I) : P.band j i r 1 = P.band j ((RimGrid.next (P.grid j)) i) r 0 := by
  apply Simplices.Space.ext
  rw [P.band_end,P.band_start]
private theorem left (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (one : a+b+c = 1) : ∃ r s, (P.band j i r s).val = wt (P.old (P.p j i)) a + wt (P.ring j i) b + wt (P.ring j ((RimGrid.next (P.grid j)) i)) c := by
  let r : I := ⟨a,ha,by linarith⟩
  have h : 1 - (r : ℝ) = b+c := by dsimp [r]; linarith
  by_cases same : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i)))
  · have ex : ∃ s : I, (b+c) * (s : ℝ) = c := by
      rcases (add_nonneg hb hc).eq_or_lt with h|h
      · exact ⟨0,by rw [← h,zero_mul]; linarith⟩
      · exact ⟨⟨c/(b+c),div_nonneg hc h.le,(div_le_iff₀ h).mpr (by linarith)⟩,
          mul_div_cancel₀ _ h.ne'⟩
    obtain ⟨s,hs⟩ := ex
    have eq : P.v j i r s = c := by rw [v,if_pos same,h,hs]
    refine ⟨r,s,?_⟩
    simp only [band,bandVal,eq,h,add_sub_cancel_right]
    rw [same,Tile.add,sub_add_cancel]
  · let s : I := ⟨c,hc,by linarith⟩
    have eq : P.v j i r s = c := by
      rw [v,if_neg same,h,min_eq_left (by dsimp [s]; linarith)]
    refine ⟨r,s,?_⟩
    simp [band,bandVal,eq,r,s,show 1-a-c=b by linarith]
theorem band_first_onto (y : P.shape.simplex (.inr (⟨j,i⟩,1))) :
    ∃ r s, (P.band j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := (P.old (P.p j i))) (b := (P.ring j i)) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
    (by ext; simp [shape,tile]) (by simp [old,ring]) (P.diff j i) y
  rw [eq]
  exact P.left j i a b c ha hb hc one
theorem band_second_onto (y : P.shape.simplex (.inr (⟨j,i⟩,2))) :
    ∃ r s, (P.band j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := (P.old (P.p j i))) (b := (P.old (P.p j ((RimGrid.next (P.grid j)) i)))) (c := (P.ring j ((RimGrid.next (P.grid j)) i)))
    (by ext; simp [shape,tile]) (by simp [old,ring]) (by simp [old,ring]) y
  rw [eq]
  by_cases same : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i)))
  · obtain ⟨r,s,h⟩ := P.left j i (a+b) 0 c (add_nonneg ha hb) le_rfl hc (by linarith)
    exact ⟨r,s,by rw [h,← same,Tile.add,wt_zero,add_zero]⟩
  let r : I := ⟨a+b,add_nonneg ha hb,by linarith⟩
  let s : I := ⟨b+c,add_nonneg hb hc,by linarith⟩
  have h : 1 - (r : ℝ) = c := by dsimp [r]; linarith
  have eq : P.v j i r s = c := by rw [v,if_neg same,h,min_eq_right (by dsimp [s]; linarith)]
  refine ⟨r,s,?_⟩
  simp [band,bandVal,eq,r,s,show 1-(a+b)=c by linarith]
end CapPlan
end WhiteheadDirect
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
theorem core_center (r s : I) (k : F) :
    (P.core j i r s).val (P.center k) = if k = j then 1 - (r : ℝ) else 0 := by
  by_cases h : k = j <;> simp [core,wt,center,ring,h]
theorem band_center (r s : I) (k : F) :
    (P.band j i r s).val (P.center k) = 0 := by
  simp [band,bandVal,wt,center,old,ring]
theorem core_old (r s : I) (k : K) :
    (P.core j i r s).val (P.old k) = 0 := by
  simp [core,wt,center,old,ring]
theorem band_right (r s : I) (h : (P.old (P.p j i)) ≠ (P.old (P.p j ((RimGrid.next (P.grid j)) i)))) :
    (P.band j i r s).val (P.old (P.p j ((RimGrid.next (P.grid j)) i))) = (s : ℝ) - P.v j i r s := by
  have he : P.p j ((RimGrid.next (P.grid j)) i) ≠ P.p j i := fun e => h (congrArg P.old e.symm)
  simp [band,bandVal,wt,old,he,ring]
theorem core_u (r s : I) :
    (P.core j i r s).val (P.ring j i) = (r : ℝ) * (1-s) := by
  simp only [core,Pi.add_apply,at_wt,off (P.diff j i),off (P.center_ne_ring j j i).symm,
    zero_add,add_zero]
theorem core_v (r s : I) :
    (P.core j i r s).val (P.ring j ((RimGrid.next (P.grid j)) i)) = (r : ℝ) * s := by
  simp only [core,Pi.add_apply,at_wt,off (P.diff j i).symm,
    off (P.center_ne_ring j j _).symm,zero_add]
theorem band_u (r s : I) :
    (P.band j i r s).val (P.ring j i) = 1 - (r : ℝ) - P.v j i r s := by
  simp only [band,bandVal,Pi.add_apply,at_wt,off (P.diff j i),add_zero]
  simp [wt,old,ring]
theorem band_v (r s : I) :
    (P.band j i r s).val (P.ring j ((RimGrid.next (P.grid j)) i)) = P.v j i r s := by
  simp only [band,bandVal,Pi.add_apply,at_wt,off (P.diff j i).symm,add_zero]
  simp [wt,old,ring]
theorem band_sum (r s : I) :
    (P.band j i r s).val (P.ring j i) + (P.band j i r s).val (P.ring j ((RimGrid.next (P.grid j)) i)) = 1 - (r : ℝ) := by
  rw [P.band_u,P.band_v,sub_add_cancel]
theorem core_sum (r s : I) :
    (P.core j i r s).val (P.ring j i) + (P.core j i r s).val (P.ring j ((RimGrid.next (P.grid j)) i)) = (r : ℝ) := by
  rw [P.core_u,P.core_v]
  ring
theorem band_v_zero (r s : I) (hr : (r : ℝ) < 1)
    (h : (P.band j i r s).val (P.ring j ((RimGrid.next (P.grid j)) i)) = 0) : s = 0 := by
  rw [P.band_v,v] at h
  apply Subtype.ext
  split at h
  · exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hr).ne'
  · rcases le_total (s : ℝ) (1-r) with l|l
    · rwa [min_eq_left l] at h
    · rw [min_eq_right l] at h
      exact ((sub_pos.mpr hr).ne' h).elim
theorem band_inj (r s t w : I) (hr : (r : ℝ) < 1)
    (eq : P.band j i r s = P.band j i t w) : r = t ∧ s = w := by
  have h := P.band_sum j i r s
  rw [eq,P.band_sum] at h
  obtain rfl : r = t := Subtype.ext (by linarith)
  have he := P.band_v j i r s
  rw [eq,P.band_v] at he
  refine ⟨rfl,Subtype.ext ?_⟩
  by_cases same : (P.old (P.p j i)) = (P.old (P.p j ((RimGrid.next (P.grid j)) i)))
  · rw [v,v,if_pos same,if_pos same] at he
    exact (mul_left_cancel₀ (sub_pos.mpr hr).ne' he).symm
  · have hh := P.band_right j i r s same
    rw [eq,P.band_right _ _ _ _ same,he] at hh
    linarith
theorem core_inj (r s t w : I) (hr : 0 < (r : ℝ))
    (eq : P.core j i r s = P.core j i t w) : r = t ∧ s = w := by
  have h := P.core_sum j i r s
  rw [eq,P.core_sum] at h
  obtain rfl : r = t := Subtype.ext h.symm
  have he := P.core_v j i r s
  rw [eq,P.core_v] at he
  exact ⟨rfl,Subtype.ext (mul_left_cancel₀ hr.ne' he.symm)⟩
end CapPlan
end WhiteheadDirect
end
noncomputable section
open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
namespace WhiteheadDirect.RimGrid
variable {n : ℕ} (g : RimGrid n)
theorem radius (i : Fin n) (r s : I) :
    ‖(r : ℝ) • (g.arc i s).val‖ = (r : ℝ) := by
  rw [norm_smul_of_nonneg r.2.1,mem_sphere_zero_iff_norm.mp (g.arc i s).property,mul_one]
def point (i : Fin n) (r s : I) : Disk 2 :=
  ⟨(r : ℝ) • (g.arc i s).val,mem_closedBall_zero_iff.mpr ((g.radius i r s).le.trans r.2.2)⟩
theorem norm (i : Fin n) (r s : I) : ‖(g.point i r s).val‖ = (r : ℝ) :=
  g.radius i r s
theorem point_one (i : Fin n) (s : I) : (g.point i 1 s).val = (g.arc i s).val :=
  one_smul ℝ _
theorem seam (i : Fin n) (r : I) : g.point i r 1 = g.point (g.next i) r 0 := by
  apply Subtype.ext
  exact congrArg (fun z : Period.S => (r : ℝ) • z.val) (g.joins i)
theorem apex (i k : Fin n) (s t : I) : g.point i 0 s = g.point k 0 t := by
  apply Subtype.ext
  simp [point]
theorem hits (z : Disk 2) : ∃ i r s, g.point i r s = z := by
  by_cases h : ‖z.val‖ = 0
  · obtain ⟨i,s,_⟩ := g.onto ⟨1,by simp [Period.S]⟩
    exact ⟨i,0,s,Subtype.ext ((zero_smul ℝ _).trans (norm_eq_zero.mp h).symm)⟩
  let r : I := ⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩
  let y : Period.S := ⟨‖z.val‖⁻¹ • z.val,by
    rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ h]⟩
  obtain ⟨i,s,hi⟩ := g.onto y
  refine ⟨i,r,s,Subtype.ext ?_⟩
  change (r : ℝ) • (g.arc i s).val = z.val
  rw [hi]
  exact smul_inv_smul₀ h _
theorem point_eq {i k : Fin n} {r s u t : I} (e : g.point i r s = g.point k u t) :
    r = u ∧ (r = 0 ∨ g.arc i s = g.arc k t) := by
  have he : r = u := Subtype.ext (by rw [← g.norm i r s,e,g.norm])
  subst u
  refine ⟨rfl,or_iff_not_imp_left.mpr fun h => ?_⟩
  have h' : (r : ℝ) ≠ 0 := fun h₀ => h (Subtype.ext h₀)
  exact Subtype.ext (smul_right_injective _ h' (congrArg Subtype.val e))
theorem continuous_point (i : Fin n) : Continuous fun z : I × I => g.point i z.1 z.2 :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp ((g.arc i).continuous.comp continuous_snd))).subtype_mk _
def sectors : C((Σ _ : Fin n, I × I),Disk 2) :=
  ⟨fun z => g.point z.1 z.2.1 z.2.2,continuous_sigma_iff.mpr g.continuous_point⟩
theorem quotient_sectors : IsQuotientMap ⇑g.sectors := by
  apply IsQuotientMap.of_surjective_continuous _ g.sectors.continuous
  intro z
  obtain ⟨i,r,s,h⟩ := g.hits z
  exact ⟨⟨i,r,s⟩,h⟩
theorem fill {Y : Type*} [TopologicalSpace Y] (d : Fin n → I → I → Y)
    (con : ∀ i, Continuous fun z : I × I => d i z.1 z.2)
    (zero : ∀ i k s t, d i 0 s = d k 0 t)
    (joins : ∀ i r, d i r 1 = d (g.next i) r 0) :
    ∃ f : C(Disk 2,Y), ∀ i r s, f (g.point i r s) = d i r s := by
  let F : C((Σ _ : Fin n, I × I),Y) :=
    ⟨fun z => d z.1 z.2.1 z.2.2,continuous_sigma_iff.mpr con⟩
  have fact : Function.FactorsThrough F g.sectors := by
    rintro ⟨i,r,s⟩ ⟨k,u,t⟩ he
    change g.point i r s = g.point k u t at he
    obtain ⟨rfl,eq⟩ := g.point_eq he
    rcases eq with rfl|e
    · exact zero i k s t
    rcases g.unique i k s t e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rfl
    · exact joins i r
    · exact (joins k r).symm
  exact ⟨g.quotient_sectors.lift F fact,fun i r s =>
    DFunLike.congr_fun (g.quotient_sectors.lift_comp F fact) ⟨i,r,s⟩⟩
end WhiteheadDirect.RimGrid
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
def inn (r : I) : I := ⟨(r : ℝ)/2,by constructor <;> linarith [r.2.1,r.2.2]⟩
def out (r : I) : I := ⟨(1+(r : ℝ))/2,by constructor <;> linarith [r.2.1,r.2.2]⟩
@[simp] theorem inn_zero : inn 0 = 0 := Subtype.ext (by simp [inn])
@[simp] theorem out_one : out 1 = 1 := Subtype.ext (by norm_num [out])
theorem join_radius : inn 1 = out 0 := by apply Subtype.ext; simp [inn,out]
theorem halves (r : I) : (∃ t, inn t = r) ∨ ∃ t, out t = r := by
  rcases le_total (2*(r : ℝ)) 1 with h|h
  · exact .inl ⟨⟨2*(r : ℝ),by linarith [r.2.1],h⟩,Subtype.ext (by simp [inn])⟩
  · exact .inr ⟨⟨2*(r : ℝ)-1,by constructor <;> linarith [r.2.2]⟩,
      Subtype.ext (by simp [out])⟩
private theorem continuous_reparam {Y : Type*} [TopologicalSpace Y]
    (f : I → I → Y) (hf : Continuous (fun z : I × I => f z.1 z.2))
    {g : I → I} (hg : Continuous g) :
    Continuous (fun z : I × I => f (g z.1) z.2) :=
  hf.comp ((hg.comp continuous_fst).prodMk continuous_snd)
private theorem strips :
    ∃ f : C(I × I,P.shape.Space), (∀ r s, f (inn r,s) = P.core j i r s) ∧
      (∀ r s, f (out r,s) = P.band j i r s) := by
  let left (r : I) : I := ⟨min (2*(r : ℝ)) 1,
    le_min (by linarith [r.2.1]) zero_le_one,min_le_right _ _⟩
  let right (r : I) : I := ⟨max (2*(r : ℝ)-1) 0,
    le_max_right _ _,max_le (by linarith [r.2.2]) zero_le_one⟩
  have cl : Continuous left := by unfold left; fun_prop
  have cr : Continuous right := by unfold right; fun_prop
  let f (z : I × I) := if 2*(z.1 : ℝ) ≤ 1 then P.core j i (left z.1) z.2
    else P.band j i (right z.1) z.2
  have cf : Continuous f := by
    refine Continuous.if_le
      (continuous_reparam (P.core j i) (P.continuous_core j i) cl)
      (continuous_reparam (P.band j i) (P.continuous_band j i) cr)
      (by fun_prop) continuous_const ?_
    intro z h
    rw [show left z.1 = 1 from Subtype.ext (by simp [left,h]),
      show right z.1 = 0 from Subtype.ext (by simp [right,h]),P.band_zero]
  have first (r s : I) : f (inn r,s) = P.core j i r s := by
    unfold f
    rw [if_pos (by dsimp [inn]; linarith [r.2.2])]
    exact congrArg (fun t => P.core j i t s) (Subtype.ext (by simp [left,inn,show 2*((r : ℝ)/2) = r by ring,min_eq_left r.2.2]))
  refine ⟨⟨f,cf⟩,first,fun r s => ?_⟩
  change f (out r,s) = _
  rcases r.2.1.eq_or_lt with h|h
  · have eq : r = 0 := Subtype.ext h.symm
    rw [eq,← join_radius,first,P.band_zero]
  unfold f
  rw [if_neg (by dsimp [out]; linarith)]
  exact congrArg (fun t => P.band j i t s) (Subtype.ext (by simp [right,out,show 2*((1+(r : ℝ))/2)-1 = r by ring,max_eq_left r.2.1]))
structure Fill (P : CapPlan D F) where
  disk : F → C(Disk 2,P.shape.Space)
  inner : ∀ j i r s, disk j ((P.grid j).point i (inn r) s) = P.core j i r s
  outer : ∀ j i r s, disk j ((P.grid j).point i (out r) s) = P.band j i r s
theorem fill : Nonempty P.Fill := by
  choose f left right using P.strips
  have radial (j : F) : ∃ d : C(Disk 2,P.shape.Space),
      ∀ i r s, d ((P.grid j).point i r s) = f j i (r,s) := by
    apply (P.grid j).fill (fun i r s => f j i (r,s)) (fun i => (f j i).continuous)
    · intro i k s t
      rw [← inn_zero,left,left]
      exact Simplices.Space.ext ((P.core_zero _ _ _).trans (P.core_zero _ _ _).symm)
    · intro i r
      rcases halves r with ⟨t,rfl⟩|⟨t,rfl⟩
      · rw [left,left,P.core_join]
      · rw [right,right,P.band_join]
  choose d hd using radial
  exact ⟨⟨d,fun j i r s => (hd j i _ _).trans (left j i r s),
    fun j i r s => (hd j i _ _).trans (right j i r s)⟩⟩
end CapPlan
end WhiteheadDirect
end
noncomputable section
open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (boundaryInclusion)
open scoped Classical
namespace WhiteheadDirect.CapPlan
universe u
variable {K L F : Type u} {D : Simplices K L} (P : CapPlan D F)
theorem base_full : ∀ t, {i | P.base.vertex i ∈ P.shape.face t}.Nonempty →
    ∃ l, ∀ i, P.base.vertex i ∈ P.shape.face t → i ∈ D.face l := by
  rintro (l|⟨⟨j,i⟩,s⟩) _
  · refine ⟨l,fun k hk => ?_⟩
    obtain ⟨m,hm,h⟩ := Finset.mem_map.mp (show P.oldEmb k ∈ (D.face l).map P.oldEmb from hk)
    exact P.oldEmb.injective h ▸ hm
  obtain ⟨l,h,h'⟩ := P.edge j i
  refine ⟨l,fun k hk => ?_⟩
  have sub : k = P.p j i ∨ k = P.p j ((P.grid j).next i) := by
    change P.old k ∈ P.tile j i s at hk
    fin_cases s <;> simp [tile,old,ring,center] at hk <;> tauto
  rcases sub with rfl|rfl
  · exact h
  · exact h'
theorem old_chart (l : L) (y : P.shape.simplex (.inl l)) :
    P.shape.chart (.inl l) y ∈ range P.base.map := by
  rw [P.base.image P.base_full]
  intro i hi
  have mem : i ∈ (D.face l).map P.oldEmb := by_contra fun hn =>
    ne_of_gt hi (y.property.2.2 i hn)
  obtain ⟨k,_,h⟩ := Finset.mem_map.mp mem
  exact ⟨k,h⟩
private theorem closed_tile {Y Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (f : Y → W) (g : Z → W) (hg : Continuous g)
    (sub : ∀ z, g z ∈ range f) (A : Set W) (closed : IsClosed (f '' (f ⁻¹' A))) :
    IsClosed (g ⁻¹' A) := by
  rw [image_preimage_eq_inter_range] at closed
  convert closed.preimage hg using 1
  exact Set.ext fun z => ⟨fun h => ⟨h,sub z⟩,fun h => h.1⟩
private theorem quotient (d : F → C(Disk 2,P.shape.Space))
    (cover : ∀ j i s (y : P.shape.simplex (.inr (⟨j,i⟩,s))),
      P.shape.chart _ y ∈ range (d j)) :
    IsQuotientMap (Sum.elim (Subtype.val : range P.base.map → P.shape.Space)
      (fun p : Σ _ : F, Disk 2 => d p.1 p.2)) := by
  let : T2Space P.shape.Space :=
    T2Space.of_injective_continuous (fun _ _ h => Simplices.Space.ext h) P.shape.continuous_val
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨?_,fun A => ⟨fun hA => hA.preimage (continuous_subtype_val.sumElim
    (continuous_sigma fun j => (d j).continuous)),?_⟩⟩
  · intro y
    obtain ⟨⟨l|⟨⟨j,i⟩,s⟩,z⟩,rfl⟩ := P.shape.quotient.surjective y
    · exact ⟨.inl ⟨_,P.old_chart l z⟩,rfl⟩
    · obtain ⟨w,hw⟩ := cover j i s z
      exact ⟨.inr ⟨j,w⟩,hw⟩
  intro hA
  rw [isClosed_sum_iff,isClosed_sigma_iff] at hA
  apply P.shape.quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  rintro (l|⟨⟨j,i⟩,s⟩)
  · have hc := (P.base.closedEmbedding P.base_full).isClosed_range
    exact closed_tile (Subtype.val : range P.base.map → P.shape.Space)
      (P.shape.chart (.inl l)) (P.shape.continuous_chart _) (fun z => ⟨⟨_,P.old_chart l z⟩,rfl⟩)
      A (hc.isClosedMap_subtype_val _ hA.1)
  · have hc : IsClosed (d j ⁻¹' A) := hA.2 j
    exact closed_tile (d j) (P.shape.chart (.inr (⟨j,i⟩,s))) (P.shape.continuous_chart _)
      (cover j i s) A (hc.isCompact.image (d j).continuous).isClosed
theorem attachment (d : F → C(Disk 2,P.shape.Space)) (r : F → C(Period.S,D.Space))
    (rim : ∀ j z, d j (boundaryInclusion 2 z) = P.base.map (r j z))
    (off : ∀ j (z : Disk 2), ‖z.val‖ < 1 → d j z ∉ range P.base.map)
    (disj : ∀ j k (z w : Disk 2), ‖z.val‖ < 1 → ‖w.val‖ < 1 → d j z = d k w → j = k ∧ z = w)
    (cover : ∀ j i s (y : P.shape.simplex (.inr (⟨j,i⟩,s))),
      P.shape.chart _ y ∈ range (d j)) :
    ∃ (a : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ a.lower),
      (∀ j, a.chart j = d j) ∧ (∀ j z, Cells.attach a j z = e (r j z)) ∧
      ∀ x, (e x).val = P.base.map x := by
  have hb := P.base.closedEmbedding P.base_full
  let a : Attachment P.shape.Space F 2 :=
    { lower := range P.base.map
      closed_lower := hb.isClosed_range
      chart := d
      boundary := by
        intro j z hz
        let w : Period.S := ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩
        exact ⟨r j w,(rim j w).symm⟩
      interior := off
      disjoint := disj
      quotient := P.quotient d cover }
  exact ⟨a,hb.isEmbedding.toHomeomorph,fun _ => rfl,fun j z => Subtype.ext (rim j z),
    fun _ => rfl⟩
end WhiteheadDirect.CapPlan
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
open CyclicTowers.DiskHEP (boundaryInclusion)
namespace CapPlan.Fill
open Tile
variable {P : CapPlan D F} (d : P.Fill)
theorem cover (j : F) (i : Fin (P.n j)) (k : Fin 3)
    (y : P.shape.simplex (.inr (⟨j,i⟩,k))) : P.shape.chart _ y ∈ range (d.disk j) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨r,s,h⟩ := P.core_onto j i y
    exact ⟨_,(d.inner j i r s).trans (Simplices.Space.ext h)⟩
  · obtain ⟨r,s,h⟩ := P.band_first_onto j i y
    exact ⟨_,(d.outer j i r s).trans (Simplices.Space.ext h)⟩
  · obtain ⟨r,s,h⟩ := P.band_second_onto j i y
    exact ⟨_,(d.outer j i r s).trans (Simplices.Space.ext h)⟩
theorem positive (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) :
    d.disk j z ∈ P.shape.star (P.center j) ∨ ∃ l, d.disk j z ∈ P.shape.star (P.ring j l) := by
  obtain ⟨i,r,s,rfl⟩ := (P.grid j).hits z
  rw [RimGrid.norm] at hz
  have enough (x : P.shape.Space)
      (h : 0 < x.val (P.ring j i) + x.val (P.ring j ((P.grid j).next i))) :
      ∃ l, x ∈ P.shape.star (P.ring j l) := by
    rcases lt_or_ge 0 (x.val (P.ring j i)) with l|l
    · exact ⟨i,l⟩
    exact ⟨(P.grid j).next i,show 0 < x.val _ by linarith⟩
  rcases halves r with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [d.inner]
    rcases u.2.1.eq_or_lt with h|h
    · left
      change 0 < (P.core j i u s).val (P.center j)
      rw [P.core_center,if_pos rfl,← h,sub_zero]
      exact zero_lt_one
    exact .inr (enough _ ((P.core_sum j i u s).symm ▸ h))
  · rw [d.outer]
    refine .inr (enough _ ?_)
    rw [P.band_sum]
    dsimp [out] at hz
    linarith
theorem away (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) :
    d.disk j z ∉ range P.base.map := by
  rw [P.base.image P.base_full]
  intro h
  rcases d.positive j z hz with hc|⟨i,hi⟩
  · obtain ⟨k,hk⟩ := h _ hc
    cases hk
  · obtain ⟨k,hk⟩ := h _ hi
    cases hk
variable (s : F → C(Period.S,D.Space))
    (formula : ∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ))
include formula
theorem rim (j : F) (z : Period.S) :
    d.disk j (boundaryInclusion 2 z) = P.base.map (s j z) := by
  obtain ⟨i,t,rfl⟩ := (P.grid j).onto z
  have he : boundaryInclusion 2 ((P.grid j).arc i t) = (P.grid j).point i (out 1) t := by
    rw [out_one]
    exact Subtype.ext ((P.grid j).point_one i t).symm
  rw [he,d.outer]
  apply Simplices.Space.ext
  rw [P.band_one,P.base.map_val,formula]
  funext k
  rcases k with k|k
  · rw [show (Sum.inl k : P.Vertex) = P.base.vertex k from rfl,P.base.on_vertex]
    simp [base,old,wt]
  · rw [P.base.outside _ _ (by simp [base,old])]
    simp [old,wt]
theorem support (j : F) (z : Disk 2) (k : P.Vertex) (h : d.disk j z ∈ P.shape.star k) :
    (∃ i, k = P.old i ∧ ∃ t, s j t ∈ D.star i) ∨ k = P.center j ∨ ∃ l, k = P.ring j l := by
  obtain ⟨i,r,t,rfl⟩ := (P.grid j).hits z
  have tag (l : Fin (P.n j)) : ∃ w, s j w ∈ D.star (P.p j l) := by
    refine ⟨(P.grid j).arc l 0,?_⟩
    change 0 < (s j _).val _
    rw [formula]
    simp [wt]
  by_contra hn
  have H (l : Fin (P.n j)) : k ≠ P.old (P.p j l) := fun he => hn (.inl ⟨_,he,tag l⟩)
  have hc : k ≠ P.center j := fun he => hn (.inr (.inl he))
  have hr (l : Fin (P.n j)) : k ≠ P.ring j l := fun he => hn (.inr (.inr ⟨l,he⟩))
  change 0 < (d.disk j _).val k at h
  apply ne_of_gt h
  rcases halves r with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [d.inner]
    simp [core,wt,hr,hc]
  · rw [d.outer]
    simp [band,bandVal,wt,hr,H]
end CapPlan.Fill
end WhiteheadDirect
end
noncomputable section
open scoped unitInterval
namespace WhiteheadDirect.CapPlan
universe u
variable {K L F : Type u} {D : Simplices K L} (P : CapPlan D F)
private theorem ring_face {j k : F} {i : Fin (P.n j)} {l : Fin (P.n k)}
    (e : P.ring j i = P.ring k l) : j = k :=
  (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1
private theorem sector
    (f : ∀ j, Fin (P.n j) → I → I → P.shape.Space) (valid : I → Prop)
    (pos : ∀ j i r s, valid r →
      (f j i r s).val (P.ring j i) + (f j i r s).val (P.ring j ((P.grid j).next i)) ≠ 0)
    (off : ∀ j i r s k l, P.ring k l ≠ P.ring j i →
      P.ring k l ≠ P.ring j ((P.grid j).next i) → (f j i r s).val (P.ring k l) = 0)
    (zero : ∀ j i r s, valid r →
      (f j i r s).val (P.ring j ((P.grid j).next i)) = 0 → s = 0)
    (join : ∀ j i r, f j i r 1 = f j ((P.grid j).next i) r 0)
    (inj : ∀ j i r s t w, valid r → f j i r s = f j i t w → r = t ∧ s = w)
    (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : valid r) (ht : valid t) (eq : f j i r s = f k l t w) :
    j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w := by
  have pair : P.ring j i = P.ring k l ∨ P.ring j i = P.ring k ((P.grid k).next l) ∨
      P.ring j ((P.grid j).next i) = P.ring k l ∨
      P.ring j ((P.grid j).next i) = P.ring k ((P.grid k).next l) := by
    by_contra! h
    have ne := pos j i r s hr
    rw [eq,off _ _ _ _ _ _ h.1 h.2.1,off _ _ _ _ _ _ h.2.2.1 h.2.2.2,add_zero] at ne
    exact ne rfl
  have face : j = k := by
    rcases pair with h|h|h|h <;> exact P.ring_face h
  subst k
  refine ⟨rfl,?_⟩
  let g := P.grid j
  have adj (a : Fin (P.n j)) (u v x y : I) (hu : valid u) (hx : valid x)
      (he : f j a u v = f j (g.next a) x y) :
      u = x ∧ g.arc a v = g.arc (g.next a) y := by
    have hy : y = 0 := by
      apply zero _ _ _ _ hx
      rw [← he]
      exact off _ _ _ _ _ _ (fun h => g.apart2 a ((P.ring_inj _ _ _).mp h))
        (fun h => g.apart (g.next a) ((P.ring_inj _ _ _).mp h))
    subst y
    rw [show f j (g.next a) x 0 = f j a x 1 from (join _ _ _).symm] at he
    obtain ⟨hu',rfl⟩ := inj _ _ _ _ _ _ hu he
    exact ⟨hu',g.joins a⟩
  have same (h : i = l) : r = t ∧ g.arc i s = g.arc l w := by
    subst l
    obtain ⟨e,rfl⟩ := inj _ _ _ _ _ _ hr eq
    exact ⟨e,rfl⟩
  simp only [P.ring_inj] at pair
  rcases pair with h|h|h|h
  · exact same h
  · subst i
    obtain ⟨a,b⟩ := adj l t w r s ht hr eq.symm
    exact ⟨a.symm,b.symm⟩
  · subst l
    exact adj i r s t w hr ht eq
  · exact same (g.next.injective h)
private theorem core_at_center (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (s t w : I)
    (eq : P.core j i 0 s = P.core k l t w) : j = k ∧ t = 0 := by
  have h := P.core_center j i 0 s j
  rw [eq,P.core_center,if_pos rfl] at h
  split at h
  · exact ⟨by assumption,Subtype.ext (by linarith)⟩
  · norm_num at h
theorem core_disj (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (eq : P.core j i r s = P.core k l t w) :
    j = k ∧ r = t ∧ (r = 0 ∨ (P.grid j).arc i s = (P.grid k).arc l w) := by
  by_cases hr : r = 0
  · subst r
    obtain ⟨e,h⟩ := P.core_at_center j k i l s t w eq
    exact ⟨e,h.symm,.inl rfl⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hr (P.core_at_center k j l i w r s eq.symm).2
  have pos (u : I) (h : u ≠ 0) : 0 < (u : ℝ) :=
    lt_of_le_of_ne u.property.1 (fun e => h (Subtype.ext e.symm))
  suffices h : j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w from
    ⟨h.1,h.2.1,.inr h.2.2⟩
  refine P.sector P.core (fun u => 0 < (u : ℝ)) ?_ ?_ ?_ P.core_join P.core_inj
    j k i l r s t w (pos r hr) (pos t ht) eq
  · intro j i r s h
    rw [P.core_sum]
    exact h.ne'
  · intro j i r s k l h h'
    simp only [core,Pi.add_apply,Tile.off h,Tile.off h',Tile.off (P.center_ne_ring j k l).symm,
      add_zero]
  · intro j i r s h e
    rw [P.core_v] at e
    exact Subtype.ext ((mul_eq_zero.mp e).resolve_left h.ne')
theorem band_disj (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : (r : ℝ) < 1) (ht : (t : ℝ) < 1)
    (eq : P.band j i r s = P.band k l t w) :
    j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w := by
  refine P.sector P.band (fun u => (u : ℝ) < 1) ?_ ?_ P.band_v_zero P.band_join P.band_inj
    j k i l r s t w hr ht eq
  · intro j i r s h
    rw [P.band_sum]
    exact (sub_pos.mpr h).ne'
  · intro j i r s k l h h'
    have ho (x : K) : P.ring k l ≠ P.old x := by simp [ring,old]
    simp only [band,bandVal,Pi.add_apply,Tile.off h,Tile.off h',Tile.off (ho _),add_zero]
end WhiteheadDirect.CapPlan
end
noncomputable section
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
namespace WhiteheadDirect
universe u
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
variable {P : CapPlan D F}
private theorem separate (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : (r : ℝ) < 1) : P.core j i r s ≠ P.band k l t w := by
  intro eq
  have h := P.core_center j i r s j
  rw [eq,P.band_center,if_pos rfl] at h
  linarith
private theorem pieces (r : I) (hr : (r : ℝ) < 1) :
    (∃ t : I, (t : ℝ) < 1 ∧ inn t = r) ∨ ∃ t : I, (t : ℝ) < 1 ∧ out t = r := by
  rcases halves r with ⟨t,rfl⟩|⟨t,rfl⟩
  · rcases t.2.2.lt_or_eq with h|h
    · exact .inl ⟨t,h,rfl⟩
    have e : t = 1 := Subtype.ext h
    exact .inr ⟨0,zero_lt_one,by rw [e,join_radius]⟩
  · dsimp [out] at hr
    exact .inr ⟨t,by linarith,rfl⟩
theorem Fill.disjoint (d : P.Fill) (j k : F) (z w : Disk 2) (hz : ‖z.val‖ < 1)
    (hw : ‖w.val‖ < 1) (eq : d.disk j z = d.disk k w) : j = k ∧ z = w := by
  obtain ⟨i,r,s,rfl⟩ := (P.grid j).hits z
  obtain ⟨l,t,v,rfl⟩ := (P.grid k).hits w
  rw [RimGrid.norm] at hz hw
  rcases pieces r hz with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
    rcases pieces t hw with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
  · rw [d.inner,d.inner] at eq
    obtain ⟨rfl,rfl,h⟩ := P.core_disj j k i l a s b v eq
    refine ⟨rfl,?_⟩
    rcases h with rfl|e
    · rw [inn_zero]
      exact (P.grid j).apex i l s v
    exact Subtype.ext (congrArg (fun y : Period.S => (inn a : ℝ) • y.val) e)
  · rw [d.inner,d.outer] at eq
    exact (separate _ _ _ _ _ _ _ _ ha eq).elim
  · rw [d.outer,d.inner] at eq
    exact (separate _ _ _ _ _ _ _ _ hb eq.symm).elim
  · rw [d.outer,d.outer] at eq
    obtain ⟨rfl,rfl,e⟩ := P.band_disj j k i l a s b v ha hb eq
    exact ⟨rfl,Subtype.ext (congrArg (fun y : Period.S => (out a : ℝ) • y.val) e)⟩
theorem model (P : CapPlan D F) (s : F → C(Period.S,D.Space))
    (formula : ∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ)) :
    ∃ (b : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ b.lower),
      (∀ j z, Cells.attach b j z = e (s j z)) ∧ (∀ x, (e x).val = P.base.map x) ∧
      (∀ j z i, b.chart j z ∈ P.shape.star i →
        (∃ k, i = P.old k ∧ ∃ t, s j t ∈ D.star k) ∨ i = P.center j ∨ ∃ l, i = P.ring j l) ∧
      ∀ j (z : Disk 2), ‖z.val‖ < 1 → (b.chart j z ∈ P.shape.star (P.center j) ∨
        ∃ l, b.chart j z ∈ P.shape.star (P.ring j l)) := by
  obtain ⟨d⟩ := P.fill
  obtain ⟨b,e,chart,rim,lower⟩ := P.attachment d.disk s (d.rim s formula)
    d.away d.disjoint d.cover
  refine ⟨b,e,rim,lower,?_,?_⟩
  · intro j z i
    rw [chart]
    exact d.support s formula j z i
  · intro j z
    rw [chart]
    exact d.positive j z
end CapPlan
end WhiteheadDirect
end
open Set Topology OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace WhiteheadDirect
universe u
set_option maxHeartbeats 3000000 in
theorem simplifyCW (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
    [CWComplex.Finite (univ : Set X)] (hd : OMA.S_mo_58460.HasDimensionTwo X) :
    ∃ (K L : Type u) (_ : Finite K) (_ : Finite L) (D : Simplices K L),
      Nonempty (ContinuousMap.HomotopyEquiv X D.Space) := by
  letI (n : ℕ) : Finite (Cell (X := X) n) := RelCWComplex.FiniteType.finite_cell n
  let a := actualAttachment (X := X) 2 hd.2
  let R : Set (EdgeMap.graph X) := univ
  let G := EdgeMap.weakGraph X
  obtain ⟨f,h⟩ := WeakGraph.realize _ _ (WeakGraph.distinct _ _) (WeakGraph.unique _ _)
    (WeakGraph.irreversible _ _) G.subdivide R (G.subdivide_stable R (fun _ _ _ _ _ _ => trivial))
  let D := WeakGraph.complex (WeakGraph.fromV (EdgeMap.left (X := X)))
      (WeakGraph.toV (EdgeMap.right (X := X)))
  let c : a.lower ≃ₜ D.Space := f
  let r (j : Cell (X := X) 2) :=
    (⟨c,c.continuous⟩ : C(a.lower,D.Space)).comp (Cells.attach a j)
  obtain ⟨P,s,H,formula,hs⟩ := capSlide r
  obtain ⟨b,e,rim,low,support,inner⟩ := P.model s formula
  let E : AttachEquiv a b :=
    { e := c.trans e
      slide j :=
        { toFun := fun p => e (H j p)
          continuous_toFun := e.continuous.comp (H j).continuous
          map_zero_left := fun z => (congrArg e ((H j).apply_zero z)).trans (rim j z).symm
          map_one_left := fun z => congrArg e ((H j).apply_one z) } }
  exact ⟨P.Vertex,P.Tiles,inferInstance,inferInstance,P.shape,⟨E.equiv⟩⟩
end WhiteheadDirect
open Set Topology SmoothCAT
namespace WhiteheadDirect
theorem simplicialImage {J T : Type*} [Finite J] [Finite T] (D : Simplices J T) :
    ∃ (V : Type) (_ : Fintype V) (K : Cx V), Nonempty (D.Space ≃ₜ K.space) := by
  classical
  letI := Fintype.ofFinite J
  let V := Fin (Nat.card J)
  let e : V ≃ J := (Finite.equivFin J).symm
  let K : Cx V :=
    { faces := {s | s.Nonempty ∧ ∃ t, ∀ v ∈ s, e v ∈ D.face t}
      isRelLowerSet_faces := by
        rintro s ⟨hs,t,ht⟩
        exact ⟨hs,fun u hu h => ⟨h,t,fun v hv => ht v (hu hv)⟩⟩ }
  let f : D.Space → K.space := fun y => ⟨fun v => y.val (e v), by
    obtain ⟨t,hy,sy,zy⟩ := y.property
    refine ⟨fun v => hy _,?_,Finset.univ.filter (fun v => e v ∈ D.face t),⟨?_,t,?_⟩,?_⟩
    · rw [e.sum_comp]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ h => zy i h)).symm.trans sy
    · obtain ⟨i,hi⟩ := D.covered y
      refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [e.apply_symm_apply]
      exact by_contra fun hn => ne_of_gt (show 0 < y.val i from hi) (zy i hn)
    · exact fun _ hv => (Finset.mem_filter.mp hv).2
    · exact fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by_contra fun hn => hv (zy _ hn)⟩⟩
  have hf : Continuous f :=
    (continuous_pi fun v => (continuous_apply (e v)).comp D.continuous_val).subtype_mk _
  have inj : Function.Injective f := by
    intro x y h
    apply Simplices.Space.ext
    funext i
    obtain ⟨v,rfl⟩ := e.surjective i
    exact congrFun (congrArg Subtype.val h) v
  have sur : Function.Surjective f := by
    rintro ⟨x,hx,sx,s,⟨_,t,ht⟩,hs⟩
    have z (i : J) (hi : i ∉ D.face t) : x (e.symm i) = 0 := by
      by_contra h
      exact hi (by simpa using ht _ (hs _ h))
    refine ⟨⟨fun i => x (e.symm i),t,fun i => hx _,?_,z⟩,Subtype.ext ?_⟩
    · rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ h => z i h), e.symm.sum_comp]
      exact sx
    · change (fun v => x (e.symm (e v))) = x
      simp
  letI (t : T) : CompactSpace (D.simplex t) := isCompact_iff_compactSpace.mp (D.simplex_compact t)
  haveI : CompactSpace D.Space := D.quotient.surjective.compactSpace D.quotient.continuous
  exact ⟨V,inferInstance,K,⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩) hf⟩⟩
end WhiteheadDirect
open GroupApproximation.Aspherical WhiteheadDirect
theorem davisSimplices : DavisConstruction.H1 := by
  intro X _ _ _ _ _ hd ha
  obtain ⟨J,T,_,_,D,⟨e⟩⟩ := simplifyCW X hd
  obtain ⟨V,ft,K,⟨g⟩⟩ := simplicialImage D
  let u := e.trans g.toHomotopyEquiv
  refine ⟨V,ft,K,?_,?_,⟨u⟩⟩
  · refine ⟨⟨u (Classical.arbitrary X)⟩,fun x y => ?_⟩
    have h (a : K.space) : Joined (u (u.invFun a)) a := ⟨u.right_inv.some.evalAt a⟩
    exact (h x).symm.trans (((PathConnectedSpace.joined (u.invFun x) (u.invFun y)).map
      u.continuous).trans (h y))
  · exact fun x n hn => HigherHomotopyTrivial.of_homotopyEquiv u (fun k hk a => ha a k hk) n hn x
end

-- 路径类万有覆盖、镜面交集及反射模型的同胚。
section
namespace Sheets58460
open Set Filter Topology Path.Homotopic.Quotient
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] {o : X}
structure Pt (o : X) where
  x : X
  w : Path.Homotopic.Quotient o x
instance : TopologicalSpace (Pt o) where
  IsOpen A := ∀ a ∈ A, ∃ U : Set X, IsOpen U ∧ a.x ∈ U ∧
    ∀ y (p : Path a.x y), (∀ t, p t ∈ U) → Pt.mk y (a.w.trans (.mk p)) ∈ A
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,fun _ _ _ => trivial⟩
  isOpen_inter := by
    rintro s t hs ht a ⟨h,k⟩
    obtain ⟨U,u,i,f⟩ := hs a h
    obtain ⟨V,v,j,g⟩ := ht a k
    exact ⟨U ∩ V,u.inter v,⟨i,j⟩,fun y p e => ⟨f y p (fun t => (e t).1),g y p (fun t => (e t).2)⟩⟩
  isOpen_sUnion := by
    rintro f hf a ⟨s,hs,ha⟩
    obtain ⟨U,u,i,g⟩ := hf s hs a ha
    exact ⟨U,u,i,fun y p e => ⟨s,hs,g y p e⟩⟩
theorem proj_cont : Continuous (Pt.x : Pt o → X) :=
  continuous_def.mpr fun U h a ha =>
    ⟨U,h,ha,fun y p e => (show y ∈ U by simpa using e 1)⟩
theorem inside {U : Set X} (h : IsSimplyConnected U) {x y : X}
    (hx : x ∈ U) (hy : y ∈ U) (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    p.Homotopic q := by
  let f (r : Path x y) (hr : ∀ t, r t ∈ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨r t,hr t⟩,r.continuous.subtype_mk _⟩,Subtype.ext r.source,Subtype.ext r.target⟩
  haveI := h.simplyConnectedSpace
  exact (SimplyConnectedSpace.paths_homotopic (f p hp) (f q hq)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,X))
def Good (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ V ∈ 𝓝 x, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ U ⊆ V ∧ IsSimplyConnected U
set_option maxHeartbeats 1100000 in
theorem cover (h : Good X) : IsCoveringMap (Pt.x : Pt o → X) := by
  classical
  intro x
  let D := Path.Homotopic.Quotient o x
  letI : TopologicalSpace D := ⊥
  haveI : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨U,hx,hu,_,hs⟩ := h x univ univ_mem
  let p (y : U) := (hs.isPathConnected.joinedIn x hx y y.property).somePath
  have hp (y : U) (t) : p y t ∈ U :=
    (hs.isPathConnected.joinedIn x hx y y.property).somePath_mem t
  let f (y : U) (d : D) : Pt o := ⟨y,d.trans (.mk (p y))⟩
  have key (y z : U) (d : D) (q : Path y.val z.val) (e : ∀ t, q t ∈ U) :
      Pt.mk z.val ((f y d).w.trans (.mk q)) = f z d := by
    have eq : (mk (p y)).trans (mk q) = mk (p z) := by
      rw [← mk_trans]
      apply Quotient.sound
      apply inside hs hx z.property _ _ _ (hp z)
      intro t
      rw [Path.trans_apply]
      split
      · apply hp
      · apply e
    change Pt.mk _ ((d.trans (mk (p y))).trans (mk q)) = Pt.mk _ (d.trans (mk (p z)))
    rw [trans_assoc,eq]
  let P := (Pt.x : Pt o → X) ⁻¹' U
  let g : U × D → P := fun z => ⟨f z.1 z.2,z.1.property⟩
  let a : U × D ≃ P :=
    { toFun := g
      invFun := fun z => (⟨z.val.x,z.property⟩,z.val.w.trans (mk (p ⟨z.val.x,z.property⟩)).symm)
      left_inv := by
        rintro ⟨y,d⟩
        change (y,(d.trans (mk (p y))).trans (mk (p y)).symm) = (y,d)
        simp [trans_assoc]
      right_inv := by
        rintro ⟨⟨y,d⟩,hy⟩
        apply Subtype.ext
        change Pt.mk y ((d.trans (mk (p ⟨y,hy⟩)).symm).trans (mk (p ⟨y,hy⟩))) = Pt.mk y d
        simp [trans_assoc] }
  have cg : Continuous g := by
    rw [continuous_prod_of_discrete_right]
    intro d
    apply Continuous.subtype_mk
    refine continuous_def.mpr fun A ha => isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨V,hv,i,k⟩ := ha (f y d) hy
    obtain ⟨W,j,hw,r,s⟩ := h y.val ((U ∩ V)) ((hu.inter hv).mem_nhds ⟨y.property,i⟩)
    filter_upwards [(hw.preimage continuous_subtype_val).mem_nhds j] with z hz
    obtain ⟨q,hq⟩ := s.isPathConnected.joinedIn _ j _ hz
    change f z d ∈ A
    rw [← key y z d q (fun t => (r (hq t)).1)]
    exact k _ q (fun t => (r (hq t)).2)
  have og : IsOpenMap g := by
    intro A ha
    have H : IsOpen (Subtype.val '' (g '' A)) := by
      rintro _ ⟨_,⟨⟨y,d⟩,hy,rfl⟩,rfl⟩
      let V := (fun z : U => (z,d)) ⁻¹' A
      have hv : IsOpen V := ha.preimage (continuous_id.prodMk continuous_const)
      refine ⟨Subtype.val '' V,hu.isOpenMap_subtype_val V hv,⟨y,hy,rfl⟩,?_⟩
      intro z q hq
      obtain ⟨z',hz,e⟩ := (show z ∈ Subtype.val '' V by rw [← q.target]; exact hq 1)
      subst z
      refine ⟨g (z',d),⟨(z',d),hz,rfl⟩,?_⟩
      exact (key y z' d q (fun t => (image_subset_iff.mpr (fun u _ => u.property)) (hq t))).symm
    simpa using H.preimage (continuous_subtype_val (p := fun x => x ∈ P))
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := D)
  exact ⟨inferInstance,U,hx,hu,hu.preimage proj_cont,
    (a.toHomeomorphOfContinuousOpen cg og).symm,fun _ => rfl⟩
def runPath (a : Pt o) {y : X} (p : Path a.x y) (t : I) : Pt o :=
  ⟨p t,a.w.trans (mk ((p.subpath 0 t).cast p.source.symm rfl))⟩
theorem run_cont (a : Pt o) {y : X} (p : Path a.x y) : Continuous (runPath a p) := by
  refine continuous_def.mpr fun A hA => isOpen_iff_mem_nhds.mpr fun t ht => ?_
  obtain ⟨U,hu,i,k⟩ := hA _ ht
  obtain ⟨b,c,h,e,h'⟩ := exists_Icc_mem_subset_of_mem_nhds ((hu.preimage p.continuous).mem_nhds i)
  filter_upwards [e] with s hs
  have w : ∀ r, p.subpath t s r ∈ U := by
    intro r
    have ha := mem_range_self (f := p.subpath t s) r
    rw [Path.range_subpath] at ha
    obtain ⟨u,hu',he⟩ := ha
    rw [← he]
    exact h' (uIcc_subset_Icc h hs hu')
  have eq : (mk ((p.subpath 0 t).cast p.source.symm rfl)).trans (mk (p.subpath t s)) =
      mk ((p.subpath 0 s).cast p.source.symm rfl) := by
    apply Quotient.sound
    exact Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath p 0 t s⟩ p.source.symm rfl
  have u := k (p s) (p.subpath t s) w
  dsimp only [runPath] at u
  rw [trans_assoc,eq] at u
  exact u
theorem pt_cast (a : Pt o) {y z : X} (q : Path.Homotopic.Quotient a.x y) (h : z = y) :
    Pt.mk z (a.w.trans (q.cast rfl h)) = Pt.mk y (a.w.trans q) := by
  subst z
  rw [cast_rfl_rfl]
theorem run_zero (a : Pt o) {y : X} (p : Path a.x y) : runPath a p 0 = a := by
  unfold runPath
  rw [Path.subpath_self]
  have eq : ∀ (z : X) (h : z = a.x),
      Pt.mk z (a.w.trans (mk ((Path.refl z).cast h.symm rfl))) = a := by
    rintro _ rfl
    rw [mk_cast,cast_rfl_rfl,mk_refl,trans_refl]
  exact eq _ p.source
theorem run_one (a : Pt o) {y : X} (p : Path a.x y) :
    runPath a p 1 = Pt.mk y (a.w.trans (mk p)) := by
  unfold runPath
  rw [Path.subpath_zero_one,mk_cast,mk_cast,Path.Homotopic.Quotient.cast_cast]
  exact pt_cast a _ p.target
theorem simply (o : X) (h : Good X) : SimplyConnectedSpace (Pt o) := by
  let hp := cover (o := o) h
  let P : C(Pt o,X) := ⟨Pt.x,hp.continuous⟩
  have eq (a b : Pt o) (r : Path a b) : a.w.trans (mk (r.map P.continuous)) = b.w := by
    let p := r.map P.continuous
    have e : runPath a p = r := hp.eq_of_comp_eq (run_cont a p) r.continuous rfl 0
      ((run_zero a p).trans r.source.symm)
    have f : Pt.mk b.x (a.w.trans (mk p)) = Pt.mk b.x b.w :=
      (run_one a p).symm.trans ((congrFun e 1).trans r.target)
    exact eq_of_heq (Pt.mk.inj f).2
  refine simply_connected_iff_paths_homotopic.mpr ⟨⟨⟨⟨o,refl o⟩⟩,?_⟩,fun a b => ⟨?_⟩⟩
  · intro a b
    obtain ⟨p,hp'⟩ := Quotient.exists_rep (a.w.symm.trans b.w)
    have hq : mk p = a.w.symm.trans b.w := hp'
    refine ⟨⟨⟨runPath a p,run_cont a p⟩,run_zero a p,?_⟩⟩
    change runPath a p 1 = b
    rw [run_one,hq,← trans_assoc,trans_symm,refl_trans]
  · refine Quotient.ind₂ fun p q => hp.injective_path_homotopic_map a b ?_
    have hh := congrArg (fun k => a.w.symm.trans k) ((eq a b p).trans (eq a b q).symm)
    simp [← trans_assoc] at hh
    exact hh
end
end Sheets58460
namespace DavisChamber
open SmoothCAT Set Topology Filter Metric
open scoped unitInterval
noncomputable section
variable {V J : Type} [Fintype V] [Fintype J] [PartialOrder J]
variable (K : Cx V) (L : J → Finset V)
def W : Set ((V → ℝ) × (J → ℝ)) :=
  {p | p.1 ∈ K.space ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧
    (∀ i, p.2 i ≠ 0 → ∀ v, p.1 v ≠ 0 → v ∈ L i) ∧
    ∀ i, p.2 i ≠ 0 → ∀ j, p.2 j ≠ 0 → i ≤ j ∨ j ≤ i}
def F (i : J) : Set (W K L) := {w | w.val.2 i = 1}
theorem closed_all {Y ι : Type} [TopologicalSpace Y] {P : Y → ι → Prop}
    (h : ∀ i, IsClosed {y | P y i}) : IsClosed {y | ∀ i, P y i} := by
  rw [setOf_forall]
  exact isClosed_iInter h
theorem closed_prop {Y : Type} [TopologicalSpace Y] (p : Prop) : IsClosed { y : Y | p } := by
  by_cases h : p <;> simp [h]
theorem closed_s : IsClosed K.space := by
  classical
  have z : IsClosed {x : V → ℝ | ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s} := by
    simp only [setOf_exists,setOf_and]
    apply isClosed_iUnion_of_finite
    intro s
    apply IsClosed.inter (closed_prop _)
    exact closed_all fun v => isClosed_imp (isClosed_eq (continuous_apply v) continuous_const).not
      (closed_prop _)
  exact (closed_all (fun v => isClosed_le continuous_const (continuous_apply v))).inter
    ((isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const).inter z)
theorem compact_w : CompactSpace (W K L) := by
  classical
  have hc : IsClosed (W K L) := by
    refine ((closed_s K).preimage continuous_fst).inter ((closed_all fun i =>
        (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const)).inter
        (IsClosed.inter (closed_all fun i => ?_) (closed_all fun i => ?_)))
    · exact isClosed_imp (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).not
        (closed_all fun v => isClosed_imp
          (isClosed_eq ((continuous_apply v).comp continuous_fst) continuous_const).not (closed_prop _))
    · exact isClosed_imp (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).not
        (closed_all fun j => isClosed_imp
          (isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const).not (closed_prop _))
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0,0)) (b := (1,1))).of_isClosed_subset hc
  intro p h
  refine ⟨⟨h.1.1,fun i => (h.2.1 i).1⟩,⟨fun v => ?_,fun i => (h.2.1 i).2⟩⟩
  change p.1 v ≤ 1
  exact (Finset.single_le_sum (f := p.1) (fun i _ => h.1.1 i) (Finset.mem_univ v)).trans_eq h.1.2.1
variable {K L}
theorem line {x y : V → ℝ} {s : Finset V} (hs : s ∈ K.faces)
    (hx : x ∈ K.space) (hy : y ∈ K.space)
    (h : ∀ v, x v ≠ 0 ∨ y v ≠ 0 → v ∈ s)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a + b = 1) :
    a • x + b • y ∈ K.space := by
  refine ⟨fun v => add_nonneg (mul_nonneg ha (hx.1 v)) (mul_nonneg hb (hy.1 v)),?_,s,hs,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hx.2.1,hy.2.1,mul_one,e]
  · intro v hv
    apply h
    by_contra! he
    exact hv (by simp [he])
theorem cube {x y : J → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) :
    ∀ i, 0 ≤ (a • x + b • y) i ∧ (a • x + b • y) i ≤ 1 :=
  fun i => (convex_Icc (0:ℝ) 1) (hx i) (hy i) ha hb e
theorem shrink {p : (V → ℝ) × (J → ℝ)} (h : p ∈ W K L) {x : V → ℝ} {y : J → ℝ}
    (hx : x ∈ K.space) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (h1 : ∀ v, x v ≠ 0 → p.1 v ≠ 0) (h2 : ∀ i, y i ≠ 0 → p.2 i ≠ 0) : (x,y) ∈ W K L :=
  ⟨hx,hy,fun i hi v hv => h.2.2.1 i (h2 i hi) v (h1 v hv),
    fun i hi j hj => h.2.2.2 i (h2 i hi) j (h2 j hj)⟩
theorem small_line (w : W K L) :
    ∀ᶠ z : W K L in 𝓝 w, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 → a • w.val + b • z.val ∈ W K L := by
  have st {A : Type} [Finite A] (f : W K L → A → ℝ) (hf : Continuous f) :
      ∀ᶠ z in 𝓝 w, ∀ i, f w i ≠ 0 → f z i ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : f w i = 0
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · filter_upwards [((continuous_apply i).comp hf).continuousAt.eventually_ne h] with z hz
      exact fun _ => hz
  filter_upwards [st (fun p => p.val.1) (by fun_prop),st (fun p => p.val.2) (by fun_prop)] with z f g
  intro a b ha hb e
  have u (v) (h : (a • w.val.1 + b • z.val.1) v ≠ 0) : z.val.1 v ≠ 0 := by
    intro he
    exact h (by simp [he,not_ne_iff.mp (mt (f v) (not_ne_iff.mpr he))])
  have r (i) (h : (a • w.val.2 + b • z.val.2) i ≠ 0) : z.val.2 i ≠ 0 := by
    intro he
    exact h (by simp [he,not_ne_iff.mp (mt (g i) (not_ne_iff.mpr he))])
  obtain ⟨s,hs,h⟩ := z.property.1.2.2
  exact shrink z.property (line hs w.property.1 z.property.1
      (fun v hv => h _ (hv.elim (f v) id)) ha hb e)
    (cube w.property.2.1 z.property.2.1 ha hb e) u r
open GroupApproximation.Aspherical
theorem small_ball (w : W K L) (U : Set (W K L)) (hU : U ∈ 𝓝 w) :
    ∃ r : ℝ, 0 < r ∧ ball w r ⊆ U ∧
      ∀ z ∈ ball w r, ∀ t : I, ∃ b ∈ ball w r,
        b.val = (1-(t:ℝ)) • w.val + (t:ℝ) • z.val := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (small_line w))
  refine ⟨r,hr,fun _ hz => (h hz).1,?_⟩
  intro z hz t
  have ha := sub_nonneg.mpr t.2.2
  have hb := t.2.1
  have e := sub_add_cancel 1 (t:ℝ)
  refine ⟨⟨_,(h hz).2 _ _ ha hb e⟩,?_,rfl⟩
  exact (convex_ball w.val r) (mem_ball_self hr) (show z.val ∈ ball w.val r from hz) ha hb e
theorem good (K : Cx V) (L : J → Finset V) : Sheets58460.Good (W K L) := by
  intro w U hU
  obtain ⟨r,hr,h,k⟩ := small_ball w U hU
  refine ⟨ball w r,mem_ball_self hr,isOpen_ball,h,?_⟩
  suffices ContractibleSpace (ball w r) from inferInstanceAs (SimplyConnectedSpace (ball w r))
  choose b hb e using k
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨w,mem_ball_self hr⟩,ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨b p.2.val p.2.property p.1,hb _ _ _⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun p : I × ball w r => (b p.2.val p.2.property p.1).val)
    simp_rw [e]
    fun_prop
  · intro a
    exact Subtype.ext (Subtype.ext (by simp [e]))
  · intro a
    exact Subtype.ext (Subtype.ext (by simp [e]))
theorem local_f (i : J) : LocallyJoined (F K L i) := by
  intro w hw U hU
  obtain ⟨r,hr,h,k⟩ := small_ball w U hU
  refine ⟨ball w r,ball_mem_nhds w hr,?_⟩
  intro z hz hzi
  choose b hb e using k z hz
  have b0 : b 0 = w := Subtype.ext (by simp [e])
  have b1 : b 1 = z := Subtype.ext (by simp [e])
  have cb : Continuous b := by
    apply continuous_induced_rng.mpr
    change Continuous fun t => (b t).val
    simp_rw [e]
    fun_prop
  refine ⟨⟨⟨b,cb⟩,b0,b1⟩,fun t => ⟨?_,h (hb _)⟩⟩
  change (b t).val.2 i = 1
  change w.val.2 i = 1 at hw
  change z.val.2 i = 1 at hzi
  simp [e,hw,hzi]
def fixed (K : Cx V) (L : J → Finset V) (s : Finset J) :=
  {w : W K L | ∀ i ∈ s, w.val.2 i = 1}
theorem fixed_eq (s : Finset J) : (⋂ j ∈ s, F K L j) = fixed K L s := by
  ext
  simp [F,fixed]
def common (K : Cx V) (L : J → Finset V) (s : Finset J) :=
  {x : K.space | ∀ i ∈ s, ∀ v, x.val v ≠ 0 → v ∈ L i}
theorem section_eq {s : Finset J} (hc : ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) :
    Nonempty (ContinuousMap.HomotopyEquiv (fixed K L s) (common K L s)) := by
  classical
  let a : J → ℝ := fun i => if i ∈ s then 1 else 0
  have ha (i) : 0 ≤ a i ∧ a i ≤ 1 := by simp [a]; split <;> simp
  have mem (i) (h : a i ≠ 0) : i ∈ s := by_contra fun hn => h (if_neg hn)
  let f : C(fixed K L s,common K L s) := ⟨fun w => ⟨⟨w.val.val.1,w.val.property.1⟩,
    fun i hi => w.val.property.2.2.1 i ((w.property i hi).trans_ne one_ne_zero)⟩,by fun_prop⟩
  let g : C(common K L s,fixed K L s) := ⟨fun x =>
    ⟨⟨(x.val.val,a),x.val.property,ha,fun i hi => x.property i (mem i hi),
      fun i hi j hj => hc i (mem _ hi) j (mem _ hj)⟩,fun i hi => if_pos hi⟩,by fun_prop⟩
  have h (w : fixed K L s) (t : I) :
      (w.val.val.1,(1-(t:ℝ)) • w.val.val.2 + (t:ℝ) • a) ∈ W K L := by
    apply shrink w.val.property w.val.property.1
      (cube w.val.property.2.1 ha (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)) (fun _ => id)
    intro i hi e
    have hn : i ∉ s := fun h => one_ne_zero ((w.property i h).symm.trans e)
    exact hi (by simp [a,e,hn])
  refine ⟨⟨f,g,ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => ⟨⟨_,h p.2 p.1⟩,?_⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩,ContinuousMap.Homotopic.refl _⟩⟩
  · intro i hi
    simp [a,p.2.property i hi,hi]
  · fun_prop
  · intro w
    apply Subtype.ext
    apply Subtype.ext
    simp
  · intro w
    apply Subtype.ext
    apply Subtype.ext
    simp [g,f]
theorem ctr (hl : Monotone L) (hf : ∀ i, L i ∈ K.faces)
    {s : Finset J} (hn : s.Nonempty) (hc : ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) :
    ContractibleSpace (⋂ i ∈ s, F K L i) := by
  classical
  rw [fixed_eq]
  obtain ⟨e⟩ := section_eq (K := K) (L := L) hc
  apply e.contractibleSpace_iff.mpr
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => (L i).card) hn
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces (hf j)).1
  have all (i) (hi : i ∈ s) : v ∈ L i := by
    rcases hc j hj i hi with h|h
    · exact hl h hv
    · rwa [Finset.eq_of_subset_of_card_le (hl h) (hmin i hi)]
  let x : common K L s := ⟨⟨fun u => if v = u then 1 else 0,
    fun _ => ite_nonneg zero_le_one le_rfl, by simp, L j,hf j,fun u hu => by
      rwa [← (show v = u from by_contra fun h => hu (if_neg h))]⟩,
      fun i hi u hu => by rw [← (show v = u from by_contra fun h => hu (if_neg h))]; exact all i hi⟩
  have h (y : common K L s) (t : I) :
      (1-(t:ℝ)) • y.val.val + (t:ℝ) • x.val.val ∈ K.space :=
    line (hf j) y.val.property x.val.property
      (fun u hu => hu.elim (y.property _ hj u) (x.property _ hj u))
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨x,⟨{
    toFun := fun p => ⟨⟨_,h p.2 p.1⟩,?_⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro i hi u hu
    by_contra hn
    have a := not_ne_iff.mp (mt (p.2.property i hi u) hn)
    have b := not_ne_iff.mp (mt (x.property i hi u) hn)
    exact hu (by simp [a,b])
  · fun_prop
  · intro y
    exact Subtype.ext (Subtype.ext (by simp))
  · intro y
    exact Subtype.ext (Subtype.ext (by simp))
def ht (a y : ℝ) := 1 + (2-a)*y/2
def side (z : ℝ) := max (-1) (min 1 (2*z-2))
def depth (z : ℝ) := min 1 (min (2*z) (4-2*z))
set_option maxHeartbeats 1000000 in
theorem height (a y : ℝ) (h : 0 ≤ a ∧ a ≤ 1) (k : (a = 1 ∧ |y| ≤ 1) ∨ |y| = 1) :
    (0 ≤ ht a y ∧ ht a y ≤ 2) ∧ (a ≠ 0 ↔ 0 < ht a y ∧ ht a y < 2) ∧
    depth (ht a y) = a ∧ side (ht a y) = y := by
  unfold depth side ht
  rw [abs_le,abs_eq zero_le_one] at k
  rcases k with ⟨rfl,hk⟩|rfl|rfl <;> grind
set_option maxHeartbeats 1000000 in
theorem depth_spec (z : ℝ) (h : 0 ≤ z ∧ z ≤ 2) :
    (0 ≤ depth z ∧ depth z ≤ 1) ∧ (depth z ≠ 0 ↔ 0 < z ∧ z < 2) ∧
    ((depth z = 1 ∧ |side z| ≤ 1) ∨ |side z| = 1) ∧ ht (depth z) (side z) = z := by
  unfold ht depth side
  rw [abs_le,abs_eq zero_le_one]
  rcases le_total z (1/2) with h1|h1
  · rw [min_eq_left (show 2*z ≤ 4-2*z by linarith),min_eq_right (show 2*z ≤ 1 by linarith),
      min_eq_right (show 2*z-2 ≤ 1 by linarith),max_eq_left (by linarith)]
    grind
  rcases le_total z (3/2) with h2|h2
  · rw [min_eq_left (show 1 ≤ min (2*z) (4-2*z) by rw [le_min_iff]; constructor <;> linarith),
      min_eq_right (show 2*z-2 ≤ 1 by linarith),max_eq_right (by linarith)]
    grind
  · rw [min_eq_right (show 4-2*z ≤ 2*z by linarith),min_eq_right (show 4-2*z ≤ 1 by linarith),
      min_eq_left (show 1 ≤ 2*z-2 by linarith),max_eq_right (by linarith)]
    grind
theorem compact_refl : CompactSpace (Reflected (F K L)) := by
  haveI := compact_w K L
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ.prod (isCompact_Icc (a := (-1 : J → ℝ)) (b := 1))).of_isClosed_subset
  · apply closed_all
    intro i
    have ca : Continuous (fun m : W K L × (J → ℝ) => m.1.val.2 i) := by fun_prop
    have cb : Continuous (fun m : W K L × (J → ℝ) => |m.2 i|) := by fun_prop
    have c1 : Continuous (fun _ : W K L × (J → ℝ) => (1:ℝ)) := continuous_const
    exact ((isClosed_eq ca c1).inter (isClosed_le cb c1)).union (isClosed_eq cb c1)
  · intro m hm
    have h (i : J) : |m.2 i| ≤ 1 := (hm i).elim And.right le_of_eq
    exact ⟨trivial,fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
theorem model : Nonempty (Reflected (F K L) ≃ₜ body K (chains L)) := by
  classical
  let f : Reflected (F K L) → body K (chains L) := fun m =>
    ⟨(m.val.1.val.1,fun i => ht (m.val.1.val.2 i) (m.val.2 i)),by
      let w := m.val.1
      have H (i) := height _ _ (w.property.2.1 i) (m.property i)
      refine ⟨w.property.1,fun i => (H i).1,?_⟩
      intro t hn he v hv
      have n (i) (hi : i ∈ t) : w.val.2 i ≠ 0 := (H i).2.1.mpr ((he i).mp hi)
      exact ⟨hn,fun i hi => w.property.2.2.1 i (n i hi) _ hv,
        fun i hi j hj => w.property.2.2.2 i (n i hi) j (n j hj)⟩⟩
  let g : body K (chains L) → Reflected (F K L) := fun p =>
    ⟨(⟨(p.val.1,fun i => depth (p.val.2 i)),by
        let t := Finset.univ.filter fun i => 0 < p.val.2 i ∧ p.val.2 i < 2
        have e (i) : i ∈ t ↔ 0 < p.val.2 i ∧ p.val.2 i < 2 := by simp [t]
        have n (i) (h : depth (p.val.2 i) ≠ 0) : i ∈ t :=
          (e i).mpr ((depth_spec _ (p.property.2.1 i)).2.1.mp h)
        refine ⟨p.property.1,fun i => (depth_spec _ (p.property.2.1 i)).1,?_,?_⟩
        · intro i hi v hv
          exact (p.property.2.2 t ⟨i,n _ hi⟩ e _ hv).2.1 i (n _ hi)
        · intro i hi j hj
          have hv : ∃ v, p.val.1 v ≠ 0 := by
            by_contra! h
            have a := p.property.1.2.1
            simp [h] at a
          obtain ⟨v,hv⟩ := hv
          exact (p.property.2.2 t ⟨i,n _ hi⟩ e _ hv).2.2 i (n _ hi) j (n _ hj)⟩,
      fun i => side (p.val.2 i)),fun i => (depth_spec _ (p.property.2.1 i)).2.2.1⟩
  have c : Continuous f := by
    unfold f ht
    fun_prop
  have l : Function.LeftInverse g f := by
    intro m
    have H (i) := height _ _ (m.val.1.property.2.1 i) (m.property i)
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (funext fun i => (H i).2.2.1)))
      (funext fun i => (H i).2.2.2))
  have r : Function.RightInverse g f := fun p => Subtype.ext (Prod.ext rfl
    (funext fun i => (depth_spec _ (p.property.2.1 i)).2.2.2))
  haveI : CompactSpace (Reflected (F K L)) := compact_refl
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := ⟨f,g,l,r⟩) c⟩
theorem equiv_base (K : Cx V) (L : J → Finset V) :
    Nonempty (ContinuousMap.HomotopyEquiv (W K L) K.space) := by
  obtain ⟨e⟩ := section_eq (K := K) (L := L) (s := ∅) (by simp)
  let f : W K L ≃ₜ fixed K L ∅ :=
    { toFun := fun w => ⟨w,by simp [fixed]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_subtype_val }
  let g : K.space ≃ₜ common K L ∅ :=
    { toFun := fun x => ⟨x,by simp [common]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_subtype_val }
  exact ⟨(f.toHomotopyEquiv.trans e).trans g.symm.toHomotopyEquiv⟩
theorem pc {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] (u : ContinuousMap.HomotopyEquiv A B) : PathConnectedSpace B := by
  refine ⟨⟨u (Classical.arbitrary A)⟩,fun x y => ?_⟩
  have h (a : B) : Joined (u (u.invFun a)) a := ⟨u.right_inv.some.evalAt a⟩
  exact (h x).symm.trans (((PathConnectedSpace.joined (u.invFun x) (u.invFun y)).map
    u.continuous).trans (h y))
theorem pair_le {i j : J} (h : (F K L i ∩ F K L j).Nonempty) : i ≤ j ∨ j ≤ i := by
  obtain ⟨w,hi,hj⟩ := h
  exact w.property.2.2.2 i ((show w.val.2 i = 1 from hi).trans_ne one_ne_zero) j ((show w.val.2 j = 1 from hj).trans_ne one_ne_zero)
set_option maxHeartbeats 1300000 in
theorem reflected (hl : Monotone L) (hf : ∀ i, L i ∈ K.faces)
    [PathConnectedSpace K.space] (ha : HigherHomotopyTrivial K.space) :
    PathConnectedSpace (Reflected (F K L)) ∧ HigherHomotopyTrivial (Reflected (F K L)) := by
  classical
  obtain ⟨e⟩ := equiv_base K L
  haveI := pc e.symm
  let o := Classical.arbitrary (W K L)
  have hp := Sheets58460.cover (o := o) (good K L)
  have sur : Function.Surjective (Sheets58460.Pt.x (o := o)) :=
    fun y => ⟨⟨y, .mk (PathConnectedSpace.somePath o y)⟩,rfl⟩
  haveI := Sheets58460.simply o (good K L)
  have hz := WeaklyContractible.of_higherHomotopyTrivial
    (HigherHomotopyTrivial.of_isCoveringMap_base hp (HigherHomotopyTrivial.of_homotopyEquiv e.symm ha))
  haveI ci (i : J) : ContractibleSpace (F K L i) := by
    have e : (⋂ j ∈ ({i} : Finset J), F K L j) = F K L i := by ext w; simp
    have h := ctr hl hf (Finset.singleton_nonempty i) (by simp)
    rwa [e] at h
  refine aspherical_reflected hp sur hz local_f
    (fun i => isPathConnected_iff_pathConnectedSpace.mpr inferInstance) ?_ ?_
  · intro s hs h
    haveI := ctr hl hf hs (fun i hi j hj => pair_le (K := K) (L := L) (by
      obtain ⟨x,hx⟩ := h
      rw [mem_iInter₂] at hx
      exact ⟨x,hx i hi,hx j hj⟩))
    have hc := WeaklyContractible.of_higherHomotopyTrivial_coe
      (HigherHomotopyTrivial.of_contractible (⋂ j ∈ s, F K L j))
    exact fun ι _ f c m _ => hc.2 ι f c m
  · rintro s ⟨i,hi⟩ hm
    refine ⟨i,hi,?_⟩
    intro t ht hit
    haveI := ctr hl hf ⟨i,hit⟩ (fun j hj k hk => pair_le (hm j (ht hj) k (ht hk)))
    have hc : IsPathConnected (⋂ j ∈ t, F K L j) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    refine ⟨hc.nonempty,?_⟩
    intro x hx y hy γ hγ
    obtain ⟨δ,hδ⟩ := hc.joinedIn x hx y hy
    have sub : (⋂ j ∈ t, F K L j) ⊆ F K L i := fun _ h => mem_iInter₂.mp h i hit
    exact ⟨δ,hδ,Sheets58460.inside (U := F K L i) (by unfold IsSimplyConnected; infer_instance)
      (sub hx) (sub hy) γ δ hγ (fun u => sub (hδ u))⟩
theorem body_asph (hl : Monotone L) (hf : ∀ i, L i ∈ K.faces)
    [PathConnectedSpace K.space] (ha : HigherHomotopyTrivial K.space) :
    CompactSpace (body K (chains L)) ∧ PathConnectedSpace (body K (chains L)) ∧
      HigherHomotopyTrivial (body K (chains L)) := by
  obtain ⟨e⟩ := model (K := K) (L := L)
  obtain ⟨hp,hasp⟩ := reflected hl hf ha
  haveI : CompactSpace (Reflected (F K L)) := compact_refl
  exact ⟨e.compactSpace,pc e.toHomotopyEquiv,
    HigherHomotopyTrivial.of_homotopyEquiv e.toHomotopyEquiv hasp⟩
end
end DavisChamber
theorem davisTopology : DavisConstruction.H3 := by
  intro V _ K J _ _ L hl hf S B hc ha
  haveI : PathConnectedSpace (SmoothCAT.Cx.space K) := hc
  obtain ⟨c,p,h⟩ := DavisChamber.body_asph (K := K) hl hf (fun n hn x => ha x n hn)
  exact ⟨c,p,fun x n hn => h n hn x⟩
end

-- 提升到原空间所在的全域，构造光滑黎曼度量。
section
open Topology CategoryTheory Bundle
open scoped Manifold ContDiff
noncomputable section
universe u v

namespace Davis58460
open OMA.S_mo_58460

section Metric
open Set Manifold Trivialization
variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def forms : Set (V →L[ℝ] V →L[ℝ] ℝ) :=
  {g | (∀ v w, g v w = g w v) ∧
    ∃ (e : V ≃L[ℝ] F) (c : ℝ), 0 < c ∧ ∀ v, c * ‖e v‖ ^ 2 ≤ g v v}

private theorem forms_convex : Convex ℝ (forms (V := V) F) := by
  rintro g ⟨sg, e, c, hc, gc⟩ h ⟨sh, f, d, hd, hd'⟩ a b ha hb hab
  constructor
  · intro v w
    change a * g v w + b * h v w = a * g w v + b * h w v
    rw [sg, sh]
  · by_cases ha' : 0 < a
    · refine ⟨e, a*c, mul_pos ha' hc, fun v ↦ ?_⟩
      change a*c*‖e v‖^2 ≤ a * g v v + b * h v v
      rw [mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (gc v) ha)
        (mul_nonneg hb ((mul_nonneg hd.le (sq_nonneg _)).trans (hd' v)))
    · have ha0 := le_antisymm (not_lt.mp ha') ha
      rw [ha0, zero_add] at hab
      refine ⟨f, d, hd, fun v ↦ ?_⟩
      change d*‖f v‖^2 ≤ a * g v v + b * h v v
      rw [ha0, hab, zero_mul, zero_add, one_mul]
      exact hd' v

private theorem forms_pos {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : g ∈ forms F) (v : V) (hv : v ≠ 0) :
    0 < g v v := by
  obtain ⟨e, c, hc, he⟩ := hg.2
  exact (mul_pos hc (pow_pos (norm_pos_iff.mpr (e.map_ne_zero_iff.mpr hv)) _)).trans_le (he v)

private theorem forms_bounded {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : g ∈ forms F) :
    Bornology.IsVonNBounded ℝ {v | g v v < 1} := by
  obtain ⟨e, c, hc, he⟩ := hg.2
  have hball : Bornology.IsVonNBounded ℝ (Metric.closedBall (0 : F) (Real.sqrt (1 / c))) :=
    (NormedSpace.isVonNBounded_iff ℝ).2 Metric.isBounded_closedBall
  apply (hball.image (e.symm : F →L[ℝ] V)).subset
  intro v hv
  refine ⟨e v, ?_, e.symm_apply_apply v⟩
  rw [mem_closedBall_zero_iff]
  have ht : ‖e v‖ ^ 2 ≤ 1 / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (he v).trans (le_of_lt hv)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ht)

variable {B : Type*} [TopologicalSpace B] (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

set_option maxHeartbeats 800000 in
private theorem local_form (i x : B) (hx : x ∈ (trivializationAt F E i).baseSet) :
    (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) i).symm x
      (innerSL ℝ) ∈ forms F := by
  let ψ := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) i
  let g := ψ.symm x (innerSL ℝ)
  let e := (trivializationAt F E i).continuousLinearEquivAt ℝ x hx
  have hx' : x ∈ ψ.baseSet := by
    exact ⟨hx, hx, show x ∈ (trivializationAt ℝ (Trivial B ℝ) i).baseSet from by
      simp [Trivial.fiberBundle_trivializationAt']⟩
  have coor : ∀ v w : F, g (e.symm v) (e.symm w) = inner ℝ v w := by
    intro v w
    have ht := congrArg (fun p ↦ p.2 v w) (ψ.apply_mk_symm hx' (innerSL ℝ))
    change ContinuousLinearMap.inCoordinates F E (F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] ℝ)
      i x i x g v w = inner ℝ v w at ht
    rw [inCoordinates_apply_eq₂ hx hx (by simp [Trivial.fiberBundle_trivializationAt'])] at ht
    simpa [e, symm_continuousLinearEquivAt_eq, symmL_apply, hx,
      Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization] using ht
  have val (u v : E x) : g u v = inner ℝ (e u) (e v) := by
    simpa only [e.symm_apply_apply] using coor (e u) (e v)
  change g ∈ forms F
  refine ⟨fun v w ↦ ?_, e, 1, zero_lt_one, fun v ↦ ?_⟩
  · rw [val, val, real_inner_comm]
  · rw [val, real_inner_self_eq_norm_sq, one_mul]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [ChartedSpace A B] [IsManifold 𝓘(ℝ, A) ∞ B] [T2Space B] [SigmaCompactSpace B]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, A)]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1600000 in
theorem metric_exists :
    Nonempty (ContMDiffRiemannianMetric 𝓘(ℝ, A) ∞ F E) := by
  let W := F →L[ℝ] F →L[ℝ] ℝ
  let V := fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ
  have h := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, A)
    (M := B) (n := ⊤) (F_fiber := F →L[ℝ] F →L[ℝ] ℝ)
    (fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ)
    (fun b ↦ forms (V := E b) F) (fun b ↦ forms_convex F)
  suffices H : ∃ s : Cₛ^∞⟮𝓘(ℝ, A); W, V⟯, ∀ b, s b ∈ forms F by
    obtain ⟨s, hs⟩ := H
    exact ⟨⟨s, fun b ↦ (hs b).1, fun b ↦ forms_pos F (hs b),
      fun b ↦ forms_bounded F (hs b), s.contMDiff⟩⟩
  apply h
  intro i
  let ψ := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun b ↦ E b →L[ℝ] E b →L[ℝ] ℝ) i
  let U := (trivializationAt F E i).baseSet
  have hu : IsOpen U := (trivializationAt F E i).open_baseSet
  have sub : U ⊆ ψ.baseSet := by
    intro x hx
    exact ⟨hx, hx, show x ∈ (trivializationAt ℝ (Trivial B ℝ) i).baseSet from by
      simp [Trivial.fiberBundle_trivializationAt']⟩
  refine ⟨U, hu.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' i),
    fun b ↦ ψ.symm b (innerSL ℝ), ?_, fun b hb ↦ local_form F E i b hb⟩
  apply (ψ.contMDiffOn_section_iff hu sub).mpr
  let g₀ : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hc : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ (fun _ : B ↦ g₀) U :=
    contMDiffOn_const
  refine hc.congr ?_
  intro x hx
  exact congrArg Prod.snd (ψ.apply_mk_symm (sub hx) g₀)

end Metric

section Cover
open scoped unitInterval Topology.Homotopy
open Set

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem asp_iff :
    Aspherical X ↔ ∀ (n : ℕ), 2 ≤ n → ∀ (x : X) (f : Ω^ (Fin n) X x),
      f.1.HomotopicRel (.const _ x) (Cube.boundary (Fin n)) := by
  constructor
  · intro h n hn x f
    exact Quotient.exact (@Subsingleton.elim _ (h x n hn) ⟦f⟧ ⟦GenLoop.const⟧)
  · intro h x n hn
    constructor
    rintro ⟨f⟩ ⟨g⟩
    exact Quotient.sound ((h n hn x f).trans (h n hn x g).symm)

theorem aspherical_cover {p : Y → X} (hp : IsCoveringMap p) (hX : Aspherical X) :
    Aspherical Y := by
  rw [asp_iff] at *
  intro n hn y g
  have h0 : (0 : Fin n → I) ∈ Cube.boundary (Fin n) :=
    ⟨⟨0, by omega⟩, Or.inl rfl⟩
  apply (hp.homotopicRel_iff_comp ⟨0, h0, g.2 0 h0⟩).mpr
  exact hX n hn (p y) ⟨(⟨p, hp.continuous⟩ : C(Y, X)).comp g.1, fun a ha ↦ congrArg p (g.2 a ha)⟩

end Cover

open Set
def HasSmoothStructure (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M

theorem HasSmoothStructure.of_homeomorph {n : ℕ} {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    (h : HasSmoothStructure n Q) (g : P ≃ₜ Q) : HasSmoothStructure n P := by
  obtain ⟨cQ, mQ⟩ := h
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) P :=
    { atlas := {e | ∃ c ∈ atlas (EuclideanSpace ℝ (Fin n)) Q, e = g.toOpenPartialHomeomorph.trans c}
      chartAt := fun x => g.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin n)) (g x))
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_univ x, mem_chart_source (EuclideanSpace ℝ (Fin n)) (g x)⟩
      chart_mem_atlas := fun x =>
        ⟨chartAt (EuclideanSpace ℝ (Fin n)) (g x), chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (g x), rfl⟩ }
  refine ⟨cs, isManifold_of_contDiffOn (𝓡 n) ∞ P ?_⟩
  rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  have k : ContDiffOn ℝ ∞ ((𝓡 n) ∘ (c.symm ≫ₕ c') ∘ (𝓡 n).symm)
      ((𝓡 n).symm ⁻¹' (c.symm ≫ₕ c').source ∩ range (𝓡 n)) :=
    (mem_groupoid_of_pregroupoid.1 ((contDiffGroupoid ∞ (𝓡 n)).compatible hc hc')).1
  refine ContDiffOn.congr (k.mono fun z hz => ⟨?_, hz.2⟩) fun z _ => ?_
  · have h := hz.1
    rw [mem_preimage, OpenPartialHomeomorph.trans_source] at h ⊢
    have h1 : (𝓡 n).symm z ∈ (g.toOpenPartialHomeomorph.trans c).target := h.1
    have h2 : (g.toOpenPartialHomeomorph.trans c).symm ((𝓡 n).symm z) ∈
        (g.toOpenPartialHomeomorph.trans c').source := h.2
    rw [OpenPartialHomeomorph.trans_target] at h1
    rw [OpenPartialHomeomorph.trans_source] at h2
    have h3 : g (g.symm (c.symm ((𝓡 n).symm z))) ∈ c'.source := h2.2
    rw [g.apply_symm_apply] at h3
    exact ⟨h1.1, h3⟩
  · change c' (g (g.symm (c.symm ((𝓡 n).symm z)))) = c' (c.symm ((𝓡 n).symm z))
    rw [g.apply_symm_apply]
end Davis58460
open Davis58460
set_option maxHeartbeats 1200000 in
theorem davisMetric (_X : Type u) : DavisConstruction.H4.{u} := by
  intro d M _ _ _ _ c m h
  refine ⟨ULift.{u} M, inferInstance, ?_⟩
  let e : ULift.{u} M ≃ₜ M := Homeomorph.ulift
  haveI : CompactSpace (ULift.{u} M) := e.symm.compactSpace
  haveI : T2Space (ULift.{u} M) := e.symm.t2Space
  haveI : PathConnectedSpace (ULift.{u} M) := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨cN,mN⟩ := HasSmoothStructure.of_homeomorph (n := d) ⟨c,m⟩ e
  refine ⟨cN,mN,inferInstance,inferInstance,
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) _,
    inferInstance,metric_exists _ (fun p : ULift.{u} M ↦ TangentSpace (𝓡 d) p),?_,⟨e⟩⟩
  exact aspherical_cover (isLocalHomeomorph_iff_isCoveringMap.mp e.isLocalHomeomorph) h
end
end

-- 投影和零截面给出同伦收缩，从而得到基本群上的单射。
open Topology DavisConstruction
set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_58460.main := by
  intro X _ _ _ _ _ hd ha
  obtain ⟨V,ft,K,hS,haS,⟨e⟩⟩ := davisSimplices X hd ha
  let S : Set (V → ℝ) :=
      {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ K.faces, ∀ v, x v ≠ 0 → v ∈ s}
  haveI : Nonempty V := by
    obtain ⟨x,hx⟩ := (inferInstance : Nonempty S)
    by_contra! h
    simpa using hx.2.1
  obtain ⟨J,ftJ,ord,L,hL,hK,d,c,m⟩ := davisFan V K
  let B : Set ((V → ℝ) × (J → ℝ)) :=
      {p | p.1 ∈ S ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2) ∧
        ∀ t : Finset J, t.Nonempty → (∀ i, i ∈ t ↔ 0 < p.2 i ∧ p.2 i < 2) →
          ∀ v, p.1 v ≠ 0 → t.Nonempty ∧ (∀ i ∈ t, v ∈ L i) ∧
            ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i}
  obtain ⟨hc,hp,hb⟩ := davisTopology V K J L hL hK hS haS
  obtain ⟨N,t,cN,mN,hcN,htN,hscN,hpN,gm,haN,⟨g⟩⟩ := davisMetric X d B hb
  let i : C(S,B) := ⟨fun x => ⟨(x.val,0),x.property,fun i => ⟨le_rfl,by norm_num⟩,by
    rintro s ⟨i,hi⟩ h
    exact (lt_irrefl _ ((h i).mp hi).1).elim⟩,by fun_prop⟩
  let r : C(B,S) := ⟨fun y => ⟨y.val.1,y.property.1⟩,by fun_prop⟩
  let f := ((⟨g.symm,g.symm.continuous⟩ : C(B,N)).comp i).comp e.toFun
  let q := e.invFun.comp (r.comp (⟨g,g.continuous⟩ : C(N,B)))
  have he : q.comp f = e.invFun.comp e.toFun := by
    apply ContinuousMap.ext
    intro z
    change e.invFun (r (g (g.symm (i (e z))))) = e.invFun (e z)
    rw [g.apply_symm_apply]
    rfl
  let x := Classical.arbitrary X
  refine ⟨d,N,t,cN,mN,hcN,htN,hscN,hpN,gm,haN,f,x,injective_of_homotopy_retract f q ?_ x⟩
  rw [he]
  exact e.left_inv
