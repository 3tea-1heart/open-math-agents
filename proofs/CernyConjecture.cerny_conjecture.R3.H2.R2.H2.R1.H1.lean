import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1

-- Step CernyConjecture.cerny_conjecture.R3.H2.R2.H2.R1.H1: hypothesis H1 of reduction CernyConjecture.cerny_conjecture.R3.H2.R2.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/399534
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d86f59107803e37fd8d957c08a8d37e7ea4b3dbb/proofs/CernyConjecture.shitov_upper_bound.lean
-- Credit: @amp2600 (Pin–Frankl portion of the Shitov proof)
-- Credit: @antonborisov571 (original cerny-lean lemmas)
-- This excerpt retains the automaton definitions, compression bound
-- and original notice. Later sections and the asymptotic result are omitted.
-- The adapter below proves the quotient bound directly.

/-!
The finite bound below is adapted from Anton Borisov’s cerny-lean, revision
cce904976550e15a378a13e424f2bf3ca7eea9c2, with permission under Apache-2.0.
https://github.com/antonborisov571/cerny-lean/tree/cce904976550e15a378a13e424f2bf3ca7eea9c2/Cerny

The retained material comes from Defs.lean, Combinatorial.lean,
AdditionalClasses.lean and SubPinFrankl.lean. This port restates the
image-cardinality lemma from SmallCases.lean using a Mathlib theorem,
adjusts the proof for the pinned Mathlib and connects the finite bound
to the upstream DFA type and uniform little-o claim.

The mathematical result is due to Yaroslav Shitov, An improvement to a
recent upper bound for synchronizing words of finite automata, J. Autom.
Lang. Comb. 24 (2019), 367–373. https://arxiv.org/abs/1901.06542
-/

--                                  Apache License
--                            Version 2.0, January 2004
--                         http://www.apache.org/licenses/
--
--    TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION
--
--    1. Definitions.
--
--       "License" shall mean the terms and conditions for use, reproduction,
--       and distribution as defined by Sections 1 through 9 of this document.
--
--       "Licensor" shall mean the copyright owner or entity authorized by
--       the copyright owner that is granting the License.
--
--       "Legal Entity" shall mean the union of the acting entity and all
--       other entities that control, are controlled by, or are under common
--       control with that entity. For the purposes of this definition,
--       "control" means (i) the power, direct or indirect, to cause the
--       direction of the management or policies of such entity, whether by
--       contract or otherwise, or (ii) ownership of fifty percent (50%) or
--       more of the outstanding shares, or (iii) beneficial ownership of
--       such entity.
--
--       "You" (or "Your") shall mean an individual or Legal Entity
--       exercising permissions granted by this License.
--
--       "Source" form shall mean the preferred form for making modifications,
--       including but not limited to software source code, documentation
--       source, and configuration files.
--
--       "Object" form shall mean any form resulting from mechanical
--       transformation or translation of a Source form, including but
--       not limited to compiled object code, generated documentation,
--       and conversions to other media types.
--
--       "Work" shall mean the work of authorship, whether in Source or
--       Object form, made available under the License, as indicated by a
--       copyright notice that is included in or attached to the work
--       (an example is provided in the Appendix below).
--
--       "Derivative Works" shall mean any work, whether in Source or Object
--       form, that is based on (or derived from) the Work and for which the
--       editorial revisions, annotations, elaborations, or other modifications
--       represent, as a whole, an original work of authorship. For the purposes
--       of this License, Derivative Works shall not include works that remain
--       separable from, or merely link (or bind) by name to the interfaces of,
--       the Work and Derivative Works thereof.
--
--       "Contribution" shall mean any work of authorship, including
--       the original version of the Work and any modifications or additions
--       to that Work or Derivative Works thereof, that is intentionally
--       submitted to Licensor for inclusion in the Work by the copyright owner
--       or by an individual or Legal Entity authorized to submit on behalf of
--       the copyright owner. For the purposes of this definition, "submitted"
--       means any form of electronic, verbal, or written communication sent
--       to the Licensor or its representatives, including but not limited to
--       communication on electronic mailing lists, source code hosting systems,
--       and issue tracking systems that are managed by, or on behalf of, the
--       Licensor for the purpose of discussing and improving the Work, but
--       excluding communication that is conspicuously marked or otherwise
--       designated in writing by the Licensor as "Not a Contribution."
--
--       "Contributor" shall mean Licensor and any individual or Legal Entity
--       authorized to submit on behalf of the Work and whose Contribution has
--       been received by Licensor and subsequently incorporated within the Work.
--
--    2. Grant of Copyright License. Subject to the terms and conditions of
--       this License, each Contributor hereby grants to You a perpetual,
--       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
--       copyright license to reproduce, prepare Derivative Works of,
--       publicly display, publicly perform, sublicense, and distribute the
--       Work and such Derivative Works in Source or Object form.
--
--    3. Grant of Patent License. Subject to the terms and conditions of
--       this License, each Contributor hereby grants to You a perpetual,
--       worldwide, non-exclusive, no-charge, royalty-free, irrevocable
--       (except as stated in this section) patent license to make, have made,
--       use, offer to sell, sell, import, and otherwise transfer the Work,
--       where such license applies only to those patent claims licensable
--       by such Contributor that are necessarily infringed by their
--       Contribution(s) alone or by combination of their Contribution(s)
--       with the Work to which such Contribution(s) was submitted. If You
--       institute patent litigation against any entity (including a
--       cross-claim or counterclaim in a lawsuit) alleging that the Work
--       or a Contribution incorporated within the Work constitutes direct
--       or contributory patent infringement, then any patent licenses
--       granted to You under this License for this Work shall terminate
--       as of the date such litigation is filed.
--
--    4. Redistribution. You may reproduce and distribute copies of the
--       Work or Derivative Works thereof in any medium, with or without
--       modifications, and in Source or Object form, provided that You
--       meet the following conditions:
--
--       (a) You must give any other recipients of the Work or
--           Derivative Works a copy of this License; and
--
--       (b) You must cause any modified files to carry prominent notices
--           stating that You changed the files; and
--
--       (c) You must retain, in the Source form of any Derivative Works
--           that You distribute, all copyright, patent, trademark, and
--           attribution notices from the Source form of the Work,
--           excluding those notices that do not pertain to any part of
--           the Work; and
--
--       (d) If the Work includes a "NOTICE" text file as part of its
--           distribution, then any Derivative Works that You distribute must
--           include a readable copy of the attribution notices contained
--           within such NOTICE file, excluding those notices that do not
--           pertain to any part of the Work, in at least one of the
--           following places: within a NOTICE text file distributed
--           as part of the Work; within a text file or other documentation
--           provided along with the Work; or, within a display generated
--           by the Derivative Works, if and wherever such third-party notices
--           are normally distributed. The contents of the NOTICE file are
--           for informational purposes only and do not modify the License. You
--           may add Your own copyright notice to Your own Derivative Works
--           and may provide additional or different licensing terms and
--           notice requirements for the Derivative Works, provided that Your
--           use, reproduction, and distribution of Your own Derivative Works
--           are otherwise in compliance with the License.
--
--    5. Submission of Contributions. Unless You explicitly state otherwise,
--       any Contribution intentionally submitted for inclusion in the Work
--       by You to Licensor shall be under the terms and conditions of
--       this License, without any additional terms or conditions.
--       Notwithstanding the above, nothing herein shall supersede or modify
--       the terms of any separate license agreement that You may have
--       executed with Licensor with respect to such Contribution.
--
--    6. Trademarks. This License does not grant permission to use the trade
--       names, trademarks, service marks, or product names of the Licensor,
--       except as required for reasonable and factual attribution of the
--       Work and for reproducing the contents of the NOTICE file.
--
--    7. Disclaimer of Warranty. Unless required by applicable law or
--       agreed to in writing, Licensor provides the Work (and each
--       Contributor provides its Contribution) on an "AS IS" BASIS,
--       WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
--       implied, including, without limitation, any warranties or conditions
--       of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
--       PARTICULAR PURPOSE. You are solely responsible for determining the
--       interest or appropriateness of using or redistributing the Work and
--       assume any risks associated with Your exercise of permissions under
--       this License.
--
--    8. Limitation of Liability. In no event and under the terms of any
--       legal theory, whether in tort (including negligence), contract,
--       or otherwise, unless required by applicable law (such as deliberate
--       and grossly negligent acts) or agreed to in writing, shall any
--       Contributor be liable to You for damages, including any direct,
--       indirect, special, incidental, or consequential damages of any
--       character arising as a result of this License or out of the use or inability
--       to use the Work (including but not limited to damages for loss of
--       goodwill, work stoppage, computer failure or malfunction, or any
--       and all other commercial damages or losses), even if such Contributor
--       has been advised of the possibility of such damages.
--
--    9. Accepting Warranty or Liability. While redistributing the Work or
--       Derivative Works thereof, You may choose to offer, and legally
--       accept, additional terms and conditions, and/or charge a fee
--       for support, warranty, or indemnity obligations consistent with
--       this License. However, in accepting such obligations, You may act
--       only on Your own behalf and on Your own responsibility, and not
--       on behalf of any other Contributor, and only if You agree to indemnify,
--       defend, and hold each Contributor harmless for any liability
--       incurred by, or claims associated with, such Contributor.
--
--    END OF TERMS AND CONDITIONS
--
--    APPENDIX: How to apply the Apache License to your work.
--
--       To apply the Apache License to your work, attach the following
--       boilerplate notice, with the fields enclosed by brackets "[]"
--       replaced with your own identifying information. (Don't include
--       the brackets!)  The text should be enclosed in the appropriate
--       comment syntax for the file. We also recommend that a file or
--       class name and a description of the file should be included on the
--       same line as the "same page" as the copyright notice for easier
--       identification within third-party archives.
--
--    Copyright 2026 Anton Borisov
--
--    Licensed under the Apache License, Version 2.0 (the "License");
--    you may not use this file except in compliance with the License.
--    You may obtain a copy of the License at
--
--        http://www.apache.org/licenses/LICENSE-2.0
--
--    Unless required by applicable law or agreed to in writing, software
--    distributed under the License is distributed on an "AS IS" BASIS,
--    WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--    See the License for the specific language governing permissions and
--    limitations under the License.

namespace Cerny

universe u v

/-- A deterministic finite (semi)automaton with state set `Q` and input alphabet `α`. -/
structure DFA (Q : Type u) (α : Type v) where
  /-- Transition function: `step q a` is the state reached from `q` on input letter `a`. -/
  step : Q → α → Q

namespace DFA

variable {Q : Type u} {α : Type v}

/- ### Word evaluation -/

/-- Evaluate a word `w` starting from state `q` by folding transitions from left to right. -/
def eval (A : DFA Q α) (q : Q) (w : List α) : Q :=
  w.foldl A.step q

@[simp]
theorem eval_nil (A : DFA Q α) (q : Q) : A.eval q [] = q :=
  rfl

@[simp]
theorem eval_cons (A : DFA Q α) (q : Q) (a : α) (w : List α) :
    A.eval q (a :: w) = A.eval (A.step q a) w :=
  rfl

@[simp]
theorem eval_singleton (A : DFA Q α) (q : Q) (a : α) : A.eval q [a] = A.step q a :=
  rfl

@[simp]
theorem eval_append (A : DFA Q α) (q : Q) (u v : List α) :
    A.eval q (u ++ v) = A.eval (A.eval q u) v := by
  simp [eval, List.foldl_append]

theorem eval_replicate (A : DFA Q α) (q : Q) (n : ℕ) (a : α) :
    A.eval q (List.replicate n a) = (fun x => A.step x a)^[n] q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, eval_cons, ih, Function.iterate_succ_apply]

/- ### Forward images and backward preimages -/

/-- Forward image of a finite set of states `S` under word `w`. -/
def image [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) : Finset Q :=
  S.image (fun q => A.eval q w)

/-- Backward preimage of a finite set of states `S` under word `w`. -/
def preimage [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) : Finset Q :=
  Finset.univ.filter (fun q => A.eval q w ∈ S)

@[simp]
theorem mem_image [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) (q : Q) :
    q ∈ A.image S w ↔ ∃ p ∈ S, A.eval p w = q :=
  Finset.mem_image

@[simp]
theorem image_nil [DecidableEq Q] (A : DFA Q α) (S : Finset Q) :
    A.image S [] = S := by
  simp [image]

@[simp]
theorem image_append [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (u v : List α) :
    A.image S (u ++ v) = A.image (A.image S u) v := by
  ext q
  simp only [mem_image, eval_append]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨A.eval p u, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩

theorem image_cons [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (a : α) (w : List α) :
    A.image S (a :: w) = A.image (A.image S [a]) w := by
  simpa using A.image_append S [a] w

@[simp]
theorem image_empty [DecidableEq Q] (A : DFA Q α) (w : List α) :
    A.image ∅ w = ∅ := by
  simp [image]

@[simp]
theorem image_singleton [DecidableEq Q] (A : DFA Q α) (q : Q) (w : List α) :
    A.image {q} w = {A.eval q w} := by
  simp [image]

theorem image_mono [DecidableEq Q] (A : DFA Q α) {S T : Finset Q} (h : S ⊆ T) (w : List α) :
    A.image S w ⊆ A.image T w :=
  Finset.image_subset_image h

theorem card_image_le [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) :
    (A.image S w).card ≤ S.card :=
  Finset.card_image_le

@[simp]
theorem mem_preimage [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α)
    (q : Q) : q ∈ A.preimage S w ↔ A.eval q w ∈ S := by
  simp [preimage]

@[simp]
theorem preimage_nil [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) :
    A.preimage S [] = S := by
  ext q
  simp

@[simp]
theorem preimage_append [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (u v : List α) :
    A.preimage S (u ++ v) = A.preimage (A.preimage S v) u := by
  ext q
  simp

theorem preimage_cons [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (a : α)
    (w : List α) : A.preimage S (a :: w) = A.preimage (A.preimage S w) [a] := by
  ext q
  simp

@[simp]
theorem preimage_empty [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α) :
    A.preimage ∅ w = ∅ := by
  ext q
  simp

@[simp]
theorem preimage_univ [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α) :
    A.preimage Finset.univ w = Finset.univ := by
  ext q
  simp

theorem preimage_mono [Fintype Q] [DecidableEq Q] (A : DFA Q α) {S T : Finset Q} (h : S ⊆ T)
    (w : List α) : A.preimage S w ⊆ A.preimage T w := by
  intro q hq
  simp only [mem_preimage] at hq ⊢
  exact h hq

theorem preimage_union [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S T : Finset Q) (w : List α) :
    A.preimage (S ∪ T) w = A.preimage S w ∪ A.preimage T w := by
  ext q
  simp

theorem preimage_inter [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S T : Finset Q) (w : List α) :
    A.preimage (S ∩ T) w = A.preimage S w ∩ A.preimage T w := by
  ext q
  simp

theorem preimage_compl [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) :
    A.preimage Sᶜ w = (A.preimage S w)ᶜ := by
  ext q
  simp

theorem image_subset_iff_subset_preimage [Fintype Q] [DecidableEq Q] (A : DFA Q α)
    (S T : Finset Q) (w : List α) : A.image S w ⊆ T ↔ S ⊆ A.preimage T w := by
  simp [Finset.subset_iff]

theorem card_preimage_eq_sum_singleton [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q)
    (w : List α) : (A.preimage S w).card = ∑ q ∈ S, (A.preimage {q} w).card := by
  have h : A.preimage S w = S.biUnion (fun q => A.preimage {q} w) := by
    ext p
    simp
  rw [h, Finset.card_biUnion]
  intro q₁ _ q₂ _ hne
  change Disjoint (A.preimage {q₁} w) (A.preimage {q₂} w)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [mem_preimage, Finset.mem_singleton] at hp₁ hp₂
  exact hne (hp₁.symm.trans hp₂)

theorem sum_card_preimage_singleton [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α) :
    ∑ q : Q, (A.preimage {q} w).card = Fintype.card Q := by
  rw [← card_preimage_eq_sum_singleton, preimage_univ, Finset.card_univ]

/- ### Synchronizing words and reset threshold -/

/-- A word `w` is a synchronizing (reset) word for `A` if it sends every state to the same state. -/
def IsSyncWord (A : DFA Q α) (w : List α) : Prop :=
  ∃ q₀ : Q, ∀ q : Q, A.eval q w = q₀

theorem IsSyncWord.nonempty {A : DFA Q α} {w : List α} (hw : A.IsSyncWord w) : Nonempty Q :=
  let ⟨q₀, _⟩ := hw
  ⟨q₀⟩

theorem isSyncWord_iff_card_image_univ_eq_one [Fintype Q] [DecidableEq Q] (A : DFA Q α)
    (w : List α) : A.IsSyncWord w ↔ (A.image Finset.univ w).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨q₀, hq₀⟩
    refine ⟨q₀, ?_⟩
    ext q
    simp only [mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨p, hp⟩ => hp.symm.trans (hq₀ p), fun h => ⟨q₀, (hq₀ q₀).trans h.symm⟩⟩
  · rintro ⟨q₀, hq₀⟩
    refine ⟨q₀, fun q => ?_⟩
    have hmem : A.eval q w ∈ A.image Finset.univ w := by
      rw [mem_image]
      exact ⟨q, Finset.mem_univ q, rfl⟩
    rw [hq₀, Finset.mem_singleton] at hmem
    exact hmem

theorem isSyncWord_iff_exists_preimage_eq_univ [Fintype Q] [DecidableEq Q] (A : DFA Q α)
    (w : List α) : A.IsSyncWord w ↔ ∃ q₀ : Q, A.preimage {q₀} w = Finset.univ := by
  constructor
  · rintro ⟨q₀, hq₀⟩
    refine ⟨q₀, ?_⟩
    ext q
    simp [hq₀ q]
  · rintro ⟨q₀, hq₀⟩
    refine ⟨q₀, fun q => ?_⟩
    have hmem : q ∈ A.preimage {q₀} w := by
      rw [hq₀]
      exact Finset.mem_univ q
    simpa using hmem

theorem isSyncWord_append_right (A : DFA Q α) {u : List α} (hu : A.IsSyncWord u) (v : List α) :
    A.IsSyncWord (u ++ v) := by
  rcases hu with ⟨q₀, hq₀⟩
  exact ⟨A.eval q₀ v, fun q => by rw [eval_append, hq₀ q]⟩

theorem isSyncWord_append_left (A : DFA Q α) (u : List α) {v : List α} (hv : A.IsSyncWord v) :
    A.IsSyncWord (u ++ v) := by
  rcases hv with ⟨q₀, hq₀⟩
  exact ⟨q₀, fun q => by rw [eval_append, hq₀]⟩

/-- A DFA is synchronizing if it admits at least one synchronizing word. -/
def IsSynchronizing (A : DFA Q α) : Prop :=
  ∃ w : List α, A.IsSyncWord w

theorem IsSynchronizing.nonempty {A : DFA Q α} (h : A.IsSynchronizing) : Nonempty Q :=
  let ⟨_, hw⟩ := h
  hw.nonempty

end DFA

/- ## Pin–Frankl cubic bound -/

section PinFrankl

/-- Ordered pairs `(u, v)` in `Fin (b + 1) × Fin (b + 1)` with `u ≤ v`. -/
private abbrev SymPairIdx (b : ℕ) := { p : Fin (b + 1) × Fin (b + 1) // p.1 ≤ p.2 }

private theorem sum_range_succ_eq_choose (b : ℕ) :
    ∑ v ∈ Finset.range (b + 1), (v + 1) = (b + 2).choose 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    have hsucc : (b + 1 + 2).choose 2 = (b + 2).choose 1 + (b + 2).choose 2 := by
      exact Nat.choose_succ_succ (b + 2) 1
    rw [hsucc, Nat.choose_one_right, add_comm]

private theorem card_symPairIdx (b : ℕ) :
    Fintype.card (SymPairIdx b) = (b + 2).choose 2 := by
  let e : SymPairIdx b ≃ Σ v : Fin (b + 1), Fin (v.val + 1) :=
    { toFun := fun ⟨(u, v), huv⟩ => ⟨v, ⟨u.val, Nat.lt_succ_of_le huv⟩⟩
      invFun := fun ⟨v, u⟩ =>
        ⟨(⟨u.val, lt_of_lt_of_le u.isLt (Nat.succ_le_of_lt v.isLt)⟩, v),
          Nat.le_of_lt_succ u.isLt⟩
      left_inv := fun ⟨(u, v), huv⟩ => rfl
      right_inv := fun ⟨v, u⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun v => v + 1) (b + 1)]
  exact sum_range_succ_eq_choose b

private theorem sum_symPairIdx_eq (b : ℕ) (c a d : Fin (b + 1) → ℚ) :
    (∑ p : SymPairIdx b,
      (c p.1.1 * c p.1.2) *
        (if p.1.1 = p.1.2 then a p.1.1 * d p.1.1
         else a p.1.1 * d p.1.2 + a p.1.2 * d p.1.1)) =
    (∑ u : Fin (b + 1), c u * a u) * (∑ v : Fin (b + 1), c v * d v) := by
  let S_le : Finset (Fin (b + 1) × Fin (b + 1)) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  let S_eq : Finset (Fin (b + 1) × Fin (b + 1)) := Finset.univ.filter (fun p => p.1 = p.2)
  let S_lt : Finset (Fin (b + 1) × Fin (b + 1)) := Finset.univ.filter (fun p => p.1 < p.2)
  let S_gt : Finset (Fin (b + 1) × Fin (b + 1)) := Finset.univ.filter (fun p => p.2 < p.1)
  let F : Fin (b + 1) × Fin (b + 1) → ℚ := fun p =>
    (c p.1 * c p.2) * (if p.1 = p.2 then a p.1 * d p.1 else a p.1 * d p.2 + a p.2 * d p.1)
  have hsub_sum : (∑ p : SymPairIdx b, F p.1) = ∑ p ∈ S_le, F p := by
    exact (Finset.sum_subtype S_le (p := fun p : Fin (b + 1) × Fin (b + 1) => p.1 ≤ p.2)
      (fun p => by simp [S_le]) F).symm
  have hle_union : S_le = S_eq ∪ S_lt := by
    ext p
    simp only [S_le, S_eq, S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_eq_or_lt
  have hdisj_eq_lt : Disjoint S_eq S_lt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_eq, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact ne_of_lt hp2 hp1
  have hswap :
      (∑ p ∈ S_lt, c p.1 * c p.2 * (a p.2 * d p.1)) =
      ∑ p ∈ S_gt, c p.1 * a p.1 * (c p.2 * d p.2) := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
  have hsum_eq : (∑ p ∈ S_eq, F p) = ∑ p ∈ S_eq, c p.1 * a p.1 * (c p.2 * d p.2) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [F, hp, ↓reduceIte]
    ring
  have hsum_lt : (∑ p ∈ S_lt, F p) =
      (∑ p ∈ S_lt, c p.1 * a p.1 * (c p.2 * d p.2)) +
      (∑ p ∈ S_gt, c p.1 * a p.1 * (c p.2 * d p.2)) := by
    rw [← hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp
    simp only [F, hne, ↓reduceIte]
    ring
  have huniv_eq : (Finset.univ : Finset (Fin (b + 1) × Fin (b + 1))) = S_le ∪ S_gt := by
    ext p
    simp only [S_le, S_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact le_or_gt p.1 p.2
  have hdisj_le_gt : Disjoint S_le S_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_le, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact not_lt_of_ge hp1 hp2
  calc
    (∑ p : SymPairIdx b, F p.1)
        = ∑ p ∈ S_le, F p := hsub_sum
    _ = (∑ p ∈ S_eq, F p) + (∑ p ∈ S_lt, F p) := by
        rw [hle_union, Finset.sum_union hdisj_eq_lt]
    _ = ((∑ p ∈ S_eq, c p.1 * a p.1 * (c p.2 * d p.2)) +
          (∑ p ∈ S_lt, c p.1 * a p.1 * (c p.2 * d p.2))) +
        (∑ p ∈ S_gt, c p.1 * a p.1 * (c p.2 * d p.2)) := by
        rw [hsum_eq, hsum_lt, add_assoc]
    _ = (∑ p ∈ S_le, c p.1 * a p.1 * (c p.2 * d p.2)) +
        (∑ p ∈ S_gt, c p.1 * a p.1 * (c p.2 * d p.2)) := by
        rw [hle_union, Finset.sum_union hdisj_eq_lt]
    _ = ∑ p : Fin (b + 1) × Fin (b + 1), c p.1 * a p.1 * (c p.2 * d p.2) := by
        rw [← Finset.sum_union hdisj_le_gt, ← huniv_eq]
    _ = (∑ u : Fin (b + 1), c u * a u) * (∑ v : Fin (b + 1), c v * d v) := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Frankl's Skew Bollobás Theorem (`a = 2`), proved over `ℚ` using symmetric
products of univariate polynomials (zero exterior algebra). -/
theorem frankl_skew_two {Q : Type*} [Fintype Q] [DecidableEq Q]
    (m b : ℕ) (x y : Fin m → Q) (B : Fin m → Finset Q)
    (hB : ∀ i, (B i).card ≤ b)
    (hdisj : ∀ i, x i ∉ B i ∧ y i ∉ B i)
    (hinter : ∀ i j : Fin m, j < i → x i ∈ B j ∨ y i ∈ B j) :
    m ≤ (b + 2).choose 2 := by
  let t : Q → ℚ := fun q => ((Fintype.equivFin Q q).val : ℚ)
  have ht_inj : Function.Injective t := by
    intro q₁ q₂ hq
    dsimp [t] at hq
    have hval : (Fintype.equivFin Q q₁).val = (Fintype.equivFin Q q₂).val := by
      exact_mod_cast hq
    exact (Fintype.equivFin Q).injective (Fin.ext hval)
  let P : Fin m → Polynomial ℚ := fun j =>
    ∏ q ∈ B j, (Polynomial.X - Polynomial.C (t q))
  have hP_deg : ∀ j : Fin m, (P j).natDegree ≤ b := by
    intro j
    calc (P j).natDegree
        ≤ ∑ q ∈ B j, (Polynomial.X - Polynomial.C (t q)).natDegree :=
          Polynomial.natDegree_prod_le (B j) _
      _ = ∑ _q ∈ B j, 1 := Finset.sum_congr rfl fun q _ => Polynomial.natDegree_X_sub_C (t q)
      _ = (B j).card := by simp
      _ ≤ b := hB j
  have hP_eval : ∀ (j : Fin m) (r : ℚ),
      (P j).eval r = ∑ u : Fin (b + 1), (P j).coeff u.val * r ^ u.val := by
    intro j r
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hP_deg j)),
      ← Fin.sum_univ_eq_sum_range]
  have hP_eval_prod : ∀ (j : Fin m) (r : ℚ),
      (P j).eval r = ∏ q ∈ B j, (r - t q) := by
    intro j r
    simp [P, Polynomial.eval_prod]
  let w : Fin m → (SymPairIdx b → ℚ) := fun j p =>
    (P j).coeff p.1.1.val * (P j).coeff p.1.2.val
  let z : Fin m → (SymPairIdx b → ℚ) := fun i p =>
    if p.1.1 = p.1.2 then (t (x i)) ^ p.1.1.val * (t (y i)) ^ p.1.1.val
    else (t (x i)) ^ p.1.1.val * (t (y i)) ^ p.1.2.val +
         (t (x i)) ^ p.1.2.val * (t (y i)) ^ p.1.1.val
  have hdot : ∀ i j : Fin m,
      (∑ p : SymPairIdx b, w j p * z i p) = (P j).eval (t (x i)) * (P j).eval (t (y i)) := by
    intro i j
    rw [hP_eval j (t (x i)), hP_eval j (t (y i))]
    exact sum_symPairIdx_eq b (fun u => (P j).coeff u.val)
      (fun u => (t (x i)) ^ u.val) (fun v => (t (y i)) ^ v.val)
  have hdot_lt : ∀ i j : Fin m, j < i → (∑ p : SymPairIdx b, w j p * z i p) = 0 := by
    intro i j hji
    rw [hdot, hP_eval_prod, hP_eval_prod]
    rcases hinter i j hji with hx | hy
    · have h0 : ∏ q ∈ B j, (t (x i) - t q) = 0 :=
        Finset.prod_eq_zero hx (sub_self _)
      rw [h0, zero_mul]
    · have h0 : ∏ q ∈ B j, (t (y i) - t q) = 0 :=
        Finset.prod_eq_zero hy (sub_self _)
      rw [h0, mul_zero]
  have hdot_diag : ∀ i : Fin m, (∑ p : SymPairIdx b, w i p * z i p) ≠ 0 := by
    intro i
    rw [hdot, hP_eval_prod, hP_eval_prod]
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]
      intro q hq hsub
      exact (hdisj i).1 ((ht_inj (sub_eq_zero.mp hsub)) ▸ hq)
    · rw [Finset.prod_ne_zero_iff]
      intro q hq hsub
      exact (hdisj i).2 ((ht_inj (sub_eq_zero.mp hsub)) ▸ hq)
  have hlin : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let s := Finset.univ.filter (fun j : Fin m => c j ≠ 0)
    have hs_ne : s.Nonempty := by
      rcases hne with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let i := s.max' hs_ne
    have hi_mem : i ∈ s := Finset.max'_mem s hs_ne
    have hci_ne : c i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
    have hsum0 : (∑ p : SymPairIdx b, (∑ j : Fin m, c j • w j) p * z i p) = 0 := by
      rw [hc]
      simp
    have hswap :
        (∑ p : SymPairIdx b, (∑ j : Fin m, c j • w j) p * z i p) =
        ∑ j : Fin m, c j * (∑ p : SymPairIdx b, w j p * z i p) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hswap] at hsum0
    have hsingle : (∑ j : Fin m, c j * (∑ p : SymPairIdx b, w j p * z i p)) =
        c i * (∑ p : SymPairIdx b, w i p * z i p) := by
      refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [hdot_lt i j hlt, mul_zero]
      · have hcj0 : c j = 0 := by
          by_contra hcj_ne
          have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj_ne⟩
          exact not_lt_of_ge (Finset.le_max' s j hjs) hgt
        rw [hcj0, zero_mul]
    rw [hsingle] at hsum0
    exact mul_ne_zero hci_ne (hdot_diag i) hsum0
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi, card_symPairIdx] at hcard
  exact hcard

/-- Pin's Compression Lemma (1983): in a synchronizing `n`-state DFA, every subset `R` of
size `r ≥ 2` is compressed (`|R · w| < r`) by some word `w` of length at most `(n - r + 2).choose 2`. -/
theorem pin_compression_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hSync : A.IsSynchronizing) (R : Finset Q) (hR : 2 ≤ R.card) :
    ∃ w : List α, w.length ≤ (Fintype.card Q - R.card + 2).choose 2 ∧
      (A.image R w).card < R.card := by
  classical
  have hex : ∃ k : ℕ, ∃ w : List α, w.length = k ∧ (A.image R w).card < R.card := by
    rcases hSync with ⟨w, q₀, hq₀⟩
    refine ⟨w.length, w, rfl, ?_⟩
    have hsub : A.image R w ⊆ {q₀} := by
      intro q hq
      rw [DFA.mem_image] at hq
      rcases hq with ⟨p, _, rfl⟩
      simp [hq₀ p]
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  let m := Nat.find hex
  obtain ⟨w, hwlen, hwcomp⟩ := Nat.find_spec hex
  have hmin : ∀ v : List α, (A.image R v).card < R.card → m ≤ v.length := fun v hv =>
    Nat.find_min' hex ⟨v, rfl, hv⟩
  refine ⟨w, ?_, hwcomp⟩
  rw [hwlen]
  -- Pick distinct x₀, y₀ ∈ R merged by w
  have hex_pair : ∃ x₀ ∈ R, ∃ y₀ ∈ R, x₀ ≠ y₀ ∧ A.eval x₀ w = A.eval y₀ w := by
    by_contra hall
    push Not at hall
    have hinj : Set.InjOn (fun q => A.eval q w) R := fun x hx y hy hxy => by
      by_contra hne
      exact hall x hx y hy hne hxy
    have heq := Finset.card_image_of_injOn hinj
    change (A.image R w).card = R.card at heq
    omega
  rcases hex_pair with ⟨x₀, hx₀, y₀, hy₀, hx₀y₀, hmerge⟩
  let x : Fin m → Q := fun k => A.eval x₀ (w.take k.val)
  let y : Fin m → Q := fun k => A.eval y₀ (w.take k.val)
  let Rk : Fin m → Finset Q := fun k => A.image R (w.take k.val)
  let B : Fin m → Finset Q := fun k => Finset.univ \ Rk k
  have hRk_card : ∀ k : Fin m, (Rk k).card = R.card := by
    intro k
    have hle : (Rk k).card ≤ R.card := A.card_image_le R (w.take k.val)
    have hnotlt : ¬ (Rk k).card < R.card := by
      intro hlt
      have hb := hmin (w.take k.val) hlt
      rw [List.length_take] at hb
      omega
    omega
  have hB_card : ∀ k : Fin m, (B k).card ≤ Fintype.card Q - R.card := by
    intro k
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hRk_card k]
  have hdisj : ∀ k : Fin m, x k ∉ B k ∧ y k ∉ B k := by
    intro k
    have hx_in : x k ∈ Rk k := by rw [DFA.mem_image]; exact ⟨x₀, hx₀, rfl⟩
    have hy_in : y k ∈ Rk k := by rw [DFA.mem_image]; exact ⟨y₀, hy₀, rfl⟩
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 hx_in, fun h => (Finset.mem_sdiff.mp h).2 hy_in⟩
  have hxy_ne : ∀ k : Fin m, x k ≠ y k := by
    intro k heq
    have hlt : (Rk k).card < R.card := by
      have himg_eq : Rk k = A.image (R.erase x₀) (w.take k.val) := by
        ext q
        simp only [Rk, DFA.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨p, hp, rfl⟩
          by_cases hpx : p = x₀
          · subst hpx; exact ⟨y₀, ⟨hx₀y₀.symm, hy₀⟩, heq.symm⟩
          · exact ⟨p, ⟨hpx, hp⟩, rfl⟩
        · rintro ⟨p, ⟨_, hp⟩, rfl⟩
          exact ⟨p, hp, rfl⟩
      rw [himg_eq]
      exact lt_of_le_of_lt (A.card_image_le _ _) (Finset.card_erase_lt_of_mem hx₀)
    have := hRk_card k
    omega
  have hinter : ∀ i j : Fin m, j < i → x i ∈ B j ∨ y i ∈ B j := by
    intro i j hji
    by_contra hnot
    push Not at hnot
    have hxi_in : x i ∈ Rk j := by
      by_contra hnotR
      exact hnot.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩)
    have hyi_in : y i ∈ Rk j := by
      by_contra hnotR
      exact hnot.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩)
    have hmerge_drop : A.eval (x i) (w.drop i.val) = A.eval (y i) (w.drop i.val) := by
      dsimp [x, y]
      rw [← DFA.eval_append, ← DFA.eval_append, List.take_append_drop]
      exact hmerge
    let w' := w.take j.val ++ w.drop i.val
    have hcomp' : (A.image R w').card < R.card := by
      dsimp [w']
      rw [DFA.image_append]
      change (A.image (Rk j) (w.drop i.val)).card < R.card
      rw [← hRk_card j]
      have himg_eq : A.image (Rk j) (w.drop i.val) = A.image ((Rk j).erase (x i)) (w.drop i.val) := by
        ext q
        simp only [DFA.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨p, hp, rfl⟩
          by_cases hpx : p = x i
          · subst hpx; exact ⟨y i, ⟨(hxy_ne i).symm, hyi_in⟩, hmerge_drop.symm⟩
          · exact ⟨p, ⟨hpx, hp⟩, rfl⟩
        · rintro ⟨p, ⟨_, hp⟩, rfl⟩
          exact ⟨p, hp, rfl⟩
      rw [himg_eq]
      exact lt_of_le_of_lt (A.card_image_le _ _) (Finset.card_erase_lt_of_mem hxi_in)
    have hb := hmin w' hcomp'
    simp only [w', List.length_append, List.length_take, List.length_drop] at hb
    have hji' : j.val < i.val := hji
    omega
  exact frankl_skew_two m (Fintype.card Q - R.card) x y B hB_card hdisj hinter

private theorem six_mul_sum_choose_two (k : ℕ) :
    6 * (∑ r ∈ Finset.range k, (r + 2).choose 2) = k * (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hch : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ (k + 2) * (k + 1) := by
        have := Nat.even_mul_succ_self (k + 1)
        rcases this.two_dvd with ⟨t, ht⟩
        exact ⟨t, by linarith⟩
      rcases heven with ⟨t, ht⟩
      have hsub : k + 2 - 1 = k + 1 := by omega
      rw [hsub, ht]
      omega
    linarith

private theorem pin_frankl_induction {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hSync : A.IsSynchronizing) :
    ∀ r : ℕ, 1 ≤ r → r ≤ Fintype.card Q →
      ∀ R : Finset Q, R.card = r →
        ∃ w : List α, (A.image R w).card = 1 ∧
          w.length ≤ ∑ j ∈ Finset.range (r - 1), (Fintype.card Q - (j + 2) + 2).choose 2 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr1 hrn R hR
    by_cases h1 : r = 1
    · subst h1
      exact ⟨[], by simpa using hR, by simp⟩
    · have hr2 : 2 ≤ R.card := by omega
      obtain ⟨v, hvlen, hvcomp⟩ := pin_compression_bound A hSync R hr2
      let R' := A.image R v
      have hR'_lt : R'.card < R.card := hvcomp
      have hR'_ne : R'.Nonempty := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        exact ⟨A.eval x v, by rw [DFA.mem_image]; exact ⟨x, hx, rfl⟩⟩
      have hR'_pos : 1 ≤ R'.card := Finset.card_pos.mpr hR'_ne
      obtain ⟨u, hu1, hulen⟩ := ih R'.card (by omega) hR'_pos (by omega) R' rfl
      refine ⟨v ++ u, ?_, ?_⟩
      · rw [DFA.image_append]; exact hu1
      · rw [List.length_append]
        have hsum_le :
            (∑ j ∈ Finset.range (R'.card - 1), (Fintype.card Q - (j + 2) + 2).choose 2) ≤
            (∑ j ∈ Finset.range (r - 2), (Fintype.card Q - (j + 2) + 2).choose 2) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hsplit :
            (∑ j ∈ Finset.range (r - 1), (Fintype.card Q - (j + 2) + 2).choose 2) =
            (∑ j ∈ Finset.range (r - 2), (Fintype.card Q - (j + 2) + 2).choose 2) +
            (Fintype.card Q - r + 2).choose 2 := by
          have hr_eq : r - 1 = (r - 2) + 1 := by omega
          have harg : (r - 2) + 2 = r := by omega
          rw [hr_eq, Finset.sum_range_succ, harg]
        rw [hR] at hvlen
        omega

/-- Pin–Frankl Cubic Upper Bound (1982/1983, division-free):
every synchronizing `n`-state DFA (`n ≥ 1`) admits a synchronizing word of length `L`
with `6 * L ≤ n ^ 3 - n`. -/
theorem pin_frankl_bound {Q α : Type*} [Fintype Q] [Nonempty Q]
    (A : DFA Q α) (hSync : A.IsSynchronizing) :
    ∃ w : List α, A.IsSyncWord w ∧ 6 * w.length ≤ (Fintype.card Q) ^ 3 - Fintype.card Q := by
  classical
  have hpos : 1 ≤ Fintype.card Q := Fintype.card_pos
  obtain ⟨w, hw1, hwlen⟩ := pin_frankl_induction A hSync (Fintype.card Q) hpos le_rfl
    Finset.univ Finset.card_univ
  refine ⟨w, (A.isSyncWord_iff_card_image_univ_eq_one w).mpr hw1, ?_⟩
  let n := Fintype.card Q
  have hreindex :
      (∑ j ∈ Finset.range (n - 1), (n - (j + 2) + 2).choose 2) =
      ∑ r ∈ Finset.range (n - 1), (r + 2).choose 2 := by
    refine Finset.sum_bij (fun j _ => n - 2 - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro r hr
      rw [Finset.mem_range] at hr
      refine ⟨n - 2 - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      omega
  have hsum := six_mul_sum_choose_two (n - 1)
  have hn1 : 1 ≤ n := hpos
  have hn3 : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
  have hmul : (n - 1) * ((n - 1) + 1) * ((n - 1) + 2) = n ^ 3 - n := by
    zify [hn1, hn3]
    ring
  change w.length ≤ ∑ j ∈ Finset.range (n - 1), (n - (j + 2) + 2).choose 2 at hwlen
  rw [hreindex] at hwlen
  have h6 : 6 * w.length ≤ 6 * ∑ r ∈ Finset.range (n - 1), (r + 2).choose 2 :=
    Nat.mul_le_mul_left 6 hwlen
  rw [hsum, hmul] at h6
  exact h6

end PinFrankl
end Cerny

private theorem small_choose (n : ℕ) (hn : n ≤ 6) :
    n ^ 3 - n = 6 * (n+1).choose 3 := by
  interval_cases n <;> decide

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1.H1 := by
  intro A I inst hn M hs
  let B : Cerny.DFA I A := ⟨M.step⟩
  obtain ⟨v, p, hp⟩ := hs
  have hb : B.IsSynchronizing := ⟨v, p, hp⟩
  obtain ⟨w, hw, hlen⟩ := @Cerny.pin_frankl_bound I A inst ⟨p⟩ B hb
  refine ⟨w, hw, ?_⟩
  rw [small_choose _ hn] at hlen
  omega
