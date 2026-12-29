import OMAReductions.R_oeis_a330077_R2
/-
Adapted from the-omega-institute/trureturing, D5/S3/Arith/Divisors/ErdosNicolas, Apache-2.0.
https://github.com/the-omega-institute/trureturing/tree/main/D5/S3/Arith/Divisors/ErdosNicolas
Modified for OMA, with new integer recurrences, compressed certificates and a reduction by prime exponents.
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

   Copyright 2026 The Omega Institute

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
namespace EN
open Finset
def pairSum (S : Finset ℕ) : ℚ :=
  ∑ d ∈ S, ∑ e ∈ S, if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0
def hHat (n : ℕ) : ℚ := pairSum n.divisors
def exceptions : Finset ℕ :=
  {12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040}
def Good (n : ℕ) : Prop :=
  if n ∈ exceptions then
    (n.divisors.card : ℚ) < hHat n ∧ 7 * hHat n < 8 * (n.divisors.card : ℚ)
  else hHat n < (n.divisors.card : ℚ)
theorem pairSum_mul_image (p : ℕ) (S : Finset ℕ) :
    pairSum (S.image (p * ·)) = pairSum S / (p : ℚ) := by
  by_cases hp0 : p = 0
  · subst p
    simp only [pairSum, zero_mul, Nat.cast_zero, div_zero]
    apply sum_eq_zero
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx
    apply sum_eq_zero
    intro y hy
    obtain ⟨e, _, rfl⟩ := mem_image.mp hy
    simp
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hinj : Function.Injective (p * ·) := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_left hp h
  unfold pairSum
  simp only [sum_image hinj.injOn]
  simp_rw [Nat.mul_lt_mul_left hp, ← Nat.mul_sub_left_distrib, Nat.cast_mul,
    mul_inv_rev]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro d _
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp [mul_comm]
theorem sum_inv_dist (S : Finset ℕ) :
    (∑ d ∈ S, ∑ e ∈ S, ((Nat.dist d e : ℕ) : ℚ)⁻¹) = 2 * pairSum S := by
  have hpoint (d e : ℕ) : ((Nat.dist d e : ℕ) : ℚ)⁻¹ =
      (if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0) +
      (if e < d then ((d - e : ℕ) : ℚ)⁻¹ else 0) := by
    rcases lt_trichotomy d e with h | rfl | h
    · simp [h, Nat.not_lt.mpr h.le, Nat.dist_eq_sub_of_le h.le]
    · simp [Nat.dist_self]
    · simp [h, Nat.not_lt.mpr h.le, Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [hpoint, sum_add_distrib]
  have hswap : (∑ d ∈ S, ∑ e ∈ S,
      if e < d then ((d - e : ℕ) : ℚ)⁻¹ else 0) = pairSum S := by
    rw [sum_comm]
    rfl
  change pairSum S + _ = _
  rw [hswap]
  ring
private theorem exponent_le_pow {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : k + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hpos : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ (by omega : p ≠ 0))
    nlinarith
private theorem prime_row_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ range (k + 1), ((p ^ (k + 1) - p ^ i : ℕ) : ℚ)⁻¹) ≤ 1 := by
  have hpow : 0 < p ^ k := pow_pos hp.pos _
  have hgap (i : ℕ) (hi : i ∈ range (k + 1)) :
      p ^ k ≤ p ^ (k + 1) - p ^ i := by
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpi := Nat.pow_le_pow_right hp.pos hi'
    have hp2 := hp.two_le
    have hmul : p ^ k + p ^ i ≤ p ^ (k + 1) := by
      rw [pow_succ]
      nlinarith
    omega
  calc
    _ ≤ ∑ _i ∈ range (k + 1), ((p ^ k : ℕ) : ℚ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      exact inv_anti₀ (by exact_mod_cast hpow) (by exact_mod_cast hgap i hi)
    _ = ((k + 1 : ℕ) : ℚ) / ((p ^ k : ℕ) : ℚ) := by simp [div_eq_mul_inv]
    _ ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hpow)).mpr
      exact_mod_cast exponent_le_pow hp.two_le k
theorem hHat_prime_pow_le {p : ℕ} (hp : p.Prime) (a : ℕ) : hHat (p ^ a) ≤ a := by
  unfold hHat pairSum
  simp only [Nat.sum_divisors_prime_pow hp]
  rw [sum_comm]
  have hrow (j : ℕ) (hj : j ∈ range (a + 1)) :
      (∑ i ∈ range (a + 1),
        if p ^ i < p ^ j then ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ else 0) =
      ∑ i ∈ range j, ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ := by
    calc
      _ = ∑ i ∈ range j,
          if p ^ i < p ^ j then ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ else 0 := by
        symm
        apply sum_subset (range_mono (Nat.le_of_lt (mem_range.mp hj)))
        intro i _ hi
        have hij : ¬ i < j := by simpa only [mem_range] using hi
        simp only [Nat.pow_lt_pow_iff_right hp.one_lt, hij, ↓reduceIte]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have hij : i < j := mem_range.mp hi
        simp only [(Nat.pow_lt_pow_iff_right hp.one_lt).mpr hij, ↓reduceIte]
  rw [show (∑ j ∈ range (a + 1), ∑ i ∈ range (a + 1),
      if p ^ i < p ^ j then ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ else 0) =
      ∑ j ∈ range (a + 1), ∑ i ∈ range j,
        ((p ^ j - p ^ i : ℕ) : ℚ)⁻¹ from sum_congr rfl hrow]
  clear hrow
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have h := prime_row_bound hp a
    rw [Nat.cast_add, Nat.cast_one]
    linarith
end EN

namespace EN
open Finset
def K (L r : ℕ) : ℚ :=
  if r ≤ L then 2 / L - r / (L : ℚ) ^ 2 else (r : ℚ)⁻¹
def w (L g : ℕ) : ℚ := ((L - g : ℕ) : ℚ) ^ 2 / ((L : ℚ) ^ 2 * g)
@[simp] theorem K_zero (L : ℕ) : K L 0 = 2 / L := by simp [K]
theorem K_of_le {L r : ℕ} (h : r ≤ L) :
    K L r = 2 / L - r / (L : ℚ) ^ 2 := by simp [K, h]
private theorem K_of_ge {L r : ℕ} (hL : 0 < L) (h : L ≤ r) :
    K L r = (r : ℚ)⁻¹ := by
  by_cases he : r ≤ L
  · have hr : r = L := le_antisymm he h
    subst r
    rw [K_of_le le_rfl]
    have hn : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  · simp [K, he]
private theorem K_nonneg (L r : ℕ) : 0 ≤ K L r := by
  by_cases hL0 : L = 0
  · subst L
    by_cases hr : r = 0
    · subst r
      norm_num [K]
    · simp [K, hr, inv_nonneg.mpr (show (0 : ℚ) ≤ r by positivity)]
  have hL : 0 < L := Nat.pos_of_ne_zero hL0
  by_cases hr : r ≤ L
  · rw [K_of_le hr]
    have hLq : (0 : ℚ) < L := by exact_mod_cast hL
    have hrq : (r : ℚ) ≤ L := by exact_mod_cast hr
    apply (sub_nonneg.mpr ?_)
    apply (div_le_iff₀ (sq_pos_of_pos hLq)).mpr
    field_simp
    nlinarith
  · simp only [K, if_neg hr]
    positivity
theorem w_nonneg (L g : ℕ) : 0 ≤ w L g := by unfold w; positivity
theorem inv_eq_K_add_w {L g : ℕ} (hg : 0 < g) :
    (g : ℚ)⁻¹ = K L g + w L g := by
  by_cases hL0 : L = 0
  · subst L
    simp [K, w, Nat.not_le.mpr hg]
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL0
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  by_cases h : g ≤ L
  · rw [K_of_le h, w, Nat.cast_sub h]
    field_simp
    ring
  · simp [K, h, w, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
theorem K_le_inv {L g : ℕ} (hg : 0 < g) :
    K L g ≤ (g : ℚ)⁻¹ := by
  rw [inv_eq_K_add_w hg]
  exact le_add_of_nonneg_right (w_nonneg L g)
def secondDifference (f : ℕ → ℚ) (s : ℕ) : ℚ :=
  if s = 0 then 0 else f (s - 1) - 2 * f s + f (s + 1)
private theorem finite_tent_expansion (f : ℕ → ℚ) {M r : ℕ} (hr : r ≤ M) :
    f r = f M + (M - r : ℕ) * (f M - f (M + 1)) +
      ∑ s ∈ range (M + 1), (s - r : ℕ) * secondDifference f s := by
  induction M with
  | zero =>
      have : r = 0 := by omega
      subst r
      simp
  | succ M ih =>
      by_cases he : r = M + 1
      · subst r
        have hz : ∀ s ∈ range (M + 1 + 1), (s - (M + 1) : ℕ) = 0 := by
          intro s hs
          simp only [mem_range] at hs
          omega
        have hzsum : (∑ s ∈ range (M + 1 + 1),
            ((s - (M + 1) : ℕ) : ℚ) * secondDifference f s) = 0 := by
          apply sum_eq_zero
          intro s hs
          rw [hz s hs]
          simp
        rw [hzsum]
        simp
      · have hrM : r ≤ M := by omega
        have hc : ((M + 1 - r : ℕ) : ℚ) = (M - r : ℕ) + 1 := by
          rw [show M + 1 - r = (M - r) + 1 by omega]
          push_cast
          rfl
        have hd : secondDifference f (M + 1) =
            f M - 2 * f (M + 1) + f (M + 1 + 1) := by
          simp [secondDifference]
        rw [sum_range_succ, hd, hc]
        have hi := ih hrM
        linear_combination hi
private theorem K_decreasing {L : ℕ} (hL : 0 < L) (s : ℕ) :
    K L (s + 1) ≤ K L s := by
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  by_cases hs : s + 1 ≤ L
  · rw [K_of_le hs, K_of_le (by omega : s ≤ L)]
    push_cast
    have he : 2 / (L : ℚ) - ((s : ℚ) + 1) / (L : ℚ) ^ 2 =
        2 / (L : ℚ) - (s : ℚ) / (L : ℚ) ^ 2 - 1 / (L : ℚ) ^ 2 := by ring
    rw [he]
    exact sub_le_self _ (by positivity)
  · rw [K_of_ge hL (by omega : L ≤ s + 1), K_of_ge hL (by omega : L ≤ s)]
    apply inv_anti₀ (by exact_mod_cast (by omega : 0 < s))
    exact_mod_cast (Nat.le_succ s)
private theorem K_secondDifference_nonneg {L : ℕ} (hL : 0 < L) (s : ℕ) :
    0 ≤ secondDifference (K L) s := by
  by_cases hs0 : s = 0
  · simp [secondDifference, hs0]
  simp only [secondDifference, if_neg hs0]
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hs : 0 < s := by omega
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hsq1 : (0 : ℚ) < s + 1 := by positivity
  have hcast : ((s - 1 : ℕ) : ℚ) = s - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s)]
    norm_num
  rcases lt_trichotomy s L with h | h | h
  · rw [K_of_le (by omega : s - 1 ≤ L), K_of_le h.le,
      K_of_le (by omega : s + 1 ≤ L), hcast]
    push_cast
    ring_nf
    exact le_rfl
  · subst s
    rw [K_of_le (by omega : L - 1 ≤ L), K_of_ge hL le_rfl,
      K_of_ge hL (by omega : L ≤ L + 1), hcast]
    push_cast
    have he : 2 / (L : ℚ) - ((L : ℚ) - 1) / (L : ℚ) ^ 2 -
        2 * (L : ℚ)⁻¹ + ((L : ℚ) + 1)⁻¹ =
        1 / ((L : ℚ) ^ 2 * (L + 1)) := by field_simp; ring
    rw [he]
    positivity
  · have hs1 : (0 : ℚ) < s - 1 := by
      have hsq2 : (1 : ℚ) < s := by exact_mod_cast (by omega : 1 < s)
      linarith
    rw [K_of_ge hL (by omega : L ≤ s - 1), K_of_ge hL h.le,
      K_of_ge hL (by omega : L ≤ s + 1), hcast]
    push_cast
    have he : ((s : ℚ) - 1)⁻¹ - 2 * (s : ℚ)⁻¹ + ((s : ℚ) + 1)⁻¹ =
        2 / (((s : ℚ) - 1) * s * (s + 1)) := by
      field_simp
      ring
    rw [he]
    positivity
private theorem overlap_card (s : ℕ) (x y : ℤ) :
    ((Ico x (x + s) ∩ Ico y (y + s)).card : ℚ) =
      ((s - (x - y).natAbs : ℕ) : ℚ) := by
  rw [Ico_inter_Ico, Int.card_Ico]
  congr 1
  have habs := Int.natCast_natAbs (x - y)
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left (by omega : x + (s : ℤ) ≤ y + s)]
    rw [abs_of_nonpos (by omega : x - y ≤ 0)] at habs
    omega
  · rw [max_eq_left h, min_eq_right (by omega : y + (s : ℤ) ≤ x + s)]
    rw [abs_of_nonneg (by omega : 0 ≤ x - y)] at habs
    omega
private theorem tent_psd {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ) (s : ℕ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * ((s - (x i - x j).natAbs : ℕ) : ℚ) := by
  classical
  let I : ι → Finset ℤ := fun i => Ico (x i) (x i + s)
  let U := S.biUnion I
  let v : ι → ℤ → ℚ := fun i u => if u ∈ I i then c i else 0
  have he : ∀ i ∈ S, ∀ j ∈ S,
      c i * c j * ((s - (x i - x j).natAbs : ℕ) : ℚ) =
        ∑ u ∈ U, v i u * v j u := by
    intro i hi j hj
    have hf : U.filter (fun u => u ∈ I i ∧ u ∈ I j) = I i ∩ I j := by
      ext u
      simp only [mem_filter, mem_inter]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨mem_biUnion.mpr ⟨i, hi, h.1⟩, h⟩
    calc
      _ = ∑ u ∈ U.filter (fun u => u ∈ I i ∧ u ∈ I j), c i * c j := by
        rw [hf, sum_const]
        simp only [nsmul_eq_mul]
        rw [show ((I i ∩ I j).card : ℚ) =
          ((s - (x i - x j).natAbs : ℕ) : ℚ) from overlap_card s (x i) (x j)]
        ring
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro u hu
        by_cases hiu : u ∈ I i <;> by_cases hju : u ∈ I j <;> simp [v, hiu, hju]
  have hgram : (∑ i ∈ S, ∑ j ∈ S,
      c i * c j * ((s - (x i - x j).natAbs : ℕ) : ℚ)) =
      ∑ u ∈ U, (∑ i ∈ S, v i u) ^ 2 := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, ∑ u ∈ U, v i u * v j u := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        exact he i hi j hj
      _ = ∑ i ∈ S, ∑ u ∈ U, ∑ j ∈ S, v i u * v j u := by
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
      _ = ∑ u ∈ U, ∑ i ∈ S, ∑ j ∈ S, v i u * v j u := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro u hu
        simp_rw [← mul_sum]
        rw [← sum_mul, pow_two]
  rw [hgram]
  exact sum_nonneg (fun u hu => sq_nonneg _)
private def quadratic {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * f (x i - x j).natAbs
private theorem quadratic_add {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (f g : ℕ → ℚ) :
    quadratic S x c (fun r => f r + g r) = quadratic S x c f + quadratic S x c g := by
  simp [quadratic, mul_add, sum_add_distrib]
private theorem quadratic_scale {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (a : ℚ) (f : ℕ → ℚ) :
    quadratic S x c (fun r => a * f r) = a * quadratic S x c f := by
  unfold quadratic
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, a * (c i * c j * f (x i - x j).natAbs) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by simp_rw [← mul_sum]
private theorem quadratic_sum {ι κ : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (T : Finset κ) (f : κ → ℕ → ℚ) :
    quadratic S x c (fun r => ∑ k ∈ T, f k r) = ∑ k ∈ T, quadratic S x c (f k) := by
  unfold quadratic
  simp_rw [mul_sum]
  calc
    _ = ∑ i ∈ S, ∑ k ∈ T, ∑ j ∈ S,
        c i * c j * f k (x i - x j).natAbs := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = _ := sum_comm
private theorem quadratic_const {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    (a : ℚ) : quadratic S x c (fun _ => a) = a * (∑ i ∈ S, c i) ^ 2 := by
  have he : quadratic S x c (fun _ => a) = a * quadratic S x c (fun _ => 1) := by
    simpa using quadratic_scale S x c a (fun _ => 1)
  rw [he]
  unfold quadratic
  simp only [mul_one]
  simp_rw [← mul_sum, ← sum_mul]
  ring
theorem kernel_psd {ι : Type*} (S : Finset ι) (x : ι → ℤ) (c : ι → ℚ)
    {L : ℕ} (hL : 0 < L) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * K L (x i - x j).natAbs := by
  classical
  let M := ∑ i ∈ S, ∑ j ∈ S, (x i - x j).natAbs
  have hbound : ∀ i ∈ S, ∀ j ∈ S, (x i - x j).natAbs ≤ M := by
    intro i hi j hj
    have h₁ : (x i - x j).natAbs ≤ ∑ k ∈ S, (x i - x k).natAbs :=
      single_le_sum (f := fun k => (x i - x k).natAbs)
        (fun _ _ => Nat.zero_le _) hj
    have h₂ : (∑ k ∈ S, (x i - x k).natAbs) ≤ M := by
      dsimp [M]
      exact single_le_sum (f := fun k => ∑ j ∈ S, (x k - x j).natAbs)
        (fun _ _ => Nat.zero_le _) hi
    exact h₁.trans h₂
  change 0 ≤ quadratic S x c (K L)
  have he : quadratic S x c (K L) = quadratic S x c (fun r =>
      K L M + ((M - r : ℕ) : ℚ) * (K L M - K L (M + 1)) +
        ∑ s ∈ range (M + 1), ((s - r : ℕ) : ℚ) * secondDifference (K L) s) := by
    unfold quadratic
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    exact congrArg (fun z : ℚ => c i * c j * z)
      (finite_tent_expansion (K L) (hbound i hi j hj))
  rw [he, quadratic_add, quadratic_add, quadratic_const, quadratic_sum]
  apply add_nonneg
  · apply add_nonneg
    · exact mul_nonneg (K_nonneg L M) (sq_nonneg _)
    · have heq : quadratic S x c (fun r =>
          ((M - r : ℕ) : ℚ) * (K L M - K L (M + 1))) =
          (K L M - K L (M + 1)) *
            quadratic S x c (fun r => ((M - r : ℕ) : ℚ)) := by
        simpa only [mul_comm] using
          quadratic_scale S x c (K L M - K L (M + 1))
            (fun r => ((M - r : ℕ) : ℚ))
      rw [heq]
      exact mul_nonneg (sub_nonneg.mpr (K_decreasing hL M)) (tent_psd S x c M)
  · apply sum_nonneg
    intro s hs
    have heq : quadratic S x c (fun r =>
        ((s - r : ℕ) : ℚ) * secondDifference (K L) s) =
        secondDifference (K L) s *
          quadratic S x c (fun r => ((s - r : ℕ) : ℚ)) := by
      simpa only [mul_comm] using quadratic_scale S x c
        (secondDifference (K L) s) (fun r => ((s - r : ℕ) : ℚ))
    rw [heq]
    exact mul_nonneg (K_secondDifference_nonneg hL s) (tent_psd S x c s)
def energy (L : ℕ) (A B : Finset ℕ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, K L (Nat.dist x y)
theorem energy_nonneg (L : ℕ) (A B : Finset ℕ) :
    0 ≤ energy L A B := by
  exact sum_nonneg (fun x hx => sum_nonneg (fun y hy => K_nonneg L _))
private theorem energy_symm (L : ℕ) (A B : Finset ℕ) : energy L A B = energy L B A := by
  unfold energy
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  rw [Nat.dist_comm]
theorem int_distance (x y : ℕ) : ((x : ℤ) - (y : ℤ)).natAbs = Nat.dist x y := by
  rcases le_total x y with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]
theorem energy_sq_le {L : ℕ} (hL : 0 < L) (A B : Finset ℕ) :
    energy L A B ^ 2 ≤ energy L A A * energy L B B := by
  classical
  have hquad : ∀ u : ℚ,
      0 ≤ energy L A A * (u * u) + 2 * energy L A B * u + energy L B B := by
    intro u
    have hp := kernel_psd (A.disjSum B)
      (Sum.elim (fun x : ℕ => (x : ℤ)) (fun x : ℕ => (x : ℤ)))
      (Sum.elim (fun _ : ℕ => u) (fun _ : ℕ => (1 : ℚ))) hL
    simp only [sum_disjSum, Sum.elim_inl, Sum.elim_inr, int_distance] at hp
    have heq : (∑ i ∈ A, ((∑ j ∈ A, u * u * K L (Nat.dist i j)) +
          ∑ j ∈ B, u * 1 * K L (Nat.dist i j))) +
        (∑ i ∈ B, ((∑ j ∈ A, 1 * u * K L (Nat.dist i j)) +
          ∑ j ∈ B, 1 * 1 * K L (Nat.dist i j))) =
        energy L A A * (u * u) + 2 * energy L A B * u + energy L B B := by
      simp only [sum_add_distrib, one_mul, mul_one]
      simp_rw [← mul_sum]
      change (u * u * energy L A A + u * energy L A B) +
        (u * energy L B A + energy L B B) = _
      rw [energy_symm L B A]
      ring
    rw [heq] at hp
    exact hp
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith
end EN

namespace EN
open Finset
theorem prime_power_mul_div {p a m : ℕ} (hp : 0 < p) (ha : 0 < a) :
    (p ^ a * m) / p = p ^ (a - 1) * m := by
  have hpow : p ^ a * m = p * (p ^ (a - 1) * m) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
  rw [hpow, Nat.mul_div_right _ hp]
theorem prime_power_divisors_partition {p a m : ℕ} (hp : p.Prime)
    (ha : 0 < a) :
    (p ^ a * m).divisors =
      m.divisors ∪ (p ^ (a - 1) * m).divisors.image (p * ·) := by
  by_cases hm : m = 0
  · simp [hm]
  have hn : p ^ a * m ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm
  have hq : p ^ (a - 1) * m ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm
  have hpow : p ^ a * m = p * (p ^ (a - 1) * m) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha]
  ext d
  simp only [mem_union, mem_image, Nat.mem_divisors]
  constructor
  · intro hd
    by_cases hpd : p ∣ d
    · right
      obtain ⟨e, rfl⟩ := hpd
      refine ⟨e, ⟨?_, hq⟩, rfl⟩
      rw [hpow] at hd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd.1
    · left
      refine ⟨?_, hm⟩
      exact (hp.coprime_pow_of_not_dvd hpd).dvd_of_dvd_mul_left hd.1
  · rintro (⟨hd, _⟩ | ⟨e, ⟨he, _⟩, rfl⟩)
    · exact ⟨hd.trans (dvd_mul_left m (p ^ a)), hn⟩
    · refine ⟨?_, hn⟩
      rw [hpow]
      exact Nat.mul_dvd_mul_left p he
theorem prime_power_divisor_blocks_disjoint {p a m : ℕ} (hpm : ¬p ∣ m) :
    Disjoint m.divisors ((p ^ (a - 1) * m).divisors.image (p * ·)) := by
  apply Finset.disjoint_left.mpr
  intro d hd hb
  obtain ⟨e, _, rfl⟩ := mem_image.mp hb
  exact hpm ((dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hd))
theorem card_divisors_prime_power_mul {p m : ℕ} (hp : p.Prime)
    (hpm : ¬p ∣ m) (a : ℕ) :
    (p ^ a * m).divisors.card = (a + 1) * m.divisors.card := by
  rw [(hp.coprime_pow_of_not_dvd hpm).symm.card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
theorem prime_power_divisor_block_card {p a m : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hpm : ¬p ∣ m) :
    ((p ^ (a - 1) * m).divisors.image (p * ·)).card = a * m.divisors.card := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    card_divisors_prime_power_mul hp hpm, Nat.sub_add_cancel ha]
end EN

namespace EN
open Finset
def criterionGap (a : ℕ) (p bA bB F : ℚ) : ℚ :=
  a + 1 - bA - a * bB / p - F
def KernelTest (a : ℕ) (p L bA bB F : ℚ) : Prop :=
  0 < criterionGap a p bA bB F ∧
    4 * a * (bA + 1 / L) * (bB / p + 1 / L) < (criterionGap a p bA bB F) ^ 2
private theorem kernel_criterion_algebra {a : ℕ} {p L bA bB F H C t : ℚ}
    (ht : 0 < t) (h : KernelTest a p L bA bB F)
    (hH : H ≤ bA * t + bB * a * t / p + C + F * t)
    (hC : C ^ 2 ≤ 4 * a * t ^ 2 * (bA + 1 / L) * (bB / p + 1 / L)) :
    H < ((a : ℚ) + 1) * t := by
  rcases h with ⟨hR, hsq⟩
  have htR : 0 < t * criterionGap a p bA bB F := mul_pos ht hR
  have hh := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos ht)
  have hC' : C ^ 2 < (t * criterionGap a p bA bB F) ^ 2 := by
    nlinarith only [hC, hh]
  have hlt : C < t * criterionGap a p bA bB F := by
    by_contra hn
    have he := mul_self_le_mul_self htR.le (le_of_not_gt hn)
    nlinarith only [hC', he]
  calc
    H ≤ bA * t + bB * a * t / p + C + F * t := hH
    _ < bA * t + bB * a * t / p + t * criterionGap a p bA bB F + F * t :=
      by linarith only [hlt]
    _ = ((a : ℚ) + 1) * t := by unfold criterionGap; ring
def crossInv (A B : Finset ℕ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, ((Nat.dist x y : ℕ) : ℚ)⁻¹
def crossResidual (L : ℕ) (A B : Finset ℕ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ B, w L (Nat.dist x y)
private theorem crossInv_symm (A B : Finset ℕ) : crossInv A B = crossInv B A := by
  unfold crossInv
  rw [sum_comm]
  simp_rw [Nat.dist_comm]
private theorem pairSum_union {A B : Finset ℕ} (hAB : Disjoint A B) :
    pairSum (A ∪ B) = pairSum A + pairSum B + crossInv A B := by
  have hfull : crossInv (A ∪ B) (A ∪ B) =
      crossInv A A + crossInv A B + crossInv B A + crossInv B B := by
    unfold crossInv
    rw [sum_union hAB]
    simp_rw [sum_union hAB, sum_add_distrib]
    ring
  have h := sum_inv_dist (A ∪ B)
  have hA := sum_inv_dist A
  have hB := sum_inv_dist B
  change crossInv (A ∪ B) (A ∪ B) = _ at h
  change crossInv A A = _ at hA
  change crossInv B B = _ at hB
  rw [hfull, crossInv_symm B A, hA, hB] at h
  linarith
private theorem crossInv_eq_energy_add_residual {L : ℕ}
    {A B : Finset ℕ} (hAB : Disjoint A B) :
    crossInv A B = energy L A B + crossResidual L A B := by
  unfold crossInv energy crossResidual
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have hxy : x ≠ y := by
    intro he
    subst y
    exact (disjoint_left.mp hAB hx) hy
  exact inv_eq_K_add_w (Nat.dist_pos_of_ne hxy)
private theorem energy_self_le (L : ℕ) (A : Finset ℕ) :
    energy L A A ≤ 2 * (pairSum A + (A.card : ℚ) / L) := by
  have hpoint (x y : ℕ) : K L (Nat.dist x y) ≤
      ((Nat.dist x y : ℕ) : ℚ)⁻¹ + if x = y then 2 / (L : ℚ) else 0 := by
    by_cases hxy : x = y
    · subst y
      simp
    · simp only [if_neg hxy, add_zero]
      exact K_le_inv (Nat.dist_pos_of_ne hxy)
  calc
    energy L A A ≤ ∑ x ∈ A, ∑ y ∈ A,
        (((Nat.dist x y : ℕ) : ℚ)⁻¹ + if x = y then 2 / (L : ℚ) else 0) := by
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => hpoint x y
    _ = 2 * (pairSum A + (A.card : ℚ) / L) := by
      simp_rw [sum_add_distrib]
      rw [sum_inv_dist]
      have hd : (∑ x ∈ A, ∑ y ∈ A, if x = y then 2 / (L : ℚ) else 0) =
          (A.card : ℚ) * (2 / L) := by
        calc
          _ = ∑ _x ∈ A, 2 / (L : ℚ) := by
            apply sum_congr rfl
            intro x hx
            simp [hx]
          _ = _ := by simp
      rw [hd]
      ring
theorem kernel_criterion_blocks {a L : ℕ} {A B : Finset ℕ} {p bA bB F : ℚ}
    (hL : 0 < L) (hAB : Disjoint A B) (ht : 0 < A.card)
    (hcard : B.card ≤ a * A.card)
    (hA : pairSum A ≤ bA * A.card)
    (hB : pairSum B ≤ bB * a * A.card / p)
    (hF : crossResidual L A B ≤ F * A.card)
    (hTest : KernelTest a p L bA bB F) :
    pairSum (A ∪ B) < ((a : ℚ) + 1) * A.card := by
  have hEA : energy L A A ≤ 2 * (A.card : ℚ) * (bA + 1 / L) := by
    calc
      _ ≤ 2 * (pairSum A + (A.card : ℚ) / L) := energy_self_le L A
      _ ≤ 2 * (bA * A.card + (A.card : ℚ) / L) := by linarith only [hA]
      _ = _ := by ring
  have hc : (B.card : ℚ) ≤ (a : ℚ) * A.card := by exact_mod_cast hcard
  have hEB : energy L B B ≤ 2 * a * (A.card : ℚ) * (bB / p + 1 / L) := by
    have h := energy_self_le L B
    have hcL := div_le_div_of_nonneg_right hc
      (show (0 : ℚ) ≤ L by positivity)
    calc
      _ ≤ 2 * (pairSum B + (a : ℚ) * A.card / L) := by linarith only [h, hcL]
      _ ≤ 2 * (bB * a * A.card / p + (a : ℚ) * A.card / L) :=
        by linarith only [hB]
      _ = _ := by ring
  have hEA0 := energy_nonneg L A A
  have hEB0 := energy_nonneg L B B
  have hC : energy L A B ^ 2 ≤
      4 * a * (A.card : ℚ) ^ 2 * (bA + 1 / L) * (bB / p + 1 / L) := by
    calc
      _ ≤ energy L A A * energy L B B := energy_sq_le hL A B
      _ ≤ (2 * (A.card : ℚ) * (bA + 1 / L)) *
          (2 * a * (A.card : ℚ) * (bB / p + 1 / L)) :=
        mul_le_mul hEA hEB hEB0 (hEA0.trans hEA)
      _ = _ := by ring
  apply kernel_criterion_algebra (by exact_mod_cast ht) hTest _ hC
  rw [pairSum_union hAB, crossInv_eq_energy_add_residual hAB]
  linarith only [hA, hB, hF]
theorem kernel_criterion_prime_power {p a m L : ℕ} {bA bB F : ℚ}
    (hp : p.Prime) (hpm : ¬p ∣ m) (hL : 0 < L)
    (hA : hHat m ≤ bA * m.divisors.card)
    (hB : hHat ((p ^ a * m) / p) ≤ bB * a * m.divisors.card)
    (hF : crossResidual L m.divisors
      (((p ^ a * m) / p).divisors.image (p * ·)) ≤ F * m.divisors.card)
    (hTest : KernelTest a p L bA bB F) :
    hHat (p ^ a * m) < ((p ^ a * m).divisors.card : ℚ) := by
  have hm : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have ht : 0 < m.divisors.card := card_pos.mpr
    ⟨1, Nat.one_mem_divisors.mpr hm⟩
  by_cases ha0 : a = 0
  · subst a
    have htq : (0 : ℚ) < m.divisors.card := by exact_mod_cast ht
    have hres : 0 ≤ crossResidual L m.divisors
        (((p ^ 0 * m) / p).divisors.image (p * ·)) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => w_nonneg _ _
    have hF0 : 0 ≤ F := (mul_nonneg_iff_of_pos_right htq).mp (hres.trans hF)
    have hgap := hTest.1
    simp only [criterionGap, Nat.cast_zero, zero_add, mul_zero, zero_mul,
      zero_div, sub_zero] at hgap
    have hba : bA < 1 := by linarith only [hgap, hF0]
    simpa only [pow_zero, one_mul] using hA.trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hba htq)
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  have hAB := prime_power_divisor_blocks_disjoint (a := a) hpm
  have hcard := prime_power_divisor_block_card hp ha hpm
  rw [prime_power_mul_div hp.pos ha] at hB hF
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hB' : pairSum ((p ^ (a - 1) * m).divisors.image (p * ·)) ≤
      bB * a * m.divisors.card / (p : ℚ) := by
    rw [pairSum_mul_image p]
    exact div_le_div_of_nonneg_right hB hpq.le
  have h := kernel_criterion_blocks hL hAB ht hcard.le hA hB' hF hTest
  rw [← prime_power_divisors_partition hp ha] at h
  unfold hHat
  rw [card_divisors_prime_power_mul hp hpm]
  push_cast
  exact h
end EN

namespace EN
open Finset
noncomputable def f (p L r : ℕ) : ℚ :=
  ∑ k ∈ Icc (-(L : ℤ)) (L : ℤ), w L (((p : ℤ) * k - (r : ℤ)).natAbs)
theorem w_eq_zero_iff {L g : ℕ} : w L g = 0 ↔ g = 0 ∨ L ≤ g := by
  simp [w, div_eq_zero_iff, Nat.sub_eq_zero_iff_le]
  omega
private theorem lattice_identity {p x y : ℕ} (hy : p ∣ y) :
    (p : ℤ) * (((y / p : ℕ) : ℤ) - ((x / p : ℕ) : ℤ)) - (x % p : ℕ) =
      (y : ℤ) - (x : ℤ) := by
  have hy' : p * (y / p) = y := Nat.mul_div_cancel' hy
  have hx := Nat.mod_add_div x p
  have hyq : (p : ℤ) * (y / p : ℕ) = (y : ℤ) := by exact_mod_cast hy'
  have hxq : ((x % p : ℕ) : ℤ) + (p : ℤ) * (x / p : ℕ) = (x : ℤ) := by
    exact_mod_cast hx
  nlinarith only [hyq, hxq]
private theorem lattice_injective {p x : ℕ} {B : Finset ℕ}
    (hB : ∀ y ∈ B, p ∣ y) :
    Set.InjOn (fun y : ℕ => ((y / p : ℕ) : ℤ) - (x / p : ℕ)) B := by
  intro y hy z hz he
  have hy' := Nat.mul_div_cancel' (hB y hy)
  have hz' := Nat.mul_div_cancel' (hB z hz)
  have heZ : ((y / p : ℕ) : ℤ) = ((z / p : ℕ) : ℤ) := by
    linarith only [he]
  have he' : y / p = z / p := by exact_mod_cast heZ
  rw [he'] at hy'
  omega
private theorem lattice_mem {p L x y : ℕ} (hp : 0 < p) (hy : p ∣ y)
    (hg : Nat.dist x y < L) :
    ((y / p : ℕ) : ℤ) - (x / p : ℕ) ∈ Icc (-(L : ℤ)) (L : ℤ) := by
  let k : ℤ := ((y / p : ℕ) : ℤ) - (x / p : ℕ)
  have he : (p : ℤ) * k - ((x % p : ℕ) : ℤ) = (y : ℤ) - (x : ℤ) :=
    lattice_identity hy
  have hr : ((x % p : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast Nat.mod_lt x hp
  have hr0 : (0 : ℤ) ≤ (x % p : ℕ) := by positivity
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hL : (1 : ℤ) ≤ L := by omega
  have hg' : -((L : ℤ)) < (y : ℤ) - (x : ℤ) ∧
      (y : ℤ) - (x : ℤ) < (L : ℤ) := by
    unfold Nat.dist at hg
    omega
  simp only [mem_Icc]
  change -(L : ℤ) ≤ k ∧ k ≤ (L : ℤ)
  constructor
  · by_contra hk
    have hk' : k ≤ -(L : ℤ) - 1 := by omega
    have hmul := mul_nonneg (by omega : 0 ≤ (p : ℤ) - 1)
      (by omega : 0 ≤ -k)
    nlinarith
  · by_contra hk
    have hk' : (L : ℤ) + 1 ≤ k := by omega
    have hmul := mul_nonneg (by omega : 0 ≤ (p : ℤ) - 1)
      (by omega : 0 ≤ k - 1)
    nlinarith
private theorem residual_row_le {p L x : ℕ} (hp : 0 < p) (B : Finset ℕ)
    (hB : ∀ y ∈ B, p ∣ y) :
    (∑ y ∈ B, w L (Nat.dist x y)) ≤ f p L (x % p) := by
  let S := B.filter fun y => Nat.dist x y < L
  let k : ℕ → ℤ := fun y => ((y / p : ℕ) : ℤ) - (x / p : ℕ)
  have hinj : Set.InjOn k S := (lattice_injective (x := x) hB).mono
    (by intro y hy; exact (mem_filter.mp hy).1)
  have hsub : S.image k ⊆ Icc (-(L : ℤ)) (L : ℤ) := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    exact lattice_mem hp (hB y (mem_filter.mp hy).1) (mem_filter.mp hy).2
  have hzero : (∑ y ∈ B, w L (Nat.dist x y)) =
      ∑ y ∈ S, w L (Nat.dist x y) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro y hyB hy
    exact w_eq_zero_iff.mpr (Or.inr (by simpa [S, hyB] using hy))
  rw [hzero]
  calc
    _ = ∑ y ∈ S, w L (((p : ℤ) * k y - ((x % p : ℕ) : ℤ)).natAbs) := by
      apply sum_congr rfl
      intro y hy
      change w L (Nat.dist x y) = w L (((p : ℤ) *
        (((y / p : ℕ) : ℤ) - ((x / p : ℕ) : ℤ)) - ((x % p : ℕ) : ℤ)).natAbs)
      rw [lattice_identity (x := x) (hB y (mem_filter.mp hy).1), int_distance, Nat.dist_comm y x]
    _ = ∑ z ∈ S.image k, w L (((p : ℤ) * z - ((x % p : ℕ) : ℤ)).natAbs) :=
      (sum_image (f := fun z => w L (((p : ℤ) * z -
        ((x % p : ℕ) : ℤ)).natAbs)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (by intro z _ _; exact w_nonneg L _)
private theorem crossResidual_le_sum_f {p L : ℕ} (hp : 0 < p) (A B : Finset ℕ)
    (hB : ∀ y ∈ B, p ∣ y) :
    crossResidual L A B ≤ ∑ x ∈ A, f p L (x % p) := by
  exact sum_le_sum fun x _ => residual_row_le hp B hB
private theorem w_natAbs_eq_zero {L : ℕ} {z : ℤ}
    (h : (L : ℤ) ≤ z ∨ z ≤ -(L : ℤ)) : w L z.natAbs = 0 := by
  apply w_eq_zero_iff.mpr ∘ Or.inr
  have hz : (L : ℤ) ≤ (z.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases h with h | h
    · exact h.trans (le_abs_self z)
    · have := neg_le_abs z
      omega
  exact_mod_cast hz
private theorem f_eq_two_terms_of_window {p L r : ℕ} (hL : L ≤ p + min r (p - r)) (hrp : r ≤ p) :
    f p L r = w L r + w L (p - r) := by
  by_cases hL0 : L = 0
  · subst L
    simp [f, w]
  have hmin : min r (p - r) ≤ r := min_le_left _ _
  have hp : (0 : ℤ) < p := by omega
  have hr' : (0 : ℤ) ≤ r := by positivity
  have hrp' : (r : ℤ) ≤ p := by exact_mod_cast hrp
  have hleft : L ≤ p + r := hL.trans (Nat.add_le_add_left (min_le_left _ _) p)
  have hright : L ≤ 2 * p - r := by
    have := hL.trans (Nat.add_le_add_left (min_le_right r (p - r)) p)
    omega
  have hleft' : (L : ℤ) ≤ (p : ℤ) + r := by exact_mod_cast hleft
  have hright' : (L : ℤ) ≤ 2 * (p : ℤ) - r := by
    have : L + r ≤ 2 * p := by omega
    have : (L : ℤ) + r ≤ 2 * (p : ℤ) := by exact_mod_cast this
    linarith
  have hsub : ({0, 1} : Finset ℤ) ⊆ Icc (-(L : ℤ)) (L : ℤ) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
  have he : f p L r = ∑ k ∈ ({0, 1} : Finset ℤ),
      w L (((p : ℤ) * k - (r : ℤ)).natAbs) := by
    symm
    apply sum_subset hsub
    intro k _ hk
    apply w_natAbs_eq_zero
    have hk' : k ≠ 0 ∧ k ≠ 1 := by simpa using hk
    by_cases hk0 : k < 0
    · right
      have := mul_nonneg hp.le (by omega : 0 ≤ -k - 1)
      nlinarith
    · left
      have := mul_nonneg hp.le (by omega : 0 ≤ k - 2)
      nlinarith
  rw [he]
  have habs : ((p : ℤ) - (r : ℤ)).natAbs = p - r := by
    rw [Int.natAbs_natCast_sub_natCast_of_ge hrp]
  simp [habs]
theorem f_eq_two_terms {p L r : ℕ} (hrp : r ≤ p) :
    f p L r = w L r + w L (p - r) ↔ p = 0 ∨ L ≤ p + min r (p - r) := by
  by_cases hp : p = 0
  · subst p
    have hr : r = 0 := by omega
    subst r
    simp [f, w]
  constructor
  · intro he
    by_contra h
    have hL : p + min r (p - r) < L := by omega
    have hL0 : 0 < L := by omega
    have hsub : ({0, 1} : Finset ℤ) ⊆ Icc (-(L : ℤ)) (L : ℤ) := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
    have hwpos (g : ℕ) (hg : 0 < g) (hgL : g < L) : 0 < w L g := by
      unfold w
      have : 0 < L - g := Nat.sub_pos_of_lt hgL
      positivity
    have hstrict (k : ℤ) (hk : k ∈ Icc (-(L : ℤ)) (L : ℤ))
        (hk' : k ∉ ({0, 1} : Finset ℤ))
        (hkw : 0 < w L (((p : ℤ) * k - (r : ℤ)).natAbs)) : False := by
      have hlt := sum_lt_sum_of_subset hsub hk hk' hkw
        (fun j _ _ => w_nonneg L (((p : ℤ) * j - (r : ℤ)).natAbs))
      have habs : ((p : ℤ) - (r : ℤ)).natAbs = p - r :=
        Int.natAbs_natCast_sub_natCast_of_ge hrp
      simp only [sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
        sum_singleton, mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
        mul_one, habs] at hlt
      change w L r + w L (p - r) < f p L r at hlt
      linarith
    by_cases hleft : p + r < L
    · apply hstrict (-1) (by simp only [mem_Icc]; omega) (by decide)
      have habs : ((p : ℤ) * -1 - (r : ℤ)).natAbs = p + r := by
        rw [show (p : ℤ) * -1 - (r : ℤ) = -((p + r : ℕ) : ℤ) by push_cast; ring]
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [habs]
      exact hwpos (p + r) (by omega) hleft
    · apply hstrict 2 (by simp only [mem_Icc]; omega) (by decide)
      have hd : 2 * p - r < L := by omega
      have habs : ((p : ℤ) * 2 - (r : ℤ)).natAbs = 2 * p - r := by
        rw [show (p : ℤ) * 2 = ((2 * p : ℕ) : ℤ) by push_cast; ring]
        exact Int.natAbs_natCast_sub_natCast_of_ge (by omega)
      rw [habs]
      exact hwpos (2 * p - r) (by omega) hd
  · rintro (h | h)
    · exact False.elim (hp h)
    · exact f_eq_two_terms_of_window h hrp
theorem f_eq_four_terms {p r : ℕ} (hrp : r ≤ p) :
    f p (2 * p) r = w (2 * p) r + w (2 * p) (p - r) +
      w (2 * p) (p + r) + w (2 * p) (2 * p - r) := by
  by_cases hp0 : p = 0
  · subst p
    have : r = 0 := by omega
    subst r
    simp [f, w]
  have hp : (0 : ℤ) < p := by omega
  have hr' : (0 : ℤ) ≤ r := by positivity
  have hrp' : (r : ℤ) ≤ p := by exact_mod_cast hrp
  have hsub : ({-1, 0, 1, 2} : Finset ℤ) ⊆
      Icc (-((2 * p : ℕ) : ℤ)) ((2 * p : ℕ) : ℤ) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp only [mem_Icc] <;> push_cast <;> omega
  have he : f p (2 * p) r = ∑ k ∈ ({-1, 0, 1, 2} : Finset ℤ),
      w (2 * p) (((p : ℤ) * k - (r : ℤ)).natAbs) := by
    symm
    apply sum_subset hsub
    intro k _ hk
    apply w_natAbs_eq_zero
    have hk' : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 := by simpa using hk
    push_cast
    by_cases hk0 : k < 0
    · right
      have := mul_nonneg hp.le (by omega : 0 ≤ -k - 2)
      nlinarith
    · left
      have := mul_nonneg hp.le (by omega : 0 ≤ k - 3)
      nlinarith
  rw [he]
  have habs₁ : ((p : ℤ) - (r : ℤ)).natAbs = p - r :=
    Int.natAbs_natCast_sub_natCast_of_ge hrp
  have habs₂ : ((p : ℤ) * 2 - (r : ℤ)).natAbs = 2 * p - r := by
    rw [show (p : ℤ) * 2 = ((2 * p : ℕ) : ℤ) by push_cast; ring]
    exact Int.natAbs_natCast_sub_natCast_of_ge (by omega)
  have habs₃ : ((p : ℤ) * -1 - (r : ℤ)).natAbs = p + r := by
    calc
      _ = (-((p + r : ℕ) : ℤ)).natAbs := by congr 1; push_cast; ring
      _ = _ := by rw [Int.natAbs_neg, Int.natAbs_natCast]
  rw [sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), sum_singleton]
  rw [habs₃]
  simp only [mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast,
    mul_one, habs₁, habs₂]
  ring
theorem kernel_criterion_residue_average {p a m L : ℕ} {bA bB F : ℚ}
    (hp : p.Prime) (hpm : ¬p ∣ m) (hL : 0 < L)
    (hA : hHat m ≤ bA * m.divisors.card)
    (hB : hHat ((p ^ a * m) / p) ≤ bB * a * m.divisors.card)
    (hF : (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤ F)
    (hTest : KernelTest a p L bA bB F) :
    hHat (p ^ a * m) < ((p ^ a * m).divisors.card : ℚ) := by
  apply kernel_criterion_prime_power hp hpm hL hA hB _ hTest
  have hm : m ≠ 0 := fun h => hpm (h ▸ dvd_zero p)
  have ht : (0 : ℚ) < m.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
  calc
    _ ≤ ∑ d ∈ m.divisors, f p L (d % p) := crossResidual_le_sum_f hp.pos _ _
      (by intro y hy; rcases mem_image.mp hy with ⟨z, _, rfl⟩; exact dvd_mul_right p z)
    _ ≤ F * m.divisors.card := (div_le_iff₀ ht).mp hF
end EN

namespace EN
private theorem linear_test_mono {a₀ a c d X : ℚ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hd : 0 ≤ d)
    (hR : 0 < a₀ * c - d) (hsq : a₀ * X < (a₀ * c - d) ^ 2) :
    0 < a * c - d ∧ a * X < (a * c - d) ^ 2 := by
  have ha' : 0 < a := lt_of_lt_of_le ha₀ ha
  have hc : 0 < c := by nlinarith
  have hR' : 0 < a * c - d := by nlinarith
  by_cases hX : 0 ≤ X
  swap
  · exact ⟨hR', lt_of_lt_of_le (mul_neg_of_pos_of_neg ha' (lt_of_not_ge hX))
      (sq_nonneg _)⟩
  have hscale : a * (a₀ * c - d) ≤ a₀ * (a * c - d) := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr ha)]
  have hscale0 : 0 ≤ a * (a₀ * c - d) := mul_nonneg ha'.le hR.le
  have hs := mul_self_le_mul_self hscale0 hscale
  have ht := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos ha')
  have hu : a₀ ^ 2 * (a * X) ≤ a ^ 2 * (a₀ * X) := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg ha₀.le ha'.le) hX)
      (sub_nonneg.mpr ha)
    nlinarith only [h]
  refine ⟨hR', ?_⟩
  have hv : a₀ ^ 2 * (a * X) < a₀ ^ 2 * (a * c - d) ^ 2 := by
    nlinarith only [hu, ht, hs]
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos ha₀)).mp (by nlinarith only [hv])
theorem kernelTest_exponent_mono {a₀ a : ℕ} {p L b F : ℚ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a) (hd : 0 ≤ b + F - 1)
    (h : KernelTest a₀ p L b b F) : KernelTest a p L b b F := by
  have he : ∀ k : ℕ,
      criterionGap k p b b F = (k : ℚ) * (1 - b / p) - (b + F - 1) := by
    intro k
    unfold criterionGap
    ring
  rcases h with ⟨hR, hsq⟩
  rw [he] at hR hsq
  have h' := linear_test_mono (a₀ := (a₀ : ℚ)) (a := (a : ℚ))
    (c := 1 - b / p) (d := b + F - 1)
    (X := 4 * ((b + 1 / L) * (b / p + 1 / L)))
    (by exact_mod_cast ha₀) (by exact_mod_cast ha) hd hR
    (by nlinarith only [hsq])
  constructor
  · simpa only [he] using h'.1
  · rw [he]
    nlinarith only [h'.2]
private theorem kernelTest_prime_mono {a : ℕ} {p₀ p L b F : ℚ}
    (hp₀ : 0 < p₀) (hpp : p₀ ≤ p) (hL : 0 < L) (hb : 0 ≤ b)
    (h : KernelTest a p₀ L b b F) : KernelTest a p L b b F := by
  have hp : 0 < p := hp₀.trans_le hpp
  have hdiv : b / p ≤ b / p₀ := div_le_div_of_nonneg_left hb hp₀ hpp
  have hgap : criterionGap a p₀ b b F ≤ criterionGap a p b b F := by
    unfold criterionGap
    have hmul : (a : ℚ) * b / p ≤ (a : ℚ) * b / p₀ := by
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg a : (0 : ℚ) ≤ a)
    linarith
  have hR : 0 < criterionGap a p b b F := lt_of_lt_of_le h.1 hgap
  constructor
  · exact hR
  · calc
      4 * a * (b + 1 / L) * (b / p + 1 / L) ≤
          4 * a * (b + 1 / L) * (b / p₀ + 1 / L) := by
        have hsum : b / p + 1 / L ≤ b / p₀ + 1 / L := by linarith only [hdiv]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ < (criterionGap a p₀ b b F) ^ 2 := h.2
      _ ≤ (criterionGap a p b b F) ^ 2 := by
        exact pow_le_pow_left₀ h.1.le hgap 2
def firstExponent (p : ℕ) : ℕ :=
  if p = 2 then 28 else if p = 3 then 11 else if p = 5 then 6 else
  if p = 7 then 4 else if p < 29 then 3 else 2
def firstLength (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 6 else if p = 5 then 5 else
  if p = 7 then 8 else if p = 11 then 11 else if p = 13 then 8 else
  if p < 29 then 6 else 27
def firstResidual (p : ℕ) : ℚ :=
  if p = 2 then 389 / 210 else if p = 3 then 19 / 20 else
  if p = 5 then 13 / 20 else if p = 7 then 149 / 192 else
  if p = 11 then 91 / 110 else if p = 13 then 49 / 64 else
  if p < 29 then 25 / 36 else 676 / 729
def secondExponent (p : ℕ) : ℕ :=
  if p = 2 then 18 else if p = 3 then 8 else if p = 5 then 5 else
  if p = 7 then 4 else if p < 17 then 3 else 2
def secondLength (p : ℕ) : ℕ :=
  if p = 2 then 7 else if p = 3 then 6 else if p = 5 then 4 else
  if p = 7 then 4 else if p < 17 then 5 else if p = 17 then 18 else 14
def secondResidual (p : ℕ) : ℚ :=
  if p = 2 then 1264 / 735 else if p = 3 then 19 / 20 else
  if p = 5 then 9 / 16 else if p = 7 then 9 / 16 else
  if p < 17 then 16 / 25 else if p = 17 then 1157 / 1296 else 169 / 196
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem first_cutoff_test {p : ℕ} (hp : p.Prime) :
    KernelTest (firstExponent p) p (firstLength p) (8 / 7) (8 / 7)
      (firstResidual p) := by
  by_cases h29p : 29 ≤ p
  · simp only [firstExponent, firstLength, firstResidual, if_neg (by omega : p ≠ 2),
      if_neg (by omega : p ≠ 3), if_neg (by omega : p ≠ 5),
      if_neg (by omega : p ≠ 7), if_neg (by omega : p ≠ 11),
      if_neg (by omega : p ≠ 13), if_neg (by omega : ¬p < 29)]
    exact kernelTest_prime_mono (by norm_num) (by exact_mod_cast h29p)
      (by norm_num) (by norm_num)
      (by norm_num [KernelTest, criterionGap] :
        KernelTest 2 29 27 (8 / 7) (8 / 7) (676 / 729))
  · have hp28 : p ≤ 28 := by omega
    interval_cases p <;> norm_num at hp <;>
      norm_num [firstExponent, firstLength, firstResidual, KernelTest, criterionGap]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem second_cutoff_test {p : ℕ} (hp : p.Prime) :
    KernelTest (secondExponent p) p (secondLength p) 1 1 (secondResidual p) := by
  by_cases h19p : 19 ≤ p
  · simp only [secondExponent, secondLength, secondResidual,
      if_neg (by omega : p ≠ 2), if_neg (by omega : p ≠ 3),
      if_neg (by omega : p ≠ 5), if_neg (by omega : p ≠ 7),
      if_neg (by omega : ¬p < 17), if_neg (by omega : p ≠ 17)]
    exact kernelTest_prime_mono (by norm_num) (by exact_mod_cast h19p)
      (by norm_num) (by norm_num)
      (by norm_num [KernelTest, criterionGap] : KernelTest 2 19 14 1 1 (169 / 196))
  · have hp18 : p ≤ 18 := by omega
    interval_cases p <;> norm_num at hp <;>
      norm_num [secondExponent, secondLength, secondResidual, KernelTest, criterionGap]
theorem first_cutoff_exponent {p a : ℕ} (hp : p.Prime)
    (ha : firstExponent p ≤ a) :
    KernelTest a p (firstLength p) (8 / 7) (8 / 7) (firstResidual p) := by
  have ha₀ : 0 < firstExponent p := by
    unfold firstExponent
    split_ifs <;> norm_num
  have hL : (0 : ℚ) < firstLength p := by
    unfold firstLength
    split_ifs <;> norm_num
  have hF : (0 : ℚ) ≤ 8 / 7 + firstResidual p - 1 := by
    unfold firstResidual
    split_ifs <;> norm_num
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  exact kernelTest_exponent_mono ha₀ ha hF (first_cutoff_test hp)
theorem second_cutoff_exponent {p a : ℕ} (hp : p.Prime)
    (ha : secondExponent p ≤ a) :
    KernelTest a p (secondLength p) 1 1 (secondResidual p) := by
  have ha₀ : 0 < secondExponent p := by
    unfold secondExponent
    split_ifs <;> norm_num
  have hL : (0 : ℚ) < secondLength p := by
    unfold secondLength
    split_ifs <;> norm_num
  have hF : (0 : ℚ) ≤ 1 + secondResidual p - 1 := by
    unfold secondResidual
    split_ifs <;> norm_num
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp.pos
  exact kernelTest_exponent_mono ha₀ ha hF (second_cutoff_test hp)
private theorem cutoff107_margin {p : ℚ} (hp : p ≠ 0) :
    (criterionGap 1 p 1 1 (3 / 4)) ^ 2 -
        4 * (1 + 1 / (2 * p)) * (1 / p + 1 / (2 * p)) =
      (p ^ 2 - 104 * p - 32) / (16 * p ^ 2) := by
  unfold criterionGap
  norm_num
  field_simp [hp]
  <;> ring
private theorem cutoff677_margin {p : ℚ} (hp : p ≠ 0) :
    (criterionGap 1 p (8 / 7) (8 / 7) (3 / 4)) ^ 2 -
        4 * (8 / 7 + 1 / (2 * p)) * (8 / (7 * p) + 1 / (2 * p)) =
      (9 * p ^ 2 - 6080 * p - 1552) / (784 * p ^ 2) := by
  unfold criterionGap
  norm_num
  field_simp [hp]
  <;> ring
theorem largest_prime_test_one {p a : ℕ} (hp : 105 ≤ p) (ha : 1 ≤ a) :
    KernelTest a p (2 * p) 1 1 (3 / 4) := by
  have hpq : (105 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have hpoly : (0 : ℚ) < (p : ℚ) ^ 2 - 104 * p - 32 := by
    nlinarith [sq_nonneg ((p : ℚ) - 105)]
  have hbase : KernelTest 1 (p : ℚ) (2 * p) 1 1 (3 / 4) := by
    constructor
    · unfold criterionGap
      norm_num
      have hdiv : 1 / (p : ℚ) < 1 / 4 := by
        rw [div_lt_div_iff₀ hp0 (by norm_num : (0 : ℚ) < 4)]
        linarith
      simp only [one_div] at hdiv
      linarith
    · have he := cutoff107_margin hp0.ne'
      have hpositive : (0 : ℚ) <
          ((p : ℚ) ^ 2 - 104 * p - 32) / (16 * (p : ℚ) ^ 2) :=
        div_pos hpoly (by positivity)
      linarith
  exact kernelTest_exponent_mono (by norm_num) ha (by norm_num)
    hbase
theorem largest_prime_test_eight_sevenths {p a : ℕ}
    (hp : 676 ≤ p) (ha : 1 ≤ a) :
    KernelTest a p (2 * p) (8 / 7) (8 / 7) (3 / 4) := by
  have hpq : (676 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℚ) < p := by linarith
  have hpoly : (0 : ℚ) < 9 * (p : ℚ) ^ 2 - 6080 * p - 1552 := by
    nlinarith [sq_nonneg ((p : ℚ) - 676)]
  have hbase : KernelTest 1 (p : ℚ) (2 * p) (8 / 7) (8 / 7) (3 / 4) := by
    constructor
    · unfold criterionGap
      norm_num
      have hdiv : (8 / 7 : ℚ) / p < 3 / 28 := by
        rw [div_lt_iff₀ hp0]
        linarith
      linarith
    · have he := cutoff677_margin hp0.ne'
      have hpositive : (0 : ℚ) <
          (9 * (p : ℚ) ^ 2 - 6080 * p - 1552) / (784 * (p : ℚ) ^ 2) :=
        div_pos hpoly (by positivity)
      have hrewrite : (8 / 7 : ℚ) / p = 8 / (7 * (p : ℚ)) := by ring
      rw [hrewrite]
      linarith
  exact kernelTest_exponent_mono (by norm_num) ha (by norm_num)
    hbase
private theorem w_chord {L g : ℕ} (hL : 1 ≤ L) (hg : 1 ≤ g) :
    w L g ≤ ((L - g : ℕ) : ℚ) * (L - 1 : ℕ) / (L : ℚ) ^ 2 := by
  by_cases hgL : L ≤ g
  · simp [w, Nat.sub_eq_zero_of_le hgL]
  · have hgL' : g ≤ L := by omega
    have hLq : (0 : ℚ) < L := by exact_mod_cast (show 0 < L by omega)
    have hgq : (0 : ℚ) < g := by exact_mod_cast (show 0 < g by omega)
    have h1g : (1 : ℚ) ≤ g := by exact_mod_cast hg
    have hgLq : (g : ℚ) ≤ L := by exact_mod_cast hgL'
    unfold w
    rw [Nat.cast_sub hgL', Nat.cast_sub hL]
    push_cast
    rw [mul_comm ((L : ℚ) ^ 2) (g : ℚ), ← div_div]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hLq)).mpr
    rw [div_le_iff₀ hgq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hgLq) (sub_nonneg.mpr h1g)]
private theorem w_reflection_endpoint {p L r : ℕ} (hL : 1 ≤ L) (hp : L + 1 ≤ p)
    (hr : 1 ≤ r) (hrp : r < p) :
    w L r + w L (p - r) ≤ w L 1 := by
  have hpr : 1 ≤ p - r := by omega
  have hsum : (L - r) + (L - (p - r)) ≤ L - 1 := by omega
  have hsumq : ((L - r : ℕ) : ℚ) + ((L - (p - r) : ℕ) : ℚ) ≤
      ((L - 1 : ℕ) : ℚ) := by exact_mod_cast hsum
  have hbound := add_le_add (w_chord hL hr) (w_chord hL hpr)
  calc
    w L r + w L (p - r) ≤
        (((L - r : ℕ) : ℚ) + ((L - (p - r) : ℕ) : ℚ)) *
          (L - 1 : ℕ) / (L : ℚ) ^ 2 := by
      rw [add_mul, add_div]
      exact hbound
    _ ≤ ((L - 1 : ℕ) : ℚ) ^ 2 / (L : ℚ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right hsumq
        (Nat.cast_nonneg (L - 1) : (0 : ℚ) ≤ (L - 1 : ℕ))]
    _ = w L 1 := by simp [w, sq]
private theorem f_max_of_lt {p L : ℕ} (hL : 1 ≤ L) (hp : L + 1 ≤ p) :
    (∀ r : ℕ, 0 < r → r < p → f p L r ≤ w L 1) ∧ f p L 1 = w L 1 := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    exact w_reflection_endpoint hL hp hr hrp
  · rw [(f_eq_two_terms (by omega)).2 (Or.inr (by omega))]
    rw [w_eq_zero_iff.mpr (Or.inr (by omega : L ≤ p - 1))]
    simp
private theorem first_row_2 :
    (∀ r : ℕ, 0 < r → r < 2 → f 2 8 r ≤ (389 / 210 : ℚ)) ∧
      f 2 8 1 = (389 / 210 : ℚ) := by
  constructor
  · intro r hr hrp
    interval_cases r <;>
      decide +kernel
  · decide +kernel
private theorem first_row_3 :
    (∀ r : ℕ, 0 < r → r < 3 → f 3 6 r ≤ (19 / 20 : ℚ)) ∧
      f 3 6 1 = (19 / 20 : ℚ) := by
  constructor
  · intro r hr hrp
    interval_cases r <;>
      decide +kernel
  · decide +kernel
private theorem first_row_5 :
    (∀ r : ℕ, 0 < r → r < 5 → f 5 5 r ≤ (13 / 20 : ℚ)) ∧
      f 5 5 1 = (13 / 20 : ℚ) := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    interval_cases r <;> norm_num [w]
  · rw [(f_eq_two_terms (by norm_num)).2 (Or.inr (by omega))]
    norm_num [w]
private theorem first_row_7 :
    (∀ r : ℕ, 0 < r → r < 7 → f 7 8 r ≤ (149 / 192 : ℚ)) ∧
      f 7 8 1 = (149 / 192 : ℚ) := by
  constructor
  · intro r hr hrp
    interval_cases r <;>
      decide +kernel
  · decide +kernel
private theorem first_row_11 :
    (∀ r : ℕ, 0 < r → r < 11 → f 11 11 r ≤ (91 / 110 : ℚ)) ∧
      f 11 11 1 = (91 / 110 : ℚ) := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    interval_cases r <;> norm_num [w]
  · rw [(f_eq_two_terms (by norm_num)).2 (Or.inr (by omega))]
    norm_num [w]
private theorem first_row_13 :
    (∀ r : ℕ, 0 < r → r < 13 → f 13 8 r ≤ (49 / 64 : ℚ)) ∧
      f 13 8 1 = (49 / 64 : ℚ) := by
  constructor
  · intro r hr hrp
    rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega))]
    interval_cases r <;> norm_num [w]
  · rw [(f_eq_two_terms (by norm_num)).2 (Or.inr (by omega))]
    norm_num [w]
theorem first_residual_max {p : ℕ} (hp : p.Prime) :
    (∀ r : ℕ, 0 < r → r < p → f p (firstLength p) r ≤ firstResidual p) ∧
      f p (firstLength p) 1 = firstResidual p := by
  by_cases h29p : 29 ≤ p
  · have hlen : firstLength p = 27 := by
      simp [firstLength, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
        show p ≠ 13 by omega, show ¬p < 29 by omega]
    have hres : firstResidual p = 676 / 729 := by
      simp [firstResidual, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
        show p ≠ 13 by omega, show ¬p < 29 by omega]
    rw [hlen, hres]
    have he : w 27 1 = (676 / 729 : ℚ) := by norm_num [w]
    simpa only [he] using f_max_of_lt (p := p) (L := 27) (by norm_num) (by omega)
  · by_cases h17p : 17 ≤ p
    · have hlen : firstLength p = 6 := by
        simp [firstLength, show p ≠ 2 by omega, show p ≠ 3 by omega,
          show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
          show p ≠ 13 by omega, show p < 29 by omega]
      have hres : firstResidual p = 25 / 36 := by
        simp [firstResidual, show p ≠ 2 by omega, show p ≠ 3 by omega,
          show p ≠ 5 by omega, show p ≠ 7 by omega, show p ≠ 11 by omega,
          show p ≠ 13 by omega, show p < 29 by omega]
      rw [hlen, hres]
      have he : w 6 1 = (25 / 36 : ℚ) := by norm_num [w]
      simpa only [he] using f_max_of_lt (p := p) (L := 6) (by norm_num) (by omega)
    · have hp16 : p ≤ 16 := by omega
      interval_cases p <;> norm_num at hp
      all_goals first
        | simpa [firstLength, firstResidual] using first_row_2
        | simpa [firstLength, firstResidual] using first_row_3
        | simpa [firstLength, firstResidual] using first_row_5
        | simpa [firstLength, firstResidual] using first_row_7
        | simpa [firstLength, firstResidual] using first_row_11
        | simpa [firstLength, firstResidual] using first_row_13
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem second_residual_max {p : ℕ} (hp : p.Prime) :
    (∀ r : ℕ, 0 < r → r < p → f p (secondLength p) r ≤ secondResidual p) ∧
      f p (secondLength p) 1 = secondResidual p := by
  by_cases h19p : 19 ≤ p
  · have hlen : secondLength p = 14 := by
      simp [secondLength, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show ¬p < 17 by omega,
        show p ≠ 17 by omega]
    have hres : secondResidual p = 169 / 196 := by
      simp [secondResidual, show p ≠ 2 by omega, show p ≠ 3 by omega,
        show p ≠ 5 by omega, show p ≠ 7 by omega, show ¬p < 17 by omega,
        show p ≠ 17 by omega]
    rw [hlen, hres]
    have he : w 14 1 = (169 / 196 : ℚ) := by norm_num [w]
    simpa only [he] using f_max_of_lt (p := p) (L := 14) (by norm_num) (by omega)
  · have hp18 : p ≤ 18 := by omega
    interval_cases p <;> norm_num at hp
    all_goals
      constructor
      · intro r hr hrp
        interval_cases r <;>
          decide +kernel
      · decide +kernel
theorem divisor_residue_average_le {p L m : ℕ} {F : ℚ}
    (hp : 0 < p) (hm : 0 < m) (hpm : ¬p ∣ m)
    (hF : ∀ r : ℕ, 0 < r → r < p → f p L r ≤ F) :
    (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤ F := by
  have ht : (0 : ℚ) < m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  apply (div_le_iff₀ ht).mpr
  calc
    (∑ d ∈ m.divisors, f p L (d % p)) ≤ ∑ _d ∈ m.divisors, F := by
      apply Finset.sum_le_sum
      intro d hd
      apply hF (d % p) _ (Nat.mod_lt _ hp)
      apply Nat.pos_of_ne_zero
      intro hz
      exact hpm ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_divisors hd))
    _ = F * m.divisors.card := by simp [mul_comm]
end EN

namespace EN
open Finset
private theorem chain_sum_le (u : ℕ → ℚ) (c : ℚ) {h : ℕ}
    (h₂ : ∀ i, i + 1 < h → u i + u (i + 1) ≤ 2 * c)
    (h₃ : ∀ i, i + 2 < h → u i + u (i + 1) + u (i + 2) ≤ 3 * c)
    (hh : 2 ≤ h) :
    ∑ i ∈ range h, u i ≤ (h : ℚ) * c := by
  induction h using Nat.strong_induction_on generalizing u with
  | h h ih =>
    by_cases he₂ : h = 2
    · subst h
      simpa [sum_range_succ] using h₂ 0 (by omega)
    by_cases he₃ : h = 3
    · subst h
      simpa [sum_range_succ, add_assoc] using h₃ 0 (by omega)
    have hh₄ : 4 ≤ h := by omega
    have hrec := ih (h - 2) (by omega) (fun i => u (2 + i))
      (fun i hi => by simpa [Nat.add_assoc] using h₂ (2 + i) (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using h₃ (2 + i) (by omega)) (by omega)
    have heq : h = 2 + (h - 2) := by omega
    rw [heq, sum_range_add]
    have hcast : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ h)]
      norm_num
    have hfirst : (∑ i ∈ range 2, u i) ≤ 2 * c := by
      simpa [sum_range_succ] using h₂ 0 (by omega)
    have hshift : (∑ i ∈ range (h - 2), u (2 + i)) ≤
        ((h : ℚ) - 2) * c := by simpa [hcast] using hrec
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [hcast]
    linarith
private theorem sum_divisors_prime_power_mul (q a m : ℕ) (hq : q.Prime) (hqm : ¬q ∣ m)
    (φ : ℕ → ℚ) :
    (∑ d ∈ (q ^ a * m).divisors, φ d) =
      ∑ d ∈ m.divisors, ∑ i ∈ range (a + 1), φ (q ^ i * d) := by
  induction a generalizing φ with
  | zero => simp
  | succ a ih =>
    rw [prime_power_divisors_partition hq (Nat.succ_pos a),
      sum_union (prime_power_divisor_blocks_disjoint hqm)]
    simp only [Nat.succ_sub_one, sum_image
      (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
    rw [ih (fun d => φ (q * d))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero, one_mul]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ']
    congr 1
    ring
private theorem divisor_chain_average {q n : ℕ} (hq : q.Prime) (hqn : q ∣ n)
    (φ : ℕ → ℚ) (c : ℚ)
    (h₂ : ∀ r, q * r ∣ n → φ r + φ (q * r) ≤ 2 * c)
    (h₃ : ∀ r, q ^ 2 * r ∣ n → φ r + φ (q * r) + φ (q ^ 2 * r) ≤ 3 * c) :
    (∑ d ∈ n.divisors, φ d) ≤ c * (n.divisors.card : ℚ) := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨a, m, hqm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
  have ha : 0 < a := by
    by_contra h
    have heq : a = 0 := by omega
    simp only [heq, pow_zero, one_mul] at hqn
    exact hqm hqn
  rw [sum_divisors_prime_power_mul q a m hq hqm]
  calc
    _ ≤ ∑ d ∈ m.divisors, ((a + 1 : ℕ) : ℚ) * c := by
      apply sum_le_sum
      intro d hd
      have hdiv (i : ℕ) (hi : i ≤ a) : q ^ i * d ∣ q ^ a * m :=
        Nat.mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_of_mem_divisors hd)
      apply chain_sum_le (fun i => φ (q ^ i * d)) c
      · intro i hi
        simpa [pow_succ', mul_assoc] using h₂ (q ^ i * d) (by
          simpa [pow_succ', mul_assoc] using hdiv (i + 1) (by omega))
      · intro i hi
        simpa [pow_add, pow_succ', mul_assoc] using h₃ (q ^ i * d) (by
          simpa [pow_add, mul_assoc, mul_left_comm] using hdiv (i + 2) (by omega))
      · omega
    _ = c * ((q ^ a * m).divisors.card : ℚ) := by
      simp only [sum_const, nsmul_eq_mul]
      rw [card_divisors_prime_power_mul hq hqm]
      push_cast
      ring
theorem divisor_chain_average_coprime {p q n : ℕ}
    (hq : n ≠ 0 → q = 1 ∨ q.Prime) (hqn : q ∣ n) (hpn : n ≠ 0 → ¬p ∣ n) (φ : ℕ → ℚ) (c : ℚ)
    (h₂ : ∀ r, q * r ∈ n.divisors → ¬p ∣ r → φ r + φ (q * r) ≤ 2 * c)
    (h₃ : ∀ r, q ^ 2 * r ∈ n.divisors → ¬p ∣ r → φ r + φ (q * r) + φ (q ^ 2 * r) ≤ 3 * c) :
    (∑ d ∈ n.divisors, φ d) ≤ c * (n.divisors.card : ℚ) := by
  by_cases hn : n = 0
  · simp [hn]
  have hpn' := hpn hn
  rcases hq hn with rfl | hq
  · calc
      _ ≤ ∑ _d ∈ n.divisors, c := by
        apply sum_le_sum
        intro d hd
        have he := h₂ d (by simpa using hd)
          (fun h => hpn' (h.trans (Nat.dvd_of_mem_divisors hd)))
        simp only [one_mul] at he
        linarith
      _ = _ := by simp [mul_comm]
  · apply divisor_chain_average hq hqn φ c
    · intro r hr
      exact h₂ r (Nat.mem_divisors.mpr ⟨hr, hn⟩)
        (fun h => hpn' (h.trans ((dvd_mul_left r q).trans hr)))
    · intro r hr
      exact h₃ r (Nat.mem_divisors.mpr ⟨hr, hn⟩)
        (fun h => hpn' (h.trans ((dvd_mul_left r (q ^ 2)).trans hr)))
private theorem chain_sum_lt (u : ℕ → ℚ) (c : ℚ) {h : ℕ}
    (h₂ : ∀ i, i + 1 < h → u i + u (i + 1) < 2 * c)
    (h₃ : ∀ i, i + 2 < h → u i + u (i + 1) + u (i + 2) < 3 * c)
    (hh : 2 ≤ h) :
    ∑ i ∈ range h, u i < (h : ℚ) * c := by
  induction h using Nat.strong_induction_on generalizing u with
  | h h ih =>
    by_cases he₂ : h = 2
    · subst h
      simpa [sum_range_succ] using h₂ 0 (by omega)
    by_cases he₃ : h = 3
    · subst h
      simpa [sum_range_succ, add_assoc] using h₃ 0 (by omega)
    have hh₄ : 4 ≤ h := by omega
    have hrec := ih (h - 2) (by omega) (fun i => u (2 + i))
      (fun i hi => by simpa [Nat.add_assoc] using h₂ (2 + i) (by omega))
      (fun i hi => by simpa [Nat.add_assoc] using h₃ (2 + i) (by omega)) (by omega)
    have heq : h = 2 + (h - 2) := by omega
    rw [heq, sum_range_add]
    have hcast : ((h - 2 : ℕ) : ℚ) = (h : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ h)]
      norm_num
    have hfirst : (∑ i ∈ range 2, u i) < 2 * c := by
      simpa [sum_range_succ] using h₂ 0 (by omega)
    have hshift : (∑ i ∈ range (h - 2), u (2 + i)) <
        ((h : ℚ) - 2) * c := by simpa [hcast] using hrec
    simp only [Nat.cast_add, Nat.cast_ofNat]
    rw [hcast]
    linarith
theorem divisor_chain_average_lt {q n : ℕ} (hq : q = 1 ∨ q.Prime) (hqn : q ∣ n) (hn : n ≠ 0)
    (φ : ℕ → ℚ) (c : ℚ)
    (h₂ : ∀ r, q * r ∣ n → φ r + φ (q * r) < 2 * c)
    (h₃ : ∀ r, q ^ 2 * r ∣ n → φ r + φ (q * r) + φ (q ^ 2 * r) < 3 * c) :
    (∑ d ∈ n.divisors, φ d) < c * (n.divisors.card : ℚ) := by
  rcases hq with rfl | hq
  · calc
      _ < ∑ _d ∈ n.divisors, c := by
        apply sum_lt_sum_of_nonempty ⟨1, Nat.one_mem_divisors.mpr hn⟩
        intro d hd
        have he := h₂ d (by simpa using Nat.dvd_of_mem_divisors hd)
        simp only [one_mul] at he
        linarith
      _ = _ := by simp [mul_comm]
  ·
    obtain ⟨a, m, hqm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.ne_one
    have ha : 0 < a := by
      by_contra h
      have heq : a = 0 := by omega
      simp only [heq, pow_zero, one_mul] at hqn
      exact hqm hqn
    rw [sum_divisors_prime_power_mul q a m hq hqm]
    calc
      _ < ∑ d ∈ m.divisors, ((a + 1 : ℕ) : ℚ) * c := by
        apply sum_lt_sum_of_nonempty
          ⟨1, Nat.one_mem_divisors.mpr (by
            intro hm
            simp [hm] at hn)⟩
        intro d hd
        have hdiv (i : ℕ) (hi : i ≤ a) : q ^ i * d ∣ q ^ a * m :=
          Nat.mul_dvd_mul (pow_dvd_pow q hi) (Nat.dvd_of_mem_divisors hd)
        apply chain_sum_lt (fun i => φ (q ^ i * d)) c
        · intro i hi
          simpa [pow_succ', mul_assoc] using h₂ (q ^ i * d) (by
            simpa [pow_succ', mul_assoc] using hdiv (i + 1) (by omega))
        · intro i hi
          simpa [pow_add, pow_succ', mul_assoc] using h₃ (q ^ i * d) (by
            simpa [pow_add, mul_assoc, mul_left_comm] using hdiv (i + 2) (by omega))
        · omega
      _ = c * ((q ^ a * m).divisors.card : ℚ) := by
        simp only [sum_const, nsmul_eq_mul]
        rw [card_divisors_prime_power_mul hq hqm]
        push_cast
        ring
end EN

namespace EN
open Finset
def residueProfile (p r : ℚ) : ℚ :=
  1 / r + 1 / (p - r) + 1 / (p + r) + 1 / (2 * p - r) - 3 / p
theorem residueProfile_symm (p r : ℚ) :
    residueProfile p (p - r) = residueProfile p r := by
  unfold residueProfile
  have h₁ : p - (p - r) = r := by ring
  have h₂ : p + (p - r) = 2 * p - r := by ring
  have h₃ : 2 * p - (p - r) = p + r := by ring
  rw [h₁, h₂, h₃]
  ring
private theorem reciprocal_pair_antitone {a p r s : ℚ} (ha : 0 ≤ a)
    (hr : 0 < r) (hrs : r ≤ s) (hs : r + s ≤ p) :
    1 / (a + s) + 1 / (a + p - s) ≤
      1 / (a + r) + 1 / (a + p - r) := by
  have hsr : 0 < s := lt_of_lt_of_le hr hrs
  have hp : 0 < p := by linarith
  have har : 0 < a + r := by linarith
  have has : 0 < a + s := by linarith
  have hapr : 0 < a + p - r := by linarith
  have haps : 0 < a + p - s := by linarith
  have heq (x : ℚ) (hx : 0 < a + x) (hpx : 0 < a + p - x) :
      1 / (a + x) + 1 / (a + p - x) =
        (2 * a + p) / ((a + x) * (a + p - x)) := by
    field_simp
    ring
  rw [heq s has haps, heq r har hapr]
  apply (div_le_div_iff₀ (mul_pos has haps) (mul_pos har hapr)).mpr
  have hprod : 0 ≤ (s - r) * (p - r - s) := by
    exact mul_nonneg (sub_nonneg.mpr hrs) (by linarith)
  have hcoef : 0 ≤ 2 * a + p := by linarith
  nlinarith [mul_nonneg hcoef hprod]
theorem residueProfile_antitone {p r s : ℚ} (hr : 0 < r)
    (hrs : r ≤ s) (hs : r + s ≤ p) :
    residueProfile p s ≤ residueProfile p r ∧
      (residueProfile p s = residueProfile p r ↔ r = s ∨ r + s = p) := by
  have hp : 0 ≤ p := by linarith
  have h₁ := reciprocal_pair_antitone (a := 0) (by norm_num) hr hrs hs
  have h₂ := reciprocal_pair_antitone hp hr hrs hs
  simp only [zero_add] at h₁
  have heq : p + p = 2 * p := by ring
  rw [heq] at h₂
  have hle : residueProfile p s ≤ residueProfile p r := by
    unfold residueProfile
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro he
    by_contra h
    have hrs' : r < s := lt_of_le_of_ne hrs (by tauto)
    have hs' : r + s < p := lt_of_le_of_ne hs (by tauto)
    have hsp : 0 < p - s := by linarith
    have hrp : 0 < p - r := by linarith
    have hs0 : 0 < s := by linarith
    have hid : (1 / r + 1 / (p - r) - (1 / s + 1 / (p - s))) *
        (r * (p - r) * s * (p - s)) = p * (s - r) * (p - r - s) := by
      field_simp
      ring
    have hpos : 0 < p * (s - r) * (p - r - s) :=
      mul_pos (mul_pos (by linarith) (sub_pos.mpr hrs')) (by linarith)
    have hdpos : 0 < r * (p - r) * s * (p - s) := by positivity
    have hlt : 1 / s + 1 / (p - s) < 1 / r + 1 / (p - r) := by
      nlinarith only [hid, hpos, hdpos]
    unfold residueProfile at he
    linarith
  · rintro (rfl | he)
    · rfl
    · have he' : s = p - r := by linarith
      rw [he', residueProfile_symm]
private theorem profile_gap {p r : ℚ} (hp : p ≠ 0)
    (hpr : p - r ≠ 0) (hplus : p + r ≠ 0) (hdouble : 2 * p - r ≠ 0) :
    1 / r - residueProfile p r =
      (p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) /
        (p * (p - r) * (p + r) * (2 * p - r)) := by
  have hc : 1 / r - residueProfile p r =
      3 / p - 1 / (p - r) - 1 / (p + r) - 1 / (2 * p - r) := by
    unfold residueProfile
    ring
  rw [hc]
  have hd : p * 2 - r ≠ 0 := by simpa [mul_comm] using hdouble
  field_simp [hp, hpr, hplus, hdouble, hd]
  ring
theorem residueProfile_small {p r : ℚ}
    (hD : p * (p - r) * (p + r) * (2 * p - r) ≠ 0) :
    (residueProfile p r ≤ 1 / r ↔
      0 ≤ (p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) *
        (p * (p - r) * (p + r) * (2 * p - r))) ∧
    (residueProfile p r < 1 / r ↔
      0 < (p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) *
        (p * (p - r) * (p + r) * (2 * p - r))) := by
  have hn := hD
  have hd := (mul_ne_zero_iff.mp hn).2
  have hn' := (mul_ne_zero_iff.mp hn).1
  have hplus := (mul_ne_zero_iff.mp hn').2
  have hn'' := (mul_ne_zero_iff.mp hn').1
  have hpr := (mul_ne_zero_iff.mp hn'').2
  have hp := (mul_ne_zero_iff.mp hn'').1
  have he : 1 / r - residueProfile p r =
      ((p ^ 3 - r * p ^ 2 - 5 * r ^ 2 * p + 3 * r ^ 3) *
        (p * (p - r) * (p + r) * (2 * p - r))) /
        (p * (p - r) * (p + r) * (2 * p - r)) ^ 2 := by
    rw [profile_gap hp hpr hplus hd]
    field_simp <;> ring
  have hsq := sq_pos_of_ne_zero hD
  constructor
  · rw [← sub_nonneg, he, le_div_iff₀ hsq, zero_mul]
  · rw [← sub_pos, he, lt_div_iff₀ hsq, zero_mul]
private theorem f_two_periods_eq_profile_interior {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p (2 * p) r = residueProfile p r := by
  have hp : 0 < p := by omega
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hrpq : (r : ℚ) < p := by exact_mod_cast hrp
  have hp0 : (p : ℚ) ≠ 0 := hpq.ne'
  have hr0 : (r : ℚ) ≠ 0 := hrq.ne'
  have hw (g : ℕ) (hg : 0 < g) (hgl : g ≤ 2 * p) :
      w (2 * p) g = 1 / (g : ℚ) - 2 / ((2 * p : ℕ) : ℚ) +
        (g : ℚ) / ((2 * p : ℕ) : ℚ) ^ 2 := by
    have he := inv_eq_K_add_w (L := 2 * p) hg
    rw [K_of_le hgl] at he
    rw [one_div]
    linarith
  rw [f_eq_four_terms hrp.le, hw r hr (by omega),
    hw (p - r) (by omega) (by omega), hw (p + r) (by omega) (by omega),
    hw (2 * p - r) (by omega) (by omega)]
  unfold residueProfile
  rw [Nat.cast_sub hrp.le, Nat.cast_sub (by omega : r ≤ 2 * p)]
  push_cast
  have hpr : (p : ℚ) - r ≠ 0 := by linarith
  have hplus : (p : ℚ) + r ≠ 0 := by linarith
  have hd : 2 * (p : ℚ) - r ≠ 0 := by linarith
  field_simp
  ring
private theorem residue_zero_weight (p : ℕ) :
    f p (2 * p) 0 = 1 / (2 * (p : ℚ)) := by
  rw [f_eq_four_terms (Nat.zero_le p)]
  by_cases hp : p = 0
  · simp [hp, w]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  simp only [w, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, div_zero,
    zero_add, add_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [show 2 * p - p = p by omega]
  push_cast
  field_simp
  ring
theorem f_two_periods_eq_profile {p r : ℕ} (hrp : r ≤ p) :
    f p (2 * p) r = residueProfile p r +
      if r = 0 ∨ r = p then 1 / (p : ℚ) else 0 := by
  by_cases hp : p = 0
  · subst p
    have : r = 0 := by omega
    subst r
    norm_num [f, w, residueProfile]
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hzero : residueProfile p 0 + 1 / (p : ℚ) = 1 / (2 * (p : ℚ)) := by
    unfold residueProfile
    field_simp
    ring
  by_cases hr : r = 0
  · subst r
    simp only [true_or, if_true, Nat.cast_zero]
    rw [residue_zero_weight, hzero]
  by_cases he : r = p
  · subst r
    have hf : f p (2 * p) p = f p (2 * p) 0 := by
      rw [f_eq_four_terms le_rfl, f_eq_four_terms (Nat.zero_le p)]
      simp [w, Nat.mul_succ, two_mul, add_comm, add_left_comm]
    rw [hf, residue_zero_weight]
    simp only [or_true, if_true]
    have heq := residueProfile_symm (p : ℚ) 0
    simp only [sub_zero] at heq
    rw [heq]
    exact hzero.symm
  · simp only [hr, he, or_self, if_false, add_zero]
    exact f_two_periods_eq_profile_interior (by omega) (by omega)
private theorem profile_le_small {p r k : ℚ} (hp : 7 ≤ p)
    (hk : k = 1 ∨ k = 2 ∨ k = 4) (hp₄ : k = 4 → 41 / 4 ≤ p) (hkr : k ≤ r) (hkp : k ≤ p - r) :
    residueProfile p r < 1 / k := by
  have hkpos : 0 < k := by rcases hk with rfl | rfl | rfl <;> norm_num
  have hsmall : residueProfile p k < 1 / k := by
    have hp0 : 0 < p := by linarith
    have hpk : 0 < p - k := by
      rcases hk with rfl | rfl | rfl <;> linarith
    have hplus : 0 < p + k := by linarith
    have hd : 0 < 2 * p - k := by linarith
    apply (residueProfile_small (by positivity)).2.mpr
    apply mul_pos _ (by positivity)
    rcases hk with rfl | rfl | rfl
    · obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hp
      ring_nf
      positivity
    · obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hp
      ring_nf
      positivity
    · obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le (hp₄ rfl)
      ring_nf
      positivity
  by_cases hhalf : 2 * r ≤ p
  · exact (residueProfile_antitone hkpos hkr (by linarith)).1.trans_lt hsmall
  · rw [← residueProfile_symm p r]
    exact (residueProfile_antitone hkpos hkp (by linarith)).1.trans_lt hsmall
private def signedOne {p : ℕ} (x : ZMod p) : Prop := x = 1 ∨ x = -1
private theorem val_eq_neg_of_sub {p : ℕ} [NeZero p] {x : ZMod p} {j : ℕ}
    (h : p - x.val = j) : x = -(j : ZMod p) := by
  have hv : x.val < p := ZMod.val_lt x
  have heq : x.val + j = p := by omega
  have hz : x + (j : ZMod p) = 0 := by
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, heq]
    simp
  exact eq_neg_of_add_eq_zero_left hz
private theorem weight_le_one {p : ℕ} (hp : 7 ≤ p) [NeZero p]
    {x : ZMod p} : f p (2 * p) x.val < 1 := by
  by_cases hx : x = 0
  · subst x
    rw [ZMod.val_zero, residue_zero_weight]
    have hpq : (7 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℚ) < p := by linarith
    apply (div_lt_iff₀ (by positivity)).2
    norm_num
    linarith
  have hv : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hvp : x.val < p := ZMod.val_lt x
  rw [f_two_periods_eq_profile hvp.le, if_neg (by omega), add_zero]
  have he := profile_le_small (p := (p : ℚ)) (r := (x.val : ℚ))
    (k := 1) (by
      exact_mod_cast hp) (Or.inl rfl) (by norm_num)
    (by exact_mod_cast hv) (by
      rw [← Nat.cast_sub hvp.le]
      exact_mod_cast (by omega : 1 ≤ p - x.val))
  simpa using he
private theorem weight_le_half {p : ℕ} (hp : 7 ≤ p) [NeZero p]
    {x : ZMod p} (hx₁ : ¬signedOne x) :
    f p (2 * p) x.val < 1 / 2 := by
  by_cases hx : x = 0
  · subst x
    rw [ZMod.val_zero, residue_zero_weight]
    have hpq : (7 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℚ) < p := by linarith
    apply (div_lt_iff₀ (by positivity)).2
    norm_num
    linarith
  have hv : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hvp : x.val < p := ZMod.val_lt x
  have hv₁ : x.val ≠ 1 := by
    intro h
    apply hx₁
    left
    rw [← ZMod.natCast_zmod_val x, h]
    simp
  have hv₂ : p - x.val ≠ 1 := by
    intro h
    apply hx₁
    right
    simpa only [Nat.cast_one] using val_eq_neg_of_sub h
  rw [f_two_periods_eq_profile hvp.le, if_neg (by omega), add_zero]
  apply profile_le_small (by
      exact_mod_cast hp) (Or.inr (Or.inl rfl)) (by norm_num)
  · exact_mod_cast (by omega : 2 ≤ x.val)
  · rw [← Nat.cast_sub hvp.le]
    exact_mod_cast (by omega : 2 ≤ p - x.val)
private theorem weight_le_quarter {p : ℕ} (hp : 11 ≤ p) [NeZero p]
    {x : ZMod p}
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → x ≠ (j : ZMod p) ∧ x ≠ -(j : ZMod p)) :
    f p (2 * p) x.val < 1 / 4 := by
  by_cases hx : x = 0
  · subst x
    rw [ZMod.val_zero, residue_zero_weight]
    have hpq : (11 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0 : ℚ) < p := by linarith
    apply (div_lt_iff₀ (by positivity)).2
    norm_num
    linarith
  have hv : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hvp : x.val < p := ZMod.val_lt x
  have hlow : 4 ≤ x.val := by
    by_contra h
    have hle : x.val ≤ 3 := by omega
    exact (hsmall x.val hv hle).1 (ZMod.natCast_zmod_val x).symm
  have hhigh : 4 ≤ p - x.val := by
    by_contra h
    have hpos : 1 ≤ p - x.val := by omega
    have hle : p - x.val ≤ 3 := by omega
    exact (hsmall (p - x.val) hpos hle).2 (val_eq_neg_of_sub rfl)
  rw [f_two_periods_eq_profile hvp.le, if_neg (by omega), add_zero]
  apply profile_le_small (by
      have : (11 : ℚ) ≤ p := by exact_mod_cast hp
      linarith) (Or.inr (Or.inr rfl)) (by
        intro _
        have : (11 : ℚ) ≤ p := by exact_mod_cast hp
        linarith)
  · exact_mod_cast hlow
  · rw [← Nat.cast_sub hvp.le]
    exact_mod_cast hhigh
private theorem not_adjacent_ones {p : ℕ} {q x : ZMod p}
    (hq : ¬signedOne q) (hx : signedOne x) : ¬signedOne (q * x) := by
  rcases hx with rfl | rfl
  · simpa [signedOne] using hq
  · intro h
    rcases h with h | h
    · apply hq
      right
      simpa using congrArg Neg.neg h
    · apply hq
      left
      simpa using congrArg Neg.neg h
private theorem middle_not_small {p : ℕ} (hp : 11 ≤ p) [NeZero p]
    {q x : ZMod p} (hq : ¬signedOne q) (hx : signedOne x)
    (hlast : signedOne (q * (q * x))) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → q * x ≠ (j : ZMod p) ∧ q * x ≠ -(j : ZMod p) := by
  have hnot (j : ℕ) (hj : j = 3 ∨ j = 5 ∨ j = 8 ∨ j = 10) :
      (j : ZMod p) ≠ 0 := by
    have hjpos : 0 < j := by rcases hj with rfl | rfl | rfl | rfl <;> omega
    have hjp : j < p := by rcases hj with rfl | rfl | rfl | rfl <;> omega
    simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using
      (show ¬p ∣ j from fun hd => (Nat.le_of_dvd hjpos hd).not_gt hjp)
  have hs : (q * x) ^ 2 = (1 : ZMod p) ∨ (q * x) ^ 2 = -1 := by
    have heq : (q * x) ^ 2 = (q * (q * x)) * x := by ring
    rcases hx with hx | hx <;> rcases hlast with hl | hl
    · left
      calc
        _ = (q * (q * x)) * x := heq
        _ = 1 := by rw [hl, hx]; norm_num
    · right
      calc
        _ = (q * (q * x)) * x := heq
        _ = -1 := by rw [hl, hx]; norm_num
    · right
      calc
        _ = (q * (q * x)) * x := heq
        _ = -1 := by rw [hl, hx]; norm_num
    · left
      calc
        _ = (q * (q * x)) * x := heq
        _ = 1 := by rw [hl, hx]; norm_num
  intro j hj hj₃
  have hjcases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hjcases with rfl | rfl | rfl
  · simpa only [Nat.cast_one] using not_or.mp (not_adjacent_ones hq hx)
  all_goals
    constructor <;> intro he <;>
      rcases hs with hs | hs <;> rw [he] at hs <;> norm_num at hs
    all_goals
      first
      | exact hnot 3 (by omega) (by linear_combination hs)
      | exact hnot 5 (by omega) (by linear_combination hs)
      | exact hnot 8 (by omega) (by linear_combination hs)
      | exact hnot 10 (by omega) (by linear_combination hs)
private theorem residue_pair_bound {p : ℕ} (hp : 7 ≤ p) [NeZero p]
    {q x : ZMod p} (hq : q ≠ 1 ∧ q ≠ -1) :
    f p (2 * p) x.val + f p (2 * p) (q * x).val < 3 / 2 := by
  have hq' : ¬signedOne q := not_or.mpr hq
  by_cases hx₁ : signedOne x
  · have h₁ := weight_le_one hp (x := x)
    have h₂ := weight_le_half hp (not_adjacent_ones hq' hx₁)
    linarith
  · have h₁ := weight_le_half hp hx₁
    have h₂ := weight_le_one hp (x := q * x)
    linarith
private theorem residue_triple_bound {p : ℕ} (hp : 11 ≤ p) [NeZero p]
    {q x : ZMod p} (hq : q ≠ 1 ∧ q ≠ -1) :
    f p (2 * p) x.val + f p (2 * p) (q * x).val +
      f p (2 * p) (q * (q * x)).val < 9 / 4 := by
  have hp₇ : 7 ≤ p := by omega
  have hq' : ¬signedOne q := not_or.mpr hq
  have h₁ := weight_le_one hp₇ (x := x)
  have h₂ := weight_le_one hp₇ (x := q * x)
  have h₃ := weight_le_one hp₇ (x := q * (q * x))
  by_cases hx₁ : signedOne x
  · have hmid := not_adjacent_ones hq' hx₁
    by_cases hx₃ : signedOne (q * (q * x))
    · have hm := weight_le_quarter hp (middle_not_small hp hq' hx₁ hx₃)
      linarith
    · have hm := weight_le_half hp₇ hmid
      have hl := weight_le_half hp₇ hx₃
      linarith
  · have hfirst := weight_le_half hp₇ hx₁
    by_cases hx₂ : signedOne (q * x)
    · have hl := weight_le_half hp₇ (not_adjacent_ones hq' hx₂)
      linarith
    · have hm := weight_le_half hp₇ hx₂
      linarith
private theorem residue_orbit_bounds {p : ℕ} (hp : 2 ≤ p) (hp₄ : p ≠ 4) (hp₅ : p ≠ 5) :
    ∀ q x : ZMod p, q ≠ 1 ∧ q ≠ -1 →
      f p (2 * p) x.val + f p (2 * p) (q * x).val < 3 / 2 ∧
      f p (2 * p) x.val + f p (2 * p) (q * x).val +
        f p (2 * p) (q * (q * x)).val < 9 / 4 := by
  by_cases hlarge : 11 ≤ p
  · let : NeZero p := ⟨by omega⟩
    intro q x hq
    exact ⟨residue_pair_bound (by omega) hq, residue_triple_bound hlarge hq⟩
  have hsmall : p = 2 ∨ p = 3 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
private theorem signedOne_of_prime_factors {p n : ℕ} (hn : n ≠ 0)
    (h : ∀ q, q.Prime → q ∣ n → signedOne (q : ZMod p)) :
    signedOne (n : ZMod p) := by
  induction n using Nat.recOnMul with
  | zero => exact False.elim (hn rfl)
  | one => simp [signedOne]
  | prime q hq => exact h q hq dvd_rfl
  | mul a b ha hb =>
    have ha' := ha (mul_ne_zero_iff.mp hn).1
      (fun q hq hd => h q hq (hd.trans (dvd_mul_right a b)))
    have hb' := hb (mul_ne_zero_iff.mp hn).2
      (fun q hq hd => h q hq (hd.trans (dvd_mul_left b a)))
    rw [Nat.cast_mul]
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;>
      simp [signedOne, ha', hb']
private theorem residue_average_from_divisor {p q m : ℕ} (hp : 2 ≤ p)
    (hp₄ : p ≠ 4) (hp₅ : p ≠ 5) (hqm : q ∣ m) (hm : m ≠ 0)
    (hqmod : (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1) :
    (∑ d ∈ m.divisors, f p (2 * p) (d % p)) < (3 / 4 : ℚ) * m.divisors.card := by
  let : NeZero p := ⟨by omega⟩
  have hq0 : q ≠ 0 := fun h => hm (by simpa [h] using hqm)
  have hex : ∃ s, s.Prime ∧ s ∣ q ∧ ¬signedOne (s : ZMod p) := by
    by_contra! h
    exact (not_or.mpr hqmod) (signedOne_of_prime_factors hq0 h)
  obtain ⟨s, hs, hsq, hsmod⟩ := hex
  apply divisor_chain_average_lt (Or.inr hs) (hsq.trans hqm) hm
    (fun d => f p (2 * p) (d % p)) (3 / 4)
  · intro r _
    have he := (residue_orbit_bounds hp hp₄ hp₅ (s : ZMod p) (r : ZMod p)
      (not_or.mp hsmod)).1
    norm_num only [← Nat.cast_mul, ZMod.val_natCast] at he ⊢
    exact he
  · intro r _
    have he := (residue_orbit_bounds hp hp₄ hp₅ (s : ZMod p) (r : ZMod p)
      (not_or.mp hsmod)).2
    have hmul : s * (s * r) = s ^ 2 * r := by ring
    norm_num only [← Nat.cast_mul, ZMod.val_natCast, hmul] at he ⊢
    exact he
private theorem profile_one_gt_three_quarters {p : ℕ} (hp : 2 ≤ p) :
    (3 / 4 : ℚ) < residueProfile p 1 := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hminus : (p : ℚ) - 1 ≠ 0 := by linarith
  have hplus : (p : ℚ) + 1 ≠ 0 := by positivity
  have hdouble : 2 * (p : ℚ) - 1 ≠ 0 := by linarith
  have hid : (residueProfile p 1 - 3 / 4) *
      (4 * (p : ℚ) * (p - 1) * (p + 1) * (2 * p - 1)) =
      2 * (p : ℚ) ^ 4 - 5 * p ^ 3 + 2 * p ^ 2 + 21 * p - 12 := by
    unfold residueProfile
    have hd' : (p : ℚ) * 2 - 1 ≠ 0 := by linarith
    field_simp [hp0, hminus, hplus, hdouble, hd']
    ring
  have hpoly : 0 < 2 * (p : ℚ) ^ 4 - 5 * p ^ 3 + 2 * p ^ 2 + 21 * p - 12 := by
    obtain ⟨t, ht, heq⟩ := exists_nonneg_add_of_le hpq
    rw [← heq]
    ring_nf
    positivity
  have hD : 0 < 4 * (p : ℚ) * (p - 1) * (p + 1) * (2 * p - 1) := by
    apply mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by positivity))
      (by linarith)
  have hprod : 0 < (residueProfile p 1 - 3 / 4) *
      (4 * (p : ℚ) * (p - 1) * (p + 1) * (2 * p - 1)) := by
    rw [hid]
    exact hpoly
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hD).mp hprod)
private theorem weight_signedOne {p : ℕ} (hp : 2 ≤ p) {x : ZMod p}
    (hx : signedOne x) : f p (2 * p) x.val = residueProfile p 1 := by
  rcases hx with rfl | rfl
  · rw [ZMod.val_one'' (by omega)]
    exact f_two_periods_eq_profile_interior (by omega) (by omega)
  · have hv : (-1 : ZMod p).val = p - 1 := by
      cases p with
      | zero => omega
      | succ n => simpa using ZMod.val_neg_one n
    rw [hv, f_two_periods_eq_profile_interior (by omega)
      (by omega), Nat.cast_sub (by omega)]
    norm_num only [Nat.cast_one]
    exact residueProfile_symm (p : ℚ) 1
theorem residue_average_three_quarters {p m : ℕ} (hp : 2 ≤ p)
    (hp₄ : p ≠ 4) (hp₅ : p ≠ 5) :
    ((∑ d ∈ m.divisors, f p (2 * p) (d % p)) < (3 / 4 : ℚ) * m.divisors.card ↔
      ∃ q ∈ m.divisors, (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1) ∧
    ((∑ d ∈ m.divisors, f p (2 * p) (d % p)) = (3 / 4 : ℚ) * m.divisors.card ↔
      m = 0) ∧
    ((∑ d ∈ m.divisors, f p (2 * p) (d % p)) ≤ (3 / 4 : ℚ) * m.divisors.card ↔
      m = 0 ∨ ∃ q ∈ m.divisors, (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1) := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hE : ∃ q ∈ m.divisors, (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1
  · obtain ⟨q, hq, hqmod⟩ := hE
    have hlt := residue_average_from_divisor hp hp₄ hp₅ (Nat.dvd_of_mem_divisors hq)
      (Nat.mem_divisors.mp hq).2 hqmod
    exact ⟨iff_of_true hlt ⟨q, hq, hqmod⟩, iff_of_false (ne_of_lt hlt) hm,
      iff_of_true hlt.le (Or.inr ⟨q, hq, hqmod⟩)⟩
  · have heq : (∑ d ∈ m.divisors, f p (2 * p) (d % p)) =
        (m.divisors.card : ℚ) * residueProfile p 1 := by
      calc
        _ = ∑ _d ∈ m.divisors, residueProfile p 1 := by
          apply sum_congr rfl
          intro d hd
          have hx : signedOne (d : ZMod p) := by
            by_cases hd1 : (d : ZMod p) = 1
            · exact Or.inl hd1
            · exact Or.inr (by
                by_contra hdneg
                exact hE ⟨d, hd, hd1, hdneg⟩)
          simpa only [ZMod.val_natCast] using weight_signedOne hp hx
        _ = _ := by simp
    have ht : (0 : ℚ) < m.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
    have hmul := mul_lt_mul_of_pos_right (profile_one_gt_three_quarters hp) ht
    have hgt : (3 / 4 : ℚ) * m.divisors.card <
        ∑ d ∈ m.divisors, f p (2 * p) (d % p) := by
      rw [heq]
      nlinarith
    exact ⟨iff_of_false (not_lt_of_ge hgt.le) hE,
      iff_of_false (Ne.symm (ne_of_lt hgt)) hm,
      iff_of_false (not_le_of_gt hgt) (not_or.mpr ⟨hm, hE⟩)⟩
end EN

namespace EN
open Finset
def smallChainExponent (p : ℕ) : ℕ := if p = 5 then 4 else if p = 7 then 3 else 2
def smallChainLength (p : ℕ) : ℕ :=
  if p = 5 then 10 else if p = 7 then 7 else if p = 11 then 22 else 13
def smallChainResidual (p : ℕ) : ℚ :=
  if p = 5 then 5939 / 7560 else if p = 7 then 53 / 105 else
  if p = 11 then 64123 / 90090 else 2081 / 3432
private def shortProfile (p L r : ℕ) : ℚ :=
  w L r + w L (p - r) + if p < L then w L (p + r) + w L (2 * p - r) else 0
private theorem shortProfile_eq {p L r : ℕ} (hL : L = p ∨ L = 2 * p)
    (hr : 0 < r) (hrp : r < p) : shortProfile p L r = f p L r := by
  rcases hL with rfl | rfl
  · simp only [shortProfile, lt_self_iff_false, ite_false, add_zero]
    exact ((f_eq_two_terms hrp.le).2 (Or.inr (by omega))).symm
  · have hp : p < 2 * p := by omega
    simp only [shortProfile, hp, ite_true]
    rw [f_eq_four_terms hrp.le]
    ring
private def ShortChainTable (p L : ℕ) (c : ℚ) : Prop :=
  ∀ r q : Fin p, 0 < r.val → 1 < q.val → q.val < p - 1 →
    shortProfile p L r.val + shortProfile p L (r.val * q.val % p) ≤ 2 * c ∧
    shortProfile p L r.val + shortProfile p L (r.val * q.val % p) +
      shortProfile p L (r.val * q.val ^ 2 % p) ≤ 3 * c
private def chainDenominator (p : ℕ) : ℕ :=
  if p = 5 then 7560 else if p = 7 then 420 else
  if p = 11 then 232792560 else 360360
private def chainNumerator (p : ℕ) : ℕ :=
  if p = 5 then 5939 else if p = 7 then 212 else
  if p = 11 then 165693832 else 218505
private def scaledProfile (p r : ℕ) : ℕ :=
  if p = 5 then [756, 7014, 3789, 3789, 7014].getD r 0 else
  if p = 7 then [0, 310, 114, 65, 65, 114, 310].getD r 0 else
  if p = 11 then
    [10581480, 223067676, 108319988, 72087990, 56417764, 50111607,
      50111607, 56417764, 72087990, 108319988, 223067676].getD r 0 else
    [0, 307230, 129780, 72996, 46970, 33957, 28380, 28380,
      33957, 46970, 72996, 129780, 307230].getD r 0
private theorem scaledProfile_eq {p r : ℕ}
    (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) (hrp : r < p) :
    shortProfile p (smallChainLength p) r =
      (scaledProfile p r : ℚ) / chainDenominator p := by
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> interval_cases r <;>
    norm_num [shortProfile, smallChainLength, w, scaledProfile, chainDenominator,
      List.getD]
private def ShortIntegerTable (p : ℕ) : Prop :=
  ∀ r q : Fin p, 0 < r.val → 1 < q.val → q.val < p - 1 →
    scaledProfile p r.val + scaledProfile p (r.val * q.val % p) ≤
        2 * chainNumerator p ∧
      scaledProfile p r.val + scaledProfile p (r.val * q.val % p) +
          scaledProfile p (r.val * q.val ^ 2 % p) ≤ 3 * chainNumerator p
private theorem short_table_five : ShortIntegerTable 5 := by
  unfold ShortIntegerTable
  decide
private theorem short_table_seven : ShortIntegerTable 7 := by
  unfold ShortIntegerTable
  decide
private theorem short_table_eleven : ShortIntegerTable 11 := by
  unfold ShortIntegerTable
  decide
private theorem short_table_thirteen : ShortIntegerTable 13 := by
  unfold ShortIntegerTable
  decide
private theorem small_chain_integer_table {p : ℕ}
    (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) : ShortIntegerTable p := by
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact short_table_five
  · exact short_table_seven
  · exact short_table_eleven
  · exact short_table_thirteen
private theorem small_chain_table {p : ℕ} (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) :
    ShortChainTable p (smallChainLength p) (smallChainResidual p) := by
  have hden : (0 : ℚ) < chainDenominator p := by
    unfold chainDenominator
    split_ifs <;> norm_num
  have hpn : 0 < p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hc : smallChainResidual p =
      (chainNumerator p : ℚ) / chainDenominator p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [smallChainResidual, chainNumerator, chainDenominator]
  intro r q hr hq hqtop
  have ht := small_chain_integer_table hp r q hr hq hqtop
  rw [scaledProfile_eq hp r.isLt, scaledProfile_eq hp (Nat.mod_lt _ hpn),
    scaledProfile_eq hp (Nat.mod_lt _ hpn), hc]
  constructor
  · have h : (scaledProfile p r.val : ℚ) +
        scaledProfile p (r.val * q.val % p) ≤ 2 * chainNumerator p := by
      exact_mod_cast ht.1
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h hden.le
  · have h : (scaledProfile p r.val : ℚ) +
        scaledProfile p (r.val * q.val % p) + scaledProfile p (r.val * q.val ^ 2 % p) ≤
          3 * chainNumerator p := by exact_mod_cast ht.2
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right h hden.le
theorem small_chain_test {p a : ℕ} (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ))
    (ha : smallChainExponent p ≤ a) :
    KernelTest a p (smallChainLength p) 1 1 (smallChainResidual p) := by
  have hbase : KernelTest (smallChainExponent p) p (smallChainLength p)
      1 1 (smallChainResidual p) := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [smallChainExponent, smallChainLength, smallChainResidual,
        KernelTest, criterionGap]
  have he : 0 < smallChainExponent p := by
    unfold smallChainExponent
    split_ifs <;> norm_num
  have hL : (0 : ℚ) < smallChainLength p := by
    unfold smallChainLength
    split_ifs <;> norm_num
  have hF : 0 ≤ (1 : ℚ) + smallChainResidual p - 1 := by
    unfold smallChainResidual
    split_ifs <;> norm_num
  have hpn : 0 < p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hpq : (0 : ℚ) < p := by exact_mod_cast hpn
  exact kernelTest_exponent_mono he ha hF hbase
theorem small_chain_average {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hps : p ∈ ({5, 7, 11, 13} : Finset ℕ)) (hqm : q ∣ m) (hpm : ¬p ∣ m)
    (hq₁ : q % p ≠ 1) (hqMinus : q % p ≠ p - 1) :
    (∑ d ∈ m.divisors, f p (smallChainLength p) (d % p)) ≤
      smallChainResidual p * (m.divisors.card : ℚ) := by
  have hqr : 0 < q % p := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hpm ((Nat.dvd_of_mod_eq_zero hz).trans hqm)
  have hqhi : q % p < p := Nat.mod_lt _ hp.pos
  have hqlo : 1 < q % p := by omega
  have hqtop : q % p < p - 1 := by omega
  have hL : smallChainLength p = p ∨ smallChainLength p = 2 * p := by
    simp only [mem_insert, mem_singleton] at hps
    rcases hps with rfl | rfl | rfl | rfl <;> norm_num [smallChainLength]
  have ht := small_chain_table hps
  have hbound (r : ℕ) (hr : ¬p ∣ r) :
      f p (smallChainLength p) (r % p) +
          f p (smallChainLength p) ((q * r) % p) ≤ 2 * smallChainResidual p ∧
      f p (smallChainLength p) (r % p) +
          f p (smallChainLength p) ((q * r) % p) +
          f p (smallChainLength p) ((q ^ 2 * r) % p) ≤ 3 * smallChainResidual p := by
    have hrlo : 0 < r % p := by
      apply Nat.pos_of_ne_zero
      exact fun hz => hr (Nat.dvd_of_mod_eq_zero hz)
    have hrhi : r % p < p := Nat.mod_lt _ hp.pos
    have hpq : ¬p ∣ q := fun h => hpm (h.trans hqm)
    have hr₂ : ¬p ∣ q * r := hp.not_dvd_mul hpq hr
    have hr₃ : ¬p ∣ q ^ 2 * r :=
      hp.not_dvd_mul (fun h => hpq (hp.dvd_of_dvd_pow h)) hr
    have hr₂lo : 0 < (q * r) % p := Nat.pos_of_ne_zero
      (fun hz => hr₂ (Nat.dvd_of_mod_eq_zero hz))
    have hr₃lo : 0 < (q ^ 2 * r) % p := Nat.pos_of_ne_zero
      (fun hz => hr₃ (Nat.dvd_of_mod_eq_zero hz))
    have he₂ : r % p * (q % p) % p = (q * r) % p := by
      rw [← Nat.mul_mod, Nat.mul_comm]
    have he₃ : r % p * (q % p) ^ 2 % p = (q ^ 2 * r) % p := by
      simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, Nat.mul_comm]
    have hh := ht ⟨r % p, hrhi⟩ ⟨q % p, hqhi⟩ hrlo hqlo hqtop
    change shortProfile p (smallChainLength p) (r % p) +
        shortProfile p (smallChainLength p) (r % p * (q % p) % p) ≤ _ ∧
      shortProfile p (smallChainLength p) (r % p) +
          shortProfile p (smallChainLength p) (r % p * (q % p) % p) +
          shortProfile p (smallChainLength p) (r % p * (q % p) ^ 2 % p) ≤ _ at hh
    rw [he₂, he₃, shortProfile_eq hL hrlo hrhi,
      shortProfile_eq hL hr₂lo (Nat.mod_lt _ hp.pos),
      shortProfile_eq hL hr₃lo (Nat.mod_lt _ hp.pos)] at hh
    exact hh
  exact divisor_chain_average_coprime (fun _ => Or.inr hq) hqm (fun _ => hpm)
    (fun r => f p (smallChainLength p) (r % p)) (smallChainResidual p)
    (fun r _ hr => (hbound r hr).1) (fun r _ hr => (hbound r hr).2)
end EN

namespace EN
open Finset
def smallPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17}
private theorem hasLP (N : ℕ) : ∃ s : Finset ℕ, s = (Ico 19 N).filter Nat.Prime := ⟨_, rfl⟩
noncomputable def largePrimes (N : ℕ) := Classical.choose (hasLP N)
theorem lp_eq (N : ℕ) : largePrimes N = (Ico 19 N).filter Nat.Prime :=
  Classical.choose_spec (hasLP N)
private theorem mem_largePrimes {p N : ℕ} :
    p ∈ largePrimes N ↔ (19 ≤ p ∧ p < N) ∧ p.Prime := by
  simp only [lp_eq, mem_filter, mem_Ico]
def primeFreePart (n p : ℕ) : ℕ := n / p ^ n.factorization p
def HasExceptionalInput (n : ℕ) : Prop :=
  ∃ p ∈ n.primeFactors, n / p ∈ exceptions ∨ primeFreePart n p ∈ exceptions
def smallLifts : Finset ℕ :=
  smallPrimes.biUnion fun p =>
    (exceptions.image (p * ·)) ∪
      (exceptions.filter fun e => ¬p ∣ e).biUnion fun e =>
        (Ico 1 (firstExponent p)).image fun a => p ^ a * e
def largeLiftExponents (p : ℕ) : Finset ℕ := Icc 1 (if p < 29 then 2 else 1)
private theorem hasLT : ∃ s : Finset (ℕ × ℕ × ℕ), s =
    (exceptions.biUnion fun e => (largePrimes 674).biUnion fun p =>
    (largeLiftExponents p).image fun a => (e, p, a)) := ⟨_, rfl⟩
noncomputable def largeLiftTriples := Classical.choose hasLT
theorem lt_eq_set : largeLiftTriples =
    (exceptions.biUnion fun e => (largePrimes 674).biUnion fun p =>
    (largeLiftExponents p).image fun a => (e, p, a)) := Classical.choose_spec hasLT
def largeLiftValue (v : ℕ × ℕ × ℕ) : ℕ := v.2.1 ^ v.2.2 * v.1
def boxPrimes : Fin 7 → ℕ := ![2, 3, 5, 7, 11, 13, 17]
def mainCaps : Fin 7 → ℕ := ![17, 7, 3, 2, 1, 1, 1]
def mainBox : Finset (Fin 7 → ℕ) :=
  Fintype.piFinset fun i => range (mainCaps i + 1)
def mainBoxValue (v : Fin 7 → ℕ) : ℕ := ∏ i, boxPrimes i ^ v i
def residueCap (q : ℕ) : ℕ :=
  if q = 2 then 17 else if q = 3 then 7 else if q = 5 then 4 else
  if q = 7 then 3 else if q = 11 then 2 else if q = 13 then 2 else 1
def residueBox (p : ℕ) : Finset (Fin p → ℕ) :=
  Fintype.piFinset fun q => range ((if q.val.Prime then residueCap q.val else 0) + 1)
def residueBoxValue (p : ℕ) (v : Fin p → ℕ) : ℕ := p * ∏ q, q.val ^ v q
def extraValues : Finset ℕ := {625, 6875, 343, 4459, 121, 169}
def BaseOK : Prop := ∀ n ∈ Icc 1 5040, Good n
def SmallLiftsOK : Prop := ∀ n ∈ smallLifts, Good n
def LargeLiftsOK : Prop :=
  ∀ v ∈ largeLiftTriples, hHat (largeLiftValue v) < ((largeLiftValue v).divisors.card : ℚ)
def ResidueTreeOK : Prop :=
  ∀ p ∈ largePrimes 107, ∀ v ∈ residueBox p,
    hHat (residueBoxValue p v / p) ≤ ((residueBoxValue p v / p).divisors.card : ℚ) →
    hHat (residueBoxValue p v) < ((residueBoxValue p v).divisors.card : ℚ)
def MainBoxOK : Prop := ∀ v ∈ mainBox, Good (mainBoxValue v)
def ExtraOK : Prop := ∀ n ∈ extraValues, Good n
private theorem good_uniform_bound {n : ℕ} (h : Good n) :
    hHat n ≤ (8 / 7 : ℚ) * n.divisors.card := by
  unfold Good at h
  split_ifs at h with hn
  · linarith [h.2]
  · have ht : (0 : ℚ) ≤ n.divisors.card := Nat.cast_nonneg _
    linarith
private theorem good_nonexception_bound {n : ℕ} (h : Good n) (hn : n ∉ exceptions) :
    hHat n ≤ (n.divisors.card : ℚ) := by
  exact (by simpa only [Good, hn, ↓reduceIte] using h :
    hHat n < (n.divisors.card : ℚ)).le
private theorem nonexceptional_inputs {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (h : ¬HasExceptionalInput n) :
    n / p ∉ exceptions ∧ primeFreePart n p ∉ exceptions := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  constructor
  · intro he
    exact h ⟨p, hmem, Or.inl he⟩
  · intro he
    exact h ⟨p, hmem, Or.inr he⟩
private theorem induction_inputs_lt {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    0 < n / p ∧ n / p < n ∧ 0 < primeFreePart n p ∧ primeFreePart n p < n := by
  have ha := hp.factorization_pos_of_dvd hn.ne' hpn
  have hm : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
  have hpow : 1 < p ^ n.factorization p := one_lt_pow₀ hp.one_lt (by omega)
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos, Nat.div_lt_self hn hp.one_lt,
    hm, Nat.div_lt_self hn hpow⟩
private theorem induction_input_bounds {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (ih : ∀ k < n, 0 < k → Good k) (h : ¬HasExceptionalInput n) :
    hHat (primeFreePart n p) ≤ ((primeFreePart n p).divisors.card : ℚ) ∧
      hHat (n / p) ≤ ((n / p).divisors.card : ℚ) := by
  obtain ⟨hpos, hlt, hmpos, hmlt⟩ := induction_inputs_lt hn hp hpn
  obtain ⟨he, hem⟩ := nonexceptional_inputs hn hp hpn h
  exact ⟨good_nonexception_bound (ih _ hmlt hmpos) hem,
    good_nonexception_bound (ih _ hlt hpos) he⟩
private theorem prime_lt_nineteen {p : ℕ} (hp : p.Prime) (h : p < 19) :
    p ∈ smallPrimes := by
  interval_cases p <;> norm_num [smallPrimes] at *
private theorem prime_lt_677_le_673 {p : ℕ} (hp : p.Prime) (h : p < 677) :
    p ≤ 673 := by
  by_contra hh
  have hlow : 674 ≤ p := by omega
  interval_cases p <;> norm_num at hp
private theorem large_lift_exponent_mem {p a : ℕ} (hp : 19 ≤ p)
    (ha : 0 < a) (hcut : a < firstExponent p) : a ∈ largeLiftExponents p := by
  simp only [largeLiftExponents, mem_Icc]
  unfold firstExponent at hcut
  split_ifs at hcut <;> split_ifs <;> omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem exceptional_lift_coverage {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p < 677)
    (hexp : ∀ p ∈ n.primeFactors, n.factorization p < firstExponent p)
    (h : HasExceptionalInput n) :
    n ∈ smallLifts ∨ ∃ v ∈ largeLiftTriples, n = largeLiftValue v := by
  obtain ⟨p, hpn, he | he⟩ := h
  all_goals have hp := (Nat.mem_primeFactors.mp hpn).1
  all_goals have hpd := (Nat.mem_primeFactors.mp hpn).2.1
  · have hnval : n = p * (n / p) := (Nat.mul_div_cancel' hpd).symm
    by_cases hps : p < 19
    · left
      apply mem_biUnion.mpr
      refine ⟨p, prime_lt_nineteen hp hps, mem_union_left _ ?_⟩
      exact mem_image.mpr ⟨n / p, he, hnval.symm⟩
    · right
      refine ⟨(n / p, p, 1), ?_, ?_⟩
      · rw [lt_eq_set]
        apply mem_biUnion.mpr
        refine ⟨n / p, he, mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
        · simp only [lp_eq, mem_filter, mem_Ico]
          exact ⟨⟨by omega, by have := prime_lt_677_le_673 hp (hprime p hpn); omega⟩, hp⟩
        · apply mem_image.mpr
          refine ⟨1, ?_, rfl⟩
          unfold largeLiftExponents
          split_ifs <;> simp
      · simpa only [largeLiftValue, pow_one] using hnval
  · have hm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
    have hnval : n = p ^ n.factorization p * primeFreePart n p :=
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    have ha : 0 < n.factorization p := hp.factorization_pos_of_dvd hn.ne' hpd
    by_cases hps : p < 19
    · left
      apply mem_biUnion.mpr
      refine ⟨p, prime_lt_nineteen hp hps, mem_union_right _ ?_⟩
      apply mem_biUnion.mpr
      refine ⟨primeFreePart n p, mem_filter.mpr ⟨he, hm⟩, ?_⟩
      exact mem_image.mpr ⟨n.factorization p, mem_Ico.mpr ⟨ha, hexp p hpn⟩,
        hnval.symm⟩
    · right
      refine ⟨(primeFreePart n p, p, n.factorization p), ?_, hnval⟩
      rw [lt_eq_set]
      apply mem_biUnion.mpr
      refine ⟨primeFreePart n p, he, mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
      · simp only [lp_eq, mem_filter, mem_Ico]
        exact ⟨⟨by omega, by have := prime_lt_677_le_673 hp (hprime p hpn); omega⟩, hp⟩
      · exact mem_image.mpr ⟨n.factorization p,
          large_lift_exponent_mem (by omega) ha (hexp p hpn), rfl⟩
def BelowSecondCutoffs (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, n.factorization p < secondExponent p
def SmallChainSurvivor (n : ℕ) : Prop :=
  ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), smallChainExponent p ≤ n.factorization p →
    ∀ q ∈ n.primeFactors, q = p ∨ q % p = 1 ∨ q % p = p - 1
private theorem factorization_zero_of_not_mem {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  apply Finsupp.notMem_support_iff.mp
  simpa only [Nat.support_factorization] using hp
private theorem small_factorization_bound {n : ℕ} (h : BelowSecondCutoffs n) (p : ℕ) :
    n.factorization p < secondExponent p := by
  by_cases hp : p ∈ n.primeFactors
  · exact h p hp
  · rw [factorization_zero_of_not_mem hp]
    unfold secondExponent
    split_ifs <;> omega
private theorem small_factorization_reconstruction {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p ≤ 17) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
      7 ^ n.factorization 7 * 11 ^ n.factorization 11 * 13 ^ n.factorization 13 *
      17 ^ n.factorization 17 := by
  have hs : n.primeFactors ⊆ smallPrimes := by
    intro p hp
    exact prime_lt_nineteen (Nat.prime_of_mem_primeFactors hp) (by
      have := hprime p hp
      omega)
  have he : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ smallPrimes, p ^ n.factorization p := by
    apply prod_subset hs
    intro p _ hp
    rw [factorization_zero_of_not_mem hp, pow_zero]
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at he
  simpa [smallPrimes, mul_assoc] using he
private theorem chain_forces_zero {n p q : ℕ} (h : SmallChainSurvivor n)
    (hp : p ∈ ({5, 7, 11, 13} : Finset ℕ)) (ha : smallChainExponent p ≤ n.factorization p)
    (hq : ¬(q = p ∨ q % p = 1 ∨ q % p = p - 1)) : n.factorization q = 0 := by
  apply factorization_zero_of_not_mem
  intro hmem
  exact hq (h p hp ha q hmem)
private theorem small_survivor_coverage {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p ≤ 17) (hcut : BelowSecondCutoffs n)
    (hchain : SmallChainSurvivor n) :
    (∃ v ∈ mainBox, n = mainBoxValue v) ∨ n ∈ extraValues := by
  have h2 := small_factorization_bound hcut 2
  have h3 := small_factorization_bound hcut 3
  have h5 := small_factorization_bound hcut 5
  have h7 := small_factorization_bound hcut 7
  have h11 := small_factorization_bound hcut 11
  have h13 := small_factorization_bound hcut 13
  have h17 := small_factorization_bound hcut 17
  change n.factorization 2 < 18 at h2
  change n.factorization 3 < 8 at h3
  change n.factorization 5 < 5 at h5
  change n.factorization 7 < 4 at h7
  change n.factorization 11 < 3 at h11
  change n.factorization 13 < 3 at h13
  change n.factorization 17 < 2 at h17
  have hnprod := small_factorization_reconstruction hn hprime
  by_cases he11 : 2 ≤ n.factorization 11
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 5, 7, 13, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 11) (by simp) (by
        simpa [smallChainExponent] using he11)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 11 = 2 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 5 (by simp), hz 7 (by simp),
      hz 13 (by simp), hz 17 (by simp), he] at hnprod
    norm_num at hnprod
    simp [extraValues, hnprod]
  by_cases he13 : 2 ≤ n.factorization 13
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 5, 7, 11, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 13) (by simp) (by
        simpa [smallChainExponent] using he13)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 13 = 2 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 5 (by simp), hz 7 (by simp),
      hz 11 (by simp), hz 17 (by simp), he] at hnprod
    norm_num at hnprod
    simp [extraValues, hnprod]
  by_cases he5 : 4 ≤ n.factorization 5
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 7, 13, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 5) (by simp) (by
        simpa [smallChainExponent] using he5)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 5 = 4 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 7 (by simp),
      hz 13 (by simp), hz 17 (by simp), he] at hnprod
    have h11' : n.factorization 11 = 0 ∨ n.factorization 11 = 1 := by omega
    rcases h11' with he | he
    all_goals
      rw [he] at hnprod
      norm_num at hnprod
      simp [extraValues, hnprod]
  by_cases he7 : 3 ≤ n.factorization 7
  · have hz (q : ℕ) (hq : q ∈ ({2, 3, 5, 11, 17} : Finset ℕ)) :
        n.factorization q = 0 := by
      apply chain_forces_zero hchain (p := 7) (by simp) (by
        simpa [smallChainExponent] using he7)
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have he : n.factorization 7 = 3 := by omega
    right
    simp only [hz 2 (by simp), hz 3 (by simp), hz 5 (by simp),
      hz 11 (by simp), hz 17 (by simp), he] at hnprod
    have h13' : n.factorization 13 = 0 ∨ n.factorization 13 = 1 := by omega
    rcases h13' with he | he
    all_goals
      rw [he] at hnprod
      norm_num at hnprod
      simp [extraValues, hnprod]
  · left
    let v : Fin 7 → ℕ := fun i => n.factorization (boxPrimes i)
    refine ⟨v, ?_, ?_⟩
    · simp only [mainBox, Fintype.mem_piFinset, mem_range]
      intro i
      fin_cases i <;> simp [v, boxPrimes, mainCaps] <;> omega
    · simpa [mainBoxValue, Fin.prod_univ_seven, v, boxPrimes, mul_assoc] using hnprod
private theorem residueCap_succ {q : ℕ} (hq : q.Prime) :
    residueCap q + 1 = secondExponent q := by
  by_cases h17 : 17 ≤ q
  · unfold residueCap secondExponent
    split_ifs <;> omega
  · have h16 : q ≤ 16 := by omega
    interval_cases q <;> norm_num at hq
    all_goals norm_num [residueCap, secondExponent]
private theorem residue_box_representation {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ p)
    (he : n.factorization p = 1) (hcut : BelowSecondCutoffs n) :
    ∃ v ∈ residueBox p, n = residueBoxValue p v := by
  let v : Fin p → ℕ := fun q => n.factorization q.val
  have hsubset : n.primeFactors.erase p ⊆ range p := by
    intro q hq
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    exact mem_range.mpr (lt_of_le_of_ne (hmax q hq) hne)
  have hprod : (∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q) =
      ∏ q ∈ range p, q ^ n.factorization q := by
    apply prod_subset hsubset
    intro q hq hnot
    have hne : q ≠ p := by
      have hlt := mem_range.mp hq
      omega
    rw [factorization_zero_of_not_mem (by
      intro hm
      exact hnot (mem_erase.mpr ⟨hne, hm⟩)), pow_zero]
  have heq := mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp
  rw [he, pow_one, hprod, ← Nat.prod_primeFactors_pow_factorization hn.ne',
    Finset.prod_range] at heq
  refine ⟨v, ?_, heq.symm⟩
  simp only [residueBox, Fintype.mem_piFinset, mem_range]
  intro q
  change n.factorization q.val < (if q.val.Prime then residueCap q.val else 0) + 1
  by_cases hq : q.val.Prime
  · rw [if_pos hq]
    have h := small_factorization_bound hcut q.val
    simpa only [residueCap_succ hq] using h
  · rw [if_neg hq, Nat.factorization_eq_zero_of_not_prime _ hq]
    omega
private theorem ordinary_survivor_coverage {n : ℕ} (hn : 0 < n)
    (hprime : ∀ p ∈ n.primeFactors, p < 107) (hcut : BelowSecondCutoffs n)
    (hchain : SmallChainSurvivor n) :
    (∃ v ∈ mainBox, n = mainBoxValue v) ∨ n ∈ extraValues ∨
      ∃ p ∈ largePrimes 107, ∃ v ∈ residueBox p, n = residueBoxValue p v := by
  by_cases hlarge : ∃ p ∈ n.primeFactors, 19 ≤ p
  · obtain ⟨q, hq, hq19⟩ := hlarge
    have hne : n.primeFactors.Nonempty := ⟨q, hq⟩
    let p := n.primeFactors.max' hne
    have hp : p ∈ n.primeFactors := max'_mem _ _
    have hmax : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq => le_max' _ q hq
    have hp19 : 19 ≤ p := hq19.trans (hmax q hq)
    have hpexp := hcut p hp
    have hppos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have he : n.factorization p = 1 := by
      unfold secondExponent at hpexp
      split_ifs at hpexp <;> omega
    obtain ⟨v, hv, hnv⟩ := residue_box_representation hn hp hmax he hcut
    right
    right
    refine ⟨p, mem_largePrimes.mpr ⟨⟨hp19, hprime p hp⟩,
      Nat.prime_of_mem_primeFactors hp⟩, v, hv, hnv⟩
  · have hs : ∀ p ∈ n.primeFactors, p ≤ 17 := by
      intro p hp
      have hl : p < 19 := by
        by_contra hh
        exact hlarge ⟨p, hp, by omega⟩
      have hm := prime_lt_nineteen (Nat.prime_of_mem_primeFactors hp) hl
      simp only [smallPrimes, mem_insert, mem_singleton] at hm
      omega
    exact (small_survivor_coverage hn hs hcut hchain).imp_right Or.inl
private theorem prime_factor_induction_step {n p L : ℕ} {bA bB F : ℚ}
    (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) (hL : 0 < L)
    (hA : hHat (primeFreePart n p) ≤ bA * (primeFreePart n p).divisors.card)
    (hB : hHat (n / p) ≤ bB * (n / p).divisors.card)
    (hF : (∑ d ∈ (primeFreePart n p).divisors, f p L (d % p)) /
      ((primeFreePart n p).divisors.card : ℚ) ≤ F)
    (hTest : KernelTest (n.factorization p) p L bA bB F) :
    hHat n < (n.divisors.card : ℚ) := by
  have ha := hp.factorization_pos_of_dvd hn.ne' hpn
  have hpm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
  have hnval : n = p ^ n.factorization p * primeFreePart n p :=
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have htau : (n / p).divisors.card = n.factorization p * (primeFreePart n p).divisors.card := by
    conv_lhs => rw [hnval]
    rw [prime_power_mul_div hp.pos ha]
    rw [card_divisors_prime_power_mul hp hpm]
    congr 1
    omega
  have hB' : hHat ((p ^ n.factorization p * primeFreePart n p) / p) ≤
      bB * n.factorization p * (primeFreePart n p).divisors.card := by
    rw [← hnval]
    simpa only [htau, Nat.cast_mul, mul_assoc] using hB
  have hres := kernel_criterion_residue_average hp hpm hL hA hB' hF hTest
  simpa only [← hnval] using hres
private theorem first_exponent_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (ih : ∀ k < n, 0 < k → Good k) (ha : firstExponent p ≤ n.factorization p) :
    hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hpos, hlt, hmpos, hmlt⟩ := induction_inputs_lt hn hp hpn
  apply prime_factor_induction_step hn hp hpn (L := firstLength p)
    (bA := 8 / 7) (bB := 8 / 7) (F := firstResidual p)
  · unfold firstLength
    split_ifs <;> norm_num
  · exact good_uniform_bound (ih _ hmlt hmpos)
  · exact good_uniform_bound (ih _ hlt hpos)
  · exact divisor_residue_average_le hp.pos hmpos (Nat.not_dvd_ordCompl hp hn.ne')
      (first_residual_max hp).1
  · exact first_cutoff_exponent hp ha
private theorem second_exponent_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (ih : ∀ k < n, 0 < k → Good k) (hno : ¬HasExceptionalInput n)
    (ha : secondExponent p ≤ n.factorization p) : hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hA, hB⟩ := induction_input_bounds hn hp hpn ih hno
  have hmpos : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
  apply prime_factor_induction_step hn hp hpn (L := secondLength p)
    (bA := 1) (bB := 1) (F := secondResidual p)
  · unfold secondLength
    split_ifs <;> norm_num
  · simpa using hA
  · simpa using hB
  · exact divisor_residue_average_le hp.pos hmpos (Nat.not_dvd_ordCompl hp hn.ne')
      (second_residual_max hp).1
  · exact second_cutoff_exponent hp ha
theorem prime_below_residue_ne_signed_one {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp₅ : 5 ≤ p) (hqp : q < p) :
    (q : ZMod p) ≠ 1 ∧ (q : ZMod p) ≠ -1 := by
  constructor
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hqp, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
    have := hq.two_le
    omega
  · intro he
    have hd : p ∣ q + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [he]
      ring
    have hle : p ≤ q + 1 := Nat.le_of_dvd (by omega) hd
    have heqp : q + 1 = p := by omega
    have hpodd := hp.eq_two_or_odd
    have hqodd := hq.eq_two_or_odd
    omega
private theorem largest_prime_induction_step {n p : ℕ} {b : ℚ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n) (hp11 : 11 ≤ p)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p)
    (hA : hHat (primeFreePart n p) ≤ b * (primeFreePart n p).divisors.card)
    (hB : hHat (n / p) ≤ b * (n / p).divisors.card)
    (hTest : KernelTest (n.factorization p) p (2 * p) b b (3 / 4)) :
    hHat n < (n.divisors.card : ℚ) := by
  by_cases hm : primeFreePart n p = 1
  · have hnval := Nat.ordProj_mul_ordCompl_eq_self n p
    change p ^ n.factorization p * primeFreePart n p = n at hnval
    rw [hm, mul_one] at hnval
    rw [← hnval]
    have hb := hHat_prime_pow_le hp (n.factorization p)
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    push_cast
    linarith only [hb]
  · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm
    have hpm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
    have hqn : q ∣ n := hqm.trans (Nat.ordCompl_dvd n p)
    have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
    have hqp : q < p := lt_of_le_of_ne (hmax q hqmem) (by
      intro h
      subst q
      exact hpm hqm)
    have hmpos : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
    have hsum := (residue_average_three_quarters hp.two_le (by omega) (by omega)).1.mpr
      ⟨q, Nat.mem_divisors.mpr ⟨hqm, hmpos.ne'⟩,
        prime_below_residue_ne_signed_one hp hq (by omega) hqp⟩
    have ht : (0 : ℚ) < (primeFreePart n p).divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hmpos.ne'⟩
    exact prime_factor_induction_step hn hp hpn (by have := hp.pos; omega)
      hA hB ((div_le_iff₀ ht).mpr hsum.le) (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hTest)
private theorem first_largest_prime_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hmax : ∀ q ∈ n.primeFactors, q ≤ p) (hp677 : 677 ≤ p)
    (ih : ∀ k < n, 0 < k → Good k) : hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hpos, hlt, hmpos, hmlt⟩ := induction_inputs_lt hn hp hpn
  exact largest_prime_induction_step hn hp hpn (by omega) hmax
    (good_uniform_bound (ih _ hmlt hmpos)) (good_uniform_bound (ih _ hlt hpos))
    (largest_prime_test_eight_sevenths (by omega : 676 ≤ p)
      (hp.factorization_pos_of_dvd hn.ne' hpn))
private theorem second_largest_prime_closes {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hmax : ∀ q ∈ n.primeFactors, q ≤ p) (hp107 : 107 ≤ p)
    (ih : ∀ k < n, 0 < k → Good k) (hno : ¬HasExceptionalInput n) :
    hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hA, hB⟩ := induction_input_bounds hn hp hpn ih hno
  exact largest_prime_induction_step hn hp hpn (by omega) hmax
    (by simpa using hA) (by simpa using hB)
    (largest_prime_test_one (by omega : 105 ≤ p) (hp.factorization_pos_of_dvd hn.ne' hpn))
private theorem small_chain_closes {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hqp : q ≠ p)
    (hps : p ∈ ({5, 7, 11, 13} : Finset ℕ))
    (ha : smallChainExponent p ≤ n.factorization p)
    (hq1 : q % p ≠ 1) (hqm1 : q % p ≠ p - 1)
    (ih : ∀ k < n, 0 < k → Good k) (hno : ¬HasExceptionalInput n) :
    hHat n < (n.divisors.card : ℚ) := by
  obtain ⟨hA, hB⟩ := induction_input_bounds hn hp hpn ih hno
  have hpm : ¬p ∣ primeFreePart n p := Nat.not_dvd_ordCompl hp hn.ne'
  have hpq : ¬p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
  have hqm : q ∣ primeFreePart n p := Nat.dvd_ordCompl_of_dvd_not_dvd hqn hpq
  have hsum := small_chain_average hp hq hps hqm hpm hq1 hqm1
  have hmpos : 0 < primeFreePart n p := Nat.ordCompl_pos p hn.ne'
  have ht : (0 : ℚ) < (primeFreePart n p).divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hmpos.ne'⟩
  apply prime_factor_induction_step hn hp hpn (L := smallChainLength p)
    (bA := 1) (bB := 1) (F := smallChainResidual p)
  · unfold smallChainLength
    split_ifs <;> norm_num
  · simpa using hA
  · simpa using hB
  · exact (div_le_iff₀ ht).mpr hsum
  · exact small_chain_test hps ha
private theorem outside_exceptions_of_gt {n : ℕ} (hn : 5040 < n) : n ∉ exceptions := by
  simp only [exceptions, mem_insert, mem_singleton]
  omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem finite_survivor_good (hsmall : SmallLiftsOK) (hlarge : LargeLiftsOK)
    (htree : ResidueTreeOK) (hextra : ExtraOK)
    {n : ℕ} (hbox : ∀ v ∈ mainBox, n ≠ mainBoxValue v) (hn : 5040 < n) (ih : ∀ k < n, 0 < k → Good k)
    (hprime : ∀ p ∈ n.primeFactors, p < 677)
    (hexp : ∀ p ∈ n.primeFactors, n.factorization p < firstExponent p)
    (hordinary : ¬HasExceptionalInput n →
      (∀ p ∈ n.primeFactors, p < 107) ∧ BelowSecondCutoffs n ∧ SmallChainSurvivor n) :
    Good n := by
  have hnE := outside_exceptions_of_gt hn
  unfold LargeLiftsOK at hlarge
  by_cases he : HasExceptionalInput n
  · obtain hs | ⟨v, hv, hnv⟩ := exceptional_lift_coverage (by omega) hprime hexp he
    · exact hsmall n hs
    · have h : hHat (largeLiftValue v) < ((largeLiftValue v).divisors.card : ℚ) := hlarge v hv
      simpa only [Good, hnE, ↓reduceIte, ← hnv] using h
  · obtain ⟨hprime', hexp', hchain⟩ := hordinary he
    obtain ⟨v, hv, hnv⟩ | hs | ⟨p, hp, v, hv, hnv⟩ :=
      ordinary_survivor_coverage (by omega) hprime' hexp' hchain
    · exact False.elim (hbox v hv hnv)
    · exact hextra n hs
    · have h := htree p hp v hv
      rw [← hnv] at h
      have hpn : p ∣ n := by
        rw [hnv]
        exact dvd_mul_right _ _
      have hp' : p.Prime := (mem_largePrimes.mp hp).2
      have hB := (induction_input_bounds (by omega) hp' hpn ih he).2
      simpa only [Good, hnE, ↓reduceIte] using h hB
private theorem largest_prime_above {n q : ℕ} (hq : q ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, q ≤ p ∧ ∀ r ∈ n.primeFactors, r ≤ p := by
  have hne : n.primeFactors.Nonempty := ⟨q, hq⟩
  exact ⟨n.primeFactors.max' hne, max'_mem _ _, le_max' _ _ hq,
    fun r hr => le_max' _ _ hr⟩
set_option maxHeartbeats 2000000 in
private theorem locate (hsmall : SmallLiftsOK)
    (hlarge : LargeLiftsOK) (htree : ResidueTreeOK) (hextra : ExtraOK)
    {n : ℕ} (hnlarge : 5040 < n) (ih : ∀ k < n, 0 < k → Good k)
    (hfail : ¬ hHat n < (n.divisors.card : ℚ)) :
    ∃ v ∈ mainBox, n = mainBoxValue v := by
    by_contra! hbox
    have hn : 0 < n := by omega
    apply hfail
    suffices hg : Good n by
      simpa only [Good, outside_exceptions_of_gt hnlarge, ↓reduceIte] using hg
    apply finite_survivor_good hsmall hlarge htree hextra hbox hnlarge ih
    · intro q hq
      by_contra hqbig
      obtain ⟨p, hp, hqp, hmax⟩ := largest_prime_above hq
      exact hfail (first_largest_prime_closes hn (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) hmax (by omega) ih)
    · intro p hp
      by_contra ha
      exact hfail (first_exponent_closes hn (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) ih (by omega))
    · intro hno
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        by_contra hqbig
        obtain ⟨p, hp, hqp, hmax⟩ := largest_prime_above hq
        exact hfail (second_largest_prime_closes hn (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) hmax (by omega) ih hno)
      · intro p hp
        by_contra ha
        exact hfail (second_exponent_closes hn (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) ih hno (by omega))
      · intro p hps ha q hq
        by_contra hbad
        simp only [not_or] at hbad
        have hp : p.Prime := by
          simp only [mem_insert, mem_singleton] at hps
          rcases hps with rfl | rfl | rfl | rfl <;> norm_num
        have ha0 : 0 < smallChainExponent p := by
          unfold smallChainExponent
          split_ifs <;> norm_num
        have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
        exact hfail (small_chain_closes hn hp hpn (Nat.prime_of_mem_primeFactors hq)
          (Nat.dvd_of_mem_primeFactors hq) hbad.1 hps ha hbad.2.1 hbad.2.2 ih hno)
end EN
namespace EN
open Finset
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b
def pairNat (c : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  (ds.map fun x => (ds.map fun y => if x < y then c (y - x) else 0).sum).sum
def pairRat (ds : List ℕ) : ℚ :=
  (ds.map fun x => (ds.map fun y =>
    if x < y then ((y - x : ℕ) : ℚ)⁻¹ else 0).sum).sum
def pairUpper (Q : ℕ) (ds : List ℕ) : ℕ := pairNat (ceilDiv Q) ds
def pairLower (Q : ℕ) (ds : List ℕ) : ℕ := pairNat (Q / ·) ds
private theorem ceilDiv_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hdiv := Nat.mod_add_div (a + b - 1) b
  unfold ceilDiv
  rw [Nat.mul_comm b] at hdiv
  omega
private theorem floor_reciprocal_le (Q g : ℕ) (hg : 0 < g) :
    (Q / g : ℕ) ≤ (Q : ℚ) * (g : ℚ)⁻¹ := by
  have h := Nat.div_mul_le_self Q g
  have h' : ((Q / g : ℕ) : ℚ) * g ≤ Q := by exact_mod_cast h
  exact (le_div_iff₀ (by exact_mod_cast hg)).mpr h'
theorem reciprocal_le_ceil (Q g : ℕ) :
    (Q : ℚ) * (g : ℚ)⁻¹ ≤ ceilDiv Q g := by
  by_cases hg : g = 0
  · simp [hg, ceilDiv]
  have hg : 0 < g := Nat.pos_of_ne_zero hg
  have h' : (Q : ℚ) ≤ (ceilDiv Q g : ℚ) * g := by
    exact_mod_cast ceilDiv_mul_ge Q g hg
  exact (div_le_iff₀ (by exact_mod_cast hg)).mpr h'
private theorem sum_cast (xs : List ℕ) :
    ((xs.sum : ℕ) : ℚ) = (xs.map (Nat.cast : ℕ → ℚ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]
private theorem sum_scale (xs : List ℚ) (Q : ℚ) :
    Q * xs.sum = (xs.map (Q * ·)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]
private theorem sum_compare (xs : List ℕ) (f g : ℕ → ℚ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))
private theorem sum_list_finset (xs : List ℕ) (hx : xs.Nodup) (f : ℕ → ℚ) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hx
    simp [List.toFinset_cons, h.1, ih h.2]
theorem pairRat_eq_pairSum (ds : List ℕ) (hd : ds.Nodup) :
    pairRat ds = pairSum ds.toFinset := by
  unfold pairRat pairSum
  rw [sum_list_finset ds hd]
  exact Finset.sum_congr rfl fun x _ => sum_list_finset ds hd _
private theorem pair_rounding_bounds (Q : ℕ) (ds : List ℕ) :
    (pairLower Q ds : ℚ) ≤ Q * pairRat ds ∧
      (Q : ℚ) * pairRat ds ≤ pairUpper Q ds := by
  have point (x y : ℕ) :
      ((if x < y then Q / (y - x) else 0 : ℕ) : ℚ) ≤
        (Q : ℚ) * (if x < y then ((y - x : ℕ) : ℚ)⁻¹ else 0) ∧
      (Q : ℚ) * (if x < y then ((y - x : ℕ) : ℚ)⁻¹ else 0) ≤
        ((if x < y then ceilDiv Q (y - x) else 0 : ℕ) : ℚ) := by
    split_ifs with h
    · exact ⟨floor_reciprocal_le Q _ (Nat.sub_pos_of_lt h),
        reciprocal_le_ceil Q _⟩
    · simp
  unfold pairLower pairUpper pairNat pairRat
  simp only [sum_cast, List.map_map, Function.comp_def, sum_scale]
  constructor
  · apply sum_compare
    intro x _
    exact sum_compare ds _ _ fun y _ => (point x y).1
  · apply sum_compare
    intro x _
    exact sum_compare ds _ _ fun y _ => (point x y).2
theorem hHat_lt_of_pairUpper {n Q t : ℕ} {ds : List ℕ}
    (hQ : 0 < Q) (hd : ds.Nodup) (he : ds.toFinset = n.divisors)
    (ht : n.divisors.card = t) (h : pairUpper Q ds < Q * t) : hHat n < (n.divisors.card : ℚ) := by
  have hb := (pair_rounding_bounds Q ds).2
  rw [pairRat_eq_pairSum ds hd, he] at hb
  have hh : (pairUpper Q ds : ℚ) < (Q : ℚ) * t := by exact_mod_cast h
  rw [ht]
  change hHat n < (t : ℚ)
  have hq : (0 : ℚ) < Q := by exact_mod_cast hQ
  change (Q : ℚ) * hHat n ≤ _ at hb
  nlinarith
theorem exceptional_of_pairBounds {n Q t : ℕ} {ds : List ℕ}
    (hQ : 0 < Q) (hd : ds.Nodup) (he : ds.toFinset = n.divisors)
    (ht : n.divisors.card = t) (hlo : Q * t < pairLower Q ds)
    (hhi : 7 * pairUpper Q ds < 8 * Q * t) :
    (n.divisors.card : ℚ) < hHat n ∧ 7 * hHat n < 8 * (n.divisors.card : ℚ) := by
  obtain ⟨hl, hu⟩ := pair_rounding_bounds Q ds
  rw [pairRat_eq_pairSum ds hd, he] at hl hu
  change (pairLower Q ds : ℚ) ≤ (Q : ℚ) * hHat n at hl
  change (Q : ℚ) * hHat n ≤ (pairUpper Q ds : ℚ) at hu
  have hlo' : (Q : ℚ) * t < pairLower Q ds := by exact_mod_cast hlo
  have hhi' : (7 : ℚ) * pairUpper Q ds < 8 * Q * t := by exact_mod_cast hhi
  have hq : (0 : ℚ) < Q := by exact_mod_cast hQ
  rw [ht]
  constructor <;> nlinarith
end EN

namespace EN
def checkPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun d => decide (d < 2) || decide (p % d ≠ 0))
theorem checkPrime_iff (p : ℕ) : checkPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro d hd hds hdiv
    have ht := h d (by omega)
    rcases ht with ht | ht
    · omega
    · exact ht (Nat.mod_eq_zero_of_dvd hdiv)
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro d hd
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · exact Or.inr (fun hz => h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hz))
def certificatePrimeDecidable (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff' (checkPrime p = true) (checkPrime_iff p).symm
def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, a) :: fs => p ^ a * factorValue fs
def factorTau : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, a) :: fs => (a + 1) * factorTau fs
def checkFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: fs =>
      @decide p.Prime (certificatePrimeDecidable p) &&
        decide (¬p ∣ factorValue fs) && checkFactors fs
theorem checkFactors_sound {fs : List (ℕ × ℕ)} (h : checkFactors fs = true) :
    0 < factorValue fs ∧ (factorValue fs).divisors.card = factorTau fs := by
  induction fs with
  | nil => simp [factorValue, factorTau]
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, ht⟩ := ih h.2
    constructor
    · exact Nat.mul_pos (pow_pos h.1.1.pos _) hm
    · change (p ^ a * factorValue fs).divisors.card = (a + 1) * factorTau fs
      rw [card_divisors_prime_power_mul h.1.1 h.1.2, ← ht]
def checkIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: ds => Nat.blt a b && checkIncreasing (b :: ds)
private theorem checkIncreasing_iff (ds : List ℕ) :
    checkIncreasing ds = true ↔ ds.IsChain (· < ·) := by
  induction ds with
  | nil => simp [checkIncreasing]
  | cons a ds ih =>
    cases ds with
    | nil => simp [checkIncreasing]
    | cons b ds =>
      change ((Nat.blt a b && checkIncreasing (b :: ds)) = true) ↔ _
      simp only [Bool.and_eq_true, Nat.blt_eq, ih,
        List.isChain_cons_cons]
def checkDivisors (n : ℕ) (fs : List (ℕ × ℕ)) (ds : List ℕ) : Bool :=
  checkFactors fs && decide (factorValue fs = n) &&
    checkIncreasing ds &&
    ds.all (fun d => decide (n % d = 0)) &&
    decide (ds.length = factorTau fs)
theorem checkDivisors_sound {n : ℕ} {fs : List (ℕ × ℕ)} {ds : List ℕ}
    (h : checkDivisors n fs ds = true) :
    ds.Pairwise (· < ·) ∧ ds.toFinset = n.divisors ∧ n.divisors.card = ds.length := by
  simp only [checkDivisors, Bool.and_eq_true, decide_eq_true_eq, checkIncreasing_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hf, hn⟩, hs⟩, hd⟩, hl⟩ := h
  obtain ⟨hnpos, ht⟩ := checkFactors_sound hf
  rw [hn] at hnpos ht
  have hsorted : ds.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hs
  have hsub : ds.toFinset ⊆ n.divisors := by
    intro d hdmem
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hd d (List.mem_toFinset.mp hdmem)), hnpos.ne'⟩
  have hcard : ds.toFinset.card = n.divisors.card := by
    rw [List.toFinset_card_of_nodup hsorted.nodup]
    exact hl.trans ht.symm
  exact ⟨hsorted, Finset.eq_of_subset_of_card_le hsub hcard.ge, ht.trans hl.symm⟩
end EN

namespace EN
structure NumberCertificate where
  number : ℕ
  factors : List (ℕ × ℕ)
  divisors : List ℕ
def checkGood (Q : ℕ) (c : NumberCertificate) : Bool :=
  decide (0 < Q) && checkDivisors c.number c.factors c.divisors &&
    if c.number ∈ exceptions then
      decide (Q * c.divisors.length < pairLower Q c.divisors ∧
        7 * pairUpper Q c.divisors < 8 * Q * c.divisors.length)
    else decide (pairUpper Q c.divisors < Q * c.divisors.length)
theorem checkGood_sound {Q : ℕ} {c : NumberCertificate} (h : checkGood Q c = true) :
    Good c.number := by
  unfold checkGood at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hQ', hd⟩, hbound⟩ := h
  obtain ⟨hs, he, ht⟩ := checkDivisors_sound hd
  unfold Good
  split_ifs with hn
  · rw [if_pos hn] at hbound
    obtain ⟨hl, hu⟩ := of_decide_eq_true hbound
    exact exceptional_of_pairBounds hQ' hs.nodup he ht hl hu
  · rw [if_neg hn] at hbound
    exact hHat_lt_of_pairUpper hQ' hs.nodup he ht (of_decide_eq_true hbound)
def checkGoodBlock (Q : ℕ) : ℕ → List NumberCertificate → Bool
  | _, [] => true
  | start, c :: cs =>
      decide (c.number = start) && checkGood Q c && checkGoodBlock Q (start + 1) cs
theorem checkGoodBlock_append (Q start : ℕ) (xs ys : List NumberCertificate) :
    checkGoodBlock Q start (xs ++ ys) =
      (checkGoodBlock Q start xs && checkGoodBlock Q (start + xs.length) ys) := by
  induction xs generalizing start with
  | nil => simp [checkGoodBlock]
  | cons c xs ih =>
    simp [checkGoodBlock, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Bool.and_assoc]
theorem checkGoodBlock_sound {Q start : ℕ} {cs : List NumberCertificate}
    (h : checkGoodBlock Q start cs = true) :
    ∀ n, start ≤ n → n < start + cs.length → Good n := by
  induction cs generalizing start with
  | nil => intro n hn hlast; simp only [List.length_nil, Nat.add_zero] at hlast; omega
  | cons c cs ih =>
    simp only [checkGoodBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hn hlast
    by_cases he : n = start
    · subst n
      rw [← h.1.1]
      exact checkGood_sound h.1.2
    · apply ih h.2 n <;> simp only [List.length_cons] at hlast <;> omega
private theorem checkGoodList_sound {Q : ℕ} {cs : List NumberCertificate}
    (h : cs.all (checkGood Q) = true) :
    ∀ c ∈ cs, Good c.number := by
  intro c hc
  exact checkGood_sound ((List.all_eq_true.mp h) c hc)
def certifiedValues (cs : List NumberCertificate) : Finset ℕ :=
  (cs.map NumberCertificate.number).toFinset
theorem good_of_mem_certifiedValues {Q n : ℕ} {cs : List NumberCertificate}
    (h : cs.all (checkGood Q) = true) (hn : n ∈ certifiedValues cs) : Good n := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hn)
  exact checkGoodList_sound h c hc
end EN

namespace EN
open Finset
private theorem pairSum_mono {S T : Finset ℕ} (hST : S ⊆ T) : pairSum S ≤ pairSum T := by
  unfold pairSum
  calc
    _ ≤ ∑ d ∈ S, ∑ e ∈ T,
        if d < e then ((e - d : ℕ) : ℚ)⁻¹ else 0 := by
      apply sum_le_sum
      intro d _
      exact sum_le_sum_of_subset_of_nonneg hST (by
        intro e _ _
        split_ifs <;> positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (by
      intro d _ _
      exact sum_nonneg fun e _ => by split_ifs <;> positivity)
theorem hHat_mono {n N : ℕ} (hnN : n ∣ N) (hN : 0 < N) : hHat n ≤ hHat N :=
  pairSum_mono (Nat.divisors_subset_of_dvd hN.ne' hnN)
def indexPairSum (t : ℕ) (d : ℕ → ℚ) : ℚ :=
  ∑ i ∈ range t, ∑ j ∈ Ico (i + 1) t, (d j - d i)⁻¹
def gapCoefficient (t r : ℕ) : ℚ :=
  ∑ i ∈ range t, ∑ j ∈ Ico (i + 1) t,
    if i ≤ r ∧ r < j then (((j - i : ℕ) : ℚ) ^ 2)⁻¹ else 0
private theorem reciprocal_sum_bound {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (hs : s.Nonempty) (hg : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, g i)⁻¹ ≤ (∑ i ∈ s, (g i)⁻¹) / (s.card : ℚ) ^ 2 := by
  have hc : (0 : ℚ) < s.card := by exact_mod_cast hs.card_pos
  have hsum : 0 < ∑ i ∈ s, g i := sum_pos hg hs
  have h := sq_sum_div_le_sum_sq_div s (fun _ => (1 : ℚ)) hg
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow, one_div] at h
  apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
  apply (div_le_iff₀ hsum).mp at h
  rw [inv_mul_eq_div, div_le_iff₀ hsum]
  nlinarith
private theorem adjacent_gap_bound (d : ℕ → ℚ) {i j : ℕ} (hij : i < j)
    (hd : ∀ r ∈ Ico i j, d r < d (r + 1)) :
    (d j - d i)⁻¹ ≤
      (∑ r ∈ Ico i j, (d (r + 1) - d r)⁻¹) / ((j - i : ℕ) : ℚ) ^ 2 := by
  have hs : (Ico i j).Nonempty := ⟨i, by simp [hij]⟩
  have h := reciprocal_sum_bound (Ico i j) (fun r => d (r + 1) - d r) hs
    (fun r hr => sub_pos.mpr (hd r hr))
  simpa only [sum_Ico_sub d hij.le, Nat.card_Ico] using h
private theorem indexPairSum_le_gapCoefficients (t : ℕ) (d : ℕ → ℚ)
    (hd : ∀ r, r + 1 < t → d r < d (r + 1)) :
    indexPairSum t d ≤
      ∑ r ∈ range t, gapCoefficient t r * (d (r + 1) - d r)⁻¹ := by
  let F : ℕ → ℕ → ℕ → ℚ := fun i j r =>
    (if i ≤ r ∧ r < j then (((j - i : ℕ) : ℚ) ^ 2)⁻¹ else 0) *
      (d (r + 1) - d r)⁻¹
  have hpair (i : ℕ) (hi : i ∈ range t) (j : ℕ) (hj : j ∈ Ico (i + 1) t) :
      (d j - d i)⁻¹ ≤ ∑ r ∈ range t, F i j r := by
    have hij : i < j := by have := (mem_Ico.mp hj).1; omega
    have hjt : j < t := (mem_Ico.mp hj).2
    have hb := adjacent_gap_bound d hij (fun r hr => hd r (by
      have := mem_Ico.mp hr
      omega))
    have heq : (∑ r ∈ Ico i j, (d (r + 1) - d r)⁻¹) /
        ((j - i : ℕ) : ℚ) ^ 2 = ∑ r ∈ range t, F i j r := by
      rw [div_eq_mul_inv, sum_mul]
      calc
        _ = ∑ r ∈ Ico i j, F i j r := by
          apply sum_congr rfl
          intro r hr
          simp only [F, (mem_Ico.mp hr).1, (mem_Ico.mp hr).2, and_self, ↓reduceIte]
          ring
        _ = _ := by
          apply sum_subset
          · intro r hr
            exact mem_range.mpr (lt_trans (mem_Ico.mp hr).2 hjt)
          · intro r _ hr
            have hn : ¬(i ≤ r ∧ r < j) := by simpa only [mem_Ico] using hr
            simp [F, hn]
    exact heq ▸ hb
  unfold indexPairSum
  calc
    _ ≤ ∑ i ∈ range t, ∑ j ∈ Ico (i + 1) t, ∑ r ∈ range t, F i j r := by
      exact sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj
    _ = ∑ i ∈ range t, ∑ r ∈ range t, ∑ j ∈ Ico (i + 1) t, F i j r := by
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ range t, ∑ i ∈ range t, ∑ j ∈ Ico (i + 1) t, F i j r := sum_comm
    _ = _ := by
      simp only [gapCoefficient, sum_mul, F]
def gapMultiplicity (t r k : ℕ) : ℕ :=
  min k (min (r + 1) (min (t - 1 - r) (t - k)))
private theorem gapMultiplicity_eq (t r k : ℕ) (hr : r < t)
    (hk : 1 ≤ k) (hkt : k < t) :
    gapMultiplicity t r k = min (t - k) (r + 1) - (r + 1 - k) := by
  unfold gapMultiplicity
  omega
private theorem sum_indexPairs_by_length {M : Type*} [AddCommMonoid M] (t : ℕ)
    (F : ℕ → ℕ → M) :
    (∑ i ∈ range t, ∑ j ∈ Ico (i + 1) t, F i j) =
      ∑ k ∈ Ico 1 t, ∑ i ∈ range (t - k), F i (i + k) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2 - x.1, x.1⟩)
    (fun x => ⟨x.2, x.2 + x.1⟩) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, mem_range, mem_Ico, Sigma.forall]
    omega
  · simp only [mem_sigma, mem_range, mem_Ico, Sigma.forall]
    omega
  · intro x hx
    have hx' := mem_sigma.mp hx
    have hlt := mem_Ico.mp hx'.2
    refine Sigma.ext rfl ?_
    exact heq_of_eq (by dsimp; omega)
  · intro x hx
    apply Sigma.ext (by dsimp; omega)
    rfl
  · intro x hx
    have hx' := mem_sigma.mp hx
    have hlt := mem_Ico.mp hx'.2
    dsimp
    congr 1
    omega
private theorem interval_crossing_count (t r k : ℕ) (hr : r < t)
    (hk : 1 ≤ k) (hkt : k < t) :
    ((range (t - k)).filter fun i => i ≤ r ∧ r < i + k).card =
      gapMultiplicity t r k := by
  have heq : (range (t - k)).filter (fun i => i ≤ r ∧ r < i + k) =
      Ico (r + 1 - k) (min (t - k) (r + 1)) := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [heq, Nat.card_Ico, gapMultiplicity_eq t r k hr hk hkt]
private theorem gapCoefficient_eq (t r : ℕ) (hr : r < t) :
    gapCoefficient t r = ∑ k ∈ Ico 1 t,
      (gapMultiplicity t r k : ℚ) * (((k : ℚ) ^ 2)⁻¹) := by
  unfold gapCoefficient
  rw [sum_indexPairs_by_length]
  apply sum_congr rfl
  intro k hk
  have hcross := interval_crossing_count t r k hr (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  simp only [Nat.add_sub_cancel_left]
  rw [← sum_filter, sum_const, nsmul_eq_mul, hcross]
def gapWeight (Q t r : ℕ) : ℕ :=
  ∑ k ∈ Ico 1 t, gapMultiplicity t r k * ceilDiv Q (k ^ 2)
private theorem gapCoefficient_rounding (Q t r : ℕ) (hr : r < t) :
    (Q : ℚ) * gapCoefficient t r ≤ gapWeight Q t r := by
  rw [gapCoefficient_eq t r hr, mul_sum]
  unfold gapWeight
  push_cast
  apply sum_le_sum
  intro k hk
  have hkp : 0 < k ^ 2 := pow_pos (by have := (mem_Ico.mp hk).1; omega) _
  have hb := reciprocal_le_ceil Q (k ^ 2)
  push_cast at hb
  have hm : (0 : ℚ) ≤ gapMultiplicity t r k := Nat.cast_nonneg _
  nlinarith
def gapIndexUpper (Q t : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ r ∈ range (t - 1), ceilDiv (gapWeight Q t r) (d (r + 1) - d r)
private theorem gapIndexUpper_sound (Q t : ℕ) (d : ℕ → ℕ)
    (hd : ∀ r, r + 1 < t → d r < d (r + 1)) :
    (Q : ℚ) * indexPairSum t (fun i => (d i : ℚ)) ≤ gapIndexUpper Q t d := by
  have hm := indexPairSum_le_gapCoefficients t (fun i => (d i : ℚ))
    (fun r hr => by exact_mod_cast hd r hr)
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left hm hq
  have hcoeff (r : ℕ) (hr : r ∈ range t) :
      (Q : ℚ) * (gapCoefficient t r * ((d (r + 1) : ℚ) - d r)⁻¹) ≤
        if r + 1 < t then
          (ceilDiv (gapWeight Q t r) (d (r + 1) - d r) : ℚ) else 0 := by
    by_cases hrt : r + 1 < t
    · rw [if_pos hrt]
      have hd' := hd r hrt
      have hw := gapCoefficient_rounding Q t r (mem_range.mp hr)
      have hg : (0 : ℚ) < (d (r + 1) : ℚ) - d r :=
        sub_pos.mpr (by exact_mod_cast hd')
      have hh := mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr hg.le)
      have hc := reciprocal_le_ceil (gapWeight Q t r) (d (r + 1) - d r)
      rw [Nat.cast_sub hd'.le] at hc
      nlinarith
    · rw [if_neg hrt]
      have he : gapCoefficient t r = 0 := by
        unfold gapCoefficient
        apply sum_eq_zero
        intro i hi
        apply sum_eq_zero
        intro j hj
        have hjt := (mem_Ico.mp hj).2
        have hn : ¬(i ≤ r ∧ r < j) := by omega
        simp [hn]
      simp [he]
  calc
    _ ≤ (Q : ℚ) *
        ∑ r ∈ range t, gapCoefficient t r * ((d (r + 1) : ℚ) - d r)⁻¹ := hb
    _ ≤ ∑ r ∈ range t, if r + 1 < t then
        (ceilDiv (gapWeight Q t r) (d (r + 1) - d r) : ℚ) else 0 := by
      rw [mul_sum]
      exact sum_le_sum hcoeff
    _ = _ := by
      unfold gapIndexUpper
      push_cast
      rw [← sum_filter]
      congr 1
      ext r
      simp only [mem_filter, mem_range]
      omega
theorem pairSum_image_eq_indexPairSum (t : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i j, i < j → j < t → d i < d j) :
    pairSum ((range t).image d) = indexPairSum t (fun i => (d i : ℚ)) := by
  have hinj : Set.InjOn d (range t) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((hd i j h (mem_range.mp hj)).ne he)
    · exact h
    · exact False.elim ((hd j i h (mem_range.mp hi)).ne he.symm)
  have hiff (i j : ℕ) (hi : i ∈ range t) (hj : j ∈ range t) :
      d i < d j ↔ i < j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact iff_of_true (hd i j h (mem_range.mp hj)) h
    · simp
    · exact iff_of_false (not_lt_of_ge (hd j i h (mem_range.mp hi)).le)
        (not_lt_of_ge h.le)
  unfold pairSum indexPairSum
  simp only [sum_image hinj]
  apply sum_congr rfl
  intro i hi
  calc
    _ = ∑ j ∈ range t, if i < j then ((d j : ℚ) - d i)⁻¹ else 0 := by
      apply sum_congr rfl
      intro j hj
      simp only [hiff i j hi hj]
      split_ifs with hij
      · rw [Nat.cast_sub (hd i j hij (mem_range.mp hj)).le]
      · rfl
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
theorem hHat_le_gapIndexUpper {n Q t : ℕ} {d : ℕ → ℕ}
    (hd : ∀ i j, i < j → j < t → d i < d j)
    (he : (range t).image d = n.divisors) :
    (Q : ℚ) * hHat n ≤ gapIndexUpper Q t d := by
  have hb := gapIndexUpper_sound Q t d (fun r hr => hd r (r + 1) (by omega) hr)
  rw [← pairSum_image_eq_indexPairSum t d hd, he] at hb
  exact hb
theorem hHat_lt_of_upper_corner {n N Q U lower : ℕ}
    (hQ : 0 < Q) (hN : 0 < N) (hnN : n ∣ N)
    (hupper : (Q : ℚ) * hHat N ≤ U) (hlower : lower ≤ n.divisors.card)
    (hstrict : U < Q * lower) : hHat n < (n.divisors.card : ℚ) := by
  have hmono := hHat_mono hnN hN
  have hq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hs : (U : ℚ) < (Q : ℚ) * lower := by exact_mod_cast hstrict
  have hl : (lower : ℚ) ≤ n.divisors.card := by exact_mod_cast hlower
  nlinarith
end EN

namespace EN
open Finset
def gapPrefix (Q j : ℕ) : ℕ := ∑ k ∈ Ico 1 (j + 1), ceilDiv Q (k ^ 2)
private theorem gapMultiplicity_succ_balance (t r k : ℕ) (hr : r + 2 < t)
    (hk : 1 ≤ k) (hkt : k < t) :
    gapMultiplicity t (r + 1) k + (if k ≤ r + 1 then 1 else 0) =
      gapMultiplicity t r k + (if k ≤ t - r - 2 then 1 else 0) := by
  unfold gapMultiplicity
  split_ifs <;> omega
private theorem filtered_prefix (Q t c : ℕ) (hc : c < t) :
    (∑ k ∈ Ico 1 t, if k ≤ c then ceilDiv Q (k ^ 2) else 0) = gapPrefix Q c := by
  rw [← sum_filter]
  unfold gapPrefix
  congr 1
  ext k
  simp only [mem_filter, mem_Ico]
  omega
theorem gapWeight_succ_balance (Q t r : ℕ) (hr : r + 2 < t) :
    gapWeight Q t (r + 1) + gapPrefix Q (r + 1) =
      gapWeight Q t r + gapPrefix Q (t - r - 2) := by
  have hpoint (k : ℕ) (hk : k ∈ Ico 1 t) :
      gapMultiplicity t (r + 1) k * ceilDiv Q (k ^ 2) +
          (if k ≤ r + 1 then ceilDiv Q (k ^ 2) else 0) =
        gapMultiplicity t r k * ceilDiv Q (k ^ 2) +
          (if k ≤ t - r - 2 then ceilDiv Q (k ^ 2) else 0) := by
    have hm := gapMultiplicity_succ_balance t r k hr (mem_Ico.mp hk).1
      (mem_Ico.mp hk).2
    have hh := congrArg (fun v => v * ceilDiv Q (k ^ 2)) hm
    simpa only [add_mul, ite_mul, one_mul, zero_mul] using hh
  have hs := sum_congr rfl hpoint
  simp only [sum_add_distrib] at hs
  rw [filtered_prefix Q t (r + 1) (by omega),
    filtered_prefix Q t (t - r - 2) (by omega)] at hs
  exact hs
theorem gapWeight_zero (Q t : ℕ) :
    gapWeight Q t 0 = gapPrefix Q (t - 1) := by
  by_cases ht : t = 0
  · simp [ht, gapWeight, gapPrefix]
  have he : t - 1 + 1 = t := by omega
  unfold gapWeight gapPrefix
  rw [he]
  apply sum_congr rfl
  intro k hk
  have hm : gapMultiplicity t 0 k = 1 := by
    unfold gapMultiplicity
    have := mem_Ico.mp hk
    omega
  simp only [hm, one_mul]
private theorem gapPrefix_succ (Q k : ℕ) :
    gapPrefix Q (k + 1) = gapPrefix Q k + ceilDiv Q ((k + 1) ^ 2) := by
  unfold gapPrefix
  exact sum_Ico_succ_top (by omega) _
-- 依次从两端更新 ∑ ⌈Q/k²⌉。相邻权重之差由 gapWeight_succ_balance 给出。
def partialSum (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partialSum Q k + ceilDiv Q ((k+1)^2)
def weightList (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, _ => []
  | k+1, i, a, b, w =>
    let c := a + ceilDiv Q ((i+1)^2)
    let d := b - ceilDiv Q ((k+1)^2)
    w :: weightList Q k (i+1) c d (w+d-c)
def weights (Q t : ℕ) :=
  let s := partialSum Q (t-1)
  weightList Q (t-1) 0 0 s s

private theorem partialSum_eq (Q k : ℕ) : partialSum Q k = gapPrefix Q k := by
  induction k with
  | zero => simp [partialSum, gapPrefix]
  | succ k ih => rw [partialSum, ih, gapPrefix_succ]
private theorem weightList_spec (Q t k i : ℕ) (h : k + i = t - 1) :
    let ws := weightList Q k i (gapPrefix Q i) (gapPrefix Q k) (gapWeight Q t i)
    ws.length = k ∧ ∀ j < k, ws.getD j 0 = gapWeight Q t (i + j) := by
  dsimp only
  induction k generalizing i with
  | zero => simp [weightList]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simp [weightList]
    have hb := gapWeight_succ_balance Q t i (by omega)
    rw [show t-i-2 = k by omega] at hb
    have he : gapWeight Q t i + gapPrefix Q k - gapPrefix Q (i+1) =
        gapWeight Q t (i+1) := by omega
    rw [weightList, ← gapPrefix_succ Q i, gapPrefix_succ Q k, Nat.add_sub_cancel, he]
    obtain ⟨hl, hw⟩ := ih (i+1) (by omega)
    refine ⟨by rw [List.length_cons, hl], ?_⟩
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getD_cons_succ, hw j (by omega), show i+1+j = i+j.succ by omega]
private theorem weights_spec (Q t : ℕ) :
    (weights Q t).length = t-1 ∧ ∀ r < t-1, (weights Q t).getD r 0 = gapWeight Q t r := by
  have hh := weightList_spec Q t (t-1) 0 rfl
  have hz : gapPrefix Q 0 = 0 := by simp [gapPrefix]
  simp only [gapWeight_zero Q t, hz, Nat.zero_add] at hh
  simpa only [weights, partialSum_eq] using hh
def gapUpper : List ℕ → List ℕ → ℕ
  | w :: ws, x :: y :: ys => ceilDiv w (y - x) + gapUpper ws (y :: ys)
  | _, _ => 0
private theorem gapUpper_eq_sum (ws ds : List ℕ) (hlen : ws.length = ds.length - 1) :
    gapUpper ws ds = ∑ r ∈ range (ds.length - 1),
      ceilDiv (ws.getD r 0) (ds.getD (r + 1) 0 - ds.getD r 0) := by
  induction ds generalizing ws with
  | nil => simp [gapUpper]
  | cons x xs ih =>
    cases xs with
    | nil => simp [gapUpper]
    | cons y ys =>
      cases ws with
      | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons w ws =>
        have hlen' : ws.length = (y :: ys).length - 1 := by
          simp only [List.length_cons] at *
          omega
        rw [gapUpper, ih ws hlen']
        simp only [List.length_cons, Nat.add_one_sub_one, sum_range_succ',
          List.getD_cons_zero, List.getD_cons_succ]
        omega
private theorem gapUpper_eq_gapIndexUpper (Q : ℕ) (ds : List ℕ) :
    gapUpper (weights Q ds.length) ds = gapIndexUpper Q ds.length (fun i => ds.getD i 0) := by
  obtain ⟨hlen, hvalues⟩ := weights_spec Q ds.length
  rw [gapUpper_eq_sum _ ds hlen]
  unfold gapIndexUpper
  apply sum_congr rfl
  intro r hr
  rw [hvalues r (mem_range.mp hr)]
private theorem image_getD (ds : List ℕ) :
    (range ds.length).image (fun i => ds.getD i 0) = ds.toFinset := by
  ext x
  simp only [mem_image, mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [← List.getElem_eq_getD 0 (h := hi)]
    exact List.getElem_mem hi
  · intro hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, by simpa only [List.getElem_eq_getD 0] using he⟩
theorem gapUpper_sound {n : ℕ} (Q : ℕ) {ds : List ℕ}
    (hs : ds.Pairwise (· < ·)) (he : ds.toFinset = n.divisors) :
    (Q : ℚ) * hHat n ≤ gapUpper (weights Q ds.length) ds := by
  have hd : ∀ i j, i < j → j < ds.length → ds.getD i 0 < ds.getD j 0 := by
    intro i j hij hj
    have hi : i < ds.length := lt_trans hij hj
    simpa only [List.getElem_eq_getD 0] using (List.pairwise_iff_getElem.mp hs) i j hi hj hij
  have he' : (range ds.length).image (fun i => ds.getD i 0) = n.divisors := by
    rw [image_getD, he]
  rw [gapUpper_eq_gapIndexUpper Q ds]
  exact hHat_le_gapIndexUpper hd he'
end EN
namespace EN
open scoped Pointwise
def factorDivisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, a) :: fs =>
      (List.range (a + 1)).flatMap fun i => (factorDivisors fs).map (p ^ i * ·)
theorem factorDivisors_length (fs : List (ℕ × ℕ)) :
    (factorDivisors fs).length = factorTau fs := by
  induction fs with
  | nil => simp [factorDivisors, factorTau]
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp [factorDivisors, factorTau, List.length_flatMap, List.map_const', ih]
theorem factorDivisors_toFinset {fs : List (ℕ × ℕ)} (h : checkFactors fs = true) :
    (factorDivisors fs).toFinset = (factorValue fs).divisors := by
  induction fs with
  | nil => simp [factorDivisors, factorValue]
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    change ((List.range (a + 1)).flatMap fun i =>
      (factorDivisors fs).map (p ^ i * ·)).toFinset =
      (p ^ a * factorValue fs).divisors
    rw [Nat.divisors_mul]
    ext d
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
      Finset.mem_mul]
    constructor
    · rintro ⟨i, hi, e, he, rfl⟩
      refine ⟨p ^ i, (Nat.mem_divisors_prime_pow h.1.1 a).mpr ⟨i, by omega, rfl⟩,
        e, ?_, rfl⟩
      rw [← ih h.2]
      exact List.mem_toFinset.mpr he
    · rintro ⟨x, hx, e, he, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow h.1.1 a).mp hx
      refine ⟨i, by omega, e, ?_, rfl⟩
      apply List.mem_toFinset.mp
      rwa [ih h.2]
theorem factorDivisors_nodup {fs : List (ℕ × ℕ)} (h : checkFactors fs = true) :
    (factorDivisors fs).Nodup := by
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (factorDivisors fs).toFinset.card = (factorDivisors fs).length
  rw [factorDivisors_toFinset h, factorDivisors_length]
  exact (checkFactors_sound h).2
private theorem factorValue_append (fs gs : List (ℕ × ℕ)) :
    factorValue (fs ++ gs) = factorValue fs * factorValue gs := by
  induction fs with
  | nil => simp [factorValue]
  | cons v fs ih => rcases v with ⟨p, a⟩; simp [factorValue, ih, mul_assoc]
theorem factorTau_append (fs gs : List (ℕ × ℕ)) :
    factorTau (fs ++ gs) = factorTau fs * factorTau gs := by
  induction fs with
  | nil => simp [factorTau]
  | cons v fs ih => rcases v with ⟨p, a⟩; simp [factorTau, ih, mul_assoc]
theorem checkFactors_append {fs gs : List (ℕ × ℕ)}
    (h : checkFactors (fs ++ gs) = true) :
    checkFactors fs = true ∧ checkFactors gs = true := by
  induction fs with
  | nil => exact ⟨rfl, h⟩
  | cons v fs ih =>
    rcases v with ⟨p, a⟩
    simp only [List.cons_append, checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hf, hg⟩ := ih h.2
    refine ⟨?_, hg⟩
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨h.1.1, ?_⟩, hf⟩
    intro hd
    apply h.1.2
    rw [factorValue_append]
    exact dvd_mul_of_dvd_left hd _
theorem factorDivisors_products_sound {fs gs : List (ℕ × ℕ)}
    (h : checkFactors (fs ++ gs) = true) :
    let ds := (factorDivisors gs).flatMap fun e => (factorDivisors fs).map (e * ·)
    ds.Nodup ∧ ds.toFinset = (factorValue (fs ++ gs)).divisors ∧
      ds.length = factorTau (fs ++ gs) := by
  obtain ⟨hf, hg⟩ := checkFactors_append h
  dsimp only
  have he : ((factorDivisors gs).flatMap fun e =>
      (factorDivisors fs).map (e * ·)).toFinset = (factorValue (fs ++ gs)).divisors := by
    rw [factorValue_append, Nat.divisors_mul]
    ext d
    simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map, Finset.mem_mul]
    constructor
    · rintro ⟨e, he, x, hx, hd⟩
      have hx' : x ∈ (factorValue fs).divisors := by
        rw [← factorDivisors_toFinset hf]
        exact List.mem_toFinset.mpr hx
      have he' : e ∈ (factorValue gs).divisors := by
        rw [← factorDivisors_toFinset hg]
        exact List.mem_toFinset.mpr he
      exact ⟨x, hx', e, he', by simpa only [mul_comm] using hd⟩
    · rintro ⟨x, hx, e, he, hd⟩
      have hx' : x ∈ factorDivisors fs := by
        apply List.mem_toFinset.mp
        rwa [factorDivisors_toFinset hf]
      have he' : e ∈ factorDivisors gs := by
        apply List.mem_toFinset.mp
        rwa [factorDivisors_toFinset hg]
      exact ⟨e, he', x, hx', by simpa only [mul_comm] using hd⟩
  have hl : ((factorDivisors gs).flatMap fun e =>
      (factorDivisors fs).map (e * ·)).length = factorTau (fs ++ gs) := by
    simp [List.length_flatMap, List.map_const', factorDivisors_length,
      factorTau_append, mul_comm]
  refine ⟨?_, he, hl⟩
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change ((factorDivisors gs).flatMap fun e =>
    (factorDivisors fs).map (e * ·)).toFinset.card =
      ((factorDivisors gs).flatMap fun e => (factorDivisors fs).map (e * ·)).length
  rw [he, hl]
  exact (checkFactors_sound h).2
end EN

namespace EN.Data
def mainScale : ℕ := 4294967296
private def certificateMerge : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: certificateMerge f xs (y :: ys)
    else y :: certificateMerge f (x :: xs) ys
-- 递归合并各素数幂对应的有序约数表。checkDivisors 会验证生成结果。
private def mergePowers (p t : ℕ) (xs : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => xs
  | k+1, a =>
    if a ≤ 1 then xs
    else
      let m := a / 2
      let left := mergePowers p t xs k m
      let right := mergePowers p t xs k (a-m)
      certificateMerge (a*t) left (right.map (p^m * ·))
def certificateDivisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,a)::fs =>
    mergePowers p (factorTau fs) (certificateDivisors fs) (a+1) (a+1)
end EN.Data
namespace EN
open Finset
def residueKernelCheck (p ell Q T M : ℕ) : Bool :=
  decide (0 < p ∧ 0 < ell ∧ 0 < Q ∧ 0 < T ∧ M < (p - 1) * Q * T ∧
    4 * (ell * p + 1) * (ell + 1) * Q ^ 2 * T ^ 2 <
      ell ^ 2 * ((p - 1) * Q * T - M) ^ 2)
private theorem residueKernelCheck_sound {p ell Q T M : ℕ}
    (h : residueKernelCheck p ell Q T M = true) :
    KernelTest 1 p (ell * p) 1 1 ((M : ℚ) / (p * Q * T)) := by
  obtain ⟨hp, he, hQ, hT, hM, hs⟩ := of_decide_eq_true h
  have hp₁ : 1 ≤ p := hp
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have heq : (0 : ℚ) < ell := by exact_mod_cast he
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hTq : (0 : ℚ) < T := by exact_mod_cast hT
  have hp0 := ne_of_gt hpq
  have he0 := ne_of_gt heq
  have hQ0 := ne_of_gt hQq
  have hT0 := ne_of_gt hTq
  let z := (p - 1) * Q * T - M
  have hz : (z : ℚ) = ((p : ℚ) - 1) * Q * T - M := by
    dsimp [z]
    rw [Nat.cast_sub hM.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp₁]
    simp
  have hzpos : (0 : ℚ) < z := by
    exact_mod_cast Nat.sub_pos_of_lt hM
  have hsq : 4 * ((ell : ℚ) * p + 1) * (ell + 1) * Q ^ 2 * T ^ 2 <
      (ell : ℚ) ^ 2 * (z : ℚ) ^ 2 := by
    exact_mod_cast hs
  have hgap : criterionGap 1 p 1 1 ((M : ℚ) / (p * Q * T)) =
      (z : ℚ) / (p * Q * T) := by
    rw [hz]
    unfold criterionGap
    push_cast
    field_simp
    <;> ring
  unfold KernelTest
  rw [hgap]
  constructor
  · exact div_pos hzpos (by positivity)
  · have hid :
        4 * (1 + 1 / ((ell : ℚ) * p)) * (1 / p + 1 / ((ell : ℚ) * p)) =
        (4 * ((ell : ℚ) * p + 1) * (ell + 1) * Q ^ 2 * T ^ 2) /
          ((ell : ℚ) ^ 2 * ((p : ℚ) * Q * T) ^ 2) := by
      field_simp
      <;> ring
    norm_num only [Nat.cast_one, one_mul, Nat.cast_mul]
    rw [hid, div_pow]
    have hden : (0 : ℚ) < (ell : ℚ) ^ 2 * ((p : ℚ) * Q * T) ^ 2 := by
      positivity
    apply (div_lt_div_iff₀ hden (by positivity :
      (0 : ℚ) < ((p : ℚ) * Q * T) ^ 2)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hsq
      (by positivity : (0 : ℚ) < ((p : ℚ) * Q * T) ^ 2)]
def liftKernelCheck (a p ell D A B Q T M : ℕ) : Bool :=
  let C := A * p * Q * T + a * B * Q * T + D * M
  let S := (a + 1) * D * p * Q * T
  decide (0 < p ∧ 0 < ell ∧ 0 < D ∧ 0 < Q ∧ 0 < T ∧ C < S ∧
    4 * a * (A * ell * p + D) * (B * ell + D) * Q ^ 2 * T ^ 2 <
      ell ^ 2 * (S - C) ^ 2)
private theorem liftKernelCheck_sound {a p ell D A B Q T M : ℕ}
    (h : liftKernelCheck a p ell D A B Q T M = true) :
    KernelTest a p (ell * p) ((A : ℚ) / D) ((B : ℚ) / D)
      ((M : ℚ) / (p * Q * T)) := by
  obtain ⟨hp, he, hD, hQ, hT, hM, hs⟩ := of_decide_eq_true h
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have heq : (0 : ℚ) < ell := by exact_mod_cast he
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hTq : (0 : ℚ) < T := by exact_mod_cast hT
  have hp0 := ne_of_gt hpq
  have he0 := ne_of_gt heq
  have hD0 := ne_of_gt hDq
  have hQ0 := ne_of_gt hQq
  have hT0 := ne_of_gt hTq
  let z := (a + 1) * D * p * Q * T -
    (A * p * Q * T + a * B * Q * T + D * M)
  have hz : (z : ℚ) = ((a : ℚ) + 1) * D * p * Q * T -
      ((A : ℚ) * p * Q * T + a * B * Q * T + D * M) := by
    dsimp [z]
    rw [Nat.cast_sub hM.le]
    push_cast
    ring
  have hzpos : (0 : ℚ) < z := by
    exact_mod_cast Nat.sub_pos_of_lt hM
  have hsq :
      4 * (a : ℚ) * ((A : ℚ) * ell * p + D) * ((B : ℚ) * ell + D) *
          Q ^ 2 * T ^ 2 < (ell : ℚ) ^ 2 * (z : ℚ) ^ 2 := by
    exact_mod_cast hs
  have hgap :
      criterionGap a p ((A : ℚ) / D) ((B : ℚ) / D)
          ((M : ℚ) / (p * Q * T)) = (z : ℚ) / (D * p * Q * T) := by
    rw [hz]
    unfold criterionGap
    field_simp
    <;> ring
  unfold KernelTest
  rw [hgap]
  constructor
  · exact div_pos hzpos (by positivity)
  · have hid :
        4 * (a : ℚ) * ((A : ℚ) / D + 1 / ((ell : ℚ) * p)) *
            ((B : ℚ) / D / p + 1 / ((ell : ℚ) * p)) =
        (4 * (a : ℚ) * ((A : ℚ) * ell * p + D) * ((B : ℚ) * ell + D) *
          Q ^ 2 * T ^ 2) /
          ((ell : ℚ) ^ 2 * ((D : ℚ) * p * Q * T) ^ 2) := by
      field_simp
      <;> ring
    norm_num only [Nat.cast_mul]
    rw [hid, div_pow]
    have hden : (0 : ℚ) < (ell : ℚ) ^ 2 * ((D : ℚ) * p * Q * T) ^ 2 := by
      positivity
    apply (div_lt_div_iff₀ hden (by positivity :
      (0 : ℚ) < ((D : ℚ) * p * Q * T) ^ 2)).mpr
    nlinarith only [mul_lt_mul_of_pos_right hsq
      (by positivity : (0 : ℚ) < ((D : ℚ) * p * Q * T) ^ 2)]
def residueSum (p : ℕ) (B : ℕ → ℕ) (ds : List ℕ) (r : ℕ) : ℕ :=
  (ds.map fun d => B (r * d % p)).sum
def residueProducts (ds es : List ℕ) : List ℕ :=
  es.flatMap fun e => ds.map (e * ·)
private theorem residueSum_products (p : ℕ) (B : ℕ → ℕ) (ds es : List ℕ) (r : ℕ) :
    residueSum p B (residueProducts ds es) r =
      (es.map fun e => residueSum p B ds (r * e % p)).sum := by
  induction es with
  | nil => simp [residueSum, residueProducts]
  | cons e es ih =>
    simp only [residueSum, residueProducts, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def] at *
    rw [ih]
    congr 1
    congr 1
    apply List.map_congr_left
    intro d hd
    congr 1
    simp only [← Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]
private theorem residueSum_products_le {p M : ℕ} (hp : 0 < p) (B : ℕ → ℕ)
    (ds es : List ℕ) (hM : ∀ r < p, residueSum p B ds r ≤ M) (r : ℕ) :
    residueSum p B (residueProducts ds es) r ≤ es.length * M := by
  rw [residueSum_products]
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := hM (r * e % p) (Nat.mod_lt _ hp)
    nlinarith
def residueVectorCheck (p : ℕ) (B : ℕ → ℕ) (ds : List ℕ) (M : ℕ) : Bool :=
  (List.range p).all fun r => decide (residueSum p B ds r ≤ M)
private theorem residueVectorCheck_sound {p M : ℕ} {B : ℕ → ℕ} {ds : List ℕ}
    (h : residueVectorCheck p B ds M = true) :
    ∀ r < p, residueSum p B ds r ≤ M := by
  intro r hr
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  exact of_decide_eq_true hh
private theorem residue_average_of_integer_bound {p L Q m M : ℕ} {B : ℕ → ℕ}
    (hp : 0 < p) (hQ : 0 < Q) (hm : 0 < m)
    (hB : ∀ d ∈ m.divisors, (p * Q : ℕ) * f p L (d % p) ≤ (B (d % p) : ℚ))
    (hM : ∑ d ∈ m.divisors, B (d % p) ≤ M) :
    (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤
      (M : ℚ) / (p * Q * m.divisors.card) := by
  have ht : (0 : ℚ) < m.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hden : (0 : ℚ) < p * Q := by positivity
  have hs : (p * Q : ℕ) * (∑ d ∈ m.divisors, f p L (d % p)) ≤ (M : ℚ) := by
    calc
      _ = ∑ d ∈ m.divisors, (p * Q : ℕ) * f p L (d % p) := by rw [mul_sum]
      _ ≤ ∑ d ∈ m.divisors, (B (d % p) : ℚ) := sum_le_sum hB
      _ = ((∑ d ∈ m.divisors, B (d % p) : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ M := by exact_mod_cast hM
  apply (div_le_iff₀ ht).mpr
  have hbound : (∑ d ∈ m.divisors, f p L (d % p)) ≤ (M : ℚ) / (p * Q) := by
    apply (le_div_iff₀ hden).mpr
    simpa only [Nat.cast_mul, mul_comm] using hs
  calc
    _ ≤ (M : ℚ) / (p * Q) := hbound
    _ = (M : ℚ) / (p * Q * m.divisors.card) * m.divisors.card := by field_simp
theorem residue_integer_closes {p ell Q m M : ℕ} {B : ℕ → ℕ}
    (hp : p.Prime) (hpm : ¬p ∣ m)
    (hcheck : residueKernelCheck p ell Q (m.divisors.card) M = true)
    (hB : ∀ d ∈ m.divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ))
    (hM : ∑ d ∈ m.divisors, B (d % p) ≤ M)
    (hA : hHat m ≤ (m.divisors.card : ℚ)) :
    hHat (p * m) < ((p * m).divisors.card : ℚ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hzero
    exact hpm (hzero ▸ dvd_zero p))
  obtain ⟨_, he, hQ, _, _, _⟩ := of_decide_eq_true hcheck
  have hF := residue_average_of_integer_bound hp.pos hQ hm hB hM
  have ht : KernelTest 1 p ((ell * p : ℕ) : ℚ) 1 1
      ((M : ℚ) / (p * Q * m.divisors.card)) := by
    simpa only [Nat.cast_mul] using residueKernelCheck_sound hcheck
  have hB' : hHat ((p ^ 1 * m) / p) ≤ (1 : ℚ) * 1 * m.divisors.card := by
    simpa only [pow_one, Nat.mul_div_right _ hp.pos, one_mul] using hA
  have hh := kernel_criterion_residue_average (bA := 1) (bB := 1)
    hp hpm
    (mul_pos he hp.pos) (by simpa using hA) hB' hF ht
  simpa using hh
private theorem lift_integer_closes {a p ell D A B Q m M : ℕ} {V : ℕ → ℕ}
    (hp : p.Prime) (hm : 0 < m) (hpm : ¬p ∣ m)
    (hcheck : liftKernelCheck a p ell D A B Q (m.divisors.card) M = true)
    (hV : ∀ d ∈ m.divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (V (d % p) : ℚ))
    (hM : ∑ d ∈ m.divisors, V (d % p) ≤ M)
    (hA : hHat m ≤ ((A : ℚ) / D) * m.divisors.card)
    (hB : hHat ((p ^ a * m) / p) ≤ ((B : ℚ) / D) * a * m.divisors.card) :
    hHat (p ^ a * m) < ((p ^ a * m).divisors.card : ℚ) := by
  obtain ⟨_, he, _, hQ, _, _, _⟩ := of_decide_eq_true hcheck
  have hF := residue_average_of_integer_bound hp.pos hQ hm hV hM
  have ht : KernelTest a p ((ell * p : ℕ) : ℚ) ((A : ℚ) / D) ((B : ℚ) / D)
      ((M : ℚ) / (p * Q * m.divisors.card)) := by
    simpa only [Nat.cast_mul] using liftKernelCheck_sound hcheck
  exact kernel_criterion_residue_average hp hpm (mul_pos he hp.pos) hA hB hF ht
private theorem residue_sum_list_finset (ds : List ℕ) (hd : ds.Nodup)
    (g : ℕ → ℕ) : (ds.map g).sum = ∑ d ∈ ds.toFinset, g d := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hh := List.nodup_cons.mp hd
    simp [List.toFinset_cons, hh.1, ih hh.2]
private theorem residue_prefix_integer_bound {p M m : ℕ} {B : ℕ → ℕ}
    (hp : 0 < p) (ds es : List ℕ)
    (hd : (residueProducts ds es).Nodup)
    (he : (residueProducts ds es).toFinset = m.divisors)
    (hcheck : residueVectorCheck p B ds M = true) :
    ∑ d ∈ m.divisors, B (d % p) ≤ es.length * M := by
  have h := residueSum_products_le hp B ds es (residueVectorCheck_sound hcheck) 1
  have heq : residueSum p B (residueProducts ds es) 1 =
      ∑ d ∈ m.divisors, B (d % p) := by
    simp only [residueSum, one_mul]
    rw [residue_sum_list_finset _ hd, he]
  rwa [heq] at h
private theorem residue_prefix_average {p L Q M m : ℕ} {B : ℕ → ℕ}
    (hp : 0 < p) (hQ : 0 < Q) (hm : 0 < m) (ds es : List ℕ)
    (hds : 0 < ds.length) (hes : 0 < es.length)
    (hd : (residueProducts ds es).Nodup)
    (he : (residueProducts ds es).toFinset = m.divisors)
    (ht : m.divisors.card = ds.length * es.length)
    (hcheck : residueVectorCheck p B ds M = true)
    (hB : ∀ d ∈ m.divisors, (p * Q : ℕ) * f p L (d % p) ≤ (B (d % p) : ℚ)) :
    (∑ d ∈ m.divisors, f p L (d % p)) / (m.divisors.card : ℚ) ≤
      (M : ℚ) / (p * Q * ds.length) := by
  have hnum := residue_prefix_integer_bound hp ds es hd he hcheck
  have h := residue_average_of_integer_bound hp hQ hm hB hnum
  apply h.trans_eq
  rw [ht]
  push_cast
  have hdsq : (ds.length : ℚ) ≠ 0 := by exact_mod_cast hds.ne'
  have hesq : (es.length : ℚ) ≠ 0 := by exact_mod_cast hes.ne'
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hQq : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp
  <;> ring
theorem residue_prefix_closes {p ell Q M m : ℕ} {B : ℕ → ℕ}
    (hp : p.Prime) (hpm : ¬p ∣ m) (ds es : List ℕ)
    (hd : (residueProducts ds es).Nodup)
    (he : (residueProducts ds es).toFinset = m.divisors)
    (hvector : residueVectorCheck p B ds M = true)
    (hkernel : residueKernelCheck p ell Q ds.length M = true)
    (hB : ∀ d ∈ m.divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ))
    (hA : hHat m ≤ (m.divisors.card : ℚ)) :
    hHat (p * m) < ((p * m).divisors.card : ℚ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro hzero
    exact hpm (hzero ▸ dvd_zero p))
  obtain ⟨_, hell, hQ, hds, _, _⟩ := of_decide_eq_true hkernel
  have ht : m.divisors.card = ds.length * es.length := by
    rw [← he, List.toFinset_card_of_nodup hd]
    simp [residueProducts, Nat.mul_comm]
  have hcard : 0 < m.divisors.card :=
    card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm.ne'⟩
  have hes : 0 < es.length := by rw [ht] at hcard; nlinarith
  have hF := residue_prefix_average hp.pos hQ hm ds es hds hes hd he ht hvector hB
  have htest : KernelTest 1 p ((ell * p : ℕ) : ℚ) 1 1
      ((M : ℚ) / (p * Q * ds.length)) := by
    simpa only [Nat.cast_mul] using residueKernelCheck_sound hkernel
  have hB' : hHat ((p ^ 1 * m) / p) ≤ (1 : ℚ) * 1 * m.divisors.card := by
    simpa only [pow_one, Nat.mul_div_right _ hp.pos, one_mul] using hA
  have hh := kernel_criterion_residue_average (bA := 1) (bB := 1)
    hp hpm
    (mul_pos hell hp.pos) (by simpa using hA) hB' hF htest
  simpa using hh
end EN

namespace EN
def checkPrefixCover (terminals : List (List ℕ)) (pre : List ℕ) : List ℕ → Bool
  | [] => terminals.contains pre
  | cap :: caps =>
      match terminals.contains pre with
      | true => true
      | false =>
          (List.range (cap + 1)).all fun e =>
            checkPrefixCover (terminals.filter fun t => t[pre.length]? == some e)
              (pre ++ [e]) caps
theorem checkPrefixCover_sound {terminals : List (List ℕ)} {pre caps : List ℕ}
    (h : checkPrefixCover terminals pre caps = true) :
    ∀ exps : List ℕ, List.Forall₂ (· ≤ ·) exps caps →
      ∃ terminal ∈ terminals, terminal.IsPrefix (pre ++ exps) := by
  induction caps generalizing terminals pre with
  | nil =>
    intro exps hexps
    have he : exps = [] := by simpa using hexps
    subst exps
    have hp : pre ∈ terminals := List.contains_iff_mem.mp h
    exact ⟨pre, hp, ⟨[], by simp⟩⟩
  | cons cap caps ih =>
    intro exps hexps
    by_cases hp : pre ∈ terminals
    · exact ⟨pre, hp, ⟨exps, rfl⟩⟩
    · have hcontains : terminals.contains pre = false := by
        cases hc : terminals.contains pre with
        | false => rfl
        | true => exact False.elim (hp (List.contains_iff_mem.mp hc))
      simp only [checkPrefixCover, hcontains, List.all_eq_true] at h
      cases exps with
      | nil => cases hexps
      | cons e es =>
        have he : e ≤ cap := (List.forall₂_cons.mp hexps).1
        have hes := (List.forall₂_cons.mp hexps).2
        have hc := h e (List.mem_range.mpr (by omega))
        obtain ⟨terminal, ht, hprefix⟩ := ih hc es hes
        refine ⟨terminal, (List.mem_filter.mp ht).1, ?_⟩
        simpa only [List.append_assoc, List.singleton_append] using hprefix
end EN

namespace EN
open Finset
private theorem prime_not_dvd_factorValue {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hfs : ∀ v ∈ fs, v.1.Prime ∧ p ≠ v.1) : ¬p ∣ factorValue fs := by
  induction fs with
  | nil => simpa [factorValue] using hp.not_dvd_one
  | cons v fs ih =>
    rcases v with ⟨q, a⟩
    have hq := hfs (q, a) (by simp)
    intro hd
    rcases hp.dvd_mul.mp hd with hpow | htail
    · exact hq.2 ((Nat.prime_dvd_prime_iff_eq hp hq.1).mp (hp.dvd_of_dvd_pow hpow))
    · exact ih (fun v hv => hfs v (by simp [hv])) htail
private theorem checkFactors_of_primes {fs : List (ℕ × ℕ)}
    (hn : (fs.map Prod.fst).Nodup) (hp : ∀ v ∈ fs, v.1.Prime) :
    checkFactors fs = true := by
  induction fs with
  | nil => rfl
  | cons v fs ih =>
    have hn' := List.nodup_cons.mp hn
    have hpv := hp v (by simp)
    have hfree : ¬v.1 ∣ factorValue fs := by
      apply prime_not_dvd_factorValue hpv fs
      intro w hw
      refine ⟨hp w (by simp [hw]), ?_⟩
      intro he
      exact hn'.1 (List.mem_map.mpr ⟨w, hw, he.symm⟩)
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hpv, hfree⟩, ih hn'.2 (fun w hw => hp w (by simp [hw]))⟩
def residuePrimeCoords (p : ℕ) : List (Fin p) :=
  (List.finRange p).filter fun q => q.val.Prime
def residueExponents (p : ℕ) (v : Fin p → ℕ) : List ℕ :=
  (residuePrimeCoords p).map v
def residueCaps (p : ℕ) : List ℕ :=
  (residuePrimeCoords p).map fun q => residueCap q.val
def residueFactorData (p : ℕ) (v : Fin p → ℕ) : List (ℕ × ℕ) :=
  (residuePrimeCoords p).map fun q => (q.val, v q)
private theorem residue_coord_prime {p : ℕ} {q : Fin p}
    (hq : q ∈ residuePrimeCoords p) : q.val.Prime := by
  exact of_decide_eq_true (List.mem_filter.mp hq).2
private theorem residue_coords_nodup (p : ℕ) : (residuePrimeCoords p).Nodup :=
  (List.nodup_finRange p).filter _
theorem residueExponents_bounded {p : ℕ} {v : Fin p → ℕ} (hv : v ∈ residueBox p) :
    List.Forall₂ (· ≤ ·) (residueExponents p v) (residueCaps p) := by
  have hb : ∀ q ∈ residuePrimeCoords p, v q ≤ residueCap q.val := by
    intro q hq
    have hh := (Fintype.mem_piFinset.mp hv) q
    have hp := residue_coord_prime hq
    simpa only [if_pos hp, mem_range, Nat.lt_add_one_iff] using hh
  unfold residueExponents residueCaps
  revert hb
  induction residuePrimeCoords p with
  | nil => intro _; exact List.Forall₂.nil
  | cons q qs ih =>
    intro hb
    exact List.Forall₂.cons (hb q (by simp)) (ih (fun r hr => hb r (by simp [hr])))
private theorem factorValue_map {α : Type*} (xs : List α) (p a : α → ℕ) :
    factorValue (xs.map fun x => (p x, a x)) = (xs.map fun x => p x ^ a x).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [factorValue, ih]
private theorem prod_list_finset {α : Type*} [DecidableEq α]
    (xs : List α) (hx : xs.Nodup) (g : α → ℕ) :
    (xs.map g).prod = ∏ x ∈ xs.toFinset, g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hx
    simp [List.toFinset_cons, hh.1, ih hh.2]
private theorem residueFactorData_value {p : ℕ} {v : Fin p → ℕ} (hv : v ∈ residueBox p) :
    factorValue (residueFactorData p v) = ∏ q, q.val ^ v q := by
  rw [residueFactorData, factorValue_map,
    prod_list_finset _ (residue_coords_nodup p)]
  have he : (residuePrimeCoords p).toFinset = univ.filter fun q : Fin p => q.val.Prime := by
    ext q
    simp [residuePrimeCoords]
  rw [he]
  apply prod_subset (filter_subset _ _)
  intro q hq hnot
  have hprime : ¬q.val.Prime := by simpa using hnot
  have hb := (Fintype.mem_piFinset.mp hv) q
  have hz : v q = 0 := by
    simpa only [if_neg hprime, zero_add, mem_range, Nat.lt_one_iff] using hb
  simp [hz]
theorem residueFactorData_checked (p : ℕ) (v : Fin p → ℕ) :
    checkFactors (residueFactorData p v) = true := by
  apply checkFactors_of_primes
  · simp only [residueFactorData, List.map_map, Function.comp_def]
    apply (residue_coords_nodup p).map
    exact Fin.val_injective
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact residue_coord_prime hq
theorem residueFactorData_primeFree {p : ℕ} (hp : p.Prime) (v : Fin p → ℕ) :
    ¬p ∣ factorValue (residueFactorData p v) := by
  apply prime_not_dvd_factorValue hp
  intro w hw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  exact ⟨residue_coord_prime hq, by have := q.isLt; omega⟩
private theorem residueBoxValue_factorData {p : ℕ} {v : Fin p → ℕ} (hv : v ∈ residueBox p) :
    residueBoxValue p v = p * factorValue (residueFactorData p v) := by
  rw [residueBoxValue, residueFactorData_value hv]
theorem residueBox_step_of_factorData {p : ℕ} (hp : p.Prime)
    (h : ∀ v ∈ residueBox p,
      hHat (factorValue (residueFactorData p v)) ≤
          ((factorValue (residueFactorData p v)).divisors.card : ℚ) →
      hHat (p * factorValue (residueFactorData p v)) <
          ((p * factorValue (residueFactorData p v)).divisors.card : ℚ)) :
    ∀ v ∈ residueBox p,
      hHat (residueBoxValue p v / p) ≤ ((residueBoxValue p v / p).divisors.card : ℚ) →
      hHat (residueBoxValue p v) < ((residueBoxValue p v).divisors.card : ℚ) := by
  intro v hv hinput
  rw [residueBoxValue_factorData hv, Nat.mul_div_right _ hp.pos] at hinput
  rw [residueBoxValue_factorData hv]
  exact h v hv hinput
end EN

namespace EN
open Finset
private theorem w_expand {L g : ℕ} (hg : 0 < g) (hLg : g ≤ L) :
    w L g = (g : ℚ)⁻¹ - 2 / L + (g : ℚ) / (L : ℚ) ^ 2 := by
  have hL : (L : ℚ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [w, Nat.cast_sub hLg]
  field_simp
  <;> ring
private theorem f_one_period_eq_profile {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p p r = (r : ℚ)⁻¹ + ((p - r : ℕ) : ℚ)⁻¹ - 3 / p := by
  rw [(f_eq_two_terms hrp.le).2 (Or.inr (by omega)), w_expand hr hrp.le,
    w_expand (by omega : 0 < p - r) (by omega : p - r ≤ p)]
  rw [Nat.cast_sub hrp.le]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  <;> ring
private theorem w_zero_outside {L : ℕ} {z : ℤ}
    (h : (L : ℤ) ≤ z ∨ z ≤ -(L : ℤ)) : w L z.natAbs = 0 := by
  apply w_eq_zero_iff.mpr ∘ Or.inr
  have hz : (L : ℤ) ≤ (z.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    rcases h with h | h
    · exact h.trans (le_abs_self z)
    · have := neg_le_abs z
      omega
  exact_mod_cast hz
private theorem f_eq_six_terms {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p (3 * p) r =
      w (3 * p) (2 * p + r) + w (3 * p) (p + r) + w (3 * p) r +
      w (3 * p) (p - r) + w (3 * p) (2 * p - r) + w (3 * p) (3 * p - r) := by
  have hp : (0 : ℤ) < p := by omega
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have hrp' : (r : ℤ) < p := by exact_mod_cast hrp
  have hsub : ({-2, -1, 0, 1, 2, 3} : Finset ℤ) ⊆
      Icc (-((3 * p : ℕ) : ℤ)) ((3 * p : ℕ) : ℤ) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_Icc] <;> push_cast <;> omega
  have he : f p (3 * p) r = ∑ k ∈ ({-2, -1, 0, 1, 2, 3} : Finset ℤ),
      w (3 * p) (((p : ℤ) * k - (r : ℤ)).natAbs) := by
    symm
    apply sum_subset hsub
    intro k _ hk
    apply w_zero_outside
    have hk' : k ≠ -2 ∧ k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 := by
      simpa using hk
    push_cast
    by_cases hk0 : k < 0
    · right
      have := mul_nonneg hp.le (by omega : 0 ≤ -k - 3)
      nlinarith
    · left
      have := mul_nonneg hp.le (by omega : 0 ≤ k - 4)
      nlinarith
  have habsneg (a : ℕ) :
      ((p : ℤ) * -(a : ℤ) - (r : ℤ)).natAbs = a * p + r := by
    have hz : (p : ℤ) * -(a : ℤ) - (r : ℤ) = -((a * p + r : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hz, Int.natAbs_neg, Int.natAbs_natCast]
  have habspos (a : ℕ) (ha : 1 ≤ a) :
      ((p : ℤ) * (a : ℤ) - (r : ℤ)).natAbs = a * p - r := by
    rw [show (p : ℤ) * (a : ℤ) = ((a * p : ℕ) : ℤ) by push_cast; ring]
    apply Int.natAbs_natCast_sub_natCast_of_ge
    have := Nat.mul_le_mul_right p ha
    omega
  rw [he]
  rw [sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
    sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
    sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), sum_singleton]
  rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num,
    show (-1 : ℤ) = -(1 : ℕ) by norm_num,
    habsneg 2, habsneg 1]
  simp only [mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, one_mul]
  have hp1 : ((p : ℤ) * 1 - (r : ℤ)).natAbs = p - r := by
    simpa using habspos 1 (by decide)
  have hp2 : ((p : ℤ) * 2 - (r : ℤ)).natAbs = 2 * p - r := by
    simpa using habspos 2 (by decide)
  have hp3 : ((p : ℤ) * 3 - (r : ℤ)).natAbs = 3 * p - r := by
    simpa using habspos 3 (by decide)
  rw [hp1, hp2, hp3]
  ring
private theorem f_three_periods_eq_profile {p r : ℕ} (hr : 0 < r) (hrp : r < p) :
    f p (3 * p) r =
      (r : ℚ)⁻¹ + ((p - r : ℕ) : ℚ)⁻¹ + ((p + r : ℕ) : ℚ)⁻¹ +
      ((2 * p - r : ℕ) : ℚ)⁻¹ + ((2 * p + r : ℕ) : ℚ)⁻¹ +
      ((3 * p - r : ℕ) : ℚ)⁻¹ - 3 / p := by
  rw [f_eq_six_terms hr hrp]
  rw [w_expand (by omega : 0 < 2 * p + r) (by omega : 2 * p + r ≤ 3 * p),
    w_expand (by omega : 0 < p + r) (by omega : p + r ≤ 3 * p),
    w_expand hr (by omega : r ≤ 3 * p),
    w_expand (by omega : 0 < p - r) (by omega : p - r ≤ 3 * p),
    w_expand (by omega : 0 < 2 * p - r) (by omega : 2 * p - r ≤ 3 * p),
    w_expand (by omega : 0 < 3 * p - r) (by omega : 3 * p - r ≤ 3 * p)]
  rw [Nat.cast_sub hrp.le, Nat.cast_sub (by omega : r ≤ 2 * p),
    Nat.cast_sub (by omega : r ≤ 3 * p)]
  push_cast
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  field_simp
  <;> ring
def residueGaps (p ell r : ℕ) : List ℕ :=
  if ell = 1 then [r, p - r] else
  if ell = 2 then [r, p - r, p + r, 2 * p - r] else
  [r, p - r, p + r, 2 * p - r, 2 * p + r, 3 * p - r]
private theorem f_eq_residueGaps {p ell r : ℕ} (hell : ell = 1 ∨ ell = 2 ∨ ell = 3)
    (hr : 0 < r) (hrp : r < p) :
    f p (ell * p) r =
      ((residueGaps p ell r).map fun g : ℕ => (g : ℚ)⁻¹).sum - 3 / p := by
  rcases hell with rfl | rfl | rfl
  · simpa [residueGaps] using f_one_period_eq_profile hr hrp
  · rw [f_two_periods_eq_profile hrp.le, if_neg (by omega), add_zero]
    simp only [residueGaps, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold residueProfile
    rw [Nat.cast_sub hrp.le, Nat.cast_sub (by omega : r ≤ 2 * p)]
    push_cast
    ring
  · simpa [residueGaps, add_assoc] using f_three_periods_eq_profile hr hrp
private theorem residueGaps_pos {p ell r g : ℕ} (hr : 0 < r) (hrp : r < p)
    (hg : g ∈ residueGaps p ell r) : 0 < g := by
  unfold residueGaps at hg
  split_ifs at hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  all_goals rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
def roundedResidueNumerator (p ell Q r : ℕ) : ℕ :=
  p * ((residueGaps p ell r).map (ceilDiv Q)).sum - 3 * Q
private theorem list_reciprocal_le (Q : ℕ) (ds : List ℕ)
    (hds : ∀ g ∈ ds, 0 < g) :
    (Q : ℚ) * (ds.map fun g : ℕ => (g : ℚ)⁻¹).sum ≤
      ((ds.map (ceilDiv Q)).sum : ℕ) := by
  induction ds with
  | nil => simp
  | cons g ds ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    have hg := reciprocal_le_ceil Q g
    have ht := ih (by intro d hd; exact hds d (by simp [hd]))
    linarith
theorem roundedResidueNumerator_sound {p ell Q r : ℕ}
    (hell : ell = 1 ∨ ell = 2 ∨ ell = 3) (hr : 0 < r) (hrp : r < p) :
    (p * Q : ℕ) * f p (ell * p) r ≤ (roundedResidueNumerator p ell Q r : ℚ) := by
  let U := ((residueGaps p ell r).map (ceilDiv Q)).sum
  let S := ((residueGaps p ell r).map fun g : ℕ => (g : ℚ)⁻¹).sum
  have hceil : (Q : ℚ) * S ≤ U :=
    list_reciprocal_le Q _ (fun g hg => residueGaps_pos hr hrp hg)
  have hp : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hnonneg : 0 ≤ f p (ell * p) r := by
    exact sum_nonneg fun k hk => w_nonneg _ _
  have heq : f p (ell * p) r = S - 3 / p := f_eq_residueGaps hell hr hrp
  have hmul : (p * Q : ℕ) * f p (ell * p) r ≤ (p : ℚ) * U - 3 * Q := by
    calc
      _ = (p : ℚ) * ((Q : ℚ) * S) - 3 * Q := by
        rw [heq]
        push_cast
        field_simp
        <;> ring
      _ ≤ (p : ℚ) * U - 3 * Q := by
        exact sub_le_sub_right (mul_le_mul_of_nonneg_left hceil hp.le) _
  have hsub : 3 * Q ≤ p * U := by
    have hz : (0 : ℚ) ≤ (p : ℚ) * U - 3 * Q :=
      (mul_nonneg (by positivity) hnonneg).trans hmul
    exact_mod_cast (by linarith : (3 : ℚ) * Q ≤ (p : ℚ) * U)
  change (p * Q : ℕ) * f p (ell * p) r ≤ ((p * U - 3 * Q : ℕ) : ℚ)
  rw [Nat.cast_sub hsub]
  push_cast
  simpa only [Nat.cast_mul] using hmul
end EN

namespace EN
open Finset
def residuePrefixFactors (p : ℕ) (pre : List ℕ) : List (ℕ × ℕ) :=
  ((residuePrimeCoords p).map Fin.val).zip pre
private theorem take_zip_append (qs pre suffix : List ℕ) :
    (qs.zip (pre ++ suffix)).take pre.length = qs.zip pre := by
  induction pre generalizing qs with
  | nil => simp
  | cons e pre ih => cases qs <;> simp [ih]
private theorem residuePrefixFactors_eq_take {p : ℕ} {v : Fin p → ℕ} {pre : List ℕ}
    (hpre : pre.IsPrefix (residueExponents p v)) :
    residuePrefixFactors p pre = (residueFactorData p v).take pre.length := by
  obtain ⟨suffix, hs⟩ := hpre
  have hzip : residueFactorData p v =
      ((residuePrimeCoords p).map Fin.val).zip (residueExponents p v) := by
    simp only [residueFactorData, residueExponents, List.zip_map']
  rw [hzip, ← hs, take_zip_append]
  rfl
private theorem sum_factor_divisors (fs : List (ℕ × ℕ)) (hf : checkFactors fs = true)
    (g : ℕ → ℕ) : (List.map g (factorDivisors fs)).sum =
      ∑ d ∈ (factorValue fs).divisors, g d := by
  have hd := factorDivisors_nodup hf
  have he := factorDivisors_toFinset hf
  rw [← he]
  clear he
  generalize factorDivisors fs = ds at *
  revert hd
  induction ds with
  | nil => intro _; simp
  | cons d ds ih =>
    intro hd
    have hh := List.nodup_cons.mp hd
    simp [List.toFinset_cons, hh.1, ih hh.2]
private theorem residue_factor_prefix_closes {p ell Q M : ℕ} {B : ℕ → ℕ}
    (hp : p.Prime) (fs gs : List (ℕ × ℕ)) (hf : checkFactors (fs ++ gs) = true)
    (hpm : ¬p ∣ factorValue (fs ++ gs))
    (hvector : residueVectorCheck p B (factorDivisors fs) M = true)
    (hkernel : residueKernelCheck p ell Q (factorDivisors fs).length M = true)
    (hB : ∀ d ∈ (factorValue (fs ++ gs)).divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ))
    (hA : hHat (factorValue (fs ++ gs)) ≤ ((factorValue (fs ++ gs)).divisors.card : ℚ)) :
    hHat (p * factorValue (fs ++ gs)) < ((p * factorValue (fs ++ gs)).divisors.card : ℚ) := by
  obtain ⟨hd, he, _⟩ := factorDivisors_products_sound hf
  exact residue_prefix_closes hp hpm _ _ hd he hvector hkernel hB hA
inductive ResidueLeafKind where
  | preStep
  | kernel
  | direct
  deriving DecidableEq
structure ResidueTerminal where
  exponents : List ℕ
  kind : ResidueLeafKind
  bound : ℕ
def checkResidueTerminal (p ell Q : ℕ) (B : ℕ → ℕ) (c : ResidueTerminal) : Bool :=
  let fs := residuePrefixFactors p c.exponents
  let ds := factorDivisors fs
  match c.kind with
  | .preStep => residueVectorCheck p B ds c.bound &&
      residueKernelCheck p ell Q ds.length c.bound
  | .kernel => decide (c.exponents.length = (residuePrimeCoords p).length) &&
      decide (residueSum p B ds 1 ≤ c.bound) &&
      residueKernelCheck p ell Q ds.length c.bound
  | .direct =>
      let full := factorDivisors ((p, 1) :: fs)
      decide (c.exponents.length = (residuePrimeCoords p).length) &&
        decide (pairUpper Q full < Q * full.length)
def checkResidueInitial (p ell Q : ℕ) (B : ℕ → ℕ) : Bool :=
  (List.range p).all fun r => decide (r = 0 ∨ roundedResidueNumerator p ell Q r ≤ B r)
def checkResidueTree (p ell Q : ℕ) (B : ℕ → ℕ) (cs : List ResidueTerminal) : Bool :=
  decide (p.Prime ∧ (ell = 1 ∨ ell = 2 ∨ ell = 3) ∧ 0 < Q) &&
    checkResidueInitial p ell Q B &&
    checkPrefixCover (cs.map ResidueTerminal.exponents) [] (residueCaps p) &&
    cs.all (checkResidueTerminal p ell Q B)
private theorem checkResidueInitial_sound {p ell Q : ℕ} {B : ℕ → ℕ}
    (hell : ell = 1 ∨ ell = 2 ∨ ell = 3)
    (h : checkResidueInitial p ell Q B = true) {r : ℕ} (hr : 0 < r) (hrp : r < p) :
    (p * Q : ℕ) * f p (ell * p) r ≤ (B r : ℚ) := by
  have hh := List.all_eq_true.mp h r (List.mem_range.mpr hrp)
  have hb : roundedResidueNumerator p ell Q r ≤ B r := by
    rcases of_decide_eq_true hh with hz | hb
    · omega
    · exact hb
  exact (roundedResidueNumerator_sound hell hr hrp).trans (by exact_mod_cast hb)
private theorem checkResidueTerminal_sound {p ell Q : ℕ} {B : ℕ → ℕ} {c : ResidueTerminal}
    (hp : p.Prime) (hQ : 0 < Q)
    (hB : ∀ r, 0 < r → r < p → (p * Q : ℕ) * f p (ell * p) r ≤ (B r : ℚ))
    (hc : checkResidueTerminal p ell Q B c = true)
    {v : Fin p → ℕ} (hv : v ∈ residueBox p)
    (hpre : c.exponents.IsPrefix (residueExponents p v))
    (hA : hHat (factorValue (residueFactorData p v)) ≤
      ((factorValue (residueFactorData p v)).divisors.card : ℚ)) :
    hHat (p * factorValue (residueFactorData p v)) <
      ((p * factorValue (residueFactorData p v)).divisors.card : ℚ) := by
  let fs := residueFactorData p v
  let pre := fs.take c.exponents.length
  let suffix := fs.drop c.exponents.length
  have hfs : checkFactors fs = true := residueFactorData_checked p v
  have hm := (checkFactors_sound hfs).1
  have hfree : ¬p ∣ factorValue fs := residueFactorData_primeFree hp v
  have hsplit : pre ++ suffix = fs := List.take_append_drop _ _
  have hpref : residuePrefixFactors p c.exponents = pre := residuePrefixFactors_eq_take hpre
  have hdivB : ∀ d ∈ (factorValue fs).divisors,
      (p * Q : ℕ) * f p (ell * p) (d % p) ≤ (B (d % p) : ℚ) := by
    intro d hd
    have hnd : ¬p ∣ d := fun hh => hfree (hh.trans (Nat.mem_divisors.mp hd).1)
    have hr : 0 < d % p := Nat.pos_of_ne_zero fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    exact hB _ hr (Nat.mod_lt _ hp.pos)
  have hfull (hlen : c.exponents.length = (residuePrimeCoords p).length) : pre = fs := by
    apply List.take_of_length_le
    simp only [fs, residueFactorData, List.length_map]
    omega
  cases hk : c.kind with
  | «preStep» =>
    simp only [checkResidueTerminal, hk, hpref, Bool.and_eq_true] at hc
    have hh := residue_factor_prefix_closes hp pre suffix
      (by simpa only [hsplit] using hfs) (by simpa only [hsplit] using hfree)
      hc.1 hc.2 (by simpa only [hsplit] using hdivB) (by simpa only [hsplit] using hA)
    simpa only [hsplit] using hh
  | kernel =>
    simp only [checkResidueTerminal, hk, hpref, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpf := hfull hc.1.1
    rw [hpf] at hc
    have hsum : ∑ d ∈ (factorValue fs).divisors, B (d % p) ≤ c.bound := by
      have hh := hc.1.2
      simp only [residueSum, one_mul] at hh
      rwa [sum_factor_divisors fs hfs (fun d => B (d % p))] at hh
    have hker : residueKernelCheck p ell Q ((factorValue fs).divisors.card) c.bound = true := by
      simpa only [factorDivisors_length, (checkFactors_sound hfs).2] using hc.2
    exact residue_integer_closes hp hfree hker hdivB hsum hA
  | direct =>
    simp only [checkResidueTerminal, hk, hpref, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpf := hfull hc.1
    rw [hpf] at hc
    have hff : checkFactors ((p, 1) :: fs) = true := by
      simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hp, hfree⟩, hfs⟩
    have hcount : (factorValue ((p, 1) :: fs)).divisors.card =
        (factorDivisors ((p, 1) :: fs)).length := by
      rw [(checkFactors_sound hff).2, factorDivisors_length]
    have hh := hHat_lt_of_pairUpper hQ (factorDivisors_nodup hff)
      (factorDivisors_toFinset hff) hcount hc.2
    simpa only [factorValue, pow_one] using hh
theorem checkResidueTree_sound {p ell Q : ℕ} {B : ℕ → ℕ} {cs : List ResidueTerminal}
    (h : checkResidueTree p ell Q B cs = true) :
    ∀ v ∈ residueBox p,
      hHat (residueBoxValue p v / p) ≤ ((residueBoxValue p v / p).divisors.card : ℚ) →
      hHat (residueBoxValue p v) < ((residueBoxValue p v).divisors.card : ℚ) := by
  simp only [checkResidueTree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hp, hell, hQ⟩, hinit⟩, hcover⟩, hterminals⟩ := h
  apply residueBox_step_of_factorData hp
  intro v hv hA
  obtain ⟨pre, hpre, hprefix⟩ := checkPrefixCover_sound hcover
    (residueExponents p v) (residueExponents_bounded hv)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hpre
  apply checkResidueTerminal_sound hp hQ
    (fun r hr hrp => checkResidueInitial_sound hell hinit hr hrp)
    (List.all_eq_true.mp hterminals c hc) hv ?_ hA
  simpa only [List.nil_append] using hprefix
end EN


private theorem bridge330077 (n : ℕ) : OMA.S_oeis_a330077.H n = EN.hHat n := by
  unfold OMA.S_oeis_a330077.H EN.hHat EN.pairSum
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases h : d < e
  · simp [h, Nat.cast_sub h.le, one_div]
  · simp [h]


namespace EN.Data
def facAux : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | k+1, n, p, e =>
    if n % p = 0 then facAux k (n/p) p (e+1)
    else if e > 0 then (p,e) :: facAux k n (p+1) 0
    else if n = 1 then []
    else if p*p > n then [(n,1)]
    else facAux k n (p+1) 0
def mkC (n : ℕ) : NumberCertificate :=
  let fs := facAux 128 n 2 0
  ⟨n,fs,certificateDivisors fs⟩
namespace Base
def B (l h : ℕ) := ∀ n : ℕ, l ≤ n → n < h → Good n
theorem joinB {l m h : ℕ} (x : B l m) (y : B m h) : B l h := by
  intro n hn hm
  by_cases t : n < m
  · exact x n hn t
  · exact y n (by omega) hm
def seqC (l k : ℕ) := (List.range k).map (fun i => mkC (l+i))
theorem oneB {l h : ℕ} (t : checkGoodBlock mainScale l (seqC l (h-l)) = true) : B l h := by
  intro n hn hm
  apply checkGoodBlock_sound t n hn
  simp only [seqC, List.length_map, List.length_range]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1 : B 1 91 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b91 : B 91 181 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b181 : B 181 271 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b271 : B 271 361 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b361 : B 361 451 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b451 : B 451 541 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b541 : B 541 631 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b631 : B 631 721 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b721 : B 721 811 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b811 : B 811 901 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b901 : B 901 991 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b991 : B 991 1081 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1081 : B 1081 1171 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1171 : B 1171 1261 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1261 : B 1261 1351 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1351 : B 1351 1441 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1441 : B 1441 1531 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1531 : B 1531 1621 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1621 : B 1621 1711 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1711 : B 1711 1801 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1801 : B 1801 1891 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1891 : B 1891 1981 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b1981 : B 1981 2071 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2071 : B 2071 2161 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2161 : B 2161 2251 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2251 : B 2251 2341 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2341 : B 2341 2431 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2431 : B 2431 2521 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2521 : B 2521 2611 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2611 : B 2611 2701 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2701 : B 2701 2791 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2791 : B 2791 2881 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2881 : B 2881 2971 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b2971 : B 2971 3061 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3061 : B 3061 3151 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3151 : B 3151 3241 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3241 : B 3241 3331 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3331 : B 3331 3421 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3421 : B 3421 3511 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3511 : B 3511 3601 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3601 : B 3601 3691 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3691 : B 3691 3781 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3781 : B 3781 3871 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3871 : B 3871 3961 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b3961 : B 3961 4051 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4051 : B 4051 4141 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4141 : B 4141 4231 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4231 : B 4231 4321 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4321 : B 4321 4411 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4411 : B 4411 4501 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4501 : B 4501 4591 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4591 : B 4591 4681 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4681 : B 4681 4771 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4771 : B 4771 4861 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4861 : B 4861 4951 := oneB (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem b4951 : B 4951 5041 := oneB (by decide +kernel)
theorem base_ok : BaseOK := fun n hn => (joinB (joinB (joinB (joinB (joinB b1 (joinB b91 b181)) (joinB (joinB b271 b361) (joinB b451 b541))) (joinB (joinB b631 (joinB b721 b811)) (joinB (joinB b901 b991) (joinB b1081 b1171)))) (joinB (joinB (joinB b1261 (joinB b1351 b1441)) (joinB (joinB b1531 b1621) (joinB b1711 b1801))) (joinB (joinB b1891 (joinB b1981 b2071)) (joinB (joinB b2161 b2251) (joinB b2341 b2431))))) (joinB (joinB (joinB (joinB b2521 (joinB b2611 b2701)) (joinB (joinB b2791 b2881) (joinB b2971 b3061))) (joinB (joinB b3151 (joinB b3241 b3331)) (joinB (joinB b3421 b3511) (joinB b3601 b3691)))) (joinB (joinB (joinB b3781 (joinB b3871 b3961)) (joinB (joinB b4051 b4141) (joinB b4231 b4321))) (joinB (joinB b4411 (joinB b4501 b4591)) (joinB (joinB b4681 b4771) (joinB b4861 b4951)))))) n (Finset.mem_Icc.mp hn).1 (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
end Base
namespace SmallLifts
def a0 : List NumberCertificate := [24,36,48,60,72,84,120,132].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkGood mainScale) = true := by decide +kernel
def a8 : List NumberCertificate := [156,168,5460,5880,6120,6300,6936,7140].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha8 : a8.all (checkGood mainScale) = true := by decide +kernel
def a16 : List NumberCertificate := [7260,7500,7560,7920,8232,8400,8820,9240].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha16 : a16.all (checkGood mainScale) = true := by decide +kernel
def a24 : List NumberCertificate := [9360,10080,10140,10920,11760,12240,12600,13860].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha24 : a24.all (checkGood mainScale) = true := by decide +kernel
def a32 : List NumberCertificate := [14280,14520,15000,15120,16380,17340,17640,18480].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha32 : a32.all (checkGood mainScale) = true := by decide +kernel
def a40 : List NumberCertificate := [20280,20580,21420,21780,21840,25200,27720,28560].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha40 : a40.all (checkGood mainScale) = true := by decide +kernel
def a48 : List NumberCertificate := [29040,30420,32760,34680,35280,37500,40560,41160].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha48 : a48.all (checkGood mainScale) = true := by decide +kernel
def a56 : List NumberCertificate := [42840,43560,50820,52020,55440,60840,61740,65520].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha56 : a56.all (checkGood mainScale) = true := by decide +kernel
def a64 : List NumberCertificate := [69360,70980,75000,82320,85680,87120,101640,104040].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha64 : a64.all (checkGood mainScale) = true := by decide +kernel
def a72 : List NumberCertificate := [121380,121680,123480,141960,152460,203280,208080,212940].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha72 : a72.all (checkGood mainScale) = true := by decide +kernel
def a80 : List NumberCertificate := [242760,246960,283920,304920,364140,425880,485520,609840].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha80 : a80.all (checkGood mainScale) = true := by decide +kernel
def a88 : List NumberCertificate := [728280,851760,1456560].map mkC
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha88 : a88.all (checkGood mainScale) = true := by decide +kernel
def allCertificates := a0 ++ a8 ++ a16 ++ a24 ++ a32 ++ a40 ++ a48 ++ a56 ++ a64 ++ a72 ++ a80 ++ a88
theorem all_checked : allCertificates.all (checkGood mainScale) = true := by
  simp only [allCertificates,List.all_append,Bool.and_self,ha0,ha8,ha16,ha24,ha32,ha40,ha48,ha56,ha64,ha72,ha80,ha88]
set_option maxRecDepth 100000 in
private theorem coverage :
    ∀ n ∈ smallLifts,
      n ∈ certifiedValues allCertificates ∨ (1 ≤ n ∧ n ≤ 5040) := by decide +kernel
theorem small_ok (hbase : BaseOK) : SmallLiftsOK := by
  intro n hn
  rcases coverage n hn with hc | hb
  · exact good_of_mem_certifiedValues all_checked hc
  · exact hbase n (Finset.mem_Icc.mpr hb)
end SmallLifts

namespace LargeLifts
private def primeValues : List ℕ :=
  (List.range 674).filter fun p => decide (19 ≤ p) && checkPrime p
private def exceptionValues : List ℕ :=
  [12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040]
private def exponentValues (p : ℕ) : List ℕ :=
  if p < 29 then [1, 2] else [1]
private theorem mem_primeValues {p : ℕ} : p ∈ primeValues ↔ p ∈ largePrimes 674 := by
  simp only [primeValues, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, checkPrime_iff, lp_eq, Finset.mem_filter, Finset.mem_Ico]
  tauto
private theorem mem_exceptionValues {e : ℕ} : e ∈ exceptionValues ↔ e ∈ exceptions := by
  simp [exceptionValues, exceptions]
private theorem mem_exponentValues {p a : ℕ} :
    a ∈ exponentValues p ↔ a ∈ largeLiftExponents p := by
  by_cases hp : p < 29
  · simp only [exponentValues, largeLiftExponents, if_pos hp, Finset.mem_Icc,
      List.mem_cons, List.not_mem_nil, or_false]
    omega
  · simp only [exponentValues, largeLiftExponents, if_neg hp, Finset.mem_Icc,
      List.mem_cons, List.not_mem_nil, or_false]
    omega
private def canonicalLargeTriples : List (ℕ × ℕ × ℕ) :=
  primeValues.flatMap fun p =>
    exceptionValues.flatMap fun e => (exponentValues p).map fun a => (e, p, a)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem canonical_toFinset : canonicalLargeTriples.toFinset = largeLiftTriples := by
  ext v
  simp only [canonicalLargeTriples, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    mem_primeValues, mem_exceptionValues, mem_exponentValues, lt_eq_set,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, e, he, a, ha, hv⟩
    exact ⟨e, he, p, hp, a, ha, hv⟩
  · rintro ⟨e, he, p, hp, a, ha, hv⟩
    exact ⟨p, hp, e, he, a, ha, hv⟩


def makeTriples (ps : List ℕ) :=
  ps.flatMap fun p =>
    exceptionValues.flatMap fun e => (exponentValues p).map fun a => (e,p,a)

-- 2520 · 23 的加权相邻差估计不足，单独检查全部约数对。
def quick (Q n : ℕ) (fs : List (ℕ × ℕ)) (ds : List ℕ) : Bool :=
  decide (0 < Q) && checkDivisors n fs ds &&
    if n = 57960 then decide (pairUpper Q ds < Q * ds.length)
    else decide (gapUpper (weights Q ds.length) ds < Q * ds.length)
theorem quick_sound {Q n : ℕ} {fs : List (ℕ × ℕ)} {ds : List ℕ}
    (h : quick Q n fs ds = true) : hHat n < (n.divisors.card : ℚ) := by
  unfold quick at h
  obtain ⟨h0,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hd⟩ := Bool.and_eq_true_iff.mp h0
  have hQ := of_decide_eq_true hq
  obtain ⟨hs,he,ht⟩ := checkDivisors_sound hd
  split_ifs at hb
  · exact hHat_lt_of_pairUpper hQ hs.nodup he ht (of_decide_eq_true hb)
  · have hg := gapUpper_sound Q hs he
    have hi : (gapUpper (weights Q ds.length) ds : ℚ) <
        (Q : ℚ) * ds.length := by exact_mod_cast of_decide_eq_true hb
    rw [ht]
    exact lt_of_mul_lt_mul_left (hg.trans_lt hi) (Nat.cast_nonneg Q)
def testT (v : ℕ × ℕ × ℕ) : Bool :=
  let fs := (v.2.1,v.2.2) :: facAux 128 v.1 2 0
  quick mainScale (largeLiftValue v) fs (certificateDivisors fs)
theorem test_sound {v : ℕ × ℕ × ℕ} (h : testT v = true) :
    hHat (largeLiftValue v) < ((largeLiftValue v).divisors.card : ℚ) := by
  unfold testT at h
  exact quick_sound h

def a0 := makeTriples [19]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (testT) = true := by decide +kernel
def a1 := makeTriples [23]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha1 : a1.all (testT) = true := by decide +kernel
def a2 := makeTriples [29]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha2 : a2.all (testT) = true := by decide +kernel
def a3 := makeTriples [31]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha3 : a3.all (testT) = true := by decide +kernel
def a4 := makeTriples [37]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha4 : a4.all (testT) = true := by decide +kernel
def a5 := makeTriples [41]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha5 : a5.all (testT) = true := by decide +kernel
def a6 := makeTriples [43]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha6 : a6.all (testT) = true := by decide +kernel
def a7 := makeTriples [47]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha7 : a7.all (testT) = true := by decide +kernel
def a8 := makeTriples [53]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha8 : a8.all (testT) = true := by decide +kernel
def a9 := makeTriples [59]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha9 : a9.all (testT) = true := by decide +kernel
def a10 := makeTriples [61]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha10 : a10.all (testT) = true := by decide +kernel
def a11 := makeTriples [67]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha11 : a11.all (testT) = true := by decide +kernel
def a12 := makeTriples [71]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha12 : a12.all (testT) = true := by decide +kernel
def a13 := makeTriples [73]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha13 : a13.all (testT) = true := by decide +kernel
def a14 := makeTriples [79]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha14 : a14.all (testT) = true := by decide +kernel
def a15 := makeTriples [83]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha15 : a15.all (testT) = true := by decide +kernel
def a16 := makeTriples [89]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha16 : a16.all (testT) = true := by decide +kernel
def a17 := makeTriples [97]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha17 : a17.all (testT) = true := by decide +kernel
def a18 := makeTriples [101]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha18 : a18.all (testT) = true := by decide +kernel
def a19 := makeTriples [103]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha19 : a19.all (testT) = true := by decide +kernel
def a20 := makeTriples [107]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha20 : a20.all (testT) = true := by decide +kernel
def a21 := makeTriples [109]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha21 : a21.all (testT) = true := by decide +kernel
def a22 := makeTriples [113]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha22 : a22.all (testT) = true := by decide +kernel
def a23 := makeTriples [127]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha23 : a23.all (testT) = true := by decide +kernel
def a24 := makeTriples [131]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha24 : a24.all (testT) = true := by decide +kernel
def a25 := makeTriples [137]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha25 : a25.all (testT) = true := by decide +kernel
def a26 := makeTriples [139]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha26 : a26.all (testT) = true := by decide +kernel
def a27 := makeTriples [149]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha27 : a27.all (testT) = true := by decide +kernel
def a28 := makeTriples [151]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha28 : a28.all (testT) = true := by decide +kernel
def a29 := makeTriples [157]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha29 : a29.all (testT) = true := by decide +kernel
def a30 := makeTriples [163]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha30 : a30.all (testT) = true := by decide +kernel
def a31 := makeTriples [167]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha31 : a31.all (testT) = true := by decide +kernel
def a32 := makeTriples [173]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha32 : a32.all (testT) = true := by decide +kernel
def a33 := makeTriples [179]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha33 : a33.all (testT) = true := by decide +kernel
def a34 := makeTriples [181]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha34 : a34.all (testT) = true := by decide +kernel
def a35 := makeTriples [191]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha35 : a35.all (testT) = true := by decide +kernel
def a36 := makeTriples [193]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha36 : a36.all (testT) = true := by decide +kernel
def a37 := makeTriples [197]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha37 : a37.all (testT) = true := by decide +kernel
def a38 := makeTriples [199]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha38 : a38.all (testT) = true := by decide +kernel
def a39 := makeTriples [211]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha39 : a39.all (testT) = true := by decide +kernel
def a40 := makeTriples [223]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha40 : a40.all (testT) = true := by decide +kernel
def a41 := makeTriples [227]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha41 : a41.all (testT) = true := by decide +kernel
def a42 := makeTriples [229]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha42 : a42.all (testT) = true := by decide +kernel
def a43 := makeTriples [233]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha43 : a43.all (testT) = true := by decide +kernel
def a44 := makeTriples [239]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha44 : a44.all (testT) = true := by decide +kernel
def a45 := makeTriples [241]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha45 : a45.all (testT) = true := by decide +kernel
def a46 := makeTriples [251]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha46 : a46.all (testT) = true := by decide +kernel
def a47 := makeTriples [257]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha47 : a47.all (testT) = true := by decide +kernel
def a48 := makeTriples [263]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha48 : a48.all (testT) = true := by decide +kernel
def a49 := makeTriples [269]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha49 : a49.all (testT) = true := by decide +kernel
def a50 := makeTriples [271]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha50 : a50.all (testT) = true := by decide +kernel
def a51 := makeTriples [277]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha51 : a51.all (testT) = true := by decide +kernel
def a52 := makeTriples [281]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha52 : a52.all (testT) = true := by decide +kernel
def a53 := makeTriples [283]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha53 : a53.all (testT) = true := by decide +kernel
def a54 := makeTriples [293]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha54 : a54.all (testT) = true := by decide +kernel
def a55 := makeTriples [307]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha55 : a55.all (testT) = true := by decide +kernel
def a56 := makeTriples [311]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha56 : a56.all (testT) = true := by decide +kernel
def a57 := makeTriples [313]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha57 : a57.all (testT) = true := by decide +kernel
def a58 := makeTriples [317]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha58 : a58.all (testT) = true := by decide +kernel
def a59 := makeTriples [331]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha59 : a59.all (testT) = true := by decide +kernel
def a60 := makeTriples [337]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (testT) = true := by decide +kernel
def a61 := makeTriples [347]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha61 : a61.all (testT) = true := by decide +kernel
def a62 := makeTriples [349]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha62 : a62.all (testT) = true := by decide +kernel
def a63 := makeTriples [353]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha63 : a63.all (testT) = true := by decide +kernel
def a64 := makeTriples [359]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha64 : a64.all (testT) = true := by decide +kernel
def a65 := makeTriples [367]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha65 : a65.all (testT) = true := by decide +kernel
def a66 := makeTriples [373]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha66 : a66.all (testT) = true := by decide +kernel
def a67 := makeTriples [379]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha67 : a67.all (testT) = true := by decide +kernel
def a68 := makeTriples [383]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha68 : a68.all (testT) = true := by decide +kernel
def a69 := makeTriples [389]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha69 : a69.all (testT) = true := by decide +kernel
def a70 := makeTriples [397]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha70 : a70.all (testT) = true := by decide +kernel
def a71 := makeTriples [401]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha71 : a71.all (testT) = true := by decide +kernel
def a72 := makeTriples [409]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha72 : a72.all (testT) = true := by decide +kernel
def a73 := makeTriples [419]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha73 : a73.all (testT) = true := by decide +kernel
def a74 := makeTriples [421]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha74 : a74.all (testT) = true := by decide +kernel
def a75 := makeTriples [431]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha75 : a75.all (testT) = true := by decide +kernel
def a76 := makeTriples [433]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha76 : a76.all (testT) = true := by decide +kernel
def a77 := makeTriples [439]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha77 : a77.all (testT) = true := by decide +kernel
def a78 := makeTriples [443]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha78 : a78.all (testT) = true := by decide +kernel
def a79 := makeTriples [449]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha79 : a79.all (testT) = true := by decide +kernel
def a80 := makeTriples [457]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha80 : a80.all (testT) = true := by decide +kernel
def a81 := makeTriples [461]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha81 : a81.all (testT) = true := by decide +kernel
def a82 := makeTriples [463]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha82 : a82.all (testT) = true := by decide +kernel
def a83 := makeTriples [467]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha83 : a83.all (testT) = true := by decide +kernel
def a84 := makeTriples [479]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha84 : a84.all (testT) = true := by decide +kernel
def a85 := makeTriples [487]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha85 : a85.all (testT) = true := by decide +kernel
def a86 := makeTriples [491]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha86 : a86.all (testT) = true := by decide +kernel
def a87 := makeTriples [499]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha87 : a87.all (testT) = true := by decide +kernel
def a88 := makeTriples [503]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha88 : a88.all (testT) = true := by decide +kernel
def a89 := makeTriples [509]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha89 : a89.all (testT) = true := by decide +kernel
def a90 := makeTriples [521]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha90 : a90.all (testT) = true := by decide +kernel
def a91 := makeTriples [523]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha91 : a91.all (testT) = true := by decide +kernel
def a92 := makeTriples [541]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha92 : a92.all (testT) = true := by decide +kernel
def a93 := makeTriples [547]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha93 : a93.all (testT) = true := by decide +kernel
def a94 := makeTriples [557]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha94 : a94.all (testT) = true := by decide +kernel
def a95 := makeTriples [563]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha95 : a95.all (testT) = true := by decide +kernel
def a96 := makeTriples [569]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha96 : a96.all (testT) = true := by decide +kernel
def a97 := makeTriples [571]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha97 : a97.all (testT) = true := by decide +kernel
def a98 := makeTriples [577]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha98 : a98.all (testT) = true := by decide +kernel
def a99 := makeTriples [587]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha99 : a99.all (testT) = true := by decide +kernel
def a100 := makeTriples [593]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha100 : a100.all (testT) = true := by decide +kernel
def a101 := makeTriples [599]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha101 : a101.all (testT) = true := by decide +kernel
def a102 := makeTriples [601]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha102 : a102.all (testT) = true := by decide +kernel
def a103 := makeTriples [607]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha103 : a103.all (testT) = true := by decide +kernel
def a104 := makeTriples [613]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha104 : a104.all (testT) = true := by decide +kernel
def a105 := makeTriples [617]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha105 : a105.all (testT) = true := by decide +kernel
def a106 := makeTriples [619]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha106 : a106.all (testT) = true := by decide +kernel
def a107 := makeTriples [631]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha107 : a107.all (testT) = true := by decide +kernel
def a108 := makeTriples [641]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha108 : a108.all (testT) = true := by decide +kernel
def a109 := makeTriples [643]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha109 : a109.all (testT) = true := by decide +kernel
def a110 := makeTriples [647]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha110 : a110.all (testT) = true := by decide +kernel
def a111 := makeTriples [653]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha111 : a111.all (testT) = true := by decide +kernel
def a112 := makeTriples [659]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha112 : a112.all (testT) = true := by decide +kernel
def a113 := makeTriples [661]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha113 : a113.all (testT) = true := by decide +kernel
def a114 := makeTriples [673]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha114 : a114.all (testT) = true := by decide +kernel
theorem joinT {l r : List (ℕ × ℕ × ℕ)}
    (hl : l.all testT = true) (hr : r.all testT = true) :
    (l ++ r).all testT = true := by
  rw [List.all_append, hl, hr]
  rfl
def ts := ((((((a0 ++ (a1 ++ a2)) ++ ((a3 ++ a4) ++ (a5 ++ a6))) ++ ((a7 ++ (a8 ++ a9)) ++ ((a10 ++ a11) ++ (a12 ++ a13)))) ++ (((a14 ++ (a15 ++ a16)) ++ ((a17 ++ a18) ++ (a19 ++ a20))) ++ ((a21 ++ (a22 ++ a23)) ++ ((a24 ++ a25) ++ (a26 ++ a27))))) ++ ((((a28 ++ (a29 ++ a30)) ++ ((a31 ++ a32) ++ (a33 ++ a34))) ++ ((a35 ++ (a36 ++ a37)) ++ ((a38 ++ a39) ++ (a40 ++ a41)))) ++ (((a42 ++ (a43 ++ a44)) ++ ((a45 ++ a46) ++ (a47 ++ a48))) ++ (((a49 ++ a50) ++ (a51 ++ a52)) ++ ((a53 ++ a54) ++ (a55 ++ a56)))))) ++ (((((a57 ++ (a58 ++ a59)) ++ ((a60 ++ a61) ++ (a62 ++ a63))) ++ ((a64 ++ (a65 ++ a66)) ++ ((a67 ++ a68) ++ (a69 ++ a70)))) ++ (((a71 ++ (a72 ++ a73)) ++ ((a74 ++ a75) ++ (a76 ++ a77))) ++ (((a78 ++ a79) ++ (a80 ++ a81)) ++ ((a82 ++ a83) ++ (a84 ++ a85))))) ++ ((((a86 ++ (a87 ++ a88)) ++ ((a89 ++ a90) ++ (a91 ++ a92))) ++ ((a93 ++ (a94 ++ a95)) ++ ((a96 ++ a97) ++ (a98 ++ a99)))) ++ (((a100 ++ (a101 ++ a102)) ++ ((a103 ++ a104) ++ (a105 ++ a106))) ++ (((a107 ++ a108) ++ (a109 ++ a110)) ++ ((a111 ++ a112) ++ (a113 ++ a114)))))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem eqT : ts = canonicalLargeTriples := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem test_all : ts.all testT = true :=
  (joinT (joinT (joinT (joinT (joinT (joinT ha0 (joinT ha1 ha2)) (joinT (joinT ha3 ha4) (joinT ha5 ha6))) (joinT (joinT ha7 (joinT ha8 ha9)) (joinT (joinT ha10 ha11) (joinT ha12 ha13)))) (joinT (joinT (joinT ha14 (joinT ha15 ha16)) (joinT (joinT ha17 ha18) (joinT ha19 ha20))) (joinT (joinT ha21 (joinT ha22 ha23)) (joinT (joinT ha24 ha25) (joinT ha26 ha27))))) (joinT (joinT (joinT (joinT ha28 (joinT ha29 ha30)) (joinT (joinT ha31 ha32) (joinT ha33 ha34))) (joinT (joinT ha35 (joinT ha36 ha37)) (joinT (joinT ha38 ha39) (joinT ha40 ha41)))) (joinT (joinT (joinT ha42 (joinT ha43 ha44)) (joinT (joinT ha45 ha46) (joinT ha47 ha48))) (joinT (joinT (joinT ha49 ha50) (joinT ha51 ha52)) (joinT (joinT ha53 ha54) (joinT ha55 ha56)))))) (joinT (joinT (joinT (joinT (joinT ha57 (joinT ha58 ha59)) (joinT (joinT ha60 ha61) (joinT ha62 ha63))) (joinT (joinT ha64 (joinT ha65 ha66)) (joinT (joinT ha67 ha68) (joinT ha69 ha70)))) (joinT (joinT (joinT ha71 (joinT ha72 ha73)) (joinT (joinT ha74 ha75) (joinT ha76 ha77))) (joinT (joinT (joinT ha78 ha79) (joinT ha80 ha81)) (joinT (joinT ha82 ha83) (joinT ha84 ha85))))) (joinT (joinT (joinT (joinT ha86 (joinT ha87 ha88)) (joinT (joinT ha89 ha90) (joinT ha91 ha92))) (joinT (joinT ha93 (joinT ha94 ha95)) (joinT (joinT ha96 ha97) (joinT ha98 ha99)))) (joinT (joinT (joinT ha100 (joinT ha101 ha102)) (joinT (joinT ha103 ha104) (joinT ha105 ha106))) (joinT (joinT (joinT ha107 ha108) (joinT ha109 ha110)) (joinT (joinT ha111 ha112) (joinT ha113 ha114)))))))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem large_ok : LargeLiftsOK := by
  intro v hv
  rw [← canonical_toFinset, ← eqT, List.mem_toFinset] at hv
  exact test_sound (List.all_eq_true.mp test_all v hv)
end LargeLifts
end EN.Data

namespace EN.Data.Extra
open EN
private def certificates : List NumberCertificate :=
  [
    ⟨625, [(5, 4)], [1, 5, 25, 125, 625]⟩,
    ⟨6875, [(5, 4), (11, 1)], [1, 5, 11, 25, 55, 125, 275, 625, 1375, 6875]⟩,
    ⟨343, [(7, 3)], [1, 7, 49, 343]⟩,
    ⟨4459, [(7, 3), (13, 1)], [1, 7, 13, 49, 91, 343, 637, 4459]⟩,
    ⟨121, [(11, 2)], [1, 11, 121]⟩,
    ⟨169, [(13, 2)], [1, 13, 169]⟩
  ]
private theorem chunk_checked : certificates.all (checkGood 4294967296) = true := by decide +kernel
private theorem values_eq : certifiedValues certificates = extraValues := by decide +kernel
theorem extra_ok : ExtraOK := by
  intro n hn
  exact good_of_mem_certifiedValues chunk_checked (by rwa [values_eq])
end EN.Data.Extra


namespace EN.Data
def unpackV : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => n % 32 :: unpackV k (n / 32)
def unpackT (x : ℕ) : ResidueTerminal :=
  let a := x % 128
  ⟨unpackV (a/4) (x/128), if a%4 = 0 then .direct else if a%4 = 1 then .kernel else .preStep,
    x / (128*32^(a/4))⟩

-- 每个剩余类占 40 位。checkResidueInitial 对照有理上界的向上取整值核验整张表。
namespace ResidueP19
def initialVector (r : ℕ) := (0x1284e1b606090cd909ff05ed654adb0466cdc2c503864a07bd02fb61695902a42bae3e0270769ae70258486a360258486a360270769ae702a42bae3e02fb61695903864a07bd0466cdc2c505ed654adb090cd909ff1284e1b6060000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [28,137438953500,4294967324,141733920796,8589934620,146028888092,134217756,137573171228,496513181026477437616157,141868138524,779430413958579136495645,1601526539060361000124446,268435484,795279592580530263031838,24852487268141830766618,30595113507000223268890,4194332,137443147804,539178892169551319924765,872679121750716581937181,776709276892936271822877,1601526539060360870101022,138412060,137577365532,1035692073196024462573597,2051817446182373512183838,48629365339118043660314,272629788,1590559185160922822869022,49704974536279102324762,61190227013991592362010,8388636,795279592580530002984990,24852487268141570719770,30595113506999963222042,142606364,1590559185160922692845598,49704974536278972301338,61190227013991462338586,276824092,2385838777741315382706206,74557461804416373882906,91785340520982961455130,12582940,137451536412,1035692073196024336744477,2051817446182373386354718,48629365339117917831194,146800668,137585754140,1755611598853111141105693,4028795927419217478942750,86880730923417854803994,281018396,3181118370321707942543390,99409949072553645441050,122380454027974330548250,131100,137439084572,518797313457916246884381].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [934750574276994926772254,25314426349325786415130,134348828,1043776700637820028583965,830013410607505260806173,1862117419589942055665694,47623951157795737436186,776640227129558171670,4325404,916400121979175195246621,4299292700,1862117419589941925642270,47623951157795607412762,138543132,2074818020874252118523934,63113881011876870094874,86504653363308654624794,1553280454258851971094,24270007097798819858,12714012,2074818020874251992694814,63113881011876744265754,86504653363308528795674,146931740,4010224981166227823132702,123852197104115045761050,170004405185761209614362,3106560908517439569942,262172,737858893013839589408797,746078047673352102084637,1556139690851639824220190,1011216886026045936107549,2303396851007900862382110,791075823416296865814,956097297093748850710,24721119481759531026,29878040534179905554,46507764802539225106,518797313457911952179229,934750574276990632067102,836448364417121926905885,1867716947703819263148062,47743180134790868631578,830013410607500966101021,1862117419589937760960542,65694236765242129776666,92991566372943746695194,1391434376458969415702,4587548,1862117419589937630937118,65694236765241999753242,92991566372943616671770,1972308781621152448534,2782868752917674197014,43482324264343175186,61634649425669652498,524316,1328858956636199674445854,1057294144822940982050845].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a120 : List ResidueTerminal := [2419866627446953820553246,62396452865952247709722,1319475672917616361494,1732737524223038717974,41233614778676019218,54148047631970467858,75197562640610623506,4124,137438957596,4294971420,141733924892,8589938716,146028892188,134221852,957971642924043587293213,1070946993201050938249245,2137109967355704678289438,50166933322635702964250,776640227129558044694,4198428,1059626509825162524758045,4299165724,2137109967355704548266014,50166933322635572940826,138416156,2051817446182369217220638,4433383452,4069415598931304607911966,95415319560788451004442,1553280454258851844118,24270007097798692882,12587036,2051817446182369091391518,4307554332,4069415598931304482082846,95415319560788325175322,2164992997335358758719517,4028795927419213183979550,127233176205071617101850,172547387350601175142426,3106560908517439442966,135196,934750574276990631809054,4295102492,1867716947703819262890014,47743180134790868373530,951435178594414928990237,1862117419589937760702494,65694236765242129518618,92991566372943746437146,1391434376458969157654,988602872143485889286173,1862117419589937630679070,65694236765241999495194,92991566372943616413722,1972308781621152190486,2782868752917673938966,43482324264342917138,61634649425669394450,266268].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha120 : a120.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a180 : List ResidueTerminal := [1556139690851635529256990,4295233564,3053290225945092859105310,2302217738524854487093277,4538406279115056047460382,1491974379212080680982,1912194594187229007894,46624199350377779218,59756081068351164434,90812076536082206738,397340,1867716947703814968184862,66331161099980591468570,94324869846164675366938,2052944898913812746262,2688834821316518744086,64154528091057033234,84026088166141595666,118520024587705913362,528412,2419866627446949525590046,83266063337014665154586,116462581604821900988442,2421110295808189141014,3303628970645929857046,75659696744006422546,103238405332685819922,141792279128726573074,8220,137438961692,4294975516,141733928988,8589942812,146028896284,701870311947540130439197,1601526539060352410198046,50166933322631408001050,74524133758841028354074,956097297093748596758,783245741222418901377053,1601526539060352280174622,50166933322631277977626,74524133758840898330650,1519667666847304523798,1912194594187232944150,29878040534179651602,47489614588986531858,772534983804985358,270364,2303396851007892272455710,4295237660,4538406279115051752497182,110224668534035861217306,2246753626896728334358,2868291891280709165078,70211050840523022354,89634121602522423314,129032340978100609042,1457006229699567630,1904188625059848206].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha180 : a180.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a240 : List ResidueTerminal := [12316,137438965788,4294979612,141733933084,8589946908,146028900380,797840156805187296571421,1755811799729230749642781,66784686479865767014426,98796298661745018286106,1391434376458969034774,4206620,137443160092,66784686479865636991002,98796298661744888262682,2003727974787474010134,2782868752917673816086,43482324264342794258,62616499212116832274,891447614933970958,1484050455905710094,1781193683342077966,2307764651725172750,618726870121443984687133,1352080025283252495335453,1227204089734947462463517,2699509928172304386244637,1960557244896622829125661,146028904476,1035370541528567953506333,2517926661039390162173982,83634026860164111417370,119891748973989037359130,1732737524223038210070,4210716,2517926661039390032150558,83634026860163981393946,119891748973988907335706,2454371003984185933846,3465475048445812162582,54148047631969959954,76699093874514083858,1267298657070366734,1717700726819667982,2307764651725045774,2714882450035064846,701870311947539996233757,1601526539060352275992606,50166933322631273795610,74524133758840894148634,1519667666847300341782,1912194594187228762134,47489614588978155538,59756081068350918674,84844463792404320274,1453367650079100942,2194095338766487566,2837877391752581134,3324383763085414414,26484528645300234].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha240 : a240.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a300 : List ResidueTerminal := [27857737966710794,156,137438953628,4294967452,997555057298888466628765,8589934748,1380872394093055354863773,134217884,137573171356,4429185180,141868138652,50047704345640437809306,776640227129558040726,4194460,1002205179692951636279453,872679121750579142983837,1512157080070046502355101,50047704345640307785882,138412188,2103403210462845114253469,64119295193199172124826,95039242000679259078810,1553280454258851840150,24270007097798688914,12583068,2103403210462844988424349,64119295193199046295706,95039242000679133249690,146800796,4051796502111096085151902,125899872731850554212506,172428158373605909987482,3106560908517439438998,131228,137439084700,29210955446155957371034,49467362275234511192218,1043776700637682589630621,1989493998248582464012445,58191169362185685172378,86761501946422577201306,1391434376458969153686,916400121979037756293277,1781695514765843841024157,58191169362185555148954,86761501946422447177882,2026189473510016024726,2782868752917673934998,43482324264342913170,63318421047196385426,737858893013702150455453,1624527113752235177410718,48629365339113610543258,71981151594000928735386,1545855071100944515222,1912194594187229003926,48307970971904770194,59756081068351160466,84728029244557623442,891447614934220942].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha300 : a300.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a360 : List ResidueTerminal := [1267298657070743694,4252,1049376859317217718702237,4294971548,2046931916615968746377373,8589938844,2652939155780305338503325,957971642923906148339869,1880688365842923121545373,66784686479865767006362,98796298661745018278042,1391434376458969026710,1059626509825025085804701,1660034220875617480478877,66784686479865636982938,98796298661744888254618,2003727974787474002070,2782868752917673808022,43482324264342786194,62616499212116824210,891447614933962894,1484050455905702030,1781193683342069902,2307764651725164686,8348,137438961820,4294975644,3236320522121090827296925,8589942940,4617192916214004448239773,1563990760801125277846,1912194594187228749974,48874711275035173010,59756081068350906514,92811759766292406418,1509624092872024206,2196690417297399950,2651389493512642702,3351427989291671694,12444,137438965916,4294979740,141733933212,8589947036,6498230411109857616736414,1755811799729093310689437,4220394068453251352637598,128732912503112786260122,190658826071755578159258,2688834821316518359190,4206748,4220394068453251222614174,128732912503112656236698,190658826071755448135834,3900953744126871875734,5377669642632772464790,84026088166141210770,121904804503973015698,1766078127399907470,2900367492696518798].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha360 : a360.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a420 : List ResidueTerminal := [3505786495158333582,4391893983946092686,1352080025283115056382109,137438970012,2699509928172166947291293,5308841805604731240857758,8589951132,7879102805202766942716062,2458912754921279340694,3303628970645929345174,76841023591289995410,103238405332685308050,144358702662067175570,2364021094517719182,3394712260730699918,4391893983945965710,5373164028544172174,47729210229543050,51200280055406730,55189941481271434,284,137438953756,776709276892931972661533,1601526539060356570939678,1076883171861002849354013,1779004640425156133519645,134218012,1624527113752235311366430,48629365339113744498970,71981151594001062691098,956097297093748588822,764674794969433540395293,1624527113752235181343006,48629365339113614475546,71981151594000932667674,1545855071100948447510,1912194594187232936214,29878040534179643666,48307970971912896786,131356,137439084828,47623951157791308251418,72406223704917438234906,1542129165569842348310,1912194594187228872982,48191536424057700626,59756081068351029522,92245019463161872658,262428,2385386581457820228780318,71896116060695298310426,101396384048460425593114,2262694490778535985430,2868291891280709157142,70709202836829503762,89634121602522415378,129483434118732841234,1453367650079342862,1706223750498222350,4380].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha420 : a420.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a480 : List ResidueTerminal := [1601526539060352275976478,50166933322631273779482,74524133758840894132506,1519667666847300325654,1912194594187228746006,47489614588978139410,59756081068350902546,84844463792404304146,1453367650079084814,2194095338766471438,2837877391752565006,3324383763085398286,8476,137438961948,74524133758836599169306,113277758343093671698714,2249410987312394805526,2868291891280708903190,70294093353512345874,89634121602522161426,131966815139084116242,2209662588650922254,3094372071791403278,4032260655565644046,4995161638845292814,47729210229534986,16668,3922341024881283902226718,119891748973984608174362,178020777507845564285210,3476185354988085592342,4780486485467669217558,108630792343377690898,149390202670864679186,212323921902977433874,3377001626257735950,4997756717375963406,6386144560284057870,8019871822755938574,68646575540556042,75554350706221322,82742216059154698,412,1062127152935635334988189,29210955446155957240218,49467362275234511061402,914250642695443240190365,1611149931147121488036253,58191169362185685041562,86761501946422577070490,1391434376458969022870,4194716,137443148188,58191169362185555018138,86761501946422447047066,2026189473510015893910,2782868752917673804182,43482324264342782354,63318421047196254610,131484].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha480 : a480.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a540 : List ResidueTerminal := [137439084956,58246925638748952723866,94458899930273328267674,2056918628700753363350,2688834821316518478230,64278707146898669970,84026088166141329810,123138270370216411538,1505985513251930510,1777555103721849230,2280279188810760590,27857737966686602,47175752902254986,55189941481255306,73875659203690890,82742216059146634,97958630951772554,110241298515784074,540,1230418731393026134901277,41526842394881239810586,56166388439431077954074,1092791871660778841965085,2704672587106812956770846,73681099216271108473370,110657589289217375076890,1732737524223038194198,4194844,2704672587106812826747422,73681099216270978449946,110657589289217245053466,2476832502706727813654,3465475048445812146710,54148047631969944082,77401015709593502226,131612,2639483217628987469726237,74720188458938105201178,110538360312221975839258,2429024641467686191638,3303628970645929460246,75907020045865320978,103238405332685423122,145366234950503891474,262684,3887920269440955915174430,108814178171774038180378,164191564225891533062682,3454323759756802785814,4780486485467669463574,107947617492400341522,149390202670864925202,211757181599847023122,2280279188810629646,2711243870414832142,39603083033448970,53564442099982858,73875659203686922,84367715440411146,105531300820570634].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha540 : a540.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def a600 : List ResidueTerminal := [115391059844162058,136082284101136906,668,1624527113752235177149086,48629365339113610281626,71981151594000928473754,1545855071100944253590,1912194594187228742294,48307970971904508562,59756081068350898834,84728029244557361810,1505985513251799694,2209662588651045518,2639912517190943374,3320745183465177742,46376576747049610,68646575540544138,90636484146770570,106084758147842698,128873842909270666,141211469590585994,163886848738882186,812880235066118,870554311459718,911805436224518,1237596344796294,1308,2872964165564203622466846,82723355051949543130394,125634355507670485566746,2575094805262617281814,3644932118409998501142,80471712664456791314,113904128700312454418,159674763190707684626,2487255557849875726,3581439680585139470,4626202681705628942,5935742490535003406,78891139080000778,119814258105918730,153702029760279818,188908082330092810,222795853984453898,255444697769469194,288612133154485514,1474242278196614,1517155069490694,1621429706172038,1673888815625990,1724685671290758,1782359747684358,1823610872449158].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha600 : a600.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60 ++ a120 ++ a180 ++ a240 ++ a300 ++ a360 ++ a420 ++ a480 ++ a540 ++ a600
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 19 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60,ha120,ha180,ha240,ha300,ha360,ha420,ha480,ha540,ha600]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 19 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 19,
      hHat (residueBoxValue 19 v / 19) ≤ ((residueBoxValue 19 v / 19).divisors.card : ℚ) →
      hHat (residueBoxValue 19 v) < ((residueBoxValue 19 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP19

namespace ResidueP23
def initialVector (r : ℕ) := (0x1683d06bb40b09b81959073c755c52055c28c73304429b4927038debb6f5031462464302c16a8b610289edc51a0267b3efd50257582d2d0257582d2d0267b3efd50289edc51a02c16a8b610314624643038debb6f504429b4927055c28c733073c755c520b09b819591683d06bb40000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [32,4398046511136,137438953504,4535485464608,4294967328,21285981688805317830246434,665186927775170342944798,16728825564424950010347553,27808465163275382112124962,869014536352364012503070,134217760,4398180728864,21547066882644529760960545,46483610480615246576746529,19053492717531535652159521,35487936381797980253978658,1108998011931191173709854,29492251257588735279130,17173073058788989189750817,4398314946592,25149343851195772075769889,70982891382246155699093538,30759426117568244482074,36590716910318819213338,4194336,21285981688805313539473442,665186927775166052171806,4299161632,41737599538581406912348194,1304299985580673130823710,33653553060703567913943073,51963396216000637856383010,1623856131750028258574366,18551719108631565919322145,35487936381797975963205666,1108998011931186882936862,37605211826163101437263905,68061338635838268056272930,2126916832369950171594782,58306082268412821635098,961232066174137663510,8388640,27808465163275373530578978,869014536352355430957086,4303355936,51963396216000633565610018,1623856131750023967801374,52244616272372851277850,921632851799517954070,1143459903447463100438,12582944,35895667880016845406732322,1121739621250526431150110,46695015618251547738138,64849648802416386113562,1362944405620381450262,1777832430663324663830,131104,23798456696505261772374050,743701771765789430513694].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 23 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [22724463198317773455386,28622520530506816290842,744359893449750741014,974251851965331013654,22191858592107331602,27951680205573193746,34346682356104036370,262176,32136114251560757403844642,1004253570361273669124126,31176059262886293536794,36718662144796731375642,134479904,60061046131659783654342690,1876907691614368369475614,57797284216481515831322,72401928335887511584794,1549728878920554774550,30445370373912657938,35858068500778319890,51650137337347964946,726913958447284238,821062650124828686,4128,24095568567861127808028706,752986517745660244004894,21298721320134025460846625,35895667880016849689120802,1121739621250530713538590,35716562076788255100954,20852364549966321061728289,46734065318929132897177634,1460439541216535533064222,43614220979851937976346,58434027502890997780506,960053316419835662358,4198432,35895667880016845398347810,1121739621250526422765598,46695015618251539353626,64849648802416377729050,1362944405620373065750,1777832430663316279318,34879455153113534482,43017691663307902994,678239335694340110,925203692410638350,1067495491098775566,1166299313321021454,8224,31044684383137144636448802,970146386973035769896990,29492251257584306102298,48002338892027749474330,943410292450912116758,1133836464419682394134,28801026618734682130,46877284074245857298,57064479983296061458,139296].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 23 2 mainScale initialVector) = true := by decide +kernel
def a120 : List ResidueTerminal := [58043358928135908799684642,1813854966504247150125086,52211320386679528890394,79666250081243209277466,1792943588433417347094,2262560260496480673814,50987617565116866578,77799072344964210706,98191489411194167314,1453275343803916302,1750921473079779342,1935388387293274126,21194979240456202,24839016198455306,28912615387844618,30646289884405770,33359234096853002,160,4398046511264,23845113729542843441086625,4535485464736,4294967456,35487936381797980119761058,1108998011931191039492254,29492251257588601061530,134217888,4398180728992,45392180612187235763093665,95515722646438295107535010,44104234269793310474394,53300356970892987728026,268435616,4398314946720,54783613450581636135518369,133891362134653834159456418,60153495660674349531290,71705050235042764161178,23677581813291871411110049,35487936381797975828988066,1108998011931186748719262,4299161760,68061338635838267922055330,2126916832369950037377182,58306082268412687417498,1378257320931040952470,1879796739396203446422,28801026618738868370,42592012675644915858,726913958447022222,34222331532089480081309857,60061046131659783520125090,1876907691614368235258014,57797284216481381613722,72401928335887377367194,134480032,116267732548877584364208290,3633366642152424641659038,108068898036492821332122,141786427279214242955418,2918165735289244614806].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha120 : a120.all (checkResidueTerminal 23 2 mainScale initialVector) = true := by decide +kernel
def a180 : List ResidueTerminal := [56442660367657861266,70705008140515278994,96684272886130933906,1294752291026763918,1590151724097077390,4256,46734065318929132762960034,1460439541216535398846622,43614220979851803758746,58434027502890863562906,1454355165325350146198,1865598203850704031894,42592012675636531346,57064479983291863186,76950844490939109522,1067495491098513550,1688944381962489998,2085556071594070158,2315736601130963086,28790597303804042,33359234096836746,47351967799066762,52779511936340106,56064413037912202,65173627237331082,288,30288436771478465092256033,137438953760,70982891382246155430658338,30759426117567976046874,36590716910318550778138,134218016,63562637924500279627088161,70328724210153554532368673,133891362134653834025238818,60153495660674215313690,71705050235042629943578,268435744,104257092535267832660754722,3258034141727120030695710,82357190321164886475034,106065441095986200969498,30038502067937476882,35733121982732960018,55557263458232697106,951417824184762638,1513407108320854286,1763833136489562382,2203161440343818510,29298502088003850,34601942883901706,50439587243503882,61222046131962122,68614554594464010,74211679442723082,94418235240378634,416,33488654619976365529629089,137438953888,84859249968830785360232866].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha180 : a180.all (checkResidueTerminal 23 2 mainScale initialVector) = true := by decide +kernel
def a240 : List ResidueTerminal := [34656187872849585766810,52889740633439752683930,134218144,95515722646438157668581794,2984866332701192557167006,68424187164524273467802,99004695435393646985626,268435872,133891362134653696720503202,4184105066707928282562974,102590361747428325982618,141767969425125424497050,33843933469579674002,51650137337343508882,65583019828661191058,1065087056759357838,1789958659758096782,2104414669141049742,2721881537166967182,43524490035073418,52779511936328074,62603842099884426,83734997732573578,95187245289460106,104442267190714762,122881619601944970,821284121874950,915578190250630,964054021657350,1032834883715974,1081310715122694,1138964173165702,1180150809421062,1576237101360518,1770419041842694,1864713110218374,1913188941625094,2001434931296134,2095728999671814,2144204831078534].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha240 : a240.all (checkResidueTerminal 23 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60 ++ a120 ++ a180 ++ a240
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 23 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60,ha120,ha180,ha240]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 23 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 23,
      hHat (residueBoxValue 23 v / 23) ≤ ((residueBoxValue 23 v / 23).divisors.card : ℚ) →
      hHat (residueBoxValue 23 v) < ((residueBoxValue 23 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP23

namespace ResidueP29
def initialVector (r : ℕ) := (0x1c82daea870e0704ad0509372fdbdf06d369432d05688fcece047affdcb103d5d11bb6035ea707b10306f7af3402c62998be0296e9365e0275d6477d0260d10d3d025698f504025698f5040260d10d3d0275d6477d0296e9365e02c62998be0306f7af34035ea707b103d5d11bb6047affdcb105688fcece06d369432d09372fdbdf0e0704ad051c82daea870000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [36,140737488355364,4398046511140,963138760210983192086183974,137438953508,975019239148490896542007334,26609817206669625088016418,4294967332,828736277051903718115508262,33113299588846971856617506,705869247669803226759198,21426431652950024650778,134217764,884443693988137369249775654,28495619434971211782684706,705869247669799066009630,28042742647275743346714,36675239410944744357914,673473899853888094230,4194340,874795914976693783843831846,28417525760787573727297570,831556787708421493227550,24910138862370524495898,30747521582170481098778,917606096354926395414,1066428392459313610774,22581235772085501970,24326307482792099858,131108,140737488486436,30098086256593087313870882,952167225730948007067678,25291024079953116397594,42688199876343092084762,843471235263955599382,1344222522931039830038,26070949881574457362,30026876545088487442,47833370316970786834,734004272139862030,814717183799459854,883806401074823182,4132,963138760210978794039676966,4398046515236,1829632755207888977558245414,831556787708421489037342,32337206629733366763546,36619530524844194009114,869617292327002312726,1051428718077135556630,27101064453876092946,35732678953366720530,41085766028822056978,896992869871652878,1055126511759396878,1293689625856315406,1445284369542942734,22942430751105034].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 29 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [30839163427106826,33361441916469258,34923105740410890,38661796415299594,40223460239241226,164,981088459202069640194818214,33991735180525068307398818,952167225730948006936734,31954088718000885596314,36784193954392561418394,903213206216363737238,1054153994853603606678,30399155730701615250,37082505587300761746,41083585663441305746,913709829749604494,1097376730487980174,1319869046556328078,1435606477405945998,31657270323974282,34923105740398730,51106311123382410,58816496577167498,63422843886653578,73717755344478346,78324102653964426,292,1193714724041696403213254950,39604853813753325132185890,1133504155727904158777630,38628145263814046122266,45245203931964983214362,1186640178793490153750,1414442929684308033814,48450972392550826258,55699246341205000466,64965409370907083026,1111733470150918414,1736556511184027918,2026124105862217998,2228060710725222670,36884894421094666,42205860727628042,66825676787560714,75920888513839370,82231407415808266,101085617389592842,110180829115871498,927708609945990,977032829153798,1131668261331590,1210489464124166,1253771535139718,1348917894063110,1397719888561286,1457523139003654,1506325133501830,1564000085640710,1605135391835782].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 29 2 mainScale initialVector) = true := by decide +kernel
def a120 : List ResidueTerminal := [2106708897904390,2353481794029446,2473562976049158,2532844001781894].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha120 : a120.all (checkResidueTerminal 29 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60 ++ a120
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 29 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60,ha120]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 29 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 29,
      hHat (residueBoxValue 29 v / 29) ≤ ((residueBoxValue 29 v / 29).divisors.card : ℚ) →
      hHat (residueBoxValue 29 v) < ((residueBoxValue 29 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP29

namespace ResidueP31
def initialVector (r : ℕ) := (0x1e82a1b6c30f06681ced09e0aea14007517f124005cc1a711a04cc4eb486041983939503977e5e1c0336a4124202edae5e3002b6d09511028e4bb2280271ac5a35025f5e9be1025670814c025670814c025f5e9be10271ac5a35028e4bb22802b6d0951102edae5e300336a4124203977e5e1c041983939504cc4eb48605cc1a711a07517f124009e0aea1400f06681ced1e82a1b6c30000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [40,4503599627370536,140737488355368,34938024810484763942566494250,4398046511144,33286116036011852459654774826,900128624636089186255896614,137438953512,35767497148397019170162606122,870411862027834088746909734,25777440936764746470785058,4294967336,33286116036011848065903231018,900128624636084792504352806,4402341478440,65590664381214068623867379754,1662671627408738638381449254,805545029273898327212062,21120927418336713637914,134217768,35767497148397019032857870378,870411862027833951442173990,25777440936764609166049314,137573171240,67621469218288339512826265642,1701897145155228082636849190,48882599809070667017486370,25173282164809322725402,41974221070464349896730,795092760484175151126,4194344,32191087946200376067038904362,1002072883523359386653163558,31479827677747352006819874,965653763704274668224542,30742019216550152634394,35564627276639747702810,943021253617459920918,1179252223428280713238,21803696992571883538,30021503141170642962,131112,33585948675595584224813514794,903819348701534109778968614,32573555507036405635350562,856463901541895696941086,31810112799840240009242,39083561146195204243482,836390528849507647510,1085550350772574748694,27511916649108340754,34614893549845610514,44964363237733826578,740493280399327246,393256,66322793108696034490576142378,1800165771570929737857892390,57231193637356216271634466,1671003035194769726111774,55889837536480680345626].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 31 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [65985897650799451176986,1631838901557392703510,2084467022646554787862,51793677257361719314,61722954981781667858,82137261428158365714,1394552108636176398,4136,37268832809853658209636585514,972211034318607468569038886,29462166398350307310440482,1097989706092259850588190,28771646873388971986970,39242990643934270591002,1072255572355722514454,1455693896100387754006,29353226400547475474,34168472815148208146,42240138987024945170,959479723518464014,1109956173974736910,1732137273509941262,2069435897493327886,24545398065078282,28665260156792842,30313826384232458,33367649233555466,35689504880222218,41250135729532938,168,4503599627370664,1091813275327644475158692006,32505972691417820372664482,1091537388561920746848414,31744113956462715207834,38975356877733648924826,1065954481017500729494,1220041975640268734614,29980286905728630930,34731081324843499666,52282813570250440850,977479755983093902,1109956173974732942,1930247326052778126,2087435929957957774,33895805981823114,37080682490110090,43222532443222154,46969249503920266,51881393375957130,70373136431734922,77269387081445514,296,48767901809030963873567473961,1727184728692309501535060262,38699775436430883355099426,1320410113078319890039070,37792749449639534526746,47856276499370549969178,1289463001053046767894].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 31 2 mainScale initialVector) = true := by decide +kernel
def a120 : List ResidueTerminal := [1452827424421547344150,39893111677330129170,46496328729883574546,69872468406829056274,1172819191422648590,1374035636297924878,2316664723158204686,2546854827720704270,39454479505690890,45902933658575114,64457334342562058,74157853254107402,80606307406991626,91833241330802954,101493848564986122,992998389236102,1034122836673030,1570865359729286,1835188414874374,1963934105240454,2027121225909254,2068245673346182,2604988196402438,2869311251547526,2998056941913606,3061244062582406,3102368510019334,3639111033075590,3903434088220678,4032179778586758].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha120 : a120.all (checkResidueTerminal 31 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60 ++ a120
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 31 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60,ha120]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 31 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 31,
      hHat (residueBoxValue 31 v / 31) ≤ ((residueBoxValue 31 v / 31).divisors.card : ℚ) →
      hHat (residueBoxValue 31 v) < ((residueBoxValue 31 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP31

namespace ResidueP37
def initialVector (r : ℕ) := (0x248220b0dd12050e511f0bde21495308cd5e759906f932fd3205c3c9ca7904e985a58a04489fee8e03ce5dc4ca036f8bf694032514c60202ea4b2ce302bc0030990297fd5b97027cb556120269132fd9025c5bfc8102561c0d9602561c0d96025c5bfc810269132fd9027cb556120297fd5b9702bc00309902ea4b2ce3032514c602036f8bf69403ce5dc4ca04489fee8e04e985a58a05c3c9ca7906f932fd3208cd5e75990bde21495312050e511f248220b0dd0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [44,144115188075855916,25249026087050781791707201578,789032065220336930990850086,769398093145909893112770068525,1251964779860560732140743950382,37894706594514726266221887530,1184209581078589456426991654,741273441076567443767326,23164795033642732617754,25843909378678529720346,736837496837714739222,794849707249807392790,23877296544712491026,29276398489954156562,32108086424011538450,131116,1072724343268834389381068488750,36911120502334107244745064490,1153472515697940851398410278,39252143815906531209248802,947466417073497003130910,29608325533546781474842,42453671908275550027802,1115122879392152420374,1216683768457015197718,38284886189648510994,42997595141287575570,51272595497432514578,916269030212632590,1041891254331637774,1119059359683837966,4140,1251964779860560727742697443374,35865073125400896894824091690,1120783535168778027963256870,43618378611455069356298274,1305831317426016647909406,40807228669563020251162,44086497359710415491098,1112764373250596671510,1266756408437049921558,32108086424003153938,54834198944944230418,59646450044520894482,1041891254331379726,1752082270610788366,1924428614573887502,2156409068867555342,29375924855382026,33829598631833610,35972252749807626,37906396466139146,40671716714242058,42442108877697034,172,1251964779860560727742697439406,37894706594514721868175376554,1184209581078585058380480678,4398046511276].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 37 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [2370610383101330295498217619630,70038184802245801357376225450,2188693275070185553025564838,1298774226243969865482398,40586694570124058296474,45017398973650087968922,1112791886630706217110,1216683768457015066774,36842727510439362706,47007167831680745618,51334027600749133970,1169805044409827470,1433223595961876622,1620738419003359374,1741329313569439886,40622780668973194,44080691667804298,51169929765204106,54627840764035210,59623115052044426,63848564045275274,67399090343276682,300,1533305192512314742299391164718,47659365235115531265390936362,1489355163597360352043467046,72653244273448775074185506,1573937462199226480984350,49185545693725827531034,55862985781656284037402,1494084573928246739222,1688590469644257591574,43897426529560297746,55742370761083453714,62263308346953040146,1370899796331725070,1691030208427327758,1937243327112282382,2705571748157849870,47219108563390730,71229371721064714,81173434218983690,87541537330184458,94847937641599242,101216040752800010,109417862831173898,1189477609517446,1231882677109254,1354560630350470,1415002621485830,1462620349064070,1665312583410694,1766727979431046,1818012888802566,1874787698144646,1926072607516166,2006832979183238,2058117888554758,2106221573228422,2164198815082502].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 37 2 mainScale initialVector) = true := by decide +kernel
def a120 : List ResidueTerminal := [2205300592609414].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha120 : a120.all (checkResidueTerminal 37 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60 ++ a120
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 37 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60,ha120]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 37 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 37,
      hHat (residueBoxValue 37 v / 37) ≤ ((residueBoxValue 37 v / 37).divisors.card : ℚ) →
      hHat (residueBoxValue 37 v) < ((residueBoxValue 37 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP37

namespace ResidueP41
def initialVector (r : ℕ) := (0x2881e2903e14046bd5ec0d32488dcf09cb7bf65007c33dbd00066aa4ba060576bf6f4a04c21a3f5a0437ec4cd003cbc329710375b9c2dd0330940b5a02f8ba632502cba4f32902a782cc8f028b02ba7b02753002d802655b7474025b0c69040255f726190255f72619025b0c690402655b747402753002d8028b02ba7b02a782cc8f02cba4f32902f8ba63250330940b5a0375b9c2dd03cbc329710437ec4cd004c21a3f5a0576bf6f4a066aa4ba0607c33dbd0009cb7bf6500d32488dcf14046bd5ec2881e2903e0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [48,4611686018427387952,28080558768080867171228912189489,59963380735389883562132483604530,27047208655309116169915465770,832715333279359925334573094,26281417092142409961177122,825415303201572148740126,25665446379045322227738,30247712527358091067418,811052222368809222166,1180305687251383222294,27049809386296836114,31524678671758524434,34674378688925007890,869555450834714638,955271796092043278,1275965340081586190,1361681685338914830,4144,42268796512504414972727382773810,1320899891015762967897730715694,40020251053941463120145813546,1193657606135119559994118182,46357860810956720824127522,1221321138120772189949982,45271348448199922683930,51420460132937582514202,1220307142810705858582,1629875135414785806358,40200467944833028114,46514108090065883154,51129753785547624466,1155097343209639950,1299336271193444366,1775526115650441230,1906235212179181582,32607317987565578,34181036523663370,56984654825668618,64413578616524810,66788354511233034,68362073047330826,176,47586150197771152483577092898994,1487067193680348515111784153262,42366180531236672631038017706,1367212340225646872695406758,45985550386845485941915810,1292913224219869159882910,44907764049653794865306,49217645625640763785370,1229269610264526848150,2019586524633341362326,40427751023644246162,47090834590249517202,51852022388375945362,1298536233919709326,1430063381624389774,2176636726137979022].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 41 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [2438801587507298446,45113474732134538,48837037474062474,52083614738952330,86155954503434378,97197089471090826,100920652213018762,104167229477908618,1237073621655814,1320780990071174,1365518101836294,1481506666070662,1565214034486022,1618441610539910,1685220610819078,1726312481936518,2438925553874182,2791073099576710,2963386103592454,3047093472007814,3091830583772934,3207819148007302,3291526516422662,3344754092476550].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 41 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 41 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 41 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 41,
      hHat (residueBoxValue 41 v / 41) ≤ ((residueBoxValue 41 v / 41).divisors.card : ℚ) →
      hHat (residueBoxValue 41 v) < ((residueBoxValue 41 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP41

namespace ResidueP43
def initialVector (r : ℕ) := (0x2a81c86f231504285bba0ddc76d5520a4ab68c6c082884cf1e06be6ee94505bdd9da0604ff7c5286046d87779d03faea7dba039f5a3af403555513430319118a6102e7e2351802bfd84aad029f8980a90285eabbfa02723788990263e1ca01025a86d86a0255e870440255e87044025a86d86a0263e1ca0102723788990285eabbfa029f8980a902bfd84aad02e7e235180319118a610355551343039f5a3af403faea7dba046d87779d04ff7c528605bdd9da0606be6ee945082884cf1e0a4ab68c6c0ddc76d5521504285bba2a81c86f230000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [52,147573952589676412980,31216431297879086144268191924274,907960566223010083763981910062,921080200222446596978724982226997,1706324103870077919932534700900406,46378823084268715734829602177074,1296233896569646263830929473582,875385289156913945510936614,28370353605879615321014306,957039346374819906060318,27441143425000418574362,35102575982601618587674,935616099247285251967458826256437,1598518444149281973143685004525622,39254611351790127324580519346226,1273402931295652745268636418094,43323772998857263794310086698,1197248806075641544717631526,38061981485282804128284706,1195905484225329206657054,41698579513932779618330,46141011321262490779674,1040788970696276443158,28391178873679642642,31700989043401555986,56204585853347954706,912703844427890702,958156207691137038,1142171393958739982,1187623757221986318,4148,1706324103870077915428935073534006,46378823084268711231229974810674,1296233896569641760231302107182,62999333667557370450818371626,1550012881565997463360245798,38505373333435297979961378,1270804375804586917629982,41177810719786055766042,64258998258545343860762,1291149049963273523222,1490032037873879879702,42181293869606375442,47412637610136309778,74941932070183637010,1211933494381514766,1347421654917320718,1566705596164870158,1879486106140413966,34225106043805706,35860923429433354,40294533165105162,41930350550732810,53673396235427850,57469863094546442,180,1923407153005350462269919852495029,46649804946448966210811301200050,1420382110736589113983550619822].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 43 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [52072879146425717633939669162,1542357498614567888901636262,44773562659775462626033826,1429207640662713500172446,41236274400521466413210,52978641960151589847194,1453844055640076451990,1569056192015517089942,42427750437535875218,47412637610136305810,84031272413130915986,1362998619711602830,1510496286326128782,1785933534318690446,2078033553312448654,47360007689736330,51229730280841354,56481840456806538,61579046969819274,64870794363818122,87457838948180106,99057461088120970,1298568152649990,1386493735924102,1432641415381510,1496368591323782,1537456513680134,2285246943671174,2654968562111494,2836024666330246,2923950249604358,2970097929061766,3033825105004038,3074913027360390,3822703457351430,4192425075791750,4373481180010502,4461406763284614].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 43 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 43 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 43 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 43,
      hHat (residueBoxValue 43 v / 43) ≤ ((residueBoxValue 43 v / 43).divisors.card : ℚ) →
      hHat (residueBoxValue 43 v) < ((residueBoxValue 43 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP43

namespace ResidueP47
def initialVector (r : ℕ) := (0x2d0590b239158b60b61a0dbc1f080c09d7d05f5f0784e04e5505facbf7c104e3a83ab404148348490375853da302f863a22002940a5833024270274201ff6bbaa401c808ddf0019a22224e017421086b0154d4d517013b574bc00126fa3a0701173ac914010bb8bbb90104306871010076b9a8010076b9a80104306871010bb8bbb901173ac9140126fa3a07013b574bc00154d4d517017421086b019a22224e01c808ddf001ff6bbaa4024270274202940a583302f863a2200375853da3041483484904e3a83ab405facbf7c10784e04e5509d7d05f5f0dbc1f080c158b60b61a2d0590b2390000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [56,4722366482869645213752,1034431567896341464909964000624694,30418549775010651065321720381490,30164238525235576270169747237109817,45990207830596552552904401495261242,1500887914508063186953416816459830,43136261492180731426390568599602,29103646418821399880369438762,29870992241783242635456185903349817,52240565196526182537645484759056442,1517233402584860765039514502561846,44765302822978708386451548012594,1708965466830337700961684815918,43560799498005040055573282858,31758956858327650044739618,899138993595032591663134,27755400103398704414746,31741733146418552504346,878065423432649015318,945255391086939996182,28771746941377708050,41191273595748220946,42218172305251500050,946490670988787726,967247863560273934,1108082345183150094,1243533465740640270,4152,45990207830596552408789213419409466,1500887914508063042838228740608054,43136261492180587311202492747826,2084333624368724317053074280494,40157335240437581871348453418,1668911588701501523656445990,41029563309259007908122658,1320958929768540280983582,38297019234120923877402,43681184638089927069722,1289998954852090122262,1399481732741612965910,37292203523138654226,53158778012090503186,58520112579429273618,1222776273168896014,1549700185700175886,2099068448784388110,2266610154013724686,35024298386137098,35842618787508234,37236487904444426,39183768015097866,45692599420870666,53424631745376266,184,52240565196526182537504747270701242,1517233402584860764898777014206646,44765302822978708245714059657394,1708965466830337560224196460718,43560799498004899318084927658].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 47 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [140737488355512,102483188687155625326782785811120314,2850559946924032270354943456575670,80584588763506761352658680807602,2912733664599236103856638132398,74951502481566923673409945770,46577192657947297432207522,1325300609490590902517918,41542815683369540518042,47734616105792330268826,1294238876455655178390,1412392756320059523222,42218172305243111570,68350813510335201426,72196193547410473106,1388108511505940622,1653842725658951822,1736912881771217038,1879168390569394318,48571719924846730,51212442227056778,55113506643390602,58868760585846922,61509482888056970,85316434308784266,93620628501065866,1344204982395142,1415983356948870,1441555869491718,1575240267244166,1748400563720966,1820178938274694,1845751450817542,1883416628126854,1908989140669702,1965939200071046,1991511712613894,2083176097990278,2135429645420294,2154618159531910,2240631383640070,2307280128104582].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 47 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 47 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 47 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 47,
      hHat (residueBoxValue 47 v / 47) ≤ ((residueBoxValue 47 v / 47).divisors.card : ℚ) →
      hHat (residueBoxValue 47 v) < ((residueBoxValue 47 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP47

namespace ResidueP53
def initialVector (r : ℕ) := (0x3304ec4ec9188a0a0a3e0fba06d3c80b54e5e0b208b444449206f603a1ae05b93e036c04cd82d83e0417eb5077038855bb270314808e2c02b597ef820266e46e7702250a50e201ed96022a01beb3e47e019701acb801756f574301592a01d301418d3052012e1861b1011e679a4001122e01ae010932060c01034a9b4601005d5b3d01005d5b3d01034a9b46010932060c01122e01ae011e679a40012e1861b101418d305201592a01d301756f5743019701acb801beb3e47e01ed96022a02250a50e20266e46e7702b597ef820314808e2c038855bb270417eb507704cd82d83e05b93e036c06f603a1ae08b44444920b54e5e0b20fba06d3c8188a0a0a3e3304ec4ec90000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [60,1204202133154165240790921133961510974,35406135281158322868523014465519674,1089745074550213993085497063243830,34576303985506174676292006314034,1064204174365443352622555725870,33485855534726415834792591402,1007571879400391627660853286,32135617434856801701986338,993757803530096138518558,36805453452478039195674,38223298588205788430362,997956262073708052502,1065829866149314035734,32710016354115125266,39242257839580774418,40353714636041748498,1075881082093699086,1097139144800600078,1125779684014293006,1173901765536907278,4156,1744158343938019145018827557830660158,50102417275250260482206815517413434,1440966150202994192878076143079478,48928141870361582502155093282866,1407193506057611516482496237614,43997654582255878774320009258,1345521755945852663192621094,48009966701454966514520098,1754358816839474396270622,47688156621562749915162,53856216058377917173786,1311232286162849632278,1435394516229986193430,42456080463935049746,50550155659756703762,60039795169894076434,1393920547708080142,1757981918399565838,1949515270641291278,2043636454261264398,39878998541475850,47275506641416202,56128832914079754,58433231597228042,59328248447655946,64928220072931338,188,1770132693208230843376183343201648830,52148226804866763041875628537151674,1638223390608587786489702142443702,50926002739127698283081668493490,1599827529891199010243849748654,52797234462792462822591692970,1592939916087814301134356646,47652721000352333361578146,1743459365523621698076830,54125909271288280514714,56134891097067062558874].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 53 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [1573480202638878310550,1718624555923706740886,48092239934290657426,57393094312893350034,67042772813883637906,1581577203106316430,1883129656262262926,1959873626409140366,2018895414870671502,55307640828989578,58433231597215882,87718257061671050,97141771222794378,100075980496064650,115071877276262538,124495391437385866,1528586437366022,1613077797630342,1643774973792774,1672950121673350,1718720257139462,1825826353415046,1910317713679366,1941014889841798,2091491163677958,2290839353542022,2375330713806342,2406027889968774,2447078166955782,2531569527220102,2562266703382534,2584329983256710].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 53 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 53 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 53 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 53,
      hHat (residueBoxValue 53 v / 53) ≤ ((residueBoxValue 53 v / 53).divisors.card : ℚ) →
      hHat (residueBoxValue 53 v) < ((residueBoxValue 53 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP53

namespace ResidueP59
def initialVector (r : ℕ) := (0x3a813dbc1b1d02cbc11b132f553f1c0e46dafea00b562adc9709618a74bb07fd18acfb06f2e617960624fd1a2f05816532a904fcb019a3048f4057a10433d1c32603e6a2efef03a4f477e9036cb88e09033c5efc940312b27c1302eec10a2502cfcb5c5402b5391f15029e906c04028b6f915a027b886f79026e9d09af02647cf34d025d036a49025815f7510255a373f70255a373f7025815f751025d036a4902647cf34d026e9d09af027b886f79028b6f915a029e906c0402b5391f1502cfcb5c5402eec10a250312b27c13033c5efc94036cb88e0903a4f477e903e6a2efef0433d1c326048f4057a104fcb019a305816532a90624fd1a2f06f2e6179607fd18acfb09618a74bb0b562adc970e46dafea0132f553f1c1d02cbc11b3a813dbc1b0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [64,45117897579365114527850360445027221570,1450549953158151066674320122958577726,41208605814088407081695810475262010,1248947870031928206887354376388662,41486193093240980246940641919026,1216894688207051925326118518830,40434699312752378987030380444611772481,67429319854776431852051438037477883970,2167426951764045833820909405934190654,61737852503591035849992047194800186,1911877945047554087800856945623094,62044705001127802110767741796402,2159853783217234270817123041326,1191089506179741103064875046,37136678717256223307071522,1256026816619469678313502,38162231759673814417434,41117698768320566657050,1171219020480077889558,1525117859562988240918,38330896503279714322,41504572586831380498,45604011484605579282,1258151528410251278,1340289539142582286,1445874918167543822,1528012928899874830,43735437066244106,47194475756003338,48777320331489290,51143072175636490,54496714838265866,56452463739166730,64058240748908554,192,67429319854776431852046934437850513602,2167426951764045833816405806306820286,61737852503591035845488447567429818,1911877945047554083297257318252726,62044705001127797607168114426034,2159853783217229767217495670958,91827386015117003232536166570,1823308892295412143037087910,65913506567908623267135650,1877713996573122232320158,57101257454020869488794,61676606383368276279450,1754695304714205003926,2281643398975474106518,57303283586826240146,62097792515671326866,68606815715024961682,1879943207844970638,2034444971024842894,2248628630211395726,2383189209462079630,65348178162618506,70537182302838922,78249554375225482].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 59 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [81775730173165706,88468969522745482,91814990492622986,103763942442692746,1790753457922310,1912998452445574,1973246255124998,2018180032938630,2214257882387206,2311110790210438,2360574683194374,2416292370703494,2656172436153606,2778417430676870,2838665233356294,2906573748344454,3079676860618502,3176529768441734,3225993661425670,3330078172809350].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 59 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 59 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 59 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 59,
      hHat (residueBoxValue 59 v / 59) ≤ ((residueBoxValue 59 v / 59).divisors.card : ℚ) →
      hHat (residueBoxValue 59 v) < ((residueBoxValue 59 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP59

namespace ResidueP61
def initialVector (r : ℕ) := (0x3c81320bde1e02af2fc013d9cd366a0ec68cd0300bbc221fef09b64a0d3508457b0ef30731f15be6065cb2ffbb05b32b1731052987aa7704b7e89e2b0458db70db04087d64f903c3f6697f038925ef0703566d2061032a8b07be030484136a02e390f38402c7126aa702ae88741902998bc91e0287c90a620278fd26c7026cf29f1602637f7c29025c83c6b50257e8691d02559e69e902559e69e90257e8691d025c83c6b502637f7c29026cf29f160278fd26c70287c90a6202998bc91e02ae88741902c7126aa702e390f384030484136a032a8b07be03566d2061038925ef0703c3f6697f04087d64f90458db70db04b7e89e2b052987aa7705b32b1731065cb2ffbb0731f15be608457b0ef309b64a0d350bbc221fef0ec68cd03013d9cd366a1e02af2fc03c81320bde0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [68,154742504910672534362390596,44994207480386348869647096336995057730,1346918531223071964888475433107980350,41436003890482444434376865039253562,1629802301725183922576453539987510,39953229311449424043742622384178,1336440245421941246453982708803685056581,3261484705816200508957196700594154242118,67289495338344616386975946138114326594,2020589197966699023764596175967092798,62464254259454820337987447469113402,2435471393630198331445722533068854,66305375438238471335774420729906,39169843169959080541399547946,1309503786044263655484162086,38710049532882225803034658,1205946432033159200636958,38281727120848698998810,40662486558927877046298,1211340429124582768662,268435524,4016912265298800728853834710851348594758,95006842393069274276566962450447990850,2858741318394394301434041193210052670,95812387923378944153560872956985402,3412201585604203161900600424136758,95546074205519076677532856090674,3741041072922573172351459917870,84225673266302905898198106154,2765063033237508331826839590,85540233360044104756494370,2788507493776820872937502,81250315088095810158618,87395127295340772851738,39646710165244215314,43041524336434348050,47809666975103189010,1301352322852585486,1386351338581131278,1703494952484732942,1788493968213278734,45236101024059402,48817648473350154,50443971780816906,51788670077779978,85849771177955338,97024771101843466,100606318551134218,196,3261484705816200508957052585406078386374,67289495338344616386831830950038470850,2020589197966699023620480987891237054,62464254259454820193872259393257658,2435471393630198187330534457213110,66305375438238327220586344874162,3037494333289750394371387162798,69763698141637321892376346794,1958382063846354616888328358,58266767375103123513147554].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 61 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [1817949065573479170965662,57428599062822599524506,61203274612951343956122,1814406094904123981974,3484116003776637173910,59271537679675687058,67294651007207735442,74387754034621579410,1944653012937080974,2082190047616172174,2614747098352320654,2745329953171570830,67597910425604234,72961860972585098,78962948565119114,82152935604764810,133108438194868362,149750846030373002,155114796577353866,1852294316220678,1978871662199174,2041072971395590,2086182715507334,2431517072827142,2602373570065286,2685380421362694,2729895889224838,2806370853057798,2849042056828294,2960965414618630,3016665511421574,3068276467926790,3214910335690630,3297917186988038,3342432654850182].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 61 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 61 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 61 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 61,
      hHat (residueBoxValue 61 v / 61) ≤ ((residueBoxValue 61 v / 61).divisors.card : ℚ) →
      hHat (residueBoxValue 61 v) < ((residueBoxValue 61 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP61

namespace ResidueP67
def initialVector (r : ℕ) := (0x428113953d210265625915d94b0f9c1045c5184b0cee3a87e40ab4ce4fa0091efdc55a07ef883d76070466f25b064930289b05b0e72dc00532e4585a04c92a93f2046f73b17f04229e362403e051fcdc03a6c51bbb0374947c3e0348a8ed5c032224492b03005403cc02e2a7652002c8a859f202b1f6102f029e40e823028d4758d9027ed390220272b999a80268d5f3ed02610c7990025b478a6e0257776f20025591e871025591e8710257776f20025b478a6e02610c79900268d5f3ed0272b999a8027ed39022028d4758d9029e40e82302b1f6102f02c8a859f202e2a7652003005403cc032224492b0348a8ed5c0374947c3e03a6c51bbb03e051fcdc04229e3624046f73b17f04c92a93f20532e4585a05b0e72dc0064930289b070466f25b07ef883d76091efdc55a0ab4ce4fa00cee3a87e41045c5184b15d94b0f9c2102656259428113953d0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [72,52546728490766643984944023873622779101258,1583161110448797719332502861646888173638,47147427340226595980547233859646783554,1511791150380665178373170783160631358,46042409511940035137253158066061370,1418949177082347592728576377487414,43679259085710931447688544124978,1412044144281240710277048041518,42655526450889581491883343914,1340225297324860414474846246,45712667615350282694688802,1563608480827826012946462,42082194813526889988122,43473262529795762159642,1424281929667378675734,1529262857609013100566,43594997039175303186,45586894165173600274,50161497967205285906,1430969884606595086,1478134784646709262,1618879666205360142,1854029673118826510,49738320979300362,53688651051704330,55312968126574602,60969833436692490,64920163509096458,66954460652134410,70904790724538378,200,78549852193072569114050093606157158449354,2367631289045941000931157081112010817734,70712980851734185249906459979481612482,2262446194351723564836163132833398974,69055645363021665283111777323712698,2154005308556623027886876440658102,70363304966117798413275255275698,2273862238947982895821610811566,68714165005974412512964116650,2392783978612833826394603686,68346611171181495712743586,2337038269901654026354846,67766375510334458822810,77353371319800803885210,2129098009903613608086,2411095987264528842902,65180407687360282770,68530769380023206034,75339879768947425426,2138850188297633934,2270017016427708558,2482801716081590414,2840440239532015758,74348034290618506,80243576400126090,84342539779190922,92024651851382922,97920193960890506].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 67 2 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [102040045013721226,107935587123228810,2036930669580550,2176536498499974,2244728227836422,2285923254743686,2670291437155078,2858638184608646,2950096384594950,2997510156158086,3055397981213958,3102811752777094,3221116307621382,3281904183780998,3326417904240390,3550838412068742,3661420977616902,3716543738357894].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 67 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 67 2 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 67 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 67,
      hHat (residueBoxValue 67 v / 67) ≤ ((residueBoxValue 67 v / 67).divisors.card : ℚ) →
      hHat (residueBoxValue 67 v) < ((residueBoxValue 67 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP67

namespace ResidueP71
def initialVector (r : ℕ) := (0x4503a83a9c21876b982915b5f5f6360fcf4898fa0c46980ce509ecf6cf89084092494307008208630608b783a0054391350204a34c0696041ebc060203af887d3b035129b4a503004e054102ba7904cd027dc4e1c00248b89f22021a2b87fc01f131318501cd0b375901ad1edf830190ed735501780e867a01622ba1dd014efceff0013e46ae6b012fd72d7d012385418801192f09bb0110b8fb74010a0d20f101051a8a7b0101d4dc2201003403b001003403b00101d4dc2201051a8a7b010a0d20f10110b8fb7401192f09bb0123854188012fd72d7d013e46ae6b014efceff001622ba1dd01780e867a0190ed735501ad1edf8301cd0b375901f1313185021a2b87fc0248b89f22027dc4e1c002ba7904cd03004e0541035129b4a503af887d3b041ebc060204a34c069605439135020608b783a00700820863084092494309ecf6cf890c46980ce50fcf4898fa15b5f5f63621876b98294503a83a9c0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [76,1847302857164469648037426859423860934049870,52584867169018890370336204004264656240714,1678866569986256307928507807127811653702,56375209264052418458173427106441068610,1884285984814719887348052294805487678,45563159647570678325218283356160058,1426316498044570432664083126812726,44735648870518628803450421379122,1421010471094360956060387246126,43755323729055607472636559402,1365223659378620263777173542,43530684306293616199860258,1350702050117969015472158,43476564146193570988058,45652203489140433485850,1358642629568549093398,1426631359035638546454,44541115019149967378,47575566623010979858,49196667043965829138,1464391235300098062,1524145763066839054,1569024771575119886,1593947300563517454,51073673958002698,54470542239211530,55842398120325130,59239266401533962,61501837892014090,64898706173222922,65635352655065098,204,2729989211526162721431937904076338306744526,77660974501537649486357734005821486923978,2479573140672508208328613971910742507718,83312659043156821332761776857798410434,2786803268347089436112130144257179838,75183786801630441801344604098789562,2196169658134488493851748207689910,79393723889513657070295638343858,2171696305097226889301688582318,66457387201203214942245748906,2422904171432911897897205926,64461638790390026820649122,2003071285218949990449310,64258068549304313708698,67206137713591022780570,2008064642165759803542,2100191803549719462038,65781404118678503570,69935432939977310354,74144087143782285458,2163222354514280590,2244357759359516814,2307380045603537038,2364745648743907470,75536453945790602,80219137695817866,82722784870281354].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 71 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [87405468620308618,90890614062207114,95573297812234378,97675663371301002,2082087515189510,2205267722903942,2253266403389958,2271549308404358,2416724111667974,2475078142690182,2495957905462278,2607497195099270,2730677402813702,2778676083299718,2796958988314118,2942133791577734,3000487822599942,3021367585372038,3144514702006278,3319128425654406].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 71 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 71 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 71 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 71,
      hHat (residueBoxValue 71 v / 71) ≤ ((residueBoxValue 71 v / 71).divisors.card : ℚ) →
      hHat (residueBoxValue 71 v) < ((residueBoxValue 71 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP71

namespace ResidueP73
def initialVector (r : ℕ) := (0x47038e390422873615e216604e052a104ed730470cac6c6cb80a419790290888dda584073f81f824064071c74505756f575704d05415780447b1a97a03d501506103739a5843032012d58302d7dc1220029902271d026201092a0231a72cc7020700f76c01e14a14e201bfe2cc0901a248203701880deebd0170da744a015c62e17d014a68b5a6013ab7abd0012d241d47012189b9aa0117ca856c010fce0c84010980c7040104d398c70101bb7a7801003133fe01003133fe0101bb7a780104d398c7010980c704010fce0c840117ca856c012189b9aa012d241d47013ab7abd0014a68b5a6015c62e17d0170da744a01880deebd01a248203701bfe2cc0901e14a14e2020700f76c0231a72cc7026201092a029902271d02d7dc1220032012d58303739a584303d50150610447b1a97a04d054157805756f5757064071c745073f81f8240888dda5840a419790290cac6c6cb8104ed7304716604e052a22873615e247038e39040000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [80,5070602400912917605986812821584,1769906217447744899301899691721826211201102,55309569295242028103184365366307069100106,1583705245131203789147122838251264540742,50396132181886226555971657088490274882,1546587153448441200338987146729750590,47776645647138425670218473883566138,1497999764907826131891505302863926,50186879061884943139060407538287257719930961,123738958484459601132829188557188524209602642,2615074487011322568126863017904358681477198,81721077719103830253968936880341560328266,2344183891905108424848481503260088205382,74506814982940713982455815027522797634,2289242081938582450748277636827447358,71721921478576316767069558133489722,2288982123069694449833541124489270,1428222770270144563299617865774,51800002964973539724107972650,1416045684285778268033908774,44251427633930570876059682,1390483394705761039810590,44181244920172409520154,45145736949833419194394,1398773657509572902934,1436171820858620248086,45856600233959489554,54919482761518514194,59839363178242768914,1507578503950893070,1533534250056548366,1567401979393998862,1700651986934300686,52573940842500106,56093355400372234,57516382205390858,61035796763262986,61762373885906954,101739639332429834,114336314728411146,208,123738958484459601132829183945502505782214866,2615074487011322568126858406218340254089422,81721077719103830253964325194323132940490,2344183891905108424843869817241660817606,74506814982940713977844129009095409858,2289242081938582446136591618400059582,71721921478576312155383539706101946,2288982123069689838147522697101494,112539927144516333221717271904434,2280063935753833833281630503086,76550694754668348960619364522,2103391309807863807734710438,65730978431495743991709858,2087382642743652458168478,65366402443701943009434,67625496502879742066842,2067979537138684264598,2434776436467755384982].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 73 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [67750431394493366418,81365958273018101906,88275535556201414802,2227918441485041806,2399997696011403406,2726639446518005902,2942563736617484430,77785309952217226,82646137593405578,85139448681476234,90288687651373194,91961941513228426,151376838106308746,169747251465449610,2143608378675462,2271117896388998,2321136030781958,2339814319805062,2449796024738566,2491715183592326,2509320577491974,3758610122695814,4366036096025862,4652928956167558,4780438473881094,4830456608274054,4849134897297158,4959116602230662,5001035761084422,5018641154984070].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 73 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 73 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 73 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 73,
      hHat (residueBoxValue 73 v / 73) ≤ ((residueBoxValue 73 v / 73).divisors.card : ℚ) →
      hHat (residueBoxValue 73 v) < ((residueBoxValue 73 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP73

namespace ResidueP79
def initialVector (r : ℕ) := (0x4d034834bc2586a63c23185f70483211cda740f90dde18e8d90b3fb5303409620820c707fcd856ce06e80680af060b805f270557f50c9704c32f203404461dd69d03dbb5bb99038044448e033104108b02ebd7329d02af18b70d02797cdb9c0249facb2b021fbcbe7a01fa146a9501d8727c4e01ba6031ea019f7a806c01876e5a070171f5ca1c015ed5b1b0014ddbfbed013ede373d0131b86e9501264c4165011c802bac01143ee9d2010d77067a01081a763701041e504301017a942c01002a02f201002a02f201017a942c01041e504301081a7637010d77067a01143ee9d2011c802bac01264c41650131b86e95013ede373d014ddbfbed015ed5b1b00171f5ca1c01876e5a07019f7a806c01ba6031ea01d8727c4e01fa146a95021fbcbe7a0249facb2b02797cdb9c02af18b70d02ebd7329d033104108b038044448e03dbb5bb9904461dd69d04c32f20340557f50c97060b805f2706e80680af07fcd856ce09620820c70b3fb530340dde18e8d911cda740f9185f7048322586a63c234d034834bc0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [84,1968301213950135093981851753727319930642104406,59236700512194846153728395027885312343801938,1780907422068943111558298849506647353589838,54238825625591732772048125631886759297098,2016516578751585300833142451409803804742,67382307263869621845526706506080190530,1623369984346727498130352899750887486,53452361851075724752497468852142138,1591316830771935238983765872082998,49541320323081283512278836052018,1552540588515248713502214324270,48475849320541568722387599402,1525341696657678855661682726,48047174189857080120180770,1527611176130855967916062,52100499323012503306266,54623360334908509650970,1519207496900086333462,1538238150054223282198,49803763104882884626,50521790076262809618,51354866194732548114,1637155528213921806,1694647909481709582,1739225645210533902,1855440142387904526,57075034314510346,60962963287842826,61823729294389258,82901759524618250,89234303872946186,90745245150109706,91658892082311178,212,2911364312046299362729063475466021691291861206,87612616330754250634203895848254196112425170,2635783935062145884687598776204175083569358,80479787339178537629540884404470550626506,2984484865540336520993457336297713565894,99798743693122890578949625230236057794,2687999116146579966916651140941611198,81099383464247228728884406278684858,2837861576558551315539554977448118,82031223026934203091938816557234,2350189895823348926862554300590,73198734851101711755798118570,2272695862074254341378670758,71338188336383391191531682,2262343819201092385767582,77063171680111421292698,83210860700019393036442,2304983111805746282646,2522461402667266605206,73660139287617732754,77362555248653107346,86335464941172031634,2422059112872411278,2500260865866203278,2571800637918806158].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 79 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [2810332500487307406,84532824002662538,89931694253154442,91658892082294922,128838961684430986,148892176619294858,154291046869786762,157557800627237002,2328187335704838,2468708019233158,2524852922814982,2545076918641286,2736363333964550,2876884017492870,2933028921074694,2953252916900998,3118578050381062,3316470061266310,3400251753641478,3430651584501382,3526754048640774,3724646059526022,3808427751901190,3838827582761094].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 79 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 79 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 79 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 79,
      hHat (residueBoxValue 79 v / 79) ≤ ((residueBoxValue 79 v / 79).divisors.card : ℚ) →
      hHat (residueBoxValue 79 v) < ((residueBoxValue 79 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP79

namespace ResidueP83
def initialVector (r : ℕ) := (0x51031f38362786522c6019b44444be12ccf647690eaa02a0a80be948094809f301ed07087b4e81d507580626c0066fde55e105b2bf5adb0515ef2cf804920120480421a8048603c1010162036d2263820323d25e9d02e35635a902aa50d7cd0277ab7b16024a84eaf002222563dd01fdf59cf601dd780bb901c043cc0701a600b11e018e643bcc01792f364f01662bcff301552c1dd8014608e4fe0138a0a0f2012cd6bb1d012292e6b60119c09c7a01124ead69010c2eee27010755ef020103bac7bf010156ec280100260f310100260f31010156ec280103bac7bf010755ef02010c2eee2701124ead690119c09c7a012292e6b6012cd6bb1d0138a0a0f2014608e4fe01552c1dd801662bcff301792f364f018e643bcc01a600b11e01c043cc0701dd780bb901fdf59cf602222563dd024a84eaf00277ab7b1602aa50d7cd02e35635a90323d25e9d036d22638203c10101620421a8048604920120480515ef2cf805b2bf5adb066fde55e107580626c0087b4e81d509f301ed070be94809480eaa02a0a812ccf6476919b44444be2786522c6051031f38360000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [88,71228814262263554767694376833238649597060972634,1950181913177176367343763049199571965252206678,63390874031981428314747481603832309476229202,1838907712930335527756587039159498374643790,56585948264064047721092905324831710380106,1762605410828616505259296534107883831366,54727572888299439027746719852065194050,1710236652759357469617084995377037374,53589963323048937028289749034467386,58526272560979782408254783021574862519196975193,105487296136022659448405512676760050573670088794,2886638188690264581367640161404306011216412758,93814778121866524128212009632079070732746834,2726274669491430955432569788196426147168334,85360418466786924944735576498271223283786,2797010243527081034332531108762670334022,84609769554894325779629611983847817282,2644055298590447823575691945744269374,95568303376351514042356961497841722,56002292926762037947174320341042,1772608556621252494595473801262,51671403981279966545020190762,1622866456082981279215124518,50579939809330825611182114,1589588676677168485367838,50519005832785319428122,65692067741615746187290,1599525064006074105878,1668772694872052203542,52435702012046213138,55367397381001707538,56597208965996085266,1723550954973954062,1755094788258136078,2308527593101852686,2572692581004083214,60075970914684938,64210187474968586,65086259730591754,87336682893885450,94042123586785290,95667942307553290,96497379624120330,216,105487296136022659448405512529186097983993675994,2886638188690264581367640013830353421539999958,93814778121866524128211862058126481056334034,2726274669491430955432422214243836470755534,85360418466786924944588002545681546870986,2797010243527081034184957156172993921222,84609769554894325632055659394171404482,2644055298590447676001739356067856574,95568303376351366468404371821428922,4108195216882643365923147613208758,82884551439769835441053644095666,2623340706083286379253188264110,76758211803198112976630448298,2408111250676701649426186406,76287940940831161845809314].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 83 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [2573039139771030278504606,74823337533300082213018,97027563622124356632730,2367980900940433588374,2570487470441331949718,77601765633371930770,81608625447405355154,84934687089536008338,2551522932966949006,2629256508529180814,4081647241541320846,4364089075951992974,89031834770870410,94791870051917962,96497379624104074,135490845557801098,156666445694390410,162426480975437962,165581729133916298,2451251564376326,2600462622474630,2660738834719238,2682222429897350,2729110814151430,2747207104164742,2922236128388102,2994917717197958,3020837633340678,3113600898352518,3444345130407430,3593556188505734,3653832400750342,3675315995928454,3876651672258566,4025862730356870].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 83 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 83 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 83 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 83,
      hHat (residueBoxValue 83 v / 83) ≤ ((residueBoxValue 83 v / 83).divisors.card : ℚ) →
      hHat (residueBoxValue 83 v) < ((residueBoxValue 83 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP83

namespace ResidueP89
def initialVector (r : ℕ) := (0x5702e8ba572a85e293691bb398cee7144c0c0c640fdc09c1380ce7d6e0450accb5f73f093948b12008005b06290706ce18e5063b601391059290124b050467a50c048b371a3a0422d3426d03c81c0e390378ae03d40332addfb902f4a4c3eb02bd67247c028c02dea9025fb231c90237d2218c0213db3dd701f35c290401d5f55fb701bb55f25201a338f4ee018d6375860179a2db790167cb9b2e0157b824200149480952013c5f485b0130e5b9780126c6936f011df008d3011652f546010fe297f1010a94606901065fbdaa01033dfdc201012a31a801002119c401002119c401012a31a801033dfdc201065fbdaa010a946069010fe297f1011652f546011df008d30126c6936f0130e5b978013c5f485b01494809520157b824200167cb9b2e0179a2db79018d63758601a338f4ee01bb55f25201d5f55fb701f35c29040213db3dd70237d2218c025fb231c9028c02dea902bd67247c02f4a4c3eb0332addfb90378ae03d403c81c0e390422d3426d048b371a3a050467a50c059290124b063b6013910706ce18e508005b0629093948b1200accb5f73f0ce7d6e0450fdc09c138144c0c0c641bb398cee72a85e293695702e8ba570000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [92,2281700606982059425852594541185265856820426047582,67803365936426868157952636833441617648042377306,2024752489634823260450352122268991498510925910,71690545321796043559134807423944205627555922,2336970495704343380472683982022634675109966,60331350074060224403191746355308619890762,2439673869632458010793692896146376097862,58594251691904690370083098883465936962,1831070365372021574065096840108310590,57481103335918450326412928166658106,1866561154789953956118256058105910,58682002041806117883582999429170,1767370623231964873693654417454,54818251930159044577038696490,1725947874249965696966459430,55341706395798816635748386,1709171180583995872116766,54324079386131894894618,59047265740879246131226,1775224797151230951446,1890183702753115635734,56384211419372978194,57010941474740633618,59876717933537263634,1853157162298245134,1910766589133979662,1945905925286395918,2675065554431639566,64577629629190154,69082011147313162,70056916724887562,75249435049869322,76418999669248010,80035479926235146,81205044545613834,220,3380007655265086761783941769492807507529749758174,100430929080232184969035336642368377957069619418,3051373906609092694122147165538973047716839638,106221556368272277421840863352107498114908370,3463915002519435148710287951149322016391374,90978571874177955144458857893435566719178,3618510054218320820866661022105704857798,97303836315989821151780104177838981314,3040744884874681910993128255557468350,102703925658597028435743938510323898,2867099154246972535924856073486518,86950960699929240723727845425330,2629522348774183686424529731758,97946096094700840411895693482,2567892918724788756273954982,82035136883425037351125154,2535751871447320036901022,83443567687848482046106,89208654752025789071514,2629395131644032057494,2788143154112151683222,83516373242904314002,88729143802297581714].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 89 1 mainScale initialVector) = true := by decide +kernel
def a60 : List ResidueTerminal := [92679618875768176786,2745762876970107022,2824115298725265550,2883441730454421646,4360585498323320974,95781163621683338,102085839728418954,103790137008861322,111052635525759114,112799166645948554,118254948271153290,120227696908071050,2635862057828614,2798128255484294,2864656240071174,2888276450595462,2967123238724358,3033651223311238,3057271433835526,3092669924295814,3110270995727622,4640991092962694,5389063418217990,5746133053556358,5908399251212038,5974927235798918,5998547446323206,6077394234452102].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha60 : a60.all (checkResidueTerminal 89 1 mainScale initialVector) = true := by decide +kernel
def certificates := a0 ++ a60
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 89 1 mainScale initialVector) = true := by
  simp only [certificates,List.all_append,Bool.and_self,ha0,ha60]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 89 1 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 89,
      hHat (residueBoxValue 89 v / 89) ≤ ((residueBoxValue 89 v / 89).divisors.card : ℚ) →
      hHat (residueBoxValue 89 v) < ((residueBoxValue 89 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP89

namespace ResidueP97
def initialVector (r : ℕ) := (0x6155b056d030d62b3aa420ac1b653b189780f17c13bec26712108402136b0e35e118990c7bb02a200b242a7e240a11c08fe30931a2d632087747231707d9ff309a075397d6f306df8559f5067a5f1da806218a087405d2ff7081058d261456054eb6bfe70516a8cafa04e423e58c04b67598fe048d096b55046762e4d3044518f6530425d26517040942fde403ef295ca603d74d231903c17d8a6203ad903be4039b605c19038acdc529037bbc60f4036e13a28f0361be13140356a8f3aa034cc3efd8034400d88f033c536d9a0335b1320b033011416a032b6c32880327bbfc980324fbe5c10323286b3f03223f41c403223f41c40323286b3f0324fbe5c10327bbfc98032b6c3288033011416a0335b1320b033c536d9a034400d88f034cc3efd80356a8f3aa0361be1314036e13a28f037bbc60f4038acdc529039b605c1903ad903be403c17d8a6203d74d231903ef295ca6040942fde40425d26517044518f653046762e4d3048d096b5504b67598fe04e423e58c0516a8cafa054eb6bfe7058d26145605d2ff708106218a0874067a5f1da806df8559f5075397d6f307d9ff309a08774723170931a2d6320a11c08fe30b242a7e240c7bb02a200e35e11899108402136b13bec26712189780f17c20ac1b653b30d62b3aa46155b056d00000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [96,80249504821880330317445521295770536941752281989218,2547241793345821020795080341805644961062485753950,73616673959591847158129887608036796080127475802,2719052550723204221605200442734133779007275094,70808095511665107771059817447252216206327890,2203412557732398733270585842834890335191118,68613219676971537452576612447220733575242,2170309321293017542695472931208800763974,70800407317498170957197575948171477058,2096476278354449147024464820257685566,70404946241133638333896707373269050,2060786806735708022346365540499510,64918437691828208818401864319026,2015140083003630806741817491502,66479897142004017289219801130,1973884828924399282819170342,62190821874959948374343714,1954412465742892125650974,62091015733429772746778,66148194709223495434266,1965106058918147129366,2307616718093167886358,64301422941298491410,88485488816704978962,96677264705181450258,2109123540459585550,2188456298880958478,2261165626171457550,2320610704979656718,73187443034427402,79459422369095690,81794393321517066,85441190918111242,98728435334795274,117121301169201162,123393280503869450,2571473039868038,3004096758874374,3223702775857542,3337665200751110,3402368945865350,3720921523462918,4153545242469254,4373151259452422,4487113684345990,4551817429460230,4619779670934918,4684483416049158,4864618160899718,4978580585793286,5043284330907526,5168165761263622,5282128186157190].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 97 3 mainScale initialVector) = true := by decide +kernel
def certificates := a0
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 97 3 mainScale initialVector) = true := by
  simp only [certificates,ha0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 97 3 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 97,
      hHat (residueBoxValue 97 v / 97) ≤ ((residueBoxValue 97 v / 97).divisors.card : ℚ) →
      hHat (residueBoxValue 97 v) < ((residueBoxValue 97 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP97

namespace ResidueP101
def initialVector (r : ℕ) := (0x6480afe06d32017b194a212d0c670118c363e39c13b7b4e428105b10a3a30df4c7c8b90c2882c8ae0ac2f4b1f409a555e25708bc102f7b07fa14f7f307565a3e9206ca6b545106518c66f405e830c1d6058ba1ab680539c2f6e204f0ea5c8704afc303710475392e7d04406b71fa04109fc93203e53b631d03bdbc69430399b536520378c89af5035aa6f559033f0bd9180325bc3e12030e84f90d02f9398b2102e5b323a402d3cfcde102c371c70d02b47eed7c02a6e04ca3029a81b684028f516fa502853feb34027c3f8eaa0274447d52026d4470d5026736961d0262136bcc025dd4afb1025a7545880257f12990025645632102556ffd2d02556ffd2d02564563210257f12990025a754588025dd4afb10262136bcc026736961d026d4470d50274447d52027c3f8eaa02853feb34028f516fa5029a81b68402a6e04ca302b47eed7c02c371c70d02d3cfcde102e5b323a402f9398b21030e84f90d0325bc3e12033f0bd918035aa6f5590378c89af50399b5365203bdbc694303e53b631d04109fc93204406b71fa0475392e7d04afc3037104f0ea5c870539c2f6e2058ba1ab6805e830c1d606518c66f406ca6b545107565a3e9207fa14f7f308bc102f7b09a555e2570ac2f4b1f40c2882c8ae0df4c7c8b9105b10a3a313b7b4e42818c363e39c212d0c670132017b194a6480afe06d0000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [100,2929221709280302011139379444612971597963619572121702,79271531750384218949339896988730422072618839441506,2414407894439142018642278972392053763229182066782,74755183007602748471361429161216982434032123994,2357820209413224627580350558976615003153498198,72233568310793052491681284473711897132138578,2911263286037354640009701960912514509176910,70113950043744271452119095127597192839242,2307105220108765030435167048962624454726,68470654339594015089960053835544133698,2137762269865536092217351993034801214,66805070933298002881792249782337594,2098747036873422725201799564754998,65696047668819167021575853572146,2135991225442890036053593292846,70846601044759799532030525482,2026243295534859130526236710,64320703378119750118801442,2207392884781599961382942,63657499117937387110426,65461866064143773073434,2015072620361386295318,2261327588016191963158,65981038887761346578,67852388749245677586,69522548136444166162,2165696169680961550,2341016050617024526,2696216825485983758,2776523280549937166,75254392132734986,81312604093685770,83267059931033610,85905363967164426,92844692847087626,98902904808038410,100857360645386250,2647772974772358,3083412551577862,3297302670217606,3401219607196166,3453530575700614,3508090312094470,3561259335746438,3640816632669190,3848179540628614,3967642802201862,4026648930792838,4074513507100166,4222234119644806,4297029752440582,4339306883553158,4468386285664262,4531725567514758].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 101 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 101 2 mainScale initialVector) = true := by
  simp only [certificates,ha0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 101 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 101,
      hHat (residueBoxValue 101 v / 101) ≤ ((residueBoxValue 101 v / 101).divisors.card : ℚ) →
      hHat (residueBoxValue 101 v) < ((residueBoxValue 101 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP101

namespace ResidueP103
def initialVector (r : ℕ) := (0x6680ac3396330172b1fe21d7a8e14e19434ed9aa141dfe539210b03fff180e3dbc44f30c684778460afb90915909d833e07508ea37e7a508244bcb02077d37b3cf06ee662bc80673035587060770730805a8e8f945055545f9dc050ad4ab9f04c8396418048c5adc9f0456531e440425645ecd03f8f0a3d703d0736afa03ab7cc6e60389ad9150036ab47487034e4b87e40334367032031c40d76503063d31f802f203ba9c02df719efd02ce684dec02becce88a02b087c45902a38408a90297af57b0028cf98482028354571e027ab35a2302730bac24026c53dbd9026683cb2702619490f3025d806707025a4297900257d76b6a02563c25b302556ef6eb02556ef6eb02563c25b30257d76b6a025a429790025d80670702619490f3026683cb27026c53dbd902730bac24027ab35a23028354571e028cf984820297af57b002a38408a902b087c45902becce88a02ce684dec02df719efd02f203ba9c03063d31f8031c40d7650334367032034e4b87e4036ab474870389ad915003ab7cc6e603d0736afa03f8f0a3d70425645ecd0456531e44048c5adc9f04c8396418050ad4ab9f055545f9dc05a8e8f9450607707308067303558706ee662bc8077d37b3cf08244bcb0208ea37e7a509d833e0750afb9091590c684778460e3dbc44f310b03fff18141dfe539219434ed9aa21d7a8e14e330172b1fe6680ac33960000000000 >>> (40*r)) % 1099511627776
def a0 : List ResidueTerminal := [104,114868535466637877270205433946976705211128552028635242,2787167900641246512746959883675035435116798232494182,79968893082853888827182999850625114474614525788258,2449950665839552087035082667955428300145152753758,75983134337323853435563712459872824504394711130,2374472948041370419861366014371025765762334806,73737739865360787508383650390927116746096722,2336455026473571860346872966723850536484942,72167378563149942919184914346539386667082,2482865645352948123900611303730755665990,69989773459054089047196727509629534274,2178351317140683220013161231983575102,71812327220369741814275199824035898,2487024797168455066965341884121142,66673477244237370119590344917042,2225264944124074539103962529838,65492269265875069369172623402,2195124992888689636514201638,65006924453448038758744098,2251456300137268033617950,67830872755217415274522,72251675526295839571994,2055290903384821858326,2153669215743408865302,67298208167032258578,68695061681150099474,82616316808684109842,2208921754104102926,2277633374246141966,2355765527647223822,2612311351255105550,76755438557204490,82938134756204554,84929741737046026,87371371530829834,88988629621035018,95870177540857866,98106452250357770,2700546290565254,3144976312819974,3363248555966854,3469312893960710,3522518195913350,3600615142998790,3706679480992646,3759884782945286,4271700021802118,4565286805337350,4708518540383622,4778402125055494,4819789125715590,5070322156582662,5192257934636934,5252367197874182,5307688743614598].map unpackT
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem ha0 : a0.all (checkResidueTerminal 103 2 mainScale initialVector) = true := by decide +kernel
def certificates := a0
set_option maxRecDepth 100000 in
theorem all_checked : certificates.all (checkResidueTerminal 103 2 mainScale initialVector) = true := by
  simp only [certificates,ha0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem chunk_checked : checkResidueTree 103 2 mainScale initialVector certificates = true := by
  rw [checkResidueTree,all_checked]
  decide +kernel
theorem residue_step :
    ∀ v ∈ residueBox 103,
      hHat (residueBoxValue 103 v / 103) ≤ ((residueBoxValue 103 v / 103).divisors.card : ℚ) →
      hHat (residueBoxValue 103 v) < ((residueBoxValue 103 v).divisors.card : ℚ) :=
  checkResidueTree_sound chunk_checked
end ResidueP103

end EN.Data
namespace EN.Data.ResidueTrees
private theorem prime_values :
    largePrimes 107 =
      {19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
        103} := by
  rw [lp_eq]
  decide +kernel
theorem residue_tree_ok : ResidueTreeOK := by
  intro p hp
  rw [prime_values] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ResidueP19.residue_step
  · exact ResidueP23.residue_step
  · exact ResidueP29.residue_step
  · exact ResidueP31.residue_step
  · exact ResidueP37.residue_step
  · exact ResidueP41.residue_step
  · exact ResidueP43.residue_step
  · exact ResidueP47.residue_step
  · exact ResidueP53.residue_step
  · exact ResidueP59.residue_step
  · exact ResidueP61.residue_step
  · exact ResidueP67.residue_step
  · exact ResidueP71.residue_step
  · exact ResidueP73.residue_step
  · exact ResidueP79.residue_step
  · exact ResidueP83.residue_step
  · exact ResidueP89.residue_step
  · exact ResidueP97.residue_step
  · exact ResidueP101.residue_step
  · exact ResidueP103.residue_step
end EN.Data.ResidueTrees


open EN in
set_option maxHeartbeats 2000000 in
private theorem locate_least (base : BaseOK) (small : SmallLiftsOK) (large : LargeLiftsOK) (trees : ResidueTreeOK) (extra : ExtraOK) : OMA.R_oeis_a330077_R2.H1 := by
  intro n hn ih h
  have hi : ∀ m < n, 0 < m → Good m := by
    intro m hmn hm
    by_cases hb : m ≤ 5040
    · exact base m (Finset.mem_Icc.mpr ⟨hm,hb⟩)
    have hm' : 5040 < m := by omega
    have ht := ih m hmn hm'
    rw [bridge330077] at ht
    simpa only [Good, outside_exceptions_of_gt hm', ↓reduceIte] using ht
  rw [bridge330077] at h
  obtain ⟨v,hv,he⟩ := locate small
    large trees extra
    hn hi (not_lt_of_ge h)
  refine ⟨v, ?_, he⟩
  intro i
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv i))

open EN.Data in
theorem OMA.solution : OMA.R_oeis_a330077_R2.H1 :=
  locate_least Base.base_ok (SmallLifts.small_ok Base.base_ok) LargeLifts.large_ok
    ResidueTrees.residue_tree_ok Extra.extra_ok
