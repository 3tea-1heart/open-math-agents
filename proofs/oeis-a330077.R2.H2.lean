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
theorem card_divisors_prime_power_mul {p m : ℕ} (hp : p.Prime)
    (hpm : ¬p ∣ m) (a : ℕ) :
    (p ^ a * m).divisors.card = (a + 1) * m.divisors.card := by
  rw [(hp.coprime_pow_of_not_dvd hpm).symm.card_divisors_mul,
    Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
def boxPrimes : Fin 7 → ℕ := ![2, 3, 5, 7, 11, 13, 17]
def mainCaps : Fin 7 → ℕ := ![17, 7, 3, 2, 1, 1, 1]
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
def rowInv (x : ℕ) (ds : List ℕ) : ℚ :=
  (ds.map fun y => ((y - x : ℕ) : ℚ)⁻¹).sum
def rankSize (R k len : ℕ) : ℕ := min (max 1 (k / R)) len
private theorem rowInv_le_const {x y : ℕ} {ds : List ℕ} (hxy : x < y)
    (hy : ∀ z ∈ ds, y ≤ z) :
    rowInv x ds ≤ (ds.length : ℚ) * ((y - x : ℕ) : ℚ)⁻¹ := by
  induction ds with
  | nil => simp [rowInv]
  | cons z zs ih =>
    have hz := hy z (by simp)
    have hgap : y - x ≤ z - x := Nat.sub_le_sub_right hz x
    have hpos : (0 : ℚ) < ((y - x : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_pos_of_lt hxy
    have hb := inv_anti₀ hpos (show ((y - x : ℕ) : ℚ) ≤ (z - x : ℕ) by
      exact_mod_cast hgap)
    have hi := ih (fun a ha => hy a (by simp [ha]))
    simp only [rowInv, List.map_cons, List.sum_cons] at *
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith
theorem rank_block_rounding {Q x y : ℕ} {ds : List ℕ} (hxy : x < y)
    (hy : ∀ z ∈ ds, y ≤ z) :
    (Q : ℚ) * rowInv x ds ≤ ceilDiv (Q * ds.length) (y - x) := by
  have hb := rowInv_le_const hxy hy
  have hq : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hr := reciprocal_le_ceil (Q * ds.length) (y - x)
  push_cast at hr
  nlinarith
end EN

namespace EN
open Finset
def rankIndexRow (Q R t : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, j =>
      if j < t then
        let s := rankSize R (j - i) (t - j)
        ceilDiv (Q * s) (d j - d i) + rankIndexRow Q R t d i fuel (j + s)
      else 0
def rankIndexUpper (Q R t : ℕ) (d : ℕ → ℕ) : ℕ :=
  ((List.range t).map fun i => rankIndexRow Q R t d i t (i + 1)).sum
private theorem index_block_rounding (Q t : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i j, i < j → j < t → d i < d j)
    {i j s : ℕ} (hij : i < j) (hjt : j < t) (hs : j + s ≤ t) :
    (Q : ℚ) * (∑ k ∈ Ico j (j + s), ((d k : ℚ) - d i)⁻¹) ≤
      ceilDiv (Q * s) (d j - d i) := by
  let xs := (Ico j (j + s)).toList.map d
  have hfirst : d i < d j := hd i j hij hjt
  have hmin : ∀ z ∈ xs, d j ≤ z := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz
    have hk' := mem_Ico.mp (mem_toList.mp hk)
    by_cases he : k = j
    · subst k; exact le_rfl
    · exact (hd j k (by omega) (by omega)).le
  have hb := rank_block_rounding (Q := Q) hfirst hmin
  have hlen : xs.length = s := by simp [xs, Nat.card_Ico]
  rw [hlen] at hb
  have heq : rowInv (d i) xs =
      ∑ k ∈ Ico j (j + s), ((d k : ℚ) - d i)⁻¹ := by
    simp only [rowInv, xs, List.map_map, Function.comp_def, sum_map_toList]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_Ico.mp hk
    rw [Nat.cast_sub (hd i k (by omega) (by omega)).le]
  rwa [heq] at hb
private theorem rankIndexRow_sound (Q R t : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i j, i < j → j < t → d i < d j)
    (i fuel j : ℕ) (hij : i < j) (hjt : j ≤ t) (hf : t - j ≤ fuel) :
    (Q : ℚ) * (∑ k ∈ Ico j t, ((d k : ℚ) - d i)⁻¹) ≤
      rankIndexRow Q R t d i fuel j := by
  induction fuel generalizing j with
  | zero =>
    have he : j = t := by omega
    subst j
    simp [rankIndexRow]
  | succ fuel ih =>
    by_cases hlt : j < t
    · let s := rankSize R (j - i) (t - j)
      have hpos : 1 ≤ s := by dsimp [s, rankSize]; omega
      have hle : s ≤ t - j := Nat.min_le_right _ _
      have hnext : j + s ≤ t := by omega
      have hfirst := index_block_rounding Q t d hd hij hlt hnext
      have htail := ih (j + s) (by omega) hnext (by omega)
      have hsplit :
          (∑ k ∈ Ico j (j + s), ((d k : ℚ) - d i)⁻¹) +
            (∑ k ∈ Ico (j + s) t, ((d k : ℚ) - d i)⁻¹) =
          ∑ k ∈ Ico j t, ((d k : ℚ) - d i)⁻¹ :=
        sum_Ico_consecutive (fun k => ((d k : ℚ) - d i)⁻¹) (by omega) hnext
      rw [rankIndexRow, if_pos hlt]
      change (Q : ℚ) * (∑ k ∈ Ico j t, ((d k : ℚ) - d i)⁻¹) ≤
        ((ceilDiv (Q * s) (d j - d i) +
          rankIndexRow Q R t d i fuel (j + s) : ℕ) : ℚ)
      rw [← hsplit, mul_add, Nat.cast_add]
      exact add_le_add hfirst htail
    · have he : j = t := by omega
      subst j
      simp [rankIndexRow]
private theorem sum_range_cast (t : ℕ) (g : ℕ → ℕ) :
    (((List.range t).map g).sum : ℚ) = ∑ i ∈ range t, (g i : ℚ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [List.sum_range_succ, sum_range_succ, Nat.cast_add, ih]
theorem rankIndexUpper_sound (Q R t : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i j, i < j → j < t → d i < d j) :
    (Q : ℚ) * indexPairSum t (fun i => (d i : ℚ)) ≤ rankIndexUpper Q R t d := by
  unfold indexPairSum rankIndexUpper
  rw [mul_sum, sum_range_cast]
  apply sum_le_sum
  intro i hi
  exact rankIndexRow_sound Q R t d hd i t (i + 1) (by omega)
    (by have := mem_range.mp hi; omega) (by omega)
end EN

namespace EN
open Finset
def exponentValue {k : ℕ} (p v : Fin k → ℕ) : ℕ := ∏ i, p i ^ v i
def exponentFactors {k : ℕ} (p v : Fin k → ℕ) : List (ℕ × ℕ) :=
  List.ofFn fun i => (p i, v i)
def InExponentBox {k : ℕ} (lo hi v : Fin k → ℕ) : Prop :=
  ∀ i, lo i ≤ v i ∧ v i ≤ hi i
private theorem factorValue_eq_prod (fs : List (ℕ × ℕ)) :
    factorValue fs = (fs.map fun f => f.1 ^ f.2).prod := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [factorValue, ih]
private theorem factorValue_exponentFactors {k : ℕ} (p v : Fin k → ℕ) :
    factorValue (exponentFactors p v) = exponentValue p v := by
  rw [factorValue_eq_prod]
  simp only [exponentFactors, List.map_ofFn, Fin.prod_ofFn, exponentValue, Function.comp_apply]
private theorem exponentValue_dvd {k : ℕ} (p v w : Fin k → ℕ) (h : ∀ i, v i ≤ w i) :
    exponentValue p v ∣ exponentValue p w := by
  unfold exponentValue
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow (p i) (h i)
inductive ExponentBoxLeaf where
  | gap (divisors : List ℕ)
  | rankIndexed (R count : ℕ) (readout : ℕ → ℕ)
  | full (divisors : List ℕ)
def checkExponentBoxLeaf {k : ℕ} (Q : ℕ) (p lo hi : Fin k → ℕ) :
    ExponentBoxLeaf → Bool
  | .gap ds =>
    decide (0 < Q) && checkFactors (exponentFactors p lo) &&
      checkDivisors (exponentValue p hi) (exponentFactors p hi) ds &&
      decide (gapUpper (weights Q ds.length) ds < Q * factorTau (exponentFactors p lo))
  | .rankIndexed R count d =>
    let ds := (List.range count).map d
    decide (0 < Q) && checkFactors (exponentFactors p lo) &&
      checkDivisors (exponentValue p hi) (exponentFactors p hi) ds &&
      decide (rankIndexUpper Q R count d < Q * factorTau (exponentFactors p lo))
  | .full ds =>
    decide (lo = hi) &&
      checkGood Q ⟨exponentValue p hi, exponentFactors p hi, ds⟩
private theorem corner_transfer {k Q : ℕ} (p lo hi v : Fin k → ℕ)
    (hv : InExponentBox lo hi v) (hQ : 0 < Q)
    (hf : checkFactors (exponentFactors p lo) = true)
    {ds : List ℕ}
    (hds : checkDivisors (exponentValue p hi) (exponentFactors p hi) ds = true)
    {U : ℕ} (hU : (Q : ℚ) * hHat (exponentValue p hi) ≤ U)
    (hstrict : U < Q * factorTau (exponentFactors p lo)) :
    hHat (exponentValue p v) < ((exponentValue p v).divisors.card : ℚ) := by
  have hh := hds
  simp only [checkDivisors, Bool.and_eq_true, decide_eq_true_eq] at hh
  have hhi := (checkFactors_sound hh.1.1.1.1).1
  rw [factorValue_exponentFactors] at hhi
  have hlow := (checkFactors_sound hf).2
  rw [factorValue_exponentFactors] at hlow
  have hdlo := exponentValue_dvd p lo v (fun i => (hv i).1)
  have hdhi := exponentValue_dvd p v hi (fun i => (hv i).2)
  have hpos := Nat.pos_of_dvd_of_pos hdhi hhi
  have hcard : (exponentValue p lo).divisors.card ≤ (exponentValue p v).divisors.card :=
    card_le_card (Nat.divisors_subset_of_dvd hpos.ne' hdlo)
  rw [hlow] at hcard
  exact hHat_lt_of_upper_corner hQ hhi hdhi hU hcard hstrict
private theorem checkExponentBoxLeaf_sound {k Q : ℕ} (p lo hi : Fin k → ℕ)
    (leaf : ExponentBoxLeaf)
    (h : checkExponentBoxLeaf Q p lo hi leaf = true)
    (v : Fin k → ℕ) (hv : InExponentBox lo hi v) :
    5040 < exponentValue p v →
    hHat (exponentValue p v) < ((exponentValue p v).divisors.card : ℚ) := by
  cases leaf with
  | gap ds =>
    simp only [checkExponentBoxLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hQ, hf⟩, hds⟩, hu⟩ := h
    obtain ⟨hs, he, _⟩ := checkDivisors_sound hds
    exact fun _ =>
      (corner_transfer p lo hi v hv hQ hf hds (gapUpper_sound Q hs he) hu)
  | rankIndexed R count d =>
    simp only [checkExponentBoxLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hQ, hf⟩, hds⟩, hu⟩ := h
    let ds := (List.range count).map d
    obtain ⟨hs, he, _⟩ := checkDivisors_sound hds
    have hd : ∀ i j, i < j → j < count → d i < d j := by
      intro i j hij hj
      have hi : i < count := lt_trans hij hj
      have hh := (List.pairwise_iff_getElem.mp hs) i j (by simpa only [List.length_map,
        List.length_range] using hi) (by simpa only [List.length_map,
        List.length_range] using hj) hij
      simpa only [List.getElem_map, List.getElem_range] using hh
    have himage : (range count).image d = ds.toFinset := by
      ext x
      simp only [ds, mem_image, mem_range, List.mem_toFinset, List.mem_map, List.mem_range]
    have hb := rankIndexUpper_sound Q R count d hd
    rw [← pairSum_image_eq_indexPairSum count d hd, himage, he] at hb
    exact fun _ => (corner_transfer p lo hi v hv hQ hf hds hb hu)
  | full ds =>
    simp only [checkExponentBoxLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : v = hi := by
      funext i
      have hh := hv i
      rw [h.1] at hh
      omega
    rw [heq]
    intro hn
    have he : exponentValue p hi ∉ exceptions := by
      simp only [exceptions, mem_insert, mem_singleton]
      omega
    simpa only [Good, he, ↓reduceIte] using checkGood_sound h.2
inductive ExponentBoxTree (k : ℕ) where
  | leaf (certificate : ExponentBoxLeaf)
  | split (axis : Fin k) (mid : ℕ) (left right : ExponentBoxTree k)
def checkExponentBoxTree {k : ℕ} (Q : ℕ) (p lo hi : Fin k → ℕ) :
    ExponentBoxTree k → Bool
  | .leaf c => checkExponentBoxLeaf Q p lo hi c
  | .split axis mid left right =>
    decide (lo axis ≤ mid ∧ mid < hi axis) &&
      checkExponentBoxTree Q p lo (Function.update hi axis mid) left &&
      checkExponentBoxTree Q p (Function.update lo axis (mid + 1)) hi right
private theorem checkExponentBoxTree_split {k Q : ℕ} (p lo hi : Fin k → ℕ)
    (axis : Fin k) (mid : ℕ) (left right : ExponentBoxTree k)
    (hmid : lo axis ≤ mid ∧ mid < hi axis)
    (hl : checkExponentBoxTree Q p lo (Function.update hi axis mid) left = true)
    (hr : checkExponentBoxTree Q p (Function.update lo axis (mid + 1)) hi right = true) :
    checkExponentBoxTree Q p lo hi (.split axis mid left right) = true := by
  simp only [checkExponentBoxTree, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hmid, hl⟩, hr⟩
theorem checkExponentBoxTree_bounds_congr {k Q : ℕ} {p lo hi lo' hi' : Fin k → ℕ}
    {tree : ExponentBoxTree k} (h : checkExponentBoxTree Q p lo hi tree = true)
    (hlo : lo = lo') (hhi : hi = hi') :
    checkExponentBoxTree Q p lo' hi' tree = true := by
  rw [← hlo, ← hhi]
  exact h
theorem checkExponentBoxTree_join {k Q : ℕ}
    {p lo hi loL hiL loR hiR : Fin k → ℕ} {axis : Fin k} {mid : ℕ}
    {left right : ExponentBoxTree k}
    (hl : checkExponentBoxTree Q p loL hiL left = true)
    (hr : checkExponentBoxTree Q p loR hiR right = true)
    (hb : lo axis ≤ mid ∧ mid < hi axis ∧ loL = lo ∧
      hiL = Function.update hi axis mid ∧ loR = Function.update lo axis (mid + 1) ∧ hiR = hi) :
    checkExponentBoxTree Q p lo hi (.split axis mid left right) = true := by
  obtain ⟨hmlo, hmhi, hloL, hhiL, hloR, hhiR⟩ := hb
  exact checkExponentBoxTree_split p lo hi axis mid left right ⟨hmlo, hmhi⟩
    (checkExponentBoxTree_bounds_congr hl hloL hhiL)
    (checkExponentBoxTree_bounds_congr hr hloR hhiR)
theorem checkExponentBoxTree_sound {k Q : ℕ} (p lo hi : Fin k → ℕ)
    (tree : ExponentBoxTree k)
    (h : checkExponentBoxTree Q p lo hi tree = true) :
    ∀ v, InExponentBox lo hi v → 5040 < exponentValue p v →
      hHat (exponentValue p v) < ((exponentValue p v).divisors.card : ℚ) := by
  induction tree generalizing lo hi with
  | leaf c => exact checkExponentBoxLeaf_sound p lo hi c h
  | split axis mid left right ihl ihr =>
    simp only [checkExponentBoxTree, Bool.and_eq_true, decide_eq_true_eq] at h
    intro v hv
    by_cases hm : v axis ≤ mid
    · apply ihl lo (Function.update hi axis mid) h.1.2 v
      intro i
      by_cases he : i = axis
      · subst i
        simpa only [Function.update_self] using And.intro (hv axis).1 hm
      · simpa only [Function.update_of_ne he] using hv i
    · apply ihr (Function.update lo axis (mid + 1)) hi h.2 v
      intro i
      by_cases he : i = axis
      · subst i
        have hl : mid + 1 ≤ v axis := by omega
        simpa only [Function.update_self] using And.intro hl (hv axis).2
      · simpa only [Function.update_of_ne he] using hv i
end EN
namespace EN.Data
def mainScale : ℕ := 4294967296
abbrev MainTree := ExponentBoxTree 7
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
def mainDivisors (hi : Fin 7 → ℕ) : List ℕ :=
  certificateDivisors (exponentFactors boxPrimes hi)
def mainGapLeaf (hi : Fin 7 → ℕ) : ExponentBoxLeaf :=
  .gap (mainDivisors hi)
def mainFullLeaf (hi : Fin 7 → ℕ) : ExponentBoxLeaf := .full (mainDivisors hi)
end EN.Data
private theorem bridge330077 (n : ℕ) : OMA.S_oeis_a330077.H n = EN.hHat n := by
  unfold OMA.S_oeis_a330077.H EN.hHat EN.pairSum
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  by_cases h : d < e
  · simp [h, Nat.cast_sub h.le, one_div]
  · simp [h]


namespace EN.Data.MainBox
def v (x : ℕ) (i : Fin 7) := x / 10^(6-i.val) % (if i.val = 0 then 100 else 10)
def C (l h : ℕ) := ∃ t : MainTree, checkExponentBoxTree mainScale boxPrimes (v l) (v h) t = true
theorem j {l h a b c d : ℕ} (i : Fin 7) (m : ℕ) (u : C a b) (w : C c d)
    (hb : v l i ≤ m ∧ m < v h i ∧ v a = v l ∧
      v b = Function.update (v h) i m ∧ v c = Function.update (v l) i (m+1) ∧ v d = v h) :
    C l h := by
  obtain ⟨t,ht⟩ := u
  obtain ⟨s,hs⟩ := w
  exact ⟨_,checkExponentBoxTree_join ht hs hb⟩
def s (i : Fin 7) (m : ℕ) (x y : MainTree) : MainTree := .split i m x y
def g (x : ℕ) : MainTree := .leaf (mainGapLeaf (v x))
def fL (x : ℕ) : MainTree := .leaf (mainFullLeaf (v x))
theorem piece {l h : ℕ} (t : C l h) (w : Fin 7 → ℕ)
    (hw : InExponentBox (v l) (v h) w) :
    5040 < exponentValue boxPrimes w →
    OMA.S_oeis_a330077.H (exponentValue boxPrimes w) <
      ((exponentValue boxPrimes w).divisors.card : ℚ) := by
  obtain ⟨tree,ht⟩ := t
  rw [bridge330077]
  exact checkExponentBoxTree_sound boxPrimes (v l) (v h) tree ht w hw


-- 若 n 有 2h 个约数，先解码较小的 h 个约数的相邻差，再按倒序补入 n/d。
-- 以下数据只生成候选表。checkDivisors 核对严格递增性、整除性及表长。

def gaps (n z b w : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, tail => tail
  | i+1, d, tail =>
    let a := d + (z >>> (i*b)) % w
    a :: gaps n z b w i a ((n/a) :: tail)
def pg (x h b z : ℕ) : MainTree :=
  let ds := gaps (exponentValue boxPrimes (v x)) z b (2^b) h 0 []
  .leaf (.gap ds)
def raw (r count k z : ℕ) : MainTree :=
  .leaf (.rankIndexed r count fun i => (z >>> (k*i)) % 2^k)

-- 对按秩分块的上界，直接按下标读取约数。
def half (r count n k z : ℕ) : MainTree :=
  let d := fun i : ℕ => (z >>> (k*i)) % 2^k
  .leaf (.rankIndexed r count fun i => if i*2 < count then d i else n / d (count-1-i))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c5 : C 0 1110111 := ⟨s 0 0 (s 1 0 (s 2 0 (s 4 0 (g 11) (g 111)) (s 4 0 (g 10011) (g 10111))) (s 2 0 (s 4 0 (g 100011) (raw 1 16 13 0xe3ea5fc52e2310d6837417608f019809c042011006802c006001)) (s 4 0 (s 5 0 (g 110001) (g 110011)) (s 5 0 (g 110101) (pg 110111 16 6 0x4208608209018c10a53a596))))) (s 1 0 (s 2 0 (s 4 0 (s 5 0 (g 1000001) (g 1000011)) (s 5 0 (g 1000101) (g 1000111))) (s 4 0 (s 5 0 (g 1010001) (g 1010011)) (s 5 0 (g 1010101) (pg 1010111 16 5 0x846508885222aaa668d)))) (s 2 0 (s 4 0 (s 5 0 (s 6 0 (g 1100000) (g 1100001)) (g 1100011)) (s 5 0 (s 6 0 (g 1100100) (g 1100101)) (pg 1100111 16 5 0x84232888521c2563d98))) (s 4 0 (s 5 0 (s 6 0 (g 1110000) (g 1110001)) (s 6 0 (g 1110010) (pg 1110011 16 4 0x1112143229445ced))) (s 5 0 (s 6 0 (g 1110100) (pg 1110101 16 5 0x842209024115030c48b)) (s 6 0 (pg 1110110 16 5 0x84220902211c8419a0a) (pg 1110111 32 6 0x4104204404208214410304530428130744850d5854486a2)))))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c68 : C 1000 1112111 := ⟨s 0 0 (s 1 0 (s 2 0 (s 4 0 (g 2011) (pg 2111 12 6 0x4610212070e718b22)) (s 4 0 (s 5 0 (g 12001) (pg 12011 12 7 0x21010608487102818e66)) (s 5 0 (pg 12101 12 7 0x2101040c487062c21144) (pg 12111 24 8 0x10402040204120e060a0c08061c182c22188c4654382a4e)))) (s 2 0 (s 4 0 (s 5 0 (g 102001) (pg 102011 12 6 0x4210610448a0a871c)) (s 5 0 (pg 102101 12 6 0x4210418431009aa9c) (pg 102111 24 7 0x208204041020c0c2811a1c70c04508852aa923716))) (s 4 0 (s 5 0 (s 6 0 (g 112000) (pg 112001 12 6 0x4208220210e382894)) (pg 112011 24 7 0x2081020c081041c105021c5030e1c7181a3028954)) (s 5 0 (pg 112101 24 7 0x2081020810104180870208584141c709165838566) (pg 112111 48 8 0x102020204020202040c02040a02040a0c08060e0e18041216081a0a0e0a12541c2c1a5416222a1a341462664268329a))))) (s 1 0 (s 2 0 (s 4 0 (s 5 0 (g 1002001) (raw 1 24 15 0xa934a93460b06820c1613e81a0827d037403b806e80b600ee018802d803100440068008800e001a001c0010001)) (s 5 0 (pg 1002101 12 5 0x84a418cac7f2b5) (pg 1002111 24 7 0x2042840404185082079c1c1ca9816702a222c2c44))) (s 4 0 (s 5 0 (s 6 0 (g 1012000) (pg 1012001 12 5 0x8462190710baaf)) (s 6 0 (pg 1012010 12 5 0x846218c2c4ba05) (pg 1012011 24 6 0x410c20c304324804e4053c61d52e8327447))) (s 5 0 (s 6 0 (pg 1012100 12 4 0x11323138de6f) (pg 1012101 24 6 0x410c20c10c314c04e18f1c834c263411cc7)) (raw 1 96 21 0x9168b245a2c7453c298ba0e8a7869c082cbdc14c5d088db034e04165ee088db04279017bd80a934047960213c80f1b806d7c03322017bd80a93404e34023cb010450078dc036be0199100c710054380271a012fe008228031c40182c00a870051d0025fc01144007d2003a7001a0800c16005960028e8013e80094c004510021b000fa40074e0038e001a0800c08005960027d0012980086c003d4001c7000dd000604002ec0011e0007a8003b8001ba000bb0005b0002a8001340008f000410001dc000dc000620002d8001540009a00046000208000dc0006200023000110000680002c0001100007000034000160000a000038000140000400001)))) (s 2 0 (s 4 0 (s 5 0 (s 6 0 (s 3 1 (g 1101000) (g 1102000)) (pg 1102001 12 4 0x11131734d872)) (s 6 0 (pg 1102010 12 4 0x111316175d37) (pg 1102011 24 6 0x410430460431052050c709b3471117239d1))) (s 5 0 (s 6 0 (pg 1102100 12 4 0x111314371b97) (pg 1102101 24 6 0x410430440c31012c120708f2d511170786c)) (s 6 0 (pg 1102110 24 6 0x410430440811c11071831d12c1347b441dc) (pg 1102111 48 7 0x204083021010106100840e042830e0878b02343842260207381510a0e8c6887e45b8d293438f98699f7)))) (s 4 0 (s 5 0 (s 6 0 (s 3 1 (raw 2 16 8 0xd269462a231e150f0e0a070605030201) (pg 1112000 12 4 0x111211341695)) (raw 1 48 15 0xc33cc33d0451386208a37c84e186f90d0416f8253034105be0b2812981fe03d4059409300ff01ea03b806900aa012601dc034806600c401540230033006200a80118022003c0054008800f001c00280038006000a000c0010001)) (s 6 0 (pg 1112010 24 5 0x842208463084c5214833c0a869cf9) (pg 1112011 48 6 0x410420410c30410841441011031c238520718710338b45730d3cb44729257f874363524))) (s 5 0 (s 6 0 (s 3 1 (pg 1111100 16 4 0x1112113131618327) (pg 1112100 24 5 0x842208461184c140c47399643d4e5)) (pg 1112101 48 7 0x204082020418106041040220181021c382082c20710342030a24e0716148972a1c38a4e90d911734e14)) (s 6 0 (pg 1112110 48 6 0x410420410c10810460441030840c718a0441c13471c550d1072d134f54e70d224dc59da) (pg 1112111 96 7 0x2040820204181040408208042040604084061c1041404207021c307080c28916342071614605103c58a0e1c5121a2121b222c2a71a3439c287438f44a8d3302511bf32d0cc29a6c8a147511914f0544d8cc7bd5)))))),by decide +kernel⟩
theorem c4 : C 0 1112111 := j 3 0 c5 c68 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c158 : C 20000 1130111 := ⟨s 0 0 (s 1 0 (s 4 0 (g 30011) (pg 30111 16 7 0x2103020820f0a28a092c44d9964)) (s 4 0 (s 5 0 (g 130001) (pg 130011 16 7 0x208108040840e183850a5118d22)) (s 5 0 (pg 130101 16 7 0x20810608084082410a0a50a0b44) (pg 130111 32 8 0x10202060202020808060c040a0a0a28121616081a2214323232048466346e6e)))) (s 1 0 (s 4 0 (s 5 0 (g 1030001) (pg 1030011 16 6 0x410c50c42012103d4a05a33)) (s 5 0 (pg 1030101 16 6 0x410c504614325015e64fb51) (pg 1030111 32 7 0x204185020820506044100a28a191e1469b2288e99169d8b323b3241))) (s 4 0 (s 5 0 (s 6 0 (g 1130000) (pg 1130001 16 5 0x8422090a2414900e151)) (s 6 0 (pg 1130010 16 4 0x11121432a149bfa3) (pg 1130011 32 7 0x2040820210182042008408145811c28187225c2942864d1d0b1990f))) (s 5 0 (s 6 0 (pg 1130100 16 5 0x84220902438ca389569) (pg 1130101 32 6 0x410420440440850c50c140110b24a4483d93c547f154dec)) (s 6 0 (pg 1130110 32 6 0x410420440420870c110318b14a0490e03c53473dedd92e7) (pg 1130111 64 8 0x1010102010401020202050301040301050b01040a0109030711080f050d070f0511081a1d05140b27052c010f23040d44280b590d34234b19084d2882119933))))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c194 : C 21000 132111 := ⟨s 1 0 (s 4 0 (s 5 0 (pg 32001 12 7 0x21010a10287244419946) (pg 32011 24 8 0x104020604080a0e1014061c06322e1850641e8c2ac42ae6)) (pg 32111 48 9 0x810040401010100a07018140c0401838060908018220c078643c14078a83815138ec2a1e108d0782a109584e963212c9c84461a586)) (s 4 0 (s 5 0 (raw 1 48 19 0x9886e65af47a058ae510a2b211f1c1d0d830cf045ba0639c0bf68104501cb602e7c0520809c30109a01be4027d804c9006d600d04016f802530041a006a400bb80165001fe003d4005780093000fa001dc00348005500096000cc001880023000320005400088000f0000e00014000180001) (pg 132011 48 8 0x102020206020204040a040a020e0a0a060e0e06161c141a180a12342012321e46462a1a48622a648278325ab64ea07e)) (s 5 0 (pg 132101 48 8 0x1020202040402040408020e0204140208140e0616120a0c2c0e0a1452120a28640e16228c5a082a3cdc46322242f2a8) (pg 132111 96 10 0x40200802010020080201004020020100a008040280a008080180e03806048040480a030080680a0380a048020c8200480a0a00406846038160882a068340505a0202a0f028068680c8460c8220e00a2b046020a01f80e320142089c1107e1186e2a81c2d882410643f0c60a1dc088c820a083e95e3e8aa))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c208 : C 1021000 1032111 := ⟨s 4 0 (s 5 0 (s 6 0 (pg 1032000 12 5 0x84621916a7069c) (pg 1032001 24 7 0x20418206101881204701283c6950cb42bf0e1724b)) (s 6 0 (pg 1032010 24 7 0x204182060c08b02247011e14a8736156877e16599) (pg 1032011 48 9 0x80406020180c0203040041001070041e05078180e150301450050389c22070292c324b088344669150356e110c88d8655118c6224e))) (s 5 0 (s 6 0 (pg 1032100 24 7 0x204182060418806287010a3c395183ce958c14ccb) (pg 1032101 48 8 0x101030203010303050309010e01050f07080d0c09061d10050c330705194b180b2841310b2daf3f11193c8f70235442)) (raw 1 192 25 0xe3339338cce4cb5c2dc40ea2a16b85b8a53cc845e87c2075150d5d630529e64245a2c117a1f06aeb1833ee88128c0c09168b04218501bf6980cfba205e6be02ac47013f94809460604218501e8c500e8a7806fda6032d7a0179af80ab11c053174027f29013709008397803d18a01dace00e8a78069c08032d7a0165ee00a62e804dc24025c4c0111b6008397803fea801dace00d7d20069c08030e08016d3c00b2f70051590025c4c01174c0088db004279001ff5400f8d40074360035f4801a51800c382005ef6002da7801637800a9340051590025990011e58008ba6004279001f1a800f1b80074360036be001a51800cc88005fb4002f7b001637800aca800549a00271a0012cc800921800479600208a000f1b8006fb80036be001991000c710005fb4002e7c001595000a870004e340025fc0012430008e3000426800208a000f0a0006fb80032c80018e2000c160005cf8002af800150e000a3a0004c900025fc0011c60008a20004268001f48000f0a00074e00036b0001a08000cb200060b0002cb000157c000a3a0004fa00026480012980008a20004360001f48000e9c00071c00036b0001a90000d040006040002cb00014500009f40004a600022600010d80007a800038e0001ba0000d480006040002ec00015e0000a280004780002260000fa00007a80003b80001ba0000bb00005b00002bc00015400009a00004780002080000fa00007700003700001880000b6000055000026800011800008200003700001900000c400004600002200000d000006400002c000011000007000003400001600000a0000038000014000004000001)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c221 : C 1121000 1132111 := ⟨s 4 0 (s 5 0 (s 6 0 (s 3 1 (pg 1131000 16 5 0x8422084640988529d14) (pg 1132000 24 5 0x8422084640988529ce1a16e7a5879)) (raw 1 96 20 0x9886e4c43732d7a1e816196bd15ca20f40b0ae510a2b208f8e074360619e05159047c7045ba03a1b031ce030cf02fda022dd0208a01cb6018e7017ed0173e01482013860109a0104500e5b00df200b9f00a41009f6009c3009920084d006f9006d600682005be004fb004c9004a60041a0036b0035200341002ee002df002ca002530020d001fe001ea001a900177001650015e00126000ff000fa000f5000ee000d2000af000aa00096000930007d00077000690006600062000550004b000460003300032000310002a00023000220001e0001900015000110000f0000e0000a000070000600005000030000200001)) (s 6 0 (raw 1 96 19 0xe946ce946d37091753e26e1242a685d4f88f8e10a9a1f1a82c6f04aa608f8e0f8d41aa902fda058de0985812a981cb603552063880bf6814820261604718077700e5b01964031c4055500a41013240238c03cf0077700dac0196402df00555009f401324020d003cf0071c00dac0177002df00514009f401110020d003d40071c00c300177002bc00514009300111001f4003d40069000c30016c002bc004b0009300104001f4003480062000b60013800258004600082000c800188002a0004e0008c000f0001a000320005400078000e0001a000280003800060000a0000c000100001) (pg 1132011 96 8 0x10101020101030301010204040104040104030701010e05050307060704030e060511031405070d0f0b1107050512151f1907120f23110d23140f15312a0d0d33150f53111923414b37552331013327694d4e2954237e27af5541af31334b69))) (s 5 0 (s 6 0 (s 3 1 (pg 1131100 32 6 0x410420410c10c11810c50c21c814b10509c14f6442ca8d5) (pg 1132100 48 7 0x2040820204181060430106141820e1c08516102822a1c28f2c0c20b148ca8e0a649a4286454d388c70b)) (pg 1132101 96 8 0x1010102010103010301020401030503010107070101040b040502080d04030509061603040b05050c171507070505141324140711010a28251c140f0e0b0b2277150f14370811193c731c2c2123233222425f93211054235537c8b98c313344)) (s 6 0 (pg 1132110 96 8 0x1010102010103010201010601030104030204030701050a01040502010d0707050f050d0403040b0a070d0f150e0517020b081f0514190a05271a071c230e0704570d41140f1437211123411a311c4d46315b0a372893081964a10e19348f82) (pg 1132111 192 10 0x401004020040100c0100801004020100100c0101003004010100301c010040402801010050080101c0601c0400c05024060140d010030100b0140501c050200f02c0a01c07014050480202c0807c0505007044010280508c040340d01c1c0500f038070100b0882a0340d0cc010500f05037020110201108c190a01a0c41c06c110842308c310042204427028370a04d11808064101502315429038190d07b05041104231e4130c4331100711823050372a81c16c5b0c410104ff0146424c1c134c60a0550a10416c222ec0d1ec073d48c21c55294af0e0773d4052a85530cb623c8f0e5811dce72945094cee1dc44))),by decide +kernel⟩
theorem c207 : C 1021000 1132111 := j 1 0 c208 c221 (by decide +kernel)
theorem c193 : C 21000 1132111 := j 0 0 c194 c207 (by decide +kernel)
theorem c157 : C 20000 1132111 := j 3 0 c158 c193 (by decide +kernel)
theorem c3 : C 0 1132111 := j 2 1 c4 c157 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c242 : C 2000000 3110111 := ⟨s 1 0 (s 2 0 (s 4 0 (s 5 0 (s 6 0 (g 3000000) (g 3000001)) (g 3000011)) (s 5 0 (s 6 0 (g 3000100) (g 3000101)) (pg 3000111 16 6 0x410840c2105108288414420))) (s 4 0 (s 5 0 (s 6 0 (s 0 2 (g 2010000) (g 3010000)) (g 3010001)) (s 6 0 (g 3010010) (pg 3010011 16 5 0x8441188641990663471))) (s 5 0 (s 6 0 (s 0 2 (g 2010100) (g 3010100)) (pg 3010101 16 5 0x8441188261898622db1)) (s 6 0 (pg 3010110 16 4 0x11213212724e483a) (pg 3010111 32 6 0x410810c20421030842061080ca0d10d01941876d18419da))))) (s 2 0 (s 4 0 (s 5 0 (s 6 0 (s 0 2 (fL 2100000) (fL 3100000)) (g 3100001)) (s 6 0 (s 0 2 (g 2100010) (g 3100010)) (raw 1 32 13 0xa5c2970dd052e1ba0a5c37419809c037419809c04401a00cc04e02200d006602701100680300110068030010006002000c004001))) (s 5 0 (s 6 0 (s 0 2 (g 2100100) (g 3100100)) (raw 1 32 13 0x8c42310bb046217608c4330176084033017608804201980b004402100cc058022010806002c011006002c010006002000c004001)) (s 6 0 (s 0 2 (pg 2100110 12 4 0x111125119476) (pg 3100110 16 4 0x1111223119227658)) (pg 3100111 32 5 0x842110861090a211c2529c2e1294e170876fe31)))) (s 4 0 (s 5 0 (s 6 0 (s 0 2 (fL 2110000) (fL 3110000)) (s 0 2 (pg 2110001 12 4 0x11111142323a) (pg 3110001 16 3 0x2492524d39a6))) (s 6 0 (s 0 2 (pg 2110010 12 3 0x2492622ae) (raw 2 32 11 0xc30c31041862704106189c1041e03404e0820f01a02804e0780d01802803c0680c0140200300500800c01001)) (s 0 2 (pg 2110011 24 5 0x8421084820884331085605051a8f1) (pg 3110011 32 5 0x84210844210442190442142b0a0a351e22828d4)))) (s 5 0 (s 6 0 (s 0 2 (raw 2 24 10 0xa514a370a52106e1083c0dc2c0841e0581403c0c02c0a018050100300801) (fL 3110100)) (s 0 2 (pg 2110101 24 5 0x84210848108c431206151c8530a31) (pg 3110101 32 5 0x8421084420846218846184c4390a61446e42984))) (s 6 0 (s 0 2 (pg 2110110 24 4 0x11111141112524436583551c) (pg 3110110 32 5 0x842108442084222884220cc1220652858a8194a)) (s 0 2 (pg 2110111 48 6 0x410410411010410820c21040c11451c10c514108a1d121408b3491512094018856ac2a2) (pg 3110111 64 7 0x20408102041020204082040c10204101810a04207020c2850208507063810614281040e34485222049002882842c6890a4440915160a20a)))))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c330 : C 2001000 3012111 := ⟨s 2 0 (s 4 0 (s 5 0 (s 6 0 (s 3 1 (s 0 2 (g 2001000) (g 3001000)) (g 3002000)) (pg 3002001 12 4 0x1123163b6f7c)) (s 6 0 (s 3 1 (raw 1 16 10 0xb616c2d86816c380d01c0680e0340801c0400801) (pg 3002010 12 5 0x84430942c15464)) (pg 3002011 24 6 0x4108304504324218f0c43171c63d1b8e651))) (s 5 0 (s 6 0 (pg 3002100 12 5 0x844308c68340a7) (pg 3002101 24 6 0x410830430c314618a1473092ca5514a126a)) (s 6 0 (raw 1 48 16 0xdaf86d7c36be1f481b5f13e810d80fa409f4086c07d204fa0478043603e902d8027d0268023c021b0188016c0134011e00c400b6009a008f00680062005b0058004d003800340031002c001c001a0016000e000d000b00080007000400020001) (pg 3002111 48 7 0x204103020c10106142020c28283083048b061c30f221c59c0a24c916059c0a24c913f42b0adb29559c4)))) (s 4 0 (s 5 0 (s 6 0 (s 3 1 (s 0 2 (g 2011000) (g 3011000)) (pg 3012000 12 4 0x112121246875)) (s 3 1 (raw 1 32 13 0x94c253094c3b8154094c3b815408c03b815408c04401dc0aa04602200e0050023011007002801100700280100070028010004001) (pg 3012001 24 5 0x84411044418d0609527609edac49e))) (s 6 0 (s 3 1 (pg 3011010 16 4 0x11212123166275c4) (pg 3012010 24 5 0x844110443098c239523224b539b4a)) (pg 3012011 48 7 0x2041010404103020c1860418085120c20906087860e1878b0c10f0c1c648871e51e1838c86951c7a5aa))) (s 5 0 (s 6 0 (s 3 1 (s 0 2 (pg 2011100 12 3 0x2514cbcb7) (pg 3011100 16 4 0x112121213626754b)) (pg 3012100 24 5 0x8441104411984639485305c75a99e)) (raw 1 96 19 0xb2f70b2f70b2f711e58199102cbdc4796082280cc88150e023cb04114066440a8701474023cb04114074e00d040199102a1c051d0094c010d80208a03a70068200c080150e028e804a60086c00f5001d3803410060400bb001474025300436007a800ee001d3803410060400bb0015400268004a60086c00f5001dc003700062000c080176002a8004d0008c000f5001dc003700062000bb0015400268004600088000ee001b8003100058000aa0013400230004400070000dc00188002c000500008c00110001c0002c0005000088000e00016000280004000070000a00010000100001)) (s 6 0 (s 3 1 (pg 3011110 32 5 0x844110441104c2208e522061494eb1b4d450d7c) (pg 3012110 48 6 0x410810810810811821021c51050c30491472c31c61942832dc39864f5065b8547c0f8de)) (pg 3012111 96 8 0x10102010201020102010303020402060105040503030109030207080303070606090b0604030b100c0509180111070f14061620180a0b0730020d150e1e13211715152b230d14163f331a19111c154d1b272e542379422c07776634325a2a9a)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c382 : C 2101000 3102111 := ⟨s 4 0 (s 5 0 (s 6 0 (s 3 1 (s 0 2 (raw 2 12 7 0xa8a8e151c30386080c101) (fL 3101000)) (s 0 2 (g 2102000) (pg 3102000 12 3 0x24944c5dc))) (s 3 1 (s 0 2 (pg 2101001 12 3 0x24946a73e) (pg 3101001 16 4 0x1111211423434689)) (pg 3102001 24 5 0x84211042410c83219071159071231))) (s 6 0 (s 3 1 (s 0 2 (pg 2101010 12 3 0x2494693ea) (raw 2 32 12 0x8884442d822216c1381110b60a809c06805b05404e03803402a02701c01a01801500e00d00c008007006004003002001)) (s 0 2 (pg 2102010 18 5 0x2108441284272896338f46) (pg 3102010 24 5 0x842110424084e31096338c9631ce6))) (s 3 1 (pg 3101011 32 5 0x842110424084641884628d21231463ac4f8d18e) (pg 3102011 48 6 0x410410810440410c40c20861431c204430a1871c408f44b24c38e211463552b477108a2)))) (s 5 0 (s 6 0 (s 3 1 (s 0 2 (raw 1 24 10 0xe71ce4d0e7268841504d1082c0a821070160540e0300b01c060100300801) (raw 2 32 11 0xe70e71341ce268420738a81342102c05409a1081c02c0540840e01802c0540700c0160200380600800c01001)) (s 0 2 (pg 2102100 18 5 0x210844120447098a91162b) (pg 3102100 24 4 0x1111211312712459257ab74a))) (s 3 1 (s 0 2 (pg 2101101 24 5 0x84211048110c813142811de249e51) (pg 3101101 32 5 0x84211042308864088850a0472a849391d16924e)) (pg 3102101 48 6 0x410410810430420c404210504808508528224710a1113442c73932486c769e3b1452436))) (s 6 0 (s 3 1 (s 0 2 (pg 2101110 24 4 0x1111214111714256328eb167) (pg 3101110 32 5 0x8421104230842708842298624114b098836f16b)) (pg 3102110 48 6 0x410410810430410470420821460c214310a2c11840c719c2c41c230e3a3849348384d1c)) (s 3 1 (pg 3101111 64 7 0x2040810404083020408308041020414085060838108281090218203160878d081c5821838291222839a1234b045a1c5222a34a0e8c3c5ac) (pg 3102111 96 7 0x2040810404083020408308041020414085060828202105021204304061c2021e34207081c10c1c14488222839a123440e08b438a2440a8d2839f871e2c81c2a6998e2954c9a50718cd1c78b20c48c8e688ce331)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c432 : C 2111000 3112011 := ⟨s 5 0 (s 6 0 (s 3 1 (s 0 2 (fL 2111000) (fL 3111000)) (s 0 2 (pg 2112000 18 3 0x92492d234f57f) (pg 3112000 24 4 0x11111111222151342552774a))) (s 3 1 (s 0 2 (raw 2 48 13 0xdf237c92986f92ca12987f82ca12987f83b81a40b285501fe0ee069033015408c03b81a40cc05502a011808803c01980a804602200f007002a014008803c01c00c005001c00c005002000c004001) (raw 2 64 14 0xdf21be44a60df22ca094c1fe06f916504a60ff03b80d202ca0aa025307f81dc0690198059415404600ff03b80d203300aa02a008c022007801dc06901980550150046011003c00e003300a8028008c022007801c00600150050011003c00e003000a0020007001800500100030008001)) (s 0 2 (pg 2112001 36 5 0x84210842310822184e2204e712502705a41baa7be906) (pg 3112001 48 5 0x8421084211084110c2320881288e229102705a41b83021ea2d20dc3ab2e)))) (s 6 0 (s 3 1 (s 0 2 (raw 2 48 13 0xaaa2aa8e385552220e386182220e3869030c16c08884101a40c305b0270118082034816c0a804e0230104078034015009c04601e00e006802a014007803801a00c005001c00c005002000c004001) (raw 2 64 14 0xaaa155438e0aaa222071c1860555111038e0d2030c0b6022208201c7069018605b0138046011104100d2030c0b602a009c023008201e006901a005b015004e011804100f003800d002a00a0027008c01e007001a0060015005000f003800d003000a0020007001800500100030008001)) (s 0 2 (pg 2112010 36 5 0x84210842310421284a21148338d052a0c739f2a3a74d) (pg 3112010 48 6 0x410410410410820410450430820851010870c41051481871c604f28a1c930e3413a33cd))) (s 3 1 (s 0 2 (pg 2111011 48 5 0x8421084231042110c251088120d21414624182658dcb541cc6a4cb8c4ad) (pg 3111011 64 6 0x410410410410820410420c10c20821011010890441050c22060462c204e04a18440c08c34918b45114d1e07111da48c)) (pg 3112011 96 7 0x20408102040810408081020818106081020804201041c101081028304203010c1c202023808a0c10389180860d022030b221c5051a1c712384439a04406161a54714146950754688a21c1d6b50eb0d2a38a240d))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c462 : C 2111100 3112101 := ⟨s 6 0 (s 3 1 (s 0 2 (raw 2 48 13 0x9062418c084831ce0c085281ce0d2060429413407383701a40a504d023010806e034815009a04602100f006e02c015008c04201e00e005802a014007803801800b005001c00c005002000c004001) (fL 3111100)) (s 0 2 (pg 2112100 36 5 0x842108423084412842610c47114c5310e771cb641ceb) (pg 3112100 48 5 0x8421084211042209421110431144229824310e7228e5531073ac7c7296e))) (s 3 1 (s 0 2 (pg 2111101 48 5 0x8421084230844110c213086109c47214c211ce188ca96a1cb2c62652cf1) (pg 3111101 64 5 0x84210842110422088610888218425108e4090c211ce11b86548584239631462652cf14c3965462b)) (pg 3112101 96 7 0x20408102040810404082020818102082020604085040828208042060408387020c504061448118102070e2c1822224406142c387142480e1c58511222c3901850b0e1c50e96361caac2888a8d2cfc3d41644e28)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c475 : C 2111110 3112111 := ⟨s 6 0 (s 3 1 (s 0 2 (pg 2111110 48 5 0x8421084230842109421208431106240ca5090e131dc5a0903589316bd4b) (raw 2 128 17 0xea9c3aa7138d0754e2eec138d086103aa717760aaa04e34241810c207d202eec16580aaa04e34241810c207d2038e01ad00c0805dd82cb0155409060444021840fa40738038e01ad00c30060402cb015540a500483023c0111007d2039c01c700d680690030c018100b60059602940134008f00444020800e70071c037001ad00d2006180302016c00a5004e00268011e008c004440210010400738037001a400c3005b002a0014a009c004d0023c011800840041001e000dc006900340016c00b00054002700134008c00420020800f000700037001a000b00054002800138008c0042001e000e0006800300016000a80050001e000e0006800300016000a00040001c000c000500020000c00040001)) (s 0 2 (pg 2112110 72 6 0x410410410430410410450411020830840c21430c51411070461c71c550220310708944d04e28b38f34d20e5a25457896877311da431) (pg 3112110 96 6 0x410410410410810410411410420820830840420850c30441411070461031c604528a0880c41c224338d04e28b38f1091c620e1128951427092cf1dc7931da41c557dcd1e32bc4b4))) (s 3 1 (s 0 2 (pg 2111111 96 7 0x204081020408302040810208181021010206040840608381061428104083810c0430b061448b042018b042428c0a204861404507221468d2c585110e285853c2468d0e391241e2cbc106cc0a12c2a71a34385c2) (pg 3111111 128 7 0x204081020408104040810204103020410204081810210082041c083021028104083810c0418316080851204502081018b042418218144090c2808a0e44284121c31608485110e28585243048b043438e4428d0f165caac06451011a50b0a7848d1a1c2c8b127206912c2d1f716193bf)) (pg 3112111 192 8 0x10101010101010102010101010102030101020202020301010401020205020103010405010202070106010303070402010509010a020404030407020903020c05080108060a010a07070a0504090706080e04120a11070a0b0502100c090b020d070e0e140a13070f0b1007151517031122010d070d160a3507121a1a0e0b111c15133a0e0d11160b150e54230b06273f02281a2c070d3931323411231c1629312a26690b1c1a22424633443146222b234b3304503f4d0e5b315111648a4664)),by decide +kernel⟩
theorem c461 : C 2111100 3112111 := j 5 0 c462 c475 (by decide +kernel)
theorem c431 : C 2111000 3112111 := j 4 0 c432 c461 (by decide +kernel)
theorem c381 : C 2101000 3112111 := j 2 0 c382 c431 (by decide +kernel)
theorem c329 : C 2001000 3112111 := j 1 0 c330 c381 (by decide +kernel)
theorem c241 : C 2000000 3112111 := j 3 0 c242 c329 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c489 : C 2020000 3130111 := ⟨s 1 0 (s 4 0 (s 5 0 (s 6 0 (s 0 2 (g 2030000) (g 3030000)) (pg 3030001 16 5 0x8441188e32a4ca945f9)) (s 6 0 (raw 1 32 14 0xcb2196432c8a2819645140fa028a08201f4051410403e80c8020807d01a0064010403400c80280068019005000d002800800140040008001) (pg 3030011 32 7 0x204101060818406140880c2810d06447842a143223c54e8a823ea91))) (s 5 0 (s 6 0 (raw 1 32 14 0xabe157c2af8898157c44c0fa022607d01b8044c0fa03700c801f406e019005800dc03200b00280064016005000b002800800140040008001) (pg 3030101 32 7 0x204101060808606081890c103051a4418c143c5a22234a1e3305133)) (s 6 0 (pg 3030110 32 6 0x410810c20421c20c13841820ca5cc1063c537951e28f2e7) (pg 3030111 64 8 0x10102010302010204030203010806040602030a0311030c04060f0506071b110d14011d0a0f0b270f22330f023a141e164e1e2321662233416405279c4b3742)))) (s 4 0 (s 5 0 (s 6 0 (s 0 2 (s 2 2 (g 2120000) (pg 2130000 12 3 0x24926276d)) (s 2 2 (raw 2 24 10 0x9612c320961e06412c3c0c828078190601403c0c02808018050100300801) (pg 3130000 16 4 0x11111122235415aa))) (s 0 2 (pg 2130001 24 5 0x84210848218865292014a0ea78af9) (pg 3130001 32 5 0x84210844210c43204a43282941d4f148ab753c4))) (s 6 0 (s 0 2 (pg 2130010 24 5 0x842108482088a50912b120aa1db25) (s 2 2 (pg 3120010 24 4 0x111111222125411491a285a3) (pg 3130010 32 6 0x410410410820810851010442412822052835844051541a7))) (s 0 2 (pg 2130011 48 6 0x4104104110204208314110414b0412050c70c73c25c550639925174516864f8cf8d1e8a) (pg 3130011 64 7 0x204081020410204041020610081081028114040880a0c3830e3c10220142861c187190a1089d0a1540c1a3d18f24448ba142a8321a4631e)))) (s 5 0 (s 6 0 (s 0 2 (pg 2130100 24 5 0x84210848108ca21946b314a64e54f) (pg 3130100 32 5 0x842108442084651082519c86294c96b14a29e4f)) (s 0 2 (pg 2130101 48 7 0x2040810204201020c103040c283022830108143020e28782103c3921e148912078294327852202ca58a) (pg 3130101 64 7 0x2040810204102020418206081010a0c08608180840a18107140c6021028287083878522342103c1448b3278522028488f782940b4ef0a44))) (s 6 0 (s 0 2 (pg 2130110 48 6 0x410410411010410850830440c61460831450490d628f1422c718979978a3cb39916d3e7) (pg 3130110 64 6 0x410410410820410421420810440c60441820c514124328c1062851422c718978551e2842cb38c345b4f9cbf14796732)) (raw 1 256 23 0xde9090de909128c0c1bd2122c83504a30306f4848b20d4143bb0251818447b4076b380d17901641a82877604a30308e710111ed01dace035f48068bc80b69e01641a82877604738808ba60111ed0205f803b59c06d9200d7d201a2f202f7b005b4f00a7940143bb0239c4045d30088f68102fc01dace038fa006d9200d7d201a2f2031ce005ef600b69e015950029e5004c2c009218011ce2022e98040bf0080e800e3e801bee0036c9006be900cf30018e7002f7b005b4f00af50015950029e5004c2c0097f0012430022e98043080084d00102fc0203a0038fa006fb800db24019e60032c800639c00bdec015ea002b2a0055f000a794013ec002616004bf8009218011440021840042680080e800f3c001d380038fa006fb800cf30019c80032c800639c00b2c0015ea002b2a0055f000a5c0013ec002616004bf8009218011880022880043080084d00101d001e78003a70006fb800d68001a900033cc00672000cb2001770002cb00057a800abe0014b80028a0004fb00097f0011880022880044c00086100109a001fe0003cf00074e000dd0001ad000352000672000cb2001860002ee0005d8000b2c00157c00297000528000a280013ec0023c0004620008a2001130001fe0003e800079e000e9c001ba00035a0006a4000ce4001860002ee0005d8000b2c00154000297000528000a280012c00023c000462000898001040001fe0003e80006e8000dc0001ad000352000660000c30001770002ec000550000a50001450002700004b00008f0001130002100004100007f8000fa0001ba000370000660000c80001860002ec000550000a5000138000258000478000880001080002080003e8000780000dc0001a0000330000640000b00001540002700004b0000880001080002080003c00006e0000d0000198000320000580000a0000138000220000420000780000d0000190000300000580000a00001100001e0000340000600000b0000140000200000300000500000800000c00001000001)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c543 : C 2021000 3032111 := ⟨s 4 0 (s 5 0 (s 6 0 (s 3 1 (s 0 2 (pg 2031000 12 4 0x11212346537f) (pg 3031000 16 4 0x1121212465375a6e)) (raw 1 48 16 0xbf685fb42fda26481b5817ed13240dac099207a806d6057804c903e803d4036b02bc01f401ea0188015e011800fa00f500c800c400af008c007d00640062004600380032003100280023001c00190014000e000a000800070005000400020001)) (s 3 1 (pg 3031001 32 6 0x410810810840c314318114a18c08f3d318b11e15998c7bc) (pg 3032001 48 8 0x101020102010204030305030601050901060c020f0d0213060b041e0515042607051e3c0a2a21330e0a5f5514851119))) (s 6 0 (s 3 1 (raw 1 64 17 0xb1bc2c6f0b1bc471819640b1bc47181b580cb2047181c700dac0659028a011c6071c036b019640af0051401f400e3806d602d8015e00a28041001f400e3805b002bc0145008c0041001f400c8005b002bc01180082003e801a000c8005b002300104007000340019000a00046001c000d000640028000e0006800280010000700028001000040001) (pg 3032010 48 7 0x20410104041030218281041c28902082090a54382085428a461c7045a145145a6471c7e8c514ea3591c)) (pg 3032011 96 9 0x80404010100404030080c0605008080c01028240202020240602078180e020203c0c05030103c050383808150881c0a0a0a0b41e0a070704211068541c0a0a12c540d0f050386908864121a1507028692a88c621a3224c9c29110c8243446294aa4134918c434bb9dcb641))) (s 5 0 (s 6 0 (s 3 1 (pg 3031100 32 5 0x8441104411984319ca43142e3ad8a7bdd5cd3d9) (pg 3032100 48 7 0x20410104041010618103061c2840a042811c1c58a042878f1c54a8428642990a715230ec190a4e2e154)) (pg 3032101 96 8 0x10102010201020103030302030306010504050105010c020708030a020a09060b040e10050c09041412070519051c200a180b07210f240e0a270b2d15401430163f11193c111c144e165a23544219602c7e2232783723a51f2cb446a84d37e1)) (s 6 0 (s 3 1 (pg 3031110 64 7 0x2041010404101040430206041070a1030206044850e2c1890818785140c5950e48a1e143c2862c44c8e2adc7ad2878b2c44c878d55a51da) (pg 3032110 96 8 0x1010201020102010201060203010207050405010203010905070b03070204060f050a030b15070e041419050a0f05061611190e1507300f230a14130b162c150d320f0d2a69234614014d162c51311a4b191e6e557d4669232a9a2c4baf6234)) (pg 3032111 192 9 0x80404010100404010100406030100c0202030040a04028040403008240602038200603038080806048180a060200c16100281c0a0902050021103814140f028182c11078281c0a0581c420f010342a0e05050260b0b05c2a1506878280f068502c3f08864121a0c8443814009342c05138b846310d02484190f1085807270a44432090d06437118a8f61f1602882691984cc434091346e6e399a41c5b20948886425904c86e4d284aa3e36208fa5533098d25b46268dc1961b995e3f5b2085a77a801d1f4a6e08e234255552083f5dc4cc64c6973a6831))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c572 : C 2121000 3132001 := ⟨s 6 0 (s 3 1 (s 0 2 (s 2 2 (raw 2 36 12 0x83441a2bc20d1a415e12c0d20af09608c06906405404b04603c03202a02301e01c01901501400f00e00c00a007006005004003002001) (pg 2131000 24 5 0x842108423108250906229d0a51530)) (s 2 2 (fL 3121000) (pg 3131000 32 5 0x8421084211084128461188a5120c4515302bcaf))) (s 0 2 (pg 2132000 36 6 0x410410410430820450440c21471c128a1493821543c70d954e8c5) (pg 3132000 48 6 0x410410410410820811410c10c214508704610a14938214f14f1c34875442a315e386c99))) (s 3 1 (s 0 2 (pg 2131001 48 6 0x410410410430820420c11030840472012480852413c20ce18f29415d19c305b682874ad) (raw 1 128 19 0xae510ae510e86c15ca222dd03a1b0639c0ae51116e81d0d831ce05cf80a410116e8213403a1b06f900c738173e0290404fb008b74109a01be4036b00639c0b9f01482027d804a60084d0106801be4036b006a400bb80173e02ca00520809f60129802134041a007f800df201b580352005dc00b28015e0027d804a60083400ff001f4003b8006d600d4801a4002ee0059400af0015400258004a60083400ff001f4003b8006a400d200198002ee0059400af001540025800460007f800fa001dc003480066000c80015e002a80054000960011800220003e80078000ee001a4003300064000aa0015000258004600088000f0001c0003300064000a80014000230004400078000e000190003000054000a000110001e0003800060000a000100001c000300005000080000c000100001)) (s 0 2 (pg 2132001 72 7 0x20408102040830408082060420304100870e0408910082890234102063830f0e0ca052a2031c0e142a70ca050724b42b31c2850f7e1f48e2a3e99133a541e) (pg 3132001 96 7 0x20408102040810408101040c083020c1040214107020428410082890234102063808516103832408295081031c0e142991c1940a0e48890181598e14287bf0e168141c547d30e28ccd3850a1efc391b2fa7151e))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c591 : C 2121010 3132011 := ⟨s 6 0 (s 3 1 (s 0 2 (pg 2131010 48 6 0x410410410430810411411010821440c808814514318724550528a1931cd3e828d6d964e) (s 2 2 (pg 3121010 48 4 0x1111111122111513112254128244555367941faaa6c77d5a) (pg 3131010 64 6 0x4104104104108204104504304108214404220210414514318724404f14528a18c1c73452a828d1d430d64e2cf7a3b54))) (s 0 2 (pg 2132010 72 7 0x204081020408304040810a042010408284061c082101428506183870414a05141c186261c6811c8c28a1a54319323858f3c8d18a32555311ac918f3d7d1c1) (pg 3132010 96 7 0x20408102040810408081021408302041020a100820e0410408142850618387041008f0a1450706186070e34084148c28a1a1c7061834c8e163c11c468c5140a5550c4a3591c0e3cf3c468e08528c955462c4d41))) (s 3 1 (s 0 2 (pg 2131011 96 7 0x20408102040830404081040c08402081040210188020440506082830c04309040c7060a285061c1438d1218591181428d366478a0e1c58f3c1488d2a6050f2ac5b8d4a3921e8c6449a82b4f2a1b56a99349dfc8) (pg 3131011 128 8 0x10101010101010102020101010203010301010202040104010208010104040503020503060106090202010e01050506040a060c0205070d0504060b110c05050d07140c0d0f0a07070b0f120c05110d15180a0a05153105320d11140e0e161e3c0a19091a2a1719141e2a0d5555191a27231c482f0d414b32121123825a3c19)) (pg 3132011 192 9 0x8040201008040201010080201008080601018040202010100204008080e010080408040280c04050181802060380804020083802050281808070181818020281c1a01020100c0b0881c0a05028340e0e030301a0f0501c0e0b07808200c028441a1507028140a028545407028941a0d088501c0e0383c3c350382832090d0a82e050a0503c2a0691c1c2318804321a1388c382a0f0bc1a411488864120888cb6270514078191d8688269230c4620219064364e3f15046192f16c824108910c8462308d264e8488c64aa4116cee730c988c4044b0d93841)),by decide +kernel⟩
theorem c571 : C 2121000 3132011 := j 5 0 c572 c591 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c607 : C 2121100 3132101 := ⟨s 6 0 (s 3 1 (s 0 2 (pg 2131100 48 6 0x410410410430410811410430c20c21c218514610508740514f1c82842ca8ca2d3659216) (s 2 2 (pg 3121100 48 5 0x842108421104220942110462188a2118a12188511c8c2954c4288b19f2a) (pg 3131100 64 6 0x410410410410810420450410810c20c214208614110610508710c1452851c82842c31d928a2d338b1542165192a3516))) (s 0 2 (pg 2132100 72 7 0x204081020408302041010a0408306081820e082810a143040a0838e041428f0e20383082c5151c2858e0a649861058a19148d51c146470b4d214231e51bb2) (pg 3132100 96 6 0x410410410410810420450410810c20c21420850450441841421c42821452851c81c310b0c754428a2ce14e2c538621651928771459c29938b98c42ca233d4dcf8f1e14c9c5b7571))) (s 3 1 (s 0 2 (pg 2131101 96 7 0x20408102040830204101040c081060c10302043820c042050c08105041c08f040c2890c1c40a082c285184430a161c6052864416142839102291854a38c0a1e645a282a07220451b9932c45d53cc8b214755142) (pg 3131101 128 7 0x2040810204081040408202081810208083040c0810a0810602100840c08105041c083180818512042870810504160c1051834206142c38c0a245852820b0a141c881145c6051e58718143cc8b441482c28507220451b8f146588b22c0a1e64590a3aa885b7327220451b993246fcb37)) (pg 3132101 192 8 0x1010101010101010201010201020301010201030203010105020205010104010406020205020701030a020203050901050704040703040b0302050c090404060a0b07070505090b050e0608160a0a0711010a07100c050f160e0e0a0a0f0e0b0b1b0705102c14140e150d02143708070a19310b111c14141e1c161621150e2332220b37191c2a1a04284d21102232233f163723503c191f2c2c4246463133440746373733542319509a422044644669416e4dc62823323eb08437558c626688)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c623 : C 2121110 3132110 := ⟨s 3 1 (s 0 2 (pg 2131110 96 7 0x2040810204083020408102140810604102060820304181030a140840a080860e242851e14108061c202122838d1e28593143410b1c20885283858a0a7849a0e98c95085a70a503d19414b5091463999a62a8437) (pg 3131110 128 8 0x10101010101010102010101010105010102010102020302040102020602030104050104050201060403090401050a0505020803070402090307070d050a0a0b130a04090205060e08040d05140e0b0a051e090b0f072614051504161c10220a280f0d16140a2d0f1211230e331901312a082c0b91142d0a191e462814411942)) (s 0 2 (pg 2132110 144 8 0x101010101010103010101010105010103010202030204030205010203050501040502010607070205050f0502080304030402090a070d010e0a0b0e050a0d020b0806081105140e0b0a051e091a071c0a190e07041610310d0a280f140f140a2d2111230e330515311c0e083746311a410a37281e284d08194222465b0e1934622d0b77238c624d4623146e503fb631) (pg 3132110 192 8 0x101010101010101020101010101050101020101020203020401020205010203010405010405020106040307020401050a050502080304030402090307070d01040a0a0b0e050a0409020506080608040d05140e0b0a05021c090b0f071c0a14050e070416100c10150d0a280f0d070f140a2d0f1211230e33051401311c0e082c0b1531311a142d0a191e281e28143908194222461c3f0e190a2a622d0b1c104b238c6234194623146e503c034d6931103284444b4123931c3268794b5a16ee)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c630 : C 2121111 3132111 := ⟨s 3 1 (half 1 512 51051000 13 0xdf26d635539e6ce466472c98e7c165ddae7d68fb2c57aab2b57caaa52e29054749f64e366172fe94c490e44320c8e346222890c284d41a203afa47abbcf1e14e9c71c37ddbe4dac6b435219e6ce46593059810bbb5dc2e7d658b2857aaaf9554a5c520a8e94509f64bfa53120c8e34622289130888430a1350687f83e91e78f0a74e39c1c70df26e836b1ad0d4867232c9860c166042ee1760b2c5942bc157caaa52e2941474a284fb253120c8f0462228913088841a1fe0fa47d03cf1dc0e9c73838e1ba0dac6b43521a40ce46183021770bb05b02cb1650af055029714a0a284d025812988f046222611108344101fe0fa077039c1c70dd06e035a1a90d2066030c1810bb85d82d81650af055029414509c04d025811e08c044c22210808203fc1f40ee07383741b80d206603201860bb05b02bc1540a80528270134096047823011008404101f40f007703701a40d0066032016c0b005502a013809a04b023011008404101e00e006e03401980c805802a014009c046022010807803801a00c806002c01500a004401e00e006803001600a004001c00c005002000c004001) (pg 3132111 384 10 0x4010040100401004010080100401004010080300401008010040200803004010100100802014010040100c01010050040200805008010180100c0301c020080200405024010140500804010030100301002024030080501c0502001010040180a0040a01c07014050140402402014060200602004034050280a01c07028010280500810030050100b0080d01c0e0380a0280a0140e01c0402c0b04007014100540d02803044140380103407034020500a0b40801c0a020110241a0380b0441701414004130781c03808014110580b0540e08c31004190240b0182702819070020a01a0102801c0d0e40806410088100881204423070160a40e0640a0a8260f0190500b070100282207c231183304c310c4020c81201c1b0ac23050370cc0414023064031340e16c310403203c1111020110460144108c411481c0c81b134790a0230c8280586c1103e11815088551980d0646201c5b0108803836158460a0191546e0dc69118381dc3f2d805174200b43707822284af01c850288f0e4822903808c410d89a134a5140aa14104154af0fc4d0a8443344618c1a0c8c4038be4401c384370c45b140322a89b2bd5e1c08f17c7e1dcf5028ba1005a2a8d72bd6c02cff0511e1c8af231111c0463b8d93d54a12c555501123eb2065451f8312f488),by decide +kernel⟩
theorem c622 : C 2121110 3132111 := j 6 0 c623 c630 (by decide +kernel)
theorem c606 : C 2121100 3132111 := j 5 0 c607 c622 (by decide +kernel)
theorem c570 : C 2121000 3132111 := j 4 0 c571 c606 (by decide +kernel)
theorem c542 : C 2021000 3132111 := j 1 0 c543 c570 (by decide +kernel)
theorem c488 : C 2020000 3132111 := j 3 0 c489 c542 (by decide +kernel)
theorem c240 : C 2000000 3132111 := j 2 1 c241 c488 (by decide +kernel)
theorem c2 : C 0 3132111 := j 0 1 c3 c240 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c637 : C 200000 1310111 := ⟨s 0 0 (s 2 0 (s 4 0 (s 5 0 (g 300001) (g 300011)) (s 5 0 (g 300101) (pg 300111 16 6 0x4218208428618cc1268a8a2))) (s 4 0 (s 5 0 (g 310001) (pg 310011 16 6 0x4208410208a30618e520492)) (s 5 0 (pg 310101 16 6 0x4208408408a18c18478e912) (pg 310111 32 7 0x208104040810214183060c105141c489081430b0834895369c79242)))) (s 2 0 (s 4 0 (s 5 0 (s 6 0 (g 1300000) (g 1300001)) (s 6 0 (g 1300010) (pg 1300011 16 5 0x842319081404e560f18))) (s 5 0 (s 6 0 (g 1300100) (pg 1300101 16 6 0x410430c2181105181443321)) (s 6 0 (pg 1300110 16 4 0x1113322544166fcc) (pg 1300111 32 6 0x410430c208404410118114c0cc3150cf68a88b5cdd0b26d)))) (s 4 0 (s 5 0 (s 6 0 (s 1 2 (raw 2 12 7 0xb4b4f121e284860a0c101) (g 1310000)) (raw 1 32 13 0x8f723dcbf439617e87f839613208703fc15409904381980b405501b00cc05a02200f006c0240110078028012006002800c004001)) (s 6 0 (s 1 2 (pg 1210010 12 4 0x111213132384) (pg 1310010 16 4 0x1112131323813969)) (pg 1310011 32 5 0x842208c231082808c853186b69cac7b4b28e74d))) (s 5 0 (s 6 0 (s 1 2 (pg 1210100 12 4 0x111213114348) (pg 1310100 16 4 0x11121311434533c9)) (pg 1310101 32 5 0x842208c212082428c61598615cca91a3326162b)) (s 6 0 (raw 1 64 16 0x96d24b6932461e2a192310c20f150db60b9a0a0e086106db05cd05960507049203de035a02cb02be0252024901ef01ad0186015f014a0129011e010e00ea00c600c300a5008f008700820075006e0063005a004e0042004100370036002d00270021001e001b001a00160012000f000d000b000a000900060005000300020001) (pg 1310111 64 7 0x204082020c0810408101081008306042860c0c08a0230385120c4071a1440a1814888065c6951e405893054b904e348a41eccc098a9c6b2))))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c690 : C 400000 1710111 := ⟨s 0 0 (s 2 0 (s 4 0 (pg 700011 16 8 0x1020604040a0c0c1e242444166c6ccc) (pg 700111 32 9 0x8080c02010101406030303c12090681422110586c3627078cc662128944ea2d4ca64c6)) (s 4 0 (s 5 0 (pg 710001 16 8 0x102020406020a12061e0432125a0c96) (pg 710011 32 9 0x808040402008040a060180c0e080104012090a83416061806c363f1388424900d0dca2)) (s 5 0 (pg 710101 32 9 0x808040401010040a030300c040d0101c24090302c38060a8d8361210950243f0b230a2) (pg 710111 64 10 0x402008040080200802028060180601804028100100e048120200a030160201a0580c0a8360d818078241081813834038241f82c1d8341b8481686c318483a89c0a86c220f2211622714a3610e51252)))) (s 2 0 (s 4 0 (s 5 0 (s 6 0 (g 1700000) (pg 1700001 16 7 0x20408306200890e4419b2acc4d1)) (raw 1 64 20 0xebffe75fff4eaaa275551a38e122760de1e0d1c70913b08bda06f0f060d204a0a045ed0306902e9e0250502046018ae0174f011160102300f8a00c5700ac20088b0083a007c5005b2005610052e0041d00396002d9002be00297001e6001cb001ba0015f00132000f3000ea000dd000a2000990007500066000510004e000360003300027000220001b0001a00012000110000d0000900006000030000200001)) (s 5 0 (s 6 0 (pg 1700100 16 6 0x410430c21c414654c3d2fe4) (pg 1700101 32 8 0x1010103030206010405060111030c0f12033309190b2d360944551b4b2187a2)) (pg 1700111 64 9 0x8040203018080404008100801030040a0c0183018030900c1e1a05024320b0b834122b058245a171b834221b258848a270da04421b439154a2719945c263679d4a2f44798ca395))) (s 4 0 (s 5 0 (s 6 0 (pg 1710000 16 6 0x410420430450c90cf25b26d) (pg 1710001 32 7 0x204082020c0850404483082c303361028c424848892307a4c6d8d98)) (s 6 0 (pg 1710010 32 7 0x204082020c083040c40106243091634189363429b429c49ba29c7d1) (pg 1710011 64 8 0x10101020103010302020108010304050606030b0d0304050c0f0d05120908191a0d090c0f242d270f25111b184b4e271b242d6c8734412d6f335148e1ea7551))) (s 5 0 (s 6 0 (pg 1710100 32 7 0x204082020c081080c205060c609022c789122cc9b068569b36865d1) (pg 1710101 64 8 0x10101020103010104020104050303010b0603010b0f04050903081912090305110b2d0c0f1b09182c1f361b090f332187242d511b1137845da2511b2d996358)) (s 6 0 (pg 1710110 64 9 0x80402020080c02010100806040200406030301812010500418030482416070681410130187806240486c200b108544e0f0c0e4125a049b01a0e288c042631f9d45a4847870370e) (pg 1710111 128 9 0x80402020080c0201010080401020100203018040a060300c020a008300604028240608038340a0805024060508820061706824180f0802c12180a85c200f0c034221b0483c6618049144e0d070905a301086c22371f8d02230169204e331a870362d4c92036583b9d44e2a0b9550e014798ca23352af538334821db0754ca7ca85143c4176d828c22cb5f3ab0dff95))))),by decide +kernel⟩
theorem c636 : C 200000 1710111 := j 1 3 c637 c690 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c731 : C 201000 312111 := ⟨s 2 0 (s 4 0 (s 5 0 (s 6 0 (g 302000) (pg 302001 12 6 0x4210220419608ce1c)) (raw 1 48 19 0x8ec3e5f2d4519487ee70afb610cbc1b3182a4d03a9205d3c0b32812210191a0270c04cc807c500eee0182c02958042f0068200ccc014b8027d00396006e400b28015f0022200374005e8009900126001dc003a8005b0007e000cc001880027000360005400088000d000120001c000180001)) (s 5 0 (s 6 0 (pg 302100 12 5 0x8882128c6839d6) (pg 302101 24 7 0x20820204182060c4010c1c58a1c0c8812a84f2a12)) (raw 1 96 22 0xc44d5505bc71c0b0c573ed11d87c3c6690b8c142564107453c17cb505088c1006503d95c0c76b028ca408a0f01fb9c06b6101a64c057db0155dc0521d010cbc0427900e3640366300b81402a4d008f2c0233100752401c7d006d7c0174f005994013b9004bcc01221003d5c00f1500323400bbb00270c009990025fc0081f001f1400777001a4c0065100182c0052b001474005070010bc003e9000d0400333000ad4002970009f40023100086c001cb0006e4001ad0005940015f0004a40011100039c000dd0002f4000bb0002640009300023c000770001d40006300016c0004d0000fc000330000c4000270000840001b000054000110000340000b0000240000700000c00001))) (s 4 0 (s 5 0 (s 6 0 (pg 312000 12 4 0x122226668a4e) (pg 312001 24 6 0x4208208608418828408c5943903069382bc)) (s 6 0 (pg 312010 24 6 0x4208208408618810610e09a38c48ca86c9c) (pg 312011 48 7 0x208102041010208184040c1010c045030e180880c0c9031a302892a481aa0e09f852a3520f361dc3f22))) (s 5 0 (s 6 0 (pg 312100 24 6 0x4208208210618608a10620e58678c498a8e) (pg 312101 48 7 0x208102040820208183021410104103840e0c3880c0c30b02543852a24a8e382491616458951e899857e)) (s 6 0 (pg 312110 48 7 0x20810204081020c183020818206100860e101861210109180c9071c3049222583072858b9a382c52a7e) (pg 312111 96 9 0x8080402010080402010100c06010100c04010101002060200c08030300410040100c0c0b0080c1a0503814120c04848060e0b0180e0209058160c028541a0f058281e1b038cc0a1c1184432420581c2a3c0f88c4224078fc4e2d108785a4406854c4373196c1c3325b1842)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c759 : C 1201000 1302111 := ⟨s 4 0 (s 5 0 (s 6 0 (s 3 1 (s 1 2 (g 1201000) (g 1301000)) (pg 1302000 12 4 0x1113125436f7)) (s 3 1 (pg 1301001 16 4 0x1113125313678939) (pg 1302001 24 6 0x410430421430431872070832631111d51a4))) (s 6 0 (s 3 1 (pg 1301010 16 4 0x111312414351c3c9) (pg 1302010 24 6 0x410430421011031413031c524f3474c9563)) (raw 1 96 20 0x8ec3e4761f2f96a17cb5146520fdce0afb60a3290865e07ee706cc6057db0549a0432f03a920366302e9e02cca02a4d0244201d490191a0174f0166501386013320122100f8a00eee00c8d00c1600a56009c3009990085e007c50077700682006660060b0052e0052b004fa0042f00396003720034100333002ca002be002970027d00222001cb001ba001b90017a001650015f001320012600111000ee000ea000dd000bd000b600099000930007e000770007500066000620005b0004e0003f0003600033000310002a00027000220001b0001a0001500012000110000e0000d000090000700006000030000200001))) (s 5 0 (s 6 0 (s 3 1 (pg 1301100 16 4 0x11131223431569c9) (pg 1302100 24 5 0x84230884320c25324e548d750eea7)) (raw 1 96 19 0xf19a4f19a54223142232283c35b0857db08a0f0e3641ad842e05057db08f2c0ea481c6c82e0504ee40979811e581eae03a920646809dc81386025e6040f807ab80d260194403234052b00a3a0138602178040f8069300d040194402b50052b00a3a01188021b0042f0072c00dc801a0802ca0056a0094801188021b0039c0072c00dc8017a002ec005940099001290024c003b80073800c60017a002ec004d0009900126001f8003b80066000c6001880026800420007e000d8001980031000540008800108001b0002c000540009000110001c0002c0004800070000c0000c000100001)) (s 6 0 (s 3 1 (pg 1301110 32 6 0x410430420820440c11011860cc2432c134848944b707261) (pg 1302110 48 7 0x204083020810202101810804306061c289062c08d0e04909221039c0e250834e344036c6d98c2b343b0)) (raw 1 192 23 0xc44d54c44d5505bc7105bc71c0b0c2b9f684761f078cd20e05861718282b9f684ac8208ec3e0f19a41d14f02f96a05c60a0a111812b208200ca03d95c07453c0c76b017cb5028ca405088c08a0f01006501fb9c03d95c06b6100d326018ed602bed80557700a43a01465202283c0432f0084f200fdce01c6c803663006b6100d32601702802bed80557700a934014874023cb00466200865e0109e401d490038fa0071b200daf801b31802e9e005c0a00b32801526802772004bcc009108011e5802331003d5c0078a800ea4801c7d0036be00646800bbb00174f002cca004ee4009c30013320025fc004bcc0091080103e001f14003d5c0078a800eee001a4c00328800646800c160017760029580051d000a0e001386002664004bf80085e00103e001f48003e2800777000d26001a0800333000651000c160015a80029700052b000a3a00141c0027d00046200086c0010bc001f48003960006e4000d68001a0800333000594000af80015a8002970004fa00094800118800222000436000738000e58001ba0003720006b4000bd0001760002ca00057c0009900012900024c000478000888000ee0001d400039c0006e8000c600017a0002ec0005b00009a00013200024c0004780007e0000ee0001d4000330000630000c400016c0002700004d0000840000fc0001b0000330000620000a80001380002200004200006c0000d00001600002a0000480000880000e00001a00002c0000480000700000c00000c00001000001))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c787 : C 1211000 1312011 := ⟨s 5 0 (s 6 0 (s 3 1 (s 1 2 (raw 2 24 10 0x9d93b3487e1a45a1183f0b42a08c1e0541203c0e0280901c060140300801) (pg 1311000 16 3 0x24a25185bcef)) (pg 1312000 24 5 0x8422084412046330ca7190a93d107)) (s 3 1 (pg 1311001 32 5 0x842208441204411986409c661a4ef2b06e3a651) (pg 1312001 48 6 0x410420410811010810c60c40470c40832473c52040ce1c930645355c1ca3d8309a95fd2))) (s 6 0 (s 3 1 (s 1 2 (pg 1211010 24 5 0x842208441184231948520c721150c) (pg 1311010 32 4 0x1112112131133513543399258c1ec945)) (pg 1312010 48 6 0x410420410810c10430c50431440c31052421483011c73091053231c63d82d90d55646cc)) (s 3 1 (pg 1311011 64 6 0x410420410810c10420431410c40440c31832421481c504b0cc08710549130718f2cd1113c384990654cd0d1339272a3) (pg 1312011 96 7 0x20408202041010604082020c2810610084060c2020624105101c2810e1018c041c205181888c0e1878b1a1038a1e0ca8c129031518cc08d087ca244e29187349c6153cd87313820dfe4504a54620d3e97846d9c))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c806 : C 1211100 1312111 := ⟨s 5 0 (s 6 0 (s 3 1 (s 1 2 (pg 1211100 24 4 0x1112112113133183273a8347) (pg 1311100 32 5 0x84220844108c23184a3188e34850321da931609)) (pg 1312100 48 6 0x410420410810430430c11430c21c31050480c41cd2011854093072d824c54e6580d23f0)) (s 3 1 (raw 1 128 19 0xac92cac92ce6191141e1cc32314e84cb308a0f0fb0418a742e050513609966106f81f608332205c0a0a758144d82772041be07ab80d890199103234057a80a75813b9023dc040f807ab80df201b1203498064680b9a015ea028e80483008f7010bc0207c03b10074e00df201a4c02fd005cd00ad401474025300483008c4010bc01ef003b10074e00e580181002fd0059400ad4013b00253004a4008c400ff001ef0039c0072c00c08017a002ec0059400a50013b00264004a40087000ff001dc0039c0069000c60017a002ec0055000a5001340026400438007e000ee001b8003480066000c600168002a8004d0008c00108001f800370006c000cc00168002a000460008800108001e0003600058000a80012000220003c00070000b00014000240003800060000a0000c000100001) (pg 1312101 96 7 0x2040820204101020c082020c085060c0810e0c2020604403081c40510041830a24389181808b0a441091854387143cc03122479b22103b8240ce051e74b21028df952a782bf629088a5b443ac428fb8e7f507ad))) (s 6 0 (s 3 1 (raw 1 128 19 0x83f7c83f7caff50d32615fea25b483aa7069930bff4144d825b4846620754e0c91817fe8289b04e3408cc40fff01e2a036240648c0bbb0138d0266404308081f00fff01e2a036d806c480bbb0173402aa80507009990120c02184040f807d200ec401b6c0333005cd00b2c015a802aa80507009240120c01f4803de0076200e3801ad003330060400b2c015f002b5004ec00948012480222003de0073800e3801ad0030c0060400bd0015f00294004ec00948011e00222004380075000e7001a4003180061800bd0016c00294004d0008f0010e00208003f00075000dc001a400318005b000b4001380026800460008400104001f800370006c000b40015000270004600084000f0001b0003400058000a800120001e0003800068000b00014000240003800060000a0000c000100001) (pg 1312110 96 7 0x20408202041010208081060c084020c182080c1840a04402021038118043810c1438908144040e2c8870c0c615062cc831a201921e54d870a9c60e0e702ac0e9c4a40ee048d288d8a730711ad173668fd03522a)) (raw 1 384 25 0xf560a93d582a5472b8c6226aa28e5719186e786d0e84311355164e9b0970068461b9e20b78e0e6f1906d0e842ebd14164e9b097006848b45820b78e0edf1207378c8381618192abc0baf450573ed0280fc8133ecc09168b04761f01f28b80f19a4076f890381618197e680c955e05c60a02b9f681592580a03f204f5060267d9812b20808ec3e0431ca020fdf00f945c078cd203a29e01b74700d5a98066a44032fcd017cb500b8c14056496029fd6014c5d00a111804f506025641011c3d0087f780431ca020fdf010065007b2b803a29e01cc3200dba3806ad4c034e04019a9100c76b005f2d402cbdc015fea00a7f58053174028ca401422300926d004738802387a01141e0088db0043fbc0200ca00fdce007b2b803a45801cc3200dff2006b610034e0401a64c00c76b00629d002f5f8016a9400b2f70057fa802bed80155dc00a43a0051948026598012da400926d004738802283c0111b600865e004279001fb9c00fb0400754e003a45801c6c800dff2006cc60035b0801a64c00c53a00619e002ffd0017bd800bd7e005c0a002d528015f6c00aaee00549a00290e80144d8009b64004cb30025b48012a98008f2c00466200219780109e400837c003f2a001f60800f1b800754e003a92001c7d000e364006d7c0036630019d7000cc8800648c0030cf0017fe800bdec005d3c002e05001665000a9340053ac00289b0013b90009c68004db20025e60012a9800910800479600233100106f8008228003ffc001f95000f5700078dc003c54001d49000e3e8006d7c0036240019e6000ceb800664400324600191a000c710005dd8002e9e001665000af500054380029d60013b90009c68004e180026640012fe00097980048840023dc00113a000861000411400207c000fff0007c50003d5c001e2a000eee0006f900036d8001b12000d26000679800328800191a000c7100060b0002eec001734000af50005550002a1c0014ac000a3a000507000270c00133200097f00048300023dc00114400089d000430800217800103e0007d20003e28001ddc000ec400074e00037c8001b6c000d260006820003330001944000c160005fa0002e680016f8000b2c00056a0002aa80014b8000a5600051d00028380013e800094c00049200024180011880008a20004360002178000fa40007bc0003b10001d38000e5800071c0003720001ad0000d0400066600030200017e8000b7c0005960002ca00015f0000ad400052e00027d00013b000094c0004a400024900011880008880004360001fe0000f780007a800039c0001cb0000e380006e80003720001ad0000c300006040002f40001760000b2800057c00029400013b00009900004a400024c00011e00008880004380001fe0000f500007700003a80001ce0000dd00006900003180001860000bd00005d80002d80001540000a500004d000026400012600008f00004380002080000fc00007700003a80001b80000d200006600003180001880000b600005a00002a800013800009a000046000021000010400007e00003700001b00000cc00006200002d000015000009c000046000022000010800007800003600001a00000b0000054000024000011000007800003800001a00000b000005000002400000e000006000002800000c000004000001)),by decide +kernel⟩
theorem c786 : C 1211000 1312111 := j 4 0 c787 c806 (by decide +kernel)
theorem c758 : C 1201000 1312111 := j 2 0 c759 c786 (by decide +kernel)
theorem c730 : C 201000 1312111 := j 0 0 c731 c758 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c822 : C 401000 712111 := ⟨s 2 0 (s 4 0 (s 5 0 (pg 702001 24 8 0x102040208040616020c12261c0624367254126ca268eefc) (pg 702011 48 10 0x4020100201004010060300a0080c0480a0680207006090200581e13806150121b046068421680e370123f0362a89a3484e3190e0aa940daf4289fe)) (s 5 0 (pg 702101 48 10 0x402010020080601006018100080c038040481407006088020a80c0d83c15012140160187e090680e8b43b80e0d8f0108125e86c4e0ae872ca0a8a2) (pg 702111 96 11 0x2008020020040080200400c0180300a0040300700401402009002030010030220040800500c03c0601b0060900300905002c0182301a03c0902d00e0741b81a0121b005807036154118210121a41382d06c1e8068150ae2942701b2880840a8511fe1a43181b2761d44398111e09c1f9053de1344e8514a65e43183f1e6bf49d9290a2))) (s 4 0 (s 5 0 (raw 1 96 24 0x8afd772e547d1bcc4b13db110f717f094419082d07069e5b0525d503f89d0316b302d62702b9ad0234c901b74701a29b0152df012b0101079100f20d00e88f00bc4300926d00913b008b890070f50063ab0057db0050af004d85003ec1003bcd0030cf003069002e83002ab70025a7002139001d49001ae50019d70014eb0013ef001045001023000f81000e3d000c8d000b130009c30008f700089d00088b0006f90006a500056100052b0004bf00042f0003b10003410002fd0002df0002d90002530002370001cb0001b900019500016500013b0000ff0000f50000f30000bd00009900009300008700007700006900005500005100003f00003300003100002d00002300001b00001500001100000f000009000007000005000003000001) (pg 712011 96 10 0x4020080200804008020100602004018040080c00810010060380c008100300609006068160080a0482a090060c024038041b0120282a068420181e0d80e1c06c048221b86c0a80c2a89a0d81e1f84e31812168a20a9505101a07066529441f824089dc738a21697a3aa88439e61f8eec0bcc138544cb74)) (s 5 0 (pg 712101 96 10 0x402008020080201002010060180202804008040200e01004038060381003006030160082a030020282a0482a07014090120902c058060706209006078440e82c0287e1503c1780e0d86c21042048544986c0485a330ae0586e0797a3f0b44682a288224898c318363f3724d04643a64828425285aa49dc) (pg 712111 192 12 0x100200200200200200200200200400600600200400600400200400800200c00400400600800600c00201000800400600c01600200601a00a00c00200a01201801202400601c01401800c00e00402402c01600601200a02a01a01e01600e00601e03600e03a02c00a03803401202203203c04801600e02a00c06c03e04604201203601e07e04e05a04202a01205a08801a02a0ae01606e01e0a809c01a01c0660960b40d804202a07e0240221220ba0d209a02c0360a205a17a0ea10e0c606e04610e07a11e04e07e0ee11c04214a05a1f809a13a04e0541321c21b206a2880c607e0f808206c06636622e2761ce0840a21e610e3b80b62be32a25214a0d232a16e35a0ea17a2ca3540c63de10e5e81ce3ae0ea0fc3965465168d611e13417a))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c838 : C 1401000 1702111 := ⟨s 4 0 (s 5 0 (s 6 0 (pg 1702000 24 7 0x204083020828406187870a24911385479b6ccea3f) (pg 1702001 48 8 0x10101030102050301030607080702030912110411071506091b3105330c33153f121b51930f683124993fbd3651d023)) (s 6 0 (pg 1702010 48 8 0x101010301020401040305010c030705090f030a071309150f14072d091e15391b3f2d3c1546411b5a3fab518c3187b4) (pg 1702011 96 10 0x40100403004020100100c0100c05004070140301c0200c0903c03028070100f00807054060241401c20034040141e0540c0b4060543f0041106c3c05446068270300f1680e0c42421c120fc8c0c4030cc511645b070233484e1d4240b50e0a8931b154104362f5a424c09264f342d11150699d8ea57c6c))) (s 5 0 (s 6 0 (pg 1702100 48 8 0x101010301020203040301050609070509030b0411011b1507081b09210c3303513f1518351c1b63249909bb38bd3f48) (pg 1702101 96 10 0x40100403004020080300c0100c01014060040801c0200c0900c0b0101100403044070540600408064020242101c050cc0302433044040fc1200c180d4160181b18c1503c680c40906c9901c2c030af038360244827c3104412145290fc2d4e0770701b145cb054840920d0a8a206cd8774930cc363cf7b)) (s 6 0 (pg 1702110 96 9 0x8040203008080402008100601020040c060181c0a090182c02030501c0212048440807040500e091080c121e0682006360d8cc18150c0d40e150d8ac70090d9684e18049b868191c2301a241f9213e151f945025b2686ca30e3a920374a4e12d51a4139b17ad8ee8fd7af3) (pg 1702111 192 11 0x2004008030020080100200200c00803002010008060020140180700400c048030160040180a00e0040180f00401c0880400c0040401400a0080481701400c0200503c034040030120b4030110080cc0600102200c0c03500e03c0301b0560680f00901803c2d00e0320600481b0a60d0090070580304600d02c038018330121202c84602a070088120a22042700d09a06c1202d1e80681504b0580700d8511f216c2083602a210121a404e1081500913206c6c10b1a402c1a0540660d8799831d409c738510d89148f04e0fc384420540a23cd7589a0ee30c5103f3181b137a7d0ea3183f01b396146d485b4360844e0fc1322896cbd316caf83a9343023cca26cf4fa3747517a))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c854 : C 1411000 1712011 := ⟨s 5 0 (s 6 0 (s 1 5 (pg 1512000 36 6 0x410420410811010c31831470c41491cb2481d524c3db561099615) (pg 1712000 48 7 0x204082020410108041830c0c28706102890e2c4880e5448c1e6caa10464c157e6d22d0935fe30d2e43f)) (pg 1712001 96 9 0x80402020080404010200404010181806040081c06040100c1207058100a080200c1c07048300c090404c2a1c02808140f0c030122a0a86c48120d81028390e08ca80f030785a1718890367e1f8e0326c1b144183c4408ca8697e0b4245a43915266c28de97aa825d114422)) (s 6 0 (pg 1712010 96 9 0x80402020080404010180402030181402030281006030201412020282006090081c0e0c048100a0c078500e060786012020c80c2a151206c180f120383e041c054242d039043606258247e1c119b0a224168ec622a2e831503f1b21c2ac328849c21b5e950d3440d364d887) (pg 1712011 192 10 0x40100402004010080100c0100402004030140100c040040400c030100200c0900805020030100500407010030300201c040140c018090200c01c0603c0b03404014020280f00c1503009090060540c03c240040d0101b01014090150480a08c07068270300f0181e0b409038310700806c6c0482207424050190ec3100c27030510303c0445b070230d81e1a415138750902d048051548706c2a24c540605140c410681c198571b03c12cb124c091d424088d1090b40cd11150692885a4ec3f3a95f0d0382f40f3fd951447e3b8cb3f048110afc24c3138544c905510b41dc6a84db906d5f1b066b7e1c267333f13b)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c864 : C 1411100 1712101 := ⟨s 6 0 (raw 1 192 24 0xb3de9a59ef4d3bf4de23f9521dfa6f19b21613fc4a11fca9105a0e0cd90b0bfdc609fe250890b2082d0706a96e05fee305735a05239e04485903ff4203abba0354b703453602dae602b9ad0291cf02560202387a01ffa101d5dd01d11e01b68a01a29b016d7301551601393e012b01011c3d01171200f3a200e88f00db4500c75600bd7e00bbf200aa8b009c9f009b0a00922e008b890079d100779a0071b200686a0063ab005ebf005df9005d0600556e005136004d85004917004272003f2a003ea6003bcd0038d90034350033ae0030ba002e83002ab700289b0027de0025e60022ce002139001f95001f53001f02001c7a001b120019d700185d00162600150e0014e20013ef0012f300116700113a00111600103e000f81000e3d000d89000d4a000ca2000b9a000b13000a87000a71000a5600097e00090600089d00088b00081f0007620006f60006a50006510005cd0005be0005b200056a00052b0004bf00048300046e0004360003de0003b100037b00037200032a0003020002df0002d90002b500027600025200023700021b0001ef0001ea0001e60001ce0001b900019500018100017a00014a00013b00012900012600010e0000f50000f30000e70000d20000c60000bd0000a50000a200009a00009300008700007e00006e00006900006300006200005a00005100004d00004600004200003f00003700003600003100002d00002a00002300002100001e00001b00001600001500001200000f00000e00000b00000a000009000007000006000005000003000002000001) (pg 1712101 192 10 0x4010040200401008010040300402004030040500c030040101c030100200c01020030100701004014080040300c05024070240c018010200301411008090301501c050080a03c1800c090240f06c11010070502404803060040140f074160181b004230fc1503c06078050a0170c40906c110282d144070b00c054230645e03836024480300f0b4570c4110485100c55050bd0fc2d0485a03c78114770701b0583b0cc1e21cf3054840903f1a44b4682a2881b01cd10902d21d0524c330d8f3024233703c8dcbd1dc464382d5a0cf59454144422c4441545a654fd7703f6306c2f53b3874e1f9e61441594c8c21d95),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c867 : C 1411110 1712111 := ⟨s 6 0 (pg 1712110 192 10 0x401004020040100801004020040100c03004040040300c020100300c0401401020020040401c0100c090040700406014070240401408010070200304407018030301500c090081900c0d020030480f0541b01c0503c180300e01c18010050b007054120242401c380240d0380608c28024270600904c230b40b0d0190e01503c2d0ec0d0902a0542c0700c03c840543f0d81b1b01516c4d06c270a8121a47806c751201b058231a4870849c068312a03f0b4872c4271b07e0fc84150240b58c0fc5b188a21442c4603f444e714434104b44ec4d46c5157cd8144421a53b654637504e24d34310bd21d9584c755117a) (pg 1712111 384 11 0x2004008020020040100100200800801004004018010080040180300200402003006010010030020200100100801c008030080140080700200c0180500e0080380400a0200200600202001805018014010060060300580a0060100280201403c0180d01000c0480901e0540301100801c0280f0300300080d00800c0c00400a03c0e80701e0180900900208c0381a03c0240600101c0180f00505002407019030024098080220281680b0680480381b0220300a80f0280641d80d02c038018270180241601c01803c1681108c0540e0110240d80d8030aa0500a84e01a1340d8240060a8090050aa03c3c0010340a82582c03806c0b0230300cc0f08704216c2081a038054288330480fc1683c0962c4138420540243a82403601c3e8540480b4438331a402c1a05400e0b01b0a20a2024118dc0780fc750271ce1441a0380121b82300f1fe0b42691b0061383f0e101a1dc2a0510841a4240440aa168ca8631341dc6184e0a80fc798410b01b05e8871681dc352130ea3183f01b1ba2083605102a5dc6e08c10e6544c85b4360844e0fc02a210510a128a3cc0d8695282d0038b657c1d49a1811e62705401b29434816afd10e39d3e8d40123a8bd2a304e5947e0f318c0dc820d81983fc874bf252738b2a491d43f05ead9186420a223732a870b2e0b2d857c8f1342f41454b9862883cc1fc65528690cacbf396447288633a8bd01f98c2ec94de7ad90a24efde21c),by decide +kernel⟩
theorem c863 : C 1411100 1712111 := j 5 0 c864 c867 (by decide +kernel)
theorem c853 : C 1411000 1712111 := j 4 0 c854 c863 (by decide +kernel)
theorem c837 : C 1401000 1712111 := j 2 0 c838 c853 (by decide +kernel)
theorem c821 : C 401000 1712111 := j 0 0 c822 c837 (by decide +kernel)
theorem c729 : C 201000 1712111 := j 1 3 c730 c821 (by decide +kernel)
theorem c635 : C 200000 1712111 := j 3 0 c636 c729 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c872 : C 220000 1330111 := ⟨s 0 0 (s 4 0 (s 5 0 (raw 1 32 16 0xe01f4ab52cd318e70ef10d2f08f7084d04fb046502fd02a301cb01a9017700ff00e100990087007d0055004b0033002d001b00190011000f0009000500030001) (pg 330011 32 7 0x208104080810804303061c28520102892a3410f463461922fd3865a)) (s 5 0 (pg 330101 32 7 0x20810404101080418606085050e342890c2c98f142d39922490b95a) (pg 330111 64 9 0x8080404010080402040080c0603018080a050281c1204028100a06058101a0207828160e06830320207848420c1381828190f0dc28410512c0c2c1b9183a243a910144b220594a))) (s 4 0 (s 5 0 (s 6 0 (s 1 2 (pg 1230000 12 4 0x11121315375f) (pg 1330000 16 5 0x842208c2519c4379495)) (raw 1 64 17 0xe01f3807d2ad459a6255a8c73859a61de20d2f0639c23dc109a0778834bc13ec08f70465021340bf40546027d81194072c0352017e80bb8054601fe00e5807080352017700990043801fe00fa0070802a8013200960043801f400cc005a002a8012c006c00330019000b40044001e000d80064002400110007800280012000600028000c00040001)) (s 6 0 (s 1 2 (pg 1230010 24 5 0x842208c2310ce1224c57a86cda0b4) (pg 1330010 32 6 0x410420430430831c10432461442ca0cc6c81453ed789414)) (pg 1330011 64 8 0x101010201030103020201070101030405060501030b0a0307050c0f0805050f0311191a040910050f24131a180f23110809334b410d0c1b300f55443982142d))) (s 5 0 (s 6 0 (s 1 2 (pg 1230100 24 5 0x842208c2120c8328d852ad2f4adf9) (pg 1330100 32 6 0x410420430411031030830cc14404b24f24b3ca3cf85b654)) (pg 1330101 64 8 0x1010102010301010402010403020303010b050103010b090a050903080f0a0f030c05110b1b19050f051609182c01321909240f280b21514b0f3c1944113784)) (s 6 0 (pg 1330110 64 7 0x204082020c0810408184060408306183050804501120c609161c4050a2038f3c0cd89205028b1670295303d3955add1897064d8d472d0f5) (pg 1330111 128 9 0x80402020080c02010100804010200c02010180c02050301402030082802090181c0a09018200e08028141007018300a110400c2e04048400a0f0282c1609098142a170083c4604068201224078a01618048e01a0c0d834460f1e064103c088a01e730880c5a690609c30191b8dc5a5f0c88490732809d1014208a05a881612c30b01b9e05b18208cc128720be84875)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c902 : C 420000 730111 := ⟨s 4 0 (s 5 0 (pg 730001 32 10 0x40200804018020200204806060060102802812120120307807814088d80d8245a05a0f066a2064) (pg 730011 64 10 0x4020080401002008080080c018060380a0180408008028120a81a010120304606818078140887e1380c0d8243484e0d0141683c198f8208ea090640f86c9d8ea2703c438b44cae8619046e86c4b1fe)) (s 5 0 (pg 730101 64 11 0x20080100400401001008004018060060080500300401c06805012018058130120180500b04e03c050110240841c81b024078108160be0b40f0320020d8318ab06407c1b05a0c61088e8870b4258018a20dc2ed008961fe) (pg 730111 128 11 0x200801004004008010020100080300600c0180200a0140180200e024020050080140300b0080340100900c0280580e01a0300780a00403c0902101809c0301400e0480f02102c0501381a0140b40f0060580041b04603a0903a8120640280a836088058318420781d42701e0c808c2d01210800c5106e0c815c360821ba0d84b01e1c23302112918c2d0af8ea0b44b03490e06c478370093cc528961052886194500d1447082d2a34c8319131554a4)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c909 : C 1420000 1730111 := ⟨s 4 0 (s 5 0 (s 6 0 (pg 1730000 32 8 0x101010201030105030702030f0504150609230a0f0c3f120714691e2d24bd36) (pg 1730001 64 9 0x80402020080c0205010040e020181016050080c2a060201418170503c0609040dc24070283c48450f05032090d8614a360a83c5a282233cb43c2586ca248f79907c3f16a1cf0cc)) (s 6 0 (pg 1730010 64 8 0x101010201030103020307010103090605040b0a0303091b0805050f0c211e09090714371a180f0f2d246341191b1b153ca54e482d2d876ca782c34b51513fb4) (pg 1730011 128 10 0x40100402004030040300802004070040100c04014060140100c0b0280300c040140c03c080140503c03024080641a01009024070140f090130681803c0f050110200906c1812c410340c06c1b0540f0b42811039138340502d0b43c0cc1806c511205f208c309c24144130f8170a02d21c78330ab3a85b1043c21c872d099120511dc7c3611d61904514751b0f30e4ff1e0876556899201af91130cb465595))) (s 5 0 (s 6 0 (pg 1730100 64 8 0x101010201030101040304030203030c0504010b090609090b0f0a0f0c03211b1207140516212d1e2d2409372c5136153c0f4263875a8719531ba584f3a23fb4) (pg 1730101 128 10 0x401004020040300401010020040400c0200c030040b0140100c0102c09018040140900c0803c0a03c03024030141102c1b048070140f01416024180b001078140640906c0903c2802c21144360540f0b40f0642906c110dc8400c5a0f04b064021441b0b478084631609b1903e0fc2d21c2d12c7b134040cca563009438b43844b018771f05121c5544c634a5087452c5dc87654873857139c0c265ef6e2ec)) (s 6 0 (pg 1730110 128 10 0x4010040200403004010080200c0400c010040300c060180501001028010240300c090240b01c080140502007030030780306c09024070500502c0b070050541803c0f06015090090dc23024380641b0340e0543c03c210845403c3f1202d0b4480fc190dc1c06c8c0646906ca812c5109c2a0fcb40b46318c4d2bc2d2f45b1f48710446360bd12ca5150516904b4ec517e0e13cc754ed90230874a52939e0d) (pg 1730111 256 11 0x20040080200200c008010040080100100800c0080100600c0080500c014008030020280080900600c0200501200c040070100140280800e00c0480300a0440400302e0100480900e0140780501602c0481300a0540b80101e03c0a00401a0200481b01203c1400b0300241c00d01806c0680e02a03c1680f0320201081b0220a00783f0680440182d05a0f0060270300640103503806c1685f0320842401b0b0140138240a204c0a02a02e0a0168870020b0258180c6134020330f00b45e85b0820cc048870821185a0240ea120258060ee0a02a05110e1545d80d09618c6c051166154780750d83cc1c83c1861e04390911800c420e10904a47380c1325a0439b80fe44461899036654618d20e66a43615f1b00146e0122ca1e0f79951fe8c4138e1252a2079a191feb40a281a288b64558b44925a0cab1b348024c62a31b0345550fd370090e5c3832adfcd497d666924e585197e925e7cfb288fa41a288))),by decide +kernel⟩
theorem c901 : C 420000 1730111 := j 0 0 c902 c909 (by decide +kernel)
theorem c871 : C 220000 1730111 := j 1 3 c872 c901 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c926 : C 221000 332111 := ⟨s 4 0 (s 5 0 (s 6 0 (pg 332000 24 7 0x208102041830404205041c30f141430e0e485233c) (pg 332001 48 8 0x1020202020602040402080a04020c0c0a140e060a0c06160e24140a3c2a123210124246503c1e442a467e36643230fc)) (s 6 0 (pg 332010 48 8 0x1020202020402060402080406040e020a100e0c080a0c1c0e061e141c2a0a1a18420e463c34263c5438461e9664622a) (pg 332011 96 9 0x808040201010040202010040802018080206008140a0303818020302818060b0380c1a020501412150283406090c8200e02108780a15068183c0f0d81c2a23078c0220a1906430152d8383241078fc4e441408c14510a8fd2c1934838661e4b12d0e23770a896f02a9a0ea))) (s 5 0 (s 6 0 (pg 332100 48 8 0x102020202020406040206020a0406080c021606140a0c120a0e24060e1e16123c0a38361e0e88122a5a3246b41e4662) (pg 332101 96 9 0x8080402010080802020100406010280802020201802040380c0e030281806060281802120181c0a0a058242a090285010090903c0e0b088a012150787808150f0147e1b0788c3211038686e2d0a88466462685c502d2d0307e231b954ee51169a4963331851fe191f98d32)) (s 6 0 (pg 332110 96 10 0x40200802008020080201804008060080401804018080080a0080e020060300802808010120280e0181e0180e07002058120281a0600a0b00c038280780e0b8340981205814150060c8460781a1f01e1183e0902a0286e1682a020822700e268420f0462d812258463984e2d8be1686e190ba3a81e9607e) (pg 332111 192 10 0x4020080200802008020080401002018020100601002010080080a00808018080180c0080602808010060300a030020181a010060380a04802058120281a01812028280100c038040901e038160600a0a81a030120581407836018080a83c0281e0684608814078460c80c0580e0a80a1b83e0702a0203a1201e1f80e1005a0b8140f04605088068120607e1186e1e032070b6070660f05a1b86425824108a807828770220c87e060820b1322a8d00a8c0278fa0f06e118d22d91e210483b88c3494a5a0961509a62046501c2528683115e191325d88216878f51c019a10120fa2338e231fe6e8b61fa267d2ee2d14a))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c942 : C 1221000 1332011 := ⟨s 5 0 (s 6 0 (s 3 1 (s 1 2 (s 2 2 (pg 1221000 18 3 0x92894616e5bdd) (pg 1231000 24 5 0x84220844120463214a7195a72bdf4)) (pg 1331000 32 5 0x842208441204632086538ca449caf7d0297e5d5)) (raw 1 96 19 0xa17fca17fcd755102661aeaa2e24847c7081330b8921588823e383d860675c0bf681588824ea03d86072d80d2f019d702fda05208093a8113a01cb6034bc062700a56014820264804650089d00ec401b580313805be00a8c014ac0264804650083400ec401b90036b005dc00b7c0151802760041a007a800e1001b9002f4005dc00af0013b0024c00438007d000f5001c200348005e800af0012c0024c00438007e000fa001a400310005a0009600118001f8003600064000c400168002a0004600078000d800190002a0004800078000e00014000240003800060000a0000c000100001)) (s 3 1 (raw 1 128 20 0xc41b2620d9415e62738a20af31c03e15ca2139c50e01f0d12e0b8920ae510956a07d82074360689705c49059a604ab5045ba03ec103d8603a1b031ce02cd3029d6024ea022dd01ec301de201a5e0191a018e70173e014eb0148201275011ee0109a00ef100df200d2f00c8d00c4e00b9f00a41009f6008f7008ca0085e0084d00762006f9006d600627005fa00546004fb004a6004650042f0041a003b1003960036b00352002fd002ee002ca002a300276002530020d001fe001cb001c2001a90017a00177001650015e0013b001320010e000ff000fa000ee000e1000d2000bd000af000aa0009900096000870007e0007d0007700069000660005a000550004b000460003f0003600033000320002d0002a00023000220001e0001b000190001500012000110000f0000e0000a00009000070000600005000030000200001) (pg 1332001 96 8 0x101010201010201040102010304020304010703040101030907050a050804030e0601090c030311050e150f0d0705050f180c09230712032f1009091f140f46232d27150f0f44111907241b691536412332301b783c2d5b542369eb113f2d2d))) (s 6 0 (s 3 1 (s 1 2 (pg 1231010 48 6 0x410420410810c10430c40441440c314d08514330138c20111464734f3c9417a8a6593fc) (pg 1331010 64 7 0x204082020410106040830610081061420306142090414283180470c10042051e643870c3c78920501aa14640980631e058c553ad2864db0)) (pg 1332010 96 8 0x1010102010102010301010303040101030504030304010409020505030c0107070c080104050c03190707060f0f090b05140315150a190118030c330905232315272d070d191b210f4538071c231e4b4b2d3731311b0f6969320d7005871527)) (s 3 1 (pg 1331011 128 8 0x10101020101020103010102010304010103040104030305010309020505030705010b030c02060104050f0311050707060f0b0409040c050f0321090a19010612030c2311080504330f15270a23140d0c1b0c240f361f1923081b1e4b1522142d145533180fa5111c320d70051e693c27881144281914a25d4b69c33277383f) (pg 1332011 192 10 0x40100402004010080100c0100402004030100100403010010100300c040040100c09008050140301c0500407010030300201801010050300300c110140701c0603c0b01009010070140503c030540c0240a064010181200c0c08c10004080140407c1403c1509c0a08c070340d0301b0301503c0f0d80e0441901c1c0201b0784b054220502d050230c4010c0030600f1a43c0441c0c80d070540141e1a41509c27220110fc050a0190509b01c2a0cc4b0545430c321dc3808c1c094410f0870f06924c0326475118552808c0a0331509609c543f0692a8d01d4640449e3d4050ccbd03c7812e0d24c991548c4ec8c))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c964 : C 1221100 1332101 := ⟨s 6 0 (s 3 1 (s 1 2 (pg 1231100 48 6 0x410420410810430430c10c50c21c314520310508d24614f05810b29730f1936683d464a) (pg 1331100 64 7 0x2040820204101020c0830604182060c1070614201100c20504344860a3c0891e1058a1c2460f0c4ca052c48794320c3c11884f195891692)) (pg 1332100 96 8 0x101010201010201010301030301030203030207030401040108030405020d080106050f01090c03040b0a0e090c0f060e0514051303120f1419030738090c1c051e0e0b2c242d122a0f143732073f2d3c1c2f1e46621b190b540f5a2a21648c)) (s 3 1 (pg 1331101 128 8 0x101010201010201010301020103010302030301010703050103010803040502080509030305090601090f03010b05050c02090c0f06070c050f051609090f14071101030728190903210f0f190b2101232d1215240f053719192b110a2d3c1533031e23552229190b632d2d4b2143235514239a2e116c2d0fa54b44077d37a5) (pg 1332101 192 9 0x80402020080404010080c02020080c02030100c06010081c06040080406010400c0805010200a080080c06050481802090600c0601058140a0c01024180f0301c0e050283c0a1301824120f0a01c22010181c501004824061c0283c1e0e0582c4201118b424150a83c1e051b820221903890220a168f02a071600c3c23118c8440e0d8641654078b45a2a1084022431195428234d0b8223f168b41e8c0c86066440385462371ba940aaf1f85508092d1a4d2960c9358c210395540b42a8c8fc63180cd926911b714aaf57be866772321d69a42592132cc)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c974 : C 1221110 1332110 := ⟨s 3 1 (raw 1 256 23 0xce331cce331d12eed149eb6225dda3aea085ba4f0a4f5b12bed41fb9183aea086df920b749e13a358257da841fbe07ee460f46281b7e4831fce05e4340a930813a35824a86041fbe07a3140eff101a2f2032c1c063f9c0bc86815fea02ad8c054984092a181220a02153403ed78077f880e19601a64c0345e40658380c38201712402bfd4055b1809ff6012da4024414045d300875a010a9a01f6bc03aa700724200e19601a64c030e08060ae00bff401712402c6f0053ca00a26c013fec025b4804b32008cc401174c022470043ad007b0c00ea9c01d01003921006aa400c9180182b802ffd005a3c00b1bc014f280289b004e34009858012cc8024ea00466200891c0101d001ffe003d860078a800e80801bee003624006aa400d2f001923002eec005b6800b4780148200271a004d580099900130b0024ea0047180086100103e00203a003ffc0078a800f0a001bee0036d8006c4800d2f001964003138005dd800b9a0016da002af800555000a4100141c0026ac004cc8009060011c60023280043080081f000fa4001e78003c2800762000db6001b5800339000666000cb200189c002e6800596000ad400157c002aa800546000a0e00124800241800465000834000fa4001ef0003cf000762000e38001b580035a000672000ccc001810002ee000596000af80015a8002a30005140009d80012900024900044c000888001068001ef00039c00071c000e10001ad00030c000604000bd0001770002be000578000a50001450002760004a40008f0001130002220004380007d0000ea0001ce000384000690000c60001860002f40005b0000af00014a0002680004b00008f00010e0002080003f00007d0000ea0001b8000348000630000b60001680002700004d0000960001180002100004100007e0000dc0001b00003200005a0000a8000138000230000420000780000d80001a0000320000580000a80001200001e0000380000680000b0000140000240000380000600000a00000c00001000001) (pg 1332110 192 9 0x80402020080404010080802010180c020300804060301010060302004080104008020402808020c0081c02060281c100102014100401810160a0381c0c030603c0c030581428030102c1003090280a140086006070289c18090281c38050f0380e04118244807068642409068501e1418818421103870461e0782c621c178781e3718834481b07828162c1403cb42a04034186402a1c2a0e0c8d09a421e0b432234601c24631985462230a2bc5a214988c62103e9685a413224c380b7507842843c2315e7e0c09c48377aa32ae2a25a70eef520ad10e4b),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c977 : C 1221111 1332111 := ⟨half 1 768 804053250 15 0xdb25b31b5f4eb61d327a51b44be29dc383867b0575ffabded7afee24dc0ab69f6a96cd358deafb7588aabbd49aa79548768acd1369ff736ca659cb6996652ad655347c78f2d198a2e9c5ba891d0eb6197c279837d02fdf953ec17c6af619e373aa77524e86dd01392171f4e365b64b6be6cc6d549a51b3ae6644c9198e730cf60aebff57ed2f7b5d3cb81568f2cd35994b1bd5952b11549aa7954eb289b4ee49c6936ca6164bcc96652a9a4ea490c91091e5a33145ba891d06fa08a40747ff8fca9ec33d5c78dcf151de23a927404e5b1c7d37dc6d7cd891aa934bc6798ceb999132466468c7398e22fda5dd8ba7973e2db45a3cb3295ea2b2a5438a75948227724e349c3135626644c2c97f12f324ea490c91091ee238c44e8861109a208a40f880e8fff1f143d5c78a8f0a1de23bb872d8df71be436d86c48d2f1a4c33cc6590ca2191a31c46270c1617762e7c5cd0b6d15ea2af85550a8714ac290451d0a0e13ec270c4d58999132425fc48308f711c62328451089d10c22178426881f0fa41f143cf07850eee1d883a706f90db61b5834986820ce4199832c86510c4e182c2fd05cd0b7c16582b5055f0aaa1518297052b0a3a141c27d84fa09921298249048308ca11882288436085e10681f483de079e0ec41d38396071c0dc81b5835a06a40d0419c833306040bf417702df05960b2815f02b505460a5c145027d04ec094c129024904620898111021b041a07f80f781ea039c072c0e381c2037406e40d681a9030c06040bd017702ec05940af815e0294051409d81320252049808f01130222043807f80fa01ea03b807500e701c2037406900c6018602f405d80b6015e02a8052809a01320258049808f010e020803f007d00ee01d4037006900cc018c031005b00b40154027004d009601180210041007e00dc01b0033006400c4016802a004e008c0110021003c006c00d0019002c00540090011001e0038006800b001400240038006000a000c0010001,by decide +kernel⟩
theorem c973 : C 1221110 1332111 := j 6 0 c974 c977 (by decide +kernel)
theorem c963 : C 1221100 1332111 := j 5 0 c964 c973 (by decide +kernel)
theorem c941 : C 1221000 1332111 := j 4 0 c942 c963 (by decide +kernel)
theorem c925 : C 221000 1332111 := j 0 0 c926 c941 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c979 : C 421000 732111 := ⟨s 4 0 (s 5 0 (pg 732001 96 11 0x200801002004018010040080080400a0080080600c00c0100a00e00c0280600602c038120120040281e02a0240780a0100241081501c0a00d80301e0880a82307e06c168050320600d86307e0a83c03203e0241686607e1a4230770a221c0784b0901440891817a1f8b40190fa1e04393217a4ec691651e6654168e11b03cc19b482bc) (pg 732011 192 12 0x100200200200200400200200400400200800400600400200c00200a00600400600e00c00200600a00c00601600e00601a00401200200a01202a00a01a00601201e01401000e00404202a01200a02a01a00c03600601e03600e02a04601e04e01202201405a00a03203002a00c0aa01c03204c03601e07e04e02406403e0120460140a202a07e0d205a0320b801a01c06603c10e01e09609007e0240221dc0540960e40a205a0aa0d00ea06c0320fa0f00d203c1e607e0ee08c27610e09622804e0541320b42c006a05a15e0641b017a06c0665940fc1c20fa1b21e608208c1fe2702be1440962ee2d02760b40aa50817a2ca1a476232a1c23523260ea0fc39621c84024c41a12c51046e1441324a6c162f45462eeac81861a45fa75083a1ba)) (s 5 0 (pg 732101 192 12 0x100200200200200200400200400400200600200a00400200400800c00200400400e00600e00600a00c00600c00a00c00202400600c00200a01401601202a01200a01401401001202401e00e01600601c05001202400601e03c00802a01002c00a07e03601e03c00a03202200e03400206c05a02a04201205408c06403602e03e01205a0b401807e03001606e01e08c0ee0a205a0b401e09606602a09c0060221220dc03207e0c60360fc1a412c03207008a0aa04610e21c04817a09004214a05a1a40ee1ce00e1e610e21c05a1c213207e1d401206636606e22609617a1421100a22f44ec38409615019e1fe0d232a0aa5aa0d83740fa1b00c63de10e4ec2ca56a02a5b232a60415e54639617a57c036132a3214a6721c246e3c633017694c) (pg 732111 384 13 0x8008004002001000800400200100100080020030008008006002000800800800100280040040020018010006006000800c00a004001000c00c005003000400600d001000c00c001002802400200b004801401a003004801401400a001001800e002009003c00e00b001802400a015006801801200b003800c01e01b001801002a00800b001401e00d00d002402200a007807800a019003002c00e015002800406c01f007005400801d004806c01e03f003808002401b00b802802a009011802808800d004803007e01800580dc01e02d00c803809c00d00700cc03c02d01b808c01e04b009008402a03f007800c02209102e804403203f006010402c01b02880b40aa06800a818006c01901c011403c03701181a403c03d047809c03602403b811809002105280b410e04b015013413a027011801c13205a043829406803501682bc06403603180fc0f804101680240661b301b838006604b05e80900fa04602101441e604102303fc1ba05b01f844c01a0a202582a019e05a05281a427605a02a818835a07502881b02ca05503e83600c6181037021c32a0e103f039c08819303a81a402a1cb08706543de09c03b82bc41a096051023c1340bd0ba030c10e01b04c894c58c0a515002641c223703605dc1a40c605d8c441860d217e8a5c2220bd19c809c1ba10907087e04da10e0f784ec4d814508703fc24c5070af83cc22603121783fc2ee3b1241852832a4bf0a285782f42b5066114438e13b01f95846544bf2e687502ca20d313870835203d0d6873846e45c12486544386f9305891c3de78502d872c5466a50a211944ec252118a4cc49227647b9f146662374d581d452e2531b597a0e8e32a1658c08762)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c988 : C 1421000 1732001 := ⟨s 6 0 (s 1 5 (s 3 1 (pg 1531000 48 6 0x410420410811010c31020c51c314424714624f50124f30d3953d21d4b636436ed927abf) (pg 1532000 72 7 0x2040820204101080418308081850e0c20108243850c24407280448c063068e2a3c9020a50c15466419b482520446a9fad783de410eff4cb134456237e34fe)) (pg 1732000 96 9 0x80402020080404010200406030200806050380c0801020240e050302410070a004120c018301a0e0a83c240202850301511864061b120244804118a87e2d1b0181e3c2081c7e6925824a20a3106cd80c349f8628c43a88242d5a0515e155ecedc21b7987a4c51a2092777a)) (pg 1732001 192 10 0x401004020040100801010010080100c04008030100101c0301001004030240701406010050200400c0e018010240c00c03024080140e0540f03405008050140f0600c0242301c1200c1b050100240906c040500f0a81c08c2d09c0f0180f03c2d05c11064070901b1a4150d8090e019028320c01b06c510303c0b45b08c3108c6921c640442d0482d0b487050310cc4b0546c1448c2bc3f2881b2a04b0789624051144221547c090b421d111a4931a53b4607d0c8fa0ccbd21c876543c24c993843f510442bda4834bd798517e0e1169c26c0f31908f198ff7821c656bc1dd3b6e53bec7485dc96bb8998dd95654aa),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c995 : C 1421010 1732011 := ⟨s 6 0 (raw 1 384 29 0xa6129e32984a78cdd6e284426dd8e1badc508bdcc22849cf62c2136ec70cc65af05ee61142c493b41273d8b07e881703524ad8198cb5e0c4d3b20589276825f5a08110879407e881703b0c4f01b1d2980d492b606269d902a2d5d01470918097d682046db9202210f281066f98076189e03a663201b1d2980ca735805ad7dc02a83be01516ae80a3848c04ebb1402426e2011b6e4808337cc03cbc3401d331900e0f1f006d03080329cd60179e8600b5afb80577a8802b61dc01541df009d762804ddd9802426e2010def20082d07003cbc3401e47f400e2bea007078f8036818401a3e5c00c0cf6005e7a1802eb828015dea200ad8770050faf0026eecc012bed4009159600437bc80215ef80105a0e007df82003c8fe801d28d800e75f400715f500347cb8019f48800c25a4006067b002eb8280167e9800ae6b40050faf00285ff0012e5380095f6a0048acb0022fdd00115a5800857be0040452001f7e0800f92b80074a360039d7d001afe5000d14d80067d220031fce00184b4800c1cc80059fa6002c7ea0015cd6800a7f580050bfe0026e12001347f0009729c004ac040022fdd00115a58008a6d80040c8c0020229000f92b80077f88003a23c001afe5000d7550006ac980034536001931a000c7f380060e64002ea7c0017232000b1fa80055b180029fd60014c3a0009b848004d1fc00256020011fee0008b890004536c0021534001032300081330003bfc4001da9c000e88f0006ff900037878001aeaa000d59300066d5000326340018eac000ba9f0005c8c8002e2480015984000ab63000530e80027fd800136140008ff700047c7000239880011712000865e00042a6800204cc000f8d40007b660003bcd0001da9c000e4840006ff900037878001baf8000cdaa00063ab0002ffd00017418000b89200058de0002b3080015888000aadc0004ffb000278d00013614000954c0004a0a00023e380011cc4000891c000432f00021390000f8d40007b660003d860001de68000e6580007242000375f0001aa90000ceb80005ffa0002fda00017bb0000ba0c00059940002c6f00015888000aadc000524400027de00013c6800098580004aa6000250500012750000891c00042720001ffe0000f8100007b0c00039960001cb60000e3d00006aa400034bc00019d70000c71000062b80002fda00017bb0000b6d000059940002c4c00014910000a4100004fbc0002664000130b000093a800047180002274000111600007ff80003f480001f020000eee000072d800038f40001b6c0000d4a0000697800032c800018e20000c57000062700002db400016260000aaa000052b000029040001332000099200004bf0000238c0001194000089d0000445800020e80000fd2000079e00003bb80001d880000db600006d60000352800019980000cb2000062700002df000016c80000aaa00005460000295800013e8000099200004bf0000249000011b800008ca000041d000020d00000f3c0000762000038e00001b900000dac0000666000032a000017700000b7c00005b200002be000015180000a2800004fa00002760000124800008dc0000444000020d00000f500000798000038e00001c200000dc80000654000030c000017a00000bb8000057c00002bc0000145000009d800004980000222000010e000007d000003d400001e600000ea000007080000348000018600000bd000005b000002bc0000144000009600000498000021c0000104000007e000003e800001d400000d20000062000002d8000016800000a2000004e0000025800001180000082000003f000001b000000c80000062000002d00000150000009c0000046000001e000000d800000680000032000001500000090000003c000001c000000d000000500000024000000e000000600000028000000c00000040000001) (pg 1732011 384 12 0x100100100200100100200100300100100200100300400100100300400100400300300400100100300900200500500300300400500100700400300c00200600100400500c00300300900800500700700600f00b00400900400500200500500f00301500c00900a01900100601200300c00f01401000100800500401b00401400f01501501200a02300700d00d00c01b00c00f00600f00f02d00900e01101900701c00801b01e04b00301202201400902401401900a03100103000301800f00c05100c03c01101c03200d01c02303100501e06901502702702405101301102d01200502801901408701400702a03304b01505401805105a03207703800901a01c02504103c01b06c03c04b01e09300309000904802d02402205507c02408c02803305409602705406909300f05a0aa09103f07506401106c0320c10340050330bd00f07804b03c19503c01507e09905508c03f0fc0480440af10e0961650a801b04e05406f0c30b40511440b407706a05a01914505b0091b001b0d806402306c0660ff1e01a40780990fc1c207508507713b0a111802d08208c1fe1b30bd15f12c03314409624309c00f09923702d1680e10b40aa3410d40b403f17a1030c80ff1a40bd2f40d80cc20d32a1c23520dd1f80510ea0fc14d1f405521c0f33cc10411816524c04b3cf11101b51005128812c0691441322fd1a93f74ec1681540772f454615f18f1655943480871861a45fa51923741d3840991ba2121c207d64c1d402d1cb6a50874382a321c1fe9c34980bd46e3092582fd4ec2378dc288264627),by decide +kernel⟩
theorem c987 : C 1421000 1732011 := j 5 0 c988 c995 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c999 : C 1421100 1732101 := ⟨s 6 0 (pg 1732100 192 10 0x401004020040100801004030040300c0100c0200c030080700c04004040040800c040140201009020010180503c010240c00c04020030280e0240c03c0603002014140141300c1203c140640301c140900903018010050780e02c1106c240b4120900603c140a00f0c807024360b43c0702f024150f00a1881b0640b1200c03c5a0a8210cc310806c08c640d86c0482d0f078050192581506c160dc5521cb41508d06c3f2d01e2bc771444b084d80902d4387e18c9924c600b1181a52c0c8705e8872d1680f04b7083f14442294ff6561c2bc4d69c512f61c16a0d594f31907d18ef421c6eaf17a4a5cb6e52021348) (pg 1732101 384 12 0x100100100200100100200100100300100200100300100300200300300100100700300400100100300100800300400500200400400500800100300300500900600100900c00300300100800300500500c00200900c00f00600700500200500500f00501300300900900f01400701100100300701401401000900900301800400500f00f00e00b00b00601b00102302d01201500f00600f00f00502800f00801101900700901b01100a02d03c01500702c00300901502301900a03202200e01b01900200904800c00f02d02d02a02101001101203102000305501402306403602e01102d01202d02d00f07801401901803304400701501b01603700403301e0870050af03f01508400901b03f06904b01e09601904d02a05104b00601b00705507c02402d08705503207e0630300330360930600090230dc03c0690af07d03207008a03307704608708702d16803c04b0480990cc01503f0510420a500c04405505a19500f0ee0bb0640af00e03f18c01b0510bd13b0e105a1c204b0e707e0f306407d0120510150ff15408c08706e1270ff09617a1290190770990a21b912001b0692940b413b20d17706503115019e07d01c1650d21951950870234150b40e10d81cb1a90bb03f0bd0f30c61ef0240cc0ff10e4bf02d0af21b23112c20d02a0bd2842200510f32373b125315e5460e12b517a2d912c1770360f303f2fd3fc1a419514a3751541a91c246e37b04b1651cb1763a71f436005113b7bc21c3b162746512f0933f04da17705442f2764bf4bf195069b9f2bc2a32260625614fb231),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1003 : C 1421110 1732110 := ⟨pg 1732110 384 12 0x100100100200100100200100100200100100300300100300100100300300200400300300400100400100800200100400500200100300900100700100600500700800100400500800400300400800300a00700700600300c00f00600300900200501400300200b00800301200a00501400101800300700500f01800c00900500701800400501e00e00700401101200902400700d01901200900d00e00600f01402800900602101100700901302301e00f00b03100301902f00901500f02d00a03100d02401b00f00a00b02c01c00c00f05a02a00800d00c03303100501b06c01500e01903401703601b02702a01202d01902307801400701206303301501b01602301405505a02d02109300901a03101007d01b03f02d04104601e09301c00b06c05102d01e02108405402402d05f0af07e01802702403706209300f05102c11803f02a04b09c0450320700510340410b408704b06904d08f08c03c01503612909903f05104206903c0ff10e0870631b901b04e04604d0301040730510bd0870c30d205a15e05b0540211440f306402305a06318c16808706e0af16c0a117a04807506c0a51261b902d0820710843480bd07e0e114508f0cf0961500f309c08c03721c1950e113b0e71ad1a40b403f0a21db1a01cb0bd0f30c613b0b41131ea32a1950dc04d52b0510ea0d20e709030c1590f323719510414538441a1110fc06311e2ae01d2bc12c06910e1294a443819514a20d4441e346e0d815f1441ef89d08718615318c6043d423717a2a33cf1ad26d1c23f02d91d41a40a56544bf2a3,by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1004 : C 1421111 1732111 := ⟨pg 1732111 768 13 0x800400200200080040040010008008002001001000400600100180040020030018004002004001800c008001000800c00200800100040080050010004006004002800400e001001800c00a007001001800200400280200080030018004010003002801400e005001001800600c005801000c0030020014004005002803c0060020058020006009004802800a0140008018022001001801c00a00f00a0010018001004001400800300c001000a00f007803800e0040058018024009000808c00e00d0068030024009006000401c006007803c00a0280048018010011004004400e009009802002200a00f003c016031001804800e01b008800c012015007805003200a0188004018016007000c03000f005000801202c00e003001e02d0088070054008006803002001100900c400a01b0018154028015007006404e00d00b80d8036013008800c05401200280a003201400781e0002013003804803003300c00b000e01500d805804601400200cc03c05a016801403805b01c002403401c00a8040082033004806c07e02d01e001408c01e049800c03200b02100a8012048016807800c01b003815405005401200b40be028019808806407e005803404e024018001c058036049803c0a2009011821c0aa03c01f80a8096064008809c08a032038014406800501980240dc04600781e009603c016813411e08c00180e402a036024026409000d03b805407e05102101a407800c02201540b410e043803c0a809a03b81100c801b027011801c03f018030c08205800d814417a08705a003c0d006a02d006428a05b004812c0420c603f006c1b000502f808c0b401202880541fe07806e023010e06e05781e013205b00582582f402101381d40d801903b80541080a2050846005a082038806c0d219507f82d000e0b603f038425801900d01d419e06501885401e609c00781f403801b0a5034805a16807082d010e02306206b41a00d400482ac07e0a206c040c1900d801382a817603f05e83cc18c03708202d00480cc011837021c32a0ca80b415e04d0e702201ba0cc09601441d40d201502f41201f402a830c21005107988dc32a10408c00b42700ee0af012c6e805b088806c1c206308f04d02f401d01a0a2001e11d034843806c0f301f8bf42d0041129869032a14a10685a02a8077088808438446e03181d42be144025859407e18c0bb094c2a81f404386182a605109d92fc28a1b810e005444417a1518e1009604e0af816c42412f04981f46e62d90ea00b42ee0540288f784ec08721c006451421c0ca81a4498507138077017620105e879844c06218489605100750e380dc4620bd11b94ac14a30c10e01b04c806914a0ca864a65914508d410e20d07395a83302971320e1004638e13b01f846e1b02ee03fc49231807987e4f0a4bf1860d2010e3a816510681c2a5c0888ccc0a22a305781e86b439c237015c13837421200b46ae13b1950dec17a8f721c030cdf24ec01892387bc11328a10e07f80af05b0ccc0c65466a504a42be41d1e603846d60c405e92908c46f91fe177032a4922760ec5c7a3cf294195007e6662371fa4a2857807083a883a111253147437217752c9bace3808723283f01e65963021d8832aca80259e78ca84bf09d9b91e2a145305965046260311b96c8ce412648d9c20d480f40af955414a69311b9a95f021ef49219510e013b3de1d3973f30b29089f4d3e1953138ad607c4c832c85b0e58a8c,by decide +kernel⟩
theorem c1002 : C 1421110 1732111 := j 6 0 c1003 c1004 (by decide +kernel)
theorem c998 : C 1421100 1732111 := j 5 0 c999 c1002 (by decide +kernel)
theorem c986 : C 1421000 1732111 := j 4 0 c987 c998 (by decide +kernel)
theorem c978 : C 421000 1732111 := j 0 0 c979 c986 (by decide +kernel)
theorem c924 : C 221000 1732111 := j 1 3 c925 c978 (by decide +kernel)
theorem c870 : C 220000 1732111 := j 3 0 c871 c924 (by decide +kernel)
theorem c634 : C 200000 1732111 := j 2 1 c635 c870 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1009 : C 2200000 3300111 := ⟨s 4 0 (s 5 0 (s 6 0 (s 0 2 (s 1 2 (raw 2 9 6 0x2448c246103081) (g 2300000)) (s 1 2 (fL 3200000) (g 3300000))) (s 0 2 (raw 1 24 11 0xe58e59321cb2643304c86c0cc1101b0330480880d8120220300480600800c01001) (s 1 2 (pg 3200001 12 4 0x11112213516a) (pg 3300001 16 4 0x11112213516372f3)))) (s 6 0 (s 0 2 (s 1 2 (g 2200010) (pg 2300010 12 4 0x111123315819)) (s 1 2 (pg 3200010 12 3 0x24948b372) (pg 3300010 16 4 0x111122131562193d))) (s 0 2 (raw 1 48 15 0xba78ba78f8a174f1f1429703e2872c0af814b81cb0374057c0a5c13201d4039606e80af813201d40374066009c013201d40360066009c011001b00340066009c0120022003600680090011001a003000480060008000c0010001) (raw 1 64 16 0xba785d3c3e282e9e1f14174f14b80f8a0e580af80a5c07c5072c06e8057c052e04c803a80396037402be0297026401d401cb01ba0198015f0138013200ea00dd00d800cc009c009900880075006c00680066004e00480044003600340033002700240022001b001a001800120011000d000c0009000800060004000300020001)))) (s 5 0 (s 6 0 (s 0 2 (s 1 2 (g 2200100) (pg 2300100 12 3 0x2494d1d2e)) (s 1 2 (pg 3200100 12 3 0x24948a3a2) (pg 3300100 16 4 0x1111221216423638))) (s 0 2 (pg 2300101 24 5 0x842110c41284853044838d82f8cd8) (pg 3300101 32 6 0x410410820420450440831810881c33021102c319811188b))) (s 6 0 (s 0 2 (pg 2300110 24 5 0x842110c4109484098632a04c65529) (pg 3300110 32 4 0x111122121154221633582c66ab549fbd)) (s 0 2 (pg 2300111 48 6 0x410410830810440441011810831470423022950c624f2ca0df2c644dd0b26d5d684d449) (pg 3300111 64 7 0x2040810408082020420108081010c041030a1c0821808206142c18208247840e2819f16186051a78b0b12193972c30a8d2226e8b2c499a7)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1055 : C 2210000 3310011 := ⟨s 5 0 (s 6 0 (s 0 2 (s 1 2 (fL 2210000) (fL 2310000)) (s 1 2 (fL 3210000) (fL 3310000))) (s 0 2 (s 1 2 (pg 2210001 18 4 0x1111113123212a4296) (pg 2310001 24 5 0x84210846110c4111c64124c332225)) (s 1 2 (pg 3210001 24 4 0x111111211232124642456984) (pg 3310001 32 4 0x11111121123212433424563684d5c6cf)))) (s 6 0 (s 0 2 (s 1 2 (pg 2210010 18 3 0x92496514d699e) (pg 2310010 24 4 0x11111131212326136367265d)) (s 1 2 (raw 2 48 13 0x9242490c304921d40c304922080ea06182d013808203a81860b404e02080f0075034016809c04802080f006802d014009c04801e00d0060028012007803401800a004802000c005002000c004001) (pg 3310010 32 4 0x1111112112123242136315726576ce49))) (s 0 2 (pg 2310011 48 6 0x410410410c10810820421810c40831860421850ca1c530624d1520ce28f25135514a922) (s 1 2 (pg 3210011 48 5 0x842108441088221044411082184a60a0a3218e5609a351a23729e98b6a5) (pg 3310011 64 6 0x410410410810420420810840810c40830451810861431061c53021090ca14144338a3c930535514a90670b25e4a2449)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1084 : C 2210100 3310111 := ⟨s 5 0 (s 6 0 (s 0 2 (s 1 2 (fL 2210100) (raw 2 48 13 0xb9a2e68f785cd2520f7852825210e07bc31814a09484381b80c605a029410e08403701b00c605a02100f006e03601680b004802100f006c02c014009003c01800b005002400c005002000c004001)) (s 1 2 (fL 3210100) (raw 2 64 14 0xb9a17343de0b9a25207bc173452812904380f783180a5025208701ef06e018c05a014a04a410e04200dc03600c602d00a5021c08401e006e01b00630168058012004200f003700d802d00b00280090021007801b00600160050012003c00c002c00a0024008001800500100030008001))) (s 0 2 (s 1 2 (pg 2210101 36 5 0x8421084610846208848184480988530a2548d16ab0aa) (pg 2310101 48 6 0x410410410c10410c20420850c304220118304518244524318258348c14a1cb1908cf6c9)) (s 1 2 (pg 3210101 48 6 0x410410410810410430810820860c10841011841460843430890c828c1113052872c6423) (pg 3310101 64 6 0x410410410810410430810820830c30421040460c11460843430890c608a3030513052872c63048c919b258294396320)))) (s 6 0 (s 0 2 (s 1 2 (pg 2210110 36 4 0x111111311112322443335173551cc9b7d2bd) (pg 2310110 48 5 0x842108461084221884408c6319427104a50b189488ed10d0d4bde3b3b4a)) (s 1 2 (pg 3210110 48 5 0x8421084410842110c421088318c2409c65284c65092531c6a12da97bc76) (pg 3310110 64 5 0x8421084410842110c421082318c61204e2094a1319424948238d421a1a97bc7223b443416f9553e))) (s 0 2 (pg 2310111 96 7 0x20408102041810204082040410208041830208185021808202142810428385120c3020e3410310281890a2838806188011a5428a202c498142cb900c84691126c79e2a2c68924c01a71a8488f9c691116e7aa91) (pg 3310111 128 7 0x2040810204101020408104080820408101060c08206042010c041010a1408208183830424182080838314081810e281890a2838806186040234a85081880b121890a16247100c30a8b044449b1e28a151634492600c8961a8488f1908d222205b1e7864896344923f421a71a6e2d11e))),by decide +kernel⟩
theorem c1054 : C 2210000 3310111 := j 4 0 c1055 c1084 (by decide +kernel)
theorem c1008 : C 2200000 3310111 := j 2 0 c1009 c1054 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1112 : C 2400000 3700111 := ⟨s 4 0 (s 5 0 (s 6 0 (s 1 5 (s 0 2 (g 2500000) (pg 3500000 12 4 0x111122136639)) (pg 3700000 16 5 0x842110823318699493b)) (pg 3700001 32 7 0x20408104080830a043030e087831c104950c708895430dbf255199b)) (s 6 0 (s 1 5 (s 0 2 (pg 2500010 18 5 0x2108443184a80a46d1607b) (pg 3500010 24 6 0x410410820430451820490cd0921835c4267)) (pg 3700010 32 7 0x20408104080830214302022418d04483032e104a70cd89098a30df5)) (pg 3700011 64 9 0x8040201010080203008100206010040e02018300202070100c030a8080809098440606150300a0d048fc0c0c0d8e4441104848fc240789c369b11048485155998661b1b4d8886c))) (s 5 0 (s 6 0 (s 1 5 (pg 3500100 24 5 0x8421108220988219868530c93ad38) (pg 3700100 32 7 0x20408104080820218202061818814303090e2c4983c9091b2a84dc8)) (pg 3700101 64 8 0x1010101020201020105010402030601020807030c020409070b030618041109190b060c1b1521091232160c331b4b21122451132c631b36964224995126bb63)) (s 6 0 (pg 3700110 64 7 0x204081040808202042840408086060c2880430306061c585082478b1a192122424a96163c61b5a85392ac59b3636fe1215a928db598fab6) (pg 3700111 128 9 0x80402010100802020080408010200804010300404030281c02020600808060181c160301010120f0201c1403030641606060141a090a85816090303036170b0302a0d08824244b0585824240789c36131610834070d84848512285858241f89c661b1b09976211a0386c6c169d4a239420dd1e4e0a9446c6c79b3c8484362f4ea9928a88e5765d98d382a515110f5f))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1138 : C 2410000 3710011 := ⟨s 5 0 (s 6 0 (s 1 5 (s 0 2 (pg 2510000 18 4 0x111111312332736996) (pg 3510000 24 4 0x111111211233243364596c99)) (pg 3710000 32 6 0x410410410810420c30840c318414918c24948c3db4a46db)) (s 1 5 (s 0 2 (pg 2510001 36 6 0x410410410c10830810870c408918318834414c19b48920a62730f) (pg 3510001 48 6 0x410410410810420c20421030c40841460c620424414c18c3c144920a60c6cc3e449052d)) (pg 3710001 64 8 0x1010101010102010102030201020403030402040506030608040904050c060c0f011109080a180c1b0c0f241210142d03331b181e48242031242d6c36303c87))) (s 6 0 (s 1 5 (s 0 2 (pg 2510010 36 6 0x410410410c108108308604318318708614d0c948934554648f9c9) (pg 3510010 48 6 0x410410410810420420c21020431830451c21851c60c938424328554648f5522512aa31b)) (pg 3710010 64 7 0x204081020410102080820608202020c30302143820c143860624704120c5052a1890f2a4849114a861b12787bf2488a2d7ed8db33df9251)) (pg 3710011 128 9 0x80402010080404010080802020100404040100406040100c02050300404060280c0806018100a0c01010120305014021101818100a078241805068241805050900c0c0802c121e0780c441104848300a0a0b43624078442c1b1203c3c4a1104848301086c324116824cc330d8d8901e1e21c1a44360b466422885caa2d2d378cc3636240c65125b0d0e1b99264a2a2)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1157 : C 2410100 3710111 := ⟨s 5 0 (s 6 0 (s 1 5 (s 0 2 (pg 2510100 36 5 0x84210846108463108a318d01484a67a5291587b1be56) (pg 3510100 48 5 0x842108441084231884218c6321029094c649c494894c1ec6f94897a9b7b)) (pg 3710100 64 7 0x204081020410102040830608102060c18308100890214306121c109120850c066c18f24482172a18d9b0c7920946b84ad6cd86457e4a8d1)) (s 1 5 (pg 3510101 96 7 0x204081020410102040830404102040c183020820402181810a181041210182120c30214301812224185141c5861810b8c1218d8924185141c58483404cd891e78aa124906148844d92a26c8a52479e2a846c4e0) (pg 3710101 128 8 0x10101010101020101010103020102020203030301020404010603010506020409040302090306020a0c0301110903050a070b060c04170c09061b0912060a140e16090320131b090f1e152112240c143113111b12511b1125121e3c2a421b096039511b0b225a3f6336224a243c9339335136f351336f365ab47ec6511b44dc))) (s 6 0 (s 1 5 (s 0 2 (pg 2510110 72 7 0x204081020418102040820608104020c18306140870404285023018912241071a081881a1818f1e0cb0e1244510166c3154e184984e484ad40344c2543609e) (pg 3510110 96 7 0x20408102041010204081040c1020408083060c181080438202142810c181870424284041c18a040c40d0c0c78f064820e1244206202c78c0c5449e0c24c0b384849928806896c3150d823093042b52127e6e01a)) (pg 3710110 128 8 0x10101010101020101010101020302020202010303030301040107020105050106060307020905040207030a0203080d06030f0f0312040e09110406100b0f0c0615091e0609180b1c12091914200d09360c2a0d0e330c1230212d24123f1b401a121b4821541a1c1b4b3c60271ba2247e272a992436906387343836bd51c04e)) (pg 3710111 256 10 0x40100401004010080100401004010080200402008020080100c030040200c0101001018010080101405004020100600c0400c0202403008040080700c0a008030040702803018030140a01c0800c06030040040d0240c014040181002c090180c0180a02c09038100180900c1502c02044090480903c0a0501502c0d024120900c00c110580d038130440f030120c01a01c1b04401090120782106c19044160681206c090fc210183306c1a0701b02c220783c0fc2109c0d038360884a090090cc4209c2a05c220cc2d090360048f138151443300c340e036168631444b0cc42138361441b1107918c1226451138540b82308466168b4008bb18c7509c2a288661b8701b01b264c61d4c31989921c6c288032ecf23a83f3cc990249c2a05c1190e4a4f3010dd264c63a8a23cc513316b4a436374ee3ccea6186918d3243a1c)),by decide +kernel⟩
theorem c1137 : C 2410000 3710111 := j 4 0 c1138 c1157 (by decide +kernel)
theorem c1111 : C 2400000 3710111 := j 2 0 c1112 c1137 (by decide +kernel)
theorem c1007 : C 2200000 3710111 := j 1 3 c1008 c1111 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1177 : C 2201000 3302011 := ⟨s 5 0 (s 6 0 (s 3 1 (s 0 2 (s 1 2 (g 2201000) (pg 2301000 12 3 0x24945351e)) (s 1 2 (fL 3201000) (raw 2 32 11 0xbd0bd0fc17a1f83605e8a80fc1b02a04807e0e01b02a0480700d81802a0480700c0120200380600800c01001))) (s 0 2 (pg 2302000 18 4 0x111121232436186759) (s 1 2 (pg 3202000 18 4 0x111121113243348677) (pg 3302000 24 4 0x1111211132433318675279ce)))) (s 3 1 (s 0 2 (s 1 2 (pg 2201001 18 4 0x11112123231376269c) (pg 2301001 24 5 0x84211044310c23304c2324692c246)) (s 1 2 (pg 3201001 24 4 0x11112111323133462695754c) (pg 3301001 32 5 0x8421104211886118c61308c9188e52324659d51))) (s 0 2 (pg 2302001 36 6 0x4104108108308304318118218708324540e1062c75469072223aa) (pg 3302001 48 6 0x410410810410c20c10c30c118218708308714430e1062c728b18f54720c58ea8ccd5390)))) (s 6 0 (s 3 1 (s 0 2 (s 1 2 (pg 2201010 18 4 0x11112123114352833a) (pg 2301010 24 4 0x111121231143511833a29f67)) (s 1 2 (pg 3201010 24 4 0x1111211131143322833a4796) (pg 3301010 32 4 0x11112111311433211833a2279667d499))) (s 0 2 (pg 2302010 36 6 0x410410810830411031410480c31c30893c61c728925525a1c7992) (pg 3302010 48 6 0x410410810410c10440c30810480c31c30821c91861c718424954930e1c75124955529cd))) (s 3 1 (s 0 2 (pg 2301011 48 6 0x410410810830410c10c50411820c324108914a1872c62421db0da1cf44d10e561b461ce) (pg 3301011 64 6 0x410410810410c10430430c20411820c32410821c51061872c21090872910cc3873cc14d10e5611a718739e89124872a)) (s 0 2 (pg 2302011 72 8 0x1010101020102030101030103050101060203030702010209050a06070704060902071506031a070708110d040e15150c2d06070e3f01110908462a18191a270c2a3f0e31022299) (pg 3302011 96 7 0x20408104040810604083020c1820204302060c38202081070a103060e1c2020824107142c3031838387103028d0838a9518193860e387104204889107152a3064d271838e3f1cc41222443b95a8c19310738c54)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1223 : C 2201100 3302101 := ⟨s 6 0 (s 3 1 (s 0 2 (s 1 2 (pg 2201100 18 3 0x925148a8ceaf2) (pg 2301100 24 4 0x1111212212431515362a93b7)) (s 1 2 (pg 3201100 24 4 0x11112111212431245362c736) (pg 3301100 32 5 0x84211042110444184430946612847198a722d32))) (s 0 2 (raw 1 72 16 0xe36471b24bcc38d925e6207c194414ac12f3103e0ca20ad40a56086c081f06e40651056a052b04a40436039c037202f402b50252024c021b01ce01b9018c017a01340129012600fc00e700c600c400bd009a00930084007e006c006300620054004d0042003f00360031002c002a00240021001c001b001600150012000e000c000b0009000700060004000300020001) (s 1 2 (pg 3202100 36 5 0x842110421104441844428cc229ce3314e45076679ddc) (pg 3302100 48 5 0x842110421104441844309466114a238cc5391414c8cf3baa7149f56786b)))) (s 3 1 (s 0 2 (raw 1 96 18 0x8a0f1141e2e0508a0f170284ee40f57032340b8142772081f01eae06930191a051d013b9042f0103e03d5c0d26032340ad4028e808c402178081f01cb0069301650056a0147404a401188042f00e70039600bd002ec00b2802b5009900252008c401dc0073801cb00630017a005d80165004d00132004a400fc003b800e70033000c6002f400bb00268009900210007e001dc006c00198006300150004d001100042000fc0036000cc002c000a8002400088002100070001b00058001500048001100038000c0002c00090001c0006000100003000080001) (raw 1 128 19 0x8a0f08a0f0b8141141e1702827720450787ab80c8d0170282772040f807ab80d260191a02e05051d009dc810bc0207c03d5c069300c8d015a8028e804ee408c4010bc0207c03d5c072c00d260191a02ca0056a00a3a0129002310042f0081f00e7001cb00349805e800bb00165002b50051d009900129002310042f0077000e7001cb00318005e800bb00165002b5004d000990012900231003f00077000e7001cb003300063000bd00176002ca004d000990012900210003f00077000e7001b0003300063000bd00176002a0004d000990011000210003f00077000d800198003180058000a80013400240004400084000fc001c0003600066000b00015000240004400084000e0001b0003000058000a80012000220003800060000b0001200020000380006000080000c000100001)) (s 0 2 (pg 2302101 72 7 0x2040810404102020818106042810a041060414103120c1090e380830c2c3861e180a1041c106361c72a0624131221092d240c73f2c6c312a2551089ac5206) (pg 3302101 96 7 0x20408104040810404103020c08206042810418105040c10706082050e1050106185870c1058602389820e0830c1e1c70c3c0c482624420e08310920638e232c6c3120934aa210914b14818e770eb1b0c495473f))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1244 : C 2201110 3302111 := ⟨s 6 0 (s 3 1 (s 0 2 (s 1 2 (pg 2201110 36 5 0x842110442084241848228c6312163584c7449265ac5a) (pg 2301110 48 6 0x410410810820410440c11010450c30c22022432c118720924918b2c26872610d254d2cb)) (s 1 2 (pg 3201110 48 6 0x410410810410810411030420821430c30881070c61411840c814d2462cb08c39084348c) (pg 3301110 64 6 0x410410810410810411030420810450c30c22020870c61411840c814424918b2c230e1c948f0d230934b2c49cd392861))) (s 0 2 (pg 2302110 72 7 0x20408104041020204084060420102141830608283042418b021838702244890c2c207046838704841922a3440316ac68e24846150d1c39a20195b812d9fa7) (pg 3302110 96 7 0x20408104040810404081080c0820404085060c1820a0c1020e0c30502182030e04284122430b081c10c1c1c382243c1921824688062c2271a387044230a86488c39a2018b157024d1c486d39854320cd1cd100c))) (s 3 1 (s 0 2 (pg 2301111 96 7 0x20408104041020204083020c0840204281040c1820e0410906084810c1c4030c241070c2c5010468282121888a06107151a2c482561838a084908d220c3088c3c59624ccf09188843f4e691069b18a9e858cb11) (pg 3301111 128 7 0x20408104040810404081060418104080810a041030608381040838304102810c101880608209041c3040e2808218382821218605140c20e182468b12082270c1c5042430a8d220c30838a878b2c4822f3c2460e282121b4e6910618418c62a78b2c48fcb117848c44208edad42d220c)) (pg 3302111 192 8 0x10101010201010102010101030103010202010105010203030205020102020703020405010604030701030204090207060407040601020c0e05020702060c050a03040e0c090d08030902042706070a040e040c150c01110306081c23070f0b10061204151a1e090c0e1408241b0e19180222060c103146070e1e16200c24320d160e033c121844102346151c11213004440c3f4e0d4d3f0e1c3c84371a2a311a2c1c06782430935b77152a3822426090962742331a9a7e1cb099d20b345433)),by decide +kernel⟩
theorem c1222 : C 2201100 3302111 := j 5 0 c1223 c1244 (by decide +kernel)
theorem c1176 : C 2201000 3302111 := j 4 0 c1177 c1222 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1263 : C 2211000 3312001 := ⟨s 6 0 (s 3 1 (s 0 2 (s 1 2 (fL 2211000) (fL 2311000)) (s 1 2 (fL 3211000) (fL 3311000))) (s 0 2 (s 1 2 (pg 2212000 27 4 0x1111111212213217251634b37e6) (pg 2312000 36 5 0x8421084220884118826088a130c8530cee320e3924a7)) (s 1 2 (pg 3212000 36 4 0x111111111122132134251423474372c687f6) (pg 3312000 48 5 0x8421084210844208c4118c2228482190a220ce2619071b0c929eac49dc6)))) (s 3 1 (s 0 2 (s 1 2 (raw 2 72 15 0xa758a758df214eb217837c85fa094c10bc1be42fd059409d8129821783fc05fa0b2813b026404a607f80ee01a402ca055009d813201fe03f007700d2019802d00550099011801f803b806900cc016802a8054008c011001f803c006600b401500240046008800f001c002a00500090011001e0038006000a0012001c00300050008000c0010001) (pg 2311001 48 5 0x842108422088411044130444084c330cc3289c12b06359d256c54979b8e)) (s 1 2 (raw 2 96 16 0xa75853ac37c829d621781be417e814eb129810bc0df20bf40b2809d8094c085e07f806f905fa059404ec04c804a6042f03fc03b8034802fd02ca02a802760264025301fe01f801dc01a40198016801650154013b0132011800ff00fc00ee00d200cc00b400aa00a80099008c0088007e0078007700690066005a00550054004800460044003f003c00380033002d002a0028002400230022001e001c00180015001400120011000f000e000c000a000900080007000600050004000300020001) (pg 3311001 64 5 0x842108421084420882208c611102120866188832884c095831ac264848d78949798d670dead2731))) (s 0 2 (pg 2312001 72 6 0x410410410420420810810811810840411831020c60c508e0452040c32c72451c644a2472067071c33d830965156a55244e51ec07452) (s 1 2 (pg 3212001 72 6 0x410410410410410820420420431021010440831021440c508230114810338118a10718f08a40819c1c70d938c2594438103158ce386) (pg 3312001 96 7 0x204081020408102041020208082020c18104100810808184040c10406141021804288080c18b0218481081c30f042848710183160e1c18f143860932441921c40615244470e0c7980722499222a544c40ea921b)))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1293 : C 2211010 3312010 := ⟨s 3 1 (s 0 2 (s 1 2 (raw 2 72 14 0xfff1ffe5550fff3330aaa249071c199855513b0492111038e0ccc30c09d824908881d4071c1a4061816c04ec11104100fc03a80d2030c0b602d009c023008201f807501a405b01680540138046010403f00f003400b402a009c024008c01e007001a0054014004800f003800d003000a0024007001800500100030008001) (raw 2 96 16 0xbff45ffa3ffc2ffd26641ffe1b6c155413320fff0ec40db60ccc0aaa099909240762071c06db0666057c055504ec0492044403b1038e0333030c02f402be027602490222021c01d401c701a40186017a016c015f013b0111010e010400fc00ea00d200c300bd00b600b4009c008c00870082007e0075006c0069005b005a0054004e00460041003f003c00360034002d002a002700240023001e001c001b001a001500140012000f000e000d000c000a00090007000600050004000300020001)) (s 1 2 (fL 3211010) (raw 2 128 17 0xbff42ffd0fff05ffa26640fff06db02ffd1554099903ffc1d880db6066602aa81332092403ffc1d880e3806db0333015f00aaa04ec026641248088803b101c700db60666030c017a00af805550276012480888043801d880ea0071c0348019980c3005e802d8015f009d804920222010e0082003f001d400e380690030c017a00b6005a002be013b009c004600222010e0082003f001d400d800690030c017a00b6005a002a00138008c00438020800fc0078003a801b000d20068002d8016800a8004e0024001180082003f001e000e0006c00340016800a80050002700120008c003c001c000d8006800300015000a00048001e000e0006800300014000900040001c000c000500020000c00040001))) (s 0 2 (s 1 2 (pg 2212010 54 5 0x21084210882208423104a21142318c8340c45418c139d89228e9c09a176167436b5) (pg 2312010 72 6 0x410410410420420410430811410421410c30c40c21830852061811c70c92441451c96021c604e60b1c828355590d38c79538d5b21a7)) (s 1 2 (pg 3212010 72 6 0x410410410410410810410c20430820850430420c40c410308508618604718130318428724c3023413982c720d1ce483b4468271538d) (pg 3312010 96 7 0x204081020408102041010204182020c10102082810604103080c102080c1050418306021c3010624186081428712306020e1808e0c4858710281871c481a4121070c0470a8e1a587102819383541e09a0e54c27))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1308 : C 2211011 3312011 := ⟨s 3 1 (s 0 2 (s 1 2 (pg 2211011 72 6 0x410410410420420410420420450821010430c31812030830881811412c33021c428d0ce28234918b34438314d8496511da79634d222) (pg 2311011 96 7 0x20408102040820208081020808202140810410081060c1860208303040c1080c04281160c189041c2050a3418e1408386121858d0838185140d089322c3071c30f161a10488447832714449214e315091e9e09a)) (s 1 2 (pg 3211011 96 6 0x410410410410410810410810810c20821010430420c604410308308218604504b08130204610610d0cc08a08d2462cd10e0c53476860d944311a48c58d34870629a9ca45285188e) (pg 3311011 128 7 0x204081020408102041010204101040418202041040204181040c3010408203040c1020c18085022c10106241010c10281083418c04281070c243060a3420e06145030e68303322c303083861218586841220e0614503271444921225860e38247a72ab0d0824243c4662460d8251124))) (s 0 2 (pg 2312011 144 8 0x101010101010102010201010102010201050101020401010303030402010206030203020806010501070403030902070405050706030e0a0207060108060b0d04070703050a03150c09190b06070e0c1e15010d0409080e141e062703071112071a270c1515090f270e31021a081b232833150d4114460e31032727182a3c115b1c590915231036154e993f05552d28) (pg 3312011 192 7 0x204081020408102041010204101040418202041040204181040c2020208104060818204183010a04384040418904043040a042070c0c602140838602203060a342070e0c28a061c70c0c0cc8b0c0c20e180880c2a04684122070e0c28a064e0c391241cd112c307072a247a71c1d50234209090e7143312306c10c391241cc41a74e6152a24446ce3964484228c8362ac4eb3cca8a85aab544d5454e620d3a730a9e115b38fd391)),by decide +kernel⟩
theorem c1292 : C 2211010 3312011 := j 6 0 c1293 c1308 (by decide +kernel)
theorem c1262 : C 2211000 3312011 := j 5 0 c1263 c1292 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1321 : C 2211100 3312100 := ⟨s 3 1 (s 0 2 (s 1 2 (fL 2211100) (raw 2 96 16 0xa26c51363624289b207c1b121734120c103e0ec40d890b9a0ad40906081f07bc0762060405cd056a04ec04a4048303de03b1039c030202f402b5029402760252021c01ef01ce01a4018c0181017a014a013b01340129010e00fc00e700dc00d200c600bd00b400a5009a008c00870084007e006e006c00690063005a0054004d00460042003f003c00370036002d002c002a002400230021001e001c001b0016001500140012000f000e000c000b000a00090007000600050004000300020001)) (s 1 2 (fL 3211100) (raw 2 128 17 0xa26c289b0d8905136207c0d8905cd0289b120c081f03b101b120b9a056a02418103e07bc03b101b120c0805cd02b5013b0094804830207c0f780762039c018100bd005cd02b5014a009d804a40241810e007bc03b101ce00d2006300302017a00ad405280276013400948043801f800f780738037001a400c60060402f4016800a5004ec02680129008c00438021000fc00738037001b000d20063002f4016800a8005280268011800870042001f800f0006e0036001a400c6005a002c00150009a0048002300108007e003c001c000dc006c002d0016000a800500024001180084003c001c000d80060002c0015000a00048001e000e00060002c0014000900040001c000c000500020000c00040001))) (s 0 2 (s 1 2 (pg 2212100 54 6 0x410410410420410420430810460830811820441850c31071c62011854062071cb3d008c28b387a8e) (pg 2312100 72 6 0x410410410420410420430810450420c20460811050450c31071c62011830901831471cb3c91c230a2ce1d26032c73f01cb61555c16c)) (s 1 2 (pg 3212100 72 5 0x84210842108421104620844410c41208412182418c8229c82404c5518c839d636404c52dc7641ce3bfd939314) (pg 3312100 96 6 0x410410410410410410810c20410830420c20440820441410440c310214710220118308a1860c51c72c33091c230610b38730628e0cb1cf7921c711850155c1498c1c0658e7a1a95))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1336 : C 2211101 3312101 := ⟨s 3 1 (s 0 2 (s 1 2 (pg 2211101 72 6 0x410410410420410420420420411820c10411820461050c30821c70452430c52471883412c52872c618a2c7383cc21cf29144b2d8a8e) (pg 2311101 96 6 0x410410410420410420420420411410830410460811830450c30821c70452430c30891c60c53412c528708918628b1ce0cf6c90873ca4511072d89c33933de56105149e855888245)) (s 1 2 (pg 3211101 96 6 0x410410410410410410810810810421020c10411020811840440c30820851c10c22430c52411861043412c308a1cb18628b1ce0c941a0873ca44338b2cc31458e4c91b389110e794) (pg 3311101 128 7 0x20408102040810204081040410104040820604103020408404080860604084060c10204143810608483060c10902183030210681160c10a0e084860c1820b0e381890c28889041c78a220c7040e2c60c284c18e262431e2a840910838f141a551081214b309c1858a0e98f3312a90a1))) (s 0 2 (pg 2312101 144 7 0x2040810204082020408202080820204281040c081021810108081810a0c182041c3810a20083060c1090e181850e1808b0a283820e08306142c3870e0c79806241071e28891081c5982a4818e1c1479d0254d86024491e4254a8d10242bf629030b148c51e661d621420a3311cfd52a1eb454d62468956688a5ac6fc731) (pg 3312101 192 7 0x2040810204081020408104041010404082060410302040840408084040c081080c1820408287020c108020c18304240860c0c0840e1808b0608507041c1060c1820b0e1c383121850e06241071e288831c103870830614024818e1c144863a04a9b0c048841c78a0d2a546881214b290ea9206162839c147998704a90951809124622c1bf54a878b204854d62468956630b148c51e277e398a7663e104ee5711c63350b3a87ad14)),by decide +kernel⟩
theorem c1320 : C 2211100 3312101 := j 6 0 c1321 c1336 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1348 : C 2211110 3312110 := ⟨s 3 1 (s 0 2 (s 1 2 (pg 2211110 72 6 0x410410410420410410410c20411020830810c30811c31430811070461812061472440880cb0893c234330a2c348834d5873e2545198) (pg 2311110 96 6 0x410410410420410410410c20411010420c20430c20470811430811070461812060c21c91020c50cb0893c21c60cc28b0d220a0cd2cb1cf54d38714660968719bb4668d2647a124d)) (s 1 2 (pg 3211110 96 5 0x8421084210842108423104221084310461108271848310482284c410505094e3310481ac491b04d1b14b1c90449cd620dfe254a6c256f39b6986b4d) (pg 3311110 128 6 0x410410410410410410410430810420810420c20430420811c20411030811021411840812050430870c61020c50cb0890cc08718330610b0d22041831c62cb1033d52443871466092cf1c66c941419a34958e7a124d35c38a31b552d0e309b4b))) (s 0 2 (pg 2312110 144 7 0x20408102040820204081020418202042010208182020c1820210182021418202103810c1808702181820e2420206141840e0848f041c301043050b062c388140c688062c38f2a347070a18c0918383862c156010c686830c9039742246942a385274e60e0e2a8c50b9a39f8f252070d48a8a9234a07b79a5672712e2315) (pg 3312110 192 7 0x2040810204081020408102040830404082040408206080830208101080c101021018202101050218202021c085020c107061820206141840e0848318083860208606082c18b0e20206061c308062c2031e544841c1c282086048b02383862c14490260431a1a0c3161c1cba112346872a3850c3654918383860946285cd0431a0b1e186481c35083545491a503cd9c28e4ace4e25c1c54558942d3610b385749e4945f9c35218a3)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1360 : C 2211111 3311111 := ⟨s 0 2 (pg 2311111 192 7 0x204081020408202040810204101040408402041030204083060808602080850608082041c0860214088060c1820e08384040c28314041090a2810504181860c2808a06107030a2818d16241071e285860e282070a18c091a342030c2098f3c1878b1a24091247819e12300a1102428a4e9cd1a101858a5a2c9b32a348a11e4814636588a72a48c026eb4507b6b50a73c8c822296848d9afc1c144cc79e50ccd75588a72a42df721) (pg 3311111 256 7 0x20408102040810204081020408202080810408081040c081020c08204043010404084060808204082810c041820220182020c1070404304040c0840628082120c10a041410606183060804503083818508181870c2c482080c78a161818414103850c306091608684061841312185140c3c58d12048841c781911a246011a504090a2861b2a48d1a1018581121d30b26cc48c1a44b0b1e48122486cb0b0c9ca923009b8b20485071b396a14e348a32030b14b4246a64efc1a7348998f3c9023334fdb2c453952106c026e42e4a0eeefd3b384856bc8c82228a309092356dffe),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1363 : C 2212111 3312111 := ⟨s 0 2 (pg 2312111 288 8 0x1010101010101020101010101010201020101040101020301010103030201040201020105030201020207010601050107010303030207020704020305030406010209050a02050206010206060a010a0304070703050a030d08030902070f0a0b06070a0407050618090c010d040306080e050f1d01060f0b0d03060111120717031e090c01140d0809050a270e1918021a08060b0a230a0b1333070e0d11210f1202460e0d160e032715121802280f2d0a0746151c1121270915231022141545090d4d3f030b310522330f1e28331a2a311a2c1c062b232a2137501e2139225b1c152a271122632d3caa282a2742331a5b3f077706780aaa1e15d20b3454072c6358383f2346967bcf1b27b6b63809214d460f66c64d0d7899cc934e0d7766) (pg 3312111 384 9 0x80402010080402010080402010080402020080802010100802010100c02010080c02020100408020080802010200c0401010080405008180203010040e010180802030101c0401030100403008100604030040409018081402028080c01010180c060200414030201c0e03028100c0303818100304808080307828160601810140403814040406030120b008041a0401818100e028240c0a098040c0f05834060600844080e0385c06110682418010681c1a0804814140c0d8380e120c00834080302c020903870140b098cc0e020603422160583c0c0c01088480e0685816030189c2a120c008500f05840240a0383472150e0444227048102223080302c140a8c42809068984e3f0182c381502888660f0f09008330d0a82a1c0d0b038061588c5421018c008500f08472140716c38151509c2222210845a12151184044140a84e4210848345b1f81cee060b1881444330782a272816c16342a01c582f1a160700c1988c8c54211b81a931e06c4e72222d87009109340e3f0788888c626834f0995d8447e5427034ee661a134d27e07155320c78051529a088f0551149858d07519838b0c631934e07e230c4b72c),by decide +kernel⟩
theorem c1359 : C 2211111 3312111 := j 3 1 c1360 c1363 (by decide +kernel)
theorem c1347 : C 2211110 3312111 := j 6 0 c1348 c1359 (by decide +kernel)
theorem c1319 : C 2211100 3312111 := j 5 0 c1320 c1347 (by decide +kernel)
theorem c1261 : C 2211000 3312111 := j 4 0 c1262 c1319 (by decide +kernel)
theorem c1175 : C 2201000 3312111 := j 2 0 c1176 c1261 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1369 : C 2401000 3702001 := ⟨s 6 0 (s 1 5 (s 3 1 (s 0 2 (pg 2501000 18 5 0x210844110c441982833132) (pg 3501000 24 5 0x8421104211888318c28330474a478)) (pg 3502000 36 6 0x410410810410c21030c30481871421c924338a4953c654751b26a)) (s 3 1 (pg 3701000 32 7 0x20408104040810608203060c0880c3010712241982490315366c4c8) (pg 3702000 48 7 0x20408104040810608203060c0880c1c2820e244831c289151e18a87286c4aa3cd87315a49f957944dfe))) (s 1 5 (s 3 1 (pg 3501001 48 6 0x410410810410c20c10c30c11821890c21c51090d218b1ca4491953cc5852764a155ecd1) (pg 3502001 72 7 0x20408104040810608181060c1810c08307040c1070a104831c1030b0e285861218a871030b0512a86124254710424888a24fca98490954d6291114c6fd530)) (pg 3702001 96 9 0x80402010100402010180806010180c0601030080c070100c0407028101203070100c0b038281606048182a07040302c05048a81812108541c1010848220a090fc2a18121081e1b268c448220a18c7e2a1818c6c330f0d934231f920d8c616945ce933619879293b918fc90)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1384 : C 2401010 3702011 := ⟨s 6 0 (s 1 5 (s 3 1 (s 0 2 (pg 2501010 36 6 0x410410810830411031410480c328224f0c31d1249786507b49255) (pg 3501010 48 6 0x410410810410c10440c30810480c32820872460c31cd10925e1863876d224956731b34e)) (pg 3502010 72 7 0x20408104040810604084060c10102201830e0c1020e24303061c3860824495121830e0e1ca121224a952430d8d1c3989b24495152ac45b63471fbf6c928a7)) (pg 3702010 96 8 0x101010102010101030101040303020101080303070302020709060303070706040909150906060e0707141209091515120c1b0d0e0e311b12122a1515310b361a011b3f3f362451272a2a62315136367e3f3f9321a24e0351bd5b62a26cf375)) (s 1 5 (s 3 1 (pg 3501011 96 7 0x20408104040810604083020c1820204302060c481040838508181830e2c104120838a220c3061c1c78c0a342051255086186c3071c79111122051254556a41e9c60e38fe0a22440a51245555accccd98a88edbf) (pg 3502011 144 8 0x1010101020101010301010301030302010106020303070201020207050406030307070402040902070a0b060306060e0707080c050d04050915150c060c1b06070e0e1021011109080a122a151518190b0f270c0e1c3f0e3102221210145112152a2a30323103331b1854235b1c233f04444b212d75242a54bd2a316206663630ee41363f38467e90969309995148fc)) (pg 3702011 192 10 0x40100401008010040100c01004030040300c02004010180200c0301c020040200807014040180300c0701c04008040240201c0a02c0600c060180e01c070200c0140d01005024150540c0180c06c0601c0e0381008401044090200a0482a054150601902c0f09c0c0380106c3f03831008220481005051048150a82a0c0320c4030cc1b0601e0d82316c1c08c3f0104412c210b4750902a00c512f42a0c462018660d8300f0b2104360fc381187e2409624c09264511205a2886944454188072f40c330e118c87374821b07e1c08c8dc7e24d2604932288902d21630ca22f4a83497a3d4bb709b906dba044f3362f4)),by decide +kernel⟩
theorem c1368 : C 2401000 3702011 := j 5 0 c1369 c1384 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1398 : C 2401100 3702101 := ⟨s 6 0 (s 1 5 (s 3 1 (s 0 2 (pg 2501100 36 6 0x410410810820421030450450c608a2432c40cf25219621b261309) (pg 3501100 48 6 0x410410810410810840c10830450c608a0870c61440c42c94865881952523cc24c84b436)) (pg 3502100 72 7 0x204081040408104041040604103021418604142820e0c305080c20a02249061e1c4062a1c1121e3048c3c0c5906c3822d2a60923385431640b5fa4b4250b0)) (s 3 1 (pg 3701100 64 8 0x101010102010101020102040301020301050306020a02070306050403040b0912061608061509120f0c090c210b1036124218123f1b16202d241b24632130a2) (pg 3702100 96 9 0x8040201010040201010040404018040403008140606010140a020380c0c050200c080a0082424060781c10060a81c041207830120c0f00c16101b038082d0a86024230e0540c16100b4481b121681221181a8702a0621c7e481b1a4a83f09108c0872687ca26c8706cc690))) (s 1 5 (s 3 1 (pg 3501101 96 7 0x20408104040810404103020c082060428104181070608383041028406105830c2c38608440880c4c1090c307870a246211208821221090c660c70a24e431b241102d2a88424c66c31c298d98c6c92ac412aa210) (pg 3502101 144 9 0x80402010100402010100404030080c0202018040a010101804050100c04070180808050200c080a0080c0c0b03818080b030041006098080e02030301e0702824181e01824041010844080e020304212018381412118580c15030480820168544408120a462090d81838143181c580c150304855070d8122a22040d231088487e121b030c0871f838b018361ecee1c0d9442454b2854c422121f8486c7f8a9441b)) (pg 3702101 192 10 0x4010040100801004010080100803004030040200c01014010080600805008030080700c0201005010030100a004030180b01c060100b018010200604c0201c020180c03c07014090301e00c0900810084110100e0100c0841200c0e0281208c160181501812010200b41503c13020240a4310241b0181c0506301c2c0302a030241540e0d8090a81e098101a431044120fc120d80c180870fc0e07c390606c1ec770701b144121503c4a415188220907e0906c3fc2a2881b1f81c0f8720c13b24c330d8850e03628824481952f42a31044121445c565150513cc363f0b467ddc0fd261986c428701b144bf47e79851)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1414 : C 2401110 3702110 := ⟨s 1 5 (s 3 1 (pg 3501110 96 7 0x20408104040810404081080c0820404085060c18210081070618281060c2031014209121858b041830e0e2490f062448c123458b0830d8d1c490a10c4892a2a14b1640b449a3890da742846243ad13aa14b31e3) (pg 3502110 144 8 0x1010101020101010201010104030102020101050303030205030202070306050103030403070105040909060b04070206060e070702120f0309090c090d08030b040c1b0d0e0e04210c1506121223071505100616150b2d091a1c241b271809210c241d34190e2a0a200c560d243f126c69153f0f3012423f213a4d1b321c546c515b1a481b6324c39c4b2a7e1e6024)) (pg 3702110 192 9 0x80402010100402010100402010200c02020100402050180c06020280c04020380c0c050080c06040181c0205020241206058100e02030181c0703808240f01824120c04834100305810181b068381c04108302a060904846070a81420060b054162d04868021b1206c4e180488418240e8d0320e15028400c2b034483f090d86c690a8fc1e30091087e211d13436320e00ca26c2896c34480d98c486c2ba70962a3f078c0248109cd8234d0d8c83e514ec7eb6038b52036632f4c6ae739452c547e32cf2f388939b04605ca4d94482f51c27ebd16a406c),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1419 : C 2401111 3702111 := ⟨half 1 768 2084106024 16 0xb181afb6acc2aaeeaa8ba934a43aa3299f789dc89798969c9414922e913b91088f2c8cc48bda8b898a0f87bd865e84f281187ee77d4c7c087ab878a8779a76567524732c71f471b270f56f0f6d7c6cc66b616993646862b8617460d25df95dd85d3c5d065c0a5a7e599457db56615577549a5388521d4fbc4ee44e184cc84bf84bcc4b4e4a0a491748844796466245ed4458432f427940f8408c3ea63e283e043d5c3c543bcd3bb83b2b3a92399638fa38d936be36633528349832883234315c30ba306930582eec2e9e2e832e052d3f2cca2b082a4d29c4295828e8283827de2772270c266425fc25e625a72505244223cb2331222c217820e8207c20461f531f481f141f021eae1e2a1ddc1d491ccb1c7d1bd81b5f1a941a4c1a0819981944191a18ae185d182c1776174f16c8166515a8158414e214b814ac1474141c13ef13e813b91386133212fe12f3122111b81188111610d810bc1074103e10230fa40f8a0f810f570f150eee0e580dec0dc80d680d4a0d260d040ccc0ca20c8d0c570c160bbb0b640b280af80ad40ac20a710a5c0a560a3a0a0e09f409c30999097f094808dc08c4088b0888086c085e083a081f07d207c5079807770738072c06f606e806e406b406a50693068206660651060b05e805d805b20594057c056a0561052e052b051d050704fa04c804a404980478046e046204440436042f041d03e903cc03b803a8039c0396037b03740372035a03410333031802f402ec02d902d802ca02be02b502970288027d026802640252024c023c023702310222021b01f801e601dc01d401ce01cb01ba01b901ad0198018c0188017a0176016c0165015f014401380134013201290126011e0111010800fc00f300ee00ea00e700dd00d800cc00c600c400bd00bb00b600a800a2009c009a00990093008f00880084007e00770075006c0068006600630062005b005800540051004e004d004800440042003f00380036003400330031002c002a0027002400220021001c001b001a00180016001500120011000e000d000c000b00090008000700060004000300020001,by decide +kernel⟩
theorem c1413 : C 2401110 3702111 := j 6 0 c1414 c1419 (by decide +kernel)
theorem c1397 : C 2401100 3702111 := j 5 0 c1398 c1413 (by decide +kernel)
theorem c1367 : C 2401000 3702111 := j 4 0 c1368 c1397 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1423 : C 2411000 3712000 := ⟨s 1 5 (s 3 1 (s 0 2 (s 1 4 (raw 2 60 14 0xb1316263b10b13237076219504ec11b83b10ca82f409d823708701a4065417a051013b04380fc03480bd02d00a2023008701f806c01a405a0150051011803f00f003600b402a0090023007801c006c0150050012003c00e003000a0024007001800500100030008001) (pg 2511000 36 5 0x8421084220884118826088a130d2619d6333c72496d2)) (s 1 4 (raw 2 80 15 0xb130b130ec4162623703b106540b1313b023703b106540bd013b0237043807620d2019502f4051009d811b821c03f006900ca817a02d0051009d8118021c03f006c00d2017a02d005400a20118021c03f007800d801a402d005400a20120023003f007800e001b002d005400a00120023003c007000d8018002a0050009000f001c003000500090010001c00300050008000c0010001) (pg 3511000 48 5 0x8421084210844208c4118c22284821a44419c49199e361925b1989a9b69))) (s 0 2 (pg 2512000 54 6 0x410410410420420810c20460421411831051831cb0c62070d22451cf4891ce8421d26152766cf56d) (pg 3512000 72 6 0x410410410410410820430810c30421411020c41421031c22431881c33062451cf18c2473866c21d228e54991238d3d5b443a46d5a92))) (s 3 1 (s 0 2 (pg 2711000 48 7 0x20408102040820208101060808602082810c0c486061c5830c3c1921214b12125508924b44b6363e136) (pg 3711000 64 7 0x20408102040810204102020c101060c0820a042020624104061c109061878318184852c186092a18d8924291894848d8f844921b7e4a89b)) (pg 3712000 96 8 0x1010101010101010101020201030201030301020501040203040502040307020903060807030c060905070f060c09070e061b0207120a0e150924120e0d0f152d040e241b152a12510615361e2a3f1b0864362a272d3f870c2a6c513f7e3610)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1440 : C 2411001 3712001 := ⟨s 1 5 (s 3 1 (s 0 2 (pg 2511001 72 7 0x2040810204082020810104041010c0410402043030c0c3030a085830214603062c3890a34488142478638144831e904892044a9b1e9c88a3078d9c224aa2a) (pg 3511001 96 7 0x204081020408102041020208082020c1810410081080818606082030a08109060428c060c5810c240841a2430214247860c58289063c51a12248110648d83189c88a2418f1b384491240895095a7a71b0e51833)) (pg 3512001 144 7 0x204081020408102041020208082020c18104100810808184040c1040614102120c085101018316043090210386121810a121c4060c582820e0c78a1c3048920441921c3418c2a4888a083831e365439124490222a544ad2e1d524361ca0850cc4b65438c8948fdb3354a895a5c8df9566d9b10a199fbf37559452bfb651)) (s 3 1 (pg 3711001 128 8 0x101010101010101010102020102010201030301020401010402030603020403050202090301050c03030b01060901040d0906020a090f0606160509030f0a1a0909101103121b030c27110a12061e1b1c11121220220f1b092d1e4e1b0714303309363819092475331e36125a515433363660662d511b55325aea51153c9099) (pg 3712001 192 9 0x80402010080402010080404020080802020080c06010101002010200806040100c04040181404020480c0205040100603058040c09008100e0604818040a0481c1006030580a020380c1e0a07030120908044061207034060c0a848220a020380c1e0d8540e11090484022078182a091685c0e2a1206c0e14040a066091b0a81c19048907e3619878182a091685c231f85466361b040a066168487e1b2a8c88a153f1b0a2151e060f0990d9708c7e1512c366c5ea8844772d090fc365519114695e8fd32a2510c1e1325e8c518517fa599e3fbd51088af)),by decide +kernel⟩
theorem c1422 : C 2411000 3712001 := j 6 0 c1423 c1440 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1450 : C 2411010 3712010 := ⟨s 1 5 (s 3 1 (s 0 2 (pg 2511010 72 6 0x410410410420420410430811410421410c30c70860c21480c318138324910515019208718f609248283a896cd38c3cf8cd4b61954ad) (pg 3511010 96 7 0x204081020408102041010204182020c101020828106041030e0810406082820c0c1860234083120c3040a148060c301070c3c312122440a061d003126c4841c3078f4634912205031524b49363470c1e125631a)) (pg 3512010 144 8 0x1010101010101010101020101010302010302010102050103010203040302020403020502060303060107060103090306040505070906060c020706010e0612090207080a03070e1203091b09040e0c020d0f150e0d12040e1014061512032a070b361a0715181e09152a1c1a091b08491b0c2a2406272d0e312a27422a303c123f36093846152110924e153f485a1b)) (s 3 1 (pg 3711010 128 8 0x1010101010101010101020101010302010302010102050103010203070202040302050206030306010d01030903060405051006060c0207060f06120909080a03072003091b09040e0c0f0f230d121210140615122d12361a011b181e0915461a091b511b0c2a242d2d69273636303c123f36414636a24e0351485a1b3fd24e) (pg 3712010 192 9 0x80402010080402010080404010080406020080c0401008080a010180404030200c04020200c0405010180603030040e060080c1203030100a05038240c06060080e06008380c12048080e080500c0e0e0900c121b048101c0c010341e150703424040704028060a848062a0382c6c1a008182a180f0242a2a0e068121b04124360c150900c2716838622a138d8182a180f0243f1b02470460a88420922700c243f24168363f0e188a84e0d94430db0d0dc487e36048e005438a9267e3aa88487e482d06cb603a8836a8690fcc630db0d16c3f5eb621c51)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1460 : C 2411011 3512011 := ⟨s 3 1 (pg 3511011 192 8 0x10101010101010101010201010102010201030201010204010103010203060102020403020302020603030105010b02010309020106040501040d030606020a020706090606050d04050903050a03071a060309100b0603040e0c0f030c160d0409080a12060a140615120a1112120f11160c0e1c090f1e09152c1a0812090714302112090c0d1d241419092442270c1b185412110d3c123f360d11231036362d3342242a1a3a1b2d28321b3f844e18361b15cc2241361b2427576c3c46206c) (pg 3512011 288 9 0x80402010080402010080404010080404010100406020080404040080406010100c0802008080404018080602010180603008140207020080203048080206020140204038180606030081402038180208030180a0d02014040701814140303838180601824200b0300c080e060081a0306054020d02024100a020380c0a0a0182a120181c22120382c1e110b0301c070a8241e1e048380e2a0106810120481c2808140842409060343a24030383209120386203138303618150a82411068f0241c118d812040888c20360a884201d19908482a0a814741b168a0641b1505438620313830360d854a87811104341c0d8904e11231b0242a23080d82a49824ea24110bc907e051d06c3313940c8362a189521b060ccd230510fd26574c91104341c1f87e0f11230a2873c39cfc3f2a16d961275120885e288fdf814aa19a2254289b0ea33),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1463 : C 2611011 3712011 := ⟨pg 3712011 384 10 0x401004010040100401004010080100401008010080100c0200401008040040100c010080301002004020080400c0200c020080600c03004050040701002004030240200406010050040401c0600c06018020280201c0600408018060140d010050080700c050280301c0e0300600c090400b018030100e0300203403030150040d010090200a0100e0180a050060541200c070441201c0b03c110580c03801018150240f07809038070a802068080480901c1402028084120240c0341d0900603819024240383100c270301b0601e0302a048110343c0481c08c36024040442304036054210401d0cc420902a00c120143a06c2d0a03206c2a0541c18806138180d81b0543c06078088410681c06c2409c111186c0482a1180506c6c0a89302475090220bc4816824028740d83309c50190361506201ca206c0c0cc690c0a20fc630c05726444208340e07e0fc0f0888c144871e0961447e0fc5416ccb048ea12044178510fcb4120145506630c4e150511b0750ccd2510361f87716c0f145441f9b906d5f16c111988d1a0705e81e570a2264753c12c288fc4981528545144242653b24088578bd4a490415cb33186270a85e8bd0b466690f3655683b8d43cd7a2f4fc446610dabe360cc468d008cbdbd03cff132924ea3f0f35115f26676,by decide +kernel⟩
theorem c1459 : C 2411011 3712011 := j 1 5 c1460 c1463 (by decide +kernel)
theorem c1449 : C 2411010 3712011 := j 6 0 c1450 c1459 (by decide +kernel)
theorem c1421 : C 2411000 3712011 := j 5 0 c1422 c1449 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1466 : C 2411100 3712100 := ⟨s 1 5 (s 3 1 (s 0 2 (pg 2511100 72 6 0x410410410420410420430810450420c20460812411430c41c40c62460c24060c53880cf24930a2cc2526cb1c91b01cb24fa9826d6db) (pg 3511100 96 6 0x410410410410410410810c20410830420c20440820490411030c40851031022460c228618314e2030cc24930610b3093062912c72467921cb24f5166092646db58e48c87f39649e)) (s 0 2 (pg 2512100 108 7 0x20408102040820204082020c1010214082060808604042050214183081c2030c2008606088060614387100c7890e0860a1630107246018b0e243300e2c48f2a54c040ab009b2a1921e42a8a8e51204a12a6c40ab0e0aa136b5fbfa83dbcd) (pg 3512100 144 7 0x2040810204081020408104041820204103020818202101020210281021018308082840610108021818214183030a1c388060c6090e08606082c6020e3030a1c0c5871218f120e1c2091e5009530102894604d950c5871218855151c5891e5425095362055804d8a95186d6bc06fea0f3672683a2fc94254d8814c7358bf))) (s 3 1 (pg 3711100 128 7 0x2040810204081020408104041820204103020818202101020224081080c1840414203080848606085060c0c28e100c18c1224606082c6091818511161c4863c4838b123ca1630244a4366cb0e24310a43638b123ccd095364ad362a84dad790a41b3672851a309536498f6515509b5a) (pg 3712100 192 9 0x8040201008040201008040201010040602008040403008080602008100402008100a01008100603020080a04018100408008180602050180c030281c0e080180c18090380818060202c1802038300c0a0700c1607048183c120381c08090785002150c0100a09118043615030581c120608448060a8382c120f0a812210a86c100a2c0086c150a830362d1e00c7e480603c361c2680ca23f09108543608050c64d0f8487e2a210d8b47e0d8589a3f288603c6e4d019443f1f890a2875a0257a9a1f0905a512a39c12f35e8d8589a3f288603c94b9d26bd)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1478 : C 2411101 3512101 := ⟨s 3 1 (s 0 2 (pg 2511101 144 7 0x2040810204082020408202080820204281040c08102181010c0c085060c1020e101810a2418306084870c0c28d0220185141c1090c1850b0e144831e6c4820e2430a224420716247a706385091e78a8636048923c84aa210242a8a26c30b146c91e66cc6154208cad63104aa72b45507e4a8836688a5ac6ff318363e332) (pg 3511101 192 8 0x1010101010101010101010102010201020101020301020301010104020201060301010403030202020504030103020903030302090106060301040d01080303020a070209060606040b0705090309060a1109020709060a11030e04070b09030c1413030e0a0909061e15061b0111040e120c140d152208090516121e331b060b0a0714121e33092a0c152102190924310b39092a390b10120a503f125103330c161436243c273f66181b0f4204325a62375112211e15725a14851b7e243f63)) (pg 3512101 288 9 0x80402010080402010080402010100404010100402020180404030080402040100802040100c02010200c0602010080a040180406020400406030180812010301806010201c0c010400c06020501c0407010180c060202c0e050101c0609030281c03048080e09030282203070100e0702024060c0a0042403070280805048183a010a8182a0600844080e09030280d0a8541a08048142c120b81c54090d818160a03850100a0f0cc0e02150302a15060083209120c416031b024542a0782c201205134062e088487e12018cc18160a0d820141e09c7e0e1889c301b07908083222854c41c0d8587612108782a540f16828850a818b822120fc7e240319888284988412a20d81cee1c310b442301b079185b04a2866bb1c0d812233b090843c690f168755e8a89a4618910905116b181954088fe4c5449ac46c0e2a9687efc2d3f4223c),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1483 : C 2611101 3712101 := ⟨pg 3712101 384 10 0x40100401004010040100401004010080100801008010040200c01008030040100404008020040400803004010100300c02008020140400c0100c020200100c0300c02024010180600c0101007018010200300c02028070080700806018060100b01c050080700c090180a038030240201c090180a044030380401c070100900c0c05001048030380a0100502406074010540605406004110100e0480c0500d0540f0180d02009014160481701c2a0241b0180b02807050080281e0cc070082a030150540c00819024240c40b00c360242a0780c03c0b040120284d00c2e044120fc1200c330301605036040140f0270fc0e07c1209c1806c0f108040c845054620701b0583b04821078150f0180785a0508505406170220903f0fc240184b06c440a093084092881b01c770703e0902d084300d81e2305b0248a0cc36214380d80908c76090420f0a20c03c2d0752f42a134460c444120510b4c6030962f8110fd2615051108b10d80e1545a0fcb41205a3f4110f18f0fc12450661b0bd134701b0121189b144cc1e1b918c1b79851055651509a2308718c902885a6911106d9e264a263ca82881b1a5621b01c2a8b4798902d1fa0895f8dc7e39cd224ccc360f321e520908c4da3a0ccbddc8fc3ccc684ca20a8ff438bd7711843af70ccb4,by decide +kernel⟩
theorem c1477 : C 2411101 3712101 := j 1 5 c1478 c1483 (by decide +kernel)
theorem c1465 : C 2411100 3712101 := j 6 0 c1466 c1477 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1486 : C 2411110 3512110 := ⟨s 3 1 (s 0 2 (pg 2511110 144 7 0x20408102040820204081020418202042010208182020c182021c1010a0c101081c08306180880c0c10712101030a0c5820c0c7820e1818c142c18912205031a2c5871218a8d1c1c286123c49a0e189095a18a851a2521e42246a91c28f094e8498e2a6c90b689d5151e48dad3738a9234ddbd024fc7a7369a35a2d34da7) (pg 3511110 192 7 0x20408102040810204081020408304040820404082060808302081010e08081080c1010808281060c202022028106083830c101030a0c5820c0c18c041c303181820b062448808181870c2c584062431512107070a1848f122c7870c4848920503150a344961c48621123469c1c286121254921263860936485b4363150a163c91b5a6d0ad2a48d373670a3c24fc7a73698e2a6c90b4d369d3d4547923636fdb6372a921b33b90cd)) (pg 3512110 288 8 0x10101010101010101010101010101030201010202010102030201030102020104030201010403020104020501030304020107010501030207030604020305030407020603030c02070601020c06040b0309020708040603070608030b040309061509040e07050204090f090b010e0706120405091013010615050d0306160e070b0c21090d0d07150e0a0c120915121809130e0c091b080a0b3419020c2a0a0b0f060c1b2d0e0d21032a15121a280f1b1c143903123f0f270912261c2a15211014164d1b270b1c153f2a1e24361b3f1c1a481b16232a241b19501e214d4f1a3106247e1e212d12244c8c2a276309235b3f364e16622d51543cab09365b5b34751b362c46547e320d933c42e751344121543fbd7e4d0d6cf3bd544ed8464d69),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1491 : C 2611110 3712110 := ⟨half 1 768 612972360 15 0xbff57afeefcddd8ba0d69facca5898acc355baa1c5388a489487689b4fbc9c6936166644bcc96d32a9a50549178cc516722744458865f0c2213940f87ff8fca9f533e047b66f151de6bbb8754ee659c7a38d96db0daf9b123528686aceb994432466388c57185d2ffd5dd8ba0d7342d3f5994b13155baaa85438a7114ac29225136a0e13ef271a4cc897e12f325534a0a9061198a2ce44e888b10c2213941d081f0fff1f953ea67d20f811e2a3bb87620e659c7a37b06db0daf9b123528675cccc194432466388c57185d2eec5cd0b7c16c82cca5960b1315a82aa85438a7114ac292250709f793e8271a4cc897e12f3249048308dc11672274445886c10c220e840f87ff8fa41f023de078a8eee1d8838f471c0dec1b9036d86c48d681a9433306540ca218e2315c6040bbb17342df05b20b2c16262be056a0aaa150e29c452b0a0e13e827604cc897e1290249048308dc113a222c444086c10c220e840f87d20f781ea03cc07770ec41ce038e06f60dc81b6c35a06a50ccc195032886180c0817a02e685be0b6416582be056a0aaa14ac294050709f413b025f84a409301248241847808dc111021c0436083a0fa41ef03d407980ec41d4039c071c0dec1b9035a06900ccc195031806180c0817a02df05b20b6016582be056a0a50144027d04ec09a0129024c049208f011b82220438086c10401f803de07a80f301d4039c071c0dc81b8035a06900ca818c031006180c0817a02d805a00af814a028804ec09c01340252049808f011802220438084010401f803d407980ea01ce037006c00d2018c031006180bd016c02d005400a50144027004d0093011e02300438084010401f803c007500dc01b0034806800c6018802d805a00b00150028804e009a01200230042008200fc01e0038006e00d801a0031005a00b00150028004e00900118021003c007000d801a0030005800a80140024003c007000d0018002c00500090010001c00300050008000c0010001,by decide +kernel⟩
theorem c1485 : C 2411110 3712110 := j 1 5 c1486 c1491 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1494 : C 2411111 3511111 := ⟨pg 3511111 384 9 0x80402010080402010080402010080402020080802010100802010100c02010080c0202010040c01010040204018080202010080a010180c02030100410030100406020380802060200806010200c14010101806030102804050101806060301808010500c08050480c0a040300c0e06058240404018240c0a058180604050100e0503024060c0482c040d0200c0c08050241206050500c0f030141a0900844080e09030061106824180106850100902828181204854241a0384c10060580412070a048161310848120c06844180a0583c24020c824481b0b02c0c27060242418010dc1610090280e0d1e0485a120789c1a0e0188c200c0b0506c24048344c270d89006270d088301b07878480419004343f1b0b044151c86024210186c2a04370847214071046c1b1209c66240f0845a3603118404414144842109068b6240d8d890064108c42301b0782a272819004342d8b0c6580e89c5409348c048421e0c9b81b139c88831289b0126e03938cc48288b4b46c062649c6d282881a77330d16c481b18c12511f832084631aac782ab294408683a904b0c63193474a209348c0cc3c3cd8c631b1391e822d98944d8,by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1495 : C 2412111 3512111 := ⟨pg 3512111 576 10 0x40100401004010040100401004010040100402004020040100802004010080300401004030040200801010020040200401010030080100802008050040300c0100c0200407004030080100c0201c02004060100200c010100301006004020180300c0202802014020180100806018060100102803010050080700c050100600c070180800c090080400c090180a02c0600c040280401c0500804024030300902c010040d010030180802804014090180a04c010180f018050340301801044040380702c0c00c1103409030010340703408024050280c0480903807048180080704c080180b0040901c140200a02c130841201c020300d0440c0280b03c0603002064090900e0341602c0300c2703009048180082803c0b04012028070343900c12070110480f09c090100e00c230400c0581405421040140240d0982706c2400c0b07015014220601b03c1e090040c8010682a0541c0682c070060541608c180482100c1b054041401e084390500e1041a070150182409c1108824078210b4120900611820110280a82710821024090685b0901b01c2f120060586202823084300d81e054271405b024020d05401c2c0bc341601d06c0c0a80908c460c0241083c0c80d24c3c06c271c8440c4510d03802421134070fc0f08844120510b44d0346c030991386d0443f1504e03477150120d04d1a4480d80e154091443f030f00504618c9a0443c0a9111503f048041a0750cc0e160c618c4d0e8361b0121183116c60330781f8753186306c1b1388f2085b18815234681c0121089a2301e1a463240a21683f16c1a3c1110849c3f0152108d2701a3b8571442426469348901b01c2a8b401c8f09db92d0511d534088cc24d8f2a01b18c2c2ec152f42d1981c2c1cb21ce709d440908c188dd3a9470ccbd3f0ea09d653f036270e70dd045e82a3fc1b340e0091b84603c34929738332d07e2da7d3f0bd1093857c990a908948343d4e72b8a25e8d224d114811055168,by decide +kernel⟩
theorem c1493 : C 2411111 3512111 := j 3 1 c1494 c1495 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1496 : C 2611111 3712111 := ⟨pg 3712111 768 11 0x200400801002004008010020040080100200400802002008008010040080080100400c0080100200c00802004004020020020080080100800c010010040080100500200c018010060080080700200c010010060080380200201802002006004020030080180080200c00c018020140080280200c0040100600c0180200101400c0200500401c018050080180180700c020018090040100180900c028058060060100500400e0140100401200c060090160040080d00800c030080140100280900c0280980100c03c0300501a00c03001022010070070160300181101a0240600101a0040300d0100240280a0180480480e00e0480c00200e04c04006016004048070280200500b02608409007004030068110180280580f00c030010190120900700d02c02c0180304e030048120300080e00c01e02c0801201401c068390060480e01102403c13809008038018230200300b01402a08408014012034130270360900180b03800c090050440600d80f03c09002032002068150150380681601c00c0540b0230300481080303605402038030078108390280382081a0380540302404e0441102403c08416812048018230050361101402a04e108108090120682d82403601c1784800c0581f02401408c1083006c0780a8270a016c048020681500382c05e01c1685803a06c0602a01208c230300481081e03201a18c1803c03609c390440621441a0380120842680707e03c110440901441684d01a1b0060960061383681107e1502700d0ee150090340161083484806c0382a8090a20fc060a8090050230631340441e02a1861382a03f024010340750660382c06c0b418c2683a06c1b00904606216c078511981e03f07518c18c0d81b09c23c4105b0221440a88d0d01c0090421342300f0690c62405105a07e16c0d0f022206c0309c1f80544208d02a21c0d0ee0ae1441207e0361a4690900d8070550b400e23c139291202d028875268088660931e62705401b0c60b05d81517a0b43301c160360798871ce09ca20241181886a0091d451c198bd1f83a8139651f80d84e02118c0dc820d81440a87f81b1a008c5e8243704601e0d2252738198b40fc2d8c98ea1f82f41b00c27057c4c82a210510870341ea39c570a22880d869093222480881542d0038b615f23c4d0948510a23a8d68bb196444198f307e69c9c15006c318e71a40b44101b929360798870bd222139681dc2ae144091d45e80fcc6176062750272ca20a3cc3617a0a24ec372083605102a1fe438054d68755f68c10e0f32be16da08664c85b026ad93a87e0289291088c41fa3710e4c82a210510a102a99556a1d5e606c3484994babe7aa2651b81c5b0af83a9c74d0bd0511d456a294bb1965107983f2fd0a29c034a370d94a1a40b44ecdeeb50994385e9113e971c9f43ba37144091d441d3961f98c2ec8142716fab5414799e60a24ec3706eb336c0cc1fe438,by decide +kernel⟩
theorem c1492 : C 2411111 3712111 := j 1 5 c1493 c1496 (by decide +kernel)
theorem c1484 : C 2411110 3712111 := j 6 0 c1485 c1492 (by decide +kernel)
theorem c1464 : C 2411100 3712111 := j 5 0 c1465 c1484 (by decide +kernel)
theorem c1420 : C 2411000 3712111 := j 4 0 c1421 c1464 (by decide +kernel)
theorem c1366 : C 2401000 3712111 := j 2 0 c1367 c1420 (by decide +kernel)
theorem c1174 : C 2201000 3712111 := j 1 3 c1175 c1366 (by decide +kernel)
theorem c1006 : C 2200000 3712111 := j 3 0 c1007 c1174 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1500 : C 2220000 3330011 := ⟨s 5 0 (s 6 0 (s 0 2 (s 1 2 (s 2 2 (g 2220000) (pg 2230000 18 4 0x11111131233255695a)) (pg 2330000 24 4 0x11111131233252369546ffa8)) (s 1 2 (s 2 2 (fL 3220000) (pg 3230000 24 4 0x11111121123324156455ac3f)) (s 2 2 (pg 3320000 24 4 0x11111121123324123645546c) (pg 3330000 32 4 0x11111121123324123645546c3fa8c5af)))) (s 0 2 (s 1 2 (pg 2230001 36 5 0x84210846110c41114a4124a14a0ea2a857c8e2ac5725) (pg 2330001 48 6 0x410410410c10830810850831022450431881ca14a08644a3c344a6156453de1a28f2649)) (s 1 2 (pg 3230001 48 6 0x410410410810420c20421011440841450492040ca14a09214b38344a50455916d1a250f) (pg 3330001 64 6 0x410410410810420c20421010831021051410c62040ca14a08630528138344a5043096453de1a250f851649a4a7bc33f)))) (s 6 0 (s 0 2 (s 1 2 (pg 2230010 36 5 0x842108461104431142430cc5120aa1b15141686c3fc9) (pg 2330010 48 5 0x842108461104431142119866288462a86c52128295e6c3fc98295eceb0f)) (s 1 2 (s 2 2 (pg 3220010 36 5 0x8421084410882218881090c3094a2414e31b14468d54) (pg 3230010 48 6 0x410410410810420420c21010441830451422051c30cc28434314550660f1592502a830d)) (pg 3330010 64 6 0x410410410810420420c21010410c60c11450821851c30cc2841090c51453c660f15024940a29e30d6893cff1281452d))) (s 0 2 (pg 2330011 96 7 0x204081020418104041020208281020c20206182810208305061c1870a2810612202851e0c18e143c49108248050a28f06263c5981e8c888122500a3cb4da61a30db01e3e3222049cadaa516e93268c36c07afcb) (pg 3330011 128 7 0x204081020410102080820404104020408308081810a140810418283080c1870a2810208241850a1408e060c70a1e1420c0a104900a1451e0c1868f162478f2444888122500a145168f189868c0a5980f1f19110244939928f0c945ad99993461b603c7a0cb6e35024e49d9d5aaa16ad))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1536 : C 2220100 3330101 := ⟨s 6 0 (s 0 2 (s 1 2 (s 2 2 (pg 2220100 27 4 0x1111113111332235338155569f9) (pg 2230100 36 5 0x842108461084631086518d01294a64bd2153cf27be56)) (raw 1 96 18 0x91051220a3057091051d01060ae101d03a020d2f0305709ab0203a074041a5e05cd0157c04d581194040740d2f033900b9a02af80a8c026ac08ca01ef006720177005cd0157c05460129004650113003de00e10033900bb802a300a50025200898021c007d001ef00708018c005dc014a004b001290044c010e003e800e10037000c6002d000a500258008700210007d001b8006c00190006300168004b00108003c000dc0036000c8002d000b0002400084001e0006c001900058001400048000f00030000b000280009000180005000100003000080001)) (s 1 2 (s 2 2 (raw 2 72 15 0x9ab09ab0ce413561ef033904d588980f781c20339052808980f781c2033906300a5012c022603de07080dc018c02d0052809601130210038406e00c8018c02d00528096010801e0037006400c6016802c004b0090010801e0037006400b401600280048008400f00190030005800a0012001e0030005800a0012002000300050008000c0010001) (pg 3230100 48 5 0x84210844108423188420946321025294c61b4490a9453c9ef90a85cb979)) (s 2 2 (pg 3320100 48 5 0x84210844108423188420886319081290253186d12428129837bdf214085) (pg 3330100 64 6 0x410410410810410430c20820420c30c41011440451860cd08904808a1470cf3cf4824041593861560de78f56c2ad168)))) (s 0 2 (s 1 2 (pg 2230101 72 7 0x2040810204181020418202081030a0c082100428108143020e28289020840f0e4818c0a2838b0c402990a50c8630291012a74cad0a2940b66c2c021ef0cb2) (pg 2330101 96 7 0x204081020418102041820208103040c1810420085020c0850c0838a0a240820c08787063c18c0a2838b0c402990a3c2960618c0a4404a9d3225205147850b424980f92087bc32c89116e7a81606febcb33b879e)) (s 1 2 (pg 3230101 96 7 0x2040810204101020408304041020404283020820402140840a181040628182120410814143841c0c605141c58208402990a245990c605141c04a8c223c52d0a2940b4e31814880879b42659236e28a502c0f1b3) (pg 3330101 128 7 0x2040810204101020408304041020404103060410408042810604286041018a0608481041810a0a1c1811c0c605141c582083020532144860a581863028a0e02546111e284a40a28f0a168430c603c2c4043cda132c89116e28a3c28581bf48cd69e33b85843de1091c89116e79565ac))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1557 : C 2220110 3330111 := ⟨s 6 0 (s 0 2 (s 1 2 (pg 2230110 72 7 0x20408102041810204082060810302101830614085040c285022418c1204507101410b0e1848f1e0cb05124050f1638c855a3c3212a48d8564586c114dd19e) (pg 2330110 96 7 0x2040810204181020408206081030204183060c2810a081010a14089063048110083880a081880e1848f1e0cb05124050a0a2c5833214a981e19095246c2a81458689702879b1a8cf2d42aa58fdc65692c635919)) (s 1 2 (pg 3230110 96 7 0x20408102041010204081040c1020404084060c181080428206142810c0c18a04240840c1c1850a085870c2478f0608a051240504162c70c1a14f0f1e1908b1448d852878b0d1ec8537467862142a92271e2b219) (pg 3330110 128 8 0x10101010101020101010101020302020201010103030303010401050202010505010603030a020901040402070305050203080706090f0f030210040509100a0406050b0b030c0d0515090f0f06210b0a121b0514140a160d0906320a0f1b0d231e0c21212a24270f0a501419131a12630d141e191d1a370f3c411942272d96))) (s 0 2 (pg 2330111 192 9 0x8040201008040601008040202010040402018040203018040403028040a010080802050280404070181c0a09008080c02038200a02018200e03018240a0a038200606080040809080140a0a0282c16030304c0a0a0585c020f03074080d04024121b028283c0a0582c1a090909814030606c1a210103c1e2d0c820341009044500f0f1400a11018b424570603434180c874343707878be1910844202728888a01e04a202841110185a2d2d8b09618270c064371b9045a5a5f0c81e3304a1c82a52a8904e4e499f4508228168aabb0692cc633185803255) (pg 3330111 256 9 0x80402010080404010080402010100802020100802010080c06010100c0204008140201010040a050080808030181c0602048040402020080e030281404030081c0e03018240a0a038200602020300801020242005028100c050582c0606030340a0a058241c010781818110202c040804824360505028280a0582c1a09030304c0a018300a1606884040f078304219040682012088044e0f0505078140284406130d04848330603428060c0643a1a1b82c081e0f1043221088404e0d1009044500f02466550a0dc1422030b45a241b8b096180d0d060321b80c68411687878be1903c66090c8809c4130910aa24138f024933e8a1044406168aa055b0349663198c1386032064aa6e4116836997f8f082640f198250e4123d0837551209c9c)),by decide +kernel⟩
theorem c1535 : C 2220100 3330111 := j 5 0 c1536 c1557 (by decide +kernel)
theorem c1499 : C 2220000 3330111 := j 4 0 c1500 c1535 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1570 : C 2420000 3730001 := ⟨s 6 0 (s 1 5 (s 0 2 (pg 2530000 36 6 0x410410410c10830c21420c62451063c624a21128f312b521d4798) (pg 3530000 48 6 0x410410410810420c30840420c610514418c0c624a20c14a3cc49440948751e6243deb64)) (pg 3730000 64 8 0x1010101010102010102030302040102030604050504060c0306090a080c050a0f0c121410091207141e18240f1e2d240e283c301b36153c5a481c502d5a876c)) (s 1 5 (s 0 2 (pg 2530001 72 7 0x2040810204181040c10104141030808485020c3080e182051408311143c1891028c15241c28f3c189104678a19126c70a3d21fcb1eb543224d9869b4f259b) (pg 3530001 96 7 0x204081020410102081820208201040c202081428106184040618205140830c0a2808e062440a2810609241c28f3c18910283cf03226449b1c28f3c1890d858c3d6a86449b1c28f16da12ce59bf67ad50c893651)) (pg 3730001 128 9 0x80402010080404010080806020080808010100c0802020140a01018181004018180805050080c0c02828020e01824100a0a01018090901c0a0f0f01824100a03c3c0308864121b070283c3c060903605188541e2d140c824360e050782d2d024664b0d944541e2d140c824361441e551f0fc5a873c2586ca22a0f168870cbd4369970944ee7c3f16a1cf0961b288f3)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1581 : C 2420010 3730011 := ⟨s 6 0 (s 1 5 (s 0 2 (pg 2530010 72 7 0x20408102041810404103041408106181860a081060a281831228409101428f0c1890f3c244871428f180268c0f1eb49121ca16c1326d81e3d6a4039d216ad) (pg 3530010 96 8 0x101010101010201010201020302040101010306030105050202060507030303090a040409030505050f0606120f0510090909070a0a1e0c0c011a090f0f0f2d12120e14142d0f3002191b301e1e5a24240319351b2d2d2d553236603c3c0582)) (pg 3730010 128 9 0x8040201008040401008080202018080801008040606018040a05010080c050380c06030482808040480c0a050283c0c060903c0a10048241207050283c0c0600434090783c1e2d090481c140a0b41e3001064361b0a8783c5a1209006191a86c5a2d1695464361b0a8783c02a085a900312ca2511f968b4aa321b0d80925a7ca20a3ea1d0eff4b289447e5a2d01f86)) (pg 3730011 256 10 0x4010040100401008010040200402008010080400401004030100200c01014050040100806014030100300c030100502802008040240301405014010380300c060200a03c050100c014040240901c050140a078060180c0040f02c0903c0f03c030441102009024120380a028140b40f030240080d030050581b0540f03c1e0a022040120482400c190502106c190502d0b4090cc190681806c1b0d82a0781e0f00512c37034200906c018270900f108130f8170a02d0b45a1e0320d0300d8361b00912c3c18c51028410f0191b88706c9912c4e12051144261f02e1405a168b403ce1294271806c04533048751b02d318391f4821e08721d0e5a09627090288a2130f806c41280b44a4f3078c32d04b52995144226a4e13a8d83ccf31c8fa410f04390e8702da8def1d520510336a5f00d95f51087948ab5dd865a1956572a),by decide +kernel⟩
theorem c1569 : C 2420000 3730011 := j 5 0 c1570 c1581 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1589 : C 2420100 3730101 := ⟨s 6 0 (s 1 5 (s 0 2 (pg 2530100 72 7 0x204081020418102041830408182060c18802142010a184861224088043c3831e3018f24582920e50296066032d2a256a4121540a59087cb783e109904b719) (pg 3530100 96 7 0x204081020410102040830608102020818306102010a100850c181860e0848110085050e0c78c063c90220102920e383052c0cc063c3ca8946292090aa052c0cc060f96a890f84264121540a197e6f49e33b87f8)) (pg 3730100 128 9 0x80402010080404010080402030180804020080806030181008010281002050301806060380812010400814050380c1e0c0183c2402080100a12038380c050b00c30060f03c2a09118284809028a0142c030c0180f1b054541207908124809028a0140c8fc36690f064a61b079e03c8409240482d51034647e1b0b58c1b192986c1e780f096bd28cecb44b7c9445b68)) (s 1 5 (raw 1 384 26 0xad57fa15aaff439c7fe0ad57fa22ab320738ffc15aaff44d0aa811559903f08b80e71ff82e39980a325a026855408aacc81f845c0738ffc1bbc28066b8e0171ccc0540ba01464b404d0aa811559903f08b80f688803778500d98780335c700c9b5802e39980a8174028c96809a155024fae0088f68020a12007e11701ed1100700f801bbc2806cc3c019ae38064dac0171ccc058c0801502e80522d801464b4049f5c01220a00447b4010cf2004142400f688803b53800e01f003778500d98780335c700c9b580314e800b69e002c60400ae06002a05d00a45b002857800956a0024fae00910500223da0086790020a12007b44401da9c007656001c03e006d92001b30f00686a001936b00629d00182b8005b4f00166980058c08015c0c00522d80142bc004f1a0012ad40049f5c01220a00447b4010cf20041be0010509003b53800ecac003a02000e01f0036c9000d728003435000c73800314e800c15c002f76000b69e002cd3000b181002b81800a45b0028578009e34002772000956a00248600091050022ce00086790020df000811800203a0007788001da9c007656001d010006d92001ae50006978001a1a800639c0018a740060ae0017bb0005b4f00166980057a80015c0c00538800142bc004f1a0013b90004d580012ad400490c0011ee000459c00109a00041be0010230004074000fd20003bc4000ecac003a02000db240035ca000d2f0003498000d0d40031ce000c15c002f76000b9a0002cd3000af50002b08000abe00029c40009f6000278d0009dc80026ac00097e00024860008f700023280008b38002134000837c00204600080e8001fa40007788001d380007404001bd80006b94001a5e00069300019c8000639c0017e80005eec00173400057a800158400055f000151800053880013ec0004ee40013560004bf000124300047b8001194000462000116700042680010230004074000fd20003de0000ef10003a70000e5800037b0000d4800034bc000d260003390000ca80002fd0000bb80002e68000af50002b08000abe0002a30000a7100027d80009ab00025f800094800023dc0008ca000231000089800021340007f80001fa40007bc0001e6000074e0001cb00007080001bd80006a40001a4c00067200019500005fa00017700005d80001734000561000157c00054600014a00004fb00013200004bf0001290000465000118800044c00010e00003fc0000fa00003de0000f300003a70000e580003840000dec0003520000ce400032a0000c600002fd0000bb80002ec0000aa00002a30000a5000028800009900002580000948000231000089800021c00007f80001f400007bc0001e6000072c0001c200006e00001a90000660000195000063000017700005d8000168000055000014a000051000013200004b0000129000044c00010e00004200000ff00003e80000f300003840000dc00003600000cc00003200000c600002ec0000b400002a80000a500002880000990000258000088000021c00008400001f400007800001b800006c0000198000064000018c00005a0000160000055000014400004b0000120000044000010800003c00000dc00003600000cc00003200000b400002c00000a00000240000088000021000007800001b000006400001800000580000140000048000011000003c00000c000002c00000a0000024000008000001800000500000100000030000008000001) (pg 3730101 256 10 0x40100401004010080100401004030080100802008010080300c0100804010010140100c01014060080400c06010030080900402018020280501c030040e00c0900c050280702c020100c0100504807014090180505803018120180a0500e00415024030440f0280906c090140a0780a02c210180c0900c03c050c4130080f06c1203c190a4090481109412028140f014058030fc1b024330b41e064021441b02c040785a0782104452048240884a0902d03c550f80d0b0060b4510d82d12c7b06c32010331bc360783c2d03c10809064a41441b1105521c5a12c061dc7c144210305a154b9168630ccf60d864020663786c21c2d3fce12101221cf3288870dcaa5c4512580c264553e0a2168b42a9722d0c606c4b7b0f310410330ff6550e384125966718c24438ff8ad0e4a499b88a24b0184c8aa7c14465487551a9a8d8c)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1599 : C 2420110 3730110 := ⟨s 1 5 (s 0 2 (pg 2530110 144 9 0x80402010080406010080402020180804030080406030180c0a010280804010281402090180c12090082004070401404030401c0c060183c1e030b01412090382814050582c0618008142a180781812180a8482409028a0141606824700a0786c1a230f0781e21108249003078fc5e19168483648068c8321d0d0dc1e780286484270daa03c2d2889cd25a2d0b4c6630d8c8dc4116af4b63225a1c6c0b8f09d2c4b) (pg 3530110 192 9 0x80402010080404010080402010100c04020100402010180c0603008100205010080205028040c030180c0e020480408040101c0605028080608038180c030783c0602080100a090481c140403014160b01830180102854120f078181218058282412048142814050581a09030c0040a0786c1a230f030240f1088412241200c1e0a1a86c281909868241b24034281e0c8743437078f078050c9084e1b092400c1e169444e371916848361698c34490d8c87434208b43c9f28828644b1c9386c0b8f09c785a2595c9ca516ad1680f25b18ea511b191b882)) (pg 3730110 256 10 0x40100401004010080100401004010080300802008010040100c0300c0300404004050080200405014010180300c0301c0202401010040080700c050140200c0801c060180303c0f00c02040040140902407028040180502c0b00c0c03001014150240f03c060241802c0a0481202405050140281603409018300080a03c1b0340e0541e0301203c21084090902400c0f0283506c14064130681206c4803414078190741a0701b03c3c0f0050644209c1b048900181e0b45109c2a03432168240d82d18c1a1241b0c83a0d0380242d0789f1440a0c84b0e44e0d80b118d809c3c1684b15c4e150510b4b42d00f12cc61d4510d864370700485a21cf31d441190964386c0588c21d29138db144962b89c2a01b21c5a774f307896384ab3a8a2084d2106471d4b4438e1414ea2096d21e1c411180b4e19495f3cca24b29454036),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1604 : C 2420111 3730111 := ⟨pg 3730111 512 11 0x2004008010020040100100200400801004008008020040080080100200c0180100400c0080400201400801004004028050020080200300600c020030040240080200401001007006014028020060040380700600c0300300a028038080060080200c0080040200901201c028050080180280b01600c030060180040280a0160240700101e0180480302201005802010024048120120140500a0280280580b01a0240300c048008050030180140b00d01c04c0100f01e0300900f0320200d0070120480880104800c0780a0280840d81400a044018130340480d8090660300681400c0600c8020360680e01b0160100f01e0780140c8210220401380d01c048120220940180f00904803c210130280a80680a0440181682d0480d80082c0960600d03402a06c1900406600c1a0380120b40f03c0c61440503201e0cc048190401381b00b08c06c2205504809c1e01209012c0305104c0a02a02e0460840605a0aa0145a00201a12c318330601d41382a06c190040110aa1b8380120b406c3602d18c0e41e0410c80783301210e21c3601611800c420371541202709c07e1444b00c1320242605015006c208460b42d05507f1e60100d09605a2640d84b0c03a8510211a4104080221543fc360751680d86c0051b8048798720f0208820690c6090870ff01e4108c00604e3849489912057c3a87e1444b00c0331fe2a85015006c4381b81a28821caa0fe1562d0478342581689903632a654a20423480246e8af14a7f86c0d10327505e8f30146e0121cb036390782491863488721c0aa6a4be8a9460030271c210e72c288e1240af8f30636720c0331fe5fa510afa1c0dc0d14400f5280d86e9fc2ac5a0c330c2764a43632a5fa0b5863480241d4a295e6f672cd81a24f657cbd1e6028dc0240995fa7f8f0492654294273cc32a2a9a92fa402870d689c708439cb0a203329a5fbcc18d41d4ba0d3df7e94427309745034510,by decide +kernel⟩
theorem c1598 : C 2420110 3730111 := j 6 0 c1599 c1604 (by decide +kernel)
theorem c1588 : C 2420100 3730111 := j 5 0 c1589 c1598 (by decide +kernel)
theorem c1568 : C 2420000 3730111 := j 4 0 c1569 c1588 (by decide +kernel)
theorem c1498 : C 2220000 3730111 := j 1 3 c1499 c1568 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1609 : C 2221000 3332000 := ⟨s 3 1 (s 0 2 (s 1 2 (s 2 2 (raw 2 54 13 0x3138c4e41a189c9d841a1c20af04ec20d0e106902bc13b09603f01c20d205a02bc12c08c03f01a40c805a02a012c08c03f01e00c805a02a012008c03c01c00c8054028012007803801800a004801c00c005002000c004001) (pg 2231000 36 5 0x8421084220884118824188a130caa19ca9328b40b959)) (s 2 2 (pg 2321000 36 5 0x84210842208841188241044509865218672a4ca28e49) (pg 2331000 48 5 0x84210842208841188241044509865218672a4ca28e21495592a6afc8a5e))) (s 1 2 (s 2 2 (fL 3221000) (pg 3231000 48 5 0x8421084210844208c411846228482194c419c43499457942e548e5a29f9)) (s 2 2 (pg 3321000 48 5 0x8421084210844208c41184411142410ca41106710d265146c324aa91ca9) (pg 3331000 64 6 0x410410410410410820430810c10810850440831440840c70832462850cc1412452921c524b2862590922943e328f0ea)))) (s 0 2 (s 1 2 (raw 1 108 18 0xd7551aeaa47c70d7552b1108f8e1ec305fb41588847c70f618396c0bf682b110a410227407b0c1cb60627017ed05208132404650113a0396c0dac031380b7c02904099202328089d020d006e401b5806270177005be013b004c901194041a00f50038400dc8036b00bb802df00af0027600930020d007d001ea0070801b900690017700578013b004b00126003f000fa003d400e10034800c4002d000af00258009300230007e001f400690019000620016800540012c0046000fc003c000c80031000b4002a00090002300078001c0006400150005000120003c000e00030000a000240007000180005000100003000080001) (pg 2332000 72 6 0x410410410420420810c20440810850460c40441831c52462021434412451c364524738f5050926063e3643a952682993f0aad6633c6)) (s 1 2 (s 2 2 (pg 3222000 54 5 0x2108421084211082310461188a120864098833886932045799c71c8e58114fa1f8e) (pg 3232000 72 6 0x410410410410410820430810c10c21411020c40461031c20c91880853c504e1c348715010a3d414270e18f8ca3d171526828457f31e)) (pg 3332000 96 7 0x20408102040810204102020c10106041010414084040c20108082030e081890c2010506302811214383241c2890e10506125028224287061e8c50f0638e1512a05042a3d80c3cb4ca31e1aa230e496a328c8f2d))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1635 : C 2221001 3331001 := ⟨s 0 2 (s 1 2 (raw 1 144 20 0x82bcc415e62b94420af31a25c15ca212ad40e86c0d12e0ae510956a08b7407b0c07436068970639c053ac04ab5045ba03d8603bc403a1b031ce02e7c029d602904022dd0213401ec301de201be4018e70189c0173e014eb01482013ec01194010bc0109a00ef100df200dac00c4e00bf400b9f00a41009f60094c008ca0085e0084d00834006f9006d6006a400627005fa005dc00594004fb004ec004a6004650042f0041a003fc003840036b00352002fd002ee002ca002bc0027600264002530020d001fe001f4001dc001c2001a9001a400177001650015e001540013b001320012c000ff000fc000fa000ee000e1000d2000cc000b4000af000aa00099000960008c0007e0007d000770006900066000640005a00055000540004b00046000440003f0003c00033000320002d0002a0002400023000220001e0001c00019000150001400012000110000f0000e0000c0000a0000900007000060000500004000030000200001) (pg 2331001 96 7 0x2040810204082020810104041010808082080408606140830c0c2820a24085140818316180890a281910a1448f0c3c68c040c79e0c24c8a0e481aa0a64491302878f6e4492d32392061354c99246e59e2ada0c6)) (s 1 2 (s 2 2 (pg 3221001 72 6 0x410410410410410820420420430430840411020c504510314208324114a08338118a10a0cf0851541063cd38365418964a1c3c0c159) (pg 3231001 96 7 0x204081020408102041020208082020c0830410081080818502142030a08103120428a040c7010a04504140c7820a14a040c3c68c040cc940c24c8a0e0c7a11814c9a301030f8c1461264507241f2c51932d1814)) (pg 3331001 128 7 0x204081020408102041020208082020c082020820102101030a04182080c282040c4810a28103062c0850224084140c7820a1448b08183091a301031e28a061264507063c19e1814c8922602061e3db8518496852839206132c5193248d876050f1512b60a2483e5b239206125bf5923)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1644 : C 2222001 3332001 := ⟨s 0 2 (pg 2332001 144 8 0x101010101010102010202010201020104020102040101060304010103060305020509010508020203030b06010905070303110505090708060f0d070502030f18060609190a0712032a05100909110e0a0a0f0f300711122d190e150f06094411190712121b23281e15364123230f301b4e2a1e1e2d5b22320e153336d219113f2d2d554631334b1536f023555a3f77) (raw 1 384 25 0xab97bc2ae5ef0e4ca5055cbde22518c0e4ca50620d902ae5ef1310dc08946303932941883640b7084050bfe02621b81128c6082bcc03932941b74700cb5e80620d902dc210142ff809ce2804c437022518c10579807a05803807c01b74700d7550065af403106c816e1080ae510050bfe02738a01310dc0926d00415e60204cc00f40b00700f8036e8e01aeaa00d12e0065af402e248016e1080afb60057288028ac80142ff809ce2804ab500249b4011f1c0082bcc04099801f60800f40b007436003807c01b74700d7550068970032d7a01867800b8920059a6002bed8015ca200ac44005159002738a012ad400926d0047c70022dd0010266007d82003d86001e81600ea48007436003807c01aeaa00d12e00675c0031ce001867800bf68005c49002cd30015f6c00ae510056220029d6001456400956a0049d400249b4011f1c008b7400411400204cc00fb04007b0c003bc4001d49000e86c0072d80034bc001a25c00ceb80064680031ce001867800bf68005cf8002e24801669800afb60056220029d6001482000a2b2004e1800255a8012750008f8e0047b80022dd00113a00084d0004114001f60800f618007788003a92001d0d800e5b0006f900034bc0019d7000c8d000639c003138001867800bf68005cf8002cd3001588800a7580052b00029040013ec0009c30004c900024ea0011ee0008ca00045ba0022740010bc00084d0004114001ec3000ef10007620003a92001cb6000df20006d600034bc001a08000ceb80064680031ce00189c000bf68005fa0002e7c0016f8000a8c00053ac0029580014820009f60004e1800264800129800093a80047b800232800113a00085e00042680020d00010450007788003b10001cb6000e580006f90003720001b58000d48000697800341000191a000c4e0005fa0002ee000173e000b7c0005940002a300014ac000a410004fb00027600013860009920004a600023dc00119400089d00042f00021340010680007f80003d40001d88000e5800070800037c8001b90000dac0006a4000341000189c000bf40005e80002ee00016f8000b280005780002a300014ac0009f60004ec000264800132000094c00049800023280010e000085e00041a0001fe0000fa00007a80003b80001d88000e580007080003720001b58000d4800069000034100017e8000bd00005dc0002df0001650000af00005500002a300013b00009900004b0000253000126000087000041a0001fe0000fc00007d00003d40001dc0000e580007080003720001a90000d2000066000031000017a0000bb80005a00002ca00015e0000aa00004ec00026400012c000093000046000021c0000ff00007e00003e80001ea0000ee00007080003600001a40000cc000064000031000017a0000b400005780002a800015000009900004b000024c00011800008800004380001f80000fa00007800003b80001b00000d200006600003200001880000b400005500002a000012c00009000004600002200000fc00007800003800001b00000cc00006400003100001680000a8000050000024000011800008800003c00001c00000d800006400003000001500000a000004800002200000f0000070000030000014000009000004000001c00000c000005000002000000c000004000001),by decide +kernel⟩
theorem c1634 : C 2221001 3332001 := j 3 1 c1635 c1644 (by decide +kernel)
theorem c1608 : C 2221000 3332001 := j 6 0 c1609 c1634 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1649 : C 2221010 3331010 := ⟨s 0 2 (s 1 2 (s 2 2 (pg 2221010 54 5 0x2108421088220842310481108a118c651206229466305256248a51a65135ef4c90d) (pg 2231010 72 6 0x410410410420420410430811010821410c30c50880c21450c618124530804428a19314234f3c940220d6cf29938b3de7853606559ed)) (pg 2331010 96 7 0x20408102040820208081020c10108040810414083060c28204181820a141860c044850624401081428a0c4c2820e1878f1240108140cd8f146408d160c61e3c146a0323c3275a50c9904c03184ee0c8a467a5aa)) (s 1 2 (s 2 2 (pg 3221010 72 5 0x842108421084410846208c21108a11844328884188a218cc60a48160cc4528cc3944d2a9e9921a7a306aca89a) (pg 3231010 96 6 0x410410410410410810410c20430410821410c10831421040c21420c318604910130314110a28630714234528f25008834750c0ca64a10b3de7853601101559cf794c9c59e9d58d9)) (s 2 2 (pg 3321010 96 6 0x410410410410410810410c20430410410850430420c50820840c21420c31860491010c90c610514a18c1c50871852862494882831d430329904910e31e7853644053c69cf794659) (pg 3331010 128 7 0x204081020408102041010204182020c0810204105020c082061410204101820a081830c18089080418906140840a14506181c2820e1828a0c2449004205030e506031464089082c18c3c7828d40108051e1938f3c50c990468b06309caa33228d093c6591e18856da50c87a30980630))),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1662 : C 2222010 3332010 := ⟨s 0 2 (s 1 2 (pg 2232010 108 7 0x20408102040820208081020c10108041020a041830610082100c1050a0c306021c1051820084141c186261410d023878916141081a5430f146470b1e78a890a34b0a3255383541c6b2463cf27701c90a821632a42b5ba31c6a0e93d2d90d) (pg 2332010 144 8 0x10101010101010201020101010302010401010102050103030304010202060302050503060601070205030908010405050703061305020706010e0f090b0502080a0315060f0a19010d0b030c1e1509050d160a190f0627032a070d191902210f0618273807120a231e05462a212d37230e1a171b0f27421e4b320d7005093846152796692d19416e075b4d15361ec3)) (s 1 2 (pg 3232010 144 8 0x10101010101010101010201010103020103010102020501030102030401020404030205020303060601070204010c030501040a0703060c0705020d01040a0f090b0502080d070e060c030a190a040b0f021c1509050d160a0410051527030c1e070d321c070f1e27152307120a1a270514322a212d0631230e1a4123461e3c0f320d700e24145b270a8c54152d1941) (pg 3332010 192 8 0x1010101010101010101020101010302010301010101020501030102030401020202040302050203030606010702040103090305010405050703060c070502070601040a0609090b0502080a03070e060c030a190109040b030c021c1509050d160a0410050f0627030c1e070d1919021a070f061827152307120a1a091e0514321e0c212d0631230e1a171b0f2304421e0c300f320d70050924144615270a8c54152d19416e073f1c341915361e4e750f3c9623411a637d0a127023692a4ec3)),by decide +kernel⟩
theorem c1648 : C 2221010 3332010 := j 3 1 c1649 c1662 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1670 : C 2221011 3331011 := ⟨s 0 2 (pg 2331011 192 8 0x101010101010102010201010102010201040101010204010103030305010102060302030205030601050109020303090206010405050a03030e050502070609060b0409040c0203050a031b06090a0f0a0106070b030c1e05110805040908180a0f0f06270a1112140d0c19020c2406090f271f1909100a081b1e2d1e15150d142d14460f191a180f2718481e111c320d3e32051e2310363c276f1911442819142d284d5d4b1b301ec3325522383f251a273c7d0a3cd22d4b4e759b22885032) (s 1 2 (pg 3231011 192 8 0x1010101010101010101020101010201020103010102020401010301020305010104040302030202030306010501090202010c020105010406040a03030c020505020d0504060b0409040c0203050d07140606030a0f0a0703040b0f120c051108050d081804060a0515270a050c12140d11140e0e160f0f27150a1909100a1a101719141e15150d142d1422240f191a27231c481e110d0f320d3e3212110f148227333c19112a1a281941288c1e32191b4e7e4532193c2238641a2755644646) (pg 3331011 256 9 0x80402010080402010080404010080404010100406010080402020200402030080806050080404020200c0403010080603030040a01048080401018240401028040805008101403018300405028080e06028100c060281012040600806050500c0e1403018060a078280206018101603060481805088200a04048203004030280a0f0309c140506048280d060142802060382c060483c4e150506412100502024090385c32140f054120c068505a14110901e190d0601e2302060900c090441a0f190347c3202834220f0a0406c3c138cc7819088a834280c8505a28268fc3c320c86c601e270c08a320c8f044381f89434271e064c80a1e118406c1692c9c75348c84488280c85033138b4467313ae92c36198b47841a29902299221c09633)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1675 : C 2222011 3332011 := ⟨s 0 2 (pg 2332011 288 9 0x80402010080402020080802010080802020081002010080808010080c0603020040201010180602018080a03030040a01038080403018240406008100a050380c0603070140a020381802080302c08090201c0a020181414030a8180c090503c14010301c1603060780a10008200a04048201c0a0503c1e061380c0e110901c1a0d06064040c0a83c0c090789c1c110c81c041005020361e028a03c150a834282d0a08c460e008642e030c03c4e18150783c110e0c81a1c110c80a090a88c20360a89c4e6f0c8447e0514064282d141180e2a188089615030c03cc30788caa221c08c38250d09c222b3e8287869348a8064b271d48c55111f81450190a066544b0641c5433258543f34905a075320453c3f381180a33251cc1e7825b0cf0d249a4c0c5546145d48c5544c5a6957940cca834b0c9c7519fe1a477620668a5b04b859022) (pg 3332011 384 9 0x80402010080402010080404010080404010100406010080402020200402030080806040080402020101006020180804030181802050081c0402010040609010040a010201402040380c0603060080a050101c0c01020100c06028101204038140403028280607070180c06018281e0a0081806040580c1802080300a10008200a04048201c0a020181405078184e03038141812038341a0c02850040c0701c1e060483c4e0e038283207010401408090240e1702850281e0a824180d0a0b40c0e11004460e008642e030c03c46040c0a83c0c090441a0f1903438221901412040883c28101b0544e0a0e8cc7819088a82a0514064282d141180e2a0a87004320c8540c300f13860450788c323c110e0461c128684e1115864c80a090a88c20019a4540325938ea46118c8447e0514064281989c5a23398641c54310112c2a060cc5a3c20b40ea1e2304532051f9c08c0519928683f07888ac4b57850f0d2498fca8062a9049651752315444678b4285525990a066541a586320e1d466cc96150fc772d9a433452d825c2c8114f0465b3b9a5180a33251cc1e7825a22757856496af3bc9818aa8c2881a8c9db0cab54),by decide +kernel⟩
theorem c1669 : C 2221011 3332011 := j 3 1 c1670 c1675 (by decide +kernel)
theorem c1647 : C 2221010 3332011 := j 6 0 c1648 c1669 (by decide +kernel)
theorem c1607 : C 2221000 3332011 := j 5 0 c1608 c1647 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1681 : C 2221100 3331100 := ⟨s 0 2 (s 1 2 (s 2 2 (pg 2221100 54 5 0x21084210882108823104231886209841294a3190a239921296064288b5164c514d5) (pg 2231100 72 6 0x410410410420410420430810430c20c20460811451430c41421c62411453c11882842ca15230a1464c25d92073d464a2d878c845659)) (pg 2331100 96 6 0x410410410420410420430810430810830811820451011430c41421c624114308f0460c52842ca14924c2851930921560c81cf5190c72d878c84564f2ac91e3d21f218edf265856d)) (s 1 2 (s 2 2 (pg 3221100 72 5 0x8421084210842110462084411886209042094a120c6410c4720921295463214458ce59094a29aac596883be8a) (pg 3231100 96 6 0x410410410410410410810c20410810c20c20440820451411030c408308710224114528504620a10b0c715208a28519308c2c55081cf50a3ca2d850a321144559c9039e847c945a1)) (pg 3331100 128 7 0x204081020408102040810404182020410104041030404202040428402042030610103041c202120428304282810c0c28a082c1870a2448214182050c4c10c0c14291062038f28287830e2cc141431085085478a581880e3c3c9076418716423d199305568a6478a193c8643c3c6458e)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1692 : C 2222100 3332100 := ⟨s 0 2 (s 1 2 (pg 2232100 108 7 0x20408102040820204082020c101020c182060808604042010a1418308141070c200810a147810c20383082c505200860a0a18705045c986101c79432285982a2461c0a14c8e169951e421d18f28dd9072461c0a7870b193d191f31750f28) (pg 2332100 144 8 0x101010101010102010101020103020101030201020302010602010401040105030304050207060801010503020f010603050703040b0a050907020c0a05060e0502120513030308070f141903070b1815090c1c0505190e010a2606241e0f1207230f060e373207121815230a3c1c16191e2125233f1b190b540f0f28232a21640e7e2337631538312d3c8c19961531)) (s 1 2 (pg 3232100 144 7 0x2040810204081020408104041820204101060818202101020210085021018308081820e1010802042851414086101c184160c385200810a141430e0a0860b0a383080e3ca0a1e2838430500891870285085470b4c3080e3c843a31e50b211e8c39230e050a6470b193c558a378dc58e8c79423548720e48c26a329e1c2c) (pg 3332100 192 8 0x101010101010101010101010201030201010201020102030201040202010401040101040303040203020704020801010503020a05010603050703040b030705090702020a060405060e05020c0605050e030308070f140a0f03070704181401090c1c050504150e010a260606100e1e0f1207230f060e16210f2307121815230a0a321c0214191e150c25233c031b190b0e460f0f0c1c232a21640e24302a2323146315382c052d3c424a192d691531053216a81e1e504654424b5a231c9369)),by decide +kernel⟩
theorem c1680 : C 2221100 3332100 := j 3 1 c1681 c1692 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1700 : C 2221101 3331101 := ⟨s 0 2 (s 1 2 (pg 2231101 144 7 0x2040810204082020408202080820204183040c08102181010a04205060c1020a083810a240820614486021840a06045850a1438b0c185050c1c6020650c86041c78a141c881142cc0532307130a2879916888923c8438e44087856e64c99302db9e3c54e9606791c61e8a10b5520f0a472d091648eab76fe0c91cc19e46) (pg 2331101 192 8 0x10101010101010201010102010201020101030201020301010106020105010301050303020205020701050901020303020906010603050a03010b05050507020906060a0506070c02030f0516030602070f0a0a07110103070b18051909030e13050a0f0f0a0b210111121e0f12070e22020609053719191912060b0a2d1e1e151d16031e2102460f2229190b2a390f1e0a234b2111322333221423376315191166062d0f465f4b44074b321621a505555a3f5742095a2346aa282d194dc621)) (s 1 2 (pg 3231101 192 8 0x1010101010101010101010102010201020101020103020301010104020201050104010403030202020302070103020901020305090105010604040a03010b03020505070b0204060a0506070c0203090b05140602070f0a0a07030e010a0b0c0c050f0a0c0e130504060f190b22050c040e1e140d070e22020f0516210f0a1919180b11260a141e151d16031e2322240f220b370b0e1c44041e0a234b211132230f301637373c3c19113a2c063c465f2d1e44077d16213377193c1446964222) (pg 3331101 256 8 0x101010101010101010101010201020102010102010201020301010104020201050103010104030302020203020701030209010203030209010501060301040a03010b0302050507020902040606040506070c02030906050511030602070f0a0a07030e0103070b0c0c050f0a09030e130504060f0f0a0b2101050c040e1e0f050d070e220206090516210f0a191912060b0a07260a141e15091416031e210222240f220b1e190b0e1c390b040c120a234b211132230f240c161423373c271519113a2c062d0f42045f2d1e44074b321621337205193c14463f574209194123466644282d194d21a5212a3222cc0c5a1e373223be6333880e692d642c42a5a5)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1707 : C 2222101 3332101 := ⟨s 0 2 (pg 2332101 288 9 0x8040201008040202008040202008080202008040602008080601008040c02008100201018040a030180804050101c02050400402020180c0409030040c030281c06030082c0a050281c0407010180c0a028180e0702808060f0284c0603030080e0f050280e110080c0e0b0c01420090480c1c0e02814140f07004140b0d8180211090781e12038382a0d0101812051b820221903848240605828460a0f0782a070b058061e108084623078881c1b0c82c542a0783c3c0a118a8421008844640e0a8cc4414118dcc6150c8441c31138185a0f231183218199100e1518814641610a1c3c052a9687e152108044092d08c8c69208a05a1926b1842072a888fc5a2d0786e323f0c46430198cd100e150fc466e372954a0a57abc9633151348c75092d1a4d22592132324d055a4a521038aa55a01a5dc11551915e4d63180cd2934b488cf5) (pg 3332101 384 9 0x8040201008040201008040201010040401010040202008080202018040201020080401020040203008040803018080402018080e010180810010080806030102402050081806010201c06030082c0602028140e020380804040301808050301c0e050100c1206028141c030181804070782814070183802030381c080c060141e0104824060e070140a040303c1c010502c3606008141804070781e050681c1c15068080c09028584208038283207090480c0b0501c380a050503c15038082816018782a0c0108802230788816030d864160e0e0a81e0b02030240a118a8421008844640e0a83c480c0b05046230a0f04e150c8441c2c0289c0c2d0790808460c8602a1e2201c2a31028c82c21199503c050c8f028461f854842011024324111870546601904502d0c93442a51081c463211070c44e061683c371908cb631190c0663344038543f11828c82c21294d23c052a80aaf258cc544d1b83c6244092d08c8c6912c6e111f968649a0ab494a4207154aa447e1a496a3088f0dc6457934c46430198ccc326870a87e2337032c37f92dce630a578fa7834a58cc544d231d40b0cda14aff88a4d2c193bcc8c934),by decide +kernel⟩
theorem c1699 : C 2221101 3332101 := j 3 1 c1700 c1707 (by decide +kernel)
theorem c1679 : C 2221100 3332101 := j 6 0 c1680 c1699 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1712 : C 2221110 3331110 := ⟨s 0 2 (s 1 2 (pg 2231110 144 7 0x20408102040820204081020418202041810408182020c18202141030a0c10108141010c1808802142871004202100c3840424505043418c1414303200840d042c7080e282941c2c5050c604950a1c31b0a64a842c35694148438f46505270c84899143998f16c550832787da363608a16b232846c868c848a3693278b62) (pg 2331110 192 8 0x1010101010101020101010101010302010103010101020302010303020105020201050302010405020106060108010503020708010402030503070402090a05020706030c0a0506031002080a03020b0b0308070a0514010d0b030705061809150507061b05190f0604160d0924140a0f1207020d23060e0a27062111190a0e151e0f0b312a08191e0f12481b0d320f0a0b121a370f2823320d0c422205414623191e164d152d6919231e751263334b1e141658412d2193641a184b5a230a41)) (s 1 2 (pg 3231110 192 8 0x10101010101010101010101010101030201010201010202030201030102020105020301040302010402030201060402010801040105070305010402080307040209030705020d03020a0a05060310020804090205060e0804030a05140a040b0a050618090b0a0507061b050410051504160d0f100e140a21070f0d16140a0c1b060f1211190a0e0c270f0a01312a0819130b0f5a1b0d142d0a0b0e1e4628140f320d0c422232141c4d191e16622d27103219231e872d361a1969141658414b) (pg 3331110 256 8 0x101010101010101010101010101010302010102010101010203020103010202010502020101040302010402030201060402010801040103020703050104020305030704020903070502070603020a06040506031002080406030205060b030804030a05140109040b0307050618090b0a0507061b050410050f0604160d0906100e140a0f1207020d0d16060e0a0c1b060f1211190a0e0c091e0f0a01311e0c0819130b0f12481b0d141e0f0a0b0e041a370f0c1c140f320d0c4222052d141c2a23191e164d152d27103219231e2451122d361a194b1e14162434412d1e034d46641a184b3921230a41418c460b273c2c5b1e212a5ad232463c2d962724378f)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1719 : C 2222110 3332110 := ⟨s 0 2 (pg 2332110 288 9 0x8040201008040202008040201008040602008040601008040403010040603010040801010080205018080204028080206030040e010081406020382002040100c0a030200c0802048280a02038180202060280a060182c0a020402806020582006030401c14050a0041a0b0181c0a060c02418090281c0c1602814320e0081808160680c0c2403834140f0901c040d0a03c0c0e0509c0c210881c240a070543c050502c621c07020321e078484a23070341a170d83c140b09068500f078a0462a040341842110141238230541c190f0589a151682c622d0c88c3c6e03848921a1985462050f0502c582083c3c214988c62100d060965a118288264348a8380b139a0b61e10a10f05a19118d27e0c0641c241ba3ccc2a3111850e91512cb4423babc8c4110880e687259a49a0d4132096db1c05932d2348f08508618b57a5baf1a48c4d) (pg 3332110 384 9 0x80402010080402010080402010080402030100402020080402010100c04010180404020081002020100402040180802040100c04010301004010380402040080c04070181402040100c0a030200c08020480c0e050101c0c01010081406020140c030581404080201806020281810030182008030501428010481016030381404040c0241601048140e060b0140a04080141c01030102c0d018180c100701c1a0a078480e02068340e0f03038140c0d8181e120881c240a07030121e02828140118870040c04064260b078181825118381a0d0a00c360f0502c1c040d0a01e0f06070280f150201a0c210880a0912050382a0a838320a0a0589a151682c3810028b432230f0909407090b4381a0d0642a31028782816120d0820f0f078064d2308c62100d06096391088c14121790446691507016271e0b0b61e108a8b4163116864461e0b4fc180c83848372d8d0cc2a310287828162c01a2a2587878423babc8c4110880683007a1c96692301c1a826412d0e541c0589c4b42934d23c21421862d5a024b68c691a48c4d180c8384837478c6692a2346e8c28066bc5b2a25968847708cb4e1462088440733d43296),by decide +kernel⟩
theorem c1711 : C 2221110 3332110 := j 3 1 c1712 c1719 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1724 : C 2221111 2331111 := ⟨pg 2331111 384 9 0x80402010080402020080402010080404010100402030080402020180402010180c0401028040202008140602008080405010040c010280410010100c0602038080c010200806050181c0601010240a05028080a020300c0c060500408060181018020181414030102c1603030080e0a0282814010301c14010181c0a060c014080d0401408030302026050503c1e060202c160d0480422120a028060c0901c040c0088404060481414270306410110484014080302c141e0782c261e0a85410050880c3c0f090088c0f0603412110c03c140b0906004370787814070e0c81a0c1084420220287846101105046190f0241a4d0a8642203208880c190a03c3c2819868244b0c0b00e1b180782816108dc822d0287072221c0fc4a1a0c03c66092d08c143c02a94502d0c82c4e1b19868b61e1097044064114064280f0544432448344e241b8b066302c038d26914064aaa525968141113ad8e04b19824822d2a998244b34968f00a47a11c2320b034ee1528ba8784231954a0c34b150b65033110c8af318689c4816904b12934b481f455526cc84b4b144ee222723d045abb99824dc553c12cd21f99a271e13b84328c,by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1725 : C 3221111 3331111 := ⟨pg 3331111 512 9 0x80402010080402010080402010080402020080802010100402010080806010080406010100802050080404010081006020080804020180802060080c04010400404020080c0407010040a010200806010200c0e03008081203010140a02028080c03010100c06020040806018101802018140806018080a060580c0c020200c14050502802060181014010181c0a06060300a040580810050200c0c08098140806050141e060202c160d048040a0c02038280a018300a0d03808180106850040604814140c0d8181e0a040441210050200c0b008240e170782802130f054120c0401422030982c1e1201088480f06034120b030601e0a058380818010dc16040604814070683c640d060842210110141a1107850200c0b05046190f0241a261385432110189c200a11018321407878480419868242d0f06034120386c601e0a058420318010822d0286406390a038703f12868300f1982432201088c143c029044044140b4320b1386c42120d16c3c21150c84406411101832140782a22028b446660689c4837160cc6058070d8662d1e0a03213211b86e4b2d028222739110e04b19824822d038c03c660912cd2460a1e0148f420dca05a190581a411b054a2345b0f084632a91018c32095496092d940782a221915e630d138902d20960cc603193438d207b0ca0325526cc84b4b144c614111391e822d005c09633049045a553304896690fccc0f780523c2770865191d320b034ee15289333b3c12c72c6550451ea570cb0328f5b281988864384fa37478d10e154816904b08bceda5a4,by decide +kernel⟩
theorem c1723 : C 2221111 3331111 := j 0 2 c1724 c1725 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1726 : C 2222111 3332111 := ⟨half 1 1536 3216213000 16 0xdb24daf8d98cd7d2d755d6c2d548d381d326d28cd179d12eceb8cc88cb07c918c76bc738c53ac382c33cc23dc15cbff4bf68bdecbd7eba9fba78b892b814b69eb54ab478b34cb328b2f7b1bcaff5afb6ae51aca8ac44ab63aaeea934a794a758a45ba43aa329a2b2a26c9ff69de99dc89c689b64996698589798971396d29664956a954c93a8926d9218910891058f8e8f2c8e718cc48ba68b748a0f891c88db875a865e854d84f2837c8228817e813380e87ff87fd57ee77e547daf7d827c6a7b0c7ab878dc78a87788754e7524748b7436740472d8724271f471b270cb6ff96fb86d926d7c6cc66c486be96b616aa469936978694668976798675c6644648c6468639c6388629d61c1619e60ae5ffa5fb45ef65ebf5dd85d3c5cf85c495c0a5b685b4f5aa55a3c59a6599458de57db57a8565456225577549a543853ca53ac521d5208515951364ffb4ee44e344e184db24d584cc84cb34c2c4bf84bcc4b694b324ab54aa649d4490c488447c747b847964718466245d345ba44e8448e43ad432f43084279426841be411440f840bf40743ffc3f2a3ec13e353e283d863d5c3c6e3c543c283bc43bb83aa73a923a1b3a02396c392138fa38d937dc37c836d836c936be36633624355234bc34a3349833cc33ae332232c832883246323431ce31c4313830cf305830572ffd2fda2f7b2eec2e9e2e7c2e682e052db42d1e2cd32cca2c6f2bd42b2a2b112af82aa82a4d2a1c29e529d62958290428e8289b283827d82772271a270c26d926ac26642648261625fc25e62599255324ea24862442241823dc23cb238c2331232822dd22882274224721842178213420df208a207c203a1ffe1f951f481f141ec31eae1e781e371e2a1e141de21ddc1d881d491d381d011cb61c7d1bee1be41b6c1b5f1b581b121aa91a5e1a4c1a0819e619d719c819981991196419441923191a18e718e2189c182c17ed17e81776174f173e173416f816da168f1665165815ea15a81595157c15541518150e14eb14b814ac14821474141c13ec13e813b9138d1386135613321324130b12fe12f312981275124812431221120c11ee11c6119411881144113a10d810c210bc109a10681045103e101d0fff0fa40f8a0f780f570f3c0f150f0a0ef10eee0ec40e9c0e5b0e580e380df70df20dc80db60dac0d890d680d480d2f0d260d040cf30ce40ccc0cb20ca20c8d0c710c4e0c160c080bf40bbb0bb80b9f0b9a0b7c0b6d0b2c0b280af80af50ad40abe0aaa0a8c0a870a5c0a560a410a3a0a280a0e09f609f409d809c309ab09990992097f094c09480924090608f708e308ca08c408a2089d08980888086c0861085e084d0834081f07f807d207c507bc07a8079e078507770762074e0738072c071c070806f906e806e406db06d606b406a406930682067206660659065106270618060b060405fa05e805dc05d805cd05be05960594057c0578056a055f05550546052e052b0528051d0514050704fb04fa04ec04c904c804a604a40498049204830478046504620451044c044404380436042f041a03fc03e903e803de03d403cf03b803b103a803a7039c0396038e038403740372036b035a035203480341033903330318030c030202fd02f402ee02ec02df02d802cb02ca02be02bc02b502a802a302970294028a027d027602680264025802530252024c0249023c023102260222021c021b020d020801fe01f801f401ef01ea01dc01d401ce01cb01c701c201ba01b901b801ad01a901a40198018c018801860181017a01770176016c01680165015f015e0154014a0145013b013801340132012c01290126011e011801130111010e0108010400ff00fc00fa00f500ee00ea00e700e100dd00dc00d800d200cc00c800c600c400c300bd00bb00b600b400af00aa00a800a5009c009a009900960093008f008c0088008700840082007e007d007800770075006e006c006900680066006400630062005b005a005800550054004e004d004b00480046004400420041003f003c0038003700360034003300320031002d002c002a002800270024002300220021001e001c001b001a0019001800160015001400120011000f000e000d000c000b000a000900080007000600050004000300020001,by decide +kernel⟩
theorem c1722 : C 2221111 3332111 := j 3 1 c1723 c1726 (by decide +kernel)
theorem c1710 : C 2221110 3332111 := j 6 0 c1711 c1722 (by decide +kernel)
theorem c1678 : C 2221100 3332111 := j 5 0 c1679 c1710 (by decide +kernel)
theorem c1606 : C 2221000 3332111 := j 4 0 c1607 c1678 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1730 : C 2421000 3732000 := ⟨s 1 5 (s 3 1 (s 0 2 (pg 2531000 72 7 0x2040810204082020810106080840404105021818508181870a181861414191022428a18342892a3c9070448f0f1268c83363cf241c6479b7eb4cb20cda099) (s 2 2 (pg 3521000 72 6 0x410410410410410820430810c10810850440831440840c708318318a14330624528c1871492ca18948948a50f25a2926cf7a44953db) (pg 3531000 96 7 0x20408102040810204102020c10106041010414084040c2840410187040c3030c2828318140890a286060e1448b14184920e0890a283c49a143c19b1e7920e085479b427891b32c83363c8ccad367191e5a268ad))) (s 0 2 (pg 2532000 108 8 0x10101010101010201020201030201040201020501060304010406030705060306080205031101090507030c0d0509070e0f120205021218060f091a19031b0f150924040a190f1b152a2d19230f06364107122d1b08464b09510a233f1b781e4b2d51310e7e874b692d12a2) (pg 3532000 144 8 0x101010101010101010102020103020103010201020501040203040104020403070203060306080205030c0501090507030c0607050907040a060912020502120a0e060f091a0a0f030e0d0f150924040a04150f1b150c1e121b19230f06361e2307122d1b0814321e2d092a270a233f1b32461e0c3f2d51310e245a3610414b692d12a2144669153687693c965a871b))) (s 3 1 (pg 3731000 128 8 0x10101010101010101010202010302010301020102050104020305040204030702030603060a05030c050109050a0c060705090b0a0609120702120a140f091a0a0f031b0f1e240e04150f1b211e121b191d1506361e23192d1b1c321e2d09512d5a323a2a0c3f2d5131325a36514b573f12a25a694b875154965a871b629187) (pg 3732000 192 9 0x80402010080402010080404020080c04010180404010101402040100c08010200808030380806060181810020280c1805008240a07018300c07028240e04050181212010140412050380c0f04868140f018381a0f0a8244804050102a0f0d854181e0906c321d0303c0c360f08c0e121686c1014190785a091509c14231f86c643a06078183f16944620e121686c102092cae12168494414231a42a3643944303c4b1690e1b31070ea1e34af4a29657090b4245ea1c50cb498a8d90e510c1863257ced0e366248878d29d8fd45957992169c2871428a51)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1744 : C 2421001 3532001 := ⟨s 3 1 (s 0 2 (pg 2531001 144 8 0x10101010101010201020201020102010402010204010106030501030603050205060301050a0203030b060109050a0309080505090f060f0d050702030f1e060909100a0712031b0f051909110a0e0a0f0f1b1c11122d190e2406092d281919121b1b301e15360938192d0f4b1b33481e2d2d500131233336874b19116c121b5532784b4b36518c555a3fa21b6246d2) (pg 3531001 192 8 0x101010101010101010102020102010201030102010204010104020305010302040305020203060301050a0203030b0105010901040a030906020505090b040606090d050702030f0a14060909100a07030f031b030c051909110a0e04060f0f1b1c050c12121b05140e2406092d1e0a1919121b07141c141e15092d09381909240f4b1b171c480c122d2d500131230f243636510f3c19116c121b55325a1e4b4b36511577193c5a3f1b8719026246666c2de151453222d82436872364f09669)) (pg 3532001 288 9 0x80402010080402010080404020080802020080c0202008080801008100403020040203010100605010080606018040a08010080603058040a010480408070180c1206010140a09038100806030241a05010140403078281c060302412100501c060f018381a03060142009048441404050100c0f0786c2a070283024120d814280e0a83c0c091685c0e0a0c81c24120d81c28080a0503c15048b4122a0706412011183c601b0d85c382a0f030242d168b84401188382a0f120d86c102083c7819088fc5a120d9546414188543c4b0a8d86c510a95046191e1687e1b2e0ac3202310705466019a45a9028944442319088fc5a120d90e23320a0c4664b0a87e2d36289a4463e8b40aaf258cd7a312b0d8a27346349263f2d3847ea25111154051fbf0d24b5a4397a5128311024b96150fd3204ced0fa903bccc8f534a58cd7a871b14595),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1749 : C 2621001 3732001 := ⟨s 3 1 (pg 3731001 256 10 0x401004010040100401004010080200402004020040300402004020100100404008030140100c0201003014020080301803004050280200c0302c0101401024010100a00c0901802014050240b01006018090340501c0200c0f0281401809024100280700c0f00c1b00c0c01419024110280e0100603c0f06c1c0140c0481206c050500e03c15018090b41e028190641206c070501c0501e054090b4090e0190242403c4b06c170701e0a80c0482d0b4500043108c0f090360d85103c3c064110b43f0481b154321681e12c4b0d8510543c0ec190f05a0fc1b21c19008621184b06c6c0b4e1144450c8221687e0903621c23190f000c931a42d1b0a2288761f42d2d04b0cd440d8511cc8c2590e168e1384a23b8050fcb42c44b2d10e2f4516544b01926348e11454421da93e8f333c9619a881b0a2654694b1276a4096e53b) (pg 3732001 384 11 0x20040080100200400801002004010020020080080200200c0080200200802001002010010030080040080300401001805004008018060060040280800400801803016004028010120040200700600c048060040140280900e0100200600c024068050040140100301e0280700600c0240481001401c0180f0060380680301801408009012044050040140100300f01e06c0a80700a030090120360140a00e01e018078060120b40b8070140640381202406c038140100500a01e02a024168090540380c80900208c0783003606c0b81c03c0300f00c0240b41682e0440041880e02a03c1203606c0402080f0780640882d0240b40901b0aa0c80a03102a0782581506c0d828815078060118190781681f81b0b80ac0c8020c40701504b03600c3482d120144288220460c81105a0481681203610e08c320280c4198018930540fc1686c144288180460fa0b4028af0960cc5e8310ac0d8288731182581e09307e1687083f144288220aa00a0fc5a0480d212c5a10e17a144280c410212c031260a81f8708510124ec439a900e3cc3208f0cc1a44b0662f4438360a232a1a49607815e1dc990093721f85e887288220aa00a3cc2406917710e03d068e11328dc499021443cc550af3487085a1b917a439518af01c7986411e1987f8078bd5e84ec70a1c6548dc798f02bc3b8c18e1024dc87e17a72c06c7aabc32b3ec0aad92586b49913b3844ca3732a288798aa36b),by decide +kernel⟩
theorem c1743 : C 2421001 3732001 := j 1 5 c1744 c1749 (by decide +kernel)
theorem c1729 : C 2421000 3732001 := j 6 0 c1730 c1743 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1754 : C 2421010 3532010 := ⟨s 3 1 (s 0 2 (pg 2531010 144 8 0x101010101010102010201010103020104010101020501030303050202060302050503030306010905030908010405050a06060d050207060f0f09090702080a031b0f090119010d0b030c0f0f1e050d120e190f0615122d141919023006181e0938190a231b034b03272109242d2d28320f27604b2d050d3f310541463c4b4b06901207415a1ba84b1e695ae1095b1a) (pg 3531010 192 9 0x80402010080402010080404010080406020080c02010080404050080c02020181404020101006020280806030180c0c010481002030480c0a01020140a0a030180c07028080e06028280c09048240e020402806070a03006090086402090202c060c0783c3c05068481c04080141e060a8481e1e090083219010682c060c078121511864141a0486c06191900c360c10824482d168a0640f11810c00c1803c5a05068fc6205168508c360312c960627108240720968363f28064961e2706cb44b4b024a20a0d18c36620520918784b0b4d20c900901c82)) (half 1 576 154791000 14 0xbff6fdabddae83b6d2ccab1bec4cac46aa8a562922a41278d9992648985a5f8954e4ea8e3232889d224784e60e87ff9fa47c09ec379e1ddc7621ccb72d9b6c6d61aa96a51a5e675d99865918e262b989c5fb57bb5be16da5995626555151852b149152093e84cc93244c2d2fc49d524847191b8465113a41d10683ffcfd23e04f3c3bb8ec4396ce383720db636b0d4a34bcccc32c8ca831c4c573138bb82df0b6d2c4caf82aa8a8c2958a4128a09f42760999264897e24908e323708ca227488820e88341fa47a81e787981ddc7621c707081b906db1b586a51998659195062718605e817705be15f0578155454614ac51413e84ec13244bf126049211b84651110438107441a0fa03d40f3c3cc0ec43a80e383840dc836b0d203330ca830c0bd02ee0b7c2d80af82bc0a8c28a0a2027d09d8258093024908dc222087020d08201f807d01ea07981d4071c1c206e41a40654188061817a05dc16c05a015f0578145051013b04e012c0498118044410e04100fc03e80f503cc0ea03840d803480c803100c302f40b602d00af02a00a20270096024c08c021c08201f807d01e007501b006901a0064018805b0168054014404e012c048011804100fc03c00e003600d003200c402d00a8028009c024008c01e007001b006801900600150050012003c00e003400c00280090020007001800500100030008001),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1759 : C 2621010 3732010 := ⟨s 3 1 (pg 3731010 256 9 0x80402010080402010080404010080406020080c02010080404050080c02020181404020101006020280806030180c0c010481002030480c0a01020140a0a030180c07028080e06028280c09048240e020402806070a03006090086402090202c060c0783c3c05068481c04080141e060a8481e1e090083219010680215030603c090a88c320a0d02436030c8c8061b060841224168b450320788c083615030600f168141a3f188145a14230d80c4b258189c031f8480e412d06c7e500c92c3c4e0d944124b4b024a20a0d18c3662052080a873c2585a6906288fc24072085a870789d7a9307a1c78d251049c2e1092d868c61b0555e14871457af025b84b4ea28bcc36e13257836f30f13a52519307b0c0fca88e8bc243cec496cfa1b05586) (pg 3732010 384 11 0x20040080100200400801002004010010020040180200200c008010020040100500200c0080200601000802004008020030040140100300600c0180600201c0100400200c0480300a0040200500a01c0180600c0180380500401c0300100802803009012024010050040200500300e0380300c006024008190020240200b0060300100d01e0540480501a0480200a0080400280f00c054090030180780380b0040640c8020340040300f00c0600f00902a08c038120140680481b0060140a03200606c060210120900302701408c0701a02e06c078230080d80601e0180c00782d00a0341f83100a0241201408c054108060141042580609c00c0902d02401c2085a02801c1f81c0680640a83603c1380d85101203c1e0960120681b80a03418c0d8620140483800503c1a41504e08a144168690182881205a0480384102d10e03c0c80e16c01c4980f0361b01e0d207e18c0901e1860c8578120682081a03f10e0d80a8af0284381e01517a1504e04b07e2882d0ea0a23cc0d82d168190af01b09c2940f0320384a42892603c0d8a800f0b44ec1185b1d433c798640464ec120682083988706c0546184399505a12c1522202a6e41685106244c5a27617a4a41b05a4600644b20d06c270c309c17a6545103f41a0f1950b407e8dc230b63a83845e9e61901195f0d0046ca843a1c259068288ea3de1684b0546f63cdb905a144189c713b7621a488abe4dab6496069),by decide +kernel⟩
theorem c1753 : C 2421010 3732010 := j 1 5 c1754 c1759 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1764 : C 2421011 3531011 := ⟨pg 3531011 384 10 0x401004010040100401004010080100401008010080100c01004010040201001004030040200c05004010080201003008030080200c0300c0300405004090080200403024020040500404014010100a00c0301806008050140201c060140401806014040240401407008030140a00c0705006018030240103c0a0040600c0402c030300f00c0c0141102005010090200a038040180a0140f018150480a0140c048120080d03005050020300e058060240f078090540a064090400a0201202407050030641407803048090300d0500909014064090900f0641a0600f03017010181200c048110340f0b4050343e004310140d0440f050100d836018270900f0f00604c110a81a0a01201c140b4280c81b0fc1e0c81906c30078180d81b054450c8190f0220e0090d81b0281a09c3c064021880a0f0460806c0b44b138480b4241140c09822220500900e0a03309c2d08c6403c272e89603c270cc2d0f030044912d0640446c0b4441c0120e43312834138780d8150f0730507839cbd168551044b14490168482884c0143f33c411544b19050198a82f4510784e1d4b412d2c078b4348600892208c64384c8088d821c5b380241c866251043c06c0a8782647521c6956475215a92a9180b475264872d0900cda902a1c4b0334aca03315038499,by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1765 : C 2422011 3532011 := ⟨pg 3532011 576 10 0x401004010040100401004010080100401008010080100c01004010040201001004030040200c0400401004020080400c0200c020080300c0300c010140101c020080200403024020040500404014010100700c0300c060180201405008070180101004018060140402404014020140200c050280301c0e01806018030240103c0a0040600c0402c030300203403030050400102005010090200a0100a010060280503c060541200c070140c0480702c020340c014140080c0380703c060240f07809038070281901c020400a020120240705003014140501e00c120240c03414024240180e0640900423038010641700c1803c0c05c040602a0780c048110340f0b4050341c088010c405024040440f050100d815084060281d0900f0f00604c110a81501428048070502d0a032050070a815070020c819054060c01e0603606c151140f08c190f0220e0090681c06c0a068270442b064021880a0482a1182000c690a80312c45024480b42408823030260887e028500900e0a03309c2d08c6403c1903854188042580f06c0c0cc2d0f030044910fc75078460446c0b4050fc700483401433128340fc0f088560d8150f07305078348151f83f150061544112c3f04890168481105e130050fccf0b4141544b19050198a81a4541441e0c81c1d4332044b4b01e0d87e1dc5b180090652208c5b024e13200706cd81902316c771a4241a00a198943981e3c06c0a8782647521c695644b0a8851dd26030aa4602d144240348c21cb42403315554028bd57c5a348334aca003cbd540d203c993789c2f42d19902384b42a8af0f1683b9880c80d5e8bd118b6048ff30ce12bc0e0d9b0320466911a340143326d21c3c3fce14b0f0154dd7e13b3f14d258544285526583385548c05a28862461654452006c4b2aabc1a51106ea396066ed069445654eda4079321dd45ac85ab41c25a1541dd5f6553b7722f384640698f596065b0247fb485e86c09da465590232493fffc,by decide +kernel⟩
theorem c1763 : C 2421011 3532011 := j 3 1 c1764 c1765 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1766 : C 2621011 3732011 := ⟨pg 3732011 768 12 0x100100100100100100100100100100200100100100200100200100300100100100100200400100100300100200300400100100100200200400300200300200200300300300300100500100700200200200100300900200100500100400500100400700300300300600600200500500200700600100400400600600500400900400500200500200300500a00300700e00600600600300900100f00a00100600300400b00300c00200d00300c00501000100800500400900800a00400a00400600a00500f00601501200300700500c01200700b00200d00c00501400200c00e00100600f00600900f01e00900e00700a01900700201000a00801200900701400300501401401e00301200900c00d01400902400600e01900900102300e00101901700301800f00c01700401801e00c01e00c01201100d00f02d00500d01c02200103100500900401100f01401003601502100600a01d02400f03c00601301102a00301200502801200701402d02803201400702a01501c00203201901500603001e01803601b01503c00900f02301903c02203800901a01c01b00a01a02701102b01900206200a01202a04600501b00306902a00304b04500904802d02402202300c02602205a02400a05002400e02803302702d02306400f01900e05406200400309300f01b00c03302d03c03001109103f06301201e04601106c02d00503f07001203400503304a03403f00f02205603601503c07301407809603c01507e03f05400605504104b03f01209005a04804405e04c00503f0b401b02d01405504b0640500660a801b04e05405101e03201c07503308104b00612601e03607e07705b00f05100901912202305b0090e10c800701b0d806402305b01106606902406800a0660940e601e0f006c02a07809907508706912c02d04b02a08507712600c0090a111802d05102400d08c0870b409003305515400a0bd12903605a0d203312b01908700f0bd15003609c00f0990de09c0bd02d0661020a203f0b40aa0af03c1680ee0d40b403200d17a0bd0460b60120ff0c30e10af00e0361b00c80460d80cc11a0d001400f0bd26d08703c0ff0e112c0f00550dd1f80510ea0fc0f305a09605410a0550991830e101214223005a0a206211816511112001b04b0aa2bc06911101b2a325801505128812c06911103313213b06c13801e1320771452b205a2d014407e16815407715f19513b1dc1a80870e106401a18f16520616c0241fe3480870f306c0271a419519008c1b00990ff3fc01e23741d10e2760991ba1c704b19502d07d1ba3f00a21d402d1cb29a1d42140230871323061e60bd1c70551fe20d0b42082302ca49809602746e2370d22220362fd2492a320d02a0a25102580d228826434e27003c02d2370ee6591950b40412bc2a33842d00ff1a90ee5e83b127d0772d910e1c20fc31e0ff1cb40c07d2a33fc69010e1e612634842f3333600510e11fe83413b33305135249770803f0f33744243840fa04133342f3b11443a805a3961653cf7d004610e8703cc17a4383fc16541d4100af3b159468d2a312c04e4ad42f61244406c5fa9d81952d91440754ec4bf4b01a45101cb2fdbf405a,by decide +kernel⟩
theorem c1762 : C 2421011 3732011 := j 1 5 c1763 c1766 (by decide +kernel)
theorem c1752 : C 2421010 3732011 := j 6 0 c1753 c1762 (by decide +kernel)
theorem c1728 : C 2421000 3732011 := j 5 0 c1729 c1752 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1770 : C 2421100 3532100 := ⟨s 3 1 (s 0 2 (pg 2531100 144 8 0x1010101010101020101010201030201010302010203020106020105040105030304050204030609010503020f010603050a0408030a0509090c0a05060c07021205160308070906141903070b090f1e0c180905190f0a111b241e0f120732060e280f32100918151b123c32190915211b2d5a190b630f28232d1e3331206c23372d361596122a782d96301b32163f87) (pg 3531100 192 8 0x1010101010101010101010102010302010102010201020302010402020105040101040303040203020403040209010503020a05010603050a0408030307050909020a060405060c07020c060505110308070906140a0f03070b090f140a0c18090504150f0a111b06100e120c0f120732060e16120f0f23100918151b120a321e14190915211b2d3c1e190b0e550f0c1c232d1e33312012302a2313242d36156432122a42362d2d69301b32163f871e50465a3c4b1b3f2340d8466e5a4b212a)) (s 0 2 (pg 2532100 216 9 0x80402010080402020080402020080c04010080c04010100c04010300802040081002050180c0805010100606040040205018081e010300c0a07018101003050141207010301405030300405010480a130180c10070481828190181c160907854120c0c0100a050c838020a088540c240f03c24071183c0c0e1403c64070482430150d820143c0e05832090a884360a118fc3619059501e0f1408c54030f0cc620e091b04637168d82a38188b4242a3c05032960a86c2c05190587e690f2d0a8422586c7e23201bcd2463b94496217e0b45a78349f81228194b05436161b9546952a1c64701faa126871b1fb484b89abc7e93) (pg 3532100 288 9 0x80402010080402010080402010100406020080404010100404030100408020100408010200402040180c0802018080803020081001008140602050140206018140e03020200603038141207010081406020140c0c01014040c030140a0e0180c100704818280a0780c0e07020241e14008241818020140a040a838020a088540c0608038240c078480e23078181c160903c1e230382412180a86c100a050c838020a06412150a830360a118f0061b0c82c1c460783c181c118a8061e198c41c12090c0542309840282d1b054702c028b4242a210d82819169a42a1b0b01464161f9a43c1e28118a8061e12c363f11870486f34918dc092892c422a381885a2d12150d27e048a0652c150d8580a320b0fc69348f10e32380fd508407a1c6c7e23201bc4b43a315e3f4983d2c425ececb45a783495e4d09140c8e1871a4a86c2c370333b)),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1777 : C 2621100 3732100 := ⟨s 3 1 (pg 3731100 256 9 0x8040201008040201008040201010040602008040401010040403010040802010040a040080408030181004030101006040102402050180814050081806050501010030181c0a09048081406020140c0c0380818060281422030401c12060a0281e030382c120f0a028181804814081507828221b030401c120603c24070e8540c0e0b0481e0f1184012180a86c240a19078281904854421b168f03c1905838741b07830382316878663110048602a1184c482d1b054ae0d1904854421b0b45a691806c64161f9446c1e28118b43c2586c7e23201450e46371689621152b8a22d12150d2872d26526601b190587e348e4d887510fe58961b1f88c805121d0e8c57a40a296212f5e6a22d3c1a4af2fad1c2515e9a580f320d51a54a87384c67e) (pg 3732100 384 10 0x40100401004010040100401004010080100c020040100801008010080300801010020080101001010010040400c030100200c020100301002020010040500c02028050040600c0501c030100800c0301c05024070080202806010050180c008050080c018050140e00c0302007024060500a03c0301c070100903c14004090301801005014040540e0040a04415018060400e0480c03c1201c1d0180f0180e0581203c0f08c07024090601506c080280a0c81c0081406409054150301b028230f00306c1902c0e0e80c03c0f0301c08c2a00c1e0cc3103812048300a82304c100502d0d8150e01f034050b4120a8420d8140642d1a41506c16014320583f144180781e14046150060f04b06c3f08c1c09051078691186e0245112c210a8700f8240b42d090541a47e024280c89924c2a0d82c028640b07e1a4390c03c21c321c03f2a08403c870d87e118802883c12c87230af0fc511080f258422f4f31205a168f0348af1341214064384512f4691506c1609b104194ecd25281b3cc641f4631f950498871b8191b0fc4ed7a06c78259cb16d5e1f8a22101e4b0845e93b2ac902d195259502f55e2698c0b5952897a349802c1362d0e1655a4834bd3ccc60b4c83e8c68dfb1438dc0cad09da0d39c363c12ca8cf38dd3b3f1444229412fb1),by decide +kernel⟩
theorem c1769 : C 2421100 3732100 := j 1 5 c1770 c1777 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1782 : C 2421101 3531101 := ⟨s 0 2 (pg 2531101 288 9 0x8040201008040202008040202008080202008040602008080601008040c02008140203008140603010080a020200c02050480404030180812060081806050500c0208018140a05038081206030280a06038140e020183c0a1601818040704818140a0384402030382c120f0286412030702812050503c1e0a058183601088483c0f0901c1c220101812051403c32190802424060582836120f0782a1d0b00c121510808322d078885219010245439078781423168784211008c440031988828231b8b46c150c844cc060906c1e46190b49644038c0363202048421e43814aa5a1f95c84090d8fc4640032a8502d0c934f64b0306cb822558b4b41e1b8c90e5a318cd100e300252208330f0d2a5051f5443f258cceebb090d8a22d69475c2324d055c296060d8c65502e541eff551915e0e82b18370e34b0025fe3c21c96e73bbe9c263) (pg 3531101 384 10 0x401004010040100401004010040100801008010080100402004020040200c010040101002008010140100c010040400c0300802008030080400c0100c02024010080300c0202401014010180300404028030040800c030080501407008090080401806010050180701407008030240601405044030180201c090180a0280700c0e0040301c0b024030300503c0a024030380a024050100603c0f0280b0181b0040503004038120300f0140d01c0e0880201809014160480f03c0a06410024120180b0280705012028140781502414058030241508402064090900f0880b07819008090381c0e40b0100c0480a08c2d07821044010c42000c0f0900c0581408c130902d03c27054190443a0b0060481b03c42010320b42d0784401c3006c32010120841e05472014190f0141183f06c3c10809064020fc2310006198440a02d0644d0845a12c0606c2a0c8222ac21030240d81e0dc3208c64168630cc88038600242d19008090420f0692940a1f42d1d43f12c331dc37210120d8510b4462000c474371405a0c89a054e12580c0d863154050fd5603c4b2d03c1b8642bc0e144b43181b12cc31341c30012488103307821c4b39c63050fa384631f896198ee44c630906c2885a294961a63a06510264644d02a4ec874b0181b0c62a80a4edef),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1785 : C 2422101 3532101 := ⟨pg 3532101 576 10 0x401004010040100401004010040100801008010080100402004020040200c010040101002008010100100403004010100300c020080200c02010030040300808004010080300c020240101401018030040401c0300c010200300c020140501c0201c0200804018060100501807014020140200c09018050140e00c030180201c090180a0280700c0e0040301c070100900c0c0140f00409024030380a01005014040180f038010280b01815018010140c0100e0480c03c0503407038150340201809014160480f020070281901c09024120180b02807050080280a0501e054070081405803024150540c008190240108c0f0880b00c1b064020240e0702a03c0b0100c0480a08c2a00c1e04011044010c40e0480303c24030160502304c100502d03c27054190440e0b00509c060481b03c420103205019060150784401c1506c1601432010120841e05454078050643c050460fc150183c08022024190083f08c1c0900619803104280b419134210245112c0606c0708c320881c1882d0840c09036078370c82316c090a0320c0330cc880382a0d80908c0a19008090420f0691a43c0287d0b4051c03f12c330a84d0dc0f0c444048361442d11880030d212c370443f16832268150fc9303c960303603855154050fcfc1680f12ca30443c1b8642bc0e0fc12140641806606c4b30c4d070541b012118dc0400930c7821c4b39c63050073cc641f46305469258661509a2308718c0b0646c2885a294961a51124c960647726499191340a87e2f4690792c0606c070aa2a80a4ed3b2d01e7702203d4502cbd3847d0707e39ca50b493330366548708caf60024231ea384a50ccbd4389644cbb0fcaf039b90b4c83e8c60a8ff3fccc771184382d2bc327a4332d14a4b20d0a8bd4992c0c8ee4c8513864939c543f17a3498144c3006cf555168654e1ad5290f3b81897744c160fd3b708fa0e0fc739a4af82112f2a438466a5c24ef336e5c212d6572d761552c89976,by decide +kernel⟩
theorem c1781 : C 2421101 3532101 := j 3 1 c1782 c1785 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1786 : C 2621101 3732101 := ⟨pg 3732101 768 12 0x100100100100100100100100100100100100200100200100200100100200100200100200300100100100400200200100400100100300100100400300300200200200300200400300100300200800100100200300300200900100500100600300100400700300300100800300300200500500700200700200200400600600400500600700500200500200300900600500500e00300300600200700900600a00a00700300e00100300700700400900300c00500f00100900900300e00a00400500500400600f00e00100a00b00601500600100500c00400e01200c00f00500d00700e00f00600d00200600900501601200f00800700a01900700900901200600b00a00701400800a00a01401e01500700201401600300901501500c00201900900102300f02200b00301b01900200900e01c01e00c00f00b00400c01200a02302a00301e01001101100103100e01200300f02400c01601402301301001402d00f02701501901100e01f00d00502700601201b00f04200403201401901801501e04400701501b01600503200401202101e01503c01801e00501903c01404603f01500603c02002200901900203f02301c02400604b01b00304102802d01904d02100905104b00601b00702303202201c03e02402d02100c02403601e03703202305b00902803203003303300308500e02a03600902300a06400802404203c06903903003c00a07d02d00507003f04b03302a04d03700f03104401203605102d04608000c09603c04b03701103f05a03209a01503f05104200f09600c03600e05505500503f0b404805a00f04b0a301103c06e0640af00e03f01205006406006601b04b0060bd04d01c05406c01204609b0410100090c307808704b0e70630140070f306407d01205101506909606605409a08c08706300b01906c0a205a0a509606911101b07809601907709909900905b13402a07e0a201b06901e12c01806c01c0aa0aa00a13b0ab0900b401e17706502200f14500b0bd0e107d01c07e0e70a502d0930cc0360a20f30870230af18002408c1360b40e10a50330bd10e0961130bb03f0af00e0f30c602d0c80fa0240a202a0ff0ff00f0bd1dc11810e02d0af0321e90330b414a12c20d02a0bd0360f012c0320ee1320510e10122370e70540fc1440360d218111303001b0f51541681950e12b512903c0152d90ca0621770360dd01603f13b1c20fa0380fc1ce1a419512902104b1441e610e0461a91c213b3330511681c204b1651cb17605512c22617607e17a1e605113b05a1901f40481440541fe1fe01e3b118123021c05a15e30712f06602d3cf0212372a317705417a2b51ef0640231b92640a21e62d919506920d48006c1a43022bc2a31ef03706223732a1c23392310bd20d02a52b0871940c42ee06c1e607e2fd2fd02d1c707059434832a08720d0965bb09921c08c35238462707e2370a22d03840962ca3960f31f90aa6a40372b50fc2f43cc0a22764833390900512df3fc4384bf2a30af77037b0b403f27d60e25e1264653390420bd3b15462ee0a82f456a4a60464bf37b0630e13cc5b232a0d24fb5463b194c04d52b5460e136b0c45614620ff384672462,by decide +kernel⟩
theorem c1780 : C 2421101 3732101 := j 1 5 c1781 c1786 (by decide +kernel)
theorem c1768 : C 2421100 3732101 := j 6 0 c1769 c1780 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1790 : C 2421110 3531110 := ⟨s 0 2 (pg 2531110 288 9 0x8040201008040202008040201008040602008040601008040403010040603010040a02010040a030100408050100406030300410010280c0407040040802018140607020080c030501404070300c180a02818060903808100a01808160b018200e090081428010682c060702818120f048540a070304812050c83c0c04088141a0912050140f0901c040d118181c0a0f0240c2108840120a0705436030782c62031382032090a83c241b1686c1a320782816120d0dc1e28118b40a0d060cc1e220286c4c46118643c160b8d82a06139a4240711878b41b0918c66300d87828161f864822d10a4c125b0d060961b1f88c143605b348c0b139a05c2d0f0846c4e528b4644634a1c1e27120dd1e6607944e428551a4965a21115443f091d482fa1b054d25a413746d130b265c25a1e1097a4b61a1cc65baf2bcfa4e241b8e70e348794421) (pg 3531110 384 9 0x80402010080402010080402010080402030100402020080402010100c0401018040402008140402008040803010040802018080203018100401040040801018080e03028040802018140607020080c030181c0a020381806020501808050300c1207010200806018080a060580c10040182402050a00412040580c0e05030241e09058280a07030481205020400a0f030102205068240c1007048040a078480e02068342c06070281812048181e1208840120a07030121b0183c14011880c360c04064120a0583c241b1686c1a140f03c140b070103437078303814078b40a0d060cc1e220286c24140e0a84613030782c171b0540c271384064120388c3c241b06c242d1b06832300d87828161206c324116878064d23024a20a0d060961b0f084460a1b02c828c2302c4e3c160b85a1e108a8184e528b4480e230f05a870789c4837479981e511b0f0502c3f0c86e4b2d1088aa21f848ea411a0c12c360a9a48c1436059ba3643a302c4e25a14b85a1e108d85125b0d0e5a0496d18d25797c3c4e241b8e6ab319a43ca210b0ca15411abc42755a21114872d18cfc247520ada87360a9a4b4439f68a7536297022c),by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1793 : C 2422110 3532110 := ⟨pg 3532110 576 10 0x4010040100401004010040100401004010040300801004020040100401008030080100c01008020040400402008010040400c0200404008030080100c030100200407004010100100c0201c03014010100200c0500c0400c040080600c0301c0500807018010080202806010050180302402014020200401803008050180800c030200400c0900405050010240402c0301c05008040240f0240b00409014070181201005014040400503801018040440503403018060400e01c0b0080a03c1201c020340d01c0f0180e0280c048090180f0481101c090240a0380c0241b00c050280a0043100c190080c020190240a02c0f0180c06c0a08c0e0340d0500306c0f0280b038040682803c0f0301c0500f0a8030140d0303303c2201409048120501c0a815038130180a0501605c360540609c0b070100142d0480708c1e09036050070482d0701a068190541b05805078140582406c191040f0781e00c4d11809068310180a0681812c1b0782108c0a0482402c4108c690a81c02c270f00908c2e0b41e0842a0304e058620b42d0900e1183c0b47e0240f0640e0903716c341980f06c360b00a0f0280b07e0c80d0a84b0783c108450c8700fc120d041084200d03003c870d8151a44601c0d1b016320150d887150380584e12c3f1184d03c5a0f0421b05112cc30b45a1680916c8c348691184d0481e0c81c1206e1ccab18c69078361b0210dc8c140194ec2316c54084752d01b1a48a19023168631f8241a08210840398871b8191b02a3489a068871f4fd1204b0a86c295111c02c4c82d144313d41e2d0782117a258271f8e1168b40dc8f2d8af540bd3488c0dc631809c2402d2bce63853b3481509d441086e7a83f28995118b62a0423a8e12f4d239c2d320462d0c6134f73410492487438dc0c81b445a44d1423e841348e724096150d852959805294ec5a28862514a5690f012fb11a5113f063478418706e47aca1a50e4a57a691181b8c6302b25798112dc2,by decide +kernel⟩
theorem c1789 : C 2421110 3532110 := j 3 1 c1790 c1793 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1794 : C 2621110 3732110 := ⟨pg 3732110 768 12 0x100100100100100100100100100100100100100100100300200100100200100100100100200300200100300100200200100400100200200100100400300200100400200300200100300300400200100700100100400100300200700300500100400200300500300400300400200600300300700500200700600100200200a00600400500600300900200500200800400600300200500600800300300800400300900100501400100900400b00300700500200400900f00900b00100900500700601200400500500401000500e00100600401100500d00300600601000e00700b00200a00f01200700200d00d00100600f00600e00a00c01200900600f01201100700900900a00e00c00901b00300500a00a00103100301900200c00801900900a00b00f00600c01b00a02300e00d00d01400301b00f00a00b00e00401a01c00c00f00f00c01c01400f02a00300500d00c03300f02200500901201201401c02a01500e01300600a01401601703601500602700b01c00300d00502d01200702301e02403601400701202d01c01a01a01901501b01600501e01401602401b01903800900f01e01e00304d04600901a03100600a01a01804b01b01e02102300a01202400b04100501e06902a01c00b02703c00902302e02d01e02102a00c04e01603e02402d02d02400e04603c02d07e00900f01900e02403705b00702d06600f01b03602c00a03c02802c07e03200d02a03901201e03c04204503207003f01203404102102003403000f08703601506904600700d06c01608c03c01503608705403801604e04b03f04600b04200f05a03c04206c05104b0a801b02d05a05a00905b08c0d201b04e04604d01201e03201c04806e07305105a06306901e03606c02103708c00f04101913b02305b0540210750b401b06908a06402305a06307e0240680820420400e608706e01906c02a0d209a01a08707d0fd01b02d04b02a06c0a511101505b02c13202d05103107108401e0b407808417a09602707e0ab03605a0b403708f0b60190961500bd03609c08c03706306009c09002d0af0e60a203f13b0d201502714404206e1360b403f0a21950460b60a80420ea0e10bd0d20210c602d0c80460b40c604d0f70d00230e124908710e0dc03201b1111a41341420510a90410d20e703605a0960540d814a1590f310e12913b05a0a20620e20630a51a40f004b3b10691110fc06311e04121c05101d11e19e12c06910e12917a06c13811806e0c60c02b215e03714a04b14407e2761ce04e1951772f70510870e107e1441ef1c716c1500843960870f309315318c05a19008c16818c09a3d41c207517a2a310e21c0a511309a22204b1c23a304d2370a21d41a40a51291201d41b008720d2b21e60bd3b127603f0752081c40c614a5be0bd1e62262990d22221f80c623c0822a323703a23c2b50872580d221c2520e72e52700691c70dc6db1950f52352940960513334ec39c3c62ee0c32762b50a210e1c20fc2883de38e07d60337b3b110e1e61262a61291ef4ec2d00e136b7a813b3332f412935a0c36540f30572261344da38413b32a37b46e1443a834814a25224081641a0a53de0e13cc17a,by decide +kernel⟩
theorem c1788 : C 2421110 3732110 := j 1 5 c1789 c1794 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1797 : C 2421111 3531111 := ⟨pg 3531111 768 11 0x20040080100200400801002004008010020040080200200800801004004008010020080180100200401801004008008050020040100100201001802002008010020060080080300600401802002020008020040040180200e0080080500201001003002010018070060040100600600c0100500a0080280200c00c0100400c018020010080180180400a01c0100300a010030030040140300b0060180100400602400805014028008060060100500100601c0280601200c0600500802c0100800a01001806010028048050080180500501e0180200b00c014068090020140600401c0480100a0060300280d00e0080600101a050010060120140500c0240240300f0140200880900e0240500800c02c0080900e0500180f0140040981e0060480480c010014088030120280580f0240080c80904803c0600d01202c0301801e0280100901c0100c00206e02c0200c0240280380d01e0b40280d0180840880101e0880280d01c00c078140200300b01404604c0301e0120340b80f04e0540301302200c138100140880301200e0500781e048010190010340481681e030068090070360540d81e0280100902100606c0a8040820b4028190060e40a00e0700241b01b0140680c00f0660240c80203c0841180a06c018028410401101402d03202c1381b0420480d02e05a0780301b0540301302200c208118210180900702803c0541100505a08c3200201a09c120370580cc1805801c03c1382a0120b41e028010044098420780c81b84b0b40280882708a0b42203107e0481c833012104168070600783301206c0541e02d08c0503600c01423c2703606e1402d03202c0342083602a1441a05c0b40f0060360c60242600507e0306184108c03c258090b61401e02a0881905780e0a20100d04e0900b42085803612c3006309a0700f0a202403c6185002008855078046190258210ea1443181404413845005104168008620fc090390660242082d0aa0d218c1206c0541e02d03f0cc03c43869028478138750d8064460841321901601a1dc0a81687513221c5a0780300cc1c8c61540280388f14a3848701e0320683a8b61403304400b17a3843e81c03623c1a08702a2402d0821600d8708b410e3481e144048078d68dd01a288528f008c3204b04204e2a80c8a207e2bc2209c228028820b418c1346e01b1c8330121b812230c6902d1c206c888f00aa17c3f0cc2583e88982a1fe138750d8064154619080a2384900341ea39c2a05a4380b5130231e00c0331fe2d00382d92c1c218caf8f32520f0190341d46b4c310e0064400b17a3843e81c036082514871fe208580361c22d04385e93205a6549d83c6b41d4a281a28812cd218c0766409608409c550bb07e3cc72cca8144105a0708ab1346e0ff03335a7bcc09226541682584e2be888f00aa3746612c2a32ee150289ad1386541f9b00c82a8c3210144065451c73d49d85a438,by decide +kernel⟩
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1798 : C 2422111 3532111 := ⟨pg 3532111 1152 11 0x200400801002004008010020040080100200400802002008008010040040080100200801801002004018010040080080400200400802002004020030040040100200400c0100100600c008030040040380100200801001006008038020020140080400400c00804006010018030020080300300600802805004014010060020080100400c018020010080180180400a00802802006014020060060080280601000c01806004010018090020140500a002018018040140040180700a00802009006030028040160040080800a010018060100280200500a0100300a00a0380080600802c0300501a00c0300100a0300200e00e02c0100a0060300280d00e0080600101a01c0680200c0240280a0180480480601001c0500802201c01007012028040060160040480702800c0280a0140040981e00604803802018020028110060240500b01e018060020320240082301c0040600d01202c0180303003c05002012038020180040a00780b0080300900a00e0340782a0060140680c0200440880101e088028090080380180f028040060160280540701300c0280a00901a05c0782702a0180981100602c0e01000a0141100602401c0a00f03c0900203200204c038120300540e0020300680900702a0180a81600a0780a0040240840181b02a0102080f03c0140c803072050070380120680e01500c0280d01801e044110090320080f0210460280902400c014208200061041402a00606405827036084048090340b81681e00c06c038230180981100602c188050230420301200e0500780a82200a0b41185b0120080681901c090180070580bc020300b00380781b0180a8048230140f01400802204c2103c0640341504b03c0f00501104e1141680507e0c41f812068014198090420801680706003c078220880481b0150780b42300701a1b00600a11e0e40a83606e0441f85400c0c80b00d0820d80a83f0240d02680f0b40f00603601c1540484c00a0fc060c305a0502300f0960242d83f0220f0150440c81a42300e07e0480201a0640702402d0660382c01b0961803184d0380781b06c02403c1b8310b6140080090322a83c0230b6024258210ea1443181400e06c2708a00a17c1185a0021880a8690481a0050660241082005a118078348630160643602a0f01681f85b01603c438690283f4108270960a8360190ee0544208d0181901601a1dc0a8168510480344606903c2d03c0180660e40e0aa1540280388f04e1f87085a1680780c81a0ea2d83f02201e2f44400b17a3480787d03806c3182c06821c0a89005a0b43301c1600d8708b410e08c5781504e5101201e0dc1886e8ab064034510a50662f4230b6024258210271540645103f15e0381b09c1ce0b4050be08c2d06302a0463700d8d0028330121b812221c1e0d205a2bc1901b2222f4198550be1f85b0162583e8208d20542f42104e12c1506c0320aa264151080a2384900341ea39c2a05a1441888c02d14a24c770231e00c00d84b154550b400e0b64440d8e10c6478208f32520f0190341d46b45d8620d24380191002c0fc9d9a403c3e81c0360822146010e3481688216004212ce116821c1183b9110420b4ca93b078680ab8630ea3843201a28812cb283f3180ec9d8310484b04204e2a85d83f17a0d809cd213b0b4050be08c2d03845585408c6e0ff03335a1d4bd1812444390e05a0961386289a0b671cbd06605a1f4dd16c0589613b02d2ee15028929108270ca83f36019011887264151080a2032a28e39ea0d28341f8754108c02d14a24c7705da0112c834f78370c48dc0e0b64440d8e10c60ea71c1b84b3cc2f5068640d07515a8a52ec3106921c4a41f834a945820f0fa0700d820a531b332a2d020abc41a25828b3346e2647f91d1183b91104270808d658c34ec01d570c61d47087e28812c3fce587e6301d93b0aa6c02715403756a3f17a12669021cf78dc1bab2834ad01c2384ff08c6e118888b330a2a8c57bd4186b65bd8b412c270c513416d145189261f4105950096603fdd8cec0b4bb8540a218663d2032a94c118188dd619080318e1065453b10d215e2d99986310f042300b49c0ee0269292bea8c9641a1c2dac620bd7d25b1d88930d8e10c60ea71c1ba3117a9c43403acec76252a3a1a4870a8d008fc1a54a2fd099a0e4102dc6e906d99951eaaf03859c9ce22329857c6e26421cbbb523b911042708,by decide +kernel⟩
theorem c1796 : C 2421111 3532111 := j 3 1 c1797 c1798 (by decide +kernel)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 100000 in
theorem c1799 : C 2621111 3732111 := ⟨pg 3732111 1536 13 0x800400200100080040020010008004002001000800400200200080080020010010004002001000800800600100080040060010010008002004000800400200200080040080030010004004002001000c004001001800c002003001000400e0010008008004001001800800e0020008014002004001000c0020040018010006003000800800c003001800800a0050010014004006000800800400400300180080010020018006004002800800a0020018014008006001800800a006004000c0060060010010006009000801401400a000801800600400500040060070028008008009001803000a004005800400200800280100060060040028008005002801000c00a0028038002006002002c00c005006800c00c001002803000800e003802c00400a001803000a00d0038008018001006800400c00d00100180120050050030024009003002000e00a004004400e0020038024014008003002c0020090038050006005005002800201300f000c0240070010030010005008800c01200a005803c00c00c0010064012001011803800200c0068024016003001806001e00a001002401c00400c000803800c007802c00800c009002800e00d00780a80060050068030020011008800401e022002802400800e001803c0280100060058028015007004c00c00a00a002401a017007809c02a006009804400600b00e000c01a005002808800c012003805001e01e0120010064001009801c02401800a807000401800d004800e015003005402c00500f0050008012010800c03601500200e001200f00f001403200301c805001c03800480680380150030028034018007804404400900c800803c0210118028024024003001408200500d800c082028015000c03200b013806c042009004806805c02d00f0018036007011803004c022003005807c024005008c04200c012003805001e00a808800a02d011816c012002006806401c024018001c05802f002000c05a058007003c03600c015002404600a01e00a0010011009810807803200680a807201200f00f0014011013811405a00501f80c407e01201a0014066009010808005a007018003c01e022022004806c01501e00b408c00700681b001800a046000c07201501b00dc02203f02a0018064016006810406c01501f804806800b021003c0b403c00600d801c055004813000a03f00602a003602d00a011801e04b004816c07e01101e00a808806400d813808c00e01f804800801a019007009002d01980380b001b02580180b4063026807003c036036004801e037018816c01e04100800240320aa03c008c0b600902580840ea051031805000e01b027022800a05f011816800201102880540d202403400280cc01202101000b408c00f01a40c600b00c81b005407802d00fc0b600b007821c0d201407e806c00c02702580a80d801903b805410808d00600240b602c00d03b805402d028809001a07100d81a403c0b403c006006603900e02a815400a003823c04e07e05580d80b40b400f006403407505b00640ca02200782f411000b05e80d813800f03e807003606301600d010e01504800b405a06600e02c006c0a201f82d010e023057805404e14401200780dc06206a0024156032006828814a03305e811816c01204b010804e0aa00c828807e0af00700d813802106300b40140be02302d00480a2015008c1b801b068005001e0bd01206e012208701e034805a0af019006c2220bd01981540be07e05b005825805105481041a402a05e80d801804e04b01501b003202a8264054108028838402410e01a03d41ce05402d02880c40e201b00b414a093077008c1e003000d812c1541540b400380b611100d83840c611e02083cc25203c00a80740680ea0cf003c176062034843800603306e805807e13b03604e003c0fa01c00d8082085060043834805a08200dc25202102585100fc16808701180ee11101080b432a13b01e06802ae05100901d41c206400d051009616501f863007613b018809025808402705502ec07e04383cc0d80270a9814427605a00a05f0118168024026415605402306e03fc01e00a86b40ea17a0c0848821c21c02d012c09c0c504d016c38e04b097819805a07d0dd05b005802111b82883a802d0bb81500a2129042027032a03f0d8019004608709901504200a200c873417a1c702a86540d220d01f81d44101c403601682941260ee02ec40209601387983de03703108dc0380b611100d83840c603a871c06e04b0f302f441a02a01d01a03a82b504380782ec0c406908700d81e603f01a452805113800f005a1c703801b01044a60d9865416804111a821c41a0960288ccc46e09907f84741180ee1110108708023165830c4ec00703b88dc14402407507081f828804b03fc39607e18c01d80fa1f90550d801382a801b8ad41f810e0f3049854c0a204387bc1b80dd16501a45a009002883843fc08c1b810e005411119981445460af03d0d681862d91bd82d007e05704e06282680b621200b446212607d0104654009198010817a3b10a20ea00b42ee054028818618f1200ca894c04601883746180a51bd818c1c20321cd05e887032a06902bc16c333031821c8200af1d882d09c03b802684a42be2a309601387980e11b5831017a3e905d82c47620930360e103180ea1c701b88c417a0ca8b640e80d003a93b076210e01e11d034843806c072c4020fc06914a0bf405a01f941c20805b237120c6cc32a0f511a821c0e1075093c39c11125302bc8dc13204385dc6a41dc22202100c66a50231c7010e46507e03cc6f618c047851497e0bd28804b00d21951cb03f0c601e60258e9c7ee55507f91440dc13b31382f42be6182a6051021c14514c8dc8b2823130187080ea49f089973414a126352815044466605115182bc0f40af955414a0e12d908dcc4e07e05704e0af816c35986540b446212607d010465437b05e82767bc079996c1ea0b42ee05402881866f9146497e0620dd030cd3e19531387080c808f4cc9a943962fd1ab86902bc16c33303195180694308924ec40150b2982c13425215f15185e87980e10bf47b21880bd071cf021620bb97ac3fca200ea1c701b80a540f8bd06545b21b9276032a5cd14a0a5d0bc13b43806c01e62a32fd06914a03a748081f86668e305b03ccfd220d0b7283849288b0cea3504381c20ea12787382224a60e9cd26372177030d2fc01b4c8031846eb1304638e021c8ca0fc07984924ad21b0a292fcdf2069024c52e92463004a45460963a71fb995097e13b0834444999094865586020d5898870514c16594039c6f641d3f48e101d4b64151a9044982375dd88c4426b130dc85115182bc0f40af955414a69311b815ec9b0ae09c02bec71129ac4c6540b46ae13b19507e93018bd04ecf7874e0d48396f151860445a94d8951925f81884fa69f0ca85462be376913023c3336f90835a943960ca91953ec2bc16c3330319518,by decide +kernel⟩
theorem c1795 : C 2421111 3732111 := j 1 5 c1796 c1799 (by decide +kernel)
theorem c1787 : C 2421110 3732111 := j 6 0 c1788 c1795 (by decide +kernel)
theorem c1767 : C 2421100 3732111 := j 5 0 c1768 c1787 (by decide +kernel)
theorem c1727 : C 2421000 3732111 := j 4 0 c1728 c1767 (by decide +kernel)
theorem c1605 : C 2221000 3732111 := j 1 3 c1606 c1727 (by decide +kernel)
theorem c1497 : C 2220000 3732111 := j 3 0 c1498 c1605 (by decide +kernel)
theorem c1005 : C 2200000 3732111 := j 2 1 c1006 c1497 (by decide +kernel)
theorem c633 : C 200000 3732111 := j 0 1 c634 c1005 (by decide +kernel)
theorem c1 : C 0 3732111 := j 1 1 c2 c633 (by decide +kernel)

end EN.Data.MainBox
open EN.Data.MainBox in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a330077_R2.H2 := by
  intro w hw h
  apply piece c1 w
  intro i
  fin_cases i
  · exact ⟨Nat.zero_le _, h⟩
  all_goals exact ⟨Nat.zero_le _, hw _⟩
