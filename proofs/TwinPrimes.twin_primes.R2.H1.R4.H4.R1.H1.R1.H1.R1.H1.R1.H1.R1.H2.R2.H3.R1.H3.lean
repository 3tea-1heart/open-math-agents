import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1
import Mathlib
/-!
The exact Heath–Brown identity in ordered tuples.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- H1HeathBrown -/
section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1HeathBrown
noncomputable section
private def remainderBase (y : ℕ) : ArithmeticFunction ℝ := 1 - ζ * moebiusHead y
private theorem remainderBase_eq_zero {y n : ℕ} (hn : n < y+1) :
    remainderBase y n = 0 := by
  have he : remainderBase y = (ζ : ArithmeticFunction ℝ) * ((μ : ArithmeticFunction ℝ) - moebiusHead y) := by
    rw [mul_sub, coe_zeta_mul_coe_moebius]
    rfl
  rw [he, mul_apply]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hprod, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have hdvd : d.2 ∣ n := ⟨d.1, by simpa only [Nat.mul_comm] using hprod.symm⟩
  have hle : d.2 ≤ y := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd).trans (by omega)
  have hz : ((μ : ArithmeticFunction ℝ) - moebiusHead y) d.2 = 0 := by
    change (μ : ArithmeticFunction ℝ) d.2 - (moebiusHead y) d.2 = 0
    rw [moebiusHead, truncateLE_apply, if_pos hle, sub_self]
  rw [hz, mul_zero]
private theorem mul_eq_zero_of_lower_support {f g : ArithmeticFunction ℝ} {b c n : ℕ}
    (hf : ∀ m < b, f m = 0) (hg : ∀ m < c, g m = 0) (hn : n < b*c) :
    (f*g) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun d hd => ?_
  by_cases h : d.1 < b
  · rw [hf _ h, zero_mul]
  by_cases h' : d.2 < c
  · rw [hg _ h', mul_zero]
  have hp : b*c ≤ n := by
    rw [← (Nat.mem_divisorsAntidiagonal.mp hd).1]
    exact Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.le_of_not_gt h')
  exact (hn.not_ge hp).elim
private theorem remainder_pow_eq_zero (y k : ℕ) :
    ∀ n < (y+1)^k, (remainderBase y ^ k) n = 0 := by
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by simpa using hn
    subst n
    simp
  | succ k ih =>
    intro n hn
    rw [pow_succ]
    exact mul_eq_zero_of_lower_support ih (fun _ h => remainderBase_eq_zero h)
      (by simpa only [pow_succ] using hn)
private theorem remainder_term_eq_zero {y n k : ℕ} (hn : n < (y+1)^k) :
    (Λ * remainderBase y ^ k) n = 0 := by
  have hL : ∀ m < (1 : ℕ), Λ m = 0 := by
    intro m hm
    have hm0 : m = 0 := by omega
    simp [hm0]
  exact mul_eq_zero_of_lower_support hL (remainder_pow_eq_zero y k) (by simpa using hn)
def sixthOrder (y : ℕ) : ArithmeticFunction ℝ :=
  6 * moebiusHead y * log - 15 * moebiusHead y ^ 2 * ζ * log +
    20 * moebiusHead y ^ 3 * ζ ^ 2 * log - 15 * moebiusHead y ^ 4 * ζ ^ 3 * log +
    6 * moebiusHead y ^ 5 * ζ ^ 4 * log - moebiusHead y ^ 6 * ζ ^ 5 * log
theorem vonMangoldt_eq_sixthOrder {y n : ℕ} (hn : n < (y+1)^6) :
    Λ n = sixthOrder y n := by
  have h : Λ = Λ * remainderBase y ^ 6 + sixthOrder y := by
    unfold remainderBase sixthOrder
    rw [← vonMangoldt_mul_zeta]
    ring
  calc
    Λ n = ((Λ * remainderBase y ^ 6) + sixthOrder y) n :=
      congrArg (fun f : ArithmeticFunction ℝ => f n) h
    _ = _ := by simp [remainder_term_eq_zero hn]
end
end H1HeathBrown
end
/- H1BTypeIIIOriginalHardLogTypeIII -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
theorem originalHardHBLog_sixthOrder_range {x Y : ℝ} {n : ℕ} (hY : Y ≤ 2*x)
    (hn : (n : ℝ) ≤ Y) :
    n < (⌊(2*x)^(1/6 : ℝ)⌋₊+1)^6 := by
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hroot : (n : ℝ)^(1/6 : ℝ) ≤ (2*x)^(1/6 : ℝ) :=
    Real.rpow_le_rpow hn₀ (hn.trans hY) (by norm_num)
  have hy : (2*x)^(1/6 : ℝ) < (y : ℝ)+1 := Nat.lt_floor_add_one _
  have he := Real.rpow_lt_rpow (Real.rpow_nonneg hn₀ _) (hroot.trans_lt hy)
    (by norm_num : (0 : ℝ) < 6)
  have hcalc : ((n : ℝ)^(1/6 : ℝ))^(6 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_mul hn₀,show (1/6 : ℝ)*6 = 1 by norm_num,Real.rpow_one]
  have hr : ((y : ℝ)+1)^(6 : ℝ) = ((y : ℝ)+1)^(6 : ℕ) :=
    Real.rpow_natCast _ 6
  have hu : (n : ℝ) < ((y : ℝ)+1)^(6 : ℕ) := calc
    _ = ((n : ℝ)^(1/6 : ℝ))^(6 : ℝ) := hcalc.symm
    _ < ((y : ℝ)+1)^(6 : ℝ) := he
    _ = _ := hr
  change n < (y+1)^6
  exact_mod_cast hu
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
def hardHBOrderedValue (fs : List (ArithmeticFunction ℝ)) (a : List ℕ) : ℝ :=
  (List.zipWith (fun f n => f n) fs a).prod
private theorem hardHBOrderedFactors_pairwiseDisjoint (j n : ℕ) :
    (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1)) := by
  intro ab hab cd hcd hne
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  obtain ⟨u,hu,he⟩ := mem_image.mp hl'
  obtain ⟨he₁,he₂⟩ := List.cons.inj he
  have hp₁ := (mem_hardHBOrderedFactors_iff.mp hv).2.2
  have hp₂ := (mem_hardHBOrderedFactors_iff.mp hu).2.2
  have hp₂' : v.prod = cd.2 := by simpa only [he₂] using hp₂
  exact hne (Prod.ext he₁.symm (hp₁.symm.trans hp₂'))
theorem hardHBOrderedConvolution_apply (fs : List (ArithmeticFunction ℝ)) (n : ℕ) :
    fs.prod n =
      ∑ a ∈ hardHBOrderedFactors fs.length n, hardHBOrderedValue fs a := by
  induction fs generalizing n with
  | nil =>
      by_cases hn : n = 1 <;> simp [List.prod_nil,hardHBOrderedFactors,hardHBOrderedValue,hn]
  | cons f fs ih =>
      rw [List.prod_cons,mul_apply,List.length_cons,hardHBOrderedFactors,
        sum_biUnion (hardHBOrderedFactors_pairwiseDisjoint fs.length n)]
      apply sum_congr rfl
      intro ab hab
      rw [ih ab.2,mul_sum,sum_image]
      · apply sum_congr rfl
        intro a ha
        rfl
      · intro a ha b hb he
        exact (List.cons.inj he).2
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
def hardHBOrderedSign (j : Fin 6) : ℝ :=
  (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) j
def hardHBOrderedCoeff (y : ℕ) (j : Fin 6) (a : List ℕ) : ℝ :=
  hardHBOrderedSign j * hardHBOrderedValue (hardHBOrderedFunctions y j) a
def hardHBOrderedOrderSupport (n : ℕ) (j : Fin 6) : Finset (List ℕ) :=
  hardHBOrderedFactors (2*(j.val+1)) n
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
private theorem hardHBOrdered_natCast_mul_apply
    (c : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    ((c : ArithmeticFunction ℝ)*f) n = (c : ℝ)*f n := by
  induction c with
  | zero => simp
  | succ c ih =>
      simp only [Nat.cast_succ,add_mul,one_mul,ArithmeticFunction.add_apply,ih]
theorem hardHBOrderedSixthOrder_eq_sum_products (y n : ℕ) :
    H1HeathBrown.sixthOrder y n =
      ∑ j : Fin 6, hardHBOrderedSign j * (hardHBOrderedFunctions y j).prod n := by
  let M := moebiusHead y
  let Z := (ζ : ArithmeticFunction ℝ)
  let L := ArithmeticFunction.log
  have hFunctions (j : Fin 6) :
      (hardHBOrderedFunctions y j).prod = M^(j.val+1)*(Z^j.val*L) := by
    simp only [hardHBOrderedFunctions,M,Z,L,List.prod_append,List.prod_replicate,
      List.prod_cons,List.prod_nil,mul_one,mul_assoc]
  have hSum (f : Fin 6 → ℝ) :
      (∑ j : Fin 6, hardHBOrderedSign j*f j) =
        6*f 0 - 15*f 1 + 20*f 2 - 15*f 3 + 6*f 4 - f 5 := by
    simp [hardHBOrderedSign,Fin.sum_univ_succ] <;> ring
  have h6 (F : ArithmeticFunction ℝ) : ((6 : ArithmeticFunction ℝ)*F) n = (6 : ℝ)*F n :=
    hardHBOrdered_natCast_mul_apply 6 F n
  have h15 (F : ArithmeticFunction ℝ) : ((15 : ArithmeticFunction ℝ)*F) n = (15 : ℝ)*F n :=
    hardHBOrdered_natCast_mul_apply 15 F n
  have h20 (F : ArithmeticFunction ℝ) : ((20 : ArithmeticFunction ℝ)*F) n = (20 : ℝ)*F n :=
    hardHBOrdered_natCast_mul_apply 20 F n
  rw [hSum]
  simp only [H1HeathBrown.sixthOrder,sub_eq_add_neg,ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply,mul_assoc,h6,h15,h20]
  norm_num [hFunctions,M,Z,L]
theorem hardHBOrderedSixthOrder_apply (y n : ℕ) :
    H1HeathBrown.sixthOrder y n =
      ∑ j : Fin 6, ∑ a ∈ hardHBOrderedOrderSupport n j, hardHBOrderedCoeff y j a := by
  rw [hardHBOrderedSixthOrder_eq_sum_products]
  apply sum_congr rfl
  intro j hj
  rw [hardHBOrderedConvolution_apply,hardHBOrderedFunctions_length,mul_sum]
  rfl
end H1Tail.TypeIII
end
end
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
open H1Tail.TypeIII

private def factorTuples : ℕ → ℕ → Finset (List ℕ) :=
  Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))

private theorem tuples_eq (m n : ℕ) : hardHBOrderedFactors m n = factorTuples m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [hardHBOrderedFactors]
    change _ = n.divisorsAntidiagonal.biUnion (fun p => (factorTuples m p.2).image (List.cons p.1))
    simp only [ih]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1.H3 := by
  intro x _ k hk
  rw [H1HeathBrown.vonMangoldt_eq_sixthOrder (originalHardHBLog_sixthOrder_range le_rfl hk),
    hardHBOrderedSixthOrder_apply]
  refine sum_congr rfl fun o _ => ?_
  rw [hardHBOrderedOrderSupport,tuples_eq]
  exact sum_congr rfl fun _ _ => rfl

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
