import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Encodable Primrec

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

private def lead (a : List ℤ) : ℤ :=
  a.foldr (fun x l => if l = 0 then x else l) 0

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (lead a)) ∧ a.sum ≠ 0 ∧ ¬ a.sum * lead a < 0

private def czero (a : List ℤ) (z : ℂ) : Prop :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) z = 0

private def rzero (a : List ℤ) (r : ℝ) : Prop :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℝ) r = 0

private def hasBoundedUnitRoot (a : List ℤ) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ czero a z ∧
    z ^ (2 * (polynomialOfCoefficients a).natDegree + 1).factorial ≠ 1

private def radialFailure (a : List ℤ) : Prop :=
  ∃ z : ℂ, czero a z ∧ (‖z‖ ≤ 1 / 2 ∨ 2 ≤ ‖z‖)

private def positiveFailure (a : List ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ rzero a r ∧ (1 < r ∨ ∃ z : ℂ, czero a z ∧ ‖z‖ < r)

private def violates (a : List ℤ) (k : ℕ) (t : List ℕ) : Prop :=
  ∃ z : ℂ, czero a z ∧ ‖z‖ < 1 ∧
    ‖z‖ ^ (k + 1) < ‖1 - (t.map (fun i => z ^ i)).sum‖ * (1 - ‖z‖)

def H1 : Prop := REPred hasBoundedUnitRoot

def H2 : Prop := REPred positiveFailure

def H3 : Prop := REPred (fun x : (List ℤ × ℕ) × List ℕ =>
  violates x.1.1 x.1.2 x.2)

section
-- SEARCH LEMMAS
private theorem assert_dom (p : Prop) :
    (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
  ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩

private theorem re_and {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∧ q a) := by
  unfold REPred at hp hq
  have hstep := hq.comp (Computable.fst : Computable (Prod.fst : α × Unit → α))
  refine (hp.bind hstep.to₂).dom_re.of_eq fun a => ?_
  rw [Part.bind_dom]
  simp only [assert_dom, exists_prop]

private theorem re_or {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  unfold REPred at hp hq
  obtain ⟨_, hf, h⟩ := Partrec.merge' hp hq
  exact hf.dom_re.of_eq fun a => by rw [(h a).2, assert_dom, assert_dom]

private theorem re_all_list {α β : Type} [Primcodable α] [Primcodable β]
    [Inhabited β] {p : α × β → Prop} (hp : REPred p) :
    REPred (fun x : α × List β => ∀ b ∈ x.2, p (x.1, b)) := by
  unfold REPred at hp
  let test (x : α × List β) (i : ℕ) : Part Unit :=
    Part.assert (p (x.1, x.2.getD i default)) fun _ => Part.some ()
  have htest : Partrec₂ (fun x (step : ℕ × Unit) => test x step.1) :=
    (hp.comp (fst.comp fst |>.pair
      ((list_getD (default : β)).comp (snd.comp fst) (fst.comp snd))).to_comp).to₂
  have hrun := Partrec.nat_rec (list_length.comp snd).to_comp
    (Decidable.Partrec.const' (Part.some ())) htest
  let run (x : α × List β) (n : ℕ) : Part Unit :=
    Nat.rec (motive := fun _ => Part Unit) (Part.some ())
      (fun i prev => prev.bind fun _ => test x i) n
  refine hrun.dom_re.of_eq fun x => ?_
  change (run x x.2.length).Dom ↔ _
  have h (n : ℕ) :
      (run x n).Dom ↔ ∀ i < n, p (x.1, x.2.getD i default) := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      change ((run x n).bind fun _ => test x n).Dom ↔ _
      rw [Part.bind_dom]
      simp only [test, assert_dom, exists_prop, ih]
      constructor
      · rintro ⟨hprev, hn⟩ i hi
        by_cases e : i = n
        · simpa [e] using hn
        · exact hprev i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  rw [h]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    simpa [List.getD_eq_getElem, hi] using h i hi
  · intro h i hi
    exact h _ (by simpa [List.getD_eq_getElem, hi] using List.getElem_mem hi)

private theorem re_exists_nat {α : Type} [Primcodable α] {p : α × ℕ → Prop}
    (hp : REPred p) : REPred (fun a => ∃ n, p (a, n)) := by
  unfold REPred at hp
  have hnat : Nat.Partrec (fun n =>
      (decode (α := α × ℕ) n : Part (α × ℕ)).bind
        fun x => (Part.assert (p x) (fun _ => Part.some ())).map encode) := hp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hnat
  have hspec (a : α) (n : ℕ) :
      (Nat.Partrec.Code.eval c (encode (a, n))).Dom ↔ p (a, n) := by
    rw [hc]
    simp [encodek, assert_dom]
  let find (a : α) (i : ℕ) :=
    Nat.Partrec.Code.evaln i.unpair.2 c (encode (a, i.unpair.1))
  have hfind : Primrec₂ find :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((snd.comp (unpair.comp snd)).pair (Primrec.const c)).pair
        (Primrec.encode.comp (fst.pair (fst.comp (unpair.comp snd)))))
  refine (Partrec.rfindOpt hfind.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i, v, hv⟩
    exact ⟨i.unpair.1, (hspec _ _).mp
      (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hspec _ _).mpr hn)
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨Nat.pair n fuel, v, by simpa [find] using hfuel⟩


-- PREFIX LEMMAS
private def prefixes : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => prefixes n ++ (prefixes n).map (List.cons (n + 1))

private theorem primrec_prefixes : Primrec prefixes := by
  have hmap : Primrec (fun x : ℕ × List (List ℕ) => x.2.map (List.cons (x.1 + 1))) :=
    list_map snd (list_cons.comp (Primrec.succ.comp (fst.comp fst)) snd).to₂
  refine (nat_rec₁ [[]] (list_append.comp snd hmap).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [prefixes, ih]

private theorem prefix_sound (k : ℕ) : ∀ t ∈ prefixes k,
    t.toFinset ⊆ Finset.range (k + 1) ∧ 0 ∉ t.toFinset := by
  induction k with
  | zero =>
    intro t ht
    simp [prefixes] at ht
    simp [ht]
  | succ k ih =>
    intro t ht
    rw [prefixes, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t, ht, rfl⟩
    · obtain ⟨hs, h0⟩ := ih t ht
      exact ⟨hs.trans (Finset.range_mono (by omega)), h0⟩
    · obtain ⟨hs, h0⟩ := ih t ht
      rw [List.toFinset_cons]
      exact ⟨Finset.insert_subset (Finset.mem_range.mpr (by omega))
        (hs.trans (Finset.range_mono (by omega))), by simp [h0]⟩

private theorem prefix_complete (k : ℕ) : ∀ t : Finset ℕ,
    t ⊆ Finset.range (k + 1) → 0 ∉ t →
    ∃ l ∈ prefixes k, l.toFinset = t := by
  induction k with
  | zero =>
    intro t ht h0
    refine ⟨[], by simp [prefixes], ?_⟩
    suffices t = ∅ by simp [this]
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    have h := Finset.mem_range.mp (ht hi)
    exact h0 ((show i = 0 by omega) ▸ hi)
  | succ k ih =>
    intro t ht h0
    have hsub : t.erase (k + 1) ⊆ Finset.range (k + 1) := by
      intro i hi
      obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
      have hbound := Finset.mem_range.mp (ht him)
      exact Finset.mem_range.mpr (by omega)
    have hzero : 0 ∉ t.erase (k + 1) := fun h => h0 (Finset.mem_of_mem_erase h)
    obtain ⟨l, hl, hlt⟩ := ih _ hsub hzero
    by_cases hk : k + 1 ∈ t
    · refine ⟨(k + 1) :: l, ?_, ?_⟩
      · rw [prefixes, List.mem_append, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩
      · rw [List.toFinset_cons, hlt, Finset.insert_erase hk]
    · refine ⟨l, ?_, hlt.trans (Finset.erase_eq_of_notMem hk)⟩
      rw [prefixes, List.mem_append]
      exact Or.inl hl

private theorem prefix_nodup (k : ℕ) : ∀ t ∈ prefixes k, t.Nodup := by
  induction k with
  | zero =>
    intro t ht
    simp [prefixes] at ht
    simp [ht]
  | succ k ih =>
    intro t ht
    rw [prefixes, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t, ht, rfl⟩
    · exact ih t ht
    · refine List.nodup_cons.mpr ⟨?_, ih t ht⟩
      intro hmem
      have h := (prefix_sound k t ht).1 (List.mem_toFinset.mpr hmem)
      simpa using h


private theorem re_prefix_failure (h : H3) :
    REPred (fun a : List ℤ => ∃ k, ∀ t ∈ prefixes k, violates a k t) := by
  have hlist := re_all_list h
  unfold REPred at hlist
  apply re_exists_nat (p := fun x : List ℤ × ℕ => ∀ t ∈ prefixes x.2, violates x.1 x.2 t)
  exact (hlist.comp (Computable.id.pair (primrec_prefixes.to_comp.comp Computable.snd))).dom_re.of_eq
    (fun x => assert_dom _)

private theorem encode_ofNat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

private theorem encode_negSucc (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

private theorem ppred_neg : PrimrecPred (fun i : ℤ => i < 0) := by
  refine (Primrec.eq.comp (nat_mod.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 1)).of_eq ?_
  intro i
  cases i with
  | ofNat n => rw [encode_ofNat]; change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0; omega
  | negSucc n => rw [encode_negSucc]; omega

private theorem primrec_eligible : PrimrecPred eligible := by
  open OMA.R_mo_50022_R1_H2_R1 in
  have hsum := primrec_list_sum primrec_int_add
  have hzero : PrimrecPred (fun a : List ℤ => a.sum ≠ 0) :=
    (Primrec.eq.comp hsum (Primrec.const 0)).not
  have hlead : Primrec lead := by
    exact list_foldr Primrec.id (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (snd.comp snd) (Primrec.const 0))
        (fst.comp snd) (snd.comp snd)).to₂
  have hmul := primrec_int_mul.comp hsum hlead
  have hs : PrimrecPred (fun a : List ℤ => ¬ a.sum * lead a < 0) :=
    (ppred_neg.comp hmul).not
  exact primrec_unit.and (hzero.and hs)

-- RADIAL LEMMAS
private def degreeList (a : List ℤ) : ℕ :=
  Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length

private theorem degreeList_eq (a : List ℤ) :
    degreeList a = (polynomialOfCoefficients a).natDegree := by
  open OMA.R_mo_50022_R1_H2_R1 in
  let p := polynomialOfCoefficients a
  have hd : p.natDegree ≤ a.length := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_list, List.getD_eq_default _ _ hi.le]
  unfold degreeList
  apply le_antisymm
  · by_contra! h
    have hne := Nat.findGreatest_of_ne_zero (P := fun i => a.getD i 0 ≠ 0) rfl (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt h))
    exact hne (by rw [← coeff_list]; exact coeff_eq_zero_of_natDegree_lt h)
  · by_cases hp : p = 0
    · change p.natDegree ≤ _
      rw [hp, natDegree_zero]
      exact Nat.zero_le _
    · apply Nat.le_findGreatest hd
      rw [← coeff_list, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp

private def reverseList (a : List ℤ) : List ℤ :=
  (List.range (degreeList a + 1)).map (fun i => a.getD (degreeList a - i) 0)

private theorem primrec_reverseList : Primrec reverseList := by
  have hcoeff := list_getD (0 : ℤ)
  have hp : PrimrecRel (fun (a : List ℤ) (i : ℕ) => a.getD i 0 ≠ 0) :=
    (Primrec.eq.comp hcoeff (Primrec.const 0)).not
  have hd : Primrec degreeList := nat_findGreatest list_length hp
  exact list_map (list_range.comp (Primrec.succ.comp hd))
    (hcoeff.comp fst (nat_sub.comp (hd.comp fst) snd)).to₂

private theorem reverseList_polynomial (a : List ℤ) :
    polynomialOfCoefficients (reverseList a) = (polynomialOfCoefficients a).reverse := by
  open OMA.R_mo_50022_R1_H2_R1 in
  ext i
  rw [coeff_list, coeff_reverse]
  by_cases h : i ≤ (polynomialOfCoefficients a).natDegree
  · rw [revAt_le h, coeff_list, reverseList, degreeList_eq]
    simp [List.getD_eq_getElem, Nat.lt_succ_of_le h]
  · have hi := Nat.lt_of_not_ge h
    rw [reverseList, degreeList_eq, List.getD_eq_default _ _ (by simpa using Nat.succ_le_of_lt hi)]
    rw [← coeff_reverse]
    exact (coeff_eq_zero_of_natDegree_lt
      ((reverse_natDegree_le (polynomialOfCoefficients a)).trans_lt hi)).symm

private theorem no_norm_half_of_integral {z : ℂ} (hz : IsIntegral ℤ z) : ‖z‖ ≠ 1 / 2 := by
  intro he
  have hconj : IsIntegral ℤ (star z) :=
    IsIntegral.map (Complex.conjAe.restrictScalars ℤ) hz
  have hm := hz.mul hconj
  have hnorm : z * star z = algebraMap ℚ ℂ (1 / 4) := by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  rw [hnorm] at hm
  have hrat : IsIntegral ℤ (1 / 4 : ℚ) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hm
  obtain ⟨i, hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  change (i : ℚ) = 1 / 4 at hi
  have hh : (i : ℚ) * 4 = 1 := by linarith
  have : i * 4 = 1 := by exact_mod_cast hh
  omega

private theorem integral_of_root {p : Polynomial ℤ} {z : ℂ}
    (h : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : IsIntegral ℤ z := by
  rcases h with h | h
  · exact ⟨p, h, hz⟩
  · exact ⟨-p, by simp [Monic, h], by simp [hz]⟩

private theorem small_iff_empty_violation (a : List ℤ) :
    (∃ z : ℂ, czero a z ∧ ‖z‖ < 1 / 2) ↔ violates a 0 [] := by
  unfold violates
  constructor
  · rintro ⟨z, hz, hn⟩
    refine ⟨z, hz, by linarith, ?_⟩
    simp
    linarith
  · rintro ⟨z, hz, _, hn⟩
    refine ⟨z, hz, ?_⟩
    simp at hn
    linarith

private theorem radial_iff (a : List ℤ) (ha : eligible a) :
    radialFailure a ↔ violates a 0 [] ∨ violates (reverseList a) 0 [] := by
  let p := polynomialOfCoefficients a
  have hf : p.coeff 0 = 1 ∨ p.coeff 0 = -1 := by
    rw [OMA.R_mo_50022_R1_H2_R1.coeff_list]
    exact ha.1.1
  have hl : p.leadingCoeff = 1 ∨ p.leadingCoeff = -1 := by
    rw [OMA.R_mo_50022_R1_H2_R1.leading_coeff_list]
    exact ha.1.2
  have hnon : p.coeff 0 ≠ 0 := by rcases hf with h | h <;> rw [h] <;> norm_num
  have hlr : p.reverse.leadingCoeff = 1 ∨ p.reverse.leadingCoeff = -1 := by
    rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hnon]
  have hinv (z : ℂ) (hz : z ≠ 0) :
      czero (reverseList a) z⁻¹ ↔ czero a z := by
    unfold czero
    rw [reverseList_polynomial]
    letI := invertibleOfNonzero hz
    simpa only [invOf_eq_inv] using eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z p
  have hzero : ¬ czero (reverseList a) 0 := by
    unfold czero
    rw [reverseList_polynomial, eval₂_at_zero, coeff_zero_reverse]
    rcases hl with h | h <;> rw [h] <;> norm_num
  rw [← small_iff_empty_violation, ← small_iff_empty_violation]
  constructor
  · rintro ⟨z, hz, hr | hr⟩
    · exact Or.inl ⟨z, hz, lt_of_le_of_ne hr
        (no_norm_half_of_integral (integral_of_root hl hz))⟩
    · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hr
      have ht := (hinv z hz0).mpr hz
      have hi : IsIntegral ℤ z⁻¹ := by
        apply integral_of_root hlr
        simpa only [czero, reverseList_polynomial] using ht
      refine Or.inr ⟨z⁻¹, ht, lt_of_le_of_ne ?_ (no_norm_half_of_integral hi)⟩
      rw [norm_inv, ← one_div]
      apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).2
      linarith
  · rintro (⟨z, hz, hr⟩ | ⟨z, hz, hr⟩)
    · exact ⟨z, hz, Or.inl hr.le⟩
    · have hz0 : z ≠ 0 := fun h => hzero (h ▸ hz)
      have he := (hinv z⁻¹ (inv_ne_zero hz0)).mp (by simpa using hz)
      refine ⟨z⁻¹, he, Or.inr ?_⟩
      rw [norm_inv, ← one_div]
      apply (le_div_iff₀ (norm_pos_iff.mpr hz0)).2
      linarith

private theorem re_small_root (h : REPred (fun x : (List ℤ × ℕ) × List ℕ =>
    violates x.1.1 x.1.2 x.2)) :
    REPred (fun a : List ℤ => violates a 0 []) := by
  unfold REPred at h
  exact (h.comp ((Computable.id.pair (Computable.const (0 : ℕ))).pair
    (Computable.const ([] : List ℕ)))).dom_re.of_eq (fun _ => assert_dom _)

private theorem re_eligible_radial (h : REPred (fun x : (List ℤ × ℕ) × List ℕ =>
    violates x.1.1 x.1.2 x.2)) :
    REPred (fun a : List ℤ => eligible a ∧ radialFailure a) := by
  have hp := re_small_root h
  have hr : REPred (fun a : List ℤ => violates (reverseList a) 0 []) := by
    unfold REPred at hp
    exact (hp.comp primrec_reverseList.to_comp).dom_re.of_eq (fun _ => assert_dom _)
  exact (re_and primrec_eligible.computablePred.to_re (re_or hp hr)).of_eq
    fun a => and_congr_right (fun ha => (radial_iff a ha).symm)

end
theorem main : H1 → H2 → H3 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro hunit hpos hprefix
  have hr := re_eligible_radial hprefix
  have hrest := re_and primrec_eligible.computablePred.to_re
    (re_or hpos (re_prefix_failure hprefix))
  have h : REPred (fun a : List ℤ => eligible a ∧ hasBoundedUnitRoot a ∧
      (radialFailure a ∨ positiveFailure a ∨
        ∃ k, ∀ t ∈ prefixes k, violates a k t)) :=
    (re_and hunit (re_or hr hrest)).of_eq fun _ => by tauto
  refine h.of_eq fun a => ?_
  change (eligible a ∧ hasBoundedUnitRoot a ∧
      (radialFailure a ∨ positiveFailure a ∨
        ∃ k, ∀ t ∈ prefixes k, violates a k t)) ↔
    eligible a ∧ hasBoundedUnitRoot a ∧
      ¬ ((∀ z : ℂ, czero a z → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
        (∀ r : ℝ, 0 < r → rzero a r → r ≤ 1 ∧
          ∀ z : ℂ, czero a z → r ≤ ‖z‖) ∧
        ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
          ∀ z : ℂ, czero a z → ‖z‖ < 1 →
            ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1))
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  classical
  rw [not_and_or, not_and_or]
  apply or_congr ?_ (or_congr ?_ ?_)
  · unfold radialFailure
    push +distrib Not
    rfl
  · unfold positiveFailure
    push +distrib Not
    rfl
  · push Not
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, fun t hs hz => ?_⟩
      obtain ⟨l, hl, rfl⟩ := prefix_complete k t hs hz
      simpa only [violates, List.sum_toFinset _ (prefix_nodup k l hl)] using hk l hl
    · rintro ⟨k, hk⟩
      refine ⟨k, fun t ht => ?_⟩
      simpa only [violates, List.sum_toFinset _ (prefix_nodup k t ht)] using
        hk t.toFinset (prefix_sound k t ht).1 (prefix_sound k t ht).2

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Primrec Encodable

namespace OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

private noncomputable abbrev P := polynomialOfCoefficients

-- Multiplication by z modulo z² - t*z + 1 in the basis 1, z.
private def advance {R : Type} [Ring R] (t : R) (v : R × R) : R × R :=
  (-v.2, v.1 + t * v.2)

private def remList {R : Type} [Ring R] (c : ℤ → R) (t : R) (a : List ℤ) : R × R :=
  a.foldr (fun k v => let w := advance t v; (c k + w.1, w.2)) (0, 0)

private def remPow {R : Type} [Ring R] (t : R) (n : ℕ) : R × R :=
  Nat.rec (1, 0) (fun _ v => advance t v) n

private def periodic {R : Type} [Ring R] (t : R) (n : ℕ) : R :=
  let v := remPow t n
  (v.1 - 1) * (v.1 - 1) + v.2 * v.2

private theorem map_remList {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (c : ℤ → R) (t : R) (a : List ℤ) :
    (f (remList c t a).1, f (remList c t a).2) = remList (f ∘ c) (f t) a := by
  induction a with
  | nil => simp [remList]
  | cons k a ih =>
    simp only [remList, List.foldr_cons, advance, map_add, map_neg, map_mul, Function.comp_apply]
    have h₁ := congrArg Prod.fst ih
    have h₂ := congrArg Prod.snd ih
    simp only [remList, advance, Function.comp_apply] at h₁ h₂
    rw [h₁, h₂]

private theorem map_remPow {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (t : R) (n : ℕ) :
    (f (remPow t n).1, f (remPow t n).2) = remPow (f t) n := by
  induction n with
  | zero => simp [remPow]
  | succ n ih =>
    change (f (advance t (remPow t n)).1, f (advance t (remPow t n)).2) =
      advance (f t) (remPow (f t) n)
    rw [← ih]
    simp [advance]

private theorem map_periodic {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (t : R) (n : ℕ) : f (periodic t n) = periodic (f t) n := by
  have h₁ := congrArg Prod.fst (map_remPow f t n)
  have h₂ := congrArg Prod.snd (map_remPow f t n)
  dsimp only at h₁ h₂
  simp only [periodic, map_add, map_mul, map_sub, map_one, h₁, h₂]

private theorem list_spec {z : ℂ} {t : ℝ} (hz : z * z = (t : ℂ) * z - 1)
    (a : List ℤ) :
    (P a).eval₂ (Int.castRingHom ℂ) z =
      ((remList (Int.castRingHom ℝ) t a).1 : ℂ) +
        ((remList (Int.castRingHom ℝ) t a).2 : ℂ) * z := by
  induction a with
  | nil => simp [P, polynomialOfCoefficients, remList]
  | cons k a ih =>
    change (C k + X * P a).eval₂ _ z = _
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, ih]
    let v := remList (Int.castRingHom ℝ) t a
    change (k : ℂ) + z * ((v.1 : ℂ) + (v.2 : ℂ) * z) =
      (((k : ℝ) + -v.2 : ℝ) : ℂ) + ((v.1 + t * v.2 : ℝ) : ℂ) * z
    simp only [Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_intCast]
    linear_combination (v.2 : ℂ) * hz

private theorem pow_spec {z : ℂ} {t : ℝ} (hz : z * z = (t : ℂ) * z - 1) (n : ℕ) :
    z ^ n = ((remPow t n).1 : ℂ) + ((remPow t n).2 : ℂ) * z := by
  induction n with
  | zero => simp [remPow]
  | succ n ih =>
    rw [pow_succ, ih]
    change _ = ((advance t (remPow t n)).1 : ℂ) + ((advance t (remPow t n)).2 : ℂ) * z
    simp only [advance, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination ((remPow t n).2 : ℂ) * hz

private theorem affine_eq {z : ℂ} (hi : z.im ≠ 0) (u v : ℝ) :
    (u : ℂ) + (v : ℂ) * z = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.zero_im] at h'
    have hv := (mul_eq_zero.mp h').resolve_right hi
    exact ⟨by simpa [hv] using h, hv⟩
  · rintro ⟨rfl, rfl⟩
    simp

private theorem pow_iff {z : ℂ} {t : ℝ} (hi : z.im ≠ 0)
    (hz : z * z = (t : ℂ) * z - 1) (n : ℕ) :
    z ^ n = 1 ↔ periodic t n = 0 := by
  rw [pow_spec hz]
  have he : (((remPow t n).1 : ℂ) + ((remPow t n).2 : ℂ) * z = 1) ↔
      (((remPow t n).1 - 1 : ℝ) : ℂ) + ((remPow t n).2 : ℂ) * z = 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_add_eq_add_sub, sub_eq_zero]
  rw [he, affine_eq hi]
  dsimp [periodic]
  constructor
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]
  · intro h
    have h₁ : ((remPow t n).1 - 1) * ((remPow t n).1 - 1) = 0 := by
      nlinarith [sq_nonneg ((remPow t n).1 - 1), sq_nonneg (remPow t n).2]
    have h₂ : (remPow t n).2 * (remPow t n).2 = 0 := by
      nlinarith [sq_nonneg ((remPow t n).1 - 1), sq_nonneg (remPow t n).2]
    exact ⟨(mul_eq_zero.mp h₁).elim id id, (mul_eq_zero.mp h₂).elim id id⟩

private theorem unit_trace {z : ℂ} (hn : ‖z‖ = 1) (hi : z.im ≠ 0) :
    -(2 : ℝ) < 2 * z.re ∧ 2 * z.re < 2 ∧
      z * z = ((2 * z.re : ℝ) : ℂ) * z - 1 := by
  have hs := Complex.sq_norm z
  rw [hn, Complex.normSq_apply] at hs
  have hp : 0 < z.im * z.im := mul_self_pos.mpr hi
  have hr : z.re * z.re < 1 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg (z.re + 1)], by nlinarith [sq_nonneg (z.re - 1)], ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re]
    nlinarith
  · simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.one_im, sub_zero]
    ring

private theorem exists_unit_trace {t : ℝ} (hl : -2 < t) (hu : t < 2) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z.im ≠ 0 ∧ z * z = (t : ℂ) * z - 1 := by
  have hpos : 0 < 1 - (t / 2) ^ 2 := by nlinarith [mul_pos (by linarith : 0 < t + 2) (by linarith : 0 < 2 - t)]
  let z : ℂ := ⟨t / 2, Real.sqrt (1 - (t / 2) ^ 2)⟩
  have hsq := Real.sq_sqrt hpos.le
  have hi : z.im ≠ 0 := (Real.sqrt_pos_of_pos hpos).ne'
  have hn : ‖z‖ = 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    change ‖z‖ ^ 2 = (t / 2) * (t / 2) +
      Real.sqrt (1 - (t / 2) ^ 2) * Real.sqrt (1 - (t / 2) ^ 2) at h
    nlinarith [norm_nonneg z]
  obtain ⟨_, _, hz⟩ := unit_trace hn hi
  have ht : 2 * z.re = t := by change 2 * (t / 2) = t; ring
  exact ⟨z, hn, hi, by simpa only [ht] using hz⟩

private noncomputable def period (a : List ℤ) : ℕ := (2 * (P a).natDegree + 1).factorial

private def traceRoot (a : List ℤ) : Prop :=
  ∃ t : ℝ, -2 < t ∧ t < 2 ∧ remList (Int.castRingHom ℝ) t a = (0, 0) ∧
    periodic t (period a) ≠ 0

private theorem trace_iff (a : List ℤ) : traceRoot a ↔
    ∃ z : ℂ, ‖z‖ = 1 ∧ (P a).eval₂ (Int.castRingHom ℂ) z = 0 ∧
      z ^ period a ≠ 1 := by
  constructor
  · rintro ⟨t, hl, hu, hroot, hn⟩
    obtain ⟨z, hz, hi, ht⟩ := exists_unit_trace hl hu
    exact ⟨z, hz, by rw [list_spec ht, hroot]; simp, (pow_iff hi ht _).not.mpr hn⟩
  · rintro ⟨z, hz, hp, hn⟩
    by_cases hi : z.im = 0
    · have hnorm := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hi, zero_mul, add_zero] at hnorm
      have hre : z.re = 1 ∨ z.re = -1 := by
        apply eq_or_eq_neg_of_sq_eq_sq z.re 1
        nlinarith
      rcases hre with h | h
      · have he : z = 1 := Complex.ext h hi
        simp [he] at hn
      · have he : z = -1 := Complex.ext h (by simpa using hi)
        by_cases hd : (P a).natDegree = 0
        · rw [eq_C_of_natDegree_eq_zero hd, he, eval₂_C] at hp
          change ((P a).coeff 0 : ℂ) = 0 at hp
          have hc : (P a).coeff 0 = 0 := by exact_mod_cast hp
          refine ⟨0, by norm_num, by norm_num, ?_, ?_⟩
          · have hP : P a = 0 := (eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, C_0])
            apply Prod.ext
            all_goals
              have hp' := list_spec (z := Complex.I) (t := 0) (by simp [Complex.I_mul_I]) a
              simp only [hP, eval₂_zero] at hp'
              have hz' := (affine_eq (z := Complex.I) (by simp) _ _).mp hp'.symm
            · exact hz'.1
            · exact hz'.2
          · intro hper
            have hI := (pow_iff (z := Complex.I) (t := 0)
              (by simp) (by simp [Complex.I_mul_I]) (period a)).2 hper
            have hI' : Complex.I = 1 := by simpa [period, hd] using hI
            have him := congrArg Complex.im hI'
            simp at him
        · have hdv : 2 ∣ period a := Nat.dvd_factorial (by decide +kernel) (by omega)
          obtain ⟨k, hk⟩ := hdv
          rw [he, hk, pow_mul] at hn
          norm_num at hn
    · obtain ⟨hl, hu, ht⟩ := unit_trace hz hi
      refine ⟨2 * z.re, hl, hu, ?_, (pow_iff hi ht _).not.mp hn⟩
      rw [list_spec ht, affine_eq hi] at hp
      exact Prod.ext hp.1 hp.2


private abbrev ZQ := algebraMap ℤ ℚ
private abbrev ZR := algebraMap ℤ ℝ

private theorem clear (p : Polynomial ℚ) :
    ∃ (q : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧ q.map ZQ = C (d : ℚ) * p := by
  obtain ⟨d, hd, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, d,
    mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  exact h

private theorem eval_map_rat (p : Polynomial ℤ) (t : ℝ) :
    aeval t (p.map ZQ) = aeval t p := by
  rw [aeval_def, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ]

private theorem scale_div {p g : Polynomial ℤ} (h : g.map ZQ ∣ p.map ZQ) :
    ∃ (q : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧ C d * p = g * q := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨q, d, hd, hq⟩ := clear w
  refine ⟨q, d, hd, (map_injective ZQ (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))) ?_⟩
  simp only [Polynomial.map_mul, map_C, hq, hw]
  change C (d : ℚ) * (g.map ZQ * w) = g.map ZQ * (C (d : ℚ) * w)
  ring

private theorem scale_bezout {g e : Polynomial ℤ} (h : IsCoprime (g.map ZQ) (e.map ZQ)) :
    ∃ (u v : Polynomial ℤ) (d : ℤ), d ≠ 0 ∧ u * g + v * e = C d := by
  obtain ⟨u', v', h⟩ := h
  obtain ⟨u, d, hd, hu⟩ := clear u'
  obtain ⟨v, f, hf, hv⟩ := clear v'
  refine ⟨C f * u, C d * v, d * f, mul_ne_zero hd hf,
    (map_injective ZQ (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ)))) ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hu, hv, map_mul]
  change C (f : ℚ) * (C (d : ℚ) * u') * g.map ZQ +
    C (d : ℚ) * (C (f : ℚ) * v') * e.map ZQ = C (d : ℚ) * C (f : ℚ)
  linear_combination C (d : ℚ) * C (f : ℚ) * h

private theorem eval_rat_real (p : Polynomial ℤ) (s : ℚ) :
    ((p.eval₂ ZQ s : ℚ) : ℝ) = (p.map ZR).eval (s : ℝ) := by
  change algebraMap ℚ ℝ (p.eval₂ ZQ s) = _
  rw [hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ℚ ℝ, eval₂_eq_eval_map]
  rfl

private theorem rat_signs {p : Polynomial ℤ} {t : ℝ}
    (hl : -2 < t) (hu : t < 2) (ht : aeval t p = 0)
    (hd : aeval t p.derivative ≠ 0) :
    ∃ l r : ℚ, -2 < l ∧ l < r ∧ r < 2 ∧ p.eval₂ ZQ l * p.eval₂ ZQ r < 0 := by
  let f := p.map ZR
  have hz : f.eval t = 0 := by simpa only [f, aeval_def, eval₂_eq_eval_map] using ht
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hz
  have hd' : f.derivative.eval t ≠ 0 := by
    simpa only [f, derivative_map, aeval_def, eval₂_eq_eval_map] using hd
  have hq0 : q.eval t ≠ 0 := by
    rw [hq, derivative_mul] at hd'
    simpa using hd'
  have hev : ∀ᶠ x in nhds t, 0 < q.eval x * q.eval t := by
    apply ((q.continuous.mul continuous_const).continuousAt.eventually
      (p := fun w : ℝ => 0 < w))
    exact eventually_gt_nhds (mul_self_pos.mpr hq0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨l, hll, hlt⟩ := exists_rat_btwn
    (show max (-2 : ℝ) (t - δ) < t by exact max_lt hl (by linarith))
  obtain ⟨r, htr, hrr⟩ := exists_rat_btwn
    (show t < min (2 : ℝ) (t + δ) by exact lt_min hu (by linarith))
  have hleft := hball (show dist (l : ℝ) t < δ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [lt_of_le_of_lt (le_max_right (-2) _) hll], by linarith⟩)
  have hright := hball (show dist (r : ℝ) t < δ by
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [hrr.trans_le (min_le_right 2 _)]⟩)
  have hsign : 0 < q.eval (l : ℝ) * q.eval (r : ℝ) := by
    rcases mul_pos_iff.mp hleft with h | h
    · exact mul_pos h.1 ((mul_pos_iff.mp hright).resolve_right (fun hh => hh.2.not_gt h.2)).1
    · exact mul_pos_of_neg_of_neg h.1
        ((mul_pos_iff.mp hright).resolve_left (fun hh => hh.2.not_gt h.2)).1
  have hprod : f.eval (l : ℝ) * f.eval (r : ℝ) < 0 := by
    simp only [hq, eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr htr)) hsign
  refine ⟨l, r, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (le_max_left (-2 : ℝ) (t - δ)).trans_lt hll
  · exact_mod_cast hlt.trans htr
  · exact_mod_cast hrr.trans_le (min_le_left (2 : ℝ) (t + δ))
  · have hcast : ((p.eval₂ ZQ l : ℚ) : ℝ) * ((p.eval₂ ZQ r : ℚ) : ℝ) < 0 := by
      rw [eval_rat_real, eval_rat_real]
      exact hprod
    exact_mod_cast hcast

private def Certified (A B E : Polynomial ℤ) : Prop :=
  ∃ (g q₁ q₂ u v : Polynomial ℤ) (d₁ d₂ d₃ : ℤ) (l r : ℚ),
    d₁ ≠ 0 ∧ d₂ ≠ 0 ∧ d₃ ≠ 0 ∧
      C d₁ * A = g * q₁ ∧ C d₂ * B = g * q₂ ∧ u * g + v * E = C d₃ ∧
      -2 < l ∧ l < r ∧ r < 2 ∧ g.eval₂ ZQ l * g.eval₂ ZQ r < 0

private theorem certified_iff (A B E : Polynomial ℤ) : Certified A B E ↔
    ∃ t : ℝ, -2 < t ∧ t < 2 ∧ aeval t A = 0 ∧ aeval t B = 0 ∧ aeval t E ≠ 0 := by
  constructor
  · rintro ⟨g, q₁, q₂, u, v, d₁, d₂, d₃, l, r, hd₁, hd₂, hd₃, h₁, h₂, h₃, hl, hlr, hr, hs⟩
    let f := g.map ZR
    have hl' : (-2 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hr' : (r : ℝ) < (2 : ℝ) := by exact_mod_cast hr
    have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr.le
    have hs' : f.eval (l : ℝ) * f.eval (r : ℝ) < 0 := by
      change (g.map ZR).eval (l : ℝ) * (g.map ZR).eval (r : ℝ) < 0
      rw [← eval_rat_real, ← eval_rat_real]
      exact_mod_cast hs
    obtain ⟨t, ht, htz⟩ : ∃ t ∈ Set.Icc (l : ℝ) (r : ℝ), f.eval t = 0 := by
      rcases mul_neg_iff.mp hs' with h | h
      · exact intermediate_value_Icc' hlr' f.continuous.continuousOn ⟨h.2.le, h.1.le⟩
      · exact intermediate_value_Icc hlr' f.continuous.continuousOn ⟨h.1.le, h.2.le⟩
    have hg : aeval t g = 0 := by simpa only [aeval_def, eval₂_eq_eval_map, f] using htz
    have h₁' := congrArg (aeval t : Polynomial ℤ →ₐ[ℤ] ℝ) h₁
    have h₂' := congrArg (aeval t : Polynomial ℤ →ₐ[ℤ] ℝ) h₂
    have h₃' := congrArg (aeval t : Polynomial ℤ →ₐ[ℤ] ℝ) h₃
    simp only [map_add, map_mul, aeval_C, hg, zero_mul, mul_zero, zero_add] at h₁' h₂' h₃'
    refine ⟨t, hl'.trans_le ht.1, ht.2.trans_lt hr', ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp h₁').resolve_left (by change (d₁ : ℝ) ≠ 0; exact_mod_cast hd₁)
    · exact (mul_eq_zero.mp h₂').resolve_left (by change (d₂ : ℝ) ≠ 0; exact_mod_cast hd₂)
    · intro he
      rw [he, mul_zero] at h₃'
      change (0 : ℝ) = (d₃ : ℝ) at h₃'
      exact hd₃ (by exact_mod_cast h₃'.symm)
  · rintro ⟨t, hl, hu, hA, hB, hE⟩
    suffices key : ∀ s : ℝ, -2 < s → s < 2 → IsIntegral ℚ s →
        aeval s A = 0 → aeval s B = 0 → aeval s E ≠ 0 → Certified A B E by
      by_cases ha : A = 0
      · by_cases hb : B = 0
        · have hev : ∀ᶠ x in nhds t, aeval x E ≠ 0 := by
            have hcont : Continuous (fun x : ℝ => aeval x E) := by
              simpa only [aeval_def, eval₂_eq_eval_map] using (E.map ZR).continuous
            exact hcont.continuousAt.eventually (IsOpen.eventually_mem isOpen_ne hE)
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
          obtain ⟨s, hts, hs⟩ := exists_rat_btwn (lt_min hu (lt_add_of_pos_right t hδ))
          refine key s (hl.trans hts) (hs.trans_le (min_le_left _ _))
            (isIntegral_algebraMap (R := ℚ) (A := ℝ)) (by simp [ha]) (by simp [hb]) ?_
          apply hball
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
          linarith [hs.trans_le (min_le_right (2 : ℝ) (t + δ))]
        · exact key t hl hu
            (isAlgebraic_iff_isIntegral.mp ⟨B.map ZQ, (Polynomial.map_ne_zero_iff Int.cast_injective).2 hb, (eval_map_rat B t).trans hB⟩) hA hB hE
      · exact key t hl hu
          (isAlgebraic_iff_isIntegral.mp ⟨A.map ZQ, (Polynomial.map_ne_zero_iff Int.cast_injective).2 ha, (eval_map_rat A t).trans hA⟩) hA hB hE
    intro s hls hus hs hsA hsB hsE
    obtain ⟨g, d, hd, hg⟩ := clear (minpoly ℚ s)
    have hu : IsUnit (C (d : ℚ)) := isUnit_C.2 (isUnit_iff_ne_zero.mpr (by exact_mod_cast hd))
    have hgi : Irreducible (g.map ZQ) := by
      rw [hg, irreducible_isUnit_mul hu]
      exact minpoly.irreducible hs
    have hgz : aeval s g = 0 := by
      rw [← eval_map_rat, hg, map_mul, minpoly.aeval, mul_zero]
    have hgd : aeval s g.derivative ≠ 0 := by
      rw [← eval_map_rat, ← derivative_map]
      exact hgi.separable.aeval_derivative_ne_zero ((eval_map_rat g s).trans hgz)
    obtain ⟨l, r, hlr⟩ := rat_signs hls hus hgz hgd
    have hdvd (p : Polynomial ℤ) (hp : aeval s p = 0) : g.map ZQ ∣ p.map ZQ := by
      rw [hg]
      simpa only [one_mul] using
        mul_dvd_mul (hu.dvd : C (d : ℚ) ∣ 1) (minpoly.dvd ℚ s ((eval_map_rat p s).trans hp))
    obtain ⟨q₁, d₁, hd₁, h₁⟩ := scale_div (hdvd A hsA)
    obtain ⟨q₂, d₂, hd₂, h₂⟩ := scale_div (hdvd B hsB)
    have hc : IsCoprime (g.map ZQ) (E.map ZQ) := by
      refine (hgi.isCoprime_or_dvd _).resolve_right ?_
      rintro ⟨q, hq⟩
      apply hsE
      rw [← eval_map_rat, hq, map_mul, eval_map_rat, hgz, zero_mul]
    obtain ⟨u, v, d₃, hd₃, h₃⟩ := scale_bezout hc
    exact ⟨g, q₁, q₂, u, v, d₁, d₂, d₃, l, r, hd₁, hd₂, hd₃, h₁, h₂, h₃, hlr⟩

private def sizedEval (a : List ℤ) (x d : ℤ) : ℤ × ℤ :=
  a.foldr (fun c v => (c * (d * v.2) + x * v.1, d * v.2)) (0, 1)

private theorem sizedEval_spec (a : List ℤ) (x d : ℤ) (hd : d ≠ 0) :
    ((sizedEval a x d).1 : ℚ) = (d : ℚ) ^ a.length * (P a).eval₂ ZQ ((x : ℚ) / d) ∧
      ((sizedEval a x d).2 : ℚ) = (d : ℚ) ^ a.length := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  induction a with
  | nil => simp [sizedEval, P, polynomialOfCoefficients]
  | cons c a ih =>
    change ((c * (d * (sizedEval a x d).2) + x * (sizedEval a x d).1 : ℤ) : ℚ) =
        (d : ℚ) ^ (a.length + 1) * (C c + X * P a).eval₂ ZQ ((x : ℚ) / d) ∧
      ((d * (sizedEval a x d).2 : ℤ) : ℚ) = (d : ℚ) ^ (a.length + 1)
    simp only [Int.cast_add, Int.cast_mul, ih.1, ih.2, eval₂_add, eval₂_mul, eval₂_C,
      eval₂_X, pow_succ]
    constructor
    · change (c : ℚ) * ((d : ℚ) * (d : ℚ) ^ a.length) +
          (x : ℚ) * ((d : ℚ) ^ a.length * (P a).eval₂ ZQ ((x : ℚ) / d)) =
        (d : ℚ) ^ a.length * (d : ℚ) *
          ((c : ℚ) + ((x : ℚ) / d) * (P a).eval₂ ZQ ((x : ℚ) / d))
      field_simp
    · ring

private theorem eval_one_den (a : List ℤ) (x : ℤ) : (sizedEval a x 1).1 = (P a).eval x := by
  have h := (sizedEval_spec a x 1 (by decide)).1
  change ((sizedEval a x 1).1 : ℚ) = (1 : ℚ) ^ a.length * (P a).eval₂ ZQ (ZQ x / 1) at h
  rw [div_one, eval₂_at_apply, one_pow, one_mul] at h
  change ((sizedEval a x 1).1 : ℚ) = (Int.cast ((P a).eval x) : ℚ) at h
  exact_mod_cast h

private abbrev pols := List (List ℤ)
private abbrev Input := List ℤ × (pols × List ℤ)

private def gList (b : Input) := b.2.1.getD 0 []
private def qList (b : Input) := b.2.1.getD 1 []
private def rList (b : Input) := b.2.1.getD 2 []
private def uList (b : Input) := b.2.1.getD 3 []
private def vList (b : Input) := b.2.1.getD 4 []
private def val (b : Input) (i : ℕ) := b.2.2.getD i 0

private def periodList (a : List ℤ) : ℕ :=
  (2 * Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length + 1).factorial

private theorem periodList_eq (a : List ℤ) : periodList a = period a := by
  have hc := OMA.R_mo_50022_R1_H2_R1.coeff_list a
  have hd : (P a).natDegree ≤ a.length := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hc, List.getD_eq_default _ _ hi.le]
  suffices Nat.findGreatest (fun i => a.getD i 0 ≠ 0) a.length = (P a).natDegree by
    simp only [periodList, period, this]
  apply le_antisymm
  · by_contra! h
    have hn := Nat.findGreatest_of_ne_zero (P := fun i => a.getD i 0 ≠ 0) (n := a.length) rfl
      (Nat.ne_of_gt ((Nat.zero_le _).trans_lt h))
    exact hn (by rw [← hc]; exact coeff_eq_zero_of_natDegree_lt h)
  · by_cases hp : P a = 0
    · simp [hp]
    · apply Nat.le_findGreatest hd
      rw [← hc, ← leadingCoeff]
      exact leadingCoeff_ne_zero.mpr hp

private def count (b : Input) : ℕ :=
  b.1.length + 2 * periodList b.1 +
    (gList b).length + (qList b).length + (rList b).length +
    (uList b).length + (vList b).length + 1

private def identities (b : Input) (i : ℕ) : Prop :=
  let x : ℤ := i
  let a := remList id x b.1
  let g := (sizedEval (gList b) x 1).1
  val b 0 * a.1 = g * (sizedEval (qList b) x 1).1 ∧
  val b 1 * a.2 = g * (sizedEval (rList b) x 1).1 ∧
  (sizedEval (uList b) x 1).1 * g +
    (sizedEval (vList b) x 1).1 * periodic x (periodList b.1) = val b 2

private instance (b : Input) (i : ℕ) : Decidable (identities b i) := by
  unfold identities
  infer_instance

private def trial (b : Input) : Prop :=
  val b 0 ≠ 0 ∧ val b 1 ≠ 0 ∧ val b 2 ≠ 0 ∧
  0 < val b 4 ∧ 0 < val b 6 ∧
  -2 * val b 4 < val b 3 ∧ val b 3 * val b 6 < val b 5 * val b 4 ∧ val b 5 < 2 * val b 6 ∧
  (sizedEval (gList b) (val b 3) (val b 4)).1 *
    (sizedEval (gList b) (val b 5) (val b 6)).1 < 0 ∧
  ∀ i < count b, identities b i

private theorem degree_list_le (a : List ℤ) : (P a).natDegree ≤ a.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hk.le]

private theorem repr (p : Polynomial ℤ) : ∃ a : List ℤ, P a = p := by
  refine ⟨(List.range (p.natDegree + 1)).map p.coeff, ?_⟩
  ext i
  rw [OMA.R_mo_50022_R1_H2_R1.coeff_list]
  by_cases hi : i < p.natDegree + 1
  · simp [hi]
  · have hge : p.natDegree + 1 ≤ i := by omega
    rw [List.getD_eq_default _ _ (by simpa using hge)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private noncomputable abbrev tracePolys (a : List ℤ) := remList C (X : Polynomial ℤ) a
private noncomputable abbrev periodPoly (a : List ℤ) := periodic (X : Polynomial ℤ) (period a)

private theorem advance_deg {v : Polynomial ℤ × Polynomial ℤ} {n : ℕ}
    (h₁ : v.1.natDegree ≤ n) (h₂ : v.2.natDegree ≤ n) :
    (advance X v).1.natDegree ≤ n + 1 ∧ (advance X v).2.natDegree ≤ n + 1 := by
  constructor
  · simp only [advance, natDegree_neg]
    omega
  · apply natDegree_add_le_of_degree_le (h₁.trans (Nat.le_succ _))
    exact (natDegree_mul_le_of_le natDegree_X_le h₂).trans (by omega)

private theorem trace_deg (a : List ℤ) :
    (tracePolys a).1.natDegree ≤ a.length ∧ (tracePolys a).2.natDegree ≤ a.length := by
  induction a with
  | nil => simp [remList]
  | cons c a ih =>
    obtain ⟨h₁, h₂⟩ := advance_deg ih.1 ih.2
    change (C c + (advance X (tracePolys a)).1).natDegree ≤ a.length + 1 ∧
      (advance X (tracePolys a)).2.natDegree ≤ a.length + 1
    simpa only [natDegree_C_add] using And.intro h₁ h₂

private theorem power_deg (n : ℕ) :
    (remPow (X : Polynomial ℤ) n).1.natDegree ≤ n ∧
    (remPow (X : Polynomial ℤ) n).2.natDegree ≤ n := by
  induction n with
  | zero => simp [remPow]
  | succ n ih => exact advance_deg ih.1 ih.2

private theorem period_deg (a : List ℤ) : (periodPoly a).natDegree ≤ 2 * period a := by
  have h := power_deg (period a)
  apply natDegree_add_le_of_degree_le
  · have hd : ((remPow (X : Polynomial ℤ) (period a)).1 - 1).natDegree ≤ period a := by
      rw [← C_1, natDegree_sub_C]
      exact h.1
    exact (natDegree_mul_le_of_le hd hd).trans (by omega)
  · exact (natDegree_mul_le_of_le h.2 h.2).trans (by omega)

-- The sample count exceeds both degrees in each polynomial identity.
private theorem check_polys {p q : Polynomial ℤ} {n : ℕ}
    (hp : p.natDegree < n) (hq : q.natDegree < n) :
    (∀ i : ℕ, i < n → p.eval (i : ℤ) = q.eval (i : ℤ)) ↔ p = q := by
  constructor
  · intro h
    apply eq_of_natDegree_lt_card_of_eval_eq p q
      (ι := Fin n) (f := fun i => (i.val : ℤ))
    · intro i j he
      apply Fin.ext
      exact_mod_cast (show (i.val : ℤ) = (j.val : ℤ) from he)
    · exact fun i => h i i.isLt
    · simpa using max_lt hp hq
  · rintro rfl i _
    rfl

set_option maxHeartbeats 800000 in
private theorem identities_iff (b : Input) :
    (∀ i < count b, identities b i) ↔
    C (val b 0) * (tracePolys b.1).1 = P (gList b) * P (qList b) ∧
    C (val b 1) * (tracePolys b.1).2 = P (gList b) * P (rList b) ∧
    P (uList b) * P (gList b) + P (vList b) * periodPoly b.1 = C (val b 2) := by
  have hp := trace_deg b.1
  have hE := period_deg b.1
  have hg := degree_list_le (gList b)
  have hq := degree_list_le (qList b)
  have hr := degree_list_le (rList b)
  have hu := degree_list_le (uList b)
  have hv := degree_list_le (vList b)
  have hb (i : ℕ) : identities b i ↔
      (C (val b 0) * (tracePolys b.1).1).eval (i : ℤ) = (P (gList b) * P (qList b)).eval (i : ℤ) ∧
      (C (val b 1) * (tracePolys b.1).2).eval (i : ℤ) = (P (gList b) * P (rList b)).eval (i : ℤ) ∧
      (P (uList b) * P (gList b) + P (vList b) * periodPoly b.1).eval (i : ℤ) = (C (val b 2)).eval (i : ℤ) := by
    have h₁ := congrArg Prod.fst (map_remList (evalRingHom (i : ℤ)) C X b.1)
    have h₂ := congrArg Prod.snd (map_remList (evalRingHom (i : ℤ)) C X b.1)
    have h₃ := map_periodic (evalRingHom (i : ℤ)) X (period b.1)
    simp only [coe_evalRingHom, eval_X, eval_C, Function.comp_def] at h₁ h₂ h₃
    simp only [identities, eval_one_den, periodList_eq, eval_mul, eval_C, eval_add, h₁, h₂, h₃]
    rfl
  have ha : b.1.length < count b := by unfold count; omega
  have hb₁ : (gList b).length + (qList b).length < count b := by unfold count; omega
  have hb₂ : (gList b).length + (rList b).length < count b := by unfold count; omega
  have hb₃ : max ((uList b).length + (gList b).length)
      ((vList b).length + 2 * period b.1) < count b := by
    rw [max_lt_iff]
    simp only [count, periodList_eq]
    omega
  have hc : 0 < count b := by unfold count; omega
  have h₁ := check_polys
    ((natDegree_C_mul_le (val b 0) (tracePolys b.1).1).trans_lt (hp.1.trans_lt ha))
    ((natDegree_mul_le_of_le hg hq).trans_lt hb₁)
  have h₂ := check_polys
    ((natDegree_C_mul_le (val b 1) (tracePolys b.1).2).trans_lt (hp.2.trans_lt ha))
    ((natDegree_mul_le_of_le hg hr).trans_lt hb₂)
  have h₃ := check_polys (q := C (val b 2))
    ((natDegree_add_le _ _).trans_lt ((max_le_max (natDegree_mul_le_of_le hu hg)
      (natDegree_mul_le_of_le hv hE)).trans_lt hb₃))
    (by simpa using hc)
  simp only [hb, forall_and, h₁, h₂, h₃]

private theorem trial_iff (a : List ℤ) :
    (∃ w : pols × List ℤ, trial (a, w)) ↔
      Certified (tracePolys a).1 (tracePolys a).2 (periodPoly a) := by
  have signs (g : List ℤ) (ln ld rn rd : ℤ) (hl : 0 < ld) (hr : 0 < rd) :
      (-2 * ld < ln ∧ ln * rd < rn * ld ∧ rn < 2 * rd ∧
        (sizedEval g ln ld).1 * (sizedEval g rn rd).1 < 0) ↔
      (-(2 : ℚ) < (ln : ℚ) / ld ∧ (ln : ℚ) / ld < (rn : ℚ) / rd ∧ (rn : ℚ) / rd < 2 ∧
        (P g).eval₂ ZQ ((ln : ℚ) / ld) * (P g).eval₂ ZQ ((rn : ℚ) / rd) < 0) := by
    have hl' : (0 : ℚ) < ld := by exact_mod_cast hl
    have hr' : (0 : ℚ) < rd := by exact_mod_cast hr
    rw [lt_div_iff₀ hl', div_lt_div_iff₀ hl' hr', div_lt_iff₀ hr']
    apply and_congr (by exact_mod_cast Iff.rfl)
    apply and_congr (by exact_mod_cast Iff.rfl)
    apply and_congr (by exact_mod_cast Iff.rfl)
    have hcast : ((sizedEval g ln ld).1 * (sizedEval g rn rd).1 < 0) ↔
        (((sizedEval g ln ld).1 : ℚ) * ((sizedEval g rn rd).1 : ℚ) < 0) := by
      exact_mod_cast Iff.rfl
    rw [hcast, (sizedEval_spec g ln ld hl.ne').1, (sizedEval_spec g rn rd hr.ne').1,
      mul_mul_mul_comm, ← neg_pos, ← mul_neg,
      mul_pos_iff_of_pos_left (mul_pos (pow_pos hl' _) (pow_pos hr' _)), neg_pos]
  constructor
  · rintro ⟨w, h⟩
    let b : Input := (a, w)
    rcases (show trial b from h) with ⟨hd, he, hf, hl, hr, h₁, h₂, h₃, h₄, hid⟩
    obtain ⟨id₁, id₂, id₃⟩ := (identities_iff b).mp hid
    exact ⟨P (gList b), P (qList b), P (rList b), P (uList b), P (vList b),
      val b 0, val b 1, val b 2, (val b 3 : ℚ) / val b 4, (val b 5 : ℚ) / val b 6,
      hd, he, hf, id₁, id₂, id₃,
      (signs _ _ _ _ _ hl hr).mp ⟨h₁, h₂, h₃, h₄⟩⟩
  · rintro ⟨g, q, r, u, v, d, e, f, l, s, hd, he, hf, h₁, h₂, h₃, hs⟩
    obtain ⟨lg, rfl⟩ := repr g
    obtain ⟨lq, rfl⟩ := repr q
    obtain ⟨lr, rfl⟩ := repr r
    obtain ⟨lu, rfl⟩ := repr u
    obtain ⟨lv, rfl⟩ := repr v
    have hld : (0 : ℤ) < l.den := by exact_mod_cast l.den_pos
    have hsd : (0 : ℤ) < s.den := by exact_mod_cast s.den_pos
    obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := (signs lg l.num l.den s.num s.den hld hsd).mpr (by
      simpa only [Int.cast_natCast, Rat.num_div_den] using hs)
    refine ⟨([lg, lq, lr, lu, lv], [d, e, f, l.num, l.den, s.num, s.den]), ?_⟩
    refine ⟨hd, he, hf, hld, hsd, hs₁, hs₂, hs₃, hs₄, ?_⟩
    apply (identities_iff _).mpr
    exact ⟨h₁, h₂, h₃⟩

private theorem trace_cert (a : List ℤ) :
    Certified (tracePolys a).1 (tracePolys a).2 (periodPoly a) ↔ traceRoot a := by
  rw [certified_iff]
  have hc (t : ℝ) : (aeval t (tracePolys a).1, aeval t (tracePolys a).2) =
      remList (Int.castRingHom ℝ) t a := by
    let f : Polynomial ℤ →ₐ[ℤ] ℝ := aeval t
    have hX : f.toRingHom X = t := aeval_X t
    have hC (k : ℤ) : f.toRingHom (C k) = (k : ℝ) := aeval_C t k
    have h := map_remList f.toRingHom C X a
    simp only [Function.comp_def, hC, hX] at h
    exact h
  have hp (t : ℝ) : aeval t (periodPoly a) = periodic t (period a) := by
    let f : Polynomial ℤ →ₐ[ℤ] ℝ := aeval t
    have hX : f.toRingHom X = t := aeval_X t
    have h := map_periodic f.toRingHom X (period a)
    rw [hX] at h
    exact h
  simp only [traceRoot, ← hc, hp, Prod.mk.injEq, and_assoc]

open OMA.R_mo_50022_R1_H2_R1 (primrec_int_add primrec_int_mul)

private theorem zneg : Primrec (fun x : ℤ => -x) :=
  (primrec_int_mul.comp (Primrec.const (-1)) Primrec.id).of_eq fun x => neg_one_mul x

private theorem zsub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp fst (zneg.comp snd)).to₂.of_eq fun _ _ => (sub_eq_add_neg _ _).symm

private theorem zlt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  refine (Primrec.eq.comp (nat_mod.comp (Primrec.encode.comp zsub) (Primrec.const 2))
    (Primrec.const 1)).primrecRel.of_eq fun x y => ?_
  change encode (x - y) % 2 = 1 ↔ x < y
  rw [← sub_neg]
  cases x - y with
  | ofNat n =>
    change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0
    omega
  | negSucc n =>
    change (2 * n + 1) % 2 = 1 ↔ Int.negSucc n < 0
    omega

private theorem znat : Primrec (Int.ofNat : ℕ → ℤ) := by
  refine (nat_rec₁ (0 : ℤ)
    (primrec_int_add.comp snd (Primrec.const 1)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + (1 : ℤ)) ih

private theorem pfactorial : Primrec Nat.factorial := by
  refine (nat_rec₁ 1 (nat_mul.comp (Primrec.succ.comp fst) snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [Nat.factorial_succ] using congrArg (fun v => (n + 1) * v) ih

private theorem pperiod : Primrec periodList := by
  have hcoeff := list_getD (0 : ℤ)
  have hp : PrimrecRel (fun (a : List ℤ) (i : ℕ) => a.getD i 0 ≠ 0) :=
    (Primrec.eq.comp hcoeff (Primrec.const 0)).not
  have hd := nat_findGreatest list_length hp
  exact pfactorial.comp (Primrec.succ.comp (nat_mul.comp (Primrec.const 2) hd))

private theorem padvance : Primrec₂ (advance (R := ℤ)) :=
  ((zneg.comp (snd.comp snd)).pair
    (primrec_int_add.comp (fst.comp snd) (primrec_int_mul.comp fst (snd.comp snd)))).to₂

private theorem premList : Primrec₂ (fun (x : ℤ) (a : List ℤ) => remList id x a) := by
  let step (x : ℤ × List ℤ) (k : ℤ × (ℤ × ℤ)) :=
    let v := advance x.1 k.2
    (k.1 + v.1, v.2)
  have h : Primrec (fun x : (ℤ × List ℤ) × (ℤ × (ℤ × ℤ)) =>
      advance x.1.1 x.2.2) := padvance.comp (fst.comp fst) (snd.comp snd)
  have hs : Primrec₂ step :=
    ((primrec_int_add.comp (fst.comp snd) (fst.comp h)).pair (snd.comp h)).to₂
  exact (list_foldr snd (Primrec.const (0, 0)) hs).to₂

private theorem premPow : Primrec₂ (remPow (R := ℤ)) :=
  nat_rec (Primrec.const (1, 0)) (padvance.comp fst (snd.comp snd)).to₂

private theorem pperiodic : Primrec₂ (periodic (R := ℤ)) := by
  have h := premPow
  have h₁ := zsub.comp (fst.comp h) (Primrec.const 1)
  exact (primrec_int_add.comp (primrec_int_mul.comp h₁ h₁)
    (primrec_int_mul.comp (snd.comp h) (snd.comp h))).to₂

private theorem psizedEval : Primrec (fun x : List ℤ × (ℤ × ℤ) => sizedEval x.1 x.2.1 x.2.2) := by
  let step (x : List ℤ × (ℤ × ℤ)) (k : ℤ × (ℤ × ℤ)) :=
    let d := x.2.2 * k.2.2
    (k.1 * d + x.2.1 * k.2.1, d)
  have h : Primrec (fun x : (List ℤ × (ℤ × ℤ)) × (ℤ × (ℤ × ℤ)) =>
      x.1.2.2 * x.2.2.2) :=
    primrec_int_mul.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))
  have hs : Primrec₂ step :=
    ((primrec_int_add.comp (primrec_int_mul.comp (fst.comp snd) h)
      (primrec_int_mul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))).pair h).to₂
  exact list_foldr fst (Primrec.const (0, 1)) hs

private theorem pval (i : ℕ) : Primrec (fun b : Input => val b i) :=
  (list_getD 0).comp (snd.comp snd) (Primrec.const i)

private theorem plist (i : ℕ) : Primrec (fun b : Input => b.2.1.getD i ([] : List ℤ)) :=
  (list_getD []).comp (fst.comp snd) (Primrec.const i)

private theorem pcount : Primrec count := by
  unfold count gList qList rList uList vList
  apply Primrec.succ.comp
  repeat
    first
    | exact pperiod.comp fst
    | exact fst
    | exact plist _
    | exact Primrec.const _
    | apply nat_add.comp
    | apply nat_mul.comp
    | apply list_length.comp

private theorem pidentities : PrimrecRel identities := by
  let b : Input × ℕ → Input := Prod.fst
  have hx : Primrec (fun i : Input × ℕ => (i.2 : ℤ)) := znat.comp snd
  have hv (k : ℕ) : Primrec (fun i => val (b i) k) := (pval k).comp fst
  have heval (k : ℕ) : Primrec (fun i =>
      (sizedEval ((b i).2.1.getD k []) (i.2 : ℤ) 1).1) :=
    fst.comp (psizedEval.comp (((plist k).comp fst).pair (hx.pair (Primrec.const 1))))
  have ha := premList.comp hx (fst.comp (fst : Primrec b))
  have hp := pperiodic.comp hx (pperiod.comp (fst.comp (fst : Primrec b)))
  change PrimrecPred (fun i : Input × ℕ => identities i.1 i.2)
  unfold identities gList qList rList uList vList
  exact (Primrec.eq.comp (primrec_int_mul.comp (hv 0) (fst.comp ha))
      (primrec_int_mul.comp (heval 0) (heval 1))).and
    ((Primrec.eq.comp (primrec_int_mul.comp (hv 1) (snd.comp ha))
      (primrec_int_mul.comp (heval 0) (heval 2))).and
    (Primrec.eq.comp (primrec_int_add.comp (primrec_int_mul.comp (heval 3) (heval 0))
      (primrec_int_mul.comp (heval 4) hp)) (hv 2)))

private theorem pball {α : Type} [Primcodable α] {n : α → ℕ} (hn : Primrec n)
    {p : α → ℕ → Prop} [DecidableRel p] (hp : PrimrecRel p) :
    PrimrecPred (fun a => ∀ i < n a, p a i) := by
  let q (a : α) (i : ℕ) := i ≠ 0 ∧ ¬ p a i.pred
  have hq : PrimrecRel q :=
    (Primrec.eq.comp snd (Primrec.const 0)).not.and (hp.comp fst (Primrec.pred.comp snd)).not
  refine (Primrec.eq.comp (nat_findGreatest hn hq) (Primrec.const 0)).of_eq fun a => ?_
  constructor
  · intro h i hi
    by_contra! he
    have hh : i + 1 ≤ Nat.findGreatest (q a) (n a) :=
      Nat.le_findGreatest (by omega) ⟨by omega, by simpa using he⟩
    omega
  · intro h
    by_contra! he
    obtain ⟨hnz, hh⟩ := Nat.findGreatest_of_ne_zero (P := q a) rfl he
    apply hh
    exact h _ ((Nat.pred_lt he).trans_le (Nat.findGreatest_le (P := q a) (n a)))

private theorem ptrial : PrimrecPred trial := by
  have he (i j : ℕ) : Primrec (fun b : Input => (sizedEval (gList b) (val b i) (val b j)).1) :=
    fst.comp (psizedEval.comp ((plist 0).pair ((pval i).pair (pval j))))
  unfold trial
  repeat
    first
    | exact pval _
    | exact Primrec.const _
    | exact he _ _
    | exact pball pcount pidentities
    | apply PrimrecPred.and
    | apply PrimrecPred.not
    | apply Primrec.eq.comp
    | apply zlt.comp
    | apply primrec_int_mul.comp

private noncomputable instance trialDecidable (b : Input) : Decidable (trial b) := Classical.propDecidable _

private theorem searchTrial : REPred (fun a : List ℤ => ∃ w : pols × List ℤ, trial (a, w)) := by
  let test (a : List ℤ) (w : pols × List ℤ) : Option Unit :=
    if trial (a, w) then some () else none
  have ht : Primrec₂ test := by
    exact (Primrec.ite ptrial (Primrec.const (some ())) (Primrec.const none)).to₂
  let w := Denumerable.ofNat (pols × List ℤ)
  have hw : Computable₂ (fun a i => test a (w i)) :=
    ((ht.comp fst ((Primrec.ofNat _).comp snd)).to₂).to_comp
  have h := Partrec.rfindOpt hw
  refine h.dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i, v, hv⟩
    by_cases hw : trial (a, w i)
    · exact ⟨_, hw⟩
    · simp [test, hw] at hv
  · rintro ⟨v, hv⟩
    refine ⟨encode v, (), ?_⟩
    have he : w (encode v) = v := Denumerable.ofNat_encode v
    simp [he, test, hv]

private theorem rootRE : REPred (fun a : List ℤ =>
    ∃ z : ℂ, ‖z‖ = 1 ∧ (P a).eval₂ (Int.castRingHom ℂ) z = 0 ∧
      z ^ (2 * (P a).natDegree + 1).factorial ≠ 1) :=
  searchTrial.of_eq fun a => (trial_iff a).trans ((trace_cert a).trans (trace_iff a))

end OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

theorem result : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.rootRE

end Child0

namespace Child1

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.PositiveCertificate

private noncomputable def p (a : List ℤ) (w : ℂ) : ℂ :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) w

private theorem cont_p (a : List ℤ) : Continuous (p a) := by
  exact (polynomialOfCoefficients a).continuous_eval₂ (Int.castRingHom ℂ)

private theorem near_root (a : List ℤ) (w : ℂ) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1)
    (h : ‖p a w‖ < ε ^ a.length) : ∃ z : ℂ, p a z = 0 ∧ ‖w - z‖ < ε := by
  let g := polynomialOfCoefficients a
  let f := g.map (Int.castRingHom ℂ)
  have ev (z : ℂ) : f.eval z = p a z := eval_map _ _
  by_cases hf : f = 0
  · refine ⟨w, ?_, by simpa using he⟩
    rw [← ev, hf, eval_zero]
  by_contra! hn
  have hs := IsAlgClosed.splits f
  have hprod := Multiset.prod_map_le_prod_map₀ (s := f.roots) (fun _ => ε)
    (fun z => ‖w - z‖) (fun _ _ => he.le)
    (fun z hz => hn z (ev z ▸ (mem_roots hf).mp hz))
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hprod
  have hdeg : f.natDegree ≤ a.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_map, OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hn.le]
    simp
  have hgl : g.leadingCoeff ≠ 0 := by
    intro hl
    exact hf (by simp [f, leadingCoeff_eq_zero.mp hl])
  have hlead : 1 ≤ ‖f.leadingCoeff‖ := by
    rw [show f.leadingCoeff = (g.leadingCoeff : ℂ) by
      exact leadingCoeff_map_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℂ)) g, Complex.norm_intCast,
      ← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |g.leadingCoeff| by
      have hp := abs_pos.mpr hgl
      omega)
  rw [← ev, hs.eval_eq_prod_roots w, norm_mul] at h
  have hnprod : ‖(f.roots.map (fun x => w - x)).prod‖ =
      (f.roots.map (fun x => ‖w - x‖)).prod := by
    change (NormedField.toMulRingNorm ℂ) (f.roots.map (fun x => w - x)).prod =
      (f.roots.map (fun x => (NormedField.toMulRingNorm ℂ) (w - x))).prod
    exact (f.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun x : ℂ => w - x)).symm
  rw [hnprod] at h
  exact (not_lt_of_ge ((pow_le_pow_of_le_one he.le he1 hdeg).trans
    (hprod.trans (le_mul_of_one_le_left (by
      rw [← hnprod]
      positivity) hlead)))) h

private def center (x y : ℚ) : ℂ := ⟨x, y⟩

private theorem dense_center : DenseRange (fun xy : ℚ × ℚ => center xy.1 xy.2) := by
  have hd : DenseRange (fun r : ℚ => (r : ℝ)) :=
    dense_of_exists_between fun _ _ h => Set.exists_range_iff.2 (exists_rat_btwn h)
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hd.prodMap hd)
    Complex.equivRealProdCLM.symm.continuous

open Encodable Primrec OMA.R_mo_50022_R1_H2_R1

private abbrev Frac := ℤ × ℕ
private abbrev Gauss := Frac × Frac

private noncomputable def val (a : Frac) : ℝ := (a.1 : ℝ) / ((a.2 + 1 : ℕ) : ℝ)
private def rep (a : ℚ) : Frac := (a.num, a.den - 1)

private theorem val_rep (r : ℚ) : val (rep r) = (r : ℝ) := by
  rw [Rat.cast_def]
  have h : r.den - 1 + 1 = r.den := by have := r.den_pos; omega
  simp [val, rep, h]

private def fracInt (z : ℤ) : Frac := (z, 0)
private def fracAdd (a b : Frac) : Frac :=
  (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1), (a.2 + 1) * (b.2 + 1) - 1)
private def fracMul (a b : Frac) : Frac :=
  (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1)
private def fracNeg (a : Frac) : Frac := (-1 * a.1, a.2)
private def fracSub (a b : Frac) : Frac := fracAdd a (fracNeg b)
private def fracPow (a : Frac) (n : ℕ) : Frac :=
  n.rec (fracInt 1) (fun _ acc => fracMul acc a)

private theorem denom (a b : ℕ) : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))

private theorem val_int (z : ℤ) : val (fracInt z) = (z : ℝ) := by simp [val, fracInt]

private theorem val_add (a b : Frac) : val (fracAdd a b) = val a + val b := by
  simp only [val, fracAdd, denom, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
  field_simp

private theorem val_mul (a b : Frac) : val (fracMul a b) = val a * val b := by
  simp only [val, fracMul, denom, Int.cast_mul, Nat.cast_mul]
  ring

private theorem val_neg (a : Frac) : val (fracNeg a) = -val a := by simp [val, fracNeg, neg_div]

private theorem val_sub (a b : Frac) : val (fracSub a b) = val a - val b := by
  simp [fracSub, val_add, val_neg, sub_eq_add_neg]

private theorem val_pow (a : Frac) (n : ℕ) : val (fracPow a n) = val a ^ n := by
  induction n with
  | zero => simp [fracPow, val_int]
  | succ n ih => change val (fracMul (fracPow a n) a) = _; rw [val_mul, ih, pow_succ]

private theorem encode_nat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

private theorem encode_neg (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

private theorem pc_nat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp ((nat_mul.comp (Primrec.const 2) Primrec.id).of_eq
    (fun n => (encode_nat n).symm))

private theorem pc_neg : PrimrecPred (fun i : ℤ => i < 0) := by
  refine (Primrec.eq.comp (nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)).of_eq ?_
  intro i
  cases i with
  | ofNat n => rw [encode_nat]; change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0; omega
  | negSucc n => rw [encode_neg]; omega

private theorem pc_int : Primrec fracInt := Primrec.id.pair (Primrec.const 0)
private theorem pc_denom : Primrec₂ (fun a b : Frac => (a.2 + 1) * (b.2 + 1) - 1) :=
  Primrec.pred.comp (nat_mul.comp (Primrec.succ.comp (snd.comp fst)) (Primrec.succ.comp (snd.comp snd)))

private theorem pc_add : Primrec₂ fracAdd := by
  have ha := pc_nat.comp (Primrec.succ.comp (snd : Primrec (Prod.snd : Frac → ℕ)))
  exact (primrec_int_add.comp
    (primrec_int_mul.comp (fst.comp fst) (ha.comp snd))
    (primrec_int_mul.comp (fst.comp snd) (ha.comp fst))).pair pc_denom

private theorem pc_mul : Primrec₂ fracMul :=
  (primrec_int_mul.comp (fst.comp fst) (fst.comp snd)).pair pc_denom

private theorem pc_fneg : Primrec fracNeg :=
  (primrec_int_mul.comp (Primrec.const (-1)) fst).pair snd

private theorem pc_sub : Primrec₂ fracSub := pc_add.comp fst (pc_fneg.comp snd)

private theorem pc_pow : Primrec₂ fracPow := by
  have hstep : Primrec₂ (fun (a : Frac) (s : ℕ × Frac) => fracMul s.2 a) :=
    (pc_mul.comp (snd.comp snd) fst).to₂
  exact Primrec.nat_rec (Primrec.const (fracInt 1)) hstep

private theorem pc_lt : PrimrecRel (fun a b : Frac => val a < val b) := by
  have h := pc_neg.comp (fst.comp pc_sub)
  refine h.of_eq fun ⟨a, b⟩ => ?_
  calc
    (fracSub a b).1 < 0 ↔ val (fracSub a b) < 0 := by
      rw [val, div_lt_iff₀ (by positivity)]
      simp
    _ ↔ val a < val b := by rw [val_sub, sub_neg]

private noncomputable def zval (a : Gauss) : ℂ := ⟨val a.1, val a.2⟩
private def zint (i : ℤ) : Gauss := (fracInt i, fracInt 0)
private def zadd (a b : Gauss) : Gauss := (fracAdd a.1 b.1, fracAdd a.2 b.2)
private def zmul (a b : Gauss) : Gauss :=
  (fracSub (fracMul a.1 b.1) (fracMul a.2 b.2), fracAdd (fracMul a.1 b.2) (fracMul a.2 b.1))
private def zsq (z : Gauss) : Frac := fracAdd (fracMul z.1 z.1) (fracMul z.2 z.2)

private theorem zval_int (i : ℤ) : zval (zint i) = i := by
  apply Complex.ext <;> simp [zval, zint, val_int]
private theorem zval_add (a b : Gauss) : zval (zadd a b) = zval a + zval b := by
  apply Complex.ext <;> simp [zval, zadd, val_add]
private theorem zval_mul (a b : Gauss) : zval (zmul a b) = zval a * zval b := by
  apply Complex.ext <;> simp [zval, zmul, val_mul, val_sub, val_add, Complex.mul_re, Complex.mul_im]
private theorem val_zsq (z : Gauss) : val (zsq z) = ‖zval z‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [zsq, zval, val_add, val_mul, Complex.normSq_apply]

private theorem pc_zint : Primrec zint := pc_int.pair (Primrec.const (fracInt 0))
private theorem pc_zadd : Primrec₂ zadd :=
  (pc_add.comp (fst.comp fst) (fst.comp snd)).pair (pc_add.comp (snd.comp fst) (snd.comp snd))
private theorem pc_zmul : Primrec₂ zmul := by
  have hrr : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.1) := pc_mul.comp (fst.comp fst) (fst.comp snd)
  have hii : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.2) := pc_mul.comp (snd.comp fst) (snd.comp snd)
  have hri : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.2) := pc_mul.comp (fst.comp fst) (snd.comp snd)
  have hir : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.1) := pc_mul.comp (snd.comp fst) (fst.comp snd)
  exact (pc_sub.comp hrr hii).pair (pc_add.comp hri hir)
private theorem pc_zsq : Primrec zsq :=
  pc_add.comp (pc_mul.comp fst fst) (pc_mul.comp snd snd)

private def evalP (a : List ℤ) (z : Gauss) : Gauss :=
  a.foldr (fun i acc => zadd (zint i) (zmul z acc)) (zint 0)

private theorem pc_evalP : Primrec₂ evalP :=
  (list_foldr fst (Primrec.const (zint 0))
    (pc_zadd.comp (pc_zint.comp (fst.comp snd))
      (pc_zmul.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

private theorem zval_evalP (a : List ℤ) (z : Gauss) : zval (evalP a z) = p a (zval z) := by
  induction a with
  | nil => simp [evalP, zval_int, p, polynomialOfCoefficients]
  | cons i a ih =>
    change zval (zadd (zint i) (zmul z (evalP a z))) =
      (C i + X * polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) (zval z)
    rw [zval_add, zval_int, zval_mul, ih]
    rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    rfl

private noncomputable def ratPoly (a : List ℤ) : Polynomial ℚ :=
  (polynomialOfCoefficients a).map (Int.castRingHom ℚ)

private def realRoot (a : List ℤ) (r : ℝ) : Prop :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℝ) r = 0

private theorem ratPoly_aeval (a : List ℤ) (r : ℝ) :
    aeval r (ratPoly a) = (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℝ) r := by
  rw [ratPoly, aeval_def, ← eval_map, Polynomial.map_map, eval_map]
  congr 1

private theorem sign_bracket {F : Polynomial ℝ} {r T : ℝ} (hTr : T < r)
    (hFr : F.eval r = 0) (hFd : F.derivative.eval r ≠ 0) :
    ∃ l u : ℚ, T < l ∧ (l : ℝ) < u ∧ F.eval (l : ℝ) * F.eval (u : ℝ) < 0 := by
  obtain ⟨G, hG⟩ := dvd_iff_isRoot.mpr (show F.IsRoot r from hFr)
  have hGd : G.eval r ≠ 0 := by
    simpa [hG, derivative_mul, eval_mul, eval_sub] using hFd
  have hopen : IsOpen {x : ℝ | T < x ∧ 0 < G.eval x * G.eval r} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_const (G.continuous.mul continuous_const))
  have hrmem : r ∈ {x : ℝ | T < x ∧ 0 < G.eval x * G.eval r} :=
    ⟨hTr, mul_self_pos.mpr hGd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hrmem
  obtain ⟨l, h₁, h₂⟩ := exists_rat_btwn (show r - ε < r by linarith)
  obtain ⟨u, h₃, h₄⟩ := exists_rat_btwn (show r < r + ε by linarith)
  have hl := hball (show (l : ℝ) ∈ Metric.ball r ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr h₂)]
    linarith)
  have hu := hball (show (u : ℝ) ∈ Metric.ball r ε by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr h₃)]
    linarith)
  rcases hl with ⟨hl, hls⟩
  rcases hu with ⟨_, hus⟩
  have hsame : 0 < G.eval (l : ℝ) * G.eval (u : ℝ) := by
    rcases lt_or_gt_of_ne hGd with h | h
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left hls h.le) (neg_of_mul_pos_left hus h.le)
    · exact mul_pos (pos_of_mul_pos_left hls h.le) (pos_of_mul_pos_left hus h.le)
  refine ⟨l, u, hl, h₂.trans h₃, ?_⟩
  rw [hG]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [show ((l : ℝ) - r) * G.eval (l : ℝ) * (((u : ℝ) - r) * G.eval (u : ℝ)) =
    (((l : ℝ) - r) * ((u : ℝ) - r)) * (G.eval (l : ℝ) * G.eval (u : ℝ)) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h₂) (sub_pos.mpr h₃)) hsame

private def signedFactor (a : List ℤ) (T : ℚ) (F G : Polynomial ℚ) (l u : ℚ) : Prop :=
  ratPoly a = F * G ∧ T < l ∧ l < u ∧ F.eval l * F.eval u < 0

private theorem eval_map_rat (F : Polynomial ℚ) (x : ℚ) :
    (F.map (algebraMap ℚ ℝ)).eval (x : ℝ) = ((F.eval x : ℚ) : ℝ) := by
  rw [show algebraMap ℚ ℝ = Rat.castHom ℝ from Subsingleton.elim _ _]
  exact eval_map_apply (Rat.castHom ℝ) x

private theorem factor_sound {a : List ℤ} {T l u : ℚ} {F G : Polynomial ℚ}
    (h : signedFactor a T F G l u) : ∃ r : ℝ, (T : ℝ) < r ∧ realRoot a r := by
  rcases h with ⟨hFG, hT, hlu, hs⟩
  let f := F.map (algebraMap ℚ ℝ)
  have hfl : f.eval (l : ℝ) = ((F.eval l : ℚ) : ℝ) := eval_map_rat F l
  have hfu : f.eval (u : ℝ) = ((F.eval u : ℚ) : ℝ) := eval_map_rat F u
  have hsign : f.eval (l : ℝ) * f.eval (u : ℝ) < 0 := by
    rw [hfl, hfu, ← Rat.cast_mul]
    exact_mod_cast hs
  have hlur : (l : ℝ) ≤ u := by exact_mod_cast hlu.le
  obtain ⟨r, hr, hfr⟩ : ∃ r ∈ Set.Icc (l : ℝ) u, f.eval r = 0 := by
    rcases (mul_neg_iff.mp hsign) with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · exact intermediate_value_Icc' hlur f.continuous.continuousOn ⟨hu.le, hl.le⟩
    · exact intermediate_value_Icc hlur f.continuous.continuousOn ⟨hl.le, hu.le⟩
  refine ⟨r, (Rat.cast_lt.mpr hT).trans_le hr.1, ?_⟩
  have hzero : aeval r F = 0 := by rw [aeval_def, ← eval_map]; exact hfr
  rw [realRoot, ← ratPoly_aeval, hFG, map_mul, hzero, zero_mul]

private theorem factor_complete {a : List ℤ} {T : ℚ} {r : ℝ} (hr : realRoot a r) (hT : T < r) :
    ∃ F G : Polynomial ℚ, ∃ l u : ℚ, signedFactor a T F G l u := by
  have hP : aeval r (ratPoly a) = 0 := (ratPoly_aeval a r).trans hr
  by_cases hp : ratPoly a = 0
  · refine ⟨X - C (T + 2), 0, T + 1, T + 3, ?_⟩
    simp only [signedFactor, hp, mul_zero, true_and, eval_sub, eval_X, eval_C]
    norm_num
  · let F := minpoly ℚ r
    have hi : IsIntegral ℚ r := IsAlgebraic.isIntegral ⟨ratPoly a, hp, hP⟩
    obtain ⟨G, hG⟩ := minpoly.dvd ℚ r hP
    let f := F.map (algebraMap ℚ ℝ)
    have hfr : f.eval r = 0 := by simpa only [f, eval_map, ← aeval_def] using minpoly.aeval ℚ r
    have hfd : f.derivative.eval r ≠ 0 := by
      change ((F.map (algebraMap ℚ ℝ)).derivative).eval r ≠ 0
      rw [derivative_map, eval_map, ← aeval_def]
      exact (minpoly.irreducible hi).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ r)
    obtain ⟨l, u, hTl, hlu, hs⟩ := sign_bracket hT hfr hfd
    refine ⟨F, G, l, u, hG, Rat.cast_lt.mp hTl, Rat.cast_lt.mp hlu, ?_⟩
    have hfl : f.eval (l : ℝ) = ((F.eval l : ℚ) : ℝ) := eval_map_rat F l
    have hfu : f.eval (u : ℝ) = ((F.eval u : ℚ) : ℝ) := eval_map_rat F u
    rw [hfl, hfu, ← Rat.cast_mul] at hs
    exact_mod_cast hs
private def fracQ (c : Frac) : ℚ := (c.1 : ℚ) / ((c.2 + 1 : ℕ) : ℚ)

private theorem cast_fracQ (c : Frac) : (fracQ c : ℝ) = val c := by
  simp [fracQ, val]

private theorem fracQ_rep (r : ℚ) : fracQ (rep r) = r := by
  apply Rat.cast_injective (α := ℝ)
  rw [cast_fracQ, val_rep]

private noncomputable def coeffPoly (a : List Frac) : Polynomial ℚ :=
  a.foldr (fun c p => C (fracQ c) + X * p) 0

private theorem coeff_coeffPoly (a : List Frac) (i : ℕ) :
    (coeffPoly a).coeff i = fracQ (a.getD i (fracInt 0)) := by
  induction a generalizing i with
  | nil => simp [coeffPoly, fracQ, fracInt]
  | cons c a ih =>
    change (C (fracQ c) + X * coeffPoly a).coeff i = _
    cases i with
    | zero => simp
    | succ i => rw [coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih, List.getD_cons_succ]

private theorem coeffPoly_surj (F : Polynomial ℚ) : ∃ cs : List Frac, coeffPoly cs = F := by
  refine ⟨List.ofFn (fun i : Fin (F.natDegree + 1) => rep (F.coeff i)), ?_⟩
  ext i
  rw [coeff_coeffPoly]
  by_cases hi : i < F.natDegree + 1
  · simp only [List.getD_eq_getElem, List.length_ofFn, hi, List.getElem_ofFn, fracQ_rep]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi), fracQ, fracInt,
      coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem degree_coeffPoly (a : List Frac) : (coeffPoly a).natDegree ≤ a.length := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_coeffPoly, List.getD_eq_default _ _ hi.le]
  simp [fracQ, fracInt]

private def evalFrac (a : List Frac) (v : Frac) : Frac :=
  a.foldr (fun c acc => fracAdd c (fracMul v acc)) (fracInt 0)

private theorem pc_evalFrac : Primrec₂ evalFrac :=
  (list_foldr fst (Primrec.const (fracInt 0))
    (pc_add.comp (fst.comp snd) (pc_mul.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

private theorem val_evalFrac (a : List Frac) (v : Frac) :
    val (evalFrac a v) = (((coeffPoly a).eval (fracQ v) : ℚ) : ℝ) := by
  induction a with
  | nil => simp [evalFrac, coeffPoly, val_int]
  | cons c a ih =>
    change val (fracAdd c (fracMul v (evalFrac a v))) =
      (((C (fracQ c) + X * coeffPoly a).eval (fracQ v) : ℚ) : ℝ)
    rw [val_add, val_mul, ih, ← cast_fracQ c, ← cast_fracQ v]
    simp

private theorem coeffPoly_int (a : List ℤ) : coeffPoly (a.map fracInt) = ratPoly a := by
  induction a with
  | nil => simp [coeffPoly, ratPoly, polynomialOfCoefficients]
  | cons c a ih =>
    change C (fracQ (fracInt c)) + X * coeffPoly (a.map fracInt) =
      (C c + X * polynomialOfCoefficients a).map (Int.castRingHom ℚ)
    rw [ih]
    simp [ratPoly, fracQ, fracInt, Polynomial.map_mul]

private theorem pc_eq_frac : PrimrecRel (fun a b : Frac => val a = val b) :=
  (pc_lt.not.and (pc_lt.swap.not)).of_eq fun (a, b) => by simp [not_lt, le_antisymm_iff, and_comm, Function.swap]

private abbrev RealData := List Frac × List Frac × Frac × Frac

private def sample (a : List ℤ) (c : RealData) (i : ℕ) : Prop :=
  let v := fracInt (Int.ofNat i)
  val (evalFrac (a.map fracInt) v) =
    val (fracMul (evalFrac c.1 v) (evalFrac c.2.1 v))

private def sampleBound (a : List ℤ) (c : RealData) : ℕ :=
  max a.length (c.1.length + c.2.1.length) + 1

private theorem sample_iff (a : List ℤ) (c : RealData) :
    (∀ i < sampleBound a c, sample a c i) ↔ ratPoly a = coeffPoly c.1 * coeffPoly c.2.1 := by
  have hv (i : ℕ) : fracQ (fracInt (Int.ofNat i)) = (i : ℚ) := by simp [fracQ, fracInt, Int.ofNat_eq_natCast]
  have hs (i : ℕ) : sample a c i ↔ (ratPoly a).eval (i : ℚ) = (coeffPoly c.1 * coeffPoly c.2.1).eval (i : ℚ) := by
    simp only [sample, val_evalFrac, val_mul, coeffPoly_int, hv, eval_mul, ← Rat.cast_mul, Rat.cast_inj]
  constructor
  · intro h
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (sampleBound a c) => (i.val : ℚ))
      (fun i j hij => Fin.ext (Nat.cast_injective hij)) (fun i => (hs i.val).mp (h i.val i.isLt))
    rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    apply max_le_max
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [ratPoly, coeff_map, OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hi.le]
      simp
    · exact natDegree_mul_le_of_le (degree_coeffPoly _) (degree_coeffPoly _)
  · intro h i _
    exact (hs i).mpr (by rw [h])

private theorem pc_samples : PrimrecRel (fun a c => ∀ i < sampleBound a c, sample a c i) := by
  let X := List ℤ × RealData
  have ha : Primrec (fun x : X => x.1.map fracInt) :=
    list_map fst (pc_int.comp snd).to₂
  have hF : Primrec (fun x : X => x.2.1) := fst.comp snd
  have hG : Primrec (fun x : X => x.2.2.1) := fst.comp (snd.comp snd)
  have hn : Primrec₂ sampleBound :=
    Primrec.succ.comp (nat_max.comp (list_length.comp fst)
      (nat_add.comp (list_length.comp hF) (list_length.comp hG)))
  have htest : PrimrecRel (fun (i : ℕ) (x : X) => sample x.1 x.2 i) := by
    let hi : Primrec (fun d : ℕ × X => fracInt (Int.ofNat d.1)) := pc_int.comp (pc_nat.comp fst)
    exact pc_eq_frac.comp
      (pc_evalFrac.comp (ha.comp snd) hi)
      (pc_mul.comp (pc_evalFrac.comp (hF.comp snd) hi) (pc_evalFrac.comp (hG.comp snd) hi))
  exact (htest.forall_mem_list.comp (list_range.comp hn) Primrec.id).of_eq (by simp)

private def realValid (a : List ℤ) (T : Frac) (c : RealData) : Prop :=
  (∀ i < sampleBound a c, sample a c i) ∧
    val T < val c.2.2.1 ∧ val c.2.2.1 < val c.2.2.2 ∧
    val (fracMul (evalFrac c.1 c.2.2.1) (evalFrac c.1 c.2.2.2)) < 0

private theorem realValid_iff (a : List ℤ) (T : Frac) (c : RealData) :
    realValid a T c ↔ signedFactor a (fracQ T) (coeffPoly c.1) (coeffPoly c.2.1)
      (fracQ c.2.2.1) (fracQ c.2.2.2) := by
  simp only [realValid, signedFactor, sample_iff, val_mul, val_evalFrac, ← Rat.cast_mul]
  rw [← cast_fracQ T, ← cast_fracQ c.2.2.1, ← cast_fracQ c.2.2.2]
  norm_cast

private theorem pc_realValid : PrimrecRel (fun x : List ℤ × Frac => realValid x.1 x.2) := by
  let D := (List ℤ × Frac) × RealData
  have ha : Primrec (fun d : D => d.1.1) := fst.comp fst
  have hT : Primrec (fun d : D => d.1.2) := snd.comp fst
  have hc : Primrec (fun d : D => d.2) := snd
  have hF : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hl : Primrec (fun d : D => d.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hu : Primrec (fun d : D => d.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have h := pc_samples.comp ha hc
  have h₁ := pc_lt.comp hT hl
  have h₂ := pc_lt.comp hl hu
  have h₃ := pc_lt.comp (pc_mul.comp (pc_evalFrac.comp hF hl) (pc_evalFrac.comp hF hu))
    (Primrec.const (fracInt 0))
  exact (h.and (h₁.and (h₂.and h₃))).of_eq (by simp [realValid, val_int])
private abbrev ComplexData := Gauss × Frac
private abbrev PosData := Frac × RealData × ComplexData

private def diskValid (a : List ℤ) (T : Frac) (c : ComplexData) : Prop :=
  let δ := c.2
  let tm := fracSub T δ
  0 < val δ ∧ val δ < 1 ∧ 0 < val tm ∧
    val (zsq c.1) < val (fracPow tm 2) ∧
    val (zsq (evalP a c.1)) < val (fracPow δ (2 * a.length))

private theorem pc_diskValid : PrimrecRel (fun x : List ℤ × Frac => diskValid x.1 x.2) := by
  let D := (List ℤ × Frac) × ComplexData
  have ha : Primrec (fun d : D => d.1.1) := fst.comp fst
  have hT : Primrec (fun d : D => d.1.2) := snd.comp fst
  have hw : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hδ : Primrec (fun d : D => d.2.2) := snd.comp snd
  have htm := pc_sub.comp hT hδ
  have h₁ := pc_lt.comp (Primrec.const (fracInt 0)) hδ
  have h₂ := pc_lt.comp hδ (Primrec.const (fracInt 1))
  have h₃ := pc_lt.comp (Primrec.const (fracInt 0)) htm
  have h₄ := pc_lt.comp (pc_zsq.comp hw) (pc_pow.comp htm (Primrec.const 2))
  have h₅ := pc_lt.comp (pc_zsq.comp (pc_evalP.comp ha hw))
    (pc_pow.comp hδ (nat_mul.comp (Primrec.const 2) (list_length.comp ha)))
  exact (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).of_eq (by simp [diskValid, val_int])

private theorem disk_sound {a : List ℤ} {T : Frac} {c : ComplexData} (hc : diskValid a T c) :
    ∃ z : ℂ, p a z = 0 ∧ ‖z‖ < val T := by
  simp only [diskValid, val_zsq, val_sub, val_pow, zval_evalP, mul_comm 2 a.length, pow_mul] at hc
  obtain ⟨hd, hd1, htm, hw, hp⟩ := hc
  have h := (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hd.le _)).1 hp
  obtain ⟨z, hz, hdist⟩ := near_root a (zval c.1) (val c.2) hd hd1.le h
  have hwm := (sq_lt_sq₀ (norm_nonneg _) htm.le).1 hw
  have hle := norm_sub_le (zval c.1) (zval c.1 - z)
  rw [sub_sub_cancel] at hle
  exact ⟨z, hz, by linarith⟩

private theorem disk_complete {a : List ℤ} {T : Frac} {z : ℂ}
    (hz : p a z = 0) (hn : ‖z‖ < val T) :
    ∃ c, diskValid a T c := by
  obtain ⟨δ, hδ, hm⟩ := exists_rat_btwn (lt_min (sub_pos.mpr hn) zero_lt_one)
  have hδt := hm.trans_le (min_le_left _ _)
  have hδ1 := hm.trans_le (min_le_right _ _)
  let S : Set ℂ := {w | ‖w‖ < val T - (δ : ℝ)} ∩ {w | ‖p a w‖ < (δ : ℝ) ^ a.length}
  have hopen : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (cont_p a).norm continuous_const)
  have hmem : z ∈ S := ⟨by dsimp [S]; linarith, by simp [hz, pow_pos hδ]⟩
  obtain ⟨⟨x, y⟩, hw, hp⟩ := dense_center.exists_mem_open hopen ⟨z, hmem⟩
  have he : zval (rep x, rep y) = center x y := by
    apply Complex.ext <;> simp [zval, center, val_rep]
  refine ⟨((rep x, rep y), rep δ), ?_⟩
  simp only [diskValid, val_zsq, val_sub, val_pow, zval_evalP, he, val_rep,
    mul_comm 2 a.length, pow_mul]
  change ‖center x y‖ < val T - (δ : ℝ) at hw
  change ‖p a (center x y)‖ < (δ : ℝ) ^ a.length at hp
  have ht : 0 < val T - (δ : ℝ) := (norm_nonneg _).trans_lt hw
  exact ⟨hδ, hδ1, ht, (sq_lt_sq₀ (norm_nonneg _) ht.le).2 hw,
    (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hδ.le _)).2 hp⟩

private def posValid (a : List ℤ) (c : PosData) : Prop :=
  0 < val c.1 ∧ realValid a c.1 c.2.1 ∧ (¬ val c.1 < 1 ∨ diskValid a c.1 c.2.2)

private theorem pc_posValid : PrimrecRel posValid := by
  let D := List ℤ × PosData
  have ha : Primrec (fun d : D => d.1) := fst
  have hT : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hr : Primrec (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have hd : Primrec (fun d : D => d.2.2.2) := snd.comp (snd.comp snd)
  have h₁ := pc_lt.comp (Primrec.const (fracInt 0)) hT
  have h₂ := pc_realValid.comp (ha.pair hT) hr
  have h₃ := (pc_lt.comp hT (Primrec.const (fracInt 1))).not
  have h₄ := pc_diskValid.comp (ha.pair hT) hd
  exact (h₁.and (h₂.and (h₃.or h₄))).of_eq (by simp [posValid, val_int])

private def failure (a : List ℤ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ realRoot a r ∧ (1 < r ∨ ∃ z : ℂ, p a z = 0 ∧ ‖z‖ < r)

private theorem posValid_sound {a : List ℤ} {c : PosData} (h : posValid a c) : failure a := by
  obtain ⟨hT, hr, hc⟩ := h
  obtain ⟨r, hTr, hr⟩ := factor_sound ((realValid_iff a c.1 c.2.1).mp hr)
  rw [cast_fracQ] at hTr
  refine ⟨r, hT.trans hTr, hr, ?_⟩
  rcases hc with h | h
  · exact Or.inl ((le_of_not_gt h).trans_lt hTr)
  · obtain ⟨z, hz, hzr⟩ := disk_sound h
    exact Or.inr ⟨z, hz, hzr.trans hTr⟩

private theorem posValid_complete {a : List ℤ} (h : failure a) : ∃ c, posValid a c := by
  obtain ⟨r, hr0, hr, hr1 | ⟨z, hz, hzr⟩⟩ := h
  · obtain ⟨F, G, l, u, hf⟩ := factor_complete hr (T := 1) (by simpa using hr1)
    obtain ⟨f, hF⟩ := coeffPoly_surj F
    obtain ⟨g, hG⟩ := coeffPoly_surj G
    refine ⟨(rep 1, (f, g, rep l, rep u), default),
      by simp [val_rep], (realValid_iff _ _ _).mpr ?_, Or.inl (by simp [val_rep])⟩
    simpa only [fracQ_rep, hF, hG] using hf
  · obtain ⟨T, hT, hTr⟩ := exists_rat_btwn hzr
    obtain ⟨F, G, l, u, hf⟩ := factor_complete hr hTr
    obtain ⟨f, hF⟩ := coeffPoly_surj F
    obtain ⟨g, hG⟩ := coeffPoly_surj G
    obtain ⟨c, hc⟩ := disk_complete hz (T := rep T) (by simpa only [val_rep] using hT)
    refine ⟨(rep T, (f, g, rep l, rep u), c), ?_,
      (realValid_iff _ _ _).mpr ?_, Or.inr hc⟩
    · simpa only [val_rep] using (norm_nonneg z).trans_lt hT
    · simpa only [fracQ_rep, hF, hG] using hf
private theorem re_exists_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {r : α → β → Prop} (hr : PrimrecRel r) : REPred (fun x => ∃ c, r x c) := by
  obtain ⟨inst, hd⟩ := hr
  let search (x : α) (n : ℕ) : Bool :=
    Option.casesOn (decode (α := β) n) false (fun c => @decide (r x c) (inst (x, c)))
  have htest : Primrec₂ (fun (xn : α × ℕ) (c : β) =>
      @decide (r xn.1 c) (inst (xn.1, c))) :=
    (hd.comp ((fst.comp fst).pair snd)).to₂
  have hs : Primrec₂ search :=
    option_casesOn (Primrec.decode.comp snd) (Primrec.const false) htest
  have hsearch : Partrec (fun x => Nat.rfind fun i => Part.some (search x i)) :=
    Partrec.rfind hs.to_comp.partrec.to₂
  refine hsearch.dom_re.of_eq fun x => ?_
  constructor
  · intro hdom
    obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp hdom
    have h := Part.mem_some_iff.mp hn
    change true = search x n at h
    cases he : decode (α := β) n with
    | none =>
      unfold search at h
      rw [he] at h
      contradiction
    | some c =>
      unfold search at h
      rw [he] at h
      exact ⟨c, @of_decide_eq_true _ (inst (x, c)) h.symm⟩
  · rintro ⟨c, hc⟩
    apply Nat.rfind_dom.mpr
    refine ⟨encode c, ?_, fun {_} _ => Part.some_dom _⟩
    apply Part.mem_some_iff.mpr
    change true = search x (encode c)
    unfold search
    rw [encodek]
    exact (@decide_eq_true _ (inst (x, c)) hc).symm

end OMA.PositiveCertificate

open OMA.PositiveCertificate in
theorem result : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  change REPred failure
  exact (re_exists_primrec pc_posValid).of_eq fun _ => ⟨
    fun ⟨_, h⟩ => posValid_sound h, posValid_complete⟩

end Child1

namespace Child2
 
-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.PrefixCertificate

private noncomputable def p (a : List ℤ) (w : ℂ) : ℂ :=
  (polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) w

private def q (t : List ℕ) (w : ℂ) : ℂ :=
  1 - (t.map (fun i => w ^ i)).sum

private theorem cont_p (a : List ℤ) : Continuous (p a) := by
  exact (polynomialOfCoefficients a).continuous_eval₂ (Int.castRingHom ℂ)

private theorem cont_q (t : List ℕ) : Continuous (q t) := by
  unfold q
  apply continuous_const.sub
  induction t with
  | nil => exact continuous_const
  | cons i t ih => exact (continuous_id.pow i).add ih

private theorem near_root (a : List ℤ) (w : ℂ) (ε : ℝ) (he : 0 < ε) (he1 : ε ≤ 1)
    (h : ‖p a w‖ < ε ^ a.length) : ∃ z : ℂ, p a z = 0 ∧ ‖w - z‖ < ε := by
  let g := polynomialOfCoefficients a
  let f := g.map (Int.castRingHom ℂ)
  have ev (z : ℂ) : f.eval z = p a z := eval_map _ _
  by_cases hf : f = 0
  · refine ⟨w, ?_, by simpa using he⟩
    rw [← ev, hf, eval_zero]
  by_contra! hn
  have hs := IsAlgClosed.splits f
  have hprod := Multiset.prod_map_le_prod_map₀ (s := f.roots) (fun _ => ε)
    (fun z => ‖w - z‖) (fun _ _ => he.le)
    (fun z hz => hn z (ev z ▸ (mem_roots hf).mp hz))
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hprod
  have hdeg : f.natDegree ≤ a.length := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_map, OMA.R_mo_50022_R1_H2_R1.coeff_list, List.getD_eq_default _ _ hn.le]
    simp
  have hgl : g.leadingCoeff ≠ 0 := by
    intro hl
    exact hf (by simp [f, leadingCoeff_eq_zero.mp hl])
  have hlead : 1 ≤ ‖f.leadingCoeff‖ := by
    rw [show f.leadingCoeff = (g.leadingCoeff : ℂ) by
      exact leadingCoeff_map_of_injective (Int.cast_injective : Function.Injective (Int.castRingHom ℂ)) g, Complex.norm_intCast,
      ← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |g.leadingCoeff| by
      have hp := abs_pos.mpr hgl
      omega)
  rw [← ev, hs.eval_eq_prod_roots w, norm_mul] at h
  have hnprod : ‖(f.roots.map (fun x => w - x)).prod‖ =
      (f.roots.map (fun x => ‖w - x‖)).prod := by
    change (NormedField.toMulRingNorm ℂ) (f.roots.map (fun x => w - x)).prod =
      (f.roots.map (fun x => (NormedField.toMulRingNorm ℂ) (w - x))).prod
    exact (f.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun x : ℂ => w - x)).symm
  rw [hnprod] at h
  exact (not_lt_of_ge ((pow_le_pow_of_le_one he.le he1 hdeg).trans
    (hprod.trans (le_mul_of_one_le_left (by
      rw [← hnprod]
      positivity) hlead)))) h

private theorem norm_pow_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ n * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show u ^ n * u - v ^ n * v =
      (u ^ n - v ^ n) * u + v ^ n * (u - v) by ring]
    calc
      _ ≤ ‖(u ^ n - v ^ n) * u‖ + ‖v ^ n * (u - v)‖ := norm_add_le _ _
      _ = ‖u ^ n - v ^ n‖ * ‖u‖ + ‖v‖ ^ n * ‖u - v‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ (n : ℝ) * ‖u - v‖ + 1 * ‖u - v‖ := by
        exact add_le_add
          ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (by simpa using ih))
          (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (norm_nonneg _))
      _ = _ := by push_cast; ring

private theorem q_diff (t : List ℕ) {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖q t u - q t v‖ ≤ t.sum * ‖u - v‖ := by
  induction t with
  | nil => simp [q]
  | cons i t ih =>
    have he : q (i :: t) u - q (i :: t) v =
        (q t u - q t v) - (u ^ i - v ^ i) := by simp [q]; ring
    rw [he]
    calc
      _ ≤ ‖q t u - q t v‖ + ‖u ^ i - v ^ i‖ := norm_sub_le _ _
      _ ≤ (t.sum : ℝ) * ‖u - v‖ + (i : ℝ) * ‖u - v‖ :=
        add_le_add ih (norm_pow_sub_le hu hv i)
      _ = _ := by simp only [List.sum_cons, Nat.cast_add]; ring

private def center (x y : ℚ) : ℂ := ⟨x, y⟩

private theorem dense_center : DenseRange (fun xy : ℚ × ℚ => center xy.1 xy.2) := by
  have hd : DenseRange (fun r : ℚ => (r : ℝ)) :=
    dense_of_exists_between fun _ _ h => Set.exists_range_iff.2 (exists_rat_btwn h)
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp (hd.prodMap hd)
    Complex.equivRealProdCLM.symm.continuous

private def cert (a : List ℤ) (k : ℕ) (t : List ℕ) (x y δ b T : ℚ) : Prop :=
  let w := center x y
  0 < δ ∧ 0 < b ∧ T < 1 ∧
    ‖w‖ + (δ : ℝ) < (T : ℝ) ∧
    ‖p a w‖ < (δ : ℝ) ^ a.length ∧
    (b : ℝ) + (t.sum : ℝ) * (δ : ℝ) < ‖q t w‖ ∧
    (T : ℝ) ^ (k + 1) < (b : ℝ) * (1 - (T : ℝ))

private theorem norm_cert_sound {a : List ℤ} {k : ℕ} {t : List ℕ} {w : ℂ} {δ b T : ℝ}
    (h : 0 < δ ∧ 0 < b ∧ T < 1 ∧ ‖w‖ + δ < T ∧
      ‖p a w‖ < δ ^ a.length ∧ b + t.sum * δ < ‖q t w‖ ∧
      T ^ (k + 1) < b * (1 - T)) :
    ∃ z : ℂ, p a z = 0 ∧ ‖z‖ < 1 ∧ ‖z‖ ^ (k + 1) < ‖q t z‖ * (1 - ‖z‖) := by
  rcases h with ⟨hd, hb, ht, hn, hp, hq, hf⟩
  have hd' := hd
  have hb' := hb
  have ht' := ht
  have hnn := norm_nonneg (w)
  obtain ⟨z, hz, hzdist⟩ := near_root a (w) δ hd' (by linarith) hp
  have hdif' : ‖z - w‖ < (δ : ℝ) := by rwa [norm_sub_rev]
  have hzT : ‖z‖ < (T : ℝ) := by
    have hle := norm_add_le (z - w) (w)
    rw [sub_add_cancel] at hle
    linarith
  have hdif := q_diff t (u := w) (v := z) (by linarith) (hzT.trans ht').le
  have hle := norm_add_le (q t (w) - q t z) (q t z)
  rw [sub_add_cancel] at hle
  have hbq : (b : ℝ) < ‖q t z‖ := by
    have hm := mul_le_mul_of_nonneg_left hzdist.le (Nat.cast_nonneg (α := ℝ) t.sum)
    linarith
  refine ⟨z, hz, hzT.trans ht', ?_⟩
  calc
    _ ≤ (T : ℝ) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hzT.le _
    _ < (b : ℝ) * (1 - (T : ℝ)) := hf
    _ ≤ _ := mul_le_mul hbq.le (by linarith) (by linarith) (norm_nonneg _)

private theorem cert_complete {a : List ℤ} {k : ℕ} {t : List ℕ} {z : ℂ}
    (hz : p a z = 0) (ht : ‖z‖ < 1)
    (hf : ‖z‖ ^ (k + 1) < ‖q t z‖ * (1 - ‖z‖)) :
    ∃ x y δ b T : ℚ, cert a k t x y δ b T := by
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr ht
  obtain ⟨b, hb, hbq⟩ := exists_rat_btwn ((div_lt_iff₀ hr).2 hf)
  have hb' : (0 : ℝ) < b := (by positivity : 0 ≤ ‖z‖ ^ (k + 1) / (1 - ‖z‖)).trans_lt hb
  have hs : IsOpen {s : ℝ | s < 1 ∧ s ^ (k + 1) < (b : ℝ) * (1 - s)} :=
    (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (continuous_id.pow _) (continuous_const.mul (continuous_const.sub continuous_id)))
  have hzs : ‖z‖ ∈ {s : ℝ | s < 1 ∧ s ^ (k + 1) < (b : ℝ) * (1 - s)} :=
    ⟨ht, (div_lt_iff₀ hr).1 hb⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hs _ hzs
  obtain ⟨T, hT, hTη⟩ := exists_rat_btwn (show ‖z‖ < ‖z‖ + η by linarith)
  have hTT := hball (show (T : ℝ) ∈ Metric.ball ‖z‖ η by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hT)]
    linarith)
  rcases hTT with ⟨hT1, hTb⟩
  let δmax := min ((T : ℝ) - ‖z‖) ((‖q t z‖ - (b : ℝ)) / (t.sum + 1))
  have hδmax : 0 < δmax := lt_min (sub_pos.mpr hT) (div_pos (sub_pos.mpr hbq) (by positivity))
  obtain ⟨δ, hδ, hδmax'⟩ := exists_rat_btwn hδmax
  have hδ₁ : ‖z‖ + (δ : ℝ) < T := by
    have hh := hδmax'.trans_le (min_le_left _ _)
    linarith
  have hδ₂ : (b : ℝ) + (t.sum : ℝ) * (δ : ℝ) < ‖q t z‖ := by
    have hh := hδmax'.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (by positivity : 0 < (t.sum : ℝ) + 1)).1 hh
    nlinarith
  let s : Set ℂ := {w | ‖w‖ + (δ : ℝ) < (T : ℝ)} ∩
    {w | ‖p a w‖ < (δ : ℝ) ^ a.length} ∩
    {w | (b : ℝ) + (t.sum : ℝ) * (δ : ℝ) < ‖q t w‖}
  have hopen : IsOpen s := ((isOpen_lt (continuous_norm.add continuous_const) continuous_const).inter
    (isOpen_lt (cont_p a).norm continuous_const)).inter (isOpen_lt continuous_const (cont_q t).norm)
  have hzs : z ∈ s := ⟨⟨hδ₁, by simp [hz, pow_pos hδ]⟩, hδ₂⟩
  obtain ⟨⟨x, y⟩, hx⟩ := dense_center.exists_mem_open hopen ⟨z, hzs⟩
  rcases hx with ⟨⟨hxn, hxp⟩, hxq⟩
  exact ⟨x, y, δ, b, T, by exact_mod_cast hδ, by exact_mod_cast hb',
    by exact_mod_cast hT1, hxn, hxp, hxq, hTb⟩
open Encodable Primrec OMA.R_mo_50022_R1_H2_R1

private abbrev Frac := ℤ × ℕ
private abbrev Gauss := Frac × Frac

private noncomputable def val (a : Frac) : ℝ := (a.1 : ℝ) / ((a.2 + 1 : ℕ) : ℝ)
private def rep (a : ℚ) : Frac := (a.num, a.den - 1)

private theorem val_rep (r : ℚ) : val (rep r) = (r : ℝ) := by
  rw [Rat.cast_def]
  have h : r.den - 1 + 1 = r.den := by have := r.den_pos; omega
  simp [val, rep, h]

private def fracInt (z : ℤ) : Frac := (z, 0)
private def fracAdd (a b : Frac) : Frac :=
  (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1), (a.2 + 1) * (b.2 + 1) - 1)
private def fracMul (a b : Frac) : Frac :=
  (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1)
private def fracNeg (a : Frac) : Frac := (-1 * a.1, a.2)
private def fracSub (a b : Frac) : Frac := fracAdd a (fracNeg b)
private def fracPow (a : Frac) (n : ℕ) : Frac :=
  n.rec (fracInt 1) (fun _ acc => fracMul acc a)

private theorem denom (a b : ℕ) : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))

private theorem val_int (z : ℤ) : val (fracInt z) = (z : ℝ) := by simp [val, fracInt]

private theorem val_add (a b : Frac) : val (fracAdd a b) = val a + val b := by
  simp only [val, fracAdd, denom, Int.cast_add, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
  field_simp

private theorem val_mul (a b : Frac) : val (fracMul a b) = val a * val b := by
  simp only [val, fracMul, denom, Int.cast_mul, Nat.cast_mul]
  ring

private theorem val_neg (a : Frac) : val (fracNeg a) = -val a := by simp [val, fracNeg, neg_div]

private theorem val_sub (a b : Frac) : val (fracSub a b) = val a - val b := by
  simp [fracSub, val_add, val_neg, sub_eq_add_neg]

private theorem val_pow (a : Frac) (n : ℕ) : val (fracPow a n) = val a ^ n := by
  induction n with
  | zero => simp [fracPow, val_int]
  | succ n ih => change val (fracMul (fracPow a n) a) = _; rw [val_mul, ih, pow_succ]

private theorem encode_nat (n : ℕ) : encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = _
  change Equiv.natSumNatEquivNat (Sum.inl n) = _
  simp

private theorem encode_neg (n : ℕ) : encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = _
  change Equiv.natSumNatEquivNat (Sum.inr n) = _
  simp

private theorem pc_nat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp ((nat_mul.comp (Primrec.const 2) Primrec.id).of_eq
    (fun n => (encode_nat n).symm))

private theorem pc_neg : PrimrecPred (fun i : ℤ => i < 0) := by
  refine (Primrec.eq.comp (nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)).of_eq ?_
  intro i
  cases i with
  | ofNat n => rw [encode_nat]; change (2 * n) % 2 = 1 ↔ (n : ℤ) < 0; omega
  | negSucc n => rw [encode_neg]; omega

private theorem pc_int : Primrec fracInt := Primrec.id.pair (Primrec.const 0)
private theorem pc_denom : Primrec₂ (fun a b : Frac => (a.2 + 1) * (b.2 + 1) - 1) :=
  Primrec.pred.comp (nat_mul.comp (Primrec.succ.comp (snd.comp fst)) (Primrec.succ.comp (snd.comp snd)))

private theorem pc_add : Primrec₂ fracAdd := by
  have ha := pc_nat.comp (Primrec.succ.comp (snd : Primrec (Prod.snd : Frac → ℕ)))
  exact (primrec_int_add.comp
    (primrec_int_mul.comp (fst.comp fst) (ha.comp snd))
    (primrec_int_mul.comp (fst.comp snd) (ha.comp fst))).pair pc_denom

private theorem pc_mul : Primrec₂ fracMul :=
  (primrec_int_mul.comp (fst.comp fst) (fst.comp snd)).pair pc_denom

private theorem pc_fneg : Primrec fracNeg :=
  (primrec_int_mul.comp (Primrec.const (-1)) fst).pair snd

private theorem pc_sub : Primrec₂ fracSub := pc_add.comp fst (pc_fneg.comp snd)

private theorem pc_pow : Primrec₂ fracPow := by
  have hstep : Primrec₂ (fun (a : Frac) (s : ℕ × Frac) => fracMul s.2 a) :=
    (pc_mul.comp (snd.comp snd) fst).to₂
  exact Primrec.nat_rec (Primrec.const (fracInt 1)) hstep

private theorem pc_lt : PrimrecRel (fun a b : Frac => val a < val b) := by
  have h := pc_neg.comp (fst.comp pc_sub)
  refine h.of_eq fun ⟨a, b⟩ => ?_
  calc
    (fracSub a b).1 < 0 ↔ val (fracSub a b) < 0 := by
      rw [val, div_lt_iff₀ (by positivity)]
      simp
    _ ↔ val a < val b := by rw [val_sub, sub_neg]

private noncomputable def zval (a : Gauss) : ℂ := ⟨val a.1, val a.2⟩
private def zint (i : ℤ) : Gauss := (fracInt i, fracInt 0)
private def zadd (a b : Gauss) : Gauss := (fracAdd a.1 b.1, fracAdd a.2 b.2)
private def zmul (a b : Gauss) : Gauss :=
  (fracSub (fracMul a.1 b.1) (fracMul a.2 b.2), fracAdd (fracMul a.1 b.2) (fracMul a.2 b.1))
private def zsub (a b : Gauss) : Gauss := (fracSub a.1 b.1, fracSub a.2 b.2)
private def zpow (z : Gauss) (n : ℕ) : Gauss := n.rec (zint 1) (fun _ acc => zmul acc z)
private def zsq (z : Gauss) : Frac := fracAdd (fracMul z.1 z.1) (fracMul z.2 z.2)

private theorem zval_int (i : ℤ) : zval (zint i) = i := by
  apply Complex.ext <;> simp [zval, zint, val_int]
private theorem zval_add (a b : Gauss) : zval (zadd a b) = zval a + zval b := by
  apply Complex.ext <;> simp [zval, zadd, val_add]
private theorem zval_mul (a b : Gauss) : zval (zmul a b) = zval a * zval b := by
  apply Complex.ext <;> simp [zval, zmul, val_mul, val_sub, val_add, Complex.mul_re, Complex.mul_im]
private theorem zval_sub (a b : Gauss) : zval (zsub a b) = zval a - zval b := by
  apply Complex.ext <;> simp [zval, zsub, val_sub]
private theorem zval_pow (z : Gauss) (n : ℕ) : zval (zpow z n) = zval z ^ n := by
  induction n with
  | zero => simp [zpow, zval_int]
  | succ n ih => change zval (zmul (zpow z n) z) = _; rw [zval_mul, ih, pow_succ]
private theorem val_zsq (z : Gauss) : val (zsq z) = ‖zval z‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [zsq, zval, val_add, val_mul, Complex.normSq_apply]

private theorem pc_zint : Primrec zint := pc_int.pair (Primrec.const (fracInt 0))
private theorem pc_zadd : Primrec₂ zadd :=
  (pc_add.comp (fst.comp fst) (fst.comp snd)).pair (pc_add.comp (snd.comp fst) (snd.comp snd))
private theorem pc_zsub : Primrec₂ zsub :=
  (pc_sub.comp (fst.comp fst) (fst.comp snd)).pair (pc_sub.comp (snd.comp fst) (snd.comp snd))
private theorem pc_zmul : Primrec₂ zmul := by
  have hrr : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.1) := pc_mul.comp (fst.comp fst) (fst.comp snd)
  have hii : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.2) := pc_mul.comp (snd.comp fst) (snd.comp snd)
  have hri : Primrec (fun d : Gauss × Gauss => fracMul d.1.1 d.2.2) := pc_mul.comp (fst.comp fst) (snd.comp snd)
  have hir : Primrec (fun d : Gauss × Gauss => fracMul d.1.2 d.2.1) := pc_mul.comp (snd.comp fst) (fst.comp snd)
  exact (pc_sub.comp hrr hii).pair (pc_add.comp hri hir)
private theorem pc_zpow : Primrec₂ zpow := by
  have hstep : Primrec₂ (fun (a : Gauss) (s : ℕ × Gauss) => zmul s.2 a) :=
    (pc_zmul.comp (snd.comp snd) fst).to₂
  exact Primrec.nat_rec (Primrec.const (zint 1)) hstep
private theorem pc_zsq : Primrec zsq :=
  pc_add.comp (pc_mul.comp fst fst) (pc_mul.comp snd snd)

private def evalP (a : List ℤ) (z : Gauss) : Gauss :=
  a.foldr (fun i acc => zadd (zint i) (zmul z acc)) (zint 0)

private def evalQ (t : List ℕ) (z : Gauss) : Gauss :=
  zsub (zint 1) (t.foldr (fun i acc => zadd (zpow z i) acc) (zint 0))

private theorem pc_evalP : Primrec₂ evalP :=
  (list_foldr fst (Primrec.const (zint 0))
    (pc_zadd.comp (pc_zint.comp (fst.comp snd))
      (pc_zmul.comp (snd.comp fst) (snd.comp snd))).to₂).to₂

private theorem pc_evalQ : Primrec₂ evalQ :=
  pc_zsub.comp (Primrec.const (zint 1))
    (list_foldr fst (Primrec.const (zint 0))
      (pc_zadd.comp (pc_zpow.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂)

private theorem zval_evalP (a : List ℤ) (z : Gauss) : zval (evalP a z) = p a (zval z) := by
  induction a with
  | nil => simp [evalP, zval_int, p, polynomialOfCoefficients]
  | cons i a ih =>
    change zval (zadd (zint i) (zmul z (evalP a z))) =
      (C i + X * polynomialOfCoefficients a).eval₂ (Int.castRingHom ℂ) (zval z)
    rw [zval_add, zval_int, zval_mul, ih]
    rw [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
    rfl

private theorem zval_evalQ (t : List ℕ) (z : Gauss) : zval (evalQ t z) = q t (zval z) := by
  have h (t : List ℕ) : zval (t.foldr (fun i acc => zadd (zpow z i) acc) (zint 0)) =
      (t.map (fun i => zval z ^ i)).sum := by
    induction t with
    | nil => simpa using zval_int 0
    | cons i t ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, zval_add, zval_pow, ih]
  rw [evalQ, zval_sub, zval_int, h, q]
  norm_num
private abbrev Input := (List ℤ × ℕ) × List ℕ
private abbrev Data := Gauss × Frac × Frac × Frac

private def valid (x : Input) (c : Data) : Prop :=
  let T := c.2.2.2
  let b := c.2.2.1
  let δ := c.2.1
  let w := c.1
  let tm := fracSub T δ
  let bp := fracAdd b (fracMul (fracInt (Int.ofNat x.2.sum)) δ)
  0 < val δ ∧ 0 < val b ∧ val T < 1 ∧
    0 < val tm ∧ val (zsq w) < val (fracPow tm 2) ∧
    val (zsq (evalP x.1.1 w)) < val (fracPow δ (2 * x.1.1.length)) ∧
    val (fracPow bp 2) < val (zsq (evalQ x.2 w)) ∧
    val (fracPow T (x.1.2 + 1)) < val (fracMul b (fracSub (fracInt 1) T))

private theorem pc_valid : PrimrecRel valid := by
  let D := Input × Data
  have ha : Primrec (fun d : D => d.1.1.1) := fst.comp (fst.comp fst)
  have hk : Primrec (fun d : D => d.1.1.2) := snd.comp (fst.comp fst)
  have ht : Primrec (fun d : D => d.1.2) := snd.comp fst
  have hw : Primrec (fun d : D => d.2.1) := fst.comp snd
  have hd : Primrec (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have hb : Primrec (fun d : D => d.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have hT : Primrec (fun d : D => d.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have htm := pc_sub.comp hT hd
  have hbp := pc_add.comp hb (pc_mul.comp (pc_int.comp
    (pc_nat.comp ((primrec_list_sum nat_add).comp ht))) hd)
  have h0 := (pc_lt.comp (Primrec.const (fracInt 0)) hd).and
    ((pc_lt.comp (Primrec.const (fracInt 0)) hb).and (pc_lt.comp hT (Primrec.const (fracInt 1))))
  have h1 := pc_lt.comp (Primrec.const (fracInt 0)) htm
  have h2 := pc_lt.comp (pc_zsq.comp hw) (pc_pow.comp htm (Primrec.const 2))
  have h3 := pc_lt.comp (pc_zsq.comp (pc_evalP.comp ha hw))
    (pc_pow.comp hd (nat_mul.comp (Primrec.const 2) (list_length.comp ha)))
  have h4 := pc_lt.comp (pc_pow.comp hbp (Primrec.const 2)) (pc_zsq.comp (pc_evalQ.comp ht hw))
  have h5 := pc_lt.comp (pc_pow.comp hT (Primrec.succ.comp hk))
    (pc_mul.comp hb (pc_sub.comp (Primrec.const (fracInt 1)) hT))
  refine (h0.and (h1.and (h2.and (h3.and (h4.and h5))))).of_eq ?_
  intro x
  simp only [valid, val_int, Int.cast_zero, Int.cast_one, and_assoc]

private theorem valid_iff_norm (x : Input) (c : Data) :
    valid x c ↔
      let T := val c.2.2.2
      let b := val c.2.2.1
      let δ := val c.2.1
      let w := zval c.1
      0 < δ ∧ 0 < b ∧ T < 1 ∧ ‖w‖ + δ < T ∧
        ‖p x.1.1 w‖ < δ ^ x.1.1.length ∧
        b + x.2.sum * δ < ‖q x.2 w‖ ∧ T ^ (x.1.2 + 1) < b * (1 - T) := by
  simp only [valid, val_add, val_sub, val_mul, val_pow, val_int, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast,
    val_zsq, zval_evalP, zval_evalQ, mul_comm 2 x.1.1.length, pow_mul]
  constructor
  · rintro ⟨hd, hb, ht, hm, hw, hp, hq, hf⟩
    have hwm := (sq_lt_sq₀ (norm_nonneg _) hm.le).1 hw
    have hpm := (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hd.le _)).1 hp
    have hqm := (sq_lt_sq₀ (add_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) hd.le)) (norm_nonneg _)).1 hq
    exact ⟨hd, hb, ht, by linarith, hpm, hqm, hf⟩
  · rintro ⟨hd, hb, ht, hw, hp, hq, hf⟩
    have hm : 0 < val c.2.2.2 - val c.2.1 := by
      have := norm_nonneg (zval c.1)
      linarith
    exact ⟨hd, hb, ht, hm, (sq_lt_sq₀ (norm_nonneg _) hm.le).2 (by linarith),
      (sq_lt_sq₀ (norm_nonneg _) (pow_nonneg hd.le _)).2 hp,
      (sq_lt_sq₀ (add_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) hd.le)) (norm_nonneg _)).2 hq, hf⟩

private theorem re_exists_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {r : α → β → Prop} (hr : PrimrecRel r) : REPred (fun x => ∃ c, r x c) := by
  obtain ⟨inst, hd⟩ := hr
  let search (x : α) (n : ℕ) : Bool :=
    Option.casesOn (decode (α := β) n) false (fun c => @decide (r x c) (inst (x, c)))
  have htest : Primrec₂ (fun (xn : α × ℕ) (c : β) =>
      @decide (r xn.1 c) (inst (xn.1, c))) :=
    (hd.comp ((fst.comp fst).pair snd)).to₂
  have hs : Primrec₂ search :=
    option_casesOn (Primrec.decode.comp snd) (Primrec.const false) htest
  have hsearch : Partrec (fun x => Nat.rfind fun i => Part.some (search x i)) :=
    Partrec.rfind hs.to_comp.partrec.to₂
  refine hsearch.dom_re.of_eq fun x => ?_
  constructor
  · intro hdom
    obtain ⟨n, hn, _⟩ := Nat.rfind_dom.mp hdom
    have h := Part.mem_some_iff.mp hn
    change true = search x n at h
    cases he : decode (α := β) n with
    | none =>
      unfold search at h
      rw [he] at h
      contradiction
    | some c =>
      unfold search at h
      rw [he] at h
      exact ⟨c, @of_decide_eq_true _ (inst (x, c)) h.symm⟩
  · rintro ⟨c, hc⟩
    apply Nat.rfind_dom.mpr
    refine ⟨encode c, ?_, fun {_} _ => Part.some_dom _⟩
    apply Part.mem_some_iff.mpr
    change true = search x (encode c)
    unfold search
    rw [encodek]
    exact (@decide_eq_true _ (inst (x, c)) hc).symm

private theorem re_valid : REPred (fun x : Input => ∃ c, valid x c) :=
  re_exists_primrec pc_valid

private theorem valid_sound (x : Input) (c : Data) (hc : valid x c) :
    ∃ z : ℂ, p x.1.1 z = 0 ∧ ‖z‖ < 1 ∧
      ‖z‖ ^ (x.1.2 + 1) < ‖q x.2 z‖ * (1 - ‖z‖) := by
  have hc' := (valid_iff_norm x c).1 hc
  exact norm_cert_sound hc'

private theorem valid_complete (x : Input) {z : ℂ} (hz : p x.1.1 z = 0)
    (hn : ‖z‖ < 1) (hf : ‖z‖ ^ (x.1.2 + 1) < ‖q x.2 z‖ * (1 - ‖z‖)) :
    ∃ c, valid x c := by
  obtain ⟨u, v, δ, b, T, hδ, hb, hT, hw, hp, hq, ht⟩ := cert_complete hz hn hf
  refine ⟨((rep u, rep v), rep δ, rep b, rep T), (valid_iff_norm _ _).2 ?_⟩
  have he : zval (rep u, rep v) = center u v := by
    apply Complex.ext <;> simp [zval, center, val_rep]
  simp only [he, val_rep]
  exact ⟨by exact_mod_cast hδ, by exact_mod_cast hb, by exact_mod_cast hT, hw, hp, hq, ht⟩

end OMA.PrefixCertificate
open OMA.PrefixCertificate in
theorem result : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
  change REPred (fun x : Input =>
    ∃ z : ℂ, p x.1.1 z = 0 ∧ ‖z‖ < 1 ∧
      ‖z‖ ^ (x.1.2 + 1) < ‖q x.2 z‖ * (1 - ‖z‖))
  refine re_valid.of_eq fun x => ?_
  constructor
  · rintro ⟨c, hc⟩
    exact valid_sound x c hc
  · rintro ⟨z, hz, hn, hf⟩
    exact valid_complete x hz hn hf

end Child2

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.main Child0.result Child1.result Child2.result
