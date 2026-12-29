import OMAStatements.S_mo_84271
import Mathlib

open Finset Filter
open scoped Topology

namespace MO84271
noncomputable section

def partCard (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

def logCentralizer (n : ℕ) (p : Nat.Partition n) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 (p.parts.count k), Real.log ((k : ℝ) * (a : ℝ))

def deltaTerm (n : ℕ) (p : Nat.Partition n) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 (p.parts.count k),
    Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)

namespace Part1

/-! ### 1. Positivity of partition count -/

theorem partCard_pos (n : ℕ) : 0 < partCard n :=
  Fintype.card_pos

/-! ### 2. Bijection between conjugacy classes of `S_n` and partitions of `n` -/

private def permPartition (n : ℕ) (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := by simpa [Fintype.card_fin] using σ.partition.parts_sum

private def conjClassesToPartition (n : ℕ) : OMA.S_mo_84271.Classes n → Nat.Partition n :=
  Quotient.lift (permPartition n) fun σ τ h => by
    have h' : σ.partition = τ.partition := Equiv.Perm.partition_eq_of_isConj.mp h
    exact Nat.Partition.ext (congrArg (fun q : (Fintype.card (Fin n)).Partition => q.parts) h')

private lemma conjClassesToPartition_injective (n : ℕ) :
    Function.Injective (conjClassesToPartition n) := by
  intro c₁ c₂ h
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep c₁
  obtain ⟨τ, rfl⟩ := ConjClasses.exists_rep c₂
  have hparts : σ.partition.parts = τ.partition.parts :=
    congrArg (fun q : Nat.Partition n => q.parts) h
  have hpart : σ.partition = τ.partition := Nat.Partition.ext hparts
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr hpart)

private lemma conjClassesToPartition_surjective (n : ℕ) :
    Function.Surjective (conjClassesToPartition n) := by
  intro p
  let m : Multiset ℕ := p.parts.filter (fun k => 2 ≤ k)
  have hsplit : m + p.parts.filter (fun k => ¬ 2 ≤ k) = p.parts :=
    Multiset.filter_add_not (fun k => 2 ≤ k) p.parts
  have hm_sum : m.sum ≤ Fintype.card (Fin n) := by
    have hsum := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, p.parts_sum] at hsum
    rw [Fintype.card_fin]
    omega
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hm_sum, hm_ge2⟩
  refine ⟨ConjClasses.mk σ, Nat.Partition.ext ?_⟩
  change σ.cycleType + Multiset.replicate (Fintype.card (Fin n) - σ.support.card) 1 = p.parts
  have hones : p.parts.filter (fun k => ¬ 2 ≤ k) =
      Multiset.replicate (p.parts.filter (fun k => ¬ 2 ≤ k)).card 1 := by
    rw [Multiset.eq_replicate_card]
    intro x hx
    have hx1 : 0 < x := p.parts_pos (Multiset.mem_filter.mp hx).1
    have hx2 : ¬ 2 ≤ x := (Multiset.mem_filter.mp hx).2
    omega
  have hcard : (p.parts.filter (fun k => ¬ 2 ≤ k)).card =
      Fintype.card (Fin n) - σ.support.card := by
    have hsum := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, p.parts_sum, hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    have hsup : σ.support.card = m.sum := by
      rw [← Equiv.Perm.sum_cycleType, hσ]
    rw [Fintype.card_fin, hsup]
    omega
  rw [← hsplit, hones, hcard, hσ]

def conjClassesEquivPartition (n : ℕ) : OMA.S_mo_84271.Classes n ≃ Nat.Partition n :=
  Equiv.ofBijective (conjClassesToPartition n)
    ⟨conjClassesToPartition_injective n, conjClassesToPartition_surjective n⟩

/-! ### 3. Logarithm of centralizer size -/

private lemma prod_Icc_eq_factorial (m : ℕ) :
    ∏ a ∈ Finset.Icc 1 m, a = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos m), ih, Nat.factorial_succ, mul_comm]

private lemma prod_Icc_mul (k m : ℕ) :
    ∏ a ∈ Finset.Icc 1 m, (k * a) = k ^ m * m.factorial := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
    prod_Icc_eq_factorial]

private lemma centralizer_prod_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ k ∈ Finset.Icc 1 n,
      (k ^ ((conjClassesEquivPartition n (ConjClasses.mk σ)).parts.count k) *
        ((conjClassesEquivPartition n (ConjClasses.mk σ)).parts.count k).factorial)) =
    (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
      (∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial) := by
  set p := conjClassesEquivPartition n (ConjClasses.mk σ) with hp_def
  have hparts : p.parts = σ.cycleType + Multiset.replicate (n - σ.cycleType.sum) 1 := by
    change σ.cycleType + Multiset.replicate (Fintype.card (Fin n) - σ.support.card) 1 = _
    rw [Fintype.card_fin, Equiv.Perm.sum_cycleType]
  cases n with
  | zero =>
    have hct : σ.cycleType = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      have h2 : 2 ≤ a := Equiv.Perm.two_le_of_mem_cycleType ha
      have hle : a ≤ σ.cycleType.sum := Multiset.le_sum_of_mem ha
      have hsum0 : σ.cycleType.sum ≤ 0 := by
        rw [Equiv.Perm.sum_cycleType]
        simpa using σ.support.card_le_univ
      omega
    simp [hct]
  | succ m =>
    have hIcc : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 (m + 1) := by simp
    have hcount1 : p.parts.count 1 = m + 1 - σ.cycleType.sum := by
      rw [hparts, Multiset.count_add, Multiset.count_replicate_self]
      have h1notct : (1 : ℕ) ∉ σ.cycleType := fun h => by
        have := Equiv.Perm.two_le_of_mem_cycleType h
        omega
      rw [Multiset.count_eq_zero_of_notMem h1notct, zero_add]
    have hcount_ge2 : ∀ k ∈ Finset.Icc 2 (m + 1), p.parts.count k = σ.cycleType.count k := by
      intro k hk
      have hk1 : 1 ≠ k := by
        simp only [Finset.mem_Icc] at hk
        omega
      rw [hparts, Multiset.count_add, Multiset.count_replicate, if_neg hk1, add_zero]
    have hsub : σ.cycleType.toFinset ⊆ Finset.Icc 2 (m + 1) := by
      intro k hk
      rw [Multiset.mem_toFinset] at hk
      rw [Finset.mem_Icc]
      refine ⟨Equiv.Perm.two_le_of_mem_cycleType hk, ?_⟩
      calc k ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hk
        _ = σ.support.card := Equiv.Perm.sum_cycleType σ
        _ ≤ Fintype.card (Fin (m + 1)) := σ.support.card_le_univ
        _ = m + 1 := Fintype.card_fin (m + 1)
    rw [hIcc, Finset.prod_insert h1not, hcount1, one_pow, one_mul]
    rw [Finset.prod_congr rfl (fun k hk => by rw [hcount_ge2 k hk])]
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 1
    congr 1
    · rw [← Finset.prod_subset hsub (fun k _ hk => by
        rw [Multiset.mem_toFinset] at hk
        rw [Multiset.count_eq_zero_of_notMem hk, pow_zero])]
      exact (Finset.prod_multiset_count σ.cycleType).symm
    · rw [← Finset.prod_subset hsub (fun k _ hk => by
        rw [Multiset.mem_toFinset] at hk
        rw [Multiset.count_eq_zero_of_notMem hk, Nat.factorial_zero])]

theorem log_centralizer_eq (n : ℕ) (c : OMA.S_mo_84271.Classes n) :
    Real.log ((n.factorial : ℝ) / (OMA.S_mo_84271.classSize c : ℝ)) =
      logCentralizer n (conjClassesEquivPartition n c) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep c
  set p := conjClassesEquivPartition n (ConjClasses.mk σ) with hp_def
  set Z : ℕ := ∏ k ∈ Finset.Icc 1 n, (k ^ (p.parts.count k) * (p.parts.count k).factorial)
  have hclass : OMA.S_mo_84271.classSize (ConjClasses.mk σ) =
      Nat.card {τ : Equiv.Perm (Fin n) | IsConj σ τ} := by
    unfold OMA.S_mo_84271.classSize
    refine Nat.card_congr (Equiv.subtypeEquivRight fun τ => ?_)
    simp only [ConjClasses.mk_eq_mk_iff_isConj, Set.mem_ofPred_eq, isConj_comm]
  have hZ_centralizer : Z = (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
      (∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial) :=
    centralizer_prod_eq n σ
  have hmul_nat : OMA.S_mo_84271.classSize (ConjClasses.mk σ) * Z = n.factorial := by
    rw [hclass, hZ_centralizer]
    simpa [Fintype.card_fin] using Equiv.Perm.card_isConj_mul_eq σ
  have hclass_pos : 0 < OMA.S_mo_84271.classSize (ConjClasses.mk σ) := by
    unfold OMA.S_mo_84271.classSize
    have : Nonempty {τ : Equiv.Perm (Fin n) // ConjClasses.mk τ = ConjClasses.mk σ} :=
      ⟨⟨σ, rfl⟩⟩
    exact Nat.card_pos
  have hclass_ne : (OMA.S_mo_84271.classSize (ConjClasses.mk σ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hclass_pos.ne'
  have hdiv : (n.factorial : ℝ) / (OMA.S_mo_84271.classSize (ConjClasses.mk σ) : ℝ) = (Z : ℝ) := by
    rw [div_eq_iff hclass_ne]
    exact_mod_cast (mul_comm _ _).trans hmul_nat |>.symm
  rw [hdiv]
  have hZ_eq : (Z : ℝ) = ∏ k ∈ Finset.Icc 1 n,
      ∏ a ∈ Finset.Icc 1 (p.parts.count k), ((k : ℝ) * (a : ℝ)) := by
    have hZ_nat : Z = ∏ k ∈ Finset.Icc 1 n, ∏ a ∈ Finset.Icc 1 (p.parts.count k), (k * a) := by
      refine Finset.prod_congr rfl fun k _ => (prod_Icc_mul k (p.parts.count k)).symm
    rw [hZ_nat]
    push_cast
    rfl
  rw [hZ_eq, Real.log_prod]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Real.log_prod]
    intro a ha
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  · intro k hk
    refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))

/-! ### 4. Splitting `logCentralizer` into main term and `deltaTerm` -/

private lemma sum_count_Icc_eq_card (n : ℕ) (p : Nat.Partition n) :
    ∑ k ∈ Finset.Icc 1 n, p.parts.count k = p.parts.card := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro k hk
    rw [Multiset.mem_toFinset] at hk
    rw [Finset.mem_Icc]
    exact ⟨p.parts_pos hk, Nat.Partition.le_of_mem_parts hk⟩
  rw [← Finset.sum_subset hsub (fun k _ hk => by
    rw [Multiset.mem_toFinset] at hk
    exact Multiset.count_eq_zero_of_notMem hk)]
  exact Multiset.toFinset_sum_count_eq p.parts

theorem logCentralizer_eq_parts_add_delta (n : ℕ) (hn : 2 ≤ n) (p : Nat.Partition n) :
    logCentralizer n p =
      (p.parts.card : ℝ) * Real.log (OMA.S_mo_84271.scale n) + deltaTerm n p := by
  have hscale_pos : 0 < OMA.S_mo_84271.scale n := by
    unfold OMA.S_mo_84271.scale
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  have hscale_ne : OMA.S_mo_84271.scale n ≠ 0 := hscale_pos.ne'
  have hdelta : deltaTerm n p =
      logCentralizer n p -
        ∑ k ∈ Finset.Icc 1 n, ∑ _a ∈ Finset.Icc 1 (p.parts.count k),
          Real.log (OMA.S_mo_84271.scale n) := by
    unfold deltaTerm logCentralizer
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hka_ne : (k : ℝ) * (a : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    exact Real.log_div hka_ne hscale_ne
  have hsum_const :
      ∑ k ∈ Finset.Icc 1 n, ∑ _a ∈ Finset.Icc 1 (p.parts.count k),
        Real.log (OMA.S_mo_84271.scale n) =
      (p.parts.card : ℝ) * Real.log (OMA.S_mo_84271.scale n) := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_count_Icc_eq_card n p]
  linarith

/-! ### 5, 6, 7. Exact partition counts with prescribed parts -/

private lemma card_multiset_le (n : ℕ) (m : Multiset ℕ) (hm : ∀ j ∈ m, 1 ≤ j) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => m ≤ p.parts)).card =
      if m.sum ≤ n then partCard (n - m.sum) else 0 := by
  split_ifs with hle
  · have heq : ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => m ≤ p.parts)).card =
        Fintype.card {p : Nat.Partition n // m ≤ p.parts} := by
      rw [Fintype.card_subtype]
    rw [heq, partCard]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun p =>
          { parts := p.1.parts - m
            parts_pos := fun {i} hi =>
              p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
            parts_sum := by
              have hadd := congrArg Multiset.sum (tsub_add_cancel_of_le p.2)
              rw [Multiset.sum_add, p.1.parts_sum] at hadd
              omega }
        invFun := fun q =>
          ⟨{ parts := q.parts + m
             parts_pos := fun {i} hi => by
               rcases Multiset.mem_add.mp hi with hi | hi
               · exact q.parts_pos hi
               · exact hm i hi
             parts_sum := by
               rw [Multiset.sum_add, q.parts_sum, Nat.sub_add_cancel hle] },
           Multiset.le_add_left m q.parts⟩
        left_inv := fun p => Subtype.ext (Nat.Partition.ext (tsub_add_cancel_of_le p.2))
        right_inv := fun q => Nat.Partition.ext (add_tsub_cancel_right q.parts m) }
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have hadd := congrArg Multiset.sum (tsub_add_cancel_of_le hp)
    rw [Multiset.sum_add, p.parts_sum] at hadd
    omega

theorem card_count_ge (n k a : ℕ) (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
      if k * a ≤ n then partCard (n - k * a) else 0 := by
  let m : Multiset ℕ := Multiset.replicate a k
  have hm : ∀ j ∈ m, 1 ≤ j := fun j hj => by
    rw [Multiset.eq_of_mem_replicate hj]
    exact hk
  have hsum : m.sum = k * a := by
    simp [m, mul_comm]
  have hfilt : (Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => m ≤ p.parts) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]
    constructor
    · intro h
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x = k
      · subst hx; simpa using h
      · rw [Multiset.count_replicate, if_neg (Ne.symm hx)]; exact Nat.zero_le _
    · intro h
      have h' := Multiset.le_iff_count.mp h k
      simpa using h'
  rw [hfilt, card_multiset_le n m hm, hsum]

theorem card_count_ge_two (n j k a b : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) :
    ((Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k)).card =
      if j * a + k * b ≤ n then partCard (n - j * a - k * b) else 0 := by
  let m : Multiset ℕ := Multiset.replicate a j + Multiset.replicate b k
  have hm : ∀ x ∈ m, 1 ≤ x := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]; exact hj
    · rw [Multiset.eq_of_mem_replicate hx]; exact hk
  have hsum : m.sum = j * a + k * b := by
    simp [m, mul_comm]
  have hfilt : (Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => m ≤ p.parts) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, m]
    constructor
    · rintro ⟨ha, hb⟩
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_add]
      by_cases hxj : x = j
      · subst hxj
        rw [Multiset.count_replicate_self, Multiset.count_replicate, if_neg (Ne.symm hjk), add_zero]
        exact ha
      · by_cases hxk : x = k
        · subst hxk
          rw [Multiset.count_replicate, if_neg hjk, Multiset.count_replicate_self, zero_add]
          exact hb
        · rw [Multiset.count_replicate, if_neg (Ne.symm hxj),
            Multiset.count_replicate, if_neg (Ne.symm hxk)]
          exact Nat.zero_le _
    · intro h
      have hj' := Multiset.le_iff_count.mp h j
      have hk' := Multiset.le_iff_count.mp h k
      rw [Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_replicate, if_neg (Ne.symm hjk), add_zero] at hj'
      rw [Multiset.count_add, Multiset.count_replicate, if_neg hjk,
        Multiset.count_replicate_self, zero_add] at hk'
      exact ⟨hj', hk'⟩
  rw [hfilt, card_multiset_le n m hm, hsum, Nat.sub_add_eq]

theorem card_parts_subset (n : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, 1 ≤ j) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ S, j ∈ p.parts)).card =
      if S.sum id ≤ n then partCard (n - S.sum id) else 0 := by
  have hfilt : (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ S, j ∈ p.parts) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => S.val ≤ p.parts) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Multiset.le_iff_subset S.nodup]
    rfl
  have hSsum : S.val.sum = S.sum id := by
    rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
  rw [hfilt, card_multiset_le n S.val hS, hSsum]

/-! ### 8. Conjugate partition identity via Young diagrams -/

private lemma cellsOfRowLens_card (w : List ℕ) :
    (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a ws ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint, Finset.card_product,
      Finset.card_singleton, one_mul, Finset.card_range, Finset.card_map, ih, List.sum_cons]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_product, Finset.mem_singleton] at hc1
    simp only [Finset.mem_map] at hc2
    obtain ⟨⟨i, j⟩, _, hEq⟩ := hc2
    change (i + 1, j) = c at hEq
    have hfst : i + 1 = c.1 := congrArg Prod.fst hEq
    omega

private lemma youngDiagram_card_eq_sum_rowLens (μ : YoungDiagram) :
    μ.card = μ.rowLens.sum := by
  have h := congrArg YoungDiagram.card (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := μ))
  rw [← h]
  exact cellsOfRowLens_card μ.rowLens

private lemma youngDiagram_card_transpose (μ : YoungDiagram) :
    μ.transpose.card = μ.card := by
  simp [YoungDiagram.card, YoungDiagram.transpose]

private def toYoung {n : ℕ} (p : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE

private lemma toYoung_rowLens {n : ℕ} (p : Nat.Partition n) :
    (toYoung p).rowLens = p.parts.sort (· ≥ ·) := by
  refine YoungDiagram.rowLens_ofRowLens_eq_self fun x hx => ?_
  rw [Multiset.mem_sort] at hx
  exact p.parts_pos hx

private lemma toYoung_card {n : ℕ} (p : Nat.Partition n) :
    (toYoung p).card = n := by
  rw [youngDiagram_card_eq_sum_rowLens, toYoung_rowLens, ← Multiset.sum_coe,
    Multiset.sort_eq, p.parts_sum]

private def ofYoung {n : ℕ} (μ : YoungDiagram) (hμ : μ.card = n) : Nat.Partition n where
  parts := (μ.rowLens : Multiset ℕ)
  parts_pos := fun {i} hi => μ.pos_of_mem_rowLens i (Multiset.mem_coe.mp hi)
  parts_sum := by rw [Multiset.sum_coe, ← youngDiagram_card_eq_sum_rowLens, hμ]

private lemma toYoung_ofYoung {n : ℕ} (μ : YoungDiagram) (hμ : μ.card = n) :
    toYoung (ofYoung μ hμ) = μ := by
  unfold toYoung ofYoung
  have hsort : ((μ.rowLens : Multiset ℕ).sort (· ≥ ·)) = μ.rowLens := by
    have hperm : ((μ.rowLens : Multiset ℕ).sort (· ≥ ·)).Perm μ.rowLens :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
    exact hperm.eq_of_sortedGE (Multiset.pairwise_sort _ _).sortedGE μ.rowLens_sorted
  have hof : ∀ (w₁ w₂ : List ℕ) (h₁ : w₁.SortedGE) (h₂ : w₂.SortedGE),
      w₁ = w₂ → YoungDiagram.ofRowLens w₁ h₁ = YoungDiagram.ofRowLens w₂ h₂ := by
    rintro w _ h₁ h₂ rfl
    rfl
  exact (hof _ _ _ μ.rowLens_sorted hsort).trans YoungDiagram.ofRowLens_to_rowLens_eq_self

private def conjPartition {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  ofYoung (toYoung p).transpose (by rw [youngDiagram_card_transpose, toYoung_card])

private lemma conjPartition_involutive {n : ℕ} (p : Nat.Partition n) :
    conjPartition (conjPartition p) = p := by
  unfold conjPartition
  have h : toYoung (ofYoung (toYoung p).transpose
      (by rw [youngDiagram_card_transpose, toYoung_card])) = (toYoung p).transpose :=
    toYoung_ofYoung _ _
  apply Nat.Partition.ext
  change ((toYoung (ofYoung (toYoung p).transpose _)).transpose.rowLens : Multiset ℕ) = p.parts
  rw [h, YoungDiagram.transpose_transpose, toYoung_rowLens, Multiset.sort_eq]

private lemma forall_mem_rowLens_le_iff (μ : YoungDiagram) (k : ℕ) :
    (∀ j ∈ μ.rowLens, j ≤ k) ↔ μ.rowLen 0 ≤ k := by
  constructor
  · intro h
    by_cases h0 : μ.rowLen 0 = 0
    · omega
    · have h00 : (0, 0) ∈ μ := μ.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)
      have hcol : 0 < μ.colLen 0 := μ.mem_iff_lt_colLen.mp h00
      have hmem : μ.rowLen 0 ∈ μ.rowLens := by
        rw [YoungDiagram.rowLens, List.mem_map]
        exact ⟨0, List.mem_range.mpr hcol, rfl⟩
      exact h _ hmem
  · intro h j hj
    rw [YoungDiagram.rowLens, List.mem_map] at hj
    obtain ⟨i, _, rfl⟩ := hj
    exact (μ.rowLen_anti 0 i (Nat.zero_le i)).trans h

private lemma conjPartition_card_le_iff {n k : ℕ} (p : Nat.Partition n) :
    (conjPartition p).parts.card ≤ k ↔ ∀ j ∈ p.parts, j ≤ k := by
  have h1 : (conjPartition p).parts.card = (toYoung p).rowLen 0 := by
    change ((toYoung p).transpose.rowLens : Multiset ℕ).card = (toYoung p).rowLen 0
    rw [Multiset.coe_card, YoungDiagram.length_rowLens, YoungDiagram.colLen_transpose]
  have h2 : (∀ j ∈ p.parts, j ≤ k) ↔ (∀ j ∈ (toYoung p).rowLens, j ≤ k) := by
    rw [toYoung_rowLens]
    simp only [Multiset.mem_sort]
  rw [h1, h2, forall_mem_rowLens_le_iff]

theorem card_parts_card_le_eq (n k : ℕ) :
    ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ k)).card =
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, j ≤ k)).card := by
  refine Finset.card_bij (fun p _ => conjPartition p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← conjPartition_card_le_iff, conjPartition_involutive]
    exact hp
  · intro p₁ _ p₂ _ h
    have h' := congrArg conjPartition h
    rwa [conjPartition_involutive, conjPartition_involutive] at h'
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨conjPartition q, ?_, conjPartition_involutive q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (conjPartition_card_le_iff q).mpr hq

end Part1

namespace Part2

/-! ### Section 1: Elementary Real & Complex Analytic Helpers -/

private lemma exp_neg_le_div_pow (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ ((m : ℝ) / x) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : x / (m : ℝ) ≤ Real.exp (x / (m : ℝ)) := by
    have := Real.add_one_le_exp (x / (m : ℝ))
    linarith
  have h2 : (x / (m : ℝ)) ^ m ≤ (Real.exp (x / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have h3 : (Real.exp (x / (m : ℝ))) ^ m = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [h3] at h2
  rw [Real.exp_neg]
  have hx_div_pos : 0 < (x / (m : ℝ)) ^ m := by positivity
  calc (Real.exp x)⁻¹ ≤ ((x / (m : ℝ)) ^ m)⁻¹ := inv_anti₀ hx_div_pos h2
    _ = ((m : ℝ) / x) ^ m := by rw [← inv_pow, inv_div]

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t :=
  ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)

private lemma exp_add_exp_neg_sub_two_ge_sq {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  have h1_mono : MonotoneOn (fun t : ℝ => Real.exp t - Real.exp (-t) - 2 * t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have hd : HasDerivAt (fun u : ℝ => Real.exp u - Real.exp (-u) - 2 * u)
          (Real.exp t + Real.exp (-t) - 2) t := by
        have h1 := Real.hasDerivAt_exp t
        have h2 := hasDerivAt_exp_neg t
        have h3 : HasDerivAt (fun u : ℝ => 2 * u) 2 t :=
          ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
        exact ((h1.sub h2).sub h3).congr_deriv (by ring)
      rw [hd.deriv]
      have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
      have hmul : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have hsq1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsq2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith
  have h1_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp t - Real.exp (-t) - 2 * t := by
    intro t ht
    have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have := h1_mono hmem0 ht ht
    simpa using this
  have h2_mono : MonotoneOn (fun t : ℝ => Real.exp t + Real.exp (-t) - 2 - t ^ 2) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t ht
      have hd : HasDerivAt (fun u : ℝ => Real.exp u + Real.exp (-u) - 2 - u ^ 2)
          (Real.exp t - Real.exp (-t) - 2 * t) t := by
        have h1 := Real.hasDerivAt_exp t
        have h2 := hasDerivAt_exp_neg t
        have h3 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t :=
          (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
        exact (((h1.add h2).sub (hasDerivAt_const t (2 : ℝ))).sub h3).congr_deriv (by ring)
      rw [hd.deriv]
      exact h1_nonneg t (le_of_lt (by simpa [interior_Ici] using ht))
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have := h2_mono hmem0 hx hx
  simp only [Real.exp_zero, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at this
  linarith

private lemma exp_add_exp_neg_sub_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x + Real.exp (-x) - 2 ≤ x ^ 2 + x ^ 4 / 2 := by
  have h4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 12 - (Real.exp t + Real.exp (-t)) := by
    intro t ⟨ht0, ht1⟩
    have he1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht1
    have he2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have h3_mono : MonotoneOn (fun t : ℝ => 12 * t - (Real.exp t - Real.exp (-t))) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => 12 * u - (Real.exp u - Real.exp (-u)))
        (12 - (Real.exp t + Real.exp (-t))) t := by
      have h1 : HasDerivAt (fun u : ℝ => 12 * u) 12 t :=
        ((hasDerivAt_id t).const_mul (12 : ℝ)).congr_deriv (by ring)
      have h2 := Real.hasDerivAt_exp t
      have h3 := hasDerivAt_exp_neg t
      exact (h1.sub (h2.sub h3)).congr_deriv (by ring)
    rw [hd.deriv]
    exact h4 t (interior_subset ht)
  have h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 12 * t - (Real.exp t - Real.exp (-t)) := by
    intro t ht
    have := h3_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [mul_zero, Real.exp_zero, neg_zero, sub_self] at this
    linarith
  have h2_mono : MonotoneOn (fun t : ℝ => 6 * t ^ 2 - (Real.exp t + Real.exp (-t) - 2)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => 6 * u ^ 2 - (Real.exp u + Real.exp (-u) - 2))
        (12 * t - (Real.exp t - Real.exp (-t))) t := by
      have h1 : HasDerivAt (fun u : ℝ => 6 * u ^ 2) (12 * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (6 : ℝ)).congr_deriv (by norm_num; ring)
      have h2 := Real.hasDerivAt_exp t
      have h3 := hasDerivAt_exp_neg t
      exact (h1.sub ((h2.add h3).sub (hasDerivAt_const t (2 : ℝ)))).congr_deriv (by ring)
    rw [hd.deriv]
    exact h3 t (interior_subset ht)
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 6 * t ^ 2 - (Real.exp t + Real.exp (-t) - 2) := by
    intro t ht
    have := h2_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, neg_zero] at this
    linarith
  have h1_mono : MonotoneOn (fun t : ℝ => 2 * t ^ 3 - (Real.exp t - Real.exp (-t) - 2 * t)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => 2 * u ^ 3 - (Real.exp u - Real.exp (-u) - 2 * u))
        (6 * t ^ 2 - (Real.exp t + Real.exp (-t) - 2)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 2 * u ^ 3) (6 * t ^ 2) t :=
        ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).congr_deriv (by norm_num; ring)
      have h2 := Real.hasDerivAt_exp t
      have h3 := hasDerivAt_exp_neg t
      have h4' : HasDerivAt (fun u : ℝ => 2 * u) 2 t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact (h1.sub ((h2.sub h3).sub h4')).congr_deriv (by ring)
    rw [hd.deriv]
    exact h2 t (interior_subset ht)
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 * t ^ 3 - (Real.exp t - Real.exp (-t) - 2 * t) := by
    intro t ht
    have := h1_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, neg_zero, sub_self] at this
    linarith
  have h0_mono : MonotoneOn (fun t : ℝ => t ^ 4 / 2 - (Real.exp t + Real.exp (-t) - 2 - t ^ 2)) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => u ^ 4 / 2 - (Real.exp u + Real.exp (-u) - 2 - u ^ 2))
        (2 * t ^ 3 - (Real.exp t - Real.exp (-t) - 2 * t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => u ^ 4 / 2) (2 * t ^ 3) t :=
        ((hasDerivAt_pow 4 t).div_const (2 : ℝ)).congr_deriv (by norm_num; ring)
      have h2 := Real.hasDerivAt_exp t
      have h3 := hasDerivAt_exp_neg t
      have h4' : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
      exact (h1.sub (((h2.add h3).sub (hasDerivAt_const t (2 : ℝ))).sub h4')).congr_deriv (by ring)
    rw [hd.deriv]
    exact h1 t (interior_subset ht)
  have := h0_mono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    neg_zero, sub_zero] at this
  linarith

private lemma exp_neg_div_one_sub_sq_eq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 = (Real.exp x + Real.exp (-x) - 2)⁻¹ := by
  have hne1 : 1 - Real.exp (-x) ≠ 0 := by
    have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hne2 : Real.exp x + Real.exp (-x) - 2 ≠ 0 := by
    have := exp_add_exp_neg_sub_two_ge_sq hx.le
    nlinarith
  rw [div_eq_iff (pow_ne_zero 2 hne1), inv_mul_eq_div, eq_div_iff hne2]
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [sq (1 - Real.exp (-x)), sq (Real.exp (-x))]

private lemma exp_neg_div_one_sub_sq_le_inv_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ≤ 1 / x ^ 2 := by
  rw [exp_neg_div_one_sub_sq_eq hx, one_div]
  exact inv_anti₀ (sq_pos_of_pos hx) (exp_add_exp_neg_sub_two_ge_sq hx.le)

private lemma inv_sq_sub_exp_neg_div_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 / x ^ 2 - Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ≤ 1 := by
  rw [exp_neg_div_one_sub_sq_eq hx0, one_div]
  set D := Real.exp x + Real.exp (-x) - 2
  have hD_ge : x ^ 2 ≤ D := exp_add_exp_neg_sub_two_ge_sq hx0.le
  have hD_le : D ≤ x ^ 2 + x ^ 4 / 2 := exp_add_exp_neg_sub_two_le hx0.le hx1
  have hD_pos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hx0) hD_ge
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hdiff : (x ^ 2)⁻¹ - D⁻¹ = (D - x ^ 2) / (x ^ 2 * D) := by
    field_simp
  rw [hdiff, div_le_iff₀ (mul_pos hx2_pos hD_pos)]
  nlinarith [sq_nonneg x]

private lemma exp_neg_div_one_sub_sq_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 / (2 * x ^ 2) ≤ Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 := by
  rw [exp_neg_div_one_sub_sq_eq hx0, one_div]
  have hD_le : Real.exp x + Real.exp (-x) - 2 ≤ 2 * x ^ 2 := by
    have h1 := exp_add_exp_neg_sub_two_le hx0.le hx1
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have h2 : x ^ 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x]
  have hD_pos : 0 < Real.exp x + Real.exp (-x) - 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hx0) (exp_add_exp_neg_sub_two_ge_sq hx0.le)
  exact inv_anti₀ hD_pos hD_le

private lemma mul_exp_neg_div_one_sub_le_one {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-x) / (1 - Real.exp (-x)) ≤ 1 := by
  have hden : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_le_one hden]
  have h1 := Real.add_one_le_exp x
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 : (x + 1) * Real.exp (-x) ≤ 1 := by
    calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := hmul
  linarith

private lemma one_sub_exp_neg_ge_half {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))
  linarith

private lemma one_sub_exp_neg_ge_half_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have hpos : 0 < 1 + x := by linarith
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    have : 1 - x / 2 = (2 - x) / 2 := by ring
    rw [this, inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

private lemma hasDerivAt_exp_I_mul (u : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u := by
  have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
  simpa [mul_comm] using hlin.cexp

private lemma norm_exp_I_mul_sub_one_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * t) - 1‖ ≤ t := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (u : ℂ))) u :=
    fun u _ => hasDerivAt_exp_I_mul u
  have hint : IntervalIntegrable (fun u : ℝ => Complex.I * Complex.exp (Complex.I * u))
      MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have heq : Complex.exp (Complex.I * t) - 1 =
      ∫ u in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * u) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa using this.symm
  rw [heq]
  calc ‖∫ u in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * u)‖
      ≤ 1 * |t - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u _
        rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    _ = t := by rw [one_mul, sub_zero, abs_of_nonneg ht]

private lemma norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1‖ ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact norm_exp_I_mul_sub_one_le_of_nonneg ht
  · have h := norm_exp_I_mul_sub_one_le_of_nonneg (neg_nonneg.mpr ht)
    rw [abs_of_nonpos ht]
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1) =
        Complex.exp (Complex.I * t) - 1 := by
      simp [← Complex.exp_conj, Complex.conj_ofReal]
    rw [← hconj, RCLike.norm_conj]
    exact h

private lemma norm_exp_I_mul_sub_one_sub_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ t ^ 2 / 2 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ))
        (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) u := by
    intro u _
    have h1' : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
    have hcomb := ((hasDerivAt_exp_I_mul u).sub (hasDerivAt_const u (1 : ℂ))).sub h1'
    have hval : Complex.I * Complex.exp (Complex.I * (u : ℂ)) - 0 - Complex.I =
        Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by ring
    rwa [hval] at hcomb
  have hint : IntervalIntegrable (fun u : ℝ => Complex.I * (Complex.exp (Complex.I * u) - 1))
      MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have heq : Complex.exp (Complex.I * t) - 1 - Complex.I * t =
      ∫ u in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * u) - 1) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa using this.symm
  rw [heq]
  calc ‖∫ u in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * u) - 1)‖
      ≤ ∫ u in (0 : ℝ)..t, u := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht
        · exact Filter.Eventually.of_forall fun u hu => by
            rw [norm_mul, Complex.norm_I, one_mul]
            exact norm_exp_I_mul_sub_one_le_of_nonneg hu.1.le
        · exact Continuous.intervalIntegrable continuous_id 0 t
    _ = t ^ 2 / 2 := by simp

private lemma norm_exp_I_mul_sub_one_sub_le (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ t ^ 2 / 2 := by
  rcases le_total 0 t with ht | ht
  · exact norm_exp_I_mul_sub_one_sub_le_of_nonneg ht
  · have h := norm_exp_I_mul_sub_one_sub_le_of_nonneg (neg_nonneg.mpr ht)
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1 - Complex.I * ((-t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * t) - 1 - Complex.I * t := by
      simp [← Complex.exp_conj, Complex.conj_ofReal, sub_eq_add_neg]
    rw [← hconj, RCLike.norm_conj]
    simpa using h

private lemma norm_exp_I_mul_taylor2_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2‖ ≤ t ^ 3 / 6 := by
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) - 1 - Complex.I * (x : ℂ) + (x : ℂ) ^ 2 / 2)
        (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
    have h3 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2 / 2) (u : ℂ) u :=
      (((Complex.ofRealCLM.hasDerivAt (x := u)).pow 2).div_const (2 : ℂ)).congr_deriv (by simp)
    have hcomb := (((hasDerivAt_exp_I_mul u).sub (hasDerivAt_const u (1 : ℂ))).sub h1).add h3
    exact hcomb.congr_deriv (by ring_nf; rw [Complex.I_sq]; ring)
  have hint : IntervalIntegrable
      (fun u : ℝ => Complex.I * (Complex.exp (Complex.I * u) - 1 - Complex.I * u))
      MeasureTheory.volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have heq : Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2 =
      ∫ u in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * u) - 1 - Complex.I * u) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa using this.symm
  rw [heq]
  calc ‖∫ u in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * u) - 1 - Complex.I * u)‖
      ≤ ∫ u in (0 : ℝ)..t, u ^ 2 / 2 := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht
        · exact Filter.Eventually.of_forall fun u hu => by
            rw [norm_mul, Complex.norm_I, one_mul]
            exact norm_exp_I_mul_sub_one_sub_le_of_nonneg hu.1.le
        · exact Continuous.intervalIntegrable (by fun_prop) 0 t
    _ = t ^ 3 / 6 := by
        rw [intervalIntegral.integral_div, integral_pow]
        ring

private lemma norm_exp_I_mul_taylor2_le (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2‖ ≤ |t| ^ 3 / 6 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact norm_exp_I_mul_taylor2_le_of_nonneg ht
  · have h := norm_exp_I_mul_taylor2_le_of_nonneg (neg_nonneg.mpr ht)
    rw [abs_of_nonpos ht]
    have hconj : starRingEnd ℂ
        (Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) - 1 - Complex.I * ((-t : ℝ) : ℂ) +
          ((-t : ℝ) : ℂ) ^ 2 / 2) =
        Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2 := by
      simp [← Complex.exp_conj, Complex.conj_ofReal, sub_eq_add_neg, map_ofNat]
    rw [← hconj, RCLike.norm_conj]
    exact h

private lemma norm_log_one_sub_inv_taylor2_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)⁻¹ - (w + w ^ 2 / 2)‖ ≤ ‖w‖ ^ 3 := by
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have h := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 2 hw1
  have htay : Complex.logTaylor 3 (-w) = -(w + w ^ 2 / 2) := by
    simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
    ring
  rw [htay, ← sub_eq_add_neg] at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hcalc : ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / ((2 : ℝ) + 1) ≤ ‖w‖ ^ 3 := by
    have hnonneg : 0 ≤ ‖w‖ ^ 3 := pow_nonneg (norm_nonneg w) 3
    calc ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / ((2 : ℝ) + 1) ≤ ‖w‖ ^ 3 * 2 / 3 := by
          norm_num; gcongr
      _ ≤ ‖w‖ ^ 3 := by linarith
  exact h.trans (by norm_num at hcalc ⊢; linarith)

private lemma sum_Ioc_inv_sq_le (M N : ℕ) (hM : 0 < M) :
    ∑ k ∈ Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  rcases le_or_gt N M with hNM | hMN
  · rw [Ioc_eq_empty (not_lt.mpr hNM), sum_empty]
    positivity
  · have hbound : ∀ k ∈ Ioc M N,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      rw [mem_Ioc] at hk
      have hk1 : 1 ≤ k := by omega
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        linarith
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [hcast]
      have hsub : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp; ring
      rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hk_pos) (mul_pos hk1_pos hk_pos)]
      nlinarith
    calc ∑ k ∈ Ioc M N, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Ioc M N, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := sum_le_sum hbound
      _ = ∑ j ∈ range (N - M), (1 / ((M + j : ℕ) : ℝ) - 1 / ((M + j + 1 : ℕ) : ℝ)) := by
          refine sum_nbij (fun k => k - (M + 1)) ?_ ?_ ?_ ?_
          · intro k hk; simp only [mem_Ioc, mem_range] at hk ⊢; omega
          · intro a ha b hb hab
            simp only [mem_coe, mem_Ioc] at ha hb
            dsimp only at hab; omega
          · intro j hj
            simp only [mem_coe, mem_range] at hj
            exact ⟨M + 1 + j, by simp only [mem_coe, mem_Ioc]; omega, by dsimp; omega⟩
          · intro k hk
            simp only [mem_Ioc] at hk
            have h1 : M + (k - (M + 1)) = k - 1 := by omega
            have h2 : M + (k - (M + 1)) + 1 = k := by omega
            rw [h2, h1]
      _ = 1 / (M : ℝ) - 1 / (N : ℝ) := by
          have htel := sum_range_sub' (fun j => (1 : ℝ) / ((M + j : ℕ) : ℝ)) (N - M)
          have hNM' : M + (N - M) = N := Nat.add_sub_of_le hMN.le
          simpa [Nat.add_assoc, hNM'] using htel
      _ ≤ 1 / (M : ℝ) := by
          have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
          linarith

private lemma tsum_inv_sq_tail_le (M : ℕ) (hM : 0 < M) :
    ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hsum : Summable (fun k : ℕ => (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2) := by
    have h0 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := hasSum_zeta_two.summable
    exact h0.comp_injective (fun a b hab => by omega)
  refine hsum.tsum_le_of_sum_range_le (fun N => ?_)
  calc ∑ k ∈ range N, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2
      = ∑ j ∈ Ioc M (M + N), (1 : ℝ) / (j : ℝ) ^ 2 := by
        refine sum_nbij (fun k => M + 1 + k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range, mem_Ioc] at hk ⊢; omega
        · intro a _ b _ hab; dsimp only at hab; omega
        · intro j hj
          simp only [mem_coe, mem_Ioc] at hj
          exact ⟨j - (M + 1), by simp only [mem_coe, mem_range]; omega, by dsimp; omega⟩
        · intro _ _; rfl
    _ ≤ 1 / (M : ℝ) := sum_Ioc_inv_sq_le M (M + N) hM

private lemma norm_one_sub_div_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ‖((1 - a : ℝ) : ℂ) / (1 - (a : ℂ) * Complex.exp (Complex.I * t))‖ ^ 2 =
      (1 + 4 * a * (Real.sin (t / 2)) ^ 2 / (1 - a) ^ 2)⁻¹ := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hden_sq : ‖(1 : ℂ) - (a : ℂ) * Complex.exp (Complex.I * t)‖ ^ 2 =
      (1 - a) ^ 2 + 4 * a * (Real.sin (t / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hexp : Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    have hre : ((1 : ℂ) - (a : ℂ) * Complex.exp (Complex.I * t)).re = 1 - a * Real.cos t := by
      rw [hexp]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
    have him : ((1 : ℂ) - (a : ℂ) * Complex.exp (Complex.I * t)).im = -(a * Real.sin t) := by
      rw [hexp]
      simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul, zero_add, zero_sub]
    rw [hre, him]
    have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hhalf : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      have h2 : 2 * (t / 2) = t := by ring
      rw [h2] at this
      nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
    nlinarith
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1a, hden_sq]
  have hpos : 0 < (1 - a) ^ 2 + 4 * a * (Real.sin (t / 2)) ^ 2 := by positivity
  field_simp

private lemma abs_sum_cos_le {M : ℕ} {θ : ℝ} (hθ : 0 < Real.sin (|θ| / 2)) :
    |∑ k ∈ Icc 1 M, Real.cos ((k : ℝ) * θ)| ≤ 1 / Real.sin (|θ| / 2) := by
  set φ := |θ|
  have hcos_eq : ∀ k : ℕ, Real.cos ((k : ℝ) * θ) = Real.cos ((k : ℝ) * φ) := by
    intro k
    rcases le_total 0 θ with h | h
    · simp [φ, abs_of_nonneg h]
    · simp [φ, abs_of_nonpos h, Real.cos_neg]
  simp_rw [hcos_eq]
  have htel : 2 * Real.sin (φ / 2) * (∑ k ∈ Icc 1 M, Real.cos ((k : ℝ) * φ)) =
      Real.sin (((M : ℝ) + 1 / 2) * φ) - Real.sin (φ / 2) := by
    induction M with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_div, Finset.Icc_eq_empty (by decide : ¬(1 ≤ 0)),
        sum_empty, mul_zero]
      rw [show (2 : ℝ)⁻¹ * φ = φ / 2 by ring, sub_self]
    | succ m ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp; omega]
      rw [sum_insert (by simp), mul_add, ih]
      have hstep : 2 * Real.sin (φ / 2) * Real.cos (((m + 1 : ℕ) : ℝ) * φ) =
          Real.sin ((((m + 1 : ℕ) : ℝ) + 1 / 2) * φ) - Real.sin (((m : ℝ) + 1 / 2) * φ) := by
        have h1 : (((m + 1 : ℕ) : ℝ) + 1 / 2) * φ = ((m + 1 : ℕ) : ℝ) * φ + φ / 2 := by
          push_cast; ring
        have h2 : ((m : ℝ) + 1 / 2) * φ = ((m + 1 : ℕ) : ℝ) * φ - φ / 2 := by
          push_cast; ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      linarith
  have h2 : 2 * Real.sin (φ / 2) * |∑ k ∈ Icc 1 M, Real.cos ((k : ℝ) * φ)| ≤ 2 := by
    rw [← abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hθ), ← abs_mul, htel]
    calc |Real.sin (((M : ℝ) + 1 / 2) * φ) - Real.sin (φ / 2)|
        ≤ |Real.sin (((M : ℝ) + 1 / 2) * φ)| + |Real.sin (φ / 2)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  rw [le_div_iff₀ hθ]
  linarith

/-! ### Section 2: Finite-Product Fourier Representation -/

private def Z (n : ℕ) (q : ℝ) : ℝ := ∏ k ∈ Icc 1 n, (1 - q ^ k)⁻¹

private def Phi (n : ℕ) (q θ : ℝ) : ℂ :=
  ∏ k ∈ Icc 1 n, ((1 - q ^ k : ℝ) : ℂ) / (1 - (q ^ k : ℂ) * Complex.exp (Complex.I * k * θ))

private def wt {n : ℕ} (f : Fin n → ℕ) : ℕ := ∑ i : Fin n, (i.1 + 1) * f i

private lemma Z_pos (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < Z n q := by
  apply prod_pos
  intro k hk
  rw [mem_Icc] at hk
  exact inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))

private lemma continuous_Phi (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Continuous (fun θ : ℝ => Phi n q θ) := by
  unfold Phi
  refine continuous_finsetProd _ (fun k hk => ?_)
  rw [mem_Icc] at hk
  refine Continuous.div continuous_const (by fun_prop) (fun θ => ?_)
  intro hzero
  have h1 : (q ^ k : ℂ) * Complex.exp (Complex.I * k * θ) = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm := congrArg norm h1
  rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
    show Complex.I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at hnorm
  exact (pow_lt_one₀ hq0.le hq1 (by omega)).ne hnorm

private def finSuccEquiv (n : ℕ) : (Fin (n + 1) → ℕ) ≃ (Fin n → ℕ) × ℕ where
  toFun f := (fun i => f i.castSucc, f (Fin.last n))
  invFun p i := Fin.lastCases p.2 p.1 i
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext
    · simp
    · simp

private lemma wt_finSuccEquiv (n : ℕ) (f : Fin (n + 1) → ℕ) :
    wt f = wt (finSuccEquiv n f).1 + (n + 1) * (finSuccEquiv n f).2 := by
  simp [wt, finSuccEquiv, Fin.sum_univ_castSucc]

private lemma prod_inv_one_sub_pow_eq_tsum_and_summable (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun f : Fin n → ℕ => ‖z ^ wt f‖) ∧
    (∏ k ∈ Icc 1 n, (1 - z ^ k)⁻¹) = ∑' f : Fin n → ℕ, z ^ wt f := by
  induction n with
  | zero =>
    constructor
    · exact summable_of_hasFiniteSupport (Set.toFinite _)
    · simp [wt]
  | succ m ih =>
    obtain ⟨hs_m, hprod_m⟩ := ih
    have hz_pow : ‖z ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero m)
    have hgeom := hasSum_geometric_of_norm_lt_one hz_pow
    have hgeom_norm : Summable (fun a : ℕ => ‖(z ^ (m + 1)) ^ a‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hz_pow
    have hprod_norm : Summable (fun p : (Fin m → ℕ) × ℕ => ‖z ^ wt p.1‖ * ‖(z ^ (m + 1)) ^ p.2‖) :=
      hs_m.mul_of_nonneg hgeom_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hsum_eq : ∀ f : Fin (m + 1) → ℕ,
        z ^ wt f = z ^ wt (finSuccEquiv m f).1 * (z ^ (m + 1)) ^ (finSuccEquiv m f).2 := by
      intro f
      rw [wt_finSuccEquiv, pow_add, pow_mul]
    have hsum_norm : Summable (fun f : Fin (m + 1) → ℕ => ‖z ^ wt f‖) := by
      have : (fun f : Fin (m + 1) → ℕ => ‖z ^ wt f‖) =
          (fun p : (Fin m → ℕ) × ℕ => ‖z ^ wt p.1‖ * ‖(z ^ (m + 1)) ^ p.2‖) ∘ finSuccEquiv m := by
        funext f; simp [hsum_eq f]
      rw [this]
      exact hprod_norm.comp_injective (finSuccEquiv m).injective
    refine ⟨hsum_norm, ?_⟩
    rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext x; simp; omega]
    rw [prod_insert (by simp), mul_comm, hprod_m, ← hgeom.tsum_eq]
    rw [tsum_mul_tsum_of_summable_norm hs_m hgeom_norm]
    rw [← (finSuccEquiv m).tsum_eq (fun p : (Fin m → ℕ) × ℕ => z ^ wt p.1 * (z ^ (m + 1)) ^ p.2)]
    congr 1; funext f; exact (hsum_eq f).symm

private lemma tsum_pow_wt_real (n : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun f : Fin n → ℕ => q ^ wt f) ∧ (∑' f : Fin n → ℕ, q ^ wt f) = Z n q := by
  have hz : ‖(q : ℂ)‖ < 1 := by simpa [abs_of_pos hq0] using hq1
  obtain ⟨hs, hprod⟩ := prod_inv_one_sub_pow_eq_tsum_and_summable n hz
  have hs' : Summable (fun f : Fin n → ℕ => q ^ wt f) := by
    convert hs using 1; funext f
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  refine ⟨hs', ?_⟩
  have hre := congrArg Complex.re hprod
  have h1 : (∏ k ∈ Icc 1 n, (1 - (q : ℂ) ^ k)⁻¹).re = Z n q := by
    have : (∏ k ∈ Icc 1 n, (1 - (q : ℂ) ^ k)⁻¹) = (Z n q : ℂ) := by
      simp [Z]
    rw [this, Complex.ofReal_re]
  have h2 : (∑' f : Fin n → ℕ, (q : ℂ) ^ wt f).re = ∑' f : Fin n → ℕ, q ^ wt f := by
    have hcast : (fun f : Fin n → ℕ => (q : ℂ) ^ wt f) = fun f => ((q ^ wt f : ℝ) : ℂ) := by
      funext f; simp
    rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  linarith

private def wtEquivPartition {n s : ℕ} (hs : s ≤ n) :
    {f : Fin n → ℕ // wt f = s} ≃ Nat.Partition s where
  toFun g :=
    { parts := ∑ i : Fin n, Multiset.replicate (g.1 i) (i.1 + 1)
      parts_pos := by
        intro m hm
        rw [Multiset.mem_sum] at hm
        obtain ⟨i, _, hi⟩ := hm
        rw [Multiset.mem_replicate] at hi
        omega
      parts_sum := by
        rw [Multiset.sum_sum]
        simp only [Multiset.sum_replicate, smul_eq_mul]
        calc ∑ i : Fin n, g.1 i * (i.1 + 1)
            = ∑ i : Fin n, (i.1 + 1) * g.1 i := by congr 1; funext i; ring
          _ = s := g.2 }
  invFun p :=
    ⟨fun i => p.parts.count (i.1 + 1), by
      have hsub : p.parts.toFinset ⊆ Icc 1 n := by
        intro m hm
        rw [Multiset.mem_toFinset] at hm
        rw [mem_Icc]
        exact ⟨p.parts_pos hm, (p.le_of_mem_parts hm).trans hs⟩
      calc wt (fun i : Fin n => p.parts.count (i.1 + 1))
          = ∑ k ∈ Icc 1 n, k * p.parts.count k := by
            refine sum_nbij (fun i : Fin n => i.1 + 1) ?_ ?_ ?_ ?_
            · intro i _; rw [mem_Icc]; omega
            · intro a _ b _ hab; dsimp only at hab; ext; omega
            · intro k hk
              simp only [mem_coe, mem_Icc] at hk
              exact ⟨⟨k - 1, by omega⟩, by simp, by dsimp; omega⟩
            · intro _ _; rfl
        _ = ∑ k ∈ p.parts.toFinset, k * p.parts.count k := by
            symm
            apply sum_subset hsub
            intro k _ hk
            rw [Multiset.mem_toFinset] at hk
            simp [Multiset.count_eq_zero.mpr hk]
        _ = ∑ k ∈ p.parts.toFinset, p.parts.count k * k := by congr 1; funext k; ring
        _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
        _ = s := p.parts_sum⟩
  left_inv g := by
    ext i
    simp only [Multiset.count_sum']
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Multiset.count_replicate, if_neg]
      intro h; apply hji; ext; omega
    · intro hi; exact absurd (mem_univ i) hi
  right_inv p := by
    ext m
    simp only [Multiset.count_sum']
    by_cases hm : 1 ≤ m ∧ m ≤ n
    · set i₀ : Fin n := ⟨m - 1, by omega⟩
      have hi₀ : i₀.1 + 1 = m := by simp [i₀]; omega
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hji
        rw [Multiset.count_replicate, if_neg]
        intro h; apply hji; ext; omega
      · intro hi; exact absurd (mem_univ i₀) hi
    · rw [Finset.sum_eq_zero]
      · symm
        rw [Multiset.count_eq_zero]
        intro hmem
        exact hm ⟨p.parts_pos hmem, (p.le_of_mem_parts hmem).trans hs⟩
      · intro j _
        rw [Multiset.count_replicate, if_neg]
        omega

private lemma integral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..(Real.pi), Complex.exp (Complex.I * (m : ℂ) * θ) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · simp only [hm, ↓reduceIte]
    have hc : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have hdiff : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) -
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) = 0 := by
      rw [sub_eq_zero]
      have h1 : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hdiff, zero_div]

private lemma fourier_partCard_complex {n s : ℕ} (hs : s ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((partCard s : ℝ) * q ^ s / Z n q : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..(Real.pi), Phi n q θ * Complex.exp (-Complex.I * s * θ) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hZ_pos : 0 < Z n q := Z_pos n hq0 hq1
  have hPhi_eq : ∀ θ : ℝ, Phi n q θ * Complex.exp (-Complex.I * s * θ) =
      ((Z n q)⁻¹ : ℂ) * ∑' f : Fin n → ℕ,
        ((q ^ wt f : ℝ) : ℂ) * Complex.exp (Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * θ) := by
    intro θ
    set z : ℂ := (q : ℂ) * Complex.exp (Complex.I * θ)
    have hz : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hq1
    have hprod_factor : Phi n q θ = ((Z n q)⁻¹ : ℂ) * ∏ k ∈ Icc 1 n, (1 - z ^ k)⁻¹ := by
      unfold Phi Z
      simp_rw [div_eq_mul_inv]
      rw [prod_mul_distrib]
      congr 1
      · push_cast; rw [← Finset.prod_inv_distrib]
        congr 1; funext k; rw [inv_inv]
      · congr 1; funext k
        congr 2
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
    rw [hprod_factor, (prod_inv_one_sub_pow_eq_tsum_and_summable n hz).2]
    rw [mul_assoc, ← tsum_mul_right]
    congr 1; congr 1; funext f
    rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  simp_rw [hPhi_eq]
  rw [intervalIntegral.integral_const_mul]
  have hInt_eq : (∫ θ in (-Real.pi)..(Real.pi),
        ∑' f : Fin n → ℕ,
          ((q ^ wt f : ℝ) : ℂ) * Complex.exp (Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * θ)) =
      ∑' f : Fin n → ℕ,
        ∫ θ in (-Real.pi)..(Real.pi),
          ((q ^ wt f : ℝ) : ℂ) * Complex.exp (Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * θ) := by
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    symm
    apply MeasureTheory.integral_tsum_of_summable_integral_norm
    · intro f
      exact (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi).1
    · have hreal := (tsum_pow_wt_real n hq0 hq1).1
      have hterm : ∀ f : Fin n → ℕ,
          (∫ θ, ‖((q ^ wt f : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * θ)‖
              ∂(MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi))) =
          (2 * Real.pi) * q ^ wt f := by
        intro f
        have hnorm : ∀ θ : ℝ,
            ‖((q ^ wt f : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * θ)‖ = q ^ wt f := by
          intro θ
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hq0 _)]
          have he : Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * (θ : ℂ) =
              ((((wt f : ℤ) - (s : ℤ)) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [he, Complex.norm_exp_ofReal_mul_I, mul_one]
        simp_rw [hnorm]
        rw [MeasureTheory.integral_const, smul_eq_mul]
        have hμ : (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)).real Set.univ =
            2 * Real.pi := by
          simp only [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
            Real.volume_Ioc, sub_neg_eq_add, ← two_mul]
          exact ENNReal.toReal_ofReal (by positivity)
        rw [hμ]
      simp_rw [hterm]
      exact hreal.mul_left (2 * Real.pi)
  rw [hInt_eq]
  have hterm_val : ∀ f : Fin n → ℕ,
      (∫ θ in (-Real.pi)..(Real.pi),
        ((q ^ wt f : ℝ) : ℂ) * Complex.exp (Complex.I * (((wt f : ℤ) - (s : ℤ)) : ℂ) * θ)) =
      if wt f = s then ((q ^ s : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    intro f
    rw [intervalIntegral.integral_const_mul]
    have hcast : (((wt f : ℤ) - (s : ℤ)) : ℂ) = (((wt f : ℤ) - (s : ℤ) : ℤ) : ℂ) := by push_cast; rfl
    rw [hcast, integral_exp_I_int_mul ((wt f : ℤ) - (s : ℤ))]
    by_cases hwf : wt f = s
    · rw [hwf, sub_self, if_pos rfl, if_pos rfl]
    · have hne : (wt f : ℤ) - (s : ℤ) ≠ 0 := by omega
      simp [hwf, hne]
  simp_rw [hterm_val]
  let S : Set (Fin n → ℕ) := {f : Fin n → ℕ | wt f = s}
  let _ : Fintype S := Fintype.ofEquiv (Nat.Partition s) (wtEquivPartition hs).symm
  have hcard : Fintype.card S = partCard s := Fintype.card_congr (wtEquivPartition hs)
  have htsum_S : (∑' f : Fin n → ℕ,
        if wt f = s then ((q ^ s : ℝ) : ℂ) * (2 * Real.pi : ℂ) else 0) =
      ((partCard s : ℝ) : ℂ) * (((q ^ s : ℝ) : ℂ) * (2 * Real.pi : ℂ)) := by
    rw [tsum_eq_sum (s := S.toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => ((q ^ s : ℝ) : ℂ) * (2 * Real.pi : ℂ))
        (fun f hf => by simp [S] at hf; simp [hf])]
      rw [Finset.sum_const, Set.toFinset_card, hcard, nsmul_eq_mul]
      push_cast; rfl
    · intro f hf
      simp [S] at hf
      simp [hf]
  rw [htsum_S]
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
  have hZ_ne : (Z n q : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
  push_cast
  field_simp

private lemma fourier_partCard_real {n s : ℕ} (hs : s ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (partCard s : ℝ) * q ^ s / Z n q =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..(Real.pi), (Phi n q θ * Complex.exp (-Complex.I * s * θ)).re := by
  have h := congrArg Complex.re (fourier_partCard_complex hs hq0 hq1)
  have hcont : Continuous (fun θ : ℝ => Phi n q θ * Complex.exp (-Complex.I * s * θ)) :=
    (continuous_Phi n hq0 hq1).mul (by fun_prop)
  have hint : IntervalIntegrable (fun θ : ℝ => Phi n q θ * Complex.exp (-Complex.I * s * θ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    hcont.intervalIntegrable (-Real.pi) Real.pi
  have hre_int : (∫ θ in (-Real.pi)..(Real.pi),
        Phi n q θ * Complex.exp (-Complex.I * s * θ)).re =
      ∫ θ in (-Real.pi)..(Real.pi), (Phi n q θ * Complex.exp (-Complex.I * s * θ)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have hcoeff : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_int] at h
  have hlhs : ((partCard s : ℝ) * q ^ s / Z n q : ℂ).re = (partCard s : ℝ) * q ^ s / Z n q := by
    have : ((partCard s : ℝ) * q ^ s / Z n q : ℂ) = (((partCard s : ℝ) * q ^ s / Z n q : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlhs] at h
  exact h

/-! ### Section 3: Parameters and Moments -/

private def T (n : ℕ) : ℝ := OMA.S_mo_84271.scale n
private def α (n : ℕ) : ℝ := (T n)⁻¹
private def q (n : ℕ) : ℝ := Real.exp (-(α n))
private def r (n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / 20)
private def δ (n : ℕ) : ℝ := ((r n) ^ 14)⁻¹

private def μ (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (k : ℝ) * (q n) ^ k / (1 - (q n) ^ k)
private def σsq (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2
private def σ (n : ℕ) : ℝ := Real.sqrt (σsq n)
private def κ3 (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n,
    ((q n) ^ k / (1 - (q n) ^ k) + ((q n) ^ k / (1 - (q n) ^ k)) ^ 2 +
      ((q n) ^ k / (1 - (q n) ^ k)) ^ 3) * (k : ℝ) ^ 3

private lemma r_pos {n : ℕ} (hn : 1 ≤ n) : 0 < r n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

private lemma one_le_r {n : ℕ} (hn : 1 ≤ n) : 1 ≤ r n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

private lemma r_pow_20 {n : ℕ} (_hn : 1 ≤ n) : (r n) ^ 20 = (n : ℝ) := by
  unfold r
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

private lemma r_pow_10 {n : ℕ} (hn : 1 ≤ n) : (r n) ^ 10 = Real.sqrt (n : ℝ) := by
  symm
  rw [Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg n) (pow_nonneg (r_pos hn).le 10)]
  rw [← pow_mul, show 10 * 2 = 20 by norm_num, r_pow_20 hn]

private lemma r_ge_of_n_ge {M : ℝ} (_hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ n ≥ N, M ≤ r n := by
  refine ⟨Nat.ceil (M ^ 20) + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have h1 : M ^ 20 ≤ (n : ℝ) := by
    have : M ^ 20 ≤ (Nat.ceil (M ^ 20) : ℝ) := Nat.le_ceil _
    have : (Nat.ceil (M ^ 20) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (M ^ 20) ≤ n)
    linarith
  rw [← r_pow_20 hn1] at h1
  by_contra hlt
  push Not at hlt
  have : (r n) ^ 20 < M ^ 20 := pow_lt_pow_left₀ hlt (r_pos hn1).le (by norm_num)
  linarith

private lemma T_eq {n : ℕ} (hn : 1 ≤ n) : T n = Real.sqrt 6 / Real.pi * (r n) ^ 10 := by
  unfold T OMA.S_mo_84271.scale
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), ← r_pow_10 hn]
  ring

private lemma T_pos {n : ℕ} (hn : 1 ≤ n) : 0 < T n := by
  have := r_pos hn
  rw [T_eq hn]; positivity

private lemma α_pos {n : ℕ} (hn : 1 ≤ n) : 0 < α n := inv_pos.mpr (T_pos hn)

private lemma q_pos (n : ℕ) : 0 < q n := Real.exp_pos _

private lemma q_lt_one {n : ℕ} (hn : 1 ≤ n) : q n < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (α_pos hn))

private lemma T_sq_mul_pi_sq_div_six {n : ℕ} (hn : 1 ≤ n) :
    (T n) ^ 2 * (Real.pi ^ 2 / 6) = (n : ℝ) := by
  unfold T OMA.S_mo_84271.scale
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma half_r10_le_T {n : ℕ} (hn : 1 ≤ n) : (r n) ^ 10 / 2 ≤ T n := by
  rw [T_eq hn]
  have h1 : (1 : ℝ) / 2 ≤ Real.sqrt 6 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : (Real.pi / 2) ^ 2 < 6 := by nlinarith [Real.pi_pos]
    have hlt : Real.pi / 2 < Real.sqrt 6 := by
      rw [Real.lt_sqrt (by positivity)]
      exact hsq
    linarith
  have hr : 0 ≤ (r n) ^ 10 := pow_nonneg (r_pos hn).le 10
  nlinarith

private lemma T_lt_r10 {n : ℕ} (hn : 1 ≤ n) : T n < (r n) ^ 10 := by
  rw [T_eq hn]
  have h1 : Real.sqrt 6 / Real.pi < 1 := by
    rw [div_lt_one Real.pi_pos, Real.sqrt_lt' Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hr : 0 < (r n) ^ 10 := pow_pos (r_pos hn) 10
  nlinarith

private lemma T_le_n {n : ℕ} (hn : 1 ≤ n) : T n ≤ (n : ℝ) := by
  have h1 : T n < (r n) ^ 10 := T_lt_r10 hn
  have h2 : (r n) ^ 10 ≤ (r n) ^ 20 :=
    pow_le_pow_right₀ (one_le_r hn) (by norm_num)
  rw [r_pow_20 hn] at h2
  linarith

private lemma n_ge_one_of_r_ge_two {n : ℕ} (hr : 2 ≤ r n) : 1 ≤ n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  simp [r] at hr
  linarith

private lemma T_ge_512 {n : ℕ} (hr : 2 ≤ r n) : 512 ≤ T n := by
  have hn : 1 ≤ n := n_ge_one_of_r_ge_two hr
  have h1 := half_r10_le_T hn
  have h2 : (2 : ℝ) ^ 10 ≤ (r n) ^ 10 := pow_le_pow_left₀ (by norm_num) hr 10
  norm_num at h2
  linarith

private lemma α_le_one {n : ℕ} (hr : 2 ≤ r n) : α n ≤ 1 := by
  unfold α
  have hT := T_ge_512 hr
  exact inv_le_one_of_one_le₀ (by linarith)

private lemma T_mul_δ_le {n : ℕ} (hr : 2 ≤ r n) : T n * δ n ≤ ((r n) ^ 4)⁻¹ := by
  have hn : 1 ≤ n := n_ge_one_of_r_ge_two hr
  have hrpos : 0 < r n := r_pos hn
  unfold δ
  have hT : T n ≤ (r n) ^ 10 := (T_lt_r10 hn).le
  calc T n * ((r n) ^ 14)⁻¹ ≤ (r n) ^ 10 * ((r n) ^ 14)⁻¹ := by gcongr
    _ = ((r n) ^ 4)⁻¹ := by field_simp

private lemma T_mul_δ_le_half {n : ℕ} (hr : 2 ≤ r n) : T n * δ n ≤ 1 / 2 := by
  calc T n * δ n ≤ ((r n) ^ 4)⁻¹ := T_mul_δ_le hr
    _ ≤ (2 ^ 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hr 4)
    _ ≤ 1 / 2 := by norm_num

private lemma δ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < δ n := inv_pos.mpr (pow_pos (r_pos hn) 14)

private lemma δ_lt_pi {n : ℕ} (hr : 2 ≤ r n) : δ n < Real.pi := by
  unfold δ
  have h1 : ((r n) ^ 14)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  linarith [Real.pi_gt_three]

private lemma δ_lt_four_pi_div_T {n : ℕ} (hr : 2 ≤ r n) : δ n < 4 * Real.pi / T n := by
  have hn := n_ge_one_of_r_ge_two hr
  have hT := T_pos hn
  rw [lt_div_iff₀ hT, mul_comm]
  calc T n * δ n ≤ 1 / 2 := T_mul_δ_le_half hr
    _ < 4 * Real.pi := by linarith [Real.pi_gt_three]

private lemma q_pow_eq_exp (n k : ℕ) : (q n) ^ k = Real.exp (-((k : ℝ) * α n)) := by
  unfold q
  rw [← Real.exp_nat_mul]
  congr 1; ring

private lemma lambert_tsum_eq {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) :
    Summable (fun k : ℕ+ => (k : ℝ) * r₀ ^ (k : ℕ) / (1 - r₀ ^ (k : ℕ))) ∧
    Summable (fun j : ℕ+ => r₀ ^ (j : ℕ) / (1 - r₀ ^ (j : ℕ)) ^ 2) ∧
    (∑' k : ℕ+, (k : ℝ) * r₀ ^ (k : ℕ) / (1 - r₀ ^ (k : ℕ))) =
      ∑' j : ℕ+, r₀ ^ (j : ℕ) / (1 - r₀ ^ (j : ℕ)) ^ 2 := by
  have hnorm : ‖r₀‖ < 1 := by simpa [abs_of_pos hr0] using hr1
  have hprod : Summable (fun c : ℕ+ × ℕ+ => ((c.2 : ℕ) : ℝ) * r₀ ^ (c.1 * c.2 : ℕ)) := by
    simpa using summable_prod_mul_pow (𝕜 := ℝ) 1 hnorm
  have hcomm : (∑' d : ℕ+, ∑' c : ℕ+, ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ))) =
      ∑' c : ℕ+, ∑' d : ℕ+, ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ)) :=
    (Summable.tsum_comm (f := fun d c : ℕ+ => ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ))) hprod).symm
  have hinner_L : ∀ d : ℕ+,
      (∑' c : ℕ+, ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ))) = r₀ ^ (d : ℕ) / (1 - r₀ ^ (d : ℕ)) ^ 2 := by
    intro d
    have hrd : ‖r₀ ^ (d : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnorm d.ne_zero
    have hsum_nat := hasSum_coe_mul_geometric_of_norm_lt_one hrd
    have h0 : ∑' c : ℕ, (c : ℝ) * (r₀ ^ (d : ℕ)) ^ c = r₀ ^ (d : ℕ) / (1 - r₀ ^ (d : ℕ)) ^ 2 :=
      hsum_nat.tsum_eq
    have hpnat : (∑' c : ℕ+, ((c : ℕ) : ℝ) * (r₀ ^ (d : ℕ)) ^ (c : ℕ)) =
        ∑' c : ℕ, (c : ℝ) * (r₀ ^ (d : ℕ)) ^ c := by
      rw [← tsum_zero_pnat_eq_tsum_nat hsum_nat.summable]
      simp
    calc ∑' c : ℕ+, ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ))
        = ∑' c : ℕ+, ((c : ℕ) : ℝ) * (r₀ ^ (d : ℕ)) ^ (c : ℕ) := by
          congr 1; funext c; rw [pow_mul]
      _ = r₀ ^ (d : ℕ) / (1 - r₀ ^ (d : ℕ)) ^ 2 := hpnat.trans h0
  have hinner_R : ∀ c : ℕ+,
      (∑' d : ℕ+, ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ))) =
        ((c : ℕ) : ℝ) * r₀ ^ (c : ℕ) / (1 - r₀ ^ (c : ℕ)) := by
    intro c
    have hrc : ‖r₀ ^ (c : ℕ)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnorm c.ne_zero
    have hgeom_eq : ∑' m : ℕ, (r₀ ^ (c : ℕ)) ^ m = (1 - r₀ ^ (c : ℕ))⁻¹ :=
      tsum_geometric_of_norm_lt_one hrc
    have hshift : ∑' d : ℕ+, (r₀ ^ (c : ℕ)) ^ (d : ℕ) = r₀ ^ (c : ℕ) / (1 - r₀ ^ (c : ℕ)) := by
      rw [tsum_pnat_eq_tsum_succ (f := fun m => (r₀ ^ (c : ℕ)) ^ m)]
      simp_rw [pow_succ']
      rw [tsum_mul_left, hgeom_eq, div_eq_mul_inv]
    calc ∑' d : ℕ+, ((c : ℕ) : ℝ) * r₀ ^ ((d : ℕ) * (c : ℕ))
        = ((c : ℕ) : ℝ) * ∑' d : ℕ+, (r₀ ^ (c : ℕ)) ^ (d : ℕ) := by
          rw [← tsum_mul_left]; congr 1; funext d; rw [mul_comm (d : ℕ), pow_mul]
      _ = ((c : ℕ) : ℝ) * r₀ ^ (c : ℕ) / (1 - r₀ ^ (c : ℕ)) := by
          rw [hshift, mul_div_assoc]
  have hprod_nn : (0 : ℕ+ × ℕ+ → ℝ) ≤ fun c => ((c.2 : ℕ) : ℝ) * r₀ ^ ((c.1 : ℕ) * (c.2 : ℕ)) :=
    fun c => by positivity
  have hs_L : Summable (fun d : ℕ+ => r₀ ^ (d : ℕ) / (1 - r₀ ^ (d : ℕ)) ^ 2) := by
    have h := ((summable_prod_of_nonneg hprod_nn).mp hprod).2
    convert h using 1; funext d; exact (hinner_L d).symm
  have hs_R : Summable (fun c : ℕ+ => ((c : ℕ) : ℝ) * r₀ ^ (c : ℕ) / (1 - r₀ ^ (c : ℕ))) := by
    have hswap : Summable (fun p : ℕ+ × ℕ+ => ((p.1 : ℕ) : ℝ) * r₀ ^ ((p.2 : ℕ) * (p.1 : ℕ))) :=
      hprod.prod_symm
    have hswap_nn : (0 : ℕ+ × ℕ+ → ℝ) ≤ fun p => ((p.1 : ℕ) : ℝ) * r₀ ^ ((p.2 : ℕ) * (p.1 : ℕ)) :=
      fun p => by positivity
    have h := ((summable_prod_of_nonneg hswap_nn).mp hswap).2
    convert h using 1; funext c; exact (hinner_R c).symm
  refine ⟨hs_R, hs_L, ?_⟩
  simp_rw [← hinner_R, ← hinner_L]
  exact hcomm.symm

private lemma abs_μ_sub_n_le {n : ℕ} (hr : 2 ≤ r n) : |μ n - (n : ℝ)| ≤ 5 * T n := by
  have hn : 1 ≤ n := n_ge_one_of_r_ge_two hr
  have hT_pos : 0 < T n := T_pos hn
  have hT512 : 512 ≤ T n := T_ge_512 hr
  have hα_pos : 0 < α n := α_pos hn
  have hα1 : α n ≤ 1 := α_le_one hr
  have hq0 : 0 < q n := q_pos n
  have hq1 : q n < 1 := q_lt_one hn
  obtain ⟨hs_lam, hs_sq, hlam_eq⟩ := lambert_tsum_eq hq0 hq1
  -- Step A: Compare infinite sum ∑' j : ℕ+, q^j / (1 - q^j)^2 with n = T^2 * ∑' j : ℕ+, 1/j^2
  have hzeta_pnat : ∑' j : ℕ+, (1 : ℝ) / ((j : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 / 6 := by
    have h0 := hasSum_zeta_two
    have hp := tsum_zero_pnat_eq_tsum_nat h0.summable
    have hzero : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [hzero, zero_add] at hp
    exact hp.trans h0.tsum_eq
  have hn_eq : (n : ℝ) = ∑' j : ℕ+, (T n) ^ 2 * ((1 : ℝ) / ((j : ℕ) : ℝ) ^ 2) := by
    rw [tsum_mul_left, hzeta_pnat, T_sq_mul_pi_sq_div_six hn]
  have hs_zeta_pnat : Summable (fun j : ℕ+ => (T n) ^ 2 * ((1 : ℝ) / ((j : ℕ) : ℝ) ^ 2)) := by
    have h0 : Summable (fun j : ℕ+ => (1 : ℝ) / ((j : ℕ) : ℝ) ^ 2) :=
      hasSum_zeta_two.summable.comp_injective PNat.coe_injective
    exact h0.mul_left _
  set μInf := ∑' j : ℕ+, (q n) ^ (j : ℕ) / (1 - (q n) ^ (j : ℕ)) ^ 2
  have hterm_ge : ∀ j : ℕ+,
      (q n) ^ (j : ℕ) / (1 - (q n) ^ (j : ℕ)) ^ 2 ≤ (T n) ^ 2 * ((1 : ℝ) / ((j : ℕ) : ℝ) ^ 2) := by
    intro j
    rw [q_pow_eq_exp]
    have hx : 0 < ((j : ℕ) : ℝ) * α n := mul_pos (Nat.cast_pos.mpr j.pos) hα_pos
    have h1 := exp_neg_div_one_sub_sq_le_inv_sq hx
    have h2 : 1 / (((j : ℕ) : ℝ) * α n) ^ 2 = (T n) ^ 2 * (1 / ((j : ℕ) : ℝ) ^ 2) := by
      unfold α; field_simp
    linarith
  have hμInf_le_n : μInf ≤ (n : ℝ) := by
    rw [hn_eq]
    exact hs_sq.tsum_le_tsum hterm_ge hs_zeta_pnat
  -- Bound n - μInf ≤ 3 * T n
  have hn_sub_μInf : (n : ℝ) - μInf ≤ 3 * T n := by
    rw [hn_eq, ← hs_zeta_pnat.tsum_sub hs_sq]
    set M := Nat.floor (T n)
    have hM_pos : 0 < M := Nat.floor_pos.mpr (by linarith)
    have hM_le : (M : ℝ) ≤ T n := Nat.floor_le hT_pos.le
    have hM_ge : T n / 2 ≤ (M : ℝ) := by
      have := Nat.sub_one_lt_floor (T n)
      linarith
    -- Rewrite pnat tsum as nat tsum shifted by 1, then split at M
    have hshift : (∑' j : ℕ+, ((T n) ^ 2 * (1 / ((j : ℕ) : ℝ) ^ 2) -
          (q n) ^ (j : ℕ) / (1 - (q n) ^ (j : ℕ)) ^ 2)) =
        ∑' k : ℕ, ((T n) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) -
          (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) ^ 2) := by
      exact tsum_pnat_eq_tsum_succ (f := fun m : ℕ =>
        (T n) ^ 2 * (1 / ((m : ℝ) ^ 2)) - (q n) ^ m / (1 - (q n) ^ m) ^ 2)
    rw [hshift]
    have hs_diff : Summable (fun k : ℕ =>
        (T n) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) -
          (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) ^ 2) := by
      have hsub := hs_zeta_pnat.sub hs_sq
      have heq : (fun k : ℕ => (T n) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) -
            (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) ^ 2) =
          (fun j : ℕ+ => (T n) ^ 2 * (1 / ((j : ℕ) : ℝ) ^ 2) -
            (q n) ^ (j : ℕ) / (1 - (q n) ^ (j : ℕ)) ^ 2) ∘ Nat.succPNat := by
        funext k; rfl
      rw [heq]
      exact hsub.comp_injective Nat.succPNat_injective
    rw [← hs_diff.sum_add_tsum_nat_add M]
    have hhead : (∑ k ∈ range M, ((T n) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) -
          (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) ^ 2)) ≤ T n := by
      calc ∑ k ∈ range M, ((T n) ^ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) -
              (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) ^ 2)
          ≤ ∑ _k ∈ range M, (1 : ℝ) := by
            apply sum_le_sum
            intro k hk
            rw [mem_range] at hk
            rw [q_pow_eq_exp]
            have hx0 : 0 < ((k + 1 : ℕ) : ℝ) * α n := mul_pos (by positivity) hα_pos
            have hx1 : ((k + 1 : ℕ) : ℝ) * α n ≤ 1 := by
              have hkM : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
              have hkT : ((k + 1 : ℕ) : ℝ) ≤ T n := hkM.trans hM_le
              unfold α; rw [mul_inv_le_iff₀ hT_pos]; linarith
            have heq : (T n) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) =
                1 / (((k + 1 : ℕ) : ℝ) * α n) ^ 2 := by
              unfold α; field_simp
            rw [heq]
            exact inv_sq_sub_exp_neg_div_le_one hx0 hx1
        _ = (M : ℝ) := by simp
        _ ≤ T n := hM_le
    have htail : (∑' k : ℕ, ((T n) ^ 2 * (1 / (((k + M + 1 : ℕ) : ℝ) ^ 2)) -
          (q n) ^ (k + M + 1) / (1 - (q n) ^ (k + M + 1)) ^ 2)) ≤ 2 * T n := by
      have hs_tail1 : Summable (fun k : ℕ =>
          (T n) ^ 2 * (1 / (((k + M + 1 : ℕ) : ℝ) ^ 2)) -
            (q n) ^ (k + M + 1) / (1 - (q n) ^ (k + M + 1)) ^ 2) := by
        simpa [Nat.add_assoc, Nat.add_comm] using
          (summable_nat_add_iff M).mpr hs_diff
      have hs_tail2 : Summable (fun k : ℕ => (T n) ^ 2 * (1 / (((M + 1 + k : ℕ) : ℝ) ^ 2))) := by
        have h0 : Summable (fun k : ℕ => (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2) :=
          hasSum_zeta_two.summable.comp_injective (fun a b hab => by omega)
        exact h0.mul_left _
      calc ∑' k : ℕ, ((T n) ^ 2 * (1 / (((k + M + 1 : ℕ) : ℝ) ^ 2)) -
              (q n) ^ (k + M + 1) / (1 - (q n) ^ (k + M + 1)) ^ 2)
          ≤ ∑' k : ℕ, (T n) ^ 2 * (1 / (((M + 1 + k : ℕ) : ℝ) ^ 2)) := by
            apply hs_tail1.tsum_le_tsum _ hs_tail2
            intro k
            have hidx : k + M + 1 = M + 1 + k := by omega
            rw [hidx]
            have hnonneg : 0 ≤ (q n) ^ (M + 1 + k) / (1 - (q n) ^ (M + 1 + k)) ^ 2 := by positivity
            linarith
        _ = (T n) ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((M + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
        _ ≤ (T n) ^ 2 * (1 / (M : ℝ)) := by
            gcongr; exact tsum_inv_sq_tail_le M hM_pos
        _ ≤ 2 * T n := by
            rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
            nlinarith
    linarith
  -- Step B: Compare μ n with μInf = ∑' k : ℕ+, k * q^k / (1 - q^k)
  have hshift_lam : μInf = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) := by
    rw [← hlam_eq]
    exact tsum_pnat_eq_tsum_succ (f := fun m : ℕ => (m : ℝ) * (q n) ^ m / (1 - (q n) ^ m))
  have hs_lam_nat : Summable (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1))) := by
    have heq : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1))) =
        (fun k : ℕ+ => ((k : ℕ) : ℝ) * (q n) ^ (k : ℕ) / (1 - (q n) ^ (k : ℕ))) ∘ Nat.succPNat := by
      funext k; rfl
    rw [heq]
    exact hs_lam.comp_injective Nat.succPNat_injective
  have hμ_eq_range : μ n = ∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1) / (1 - (q n) ^ (k + 1)) := by
    unfold μ
    refine sum_nbij (fun k => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      dsimp only at hab; omega
    · intro j hj
      simp only [mem_coe, mem_range] at hj
      exact ⟨j + 1, by simp only [mem_coe, mem_Icc]; omega, rfl⟩
    · intro k hk
      simp only [mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]
  have hμ_split : μ n + ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) /
      (1 - (q n) ^ (k + n + 1)) = μInf := by
    rw [hμ_eq_range, hshift_lam]
    simpa [Nat.add_assoc, Nat.add_comm] using hs_lam_nat.sum_add_tsum_nat_add n
  have hμ_tail_nonneg : 0 ≤ ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) /
      (1 - (q n) ^ (k + n + 1)) := by
    apply tsum_nonneg
    intro k
    have hden : 0 < 1 - (q n) ^ (k + n + 1) :=
      sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    positivity
  have hμ_tail_le : ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) /
      (1 - (q n) ^ (k + n + 1)) ≤ 2 * T n := by
    have h1q_pos : 0 < 1 - q n := sub_pos.mpr hq1
    have h1q_ge : α n / 2 ≤ 1 - q n := one_sub_exp_neg_ge_half_mul hα_pos hα1
    have hqn : ‖q n‖ < 1 := by simpa [abs_of_pos hq0] using hq1
    have hs1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1)) := by
      simpa using (summable_nat_add_iff 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one hqn).summable
    have hs2 : Summable (fun k : ℕ => (q n) ^ (k + 1)) := by
      simpa using (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0.le hq1)
    have hsum1 : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1) = q n / (1 - q n) ^ 2 := by
      have h0 := (hasSum_coe_mul_geometric_of_norm_lt_one hqn).tsum_eq
      have hsp := (hasSum_coe_mul_geometric_of_norm_lt_one hqn).summable.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add] at hsp
      rw [← h0, ← hsp]
    have hsum2 : ∑' k : ℕ, (q n) ^ (k + 1) = q n / (1 - q n) := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]
    have hs_tail_orig : Summable (fun k : ℕ => ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) /
        (1 - (q n) ^ (k + n + 1))) := by
      simpa [Nat.add_assoc, Nat.add_comm] using (summable_nat_add_iff n).mpr hs_lam_nat
    have hs_dom : Summable (fun k : ℕ =>
        (q n) ^ n / (1 - q n) * ((n : ℝ) * (q n) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1))) :=
      ((hs2.mul_left (n : ℝ)).add hs1).mul_left _
    have hle1 : (∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) /
          (1 - (q n) ^ (k + n + 1))) ≤
        (q n) ^ n / (1 - q n) * ((n : ℝ) * (q n / (1 - q n)) + q n / (1 - q n) ^ 2) := by
      calc ∑' k : ℕ, ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) / (1 - (q n) ^ (k + n + 1))
          ≤ ∑' k : ℕ, (q n) ^ n / (1 - q n) *
              ((n : ℝ) * (q n) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1)) := by
            apply hs_tail_orig.tsum_le_tsum _ hs_dom
            intro k
            have hqpow_le : (q n) ^ (k + n + 1) ≤ q n :=
              pow_le_of_le_one hq0.le hq1.le (by omega)
            have hden_le : 1 - q n ≤ 1 - (q n) ^ (k + n + 1) := by linarith
            have hnum : ((k + n + 1 : ℕ) : ℝ) * (q n) ^ (k + n + 1) =
                (q n) ^ n * ((n : ℝ) * (q n) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1)) := by
              rw [show k + n + 1 = n + (k + 1) by omega, pow_add]
              push_cast; ring
            rw [hnum, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_left (by positivity) h1q_pos hden_le
        _ = (q n) ^ n / (1 - q n) *
              (∑' k : ℕ, ((n : ℝ) * (q n) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (q n) ^ (k + 1))) :=
            tsum_mul_left
        _ = (q n) ^ n / (1 - q n) * ((n : ℝ) * (q n / (1 - q n)) + q n / (1 - q n) ^ 2) := by
            rw [(hs2.mul_left (n : ℝ)).tsum_add hs1, tsum_mul_left, hsum2, hsum1]
    have hle2 : (q n) ^ n / (1 - q n) * ((n : ℝ) * (q n / (1 - q n)) + q n / (1 - q n) ^ 2) ≤
        16 * (n : ℝ) * (T n) ^ 3 * (q n) ^ n := by
      have h1q_le1 : 1 - q n ≤ 1 := by linarith
      have hbr : (n : ℝ) * (q n / (1 - q n)) + q n / (1 - q n) ^ 2 ≤
          2 * (n : ℝ) / (1 - q n) ^ 2 := by
        have h1 : (n : ℝ) * (q n / (1 - q n)) ≤ (n : ℝ) / (1 - q n) ^ 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ h1q_pos (sq_pos_of_pos h1q_pos)]
          have h1' : (n : ℝ) * q n * (1 - q n) ≤ (n : ℝ) * 1 * 1 := by
            gcongr
          nlinarith
        have h2 : q n / (1 - q n) ^ 2 ≤ (n : ℝ) / (1 - q n) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have h2n : (n : ℝ) / (1 - q n) ^ 2 + (n : ℝ) / (1 - q n) ^ 2 = 2 * (n : ℝ) / (1 - q n) ^ 2 := by
          ring
        linarith
      have hinv3 : ((1 - q n) ^ 3)⁻¹ ≤ 8 * (T n) ^ 3 := by
        have h3 : (α n / 2) ^ 3 ≤ (1 - q n) ^ 3 := pow_le_pow_left₀ (by positivity) h1q_ge 3
        calc ((1 - q n) ^ 3)⁻¹ ≤ ((α n / 2) ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
          _ = 8 * (T n) ^ 3 := by unfold α; field_simp; ring
      calc (q n) ^ n / (1 - q n) * ((n : ℝ) * (q n / (1 - q n)) + q n / (1 - q n) ^ 2)
          ≤ (q n) ^ n / (1 - q n) * (2 * (n : ℝ) / (1 - q n) ^ 2) := by gcongr
        _ = 2 * (n : ℝ) * (q n) ^ n * ((1 - q n) ^ 3)⁻¹ := by field_simp
        _ ≤ 2 * (n : ℝ) * (q n) ^ n * (8 * (T n) ^ 3) := by gcongr
        _ = 16 * (n : ℝ) * (T n) ^ 3 * (q n) ^ n := by ring
    have hqn_le : (q n) ^ n ≤ (6 / (r n) ^ 10) ^ 6 := by
      rw [q_pow_eq_exp]
      have hαn : (r n) ^ 10 ≤ (n : ℝ) * α n := by
        unfold α
        rw [le_mul_inv_iff₀ hT_pos]
        have hT := (T_lt_r10 hn).le
        have hr20 := r_pow_20 hn
        calc (r n) ^ 10 * T n ≤ (r n) ^ 10 * (r n) ^ 10 := by gcongr
          _ = (r n) ^ 20 := by ring
          _ = (n : ℝ) := hr20
      calc Real.exp (-((n : ℝ) * α n)) ≤ Real.exp (-((r n) ^ 10)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ ((6 : ℝ) / (r n) ^ 10) ^ 6 :=
            exp_neg_le_div_pow 6 (by norm_num) (pow_pos (r_pos hn) 10)
    have hfinal : 16 * (n : ℝ) * (T n) ^ 3 * (q n) ^ n ≤ 2 * T n := by
      have hrpos : 0 < r n := r_pos hn
      have hTlt : T n ≤ (r n) ^ 10 := (T_lt_r10 hn).le
      have hr10_ge : (1024 : ℝ) ≤ (r n) ^ 10 := by
        have := pow_le_pow_left₀ (by norm_num) hr 10
        norm_num at this; exact this
      calc 16 * (n : ℝ) * (T n) ^ 3 * (q n) ^ n
          ≤ 16 * (r n) ^ 20 * ((r n) ^ 10) ^ 3 * (6 / (r n) ^ 10) ^ 6 := by
            rw [← r_pow_20 hn]; gcongr
        _ = 746496 / (r n) ^ 10 := by field_simp; ring
        _ ≤ 746496 / 1024 := by gcongr
        _ ≤ 2 * T n := by linarith
    exact hle1.trans (hle2.trans hfinal)
  rw [abs_le]
  constructor <;> linarith

private lemma σsq_bounds {n : ℕ} (hr : 2 ≤ r n) :
    (T n) ^ 3 / 4 ≤ σsq n ∧ σsq n ≤ 2049 * (T n) ^ 3 := by
  have hn := n_ge_one_of_r_ge_two hr
  have hT_pos := T_pos hn
  have hT512 := T_ge_512 hr
  have hT_le_n := T_le_n hn
  have hα_pos := α_pos hn
  set M := Nat.floor (T n)
  have hM_pos : 0 < M := Nat.floor_pos.mpr (by linarith)
  have hM_le_T : (M : ℝ) ≤ T n := Nat.floor_le hT_pos.le
  have hM_le_n : M ≤ n := Nat.floor_le_of_le (by exact_mod_cast hT_le_n)
  have hM_ge : T n / 2 ≤ (M : ℝ) := by
    have := Nat.sub_one_lt_floor (T n); linarith
  have hsplit : Icc 1 n = Icc 1 M ∪ Ioc M n := by
    ext k; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 M) (Ioc M n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [mem_Icc, mem_Ioc] at hk1 hk2; omega
  have hσ_split : σsq n = (∑ k ∈ Icc 1 M, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2) +
      ∑ k ∈ Ioc M n, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
    unfold σsq; rw [hsplit, sum_union hdisj]
  constructor
  · -- Lower bound
    have htail_nonneg : 0 ≤ ∑ k ∈ Ioc M n, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
      apply sum_nonneg; intro k _
      have hqn0 : 0 ≤ (q n) ^ k := pow_nonneg (q_pos n).le k
      positivity
    have hhead_ge : (T n) ^ 3 / 4 ≤ ∑ k ∈ Icc 1 M, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
      calc (T n) ^ 3 / 4
          ≤ (M : ℝ) * ((T n) ^ 2 / 2) := by nlinarith
        _ = ∑ _k ∈ Icc 1 M, (T n) ^ 2 / 2 := by simp
        _ ≤ ∑ k ∈ Icc 1 M, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
            apply sum_le_sum; intro k hk
            rw [mem_Icc] at hk
            rw [q_pow_eq_exp]
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hx0 : 0 < (k : ℝ) * α n := mul_pos hkpos hα_pos
            have hx1 : (k : ℝ) * α n ≤ 1 := by
              have hkT : (k : ℝ) ≤ T n := le_trans (by exact_mod_cast hk.2) hM_le_T
              unfold α; rw [mul_inv_le_iff₀ hT_pos]; linarith
            have h1 := exp_neg_div_one_sub_sq_ge hx0 hx1
            have h2 : (T n) ^ 2 / 2 = (k : ℝ) ^ 2 * (1 / (2 * ((k : ℝ) * α n) ^ 2)) := by
              unfold α; field_simp
            rw [h2, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    linarith
  · -- Upper bound
    have hhead_le : ∑ k ∈ Icc 1 M, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 ≤ (T n) ^ 3 := by
      calc ∑ k ∈ Icc 1 M, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2
          ≤ ∑ _k ∈ Icc 1 M, (T n) ^ 2 := by
            apply sum_le_sum; intro k hk
            rw [mem_Icc] at hk
            rw [q_pow_eq_exp]
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hx0 : 0 < (k : ℝ) * α n := mul_pos hkpos hα_pos
            have h1 := exp_neg_div_one_sub_sq_le_inv_sq hx0
            have h2 : (T n) ^ 2 = (k : ℝ) ^ 2 * (1 / ((k : ℝ) * α n) ^ 2) := by
              unfold α; field_simp
            rw [h2, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (M : ℝ) * (T n) ^ 2 := by simp
        _ ≤ (T n) ^ 3 := by nlinarith
    have htail_le : ∑ k ∈ Ioc M n, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 ≤ 2048 * (T n) ^ 3 := by
      calc ∑ k ∈ Ioc M n, (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2
          ≤ ∑ k ∈ Ioc M n, (1024 * (T n) ^ 4) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
            apply sum_le_sum; intro k hk
            rw [mem_Ioc] at hk
            rw [q_pow_eq_exp]
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hx1 : 1 ≤ (k : ℝ) * α n := by
              have hTk : T n < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (T n)) (by exact_mod_cast hk.1)
              unfold α; rw [le_mul_inv_iff₀ hT_pos]; linarith
            have hden : (1 : ℝ) / 2 ≤ 1 - Real.exp (-((k : ℝ) * α n)) := one_sub_exp_neg_ge_half hx1
            have hexp : Real.exp (-((k : ℝ) * α n)) ≤ (4 / ((k : ℝ) * α n)) ^ 4 :=
              exp_neg_le_div_pow 4 (by norm_num) (by linarith)
            have h1 : (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) * α n)) /
                (1 - Real.exp (-((k : ℝ) * α n))) ^ 2 ≤
                (k : ℝ) ^ 2 * (4 / ((k : ℝ) * α n)) ^ 4 / (1 / 2 : ℝ) ^ 2 := by
              gcongr
            have h2 : (k : ℝ) ^ 2 * (4 / ((k : ℝ) * α n)) ^ 4 / (1 / 2 : ℝ) ^ 2 =
                1024 * (T n) ^ 4 * (1 / (k : ℝ) ^ 2) := by
              unfold α; field_simp; ring
            linarith
        _ = 1024 * (T n) ^ 4 * ∑ k ∈ Ioc M n, (1 : ℝ) / (k : ℝ) ^ 2 := (mul_sum _ _ _).symm
        _ ≤ 1024 * (T n) ^ 4 * (1 / (M : ℝ)) := by
            gcongr; exact sum_Ioc_inv_sq_le M n hM_pos
        _ ≤ 2048 * (T n) ^ 3 := by
            rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
            nlinarith [pow_nonneg hT_pos.le 3]
    linarith

private lemma σ_bounds {n : ℕ} (hr : 2 ≤ r n) :
    (r n) ^ 15 / 6 ≤ σ n ∧ σ n ≤ 46 * (r n) ^ 15 := by
  have hn := n_ge_one_of_r_ge_two hr
  have hrpos := r_pos hn
  have ⟨hlo, hhi⟩ := σsq_bounds hr
  unfold σ
  constructor
  · rw [Real.le_sqrt (by positivity) (by linarith [pow_pos (T_pos hn) 3])]
    have hT := half_r10_le_T hn
    have hT3 : ((r n) ^ 10 / 2) ^ 3 ≤ (T n) ^ 3 := pow_le_pow_left₀ (by positivity) hT 3
    have hcalc : ((r n) ^ 15 / 6) ^ 2 ≤ ((r n) ^ 10 / 2) ^ 3 / 4 := by
      have : ((r n) ^ 15 / 6) ^ 2 = (r n) ^ 30 / 36 := by ring
      have : ((r n) ^ 10 / 2) ^ 3 / 4 = (r n) ^ 30 / 32 := by ring
      have : 0 ≤ (r n) ^ 30 := pow_nonneg hrpos.le 30
      linarith
    linarith
  · rw [Real.sqrt_le_left (by positivity)]
    have hT := (T_lt_r10 hn).le
    have hT3 : (T n) ^ 3 ≤ ((r n) ^ 10) ^ 3 := pow_le_pow_left₀ (T_pos hn).le hT 3
    have : ((r n) ^ 10) ^ 3 = (r n) ^ 30 := by ring
    have : (46 * (r n) ^ 15) ^ 2 = 2116 * (r n) ^ 30 := by ring
    have : 0 ≤ (r n) ^ 30 := pow_nonneg hrpos.le 30
    linarith

private lemma σ_pos {n : ℕ} (hr : 2 ≤ r n) : 0 < σ n := by
  have hn := n_ge_one_of_r_ge_two hr
  have := (σ_bounds hr).1
  have : 0 < (r n) ^ 15 / 6 := div_pos (pow_pos (r_pos hn) 15) (by norm_num)
  linarith

private lemma σ_sq {n : ℕ} (hr : 2 ≤ r n) : (σ n) ^ 2 = σsq n := by
  have hn := n_ge_one_of_r_ge_two hr
  have hT_pos := T_pos hn
  have h0 : 0 ≤ σsq n := le_trans (by positivity) (σsq_bounds hr).1
  exact Real.sq_sqrt h0

private lemma σ_mul_δ_ge {n : ℕ} (hr : 2 ≤ r n) : r n / 6 ≤ σ n * δ n := by
  have hn := n_ge_one_of_r_ge_two hr
  have hrpos := r_pos hn
  have h1 := (σ_bounds hr).1
  unfold δ
  calc r n / 6 = (r n) ^ 15 / 6 * ((r n) ^ 14)⁻¹ := by field_simp
    _ ≤ σ n * ((r n) ^ 14)⁻¹ := by gcongr

private lemma κ3_le {n : ℕ} (hr : 2 ≤ r n) : κ3 n ≤ 40000 * (T n) ^ 4 := by
  have hn := n_ge_one_of_r_ge_two hr
  have hT_pos := T_pos hn
  have hT512 := T_ge_512 hr
  have hT_le_n := T_le_n hn
  have hα_pos := α_pos hn
  set M := Nat.floor (T n)
  have hM_pos : 0 < M := Nat.floor_pos.mpr (by linarith)
  have hM_le_T : (M : ℝ) ≤ T n := Nat.floor_le hT_pos.le
  have hM_le_n : M ≤ n := Nat.floor_le_of_le (by exact_mod_cast hT_le_n)
  have hM_ge : T n / 2 ≤ (M : ℝ) := by
    have := Nat.sub_one_lt_floor (T n); linarith
  have hsplit : Icc 1 n = Icc 1 M ∪ Ioc M n := by
    ext k; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 M) (Ioc M n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [mem_Icc, mem_Ioc] at hk1 hk2; omega
  unfold κ3
  rw [hsplit, sum_union hdisj]
  have hhead : (∑ k ∈ Icc 1 M, ((q n) ^ k / (1 - (q n) ^ k) + ((q n) ^ k / (1 - (q n) ^ k)) ^ 2 +
      ((q n) ^ k / (1 - (q n) ^ k)) ^ 3) * (k : ℝ) ^ 3) ≤ 3 * (T n) ^ 4 := by
    calc ∑ k ∈ Icc 1 M, ((q n) ^ k / (1 - (q n) ^ k) + ((q n) ^ k / (1 - (q n) ^ k)) ^ 2 +
            ((q n) ^ k / (1 - (q n) ^ k)) ^ 3) * (k : ℝ) ^ 3
        ≤ ∑ _k ∈ Icc 1 M, 3 * (T n) ^ 3 := by
          apply sum_le_sum; intro k hk
          rw [mem_Icc] at hk
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          set x := (k : ℝ) * α n
          have hx0 : 0 < x := mul_pos hkpos hα_pos
          have hx1 : x ≤ 1 := by
            have hkT : (k : ℝ) ≤ T n := le_trans (by exact_mod_cast hk.2) hM_le_T
            change (k : ℝ) * (T n)⁻¹ ≤ 1
            rw [mul_inv_le_iff₀ hT_pos]; linarith
          set b := (q n) ^ k / (1 - (q n) ^ k)
          have hb_nonneg : 0 ≤ b := by
            have hq0 : 0 < q n := q_pos n
            have hden : 0 < 1 - (q n) ^ k :=
              sub_pos.mpr (pow_lt_one₀ hq0.le (q_lt_one hn) (by omega))
            positivity
          have hb_le : b ≤ x⁻¹ := by
            rw [show b = Real.exp (-x) / (1 - Real.exp (-x)) by simp [b, q_pow_eq_exp, x],
              ← one_div, le_div_iff₀' hx0, ← mul_div_assoc]
            exact mul_exp_neg_div_one_sub_le_one hx0
          have hinv_ge : 1 ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr hx1
          have hb1 : b ≤ (x⁻¹) ^ 3 := hb_le.trans (by
            have : (x⁻¹) ^ 1 ≤ (x⁻¹) ^ 3 := pow_le_pow_right₀ hinv_ge (by norm_num)
            simpa using this)
          have hb2 : b ^ 2 ≤ (x⁻¹) ^ 3 := by
            have : b ^ 2 ≤ (x⁻¹) ^ 2 := pow_le_pow_left₀ hb_nonneg hb_le 2
            exact this.trans (pow_le_pow_right₀ hinv_ge (by norm_num))
          have hb3 : b ^ 3 ≤ (x⁻¹) ^ 3 := pow_le_pow_left₀ hb_nonneg hb_le 3
          have hk3 : (x⁻¹) ^ 3 * (k : ℝ) ^ 3 = (T n) ^ 3 := by
            simp only [x, α]; field_simp
          calc (b + b ^ 2 + b ^ 3) * (k : ℝ) ^ 3
              ≤ (3 * (x⁻¹) ^ 3) * (k : ℝ) ^ 3 := by
                gcongr; linarith
            _ = 3 * ((x⁻¹) ^ 3 * (k : ℝ) ^ 3) := by ring
            _ = 3 * (T n) ^ 3 := by rw [hk3]
      _ = (M : ℝ) * (3 * (T n) ^ 3) := by simp
      _ ≤ 3 * (T n) ^ 4 := by nlinarith [pow_nonneg hT_pos.le 3]
  have htail : (∑ k ∈ Ioc M n, ((q n) ^ k / (1 - (q n) ^ k) + ((q n) ^ k / (1 - (q n) ^ k)) ^ 2 +
      ((q n) ^ k / (1 - (q n) ^ k)) ^ 3) * (k : ℝ) ^ 3) ≤ 37500 * (T n) ^ 4 := by
    calc ∑ k ∈ Ioc M n, ((q n) ^ k / (1 - (q n) ^ k) + ((q n) ^ k / (1 - (q n) ^ k)) ^ 2 +
            ((q n) ^ k / (1 - (q n) ^ k)) ^ 3) * (k : ℝ) ^ 3
        ≤ ∑ k ∈ Ioc M n, (18750 * (T n) ^ 5) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          apply sum_le_sum; intro k hk
          rw [mem_Ioc] at hk
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          set x := (k : ℝ) * α n
          have hx1 : 1 ≤ x := by
            have hTk : T n < (k : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one (T n)) (by exact_mod_cast hk.1)
            change 1 ≤ (k : ℝ) * (T n)⁻¹
            rw [le_mul_inv_iff₀ hT_pos]; linarith
          set b := (q n) ^ k / (1 - (q n) ^ k)
          have hb_eq : b = Real.exp (-x) / (1 - Real.exp (-x)) := by simp [b, q_pow_eq_exp, x]
          have hden : (1 : ℝ) / 2 ≤ 1 - Real.exp (-x) := one_sub_exp_neg_ge_half hx1
          have hb_nonneg : 0 ≤ b := by rw [hb_eq]; positivity
          have hb_le_exp : b ≤ 2 * Real.exp (-x) := by
            rw [hb_eq, div_le_iff₀ (by linarith)]
            nlinarith [Real.exp_pos (-x)]
          have hb_le_one : b ≤ 1 := by
            have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
            have h2 : Real.exp (-1) ≤ 1 / 2 := by
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ (by norm_num) (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))
            linarith
          have hb_sum : b + b ^ 2 + b ^ 3 ≤ 6 * Real.exp (-x) := by
            have hb2 : b ^ 2 ≤ b := by nlinarith
            have hb3 : b ^ 3 ≤ b := by nlinarith [sq_nonneg b]
            linarith
          have hexp : Real.exp (-x) ≤ (5 / x) ^ 5 := exp_neg_le_div_pow 5 (by norm_num) (by linarith)
          have halg : 6 * (5 / x) ^ 5 * (k : ℝ) ^ 3 = 18750 * (T n) ^ 5 * (1 / (k : ℝ) ^ 2) := by
            simp only [x, α]; field_simp; ring
          calc (b + b ^ 2 + b ^ 3) * (k : ℝ) ^ 3
              ≤ 6 * Real.exp (-x) * (k : ℝ) ^ 3 := by gcongr
            _ ≤ 6 * (5 / x) ^ 5 * (k : ℝ) ^ 3 := by gcongr
            _ = 18750 * (T n) ^ 5 * (1 / (k : ℝ) ^ 2) := halg
      _ = 18750 * (T n) ^ 5 * ∑ k ∈ Ioc M n, (1 : ℝ) / (k : ℝ) ^ 2 := (mul_sum _ _ _).symm
      _ ≤ 18750 * (T n) ^ 5 * (1 / (M : ℝ)) := by
          gcongr; exact sum_Ioc_inv_sq_le M n hM_pos
      _ ≤ 37500 * (T n) ^ 4 := by
          rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
          nlinarith [pow_nonneg hT_pos.le 4]
  linarith [pow_nonneg hT_pos.le 4]

/-! ### Section 4: Central Arc Estimates -/

private lemma central_arc_pointwise {n m : ℕ} (hr : 2 ≤ r n) (hm : m ≤ n)
    {θ : ℝ} (hθ : |θ| ≤ δ n) :
    ∃ E : ℂ,
      Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ) =
        Complex.exp ((-(σsq n * θ ^ 2 / 2 : ℝ) : ℂ) + E) ∧
      ‖E‖ ≤ (5 * T n + (m : ℝ)) * δ n + κ3 n * (δ n) ^ 3 := by
  have hn := n_ge_one_of_r_ge_two hr
  have hT_pos := T_pos hn
  have hα_pos := α_pos hn
  have hq0 := q_pos n
  have hq1 := q_lt_one hn
  -- For each k ∈ Icc 1 n, let w k = b k * (exp (I * k * θ) - 1)
  let b : ℕ → ℝ := fun k => (q n) ^ k / (1 - (q n) ^ k)
  let w : ℕ → ℂ := fun k => (b k : ℂ) * (Complex.exp (Complex.I * ((k : ℝ) * θ)) - 1)
  have hw_norm : ∀ k ∈ Icc 1 n, ‖w k‖ ≤ 1 / 2 := by
    intro k hk
    rw [mem_Icc] at hk
    have h1qk : 0 < 1 - (q n) ^ k :=
      sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    have hb_nonneg : 0 ≤ b k := by dsimp [b]; positivity
    have hbk_le : (k : ℝ) * b k ≤ T n := by
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hx0 : 0 < (k : ℝ) * α n := mul_pos hkpos hα_pos
      have h1 := mul_exp_neg_div_one_sub_le_one hx0
      have h2 : (k : ℝ) * b k = ((k : ℝ) * α n * Real.exp (-((k : ℝ) * α n)) /
          (1 - Real.exp (-((k : ℝ) * α n)))) * T n := by
        simp only [b, q_pow_eq_exp, α]; field_simp
      rw [h2]
      nlinarith
    calc ‖w k‖ = b k * ‖Complex.exp (Complex.I * ((k : ℝ) * θ)) - 1‖ := by
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb_nonneg]
      _ ≤ b k * |(k : ℝ) * θ| := by
          gcongr
          simpa [Complex.ofReal_mul] using norm_exp_I_mul_sub_one_le ((k : ℝ) * θ)
      _ = ((k : ℝ) * b k) * |θ| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; ring
      _ ≤ T n * δ n := by gcongr
      _ ≤ 1 / 2 := T_mul_δ_le_half hr
  have hfactor : ∀ k ∈ Icc 1 n,
      ((1 - (q n) ^ k : ℝ) : ℂ) / (1 - ((q n) ^ k : ℂ) * Complex.exp (Complex.I * k * θ)) =
        Complex.exp (Complex.log (1 - w k)⁻¹) := by
    intro k hk
    rw [mem_Icc] at hk
    have h1qk : 1 - (q n) ^ k ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
    have h1qk_c : (1 - ((q n) ^ k : ℂ)) ≠ 0 := by exact_mod_cast h1qk
    have h1w : 1 - w k = (1 - ((q n) ^ k : ℂ) * Complex.exp (Complex.I * k * θ)) /
        ((1 - (q n) ^ k : ℝ) : ℂ) := by
      simp only [w, b]
      push_cast
      rw [show Complex.I * ((k : ℂ) * (θ : ℂ)) = Complex.I * (k : ℂ) * (θ : ℂ) by ring]
      field_simp [h1qk_c]
      ring
    have h1w_ne : 1 - w k ≠ 0 := by
      intro hzero
      have h1 : w k = 1 := (sub_eq_zero.mp hzero).symm
      have h2 := hw_norm k (mem_Icc.mpr hk)
      rw [h1, norm_one] at h2; norm_num at h2
    rw [Complex.exp_log (inv_ne_zero h1w_ne), h1w, inv_div]
  have hPhi_exp : Phi n (q n) θ = Complex.exp (∑ k ∈ Icc 1 n, Complex.log (1 - w k)⁻¹) := by
    unfold Phi
    rw [prod_congr rfl hfactor, Complex.exp_sum]
  -- Decompose each log (1 - w k)⁻¹ = I * (k * b k) * θ - (1/2) * (b k + b k^2) * k^2 * θ^2 + err k
  let err : ℕ → ℂ := fun k =>
    Complex.log (1 - w k)⁻¹ -
      (Complex.I * ((k : ℝ) * b k * θ : ℝ) -
        (((k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2) * θ ^ 2 / 2 : ℝ))
  have herr_norm : ∀ k ∈ Icc 1 n,
      ‖err k‖ ≤ (b k + (b k) ^ 2 + (b k) ^ 3) * (k : ℝ) ^ 3 * |θ| ^ 3 := by
    intro k hk
    rw [mem_Icc] at hk
    have h1qk : 0 < 1 - (q n) ^ k :=
      sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    have hb_nonneg : 0 ≤ b k := by dsimp [b]; positivity
    set t : ℝ := (k : ℝ) * θ
    have hbb : b k + (b k) ^ 2 = (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
      dsimp [b]; field_simp [h1qk.ne']; ring
    have hdecomp : err k =
        (Complex.log (1 - w k)⁻¹ - (w k + (w k) ^ 2 / 2)) +
        (b k : ℂ) * (Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2) +
        ((b k : ℂ) ^ 2 / 2) * ((Complex.exp (Complex.I * t) - 1 - Complex.I * t) *
          (Complex.exp (Complex.I * t) - 1 + Complex.I * t)) := by
      dsimp [err, w]
      have h1_real : (k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 * θ ^ 2 / 2 =
          (b k + (b k) ^ 2) * t ^ 2 / 2 := by
        rw [hbb]; dsimp [t]; ring
      have h1 : (((k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 * θ ^ 2 / 2 : ℝ) : ℂ) =
          ((b k : ℂ) + (b k : ℂ) ^ 2) * (t : ℂ) ^ 2 / 2 := by
        rw [h1_real]; push_cast; rfl
      rw [h1]
      simp only [t]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hdecomp]
    have h1 : ‖Complex.log (1 - w k)⁻¹ - (w k + (w k) ^ 2 / 2)‖ ≤ (b k) ^ 3 * |t| ^ 3 := by
      calc ‖Complex.log (1 - w k)⁻¹ - (w k + (w k) ^ 2 / 2)‖
          ≤ ‖w k‖ ^ 3 := norm_log_one_sub_inv_taylor2_le (hw_norm k (mem_Icc.mpr hk))
        _ ≤ (b k * |t|) ^ 3 := by
            gcongr
            dsimp [w]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb_nonneg]
            gcongr
            simpa [t, Complex.ofReal_mul] using norm_exp_I_mul_sub_one_le t
        _ = (b k) ^ 3 * |t| ^ 3 := by ring
    have h2 : ‖(b k : ℂ) * (Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2)‖ ≤
        b k * (|t| ^ 3 / 6) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb_nonneg]
      gcongr; exact norm_exp_I_mul_taylor2_le t
    have h3 : ‖((b k : ℂ) ^ 2 / 2) * ((Complex.exp (Complex.I * t) - 1 - Complex.I * t) *
          (Complex.exp (Complex.I * t) - 1 + Complex.I * t))‖ ≤ (b k) ^ 2 / 2 * |t| ^ 3 := by
      rw [norm_mul, norm_mul, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hb_nonneg, RCLike.norm_ofNat]
      have ha : ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ t ^ 2 / 2 :=
        norm_exp_I_mul_sub_one_sub_le t
      have hb' : ‖Complex.exp (Complex.I * t) - 1 + Complex.I * t‖ ≤ 2 * |t| := by
        calc ‖Complex.exp (Complex.I * t) - 1 + Complex.I * t‖
            ≤ ‖Complex.exp (Complex.I * t) - 1‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
          _ ≤ |t| + |t| := by
              gcongr
              · exact norm_exp_I_mul_sub_one_le t
              · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ = 2 * |t| := by ring
      have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      calc (b k) ^ 2 / 2 * (‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ *
              ‖Complex.exp (Complex.I * t) - 1 + Complex.I * t‖)
          ≤ (b k) ^ 2 / 2 * ((t ^ 2 / 2) * (2 * |t|)) := by gcongr
        _ = (b k) ^ 2 / 2 * |t| ^ 3 := by rw [hsq]; ring
    have ht3 : |t| ^ 3 = (k : ℝ) ^ 3 * |θ| ^ 3 := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      simp only [t, abs_mul, abs_of_nonneg hk_nn]; ring
    calc ‖(Complex.log (1 - w k)⁻¹ - (w k + (w k) ^ 2 / 2)) +
            (b k : ℂ) * (Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2) +
            ((b k : ℂ) ^ 2 / 2) * ((Complex.exp (Complex.I * t) - 1 - Complex.I * t) *
              (Complex.exp (Complex.I * t) - 1 + Complex.I * t))‖
        ≤ ‖Complex.log (1 - w k)⁻¹ - (w k + (w k) ^ 2 / 2)‖ +
          ‖(b k : ℂ) * (Complex.exp (Complex.I * t) - 1 - Complex.I * t + (t : ℂ) ^ 2 / 2)‖ +
          ‖((b k : ℂ) ^ 2 / 2) * ((Complex.exp (Complex.I * t) - 1 - Complex.I * t) *
            (Complex.exp (Complex.I * t) - 1 + Complex.I * t))‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ (b k) ^ 3 * |t| ^ 3 + b k * (|t| ^ 3 / 6) + (b k) ^ 2 / 2 * |t| ^ 3 := by linarith
      _ ≤ (b k + (b k) ^ 2 + (b k) ^ 3) * |t| ^ 3 := by
          have ht3_nn : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
          nlinarith [sq_nonneg (b k)]
      _ = (b k + (b k) ^ 2 + (b k) ^ 3) * (k : ℝ) ^ 3 * |θ| ^ 3 := by rw [ht3]; ring
  let E : ℂ := Complex.I * (((μ n - (n : ℝ) + (m : ℝ)) * θ : ℝ) : ℂ) + ∑ k ∈ Icc 1 n, err k
  refine ⟨E, ?_, ?_⟩
  · rw [hPhi_exp, ← Complex.exp_add]
    congr 1
    have hsum_log : (∑ k ∈ Icc 1 n, Complex.log (1 - w k)⁻¹) =
        Complex.I * ((μ n * θ : ℝ) : ℂ) - ((σsq n * θ ^ 2 / 2 : ℝ) : ℂ) +
          ∑ k ∈ Icc 1 n, err k := by
      have hterm : ∀ k ∈ Icc 1 n, Complex.log (1 - w k)⁻¹ =
          (Complex.I * ((k : ℝ) * b k * θ : ℝ) -
            (((k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2) * θ ^ 2 / 2 : ℝ)) + err k := by
        intro k _; dsimp [err]; ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib]
      congr 1; congr 1
      · simp_rw [show ∀ k : ℕ, Complex.I * (((k : ℝ) * b k * θ : ℝ) : ℂ) =
            (Complex.I * (θ : ℂ)) * (((k : ℝ) * (q n) ^ k / (1 - (q n) ^ k) : ℝ) : ℂ) by
              intro k; simp only [b]; push_cast; ring]
        rw [← mul_sum, ← Complex.ofReal_sum]
        unfold μ; push_cast; ring
      · simp_rw [show ∀ k : ℕ, (((k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 * θ ^ 2 / 2 : ℝ) : ℂ) =
            ((((k : ℝ) ^ 2 * (q n) ^ k / (1 - (q n) ^ k) ^ 2 : ℝ) : ℂ)) * ((θ ^ 2 / 2 : ℝ) : ℂ) by
              intro k; push_cast; ring]
        rw [← sum_mul, ← Complex.ofReal_sum]
        unfold σsq; push_cast; ring
    rw [hsum_log]
    have hcast_nm : ((n - m : ℕ) : ℂ) = (n : ℂ) - (m : ℂ) := by
      rw [Nat.cast_sub hm]
    rw [hcast_nm]
    dsimp [E]
    push_cast
    ring
  · calc ‖E‖ ≤ ‖Complex.I * (((μ n - (n : ℝ) + (m : ℝ)) * θ : ℝ) : ℂ)‖ +
            ‖∑ k ∈ Icc 1 n, err k‖ := norm_add_le _ _
      _ ≤ (5 * T n + (m : ℝ)) * δ n + κ3 n * (δ n) ^ 3 := by
          apply add_le_add
          · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have h1 : |μ n - (n : ℝ) + (m : ℝ)| ≤ 5 * T n + (m : ℝ) := by
              calc |μ n - (n : ℝ) + (m : ℝ)| ≤ |μ n - (n : ℝ)| + |(m : ℝ)| := abs_add_le _ _
                _ ≤ 5 * T n + (m : ℝ) := by
                    rw [abs_of_nonneg (a := (m : ℝ)) (Nat.cast_nonneg m)]
                    linarith [abs_μ_sub_n_le hr]
            exact mul_le_mul h1 hθ (abs_nonneg θ) (by positivity)
          · calc ‖∑ k ∈ Icc 1 n, err k‖ ≤ ∑ k ∈ Icc 1 n, ‖err k‖ := norm_sum_le _ _
              _ ≤ ∑ k ∈ Icc 1 n, (b k + (b k) ^ 2 + (b k) ^ 3) * (k : ℝ) ^ 3 * |θ| ^ 3 :=
                  sum_le_sum herr_norm
              _ = κ3 n * |θ| ^ 3 := by rw [← sum_mul]; rfl
              _ ≤ κ3 n * (δ n) ^ 3 := by
                  have hκnn : 0 ≤ κ3 n := by
                    unfold κ3; apply sum_nonneg; intro k hk
                    rw [mem_Icc] at hk
                    have hden : 0 < 1 - (q n) ^ k :=
                      sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
                    positivity
                  gcongr

private lemma central_arc_diff_le {n m : ℕ} (hr : 2 ≤ r n) (hm : m ≤ n)
    {η : ℝ} (hη_ge : (5 * T n + (m : ℝ)) * δ n + κ3 n * (δ n) ^ 3 ≤ η) (hη1 : η ≤ 1)
    {θ : ℝ} (hθ : |θ| ≤ δ n) :
    ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ) -
        (Real.exp (-(σsq n * θ ^ 2 / 2)) : ℂ)‖ ≤
      2 * η * Real.exp (-(σsq n * θ ^ 2 / 2)) := by
  obtain ⟨E, hEq, hEnorm⟩ := central_arc_pointwise hr hm hθ
  have hE1 : ‖E‖ ≤ 1 := hEnorm.trans (hη_ge.trans hη1)
  rw [hEq, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg, ← mul_sub_one, norm_mul]
  have hnorm_real : ‖Complex.exp (-(σsq n * θ ^ 2 / 2 : ℝ) : ℂ)‖ =
      Real.exp (-(σsq n * θ ^ 2 / 2)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  rw [hnorm_real, mul_comm]
  have hsub : ‖Complex.exp E - 1‖ ≤ 2 * η :=
    (Complex.norm_exp_sub_one_le hE1).trans (by linarith)
  exact mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le

private lemma central_arc_norm_le {n : ℕ} (hr : 2 ≤ r n)
    (hη : 5 * T n * δ n + κ3 n * (δ n) ^ 3 ≤ 1 / 2)
    {θ : ℝ} (hθ : |θ| ≤ δ n) :
    ‖Phi n (q n) θ‖ ≤ 2 * Real.exp (-(σsq n * θ ^ 2 / 2)) := by
  have hdiff := central_arc_diff_le hr (Nat.zero_le n) (η := 1 / 2)
    (by simpa using hη) (by norm_num) hθ
  have hnorm_exp : ‖Complex.exp (-Complex.I * ((n - 0 : ℕ) : ℂ) * θ)‖ = 1 := by
    rw [show -Complex.I * ((n - 0 : ℕ) : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I by
      simp; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 : ‖Phi n (q n) θ‖ = ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - 0 : ℕ) : ℂ) * θ)‖ := by
    rw [norm_mul, hnorm_exp, mul_one]
  rw [h1]
  have htri : ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - 0 : ℕ) : ℂ) * θ)‖ ≤
      ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - 0 : ℕ) : ℂ) * θ) -
        (Real.exp (-(σsq n * θ ^ 2 / 2)) : ℂ)‖ +
      ‖(Real.exp (-(σsq n * θ ^ 2 / 2)) : ℂ)‖ := norm_le_norm_sub_add _ _
  have hr2 : ‖(Real.exp (-(σsq n * θ ^ 2 / 2)) : ℂ)‖ = Real.exp (-(σsq n * θ ^ 2 / 2)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  linarith

private lemma gaussian_scale_integral {n : ℕ} (hr : 2 ≤ r n) :
    σ n * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) =
      ∫ u in (-(σ n * δ n))..(σ n * δ n), Real.exp (-(u ^ 2 / 2)) := by
  have hσ_pos := σ_pos hr
  have hσ2 := σ_sq hr
  have heq : (fun θ : ℝ => Real.exp (-(σsq n * θ ^ 2 / 2))) =
      fun θ => (fun u => Real.exp (-(u ^ 2 / 2))) (σ n * θ) := by
    funext θ; congr 1; rw [← hσ2]; ring
  rw [heq]
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u : ℝ => Real.exp (-(u ^ 2 / 2))) (a := -δ n) (b := δ n) (σ n)
  simpa [smul_eq_mul, mul_neg] using hsub

private lemma gaussian_full_integral :
    (∫ u : ℝ, Real.exp (-(u ^ 2 / 2))) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have heq : (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      fun u : ℝ => Real.exp (-(u ^ 2 / 2)) := by
    funext u; congr 1; ring
  rw [heq] at h
  rw [h]
  congr 1; ring

private lemma gaussian_interval_le_full {M : ℝ} (hM : 0 ≤ M) :
    (∫ u in (-M)..M, Real.exp (-(u ^ 2 / 2))) ≤ Real.sqrt (2 * Real.pi) := by
  rw [← gaussian_full_integral, intervalIntegral.integral_of_le (by linarith)]
  have hint : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) := by
    have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    convert h using 1; funext u; congr 1; ring
  exact MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)

private lemma gaussian_interval_tendsto :
    Tendsto (fun M : ℝ => ∫ u in (-M)..M, Real.exp (-(u ^ 2 / 2))) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  rw [← gaussian_full_integral]
  have hint : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) := by
    have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    convert h using 1; funext u; congr 1; ring
  exact MeasureTheory.intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id

/-! ### Section 5: Outer Arc Estimates -/

private lemma outer_arc_norm_le {n : ℕ} (hr : 2 ≤ r n) {θ : ℝ}
    (hlo : δ n ≤ |θ|) (hhi : |θ| ≤ Real.pi) :
    ‖Phi n (q n) θ‖ ≤ Real.exp (-(r n) ^ 2 / 44000) := by
  have hn := n_ge_one_of_r_ge_two hr
  have hT_pos := T_pos hn
  have hT512 := T_ge_512 hr
  have hT_le_n := T_le_n hn
  have hα_pos := α_pos hn
  have hq0 := q_pos n
  have hq1 := q_lt_one hn
  -- General upper bound via any subset S ⊆ Icc 1 n:
  -- ‖Phi n (q n) θ‖^2 = ∏ k ∈ Icc 1 n, (1 + u k)⁻¹ ≤ exp (- ∑ k ∈ S, u k / (1 + u k))
  let u : ℕ → ℝ := fun k =>
    4 * (q n) ^ k * (Real.sin ((k : ℝ) * θ / 2)) ^ 2 / (1 - (q n) ^ k) ^ 2
  have hu_nonneg : ∀ k ∈ Icc 1 n, 0 ≤ u k := by
    intro k _; dsimp [u]; positivity
  have hPhi_sq_le : ∀ S ⊆ Icc 1 n,
      ‖Phi n (q n) θ‖ ^ 2 ≤ Real.exp (-∑ k ∈ S, u k / (1 + u k)) := by
    intro S hS
    have hprod_sq : ‖Phi n (q n) θ‖ ^ 2 = ∏ k ∈ Icc 1 n, (1 + u k)⁻¹ := by
      unfold Phi
      rw [norm_prod, ← prod_pow]
      refine prod_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      have hqk0 : 0 < (q n) ^ k := pow_pos hq0 k
      have hqk1 : (q n) ^ k < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      have h1 := norm_one_sub_div_sq hqk0 hqk1 ((k : ℝ) * θ)
      simpa [u, Complex.ofReal_mul, mul_assoc] using h1
    rw [hprod_sq, ← Finset.sum_neg_distrib, Real.exp_sum]
    have hsub_le : (∏ k ∈ Icc 1 n, (1 + u k)⁻¹) ≤ ∏ k ∈ S, (1 + u k)⁻¹ := by
      rw [← prod_sdiff hS]
      have hle1 : (∏ k ∈ Icc 1 n \ S, (1 + u k)⁻¹) ≤ 1 := by
        apply prod_le_one
        · intro k hk
          have hmem := (mem_sdiff.mp hk).1
          exact inv_nonneg.mpr (by linarith [hu_nonneg k hmem])
        · intro k hk
          have hmem := (mem_sdiff.mp hk).1
          exact inv_le_one_of_one_le₀ (by linarith [hu_nonneg k hmem])
      have hS_nn : 0 ≤ ∏ k ∈ S, (1 + u k)⁻¹ := by
        apply prod_nonneg; intro k hk
        exact inv_nonneg.mpr (by linarith [hu_nonneg k (hS hk)])
      nlinarith
    refine hsub_le.trans (prod_le_prod (fun k hk => inv_nonneg.mpr (by linarith [hu_nonneg k (hS hk)])) ?_)
    intro k hk
    have huk := hu_nonneg k (hS hk)
    have h1 : (1 + u k)⁻¹ = -(u k / (1 + u k)) + 1 := by
      have hpos : 0 < 1 + u k := by linarith
      field_simp; ring
    rw [h1]
    exact Real.add_one_le_exp (-(u k / (1 + u k)))
  -- Sufficient to find S ⊆ Icc 1 n with ∑ k ∈ S, u k / (1 + u k) ≥ (r n)^2 / 22000
  suffices hsum_ge : ∃ S ⊆ Icc 1 n, (r n) ^ 2 / 22000 ≤ ∑ k ∈ S, u k / (1 + u k) by
    obtain ⟨S, hS, hge⟩ := hsum_ge
    have hsq : ‖Phi n (q n) θ‖ ^ 2 ≤ Real.exp (-((r n) ^ 2 / 22000)) :=
      (hPhi_sq_le S hS).trans (Real.exp_le_exp.mpr (by linarith))
    have hsqrt : ‖Phi n (q n) θ‖ ≤ Real.sqrt (Real.exp (-((r n) ^ 2 / 22000))) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    have hexp_sqrt : Real.sqrt (Real.exp (-((r n) ^ 2 / 22000))) = Real.exp (-(r n) ^ 2 / 44000) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1; ring
    linarith
  -- Split into Regime 4A: |θ| ≤ 4π / T, and Regime 4B: 4π / T < |θ| ≤ π
  by_cases hreg : |θ| ≤ 4 * Real.pi / T n
  · -- Regime 4A: S = Icc 1 ⌊T / 8⌋
    set M₁ := Nat.floor (T n / 8)
    have hM1_le : (M₁ : ℝ) ≤ T n / 8 := Nat.floor_le (by positivity)
    have hM1_ge : T n / 16 ≤ (M₁ : ℝ) := by
      have := Nat.sub_one_lt_floor (T n / 8); linarith
    have hM1_le_n : M₁ ≤ n := Nat.floor_le_of_le (by linarith)
    refine ⟨Icc 1 M₁, Icc_subset_Icc_right hM1_le_n, ?_⟩
    have hterm : ∀ k ∈ Icc 1 M₁,
        2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2 ≤ u k / (1 + u k) := by
      intro k hk
      rw [mem_Icc] at hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : (k : ℝ) ≤ T n / 8 := le_trans (by exact_mod_cast hk.2) hM1_le
      have hx0 : 0 < (k : ℝ) * α n := mul_pos hkpos hα_pos
      have hx1 : (k : ℝ) * α n ≤ 1 := by
        unfold α; rw [mul_inv_le_iff₀ hT_pos]; linarith
      have hq_ge : 1 / (2 * ((k : ℝ) * α n) ^ 2) ≤ (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
        rw [q_pow_eq_exp]; exact exp_neg_div_one_sub_sq_ge hx0 hx1
      -- |k * θ / 2| ≤ π / 4 ≤ π / 2
      have hang_nn : 0 ≤ (k : ℝ) * |θ| / 2 := by positivity
      have hang_le : (k : ℝ) * |θ| / 2 ≤ Real.pi / 2 := by
        calc (k : ℝ) * |θ| / 2 ≤ (T n / 8) * (4 * Real.pi / T n) / 2 := by gcongr
          _ = Real.pi / 4 := by field_simp; ring
          _ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hsin : (k : ℝ) * |θ| / Real.pi ≤ Real.sin ((k : ℝ) * |θ| / 2) := by
        have hJ := Real.mul_le_sin hang_nn hang_le
        linarith [show 2 / Real.pi * ((k : ℝ) * |θ| / 2) = (k : ℝ) * |θ| / Real.pi by ring]
      have hsin_sq : ((k : ℝ) * |θ| / Real.pi) ^ 2 ≤ (Real.sin ((k : ℝ) * θ / 2)) ^ 2 := by
        have habs_sin : (Real.sin ((k : ℝ) * θ / 2)) ^ 2 = (Real.sin ((k : ℝ) * |θ| / 2)) ^ 2 := by
          rcases le_total 0 θ with h | h
          · simp [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, neg_div, Real.sin_neg, neg_sq]
        rw [habs_sin]
        exact pow_le_pow_left₀ (by positivity) hsin 2
      set c := 2 / Real.pi ^ 2 * (T n) ^ 2 * |θ| ^ 2
      have hc_nn : 0 ≤ c := by positivity
      have hc_le_32 : c ≤ 32 := by
        have hθ2 : |θ| ^ 2 ≤ (4 * Real.pi / T n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hreg 2
        calc c = 2 / Real.pi ^ 2 * (T n) ^ 2 * |θ| ^ 2 := rfl
          _ ≤ 2 / Real.pi ^ 2 * (T n) ^ 2 * (4 * Real.pi / T n) ^ 2 := by gcongr
          _ = 32 := by field_simp [Real.pi_ne_zero, hT_pos.ne']; ring
      have hc_le_u : c ≤ u k := by
        have hu_eq : u k = 4 * ((q n) ^ k / (1 - (q n) ^ k) ^ 2) * (Real.sin ((k : ℝ) * θ / 2)) ^ 2 := by
          dsimp [u]; ring
        rw [hu_eq]
        calc c = 4 * (1 / (2 * ((k : ℝ) * α n) ^ 2)) * ((k : ℝ) * |θ| / Real.pi) ^ 2 := by
              dsimp [c]; unfold α; field_simp; ring
          _ ≤ 4 * ((q n) ^ k / (1 - (q n) ^ k) ^ 2) * (Real.sin ((k : ℝ) * θ / 2)) ^ 2 := by
              gcongr
      have hmono : c / (1 + c) ≤ u k / (1 + u k) := by
        have h1c : 0 < 1 + c := by linarith
        have h1u : 0 < 1 + u k := by linarith
        rw [div_le_div_iff₀ h1c h1u]
        nlinarith
      have h33 : c / 33 ≤ c / (1 + c) := by
        apply div_le_div_of_nonneg_left hc_nn (by linarith) (by linarith)
      have hδ2 : (δ n) ^ 2 ≤ |θ| ^ 2 := pow_le_pow_left₀ (δ_pos hn).le hlo 2
      calc 2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2
          ≤ 2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * |θ| ^ 2 := by gcongr
        _ = c / 33 := by dsimp [c]; ring
        _ ≤ u k / (1 + u k) := h33.trans hmono
    have hsum_A : (M₁ : ℝ) * (2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2) ≤
        ∑ k ∈ Icc 1 M₁, u k / (1 + u k) := by
      calc (M₁ : ℝ) * (2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2)
          = ∑ _k ∈ Icc 1 M₁, 2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2 := by simp
        _ ≤ ∑ k ∈ Icc 1 M₁, u k / (1 + u k) := sum_le_sum hterm
    have hT3δ2 : (r n) ^ 2 / 8 ≤ (T n) ^ 3 * (δ n) ^ 2 := by
      have hT := half_r10_le_T hn
      have hT3 : ((r n) ^ 10 / 2) ^ 3 ≤ (T n) ^ 3 := pow_le_pow_left₀ (by positivity) hT 3
      have hrpos := r_pos hn
      unfold δ
      calc (r n) ^ 2 / 8 = ((r n) ^ 10 / 2) ^ 3 * (((r n) ^ 14)⁻¹) ^ 2 := by field_simp; ring
        _ ≤ (T n) ^ 3 * (((r n) ^ 14)⁻¹) ^ 2 := by gcongr
    have hpi2 : Real.pi ^ 2 ≤ 10 := by
      have := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have hconst : (r n) ^ 2 / 22000 ≤
        (M₁ : ℝ) * (2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2) := by
      have h1 : (T n / 16) * (2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2) ≤
          (M₁ : ℝ) * (2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2) := by gcongr
      have h2 : (T n / 16) * (2 / (33 * Real.pi ^ 2) * (T n) ^ 2 * (δ n) ^ 2) =
          (T n) ^ 3 * (δ n) ^ 2 / (264 * Real.pi ^ 2) := by ring
      have h3 : (r n) ^ 2 / 22000 ≤ ((r n) ^ 2 / 8) / (264 * 10) := by
        have : 0 ≤ (r n) ^ 2 := sq_nonneg _; linarith
      have h4 : ((r n) ^ 2 / 8) / (264 * 10) ≤ (T n) ^ 3 * (δ n) ^ 2 / (264 * Real.pi ^ 2) := by
        have hpi2_pos : 0 < 264 * Real.pi ^ 2 := by positivity
        calc ((r n) ^ 2 / 8) / (264 * 10)
            ≤ ((r n) ^ 2 / 8) / (264 * Real.pi ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) hpi2_pos (by linarith)
          _ ≤ (T n) ^ 3 * (δ n) ^ 2 / (264 * Real.pi ^ 2) := by gcongr
      linarith
    exact hconst.trans hsum_A
  · -- Regime 4B: 4π / T < |θ| ≤ π, S = Icc 1 ⌊T⌋
    push Not at hreg
    set M₂ := Nat.floor (T n)
    have hM2_le : (M₂ : ℝ) ≤ T n := Nat.floor_le hT_pos.le
    have hM2_ge : 3 / 4 * T n ≤ (M₂ : ℝ) := by
      have := Nat.sub_one_lt_floor (T n); linarith
    have hM2_le_n : M₂ ≤ n := Nat.floor_le_of_le (by exact_mod_cast hT_le_n)
    refine ⟨Icc 1 M₂, Icc_subset_Icc_right hM2_le_n, ?_⟩
    have hterm : ∀ k ∈ Icc 1 M₂,
        (Real.sin ((k : ℝ) * θ / 2)) ^ 2 / 2 ≤ u k / (1 + u k) := by
      intro k hk
      rw [mem_Icc] at hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_le : (k : ℝ) ≤ T n := le_trans (by exact_mod_cast hk.2) hM2_le
      have hx0 : 0 < (k : ℝ) * α n := mul_pos hkpos hα_pos
      have hx1 : (k : ℝ) * α n ≤ 1 := by
        unfold α; rw [mul_inv_le_iff₀ hT_pos]; linarith
      have hq_ge : 1 / (2 * ((k : ℝ) * α n) ^ 2) ≤ (q n) ^ k / (1 - (q n) ^ k) ^ 2 := by
        rw [q_pow_eq_exp]; exact exp_neg_div_one_sub_sq_ge hx0 hx1
      have hcoeff_ge : 1 ≤ 4 * ((q n) ^ k / (1 - (q n) ^ k) ^ 2) := by
        have hx2 : ((k : ℝ) * α n) ^ 2 ≤ 1 := by nlinarith
        have h1 : 1 ≤ 4 * (1 / (2 * ((k : ℝ) * α n) ^ 2)) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        linarith
      set s2 := (Real.sin ((k : ℝ) * θ / 2)) ^ 2
      have hs2_nn : 0 ≤ s2 := sq_nonneg _
      have hs2_le1 : s2 ≤ 1 := by
        have := Real.sin_sq_le_one ((k : ℝ) * θ / 2)
        exact this
      have hs2_le_u : s2 ≤ u k := by
        have hu_eq : u k = 4 * ((q n) ^ k / (1 - (q n) ^ k) ^ 2) * s2 := by dsimp [u, s2]; ring
        rw [hu_eq]; nlinarith
      have hmono : s2 / (1 + s2) ≤ u k / (1 + u k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have h2 : s2 / 2 ≤ s2 / (1 + s2) :=
        div_le_div_of_nonneg_left hs2_nn (by linarith) (by linarith)
      exact h2.trans hmono
    -- Use sin^2(kθ/2) = (1 - cos(kθ)) / 2
    have hsin_sum : ∑ k ∈ Icc 1 M₂, (Real.sin ((k : ℝ) * θ / 2)) ^ 2 =
        (M₂ : ℝ) / 2 - (1 / 2) * ∑ k ∈ Icc 1 M₂, Real.cos ((k : ℝ) * θ) := by
      have hhalf : ∀ k : ℕ, (Real.sin ((k : ℝ) * θ / 2)) ^ 2 = (1 - Real.cos ((k : ℝ) * θ)) / 2 := by
        intro k
        have h := Real.cos_two_mul' ((k : ℝ) * θ / 2)
        have h2 : 2 * ((k : ℝ) * θ / 2) = (k : ℝ) * θ := by ring
        rw [h2] at h
        nlinarith [Real.cos_sq_add_sin_sq ((k : ℝ) * θ / 2)]
      simp_rw [hhalf, sub_div, sum_sub_distrib, ← sum_div]
      simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
    -- Bound |∑ cos(kθ)| ≤ T / 4
    have hsin_lb : 4 / T n ≤ Real.sin (|θ| / 2) := by
      have hJ := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ |θ| / 2) (by linarith : |θ| / 2 ≤ Real.pi / 2)
      have h1 : 4 / T n ≤ 2 / Real.pi * (|θ| / 2) := by
        have : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
        rw [this, div_le_div_iff₀ hT_pos Real.pi_pos]
        rw [div_lt_iff₀ hT_pos] at hreg
        linarith
      linarith
    have hsin_pos : 0 < Real.sin (|θ| / 2) := lt_of_lt_of_le (by positivity) hsin_lb
    have hcos_bound : |∑ k ∈ Icc 1 M₂, Real.cos ((k : ℝ) * θ)| ≤ T n / 4 := by
      calc |∑ k ∈ Icc 1 M₂, Real.cos ((k : ℝ) * θ)|
          ≤ 1 / Real.sin (|θ| / 2) := abs_sum_cos_le hsin_pos
        _ ≤ 1 / (4 / T n) := div_le_div_of_nonneg_left zero_le_one (by positivity) hsin_lb
        _ = T n / 4 := by field_simp
    have hcos_le : ∑ k ∈ Icc 1 M₂, Real.cos ((k : ℝ) * θ) ≤ T n / 4 :=
      (le_abs_self _).trans hcos_bound
    have hsum_B : T n / 8 ≤ ∑ k ∈ Icc 1 M₂, u k / (1 + u k) := by
      calc T n / 8
          ≤ ((M₂ : ℝ) / 2 - (1 / 2) * ∑ k ∈ Icc 1 M₂, Real.cos ((k : ℝ) * θ)) / 2 := by linarith
        _ = (∑ k ∈ Icc 1 M₂, (Real.sin ((k : ℝ) * θ / 2)) ^ 2) / 2 := by rw [hsin_sum]
        _ = ∑ k ∈ Icc 1 M₂, (Real.sin ((k : ℝ) * θ / 2)) ^ 2 / 2 := sum_div _ _ _
        _ ≤ ∑ k ∈ Icc 1 M₂, u k / (1 + u k) := sum_le_sum hterm
    have hr2_le : (r n) ^ 2 / 22000 ≤ T n / 8 := by
      have hT := half_r10_le_T hn
      have hr2_le_10 : (r n) ^ 2 ≤ (r n) ^ 10 := pow_le_pow_right₀ (one_le_r hn) (by norm_num)
      linarith
    exact hr2_le.trans hsum_B

private lemma outer_arc_integral_le {n : ℕ} (hr : 2 ≤ r n) :
    σ n / (2 * Real.pi) *
      ((∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
       (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖)) ≤
      σ n * Real.exp (-(r n) ^ 2 / 44000) := by
  have hn := n_ge_one_of_r_ge_two hr
  have hδ_pos := δ_pos hn
  have hδ_lt_pi := δ_lt_pi hr
  have hσ_pos := σ_pos hr
  have hcont : Continuous (fun θ : ℝ => ‖Phi n (q n) θ‖) :=
    (continuous_Phi n (q_pos n) (q_lt_one hn)).norm
  have hleft : ∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖ ≤
      (Real.pi - δ n) * Real.exp (-(r n) ^ 2 / 44000) := by
    calc ∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖
        ≤ ∫ _θ in (-Real.pi)..(-δ n), Real.exp (-(r n) ^ 2 / 44000) := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (hcont.intervalIntegrable _ _) intervalIntegrable_const
          intro θ ⟨h1, h2⟩
          apply outer_arc_norm_le hr
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
      _ = (Real.pi - δ n) * Real.exp (-(r n) ^ 2 / 44000) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hright : ∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖ ≤
      (Real.pi - δ n) * Real.exp (-(r n) ^ 2 / 44000) := by
    calc ∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖
        ≤ ∫ _θ in (δ n)..(Real.pi), Real.exp (-(r n) ^ 2 / 44000) := by
          apply intervalIntegral.integral_mono_on hδ_lt_pi.le
            (hcont.intervalIntegrable _ _) intervalIntegrable_const
          intro θ ⟨h1, h2⟩
          apply outer_arc_norm_le hr
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
      _ = (Real.pi - δ n) * Real.exp (-(r n) ^ 2 / 44000) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsum : (∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
      (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖) ≤
      (2 * Real.pi) * Real.exp (-(r n) ^ 2 / 44000) := by
    have : 0 ≤ Real.exp (-(r n) ^ 2 / 44000) := (Real.exp_pos _).le
    nlinarith
  calc σ n / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
         (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖))
      ≤ σ n / (2 * Real.pi) * ((2 * Real.pi) * Real.exp (-(r n) ^ 2 / 44000)) := by gcongr
    _ = σ n * Real.exp (-(r n) ^ 2 / 44000) := by field_simp [Real.pi_ne_zero]

private lemma outer_arc_tail_bound {n : ℕ} (hr : 2 ≤ r n) :
    σ n * Real.exp (-(r n) ^ 2 / 44000) ≤ (46 * (352000 : ℝ) ^ 8) / r n := by
  have hn := n_ge_one_of_r_ge_two hr
  have hrpos := r_pos hn
  have hσ := (σ_bounds hr).2
  have hexp : Real.exp (-(r n) ^ 2 / 44000) ≤ ((8 : ℝ) / ((r n) ^ 2 / 44000)) ^ 8 := by
    rw [show -(r n) ^ 2 / 44000 = -((r n) ^ 2 / 44000) by ring]
    exact exp_neg_le_div_pow 8 (by norm_num) (by positivity)
  calc σ n * Real.exp (-(r n) ^ 2 / 44000)
      ≤ (46 * (r n) ^ 15) * ((8 : ℝ) / ((r n) ^ 2 / 44000)) ^ 8 := by gcongr
    _ = (46 * (352000 : ℝ) ^ 8) / r n := by field_simp; ring

/-! ### Section 6: Synthesis and Target Theorems -/

private def R (n s : ℕ) : ℝ := (partCard s : ℝ) * (q n) ^ s / Z n (q n)

private lemma scaled_R_tendsto_uniform (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ m ≤ n,
      (m : ℝ) ≤ A * T n * Real.log (T n) →
      |σ n * R n (n - m) - 1 / Real.sqrt (2 * Real.pi)| ≤ ε := by
  -- Step 1: Gaussian tail threshold M₀ such that for all M ≥ M₀,
  -- |∫_{-M}^{M} exp(-u^2/2) du - √(2π)| ≤ (2π) * (ε / 3)
  have hG := Metric.tendsto_atTop.mp gaussian_interval_tendsto (2 * Real.pi * (ε / 3)) (by positivity)
  obtain ⟨M₀, hM₀⟩ := hG
  -- Step 2: Choose r_min large enough for all error terms simultaneously
  let C_out : ℝ := 46 * (352000 : ℝ) ^ 8
  let r_min : ℝ := max (max 2 (6 * max M₀ 0))
    (max (max (3 * C_out / ε) (6 * (5 + 10 * A + 40000) / ε)) (5 + 10 * A + 40000))
  obtain ⟨N₁, hN₁⟩ := r_ge_of_n_ge (M := r_min) (le_trans (by norm_num) (le_trans (le_max_left 2 _) (le_max_left _ _)))
  refine ⟨N₁, fun n hn m hm_le hm_ub => ?_⟩
  have hr_min : r_min ≤ r n := hN₁ n hn
  have hr2 : 2 ≤ r n := le_trans (le_trans (le_max_left 2 _) (le_max_left _ _)) hr_min
  have hn1 := n_ge_one_of_r_ge_two hr2
  have hrpos := r_pos hn1
  have hr1 : 1 ≤ r n := by linarith
  have hT_pos := T_pos hn1
  have hσ_pos := σ_pos hr2
  have hδ_pos := δ_pos hn1
  have hδ_lt_pi := δ_lt_pi hr2
  have hpi_pos := Real.pi_pos
  -- Bound η_n = (5 * T n + m) * δ n + κ3 n * (δ n)^3
  have hlogT : Real.log (T n) ≤ 10 * r n := by
    calc Real.log (T n) ≤ Real.log ((r n) ^ 10) := Real.log_le_log hT_pos (T_lt_r10 hn1).le
      _ = 10 * Real.log (r n) := by rw [Real.log_pow]; norm_num
      _ ≤ 10 * r n := by gcongr; exact (Real.log_le_sub_one_of_pos hrpos).trans (by linarith)
  have hη_le : (5 * T n + (m : ℝ)) * δ n + κ3 n * (δ n) ^ 3 ≤ (5 + 10 * A + 40000) / r n := by
    have hTδ : T n * δ n ≤ ((r n) ^ 4)⁻¹ := T_mul_δ_le hr2
    have hT1 : 5 * T n * δ n ≤ 5 / r n := by
      have h1 : ((r n) ^ 4)⁻¹ ≤ (r n)⁻¹ := inv_anti₀ hrpos (by
        have : (r n) ^ 1 ≤ (r n) ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
        simpa using this)
      rw [div_eq_mul_inv]; nlinarith
    have hm1 : (m : ℝ) * δ n ≤ 10 * A / r n := by
      calc (m : ℝ) * δ n ≤ (A * T n * Real.log (T n)) * δ n := by gcongr
        _ = A * (T n * δ n) * Real.log (T n) := by ring
        _ ≤ A * ((r n) ^ 4)⁻¹ * (10 * r n) := by
            gcongr
            exact Real.log_nonneg (by linarith [T_ge_512 hr2])
        _ = 10 * A / (r n) ^ 3 := by field_simp
        _ ≤ 10 * A / r n := by
            apply div_le_div_of_nonneg_left (by positivity) hrpos
            have : (r n) ^ 1 ≤ (r n) ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
            simpa using this
    have hκ1 : κ3 n * (δ n) ^ 3 ≤ 40000 / r n := by
      have hTlt : T n ≤ (r n) ^ 10 := (T_lt_r10 hn1).le
      have hT4 : (T n) ^ 4 ≤ ((r n) ^ 10) ^ 4 := pow_le_pow_left₀ hT_pos.le hTlt 4
      calc κ3 n * (δ n) ^ 3 ≤ (40000 * (T n) ^ 4) * (δ n) ^ 3 := by gcongr; exact κ3_le hr2
        _ ≤ (40000 * ((r n) ^ 10) ^ 4) * (((r n) ^ 14)⁻¹) ^ 3 := by unfold δ; gcongr
        _ = 40000 / (r n) ^ 2 := by field_simp
        _ ≤ 40000 / r n := by
            apply div_le_div_of_nonneg_left (by norm_num) hrpos
            nlinarith
    have hadd_div : (5 + 10 * A + 40000) / r n = 5 / r n + 10 * A / r n + 40000 / r n := by ring
    linarith
  set η := (5 + 10 * A + 40000) / r n
  have hη_nn : 0 ≤ η := by positivity
  have hη_le1 : η ≤ 1 := by
    have hrm : 5 + 10 * A + 40000 ≤ r n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hr_min
    dsimp [η]; rw [div_le_one hrpos]; exact hrm
  have hη_eps : 2 * η / Real.sqrt (2 * Real.pi) ≤ ε / 3 := by
    have hrm : 6 * (5 + 10 * A + 40000) / ε ≤ r n :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hr_min
    have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; linarith [Real.pi_gt_three]
    calc 2 * η / Real.sqrt (2 * Real.pi) ≤ 2 * η / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_ge1
      _ = 2 * (5 + 10 * A + 40000) / r n := by dsimp [η]; ring
      _ ≤ ε / 3 := by
          rw [div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 3)]
          rw [div_le_iff₀ hε] at hrm
          linarith
  -- Express σ n * R n (n - m) via the Fourier integral split into 3 pieces
  let g : ℝ → ℝ := fun θ => (Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ)).re
  have hg_cont : Continuous g := by
    dsimp [g]
    exact Complex.continuous_re.comp ((continuous_Phi n (q_pos n) (q_lt_one hn1)).mul (by fun_prop))
  have hR_eq : σ n * R n (n - m) = σ n / (2 * Real.pi) *
      ((∫ θ in (-Real.pi)..(-δ n), g θ) +
       (∫ θ in (-δ n)..(δ n), g θ) +
       (∫ θ in (δ n)..(Real.pi), g θ)) := by
    unfold R
    rw [fourier_partCard_real (Nat.sub_le n m) (q_pos n) (q_lt_one hn1)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-δ n))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-δ n) (δ n))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (δ n))
      (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (δ n) Real.pi)
    rw [h1, h2]
    ring
  rw [hR_eq]
  -- Split error into 3 terms: central diff, Gaussian tail, outer arc
  let I_c : ℝ := σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), g θ
  let I_g : ℝ := σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))
  let I_o : ℝ := σ n / (2 * Real.pi) *
    ((∫ θ in (-Real.pi)..(-δ n), g θ) + (∫ θ in (δ n)..(Real.pi), g θ))
  have hsplit_val : σ n / (2 * Real.pi) *
      ((∫ θ in (-Real.pi)..(-δ n), g θ) +
       (∫ θ in (-δ n)..(δ n), g θ) +
       (∫ θ in (δ n)..(Real.pi), g θ)) - 1 / Real.sqrt (2 * Real.pi) =
      (I_c - I_g) + (I_g - 1 / Real.sqrt (2 * Real.pi)) + I_o := by
    dsimp [I_c, I_g, I_o]; ring
  rw [hsplit_val]
  -- Bound 1: |I_c - I_g| ≤ ε / 3
  have hB1 : |I_c - I_g| ≤ ε / 3 := by
    dsimp [I_c, I_g]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < σ n / (2 * Real.pi))]
    rw [← intervalIntegral.integral_sub (hg_cont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hint_diff : |∫ θ in (-δ n)..(δ n), (g θ - Real.exp (-(σsq n * θ ^ 2 / 2)))| ≤
        ∫ θ in (-δ n)..(δ n), 2 * η * Real.exp (-(σsq n * θ ^ 2 / 2)) := by
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
        (a := -δ n) (b := δ n) (f := fun θ => g θ - Real.exp (-(σsq n * θ ^ 2 / 2))) (by linarith)
      refine hle.trans (intervalIntegral.integral_mono_on (by linarith)
        ((hg_cont.sub (by fun_prop)).abs.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_)
      intro θ ⟨h1, h2⟩
      have hθ : |θ| ≤ δ n := abs_le.mpr ⟨h1, h2⟩
      have hcd := central_arc_diff_le hr2 hm_le hη_le hη_le1 hθ
      have hre_le : |g θ - Real.exp (-(σsq n * θ ^ 2 / 2))| ≤
          ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ) -
            (Real.exp (-(σsq n * θ ^ 2 / 2)) : ℂ)‖ := by
        have : g θ - Real.exp (-(σsq n * θ ^ 2 / 2)) =
            (Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ) -
              (Real.exp (-(σsq n * θ ^ 2 / 2)) : ℂ)).re := by
          simp only [g, Complex.sub_re, Complex.ofReal_re]
        rw [this]
        exact Complex.abs_re_le_norm _
      exact hre_le.trans hcd
    have hG_le : σ n / (2 * Real.pi) *
        ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) ≤ 1 / Real.sqrt (2 * Real.pi) := by
      have heq : σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) =
          (1 / (2 * Real.pi)) * (σ n * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))) := by ring
      rw [heq, gaussian_scale_integral hr2]
      calc (1 / (2 * Real.pi)) * ∫ u in (-(σ n * δ n))..(σ n * δ n), Real.exp (-(u ^ 2 / 2))
          ≤ (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) := by
            gcongr; exact gaussian_interval_le_full (by positivity)
        _ = 1 / Real.sqrt (2 * Real.pi) := by
            have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
            have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp; linarith
    calc σ n / (2 * Real.pi) * |∫ θ in (-δ n)..(δ n), (g θ - Real.exp (-(σsq n * θ ^ 2 / 2)))|
        ≤ σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), 2 * η * Real.exp (-(σsq n * θ ^ 2 / 2)) := by
          gcongr
      _ = 2 * η * (σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ ≤ 2 * η * (1 / Real.sqrt (2 * Real.pi)) := by gcongr
      _ = 2 * η / Real.sqrt (2 * Real.pi) := by ring
      _ ≤ ε / 3 := hη_eps
  -- Bound 2: |I_g - 1 / √(2π)| ≤ ε / 3
  have hB2 : |I_g - 1 / Real.sqrt (2 * Real.pi)| ≤ ε / 3 := by
    have hIg_eq : I_g = (1 / (2 * Real.pi)) *
        ∫ u in (-(σ n * δ n))..(σ n * δ n), Real.exp (-(u ^ 2 / 2)) := by
      dsimp [I_g]
      rw [show σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) =
        (1 / (2 * Real.pi)) * (σ n * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))) by ring]
      rw [gaussian_scale_integral hr2]
    have hL_eq : 1 / Real.sqrt (2 * Real.pi) = (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) := by
      have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp; linarith
    rw [hIg_eq, hL_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hM : M₀ ≤ σ n * δ n := by
      have h1 : 6 * max M₀ 0 ≤ r n := le_trans (le_trans (le_max_right 2 _) (le_max_left _ _)) hr_min
      have h2 := σ_mul_δ_ge hr2
      have h3 : M₀ ≤ max M₀ 0 := le_max_left _ _
      linarith
    have hdist := hM₀ (σ n * δ n) hM
    rw [Real.dist_eq] at hdist
    calc 1 / (2 * Real.pi) *
          |(∫ u in (-(σ n * δ n))..(σ n * δ n), Real.exp (-(u ^ 2 / 2))) - Real.sqrt (2 * Real.pi)|
        ≤ 1 / (2 * Real.pi) * (2 * Real.pi * (ε / 3)) := by gcongr
      _ = ε / 3 := by field_simp [Real.pi_ne_zero]
  -- Bound 3: |I_o| ≤ ε / 3
  have hB3 : |I_o| ≤ ε / 3 := by
    have hnorm_g : ∀ θ : ℝ, |g θ| ≤ ‖Phi n (q n) θ‖ := by
      intro θ
      calc |g θ| ≤ ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖Phi n (q n) θ‖ := by
            rw [norm_mul,
              show -Complex.I * ((n - m : ℕ) : ℂ) * (θ : ℂ) =
                ((-((n - m : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcont_norm : Continuous (fun θ : ℝ => ‖Phi n (q n) θ‖) :=
      (continuous_Phi n (q_pos n) (q_lt_one hn1)).norm
    have hL_o : |∫ θ in (-Real.pi)..(-δ n), g θ| ≤ ∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖ :=
      (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans
        (intervalIntegral.integral_mono_on (by linarith) (hg_cont.abs.intervalIntegrable _ _)
          (hcont_norm.intervalIntegrable _ _) (fun θ _ => hnorm_g θ))
    have hR_o : |∫ θ in (δ n)..(Real.pi), g θ| ≤ ∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖ :=
      (intervalIntegral.abs_integral_le_integral_abs hδ_lt_pi.le).trans
        (intervalIntegral.integral_mono_on hδ_lt_pi.le (hg_cont.abs.intervalIntegrable _ _)
          (hcont_norm.intervalIntegrable _ _) (fun θ _ => hnorm_g θ))
    have hrm : 3 * C_out / ε ≤ r n :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hr_min
    dsimp [I_o]
    rw [abs_mul, abs_of_pos (by positivity : 0 < σ n / (2 * Real.pi))]
    calc σ n / (2 * Real.pi) *
          |(∫ θ in (-Real.pi)..(-δ n), g θ) + (∫ θ in (δ n)..(Real.pi), g θ)|
        ≤ σ n / (2 * Real.pi) *
          (|∫ θ in (-Real.pi)..(-δ n), g θ| + |∫ θ in (δ n)..(Real.pi), g θ|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ σ n / (2 * Real.pi) *
          ((∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
           (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖)) := by gcongr
      _ ≤ σ n * Real.exp (-(r n) ^ 2 / 44000) := outer_arc_integral_le hr2
      _ ≤ C_out / r n := outer_arc_tail_bound hr2
      _ ≤ ε / 3 := by
          rw [div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 3)]
          rw [div_le_iff₀ hε] at hrm
          linarith
  calc |(I_c - I_g) + (I_g - 1 / Real.sqrt (2 * Real.pi)) + I_o|
      ≤ |(I_c - I_g) + (I_g - 1 / Real.sqrt (2 * Real.pi))| + |I_o| := abs_add_le _ _
    _ ≤ |I_c - I_g| + |I_g - 1 / Real.sqrt (2 * Real.pi)| + |I_o| := by
        gcongr; exact abs_add_le _ _
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma scaled_R_le_uniform :
    ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ m ≤ n, σ n * R n (n - m) ≤ 3 := by
  let C_out : ℝ := 46 * (352000 : ℝ) ^ 8
  let r_min : ℝ := max (max 2 (2 * (5 + 40000))) C_out
  obtain ⟨N₂, hN₂⟩ := r_ge_of_n_ge (M := r_min) (le_trans (by norm_num) (le_trans (le_max_left 2 _) (le_max_left _ _)))
  refine ⟨N₂, fun n hn m hm_le => ?_⟩
  have hr_min : r_min ≤ r n := hN₂ n hn
  have hr2 : 2 ≤ r n := le_trans (le_trans (le_max_left 2 _) (le_max_left _ _)) hr_min
  have hn1 := n_ge_one_of_r_ge_two hr2
  have hrpos := r_pos hn1
  have hr1 : 1 ≤ r n := by linarith
  have hT_pos := T_pos hn1
  have hσ_pos := σ_pos hr2
  have hδ_pos := δ_pos hn1
  have hδ_lt_pi := δ_lt_pi hr2
  have hη_half : 5 * T n * δ n + κ3 n * (δ n) ^ 3 ≤ 1 / 2 := by
    have hT1 : 5 * T n * δ n ≤ 5 / r n := by
      have hTδ := T_mul_δ_le hr2
      have h1 : ((r n) ^ 4)⁻¹ ≤ (r n)⁻¹ := inv_anti₀ hrpos (by
        have : (r n) ^ 1 ≤ (r n) ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
        simpa using this)
      rw [div_eq_mul_inv]; nlinarith
    have hκ1 : κ3 n * (δ n) ^ 3 ≤ 40000 / r n := by
      have hT4 : (T n) ^ 4 ≤ ((r n) ^ 10) ^ 4 := pow_le_pow_left₀ hT_pos.le (T_lt_r10 hn1).le 4
      calc κ3 n * (δ n) ^ 3 ≤ (40000 * (T n) ^ 4) * (δ n) ^ 3 := by gcongr; exact κ3_le hr2
        _ ≤ (40000 * ((r n) ^ 10) ^ 4) * (((r n) ^ 14)⁻¹) ^ 3 := by unfold δ; gcongr
        _ = 40000 / (r n) ^ 2 := by field_simp
        _ ≤ 40000 / r n := by apply div_le_div_of_nonneg_left (by norm_num) hrpos; nlinarith
    have hrm : 2 * (5 + 40000 : ℝ) ≤ r n := le_trans (le_trans (le_max_right 2 _) (le_max_left _ _)) hr_min
    have hdiv : (5 + 40000 : ℝ) / r n ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hrpos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hadd_div : (5 + 40000 : ℝ) / r n = 5 / r n + 40000 / r n := by ring
    linarith
  have hcont_norm : Continuous (fun θ : ℝ => ‖Phi n (q n) θ‖) :=
    (continuous_Phi n (q_pos n) (q_lt_one hn1)).norm
  let g : ℝ → ℝ := fun θ => (Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ)).re
  have hg_cont : Continuous g :=
    Complex.continuous_re.comp ((continuous_Phi n (q_pos n) (q_lt_one hn1)).mul (by fun_prop))
  have hg_le : ∀ θ : ℝ, g θ ≤ ‖Phi n (q n) θ‖ := by
    intro θ
    calc g θ ≤ |g θ| := le_abs_self _
      _ ≤ ‖Phi n (q n) θ * Complex.exp (-Complex.I * ((n - m : ℕ) : ℂ) * θ)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖Phi n (q n) θ‖ := by
          rw [norm_mul,
            show -Complex.I * ((n - m : ℕ) : ℂ) * (θ : ℂ) =
              ((-((n - m : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
  have hR_le : σ n * R n (n - m) ≤
      σ n / (2 * Real.pi) * (∫ θ in (-δ n)..(δ n), ‖Phi n (q n) θ‖) +
      σ n / (2 * Real.pi) *
        ((∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
         (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖)) := by
    unfold R
    rw [fourier_partCard_real (Nat.sub_le n m) (q_pos n) (q_lt_one hn1)]
    have hmono : (∫ θ in (-Real.pi)..(Real.pi), g θ) ≤ ∫ θ in (-Real.pi)..(Real.pi), ‖Phi n (q n) θ‖ :=
      intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hg_cont.intervalIntegrable _ _) (hcont_norm.intervalIntegrable _ _) (fun θ _ => hg_le θ)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (-δ n))
      (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume) (-δ n) (δ n))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume) (-Real.pi) (δ n))
      (hcont_norm.intervalIntegrable (μ := MeasureTheory.volume) (δ n) Real.pi)
    have hle2 : σ n * (1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..(Real.pi), g θ) ≤
        σ n * (1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..(Real.pi), ‖Phi n (q n) θ‖) := by gcongr
    rw [← h2, ← h1] at hle2
    exact hle2.trans_eq (by ring)
  have hcentral : σ n / (2 * Real.pi) * (∫ θ in (-δ n)..(δ n), ‖Phi n (q n) θ‖) ≤ 2 := by
    have h1 : (∫ θ in (-δ n)..(δ n), ‖Phi n (q n) θ‖) ≤
        2 * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        (hcont_norm.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro θ ⟨ha, hb⟩
      exact central_arc_norm_le hr2 hη_half (abs_le.mpr ⟨ha, hb⟩)
    have h2 : σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) ≤ 1 := by
      have heq : σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2)) =
          (1 / (2 * Real.pi)) * (σ n * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))) := by ring
      rw [heq, gaussian_scale_integral hr2]
      calc (1 / (2 * Real.pi)) * ∫ u in (-(σ n * δ n))..(σ n * δ n), Real.exp (-(u ^ 2 / 2))
          ≤ (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) := by
            gcongr; exact gaussian_interval_le_full (by positivity)
        _ ≤ 1 := by
            have hsq : Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi := by
              have h1' : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
              rw [Real.sqrt_le_left (by positivity)]; nlinarith
            rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact hsq
    calc σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), ‖Phi n (q n) θ‖
        ≤ σ n / (2 * Real.pi) * (2 * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))) := by gcongr
      _ = 2 * (σ n / (2 * Real.pi) * ∫ θ in (-δ n)..(δ n), Real.exp (-(σsq n * θ ^ 2 / 2))) := by ring
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by ring
  have houter : σ n / (2 * Real.pi) *
      ((∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
       (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖)) ≤ 1 := by
    have hrm : C_out ≤ r n := le_trans (le_max_right _ _) hr_min
    calc σ n / (2 * Real.pi) *
          ((∫ θ in (-Real.pi)..(-δ n), ‖Phi n (q n) θ‖) +
           (∫ θ in (δ n)..(Real.pi), ‖Phi n (q n) θ‖))
        ≤ σ n * Real.exp (-(r n) ^ 2 / 44000) := outer_arc_integral_le hr2
      _ ≤ C_out / r n := outer_arc_tail_bound hr2
      _ ≤ 1 := (div_le_one hrpos).mpr hrm
  linarith

private lemma R_ratio_eq {n m : ℕ} (hr : 2 ≤ r n) (hm : m ≤ n) (hRn_pos : 0 < σ n * R n n) :
    (σ n * R n (n - m)) / (σ n * R n n) =
      (partCard (n - m) : ℝ) / (partCard n : ℝ) *
        Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) := by
  have hn := n_ge_one_of_r_ge_two hr
  have hσ_pos := σ_pos hr
  have hZ_pos := Z_pos n (q_pos n) (q_lt_one hn)
  have hqn_pos : 0 < (q n) ^ n := pow_pos (q_pos n) n
  have hpn_pos : (0 : ℝ) < (partCard n : ℝ) := by
    by_contra h
    have hp0 : (partCard n : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    simp [R, hp0] at hRn_pos
  have hq_ratio : (q n) ^ (n - m) / (q n) ^ n = Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) := by
    have hadd : (q n) ^ n = (q n) ^ (n - m) * (q n) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hadd, div_mul_eq_div_div, div_self (pow_pos (q_pos n) (n - m)).ne', one_div]
    rw [q_pow_eq_exp, Real.exp_neg, inv_inv]
    congr 1
  unfold R
  rw [mul_div_mul_left _ _ hσ_pos.ne']
  rw [div_div_div_cancel_right₀ hZ_pos.ne']
  rw [mul_div_mul_comm, hq_ratio]

theorem partition_ratio_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n) := by
  let L : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hL_pos : 0 < L := by positivity
  obtain ⟨N₁, hN₁⟩ := scaled_R_tendsto_uniform 1 zero_lt_one (L / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := scaled_R_le_uniform
  obtain ⟨N₃, hN₃⟩ := r_ge_of_n_ge (M := 2) (by norm_num)
  refine ⟨6 * Real.sqrt (2 * Real.pi), by positivity, max (max N₁ N₂) N₃, fun n hn m hm_le => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hr2 : 2 ≤ r n := hN₃ n hn3
  have hlog_nn : 0 ≤ Real.log (T n) := Real.log_nonneg (by linarith [T_ge_512 hr2])
  have hm0_ub : ((0 : ℕ) : ℝ) ≤ 1 * T n * Real.log (T n) := by
    simp only [Nat.cast_zero, one_mul]; exact mul_nonneg (T_pos (n_ge_one_of_r_ge_two hr2)).le hlog_nn
  have hRn_close := hN₁ n hn1 0 (Nat.zero_le n) hm0_ub
  simp only [Nat.sub_zero] at hRn_close
  have hRn_ge : L / 2 ≤ σ n * R n n := by
    have := (abs_le.mp hRn_close).1; linarith
  have hRn_pos : 0 < σ n * R n n := lt_of_lt_of_le (by positivity) hRn_ge
  have hRnm_le : σ n * R n (n - m) ≤ 3 := hN₂ n hn2 m hm_le
  have hratio_le : (partCard (n - m) : ℝ) / (partCard n : ℝ) *
      Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) ≤ 6 * Real.sqrt (2 * Real.pi) := by
    rw [← R_ratio_eq hr2 hm_le hRn_pos]
    calc (σ n * R n (n - m)) / (σ n * R n n)
        ≤ 3 / (L / 2) := div_le_div₀ (by norm_num) hRnm_le (by positivity) hRn_ge
      _ = 6 * Real.sqrt (2 * Real.pi) := by dsimp [L]; field_simp; ring
  have hexp_pos : 0 < Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) := Real.exp_pos _
  rw [show -(m : ℝ) / OMA.S_mo_84271.scale n = -((m : ℝ) / OMA.S_mo_84271.scale n) by ring,
    Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
  exact hratio_le

theorem partition_ratio_tendsto :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
      |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
        Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε := by
  intro A hA ε hε
  let L : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hL_pos : 0 < L := by positivity
  let ε' : ℝ := min (L / 2) (ε * L / 4)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := scaled_R_tendsto_uniform A hA ε' hε'_pos
  obtain ⟨N₃, hN₃⟩ := r_ge_of_n_ge (M := 2) (by norm_num)
  refine ⟨max N₁ N₃, fun n hn m hm_le hm_ub => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
  have hr2 : 2 ≤ r n := hN₃ n hn3
  have hlog_nn : 0 ≤ Real.log (T n) := Real.log_nonneg (by linarith [T_ge_512 hr2])
  have hm0_ub : ((0 : ℕ) : ℝ) ≤ A * T n * Real.log (T n) := by
    simp only [Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hA.le (T_pos (n_ge_one_of_r_ge_two hr2)).le) hlog_nn
  have hRn := hN₁ n hn1 0 (Nat.zero_le n) hm0_ub
  simp only [Nat.sub_zero] at hRn
  have hRnm := hN₁ n hn1 m hm_le hm_ub
  have hRn_ge : L / 2 ≤ σ n * R n n := by
    have h1 := (abs_le.mp hRn).1
    have h2 : ε' ≤ L / 2 := min_le_left _ _
    linarith
  have hRn_pos : 0 < σ n * R n n := lt_of_lt_of_le (by positivity) hRn_ge
  rw [← R_ratio_eq hr2 hm_le hRn_pos]
  have hdiff : (σ n * R n (n - m)) / (σ n * R n n) - 1 =
      (σ n * R n (n - m) - σ n * R n n) / (σ n * R n n) := by
    rw [sub_div, div_self hRn_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hRn_pos]
  have hnum : |σ n * R n (n - m) - σ n * R n n| ≤ 2 * ε' := by
    calc |σ n * R n (n - m) - σ n * R n n|
        = |(σ n * R n (n - m) - L) - (σ n * R n n - L)| := by ring_nf
      _ ≤ |σ n * R n (n - m) - L| + |σ n * R n n - L| := abs_sub _ _
      _ ≤ ε' + ε' := add_le_add hRnm hRn
      _ = 2 * ε' := by ring
  calc |σ n * R n (n - m) - σ n * R n n| / (σ n * R n n)
      ≤ (2 * ε') / (L / 2) := div_le_div₀ (by positivity) hnum (by positivity) hRn_ge
    _ = 4 * ε' / L := by ring
    _ ≤ 4 * (ε * L / 4) / L := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp [hL_pos.ne']

end Part2

namespace Part3

-- Helper: positivity of `partCard`

private lemma partCard_pos (n : ℕ) : 0 < partCard n := by
  have hne : Nonempty (Nat.Partition n) :=
    ⟨{ parts := Multiset.replicate n 1
       parts_pos := fun h => by
         have h1 := Multiset.eq_of_mem_replicate h
         omega
       parts_sum := by simp }⟩
  exact Fintype.card_pos

-- Section 1: Bonferroni Inequalities

private lemma alt_sum_choose (t M : ℕ) (ht : 1 ≤ t) :
    ∑ r ∈ Finset.range (M + 1), (-1 : ℝ) ^ r * (Nat.choose t r : ℝ) =
      (-1 : ℝ) ^ M * (Nat.choose (t - 1) M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    cases t with
    | zero => omega
    | succ t' =>
      simp only [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private lemma alt_sum_choose_zero (M : ℕ) (hM : 1 ≤ M) :
    ∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * (Nat.choose 0 r : ℝ) = 1 := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Finset.sum_range_succ']
  simp

private lemma bonferroni_pointwise_lower (t m : ℕ) :
    ∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * (Nat.choose t r : ℝ) ≤
      if t = 0 then (1 : ℝ) else 0 := by
  cases m with
  | zero =>
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
    split_ifs <;> norm_num
  | succ m' =>
    by_cases ht : t = 0
    · subst ht
      rw [if_pos rfl, alt_sum_choose_zero _ (by omega)]
    · rw [if_neg ht]
      have h2 : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
      rw [h2, alt_sum_choose t (2 * m' + 1) (by omega)]
      have hpow : (-1 : ℝ) ^ (2 * m' + 1) = -1 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [hpow]
      have hnn : (0 : ℝ) ≤ (Nat.choose (t - 1) (2 * m' + 1) : ℝ) := Nat.cast_nonneg _
      linarith

private lemma bonferroni_pointwise_upper (t m : ℕ) :
    (if t = 0 then (1 : ℝ) else 0) ≤
      ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * (Nat.choose t r : ℝ) := by
  by_cases ht : t = 0
  · subst ht
    rw [if_pos rfl, alt_sum_choose_zero _ (by omega)]
  · rw [if_neg ht, alt_sum_choose t (2 * m) (by omega)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul]
    exact Nat.cast_nonneg _

private lemma sum_choose_eq_sum_powersetCard {α ι : Type*} [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (P : ι → α → Prop) [∀ i x, Decidable (P i x)] (r : ℕ) :
    ∑ x ∈ U, (Nat.choose (I.filter (fun i => P i x)).card r : ℝ) =
      ∑ S ∈ I.powersetCard r, ((U.filter (fun x => ∀ i ∈ S, P i x)).card : ℝ) := by
  have h1 : ∀ x ∈ U, (Nat.choose (I.filter (fun i => P i x)).card r : ℝ) =
      ∑ S ∈ I.powersetCard r, if ∀ i ∈ S, P i x then (1 : ℝ) else 0 := by
    intro x _
    rw [← Finset.card_powersetCard]
    have hset : (I.filter (fun i => P i x)).powersetCard r =
        (I.powersetCard r).filter (fun S => ∀ i ∈ S, P i x) := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun i hi => (hsub hi).1, hcard⟩, fun i hi => (hsub hi).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hall⟩
        exact ⟨fun i hi => ⟨hsub hi, hall i hi⟩, hcard⟩
    rw [hset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  calc
    ∑ x ∈ U, (Nat.choose (I.filter (fun i => P i x)).card r : ℝ)
        = ∑ x ∈ U, ∑ S ∈ I.powersetCard r, if ∀ i ∈ S, P i x then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl h1
    _ = ∑ S ∈ I.powersetCard r, ∑ x ∈ U, if ∀ i ∈ S, P i x then (1 : ℝ) else 0 :=
          Finset.sum_comm
    _ = ∑ S ∈ I.powersetCard r, ((U.filter (fun x => ∀ i ∈ S, P i x)).card : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp

private lemma sum_indicator_eq_filter_card {α ι : Type*}
    (U : Finset α) (I : Finset ι) (P : ι → α → Prop) [∀ i x, Decidable (P i x)] :
    ∑ x ∈ U, (if (I.filter (fun i => P i x)).card = 0 then (1 : ℝ) else 0) =
      ((U.filter (fun x => ∀ i ∈ I, ¬ P i x)).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : (I.filter (fun i => P i x)).card = 0 ↔ ∀ i ∈ I, ¬ P i x := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  by_cases h : ∀ i ∈ I, ¬ P i x
  · rw [if_pos (hiff.mpr h), if_pos h, Nat.cast_one]
  · rw [if_neg (mt hiff.mp h), if_neg h, Nat.cast_zero]

private lemma bonferroni_lower {α ι : Type*} [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (P : ι → α → Prop) [∀ i x, Decidable (P i x)] (m : ℕ) :
    ∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r *
        (∑ S ∈ I.powersetCard r, ((U.filter (fun x => ∀ i ∈ S, P i x)).card : ℝ)) ≤
      ((U.filter (fun x => ∀ i ∈ I, ¬ P i x)).card : ℝ) := by
  rw [← sum_indicator_eq_filter_card U I P]
  have hswap :
      ∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r *
          (∑ S ∈ I.powersetCard r, ((U.filter (fun x => ∀ i ∈ S, P i x)).card : ℝ)) =
        ∑ x ∈ U, ∑ r ∈ Finset.range (2 * m),
          (-1 : ℝ) ^ r * (Nat.choose (I.filter (fun i => P i x)).card r : ℝ) := by
    trans ∑ r ∈ Finset.range (2 * m), ∑ x ∈ U,
        (-1 : ℝ) ^ r * (Nat.choose (I.filter (fun i => P i x)).card r : ℝ)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← sum_choose_eq_sum_powersetCard U I P r, Finset.mul_sum]
    · exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_le_sum fun x _ => bonferroni_pointwise_lower _ m

private lemma bonferroni_upper {α ι : Type*} [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (P : ι → α → Prop) [∀ i x, Decidable (P i x)] (m : ℕ) :
    ((U.filter (fun x => ∀ i ∈ I, ¬ P i x)).card : ℝ) ≤
      ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
        (∑ S ∈ I.powersetCard r, ((U.filter (fun x => ∀ i ∈ S, P i x)).card : ℝ)) := by
  rw [← sum_indicator_eq_filter_card U I P]
  have hswap :
      ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
          (∑ S ∈ I.powersetCard r, ((U.filter (fun x => ∀ i ∈ S, P i x)).card : ℝ)) =
        ∑ x ∈ U, ∑ r ∈ Finset.range (2 * m + 1),
          (-1 : ℝ) ^ r * (Nat.choose (I.filter (fun i => P i x)).card r : ℝ) := by
    trans ∑ r ∈ Finset.range (2 * m + 1), ∑ x ∈ U,
        (-1 : ℝ) ^ r * (Nat.choose (I.filter (fun i => P i x)).card r : ℝ)
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← sum_choose_eq_sum_powersetCard U I P r, Finset.mul_sum]
    · exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_le_sum fun x _ => bonferroni_pointwise_upper _ m

-- Section 2: Combinatorial Product Sums on `powersetCard`

private lemma powersetCard_prod_mul_sum (I : Finset ℕ) (g : ℕ → ℝ) (r : ℕ) :
    (∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a) * (∑ b ∈ I, g b) =
      ((r + 1 : ℕ) : ℝ) * (∑ T ∈ I.powersetCard (r + 1), ∏ a ∈ T, g a) +
        ∑ S ∈ I.powersetCard r, ∑ b ∈ S, (∏ a ∈ S, g a) * g b := by
  rw [Finset.sum_mul]
  have hsplit :
      ∑ S ∈ I.powersetCard r, (∏ a ∈ S, g a) * (∑ b ∈ I, g b) =
        (∑ S ∈ I.powersetCard r, ∑ b ∈ I \ S, (∏ a ∈ S, g a) * g b) +
          ∑ S ∈ I.powersetCard r, ∑ b ∈ S, (∏ a ∈ S, g a) * g b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum, Finset.sum_sdiff (Finset.mem_powersetCard.mp hS).1]
  rw [hsplit]
  congr 1
  have hrhs :
      ((r + 1 : ℕ) : ℝ) * (∑ T ∈ I.powersetCard (r + 1), ∏ a ∈ T, g a) =
        ∑ T ∈ I.powersetCard (r + 1), ∑ _b ∈ T, ∏ a ∈ T, g a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]
  rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p : Σ _ : Finset ℕ, ℕ => (⟨insert p.2 p.1, p.2⟩ : Σ _ : Finset ℕ, ℕ))
    (fun q : Σ _ : Finset ℕ, ℕ => (⟨q.1.erase q.2, q.2⟩ : Σ _ : Finset ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
    refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self b S⟩
    · exact Finset.insert_subset hp.2.1 hp.1.1
    · rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]
  · rintro ⟨T, b⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq ⊢
    refine ⟨⟨Finset.Subset.trans (Finset.erase_subset b T) hq.1.1, ?_⟩,
      hq.1.1 hq.2, Finset.notMem_erase b T⟩
    rw [Finset.card_erase_of_mem hq.2, hq.1.2]
    omega
  · rintro ⟨S, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at hp
    dsimp only
    rw [Finset.erase_insert hp.2.2]
  · rintro ⟨T, b⟩ hq
    simp only [Finset.mem_sigma] at hq
    dsimp only
    rw [Finset.insert_erase hq.2]
  · rintro ⟨S, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at hp
    rw [Finset.prod_insert hp.2.2, mul_comm]

private lemma powersetCard_diag_le (I : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ a ∈ I, 0 ≤ g a) (r : ℕ) :
    ∑ S ∈ I.powersetCard (r + 1), ∑ b ∈ S, (∏ a ∈ S, g a) * g b ≤
      (∑ b ∈ I, (g b) ^ 2) * (∑ T ∈ I.powersetCard r, ∏ a ∈ T, g a) := by
  rw [Finset.sum_sigma', Finset.sum_mul]
  have hrhs :
      ∑ b ∈ I, (g b) ^ 2 * (∑ T ∈ I.powersetCard r, ∏ a ∈ T, g a) =
        ∑ q ∈ I.sigma (fun _ => I.powersetCard r), (g q.1) ^ 2 * (∏ a ∈ q.2, g a) := by
    trans ∑ b ∈ I, ∑ T ∈ I.powersetCard r, (g b) ^ 2 * (∏ a ∈ T, g a)
    · exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    · exact Finset.sum_sigma' _ _ _
  rw [hrhs]
  let φ : (Σ _ : Finset ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) := fun p => ⟨p.2, p.1.erase p.2⟩
  let dom := (I.powersetCard (r + 1)).sigma (fun S => S)
  let cod := I.sigma (fun _ => I.powersetCard r)
  have hinj : Set.InjOn φ (dom : Set (Σ _ : Finset ℕ, ℕ)) := by
    rintro ⟨S₁, b₁⟩ h1 ⟨S₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, dom, Finset.mem_sigma] at h1 h2
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, her⟩
    have hS : S₁ = S₂ := by
      rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, her]
    subst hS
    rfl
  have hsub : dom.image φ ⊆ cod := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨S, b⟩, hp, rfl⟩
    simp only [dom, cod, φ, Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
    refine ⟨hp.1.1 hp.2, Finset.Subset.trans (Finset.erase_subset b S) hp.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hp.2, hp.1.2]
    omega
  have hval :
      ∑ p ∈ dom, (∏ a ∈ p.1, g a) * g p.2 =
        ∑ q ∈ dom.image φ, (g q.1) ^ 2 * (∏ a ∈ q.2, g a) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ⟨S, b⟩ hp => ?_
    simp only [dom, Finset.mem_sigma] at hp
    simp only [φ]
    rw [← Finset.mul_prod_erase S g hp.2]
    ring
  rw [hval]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro q hq _
  simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun a ha => hg a (hq.2.1 ha))

private lemma powersetCard_filter_tail_le (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℝ) (hg : ∀ a ∈ I, 0 ≤ g a) (r : ℕ) :
    ∑ S ∈ I.powersetCard (r + 1), ∑ _b ∈ S.filter P, ∏ a ∈ S, g a ≤
      (∑ b ∈ I.filter P, g b) * (∑ T ∈ I.powersetCard r, ∏ a ∈ T, g a) := by
  rw [Finset.sum_sigma', Finset.sum_mul]
  have hrhs :
      ∑ b ∈ I.filter P, g b * (∑ T ∈ I.powersetCard r, ∏ a ∈ T, g a) =
        ∑ q ∈ (I.filter P).sigma (fun _ => I.powersetCard r), g q.1 * (∏ a ∈ q.2, g a) := by
    trans ∑ b ∈ I.filter P, ∑ T ∈ I.powersetCard r, g b * (∏ a ∈ T, g a)
    · exact Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    · exact Finset.sum_sigma' _ _ _
  rw [hrhs]
  let φ : (Σ _ : Finset ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) := fun p => ⟨p.2, p.1.erase p.2⟩
  let dom := (I.powersetCard (r + 1)).sigma (fun S => S.filter P)
  let cod := (I.filter P).sigma (fun _ => I.powersetCard r)
  have hinj : Set.InjOn φ (dom : Set (Σ _ : Finset ℕ, ℕ)) := by
    rintro ⟨S₁, b₁⟩ h1 ⟨S₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, dom, Finset.mem_sigma, Finset.mem_filter] at h1 h2
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, her⟩
    have hS : S₁ = S₂ := by
      rw [← Finset.insert_erase h1.2.1, ← Finset.insert_erase h2.2.1, her]
    subst hS
    rfl
  have hsub : dom.image φ ⊆ cod := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨S, b⟩, hp, rfl⟩
    simp only [dom, cod, φ, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hp ⊢
    refine ⟨⟨hp.1.1 hp.2.1, hp.2.2⟩, Finset.Subset.trans (Finset.erase_subset b S) hp.1.1, ?_⟩
    rw [Finset.card_erase_of_mem hp.2.1, hp.1.2]
    omega
  have hval :
      ∑ p ∈ dom, ∏ a ∈ p.1, g a =
        ∑ q ∈ dom.image φ, g q.1 * (∏ a ∈ q.2, g a) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ⟨S, b⟩ hp => ?_
    simp only [dom, Finset.mem_sigma, Finset.mem_filter] at hp
    simp only [φ]
    exact (Finset.mul_prod_erase S g hp.2.1).symm
  rw [hval]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro q hq _
  simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter] at hq
  exact mul_nonneg (hg q.1 hq.1.1) (Finset.prod_nonneg fun a ha => hg a (hq.2.1 ha))

private lemma factorial_mul_powersetCard_le (I : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ a ∈ I, 0 ≤ g a)
    (r : ℕ) :
    (r.factorial : ℝ) * (∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a) ≤ (∑ a ∈ I, g a) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := powersetCard_prod_mul_sum I g r
    have hdiag_nn : 0 ≤ ∑ S ∈ I.powersetCard r, ∑ b ∈ S, (∏ a ∈ S, g a) * g b := by
      refine Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun b hb => ?_
      have hsub := (Finset.mem_powersetCard.mp hS).1
      exact mul_nonneg (Finset.prod_nonneg fun a ha => hg a (hsub ha)) (hg b (hsub hb))
    have hle1 :
        ((r + 1 : ℕ) : ℝ) * (∑ T ∈ I.powersetCard (r + 1), ∏ a ∈ T, g a) ≤
          (∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a) * (∑ b ∈ I, g b) := by linarith
    have hu_nn : 0 ≤ ∑ a ∈ I, g a := Finset.sum_nonneg hg
    calc
      ((r + 1).factorial : ℝ) * (∑ T ∈ I.powersetCard (r + 1), ∏ a ∈ T, g a)
          = (r.factorial : ℝ) * (((r + 1 : ℕ) : ℝ) *
              (∑ T ∈ I.powersetCard (r + 1), ∏ a ∈ T, g a)) := by
            rw [Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (r.factorial : ℝ) * ((∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a) * (∑ b ∈ I, g b)) :=
            mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
      _ = ((r.factorial : ℝ) * (∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a)) * (∑ b ∈ I, g b) := by
            ring
      _ ≤ (∑ a ∈ I, g a) ^ r * (∑ b ∈ I, g b) := mul_le_mul_of_nonneg_right ih hu_nn
      _ = (∑ a ∈ I, g a) ^ (r + 1) := by rw [pow_succ]

private lemma powersetCard_le_sum_pow (I : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ a ∈ I, 0 ≤ g a) (r : ℕ) :
    ∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a ≤ (∑ a ∈ I, g a) ^ r := by
  have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hnn : 0 ≤ ∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a :=
    Finset.sum_nonneg fun S hS => Finset.prod_nonneg fun a ha =>
      hg a ((Finset.mem_powersetCard.mp hS).1 ha)
  calc
    ∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a
        = 1 * ∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a := (one_mul _).symm
    _ ≤ (r.factorial : ℝ) * ∑ S ∈ I.powersetCard r, ∏ a ∈ S, g a :=
          mul_le_mul_of_nonneg_right h1 hnn
    _ ≤ (∑ a ∈ I, g a) ^ r := factorial_mul_powersetCard_le I g hg r

-- Section 3: Geometric Sums and `scale n` Asymptotics

private lemma geom_sum_Icc (q : ℝ) (hq : q ≠ 1) (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, q ^ j = q ^ a * (1 - q ^ (b + 1 - a)) / (1 - q) := by
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hpow : ∑ i ∈ Finset.range (b + 1 - a), q ^ (a + i) =
      q ^ a * ∑ i ∈ Finset.range (b + 1 - a), q ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => pow_add q a i
  rw [hpow, geom_sum_eq hq]
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hne' : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp [hne, hne']
  ring

private lemma geom_sum_Icc_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, q ^ j ≤ q ^ a / (1 - q) := by
  rw [geom_sum_Icc q (ne_of_lt hq1) a b]
  have hden : 0 < 1 - q := sub_pos.mpr hq1
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hden)
  have hpow_nn : 0 ≤ q ^ (b + 1 - a) := pow_nonneg hq0 _
  have hqa_nn : 0 ≤ q ^ a := pow_nonneg hq0 _
  nlinarith

private def T (n : ℕ) : ℝ := OMA.S_mo_84271.scale n

private def thresh (y : ℝ) (n : ℕ) : ℝ :=
  T n * Real.log (T n) + y * T n

private def kCut (y : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (thresh y n)

private def uSum (y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (kCut y n + 1) n, Real.exp (-(j : ℝ) / T n)

private def vSum (y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (kCut y n + 1) n, (Real.exp (-(j : ℝ) / T n)) ^ 2

private def eSum (y : ℝ) (r n : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc (kCut y n + 1) n).powersetCard r,
    ∏ a ∈ S, Real.exp (-(a : ℝ) / T n)

private def sTerm (y : ℝ) (r n : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc (kCut y n + 1) n).powersetCard r,
    if S.sum id ≤ n then (partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) else 0

private def ratio (y : ℝ) (n : ℕ) : ℝ :=
  (((Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => (p.parts.card : ℝ) ≤ thresh y n)).card : ℝ) / (partCard n : ℝ)

private lemma nat_eq_pi_sq_div_six_mul_T_sq (n : ℕ) :
    (n : ℝ) = Real.pi ^ 2 / 6 * (T n) ^ 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : (T n) ^ 2 = 6 * (n : ℝ) / Real.pi ^ 2 := by
    simp only [T, OMA.S_mo_84271.scale, div_pow]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ))]
  rw [hsq]
  field_simp [hpi]

private lemma tendsto_T_atTop : Filter.Tendsto T Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun n : ℕ => (6 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6) tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun n : ℕ => Real.sqrt (6 * (n : ℝ))) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [Filter.eventually_ge_atTop (max 0 b ^ 2)] with x hx
      have hxb : b ≤ max 0 b := le_max_right 0 b
      have hsq : max 0 b ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (le_max_left 0 b)]
        exact Real.sqrt_le_sqrt hx
      linarith).comp h1
  have h3 : Filter.Tendsto (fun n : ℕ => Real.sqrt (6 * (n : ℝ)) / Real.pi)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const Real.pi_pos h2
  exact h3

private lemma tendsto_log_T_atTop :
    Filter.Tendsto (fun n => Real.log (T n)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_T_atTop

private lemma eventually_T_gt_one : ∀ᶠ n in Filter.atTop, 1 < T n :=
  (Filter.tendsto_atTop.mp tendsto_T_atTop 2).mono fun _ hn => by linarith

private lemma eventually_thresh_nonneg (y : ℝ) :
    ∀ᶠ n in Filter.atTop, 0 ≤ thresh y n := by
  filter_upwards [eventually_T_gt_one, Filter.tendsto_atTop.mp tendsto_log_T_atTop (-y)] with n hT hlog
  have hT0 : 0 ≤ T n := by linarith
  have hfac : 0 ≤ Real.log (T n) + y := by linarith
  have heq : thresh y n = T n * (Real.log (T n) + y) := by simp only [thresh]; ring
  rw [heq]
  exact mul_nonneg hT0 hfac

private lemma tendsto_n_sub_k_div_T (y : ℝ) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) - (kCut y n : ℝ)) / T n) Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * T n + (1 - y))
      Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_T_atTop).atTop_add
      tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [eventually_T_gt_one, eventually_thresh_nonneg y] with n hT hth
  have hTpos : 0 < T n := by linarith
  have hk_le : (kCut y n : ℝ) ≤ thresh y n := Nat.floor_le hth
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (3 / 2 : ℝ) ≤ Real.pi ^ 2 / 6 := by nlinarith
  have hnT : (n : ℝ) / T n = Real.pi ^ 2 / 6 * T n := by
    rw [nat_eq_pi_sq_div_six_mul_T_sq n]
    field_simp [ne_of_gt hTpos]
  have hlog : Real.log (T n) ≤ T n - 1 := Real.log_le_sub_one_of_pos hTpos
  have hkT : (kCut y n : ℝ) / T n ≤ Real.log (T n) + y := by
    rw [div_le_iff₀ hTpos]
    calc (kCut y n : ℝ) ≤ thresh y n := hk_le
      _ = (Real.log (T n) + y) * T n := by simp only [thresh]; ring
  rw [sub_div, hnT]
  nlinarith

private lemma eventually_k_lt_n (y : ℝ) : ∀ᶠ n in Filter.atTop, kCut y n < n := by
  filter_upwards [eventually_T_gt_one,
    Filter.tendsto_atTop.mp (tendsto_n_sub_k_div_T y) 1] with n hT hdiv
  have hTpos : 0 < T n := by linarith
  have hsub : T n ≤ (n : ℝ) - (kCut y n : ℝ) := by
    rwa [le_div_iff₀ hTpos, one_mul] at hdiv
  have hlt : (kCut y n : ℝ) < (n : ℝ) := by linarith
  exact_mod_cast hlt

private lemma tendsto_T_mul_exp_k_succ (y : ℝ) :
    Filter.Tendsto
      (fun n => T n * Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n)))
      Filter.atTop (𝓝 (Real.exp (-y))) := by
  have hexp_lim :
      Filter.Tendsto
        (fun n => Real.log (T n) - ((kCut y n : ℝ) + 1) / T n)
        Filter.atTop (𝓝 (-y)) := by
    have hinv : Filter.Tendsto (fun n => (T n)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_T_atTop
    have hlo : Filter.Tendsto (fun n => -y - (T n)⁻¹) Filter.atTop (𝓝 (-y)) := by
      simpa using tendsto_const_nhds.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_T_gt_one, eventually_thresh_nonneg y] with n hT hth
      have hTpos : 0 < T n := by linarith
      have hk_le : (kCut y n : ℝ) ≤ thresh y n := Nat.floor_le hth
      have hdiv : ((kCut y n : ℝ) + 1) / T n ≤ Real.log (T n) + y + (T n)⁻¹ := by
        rw [div_le_iff₀ hTpos]
        have heq : (Real.log (T n) + y + (T n)⁻¹) * T n = thresh y n + 1 := by
          simp only [thresh]
          field_simp [ne_of_gt hTpos]
        linarith
      linarith
    · filter_upwards [eventually_T_gt_one] with n hT
      have hTpos : 0 < T n := by linarith
      have hk_gt : thresh y n < (kCut y n : ℝ) + 1 := Nat.lt_floor_add_one (thresh y n)
      have hdiv : Real.log (T n) + y ≤ ((kCut y n : ℝ) + 1) / T n := by
        rw [le_div_iff₀ hTpos]
        have heq : (Real.log (T n) + y) * T n = thresh y n := by simp only [thresh]; ring
        linarith
      linarith
  have hcomp := (Real.continuous_exp.tendsto (-y)).comp hexp_lim
  refine hcomp.congr' ?_
  filter_upwards [eventually_T_gt_one] with n hT
  have hTpos : 0 < T n := by linarith
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  calc Real.exp (Real.log (T n) - ((kCut y n : ℝ) + 1) / T n)
      = Real.exp (Real.log (T n) + -(((kCut y n : ℝ) + 1) / T n)) := by rw [sub_eq_add_neg]
    _ = Real.exp (Real.log (T n)) * Real.exp (-(((kCut y n : ℝ) + 1) / T n)) := Real.exp_add _ _
    _ = T n * Real.exp (-(((kCut y n : ℝ) + 1) / T n)) := by rw [Real.exp_log hTpos]

private lemma tendsto_T_mul_one_sub_exp :
    Filter.Tendsto (fun n => T n * (1 - Real.exp (-1 / T n))) Filter.atTop (𝓝 1) := by
  have hinv : Filter.Tendsto (fun n => (T n)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_T_atTop
  have hlo : Filter.Tendsto (fun n => (1 + (T n)⁻¹)⁻¹) Filter.atTop (𝓝 1) := by
    have hden : Filter.Tendsto (fun n => 1 + (T n)⁻¹) Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    simpa using hden.inv₀ (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_T_gt_one] with n hT
    have hTpos : 0 < T n := by linarith
    have hxpos : 0 < 1 / T n := div_pos one_pos hTpos
    have hexp : 1 + 1 / T n ≤ Real.exp (1 / T n) := by linarith [Real.add_one_le_exp (1 / T n)]
    have hinv_le : Real.exp (-1 / T n) ≤ (1 + 1 / T n)⁻¹ := by
      have hneg : -1 / T n = -(1 / T n) := by ring
      rw [hneg, Real.exp_neg]
      exact inv_anti₀ (by linarith) hexp
    have hsub : (1 / T n) / (1 + 1 / T n) ≤ 1 - Real.exp (-1 / T n) := by
      have h1 : 1 - (1 + 1 / T n)⁻¹ = (1 / T n) / (1 + 1 / T n) := by
        have hne : 1 + 1 / T n ≠ 0 := by positivity
        field_simp [hne]
        ring
      linarith
    have hmul : T n * ((1 / T n) / (1 + 1 / T n)) = (1 + (T n)⁻¹)⁻¹ := by
      have hTne : T n ≠ 0 := ne_of_gt hTpos
      have hne : 1 + (T n)⁻¹ ≠ 0 := by positivity
      field_simp [hTne, hne]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hsub (le_of_lt hTpos)
  · filter_upwards [eventually_T_gt_one] with n hT
    have hTpos : 0 < T n := by linarith
    have hneg : -1 / T n = -(1 / T n) := by ring
    rw [hneg]
    have h1 : -(1 / T n) + 1 ≤ Real.exp (-(1 / T n)) := Real.add_one_le_exp (-(1 / T n))
    have h2 : 1 - Real.exp (-(1 / T n)) ≤ 1 / T n := by linarith
    calc T n * (1 - Real.exp (-(1 / T n))) ≤ T n * (1 / T n) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hTpos)
      _ = 1 := mul_one_div_cancel (ne_of_gt hTpos)

private lemma tendsto_uSum (y : ℝ) :
    Filter.Tendsto (uSum y) Filter.atTop (𝓝 (Real.exp (-y))) := by
  have htail :
      Filter.Tendsto (fun n : ℕ => 1 - Real.exp (-((n : ℝ) - (kCut y n : ℝ)) / T n))
        Filter.atTop (𝓝 1) := by
    have hbot : Filter.Tendsto (fun n : ℕ => -(((n : ℝ) - (kCut y n : ℝ)) / T n))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (tendsto_n_sub_k_div_T y)
    have hexp0 : Filter.Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) - (kCut y n : ℝ)) / T n))
        Filter.atTop (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp hbot).congr fun n => ?_
      simp only [Function.comp_apply, neg_div]
    simpa using tendsto_const_nhds.sub hexp0
  have hquot :
      Filter.Tendsto
        (fun n : ℕ =>
          (T n * Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n))) *
            (1 - Real.exp (-((n : ℝ) - (kCut y n : ℝ)) / T n)) /
            (T n * (1 - Real.exp (-1 / T n))))
        Filter.atTop (𝓝 (Real.exp (-y))) := by
    have h1 := ((tendsto_T_mul_exp_k_succ y).mul htail).div tendsto_T_mul_one_sub_exp one_ne_zero
    rw [mul_one, div_one] at h1
    exact h1.congr fun _ => rfl
  refine hquot.congr' ?_
  filter_upwards [eventually_T_gt_one, eventually_k_lt_n y] with n hT hkn
  have hTpos : 0 < T n := by linarith
  have hTne : T n ≠ 0 := ne_of_gt hTpos
  set q := Real.exp (-1 / T n)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [div_pos one_pos hTpos])
  have hq_pow : ∀ j : ℕ, Real.exp (-(j : ℝ) / T n) = q ^ j := fun j => by
    simp only [q, ← Real.exp_nat_mul]
    congr 1
    ring
  have hu : uSum y n = q ^ (kCut y n + 1) * (1 - q ^ (n - kCut y n)) / (1 - q) := by
    simp only [uSum]
    have hrew : ∑ j ∈ Finset.Icc (kCut y n + 1) n, Real.exp (-(j : ℝ) / T n) =
        ∑ j ∈ Finset.Icc (kCut y n + 1) n, q ^ j :=
      Finset.sum_congr rfl fun j _ => hq_pow j
    rw [hrew, geom_sum_Icc q (ne_of_lt hq_lt) (kCut y n + 1) n]
    have hsub : n + 1 - (kCut y n + 1) = n - kCut y n := by omega
    rw [hsub]
  rw [hu]
  have hq1 : q ^ (kCut y n + 1) = Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n)) := by
    rw [← hq_pow (kCut y n + 1), neg_div]
  have hq2 : q ^ (n - kCut y n) = Real.exp (-((n : ℝ) - (kCut y n : ℝ)) / T n) := by
    rw [← hq_pow (n - kCut y n), Nat.cast_sub (le_of_lt hkn)]
  rw [hq1, hq2]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq_lt)
  field_simp [hTne, h1q]

private lemma tendsto_vSum (y : ℝ) :
    Filter.Tendsto (vSum y) Filter.atTop (𝓝 0) := by
  have hexp0 :
      Filter.Tendsto (fun n => Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n)))
        Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun n => (T n)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_T_atTop
    have hprod :
        Filter.Tendsto
          (fun n => (T n)⁻¹ * (T n * Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n))))
          Filter.atTop (𝓝 0) := by
      simpa using hinv.mul (tendsto_T_mul_exp_k_succ y)
    refine hprod.congr' ?_
    filter_upwards [eventually_T_gt_one] with n hT
    have hTne : T n ≠ 0 := by linarith
    field_simp [hTne]
  have hhi :
      Filter.Tendsto
        (fun n => Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n)) * uSum y n)
        Filter.atTop (𝓝 0) := by
    simpa using hexp0.mul (tendsto_uSum y)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · exact Filter.Eventually.of_forall fun n =>
      Finset.sum_nonneg fun j _ => sq_nonneg _
  · filter_upwards [eventually_T_gt_one] with n hT
    have hTpos : 0 < T n := by linarith
    simp only [vSum, uSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_ge : kCut y n + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hle : Real.exp (-(j : ℝ) / T n) ≤
        Real.exp (-(((kCut y n + 1 : ℕ) : ℝ) / T n)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      refine neg_le_neg (div_le_div_of_nonneg_right ?_ (le_of_lt hTpos))
      exact_mod_cast hj_ge
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))

private lemma tendsto_eSum (y : ℝ) (r : ℕ) :
    Filter.Tendsto (eSum y r) Filter.atTop (𝓝 ((Real.exp (-y)) ^ r / (r.factorial : ℝ))) := by
  induction r with
  | zero =>
    have heq : eSum y 0 = fun _ => 1 := funext fun n => by simp [eSum]
    rw [heq]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact tendsto_const_nhds
  | succ r ih =>
    have hrem :
        Filter.Tendsto
          (fun n => ∑ S ∈ (Finset.Icc (kCut y n + 1) n).powersetCard r,
            ∑ b ∈ S, (∏ a ∈ S, Real.exp (-(a : ℝ) / T n)) * Real.exp (-(b : ℝ) / T n))
          Filter.atTop (𝓝 0) := by
      cases r with
      | zero =>
        have hz :
            (fun n => ∑ S ∈ (Finset.Icc (kCut y n + 1) n).powersetCard 0,
              ∑ b ∈ S, (∏ a ∈ S, Real.exp (-(a : ℝ) / T n)) * Real.exp (-(b : ℝ) / T n)) =
            fun _ => 0 := funext fun n => by simp
        rw [hz]
        exact tendsto_const_nhds
      | succ r' =>
        have hhi : Filter.Tendsto (fun n => vSum y n * (uSum y n) ^ r') Filter.atTop (𝓝 0) := by
          simpa using (tendsto_vSum y).mul ((tendsto_uSum y).pow r')
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
        · exact Filter.Eventually.of_forall fun n =>
            Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun b _ =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
                (le_of_lt (Real.exp_pos _))
        · exact Filter.Eventually.of_forall fun n => by
            let g : ℕ → ℝ := fun a => Real.exp (-(a : ℝ) / T n)
            have hg : ∀ a ∈ Finset.Icc (kCut y n + 1) n, 0 ≤ g a :=
              fun _ _ => le_of_lt (Real.exp_pos _)
            calc
              ∑ S ∈ (Finset.Icc (kCut y n + 1) n).powersetCard (r' + 1),
                  ∑ b ∈ S, (∏ a ∈ S, g a) * g b
                  ≤ (∑ b ∈ Finset.Icc (kCut y n + 1) n, (g b) ^ 2) *
                      (∑ S ∈ (Finset.Icc (kCut y n + 1) n).powersetCard r', ∏ a ∈ S, g a) :=
                    powersetCard_diag_le _ g hg r'
              _ ≤ vSum y n * (uSum y n) ^ r' :=
                    mul_le_mul_of_nonneg_left (powersetCard_le_sum_pow _ g hg r')
                      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hmul :
        Filter.Tendsto (fun n => ((r + 1 : ℕ) : ℝ) * eSum y (r + 1) n) Filter.atTop
          (𝓝 ((Real.exp (-y)) ^ r / (r.factorial : ℝ) * Real.exp (-y))) := by
      have hdiff := (ih.mul (tendsto_uSum y)).sub hrem
      rw [sub_zero] at hdiff
      refine hdiff.congr fun n => ?_
      have hid := powersetCard_prod_mul_sum (Finset.Icc (kCut y n + 1) n)
        (fun a => Real.exp (-(a : ℝ) / T n)) r
      change eSum y r n * uSum y n = ((r + 1 : ℕ) : ℝ) * eSum y (r + 1) n + _ at hid
      change eSum y r n * uSum y n - _ = ((r + 1 : ℕ) : ℝ) * eSum y (r + 1) n
      linarith
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdiv := hmul.div_const ((r + 1 : ℕ) : ℝ)
    have hlim :
        (Real.exp (-y)) ^ r / (r.factorial : ℝ) * Real.exp (-y) / ((r + 1 : ℕ) : ℝ) =
          (Real.exp (-y)) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hr1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    field_simp [hr1]

-- Section 4: `sTerm y r n → (exp (-y))^r / r!`

private lemma eventually_A_mul_T_log_le_nat (A : ℝ) (hA : 0 < A) :
    ∀ᶠ n in Filter.atTop, A * T n * Real.log (T n) ≤ (n : ℝ) := by
  filter_upwards [eventually_T_gt_one,
    Filter.tendsto_atTop.mp tendsto_T_atTop ((2 * A) ^ 2)] with n hT hTbig
  have hTpos : 0 < T n := by linarith
  have hsq_pos : 0 < Real.sqrt (T n) := Real.sqrt_pos.mpr hTpos
  have hlog : Real.log (T n) ≤ 2 * Real.sqrt (T n) := by
    have h1 : Real.log (T n) = 2 * Real.log (Real.sqrt (T n)) := by
      conv_lhs => rw [← Real.sq_sqrt (le_of_lt hTpos)]
      rw [Real.log_pow]
      ring
    have h2 : Real.log (Real.sqrt (T n)) ≤ Real.sqrt (T n) - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    linarith
  have h2A : 2 * A ≤ Real.sqrt (T n) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * A)]
    exact Real.sqrt_le_sqrt hTbig
  have hAlog : A * Real.log (T n) ≤ T n := by
    calc A * Real.log (T n) ≤ A * (2 * Real.sqrt (T n)) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hA)
      _ = (2 * A) * Real.sqrt (T n) := by ring
      _ ≤ Real.sqrt (T n) * Real.sqrt (T n) :=
          mul_le_mul_of_nonneg_right h2A (le_of_lt hsq_pos)
      _ = T n := Real.mul_self_sqrt (le_of_lt hTpos)
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  rw [nat_eq_pi_sq_div_six_mul_T_sq n]
  have hmul : A * T n * Real.log (T n) ≤ (T n) ^ 2 := by
    calc A * T n * Real.log (T n) = T n * (A * Real.log (T n)) := by ring
      _ ≤ T n * T n := mul_le_mul_of_nonneg_left hAlog (le_of_lt hTpos)
      _ = (T n) ^ 2 := (sq (T n)).symm
  nlinarith [sq_nonneg (T n)]

private lemma tendsto_large_elem_sum (y : ℝ) :
    Filter.Tendsto
      (fun n => ∑ b ∈ (Finset.Icc (kCut y n + 1) n).filter
        (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)), Real.exp (-(b : ℝ) / T n))
      Filter.atTop (𝓝 0) := by
  have hhi : Filter.Tendsto (fun n => 2 * (T n)⁻¹) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_T_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · exact Filter.Eventually.of_forall fun n =>
      Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
  · filter_upwards [eventually_T_gt_one] with n hT
    have hTpos : 0 < T n := by linarith
    have hlog_pos : 0 < Real.log (T n) := Real.log_pos hT
    set m₀ := Nat.floor (2 * T n * Real.log (T n)) + 1
    have hsub : (Finset.Icc (kCut y n + 1) n).filter
        (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)) ⊆ Finset.Icc m₀ n := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨?_, hb.1.2⟩
      have hlt : Nat.floor (2 * T n * Real.log (T n)) < b :=
        (Nat.floor_lt (by positivity)).mpr hb.2
      omega
    set q := Real.exp (-1 / T n)
    have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith [div_pos one_pos hTpos])
    have hq_pow : ∀ j : ℕ, Real.exp (-(j : ℝ) / T n) = q ^ j := fun j => by
      simp only [q, ← Real.exp_nat_mul]
      congr 1
      ring
    have h1 :
        ∑ b ∈ (Finset.Icc (kCut y n + 1) n).filter
            (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)), Real.exp (-(b : ℝ) / T n)
          ≤ q ^ m₀ / (1 - q) := by
      calc
        ∑ b ∈ (Finset.Icc (kCut y n + 1) n).filter
              (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)), Real.exp (-(b : ℝ) / T n)
            ≤ ∑ b ∈ Finset.Icc m₀ n, Real.exp (-(b : ℝ) / T n) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_of_lt (Real.exp_pos _)
        _ = ∑ b ∈ Finset.Icc m₀ n, q ^ b := Finset.sum_congr rfl fun b _ => hq_pow b
        _ ≤ q ^ m₀ / (1 - q) := geom_sum_Icc_le q hq0 hq1 m₀ n
    have hnum : q ^ m₀ ≤ ((T n)⁻¹) ^ 2 := by
      rw [← hq_pow m₀]
      have hm₀ : 2 * T n * Real.log (T n) < (m₀ : ℝ) := by
        simp only [m₀, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hexp_le : Real.exp (-(m₀ : ℝ) / T n) ≤ Real.exp (-2 * Real.log (T n)) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ hTpos]
        linarith
      have hpow2 : Real.exp (-2 * Real.log (T n)) = ((T n)⁻¹) ^ 2 := by
        have hrew : -2 * Real.log (T n) = (2 : ℕ) * (-Real.log (T n)) := by push_cast; ring
        rw [hrew, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hTpos]
      linarith
    have hden : (2 * T n)⁻¹ ≤ 1 - q := by
      have hexp : 1 + 1 / T n ≤ Real.exp (1 / T n) := by linarith [Real.add_one_le_exp (1 / T n)]
      have hqle : q ≤ (1 + 1 / T n)⁻¹ := by
        simp only [q]
        have hneg : -1 / T n = -(1 / T n) := by ring
        rw [hneg, Real.exp_neg]
        exact inv_anti₀ (by positivity) hexp
      have h1 : 1 - (1 + 1 / T n)⁻¹ = (T n + 1)⁻¹ := by
        have hTne : T n ≠ 0 := ne_of_gt hTpos
        have hne1 : 1 + 1 / T n ≠ 0 := by positivity
        have hne2 : T n + 1 ≠ 0 := by positivity
        field_simp [hTne, hne1, hne2]
        ring
      have h2 : (2 * T n)⁻¹ ≤ (T n + 1)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      linarith
    have hdiv_le : q ^ m₀ / (1 - q) ≤ ((T n)⁻¹) ^ 2 / (2 * T n)⁻¹ := by
      calc q ^ m₀ / (1 - q) ≤ ((T n)⁻¹) ^ 2 / (1 - q) :=
            div_le_div_of_nonneg_right hnum (sub_nonneg.mpr (le_of_lt hq1))
        _ ≤ ((T n)⁻¹) ^ 2 / (2 * T n)⁻¹ :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    have hsimp : ((T n)⁻¹) ^ 2 / (2 * T n)⁻¹ = 2 * (T n)⁻¹ := by
      have hTne : T n ≠ 0 := ne_of_gt hTpos
      field_simp [hTne]
    linarith

private lemma prod_exp_eq_exp_neg_sum (S : Finset ℕ) (t : ℝ) :
    ∏ a ∈ S, Real.exp (-(a : ℝ) / t) = Real.exp (-((S.sum id : ℕ) : ℝ) / t) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Nat.cast_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]
  rfl

private lemma tendsto_sTerm_sub_eSum
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε)
    (y : ℝ) (r : ℕ) :
    Filter.Tendsto (fun n => sTerm y r n - eSum y r n) Filter.atTop (𝓝 0) := by
  cases r with
  | zero =>
    have hz : (fun n => sTerm y 0 n - eSum y 0 n) = fun _ => 0 := funext fun n => by
      simp only [sTerm, eSum, Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_empty,
        Nat.zero_le, ↓reduceIte, Nat.sub_zero, Finset.prod_empty]
      have hpos : (partCard n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (partCard_pos n))
      rw [div_self hpos, sub_self]
    rw [hz]
    exact tendsto_const_nhds
  | succ r' =>
    rcases h_le with ⟨C₀, hC₀, N_le, hC_bound⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    set A : ℝ := 2 * ((r' + 1 : ℕ) : ℝ)
    have hA : 0 < A := by positivity
    set M_e : ℝ := (Real.exp (-y)) ^ (r' + 1) / ((r' + 1).factorial : ℝ) + 1
    have hM_e : 0 < M_e := by positivity
    set δ : ℝ := ε / (2 * M_e)
    have hδ : 0 < δ := by positivity
    obtain ⟨N_t, h_t⟩ := h_tendsto A hA δ hδ
    have hE_ev : ∀ᶠ n in Filter.atTop, eSum y (r' + 1) n ≤ M_e := by
      have hlim := Metric.tendsto_atTop.mp (tendsto_eSum y (r' + 1)) 1 one_pos
      rcases hlim with ⟨N₁, hN₁⟩
      exact Filter.eventually_atTop.mpr ⟨N₁, fun n hn => by
        have hdist := hN₁ n hn
        rw [Real.dist_eq] at hdist
        linarith [(abs_lt.mp hdist).2]⟩
    have htail_lim :
        Filter.Tendsto
          (fun n => (C₀ + 1) *
            ((∑ b ∈ (Finset.Icc (kCut y n + 1) n).filter
                (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)),
                Real.exp (-(b : ℝ) / T n)) * eSum y r' n))
          Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_large_elem_sum y).mul (tendsto_eSum y r'))
    have htail_ev :
        ∀ᶠ n in Filter.atTop,
          (C₀ + 1) *
            ((∑ b ∈ (Finset.Icc (kCut y n + 1) n).filter
                (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)),
                Real.exp (-(b : ℝ) / T n)) * eSum y r' n) < ε / 2 := by
      have hlim := Metric.tendsto_atTop.mp htail_lim (ε / 2) (by linarith)
      rcases hlim with ⟨N₂, hN₂⟩
      exact Filter.eventually_atTop.mpr ⟨N₂, fun n hn => by
        have hdist := hN₂ n hn
        rw [Real.dist_eq, sub_zero] at hdist
        exact (abs_lt.mp hdist).2⟩
    have hcomb :
        ∀ᶠ n in Filter.atTop,
          N_le ≤ n ∧ N_t ≤ n ∧ A * T n * Real.log (T n) ≤ (n : ℝ) ∧
            eSum y (r' + 1) n ≤ M_e ∧
            (C₀ + 1) *
              ((∑ b ∈ (Finset.Icc (kCut y n + 1) n).filter
                  (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)),
                  Real.exp (-(b : ℝ) / T n)) * eSum y r' n) < ε / 2 := by
      filter_upwards [Filter.eventually_ge_atTop N_le, Filter.eventually_ge_atTop N_t,
        eventually_A_mul_T_log_le_nat A hA, hE_ev, htail_ev] with n h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    rcases Filter.eventually_atTop.mp hcomb with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hn_le, hn_t, hAn, hE_le, htail_lt⟩
    rw [Real.dist_eq, sub_zero]
    let I := Finset.Icc (kCut y n + 1) n
    let termS : Finset ℕ → ℝ := fun S =>
      if S.sum id ≤ n then (partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) else 0
    let termE : Finset ℕ → ℝ := fun S => ∏ a ∈ S, Real.exp (-(a : ℝ) / T n)
    have hdiff : sTerm y (r' + 1) n - eSum y (r' + 1) n =
        ∑ S ∈ I.powersetCard (r' + 1), (termS S - termE S) := by
      simp only [sTerm, eSum, I, termS, termE, Finset.sum_sub_distrib]
    rw [hdiff]
    have habs :
        |∑ S ∈ I.powersetCard (r' + 1), (termS S - termE S)| ≤
          (∑ S ∈ (I.powersetCard (r' + 1)).filter
              (fun S => ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), |termS S - termE S|) +
          (∑ S ∈ (I.powersetCard (r' + 1)).filter
              (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), |termS S - termE S|) := by
      calc |∑ S ∈ I.powersetCard (r' + 1), (termS S - termE S)|
          ≤ ∑ S ∈ I.powersetCard (r' + 1), |termS S - termE S| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = _ := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsmall :
        ∑ S ∈ (I.powersetCard (r' + 1)).filter
            (fun S => ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), |termS S - termE S| ≤
          ε / 2 := by
      have hpt :
          ∀ S ∈ (I.powersetCard (r' + 1)).filter
            (fun S => ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)),
            |termS S - termE S| ≤ δ * termE S := by
        intro S hS
        have hSm : ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n) := (Finset.mem_filter.mp hS).2
        have hmn : S.sum id ≤ n := by exact_mod_cast le_trans hSm hAn
        have hbd := h_t n hn_t (S.sum id) hmn hSm
        have hE_eq : termE S = Real.exp (-((S.sum id : ℕ) : ℝ) / T n) :=
          prod_exp_eq_exp_neg_sum S (T n)
        have hS_eq : termS S = (partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) :=
          if_pos hmn
        rw [hS_eq, hE_eq]
        have heq_mul :
            (partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) -
                Real.exp (-((S.sum id : ℕ) : ℝ) / T n) =
              ((partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) *
                Real.exp (((S.sum id : ℕ) : ℝ) / T n) - 1) *
                Real.exp (-((S.sum id : ℕ) : ℝ) / T n) := by
          have hexp1 :
              Real.exp (((S.sum id : ℕ) : ℝ) / T n) *
                Real.exp (-((S.sum id : ℕ) : ℝ) / T n) = 1 := by
            rw [← Real.exp_add]
            have hz : ((S.sum id : ℕ) : ℝ) / T n + -((S.sum id : ℕ) : ℝ) / T n = 0 := by ring
            rw [hz, Real.exp_zero]
          calc
            (partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) -
                  Real.exp (-((S.sum id : ℕ) : ℝ) / T n)
                = (partCard (n - S.sum id) : ℝ) / (partCard n : ℝ) *
                    (Real.exp (((S.sum id : ℕ) : ℝ) / T n) *
                      Real.exp (-((S.sum id : ℕ) : ℝ) / T n)) -
                    Real.exp (-((S.sum id : ℕ) : ℝ) / T n) := by rw [hexp1, mul_one]
            _ = _ := by ring
        rw [heq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hbd (le_of_lt (Real.exp_pos _))
      calc
        ∑ S ∈ (I.powersetCard (r' + 1)).filter
              (fun S => ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), |termS S - termE S|
            ≤ ∑ S ∈ (I.powersetCard (r' + 1)).filter
                (fun S => ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), δ * termE S :=
              Finset.sum_le_sum hpt
        _ = δ * ∑ S ∈ (I.powersetCard (r' + 1)).filter
                (fun S => ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), termE S :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ δ * eSum y (r' + 1) n := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hδ)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
        _ ≤ δ * M_e := mul_le_mul_of_nonneg_left hE_le (le_of_lt hδ)
        _ = ε / 2 := by
              simp only [δ]
              have hne : M_e ≠ 0 := ne_of_gt hM_e
              field_simp [hne]
    have hlarge :
        ∑ S ∈ (I.powersetCard (r' + 1)).filter
            (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), |termS S - termE S| <
          ε / 2 := by
      have hpt :
          ∀ S ∈ (I.powersetCard (r' + 1)).filter
            (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)),
            |termS S - termE S| ≤ (C₀ + 1) * termE S := by
        intro S _
        have hE_eq : termE S = Real.exp (-((S.sum id : ℕ) : ℝ) / T n) :=
          prod_exp_eq_exp_neg_sum S (T n)
        have hE_nn : 0 ≤ termE S := by rw [hE_eq]; exact le_of_lt (Real.exp_pos _)
        have hS_nn : 0 ≤ termS S := by
          simp only [termS]
          split_ifs
          · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · exact le_rfl
        have hS_le : termS S ≤ C₀ * termE S := by
          simp only [termS]
          split_ifs with hmn
          · rw [hE_eq]
            exact hC_bound n hn_le (S.sum id) hmn
          · exact mul_nonneg (le_of_lt hC₀) hE_nn
        calc |termS S - termE S| ≤ |termS S| + |termE S| := abs_sub _ _
          _ = termS S + termE S := by rw [abs_of_nonneg hS_nn, abs_of_nonneg hE_nn]
          _ ≤ C₀ * termE S + termE S := by linarith
          _ = (C₀ + 1) * termE S := by ring
      have hhas_big :
          ∀ S ∈ (I.powersetCard (r' + 1)).filter
            (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)),
            termE S ≤
              ∑ _b ∈ S.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)), termE S := by
        intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, hgt⟩
        have hgt' : A * T n * Real.log (T n) < ((S.sum id : ℕ) : ℝ) := lt_of_not_ge hgt
        have hex : ∃ b ∈ S, 2 * T n * Real.log (T n) < (b : ℝ) := by
          by_contra hall
          simp only [not_exists, not_and, not_lt] at hall
          have hsum_le : ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n) := by
            calc ((S.sum id : ℕ) : ℝ) = ∑ b ∈ S, (b : ℝ) := by rw [Nat.cast_sum]; rfl
              _ ≤ ∑ _b ∈ S, (2 * T n * Real.log (T n)) := Finset.sum_le_sum hall
              _ = (S.card : ℝ) * (2 * T n * Real.log (T n)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ = A * T n * Real.log (T n) := by
                    rw [(Finset.mem_powersetCard.mp hSp).2]
                    simp only [A]
                    ring
          linarith
        rcases hex with ⟨b₀, hb₀, hgt₀⟩
        have hcard_pos :
            1 ≤ (S.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ))).card :=
          Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hgt₀⟩⟩
        rw [Finset.sum_const, nsmul_eq_mul]
        have h1 :
            (1 : ℝ) ≤ ((S.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ))).card : ℝ) :=
          by exact_mod_cast hcard_pos
        have hE_nn : 0 ≤ termE S := Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
        nlinarith
      have hsum_tail :
          ∑ S ∈ (I.powersetCard (r' + 1)).filter
              (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), termE S
            ≤ (∑ b ∈ I.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)),
                  Real.exp (-(b : ℝ) / T n)) * eSum y r' n := by
        calc
          ∑ S ∈ (I.powersetCard (r' + 1)).filter
                (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), termE S
              ≤ ∑ S ∈ (I.powersetCard (r' + 1)).filter
                  (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)),
                  ∑ _b ∈ S.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)), termE S :=
                Finset.sum_le_sum hhas_big
          _ ≤ ∑ S ∈ I.powersetCard (r' + 1),
                ∑ _b ∈ S.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)), termE S :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
                Finset.sum_nonneg fun _ _ =>
                  Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
          _ ≤ (∑ b ∈ I.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)),
                Real.exp (-(b : ℝ) / T n)) * eSum y r' n :=
              powersetCard_filter_tail_le I (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ))
                (fun a => Real.exp (-(a : ℝ) / T n))
                (fun _ _ => le_of_lt (Real.exp_pos _)) r'
      calc
        ∑ S ∈ (I.powersetCard (r' + 1)).filter
              (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), |termS S - termE S|
            ≤ ∑ S ∈ (I.powersetCard (r' + 1)).filter
                (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)),
                (C₀ + 1) * termE S :=
              Finset.sum_le_sum hpt
        _ = (C₀ + 1) * ∑ S ∈ (I.powersetCard (r' + 1)).filter
                (fun S => ¬ ((S.sum id : ℕ) : ℝ) ≤ A * T n * Real.log (T n)), termE S :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ (C₀ + 1) * ((∑ b ∈ I.filter (fun b : ℕ => 2 * T n * Real.log (T n) < (b : ℝ)),
                Real.exp (-(b : ℝ) / T n)) * eSum y r' n) :=
              mul_le_mul_of_nonneg_left hsum_tail (by linarith)
        _ < ε / 2 := htail_lt
    linarith

private lemma tendsto_sTerm
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε)
    (y : ℝ) (r : ℕ) :
    Filter.Tendsto (sTerm y r) Filter.atTop (𝓝 ((Real.exp (-y)) ^ r / (r.factorial : ℝ))) := by
  have hadd := (tendsto_sTerm_sub_eSum h_le h_tendsto y r).add (tendsto_eSum y r)
  rw [zero_add] at hadd
  refine hadd.congr fun n => ?_
  ring

-- Section 5: Connecting `ratio` to Bonferroni Sums & Final Limit

private lemma ratio_bonferroni_bounds
    (h_subset : ∀ (n : ℕ) (S : Finset ℕ), (∀ j ∈ S, 1 ≤ j) →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ S, j ∈ p.parts)).card =
        if S.sum id ≤ n then partCard (n - S.sum id) else 0)
    (h_conj : ∀ (n k : ℕ),
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ k)).card =
        ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, j ≤ k)).card)
    (y : ℝ) (n m : ℕ) (hth : 0 ≤ thresh y n) :
    (∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * sTerm y r n) ≤ ratio y n ∧
      ratio y n ≤ ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * sTerm y r n := by
  have hpc_pos : (0 : ℝ) < (partCard n : ℝ) := Nat.cast_pos.mpr (partCard_pos n)
  let I := Finset.Icc (kCut y n + 1) n
  have hfilter1 :
      (Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => (p.parts.card : ℝ) ≤ thresh y n) =
        (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ kCut y n) :=
    Finset.filter_congr fun p _ => (Nat.le_floor_iff hth).symm
  have hfilter2 :
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, j ≤ kCut y n) =
        (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ I, j ∉ p.parts) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_Icc]
    constructor
    · intro h j hj hmem
      have hle := h j hmem
      omega
    · intro h j hmem
      have hj_le_n : j ≤ n := by
        have hsum : j ≤ p.parts.sum := Multiset.le_sum_of_mem hmem
        rwa [p.parts_sum] at hsum
      by_contra hgt
      exact h j ⟨by omega, hj_le_n⟩ hmem
  have hcard_eq :
      (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => (p.parts.card : ℝ) ≤ thresh y n)).card : ℝ) =
      (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => ∀ j ∈ I, j ∉ p.parts)).card : ℝ) := by
    rw [hfilter1, h_conj n (kCut y n), hfilter2]
  have hsTerm_eq : ∀ r : ℕ,
      sTerm y r n =
        (∑ S ∈ I.powersetCard r,
          (((Finset.univ : Finset (Nat.Partition n)).filter
            (fun p => ∀ j ∈ S, j ∈ p.parts)).card : ℝ)) / (partCard n : ℝ) := by
    intro r
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hge1 : ∀ j ∈ S, 1 ≤ j := fun j hj => by
      have hjI := (Finset.mem_powersetCard.mp hS).1 hj
      have := (Finset.mem_Icc.mp hjI).1
      omega
    rw [h_subset n S hge1]
    split_ifs <;> simp
  have hlo_raw := bonferroni_lower (Finset.univ : Finset (Nat.Partition n)) I
    (fun j p => j ∈ p.parts) m
  have hhi_raw := bonferroni_upper (Finset.univ : Finset (Nat.Partition n)) I
    (fun j p => j ∈ p.parts) m
  have hlo :
      ∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * sTerm y r n ≤ ratio y n := by
    simp only [ratio, hcard_eq]
    have hlhs :
        ∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * sTerm y r n =
          (∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r *
            (∑ S ∈ I.powersetCard r,
              (((Finset.univ : Finset (Nat.Partition n)).filter
                (fun p => ∀ j ∈ S, j ∈ p.parts)).card : ℝ))) / (partCard n : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsTerm_eq r, mul_div_assoc]
    rw [hlhs]
    exact div_le_div_of_nonneg_right hlo_raw (le_of_lt hpc_pos)
  have hhi :
      ratio y n ≤ ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * sTerm y r n := by
    simp only [ratio, hcard_eq]
    have hrhs :
        ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * sTerm y r n =
          (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r *
            (∑ S ∈ I.powersetCard r,
              (((Finset.univ : Finset (Nat.Partition n)).filter
                (fun p => ∀ j ∈ S, j ∈ p.parts)).card : ℝ))) / (partCard n : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsTerm_eq r, mul_div_assoc]
    rw [hrhs]
    exact div_le_div_of_nonneg_right hhi_raw (le_of_lt hpc_pos)
  exact ⟨hlo, hhi⟩

private lemma tendsto_exp_series_trunc (c : ℝ) :
    Filter.Tendsto
      (fun M : ℕ => ∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)))
      Filter.atTop (𝓝 (Real.exp (-c))) := by
  have hsum : HasSum (fun r : ℕ => (-c) ^ r / (r.factorial : ℝ)) (Real.exp (-c)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-c)
  refine hsum.tendsto_sum_nat.congr fun M => ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [neg_eq_neg_one_mul c, mul_pow, mul_div_assoc]

theorem erdos_lehner
    (h_subset : ∀ (n : ℕ) (S : Finset ℕ), (∀ j ∈ S, 1 ≤ j) →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ S, j ∈ p.parts)).card =
        if S.sum id ≤ n then partCard (n - S.sum id) else 0)
    (h_conj : ∀ (n k : ℕ),
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card ≤ k)).card =
        ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, j ≤ k)).card)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε)
    (y : ℝ) :
    Filter.Tendsto
      (fun n : ℕ =>
        (((Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => (p.parts.card : ℝ) ≤ OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) + y * OMA.S_mo_84271.scale n)).card : ℝ)
        / (partCard n : ℝ))
      Filter.atTop (𝓝 (Real.exp (-Real.exp (-y)))) := by
  change Filter.Tendsto (ratio y) Filter.atTop (𝓝 (Real.exp (-Real.exp (-y))))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := Real.exp (-y)
  set L := Real.exp (-c)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_exp_series_trunc c) (ε / 2) (by linarith)
  have hlo_A : |∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)) - L| <
      ε / 2 := by
    have := hm (2 * m) (by omega)
    rwa [Real.dist_eq] at this
  have hhi_A : |∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)) - L| <
      ε / 2 := by
    have := hm (2 * m + 1) (by omega)
    rwa [Real.dist_eq] at this
  have hlo_lim :
      Filter.Tendsto
        (fun n => ∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * sTerm y r n)
        Filter.atTop
        (𝓝 (∑ r ∈ Finset.range (2 * m), (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)))) :=
    tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul (tendsto_sTerm h_le h_tendsto y r)
  have hhi_lim :
      Filter.Tendsto
        (fun n => ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * sTerm y r n)
        Filter.atTop
        (𝓝 (∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * (c ^ r / (r.factorial : ℝ)))) :=
    tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul (tendsto_sTerm h_le h_tendsto y r)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlo_lim (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hhi_lim (ε / 2) (by linarith)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp (eventually_thresh_nonneg y)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have ⟨hbonf_lo, hbonf_hi⟩ := ratio_bonferroni_bounds h_subset h_conj y n m (hN₃ n hn3)
  have hd1 := hN₁ n hn1
  have hd2 := hN₂ n hn2
  rw [Real.dist_eq] at hd1 hd2 ⊢
  rw [abs_lt] at hlo_A hhi_A hd1 hd2 ⊢
  constructor <;> linarith

end Part3

namespace Part4

/-! ### Section 1: Elementary analytic and summation inequalities -/

private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have h1 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [← hsq, Real.log_pow]; norm_num
  have h2 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  linarith

private lemma neg_log_le_two_div_sqrt {u : ℝ} (hu : 0 < u) : -Real.log u ≤ 2 / Real.sqrt u := by
  have h1 : -Real.log u = Real.log u⁻¹ := by rw [Real.log_inv]
  have h2 : Real.log u⁻¹ ≤ 2 * Real.sqrt u⁻¹ := log_le_two_sqrt (inv_pos.mpr hu)
  rw [← h1, Real.sqrt_inv] at h2
  linarith [show 2 * (Real.sqrt u)⁻¹ = 2 / Real.sqrt u by ring]

private lemma abs_log_le_two_div_sqrt_add {u : ℝ} (hu : 0 < u) :
    |Real.log u| ≤ 2 / Real.sqrt u + u := by
  have hpos1 : 0 ≤ 2 / Real.sqrt u := by positivity
  by_cases h : u ≤ 1
  · have hlog : Real.log u ≤ 0 := Real.log_nonpos hu.le h
    rw [abs_of_nonpos hlog]
    linarith [neg_log_le_two_div_sqrt hu]
  · push Not at h
    have hlog : 0 ≤ Real.log u := Real.log_nonneg h.le
    rw [abs_of_nonneg hlog]
    linarith [Real.log_le_sub_one_of_pos hu]

private lemma abs_log_mul_exp_neg_le_of_le_one {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.log u| * Real.exp (-u) ≤ 2 / Real.sqrt u := by
  have hlog : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonpos hlog]
  calc (-Real.log u) * Real.exp (-u)
      ≤ (-Real.log u) * 1 := by gcongr; linarith
    _ = -Real.log u := mul_one _
    _ ≤ 2 / Real.sqrt u := neg_log_le_two_div_sqrt hu0

private lemma abs_log_mul_exp_neg_le_of_one_le {u : ℝ} (hu1 : 1 ≤ u) :
    |Real.log u| * Real.exp (-u) ≤ 2 * Real.exp (-u / 2) := by
  have hu0 : 0 < u := by linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
  have hexp : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  rw [abs_of_nonneg hlog0]
  calc Real.log u * Real.exp (-u)
      ≤ u * Real.exp (-u) := by gcongr
    _ ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) := by gcongr; linarith
    _ = 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
    _ = 2 * Real.exp (-u / 2) := by rw [← Real.exp_add]; ring_nf

private lemma poly_mul_exp_neg_le {v : ℝ} (hv : 0 < v) :
    |Real.log v| * (4 * Real.sqrt v + v ^ 2) * Real.exp (-v) ≤ 116 * Real.exp (-v / 2) := by
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hlog : |Real.log v| ≤ 2 / Real.sqrt v + v := abs_log_le_two_div_sqrt_add hv
  have h1 : (2 / Real.sqrt v + v) * (4 * Real.sqrt v + v ^ 2) =
      8 + 6 * v * Real.sqrt v + v ^ 3 := by
    have hne : Real.sqrt v ≠ 0 := hsqrt_pos.ne'
    have hdiv : v ^ 2 / Real.sqrt v = v * Real.sqrt v := by
      field_simp [hne]
      nlinarith [hsq]
    calc (2 / Real.sqrt v + v) * (4 * Real.sqrt v + v ^ 2)
        = 8 * (Real.sqrt v / Real.sqrt v) + 2 * (v ^ 2 / Real.sqrt v) +
          4 * v * Real.sqrt v + v ^ 3 := by ring
      _ = 8 * 1 + 2 * (v * Real.sqrt v) + 4 * v * Real.sqrt v + v ^ 3 := by
          rw [div_self hne, hdiv]
      _ = 8 + 6 * v * Real.sqrt v + v ^ 3 := by ring
  have hsqrt_le : Real.sqrt v ≤ 1 + v := by
    nlinarith [sq_nonneg (Real.sqrt v - 1), hsq]
  have h2 : 8 + 6 * v * Real.sqrt v + v ^ 3 ≤ 8 + 6 * v + 6 * v ^ 2 + v ^ 3 := by
    nlinarith
  have ht : 0 ≤ v / 2 := by positivity
  have hexp_sum := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp_sum
  norm_num at hexp_sum
  have h3 : 8 + 6 * v + 6 * v ^ 2 + v ^ 3 ≤ 116 * Real.exp (v / 2) := by
    have h0 : 0 ≤ (v / 2) ^ 2 := sq_nonneg _
    have h0' : 0 ≤ (v / 2) ^ 3 := by positivity
    nlinarith
  calc |Real.log v| * (4 * Real.sqrt v + v ^ 2) * Real.exp (-v)
      ≤ (2 / Real.sqrt v + v) * (4 * Real.sqrt v + v ^ 2) * Real.exp (-v) := by
        gcongr
    _ = (8 + 6 * v * Real.sqrt v + v ^ 3) * Real.exp (-v) := by rw [h1]
    _ ≤ (8 + 6 * v + 6 * v ^ 2 + v ^ 3) * Real.exp (-v) := by gcongr
    _ ≤ (116 * Real.exp (v / 2)) * Real.exp (-v) := by gcongr
    _ = 116 * (Real.exp (v / 2) * Real.exp (-v)) := by ring
    _ = 116 * Real.exp (-v / 2) := by rw [← Real.exp_add]; ring_nf

private lemma one_sub_exp_neg_ge {d : ℝ} (hd : 0 ≤ d) :
    d / (1 + d) ≤ 1 - Real.exp (-d) := by
  have h1 : 1 + d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  have h2 : Real.exp (-d) ≤ (1 + d)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : 1 - (1 + d)⁻¹ = d / (1 + d) := by
    field_simp [show (1 + d : ℝ) ≠ 0 by linarith]
    ring
  linarith

private lemma inv_one_sub_exp_neg_le {d : ℝ} (hd : 0 < d) :
    (1 - Real.exp (-d))⁻¹ ≤ 1 + 1 / d := by
  have h1 : d / (1 + d) ≤ 1 - Real.exp (-d) := one_sub_exp_neg_ge hd.le
  have hpos : 0 < d / (1 + d) := by positivity
  have h2 : (1 - Real.exp (-d))⁻¹ ≤ (d / (1 + d))⁻¹ := inv_anti₀ hpos h1
  have h3 : (d / (1 + d))⁻¹ = 1 + 1 / d := by
    field_simp [hd.ne', show (1 + d : ℝ) ≠ 0 by linarith]
    ring
  linarith

private lemma sum_inv_sqrt_le (m : ℕ) :
    ∑ a ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (a : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hm0_nn : (0 : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by linarith
      have hle : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have hs1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hs0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
        push_cast at hs1 ⊢
        nlinarith
      have hmul : (1 / Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤ 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm1_pos]
        linarith
      rw [← mul_le_mul_iff_left₀ hsum_pos]
      nlinarith
    linarith

private lemma sum_inv_sq_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  have aux : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hstep : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
            1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hsub : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
              1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            field_simp [hn_pos.ne', hn1_pos.ne']
            push_cast; ring
          rw [hsub]
          gcongr
          rw [sq]
          gcongr
          exact_mod_cast Nat.le_succ n
        linarith [ih hn1]
  rcases eq_or_ne m 0 with rfl | hm0
  · norm_num
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith [aux m hm1]

private lemma sum_geom_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ a ∈ Finset.Icc 1 N, r ^ a ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ a ∈ Finset.Icc 1 N, r ^ a = r - r ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hpow : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
  rw [le_div_iff₀ h1r, mul_comm]
  linarith

private lemma sum_abs_log_exp_le_of_le {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkT : (k : ℝ) ≤ T) :
    ∑ a ∈ Finset.Icc 1 n, |Real.log ((k : ℝ) * (a : ℝ) / T)| *
        Real.exp (-((k : ℝ) * (a : ℝ) / T)) ≤ 10 * T / (k : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ T)]
  have hA1 : ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ T),
      |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) ≤
      4 * T / (k : ℝ) := by
    have hsub : (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ T) ⊆
        Finset.Icc 1 (Nat.floor (T / (k : ℝ))) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      refine ⟨ha.1.1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hk_pos]
      linarith [ha.2]
    calc ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ T),
          |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T))
        ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ T),
          (2 * Real.sqrt (T / (k : ℝ))) * (1 / Real.sqrt (a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
          have hu0 : 0 < (k : ℝ) * (a : ℝ) / T := by positivity
          have hu1 : (k : ℝ) * (a : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr ha.2
          have hb := abs_log_mul_exp_neg_le_of_le_one hu0 hu1
          have heq : 2 / Real.sqrt ((k : ℝ) * (a : ℝ) / T) =
              (2 * Real.sqrt (T / (k : ℝ))) * (1 / Real.sqrt (a : ℝ)) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hk_pos.le, Real.sqrt_div hT_pos.le]
            have : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
            have : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
            have : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
            field_simp
          linarith
      _ ≤ ∑ a ∈ Finset.Icc 1 (Nat.floor (T / (k : ℝ))),
          (2 * Real.sqrt (T / (k : ℝ))) * (1 / Real.sqrt (a : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (2 * Real.sqrt (T / (k : ℝ))) *
          ∑ a ∈ Finset.Icc 1 (Nat.floor (T / (k : ℝ))), 1 / Real.sqrt (a : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * Real.sqrt (T / (k : ℝ))) * (2 * Real.sqrt ((Nat.floor (T / (k : ℝ)) : ℕ) : ℝ)) := by
          gcongr; exact sum_inv_sqrt_le _
      _ ≤ (2 * Real.sqrt (T / (k : ℝ))) * (2 * Real.sqrt (T / (k : ℝ))) := by
          gcongr
          exact Nat.floor_le (by positivity)
      _ = 4 * (Real.sqrt (T / (k : ℝ)) ^ 2) := by ring
      _ = 4 * (T / (k : ℝ)) := by rw [Real.sq_sqrt (by positivity)]
      _ = 4 * T / (k : ℝ) := by ring
  have hA2 : ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => ¬(k : ℝ) * (a : ℝ) ≤ T),
      |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) ≤
      6 * T / (k : ℝ) := by
    set r : ℝ := Real.exp (-(k : ℝ) / (2 * T))
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hd_pos : 0 < (k : ℝ) / (2 * T) := by positivity
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
      linarith [show -(k : ℝ) / (2 * T) = -((k : ℝ) / (2 * T)) by ring])
    have hinv : (1 - r)⁻¹ ≤ 3 * T / (k : ℝ) := by
      have h1 := inv_one_sub_exp_neg_le hd_pos
      have h1' : (1 - r)⁻¹ ≤ 1 + 1 / ((k : ℝ) / (2 * T)) := by
        simpa [r, neg_div] using h1
      have h2 : 1 / ((k : ℝ) / (2 * T)) = 2 * (T / (k : ℝ)) := by field_simp
      have h3 : (1 : ℝ) ≤ T / (k : ℝ) := (one_le_div hk_pos).mpr hkT
      linarith [show 3 * T / (k : ℝ) = 3 * (T / (k : ℝ)) by ring]
    calc ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => ¬(k : ℝ) * (a : ℝ) ≤ T),
          |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T))
        ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => ¬(k : ℝ) * (a : ℝ) ≤ T), 2 * r ^ a := by
          refine Finset.sum_le_sum fun a ha => ?_
          simp only [Finset.mem_filter, not_le] at ha
          have hu1 : 1 ≤ (k : ℝ) * (a : ℝ) / T := (one_le_div hT_pos).mpr ha.2.le
          have hb := abs_log_mul_exp_neg_le_of_one_le hu1
          have hpow : r ^ a = Real.exp (-((k : ℝ) * (a : ℝ) / T) / 2) := by
            simp only [r, ← Real.exp_nat_mul]
            congr 1; ring
          linarith
      _ ≤ ∑ a ∈ Finset.Icc 1 n, 2 * r ^ a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * ∑ a ∈ Finset.Icc 1 n, r ^ a := by rw [← Finset.mul_sum]
      _ ≤ 2 * (r / (1 - r)) := by gcongr; exact sum_geom_Icc_le hr0 hr1 n
      _ ≤ 2 * (1 / (1 - r)) := by gcongr
      _ = 2 * (1 - r)⁻¹ := by ring
      _ ≤ 2 * (3 * T / (k : ℝ)) := by gcongr
      _ = 6 * T / (k : ℝ) := by ring
  linarith [show 4 * T / (k : ℝ) + 6 * T / (k : ℝ) = 10 * T / (k : ℝ) by ring]

private lemma sum_abs_log_exp_le_of_gt {T : ℝ} (hT : 1 ≤ T) {k n : ℕ} (hkT : T < (k : ℝ)) :
    ∑ a ∈ Finset.Icc 1 n, |Real.log ((k : ℝ) * (a : ℝ) / T)| *
        Real.exp (-((k : ℝ) * (a : ℝ) / T)) ≤ 6 * Real.exp (-(k : ℝ) / (2 * T)) := by
  have hT_pos : 0 < T := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set r : ℝ := Real.exp (-(k : ℝ) / (2 * T))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hd_pos : 0 < (k : ℝ) / (2 * T) := by positivity
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    linarith [show -(k : ℝ) / (2 * T) = -((k : ℝ) / (2 * T)) by ring])
  have hinv : (1 - r)⁻¹ ≤ 3 := by
    have h1 := inv_one_sub_exp_neg_le hd_pos
    have h1' : (1 - r)⁻¹ ≤ 1 + 1 / ((k : ℝ) / (2 * T)) := by
      simpa [r, neg_div] using h1
    have h2 : 1 / ((k : ℝ) / (2 * T)) = 2 * T / (k : ℝ) := by field_simp
    have h3 : 2 * T / (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hk_pos]; linarith
    linarith
  calc ∑ a ∈ Finset.Icc 1 n, |Real.log ((k : ℝ) * (a : ℝ) / T)| *
          Real.exp (-((k : ℝ) * (a : ℝ) / T))
      ≤ ∑ a ∈ Finset.Icc 1 n, 2 * r ^ a := by
        refine Finset.sum_le_sum fun a ha => ?_
        simp only [Finset.mem_Icc] at ha
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
        have hu1 : 1 ≤ (k : ℝ) * (a : ℝ) / T := by
          rw [one_le_div hT_pos]
          nlinarith
        have hb := abs_log_mul_exp_neg_le_of_one_le hu1
        have hpow : r ^ a = Real.exp (-((k : ℝ) * (a : ℝ) / T) / 2) := by
          simp only [r, ← Real.exp_nat_mul]
          congr 1; ring
        linarith
    _ = 2 * ∑ a ∈ Finset.Icc 1 n, r ^ a := by rw [← Finset.mul_sum]
    _ ≤ 2 * (r / (1 - r)) := by gcongr; exact sum_geom_Icc_le hr0 hr1 n
    _ = 2 * r * (1 - r)⁻¹ := by ring
    _ ≤ 2 * r * 3 := by gcongr
    _ = 6 * r := by ring

private lemma sum_abs_log_exp_tail_le {T : ℝ} (hT : 1 ≤ T) (hH : 1 ≤ Real.log T)
    {k n : ℕ} (hk1 : 1 ≤ k) (hkT : (k : ℝ) ≤ T) :
    ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * Real.log T < (k : ℝ) * (a : ℝ)),
      |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) ≤
      10 / (k : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set r : ℝ := Real.exp (-(k : ℝ) / (4 * T))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hd_pos : 0 < (k : ℝ) / (4 * T) := by positivity
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    linarith [show -(k : ℝ) / (4 * T) = -((k : ℝ) / (4 * T)) by ring])
  have hinv : (1 - r)⁻¹ ≤ 5 * T / (k : ℝ) := by
    have h1 := inv_one_sub_exp_neg_le hd_pos
    have h1' : (1 - r)⁻¹ ≤ 1 + 1 / ((k : ℝ) / (4 * T)) := by
      simpa [r, neg_div] using h1
    have h2 : 1 / ((k : ℝ) / (4 * T)) = 4 * (T / (k : ℝ)) := by field_simp
    have h3 : (1 : ℝ) ≤ T / (k : ℝ) := (one_le_div hk_pos).mpr hkT
    linarith [show 5 * T / (k : ℝ) = 5 * (T / (k : ℝ)) by ring]
  calc ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * Real.log T < (k : ℝ) * (a : ℝ)),
        |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T))
      ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * Real.log T < (k : ℝ) * (a : ℝ)),
        (2 * T⁻¹) * r ^ a := by
        refine Finset.sum_le_sum fun a ha => ?_
        simp only [Finset.mem_filter] at ha
        have hka : 4 * T * Real.log T < (k : ℝ) * (a : ℝ) := ha.2
        have hu4 : 4 * Real.log T < (k : ℝ) * (a : ℝ) / T := by
          rw [lt_div_iff₀ hT_pos]; linarith
        have hu1 : 1 ≤ (k : ℝ) * (a : ℝ) / T := by linarith
        have hb := abs_log_mul_exp_neg_le_of_one_le hu1
        have hsplit : Real.exp (-((k : ℝ) * (a : ℝ) / T) / 2) =
            Real.exp (-((k : ℝ) * (a : ℝ) / T) / 4) * r ^ a := by
          simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        have hexp_le : Real.exp (-((k : ℝ) * (a : ℝ) / T) / 4) ≤ T⁻¹ := by
          calc Real.exp (-((k : ℝ) * (a : ℝ) / T) / 4)
              ≤ Real.exp (-Real.log T) := by gcongr; linarith
            _ = (Real.exp (Real.log T))⁻¹ := Real.exp_neg _
            _ = T⁻¹ := by rw [Real.exp_log hT_pos]
        calc |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T))
            ≤ 2 * Real.exp (-((k : ℝ) * (a : ℝ) / T) / 2) := hb
          _ = 2 * Real.exp (-((k : ℝ) * (a : ℝ) / T) / 4) * r ^ a := by rw [hsplit]; ring
          _ ≤ 2 * T⁻¹ * r ^ a := by gcongr
    _ ≤ ∑ a ∈ Finset.Icc 1 n, (2 * T⁻¹) * r ^ a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (2 * T⁻¹) * ∑ a ∈ Finset.Icc 1 n, r ^ a := by rw [← Finset.mul_sum]
    _ ≤ (2 * T⁻¹) * (r / (1 - r)) := by gcongr; exact sum_geom_Icc_le hr0 hr1 n
    _ ≤ (2 * T⁻¹) * (1 / (1 - r)) := by gcongr
    _ = 2 * T⁻¹ * (1 - r)⁻¹ := by ring
    _ ≤ 2 * T⁻¹ * (5 * T / (k : ℝ)) := by gcongr
    _ = 10 / (k : ℝ) := by field_simp [hT_pos.ne', hk_pos.ne']; ring

private lemma sum_double_diag_le {T : ℝ} (hT : 1 ≤ T) {k n : ℕ}
    (hk1 : 1 ≤ k) (hkT : (k : ℝ) ≤ T) :
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
      |Real.log ((k : ℝ) * (a : ℝ) / T)| * |Real.log ((k : ℝ) * (b : ℝ) / T)| *
        Real.exp (-((k : ℝ) * ((max a b : ℕ) : ℝ) / T)) ≤
      696 * (T / (k : ℝ)) ^ 2 := by
  have hT_pos : 0 < T := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set g : ℕ → ℕ → ℝ := fun a b =>
    |Real.log ((k : ℝ) * (a : ℝ) / T)| * |Real.log ((k : ℝ) * (b : ℝ) / T)| *
      Real.exp (-((k : ℝ) * ((max a b : ℕ) : ℝ) / T))
  have hg_nn : ∀ a b, 0 ≤ g a b := fun a b => by positivity
  have hg_symm : ∀ a b, g a b = g b a := fun a b => by
    simp only [g, max_comm]; ring
  have hsplit : ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, g a b ≤
      2 * ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 b, g a b := by
    have h1 : ∀ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, g a b ≤
        (∑ b ∈ (Finset.Icc 1 n).filter (fun b => a ≤ b), g a b) +
        (∑ b ∈ (Finset.Icc 1 n).filter (fun b => b ≤ a), g a b) := by
      intro a _
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun b => a ≤ b)]
      refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hg_nn _ _)
      intro b hb
      simp only [Finset.mem_filter, not_le] at hb ⊢
      exact ⟨hb.1, hb.2.le⟩
    have h2 : ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, g a b ≤
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ (Finset.Icc 1 n).filter (fun b => a ≤ b), g a b) +
        (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ (Finset.Icc 1 n).filter (fun b => b ≤ a), g a b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum h1
    have hpart1 : ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ (Finset.Icc 1 n).filter (fun b => a ≤ b), g a b =
        ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 b, g a b := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      omega
    have hpart2 : ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ (Finset.Icc 1 n).filter (fun b => b ≤ a), g a b =
        ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 b, g a b := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hset : (Finset.Icc 1 n).filter (fun b => b ≤ a) = Finset.Icc 1 a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢; omega
      rw [hset]
      refine Finset.sum_congr rfl fun b _ => hg_symm a b
    linarith
  have hinner : ∀ b ∈ Finset.Icc 1 n,
      ∑ a ∈ Finset.Icc 1 b, g a b ≤
      (T / (k : ℝ)) * (116 * (Real.exp (-(k : ℝ) / (2 * T))) ^ b) := by
    intro b hb
    simp only [Finset.mem_Icc] at hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    set v : ℝ := (k : ℝ) * (b : ℝ) / T
    have hv : 0 < v := by positivity
    have hsum_a : ∑ a ∈ Finset.Icc 1 b, |Real.log ((k : ℝ) * (a : ℝ) / T)| ≤
        (T / (k : ℝ)) * (4 * Real.sqrt v + v ^ 2) := by
      calc ∑ a ∈ Finset.Icc 1 b, |Real.log ((k : ℝ) * (a : ℝ) / T)|
          ≤ ∑ a ∈ Finset.Icc 1 b,
            ((2 * Real.sqrt (T / (k : ℝ))) * (1 / Real.sqrt (a : ℝ)) +
              ((k : ℝ) / T) * (a : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            simp only [Finset.mem_Icc] at ha
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
            have hu : 0 < (k : ℝ) * (a : ℝ) / T := by positivity
            have hbound := abs_log_le_two_div_sqrt_add hu
            have heq1 : 2 / Real.sqrt ((k : ℝ) * (a : ℝ) / T) =
                (2 * Real.sqrt (T / (k : ℝ))) * (1 / Real.sqrt (a : ℝ)) := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_mul hk_pos.le, Real.sqrt_div hT_pos.le]
              have : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
              have : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
              have : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
              field_simp
            have heq2 : (k : ℝ) * (a : ℝ) / T = ((k : ℝ) / T) * (a : ℝ) := by ring
            linarith
        _ = (2 * Real.sqrt (T / (k : ℝ))) * (∑ a ∈ Finset.Icc 1 b, 1 / Real.sqrt (a : ℝ)) +
            ((k : ℝ) / T) * (∑ a ∈ Finset.Icc 1 b, (a : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (2 * Real.sqrt (T / (k : ℝ))) * (2 * Real.sqrt (b : ℝ)) +
            ((k : ℝ) / T) * ((b : ℝ) ^ 2) := by
            gcongr
            · exact sum_inv_sqrt_le b
            · calc ∑ a ∈ Finset.Icc 1 b, (a : ℝ)
                  ≤ ∑ _a ∈ Finset.Icc 1 b, (b : ℝ) := by
                    refine Finset.sum_le_sum fun a ha => ?_
                    exact_mod_cast (Finset.mem_Icc.mp ha).2
                _ = ((Finset.Icc 1 b).card : ℝ) * (b : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ = (b : ℝ) ^ 2 := by
                    rw [Nat.card_Icc]; simp [sq]
        _ = (T / (k : ℝ)) * (4 * Real.sqrt v + v ^ 2) := by
            have hsqrt_v : (T / (k : ℝ)) * Real.sqrt v =
                Real.sqrt (T / (k : ℝ)) * Real.sqrt (b : ℝ) := by
              simp only [v]
              rw [show (k : ℝ) * (b : ℝ) / T = ((k : ℝ) / T) * (b : ℝ) by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_div hk_pos.le, Real.sqrt_div hT_pos.le]
              have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT_pos.le
              have hsqk : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
              have : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
              have : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
              field_simp
              nlinarith [hsqT, hsqk]
            have hv2 : (T / (k : ℝ)) * v ^ 2 = ((k : ℝ) / T) * (b : ℝ) ^ 2 := by
              simp only [v]; field_simp [hT_pos.ne', hk_pos.ne']
            linarith
    have hfactor : ∑ a ∈ Finset.Icc 1 b, g a b =
        (∑ a ∈ Finset.Icc 1 b, |Real.log ((k : ℝ) * (a : ℝ) / T)|) *
          (|Real.log v| * Real.exp (-v)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hab : max a b = b := max_eq_right (Finset.mem_Icc.mp ha).2
      simp only [g, hab, v]
      ring
    rw [hfactor]
    have hpoly := poly_mul_exp_neg_le hv
    have hpow : (Real.exp (-(k : ℝ) / (2 * T))) ^ b = Real.exp (-v / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1; simp only [v]; ring
    rw [hpow]
    calc (∑ a ∈ Finset.Icc 1 b, |Real.log ((k : ℝ) * (a : ℝ) / T)|) * (|Real.log v| * Real.exp (-v))
        ≤ ((T / (k : ℝ)) * (4 * Real.sqrt v + v ^ 2)) * (|Real.log v| * Real.exp (-v)) := by
          gcongr
      _ = (T / (k : ℝ)) * (|Real.log v| * (4 * Real.sqrt v + v ^ 2) * Real.exp (-v)) := by ring
      _ ≤ (T / (k : ℝ)) * (116 * Real.exp (-v / 2)) := by gcongr
  set r : ℝ := Real.exp (-(k : ℝ) / (2 * T))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hd_pos : 0 < (k : ℝ) / (2 * T) := by positivity
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    linarith [show -(k : ℝ) / (2 * T) = -((k : ℝ) / (2 * T)) by ring])
  have hinv : (1 - r)⁻¹ ≤ 3 * T / (k : ℝ) := by
    have h1 := inv_one_sub_exp_neg_le hd_pos
    have h1' : (1 - r)⁻¹ ≤ 1 + 1 / ((k : ℝ) / (2 * T)) := by
      simpa [r, neg_div] using h1
    have h2 : 1 / ((k : ℝ) / (2 * T)) = 2 * (T / (k : ℝ)) := by field_simp
    have h3 : (1 : ℝ) ≤ T / (k : ℝ) := (one_le_div hk_pos).mpr hkT
    linarith [show 3 * T / (k : ℝ) = 3 * (T / (k : ℝ)) by ring]
  calc ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, g a b
      ≤ 2 * ∑ b ∈ Finset.Icc 1 n, ∑ a ∈ Finset.Icc 1 b, g a b := hsplit
    _ ≤ 2 * ∑ b ∈ Finset.Icc 1 n, (T / (k : ℝ)) * (116 * r ^ b) := by
        gcongr with b hb; exact hinner b hb
    _ = 232 * (T / (k : ℝ)) * ∑ b ∈ Finset.Icc 1 n, r ^ b := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 232 * (T / (k : ℝ)) * (r / (1 - r)) := by
        gcongr; exact sum_geom_Icc_le hr0 hr1 n
    _ ≤ 232 * (T / (k : ℝ)) * (1 / (1 - r)) := by gcongr
    _ = 232 * (T / (k : ℝ)) * (1 - r)⁻¹ := by ring
    _ ≤ 232 * (T / (k : ℝ)) * (3 * T / (k : ℝ)) := by gcongr
    _ = 696 * (T / (k : ℝ)) ^ 2 := by ring

/-! ### Section 2: Harmonic summation by parts and Euler-Mascheroni series -/

private lemma harmonic_cast_nonneg (m : ℕ) : 0 ≤ (harmonic m : ℝ) := by
  rw [harmonic]; push_cast; positivity

private lemma harmonic_cast_le (m : ℕ) : (harmonic m : ℝ) ≤ (m : ℝ) := by
  rw [harmonic]
  push_cast
  calc ∑ i ∈ Finset.range m, ((i : ℝ) + 1)⁻¹
      ≤ ∑ _i ∈ Finset.range m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity])
    _ = (m : ℝ) := by simp

private lemma summable_harmonic_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => (harmonic m : ℝ) * r ^ m) := by
  have hsum : Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    simpa [pow_one] using h
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (harmonic_cast_nonneg m) (pow_nonneg hr0 m))
    (fun m => ?_) hsum
  gcongr
  exact harmonic_cast_le m

private lemma tsum_harmonic_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' m : ℕ, (harmonic (m + 1) : ℝ) * r ^ (m + 1) = -Real.log (1 - r) / (1 - r) := by
  have hs0 : Summable (fun m : ℕ => (harmonic m : ℝ) * r ^ m) :=
    summable_harmonic_mul_pow hr0 hr1
  have hs1 : Summable (fun m : ℕ => (harmonic (m + 1) : ℝ) * r ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hsr : Summable (fun m : ℕ => r * ((harmonic m : ℝ) * r ^ m)) :=
    hs0.mul_left r
  have htsum_eq : ∑' m : ℕ, (harmonic m : ℝ) * r ^ m =
      ∑' m : ℕ, (harmonic (m + 1) : ℝ) * r ^ (m + 1) := by
    rw [hs0.tsum_eq_zero_add]
    simp [harmonic_zero]
  have hdiff : ∀ m : ℕ, (harmonic (m + 1) : ℝ) * r ^ (m + 1) -
      r * ((harmonic m : ℝ) * r ^ m) = r ^ (m + 1) / ((m : ℝ) + 1) := by
    intro m
    rw [harmonic_succ]
    push_cast
    ring
  have hlog : ∑' m : ℕ, r ^ (m + 1) / ((m : ℝ) + 1) = -Real.log (1 - r) := by
    have habs : |r| < 1 := by rwa [abs_of_nonneg hr0]
    exact (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq
  have hsub := hs1.tsum_sub hsr
  simp_rw [hdiff] at hsub
  rw [hlog, tsum_mul_left, htsum_eq] at hsub
  have h1r : (1 - r : ℝ) ≠ 0 := by linarith
  have hmul : (1 - r) * (∑' m : ℕ, (harmonic (m + 1) : ℝ) * r ^ (m + 1)) =
      -Real.log (1 - r) := by linarith
  exact (eq_div_iff h1r).mpr (by linarith)

private lemma abs_log_sub_harmonic_sub_gamma_le (m : ℕ) :
    |Real.log ((m + 1 : ℕ) : ℝ) - ((harmonic (m + 1) : ℝ) - Real.eulerMascheroniConstant)| ≤
      1 / ((m + 1 : ℕ) : ℝ) := by
  have hlt1 : Real.eulerMascheroniSeq (m + 1) < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (m + 1)
  have hlt2 : Real.eulerMascheroniConstant < Real.eulerMascheroniSeq' (m + 1) :=
    Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' (m + 1)
  simp only [Real.eulerMascheroniSeq, Real.eulerMascheroniSeq', Nat.add_eq_zero_iff,
    one_ne_zero, and_false, ↓reduceIte] at hlt1 hlt2
  have hlog_le : Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m + 1 : ℕ) : ℝ) ≤
      1 / ((m + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hm_pos.ne']
    have hdiv : (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) =
        1 + 1 / ((m + 1 : ℕ) : ℝ) := by
      field_simp [hm_pos.ne']
    rw [hdiv]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((m + 1 : ℕ) : ℝ) by positivity)]
  rw [abs_le]
  constructor <;> linarith

private def idealTerm (d : ℝ) : ℝ :=
  ∑' m : ℕ, Real.log (d * ((m + 1 : ℕ) : ℝ)) * (Real.exp (-d)) ^ (m + 1)

private lemma summable_abs_idealTerm {d : ℝ} (hd : 0 < d) :
    Summable (fun m : ℕ => |Real.log (d * ((m + 1 : ℕ) : ℝ))| * (Real.exp (-d)) ^ (m + 1)) := by
  set r : ℝ := Real.exp (-d)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum_geom : Summable (fun m : ℕ => (2 / Real.sqrt d) * r ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (2 / Real.sqrt d) |>.congr
      fun m => by ring
  have hsum_lin : Summable (fun m : ℕ => d * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    have h2 : Summable (fun m : ℕ => (m : ℝ) * r ^ m) := by simpa [pow_one] using h1
    exact ((summable_nat_add_iff 1).mpr h2).mul_left d
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hsum_geom.add hsum_lin)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hu_pos : 0 < d * ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 := abs_log_le_two_div_sqrt_add hu_pos
  have h2 : 2 / Real.sqrt (d * ((m + 1 : ℕ) : ℝ)) ≤ 2 / Real.sqrt d := by
    gcongr
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  calc |Real.log (d * ((m + 1 : ℕ) : ℝ))| * r ^ (m + 1)
      ≤ (2 / Real.sqrt d + d * ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := by
        gcongr; linarith
    _ = (2 / Real.sqrt d) * r ^ (m + 1) + d * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) := by ring

private lemma summable_idealTerm {d : ℝ} (hd : 0 < d) :
    Summable (fun m : ℕ => Real.log (d * ((m + 1 : ℕ) : ℝ)) * (Real.exp (-d)) ^ (m + 1)) := by
  refine Summable.of_abs ?_
  refine (summable_abs_idealTerm hd).congr fun m => ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]

private lemma abs_idealTerm_add_gamma_div_le {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    |idealTerm d + Real.eulerMascheroniConstant / d| ≤ 4 - 2 * Real.log d := by
  set r : ℝ := Real.exp (-d)
  set γ : ℝ := Real.eulerMascheroniConstant
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  have hs_geom : Summable (fun m : ℕ => r ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r).congr fun m => by ring
  have htsum_geom : ∑' m : ℕ, r ^ (m + 1) = r / (1 - r) := by
    have h1 : (fun m : ℕ => r ^ (m + 1)) = fun m : ℕ => r * r ^ m := by
      ext m; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hs_harm : Summable (fun m : ℕ => (harmonic (m + 1) : ℝ) * r ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_harmonic_mul_pow hr0 hr1)
  have htsum_harm : ∑' m : ℕ, (harmonic (m + 1) : ℝ) * r ^ (m + 1) =
      -Real.log (1 - r) / (1 - r) := tsum_harmonic_mul_pow hr0 hr1
  have hs_err_bound : Summable (fun m : ℕ => r ^ (m + 1) / ((m : ℝ) + 1)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr0])).summable
  have htsum_err_bound : ∑' m : ℕ, r ^ (m + 1) / ((m : ℝ) + 1) = -Real.log (1 - r) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr0])).tsum_eq
  set e : ℕ → ℝ := fun m =>
    (Real.log ((m + 1 : ℕ) : ℝ) - ((harmonic (m + 1) : ℝ) - γ)) * r ^ (m + 1)
  have he_abs : ∀ m : ℕ, |e m| ≤ r ^ (m + 1) / ((m : ℝ) + 1) := by
    intro m
    simp only [e, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    have hb := abs_log_sub_harmonic_sub_gamma_le m
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    calc |Real.log ((m + 1 : ℕ) : ℝ) - ((harmonic (m + 1) : ℝ) - γ)| * r ^ (m + 1)
        ≤ (1 / ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1) := by gcongr
      _ = r ^ (m + 1) / ((m : ℝ) + 1) := by rw [hcast]; ring
  have hs_e_abs : Summable (fun m : ℕ => |e m|) :=
    Summable.of_nonneg_of_le (fun m => abs_nonneg _) he_abs hs_err_bound
  have hs_e : Summable e := hs_e_abs.of_abs
  have hdecomp : idealTerm d =
      Real.log d * (r / (1 - r)) + (-Real.log (1 - r) / (1 - r)) - γ * (r / (1 - r)) +
        ∑' m : ℕ, e m := by
    have hfun : (fun m : ℕ => Real.log (d * ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1)) =
        fun m : ℕ => (Real.log d * r ^ (m + 1) + (harmonic (m + 1) : ℝ) * r ^ (m + 1) -
          γ * r ^ (m + 1)) + e m := by
      ext m
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [Real.log_mul hd0.ne' hm_pos.ne']
      simp only [e]; ring
    have hsA : Summable (fun m : ℕ => Real.log d * r ^ (m + 1)) := hs_geom.mul_left _
    have hsB : Summable (fun m : ℕ => γ * r ^ (m + 1)) := hs_geom.mul_left _
    rw [idealTerm, hfun, (hsA.add hs_harm |>.sub hsB).tsum_add hs_e,
      (hsA.add hs_harm).tsum_sub hsB, hsA.tsum_add hs_harm,
      tsum_mul_left, tsum_mul_left, htsum_geom, htsum_harm]
  have hE1 : |∑' m : ℕ, e m| ≤ -Real.log (1 - r) := by
    have hs_e_norm : Summable (fun m : ℕ => ‖e m‖) :=
      hs_e_abs.congr fun m => (Real.norm_eq_abs (e m)).symm
    calc |∑' m : ℕ, e m|
        ≤ ∑' m : ℕ, |e m| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_e_norm
      _ ≤ ∑' m : ℕ, r ^ (m + 1) / ((m : ℝ) + 1) :=
          Summable.tsum_le_tsum he_abs hs_e_abs hs_err_bound
      _ = -Real.log (1 - r) := htsum_err_bound
  have h1r_le : 1 - r ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have h1r_ge : d / (1 + d) ≤ 1 - r := one_sub_exp_neg_ge hd0.le
  have h1r_ge_half : d / 2 ≤ 1 - r := by
    have : d / 2 ≤ d / (1 + d) := by gcongr; linarith
    linarith
  have hlogd_nonpos : Real.log d ≤ 0 := Real.log_nonpos hd0.le hd1
  have hterm2_nn : 0 ≤ Real.log (d / (1 - r)) / (1 - r) := by
    apply div_nonneg
    · exact Real.log_nonneg ((one_le_div h1r_pos).mpr h1r_le)
    · exact h1r_pos.le
  have hterm2_le : Real.log (d / (1 - r)) / (1 - r) ≤ 2 := by
    have hquot : d / (1 - r) ≤ 1 + d := by
      rw [div_le_iff₀ h1r_pos]
      have := (div_le_iff₀ (show (0 : ℝ) < 1 + d by linarith)).mp h1r_ge
      linarith
    have hlog_le : Real.log (d / (1 - r)) ≤ d := by
      calc Real.log (d / (1 - r))
          ≤ Real.log (1 + d) := Real.log_le_log (by positivity) hquot
        _ ≤ (1 + d) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ = d := by ring
    calc Real.log (d / (1 - r)) / (1 - r)
        ≤ d / (d / 2) := by gcongr
      _ = 2 := by field_simp [hd0.ne']
  have hgamma_pos : 0 < γ := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hgamma_lt : γ < 1 := by linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hterm3_nn : 0 ≤ 1 / d - r / (1 - r) := by
    have hinv_le : (1 - r)⁻¹ ≤ 1 / d + 1 := by
      have := inv_one_sub_exp_neg_le hd0
      linarith
    have hr_eq : r / (1 - r) = (1 - r)⁻¹ - 1 := by
      field_simp [h1r_pos.ne']; ring
    linarith
  have hterm3_le : 1 / d - r / (1 - r) ≤ 1 := by
    have hinv_ge : 1 / d ≤ (1 - r)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ h1r_pos h1r_le
    have hr_eq : r / (1 - r) = (1 - r)⁻¹ - 1 := by
      field_simp [h1r_pos.ne']; ring
    linarith
  have hterm4 : -Real.log (1 - r) ≤ -Real.log d + 1 := by
    have h1 : Real.log (d / 2) ≤ Real.log (1 - r) :=
      Real.log_le_log (by positivity) h1r_ge_half
    have h2 : Real.log (d / 2) = Real.log d - Real.log 2 :=
      Real.log_div hd0.ne' two_ne_zero
    have h3 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hid : idealTerm d + γ / d =
      (-Real.log d) + Real.log (d / (1 - r)) / (1 - r) +
        γ * (1 / d - r / (1 - r)) + ∑' m : ℕ, e m := by
    rw [hdecomp, Real.log_div hd0.ne' h1r_pos.ne']
    field_simp [h1r_pos.ne', hd0.ne']
    ring
  rw [hid]
  calc |(-Real.log d) + Real.log (d / (1 - r)) / (1 - r) +
          γ * (1 / d - r / (1 - r)) + ∑' m : ℕ, e m|
      ≤ |(-Real.log d) + Real.log (d / (1 - r)) / (1 - r) +
          γ * (1 / d - r / (1 - r))| + |∑' m : ℕ, e m| := abs_add_le _ _
    _ ≤ (|-Real.log d| + |Real.log (d / (1 - r)) / (1 - r)| +
          |γ * (1 / d - r / (1 - r))|) + |∑' m : ℕ, e m| := by
        have := abs_add_le ((-Real.log d) + Real.log (d / (1 - r)) / (1 - r))
          (γ * (1 / d - r / (1 - r)))
        have := abs_add_le (-Real.log d) (Real.log (d / (1 - r)) / (1 - r))
        linarith
    _ ≤ (-Real.log d) + 2 + 1 + (-Real.log d + 1) := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg hterm2_nn,
          abs_of_nonneg (mul_nonneg hgamma_pos.le hterm3_nn)]
        have : γ * (1 / d - r / (1 - r)) ≤ 1 := by nlinarith
        linarith
    _ = 4 - 2 * Real.log d := by ring

/-! ### Section 3: Asymptotics of `scale n` and `log (scale n)` -/

private lemma scale_nonneg (n : ℕ) : 0 ≤ OMA.S_mo_84271.scale n := by
  unfold OMA.S_mo_84271.scale
  positivity

private lemma scale_le_sqrt (n : ℕ) : OMA.S_mo_84271.scale n ≤ Real.sqrt (n : ℝ) := by
  unfold OMA.S_mo_84271.scale
  rw [div_le_iff₀ Real.pi_pos]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h6 : Real.sqrt (6 * (n : ℝ)) = Real.sqrt 6 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have hsqrt6 : Real.sqrt 6 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [h6]
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

private lemma scale_le_nat (n : ℕ) : OMA.S_mo_84271.scale n ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [OMA.S_mo_84271.scale]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    calc OMA.S_mo_84271.scale n
        ≤ Real.sqrt (n : ℝ) := scale_le_sqrt n
      _ ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith

private lemma tendsto_scale : Tendsto OMA.S_mo_84271.scale atTop atTop := by
  unfold OMA.S_mo_84271.scale
  have h1 : Tendsto (fun n : ℕ => (6 : ℝ) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (6 * (n : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop] at h1 ⊢
    intro b
    obtain ⟨N, hN⟩ := h1 (max b 0 ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    have hb := hN n hn
    calc b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt (6 * (n : ℝ)) := Real.sqrt_le_sqrt hb
  exact Tendsto.atTop_div_const Real.pi_pos h2

private lemma tendsto_log_scale :
    Tendsto (fun n : ℕ => Real.log (OMA.S_mo_84271.scale n)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_scale

private lemma tendsto_sq_log_scale :
    Tendsto (fun n : ℕ => (Real.log (OMA.S_mo_84271.scale n)) ^ 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp tendsto_log_scale (max b 1)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : max b 1 ≤ Real.log (OMA.S_mo_84271.scale n) := hN n hn
  have hge1 : 1 ≤ Real.log (OMA.S_mo_84271.scale n) := (le_max_right b 1).trans h1
  have hgeb : b ≤ Real.log (OMA.S_mo_84271.scale n) := (le_max_left b 1).trans h1
  nlinarith

private lemma tendsto_log_div_self :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  have h_inv_sqrt : Tendsto (fun x : ℝ => 2 / Real.sqrt x) atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact tendsto_const_nhds.div_atTop hsqrt
  refine squeeze_zero' ?_ ?_ h_inv_sqrt
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
    calc Real.log x / x
        ≤ (2 * Real.sqrt x) / x := by gcongr; exact log_le_two_sqrt hx_pos
      _ = 2 / Real.sqrt x := by
          have : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          field_simp
          linarith [hsq]

private lemma eventually_scale_div_log_ge_one :
    ∀ᶠ n : ℕ in atTop, 1 ≤ OMA.S_mo_84271.scale n / Real.log (OMA.S_mo_84271.scale n) := by
  have h1 : ∀ᶠ n : ℕ in atTop, 16 ≤ OMA.S_mo_84271.scale n :=
    tendsto_scale.eventually_ge_atTop 16
  filter_upwards [h1] with n hT
  have hT_pos : 0 < OMA.S_mo_84271.scale n := by linarith
  have hH_pos : 0 < Real.log (OMA.S_mo_84271.scale n) := Real.log_pos (by linarith)
  rw [one_le_div hH_pos]
  have hlog : Real.log (OMA.S_mo_84271.scale n) ≤ 2 * Real.sqrt (OMA.S_mo_84271.scale n) :=
    log_le_two_sqrt hT_pos
  have hsq : Real.sqrt (OMA.S_mo_84271.scale n) ^ 2 = OMA.S_mo_84271.scale n :=
    Real.sq_sqrt hT_pos.le
  have h4 : 4 ≤ Real.sqrt (OMA.S_mo_84271.scale n) := by
    rw [Real.le_sqrt (by norm_num) hT_pos.le]; linarith
  nlinarith

private lemma eventually_mul_scale_log_le (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop,
      A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) ≤ (n : ℝ) := by
  have hT1 : ∀ᶠ n : ℕ in atTop, 1 ≤ OMA.S_mo_84271.scale n :=
    tendsto_scale.eventually_ge_atTop 1
  have hn_big : ∀ᶠ n : ℕ in atTop, (4 * A ^ 2) ^ 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((4 * A ^ 2) ^ 2)
  filter_upwards [hT1, hn_big] with n hT hn
  have hT_pos : 0 < OMA.S_mo_84271.scale n := by linarith
  have hlog_nn : 0 ≤ Real.log (OMA.S_mo_84271.scale n) := Real.log_nonneg hT
  have hlog_le : Real.log (OMA.S_mo_84271.scale n) ≤ 2 * Real.sqrt (OMA.S_mo_84271.scale n) :=
    log_le_two_sqrt hT_pos
  have hT_le_sqrt : OMA.S_mo_84271.scale n ≤ Real.sqrt (n : ℝ) := scale_le_sqrt n
  have hsqrt_ge : 4 * A ^ 2 ≤ Real.sqrt (n : ℝ) := by
    calc 4 * A ^ 2 = Real.sqrt ((4 * A ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsq_T : Real.sqrt (OMA.S_mo_84271.scale n) ^ 2 = OMA.S_mo_84271.scale n :=
    Real.sq_sqrt hT_pos.le
  have hsq : (A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) ^ 2 ≤
      ((n : ℝ)) ^ 2 := by
    calc (A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) ^ 2
        ≤ (A * OMA.S_mo_84271.scale n * (2 * Real.sqrt (OMA.S_mo_84271.scale n))) ^ 2 := by
          gcongr
      _ = 4 * A ^ 2 * OMA.S_mo_84271.scale n ^ 2 * Real.sqrt (OMA.S_mo_84271.scale n) ^ 2 := by
          ring
      _ = 4 * A ^ 2 * OMA.S_mo_84271.scale n ^ 2 * OMA.S_mo_84271.scale n := by rw [hsq_T]
      _ ≤ 4 * A ^ 2 * Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by gcongr
      _ = (4 * A ^ 2) * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hsq_n]
      _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
      _ = (n : ℝ) * Real.sqrt (n : ℝ) ^ 2 := by ring
      _ = (n : ℝ) ^ 2 := by rw [hsq_n]; ring
  nlinarith [sq_nonneg (A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) - (n : ℝ)),
    show 0 ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) by positivity,
    show (0 : ℝ) ≤ (n : ℝ) by positivity]

/-! ### Section 4: Finite-probability helpers on `Nat.Partition n` -/

private def avg (n : ℕ) (f : Nat.Partition n → ℝ) : ℝ :=
  (∑ p : Nat.Partition n, f p) / (partCard n : ℝ)

private def pRatio (n m : ℕ) : ℝ :=
  (partCard (n - m) : ℝ) / (partCard n : ℝ)

private def xTerm (n k : ℕ) (p : Nat.Partition n) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (p.parts.count k),
    Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)

private def cutK (n : ℕ) : ℕ :=
  Nat.floor (OMA.S_mo_84271.scale n / Real.log (OMA.S_mo_84271.scale n))

private def headTerm (n : ℕ) (p : Nat.Partition n) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (cutK n), xTerm n k p

private def tailTerm (n : ℕ) (p : Nat.Partition n) : ℝ :=
  ∑ k ∈ Finset.Icc (cutK n + 1) n, xTerm n k p

private def idealMean (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (cutK n), idealTerm ((k : ℝ) / OMA.S_mo_84271.scale n)

private lemma avg_const {n : ℕ} (hpos : 0 < partCard n) (c : ℝ) :
    avg n (fun _ => c) = c := by
  have hne : (partCard n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, partCard] at hne ⊢
  field_simp [hne]

private lemma avg_add (n : ℕ) (f g : Nat.Partition n → ℝ) :
    avg n (fun p => f p + g p) = avg n f + avg n g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

private lemma avg_sub (n : ℕ) (f g : Nat.Partition n → ℝ) :
    avg n (fun p => f p - g p) = avg n f - avg n g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

private lemma avg_const_mul (n : ℕ) (c : ℝ) (f : Nat.Partition n → ℝ) :
    avg n (fun p => c * f p) = c * avg n f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

private lemma avg_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Nat.Partition n → ℝ) :
    avg n (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, avg n (f i) := by
  simp only [avg, Finset.sum_div]
  rw [Finset.sum_comm]

private lemma avg_nonneg {n : ℕ} {f : Nat.Partition n → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ avg n f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun p _ => hf p) (Nat.cast_nonneg _)

private lemma avg_le_avg {n : ℕ} {f g : Nat.Partition n → ℝ} (hfg : ∀ p, f p ≤ g p) :
    avg n f ≤ avg n g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hfg p) (Nat.cast_nonneg _)

private lemma markov_le {n : ℕ} (hpos : 0 < partCard n) {f : Nat.Partition n → ℝ}
    (hf : ∀ p, 0 ≤ f p) {t : ℝ} (ht : 0 < t) [DecidablePred (fun p => t < f p)] :
    (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < f p)).card : ℝ) /
        (partCard n : ℝ) ≤ avg n f / t := by
  have hc_pos : (0 : ℝ) < (partCard n : ℝ) := by exact_mod_cast hpos
  have h1 : t * (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < f p)).card : ℝ) ≤
      ∑ p : Nat.Partition n, f p := by
    calc t * (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < f p)).card : ℝ)
        = ∑ _p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < f p), t := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < f p), f p := by
          refine Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ ≤ ∑ p : Nat.Partition n, f p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => hf p
  rw [avg, div_div, div_le_div_iff₀ hc_pos (mul_pos hc_pos ht)]
  nlinarith

private lemma chebyshev_le {n : ℕ} (hpos : 0 < partCard n) (f : Nat.Partition n → ℝ)
    {t : ℝ} (ht : 0 < t) [DecidablePred (fun p => t < |f p - avg n f|)] :
    (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < |f p - avg n f|)).card : ℝ) /
        (partCard n : ℝ) ≤ avg n (fun p => (f p - avg n f) ^ 2) / t ^ 2 := by
  classical
  have hset : (Finset.univ : Finset (Nat.Partition n)).filter (fun p => t < |f p - avg n f|) =
      (Finset.univ : Finset (Nat.Partition n)).filter (fun p => t ^ 2 < (f p - avg n f) ^ 2) := by
    refine Finset.filter_congr fun p _ => ?_
    rw [← sq_abs (f p - avg n f)]
    exact (sq_lt_sq₀ ht.le (abs_nonneg _)).symm
  rw [hset]
  exact markov_le hpos (fun p => sq_nonneg _) (sq_pos_of_pos ht)

private lemma variance_eq {n : ℕ} (hpos : 0 < partCard n) (f : Nat.Partition n → ℝ) :
    avg n (fun p => (f p - avg n f) ^ 2) = avg n (fun p => (f p) ^ 2) - (avg n f) ^ 2 := by
  set μ : ℝ := avg n f
  have hfun : (fun p => (f p - μ) ^ 2) = fun p => (f p) ^ 2 - (2 * μ) * f p + μ ^ 2 := by
    ext p; ring
  rw [hfun, avg_add, avg_sub, avg_const_mul, avg_const hpos]
  ring

private lemma count_le_self (n k : ℕ) (hk : 1 ≤ k) (p : Nat.Partition n) :
    p.parts.count k ≤ n := by
  have hle : Multiset.replicate (p.parts.count k) k ≤ p.parts := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hxk : x = k
    · subst hxk; simp
    · simp [Multiset.count_replicate, Ne.symm hxk]
  have hsum : (Multiset.replicate (p.parts.count k) k).sum ≤ p.parts.sum := by
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hle
    calc (Multiset.replicate (p.parts.count k) k).sum
        ≤ (Multiset.replicate (p.parts.count k) k).sum + u.sum := Nat.le_add_right _ _
      _ = (Multiset.replicate (p.parts.count k) k + u).sum := (Multiset.sum_add _ _).symm
      _ = p.parts.sum := by rw [← hu]
  rw [Multiset.sum_replicate, smul_eq_mul, p.parts_sum] at hsum
  have : p.parts.count k ≤ p.parts.count k * k := Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma xTerm_eq_sum_ite (n k : ℕ) (hk : 1 ≤ k) (p : Nat.Partition n) :
    xTerm n k p = ∑ a ∈ Finset.Icc 1 n,
      if a ≤ p.parts.count k then
        Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)
      else 0 := by
  unfold xTerm
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  have hcn : p.parts.count k ≤ n := count_le_self n k hk p
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma deltaTerm_eq_head_add_tail {n : ℕ} (hK : cutK n ≤ n) (p : Nat.Partition n) :
    deltaTerm n p = headTerm n p + tailTerm n p := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 (cutK n) ∪ Finset.Icc (cutK n + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (cutK n)) (Finset.Icc (cutK n + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  unfold deltaTerm headTerm tailTerm xTerm
  rw [hunion, Finset.sum_union hdisj]

private lemma avg_xTerm
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (n k : ℕ) (hk : 1 ≤ k) :
    avg n (xTerm n k) = ∑ a ∈ Finset.Icc 1 n,
      Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n) *
        (if k * a ≤ n then pRatio n (k * a) else 0) := by
  have hfun : xTerm n k =
      fun p => ∑ a ∈ Finset.Icc 1 n,
        if a ≤ p.parts.count k then
          Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)
        else 0 := funext (xTerm_eq_sum_ite n k hk)
  rw [hfun, avg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold avg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_ge n k a hk]
  split_ifs
  · simp only [pRatio]; ring
  · simp

private lemma avg_abs_xTerm_le
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {n : ℕ}
    (hle : ∀ m ≤ n, pRatio n m ≤ C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    {k : ℕ} (hk : 1 ≤ k) :
    avg n (fun p => |xTerm n k p|) ≤
      C₀ * ∑ a ∈ Finset.Icc 1 n,
        |Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)| *
          Real.exp (-((k : ℝ) * (a : ℝ) / OMA.S_mo_84271.scale n)) := by
  have hpt : ∀ p : Nat.Partition n, |xTerm n k p| ≤
      ∑ a ∈ Finset.Icc 1 n,
        if a ≤ p.parts.count k then
          |Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)|
        else 0 := by
    intro p
    rw [xTerm_eq_sum_ite n k hk p]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    split_ifs <;> simp
  calc avg n (fun p => |xTerm n k p|)
      ≤ avg n (fun p => ∑ a ∈ Finset.Icc 1 n,
          if a ≤ p.parts.count k then
            |Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)|
          else 0) := avg_le_avg hpt
    _ = ∑ a ∈ Finset.Icc 1 n,
          |Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)| *
            (if k * a ≤ n then pRatio n (k * a) else 0) := by
        rw [avg_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold avg
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_ge n k a hk]
        split_ifs
        · simp only [pRatio]; ring
        · simp
    _ ≤ ∑ a ∈ Finset.Icc 1 n,
          |Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)| *
            (C₀ * Real.exp (-((k : ℝ) * (a : ℝ) / OMA.S_mo_84271.scale n))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        split_ifs with hka
        · have hb := hle (k * a) hka
          push_cast at hb
          simpa [neg_div] using hb
        · positivity
    _ = C₀ * ∑ a ∈ Finset.Icc 1 n,
          |Real.log (((k : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n)| *
            Real.exp (-((k : ℝ) * (a : ℝ) / OMA.S_mo_84271.scale n)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring

private lemma avg_xTerm_sq_le
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {n : ℕ}
    (hT : 1 ≤ OMA.S_mo_84271.scale n)
    (hle : ∀ m ≤ n, pRatio n m ≤ C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    {k : ℕ} (hk1 : 1 ≤ k) (hkT : (k : ℝ) ≤ OMA.S_mo_84271.scale n) :
    avg n (fun p => (xTerm n k p) ^ 2) ≤
      696 * C₀ * (OMA.S_mo_84271.scale n / (k : ℝ)) ^ 2 := by
  set T : ℝ := OMA.S_mo_84271.scale n
  set w : ℕ → ℝ := fun a => Real.log (((k : ℝ) * (a : ℝ)) / T)
  have hpt : ∀ p : Nat.Partition n, (xTerm n k p) ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        if max a b ≤ p.parts.count k then |w a| * |w b| else 0 := by
    intro p
    rw [xTerm_eq_sum_ite n k hk1 p, sq, Finset.sum_mul_sum]
    calc ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (if a ≤ p.parts.count k then w a else 0) *
            (if b ≤ p.parts.count k then w b else 0)
        ≤ |∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (if a ≤ p.parts.count k then w a else 0) *
            (if b ≤ p.parts.count k then w b else 0)| := le_abs_self _
      _ ≤ ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          |(if a ≤ p.parts.count k then w a else 0) *
            (if b ≤ p.parts.count k then w b else 0)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          if max a b ≤ p.parts.count k then |w a| * |w b| else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases ha : a ≤ p.parts.count k <;> by_cases hb : b ≤ p.parts.count k
          · simp [ha, hb, max_le ha hb, abs_mul]
          · have hnot : ¬max a b ≤ p.parts.count k := by omega
            simp [ha, hb, hnot]
          · have hnot : ¬max a b ≤ p.parts.count k := by omega
            simp [ha, hb, hnot]
          · have hnot : ¬max a b ≤ p.parts.count k := by omega
            simp [ha, hb, hnot]
  calc avg n (fun p => (xTerm n k p) ^ 2)
      ≤ avg n (fun p => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          if max a b ≤ p.parts.count k then |w a| * |w b| else 0) := avg_le_avg hpt
    _ = ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (|w a| * |w b|) * (if k * max a b ≤ n then pRatio n (k * max a b) else 0) := by
        rw [avg_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [avg_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold avg
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_ge n k (max a b) hk1]
        split_ifs
        · simp only [pRatio]; ring
        · simp
    _ ≤ ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (|w a| * |w b|) * (C₀ * Real.exp (-((k : ℝ) * ((max a b : ℕ) : ℝ) / T))) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        gcongr
        split_ifs with hkab
        · have hb := hle (k * max a b) hkab
          push_cast at hb
          simpa [T, neg_div] using hb
        · positivity
    _ = C₀ * ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          |w a| * |w b| * Real.exp (-((k : ℝ) * ((max a b : ℕ) : ℝ) / T)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ C₀ * (696 * (T / (k : ℝ)) ^ 2) := by
        gcongr
        exact sum_double_diag_le hT hk1 hkT
    _ = 696 * C₀ * (T / (k : ℝ)) ^ 2 := by ring

private lemma avg_xTerm_mul_eq
    (h_ge2 : ∀ (n j k a b : ℕ), 1 ≤ j → 1 ≤ k → j ≠ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k)).card =
        if j * a + k * b ≤ n then partCard (n - j * a - k * b) else 0)
    (n j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) :
    avg n (fun p => xTerm n j p * xTerm n k p) =
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        Real.log (((j : ℝ) * (a : ℝ)) / OMA.S_mo_84271.scale n) *
          Real.log (((k : ℝ) * (b : ℝ)) / OMA.S_mo_84271.scale n) *
          (if j * a + k * b ≤ n then pRatio n (j * a + k * b) else 0) := by
  set T : ℝ := OMA.S_mo_84271.scale n
  set wj : ℕ → ℝ := fun a => Real.log (((j : ℝ) * (a : ℝ)) / T)
  set wk : ℕ → ℝ := fun b => Real.log (((k : ℝ) * (b : ℝ)) / T)
  have hfun : (fun p : Nat.Partition n => xTerm n j p * xTerm n k p) =
      fun p => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        if a ≤ p.parts.count j ∧ b ≤ p.parts.count k then wj a * wk b else 0 := by
    ext p
    rw [xTerm_eq_sum_ite n j hj p, xTerm_eq_sum_ite n k hk p, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a ≤ p.parts.count j <;> by_cases hb : b ≤ p.parts.count k <;>
      simp [ha, hb, wj, wk, T]
  rw [hfun, avg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [avg_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold avg
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_ge2 n j k a b hj hk hjk]
  split_ifs with hle
  · simp only [pRatio, Nat.sub_sub]; ring
  · simp

/-! ### Section 5: Parts A (Tail Markov), B (Head Mean), C (Head Variance), and Concentration -/

private lemma harmonic_Icc_sub {K M : ℕ} (hKM : K ≤ M) :
    ∑ k ∈ Finset.Icc (K + 1) M, ((k : ℝ)⁻¹) = (harmonic M : ℝ) - (harmonic K : ℝ) := by
  have hunion : Finset.Icc 1 M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hM : (harmonic M : ℝ) = ∑ k ∈ Finset.Icc 1 M, ((k : ℝ)⁻¹) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  have hK : (harmonic K : ℝ) = ∑ k ∈ Finset.Icc 1 K, ((k : ℝ)⁻¹) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [hM, hK, hunion, Finset.sum_union hdisj]
  ring

private lemma tail_avg_abs_tendsto_zero
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n)) :
    Tendsto (fun n : ℕ =>
      avg n (fun p => |tailTerm n p|) /
        (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, N₀, hN₀⟩ := h_le
  have h_upper : Tendsto (fun n : ℕ =>
      C₀ * (28 / Real.log (OMA.S_mo_84271.scale n) +
        10 * (Real.log (Real.log (OMA.S_mo_84271.scale n)) / Real.log (OMA.S_mo_84271.scale n))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 28 / Real.log (OMA.S_mo_84271.scale n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_scale
    have h2 : Tendsto (fun n : ℕ =>
        Real.log (Real.log (OMA.S_mo_84271.scale n)) / Real.log (OMA.S_mo_84271.scale n))
        atTop (𝓝 0) :=
      tendsto_log_div_self.comp tendsto_log_scale
    simpa using (h1.add (h2.const_mul 10)).const_mul C₀
  refine squeeze_zero' ?_ ?_ h_upper
  · filter_upwards [tendsto_scale.eventually_ge_atTop 2, tendsto_log_scale.eventually_ge_atTop 2]
      with n hT hH
    exact div_nonneg (avg_nonneg fun _ => abs_nonneg _) (mul_nonneg (by linarith) (by linarith))
  · filter_upwards [eventually_ge_atTop N₀, tendsto_scale.eventually_ge_atTop 2,
      tendsto_log_scale.eventually_ge_atTop 2, eventually_scale_div_log_ge_one]
      with n hn hT hH hTH
    set T : ℝ := OMA.S_mo_84271.scale n
    set H : ℝ := Real.log T
    set K : ℕ := cutK n
    set M : ℕ := Nat.floor T
    have hT_pos : 0 < T := by linarith
    have hH_pos : 0 < H := by linarith
    have hKM : K ≤ M := Nat.floor_mono (div_le_self hT_pos.le (by linarith))
    have hMn : M ≤ n := Nat.floor_le_of_le (scale_le_nat n)
    have htail_le : avg n (fun p => |tailTerm n p|) ≤
        ∑ k ∈ Finset.Icc (K + 1) n, avg n (fun p => |xTerm n k p|) := by
      calc avg n (fun p => |tailTerm n p|)
          ≤ avg n (fun p => ∑ k ∈ Finset.Icc (K + 1) n, |xTerm n k p|) :=
            avg_le_avg fun p => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.Icc (K + 1) n, avg n (fun p => |xTerm n k p|) := avg_sum n _ _
    have hunion : Finset.Icc (K + 1) n = Finset.Icc (K + 1) M ∪ Finset.Icc (M + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (K + 1) M) (Finset.Icc (M + 1) n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hpart1 : ∑ k ∈ Finset.Icc (K + 1) M, avg n (fun p => |xTerm n k p|) ≤
        C₀ * (10 * T * (1 + Real.log H)) := by
      calc ∑ k ∈ Finset.Icc (K + 1) M, avg n (fun p => |xTerm n k p|)
          ≤ ∑ k ∈ Finset.Icc (K + 1) M, C₀ * (10 * T / (k : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            have hkT : (k : ℝ) ≤ T :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le hT_pos.le)
            calc avg n (fun p => |xTerm n k p|)
                ≤ C₀ * ∑ a ∈ Finset.Icc 1 n,
                    |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) :=
                  avg_abs_xTerm_le h_ge hC₀ (hN₀ n hn) hk1
              _ ≤ C₀ * (10 * T / (k : ℝ)) := by
                  gcongr; exact sum_abs_log_exp_le_of_le (by linarith) hk1 hkT
        _ = C₀ * (10 * T) * ∑ k ∈ Finset.Icc (K + 1) M, ((k : ℝ)⁻¹) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = C₀ * (10 * T) * ((harmonic M : ℝ) - (harmonic K : ℝ)) := by
            rw [harmonic_Icc_sub hKM]
        _ ≤ C₀ * (10 * T) * (1 + Real.log H) := by
            gcongr
            have hHM : (harmonic M : ℝ) ≤ 1 + H := harmonic_floor_le_one_add_log T (by linarith)
            have hHK : Real.log (T / H) ≤ (harmonic K : ℝ) :=
              log_le_harmonic_floor (T / H) (by positivity)
            have hlog_div : Real.log (T / H) = H - Real.log H :=
              Real.log_div hT_pos.ne' hH_pos.ne'
            linarith
        _ = C₀ * (10 * T * (1 + Real.log H)) := by ring
    have hpart2 : ∑ k ∈ Finset.Icc (M + 1) n, avg n (fun p => |xTerm n k p|) ≤
        C₀ * (18 * T) := by
      set r : ℝ := Real.exp (-1 / (2 * T))
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hd_pos : 0 < 1 / (2 * T) := by positivity
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
        linarith [show (-1 : ℝ) / (2 * T) = -(1 / (2 * T)) by ring])
      have hinv : (1 - r)⁻¹ ≤ 3 * T := by
        have h1 := inv_one_sub_exp_neg_le hd_pos
        have h1' : (1 - r)⁻¹ ≤ 1 + 1 / (1 / (2 * T)) := by
          simpa [r, neg_div] using h1
        have h2 : 1 / (1 / (2 * T)) = 2 * T := by field_simp
        linarith
      calc ∑ k ∈ Finset.Icc (M + 1) n, avg n (fun p => |xTerm n k p|)
          ≤ ∑ k ∈ Finset.Icc (M + 1) n, C₀ * (6 * r ^ k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
            have hkT : T < (k : ℝ) := by
              have hlt : T < (M : ℝ) + 1 := Nat.lt_floor_add_one T
              have hle : (M : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              linarith
            have hpow : r ^ k = Real.exp (-(k : ℝ) / (2 * T)) := by
              simp only [r, ← Real.exp_nat_mul]; congr 1; ring
            rw [hpow]
            calc avg n (fun p => |xTerm n k p|)
                ≤ C₀ * ∑ a ∈ Finset.Icc 1 n,
                    |Real.log ((k : ℝ) * (a : ℝ) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) :=
                  avg_abs_xTerm_le h_ge hC₀ (hN₀ n hn) hk1
              _ ≤ C₀ * (6 * Real.exp (-(k : ℝ) / (2 * T))) := by
                  gcongr; exact sum_abs_log_exp_le_of_gt (by linarith) hkT
        _ ≤ ∑ k ∈ Finset.Icc 1 n, C₀ * (6 * r ^ k) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
              fun _ _ _ => by positivity
        _ = C₀ * 6 * ∑ k ∈ Finset.Icc 1 n, r ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ C₀ * 6 * (r / (1 - r)) := by gcongr; exact sum_geom_Icc_le hr0 hr1 n
        _ ≤ C₀ * 6 * (1 / (1 - r)) := by gcongr
        _ = C₀ * 6 * (1 - r)⁻¹ := by ring
        _ ≤ C₀ * 6 * (3 * T) := by gcongr
        _ = C₀ * (18 * T) := by ring
    have hcomb : avg n (fun p => |tailTerm n p|) ≤ C₀ * (28 * T + 10 * T * Real.log H) := by
      rw [hunion, Finset.sum_union hdisj] at htail_le
      linarith
    rw [div_le_iff₀ (mul_pos hT_pos hH_pos)]
    have hrhs : C₀ * (28 / H + 10 * (Real.log H / H)) * (T * H) =
        C₀ * (28 * T + 10 * T * Real.log H) := by
      field_simp [hH_pos.ne']
    linarith

private lemma head_avg_sub_idealMean_tendsto_zero
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε) :
    Tendsto (fun n : ℕ =>
      (avg n (headTerm n) - idealMean n) /
        (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)))
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, N₀, hN₀⟩ := h_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / 40)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_bound : 20 * δ ≤ ε / 2 := by
    have : δ ≤ ε / 40 := min_le_right _ _
    linarith
  obtain ⟨N₁, hN₁⟩ := h_tendsto 4 (by norm_num) δ hδ_pos
  have h_ev : ∀ᶠ n : ℕ in atTop,
      N₀ ≤ n ∧ N₁ ≤ n ∧ 2 ≤ OMA.S_mo_84271.scale n ∧
      2 ≤ Real.log (OMA.S_mo_84271.scale n) ∧
      1 ≤ OMA.S_mo_84271.scale n / Real.log (OMA.S_mo_84271.scale n) ∧
      4 * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) ≤ (n : ℝ) ∧
      (20 * C₀ + 40) / OMA.S_mo_84271.scale n < ε / 2 := by
    have htail_small : ∀ᶠ n : ℕ in atTop,
        (20 * C₀ + 40) / OMA.S_mo_84271.scale n < ε / 2 := by
      have ht : Tendsto (fun n : ℕ => (20 * C₀ + 40) / OMA.S_mo_84271.scale n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_scale
      exact ht.eventually (gt_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁,
      tendsto_scale.eventually_ge_atTop 2, tendsto_log_scale.eventually_ge_atTop 2,
      eventually_scale_div_log_ge_one, eventually_mul_scale_log_le 4 (by norm_num),
      htail_small] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hn1, hT, hH, hTH, h4TH, hsmall⟩ := hN n hn
  rw [Real.dist_eq, sub_zero]
  set T : ℝ := OMA.S_mo_84271.scale n
  set H : ℝ := Real.log T
  set K : ℕ := cutK n
  have hT_pos : 0 < T := by linarith
  have hH_pos : 0 < H := by linarith
  have hK_le_T : (K : ℝ) ≤ T :=
    (Nat.floor_le (by positivity)).trans (div_le_self hT_pos.le (by linarith))
  have hharm_le : (harmonic K : ℝ) ≤ 2 * H := by
    have h1 : (harmonic K : ℝ) ≤ 1 + Real.log (T / H) :=
      harmonic_floor_le_one_add_log (T / H) hTH
    have h2 : Real.log (T / H) = H - Real.log H := Real.log_div hT_pos.ne' hH_pos.ne'
    have h3 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    linarith
  have hsingle : ∀ k ∈ Finset.Icc 1 K,
      |avg n (xTerm n k) - idealTerm ((k : ℝ) / T)| ≤
        10 * δ * T / (k : ℝ) + (10 * C₀ + 20) / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkT : (k : ℝ) ≤ T := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hK_le_T
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    set d : ℝ := (k : ℝ) / T
    have hd_pos : 0 < d := by positivity
    set r : ℝ := Real.exp (-d)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsum_id : Summable (fun m : ℕ => Real.log (d * ((m + 1 : ℕ) : ℝ)) * r ^ (m + 1)) :=
      summable_idealTerm hd_pos
    have hsplit_tsum : idealTerm d =
        (∑ a ∈ Finset.Icc 1 n, Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a) +
        ∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1) := by
      unfold idealTerm
      rw [← hsum_id.sum_add_tsum_nat_add n]
      congr 1
      rw [Finset.range_eq_Ico,
        Finset.sum_Ico_add' (fun a : ℕ => Real.log (d * (a : ℝ)) * r ^ a) 0 n (c := 1)]
      simp only [Finset.Ico_add_one_right_eq_Icc]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [d, div_mul_eq_mul_div]
    -- Finite difference bound
    have hfin : |avg n (xTerm n k) -
        ∑ a ∈ Finset.Icc 1 n, Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a| ≤
        10 * δ * T / (k : ℝ) + (10 * C₀ + 10) / (k : ℝ) := by
      rw [avg_xTerm h_ge n k hk1, ← Finset.sum_sub_distrib]
      have hterm : ∀ a ∈ Finset.Icc 1 n,
          Real.log (((k : ℝ) * (a : ℝ)) / T) * (if k * a ≤ n then pRatio n (k * a) else 0) -
          Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a =
          Real.log (((k : ℝ) * (a : ℝ)) / T) *
            ((if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a) := fun a _ => by ring
      rw [Finset.sum_congr rfl hterm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [abs_mul]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
        (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ 4 * T * H)]
      have hB1 : ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ 4 * T * H),
          |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
            |(if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a| ≤
          10 * δ * T / (k : ℝ) := by
        calc ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ 4 * T * H),
              |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                |(if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a|
            ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => (k : ℝ) * (a : ℝ) ≤ 4 * T * H),
              δ * (|Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                Real.exp (-((k : ℝ) * (a : ℝ) / T))) := by
              refine Finset.sum_le_sum fun a ha => ?_
              simp only [Finset.mem_filter] at ha
              have hka_real : ((k * a : ℕ) : ℝ) ≤ 4 * T * H := by push_cast; exact ha.2
              have hka_n : k * a ≤ n := by
                have : ((k * a : ℕ) : ℝ) ≤ (n : ℝ) := hka_real.trans h4TH
                exact_mod_cast this
              rw [if_pos hka_n]
              have ht := hN₁ n hn1 (k * a) hka_n hka_real
              have hpow : r ^ a = Real.exp (-(((k * a : ℕ) : ℝ) / T)) := by
                simp only [r, d, ← Real.exp_nat_mul]
                congr 1; push_cast; ring
              have hdiff : |pRatio n (k * a) - r ^ a| ≤ δ * Real.exp (-((k : ℝ) * (a : ℝ) / T)) := by
                rw [hpow]
                have hexp_pos : 0 < Real.exp (-(((k * a : ℕ) : ℝ) / T)) := Real.exp_pos _
                have hfac : pRatio n (k * a) - Real.exp (-(((k * a : ℕ) : ℝ) / T)) =
                    (pRatio n (k * a) * Real.exp (((k * a : ℕ) : ℝ) / T) - 1) *
                      Real.exp (-(((k * a : ℕ) : ℝ) / T)) := by
                  rw [sub_mul, one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
                    mul_one]
                rw [hfac, abs_mul, abs_of_pos hexp_pos]
                have hcast : -(((k * a : ℕ) : ℝ) / T) = -((k : ℝ) * (a : ℝ) / T) := by
                  push_cast; ring
                rw [hcast]
                exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
              calc |Real.log (((k : ℝ) * (a : ℝ)) / T)| * |pRatio n (k * a) - r ^ a|
                  ≤ |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                      (δ * Real.exp (-((k : ℝ) * (a : ℝ) / T))) := by gcongr
                _ = δ * (|Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                      Real.exp (-((k : ℝ) * (a : ℝ) / T))) := by ring
          _ ≤ ∑ a ∈ Finset.Icc 1 n,
              δ * (|Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                Real.exp (-((k : ℝ) * (a : ℝ) / T))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                positivity
          _ = δ * ∑ a ∈ Finset.Icc 1 n,
              |Real.log (((k : ℝ) * (a : ℝ)) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) := by
              rw [← Finset.mul_sum]
          _ ≤ δ * (10 * T / (k : ℝ)) := by
              gcongr; exact sum_abs_log_exp_le_of_le (by linarith) hk1 hkT
          _ = 10 * δ * T / (k : ℝ) := by ring
      have hB2 : ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => ¬(k : ℝ) * (a : ℝ) ≤ 4 * T * H),
          |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
            |(if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a| ≤
          (10 * C₀ + 10) / (k : ℝ) := by
        have hfilt : (Finset.Icc 1 n).filter (fun a : ℕ => ¬(k : ℝ) * (a : ℝ) ≤ 4 * T * H) =
            (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * H < (k : ℝ) * (a : ℝ)) := by
          refine Finset.filter_congr fun a _ => not_le
        rw [hfilt]
        calc ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * H < (k : ℝ) * (a : ℝ)),
              |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                |(if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a|
            ≤ ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * H < (k : ℝ) * (a : ℝ)),
              (C₀ + 1) * (|Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                Real.exp (-((k : ℝ) * (a : ℝ) / T))) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hpow : r ^ a = Real.exp (-((k : ℝ) * (a : ℝ) / T)) := by
                simp only [r, d, ← Real.exp_nat_mul]; congr 1; ring
              have hdiff : |(if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a| ≤
                  (C₀ + 1) * Real.exp (-((k : ℝ) * (a : ℝ) / T)) := by
                have hp_nn : 0 ≤ (if k * a ≤ n then pRatio n (k * a) else 0) := by
                  split_ifs
                  · unfold pRatio; positivity
                  · exact le_refl 0
                have hp_le : (if k * a ≤ n then pRatio n (k * a) else 0) ≤
                    C₀ * Real.exp (-((k : ℝ) * (a : ℝ) / T)) := by
                  split_ifs with hka
                  · have hb := hN₀ n hn0 (k * a) hka
                    push_cast at hb
                    simpa [pRatio, T, neg_div] using hb
                  · positivity
                rw [hpow]
                have hexp_nn : 0 ≤ Real.exp (-((k : ℝ) * (a : ℝ) / T)) := (Real.exp_pos _).le
                rw [abs_le]
                constructor <;> nlinarith
              calc |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                    |(if k * a ≤ n then pRatio n (k * a) else 0) - r ^ a|
                  ≤ |Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                      ((C₀ + 1) * Real.exp (-((k : ℝ) * (a : ℝ) / T))) := by gcongr
                _ = (C₀ + 1) * (|Real.log (((k : ℝ) * (a : ℝ)) / T)| *
                      Real.exp (-((k : ℝ) * (a : ℝ) / T))) := by ring
          _ = (C₀ + 1) * ∑ a ∈ (Finset.Icc 1 n).filter (fun a : ℕ => 4 * T * H < (k : ℝ) * (a : ℝ)),
              |Real.log (((k : ℝ) * (a : ℝ)) / T)| * Real.exp (-((k : ℝ) * (a : ℝ) / T)) := by
              rw [← Finset.mul_sum]
          _ ≤ (C₀ + 1) * (10 / (k : ℝ)) := by
              gcongr; exact sum_abs_log_exp_tail_le (by linarith) (by linarith) hk1 hkT
          _ = (10 * C₀ + 10) / (k : ℝ) := by ring
      linarith
    -- Infinite tail bound
    have hinf : |∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)| ≤
        10 / (k : ℝ) := by
      set q : ℝ := Real.exp (-(k : ℝ) / (4 * T))
      have hq0 : 0 ≤ q := (Real.exp_pos _).le
      have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
        have hpos : 0 < (k : ℝ) / (4 * T) := by positivity
        linarith [show -(k : ℝ) / (4 * T) = -((k : ℝ) / (4 * T)) by ring])
      have hq_inv : (1 - q)⁻¹ ≤ 5 * T / (k : ℝ) := by
        have h1 := inv_one_sub_exp_neg_le (show 0 < (k : ℝ) / (4 * T) by positivity)
        have h1' : (1 - q)⁻¹ ≤ 1 + 1 / ((k : ℝ) / (4 * T)) := by
          simpa [q, neg_div] using h1
        have h2 : 1 / ((k : ℝ) / (4 * T)) = 4 * (T / (k : ℝ)) := by field_simp
        have h3 : (1 : ℝ) ≤ T / (k : ℝ) := (one_le_div hk_pos).mpr hkT
        linarith [show 5 * T / (k : ℝ) = 5 * (T / (k : ℝ)) by ring]
      have hsum_q : Summable (fun m : ℕ => (2 * T⁻¹) * q ^ m) :=
        (summable_geometric_of_lt_one hq0 hq1).mul_left _
      have hpt_inf : ∀ m : ℕ,
          |Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)| ≤
            (2 * T⁻¹) * q ^ m := by
        intro m
        rw [abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
        set u : ℝ := d * (((m + n + 1 : ℕ) : ℝ))
        have hu4 : 4 * H < u := by
          have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hmn_gt : (n : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < m + n + 1)
          have hka : 4 * T * H < (k : ℝ) * ((m + n + 1 : ℕ) : ℝ) := by nlinarith
          simp only [u, d]
          rw [div_mul_eq_mul_div, lt_div_iff₀ hT_pos]; linarith
        have hu1 : 1 ≤ u := by linarith
        have hr_eq : r ^ (m + n + 1) = Real.exp (-u) := by
          simp only [r, u, ← Real.exp_nat_mul]; congr 1; ring
        have hb := abs_log_mul_exp_neg_le_of_one_le hu1
        have hsplit_u : Real.exp (-u / 2) = Real.exp (-u / 4) * q ^ (m + n + 1) := by
          simp only [q, u, d, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        have hexp_le : Real.exp (-u / 4) ≤ T⁻¹ := by
          calc Real.exp (-u / 4)
              ≤ Real.exp (-H) := by gcongr; linarith
            _ = (Real.exp (Real.log T))⁻¹ := Real.exp_neg _
            _ = T⁻¹ := by rw [Real.exp_log hT_pos]
        have hq_pow : q ^ (m + n + 1) ≤ q ^ m :=
          pow_le_pow_of_le_one hq0 hq1.le (by omega)
        calc |Real.log u| * r ^ (m + n + 1)
            = |Real.log u| * Real.exp (-u) := by rw [hr_eq]
          _ ≤ 2 * Real.exp (-u / 2) := hb
          _ = 2 * Real.exp (-u / 4) * q ^ (m + n + 1) := by rw [hsplit_u]; ring
          _ ≤ 2 * T⁻¹ * q ^ m := by gcongr
      have hsum_abs_tail : Summable (fun m : ℕ =>
          |Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_inf hsum_q
      have hsum_norm_tail : Summable (fun m : ℕ =>
          ‖Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)‖) :=
        hsum_abs_tail.congr fun m => (Real.norm_eq_abs _).symm
      calc |∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)|
          ≤ ∑' m : ℕ, |Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm_tail
        _ ≤ ∑' m : ℕ, (2 * T⁻¹) * q ^ m :=
            Summable.tsum_le_tsum hpt_inf hsum_abs_tail hsum_q
        _ = (2 * T⁻¹) * (1 - q)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        _ ≤ (2 * T⁻¹) * (5 * T / (k : ℝ)) := by gcongr
        _ = 10 / (k : ℝ) := by field_simp [hT_pos.ne', hk_pos.ne']; ring
    rw [hsplit_tsum]
    have htri : |avg n (xTerm n k) - ((∑ a ∈ Finset.Icc 1 n,
        Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a) +
        ∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1))| ≤
        |avg n (xTerm n k) - ∑ a ∈ Finset.Icc 1 n, Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a| +
        |∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)| := by
      have hsub : avg n (xTerm n k) - ((∑ a ∈ Finset.Icc 1 n,
          Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a) +
          ∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)) =
          (avg n (xTerm n k) - ∑ a ∈ Finset.Icc 1 n, Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a) +
          (-(∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1))) := by ring
      rw [hsub]
      simpa [abs_neg] using abs_add_le
        (avg n (xTerm n k) - ∑ a ∈ Finset.Icc 1 n, Real.log (((k : ℝ) * (a : ℝ)) / T) * r ^ a)
        (-(∑' m : ℕ, Real.log (d * (((m + n + 1 : ℕ) : ℝ))) * r ^ (m + n + 1)))
    linarith [show (10 * C₀ + 10) / (k : ℝ) + 10 / (k : ℝ) = (10 * C₀ + 20) / (k : ℝ) by ring]
  have hsum_diff : |avg n (headTerm n) - idealMean n| ≤
      (10 * δ * T + (10 * C₀ + 20)) * (harmonic K : ℝ) := by
    unfold headTerm idealMean
    rw [avg_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 1 K, (avg n (xTerm n k) - idealTerm ((k : ℝ) / T))|
        ≤ ∑ k ∈ Finset.Icc 1 K, |avg n (xTerm n k) - idealTerm ((k : ℝ) / T)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (10 * δ * T / (k : ℝ) + (10 * C₀ + 20) / (k : ℝ)) :=
          Finset.sum_le_sum hsingle
      _ = (10 * δ * T + (10 * C₀ + 20)) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ)⁻¹) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = (10 * δ * T + (10 * C₀ + 20)) * (harmonic K : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl
  rw [abs_div, abs_of_pos (mul_pos hT_pos hH_pos)]
  calc |avg n (headTerm n) - idealMean n| / (T * H)
      ≤ ((10 * δ * T + (10 * C₀ + 20)) * (harmonic K : ℝ)) / (T * H) := by gcongr
    _ ≤ ((10 * δ * T + (10 * C₀ + 20)) * (2 * H)) / (T * H) := by gcongr
    _ = 20 * δ + (20 * C₀ + 40) / T := by field_simp [hT_pos.ne', hH_pos.ne']; ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma idealMean_tendsto_neg_gamma :
    Tendsto (fun n : ℕ =>
      idealMean n / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  set γ : ℝ := Real.eulerMascheroniConstant
  have hgamma_pos : 0 < γ := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hgamma_lt : γ < 1 := by linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs, sub_neg_eq_add]
  have h_upper : Tendsto (fun n : ℕ =>
      4 / (Real.log (OMA.S_mo_84271.scale n)) ^ 2 +
      3 / Real.log (OMA.S_mo_84271.scale n) +
      Real.log (Real.log (OMA.S_mo_84271.scale n)) / Real.log (OMA.S_mo_84271.scale n))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 4 / (Real.log (OMA.S_mo_84271.scale n)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sq_log_scale
    have h2 : Tendsto (fun n : ℕ => 3 / Real.log (OMA.S_mo_84271.scale n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_scale
    have h3 : Tendsto (fun n : ℕ =>
        Real.log (Real.log (OMA.S_mo_84271.scale n)) / Real.log (OMA.S_mo_84271.scale n))
        atTop (𝓝 0) :=
      tendsto_log_div_self.comp tendsto_log_scale
    simpa using (h1.add h2).add h3
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h_upper
  filter_upwards [tendsto_scale.eventually_ge_atTop 2, tendsto_log_scale.eventually_ge_atTop 2,
    eventually_scale_div_log_ge_one] with n hT hH hTH
  set T : ℝ := OMA.S_mo_84271.scale n
  set H : ℝ := Real.log T
  set K : ℕ := cutK n
  have hT_pos : 0 < T := by linarith
  have hH_pos : 0 < H := by linarith
  have hK_le_TH : (K : ℝ) ≤ T / H := Nat.floor_le (by positivity)
  have hK_le_T : (K : ℝ) ≤ T := hK_le_TH.trans (div_le_self hT_pos.le (by linarith))
  have hsum_bound : |idealMean n + γ * T * (harmonic K : ℝ)| ≤ (K : ℝ) * (4 + 2 * H) := by
    have hgam : γ * T * (harmonic K : ℝ) = ∑ k ∈ Finset.Icc 1 K, γ / ((k : ℝ) / T) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [div_div_eq_mul_div]; ring
    rw [idealMean, hgam, ← Finset.sum_add_distrib]
    calc |∑ k ∈ Finset.Icc 1 K, (idealTerm ((k : ℝ) / T) + γ / ((k : ℝ) / T))|
        ≤ ∑ k ∈ Finset.Icc 1 K, |idealTerm ((k : ℝ) / T) + γ / ((k : ℝ) / T)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 K, (4 + 2 * H) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
          have hkT : (k : ℝ) ≤ T := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hK_le_T
          have hd0 : 0 < (k : ℝ) / T := by positivity
          have hd1 : (k : ℝ) / T ≤ 1 := (div_le_one hT_pos).mpr hkT
          have hb := abs_idealTerm_add_gamma_div_le hd0 hd1
          have hlog : -Real.log ((k : ℝ) / T) ≤ H := by
            rw [Real.log_div hk_pos.ne' hT_pos.ne']
            have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1_r
            linarith
          linarith
      _ = (K : ℝ) * (4 + 2 * H) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have h1 : |idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H)| ≤ 4 / H ^ 2 + 2 / H := by
    have heq : idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H) =
        (idealMean n + γ * T * (harmonic K : ℝ)) / (T * H) := by
      field_simp [hT_pos.ne', hH_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hT_pos hH_pos)]
    calc |idealMean n + γ * T * (harmonic K : ℝ)| / (T * H)
        ≤ ((K : ℝ) * (4 + 2 * H)) / (T * H) := by gcongr
      _ ≤ ((T / H) * (4 + 2 * H)) / (T * H) := by gcongr
      _ = 4 / H ^ 2 + 2 / H := by field_simp [hT_pos.ne', hH_pos.ne']
  have h2 : |(harmonic K : ℝ) / H - 1| ≤ (1 + Real.log H) / H := by
    have hhi : (harmonic K : ℝ) ≤ 1 + Real.log (T / H) :=
      harmonic_floor_le_one_add_log (T / H) hTH
    have hlo : Real.log (T / H) ≤ (harmonic K : ℝ) :=
      log_le_harmonic_floor (T / H) (by positivity)
    have hlog_div : Real.log (T / H) = H - Real.log H := Real.log_div hT_pos.ne' hH_pos.ne'
    have hlogH_nn : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    have habs : |(harmonic K : ℝ) - H| ≤ 1 + Real.log H := by
      rw [abs_le]; constructor <;> linarith
    have heq : (harmonic K : ℝ) / H - 1 = ((harmonic K : ℝ) - H) / H := by
      field_simp [hH_pos.ne']
    rw [heq, abs_div, abs_of_pos hH_pos]
    gcongr
  have htri : |idealMean n / (T * H) + γ| ≤
      |idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H)| +
      γ * |(harmonic K : ℝ) / H - 1| := by
    have heq : idealMean n / (T * H) + γ =
        (idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H)) +
        (-(γ * ((harmonic K : ℝ) / H - 1))) := by ring
    rw [heq]
    calc |(idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H)) +
            (-(γ * ((harmonic K : ℝ) / H - 1)))|
        ≤ |idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H)| +
          |-(γ * ((harmonic K : ℝ) / H - 1))| := abs_add_le _ _
      _ = |idealMean n / (T * H) + γ * ((harmonic K : ℝ) / H)| +
          γ * |(harmonic K : ℝ) / H - 1| := by
          rw [abs_neg, abs_mul, abs_of_pos hgamma_pos]
  have hgam_mul : γ * |(harmonic K : ℝ) / H - 1| ≤ (1 + Real.log H) / H := by
    calc γ * |(harmonic K : ℝ) / H - 1|
        ≤ 1 * ((1 + Real.log H) / H) := by gcongr
      _ = (1 + Real.log H) / H := one_mul _
  linarith [show 4 / H ^ 2 + 2 / H + (1 + Real.log H) / H =
      4 / H ^ 2 + 3 / H + Real.log H / H by ring]

private lemma head_avg_tendsto_neg_gamma
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε) :
    Tendsto (fun n : ℕ =>
      avg n (headTerm n) / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)))
      atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h1 := head_avg_sub_idealMean_tendsto_zero h_ge h_le h_tendsto
  have h2 := idealMean_tendsto_neg_gamma
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr fun n => by ring

private lemma double_sum_factor {ι : Type*} (s : Finset ι) (c₁ c₂ : ℝ)
    (A₁ A₂ B₁ B₂ : ι → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, (c₁ * A₁ a * B₁ b + c₂ * (A₂ a * B₁ b + A₁ a * B₂ b)) =
      c₁ * (∑ a ∈ s, A₁ a) * (∑ b ∈ s, B₁ b) +
      c₂ * ((∑ a ∈ s, A₂ a) * (∑ b ∈ s, B₁ b) + (∑ a ∈ s, A₁ a) * (∑ b ∈ s, B₂ b)) := by
  have h1 : ∀ f g : ι → ℝ, (∑ a ∈ s, f a) * (∑ b ∈ s, g b) = ∑ a ∈ s, ∑ b ∈ s, f a * g b :=
    fun f g => Finset.sum_mul_sum _ _ _ _
  rw [mul_assoc c₁, h1 A₁ B₁, h1 A₂ B₁, h1 A₁ B₂, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

private lemma off_diag_pair_bound
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_ge2 : ∀ (n j k a b : ℕ), 1 ≤ j → 1 ≤ k → j ≠ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k)).card =
        if j * a + k * b ≤ n then partCard (n - j * a - k * b) else 0)
    {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    {n j k : ℕ}
    (hT : 2 ≤ OMA.S_mo_84271.scale n)
    (hH : 2 ≤ Real.log (OMA.S_mo_84271.scale n))
    (h8TH : 8 * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) ≤ (n : ℝ))
    (hle_n : ∀ m ≤ n, pRatio n m ≤ C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (htend_n : ∀ m ≤ n,
      (m : ℝ) ≤ 8 * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |pRatio n m * Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ δ)
    (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) (hjk : j ≠ k)
    (hjT : (j : ℝ) ≤ OMA.S_mo_84271.scale n) (hkT : (k : ℝ) ≤ OMA.S_mo_84271.scale n) :
    |avg n (fun p => xTerm n j p * xTerm n k p) - avg n (xTerm n j) * avg n (xTerm n k)| ≤
      (400 * δ * OMA.S_mo_84271.scale n ^ 2 +
        200 * (C₀ + C₀ ^ 2) * OMA.S_mo_84271.scale n) / ((j : ℝ) * (k : ℝ)) := by
  set T : ℝ := OMA.S_mo_84271.scale n
  set H : ℝ := Real.log T
  set wj : ℕ → ℝ := fun a => Real.log (((j : ℝ) * (a : ℝ)) / T)
  set wk : ℕ → ℝ := fun b => Real.log (((k : ℝ) * (b : ℝ)) / T)
  set P1j : ℕ → ℝ := fun a => if j * a ≤ n then pRatio n (j * a) else 0
  set P1k : ℕ → ℝ := fun b => if k * b ≤ n then pRatio n (k * b) else 0
  set P2 : ℕ → ℕ → ℝ := fun a b => if j * a + k * b ≤ n then pRatio n (j * a + k * b) else 0
  set A1 : ℕ → ℝ := fun a => |wj a| * Real.exp (-((j : ℝ) * (a : ℝ) / T))
  set B1 : ℕ → ℝ := fun b => |wk b| * Real.exp (-((k : ℝ) * (b : ℝ) / T))
  set A2 : ℕ → ℝ := fun a => if 4 * T * H < (j : ℝ) * (a : ℝ) then A1 a else 0
  set B2 : ℕ → ℝ := fun b => if 4 * T * H < (k : ℝ) * (b : ℝ) then B1 b else 0
  have hA1_nn : ∀ a, 0 ≤ A1 a := fun a => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hB1_nn : ∀ b, 0 ≤ B1 b := fun b => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hA2_nn : ∀ a, 0 ≤ A2 a := fun a => by dsimp only [A2]; split_ifs; exact hA1_nn a; exact le_rfl
  have hB2_nn : ∀ b, 0 ≤ B2 b := fun b => by dsimp only [B2]; split_ifs; exact hB1_nn b; exact le_rfl
  have hcov_eq : avg n (fun p => xTerm n j p * xTerm n k p) -
      avg n (xTerm n j) * avg n (xTerm n k) =
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        wj a * wk b * (P2 a b - P1j a * P1k b) := by
    rw [avg_xTerm_mul_eq h_ge2 n j k hj1 hk1 hjk,
      avg_xTerm h_ge n j hj1, avg_xTerm h_ge n k hk1, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by simp only [wj, wk, P1j, P1k, P2, T]; ring
  rw [hcov_eq]
  have htri_sum : |∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
      wj a * wk b * (P2 a b - P1j a * P1k b)| ≤
      ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
        |wj a| * |wk b| * |P2 a b - P1j a * P1k b| := by
    calc |∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
            wj a * wk b * (P2 a b - P1j a * P1k b)|
        ≤ ∑ a ∈ Finset.Icc 1 n, |∑ b ∈ Finset.Icc 1 n,
            wj a * wk b * (P2 a b - P1j a * P1k b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
            |wj a * wk b * (P2 a b - P1j a * P1k b)| :=
          Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
            |wj a| * |wk b| * |P2 a b - P1j a * P1k b| := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [abs_mul, abs_mul]
  have hpt_cov : ∀ a ∈ Finset.Icc 1 n, ∀ b ∈ Finset.Icc 1 n,
      |wj a| * |wk b| * |P2 a b - P1j a * P1k b| ≤
      4 * δ * A1 a * B1 b + (C₀ + C₀ ^ 2) * (A2 a * B1 b + A1 a * B2 b) := by
    intro a _ b _
    set e1 : ℝ := Real.exp (-((j : ℝ) * (a : ℝ) / T))
    set e2 : ℝ := Real.exp (-((k : ℝ) * (b : ℝ) / T))
    have he1_pos : 0 < e1 := Real.exp_pos _
    have he2_pos : 0 < e2 := Real.exp_pos _
    by_cases hsmall_ab : (j : ℝ) * (a : ℝ) + (k : ℝ) * (b : ℝ) ≤ 8 * T * H
    · have hm12_r : ((j * a + k * b : ℕ) : ℝ) ≤ 8 * T * H := by push_cast; exact hsmall_ab
      have hm1_r : ((j * a : ℕ) : ℝ) ≤ 8 * T * H := by
        push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) * (b : ℝ) by positivity]
      have hm2_r : ((k * b : ℕ) : ℝ) ≤ 8 * T * H := by
        push_cast; linarith [show (0 : ℝ) ≤ (j : ℝ) * (a : ℝ) by positivity]
      have hm12_n : j * a + k * b ≤ n := by
        have : ((j * a + k * b : ℕ) : ℝ) ≤ (n : ℝ) := hm12_r.trans h8TH
        exact_mod_cast this
      have hm1_n : j * a ≤ n := by omega
      have hm2_n : k * b ≤ n := by omega
      have hP1j : P1j a = pRatio n (j * a) := if_pos hm1_n
      have hP1k : P1k b = pRatio n (k * b) := if_pos hm2_n
      have hP2 : P2 a b = pRatio n (j * a + k * b) := if_pos hm12_n
      have ht1 := htend_n (j * a) hm1_n hm1_r
      have ht2 := htend_n (k * b) hm2_n hm2_r
      have ht12 := htend_n (j * a + k * b) hm12_n hm12_r
      have hdiff1 : |pRatio n (j * a) - e1| ≤ δ * e1 := by
        have hfac : pRatio n (j * a) - e1 =
            (pRatio n (j * a) * Real.exp (((j * a : ℕ) : ℝ) / T) - 1) * e1 := by
          simp only [e1]; push_cast
          rw [sub_mul, one_mul, mul_assoc, ← Real.exp_add]
          have : (j : ℝ) * (a : ℝ) / T + -((j : ℝ) * (a : ℝ) / T) = 0 := add_neg_cancel _
          rw [this, Real.exp_zero, mul_one]
        rw [hfac, abs_mul, abs_of_pos he1_pos]
        exact mul_le_mul_of_nonneg_right ht1 he1_pos.le
      have hdiff2 : |pRatio n (k * b) - e2| ≤ δ * e2 := by
        have hfac : pRatio n (k * b) - e2 =
            (pRatio n (k * b) * Real.exp (((k * b : ℕ) : ℝ) / T) - 1) * e2 := by
          simp only [e2]; push_cast
          rw [sub_mul, one_mul, mul_assoc, ← Real.exp_add]
          have : (k : ℝ) * (b : ℝ) / T + -((k : ℝ) * (b : ℝ) / T) = 0 := add_neg_cancel _
          rw [this, Real.exp_zero, mul_one]
        rw [hfac, abs_mul, abs_of_pos he2_pos]
        exact mul_le_mul_of_nonneg_right ht2 he2_pos.le
      have hdiff12 : |pRatio n (j * a + k * b) - e1 * e2| ≤ δ * (e1 * e2) := by
        have he12 : e1 * e2 = Real.exp (-(((j * a + k * b : ℕ) : ℝ) / T)) := by
          simp only [e1, e2, ← Real.exp_add]; congr 1; push_cast; ring
        have hfac : pRatio n (j * a + k * b) - e1 * e2 =
            (pRatio n (j * a + k * b) * Real.exp (((j * a + k * b : ℕ) : ℝ) / T) - 1) *
              (e1 * e2) := by
          rw [he12, sub_mul, one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel,
            Real.exp_zero, mul_one]
        rw [hfac, abs_mul, abs_of_pos (mul_pos he1_pos he2_pos)]
        exact mul_le_mul_of_nonneg_right ht12 (mul_pos he1_pos he2_pos).le
      have hp1_le : |pRatio n (j * a)| ≤ 2 * e1 := by
        have hp_nn : 0 ≤ pRatio n (j * a) := by unfold pRatio; positivity
        rw [abs_of_nonneg hp_nn]
        have h1 := (abs_le.mp hdiff1).2
        have h2 : δ * e1 ≤ 1 * e1 := mul_le_mul_of_nonneg_right hδ_le_one he1_pos.le
        linarith only [h1, h2]
      have hcov_small : |P2 a b - P1j a * P1k b| ≤ 4 * δ * (e1 * e2) := by
        rw [hP1j, hP1k, hP2]
        have hid : pRatio n (j * a + k * b) - pRatio n (j * a) * pRatio n (k * b) =
            (pRatio n (j * a + k * b) - e1 * e2) +
            (e1 - pRatio n (j * a)) * e2 +
            pRatio n (j * a) * (e2 - pRatio n (k * b)) := by ring
        rw [hid]
        have htri1 := abs_add_le ((pRatio n (j * a + k * b) - e1 * e2) +
          (e1 - pRatio n (j * a)) * e2) (pRatio n (j * a) * (e2 - pRatio n (k * b)))
        have htri2 := abs_add_le (pRatio n (j * a + k * b) - e1 * e2)
          ((e1 - pRatio n (j * a)) * e2)
        rw [abs_mul, abs_sub_comm e2] at htri1
        rw [abs_mul, abs_sub_comm e1, abs_of_pos he2_pos] at htri2
        have hb1 : |pRatio n (j * a) - e1| * e2 ≤ δ * (e1 * e2) := by
          have := mul_le_mul_of_nonneg_right hdiff1 he2_pos.le
          linarith only [this, show δ * e1 * e2 = δ * (e1 * e2) by ring]
        have hb2 : |pRatio n (j * a)| * |pRatio n (k * b) - e2| ≤ 2 * (δ * (e1 * e2)) := by
          have := mul_le_mul hp1_le hdiff2 (abs_nonneg _) (mul_nonneg (by norm_num) he1_pos.le)
          linarith only [this, show 2 * e1 * (δ * e2) = 2 * (δ * (e1 * e2)) by ring]
        linarith only [htri1, htri2, hdiff12, hb1, hb2,
          show 4 * δ * (e1 * e2) = 4 * (δ * (e1 * e2)) by ring]
      have hrem_nn : 0 ≤ (C₀ + C₀ ^ 2) * (A2 a * B1 b + A1 a * B2 b) :=
        mul_nonneg (by positivity)
          (add_nonneg (mul_nonneg (hA2_nn a) (hB1_nn b)) (mul_nonneg (hA1_nn a) (hB2_nn b)))
      calc |wj a| * |wk b| * |P2 a b - P1j a * P1k b|
          ≤ |wj a| * |wk b| * (4 * δ * (e1 * e2)) := by gcongr
        _ = 4 * δ * A1 a * B1 b := by simp only [A1, B1, e1, e2]; ring
        _ ≤ 4 * δ * A1 a * B1 b + (C₀ + C₀ ^ 2) * (A2 a * B1 b + A1 a * B2 b) :=
            le_add_of_nonneg_right hrem_nn
    · push Not at hsmall_ab
      have hP2_nn : 0 ≤ P2 a b := by
        dsimp only [P2]; split_ifs
        · unfold pRatio; positivity
        · exact le_rfl
      have hP1j_nn : 0 ≤ P1j a := by
        dsimp only [P1j]; split_ifs
        · unfold pRatio; positivity
        · exact le_rfl
      have hP1k_nn : 0 ≤ P1k b := by
        dsimp only [P1k]; split_ifs
        · unfold pRatio; positivity
        · exact le_rfl
      have hP2_le : P2 a b ≤ C₀ * (e1 * e2) := by
        dsimp only [P2]; split_ifs with hle
        · have hb := hle_n (j * a + k * b) hle
          have he12 : e1 * e2 = Real.exp (-((j * a + k * b : ℕ) : ℝ) / T) := by
            simp only [e1, e2, ← Real.exp_add]; congr 1; push_cast; ring
          rw [he12]; exact hb
        · exact mul_nonneg hC₀.le (mul_nonneg he1_pos.le he2_pos.le)
      have hP1j_le : P1j a ≤ C₀ * e1 := by
        dsimp only [P1j]; split_ifs with hle
        · have hb := hle_n (j * a) hle
          have he1' : e1 = Real.exp (-((j * a : ℕ) : ℝ) / T) := by
            simp only [e1]; congr 1; push_cast; ring
          rw [he1']; exact hb
        · exact mul_nonneg hC₀.le he1_pos.le
      have hP1k_le : P1k b ≤ C₀ * e2 := by
        dsimp only [P1k]; split_ifs with hle
        · have hb := hle_n (k * b) hle
          have he2' : e2 = Real.exp (-((k * b : ℕ) : ℝ) / T) := by
            simp only [e2]; congr 1; push_cast; ring
          rw [he2']; exact hb
        · exact mul_nonneg hC₀.le he2_pos.le
      have hcov_big : |P2 a b - P1j a * P1k b| ≤ (C₀ + C₀ ^ 2) * (e1 * e2) := by
        have hprod_le : P1j a * P1k b ≤ C₀ ^ 2 * (e1 * e2) := by
          calc P1j a * P1k b ≤ (C₀ * e1) * (C₀ * e2) :=
                mul_le_mul hP1j_le hP1k_le hP1k_nn (mul_nonneg hC₀.le he1_pos.le)
            _ = C₀ ^ 2 * (e1 * e2) := by ring
        have hprod_nn : 0 ≤ P1j a * P1k b := mul_nonneg hP1j_nn hP1k_nn
        have hC1 : 0 ≤ C₀ * (e1 * e2) := mul_nonneg hC₀.le (mul_nonneg he1_pos.le he2_pos.le)
        have hC2 : 0 ≤ C₀ ^ 2 * (e1 * e2) :=
          mul_nonneg (sq_nonneg C₀) (mul_nonneg he1_pos.le he2_pos.le)
        have hdist : (C₀ + C₀ ^ 2) * (e1 * e2) = C₀ * (e1 * e2) + C₀ ^ 2 * (e1 * e2) := by ring
        rw [hdist, abs_le]
        exact ⟨by linarith only [hP2_nn, hprod_le, hC1], by linarith only [hP2_le, hprod_nn, hC2]⟩
      have hor : 4 * T * H < (j : ℝ) * (a : ℝ) ∨ 4 * T * H < (k : ℝ) * (b : ℝ) := by
        by_contra hneither
        push Not at hneither
        linarith only [hsmall_ab, hneither.1, hneither.2]
      have hfirst_nn : 0 ≤ 4 * δ * A1 a * B1 b :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) (hA1_nn a)) (hB1_nn b)
      have hC_nn : 0 ≤ C₀ + C₀ ^ 2 := add_nonneg hC₀.le (sq_nonneg C₀)
      have hA1B1 : |wj a| * |wk b| * ((C₀ + C₀ ^ 2) * (e1 * e2)) =
          (C₀ + C₀ ^ 2) * (A1 a * B1 b) := by simp only [A1, B1, e1, e2]; ring
      rcases hor with hja | hkb
      · have hA2_eq : A2 a = A1 a := if_pos hja
        have h2nd_nn : 0 ≤ (C₀ + C₀ ^ 2) * (A1 a * B2 b) :=
          mul_nonneg hC_nn (mul_nonneg (hA1_nn a) (hB2_nn b))
        calc |wj a| * |wk b| * |P2 a b - P1j a * P1k b|
            ≤ |wj a| * |wk b| * ((C₀ + C₀ ^ 2) * (e1 * e2)) := by gcongr
          _ = (C₀ + C₀ ^ 2) * (A1 a * B1 b) := hA1B1
          _ ≤ 4 * δ * A1 a * B1 b + (C₀ + C₀ ^ 2) * (A2 a * B1 b + A1 a * B2 b) := by
              rw [hA2_eq, mul_add]
              linarith only [hfirst_nn, h2nd_nn]
      · have hB2_eq : B2 b = B1 b := if_pos hkb
        have h1st_nn : 0 ≤ (C₀ + C₀ ^ 2) * (A2 a * B1 b) :=
          mul_nonneg hC_nn (mul_nonneg (hA2_nn a) (hB1_nn b))
        calc |wj a| * |wk b| * |P2 a b - P1j a * P1k b|
            ≤ |wj a| * |wk b| * ((C₀ + C₀ ^ 2) * (e1 * e2)) := by gcongr
          _ = (C₀ + C₀ ^ 2) * (A1 a * B1 b) := hA1B1
          _ ≤ 4 * δ * A1 a * B1 b + (C₀ + C₀ ^ 2) * (A2 a * B1 b + A1 a * B2 b) := by
              rw [hB2_eq, mul_add]
              linarith only [hfirst_nn, h1st_nn]
  have hSj : ∑ a ∈ Finset.Icc 1 n, A1 a ≤ 10 * T / (j : ℝ) :=
    sum_abs_log_exp_le_of_le (by linarith) hj1 hjT
  have hSk : ∑ b ∈ Finset.Icc 1 n, B1 b ≤ 10 * T / (k : ℝ) :=
    sum_abs_log_exp_le_of_le (by linarith) hk1 hkT
  have hTj : ∑ a ∈ Finset.Icc 1 n, A2 a ≤ 10 / (j : ℝ) := by
    dsimp only [A2, A1]; rw [← Finset.sum_filter]
    exact sum_abs_log_exp_tail_le (by linarith) (by linarith) hj1 hjT
  have hTk : ∑ b ∈ Finset.Icc 1 n, B2 b ≤ 10 / (k : ℝ) := by
    dsimp only [B2, B1]; rw [← Finset.sum_filter]
    exact sum_abs_log_exp_tail_le (by linarith) (by linarith) hk1 hkT
  have hSj_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 n, A1 a := Finset.sum_nonneg fun a _ => hA1_nn a
  have hSk_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 n, B1 b := Finset.sum_nonneg fun b _ => hB1_nn b
  have hTj_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 n, A2 a := Finset.sum_nonneg fun a _ => hA2_nn a
  have hTk_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 n, B2 b := Finset.sum_nonneg fun b _ => hB2_nn b
  calc |∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          wj a * wk b * (P2 a b - P1j a * P1k b)|
      ≤ ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          |wj a| * |wk b| * |P2 a b - P1j a * P1k b| := htri_sum
    _ ≤ ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
          (4 * δ * A1 a * B1 b + (C₀ + C₀ ^ 2) * (A2 a * B1 b + A1 a * B2 b)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpt_cov a ha b hb
    _ = 4 * δ * (∑ a ∈ Finset.Icc 1 n, A1 a) * (∑ b ∈ Finset.Icc 1 n, B1 b) +
        (C₀ + C₀ ^ 2) * ((∑ a ∈ Finset.Icc 1 n, A2 a) * (∑ b ∈ Finset.Icc 1 n, B1 b) +
          (∑ a ∈ Finset.Icc 1 n, A1 a) * (∑ b ∈ Finset.Icc 1 n, B2 b)) :=
        double_sum_factor (Finset.Icc 1 n) (4 * δ) (C₀ + C₀ ^ 2) A1 A2 B1 B2
    _ ≤ 4 * δ * (10 * T / (j : ℝ)) * (10 * T / (k : ℝ)) +
        (C₀ + C₀ ^ 2) * ((10 / (j : ℝ)) * (10 * T / (k : ℝ)) +
          (10 * T / (j : ℝ)) * (10 / (k : ℝ))) := by gcongr
    _ = (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) / ((j : ℝ) * (k : ℝ)) := by ring

private lemma head_var_tendsto_zero
    (h_pos : ∀ n : ℕ, 0 < partCard n)
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_ge2 : ∀ (n j k a b : ℕ), 1 ≤ j → 1 ≤ k → j ≠ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k)).card =
        if j * a + k * b ≤ n then partCard (n - j * a - k * b) else 0)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε) :
    Tendsto (fun n : ℕ =>
      avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) /
        (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, N₀, hN₀⟩ := h_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / 3200)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ_bound : 1600 * δ ≤ ε / 2 := by
    have : δ ≤ ε / 3200 := min_le_right _ _
    linarith
  obtain ⟨N₁, hN₁⟩ := h_tendsto 8 (by norm_num) δ hδ_pos
  have h_ev : ∀ᶠ n : ℕ in atTop,
      N₀ ≤ n ∧ N₁ ≤ n ∧ 2 ≤ OMA.S_mo_84271.scale n ∧
      2 ≤ Real.log (OMA.S_mo_84271.scale n) ∧
      1 ≤ OMA.S_mo_84271.scale n / Real.log (OMA.S_mo_84271.scale n) ∧
      8 * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) ≤ (n : ℝ) ∧
      1392 * C₀ / (Real.log (OMA.S_mo_84271.scale n)) ^ 2 +
        800 * (C₀ + C₀ ^ 2) / OMA.S_mo_84271.scale n < ε / 2 := by
    have hrem : Tendsto (fun n : ℕ =>
        1392 * C₀ / (Real.log (OMA.S_mo_84271.scale n)) ^ 2 +
        800 * (C₀ + C₀ ^ 2) / OMA.S_mo_84271.scale n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ =>
          1392 * C₀ / (Real.log (OMA.S_mo_84271.scale n)) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_sq_log_scale
      have h2 : Tendsto (fun n : ℕ =>
          800 * (C₀ + C₀ ^ 2) / OMA.S_mo_84271.scale n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_scale
      simpa using h1.add h2
    have hrem_ev : ∀ᶠ n : ℕ in atTop,
        1392 * C₀ / (Real.log (OMA.S_mo_84271.scale n)) ^ 2 +
          800 * (C₀ + C₀ ^ 2) / OMA.S_mo_84271.scale n < ε / 2 :=
      hrem.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop N₁,
      tendsto_scale.eventually_ge_atTop 2, tendsto_log_scale.eventually_ge_atTop 2,
      eventually_scale_div_log_ge_one, eventually_mul_scale_log_le 8 (by norm_num),
      hrem_ev] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn0, hn1, hT, hH, hTH, h8TH, hsmall⟩ := hN n hn
  rw [Real.dist_eq, sub_zero]
  set T : ℝ := OMA.S_mo_84271.scale n
  set H : ℝ := Real.log T
  set K : ℕ := cutK n
  have hT_pos : 0 < T := by linarith
  have hH_pos : 0 < H := by linarith
  have hK_le_T : (K : ℝ) ≤ T :=
    (Nat.floor_le (by positivity)).trans (div_le_self hT_pos.le (by linarith))
  have hharm_le : (harmonic K : ℝ) ≤ 2 * H := by
    have h1 : (harmonic K : ℝ) ≤ 1 + Real.log (T / H) :=
      harmonic_floor_le_one_add_log (T / H) hTH
    have h2 : Real.log (T / H) = H - Real.log H := Real.log_div hT_pos.ne' hH_pos.ne'
    have h3 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    linarith
  have hvar_nn : 0 ≤ avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) / (T * H) ^ 2 :=
    div_nonneg (avg_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  rw [abs_of_nonneg hvar_nn]
  have hvar_decomp : avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) ≤
      (∑ j ∈ Finset.Icc 1 K, avg n (fun p => (xTerm n j p) ^ 2)) +
      ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ (Finset.Icc 1 K).erase j,
        |avg n (fun p => xTerm n j p * xTerm n k p) - avg n (xTerm n j) * avg n (xTerm n k)| := by
    rw [variance_eq (h_pos n)]
    have hsq1 : avg n (fun p => (headTerm n p) ^ 2) =
        ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K,
          avg n (fun p => xTerm n j p * xTerm n k p) := by
      have hfun : (fun p : Nat.Partition n => (headTerm n p) ^ 2) =
          fun p => ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K, xTerm n j p * xTerm n k p := by
        ext p; unfold headTerm; rw [sq, Finset.sum_mul_sum]
      rw [hfun, avg_sum]
      exact Finset.sum_congr rfl fun j _ => avg_sum n _ _
    have hsq2 : (avg n (headTerm n)) ^ 2 =
        ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K,
          avg n (xTerm n j) * avg n (xTerm n k) := by
      unfold headTerm; rw [avg_sum, sq, Finset.sum_mul_sum]
    rw [hsq1, hsq2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hj]
    refine add_le_add ?_ (Finset.sum_le_sum fun k _ => le_abs_self _)
    have hdiag : avg n (fun p => xTerm n j p * xTerm n j p) =
        avg n (fun p => (xTerm n j p) ^ 2) := by
      congr 1; ext p; rw [sq]
    rw [hdiag]
    nlinarith [sq_nonneg (avg n (xTerm n j))]
  have hdiag_bound : ∑ j ∈ Finset.Icc 1 K, avg n (fun p => (xTerm n j p) ^ 2) ≤
      1392 * C₀ * T ^ 2 := by
    calc ∑ j ∈ Finset.Icc 1 K, avg n (fun p => (xTerm n j p) ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 K, 696 * C₀ * (T / (j : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjT : (j : ℝ) ≤ T := (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans hK_le_T
          exact avg_xTerm_sq_le h_ge hC₀ (by linarith) (hN₀ n hn0) hj1 hjT
      _ = 696 * C₀ * T ^ 2 * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / ((j : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 696 * C₀ * T ^ 2 * 2 := by gcongr; exact sum_inv_sq_le K
      _ = 1392 * C₀ * T ^ 2 := by ring
  have hoff_bound : ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ (Finset.Icc 1 K).erase j,
      |avg n (fun p => xTerm n j p * xTerm n k p) - avg n (xTerm n j) * avg n (xTerm n k)| ≤
      (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) * (2 * H) ^ 2 := by
    calc ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ (Finset.Icc 1 K).erase j,
          |avg n (fun p => xTerm n j p * xTerm n k p) - avg n (xTerm n j) * avg n (xTerm n k)|
        ≤ ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ (Finset.Icc 1 K).erase j,
          (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) / ((j : ℝ) * (k : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk_icc : k ∈ Finset.Icc 1 K := (Finset.mem_erase.mp hk).2
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
          have hjT : (j : ℝ) ≤ T := (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans hK_le_T
          have hkT : (k : ℝ) ≤ T := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk_icc).2).trans hK_le_T
          exact off_diag_pair_bound h_ge h_ge2 hC₀ hδ_pos hδ_le_one hT hH h8TH
            (hN₀ n hn0) (hN₁ n hn1) hj1 hk1 hkj.symm hjT hkT
      _ ≤ ∑ j ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K,
          (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) / ((j : ℝ) * (k : ℝ)) := by
          refine Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by
              positivity
      _ = (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) *
            ((∑ j ∈ Finset.Icc 1 K, ((j : ℝ)⁻¹)) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ)⁻¹))) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) * (harmonic K : ℝ) ^ 2 := by
          rw [harmonic_eq_sum_Icc]; push_cast; ring
      _ ≤ (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) * (2 * H) ^ 2 := by
          gcongr
          exact harmonic_cast_nonneg K
  calc avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) / (T * H) ^ 2
      ≤ (1392 * C₀ * T ^ 2 + (400 * δ * T ^ 2 + 200 * (C₀ + C₀ ^ 2) * T) * (2 * H) ^ 2) /
          (T * H) ^ 2 := by
        gcongr; linarith
    _ = 1600 * δ + (1392 * C₀ / H ^ 2 + 800 * (C₀ + C₀ ^ 2) / T) := by
        field_simp [hT_pos.ne', hH_pos.ne']; ring
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma delta_tendsto_prob
    (h_pos : ∀ n : ℕ, 0 < partCard n)
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_ge2 : ∀ (n j k a b : ℕ), 1 ≤ j → 1 ≤ k → j ≠ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k)).card =
        if j * a + k * b ≤ n then partCard (n - j * a - k * b) else 0)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤
        C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) *
          Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
        ε < |deltaTerm n p / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) +
          Real.eulerMascheroniConstant|)).card : ℝ) / (partCard n : ℝ))
      atTop (𝓝 0) := by
  have hA := tail_avg_abs_tendsto_zero h_ge h_le
  have hB := head_avg_tendsto_neg_gamma h_ge h_le h_tendsto
  have hC := head_var_tendsto_zero h_pos h_ge h_ge2 h_le h_tendsto
  have h_upper : Tendsto (fun n : ℕ =>
      (16 / ε ^ 2) * (avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) /
        (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) ^ 2) +
      (2 / ε) * (avg n (fun p => |tailTerm n p|) /
        (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n))))
      atTop (𝓝 0) := by
    simpa using (hC.const_mul (16 / ε ^ 2)).add (hA.const_mul (2 / ε))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h_upper
  have hB_close : ∀ᶠ n : ℕ in atTop,
      |avg n (headTerm n) / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) +
        Real.eulerMascheroniConstant| ≤ ε / 4 := by
    rw [Metric.tendsto_atTop] at hB
    obtain ⟨N, hN⟩ := hB (ε / 4) (by positivity)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have := hN n hn
    rw [Real.dist_eq, sub_neg_eq_add] at this
    exact this.le
  filter_upwards [tendsto_scale.eventually_ge_atTop 2, tendsto_log_scale.eventually_ge_atTop 2,
    hB_close] with n hT hH hmean
  classical
  set T : ℝ := OMA.S_mo_84271.scale n
  set H : ℝ := Real.log T
  have hT_pos : 0 < T := by linarith
  have hH_pos : 0 < H := by linarith
  have hTH_pos : 0 < T * H := mul_pos hT_pos hH_pos
  have hK_le_n : cutK n ≤ n := by
    have h1 : T / H ≤ (n : ℝ) := (div_le_self hT_pos.le (by linarith)).trans (scale_le_nat n)
    exact Nat.floor_le_of_le h1
  set E := (Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    ε < |deltaTerm n p / (T * H) + Real.eulerMascheroniConstant|)
  set E1 := (Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    (ε / 4) * (T * H) < |headTerm n p - avg n (headTerm n)|)
  set E2 := (Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    (ε / 2) * (T * H) < |tailTerm n p|)
  have hsub : E ⊆ E1 ∪ E2 := by
    intro p hp
    simp only [E, E1, E2, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hp ⊢
    by_contra hneither
    push Not at hneither
    obtain ⟨h1, h2⟩ := hneither
    have h1' : |headTerm n p - avg n (headTerm n)| / (T * H) ≤ ε / 4 :=
      (div_le_iff₀ hTH_pos).mpr h1
    have h2' : |tailTerm n p| / (T * H) ≤ ε / 2 :=
      (div_le_iff₀ hTH_pos).mpr h2
    have hdecomp : deltaTerm n p / (T * H) + Real.eulerMascheroniConstant =
        (headTerm n p - avg n (headTerm n)) / (T * H) +
        (avg n (headTerm n) / (T * H) + Real.eulerMascheroniConstant) +
        tailTerm n p / (T * H) := by
      rw [deltaTerm_eq_head_add_tail hK_le_n p]; ring
    have htri : |deltaTerm n p / (T * H) + Real.eulerMascheroniConstant| ≤
        |headTerm n p - avg n (headTerm n)| / (T * H) +
        |avg n (headTerm n) / (T * H) + Real.eulerMascheroniConstant| +
        |tailTerm n p| / (T * H) := by
      rw [hdecomp]
      have ha1 := abs_add_le ((headTerm n p - avg n (headTerm n)) / (T * H) +
        (avg n (headTerm n) / (T * H) + Real.eulerMascheroniConstant)) (tailTerm n p / (T * H))
      have ha2 := abs_add_le ((headTerm n p - avg n (headTerm n)) / (T * H))
        (avg n (headTerm n) / (T * H) + Real.eulerMascheroniConstant)
      rw [abs_div, abs_of_pos hTH_pos] at ha1
      rw [abs_div, abs_of_pos hTH_pos] at ha2
      linarith
    linarith
  have hcard : (E.card : ℝ) / (partCard n : ℝ) ≤
      (E1.card : ℝ) / (partCard n : ℝ) + (E2.card : ℝ) / (partCard n : ℝ) := by
    have hle : E.card ≤ E1.card + E2.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le E1 E2)
    have hle_r : (E.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast hle
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle_r (Nat.cast_nonneg _)
  have hcheb : (E1.card : ℝ) / (partCard n : ℝ) ≤
      (16 / ε ^ 2) * (avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) / (T * H) ^ 2) := by
    have h1 := chebyshev_le (h_pos n) (headTerm n) (mul_pos (show 0 < ε / 4 by positivity) hTH_pos)
    have hEq : avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) /
        ((ε / 4) * (T * H)) ^ 2 =
        (16 / ε ^ 2) * (avg n (fun p => (headTerm n p - avg n (headTerm n)) ^ 2) / (T * H) ^ 2) := by
      field_simp [hε.ne', hTH_pos.ne']; ring
    linarith
  have hmark : (E2.card : ℝ) / (partCard n : ℝ) ≤
      (2 / ε) * (avg n (fun p => |tailTerm n p|) / (T * H)) := by
    have h1 := markov_le (h_pos n) (fun p => abs_nonneg (tailTerm n p))
      (mul_pos (show 0 < ε / 2 by positivity) hTH_pos)
    have hEq : avg n (fun p => |tailTerm n p|) / ((ε / 2) * (T * H)) =
        (2 / ε) * (avg n (fun p => |tailTerm n p|) / (T * H)) := by
      field_simp [hε.ne', hTH_pos.ne']
    linarith
  have hE_eq : (((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
      ε < |deltaTerm n p / (T * H) + Real.eulerMascheroniConstant|)).card : ℝ) = (E.card : ℝ) := by
    congr 2
  rw [hE_eq]
  linarith

/-! ### Section 6: Rewriting `cdf` and Slutsky's theorem (`main_from_parts`) -/

private def statPart (n : ℕ) (p : Nat.Partition n) : ℝ :=
  ((p.parts.card : ℝ) - OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) /
      OMA.S_mo_84271.scale n +
    deltaTerm n p / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n))

private lemma cdf_eq_partition_filter
    (h_equiv : ∀ n : ℕ, OMA.S_mo_84271.Classes n ≃ Nat.Partition n)
    (h_log : ∀ (n : ℕ) (c : OMA.S_mo_84271.Classes n),
      Real.log ((n.factorial : ℝ) / (OMA.S_mo_84271.classSize c : ℝ)) =
        logCentralizer n (h_equiv n c))
    (h_decomp : ∀ (n : ℕ), 2 ≤ n → ∀ (p : Nat.Partition n),
      logCentralizer n p =
        (p.parts.card : ℝ) * Real.log (OMA.S_mo_84271.scale n) + deltaTerm n p)
    {n : ℕ} (hn : 2 ≤ n) (hT : 1 < OMA.S_mo_84271.scale n) (x : ℝ)
    [DecidablePred (fun p : Nat.Partition n => statPart n p ≤ x)] :
    OMA.S_mo_84271.cdf n x =
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => statPart n p ≤ x)).card : ℝ) /
        (partCard n : ℝ) := by
  have hT_pos : 0 < OMA.S_mo_84271.scale n := by linarith
  have hH_pos : 0 < Real.log (OMA.S_mo_84271.scale n) := Real.log_pos hT
  have hstat : ∀ c : OMA.S_mo_84271.Classes n,
      OMA.S_mo_84271.statistic c = statPart n (h_equiv n c) := by
    intro c
    unfold OMA.S_mo_84271.statistic statPart
    rw [h_log n c, h_decomp n hn (h_equiv n c)]
    field_simp [hT_pos.ne', hH_pos.ne']
    ring
  have e : {c : OMA.S_mo_84271.Classes n // OMA.S_mo_84271.statistic c ≤ x} ≃
      {p : Nat.Partition n // statPart n p ≤ x} :=
    Equiv.subtypeEquiv (h_equiv n) fun c => by rw [hstat c]
  unfold OMA.S_mo_84271.cdf partCard
  rw [Nat.card_congr e, Nat.card_congr (h_equiv n),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem main_from_parts
    (h_pos : ∀ n : ℕ, 0 < partCard n)
    (h_equiv : ∀ n : ℕ, OMA.S_mo_84271.Classes n ≃ Nat.Partition n)
    (h_log : ∀ (n : ℕ) (c : OMA.S_mo_84271.Classes n),
      Real.log ((n.factorial : ℝ) / (OMA.S_mo_84271.classSize c : ℝ)) = logCentralizer n (h_equiv n c))
    (h_decomp : ∀ (n : ℕ), 2 ≤ n → ∀ (p : Nat.Partition n),
      logCentralizer n p = (p.parts.card : ℝ) * Real.log (OMA.S_mo_84271.scale n) + deltaTerm n p)
    (h_ge : ∀ (n k a : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count k)).card =
        if k * a ≤ n then partCard (n - k * a) else 0)
    (h_ge2 : ∀ (n j k a b : ℕ), 1 ≤ j → 1 ≤ k → j ≠ k →
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => a ≤ p.parts.count j ∧ b ≤ p.parts.count k)).card =
        if j * a + k * b ≤ n then partCard (n - j * a - k * b) else 0)
    (h_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (partCard (n - m) : ℝ) / (partCard n : ℝ) ≤ C₀ * Real.exp (-(m : ℝ) / OMA.S_mo_84271.scale n))
    (h_tendsto : ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m ≤ n,
      (m : ℝ) ≤ A * OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) →
        |(partCard (n - m) : ℝ) / (partCard n : ℝ) * Real.exp ((m : ℝ) / OMA.S_mo_84271.scale n) - 1| ≤ ε)
    (h_el : ∀ y : ℝ, Filter.Tendsto
      (fun n : ℕ =>
        (((Finset.univ : Finset (Nat.Partition n)).filter
          (fun p => (p.parts.card : ℝ) ≤ OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) + y * OMA.S_mo_84271.scale n)).card : ℝ)
        / (partCard n : ℝ))
      Filter.atTop (𝓝 (Real.exp (-Real.exp (-y))))) :
    ∀ x : ℝ, Filter.Tendsto (fun n : ℕ => OMA.S_mo_84271.cdf n x) Filter.atTop
      (𝓝 (Real.exp (-Real.exp (-(x + Real.eulerMascheroniConstant))))) := by
  intro x
  set γ : ℝ := Real.eulerMascheroniConstant
  set G : ℝ → ℝ := fun y => Real.exp (-Real.exp (-y))
  have hG_cont : Continuous G := by
    unfold G
    fun_prop
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_at := (Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := x + γ))) (η / 2)
    (by positivity)
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := hcont_at
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_lt : δ' < δ := by dsimp only [δ']; linarith
  have hG_hi : |G (x + γ + δ') - G (x + γ)| < η / 2 := by
    have h := hδ_cont (show dist (x + γ + δ') (x + γ) < δ by
      rw [Real.dist_eq]
      have : x + γ + δ' - (x + γ) = δ' := by ring
      rw [this, abs_of_pos hδ'_pos]; exact hδ'_lt)
    rwa [Real.dist_eq] at h
  have hG_lo : |G (x + γ - δ') - G (x + γ)| < η / 2 := by
    have h := hδ_cont (show dist (x + γ - δ') (x + γ) < δ by
      rw [Real.dist_eq]
      have : x + γ - δ' - (x + γ) = -δ' := by ring
      rw [this, abs_neg, abs_of_pos hδ'_pos]; exact hδ'_lt)
    rwa [Real.dist_eq] at h
  have hEL_hi := h_el (x + γ + δ')
  have hEL_lo := h_el (x + γ - δ')
  have hProb := delta_tendsto_prob h_pos h_ge h_ge2 h_le h_tendsto hδ'_pos
  have h_hi_lim : Tendsto (fun n : ℕ =>
      (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => (p.parts.card : ℝ) ≤ OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) +
          (x + γ + δ') * OMA.S_mo_84271.scale n)).card : ℝ) / (partCard n : ℝ) +
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
        δ' < |deltaTerm n p / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) +
          γ|)).card : ℝ) / (partCard n : ℝ))
      atTop (𝓝 (G (x + γ + δ'))) := by
    simpa [G, γ] using hEL_hi.add hProb
  have h_lo_lim : Tendsto (fun n : ℕ =>
      (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => (p.parts.card : ℝ) ≤ OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) +
          (x + γ - δ') * OMA.S_mo_84271.scale n)).card : ℝ) / (partCard n : ℝ) -
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
        δ' < |deltaTerm n p / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) +
          γ|)).card : ℝ) / (partCard n : ℝ))
      atTop (𝓝 (G (x + γ - δ'))) := by
    simpa [G, γ] using hEL_lo.sub hProb
  have h_hi_ev : ∀ᶠ n : ℕ in atTop,
      (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => (p.parts.card : ℝ) ≤ OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) +
          (x + γ + δ') * OMA.S_mo_84271.scale n)).card : ℝ) / (partCard n : ℝ) +
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
        δ' < |deltaTerm n p / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) +
          γ|)).card : ℝ) / (partCard n : ℝ) < G (x + γ + δ') + η / 2 :=
    h_hi_lim.eventually (gt_mem_nhds (by linarith))
  have h_lo_ev : ∀ᶠ n : ℕ in atTop,
      G (x + γ - δ') - η / 2 <
      (((Finset.univ : Finset (Nat.Partition n)).filter
        (fun p => (p.parts.card : ℝ) ≤ OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n) +
          (x + γ - δ') * OMA.S_mo_84271.scale n)).card : ℝ) / (partCard n : ℝ) -
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
        δ' < |deltaTerm n p / (OMA.S_mo_84271.scale n * Real.log (OMA.S_mo_84271.scale n)) +
          γ|)).card : ℝ) / (partCard n : ℝ) :=
    h_lo_lim.eventually (lt_mem_nhds (by linarith))
  have h_ev : ∀ᶠ n : ℕ in atTop, |OMA.S_mo_84271.cdf n x - G (x + γ)| < η := by
    filter_upwards [eventually_ge_atTop 2, tendsto_scale.eventually_gt_atTop 1,
      h_hi_ev, h_lo_ev] with n hn hT hhi hlo
    classical
    set T : ℝ := OMA.S_mo_84271.scale n
    set H : ℝ := Real.log T
    have hT_pos : 0 < T := by linarith
    rw [cdf_eq_partition_filter h_equiv h_log h_decomp hn hT x]
    set S_cdf := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => statPart n p ≤ x)
    set S_hi := (Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => (p.parts.card : ℝ) ≤ T * H + (x + γ + δ') * T)
    set S_lo := (Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => (p.parts.card : ℝ) ≤ T * H + (x + γ - δ') * T)
    set S_err := (Finset.univ : Finset (Nat.Partition n)).filter
      (fun p => δ' < |deltaTerm n p / (T * H) + γ|)
    have hsub_hi : S_cdf ⊆ S_hi ∪ S_err := by
      intro p hp
      simp only [S_cdf, S_hi, S_err, Finset.mem_filter, Finset.mem_union,
        Finset.mem_univ, true_and] at hp ⊢
      have hp' : ((p.parts.card : ℝ) - T * H) / T + deltaTerm n p / (T * H) ≤ x := hp
      by_cases herr : δ' < |deltaTerm n p / (T * H) + γ|
      · exact Or.inr herr
      · left
        push Not at herr
        have hdelta : -(deltaTerm n p / (T * H)) ≤ γ + δ' := by
          linarith [(abs_le.mp herr).1]
        have hL : ((p.parts.card : ℝ) - T * H) / T ≤ x + γ + δ' := by linarith
        have hL' := (div_le_iff₀ hT_pos).mp hL
        linarith
    have hsub_lo : S_lo ⊆ S_cdf ∪ S_err := by
      intro p hp
      simp only [S_cdf, S_lo, S_err, Finset.mem_filter, Finset.mem_union,
        Finset.mem_univ, true_and] at hp ⊢
      by_cases herr : δ' < |deltaTerm n p / (T * H) + γ|
      · exact Or.inr herr
      · left
        push Not at herr
        have hdelta : deltaTerm n p / (T * H) ≤ δ' - γ := by
          linarith [(abs_le.mp herr).2]
        have hL : ((p.parts.card : ℝ) - T * H) / T ≤ x + γ - δ' := by
          rw [div_le_iff₀ hT_pos]; linarith
        change ((p.parts.card : ℝ) - T * H) / T + deltaTerm n p / (T * H) ≤ x
        linarith
    have hcdf_le : (S_cdf.card : ℝ) / (partCard n : ℝ) ≤
        (S_hi.card : ℝ) / (partCard n : ℝ) + (S_err.card : ℝ) / (partCard n : ℝ) := by
      have h1 : (S_cdf.card : ℝ) ≤ (S_hi.card : ℝ) + (S_err.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_hi).trans (Finset.card_union_le S_hi S_err)
      rw [← add_div]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hlo_le : (S_lo.card : ℝ) / (partCard n : ℝ) - (S_err.card : ℝ) / (partCard n : ℝ) ≤
        (S_cdf.card : ℝ) / (partCard n : ℝ) := by
      have h1 : (S_lo.card : ℝ) ≤ (S_cdf.card : ℝ) + (S_err.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_lo).trans (Finset.card_union_le S_cdf S_err)
      have h2 := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (partCard n))
      rw [add_div] at h2
      linarith
    have hhi_lt : (S_cdf.card : ℝ) / (partCard n : ℝ) < G (x + γ) + η := by
      linarith [(abs_lt.mp hG_hi).2]
    have hlo_lt : G (x + γ) - η < (S_cdf.card : ℝ) / (partCard n : ℝ) := by
      linarith [(abs_lt.mp hG_lo).1]
    rw [abs_lt]
    constructor <;> linarith
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N, hN⟩ := h_ev
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn⟩

end Part4

end
end MO84271

theorem OMA.solution : type_of% @OMA.S_mo_84271.main :=
  MO84271.Part4.main_from_parts
    MO84271.Part1.partCard_pos
    MO84271.Part1.conjClassesEquivPartition
    MO84271.Part1.log_centralizer_eq
    MO84271.Part1.logCentralizer_eq_parts_add_delta
    MO84271.Part1.card_count_ge
    MO84271.Part1.card_count_ge_two
    MO84271.Part2.partition_ratio_le
    MO84271.Part2.partition_ratio_tendsto
    (MO84271.Part3.erdos_lehner
      MO84271.Part1.card_parts_subset
      MO84271.Part1.card_parts_card_le_eq
      MO84271.Part2.partition_ratio_le
      MO84271.Part2.partition_ratio_tendsto)
