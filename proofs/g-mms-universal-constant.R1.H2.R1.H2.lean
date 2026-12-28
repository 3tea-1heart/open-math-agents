import OMAReductions.R_g_mms_universal_constant_R1_H2_R1
import Mathlib

-- Step g-mms-universal-constant.R1.H2.R1.H2: hypothesis H2 of reduction g-mms-universal-constant.R1.H2.R1
-- Credit: @minimumnz

/-!
Four-agent normalized ordered case of the maximin-share problem.
The divider offers one piece per remaining agent. A Hall matching outside
a maximum-deficiency set ensures that each unmatched agent values each
allocated piece below 4/5. At three agents the fourth and fifth good bound
controls the overshoot when filling three bins. No bound for arbitrary n
is assumed or proved here.
-/

open Finset
open OMA.S_g_mms_universal_constant

/-- Remove a set of maximum Hall deficiency. Its complement can be
matched entirely outside the removed agents' acceptable items. -/
private theorem select_team (A : Finset (Fin 4)) (r : Fin 4 → Fin 4 → Prop) (d : Fin 4)
    (hd : d ∈ A) (hall : ∀ j ∈ A, r d j) :
    ∃ M : Finset (Fin 4), M ⊆ A ∧ M.Nonempty ∧
      ∃ f : Fin 4 → Fin 4, Set.InjOn f M ∧
        (∀ i ∈ M, f i ∈ A ∧ r i (f i)) ∧
        ∀ i ∈ A \ M, ∀ j ∈ M, ¬ r i (f j) := by
  classical
  let R (i : Fin 4) := A.filter (r i)
  let N (S : Finset (Fin 4)) := S.biUnion R
  let gap (S : Finset (Fin 4)) : ℤ := (S.card : ℤ) - (N S).card
  obtain ⟨D, hDA, hdD, hmax⟩ :
      ∃ D : Finset (Fin 4), D ⊆ A ∧ d ∉ D ∧ ∀ S ⊆ A, gap S ≤ gap D := by
    obtain ⟨D, hD, h⟩ := exists_max_image A.powerset gap
      ⟨∅, mem_powerset.mpr (empty_subset A)⟩
    by_cases hmem : d ∈ D
    · have hN : A ⊆ N D := by
        intro j hj
        exact mem_biUnion.mpr ⟨d, hmem, mem_filter.mpr ⟨hj, hall j hj⟩⟩
      have hsize := (card_le_card (mem_powerset.mp hD)).trans (card_le_card hN)
      refine ⟨∅, empty_subset _, notMem_empty _, fun S hS => ?_⟩
      apply (h S (mem_powerset.mpr hS)).trans
      have hz : gap ∅ = 0 := by simp [gap, N]
      rw [hz]
      exact sub_nonpos.mpr (Int.ofNat_le.mpr hsize)
    · exact ⟨D, mem_powerset.mp hD, hmem, fun S hS => h S (mem_powerset.mpr hS)⟩
  let M := A \ D
  let jobs (i : M) := R i.val \ N D
  have hHall (S : Finset M) : S.card ≤ (S.biUnion jobs).card := by
    let T := S.image (fun i : M => i.val)
    have hT : T ⊆ A \ D := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact j.property
    have hdis : Disjoint T D := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hT hi)).2
    have hcard : T.card = S.card := card_image_of_injective S Subtype.val_injective
    have hgap := hmax (T ∪ D) (union_subset (hT.trans sdiff_subset) hDA)
    have hsub : N (T ∪ D) ⊆ S.biUnion jobs ∪ N D := by
      intro j hj
      by_cases hjD : j ∈ N D
      · exact mem_union_right _ hjD
      obtain ⟨i, hi, hij⟩ := mem_biUnion.mp hj
      rcases mem_union.mp hi with hiT | hiD
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hiT
        exact mem_union_left _ (mem_biUnion.mpr ⟨k, hk, mem_sdiff.mpr ⟨hij, hjD⟩⟩)
      · exact (hjD (mem_biUnion.mpr ⟨i, hiD, hij⟩)).elim
    have hsize := (card_le_card hsub).trans (card_union_le _ _)
    unfold gap at hgap
    rw [card_union_of_disjoint hdis, hcard] at hgap
    omega
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' jobs).mp hHall
  let f (i : Fin 4) := if h : i ∈ M then g ⟨i, h⟩ else d
  have hf (i : Fin 4) (hi : i ∈ M) : f i = g ⟨i, hi⟩ := dif_pos hi
  refine ⟨M, sdiff_subset, ⟨d, mem_sdiff.mpr ⟨hd, hdD⟩⟩, f, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [hf i hi, hf j hj] at h
    exact congrArg Subtype.val (hg h)
  · intro i hi
    rw [hf i hi]
    exact mem_filter.mp (mem_sdiff.mp (hmem ⟨i, hi⟩)).1
  · intro i hi j hj hij
    obtain ⟨hiA, hiM⟩ := mem_sdiff.mp hi
    have hiD : i ∈ D := by
      by_contra h
      exact hiM (mem_sdiff.mpr ⟨hiA, h⟩)
    rw [hf j hj] at hij
    obtain ⟨hjob, havoid⟩ := mem_sdiff.mp (hmem ⟨j, hj⟩)
    exact havoid (mem_biUnion.mpr ⟨i, hiD, mem_filter.mpr ⟨(mem_filter.mp hjob).1, hij⟩⟩)

private theorem cut_three_fill {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (htot : (16/5:ℝ) ≤ ∑ g ∈ S, v g) (d e : ℝ)
    (hd : d < 2/5) (he : e + d ≤ 8/5) (hde : 4/5 + d ≤ e)
    (R : Finset (Fin m)) (W : Fin 3 → Finset (Fin m))
    (hsub : ∀ i, W i ⊆ S)
    (hdis : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hcap : ∀ i, (∑ g ∈ W i, v g) ≤ if i = 2 then e else 4/5+d)
    (hR : ∀ x ∈ R, x ∈ S ∧ v x ≤ d ∧ ∀ i, x ∉ W i)
    (hcov : ∀ x ∈ S, x ∈ R ∨ ∃ i, x ∈ W i) :
    ∃ B : Fin 3 → Finset (Fin m), (∀ i, B i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  classical
  induction R using Finset.induction_on generalizing W with
  | empty =>
    refine ⟨W, hsub, hdis, ?_⟩
    have hS : S = univ.biUnion W := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and]
      exact ⟨fun hx => (hcov x hx).resolve_left (notMem_empty x),
        fun ⟨i, hi⟩ => hsub i hi⟩
    rw [hS, sum_biUnion (fun i _ j _ hij => hdis i j hij)] at htot
    rw [Fin.sum_univ_three] at htot
    have h0 := hcap 0
    have h1 := hcap 1
    have h2 := hcap 2
    rw [if_neg (by decide : (0 : Fin 3) ≠ 2)] at h0
    rw [if_neg (by decide : (1 : Fin 3) ≠ 2)] at h1
    rw [if_pos rfl] at h2
    intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> linarith
  | @insert x R hx ih =>
    by_cases hf : ∀ i, (4/5:ℝ) ≤ ∑ g ∈ W i, v g
    · exact ⟨W, hsub, hdis, hf⟩
    push Not at hf
    obtain ⟨k, hk⟩ := hf
    obtain ⟨hxs, hxd, hxw⟩ := hR x (mem_insert_self _ _)
    let U := fun i => if i = k then insert x (W i) else W i
    refine ih U ?_ ?_ ?_ ?_ ?_
    · intro i
      unfold U
      split
      · exact insert_subset hxs (hsub i)
      · exact hsub i
    · intro i j hij
      have h := hdis i j hij
      by_cases hi : i = k
      · have hj : j ≠ k := by exact fun h' => hij (hi.trans h'.symm)
        simp only [U, if_pos hi, if_neg hj]
        exact disjoint_insert_left.mpr ⟨hxw j, h⟩
      · by_cases hj : j = k
        · simp only [U, if_neg hi, if_pos hj]
          exact disjoint_insert_right.mpr ⟨hxw i, h⟩
        · simpa only [U, if_neg hi, if_neg hj] using h
    · intro i
      by_cases hi : i = k
      · subst i
        simp only [U, if_pos rfl, sum_insert (hxw k)]
        split <;> linarith
      · simpa only [U, if_neg hi] using hcap i
    · intro y hy
      obtain ⟨hys, hyd, hyw⟩ := hR y (mem_insert_of_mem hy)
      have hyx : y ≠ x := fun heq => hx (heq ▸ hy)
      refine ⟨hys, hyd, fun i => ?_⟩
      unfold U
      split <;> simp [hyx, hyw]
    · intro y hy
      rcases hcov y hy with hy' | ⟨i, hi⟩
      · rcases mem_insert.mp hy' with rfl | h
        · exact Or.inr ⟨k, by simp [U]⟩
        · exact Or.inl h
      · right
        exact ⟨i, by unfold U; split <;> simp [hi]⟩

private theorem cut_three {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hlt : ∀ g, v g < 4/5)
    (hpair : ∀ hm : 5 ≤ m, v ⟨3, by omega⟩ + v ⟨4, by omega⟩ < 4/5)
    (htot : (16/5:ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ B : Fin 3 → Finset (Fin m), (∀ i, B i ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ i, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  classical
  have hm : 5 ≤ m := by
    by_contra h
    have hs : S.Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at htot
      norm_num at htot
    have hsum : (∑ g ∈ S, v g) < ∑ _g ∈ S, (4/5:ℝ) :=
      sum_lt_sum_of_nonempty hs (fun g _ => hlt g)
    have hs4 : S.card ≤ 4 := by
      have hc := card_le_univ S
      rw [Fintype.card_fin] at hc
      omega
    have hc : (S.card : ℝ) ≤ 4 := by exact_mod_cast hs4
    rw [sum_const, nsmul_eq_mul] at hsum
    linarith
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let c : Fin m := ⟨2, by omega⟩
  let f : Fin m := ⟨3, by omega⟩
  let z : Fin m := ⟨4, by omega⟩
  have hpair' : v f + v z < 4/5 := hpair hm
  have hd : v z < 2/5 := by linarith [hanti (show f ≤ z by simp [f, z, Fin.le_def])]
  let e := max (4/5 + v z) (v c + v f)
  have he : e + v z ≤ 8/5 := by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hlt c])
  let P : Fin 3 → Finset (Fin m) := ![{a}, {b}, {c, f}]
  let R := S.filter (fun x => 4 ≤ x.val)
  refine cut_three_fill v S htot (v z) e hd he (le_max_left _ _) R
    (fun i => S ∩ P i) (fun _ => inter_subset_left) ?_ ?_ ?_ ?_
  · intro i j hij
    apply Disjoint.mono (inter_subset_right : S ∩ P i ⊆ P i) inter_subset_right
    fin_cases i <;> fin_cases j <;>
      simp [P, a, b, c, f, Finset.disjoint_left, Fin.ext_iff] at hij ⊢ <;> omega
  · intro i
    refine (sum_le_sum_of_subset_of_nonneg (inter_subset_right : S ∩ P i ⊆ P i)
      (fun g _ _ => hnn g)).trans ?_
    have hcf : c ≠ f := by simp [c, f, Fin.ext_iff]
    fin_cases i
    · simp [P]; linarith [hlt a, hnn z]
    · simp [P]; linarith [hlt b, hnn z]
    · simp [P, hcf, e]
  · intro x hx
    obtain ⟨hxs, hx4⟩ := mem_filter.mp hx
    refine ⟨hxs, hanti (show z ≤ x from hx4), ?_⟩
    intro i
    fin_cases i <;> simp [P, a, b, c, f, Fin.ext_iff] <;> omega
  · intro x hx
    by_cases h : 4 ≤ x.val
    · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
    right
    have hcases : x = a ∨ x = b ∨ x = c ∨ x = f := by
      simp only [a, b, c, f, Fin.ext_iff]
      omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [P, hx]⟩
    · exact ⟨1, by simp [P, hx]⟩
    · exact ⟨2, by simp [P, hx]⟩
    · exact ⟨2, by simp [P, hx]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/g-mms-universal-constant.R1.H2.R1.H1.lean
-- Credit: @andreafulcheri
private theorem two_partition_greedy {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (_hnn : ∀ g ∈ S, 0 ≤ v g) (hlt : ∀ g ∈ S, v g < 4 / 5)
    (hsum : (12 / 5 : ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ X ⊆ S, (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g ∧ (4 / 5 : ℝ) ≤ ∑ g ∈ S \ X, v g := by
  let P : Finset (Finset (Fin m)) := S.powerset.filter (fun X => (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g)
  have hS : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by linarith⟩
  obtain ⟨X, hXP, hmin⟩ := exists_min_image P Finset.card ⟨S, hS⟩
  have hXS : X ⊆ S := mem_powerset.mp (mem_filter.mp hXP).1
  have hXge : (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g := (mem_filter.mp hXP).2
  have hXne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hXge
    norm_num at hXge
  obtain ⟨g, hg⟩ := hXne
  have herase_lt : ∑ x ∈ X.erase g, v x < 4 / 5 := by
    by_contra hge
    push Not at hge
    have hm : X.erase g ∈ P := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset g X).trans hXS), hge⟩
    have hc := hmin _ hm
    have hltc : (X.erase g).card < X.card := card_erase_lt_of_mem hg
    omega
  have hXlt : ∑ x ∈ X, v x < 8 / 5 := by
    have heq : ∑ x ∈ X, v x = ∑ x ∈ X.erase g, v x + v g := (sum_erase_add X v hg).symm
    have hvg := hlt g (hXS hg)
    linarith
  have hsplit : ∑ x ∈ S \ X, v x + ∑ x ∈ X, v x = ∑ x ∈ S, v x := sum_sdiff hXS
  exact ⟨X, hXS, hXge, by linarith⟩

open OMA.R_g_mms_universal_constant_R1_H2_R1 in
private theorem divider_cut {m : ℕ} (A : Finset (Fin 4)) (hne : A.Nonempty)
    (S : Finset (Fin m)) (v : Fin m → ℝ) (P : Fin m → Fin 4)
    (hnn : ∀ g, 0 ≤ v g) (hanti : Antitone v) (hp : ∀ k, bundle v P k = 1)
    (hlt : ∀ g, v g < 4/5)
    (hpair : ∀ hm : 5 ≤ m, v ⟨3, by omega⟩ + v ⟨4, by omega⟩ < 4/5)
    (htot : ((A.card:ℝ)+1)*(4/5) ≤ ∑ g ∈ S, v g) :
    ∃ B : Fin 4 → Finset (Fin m), (∀ i ∈ A, B i ⊆ S) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)) ∧
      ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
  have relabel {k : ℕ} (hk : A.card = k) (C : Fin k → Finset (Fin m))
      (hs : ∀ i, C i ⊆ S) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
      (hv : ∀ i, (4/5:ℝ) ≤ ∑ g ∈ C i, v g) :
      ∃ B : Fin 4 → Finset (Fin m), (∀ i ∈ A, B i ⊆ S) ∧
        (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)) ∧
        ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ B i, v g := by
    let e := Finset.equivFinOfCardEq hk
    refine ⟨fun i => if h : i ∈ A then C (e ⟨i, h⟩) else ∅, ?_, ?_, ?_⟩
    · intro i hi
      simp only [dif_pos hi]
      exact hs _
    · intro i hi j hj hij
      simp only [dif_pos hi, dif_pos hj]
      exact hd _ _ (fun h => hij (congrArg Subtype.val (e.injective h)))
    · intro i hi
      simp only [dif_pos hi]
      exact hv _
  have hlo := Finset.card_pos.mpr hne
  have hhi : A.card ≤ 4 := by simpa using A.card_le_univ
  rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 ∨ A.card = 4 by omega) with h|h|h|h
  · rw [h] at htot
    exact relabel h (fun _ => S) (fun _ => Subset.rfl)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ => by norm_num at htot; linarith)
  · rw [h] at htot
    obtain ⟨X, hXS, hX, hrest⟩ := two_partition_greedy v S (fun g _ => hnn g)
      (fun g _ => hlt g) (by norm_num at htot; linarith)
    refine relabel h (fun i => if i = 0 then X else S \ X) ?_ ?_ ?_
    · intro i
      split
      · exact hXS
      · exact sdiff_subset
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact disjoint_sdiff
      · exact sdiff_disjoint
    · intro i
      split
      · exact hX
      · exact hrest
  · rw [h] at htot
    obtain ⟨C, hs, hd, hv⟩ := cut_three v S hnn hanti hlt hpair
      (by norm_num at htot; linarith)
    exact relabel h C hs hd hv
  · rw [h] at htot
    have hall : ∑ g, v g = 4 := by
      rw [← sum_bundle v P]
      simp [hp]
    have hout : ∑ g ∈ univ \ S, v g ≤ 0 := by
      have hs := sum_sdiff (subset_univ S) (f := v)
      norm_num at htot
      linarith
    refine ⟨fun i => S.filter (fun g => P g = i), fun _ _ => filter_subset _ _, ?_, ?_⟩
    · intro i _ j _ hij
      exact disjoint_left.mpr fun _ hi hj =>
        hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    · intro i _
      have hs : S.filter (fun g => P g = i) ⊆ univ.filter (fun g => P g = i) :=
        filter_subset_filter _ (subset_univ S)
      have hsub : (univ.filter (fun g => P g = i)) \ (S.filter (fun g => P g = i))
          ⊆ univ \ S := by
        intro g hg
        obtain ⟨hgi, hgs⟩ := mem_sdiff.mp hg
        exact mem_sdiff.mpr ⟨mem_univ _, fun hS =>
          hgs (mem_filter.mpr ⟨hS, (mem_filter.mp hgi).2⟩)⟩
      have hl := (sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => hnn g)).trans hout
      have he := sum_sdiff hs (f := v)
      have hi := hp i
      unfold bundle at hi
      linarith



/-- A remaining agent loses at most 4/5 per allocated piece. -/
private theorem remaining_value {m : ℕ} (A M : Finset (Fin 4)) (hM : M ⊆ A)
    (S : Finset (Fin m)) (X : Fin 4 → Finset (Fin m)) (v : Fin m → ℝ)
    (hsub : ∀ i ∈ M, X i ⊆ S)
    (hdis : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j))
    (hsmall : ∀ i ∈ M, ∑ g ∈ X i, v g < 4/5)
    (hval : ((A.card:ℝ)+1)*(4/5) ≤ ∑ g ∈ S, v g) :
    (((A \ M).card:ℝ)+1)*(4/5) ≤ ∑ g ∈ S \ M.biUnion X, v g := by
  have sub : M.biUnion X ⊆ S := by
    intro g hg
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hg
    exact hsub i hi hx
  have bound : (∑ g ∈ M.biUnion X, v g) ≤ (M.card:ℝ)*(4/5) := by
    rw [sum_biUnion (show (M : Set (Fin 4)).PairwiseDisjoint X from
      fun i hi j hj hn => hdis i hi j hj hn)]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (fun i hi => (hsmall i hi).le))
  have eq : ((A \ M).card:ℝ) + M.card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hM
  linarith only [hval, eq, bound, sum_sdiff sub (f := v)]

/-- Allocate the chosen disjoint pieces, keeping the recursive allocation
unchanged on the remaining goods. -/
private theorem join_alloc {m : ℕ} (A M : Finset (Fin 4))
    (S : Finset (Fin m)) (X : Fin 4 → Finset (Fin m)) (w : Fin 4 → Fin m → ℝ)
    (hnn : ∀ i g, 0 ≤ w i g)
    (hsub : ∀ i ∈ M, X i ⊆ S)
    (hdis : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j))
    (hok : ∀ i ∈ M, (4/5:ℝ) ≤ ∑ g ∈ X i, w i g)
    (a : Fin m → Fin 4)
    (ha : ∀ i ∈ A \ M, (4/5:ℝ) ≤ ∑ g ∈ (S \ M.biUnion X).filter (fun g => a g = i), w i g) :
    ∃ b : Fin m → Fin 4, ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (fun g => b g = i), w i g := by
  classical
  have assign (g : Fin m) : ∃ i : Fin 4, (∀ j ∈ M, g ∈ X j → i = j) ∧
      (g ∉ M.biUnion X → i = a g) := by
    by_cases hg : g ∈ M.biUnion X
    · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hg
      refine ⟨i, ?_, fun h => (h hg).elim⟩
      intro j hj hy
      by_contra ne
      exact disjoint_left.mp (hdis i hi j hj ne) hx hy
    · exact ⟨a g, fun j hj hy => (hg (mem_biUnion.mpr ⟨j, hj, hy⟩)).elim, fun _ => rfl⟩
  choose b hb using assign
  refine ⟨b, ?_⟩
  intro i hi
  by_cases h : i ∈ M
  · refine (hok i h).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hnn i g))
    exact fun g hg => mem_filter.mpr ⟨hsub i h hg, (hb g).1 i h hg⟩
  · refine (ha i (mem_sdiff.mpr ⟨hi,h⟩)).trans
      (sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hnn i g))
    intro g hg
    obtain ⟨hgb, hga⟩ := mem_filter.mp hg
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hgb
    exact mem_filter.mpr ⟨hs, ((hb g).2 hn).trans hga⟩

/-- Each active agent still values the remaining goods at (k+1)·4/5 or more. -/
private theorem divide {m : ℕ} (w : Fin 4 → Fin m → ℝ) (P : Fin 4 → Fin m → Fin 4)
    (hnn : ∀ i g, 0 ≤ w i g) (hanti : ∀ i, Antitone (w i))
    (hp : ∀ i k, bundle (w i) (P i) k = 1)
    (hlt : ∀ i g, w i g < 4/5)
    (hpair : ∀ (hm : 5 ≤ m) (i : Fin 4), w i ⟨3, by omega⟩ + w i ⟨4, by omega⟩ < 4/5)
    (A : Finset (Fin 4)) (S : Finset (Fin m))
    (htot : ∀ i ∈ A, ((A.card:ℝ)+1)*(4/5) ≤ ∑ g ∈ S, w i g) :
    ∃ b : Fin m → Fin 4, ∀ i ∈ A, (4/5:ℝ) ≤ ∑ g ∈ S.filter (fun g => b g = i), w i g := by
  classical
  induction A using Finset.strongInductionOn generalizing S with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨d, hd⟩ := hA
      obtain ⟨B, sub, dis, good⟩ := divider_cut A ⟨d,hd⟩ S (w d) (P d)
        (hnn d) (hanti d) (hp d) (hlt d) (fun h => hpair h d) (htot d hd)
      let r := fun i j : Fin 4 => (4/5:ℝ) ≤ ∑ g ∈ B j, w i g
      obtain ⟨M, hM, hne, f, inj, ok, cheap⟩ := select_team A r d hd good
      let X := fun i => B (f i)
      have xs : ∀ i ∈ M, X i ⊆ S := fun i hi => sub _ (ok i hi).1
      have xd : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (X i) (X j) := by
        intro i hi j hj hij
        exact dis _ (ok i hi).1 _ (ok j hj).1 (fun h => hij (inj hi hj h))
      have lt : A \ M ⊂ A := by
        refine ⟨sdiff_subset, ?_⟩
        obtain ⟨j,hj⟩ := hne
        exact fun h => (mem_sdiff.mp (h (hM hj))).2 hj
      obtain ⟨a, ha⟩ := ih (A \ M) lt (S \ M.biUnion X) (fun i hi =>
        remaining_value A M hM S X (w i) xs xd
          (fun j hj => lt_of_not_ge (cheap i hi j hj)) (htot i (mem_sdiff.mp hi).1))
      exact join_alloc A M S X w hnn xs xd (fun i hi => (ok i hi).2) a ha
    · exact ⟨fun _ => 0, fun i hi => (hA ⟨i,hi⟩).elim⟩

theorem OMA.solution : OMA.R_g_mms_universal_constant_R1_H2_R1.H2 := by
  intro m w P hnn hanti hp hlt hpair
  have tot : ∀ i ∈ (univ : Finset (Fin 4)),
      (((univ : Finset (Fin 4)).card : ℝ) + 1)*(4/5) ≤ ∑ g : Fin m, w i g := by
    intro i _
    rw [← OMA.R_g_mms_universal_constant_R1_H2_R1.sum_bundle (w i) (P i)]
    norm_num [hp]
  obtain ⟨a, ha⟩ := divide w P hnn hanti hp hlt hpair univ univ tot
  exact ⟨a, fun i => ha i (mem_univ i)⟩

