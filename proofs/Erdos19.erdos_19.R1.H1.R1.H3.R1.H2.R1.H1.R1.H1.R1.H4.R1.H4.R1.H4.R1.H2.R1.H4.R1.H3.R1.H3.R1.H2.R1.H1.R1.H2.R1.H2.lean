import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2` (n = 13, n_4 = 5, 12 <= |L_3| <= 13, 6-col, 2 <= |Q10|)
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19H2

private lemma mF {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α} (h : a ∈ s.filter p) : a ∈ s /\ p a := mem_filter.mp h
private lemma mFr {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α} (h : a ∈ s /\ p a) : a ∈ s.filter p := mem_filter.mpr h
private lemma mI {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ insert b s) : a = b \/ a ∈ s := mem_insert.mp h
private lemma mS {α : Type*} {a b : α} (h : a ∈ ({b} : Finset α)) : a = b := mem_singleton.mp h

abbrev B13 := Finset (Fin 13)
lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card <= (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h]; have := card_pos.mpr ⟨a, h⟩; omega
  · rw [erase_eq_of_notMem h]; omega
lemma mem_L3_filter {L L3 : Finset B13} (hL3_def : L3 = L.filter fun b => 3 <= b.card)
    (A : ↑L3) : A.1 ∈ L /\ 3 <= A.1.card := by
  have h : A.1 ∈ L.filter fun b => 3 <= b.card := hL3_def ▸ A.2
  exact mF h
lemma staircase_matching (E : Finset B13) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r -> Fin 13),
      Function.Injective f ->
      (∀ i : Fin r, i.1 + 1 <= (E.filter fun e => f i ∈ e).card) ->
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r -> Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : B13 := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset B13 := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ -> Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mF h1).1 e₂ (mF h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mFr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : B13) : B13 := if e ⊆ A' then e else e \ A'
      let BAD : B13 := M'.biUnion badPart
      have hbad_le : BAD.card <= r := by
        have h1 : BAD.card <= ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hpos : 1 <= (e ∩ A').card := card_pos.mpr (mF he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set B13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card <= r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : B13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set B13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mF h1).1
            have he2 := hE2 e₂ (mF h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mF h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mF h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mF he).2, hE2 e (mF he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 <= Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mF hevw_Ev).1
      have hv_evw : v ∈ evw := (mF hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : B13) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset B13 := insert ({v, w} : B13) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : B13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ -> Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mI h1 with rfl | h1' <;> rcases mI h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · let u := f' ⟨i.1, hi⟩
          have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
          by_cases huw : u = w
          · exact ⟨{v, w}, mem_insert_self _ _, by change u ∈ {v, w}; rw [huw]; simp⟩
          · obtain ⟨e, heM', hue⟩ := hM'cov u huA'
            have hene0 : e ≠ e0 := fun heq => by
              subst heq
              have hpair : ({u, w} : B13) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset B13 := insert ({v, w} : B13) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : B13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ -> Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mI h1 with rfl | h1' <;> rcases mI h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e, heM', hfe⟩ := hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e, mem_insert_of_mem heM', hfe⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
set_option maxHeartbeats 400000 in
lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k -> ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i <= j -> f (e i) <= f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image univ f univ_nonempty
    obtain ⟨e', he'⟩ := exists_monotone_perm k (fun i => f (cmin.succAbove i))
    let toFun : Fin (k + 1) -> Fin (k + 1) := Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := fun a b hab => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j => simp only [toFun, Fin.cases_succ] at hab; exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_zero]; exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_succ]; exact he' i' j' (Fin.succ_le_succ_iff.mp hij)
lemma exists_staircase_enum (At : B13) (score : Fin 13 -> ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v <= b).card <= b) :
    ∃ (r : ℕ) (f : Fin r -> Fin 13),
      Function.Injective f /\ At = univ.image f /\
      ∀ i : Fin r, i.1 + 1 <= score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card -> Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) <= i.1 := by omega
  let sub : B13 := (univ.filter fun j : Fin At.card => j.1 <= i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v <= i.1 := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mFr ⟨(e0 (perm j)).2, (hmono j i (mF hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mF hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mFr ⟨mem_univ _, show x.1 <= i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (card_le_card hsub_le).trans (hcnt i.1); omega
lemma exists_peel_order_to_core {k : ℕ} (CanLast : Finset (Fin k) -> Fin k -> Prop) :
    ∃ (R : Finset (Fin k)) (m : ℕ) (cols : Fin m -> Fin k),
      Function.Injective cols /\
      (∀ t : Fin m, cols t ∉ R) /\
      (∀ c : Fin k, c ∉ R -> ∃ t : Fin m, cols t = c) /\
      (∀ c ∈ R, ¬ CanLast R c) /\
      (∀ t : Fin m, CanLast (R ∪ (univ.filter fun t' : Fin m => t'.1 <= t.1).image cols) (cols t)) := by
  suffices h : ∀ (n : ℕ) (U : Finset (Fin k)), U.card = n ->
      ∃ (R : Finset (Fin k)) (m : ℕ) (cols : Fin m -> Fin k),
        R ⊆ U /\ Function.Injective cols /\
        (∀ t : Fin m, cols t ∈ U /\ cols t ∉ R) /\
        (∀ c ∈ U, c ∉ R -> ∃ t : Fin m, cols t = c) /\
        (∀ c ∈ R, ¬ CanLast R c) /\
        (∀ t : Fin m, CanLast (R ∪ (univ.filter fun t' : Fin m => t'.1 <= t.1).image cols) (cols t)) by
    obtain ⟨R, m, cols, _, hinj, hmem, hsurj, hstuck, hpeel⟩ := h k univ (by simp)
    exact ⟨R, m, cols, hinj, fun t => (hmem t).2, fun c hc => hsurj c (mem_univ c) hc, hstuck, hpeel⟩
  intro n
  induction n with
  | zero =>
    intro U hU
    have hUe : U = ∅ := card_eq_zero.mp hU
    subst hUe
    exact ⟨∅, 0, Fin.elim0, subset_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro U hU
    by_cases hex : ∃ c ∈ U, CanLast U c
    · obtain ⟨j0, hj0U, hcan⟩ := hex
      have hcard : (U.erase j0).card = n := by rw [card_erase_of_mem hj0U]; omega
      obtain ⟨R, m, cols, hRsub, hinj, hmem, hsurj, hstuck, hpeel⟩ := ih (U.erase j0) hcard
      let cols' : Fin (m + 1) -> Fin k := fun t => if h : t.1 < m then cols ⟨t.1, h⟩ else j0
      have hR_not_c0 : j0 ∉ R := fun h => (mem_erase.mp (hRsub h)).1 rfl
      have hcols_ne : ∀ t : Fin m, cols t ≠ j0 := fun t => (mem_erase.mp (hmem t).1).1
      have hinj' : Function.Injective cols' := by
        intro i j hij
        dsimp only [cols'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (Fin.mk.inj (hinj hij))
        · exact absurd hij (hcols_ne _)
        · exact absurd hij.symm (hcols_ne _)
        · exact Fin.ext (by have := i.2; have := j.2; omega)
      refine ⟨R, m + 1, cols', hRsub.trans (erase_subset j0 U), hinj', ?_, ?_, hstuck, ?_⟩
      · intro t; dsimp only [cols']; split_ifs with ht
        · exact ⟨erase_subset j0 U (hmem ⟨t.1, ht⟩).1, (hmem ⟨t.1, ht⟩).2⟩
        · exact ⟨hj0U, hR_not_c0⟩
      · intro c hcU hcR
        by_cases hcc : c = j0
        · subst hcc; refine ⟨⟨m, by omega⟩, ?_⟩; simp [cols']
        · obtain ⟨t, rfl⟩ := hsurj c (mem_erase.mpr ⟨hcc, hcU⟩) hcR
          exact ⟨⟨t.1, by omega⟩, by simp [cols', t.2]⟩
      · intro t
        by_cases ht : t.1 < m
        · have heq : cols' t = cols ⟨t.1, ht⟩ := by simp [cols', ht]
          have hset : R ∪ (univ.filter fun t' : Fin (m + 1) => t'.1 <= t.1).image cols' =
              R ∪ (univ.filter fun t' : Fin m => t'.1 <= t.1).image cols := by
            congr 1; ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨t', ht', rfl⟩
              have ht'm : t'.1 < m := by omega
              exact ⟨⟨t'.1, ht'm⟩, ht', by simp [cols', ht'm]⟩
            · rintro ⟨t', ht', rfl⟩
              exact ⟨⟨t'.1, by omega⟩, ht', by simp [cols', t'.2]⟩
          rw [heq, hset]
          exact hpeel ⟨t.1, ht⟩
        · have heq : cols' t = j0 := by simp [cols', ht]
          have hset : R ∪ (univ.filter fun t' : Fin (m + 1) => t'.1 <= t.1).image cols' = U := by
            ext c; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro (hcR | ⟨t', _, rfl⟩)
              · exact erase_subset j0 U (hRsub hcR)
              · dsimp only [cols']; split_ifs with hlt
                · exact erase_subset j0 U (hmem ⟨t'.1, hlt⟩).1
                · exact hj0U
            · intro hcU
              by_cases hcR : c ∈ R
              · exact Or.inl hcR
              · right
                by_cases hcc : c = j0
                · subst hcc; exact ⟨⟨m, by omega⟩, by have := t.2; omega, by simp [cols']⟩
                · obtain ⟨t', rfl⟩ := hsurj c (mem_erase.mpr ⟨hcc, hcU⟩) hcR
                  exact ⟨⟨t'.1, by omega⟩, by have := t'.2; omega, by simp [cols', t'.2]⟩
          rw [heq, hset]; exact hcan
    · push Not at hex
      exact ⟨U, 0, Fin.elim0, subset_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ h1 h2 => absurd h1 h2, hex, fun i => Fin.elim0 i⟩
lemma build_precover_from_base (L : Finset B13)
    {k m : ℕ} (S : Fin k -> B13)
    (R : Finset (Fin k))
    (N_base : Fin k -> Finset B13)
    (hNb_sub : ∀ c, N_base c ⊆ L.filter fun e => e.card = 2)
    (hNb_match : ∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
    (hNb_disjS : ∀ c, ∀ e ∈ N_base c, Disjoint e (S c))
    (hNb_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N_base j1) (N_base j2))
    (hNb_out : ∀ c, c ∉ R -> N_base c = ∅)
    (A_all : Fin k -> B13)
    (hNb_cov : ∀ c ∈ R, ∀ v ∈ A_all c, ∃ e ∈ N_base c, v ∈ e)
    (cols : Fin m -> Fin k) (hcols_inj : Function.Injective cols)
    (hcols_out : ∀ t : Fin m, cols t ∉ R)
    (need : Fin 13 -> ℕ)
    (hneed : ∀ v : Fin 13, need v <=
      (R.filter fun c => v ∈ A_all c).card + (univ.filter fun t : Fin m => v ∈ A_all (cols t)).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r -> Fin 13),
      Function.Injective f /\ A_all (cols t) = univ.image f /\
      ∀ i : Fin r,
        (i.1 + 1) + ((R.filter fun c => f i ∈ A_all c).card +
          (univ.filter fun t' : Fin m => t'.1 < t.1 /\ f i ∈ A_all (cols t')).card) <=
        ((L.filter fun e => e.card = 2 /\ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k -> Finset B13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) /\
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) /\
      (∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2)) /\
      (∀ v : Fin 13, need v <=
        ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  let baseE : Finset B13 := R.biUnion N_base
  have hbase_cov : ∀ v : Fin 13,
      (R.filter fun c => v ∈ A_all c).card <=
      ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ baseE).card := by
    intro v
    let Rv := R.filter fun c => v ∈ A_all c
    have hex : ∀ c ∈ Rv, ∃ e ∈ N_base c, v ∈ e := fun c hc =>
      hNb_cov c (mF hc).1 v (mF hc).2
    let f : Fin k -> B13 := fun c => if h : c ∈ Rv then (hex c h).choose else ∅
    have hf_sub : Rv.image f ⊆ (L.filter fun e => e.card = 2 /\ v ∈ e) ∩ baseE := by
      intro e he
      obtain ⟨c, hcRv, rfl⟩ := mem_image.mp he
      have hcR : c ∈ R := (mF hcRv).1
      have hspec := (hex c hcRv).choose_spec
      have hf_eq : f c = (hex c hcRv).choose := dif_pos hcRv
      rw [hf_eq]
      have heL2 := hNb_sub c hspec.1
      exact mem_inter.mpr ⟨mFr ⟨(mF heL2).1, (mF heL2).2, hspec.2⟩,
        mem_biUnion.mpr ⟨c, hcR, hspec.1⟩⟩
    have hf_inj : Set.InjOn f Rv := by
      intro j1 h1 j2 h2 heq
      by_contra hne
      have h1s := (hex j1 h1).choose_spec.1
      have h2s := (hex j2 h2).choose_spec.1
      have hf1 : f j1 = (hex j1 h1).choose := dif_pos h1
      have hf2 : f j2 = (hex j2 h2).choose := dif_pos h2
      rw [hf1, hf2] at heq
      exact disjoint_left.mp (hNb_pdisj j1 j2 hne) h1s (heq ▸ h2s)
    calc Rv.card = (Rv.image f).card := (card_image_of_injOn hf_inj).symm
      _ <= ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ baseE).card := card_le_card hf_sub
  suffices hstep : ∀ (s : ℕ) (hs : s <= m),
      ∃ M : Fin s -> Finset B13,
        (∀ i : Fin s, M i ⊆ L2) /\
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) /\
        (∀ i : Fin s, Disjoint (M i) baseE) /\
        (∀ i j : Fin s, i ≠ j -> Disjoint (M i) (M j)) /\
        (∀ v : Fin 13,
          need v - (univ.filter fun t' : Fin m => s <= t'.1 /\ v ∈ A_all (cols t')).card <=
          ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ (baseE ∪ univ.biUnion M)).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k -> Finset B13 := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else N_base c
    have hN0_col : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]; exact congrArg M (hcols_inj hex.choose_spec)
    have hN0_R : ∀ c ∈ R, N0 c = N_base c := fun c hcR => by
      have hnot : ¬ ∃ i : Fin m, cols i = c := by rintro ⟨i, rfl⟩; exact hcols_out i hcR
      simp [N0, hnot]
    have hbi_eq : univ.biUnion N0 = baseE ∪ univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, baseE]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
        · exact Or.inr ⟨hex.choose, hc⟩
        · by_cases hcR : c ∈ R
          · exact Or.inl ⟨c, hcR, hc⟩
          · rw [hNb_out c hcR] at hc; exact absurd hc (notMem_empty e)
      · rintro (⟨c, hcR, hc⟩ | ⟨i, hi⟩)
        · exact ⟨c, by rw [hN0_R c hcR]; exact hc⟩
        · exact ⟨cols i, by rw [hN0_col i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact hNb_sub c
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact hNb_match c
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact hNb_disjS c e he
    · intro j1 j2 hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · by_cases hc2R : j2 ∈ R
        · exact (hdisjB h1.choose).mono_right (subset_biUnion_of_mem N_base hc2R)
        · rw [hNb_out j2 hc2R]; exact disjoint_empty_right _
      · by_cases hc1R : j1 ∈ R
        · exact (hdisjB h3.choose).symm.mono_left (subset_biUnion_of_mem N_base hc1R)
        · rw [hNb_out j1 hc1R]; exact disjoint_empty_left _
      · exact hNb_pdisj j1 j2 hne
    · intro v; rw [hbi_eq]
      have h0 : (univ.filter fun t' : Fin m => m <= t'.1 /\ v ∈ A_all (cols t')).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mF ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (univ.filter fun t' : Fin m => 0 <= t'.1 /\ v ∈ A_all (cols t')) =
        (univ.filter fun t' : Fin m => v ∈ A_all (cols t')) := by ext t'; simp
    have hbi0 : (univ : Finset (Fin 0)).biUnion (Fin.elim0 : Fin 0 -> Finset B13) = ∅ := by simp
    rw [hfilt, hbi0, union_empty]
    have h1 := hneed v; have h2 := hbase_cov v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset B13 := baseE ∪ univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (univ.filter fun t' : Fin m => t.1 < t'.1 /\ v ∈ A_all (cols t')).card
    let Eavail : Finset B13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mF (mem_sdiff.mp (mF he).1).1).2
    obtain ⟨r, f, hfinj, hAeq, hdeg⟩ := hstair t
    let active : Finset (Fin r) := univ.filter fun i => mdegPrev (f i) < need (f i) - fut (f i)
    have hEdeg_ge : ∀ v : Fin 13,
        ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))).card - mdegPrev v <=
        (Eavail.filter fun e => v ∈ e).card := by
      intro v
      let Av := (L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))
      let Uv := (L.filter fun e => e.card = 2 /\ v ∈ e) ∩ usedE
      have hsub_sdiff : Av \ Uv ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨heLv, heDisj⟩ := mF heA
        obtain ⟨heL, he2, hve⟩ := mF heLv
        have henotUsed : e ∉ usedE := fun h => henotU (mem_inter.mpr ⟨heLv, h⟩)
        exact mFr ⟨mFr ⟨mem_sdiff.mpr ⟨mFr ⟨heL, he2⟩, henotUsed⟩, heDisj⟩, hve⟩
      have h1 : Av.card - Uv.card <= (Av \ Uv).card := by
        have := card_sdiff_add_card_inter Av Uv
        have := card_le_card (inter_subset_right (s₁ := Av) (s₂ := Uv))
        omega
      exact h1.trans (card_le_card hsub_sdiff)
    let r' := active.card
    let emb : Fin r' ↪o Fin r := active.orderEmbOfFin rfl
    let g : Fin r' -> Fin 13 := fun j => f (emb j)
    have hginj : Function.Injective g := fun j₁ j₂ h => emb.injective (hfinj h)
    have hj_le_emb : ∀ j : Fin r', j.1 <= (emb j).1 := by
      intro j
      have hsub_lt : (univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1) ⊆
          Finset.range (emb j).1 := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (emb.strictMono (mF hx).2)
      have hcard_l : ((univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1)).card = j.1 := by
        rw [card_image_of_injective _ (fun x y h => emb.injective (Fin.ext h))]
        have : (univ.filter fun x : Fin r' => x.1 < j.1).image Fin.val = Finset.range j.1 := by
          ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          exact ⟨fun ⟨x, hx, hxn⟩ => hxn ▸ hx, fun hn => ⟨⟨n, lt_trans hn j.2⟩, hn, rfl⟩⟩
        rw [← card_image_of_injective _ Fin.val_injective, this, card_range]
      have := card_le_card hsub_lt
      rw [hcard_l, card_range] at this; exact this
    have hgdeg : ∀ j : Fin r', j.1 + 1 <= (Eavail.filter fun e => g j ∈ e).card := by
      intro j
      let i : Fin r := emb j
      have hi_act : i ∈ active := orderEmbOfFin_mem active rfl j
      have hmdeg_lt : mdegPrev (f i) < need (f i) - fut (f i) := (mF hi_act).2
      have hfi_mem : f i ∈ A_all (cols t) := hAeq ▸ mem_image_of_mem f (mem_univ i)
      have hpart_t : (univ.filter fun t' : Fin m => f i ∈ A_all (cols t')).card =
          (univ.filter fun t' : Fin m => t'.1 < t.1 /\ f i ∈ A_all (cols t')).card + 1 + fut (f i) := by
        let F := univ.filter fun t' : Fin m => f i ∈ A_all (cols t')
        let Flt := univ.filter fun t' : Fin m => t'.1 < t.1 /\ f i ∈ A_all (cols t')
        let Fgt := univ.filter fun t' : Fin m => t.1 < t'.1 /\ f i ∈ A_all (cols t')
        have hu : F = Flt ∪ insert t Fgt := by
          ext t'; simp only [F, Flt, Fgt, mem_filter, mem_univ, true_and, mem_union, mem_insert]
          constructor
          · intro h; rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr (Or.inl (Fin.ext heq))
            · exact Or.inr (Or.inr ⟨hgt, h⟩)
          · rintro (⟨_, h⟩ | rfl | ⟨_, h⟩); exact h; exact hfi_mem; exact h
        have hd1 : Disjoint Flt (insert t Fgt) := disjoint_left.mpr fun t' h1 h2 => by
          have hlt := (mF h1).2.1
          rcases mI h2 with rfl | hgt
          · omega
          · have := (mF hgt).2.1; omega
        have htnot : t ∉ Fgt := fun h => by have := (mF h).2.1; omega
        change F.card = Flt.card + 1 + Fgt.card
        rw [hu, card_union_of_disjoint hd1, card_insert_of_notMem htnot]; omega
      have hneed_fi := hneed (f i)
      have hdeg_i := hdeg i
      have hge := hEdeg_ge (f i)
      have hjle := hj_le_emb j
      change j.1 + 1 <= (Eavail.filter fun e => f i ∈ e).card
      omega
    obtain ⟨Mt, hMtE, hMt_match, hMt_cov⟩ := staircase_matching Eavail hEavail2 r' g hginj hgdeg
    have hMt_L2 : Mt ⊆ L2 := fun e he => (mem_sdiff.mp (mF (hMtE he)).1).1
    have hMt_disjS : ∀ e ∈ Mt, Disjoint e (S (cols t)) := fun e he => (mF (hMtE he)).2
    have hMt_disjUsed : Disjoint Mt usedE := disjoint_left.mpr fun e he1 he2 =>
      (mem_sdiff.mp (mF (hMtE he1)).1).2 he2
    let M' : Fin (s + 1) -> Finset B13 := fun i => if h : i.1 < s then M ⟨i.1, h⟩ else Mt
    have hbi' : baseE ∪ univ.biUnion M' = usedE ∪ Mt := by
      ext e; simp only [mem_union, mem_biUnion, mem_univ, true_and, usedE]
      constructor
      · rintro (heB | ⟨i, hi⟩)
        · exact Or.inl (Or.inl heB)
        · dsimp only [M'] at hi; split_ifs at hi with hlt
          · exact Or.inl (Or.inr ⟨⟨i.1, hlt⟩, hi⟩)
          · exact Or.inr hi
      · rintro ((heB | ⟨i, hi⟩) | heM)
        · exact Or.inl heB
        · exact Or.inr ⟨⟨i.1, by omega⟩, by simp [M', i.2, hi]⟩
        · exact Or.inr ⟨⟨s, by omega⟩, by simp [M', heM]⟩
    refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with hlt; exact hsub ⟨i.1, hlt⟩; exact hMt_L2
    · intro i; dsimp only [M']; split_ifs with hlt; exact hmatch ⟨i.1, hlt⟩; exact hMt_match
    · intro i e he; dsimp only [M'] at he; split_ifs at he with hlt
      · exact hdisjS ⟨i.1, hlt⟩ e he
      · have hteq : (⟨i.1, lt_of_lt_of_le i.2 hsm⟩ : Fin m) = t := Fin.ext (by have := i.2; change i.1 = s; omega)
        rw [hteq]; exact hMt_disjS e he
    · intro i; dsimp only [M']; split_ifs with hlt
      · exact hdisjB ⟨i.1, hlt⟩
      · exact hMt_disjUsed.mono_right subset_union_left
    · intro i j hne; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · exact hMt_disjUsed.symm.mono_left (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, he⟩))
      · exact hMt_disjUsed.mono_right (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, he⟩))
      · exact absurd (Fin.ext (by have := i.2; have := j.2; omega)) hne
    · intro v
      rw [hbi']
      have hge_s : (univ.filter fun t' : Fin m => s <= t'.1 /\ v ∈ A_all (cols t')).card =
          (if v ∈ A_all (cols t) then 1 else 0) + fut v := by
        let Fge := univ.filter fun t' : Fin m => s <= t'.1 /\ v ∈ A_all (cols t')
        let Fgt := univ.filter fun t' : Fin m => t.1 < t'.1 /\ v ∈ A_all (cols t')
        have htnot : t ∉ Fgt := fun h => by have := (mF h).2.1; omega
        by_cases hvAt : v ∈ A_all (cols t)
        · have heq : Fge = insert t Fgt := by
            ext t'; simp only [Fge, Fgt, mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · rintro ⟨hle, hv⟩; by_cases hteq : t' = t; exact Or.inl hteq
              exact Or.inr ⟨by have : t'.1 ≠ s := fun h => hteq (Fin.ext h); change s < t'.1; omega, hv⟩
            · rintro (rfl | ⟨hlt, hv⟩); exact ⟨le_rfl, hvAt⟩; exact ⟨by change s < t'.1 at hlt; omega, hv⟩
          change Fge.card = (if v ∈ A_all (cols t) then 1 else 0) + Fgt.card
          rw [if_pos hvAt, heq, card_insert_of_notMem htnot]; omega
        · have heq : Fge = Fgt := by
            ext t'; simp only [Fge, Fgt, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hle, hv⟩; exact ⟨by
                have hne : t'.1 ≠ s := fun h => hvAt (by have : t' = t := Fin.ext h; exact this ▸ hv)
                change s < t'.1; omega, hv⟩
            · rintro ⟨hlt, hv⟩; exact ⟨by change s < t'.1 at hlt; omega, hv⟩
          change Fge.card = (if v ∈ A_all (cols t) then 1 else 0) + Fgt.card
          rw [if_neg hvAt, zero_add, heq]
      have hfut_eq : (univ.filter fun t' : Fin m => s + 1 <= t'.1 /\ v ∈ A_all (cols t')).card = fut v := rfl
      rw [hfut_eq]
      have hprev : need v - ((if v ∈ A_all (cols t) then 1 else 0) + fut v) <= mdegPrev v := by
        have h0 := hcov v; rw [hge_s] at h0; exact h0
      have hcard_union : ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ (usedE ∪ Mt)).card =
          mdegPrev v + ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ Mt).card := by
        rw [inter_union_distrib_left]
        exact card_union_of_disjoint (hMt_disjUsed.symm.mono inter_subset_right inter_subset_right)
      rw [hcard_union]
      by_cases hvAt : v ∈ A_all (cols t)
      · by_cases hlt : mdegPrev v < need v - fut v
        · have hvImg : v ∈ univ.image f := hAeq ▸ hvAt
          obtain ⟨i, _, rfl⟩ := mem_image.mp hvImg
          have hi_act : i ∈ active := mFr ⟨mem_univ i, hlt⟩
          have hi_rng : i ∈ Set.range emb := by
            have := range_orderEmbOfFin active rfl; rw [this]; exact hi_act
          obtain ⟨j, hj⟩ := hi_rng
          obtain ⟨e, heMt, hve⟩ := hMt_cov j
          have hve' : f i ∈ e := by rwa [show g j = f i from congrArg f hj] at hve
          have heL2 := hMt_L2 heMt
          have hpos : 1 <= ((L.filter fun e => e.card = 2 /\ f i ∈ e) ∩ Mt).card :=
            card_pos.mpr ⟨e, mem_inter.mpr ⟨mFr ⟨(mF heL2).1, (mF heL2).2, hve'⟩, heMt⟩⟩
          rw [if_pos hvAt] at hprev; omega
        · omega
      · rw [if_neg hvAt, zero_add] at hprev; omega
lemma edge_of_N2 (L : Finset B13)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    {v u : Fin 13} (hvu : u ∈ (L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) :
    ({v, u} : B13) ∈ L /\ ({v, u} : B13).card = 2 /\ u ≠ v := by
  obtain ⟨e, hef, hue⟩ := mem_biUnion.mp hvu
  obtain ⟨heL, he2, hve⟩ := mF hef
  obtain ⟨huv, heu⟩ := mem_erase.mp hue
  have hsub : ({v, u} : B13) ⊆ e := fun x hx => by
    rcases mI hx with rfl | hx'
    · exact hve
    · rw [mS hx']; exact heu
  have hcard2 : ({v, u} : B13).card = 2 := by rw [card_pair huv.symm]
  have heq : ({v, u} : B13) = e := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨heq ▸ heL, hcard2, huv⟩
lemma card_N2_sdiff_eq_avail (L : Finset B13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (v : Fin 13) (B : B13) (hvB : v ∉ B) :
    (((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ B).card =
      ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e B).card := by
  let N2v := (L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v
  let Av := (L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e B
  refine card_bij (fun u _ => ({v, u} : B13)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨huN, huB⟩ := mem_sdiff.mp hu
    obtain ⟨hL, h2, huv⟩ := edge_of_N2 L hlin huN
    refine mFr ⟨mFr ⟨hL, h2, mem_insert_self v {u}⟩, ?_⟩
    exact disjoint_left.mpr fun x hx hxB => by
      rcases mI hx with rfl | hx'
      · exact hvB hxB
      · exact huB (mS hx' ▸ hxB)
  · intro u₁ h1 u₂ h2 heq
    have h1n := (edge_of_N2 L hlin (mem_sdiff.mp h1).1).2.2
    have h2n := (edge_of_N2 L hlin (mem_sdiff.mp h2).1).2.2
    have hu1 : u₁ ∈ ({v, u₂} : B13) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
    rcases mI hu1 with h | h
    · exact absurd h h1n
    · exact mS h
  · intro e he
    obtain ⟨heLv, hdisj⟩ := mF he
    obtain ⟨heL, he2, hve⟩ := mF heLv
    have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve]; omega
    obtain ⟨u, huEq⟩ := card_eq_one.mp h1
    have hu_er : u ∈ e.erase v := huEq ▸ mem_singleton_self u
    have huN : u ∈ N2v := mem_biUnion.mpr ⟨e, heLv, hu_er⟩
    have huB : u ∉ B := fun h => disjoint_left.mp hdisj (mem_of_mem_erase hu_er) h
    refine ⟨u, mem_sdiff.mpr ⟨huN, huB⟩, ?_⟩
    have hsub : ({v, u} : B13) ⊆ e := fun x hx => by
      rcases mI hx with rfl | hx'
      · exact hve
      · rw [mS hx']; exact mem_of_mem_erase hu_er
    have hne : u ≠ v := (mem_erase.mp hu_er).1
    exact eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm]; omega)
lemma card_N2_eq_d2 (L : Finset B13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v).card =
      (L.filter fun e => e.card = 2 /\ v ∈ e).card := by
  have h := card_N2_sdiff_eq_avail L hlin v ∅ (notMem_empty v)
  simp only [sdiff_empty, disjoint_empty_right, filter_true] at h
  exact h
lemma sum_d2_eq_twice_L2 (L : Finset B13) :
    ∑ v : Fin 13, (L.filter fun e => e.card = 2 /\ v ∈ e).card =
      2 * (L.filter fun e => e.card = 2).card := by
  let L2 := L.filter fun e => e.card = 2
  have h1 : ∑ v : Fin 13, (L.filter fun e => e.card = 2 /\ v ∈ e).card =
      ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1; ext e; simp [L2, and_assoc]
  rw [h1, sum_comm]
  calc ∑ e ∈ L2, ∑ v : Fin 13, (if v ∈ e then 1 else 0)
      = ∑ e ∈ L2, e.card := sum_congr rfl fun e _ => by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp
    _ = ∑ _e ∈ L2, 2 := sum_congr rfl fun e he => (mF he).2
    _ = 2 * L2.card := by simp [mul_comm]
lemma biUnion_inter_card_le (L : Finset B13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (F₁ F₂ : Finset B13) (hF1 : F₁ ⊆ L) (hF2 : F₂ ⊆ L) (hdisj : Disjoint F₁ F₂) :
    (F₁.biUnion id ∩ F₂.biUnion id).card <= F₁.card * F₂.card := by
  have hsub : F₁.biUnion id ∩ F₂.biUnion id ⊆ (F₁ ×ˢ F₂).biUnion fun p => p.1 ∩ p.2 := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hu
    obtain ⟨A, hA, huA⟩ := mem_biUnion.mp h1
    obtain ⟨B, hB, huB⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨huA, huB⟩⟩
  calc (F₁.biUnion id ∩ F₂.biUnion id).card
      <= ((F₁ ×ˢ F₂).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
    _ <= ∑ p ∈ F₁ ×ˢ F₂, (p.1 ∩ p.2).card := card_biUnion_le
    _ <= ∑ _p ∈ F₁ ×ˢ F₂, 1 := sum_le_sum fun p hp => by
        obtain ⟨hA, hB⟩ := mem_product.mp hp
        exact hlin p.1 (hF1 hA) p.2 (hF2 hB) (fun h => disjoint_left.mp hdisj hA (h ▸ hB))
    _ = F₁.card * F₂.card := by simp [card_product]
lemma avail_union_pair_bound (L L3 : Finset B13) (hL3_def : L3 = L.filter fun b => 3 <= b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    {k : ℕ} (c3 : ↑L3 -> Fin k) (S : Fin k -> B13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (v : Fin 13) (j1 j2 : Fin k) (hne : j1 ≠ j2) :
    (L.filter fun e => e.card = 2 /\ v ∈ e).card -
        (L3.attach.filter fun A => c3 A = j1).card * (L3.attach.filter fun A => c3 A = j2).card <=
      ((((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ S j1) ∪
       (((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ S j2)).card := by
  let N2v := (L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v
  let F1 := (L3.attach.filter fun A => c3 A = j1).image Subtype.val
  let F2 := (L3.attach.filter fun A => c3 A = j2).image Subtype.val
  have hF1L : F1 ⊆ L := fun b hb => by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb; exact (mem_L3_filter hL3_def A).1
  have hF2L : F2 ⊆ L := fun b hb => by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb; exact (mem_L3_filter hL3_def A).1
  have hFdisj : Disjoint F1 F2 := disjoint_left.mpr fun b h1 h2 => by
    obtain ⟨A₁, hA1, rfl⟩ := mem_image.mp h1
    obtain ⟨A₂, hA2, heq⟩ := mem_image.mp h2
    have hAeq : A₁ = A₂ := Subtype.ext heq.symm
    exact hne ((mF hA1).2.symm.trans (hAeq ▸ (mF hA2).2))
  have hS1 : S j1 = F1.biUnion id := by
    rw [hS_def j1]; ext u; simp only [F1, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨A, hA, hu⟩ => ⟨A.1, ⟨A, hA, rfl⟩, hu⟩, fun ⟨_, ⟨A, hA, rfl⟩, hu⟩ => ⟨A, hA, hu⟩⟩
  have hS2 : S j2 = F2.biUnion id := by
    rw [hS_def j2]; ext u; simp only [F2, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨A, hA, hu⟩ => ⟨A.1, ⟨A, hA, rfl⟩, hu⟩, fun ⟨_, ⟨A, hA, rfl⟩, hu⟩ => ⟨A, hA, hu⟩⟩
  have hF1c : F1.card = (L3.attach.filter fun A => c3 A = j1).card :=
    card_image_of_injective _ Subtype.val_injective
  have hF2c : F2.card = (L3.attach.filter fun A => c3 A = j2).card :=
    card_image_of_injective _ Subtype.val_injective
  have hinter : (S j1 ∩ S j2).card <= (L3.attach.filter fun A => c3 A = j1).card *
      (L3.attach.filter fun A => c3 A = j2).card := by
    rw [hS1, hS2, ← hF1c, ← hF2c]; exact biUnion_inter_card_le L hlin F1 F2 hF1L hF2L hFdisj
  have hEq : (N2v \ S j1) ∪ (N2v \ S j2) = N2v \ (S j1 ∩ S j2) := by
    ext u; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  rw [hEq]
  have hsd := card_sdiff_add_card_inter N2v (S j1 ∩ S j2)
  have hle := card_le_card (inter_subset_right (s₁ := N2v) (s₂ := S j1 ∩ S j2))
  have hd2 : N2v.card = (L.filter fun e => e.card = 2 /\ v ∈ e).card := card_N2_eq_d2 L hlin v
  omega
lemma sum_update_two {m : ℕ} (f g : Fin m -> ℕ) (j1 j2 : Fin m) (hne : j1 ≠ j2)
    (hother : ∀ c : Fin m, c ≠ j1 -> c ≠ j2 -> g c = f c) :
    (∑ c : Fin m, g c) + (f j1 + f j2) = (∑ c : Fin m, f c) + (g j1 + g j2) := by
  have hc2 : j2 ∈ (univ : Finset (Fin m)).erase j1 := mem_erase.mpr ⟨hne.symm, mem_univ j2⟩
  have h1 : ∑ c : Fin m, g c = g j1 + g j2 + ∑ c ∈ (univ.erase j1).erase j2, g c := by
    rw [← add_sum_erase _ g (mem_univ j1), ← add_sum_erase _ g hc2, add_assoc]
  have h2 : ∑ c : Fin m, f c = f j1 + f j2 + ∑ c ∈ (univ.erase j1).erase j2, f c := by
    rw [← add_sum_erase _ f (mem_univ j1), ← add_sum_erase _ f hc2, add_assoc]
  have hrem : ∑ c ∈ (univ.erase j1).erase j2, g c = ∑ c ∈ (univ.erase j1).erase j2, f c :=
    sum_congr rfl fun c hc => hother c (mem_erase.mp (mem_of_mem_erase hc)).1 (mem_erase.mp hc).1
  omega
lemma extremal_close_of_forest_precover (L : Finset B13)
    (hsize : ∀ a ∈ L, 2 <= a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card <= 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 <= b.card, a ∈ M) /\
      (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset B13),
        (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
        (∀ v, k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
        ∀ B, B ⊆ univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
          B.Nonempty ->
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e /\ e ⊆ B).card <= 1)
    {k : ℕ} (hk12 : k <= 12)
    (c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin k)
    (hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
    (N0 : Fin k -> Finset B13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
    (hN0_disjB : ∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2))
    (P T : B13) (_hTP : T ⊆ P)
    (keep : Finset B13) (hkeep_sub : keep ⊆ univ.biUnion N0)
    (hP_targ : ∀ v ∈ P, ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N0).card <= 13 - k)
    (hP_strict : ∀ v ∈ P, v ∉ T -> ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N0).card <= 12 - k)
    (hd2_out : ∀ u : Fin 13, u ∉ P -> (L.filter fun e => e.card = 2 /\ u ∈ e).card <= 13 - k)
    (hstar_out : ∀ u : Fin 13, u ∉ P -> ∀ w : Fin 13, w ∉ P -> u ≠ w ->
      k - 2 < (2 * (L.filter fun b => b.card = 4 /\ u ∈ b).card + (L.filter fun b => b.card = 3 /\ u ∈ b).card) +
              (2 * (L.filter fun b => b.card = 4 /\ w ∈ b).card + (L.filter fun b => b.card = 3 /\ w ∈ b).card))
    (hT_out_unique : ∀ u : Fin 13, u ∉ P -> ∀ w₁ ∈ T, ∀ w₂ ∈ T,
      (2 * (L.filter fun b => b.card = 4 /\ u ∈ b).card + (L.filter fun b => b.card = 3 /\ u ∈ b).card) +
      (2 * (L.filter fun b => b.card = 4 /\ w₁ ∈ b).card + (L.filter fun b => b.card = 3 /\ w₁ ∈ b).card) <= k - 2 ->
      (2 * (L.filter fun b => b.card = 4 /\ u ∈ b).card + (L.filter fun b => b.card = 3 /\ u ∈ b).card) +
      (2 * (L.filter fun b => b.card = 4 /\ w₂ ∈ b).card + (L.filter fun b => b.card = 3 /\ w₂ ∈ b).card) <= k - 2 ->
      w₁ = w₂)
    (hT_forest : ∀ B ⊆ T, B.Nonempty ->
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e /\ e ⊆ B).card <= 1) :
    False := by
  let L3 := L.filter fun b => 3 <= b.card
  let L2 := L.filter fun e => e.card = 2
  let rem := fun (F : Fin k -> Finset B13) (v : Fin 13) =>
    ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion F).card
  let key := fun (F : Fin k -> Finset B13) => 78 - (univ.biUnion F).card
  let Valid := fun (F : Fin k -> Finset B13) =>
    (∀ c, F c ⊆ L2) /\
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) /\
    (∀ j1 j2, j1 ≠ j2 -> Disjoint (F j1) (F j2)) /\
    (∀ v ∈ P, rem F v <= rem N0 v) /\
    (keep ⊆ univ.biUnion F)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl, hkeep_sub⟩
  let Q : ℕ -> Prop := fun m => ∃ N, Valid N /\ key N = m
  have hQex : ∃ m, Q m := ⟨key N0, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmin : ∀ N', Valid N' -> key N <= key N' := fun N' hV' => by
    rw [hNkey]; exact Nat.find_min' hQex ⟨N', hV', rfl⟩
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P, hN_keep⟩ := hVN
  have hrem_le : ∀ v : Fin 13, rem N v <= 13 - k := by
    intro v
    by_cases hvP : v ∈ P
    · exact (hN_P v hvP).trans (hP_targ v hvP)
    · exact (card_le_card sdiff_subset).trans (hd2_out v hvP)
  have hL2_card : L2.card <= 78 := by
    have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
    have hsub : L2.card <= L.card := card_le_card (filter_subset (fun e : B13 => e.card = 2) L)
    omega
  have hfree_card : ∀ v : Fin 13,
      (univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c -> v ∉ A.1) /\ (∀ e ∈ N c, v ∉ e)).card +
        (L.filter fun b => b.card = 4 /\ v ∈ b).card +
        (L.filter fun b => b.card = 3 /\ v ∈ b).card +
        ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N).card = k := by
    intro v
    let freeC := univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c -> v ∉ A.1) /\ (∀ e ∈ N c, v ∉ e)
    let Cb := univ.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c /\ v ∈ A.1
    let Cm := univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      obtain ⟨A, rfl, hvA⟩ := (mF hc1).2
      obtain ⟨e, heN, hve⟩ := (mF hc2).2
      exact Finset.disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hpart : freeC.card + Cb.card + Cm.card = k := by
      have hu : freeC ∪ (Cb ∪ Cm) = univ := by
        ext c; simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : ∃ A : ↑L3, c3 A = c /\ v ∈ A.1
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl h1)⟩
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr h2)⟩
          · refine ⟨fun _ => trivial, fun _ => Or.inl ⟨fun A hA hvA => h1 ⟨A, hA, hvA⟩, fun e he hve => h2 ⟨e, he, hve⟩⟩⟩
      have hd1 : Disjoint freeC (Cb ∪ Cm) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        obtain ⟨hnb, hne⟩ := (mF hc1).2
        rcases mem_union.mp hc2 with h | h
        · obtain ⟨A, hA, hvA⟩ := (mF h).2; exact hnb A hA hvA
        · obtain ⟨e, heN, hve⟩ := (mF h).2; exact hne e heN hve
      have hcard := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hcard
      omega
    have hCb_eq : Cb.card = (L.filter fun b => b.card = 4 /\ v ∈ b).card +
        (L.filter fun b => b.card = 3 /\ v ∈ b).card := by
      let Bv := L3.filter fun b => v ∈ b
      have hbij : Bv.card = Cb.card := by
        refine Finset.card_bij (fun b hb => c3 ⟨b, (mF hb).1⟩)
          (fun b hb => mFr ⟨mem_univ _, ⟨b, (mF hb).1⟩, rfl, (mF hb).2⟩)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun c hc => ?_)
        · by_contra hne
          exact hc3 ⟨b₁, (mF hb₁).1⟩ ⟨b₂, (mF hb₂).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mF hb₁).2, (mF hb₂).2⟩⟩ heq
        · obtain ⟨A, rfl, hvA⟩ := (mF hc).2
          exact ⟨A.1, mFr ⟨A.2, hvA⟩, rfl⟩
      rw [← hbij]
      have hsplit : Bv = (L.filter fun b => b.card = 4 /\ v ∈ b) ∪ (L.filter fun b => b.card = 3 /\ v ∈ b) := by
        ext b; simp only [Bv, L3, mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hbL, hb3⟩, hvb⟩; have hb4' := hb4 b hbL
          by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
      have hd34 : Disjoint (L.filter fun b => b.card = 4 /\ v ∈ b) (L.filter fun b => b.card = 3 /\ v ∈ b) := by
        rw [Finset.disjoint_left]; intro b h4 h3
        have := (mF h4).2.1; have := (mF h3).2.1; omega
      rw [hsplit, card_union_of_disjoint hd34]
    have hCm_eq : Cm.card = ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N).card := by
      let Ev := (L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N
      have hex : ∀ c ∈ Cm, ∃ e ∈ Ev, e ∈ N c := by
        intro c hc
        obtain ⟨e, heN, hve⟩ := (mF hc).2
        obtain ⟨heL, he2⟩ := mF (hN_sub c heN)
        exact ⟨e, mem_inter.mpr ⟨mFr ⟨heL, he2, hve⟩, mem_biUnion.mpr ⟨c, mem_univ c, heN⟩⟩, heN⟩
      choose fe hfeEv hfeN using hex
      refine Finset.card_bij (fun c hc => fe c hc) (fun c hc => hfeEv c hc)
        (fun j1 hj1 j2 hj2 heq => ?_) (fun e he => ?_)
      · by_contra hne
        exact Finset.disjoint_left.mp (hN_pdisj j1 j2 hne) (hfeN j1 hj1) (heq ▸ hfeN j2 hj2)
      · obtain ⟨he2v, heU⟩ := mem_inter.mp he
        obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
        have hcCm : c ∈ Cm := mFr ⟨mem_univ c, e, heN, (mF he2v).2.2⟩
        refine ⟨c, hcCm, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hN_match c _ (hfeN c hcCm) e heN hne)
          (mF (mem_inter.mp (hfeEv c hcCm)).1).2.2 (mF he2v).2.2
    have hfc_eq : freeC.card = (univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c -> v ∉ A.1) /\ (∀ e ∈ N c, v ∉ e)).card := rfl
    omega
  have hedge_f : ∀ u w : Fin 13, u ≠ w -> ({u, w} : B13) ∈ L2 \ univ.biUnion N ->
      rem N u = 13 - k -> rem N w = 13 - k ->
      (2 * (L.filter fun b => b.card = 4 /\ u ∈ b).card + (L.filter fun b => b.card = 3 /\ u ∈ b).card) +
      (2 * (L.filter fun b => b.card = 4 /\ w ∈ b).card + (L.filter fun b => b.card = 3 /\ w ∈ b).card) <= k - 2 := by
    intro u w huw he huT hwT
    by_contra hgt_f
    obtain ⟨he2, henu⟩ := mem_sdiff.mp he
    let freeU := univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c -> u ∉ A.1) /\ (∀ f ∈ N c, u ∉ f)
    let freeW := univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c -> w ∉ A.1) /\ (∀ f ∈ N c, w ∉ f)
    have hfu : freeU.card + (L.filter fun b => b.card = 4 /\ u ∈ b).card +
        (L.filter fun b => b.card = 3 /\ u ∈ b).card +
        ((L.filter fun e => e.card = 2 /\ u ∈ e) ∩ univ.biUnion N).card = k := hfree_card u
    have hfw : freeW.card + (L.filter fun b => b.card = 4 /\ w ∈ b).card +
        (L.filter fun b => b.card = 3 /\ w ∈ b).card +
        ((L.filter fun e => e.card = 2 /\ w ∈ e) ∩ univ.biUnion N).card = k := hfree_card w
    have h12u : (L.filter fun e => e.card = 2 /\ u ∈ e).card +
        3 * (L.filter fun b => b.card = 4 /\ u ∈ b).card +
        2 * (L.filter fun b => b.card = 3 /\ u ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 u
    have h12w : (L.filter fun e => e.card = 2 /\ w ∈ e).card +
        3 * (L.filter fun b => b.card = 4 /\ w ∈ b).card +
        2 * (L.filter fun b => b.card = 3 /\ w ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 w
    have hru : rem N u + ((L.filter fun e => e.card = 2 /\ u ∈ e) ∩ univ.biUnion N).card =
        (L.filter fun e => e.card = 2 /\ u ∈ e).card := card_sdiff_add_card_inter _ _
    have hrw : rem N w + ((L.filter fun e => e.card = 2 /\ w ∈ e) ∩ univ.biUnion N).card =
        (L.filter fun e => e.card = 2 /\ w ∈ e).card := card_sdiff_add_card_inter _ _
    have hgt : k < freeU.card + freeW.card := by omega
    have hinter : (freeU ∩ freeW).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := card_union_add_card_inter freeU freeW
      rw [hempty, card_empty, add_zero] at h1
      have h2 : (freeU ∪ freeW).card <= k := (card_le_card (subset_univ _)).trans (by simp)
      omega
    obtain ⟨c0, hc0⟩ := hinter
    obtain ⟨hc0u, hc0w⟩ := mem_inter.mp hc0
    obtain ⟨hnuB, hnuN⟩ := (mF hc0u).2
    obtain ⟨hnwB, hnwN⟩ := (mF hc0w).2
    let N' : Fin k -> Finset B13 := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : univ.biUnion N' = insert {u, w} (univ.biUnion N) := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩; by_cases hcc0 : c = c0
        · subst hcc0; have hc' : f ∈ insert ({u, w} : B13) (N c) := by simpa only [N', if_pos rfl] using hc
          rcases mI hc' with rfl | hf; exact Or.inl rfl; exact Or.inr ⟨c, hf⟩
        · exact Or.inr ⟨c, by simpa only [N', if_neg hcc0] using hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
        · refine ⟨c, ?_⟩; by_cases hcc0 : c = c0
          · subst hcc0; simp only [N', if_pos rfl]; exact mem_insert_of_mem hc
          · simp only [N', if_neg hcc0]; exact hc
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; by_cases hcc0 : c = c0
        · subst hcc0; simp only [N', if_pos rfl]; exact insert_subset he2 (hN_sub c)
        · simp only [N', if_neg hcc0]; exact hN_sub c
      · intro c e₁ he₁ e₂ he₂ hne; by_cases hcc0 : c = c0
        · subst hcc0
          have he₁' : e₁ ∈ insert ({u, w} : B13) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : B13) (N c) := by simpa only [N', if_pos rfl] using he₂
          rcases mI he₁' with rfl | h1 <;> rcases mI he₂' with rfl | h2
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases mI hz1 with rfl | hz1; exact hnuN e₂ h2 hz2
            rw [mS hz1] at hz2; exact hnwN e₂ h2 hz2
          · rw [Finset.disjoint_right]; intro z hz2 hz1
            rcases mI hz2 with rfl | hz2; exact hnuN e₁ h1 hz1
            rw [mS hz2] at hz1; exact hnwN e₁ h1 hz1
          · exact hN_match c e₁ h1 e₂ h2 hne
        · exact hN_match c e₁ (by simpa only [N', if_neg hcc0] using he₁)
            e₂ (by simpa only [N', if_neg hcc0] using he₂) hne
      · intro A f hf; by_cases hcc0 : c3 A = c0
        · have hf' : f ∈ insert ({u, w} : B13) (N c0) := by simpa only [N', hcc0, if_pos rfl] using hf
          rcases mI hf' with rfl | hf1
          · rw [Finset.disjoint_right]; intro z hz hza
            rcases mI hz with rfl | hz; exact hnuB A hcc0 hza
            rw [mS hz] at hza; exact hnwB A hcc0 hza
          · exact hN_disjB A f (hcc0.symm ▸ hf1)
        · exact hN_disjB A f (by simpa only [N', if_neg hcc0] using hf)
      · intro j1 j2 hne; by_cases h1 : j1 = c0 <;> by_cases h2 : j2 = c0
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨j2, mem_univ _, hmem⟩), hN_pdisj j1 j2 hne⟩
        · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨j1, mem_univ _, hmem⟩), hN_pdisj j1 j2 hne⟩
        · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj j1 j2 hne
      · intro v hvP
        have hrem_le' : rem N' v <= rem N v :=
          card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))
        exact hrem_le'.trans (hN_P v hvP)
      · rw [hbiU']; exact hN_keep.trans (subset_insert _ _)
    have hcard' : (univ.biUnion N').card = (univ.biUnion N).card + 1 := by
      rw [hbiU', card_insert_of_notMem henu]
    have hmin' := hNmin N' hV'
    have hbiU_lt : (univ.biUnion N).card < 78 := by
      have hsub : insert {u, w} (univ.biUnion N) ⊆ L2 :=
        insert_subset he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mem_biUnion.mp hf; exact hN_sub c hc)
      have := card_le_card hsub; rw [card_insert_of_notMem henu] at this; omega
    dsimp only [key] at hmin'; omega
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨k, c3, N, hc3, hN_match, hN_disjB, ?_, ?_⟩
  · intro v
    have hsubM : (M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N :=
      sdiff_subset_sdiff (fun e he => mFr ⟨hML (mF he).1, (mF he).2⟩) Subset.rfl
    have hleM := card_le_card hsubM
    have := hrem_le v; change ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13 - k at this
    omega
  · intro B hBsub hBne
    have hBrem : ∀ v ∈ B, rem N v = 13 - k := fun v hv => by
      have hv' := (mF (hBsub hv)).2
      have hsubM : (M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N :=
        sdiff_subset_sdiff (fun e he => mFr ⟨hML (mF he).1, (mF he).2⟩) Subset.rfl
      have hleM := card_le_card hsubM
      have hrv := hrem_le v
      change ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13 - k at hrv
      change ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13 - k
      omega
    have hM_le_L : ∀ x : Fin 13,
        (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e /\ e ⊆ B).card <=
        (((L.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e /\ e ⊆ B).card := fun x =>
      card_le_card fun e he => by
        obtain ⟨hes, hx, heB⟩ := mF he
        obtain ⟨heM, heU⟩ := mem_sdiff.mp hes
        exact mFr ⟨mem_sdiff.mpr ⟨mFr ⟨hML (mF heM).1, (mF heM).2⟩, heU⟩, hx, heB⟩
    by_cases hBT : B ⊆ T
    · obtain ⟨x, hxB, hxdeg⟩ := hT_forest B hBT hBne
      refine ⟨x, hxB, (hM_le_L x).trans ((card_le_card ?_).trans hxdeg)⟩
      intro e he
      obtain ⟨hes, hxe, heB⟩ := mF he
      obtain ⟨he2, henU⟩ := mem_sdiff.mp hes
      exact mFr ⟨mem_sdiff.mpr ⟨he2, fun hk => henU (hN_keep hk)⟩, hxe, heB⟩
    · rw [Finset.not_subset] at hBT
      obtain ⟨u, huB, huT⟩ := hBT
      have huP : u ∉ P := fun hu => by
        have h1 := (hN_P u hu).trans (hP_strict u hu huT)
        have h2 := hBrem u huB; omega
      refine ⟨u, huB, (hM_le_L u).trans ?_⟩
      let Eu := ((L.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => u ∈ e /\ e ⊆ B
      change Eu.card <= 1
      by_contra hgt1
      have hge2 : 2 <= Eu.card := by omega
      obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
      obtain ⟨e₁, e₂, he12, hs2eq⟩ := card_eq_two.mp hs2card
      have hm1 : e₁ ∈ Eu := hs2sub (hs2eq ▸ mem_insert_self _ _)
      have hm2 : e₂ ∈ Eu := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨he1s, hu1, he1B⟩ := mF hm1
      obtain ⟨he2s, hu2, he2B⟩ := mF hm2
      have he1c : e₁.card = 2 := (mF (mem_sdiff.mp he1s).1).2
      have he2c : e₂.card = 2 := (mF (mem_sdiff.mp he2s).1).2
      obtain ⟨w₁, hw1ne, hw1eq⟩ : ∃ w₁, u ≠ w₁ /\ e₁ = {u, w₁} := by
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he1c
        rcases mI hu1 with rfl | hu1'
        · exact ⟨y, hxy, rfl⟩
        · rw [mS hu1']; exact ⟨x, hxy.symm, pair_comm x y⟩
      obtain ⟨w₂, hw2ne, hw2eq⟩ : ∃ w₂, u ≠ w₂ /\ e₂ = {u, w₂} := by
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2c
        rcases mI hu2 with rfl | hu2'
        · exact ⟨y, hxy, rfl⟩
        · rw [mS hu2']; exact ⟨x, hxy.symm, pair_comm x y⟩
      have hw1B : w₁ ∈ B := he1B (hw1eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hw2B : w₂ ∈ B := he2B (hw2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hf1 := hedge_f u w₁ hw1ne (hw1eq ▸ he1s) (hBrem u huB) (hBrem w₁ hw1B)
      have hf2 := hedge_f u w₂ hw2ne (hw2eq ▸ he2s) (hBrem u huB) (hBrem w₂ hw2B)
      have hw1P : w₁ ∈ P := by
        by_contra hnot; have := hstar_out u huP w₁ hnot hw1ne; omega
      have hw2P : w₂ ∈ P := by
        by_contra hnot; have := hstar_out u huP w₂ hnot hw2ne; omega
      have hw1T : w₁ ∈ T := by
        by_contra hnot; have h1 := (hN_P w₁ hw1P).trans (hP_strict w₁ hw1P hnot); have h2 := hBrem w₁ hw1B; omega
      have hw2T : w₂ ∈ T := by
        by_contra hnot; have h1 := (hN_P w₂ hw2P).trans (hP_strict w₂ hw2P hnot); have h2 := hBrem w₂ hw2B; omega
      have hweq : w₁ = w₂ := hT_out_unique u huP w₁ hw1T w₂ hw2T hf1 hf2
      exact he12 (hw1eq.trans (by rw [hweq]; exact hw2eq.symm))
lemma build_precover_empty_core (L : Finset B13)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    {k : ℕ} (S : Fin k -> B13) (A_all : Fin k -> B13) (need : Fin 13 -> ℕ)
    (hneed_le : ∀ v : Fin 13, need v <= (univ.filter fun c : Fin k => v ∈ A_all c).card)
    (hno_core : ∀ R : Finset (Fin k), R.Nonempty ->
      ∃ c ∈ R, ∀ b : ℕ, 1 <= b -> b <= (A_all c).card ->
        ((A_all c).filter fun v =>
          ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S c)).card + 1 <
          (R.filter fun c' => v ∈ A_all c').card + b).card < b) :
    ∃ N0 : Fin k -> Finset B13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) /\
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) /\
      (∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2)) /\
      (∀ v : Fin 13, need v <= ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N0).card) := by
  let CanLast : Finset (Fin k) -> Fin k -> Prop := fun R c =>
    ∀ b : ℕ, 1 <= b -> b <= (A_all c).card ->
      ((A_all c).filter fun v =>
        ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S c)).card + 1 <
        (R.filter fun c' => v ∈ A_all c').card + b).card < b
  obtain ⟨R, m, cols, hcols_inj, hcols_out, hR_disj_cov, hR_stuck, hstep_cl⟩ :=
    exists_peel_order_to_core CanLast
  have hR_emp : R = ∅ := by
    by_contra hne
    obtain ⟨c, hcR, hcl⟩ := hno_core R (nonempty_iff_ne_empty.mpr hne)
    exact hR_stuck c hcR hcl
  subst hR_emp
  refine build_precover_from_base L S ∅ (fun _ => ∅)
    (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
    (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
    (fun _ _ => rfl) A_all (fun _ h => absurd h (notMem_empty _)) cols hcols_inj hcols_out need ?_ ?_
  · intro v
    have hcov : (univ.filter fun c : Fin k => v ∈ A_all c).card <=
        ((∅ : Finset (Fin k)).filter fun c : Fin k => v ∈ A_all c).card + (univ.filter fun t : Fin m => v ∈ A_all (cols t)).card := by
      have himg : (univ.filter fun c : Fin k => v ∈ A_all c) ⊆
          (univ.filter fun t : Fin m => v ∈ A_all (cols t)).image cols := by
        intro c hc
        obtain ⟨t, rfl⟩ := hR_disj_cov c (notMem_empty c)
        exact mem_image.mpr ⟨t, mFr ⟨mem_univ t, (mF hc).2⟩, rfl⟩
      calc (univ.filter fun c : Fin k => v ∈ A_all c).card
          <= ((univ.filter fun t : Fin m => v ∈ A_all (cols t)).image cols).card := card_le_card himg
        _ = (univ.filter fun t : Fin m => v ∈ A_all (cols t)).card :=
            card_image_of_injOn (fun t₁ _ t₂ _ h => hcols_inj h)
        _ <= _ := by omega
    exact (hneed_le v).trans hcov
  · intro t
    let Rt : Finset (Fin k) := (univ.filter fun t' : Fin m => t'.1 <= t.1).image cols
    have hcl := hstep_cl t
    have hscore_eq : ∀ v : Fin 13,
        (Rt.filter fun c' => v ∈ A_all c').card =
        (((∅ : Finset (Fin k)).filter fun c => v ∈ A_all c).card +
         (univ.filter fun t' : Fin m => t'.1 < t.1 /\ v ∈ A_all (cols t')).card) +
        (if v ∈ A_all (cols t) then 1 else 0) := by
      intro v
      have hRt_eq : Rt.filter (fun c' => v ∈ A_all c') =
          ((univ.filter fun t' : Fin m => t'.1 <= t.1 /\ v ∈ A_all (cols t')).image cols) := by
        ext c; simp only [Rt, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨t', ht', rfl⟩, hv⟩; exact ⟨t', ⟨ht', hv⟩, rfl⟩
        · rintro ⟨t', ⟨ht', hv⟩, rfl⟩; exact ⟨⟨t', ht', rfl⟩, hv⟩
      rw [hRt_eq, card_image_of_injOn (fun t₁ _ t₂ _ h => hcols_inj h)]
      have hlt_split : (univ.filter fun t' : Fin m => t'.1 <= t.1 /\ v ∈ A_all (cols t')) =
          (univ.filter fun t' : Fin m => t'.1 < t.1 /\ v ∈ A_all (cols t')) ∪
          (if v ∈ A_all (cols t) then {t} else ∅) := by
        ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
        split_ifs with hv
        · simp only [mem_singleton]; constructor
          · rintro ⟨hle, hvt'⟩; by_cases heq : t' = t; exact Or.inr heq
            exact Or.inl ⟨lt_of_le_of_ne hle (fun h => heq (Fin.ext h)), hvt'⟩
          · rintro (⟨hlt, hvt'⟩ | rfl); exact ⟨le_of_lt hlt, hvt'⟩; exact ⟨le_rfl, hv⟩
        · simp only [notMem_empty, or_false]; constructor
          · rintro ⟨hle, hvt'⟩
            have hne : t' ≠ t := fun h => hv (h ▸ hvt')
            exact ⟨lt_of_le_of_ne hle (fun h => hne (Fin.ext h)), hvt'⟩
          · rintro ⟨hlt, hvt'⟩; exact ⟨le_of_lt hlt, hvt'⟩
      rw [hlt_split, card_union_of_disjoint]
      · simp only [filter_empty, card_empty, zero_add]; split_ifs <;> simp
      · split_ifs with hv
        · rw [disjoint_singleton_right]; intro h; have := (mF h).2.1; omega
        · exact disjoint_empty_right _
    let score : Fin 13 -> ℕ := fun v =>
      ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))).card -
      (((∅ : Finset (Fin k)).filter fun c => v ∈ A_all c).card +
       (univ.filter fun t' : Fin m => t'.1 < t.1 /\ v ∈ A_all (cols t')).card)
    have hhall : ∀ b : ℕ, ((A_all (cols t)).filter fun v => score v <= b).card <= b := by
      intro b
      by_cases hble : b + 1 <= (A_all (cols t)).card
      · have hcl' : ((A_all (cols t)).filter fun v =>
            ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
            (Rt.filter fun c' => v ∈ A_all c').card + (b + 1)).card < b + 1 := by
          have hRt_def : ∅ ∪ (univ.filter fun t' : Fin m => t'.1 <= t.1).image cols = Rt := empty_union _
          simpa only [CanLast, hRt_def] using hcl (b + 1) (by omega) hble
        have hle : ((A_all (cols t)).filter fun v => score v <= b).card <=
            ((A_all (cols t)).filter fun v =>
              ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
              (Rt.filter fun c' => v ∈ A_all c').card + (b + 1)).card := by
          refine card_le_card fun v hv => ?_
          obtain ⟨hvA, hsc⟩ := mF hv
          have hs := hscore_eq v; rw [if_pos hvA] at hs
          exact mFr ⟨hvA, by dsimp only [score] at hsc; omega⟩
        omega
      · have hle : ((A_all (cols t)).filter fun v => score v <= b).card <= (A_all (cols t)).card :=
          card_le_card (filter_subset _ _)
        omega
    obtain ⟨r, f, hfinj, hfimg, hfstair⟩ := exists_staircase_enum (A_all (cols t)) score hhall
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hsi := hfstair i
    have hfiA : f i ∈ A_all (cols t) := by rw [hfimg]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have hcl1 := hcl 1 (by omega) (Nat.succ_le_of_lt (card_pos.mpr ⟨f i, hfiA⟩))
    have hcl1' : ((A_all (cols t)).filter fun v =>
        ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
        (Rt.filter fun c' => v ∈ A_all c').card + 1).card < 1 := by
      simpa only [CanLast, Rt, empty_union] using hcl1
    have hge1 : ¬ (((L.filter fun e => e.card = 2 /\ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
        (Rt.filter fun c' => f i ∈ A_all c').card + 1) := by
      intro hlt
      have hpos : 1 <= ((A_all (cols t)).filter fun v =>
          ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
          (Rt.filter fun c' => v ∈ A_all c').card + 1).card :=
        card_pos.mpr ⟨f i, mFr ⟨hfiA, hlt⟩⟩
      omega
    have hs := hscore_eq (f i); rw [if_pos hfiA] at hs
    dsimp only [score] at hsi; omega
lemma exists_Phi_min_schedule_gen {k : ℕ} (hk8 : k <= 8)
    (P : B13) (avail : Fin 13 -> Fin k -> ℕ) (need : Fin 13 -> ℕ) (cap : Fin k -> ℕ)
    (hav_le13 : ∀ v c, avail v c <= 13)
    (cA cAv : ℕ) (fm : Finset (Fin k)) (A_fix : Fin k -> B13)
    (hex : ∃ A : Fin k -> B13,
      (∀ c, A c ⊆ P) /\
      (∀ c, ∀ v ∈ A c, 1 <= avail v c) /\
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
      (∀ c, (A c).card <= cap c) /\
      (∀ c ∈ fm, A c = A_fix c)) :
    ∃ A : Fin k -> B13,
      (∀ c, A c ⊆ P) /\
      (∀ c, ∀ v ∈ A c, 1 <= avail v c) /\
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
      (∀ c, (A c).card <= cap c) /\
      (∀ c ∈ fm, A c = A_fix c) /\
      (∀ v ∈ P, ∀ j1 j2 : Fin k, j1 ≠ j2 -> j1 ∉ fm -> j2 ∉ fm ->
        v ∈ A j1 -> 1 <= avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap j2 ->
        cA * (A j1).card + cAv * avail v j2 <= cA * ((A j2).card + 1) + cAv * avail v j1) := by
  let Valid : (Fin k -> B13) -> Prop := fun A =>
    (∀ c, A c ⊆ P) /\ (∀ c, ∀ v ∈ A c, 1 <= avail v c) /\
    (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
    (∀ c, (A c).card <= cap c) /\ (∀ c ∈ fm, A c = A_fix c)
  let phi : (Fin k -> B13) -> ℕ := fun A =>
    cA * (∑ c : Fin k, (A c).card ^ 2) + 2 * cAv * (∑ c : Fin k, ∑ v ∈ A c, (13 - avail v c))
  have hexn : ∃ n : ℕ, ∃ A : Fin k -> B13, Valid A /\ phi A = n := by
    obtain ⟨A₀, h1, h2, h3, h4, h5⟩ := hex; exact ⟨phi A₀, A₀, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  obtain ⟨A, hAV, hAphi⟩ := Nat.find_spec hexn
  have hAmin : ∀ A' : Fin k -> B13, Valid A' -> phi A <= phi A' := fun A' hA' =>
    hAphi ▸ Nat.find_min' hexn ⟨A', hA', rfl⟩
  obtain ⟨hAsub, hAval, hAdeg, hAcap, hAfix⟩ := hAV
  refine ⟨A, hAsub, hAval, hAdeg, hAcap, hAfix, ?_⟩
  intro v hvP j1 j2 hne hc1nf hc2nf hv1 hav2 hv2 hroom
  let A' : Fin k -> B13 := fun c =>
    if c = j1 then (A j1).erase v else if c = j2 then insert v (A j2) else A c
  have hA'V : Valid A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [A']; split_ifs
      · exact (erase_subset v _).trans (hAsub j1)
      · exact insert_subset hvP (hAsub j2)
      · exact hAsub c
    · intro c u hu; dsimp only [A'] at hu; split_ifs at hu with k1 k2
      · subst k1; exact hAval c u (mem_of_mem_erase hu)
      · subst k2; rcases mI hu with rfl | hu'; exact hav2; exact hAval c u hu'
      · exact hAval c u hu
    · intro u huP
      by_cases huv : u = v
      · subst huv
        have h1 : (univ.filter fun c : Fin k => u ∈ A' c) = insert j2 ((univ.filter fun c : Fin k => u ∈ A c).erase j1) := by
          ext c; simp only [A', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hc1 : c = j1
          · subst hc1; simp [hne]
          · by_cases hc2 : c = j2; subst hc2; simp [hne.symm]; simp [hc1, hc2]
        rw [h1]
        have hc2not : j2 ∉ (univ.filter fun c : Fin k => u ∈ A c).erase j1 := fun h => hv2 (mF (mem_erase.mp h).2).2
        have hc1in : j1 ∈ univ.filter fun c : Fin k => u ∈ A c := mFr ⟨mem_univ j1, hv1⟩
        rw [card_insert_of_notMem hc2not, card_erase_of_mem hc1in, hAdeg u huP]
        have hpos : 1 <= need u := by rw [← hAdeg u huP]; exact card_pos.mpr ⟨j1, hc1in⟩
        omega
      · have h1 : (univ.filter fun c : Fin k => u ∈ A' c) = univ.filter fun c : Fin k => u ∈ A c := by
          ext c; simp only [A', mem_filter, mem_univ, true_and]; split_ifs with k1 k2
          · subst k1; exact mem_erase.trans (by simp [huv])
          · subst k2; exact mem_insert.trans (by simp [huv])
          · rfl
        rw [h1, hAdeg u huP]
    · intro c; dsimp only [A']; split_ifs with k1 k2
      · subst k1; exact (card_erase_le).trans (hAcap c)
      · subst k2; rw [card_insert_of_notMem hv2]; exact hroom
      · exact hAcap c
    · intro c hc; dsimp only [A']
      have h1 : c ≠ j1 := fun h => hc1nf (h ▸ hc)
      have h2 : c ≠ j2 := fun h => hc2nf (h ▸ hc)
      simp [h1, h2, hAfix c hc]
  have hle := hAmin A' hA'V
  have hA1c : (A' j1).card + 1 = (A j1).card := by
    have h1 : A' j1 = (A j1).erase v := by simp [A']
    rw [h1, card_erase_of_mem hv1]; have := card_pos.mpr ⟨v, hv1⟩; omega
  have hA2c : (A' j2).card = (A j2).card + 1 := by
    have h1 : A' j2 = insert v (A j2) := by simp [A', hne.symm]
    rw [h1, card_insert_of_notMem hv2]
  have hS_sq := sum_update_two (fun c => (A c).card ^ 2) (fun c => (A' c).card ^ 2) j1 j2 hne
    (fun c h1 h2 => by simp [A', h1, h2])
  have hS_av := sum_update_two (fun c => ∑ u ∈ A c, (13 - avail u c))
    (fun c => ∑ u ∈ A' c, (13 - avail u c)) j1 j2 hne (fun c h1 h2 => by simp [A', h1, h2])
  have hA1av : (∑ u ∈ A' j1, (13 - avail u j1)) + (13 - avail v j1) = ∑ u ∈ A j1, (13 - avail u j1) := by
    have h1 : A' j1 = (A j1).erase v := by simp [A']
    rw [h1, add_comm]; exact add_sum_erase _ (fun u => 13 - avail u j1) hv1
  have hA2av : (∑ u ∈ A' j2, (13 - avail u j2)) = (∑ u ∈ A j2, (13 - avail u j2)) + (13 - avail v j2) := by
    have h1 : A' j2 = insert v (A j2) := by simp [A', hne.symm]
    rw [h1, sum_insert hv2, add_comm]
  have h13_1 := hav_le13 v j1; have h13_2 := hav_le13 v j2
  have hsq_z : ((∑ c : Fin k, (A' c).card ^ 2 : ℕ) : ℤ) - ((∑ c : Fin k, (A c).card ^ 2 : ℕ) : ℤ) =
      2 * (((A j2).card : ℤ) + 1 - ((A j1).card : ℤ)) := by
    have h1 : ((A' j1).card : ℤ) = ((A j1).card : ℤ) - 1 := by omega
    have h2 : ((A' j2).card : ℤ) = ((A j2).card : ℤ) + 1 := by omega
    have hs : ((∑ c : Fin k, (A' c).card ^ 2 : ℕ) : ℤ) + (((A j1).card : ℤ) ^ 2 + ((A j2).card : ℤ) ^ 2) =
        ((∑ c : Fin k, (A c).card ^ 2 : ℕ) : ℤ) + (((A' j1).card : ℤ) ^ 2 + ((A' j2).card : ℤ) ^ 2) := by
      exact_mod_cast hS_sq
    rw [h1, h2] at hs; linarith
  have hav_z : ((∑ c : Fin k, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) -
      ((∑ c : Fin k, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) =
      ((avail v j1 : ℤ) - (avail v j2 : ℤ)) := by
    have h1 : ((∑ u ∈ A' j1, (13 - avail u j1) : ℕ) : ℤ) + (13 - (avail v j1 : ℤ)) =
        ((∑ u ∈ A j1, (13 - avail u j1) : ℕ) : ℤ) := by
      have : ((∑ u ∈ A' j1, (13 - avail u j1) : ℕ) : ℤ) + ((13 - avail v j1 : ℕ) : ℤ) =
          ((∑ u ∈ A j1, (13 - avail u j1) : ℕ) : ℤ) := by exact_mod_cast hA1av
      omega
    have h2 : ((∑ u ∈ A' j2, (13 - avail u j2) : ℕ) : ℤ) =
        ((∑ u ∈ A j2, (13 - avail u j2) : ℕ) : ℤ) + (13 - (avail v j2 : ℤ)) := by
      have : ((∑ u ∈ A' j2, (13 - avail u j2) : ℕ) : ℤ) =
          ((∑ u ∈ A j2, (13 - avail u j2) : ℕ) : ℤ) + ((13 - avail v j2 : ℕ) : ℤ) := by exact_mod_cast hA2av
      omega
    have hs : ((∑ c : Fin k, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) +
        (((∑ u ∈ A j1, (13 - avail u j1) : ℕ) : ℤ) + ((∑ u ∈ A j2, (13 - avail u j2) : ℕ) : ℤ)) =
        ((∑ c : Fin k, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) +
        (((∑ u ∈ A' j1, (13 - avail u j1) : ℕ) : ℤ) + ((∑ u ∈ A' j2, (13 - avail u j2) : ℕ) : ℤ)) := by
      exact_mod_cast hS_av
    linarith
  have hlez : (phi A : ℤ) <= (phi A' : ℤ) := by exact_mod_cast hle
  have hp1 : (phi A : ℤ) = (cA : ℤ) * ((∑ c : Fin k, (A c).card ^ 2 : ℕ) : ℤ) +
      2 * (cAv : ℤ) * ((∑ c : Fin k, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) := by push_cast [phi]; ring
  have hp2 : (phi A' : ℤ) = (cA : ℤ) * ((∑ c : Fin k, (A' c).card ^ 2 : ℕ) : ℤ) +
      2 * (cAv : ℤ) * ((∑ c : Fin k, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) := by push_cast [phi]; ring
  have hdiff : (0 : ℤ) <= 2 * ((cA : ℤ) * ((A j2).card + 1 : ℤ) - (cA : ℤ) * ((A j1).card : ℤ) +
      (cAv : ℤ) * ((avail v j1 : ℤ) - (avail v j2 : ℤ))) := by
    have : (phi A' : ℤ) - (phi A : ℤ) = 2 * ((cA : ℤ) * ((A j2).card + 1 : ℤ) - (cA : ℤ) * ((A j1).card : ℤ) +
        (cAv : ℤ) * ((avail v j1 : ℤ) - (avail v j2 : ℤ))) := by
      rw [hp1, hp2]; linear_combination (cA : ℤ) * hsq_z + 2 * (cAv : ℤ) * hav_z
    linarith
  have _ := hk8
  zify; linarith
lemma two_mul_L2_eq (L : Finset B13)
    (hsize : ∀ a ∈ L, 2 <= a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e) (hb4 : ∀ b ∈ L, b.card <= 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5) :
    2 * (L.filter fun e => e.card = 2).card = 96 - 6 * (L.filter fun b => b.card = 3).card := by
  have h78 : 3 * (L.filter fun b => b.card = 4).card +
      2 * (L.filter fun b => 3 <= b.card).card + L.card = 78 := by
    convert count_4_3_eq_78 L hsize hlin hcov hb4
  have hL3_split : (L.filter fun b => 3 <= b.card).card =
      (L.filter fun b => b.card = 4).card + (L.filter fun b => b.card = 3).card := by
    have hu : (L.filter fun b => 3 <= b.card) =
        (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) := by
      ext b; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hbL, hb3⟩; have hb4' := hb4 b hbL
        by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
    have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mF h1).2; have := (mF h2).2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd] at hc; exact hc
  have hL_split : L.card = (L.filter fun e => e.card = 2).card + (L.filter fun b => 3 <= b.card).card := by
    have hu : L = (L.filter fun e => e.card = 2) ∪ (L.filter fun b => 3 <= b.card) := by
      ext b; simp only [mem_union, mem_filter]
      constructor
      · intro hbL; have h2 := hsize b hbL
        by_cases h : b.card = 2; exact Or.inl ⟨hbL, h⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, _⟩ | ⟨hbL, _⟩) <;> exact hbL
    have hd : Disjoint (L.filter fun e => e.card = 2) (L.filter fun b => 3 <= b.card) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mF h1).2; have := (mF h2).2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd] at hc; exact hc
  omega
lemma pair_eq_S_out (L : Finset B13)
    (hsize : ∀ a ∈ L, 2 <= a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e) (hb4 : ∀ b ∈ L, b.card <= 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (P : B13) :
    let L2 := L.filter fun e => e.card = 2
    let n3 := (L.filter fun b => b.card = 3).card
    let non_e2 := (P.offDiag.filter fun p => ({p.1, p.2} : B13) ∉ L2).card
    let S_out := 2 * (L2.filter fun e => Disjoint e P).card
    2 * (∑ v ∈ P, (L.filter fun e => e.card = 2 /\ v ∈ e).card) + non_e2 + S_out =
      P.card * (P.card - 1) + (96 - 6 * n3) := by
  intro L2 n3 non_e2 S_out
  have hL2_eq : 2 * L2.card = 96 - 6 * n3 := two_mul_L2_eq L hsize hlin hcov hb4 hn4
  let L2_in := L2.filter fun e => e ⊆ P
  let L2_cross := L2.filter fun e => (e ∩ P).card = 1
  let L2_out := L2.filter fun e => Disjoint e P
  have hpart_L2 : L2_in.card + L2_cross.card + L2_out.card = L2.card := by
    have hu : L2 = L2_in ∪ (L2_cross ∪ L2_out) := by
      ext e; simp only [L2_in, L2_cross, L2_out, mem_union, mem_filter]
      constructor
      · intro he; have he2 : e.card = 2 := (mF he).2
        have hle : (e ∩ P).card <= 2 := (card_le_card inter_subset_left).trans (by omega)
        by_cases h2 : (e ∩ P).card = 2
        · left; refine ⟨he, ?_⟩
          have heq : e ∩ P = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact heq ▸ inter_subset_right
        · by_cases h1 : (e ∩ P).card = 1
          · right; left; exact ⟨he, h1⟩
          · right; right; exact ⟨he, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint L2_in (L2_cross ∪ L2_out) := disjoint_left.mpr fun e h1 h2 => by
      have he2 : e.card = 2 := (mF (mF h1).1).2
      have hsub := (mF h1).2
      have hi2 : (e ∩ P).card = 2 := by rw [inter_eq_left.mpr hsub]; exact he2
      rcases mem_union.mp h2 with hc | ho
      · have := (mF hc).2; omega
      · have := disjoint_iff_inter_eq_empty.mp (mF ho).2; rw [this, card_empty] at hi2; omega
    have hd2 : Disjoint L2_cross L2_out := disjoint_left.mpr fun e h1 h2 => by
      have h1' := (mF h1).2
      have h2' := disjoint_iff_inter_eq_empty.mp (mF h2).2
      rw [h2', card_empty] at h1'; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2] at hc; omega
  have hsum_P : ∑ v ∈ P, (L.filter fun e => e.card = 2 /\ v ∈ e).card = 2 * L2_in.card + L2_cross.card := by
    have h1 : ∑ v ∈ P, (L.filter fun e => e.card = 2 /\ v ∈ e).card = ∑ e ∈ L2, (e ∩ P).card := by
      have hlhs : ∑ v ∈ P, (L.filter fun e => e.card = 2 /\ v ∈ e).card =
          ∑ v ∈ P, ∑ e ∈ L2, if v ∈ e then 1 else 0 := sum_congr rfl fun v _ => by
        rw [sum_boole, Nat.cast_id]; congr 1; ext e; simp [L2, and_assoc]
      have hrhs : ∑ e ∈ L2, (e ∩ P).card = ∑ e ∈ L2, ∑ v ∈ P, if v ∈ e then 1 else 0 :=
        sum_congr rfl fun e _ => by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
      rw [hlhs, hrhs, sum_comm]
    rw [h1]
    have hu : L2 = L2_in ∪ (L2_cross ∪ L2_out) := by
      ext e; simp only [L2_in, L2_cross, L2_out, mem_union, mem_filter]
      constructor
      · intro he; have he2 : e.card = 2 := (mF he).2
        have hle : (e ∩ P).card <= 2 := (card_le_card inter_subset_left).trans (by omega)
        by_cases h2 : (e ∩ P).card = 2
        · left; refine ⟨he, ?_⟩
          have heq : e ∩ P = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact heq ▸ inter_subset_right
        · by_cases h1 : (e ∩ P).card = 1; right; left; exact ⟨he, h1⟩
          right; right; exact ⟨he, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint L2_in (L2_cross ∪ L2_out) := disjoint_left.mpr fun e h1 h2 => by
      have he2 : e.card = 2 := (mF (mF h1).1).2
      have hi2 : (e ∩ P).card = 2 := by rw [inter_eq_left.mpr (mF h1).2]; exact he2
      rcases mem_union.mp h2 with hc | ho
      · have := (mF hc).2; omega
      · have := disjoint_iff_inter_eq_empty.mp (mF ho).2; rw [this, card_empty] at hi2; omega
    have hd2 : Disjoint L2_cross L2_out := disjoint_left.mpr fun e h1 h2 => by
      have h1' := (mF h1).2; have h2' := disjoint_iff_inter_eq_empty.mp (mF h2).2
      rw [h2', card_empty] at h1'; omega
    rw [hu, sum_union hd1, sum_union hd2]
    have s_in : ∑ e ∈ L2_in, (e ∩ P).card = 2 * L2_in.card := by
      calc ∑ e ∈ L2_in, (e ∩ P).card = ∑ _e ∈ L2_in, 2 := sum_congr rfl fun e he => by
            rw [inter_eq_left.mpr (mF he).2]; exact (mF (mF he).1).2
        _ = 2 * L2_in.card := by simp [mul_comm]
    have s_cr : ∑ e ∈ L2_cross, (e ∩ P).card = L2_cross.card := by
      calc ∑ e ∈ L2_cross, (e ∩ P).card = ∑ _e ∈ L2_cross, 1 := sum_congr rfl fun e he => (mF he).2
        _ = L2_cross.card := by simp
    have s_out : ∑ e ∈ L2_out, (e ∩ P).card = 0 := sum_eq_zero fun e he => by
      rw [disjoint_iff_inter_eq_empty.mp (mF he).2, card_empty]
    rw [s_in, s_cr, s_out]; omega
  have h2in : 2 * L2_in.card + non_e2 = P.card * (P.card - 1) := by
    let P_e2 := P.offDiag.filter fun p => ({p.1, p.2} : B13) ∈ L2
    have hsplit : P_e2.card + non_e2 = P.offDiag.card := by
      have hu : P.offDiag = P_e2 ∪ P.offDiag.filter (fun p => ({p.1, p.2} : B13) ∉ L2) := by
        ext p; simp only [P_e2, mem_union, mem_filter]; tauto
      have hd : Disjoint P_e2 (P.offDiag.filter fun p => ({p.1, p.2} : B13) ∉ L2) :=
        disjoint_left.mpr fun p h1 h2 => (mF h2).2 (mF h1).2
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint hd] at hc; exact hc.symm
    have hoff : P.offDiag.card = P.card * (P.card - 1) := by
      rw [offDiag_card]; cases P.card with | zero => simp | succ n => simp [Nat.mul_succ]
    have hP_e2 : P_e2.card = 2 * L2_in.card := by
      have hfib : P_e2.card = ∑ e ∈ L2_in, (P_e2.filter fun p => ({p.1, p.2} : B13) = e).card := by
        rw [← card_biUnion]
        · congr 1; ext p; simp only [mem_biUnion, mem_filter]
          constructor
          · intro hp; obtain ⟨hpO, hpL⟩ := mF hp
            obtain ⟨hp1, hp2, _⟩ := mem_offDiag.mp hpO
            refine ⟨{p.1, p.2}, mFr ⟨hpL, fun z hz => by rcases mI hz with rfl | hz'; exact hp1; rw [mS hz']; exact hp2⟩, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro e₁ _ e₂ _ hne; exact disjoint_left.mpr fun p h1 h2 => hne ((mF h1).2.symm.trans (mF h2).2)
      rw [hfib]
      calc ∑ e ∈ L2_in, (P_e2.filter fun p => ({p.1, p.2} : B13) = e).card
          = ∑ _e ∈ L2_in, 2 := sum_congr rfl fun e he => by
            obtain ⟨heL2, heP⟩ := mF he
            obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mF heL2).2
            have hset : (P_e2.filter fun p => ({p.1, p.2} : B13) = {x, y}) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩; simp only [P_e2, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _, hab⟩, _⟩, heq⟩
                have ha : a ∈ ({x, y} : B13) := heq ▸ mem_insert_self a {b}
                have hb : b ∈ ({x, y} : B13) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
                rcases mI ha with rfl | ha' <;> rcases mI hb with rfl | hb'
                · exact absurd rfl hab
                · rw [mS hb']; exact Or.inl ⟨rfl, rfl⟩
                · rw [mS ha']; exact Or.inr ⟨rfl, rfl⟩
                · exact absurd ((mS ha').trans (mS hb').symm) hab
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨heP (mem_insert_self _ _), heP (mem_insert_of_mem (mem_singleton_self _)), hxy⟩, heL2⟩, rfl⟩
                · exact ⟨⟨⟨heP (mem_insert_of_mem (mem_singleton_self _)), heP (mem_insert_self _ _), hxy.symm⟩, by rw [pair_comm]; exact heL2⟩, pair_comm _ _⟩
            rw [hset, card_pair (fun h => hxy (Prod.mk.inj h).1)]
        _ = 2 * L2_in.card := by simp [mul_comm]
    omega
  dsimp only [S_out, L2_out] at *; omega

lemma exists_w2min_col_h2_k8 (L : Finset B13)
    (hb4 : ∀ b ∈ L, b.card <= 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL3_lo : 12 <= (L.filter fun b => 3 <= b.card).card)
    (hL3_hi : (L.filter fun b => 3 <= b.card).card <= 13)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 /\ b₂.card = 4 /\ b₃.card = 4 /\
      Disjoint b₁ b₂ /\ Disjoint b₁ b₃ /\ Disjoint b₂ b₃)
    {k : ℕ} (hk : 6 <= k /\ k <= 8)
    (hexk : ∃ c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin k,
      ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 <= b.card
    let n3 := (L.filter fun b => b.card = 3).card
    ∃ c3 : ↑L3 -> Fin k,
      let S := fun c : Fin k => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
      let a := fun c : Fin k => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card
      let b := fun c : Fin k => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card
      let w := fun c : Fin k => (S c).card
      (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
      (∀ i j : Fin k, i <= j -> w j <= w i) /\
      (∀ c, w c = 4 * a c + 3 * b c) /\
      (∀ c, a c <= 2) /\
      (∑ c : Fin k, a c = 5) /\
      (∑ c : Fin k, b c = n3) /\
      (7 <= n3 /\ n3 <= 8) /\
      (∀ c, 3 <= w c) /\
      (∀ c, w c <= 13) /\
      (∀ (j1 j2 : Fin k) (A : ↑L3), c3 A = j1 -> w j2 + A.1.card < w j1 -> (A.1 ∩ S j2).Nonempty) /\
      (∀ c, w c <= 4 -> (L3.attach.filter fun A => c3 A = c).card = 1) := by
  intro L3 n3
  have hn3_eq : L3.card = 5 + n3 := by
    let L4 := L.filter fun b => b.card = 4
    let L3_3 := L.filter fun b => b.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by
      have := (mF h1).2; have := (mF h2).2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd] at hc; change L3.card = L4.card + n3 at hc; change L4.card = 5 at hn4; omega
  have hn3_rng : 7 <= n3 /\ n3 <= 8 := by change 12 <= L3.card at hL3_lo; change L3.card <= 13 at hL3_hi; omega
  let Sfn : (↑L3 -> Fin k) -> Fin k -> B13 := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 -> Fin k) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> col A ≠ col B
  have hVne : Valid.Nonempty := by obtain ⟨c0, hc0⟩ := hexk; exact ⟨c0, mFr ⟨mem_univ c0, hc0⟩⟩
  obtain ⟨c0, hc0V, hc0min⟩ := exists_min_image Valid (fun col => ∑ c : Fin k, (Sfn col c).card ^ 2) hVne
  obtain ⟨perm, hperm⟩ := exists_monotone_perm k (fun c => 13 - (Sfn c0 c).card)
  let c3 : ↑L3 -> Fin k := fun A => perm.symm (c0 A)
  have hc0 : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c0 A ≠ c0 B := (mF hc0V).2
  have hc3 : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B := fun A B hAB hi h =>
    hc0 A B hAB hi (perm.symm.injective h)
  have hSfn_eq : ∀ c : Fin k, Sfn c3 c = Sfn c0 (perm c) := fun c => by
    simp only [Sfn, c3]; congr 1; ext A; simp [Equiv.symm_apply_eq]
  have hc3min : ∀ col ∈ Valid, ∑ c : Fin k, (Sfn c3 c).card ^ 2 <= ∑ c : Fin k, (Sfn col c).card ^ 2 := by
    intro col hcol
    have hsum_eq : ∑ c : Fin k, (Sfn c3 c).card ^ 2 = ∑ c : Fin k, (Sfn c0 c).card ^ 2 := by
      calc ∑ c : Fin k, (Sfn c3 c).card ^ 2 = ∑ c : Fin k, (Sfn c0 (perm c)).card ^ 2 :=
            sum_congr rfl fun c _ => by rw [hSfn_eq c]
        _ = ∑ c : Fin k, (Sfn c0 c).card ^ 2 := Equiv.sum_comp perm (fun c => (Sfn c0 c).card ^ 2)
    rw [hsum_eq]; exact hc0min col hcol
  let S := Sfn c3
  let a := fun c : Fin k => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card
  let b := fun c : Fin k => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card
  let w := fun c : Fin k => (S c).card
  have hw_le13 : ∀ c : Fin k, w c <= 13 := fun c => (card_le_card (subset_univ (S c))).trans (by simp)
  have hw_sort : ∀ i j : Fin k, i <= j -> w j <= w i := fun i j hij => by
    have h1 := hperm i j hij
    have hle1 : (Sfn c0 (perm i)).card <= 13 := (card_le_card (subset_univ _)).trans (by simp)
    have hle2 : (Sfn c0 (perm j)).card <= 13 := (card_le_card (subset_univ _)).trans (by simp)
    change (Sfn c3 j).card <= (Sfn c3 i).card; rw [hSfn_eq i, hSfn_eq j]; omega
  have hpw_c : ∀ c : Fin k, ((L3.attach.filter fun A => c3 A = c) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
    intro c A hA B hB hne; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
    exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mF hA).2.trans (mF hB).2.symm)
  have hw_eq : ∀ c : Fin k, w c = 4 * a c + 3 * b c := fun c => by
    change ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card = 4 * a c + 3 * b c
    rw [card_biUnion (hpw_c c)]
    let F4 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 3
    have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
      ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · intro hc; have hL := (mem_L3_filter rfl A).1; have h3 := (mem_L3_filter rfl A).2; have h4 := hb4 A.1 hL
        by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mF h1).2.2; have := (mF h2).2.2; omega
    have h4s : ∑ A ∈ F4, A.1.card = 4 * a c := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mF hA).2.2
        _ = 4 * a c := by simp [a, F4, mul_comm]
    have h3s : ∑ A ∈ F3, A.1.card = 3 * b c := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mF hA).2.2
        _ = 3 * b c := by simp [b, F3, mul_comm]
    rw [hu, sum_union hd, h4s, h3s]
  have ha_le2 : ∀ c : Fin k, a c <= 2 := fun c => by
    by_contra hgt
    have h3 : 3 <= (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card := by dsimp only [a] at hgt; omega
    obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq h3
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
    have hm1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y, X ∈ L3.attach.filter (fun A => c3 A = c /\ A.1.card = 4) ->
        Y ∈ L3.attach.filter (fun A => c3 A = c /\ A.1.card = 4) -> X ≠ Y -> Disjoint X.1 Y.1 :=
      fun X Y hX hY hXY => by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huX, huY⟩ := hnd
        exact hc3 X Y hXY ⟨u, mem_inter.mpr ⟨huX, huY⟩⟩ ((mF hX).2.1.trans (mF hY).2.1.symm)
    exact hno3 ⟨A₁.1, (mem_L3_filter rfl A₁).1, A₂.1, (mem_L3_filter rfl A₂).1, A₃.1, (mem_L3_filter rfl A₃).1,
      (mF hm1).2.2, (mF hm2).2.2, (mF hm3).2.2,
      hdisj A₁ A₂ hm1 hm2 h12, hdisj A₁ A₃ hm1 hm3 h13, hdisj A₂ A₃ hm2 hm3 h23⟩
  have hsum_a : ∑ c : Fin k, a c = 5 := by
    have h1 : ∑ c : Fin k, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
      dsimp only [a]; rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
      · intro j1 _ j2 _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mF h1).2.1.symm.trans (mF h2).2.1)
    have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun b => b.card = 4).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mFr ⟨(mem_L3_filter rfl A).1, (mF hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro b hb; refine ⟨⟨b, mFr ⟨(mF hb).1, by have := (mF hb).2; omega⟩⟩,
          mFr ⟨mem_attach _ _, (mF hb).2⟩, rfl⟩
    rw [h1, h2, hn4]
  have hsum_b : ∑ c : Fin k, b c = n3 := by
    have h1 : ∑ c : Fin k, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
      dsimp only [b]; rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
      · intro j1 _ j2 _ hne; exact disjoint_left.mpr fun A h1 h2 =>
          hne ((mF h1).2.1.symm.trans (mF h2).2.1)
    have h2 : (L3.attach.filter fun A => A.1.card = 3).card = (L.filter fun b => b.card = 3).card := by
      refine card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact mFr ⟨(mem_L3_filter rfl A).1, (mF hA).2⟩
      · intro A₁ _ A₂ _ h; exact Subtype.ext h
      · intro b hb; refine ⟨⟨b, mFr ⟨(mF hb).1, by have := (mF hb).2; omega⟩⟩,
          mFr ⟨mem_attach _ _, (mF hb).2⟩, rfl⟩
    rw [h1, h2]
  have hw2_inter : ∀ (j1 j2 : Fin k) (A : ↑L3), c3 A = j1 -> w j2 + A.1.card < w j1 -> (A.1 ∩ S j2).Nonempty := by
    intro j1 j2 A hcA hlt; by_contra hemp
    have hdj : Disjoint A.1 (S j2) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hemp)
    have hne12 : j1 ≠ j2 := fun h => by rw [h] at hlt; omega
    let c3' : ↑L3 -> Fin k := fun X => if X = A then j2 else c3 X
    have hc3'V : c3' ∈ Valid := by
      refine mFr ⟨mem_univ c3', fun X Y hXY hi => ?_⟩
      dsimp only [c3']; by_cases hX : X = A <;> by_cases hY : Y = A <;> simp only [hX, hY, ↓reduceIte]
      · exact absurd (hX.trans hY.symm) hXY
      · intro h; subst hX; obtain ⟨u, hu⟩ := hi; obtain ⟨huA, huY⟩ := mem_inter.mp hu
        exact disjoint_left.mp hdj huA (mem_biUnion.mpr ⟨Y, mFr ⟨mem_attach _ _, h.symm⟩, huY⟩)
      · intro h; subst hY; obtain ⟨u, hu⟩ := hi; obtain ⟨huX, huA⟩ := mem_inter.mp hu
        exact disjoint_left.mp hdj huA (mem_biUnion.mpr ⟨X, mFr ⟨mem_attach _ _, h⟩, huX⟩)
      · exact hc3 X Y hXY hi
    have hmin := hc3min c3' hc3'V
    have hSfn_c1 : Sfn c3' j1 = S j1 \ A.1 := by
      ext u; simp only [Sfn, S, mem_biUnion, mem_filter, mem_attach, true_and, mem_sdiff]
      constructor
      · rintro ⟨X, hcX, huX⟩; dsimp only [c3'] at hcX
        have hXA : X ≠ A := fun h => by rw [if_pos h] at hcX; exact hne12 hcX.symm
        rw [if_neg hXA] at hcX
        exact ⟨⟨X, hcX, huX⟩, fun huA => hc3 X A hXA ⟨u, mem_inter.mpr ⟨huX, huA⟩⟩ (hcX.trans hcA.symm)⟩
      · rintro ⟨⟨X, hcX, huX⟩, huA⟩; have hXA : X ≠ A := fun h => huA (h ▸ huX)
        exact ⟨X, by dsimp only [c3']; rw [if_neg hXA]; exact hcX, huX⟩
    have hAsub1 : A.1 ⊆ S j1 := fun u hu => mem_biUnion.mpr ⟨A, mFr ⟨mem_attach _ _, hcA⟩, hu⟩
    have hcard_c1 : (Sfn c3' j1).card = w j1 - A.1.card := by rw [hSfn_c1, card_sdiff_of_subset hAsub1]
    have hSfn_c2 : Sfn c3' j2 = S j2 ∪ A.1 := by
      ext u; simp only [Sfn, S, mem_biUnion, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · rintro ⟨X, hcX, huX⟩; dsimp only [c3'] at hcX
        by_cases hXA : X = A; exact Or.inr (hXA ▸ huX); rw [if_neg hXA] at hcX; exact Or.inl ⟨X, hcX, huX⟩
      · rintro (⟨X, hcX, huX⟩ | huA)
        · have hXA : X ≠ A := fun h => hne12 (hcA.symm.trans (h ▸ hcX))
          exact ⟨X, by dsimp only [c3']; rw [if_neg hXA]; exact hcX, huX⟩
        · exact ⟨A, by simp [c3'], huA⟩
    have hcard_c2 : (Sfn c3' j2).card = w j2 + A.1.card := by rw [hSfn_c2, card_union_of_disjoint hdj.symm]
    have hSfn_other : ∀ c : Fin k, c ≠ j1 -> c ≠ j2 -> Sfn c3' c = Sfn c3 c := by
      intro c h1 h2; ext u; simp only [Sfn, mem_biUnion, mem_filter, mem_attach, true_and]
      constructor
      · rintro ⟨X, hcX, huX⟩; have hcX' : (if X = A then j2 else c3 X) = c := hcX
        by_cases hXA : X = A; rw [if_pos hXA] at hcX'; exact absurd hcX'.symm h2
        rw [if_neg hXA] at hcX'; exact ⟨X, hcX', huX⟩
      · rintro ⟨X, hcX, huX⟩; have hXA : X ≠ A := fun h => h1 (hcX.symm.trans (h ▸ hcA))
        exact ⟨X, by change (if X = A then j2 else c3 X) = c; rw [if_neg hXA]; exact hcX, huX⟩
    have hsum_upd := sum_update_two (fun c => (Sfn c3 c).card ^ 2) (fun c => (Sfn c3' c).card ^ 2) j1 j2 hne12
      (fun c h1 h2 => by rw [hSfn_other c h1 h2])
    have hsq_le : w j1 ^ 2 + w j2 ^ 2 <= (Sfn c3' j1).card ^ 2 + (Sfn c3' j2).card ^ 2 := by
      have hmin' : ∑ c : Fin k, (Sfn c3 c).card ^ 2 <= ∑ c : Fin k, (Sfn c3' c).card ^ 2 := hmin
      change (Sfn c3 j1).card ^ 2 + (Sfn c3 j2).card ^ 2 <= _; omega
    have hApos : 0 < A.1.card := by have := (mem_L3_filter rfl A).2; omega
    have h1z : (w j1 : ℤ) ^ 2 + (w j2 : ℤ) ^ 2 <= ((Sfn c3' j1).card : ℤ) ^ 2 + ((Sfn c3' j2).card : ℤ) ^ 2 := by exact_mod_cast hsq_le
    have hc1z : ((Sfn c3' j1).card : ℤ) = (w j1 : ℤ) - (A.1.card : ℤ) := by omega
    have hc2z : ((Sfn c3' j2).card : ℤ) = (w j2 : ℤ) + (A.1.card : ℤ) := by omega
    rw [hc1z, hc2z] at h1z; nlinarith
  have hw_ge3 : ∀ c : Fin k, 3 <= w c := fun c => by
    by_contra hlt
    have hw0 : w c = 0 := by have hw := hw_eq c; by_cases ha : a c = 0 <;> omega
    have hsum_m : ∑ c' : Fin k, (a c' + b c') = 5 + n3 := by rw [sum_add_distrib, hsum_a, hsum_b]
    have hbig : ∃ j1 : Fin k, 2 <= a j1 + b j1 := by
      by_contra hall; push Not at hall
      have hle : ∑ c' : Fin k, (a c' + b c') <= k := by
        calc ∑ c' : Fin k, (a c' + b c') <= ∑ _c' : Fin k, 1 := sum_le_sum fun c' _ => by have := hall c'; omega
          _ = k := by simp
      omega
    obtain ⟨j1, hge2⟩ := hbig
    have hw1 : 6 <= w j1 := by have := hw_eq j1; omega
    have hne1 : (L3.attach.filter fun A => c3 A = j1).Nonempty := by
      have hS1 : (S j1).Nonempty := card_pos.mp (by change 0 < w j1; omega)
      obtain ⟨u, hu⟩ := hS1; obtain ⟨A, hA, _⟩ := mem_biUnion.mp hu; exact ⟨A, hA⟩
    obtain ⟨A, hA⟩ := hne1
    have hA4 : A.1.card <= 4 := hb4 A.1 (mem_L3_filter rfl A).1
    obtain ⟨u, hu⟩ := hw2_inter j1 c A (mF hA).2 (by omega)
    have hpos : 0 < w c := card_pos.mpr ⟨u, (mem_inter.mp hu).2⟩; omega
  have hlight_one : ∀ c : Fin k, w c <= 4 -> (L3.attach.filter fun A => c3 A = c).card = 1 := fun c hle4 => by
    have hsum1 : a c + b c = 1 := by have := hw_eq c; have := hw_ge3 c; omega
    let F4 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c /\ A.1.card = 3
    have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
      ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · intro hc; have hL := (mem_L3_filter rfl A).1; have h3 := (mem_L3_filter rfl A).2; have h4 := hb4 A.1 hL
        by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mF h1).2.2; have := (mF h2).2.2; omega
    rw [hu, card_union_of_disjoint hd]; exact hsum1
  exact ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one⟩
structure C2 (k : ℕ) where
  L : Finset B13
  L3 : Finset B13
  hL3_def : L3 = L.filter fun b => 3 <= b.card
  hsize : ∀ a ∈ L, 2 <= a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1
  hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e
  hb4 : ∀ b ∈ L, b.card <= 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hW12 : 12 <= (L3.biUnion id).card
  hL3_lo : 12 <= L3.card
  hL3_hi : L3.card <= 13
  hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 /\ b₂.card = 4 /\ b₃.card = 4 /\
    Disjoint b₁ b₂ /\ Disjoint b₁ b₃ /\ Disjoint b₂ b₃
  hk_rng : k = 7 \/ k = 8
  hn3_eq : (L.filter fun b => b.card = 3).card = k
  c3 : ↑L3 -> Fin k
  hc3 : ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B
  S : Fin k -> B13
  hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  a : Fin k -> ℕ
  b : Fin k -> ℕ
  w : Fin k -> ℕ
  ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card
  hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card
  hw_def : ∀ c, w c = (S c).card
  hw_sort : ∀ i j : Fin k, i <= j -> w j <= w i
  hw_eq : ∀ c, w c = 4 * a c + 3 * b c
  ha_le2 : ∀ c, a c <= 2
  hsum_a : ∑ c : Fin k, a c = 5
  hsum_b : ∑ c : Fin k, b c = k
  hw_ge3 : ∀ c, 3 <= w c
  hw_le13 : ∀ c, w c <= 13
  hw2_inter : ∀ (j1 j2 : Fin k) (A : ↑L3), c3 A = j1 -> w j2 + A.1.card < w j1 -> (A.1 ∩ S j2).Nonempty
  hlight_one : ∀ c, w c <= 4 -> (L3.attach.filter fun A => c3 A = c).card = 1
  hQ10 : 2 <= (univ.filter fun v : Fin 13 => 10 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card).card
namespace C2
variable {k : ℕ} (ctx : C2 k)
abbrev L2 : Finset B13 := ctx.L.filter fun e => e.card = 2
abbrev d2 (v : Fin 13) : ℕ := (ctx.L.filter fun e => e.card = 2 /\ v ∈ e).card
abbrev d4 (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 4 /\ v ∈ b).card
abbrev d3 (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 3 /\ v ∈ b).card
abbrev P : B13 := univ.filter fun v : Fin 13 => 14 - k <= ctx.d2 v
abbrev Q10 : B13 := univ.filter fun v : Fin 13 => 10 <= ctx.d2 v
abbrev m (c : Fin k) : ℕ := ctx.a c + ctx.b c
abbrev av (v : Fin 13) (c : Fin k) : ℕ :=
  ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card
abbrev inS (v : Fin 13) : Finset (Fin k) := univ.filter fun c => v ∈ ctx.S c
lemma deg12 (v : Fin 13) : ctx.d2 v + 3 * ctx.d4 v + 2 * ctx.d3 v = 12 :=
  deg_eq_12_gen ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 v
lemma d2_le12 (v : Fin 13) : ctx.d2 v <= 12 := by have := ctx.deg12 v; omega
lemma d2_ne11 (v : Fin 13) : ctx.d2 v ≠ 11 := by have := ctx.deg12 v; omega
lemma d2_12_unique {u w : Fin 13} (hu : ctx.d2 u = 12) (hw : ctx.d2 w = 12) : u = w := by
  by_contra hne
  have hnot : ∀ x : Fin 13, ctx.d2 x = 12 -> x ∉ ctx.L3.biUnion id := fun x hx hmem => by
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hmem
    have hbL := (mF (ctx.hL3_def ▸ hb)).1; have hb3 := (mF (ctx.hL3_def ▸ hb)).2
    have hb4 := ctx.hb4 b hbL; have hd := ctx.deg12 x
    by_cases h4 : b.card = 4
    · have : 1 <= ctx.d4 x := card_pos.mpr ⟨b, mFr ⟨hbL, h4, hxb⟩⟩; omega
    · have : 1 <= ctx.d3 x := card_pos.mpr ⟨b, mFr ⟨hbL, by omega, hxb⟩⟩; omega
  have hsub : ctx.L3.biUnion id ⊆ univ \ {u, w} := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun h => by
      rcases mI h with rfl | h'; exact hnot _ hu hx; rw [mS h'] at hx; exact hnot _ hw hx⟩
  have hc := (card_le_card hsub).trans (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hne])
  have := ctx.hW12; omega
lemma sum_w_eq : ∑ c : Fin k, ctx.w c = 20 + 3 * k := by
  calc ∑ c : Fin k, ctx.w c = ∑ c : Fin k, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_eq c
    _ = 4 * ∑ c : Fin k, ctx.a c + 3 * ∑ c : Fin k, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 20 + 3 * k := by rw [ctx.hsum_a, ctx.hsum_b]
lemma sum_m_eq : ∑ c : Fin k, ctx.m c = 5 + k := by
  calc ∑ c : Fin k, ctx.m c = ∑ c : Fin k, ctx.a c + ∑ c : Fin k, ctx.b c := sum_add_distrib
    _ = 5 + k := by rw [ctx.hsum_a, ctx.hsum_b]
lemma m_ge1 (c : Fin k) : 1 <= ctx.m c := by
  have := ctx.hw_ge3 c; have := ctx.hw_eq c; dsimp only [m]; omega
lemma m_eq_filter_card (c : Fin k) :
    ctx.m c = (ctx.L3.attach.filter fun A => ctx.c3 A = c).card := by
  let F4 := ctx.L3.attach.filter fun A => ctx.c3 A = c /\ A.1.card = 4
  let F3 := ctx.L3.attach.filter fun A => ctx.c3 A = c /\ A.1.card = 3
  have hu : ctx.L3.attach.filter (fun A => ctx.c3 A = c) = F4 ∪ F3 := by
    ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
    constructor
    · intro hc; have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2
      have h4 := ctx.hb4 A.1 hL
      by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
    have := (mF h1).2.2; have := (mF h2).2.2; omega
  rw [hu, card_union_of_disjoint hd]; dsimp only [m]; rw [ctx.ha_def c, ctx.hb_def c]
lemma inS_card (v : Fin 13) : (ctx.inS v).card = ctx.d4 v + ctx.d3 v := by
  let L3v := ctx.L3.attach.filter fun A => v ∈ A.1
  have hbij : (ctx.inS v).card = L3v.card := by
    refine (card_bij (fun A _ => ctx.c3 A) ?_ ?_ ?_).symm
    · intro A hA; refine mFr ⟨mem_univ _, ?_⟩
      rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mFr ⟨mem_attach _ _, rfl⟩, (mF hA).2⟩
    · intro A hA B hB heq; by_contra hne
      exact ctx.hc3 A B hne ⟨v, mem_inter.mpr ⟨(mF hA).2, (mF hB).2⟩⟩ heq
    · intro c hc; have hvS := (mF hc).2; rw [ctx.hS_def] at hvS
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      exact ⟨A, mFr ⟨mem_attach _ _, hvA⟩, (mF hA).2⟩
  have hsplit : L3v.card = ctx.d4 v + ctx.d3 v := by
    let B4 := ctx.L.filter fun b => b.card = 4 /\ v ∈ b
    let B3 := ctx.L.filter fun b => b.card = 3 /\ v ∈ b
    have hdj : Disjoint B4 B3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mF h1).2.1; have := (mF h2).2.1; omega
    rw [show ctx.d4 v + ctx.d3 v = (B4 ∪ B3).card from (card_union_of_disjoint hdj).symm]
    refine card_bij (fun A _ => A.1) ?_ ?_ ?_
    · intro A hA; have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2
      have h4 := ctx.hb4 A.1 hL; have hvA := (mF hA).2
      by_cases h : A.1.card = 4; exact mem_union.mpr (Or.inl (mFr ⟨hL, h, hvA⟩))
      exact mem_union.mpr (Or.inr (mFr ⟨hL, by omega, hvA⟩))
    · intro A _ B _ h; exact Subtype.ext h
    · intro b hb; rcases mem_union.mp hb with h | h
      · exact ⟨⟨b, ctx.hL3_def ▸ mFr ⟨(mF h).1, by have := (mF h).2.1; omega⟩⟩,
          mFr ⟨mem_attach _ _, (mF h).2.2⟩, rfl⟩
      · exact ⟨⟨b, ctx.hL3_def ▸ mFr ⟨(mF h).1, by have := (mF h).2.1; omega⟩⟩,
          mFr ⟨mem_attach _ _, (mF h).2.2⟩, rfl⟩
  exact hbij.trans hsplit
lemma av_ge_sub (v : Fin 13) (c : Fin k) (hvS : v ∉ ctx.S c) :
    ctx.d2 v <= ctx.av v c + ctx.w c := by
  have hN2 := card_N2_eq_d2 ctx.L ctx.hlin v
  have hav := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c) hvS
  have hsp := card_sdiff_add_card_inter ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) (ctx.S c)
  have hle : (((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) ∩ ctx.S c).card <= (ctx.S c).card :=
    card_le_card inter_subset_right
  rw [hav] at hsp; rw [ctx.hw_def c]; dsimp only [d2, av]; omega
lemma av_le_12_sub (v : Fin 13) (c : Fin k) (hvS : v ∉ ctx.S c) :
    ctx.av v c + ctx.w c <= 12 := by
  have hav := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c) hvS
  have hsub : ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c ⊆ (univ.erase v) \ ctx.S c :=
    sdiff_subset_sdiff (biUnion_subset.mpr fun e _ => fun u hu => mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_univ u⟩) Subset.rfl
  have hSsub : ctx.S c ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvS (h ▸ hu), mem_univ u⟩
  have hc := (card_le_card hsub).trans (by rw [card_sdiff_of_subset hSsub, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
  have hle12 : (ctx.S c).card <= 12 := (card_le_card hSsub).trans (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
  rw [hav] at hc; rw [ctx.hw_def c]; dsimp only [av]; omega
lemma av_zero_of_mem_S {v : Fin 13} {c : Fin k} (hvS : v ∈ ctx.S c) : ctx.av v c = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]; intro e he hdj
  exact disjoint_left.mp hdj (mF he).2.2 hvS
lemma av_add_av_ge (v : Fin 13) {j1 j2 : Fin k} (hne : j1 ≠ j2)
    (h1 : v ∉ ctx.S j1) (h2 : v ∉ ctx.S j2) :
    ctx.d2 v <= ctx.av v j1 + ctx.av v j2 + ctx.m j1 * ctx.m j2 := by
  have h := avail_union_pair_bound ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.c3 ctx.S ctx.hS_def v j1 j2 hne
  rw [← ctx.m_eq_filter_card j1, ← ctx.m_eq_filter_card j2] at h
  have hav1 := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S j1) h1
  have hav2 := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S j2) h2
  have hu := card_union_le (((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ ctx.S j1)
    (((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ ctx.S j2)
  dsimp only [d2, av] at *; omega
lemma b_pos_of_d4_zero {v : Fin 13} {c : Fin k} (hd4 : ctx.d4 v = 0) (hvS : v ∈ ctx.S c) :
    1 <= ctx.b c := by
  rw [ctx.hS_def c] at hvS; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
  have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
  have hA3 : A.1.card = 3 := by
    by_contra hne3
    have : 1 <= ctx.d4 v := card_pos.mpr ⟨A.1, mFr ⟨hL, by omega, hvA⟩⟩
    omega
  rw [ctx.hb_def c]; exact card_pos.mpr ⟨A, mFr ⟨mem_attach _ _, (mF hA).2, hA3⟩⟩
lemma a_pos_of_d3_zero {v : Fin 13} {c : Fin k} (hd3 : ctx.d3 v = 0) (hvS : v ∈ ctx.S c) :
    1 <= ctx.a c := by
  rw [ctx.hS_def c] at hvS; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
  have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
  have hA4 : A.1.card = 4 := by
    by_contra hne4
    have : 1 <= ctx.d3 v := card_pos.mpr ⟨A.1, mFr ⟨hL, by omega, hvA⟩⟩
    omega
  rw [ctx.ha_def c]; exact card_pos.mpr ⟨A, mFr ⟨mem_attach _ _, (mF hA).2, hA4⟩⟩
lemma av_ge_bonus_single (v : Fin 13) (c c0 : Fin k) (hvS : v ∉ ctx.S c) (hv0 : v ∈ ctx.S c0)
    (hm0 : ctx.m c0 = 1) :
    ctx.d2 v + (if ctx.w c0 + 4 < ctx.w c then ctx.a c else 0) +
      (if ctx.w c0 + 3 < ctx.w c then ctx.b c else 0) <= ctx.av v c + ctx.w c := by
  have hne : c ≠ c0 := fun h => hvS (h ▸ hv0)
  have hF0c : (ctx.L3.attach.filter fun A => ctx.c3 A = c0).card = 1 := by rw [← ctx.m_eq_filter_card c0]; exact hm0
  obtain ⟨A0, hA0eq⟩ := card_eq_one.mp hF0c
  have hS0eq : ctx.S c0 = A0.1 := by rw [ctx.hS_def c0, hA0eq, singleton_biUnion]
  have hvA0 : v ∈ A0.1 := hS0eq ▸ hv0
  have hN2 := card_N2_eq_d2 ctx.L ctx.hlin v
  have hav := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c) hvS
  let N2v := (ctx.L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v
  have hdjA0 : Disjoint N2v A0.1 := disjoint_left.mpr fun u huN huA => by
    obtain ⟨e, he, hue⟩ := mem_biUnion.mp huN
    obtain ⟨heL, he2, hve⟩ := mF he
    have huv : u ≠ v := (mem_erase.mp hue).1
    have hA0L := (mem_L3_filter ctx.hL3_def A0).1; have hA03 := (mem_L3_filter ctx.hL3_def A0).2
    have hne_b : e ≠ A0.1 := fun h => by rw [h] at he2; omega
    have hcap := ctx.hlin e heL A0.1 hA0L hne_b
    have hsub : ({u, v} : B13) ⊆ e ∩ A0.1 := fun x hx =>
      mem_inter.mpr ⟨by rcases mI hx with rfl | hx'; exact (mem_erase.mp hue).2; rw [mS hx']; exact hve,
        by rcases mI hx with rfl | hx'; exact huA; rw [mS hx']; exact hvA0⟩
    have := (by rw [card_pair huv] : 2 = ({u, v} : B13).card).trans_le (card_le_card hsub); omega
  have hdisj_sub : Disjoint (N2v ∩ ctx.S c) (A0.1 ∩ ctx.S c) :=
    hdjA0.mono inter_subset_left inter_subset_left
  have hunion_sub : (N2v ∩ ctx.S c) ∪ (A0.1 ∩ ctx.S c) ⊆ ctx.S c :=
    union_subset inter_subset_right inter_subset_right
  have hsum_le : (N2v ∩ ctx.S c).card + (A0.1 ∩ ctx.S c).card <= ctx.w c := by
    rw [← card_union_of_disjoint hdisj_sub, ctx.hw_def c]; exact card_le_card hunion_sub
  have hsp := card_sdiff_add_card_inter N2v (ctx.S c)
  rw [hav, hN2] at hsp
  have hbon_le : (if ctx.w c0 + 4 < ctx.w c then ctx.a c else 0) +
      (if ctx.w c0 + 3 < ctx.w c then ctx.b c else 0) <= (A0.1 ∩ ctx.S c).card := by
    let F4 := ctx.L3.attach.filter fun A => ctx.c3 A = c /\ A.1.card = 4
    let F3 := ctx.L3.attach.filter fun A => ctx.c3 A = c /\ A.1.card = 3
    let F := (if ctx.w c0 + 4 < ctx.w c then F4 else ∅) ∪ (if ctx.w c0 + 3 < ctx.w c then F3 else ∅)
    have hF_dj : Disjoint (if ctx.w c0 + 4 < ctx.w c then F4 else ∅) (if ctx.w c0 + 3 < ctx.w c then F3 else ∅) := by
      by_cases h4 : ctx.w c0 + 4 < ctx.w c <;> by_cases h3 : ctx.w c0 + 3 < ctx.w c <;> simp only [h4, h3, ↓reduceIte]
      · exact disjoint_left.mpr fun A h1 h2 => by have := (mF h1).2.2; have := (mF h2).2.2; omega
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    have hF_card : F.card = (if ctx.w c0 + 4 < ctx.w c then ctx.a c else 0) +
        (if ctx.w c0 + 3 < ctx.w c then ctx.b c else 0) := by
      rw [card_union_of_disjoint hF_dj]; split_ifs <;> simp [F4, F3, ctx.ha_def c, ctx.hb_def c]
    have hF_inter : ∀ A ∈ F, (A.1 ∩ A0.1).Nonempty := fun A hA => by
      rw [← hS0eq]
      rcases mem_union.mp hA with h4 | h3
      · split_ifs at h4 with hlt4
        · exact ctx.hw2_inter c c0 A (mF h4).2.1 (by rw [(mF h4).2.2]; exact hlt4)
        · exact absurd h4 (notMem_empty _)
      · split_ifs at h3 with hlt3
        · exact ctx.hw2_inter c c0 A (mF h3).2.1 (by rw [(mF h3).2.2]; exact hlt3)
        · exact absurd h3 (notMem_empty _)
    have hF_col : ∀ A ∈ F, ctx.c3 A = c := fun A hA => by
      rcases mem_union.mp hA with h4 | h3
      · split_ifs at h4; exact (mF h4).2.1; exact absurd h4 (notMem_empty _)
      · split_ifs at h3; exact (mF h3).2.1; exact absurd h3 (notMem_empty _)
    rw [← hF_card]
    refine card_le_card_of_injOn (fun A => if h : A ∈ F then (hF_inter A h).choose else 0) ?_ ?_
    · intro A hA; have hA' : A ∈ F := mem_coe.mp hA; simp only [dif_pos hA']
      have hu := (hF_inter A hA').choose_spec
      exact mem_coe.mpr (mem_inter.mpr ⟨(mem_inter.mp hu).2, by
        rw [ctx.hS_def c]; exact mem_biUnion.mpr ⟨A, mFr ⟨mem_attach _ _, hF_col A hA'⟩, (mem_inter.mp hu).1⟩⟩)
    · intro A₁ h1 A₂ h2 heq
      have h1' : A₁ ∈ F := mem_coe.mp h1; have h2' : A₂ ∈ F := mem_coe.mp h2
      simp only [dif_pos h1', dif_pos h2'] at heq
      by_contra hneA
      have hu1 := (hF_inter A₁ h1').choose_spec; have hu2 := (hF_inter A₂ h2').choose_spec
      rw [← heq] at hu2
      exact ctx.hc3 A₁ A₂ hneA ⟨_, mem_inter.mpr ⟨(mem_inter.mp hu1).1, (mem_inter.mp hu2).1⟩⟩
        ((hF_col A₁ h1').trans (hF_col A₂ h2').symm)
  dsimp only [d2, av]; omega
lemma P_card_bounds : 2 <= ctx.P.card /\ ctx.P.card <= 3 := by
  have hQsub : ctx.Q10 ⊆ ctx.P := fun v hv => mFr ⟨mem_univ v, by
    have := (mF hv).2; rcases ctx.hk_rng with rfl | rfl <;> omega⟩
  have hPge2 : 2 <= ctx.P.card := ctx.hQ10.trans (card_le_card hQsub)
  refine ⟨hPge2, ?_⟩
  by_contra hgt3
  obtain ⟨q2, hq2sub, hq2c⟩ := exists_subset_card_eq ctx.hQ10
  have hrem2 : 2 <= (ctx.P \ q2).card := by
    rw [card_sdiff_of_subset (hq2sub.trans hQsub), hq2c]; omega
  obtain ⟨r2, hr2sub, hr2c⟩ := exists_subset_card_eq hrem2
  let S4 := q2 ∪ r2
  have hdj : Disjoint q2 r2 := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (hr2sub h2)).2 h1
  have hS4c : S4.card = 4 := by rw [card_union_of_disjoint hdj, hq2c, hr2c]
  have hpair := pair_eq_S_out ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 S4
  dsimp only at hpair; rw [hS4c, ctx.hn3_eq] at hpair
  have hsum_q2 : 20 <= ∑ v ∈ q2, ctx.d2 v := by
    calc 20 = ∑ _v ∈ q2, 10 := by rw [sum_const, smul_eq_mul, hq2c]
      _ <= ∑ v ∈ q2, ctx.d2 v := sum_le_sum fun v hv => (mF (hq2sub hv)).2
  have hsum_r2 : 2 * (14 - k) <= ∑ v ∈ r2, ctx.d2 v := by
    calc 2 * (14 - k) = ∑ _v ∈ r2, (14 - k) := by rw [sum_const, smul_eq_mul, hr2c]
      _ <= ∑ v ∈ r2, ctx.d2 v := sum_le_sum fun v hv => (mF (mem_sdiff.mp (hr2sub hv)).1).2
  have hsum_S4 : 20 + 2 * (14 - k) <= ∑ v ∈ S4, (ctx.L.filter fun e => e.card = 2 /\ v ∈ e).card := by
    change 20 + 2 * (14 - k) <= ∑ v ∈ S4, ctx.d2 v; rw [sum_union hdj]; omega
  rcases ctx.hk_rng with rfl | rfl <;> omega
lemma can_use_all (v : Fin 13) :
    (ctx.d2 v = 12 -> k - 1 <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card) /\
    (ctx.d2 v = 10 -> k - 2 <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card) /\
    (ctx.d2 v = 9 -> 3 <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card) /\
    (ctx.d2 v = 8 -> 2 <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card) /\
    (ctx.d2 v = 7 -> 2 <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card) /\
    (ctx.d2 v = 6 -> 1 <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card) := by
  let U := univ.filter fun c : Fin k => 1 <= ctx.av v c
  let Z := univ.filter fun c : Fin k => v ∉ ctx.S c /\ ctx.av v c = 0
  have hpart : (ctx.inS v).card + U.card + Z.card = k := by
    have hu : ctx.inS v ∪ (U ∪ Z) = univ := by
      ext c; simp only [inS, U, Z, mem_union, mem_filter, mem_univ, true_and]
      by_cases hS : v ∈ ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inl hS⟩
      by_cases ha : 1 <= ctx.av v c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ha)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hS, by omega⟩)⟩
    have hd1 : Disjoint (ctx.inS v) (U ∪ Z) := disjoint_left.mpr fun c h1 h2 => by
      have hvS := (mF h1).2
      rcases mem_union.mp h2 with hU | hZ
      · have := ctx.av_zero_of_mem_S hvS; have := (mF hU).2; omega
      · exact (mF hZ).2.1 hvS
    have hd2 : Disjoint U Z := disjoint_left.mpr fun c hU hZ => by
      have := (mF hU).2; have := (mF hZ).2.2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_univ, Fintype.card_fin] at hc; omega
  have hd12 := ctx.deg12 v; have hinSc := ctx.inS_card v; have hsm := ctx.sum_m_eq
  have hZ_w : ∀ c ∈ Z, ctx.d2 v <= ctx.w c := fun c hc => by
    have := ctx.av_ge_sub v c (mF hc).2.1; have := (mF hc).2.2; omega
  have hZ_pair : ∀ j1 ∈ Z, ∀ j2 ∈ Z, j1 ≠ j2 -> ctx.d2 v <= ctx.m j1 * ctx.m j2 := fun j1 h1 j2 h2 hne => by
    have := ctx.av_add_av_ge v hne (mF h1).2.1 (mF h2).2.1
    have := (mF h1).2.2; have := (mF h2).2.2; omega
  have hZ_le3_of_m2 : 5 <= ctx.d2 v -> (∀ c ∈ Z, 2 <= ctx.m c) -> Z.card <= 3 := fun hd5 hm2 => by
    by_contra hgt3
    have hZ4 : 4 <= Z.card := by omega
    let Z2 := Z.filter fun c => ctx.m c <= 2
    let Z3 := Z.filter fun c => 3 <= ctx.m c
    have hZ2_le1 : Z2.card <= 1 := by
      by_contra h2; obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 <= Z2.card)
      obtain ⟨j1, j2, h12, hs2eq⟩ := card_eq_two.mp hs2c
      have h1 := mF (hs2sub (hs2eq ▸ mem_insert_self _ _))
      have h2' := mF (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      have hp := hZ_pair j1 h1.1 j2 h2'.1 h12; have hm := Nat.mul_le_mul h1.2 h2'.2; omega
    have hsp : Z = Z2 ∪ Z3 := by
      ext c; simp only [Z2, Z3, mem_union, mem_filter]
      exact ⟨fun hc => by by_cases h : ctx.m c <= 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
        fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
    have hdj : Disjoint Z2 Z3 := disjoint_left.mpr fun c h1 h2 => by have := (mF h1).2; have := (mF h2).2; omega
    have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
    have hsumZ : 2 * Z2.card + 3 * Z3.card <= ∑ c ∈ Z, ctx.m c := by
      rw [hsp, sum_union hdj]
      have s2 : 2 * Z2.card <= ∑ c ∈ Z2, ctx.m c := by
        calc 2 * Z2.card = ∑ _c ∈ Z2, 2 := by simp [mul_comm]
          _ <= ∑ c ∈ Z2, ctx.m c := sum_le_sum fun c hc => hm2 c (mF hc).1
      have s3 : 3 * Z3.card <= ∑ c ∈ Z3, ctx.m c := by
        calc 3 * Z3.card = ∑ _c ∈ Z3, 3 := by simp [mul_comm]
          _ <= ∑ c ∈ Z3, ctx.m c := sum_le_sum fun c hc => (mF hc).2
      omega
    have hsumZc : k - Z.card <= ∑ c ∈ Zᶜ, ctx.m c := by
      have hcc : Zᶜ.card = k - Z.card := by rw [card_compl, Fintype.card_fin]
      calc k - Z.card = ∑ _c ∈ Zᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Zᶜ, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
    have haddm := sum_add_sum_compl Z ctx.m; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- d2 = 12 => |Z| <= 1
    intro h12; change k - 1 <= U.card
    have hZ1 : Z.card <= 1 := by
      by_contra h2; obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 <= Z.card)
      have hm4 : ∀ c ∈ s2, 4 <= ctx.m c := fun c hc => by
        have := hZ_w c (hs2sub hc); have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m]; omega
      have hs : 8 <= ∑ c ∈ s2, ctx.m c := by
        calc 8 = ∑ _c ∈ s2, 4 := by rw [sum_const, smul_eq_mul, hs2c]
          _ <= ∑ c ∈ s2, ctx.m c := sum_le_sum hm4
      have hsc : k - 2 <= ∑ c ∈ s2ᶜ, ctx.m c := by
        have hcc : s2ᶜ.card = k - 2 := by rw [card_compl, Fintype.card_fin, hs2c]
        calc k - 2 = ∑ _c ∈ s2ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ s2ᶜ, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
      have hadd := sum_add_sum_compl s2 ctx.m; rcases ctx.hk_rng with rfl | rfl <;> omega
    omega
  · -- d2 = 10 => |Z| <= 1
    intro h10; change k - 2 <= U.card
    have hZ1 : Z.card <= 1 := by
      by_contra h2; obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 <= Z.card)
      obtain ⟨j1, j2, h12, hs2eq⟩ := card_eq_two.mp hs2c
      have hc1 := hs2sub (hs2eq ▸ mem_insert_self _ _)
      have hc2 := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hm1 : 3 <= ctx.m j1 := by have := hZ_w j1 hc1; have := ctx.hw_eq j1; have := ctx.ha_le2 j1; dsimp only [m]; omega
      have hm2 : 3 <= ctx.m j2 := by have := hZ_w j2 hc2; have := ctx.hw_eq j2; have := ctx.ha_le2 j2; dsimp only [m]; omega
      have hp := hZ_pair j1 hc1 j2 hc2 h12
      have hsum7 : 7 <= ctx.m j1 + ctx.m j2 := by
        by_contra hlt; have h1' : ctx.m j1 = 3 := by omega
        have h2' : ctx.m j2 = 3 := by omega
        rw [h1', h2'] at hp; omega
      have hs : 7 <= ∑ c ∈ s2, ctx.m c := by rw [hs2eq, sum_pair h12]; exact hsum7
      have hsc : k - 2 <= ∑ c ∈ s2ᶜ, ctx.m c := by
        have hcc : s2ᶜ.card = k - 2 := by rw [card_compl, Fintype.card_fin, hs2c]
        calc k - 2 = ∑ _c ∈ s2ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ s2ᶜ, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
      have hadd := sum_add_sum_compl s2 ctx.m
      have hi1 : (ctx.inS v).card = 1 := by omega
      obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hi1
      have hc0m : c0 ∈ ctx.inS v := hc0eq ▸ mem_singleton_self c0
      have hc0_sc : c0 ∈ s2ᶜ := mem_compl.mpr fun h => (mF (hs2sub h)).2.1 (mF hc0m).2
      have hm0 : ctx.m c0 = 1 := by
        by_contra hne1; have hge2 : 2 <= ctx.m c0 := by have := ctx.m_ge1 c0; omega
        have hgt : k - 1 <= ∑ c ∈ s2ᶜ, ctx.m c := by
          rw [← insert_erase hc0_sc, sum_insert (notMem_erase _ _)]
          have hcc : (s2ᶜ.erase c0).card = k - 3 := by rw [card_erase_of_mem hc0_sc, card_compl, Fintype.card_fin, hs2c]; rcases ctx.hk_rng with rfl | rfl <;> omega
          have srest : k - 3 <= ∑ c ∈ s2ᶜ.erase c0, ctx.m c := by
            calc k - 3 = ∑ _c ∈ s2ᶜ.erase c0, 1 := by rw [← hcc]; simp
              _ <= ∑ c ∈ s2ᶜ.erase c0, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
          rcases ctx.hk_rng with rfl | rfl <;> omega
        rcases ctx.hk_rng with rfl | rfl <;> omega
      have hb0 : 1 <= ctx.b c0 := ctx.b_pos_of_d4_zero (by omega) (mF hc0m).2
      have hw0 : ctx.w c0 = 3 := by have := ctx.hw_eq c0; dsimp only [m] at hm0; omega
      have hbon := ctx.av_ge_bonus_single v j1 c0 (mF hc1).2.1 (mF hc0m).2 hm0
      have hav0 := (mF hc1).2.2
      have hwc1_le12 : ctx.w j1 <= 12 := by have := ctx.av_le_12_sub v j1 (mF hc1).2.1; omega
      have := hZ_w j1 hc1; have := ctx.hw_eq j1; dsimp only [m] at hm1; split_ifs at hbon <;> omega
    omega
  · -- d2 = 9 => |Z| <= 3
    intro h9; change 3 <= U.card
    have hZ3 := hZ_le3_of_m2 (by omega) fun c hc => by have := hZ_w c hc; have := ctx.hw_eq c; dsimp only [m]; omega
    rcases ctx.hk_rng with rfl | rfl <;> omega
  · -- d2 = 8 => |Z| <= 3
    intro h8; change 2 <= U.card
    have hZ3 := hZ_le3_of_m2 (by omega) fun c hc => by have := hZ_w c hc; have := ctx.hw_eq c; dsimp only [m]; omega
    rcases ctx.hk_rng with rfl | rfl <;> omega
  · -- d2 = 7 => |Z| <= 3
    intro h7; change 2 <= U.card
    have hZ3 := hZ_le3_of_m2 (by omega) fun c hc => by have := hZ_w c hc; have := ctx.hw_eq c; dsimp only [m]; omega
    rcases ctx.hk_rng with rfl | rfl <;> omega
  · -- d2 = 6 => |Z| <= 3
    intro h6; change 1 <= U.card
    have hZ3 := hZ_le3_of_m2 (by omega) fun c hc => by have := hZ_w c hc; have := ctx.hw_eq c; dsimp only [m]; omega
    rcases ctx.hk_rng with rfl | rfl <;> omega
lemma close_from_precover
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 <= b.card, a ∈ M) /\
      (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
      ¬ ∃ (k' : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 <= b.card) -> Fin k') (N : Fin k' -> Finset B13),
        (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
        (∀ v, k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
        ∀ B, B ⊆ univ.filter (fun v =>
            k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
          B.Nonempty ->
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e /\ e ⊆ B).card <= 1)
    (N0 : Fin k -> Finset B13)
    (hN0_sub : ∀ c, N0 c ⊆ ctx.L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
    (hN0_disjS : ∀ c, ∀ e ∈ N0 c, Disjoint e (ctx.S c))
    (hN0_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2))
    (T : B13) (hTP : T ⊆ ctx.P)
    (keep : Finset B13) (hkeep_sub : keep ⊆ univ.biUnion N0)
    (hP_targ : ∀ v ∈ ctx.P, ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N0).card <= 13 - k)
    (hP_strict : ∀ v ∈ ctx.P, v ∉ T -> ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N0).card <= 12 - k)
    (hT_out_unique : ∀ u : Fin 13, u ∉ ctx.P -> ∀ w₁ ∈ T, ∀ w₂ ∈ T,
      (2 * ctx.d4 u + ctx.d3 u) + (2 * ctx.d4 w₁ + ctx.d3 w₁) <= k - 2 ->
      (2 * ctx.d4 u + ctx.d3 u) + (2 * ctx.d4 w₂ + ctx.d3 w₂) <= k - 2 -> w₁ = w₂)
    (hT_forest : ∀ B ⊆ T, B.Nonempty ->
      ∃ x ∈ B, (((ctx.L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e /\ e ⊆ B).card <= 1) :
    False := by
  exact extremal_close_of_forest_precover ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 hMcore
    (k := k) (by rcases ctx.hk_rng with rfl | rfl <;> omega)
    (fun A => ctx.c3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩)
    (fun A B hne hi => ctx.hc3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩ ⟨B.1, by rw [ctx.hL3_def]; exact B.2⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi)
    N0 hN0_sub hN0_match
    (fun A e he => by
      have hdisj := hN0_disjS (ctx.c3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩) e he
      refine hdisj.symm.mono_left fun u hu => ?_
      rw [ctx.hS_def]
      exact mem_biUnion.mpr ⟨⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩, mFr ⟨mem_attach _ _, rfl⟩, hu⟩)
    hN0_pdisj ctx.P T hTP keep hkeep_sub hP_targ hP_strict
    (fun u hu => by by_contra hgt; exact hu (mFr ⟨mem_univ u, by dsimp only [d2]; rcases ctx.hk_rng with rfl | rfl <;> omega⟩))
    (fun u hu w hw _ => by
      have hdu : ctx.d2 u <= 13 - k := by by_contra hgt; exact hu (mFr ⟨mem_univ u, by rcases ctx.hk_rng with rfl | rfl <;> omega⟩)
      have hdw : ctx.d2 w <= 13 - k := by by_contra hgt; exact hw (mFr ⟨mem_univ w, by rcases ctx.hk_rng with rfl | rfl <;> omega⟩)
      have := ctx.deg12 u; have := ctx.deg12 w; dsimp only [d4, d3] at *; rcases ctx.hk_rng with rfl | rfl <;> omega)
    hT_out_unique hT_forest
end C2
structure SK (k : ℕ) where
  ctx : C2 k
  need : Fin 13 -> ℕ
  fm : Finset (Fin k)
  A : Fin k -> B13
  hAsub : ∀ c, A c ⊆ ctx.P
  hAval : ∀ c, ∀ v ∈ A c, 1 <= ctx.av v c
  hAdeg : ∀ v ∈ ctx.P, (univ.filter fun c : Fin k => v ∈ A c).card = need v
  hAfix : ∀ c ∈ fm, A c = ∅
  hswap : ∀ v ∈ ctx.P, ∀ j1 j2 : Fin k, j1 ≠ j2 -> j1 ∉ fm -> j2 ∉ fm ->
    v ∈ A j1 -> 1 <= ctx.av v j2 -> v ∉ A j2 ->
    2 * (A j1).card + 3 * ctx.av v j2 <= 2 * ((A j2).card + 1) + 3 * ctx.av v j1
lemma C2.exists_SK {k : ℕ} (ctx : C2 k) (fm : Finset (Fin k)) (need : Fin 13 -> ℕ)
    (hneed_le : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin k => c ∉ fm /\ 1 <= ctx.av v c).card) :
    ∃ sc : SK k, sc.ctx = ctx /\ sc.need = need /\ sc.fm = fm := by
  have hav_le13 : ∀ (v : Fin 13) (c : Fin k), ctx.av v c <= 13 := fun v c => by
    have h1 := ctx.d2_le12 v; have h2 : ctx.av v c <= ctx.d2 v := card_le_card (filter_subset _ _); omega
  have hex : ∃ A : Fin k -> B13,
      (∀ c, A c ⊆ ctx.P) /\ (∀ c, ∀ v ∈ A c, 1 <= ctx.av v c) /\
      (∀ v ∈ ctx.P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
      (∀ c, (A c).card <= 13) /\ (∀ c ∈ fm, A c = ∅) := by
    let Cv : ∀ v ∈ ctx.P, Finset (Fin k) := fun v hv => (exists_subset_card_eq (hneed_le v hv)).choose
    have hCv_sub : ∀ v (hv : v ∈ ctx.P), Cv v hv ⊆ univ.filter fun c : Fin k => c ∉ fm /\ 1 <= ctx.av v c :=
      fun v hv => (exists_subset_card_eq (hneed_le v hv)).choose_spec.1
    have hCv_card : ∀ v (hv : v ∈ ctx.P), (Cv v hv).card = need v :=
      fun v hv => (exists_subset_card_eq (hneed_le v hv)).choose_spec.2
    let A0 : Fin k -> B13 := fun c => ctx.P.filter fun v => if hv : v ∈ ctx.P then c ∈ Cv v hv else False
    refine ⟨A0, fun c => filter_subset _ _, fun c v hv => ?_, fun v hv => ?_, fun c => ?_, fun c hc => ?_⟩
    · have hvP := (mF hv).1; have hcv := (mF hv).2
      rw [dif_pos hvP] at hcv; exact (mF (hCv_sub v hvP hcv)).2.2
    · have heq : (univ.filter fun c : Fin k => v ∈ A0 c) = Cv v hv := by
        ext c; dsimp only [A0]; rw [mem_filter, mem_filter]; simp [hv]
      rw [heq, hCv_card v hv]
    · exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    · rw [eq_empty_iff_forall_notMem]; intro v hv
      have hvP := (mF hv).1; have hcv := (mF hv).2
      rw [dif_pos hvP] at hcv; exact (mF (hCv_sub v hvP hcv)).2.1 hc
  obtain ⟨A, hAsub, hAval, hAdeg, _, hAfix, hswap⟩ :=
    exists_Phi_min_schedule_gen (k := k) (by rcases ctx.hk_rng with rfl | rfl <;> omega)
      ctx.P ctx.av need (fun _ => 13) hav_le13 2 3 fm (fun _ => ∅) hex
  refine ⟨{
    ctx := ctx, need := need, fm := fm, A := A
    hAsub := hAsub, hAval := hAval, hAdeg := hAdeg, hAfix := hAfix
    hswap := fun v hvP j1 j2 hne h1 h2 hv1 hav2 hv2 => by
      have hle12 : (A j2).card + 1 <= 13 := by
        have hsub : A j2 ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hv2 (h ▸ hu), mem_univ u⟩
        have := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]); omega
      exact hswap v hvP j1 j2 hne h1 h2 hv1 hav2 hv2 hle12
  }, rfl, rfl, rfl⟩
namespace SK
variable {k : ℕ} (sc : SK k)
abbrev dR (R : Finset (Fin k)) (v : Fin 13) : ℕ := (R.filter fun c => v ∈ sc.A c).card
abbrev CL (R : Finset (Fin k)) (c : Fin k) : Prop :=
  ∀ b : ℕ, 1 <= b -> b <= (sc.A c).card ->
    ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + b).card < b
lemma dR_le_need {R : Finset (Fin k)} {v : Fin 13} (hvP : v ∈ sc.ctx.P) :
    sc.dR R v <= sc.need v := by
  rw [← sc.hAdeg v hvP]; exact card_le_card fun c hc => mFr ⟨mem_univ c, (mF hc).2⟩
lemma dR_pos_of_mem {R : Finset (Fin k)} {c : Fin k} {v : Fin 13} (hcR : c ∈ R) (hvA : v ∈ sc.A c) :
    1 <= sc.dR R v := card_pos.mpr ⟨c, mFr ⟨hcR, hvA⟩⟩
lemma not_mem_S_of_mem_A {c : Fin k} {v : Fin 13} (hvA : v ∈ sc.A c) : v ∉ sc.ctx.S c := fun hS => by
  have := sc.ctx.av_zero_of_mem_S hS; have := sc.hAval c v hvA; omega
lemma Ac_nonempty_of_not_CanLast {R : Finset (Fin k)} {c : Fin k} (hfail : ¬ sc.CL R c) :
    1 <= (sc.A c).card := by
  dsimp only [CL] at hfail; push Not at hfail; obtain ⟨b, hb1, hble, _⟩ := hfail; omega
end SK

namespace SK
lemma R_card_le5_of_w6 {k : ℕ} (sc : SK k) {R : Finset (Fin k)}
    (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) : R.card <= 5 := by
  have hm2 : ∀ c ∈ R, 2 <= sc.ctx.m c := fun c hc => by
    have := hw6 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
  have h1 : 2 * R.card <= ∑ c ∈ R, sc.ctx.m c := by
    calc 2 * R.card = ∑ _c ∈ R, 2 := by simp [mul_comm]
      _ <= ∑ c ∈ R, sc.ctx.m c := sum_le_sum hm2
  have h2 : k - R.card <= ∑ c ∈ Rᶜ, sc.ctx.m c := by
    have hcc : Rᶜ.card = k - R.card := by rw [card_compl, Fintype.card_fin]
    calc k - R.card = ∑ _c ∈ Rᶜ, 1 := by rw [← hcc]; simp
      _ <= ∑ c ∈ Rᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
  have hadd := sum_add_sum_compl R sc.ctx.m
  have hsm := sc.ctx.sum_m_eq; omega
lemma no_light_in_R_k7 (sc : SK 7) {y0 y1 : Fin 13} (hv01 : y0 ≠ y1)
    (hv0P : y0 ∈ sc.ctx.P) (hv1P : y1 ∈ sc.ctx.P)
    (hd0 : sc.ctx.d2 y0 = 12 \/ sc.ctx.d2 y0 = 10) (hd1 : sc.ctx.d2 y1 = 10)
    (hneed0 : sc.need y0 = sc.ctx.d2 y0 - 6) (hneed1 : sc.need y1 = 5)
    (hother : ∀ v ∈ sc.ctx.P, v ≠ y0 -> v ≠ y1 -> 7 <= sc.ctx.d2 v /\ sc.ctx.d2 v <= 9 /\ sc.need v = sc.ctx.d2 v - 6)
    {R : Finset (Fin 7)} (hstuck : ∀ c ∈ R, ¬ sc.CL R c) :
    ∀ c ∈ R, 6 <= sc.ctx.w c := by
  intro c hcR; by_contra hlt
  have hw4 : sc.ctx.w c <= 4 := by have := sc.ctx.hw_eq c; omega
  apply hstuck c hcR; intro b hb1 hble
  have hAc3 : (sc.A c).card <= 3 := (card_le_card (sc.hAsub c)).trans sc.ctx.P_card_bounds.2
  have hav_ge : ∀ v ∈ sc.A c, sc.dR R v + (if v = y1 then 1 else 2) <= sc.ctx.av v c := fun v hvA => by
    have hvP := sc.hAsub c hvA
    have hvS := sc.not_mem_S_of_mem_A hvA
    have hav := sc.ctx.av_ge_sub v c hvS
    have hdle := sc.dR_le_need (R := R) hvP
    by_cases h1 : v = y1
    · subst h1; rw [if_pos rfl]; omega
    · rw [if_neg h1]
      by_cases h0 : v = y0
      · subst h0; rcases hd0 with h12 | h10 <;> omega
      · obtain ⟨_, _, hnv⟩ := hother v hvP h0 h1; omega
  by_cases hb3 : b = 3
  · subst hb3
    have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 3) ⊆ {y1} := fun v hv => by
      obtain ⟨hvA, hlt'⟩ := mF hv
      have hge := hav_ge v hvA
      by_cases h1 : v = y1; exact mem_singleton.mpr h1
      rw [if_neg h1] at hge; omega
    have := (card_le_card hsub).trans (by rw [card_singleton]); omega
  · have hfilt : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + b) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hvA; have hge := hav_ge v hvA
      split_ifs at hge <;> omega
    rw [hfilt, card_empty]; omega
lemma dR1_le4_k7 (sc : SK 7) {y1 : Fin 13} (hv1P : y1 ∈ sc.ctx.P)
    (hd1 : sc.ctx.d2 y1 = 10) (hneed1 : sc.need y1 = 5) (hfix : sc.fm = ∅)
    {R : Finset (Fin 7)} (hstuck : ∀ c ∈ R, ¬ sc.CL R c)
    (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) : sc.dR R y1 <= 4 := by
  by_contra hgt4
  have hdeg5 : sc.dR R y1 = 5 := by have := sc.dR_le_need (R := R) hv1P; omega
  have hRle5 := sc.R_card_le5_of_w6 hw6
  have hR5 : R.card = 5 := by have : sc.dR R y1 <= R.card := card_le_card (filter_subset _ _); omega
  have hRv1 : ∀ c ∈ R, y1 ∈ sc.A c := fun c hcR => by
    have heq : R.filter (fun c' => y1 ∈ sc.A c') = R :=
      eq_of_subset_of_card_le (filter_subset _ _) (by dsimp only [dR] at hdeg5; omega)
    have hmem : c ∈ R.filter fun c' => y1 ∈ sc.A c' := by rw [heq]; exact hcR
    exact (mF hmem).2
  have hRc_card : Rᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, hR5]
  have hm_eq : (∀ c ∈ R, sc.ctx.m c = 2) /\ (∀ c ∈ Rᶜ, sc.ctx.m c = 1) := by
    have hR2 : ∀ c ∈ R, 2 <= sc.ctx.m c := fun c hc => by
      have := hw6 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
    have h1 : 10 <= ∑ c ∈ R, sc.ctx.m c := by
      calc 10 = ∑ _c ∈ R, 2 := by rw [sum_const, smul_eq_mul, hR5]
        _ <= ∑ c ∈ R, sc.ctx.m c := sum_le_sum hR2
    have h2 : 2 <= ∑ c ∈ Rᶜ, sc.ctx.m c := by
      calc 2 = ∑ _c ∈ Rᶜ, 1 := by rw [sum_const, smul_eq_mul, hRc_card]
        _ <= ∑ c ∈ Rᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl R sc.ctx.m; have hsm := sc.ctx.sum_m_eq
    have h1e : ∑ c ∈ R, sc.ctx.m c = 10 := by omega
    have h2e : ∑ c ∈ Rᶜ, sc.ctx.m c = 2 := by omega
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · by_contra hne; have hge3 : 3 <= sc.ctx.m c := by have := hR2 c hc; omega
      have hrest : 2 * (R.erase c).card <= ∑ c' ∈ R.erase c, sc.ctx.m c' := by
        calc 2 * (R.erase c).card = ∑ _c' ∈ R.erase c, 2 := by simp [mul_comm]
          _ <= ∑ c' ∈ R.erase c, sc.ctx.m c' := sum_le_sum fun c' hc' => hR2 c' (mem_of_mem_erase hc')
      rw [card_erase_of_mem hc, hR5] at hrest
      have hsp := sum_erase_add R sc.ctx.m hc; omega
    · by_contra hne; have hge2 : 2 <= sc.ctx.m c := by have := sc.ctx.m_ge1 c; omega
      have hrest : (Rᶜ.erase c).card <= ∑ c' ∈ Rᶜ.erase c, sc.ctx.m c' := by
        calc (Rᶜ.erase c).card = ∑ _c' ∈ Rᶜ.erase c, 1 := by simp
          _ <= ∑ c' ∈ Rᶜ.erase c, sc.ctx.m c' := sum_le_sum fun c' _ => sc.ctx.m_ge1 c'
      rw [card_erase_of_mem hc, hRc_card] at hrest
      have hsp := sum_erase_add Rᶜ sc.ctx.m hc; omega
  have hinS1 : (sc.ctx.inS y1).card = 1 := by
    have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hinS1
  have hc0S : y1 ∈ sc.ctx.S c0 := by
    have hm : c0 ∈ sc.ctx.inS y1 := by rw [hc0eq]; exact mem_singleton_self c0
    exact (mF hm).2
  have hc0_notR : c0 ∉ R := fun h => sc.not_mem_S_of_mem_A (hRv1 c0 h) hc0S
  obtain ⟨c_out, hcout_mem⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_compl.mpr hc0_notR), hRc_card]; omega : 0 < (Rᶜ.erase c0).card)
  have hcout_ne : c_out ≠ c0 := (mem_erase.mp hcout_mem).1
  have hcout_notR : c_out ∉ R := mem_compl.mp (mem_erase.mp hcout_mem).2
  have hcout_notS : y1 ∉ sc.ctx.S c_out := fun hS =>
    hcout_ne (mS (hc0eq ▸ mFr ⟨mem_univ c_out, hS⟩))
  have hcout_notA : y1 ∉ sc.A c_out := fun hA => by
    have hsub : insert c_out (R.filter fun c => y1 ∈ sc.A c) ⊆ univ.filter fun c => y1 ∈ sc.A c := by
      intro c hc; rcases mI hc with rfl | hc'
      · exact mFr ⟨mem_univ _, hA⟩
      · exact mFr ⟨mem_univ _, (mF hc').2⟩
    have hni : c_out ∉ R.filter fun c => y1 ∈ sc.A c := fun h => hcout_notR (mF h).1
    have := (card_le_card hsub).trans (by rw [sc.hAdeg y1 hv1P, hneed1])
    rw [card_insert_of_notMem hni] at this; dsimp only [dR] at hdeg5; omega
  have hw_c0 : sc.ctx.w c0 = 3 := by
    have hm1 := hm_eq.2 c0 (mem_compl.mpr hc0_notR)
    have hb1 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc0S
    have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hm1; omega
  have hw_cout : sc.ctx.w c_out <= 4 := by
    have hm1 := hm_eq.2 c_out (mem_compl.mpr hcout_notR)
    have := sc.ctx.hw_eq c_out; dsimp only [C2.m] at hm1; omega
  have hav_cout : 6 <= sc.ctx.av y1 c_out := by have := sc.ctx.av_ge_sub y1 c_out hcout_notS; omega
  have hA_cout_le2 : (sc.A c_out).card <= 2 := by
    have hsub : sc.A c_out ⊆ sc.ctx.P.erase y1 := fun u hu =>
      mem_erase.mpr ⟨fun h => hcout_notA (h ▸ hu), sc.hAsub c_out hu⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle
    have := sc.ctx.P_card_bounds.2; omega
  have hR_w6 : ∀ c ∈ R, sc.ctx.w c = 6 := fun c hcR => by
    have hne : c ≠ c_out := fun h => hcout_notR (h ▸ hcR)
    have hsw := sc.hswap y1 hv1P c c_out hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      (hRv1 c hcR) (by omega) hcout_notA
    by_cases hAc1 : (sc.A c).card = 1
    · exfalso; apply hstuck c hcR; intro b hb1 hble
      have hb_eq : b = 1 := by omega
      subst hb_eq
      have hfilt : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hvA
        have hv1 : v = y1 := by
          obtain ⟨u, hu⟩ := card_eq_one.mp hAc1
          have h1 : v = u := mS (hu ▸ hvA)
          have h2 : y1 = u := mS (hu ▸ hRv1 c hcR)
          exact h1.trans h2.symm
        subst hv1; omega
      rw [hfilt, card_empty]; omega
    · have hAc_ge2 : 2 <= (sc.A c).card := by
        have := card_pos.mpr ⟨y1, hRv1 c hcR⟩; omega
      have hav6 : 6 <= sc.ctx.av y1 c := by omega
      have := sc.ctx.av_le_12_sub y1 c (sc.not_mem_S_of_mem_A (hRv1 c hcR))
      have := hw6 c hcR; omega
  have hsum_R : ∑ c ∈ R, sc.ctx.w c = 30 := by
    calc ∑ c ∈ R, sc.ctx.w c = ∑ _c ∈ R, 6 := sum_congr rfl fun c hc => hR_w6 c hc
      _ = 30 := by rw [sum_const, smul_eq_mul, hR5]
  have hRc_eq : Rᶜ = {c0, c_out} := eq_of_subset_of_card_le
    (fun c hc => by rcases mI hc with rfl | h'; exact mem_compl.mpr hc0_notR; rw [mS h']; exact mem_compl.mpr hcout_notR)
    (by rw [card_pair hcout_ne.symm, hRc_card]) |>.symm
  have hsum_Rc : ∑ c ∈ Rᶜ, sc.ctx.w c <= 7 := by rw [hRc_eq, sum_pair hcout_ne.symm]; omega
  have hadd := sum_add_sum_compl R sc.ctx.w
  have hsw := sc.ctx.sum_w_eq; omega
lemma no_light_in_R_k8 (sc : SK 8) {y0 y1 : Fin 13} (hv01 : y0 ≠ y1)
    (hv0P : y0 ∈ sc.ctx.P) (hv1P : y1 ∈ sc.ctx.P)
    (hd0 : sc.ctx.d2 y0 = 12 \/ sc.ctx.d2 y0 = 10) (hd1 : sc.ctx.d2 y1 = 10)
    (hneed0 : sc.need y0 = sc.ctx.d2 y0 - 5) (hneed1 : sc.need y1 = 6) (hfix : sc.fm = ∅)
    (hother : ∀ v ∈ sc.ctx.P, v ≠ y0 -> v ≠ y1 -> 6 <= sc.ctx.d2 v /\ sc.ctx.d2 v <= 7 /\ sc.need v = sc.ctx.d2 v - 5)
    (hsep : (∃ v ∈ sc.ctx.P, sc.need v = 2) -> ∀ u w : Fin 13, u ∈ sc.ctx.P -> w ∈ sc.ctx.P -> u ≠ w ->
      ∀ c : Fin 8, u ∈ sc.ctx.S c -> w ∈ sc.ctx.S c -> 2 <= sc.ctx.m c)
    {R : Finset (Fin 8)} (hstuck : ∀ c ∈ R, ¬ sc.CL R c) :
    ∀ c ∈ R, 6 <= sc.ctx.w c := by
  have hlight_char : ∀ c ∈ R, sc.ctx.w c <= 4 ->
      sc.ctx.w c = 4 /\ (sc.A c).card = 3 /\ sc.dR R y0 = sc.need y0 /\ 5 <= sc.dR R y1 /\
      ∃ y2 ∈ sc.ctx.P, y2 ≠ y0 /\ y2 ≠ y1 /\ y2 ∈ sc.A c /\ sc.dR R y2 = sc.need y2 := by
    intro c hcR hw4
    have hAc3 : (sc.A c).card <= 3 := (card_le_card (sc.hAsub c)).trans sc.ctx.P_card_bounds.2
    have hw3 : 3 <= sc.ctx.w c := sc.ctx.hw_ge3 c
    have hav_ge : ∀ v ∈ sc.A c, sc.dR R v + (if v = y1 then 0 else 1) + (4 - sc.ctx.w c) <= sc.ctx.av v c := fun v hvA => by
      have hvP := sc.hAsub c hvA; have hav := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      have hdle := sc.dR_le_need (R := R) hvP
      by_cases h1 : v = y1
      · subst h1; rw [if_pos rfl]; omega
      · rw [if_neg h1]
        by_cases h0 : v = y0
        · subst h0; rcases hd0 with h12 | h10 <;> omega
        · obtain ⟨_, _, hnv⟩ := hother v hvP h0 h1; omega
    have hfail : ∃ b, 1 <= b /\ b <= (sc.A c).card /\
        b <= ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + b).card := by
      have h := hstuck c hcR; dsimp only [CL] at h; push Not at h; exact h
    obtain ⟨b, hb1, hble, hbad⟩ := hfail
    have hb_eq3 : b = 3 := by
      by_contra hne3
      by_cases hb1' : b = 1
      · subst hb1'
        have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hvA; have := hav_ge v hvA; split_ifs at this <;> omega
        rw [hemp, card_empty] at hbad; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt'⟩ := mF hv; have hge := hav_ge v hvA
          by_cases h1 : v = y1; exact mem_singleton.mpr h1; rw [if_neg h1] at hge; omega
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    subst hb_eq3
    have hAc_eq3 : (sc.A c).card = 3 := by omega
    have hP3 : sc.ctx.P.card = 3 := by have := sc.ctx.P_card_bounds.2; have := card_le_card (sc.hAsub c); omega
    have hAeqP : sc.A c = sc.ctx.P := eq_of_subset_of_card_le (sc.hAsub c) (by omega)
    have hall_bad : ∀ v ∈ sc.A c, sc.ctx.av v c + 1 < sc.dR R v + 3 := fun v hvA => by
      have heq : ((sc.A c).filter fun u => sc.ctx.av u c + 1 < sc.dR R u + 3) = sc.A c :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hm : v ∈ (sc.A c).filter fun u => sc.ctx.av u c + 1 < sc.dR R u + 3 := by rw [heq]; exact hvA
      exact (mF hm).2
    have hv0A : y0 ∈ sc.A c := hAeqP ▸ hv0P
    have hv1A : y1 ∈ sc.A c := hAeqP ▸ hv1P
    obtain ⟨y2, hv2mem⟩ := card_pos.mp (by
      rw [card_sdiff_of_subset (fun x hx => by rcases mI hx with rfl | h'; exact hv0P; rw [mS h']; exact hv1P),
        hP3, card_pair hv01]; omega : 0 < (sc.ctx.P \ {y0, y1}).card)
    have hv2P : y2 ∈ sc.ctx.P := (mem_sdiff.mp hv2mem).1
    have hv20 : y2 ≠ y0 := fun h => (mem_sdiff.mp hv2mem).2 (h ▸ mem_insert_self _ _)
    have hv21 : y2 ≠ y1 := fun h => (mem_sdiff.mp hv2mem).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hv2A : y2 ∈ sc.A c := hAeqP ▸ hv2P
    have h0b := hall_bad y0 hv0A; have h1b := hall_bad y1 hv1A; have h2b := hall_bad y2 hv2A
    have h0av := sc.ctx.av_ge_sub y0 c (sc.not_mem_S_of_mem_A hv0A)
    have h1av := sc.ctx.av_ge_sub y1 c (sc.not_mem_S_of_mem_A hv1A)
    have h2av := sc.ctx.av_ge_sub y2 c (sc.not_mem_S_of_mem_A hv2A)
    have h0d := sc.dR_le_need (R := R) hv0P; have h1d := sc.dR_le_need (R := R) hv1P
    have h2d := sc.dR_le_need (R := R) hv2P
    obtain ⟨_, _, hnv2⟩ := hother y2 hv2P hv20 hv21
    have hw_eq4 : sc.ctx.w c = 4 := by rcases hd0 with h12 | h10 <;> omega
    refine ⟨hw_eq4, hAc_eq3, by rcases hd0 with h12 | h10 <;> omega, by omega,
      y2, hv2P, hv20, hv21, hv2A, by omega⟩
  intro c_l hc_lR; by_contra hlt
  have hw4 : sc.ctx.w c_l <= 4 := by have := sc.ctx.hw_eq c_l; omega
  obtain ⟨hw_cl4, hAcl3, hdeg0, hdeg1_ge5, y2, hv2P, hv20, hv21, hv2Al, hdeg2⟩ := hlight_char c_l hc_lR hw4
  obtain ⟨hd2_lo, hd2_hi, hnv2⟩ := hother y2 hv2P hv20 hv21
  have hP3 : sc.ctx.P = {y0, y1, y2} := eq_of_subset_of_card_le
    (fun x hx => by
      rcases mI hx with rfl | hx'; exact hv0P
      rcases mI hx' with rfl | hx''; exact hv1P; rw [mS hx'']; exact hv2P)
    (by
      rw [card_insert_of_notMem (fun h => by rcases mI h with h1 | h2; exact hv01 h1; exact hv20 (mS h2).symm),
        card_pair hv21.symm]
      exact sc.ctx.P_card_bounds.2) |>.symm
  have hA_out_sub : ∀ c ∉ R, y0 ∉ sc.A c /\ y2 ∉ sc.A c := fun c hcnotR => by
    have hnot : ∀ v ∈ sc.ctx.P, sc.dR R v = sc.need v -> v ∉ sc.A c := fun v hvP hdeq hvA => by
      have hsub : insert c (R.filter fun c' => v ∈ sc.A c') ⊆ univ.filter fun c' => v ∈ sc.A c' := fun x hx => by
        rcases mI hx with rfl | hx'; exact mFr ⟨mem_univ _, hvA⟩
        exact mFr ⟨mem_univ _, (mF hx').2⟩
      have hni : c ∉ R.filter fun c' => v ∈ sc.A c' := fun h => hcnotR (mF h).1
      have := (card_le_card hsub).trans (by rw [sc.hAdeg v hvP])
      rw [card_insert_of_notMem hni] at this; dsimp only [dR] at hdeq; omega
    exact ⟨hnot y0 hv0P hdeg0, hnot y2 hv2P hdeg2⟩
  have hinS1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hinS1
  have hc0S : y1 ∈ sc.ctx.S c0 := by
    have hm : c0 ∈ sc.ctx.inS y1 := by rw [hc0eq]; exact mem_singleton_self c0
    exact (mF hm).2
  have hv0Al : y0 ∈ sc.A c_l := by
    have hAeq : sc.A c_l = sc.ctx.P := eq_of_subset_of_card_le (sc.hAsub c_l) (by rw [hAcl3]; exact sc.ctx.P_card_bounds.2)
    exact hAeq ▸ hv0P
  have hv1Al : y1 ∈ sc.A c_l := by
    have hAeq : sc.A c_l = sc.ctx.P := eq_of_subset_of_card_le (sc.hAsub c_l) (by rw [hAcl3]; exact sc.ctx.P_card_bounds.2)
    exact hAeq ▸ hv1P
  have hav_cl_le : sc.ctx.av y0 c_l <= sc.need y0 + 1 /\ sc.ctx.av y1 c_l <= 7 /\ sc.ctx.av y2 c_l <= sc.need y2 + 1 := by
    have hfail := hstuck c_l hc_lR; dsimp only [CL] at hfail; push Not at hfail
    obtain ⟨b, hb1, hble, hbad⟩ := hfail
    have hb3 : b = 3 := by
      by_contra hne3
      have h0av := sc.ctx.av_ge_sub y0 c_l (sc.not_mem_S_of_mem_A hv0Al)
      have h1av := sc.ctx.av_ge_sub y1 c_l (sc.not_mem_S_of_mem_A hv1Al)
      have h2av := sc.ctx.av_ge_sub y2 c_l (sc.not_mem_S_of_mem_A hv2Al)
      have h1d := sc.dR_le_need (R := R) hv1P
      by_cases hb1' : b = 1
      · subst hb1'
        have hemp : ((sc.A c_l).filter fun v => sc.ctx.av v c_l + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hvA; have hvP := sc.hAsub c_l hvA
          rw [hP3] at hvP; rcases mI hvP with rfl | hv'
          · rcases hd0 with h12 | h10 <;> omega
          · rcases mI hv' with rfl | hv''; omega; rw [mS hv'']; omega
        rw [hemp, card_empty] at hbad; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c_l).filter fun v => sc.ctx.av v c_l + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt'⟩ := mF hv; have hvP := sc.hAsub c_l hvA
          rw [hP3] at hvP; rcases mI hvP with rfl | hv'
          · rcases hd0 with h12 | h10 <;> omega
          · rcases mI hv' with rfl | hv''; exact mem_singleton_self _
            rw [mS hv''] at hlt'; omega
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    subst hb3
    have heq : ((sc.A c_l).filter fun v => sc.ctx.av v c_l + 1 < sc.dR R v + 3) = sc.A c_l :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have h0m : y0 ∈ (sc.A c_l).filter fun v => sc.ctx.av v c_l + 1 < sc.dR R v + 3 := by rw [heq]; exact hv0Al
    have h1m : y1 ∈ (sc.A c_l).filter fun v => sc.ctx.av v c_l + 1 < sc.dR R v + 3 := by rw [heq]; exact hv1Al
    have h2m : y2 ∈ (sc.A c_l).filter fun v => sc.ctx.av v c_l + 1 < sc.dR R v + 3 := by rw [heq]; exact hv2Al
    have h0 := (mF h0m).2; have h1 := (mF h1m).2; have h2 := (mF h2m).2
    have h1d := sc.dR_le_need (R := R) hv1P
    omega
  let Rlight := R.filter fun c => sc.ctx.m c = 1
  have hRl_sub : Rlight ⊆ R.filter fun c => y2 ∈ sc.A c := fun c hc => by
    obtain ⟨hcR, hm1⟩ := mF hc
    have hw4' : sc.ctx.w c <= 4 := by have := sc.ctx.hw_eq c; dsimp only [C2.m] at hm1; omega
    obtain ⟨_, _, _, _, y2', hv2'P, hv2'0, hv2'1, hv2'A, _⟩ := hlight_char c hcR hw4'
    have hv2'eq : y2' = y2 := by
      rw [hP3] at hv2'P; rcases mI hv2'P with h | h; exact absurd h hv2'0
      rcases mI h with h' | h'; exact absurd h' hv2'1; exact mS h'
    exact mFr ⟨hcR, hv2'eq ▸ hv2'A⟩
  have hRl_le : Rlight.card <= sc.need y2 := (card_le_card hRl_sub).trans (by change sc.dR R y2 <= sc.need y2; omega)
  have hM2_le5 : ∀ U : Finset (Fin 8), (∀ c ∈ U, 2 <= sc.ctx.m c) -> U.card <= 5 := fun U hUm => by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum hUm
    have h2 : 8 - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = 8 - U.card := by rw [card_compl, Fintype.card_fin]
      calc 8 - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
  have hA_out_card : ∀ c ∉ R, (sc.A c).card <= 1 /\ (y1 ∉ sc.A c -> sc.A c = ∅) := fun c hcR => by
    obtain ⟨h0, h2⟩ := hA_out_sub c hcR
    have hsub : sc.A c ⊆ {y1} := fun x hx => by
      have hxP := sc.hAsub c hx; rw [hP3] at hxP
      rcases mI hxP with rfl | hx'; exact absurd hx h0
      rcases mI hx' with rfl | hx''; exact mem_singleton_self _
      rw [mS hx''] at hx; exact absurd hx h2
    refine ⟨(card_le_card hsub).trans (by rw [card_singleton]), fun h1 => ?_⟩
    rw [eq_empty_iff_forall_notMem]; intro x hx; rw [mS (hsub hx)] at hx; exact h1 hx
  have hm2_of_out_empty : ∀ c ∉ R, c ≠ c0 -> y1 ∉ sc.A c -> 2 <= sc.ctx.m c := fun c hcR hnec0 hnot1 => by
    have hAc0 := (hA_out_card c hcR).2 hnot1
    have hnotS : y1 ∉ sc.ctx.S c := fun hS =>
      hnec0 (mS (hc0eq ▸ mFr ⟨mem_univ c, hS⟩))
    by_cases hav0 : sc.ctx.av y1 c = 0
    · have := sc.ctx.av_ge_sub y1 c hnotS; have := sc.ctx.hw_eq c; dsimp only [C2.m]; omega
    · have hne : c_l ≠ c := fun h => hcR (h ▸ hc_lR)
      have hsw := sc.hswap y1 hv1P c_l c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv1Al (by omega) hnot1
      rw [hAcl3, hAc0, card_empty] at hsw
      have := sc.ctx.av_ge_sub y1 c hnotS; have := sc.ctx.hw_eq c; dsimp only [C2.m]; omega
  have hm2_of_out_v1 : ∀ c ∉ R, y1 ∈ sc.A c -> sc.ctx.m c = 1 ->
      sc.need y2 = 1 /\ sc.ctx.d2 y0 = 10 /\ y0 ∈ sc.ctx.S c /\ sc.ctx.w c = 3 := fun c hcR hv1c hm1 => by
    have hw4' : sc.ctx.w c <= 4 := by have := sc.ctx.hw_eq c; dsimp only [C2.m] at hm1; omega
    have hAc1 : (sc.A c).card <= 1 := (hA_out_card c hcR).1
    have hne : c_l ≠ c := fun h => hcR (h ▸ hc_lR)
    have hnot0A := (hA_out_sub c hcR).1
    have hnot2A := (hA_out_sub c hcR).2
    have hv0S : y0 ∈ sc.ctx.S c := by
      by_contra hnotS
      have hav0 := sc.ctx.av_ge_sub y0 c hnotS
      have hsw := sc.hswap y0 hv0P c_l c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv0Al (by rcases hd0 with h12 | h10 <;> omega) hnot0A
      rw [hAcl3] at hsw; rcases hd0 with h12 | h10 <;> omega
    have hd0_10 : sc.ctx.d2 y0 = 10 := by
      rcases hd0 with h12 | h10
      · exfalso; have : 1 <= (sc.ctx.inS y0).card := card_pos.mpr ⟨c, mFr ⟨mem_univ c, hv0S⟩⟩
        have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
      · exact h10
    have hwc3 : sc.ctx.w c = 3 := by
      have hb1 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y0; omega) hv0S
      have := sc.ctx.hw_eq c; dsimp only [C2.m] at hm1; omega
    have hnv2_1 : sc.need y2 = 1 := by
      by_contra hne1
      have hnv2_2 : sc.need y2 = 2 := by omega
      have hv2_notS : y2 ∉ sc.ctx.S c := fun h2S => by
        have := hsep ⟨y2, hv2P, hnv2_2⟩ y0 y2 hv0P hv2P hv20.symm c hv0S h2S; omega
      have hav2 := sc.ctx.av_ge_sub y2 c hv2_notS
      have hsw := sc.hswap y2 hv2P c_l c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv2Al (by omega) hnot2A
      rw [hAcl3] at hsw; omega
    exact ⟨hnv2_1, hd0_10, hv0S, hwc3⟩
  by_cases hex_o1 : ∃ c ∉ R, y1 ∈ sc.A c /\ sc.ctx.m c = 1
  · obtain ⟨co, hco_notR, hco_v1A, hco_m1⟩ := hex_o1
    obtain ⟨hnv2_1, hd0_10, hco_v0S, hco_w3⟩ := hm2_of_out_v1 co hco_notR hco_v1A hco_m1
    have hco_ne_c0 : co ≠ c0 := fun h => sc.not_mem_S_of_mem_A hco_v1A (h ▸ hc0S)
    have hinS0 : (sc.ctx.inS y0).card = 1 := by have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
    have hinS0_eq : sc.ctx.inS y0 = {co} := eq_of_subset_of_card_le
      (fun x hx => by rw [mS hx]; exact mFr ⟨mem_univ co, hco_v0S⟩)
      (by rw [card_singleton, hinS0]) |>.symm
    have hc0_notS0 : y0 ∉ sc.ctx.S c0 := fun hS =>
      hco_ne_c0.symm (mS (hinS0_eq ▸ mFr ⟨mem_univ c0, hS⟩))
    have hother_m2 : ∀ c : Fin 8, c ∉ Rlight -> c ≠ c0 -> c ≠ co -> 2 <= sc.ctx.m c := fun c hnl hnc0 hnco => by
      by_cases hcR : c ∈ R
      · have := sc.ctx.m_ge1 c; by_contra hlt; exact hnl (mFr ⟨hcR, by omega⟩)
      · by_cases hv1c : y1 ∈ sc.A c
        · by_contra hlt; have hm1 : sc.ctx.m c = 1 := by have := sc.ctx.m_ge1 c; omega
          obtain ⟨_, _, hc_v0S, _⟩ := hm2_of_out_v1 c hcR hv1c hm1
          exact hnco (mS (hinS0_eq ▸ mFr ⟨mem_univ c, hc_v0S⟩))
        · exact hm2_of_out_empty c hcR hnc0 hv1c
    by_cases hmc0 : sc.ctx.m c0 = 1
    · have hw_c0 : sc.ctx.w c0 = 3 := by
        have hb1 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc0S
        have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hmc0; omega
      have hc0_notR : c0 ∉ R := fun hR => by obtain ⟨hw4', _⟩ := hlight_char c0 hR (by omega); omega
      have hAc0 : sc.A c0 = ∅ := (hA_out_card c0 hc0_notR).2 (fun hA => sc.not_mem_S_of_mem_A hA hc0S)
      have hav0_c0 := sc.ctx.av_ge_sub y0 c0 hc0_notS0
      have hne : c_l ≠ c0 := fun h => hc0_notR (h ▸ hc_lR)
      have hsw := sc.hswap y0 hv0P c_l c0 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv0Al (by omega) (by rw [hAc0]; exact notMem_empty _)
      rw [hAcl3, hAc0, card_empty] at hsw; omega
    · have hmc0_2 : 2 <= sc.ctx.m c0 := by have := sc.ctx.m_ge1 c0; omega
      let H := univ \ insert co Rlight
      have hHm2 : ∀ c ∈ H, 2 <= sc.ctx.m c := fun c hc => by
        have hni := (mem_sdiff.mp hc).2
        by_cases hc0' : c = c0; exact hc0' ▸ hmc0_2
        exact hother_m2 c (fun h => hni (mem_insert_of_mem h)) hc0' (fun h => hni (h ▸ mem_insert_self _ _))
      have hHc : H.card = 8 - (insert co Rlight).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have hins : (insert co Rlight).card <= Rlight.card + 1 := card_insert_le _ _
      have := hM2_le5 H hHm2; omega
  · push Not at hex_o1
    have hm2_other : ∀ c : Fin 8, c ∉ Rlight -> c ≠ c0 -> 2 <= sc.ctx.m c := fun c hnotl hnec0 => by
      by_cases hcR : c ∈ R
      · have := sc.ctx.m_ge1 c; by_contra hlt; exact hnotl (mFr ⟨hcR, by omega⟩)
      · by_cases hv1c : y1 ∈ sc.A c
        · have := hex_o1 c hcR hv1c; have := sc.ctx.m_ge1 c; omega
        · exact hm2_of_out_empty c hcR hnec0 hv1c
    let H := univ \ insert c0 Rlight
    have hH_m2 : ∀ c ∈ H, 2 <= sc.ctx.m c := fun c hc => by
      have hni := (mem_sdiff.mp hc).2
      exact hm2_other c (fun h => hni (mem_insert_of_mem h)) (fun h => hni (h ▸ mem_insert_self _ _))
    have hH_le5 := hM2_le5 H hH_m2
    have hH_card : H.card = 8 - (insert c0 Rlight).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hins_le : (insert c0 Rlight).card <= Rlight.card + 1 := card_insert_le _ _
    have hnv2_eq2 : sc.need y2 = 2 := by omega
    have hRl_eq2 : Rlight.card = 2 := by omega
    have hH_eq5 : H.card = 5 := by omega
    have hc0_notRl : c0 ∉ Rlight := fun h => by have := card_insert_of_mem h; omega
    have hmc0_eq1 : sc.ctx.m c0 = 1 := by
      by_contra hne1
      have hc0_m2 : 2 <= sc.ctx.m c0 := by have := sc.ctx.m_ge1 c0; omega
      have hc0_notH : c0 ∉ H := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have hle := hM2_le5 (insert c0 H) (fun c hc => by rcases mI hc with rfl | hc'; exact hc0_m2; exact hH_m2 c hc')
      rw [card_insert_of_notMem hc0_notH, hH_eq5] at hle; omega
    have hw_c0 : sc.ctx.w c0 = 3 := by
      have hb1 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc0S
      have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hmc0_eq1; omega
    have hc0_notR : c0 ∉ R := fun hR => by obtain ⟨hw4', _⟩ := hlight_char c0 hR (by omega); omega
    have hAc0 : sc.A c0 = ∅ := (hA_out_card c0 hc0_notR).2 (fun hA => sc.not_mem_S_of_mem_A hA hc0S)
    have hv0_notS : y0 ∉ sc.ctx.S c0 := fun hS => by
      have := hsep ⟨y2, hv2P, hnv2_eq2⟩ y0 y1 hv0P hv1P hv01 c0 hS hc0S; omega
    have hav0_c0 : sc.ctx.d2 y0 - 3 <= sc.ctx.av y0 c0 := by have := sc.ctx.av_ge_sub y0 c0 hv0_notS; omega
    have hne : c_l ≠ c0 := fun h => hc0_notR (h ▸ hc_lR)
    have hsw := sc.hswap y0 hv0P c_l c0 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hv0Al (by rcases hd0 with h12 | h10 <;> omega) (by rw [hAc0]; exact notMem_empty _)
    rw [hAcl3, hAc0, card_empty] at hsw
    rcases hd0 with h12 | h10 <;> omega
lemma hex_good_d12 {k : ℕ} (sc : SK k) {v : Fin 13} (hvP : v ∈ sc.ctx.P)
    (hd12 : sc.ctx.d2 v = 12) (hneed : sc.need v = k - 1) (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) (hpos : 1 <= sc.dR R v) :
    ∃ c ∈ R, v ∈ sc.A c /\ sc.dR R v <= sc.ctx.av v c := by
  by_contra hno; push Not at hno
  let RA := R.filter fun c => v ∈ sc.A c
  have hRAc : RA.card = sc.dR R v := rfl
  have hRle5 := sc.R_card_le5_of_w6 hw6
  have hd_le5 : sc.dR R v <= 5 := (card_le_card (filter_subset _ _)).trans hRle5
  have hd_ge2 : 2 <= sc.dR R v := by
    by_contra hlt; have hd1 : sc.dR R v = 1 := by omega
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < RA.card)
    have hav := sc.hAval c v (mF hc).2
    have := hno c (mF hc).1 (mF hc).2; omega
  have hnotS : ∀ c : Fin k, v ∉ sc.ctx.S c := fun c hS => by
    have : 1 <= (sc.ctx.inS v).card := card_pos.mpr ⟨c, mFr ⟨mem_univ c, hS⟩⟩
    have := sc.ctx.inS_card v; have := sc.ctx.deg12 v; omega
  have hAv_c : (univ.filter fun c : Fin k => v ∈ sc.A c).card = k - 1 := by rw [sc.hAdeg v hvP, hneed]
  have hZc : (univ.filter fun c : Fin k => v ∉ sc.A c).card = 1 := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun c => v ∈ sc.A c)
    rw [card_univ, Fintype.card_fin] at hsp; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  obtain ⟨cz, hcz_eq⟩ := card_eq_one.mp hZc
  have hcz_notA : v ∉ sc.A cz := by
    have hm : cz ∈ univ.filter fun c : Fin k => v ∉ sc.A c := by rw [hcz_eq]; exact mem_singleton_self cz
    exact (mF hm).2
  have hcz_notRA : cz ∉ RA := fun h => hcz_notA (mF h).2
  have hAcz_le2 : (sc.A cz).card <= 2 := by
    have hsub : sc.A cz ⊆ sc.ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hcz_notA (h ▸ hu), sc.hAsub cz hu⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP]; have := sc.ctx.P_card_bounds.2; omega)
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < RA.card)
  have hc1R := (mF hc1).1; have hc1A := (mF hc1).2
  have hav_cz : sc.ctx.av v cz <= sc.dR R v := by
    by_cases h0 : sc.ctx.av v cz = 0; omega
    have hne : c1 ≠ cz := fun h => hcz_notA (h ▸ hc1A)
    have hsw := sc.hswap v hvP c1 cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hc1A (by omega) hcz_notA
    have hAc1 : 1 <= (sc.A c1).card := card_pos.mpr ⟨v, hc1A⟩
    have := hno c1 hc1R hc1A; omega
  have hw_cz : 12 - sc.dR R v <= sc.ctx.w cz := by have := sc.ctx.av_ge_sub v cz (hnotS cz); omega
  have hw_RA : ∀ c ∈ RA, 13 - sc.dR R v <= sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (hnotS c)
    have := hno c (mF hc).1 (mF hc).2; omega
  let U := insert cz RA
  have hUc : U.card = sc.dR R v + 1 := by rw [card_insert_of_notMem hcz_notRA, hRAc]
  have hsum_U : sc.dR R v * (13 - sc.dR R v) + (12 - sc.dR R v) <= ∑ c ∈ U, sc.ctx.w c := by
    rw [sum_insert hcz_notRA]
    have hRA_s : sc.dR R v * (13 - sc.dR R v) <= ∑ c ∈ RA, sc.ctx.w c := by
      calc sc.dR R v * (13 - sc.dR R v) = ∑ _c ∈ RA, (13 - sc.dR R v) := by rw [sum_const, smul_eq_mul, hRAc]
        _ <= ∑ c ∈ RA, sc.ctx.w c := sum_le_sum hw_RA
    omega
  have hsum_Uc : 3 * (k - (sc.dR R v + 1)) <= ∑ c ∈ Uᶜ, sc.ctx.w c := by
    have hcc : Uᶜ.card = k - (sc.dR R v + 1) := by rw [card_compl, Fintype.card_fin, hUc]
    calc 3 * (k - (sc.dR R v + 1)) = ∑ _c ∈ Uᶜ, 3 := by rw [sum_const, smul_eq_mul, hcc, mul_comm]
      _ <= ∑ c ∈ Uᶜ, sc.ctx.w c := sum_le_sum fun c _ => sc.ctx.hw_ge3 c
  have hadd := sum_add_sum_compl U sc.ctx.w; have hsw := sc.ctx.sum_w_eq
  rcases sc.ctx.hk_rng with rfl | rfl <;>
    (have hdeg_cases : sc.dR R v = 2 \/ sc.dR R v = 3 \/ sc.dR R v = 4 \/ sc.dR R v = 5 := by omega;
     rcases hdeg_cases with h | h | h | h <;> rw [h] at hsum_U hsum_Uc <;> omega)
lemma hex_good_v0_d10 {k : ℕ} (sc : SK k) {v : Fin 13} (hvP : v ∈ sc.ctx.P)
    (hd10 : sc.ctx.d2 v = 10) (hneed : sc.need v = k - 3) (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) (hpos : 1 <= sc.dR R v) :
    ∃ c ∈ R, v ∈ sc.A c /\ sc.dR R v <= sc.ctx.av v c := by
  by_contra hno; push Not at hno
  let RA := R.filter fun c => v ∈ sc.A c
  have hRAc : RA.card = sc.dR R v := rfl
  have hd_le : sc.dR R v <= k - 3 := by have := sc.dR_le_need (R := R) hvP; omega
  have hd_ge2 : 2 <= sc.dR R v := by
    by_contra hlt; have hd1 : sc.dR R v = 1 := by omega
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < RA.card)
    have hav := sc.hAval c v (mF hc).2
    have := hno c (mF hc).1 (mF hc).2; omega
  have hinSc : (sc.ctx.inS v).card = 1 := by have := sc.ctx.inS_card v; have := sc.ctx.deg12 v; omega
  let Z := univ.filter fun c : Fin k => v ∉ sc.A c /\ v ∉ sc.ctx.S c
  have hZc : Z.card = 2 := by
    let Av := univ.filter fun c : Fin k => v ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS v ∪ Z) = univ := by
      ext c; simp only [Av, C2.inS, Z, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : v ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : v ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1 : Disjoint Av (sc.ctx.inS v ∪ Z) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ
      · exact sc.not_mem_S_of_mem_A hA (mF hS).2
      · exact (mF hZ).2.1 hA
    have hd2 : Disjoint (sc.ctx.inS v) Z := disjoint_left.mpr fun c hS hZ =>
      (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_univ, Fintype.card_fin,
      sc.hAdeg v hvP, hneed, hinSc] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hdj_Z_RA : Disjoint Z RA := disjoint_left.mpr fun c hZ hRA =>
    (mF hZ).2.1 (mF hRA).2
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < RA.card)
  have hc1R := (mF hc1).1; have hc1A := (mF hc1).2
  have hw_Z : ∀ cz ∈ Z, max 6 (10 - sc.dR R v) <= sc.ctx.w cz := fun cz hcz => by
    have hnotA := (mF hcz).2.1; have hnotS := (mF hcz).2.2
    have hAcz_le2 : (sc.A cz).card <= 2 := by
      have hsub : sc.A cz ⊆ sc.ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hnotA (h ▸ hu), sc.hAsub cz hu⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP]; have := sc.ctx.P_card_bounds.2; omega)
    have hav_cz : sc.ctx.av v cz <= sc.dR R v := by
      by_cases h0 : sc.ctx.av v cz = 0; omega
      have hne : c1 ≠ cz := fun h => hnotA (h ▸ hc1A)
      have hsw := sc.hswap v hvP c1 cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hc1A (by omega) hnotA
      have hAc1 : 1 <= (sc.A c1).card := card_pos.mpr ⟨v, hc1A⟩
      have := hno c1 hc1R hc1A; omega
    have h1 := sc.ctx.av_ge_sub v cz hnotS
    have h2 := sc.ctx.hw_eq cz
    have hge5 : 5 <= sc.ctx.w cz := by rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    have hge6 : 6 <= sc.ctx.w cz := by omega
    rw [max_le_iff]; exact ⟨hge6, by omega⟩
  have hw_RA : ∀ c ∈ RA, 11 - sc.dR R v <= sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A (mF hc).2)
    have := hno c (mF hc).1 (mF hc).2; omega
  let U := Z ∪ RA
  have hUc : U.card = sc.dR R v + 2 := by rw [card_union_of_disjoint hdj_Z_RA, hZc, hRAc]; omega
  have hsum_U : 2 * max 6 (10 - sc.dR R v) + sc.dR R v * (11 - sc.dR R v) <= ∑ c ∈ U, sc.ctx.w c := by
    rw [sum_union hdj_Z_RA]
    have hZs : 2 * max 6 (10 - sc.dR R v) <= ∑ c ∈ Z, sc.ctx.w c := by
      calc 2 * max 6 (10 - sc.dR R v) = ∑ _c ∈ Z, max 6 (10 - sc.dR R v) := by rw [sum_const, smul_eq_mul, hZc]
        _ <= ∑ c ∈ Z, sc.ctx.w c := sum_le_sum hw_Z
    have hRAs : sc.dR R v * (11 - sc.dR R v) <= ∑ c ∈ RA, sc.ctx.w c := by
      calc sc.dR R v * (11 - sc.dR R v) = ∑ _c ∈ RA, (11 - sc.dR R v) := by rw [sum_const, smul_eq_mul, hRAc]
        _ <= ∑ c ∈ RA, sc.ctx.w c := sum_le_sum hw_RA
    omega
  have hsum_Uc : 3 * (k - (sc.dR R v + 2)) <= ∑ c ∈ Uᶜ, sc.ctx.w c := by
    have hcc : Uᶜ.card = k - (sc.dR R v + 2) := by rw [card_compl, Fintype.card_fin, hUc]
    calc 3 * (k - (sc.dR R v + 2)) = ∑ _c ∈ Uᶜ, 3 := by rw [sum_const, smul_eq_mul, hcc, mul_comm]
      _ <= ∑ c ∈ Uᶜ, sc.ctx.w c := sum_le_sum fun c _ => sc.ctx.hw_ge3 c
  have hadd := sum_add_sum_compl U sc.ctx.w; have hsw := sc.ctx.sum_w_eq
  rcases sc.ctx.hk_rng with rfl | rfl <;>
    (have hcases : sc.dR R v = 2 \/ sc.dR R v = 3 \/ sc.dR R v = 4 \/ sc.dR R v = 5 := by omega;
     rcases hcases with h | h | h | h <;> rw [h] at hsum_U hsum_Uc <;> omega)
lemma hex_good_v1_d10 {k : ℕ} (sc : SK k) {v : Fin 13} (hvP : v ∈ sc.ctx.P)
    (hd10 : sc.ctx.d2 v = 10) (hneed : sc.need v = k - 2) (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c)
    (hdle : sc.dR R v <= k - 3) (hpos : 1 <= sc.dR R v) :
    ∃ c ∈ R, v ∈ sc.A c /\ sc.dR R v <= sc.ctx.av v c := by
  by_contra hno; push Not at hno
  let RA := R.filter fun c => v ∈ sc.A c
  have hRAc : RA.card = sc.dR R v := rfl
  have hd_ge2 : 2 <= sc.dR R v := by
    by_contra hlt; have hd1 : sc.dR R v = 1 := by omega
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < RA.card)
    have hav := sc.hAval c v (mF hc).2
    have := hno c (mF hc).1 (mF hc).2; omega
  have hinSc : (sc.ctx.inS v).card = 1 := by have := sc.ctx.inS_card v; have := sc.ctx.deg12 v; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hinSc
  have hc0S : v ∈ sc.ctx.S c0 := by
    have hm : c0 ∈ sc.ctx.inS v := by rw [hc0eq]; exact mem_singleton_self c0
    exact (mF hm).2
  let Z := univ.filter fun c : Fin k => v ∉ sc.A c /\ v ∉ sc.ctx.S c
  have hZc : Z.card = 1 := by
    let Av := univ.filter fun c : Fin k => v ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS v ∪ Z) = univ := by
      ext c; simp only [Av, C2.inS, Z, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : v ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : v ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1 : Disjoint Av (sc.ctx.inS v ∪ Z) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ
      · exact sc.not_mem_S_of_mem_A hA (mF hS).2
      · exact (mF hZ).2.1 hA
    have hd2 : Disjoint (sc.ctx.inS v) Z := disjoint_left.mpr fun c hS hZ =>
      (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_univ, Fintype.card_fin,
      sc.hAdeg v hvP, hneed, hinSc] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  obtain ⟨cz, hcz_eq⟩ := card_eq_one.mp hZc
  have hcz_mem : cz ∈ Z := hcz_eq ▸ mem_singleton_self cz
  have hcz_notA := (mF hcz_mem).2.1
  have hcz_notS := (mF hcz_mem).2.2
  have hcz_notRA : cz ∉ RA := fun h => hcz_notA (mF h).2
  have hc0_notRA : c0 ∉ RA := fun h => sc.not_mem_S_of_mem_A (mF h).2 hc0S
  have hc0_ne_cz : c0 ≠ cz := fun h => hcz_notS (h ▸ hc0S)
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < RA.card)
  have hc1R := (mF hc1).1; have hc1A := (mF hc1).2
  have hAcz_le2 : (sc.A cz).card <= 2 := by
    have hsub : sc.A cz ⊆ sc.ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hcz_notA (h ▸ hu), sc.hAsub cz hu⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP]; have := sc.ctx.P_card_bounds.2; omega)
  have hav_cz : sc.ctx.av v cz <= sc.dR R v := by
    by_cases h0 : sc.ctx.av v cz = 0; omega
    have hne : c1 ≠ cz := fun h => hcz_notA (h ▸ hc1A)
    have hsw := sc.hswap v hvP c1 cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hc1A (by omega) hcz_notA
    have hAc1 : 1 <= (sc.A c1).card := card_pos.mpr ⟨v, hc1A⟩
    have := hno c1 hc1R hc1A; omega
  have hw_cz : max 6 (10 - sc.dR R v) <= sc.ctx.w cz := by
    have := sc.ctx.av_ge_sub v cz hcz_notS; have := sc.ctx.hw_eq cz
    have hge5 : 5 <= sc.ctx.w cz := by rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    have hge6 : 6 <= sc.ctx.w cz := by omega
    rw [max_le_iff]; exact ⟨hge6, by omega⟩
  have hm_cz : 2 <= sc.ctx.m cz := by
    have := sc.ctx.hw_eq cz; have := sc.ctx.ha_le2 cz; dsimp only [C2.m]; omega
  have hd_le4 : sc.dR R v <= 4 := by
    by_contra hgt4
    have hd5 : sc.dR R v = 5 := by rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    let U6 := insert cz RA
    have hU6c : U6.card = 6 := by rw [card_insert_of_notMem hcz_notRA, hRAc, hd5]
    have h1 : 12 <= ∑ c ∈ U6, sc.ctx.m c := by
      calc 12 = ∑ _c ∈ U6, 2 := by rw [sum_const, smul_eq_mul, hU6c]
        _ <= ∑ c ∈ U6, sc.ctx.m c := sum_le_sum fun c hc => by
          rcases mI hc with rfl | hc'; exact hm_cz
          have := hw6 c (mF hc').1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
    have h2 : k - 6 <= ∑ c ∈ U6ᶜ, sc.ctx.m c := by
      have hcc : U6ᶜ.card = k - 6 := by rw [card_compl, Fintype.card_fin, hU6c]
      calc k - 6 = ∑ _c ∈ U6ᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ U6ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U6 sc.ctx.m; have hsm := sc.ctx.sum_m_eq
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  by_cases hm0 : sc.ctx.m c0 = 1
  · have hb0 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 v; omega) hc0S
    have hw0 : sc.ctx.w c0 = 3 := by have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hm0; omega
    have hw_RA9 : ∀ c ∈ RA, 9 <= sc.ctx.w c := fun c hc => by
      have hbon := sc.ctx.av_ge_bonus_single v c c0 (sc.not_mem_S_of_mem_A (mF hc).2) hc0S hm0
      have havlt := hno c (mF hc).1 (mF hc).2
      have hweq := sc.ctx.hw_eq c; have hale2 := sc.ctx.ha_le2 c
      split_ifs at hbon <;> omega
    have hm_RA3 : ∀ c ∈ RA, 3 <= sc.ctx.m c := fun c hc => by
      have := hw_RA9 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
    let U := insert cz RA
    have hUc : U.card = sc.dR R v + 1 := by rw [card_insert_of_notMem hcz_notRA, hRAc]
    have hcz_m3_of_2 : sc.dR R v = 2 -> 3 <= sc.ctx.m cz := fun hd2 => by
      have hbon := sc.ctx.av_ge_bonus_single v cz c0 hcz_notS hc0S hm0
      have hweq := sc.ctx.hw_eq cz; have hale2 := sc.ctx.ha_le2 cz; dsimp only [C2.m]
      split_ifs at hbon <;> omega
    have h1 : 3 * sc.dR R v + (if sc.dR R v = 2 then 3 else 2) <= ∑ c ∈ U, sc.ctx.m c := by
      rw [sum_insert hcz_notRA]
      have hRAs : 3 * sc.dR R v <= ∑ c ∈ RA, sc.ctx.m c := by
        calc 3 * sc.dR R v = ∑ _c ∈ RA, 3 := by rw [sum_const, smul_eq_mul, hRAc, mul_comm]
          _ <= ∑ c ∈ RA, sc.ctx.m c := sum_le_sum hm_RA3
      split_ifs with h2; have := hcz_m3_of_2 h2; omega; omega
    have h2 : k - (sc.dR R v + 1) <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = k - (sc.dR R v + 1) := by rw [card_compl, Fintype.card_fin, hUc]
      calc k - (sc.dR R v + 1) = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq
    split_ifs at h1; all_goals (rcases sc.ctx.hk_rng with rfl | rfl <;> omega)
  · have hm0_ge2 : 2 <= sc.ctx.m c0 := by have := sc.ctx.m_ge1 c0; omega
    have hw0_ge6 : 6 <= sc.ctx.w c0 := by have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hm0_ge2; omega
    let U := insert c0 (insert cz RA)
    have hc0_ni : c0 ∉ insert cz RA := fun h => by
      rcases mI h with rfl | h'; exact hc0_ne_cz rfl; exact hc0_notRA h'
    have hUc : U.card = sc.dR R v + 2 := by rw [card_insert_of_notMem hc0_ni, card_insert_of_notMem hcz_notRA, hRAc]
    by_cases hd2 : sc.dR R v = 2
    · have hm_RA3 : ∀ c ∈ RA, 3 <= sc.ctx.m c := fun c hc => by
        have := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A (mF hc).2)
        have := hno c (mF hc).1 (mF hc).2
        have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
      have h1 : 10 <= ∑ c ∈ U, sc.ctx.m c := by
        rw [sum_insert hc0_ni, sum_insert hcz_notRA]
        have hRAs : 6 <= ∑ c ∈ RA, sc.ctx.m c := by
          calc 6 = ∑ _c ∈ RA, 3 := by rw [sum_const, smul_eq_mul, hRAc, hd2]
            _ <= ∑ c ∈ RA, sc.ctx.m c := sum_le_sum hm_RA3
        omega
      have h2 : k - 4 <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
        have hcc : Uᶜ.card = k - 4 := by rw [card_compl, Fintype.card_fin, hUc, hd2]
        calc k - 4 = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq
      rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    · have hsum_U : 6 + max 6 (10 - sc.dR R v) + sc.dR R v * (11 - sc.dR R v) <= ∑ c ∈ U, sc.ctx.w c := by
        rw [sum_insert hc0_ni, sum_insert hcz_notRA]
        have hRAs : sc.dR R v * (11 - sc.dR R v) <= ∑ c ∈ RA, sc.ctx.w c := by
          calc sc.dR R v * (11 - sc.dR R v) = ∑ _c ∈ RA, (11 - sc.dR R v) := by rw [sum_const, smul_eq_mul, hRAc]
            _ <= ∑ c ∈ RA, sc.ctx.w c := sum_le_sum fun c hc => by
              have := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A (mF hc).2)
              have := hno c (mF hc).1 (mF hc).2; omega
        omega
      have hsum_Uc : 3 * (k - (sc.dR R v + 2)) <= ∑ c ∈ Uᶜ, sc.ctx.w c := by
        have hcc : Uᶜ.card = k - (sc.dR R v + 2) := by rw [card_compl, Fintype.card_fin, hUc]
        calc 3 * (k - (sc.dR R v + 2)) = ∑ _c ∈ Uᶜ, 3 := by rw [sum_const, smul_eq_mul, hcc, mul_comm]
          _ <= ∑ c ∈ Uᶜ, sc.ctx.w c := sum_le_sum fun c _ => sc.ctx.hw_ge3 c
      have hadd := sum_add_sum_compl U sc.ctx.w; have hsw := sc.ctx.sum_w_eq
      have h34 : sc.dR R v = 3 \/ sc.dR R v = 4 := by omega
      rcases sc.ctx.hk_rng with rfl | rfl <;>
        (rcases h34 with h | h <;> rw [h] at hsum_U hsum_Uc <;> omega)
lemma R_empty_P2_K {k : ℕ} (sc : SK k) {y0 y1 : Fin 13} (hv01 : y0 ≠ y1)
    (hv0P : y0 ∈ sc.ctx.P) (hv1P : y1 ∈ sc.ctx.P)
    (hd0 : sc.ctx.d2 y0 = 12 \/ sc.ctx.d2 y0 = 10) (hd1 : sc.ctx.d2 y1 = 10)
    (hneed0 : sc.need y0 = sc.ctx.d2 y0 - (13 - k)) (hneed1 : sc.need y1 = k - 2)
    (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hRne : R.Nonempty) (hstuck : ∀ c ∈ R, ¬ sc.CL R c)
    (hAc_sub2 : ∀ c ∈ R, sc.A c ⊆ {y0, y1})
    (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) (hdeg1_le : sc.dR R y1 <= k - 3) :
    False := by
  have hAc_ne_empty : ∀ c ∈ R, (sc.A c).Nonempty := fun c hcR => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hstuck c hcR fun b hb1 hble => by rw [hemp, card_empty] at hble; omega
  have hgood0 : 1 <= sc.dR R y0 -> ∃ c ∈ R, y0 ∈ sc.A c /\ sc.dR R y0 <= sc.ctx.av y0 c := fun hp => by
    rcases hd0 with h12 | h10
    · exact sc.hex_good_d12 hv0P h12 (by rcases sc.ctx.hk_rng with rfl | rfl <;> omega) hfix hw6 hp
    · exact sc.hex_good_v0_d10 hv0P h10 (by rcases sc.ctx.hk_rng with rfl | rfl <;> omega) hfix hw6 hp
  have hgood1 : 1 <= sc.dR R y1 -> ∃ c ∈ R, y1 ∈ sc.A c /\ sc.dR R y1 <= sc.ctx.av y1 c := fun hp =>
    sc.hex_good_v1_d10 hv1P hd1 hneed1 hfix hw6 hdeg1_le hp
  have hdeg0_pos : 1 <= sc.dR R y0 := by
    by_contra h0
    have hno0 : ∀ c ∈ R, y0 ∉ sc.A c := fun c hcR hA => by have := sc.dR_pos_of_mem hcR hA; omega
    obtain ⟨cr, hcr⟩ := hRne
    obtain ⟨u, hu⟩ := hAc_ne_empty cr hcr
    have hv1_cr : y1 ∈ sc.A cr := by
      rcases mI (hAc_sub2 cr hcr hu) with rfl | h'; exact absurd hu (hno0 cr hcr)
      rw [mS h'] at hu; exact hu
    obtain ⟨cg, hcgR, hcgA, hcgav⟩ := hgood1 (sc.dR_pos_of_mem hcr hv1_cr)
    apply hstuck cg hcgR; intro b hb1 hble
    have hAcg : sc.A cg = {y1} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx; rcases mI (hAc_sub2 cg hcgR hx) with rfl | h'; exact absurd hx (hno0 cg hcgR); exact mS h'
      · rintro rfl; exact hcgA
    rw [hAcg, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
    rw [hAcg]; have hemp : ({y1} : B13).filter (fun v => sc.ctx.av v cg + 1 < sc.dR R v + 1) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
    rw [hemp, card_empty]; omega
  have hdeg1_pos : 1 <= sc.dR R y1 := by
    by_contra h0
    have hno1 : ∀ c ∈ R, y1 ∉ sc.A c := fun c hcR hA => by have := sc.dR_pos_of_mem hcR hA; omega
    obtain ⟨cg, hcgR, hcgA, hcgav⟩ := hgood0 hdeg0_pos
    apply hstuck cg hcgR; intro b hb1 hble
    have hAcg : sc.A cg = {y0} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx; rcases mI (hAc_sub2 cg hcgR hx) with rfl | h'; rfl
        rw [mS h'] at hx; exact absurd hx (hno1 cg hcgR)
      · rintro rfl; exact hcgA
    rw [hAcg, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
    rw [hAcg]; have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v cg + 1 < sc.dR R v + 1) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
    rw [hemp, card_empty]; omega
  have hstuck_pair : ∀ c ∈ R, y0 ∈ sc.A c -> y1 ∈ sc.A c ->
      (sc.dR R y0 <= sc.ctx.av y0 c -> sc.ctx.av y1 c <= sc.dR R y1) /\
      (sc.dR R y1 <= sc.ctx.av y1 c -> sc.ctx.av y0 c <= sc.dR R y0) /\
      (sc.dR R y0 + 1 <= sc.ctx.av y0 c -> sc.ctx.av y1 c + 1 <= sc.dR R y1) := by
    intro c hcR h0A h1A
    have hAeq : sc.A c = {y0, y1} := eq_of_subset_of_card_le (hAc_sub2 c hcR) (by
      rw [card_pair hv01]
      have hsub : ({y0, y1} : B13) ⊆ sc.A c := fun x hx => by
        rcases mI hx with rfl | h'; exact h0A; rw [mS h']; exact h1A
      exact (by rw [card_pair hv01] : 2 = ({y0, y1} : B13).card).trans_le (card_le_card hsub))
    have hfail := hstuck c hcR; dsimp only [CL] at hfail; push Not at hfail
    obtain ⟨b, hb1, hble, hbad⟩ := hfail
    rw [hAeq, card_pair hv01] at hble
    refine ⟨fun hg0 => ?_, fun hg1 => ?_, fun hsg0 => ?_⟩
    · by_contra hgt
      by_cases hb1' : b = 1
      · subst hb1'; have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff, hAeq]; intro v hv
          rcases mI hv with rfl | h'; omega; rw [mS h']; omega
        rw [hemp, card_empty] at hbad; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 2) ⊆ {y0} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
          rcases mI hvA with rfl | h'; exact mem_singleton_self _
          rw [mS h'] at hlt; omega
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    · by_contra hgt
      by_cases hb1' : b = 1
      · subst hb1'; have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff, hAeq]; intro v hv
          rcases mI hv with rfl | h'; omega; rw [mS h']; omega
        rw [hemp, card_empty] at hbad; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
          rcases mI hvA with rfl | h'; omega
          rw [mS h']; exact mem_singleton_self _
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    · by_contra hgt
      by_cases hb1' : b = 1
      · subst hb1'; have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff, hAeq]; intro v hv
          rcases mI hv with rfl | h'; omega; rw [mS h']; omega
        rw [hemp, card_empty] at hbad; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
          rcases mI hvA with rfl | h'; omega
          rw [mS h']; exact mem_singleton_self _
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
  obtain ⟨c0g, hc0gR, hc0g0A, hc0gav⟩ := hgood0 hdeg0_pos
  have hc0g1A : y1 ∈ sc.A c0g := by
    by_contra hnot1; apply hstuck c0g hc0gR; intro b hb1 hble
    have hAeq : sc.A c0g = {y0} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx; rcases mI (hAc_sub2 c0g hc0gR hx) with rfl | h'; rfl
        rw [mS h'] at hx; exact absurd hx hnot1
      · rintro rfl; exact hc0g0A
    rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
    rw [hAeq]; have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v c0g + 1 < sc.dR R v + 1) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
    rw [hemp, card_empty]; omega
  have hc0g_av1 : sc.ctx.av y1 c0g <= sc.dR R y1 := (hstuck_pair c0g hc0gR hc0g0A hc0g1A).1 hc0gav
  have hc0g_card : (sc.A c0g).card = 2 := by
    have hAeq : sc.A c0g = {y0, y1} := eq_of_subset_of_card_le (hAc_sub2 c0g hc0gR) (by
      rw [card_pair hv01]
      have hsub : ({y0, y1} : B13) ⊆ sc.A c0g := fun x hx => by
        rcases mI hx with rfl | h'; exact hc0g0A; rw [mS h']; exact hc0g1A
      exact (by rw [card_pair hv01] : 2 = ({y0, y1} : B13).card).trans_le (card_le_card hsub))
    rw [hAeq, card_pair hv01]
  obtain ⟨c1g, hc1gR, hc1g1A, hc1gav⟩ := hgood1 hdeg1_pos
  have hc1g0A : y0 ∈ sc.A c1g := by
    by_contra hnot0; apply hstuck c1g hc1gR; intro b hb1 hble
    have hAeq : sc.A c1g = {y1} := by
      ext x; simp only [mem_singleton]; constructor
      · intro hx; rcases mI (hAc_sub2 c1g hc1gR hx) with rfl | h'; exact absurd hx hnot0; exact mS h'
      · rintro rfl; exact hc1g1A
    rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
    rw [hAeq]; have hemp : ({y1} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
    rw [hemp, card_empty]; omega
  have hc1g_av0 : sc.ctx.av y0 c1g <= sc.dR R y0 := (hstuck_pair c1g hc1gR hc1g0A hc1g1A).2.1 hc1gav
  have hc1g_card : (sc.A c1g).card = 2 := by
    have hAeq : sc.A c1g = {y0, y1} := eq_of_subset_of_card_le (hAc_sub2 c1g hc1gR) (by
      rw [card_pair hv01]
      have hsub : ({y0, y1} : B13) ⊆ sc.A c1g := fun x hx => by
        rcases mI hx with rfl | h'; exact hc1g0A; rw [mS h']; exact hc1g1A
      exact (by rw [card_pair hv01] : 2 = ({y0, y1} : B13).card).trans_le (card_le_card hsub))
    rw [hAeq, card_pair hv01]
  let Z0 := univ.filter fun c : Fin k => y0 ∉ sc.A c /\ y0 ∉ sc.ctx.S c
  let Z1 := univ.filter fun c : Fin k => y1 ∉ sc.A c /\ y1 ∉ sc.ctx.S c
  let RA0 := R.filter fun c => y0 ∈ sc.A c
  let RA1 := R.filter fun c => y1 ∈ sc.A c
  have hZ0_av : ∀ c ∈ Z0, sc.ctx.av y0 c <= sc.dR R y0 := fun c hc => by
    have hnotA := (mF hc).2.1
    by_cases h0 : sc.ctx.av y0 c = 0; omega
    have hne : c1g ≠ c := fun h => hnotA (h ▸ hc1g0A)
    have hAc_le2 : (sc.A c).card <= 2 := by
      have hsub : sc.A c ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub c hx⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hsw := sc.hswap y0 hv0P c1g c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hc1g0A (by omega) hnotA
    omega
  have hZ1_av : ∀ c ∈ Z1, sc.ctx.av y1 c <= sc.dR R y1 := fun c hc => by
    have hnotA := (mF hc).2.1
    by_cases h0 : sc.ctx.av y1 c = 0; omega
    have hne : c0g ≠ c := fun h => hnotA (h ▸ hc0g1A)
    have hAc_le2 : (sc.A c).card <= 2 := by
      have hsub : sc.A c ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub c hx⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hsw := sc.hswap y1 hv1P c0g c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hc0g1A (by omega) hnotA
    omega
  have hRle5 := sc.R_card_le5_of_w6 hw6
  have hd0_le5 : sc.dR R y0 <= 5 := (card_le_card (filter_subset _ _)).trans hRle5
  have hZ0_m2 : ∀ c ∈ Z0, 2 <= sc.ctx.m c := fun c hc => by
    have := hZ0_av c hc; have := sc.ctx.av_ge_sub y0 c (mF hc).2.2
    have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]
    rcases hd0 with h12 | h10 <;> omega
  have hZ1_m2 : ∀ c ∈ Z1, 2 <= sc.ctx.m c := fun c hc => by
    have := hZ1_av c hc; have := sc.ctx.av_ge_sub y1 c (mF hc).2.2
    have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hU_le5 : ∀ U : Finset (Fin k), (∀ c ∈ U, 2 <= sc.ctx.m c) -> U.card <= 5 := fun U hUm => by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum hUm
    have h2 : k - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = k - U.card := by rw [card_compl, Fintype.card_fin]
      calc k - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
  have hZ1_card : Z1.card = 1 := by
    have hin1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
    let Av := univ.filter fun c : Fin k => y1 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y1 ∪ Z1) = univ := by
      ext c; simp only [Av, C2.inS, Z1, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y1 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y1 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y1 ∪ Z1) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y1) Z1 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin,
      sc.hAdeg y1 hv1P, hneed1, hin1] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hdj_RA1_Z1 : Disjoint RA1 Z1 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
  have hd1_le4 : sc.dR R y1 <= 4 := by
    have hle := hU_le5 (RA1 ∪ Z1) (fun c hc => by
      rcases mem_union.mp hc with h | h
      · have := hw6 c (mF h).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
      · exact hZ1_m2 c h)
    rw [card_union_of_disjoint hdj_RA1_Z1, hZ1_card] at hle; change RA1.card <= 4; omega
  rcases hd0 with h12 | h10
  · -- Case (12, 10)
    have hnotS0 : ∀ c : Fin k, y0 ∉ sc.ctx.S c := fun c hS => by
      have : 1 <= (sc.ctx.inS y0).card := card_pos.mpr ⟨c, mFr ⟨mem_univ c, hS⟩⟩
      have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
    have hZ0_card : Z0.card = 1 := by
      have hAv : (univ.filter fun c : Fin k => y0 ∈ sc.A c).card = k - 1 := by
        rw [sc.hAdeg y0 hv0P, hneed0, h12]; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
      have hZ0eq : Z0 = univ.filter fun c : Fin k => y0 ∉ sc.A c := by
        ext c; simp only [Z0, mem_filter, mem_univ, true_and]; exact ⟨fun h => h.1, fun h => ⟨h, hnotS0 c⟩⟩
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (p := fun c => y0 ∈ sc.A c)
      rw [card_univ, Fintype.card_fin, hAv, ← hZ0eq] at hsp; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    obtain ⟨cz0, hcz0_eq⟩ := card_eq_one.mp hZ0_card
    have hcz0_mem : cz0 ∈ Z0 := hcz0_eq ▸ mem_singleton_self cz0
    have hcz0_notRA0 : cz0 ∉ RA0 := fun h => (mF hcz0_mem).2.1 (mF h).2
    have hdj_RA0_Z0 : Disjoint RA0 Z0 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
    have hd0_le4 : sc.dR R y0 <= 4 := by
      have hle := hU_le5 (RA0 ∪ Z0) (fun c hc => by
        rcases mem_union.mp hc with h | h
        · have := hw6 c (mF h).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
        · exact hZ0_m2 c h)
      rw [card_union_of_disjoint hdj_RA0_Z0, hZ0_card] at hle; change RA0.card <= 4; omega
    have hin1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
    obtain ⟨c01, hc01_eq⟩ := card_eq_one.mp hin1
    have hc01_S : y1 ∈ sc.ctx.S c01 := by
      have hm : c01 ∈ sc.ctx.inS y1 := by rw [hc01_eq]; exact mem_singleton_self c01
      exact (mF hm).2
    obtain ⟨cz1, hcz1_eq⟩ := card_eq_one.mp hZ1_card
    have hcz1_mem : cz1 ∈ Z1 := hcz1_eq ▸ mem_singleton_self cz1
    have h3m3_false : ∀ S3 : Finset (Fin k), S3.card = 3 -> (∀ c ∈ S3, 3 <= sc.ctx.m c) -> False := fun S3 hS3c hS3m => by
      have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
        calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
      have h2 : k - 3 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
        have hcc : S3ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hS3c]
        calc k - 3 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
    have hno_d0_4 : sc.dR R y0 = 4 -> False := fun hd04 => by
      let U5 := insert cz0 RA0
      have hU5c : U5.card = 5 := by rw [card_insert_of_notMem hcz0_notRA0]; change RA0.card = 4 at hd04; omega
      have hU5_m2 : ∀ c ∈ U5, 2 <= sc.ctx.m c := fun c hc => by
        rcases mI hc with heq | h'
        · exact heq ▸ hZ0_m2 cz0 hcz0_mem
        · have := hw6 c (mF h').1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
      have hall_m_le2 : ∀ c : Fin k, sc.ctx.m c <= 2 := fun c => by
        by_contra hgt2; have hm3 : 3 <= sc.ctx.m c := by omega
        by_cases hcU : c ∈ U5
        · have h1 : 11 <= ∑ c' ∈ U5, sc.ctx.m c' := by
            rw [← insert_erase hcU, sum_insert (notMem_erase _ _)]
            have hrest : 8 <= ∑ c' ∈ U5.erase c, sc.ctx.m c' := by
              calc 8 = ∑ _c' ∈ U5.erase c, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcU, hU5c]
                _ <= ∑ c' ∈ U5.erase c, sc.ctx.m c' := sum_le_sum fun c' hc' => hU5_m2 c' (mem_of_mem_erase hc')
            omega
          have h2 : k - 5 <= ∑ c' ∈ U5ᶜ, sc.ctx.m c' := by
            have hcc : U5ᶜ.card = k - 5 := by rw [card_compl, Fintype.card_fin, hU5c]
            calc k - 5 = ∑ _c' ∈ U5ᶜ, 1 := by rw [← hcc]; simp
              _ <= ∑ c' ∈ U5ᶜ, sc.ctx.m c' := sum_le_sum fun c' _ => sc.ctx.m_ge1 c'
          have hadd := sum_add_sum_compl U5 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
        · have hle := hU_le5 (insert c U5) (fun c' hc' => by
            rcases mI hc' with rfl | h'; omega; exact hU5_m2 c' h')
          rw [card_insert_of_notMem hcU, hU5c] at hle; omega
      have ha2_U5 : ∀ c ∈ U5, sc.ctx.a c = 2 := fun c hc => by
        have hm2 := hall_m_le2 c; have hweq := sc.ctx.hw_eq c; have hale2 := sc.ctx.ha_le2 c
        rcases mI hc with heq | h'
        · rw [heq] at hm2 hweq hale2 ⊢; have := hZ0_av cz0 hcz0_mem; have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); dsimp only [C2.m] at hm2; omega
        · have hcR := (mF h').1; have hc0A := (mF h').2
          by_cases hav0le : sc.ctx.av y0 c <= 4
          · have := sc.ctx.av_ge_sub y0 c (hnotS0 c); dsimp only [C2.m] at hm2; omega
          · -- av v0 c >= 5 = dR R v0 + 1 => v1 ∈ A c and av v1 c <= d1 - 1 <= 3!
            have hc1A : y1 ∈ sc.A c := by
              by_contra hnot1; apply hstuck c hcR; intro b hb1 hble
              have hAeq : sc.A c = {y0} := by
                ext x; simp only [mem_singleton]; constructor
                · intro hx; rcases mI (hAc_sub2 c hcR hx) with rfl | h''; rfl
                  rw [mS h''] at hx; exact absurd hx hnot1
                · rintro rfl; exact hc0A
              rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
              rw [hAeq]; have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
              rw [hemp, card_empty]; omega
            have hav1le : sc.ctx.av y1 c <= sc.dR R y1 - 1 := by
              have := (hstuck_pair c hcR hc0A hc1A).2.2 (by omega); omega
            by_cases hm01 : sc.ctx.m c01 = 1
            · have hb01 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc01_S
              have hw01 : sc.ctx.w c01 = 3 := by have := sc.ctx.hw_eq c01; dsimp only [C2.m] at hm01; omega
              have hbon := sc.ctx.av_ge_bonus_single y1 c c01 (sc.not_mem_S_of_mem_A hc1A) hc01_S hm01
              dsimp only [C2.m] at hm2; split_ifs at hbon <;> omega
            · -- m c01 >= 2 => d1 <= 3 (since RA1 ∪ Z1 ∪ {c01} has d1 + 2 colors of m >= 2!)
              have hc01_m2 : 2 <= sc.ctx.m c01 := by have := sc.ctx.m_ge1 c01; omega
              have hc01_not : c01 ∉ RA1 ∪ Z1 := fun h => by
                rcases mem_union.mp h with h1 | h2
                · exact sc.not_mem_S_of_mem_A (mF h1).2 hc01_S
                · exact (mF h2).2.2 hc01_S
              have hd1_le3 : sc.dR R y1 <= 3 := by
                have hle := hU_le5 (insert c01 (RA1 ∪ Z1)) (fun c' hc' => by
                  rcases mI hc' with rfl | h1; exact hc01_m2
                  rcases mem_union.mp h1 with h2 | h3
                  · have := hw6 c' (mF h2).1; have := sc.ctx.hw_eq c'; have := sc.ctx.ha_le2 c'; dsimp only [C2.m]; omega
                  · exact hZ1_m2 c' h3)
                rw [card_insert_of_notMem hc01_not, card_union_of_disjoint hdj_RA1_Z1, hZ1_card] at hle
                change RA1.card <= 3; omega
              have := sc.ctx.av_ge_sub y1 c (sc.not_mem_S_of_mem_A hc1A)
              dsimp only [C2.m] at hm2; omega
      have hsuma : 10 <= ∑ c ∈ U5, sc.ctx.a c := by
        calc 10 = ∑ _c ∈ U5, 2 := by rw [sum_const, smul_eq_mul, hU5c]
          _ <= ∑ c ∈ U5, sc.ctx.a c := sum_le_sum fun c hc => (ha2_U5 c hc).ge
      have hle := sum_le_univ_sum_of_nonneg (f := sc.ctx.a) (s := U5) (fun _ => Nat.zero_le _)
      have htot := sc.ctx.hsum_a; omega
    have hd0_le3 : sc.dR R y0 <= 3 := by by_contra h; exact hno_d0_4 (by omega)
    have hm_c1g : 3 <= sc.ctx.m c1g := by
      have := sc.ctx.av_ge_sub y0 c1g (hnotS0 c1g); have := sc.ctx.hw_eq c1g; have := sc.ctx.ha_le2 c1g
      dsimp only [C2.m]; omega
    have hm_cz0 : 3 <= sc.ctx.m cz0 := by
      have := hZ0_av cz0 hcz0_mem; have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0)
      have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0; dsimp only [C2.m]; omega
    have hne_c1g_cz0 : c1g ≠ cz0 := fun h => (mF hcz0_mem).2.1 (h ▸ hc1g0A)
    have hother_m2_le1 : ∀ j2 c₃ : Fin k, j2 ≠ c₃ -> j2 ∉ ({c1g, cz0} : Finset (Fin k)) ->
        c₃ ∉ ({c1g, cz0} : Finset (Fin k)) -> 2 <= sc.ctx.m j2 -> 2 <= sc.ctx.m c₃ -> False := fun j2 c₃ h23 hn2 hn3 hm2 hm3 => by
      let S4 : Finset (Fin k) := insert j2 (insert c₃ {c1g, cz0})
      have hc3_ni : c₃ ∉ ({c1g, cz0} : Finset (Fin k)) := hn3
      have hc2_ni : j2 ∉ insert c₃ ({c1g, cz0} : Finset (Fin k)) := fun h => by
        rcases mI h with rfl | h'; exact h23 rfl; exact hn2 h'
      have hS4c : S4.card = 4 := by
        rw [card_insert_of_notMem hc2_ni, card_insert_of_notMem hc3_ni, card_pair hne_c1g_cz0]
      have h1 : 10 <= ∑ c ∈ S4, sc.ctx.m c := by
        rw [sum_insert hc2_ni, sum_insert hc3_ni, sum_pair hne_c1g_cz0]; omega
      have h2 : k - 4 <= ∑ c ∈ S4ᶜ, sc.ctx.m c := by
        have hcc : S4ᶜ.card = k - 4 := by rw [card_compl, Fintype.card_fin, hS4c]
        calc k - 4 = ∑ _c ∈ S4ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S4ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S4 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
    let M2 := univ.filter fun c : Fin k => 2 <= sc.ctx.m c
    have hc1g_M2 : c1g ∈ M2 := mFr ⟨mem_univ _, by omega⟩
    have hcz0_M2 : cz0 ∈ M2 := mFr ⟨mem_univ _, by omega⟩
    have hR_sub_M2 : R ⊆ M2 := fun c hc => mFr ⟨mem_univ _, by
      have := hw6 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega⟩
    have hcz1_M2 : cz1 ∈ M2 := mFr ⟨mem_univ _, hZ1_m2 cz1 hcz1_mem⟩
    have hM2_sdiff_le1 : (M2 \ {c1g, cz0}).card <= 1 := by
      by_contra hgt1
      obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 <= (M2 \ {c1g, cz0}).card)
      obtain ⟨j2, c₃, h23, hs2eq⟩ := card_eq_two.mp hs2c
      have hc2 := mem_sdiff.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
      have hc3 := mem_sdiff.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      exact hother_m2_le1 j2 c₃ h23 hc2.2 hc3.2 (mF hc2.1).2 (mF hc3.1).2
    have hpair_sub_M2 : ({c1g, cz0} : Finset (Fin k)) ⊆ M2 := fun x hx => by
      rcases mI hx with rfl | h'; exact hc1g_M2; rw [mS h']; exact hcz0_M2
    by_cases hM2_eq2 : (M2 \ {c1g, cz0}).card = 0
    · -- M2 = {c1g, cz0}
      have hM2_eq : M2 = {c1g, cz0} := by
        have hsd : M2 \ {c1g, cz0} = ∅ := card_eq_zero.mp hM2_eq2
        ext c; constructor
        · intro hc; by_contra hni; exact notMem_empty c (hsd ▸ mem_sdiff.mpr ⟨hc, hni⟩)
        · exact fun hc => hpair_sub_M2 hc
      have hRA0_sub : RA0 ⊆ {c1g} := fun c hc => by
        have hcM : c ∈ ({c1g, cz0} : Finset (Fin k)) := hM2_eq ▸ hR_sub_M2 (mF hc).1
        rcases mI hcM with rfl | h'; exact mem_singleton_self _
        rw [mS h'] at hc; exact absurd (mF hc).2 (mF hcz0_mem).2.1
      have hd0_eq1 : sc.dR R y0 = 1 := by
        have := (card_le_card hRA0_sub).trans (by rw [card_singleton]); change 1 <= RA0.card at hdeg0_pos; change RA0.card = 1; omega
      have hcz1_eq_cz0 : cz1 = cz0 := by
        have hmem : cz1 ∈ ({c1g, cz0} : Finset (Fin k)) := hM2_eq ▸ hcz1_M2
        rcases mI hmem with h1 | h2
        · exfalso; exact (mF hcz1_mem).2.1 (h1 ▸ hc1g1A)
        · exact mS h2
      have hcz0_notR : cz0 ∉ R := fun hczR => by
        obtain ⟨u, hu⟩ := hAc_ne_empty cz0 hczR
        rcases mI (hAc_sub2 cz0 hczR hu) with rfl | h'
        · exact (mF hcz0_mem).2.1 hu
        · rw [mS h'] at hu; exact (mF hcz1_mem).2.1 (hcz1_eq_cz0.symm ▸ hu)
      have hR_eq : R = {c1g} := by
        ext c; simp only [mem_singleton]; constructor
        · intro hcR; rcases mI (hM2_eq ▸ hR_sub_M2 hcR) with rfl | h'; rfl
          rw [mS h'] at hcR; exact absurd hcR hcz0_notR
        · rintro rfl; exact hc1gR
      have hd1_eq1 : sc.dR R y1 = 1 := by
        have : RA1.card <= R.card := card_le_card (filter_subset _ _)
        rw [hR_eq, card_singleton] at this; change 1 <= RA1.card at hdeg1_pos; change RA1.card = 1; omega
      have hc0g_eq : c0g = c1g := mS (hR_eq ▸ hc0gR)
      have hc01_notM2 : c01 ∉ M2 := fun hM => by
        rcases mI (hM2_eq ▸ hM) with rfl | h'
        · exact sc.not_mem_S_of_mem_A hc1g1A hc01_S
        · rw [mS h'] at hc01_S; exact (mF hcz1_mem).2.2 (hcz1_eq_cz0.symm ▸ hc01_S)
      have hm01 : sc.ctx.m c01 = 1 := by
        have := sc.ctx.m_ge1 c01; by_contra hne; exact hc01_notM2 (mFr ⟨mem_univ _, by omega⟩)
      have hb01 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc01_S
      have hw01 : sc.ctx.w c01 = 3 := by have := sc.ctx.hw_eq c01; dsimp only [C2.m] at hm01; omega
      have hm_c1g4 : 4 <= sc.ctx.m c1g := by
        have hbon := sc.ctx.av_ge_bonus_single y1 c1g c01 (sc.not_mem_S_of_mem_A hc1g1A) hc01_S hm01
        have hav1 : sc.ctx.av y1 c1g <= 1 := by rw [← hc0g_eq]; omega
        have := sc.ctx.hw_eq c1g; have := sc.ctx.ha_le2 c1g; dsimp only [C2.m]
        split_ifs at hbon <;> omega
      have hm_cz04 : 4 <= sc.ctx.m cz0 := by
        have hbon := sc.ctx.av_ge_bonus_single y1 cz0 c01 (hcz1_eq_cz0 ▸ (mF hcz1_mem).2.2) hc01_S hm01
        have hav1 : sc.ctx.av y1 cz0 <= 1 := by have := hZ1_av cz1 hcz1_mem; rw [hcz1_eq_cz0] at this; omega
        have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0; dsimp only [C2.m]
        split_ifs at hbon <;> omega
      have h1 : 8 <= ∑ c ∈ M2, sc.ctx.m c := by rw [hM2_eq, sum_pair hne_c1g_cz0]; omega
      have h2 : k - 2 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
        have hcc : M2ᶜ.card = k - 2 := by rw [card_compl, Fintype.card_fin, hM2_eq, card_pair hne_c1g_cz0]
        calc k - 2 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
    · -- (M2 \ {c1g, cz0}).card = 1 => M2 = {c1g, cz0, c2} with m c1g = 3, m cz0 = 3, m c2 = 2
      have hsd1 : (M2 \ {c1g, cz0}).card = 1 := by omega
      obtain ⟨j2, hc2_eq⟩ := card_eq_one.mp hsd1
      have hc2_sd : j2 ∈ M2 \ {c1g, cz0} := hc2_eq ▸ mem_singleton_self j2
      have hc2_M2 : j2 ∈ M2 := (mem_sdiff.mp hc2_sd).1
      have hc2_ni : j2 ∉ ({c1g, cz0} : Finset (Fin k)) := (mem_sdiff.mp hc2_sd).2
      have hM2_eq : M2 = insert j2 {c1g, cz0} := by
        ext c; simp only [mem_insert, mem_singleton]; constructor
        · intro hcM
          by_cases h : c ∈ ({c1g, cz0} : Finset (Fin k))
          · rcases mI h with rfl | h'; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (mS h'))
          · exact Or.inl (mS (hc2_eq ▸ mem_sdiff.mpr ⟨hcM, h⟩))
        · rintro (rfl | rfl | rfl); exact hc2_M2; exact hc1g_M2; exact hcz0_M2
      have hM2c : M2.card = 3 := by rw [hM2_eq, card_insert_of_notMem hc2_ni, card_pair hne_c1g_cz0]
      have hm_c2_ge2 : 2 <= sc.ctx.m j2 := (mF hc2_M2).2
      have hm_exact : sc.ctx.m c1g = 3 /\ sc.ctx.m cz0 = 3 /\ sc.ctx.m j2 = 2 := by
        have h1 : sc.ctx.m j2 + sc.ctx.m c1g + sc.ctx.m cz0 = ∑ c ∈ M2, sc.ctx.m c := by
          rw [hM2_eq, sum_insert hc2_ni, sum_pair hne_c1g_cz0]; omega
        have h2 : k - 3 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
          have hcc : M2ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hM2c]
          calc k - 3 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
            _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
        have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm hm_c1g hm_cz0 hm_c2_ge2; omega
      have hRA0_sub : RA0 ⊆ {c1g, j2} := fun c hc => by
        have hcM := hR_sub_M2 (mF hc).1; rw [hM2_eq] at hcM
        rcases mI hcM with rfl | h'; exact mem_insert_of_mem (mem_singleton_self _)
        rcases mI h' with rfl | h''; exact mem_insert_self _ _
        rw [mS h''] at hc; exact absurd (mF hc).2 (mF hcz0_mem).2.1
      have hd0_le2 : sc.dR R y0 <= 2 := (card_le_card hRA0_sub).trans (card_le_two)
      have hd0_ne1 : sc.dR R y0 ≠ 1 := fun hd01 => by
        have hp := sc.ctx.av_add_av_ge y0 hne_c1g_cz0 (hnotS0 c1g) (hnotS0 cz0)
        have := hZ0_av cz0 hcz0_mem; rw [h12, hm_exact.1, hm_exact.2.1] at hp; omega
      have hd0_eq2 : sc.dR R y0 = 2 := by omega
      have hc2_RA0 : j2 ∈ RA0 := by
        by_contra hni
        have hsub : RA0 ⊆ {c1g} := fun c hc => by
          rcases mI (hRA0_sub hc) with rfl | h'; exact mem_singleton_self _
          rw [mS h'] at hc; exact absurd hc hni
        have := (card_le_card hsub).trans (by rw [card_singleton]); change RA0.card = 2 at hd0_eq2; omega
      have hc2R : j2 ∈ R := (mF hc2_RA0).1
      have hc2_0A : y0 ∈ sc.A j2 := (mF hc2_RA0).2
      have hw_c2_le8 : sc.ctx.w j2 <= 8 := by
        have := sc.ctx.hw_eq j2; have := sc.ctx.ha_le2 j2; have := hm_exact.2.2; dsimp only [C2.m] at this; omega
      have hav0_c2 : 4 <= sc.ctx.av y0 j2 := by have := sc.ctx.av_ge_sub y0 j2 (hnotS0 j2); omega
      have hc2_1A : y1 ∈ sc.A j2 := by
        by_contra hnot1; apply hstuck j2 hc2R; intro b hb1 hble
        have hAeq : sc.A j2 = {y0} := by
          ext x; simp only [mem_singleton]; constructor
          · intro hx; rcases mI (hAc_sub2 j2 hc2R hx) with rfl | h'; rfl
            rw [mS h'] at hx; exact absurd hx hnot1
          · rintro rfl; exact hc2_0A
        rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
        rw [hAeq]; have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v j2 + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
        rw [hemp, card_empty]; omega
      have hRA1_sub : RA1 ⊆ M2.erase cz1 := fun c hc =>
        mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ (mF hc).2), hR_sub_M2 (mF hc).1⟩
      have hd1_le2 : sc.dR R y1 <= 2 := (card_le_card hRA1_sub).trans (by rw [card_erase_of_mem hcz1_M2, hM2c])
      have hav1_c2 : sc.ctx.av y1 j2 <= 1 := by
        have := (hstuck_pair j2 hc2R hc2_0A hc2_1A).2.2 (by omega); omega
      have := sc.ctx.av_ge_sub y1 j2 (sc.not_mem_S_of_mem_A hc2_1A); omega
  · -- Case (10, 10)
    have hin0 : (sc.ctx.inS y0).card = 1 := by have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
    obtain ⟨c00, hc00_eq⟩ := card_eq_one.mp hin0
    have hc00_S : y0 ∈ sc.ctx.S c00 := by
      have hm : c00 ∈ sc.ctx.inS y0 := by rw [hc00_eq]; exact mem_singleton_self c00
      exact (mF hm).2
    have hZ0_card : Z0.card = 2 := by
      let Av := univ.filter fun c : Fin k => y0 ∈ sc.A c
      have hu : Av ∪ (sc.ctx.inS y0 ∪ Z0) = univ := by
        ext c; simp only [Av, C2.inS, Z0, mem_union, mem_filter, mem_univ, true_and]
        by_cases hA : y0 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
        by_cases hS : y0 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
        exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
      have hd1' : Disjoint Av (sc.ctx.inS y0 ∪ Z0) := disjoint_left.mpr fun c h1 h2 => by
        have hA := (mF h1).2
        rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
      have hd2' : Disjoint (sc.ctx.inS y0) Z0 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin,
        sc.hAdeg y0 hv0P, hneed0, h10, hin0] at hc
      rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    have hdj_RA0_Z0 : Disjoint RA0 Z0 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
    have hd0_le3 : sc.dR R y0 <= 3 := by
      have hle := hU_le5 (RA0 ∪ Z0) (fun c hc => by
        rcases mem_union.mp hc with h | h
        · have := hw6 c (mF h).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
        · exact hZ0_m2 c h)
      rw [card_union_of_disjoint hdj_RA0_Z0, hZ0_card] at hle; change RA0.card <= 3; omega
    have hc1g_notZ0 : c1g ∉ Z0 := fun h => (mF h).2.1 hc1g0A
    by_cases hm00 : sc.ctx.m c00 = 1
    · -- m c00 = 1 => w c00 = 3 => bonus gives m >= 3 for c1g and both elements of Z0 => sum m >= 9 + (k-3) > 5 + k!
      have hb00 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y0; omega) hc00_S
      have hw00 : sc.ctx.w c00 = 3 := by have := sc.ctx.hw_eq c00; dsimp only [C2.m] at hm00; omega
      let S3 := insert c1g Z0
      have hS3c : S3.card = 3 := by rw [card_insert_of_notMem hc1g_notZ0, hZ0_card]
      have hS3m : ∀ c ∈ S3, 3 <= sc.ctx.m c := fun c hc => by
        have hnotS : y0 ∉ sc.ctx.S c := by
          rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g0A; exact (mF h').2.2
        have hav_le3 : sc.ctx.av y0 c <= 3 := by
          rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
        have hbon := sc.ctx.av_ge_bonus_single y0 c c00 hnotS hc00_S hm00
        have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]
        split_ifs at hbon <;> omega
      have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
        calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
      have h2 : k - 3 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
        have hcc : S3ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hS3c]
        calc k - 3 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
    · -- m c00 >= 2 => RA0 ∪ Z0 ∪ {c00} has d0 + 3 colors of m >= 2 => d0 <= 2!
      have hm00_ge2 : 2 <= sc.ctx.m c00 := by have := sc.ctx.m_ge1 c00; omega
      have hc00_not : c00 ∉ RA0 ∪ Z0 := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact sc.not_mem_S_of_mem_A (mF h1).2 hc00_S
        · exact (mF h2).2.2 hc00_S
      let U := insert c00 (RA0 ∪ Z0)
      have hUm2 : ∀ c ∈ U, 2 <= sc.ctx.m c := fun c hc => by
        rcases mI hc with rfl | h1; exact hm00_ge2
        rcases mem_union.mp h1 with h2 | h3
        · have := hw6 c (mF h2).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
        · exact hZ0_m2 c h3
      have hUc : U.card = sc.dR R y0 + 3 := by
        rw [card_insert_of_notMem hc00_not, card_union_of_disjoint hdj_RA0_Z0, hZ0_card]
      have hd0_le2 : sc.dR R y0 <= 2 := by have := hU_le5 U hUm2; omega
      let S3 := insert c1g Z0
      have hS3c : S3.card = 3 := by rw [card_insert_of_notMem hc1g_notZ0, hZ0_card]
      by_cases hd01 : sc.dR R y0 = 1
      · -- d0 = 1 => all 3 in S3 have w >= 9 (m >= 3) => sum m >= 9 + (k-3) > 5 + k!
        have hS3m : ∀ c ∈ S3, 3 <= sc.ctx.m c := fun c hc => by
          have hnotS : y0 ∉ sc.ctx.S c := by
            rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g0A; exact (mF h').2.2
          have hav_le1 : sc.ctx.av y0 c <= 1 := by
            rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
          have := sc.ctx.av_ge_sub y0 c hnotS; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
          dsimp only [C2.m]; omega
        have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
          calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
            _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
        have h2 : k - 3 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
          have hcc : S3ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hS3c]
          calc k - 3 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
            _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
        have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
      · -- d0 = 2 => U has 5 colors of m >= 2 => all colors have m <= 2, so all 3 in S3 have w = 8 (a = 2) => sum a >= 6 > 5!
        have hd02 : sc.dR R y0 = 2 := by omega
        have hU5 : U.card = 5 := by omega
        have hall_m_le2 : ∀ c : Fin k, sc.ctx.m c <= 2 := fun c => by
          by_contra hgt2; have hm3 : 3 <= sc.ctx.m c := by omega
          by_cases hcU : c ∈ U
          · have h1 : 11 <= ∑ c' ∈ U, sc.ctx.m c' := by
              rw [← insert_erase hcU, sum_insert (notMem_erase _ _)]
              have hrest : 8 <= ∑ c' ∈ U.erase c, sc.ctx.m c' := by
                calc 8 = ∑ _c' ∈ U.erase c, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcU, hU5]
                  _ <= ∑ c' ∈ U.erase c, sc.ctx.m c' := sum_le_sum fun c' hc' => hUm2 c' (mem_of_mem_erase hc')
              omega
            have h2 : k - 5 <= ∑ c' ∈ Uᶜ, sc.ctx.m c' := by
              have hcc : Uᶜ.card = k - 5 := by rw [card_compl, Fintype.card_fin, hU5]
              calc k - 5 = ∑ _c' ∈ Uᶜ, 1 := by rw [← hcc]; simp
                _ <= ∑ c' ∈ Uᶜ, sc.ctx.m c' := sum_le_sum fun c' _ => sc.ctx.m_ge1 c'
            have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
          · have hle := hU_le5 (insert c U) (fun c' hc' => by rcases mI hc' with rfl | h'; omega; exact hUm2 c' h')
            rw [card_insert_of_notMem hcU, hU5] at hle; omega
        have hS3a : ∀ c ∈ S3, sc.ctx.a c = 2 := fun c hc => by
          have hnotS : y0 ∉ sc.ctx.S c := by
            rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g0A; exact (mF h').2.2
          have hav_le2 : sc.ctx.av y0 c <= 2 := by
            rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
          have := sc.ctx.av_ge_sub y0 c hnotS; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
          have hm2 := hall_m_le2 c; dsimp only [C2.m] at hm2; omega
        have hsuma : 6 <= ∑ c ∈ S3, sc.ctx.a c := by
          calc 6 = ∑ _c ∈ S3, 2 := by rw [sum_const, smul_eq_mul, hS3c]
            _ <= ∑ c ∈ S3, sc.ctx.a c := sum_le_sum fun c hc => (hS3a c hc).ge
        have hle := sum_le_univ_sum_of_nonneg (f := sc.ctx.a) (s := S3) (fun _ => Nat.zero_le _)
        have htot := sc.ctx.hsum_a; omega
end SK

namespace SK
lemma dR1_le4_k8 (sc : SK 8) {y1 : Fin 13} (hv1P : y1 ∈ sc.ctx.P)
    (hd1 : sc.ctx.d2 y1 = 10) (hneed1 : sc.need y1 = 6) (hfix : sc.fm = ∅)
    {R : Finset (Fin 8)} (hstuck : ∀ c ∈ R, ¬ sc.CL R c)
    (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) : sc.dR R y1 <= 4 := by
  by_contra hgt4
  have hRle5 := sc.R_card_le5_of_w6 hw6
  have hdeg5 : sc.dR R y1 = 5 := by
    have : sc.dR R y1 <= R.card := card_le_card (filter_subset _ _); omega
  have hR5 : R.card = 5 := by
    have : sc.dR R y1 <= R.card := card_le_card (filter_subset _ _); omega
  have hRv1 : ∀ c ∈ R, y1 ∈ sc.A c := fun c hcR => by
    have heq : R.filter (fun c' => y1 ∈ sc.A c') = R :=
      eq_of_subset_of_card_le (filter_subset _ _) (by dsimp only [dR] at hdeg5; omega)
    have hmem : c ∈ R.filter fun c' => y1 ∈ sc.A c' := by rw [heq]; exact hcR
    exact (mF hmem).2
  have hRc_card : Rᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hR5]
  have hm_eq : (∀ c ∈ R, sc.ctx.m c = 2) /\ (∀ c ∈ Rᶜ, sc.ctx.m c = 1) := by
    have hR2 : ∀ c ∈ R, 2 <= sc.ctx.m c := fun c hc => by
      have := hw6 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
    have h1 : 10 <= ∑ c ∈ R, sc.ctx.m c := by
      calc 10 = ∑ _c ∈ R, 2 := by rw [sum_const, smul_eq_mul, hR5]
        _ <= ∑ c ∈ R, sc.ctx.m c := sum_le_sum hR2
    have h2 : 3 <= ∑ c ∈ Rᶜ, sc.ctx.m c := by
      calc 3 = ∑ _c ∈ Rᶜ, 1 := by rw [sum_const, smul_eq_mul, hRc_card]
        _ <= ∑ c ∈ Rᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl R sc.ctx.m; have hsm := sc.ctx.sum_m_eq
    have h1e : ∑ c ∈ R, sc.ctx.m c = 10 := by omega
    have h2e : ∑ c ∈ Rᶜ, sc.ctx.m c = 3 := by omega
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · by_contra hne; have hge3 : 3 <= sc.ctx.m c := by have := hR2 c hc; omega
      have hrest : 2 * (R.erase c).card <= ∑ c' ∈ R.erase c, sc.ctx.m c' := by
        calc 2 * (R.erase c).card = ∑ _c' ∈ R.erase c, 2 := by simp [mul_comm]
          _ <= ∑ c' ∈ R.erase c, sc.ctx.m c' := sum_le_sum fun c' hc' => hR2 c' (mem_of_mem_erase hc')
      rw [card_erase_of_mem hc, hR5] at hrest
      have hsp := sum_erase_add R sc.ctx.m hc; omega
    · by_contra hne; have hge2 : 2 <= sc.ctx.m c := by have := sc.ctx.m_ge1 c; omega
      have hrest : (Rᶜ.erase c).card <= ∑ c' ∈ Rᶜ.erase c, sc.ctx.m c' := by
        calc (Rᶜ.erase c).card = ∑ _c' ∈ Rᶜ.erase c, 1 := by simp
          _ <= ∑ c' ∈ Rᶜ.erase c, sc.ctx.m c' := sum_le_sum fun c' _ => sc.ctx.m_ge1 c'
      rw [card_erase_of_mem hc, hRc_card] at hrest
      have hsp := sum_erase_add Rᶜ sc.ctx.m hc; omega
  have hinS1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hinS1
  have hc0S : y1 ∈ sc.ctx.S c0 := by
    have hm : c0 ∈ sc.ctx.inS y1 := by rw [hc0eq]; exact mem_singleton_self c0
    exact (mF hm).2
  have hc0_notR : c0 ∉ R := fun h => sc.not_mem_S_of_mem_A (hRv1 c0 h) hc0S
  let Z1 := univ.filter fun c : Fin 8 => y1 ∉ sc.A c /\ y1 ∉ sc.ctx.S c
  have hZ1c : Z1.card = 1 := by
    let Av := univ.filter fun c : Fin 8 => y1 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y1 ∪ Z1) = univ := by
      ext c; simp only [Av, C2.inS, Z1, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y1 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y1 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y1 ∪ Z1) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y1) Z1 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin,
      sc.hAdeg y1 hv1P, hneed1, hinS1] at hc; omega
  obtain ⟨cz, hcz_eq⟩ := card_eq_one.mp hZ1c
  have hcz_mem : cz ∈ Z1 := hcz_eq ▸ mem_singleton_self cz
  have hcz_notA := (mF hcz_mem).2.1
  have hcz_notS := (mF hcz_mem).2.2
  have hcz_notR : cz ∉ R := fun h => hcz_notA (hRv1 cz h)
  have hw_cz : sc.ctx.w cz <= 4 := by
    have hm1 := hm_eq.2 cz (mem_compl.mpr hcz_notR)
    have := sc.ctx.hw_eq cz; dsimp only [C2.m] at hm1; omega
  have hav_cz : 6 <= sc.ctx.av y1 cz := by have := sc.ctx.av_ge_sub y1 cz hcz_notS; omega
  have hAcz_le2 : (sc.A cz).card <= 2 := by
    have hsub : sc.A cz ⊆ sc.ctx.P.erase y1 := fun u hu => mem_erase.mpr ⟨fun h => hcz_notA (h ▸ hu), sc.hAsub cz hu⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
  have hR_w6 : ∀ c ∈ R, sc.ctx.w c = 6 := fun c hcR => by
    have hne : c ≠ cz := fun h => hcz_notR (h ▸ hcR)
    have hsw := sc.hswap y1 hv1P c cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      (hRv1 c hcR) (by omega) hcz_notA
    by_cases hAc1 : (sc.A c).card = 1
    · exfalso; apply hstuck c hcR; intro b hb1 hble
      have hb_eq : b = 1 := (by omega); subst hb_eq
      have hfilt : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hvA
        have hv1 : v = y1 := by
          obtain ⟨u, hu⟩ := card_eq_one.mp hAc1
          have h1 : v = u := mS (hu ▸ hvA)
          have h2 : y1 = u := mS (hu ▸ hRv1 c hcR)
          exact h1.trans h2.symm
        subst hv1; omega
      rw [hfilt, card_empty]; omega
    · have hAc_ge2 : 2 <= (sc.A c).card := by have := card_pos.mpr ⟨y1, hRv1 c hcR⟩; omega
      have hav6 : 6 <= sc.ctx.av y1 c := by omega
      have := sc.ctx.av_le_12_sub y1 c (sc.not_mem_S_of_mem_A (hRv1 c hcR))
      have := hw6 c hcR; omega
  have hw_c0 : sc.ctx.w c0 = 3 := by
    have hm1 := hm_eq.2 c0 (mem_compl.mpr hc0_notR)
    have hb1 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc0S
    have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hm1; omega
  have hsum_R : ∑ c ∈ R, sc.ctx.w c = 30 := by
    calc ∑ c ∈ R, sc.ctx.w c = ∑ _c ∈ R, 6 := sum_congr rfl fun c hc => hR_w6 c hc
      _ = 30 := by rw [sum_const, smul_eq_mul, hR5]
  have hsum_Rc : ∑ c ∈ Rᶜ, sc.ctx.w c <= 11 := by
    rw [← insert_erase (mem_compl.mpr hc0_notR), sum_insert (notMem_erase _ _)]
    have hrest : ∑ c ∈ Rᶜ.erase c0, sc.ctx.w c <= 8 := by
      calc ∑ c ∈ Rᶜ.erase c0, sc.ctx.w c <= ∑ _c ∈ Rᶜ.erase c0, 4 := sum_le_sum fun c hc => by
            have hm1 := hm_eq.2 c (mem_of_mem_erase hc)
            have := sc.ctx.hw_eq c; dsimp only [C2.m] at hm1; omega
        _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_compl.mpr hc0_notR), hRc_card]
    omega
  have hadd := sum_add_sum_compl R sc.ctx.w; have hsw := sc.ctx.sum_w_eq; omega
lemma hex_good_v2 {k : ℕ} (sc : SK k) {y2 : Fin 13} (hv2P : y2 ∈ sc.ctx.P)
    (hd2_lo : 14 - k <= sc.ctx.d2 y2) (hd2_hi : sc.ctx.d2 y2 <= 16 - k)
    (hneed2 : sc.need y2 = sc.ctx.d2 y2 - (13 - k)) (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) (hpos : 1 <= sc.dR R y2) :
    ∃ c ∈ R, y2 ∈ sc.A c /\ sc.dR R y2 <= sc.ctx.av y2 c := by
  by_contra hno; push Not at hno
  let RA := R.filter fun c => y2 ∈ sc.A c
  have hRAc : RA.card = sc.dR R y2 := rfl
  have hd_le : sc.dR R y2 <= sc.need y2 := sc.dR_le_need (R := R) hv2P
  have hd_ge2 : 2 <= sc.dR R y2 := by
    by_contra hlt; have hd1 : sc.dR R y2 = 1 := by omega
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < RA.card)
    have hav := sc.hAval c y2 (mF hc).2
    have := hno c (mF hc).1 (mF hc).2; omega
  have hd2_ge : 15 - k <= sc.ctx.d2 y2 := by rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hinS_le : (sc.ctx.inS y2).card <= 10 - sc.ctx.d2 y2 := by
    have := sc.ctx.inS_card y2; have := sc.ctx.deg12 y2; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  let Z := univ.filter fun c : Fin k => y2 ∉ sc.A c /\ y2 ∉ sc.ctx.S c
  have hZc : k - sc.need y2 - (10 - sc.ctx.d2 y2) <= Z.card := by
    let Av := univ.filter fun c : Fin k => y2 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y2 ∪ Z) = univ := by
      ext c; simp only [Av, C2.inS, Z, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y2 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y2 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y2 ∪ Z) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y2) Z := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg y2 hv2P] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hdj : Disjoint Z RA := disjoint_left.mpr fun c hZ hRA => (mF hZ).2.1 (mF hRA).2
  obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < RA.card)
  have hc1R := (mF hc1).1; have hc1A := (mF hc1).2
  have hZ_m2 : ∀ cz ∈ Z, 2 <= sc.ctx.m cz := fun cz hcz => by
    have hnotA := (mF hcz).2.1; have hnotS := (mF hcz).2.2
    have hAcz_le2 : (sc.A cz).card <= 2 := by
      have hsub : sc.A cz ⊆ sc.ctx.P.erase y2 := fun u hu => mem_erase.mpr ⟨fun h => hnotA (h ▸ hu), sc.hAsub cz hu⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hav_cz : sc.ctx.av y2 cz <= sc.dR R y2 := by
      by_cases h0 : sc.ctx.av y2 cz = 0; omega
      have hne : c1 ≠ cz := fun h => hnotA (h ▸ hc1A)
      have hsw := sc.hswap y2 hv2P c1 cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hc1A (by omega) hnotA
      have hAc1 : 1 <= (sc.A c1).card := card_pos.mpr ⟨y2, hc1A⟩
      have := hno c1 hc1R hc1A; omega
    have := sc.ctx.av_ge_sub y2 cz hnotS; have := sc.ctx.hw_eq cz; have := sc.ctx.ha_le2 cz; dsimp only [C2.m]
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hRA_m2 : ∀ c ∈ RA, 2 <= sc.ctx.m c := fun c hc => by
    have := hw6 c (mF hc).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
  let U := Z ∪ RA
  have hUc : U.card = Z.card + sc.dR R y2 := by rw [card_union_of_disjoint hdj, hRAc]
  have hU_le5 : U.card <= 5 := by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum fun c hc => by
          rcases mem_union.mp hc with h | h; exact hZ_m2 c h; exact hRA_m2 c h
    have h2 : k - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = k - U.card := by rw [card_compl, Fintype.card_fin]
      calc k - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
  have hd2_eq2 : sc.dR R y2 = 2 := by rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hU5 : U.card = 5 := by rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  obtain ⟨r₁, r₂, hr12, hRAeq⟩ := card_eq_two.mp (show RA.card = 2 from hd2_eq2)
  have hr1 : r₁ ∈ RA := hRAeq ▸ mem_insert_self _ _
  have hr2 : r₂ ∈ RA := hRAeq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hp := sc.ctx.av_add_av_ge y2 hr12 (sc.not_mem_S_of_mem_A (mF hr1).2) (sc.not_mem_S_of_mem_A (mF hr2).2)
  have hav1 := hno r₁ (mF hr1).1 (mF hr1).2
  have hav2 := hno r₂ (mF hr2).1 (mF hr2).2
  have hm1 := hRA_m2 r₁ hr1; have hm2 := hRA_m2 r₂ hr2
  have hm_sum5 : 5 <= sc.ctx.m r₁ + sc.ctx.m r₂ := by
    by_contra hlt; have h1e : sc.ctx.m r₁ = 2 := by omega
    have h2e : sc.ctx.m r₂ = 2 := by omega
    rw [h1e, h2e] at hp; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have h1 : 11 <= ∑ c ∈ U, sc.ctx.m c := by
    rw [sum_union hdj, hRAeq, sum_pair hr12]
    have hZs : 2 * Z.card <= ∑ c ∈ Z, sc.ctx.m c := by
      calc 2 * Z.card = ∑ _c ∈ Z, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ Z, sc.ctx.m c := sum_le_sum hZ_m2
    omega
  have h2 : k - 5 <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
    have hcc : Uᶜ.card = k - 5 := by rw [card_compl, Fintype.card_fin, hU5]
    calc k - 5 = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
      _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
  have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
lemma kill_v0_d10_of_wit {k : ℕ} (sc : SK k) {y0 : Fin 13} (hv0P : y0 ∈ sc.ctx.P)
    (hd10 : sc.ctx.d2 y0 = 10) (hneed0 : sc.need y0 = k - 3) (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c)
    {cw : Fin k} (hcwR : cw ∈ R) (hcwA : y0 ∈ sc.A cw) (hcw2 : 2 <= (sc.A cw).card)
    (hcwav : sc.ctx.av y0 cw <= sc.dR R y0) : False := by
  have hdeg0_pos : 1 <= sc.dR R y0 := sc.dR_pos_of_mem hcwR hcwA
  let Z0 := univ.filter fun c : Fin k => y0 ∉ sc.A c /\ y0 ∉ sc.ctx.S c
  let RA0 := R.filter fun c => y0 ∈ sc.A c
  have hU_le5 : ∀ U : Finset (Fin k), (∀ c ∈ U, 2 <= sc.ctx.m c) -> U.card <= 5 := fun U hUm => by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum hUm
    have h2 : k - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = k - U.card := by rw [card_compl, Fintype.card_fin]
      calc k - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
  have hRle5 := sc.R_card_le5_of_w6 hw6
  have hd0_le5 : sc.dR R y0 <= 5 := (card_le_card (filter_subset _ _)).trans hRle5
  have hZ0_av : ∀ c ∈ Z0, sc.ctx.av y0 c <= sc.dR R y0 := fun c hc => by
    have hnotA := (mF hc).2.1
    by_cases h0 : sc.ctx.av y0 c = 0; omega
    have hne : cw ≠ c := fun h => hnotA (h ▸ hcwA)
    have hAc_le2 : (sc.A c).card <= 2 := by
      have hsub : sc.A c ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub c hx⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hsw := sc.hswap y0 hv0P cw c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hcwA (by omega) hnotA
    omega
  have hZ0_m2 : ∀ c ∈ Z0, 2 <= sc.ctx.m c := fun c hc => by
    have := hZ0_av c hc; have := sc.ctx.av_ge_sub y0 c (mF hc).2.2
    have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
  have hin0 : (sc.ctx.inS y0).card = 1 := by have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
  obtain ⟨c00, hc00_eq⟩ := card_eq_one.mp hin0
  have hc00_S : y0 ∈ sc.ctx.S c00 := by
    have hm : c00 ∈ sc.ctx.inS y0 := by rw [hc00_eq]; exact mem_singleton_self c00
    exact (mF hm).2
  have hZ0_card : Z0.card = 2 := by
    let Av := univ.filter fun c : Fin k => y0 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y0 ∪ Z0) = univ := by
      ext c; simp only [Av, C2.inS, Z0, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y0 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y0 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y0 ∪ Z0) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y0) Z0 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin,
      sc.hAdeg y0 hv0P, hneed0, hin0] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hdj_RA0_Z0 : Disjoint RA0 Z0 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
  have hd0_le3 : sc.dR R y0 <= 3 := by
    have hle := hU_le5 (RA0 ∪ Z0) (fun c hc => by
      rcases mem_union.mp hc with h | h
      · have := hw6 c (mF h).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
      · exact hZ0_m2 c h)
    rw [card_union_of_disjoint hdj_RA0_Z0, hZ0_card] at hle; change RA0.card <= 3; omega
  have hcw_notZ0 : cw ∉ Z0 := fun h => (mF h).2.1 hcwA
  let S3 := insert cw Z0
  have hS3c : S3.card = 3 := by rw [card_insert_of_notMem hcw_notZ0, hZ0_card]
  by_cases hm00 : sc.ctx.m c00 = 1
  · have hb00 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y0; omega) hc00_S
    have hw00 : sc.ctx.w c00 = 3 := by have := sc.ctx.hw_eq c00; dsimp only [C2.m] at hm00; omega
    have hS3m : ∀ c ∈ S3, 3 <= sc.ctx.m c := fun c hc => by
      have hnotS : y0 ∉ sc.ctx.S c := by
        rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hcwA; exact (mF h').2.2
      have hav_le3 : sc.ctx.av y0 c <= 3 := by
        rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
      have hbon := sc.ctx.av_ge_bonus_single y0 c c00 hnotS hc00_S hm00
      have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]
      split_ifs at hbon <;> omega
    have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
      calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
        _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
    have h2 : k - 3 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
      have hcc : S3ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hS3c]
      calc k - 3 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
  · have hm00_ge2 : 2 <= sc.ctx.m c00 := by have := sc.ctx.m_ge1 c00; omega
    have hc00_not : c00 ∉ RA0 ∪ Z0 := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact sc.not_mem_S_of_mem_A (mF h1).2 hc00_S
      · exact (mF h2).2.2 hc00_S
    let U := insert c00 (RA0 ∪ Z0)
    have hUm2 : ∀ c ∈ U, 2 <= sc.ctx.m c := fun c hc => by
      rcases mI hc with rfl | h1; exact hm00_ge2
      rcases mem_union.mp h1 with h2 | h3
      · have := hw6 c (mF h2).1; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega
      · exact hZ0_m2 c h3
    have hUc : U.card = sc.dR R y0 + 3 := by
      rw [card_insert_of_notMem hc00_not, card_union_of_disjoint hdj_RA0_Z0, hZ0_card]
    have hd0_le2 : sc.dR R y0 <= 2 := by have := hU_le5 U hUm2; omega
    by_cases hd01 : sc.dR R y0 = 1
    · have hS3m : ∀ c ∈ S3, 3 <= sc.ctx.m c := fun c hc => by
        have hnotS : y0 ∉ sc.ctx.S c := by
          rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hcwA; exact (mF h').2.2
        have hav_le1 : sc.ctx.av y0 c <= 1 := by
          rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
        have := sc.ctx.av_ge_sub y0 c hnotS; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
        dsimp only [C2.m]; omega
      have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
        calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
      have h2 : k - 3 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
        have hcc : S3ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hS3c]
        calc k - 3 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
    · have hd02 : sc.dR R y0 = 2 := by omega
      have hU5 : U.card = 5 := by omega
      have hall_m_le2 : ∀ c : Fin k, sc.ctx.m c <= 2 := fun c => by
        by_contra hgt2; have hm3 : 3 <= sc.ctx.m c := by omega
        by_cases hcU : c ∈ U
        · have h1 : 11 <= ∑ c' ∈ U, sc.ctx.m c' := by
            rw [← insert_erase hcU, sum_insert (notMem_erase _ _)]
            have hrest : 8 <= ∑ c' ∈ U.erase c, sc.ctx.m c' := by
              calc 8 = ∑ _c' ∈ U.erase c, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcU, hU5]
                _ <= ∑ c' ∈ U.erase c, sc.ctx.m c' := sum_le_sum fun c' hc' => hUm2 c' (mem_of_mem_erase hc')
            omega
          have h2 : k - 5 <= ∑ c' ∈ Uᶜ, sc.ctx.m c' := by
            have hcc : Uᶜ.card = k - 5 := by rw [card_compl, Fintype.card_fin, hU5]
            calc k - 5 = ∑ _c' ∈ Uᶜ, 1 := by rw [← hcc]; simp
              _ <= ∑ c' ∈ Uᶜ, sc.ctx.m c' := sum_le_sum fun c' _ => sc.ctx.m_ge1 c'
          have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
        · have hle := hU_le5 (insert c U) (fun c' hc' => by rcases mI hc' with rfl | h'; omega; exact hUm2 c' h')
          rw [card_insert_of_notMem hcU, hU5] at hle; omega
      have hS3a : ∀ c ∈ S3, sc.ctx.a c = 2 := fun c hc => by
        have hnotS : y0 ∉ sc.ctx.S c := by
          rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hcwA; exact (mF h').2.2
        have hav_le2 : sc.ctx.av y0 c <= 2 := by
          rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
        have := sc.ctx.av_ge_sub y0 c hnotS; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
        have hm2 := hall_m_le2 c; dsimp only [C2.m] at hm2; omega
      have hsuma : 6 <= ∑ c ∈ S3, sc.ctx.a c := by
        calc 6 = ∑ _c ∈ S3, 2 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.a c := sum_le_sum fun c hc => (hS3a c hc).ge
      have hle := sum_le_univ_sum_of_nonneg (f := sc.ctx.a) (s := S3) (fun _ => Nat.zero_le _)
      have htot := sc.ctx.hsum_a; omega
lemma no_av_le2_of_all_m2 {k : ℕ} (sc : SK k) (hall2 : ∀ c : Fin k, sc.ctx.m c <= 2)
    {v : Fin 13} (hvP : v ∈ sc.ctx.P) (hd10 : sc.ctx.d2 v = 10)
    {c cz : Fin k} (hc_notfix : c ∉ sc.fm) (hcz_notfix : cz ∉ sc.fm)
    (hvA : v ∈ sc.A c) (hcz_notA : v ∉ sc.A cz) (hcz_notS : v ∉ sc.ctx.S cz) :
    3 <= sc.ctx.av v c := by
  by_contra hlt
  have hne : c ≠ cz := fun h => hcz_notA (h ▸ hvA)
  have hAc_pos : 1 <= (sc.A c).card := card_pos.mpr ⟨v, hvA⟩
  have hAcz_le2 : (sc.A cz).card <= 2 := by
    have hsub : sc.A cz ⊆ sc.ctx.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hcz_notA (h ▸ hx), sc.hAsub cz hx⟩
    have hle := card_le_card hsub; rw [card_erase_of_mem hvP] at hle; have := sc.ctx.P_card_bounds.2; omega
  have hav_cz : sc.ctx.av v cz <= 3 := by
    by_cases h0 : sc.ctx.av v cz = 0; omega
    have hsw := sc.hswap v hvP c cz hne hc_notfix hcz_notfix hvA (by omega) hcz_notA; omega
  have hp := sc.ctx.av_add_av_ge v hne (sc.not_mem_S_of_mem_A hvA) hcz_notS
  have hm1 := hall2 c; have hm2 := hall2 cz
  have hmul : sc.ctx.m c * sc.ctx.m cz <= 4 := Nat.mul_le_mul hm1 hm2
  omega
lemma av_ge4_of_Ac3_Z_le1 {k : ℕ} (sc : SK k) (hall2 : ∀ c : Fin k, sc.ctx.m c <= 2)
    {v : Fin 13} (hvP : v ∈ sc.ctx.P) (hd10 : sc.ctx.d2 v = 10)
    {c cz : Fin k} (hc_notfix : c ∉ sc.fm) (hcz_notfix : cz ∉ sc.fm)
    (hvA : v ∈ sc.A c) (hAc3 : (sc.A c).card = 3)
    (hcz_notA : v ∉ sc.A cz) (hcz_notS : v ∉ sc.ctx.S cz) (hAcz1 : (sc.A cz).card <= 1) :
    4 <= sc.ctx.av v c := by
  by_contra hlt
  have hne : c ≠ cz := fun h => hcz_notA (h ▸ hvA)
  have hav_cz : sc.ctx.av v cz <= 2 := by
    by_cases h0 : sc.ctx.av v cz = 0; omega
    have hsw := sc.hswap v hvP c cz hne hc_notfix hcz_notfix hvA (by omega) hcz_notA; omega
  have hp := sc.ctx.av_add_av_ge v hne (sc.not_mem_S_of_mem_A hvA) hcz_notS
  have hm1 := hall2 c; have hm2 := hall2 cz
  have hmul : sc.ctx.m c * sc.ctx.m cz <= 4 := Nat.mul_le_mul hm1 hm2
  omega
lemma R_empty_P3_empty_d10 {k : ℕ} (sc : SK k) {y0 y1 y2 : Fin 13}
    (h01 : y0 ≠ y1) (h02 : y0 ≠ y2) (h12 : y1 ≠ y2)
    (hP3 : sc.ctx.P = {y0, y1, y2})
    (hd0 : sc.ctx.d2 y0 = 10) (hd1 : sc.ctx.d2 y1 = 10)
    (hd2_lo : 14 - k <= sc.ctx.d2 y2) (hd2_hi : sc.ctx.d2 y2 + 2 * k <= 23)
    (hneed0 : sc.need y0 = k - 3) (hneed1 : sc.need y1 = k - 2)
    (hneed2 : sc.need y2 = sc.ctx.d2 y2 - (13 - k))
    (hfix : sc.fm = ∅)
    {R : Finset (Fin k)} (hRne : R.Nonempty) (hstuck : ∀ c ∈ R, ¬ sc.CL R c)
    (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) (hdeg1_le4 : sc.dR R y1 <= 4) :
    False := by
  have hv0P : y0 ∈ sc.ctx.P := hP3 ▸ by simp
  have hv1P : y1 ∈ sc.ctx.P := hP3 ▸ by simp
  have hv2P : y2 ∈ sc.ctx.P := hP3 ▸ by simp
  have hAc_sub3 : ∀ c : Fin k, sc.A c ⊆ {y0, y1, y2} := fun c => hP3 ▸ sc.hAsub c
  have hAc_ne : ∀ c ∈ R, (sc.A c).Nonempty := fun c hcR => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hstuck c hcR fun b hb1 hble => by rw [hemp, card_empty] at hble; omega
  have hd2_pos : 1 <= sc.dR R y2 := by
    by_contra h0
    have hsub2 : ∀ c ∈ R, sc.A c ⊆ {y0, y1} := fun c hcR x hx => by
      have h3 := hAc_sub3 c hx
      rcases mI h3 with rfl | h'; exact mem_insert_self _ _
      rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
      rw [mS h''] at hx; have := sc.dR_pos_of_mem hcR hx; omega
    exact sc.R_empty_P2_K h01 hv0P hv1P (Or.inr hd0) hd1 (by rcases sc.ctx.hk_rng with rfl | rfl <;> omega) hneed1 hfix hRne hstuck hsub2 hw6
      (by rcases sc.ctx.hk_rng with rfl | rfl <;> omega)
  have hno_v0_wit : ∀ c ∈ R, y0 ∈ sc.A c -> 2 <= (sc.A c).card -> sc.dR R y0 + 1 <= sc.ctx.av y0 c := fun c hcR hv0A hAc2 => by
    by_contra hlt; exact sc.kill_v0_d10_of_wit hv0P hd0 hneed0 hfix hw6 hcR hv0A hAc2 (by omega)
  have hgood1 : 1 <= sc.dR R y1 -> ∃ c ∈ R, y1 ∈ sc.A c /\ sc.dR R y1 <= sc.ctx.av y1 c := fun hp =>
    sc.hex_good_v1_d10 hv1P hd1 hneed1 hfix hw6 (by rcases sc.ctx.hk_rng with rfl | rfl <;> omega) hp
  have hgood2 : ∃ c ∈ R, y2 ∈ sc.A c /\ sc.dR R y2 <= sc.ctx.av y2 c :=
    sc.hex_good_v2 hv2P hd2_lo (by rcases sc.ctx.hk_rng with rfl | rfl <;> omega) hneed2 hfix hw6 hd2_pos
  have hd1_pos : 1 <= sc.dR R y1 := by
    by_contra h0
    obtain ⟨c2g, hc2gR, hc2g2A, hc2gav⟩ := hgood2
    have hnot1 : y1 ∉ sc.A c2g := fun hA => by have := sc.dR_pos_of_mem hc2gR hA; omega
    have hsub02 : sc.A c2g ⊆ {y0, y2} := fun x hx => by
      rcases mI (hAc_sub3 c2g hx) with rfl | h'; exact mem_insert_self _ _
      rcases mI h' with rfl | h''; exact absurd hx hnot1; exact mem_insert_of_mem h''
    have h0A : y0 ∈ sc.A c2g := by
      by_contra hnot0; apply hstuck c2g hc2gR; intro b hb1 hble
      have hAeq : sc.A c2g = {y2} := by
        ext x; simp only [mem_singleton]; constructor
        · intro hx; rcases mI (hsub02 hx) with rfl | h'; exact absurd hx hnot0; exact mS h'
        · rintro rfl; exact hc2g2A
      rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
      rw [hAeq]; have hemp : ({y2} : B13).filter (fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
      rw [hemp, card_empty]; omega
    have hAeq : sc.A c2g = {y0, y2} := eq_of_subset_of_card_le hsub02 (by
      have hs : ({y0, y2} : B13) ⊆ sc.A c2g := fun x hx => by
        rcases mI hx with rfl | h'; exact h0A; rw [mS h']; exact hc2g2A
      exact (card_le_card hs))
    have hav0 := hno_v0_wit c2g hc2gR h0A (by rw [hAeq, card_pair h02])
    apply hstuck c2g hc2gR; intro b hb1 hble
    rw [hAeq, card_pair h02] at hble
    by_cases hb1' : b = 1
    · subst hb1'; rw [hAeq]
      have hemp : ({y0, y2} : B13).filter (fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hv
        rcases mI hv with rfl | h'; omega; rw [mS h']; omega
      rw [hemp, card_empty]; omega
    · have hb2 : b = 2 := by omega
      subst hb2
      have hsub : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 2) ⊆ {y2} := fun v hv => by
        obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
        rcases mI hvA with rfl | h'; omega; exact h'
      have := (card_le_card hsub).trans (by rw [card_singleton]); omega
  let M2 := univ.filter fun c : Fin k => 2 <= sc.ctx.m c
  let Z0 := univ.filter fun c : Fin k => y0 ∉ sc.A c /\ y0 ∉ sc.ctx.S c
  let Z1 := univ.filter fun c : Fin k => y1 ∉ sc.A c /\ y1 ∉ sc.ctx.S c
  let Z2 := univ.filter fun c : Fin k => y2 ∉ sc.A c /\ y2 ∉ sc.ctx.S c
  let RA0 := R.filter fun c => y0 ∈ sc.A c
  let RA1 := R.filter fun c => y1 ∈ sc.A c
  let RA2 := R.filter fun c => y2 ∈ sc.A c
  have hR_sub_M2 : R ⊆ M2 := fun c hc => mFr ⟨mem_univ _, by
    have := hw6 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega⟩
  have hU_le5 : ∀ U : Finset (Fin k), (∀ c ∈ U, 2 <= sc.ctx.m c) -> U.card <= 5 := fun U hUm => by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum hUm
    have h2 : k - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = k - U.card := by rw [card_compl, Fintype.card_fin]
      calc k - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
  have hin0 : (sc.ctx.inS y0).card = 1 := by have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
  have hin1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
  obtain ⟨c00, hc00_eq⟩ := card_eq_one.mp hin0
  obtain ⟨c01, hc01_eq⟩ := card_eq_one.mp hin1
  have hc00_S : y0 ∈ sc.ctx.S c00 := by
    have hm : c00 ∈ sc.ctx.inS y0 := by rw [hc00_eq]; exact mem_singleton_self c00
    exact (mF hm).2
  have hc01_S : y1 ∈ sc.ctx.S c01 := by
    have hm : c01 ∈ sc.ctx.inS y1 := by rw [hc01_eq]; exact mem_singleton_self c01
    exact (mF hm).2
  have hZ0c : Z0.card = 2 := by
    let Av := univ.filter fun c : Fin k => y0 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y0 ∪ Z0) = univ := by
      ext c; simp only [Av, C2.inS, Z0, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y0 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y0 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y0 ∪ Z0) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y0) Z0 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg y0 hv0P, hneed0, hin0] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hZ1c : Z1.card = 1 := by
    let Av := univ.filter fun c : Fin k => y1 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y1 ∪ Z1) = univ := by
      ext c; simp only [Av, C2.inS, Z1, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y1 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y1 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y1 ∪ Z1) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y1) Z1 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg y1 hv1P, hneed1, hin1] at hc
    rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hZ2_eq_k : sc.need y2 + (sc.ctx.inS y2).card + Z2.card = k := by
    let Av := univ.filter fun c : Fin k => y2 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y2 ∪ Z2) = univ := by
      ext c; simp only [Av, C2.inS, Z2, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y2 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y2 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y2 ∪ Z2) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y2) Z2 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg y2 hv2P] at hc
    omega
  have hZ2c : 3 <= Z2.card := by
    have := sc.ctx.inS_card y2; have := sc.ctx.deg12 y2; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  have hZ2c_le7 : sc.ctx.d2 y2 <= 7 -> 4 <= Z2.card := fun hle7 => by
    have := sc.ctx.inS_card y2; have := sc.ctx.deg12 y2; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
  obtain ⟨c1g, hc1gR, hc1g1A, hc1gav⟩ := hgood1 hd1_pos
  have hc1g_char : y2 ∈ sc.A c1g /\ 2 <= (sc.A c1g).card /\
      (sc.ctx.av y2 c1g <= sc.dR R y2 \/
       (sc.A c1g = {y0, y1, y2} /\ sc.ctx.av y0 c1g = sc.dR R y0 + 1 /\
        sc.ctx.av y1 c1g <= sc.dR R y1 + 1 /\ sc.ctx.av y2 c1g = sc.dR R y2 + 1)) := by
    have hv2A : y2 ∈ sc.A c1g := by
      by_contra hnot2
      have hsub01 : sc.A c1g ⊆ {y0, y1} := fun x hx => by
        rcases mI (hAc_sub3 c1g hx) with rfl | h'; exact mem_insert_self _ _
        rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
        rw [mS h''] at hx; exact absurd hx hnot2
      by_cases h0A : y0 ∈ sc.A c1g
      · have hAeq : sc.A c1g = {y0, y1} := eq_of_subset_of_card_le hsub01 (card_le_card fun x hx => by
          rcases mI hx with rfl | h'; exact h0A; rw [mS h']; exact hc1g1A)
        have hav0 := hno_v0_wit c1g hc1gR h0A (by rw [hAeq, card_pair h01])
        apply hstuck c1g hc1gR; intro b hb1 hble; rw [hAeq, card_pair h01] at hble
        by_cases hb1' : b = 1
        · subst hb1'; rw [hAeq]
          have hemp : ({y0, y1} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv; rcases mI hv with rfl | h'; omega; rw [mS h']; omega
          rw [hemp, card_empty]; omega
        · have hb2 : b = 2 := by omega
          subst hb2
          have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
            obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
            rcases mI hvA with rfl | h'; omega; exact h'
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · apply hstuck c1g hc1gR; intro b hb1 hble
        have hAeq : sc.A c1g = {y1} := by
          ext x; simp only [mem_singleton]; constructor
          · intro hx; rcases mI (hsub01 hx) with rfl | h'; exact absurd hx h0A; exact mS h'
          · rintro rfl; exact hc1g1A
        rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq
        rw [hAeq]; have hemp : ({y1} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
        rw [hemp, card_empty]; omega
    have hAc2 : 2 <= (sc.A c1g).card := (by rw [card_pair h12] : 2 = ({y1, y2} : B13).card).trans_le (card_le_card fun x hx => by
      rcases mI hx with rfl | h'; exact hc1g1A; rw [mS h']; exact hv2A)
    refine ⟨hv2A, hAc2, ?_⟩
    by_cases hav2le : sc.ctx.av y2 c1g <= sc.dR R y2
    · exact Or.inl hav2le
    · right
      have h0A : y0 ∈ sc.A c1g := by
        by_contra hnot0
        have hAeq : sc.A c1g = {y1, y2} := eq_of_subset_of_card_le
          (fun x hx => by rcases mI (hAc_sub3 c1g hx) with rfl | h'; exact absurd hx hnot0; exact h')
          (by rw [card_pair h12]; exact hAc2)
        apply hstuck c1g hc1gR; intro b hb1 hble; rw [hAeq, card_pair h12] at hble
        by_cases hb1' : b = 1
        · subst hb1'; rw [hAeq]
          have hemp : ({y1, y2} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv; rcases mI hv with rfl | h'; omega; rw [mS h']; omega
          rw [hemp, card_empty]; omega
        · have hb2 : b = 2 := by omega
          subst hb2
          have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
            obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
            rcases mI hvA with rfl | h'; exact mem_singleton_self _; rw [mS h'] at hlt; omega
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      have hAeq : sc.A c1g = {y0, y1, y2} := eq_of_subset_of_card_le (hAc_sub3 c1g) (card_le_card fun x hx => by
        rcases mI hx with rfl | h'; exact h0A
        rcases mI h' with rfl | h''; exact hc1g1A; rw [mS h'']; exact hv2A)
      have hAc3 : (sc.A c1g).card = 3 := by
        rw [hAeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
      have hav0 := hno_v0_wit c1g hc1gR h0A (by omega)
      have hfail := hstuck c1g hc1gR; dsimp only [CL] at hfail; push Not at hfail
      obtain ⟨b, hb1, hble, hbad⟩ := hfail
      have hb3 : b = 3 := by
        by_contra hne3
        by_cases hb1' : b = 1
        · subst hb1'; rw [hAeq] at hbad
          have hemp : ({y0, y1, y2} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv
            rcases mI hv with rfl | h'; omega
            rcases mI h' with rfl | h''; omega; rw [mS h'']; omega
          rw [hemp, card_empty] at hbad; omega
        · have hb2 : b = 2 := by omega
          subst hb2
          have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
            obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
            rcases mI hvA with rfl | h'; omega
            rcases mI h' with rfl | h''; exact mem_singleton_self _
            rw [mS h''] at hlt; omega
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      subst hb3
      have heq : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3) = sc.A c1g :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have h0m : y0 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact h0A
      have h1m : y1 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hc1g1A
      have h2m : y2 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hv2A
      have := (mF h0m).2; have := (mF h1m).2; have := (mF h2m).2
      exact ⟨hAeq, by omega, by omega, by omega⟩
  by_cases hall2 : ∀ c : Fin k, sc.ctx.m c <= 2
  · -- REGIME A: ∀ c, m c <= 2 => M2.card = 5, AND ∀ c ∈ R, v ∈ {v0, v1} -> v ∈ A c -> 3 <= av v c!
    have hM2_5 : M2.card = 5 := by
      have hle := hU_le5 M2 (fun c hc => (mF hc).2)
      have hsum : ∑ c : Fin k, sc.ctx.m c <= 2 * M2.card + (k - M2.card) := by
        rw [← sum_add_sum_compl M2 sc.ctx.m]
        have s1 : ∑ c ∈ M2, sc.ctx.m c <= 2 * M2.card := by
          calc ∑ c ∈ M2, sc.ctx.m c <= ∑ _c ∈ M2, 2 := sum_le_sum fun c _ => hall2 c
            _ = 2 * M2.card := by simp [mul_comm]
        have s2 : ∑ c ∈ M2ᶜ, sc.ctx.m c <= k - M2.card := by
          have hcc : M2ᶜ.card = k - M2.card := by rw [card_compl, Fintype.card_fin]
          calc ∑ c ∈ M2ᶜ, sc.ctx.m c <= ∑ _c ∈ M2ᶜ, 1 := sum_le_sum fun c hc => by
                have hnot := mem_compl.mp hc; by_contra hgt; exact hnot (mFr ⟨mem_univ c, by omega⟩)
            _ = k - M2.card := by rw [sum_const, smul_eq_mul, hcc]; omega
        omega
      have hsm := sc.ctx.sum_m_eq; rcases sc.ctx.hk_rng with rfl | rfl <;> omega
    obtain ⟨cz0, hcz0_mem⟩ := card_pos.mp (by omega : 0 < Z0.card)
    obtain ⟨cz1, hcz1_mem⟩ := card_pos.mp (by omega : 0 < Z1.card)
    have hav0_ge3 : ∀ c ∈ R, y0 ∈ sc.A c -> 3 <= sc.ctx.av y0 c := fun c _ hv0A =>
      sc.no_av_le2_of_all_m2 hall2 hv0P hd0 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv0A (mF hcz0_mem).2.1 (mF hcz0_mem).2.2
    have hav1_ge3 : ∀ c ∈ R, y1 ∈ sc.A c -> 3 <= sc.ctx.av y1 c := fun c _ hv1A =>
      sc.no_av_le2_of_all_m2 hall2 hv1P hd1 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv1A (mF hcz1_mem).2.1 (mF hcz1_mem).2.2
    have hav1_ge_d1 : ∀ c ∈ R, y1 ∈ sc.A c -> sc.dR R y1 <= sc.ctx.av y1 c := fun c hcR hv1A => by
      by_cases hd14 : sc.dR R y1 = 4
      · by_cases hm01 : sc.ctx.m c01 = 1
        · have hb01 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc01_S
          have hw01 : sc.ctx.w c01 = 3 := by have := sc.ctx.hw_eq c01; dsimp only [C2.m] at hm01; omega
          have hbon := sc.ctx.av_ge_bonus_single y1 c c01 (sc.not_mem_S_of_mem_A hv1A) hc01_S hm01
          have := sc.ctx.hw_eq c; have := hall2 c; dsimp only [C2.m] at this
          split_ifs at hbon <;> omega
        · -- m c01 = 2 => RA1 ∪ {c01} = M2 (5 colors), so cz1 ∉ M2 => m cz1 = 1 => av v1 cz1 >= 6 => hswap gives av v1 c >= 5!
          have hc01_M2 : c01 ∈ M2 := mFr ⟨mem_univ _, by have := sc.ctx.m_ge1 c01; omega⟩
          have hc01_notRA1 : c01 ∉ RA1 := fun h => sc.not_mem_S_of_mem_A (mF h).2 hc01_S
          have hRA1_sub : insert c01 RA1 ⊆ M2 := fun x hx => by
            rcases mI hx with rfl | h'; exact hc01_M2; exact hR_sub_M2 (mF h').1
          have hM2eq : insert c01 RA1 = M2 := eq_of_subset_of_card_le hRA1_sub
            (by rw [card_insert_of_notMem hc01_notRA1, hM2_5]; change RA1.card = 4 at hd14; omega)
          have hcz1_notM2 : cz1 ∉ M2 := fun hM => by
            rw [← hM2eq] at hM; rcases mI hM with rfl | h'
            · exact (mF hcz1_mem).2.2 hc01_S
            · exact (mF hcz1_mem).2.1 (mF h').2
          have hw_cz1 : sc.ctx.w cz1 <= 4 := by
            have hm1 : sc.ctx.m cz1 = 1 := by have := sc.ctx.m_ge1 cz1; by_contra h; exact hcz1_notM2 (mFr ⟨mem_univ _, by omega⟩)
            have := sc.ctx.hw_eq cz1; dsimp only [C2.m] at hm1; omega
          have hav_cz1 : 6 <= sc.ctx.av y1 cz1 := by have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; omega
          have hne : c ≠ cz1 := fun h => (mF hcz1_mem).2.1 (h ▸ hv1A)
          have hAcz1_le2 : (sc.A cz1).card <= 2 := by
            have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hsw := sc.hswap y1 hv1P c cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv1A (by omega) (mF hcz1_mem).2.1
          have hAc1 : 1 <= (sc.A c).card := card_pos.mpr ⟨y1, hv1A⟩; omega
      · have := hav1_ge3 c hcR hv1A; omega
    have hR_sub_RA2 : R ⊆ RA2 := fun c hcR => by
      by_contra hnot2
      have hv2_notA : y2 ∉ sc.A c := fun h => hnot2 (mFr ⟨hcR, h⟩)
      have hsub01 : sc.A c ⊆ {y0, y1} := fun x hx => by
        rcases mI (hAc_sub3 c hx) with rfl | h'; exact mem_insert_self _ _
        rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
        rw [mS h''] at hx; exact absurd hx hv2_notA
      by_cases h0A : y0 ∈ sc.A c
      · by_cases h1A : y1 ∈ sc.A c
        · have hAeq : sc.A c = {y0, y1} := eq_of_subset_of_card_le hsub01 (card_le_card fun x hx => by
            rcases mI hx with rfl | h'; exact h0A; rw [mS h']; exact h1A)
          have hav0 := hno_v0_wit c hcR h0A (by rw [hAeq, card_pair h01])
          have hav1 := hav1_ge_d1 c hcR h1A
          apply hstuck c hcR; intro b hb1 hble; rw [hAeq, card_pair h01] at hble
          by_cases hb1' : b = 1
          · subst hb1'; rw [hAeq]
            have hemp : ({y0, y1} : B13).filter (fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
              rw [filter_eq_empty_iff]; intro v hv; rcases mI hv with rfl | h'; omega; rw [mS h']; omega
            rw [hemp, card_empty]; omega
          · have hb2 : b = 2 := by omega
            subst hb2
            have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
              obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
              rcases mI hvA with rfl | h'; omega; exact h'
            have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        · -- A c = {v0}: prove d0 <= av v0 c! (True if d0 <= 3 by hav0_ge3; if d0 >= 4, ∃ cz ∈ Z0 \ M2 gives av >= 5!)
          have hAeq : sc.A c = {y0} := by
            ext x; simp only [mem_singleton]; constructor
            · intro hx; rcases mI (hsub01 hx) with rfl | h'; rfl
              rw [mS h'] at hx; exact absurd hx h1A
            · rintro rfl; exact h0A
          have hav0_ge_d0 : sc.dR R y0 <= sc.ctx.av y0 c := by
            by_cases hd03 : sc.dR R y0 <= 3
            · have := hav0_ge3 c hcR h0A; omega
            · have hd0_ge4 : 4 <= sc.dR R y0 := by omega
              have hdj0 : Disjoint RA0 Z0 := disjoint_left.mpr fun x h1 h2 => (mF h2).2.1 (mF h1).2
              have hZ0_out : (Z0 \ M2).Nonempty := by
                by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
                have hsubM : RA0 ∪ Z0 ⊆ M2 := union_subset (fun x hx => hR_sub_M2 (mF hx).1)
                  (fun x hx => by by_contra hni; exact notMem_empty x (hemp ▸ mem_sdiff.mpr ⟨hx, hni⟩))
                have hle := card_le_card hsubM
                rw [card_union_of_disjoint hdj0, hZ0c, hM2_5] at hle; change 4 <= RA0.card at hd0_ge4; omega
              obtain ⟨cz, hcz_sd⟩ := hZ0_out
              have hczZ := (mem_sdiff.mp hcz_sd).1; have hcz_notM := (mem_sdiff.mp hcz_sd).2
              have hw_cz : sc.ctx.w cz <= 4 := by
                have hm1 : sc.ctx.m cz = 1 := by have := sc.ctx.m_ge1 cz; by_contra h; exact hcz_notM (mFr ⟨mem_univ _, by omega⟩)
                have := sc.ctx.hw_eq cz; dsimp only [C2.m] at hm1; omega
              have hav_cz : 6 <= sc.ctx.av y0 cz := by have := sc.ctx.av_ge_sub y0 cz (mF hczZ).2.2; omega
              have hne : c ≠ cz := fun h => (mF hczZ).2.1 (h ▸ h0A)
              have hAcz_le2 : (sc.A cz).card <= 2 := by
                have hsub : sc.A cz ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => (mF hczZ).2.1 (h ▸ hx), sc.hAsub cz hx⟩
                have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
              have hsw := sc.hswap y0 hv0P c cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
                h0A (by omega) (mF hczZ).2.1
              have hR5 := sc.R_card_le5_of_w6 hw6
              have hd0_le5 : sc.dR R y0 <= 5 := (card_le_card (filter_subset _ _)).trans hR5
              rw [hAeq, card_singleton] at hsw; omega
          apply hstuck c hcR; intro b hb1 hble; rw [hAeq, card_singleton] at hble
          have hb_eq : b = 1 := (by omega); subst hb_eq; rw [hAeq]
          have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
          rw [hemp, card_empty]; omega
      · -- A c = {v1}: hav1_ge_d1 gives CL!
        obtain ⟨u, hu⟩ := hAc_ne c hcR
        have h1A : y1 ∈ sc.A c := by
          rcases mI (hsub01 hu) with rfl | h'; exact absurd hu h0A; rw [mS h'] at hu; exact hu
        have hAeq : sc.A c = {y1} := by
          ext x; simp only [mem_singleton]; constructor
          · intro hx; rcases mI (hsub01 hx) with rfl | h'; exact absurd hx h0A; exact mS h'
          · rintro rfl; exact h1A
        have hav1 := hav1_ge_d1 c hcR h1A
        apply hstuck c hcR; intro b hb1 hble; rw [hAeq, card_singleton] at hble
        have hb_eq : b = 1 := (by omega); subst hb_eq; rw [hAeq]
        have hemp : ({y1} : B13).filter (fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
        rw [hemp, card_empty]; omega
    have hR_eq_RA2 : R = RA2 := eq_of_subset_of_card_le hR_sub_RA2 (card_le_card (filter_subset _ _))
    have hR_le_d2 : R.card = sc.dR R y2 := congrArg Finset.card hR_eq_RA2
    have hd2_le_need : sc.dR R y2 <= sc.need y2 := sc.dR_le_need (R := R) hv2P
    have hd0_le_R : sc.dR R y0 <= R.card := card_le_card (filter_subset _ _)
    have hd1_le_R : sc.dR R y1 <= R.card := card_le_card (filter_subset _ _)
    by_cases hd2_le2 : sc.dR R y2 <= 2
    · -- |R| <= 2 => d0 <= 2, d1 <= 2 => av v0 >= 3 >= d0+1, av v1 >= 3 >= d1+1!
      obtain ⟨c2g, hc2gR, hc2g2A, hc2gav⟩ := hgood2
      have hfail := hstuck c2g hc2gR; dsimp only [CL] at hfail; push Not at hfail
      obtain ⟨b, hb1, hble, hbad⟩ := hfail
      have hb3 : b = 3 := by
        by_contra hne3
        by_cases hb1' : b = 1
        · subst hb1'
          have hemp : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hvA
            rcases mI (hAc_sub3 c2g hvA) with rfl | h'
            · have := hav0_ge3 c2g hc2gR hvA; omega
            · rcases mI h' with rfl | h''
              · have := hav1_ge3 c2g hc2gR hvA; omega
              · rw [mS h'']; omega
          rw [hemp, card_empty] at hbad; omega
        · have hAc3' : (sc.A c2g).card <= 3 := (card_le_card (sc.hAsub c2g)).trans sc.ctx.P_card_bounds.2
          have hb2 : b = 2 := by omega
          subst hb2
          have hsub : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 2) ⊆ {y2} := fun v hv => by
            obtain ⟨hvA, hlt⟩ := mF hv
            rcases mI (hAc_sub3 c2g hvA) with rfl | h'
            · have := hav0_ge3 c2g hc2gR hvA; omega
            · rcases mI h' with rfl | h''
              · have := hav1_ge3 c2g hc2gR hvA; omega
              · exact h''
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      subst hb3
      have hAc3 : (sc.A c2g).card = 3 := by
        have := (card_le_card (sc.hAsub c2g)).trans sc.ctx.P_card_bounds.2; omega
      have hAeq : sc.A c2g = {y0, y1, y2} := eq_of_subset_of_card_le (hAc_sub3 c2g) (by
        rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hAc3])
      have hv0_c2g : y0 ∈ sc.A c2g := hAeq ▸ by simp
      have heq : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 3) = sc.A c2g :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have h0m : y0 ∈ (sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 3 := by rw [heq]; exact hv0_c2g
      have hav0_le3 : sc.ctx.av y0 c2g <= 3 := by have := (mF h0m).2; omega
      have hd2_eq2 : sc.dR R y2 = 2 := by have := hav0_ge3 c2g hc2gR hv0_c2g; have := (mF h0m).2; omega
      have hd0_eq2 : sc.dR R y0 = 2 := by have := hav0_ge3 c2g hc2gR hv0_c2g; have := (mF h0m).2; omega
      have hRA0_eq_R : RA0 = R := eq_of_subset_of_card_le (filter_subset _ _) (by change RA0.card = 2 at hd0_eq2; omega)
      have hZ0_disj_R : Disjoint Z0 R := disjoint_left.mpr fun c hZ hcR => by
        have hm : c ∈ RA0 := by rw [hRA0_eq_R]; exact hcR
        exact (mF hZ).2.1 (mF hm).2
      have hAv2_out_le1 : ((univ.filter fun c : Fin k => y2 ∈ sc.A c) \ R).card <= 1 := by
        have hsub : RA2 ⊆ univ.filter fun c : Fin k => y2 ∈ sc.A c := fun c hc => mFr ⟨mem_univ _, (mF hc).2⟩
        have hsd : (univ.filter fun c : Fin k => y2 ∈ sc.A c) \ R = (univ.filter fun c : Fin k => y2 ∈ sc.A c) \ RA2 := by
          ext c; simp only [mem_sdiff, mem_filter, mem_univ, true_and, RA2]
          exact ⟨fun ⟨hA, hnotR⟩ => ⟨hA, fun h => hnotR h.1⟩, fun ⟨hA, hnotRA⟩ => ⟨hA, fun hR => hnotRA ⟨hR, hA⟩⟩⟩
        rw [hsd, card_sdiff_of_subset hsub, sc.hAdeg y2 hv2P]
        change sc.need y2 - sc.dR R y2 <= 1
        have hkr := sc.ctx.hk_rng; clear * - hkr hneed2 hd2_hi hd2_eq2; rcases hkr with rfl | rfl <;> omega
      have hex_cz_not2 : ∃ cz ∈ Z0, y2 ∉ sc.A cz := by
        by_contra hall; push Not at hall
        have hsub : Z0 ⊆ (univ.filter fun c : Fin k => y2 ∈ sc.A c) \ R := fun c hc =>
          mem_sdiff.mpr ⟨mFr ⟨mem_univ _, hall c hc⟩, disjoint_left.mp hZ0_disj_R hc⟩
        have := (card_le_card hsub).trans hAv2_out_le1; omega
      obtain ⟨cz, hczZ, hcz_not2⟩ := hex_cz_not2
      have hAcz1 : (sc.A cz).card <= 1 := by
        have hsub : sc.A cz ⊆ {y1} := fun x hx => by
          rcases mI (hAc_sub3 cz hx) with rfl | h'; exact absurd hx (mF hczZ).2.1
          rcases mI h' with rfl | h''; exact mem_singleton_self _
          rw [mS h''] at hx; exact absurd hx hcz_not2
        exact (card_le_card hsub).trans (by rw [card_singleton])
      have := sc.av_ge4_of_Ac3_Z_le1 hall2 hv0P hd0 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv0_c2g hAc3 (mF hczZ).2.1 (mF hczZ).2.2 hAcz1
      omega
    · -- dR R v2 = 3 (ONLY k = 7, d2 v2 = 9, need v2 = 3, Z2.card >= 3, R = RA2 has card 3!)
      have hk_r := sc.ctx.hk_rng
      have hk7 : k = 7 := by clear * - hk_r hd2_le2 hd2_le_need hneed2 hd2_hi hd2_lo; rcases hk_r with rfl | rfl <;> omega
      have hd2_eq3 : sc.dR R y2 = 3 := by clear * - hk7 hd2_le2 hd2_le_need hneed2 hd2_hi hd2_lo; subst hk7; omega
      have hnv2_eq3 : sc.need y2 = 3 := by clear * - hk7 hd2_eq3 hd2_le_need hneed2 hd2_hi hd2_lo; subst hk7; omega
      have hd2v2_eq9 : sc.ctx.d2 y2 = 9 := by clear * - hk7 hnv2_eq3 hneed2 hd2_hi hd2_lo; subst hk7; omega
      have hv2_out_notA : ∀ c ∉ R, y2 ∉ sc.A c := fun c hcnotR hv2A => by
        have hsub : insert c RA2 ⊆ univ.filter fun c' => y2 ∈ sc.A c' := fun x hx => by
          rcases mI hx with rfl | h'; exact mFr ⟨mem_univ _, hv2A⟩
          exact mFr ⟨mem_univ _, (mF h').2⟩
        have hni : c ∉ RA2 := fun h => hcnotR (mF h).1
        have := (card_le_card hsub).trans (by rw [sc.hAdeg y2 hv2P, hnv2_eq3])
        rw [card_insert_of_notMem hni] at this; change RA2.card = 3 at hd2_eq3; omega
      rcases hc1g_char.2.2 with hav2_le3 | ⟨hAeq, hav0_eq, _, _⟩
      · have hZ2_sub_M2 : Z2 ⊆ M2 := fun cz hcz => mFr ⟨mem_univ _, by
          have hnotA := (mF hcz).2.1; have hnotS := (mF hcz).2.2
          have hAcz_le2 : (sc.A cz).card <= 2 := by
            have hsub : sc.A cz ⊆ sc.ctx.P.erase y2 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub cz hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hav_cz : sc.ctx.av y2 cz <= 3 := by
            by_cases h0 : sc.ctx.av y2 cz = 0; omega
            have hne : c1g ≠ cz := fun h => hnotA (h ▸ hc1g_char.1)
            have hsw := sc.hswap y2 hv2P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
              hc1g_char.1 (by omega) hnotA
            have := hc1g_char.2.1; omega
          have := sc.ctx.av_ge_sub y2 cz hnotS; have := sc.ctx.hw_eq cz; have := sc.ctx.ha_le2 cz; dsimp only [C2.m]; omega⟩
        have hdj2 : Disjoint RA2 Z2 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
        have hsubM : RA2 ∪ Z2 ⊆ M2 := union_subset (fun c hc => hR_sub_M2 (mF hc).1) hZ2_sub_M2
        have hle := card_le_card hsubM
        rw [card_union_of_disjoint hdj2, hM2_5] at hle; change RA2.card = 3 at hd2_eq3; omega
      · -- A c1g = {v0, v1, v2}, av v0 c1g = d0 + 1 (d0 <= 3)!
        have hAc3 : (sc.A c1g).card = 3 := by rw [hAeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
        have hv0_c1g : y0 ∈ sc.A c1g := hAeq ▸ by simp
        by_cases hd0_le2 : sc.dR R y0 <= 2
        · -- d0 <= 2 => av v0 c1g <= 3! Pick cz ∈ Z0 \ R (exists since if Z0 ⊆ R then d0 + 2 <= R.card = 3 => d0 = 1 and av v0 c1g = 2, contradicting hav0_ge3!)
          have hd0_eq2 : sc.dR R y0 = 2 := by have := hav0_ge3 c1g hc1gR hv0_c1g; omega
          have hdj0 : Disjoint RA0 Z0 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
          have hex_out : ∃ cz ∈ Z0, cz ∉ R := by
            by_contra hall; push Not at hall
            have hsub : RA0 ∪ Z0 ⊆ R := union_subset (filter_subset _ _) hall
            have hle := card_le_card hsub
            rw [card_union_of_disjoint hdj0, hZ0c] at hle; change RA0.card = 2 at hd0_eq2; omega
          obtain ⟨cz, hczZ, hcz_notR⟩ := hex_out
          have hAcz1 : (sc.A cz).card <= 1 := by
            have hnot2 := hv2_out_notA cz hcz_notR
            have hsub : sc.A cz ⊆ {y1} := fun x hx => by
              rcases mI (hAc_sub3 cz hx) with rfl | h'; exact absurd hx (mF hczZ).2.1
              rcases mI h' with rfl | h''; exact mem_singleton_self _
              rw [mS h''] at hx; exact absurd hx hnot2
            exact (card_le_card hsub).trans (by rw [card_singleton])
          have := sc.av_ge4_of_Ac3_Z_le1 hall2 hv0P hd0 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv0_c1g hAc3 (mF hczZ).2.1 (mF hczZ).2.2 hAcz1
          omega
        · -- d0 = 3 => RA0 = R => Z0 ∩ R = ∅ => ∀ cz ∈ Z0, v2 ∉ A cz => (A cz).card <= 1 => hswap from c1g (av=4, |A|=3) gives av v0 cz <= 3!
          have hd0_eq3 : sc.dR R y0 = 3 := by omega
          have hRA0_eq_R : RA0 = R := eq_of_subset_of_card_le (filter_subset _ _) (by change RA0.card = 3 at hd0_eq3; omega)
          have hZ0_notR : ∀ cz ∈ Z0, cz ∉ R := fun cz hcz hcR => by
            have hm : cz ∈ RA0 := by rw [hRA0_eq_R]; exact hcR
            exact (mF hcz).2.1 (mF hm).2
          have hZ0_av3 : ∀ cz ∈ Z0, sc.ctx.av y0 cz <= 3 := fun cz hcz => by
            have hnot2 := hv2_out_notA cz (hZ0_notR cz hcz)
            have hAcz1 : (sc.A cz).card <= 1 := by
              have hsub : sc.A cz ⊆ {y1} := fun x hx => by
                rcases mI (hAc_sub3 cz hx) with rfl | h'; exact absurd hx (mF hcz).2.1
                rcases mI h' with rfl | h''; exact mem_singleton_self _
                rw [mS h''] at hx; exact absurd hx hnot2
              exact (card_le_card hsub).trans (by rw [card_singleton])
            by_cases h0 : sc.ctx.av y0 cz = 0; omega
            have hne : c1g ≠ cz := fun h => hZ0_notR cz hcz (h ▸ hc1gR)
            have hsw := sc.hswap y0 hv0P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
              hv0_c1g (by omega) (mF hcz).2.1
            omega
          have hZ0_sub_M2 : Z0 ⊆ M2 := fun cz hcz => mFr ⟨mem_univ _, by
            have := hZ0_av3 cz hcz; have := sc.ctx.av_ge_sub y0 cz (mF hcz).2.2
            have := sc.ctx.hw_eq cz; have := sc.ctx.ha_le2 cz; dsimp only [C2.m]; omega⟩
          have hdj0 : Disjoint R Z0 := disjoint_left.mpr fun c hcR hcz => hZ0_notR c hcz hcR
          have hM2eq : R ∪ Z0 = M2 := eq_of_subset_of_card_le (union_subset hR_sub_M2 hZ0_sub_M2)
            (by rw [card_union_of_disjoint hdj0, hZ0c, hM2_5]; omega)
          have hc00_notM2 : c00 ∉ M2 := fun hM => by
            rw [← hM2eq] at hM; rcases mem_union.mp hM with hR | hZ
            · have hm : c00 ∈ RA0 := by rw [hRA0_eq_R]; exact hR
              exact sc.not_mem_S_of_mem_A (mF hm).2 hc00_S
            · exact (mF hZ).2.2 hc00_S
          have hm00 : sc.ctx.m c00 = 1 := by
            have := sc.ctx.m_ge1 c00; by_contra h; exact hc00_notM2 (mFr ⟨mem_univ _, by omega⟩)
          have hb00 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y0; omega) hc00_S
          have hw00 : sc.ctx.w c00 = 3 := by have := sc.ctx.hw_eq c00; dsimp only [C2.m] at hm00; omega
          have hbon := sc.ctx.av_ge_bonus_single y0 cz0 c00 (mF hcz0_mem).2.2 hc00_S hm00
          have := hZ0_av3 cz0 hcz0_mem; have := sc.ctx.hw_eq cz0; have := hall2 cz0; dsimp only [C2.m] at this
          split_ifs at hbon <;> omega
  · -- REGIME B: ∃ c_big, 3 <= m c_big => M2.card <= 4!
    push Not at hall2
    obtain ⟨cbig, hcbig3⟩ := hall2
    have hcbig_M2 : cbig ∈ M2 := mFr ⟨mem_univ _, by omega⟩
    have hM2_le4 : M2.card <= 4 := by
      have h1 : 2 * (M2.card - 1) + 3 <= ∑ c ∈ M2, sc.ctx.m c := by
        conv_rhs => rw [← insert_erase hcbig_M2, sum_insert (notMem_erase _ _)]
        have hrest : 2 * (M2.erase cbig).card <= ∑ c ∈ M2.erase cbig, sc.ctx.m c := by
          calc 2 * (M2.erase cbig).card = ∑ _c ∈ M2.erase cbig, 2 := by simp [mul_comm]
            _ <= ∑ c ∈ M2.erase cbig, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_of_mem_erase hc)).2
        rw [card_erase_of_mem hcbig_M2] at hrest
        have h3 : 3 <= sc.ctx.m cbig := by omega
        clear * - hrest h3; omega
      have h2 : k - M2.card <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
        have hcc : M2ᶜ.card = k - M2.card := by rw [card_compl, Fintype.card_fin]
        calc k - M2.card = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq
      have hposM : 1 <= M2.card := card_pos.mpr ⟨cbig, hcbig_M2⟩; omega
    have hR_le4 : R.card <= 4 := (card_le_card hR_sub_M2).trans hM2_le4
    have h3m3_false : ∀ S3 : Finset (Fin k), S3.card = 3 -> (∀ c ∈ S3, 3 <= sc.ctx.m c) -> False := fun S3 hS3c hS3m => by
      have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
        calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
      have h2 : k - 3 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
        have hcc : S3ᶜ.card = k - 3 := by rw [card_compl, Fintype.card_fin, hS3c]
        calc k - 3 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
    rcases hc1g_char.2.2 with hav2_le | ⟨hAeq, hav0_eq, _, _⟩
    · -- Case B1: av v2 c1g <= dR R v2 => RA2 ∪ Z2 ⊆ M2 (card <= 4)!
      have hZ2_av : ∀ cz ∈ Z2, sc.ctx.av y2 cz <= sc.dR R y2 := fun cz hcz => by
        have hnotA := (mF hcz).2.1
        by_cases h0 : sc.ctx.av y2 cz = 0; omega
        have hne : c1g ≠ cz := fun h => hnotA (h ▸ hc1g_char.1)
        have hAcz_le2 : (sc.A cz).card <= 2 := by
          have hsub : sc.A cz ⊆ sc.ctx.P.erase y2 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub cz hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hsw := sc.hswap y2 hv2P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hc1g_char.1 (by omega) hnotA
        have := hc1g_char.2.1; omega
      have hZ2_sub_M2 : Z2 ⊆ M2 := fun cz hcz => mFr ⟨mem_univ _, by
        have h1 := hZ2_av cz hcz; have h2 := sc.ctx.av_ge_sub y2 cz (mF hcz).2.2
        have h3 := sc.dR_le_need (R := R) hv2P; have h4 := sc.ctx.hw_eq cz; have h5 := sc.ctx.ha_le2 cz
        have hkr := sc.ctx.hk_rng; dsimp only [C2.m]
        clear * - h1 h2 h3 h4 h5 hkr hneed2 hd2_lo; rcases hkr with rfl | rfl <;> omega⟩
      have hdj2 : Disjoint RA2 Z2 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
      have hle4 := (card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)).trans hM2_le4
      rw [card_union_of_disjoint hdj2] at hle4
      have hle4' : sc.dR R y2 + Z2.card <= 4 := hle4
      have hd2_eq1 : sc.dR R y2 = 1 := by omega
      have hZ2_eq3 : Z2.card = 3 := by omega
      have hd2v2_ge8 : 8 <= sc.ctx.d2 y2 := by by_contra hlt; have := hZ2c_le7 (by omega); omega
      have hc1g_notZ2 : c1g ∉ Z2 := fun h => (mF h).2.1 hc1g_char.1
      let S4 := insert c1g Z2
      have hS4c : S4.card = 4 := by rw [card_insert_of_notMem hc1g_notZ2, hZ2_eq3]
      let S4_le2 := S4.filter fun c => sc.ctx.m c <= 2
      have hle1 : S4_le2.card <= 1 := by
        by_contra hgt1
        obtain ⟨p2, hp2sub, hp2c⟩ := exists_subset_card_eq (by omega : 2 <= S4_le2.card)
        obtain ⟨a₁, a₂, ha12, hp2eq⟩ := card_eq_two.mp hp2c
        have ha1 := mF (hp2sub (hp2eq ▸ mem_insert_self _ _))
        have ha2 := mF (hp2sub (hp2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hav1 : sc.ctx.av y2 a₁ <= 1 := by rcases mI ha1.1 with rfl | h'; omega; have := hZ2_av a₁ h'; omega
        have hav2 : sc.ctx.av y2 a₂ <= 1 := by rcases mI ha2.1 with rfl | h'; omega; have := hZ2_av a₂ h'; omega
        have hnS1 : y2 ∉ sc.ctx.S a₁ := by rcases mI ha1.1 with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g_char.1; exact (mF h').2.2
        have hnS2 : y2 ∉ sc.ctx.S a₂ := by rcases mI ha2.1 with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g_char.1; exact (mF h').2.2
        have hp := sc.ctx.av_add_av_ge y2 ha12 hnS1 hnS2
        have hmul : sc.ctx.m a₁ * sc.ctx.m a₂ <= 4 := Nat.mul_le_mul ha1.2 ha2.2
        omega
      let S4_ge3 := S4.filter fun c => 3 <= sc.ctx.m c
      have hsp := card_filter_add_card_filter_not (s := S4) (p := fun c => sc.ctx.m c <= 2)
      have hge3_c : 3 <= S4_ge3.card := by
        have heq : S4.filter (fun c => ¬ sc.ctx.m c <= 2) = S4_ge3 := by
          ext c; simp only [S4_ge3, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
        rw [heq, hS4c] at hsp; change S4_le2.card + S4_ge3.card = 4 at hsp; omega
      obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hge3_c
      exact h3m3_false S3 hS3c fun c hc => (mF (hS3sub hc)).2
    · -- Case B2: A c1g = {v0,v1,v2} /\ av v0 c1g = d0 + 1 => RA0 ∪ Z0 ⊆ M2 (card <= 4) => d0 <= 2!
      have hv0_c1g : y0 ∈ sc.A c1g := hAeq ▸ by simp
      have hAc3 : (sc.A c1g).card = 3 := by rw [hAeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
      have hd0_le4 : sc.dR R y0 <= 4 := (card_le_card (filter_subset _ _)).trans hR_le4
      have hZ0_av : ∀ cz ∈ Z0, sc.ctx.av y0 cz <= sc.dR R y0 + 1 := fun cz hcz => by
        have hnotA := (mF hcz).2.1
        by_cases h0 : sc.ctx.av y0 cz = 0; omega
        have hne : c1g ≠ cz := fun h => hnotA (h ▸ hv0_c1g)
        have hAcz_le2 : (sc.A cz).card <= 2 := by
          have hsub : sc.A cz ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub cz hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hsw := sc.hswap y0 hv0P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hv0_c1g (by omega) hnotA
        omega
      have hZ0_sub_M2 : Z0 ⊆ M2 := fun cz hcz => mFr ⟨mem_univ _, by
        have := hZ0_av cz hcz; have := sc.ctx.av_ge_sub y0 cz (mF hcz).2.2
        have := sc.ctx.hw_eq cz; have := sc.ctx.ha_le2 cz; dsimp only [C2.m]; omega⟩
      have hdj0 : Disjoint RA0 Z0 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
      have hle4 := (card_le_card (union_subset (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1) hZ0_sub_M2)).trans hM2_le4
      rw [card_union_of_disjoint hdj0, hZ0c] at hle4
      have hd0_pos : 1 <= sc.dR R y0 := sc.dR_pos_of_mem hc1gR hv0_c1g
      have hd0_le2 : sc.dR R y0 <= 2 := by change sc.dR R y0 + 2 <= 4 at hle4; omega
      have hc1g_notZ0 : c1g ∉ Z0 := fun h => (mF h).2.1 hv0_c1g
      let S3 := insert c1g Z0
      have hS3c : S3.card = 3 := by rw [card_insert_of_notMem hc1g_notZ0, hZ0c]
      by_cases hd01 : sc.dR R y0 = 1
      · -- d0 = 1: av v0 <= 2 on all 3 colors of S3!
        by_cases hm00 : sc.ctx.m c00 = 1
        · have hb00 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y0; omega) hc00_S
          have hw00 : sc.ctx.w c00 = 3 := by have := sc.ctx.hw_eq c00; dsimp only [C2.m] at hm00; omega
          exact h3m3_false S3 hS3c fun c hc => by
            have hnS : y0 ∉ sc.ctx.S c := by rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hv0_c1g; exact (mF h').2.2
            have hav2 : sc.ctx.av y0 c <= 2 := by rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
            have hbon := sc.ctx.av_ge_bonus_single y0 c c00 hnS hc00_S hm00
            have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; split_ifs at hbon <;> omega
        · -- m c00 >= 2 => M2 = RA0 ∪ Z0 ∪ {c00} (4 colors, so ONLY 1 color has m = 3 and 3 have m = 2!)
          have hc00_M2 : c00 ∈ M2 := mFr ⟨mem_univ _, by have := sc.ctx.m_ge1 c00; omega⟩
          have hc00_not : c00 ∉ RA0 ∪ Z0 := fun h => by
            rcases mem_union.mp h with h1 | h2
            · exact sc.not_mem_S_of_mem_A (mF h1).2 hc00_S
            · exact (mF h2).2.2 hc00_S
          have hM2_eq4 : M2.card = 4 := by
            have hsub : insert c00 (RA0 ∪ Z0) ⊆ M2 := insert_subset hc00_M2 (union_subset (fun c hc => hR_sub_M2 (mF hc).1) hZ0_sub_M2)
            have := card_le_card hsub
            rw [card_insert_of_notMem hc00_not, card_union_of_disjoint hdj0, hZ0c] at this
            change RA0.card = 1 at hd01; omega
          have hS3_le2 : 2 <= (S3.filter fun c => sc.ctx.m c <= 2).card := by
            by_contra hlt
            have hge2 : 2 <= (S3.filter fun c => 3 <= sc.ctx.m c).card := by
              have hsp := card_filter_add_card_filter_not (s := S3) (p := fun c => sc.ctx.m c <= 2)
              have heq : S3.filter (fun c => ¬ sc.ctx.m c <= 2) = S3.filter (fun c => 3 <= sc.ctx.m c) := by
                ext c; simp only [mem_filter]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
              rw [heq, hS3c] at hsp; omega
            obtain ⟨p2, hp2sub, hp2c⟩ := exists_subset_card_eq hge2
            have hp2_M2 : p2 ⊆ M2 := fun c hc => by
              have h1 := (mF (hp2sub hc)).1
              rcases mI h1 with rfl | h'; exact hR_sub_M2 hc1gR; exact hZ0_sub_M2 h'
            have h1 : 10 <= ∑ c ∈ M2, sc.ctx.m c := by
              rw [← sdiff_union_of_subset hp2_M2, sum_union disjoint_sdiff_self_left]
              have s1 : 6 <= ∑ c ∈ p2, sc.ctx.m c := by
                calc 6 = ∑ _c ∈ p2, 3 := by rw [sum_const, smul_eq_mul, hp2c]
                  _ <= ∑ c ∈ p2, sc.ctx.m c := sum_le_sum fun c hc => (mF (hp2sub hc)).2
              have s2 : 4 <= ∑ c ∈ M2 \ p2, sc.ctx.m c := by
                calc 4 = ∑ _c ∈ M2 \ p2, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hp2_M2, hM2_eq4, hp2c]
                  _ <= ∑ c ∈ M2 \ p2, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_sdiff.mp hc).1).2
              omega
            have h2 : k - 4 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
              have hcc : M2ᶜ.card = k - 4 := by rw [card_compl, Fintype.card_fin, hM2_eq4]
              calc k - 4 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
                _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
            have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; omega
          obtain ⟨p2, hp2sub, hp2c⟩ := exists_subset_card_eq hS3_le2
          obtain ⟨a₁, a₂, ha12, hp2eq⟩ := card_eq_two.mp hp2c
          have ha1 := mF (hp2sub (hp2eq ▸ mem_insert_self _ _))
          have ha2 := mF (hp2sub (hp2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
          have hav1 : sc.ctx.av y0 a₁ <= 2 := by rcases mI ha1.1 with rfl | h'; omega; have := hZ0_av a₁ h'; omega
          have hav2 : sc.ctx.av y0 a₂ <= 2 := by rcases mI ha2.1 with rfl | h'; omega; have := hZ0_av a₂ h'; omega
          have hnS1 : y0 ∉ sc.ctx.S a₁ := by rcases mI ha1.1 with rfl | h'; exact sc.not_mem_S_of_mem_A hv0_c1g; exact (mF h').2.2
          have hnS2 : y0 ∉ sc.ctx.S a₂ := by rcases mI ha2.1 with rfl | h'; exact sc.not_mem_S_of_mem_A hv0_c1g; exact (mF h').2.2
          have hp := sc.ctx.av_add_av_ge y0 ha12 hnS1 hnS2
          have hmul : sc.ctx.m a₁ * sc.ctx.m a₂ <= 4 := Nat.mul_le_mul ha1.2 ha2.2
          omega
      · -- d0 = 2: RA0 ∪ Z0 = M2 (4 colors!), so c00 ∉ M2 => m c00 = 1, w c00 = 3 => bonus gives m >= 3 on all 3 of S3!
        have hd02 : sc.dR R y0 = 2 := by omega
        have hM2_eq : RA0 ∪ Z0 = M2 := eq_of_subset_of_card_le
          (union_subset (fun c hc => hR_sub_M2 (mF hc).1) hZ0_sub_M2)
          (by rw [card_union_of_disjoint hdj0, hZ0c]; change RA0.card = 2 at hd02; omega)
        have hc00_notM2 : c00 ∉ M2 := fun hM => by
          rw [← hM2_eq] at hM; rcases mem_union.mp hM with h1 | h2
          · exact sc.not_mem_S_of_mem_A (mF h1).2 hc00_S
          · exact (mF h2).2.2 hc00_S
        have hm00 : sc.ctx.m c00 = 1 := by
          have := sc.ctx.m_ge1 c00; by_contra h; exact hc00_notM2 (mFr ⟨mem_univ _, by omega⟩)
        have hb00 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y0; omega) hc00_S
        have hw00 : sc.ctx.w c00 = 3 := by have := sc.ctx.hw_eq c00; dsimp only [C2.m] at hm00; omega
        exact h3m3_false S3 hS3c fun c hc => by
          have hnS : y0 ∉ sc.ctx.S c := by rcases mI hc with rfl | h'; exact sc.not_mem_S_of_mem_A hv0_c1g; exact (mF h').2.2
          have hav3 : sc.ctx.av y0 c <= 3 := by rcases mI hc with rfl | h'; omega; have := hZ0_av c h'; omega
          have hbon := sc.ctx.av_ge_bonus_single y0 c c00 hnS hc00_S hm00
          have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; split_ifs at hbon <;> omega
end SK

namespace SK
lemma R_empty_P3_empty_d12 (sc : SK 7) {y0 y1 y2 : Fin 13}
    (h01 : y0 ≠ y1) (h02 : y0 ≠ y2) (h12 : y1 ≠ y2)
    (hP3 : sc.ctx.P = {y0, y1, y2})
    (hd0 : sc.ctx.d2 y0 = 12) (hd1 : sc.ctx.d2 y1 = 10)
    (hd2_lo : 7 <= sc.ctx.d2 y2) (hd2_hi : sc.ctx.d2 y2 <= 8)
    (hneed0 : sc.need y0 = 6) (hneed1 : sc.need y1 = 5)
    (hneed2 : sc.need y2 = sc.ctx.d2 y2 - 6)
    (hfix : sc.fm = ∅)
    {R : Finset (Fin 7)} (hRne : R.Nonempty) (hstuck : ∀ c ∈ R, ¬ sc.CL R c)
    (hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c) (hdeg1_le4 : sc.dR R y1 <= 4) :
    False := by
  have hv0P : y0 ∈ sc.ctx.P := hP3 ▸ by simp
  have hv1P : y1 ∈ sc.ctx.P := hP3 ▸ by simp
  have hv2P : y2 ∈ sc.ctx.P := hP3 ▸ by simp
  have hAc_sub3 : ∀ c : Fin 7, sc.A c ⊆ {y0, y1, y2} := fun c => hP3 ▸ sc.hAsub c
  have hAc_ne : ∀ c ∈ R, (sc.A c).Nonempty := fun c hcR => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hstuck c hcR fun b hb1 hble => by rw [hemp, card_empty] at hble; omega
  have hd2_pos : 1 <= sc.dR R y2 := by
    by_contra h0
    have hsub2 : ∀ c ∈ R, sc.A c ⊆ {y0, y1} := fun c hcR x hx => by
      rcases mI (hAc_sub3 c hx) with rfl | h'; exact mem_insert_self _ _
      rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
      rw [mS h''] at hx; have := sc.dR_pos_of_mem hcR hx; omega
    exact sc.R_empty_P2_K h01 hv0P hv1P (Or.inl hd0) hd1 (by omega) hneed1 hfix hRne hstuck hsub2 hw6 hdeg1_le4
  have hnotS0 : ∀ c : Fin 7, y0 ∉ sc.ctx.S c := fun c hS => by
    have : 1 <= (sc.ctx.inS y0).card := card_pos.mpr ⟨c, mFr ⟨mem_univ _, hS⟩⟩
    have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
  let M2 := univ.filter fun c : Fin 7 => 2 <= sc.ctx.m c
  let Z0 := univ.filter fun c : Fin 7 => y0 ∉ sc.A c /\ y0 ∉ sc.ctx.S c
  let Z1 := univ.filter fun c : Fin 7 => y1 ∉ sc.A c /\ y1 ∉ sc.ctx.S c
  let Z2 := univ.filter fun c : Fin 7 => y2 ∉ sc.A c /\ y2 ∉ sc.ctx.S c
  let RA0 := R.filter fun c => y0 ∈ sc.A c
  let RA1 := R.filter fun c => y1 ∈ sc.A c
  let RA2 := R.filter fun c => y2 ∈ sc.A c
  have hR_sub_M2 : R ⊆ M2 := fun c hc => mFr ⟨mem_univ _, by
    have := hw6 c hc; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [C2.m]; omega⟩
  have hU_le5 : ∀ U : Finset (Fin 7), (∀ c ∈ U, 2 <= sc.ctx.m c) -> U.card <= 5 := fun U hUm => by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum hUm
    have h2 : 7 - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = 7 - U.card := by rw [card_compl, Fintype.card_fin]
      calc 7 - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
  have hin1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
  obtain ⟨c01, hc01_eq⟩ := card_eq_one.mp hin1
  have hc01_S : y1 ∈ sc.ctx.S c01 := by
    have hm : c01 ∈ sc.ctx.inS y1 := by rw [hc01_eq]; exact mem_singleton_self c01
    exact (mF hm).2
  have hZ0c : Z0.card = 1 := by
    have hZ0eq : Z0 = univ.filter fun c : Fin 7 => y0 ∉ sc.A c := by
      ext c; simp only [Z0, mem_filter, mem_univ, true_and]; exact ⟨fun h => h.1, fun h => ⟨h, hnotS0 c⟩⟩
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (p := fun c => y0 ∈ sc.A c)
    rw [card_univ, Fintype.card_fin, sc.hAdeg y0 hv0P, hneed0, ← hZ0eq] at hsp; omega
  obtain ⟨cz0, hcz0_eq⟩ := card_eq_one.mp hZ0c
  have hcz0_mem : cz0 ∈ Z0 := hcz0_eq ▸ mem_singleton_self cz0
  have hZ1c : Z1.card = 1 := by
    let Av := univ.filter fun c : Fin 7 => y1 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y1 ∪ Z1) = univ := by
      ext c; simp only [Av, C2.inS, Z1, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y1 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y1 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y1 ∪ Z1) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y1) Z1 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg y1 hv1P, hneed1, hin1] at hc; omega
  obtain ⟨cz1, hcz1_eq⟩ := card_eq_one.mp hZ1c
  have hcz1_mem : cz1 ∈ Z1 := hcz1_eq ▸ mem_singleton_self cz1
  have hZ2c : 11 - sc.ctx.d2 y2 <= Z2.card := by
    have hin2 : (sc.ctx.inS y2).card = 2 := by have := sc.ctx.inS_card y2; have := sc.ctx.deg12 y2; omega
    let Av := univ.filter fun c : Fin 7 => y2 ∈ sc.A c
    have hu : Av ∪ (sc.ctx.inS y2 ∪ Z2) = univ := by
      ext c; simp only [Av, C2.inS, Z2, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : y2 ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : y2 ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS y2 ∪ Z2) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS y2) Z2 := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg y2 hv2P, hin2] at hc; omega
  have hRle5 := sc.R_card_le5_of_w6 hw6
  have hd0_le4 : sc.dR R y0 <= 4 := by
    by_contra hgt4
    have hRA0_le : sc.dR R y0 <= R.card := card_le_card (filter_subset _ _)
    have hd05 : sc.dR R y0 = 5 := by omega
    have hR5 : R.card = 5 := by omega
    have hM2_le5 := hU_le5 M2 (fun c hc => (mF hc).2)
    have hM2_eq : M2 = R := (eq_of_subset_of_card_le hR_sub_M2 (by omega)).symm
    have hRA0_eq : RA0 = R := eq_of_subset_of_card_le (filter_subset _ _) (by change R.card <= sc.dR R y0; omega)
    have hcz0_notM2 : cz0 ∉ M2 := fun hM => by
      have hm : cz0 ∈ RA0 := by rw [hRA0_eq, ← hM2_eq]; exact hM
      exact (mF hcz0_mem).2.1 (mF hm).2
    have hw_cz0 : sc.ctx.w cz0 <= 4 := by
      have hm1 : sc.ctx.m cz0 = 1 := by have := sc.ctx.m_ge1 cz0; by_contra h; exact hcz0_notM2 (mFr ⟨mem_univ _, by omega⟩)
      have := sc.ctx.hw_eq cz0; dsimp only [C2.m] at hm1; omega
    have hav_cz0 : 8 <= sc.ctx.av y0 cz0 := by have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); omega
    obtain ⟨c, hcR⟩ := hRne
    have hc0A : y0 ∈ sc.A c := (mF (show c ∈ RA0 from hRA0_eq ▸ hcR)).2
    have hne : c ≠ cz0 := fun h => hcz0_notM2 (h ▸ hR_sub_M2 hcR)
    have hAcz0_le2 : (sc.A cz0).card <= 2 := by
      have hsub : sc.A cz0 ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz0_mem).2.1 (h ▸ hx), sc.hAsub cz0 hx⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hsw := sc.hswap y0 hv0P c cz0 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hc0A (by omega) (mF hcz0_mem).2.1
    have hAc1 : 1 <= (sc.A c).card := card_pos.mpr ⟨y0, hc0A⟩
    have := sc.ctx.av_le_12_sub y0 c (hnotS0 c); have := hw6 c hcR; omega
  have hgood1 : 1 <= sc.dR R y1 -> ∃ c ∈ R, y1 ∈ sc.A c /\ sc.dR R y1 <= sc.ctx.av y1 c := fun hp =>
    sc.hex_good_v1_d10 hv1P hd1 hneed1 hfix hw6 hdeg1_le4 hp
  have hgood2 : ∃ c ∈ R, y2 ∈ sc.A c /\ sc.dR R y2 <= sc.ctx.av y2 c :=
    sc.hex_good_v2 hv2P hd2_lo (by omega) (by omega) hfix hw6 hd2_pos
  by_cases hall2 : ∀ c : Fin 7, sc.ctx.m c <= 2
  · -- REGIME A: M2.card = 5, ∀ c ∈ R, w c <= 8 => 4 <= av v0 c, AND 3 <= av v1 c, AND d1 <= av v1 c!
    have hM2_5 : M2.card = 5 := by
      have hle := hU_le5 M2 (fun c hc => (mF hc).2)
      have hsum : ∑ c : Fin 7, sc.ctx.m c <= 2 * M2.card + (7 - M2.card) := by
        rw [← sum_add_sum_compl M2 sc.ctx.m]
        have s1 : ∑ c ∈ M2, sc.ctx.m c <= 2 * M2.card := by
          calc ∑ c ∈ M2, sc.ctx.m c <= ∑ _c ∈ M2, 2 := sum_le_sum fun c _ => hall2 c
            _ = 2 * M2.card := by simp [mul_comm]
        have s2 : ∑ c ∈ M2ᶜ, sc.ctx.m c <= 7 - M2.card := by
          have hcc : M2ᶜ.card = 7 - M2.card := by rw [card_compl, Fintype.card_fin]
          calc ∑ c ∈ M2ᶜ, sc.ctx.m c <= ∑ _c ∈ M2ᶜ, 1 := sum_le_sum fun c hc => by
                have hnot := mem_compl.mp hc; by_contra hgt; exact hnot (mFr ⟨mem_univ c, by omega⟩)
            _ = 7 - M2.card := by rw [sum_const, smul_eq_mul, hcc]; omega
        omega
      have hsm := sc.ctx.sum_m_eq; clear * - hle hsum hsm; omega
    have hav0_ge4 : ∀ c ∈ R, 4 <= sc.ctx.av y0 c := fun c _ => by
      have := sc.ctx.av_ge_sub y0 c (hnotS0 c); have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
      have := hall2 c; dsimp only [C2.m] at this; omega
    have hav1_ge3 : ∀ c ∈ R, y1 ∈ sc.A c -> 3 <= sc.ctx.av y1 c := fun c _ hv1A =>
      sc.no_av_le2_of_all_m2 hall2 hv1P hd1 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv1A (mF hcz1_mem).2.1 (mF hcz1_mem).2.2
    have hav1_ge_d1 : ∀ c ∈ R, y1 ∈ sc.A c -> sc.dR R y1 <= sc.ctx.av y1 c := fun c hcR hv1A => by
      by_cases hd14 : sc.dR R y1 = 4
      · by_cases hm01 : sc.ctx.m c01 = 1
        · have hb01 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc01_S
          have hw01 : sc.ctx.w c01 = 3 := by have := sc.ctx.hw_eq c01; dsimp only [C2.m] at hm01; omega
          have hbon := sc.ctx.av_ge_bonus_single y1 c c01 (sc.not_mem_S_of_mem_A hv1A) hc01_S hm01
          have := sc.ctx.hw_eq c; have := hall2 c; dsimp only [C2.m] at this; split_ifs at hbon <;> omega
        · have hc01_M2 : c01 ∈ M2 := mFr ⟨mem_univ _, by have := sc.ctx.m_ge1 c01; omega⟩
          have hc01_notRA1 : c01 ∉ RA1 := fun h => sc.not_mem_S_of_mem_A (mF h).2 hc01_S
          have hM2eq : insert c01 RA1 = M2 := eq_of_subset_of_card_le
            (insert_subset hc01_M2 (fun x hx => hR_sub_M2 (mF hx).1))
            (by rw [card_insert_of_notMem hc01_notRA1, hM2_5]; change RA1.card = 4 at hd14; omega)
          have hcz1_notM2 : cz1 ∉ M2 := fun hM => by
            rw [← hM2eq] at hM; rcases mI hM with rfl | h'
            · exact (mF hcz1_mem).2.2 hc01_S
            · exact (mF hcz1_mem).2.1 (mF h').2
          have hw_cz1 : sc.ctx.w cz1 <= 4 := by
            have hm1 : sc.ctx.m cz1 = 1 := by have := sc.ctx.m_ge1 cz1; by_contra h; exact hcz1_notM2 (mFr ⟨mem_univ _, by omega⟩)
            have := sc.ctx.hw_eq cz1; dsimp only [C2.m] at hm1; omega
          have hav_cz1 : 6 <= sc.ctx.av y1 cz1 := by have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; omega
          have hne : c ≠ cz1 := fun h => (mF hcz1_mem).2.1 (h ▸ hv1A)
          have hAcz1_le2 : (sc.A cz1).card <= 2 := by
            have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hsw := sc.hswap y1 hv1P c cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv1A (by omega) (mF hcz1_mem).2.1
          have hAc1 : 1 <= (sc.A c).card := card_pos.mpr ⟨y1, hv1A⟩; omega
      · have := hav1_ge3 c hcR hv1A; omega
    have hkill_not2 : ∀ c ∈ R, y2 ∉ sc.A c -> (y0 ∈ sc.A c -> sc.dR R y0 + 1 <= sc.ctx.av y0 c) -> False := fun c hcR hv2n h0big => by
      have hsub01 : sc.A c ⊆ {y0, y1} := fun x hx => by
        rcases mI (hAc_sub3 c hx) with rfl | h'; exact mem_insert_self _ _
        rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
        rw [mS h''] at hx; exact absurd hx hv2n
      apply hstuck c hcR; intro b hb1 hble
      have hAc2 : (sc.A c).card <= 2 := (card_le_card hsub01).trans card_le_two
      by_cases hb1' : b = 1
      · subst hb1'
        have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hvA
          rcases mI (hsub01 hvA) with rfl | h'
          · have := h0big hvA; omega
          · rw [mS h'] at hvA ⊢; have := hav1_ge_d1 c hcR hvA; omega
        rw [hemp, card_empty]; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv
          rcases mI (hsub01 hvA) with rfl | h'; have := h0big hvA; omega; exact h'
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    have hd0_le3 : sc.dR R y0 <= 3 := by
      by_contra hgt3
      have hd04 : sc.dR R y0 = 4 := by omega
      have hRA0_sdiff : 2 <= (RA0 \ RA2).card := by
        have hsp := card_sdiff_add_card_inter RA0 RA2
        have hint : (RA0 ∩ RA2).card <= 2 := (card_le_card inter_subset_right).trans (by
          change sc.dR R y2 <= 2; have := sc.dR_le_need (R := R) hv2P; omega)
        change RA0.card = 4 at hd04; omega
      by_cases hex4 : ∃ c ∈ RA0, 2 <= (sc.A c).card /\ sc.ctx.av y0 c = 4
      · obtain ⟨cw, hcwRA0, hcw2, hcwav4⟩ := hex4
        have hAcz0_le2 : (sc.A cz0).card <= 2 := by
          have hsub : sc.A cz0 ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz0_mem).2.1 (h ▸ hx), sc.hAsub cz0 hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hav_cz0 : sc.ctx.av y0 cz0 <= 4 := by
          by_cases h0 : sc.ctx.av y0 cz0 = 0; omega
          have hne : cw ≠ cz0 := fun h => (mF hcz0_mem).2.1 (h ▸ (mF hcwRA0).2)
          have hsw := sc.hswap y0 hv0P cw cz0 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            (mF hcwRA0).2 (by omega) (mF hcz0_mem).2.1
          omega
        have ha_cz0 : sc.ctx.a cz0 = 2 := by
          have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0
          have := hall2 cz0; dsimp only [C2.m] at this; omega
        have hcz0_notRA0 : cz0 ∉ RA0 := fun h => (mF hcz0_mem).2.1 (mF h).2
        have hex_lt8 : ∃ c' ∈ RA0 \ RA2, sc.ctx.w c' <= 7 := by
          by_contra hall8; push Not at hall8
          obtain ⟨p2, hp2sub, hp2c⟩ := exists_subset_card_eq hRA0_sdiff
          have hcz0_notp2 : cz0 ∉ p2 := fun h => hcz0_notRA0 (mem_sdiff.mp (hp2sub h)).1
          let S3 := insert cz0 p2
          have hS3c : S3.card = 3 := by rw [card_insert_of_notMem hcz0_notp2, hp2c]
          have hS3a : ∀ c ∈ S3, sc.ctx.a c = 2 := fun c hc => by
            rcases mI hc with rfl | h'; exact ha_cz0
            have := hall8 c (hp2sub h'); have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; have := hall2 c
            dsimp only [C2.m] at this; omega
          have h1 : 6 <= ∑ c ∈ S3, sc.ctx.a c := by
            calc 6 = ∑ _c ∈ S3, 2 := by rw [sum_const, smul_eq_mul, hS3c]
              _ <= ∑ c ∈ S3, sc.ctx.a c := sum_le_sum fun c hc => (hS3a c hc).ge
          have hle := sum_le_univ_sum_of_nonneg (f := sc.ctx.a) (s := S3) (fun _ => Nat.zero_le _)
          have htot := sc.ctx.hsum_a; omega
        obtain ⟨c', hc'sd, hc'w7⟩ := hex_lt8
        have hc'R := (mF (mem_sdiff.mp hc'sd).1).1
        have hc'not2 : y2 ∉ sc.A c' := fun h => (mem_sdiff.mp hc'sd).2 (mFr ⟨hc'R, h⟩)
        exact hkill_not2 c' hc'R hc'not2 fun _ => by have := sc.ctx.av_ge_sub y0 c' (hnotS0 c'); omega
      · push Not at hex4
        obtain ⟨c', hc'sd⟩ := card_pos.mp (by omega : 0 < (RA0 \ RA2).card)
        have hc'RA0 := (mem_sdiff.mp hc'sd).1
        have hc'R := (mF hc'RA0).1; have hc'0A := (mF hc'RA0).2
        have hc'not2 : y2 ∉ sc.A c' := fun h => (mem_sdiff.mp hc'sd).2 (mFr ⟨hc'R, h⟩)
        by_cases hAc1 : (sc.A c').card = 1
        · apply hstuck c' hc'R; intro b hb1 hble; rw [hAc1] at hble
          have hb_eq : b = 1 := (by omega); subst hb_eq
          have hAeq : sc.A c' = {y0} := by
            obtain ⟨u, hu⟩ := card_eq_one.mp hAc1
            have : y0 = u := mS (hu ▸ hc'0A); exact hu.trans (by rw [this])
          rw [hAeq]; have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v c' + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; have := hav0_ge4 c' hc'R; omega
          rw [hemp, card_empty]; omega
        · have hAc2 : 2 <= (sc.A c').card := by have := card_pos.mpr ⟨y0, hc'0A⟩; omega
          have hne4 := hex4 c' hc'RA0 hAc2
          have hge4 := hav0_ge4 c' hc'R
          exact hkill_not2 c' hc'R hc'not2 fun _ => by omega
    have hR_sub_RA2 : R ⊆ RA2 := fun c hcR => by
      by_contra hnot2
      exact hkill_not2 c hcR (fun h => hnot2 (mFr ⟨hcR, h⟩)) (fun _ => by have := hav0_ge4 c hcR; omega)
    have hR_le2 : R.card <= 2 := (card_le_card hR_sub_RA2).trans (by change sc.dR R y2 <= 2; have := sc.dR_le_need (R := R) hv2P; omega)
    have hd0_le2 : sc.dR R y0 <= 2 := (card_le_card (filter_subset _ _)).trans hR_le2
    have hd1_le2 : sc.dR R y1 <= 2 := (card_le_card (filter_subset _ _)).trans hR_le2
    obtain ⟨c2g, hc2gR, hc2g2A, hc2gav⟩ := hgood2
    apply hstuck c2g hc2gR; intro b hb1 hble
    have hAc3 : (sc.A c2g).card <= 3 := (card_le_card (sc.hAsub c2g)).trans sc.ctx.P_card_bounds.2
    by_cases hb1' : b = 1
    · subst hb1'
      have hemp : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hvA
        rcases mI (hAc_sub3 c2g hvA) with rfl | h'; have := hav0_ge4 c2g hc2gR; omega
        rcases mI h' with rfl | h''; have := hav1_ge3 c2g hc2gR hvA; omega
        rw [mS h'']; omega
      rw [hemp, card_empty]; omega
    · by_cases hb2' : b = 2
      · subst hb2'
        have hsub : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 2) ⊆ {y2} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv
          rcases mI (hAc_sub3 c2g hvA) with rfl | h'; have := hav0_ge4 c2g hc2gR; omega
          rcases mI h' with rfl | h''; have := hav1_ge3 c2g hc2gR hvA; omega; exact h''
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · have hb3 : b = 3 := by omega
        subst hb3
        have hsub : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 3) ⊆ {y1, y2} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv
          rcases mI (hAc_sub3 c2g hvA) with rfl | h'; have := hav0_ge4 c2g hc2gR; omega; exact h'
        have := (card_le_card hsub).trans card_le_two; omega
  · -- REGIME B: ∃ cbig, 3 <= m cbig => M2.card <= 4!
    push Not at hall2
    obtain ⟨cbig, hcbig3⟩ := hall2
    have hcbig_M2 : cbig ∈ M2 := mFr ⟨mem_univ _, by omega⟩
    have hM2_le4 : M2.card <= 4 := by
      have h1 : 2 * (M2.card - 1) + 3 <= ∑ c ∈ M2, sc.ctx.m c := by
        conv_rhs => rw [← insert_erase hcbig_M2, sum_insert (notMem_erase _ _)]
        have hrest : 2 * (M2.erase cbig).card <= ∑ c ∈ M2.erase cbig, sc.ctx.m c := by
          calc 2 * (M2.erase cbig).card = ∑ _c ∈ M2.erase cbig, 2 := by simp [mul_comm]
            _ <= ∑ c ∈ M2.erase cbig, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_of_mem_erase hc)).2
        rw [card_erase_of_mem hcbig_M2] at hrest; have h3 : 3 <= sc.ctx.m cbig := by omega
        clear * - hrest h3; omega
      have h2 : 7 - M2.card <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
        have hcc : M2ᶜ.card = 7 - M2.card := by rw [card_compl, Fintype.card_fin]
        calc 7 - M2.card = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq
      have hposM : 1 <= M2.card := card_pos.mpr ⟨cbig, hcbig_M2⟩; clear * - h1 h2 hadd hsm hposM; omega
    have h3m3_false : ∀ S3 : Finset (Fin 7), S3.card = 3 -> (∀ c ∈ S3, 3 <= sc.ctx.m c) -> False := fun S3 hS3c hS3m => by
      have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
        calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
      have h2 : 4 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
        have hcc : S3ᶜ.card = 4 := by rw [card_compl, Fintype.card_fin, hS3c]
        calc 4 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
    by_cases hwit0 : ∃ cw ∈ R, y0 ∈ sc.A cw /\ 2 <= (sc.A cw).card /\ sc.ctx.av y0 cw <= sc.dR R y0
    · obtain ⟨cw, hcwR, hcw0A, hcw2, hcwav⟩ := hwit0
      have hAcz0_le2 : (sc.A cz0).card <= 2 := by
        have hsub : sc.A cz0 ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz0_mem).2.1 (h ▸ hx), sc.hAsub cz0 hx⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
      have hav_cz0 : sc.ctx.av y0 cz0 <= sc.dR R y0 := by
        by_cases h0 : sc.ctx.av y0 cz0 = 0; omega
        have hne : cw ≠ cz0 := fun h => (mF hcz0_mem).2.1 (h ▸ hcw0A)
        have hsw := sc.hswap y0 hv0P cw cz0 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hcw0A (by omega) (mF hcz0_mem).2.1
        omega
      have hcz0_M2 : cz0 ∈ M2 := mFr ⟨mem_univ _, by
        have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0
        dsimp only [C2.m]; omega⟩
      have hcz0_notRA0 : cz0 ∉ RA0 := fun h => (mF hcz0_mem).2.1 (mF h).2
      have hd0_le3 : sc.dR R y0 <= 3 := by
        have hle := (card_le_card (insert_subset hcz0_M2 (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1))).trans hM2_le4
        rw [card_insert_of_notMem hcz0_notRA0] at hle; change RA0.card <= 3; omega
      have hmcw3 : 3 <= sc.ctx.m cw := by
        have := sc.ctx.av_ge_sub y0 cw (hnotS0 cw); have := sc.ctx.hw_eq cw; have := sc.ctx.ha_le2 cw; dsimp only [C2.m]; omega
      have hmcz03 : 3 <= sc.ctx.m cz0 := by
        have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0; dsimp only [C2.m]; omega
      have hne_cw_cz0 : cw ≠ cz0 := fun h => (mF hcz0_mem).2.1 (h ▸ hcw0A)
      have hM2_le3 : M2.card <= 3 := by
        by_contra hgt3; have hM24 : M2.card = 4 := by omega
        have hpair_sub : ({cw, cz0} : Finset (Fin 7)) ⊆ M2 := fun x hx => by
          rcases mI hx with rfl | h'; exact hR_sub_M2 hcwR; rw [mS h']; exact hcz0_M2
        have h1 : 10 <= ∑ c ∈ M2, sc.ctx.m c := by
          rw [← sdiff_union_of_subset hpair_sub, sum_union disjoint_sdiff_self_left, sum_pair hne_cw_cz0]
          have hrest : 4 <= ∑ c ∈ M2 \ {cw, cz0}, sc.ctx.m c := by
            calc 4 = ∑ _c ∈ M2 \ {cw, cz0}, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hpair_sub, hM24, card_pair hne_cw_cz0]
              _ <= ∑ c ∈ M2 \ {cw, cz0}, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_sdiff.mp hc).1).2
          omega
        have h2 : 3 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
          have hcc : M2ᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hM24]
          calc 3 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
            _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
        have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
      have hex_cz2_out : ∃ cz2 ∈ Z2, cz2 ∉ M2 := by
        by_contra hall; push Not at hall
        have hdj2 : Disjoint RA2 Z2 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
        have hle := (card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hall)).trans hM2_le3
        rw [card_union_of_disjoint hdj2] at hle
        change sc.dR R y2 + Z2.card <= 3 at hle
        clear * - hle hd2_pos hZ2c hd2_hi; omega
      obtain ⟨cz2, hcz2Z, hcz2_notM2⟩ := hex_cz2_out
      have hw_cz2 : sc.ctx.w cz2 <= 4 := by
        have hm1 : sc.ctx.m cz2 = 1 := by have := sc.ctx.m_ge1 cz2; by_contra h; exact hcz2_notM2 (mFr ⟨mem_univ _, by omega⟩)
        have := sc.ctx.hw_eq cz2; dsimp only [C2.m] at hm1; omega
      have hav_cz2 : sc.ctx.d2 y2 - 4 <= sc.ctx.av y2 cz2 := by have := sc.ctx.av_ge_sub y2 cz2 (mF hcz2Z).2.2; omega
      have hAcz2_le2 : (sc.A cz2).card <= 2 := by
        have hsub : sc.A cz2 ⊆ sc.ctx.P.erase y2 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz2Z).2.1 (h ▸ hx), sc.hAsub cz2 hx⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
      have hav2_of_R : ∀ c ∈ R, y2 ∈ sc.A c ->
          (2 <= (sc.A c).card -> sc.ctx.d2 y2 - 4 <= sc.ctx.av y2 c) /\
          (sc.ctx.d2 y2 - 5 <= sc.ctx.av y2 c) := fun c hcR hv2A => by
        have hne : c ≠ cz2 := fun h => hcz2_notM2 (h ▸ hR_sub_M2 hcR)
        have hsw := sc.hswap y2 hv2P c cz2 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hv2A (by omega) (mF hcz2Z).2.1
        have hAc1 : 1 <= (sc.A c).card := card_pos.mpr ⟨y2, hv2A⟩
        exact ⟨fun h2 => by omega, by omega⟩
      have hpair_sub : ({cw, cz0} : Finset (Fin 7)) ⊆ M2 := fun x hx => by
        rcases mI hx with rfl | h'; exact hR_sub_M2 hcwR; rw [mS h']; exact hcz0_M2
      have hM2_ge2 : 2 <= M2.card := (by rw [card_pair hne_cw_cz0] : 2 = ({cw, cz0} : Finset (Fin 7)).card).trans_le (card_le_card hpair_sub)
      by_cases hM2_2 : M2.card = 2
      · have hM2eq : M2 = {cw, cz0} := eq_of_subset_of_card_le hpair_sub (by rw [card_pair hne_cw_cz0, hM2_2]) |>.symm
        have hRA0eq : RA0 = {cw} := by
          ext c; simp only [mem_singleton]; constructor
          · intro hc; rcases mI (hM2eq ▸ hR_sub_M2 (mF hc).1) with rfl | h'; rfl
            rw [mS h'] at hc; exact absurd (mF hc).2 (mF hcz0_mem).2.1
          · rintro rfl; exact mFr ⟨hcwR, hcw0A⟩
        have hd01 : sc.dR R y0 = 1 := by change RA0.card = 1; rw [hRA0eq, card_singleton]
        by_cases hcz0R : cz0 ∈ R
        · -- R = {cw, cz0}, v0 ∉ A cz0 => A cz0 ⊆ {v1, v2}!
          have hsubR : ({cw, cz0} : Finset (Fin 7)) ⊆ R := fun x hx => by
            rcases mI hx with rfl | h'; exact hcwR; rw [mS h']; exact hcz0R
          have hReq : R = {cw, cz0} := eq_of_subset_of_card_le (hM2eq ▸ hR_sub_M2) (card_le_card hsubR)
          have hd2_le_need : sc.dR R y2 <= sc.ctx.d2 y2 - 6 := by have := sc.dR_le_need (R := R) hv2P; omega
          have hsub12 : sc.A cz0 ⊆ {y1, y2} := fun x hx => by
            rcases mI (hAc_sub3 cz0 hx) with rfl | h'; exact absurd hx (mF hcz0_mem).2.1; exact h'
          have hv1_cz0 : y1 ∈ sc.A cz0 /\ sc.ctx.av y1 cz0 < sc.dR R y1 := by
            by_contra hno; push Not at hno
            apply hstuck cz0 hcz0R; intro b hb1 hble
            have hAc2 : (sc.A cz0).card <= 2 := (card_le_card hsub12).trans card_le_two
            by_cases hb1' : b = 1
            · subst hb1'
              have hemp : ((sc.A cz0).filter fun v => sc.ctx.av v cz0 + 1 < sc.dR R v + 1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v hvA
                rcases mI (hsub12 hvA) with rfl | h'; have := hno hvA; omega
                rw [mS h'] at hvA ⊢
                have h2 := (hav2_of_R cz0 hcz0R hvA).2
                clear * - h2 hd2_le_need; omega
              rw [hemp, card_empty]; omega
            · have hb2 : b = 2 := by omega
              subst hb2
              have hsub : ((sc.A cz0).filter fun v => sc.ctx.av v cz0 + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
                obtain ⟨hvA, hlt⟩ := mF hv
                rcases mI (hsub12 hvA) with rfl | h'; exact mem_singleton_self _
                rw [mS h'] at hvA hlt
                have h1 := (hav2_of_R cz0 hcz0R hvA).1 (by omega)
                clear * - h1 hlt hd2_le_need hd2_lo; omega
              have := (card_le_card hsub).trans (by rw [card_singleton]); omega
          have hd1_le2 : sc.dR R y1 <= 2 := (card_le_card (filter_subset _ _)).trans (by rw [hReq, card_pair hne_cw_cz0])
          have hd1_eq2 : sc.dR R y1 = 2 := by have := sc.hAval cz0 y1 hv1_cz0.1; omega
          have hRA1_eq : RA1 = R := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hReq, card_pair hne_cw_cz0]; change 2 <= sc.dR R y1; omega)
          have hcz1_notM2 : cz1 ∉ M2 := fun hM => by
            have hm : cz1 ∈ RA1 := by rw [hRA1_eq, hReq, ← hM2eq]; exact hM
            exact (mF hcz1_mem).2.1 (mF hm).2
          have hw_cz1 : sc.ctx.w cz1 <= 4 := by
            have hm1 : sc.ctx.m cz1 = 1 := by have := sc.ctx.m_ge1 cz1; by_contra h; exact hcz1_notM2 (mFr ⟨mem_univ _, by omega⟩)
            have := sc.ctx.hw_eq cz1; dsimp only [C2.m] at hm1; omega
          have hav_cz1 : 6 <= sc.ctx.av y1 cz1 := by have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; omega
          have hne : cz0 ≠ cz1 := fun h => hcz1_notM2 (h ▸ hcz0_M2)
          have hAcz1_le2 : (sc.A cz1).card <= 2 := by
            have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hsw := sc.hswap y1 hv1P cz0 cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv1_cz0.1 (by omega) (mF hcz1_mem).2.1
          have hAc1 : 1 <= (sc.A cz0).card := card_pos.mpr ⟨y1, hv1_cz0.1⟩; omega
        · -- cz0 ∉ R => R = {cw}, d0 = d2 = 1, v2 ∈ A cw has av v2 cw >= 3 (never fails b=1,2,3)!
          have hReq : R = {cw} := by
            ext c; simp only [mem_singleton]; constructor
            · intro hcR; rcases mI (hM2eq ▸ hR_sub_M2 hcR) with rfl | h'; rfl
              rw [mS h'] at hcR; exact absurd hcR hcz0R
            · rintro rfl; exact hcwR
          have hd2_1 : sc.dR R y2 = 1 := by
            have hle : sc.dR R y2 <= R.card := card_le_card (filter_subset _ _)
            have hRc : R.card = 1 := by rw [hReq, card_singleton]
            omega
          have hv2_cw : y2 ∈ sc.A cw := by
            obtain ⟨c, hc⟩ := card_pos.mp (show 0 < RA2.card by change 0 < sc.dR R y2; omega)
            have : c = cw := mS (hReq ▸ (mF hc).1)
            exact this ▸ (mF hc).2
          have hav2_cw : 3 <= sc.ctx.av y2 cw := by have := (hav2_of_R cw hcwR hv2_cw).1 hcw2; omega
          have hv1_cw : y1 ∈ sc.A cw /\ sc.ctx.av y1 cw = 1 := by
            by_contra hno; push Not at hno
            apply hstuck cw hcwR; intro b hb1 hble
            have hAc3 : (sc.A cw).card <= 3 := (card_le_card (sc.hAsub cw)).trans sc.ctx.P_card_bounds.2
            have hd1_le1 : sc.dR R y1 <= 1 := (card_le_card (filter_subset _ _)).trans (by rw [hReq, card_singleton])
            by_cases hb1' : b = 1
            · subst hb1'
              have hemp : ((sc.A cw).filter fun v => sc.ctx.av v cw + 1 < sc.dR R v + 1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v hvA
                rcases mI (hAc_sub3 cw hvA) with rfl | h'; have := sc.hAval cw v hvA; omega
                rcases mI h' with rfl | h''; have := sc.hAval cw v hvA; omega
                rw [mS h'']; omega
              rw [hemp, card_empty]; omega
            · by_cases hb2' : b = 2
              · subst hb2'
                have hsub : ((sc.A cw).filter fun v => sc.ctx.av v cw + 1 < sc.dR R v + 2) ⊆ {y0} := fun v hv => by
                  obtain ⟨hvA, hlt⟩ := mF hv
                  rcases mI (hAc_sub3 cw hvA) with rfl | h'; exact mem_singleton_self _
                  rcases mI h' with rfl | h''
                  · have := hno hvA; have := sc.hAval cw v hvA; omega
                  · rw [mS h''] at hlt; omega
                have := (card_le_card hsub).trans (by rw [card_singleton]); omega
              · have hb3 : b = 3 := by omega
                subst hb3
                have hsub : ((sc.A cw).filter fun v => sc.ctx.av v cw + 1 < sc.dR R v + 3) ⊆ {y0, y1} := fun v hv => by
                  obtain ⟨hvA, hlt⟩ := mF hv
                  rcases mI (hAc_sub3 cw hvA) with rfl | h'; exact mem_insert_self _ _
                  rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
                  rw [mS h''] at hlt; omega
                have := (card_le_card hsub).trans card_le_two; omega
          have hAcz1_le2 : (sc.A cz1).card <= 2 := by
            have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hav_cz1 : sc.ctx.av y1 cz1 <= 1 := by
            by_cases h0 : sc.ctx.av y1 cz1 = 0; omega
            have hne : cw ≠ cz1 := fun h => (mF hcz1_mem).2.1 (h ▸ hv1_cw.1)
            have hsw := sc.hswap y1 hv1P cw cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
              hv1_cw.1 (by omega) (mF hcz1_mem).2.1
            omega
          have hcz1_M2 : cz1 ∈ M2 := mFr ⟨mem_univ _, by
            have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; have := sc.ctx.hw_eq cz1; have := sc.ctx.ha_le2 cz1
            dsimp only [C2.m]; omega⟩
          have hcz1_eq_cz0 : cz1 = cz0 := by
            rcases mI (hM2eq ▸ hcz1_M2) with h1 | h2
            · exfalso; exact (mF hcz1_mem).2.1 (h1 ▸ hv1_cw.1)
            · exact mS h2
          have hc01_notM2 : c01 ∉ M2 := fun hM => by
            rcases mI (hM2eq ▸ hM) with rfl | h'
            · exact sc.not_mem_S_of_mem_A hv1_cw.1 hc01_S
            · rw [mS h'] at hc01_S; exact (mF hcz1_mem).2.2 (hcz1_eq_cz0.symm ▸ hc01_S)
          have hm01 : sc.ctx.m c01 = 1 := by
            have := sc.ctx.m_ge1 c01; by_contra h; exact hc01_notM2 (mFr ⟨mem_univ _, by omega⟩)
          have hb01 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc01_S
          have hw01 : sc.ctx.w c01 = 3 := by have := sc.ctx.hw_eq c01; dsimp only [C2.m] at hm01; omega
          have hmcw4 : 4 <= sc.ctx.m cw := by
            have hbon := sc.ctx.av_ge_bonus_single y1 cw c01 (sc.not_mem_S_of_mem_A hv1_cw.1) hc01_S hm01
            have := sc.ctx.hw_eq cw; have := sc.ctx.ha_le2 cw; dsimp only [C2.m]; split_ifs at hbon <;> omega
          have hmcz04 : 4 <= sc.ctx.m cz0 := by
            have hbon := sc.ctx.av_ge_bonus_single y1 cz0 c01 (hcz1_eq_cz0 ▸ (mF hcz1_mem).2.2) hc01_S hm01
            have hav1' : sc.ctx.av y1 cz0 <= 1 := hcz1_eq_cz0 ▸ hav_cz1
            have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0; dsimp only [C2.m]; split_ifs at hbon <;> omega
          have h1 : 8 <= ∑ c ∈ M2, sc.ctx.m c := by rw [hM2eq, sum_pair hne_cw_cz0]; omega
          have h2 : 5 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
            have hcc : M2ᶜ.card = 5 := by rw [card_compl, Fintype.card_fin, hM2_2]
            calc 5 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
              _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
          have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
      · -- M2.card = 3: M2 = {cw, cz0, c2} with m cw = 3, m cz0 = 3, m c2 = 2!
        have hM2_3 : M2.card = 3 := by omega
        have hsd1 : (M2 \ {cw, cz0}).card = 1 := by rw [card_sdiff_of_subset hpair_sub, hM2_3, card_pair hne_cw_cz0]
        obtain ⟨j2, hc2_eq⟩ := card_eq_one.mp hsd1
        have hc2_sd : j2 ∈ M2 \ {cw, cz0} := hc2_eq ▸ mem_singleton_self j2
        have hc2_M2 := (mem_sdiff.mp hc2_sd).1; have hc2_ni := (mem_sdiff.mp hc2_sd).2
        have hM2eq : M2 = insert j2 {cw, cz0} := by
          ext c; simp only [mem_insert, mem_singleton]; constructor
          · intro hcM; by_cases h : c ∈ ({cw, cz0} : Finset (Fin 7))
            · rcases mI h with rfl | h'; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (mS h'))
            · exact Or.inl (mS (hc2_eq ▸ mem_sdiff.mpr ⟨hcM, h⟩))
          · rintro (rfl | rfl | rfl); exact hc2_M2; exact hR_sub_M2 hcwR; exact hcz0_M2
        have hm_ex : sc.ctx.m cw = 3 /\ sc.ctx.m cz0 = 3 /\ sc.ctx.m j2 = 2 := by
          have h1 : sc.ctx.m j2 + sc.ctx.m cw + sc.ctx.m cz0 = ∑ c ∈ M2, sc.ctx.m c := by
            rw [hM2eq, sum_insert hc2_ni, sum_pair hne_cw_cz0]; omega
          have h2 : 4 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
            have hcc : M2ᶜ.card = 4 := by rw [card_compl, Fintype.card_fin, hM2_3]
            calc 4 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
              _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
          have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq
          have hm2 := (mF hc2_M2).2
          clear * - h1 h2 hadd hsm hmcw3 hmcz03 hm2; omega
        have hRA0_sub : RA0 ⊆ {cw, j2} := fun c hc => by
          have hcM := hR_sub_M2 (mF hc).1; rw [hM2eq] at hcM
          rcases mI hcM with rfl | h'; exact mem_insert_of_mem (mem_singleton_self _)
          rcases mI h' with rfl | h''; exact mem_insert_self _ _
          rw [mS h''] at hc; exact absurd (mF hc).2 (mF hcz0_mem).2.1
        have hd0_pos : 1 <= sc.dR R y0 := sc.dR_pos_of_mem hcwR hcw0A
        have hd0_le2 : sc.dR R y0 <= 2 := (card_le_card hRA0_sub).trans card_le_two
        have hd0_eq2 : sc.dR R y0 = 2 := by
          by_contra hne2; have hd01 : sc.dR R y0 = 1 := by omega
          have hp := sc.ctx.av_add_av_ge y0 hne_cw_cz0 (hnotS0 cw) (hnotS0 cz0)
          rw [hd0, hm_ex.1, hm_ex.2.1] at hp; omega
        have hc2_RA0 : j2 ∈ RA0 := by
          by_contra hni
          have hsub : RA0 ⊆ {cw} := fun c hc => by
            rcases mI (hRA0_sub hc) with rfl | h'; exact mem_singleton_self _
            rw [mS h'] at hc; exact absurd hc hni
          have := (card_le_card hsub).trans (by rw [card_singleton]); change RA0.card = 2 at hd0_eq2; omega
        have hc2R := (mF hc2_RA0).1; have hc2_0A := (mF hc2_RA0).2
        have hw_c2_le8 : sc.ctx.w j2 <= 8 := by
          have := sc.ctx.hw_eq j2; have := sc.ctx.ha_le2 j2; have := hm_ex.2.2; dsimp only [C2.m] at this; omega
        have hav0_c2 : 4 <= sc.ctx.av y0 j2 := by have := sc.ctx.av_ge_sub y0 j2 (hnotS0 j2); omega
        have hv1_c2 : y1 ∈ sc.A j2 /\ sc.ctx.av y1 j2 < sc.dR R y1 := by
          by_contra hno; push Not at hno
          have hd2_le_need : sc.dR R y2 <= sc.ctx.d2 y2 - 6 := by have := sc.dR_le_need (R := R) hv2P; omega
          apply hstuck j2 hc2R; intro b hb1 hble
          have hAc3 : (sc.A j2).card <= 3 := (card_le_card (sc.hAsub j2)).trans sc.ctx.P_card_bounds.2
          by_cases hb1' : b = 1
          · subst hb1'
            have hemp : ((sc.A j2).filter fun v => sc.ctx.av v j2 + 1 < sc.dR R v + 1) = ∅ := by
              rw [filter_eq_empty_iff]; intro v hvA
              rcases mI (hAc_sub3 j2 hvA) with rfl | h'; omega
              rcases mI h' with rfl | h''; have := hno hvA; omega
              rw [mS h''] at hvA ⊢
              have h2 := (hav2_of_R j2 hc2R hvA).2; clear * - h2 hd2_le_need; omega
            rw [hemp, card_empty]; omega
          · by_cases hb2' : b = 2
            · subst hb2'
              have hsub : ((sc.A j2).filter fun v => sc.ctx.av v j2 + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
                obtain ⟨hvA, hlt⟩ := mF hv
                rcases mI (hAc_sub3 j2 hvA) with rfl | h'; omega
                rcases mI h' with rfl | h''; exact mem_singleton_self _
                rw [mS h''] at hvA hlt
                have h1 := (hav2_of_R j2 hc2R hvA).1 (by omega); clear * - h1 hlt hd2_le_need hd2_lo; omega
              have := (card_le_card hsub).trans (by rw [card_singleton]); omega
            · have hb3 : b = 3 := by omega
              subst hb3
              have hsub : ((sc.A j2).filter fun v => sc.ctx.av v j2 + 1 < sc.dR R v + 3) ⊆ {y1} := fun v hv => by
                obtain ⟨hvA, hlt⟩ := mF hv
                rcases mI (hAc_sub3 j2 hvA) with rfl | h'; omega
                rcases mI h' with rfl | h''; exact mem_singleton_self _
                rw [mS h''] at hvA hlt
                have h1 := (hav2_of_R j2 hc2R hvA).1 (by omega); clear * - h1 hlt hd2_le_need hd2_lo; omega
              have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        have hav1_c2_ge2 : 2 <= sc.ctx.av y1 j2 := by have := sc.ctx.av_ge_sub y1 j2 (sc.not_mem_S_of_mem_A hv1_c2.1); omega
        have hd1_le3 : sc.dR R y1 <= 3 := (card_le_card (filter_subset _ _)).trans ((card_le_card hR_sub_M2).trans (by omega))
        have hd1_eq3 : sc.dR R y1 = 3 := by omega
        have hRA1_eq : RA1 = M2 := eq_of_subset_of_card_le (fun c hc => hR_sub_M2 (mF hc).1) (by rw [hM2_3]; change 3 <= sc.dR R y1; omega)
        have hcz1_notM2 : cz1 ∉ M2 := fun hM => (mF hcz1_mem).2.1 (mF (by rw [hRA1_eq]; exact hM : cz1 ∈ RA1)).2
        have hw_cz1 : sc.ctx.w cz1 <= 4 := by
          have hm1 : sc.ctx.m cz1 = 1 := by have := sc.ctx.m_ge1 cz1; by_contra h; exact hcz1_notM2 (mFr ⟨mem_univ _, by omega⟩)
          have := sc.ctx.hw_eq cz1; dsimp only [C2.m] at hm1; omega
        have hav_cz1 : 6 <= sc.ctx.av y1 cz1 := by have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; omega
        have hne : j2 ≠ cz1 := fun h => hcz1_notM2 (h ▸ hc2_M2)
        have hAcz1_le2 : (sc.A cz1).card <= 2 := by
          have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hsw := sc.hswap y1 hv1P j2 cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hv1_c2.1 (by omega) (mF hcz1_mem).2.1
        have hAc2 : 2 <= (sc.A j2).card := (by rw [card_pair h01] : 2 = ({y0, y1} : B13).card).trans_le (card_le_card fun x hx => by
          rcases mI hx with rfl | h'; exact hc2_0A; rw [mS h']; exact hv1_c2.1)
        omega
    · -- Subcase B-nowit: ∀ c ∈ RA0, 2 <= |A c| -> d0 + 1 <= av v0 c!
      push Not at hwit0
      have hd1_pos : 1 <= sc.dR R y1 := by
        by_contra h0
        obtain ⟨c2g, hc2gR, hc2g2A, hc2gav⟩ := hgood2
        have hnot1 : y1 ∉ sc.A c2g := fun hA => by have := sc.dR_pos_of_mem hc2gR hA; omega
        have hsub02 : sc.A c2g ⊆ {y0, y2} := fun x hx => by
          rcases mI (hAc_sub3 c2g hx) with rfl | h'; exact mem_insert_self _ _
          rcases mI h' with rfl | h''; exact absurd hx hnot1; exact mem_insert_of_mem h''
        have h0A : y0 ∈ sc.A c2g := by
          by_contra hnot0; apply hstuck c2g hc2gR; intro b hb1 hble
          have hAeq : sc.A c2g = {y2} := by
            ext x; simp only [mem_singleton]; constructor
            · intro hx; rcases mI (hsub02 hx) with rfl | h'; exact absurd hx hnot0; exact mS h'
            · rintro rfl; exact hc2g2A
          rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq; rw [hAeq]
          have hemp : ({y2} : B13).filter (fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
          rw [hemp, card_empty]; omega
        have hAeq : sc.A c2g = {y0, y2} := eq_of_subset_of_card_le hsub02 (card_le_card fun x hx => by
          rcases mI hx with rfl | h'; exact h0A; rw [mS h']; exact hc2g2A)
        have hav0 : sc.dR R y0 + 1 <= sc.ctx.av y0 c2g := by have := hwit0 c2g hc2gR h0A (by rw [hAeq, card_pair h02]); omega
        apply hstuck c2g hc2gR; intro b hb1 hble; rw [hAeq, card_pair h02] at hble
        by_cases hb1' : b = 1
        · subst hb1'; rw [hAeq]
          have hemp : ({y0, y2} : B13).filter (fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hv; rcases mI hv with rfl | h'; omega; rw [mS h']; omega
          rw [hemp, card_empty]; omega
        · have hb2 : b = 2 := by omega
          subst hb2
          have hsub : ((sc.A c2g).filter fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 2) ⊆ {y2} := fun v hv => by
            obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
            rcases mI hvA with rfl | h'; omega; exact h'
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      obtain ⟨c1g, hc1gR, hc1g1A, hc1gav⟩ := hgood1 hd1_pos
      have hc1g_char : y2 ∈ sc.A c1g /\ 2 <= (sc.A c1g).card /\
          (sc.ctx.av y2 c1g <= sc.dR R y2 \/
           (sc.A c1g = {y0, y1, y2} /\ sc.ctx.av y0 c1g = sc.dR R y0 + 1 /\
            sc.ctx.av y1 c1g <= sc.dR R y1 + 1 /\ sc.ctx.av y2 c1g = sc.dR R y2 + 1)) := by
        have hv2A : y2 ∈ sc.A c1g := by
          by_contra hnot2
          have hsub01 : sc.A c1g ⊆ {y0, y1} := fun x hx => by
            rcases mI (hAc_sub3 c1g hx) with rfl | h'; exact mem_insert_self _ _
            rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
            rw [mS h''] at hx; exact absurd hx hnot2
          by_cases h0A : y0 ∈ sc.A c1g
          · have hAeq : sc.A c1g = {y0, y1} := eq_of_subset_of_card_le hsub01 (card_le_card fun x hx => by
              rcases mI hx with rfl | h'; exact h0A; rw [mS h']; exact hc1g1A)
            have hav0 : sc.dR R y0 + 1 <= sc.ctx.av y0 c1g := by have := hwit0 c1g hc1gR h0A (by rw [hAeq, card_pair h01]); omega
            apply hstuck c1g hc1gR; intro b hb1 hble; rw [hAeq, card_pair h01] at hble
            by_cases hb1' : b = 1
            · subst hb1'; rw [hAeq]
              have hemp : ({y0, y1} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v hv; rcases mI hv with rfl | h'; omega; rw [mS h']; omega
              rw [hemp, card_empty]; omega
            · have hb2 : b = 2 := by omega
              subst hb2
              have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
                obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
                rcases mI hvA with rfl | h'; omega; exact h'
              have := (card_le_card hsub).trans (by rw [card_singleton]); omega
          · apply hstuck c1g hc1gR; intro b hb1 hble
            have hAeq : sc.A c1g = {y1} := by
              ext x; simp only [mem_singleton]; constructor
              · intro hx; rcases mI (hsub01 hx) with rfl | h'; exact absurd hx h0A; exact mS h'
              · rintro rfl; exact hc1g1A
            rw [hAeq, card_singleton] at hble; have hb_eq : b = 1 := (by omega); subst hb_eq; rw [hAeq]
            have hemp : ({y1} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
              rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
            rw [hemp, card_empty]; omega
        have hAc2 : 2 <= (sc.A c1g).card := (by rw [card_pair h12] : 2 = ({y1, y2} : B13).card).trans_le (card_le_card fun x hx => by
          rcases mI hx with rfl | h'; exact hc1g1A; rw [mS h']; exact hv2A)
        refine ⟨hv2A, hAc2, ?_⟩
        by_cases hav2le : sc.ctx.av y2 c1g <= sc.dR R y2
        · exact Or.inl hav2le
        · right
          have h0A : y0 ∈ sc.A c1g := by
            by_contra hnot0
            have hAeq : sc.A c1g = {y1, y2} := eq_of_subset_of_card_le
              (fun x hx => by rcases mI (hAc_sub3 c1g hx) with rfl | h'; exact absurd hx hnot0; exact h')
              (by rw [card_pair h12]; exact hAc2)
            apply hstuck c1g hc1gR; intro b hb1 hble; rw [hAeq, card_pair h12] at hble
            by_cases hb1' : b = 1
            · subst hb1'; rw [hAeq]
              have hemp : ({y1, y2} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v hv; rcases mI hv with rfl | h'; omega; rw [mS h']; omega
              rw [hemp, card_empty]; omega
            · have hb2 : b = 2 := by omega
              subst hb2
              have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
                obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
                rcases mI hvA with rfl | h'; exact mem_singleton_self _; rw [mS h'] at hlt; omega
              have := (card_le_card hsub).trans (by rw [card_singleton]); omega
          have hAeq : sc.A c1g = {y0, y1, y2} := eq_of_subset_of_card_le (hAc_sub3 c1g) (card_le_card fun x hx => by
            rcases mI hx with rfl | h'; exact h0A
            rcases mI h' with rfl | h''; exact hc1g1A; rw [mS h'']; exact hv2A)
          have hAc3 : (sc.A c1g).card = 3 := by rw [hAeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
          have hav0 : sc.dR R y0 + 1 <= sc.ctx.av y0 c1g := by have := hwit0 c1g hc1gR h0A (by omega); omega
          have hfail := hstuck c1g hc1gR; dsimp only [CL] at hfail; push Not at hfail
          obtain ⟨b, hb1, hble, hbad⟩ := hfail
          have hb3 : b = 3 := by
            by_contra hne3
            by_cases hb1' : b = 1
            · subst hb1'; rw [hAeq] at hbad
              have hemp : ({y0, y1, y2} : B13).filter (fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
                rw [filter_eq_empty_iff]; intro v hv
                rcases mI hv with rfl | h'; omega
                rcases mI h' with rfl | h''; omega; rw [mS h'']; omega
              rw [hemp, card_empty] at hbad; omega
            · have hb2 : b = 2 := by omega
              subst hb2
              have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
                obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
                rcases mI hvA with rfl | h'; omega
                rcases mI h' with rfl | h''; exact mem_singleton_self _; rw [mS h''] at hlt; omega
              have := (card_le_card hsub).trans (by rw [card_singleton]); omega
          subst hb3
          have heq : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3) = sc.A c1g :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have h0m : y0 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact h0A
          have h1m : y1 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hc1g1A
          have h2m : y2 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hv2A
          have := (mF h0m).2; have := (mF h1m).2; have := (mF h2m).2
          exact ⟨hAeq, by omega, by omega, by omega⟩
      rcases hc1g_char.2.2 with hav2_le | ⟨hAeq, hav0_eq, _, hav2_eq⟩
      · -- av v2 c1g <= d2 => RA2 ∪ Z2 ⊆ M2 (card <= 4) => d2 = 1, d2 v2 = 8, 3 colors of m >= 3!
        have hZ2_av : ∀ cz ∈ Z2, sc.ctx.av y2 cz <= sc.dR R y2 := fun cz hcz => by
          have hnotA := (mF hcz).2.1
          by_cases h0 : sc.ctx.av y2 cz = 0; omega
          have hne : c1g ≠ cz := fun h => hnotA (h ▸ hc1g_char.1)
          have hAcz_le2 : (sc.A cz).card <= 2 := by
            have hsub : sc.A cz ⊆ sc.ctx.P.erase y2 := fun x hx => mem_erase.mpr ⟨fun h => hnotA (h ▸ hx), sc.hAsub cz hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hsw := sc.hswap y2 hv2P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hc1g_char.1 (by omega) hnotA
          have := hc1g_char.2.1; omega
        have hZ2_sub_M2 : Z2 ⊆ M2 := fun cz hcz => mFr ⟨mem_univ _, by
          have h1 := hZ2_av cz hcz; have h2 := sc.ctx.av_ge_sub y2 cz (mF hcz).2.2
          have h3 := sc.dR_le_need (R := R) hv2P; have h4 := sc.ctx.hw_eq cz; have h5 := sc.ctx.ha_le2 cz
          dsimp only [C2.m]; clear * - h1 h2 h3 h4 h5 hneed2 hd2_lo; omega⟩
        have hdj2 : Disjoint RA2 Z2 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
        have hle4 := (card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)).trans hM2_le4
        rw [card_union_of_disjoint hdj2] at hle4
        have hle4' : sc.dR R y2 + Z2.card <= 4 := hle4
        have hd2_1 : sc.dR R y2 = 1 := by clear * - hle4' hd2_pos hZ2c hd2_hi; omega
        have hZ2_3 : Z2.card = 3 := by clear * - hle4' hd2_pos hZ2c hd2_hi; omega
        have hd2v2_8 : sc.ctx.d2 y2 = 8 := by clear * - hZ2_3 hZ2c hd2_hi; omega
        have hc1g_notZ2 : c1g ∉ Z2 := fun h => (mF h).2.1 hc1g_char.1
        let S4 := insert c1g Z2
        have hS4c : S4.card = 4 := by rw [card_insert_of_notMem hc1g_notZ2, hZ2_3]
        let S4_le2 := S4.filter fun c => sc.ctx.m c <= 2
        have hle1 : S4_le2.card <= 1 := by
          by_contra hgt1
          obtain ⟨p2, hp2sub, hp2c⟩ := exists_subset_card_eq (by omega : 2 <= S4_le2.card)
          obtain ⟨a₁, a₂, ha12, hp2eq⟩ := card_eq_two.mp hp2c
          have ha1 := mF (hp2sub (hp2eq ▸ mem_insert_self _ _))
          have ha2 := mF (hp2sub (hp2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
          have hav1 : sc.ctx.av y2 a₁ <= 1 := by rcases mI ha1.1 with rfl | h'; omega; have := hZ2_av a₁ h'; omega
          have hav2 : sc.ctx.av y2 a₂ <= 1 := by rcases mI ha2.1 with rfl | h'; omega; have := hZ2_av a₂ h'; omega
          have hnS1 : y2 ∉ sc.ctx.S a₁ := by rcases mI ha1.1 with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g_char.1; exact (mF h').2.2
          have hnS2 : y2 ∉ sc.ctx.S a₂ := by rcases mI ha2.1 with rfl | h'; exact sc.not_mem_S_of_mem_A hc1g_char.1; exact (mF h').2.2
          have hp := sc.ctx.av_add_av_ge y2 ha12 hnS1 hnS2
          have hmul : sc.ctx.m a₁ * sc.ctx.m a₂ <= 4 := Nat.mul_le_mul ha1.2 ha2.2
          omega
        let S4_ge3 := S4.filter fun c => 3 <= sc.ctx.m c
        have hsp := card_filter_add_card_filter_not (s := S4) (p := fun c => sc.ctx.m c <= 2)
        have hge3_c : 3 <= S4_ge3.card := by
          have heq : S4.filter (fun c => ¬ sc.ctx.m c <= 2) = S4_ge3 := by
            ext c; simp only [S4_ge3, mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          rw [heq, hS4c] at hsp; change S4_le2.card + S4_ge3.card = 4 at hsp; omega
        obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hge3_c
        exact h3m3_false S3 hS3c fun c hc => (mF (hS3sub hc)).2
      · -- A c1g = {v0,v1,v2}, av v0 c1g = d0 + 1, av v2 c1g = d2 + 1!
        have hAc3 : (sc.A c1g).card = 3 := by rw [hAeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
        have hv0_c1g : y0 ∈ sc.A c1g := hAeq ▸ by simp
        have hZ2_sub_M2 : Z2 ⊆ M2 := fun cz2 hcz2 => by
          by_contra hnotM
          have hw_cz2 : sc.ctx.w cz2 <= 4 := by
            have hm1 : sc.ctx.m cz2 = 1 := by have := sc.ctx.m_ge1 cz2; by_contra h; exact hnotM (mFr ⟨mem_univ _, by omega⟩)
            have := sc.ctx.hw_eq cz2; dsimp only [C2.m] at hm1; omega
          have hav_cz2 : sc.ctx.d2 y2 - 4 <= sc.ctx.av y2 cz2 := by have := sc.ctx.av_ge_sub y2 cz2 (mF hcz2).2.2; omega
          have hne : c1g ≠ cz2 := fun h => hnotM (h ▸ hR_sub_M2 hc1gR)
          have hAcz2_le2 : (sc.A cz2).card <= 2 := by
            have hsub : sc.A cz2 ⊆ sc.ctx.P.erase y2 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz2).2.1 (h ▸ hx), sc.hAsub cz2 hx⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
          have hsw := sc.hswap y2 hv2P c1g cz2 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hc1g_char.1 (by omega) (mF hcz2).2.1
          have hle_n := sc.dR_le_need (R := R) hv2P
          clear * - hsw hAc3 hAcz2_le2 hav_cz2 hav2_eq hle_n hneed2 hd2_lo; omega
        have hdj2 : Disjoint RA2 Z2 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
        have hle4 := (card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)).trans hM2_le4
        rw [card_union_of_disjoint hdj2] at hle4
        have hle4' : sc.dR R y2 + Z2.card <= 4 := hle4
        have hleM : sc.dR R y2 + Z2.card <= M2.card := by
          have := card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)
          rw [card_union_of_disjoint hdj2] at this; exact this
        have hd2_1 : sc.dR R y2 = 1 := by clear * - hle4' hd2_pos hZ2c hd2_hi; omega
        have hZ2_3 : Z2.card = 3 := by clear * - hle4' hd2_pos hZ2c hd2_hi; omega
        have hM2_4 : M2.card = 4 := by clear * - hleM hM2_le4 hd2_1 hZ2_3; omega
        have hM2_eq : RA2 ∪ Z2 = M2 := eq_of_subset_of_card_le
          (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)
          (by rw [card_union_of_disjoint hdj2, hM2_4, hZ2_3]; change 4 <= sc.dR R y2 + 3; omega)
        have hAcz0_le2 : (sc.A cz0).card <= 2 := by
          have hsub : sc.A cz0 ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz0_mem).2.1 (h ▸ hx), sc.hAsub cz0 hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hav_cz0 : sc.ctx.av y0 cz0 <= sc.dR R y0 + 1 := by
          by_cases h0 : sc.ctx.av y0 cz0 = 0; omega
          have hne : c1g ≠ cz0 := fun h => (mF hcz0_mem).2.1 (h ▸ hv0_c1g)
          have hsw := sc.hswap y0 hv0P c1g cz0 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv0_c1g (by omega) (mF hcz0_mem).2.1
          omega
        have hcz0_M2 : cz0 ∈ M2 := mFr ⟨mem_univ _, by
          have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0
          dsimp only [C2.m]; omega⟩
        have hcz0_notRA0 : cz0 ∉ RA0 := fun h => (mF hcz0_mem).2.1 (mF h).2
        have hd0_le3 : sc.dR R y0 <= 3 := by
          have hle := (card_le_card (insert_subset hcz0_M2 (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1))).trans (by omega : M2.card <= 4)
          rw [card_insert_of_notMem hcz0_notRA0] at hle; change RA0.card <= 3; omega
        have huniq_cbig : ∀ c ∈ M2, c ≠ cbig -> sc.ctx.m c = 2 := fun c hcM hne => by
          by_contra hne2; have hm3 : 3 <= sc.ctx.m c := by have := (mF hcM).2; omega
          have hpair_sub : ({cbig, c} : Finset (Fin 7)) ⊆ M2 := fun x hx => by
            rcases mI hx with rfl | h'; exact hcbig_M2; rw [mS h']; exact hcM
          have h1 : 10 <= ∑ x ∈ M2, sc.ctx.m x := by
            rw [← sdiff_union_of_subset hpair_sub, sum_union disjoint_sdiff_self_left, sum_pair hne.symm]
            have hrest : 4 <= ∑ x ∈ M2 \ {cbig, c}, sc.ctx.m x := by
              calc 4 = ∑ _x ∈ M2 \ {cbig, c}, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hpair_sub, hM2_4, card_pair hne.symm]
                _ <= ∑ x ∈ M2 \ {cbig, c}, sc.ctx.m x := sum_le_sum fun x hx => (mF (mem_sdiff.mp hx).1).2
            omega
          have h2 : 3 <= ∑ x ∈ M2ᶜ, sc.ctx.m x := by
            have hcc : M2ᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hM2_4]
            calc 3 = ∑ _x ∈ M2ᶜ, 1 := by rw [← hcc]; simp
              _ <= ∑ x ∈ M2ᶜ, sc.ctx.m x := sum_le_sum fun x _ => sc.ctx.m_ge1 x
          have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
        have hd0_eq3 : sc.dR R y0 = 3 := by
          by_contra hne3
          have hmc1g3 : 3 <= sc.ctx.m c1g := by
            have := sc.ctx.av_ge_sub y0 c1g (hnotS0 c1g); have := sc.ctx.hw_eq c1g; have := sc.ctx.ha_le2 c1g; dsimp only [C2.m]; omega
          have hmcz03 : 3 <= sc.ctx.m cz0 := by
            have := sc.ctx.av_ge_sub y0 cz0 (hnotS0 cz0); have := sc.ctx.hw_eq cz0; have := sc.ctx.ha_le2 cz0; dsimp only [C2.m]; omega
          have hne : c1g ≠ cz0 := fun h => (mF hcz0_mem).2.1 (h ▸ hv0_c1g)
          by_cases h1 : c1g = cbig
          · have := huniq_cbig cz0 hcz0_M2 (h1 ▸ hne.symm); omega
          · have := huniq_cbig c1g (hR_sub_M2 hc1gR) h1; omega
        have hc1g_RA0 : c1g ∈ RA0 := mFr ⟨hc1gR, hv0_c1g⟩
        have her_card : (RA0.erase c1g).card = 2 := by rw [card_erase_of_mem hc1g_RA0]; change sc.dR R y0 - 1 = 2; omega
        have hex_c2 : ∃ j2 ∈ RA0.erase c1g, j2 ≠ cbig := by
          obtain ⟨a₁, a₂, ha12, heq⟩ := card_eq_two.mp her_card
          by_cases h : a₁ = cbig
          · exact ⟨a₂, heq ▸ mem_insert_of_mem (mem_singleton_self _), fun h2 => ha12 (h.trans h2.symm)⟩
          · exact ⟨a₁, heq ▸ mem_insert_self _ _, h⟩
        obtain ⟨j2, hc2er, hc2nebig⟩ := hex_c2
        have hc2_RA0 := (mem_erase.mp hc2er).2; have hc2_nec1g := (mem_erase.mp hc2er).1
        have hc2R := (mF hc2_RA0).1; have hc2_0A := (mF hc2_RA0).2
        have hmc2 : sc.ctx.m j2 = 2 := huniq_cbig j2 (hR_sub_M2 hc2R) hc2nebig
        have hw_c2_le8 : sc.ctx.w j2 <= 8 := by
          have := sc.ctx.hw_eq j2; have := sc.ctx.ha_le2 j2; dsimp only [C2.m] at hmc2; omega
        have hav0_c2 : 4 <= sc.ctx.av y0 j2 := by have := sc.ctx.av_ge_sub y0 j2 (hnotS0 j2); omega
        have hRA2_eq : RA2 = {c1g} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mFr ⟨hc1gR, hc1g_char.1⟩))
          (by rw [card_singleton]; change sc.dR R y2 <= 1; omega)).symm
        have hc2_not2A : y2 ∉ sc.A j2 := fun h => hc2_nec1g (mS (hRA2_eq ▸ mFr ⟨hc2R, h⟩))
        have hsub01 : sc.A j2 ⊆ {y0, y1} := fun x hx => by
          rcases mI (hAc_sub3 j2 hx) with rfl | h'; exact mem_insert_self _ _
          rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
          rw [mS h''] at hx; exact absurd hx hc2_not2A
        have hv1_c2 : y1 ∈ sc.A j2 /\ sc.ctx.av y1 j2 < sc.dR R y1 := by
          by_contra hno; push Not at hno
          apply hstuck j2 hc2R; intro b hb1 hble
          have hAc2 : (sc.A j2).card <= 2 := (card_le_card hsub01).trans card_le_two
          by_cases hb1' : b = 1
          · subst hb1'
            have hemp : ((sc.A j2).filter fun v => sc.ctx.av v j2 + 1 < sc.dR R v + 1) = ∅ := by
              rw [filter_eq_empty_iff]; intro v hvA
              rcases mI (hsub01 hvA) with rfl | h'; omega
              rw [mS h'] at hvA ⊢; have := hno hvA; omega
            rw [hemp, card_empty]; omega
          · have hb2 : b = 2 := by omega
            subst hb2
            have hsub : ((sc.A j2).filter fun v => sc.ctx.av v j2 + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
              obtain ⟨hvA, hlt⟩ := mF hv
              rcases mI (hsub01 hvA) with rfl | h'; omega; exact h'
            have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        have hAc2_2 : (sc.A j2).card = 2 := eq_of_subset_of_card_le hsub01 (card_le_card fun x hx => by
          rcases mI hx with rfl | h'; exact hc2_0A; rw [mS h']; exact hv1_c2.1) ▸ card_pair h01
        have hAcz1_le2 : (sc.A cz1).card <= 2 := by
          have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hav_cz1 : sc.ctx.av y1 cz1 <= sc.dR R y1 - 1 := by
          by_cases h0 : sc.ctx.av y1 cz1 = 0; omega
          have hne : j2 ≠ cz1 := fun h => (mF hcz1_mem).2.1 (h ▸ hv1_c2.1)
          have hsw := sc.hswap y1 hv1P j2 cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv1_c2.1 (by omega) (mF hcz1_mem).2.1
          omega
        have hcz1_M2 : cz1 ∈ M2 := mFr ⟨mem_univ _, by
          have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; have := sc.ctx.hw_eq cz1; have := sc.ctx.ha_le2 cz1
          dsimp only [C2.m]; omega⟩
        have hcz1_notRA1 : cz1 ∉ RA1 := fun h => (mF hcz1_mem).2.1 (mF h).2
        have hd1_le3 : sc.dR R y1 <= 3 := by
          have hle := (card_le_card (insert_subset hcz1_M2 (fun c (hc : c ∈ RA1) => hR_sub_M2 (mF hc).1))).trans (by omega : M2.card <= 4)
          rw [card_insert_of_notMem hcz1_notRA1] at hle; change RA1.card <= 3; omega
        have hav1_c2_ge2 : 2 <= sc.ctx.av y1 j2 := by have := sc.ctx.av_ge_sub y1 j2 (sc.not_mem_S_of_mem_A hv1_c2.1); omega
        have hd1_eq3 : sc.dR R y1 = 3 := by omega
        have hM2_eq1 : insert cz1 RA1 = M2 := eq_of_subset_of_card_le
          (insert_subset hcz1_M2 (fun c hc => hR_sub_M2 (mF hc).1))
          (by rw [card_insert_of_notMem hcz1_notRA1, hM2_4]; change RA1.card = 3 at hd1_eq3; omega)
        have hc01_notM2 : c01 ∉ M2 := fun hM => by
          rw [← hM2_eq1] at hM; rcases mI hM with rfl | h'
          · exact (mF hcz1_mem).2.2 hc01_S
          · exact sc.not_mem_S_of_mem_A (mF h').2 hc01_S
        have hm01 : sc.ctx.m c01 = 1 := by
          have := sc.ctx.m_ge1 c01; by_contra h; exact hc01_notM2 (mFr ⟨mem_univ _, by omega⟩)
        have hb01 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 y1; omega) hc01_S
        have hw01 : sc.ctx.w c01 = 3 := by have := sc.ctx.hw_eq c01; dsimp only [C2.m] at hm01; omega
        have hbon := sc.ctx.av_ge_bonus_single y1 j2 c01 (sc.not_mem_S_of_mem_A hv1_c2.1) hc01_S hm01
        have := sc.ctx.hw_eq j2; dsimp only [C2.m] at hmc2; split_ifs at hbon <;> omega
end SK

namespace C2
lemma d4_zero_bounds {k : ℕ} (ctx : C2 k) :
    (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card <= 3 /\
    ((univ.filter fun v : Fin 13 => ctx.d4 v = 0).card = 3 ->
      (∀ v : Fin 13, ctx.d4 v = 0 \/ ctx.d4 v = 2) /\
      (∀ c : Fin k, ctx.a c <= 1) /\
      (∀ u₁ u₂ : Fin 13, ctx.d4 u₁ = 2 -> ctx.d3 u₁ = 0 ->
        ctx.d4 u₂ = 2 -> ctx.d3 u₂ = 0 -> ctx.inS u₁ = ctx.inS u₂ -> u₁ = u₂)) := by
  let L4 := ctx.L.filter fun b => b.card = 4
  have hL4c : L4.card = 5 := ctx.hn4
  let U := univ.filter fun v : Fin 13 => 1 <= ctx.d4 v
  let Z := univ.filter fun v : Fin 13 => ctx.d4 v = 0
  have hUZ : U.card + Z.card = 13 := by
    have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 13))) (p := fun v => ctx.d4 v = 0)
    have hUeq : (univ.filter fun v : Fin 13 => ¬ ctx.d4 v = 0) = U := by
      ext v; simp only [U, mem_filter, mem_univ, true_and]; omega
    rw [hUeq, card_univ, Fintype.card_fin] at hsp; change Z.card + U.card = 13 at hsp; omega
  have hsum_d4_all : ∑ v : Fin 13, ctx.d4 v = 20 := by
    have h1 : ∀ v : Fin 13, ctx.d4 v = ∑ b ∈ L4, if v ∈ b then 1 else 0 := fun v => by
      rw [sum_boole, Nat.cast_id]; dsimp only [d4]; congr 1; ext b; simp only [L4, mem_filter]; tauto
    calc ∑ v : Fin 13, ctx.d4 v
        = ∑ v : Fin 13, ∑ b ∈ L4, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => h1 v
      _ = ∑ b ∈ L4, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L4, b.card := sum_congr rfl fun b _ => by simp
      _ = ∑ _b ∈ L4, 4 := sum_congr rfl fun b hb => (mF hb).2
      _ = 20 := by rw [sum_const, smul_eq_mul, hL4c]
  have hsum_d4_U : ∑ v ∈ U, ctx.d4 v = 20 := by
    have hcompl : ∑ v ∈ Uᶜ, ctx.d4 v = 0 := sum_eq_zero fun v hv => by
      have hnot := mem_compl.mp hv; by_contra hne; exact hnot (mFr ⟨mem_univ v, by omega⟩)
    have hadd := sum_add_sum_compl U ctx.d4; rw [hcompl, add_zero, hsum_d4_all] at hadd; exact hadd
  have hpair_eq : ∑ v ∈ U, ctx.d4 v * (ctx.d4 v - 1) = ∑ A ∈ L4, ∑ B ∈ L4.erase A, (A ∩ B).card := by
    have h1 : ∀ v : Fin 13, ctx.d4 v * (ctx.d4 v - 1) =
        ∑ A ∈ L4, ∑ B ∈ L4.erase A, if v ∈ A ∩ B then 1 else 0 := fun v => by
      let L4v := L4.filter fun b => v ∈ b
      have hL4vc : L4v.card = ctx.d4 v := by
        dsimp only [L4v, L4, d4]; congr 1; ext b; simp only [mem_filter]; tauto
      have hA : ∑ A ∈ L4, ∑ B ∈ L4.erase A, (if v ∈ A ∩ B then 1 else 0) =
          ∑ A ∈ L4v, (L4v.erase A).card := by
        rw [← sum_filter_add_sum_filter_not L4 (fun A => v ∈ A)]
        have hzero : ∑ A ∈ L4.filter (fun A => v ∉ A), ∑ B ∈ L4.erase A, (if v ∈ A ∩ B then 1 else 0) = 0 :=
          sum_eq_zero fun A hA => sum_eq_zero fun B _ => by
            rw [if_neg]; intro hv; exact (mF hA).2 (mem_inter.mp hv).1
        rw [hzero, add_zero]
        refine sum_congr rfl fun A hA => ?_
        have hvA := (mF hA).2
        rw [← card_filter]
        congr 1; ext B; simp only [L4v, mem_filter, mem_erase, mem_inter]
        exact ⟨fun ⟨⟨hBA, hBL⟩, _, hvB⟩ => ⟨hBA, hBL, hvB⟩, fun ⟨hBA, hBL, hvB⟩ => ⟨⟨hBA, hBL⟩, hvA, hvB⟩⟩
      rw [hA]
      calc ctx.d4 v * (ctx.d4 v - 1) = ∑ _A ∈ L4v, (L4v.card - 1) := by rw [sum_const, smul_eq_mul, hL4vc]
        _ = ∑ A ∈ L4v, (L4v.erase A).card := sum_congr rfl fun A hA => (card_erase_of_mem hA).symm
    have hUall : ∑ v ∈ U, ctx.d4 v * (ctx.d4 v - 1) = ∑ v : Fin 13, ctx.d4 v * (ctx.d4 v - 1) := by
      have hcompl : ∑ v ∈ Uᶜ, ctx.d4 v * (ctx.d4 v - 1) = 0 := sum_eq_zero fun v hv => by
        have hnot := mem_compl.mp hv
        have hd0 : ctx.d4 v = 0 := by by_contra hne; exact hnot (mFr ⟨mem_univ v, by omega⟩)
        rw [hd0]; simp
      have hadd := sum_add_sum_compl U (fun v => ctx.d4 v * (ctx.d4 v - 1))
      rw [hcompl, add_zero] at hadd; exact hadd
    rw [hUall]
    calc ∑ v : Fin 13, ctx.d4 v * (ctx.d4 v - 1)
        = ∑ v : Fin 13, ∑ A ∈ L4, ∑ B ∈ L4.erase A, if v ∈ A ∩ B then 1 else 0 := sum_congr rfl fun v _ => h1 v
      _ = ∑ A ∈ L4, ∑ v : Fin 13, ∑ B ∈ L4.erase A, if v ∈ A ∩ B then 1 else 0 := sum_comm
      _ = ∑ A ∈ L4, ∑ B ∈ L4.erase A, ∑ v : Fin 13, if v ∈ A ∩ B then 1 else 0 := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ A ∈ L4, ∑ B ∈ L4.erase A, (A ∩ B).card := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
            rw [sum_boole, Nat.cast_id]; congr 1; ext x; simp
  have hpair_le : ∑ A ∈ L4, ∑ B ∈ L4.erase A, (A ∩ B).card <= 20 := by
    calc ∑ A ∈ L4, ∑ B ∈ L4.erase A, (A ∩ B).card
        <= ∑ A ∈ L4, ∑ _B ∈ L4.erase A, 1 := sum_le_sum fun A hA => sum_le_sum fun B hB =>
          ctx.hlin A (mF hA).1 B (mF (mem_of_mem_erase hB)).1 (ne_of_mem_erase hB).symm
      _ = ∑ A ∈ L4, (L4.erase A).card := sum_congr rfl fun _ _ => by simp
      _ = ∑ _A ∈ L4, 4 := sum_congr rfl fun A hA => by rw [card_erase_of_mem hA, hL4c]
      _ = 20 := by rw [sum_const, smul_eq_mul, hL4c]
  have hquad : ∀ d : ℕ, 4 * d <= d * (d - 1) + 6 := fun d => by
    rcases d with _ | _ | _ | d; omega; omega; omega
    have : 0 <= d * d := Nat.zero_le _
    simp only [Nat.add_sub_cancel]; nlinarith
  have hU_ineq : 4 * 20 <= (∑ v ∈ U, ctx.d4 v * (ctx.d4 v - 1)) + 6 * U.card := by
    calc 4 * 20 = ∑ v ∈ U, 4 * ctx.d4 v := by rw [← mul_sum, hsum_d4_U]
      _ <= ∑ v ∈ U, (ctx.d4 v * (ctx.d4 v - 1) + 6) := sum_le_sum fun v _ => hquad (ctx.d4 v)
      _ = (∑ v ∈ U, ctx.d4 v * (ctx.d4 v - 1)) + 6 * U.card := by rw [sum_add_distrib, sum_const, smul_eq_mul]; ring
  have hZle3 : Z.card <= 3 := by omega
  refine ⟨hZle3, fun hZeq3 => ?_⟩
  change Z.card = 3 at hZeq3
  have hU10 : U.card = 10 := by omega
  have hpair_eq20 : ∑ A ∈ L4, ∑ B ∈ L4.erase A, (A ∩ B).card = 20 := by omega
  have hU_23 : ∀ v ∈ U, ctx.d4 v = 2 \/ ctx.d4 v = 3 := fun v hv => by
    by_contra hnot
    have hstr : 4 * ctx.d4 v + 1 <= ctx.d4 v * (ctx.d4 v - 1) + 6 := by
      rcases h : ctx.d4 v with _ | _ | _ | _ | d
      · have := (mF hv).2; omega
      · omega
      · exact absurd (Or.inl h) hnot
      · exact absurd (Or.inr h) hnot
      · simp only [Nat.add_sub_cancel]; nlinarith
    have hgt : 4 * 20 + 1 <= (∑ v ∈ U, ctx.d4 v * (ctx.d4 v - 1)) + 6 * U.card := by
      have h1 : ∑ x ∈ U, 4 * ctx.d4 x + 1 <= ∑ x ∈ U, (ctx.d4 x * (ctx.d4 x - 1) + 6) := by
        rw [← insert_erase hv, sum_insert (notMem_erase _ _), sum_insert (notMem_erase _ _)]
        have hrest := sum_le_sum (s := U.erase v) fun x _ => hquad (ctx.d4 x)
        omega
      rw [← mul_sum, hsum_d4_U, sum_add_distrib, sum_const, smul_eq_mul] at h1; omega
    omega
  have hU_eq2 : ∀ v ∈ U, ctx.d4 v = 2 := fun v hv => by
    by_contra hne2
    have hd3 : ctx.d4 v = 3 := by rcases hU_23 v hv with h2 | h3; exact absurd h2 hne2; exact h3
    have hgt : 21 <= ∑ x ∈ U, ctx.d4 x := by
      rw [← insert_erase hv, sum_insert (notMem_erase _ _)]
      have hrest : 18 <= ∑ x ∈ U.erase v, ctx.d4 x := by
        calc 18 = ∑ _x ∈ U.erase v, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hU10]
          _ <= ∑ x ∈ U.erase v, ctx.d4 x := sum_le_sum fun x hx => by
            rcases hU_23 x (mem_of_mem_erase hx) with h | h <;> omega
      omega
    omega
  have hall_02 : ∀ v : Fin 13, ctx.d4 v = 0 \/ ctx.d4 v = 2 := fun v => by
    by_cases h0 : ctx.d4 v = 0; exact Or.inl h0
    exact Or.inr (hU_eq2 v (mFr ⟨mem_univ v, by omega⟩))
  have hL4_inter : ∀ A ∈ L4, ∀ B ∈ L4, A ≠ B -> (A ∩ B).Nonempty := fun A hA B hB hne => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : (A ∩ B).card = 0 := by rw [hemp, card_empty]
    have hBmem : B ∈ L4.erase A := mem_erase.mpr ⟨hne.symm, hB⟩
    have hlt : ∑ X ∈ L4, ∑ Y ∈ L4.erase X, (X ∩ Y).card < 20 := by
      have hA_lt : ∑ Y ∈ L4.erase A, (A ∩ Y).card <= 3 := by
        rw [← insert_erase hBmem, sum_insert (notMem_erase _ _), h0, zero_add]
        calc ∑ Y ∈ (L4.erase A).erase B, (A ∩ Y).card
            <= ∑ _Y ∈ (L4.erase A).erase B, 1 := sum_le_sum fun Y hY =>
              ctx.hlin A (mF hA).1 Y (mF (mem_of_mem_erase (mem_of_mem_erase hY))).1
                (ne_of_mem_erase (mem_of_mem_erase hY)).symm
          _ = 3 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hBmem, card_erase_of_mem hA, hL4c]
      have hsplit : ∑ X ∈ L4, ∑ Y ∈ L4.erase X, (X ∩ Y).card =
          (∑ Y ∈ L4.erase A, (A ∩ Y).card) + ∑ X ∈ L4.erase A, ∑ Y ∈ L4.erase X, (X ∩ Y).card :=
        (add_sum_erase L4 (fun X => ∑ Y ∈ L4.erase X, (X ∩ Y).card) hA).symm
      have hrest : ∑ X ∈ L4.erase A, ∑ Y ∈ L4.erase X, (X ∩ Y).card <= 16 := by
        calc ∑ X ∈ L4.erase A, ∑ Y ∈ L4.erase X, (X ∩ Y).card
            <= ∑ X ∈ L4.erase A, ∑ _Y ∈ L4.erase X, 1 := sum_le_sum fun X hX => sum_le_sum fun Y hY =>
              ctx.hlin X (mF (mem_of_mem_erase hX)).1 Y (mF (mem_of_mem_erase hY)).1
                (ne_of_mem_erase hY).symm
          _ = ∑ _X ∈ L4.erase A, 4 := sum_congr rfl fun X hX => by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_of_mem_erase hX), hL4c]
          _ = 16 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hA, hL4c]
      omega
    omega
  have ha_le1 : ∀ c : Fin k, ctx.a c <= 1 := fun c => by
    rw [ctx.ha_def c]; by_contra hgt
    obtain ⟨p2, hp2sub, hp2c⟩ := exists_subset_card_eq (by omega : 2 <= (ctx.L3.attach.filter fun A => ctx.c3 A = c /\ A.1.card = 4).card)
    obtain ⟨A₁, A₂, h12, hp2eq⟩ := card_eq_two.mp hp2c
    have h1 := mF (hp2sub (hp2eq ▸ mem_insert_self _ _))
    have h2 := mF (hp2sub (hp2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hA1L4 : A₁.1 ∈ L4 := mFr ⟨(mem_L3_filter ctx.hL3_def A₁).1, h1.2.2⟩
    have hA2L4 : A₂.1 ∈ L4 := mFr ⟨(mem_L3_filter ctx.hL3_def A₂).1, h2.2.2⟩
    have hne1 : A₁.1 ≠ A₂.1 := fun h => h12 (Subtype.ext h)
    exact ctx.hc3 A₁ A₂ h12 (hL4_inter A₁.1 hA1L4 A₂.1 hA2L4 hne1) (h1.2.1.trans h2.2.1.symm)
  refine ⟨hall_02, ha_le1, fun u₁ u₂ hd4_1 hd3_1 hd4_2 hd3_2 hinS_eq => ?_⟩
  by_contra hne_u
  have hin1 : (ctx.inS u₁).card = 2 := by rw [ctx.inS_card u₁, hd4_1, hd3_1]
  obtain ⟨j1, j2, hc12, hceq⟩ := card_eq_two.mp hin1
  have hget4 : ∀ (u : Fin 13) (c : Fin k), ctx.d3 u = 0 -> u ∈ ctx.S c ->
      ∃ A : ↑ctx.L3, ctx.c3 A = c /\ A.1.card = 4 /\ u ∈ A.1 := fun u c hd3u huS => by
    rw [ctx.hS_def c] at huS; obtain ⟨A, hA, huA⟩ := mem_biUnion.mp huS
    have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2
    have h4 := ctx.hb4 A.1 hL
    have hA4 : A.1.card = 4 := by
      by_contra hne4
      have : 1 <= ctx.d3 u := card_pos.mpr ⟨A.1, mFr ⟨hL, by omega, huA⟩⟩; omega
    exact ⟨A, (mF hA).2, hA4, huA⟩
  have hc1_1 : u₁ ∈ ctx.S j1 := (mF (show j1 ∈ ctx.inS u₁ from hceq ▸ mem_insert_self _ _)).2
  have hc2_1 : u₁ ∈ ctx.S j2 := (mF (show j2 ∈ ctx.inS u₁ from hceq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  have hc1_2 : u₂ ∈ ctx.S j1 := (mF (show j1 ∈ ctx.inS u₂ from hinS_eq ▸ hceq ▸ mem_insert_self _ _)).2
  have hc2_2 : u₂ ∈ ctx.S j2 := (mF (show j2 ∈ ctx.inS u₂ from hinS_eq ▸ hceq ▸ mem_insert_of_mem (mem_singleton_self _))).2
  obtain ⟨A₁, hA1c, hA14, hu1A1⟩ := hget4 u₁ j1 hd3_1 hc1_1
  obtain ⟨A₁', hA1'c, hA1'4, hu2A1'⟩ := hget4 u₂ j1 hd3_2 hc1_2
  obtain ⟨A₂, hA2c, hA24, hu1A2⟩ := hget4 u₁ j2 hd3_1 hc2_1
  obtain ⟨A₂', hA2'c, hA2'4, hu2A2'⟩ := hget4 u₂ j2 hd3_2 hc2_2
  have huniq : ∀ (c : Fin k) (X Y : ↑ctx.L3), ctx.c3 X = c -> X.1.card = 4 -> ctx.c3 Y = c -> Y.1.card = 4 -> X = Y :=
    fun c X Y hXc hX4 hYc hY4 => by
      by_contra hne
      have hsub : ({X, Y} : Finset ↑ctx.L3) ⊆ ctx.L3.attach.filter fun A => ctx.c3 A = c /\ A.1.card = 4 := fun Z hZ => by
        rcases mI hZ with rfl | h'; exact mFr ⟨mem_attach _ _, hXc, hX4⟩
        rw [mS h']; exact mFr ⟨mem_attach _ _, hYc, hY4⟩
      have := (by rw [card_pair hne] : 2 = ({X, Y} : Finset ↑ctx.L3).card).trans_le (card_le_card hsub)
      have := ha_le1 c; rw [ctx.ha_def c] at this; omega
  have heq1 : A₁' = A₁ := huniq j1 A₁' A₁ hA1'c hA1'4 hA1c hA14
  have heq2 : A₂' = A₂ := huniq j2 A₂' A₂ hA2'c hA2'4 hA2c hA24
  have hu2A1 : u₂ ∈ A₁.1 := heq1 ▸ hu2A1'
  have hu2A2 : u₂ ∈ A₂.1 := heq2 ▸ hu2A2'
  have hneA : A₁.1 ≠ A₂.1 := fun h => hc12 (hA1c.symm.trans ((congrArg ctx.c3 (Subtype.ext h)).trans hA2c))
  have hsub : ({u₁, u₂} : B13) ⊆ A₁.1 ∩ A₂.1 := fun x hx => by
    rcases mI hx with rfl | h'; exact mem_inter.mpr ⟨hu1A1, hu1A2⟩
    rw [mS h']; exact mem_inter.mpr ⟨hu2A1, hu2A2⟩
  have hcap := ctx.hlin A₁.1 (mem_L3_filter ctx.hL3_def A₁).1 A₂.1 (mem_L3_filter ctx.hL3_def A₂).1 hneA
  have := (by rw [card_pair hne_u] : 2 = ({u₁, u₂} : B13).card).trans_le (card_le_card hsub); omega
lemma close_from_precover_k7_T2 (ctx : C2 7)
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 <= b.card, a ∈ M) /\
      (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
      ¬ ∃ (k' : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 <= b.card) -> Fin k') (N : Fin k' -> Finset B13),
        (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
        (∀ v, k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
        ∀ B, B ⊆ univ.filter (fun v =>
            k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
          B.Nonempty ->
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e /\ e ⊆ B).card <= 1)
    (N0 : Fin 7 -> Finset B13)
    (hN0_sub : ∀ c, N0 c ⊆ ctx.L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
    (hN0_disjS : ∀ c, ∀ e ∈ N0 c, Disjoint e (ctx.S c))
    (hN0_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2))
    {y0 y1 y2 : Fin 13} (h01 : y0 ≠ y1) (h02 : y0 ≠ y2) (h12 : y1 ≠ y2)
    (hP3 : ctx.P = {y0, y1, y2})
    (hd0 : ctx.d2 y0 = 10) (hd1 : ctx.d2 y1 = 10)
    (hd2 : ctx.d2 y2 = 9 \/ ctx.d2 y2 = 10)
    (hP_targ : ∀ v ∈ ctx.P, ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N0).card <= 6)
    (hP_strict1 : ((ctx.L.filter fun e => e.card = 2 /\ y1 ∈ e) \ univ.biUnion N0).card <= 5) :
    False := by
  let L3 := ctx.L.filter fun b => 3 <= b.card
  let L2 := ctx.L.filter fun e => e.card = 2
  let c3' : ↑L3 -> Fin 7 := fun A => ctx.c3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩
  have hc3' : ∀ A B : ↑L3, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3' A ≠ c3' B := fun A B hne hi =>
    ctx.hc3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩ ⟨B.1, by rw [ctx.hL3_def]; exact B.2⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi
  have hN0_disjB : ∀ A : ↑L3, ∀ e ∈ N0 (c3' A), Disjoint A.1 e := fun A e he => by
    have hdisj := hN0_disjS (c3' A) e he
    refine hdisj.symm.mono_left fun u hu => ?_
    rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩, mFr ⟨mem_attach _ _, rfl⟩, hu⟩
  let rem := fun (F : Fin 7 -> Finset B13) (v : Fin 13) =>
    ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion F).card
  let key := fun (F : Fin 7 -> Finset B13) => 78 - (univ.biUnion F).card
  let Valid := fun (F : Fin 7 -> Finset B13) =>
    (∀ c, F c ⊆ L2) /\
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
    (∀ A : ↑L3, ∀ e ∈ F (c3' A), Disjoint A.1 e) /\
    (∀ j1 j2, j1 ≠ j2 -> Disjoint (F j1) (F j2)) /\
    (∀ v ∈ ctx.P, rem F v <= rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q : ℕ -> Prop := fun m => ∃ N, Valid N /\ key N = m
  have hQex : ∃ m, Q m := ⟨key N0, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmin : ∀ N', Valid N' -> key N <= key N' := fun N' hV' => by
    rw [hNkey]; exact Nat.find_min' hQex ⟨N', hV', rfl⟩
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩ := hVN
  have hrem_le : ∀ v : Fin 13, rem N v <= 6 := fun v => by
    by_cases hvP : v ∈ ctx.P
    · exact (hN_P v hvP).trans (hP_targ v hvP)
    · have hle6 : ctx.d2 v <= 6 := by by_contra hgt; exact hvP (mFr ⟨mem_univ v, by omega⟩)
      exact (card_le_card sdiff_subset).trans hle6
  have hL2_card : L2.card <= 78 := by
    have h78 := count_4_3_eq_78 ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4
    have hsub : L2.card <= ctx.L.card := card_le_card (filter_subset _ _)
    omega
  let freeC : Fin 13 -> Finset (Fin 7) := fun v =>
    univ.filter fun c : Fin 7 => v ∉ ctx.S c /\ ∀ e ∈ N c, v ∉ e
  have hfree_card : ∀ v : Fin 13,
      (freeC v).card + ctx.d4 v + ctx.d3 v + ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N).card = 7 := fun v => by
    let Cm := univ.filter fun c : Fin 7 => ∃ e ∈ N c, v ∈ e
    have hdj_bm : Disjoint (ctx.inS v) Cm := disjoint_left.mpr fun c h1 h2 => by
      have hvS := (mF h1).2; rw [ctx.hS_def c] at hvS
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      obtain ⟨e, heN, hve⟩ := (mF h2).2
      have hA' : A.1 ∈ L3 := by
        let b : B13 := A.1; have hb : b ∈ ctx.L3 := A.2; rw [ctx.hL3_def] at hb; exact hb
      have hcA : c3' ⟨A.1, hA'⟩ = c := (mF hA).2
      exact disjoint_left.mp (hN_disjB ⟨A.1, hA'⟩ e (hcA.symm ▸ heN)) hvA hve
    have hpart : (freeC v).card + (ctx.inS v).card + Cm.card = 7 := by
      have hu : freeC v ∪ (ctx.inS v ∪ Cm) = univ := by
        ext c; simp only [freeC, C2.inS, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases hS : v ∈ ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
        by_cases hM : ∃ e ∈ N c, v ∈ e; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr hM)⟩
        push Not at hM; exact ⟨fun _ => trivial, fun _ => Or.inl ⟨hS, hM⟩⟩
      have hd1 : Disjoint (freeC v) (ctx.inS v ∪ Cm) := disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨hnS, hnM⟩ := (mF h1).2
        rcases mem_union.mp h2 with hS | hM
        · exact hnS (mF hS).2
        · obtain ⟨e, heN, hve⟩ := (mF hM).2; exact hnM e heN hve
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdj_bm, card_univ, Fintype.card_fin] at hc; omega
    have hCm_eq : Cm.card = ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N).card := by
      refine card_bij (fun c hc => if h : c ∈ Cm then (mF h).2.choose else ∅) ?_ ?_ ?_
      · intro c hc; simp only [dif_pos hc]
        have hspec := (mF hc).2.choose_spec
        have he2 := mF (hN_sub c hspec.1)
        exact mem_inter.mpr ⟨mFr ⟨he2.1, he2.2, hspec.2⟩, mem_biUnion.mpr ⟨c, mem_univ c, hspec.1⟩⟩
      · intro j1 h1 j2 h2 heq; simp only [dif_pos h1, dif_pos h2] at heq
        by_contra hne
        exact disjoint_left.mp (hN_pdisj j1 j2 hne) (mF h1).2.choose_spec.1 (heq ▸ (mF h2).2.choose_spec.1)
      · intro e he; obtain ⟨he2v, heU⟩ := mem_inter.mp he
        obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
        have hcCm : c ∈ Cm := mFr ⟨mem_univ c, e, heN, (mF he2v).2.2⟩
        refine ⟨c, hcCm, ?_⟩; simp only [dif_pos hcCm]
        by_contra hne
        exact disjoint_left.mp (hN_match c _ (mF hcCm).2.choose_spec.1 e heN hne)
          (mF hcCm).2.choose_spec.2 (mF he2v).2.2
    have hinS := ctx.inS_card v; omega
  have hedge_disj : ∀ u w : Fin 13, u ≠ w -> ({u, w} : B13) ∈ L2 \ univ.biUnion N ->
      Disjoint (freeC u) (freeC w) := fun u w huw he => by
    rw [disjoint_left]; intro c0 hc0u hc0w
    obtain ⟨he2, henu⟩ := mem_sdiff.mp he
    obtain ⟨hnuS, hnuN⟩ := (mF hc0u).2
    obtain ⟨hnwS, hnwN⟩ := (mF hc0w).2
    let N' : Fin 7 -> Finset B13 := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : univ.biUnion N' = insert {u, w} (univ.biUnion N) := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩; by_cases hcc0 : c = c0
        · subst hcc0; have hc' : f ∈ insert ({u, w} : B13) (N c) := by simpa only [N', if_pos rfl] using hc
          rcases mI hc' with rfl | hf; exact Or.inl rfl; exact Or.inr ⟨c, hf⟩
        · exact Or.inr ⟨c, by simpa only [N', if_neg hcc0] using hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp only [N', if_pos rfl, mem_insert, true_or]⟩
        · refine ⟨c, ?_⟩; by_cases hcc0 : c = c0
          · subst hcc0; simp only [N', if_pos rfl]; exact mem_insert_of_mem hc
          · simp only [N', if_neg hcc0]; exact hc
    have hV' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; by_cases hcc0 : c = c0
        · subst hcc0; simp only [N', if_pos rfl]; exact insert_subset he2 (hN_sub c)
        · simp only [N', if_neg hcc0]; exact hN_sub c
      · intro c e₁ he₁ e₂ he₂ hne; by_cases hcc0 : c = c0
        · subst hcc0
          have he₁' : e₁ ∈ insert ({u, w} : B13) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : B13) (N c) := by simpa only [N', if_pos rfl] using he₂
          rcases mI he₁' with rfl | h1 <;> rcases mI he₂' with rfl | h2
          · exact absurd rfl hne
          · rw [disjoint_left]; intro z hz1 hz2
            rcases mI hz1 with rfl | hz1; exact hnuN e₂ h2 hz2
            rw [mS hz1] at hz2; exact hnwN e₂ h2 hz2
          · rw [disjoint_right]; intro z hz2 hz1
            rcases mI hz2 with rfl | hz2; exact hnuN e₁ h1 hz1
            rw [mS hz2] at hz1; exact hnwN e₁ h1 hz1
          · exact hN_match c e₁ h1 e₂ h2 hne
        · exact hN_match c e₁ (by simpa only [N', if_neg hcc0] using he₁)
            e₂ (by simpa only [N', if_neg hcc0] using he₂) hne
      · intro A f hf; by_cases hcc0 : c3' A = c0
        · have hf' : f ∈ insert ({u, w} : B13) (N c0) := by simpa only [N', hcc0, if_pos rfl] using hf
          rcases mI hf' with rfl | hf1
          · rw [disjoint_right]; intro z hz hza
            have hzS : z ∈ ctx.S c0 := by
              rw [ctx.hS_def c0]; exact mem_biUnion.mpr ⟨⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩, mFr ⟨mem_attach _ _, hcc0⟩, hza⟩
            rcases mI hz with rfl | hz; exact hnuS hzS; rw [mS hz] at hzS; exact hnwS hzS
          · exact hN_disjB A f (hcc0.symm ▸ hf1)
        · exact hN_disjB A f (by simpa only [N', if_neg hcc0] using hf)
      · intro j1 j2 hne; by_cases h1 : j1 = c0 <;> by_cases h2 : j2 = c0
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; simp only [N', if_pos rfl, if_neg h2, disjoint_insert_left]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨j2, mem_univ _, hmem⟩), hN_pdisj j1 j2 hne⟩
        · subst h2; simp only [N', if_neg h1, if_pos rfl, disjoint_insert_right]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨j1, mem_univ _, hmem⟩), hN_pdisj j1 j2 hne⟩
        · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj j1 j2 hne
      · intro v hvP
        exact (card_le_card (sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))).trans (hN_P v hvP)
    have hcard' : (univ.biUnion N').card = (univ.biUnion N).card + 1 := by rw [hbiU', card_insert_of_notMem henu]
    have hmin' := hNmin N' hV'
    have hbiU_lt : (univ.biUnion N).card < 78 := by
      have hsub : insert ({u, w} : B13) (univ.biUnion N) ⊆ L2 :=
        insert_subset he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mem_biUnion.mp hf; exact hN_sub c hc)
      have := card_le_card hsub; rw [card_insert_of_notMem henu] at this; omega
    dsimp only [key] at hmin'; omega
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨7, c3', N, hc3', hN_match, hN_disjB, ?_, ?_⟩
  · intro v
    have hsubM : (M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N ⊆
        (ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N :=
      sdiff_subset_sdiff (fun e he => mFr ⟨hML (mF he).1, (mF he).2⟩) Subset.rfl
    have hleM := card_le_card hsubM; have hrv := hrem_le v; dsimp only [rem] at hrv; omega
  · intro B hBsub hBne
    have hBrem : ∀ v ∈ B, rem N v = 6 := fun v hv => by
      have hv' := (mF (hBsub hv)).2
      have hsubM : (M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N ⊆
          (ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N :=
        sdiff_subset_sdiff (fun e he => mFr ⟨hML (mF he).1, (mF he).2⟩) Subset.rfl
      have hleM := card_le_card hsubM; have hrv := hrem_le v; dsimp only [rem] at hrv ⊢; omega
    have hM_le_L : ∀ x : Fin 13,
        (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter fun e => x ∈ e /\ e ⊆ B).card <=
        ((L2 \ univ.biUnion N).filter fun e => x ∈ e /\ e ⊆ B).card := fun x =>
      card_le_card fun e he => by
        obtain ⟨hes, hx, heB⟩ := mF he; obtain ⟨heM, heU⟩ := mem_sdiff.mp hes
        exact mFr ⟨mem_sdiff.mpr ⟨mFr ⟨hML (mF heM).1, (mF heM).2⟩, heU⟩, hx, heB⟩
    have hv1_notB : y1 ∉ B := fun h1B => by
      have h1 := (hN_P y1 (hP3 ▸ by simp)).trans hP_strict1
      have h2 := hBrem y1 h1B; dsimp only [rem] at h1 h2; omega
    have hout_props : ∀ u ∈ B, u ∉ ({y0, y2} : B13) ->
        u ∉ ctx.P /\ ctx.d2 u = 6 /\ freeC u = (ctx.inS u)ᶜ /\
        ((ctx.d4 u = 0 /\ ctx.d3 u = 3 /\ (freeC u).card = 4) \/
         (ctx.d4 u = 2 /\ ctx.d3 u = 0 /\ (freeC u).card = 5)) := fun u huB huT => by
      have huP : u ∉ ctx.P := fun hu => by
        rw [hP3] at hu; rcases mI hu with rfl | h'; exact huT (mem_insert_self _ _)
        rcases mI h' with rfl | h''; exact hv1_notB huB; rw [mS h''] at huT; exact huT (mem_insert_of_mem (mem_singleton_self _))
      have hd2_le6 : ctx.d2 u <= 6 := by by_contra hgt; exact huP (mFr ⟨mem_univ u, by omega⟩)
      have hru := hBrem u huB
      have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 /\ u ∈ e) (univ.biUnion N)
      have hd2_eq6 : ctx.d2 u = 6 := by dsimp only [rem] at hru; dsimp only [d2] at hd2_le6 ⊢; omega
      have hmat0 : ((ctx.L.filter fun e => e.card = 2 /\ u ∈ e) ∩ univ.biUnion N).card = 0 := by
        dsimp only [rem] at hru; have hdu := hd2_eq6; dsimp only [d2] at hdu; omega
      have hnoN : ∀ c : Fin 7, ∀ e ∈ N c, u ∉ e := fun c e heN hue => by
        have he2 := mF (hN_sub c heN)
        have : 1 <= ((ctx.L.filter fun e => e.card = 2 /\ u ∈ e) ∩ univ.biUnion N).card :=
          card_pos.mpr ⟨e, mem_inter.mpr ⟨mFr ⟨he2.1, he2.2, hue⟩, mem_biUnion.mpr ⟨c, mem_univ c, heN⟩⟩⟩
        omega
      have hfeq : freeC u = (ctx.inS u)ᶜ := by
        ext c; simp only [freeC, C2.inS, mem_compl, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, hnoN c⟩⟩
      have hfc := hfree_card u; have hd12 := ctx.deg12 u
      refine ⟨huP, hd2_eq6, hfeq, ?_⟩
      by_cases h0 : ctx.d4 u = 0
      · exact Or.inl ⟨h0, by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega, by omega⟩
    let Uout := B \ {y0, y2}
    by_cases hUemp : Uout = ∅
    · -- B ⊆ {v0, v2}: any x ∈ B has deg_B <= 1!
      obtain ⟨x, hxB⟩ := hBne
      refine ⟨x, hxB, (hM_le_L x).trans ?_⟩
      have hBsub2 : B ⊆ {y0, y2} := sdiff_eq_empty_iff_subset.mp hUemp
      have hsub1 : ((L2 \ univ.biUnion N).filter fun e => x ∈ e /\ e ⊆ B) ⊆ {{y0, y2}} := fun e he => by
        obtain ⟨hes, _, heB⟩ := mF he
        have hec : e.card = 2 := (mF (mem_sdiff.mp hes).1).2
        exact mem_singleton.mpr (eq_of_subset_of_card_le (heB.trans hBsub2) (by rw [card_pair h02, hec]))
      exact (card_le_card hsub1).trans (by rw [card_singleton])
    · -- Uout nonempty
      have hUne : Uout.Nonempty := nonempty_iff_ne_empty.mpr hUemp
      by_cases hex1 : ∃ u ∈ Uout, ((L2 \ univ.biUnion N).filter fun e => u ∈ e /\ e ⊆ B).card <= 1
      · obtain ⟨u, huU, hdeg⟩ := hex1
        exact ⟨u, (mem_sdiff.mp huU).1, (hM_le_L u).trans hdeg⟩
      · push Not at hex1
        have hU_both : ∀ u ∈ Uout, ({u, y0} : B13) ∈ L2 \ univ.biUnion N /\
            ({u, y2} : B13) ∈ L2 \ univ.biUnion N /\ y0 ∈ B /\ y2 ∈ B := fun u huU => by
          have huB := (mem_sdiff.mp huU).1; have huT := (mem_sdiff.mp huU).2
          have hup := hout_props u huB huT
          let Eu := (L2 \ univ.biUnion N).filter fun e => u ∈ e /\ e ⊆ B
          have hsub2 : Eu ⊆ {{u, y0}, {u, y2}} := fun e he => by
            obtain ⟨hes, hue, heB⟩ := mF he
            have hec : e.card = 2 := (mF (mem_sdiff.mp hes).1).2
            obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hec
            obtain ⟨w, huw, heeq⟩ : ∃ w, u ≠ w /\ ({x, y} : B13) = {u, w} := by
              rcases mI hue with rfl | h'; exact ⟨y, hxy, rfl⟩
              rw [mS h']; exact ⟨x, hxy.symm, pair_comm x y⟩
            have hwB : w ∈ B := heB (heeq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hwT : w ∈ ({y0, y2} : B13) := by
              by_contra hwNot
              have hwp := hout_props w hwB hwNot
              have hdj := hedge_disj u w huw (heeq ▸ hes)
              have hu4 : 4 <= (freeC u).card := by rcases hup.2.2.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
              have hw4 : 4 <= (freeC w).card := by rcases hwp.2.2.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
              have hle7 : (freeC u ∪ freeC w).card <= 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
              rw [card_union_of_disjoint hdj] at hle7; omega
            rw [heeq]; rcases mI hwT with rfl | h'; exact mem_insert_self _ _
            rw [mS h']; exact mem_insert_of_mem (mem_singleton_self _)
          have hge2 : 2 <= Eu.card := hex1 u huU
          have hne_e : ({u, y0} : B13) ≠ {u, y2} := fun h => by
            have hv0in : y0 ∈ ({u, y2} : B13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mI hv0in with h1 | h2
            · exact huT (h1 ▸ mem_insert_self _ _)
            · exact h02 (mS h2)
          have hEq : Eu = {{u, y0}, {u, y2}} := eq_of_subset_of_card_le hsub2 (by rw [card_pair hne_e]; exact hge2)
          have hm0 : ({u, y0} : B13) ∈ Eu := hEq ▸ mem_insert_self _ _
          have hm2 : ({u, y2} : B13) ∈ Eu := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
          exact ⟨(mF hm0).1, (mF hm2).1,
            (mF hm0).2.2 (mem_insert_of_mem (mem_singleton_self _)),
            (mF hm2).2.2 (mem_insert_of_mem (mem_singleton_self _))⟩
        obtain ⟨u₀, hu0U⟩ := hUne
        have hu0B := (mem_sdiff.mp hu0U).1; have hu0T := (mem_sdiff.mp hu0U).2
        have hu0b := hU_both u₀ hu0U
        have hv0B := hu0b.2.2.1; have hv2B := hu0b.2.2.2
        have hfc0 : (freeC y0).card = 2 := by
          have h1 := hfree_card y0; have h2 := ctx.deg12 y0; have h3 := hBrem y0 hv0B
          have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 /\ y0 ∈ e) (univ.biUnion N)
          have h0 := hd0; dsimp only [rem] at h3; dsimp only [d2] at h0 h2; omega
        have hd4_v0 : ctx.d4 y0 = 0 := by have := ctx.deg12 y0; omega
        have hd4_v1 : ctx.d4 y1 = 0 := by have := ctx.deg12 y1; omega
        have hd4b := ctx.d4_zero_bounds
        have hU_and_no02 : Uout = {u₀} /\ ({y0, y2} : B13) ∉ L2 \ univ.biUnion N := by
          rcases hd2 with hd2_9 | hd2_10
          · -- d2 v2 = 9 => (freeC v2).card = 3, every u ∈ Uout has d4 u = 0!
            have hfc2 : (freeC y2).card = 3 := by
              have h1 := hfree_card y2; have h2 := ctx.deg12 y2; have h3 := hBrem y2 hv2B
              have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 /\ y2 ∈ e) (univ.biUnion N)
              have h9 := hd2_9; dsimp only [rem] at h3; dsimp only [d2] at h9 h2; omega
            have hU_d40 : ∀ u ∈ Uout, ctx.d4 u = 0 /\ (freeC u).card = 4 := fun u huU => by
              have hup := hout_props u (mem_sdiff.mp huU).1 (mem_sdiff.mp huU).2
              have hdj2 := hedge_disj u y2 (fun h => (mem_sdiff.mp huU).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))) (hU_both u huU).2.1
              have hle7 : (freeC u ∪ freeC y2).card <= 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
              rw [card_union_of_disjoint hdj2] at hle7
              rcases hup.2.2.2 with ⟨h0, _, h4⟩ | ⟨_, _, h5⟩
              · exact ⟨h0, h4⟩
              · omega
            have hUeq : Uout = {u₀} := by
              ext u; simp only [mem_singleton]; constructor
              · intro huU; by_contra hne
                have hsub : ({y0, y1, u₀, u} : B13) ⊆ univ.filter fun x => ctx.d4 x = 0 := fun x hx => by
                  refine mFr ⟨mem_univ x, ?_⟩
                  rcases mI hx with rfl | h'; exact hd4_v0
                  rcases mI h' with rfl | h''; exact hd4_v1
                  rcases mI h'' with rfl | h'''; exact (hU_d40 x hu0U).1
                  rw [mS h''']; exact (hU_d40 u huU).1
                have hu0_nv0 : u₀ ≠ y0 := fun h => hu0T (h ▸ mem_insert_self _ _)
                have hu0_nv1 : u₀ ≠ y1 := fun h => hv1_notB (h ▸ hu0B)
                have hu_nv0 : u ≠ y0 := fun h => (mem_sdiff.mp huU).2 (h ▸ mem_insert_self _ _)
                have hu_nv1 : u ≠ y1 := fun h => hv1_notB (h ▸ (mem_sdiff.mp huU).1)
                have hc4 : ({y0, y1, u₀, u} : B13).card = 4 := by
                  rw [card_insert_of_notMem (by simp [h01, hu0_nv0.symm, hu_nv0.symm]),
                      card_insert_of_notMem (by simp [hu0_nv1.symm, hu_nv1.symm]), card_pair (Ne.symm hne)]
                have := (card_le_card hsub).trans hd4b.1; omega
              · rintro rfl; exact hu0U
            have hno02 : ({y0, y2} : B13) ∉ L2 \ univ.biUnion N := fun h02m => by
              have hdj02 := hedge_disj y0 y2 h02 h02m
              have hdj_u0 := hedge_disj u₀ y0 (fun h => hu0T (h ▸ mem_insert_self _ _)) hu0b.1
              have hdj_u2 := hedge_disj u₀ y2 (fun h => hu0T (h ▸ mem_insert_of_mem (mem_singleton_self _))) hu0b.2.1
              have hdj_all : Disjoint (freeC u₀) (freeC y0 ∪ freeC y2) := disjoint_union_right.mpr ⟨hdj_u0, hdj_u2⟩
              have hle7 : (freeC u₀ ∪ (freeC y0 ∪ freeC y2)).card <= 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
              rw [card_union_of_disjoint hdj_all, card_union_of_disjoint hdj02, (hU_d40 u₀ hu0U).2, hfc0, hfc2] at hle7; omega
            exact ⟨hUeq, hno02⟩
          · -- d2 v2 = 10 => v0, v1, v2 ALL have d4 = 0 => card = 3 => d4_zero_bounds.2!
            have hd4_v2 : ctx.d4 y2 = 0 := by have := ctx.deg12 y2; omega
            have hZ3 : (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card = 3 := by
              have hsub : ({y0, y1, y2} : B13) ⊆ univ.filter fun x => ctx.d4 x = 0 := fun x hx => by
                refine mFr ⟨mem_univ x, ?_⟩
                rcases mI hx with rfl | h'; exact hd4_v0
                rcases mI h' with rfl | h''; exact hd4_v1
                rw [mS h'']; exact hd4_v2
              have hge3 : 3 <= (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card := by
                have hc3 : ({y0, y1, y2} : B13).card = 3 := by
                  rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
                exact hc3 ▸ card_le_card hsub
              have := hd4b.1; omega
            have hprops := hd4b.2 hZ3
            have hfc2 : (freeC y2).card = 2 := by
              have h1 := hfree_card y2; have h2 := ctx.deg12 y2; have h3 := hBrem y2 hv2B
              have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 /\ y2 ∈ e) (univ.biUnion N)
              have h10 := hd2_10; dsimp only [rem] at h3; dsimp only [d2] at h10 h2; omega
            have hU_eq_inS : ∀ u ∈ Uout, ctx.d4 u = 2 /\ ctx.d3 u = 0 /\
                ctx.inS u = freeC y0 /\ ctx.inS u = freeC y2 := fun u huU => by
              have hup := hout_props u (mem_sdiff.mp huU).1 (mem_sdiff.mp huU).2
              have hd4_2 : ctx.d4 u = 2 /\ ctx.d3 u = 0 /\ (freeC u).card = 5 := by
                rcases hup.2.2.2 with ⟨h0, _, _⟩ | h2
                · exfalso
                  have hu_nv0 : u ≠ y0 := fun h => (mem_sdiff.mp huU).2 (h ▸ mem_insert_self _ _)
                  have hu_nv1 : u ≠ y1 := fun h => hv1_notB (h ▸ (mem_sdiff.mp huU).1)
                  have hu_nv2 : u ≠ y2 := fun h => (mem_sdiff.mp huU).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
                  have hsub : ({u, y0, y1, y2} : B13) ⊆ univ.filter fun x => ctx.d4 x = 0 := fun x hx => by
                    refine mFr ⟨mem_univ x, ?_⟩
                    rcases mI hx with rfl | h'; exact h0
                    rcases mI h' with rfl | h''; exact hd4_v0
                    rcases mI h'' with rfl | h'''; exact hd4_v1
                    rw [mS h''']; exact hd4_v2
                  have hc4 : ({u, y0, y1, y2} : B13).card = 4 := by
                    rw [card_insert_of_notMem (by simp [hu_nv0, hu_nv1, hu_nv2]),
                        card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
                  have := (card_le_card hsub).trans hd4b.1; omega
                · exact h2
              have hdj0 := hedge_disj u y0 (fun h => (mem_sdiff.mp huU).2 (h ▸ mem_insert_self _ _)) (hU_both u huU).1
              have hdj2 := hedge_disj u y2 (fun h => (mem_sdiff.mp huU).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))) (hU_both u huU).2.1
              have hsub0 : freeC y0 ⊆ ctx.inS u := fun c hc => by
                have hn : c ∉ freeC u := disjoint_right.mp hdj0 hc
                rw [hup.2.2.1, mem_compl] at hn; push Not at hn; exact hn
              have hsub2 : freeC y2 ⊆ ctx.inS u := fun c hc => by
                have hn : c ∉ freeC u := disjoint_right.mp hdj2 hc
                rw [hup.2.2.1, mem_compl] at hn; push Not at hn; exact hn
              have hinSc : (ctx.inS u).card = 2 := by rw [ctx.inS_card u, hd4_2.1, hd4_2.2.1]
              exact ⟨hd4_2.1, hd4_2.2.1,
                (eq_of_subset_of_card_le hsub0 (by rw [hinSc, hfc0])).symm,
                (eq_of_subset_of_card_le hsub2 (by rw [hinSc, hfc2])).symm⟩
            have hUeq : Uout = {u₀} := by
              ext u; simp only [mem_singleton]; constructor
              · intro huU
                have h1 := hU_eq_inS u huU; have h2 := hU_eq_inS u₀ hu0U
                exact hprops.2.2 u u₀ h1.1 h1.2.1 h2.1 h2.2.1 (h1.2.2.1.trans h2.2.2.1.symm)
              · rintro rfl; exact hu0U
            have hno02 : ({y0, y2} : B13) ∉ L2 \ univ.biUnion N := fun h02m => by
              have hdj02 := hedge_disj y0 y2 h02 h02m
              have h1 := hU_eq_inS u₀ hu0U
              have heq : freeC y0 = freeC y2 := h1.2.2.1.symm.trans h1.2.2.2
              obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (freeC y0).card)
              exact disjoint_left.mp hdj02 hc (heq ▸ hc)
            exact ⟨hUeq, hno02⟩
        refine ⟨y2, hv2B, (hM_le_L y2).trans ?_⟩
        have hsub1 : ((L2 \ univ.biUnion N).filter fun e => y2 ∈ e /\ e ⊆ B) ⊆ {{u₀, y2}} := fun e he => by
          obtain ⟨hes, hv2e, heB⟩ := mF he
          have hec : e.card = 2 := (mF (mem_sdiff.mp hes).1).2
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hec
          obtain ⟨w, hwne, heeq⟩ : ∃ w, w ≠ y2 /\ ({x, y} : B13) = {w, y2} := by
            rcases mI hv2e with rfl | h'; exact ⟨y, hxy.symm, pair_comm _ _⟩
            rw [mS h']; exact ⟨x, hxy, rfl⟩
          have hwB : w ∈ B := heB (heeq ▸ mem_insert_self _ _)
          have hweq : w = u₀ := by
            by_cases hwT : w ∈ ({y0, y2} : B13)
            · rcases mI hwT with rfl | h'
              · exfalso; exact hU_and_no02.2 (heeq ▸ hes)
              · exact absurd (mS h') hwne
            · exact mS (hU_and_no02.1 ▸ mem_sdiff.mpr ⟨hwB, hwT⟩)
          rw [heeq, hweq]; exact mem_singleton_self _
        exact (card_le_card hsub1).trans (by rw [card_singleton])
end C2
namespace SK
lemma R_empty_k7_101010 (sc : SK 7) {y0 y1 y2 : Fin 13}
    (h01 : y0 ≠ y1) (h02 : y0 ≠ y2) (h12 : y1 ≠ y2)
    (hP3 : sc.ctx.P = {y0, y1, y2})
    (hd0 : sc.ctx.d2 y0 = 10) (hd1 : sc.ctx.d2 y1 = 10) (hd2 : sc.ctx.d2 y2 = 10)
    (hneed0 : sc.need y0 = 4) (hneed1 : sc.need y1 = 5) (hneed2 : sc.need y2 = 4)
    (hfix : sc.fm = ∅)
    (ha_le1 : ∀ c : Fin 7, sc.ctx.a c <= 1)
    {R : Finset (Fin 7)} (hRne : R.Nonempty) (hstuck : ∀ c ∈ R, ¬ sc.CL R c) :
    False := by
  have hv0P : y0 ∈ sc.ctx.P := hP3 ▸ by simp
  have hv1P : y1 ∈ sc.ctx.P := hP3 ▸ by simp
  have hv2P : y2 ∈ sc.ctx.P := hP3 ▸ by simp
  have hAc_sub3 : ∀ c : Fin 7, sc.A c ⊆ {y0, y1, y2} := fun c => hP3 ▸ sc.hAsub c
  have hAc_ne : ∀ c ∈ R, (sc.A c).Nonempty := fun c hcR => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hstuck c hcR fun b hb1 hble => by rw [hemp, card_empty] at hble; omega
  have hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c := fun c hcR => by
    by_contra hlt
    have hw4 : sc.ctx.w c <= 4 := by have := sc.ctx.hw_eq c; omega
    have hdg0 : sc.dR R y0 <= 4 := (sc.dR_le_need hv0P).trans (by omega)
    have hdg1 : sc.dR R y1 <= 5 := (sc.dR_le_need hv1P).trans (by omega)
    have hdg2 : sc.dR R y2 <= 4 := (sc.dR_le_need hv2P).trans (by omega)
    have hav6 : ∀ v ∈ sc.A c, 6 <= sc.ctx.av v c := fun v hvA => by
      have hsub := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      rcases mI (hAc_sub3 c hvA) with rfl | h'; omega
      rcases mI h' with rfl | h''; omega; have hv2 := mS h''; subst hv2; omega
    apply hstuck c hcR; intro b hb1 hble
    have hAc3 : (sc.A c).card <= 3 := (card_le_card (sc.hAsub c)).trans sc.ctx.P_card_bounds.2
    by_cases hb2 : b <= 2
    · have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + b) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hvA; have := hav6 v hvA
        rcases mI (hAc_sub3 c hvA) with rfl | h'; omega
        rcases mI h' with rfl | h''; omega; have hv2 := mS h''; subst hv2; omega
      rw [hemp, card_empty]; omega
    · have hb3 : b = 3 := by omega
      subst hb3
      have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.dR R v + 3) ⊆ {y1} := fun v hv => by
        obtain ⟨hvA, hlt'⟩ := mF hv; have := hav6 v hvA
        rcases mI (hAc_sub3 c hvA) with rfl | h'; omega
        rcases mI h' with rfl | h''; exact mem_singleton_self _
        have hv2 := mS h''; subst hv2; omega
      have := (card_le_card hsub).trans (by rw [card_singleton]); omega
  have hdeg1_le4 : sc.dR R y1 <= 4 := sc.dR1_le4_k7 hv1P hd1 hneed1 hfix hstuck hw6
  have hno_v0_wit : ∀ c ∈ R, y0 ∈ sc.A c -> 2 <= (sc.A c).card -> sc.dR R y0 + 1 <= sc.ctx.av y0 c := fun c hcR hv0A hAc2 => by
    by_contra hlt; exact sc.kill_v0_d10_of_wit hv0P hd0 (by omega) hfix hw6 hcR hv0A hAc2 (by omega)
  have hno_v2_wit : ∀ c ∈ R, y2 ∈ sc.A c -> 2 <= (sc.A c).card -> sc.dR R y2 + 1 <= sc.ctx.av y2 c := fun c hcR hv2A hAc2 => by
    by_contra hlt; exact sc.kill_v0_d10_of_wit hv2P hd2 (by omega) hfix hw6 hcR hv2A hAc2 (by omega)
  have hd1_pos : 1 <= sc.dR R y1 := by
    by_contra h0
    have hsub02 : ∀ c ∈ R, sc.A c ⊆ {y0, y2} := fun c hcR x hx => by
      rcases mI (hAc_sub3 c hx) with rfl | h'; exact mem_insert_self _ _
      rcases mI h' with rfl | h''; have := sc.dR_pos_of_mem hcR hx; omega
      exact mem_insert_of_mem h''
    by_cases hd0p : 1 <= sc.dR R y0
    · obtain ⟨c0g, hc0gR, hc0g0A, hc0gav⟩ := sc.hex_good_v0_d10 hv0P hd0 (by omega) hfix hw6 hd0p
      by_cases hv2A : y2 ∈ sc.A c0g
      · have hAeq : sc.A c0g = {y0, y2} := eq_of_subset_of_card_le (hsub02 c0g hc0gR) (card_le_card fun x hx => by
          rcases mI hx with rfl | h'; exact hc0g0A; rw [mS h']; exact hv2A)
        have hav0 := hno_v0_wit c0g hc0gR hc0g0A (by rw [hAeq, card_pair h02])
        have hav2 := hno_v2_wit c0g hc0gR hv2A (by rw [hAeq, card_pair h02])
        apply hstuck c0g hc0gR; intro b hb1 hble; rw [hAeq, card_pair h02] at hble
        have hemp : ((sc.A c0g).filter fun v => sc.ctx.av v c0g + 1 < sc.dR R v + b) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hvA; rw [hAeq] at hvA
          rcases mI hvA with rfl | h'; omega; rw [mS h']; omega
        rw [hemp, card_empty]; omega
      · have hAeq : sc.A c0g = {y0} := by
          ext x; simp only [mem_singleton]; constructor
          · intro hx; rcases mI (hsub02 c0g hc0gR hx) with rfl | h'; rfl
            rw [mS h'] at hx; exact absurd hx hv2A
          · rintro rfl; exact hc0g0A
        apply hstuck c0g hc0gR; intro b hb1 hble; rw [hAeq, card_singleton] at hble
        have hb1' : b = 1 := by omega
        subst hb1'; rw [hAeq]
        have hemp : ({y0} : B13).filter (fun v => sc.ctx.av v c0g + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
        rw [hemp, card_empty]; omega
    · have hd2p : 1 <= sc.dR R y2 := by
        obtain ⟨c, hcR⟩ := hRne; obtain ⟨x, hx⟩ := hAc_ne c hcR
        rcases mI (hsub02 c hcR hx) with rfl | h'
        · have := sc.dR_pos_of_mem hcR hx; omega
        · rw [mS h'] at hx; exact sc.dR_pos_of_mem hcR hx
      obtain ⟨c2g, hc2gR, hc2g2A, hc2gav⟩ := sc.hex_good_v0_d10 hv2P hd2 (by omega) hfix hw6 hd2p
      have hAeq : sc.A c2g = {y2} := by
        ext x; simp only [mem_singleton]; constructor
        · intro hx; rcases mI (hsub02 c2g hc2gR hx) with rfl | h'
          · have := sc.dR_pos_of_mem hc2gR hx; omega
          · exact mS h'
        · rintro rfl; exact hc2g2A
      apply hstuck c2g hc2gR; intro b hb1 hble; rw [hAeq, card_singleton] at hble
      have hb1' : b = 1 := by omega
      subst hb1'; rw [hAeq]
      have hemp : ({y2} : B13).filter (fun v => sc.ctx.av v c2g + 1 < sc.dR R v + 1) = ∅ := by
        rw [filter_eq_empty_iff]; intro v hv; rw [mS hv]; omega
      rw [hemp, card_empty]; omega
  obtain ⟨c1g, hc1gR, hc1g1A, hc1gav⟩ := sc.hex_good_v1_d10 hv1P hd1 hneed1 hfix hw6 hdeg1_le4 hd1_pos
  have hc1g_all : sc.A c1g = {y0, y1, y2} /\ sc.ctx.av y0 c1g = sc.dR R y0 + 1 /\
      sc.ctx.av y1 c1g <= sc.dR R y1 + 1 /\ sc.ctx.av y2 c1g = sc.dR R y2 + 1 := by
    have hAeq : sc.A c1g = {y0, y1, y2} := by
      by_contra hne3
      have hAc_le2 : (sc.A c1g).card <= 2 := by
        have hlt : (sc.A c1g).card < ({y0, y1, y2} : B13).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAc_sub3 c1g, hne3⟩)
        rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12] at hlt; omega
      apply hstuck c1g hc1gR; intro b hb1 hble
      by_cases hb1' : b = 1
      · subst hb1'
        have hemp : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hvA
          rcases mI (hAc_sub3 c1g hvA) with rfl | h'
          · have h2 : 2 <= (sc.A c1g).card := (by rw [card_pair h01] : 2 = ({v, y1} : B13).card).trans_le
              (card_le_card fun x hx => by rcases mI hx with rfl | hx'; exact hvA; rw [mS hx']; exact hc1g1A)
            have := hno_v0_wit c1g hc1gR hvA h2; omega
          · rcases mI h' with rfl | h''
            · omega
            · have hv2 := mS h''; subst hv2
              have h2 : 2 <= (sc.A c1g).card := (by rw [card_pair h12] : 2 = ({y1, v} : B13).card).trans_le
                (card_le_card fun x hx => by rcases mI hx with rfl | hx'; exact hc1g1A; rw [mS hx']; exact hvA)
              have := hno_v2_wit c1g hc1gR hvA h2; omega
        rw [hemp, card_empty]; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv
          rcases mI (hAc_sub3 c1g hvA) with rfl | h'
          · have := hno_v0_wit c1g hc1gR hvA (by omega); omega
          · rcases mI h' with rfl | h''
            · exact mem_singleton_self _
            · rw [mS h''] at hvA hlt; have := hno_v2_wit c1g hc1gR hvA (by omega); omega
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    have hAc3 : (sc.A c1g).card = 3 := by rw [hAeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
    have hv0A : y0 ∈ sc.A c1g := hAeq ▸ by simp
    have hv2A : y2 ∈ sc.A c1g := hAeq ▸ by simp
    have hav0 := hno_v0_wit c1g hc1gR hv0A (by omega)
    have hav2 := hno_v2_wit c1g hc1gR hv2A (by omega)
    have hfail := hstuck c1g hc1gR; dsimp only [CL] at hfail; push Not at hfail
    obtain ⟨b, hb1, hble, hbad⟩ := hfail
    have hb3 : b = 3 := by
      by_contra hne3
      by_cases hb1' : b = 1
      · subst hb1'
        have hemp : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 1) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hvA; rw [hAeq] at hvA
          rcases mI hvA with rfl | h'; omega
          rcases mI h' with rfl | h''; omega; rw [mS h'']; omega
        rw [hemp, card_empty] at hbad; omega
      · have hb2 : b = 2 := by omega
        subst hb2
        have hsub : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
          obtain ⟨hvA, hlt⟩ := mF hv; rw [hAeq] at hvA
          rcases mI hvA with rfl | h'; omega
          rcases mI h' with rfl | h''; exact mem_singleton_self _
          rw [mS h''] at hlt; omega
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    subst hb3
    have heq : ((sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3) = sc.A c1g :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have h0m : y0 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hv0A
    have h1m : y1 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hc1g1A
    have h2m : y2 ∈ (sc.A c1g).filter fun v => sc.ctx.av v c1g + 1 < sc.dR R v + 3 := by rw [heq]; exact hv2A
    have := (mF h0m).2; have := (mF h1m).2; have := (mF h2m).2
    exact ⟨hAeq, by omega, by omega, by omega⟩
  have hAc3 : (sc.A c1g).card = 3 := by rw [hc1g_all.1, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hv0_c1g : y0 ∈ sc.A c1g := hc1g_all.1 ▸ by simp
  have hv2_c1g : y2 ∈ sc.A c1g := hc1g_all.1 ▸ by simp
  let M2 := univ.filter fun c : Fin 7 => 2 <= sc.ctx.m c
  let Z0 := univ.filter fun c : Fin 7 => y0 ∉ sc.A c /\ y0 ∉ sc.ctx.S c
  let Z1 := univ.filter fun c : Fin 7 => y1 ∉ sc.A c /\ y1 ∉ sc.ctx.S c
  let Z2 := univ.filter fun c : Fin 7 => y2 ∉ sc.A c /\ y2 ∉ sc.ctx.S c
  let RA0 := R.filter fun c => y0 ∈ sc.A c
  let RA1 := R.filter fun c => y1 ∈ sc.A c
  let RA2 := R.filter fun c => y2 ∈ sc.A c
  have hR_sub_M2 : R ⊆ M2 := fun c hc => mFr ⟨mem_univ _, by
    have := hw6 c hc; have := sc.ctx.hw_eq c; have := ha_le1 c; dsimp only [C2.m]; omega⟩
  have hU_le5 : ∀ U : Finset (Fin 7), (∀ c ∈ U, 2 <= sc.ctx.m c) -> U.card <= 5 := fun U hUm => by
    have h1 : 2 * U.card <= ∑ c ∈ U, sc.ctx.m c := by
      calc 2 * U.card = ∑ _c ∈ U, 2 := by simp [mul_comm]
        _ <= ∑ c ∈ U, sc.ctx.m c := sum_le_sum hUm
    have h2 : 7 - U.card <= ∑ c ∈ Uᶜ, sc.ctx.m c := by
      have hcc : Uᶜ.card = 7 - U.card := by rw [card_compl, Fintype.card_fin]
      calc 7 - U.card = ∑ _c ∈ Uᶜ, 1 := by rw [← hcc]; simp
        _ <= ∑ c ∈ Uᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
    have hadd := sum_add_sum_compl U sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
  have hin0 : (sc.ctx.inS y0).card = 1 := by have := sc.ctx.inS_card y0; have := sc.ctx.deg12 y0; omega
  have hin1 : (sc.ctx.inS y1).card = 1 := by have := sc.ctx.inS_card y1; have := sc.ctx.deg12 y1; omega
  have hin2 : (sc.ctx.inS y2).card = 1 := by have := sc.ctx.inS_card y2; have := sc.ctx.deg12 y2; omega
  obtain ⟨c00, hc00_eq⟩ := card_eq_one.mp hin0
  obtain ⟨c01, hc01_eq⟩ := card_eq_one.mp hin1
  obtain ⟨c02, hc02_eq⟩ := card_eq_one.mp hin2
  have hc00_S : y0 ∈ sc.ctx.S c00 := (mF (show c00 ∈ sc.ctx.inS y0 from hc00_eq ▸ mem_singleton_self c00)).2
  have hc01_S : y1 ∈ sc.ctx.S c01 := (mF (show c01 ∈ sc.ctx.inS y1 from hc01_eq ▸ mem_singleton_self c01)).2
  have hc02_S : y2 ∈ sc.ctx.S c02 := (mF (show c02 ∈ sc.ctx.inS y2 from hc02_eq ▸ mem_singleton_self c02)).2
  have hZcard : ∀ (v : Fin 13) (hvP : v ∈ sc.ctx.P),
      (univ.filter fun c : Fin 7 => v ∉ sc.A c /\ v ∉ sc.ctx.S c).card = 7 - sc.need v - (sc.ctx.inS v).card := fun v hvP => by
    let Av := univ.filter fun c : Fin 7 => v ∈ sc.A c
    let Zv := univ.filter fun c : Fin 7 => v ∉ sc.A c /\ v ∉ sc.ctx.S c
    have hu : Av ∪ (sc.ctx.inS v ∪ Zv) = univ := by
      ext c; simp only [Av, C2.inS, Zv, mem_union, mem_filter, mem_univ, true_and]
      by_cases hA : v ∈ sc.A c; exact ⟨fun _ => trivial, fun _ => Or.inl hA⟩
      by_cases hS : v ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl hS)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hA, hS⟩)⟩
    have hd1' : Disjoint Av (sc.ctx.inS v ∪ Zv) := disjoint_left.mpr fun c h1 h2 => by
      have hA := (mF h1).2
      rcases mem_union.mp h2 with hS | hZ; exact sc.not_mem_S_of_mem_A hA (mF hS).2; exact (mF hZ).2.1 hA
    have hd2' : Disjoint (sc.ctx.inS v) Zv := disjoint_left.mpr fun c hS hZ => (mF hZ).2.2 (mF hS).2
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin, sc.hAdeg v hvP] at hc
    dsimp only [Zv] at hc; omega
  have hZ0c : Z0.card = 2 := by rw [hZcard y0 hv0P, hneed0, hin0]
  have hZ1c : Z1.card = 1 := by rw [hZcard y1 hv1P, hneed1, hin1]
  have hZ2c : Z2.card = 2 := by rw [hZcard y2 hv2P, hneed2, hin2]
  have hZ0_sub_M2 : Z0 ⊆ M2 := fun cz hcz => by
    by_contra hnotM
    have hm1 : sc.ctx.m cz = 1 := by have := sc.ctx.m_ge1 cz; by_contra h; exact hnotM (mFr ⟨mem_univ _, by omega⟩)
    have hw4 : sc.ctx.w cz <= 4 := by have := sc.ctx.hw_eq cz; have := ha_le1 cz; dsimp only [C2.m] at hm1; omega
    have hav6 : 6 <= sc.ctx.av y0 cz := by have := sc.ctx.av_ge_sub y0 cz (mF hcz).2.2; omega
    have hne : c1g ≠ cz := fun h => hnotM (h ▸ hR_sub_M2 hc1gR)
    have hAcz_le2 : (sc.A cz).card <= 2 := by
      have hsub : sc.A cz ⊆ sc.ctx.P.erase y0 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz).2.1 (h ▸ hx), sc.hAsub cz hx⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv0P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hsw := sc.hswap y0 hv0P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hv0_c1g (by omega) (mF hcz).2.1
    have := sc.dR_le_need (R := R) hv0P; omega
  have hZ2_sub_M2 : Z2 ⊆ M2 := fun cz hcz => by
    by_contra hnotM
    have hm1 : sc.ctx.m cz = 1 := by have := sc.ctx.m_ge1 cz; by_contra h; exact hnotM (mFr ⟨mem_univ _, by omega⟩)
    have hw4 : sc.ctx.w cz <= 4 := by have := sc.ctx.hw_eq cz; have := ha_le1 cz; dsimp only [C2.m] at hm1; omega
    have hav6 : 6 <= sc.ctx.av y2 cz := by have := sc.ctx.av_ge_sub y2 cz (mF hcz).2.2; omega
    have hne : c1g ≠ cz := fun h => hnotM (h ▸ hR_sub_M2 hc1gR)
    have hAcz_le2 : (sc.A cz).card <= 2 := by
      have hsub : sc.A cz ⊆ sc.ctx.P.erase y2 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz).2.1 (h ▸ hx), sc.hAsub cz hx⟩
      have hle := card_le_card hsub; rw [card_erase_of_mem hv2P] at hle; have := sc.ctx.P_card_bounds.2; omega
    have hsw := sc.hswap y2 hv2P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
      hv2_c1g (by omega) (mF hcz).2.1
    have := sc.dR_le_need (R := R) hv2P; omega
  have hdj0 : Disjoint RA0 Z0 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
  have hdj2 : Disjoint RA2 Z2 := disjoint_left.mpr fun c h1 h2 => (mF h2).2.1 (mF h1).2
  have hbon_M2 : ∀ (v : Fin 13) (c0 c : Fin 7), sc.ctx.d2 v = 10 -> v ∈ sc.ctx.S c0 -> v ∉ sc.ctx.S c ->
      sc.ctx.m c0 = 1 -> (sc.ctx.m c = 2 -> 4 <= sc.ctx.av v c) /\ (sc.ctx.m c = 3 -> 3 <= sc.ctx.av v c) :=
    fun v c0 c hdv hc0S hcnotS hm0 => by
      have hb0 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 v; omega) hc0S
      have hw0 : sc.ctx.w c0 = 3 := by have := sc.ctx.hw_eq c0; dsimp only [C2.m] at hm0; omega
      have hbon := sc.ctx.av_ge_bonus_single v c c0 hcnotS hc0S hm0
      have hw := sc.ctx.hw_eq c; have ha := ha_le1 c; dsimp only [C2.m]
      refine ⟨fun hm2 => ?_, fun hm3 => ?_⟩ <;> (split_ifs at hbon <;> omega)
  by_cases hall2 : ∀ c : Fin 7, sc.ctx.m c <= 2
  · -- REGIME A: M2.card = 5, every c ∈ M2 has w c <= 7 => av >= 3!
    have hM2_5 : M2.card = 5 := by
      have hle := hU_le5 M2 (fun c hc => (mF hc).2)
      have hsum : ∑ c : Fin 7, sc.ctx.m c <= 2 * M2.card + (7 - M2.card) := by
        rw [← sum_add_sum_compl M2 sc.ctx.m]
        have s1 : ∑ c ∈ M2, sc.ctx.m c <= 2 * M2.card := by
          calc ∑ c ∈ M2, sc.ctx.m c <= ∑ _c ∈ M2, 2 := sum_le_sum fun c _ => hall2 c
            _ = 2 * M2.card := by simp [mul_comm]
        have s2 : ∑ c ∈ M2ᶜ, sc.ctx.m c <= 7 - M2.card := by
          have hcc : M2ᶜ.card = 7 - M2.card := by rw [card_compl, Fintype.card_fin]
          calc ∑ c ∈ M2ᶜ, sc.ctx.m c <= ∑ _c ∈ M2ᶜ, 1 := sum_le_sum fun c hc => by
                have hnot := mem_compl.mp hc; by_contra hgt; exact hnot (mFr ⟨mem_univ c, by omega⟩)
            _ = 7 - M2.card := by rw [sum_const, smul_eq_mul, hcc]; omega
        omega
      have hsm := sc.ctx.sum_m_eq; clear * - hle hsum hsm; omega
    have hav_ge3 : ∀ (v : Fin 13) (c : Fin 7), sc.ctx.d2 v = 10 -> v ∉ sc.ctx.S c -> 3 <= sc.ctx.av v c := fun v c hdv hnS => by
      have := sc.ctx.av_ge_sub v c hnS; have := sc.ctx.hw_eq c; have := ha_le1 c; have := hall2 c; dsimp only [C2.m] at this; omega
    have hRA0_le3 : sc.dR R y0 <= 3 := by
      have hle := (card_le_card (union_subset (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1) hZ0_sub_M2)).trans (by omega : M2.card <= 5)
      rw [card_union_of_disjoint hdj0, hZ0c] at hle; change sc.dR R y0 + 2 <= 5 at hle; omega
    have hRA2_le3 : sc.dR R y2 <= 3 := by
      have hle := (card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)).trans (by omega : M2.card <= 5)
      rw [card_union_of_disjoint hdj2, hZ2c] at hle; change sc.dR R y2 + 2 <= 5 at hle; omega
    have hkill_d0_3 : sc.dR R y0 = 3 -> False := fun hd03 => by
      have hM2eq : RA0 ∪ Z0 = M2 := eq_of_subset_of_card_le
        (union_subset (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1) hZ0_sub_M2)
        (by rw [card_union_of_disjoint hdj0, hZ0c, hM2_5]; change 5 <= sc.dR R y0 + 2; omega)
      have hc00_notM2 : c00 ∉ M2 := fun hM => by
        rw [← hM2eq] at hM; rcases mem_union.mp hM with h1 | h2
        · exact sc.not_mem_S_of_mem_A (mF h1).2 hc00_S
        · exact (mF h2).2.2 hc00_S
      have hm00 : sc.ctx.m c00 = 1 := by have := sc.ctx.m_ge1 c00; by_contra h; exact hc00_notM2 (mFr ⟨mem_univ _, by omega⟩)
      have hav0_M2 : ∀ c ∈ M2, 4 <= sc.ctx.av y0 c := fun c hcM => by
        have hm2 : sc.ctx.m c = 2 := by have := (mF hcM).2; have := hall2 c; omega
        have hnS : y0 ∉ sc.ctx.S c := fun hS => by
          have hc_eq : c = c00 := mS (hc00_eq ▸ (mFr ⟨mem_univ c, hS⟩ : c ∈ sc.ctx.inS y0))
          exact hc00_notM2 (hc_eq ▸ hcM)
        exact (hbon_M2 y0 c00 c hd0 hc00_S hnS hm00).1 hm2
      have hZ0_v2 : ∀ cz ∈ Z0, y2 ∈ sc.A cz := fun cz hcz => by
        have hav4 := hav0_M2 cz (hZ0_sub_M2 hcz)
        have hne : c1g ≠ cz := fun h => (mF hcz).2.1 (h ▸ hv0_c1g)
        have hsw := sc.hswap y0 hv0P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hv0_c1g (by omega) (mF hcz).2.1
        have hAc2 : 2 <= (sc.A cz).card := by omega
        by_contra hnot2
        have hsub : sc.A cz ⊆ {y1} := fun x hx => by
          rcases mI (hAc_sub3 cz hx) with rfl | h'; exact absurd hx (mF hcz).2.1
          rcases mI h' with rfl | h''; exact mem_singleton_self _
          rw [mS h''] at hx; exact absurd hx hnot2
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      have hc1g_RA0 : c1g ∈ RA0 := mFr ⟨hc1gR, hv0_c1g⟩
      have her2 : (RA0.erase c1g).card = 2 := by rw [card_erase_of_mem hc1g_RA0]; change sc.dR R y0 - 1 = 2; omega
      have hex_not2 : ∃ c' ∈ RA0.erase c1g, y2 ∉ sc.A c' := by
        by_contra hall2A; push Not at hall2A
        have hsub : M2 ⊆ univ.filter fun c : Fin 7 => y2 ∈ sc.A c := fun c hcM => by
          refine mFr ⟨mem_univ c, ?_⟩
          rw [← hM2eq] at hcM; rcases mem_union.mp hcM with hRA | hZ
          · by_cases heq : c = c1g; exact heq ▸ hv2_c1g; exact hall2A c (mem_erase.mpr ⟨heq, hRA⟩)
          · exact hZ0_v2 c hZ
        have := (card_le_card hsub).trans (by rw [sc.hAdeg y2 hv2P, hneed2]); omega
      obtain ⟨c', hc'er, hc'not2⟩ := hex_not2
      have hc'RA0 := (mem_erase.mp hc'er).2
      have hc'R := (mF hc'RA0).1; have hc'0A := (mF hc'RA0).2
      have hav0_c' := hav0_M2 c' (hR_sub_M2 hc'R)
      have hsub01 : sc.A c' ⊆ {y0, y1} := fun x hx => by
        rcases mI (hAc_sub3 c' hx) with rfl | h'; exact mem_insert_self _ _
        rcases mI h' with rfl | h''; exact mem_insert_of_mem (mem_singleton_self _)
        rw [mS h''] at hx; exact absurd hx hc'not2
      have hv1_c' : y1 ∈ sc.A c' /\ sc.ctx.av y1 c' < sc.dR R y1 := by
        by_contra hno; push Not at hno
        apply hstuck c' hc'R; intro b hb1 hble
        have hAc2 : (sc.A c').card <= 2 := (card_le_card hsub01).trans card_le_two
        by_cases hb1' : b = 1
        · subst hb1'
          have hemp : ((sc.A c').filter fun v => sc.ctx.av v c' + 1 < sc.dR R v + 1) = ∅ := by
            rw [filter_eq_empty_iff]; intro v hvA
            rcases mI (hsub01 hvA) with rfl | h'; omega
            rw [mS h'] at hvA ⊢; have := hno hvA; omega
          rw [hemp, card_empty]; omega
        · have hb2 : b = 2 := by omega
          subst hb2
          have hsub : ((sc.A c').filter fun v => sc.ctx.av v c' + 1 < sc.dR R v + 2) ⊆ {y1} := fun v hv => by
            obtain ⟨hvA, hlt⟩ := mF hv
            rcases mI (hsub01 hvA) with rfl | h'; omega; exact h'
          have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      have hav1_ge3 := hav_ge3 y1 c' hd1 (sc.not_mem_S_of_mem_A hv1_c'.1)
      have hd1_4 : sc.dR R y1 = 4 := by omega
      have hav1_3 : sc.ctx.av y1 c' = 3 := by omega
      obtain ⟨cz1, hcz1_eq⟩ := card_eq_one.mp hZ1c
      have hcz1_mem : cz1 ∈ Z1 := hcz1_eq ▸ mem_singleton_self cz1
      have hAc'2 : (sc.A c').card = 2 := eq_of_subset_of_card_le hsub01 (card_le_card fun x hx => by
        rcases mI hx with rfl | h'; exact hc'0A; rw [mS h']; exact hv1_c'.1) ▸ card_pair h01
      have hcz1_M2 : cz1 ∈ M2 := by
        by_contra hnotM
        have hm1 : sc.ctx.m cz1 = 1 := by have := sc.ctx.m_ge1 cz1; by_contra h; exact hnotM (mFr ⟨mem_univ _, by omega⟩)
        have hw4 : sc.ctx.w cz1 <= 4 := by have := sc.ctx.hw_eq cz1; have := ha_le1 cz1; dsimp only [C2.m] at hm1; omega
        have hav6 : 6 <= sc.ctx.av y1 cz1 := by have := sc.ctx.av_ge_sub y1 cz1 (mF hcz1_mem).2.2; omega
        have hne : c' ≠ cz1 := fun h => hnotM (h ▸ hR_sub_M2 hc'R)
        have hAcz1_le2 : (sc.A cz1).card <= 2 := by
          have hsub : sc.A cz1 ⊆ sc.ctx.P.erase y1 := fun x hx => mem_erase.mpr ⟨fun h => (mF hcz1_mem).2.1 (h ▸ hx), sc.hAsub cz1 hx⟩
          have hle := card_le_card hsub; rw [card_erase_of_mem hv1P] at hle; have := sc.ctx.P_card_bounds.2; omega
        have hsw := sc.hswap y1 hv1P c' cz1 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
          hv1_c'.1 (by omega) (mF hcz1_mem).2.1
        omega
      have hcz1_notRA1 : cz1 ∉ RA1 := fun h => (mF hcz1_mem).2.1 (mF h).2
      have hM2eq1 : insert cz1 RA1 = M2 := eq_of_subset_of_card_le
        (insert_subset hcz1_M2 (fun c (hc : c ∈ RA1) => hR_sub_M2 (mF hc).1))
        (by rw [card_insert_of_notMem hcz1_notRA1, hM2_5]; change 5 <= sc.dR R y1 + 1; omega)
      have hc01_notM2 : c01 ∉ M2 := fun hM => by
        rw [← hM2eq1] at hM; rcases mI hM with rfl | h'
        · exact (mF hcz1_mem).2.2 hc01_S
        · exact sc.not_mem_S_of_mem_A (mF h').2 hc01_S
      have hm01 : sc.ctx.m c01 = 1 := by have := sc.ctx.m_ge1 c01; by_contra h; exact hc01_notM2 (mFr ⟨mem_univ _, by omega⟩)
      have hm_c' : sc.ctx.m c' = 2 := by have := (mF (hR_sub_M2 hc'R)).2; have := hall2 c'; omega
      have := (hbon_M2 y1 c01 c' hd1 hc01_S (sc.not_mem_S_of_mem_A hv1_c'.1) hm01).1 hm_c'
      omega
    have hd0_eq2 : sc.dR R y0 = 2 := by
      have hge3 := hav_ge3 y0 c1g hd0 (sc.not_mem_S_of_mem_A hv0_c1g)
      by_cases h3 : sc.dR R y0 = 3; exact absurd h3 hkill_d0_3; omega
    have hZ0_v2 : ∀ cz ∈ Z0, y2 ∈ sc.A cz := fun cz hcz => by
      by_contra hnot2
      have hAcz1 : (sc.A cz).card <= 1 := by
        have hsub : sc.A cz ⊆ {y1} := fun x hx => by
          rcases mI (hAc_sub3 cz hx) with rfl | h'; exact absurd hx (mF hcz).2.1
          rcases mI h' with rfl | h''; exact mem_singleton_self _
          rw [mS h''] at hx; exact absurd hx hnot2
        exact (card_le_card hsub).trans (by rw [card_singleton])
      have := sc.av_ge4_of_Ac3_Z_le1 hall2 hv0P hd0 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv0_c1g hAc3 (mF hcz).2.1 (mF hcz).2.2 hAcz1
      omega
    have hdj_Z0_Z2 : Disjoint Z0 Z2 := disjoint_left.mpr fun cz h0 h2 => (mF h2).2.1 (hZ0_v2 cz h0)
    have hc1g_notZ : c1g ∉ Z0 ∪ Z2 := fun h => by
      rcases mem_union.mp h with h0 | h2
      · exact (mF h0).2.1 hv0_c1g
      · exact (mF h2).2.1 hv2_c1g
    have hM2eq : insert c1g (Z0 ∪ Z2) = M2 := eq_of_subset_of_card_le
      (insert_subset (hR_sub_M2 hc1gR) (union_subset hZ0_sub_M2 hZ2_sub_M2))
      (by rw [card_insert_of_notMem hc1g_notZ, card_union_of_disjoint hdj_Z0_Z2, hZ0c, hZ2c, hM2_5])
    have hc00_notM2 : c00 ∉ M2 := fun hM => by
      rw [← hM2eq] at hM; rcases mI hM with rfl | hZ
      · exact sc.not_mem_S_of_mem_A hv0_c1g hc00_S
      · rcases mem_union.mp hZ with h0 | h2
        · exact (mF h0).2.2 hc00_S
        · -- c00 ∈ Z2 => v0 ∉ A c00 and v2 ∉ A c00 => (A c00).card <= 1!
          have hAc00_le1 : (sc.A c00).card <= 1 := by
            have hsub : sc.A c00 ⊆ {y1} := fun x hx => by
              rcases mI (hAc_sub3 c00 hx) with rfl | h'; exact absurd hc00_S (sc.not_mem_S_of_mem_A hx)
              rcases mI h' with rfl | h''; exact mem_singleton_self _
              rw [mS h''] at hx; exact absurd hx (mF h2).2.1
            exact (card_le_card hsub).trans (by rw [card_singleton])
          by_cases hd2_2 : sc.dR R y2 <= 2
          · have := sc.av_ge4_of_Ac3_Z_le1 hall2 hv2P hd2 (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
              hv2_c1g hAc3 (mF h2).2.1 (mF h2).2.2 hAc00_le1
            omega
          · have hd2_3 : sc.dR R y2 = 3 := by omega
            have hM2eq2 : RA2 ∪ Z2 = M2 := eq_of_subset_of_card_le
              (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)
              (by rw [card_union_of_disjoint hdj2, hZ2c, hM2_5]; change 5 <= sc.dR R y2 + 2; omega)
            have hc02_notM2 : c02 ∉ M2 := fun hM' => by
              rw [← hM2eq2] at hM'; rcases mem_union.mp hM' with h1' | h2'
              · exact sc.not_mem_S_of_mem_A (mF h1').2 hc02_S
              · exact (mF h2').2.2 hc02_S
            have hm02 : sc.ctx.m c02 = 1 := by have := sc.ctx.m_ge1 c02; by_contra h; exact hc02_notM2 (mFr ⟨mem_univ _, by omega⟩)
            have hm00 : sc.ctx.m c00 = 2 := by have := (mF (hZ2_sub_M2 h2)).2; have := hall2 c00; omega
            have hav2_c00 := (hbon_M2 y2 c02 c00 hd2 hc02_S (mF h2).2.2 hm02).1 hm00
            have hne : c1g ≠ c00 := fun h => sc.not_mem_S_of_mem_A (h ▸ hv0_c1g) hc00_S
            have hsw := sc.hswap y2 hv2P c1g c00 hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
              hv2_c1g (by omega) (mF h2).2.1
            omega
    have hm00 : sc.ctx.m c00 = 1 := by have := sc.ctx.m_ge1 c00; by_contra h; exact hc00_notM2 (mFr ⟨mem_univ _, by omega⟩)
    have hmc1g : sc.ctx.m c1g = 2 := by have := (mF (hR_sub_M2 hc1gR)).2; have := hall2 c1g; omega
    have := (hbon_M2 y0 c00 c1g hd0 hc00_S (sc.not_mem_S_of_mem_A hv0_c1g) hm00).1 hmc1g
    omega
  · -- REGIME B: ∃ cbig, 3 <= m cbig => M2.card <= 4!
    push Not at hall2
    obtain ⟨cbig, hcbig3⟩ := hall2
    have hcbig_M2 : cbig ∈ M2 := mFr ⟨mem_univ _, by omega⟩
    have hM2_le4 : M2.card <= 4 := by
      have h1 : 2 * (M2.card - 1) + 3 <= ∑ c ∈ M2, sc.ctx.m c := by
        conv_rhs => rw [← insert_erase hcbig_M2, sum_insert (notMem_erase _ _)]
        have hrest : 2 * (M2.erase cbig).card <= ∑ c ∈ M2.erase cbig, sc.ctx.m c := by
          calc 2 * (M2.erase cbig).card = ∑ _c ∈ M2.erase cbig, 2 := by simp [mul_comm]
            _ <= ∑ c ∈ M2.erase cbig, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_of_mem_erase hc)).2
        rw [card_erase_of_mem hcbig_M2] at hrest; have h3 : 3 <= sc.ctx.m cbig := by omega
        clear * - hrest h3; omega
      have h2 : 7 - M2.card <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
        have hcc : M2ᶜ.card = 7 - M2.card := by rw [card_compl, Fintype.card_fin]
        calc 7 - M2.card = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq
      have hposM : 1 <= M2.card := card_pos.mpr ⟨cbig, hcbig_M2⟩; clear * - h1 h2 hadd hsm hposM; omega
    have h3m3_false : ∀ S3 : Finset (Fin 7), S3.card = 3 -> (∀ c ∈ S3, 3 <= sc.ctx.m c) -> False := fun S3 hS3c hS3m => by
      have h1 : 9 <= ∑ c ∈ S3, sc.ctx.m c := by
        calc 9 = ∑ _c ∈ S3, 3 := by rw [sum_const, smul_eq_mul, hS3c]
          _ <= ∑ c ∈ S3, sc.ctx.m c := sum_le_sum hS3m
      have h2 : 4 <= ∑ c ∈ S3ᶜ, sc.ctx.m c := by
        have hcc : S3ᶜ.card = 4 := by rw [card_compl, Fintype.card_fin, hS3c]
        calc 4 = ∑ _c ∈ S3ᶜ, 1 := by rw [← hcc]; simp
          _ <= ∑ c ∈ S3ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
      have hadd := sum_add_sum_compl S3 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
    have hd0_le2 : sc.dR R y0 <= 2 := by
      have hle := (card_le_card (union_subset (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1) hZ0_sub_M2)).trans hM2_le4
      rw [card_union_of_disjoint hdj0, hZ0c] at hle; change sc.dR R y0 + 2 <= 4 at hle; omega
    have hd2_le2 : sc.dR R y2 <= 2 := by
      have hle := (card_le_card (union_subset (fun c (hc : c ∈ RA2) => hR_sub_M2 (mF hc).1) hZ2_sub_M2)).trans hM2_le4
      rw [card_union_of_disjoint hdj2, hZ2c] at hle; change sc.dR R y2 + 2 <= 4 at hle; omega
    have hd0_pos : 1 <= sc.dR R y0 := sc.dR_pos_of_mem hc1gR hv0_c1g
    have hd2_pos : 1 <= sc.dR R y2 := sc.dR_pos_of_mem hc1gR hv2_c1g
    have hZ02_inter : (Z0 ∩ Z2).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hdj : Disjoint Z0 Z2 := disjoint_iff_inter_eq_empty.mpr hemp
      have hc1g_not : c1g ∉ Z0 ∪ Z2 := fun h => by
        rcases mem_union.mp h with h0 | h2; exact (mF h0).2.1 hv0_c1g; exact (mF h2).2.1 hv2_c1g
      have hle := (card_le_card (insert_subset (hR_sub_M2 hc1gR) (union_subset hZ0_sub_M2 hZ2_sub_M2))).trans hM2_le4
      rw [card_insert_of_notMem hc1g_not, card_union_of_disjoint hdj, hZ0c, hZ2c] at hle; omega
    obtain ⟨cz, hcz_inter⟩ := hZ02_inter
    have hcz0 := (mem_inter.mp hcz_inter).1; have hcz2 := (mem_inter.mp hcz_inter).2
    have hAcz_le1 : (sc.A cz).card <= 1 := by
      have hsub : sc.A cz ⊆ {y1} := fun x hx => by
        rcases mI (hAc_sub3 cz hx) with rfl | h'; exact absurd hx (mF hcz0).2.1
        rcases mI h' with rfl | h''; exact mem_singleton_self _
        rw [mS h''] at hx; exact absurd hx (mF hcz2).2.1
      exact (card_le_card hsub).trans (by rw [card_singleton])
    have hav0_cz : sc.ctx.av y0 cz <= sc.dR R y0 := by
      by_cases h0 : sc.ctx.av y0 cz = 0; omega
      have hne : c1g ≠ cz := fun h => (mF hcz0).2.1 (h ▸ hv0_c1g)
      have hsw := sc.hswap y0 hv0P c1g cz hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
        hv0_c1g (by omega) (mF hcz0).2.1
      omega
    by_cases hd0_2 : sc.dR R y0 = 2
    · have hM2_4 : M2.card = 4 := by
        have hle := card_le_card (union_subset (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1) hZ0_sub_M2)
        rw [card_union_of_disjoint hdj0, hZ0c] at hle; change sc.dR R y0 + 2 <= M2.card at hle; omega
      have hM2eq : RA0 ∪ Z0 = M2 := eq_of_subset_of_card_le
        (union_subset (fun c (hc : c ∈ RA0) => hR_sub_M2 (mF hc).1) hZ0_sub_M2)
        (by rw [card_union_of_disjoint hdj0, hZ0c, hM2_4]; change 4 <= sc.dR R y0 + 2; omega)
      have hc00_notM2 : c00 ∉ M2 := fun hM => by
        rw [← hM2eq] at hM; rcases mem_union.mp hM with h1 | h2
        · exact sc.not_mem_S_of_mem_A (mF h1).2 hc00_S
        · exact (mF h2).2.2 hc00_S
      have hm00 : sc.ctx.m c00 = 1 := by have := sc.ctx.m_ge1 c00; by_contra h; exact hc00_notM2 (mFr ⟨mem_univ _, by omega⟩)
      have hm_cz_le3 : sc.ctx.m cz <= 3 := by
        by_contra hgt3
        have hczM : cz ∈ M2 := hZ0_sub_M2 hcz0
        have h1 : 10 <= ∑ c ∈ M2, sc.ctx.m c := by
          rw [← insert_erase hczM, sum_insert (notMem_erase _ _)]
          have hrest : 6 <= ∑ c ∈ M2.erase cz, sc.ctx.m c := by
            calc 6 = ∑ _c ∈ M2.erase cz, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hczM, hM2_4]
              _ <= ∑ c ∈ M2.erase cz, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_of_mem_erase hc)).2
          omega
        have h2 : 3 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
          have hcc : M2ᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hM2_4]
          calc 3 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
            _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
        have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
      have hcz_ge2 : 2 <= sc.ctx.m cz := (mF (hZ0_sub_M2 hcz0)).2
      have hbon := hbon_M2 y0 c00 cz hd0 hc00_S (mF hcz0).2.2 hm00
      by_cases hm2 : sc.ctx.m cz = 2
      · have := hbon.1 hm2; omega
      · have := hbon.2 (by omega); omega
    · -- d0 = 1 => av v0 c1g = 2 (=> m c1g >= 3) and av v0 cz <= 1 (=> m cz >= 3) => M2.card = 3 => M2 = insert c1g Z0 = insert c1g Z2 => Z0 = Z2 => 3 colors of m >= 3!
      have hd0_1 : sc.dR R y0 = 1 := by omega
      have hmc1g3 : 3 <= sc.ctx.m c1g := by
        have := sc.ctx.av_ge_sub y0 c1g (sc.not_mem_S_of_mem_A hv0_c1g); have := sc.ctx.hw_eq c1g; have := ha_le1 c1g; dsimp only [C2.m]; omega
      have hmcz3 : 3 <= sc.ctx.m cz := by
        have := sc.ctx.av_ge_sub y0 cz (mF hcz0).2.2; have := sc.ctx.hw_eq cz; have := ha_le1 cz; dsimp only [C2.m]; omega
      have hne_c1g_cz : c1g ≠ cz := fun h => (mF hcz0).2.1 (h ▸ hv0_c1g)
      have hM2_le3 : M2.card <= 3 := by
        by_contra hgt3; have hM24 : M2.card = 4 := by omega
        have hpair_sub : ({c1g, cz} : Finset (Fin 7)) ⊆ M2 := fun x hx => by
          rcases mI hx with rfl | h'; exact hR_sub_M2 hc1gR; rw [mS h']; exact hZ0_sub_M2 hcz0
        have h1 : 10 <= ∑ c ∈ M2, sc.ctx.m c := by
          rw [← sdiff_union_of_subset hpair_sub, sum_union disjoint_sdiff_self_left, sum_pair hne_c1g_cz]
          have hrest : 4 <= ∑ c ∈ M2 \ {c1g, cz}, sc.ctx.m c := by
            calc 4 = ∑ _c ∈ M2 \ {c1g, cz}, 2 := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hpair_sub, hM24, card_pair hne_c1g_cz]
              _ <= ∑ c ∈ M2 \ {c1g, cz}, sc.ctx.m c := sum_le_sum fun c hc => (mF (mem_sdiff.mp hc).1).2
          omega
        have h2 : 3 <= ∑ c ∈ M2ᶜ, sc.ctx.m c := by
          have hcc : M2ᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hM24]
          calc 3 = ∑ _c ∈ M2ᶜ, 1 := by rw [← hcc]; simp
            _ <= ∑ c ∈ M2ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
        have hadd := sum_add_sum_compl M2 sc.ctx.m; have hsm := sc.ctx.sum_m_eq; clear * - h1 h2 hadd hsm; omega
      have hc1g_notZ0 : c1g ∉ Z0 := fun h => (mF h).2.1 hv0_c1g
      have hc1g_notZ2 : c1g ∉ Z2 := fun h => (mF h).2.1 hv2_c1g
      have hM2eq0 : insert c1g Z0 = M2 := eq_of_subset_of_card_le (insert_subset (hR_sub_M2 hc1gR) hZ0_sub_M2)
        (by rw [card_insert_of_notMem hc1g_notZ0, hZ0c]; omega)
      have hM2eq2 : insert c1g Z2 = M2 := eq_of_subset_of_card_le (insert_subset (hR_sub_M2 hc1gR) hZ2_sub_M2)
        (by rw [card_insert_of_notMem hc1g_notZ2, hZ2c]; omega)
      have hZ0_eq_Z2 : Z0 = Z2 := by
        ext c; constructor
        · intro hc0
          have hcM : c ∈ insert c1g Z2 := hM2eq2.symm ▸ (hM2eq0 ▸ mem_insert_of_mem hc0)
          rcases mI hcM with rfl | h2; exact absurd hc0 hc1g_notZ0; exact h2
        · intro hc2
          have hcM : c ∈ insert c1g Z0 := hM2eq0.symm ▸ (hM2eq2 ▸ mem_insert_of_mem hc2)
          rcases mI hcM with rfl | h0; exact absurd hc2 hc1g_notZ2; exact h0
      exact h3m3_false (insert c1g Z0) (by rw [card_insert_of_notMem hc1g_notZ0, hZ0c]) fun c hc => by
        rcases mI hc with rfl | h0; exact hmc1g3
        have h2 : c ∈ Z2 := hZ0_eq_Z2 ▸ h0
        have hAc1 : (sc.A c).card <= 1 := by
          have hsub : sc.A c ⊆ {y1} := fun x hx => by
            rcases mI (hAc_sub3 c hx) with rfl | h'; exact absurd hx (mF h0).2.1
            rcases mI h' with rfl | h''; exact mem_singleton_self _
            rw [mS h''] at hx; exact absurd hx (mF h2).2.1
          exact (card_le_card hsub).trans (by rw [card_singleton])
        have hav_le1 : sc.ctx.av y0 c <= 1 := by
          by_cases hzero : sc.ctx.av y0 c = 0; omega
          have hne : c1g ≠ c := fun h => hc1g_notZ0 (h ▸ h0)
          have hsw := sc.hswap y0 hv0P c1g c hne (by rw [hfix]; exact notMem_empty _) (by rw [hfix]; exact notMem_empty _)
            hv0_c1g (by omega) (mF h0).2.1
          omega
        have := sc.ctx.av_ge_sub y0 c (mF h0).2.2; have := sc.ctx.hw_eq c; have := ha_le1 c; dsimp only [C2.m]; omega
end SK

namespace C2
lemma build_empty_precover_from_no_core {k : ℕ} (ctx : C2 k)
    (need : Fin 13 -> ℕ)
    (hneed_out : ∀ v, v ∉ ctx.P -> need v = 0)
    (hneed_le : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card)
    (hno_core : ∀ (sc : SK k), sc.ctx = ctx -> sc.need = need -> sc.fm = ∅ ->
      ∀ R : Finset (Fin k), R.Nonempty -> (∀ c ∈ R, ¬ sc.CL R c) -> False) :
    ∃ N0 : Fin k -> Finset B13,
      (∀ c, N0 c ⊆ ctx.L.filter fun e => e.card = 2) /\
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
      (∀ c, ∀ e ∈ N0 c, Disjoint e (ctx.S c)) /\
      (∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2)) /\
      (∀ v ∈ ctx.P, ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N0).card <= ctx.d2 v - need v) := by
  have hnl : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin k => c ∉ (∅ : Finset (Fin k)) /\ 1 <= ctx.av v c).card := fun v hv => by
    simpa only [notMem_empty, not_false_eq_true, true_and] using hneed_le v hv
  obtain ⟨sc, hsc_ctx, hsc_need, hsc_fix⟩ := ctx.exists_SK ∅ need hnl
  have hneed_A : ∀ v : Fin 13, need v <= (univ.filter fun c : Fin k => v ∈ sc.A c).card := fun v => by
    by_cases hvP : v ∈ ctx.P
    · rw [sc.hAdeg v (hsc_ctx ▸ hvP), hsc_need]
    · rw [hneed_out v hvP]; exact Nat.zero_le _
  have hnc : ∀ R : Finset (Fin k), R.Nonempty ->
      ∃ c ∈ R, ∀ b : ℕ, 1 <= b -> b <= (sc.A c).card ->
        ((sc.A c).filter fun v =>
          ((ctx.L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card + 1 <
          (R.filter fun c' => v ∈ sc.A c').card + b).card < b := fun R hRne => by
    by_contra hall; push Not at hall
    apply hno_core sc hsc_ctx hsc_need hsc_fix R hRne
    intro c hcR hcl
    obtain ⟨b, hb1, hble, hbad⟩ := hall c hcR
    have hcl' := hcl b hb1 hble
    subst hsc_ctx; exact absurd hcl' (not_lt.mpr hbad)
  obtain ⟨N0, hsub, hmatch, hdisjS, hpdisj, hcovN⟩ :=
    build_precover_empty_core ctx.L ctx.hlin ctx.S sc.A need hneed_A hnc
  refine ⟨N0, hsub, hmatch, hdisjS, hpdisj, fun v _ => ?_⟩
  have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 /\ v ∈ e) (univ.biUnion N0)
  have hcv := hcovN v
  dsimp only [d2]; omega
lemma trivial_forest_card_le2 (L : Finset B13) {T : B13} (hT2 : T.card <= 2) :
    ∀ B ⊆ T, B.Nonempty ->
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ ∅).filter fun e => x ∈ e /\ e ⊆ B).card <= 1 := by
  intro B hBT hBne
  obtain ⟨x, hxB⟩ := hBne
  refine ⟨x, hxB, ?_⟩
  have hB2 : B.card <= 2 := (card_le_card hBT).trans hT2
  have hsub : (((L.filter fun e => e.card = 2) \ ∅).filter fun e => x ∈ e /\ e ⊆ B) ⊆ {B} := fun e he => by
    obtain ⟨hes, _, heB⟩ := mF he
    have hec : e.card = 2 := (mF (mem_sdiff.mp hes).1).2
    exact mem_singleton.mpr (eq_of_subset_of_card_le heB (by omega))
  exact (card_le_card hsub).trans (by rw [card_singleton])
lemma solve_ctx {k : ℕ} (ctx : C2 k)
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 <= b.card, a ∈ M) /\
      (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
      ¬ ∃ (k' : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 <= b.card) -> Fin k') (N : Fin k' -> Finset B13),
        (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
        (∀ v, k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
        ∀ B, B ⊆ univ.filter (fun v =>
            k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
          B.Nonempty ->
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e /\ e ⊆ B).card <= 1) :
    False := by
  have hQsub : ctx.Q10 ⊆ ctx.P := fun v hv => mFr ⟨mem_univ v, by
    have := (mF hv).2; rcases ctx.hk_rng with rfl | rfl <;> omega⟩
  obtain ⟨q2, hq2sub, hq2c⟩ := exists_subset_card_eq ctx.hQ10
  obtain ⟨a₀, a₁, ha01, hq2eq⟩ := card_eq_two.mp hq2c
  have ha0Q : a₀ ∈ ctx.Q10 := hq2sub (hq2eq ▸ mem_insert_self _ _)
  have ha1Q : a₁ ∈ ctx.Q10 := hq2sub (hq2eq ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨y0, y1, h01, hv0Q, hv1Q, hd0_rng, hd1_10⟩ :
      ∃ y0 y1 : Fin 13, y0 ≠ y1 /\ y0 ∈ ctx.Q10 /\ y1 ∈ ctx.Q10 /\
        (ctx.d2 y0 = 12 \/ ctx.d2 y0 = 10) /\ ctx.d2 y1 = 10 := by
    have h0ge := (mF ha0Q).2; have h1ge := (mF ha1Q).2
    have h0le := ctx.d2_le12 a₀; have h0ne := ctx.d2_ne11 a₀
    have h1le := ctx.d2_le12 a₁; have h1ne := ctx.d2_ne11 a₁
    by_cases h12_1 : ctx.d2 a₁ = 12
    · have h0_10 : ctx.d2 a₀ = 10 := by
        by_contra hne10; exact ha01 (ctx.d2_12_unique (by omega) h12_1)
      exact ⟨a₁, a₀, ha01.symm, ha1Q, ha0Q, Or.inl h12_1, h0_10⟩
    · exact ⟨a₀, a₁, ha01, ha0Q, ha1Q, by omega, by omega⟩
  have hv0P : y0 ∈ ctx.P := hQsub hv0Q
  have hv1P : y1 ∈ ctx.P := hQsub hv1Q
  have hPbounds := ctx.P_card_bounds
  by_cases hP2c : ctx.P.card = 2
  · -- |P| = 2: P = {v0, v1}, need = (d2 v0 - (13 - k), k - 2), T = {v0}!
    have hPeq : ctx.P = {y0, y1} := (eq_of_subset_of_card_le
      (fun x hx => by rcases mI hx with rfl | h'; exact hv0P; rw [mS h']; exact hv1P)
      (by rw [card_pair h01, hP2c])).symm
    let need : Fin 13 -> ℕ := fun v =>
      if v = y0 then ctx.d2 y0 - (13 - k) else if v = y1 then k - 2 else 0
    have hneed_out : ∀ v, v ∉ ctx.P -> need v = 0 := fun v hv => by
      dsimp only [need]; rw [hPeq] at hv
      split_ifs with h0 h1
      · exact absurd (h0 ▸ mem_insert_self _ _) hv
      · exact absurd (h1 ▸ mem_insert_of_mem (mem_singleton_self _)) hv
      · rfl
    have hneed_le : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card := fun v hv => by
      rw [hPeq] at hv; dsimp only [need]
      rcases mI hv with rfl | h'
      · have hcu := ctx.can_use_all v; rw [if_pos rfl]; rcases hd0_rng with h12 | h10
        · have := hcu.1 h12; rcases ctx.hk_rng with rfl | rfl <;> omega
        · have := hcu.2.1 h10; rcases ctx.hk_rng with rfl | rfl <;> omega
      · rcases mS h' with rfl
        have hcu := ctx.can_use_all v; rw [if_neg h01.symm, if_pos rfl]
        have := hcu.2.1 hd1_10; rcases ctx.hk_rng with rfl | rfl <;> omega
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_rem⟩ :=
      ctx.build_empty_precover_from_no_core need hneed_out hneed_le fun sc hsc_ctx hsc_need hsc_fix R hRne hstuck => by
        subst hsc_ctx
        have hneed0 : sc.need y0 = sc.ctx.d2 y0 - (13 - k) := by rw [hsc_need]; simp [need]
        have hneed1 : sc.need y1 = k - 2 := by rw [hsc_need]; simp [need, h01.symm]
        have hsub2 : ∀ c ∈ R, sc.A c ⊆ {y0, y1} := fun c _ => hPeq ▸ sc.hAsub c
        have hdeg0_le : sc.dR R y0 <= sc.ctx.d2 y0 - (13 - k) := (sc.dR_le_need hv0P).trans (by omega)
        have hdeg1_le : sc.dR R y1 <= k - 2 := (sc.dR_le_need hv1P).trans (by omega)
        have hkr := sc.ctx.hk_rng
        rcases hkr with rfl | rfl
        · have hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c := sc.no_light_in_R_k7 h01 hv0P hv1P hd0_rng hd1_10
            (by omega) hneed1
            (fun v hv hne0 hne1 => by
              exfalso; rw [hPeq] at hv; rcases mI hv with rfl | h'
              · exact hne0 rfl
              · exact hne1 (mS h')) hstuck
          have hdeg1_4 := sc.dR1_le4_k7 hv1P hd1_10 hneed1 hsc_fix hstuck hw6
          exact sc.R_empty_P2_K h01 hv0P hv1P hd0_rng hd1_10 hneed0 hneed1 hsc_fix hRne hstuck hsub2 hw6 hdeg1_4
        · have hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c := sc.no_light_in_R_k8 h01 hv0P hv1P hd0_rng hd1_10
            (by omega) hneed1 hsc_fix
            (fun v hv hne0 hne1 => by
              exfalso; rw [hPeq] at hv; rcases mI hv with rfl | h'
              · exact hne0 rfl
              · exact hne1 (mS h'))
            (fun ⟨v, hvP, hnv2⟩ => by
              exfalso; rw [hPeq] at hvP; rcases mI hvP with rfl | h'
              · rcases hd0_rng with h | h <;> omega
              · rw [mS h'] at hnv2; omega) hstuck
          have hdeg1_4 := sc.dR1_le4_k8 hv1P hd1_10 hneed1 hsc_fix hstuck hw6
          exact sc.R_empty_P2_K h01 hv0P hv1P hd0_rng hd1_10 hneed0 hneed1 hsc_fix hRne hstuck hsub2 hw6 (by omega)
    exact ctx.close_from_precover hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj {y0}
      (singleton_subset_iff.mpr hv0P) ∅ (empty_subset _)
      (fun v hv => by
        have hr := hN0_rem v hv; rw [hPeq] at hv; dsimp only [need] at hr
        rcases mI hv with rfl | h'
        · rw [if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> rcases hd0_rng with h | h <;> omega
        · rcases mS h' with rfl; rw [if_neg h01.symm, if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> omega)
      (fun v hv hvT => by
        have hr := hN0_rem v hv; rw [hPeq] at hv; dsimp only [need] at hr
        rcases mI hv with rfl | h'
        · exact absurd (mem_singleton_self v) hvT
        · rcases mS h' with rfl; rw [if_neg h01.symm, if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> omega)
      (fun _ _ w₁ h1 w₂ h2 _ _ => (mS h1).trans (mS h2).symm)
      (trivial_forest_card_le2 ctx.L (by rw [card_singleton]; omega))
  · -- |P| = 3: extract v2 ∈ P \ {v0, v1}!
    have hP3c : ctx.P.card = 3 := by omega
    have hsd1 : (ctx.P \ {y0, y1}).card = 1 := by
      rw [card_sdiff_of_subset (fun x hx => by rcases mI hx with rfl | h'; exact hv0P; rw [mS h']; exact hv1P),
          hP3c, card_pair h01]
    obtain ⟨y2, hv2_eq⟩ := card_eq_one.mp hsd1
    have hv2sd : y2 ∈ ctx.P \ {y0, y1} := hv2_eq ▸ mem_singleton_self y2
    have hv2P : y2 ∈ ctx.P := (mem_sdiff.mp hv2sd).1
    have h02 : y0 ≠ y2 := fun h => (mem_sdiff.mp hv2sd).2 (h ▸ mem_insert_self _ _)
    have h12 : y1 ≠ y2 := fun h => (mem_sdiff.mp hv2sd).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hP3 : ctx.P = {y0, y1, y2} := by
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hxP; by_cases h01m : x ∈ ({y0, y1} : B13)
        · rcases mI h01m with rfl | h'; exact Or.inl rfl; exact Or.inr (Or.inl (mS h'))
        · exact Or.inr (Or.inr (mS (hv2_eq ▸ mem_sdiff.mpr ⟨hxP, h01m⟩)))
      · rintro (rfl | rfl | rfl); exact hv0P; exact hv1P; exact hv2P
    have hd2_lo : 14 - k <= ctx.d2 y2 := (mF hv2P).2
    have hsum_P_le : ctx.d2 y0 + ctx.d2 y1 + ctx.d2 y2 <= 51 - 3 * k := by
      have hpair := pair_eq_S_out ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.P
      dsimp only at hpair; rw [hP3c, ctx.hn3_eq] at hpair
      have hsum3 : ∑ v ∈ ctx.P, (ctx.L.filter fun e => e.card = 2 /\ v ∈ e).card = ctx.d2 y0 + ctx.d2 y1 + ctx.d2 y2 := by
        rw [hP3, sum_insert (by simp [h01, h02]), sum_pair h12]; dsimp only [d2]; omega
      rw [hsum3] at hpair; rcases ctx.hk_rng with rfl | rfl <;> omega
    rcases hd0_rng with hd0_12 | hd0_10
    · -- d2 v0 = 12 => k = 7, d2 v2 ∈ {7, 8}!
      have hk7 : k = 7 := by rcases ctx.hk_rng with rfl | rfl <;> omega
      subst hk7
      have hd2_hi8 : ctx.d2 y2 <= 8 := by omega
      let need : Fin 13 -> ℕ := fun v =>
        if v = y0 then 6 else if v = y1 then 5 else if v = y2 then ctx.d2 y2 - 6 else 0
      have hneed_out : ∀ v, v ∉ ctx.P -> need v = 0 := fun v hv => by
        dsimp only [need]; rw [hP3] at hv
        split_ifs with h0 h1 h2
        · exact absurd (h0 ▸ by simp) hv
        · exact absurd (h1 ▸ by simp) hv
        · exact absurd (h2 ▸ by simp) hv
        · rfl
      have hneed_le : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin 7 => 1 <= ctx.av v c).card := fun v hv => by
        rw [hP3] at hv; dsimp only [need]
        rcases mI hv with rfl | h'
        · have hcu := ctx.can_use_all v; rw [if_pos rfl]; have := hcu.1 hd0_12; omega
        · rcases mI h' with rfl | h''
          · have hcu := ctx.can_use_all v; rw [if_neg h01.symm, if_pos rfl]; have := hcu.2.1 hd1_10; omega
          · rcases mS h'' with rfl
            have hcu := ctx.can_use_all v; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl]
            by_cases h7 : ctx.d2 v = 7
            · have := hcu.2.2.2.2.1 h7; omega
            · have := hcu.2.2.2.1 (by omega); omega
      obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_rem⟩ :=
        ctx.build_empty_precover_from_no_core need hneed_out hneed_le fun sc hsc_ctx hsc_need hsc_fix R hRne hstuck => by
          subst hsc_ctx
          have hneed0 : sc.need y0 = 6 := by rw [hsc_need]; simp [need]
          have hneed1 : sc.need y1 = 5 := by rw [hsc_need]; simp [need, h01.symm]
          have hneed2 : sc.need y2 = sc.ctx.d2 y2 - 6 := by rw [hsc_need]; simp [need, h02.symm, h12.symm]
          have hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c := sc.no_light_in_R_k7 h01 hv0P hv1P (Or.inl hd0_12) hd1_10
            (by omega) hneed1
            (fun v hv hne0 hne1 => by
              rw [hP3] at hv; rcases mI hv with rfl | h'; exact absurd rfl hne0
              rcases mI h' with rfl | h''; exact absurd rfl hne1
              rw [mS h'']; exact ⟨hd2_lo, by omega, hneed2⟩) hstuck
          have hdeg1_4 := sc.dR1_le4_k7 hv1P hd1_10 hneed1 hsc_fix hstuck hw6
          exact sc.R_empty_P3_empty_d12 h01 h02 h12 hP3 hd0_12 hd1_10 hd2_lo hd2_hi8 hneed0 hneed1 hneed2 hsc_fix hRne hstuck hw6 hdeg1_4
      exact ctx.close_from_precover hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj {y0, y2}
        (fun x hx => by rcases mI hx with rfl | h'; exact hv0P; rw [mS h']; exact hv2P)
        ∅ (empty_subset _)
        (fun v hv => by
          have hr := hN0_rem v hv; rw [hP3] at hv; dsimp only [need] at hr
          rcases mI hv with rfl | h'; rw [if_pos rfl] at hr; omega
          rcases mI h' with rfl | h''; rw [if_neg h01.symm, if_pos rfl] at hr; omega
          rcases mS h'' with rfl; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl] at hr; omega)
        (fun v hv hvT => by
          have hr := hN0_rem v hv; rw [hP3] at hv; dsimp only [need] at hr
          rcases mI hv with rfl | h'; exact absurd (mem_insert_self _ _) hvT
          rcases mI h' with rfl | h''; rw [if_neg h01.symm, if_pos rfl] at hr; omega
          rw [mS h''] at hvT; exact absurd (mem_insert_of_mem (mem_singleton_self _)) hvT)
        (fun u huP w₁ hw1 w₂ hw2 hf1 hf2 => by
          have hdu6 : ctx.d2 u <= 6 := by by_contra hgt; exact huP (mFr ⟨mem_univ u, by omega⟩)
          have hfu : 3 <= 2 * ctx.d4 u + ctx.d3 u := by have := ctx.deg12 u; omega
          have hno_v2 : ¬ ((2 * ctx.d4 u + ctx.d3 u) + (2 * ctx.d4 y2 + ctx.d3 y2) <= 5) := by
            by_cases h7 : ctx.d2 y2 = 7
            · have := ctx.deg12 y2; omega
            · have h8 : ctx.d2 y2 = 8 := by omega
              have hd4_0 : ctx.d4 y0 = 0 := by have := ctx.deg12 y0; omega
              have hd4_1 : ctx.d4 y1 = 0 := by have := ctx.deg12 y1; omega
              have hd4_2 : ctx.d4 y2 = 0 := by have := ctx.deg12 y2; omega
              have hu_pos : 1 <= ctx.d4 u := by
                by_contra h0
                have hsub : ({u, y0, y1, y2} : B13) ⊆ univ.filter fun x => ctx.d4 x = 0 := fun x hx => by
                  refine mFr ⟨mem_univ x, ?_⟩
                  rcases mI hx with rfl | h'; omega
                  rcases mI h' with rfl | h''; exact hd4_0
                  rcases mI h'' with rfl | h'''; exact hd4_1
                  rw [mS h''']; exact hd4_2
                have hu0 : u ≠ y0 := fun h => huP (h ▸ hv0P)
                have hu1 : u ≠ y1 := fun h => huP (h ▸ hv1P)
                have hu2 : u ≠ y2 := fun h => huP (h ▸ hv2P)
                have hc4 : ({u, y0, y1, y2} : B13).card = 4 := by
                  rw [card_insert_of_notMem (by simp [hu0, hu1, hu2]), card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
                have := (card_le_card hsub).trans ctx.d4_zero_bounds.1; omega
              have := ctx.deg12 u; have := ctx.deg12 y2; omega
          rcases mI hw1 with rfl | h1' <;> rcases mI hw2 with rfl | h2'
          · rfl
          · rw [mS h2'] at hf2; exact absurd hf2 hno_v2
          · rw [mS h1'] at hf1; exact absurd hf1 hno_v2
          · rw [mS h1', mS h2'])
        (trivial_forest_card_le2 ctx.L card_le_two)
    · -- d2 v0 = 10, d2 v1 = 10!
      by_cases hd2_le23 : ctx.d2 y2 + 2 * k <= 23
      · -- ALL FIVE (10, 10, *) cases: k = 7 (d2 v2 ∈ {7,8,9}), k = 8 (d2 v2 ∈ {6,7})!
        let need : Fin 13 -> ℕ := fun v =>
          if v = y0 then k - 3 else if v = y1 then k - 2 else if v = y2 then ctx.d2 y2 - (13 - k) else 0
        have hneed_out : ∀ v, v ∉ ctx.P -> need v = 0 := fun v hv => by
          dsimp only [need]; rw [hP3] at hv
          split_ifs with h0 h1 h2
          · exact absurd (h0 ▸ by simp) hv
          · exact absurd (h1 ▸ by simp) hv
          · exact absurd (h2 ▸ by simp) hv
          · rfl
        have hneed_le : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin k => 1 <= ctx.av v c).card := fun v hv => by
          rw [hP3] at hv; dsimp only [need]
          rcases mI hv with rfl | h'
          · have hcu := ctx.can_use_all v; rw [if_pos rfl]; have := hcu.2.1 hd0_10; rcases ctx.hk_rng with rfl | rfl <;> omega
          · rcases mI h' with rfl | h''
            · have hcu := ctx.can_use_all v; rw [if_neg h01.symm, if_pos rfl]; have := hcu.2.1 hd1_10; rcases ctx.hk_rng with rfl | rfl <;> omega
            · rcases mS h'' with rfl
              have hcu := ctx.can_use_all v; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl]
              have hkr := ctx.hk_rng
              rcases hkr with rfl | rfl
              · by_cases h9 : ctx.d2 v = 9
                · have := hcu.2.2.1 h9; omega
                · by_cases h8 : ctx.d2 v = 8
                  · have := hcu.2.2.2.1 h8; omega
                  · have := hcu.2.2.2.2.1 (by omega); omega
              · by_cases h7 : ctx.d2 v = 7
                · have := hcu.2.2.2.2.1 h7; omega
                · have := hcu.2.2.2.2.2 (by omega); omega
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_rem⟩ :=
          ctx.build_empty_precover_from_no_core need hneed_out hneed_le fun sc hsc_ctx hsc_need hsc_fix R hRne hstuck => by
            subst hsc_ctx
            have hneed0 : sc.need y0 = k - 3 := by rw [hsc_need]; simp [need]
            have hneed1 : sc.need y1 = k - 2 := by rw [hsc_need]; simp [need, h01.symm]
            have hneed2 : sc.need y2 = sc.ctx.d2 y2 - (13 - k) := by rw [hsc_need]; simp [need, h02.symm, h12.symm]
            have hkr := sc.ctx.hk_rng
            rcases hkr with rfl | rfl
            · have hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c := sc.no_light_in_R_k7 h01 hv0P hv1P (Or.inr hd0_10) hd1_10
                (by omega) hneed1
                (fun v hv hne0 hne1 => by
                  rw [hP3] at hv; rcases mI hv with rfl | h'; exact absurd rfl hne0
                  rcases mI h' with rfl | h''; exact absurd rfl hne1
                  rw [mS h'']; exact ⟨hd2_lo, by omega, hneed2⟩) hstuck
              have hdeg1_4 := sc.dR1_le4_k7 hv1P hd1_10 hneed1 hsc_fix hstuck hw6
              exact sc.R_empty_P3_empty_d10 h01 h02 h12 hP3 hd0_10 hd1_10 hd2_lo hd2_le23 hneed0 hneed1 hneed2 hsc_fix hRne hstuck hw6 hdeg1_4
            · have hw6 : ∀ c ∈ R, 6 <= sc.ctx.w c := sc.no_light_in_R_k8 h01 hv0P hv1P (Or.inr hd0_10) hd1_10
                (by omega) hneed1 hsc_fix
                (fun v hv hne0 hne1 => by
                  rw [hP3] at hv; rcases mI hv with rfl | h'; exact absurd rfl hne0
                  rcases mI h' with rfl | h''; exact absurd rfl hne1
                  rw [mS h'']; exact ⟨hd2_lo, by omega, hneed2⟩)
                (fun ⟨v, hvP, hnv2⟩ u w huP hwP huw c huS hwS => by
                  have hd2_7 : sc.ctx.d2 y2 = 7 := by
                    rw [hP3] at hvP; rcases mI hvP with rfl | h'; omega
                    rcases mI h' with rfl | h''; omega; rw [mS h''] at hnv2; omega
                  have hpair := pair_eq_S_out sc.ctx.L sc.ctx.hsize sc.ctx.hlin sc.ctx.hcov sc.ctx.hb4 sc.ctx.hn4 sc.ctx.P
                  dsimp only at hpair; rw [hP3c, sc.ctx.hn3_eq] at hpair
                  have hsum3 : ∑ x ∈ sc.ctx.P, (sc.ctx.L.filter fun e => e.card = 2 /\ x ∈ e).card = sc.ctx.d2 y0 + sc.ctx.d2 y1 + sc.ctx.d2 y2 := by
                    rw [hP3, sum_insert (by simp [h01, h02]), sum_pair h12]; dsimp only [d2]; omega
                  rw [hsum3] at hpair
                  have hnon0 : (sc.ctx.P.offDiag.filter fun p => ({p.1, p.2} : B13) ∉ sc.ctx.L.filter fun e => e.card = 2).card = 0 := by omega
                  have huwL2 : ({u, w} : B13) ∈ sc.ctx.L.filter fun e => e.card = 2 := by
                    by_contra hnot
                    have : 1 <= (sc.ctx.P.offDiag.filter fun p => ({p.1, p.2} : B13) ∉ sc.ctx.L.filter fun e => e.card = 2).card :=
                      card_pos.mpr ⟨(u, w), mFr ⟨mem_offDiag.mpr ⟨huP, hwP, huw⟩, hnot⟩⟩
                    omega
                  by_contra hlt2
                  have hm1 : sc.ctx.m c = 1 := by have := sc.ctx.m_ge1 c; omega
                  have hF1 : (sc.ctx.L3.attach.filter fun A => sc.ctx.c3 A = c).card = 1 := by rw [← sc.ctx.m_eq_filter_card c]; exact hm1
                  obtain ⟨A, hAeq⟩ := card_eq_one.mp hF1
                  have hSeq : sc.ctx.S c = A.1 := by rw [sc.ctx.hS_def c, hAeq, singleton_biUnion]
                  have huA : u ∈ A.1 := hSeq ▸ huS; have hwA : w ∈ A.1 := hSeq ▸ hwS
                  have hAL := (mem_L3_filter sc.ctx.hL3_def A).1; have hA3 := (mem_L3_filter sc.ctx.hL3_def A).2
                  have hne_b : ({u, w} : B13) ≠ A.1 := fun h => by rw [← h, card_pair huw] at hA3; omega
                  have hcap := sc.ctx.hlin {u, w} (mF huwL2).1 A.1 hAL hne_b
                  have hsub : ({u, w} : B13) ⊆ ({u, w} : B13) ∩ A.1 := fun x hx =>
                    mem_inter.mpr ⟨hx, by rcases mI hx with rfl | h'; exact huA; rw [mS h']; exact hwA⟩
                  have := (by rw [card_pair huw] : 2 = ({u, w} : B13).card).trans_le (card_le_card hsub); omega) hstuck
              have hdeg1_4 := sc.dR1_le4_k8 hv1P hd1_10 hneed1 hsc_fix hstuck hw6
              exact sc.R_empty_P3_empty_d10 h01 h02 h12 hP3 hd0_10 hd1_10 hd2_lo hd2_le23 hneed0 hneed1 hneed2 hsc_fix hRne hstuck hw6 hdeg1_4
        by_cases h79 : k = 7 /\ ctx.d2 y2 = 9
        · rcases h79 with ⟨rfl, hd2_9⟩
          exact ctx.close_from_precover_k7_T2 hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj h01 h02 h12 hP3 hd0_10 hd1_10 (Or.inl hd2_9)
            (fun v hv => by
              have hr := hN0_rem v hv; rw [hP3] at hv; dsimp only [need] at hr
              rcases mI hv with rfl | h'; rw [if_pos rfl] at hr; omega
              rcases mI h' with rfl | h''; rw [if_neg h01.symm, if_pos rfl] at hr; omega
              rcases mS h'' with rfl; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl] at hr; omega)
            (by have hr := hN0_rem y1 hv1P; dsimp only [need] at hr; rw [if_neg h01.symm, if_pos rfl] at hr; omega)
        · exact ctx.close_from_precover hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj {y0, y2}
            (fun x hx => by rcases mI hx with rfl | h'; exact hv0P; rw [mS h']; exact hv2P)
            ∅ (empty_subset _)
            (fun v hv => by
              have hr := hN0_rem v hv; rw [hP3] at hv; dsimp only [need] at hr
              rcases mI hv with rfl | h'; rw [if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> omega
              rcases mI h' with rfl | h''; rw [if_neg h01.symm, if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> omega
              rcases mS h'' with rfl; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> omega)
            (fun v hv hvT => by
              have hr := hN0_rem v hv; rw [hP3] at hv; dsimp only [need] at hr
              rcases mI hv with rfl | h'; exact absurd (mem_insert_self _ _) hvT
              rcases mI h' with rfl | h''; rw [if_neg h01.symm, if_pos rfl] at hr; rcases ctx.hk_rng with rfl | rfl <;> omega
              rw [mS h''] at hvT; exact absurd (mem_insert_of_mem (mem_singleton_self _)) hvT)
            (fun u huP w₁ hw1 w₂ hw2 hf1 hf2 => by
              have hno_v2 : ¬ ((2 * ctx.d4 u + ctx.d3 u) + (2 * ctx.d4 y2 + ctx.d3 y2) <= k - 2) := by
                have hdu : ctx.d2 u <= 13 - k := by by_contra hgt; exact huP (mFr ⟨mem_univ u, by rcases ctx.hk_rng with rfl | rfl <;> omega⟩)
                have hkr := ctx.hk_rng
                rcases hkr with rfl | rfl
                · by_cases h7 : ctx.d2 y2 = 7
                  · have := ctx.deg12 u; have := ctx.deg12 y2; omega
                  · have h8 : ctx.d2 y2 = 8 := by omega
                    have hd4_0 : ctx.d4 y0 = 0 := by have := ctx.deg12 y0; omega
                    have hd4_1 : ctx.d4 y1 = 0 := by have := ctx.deg12 y1; omega
                    have hd4_2 : ctx.d4 y2 = 0 := by have := ctx.deg12 y2; omega
                    have hu_pos : 1 <= ctx.d4 u := by
                      by_contra h0
                      have hsub : ({u, y0, y1, y2} : B13) ⊆ univ.filter fun x => ctx.d4 x = 0 := fun x hx => by
                        refine mFr ⟨mem_univ x, ?_⟩
                        rcases mI hx with rfl | h'; omega
                        rcases mI h' with rfl | h''; exact hd4_0
                        rcases mI h'' with rfl | h'''; exact hd4_1
                        rw [mS h''']; exact hd4_2
                      have hu0 : u ≠ y0 := fun h => huP (h ▸ hv0P)
                      have hu1 : u ≠ y1 := fun h => huP (h ▸ hv1P)
                      have hu2 : u ≠ y2 := fun h => huP (h ▸ hv2P)
                      have hc4 : ({u, y0, y1, y2} : B13).card = 4 := by
                        rw [card_insert_of_notMem (by simp [hu0, hu1, hu2]), card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
                      have := (card_le_card hsub).trans ctx.d4_zero_bounds.1; omega
                    have := ctx.deg12 u; have := ctx.deg12 y2; omega
                · have := ctx.deg12 u; have := ctx.deg12 y2; omega
              rcases mI hw1 with rfl | h1' <;> rcases mI hw2 with rfl | h2'
              · rfl
              · rw [mS h2'] at hf2; exact absurd hf2 hno_v2
              · rw [mS h1'] at hf1; exact absurd hf1 hno_v2
              · rw [mS h1', mS h2'])
            (trivial_forest_card_le2 ctx.L card_le_two)
      · -- k = 7, d2 = (10, 10, 10)!
        have hk7 : k = 7 := by rcases ctx.hk_rng with rfl | rfl <;> omega
        subst hk7
        have hd2_10 : ctx.d2 y2 = 10 := by omega
        have hd4_0 : ctx.d4 y0 = 0 := by have := ctx.deg12 y0; omega
        have hd4_1 : ctx.d4 y1 = 0 := by have := ctx.deg12 y1; omega
        have hd4_2 : ctx.d4 y2 = 0 := by have := ctx.deg12 y2; omega
        have hZ3 : (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card = 3 := by
          have hsub : ({y0, y1, y2} : B13) ⊆ univ.filter fun x => ctx.d4 x = 0 := fun x hx => by
            refine mFr ⟨mem_univ x, ?_⟩
            rcases mI hx with rfl | h'; exact hd4_0
            rcases mI h' with rfl | h''; exact hd4_1
            rw [mS h'']; exact hd4_2
          have hc3 : ({y0, y1, y2} : B13).card = 3 := by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
          have := hc3 ▸ card_le_card hsub; have := ctx.d4_zero_bounds.1; omega
        have ha_le1 : ∀ c : Fin 7, ctx.a c <= 1 := (ctx.d4_zero_bounds.2 hZ3).2.1
        let need : Fin 13 -> ℕ := fun v =>
          if v = y0 then 4 else if v = y1 then 5 else if v = y2 then 4 else 0
        have hneed_out : ∀ v, v ∉ ctx.P -> need v = 0 := fun v hv => by
          dsimp only [need]; rw [hP3] at hv
          split_ifs with h0 h1 h2
          · exact absurd (h0 ▸ by simp) hv
          · exact absurd (h1 ▸ by simp) hv
          · exact absurd (h2 ▸ by simp) hv
          · rfl
        have hneed_le : ∀ v ∈ ctx.P, need v <= (univ.filter fun c : Fin 7 => 1 <= ctx.av v c).card := fun v hv => by
          rw [hP3] at hv; dsimp only [need]
          rcases mI hv with rfl | h'; have hcu := ctx.can_use_all v; rw [if_pos rfl]; have := hcu.2.1 hd0_10; omega
          rcases mI h' with rfl | h''; have hcu := ctx.can_use_all v; rw [if_neg h01.symm, if_pos rfl]; have := hcu.2.1 hd1_10; omega
          rcases mS h'' with rfl; have hcu := ctx.can_use_all v; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl]; have := hcu.2.1 hd2_10; omega
        obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_rem⟩ :=
          ctx.build_empty_precover_from_no_core need hneed_out hneed_le fun sc hsc_ctx hsc_need hsc_fix R hRne hstuck => by
            subst hsc_ctx
            have hneed0 : sc.need y0 = 4 := by rw [hsc_need]; simp [need]
            have hneed1 : sc.need y1 = 5 := by rw [hsc_need]; simp [need, h01.symm]
            have hneed2 : sc.need y2 = 4 := by rw [hsc_need]; simp [need, h02.symm, h12.symm]
            exact sc.R_empty_k7_101010 h01 h02 h12 hP3 hd0_10 hd1_10 hd2_10 hneed0 hneed1 hneed2 hsc_fix ha_le1 hRne hstuck
        exact ctx.close_from_precover_k7_T2 hMcore N0 hN0_sub hN0_match hN0_disjS hN0_pdisj h01 h02 h12 hP3 hd0_10 hd1_10 (Or.inr hd2_10)
          (fun v hv => by
            have hr := hN0_rem v hv; rw [hP3] at hv; dsimp only [need] at hr
            rcases mI hv with rfl | h'; rw [if_pos rfl] at hr; omega
            rcases mI h' with rfl | h''; rw [if_neg h01.symm, if_pos rfl] at hr; omega
            rcases mS h'' with rfl; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl] at hr; omega)
          (by have hr := hN0_rem y1 hv1P; dsimp only [need] at hr; rw [if_neg h01.symm, if_pos rfl] at hr; omega)
end C2
lemma solve_part2 (L : Finset B13)
    (hsize : ∀ a ∈ L, 2 <= a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 <= b.card, a ∈ M) /\
      (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
      ¬ ∃ (k' : ℕ) (c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin k') (N : Fin k' -> Finset B13),
        (∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B) /\
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ A e, e ∈ N (c3 A) -> Disjoint A.1 e) /\
        (∀ v, k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card <= 13) /\
        ∀ B, B ⊆ univ.filter (fun v =>
            k' + ((M.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion N).card = 13) ->
          B.Nonempty ->
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
            fun e => x ∈ e /\ e ⊆ B).card <= 1)
    (hL3_lo : 12 <= (L.filter fun b => 3 <= b.card).card)
    (hL3_hi : (L.filter fun b => 3 <= b.card).card <= 13)
    (hW12 : 12 <= ((L.filter fun b => 3 <= b.card).biUnion id).card)
    (hb4 : ∀ b ∈ L, b.card <= 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 /\ b₂.card = 4 /\ b₃.card = 4 /\
      Disjoint b₁ b₂ /\ Disjoint b₁ b₃ /\ Disjoint b₂ b₃)
    (h7 : ∃ c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin 7,
      ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B)
    (hQ10 : 2 <= (univ.filter fun v : Fin 13 => 10 <= (L.filter fun e => e.card = 2 /\ v ∈ e).card).card) :
    False := by
  let L3 := L.filter fun b => 3 <= b.card
  let n3 := (L.filter fun b => b.card = 3).card
  have hn3_eq : L3.card = 5 + n3 := by
    let L4 := L.filter fun b => b.card = 4
    let L3_3 := L.filter fun b => b.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by have := (mF h1).2; have := (mF h2).2; omega
    have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd] at hc; change L3.card = L4.card + n3 at hc; change L4.card = 5 at hn4; omega
  have hn3_rng : n3 = 7 \/ n3 = 8 := by change 12 <= L3.card at hL3_lo; change L3.card <= 13 at hL3_hi; omega
  obtain ⟨c3_7, hc3_7⟩ := h7
  have hexk : ∃ c3 : ↑L3 -> Fin n3, ∀ A B, A ≠ B -> (A.1 ∩ B.1).Nonempty -> c3 A ≠ c3 B :=
    ⟨fun A => Fin.castLE (by rcases hn3_rng with h | h <;> omega) (c3_7 A),
      fun A B hne hi h => hc3_7 A B hne hi (Fin.ext (by simpa using congrArg Fin.val h))⟩
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, _, hw_ge3, hw_le13, hw2_inter, hlight_one⟩ :=
    exists_w2min_col_h2_k8 L hb4 hn4 hL3_lo hL3_hi hno3 (k := n3) (by rcases hn3_rng with h | h <;> omega) hexk
  let ctx : C2 n3 := {
    L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov,
    hb4 := hb4, hn4 := hn4, hW12 := hW12, hL3_lo := hL3_lo, hL3_hi := hL3_hi,
    hno3 := hno3, hk_rng := hn3_rng, hn3_eq := rfl,
    c3 := c3, hc3 := hc3,
    S := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1, hS_def := fun _ => rfl,
    a := fun c => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 4).card,
    b := fun c => (L3.attach.filter fun A => c3 A = c /\ A.1.card = 3).card,
    w := fun c => ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card,
    ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
    hw_sort := hw_sort, hw_eq := hw_eq, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b,
    hw_ge3 := hw_ge3, hw_le13 := hw_le13, hw2_inter := hw2_inter, hlight_one := hlight_one,
    hQ10 := hQ10
  }
  exact ctx.solve_ctx hMcore

end E19H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL3lo hL3hi _hLlo _hLhi hW12 hb4 hn4 hno3 _hno6 h7 hQ10
  exact False.elim (E19H2.solve_part2 L hsize hlin hcov hMcore hL3lo hL3hi hW12 hb4 hn4 hno3 h7 hQ10)

end
