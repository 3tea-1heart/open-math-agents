import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3` (n = 13, n_4 = 5, 12 <= |L_3| <= 13, 6-col, |Q10| <= 1, |P6| = 3, 3B)
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19H2

abbrev Block13 := Finset (Fin 13)

lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h]; have := card_pos.mpr ⟨a, h⟩; omega
  · rw [erase_eq_of_notMem h]; omega

lemma mem_L3_filter {L L3 : Finset Block13} (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (A : ↑L3) : A.1 ∈ L ∧ 3 ≤ A.1.card := by
  have h : A.1 ∈ L.filter fun b => 3 ≤ b.card := hL3_def ▸ A.2
  exact mem_filter.mp h

lemma staircase_matching (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : Block13 := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset Block13 := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : Block13) : Block13 := if e ⊆ A' then e else e \ A'
      let BAD : Block13 := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set Block13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Block13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set Block13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mem_filter.mp h1).1
            have he2 := hE2 e₂ (mem_filter.mp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mem_filter.mp hevw_Ev).1
      have hv_evw : v ∈ evw := (mem_filter.mp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : Block13) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset Block13 := insert ({v, w} : Block13) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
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
              have hpair : ({u, w} : Block13) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset Block13 := insert ({v, w} : Block13) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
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
lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e', he'⟩ := exists_monotone_perm k (fun i => f (cmin.succAbove i))
    let toFun : Fin (k + 1) → Fin (k + 1) := Fin.cases cmin (fun i => cmin.succAbove (e' i))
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

lemma exists_staircase_enum (At : Block13) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Block13 := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (card_le_card hsub_le).trans (hcnt i.1); omega

/-- Pure back-to-front peeling to a stuck core `R ⊆ univ`. -/
lemma exists_peel_order_to_core {k : ℕ} (CanLast : Finset (Fin k) → Fin k → Prop) :
    ∃ (R : Finset (Fin k)) (m : ℕ) (cols : Fin m → Fin k),
      Function.Injective cols ∧
      (∀ t : Fin m, cols t ∉ R) ∧
      (∀ c : Fin k, c ∉ R → ∃ t : Fin m, cols t = c) ∧
      (∀ c ∈ R, ¬ CanLast R c) ∧
      (∀ t : Fin m, CanLast (R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols) (cols t)) := by
  suffices h : ∀ (n : ℕ) (U : Finset (Fin k)), U.card = n →
      ∃ (R : Finset (Fin k)) (m : ℕ) (cols : Fin m → Fin k),
        R ⊆ U ∧ Function.Injective cols ∧
        (∀ t : Fin m, cols t ∈ U ∧ cols t ∉ R) ∧
        (∀ c ∈ U, c ∉ R → ∃ t : Fin m, cols t = c) ∧
        (∀ c ∈ R, ¬ CanLast R c) ∧
        (∀ t : Fin m, CanLast (R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols) (cols t)) by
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
    · obtain ⟨c₀, hc₀U, hcan⟩ := hex
      have hcard : (U.erase c₀).card = n := by rw [card_erase_of_mem hc₀U]; omega
      obtain ⟨R, m, cols, hRsub, hinj, hmem, hsurj, hstuck, hpeel⟩ := ih (U.erase c₀) hcard
      let cols' : Fin (m + 1) → Fin k := fun t => if h : t.1 < m then cols ⟨t.1, h⟩ else c₀
      have hR_not_c0 : c₀ ∉ R := fun h => (mem_erase.mp (hRsub h)).1 rfl
      have hcols_ne : ∀ t : Fin m, cols t ≠ c₀ := fun t => (mem_erase.mp (hmem t).1).1
      have hinj' : Function.Injective cols' := by
        intro i j hij
        dsimp only [cols'] at hij
        split_ifs at hij with hi hj hj
        · exact Fin.ext (Fin.mk.inj (hinj hij))
        · exact absurd hij (hcols_ne _)
        · exact absurd hij.symm (hcols_ne _)
        · exact Fin.ext (by have := i.2; have := j.2; omega)
      refine ⟨R, m + 1, cols', hRsub.trans (erase_subset c₀ U), hinj', ?_, ?_, hstuck, ?_⟩
      · intro t; dsimp only [cols']; split_ifs with ht
        · exact ⟨erase_subset c₀ U (hmem ⟨t.1, ht⟩).1, (hmem ⟨t.1, ht⟩).2⟩
        · exact ⟨hc₀U, hR_not_c0⟩
      · intro c hcU hcR
        by_cases hcc : c = c₀
        · subst hcc; refine ⟨⟨m, by omega⟩, ?_⟩; simp [cols']
        · obtain ⟨t, rfl⟩ := hsurj c (mem_erase.mpr ⟨hcc, hcU⟩) hcR
          exact ⟨⟨t.1, by omega⟩, by simp [cols', t.2]⟩
      · intro t
        by_cases ht : t.1 < m
        · have heq : cols' t = cols ⟨t.1, ht⟩ := by simp [cols', ht]
          have hset : R ∪ (univ.filter fun t' : Fin (m + 1) => t'.1 ≤ t.1).image cols' =
              R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols := by
            congr 1; ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨t', ht', rfl⟩
              have ht'm : t'.1 < m := by omega
              exact ⟨⟨t'.1, ht'm⟩, ht', by simp [cols', ht'm]⟩
            · rintro ⟨t', ht', rfl⟩
              exact ⟨⟨t'.1, by omega⟩, ht', by simp [cols', t'.2]⟩
          rw [heq, hset]
          exact hpeel ⟨t.1, ht⟩
        · have heq : cols' t = c₀ := by simp [cols', ht]
          have hset : R ∪ (univ.filter fun t' : Fin (m + 1) => t'.1 ≤ t.1).image cols' = U := by
            ext c; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro (hcR | ⟨t', _, rfl⟩)
              · exact erase_subset c₀ U (hRsub hcR)
              · dsimp only [cols']; split_ifs with hlt
                · exact erase_subset c₀ U (hmem ⟨t'.1, hlt⟩).1
                · exact hc₀U
            · intro hcU
              by_cases hcR : c ∈ R
              · exact Or.inl hcR
              · right
                by_cases hcc : c = c₀
                · subst hcc; exact ⟨⟨m, by omega⟩, by have := t.2; omega, by simp [cols']⟩
                · obtain ⟨t', rfl⟩ := hsurj c (mem_erase.mpr ⟨hcc, hcU⟩) hcR
                  exact ⟨⟨t'.1, by omega⟩, by have := t'.2; omega, by simp [cols', t'.2]⟩
          rw [heq, hset]; exact hcan
    · push Not at hex
      exact ⟨U, 0, Fin.elim0, subset_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun _ h1 h2 => absurd h1 h2, hex, fun i => Fin.elim0 i⟩

/-- Extend a valid base precover `(R, N_base)` by a peeled suffix `cols : Fin m → Fin k`. -/
lemma build_precover_from_base (L : Finset Block13)
    {k m : ℕ} (S : Fin k → Block13)
    (R : Finset (Fin k))
    (N_base : Fin k → Finset Block13)
    (hNb_sub : ∀ c, N_base c ⊆ L.filter fun e => e.card = 2)
    (hNb_match : ∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hNb_disjS : ∀ c, ∀ e ∈ N_base c, Disjoint e (S c))
    (hNb_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂))
    (hNb_out : ∀ c, c ∉ R → N_base c = ∅)
    (A_all : Fin k → Block13)
    (hNb_cov : ∀ c ∈ R, ∀ v ∈ A_all c, ∃ e ∈ N_base c, v ∈ e)
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (hcols_out : ∀ t : Fin m, cols t ∉ R)
    (need : Fin 13 → ℕ)
    (hneed : ∀ v : Fin 13, need v ≤
      (R.filter fun c => v ∈ A_all c).card + (univ.filter fun t : Fin m => v ∈ A_all (cols t)).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A_all (cols t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + ((R.filter fun c => f i ∈ A_all c).card +
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A_all (cols t')).card) ≤
        ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  let baseE : Finset Block13 := R.biUnion N_base
  have hbase_cov : ∀ v : Fin 13,
      (R.filter fun c => v ∈ A_all c).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ baseE).card := by
    intro v
    let Rv := R.filter fun c => v ∈ A_all c
    have hex : ∀ c ∈ Rv, ∃ e ∈ N_base c, v ∈ e := fun c hc =>
      hNb_cov c (mem_filter.mp hc).1 v (mem_filter.mp hc).2
    let f : Fin k → Block13 := fun c => if h : c ∈ Rv then (hex c h).choose else ∅
    have hf_sub : Rv.image f ⊆ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ baseE := by
      intro e he
      obtain ⟨c, hcRv, rfl⟩ := mem_image.mp he
      have hcR : c ∈ R := (mem_filter.mp hcRv).1
      have hspec := (hex c hcRv).choose_spec
      have hf_eq : f c = (hex c hcRv).choose := dif_pos hcRv
      rw [hf_eq]
      have heL2 := hNb_sub c hspec.1
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hspec.2⟩,
        mem_biUnion.mpr ⟨c, hcR, hspec.1⟩⟩
    have hf_inj : Set.InjOn f Rv := by
      intro c₁ h1 c₂ h2 heq
      by_contra hne
      have h1s := (hex c₁ h1).choose_spec.1
      have h2s := (hex c₂ h2).choose_spec.1
      have hf1 : f c₁ = (hex c₁ h1).choose := dif_pos h1
      have hf2 : f c₂ = (hex c₂ h2).choose := dif_pos h2
      rw [hf1, hf2] at heq
      exact disjoint_left.mp (hNb_pdisj c₁ c₂ hne) h1s (heq ▸ h2s)
    calc Rv.card = (Rv.image f).card := (card_image_of_injOn hf_inj).symm
      _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ baseE).card := card_le_card hf_sub
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i : Fin s, Disjoint (M i) baseE) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A_all (cols t')).card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (baseE ∪ univ.biUnion M)).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset Block13 := fun c =>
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
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · by_cases hc2R : c₂ ∈ R
        · exact (hdisjB h1.choose).mono_right (subset_biUnion_of_mem N_base hc2R)
        · rw [hNb_out c₂ hc2R]; exact disjoint_empty_right _
      · by_cases hc1R : c₁ ∈ R
        · exact (hdisjB h3.choose).symm.mono_left (subset_biUnion_of_mem N_base hc1R)
        · rw [hNb_out c₁ hc1R]; exact disjoint_empty_left _
      · exact hNb_pdisj c₁ c₂ hne
    · intro v; rw [hbi_eq]
      have h0 : (univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A_all (cols t')).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A_all (cols t')) =
        (univ.filter fun t' : Fin m => v ∈ A_all (cols t')) := by ext t'; simp
    have hbi0 : (univ : Finset (Fin 0)).biUnion (Fin.elim0 : Fin 0 → Finset Block13) = ∅ := by simp
    rw [hfilt, hbi0, union_empty]
    have h1 := hneed v; have h2 := hbase_cov v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset Block13 := baseE ∪ univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A_all (cols t')).card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    obtain ⟨r, f, hfinj, hAeq, hdeg⟩ := hstair t
    let active : Finset (Fin r) := univ.filter fun i => mdegPrev (f i) < need (f i) - fut (f i)
    have hEdeg_ge : ∀ v : Fin 13,
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card - mdegPrev v ≤
        (Eavail.filter fun e => v ∈ e).card := by
      intro v
      let Av := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      let Uv := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      have hsub_sdiff : Av \ Uv ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨heLv, heDisj⟩ := mem_filter.mp heA
        obtain ⟨heL, he2, hve⟩ := mem_filter.mp heLv
        have henotUsed : e ∉ usedE := fun h => henotU (mem_inter.mpr ⟨heLv, h⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, henotUsed⟩, heDisj⟩, hve⟩
      have h1 : Av.card - Uv.card ≤ (Av \ Uv).card := by
        have := card_sdiff_add_card_inter Av Uv
        have := card_le_card (inter_subset_right (s₁ := Av) (s₂ := Uv))
        omega
      exact h1.trans (card_le_card hsub_sdiff)
    let r' := active.card
    let emb : Fin r' ↪o Fin r := active.orderEmbOfFin rfl
    let g : Fin r' → Fin 13 := fun j => f (emb j)
    have hginj : Function.Injective g := fun j₁ j₂ h => emb.injective (hfinj h)
    have hj_le_emb : ∀ j : Fin r', j.1 ≤ (emb j).1 := by
      intro j
      have hsub_lt : (univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1) ⊆
          Finset.range (emb j).1 := by
        intro n hn
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (emb.strictMono (mem_filter.mp hx).2)
      have hcard_l : ((univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1)).card = j.1 := by
        rw [card_image_of_injective _ (fun x y h => emb.injective (Fin.ext h))]
        have : (univ.filter fun x : Fin r' => x.1 < j.1).image Fin.val = Finset.range j.1 := by
          ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          exact ⟨fun ⟨x, hx, hxn⟩ => hxn ▸ hx, fun hn => ⟨⟨n, lt_trans hn j.2⟩, hn, rfl⟩⟩
        rw [← card_image_of_injective _ Fin.val_injective, this, card_range]
      have := card_le_card hsub_lt
      rw [hcard_l, card_range] at this; exact this
    have hgdeg : ∀ j : Fin r', j.1 + 1 ≤ (Eavail.filter fun e => g j ∈ e).card := by
      intro j
      let i : Fin r := emb j
      have hi_act : i ∈ active := orderEmbOfFin_mem active rfl j
      have hmdeg_lt : mdegPrev (f i) < need (f i) - fut (f i) := (mem_filter.mp hi_act).2
      have hfi_mem : f i ∈ A_all (cols t) := hAeq ▸ mem_image_of_mem f (mem_univ i)
      have hpart_t : (univ.filter fun t' : Fin m => f i ∈ A_all (cols t')).card =
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A_all (cols t')).card + 1 + fut (f i) := by
        let F := univ.filter fun t' : Fin m => f i ∈ A_all (cols t')
        let Flt := univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A_all (cols t')
        let Fgt := univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A_all (cols t')
        have hu : F = Flt ∪ insert t Fgt := by
          ext t'; simp only [F, Flt, Fgt, mem_filter, mem_univ, true_and, mem_union, mem_insert]
          constructor
          · intro h; rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr (Or.inl (Fin.ext heq))
            · exact Or.inr (Or.inr ⟨hgt, h⟩)
          · rintro (⟨_, h⟩ | rfl | ⟨_, h⟩); exact h; exact hfi_mem; exact h
        have hd1 : Disjoint Flt (insert t Fgt) := disjoint_left.mpr fun t' h1 h2 => by
          have hlt := (mem_filter.mp h1).2.1
          rcases mem_insert.mp h2 with rfl | hgt
          · omega
          · have := (mem_filter.mp hgt).2.1; omega
        have htnot : t ∉ Fgt := fun h => by have := (mem_filter.mp h).2.1; omega
        change F.card = Flt.card + 1 + Fgt.card
        rw [hu, card_union_of_disjoint hd1, card_insert_of_notMem htnot]; omega
      have hneed_fi := hneed (f i)
      have hdeg_i := hdeg i
      have hge := hEdeg_ge (f i)
      have hjle := hj_le_emb j
      change j.1 + 1 ≤ (Eavail.filter fun e => f i ∈ e).card
      omega
    obtain ⟨Mt, hMtE, hMt_match, hMt_cov⟩ := staircase_matching Eavail hEavail2 r' g hginj hgdeg
    have hMt_L2 : Mt ⊆ L2 := fun e he => (mem_sdiff.mp (mem_filter.mp (hMtE he)).1).1
    have hMt_disjS : ∀ e ∈ Mt, Disjoint e (S (cols t)) := fun e he => (mem_filter.mp (hMtE he)).2
    have hMt_disjUsed : Disjoint Mt usedE := disjoint_left.mpr fun e he1 he2 =>
      (mem_sdiff.mp (mem_filter.mp (hMtE he1)).1).2 he2
    let M' : Fin (s + 1) → Finset Block13 := fun i => if h : i.1 < s then M ⟨i.1, h⟩ else Mt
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
      have hge_s : (univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A_all (cols t')).card =
          (if v ∈ A_all (cols t) then 1 else 0) + fut v := by
        let Fge := univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A_all (cols t')
        let Fgt := univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A_all (cols t')
        have htnot : t ∉ Fgt := fun h => by have := (mem_filter.mp h).2.1; omega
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
      have hfut_eq : (univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A_all (cols t')).card = fut v := rfl
      rw [hfut_eq]
      have hprev : need v - ((if v ∈ A_all (cols t) then 1 else 0) + fut v) ≤ mdegPrev v := by
        have h0 := hcov v; rw [hge_s] at h0; exact h0
      have hcard_union : ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mt)).card =
          mdegPrev v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Mt).card := by
        rw [inter_union_distrib_left]
        exact card_union_of_disjoint (hMt_disjUsed.symm.mono inter_subset_right inter_subset_right)
      rw [hcard_union]
      by_cases hvAt : v ∈ A_all (cols t)
      · by_cases hlt : mdegPrev v < need v - fut v
        · have hvImg : v ∈ univ.image f := hAeq ▸ hvAt
          obtain ⟨i, _, rfl⟩ := mem_image.mp hvImg
          have hi_act : i ∈ active := mem_filter.mpr ⟨mem_univ i, hlt⟩
          have hi_rng : i ∈ Set.range emb := by
            have := range_orderEmbOfFin active rfl; rw [this]; exact hi_act
          obtain ⟨j, hj⟩ := hi_rng
          obtain ⟨e, heMt, hve⟩ := hMt_cov j
          have hve' : f i ∈ e := by rwa [show g j = f i from congrArg f hj] at hve
          have heL2 := hMt_L2 heMt
          have hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ Mt).card :=
            card_pos.mpr ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve'⟩, heMt⟩⟩
          rw [if_pos hvAt] at hprev; omega
        · omega
      · rw [if_neg hvAt, zero_add] at hprev; omega

/-- Helper: map `L_2` neighbor `u ∈ N2 v \ S c` to the 2-edge `{v, u} ∈ L_2`. -/
lemma edge_of_N2 (L : Finset Block13)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {v u : Fin 13} (hvu : u ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) :
    ({v, u} : Block13) ∈ L ∧ ({v, u} : Block13).card = 2 ∧ u ≠ v := by
  obtain ⟨e, hef, hue⟩ := mem_biUnion.mp hvu
  obtain ⟨heL, he2, hve⟩ := mem_filter.mp hef
  obtain ⟨huv, heu⟩ := mem_erase.mp hue
  have hsub : ({v, u} : Block13) ⊆ e := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'
    · exact hve
    · rw [mem_singleton.mp hx']; exact heu
  have hcard2 : ({v, u} : Block13).card = 2 := by rw [card_pair huv.symm]
  have heq : ({v, u} : Block13) = e := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨heq ▸ heL, hcard2, huv⟩

lemma card_N2_sdiff_eq_avail (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : Block13) (hvB : v ∉ B) :
    (((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ B).card =
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  let N2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  let Av := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B
  refine card_bij (fun u _ => ({v, u} : Block13)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨huN, huB⟩ := mem_sdiff.mp hu
    obtain ⟨hL, h2, huv⟩ := edge_of_N2 L hlin huN
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hL, h2, mem_insert_self v {u}⟩, ?_⟩
    exact disjoint_left.mpr fun x hx hxB => by
      rcases mem_insert.mp hx with rfl | hx'
      · exact hvB hxB
      · exact huB (mem_singleton.mp hx' ▸ hxB)
  · intro u₁ h1 u₂ h2 heq
    have h1n := (edge_of_N2 L hlin (mem_sdiff.mp h1).1).2.2
    have h2n := (edge_of_N2 L hlin (mem_sdiff.mp h2).1).2.2
    have hu1 : u₁ ∈ ({v, u₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
    rcases mem_insert.mp hu1 with h | h
    · exact absurd h h1n
    · exact mem_singleton.mp h
  · intro e he
    obtain ⟨heLv, hdisj⟩ := mem_filter.mp he
    obtain ⟨heL, he2, hve⟩ := mem_filter.mp heLv
    have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve]; omega
    obtain ⟨u, huEq⟩ := card_eq_one.mp h1
    have hu_er : u ∈ e.erase v := huEq ▸ mem_singleton_self u
    have huN : u ∈ N2v := mem_biUnion.mpr ⟨e, heLv, hu_er⟩
    have huB : u ∉ B := fun h => disjoint_left.mp hdisj (mem_of_mem_erase hu_er) h
    refine ⟨u, mem_sdiff.mpr ⟨huN, huB⟩, ?_⟩
    have hsub : ({v, u} : Block13) ⊆ e := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'
      · exact hve
      · rw [mem_singleton.mp hx']; exact mem_of_mem_erase hu_er
    have hne : u ≠ v := (mem_erase.mp hu_er).1
    exact eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm]; omega)

lemma card_N2_eq_d2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  have h := card_N2_sdiff_eq_avail L hlin v ∅ (notMem_empty v)
  simp only [sdiff_empty, disjoint_empty_right, filter_true] at h
  exact h

lemma sum_d2_eq_twice_L2 (L : Finset Block13) :
    ∑ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      2 * (L.filter fun e => e.card = 2).card := by
  let L2 := L.filter fun e => e.card = 2
  have h1 : ∑ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1; ext e; simp [L2, and_assoc]
  rw [h1, sum_comm]
  calc ∑ e ∈ L2, ∑ v : Fin 13, (if v ∈ e then 1 else 0)
      = ∑ e ∈ L2, e.card := sum_congr rfl fun e _ => by
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp
    _ = ∑ _e ∈ L2, 2 := sum_congr rfl fun e he => (mem_filter.mp he).2
    _ = 2 * L2.card := by simp [mul_comm]
/-- Every 4-block in a linear `n_4 = 5` family on `Fin 13` with no 3 disjoint 4-blocks
    contains at most 3 vertices of `W_1` (`d_4(v) = 1`). -/

lemma avail_le_sub_w (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : Block13) (hvB : v ∉ B) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card ≤ 12 - B.card := by
  rw [← card_N2_sdiff_eq_avail L hlin v B hvB]
  have hsub : ((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ B ⊆
      (univ \ B).erase v := fun u hu => by
    obtain ⟨huN, huB⟩ := mem_sdiff.mp hu
    exact mem_erase.mpr ⟨(edge_of_N2 L hlin huN).2.2, mem_sdiff.mpr ⟨mem_univ u, huB⟩⟩
  have hle := card_le_card hsub
  have hv_mem : v ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ v, hvB⟩
  rw [card_erase_of_mem hv_mem, card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin] at hle
  omega

/-- Color intersection bound: `|(F₁.biUnion id) ∩ (F₂.biUnion id)| ≤ F₁.card * F₂.card` for distinct-color block families. -/
lemma biUnion_inter_card_le (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (F₁ F₂ : Finset Block13) (hF1 : F₁ ⊆ L) (hF2 : F₂ ⊆ L) (hdisj : Disjoint F₁ F₂) :
    (F₁.biUnion id ∩ F₂.biUnion id).card ≤ F₁.card * F₂.card := by
  have hsub : F₁.biUnion id ∩ F₂.biUnion id ⊆ (F₁ ×ˢ F₂).biUnion fun p => p.1 ∩ p.2 := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_inter.mp hu
    obtain ⟨A, hA, huA⟩ := mem_biUnion.mp h1
    obtain ⟨B, hB, huB⟩ := mem_biUnion.mp h2
    exact mem_biUnion.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, mem_inter.mpr ⟨huA, huB⟩⟩
  calc (F₁.biUnion id ∩ F₂.biUnion id).card
      ≤ ((F₁ ×ˢ F₂).biUnion fun p => p.1 ∩ p.2).card := card_le_card hsub
    _ ≤ ∑ p ∈ F₁ ×ˢ F₂, (p.1 ∩ p.2).card := card_biUnion_le
    _ ≤ ∑ _p ∈ F₁ ×ˢ F₂, 1 := sum_le_sum fun p hp => by
        obtain ⟨hA, hB⟩ := mem_product.mp hp
        exact hlin p.1 (hF1 hA) p.2 (hF2 hB) (fun h => disjoint_left.mp hdisj hA (h ▸ hB))
    _ = F₁.card * F₂.card := by simp [card_product]

/-- Pairwise union lower bound: `|(N2 v \ S c₁) ∪ (N2 v \ S c₂)| ≥ d2 v - m c₁ * m c₂` (and hence `avail v c₁ + avail v c₂ ≥ d2 v - m c₁ * m c₂`). -/
lemma avail_union_pair_bound (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑L3 → Fin k) (S : Fin k → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (v : Fin 13) (c₁ c₂ : Fin k) (hne : c₁ ≠ c₂) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card -
        (L3.attach.filter fun A => c3 A = c₁).card * (L3.attach.filter fun A => c3 A = c₂).card ≤
      ((((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ S c₁) ∪
       (((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ S c₂)).card := by
  let N2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  let F1 := (L3.attach.filter fun A => c3 A = c₁).image Subtype.val
  let F2 := (L3.attach.filter fun A => c3 A = c₂).image Subtype.val
  have hF1L : F1 ⊆ L := fun b hb => by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb; exact (mem_L3_filter hL3_def A).1
  have hF2L : F2 ⊆ L := fun b hb => by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb; exact (mem_L3_filter hL3_def A).1
  have hFdisj : Disjoint F1 F2 := disjoint_left.mpr fun b h1 h2 => by
    obtain ⟨A₁, hA1, rfl⟩ := mem_image.mp h1
    obtain ⟨A₂, hA2, heq⟩ := mem_image.mp h2
    have hAeq : A₁ = A₂ := Subtype.ext heq.symm
    exact hne ((mem_filter.mp hA1).2.symm.trans (hAeq ▸ (mem_filter.mp hA2).2))
  have hS1 : S c₁ = F1.biUnion id := by
    rw [hS_def c₁]; ext u; simp only [F1, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨A, hA, hu⟩ => ⟨A.1, ⟨A, hA, rfl⟩, hu⟩, fun ⟨_, ⟨A, hA, rfl⟩, hu⟩ => ⟨A, hA, hu⟩⟩
  have hS2 : S c₂ = F2.biUnion id := by
    rw [hS_def c₂]; ext u; simp only [F2, mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨A, hA, hu⟩ => ⟨A.1, ⟨A, hA, rfl⟩, hu⟩, fun ⟨_, ⟨A, hA, rfl⟩, hu⟩ => ⟨A, hA, hu⟩⟩
  have hF1c : F1.card = (L3.attach.filter fun A => c3 A = c₁).card :=
    card_image_of_injective _ Subtype.val_injective
  have hF2c : F2.card = (L3.attach.filter fun A => c3 A = c₂).card :=
    card_image_of_injective _ Subtype.val_injective
  have hinter : (S c₁ ∩ S c₂).card ≤ (L3.attach.filter fun A => c3 A = c₁).card *
      (L3.attach.filter fun A => c3 A = c₂).card := by
    rw [hS1, hS2, ← hF1c, ← hF2c]; exact biUnion_inter_card_le L hlin F1 F2 hF1L hF2L hFdisj
  have hEq : (N2v \ S c₁) ∪ (N2v \ S c₂) = N2v \ (S c₁ ∩ S c₂) := by
    ext u; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  rw [hEq]
  have hsd := card_sdiff_add_card_inter N2v (S c₁ ∩ S c₂)
  have hle := card_le_card (inter_subset_right (s₁ := N2v) (s₂ := S c₁ ∩ S c₂))
  have hd2 : N2v.card = (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_N2_eq_d2 L hlin v
  omega

/-- Two `(1, 0)` vertices inside the same 4-block have identical `N_2` neighborhoods and identical `avail`. -/

lemma sum_update_two {m : ℕ} (f g : Fin m → ℕ) (c₁ c₂ : Fin m) (hne : c₁ ≠ c₂)
    (hother : ∀ c : Fin m, c ≠ c₁ → c ≠ c₂ → g c = f c) :
    (∑ c : Fin m, g c) + (f c₁ + f c₂) = (∑ c : Fin m, f c) + (g c₁ + g c₂) := by
  have hc2 : c₂ ∈ (Finset.univ : Finset (Fin m)).erase c₁ := mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩
  have h1 : ∑ c : Fin m, g c = g c₁ + g c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g c := by
    rw [← add_sum_erase _ g (mem_univ c₁), ← add_sum_erase _ g hc2, add_assoc]
  have h2 : ∑ c : Fin m, f c = f c₁ + f c₂ + ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c := by
    rw [← add_sum_erase _ f (mem_univ c₁), ← add_sum_erase _ f hc2, add_assoc]
  have hrem : ∑ c ∈ (Finset.univ.erase c₁).erase c₂, g c = ∑ c ∈ (Finset.univ.erase c₁).erase c₂, f c :=
    sum_congr rfl fun c hc => hother c (mem_erase.mp (mem_of_mem_erase hc)).1 (mem_erase.mp hc).1
  omega

lemma w2min_cover (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (hw2_inter : ∀ (c₁ c₂ : Fin k) (A : ↑L3), c3 A = c₁ → (S c₂).card + A.1.card < (S c₁).card → (A.1 ∩ S c₂).Nonempty)
    {cL cH : Fin k}
    (hcard_le : (S cL).card ≤ (L3.attach.filter fun A => c3 A = cH).card)
    (hgap : (S cL).card + 4 < (S cH).card) :
    S cL ⊆ S cH := by
  let FH := L3.attach.filter fun A => c3 A = cH
  have hpw : (FH : Set ↑L3).PairwiseDisjoint (fun A => A.1 ∩ S cL) := fun A hA B hB hne => by
    have hdisj : Disjoint A.1 B.1 := by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
      exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    exact hdisj.mono inter_subset_left inter_subset_left
  have hmeet : ∀ A ∈ FH, (A.1 ∩ S cL).Nonempty := fun A hA =>
    hw2_inter cH cL A (mem_filter.mp hA).2 (by have := hb4 A.1 (mem_L3_filter hL3_def A).1; omega)
  have hsub : FH.biUnion (fun A => A.1 ∩ S cL) ⊆ S cH ∩ S cL := biUnion_subset.mpr fun A hA u hu =>
    mem_inter.mpr ⟨by rw [hS_def cH]; exact mem_biUnion.mpr ⟨A, hA, (mem_inter.mp hu).1⟩, (mem_inter.mp hu).2⟩
  have hge : (S cL).card ≤ (S cH ∩ S cL).card := by
    calc (S cL).card ≤ FH.card := hcard_le
      _ = ∑ _A ∈ FH, 1 := by simp
      _ ≤ ∑ A ∈ FH, (A.1 ∩ S cL).card := sum_le_sum fun A hA => card_pos.mpr (hmeet A hA)
      _ = (FH.biUnion fun A => A.1 ∩ S cL).card := (card_biUnion hpw).symm
      _ ≤ (S cH ∩ S cL).card := card_le_card hsub
  have heq : S cH ∩ S cL = S cL := eq_of_subset_of_card_le inter_subset_right hge
  exact heq ▸ inter_subset_left
/-- If a `(0, 0)` vertex `v₀` exists, every other `v ∉ S c` has `avail v c ≥ 1`. -/

lemma extremal_close_of_forest_precover (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    {k : ℕ} (hk12 : k ≤ 12)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin k → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (P T : Block13) (_hTP : T ⊆ P)
    (keep : Finset Block13) (hkeep_sub : keep ⊆ Finset.univ.biUnion N0)
    (hP_targ : ∀ v ∈ P, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 13 - k)
    (hP_strict : ∀ v ∈ P, v ∉ T → ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 12 - k)
    (hd2_out : ∀ u : Fin 13, u ∉ P → (L.filter fun e => e.card = 2 ∧ u ∈ e).card ≤ 13 - k)
    (hstar_out : ∀ u : Fin 13, u ∉ P → ∀ w : Fin 13, w ∉ P → u ≠ w →
      k - 2 < (2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card) +
              (2 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card))
    (hT_out_unique : ∀ u : Fin 13, u ∉ P → ∀ w₁ ∈ T, ∀ w₂ ∈ T,
      (2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card) +
      (2 * (L.filter fun b => b.card = 4 ∧ w₁ ∈ b).card + (L.filter fun b => b.card = 3 ∧ w₁ ∈ b).card) ≤ k - 2 →
      (2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card) +
      (2 * (L.filter fun b => b.card = 4 ∧ w₂ ∈ b).card + (L.filter fun b => b.card = 3 ∧ w₂ ∈ b).card) ≤ k - 2 →
      w₁ = w₂)
    (hT_forest : ∀ B ⊆ T, B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let rem := fun (F : Fin k → Finset Block13) (v : Fin 13) =>
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
  let key := fun (F : Fin k → Finset Block13) => 78 - (Finset.univ.biUnion F).card
  let Valid := fun (F : Fin k → Finset Block13) =>
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ v ∈ P, rem F v ≤ rem N0 v) ∧
    (keep ⊆ Finset.univ.biUnion F)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl, hkeep_sub⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ key N = m
  have hQex : ∃ m, Q m := ⟨key N0, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmin : ∀ N', Valid N' → key N ≤ key N' := fun N' hV' => by
    rw [hNkey]; exact Nat.find_min' hQex ⟨N', hV', rfl⟩
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P, hN_keep⟩ := hVN
  have hrem_le : ∀ v : Fin 13, rem N v ≤ 13 - k := by
    intro v
    by_cases hvP : v ∈ P
    · exact (hN_P v hvP).trans (hP_targ v hvP)
    · exact (card_le_card sdiff_subset).trans (hd2_out v hvP)
  have hL2_card : L2.card ≤ 78 := by
    have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
    have hsub : L2.card ≤ L.card := card_le_card (filter_subset (fun e : Block13 => e.card = 2) L)
    omega
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
        (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card +
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = k := by
    intro v
    let freeC := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    let Cb := Finset.univ.filter fun c : Fin k => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let Cm := Finset.univ.filter fun c : Fin k => ∃ e ∈ N c, v ∈ e
    have hdisj_bm : Disjoint Cb Cm := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc1).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc2).2
      exact Finset.disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hpart : freeC.card + Cb.card + Cm.card = k := by
      have hu : freeC ∪ (Cb ∪ Cm) = Finset.univ := by
        ext c; simp only [freeC, Cb, Cm, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl h1)⟩
        · by_cases h2 : ∃ e ∈ N c, v ∈ e
          · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr h2)⟩
          · refine ⟨fun _ => trivial, fun _ => Or.inl ⟨fun A hA hvA => h1 ⟨A, hA, hvA⟩, fun e he hve => h2 ⟨e, he, hve⟩⟩⟩
      have hd1 : Disjoint freeC (Cb ∪ Cm) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        obtain ⟨hnb, hne⟩ := (mem_filter.mp hc1).2
        rcases mem_union.mp hc2 with h | h
        · obtain ⟨A, hA, hvA⟩ := (mem_filter.mp h).2; exact hnb A hA hvA
        · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h).2; exact hne e heN hve
      have hcard := congrArg Finset.card hu
      rw [card_union_of_disjoint hd1, card_union_of_disjoint hdisj_bm, card_univ, Fintype.card_fin] at hcard
      omega
    have hCb_eq : Cb.card = (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
      let Bv := L3.filter fun b => v ∈ b
      have hbij : Bv.card = Cb.card := by
        refine Finset.card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩)
          (fun b₁ hb₁ b₂ hb₂ heq => ?_) (fun c hc => ?_)
        · by_contra hne
          exact hc3 ⟨b₁, (mem_filter.mp hb₁).1⟩ ⟨b₂, (mem_filter.mp hb₂).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb₁).2, (mem_filter.mp hb₂).2⟩⟩ heq
        · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩
      rw [← hbij]
      have hsplit : Bv = (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [Bv, L3, mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hbL, hb3⟩, hvb⟩; have hb4' := hb4 b hbL
          by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
      have hd34 : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        rw [Finset.disjoint_left]; intro b h4 h3
        have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
      rw [hsplit, card_union_of_disjoint hd34]
    have hCm_eq : Cm.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex : ∀ c ∈ Cm, ∃ e ∈ Ev, e ∈ N c := by
        intro c hc
        obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
        obtain ⟨heL, he2⟩ := mem_filter.mp (hN_sub c heN)
        exact ⟨e, mem_inter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, mem_biUnion.mpr ⟨c, mem_univ c, heN⟩⟩, heN⟩
      choose fe hfeEv hfeN using hex
      refine Finset.card_bij (fun c hc => fe c hc) (fun c hc => hfeEv c hc)
        (fun c₁ hc₁ c₂ hc₂ heq => ?_) (fun e he => ?_)
      · by_contra hne
        exact Finset.disjoint_left.mp (hN_pdisj c₁ c₂ hne) (hfeN c₁ hc₁) (heq ▸ hfeN c₂ hc₂)
      · obtain ⟨he2v, heU⟩ := mem_inter.mp he
        obtain ⟨c, _, heN⟩ := mem_biUnion.mp heU
        have hcCm : c ∈ Cm := mem_filter.mpr ⟨mem_univ c, e, heN, (mem_filter.mp he2v).2.2⟩
        refine ⟨c, hcCm, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hN_match c _ (hfeN c hcCm) e heN hne)
          (mem_filter.mp (mem_inter.mp (hfeEv c hcCm)).1).2.2 (mem_filter.mp he2v).2.2
    have hfc_eq : freeC.card = (Finset.univ.filter fun c : Fin k =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card := rfl
    omega
  have hedge_f : ∀ u w : Fin 13, u ≠ w → ({u, w} : Block13) ∈ L2 \ Finset.univ.biUnion N →
      rem N u = 13 - k → rem N w = 13 - k →
      (2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card) +
      (2 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card) ≤ k - 2 := by
    intro u w huw he huT hwT
    by_contra hgt_f
    obtain ⟨he2, henu⟩ := mem_sdiff.mp he
    let freeU := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ f ∈ N c, u ∉ f)
    let freeW := Finset.univ.filter fun c : Fin k =>
      (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ f ∈ N c, w ∉ f)
    have hfu : freeU.card + (L.filter fun b => b.card = 4 ∧ u ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ u ∈ b).card +
        ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion N).card = k := hfree_card u
    have hfw : freeW.card + (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
        (L.filter fun b => b.card = 3 ∧ w ∈ b).card +
        ((L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N).card = k := hfree_card w
    have h12u : (L.filter fun e => e.card = 2 ∧ u ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 u
    have h12w : (L.filter fun e => e.card = 2 ∧ w ∈ e).card +
        3 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card +
        2 * (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 12 := by
      convert deg_eq_12_gen L hsize hlin hcov hb4 w
    have hru : rem N u + ((L.filter fun e => e.card = 2 ∧ u ∈ e) ∩ Finset.univ.biUnion N).card =
        (L.filter fun e => e.card = 2 ∧ u ∈ e).card := card_sdiff_add_card_inter _ _
    have hrw : rem N w + ((L.filter fun e => e.card = 2 ∧ w ∈ e) ∩ Finset.univ.biUnion N).card =
        (L.filter fun e => e.card = 2 ∧ w ∈ e).card := card_sdiff_add_card_inter _ _
    have hgt : k < freeU.card + freeW.card := by omega
    have hinter : (freeU ∩ freeW).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := card_union_add_card_inter freeU freeW
      rw [hempty, card_empty, add_zero] at h1
      have h2 : (freeU ∪ freeW).card ≤ k := (card_le_card (subset_univ _)).trans (by simp)
      omega
    obtain ⟨c0, hc0⟩ := hinter
    obtain ⟨hc0u, hc0w⟩ := mem_inter.mp hc0
    obtain ⟨hnuB, hnuN⟩ := (mem_filter.mp hc0u).2
    obtain ⟨hnwB, hnwN⟩ := (mem_filter.mp hc0w).2
    let N' : Fin k → Finset Block13 := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : Finset.univ.biUnion N' = insert {u, w} (Finset.univ.biUnion N) := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩; by_cases hcc0 : c = c0
        · subst hcc0; have hc' : f ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using hc
          rcases mem_insert.mp hc' with rfl | hf; exact Or.inl rfl; exact Or.inr ⟨c, hf⟩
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
          have he₁' : e₁ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : Block13) (N c) := by simpa only [N', if_pos rfl] using he₂
          rcases mem_insert.mp he₁' with rfl | h1 <;> rcases mem_insert.mp he₂' with rfl | h2
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases mem_insert.mp hz1 with rfl | hz1; exact hnuN e₂ h2 hz2
            rw [mem_singleton.mp hz1] at hz2; exact hnwN e₂ h2 hz2
          · rw [Finset.disjoint_right]; intro z hz2 hz1
            rcases mem_insert.mp hz2 with rfl | hz2; exact hnuN e₁ h1 hz1
            rw [mem_singleton.mp hz2] at hz1; exact hnwN e₁ h1 hz1
          · exact hN_match c e₁ h1 e₂ h2 hne
        · exact hN_match c e₁ (by simpa only [N', if_neg hcc0] using he₁)
            e₂ (by simpa only [N', if_neg hcc0] using he₂) hne
      · intro A f hf; by_cases hcc0 : c3 A = c0
        · have hf' : f ∈ insert ({u, w} : Block13) (N c0) := by simpa only [N', hcc0, if_pos rfl] using hf
          rcases mem_insert.mp hf' with rfl | hf1
          · rw [Finset.disjoint_right]; intro z hz hza
            rcases mem_insert.mp hz with rfl | hz; exact hnuB A hcc0 hza
            rw [mem_singleton.mp hz] at hza; exact hnwB A hcc0 hza
          · exact hN_disjB A f (hcc0.symm ▸ hf1)
        · exact hN_disjB A f (by simpa only [N', if_neg hcc0] using hf)
      · intro c₁ c₂ hne; by_cases h1 : c₁ = c0 <;> by_cases h2 : c₂ = c0
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; simp only [N', if_pos rfl, if_neg h2, Finset.disjoint_insert_left]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨c₂, mem_univ _, hmem⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h2; simp only [N', if_neg h1, if_pos rfl, Finset.disjoint_insert_right]
          exact ⟨fun hmem => henu (mem_biUnion.mpr ⟨c₁, mem_univ _, hmem⟩), hN_pdisj c₁ c₂ hne⟩
        · simp only [N', if_neg h1, if_neg h2]; exact hN_pdisj c₁ c₂ hne
      · intro v hvP
        have hrem_le' : rem N' v ≤ rem N v :=
          card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (by rw [hbiU']; exact subset_insert _ _))
        exact hrem_le'.trans (hN_P v hvP)
      · rw [hbiU']; exact hN_keep.trans (subset_insert _ _)
    have hcard' : (Finset.univ.biUnion N').card = (Finset.univ.biUnion N).card + 1 := by
      rw [hbiU', card_insert_of_notMem henu]
    have hmin' := hNmin N' hV'
    have hbiU_lt : (Finset.univ.biUnion N).card < 78 := by
      have hsub : insert {u, w} (Finset.univ.biUnion N) ⊆ L2 :=
        insert_subset he2 (fun f hf => by obtain ⟨c, _, hc⟩ := mem_biUnion.mp hf; exact hN_sub c hc)
      have := card_le_card hsub; rw [card_insert_of_notMem henu] at this; omega
    dsimp only [key] at hmin'; omega
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  refine hno ⟨k, c3, N, hc3, hN_match, hN_disjB, ?_, ?_⟩
  · intro v
    have hsubM : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
      sdiff_subset_sdiff (fun e he => mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2⟩) Subset.rfl
    have hleM := card_le_card hsubM
    have := hrem_le v; change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - k at this
    omega
  · intro B hBsub hBne
    have hBrem : ∀ v ∈ B, rem N v = 13 - k := fun v hv => by
      have hv' := (mem_filter.mp (hBsub hv)).2
      have hsubM : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        sdiff_subset_sdiff (fun e he => mem_filter.mpr ⟨hML (mem_filter.mp he).1, (mem_filter.mp he).2⟩) Subset.rfl
      have hleM := card_le_card hsubM
      have hrv := hrem_le v
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13 - k at hrv
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13 - k
      omega
    have hM_le_L : ∀ x : Fin 13,
        (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤
        (((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card := fun x =>
      card_le_card fun e he => by
        obtain ⟨hes, hx, heB⟩ := mem_filter.mp he
        obtain ⟨heM, heU⟩ := mem_sdiff.mp hes
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp heM).1, (mem_filter.mp heM).2⟩, heU⟩, hx, heB⟩
    by_cases hBT : B ⊆ T
    · obtain ⟨x, hxB, hxdeg⟩ := hT_forest B hBT hBne
      refine ⟨x, hxB, (hM_le_L x).trans ((card_le_card ?_).trans hxdeg)⟩
      intro e he
      obtain ⟨hes, hxe, heB⟩ := mem_filter.mp he
      obtain ⟨he2, henU⟩ := mem_sdiff.mp hes
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨he2, fun hk => henU (hN_keep hk)⟩, hxe, heB⟩
    · rw [Finset.not_subset] at hBT
      obtain ⟨u, huB, huT⟩ := hBT
      have huP : u ∉ P := fun hu => by
        have h1 := (hN_P u hu).trans (hP_strict u hu huT)
        have h2 := hBrem u huB; omega
      refine ⟨u, huB, (hM_le_L u).trans ?_⟩
      let Eu := ((L.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter fun e => u ∈ e ∧ e ⊆ B
      change Eu.card ≤ 1
      by_contra hgt1
      have hge2 : 2 ≤ Eu.card := by omega
      obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
      obtain ⟨e₁, e₂, he12, hs2eq⟩ := card_eq_two.mp hs2card
      have hm1 : e₁ ∈ Eu := hs2sub (hs2eq ▸ mem_insert_self _ _)
      have hm2 : e₂ ∈ Eu := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨he1s, hu1, he1B⟩ := mem_filter.mp hm1
      obtain ⟨he2s, hu2, he2B⟩ := mem_filter.mp hm2
      have he1c : e₁.card = 2 := (mem_filter.mp (mem_sdiff.mp he1s).1).2
      have he2c : e₂.card = 2 := (mem_filter.mp (mem_sdiff.mp he2s).1).2
      obtain ⟨w₁, hw1ne, hw1eq⟩ : ∃ w₁, u ≠ w₁ ∧ e₁ = {u, w₁} := by
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he1c
        rcases mem_insert.mp hu1 with rfl | hu1'
        · exact ⟨y, hxy, rfl⟩
        · rw [mem_singleton.mp hu1']; exact ⟨x, hxy.symm, pair_comm x y⟩
      obtain ⟨w₂, hw2ne, hw2eq⟩ : ∃ w₂, u ≠ w₂ ∧ e₂ = {u, w₂} := by
        obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he2c
        rcases mem_insert.mp hu2 with rfl | hu2'
        · exact ⟨y, hxy, rfl⟩
        · rw [mem_singleton.mp hu2']; exact ⟨x, hxy.symm, pair_comm x y⟩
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

lemma forest_of_card_le2 (L : Finset Block13) (keep : Finset Block13) (T : Block13) (hT2 : T.card ≤ 2) :
    ∀ B ⊆ T, B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  refine ⟨x, hxB, ?_⟩
  let E := ((L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e ∧ e ⊆ B
  have hsub : E ⊆ {B} := fun e he => by
    obtain ⟨hes, _, heB⟩ := mem_filter.mp he
    have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp hes).1).2
    have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT2
    exact mem_singleton.mpr (eq_of_subset_of_card_le heB (by omega))
  exact (card_le_card hsub).trans (by simp)

lemma forest_of_card_le3_missing (L : Finset Block13) (keep : Finset Block13) (T : Block13) (hT3 : T.card ≤ 3)
    (u v : Fin 13) (huv : u ≠ v) (huT : u ∈ T) (hvT : v ∈ T)
    (hmiss : ({u, v} : Block13) ∉ (L.filter fun e => e.card = 2) \ keep) :
    ∀ B ⊆ T, B.Nonempty →
      ∃ x ∈ B, (((L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_cases hB2 : B.card ≤ 2
  · exact forest_of_card_le2 L keep B hB2 B Subset.rfl hBne
  · have hBeq : B = T := eq_of_subset_of_card_le hBT (by omega)
    subst hBeq
    refine ⟨u, huT, ?_⟩
    let E := ((L.filter fun e => e.card = 2) \ keep).filter fun e => u ∈ e ∧ e ⊆ B
    have hsub : E ⊆ {B.erase v} := fun e he => by
      obtain ⟨hes, hue, heB⟩ := mem_filter.mp he
      have he2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp hes).1).2
      have hvnot : v ∉ e := fun hve => by
        have hpair : ({u, v} : Block13) ⊆ e := fun z hz => by
          rcases mem_insert.mp hz with rfl | hz'; exact hue; rw [mem_singleton.mp hz']; exact hve
        have heeq : ({u, v} : Block13) = e := eq_of_subset_of_card_le hpair (by rw [card_pair huv]; omega)
        exact hmiss (heeq ▸ hes)
      have hsub' : e ⊆ B.erase v := fun z hz => mem_erase.mpr ⟨fun h => hvnot (h ▸ hz), heB hz⟩
      have hce : (B.erase v).card = 2 := by rw [card_erase_of_mem hvT]; omega
      exact mem_singleton.mpr (eq_of_subset_of_card_le hsub' (by omega))
    exact (card_le_card hsub).trans (by simp)

lemma build_precover_empty_core (L : Finset Block13)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (S : Fin k → Block13) (A_all : Fin k → Block13) (need : Fin 13 → ℕ)
    (hneed_le : ∀ v : Fin 13, need v ≤ (univ.filter fun c : Fin k => v ∈ A_all c).card)
    (hno_core : ∀ R : Finset (Fin k), R.Nonempty →
      ∃ c ∈ R, ∀ b : ℕ, 1 ≤ b → b ≤ (A_all c).card →
        ((A_all c).filter fun v =>
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + 1 <
          (R.filter fun c' => v ∈ A_all c').card + b).card < b) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  let CanLast : Finset (Fin k) → Fin k → Prop := fun R c =>
    ∀ b : ℕ, 1 ≤ b → b ≤ (A_all c).card →
      ((A_all c).filter fun v =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + 1 <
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
    have hcov : (univ.filter fun c : Fin k => v ∈ A_all c).card ≤
        ((∅ : Finset (Fin k)).filter fun c : Fin k => v ∈ A_all c).card + (univ.filter fun t : Fin m => v ∈ A_all (cols t)).card := by
      have himg : (univ.filter fun c : Fin k => v ∈ A_all c) ⊆
          (univ.filter fun t : Fin m => v ∈ A_all (cols t)).image cols := by
        intro c hc
        obtain ⟨t, rfl⟩ := hR_disj_cov c (notMem_empty c)
        exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, (mem_filter.mp hc).2⟩, rfl⟩
      calc (univ.filter fun c : Fin k => v ∈ A_all c).card
          ≤ ((univ.filter fun t : Fin m => v ∈ A_all (cols t)).image cols).card := card_le_card himg
        _ = (univ.filter fun t : Fin m => v ∈ A_all (cols t)).card :=
            card_image_of_injOn (fun t₁ _ t₂ _ h => hcols_inj h)
        _ ≤ _ := by omega
    exact (hneed_le v).trans hcov
  · intro t
    let Rt : Finset (Fin k) := (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols
    have hcl := hstep_cl t
    have hscore_eq : ∀ v : Fin 13,
        (Rt.filter fun c' => v ∈ A_all c').card =
        (((∅ : Finset (Fin k)).filter fun c => v ∈ A_all c).card +
         (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A_all (cols t')).card) +
        (if v ∈ A_all (cols t) then 1 else 0) := by
      intro v
      have hRt_eq : Rt.filter (fun c' => v ∈ A_all c') =
          ((univ.filter fun t' : Fin m => t'.1 ≤ t.1 ∧ v ∈ A_all (cols t')).image cols) := by
        ext c; simp only [Rt, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨⟨t', ht', rfl⟩, hv⟩; exact ⟨t', ⟨ht', hv⟩, rfl⟩
        · rintro ⟨t', ⟨ht', hv⟩, rfl⟩; exact ⟨⟨t', ht', rfl⟩, hv⟩
      rw [hRt_eq, card_image_of_injOn (fun t₁ _ t₂ _ h => hcols_inj h)]
      have hlt_split : (univ.filter fun t' : Fin m => t'.1 ≤ t.1 ∧ v ∈ A_all (cols t')) =
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A_all (cols t')) ∪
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
        · rw [disjoint_singleton_right]; intro h; have := (mem_filter.mp h).2.1; omega
        · exact disjoint_empty_right _
    let score : Fin 13 → ℕ := fun v =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card -
      (((∅ : Finset (Fin k)).filter fun c => v ∈ A_all c).card +
       (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A_all (cols t')).card)
    have hhall : ∀ b : ℕ, ((A_all (cols t)).filter fun v => score v ≤ b).card ≤ b := by
      intro b
      by_cases hble : b + 1 ≤ (A_all (cols t)).card
      · have hcl' : ((A_all (cols t)).filter fun v =>
            ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
            (Rt.filter fun c' => v ∈ A_all c').card + (b + 1)).card < b + 1 := by
          have hRt_def : ∅ ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols = Rt := empty_union _
          simpa only [CanLast, hRt_def] using hcl (b + 1) (by omega) hble
        have hle : ((A_all (cols t)).filter fun v => score v ≤ b).card ≤
            ((A_all (cols t)).filter fun v =>
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
              (Rt.filter fun c' => v ∈ A_all c').card + (b + 1)).card := by
          refine card_le_card fun v hv => ?_
          obtain ⟨hvA, hsc⟩ := mem_filter.mp hv
          have hs := hscore_eq v; rw [if_pos hvA] at hs
          exact mem_filter.mpr ⟨hvA, by dsimp only [score] at hsc; omega⟩
        omega
      · have hle : ((A_all (cols t)).filter fun v => score v ≤ b).card ≤ (A_all (cols t)).card :=
          card_le_card (filter_subset _ _)
        omega
    obtain ⟨r, f, hfinj, hfimg, hfstair⟩ := exists_staircase_enum (A_all (cols t)) score hhall
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hsi := hfstair i
    have hfiA : f i ∈ A_all (cols t) := by rw [hfimg]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    have hcl1 := hcl 1 (by omega) (Nat.succ_le_of_lt (card_pos.mpr ⟨f i, hfiA⟩))
    have hcl1' : ((A_all (cols t)).filter fun v =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
        (Rt.filter fun c' => v ∈ A_all c').card + 1).card < 1 := by
      simpa only [CanLast, Rt, empty_union] using hcl1
    have hge1 : ¬ (((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
        (Rt.filter fun c' => f i ∈ A_all c').card + 1) := by
      intro hlt
      have hpos : 1 ≤ ((A_all (cols t)).filter fun v =>
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
          (Rt.filter fun c' => v ∈ A_all c').card + 1).card :=
        card_pos.mpr ⟨f i, mem_filter.mpr ⟨hfiA, hlt⟩⟩
      omega
    have hs := hscore_eq (f i); rw [if_pos hfiA] at hs
    dsimp only [score] at hsi; omega

lemma exists_Phi_min_schedule_gen {k : ℕ} (hk8 : k ≤ 8)
    (P : Block13) (avail : Fin 13 → Fin k → ℕ) (need : Fin 13 → ℕ) (cap : Fin k → ℕ)
    (hav_le13 : ∀ v c, avail v c ≤ 13)
    (cA cAv : ℕ) (fix_mask : Finset (Fin k)) (A_fix : Fin k → Block13)
    (hex : ∃ A : Fin k → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) ∧
      (∀ c ∈ fix_mask, A c = A_fix c)) :
    ∃ A : Fin k → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) ∧
      (∀ c ∈ fix_mask, A c = A_fix c) ∧
      (∀ v ∈ P, ∀ c₁ c₂ : Fin k, c₁ ≠ c₂ → c₁ ∉ fix_mask → c₂ ∉ fix_mask →
        v ∈ A c₁ → 1 ≤ avail v c₂ → v ∉ A c₂ → (A c₂).card + 1 ≤ cap c₂ →
        cA * (A c₁).card + cAv * avail v c₂ ≤ cA * ((A c₂).card + 1) + cAv * avail v c₁) := by
  let Valid : (Fin k → Block13) → Prop := fun A =>
    (∀ c, A c ⊆ P) ∧ (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
    (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) ∧
    (∀ c, (A c).card ≤ cap c) ∧ (∀ c ∈ fix_mask, A c = A_fix c)
  let phi : (Fin k → Block13) → ℕ := fun A =>
    cA * (∑ c : Fin k, (A c).card ^ 2) + 2 * cAv * (∑ c : Fin k, ∑ v ∈ A c, (13 - avail v c))
  have hexn : ∃ n : ℕ, ∃ A : Fin k → Block13, Valid A ∧ phi A = n := by
    obtain ⟨A₀, h1, h2, h3, h4, h5⟩ := hex; exact ⟨phi A₀, A₀, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  obtain ⟨A, hAV, hAphi⟩ := Nat.find_spec hexn
  have hAmin : ∀ A' : Fin k → Block13, Valid A' → phi A ≤ phi A' := fun A' hA' =>
    hAphi ▸ Nat.find_min' hexn ⟨A', hA', rfl⟩
  obtain ⟨hAsub, hAval, hAdeg, hAcap, hAfix⟩ := hAV
  refine ⟨A, hAsub, hAval, hAdeg, hAcap, hAfix, ?_⟩
  intro v hvP c₁ c₂ hne hc1nf hc2nf hv1 hav2 hv2 hroom
  let A' : Fin k → Block13 := fun c =>
    if c = c₁ then (A c₁).erase v else if c = c₂ then insert v (A c₂) else A c
  have hA'V : Valid A' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [A']; split_ifs
      · exact (erase_subset v _).trans (hAsub c₁)
      · exact insert_subset hvP (hAsub c₂)
      · exact hAsub c
    · intro c u hu; dsimp only [A'] at hu; split_ifs at hu with k1 k2
      · subst k1; exact hAval c u (mem_of_mem_erase hu)
      · subst k2; rcases mem_insert.mp hu with rfl | hu'; exact hav2; exact hAval c u hu'
      · exact hAval c u hu
    · intro u huP
      by_cases huv : u = v
      · subst huv
        have h1 : (univ.filter fun c : Fin k => u ∈ A' c) = insert c₂ ((univ.filter fun c : Fin k => u ∈ A c).erase c₁) := by
          ext c; simp only [A', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hc1 : c = c₁
          · subst hc1; simp [hne]
          · by_cases hc2 : c = c₂; subst hc2; simp [hne.symm]; simp [hc1, hc2]
        rw [h1]
        have hc2not : c₂ ∉ (univ.filter fun c : Fin k => u ∈ A c).erase c₁ := fun h => hv2 (mem_filter.mp (mem_erase.mp h).2).2
        have hc1in : c₁ ∈ univ.filter fun c : Fin k => u ∈ A c := mem_filter.mpr ⟨mem_univ c₁, hv1⟩
        rw [card_insert_of_notMem hc2not, card_erase_of_mem hc1in, hAdeg u huP]
        have hpos : 1 ≤ need u := by rw [← hAdeg u huP]; exact card_pos.mpr ⟨c₁, hc1in⟩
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
      have h1 : c ≠ c₁ := fun h => hc1nf (h ▸ hc)
      have h2 : c ≠ c₂ := fun h => hc2nf (h ▸ hc)
      simp [h1, h2, hAfix c hc]
  have hle := hAmin A' hA'V
  have hA1c : (A' c₁).card + 1 = (A c₁).card := by
    have h1 : A' c₁ = (A c₁).erase v := by simp [A']
    rw [h1, card_erase_of_mem hv1]; have := card_pos.mpr ⟨v, hv1⟩; omega
  have hA2c : (A' c₂).card = (A c₂).card + 1 := by
    have h1 : A' c₂ = insert v (A c₂) := by simp [A', hne.symm]
    rw [h1, card_insert_of_notMem hv2]
  have hS_sq := sum_update_two (fun c => (A c).card ^ 2) (fun c => (A' c).card ^ 2) c₁ c₂ hne
    (fun c h1 h2 => by simp [A', h1, h2])
  have hS_av := sum_update_two (fun c => ∑ u ∈ A c, (13 - avail u c))
    (fun c => ∑ u ∈ A' c, (13 - avail u c)) c₁ c₂ hne (fun c h1 h2 => by simp [A', h1, h2])
  have hA1av : (∑ u ∈ A' c₁, (13 - avail u c₁)) + (13 - avail v c₁) = ∑ u ∈ A c₁, (13 - avail u c₁) := by
    have h1 : A' c₁ = (A c₁).erase v := by simp [A']
    rw [h1, add_comm]; exact add_sum_erase _ (fun u => 13 - avail u c₁) hv1
  have hA2av : (∑ u ∈ A' c₂, (13 - avail u c₂)) = (∑ u ∈ A c₂, (13 - avail u c₂)) + (13 - avail v c₂) := by
    have h1 : A' c₂ = insert v (A c₂) := by simp [A', hne.symm]
    rw [h1, sum_insert hv2, add_comm]
  have h13_1 := hav_le13 v c₁; have h13_2 := hav_le13 v c₂
  have hsq_z : ((∑ c : Fin k, (A' c).card ^ 2 : ℕ) : ℤ) - ((∑ c : Fin k, (A c).card ^ 2 : ℕ) : ℤ) =
      2 * (((A c₂).card : ℤ) + 1 - ((A c₁).card : ℤ)) := by
    have h1 : ((A' c₁).card : ℤ) = ((A c₁).card : ℤ) - 1 := by omega
    have h2 : ((A' c₂).card : ℤ) = ((A c₂).card : ℤ) + 1 := by omega
    have hs : ((∑ c : Fin k, (A' c).card ^ 2 : ℕ) : ℤ) + (((A c₁).card : ℤ) ^ 2 + ((A c₂).card : ℤ) ^ 2) =
        ((∑ c : Fin k, (A c).card ^ 2 : ℕ) : ℤ) + (((A' c₁).card : ℤ) ^ 2 + ((A' c₂).card : ℤ) ^ 2) := by
      exact_mod_cast hS_sq
    rw [h1, h2] at hs; linarith
  have hav_z : ((∑ c : Fin k, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) -
      ((∑ c : Fin k, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) =
      ((avail v c₁ : ℤ) - (avail v c₂ : ℤ)) := by
    have h1 : ((∑ u ∈ A' c₁, (13 - avail u c₁) : ℕ) : ℤ) + (13 - (avail v c₁ : ℤ)) =
        ((∑ u ∈ A c₁, (13 - avail u c₁) : ℕ) : ℤ) := by
      have : ((∑ u ∈ A' c₁, (13 - avail u c₁) : ℕ) : ℤ) + ((13 - avail v c₁ : ℕ) : ℤ) =
          ((∑ u ∈ A c₁, (13 - avail u c₁) : ℕ) : ℤ) := by exact_mod_cast hA1av
      omega
    have h2 : ((∑ u ∈ A' c₂, (13 - avail u c₂) : ℕ) : ℤ) =
        ((∑ u ∈ A c₂, (13 - avail u c₂) : ℕ) : ℤ) + (13 - (avail v c₂ : ℤ)) := by
      have : ((∑ u ∈ A' c₂, (13 - avail u c₂) : ℕ) : ℤ) =
          ((∑ u ∈ A c₂, (13 - avail u c₂) : ℕ) : ℤ) + ((13 - avail v c₂ : ℕ) : ℤ) := by exact_mod_cast hA2av
      omega
    have hs : ((∑ c : Fin k, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) +
        (((∑ u ∈ A c₁, (13 - avail u c₁) : ℕ) : ℤ) + ((∑ u ∈ A c₂, (13 - avail u c₂) : ℕ) : ℤ)) =
        ((∑ c : Fin k, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) +
        (((∑ u ∈ A' c₁, (13 - avail u c₁) : ℕ) : ℤ) + ((∑ u ∈ A' c₂, (13 - avail u c₂) : ℕ) : ℤ)) := by
      exact_mod_cast hS_av
    linarith
  have hlez : (phi A : ℤ) ≤ (phi A' : ℤ) := by exact_mod_cast hle
  have hp1 : (phi A : ℤ) = (cA : ℤ) * ((∑ c : Fin k, (A c).card ^ 2 : ℕ) : ℤ) +
      2 * (cAv : ℤ) * ((∑ c : Fin k, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) := by push_cast [phi]; ring
  have hp2 : (phi A' : ℤ) = (cA : ℤ) * ((∑ c : Fin k, (A' c).card ^ 2 : ℕ) : ℤ) +
      2 * (cAv : ℤ) * ((∑ c : Fin k, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) := by push_cast [phi]; ring
  have hdiff : (0 : ℤ) ≤ 2 * ((cA : ℤ) * ((A c₂).card + 1 : ℤ) - (cA : ℤ) * ((A c₁).card : ℤ) +
      (cAv : ℤ) * ((avail v c₁ : ℤ) - (avail v c₂ : ℤ))) := by
    have : (phi A' : ℤ) - (phi A : ℤ) = 2 * ((cA : ℤ) * ((A c₂).card + 1 : ℤ) - (cA : ℤ) * ((A c₁).card : ℤ) +
        (cAv : ℤ) * ((avail v c₁ : ℤ) - (avail v c₂ : ℤ))) := by
      rw [hp1, hp2]; linear_combination (cA : ℤ) * hsq_z + 2 * (cAv : ℤ) * hav_z
    linarith
  have _ := hk8
  zify; linarith

lemma exists_w2min_col_h2 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL3_lo : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7)
    (hexk : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let n3 := (L.filter fun b => b.card = 3).card
    ∃ c3 : ↑L3 → Fin k,
      let S := fun c : Fin k => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
      let a := fun c : Fin k => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
      let b := fun c : Fin k => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
      let w := fun c : Fin k => (S c).card
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ i j : Fin k, i ≤ j → w j ≤ w i) ∧
      (∀ c, w c = 4 * a c + 3 * b c) ∧
      (∀ c, a c ≤ 2) ∧
      (∑ c : Fin k, a c = 5) ∧
      (∑ c : Fin k, b c = n3) ∧
      (7 ≤ n3 ∧ n3 ≤ 8) ∧
      (∀ c, 3 ≤ w c) ∧
      (∀ c, w c ≤ 13) ∧
      (∀ (c₁ c₂ : Fin k) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty) ∧
      (∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1) := by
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
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd] at hc; change L3.card = L4.card + n3 at hc; change L4.card = 5 at hn4; omega
  have hn3_rng : 7 ≤ n3 ∧ n3 ≤ 8 := by
    change 12 ≤ L3.card at hL3_lo; change L3.card ≤ 13 at hL3_hi; omega
  let Sfn : (↑L3 → Fin k) → Fin k → Block13 := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 → Fin k) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hVne : Valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := hexk; exact ⟨c0, mem_filter.mpr ⟨mem_univ c0, hc0⟩⟩
  obtain ⟨c0, hc0V, hc0min⟩ := exists_min_image Valid (fun col => ∑ c : Fin k, (Sfn col c).card ^ 2) hVne
  obtain ⟨perm, hperm⟩ := exists_monotone_perm k (fun c => 13 - (Sfn c0 c).card)
  let c3 : ↑L3 → Fin k := fun A => perm.symm (c0 A)
  have hc0 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B := (mem_filter.mp hc0V).2
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hi h =>
    hc0 A B hAB hi (perm.symm.injective h)
  have hSfn_eq : ∀ c : Fin k, Sfn c3 c = Sfn c0 (perm c) := fun c => by
    simp only [Sfn, c3]; congr 1; ext A; simp [Equiv.symm_apply_eq]
  have hc3min : ∀ col ∈ Valid, ∑ c : Fin k, (Sfn c3 c).card ^ 2 ≤ ∑ c : Fin k, (Sfn col c).card ^ 2 := by
    intro col hcol
    have hsum_eq : ∑ c : Fin k, (Sfn c3 c).card ^ 2 = ∑ c : Fin k, (Sfn c0 c).card ^ 2 := by
      calc ∑ c : Fin k, (Sfn c3 c).card ^ 2 = ∑ c : Fin k, (Sfn c0 (perm c)).card ^ 2 :=
            sum_congr rfl fun c _ => by rw [hSfn_eq c]
        _ = ∑ c : Fin k, (Sfn c0 c).card ^ 2 := Equiv.sum_comp perm (fun c => (Sfn c0 c).card ^ 2)
    rw [hsum_eq]; exact hc0min col hcol
  let S := Sfn c3
  let a := fun c : Fin k => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin k => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w := fun c : Fin k => (S c).card
  have hw_le13 : ∀ c : Fin k, w c ≤ 13 := fun c => (card_le_card (subset_univ (S c))).trans (by simp)
  have hw_sort : ∀ i j : Fin k, i ≤ j → w j ≤ w i := fun i j hij => by
    have h1 := hperm i j hij
    have hle1 : (Sfn c0 (perm i)).card ≤ 13 := (card_le_card (subset_univ _)).trans (by simp)
    have hle2 : (Sfn c0 (perm j)).card ≤ 13 := (card_le_card (subset_univ _)).trans (by simp)
    change (Sfn c3 j).card ≤ (Sfn c3 i).card; rw [hSfn_eq i, hSfn_eq j]; omega
  have hpw_c : ∀ c : Fin k, ((L3.attach.filter fun A => c3 A = c) : Set ↑L3).PairwiseDisjoint (fun A => A.1) := by
    intro c A hA B hB hne
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
    exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hw_eq : ∀ c : Fin k, w c = 4 * a c + 3 * b c := fun c => by
    change ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card = 4 * a c + 3 * b c
    rw [card_biUnion (hpw_c c)]
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
      ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · intro hc; have hL := (mem_L3_filter rfl A).1; have h3 := (mem_L3_filter rfl A).2; have h4 := hb4 A.1 hL
        by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    have h4s : ∑ A ∈ F4, A.1.card = 4 * a c := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 4 * a c := by simp [a, F4, mul_comm]
    have h3s : ∑ A ∈ F3, A.1.card = 3 * b c := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 3 * b c := by simp [b, F3, mul_comm]
    rw [hu, sum_union hd, h4s, h3s]
  have ha_le2 : ∀ c : Fin k, a c ≤ 2 := fun c => by
    by_contra hgt
    have h3 : 3 ≤ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card := by
      dsimp only [a] at hgt; omega
    obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq h3
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
    have hm1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y, X ∈ L3.attach.filter (fun A => c3 A = c ∧ A.1.card = 4) →
        Y ∈ L3.attach.filter (fun A => c3 A = c ∧ A.1.card = 4) → X ≠ Y → Disjoint X.1 Y.1 :=
      fun X Y hX hY hne => hpw_c c (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hX).2.1⟩)
        (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hY).2.1⟩) hne
    exact hno3 ⟨A₁.1, (mem_L3_filter rfl A₁).1, A₂.1, (mem_L3_filter rfl A₂).1, A₃.1, (mem_L3_filter rfl A₃).1,
      (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2, (mem_filter.mp hm3).2.2,
      hdisj _ _ hm1 hm2 h12, hdisj _ _ hm1 hm3 h13, hdisj _ _ hm2 hm3 h23⟩
  have hsum_a : ∑ c : Fin k, a c = 5 := by
    have h1 : ∑ c : Fin k, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
      rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
      · intro c₁ _ c₂ _ hne; exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun b => b.card = 4).card := by
      refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_L3_filter rfl A).1, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ?_)
      obtain ⟨hbL, hb4'⟩ := mem_filter.mp hb
      exact ⟨⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩, mem_filter.mpr ⟨mem_attach _ _, hb4'⟩, rfl⟩
    rw [h1, h2]; exact hn4
  have hsum_b : ∑ c : Fin k, b c = n3 := by
    have h1 : ∑ c : Fin k, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
      rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
        exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
      · intro c₁ _ c₂ _ hne; exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
    have h2 : (L3.attach.filter fun A => A.1.card = 3).card = n3 := by
      refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨(mem_L3_filter rfl A).1, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ?_)
      obtain ⟨hbL, hb3'⟩ := mem_filter.mp hb
      exact ⟨⟨b, mem_filter.mpr ⟨hbL, by omega⟩⟩, mem_filter.mpr ⟨mem_attach _ _, hb3'⟩, rfl⟩
    rw [h1, h2]
  have hw2_inter : ∀ (c₁ c₂ : Fin k) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty := by
    intro c₁ c₂ A hcA hgap
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hne12 : c₁ ≠ c₂ := fun h => by subst h; omega
    let c3' : ↑L3 → Fin k := fun X => if X = A then c₂ else c3 X
    have hc3'V : c3' ∈ Valid := by
      refine mem_filter.mpr ⟨mem_univ _, fun X Y hXY hi => ?_⟩
      dsimp only [c3']; split_ifs with hX hY hY'
      · exact absurd (hX.trans hY.symm) hXY
      · intro hcY; subst hX
        obtain ⟨u, hu⟩ := hi; obtain ⟨huA, huY⟩ := mem_inter.mp hu
        have huS : u ∈ S c₂ := mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_attach _ _, hcY.symm⟩, huY⟩
        exact notMem_empty u (hemp ▸ mem_inter.mpr ⟨huA, huS⟩)
      · intro hcX; subst hY'
        obtain ⟨u, hu⟩ := hi; obtain ⟨huX, huA⟩ := mem_inter.mp hu
        have huS : u ∈ S c₂ := mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, hcX⟩, huX⟩
        exact notMem_empty u (hemp ▸ mem_inter.mpr ⟨huA, huS⟩)
      · exact hc3 X Y hXY hi
    have hmin := hc3min c3' hc3'V
    have hS1' : Sfn c3' c₁ = S c₁ \ A.1 := by
      ext u; simp only [Sfn, S, c3', mem_biUnion, mem_filter, mem_attach, true_and, mem_sdiff]
      constructor
      · rintro ⟨X, hcX, huX⟩; by_cases hXA : X = A
        · rw [if_pos hXA] at hcX; exact absurd hcX.symm hne12
        · rw [if_neg hXA] at hcX
          refine ⟨⟨X, hcX, huX⟩, fun huA => hc3 X A hXA ⟨u, mem_inter.mpr ⟨huX, huA⟩⟩ (hcX.trans hcA.symm)⟩
      · rintro ⟨⟨X, hcX, huX⟩, huA⟩
        have hXA : X ≠ A := fun h => huA (h ▸ huX)
        exact ⟨X, by rw [if_neg hXA]; exact hcX, huX⟩
    have hS2' : Sfn c3' c₂ = S c₂ ∪ A.1 := by
      ext u; simp only [Sfn, S, c3', mem_biUnion, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · rintro ⟨X, hcX, huX⟩; by_cases hXA : X = A
        · subst hXA; exact Or.inr huX
        · rw [if_neg hXA] at hcX; exact Or.inl ⟨X, hcX, huX⟩
      · rintro (⟨X, hcX, huX⟩ | huA)
        · have hXA : X ≠ A := fun h => hne12 (hcA.symm.trans (h ▸ hcX))
          exact ⟨X, by rw [if_neg hXA]; exact hcX, huX⟩
        · exact ⟨A, by simp, huA⟩
    have hAsub1 : A.1 ⊆ S c₁ := subset_biUnion_of_mem (u := fun X : ↑L3 => X.1) (mem_filter.mpr ⟨mem_attach _ _, hcA⟩)
    have hAdisj2 : Disjoint (S c₂) A.1 := disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact hemp)
    have hcard1' : (Sfn c3' c₁).card + A.1.card = w c₁ := by
      rw [hS1', card_sdiff_of_subset hAsub1]; have := card_le_card hAsub1; change w c₁ - A.1.card + A.1.card = w c₁; omega
    have hcard2' : (Sfn c3' c₂).card = w c₂ + A.1.card := by
      rw [hS2', card_union_of_disjoint hAdisj2]
    have hSfn_other : ∀ c : Fin k, c ≠ c₁ → c ≠ c₂ → Sfn c3' c = Sfn c3 c := by
      intro c h1 h2; ext u; simp only [Sfn, mem_biUnion, mem_filter, mem_attach, true_and]
      constructor
      · rintro ⟨X, hcX, huX⟩
        have hcX' : (if X = A then c₂ else c3 X) = c := hcX
        by_cases hXA : X = A
        · rw [if_pos hXA] at hcX'; exact absurd hcX'.symm h2
        · rw [if_neg hXA] at hcX'; exact ⟨X, hcX', huX⟩
      · rintro ⟨X, hcX, huX⟩
        have hXA : X ≠ A := fun h => h1 (hcX.symm.trans (h ▸ hcA))
        refine ⟨X, ?_, huX⟩
        change (if X = A then c₂ else c3 X) = c
        rw [if_neg hXA]; exact hcX
    have hsum_upd := sum_update_two (fun c => (Sfn c3 c).card ^ 2) (fun c => (Sfn c3' c).card ^ 2) c₁ c₂ hne12
      (fun c h1 h2 => by rw [hSfn_other c h1 h2])
    have hsq_le : w c₁ ^ 2 + w c₂ ^ 2 ≤ (Sfn c3' c₁).card ^ 2 + (Sfn c3' c₂).card ^ 2 := by
      have hmin' : ∑ c : Fin k, (Sfn c3 c).card ^ 2 ≤ ∑ c : Fin k, (Sfn c3' c).card ^ 2 := hmin
      change (Sfn c3 c₁).card ^ 2 + (Sfn c3 c₂).card ^ 2 ≤ _; omega
    have hApos : 0 < A.1.card := by have := (mem_L3_filter rfl A).2; omega
    have h1z : (w c₁ : ℤ) ^ 2 + (w c₂ : ℤ) ^ 2 ≤ ((Sfn c3' c₁).card : ℤ) ^ 2 + ((Sfn c3' c₂).card : ℤ) ^ 2 := by exact_mod_cast hsq_le
    have hc1z : ((Sfn c3' c₁).card : ℤ) = (w c₁ : ℤ) - (A.1.card : ℤ) := by omega
    have hc2z : ((Sfn c3' c₂).card : ℤ) = (w c₂ : ℤ) + (A.1.card : ℤ) := by omega
    rw [hc1z, hc2z] at h1z
    nlinarith
  have hw_ge3 : ∀ c : Fin k, 3 ≤ w c := fun c => by
    by_contra hlt
    have hw0 : w c = 0 := by
      have hw := hw_eq c
      by_cases ha : a c = 0 <;> omega
    have hsum_m : ∑ c' : Fin k, (a c' + b c') = 5 + n3 := by rw [sum_add_distrib, hsum_a, hsum_b]
    have hbig : ∃ c₁ : Fin k, 2 ≤ a c₁ + b c₁ := by
      by_contra hall; push Not at hall
      have hle : ∑ c' : Fin k, (a c' + b c') ≤ k := by
        calc ∑ c' : Fin k, (a c' + b c') ≤ ∑ _c' : Fin k, 1 := sum_le_sum fun c' _ => by have := hall c'; omega
          _ = k := by simp
      omega
    obtain ⟨c₁, hge2⟩ := hbig
    have hne1 : (L3.attach.filter fun A => c3 A = c₁).Nonempty := by
      have hw1 : 6 ≤ w c₁ := by have := hw_eq c₁; omega
      have hS1 : (S c₁).Nonempty := card_pos.mp (by change 0 < w c₁; omega)
      obtain ⟨u, hu⟩ := hS1; obtain ⟨A, hA, _⟩ := mem_biUnion.mp hu; exact ⟨A, hA⟩
    obtain ⟨A, hA⟩ := hne1
    have hA4 : A.1.card ≤ 4 := hb4 A.1 (mem_L3_filter rfl A).1
    have hw1 : 6 ≤ w c₁ := by have := hw_eq c₁; omega
    obtain ⟨u, hu⟩ := hw2_inter c₁ c A (mem_filter.mp hA).2 (by omega)
    have huS : u ∈ S c := (mem_inter.mp hu).2
    have hpos : 0 < w c := card_pos.mpr ⟨u, huS⟩
    omega
  have hlight_one : ∀ c : Fin k, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1 := fun c hle4 => by
    have hsum1 : a c + b c = 1 := by have := hw_eq c; have := hw_ge3 c; omega
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : L3.attach.filter (fun A => c3 A = c) = F4 ∪ F3 := by
      ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · intro hc; have hL := (mem_L3_filter rfl A).1; have h3 := (mem_L3_filter rfl A).2; have h4 := hb4 A.1 hL
        by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    rw [hu, card_union_of_disjoint hd]; exact hsum1
  exact ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one⟩

lemma two_mul_L2_eq (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5) :
    2 * (L.filter fun e => e.card = 2).card = 96 - 6 * (L.filter fun b => b.card = 3).card := by
  have h78 : 3 * (L.filter fun b => b.card = 4).card +
      2 * (L.filter fun b => 3 ≤ b.card).card + L.card = 78 := by
    convert count_4_3_eq_78 L hsize hlin hcov hb4
  have hL3_split : (L.filter fun b => 3 ≤ b.card).card =
      (L.filter fun b => b.card = 4).card + (L.filter fun b => b.card = 3).card := by
    have hu : (L.filter fun b => 3 ≤ b.card) =
        (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) := by
      ext b; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hbL, hb3⟩; have hb4' := hb4 b hbL
        by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
    have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd] at hc; exact hc
  have hL_split : L.card = (L.filter fun e => e.card = 2).card + (L.filter fun b => 3 ≤ b.card).card := by
    have hu : L = (L.filter fun e => e.card = 2) ∪ (L.filter fun b => 3 ≤ b.card) := by
      ext b; simp only [mem_union, mem_filter]
      constructor
      · intro hbL; have h2 := hsize b hbL
        by_cases h : b.card = 2; exact Or.inl ⟨hbL, h⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, _⟩ | ⟨hbL, _⟩) <;> exact hbL
    have hd : Disjoint (L.filter fun e => e.card = 2) (L.filter fun b => 3 ≤ b.card) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd] at hc; exact hc
  omega

lemma pair_eq_S_out (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (P : Block13) :
    let L2 := L.filter fun e => e.card = 2
    let n3 := (L.filter fun b => b.card = 3).card
    let non_e2 := (P.offDiag.filter fun p => ({p.1, p.2} : Block13) ∉ L2).card
    let S_out := 2 * (L2.filter fun e => Disjoint e P).card
    2 * (∑ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) + non_e2 + S_out =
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
      · intro he; have he2 : e.card = 2 := (mem_filter.mp he).2
        have hle : (e ∩ P).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
        by_cases h2 : (e ∩ P).card = 2
        · left; refine ⟨he, ?_⟩
          have heq : e ∩ P = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact heq ▸ inter_subset_right
        · by_cases h1 : (e ∩ P).card = 1
          · right; left; exact ⟨he, h1⟩
          · right; right; exact ⟨he, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint L2_in (L2_cross ∪ L2_out) := disjoint_left.mpr fun e h1 h2 => by
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp h1).1).2
      have hsub := (mem_filter.mp h1).2
      have hi2 : (e ∩ P).card = 2 := by rw [inter_eq_left.mpr hsub]; exact he2
      rcases mem_union.mp h2 with hc | ho
      · have := (mem_filter.mp hc).2; omega
      · have := disjoint_iff_inter_eq_empty.mp (mem_filter.mp ho).2; rw [this, card_empty] at hi2; omega
    have hd2 : Disjoint L2_cross L2_out := disjoint_left.mpr fun e h1 h2 => by
      have h1' := (mem_filter.mp h1).2
      have h2' := disjoint_iff_inter_eq_empty.mp (mem_filter.mp h2).2
      rw [h2', card_empty] at h1'; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2] at hc; omega
  have hsum_P : ∑ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 2 * L2_in.card + L2_cross.card := by
    have h1 : ∑ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = ∑ e ∈ L2, (e ∩ P).card := by
      have hlhs : ∑ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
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
      · intro he; have he2 : e.card = 2 := (mem_filter.mp he).2
        have hle : (e ∩ P).card ≤ 2 := (card_le_card inter_subset_left).trans (by omega)
        by_cases h2 : (e ∩ P).card = 2
        · left; refine ⟨he, ?_⟩
          have heq : e ∩ P = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact heq ▸ inter_subset_right
        · by_cases h1 : (e ∩ P).card = 1; right; left; exact ⟨he, h1⟩
          right; right; exact ⟨he, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hd1 : Disjoint L2_in (L2_cross ∪ L2_out) := disjoint_left.mpr fun e h1 h2 => by
      have he2 : e.card = 2 := (mem_filter.mp (mem_filter.mp h1).1).2
      have hi2 : (e ∩ P).card = 2 := by rw [inter_eq_left.mpr (mem_filter.mp h1).2]; exact he2
      rcases mem_union.mp h2 with hc | ho
      · have := (mem_filter.mp hc).2; omega
      · have := disjoint_iff_inter_eq_empty.mp (mem_filter.mp ho).2; rw [this, card_empty] at hi2; omega
    have hd2 : Disjoint L2_cross L2_out := disjoint_left.mpr fun e h1 h2 => by
      have h1' := (mem_filter.mp h1).2; have h2' := disjoint_iff_inter_eq_empty.mp (mem_filter.mp h2).2
      rw [h2', card_empty] at h1'; omega
    rw [hu, sum_union hd1, sum_union hd2]
    have s_in : ∑ e ∈ L2_in, (e ∩ P).card = 2 * L2_in.card := by
      calc ∑ e ∈ L2_in, (e ∩ P).card = ∑ _e ∈ L2_in, 2 := sum_congr rfl fun e he => by
            rw [inter_eq_left.mpr (mem_filter.mp he).2]; exact (mem_filter.mp (mem_filter.mp he).1).2
        _ = 2 * L2_in.card := by simp [mul_comm]
    have s_cr : ∑ e ∈ L2_cross, (e ∩ P).card = L2_cross.card := by
      calc ∑ e ∈ L2_cross, (e ∩ P).card = ∑ _e ∈ L2_cross, 1 := sum_congr rfl fun e he => (mem_filter.mp he).2
        _ = L2_cross.card := by simp
    have s_out : ∑ e ∈ L2_out, (e ∩ P).card = 0 := sum_eq_zero fun e he => by
      rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp he).2, card_empty]
    rw [s_in, s_cr, s_out]; omega
  have h2in : 2 * L2_in.card + non_e2 = P.card * (P.card - 1) := by
    let P_e2 := P.offDiag.filter fun p => ({p.1, p.2} : Block13) ∈ L2
    have hsplit : P_e2.card + non_e2 = P.offDiag.card := by
      have hu : P.offDiag = P_e2 ∪ P.offDiag.filter (fun p => ({p.1, p.2} : Block13) ∉ L2) := by
        ext p; simp only [P_e2, mem_union, mem_filter]; tauto
      have hd : Disjoint P_e2 (P.offDiag.filter fun p => ({p.1, p.2} : Block13) ∉ L2) :=
        disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint hd] at hc; exact hc.symm
    have hoff : P.offDiag.card = P.card * (P.card - 1) := by
      rw [offDiag_card]; cases P.card with | zero => simp | succ n => simp [Nat.mul_succ]
    have hP_e2 : P_e2.card = 2 * L2_in.card := by
      have hfib : P_e2.card = ∑ e ∈ L2_in, (P_e2.filter fun p => ({p.1, p.2} : Block13) = e).card := by
        rw [← card_biUnion]
        · congr 1; ext p; simp only [mem_biUnion, mem_filter]
          constructor
          · intro hp; obtain ⟨hpO, hpL⟩ := mem_filter.mp hp
            obtain ⟨hp1, hp2, _⟩ := mem_offDiag.mp hpO
            refine ⟨{p.1, p.2}, mem_filter.mpr ⟨hpL, fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hp1; rw [mem_singleton.mp hz']; exact hp2⟩, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro e₁ _ e₂ _ hne; exact disjoint_left.mpr fun p h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hfib]
      calc ∑ e ∈ L2_in, (P_e2.filter fun p => ({p.1, p.2} : Block13) = e).card
          = ∑ _e ∈ L2_in, 2 := sum_congr rfl fun e he => by
            obtain ⟨heL2, heP⟩ := mem_filter.mp he
            obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
            have hset : (P_e2.filter fun p => ({p.1, p.2} : Block13) = {x, y}) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩; simp only [P_e2, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _, hab⟩, _⟩, heq⟩
                have ha : a ∈ ({x, y} : Block13) := heq ▸ mem_insert_self a {b}
                have hb : b ∈ ({x, y} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
                rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
                · exact absurd rfl hab
                · rw [mem_singleton.mp hb']; exact Or.inl ⟨rfl, rfl⟩
                · rw [mem_singleton.mp ha']; exact Or.inr ⟨rfl, rfl⟩
                · exact absurd ((mem_singleton.mp ha').trans (mem_singleton.mp hb').symm) hab
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨heP (mem_insert_self _ _), heP (mem_insert_of_mem (mem_singleton_self _)), hxy⟩, heL2⟩, rfl⟩
                · exact ⟨⟨⟨heP (mem_insert_of_mem (mem_singleton_self _)), heP (mem_insert_self _ _), hxy.symm⟩, by rw [pair_comm]; exact heL2⟩, pair_comm _ _⟩
            rw [hset, card_pair (fun h => hxy (Prod.mk.inj h).1)]
        _ = 2 * L2_in.card := by simp [mul_comm]
    omega
  dsimp only [S_out, L2_out] at *; omega

end E19H2

namespace E19H2

/-- Context for Part 1 (`|Q10| ≤ 1`, `k = 6`, `7 ≤ n3 ≤ 8`). -/
structure Ctx6H2 where
  L : Finset Block13
  L3 : Finset Block13
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hW12 : 12 ≤ (L3.biUnion id).card
  hL3_lo : 12 ≤ L3.card
  hL3_hi : L3.card ≤ 13
  hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃
  c3 : ↑L3 → Fin 6
  hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  S : Fin 6 → Block13
  hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  a : Fin 6 → ℕ
  b : Fin 6 → ℕ
  w : Fin 6 → ℕ
  ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  hw_def : ∀ c, w c = (S c).card
  hw_sort : ∀ i j : Fin 6, i ≤ j → w j ≤ w i
  hw_eq : ∀ c, w c = 4 * a c + 3 * b c
  ha_le2 : ∀ c, a c ≤ 2
  hsum_a : ∑ c : Fin 6, a c = 5
  n3 : ℕ
  hn3_def : n3 = (L.filter fun b => b.card = 3).card
  hsum_b : ∑ c : Fin 6, b c = n3
  hn3_rng : 7 ≤ n3 ∧ n3 ≤ 8
  hw_ge3 : ∀ c, 3 ≤ w c
  hw_le13 : ∀ c, w c ≤ 13
  hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty
  hlight_one : ∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1
  hQ10 : (univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1

namespace Ctx6H2

variable (ctx : Ctx6H2)

abbrev L2 : Finset Block13 := ctx.L.filter fun e => e.card = 2
abbrev d2 (v : Fin 13) : ℕ := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card
abbrev d4 (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card
abbrev d3 (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b).card
abbrev P : Block13 := univ.filter fun v : Fin 13 => 8 ≤ ctx.d2 v
abbrev m (c : Fin 6) : ℕ := ctx.a c + ctx.b c
abbrev av (v : Fin 13) (c : Fin 6) : ℕ :=
  ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card
abbrev inS (v : Fin 13) : Finset (Fin 6) := univ.filter fun c : Fin 6 => v ∈ ctx.S c

lemma deg12 (v : Fin 13) : ctx.d2 v + 3 * ctx.d4 v + 2 * ctx.d3 v = 12 := by
  convert deg_eq_12_gen ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 v

lemma d2_le12 (v : Fin 13) : ctx.d2 v ≤ 12 := by have := ctx.deg12 v; omega

lemma d2_ne11 (v : Fin 13) : ctx.d2 v ≠ 11 := by have := ctx.deg12 v; omega

lemma d2_ge8_of_mem_P {v : Fin 13} (hv : v ∈ ctx.P) : 8 ≤ ctx.d2 v := (mem_filter.mp hv).2

lemma d2_le7_of_not_P {v : Fin 13} (hv : v ∉ ctx.P) : ctx.d2 v ≤ 7 := by
  by_contra h; exact hv (mem_filter.mpr ⟨mem_univ v, by omega⟩)

lemma Q10_unique {u w : Fin 13} (hu : 10 ≤ ctx.d2 u) (hw : 10 ≤ ctx.d2 w) : u = w := by
  by_contra hne
  have hsub : ({u, w} : Block13) ⊆ univ.filter fun v : Fin 13 => 10 ≤ ctx.d2 v := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_filter.mpr ⟨mem_univ _, hu⟩
    · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hw⟩
  have h2 := (card_le_card hsub).trans ctx.hQ10
  rw [card_pair hne] at h2; omega
lemma sum_w_eq : ∑ c : Fin 6, ctx.w c = 20 + 3 * ctx.n3 := by
  calc ∑ c : Fin 6, ctx.w c = ∑ c : Fin 6, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_eq c
    _ = 4 * (∑ c : Fin 6, ctx.a c) + 3 * (∑ c : Fin 6, ctx.b c) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 20 + 3 * ctx.n3 := by rw [ctx.hsum_a, ctx.hsum_b]

lemma sum_m_eq : ∑ c : Fin 6, ctx.m c = 5 + ctx.n3 := by
  calc ∑ c : Fin 6, ctx.m c = (∑ c : Fin 6, ctx.a c) + (∑ c : Fin 6, ctx.b c) := sum_add_distrib
    _ = 5 + ctx.n3 := by rw [ctx.hsum_a, ctx.hsum_b]

lemma m_ge1 (c : Fin 6) : 1 ≤ ctx.m c := by
  have := ctx.hw_eq c; have := ctx.hw_ge3 c; dsimp only [m]; by_cases ha : ctx.a c = 0 <;> omega

lemma m_eq_filter_card (c : Fin 6) :
    ctx.m c = (ctx.L3.attach.filter fun A => ctx.c3 A = c).card := by
  let F4 := ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4
  let F3 := ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 3
  have hu : ctx.L3.attach.filter (fun A => ctx.c3 A = c) = F4 ∪ F3 := by
    ext A; simp only [F4, F3, mem_filter, mem_attach, true_and, mem_union]
    constructor
    · intro hc; have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2
      have h4 := ctx.hb4 A.1 hL
      by_cases h : A.1.card = 4; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
    have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  rw [hu, card_union_of_disjoint hd, ← ctx.ha_def c, ← ctx.hb_def c]

lemma inS_card (v : Fin 13) : (ctx.inS v).card = ctx.d4 v + ctx.d3 v := by
  let Bv := ctx.L3.filter fun b => v ∈ b
  have hbij : Bv.card = (ctx.inS v).card := by
    refine card_bij (fun b hb => ctx.c3 ⟨b, (mem_filter.mp hb).1⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ _, by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, (mem_filter.mp hb).2⟩⟩)
      (fun b₁ h1 b₂ h2 heq => ?_) (fun c hc => ?_)
    · by_contra hne
      exact ctx.hc3 ⟨b₁, (mem_filter.mp h1).1⟩ ⟨b₂, (mem_filter.mp h2).1⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
    · have hvS := (mem_filter.mp hc).2
      rw [ctx.hS_def c] at hvS; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, (mem_filter.mp hA).2⟩
  rw [← hbij]
  have hsp : Bv = (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) := by
    ext b; simp only [Bv, ctx.hL3_def, mem_filter, mem_union]
    constructor
    · rintro ⟨⟨hbL, hb3⟩, hvb⟩; have := ctx.hb4 b hbL
      by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
    · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
  have hd : Disjoint (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b) (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) :=
    disjoint_left.mpr fun b h4 h3 => by have := (mem_filter.mp h4).2.1; have := (mem_filter.mp h3).2.1; omega
  rw [hsp, card_union_of_disjoint hd]

lemma av_ge_sub (v : Fin 13) (c : Fin 6) (hvS : v ∉ ctx.S c) :
    ctx.d2 v ≤ ctx.av v c + ctx.w c := by
  have hN2 := card_N2_eq_d2 ctx.L ctx.hlin v
  have hav := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c) hvS
  have hsp := card_sdiff_add_card_inter ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) (ctx.S c)
  have hle : (((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) ∩ ctx.S c).card ≤ ctx.w c := by
    rw [ctx.hw_def c]; exact card_le_card inter_subset_right
  dsimp only [d2, av] at *; rw [hav] at hsp; omega

lemma av_le_12_sub (v : Fin 13) (c : Fin 6) (hvS : v ∉ ctx.S c) :
    ctx.av v c + ctx.w c ≤ 12 := by
  have h := avail_le_sub_w ctx.L ctx.hlin v (ctx.S c) hvS
  have hw12 : ctx.w c ≤ 12 := by
    rw [ctx.hw_def c]
    have hsub : ctx.S c ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvS (h ▸ hu), mem_univ u⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
  rw [← ctx.hw_def c] at h; dsimp only [av] at *; omega
lemma av_zero_of_mem_S {v : Fin 13} {c : Fin 6} (hvS : v ∈ ctx.S c) : ctx.av v c = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hdisj
  exact disjoint_left.mp hdisj (mem_filter.mp he).2.2 hvS

lemma av_add_av_ge (v : Fin 13) {c₁ c₂ : Fin 6} (hne : c₁ ≠ c₂)
    (h1 : v ∉ ctx.S c₁) (h2 : v ∉ ctx.S c₂) :
    ctx.d2 v ≤ ctx.av v c₁ + ctx.av v c₂ + ctx.m c₁ * ctx.m c₂ := by
  have h := avail_union_pair_bound ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.c3 ctx.S ctx.hS_def v c₁ c₂ hne
  rw [← ctx.m_eq_filter_card c₁, ← ctx.m_eq_filter_card c₂] at h
  have hav1 := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c₁) h1
  have hav2 := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c₂) h2
  have hu := card_union_le (((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c₁)
    (((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c₂)
  dsimp only [d2, av] at *; omega

lemma w_eq8_le2 : (univ.filter fun c : Fin 6 => ctx.w c = 8).card ≤ 2 := by
  have hsub : univ.filter (fun c : Fin 6 => ctx.w c = 8) ⊆ univ.filter fun c : Fin 6 => 2 ≤ ctx.a c :=
    fun c hc => by
      have hw := (mem_filter.mp hc).2; have heq := ctx.hw_eq c; have ha := ctx.ha_le2 c
      exact mem_filter.mpr ⟨mem_univ c, by omega⟩
  have hsum : 2 * (univ.filter fun c : Fin 6 => 2 ≤ ctx.a c).card ≤ ∑ c : Fin 6, ctx.a c := by
    calc 2 * (univ.filter fun c : Fin 6 => 2 ≤ ctx.a c).card
        = ∑ _c ∈ univ.filter (fun c : Fin 6 => 2 ≤ ctx.a c), 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ univ.filter (fun c : Fin 6 => 2 ≤ ctx.a c), ctx.a c := sum_le_sum fun c hc => (mem_filter.mp hc).2
      _ ≤ ∑ c : Fin 6, ctx.a c := sum_le_sum_of_subset (subset_univ _)
  have := ctx.hsum_a; have := card_le_card hsub; omega

lemma S_cL_subset_S_cH {cL cH : Fin 6} (hwL : ctx.w cL = 3) (hmH : 3 ≤ ctx.m cH) (hwH : 8 ≤ ctx.w cH) :
    ctx.S cL ⊆ ctx.S cH := by
  refine w2min_cover ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 ctx.hc3 ctx.S ctx.hS_def ?_ ?_ ?_
  · intro c₁ c₂ A hcA hgap; exact ctx.hw2_inter c₁ c₂ A hcA (by rw [ctx.hw_def c₁, ctx.hw_def c₂]; exact hgap)
  · rw [← ctx.hw_def cL, ← ctx.m_eq_filter_card cH]; omega
  · rw [← ctx.hw_def cL, ← ctx.hw_def cH]; omega

lemma P_card_bounds : ctx.P.card ≤ 4 ∧ (ctx.n3 = 8 → ctx.P.card ≤ 3) := by
  have hpe := pair_eq_S_out ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.P
  have hsum_ge : 8 * ctx.P.card ≤ ∑ v ∈ ctx.P, ctx.d2 v := by
    calc 8 * ctx.P.card = ∑ _v ∈ ctx.P, 8 := by simp [mul_comm]
      _ ≤ ∑ v ∈ ctx.P, ctx.d2 v := sum_le_sum fun v hv => ctx.d2_ge8_of_mem_P hv
  have hsum_le_L2 : ∑ v ∈ ctx.P, ctx.d2 v ≤ 96 - 6 * ctx.n3 := by
    have htot := sum_d2_eq_twice_L2 ctx.L
    have hL2 := two_mul_L2_eq ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4
    have hsub : ∑ v ∈ ctx.P, ctx.d2 v ≤ ∑ v : Fin 13, ctx.d2 v := sum_le_sum_of_subset (subset_univ _)
    dsimp only [d2] at *; have := ctx.hn3_def; omega
  have hP13 : ctx.P.card ≤ 13 := (card_le_card (subset_univ _)).trans (by simp)
  have hquad : 16 * ctx.P.card ≤ ctx.P.card * (ctx.P.card - 1) + (96 - 6 * ctx.n3) := by
    dsimp only [d2] at *; have := ctx.hn3_def; omega
  have hn3r := ctx.hn3_rng
  constructor
  · by_contra h5
    have hP5 : 5 ≤ ctx.P.card := by omega
    have hP6 : ctx.P.card ≤ 6 := by omega
    interval_cases hP : ctx.P.card <;> omega
  · intro hn8
    by_contra h4
    have hP4 : 4 ≤ ctx.P.card := by omega
    have hP6 : ctx.P.card ≤ 6 := by omega
    interval_cases hP : ctx.P.card <;> omega

lemma w_ge8_le4 : (univ.filter fun c : Fin 6 => 8 ≤ ctx.w c).card ≤ 4 := by
  let H := univ.filter fun c : Fin 6 => 8 ≤ ctx.w c
  let E8 := univ.filter fun c : Fin 6 => ctx.w c = 8
  let H9 := univ.filter fun c : Fin 6 => 9 ≤ ctx.w c
  have hsp : H = E8 ∪ H9 := by
    ext c; simp only [H, E8, H9, mem_filter, mem_univ, true_and, mem_union]; omega
  have hd : Disjoint E8 H9 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hHc : H.card = E8.card + H9.card := by rw [hsp, card_union_of_disjoint hd]
  have hE8 : E8.card ≤ 2 := ctx.w_eq8_le2
  have hsumH : 8 * E8.card + 9 * H9.card + 3 * (6 - H.card) ≤ ∑ c : Fin 6, ctx.w c := by
    have h1 : ∑ c ∈ H, ctx.w c + ∑ c ∈ univ \ H, ctx.w c = ∑ c : Fin 6, ctx.w c :=
      sum_add_sum_compl H _
    have h2 : 8 * E8.card + 9 * H9.card ≤ ∑ c ∈ H, ctx.w c := by
      rw [hsp, sum_union hd]
      have s1 : 8 * E8.card ≤ ∑ c ∈ E8, ctx.w c := by
        calc 8 * E8.card = ∑ _c ∈ E8, 8 := by simp [mul_comm]
          _ ≤ ∑ c ∈ E8, ctx.w c := sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
      have s2 : 9 * H9.card ≤ ∑ c ∈ H9, ctx.w c := by
        calc 9 * H9.card = ∑ _c ∈ H9, 9 := by simp [mul_comm]
          _ ≤ ∑ c ∈ H9, ctx.w c := sum_le_sum fun c hc => (mem_filter.mp hc).2
      omega
    have h3 : 3 * (6 - H.card) ≤ ∑ c ∈ univ \ H, ctx.w c := by
      have hc : (univ \ H).card = 6 - H.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      calc 3 * (6 - H.card) = ∑ _c ∈ univ \ H, 3 := by rw [← hc]; simp [mul_comm]
        _ ≤ ∑ c ∈ univ \ H, ctx.w c := sum_le_sum fun c _ => ctx.hw_ge3 c
    omega
  have hsw := ctx.sum_w_eq; have hn3r := ctx.hn3_rng
  have hE8 : E8.card ≤ 2 := ctx.w_eq8_le2
  have hH6 : H.card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
  change H.card ≤ 4; omega

lemma av_ge_bonus_single (v : Fin 13) (c c0 : Fin 6) (hvS : v ∉ ctx.S c) (hv0 : v ∈ ctx.S c0)
    (hm0 : ctx.m c0 = 1) :
    ctx.d2 v + (if ctx.w c0 + 4 < ctx.w c then ctx.a c else 0) +
      (if ctx.w c0 + 3 < ctx.w c then ctx.b c else 0) ≤ ctx.av v c + ctx.w c := by
  have hw0_eq := ctx.hw_eq c0
  have hw0_ge3 := ctx.hw_ge3 c0
  have hw0_le4 : ctx.w c0 ≤ 4 := by dsimp only [m] at hm0; omega
  have hv0_ex : ∃ A : ↑ctx.L3, ctx.c3 A = c0 ∧ v ∈ A.1 := by
    rw [ctx.hS_def c0] at hv0
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hv0
    exact ⟨A, (mem_filter.mp hA).2, hvA⟩
  obtain ⟨A0, hA0c, hvA0⟩ := hv0_ex
  have hA0_card : A0.1.card = ctx.w c0 := by
    obtain ⟨B0, hB0⟩ := card_eq_one.mp (ctx.hlight_one c0 hw0_le4)
    have hA0eq : A0 = B0 := mem_singleton.mp (hB0 ▸ mem_filter.mpr ⟨mem_attach _ _, hA0c⟩)
    have hS0 : ctx.S c0 = A0.1 := by rw [ctx.hS_def c0, hB0, singleton_biUnion, ← hA0eq]
    rw [ctx.hw_def c0, hS0]
  have hbf : (if ctx.w c0 + 4 < ctx.w c then ctx.a c else 0) + (if ctx.w c0 + 3 < ctx.w c then ctx.b c else 0) ≤
      (A0.1 ∩ ctx.S c).card := by
    let F := ctx.L3.attach.filter fun X => ctx.c3 X = c ∧ ctx.w c0 + X.1.card < ctx.w c
    have hF_pw : (F : Set ↑ctx.L3).PairwiseDisjoint (fun X => X.1 ∩ A0.1) := fun X hX Y hY hne => by
      have hd : Disjoint X.1 Y.1 := by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, hu⟩ := hnd
        exact ctx.hc3 X Y hne ⟨u, mem_inter.mpr hu⟩ ((mem_filter.mp hX).2.1.trans (mem_filter.mp hY).2.1.symm)
      exact hd.mono inter_subset_left inter_subset_left
    have hS0 : ctx.S c0 = A0.1 := by
      obtain ⟨B0, hB0⟩ := card_eq_one.mp (ctx.hlight_one c0 hw0_le4)
      have hA0eq : A0 = B0 := mem_singleton.mp (hB0 ▸ mem_filter.mpr ⟨mem_attach _ _, hA0c⟩)
      rw [ctx.hS_def c0, hB0, singleton_biUnion, ← hA0eq]
    have hF_sub : F.biUnion (fun X => X.1 ∩ A0.1) ⊆ A0.1 ∩ ctx.S c := biUnion_subset.mpr fun X hX u hu =>
      mem_inter.mpr ⟨(mem_inter.mp hu).2, by rw [ctx.hS_def c]; exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hX).2.1⟩, (mem_inter.mp hu).1⟩⟩
    have hF_le : F.card ≤ (A0.1 ∩ ctx.S c).card := by
      calc F.card = ∑ _X ∈ F, 1 := by simp
        _ ≤ ∑ X ∈ F, (X.1 ∩ A0.1).card := sum_le_sum fun X hX => by
            rw [← hS0]; exact card_pos.mpr (ctx.hw2_inter c c0 X (mem_filter.mp hX).2.1 (mem_filter.mp hX).2.2)
        _ = (F.biUnion fun X => X.1 ∩ A0.1).card := (card_biUnion hF_pw).symm
        _ ≤ (A0.1 ∩ ctx.S c).card := card_le_card hF_sub
    let F4 := ctx.L3.attach.filter fun X => ctx.c3 X = c ∧ X.1.card = 4
    let F3 := ctx.L3.attach.filter fun X => ctx.c3 X = c ∧ X.1.card = 3
    have hd43 : Disjoint F4 F3 := disjoint_left.mpr fun X h4 h3 => by
      have := (mem_filter.mp h4).2.2; have := (mem_filter.mp h3).2.2; omega
    have hsub43 : (if ctx.w c0 + 4 < ctx.w c then F4 else ∅) ∪ (if ctx.w c0 + 3 < ctx.w c then F3 else ∅) ⊆ F := by
      refine union_subset ?_ ?_
      · split_ifs with h4
        · intro X hX; obtain ⟨hcX, hX4⟩ := (mem_filter.mp hX).2
          exact mem_filter.mpr ⟨mem_attach _ _, hcX, by omega⟩
        · exact empty_subset _
      · split_ifs with h3
        · intro X hX; obtain ⟨hcX, hX3⟩ := (mem_filter.mp hX).2
          exact mem_filter.mpr ⟨mem_attach _ _, hcX, by omega⟩
        · exact empty_subset _
    have hdisj_if : Disjoint (if ctx.w c0 + 4 < ctx.w c then F4 else ∅) (if ctx.w c0 + 3 < ctx.w c then F3 else ∅) := by
      split_ifs <;> simp [hd43]
    have hcard_if := card_le_card hsub43
    rw [card_union_of_disjoint hdisj_if] at hcard_if
    have h4c : (if ctx.w c0 + 4 < ctx.w c then F4 else ∅).card = if ctx.w c0 + 4 < ctx.w c then ctx.a c else 0 := by
      split_ifs <;> simp [ctx.ha_def c, F4]
    have h3c : (if ctx.w c0 + 3 < ctx.w c then F3 else ∅).card = if ctx.w c0 + 3 < ctx.w c then ctx.b c else 0 := by
      split_ifs <;> simp [ctx.hb_def c, F3]
    omega
  let N2v := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  have hsub_sdiff : A0.1 ∩ ctx.S c ⊆ ctx.S c \ N2v := fun u hu => by
    obtain ⟨huA0, huSc⟩ := mem_inter.mp hu
    refine mem_sdiff.mpr ⟨huSc, fun huN => ?_⟩
    obtain ⟨heL, he2, huv⟩ := edge_of_N2 ctx.L ctx.hlin huN
    have hA0L := (mem_L3_filter ctx.hL3_def A0).1
    have hA03 := (mem_L3_filter ctx.hL3_def A0).2
    have hne : ({v, u} : Block13) ≠ A0.1 := fun h => by rw [h] at he2; omega
    have hs : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ A0.1 := fun z hz =>
      mem_inter.mpr ⟨hz, by rcases mem_insert.mp hz with rfl | hz'; exact hvA0; rw [mem_singleton.mp hz']; exact huA0⟩
    have := (card_le_card hs).trans (ctx.hlin _ heL A0.1 hA0L hne)
    rw [card_pair huv.symm] at this; omega
  have hN2c : N2v.card = ctx.d2 v := card_N2_eq_d2 ctx.L ctx.hlin v
  have hav_eq : (N2v \ ctx.S c).card = ctx.av v c := card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c) hvS
  have h1' := card_sdiff_add_card_inter N2v (ctx.S c)
  have h2' := card_sdiff_add_card_inter (ctx.S c) N2v
  rw [inter_comm] at h2'
  have hle_sd := card_le_card hsub_sdiff
  rw [← ctx.hw_def c] at h2'
  omega

lemma can_use_d2_le10 {v : Fin 13} (hvP : v ∈ ctx.P) (hle10 : ctx.d2 v ≤ 10) :
    ctx.d2 v - 7 ≤ (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).card ∧
    (ctx.d2 v = 8 → 2 ≤ (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).card) := by
  let U := univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c
  let Z := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c = 0
  have hpart : (ctx.inS v).card + U.card + Z.card = 6 := by
    have hu : ctx.inS v ∪ (U ∪ Z) = univ := by
      ext c; simp only [inS, U, Z, mem_union, mem_filter, mem_univ, true_and]
      by_cases hS : v ∈ ctx.S c
      · exact ⟨fun _ => trivial, fun _ => Or.inl hS⟩
      · by_cases ha : 1 ≤ ctx.av v c
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ha)⟩
        · exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hS, by omega⟩)⟩
    have hd1 : Disjoint (ctx.inS v) (U ∪ Z) := disjoint_left.mpr fun c h1 h2 => by
      have hvS := (mem_filter.mp h1).2
      rcases mem_union.mp h2 with hU | hZ
      · have h0 := ctx.av_zero_of_mem_S hvS; have := (mem_filter.mp hU).2; omega
      · exact (mem_filter.mp hZ).2.1 hvS
    have hd2 : Disjoint U Z := disjoint_left.mpr fun c hU hZ => by
      have := (mem_filter.mp hU).2; have := (mem_filter.mp hZ).2.2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_univ, Fintype.card_fin] at hc
    omega
  have hZ_w : ∀ c ∈ Z, ctx.d2 v ≤ ctx.w c := fun c hc => by
    have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1
    have h2 := (mem_filter.mp hc).2.2; omega
  have hZ_pair : ∀ c₁ ∈ Z, ∀ c₂ ∈ Z, c₁ ≠ c₂ → ctx.d2 v ≤ ctx.m c₁ * ctx.m c₂ := fun c₁ h1 c₂ h2 hne => by
    have h := ctx.av_add_av_ge v hne (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1
    have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hd12 := ctx.deg12 v; have hd8 := ctx.d2_ge8_of_mem_P hvP
  have hinSc := ctx.inS_card v; have hsw := ctx.sum_w_eq; have hsm := ctx.sum_m_eq; have hn3r := ctx.hn3_rng
  have hZ_le2_of_d8 : ctx.d2 v = 8 → Z.card ≤ 2 := fun hd8eq => by
    by_contra hgt2
    have h3 : 3 ≤ Z.card := by omega
    obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq h3
    obtain ⟨c₁, c₂, c₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
    have hc1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hc2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hc3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hp12 := hZ_pair c₁ hc1 c₂ hc2 h12
    have hp13 := hZ_pair c₁ hc1 c₃ hc3 h13
    have hp23 := hZ_pair c₂ hc2 c₃ hc3 h23
    have hm_ge2 : ∀ c ∈ Z, 2 ≤ ctx.m c := fun c hc => by
      have := hZ_w c hc; have := ctx.hw_eq c; dsimp only [m]; omega
    have hm12 := hm_ge2 c₁ hc1; have hm22 := hm_ge2 c₂ hc2; have hm32 := hm_ge2 c₃ hc3
    have hsum_m3 : 9 ≤ ctx.m c₁ + ctx.m c₂ + ctx.m c₃ := by
      by_cases h1 : ctx.m c₁ = 2
      · rw [h1] at hp12 hp13; omega
      · by_cases h2 : ctx.m c₂ = 2
        · rw [h2] at hp12 hp23; omega
        · by_cases h3 : ctx.m c₃ = 2
          · rw [h3] at hp13 hp23; omega
          · omega
    have hex_m3 : ∃ cH ∈ s3, 3 ≤ ctx.m cH := by
      by_contra hall; push Not at hall
      have h1 := hall c₁ (hs3eq ▸ mem_insert_self _ _)
      have h2 := hall c₂ (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
      have h3 := hall c₃ (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      omega
    obtain ⟨cH, hcHs3, hmH3⟩ := hex_m3
    have hcH := hs3sub hcHs3
    have hinS2 : (ctx.inS v).card = 2 := by omega
    have hdisj : Disjoint s3 (ctx.inS v) := disjoint_left.mpr fun c hc1' hc2' =>
      (mem_filter.mp (hs3sub hc1')).2.1 (mem_filter.mp hc2').2
    have hsum_s3 : 9 ≤ ∑ c ∈ s3, ctx.m c := by
      rw [hs3eq, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]; omega
    have hsum_inS : ∑ c ∈ ctx.inS v, ctx.m c ≤ 3 := by
      have hrest : ∑ c ∈ (s3 ∪ ctx.inS v)ᶜ, ctx.m c ≥ 6 - (s3 ∪ ctx.inS v).card := by
        calc ∑ c ∈ (s3 ∪ ctx.inS v)ᶜ, ctx.m c ≥ ∑ _c ∈ (s3 ∪ ctx.inS v)ᶜ, 1 := sum_le_sum fun c _ => ctx.m_ge1 c
          _ = (s3 ∪ ctx.inS v)ᶜ.card := by simp
          _ = 6 - (s3 ∪ ctx.inS v).card := by rw [card_compl, Fintype.card_fin]
      have hadd := sum_add_sum_compl (s3 ∪ ctx.inS v) ctx.m
      rw [sum_union hdisj] at hadd; rw [card_union_of_disjoint hdisj] at hrest; omega
    have hex1 : ∃ cL ∈ ctx.inS v, ctx.m cL = 1 := by
      by_contra hall; push Not at hall
      have hge4 : 4 ≤ ∑ c ∈ ctx.inS v, ctx.m c := by
        calc 4 = ∑ _c ∈ ctx.inS v, 2 := by rw [sum_const, smul_eq_mul, hinS2]
          _ ≤ ∑ c ∈ ctx.inS v, ctx.m c := sum_le_sum fun c hc => by have := ctx.m_ge1 c; have := hall c hc; omega
      omega
    obtain ⟨cL, hcL, hmL⟩ := hex1
    have hwL3 : ctx.w cL = 3 := by
      have hvS := (mem_filter.mp hcL).2
      rw [ctx.hS_def cL] at hvS; obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
      have hA3 : A.1.card = 3 := by
        have hAL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2
        have h4 := ctx.hb4 A.1 hAL
        by_contra hne3
        have hpos : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, by omega, hvA⟩⟩
        omega
      have hb1 : 1 ≤ ctx.b cL := by rw [ctx.hb_def cL]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2, hA3⟩⟩
      have := ctx.hw_eq cL; dsimp only [m] at hmL; omega
    have hsub := ctx.S_cL_subset_S_cH hwL3 hmH3 (by have := hZ_w cH hcH; omega)
    exact (mem_filter.mp hcH).2.1 (hsub (mem_filter.mp hcL).2)
  constructor
  · by_cases hd8' : ctx.d2 v = 8
    · have := hZ_le2_of_d8 hd8'; change ctx.d2 v - 7 ≤ U.card; omega
    · by_cases hd9 : ctx.d2 v = 9
      · have hZ3 : Z.card ≤ 3 := by
          by_contra h4
          have hZ4 : 4 ≤ Z.card := by omega
          have hmZ : 3 * Z.card ≤ ∑ c ∈ Z, ctx.m c := by
            calc 3 * Z.card = ∑ _c ∈ Z, 3 := by simp [mul_comm]
              _ ≤ ∑ c ∈ Z, ctx.m c := sum_le_sum fun c hc => by have := hZ_w c hc; have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m]; omega
          have hmC : 6 - Z.card ≤ ∑ c ∈ Zᶜ, ctx.m c := by
            have hc : Zᶜ.card = 6 - Z.card := by rw [card_compl, Fintype.card_fin]
            calc 6 - Z.card = ∑ _c ∈ Zᶜ, 1 := by rw [← hc]; simp
              _ ≤ ∑ c ∈ Zᶜ, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
          have haddm := sum_add_sum_compl Z ctx.m
          omega
        change ctx.d2 v - 7 ≤ U.card; omega
      ·
        have hd10 : ctx.d2 v = 10 := by omega
        have hZ2 : Z.card ≤ 2 := by
          by_contra h3
          have hZ3 : 3 ≤ Z.card := by omega
          have hZ_m3 : ∀ c ∈ Z, 3 ≤ ctx.m c := fun c hc => by
            have := hZ_w c hc; have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m]; omega
          obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq hZ3
          obtain ⟨c₁, c₂, c₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3c
          have hc1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
          have hc2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
          have hc3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
          have hp12 := hZ_pair c₁ hc1 c₂ hc2 h12
          have hp13 := hZ_pair c₁ hc1 c₃ hc3 h13
          have hp23 := hZ_pair c₂ hc2 c₃ hc3 h23
          have h2ge4 : 11 ≤ ctx.m c₁ + ctx.m c₂ + ctx.m c₃ := by
            have h1 := hZ_m3 c₁ hc1; have h2 := hZ_m3 c₂ hc2; have h3 := hZ_m3 c₃ hc3
            by_cases k1 : ctx.m c₁ = 3
            · rw [k1] at hp12 hp13; omega
            · by_cases k2 : ctx.m c₂ = 3
              · rw [k2] at hp12 hp23; omega
              · omega
          have hsum_s3 : 11 ≤ ∑ c ∈ s3, ctx.m c := by
            rw [hs3eq, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]; omega
          have hsumC : 3 ≤ ∑ c ∈ s3ᶜ, ctx.m c := by
            have hc : s3ᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hs3c]
            calc 3 = ∑ _c ∈ s3ᶜ, 1 := by rw [← hc]; simp
              _ ≤ ∑ c ∈ s3ᶜ, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
          have haddm := sum_add_sum_compl s3 ctx.m
          omega
        change ctx.d2 v - 7 ≤ U.card; omega
  · intro hd8eq; have := hZ_le2_of_d8 hd8eq; change 2 ≤ U.card; omega

/-- If `d4 v = 0` and `v ∈ S c`, then `1 ≤ b c`. -/
lemma b_pos_of_d4_zero {v : Fin 13} {c : Fin 6} (hd4 : ctx.d4 v = 0) (hvS : v ∈ ctx.S c) : 1 ≤ ctx.b c := by
  rw [ctx.hS_def c] at hvS
  obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
  have hAL := (mem_L3_filter ctx.hL3_def A).1
  have hA3 := (mem_L3_filter ctx.hL3_def A).2
  have hA4 := ctx.hb4 A.1 hAL
  have hne4 : A.1.card ≠ 4 := fun h4 => by
    have hpos : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h4, hvA⟩⟩
    omega
  rw [ctx.hb_def c]
  exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2, by omega⟩⟩

/-- If `d3 v = 0` and `v ∈ S c`, then `1 ≤ a c`. -/
lemma a_pos_of_d3_zero {v : Fin 13} {c : Fin 6} (hd3 : ctx.d3 v = 0) (hvS : v ∈ ctx.S c) : 1 ≤ ctx.a c := by
  rw [ctx.hS_def c] at hvS
  obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hvS
  have hAL := (mem_L3_filter ctx.hL3_def A).1
  have hA3 := (mem_L3_filter ctx.hL3_def A).2
  have hA4 := ctx.hb4 A.1 hAL
  have hne3 : A.1.card ≠ 3 := fun h3 => by
    have hpos : 1 ≤ ctx.d3 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, h3, hvA⟩⟩
    omega
  rw [ctx.ha_def c]
  exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2, by omega⟩⟩

/-- Special case: `d2 v = 12` with `2 ≤ |Z v|` forces `n3 = 8`, `w = (12, 12, 8, 4, 4, 4)`,
    which closes directly in `Fin 7` by splitting color `0` into `(0, 2) + (0, 2)`. -/
lemma close_d2_12_special
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    {v : Fin 13} (hd12 : ctx.d2 v = 12)
    (hZ2 : 2 ≤ (univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c = 0).card) :
    False := by
  let Z := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c = 0
  have hd_zero : ctx.d4 v = 0 ∧ ctx.d3 v = 0 := by have := ctx.deg12 v; omega
  have hv_notS : ∀ c : Fin 6, v ∉ ctx.S c := fun c hvS => by
    have hpos : 1 ≤ (ctx.inS v).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hvS⟩⟩
    have := ctx.inS_card v; omega
  have hw_le12 : ∀ c : Fin 6, ctx.w c ≤ 12 := fun c => by
    have := ctx.av_le_12_sub v c (hv_notS c); omega
  have hZ_eq12 : ∀ c ∈ Z, ctx.w c = 12 := fun c hc => by
    have h1 := ctx.av_ge_sub v c (hv_notS c)
    have h2 := (mem_filter.mp hc).2.2
    have h3 := hw_le12 c; omega
  have h12_ab : ∀ c : Fin 6, ctx.w c = 12 → ctx.a c = 0 ∧ ctx.b c = 4 := fun c hw => by
    have := ctx.hw_eq c; have := ctx.ha_le2 c; omega
  obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq hZ2
  obtain ⟨c₁, c₂, h12, hs2eq⟩ := card_eq_two.mp hs2c
  have hb1 := (h12_ab c₁ (hZ_eq12 c₁ (hs2sub (hs2eq ▸ mem_insert_self _ _)))).2
  have hb2 := (h12_ab c₂ (hZ_eq12 c₂ (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))))).2
  have hsum_b := ctx.hsum_b
  have hn3_8 : ctx.n3 = 8 := by
    have hle : ctx.b c₁ + ctx.b c₂ ≤ ∑ c : Fin 6, ctx.b c := by
      have := sum_le_sum_of_subset (f := ctx.b) (subset_univ s2)
      rw [hs2eq, sum_pair h12] at this; exact this
    have := ctx.hn3_rng; omega
  have hb_other : ∀ c : Fin 6, c ≠ c₁ → c ≠ c₂ → ctx.b c = 0 := fun c hne1 hne2 => by
    by_contra hpos
    have hle : ctx.b c₁ + ctx.b c₂ + ctx.b c ≤ ∑ x : Fin 6, ctx.b x := by
      have := sum_le_sum_of_subset (f := ctx.b) (subset_univ (insert c s2))
      have hcn : c ∉ s2 := by rw [hs2eq]; simp [hne1, hne2]
      rw [sum_insert hcn, hs2eq, sum_pair h12] at this; omega
    omega
  have hw0 : ctx.w 0 = 12 := by
    have h1 := hw_le12 0
    have h2 := ctx.hw_sort 0 c₁ (Fin.zero_le c₁)
    have h3 := hZ_eq12 c₁ (hs2sub (hs2eq ▸ mem_insert_self _ _))
    omega
  have hw1 : ctx.w 1 = 12 := by
    have h1 := hw_le12 1
    have hc12 : 1 ≤ c₁ ∨ 1 ≤ c₂ := by
      by_contra h; push Not at h
      have e1 : c₁ = 0 := Fin.ext (by have := h.1; change c₁.1 < 1 at this; omega)
      have e2 : c₂ = 0 := Fin.ext (by have := h.2; change c₂.1 < 1 at this; omega)
      exact h12 (e1.trans e2.symm)
    rcases hc12 with h | h
    · have := ctx.hw_sort 1 c₁ h; have := hZ_eq12 c₁ (hs2sub (hs2eq ▸ mem_insert_self _ _)); omega
    · have := ctx.hw_sort 1 c₂ h; have := hZ_eq12 c₂ (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))); omega
  have hab0 := h12_ab 0 hw0
  have hab1 := h12_ab 1 hw1
  have hb_ge2 : ∀ c : Fin 6, 2 ≤ c.1 → ctx.b c = 0 := fun c hc => by
    have hsum6 : ctx.b 0 + ctx.b 1 + ctx.b 2 + ctx.b 3 + ctx.b 4 + ctx.b 5 = ctx.n3 := by
      have h := ctx.hsum_b; rw [Fin.sum_univ_six] at h; exact h
    have hc25 : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
      fin_cases c
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hc25 with rfl | rfl | rfl | rfl <;> omega
  have ha_ge1 : ∀ c : Fin 6, 2 ≤ c.1 → 1 ≤ ctx.a c := fun c hc => by
    have := ctx.hw_eq c; have := ctx.hw_ge3 c; have := hb_ge2 c hc; omega
  have hsum_a_eq : ctx.a 2 + ctx.a 3 + ctx.a 4 + ctx.a 5 = 5 := by
    have h := ctx.hsum_a; rw [Fin.sum_univ_six] at h; omega
  have ha2 : ctx.a 2 = 2 := by
    have h2 := ctx.ha_le2 2; have h3 := ctx.ha_le2 3; have h4 := ctx.ha_le2 4; have h5 := ctx.ha_le2 5
    have g2 := ha_ge1 2 (by decide); have g3 := ha_ge1 3 (by decide)
    have g4 := ha_ge1 4 (by decide); have g5 := ha_ge1 5 (by decide)
    have s23 := ctx.hw_sort 2 3 (by decide); have s34 := ctx.hw_sort 3 4 (by decide); have s45 := ctx.hw_sort 4 5 (by decide)
    have e2 := ctx.hw_eq 2; have e3 := ctx.hw_eq 3; have e4 := ctx.hw_eq 4; have e5 := ctx.hw_eq 5
    have b2 := hb_ge2 2 (by decide); have b3 := hb_ge2 3 (by decide); have b4 := hb_ge2 4 (by decide); have b5 := hb_ge2 5 (by decide)
    omega
  have ha345 : ctx.a 3 = 1 ∧ ctx.a 4 = 1 ∧ ctx.a 5 = 1 := by
    have g3 := ha_ge1 3 (by decide); have g4 := ha_ge1 4 (by decide); have g5 := ha_ge1 5 (by decide)
    omega
  have hw2 : ctx.w 2 = 8 := by have := ctx.hw_eq 2; have := hb_ge2 2 (by decide); omega
  have hw3 : ctx.w 3 = 4 := by have := ctx.hw_eq 3; have := hb_ge2 3 (by decide); omega
  have hw4 : ctx.w 4 = 4 := by have := ctx.hw_eq 4; have := hb_ge2 4 (by decide); omega
  have hw5 : ctx.w 5 = 4 := by have := ctx.hw_eq 5; have := hb_ge2 5 (by decide); omega
  have hS0_eq : ctx.S 0 = univ.erase v := eq_of_subset_of_card_le
    (fun u hu => mem_erase.mpr ⟨fun h => hv_notS 0 (h ▸ hu), mem_univ u⟩)
    (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, ← ctx.hw_def 0, hw0])
  have hS1_eq : ctx.S 1 = univ.erase v := eq_of_subset_of_card_le
    (fun u hu => mem_erase.mpr ⟨fun h => hv_notS 1 (h ▸ hu), mem_univ u⟩)
    (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, ← ctx.hw_def 1, hw1])
  have hd3_eq2 : ∀ u : Fin 13, u ≠ v → ctx.d3 u = 2 := fun u huv => by
    have hu0 : u ∈ ctx.S 0 := hS0_eq ▸ mem_erase.mpr ⟨huv, mem_univ u⟩
    have hu1 : u ∈ ctx.S 1 := hS1_eq ▸ mem_erase.mpr ⟨huv, mem_univ u⟩
    rw [ctx.hS_def 0] at hu0; obtain ⟨A0, hA0, huA0⟩ := mem_biUnion.mp hu0
    rw [ctx.hS_def 1] at hu1; obtain ⟨A1, hA1, huA1⟩ := mem_biUnion.mp hu1
    have hA0_3 : A0.1.card = 3 := by
      have hL := (mem_L3_filter ctx.hL3_def A0).1; have h3 := (mem_L3_filter ctx.hL3_def A0).2; have h4 := ctx.hb4 A0.1 hL
      by_contra hne3; have : 1 ≤ ctx.a 0 := by rw [ctx.ha_def 0]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0).2, by omega⟩⟩
      omega
    have hA1_3 : A1.1.card = 3 := by
      have hL := (mem_L3_filter ctx.hL3_def A1).1; have h3 := (mem_L3_filter ctx.hL3_def A1).2; have h4 := ctx.hb4 A1.1 hL
      by_contra hne3; have : 1 ≤ ctx.a 1 := by rw [ctx.ha_def 1]; exact card_pos.mpr ⟨A1, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA1).2, by omega⟩⟩
      omega
    have hne01 : A0.1 ≠ A1.1 := fun h => by
      have hAeq : A0 = A1 := Subtype.ext h
      have h01 : (0 : Fin 6) = 1 := (mem_filter.mp hA0).2.symm.trans (hAeq ▸ (mem_filter.mp hA1).2)
      exact absurd h01 (by decide)
    have hge2 : 2 ≤ ctx.d3 u := by
      have hsub : ({A0.1, A1.1} : Finset Block13) ⊆ ctx.L.filter fun b => b.card = 3 ∧ u ∈ b := fun B hB => by
        rcases mem_insert.mp hB with rfl | hB'
        · exact mem_filter.mpr ⟨(mem_L3_filter ctx.hL3_def A0).1, hA0_3, huA0⟩
        · rw [mem_singleton.mp hB']; exact mem_filter.mpr ⟨(mem_L3_filter ctx.hL3_def A1).1, hA1_3, huA1⟩
      exact (by rw [card_pair hne01] : 2 = ({A0.1, A1.1} : Finset Block13).card).trans_le (card_le_card hsub)
    have hle2 : ctx.d3 u ≤ 2 := by
      have hsub : (ctx.L.filter fun b => b.card = 3 ∧ u ∈ b) ⊆ {A0.1, A1.1} := fun B hB => by
        obtain ⟨hBL, hB3, huB⟩ := mem_filter.mp hB
        let Bs : ↑ctx.L3 := ⟨B, ctx.hL3_def ▸ mem_filter.mpr ⟨hBL, by omega⟩⟩
        have hcB : ctx.c3 Bs = 0 ∨ ctx.c3 Bs = 1 := by
          by_contra hne
          have hge2' : 2 ≤ (ctx.c3 Bs).1 := by
            have h0 : ctx.c3 Bs ≠ 0 := fun h => hne (Or.inl h)
            have h1 : ctx.c3 Bs ≠ 1 := fun h => hne (Or.inr h)
            have : (ctx.c3 Bs).1 ≠ 0 := fun h => h0 (Fin.ext h)
            have : (ctx.c3 Bs).1 ≠ 1 := fun h => h1 (Fin.ext h)
            omega
          have hb0 := hb_ge2 (ctx.c3 Bs) hge2'
          have hpos : 1 ≤ ctx.b (ctx.c3 Bs) := by
            rw [ctx.hb_def]; exact card_pos.mpr ⟨Bs, mem_filter.mpr ⟨mem_attach _ _, rfl, hB3⟩⟩
          omega
        rcases hcB with hc0 | hc1
        · have heq : Bs = A0 := by
            by_contra hne; exact ctx.hc3 Bs A0 hne ⟨u, mem_inter.mpr ⟨huB, huA0⟩⟩ (hc0.trans (mem_filter.mp hA0).2.symm)
          exact mem_insert.mpr (Or.inl (congrArg Subtype.val heq))
        · have heq : Bs = A1 := by
            by_contra hne; exact ctx.hc3 Bs A1 hne ⟨u, mem_inter.mpr ⟨huB, huA1⟩⟩ (hc1.trans (mem_filter.mp hA1).2.symm)
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg Subtype.val heq)))
      exact (card_le_card hsub).trans (by rw [card_pair hne01])
    omega
  let U0 : Block13 := (univ.erase v).filter fun u => ctx.d4 u = 0
  have hU0_d2 : ∀ u ∈ U0, ctx.d2 u = 8 := fun u hu => by
    have huv := (mem_erase.mp (mem_filter.mp hu).1).1
    have hd4u := (mem_filter.mp hu).2
    have hd3u := hd3_eq2 u huv
    have := ctx.deg12 u; omega
  have hU0_le2 : U0.card ≤ 2 := by
    have hF2_card : (ctx.L3.attach.filter fun A => ctx.c3 A = 2 ∧ A.1.card = 4).card = 2 := by
      rw [← ctx.ha_def 2]; exact ha2
    have hF3_card : (ctx.L3.attach.filter fun A => ctx.c3 A = 3 ∧ A.1.card = 4).card = 1 := by
      rw [← ctx.ha_def 3]; exact ha345.1
    obtain ⟨F1, F2, hF12, hF2eq⟩ := card_eq_two.mp hF2_card
    obtain ⟨F3, hF3eq⟩ := card_eq_one.mp hF3_card
    have hF1m := hF2eq ▸ mem_insert_self F1 {F2}
    have hF2m := hF2eq ▸ mem_insert_of_mem (mem_singleton_self F2)
    have hF3m := hF3eq ▸ mem_singleton_self F3
    have hS2_eq : ctx.S 2 = F1.1 ∪ F2.1 := by
      rw [ctx.hS_def 2]
      have hfilt : (ctx.L3.attach.filter fun A => ctx.c3 A = 2) = {F1, F2} := by
        rw [← hF2eq]; ext A; simp only [mem_filter, mem_attach, true_and]
        refine ⟨fun hc => ⟨hc, ?_⟩, fun h => h.1⟩
        have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
        by_contra hne4
        have : 1 ≤ ctx.b 2 := by rw [ctx.hb_def 2]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc, by omega⟩⟩
        have := hb_ge2 2 (by decide); omega
      rw [hfilt, biUnion_insert, singleton_biUnion]
    have hS3_eq : ctx.S 3 = F3.1 := by
      rw [ctx.hS_def 3]
      have hfilt : (ctx.L3.attach.filter fun A => ctx.c3 A = 3) = {F3} := by
        rw [← hF3eq]; ext A; simp only [mem_filter, mem_attach, true_and]
        refine ⟨fun hc => ⟨hc, ?_⟩, fun h => h.1⟩
        have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
        by_contra hne4
        have : 1 ≤ ctx.b 3 := by rw [ctx.hb_def 3]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc, by omega⟩⟩
        have := hb_ge2 3 (by decide); omega
      rw [hfilt, singleton_biUnion]
    have hne31 : F3.1 ≠ F1.1 := fun h => by
      have heq : F3 = F1 := Subtype.ext h
      have : (3 : Fin 6) = 2 := (mem_filter.mp hF3m).2.1.symm.trans (heq ▸ (mem_filter.mp hF1m).2.1)
      exact absurd this (by decide)
    have hne32 : F3.1 ≠ F2.1 := fun h => by
      have heq : F3 = F2 := Subtype.ext h
      have : (3 : Fin 6) = 2 := (mem_filter.mp hF3m).2.1.symm.trans (heq ▸ (mem_filter.mp hF2m).2.1)
      exact absurd this (by decide)
    have hi1 : (F3.1 ∩ F1.1).card ≤ 1 := ctx.hlin _ (mem_L3_filter ctx.hL3_def F3).1 _ (mem_L3_filter ctx.hL3_def F1).1 hne31
    have hi2 : (F3.1 ∩ F2.1).card ≤ 1 := ctx.hlin _ (mem_L3_filter ctx.hL3_def F3).1 _ (mem_L3_filter ctx.hL3_def F2).1 hne32
    have hi23 : (ctx.S 2 ∩ ctx.S 3).card ≤ 2 := by
      rw [hS2_eq, hS3_eq, inter_comm, inter_union_distrib_left]
      exact (card_union_le _ _).trans (by omega)
    have hu23 : 10 ≤ (ctx.S 2 ∪ ctx.S 3).card := by
      have h := card_union_add_card_inter (ctx.S 2) (ctx.S 3)
      rw [← ctx.hw_def 2, ← ctx.hw_def 3] at h; omega
    have hdisjU : Disjoint (insert v U0) (ctx.S 2 ∪ ctx.S 3) := disjoint_left.mpr fun u hu hS => by
      rcases mem_insert.mp hu with rfl | huU
      · rcases mem_union.mp hS with h | h; exact hv_notS 2 h; exact hv_notS 3 h
      · have hd4u := (mem_filter.mp huU).2
        have hpos : 1 ≤ ctx.d4 u := by
          rcases mem_union.mp hS with h2 | h3
          · rw [hS2_eq] at h2; rcases mem_union.mp h2 with h | h
            · exact card_pos.mpr ⟨F1.1, mem_filter.mpr ⟨(mem_L3_filter ctx.hL3_def F1).1, (mem_filter.mp hF1m).2.2, h⟩⟩
            · exact card_pos.mpr ⟨F2.1, mem_filter.mpr ⟨(mem_L3_filter ctx.hL3_def F2).1, (mem_filter.mp hF2m).2.2, h⟩⟩
          · rw [hS3_eq] at h3
            exact card_pos.mpr ⟨F3.1, mem_filter.mpr ⟨(mem_L3_filter ctx.hL3_def F3).1, (mem_filter.mp hF3m).2.2, h3⟩⟩
        omega
    have hvnotU : v ∉ U0 := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hcard_tot := card_le_card (subset_univ (insert v U0 ∪ (ctx.S 2 ∪ ctx.S 3)))
    rw [card_union_of_disjoint hdisjU, card_insert_of_notMem hvnotU, card_univ, Fintype.card_fin] at hcard_tot
    omega
  have hF0_card : (ctx.L3.attach.filter fun A => ctx.c3 A = 0).card = 4 := by
    rw [← ctx.m_eq_filter_card 0]; dsimp only [m]; omega
  obtain ⟨F0a, hF0a_sub, hF0a_card⟩ := exists_subset_card_eq (by omega : 2 ≤ (ctx.L3.attach.filter fun A => ctx.c3 A = 0).card)
  let c3_7 : ↑ctx.L3 → Fin 7 := fun A => if A ∈ F0a then 6 else (ctx.c3 A).castSucc
  have hc3_7 : ∀ A B : ↑ctx.L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3_7 A ≠ c3_7 B := by
    intro A B hne hinter heq
    dsimp only [c3_7] at heq
    split_ifs at heq with hA hB hB
    · have cA := (mem_filter.mp (hF0a_sub hA)).2
      have cB := (mem_filter.mp (hF0a_sub hB)).2
      exact ctx.hc3 A B hne hinter (cA.trans cB.symm)
    · have : ((ctx.c3 B).castSucc).1 < 6 := (ctx.c3 B).2
      have : (6 : Fin 7).1 = 6 := rfl; rw [heq] at this; omega
    · have : ((ctx.c3 A).castSucc).1 < 6 := (ctx.c3 A).2
      have : (6 : Fin 7).1 = 6 := rfl; rw [← heq] at this; omega
    · exact ctx.hc3 A B hne hinter (Fin.castSucc_injective 6 heq)
  let S7 : Fin 7 → Block13 := fun c => (ctx.L3.attach.filter fun A => c3_7 A = c).biUnion fun A => A.1
  have hS7_cast : ∀ c : Fin 6, c ≠ 0 → S7 c.castSucc = ctx.S c := fun c hc0 => by
    rw [ctx.hS_def c]; dsimp only [S7]; congr 1; ext A; simp only [mem_filter, mem_attach, true_and, c3_7]
    split_ifs with hA
    · constructor
      · intro h; have : (c.castSucc).1 < 6 := c.2; have : (6 : Fin 7).1 = 6 := rfl; rw [h] at this; omega
      · intro h; exact absurd ((mem_filter.mp (hF0a_sub hA)).2.symm.trans h) hc0.symm
    · exact ⟨fun h => Fin.castSucc_injective 6 h, fun h => by rw [h]⟩
  have hS7_0_le6 : (S7 0).card ≤ 6 := by
    have hfilt : (ctx.L3.attach.filter fun A => c3_7 A = 0) = (ctx.L3.attach.filter fun A => ctx.c3 A = 0) \ F0a := by
      ext A; simp only [mem_filter, mem_attach, true_and, mem_sdiff, c3_7]
      split_ifs with hA
      · constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd hA h.2
      · exact ⟨fun h => ⟨Fin.castSucc_injective 6 h, hA⟩, fun h => by rw [h.1]; rfl⟩
    have hc : (ctx.L3.attach.filter fun A => c3_7 A = 0).card = 2 := by
      rw [hfilt, card_sdiff_of_subset hF0a_sub, hF0_card, hF0a_card]
    calc (S7 0).card ≤ ∑ A ∈ ctx.L3.attach.filter (fun A => c3_7 A = 0), A.1.card := card_biUnion_le
      _ ≤ ∑ _A ∈ ctx.L3.attach.filter (fun A => c3_7 A = 0), 3 := sum_le_sum fun A hA => by
          have hc0 : ctx.c3 A = 0 := by
            have hm := hfilt ▸ hA; exact (mem_filter.mp (mem_sdiff.mp hm).1).2
          have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
          by_contra hgt; have : 1 ≤ ctx.a 0 := by rw [ctx.ha_def 0]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc0, by omega⟩⟩
          omega
      _ = 6 := by rw [sum_const, smul_eq_mul, hc]
  have hS7_6_le6 : (S7 6).card ≤ 6 := by
    have hfilt : (ctx.L3.attach.filter fun A => c3_7 A = 6) = F0a := by
      ext A; simp only [mem_filter, mem_attach, true_and, c3_7]
      split_ifs with hA
      · exact ⟨fun _ => hA, fun _ => rfl⟩
      · constructor
        · intro h; have : ((ctx.c3 A).castSucc).1 < 6 := (ctx.c3 A).2; have : (6 : Fin 7).1 = 6 := rfl; rw [← h] at this; omega
        · intro h; exact absurd h hA
    calc (S7 6).card ≤ ∑ A ∈ ctx.L3.attach.filter (fun A => c3_7 A = 6), A.1.card := card_biUnion_le
      _ ≤ ∑ _A ∈ ctx.L3.attach.filter (fun A => c3_7 A = 6), 3 := sum_le_sum fun A hA => by
          have hc0 : ctx.c3 A = 0 := (mem_filter.mp (hF0a_sub (hfilt ▸ hA))).2
          have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
          by_contra hgt; have : 1 ≤ ctx.a 0 := by rw [ctx.ha_def 0]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hc0, by omega⟩⟩
          omega
      _ = 6 := by rw [sum_const, smul_eq_mul, hfilt, hF0a_card]
  have hv_notS7 : ∀ c : Fin 7, v ∉ S7 c := fun c hvS => by
    dsimp only [S7] at hvS; obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hvS
    exact hv_notS (ctx.c3 A) (by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩)
  have hU0_notS345 : ∀ u ∈ U0, ∀ c : Fin 6, 3 ≤ c.1 → u ∉ ctx.S c := fun u hu c hc huS => by
    have hd4u := (mem_filter.mp hu).2
    rw [ctx.hS_def c] at huS; obtain ⟨A, hA, huA⟩ := mem_biUnion.mp huS
    have hL := (mem_L3_filter ctx.hL3_def A).1; have h3 := (mem_L3_filter ctx.hL3_def A).2; have h4 := ctx.hb4 A.1 hL
    have hA4 : A.1.card = 4 := by
      by_contra hne4
      have : 1 ≤ ctx.b c := by rw [ctx.hb_def c]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2, by omega⟩⟩
      have := hb_ge2 c (by omega); omega
    have : 1 ≤ ctx.d4 u := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hL, hA4, huA⟩⟩
    omega
  have hav7_ge : ∀ (x : Fin 13) (c : Fin 7), x ∉ S7 c →
      ctx.d2 x ≤ ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 c)).card + (S7 c).card := fun x c hxS => by
    have hN2 := card_N2_eq_d2 ctx.L ctx.hlin x
    have hav := card_N2_sdiff_eq_avail ctx.L ctx.hlin x (S7 c) hxS
    have hsp := card_sdiff_add_card_inter ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).biUnion fun e => e.erase x) (S7 c)
    have hle : (((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).biUnion fun e => e.erase x) ∩ S7 c).card ≤ (S7 c).card :=
      card_le_card inter_subset_right
    dsimp only [d2] at *; rw [hav] at hsp; omega
  let A_all : Fin 7 → Block13 := fun c =>
    if c = 1 then ∅ else if c = 3 ∨ c = 4 ∨ c = 5 then insert v U0 else {v}
  let need7 : Fin 13 → ℕ := fun x => if x = v then 6 else if x ∈ U0 then 3 else 0
  have hneed_le : ∀ x : Fin 13, need7 x ≤ (univ.filter fun c : Fin 7 => x ∈ A_all c).card := fun x => by
    dsimp only [need7]
    split_ifs with hxv hxU
    · subst hxv
      have heq : (univ.filter fun c : Fin 7 => x ∈ A_all c) = univ.erase 1 := by
        ext c; simp only [mem_filter, mem_univ, true_and, mem_erase, A_all]
        fin_cases c <;> simp
      rw [heq, card_erase_of_mem (mem_univ 1), card_univ, Fintype.card_fin]
    · have hsub : ({3, 4, 5} : Finset (Fin 7)) ⊆ univ.filter fun c : Fin 7 => x ∈ A_all c := fun c hc => by
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by simp [A_all, hxU]⟩
      exact (by decide : 3 = ({3, 4, 5} : Finset (Fin 7)).card).trans_le (card_le_card hsub)
    · omega
  have hno_core : ∀ R : Finset (Fin 7), R.Nonempty →
      ∃ c ∈ R, ∀ b : ℕ, 1 ≤ b → b ≤ (A_all c).card →
        ((A_all c).filter fun x =>
          ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 c)).card + 1 <
          (R.filter fun c' => x ∈ A_all c').card + b).card < b := by
    intro R hRne
    by_cases h1 : (1 : Fin 7) ∈ R
    · refine ⟨1, h1, fun b hb1 hble => ?_⟩; simp [A_all] at hble; omega
    · by_cases h345 : ∃ c ∈ R, c = 3 ∨ c = 4 ∨ c = 5
      · obtain ⟨c, hcR, hc345⟩ := h345
        refine ⟨c, hcR, fun b hb1 hble => ?_⟩
        have hAc : A_all c = insert v U0 := by rcases hc345 with rfl | rfl | rfl <;> simp [A_all]
        have hS7c : (S7 c).card = 4 := by
          rcases hc345 with rfl | rfl | rfl
          · change (S7 (3 : Fin 6).castSucc).card = 4; rw [hS7_cast 3 (by decide), ← ctx.hw_def 3]; exact hw3
          · change (S7 (4 : Fin 6).castSucc).card = 4; rw [hS7_cast 4 (by decide), ← ctx.hw_def 4]; exact hw4
          · change (S7 (5 : Fin 6).castSucc).card = 4; rw [hS7_cast 5 (by decide), ← ctx.hw_def 5]; exact hw5
        have hAc_le3 : (A_all c).card ≤ 3 := by
          rw [hAc]; exact (card_insert_le _ _).trans (by omega)
        have hv_ok : ¬ (((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S7 c)).card + 1 <
            (R.filter fun c' => v ∈ A_all c').card + b) := by
          have hav := hav7_ge v c (hv_notS7 c)
          have hdeg : (R.filter fun c' => v ∈ A_all c').card ≤ 6 := by
            have hsub : R.filter (fun c' => v ∈ A_all c') ⊆ univ.erase 1 := fun c' hc' =>
              mem_erase.mpr ⟨fun h => h1 (h ▸ (mem_filter.mp hc').1), mem_univ c'⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ 1), card_univ, Fintype.card_fin])
          omega
        have hu_deg : ∀ u ∈ U0, (R.filter fun c' => u ∈ A_all c').card ≤ 3 := fun u hu => by
          have hsub : R.filter (fun c' => u ∈ A_all c') ⊆ {3, 4, 5} := fun c' hc' => by
            have huA := (mem_filter.mp hc').2
            have huv : u ≠ v := (mem_erase.mp (mem_filter.mp hu).1).1
            dsimp only [A_all] at huA; fin_cases c' <;> simp [huv] at huA ⊢
          exact (card_le_card hsub).trans (by decide)
        have hu_av : ∀ u ∈ U0, 4 ≤ ((ctx.L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e (S7 c)).card := fun u hu => by
          have hu_notS : u ∉ S7 c := by
            rcases hc345 with rfl | rfl | rfl
            · change u ∉ S7 (3 : Fin 6).castSucc; rw [hS7_cast 3 (by decide)]; exact hU0_notS345 u hu 3 (by decide)
            · change u ∉ S7 (4 : Fin 6).castSucc; rw [hS7_cast 4 (by decide)]; exact hU0_notS345 u hu 4 (by decide)
            · change u ∉ S7 (5 : Fin 6).castSucc; rw [hS7_cast 5 (by decide)]; exact hU0_notS345 u hu 5 (by decide)
          have hav := hav7_ge u c hu_notS; have hd2u := hU0_d2 u hu; omega
        by_cases hb3 : b = 3
        · have hsub : ((A_all c).filter fun x =>
              ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 c)).card + 1 <
              (R.filter fun c' => x ∈ A_all c').card + b) ⊆ U0 := fun x hx => by
            obtain ⟨hxA, hlt⟩ := mem_filter.mp hx
            rw [hAc] at hxA; rcases mem_insert.mp hxA with rfl | hxU
            · exact absurd hlt hv_ok
            · exact hxU
          exact (card_le_card hsub).trans_lt (by omega)
        · have hemp : ((A_all c).filter fun x =>
              ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 c)).card + 1 <
              (R.filter fun c' => x ∈ A_all c').card + b) = ∅ := by
            rw [filter_eq_empty_iff]; intro x hxA hlt
            rw [hAc] at hxA; rcases mem_insert.mp hxA with rfl | hxU
            · exact hv_ok hlt
            · have := hu_av x hxU; have := hu_deg x hxU; omega
          rw [hemp, card_empty]; omega
      · push Not at h345
        have hRsub : R ⊆ {0, 2, 6} := fun c hc => by
          have hne := h345 c hc
          fin_cases c
          · simp
          · exact absurd hc h1
          · simp
          · exact absurd rfl hne.1
          · exact absurd rfl hne.2.1
          · exact absurd rfl hne.2.2
          · simp
        have hdegv : (R.filter fun c' => v ∈ A_all c').card ≤ 3 :=
          (card_le_card ((filter_subset _ _).trans hRsub)).trans (by decide)
        by_cases h06 : (0 : Fin 7) ∈ R ∨ (6 : Fin 7) ∈ R
        · rcases h06 with h0 | h6
          · refine ⟨0, h0, fun b hb1 hble => ?_⟩
            have hA0 : A_all 0 = {v} := by simp [A_all]
            rw [hA0] at hble ⊢; simp only [card_singleton] at hble
            have hav := hav7_ge v 0 (hv_notS7 0)
            have hemp : ({v} : Block13).filter (fun x =>
                ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 0)).card + 1 <
                (R.filter fun c' => x ∈ A_all c').card + b) = ∅ := by
              rw [filter_eq_empty_iff]; intro x hx; rw [mem_singleton.mp hx]; omega
            rw [hemp, card_empty]; omega
          · refine ⟨6, h6, fun b hb1 hble => ?_⟩
            have hA6 : A_all 6 = {v} := by simp [A_all]
            rw [hA6] at hble ⊢; simp only [card_singleton] at hble
            have hav := hav7_ge v 6 (hv_notS7 6)
            have hemp : ({v} : Block13).filter (fun x =>
                ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 6)).card + 1 <
                (R.filter fun c' => x ∈ A_all c').card + b) = ∅ := by
              rw [filter_eq_empty_iff]; intro x hx; rw [mem_singleton.mp hx]; omega
            rw [hemp, card_empty]; omega
        · push Not at h06
          have h2R : (2 : Fin 7) ∈ R := by
            obtain ⟨c, hc⟩ := hRne
            have hc3 := hRsub hc; simp only [mem_insert, mem_singleton] at hc3
            rcases hc3 with rfl | rfl | rfl; exact absurd hc h06.1; exact hc; exact absurd hc h06.2
          have hR_eq2 : R = {2} := eq_singleton_iff_unique_mem.mpr ⟨h2R, fun c hc => by
            have hc3 := hRsub hc; simp only [mem_insert, mem_singleton] at hc3
            rcases hc3 with rfl | rfl | rfl; exact absurd hc h06.1; rfl; exact absurd hc h06.2⟩
          refine ⟨2, h2R, fun b hb1 hble => ?_⟩
          have hA2 : A_all 2 = {v} := by simp [A_all]
          rw [hA2] at hble ⊢; simp only [card_singleton] at hble
          have hS72 : (S7 2).card = 8 := by
            change (S7 (2 : Fin 6).castSucc).card = 8; rw [hS7_cast 2 (by decide), ← ctx.hw_def 2]; exact hw2
          have hav := hav7_ge v 2 (hv_notS7 2)
          have hdeg1 : (R.filter fun c' => v ∈ A_all c').card ≤ 1 := by
            rw [hR_eq2]; exact (card_le_card (filter_subset _ _)).trans (by simp)
          have hemp : ({v} : Block13).filter (fun x =>
              ((ctx.L.filter fun e => e.card = 2 ∧ x ∈ e).filter fun e => Disjoint e (S7 2)).card + 1 <
              (R.filter fun c' => x ∈ A_all c').card + b) = ∅ := by
            rw [filter_eq_empty_iff]; intro x hx; rw [mem_singleton.mp hx]; omega
          rw [hemp, card_empty]; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_empty_core ctx.L ctx.hlin S7 A_all need7 hneed_le hno_core
  refine extremal_close_of_forest_precover ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 hMcore (k := 7) (by omega)
    (fun A => c3_7 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩)
    (fun A B hne hi => hc3_7 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩ ⟨B.1, by rw [ctx.hL3_def]; exact B.2⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi)
    N0 hN0_sub hN0_match
    (fun A e he => by
      have hdisj := hN0_disjS (c3_7 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩) e he
      refine hdisj.symm.mono_left fun u hu => ?_
      exact mem_biUnion.mpr ⟨⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu⟩)
    hN0_pdisj (insert v U0) {v} (fun x hx => by rw [mem_singleton.mp hx]; exact mem_insert_self _ _)
    ∅ (empty_subset _)
    (fun x hx => by
      have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 ∧ x ∈ e) (univ.biUnion N0)
      have hcv := hN0_cov x
      rcases mem_insert.mp hx with rfl | hxU
      · simp only [need7, if_pos rfl] at hcv; dsimp only [d2] at hd12; omega
      · have hxv : x ≠ v := (mem_erase.mp (mem_filter.mp hxU).1).1
        simp only [need7, if_neg hxv, if_pos hxU] at hcv
        have := hU0_d2 x hxU; dsimp only [d2] at this; omega)
    (fun x hx hxv => by
      have hxU : x ∈ U0 := by
        rcases mem_insert.mp hx with rfl | hxU; exact absurd (mem_singleton_self x) hxv; exact hxU
      have hne : x ≠ v := (mem_erase.mp (mem_filter.mp hxU).1).1
      have hsp := card_sdiff_add_card_inter (ctx.L.filter fun e => e.card = 2 ∧ x ∈ e) (univ.biUnion N0)
      have hcv := hN0_cov x
      simp only [need7, if_neg hne, if_pos hxU] at hcv
      have := hU0_d2 x hxU; dsimp only [d2] at this; omega)
    (fun u hu => by
      have huv : u ≠ v := fun h => hu (h ▸ mem_insert_self _ _)
      have hd4u : 1 ≤ ctx.d4 u := by
        by_contra h0; exact hu (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨huv, mem_univ u⟩, by omega⟩))
      have hd3u := hd3_eq2 u huv; have := ctx.deg12 u; dsimp only [d2] at *; omega)
    (fun u hu w hw _ => by
      have huv : u ≠ v := fun h => hu (h ▸ mem_insert_self _ _)
      have hwv : w ≠ v := fun h => hw (h ▸ mem_insert_self _ _)
      have hd4u : 1 ≤ ctx.d4 u := by
        by_contra h0; exact hu (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨huv, mem_univ u⟩, by omega⟩))
      have hd4w : 1 ≤ ctx.d4 w := by
        by_contra h0; exact hw (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hwv, mem_univ w⟩, by omega⟩))
      have := hd3_eq2 u huv; have := hd3_eq2 w hwv; dsimp only [d4, d3] at *; omega)
    (fun _ _ w₁ h1 w₂ h2 _ _ => (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)
    (forest_of_card_le2 ctx.L ∅ {v} (by simp))

/-- If `tot_share = 0` on `P`, then `v ∉ S c ∧ av v c = 0` forces every `u ∈ P \ {v}` into `S c`. -/
lemma mem_S_of_av_zero_tot_share0 {v u : Fin 13} {c : Fin 6}
    (hedge : ({v, u} : Block13) ∈ ctx.L2) (hvS : v ∉ ctx.S c) (hav0 : ctx.av v c = 0) :
    u ∈ ctx.S c := by
  by_contra huS
  have heL := (mem_filter.mp hedge).1
  have he2 := (mem_filter.mp hedge).2
  have hdisj : Disjoint ({v, u} : Block13) (ctx.S c) := disjoint_left.mpr fun x hx hS => by
    rcases mem_insert.mp hx with rfl | hx'; exact hvS hS; rw [mem_singleton.mp hx'] at hS; exact huS hS
  have hpos : 1 ≤ ctx.av v c := card_pos.mpr ⟨{v, u}, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, mem_insert_self _ _⟩, hdisj⟩⟩
  omega

/-- Existence of `cstar ∉ inS v₀ ∪ inS v₁` for `3B` (`|P| = 3`, `tot_share = 0`). -/
lemma exists_cstar_3B {v₀ v₁ v₂ : Fin 13} (hP0 : v₀ ∈ ctx.P) (hP1 : v₁ ∈ ctx.P) (hP2 : v₂ ∈ ctx.P)
    (_h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (_h12 : v₁ ≠ v₂)
    (hd01 : ctx.d2 v₁ ≤ ctx.d2 v₀) (hd12 : ctx.d2 v₂ ≤ ctx.d2 v₁)
    (hcan : ∀ v ∈ ctx.P, ctx.d2 v - 7 ≤ (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).card)
    (hsh0 : ∀ x ∈ ctx.P, ∀ y ∈ ctx.P, x ≠ y → ({x, y} : Block13) ∈ ctx.L2) :
    ∃ cstar : Fin 6, v₀ ∉ ctx.S cstar ∧ v₁ ∉ ctx.S cstar ∧
      (∀ c : Fin 6, v₀ ∉ ctx.S c → v₁ ∉ ctx.S c → ctx.w c ≤ ctx.w cstar) ∧
      ctx.d2 v₀ - 8 ≤ (univ.filter fun c : Fin 6 => c ≠ cstar ∧ 1 ≤ ctx.av v₀ c).card ∧
      ctx.d2 v₁ - 8 ≤ (univ.filter fun c : Fin 6 => c ≠ cstar ∧ 1 ≤ ctx.av v₁ c).card ∧
      ctx.d2 v₂ - 7 ≤ (univ.filter fun c : Fin 6 => c ≠ cstar ∧ 1 ≤ ctx.av v₂ c).card := by
  have hi0 : (ctx.inS v₀).card ≤ 2 := by have := ctx.inS_card v₀; have := ctx.deg12 v₀; have := ctx.d2_ge8_of_mem_P hP0; omega
  have hi1 : (ctx.inS v₁).card ≤ 2 := by have := ctx.inS_card v₁; have := ctx.deg12 v₁; have := ctx.d2_ge8_of_mem_P hP1; omega
  have hlt : (ctx.inS v₀ ∪ ctx.inS v₁).card < 6 := (card_union_le _ _).trans_lt (by omega)
  have hne : (univ \ (ctx.inS v₀ ∪ ctx.inS v₁)).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  let cstar : Fin 6 := (univ \ (ctx.inS v₀ ∪ ctx.inS v₁)).min' hne
  have hcstar : cstar ∈ univ \ (ctx.inS v₀ ∪ ctx.inS v₁) := min'_mem _ hne
  have hcstar_maxw : ∀ c : Fin 6, v₀ ∉ ctx.S c → v₁ ∉ ctx.S c → ctx.w c ≤ ctx.w cstar := fun c h0 h1 =>
    ctx.hw_sort cstar c (min'_le _ c (mem_sdiff.mpr ⟨mem_univ c, fun hm => by
      rcases mem_union.mp hm with h | h; exact h0 (mem_filter.mp h).2; exact h1 (mem_filter.mp h).2⟩))
  have hnot01 : cstar ∉ ctx.inS v₀ ∪ ctx.inS v₁ := (mem_sdiff.mp hcstar).2
  have hn0 : v₀ ∉ ctx.S cstar := fun h => hnot01 (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hn1 : v₁ ∉ ctx.S cstar := fun h => hnot01 (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hdrop : ∀ v : Fin 13, (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).card - 1 ≤
      (univ.filter fun c : Fin 6 => c ≠ cstar ∧ 1 ≤ ctx.av v c).card := fun v => by
    have heq : (univ.filter fun c : Fin 6 => c ≠ cstar ∧ 1 ≤ ctx.av v c) =
        (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).erase cstar := by
      ext c; simp
    rw [heq]; have := card_le_card_erase_add_one (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c) cstar; omega
  have h2le9 : ctx.d2 v₂ ≤ 9 := by
    by_contra h10; exact h02 (ctx.Q10_unique (by omega) (by omega))
  have h2ge8 := ctx.d2_ge8_of_mem_P hP2
  have h2ok : ctx.d2 v₂ - 7 ≤ (univ.filter fun c : Fin 6 => c ≠ cstar ∧ 1 ≤ ctx.av v₂ c).card := by
    by_cases hd8 : ctx.d2 v₂ = 8
    · have := (ctx.can_use_d2_le10 hP2 (by omega)).2 hd8
      have := hdrop v₂; omega
    · have hd9 : ctx.d2 v₂ = 9 := by omega
      have hhi0 : (ctx.inS v₀).card ≤ 1 := by have := ctx.inS_card v₀; have := ctx.deg12 v₀; omega
      let Z2 := univ.filter fun c : Fin 6 => v₂ ∉ ctx.S c ∧ ctx.av v₂ c = 0
      have hZ2_sub : Z2 ⊆ ctx.inS v₀ := fun c hc => mem_filter.mpr ⟨mem_univ c,
        ctx.mem_S_of_av_zero_tot_share0 (hsh0 v₂ hP2 v₀ hP0 h02.symm) (mem_filter.mp hc).2.1 (mem_filter.mp hc).2.2⟩
      have hZ2_le1 : Z2.card ≤ 1 := (card_le_card hZ2_sub).trans hhi0
      have hU2 : 4 ≤ (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v₂ c).card := by
        let U2 := univ.filter fun c : Fin 6 => 1 ≤ ctx.av v₂ c
        have hu : ctx.inS v₂ ∪ (U2 ∪ Z2) = univ := by
          ext c; simp only [inS, U2, Z2, mem_union, mem_filter, mem_univ, true_and]
          by_cases hS : v₂ ∈ ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inl hS⟩
          by_cases ha : 1 ≤ ctx.av v₂ c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ha)⟩
          exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hS, by omega⟩)⟩
        have hd1' : Disjoint (ctx.inS v₂) (U2 ∪ Z2) := disjoint_left.mpr fun c h1 h2 => by
          have hvS := (mem_filter.mp h1).2
          rcases mem_union.mp h2 with hU | hZ
          · have := ctx.av_zero_of_mem_S hvS; have := (mem_filter.mp hU).2; omega
          · exact (mem_filter.mp hZ).2.1 hvS
        have hd2' : Disjoint U2 Z2 := disjoint_left.mpr fun c hU hZ => by
          have := (mem_filter.mp hU).2; have := (mem_filter.mp hZ).2.2; omega
        have hc := congrArg Finset.card hu
        rw [card_union_of_disjoint hd1', card_union_of_disjoint hd2', card_univ, Fintype.card_fin] at hc
        have hi2 : (ctx.inS v₂).card = 1 := by have := ctx.inS_card v₂; have := ctx.deg12 v₂; omega
        change 4 ≤ U2.card; omega
      have := hdrop v₂; omega
  exact ⟨cstar, hn0, hn1, hcstar_maxw, by have := hcan v₀ hP0; have := hdrop v₀; omega,
    by have := hcan v₁ hP1; have := hdrop v₁; omega, h2ok⟩

/-- Key per-vertex `U_hi` lower bounds: for `v ∈ P`, `|{c : Fin 6 | t ≤ av v c}|` satisfies
    exact staircase lower bounds for every `d2 v ∈ {8, 9, 10, 12}`. -/
lemma card_Uhi_ge {v : Fin 13} (_hvP : v ∈ ctx.P) :
    (ctx.d2 v = 8 → 1 ≤ (univ.filter fun c : Fin 6 => 2 ≤ ctx.av v c).card) ∧
    (ctx.d2 v = 9 → 2 ≤ (univ.filter fun c : Fin 6 => 2 ≤ ctx.av v c).card ∧
      1 ≤ (univ.filter fun c : Fin 6 => 3 ≤ ctx.av v c).card) ∧
    (ctx.d2 v = 10 → 2 ≤ (univ.filter fun c : Fin 6 => 3 ≤ ctx.av v c).card) ∧
    (ctx.d2 v = 12 → 4 ≤ (univ.filter fun c : Fin 6 => 2 ≤ ctx.av v c).card ∧
      3 ≤ (univ.filter fun c : Fin 6 => 4 ≤ ctx.av v c).card ∧
      2 ≤ (univ.filter fun c : Fin 6 => 5 ≤ ctx.av v c).card) := by
  let Uhi (t : ℕ) := (univ.filter fun c : Fin 6 => t ≤ ctx.av v c).card
  have hpart : ∀ T : ℕ, (ctx.inS v).card + Uhi (T + 1) +
      (univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ T).card = 6 := fun T => by
    let Uh := univ.filter fun c : Fin 6 => T + 1 ≤ ctx.av v c
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ T
    have hu : ctx.inS v ∪ (Uh ∪ Sl) = univ := by
      ext c; simp only [inS, Uh, Sl, mem_union, mem_filter, mem_univ, true_and]
      by_cases hS : v ∈ ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inl hS⟩
      by_cases ha : T + 1 ≤ ctx.av v c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ha)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hS, by omega⟩)⟩
    have hd1 : Disjoint (ctx.inS v) (Uh ∪ Sl) := disjoint_left.mpr fun c h1 h2 => by
      have hvS := (mem_filter.mp h1).2
      rcases mem_union.mp h2 with hU | hS'
      · have := ctx.av_zero_of_mem_S hvS; have := (mem_filter.mp hU).2; omega
      · exact (mem_filter.mp hS').2.1 hvS
    have hd2 : Disjoint Uh Sl := disjoint_left.mpr fun c hU hS' => by
      have := (mem_filter.mp hU).2; have := (mem_filter.mp hS').2.2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_univ, Fintype.card_fin] at hc
    change (ctx.inS v).card + Uh.card + Sl.card = 6; omega
  have hd12 := ctx.deg12 v; have hinSc := ctx.inS_card v
  have hsw := ctx.sum_w_eq; have hsm := ctx.sum_m_eq; have hn3r := ctx.hn3_rng
  have hle1_m2 : ∀ T : ℕ, 2 * T + 5 ≤ ctx.d2 v →
      ((univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ T).filter fun c => ctx.m c ≤ 2).card ≤ 1 := by
    intro T hT; by_contra h2
    obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ ((univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ T).filter fun c => ctx.m c ≤ 2).card)
    obtain ⟨c₁, c₂, h12, hs2eq⟩ := card_eq_two.mp hs2c
    have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
    have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have h1a := (mem_filter.mp h1.1).2; have h2a := (mem_filter.mp h2'.1).2
    have hpair := ctx.av_add_av_ge v h12 h1a.1 h2a.1
    have hmul : ctx.m c₁ * ctx.m c₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
    omega
  refine ⟨?_, fun hd9 => ⟨?_, ?_⟩, ?_, fun hd12eq => ⟨?_, ?_, ?_⟩⟩
  ·
    intro hd8
    have hpt := hpart 1
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 1
    change (ctx.inS v).card + Uhi 2 + Sl.card = 6 at hpt
    have hSl3 : Sl.card ≤ 3 := by
      by_contra h4
      have hSl4 : Sl.card = 4 := by
        have : (ctx.inS v).card = 2 := by omega
        omega
      have hSl_w7 : ∀ c ∈ Sl, 7 ≤ ctx.w c := fun c hc => by
        have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have h2 := (mem_filter.mp hc).2.2; omega
      have hSl_m2 : ∀ c ∈ Sl, 2 ≤ ctx.m c := fun c hc => by
        have := hSl_w7 c hc; have := ctx.hw_eq c; dsimp only [m]; omega
      have hinS_m2 : ∀ c0 ∈ ctx.inS v, 2 ≤ ctx.m c0 := fun c0 hc0 => by
        by_contra hlt; have hm0 : ctx.m c0 = 1 := by have := ctx.m_ge1 c0; omega
        have hb0 : 1 ≤ ctx.b c0 := ctx.b_pos_of_d4_zero (by omega) (mem_filter.mp hc0).2
        have hw0 : ctx.w c0 = 3 := by have := ctx.hw_eq c0; dsimp only [m] at hm0; omega
        obtain ⟨c, hcSl⟩ := card_pos.mp (by omega : 0 < Sl.card)
        have hwc := hSl_w7 c hcSl; have hmc := hSl_m2 c hcSl; have hweq := ctx.hw_eq c
        have hbon := ctx.av_ge_bonus_single v c c0 (mem_filter.mp hcSl).2.1 (mem_filter.mp hc0).2 hm0
        have havc := (mem_filter.mp hcSl).2.2
        by_cases hm3 : 3 ≤ ctx.m c ∧ 8 ≤ ctx.w c
        · exact (mem_filter.mp hcSl).2.1 (ctx.S_cL_subset_S_cH hw0 hm3.1 hm3.2 (mem_filter.mp hc0).2)
        · dsimp only [m] at hmc hm3; split_ifs at hbon <;> omega
      have hm2_le1 := hle1_m2 1 (by omega)
      let Sl2 := Sl.filter fun c => ctx.m c ≤ 2
      let Sl3 := Sl.filter fun c => 3 ≤ ctx.m c
      have hSl_sp : Sl = Sl2 ∪ Sl3 := by
        ext c; simp only [Sl2, Sl3, mem_union, mem_filter]
        exact ⟨fun hc => by by_cases h : ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
          fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
      have hSl_dj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hSlc := congrArg Finset.card hSl_sp; rw [card_union_of_disjoint hSl_dj] at hSlc
      have hSl3_ge3 : 3 ≤ Sl3.card := by change Sl2.card ≤ 1 at hm2_le1; omega
      have hsum_Sl : 11 ≤ ∑ c ∈ Sl, ctx.m c := by
        rw [hSl_sp, sum_union hSl_dj]
        have s2 : 2 * Sl2.card ≤ ∑ c ∈ Sl2, ctx.m c := by
          calc 2 * Sl2.card = ∑ _c ∈ Sl2, 2 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl2, ctx.m c := sum_le_sum fun c hc => hSl_m2 c (mem_filter.mp hc).1
        have s3 : 3 * Sl3.card ≤ ∑ c ∈ Sl3, ctx.m c := by
          calc 3 * Sl3.card = ∑ _c ∈ Sl3, 3 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl3, ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
        omega
      have hsum_inS : 4 ≤ ∑ c ∈ ctx.inS v, ctx.m c := by
        calc 4 = ∑ _c ∈ ctx.inS v, 2 := by rw [sum_const, smul_eq_mul]; omega
          _ ≤ ∑ c ∈ ctx.inS v, ctx.m c := sum_le_sum hinS_m2
      have hdj : Disjoint Sl (ctx.inS v) := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.1 (mem_filter.mp h2).2
      have hle := sum_le_sum_of_subset (f := ctx.m) (subset_univ (Sl ∪ ctx.inS v))
      rw [sum_union hdj] at hle; omega
    change 1 ≤ Uhi 2; omega
  ·
    have hpt := hpart 1
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 1
    change (ctx.inS v).card + Uhi 2 + Sl.card = 6 at hpt
    have hSl3 : Sl.card ≤ 3 := by
      by_contra h4
      have hSl_w8 : ∀ c ∈ Sl, 8 ≤ ctx.w c := fun c hc => by
        have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have h2 := (mem_filter.mp hc).2.2; omega
      have hSl_le4 : Sl.card ≤ 4 := (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, hSl_w8 c hc⟩).trans ctx.w_ge8_le4
      have hSl4 : Sl.card = 4 := by omega
      have hm2_le1 := hle1_m2 1 (by omega)
      let Sl2 := Sl.filter fun c => ctx.m c ≤ 2
      let Sl3 := Sl.filter fun c => 3 ≤ ctx.m c
      have hSl_sp : Sl = Sl2 ∪ Sl3 := by
        ext c; simp only [Sl2, Sl3, mem_union, mem_filter]
        exact ⟨fun hc => by by_cases h : ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
          fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
      have hSl_dj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hSlc := congrArg Finset.card hSl_sp; rw [card_union_of_disjoint hSl_dj] at hSlc
      have hSl3_ge3 : 3 ≤ Sl3.card := by change Sl2.card ≤ 1 at hm2_le1; omega
      have hSl_m2 : ∀ c ∈ Sl, 2 ≤ ctx.m c := fun c hc => by have := hSl_w8 c hc; have := ctx.hw_eq c; dsimp only [m]; omega
      have hsum_Sl : 11 ≤ ∑ c ∈ Sl, ctx.m c := by
        rw [hSl_sp, sum_union hSl_dj]
        have s2 : 2 * Sl2.card ≤ ∑ c ∈ Sl2, ctx.m c := by
          calc 2 * Sl2.card = ∑ _c ∈ Sl2, 2 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl2, ctx.m c := sum_le_sum fun c hc => hSl_m2 c (mem_filter.mp hc).1
        have s3 : 3 * Sl3.card ≤ ∑ c ∈ Sl3, ctx.m c := by
          calc 3 * Sl3.card = ∑ _c ∈ Sl3, 3 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl3, ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
        omega
      have hinS1 : (ctx.inS v).card = 1 := by omega
      obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hinS1
      have hc0m : c0 ∈ ctx.inS v := hc0eq ▸ mem_singleton_self c0
      have hc0_notSl : c0 ∉ Sl := fun h => (mem_filter.mp h).2.1 (mem_filter.mp hc0m).2
      have hm0 : ctx.m c0 = 1 := by
        have hcomp : Slᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, hSl4]
        have hadd := sum_add_sum_compl Sl ctx.m
        have hc0c : c0 ∈ Slᶜ := mem_compl.mpr hc0_notSl
        have hrest : 1 ≤ ∑ c ∈ Slᶜ.erase c0, ctx.m c := by
          have hec : (Slᶜ.erase c0).card = 1 := by rw [card_erase_of_mem hc0c, hcomp]
          calc 1 = ∑ _c ∈ Slᶜ.erase c0, 1 := by rw [sum_const, smul_eq_mul, hec]
            _ ≤ ∑ c ∈ Slᶜ.erase c0, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
        rw [← add_sum_erase _ _ hc0c] at hadd
        have := ctx.m_ge1 c0; omega
      have ha0 : 1 ≤ ctx.a c0 := ctx.a_pos_of_d3_zero (by omega) (mem_filter.mp hc0m).2
      have hw0 : ctx.w c0 = 4 := by have := ctx.hw_eq c0; dsimp only [m] at hm0; omega
      have hSl3_w11 : ∀ c ∈ Sl3, 11 ≤ ctx.w c := fun c hc => by
        have hcSl := (mem_filter.mp hc).1; have hmc3 := (mem_filter.mp hc).2
        have hbon := ctx.av_ge_bonus_single v c c0 (mem_filter.mp hcSl).2.1 (mem_filter.mp hc0m).2 hm0
        have havc := (mem_filter.mp hcSl).2.2; have hweq := ctx.hw_eq c; have := ctx.ha_le2 c
        dsimp only [m] at hmc3; split_ifs at hbon <;> omega
      have hsum_wSl : 41 ≤ ∑ c ∈ Sl, ctx.w c := by
        rw [hSl_sp, sum_union hSl_dj]
        have s2 : 8 * Sl2.card ≤ ∑ c ∈ Sl2, ctx.w c := by
          calc 8 * Sl2.card = ∑ _c ∈ Sl2, 8 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl2, ctx.w c := sum_le_sum fun c hc => hSl_w8 c (mem_filter.mp hc).1
        have s3 : 11 * Sl3.card ≤ ∑ c ∈ Sl3, ctx.w c := by
          calc 11 * Sl3.card = ∑ _c ∈ Sl3, 11 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl3, ctx.w c := sum_le_sum hSl3_w11
        omega
      have hsum_wC : 6 ≤ ∑ c ∈ Slᶜ, ctx.w c := by
        have hcomp : Slᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, hSl4]
        calc 6 = ∑ _c ∈ Slᶜ, 3 := by rw [sum_const, smul_eq_mul, hcomp]
          _ ≤ ∑ c ∈ Slᶜ, ctx.w c := sum_le_sum fun c _ => ctx.hw_ge3 c
      have haddw := sum_add_sum_compl Sl ctx.w
      omega
    change 2 ≤ Uhi 2; omega
  ·
    have hpt := hpart 2
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 2
    change (ctx.inS v).card + Uhi 3 + Sl.card = 6 at hpt
    have hSl4 : Sl.card ≤ 4 := by
      by_contra h5
      have hSl5 : Sl.card = 5 := by
        have : (ctx.inS v).card = 1 := by omega
        omega
      have hSl_w7 : ∀ c ∈ Sl, 7 ≤ ctx.w c := fun c hc => by
        have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have h2 := (mem_filter.mp hc).2.2; omega
      have hSl_m2 : ∀ c ∈ Sl, 2 ≤ ctx.m c := fun c hc => by have := hSl_w7 c hc; have := ctx.hw_eq c; dsimp only [m]; omega
      have hm2_le1 := hle1_m2 2 (by omega)
      let Sl2 := Sl.filter fun c => ctx.m c ≤ 2
      let Sl3 := Sl.filter fun c => 3 ≤ ctx.m c
      have hSl_sp : Sl = Sl2 ∪ Sl3 := by
        ext c; simp only [Sl2, Sl3, mem_union, mem_filter]
        exact ⟨fun hc => by by_cases h : ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
          fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
      have hSl_dj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hSlc := congrArg Finset.card hSl_sp; rw [card_union_of_disjoint hSl_dj] at hSlc
      have hsum_Sl : 14 ≤ ∑ c ∈ Sl, ctx.m c := by
        rw [hSl_sp, sum_union hSl_dj]
        have s2 : 2 * Sl2.card ≤ ∑ c ∈ Sl2, ctx.m c := by
          calc 2 * Sl2.card = ∑ _c ∈ Sl2, 2 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl2, ctx.m c := sum_le_sum fun c hc => hSl_m2 c (mem_filter.mp hc).1
        have s3 : 3 * Sl3.card ≤ ∑ c ∈ Sl3, ctx.m c := by
          calc 3 * Sl3.card = ∑ _c ∈ Sl3, 3 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl3, ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
        change Sl2.card ≤ 1 at hm2_le1; omega
      have hle := sum_le_sum_of_subset (f := ctx.m) (subset_univ Sl)
      omega
    change 1 ≤ Uhi 3; omega
  ·
    intro hd10
    have hpt := hpart 2
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 2
    change (ctx.inS v).card + Uhi 3 + Sl.card = 6 at hpt
    have hSl3 : Sl.card ≤ 3 := by
      by_contra h4
      have hSl_w8 : ∀ c ∈ Sl, 8 ≤ ctx.w c := fun c hc => by
        have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have h2 := (mem_filter.mp hc).2.2; omega
      have hSl_le4 : Sl.card ≤ 4 := (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, hSl_w8 c hc⟩).trans ctx.w_ge8_le4
      have hSl4 : Sl.card = 4 := by omega
      have hm2_le1 := hle1_m2 2 (by omega)
      let Sl2 := Sl.filter fun c => ctx.m c ≤ 2
      let Sl3 := Sl.filter fun c => 3 ≤ ctx.m c
      have hSl_sp : Sl = Sl2 ∪ Sl3 := by
        ext c; simp only [Sl2, Sl3, mem_union, mem_filter]
        exact ⟨fun hc => by by_cases h : ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
          fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
      have hSl_dj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hSlc := congrArg Finset.card hSl_sp; rw [card_union_of_disjoint hSl_dj] at hSlc
      have hSl3_ge3 : 3 ≤ Sl3.card := by change Sl2.card ≤ 1 at hm2_le1; omega
      have hSl_m2 : ∀ c ∈ Sl, 2 ≤ ctx.m c := fun c hc => by have := hSl_w8 c hc; have := ctx.hw_eq c; dsimp only [m]; omega
      have hsum_Sl : 11 ≤ ∑ c ∈ Sl, ctx.m c := by
        rw [hSl_sp, sum_union hSl_dj]
        have s2 : 2 * Sl2.card ≤ ∑ c ∈ Sl2, ctx.m c := by
          calc 2 * Sl2.card = ∑ _c ∈ Sl2, 2 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl2, ctx.m c := sum_le_sum fun c hc => hSl_m2 c (mem_filter.mp hc).1
        have s3 : 3 * Sl3.card ≤ ∑ c ∈ Sl3, ctx.m c := by
          calc 3 * Sl3.card = ∑ _c ∈ Sl3, 3 := by simp [mul_comm]
            _ ≤ ∑ c ∈ Sl3, ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
        omega
      have hinS1 : (ctx.inS v).card = 1 := by omega
      obtain ⟨c0, hc0eq⟩ := card_eq_one.mp hinS1
      have hc0m : c0 ∈ ctx.inS v := hc0eq ▸ mem_singleton_self c0
      have hc0_notSl : c0 ∉ Sl := fun h => (mem_filter.mp h).2.1 (mem_filter.mp hc0m).2
      have hm0 : ctx.m c0 = 1 := by
        have hcomp : Slᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, hSl4]
        have hadd := sum_add_sum_compl Sl ctx.m
        have hc0c : c0 ∈ Slᶜ := mem_compl.mpr hc0_notSl
        have hrest : 1 ≤ ∑ c ∈ Slᶜ.erase c0, ctx.m c := by
          have hec : (Slᶜ.erase c0).card = 1 := by rw [card_erase_of_mem hc0c, hcomp]
          calc 1 = ∑ _c ∈ Slᶜ.erase c0, 1 := by rw [sum_const, smul_eq_mul, hec]
            _ ≤ ∑ c ∈ Slᶜ.erase c0, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
        rw [← add_sum_erase _ _ hc0c] at hadd
        have := ctx.m_ge1 c0; omega
      have hb0 : 1 ≤ ctx.b c0 := ctx.b_pos_of_d4_zero (by omega) (mem_filter.mp hc0m).2
      have hw0 : ctx.w c0 = 3 := by have := ctx.hw_eq c0; dsimp only [m] at hm0; omega
      obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < Sl3.card)
      have hcHSl := (mem_filter.mp hcH).1
      exact (mem_filter.mp hcHSl).2.1 (ctx.S_cL_subset_S_cH hw0 (mem_filter.mp hcH).2 (hSl_w8 cH hcHSl) (mem_filter.mp hc0m).2)
    change 2 ≤ Uhi 3; omega
  ·
    have hpt := hpart 1
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 1
    change (ctx.inS v).card + Uhi 2 + Sl.card = 6 at hpt
    have hSl2 : Sl.card ≤ 2 := by
      by_contra h3
      obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq (by omega : 3 ≤ Sl.card)
      have hs3_w11 : ∀ c ∈ s3, 11 ≤ ctx.w c ∧ ctx.w c ≤ 12 := fun c hc => by
        have hS := (mem_filter.mp (hs3sub hc)).2
        have h1 := ctx.av_ge_sub v c hS.1; have h2 := ctx.av_le_12_sub v c hS.1; omega
      have hs3_m3 : ∀ c ∈ s3, 3 ≤ ctx.m c := fun c hc => by
        have := (hs3_w11 c hc).1; have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m]; omega
      let s3_m3 := s3.filter fun c => ctx.m c = 3
      have hm3_le1 : s3_m3.card ≤ 1 := by
        by_contra h2
        obtain ⟨t2, ht2sub, ht2c⟩ := exists_subset_card_eq (by omega : 2 ≤ s3_m3.card)
        obtain ⟨c₁, c₂, h12, ht2eq⟩ := card_eq_two.mp ht2c
        have h1 := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_self _ _))
        have h2' := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have h1s := (mem_filter.mp (hs3sub h1.1)).2; have h2s := (mem_filter.mp (hs3sub h2'.1)).2
        have hpair := ctx.av_add_av_ge v h12 h1s.1 h2s.1
        rw [h1.2, h2'.2] at hpair; omega
      let s3_m4 := s3.filter fun c => 4 ≤ ctx.m c
      have hsp : s3 = s3_m3 ∪ s3_m4 := by
        ext c; simp only [s3_m3, s3_m4, mem_union, mem_filter]
        exact ⟨fun hc => by have := hs3_m3 c hc; by_cases h : ctx.m c = 3; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
          fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
      have hdj : Disjoint s3_m3 s3_m4 := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
      have hm4_ge2 : 2 ≤ s3_m4.card := by omega
      have hb4_all : ∀ c ∈ s3_m4, ctx.b c = 4 := fun c hc => by
        have hw := hs3_w11 c (mem_filter.mp hc).1; have hm := (mem_filter.mp hc).2
        have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m] at hm; omega
      have hsum_b := ctx.hsum_b
      have hb_ge1 : ∀ c ∈ s3, 1 ≤ ctx.b c := fun c hc => by
        have hw := (hs3_w11 c hc).1; have := ctx.hw_eq c; have := ctx.ha_le2 c; omega
      have hsum_s3b : 9 ≤ ∑ c ∈ s3, ctx.b c := by
        rw [hsp, sum_union hdj]
        have s1 : s3_m3.card ≤ ∑ c ∈ s3_m3, ctx.b c := by
          calc s3_m3.card = ∑ _c ∈ s3_m3, 1 := by simp
            _ ≤ ∑ c ∈ s3_m3, ctx.b c := sum_le_sum fun c hc => hb_ge1 c (mem_filter.mp hc).1
        have s2 : 4 * s3_m4.card ≤ ∑ c ∈ s3_m4, ctx.b c := by
          calc 4 * s3_m4.card = ∑ _c ∈ s3_m4, 4 := by simp [mul_comm]
            _ ≤ ∑ c ∈ s3_m4, ctx.b c := sum_le_sum fun c hc => by rw [hb4_all c hc]
        omega
      have hle := sum_le_sum_of_subset (f := ctx.b) (subset_univ s3)
      omega
    change 4 ≤ Uhi 2; omega
  ·
    have hpt := hpart 3
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 3
    change (ctx.inS v).card + Uhi 4 + Sl.card = 6 at hpt
    have hSl3 : Sl.card ≤ 3 := by
      by_contra h4
      have hSl_m3 : ∀ c ∈ Sl, 3 ≤ ctx.m c := fun c hc => by
        have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have h2 := (mem_filter.mp hc).2.2
        have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m]; omega
      have hsum_Sl : 3 * Sl.card ≤ ∑ c ∈ Sl, ctx.m c := by
        calc 3 * Sl.card = ∑ _c ∈ Sl, 3 := by simp [mul_comm]
          _ ≤ ∑ c ∈ Sl, ctx.m c := sum_le_sum hSl_m3
      have hsum_C : 6 - Sl.card ≤ ∑ c ∈ Slᶜ, ctx.m c := by
        have hc : Slᶜ.card = 6 - Sl.card := by rw [card_compl, Fintype.card_fin]
        calc 6 - Sl.card = ∑ _c ∈ Slᶜ, 1 := by rw [← hc]; simp
          _ ≤ ∑ c ∈ Slᶜ, ctx.m c := sum_le_sum fun c _ => ctx.m_ge1 c
      have hSl6 : Sl.card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
      have hadd := sum_add_sum_compl Sl ctx.m; omega
    change 3 ≤ Uhi 4; omega
  ·
    have hpt := hpart 4
    let Sl := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c ≤ 4
    change (ctx.inS v).card + Uhi 5 + Sl.card = 6 at hpt
    have hSl4 : Sl.card ≤ 4 := by
      refine (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, ?_⟩).trans ctx.w_ge8_le4
      have h1 := ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have h2 := (mem_filter.mp hc).2.2; omega
    change 2 ≤ Uhi 5; omega
end Ctx6H2

/-- `(cA = 2, cAv = 3)` Phi-minimal schedule for Part 1 (`k = 6`). -/
structure Sched6H2 where
  ctx : Ctx6H2
  need : Fin 13 → ℕ
  fix_mask : Finset (Fin 6)
  A : Fin 6 → Block13
  hAsub : ∀ c, A c ⊆ ctx.P
  hAval : ∀ c, ∀ v ∈ A c, 1 ≤ ctx.av v c
  hAdeg : ∀ v ∈ ctx.P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v
  hAfix : ∀ c ∈ fix_mask, A c = ∅
  hswap : ∀ v ∈ ctx.P, ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → c₁ ∉ fix_mask → c₂ ∉ fix_mask →
    v ∈ A c₁ → 1 ≤ ctx.av v c₂ → v ∉ A c₂ →
    2 * (A c₁).card + 3 * ctx.av v c₂ ≤ 2 * ((A c₂).card + 1) + 3 * ctx.av v c₁

namespace Sched6H2

variable (sc : Sched6H2)

abbrev degR (R : Finset (Fin 6)) (v : Fin 13) : ℕ := (R.filter fun c => v ∈ sc.A c).card

abbrev CanLast6 (R : Finset (Fin 6)) (c : Fin 6) : Prop :=
  ∀ b : ℕ, 1 ≤ b → b ≤ (sc.A c).card →
    ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.degR R v + b).card < b

lemma degR_le_need {R : Finset (Fin 6)} {v : Fin 13} (hvP : v ∈ sc.ctx.P) :
    sc.degR R v ≤ sc.need v := by
  rw [← sc.hAdeg v hvP]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩

lemma degR_pos_of_mem {R : Finset (Fin 6)} {c : Fin 6} {v : Fin 13} (hcR : c ∈ R) (hvA : v ∈ sc.A c) :
    1 ≤ sc.degR R v := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcR, hvA⟩⟩

lemma not_mem_S_of_mem_A {c : Fin 6} {v : Fin 13} (hvA : v ∈ sc.A c) : v ∉ sc.ctx.S c := fun hvS => by
  have := sc.hAval c v hvA; have := sc.ctx.av_zero_of_mem_S hvS; omega

lemma Ac_nonempty_of_not_CanLast {R : Finset (Fin 6)} {c : Fin 6} (hfail : ¬ sc.CanLast6 R c) :
    1 ≤ (sc.A c).card := by
  by_contra h0; apply hfail; intro b hb1 hble; omega
/-- Universal `no_light_in_R`: if `need v ≤ d2 v - 6` for all `v ∈ P` and at most one `v ∈ P` has
    `need v = d2 v - 6`, then NO light color (`w c ≤ 4`) can fail `CanLast6`. -/
lemma no_light_in_R {R : Finset (Fin 6)} {c : Fin 6} (hfail : ¬ sc.CanLast6 R c)
    (hneed_le : ∀ v ∈ sc.ctx.P, sc.need v ≤ sc.ctx.d2 v - 6)
    (hstrict1 : (sc.ctx.P.filter fun v => sc.need v = sc.ctx.d2 v - 6).card ≤ 1) :
    6 ≤ sc.ctx.w c := by
  by_contra hlt
  have hw4 : sc.ctx.w c ≤ 4 := by have := sc.ctx.hw_eq c; have := sc.ctx.hw_ge3 c; omega
  apply hfail; intro b hb1 hble
  have hAc4 : (sc.A c).card ≤ 4 := (card_le_card (sc.hAsub c)).trans sc.ctx.P_card_bounds.1
  by_cases hb4 : b = 4
  · have hsub : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.degR R v + b) ⊆
        sc.ctx.P.filter fun v => sc.need v = sc.ctx.d2 v - 6 := fun v hv => by
      obtain ⟨hvA, hltv⟩ := mem_filter.mp hv
      have hvP := sc.hAsub c hvA
      have hav := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      have hdeg := sc.degR_le_need (R := R) hvP
      have hnl := hneed_le v hvP; have hd8 := sc.ctx.d2_ge8_of_mem_P hvP
      exact mem_filter.mpr ⟨hvP, by omega⟩
    exact (card_le_card hsub).trans_lt (by omega)
  · have hemp : ((sc.A c).filter fun v => sc.ctx.av v c + 1 < sc.degR R v + b) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hvA hltv
      have hvP := sc.hAsub c hvA
      have hav := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      have hdeg := sc.degR_le_need (R := R) hvP
      have hnl := hneed_le v hvP; have hd8 := sc.ctx.d2_ge8_of_mem_P hvP
      omega
    rw [hemp, card_empty]; omega

end Sched6H2
end E19H2

namespace E19H2

namespace Sched6H2

variable (sc : Sched6H2)
/-- Helper for `n3 = 7`, `d2 v = 9`: cannot have 3 colors in `Slow(v, 1)` plus 1 color with `w ≥ 7`. -/
lemma no_three_Slow1_one_w7_of_d9_n7 {v : Fin 13} (hn7 : sc.ctx.n3 = 7) (hd9 : sc.ctx.d2 v = 9)
    {S3 : Finset (Fin 6)} (hS3c : S3.card = 3)
    (hS3 : ∀ c ∈ S3, v ∉ sc.ctx.S c ∧ sc.ctx.av v c ≤ 1)
    {c7 : Fin 6} (hc7n : c7 ∉ S3) (hc7notS : v ∉ sc.ctx.S c7) (hc7w : 7 ≤ sc.ctx.w c7) : False := by
  have hd12 := sc.ctx.deg12 v; have hinSc := sc.ctx.inS_card v
  have hsw := sc.ctx.sum_w_eq; have hsm := sc.ctx.sum_m_eq
  have hS3_w8 : ∀ c ∈ S3, 8 ≤ sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (hS3 c hc).1; have := (hS3 c hc).2; omega
  have hS3_m2 : ∀ c ∈ S3, 2 ≤ sc.ctx.m c := fun c hc => by have := hS3_w8 c hc; have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
  let S3_2 := S3.filter fun c => sc.ctx.m c ≤ 2
  let S3_3 := S3.filter fun c => 3 ≤ sc.ctx.m c
  have hm2_le1 : S3_2.card ≤ 1 := by
    by_contra h2
    obtain ⟨t2, ht2sub, ht2c⟩ := exists_subset_card_eq (by omega : 2 ≤ S3_2.card)
    obtain ⟨c₁, c₂, h12, ht2eq⟩ := card_eq_two.mp ht2c
    have h1 := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_self _ _))
    have h2' := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hpair := sc.ctx.av_add_av_ge v h12 (hS3 c₁ h1.1).1 (hS3 c₂ h2'.1).1
    have hmul : sc.ctx.m c₁ * sc.ctx.m c₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
    have := (hS3 c₁ h1.1).2; have := (hS3 c₂ h2'.1).2; omega
  have hsp : S3 = S3_2 ∪ S3_3 := by
    ext c; simp only [S3_2, S3_3, mem_union, mem_filter]
    exact ⟨fun hc => by by_cases h : sc.ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
      fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
  have hdj : Disjoint S3_2 S3_3 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
  have h3_ge2 : 2 ≤ S3_3.card := by omega
  have hsum_S3 : 8 ≤ ∑ c ∈ S3, sc.ctx.m c := by
    rw [hsp, sum_union hdj]
    have s2 : 2 * S3_2.card ≤ ∑ c ∈ S3_2, sc.ctx.m c := by
      calc 2 * S3_2.card = ∑ _c ∈ S3_2, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_2, sc.ctx.m c := sum_le_sum fun c hc => hS3_m2 c (mem_filter.mp hc).1
    have s3 : 3 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.m c := by
      calc 3 * S3_3.card = ∑ _c ∈ S3_3, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_3, sc.ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    omega
  have hmc7 : 2 ≤ sc.ctx.m c7 := by have := sc.ctx.hw_eq c7; dsimp only [Ctx6H2.m]; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp (by omega : (sc.ctx.inS v).card = 1)
  have hc0m : c0 ∈ sc.ctx.inS v := hc0eq ▸ mem_singleton_self c0
  have hc0_notS3 : c0 ∉ S3 := fun h => (hS3 c0 h).1 (mem_filter.mp hc0m).2
  have hc0_nec7 : c0 ≠ c7 := fun h => hc7notS (h ▸ (mem_filter.mp hc0m).2)
  let T5 := insert c0 (insert c7 S3)
  have hT5c : T5.card = 5 := by
    rw [card_insert_of_notMem (by simp [hc0_nec7, hc0_notS3]), card_insert_of_notMem hc7n, hS3c]
  have hsum_T5 : 11 ≤ ∑ c ∈ T5, sc.ctx.m c := by
    rw [sum_insert (by simp [hc0_nec7, hc0_notS3]), sum_insert hc7n]
    have := sc.ctx.m_ge1 c0; omega
  have hcomp1 : T5ᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hT5c]
  have hsumC : 1 ≤ ∑ c ∈ T5ᶜ, sc.ctx.m c := by
    calc 1 = ∑ _c ∈ T5ᶜ, 1 := by rw [sum_const, smul_eq_mul, hcomp1]
      _ ≤ ∑ c ∈ T5ᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
  have haddm := sum_add_sum_compl T5 sc.ctx.m
  have hm0 : sc.ctx.m c0 = 1 := by
    rw [sum_insert (by simp [hc0_nec7, hc0_notS3]), sum_insert hc7n] at haddm
    have := sc.ctx.m_ge1 c0; omega
  have ha0 : 1 ≤ sc.ctx.a c0 := sc.ctx.a_pos_of_d3_zero (by omega) (mem_filter.mp hc0m).2
  have hw0 : sc.ctx.w c0 = 4 := by have := sc.ctx.hw_eq c0; dsimp only [Ctx6H2.m] at hm0; omega
  have hS3_3_w11 : ∀ c ∈ S3_3, 11 ≤ sc.ctx.w c := fun c hc => by
    have hcS3 := (mem_filter.mp hc).1; have hmc3 := (mem_filter.mp hc).2
    have hbon := sc.ctx.av_ge_bonus_single v c c0 (hS3 c hcS3).1 (mem_filter.mp hc0m).2 hm0
    have havc := (hS3 c hcS3).2; have hweq := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
    dsimp only [Ctx6H2.m] at hmc3; split_ifs at hbon <;> omega
  have hsum_wS3 : 30 ≤ ∑ c ∈ S3, sc.ctx.w c := by
    rw [hsp, sum_union hdj]
    have s2 : 8 * S3_2.card ≤ ∑ c ∈ S3_2, sc.ctx.w c := by
      calc 8 * S3_2.card = ∑ _c ∈ S3_2, 8 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_2, sc.ctx.w c := sum_le_sum fun c hc => hS3_w8 c (mem_filter.mp hc).1
    have s3 : 11 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.w c := by
      calc 11 * S3_3.card = ∑ _c ∈ S3_3, 11 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_3, sc.ctx.w c := sum_le_sum hS3_3_w11
    omega
  have hsum_wC : 3 ≤ ∑ c ∈ T5ᶜ, sc.ctx.w c := by
    calc 3 = ∑ _c ∈ T5ᶜ, 3 := by rw [sum_const, smul_eq_mul, hcomp1]
      _ ≤ ∑ c ∈ T5ᶜ, sc.ctx.w c := sum_le_sum fun c _ => sc.ctx.hw_ge3 c
  have haddw := sum_add_sum_compl T5 sc.ctx.w
  rw [sum_insert (by simp [hc0_nec7, hc0_notS3]), sum_insert hc7n] at haddw
  omega

end Sched6H2
end E19H2

namespace E19H2

namespace Sched6H2

variable (sc : Sched6H2)

/-- Helper: for `d2 v = 9`, `|Slow(v, 2)| ≥ 4` implies `n3 = 8` (impossible for `n3 = 7`). -/
lemma n3_eq8_of_Slow2_ge4_d9 {v : Fin 13} (hd9 : sc.ctx.d2 v = 9)
    (h4 : 4 ≤ (univ.filter fun c : Fin 6 => v ∉ sc.ctx.S c ∧ sc.ctx.av v c ≤ 2).card) :
    sc.ctx.n3 = 8 := by
  let Sl := univ.filter fun c : Fin 6 => v ∉ sc.ctx.S c ∧ sc.ctx.av v c ≤ 2
  have hSl_w7 : ∀ c ∈ Sl, 7 ≤ sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have := (mem_filter.mp hc).2.2; omega
  have hSl_m2 : ∀ c ∈ Sl, 2 ≤ sc.ctx.m c := fun c hc => by
    have := hSl_w7 c hc; have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
  let Sl2 := Sl.filter fun c => sc.ctx.m c ≤ 2
  let Sl3 := Sl.filter fun c => 3 ≤ sc.ctx.m c
  have hm2_le1 : Sl2.card ≤ 1 := by
    by_contra h2
    obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ Sl2.card)
    obtain ⟨c₁, c₂, h12, hs2eq⟩ := card_eq_two.mp hs2c
    have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
    have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have h1a := (mem_filter.mp h1.1).2; have h2a := (mem_filter.mp h2'.1).2
    have hpair := sc.ctx.av_add_av_ge v h12 h1a.1 h2a.1
    have hmul : sc.ctx.m c₁ * sc.ctx.m c₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
    omega
  have hsp : Sl = Sl2 ∪ Sl3 := by
    ext c; simp only [Sl2, Sl3, mem_union, mem_filter]
    exact ⟨fun hc => by by_cases h : sc.ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
      fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
  have hdj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
  have hsum_Sl : 3 * Sl.card - 1 ≤ ∑ c ∈ Sl, sc.ctx.m c := by
    conv_rhs => rw [hsp, sum_union hdj]
    have s2 : 2 * Sl2.card ≤ ∑ c ∈ Sl2, sc.ctx.m c := by
      calc 2 * Sl2.card = ∑ _c ∈ Sl2, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ Sl2, sc.ctx.m c := sum_le_sum fun c hc => hSl_m2 c (mem_filter.mp hc).1
    have s3 : 3 * Sl3.card ≤ ∑ c ∈ Sl3, sc.ctx.m c := by
      calc 3 * Sl3.card = ∑ _c ∈ Sl3, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ Sl3, sc.ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    omega
  have hsum_C : 6 - Sl.card ≤ ∑ c ∈ Slᶜ, sc.ctx.m c := by
    have hc : Slᶜ.card = 6 - Sl.card := by rw [card_compl, Fintype.card_fin]
    calc 6 - Sl.card = ∑ _c ∈ Slᶜ, 1 := by rw [← hc]; simp
      _ ≤ ∑ c ∈ Slᶜ, sc.ctx.m c := sum_le_sum fun c _ => sc.ctx.m_ge1 c
  have hSl6 : Sl.card ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
  have hadd := sum_add_sum_compl Sl sc.ctx.m
  have hsm := sc.ctx.sum_m_eq; have hn3r := sc.ctx.hn3_rng
  change 4 ≤ Sl.card at h4; omega

/-- Helper: for `d2 v = 9`, cannot have 3 colors in `Slow(v, 1)` plus 1 color `c₁` with `w ≥ 8`
    and 1 color `c₂` with `w ≥ 6` (both outside `S3` and outside `inS v`). -/
lemma no_Slow1_3_w8_w6_d9 {v : Fin 13} (hd9 : sc.ctx.d2 v = 9)
    {S3 : Finset (Fin 6)} (hS3c : S3.card = 3)
    (hS3 : ∀ c ∈ S3, v ∉ sc.ctx.S c ∧ sc.ctx.av v c ≤ 1)
    {c₁ c₂ : Fin 6} (h12 : c₁ ≠ c₂) (hc1n : c₁ ∉ S3) (hc2n : c₂ ∉ S3)
    (hc1notS : v ∉ sc.ctx.S c₁) (hc2notS : v ∉ sc.ctx.S c₂)
    (hw1 : 7 ≤ sc.ctx.w c₁) (hw2 : 6 ≤ sc.ctx.w c₂) (hw12 : 14 ≤ sc.ctx.w c₁ + sc.ctx.w c₂) : False := by
  have hd12 := sc.ctx.deg12 v; have hinSc := sc.ctx.inS_card v
  have hsw := sc.ctx.sum_w_eq; have hsm := sc.ctx.sum_m_eq; have hn3r := sc.ctx.hn3_rng
  have hS3_w8 : ∀ c ∈ S3, 8 ≤ sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (hS3 c hc).1; have := (hS3 c hc).2; omega
  have hS3_m2 : ∀ c ∈ S3, 2 ≤ sc.ctx.m c := fun c hc => by
    have := hS3_w8 c hc; have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
  let S3_2 := S3.filter fun c => sc.ctx.m c ≤ 2
  let S3_3 := S3.filter fun c => 3 ≤ sc.ctx.m c
  have hm2_le1 : S3_2.card ≤ 1 := by
    by_contra h2
    obtain ⟨t2, ht2sub, ht2c⟩ := exists_subset_card_eq (by omega : 2 ≤ S3_2.card)
    obtain ⟨x₁, x₂, hx12, ht2eq⟩ := card_eq_two.mp ht2c
    have h1 := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_self _ _))
    have h2' := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hpair := sc.ctx.av_add_av_ge v hx12 (hS3 x₁ h1.1).1 (hS3 x₂ h2'.1).1
    have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
    have := (hS3 x₁ h1.1).2; have := (hS3 x₂ h2'.1).2; omega
  have hsp : S3 = S3_2 ∪ S3_3 := by
    ext c; simp only [S3_2, S3_3, mem_union, mem_filter]
    exact ⟨fun hc => by by_cases h : sc.ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
      fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
  have hdj : Disjoint S3_2 S3_3 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
  have hsum_S3 : 8 ≤ ∑ c ∈ S3, sc.ctx.m c := by
    rw [hsp, sum_union hdj]
    have s2 : 2 * S3_2.card ≤ ∑ c ∈ S3_2, sc.ctx.m c := by
      calc 2 * S3_2.card = ∑ _c ∈ S3_2, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_2, sc.ctx.m c := sum_le_sum fun c hc => hS3_m2 c (mem_filter.mp hc).1
    have s3 : 3 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.m c := by
      calc 3 * S3_3.card = ∑ _c ∈ S3_3, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_3, sc.ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    omega
  have hm1 : 2 ≤ sc.ctx.m c₁ := by have := sc.ctx.hw_eq c₁; dsimp only [Ctx6H2.m]; omega
  have hm2 : 2 ≤ sc.ctx.m c₂ := by have := sc.ctx.hw_eq c₂; dsimp only [Ctx6H2.m]; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp (by omega : (sc.ctx.inS v).card = 1)
  have hc0m : c0 ∈ sc.ctx.inS v := hc0eq ▸ mem_singleton_self c0
  have hc0nS3 : c0 ∉ S3 := fun h => (hS3 c0 h).1 (mem_filter.mp hc0m).2
  have hc0n1 : c0 ≠ c₁ := fun h => hc1notS (h ▸ (mem_filter.mp hc0m).2)
  have hc0n2 : c0 ≠ c₂ := fun h => hc2notS (h ▸ (mem_filter.mp hc0m).2)
  have htotm := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ (insert c0 (insert c₁ (insert c₂ S3))))
  rw [sum_insert (by simp [hc0n1, hc0n2, hc0nS3]), sum_insert (by simp [h12, hc1n]), sum_insert hc2n] at htotm
  have hm0 : sc.ctx.m c0 = 1 := by have := sc.ctx.m_ge1 c0; omega
  have ha0 : 1 ≤ sc.ctx.a c0 := sc.ctx.a_pos_of_d3_zero (by omega) (mem_filter.mp hc0m).2
  have hw0 : sc.ctx.w c0 = 4 := by have := sc.ctx.hw_eq c0; dsimp only [Ctx6H2.m] at hm0; omega
  have hS3_3_w11 : ∀ c ∈ S3_3, 11 ≤ sc.ctx.w c := fun c hc => by
    have hcS3 := (mem_filter.mp hc).1; have hmc3 := (mem_filter.mp hc).2
    have hbon := sc.ctx.av_ge_bonus_single v c c0 (hS3 c hcS3).1 (mem_filter.mp hc0m).2 hm0
    have havc := (hS3 c hcS3).2; have hweq := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
    dsimp only [Ctx6H2.m] at hmc3; split_ifs at hbon <;> omega
  have hsum_wS3 : 30 ≤ ∑ c ∈ S3, sc.ctx.w c := by
    rw [hsp, sum_union hdj]
    have s2 : 8 * S3_2.card ≤ ∑ c ∈ S3_2, sc.ctx.w c := by
      calc 8 * S3_2.card = ∑ _c ∈ S3_2, 8 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_2, sc.ctx.w c := sum_le_sum fun c hc => hS3_w8 c (mem_filter.mp hc).1
    have s3 : 11 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.w c := by
      calc 11 * S3_3.card = ∑ _c ∈ S3_3, 11 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_3, sc.ctx.w c := sum_le_sum hS3_3_w11
    omega
  have htotw := sum_le_sum_of_subset (f := sc.ctx.w) (subset_univ (insert c0 (insert c₁ (insert c₂ S3))))
  rw [sum_insert (by simp [hc0n1, hc0n2, hc0nS3]), sum_insert (by simp [h12, hc1n]), sum_insert hc2n] at htotw
  omega

/-- Helper: for `d2 v = 8` and `Uhi(v, 2) ⊆ {cstar}`, cannot have `≥ 2` colors with `w ≤ w cstar`. -/
lemma no_w_le_cstar_two_of_Uhi2_sub_cstar_d8 {v : Fin 13} (hd8 : sc.ctx.d2 v = 8) {cstar : Fin 6}
    (hsub : (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c) ⊆ {cstar})
    {T : Finset (Fin 6)} (hT2 : 2 ≤ T.card) (hTw : ∀ c ∈ T, sc.ctx.w c ≤ sc.ctx.w cstar) : False := by
  have hd12 := sc.ctx.deg12 v; have hinSc := sc.ctx.inS_card v
  have hU1 := (sc.ctx.card_Uhi_ge (mem_filter.mpr ⟨mem_univ v, by omega⟩)).1 hd8
  have hUeq : (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c) = {cstar} :=
    eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact hU1)
  have hcs_mem : cstar ∈ (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c) := by
    rw [hUeq]; exact mem_singleton_self cstar
  have hcs_av2 : 2 ≤ sc.ctx.av v cstar := (mem_filter.mp hcs_mem).2
  have hcs_notS : v ∉ sc.ctx.S cstar := fun h => by have := sc.ctx.av_zero_of_mem_S h; omega
  let Sl := univ.filter fun c : Fin 6 => v ∉ sc.ctx.S c ∧ sc.ctx.av v c ≤ 1
  have hpart : (sc.ctx.inS v).card + (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c).card + Sl.card = 6 := by
    let Uh := univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c
    have hu : sc.ctx.inS v ∪ (Uh ∪ Sl) = univ := by
      ext c; simp only [Ctx6H2.inS, Uh, Sl, mem_union, mem_filter, mem_univ, true_and]
      by_cases hS : v ∈ sc.ctx.S c; exact ⟨fun _ => trivial, fun _ => Or.inl hS⟩
      by_cases ha : 2 ≤ sc.ctx.av v c; exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inl ha)⟩
      exact ⟨fun _ => trivial, fun _ => Or.inr (Or.inr ⟨hS, by omega⟩)⟩
    have hd1 : Disjoint (sc.ctx.inS v) (Uh ∪ Sl) := disjoint_left.mpr fun c h1 h2 => by
      have hvS := (mem_filter.mp h1).2
      rcases mem_union.mp h2 with hU | hS'
      · have := sc.ctx.av_zero_of_mem_S hvS; have := (mem_filter.mp hU).2; omega
      · exact (mem_filter.mp hS').2.1 hvS
    have hd2 : Disjoint Uh Sl := disjoint_left.mpr fun c hU hS' => by
      have := (mem_filter.mp hU).2; have := (mem_filter.mp hS').2.2; omega
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2, card_univ, Fintype.card_fin] at hc
    change (sc.ctx.inS v).card + Uh.card + Sl.card = 6; omega
  rw [hUeq, card_singleton] at hpart
  have hSl3 : Sl.card = 3 := by omega
  have hSl_w7 : ∀ c ∈ Sl, 7 ≤ sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (mem_filter.mp hc).2.1; have := (mem_filter.mp hc).2.2; omega
  have hSl_m2 : ∀ c ∈ Sl, 2 ≤ sc.ctx.m c := fun c hc => by
    have := hSl_w7 c hc; have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
  let Sl2 := Sl.filter fun c => sc.ctx.m c ≤ 2
  let Sl3 := Sl.filter fun c => 3 ≤ sc.ctx.m c
  have hm2_le1 : Sl2.card ≤ 1 := by
    by_contra h2
    obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ Sl2.card)
    obtain ⟨c₁, c₂, h12, hs2eq⟩ := card_eq_two.mp hs2c
    have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
    have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have h1a := (mem_filter.mp h1.1).2; have h2a := (mem_filter.mp h2'.1).2
    have hpair := sc.ctx.av_add_av_ge v h12 h1a.1 h2a.1
    have hmul : sc.ctx.m c₁ * sc.ctx.m c₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
    omega
  have hsp : Sl = Sl2 ∪ Sl3 := by
    ext c; simp only [Sl2, Sl3, mem_union, mem_filter]
    exact ⟨fun hc => by by_cases h : sc.ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
      fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
  have hdj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
  have hSl3_ge2 : 2 ≤ Sl3.card := by omega
  have hinS_m2 : ∀ c0 ∈ sc.ctx.inS v, 2 ≤ sc.ctx.m c0 := fun c0 hc0 => by
    by_contra hlt; have hm0 : sc.ctx.m c0 = 1 := by have := sc.ctx.m_ge1 c0; omega
    have hb0 : 1 ≤ sc.ctx.b c0 := sc.ctx.b_pos_of_d4_zero (by omega) (mem_filter.mp hc0).2
    have hw0 : sc.ctx.w c0 = 3 := by have := sc.ctx.hw_eq c0; dsimp only [Ctx6H2.m] at hm0; omega
    obtain ⟨cH, hcH⟩ := card_pos.mp (by omega : 0 < Sl3.card)
    have hcHSl := (mem_filter.mp hcH).1; have hmH := (mem_filter.mp hcH).2
    have hwH : 8 ≤ sc.ctx.w cH := by have := sc.ctx.hw_eq cH; dsimp only [Ctx6H2.m] at hmH; omega
    exact (mem_filter.mp hcHSl).2.1 (sc.ctx.S_cL_subset_S_cH hw0 hmH hwH (mem_filter.mp hc0).2)
  have hall_other_m2 : ∀ c : Fin 6, c ≠ cstar → 2 ≤ sc.ctx.m c := fun c hne => by
    by_cases hS : v ∈ sc.ctx.S c; exact hinS_m2 c (mem_filter.mpr ⟨mem_univ c, hS⟩)
    have hav1 : sc.ctx.av v c ≤ 1 := by
      by_contra h2; exact hne (mem_singleton.mp (hUeq ▸ mem_filter.mpr ⟨mem_univ c, by omega⟩))
    exact hSl_m2 c (mem_filter.mpr ⟨mem_univ c, hS, hav1⟩)
  have hsum_Sl : 8 ≤ ∑ c ∈ Sl, sc.ctx.m c := by
    rw [hsp, sum_union hdj]
    have s2 : 2 * Sl2.card ≤ ∑ c ∈ Sl2, sc.ctx.m c := by
      calc 2 * Sl2.card = ∑ _c ∈ Sl2, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ Sl2, sc.ctx.m c := sum_le_sum fun c hc => hSl_m2 c (mem_filter.mp hc).1
    have s3 : 3 * Sl3.card ≤ ∑ c ∈ Sl3, sc.ctx.m c := by
      calc 3 * Sl3.card = ∑ _c ∈ Sl3, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ Sl3, sc.ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    omega
  have hsum_inS : 4 ≤ ∑ c ∈ sc.ctx.inS v, sc.ctx.m c := by
    calc 4 = ∑ _c ∈ sc.ctx.inS v, 2 := by rw [sum_const, smul_eq_mul]; omega
      _ ≤ ∑ c ∈ sc.ctx.inS v, sc.ctx.m c := sum_le_sum hinS_m2
  have hdj1 : Disjoint Sl (sc.ctx.inS v) := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.1 (mem_filter.mp h2).2
  have hdj2 : cstar ∉ Sl ∪ sc.ctx.inS v := fun h => by
    rcases mem_union.mp h with h1 | h2
    · have := (mem_filter.mp h1).2.2; omega
    · exact hcs_notS (mem_filter.mp h2).2
  have htot := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ (insert cstar (Sl ∪ sc.ctx.inS v)))
  rw [sum_insert hdj2, sum_union hdj1] at htot
  have hsm := sc.ctx.sum_m_eq; have hn3r := sc.ctx.hn3_rng
  have hmcs : sc.ctx.m cstar = 1 := by have := sc.ctx.m_ge1 cstar; omega
  have hwcs : sc.ctx.w cstar ≤ 4 := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m] at hmcs; omega
  obtain ⟨c', hc'm⟩ := card_pos.mp (by have := card_le_card_erase_add_one T cstar; omega : 0 < (T.erase cstar).card)
  have hc'ne : c' ≠ cstar := (mem_erase.mp hc'm).1
  have hw' : sc.ctx.w c' ≤ 4 := (hTw c' (mem_erase.mp hc'm).2).trans hwcs
  have hm' := hall_other_m2 c' hc'ne
  have := sc.ctx.hw_eq c'; dsimp only [Ctx6H2.m] at hm'; omega

end Sched6H2
end E19H2

namespace E19H2

namespace Sched6H2

variable (sc : Sched6H2)

/-- Helper: for `d2 v = 9`, 3 colors in `Slow(v, 2)`, and 2 distinct colors `c₁, c₂ ∉ S3`
    outside `inS v` with `6 ≤ w c₁, 6 ≤ w c₂`, we must have `n3 = 8`, `3 ≤ av v c₁`, `3 ≤ av v c₂`,
    and `w c₁ ≤ 7`, `w c₂ ≤ 7`. -/
lemma Slow2_3_two_w6_d9_bounds {v : Fin 13} (hd9 : sc.ctx.d2 v = 9)
    {S3 : Finset (Fin 6)} (hS3c : S3.card = 3)
    (hS3 : ∀ c ∈ S3, v ∉ sc.ctx.S c ∧ sc.ctx.av v c ≤ 2)
    {c₁ c₂ : Fin 6} (h12 : c₁ ≠ c₂) (hc1n : c₁ ∉ S3) (hc2n : c₂ ∉ S3)
    (hc1notS : v ∉ sc.ctx.S c₁) (hc2notS : v ∉ sc.ctx.S c₂)
    (hw1 : 6 ≤ sc.ctx.w c₁) (hw2 : 6 ≤ sc.ctx.w c₂) :
    sc.ctx.n3 = 8 ∧ 3 ≤ sc.ctx.av v c₁ ∧ 3 ≤ sc.ctx.av v c₂ ∧ sc.ctx.w c₁ ≤ 7 ∧ sc.ctx.w c₂ ≤ 7 := by
  have hd12 := sc.ctx.deg12 v; have hinSc := sc.ctx.inS_card v
  have hsm := sc.ctx.sum_m_eq; have hsw := sc.ctx.sum_w_eq; have hn3r := sc.ctx.hn3_rng
  have hS3_w7 : ∀ c ∈ S3, 7 ≤ sc.ctx.w c := fun c hc => by
    have := sc.ctx.av_ge_sub v c (hS3 c hc).1; have := (hS3 c hc).2; omega
  have hS3_m2 : ∀ c ∈ S3, 2 ≤ sc.ctx.m c := fun c hc => by
    have := hS3_w7 c hc; have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
  let S3_2 := S3.filter fun c => sc.ctx.m c ≤ 2
  let S3_3 := S3.filter fun c => 3 ≤ sc.ctx.m c
  have hm2_le1 : S3_2.card ≤ 1 := by
    by_contra h2
    obtain ⟨t2, ht2sub, ht2c⟩ := exists_subset_card_eq (by omega : 2 ≤ S3_2.card)
    obtain ⟨x₁, x₂, hx12, ht2eq⟩ := card_eq_two.mp ht2c
    have h1 := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_self _ _))
    have h2' := mem_filter.mp (ht2sub (ht2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    have hpair := sc.ctx.av_add_av_ge v hx12 (hS3 x₁ h1.1).1 (hS3 x₂ h2'.1).1
    have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
    have := (hS3 x₁ h1.1).2; have := (hS3 x₂ h2'.1).2; omega
  have hsp : S3 = S3_2 ∪ S3_3 := by
    ext c; simp only [S3_2, S3_3, mem_union, mem_filter]
    exact ⟨fun hc => by by_cases h : sc.ctx.m c ≤ 2; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, by omega⟩,
      fun h => by rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ <;> exact hc⟩
  have hdj : Disjoint S3_2 S3_3 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
  have hsum_S3 : 8 ≤ ∑ c ∈ S3, sc.ctx.m c := by
    rw [hsp, sum_union hdj]
    have s2 : 2 * S3_2.card ≤ ∑ c ∈ S3_2, sc.ctx.m c := by
      calc 2 * S3_2.card = ∑ _c ∈ S3_2, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_2, sc.ctx.m c := sum_le_sum fun c hc => hS3_m2 c (mem_filter.mp hc).1
    have s3 : 3 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.m c := by
      calc 3 * S3_3.card = ∑ _c ∈ S3_3, 3 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_3, sc.ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
    omega
  have hm1 : 2 ≤ sc.ctx.m c₁ := by have := sc.ctx.hw_eq c₁; dsimp only [Ctx6H2.m]; omega
  have hm2 : 2 ≤ sc.ctx.m c₂ := by have := sc.ctx.hw_eq c₂; dsimp only [Ctx6H2.m]; omega
  obtain ⟨c0, hc0eq⟩ := card_eq_one.mp (by omega : (sc.ctx.inS v).card = 1)
  have hc0m : c0 ∈ sc.ctx.inS v := hc0eq ▸ mem_singleton_self c0
  have hc0nS3 : c0 ∉ S3 := fun h => (hS3 c0 h).1 (mem_filter.mp hc0m).2
  have hc0n1 : c0 ≠ c₁ := fun h => hc1notS (h ▸ (mem_filter.mp hc0m).2)
  have hc0n2 : c0 ≠ c₂ := fun h => hc2notS (h ▸ (mem_filter.mp hc0m).2)
  have htotm := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ (insert c0 (insert c₁ (insert c₂ S3))))
  rw [sum_insert (by simp [hc0n1, hc0n2, hc0nS3]), sum_insert (by simp [h12, hc1n]), sum_insert hc2n] at htotm
  have hn8 : sc.ctx.n3 = 8 := by have := sc.ctx.m_ge1 c0; omega
  have hm0 : sc.ctx.m c0 = 1 := by have := sc.ctx.m_ge1 c0; omega
  have hm1_2 : sc.ctx.m c₁ = 2 := by omega
  have hm2_2 : sc.ctx.m c₂ = 2 := by omega
  have hS3_m_eq8 : ∑ c ∈ S3, sc.ctx.m c = 8 := by omega
  have hS3_2_eq1 : S3_2.card = 1 := by
    by_contra hne1
    have h0 : S3_2.card = 0 := by omega
    have h9 : 9 ≤ ∑ c ∈ S3, sc.ctx.m c := by
      rw [hsp, sum_union hdj]
      have s3 : 3 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.m c := by
        calc 3 * S3_3.card = ∑ _c ∈ S3_3, 3 := by simp [mul_comm]
          _ ≤ ∑ c ∈ S3_3, sc.ctx.m c := sum_le_sum fun c hc => (mem_filter.mp hc).2
      omega
    omega
  obtain ⟨x₂, hx2m⟩ := card_pos.mp (by omega : 0 < S3_2.card)
  have hx2S3 : x₂ ∈ S3 := (mem_filter.mp hx2m).1
  have hx2_m2 : sc.ctx.m x₂ ≤ 2 := (mem_filter.mp hx2m).2
  have hx2_ne1 : c₁ ≠ x₂ := fun h => hc1n (h ▸ hx2S3)
  have hx2_ne2 : c₂ ≠ x₂ := fun h => hc2n (h ▸ hx2S3)
  have hav1_ge3 : 3 ≤ sc.ctx.av v c₁ := by
    have hpair := sc.ctx.av_add_av_ge v hx2_ne1 hc1notS (hS3 x₂ hx2S3).1
    have hmul : sc.ctx.m c₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul hm1_2.le hx2_m2
    have := (hS3 x₂ hx2S3).2; omega
  have hav2_ge3 : 3 ≤ sc.ctx.av v c₂ := by
    have hpair := sc.ctx.av_add_av_ge v hx2_ne2 hc2notS (hS3 x₂ hx2S3).1
    have hmul : sc.ctx.m c₂ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul hm2_2.le hx2_m2
    have := (hS3 x₂ hx2S3).2; omega
  have ha0 : 1 ≤ sc.ctx.a c0 := sc.ctx.a_pos_of_d3_zero (by omega) (mem_filter.mp hc0m).2
  have hw0 : sc.ctx.w c0 = 4 := by have := sc.ctx.hw_eq c0; dsimp only [Ctx6H2.m] at hm0; omega
  have hS3_3_w10 : ∀ c ∈ S3_3, 10 ≤ sc.ctx.w c := fun c hc => by
    have hcS3 := (mem_filter.mp hc).1; have hmc3 := (mem_filter.mp hc).2
    have hbon := sc.ctx.av_ge_bonus_single v c c0 (hS3 c hcS3).1 (mem_filter.mp hc0m).2 hm0
    have hav := (hS3 c hcS3).2; have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c
    dsimp only [Ctx6H2.m] at hmc3; split_ifs at hbon <;> omega
  have hsum_wS3 : 27 ≤ ∑ c ∈ S3, sc.ctx.w c := by
    rw [hsp, sum_union hdj]
    have s2 : 7 * S3_2.card ≤ ∑ c ∈ S3_2, sc.ctx.w c := by
      calc 7 * S3_2.card = ∑ _c ∈ S3_2, 7 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_2, sc.ctx.w c := sum_le_sum fun c hc => hS3_w7 c (mem_filter.mp hc).1
    have s3 : 10 * S3_3.card ≤ ∑ c ∈ S3_3, sc.ctx.w c := by
      calc 10 * S3_3.card = ∑ _c ∈ S3_3, 10 := by simp [mul_comm]
        _ ≤ ∑ c ∈ S3_3, sc.ctx.w c := sum_le_sum hS3_3_w10
    omega
  have htotw := sum_le_sum_of_subset (f := sc.ctx.w) (subset_univ (insert c0 (insert c₁ (insert c₂ S3))))
  rw [sum_insert (by simp [hc0n1, hc0n2, hc0nS3]), sum_insert (by simp [h12, hc1n]), sum_insert hc2n] at htotw
  exact ⟨hn8, hav1_ge3, hav2_ge3, by omega, by omega⟩

end Sched6H2
end E19H2

namespace E19H2

/-- Exact single-edge fixed-color precover builder: places `e0 = {u, w}` into `N0 cstar` FIRST,
    and peels the remaining colors `c ≠ cstar` using the exact availability condition where `e0`
    only deducts `1` from `av v c` when `v ∈ e0` AND `Disjoint e0 (S c)`. -/
lemma build_precover_fixed_edge (L : Finset Block13)
    {k : ℕ} (S : Fin k → Block13) (cstar : Fin k)
    (u w : Fin 13) (huw : u ≠ w)
    (he0L2 : ({u, w} : Block13) ∈ L.filter fun e => e.card = 2)
    (huS : u ∉ S cstar) (hwS : w ∉ S cstar)
    (A : Fin k → Block13) (hAcs : A cstar = ∅)
    (need_free : Fin 13 → ℕ)
    (hneed_le : ∀ v : Fin 13, need_free v ≤ (univ.filter fun c : Fin k => v ∈ A c).card)
    (hno_core : ∀ R : Finset (Fin k), R.Nonempty → cstar ∉ R →
      ∃ c ∈ R, ∀ b : ℕ, 1 ≤ b → b ≤ (A c).card →
        ((A c).filter fun v =>
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + 1 <
          (R.filter fun c' => v ∈ A c').card +
          (if v ∈ ({u, w} : Block13) ∧ Disjoint ({u, w} : Block13) (S c) then 1 else 0) + b).card < b) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      ({u, w} : Block13) ∈ N0 cstar ∧
      (∀ v : Fin 13, need_free v + (if v ∈ ({u, w} : Block13) then 1 else 0) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  let e0 : Block13 := {u, w}
  let L2 := L.filter fun e => e.card = 2
  let CanLast : Finset (Fin k) → Fin k → Prop := fun R c =>
    c ≠ cstar ∧ ∀ b : ℕ, 1 ≤ b → b ≤ (A c).card →
      ((A c).filter fun v =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + 1 <
        (R.filter fun c' => v ∈ A c').card +
        (if v ∈ e0 ∧ Disjoint e0 (S c) then 1 else 0) + b).card < b
  obtain ⟨R, m, cols, hcols_inj, hcols_out, hR_disj_cov, hR_stuck, hstep_cl⟩ :=
    exists_peel_order_to_core CanLast
  have hR_eq : R = {cstar} := by
    have hcsR : cstar ∈ R := by
      by_contra hnot
      obtain ⟨t, ht⟩ := hR_disj_cov cstar hnot
      exact (hstep_cl t).1 ht
    by_contra hne
    have hR'ne : (R.erase cstar).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro hemp
      apply hne; ext c; simp only [mem_singleton]
      exact ⟨fun hc => by by_contra hcne; exact notMem_empty c (hemp ▸ mem_erase.mpr ⟨hcne, hc⟩),
        fun h => h ▸ hcsR⟩
    obtain ⟨c, hcR', hcl⟩ := hno_core (R.erase cstar) hR'ne (notMem_erase _ _)
    have hne_cs : c ≠ cstar := (mem_erase.mp hcR').1
    have hcR : c ∈ R := (mem_erase.mp hcR').2
    apply hR_stuck c hcR
    refine ⟨hne_cs, fun b hb1 hble => ?_⟩
    have hfilt_eq : ∀ v, (R.filter fun c' => v ∈ A c') = (R.erase cstar).filter fun c' => v ∈ A c' := fun v => by
      ext c'; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨fun h => by subst h; rw [hAcs] at h2; exact notMem_empty v h2, h1⟩, h2⟩,
        fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hcl' := hcl b hb1 hble
    convert hcl' using 2; ext v; simp only [mem_filter, hfilt_eq v, e0]
  subst hR_eq
  let need (v : Fin 13) : ℕ := need_free v + (if v ∈ e0 then 1 else 0)
  have hcs_not_col : ∀ t : Fin m, cols t ≠ cstar := fun t => (hstep_cl t).1
  have hneed_tot : ∀ v : Fin 13, need v ≤
      (if v ∈ e0 then 1 else 0) + (univ.filter fun t : Fin m => v ∈ A (cols t)).card := fun v => by
    have hcov : (univ.filter fun c : Fin k => v ∈ A c).card ≤
        (univ.filter fun t : Fin m => v ∈ A (cols t)).card := by
      have himg : (univ.filter fun c : Fin k => v ∈ A c) ⊆
          (univ.filter fun t : Fin m => v ∈ A (cols t)).image cols := by
        intro c hc
        have hne : c ≠ cstar := fun h => by subst h; have h2 := (mem_filter.mp hc).2; rw [hAcs] at h2; exact notMem_empty v h2
        obtain ⟨t, rfl⟩ := hR_disj_cov c (fun h => hne (mem_singleton.mp h))
        exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ t, (mem_filter.mp hc).2⟩, rfl⟩
      exact (card_le_card himg).trans (card_image_of_injOn (fun t₁ _ t₂ _ h => hcols_inj h)).le
    have := hneed_le v; dsimp only [need]; omega
  let baseE : Finset Block13 := {e0}
  have he0_disjS : Disjoint e0 (S cstar) := disjoint_left.mpr fun z hz hzS => by
    rcases mem_insert.mp hz with rfl | hz'; exact huS hzS; rw [mem_singleton.mp hz'] at hzS; exact hwS hzS
  have hbase_cov : ∀ v : Fin 13,
      (if v ∈ e0 then 1 else 0) ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ baseE).card := fun v => by
    split_ifs with hv
    · exact card_pos.mpr ⟨e0, mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0L2).1, (mem_filter.mp he0L2).2, hv⟩, mem_singleton_self e0⟩⟩
    · exact Nat.zero_le _
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A (cols t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + ((univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A (cols t')).card +
          (if f i ∈ e0 ∧ Disjoint e0 (S (cols t)) then 1 else 0)) ≤
        ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t
    let Rt : Finset (Fin k) := insert cstar ((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols)
    have hcl := (hstep_cl t).2
    have hscore_eq : ∀ v : Fin 13,
        (Rt.filter fun c' => v ∈ A c').card =
        (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A (cols t')).card +
        (if v ∈ A (cols t) then 1 else 0) := fun v => by
      have hRt_eq : Rt.filter (fun c' => v ∈ A c') =
          ((univ.filter fun t' : Fin m => t'.1 ≤ t.1 ∧ v ∈ A (cols t')).image cols) := by
        ext c; simp only [Rt, mem_filter, mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨rfl | ⟨t', ht', rfl⟩, hv⟩
          · rw [hAcs] at hv; exact absurd hv (notMem_empty v)
          · exact ⟨t', ⟨ht', hv⟩, rfl⟩
        · rintro ⟨t', ⟨ht', hv⟩, rfl⟩; exact ⟨Or.inr ⟨t', ht', rfl⟩, hv⟩
      rw [hRt_eq, card_image_of_injOn (fun t₁ _ t₂ _ h => hcols_inj h)]
      have hlt_split : (univ.filter fun t' : Fin m => t'.1 ≤ t.1 ∧ v ∈ A (cols t')) =
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A (cols t')) ∪
          (if v ∈ A (cols t) then {t} else ∅) := by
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
      · split_ifs <;> simp
      · split_ifs with hv
        · rw [disjoint_singleton_right]; intro h; have := (mem_filter.mp h).2.1; omega
        · exact disjoint_empty_right _
    let score : Fin 13 → ℕ := fun v =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card -
      ((univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ A (cols t')).card +
       (if v ∈ e0 ∧ Disjoint e0 (S (cols t)) then 1 else 0))
    have hhall : ∀ b : ℕ, ((A (cols t)).filter fun v => score v ≤ b).card ≤ b := fun b => by
      by_cases hble : b + 1 ≤ (A (cols t)).card
      · have hcl' := hcl (b + 1) (by omega) hble
        have hsub : ((A (cols t)).filter fun v => score v ≤ b) ⊆
            ((A (cols t)).filter fun v =>
              ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card + 1 <
              (Rt.filter fun c' => v ∈ A c').card + (if v ∈ e0 ∧ Disjoint e0 (S (cols t)) then 1 else 0) + (b + 1)) := by
          intro v hv
          obtain ⟨hvA, hsc⟩ := mem_filter.mp hv
          refine mem_filter.mpr ⟨hvA, ?_⟩
          have hse := hscore_eq v; rw [if_pos hvA] at hse
          dsimp only [score] at hsc; omega
        have := (card_le_card hsub).trans_lt hcl'; omega
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
    obtain ⟨r, f, hfinj, hfimg, hsc⟩ := exists_staircase_enum (A (cols t)) score hhall
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hi := hsc i; dsimp only [score] at hi; omega
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i : Fin s, Disjoint (M i) baseE) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A (cols t')).card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (baseE ∪ univ.biUnion M)).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset Block13 := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else if c = cstar then {e0} else ∅
    have hN0_col : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]; exact congrArg M (hcols_inj hex.choose_spec)
    have hN0_cs : N0 cstar = {e0} := by
      have hnot : ¬ ∃ i : Fin m, cols i = cstar := by rintro ⟨i, hi⟩; exact hcs_not_col i hi
      simp [N0, hnot]
    have hbi_eq : univ.biUnion N0 = baseE ∪ univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, baseE]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex hcs
        · exact Or.inr ⟨hex.choose, hc⟩
        · exact Or.inl hc
        · exact absurd hc (notMem_empty e)
      · rintro (he0 | ⟨i, hi⟩)
        · exact ⟨cstar, by rw [hN0_cs]; exact he0⟩
        · exact ⟨cols i, by rw [hN0_col i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex hcs
      · exact hsub hex.choose
      · exact singleton_subset_iff.mpr he0L2
      · exact empty_subset _
    · intro c e₁ h1 e₂ h2 hne; dsimp only [N0] at h1 h2; split_ifs at h1 h2 with hex hcs
      · exact hmatch hex.choose e₁ h1 e₂ h2 hne
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
      · exact absurd h1 (notMem_empty _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex hcs
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · subst hcs; rw [mem_singleton.mp he]; exact he0_disjS
      · exact absurd he (notMem_empty _)
    · intro c₁ c₂ hne; dsimp only [N0]
      by_cases h1 : ∃ i : Fin m, cols i = c₁ <;> by_cases h2 : ∃ i : Fin m, cols i = c₂
      · simp only [dif_pos h1, dif_pos h2]
        exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · simp only [dif_pos h1, dif_neg h2]; split_ifs
        · exact hdisjB h1.choose
        · exact disjoint_empty_right _
      · simp only [dif_neg h1, dif_pos h2]; split_ifs
        · exact (hdisjB h2.choose).symm
        · exact disjoint_empty_left _
      · simp only [dif_neg h1, dif_neg h2]; split_ifs with ha hb
        · exact absurd (ha.trans hb.symm) hne
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
    · rw [hN0_cs]; exact mem_singleton_self e0
    · intro v; rw [hbi_eq]
      have h0 : (univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A (cols t')).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A (cols t')) =
        (univ.filter fun t' : Fin m => v ∈ A (cols t')) := by ext t'; simp
    have hbi0 : (univ : Finset (Fin 0)).biUnion (Fin.elim0 : Fin 0 → Finset Block13) = ∅ := by simp
    rw [hfilt, hbi0, union_empty]
    have h1 := hneed_tot v; have h2 := hbase_cov v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset Block13 := baseE ∪ univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A (cols t')).card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    obtain ⟨r, f, hfinj, hAeq, hdeg⟩ := hstair t
    let active : Finset (Fin r) := univ.filter fun i => mdegPrev (f i) < need (f i) - fut (f i)
    have hEdeg_ge : ∀ v : Fin 13,
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))).card -
        (mdegPrev v - (if v ∈ e0 ∧ ¬ Disjoint e0 (S (cols t)) then 1 else 0)) ≤
        (Eavail.filter fun e => v ∈ e).card := fun v => by
      let Av := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      let Uv := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      have hsub_sdiff : Av \ Uv ⊆ Eavail.filter fun e => v ∈ e := fun e he => by
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨heLv, heDisj⟩ := mem_filter.mp heA
        obtain ⟨heL, he2, hve⟩ := mem_filter.mp heLv
        have henotUsed : e ∉ usedE := fun h => henotU (mem_inter.mpr ⟨heLv, h⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, he2⟩, henotUsed⟩, heDisj⟩, hve⟩
      have h1 : Av.card - (Av ∩ Uv).card ≤ (Av \ Uv).card := by
        have := card_sdiff_add_card_inter Av Uv; omega
      have h2 : (Av ∩ Uv).card ≤ Uv.card - (if v ∈ e0 ∧ ¬ Disjoint e0 (S (cols t)) then 1 else 0) := by
        split_ifs with h
        · have he0Uv : e0 ∈ Uv := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he0L2).1, (mem_filter.mp he0L2).2, h.1⟩,
            mem_union_left _ (mem_singleton_self e0)⟩
          have hsub' : Av ∩ Uv ⊆ Uv.erase e0 := fun e he =>
            mem_erase.mpr ⟨fun hEq => h.2 (hEq ▸ (mem_filter.mp (mem_inter.mp he).1).2), (mem_inter.mp he).2⟩
          exact (card_le_card hsub').trans (by rw [card_erase_of_mem he0Uv])
        · exact card_le_card (inter_subset_right)
      exact (Nat.sub_le_sub_left h2 Av.card).trans (h1.trans (card_le_card hsub_sdiff))
    let r' := active.card
    let emb : Fin r' ↪o Fin r := active.orderEmbOfFin rfl
    let g : Fin r' → Fin 13 := fun j => f (emb j)
    have hginj : Function.Injective g := fun j₁ j₂ h => emb.injective (hfinj h)
    have hj_le_emb : ∀ j : Fin r', j.1 ≤ (emb j).1 := fun j => by
      have hsub_lt : (univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1) ⊆ Finset.range (emb j).1 := by
        intro n hn; obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr (emb.strictMono (mem_filter.mp hx).2)
      have hcard_l : ((univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1)).card = j.1 := by
        rw [card_image_of_injective _ (fun x y h => emb.injective (Fin.ext h))]
        have : (univ.filter fun x : Fin r' => x.1 < j.1).image Fin.val = Finset.range j.1 := by
          ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          exact ⟨fun ⟨x, hx, hxn⟩ => hxn ▸ hx, fun hn => ⟨⟨n, lt_trans hn j.2⟩, hn, rfl⟩⟩
        rw [← card_image_of_injective _ Fin.val_injective, this, card_range]
      have := card_le_card hsub_lt; rw [hcard_l, card_range] at this; exact this
    have hgdeg : ∀ j : Fin r', j.1 + 1 ≤ (Eavail.filter fun e => g j ∈ e).card := fun j => by
      let i : Fin r := emb j
      have hi_act : i ∈ active := orderEmbOfFin_mem active rfl j
      have hmdeg_lt : mdegPrev (f i) < need (f i) - fut (f i) := (mem_filter.mp hi_act).2
      have hfi_mem : f i ∈ A (cols t) := hAeq ▸ mem_image_of_mem f (mem_univ i)
      have hpart_t : (univ.filter fun t' : Fin m => f i ∈ A (cols t')).card =
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A (cols t')).card + 1 + fut (f i) := by
        let F := univ.filter fun t' : Fin m => f i ∈ A (cols t')
        let Flt := univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ A (cols t')
        let Fgt := univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A (cols t')
        have hu : F = Flt ∪ insert t Fgt := by
          ext t'; simp only [F, Flt, Fgt, mem_filter, mem_univ, true_and, mem_union, mem_insert]
          constructor
          · intro h; rcases lt_trichotomy t'.1 t.1 with hlt | heq | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr (Or.inl (Fin.ext heq))
            · exact Or.inr (Or.inr ⟨hgt, h⟩)
          · rintro (⟨_, h⟩ | rfl | ⟨_, h⟩); exact h; exact hfi_mem; exact h
        have hd1 : Disjoint Flt (insert t Fgt) := disjoint_left.mpr fun t' h1 h2 => by
          have hlt := (mem_filter.mp h1).2.1
          rcases mem_insert.mp h2 with rfl | hgt; exact lt_irrefl _ hlt
          exact lt_asymm hlt (mem_filter.mp hgt).2.1
        have htnot : t ∉ Fgt := fun h => lt_irrefl _ (mem_filter.mp h).2.1
        have hc := congrArg Finset.card hu
        rw [card_union_of_disjoint hd1, card_insert_of_notMem htnot] at hc
        change F.card = Flt.card + 1 + Fgt.card; omega
      have hneed_fi := hneed_tot (f i)
      have hdeg_i := hdeg i
      have hEg := hEdeg_ge (f i)
      have hj_le := hj_le_emb j
      have hbase_fi := hbase_cov (f i)
      have hmdeg_ge : (if f i ∈ e0 then 1 else 0) ≤ mdegPrev (f i) :=
        hbase_fi.trans (card_le_card (inter_subset_inter_left subset_union_left))
      change j.1 + 1 ≤ (Eavail.filter fun e => f i ∈ e).card
      by_cases hfe0 : f i ∈ e0 <;> by_cases hdj : Disjoint e0 (S (cols t)) <;> simp only [hfe0, hdj, and_true, and_false, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hneed_fi hdeg_i hEg hmdeg_ge <;> omega
    obtain ⟨Mt, hMt_sub, hMt_match, hMt_cov⟩ := staircase_matching Eavail hEavail2 r' g hginj hgdeg
    let M' : Fin (s + 1) → Finset Block13 := fun j =>
      if h : j.1 < s then M ⟨j.1, h⟩ else Mt
    have hM'_lt : ∀ (j : Fin (s + 1)) (hj : j.1 < s), M' j = M ⟨j.1, hj⟩ := fun j hj => dif_pos hj
    have hM'_last : M' ⟨s, Nat.lt_succ_self s⟩ = Mt := dif_neg (lt_irrefl s)
    have hbi_eq' : (univ : Finset (Fin (s + 1))).biUnion M' = (univ : Finset (Fin s)).biUnion M ∪ Mt := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨j, hj⟩; by_cases hlt : j.1 < s
        · rw [hM'_lt j hlt] at hj; exact Or.inl ⟨⟨j.1, hlt⟩, hj⟩
        · have hj_eq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
          rw [hj_eq, hM'_last] at hj; exact Or.inr hj
      · rintro (⟨j, hj⟩ | he)
        · exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, by rw [hM'_lt _ j.2]; exact hj⟩
        · exact ⟨⟨s, Nat.lt_succ_self s⟩, by rw [hM'_last]; exact he⟩
    have hMt_disj_used : Disjoint Mt usedE := disjoint_left.mpr fun e he hU =>
      (mem_sdiff.mp (mem_filter.mp (hMt_sub he)).1).2 hU
    refine ⟨M', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; by_cases hlt : j.1 < s
      · rw [hM'_lt j hlt]; exact hsub ⟨j.1, hlt⟩
      · have hj_eq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq, hM'_last]; exact fun e he => (mem_sdiff.mp (mem_filter.mp (hMt_sub he)).1).1
    · intro j; by_cases hlt : j.1 < s
      · rw [hM'_lt j hlt]; exact hmatch ⟨j.1, hlt⟩
      · have hj_eq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq, hM'_last]; exact hMt_match
    · intro j e he; by_cases hlt : j.1 < s
      · rw [hM'_lt j hlt] at he; exact hdisjS ⟨j.1, hlt⟩ e he
      · have hj_eq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq, hM'_last] at he
        have hcol_eq : cols ⟨j.1, lt_of_lt_of_le j.2 hsm⟩ = cols t := congrArg cols (Fin.ext (by dsimp only [t]; omega))
        rw [hcol_eq]; exact (mem_filter.mp (hMt_sub he)).2
    · intro j; by_cases hlt : j.1 < s
      · rw [hM'_lt j hlt]; exact hdisjB ⟨j.1, hlt⟩
      · have hj_eq : j = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq, hM'_last]; exact hMt_disj_used.mono_right subset_union_left
    · intro j₁ j₂ hne
      by_cases h1 : j₁.1 < s <;> by_cases h2 : j₂.1 < s
      · rw [hM'_lt j₁ h1, hM'_lt j₂ h2]; exact hpdisj ⟨j₁.1, h1⟩ ⟨j₂.1, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · have hj2 : j₂ = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [hM'_lt j₁ h1, hj2, hM'_last]
        exact hMt_disj_used.symm.mono_left (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨⟨j₁.1, h1⟩, mem_univ _, he⟩))
      · have hj1 : j₁ = ⟨s, Nat.lt_succ_self s⟩ := Fin.ext (by dsimp only; omega)
        rw [hj1, hM'_last, hM'_lt j₂ h2]
        exact hMt_disj_used.mono_right (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨⟨j₂.1, h2⟩, mem_univ _, he⟩))
      · exact absurd (Fin.ext (by omega)) hne
    · intro v
      rw [hbi_eq', ← union_assoc]
      have hge_s : (univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A (cols t')).card =
          fut v + (if v ∈ A (cols t) then 1 else 0) := by
        have hu : (univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A (cols t')) =
            (univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A (cols t')) ∪ (if v ∈ A (cols t) then {t} else ∅) := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union, t]
          split_ifs with hv
          · simp only [mem_singleton]; constructor
            · rintro ⟨hle, hvt'⟩; by_cases heq : t'.1 = s; exact Or.inr (Fin.ext heq); exact Or.inl ⟨by omega, hvt'⟩
            · rintro (⟨hlt, hvt'⟩ | rfl); exact ⟨by omega, hvt'⟩; exact ⟨le_rfl, hv⟩
          · simp only [notMem_empty, or_false]; constructor
            · rintro ⟨hle, hvt'⟩; have hne : t'.1 ≠ s := fun h => hv (by have : t' = ⟨s, hsm⟩ := Fin.ext h; exact this ▸ hvt'); exact ⟨by omega, hvt'⟩
            · rintro ⟨hlt, hvt'⟩; exact ⟨by omega, hvt'⟩
        rw [hu, card_union_of_disjoint]
        · split_ifs <;> simp [fut]
        · split_ifs with hv
          · rw [disjoint_singleton_right]; intro h; have := (mem_filter.mp h).2.1; omega
          · exact disjoint_empty_right _
      have hcov_v := hcov v; rw [hge_s] at hcov_v
      have hnew_ge : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mt)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A (cols t)
      · rw [if_pos hvA] at hcov_v
        by_cases hlt : mdegPrev v < need v - fut v
        · have hv_img : v ∈ univ.image f := hAeq ▸ hvA
          obtain ⟨i, _, rfl⟩ := mem_image.mp hv_img
          have hi_act : i ∈ active := mem_filter.mpr ⟨mem_univ i, hlt⟩
          have hex_j : ∃ j : Fin r', emb j = i := by
            have hi_rng : i ∈ Set.range emb := by rw [range_orderEmbOfFin active rfl]; exact hi_act
            exact hi_rng
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMt, hve⟩ := hMt_cov j
          rw [show g j = f i from congrArg f hj] at hve
          have heL2 := (mem_sdiff.mp (mem_filter.mp (hMt_sub heMt)).1).1
          have henotU := (mem_sdiff.mp (mem_filter.mp (hMt_sub heMt)).1).2
          have hinc : mdegPrev (f i) + 1 ≤ ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mt)).card := by
            have hsub' : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
                (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mt) := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'
              · exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩, mem_union_right _ heMt⟩
              · exact mem_inter.mpr ⟨(mem_inter.mp hx').1, mem_union_left _ (mem_inter.mp hx').2⟩
            have he_not : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h => henotU (mem_inter.mp h).2
            have := card_le_card hsub'; rw [card_insert_of_notMem he_not] at this; exact this
          change need (f i) - fut (f i) ≤ _ at *; dsimp only [mdegPrev, usedE] at *; omega
        · change need v - fut v ≤ _ at *; dsimp only [mdegPrev, usedE] at *; omega
      · rw [if_neg hvA, add_zero] at hcov_v
        change need v - fut v ≤ _ at *; dsimp only [mdegPrev, usedE] at *; omega

end E19H2

namespace E19H2

namespace Sched6H2

variable (sc : Sched6H2)

set_option maxHeartbeats 1200000 in
/-- In `3B` (`|P| = 3`, `tot_share = 0`), `d2 v₂ = 9` forces `n3 = 7` (cannot have `d2 = (9, 9, 9), n3 = 8`). -/
lemma no_d2_999_n8_of_3B {v₀ v₁ v₂ : Fin 13} (hPeq : sc.ctx.P = {v₀, v₁, v₂})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hd01 : sc.ctx.d2 v₁ ≤ sc.ctx.d2 v₀) (hd12 : sc.ctx.d2 v₂ ≤ sc.ctx.d2 v₁)
    (hsh0 : ∀ x ∈ sc.ctx.P, ∀ y ∈ sc.ctx.P, x ≠ y → ({x, y} : Block13) ∈ sc.ctx.L2)
    (hd2_9 : sc.ctx.d2 v₂ = 9) : sc.ctx.n3 = 7 := by
  have hn3r := sc.ctx.hn3_rng
  by_contra hne7
  have hn8 : sc.ctx.n3 = 8 := by omega
  have hP0 : v₀ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP1 : v₁ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP2 : v₂ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP3 : sc.ctx.P.card = 3 := by rw [hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hpair := pair_eq_S_out sc.ctx.L sc.ctx.hsize sc.ctx.hlin sc.ctx.hcov sc.ctx.hb4 sc.ctx.hn4 sc.ctx.P
  dsimp only at hpair
  have hsumP : ∑ v ∈ sc.ctx.P, (sc.ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      sc.ctx.d2 v₀ + sc.ctx.d2 v₁ + sc.ctx.d2 v₂ := by
    rw [hPeq, sum_insert (by simp [h01, h02]), sum_pair h12]; dsimp only [Ctx6H2.d2]; omega
  have hnon0 : (sc.ctx.P.offDiag.filter fun p => ({p.1, p.2} : Block13) ∉ sc.ctx.L.filter fun e => e.card = 2).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]; intro p hp; simp only [not_not]
    exact hsh0 p.1 (mem_offDiag.mp hp).1 p.2 (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2
  rw [hsumP, hnon0, hP3, ← sc.ctx.hn3_def] at hpair
  change 2 * (sc.ctx.d2 v₀ + sc.ctx.d2 v₁ + sc.ctx.d2 v₂) + 0 +
    2 * (sc.ctx.L2.filter fun e => Disjoint e sc.ctx.P).card = 3 * (3 - 1) + (96 - 6 * sc.ctx.n3) at hpair
  have hd0_9 : sc.ctx.d2 v₀ = 9 := by omega
  have hd1_9 : sc.ctx.d2 v₁ = 9 := by omega
  have hSout0 : (sc.ctx.L2.filter fun e => Disjoint e sc.ctx.P).card = 0 := by omega
  have hPd2_9 : ∀ v ∈ sc.ctx.P, sc.ctx.d2 v = 9 := fun v hv => by
    have hv3 : v ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ hv; simp only [mem_insert, mem_singleton] at hv3
    rcases hv3 with rfl | rfl | rfl <;> omega
  have hPd4_1 : ∀ v ∈ sc.ctx.P, sc.ctx.d4 v = 1 ∧ sc.ctx.d3 v = 0 := fun v hv => by
    have := hPd2_9 v hv; have := sc.ctx.deg12 v; omega
  let a (u : Fin 13) : ℕ := (sc.ctx.P.filter fun v => ({v, u} : Block13) ∉ sc.ctx.L2).card
  have hd2_add_a : ∀ u ∈ sc.ctx.Pᶜ, sc.ctx.d2 u + a u = 3 := fun u hu => by
    have hu_nP : u ∉ sc.ctx.P := mem_compl.mp hu
    have hd2_eq : sc.ctx.d2 u = (sc.ctx.P.filter fun v => ({v, u} : Block13) ∈ sc.ctx.L2).card := by
      dsimp only [Ctx6H2.d2]
      refine card_bij (fun e he => (e.erase u).min' (by
        have he2 := (mem_filter.mp he).2.1; have hue := (mem_filter.mp he).2.2
        rw [← card_pos, card_erase_of_mem hue, he2]; omega)) ?_ ?_ ?_
      · intro e he
        obtain ⟨heL, he2, hue⟩ := mem_filter.mp he
        have heL2 : e ∈ sc.ctx.L2 := mem_filter.mpr ⟨heL, he2⟩
        have hndj : ¬ Disjoint e sc.ctx.P := fun hdj => by
          have : 1 ≤ (sc.ctx.L2.filter fun e => Disjoint e sc.ctx.P).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL2, hdj⟩⟩
          omega
        rw [not_disjoint_iff] at hndj; obtain ⟨v, hve, hvP⟩ := hndj
        have hvu : v ≠ u := fun h => hu_nP (h ▸ hvP)
        have her : e.erase u = {v} := eq_singleton_iff_unique_mem.mpr ⟨mem_erase.mpr ⟨hvu, hve⟩, fun w hw => by
          have h1 : ({v, u} : Block13) ⊆ e := insert_subset hve (singleton_subset_iff.mpr hue)
          have h2 : e = {v, u} := (eq_of_subset_of_card_le h1 (by rw [card_pair hvu, he2])).symm
          have hwe := (mem_erase.mp hw).2; rw [h2] at hwe
          rcases mem_insert.mp hwe with rfl | hw'
          · rfl
          · exact absurd (mem_singleton.mp hw') (mem_erase.mp hw).1⟩
        have hmin_eq : (e.erase u).min' (by rw [her]; exact singleton_nonempty v) = v := by simp [her]
        rw [show (e.erase u).min' (by
          have he2 := (mem_filter.mp he).2.1; have hue := (mem_filter.mp he).2.2
          rw [← card_pos, card_erase_of_mem hue, he2]; omega) = v from hmin_eq]
        refine mem_filter.mpr ⟨hvP, ?_⟩
        have heq : ({v, u} : Block13) = e := eq_of_subset_of_card_le (insert_subset hve (singleton_subset_iff.mpr hue)) (by rw [card_pair hvu, he2])
        rw [heq]; exact heL2
      · intro e₁ h1 e₂ h2 hmin
        have hne1 : (e₁.erase u).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_filter.mp h1).2.2, (mem_filter.mp h1).2.1]; omega
        have hne2 : (e₂.erase u).Nonempty := by
          rw [← card_pos, card_erase_of_mem (mem_filter.mp h2).2.2, (mem_filter.mp h2).2.1]; omega
        have h1m := min'_mem (e₁.erase u) hne1; have h2m := min'_mem (e₂.erase u) hne2
        rw [hmin] at h1m
        have hvne : (e₂.erase u).min' hne2 ≠ u := (mem_erase.mp h2m).1
        have hsub1 : ({(e₂.erase u).min' hne2, u} : Block13) ⊆ e₁ := insert_subset (mem_erase.mp h1m).2 (singleton_subset_iff.mpr (mem_filter.mp h1).2.2)
        have hsub2 : ({(e₂.erase u).min' hne2, u} : Block13) ⊆ e₂ := insert_subset (mem_erase.mp h2m).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2.2)
        have he1 := eq_of_subset_of_card_le hsub1 (by rw [card_pair hvne, (mem_filter.mp h1).2.1])
        have he2 := eq_of_subset_of_card_le hsub2 (by rw [card_pair hvne, (mem_filter.mp h2).2.1])
        exact he1.symm.trans he2
      · intro v hv
        obtain ⟨hvP, heL2⟩ := mem_filter.mp hv
        have hvu : v ≠ u := fun h => hu_nP (h ▸ hvP)
        refine ⟨{v, u}, mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, by simp⟩, ?_⟩
        have her : ({v, u} : Block13).erase u = {v} := by
          ext w; simp only [mem_erase, mem_insert, mem_singleton]; exact ⟨fun ⟨hne, h⟩ => h.resolve_right hne, fun h => ⟨h ▸ hvu, Or.inl h⟩⟩
        simp [her]
    rw [hd2_eq, ← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hu_eq : (sc.ctx.P.filter fun v => ({v, u} : Block13) ∈ sc.ctx.L2) ∪
        (sc.ctx.P.filter fun v => ({v, u} : Block13) ∉ sc.ctx.L2) = sc.ctx.P := by
      ext v; simp only [mem_union, mem_filter]; tauto
    rw [hu_eq, hP3]
  have ha_le_d4 : ∀ u ∈ sc.ctx.Pᶜ, a u ≤ sc.ctx.d4 u := fun u hu => by
    have hu_nP : u ∉ sc.ctx.P := mem_compl.mp hu
    dsimp only [a, Ctx6H2.d4]
    have hcov_u : ∀ v ∈ sc.ctx.P.filter (fun v => ({v, u} : Block13) ∉ sc.ctx.L2),
        ∃ b ∈ sc.ctx.L, b.card = 4 ∧ v ∈ b ∧ u ∈ b := fun v hv => by
      have hvP := (mem_filter.mp hv).1; have hnotL2 := (mem_filter.mp hv).2
      have hvu : v ≠ u := fun h => hu_nP (h ▸ hvP)
      obtain ⟨b, hbL, hvb, hub⟩ := sc.ctx.hcov v u hvu
      have hb2 := sc.ctx.hsize b hbL; have hb4 := sc.ctx.hb4 b hbL
      have hne2 : b.card ≠ 2 := fun h2 => by
        have heq : ({v, u} : Block13) = b := eq_of_subset_of_card_le (insert_subset hvb (singleton_subset_iff.mpr hub)) (by rw [card_pair hvu, h2])
        exact hnotL2 (mem_filter.mpr ⟨heq ▸ hbL, heq ▸ h2⟩)
      have hne3 : b.card ≠ 3 := fun h3 => by
        have hpos : 1 ≤ sc.ctx.d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h3, hvb⟩⟩
        have := (hPd4_1 v hvP).2; omega
      exact ⟨b, hbL, by omega, hvb, hub⟩
    refine card_le_card_of_injOn (fun v => if h : v ∈ sc.ctx.P.filter (fun v => ({v, u} : Block13) ∉ sc.ctx.L2) then (hcov_u v h).choose else ∅) ?_ ?_
    · intro v hv; have hv' : v ∈ sc.ctx.P.filter (fun v => ({v, u} : Block13) ∉ sc.ctx.L2) := mem_coe.mp hv
      simp only [dif_pos hv']
      have hspec := (hcov_u v hv').choose_spec
      exact mem_coe.mpr (mem_filter.mpr ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩)
    · intro v₁ h1 v₂ h2 heq
      have h1' : v₁ ∈ sc.ctx.P.filter (fun v => ({v, u} : Block13) ∉ sc.ctx.L2) := mem_coe.mp h1
      have h2' : v₂ ∈ sc.ctx.P.filter (fun v => ({v, u} : Block13) ∉ sc.ctx.L2) := mem_coe.mp h2
      simp only [dif_pos h1', dif_pos h2'] at heq
      by_contra hne
      have h1s := (hcov_u v₁ h1').choose_spec; have h2s := (hcov_u v₂ h2').choose_spec
      rw [← heq] at h2s
      have heL2 := hsh0 v₁ (mem_filter.mp h1').1 v₂ (mem_filter.mp h2').1 hne
      have hne_b : ({v₁, v₂} : Block13) ≠ (hcov_u v₁ h1').choose := fun h => by
        have := congrArg Finset.card h; rw [card_pair hne, h1s.2.1] at this; omega
      have hcap := sc.ctx.hlin {v₁, v₂} (mem_filter.mp heL2).1 _ h1s.1 hne_b
      have hsub : ({v₁, v₂} : Block13) ⊆ ({v₁, v₂} : Block13) ∩ (hcov_u v₁ h1').choose := fun x hx =>
        mem_inter.mpr ⟨hx, by rcases mem_insert.mp hx with rfl | hx'; exact h1s.2.2.1; rw [mem_singleton.mp hx']; exact h2s.2.2.1⟩
      have := (by rw [card_pair hne] : 2 = ({v₁, v₂} : Block13).card).trans_le (card_le_card hsub); omega
  have ha_lt_d4 : ∀ u ∈ sc.ctx.Pᶜ, a u + 1 ≤ sc.ctx.d4 u := fun u hu => by
    have h1 := hd2_add_a u hu; have h2 := ha_le_d4 u hu; have h3 := sc.ctx.deg12 u; omega
  have hsum_d2_tot : ∑ u : Fin 13, sc.ctx.d2 u = 48 := by
    have hL2 := two_mul_L2_eq sc.ctx.L sc.ctx.hsize sc.ctx.hlin sc.ctx.hcov sc.ctx.hb4 sc.ctx.hn4
    have hhand : ∑ u : Fin 13, sc.ctx.d2 u = 2 * sc.ctx.L2.card := by
      dsimp only [Ctx6H2.d2, Ctx6H2.L2]
      calc ∑ u : Fin 13, (sc.ctx.L.filter fun e => e.card = 2 ∧ u ∈ e).card
          = ∑ u : Fin 13, ∑ e ∈ sc.ctx.L.filter (fun e => e.card = 2), if u ∈ e then 1 else 0 := by
              refine sum_congr rfl fun u _ => ?_; rw [card_filter, sum_filter]
              refine sum_congr rfl fun e _ => ?_; by_cases h2 : e.card = 2 <;> by_cases hu : u ∈ e <;> simp [h2, hu]
        _ = ∑ e ∈ sc.ctx.L.filter (fun e => e.card = 2), ∑ u : Fin 13, if u ∈ e then 1 else 0 := sum_comm
        _ = ∑ e ∈ sc.ctx.L.filter (fun e => e.card = 2), 2 := sum_congr rfl fun e he => by
              rw [sum_boole]; simp only [Nat.cast_id]
              have heq : (univ.filter fun u : Fin 13 => u ∈ e) = e := by ext u; simp
              rw [heq, (mem_filter.mp he).2]
        _ = 2 * (sc.ctx.L.filter fun e => e.card = 2).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [← sc.ctx.hn3_def] at hL2; change 2 * sc.ctx.L2.card = 96 - 6 * sc.ctx.n3 at hL2; omega
  have hsum_d4_tot : ∑ u : Fin 13, sc.ctx.d4 u = 20 := by
    have hhand : ∑ u : Fin 13, sc.ctx.d4 u = 4 * (sc.ctx.L.filter fun b => b.card = 4).card := by
      dsimp only [Ctx6H2.d4]
      calc ∑ u : Fin 13, (sc.ctx.L.filter fun b => b.card = 4 ∧ u ∈ b).card
          = ∑ u : Fin 13, ∑ b ∈ sc.ctx.L.filter (fun b => b.card = 4), if u ∈ b then 1 else 0 := by
              refine sum_congr rfl fun u _ => ?_; rw [card_filter, sum_filter]
              refine sum_congr rfl fun b _ => ?_; by_cases h4 : b.card = 4 <;> by_cases hu : u ∈ b <;> simp [h4, hu]
        _ = ∑ b ∈ sc.ctx.L.filter (fun b => b.card = 4), ∑ u : Fin 13, if u ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ sc.ctx.L.filter (fun b => b.card = 4), 4 := sum_congr rfl fun b hb => by
              rw [sum_boole]; simp only [Nat.cast_id]
              have heq : (univ.filter fun u : Fin 13 => u ∈ b) = b := by ext u; simp
              rw [heq, (mem_filter.mp hb).2]
        _ = 4 * (sc.ctx.L.filter fun b => b.card = 4).card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [hhand, sc.ctx.hn4]
  have hPc_card : sc.ctx.Pᶜ.card = 10 := by rw [card_compl, Fintype.card_fin, hP3]
  have hsum_d2_Pc : ∑ u ∈ sc.ctx.Pᶜ, sc.ctx.d2 u = 21 := by
    have hadd := sum_add_sum_compl sc.ctx.P sc.ctx.d2
    have hP27 : ∑ v ∈ sc.ctx.P, sc.ctx.d2 v = 27 := by rw [hPeq, sum_insert (by simp [h01, h02]), sum_pair h12]; omega
    omega
  have hsum_d4_Pc : ∑ u ∈ sc.ctx.Pᶜ, sc.ctx.d4 u = 17 := by
    have hadd := sum_add_sum_compl sc.ctx.P sc.ctx.d4
    have hP3' : ∑ v ∈ sc.ctx.P, sc.ctx.d4 v = 3 := by
      calc ∑ v ∈ sc.ctx.P, sc.ctx.d4 v = ∑ _v ∈ sc.ctx.P, 1 := sum_congr rfl fun v hv => (hPd4_1 v hv).1
        _ = 3 := by rw [sum_const, smul_eq_mul, hP3]
    omega
  have hsum_a_Pc : ∑ u ∈ sc.ctx.Pᶜ, a u = 9 := by
    have hadd : ∑ u ∈ sc.ctx.Pᶜ, (sc.ctx.d2 u + a u) = 30 := by
      calc ∑ u ∈ sc.ctx.Pᶜ, (sc.ctx.d2 u + a u) = ∑ _u ∈ sc.ctx.Pᶜ, 3 := sum_congr rfl hd2_add_a
        _ = 30 := by rw [sum_const, smul_eq_mul, hPc_card]
    rw [sum_add_distrib] at hadd; omega
  have hsum_lt : ∑ u ∈ sc.ctx.Pᶜ, a u + 10 ≤ ∑ u ∈ sc.ctx.Pᶜ, sc.ctx.d4 u := by
    calc ∑ u ∈ sc.ctx.Pᶜ, a u + 10 = ∑ u ∈ sc.ctx.Pᶜ, a u + ∑ _u ∈ sc.ctx.Pᶜ, 1 := by rw [sum_const, smul_eq_mul, hPc_card]
      _ = ∑ u ∈ sc.ctx.Pᶜ, (a u + 1) := (sum_add_distrib).symm
      _ ≤ ∑ u ∈ sc.ctx.Pᶜ, sc.ctx.d4 u := sum_le_sum ha_lt_d4
  omega

set_option maxHeartbeats 800000 in
lemma P3B_eff_no_Ac3 {cstar : Fin 6} (hfix : sc.fix_mask = {cstar})
    {v₀ v₁ v₂ : Fin 13} (hPeq : sc.ctx.P = {v₀, v₁, v₂})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hd01 : sc.ctx.d2 v₁ ≤ sc.ctx.d2 v₀) (hd12 : sc.ctx.d2 v₂ ≤ sc.ctx.d2 v₁)
    (hsum_d2 : 2 * (sc.ctx.d2 v₀ + sc.ctx.d2 v₁ + sc.ctx.d2 v₂) ≤ 102 - 6 * sc.ctx.n3)
    (hneed : ∀ v ∈ sc.ctx.P, sc.need v =
      if v = v₀ then sc.ctx.d2 v₀ - 8 else if v = v₁ then sc.ctx.d2 v₁ - 8 else sc.ctx.d2 v₂ - 7)
    (hv0_notScs : v₀ ∉ sc.ctx.S cstar) (hv1_notScs : v₁ ∉ sc.ctx.S cstar)
    (hcstar_maxw : ∀ c : Fin 6, v₀ ∉ sc.ctx.S c → v₁ ∉ sc.ctx.S c → sc.ctx.w c ≤ sc.ctx.w cstar)
    (hno999 : sc.ctx.d2 v₂ = 9 → sc.ctx.n3 = 7)
    (R : Finset (Fin 6)) (_hRne : R.Nonempty) (hcs_nR : cstar ∉ R)
    (hall : ∀ c ∈ R, ∃ b, 1 ≤ b ∧ b ≤ (sc.A c).card ∧
      b ≤ ((sc.A c).filter fun v => sc.ctx.av v c + 1 <
        sc.degR R v + (if v ∈ ({v₀, v₁} : Block13) ∧ Disjoint ({v₀, v₁} : Block13) (sc.ctx.S c) then 1 else 0) + b).card) :
    ∀ c ∈ R, (sc.A c).card ≤ 2 := by
  let e0 : Block13 := {v₀, v₁}
  let degE (c : Fin 6) (v : Fin 13) : ℕ := sc.degR R v + (if v ∈ e0 ∧ Disjoint e0 (sc.ctx.S c) then 1 else 0)
  have hP0 : v₀ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP1 : v₁ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP2 : v₂ ∈ sc.ctx.P := hPeq ▸ by simp
  have hd0_ge8 := sc.ctx.d2_ge8_of_mem_P hP0
  have hd1_ge8 := sc.ctx.d2_ge8_of_mem_P hP1
  have hd2_ge8 := sc.ctx.d2_ge8_of_mem_P hP2
  have hd1_le9 : sc.ctx.d2 v₁ ≤ 9 := by by_contra h10; exact h01 (sc.ctx.Q10_unique (by omega) (by omega))
  have hd0_le12 := sc.ctx.d2_le12 v₀; have hd0_ne11 := sc.ctx.d2_ne11 v₀
  have hR_ne_cs : ∀ c ∈ R, c ≠ cstar := fun c hcR h => hcs_nR (h ▸ hcR)
  have hdisj_iff : ∀ c : Fin 6, Disjoint e0 (sc.ctx.S c) ↔ v₀ ∉ sc.ctx.S c ∧ v₁ ∉ sc.ctx.S c := fun c => by
    constructor
    · intro h; exact ⟨fun h0 => disjoint_left.mp h (by simp [e0]) h0, fun h1 => disjoint_left.mp h (by simp [e0]) h1⟩
    · rintro ⟨h0, h1⟩; exact disjoint_left.mpr fun x hx hS => by
        rcases mem_insert.mp hx with rfl | hx'; exact h0 hS; rw [mem_singleton.mp hx'] at hS; exact h1 hS
  have hdegE_le : ∀ c v, v ∈ sc.ctx.P → degE c v ≤ sc.ctx.d2 v - 7 := fun c v hvP => by
    have h1 := sc.degR_le_need (R := R) hvP
    have hv3 : v ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ hvP; simp only [mem_insert, mem_singleton] at hv3
    dsimp only [degE]; rw [hneed v hvP] at h1
    rcases hv3 with rfl | rfl | rfl <;> split_ifs <;> simp [e0, h01.symm, h02.symm, h12.symm] at * <;> omega
  have hdegE_v2 : ∀ c, degE c v₂ = sc.degR R v₂ := fun c => by
    dsimp only [degE]; rw [if_neg (by simp [e0, h02.symm, h12.symm]), add_zero]
  have hAc_le3 : ∀ c : Fin 6, (sc.A c).card ≤ 3 := fun c =>
    (card_le_card (sc.hAsub c)).trans (by rw [hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
  have hAc_ne : ∀ c ∈ R, 1 ≤ (sc.A c).card := fun c hcR => by
    obtain ⟨b, hb1, hble, _⟩ := hall c hcR; omega
  have hR_w6 : ∀ c ∈ R, 6 ≤ sc.ctx.w c := fun c hcR => by
    by_contra hlt5
    have hw4 : sc.ctx.w c ≤ 4 := by have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; omega
    obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
    have hle3 : b ≤ 3 := hble.trans (hAc_le3 c)
    have hemp : (sc.A c).filter (fun v => sc.ctx.av v c + 1 < degE c v + b) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hvA
      have hvP := sc.hAsub c hvA
      have h1 := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      have h2 := hdegE_le c v hvP; have h3 := sc.ctx.d2_ge8_of_mem_P hvP; omega
    change b ≤ ((sc.A c).filter fun v => sc.ctx.av v c + 1 < degE c v + b).card at hbcard
    rw [hemp, card_empty] at hbcard; omega
  have hno_Uhi2_sub_cs_d8 : ∀ {v : Fin 13}, sc.ctx.d2 v = 8 →
      (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c) ⊆ {cstar} → False := fun {v} hd8 hsub => by
    let T := univ \ (sc.ctx.inS v₀ ∪ sc.ctx.inS v₁)
    have hT2 : 2 ≤ T.card := by
      have hi0 : (sc.ctx.inS v₀).card ≤ 2 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
      have hi1 : (sc.ctx.inS v₁).card ≤ 2 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
      have hu := card_union_le (sc.ctx.inS v₀) (sc.ctx.inS v₁)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    exact sc.no_w_le_cstar_two_of_Uhi2_sub_cstar_d8 hd8 hsub hT2 fun c hc => by
      have hnot := (mem_sdiff.mp hc).2
      exact hcstar_maxw c (fun h => hnot (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))))
        (fun h => hnot (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))))
  intro c hcR; by_contra hgt3
  have hc3 : (sc.A c).card = 3 := by have := hAc_le3 c; omega
  have hAc_eq : sc.A c = {v₀, v₁, v₂} := eq_of_subset_of_card_le (hPeq ▸ sc.hAsub c)
    (by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]; omega)
  have hv0A : v₀ ∈ sc.A c := hAc_eq ▸ by simp
  have hv1A : v₁ ∈ sc.A c := hAc_eq ▸ by simp
  have hv2A : v₂ ∈ sc.A c := hAc_eq ▸ by simp
  have hd1_9 : sc.ctx.d2 v₁ = 9 := by
    have h1 : 1 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ sc.A x).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hv1A⟩⟩
    rw [sc.hAdeg v₁ hP1, hneed v₁ hP1, if_neg h01.symm, if_pos rfl] at h1; omega
  have hneed1 : sc.need v₁ = 1 := by rw [hneed v₁ hP1, if_neg h01.symm, if_pos rfl]; omega
  have hnot1_all : ∀ x : Fin 6, x ≠ c → v₁ ∉ sc.A x := fun x hne h => by
    have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v₁ ∈ sc.A y).card := by
      have hs : ({c, x} : Finset (Fin 6)) ⊆ univ.filter fun y : Fin 6 => v₁ ∈ sc.A y := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy'; exact mem_filter.mpr ⟨mem_univ _, hv1A⟩
        rw [mem_singleton.mp hy']; exact mem_filter.mpr ⟨mem_univ _, h⟩
      exact (by rw [card_pair hne.symm] : 2 = ({c, x} : Finset (Fin 6)).card).trans_le (card_le_card hs)
    rw [sc.hAdeg v₁ hP1, hneed1] at h2; omega
  have hdj_c : Disjoint e0 (sc.ctx.S c) := (hdisj_iff c).mpr ⟨sc.not_mem_S_of_mem_A hv0A, sc.not_mem_S_of_mem_A hv1A⟩
  have hw_le_cs : sc.ctx.w c ≤ sc.ctx.w cstar := hcstar_maxw c (sc.not_mem_S_of_mem_A hv0A) (sc.not_mem_S_of_mem_A hv1A)
  have hdeg1_1 : sc.degR R v₁ = 1 := by have := sc.degR_pos_of_mem hcR hv1A; have := sc.degR_le_need (R := R) hP1; omega
  have hdegE1 : degE c v₁ = 2 := by dsimp only [degE]; rw [if_pos ⟨by simp [e0], hdj_c⟩]; omega
  have hdegE0 : degE c v₀ = sc.degR R v₀ + 1 := by dsimp only [degE]; rw [if_pos ⟨by simp [e0], hdj_c⟩]
  have hsw3 : ∀ (v : Fin 13), v ∈ sc.ctx.P → ∀ x : Fin 6, x ≠ cstar → v ∉ sc.A x →
      sc.ctx.av v x ≤ sc.ctx.av v c ∧ ((sc.A x).card ≤ 1 → sc.ctx.av v x + 1 ≤ sc.ctx.av v c ∨ sc.ctx.av v x = 0) :=
    fun v hvP x hncs hnot => by
      have hvA : v ∈ sc.A c := by rw [hAc_eq, ← hPeq]; exact hvP
      by_cases h0 : sc.ctx.av v x = 0; exact ⟨by omega, fun _ => Or.inr h0⟩
      have hxle2 : (sc.A x).card ≤ 2 := by
        have hs : sc.A x ⊆ sc.ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hnot (h ▸ hu), sc.hAsub x hu⟩
        exact (card_le_card hs).trans (by rw [card_erase_of_mem hvP, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
      have hsw := sc.hswap v hvP c x (fun h => hnot (h ▸ hvA)) (by rw [hfix]; simp [hR_ne_cs c hcR])
        (by rw [hfix]; simp [hncs]) hvA (by omega) hnot
      exact ⟨by omega, fun h1 => Or.inl (by omega)⟩
  have hav1_ge3 : 3 ≤ sc.ctx.av v₁ c := by
    by_contra hlt3
    by_cases hle1 : sc.ctx.av v₁ c ≤ 1
    · have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₁ x) ⊆ {cstar} := fun x hx => by
        by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
        have hxc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
        have := (hsw3 v₁ hP1 x hncs (hnot1_all x hxc)).1; have := (mem_filter.mp hx).2; omega
      have := ((sc.ctx.card_Uhi_ge hP1).2.1 hd1_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    · have hav1_2 : sc.ctx.av v₁ c = 2 := by omega
      have hwc7 : 7 ≤ sc.ctx.w c := by have := sc.ctx.av_ge_sub v₁ c (sc.not_mem_S_of_mem_A hv1A); omega
      have hwcs7 : 7 ≤ sc.ctx.w cstar := hwc7.trans hw_le_cs
      have hmcs2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
      let Sl := univ \ insert cstar (sc.ctx.inS v₁)
      have hi1 : (sc.ctx.inS v₁).card = 1 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
      have hcs_ninS1 : cstar ∉ sc.ctx.inS v₁ := fun h => hv1_notScs (mem_filter.mp h).2
      have hSl4 : Sl.card = 4 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hcs_ninS1, hi1]
      have hSl_av2 : ∀ x ∈ Sl, v₁ ∉ sc.ctx.S x ∧ sc.ctx.av v₁ x ≤ 2 := fun x hx => by
        have hnot := (mem_sdiff.mp hx).2
        have hncs : x ≠ cstar := fun h => hnot (mem_insert.mpr (Or.inl h))
        have hnotS : v₁ ∉ sc.ctx.S x := fun h => hnot (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
        by_cases hxc : x = c; subst hxc; exact ⟨hnotS, by omega⟩
        have := (hsw3 v₁ hP1 x hncs (hnot1_all x hxc)).1; exact ⟨hnotS, by omega⟩
      have hSl_m2 : ∀ x ∈ Sl, 2 ≤ sc.ctx.m x := fun x hx => by
        have := sc.ctx.av_ge_sub v₁ x (hSl_av2 x hx).1; have := (hSl_av2 x hx).2
        have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
      let Sl2 := Sl.filter fun x => sc.ctx.m x ≤ 2
      let Sl3 := Sl.filter fun x => 3 ≤ sc.ctx.m x
      have hm2_le1 : Sl2.card ≤ 1 := by
        by_contra h2
        obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ Sl2.card)
        obtain ⟨x₁, x₂, hx12, hs2eq⟩ := card_eq_two.mp hs2c
        have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
        have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
        have hpair := sc.ctx.av_add_av_ge v₁ hx12 (hSl_av2 x₁ h1.1).1 (hSl_av2 x₂ h2'.1).1
        have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
        have := (hSl_av2 x₁ h1.1).2; have := (hSl_av2 x₂ h2'.1).2; omega
      have hsp : Sl = Sl2 ∪ Sl3 := by
        ext x; simp only [Sl2, Sl3, mem_union, mem_filter]
        exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
          fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
      have hdj : Disjoint Sl2 Sl3 := disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
      have hsum_Sl : 11 ≤ ∑ x ∈ Sl, sc.ctx.m x := by
        rw [hsp, sum_union hdj]
        have s2 : 2 * Sl2.card ≤ ∑ x ∈ Sl2, sc.ctx.m x := by
          calc 2 * Sl2.card = ∑ _x ∈ Sl2, 2 := by simp [mul_comm]
            _ ≤ ∑ x ∈ Sl2, sc.ctx.m x := sum_le_sum fun x hx => hSl_m2 x (mem_filter.mp hx).1
        have s3 : 3 * Sl3.card ≤ ∑ x ∈ Sl3, sc.ctx.m x := by
          calc 3 * Sl3.card = ∑ _x ∈ Sl3, 3 := by simp [mul_comm]
            _ ≤ ∑ x ∈ Sl3, sc.ctx.m x := sum_le_sum fun x hx => (mem_filter.mp hx).2
        omega
      have hsum_inS : 1 ≤ ∑ x ∈ sc.ctx.inS v₁, sc.ctx.m x := by
        calc 1 = ∑ _x ∈ sc.ctx.inS v₁, 1 := by rw [sum_const, smul_eq_mul, hi1]
          _ ≤ ∑ x ∈ sc.ctx.inS v₁, sc.ctx.m x := sum_le_sum fun x _ => sc.ctx.m_ge1 x
      have hdj_all : Disjoint Sl (insert cstar (sc.ctx.inS v₁)) := disjoint_sdiff_self_left
      have htot := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ (Sl ∪ insert cstar (sc.ctx.inS v₁)))
      rw [sum_union hdj_all, sum_insert hcs_ninS1] at htot
      have := sc.ctx.sum_m_eq; have := sc.ctx.hn3_rng; omega
  obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
  change b ≤ ((sc.A c).filter fun v => sc.ctx.av v c + 1 < degE c v + b).card at hbcard
  by_cases hfail1 : sc.ctx.av v₀ c < degE c v₀ ∨ sc.ctx.av v₂ c < degE c v₂
  · rcases hfail1 with hlt0 | hlt2
    ·
      have hdeg0_le : sc.degR R v₀ ≤ sc.ctx.d2 v₀ - 8 := by
        have := sc.degR_le_need (R := R) hP0; rw [hneed v₀ hP0, if_pos rfl] at this; exact this
      have hav0_ge1 := sc.hAval c v₀ hv0A
      by_cases hd0_9 : sc.ctx.d2 v₀ = 9
      · have hdeg0_1 : sc.degR R v₀ = 1 := by omega
        have hA0_eq : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x) = {c} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c, hv0A⟩))
            (by rw [card_singleton, sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega)).symm
        have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₀ x) ⊆ {cstar} := fun x hx => by
          by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
          have hxc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
          have hnot0 : v₀ ∉ sc.A x := fun h => hxc (mem_singleton.mp (hA0_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
          have := (hsw3 v₀ hP0 x hncs hnot0).1; have := (mem_filter.mp hx).2; omega
        have := ((sc.ctx.card_Uhi_ge hP0).2.1 hd0_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      · by_cases hd0_10 : sc.ctx.d2 v₀ = 10
        ·
          have hA0_2 : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).card = 2 := by rw [sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega
          obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ c, hv0A⟩), hA0_2]; omega :
            0 < ((univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).erase c).card)
          have hc2ne : c₂ ≠ c := (mem_erase.mp hc2m).1
          have hv0c2 : v₀ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
          have hc2ncs : c₂ ≠ cstar := fun h => by rw [h, sc.hAfix cstar (by rw [hfix]; simp)] at hv0c2; exact notMem_empty _ hv0c2
          have hA0_pair : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x) = {c, c₂} :=
            (eq_of_subset_of_card_le (fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv0A⟩
              rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv0c2⟩)
              (by rw [card_pair hc2ne.symm, hA0_2])).symm
          have hi0 : (sc.ctx.inS v₀).card = 1 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
          obtain ⟨c_s0, hcs0_eq⟩ := card_eq_one.mp hi0
          have hcs0_m : c_s0 ∈ sc.ctx.inS v₀ := hcs0_eq ▸ mem_singleton_self c_s0
          have hcs0_nec : c_s0 ≠ c := fun h => sc.not_mem_S_of_mem_A hv0A (h ▸ (mem_filter.mp hcs0_m).2)
          have hcs0_ne2 : c_s0 ≠ c₂ := fun h => sc.not_mem_S_of_mem_A hv0c2 (h ▸ (mem_filter.mp hcs0_m).2)
          have hcs0_ncs : c_s0 ≠ cstar := fun h => hv0_notScs (h ▸ (mem_filter.mp hcs0_m).2)
          let S2 := univ \ ({c, c₂, cstar, c_s0} : Finset (Fin 6))
          have h4c : ({c, c₂, cstar, c_s0} : Finset (Fin 6)).card = 4 := by
            rw [card_insert_of_notMem (by simp [hc2ne.symm, hR_ne_cs c hcR, hcs0_nec.symm]),
              card_insert_of_notMem (by simp [hc2ncs, hcs0_ne2.symm]), card_pair hcs0_ncs.symm]
          have hS2c : S2.card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4c]
          let T3 := insert c S2
          have hc_nS2 : c ∉ S2 := by simp [S2]
          have hT3c : T3.card = 3 := by rw [card_insert_of_notMem hc_nS2, hS2c]
          have hT3_av : ∀ x ∈ T3, v₀ ∉ sc.ctx.S x ∧ sc.ctx.av v₀ x ≤ sc.degR R v₀ := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact ⟨sc.not_mem_S_of_mem_A hv0A, by omega⟩
            have hne := (mem_sdiff.mp hx').2; simp [mem_insert, mem_singleton] at hne
            have hnotS : v₀ ∉ sc.ctx.S x := fun h => hne.2.2.2 (mem_singleton.mp (hcs0_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            have hnot0 : v₀ ∉ sc.A x := fun h => by
              have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA0_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
              rcases mem_insert.mp hm with rfl | hm'; exact hne.1 rfl; exact hne.2.1 (mem_singleton.mp hm')
            have := (hsw3 v₀ hP0 x hne.2.2.1 hnot0).1; exact ⟨hnotS, by omega⟩
          have hdj_all : Disjoint T3 ({c₂, cstar, c_s0} : Finset (Fin 6)) := disjoint_left.mpr fun x h1 h2 => by
            rcases mem_insert.mp h1 with hx | h1'
            · rw [hx] at h2; simp [hc2ne.symm, hR_ne_cs c hcR, hcs0_nec.symm] at h2
            · have := (mem_sdiff.mp h1').2; simp [mem_insert, mem_singleton] at this h2; tauto
          have huniv : T3 ∪ ({c₂, cstar, c_s0} : Finset (Fin 6)) = univ := eq_univ_of_card _ (by
            rw [card_union_of_disjoint hdj_all, hT3c, Fintype.card_fin,
              card_insert_of_notMem (by simp [hc2ncs, hcs0_ne2.symm]), card_pair hcs0_ncs.symm])
          have htotm := congrArg (fun S => ∑ x ∈ S, sc.ctx.m x) huniv
          rw [sum_union hdj_all, sum_insert (by simp [hc2ncs, hcs0_ne2.symm] : c₂ ∉ ({cstar, c_s0} : Finset (Fin 6))), sum_pair hcs0_ncs.symm, sc.ctx.sum_m_eq] at htotm
          have hn3r := sc.ctx.hn3_rng
          by_cases hdeg1 : sc.degR R v₀ = 1
          ·
            have hsum_T3 : 9 ≤ ∑ x ∈ T3, sc.ctx.m x := by
              calc 9 = ∑ _x ∈ T3, 3 := by rw [sum_const, smul_eq_mul, hT3c]
                _ ≤ ∑ x ∈ T3, sc.ctx.m x := sum_le_sum fun x hx => by
                    have := sc.ctx.av_ge_sub v₀ x (hT3_av x hx).1; have := (hT3_av x hx).2
                    have := sc.ctx.hw_eq x; have := sc.ctx.ha_le2 x; dsimp only [Ctx6H2.m]; omega
            have hmcs3 : 3 ≤ sc.ctx.m cstar := by
              have := sc.ctx.av_ge_sub v₀ c (sc.not_mem_S_of_mem_A hv0A)
              have := sc.ctx.hw_eq cstar; have := sc.ctx.ha_le2 cstar; dsimp only [Ctx6H2.m]; omega
            have := sc.ctx.m_ge1 c₂; have := sc.ctx.m_ge1 c_s0; omega
          ·
            have hdeg2 : sc.degR R v₀ = 2 := by omega
            have hc2R : c₂ ∈ R := by
              have hsub : (R.filter fun x => v₀ ∈ sc.A x) ⊆ univ.filter fun x : Fin 6 => v₀ ∈ sc.A x :=
                fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
              have heq := eq_of_subset_of_card_le hsub (by rw [hA0_2]; change 2 ≤ sc.degR R v₀; omega)
              exact (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ c₂, hv0c2⟩)).1
            have hwc2_6 : 6 ≤ sc.ctx.w c₂ := hR_w6 c₂ hc2R
            have hmc2_2 : 2 ≤ sc.ctx.m c₂ := by have := sc.ctx.hw_eq c₂; dsimp only [Ctx6H2.m]; omega
            have hwcs8 : 8 ≤ sc.ctx.w cstar := by have := sc.ctx.av_ge_sub v₀ c (sc.not_mem_S_of_mem_A hv0A); omega
            have hmcs2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
            have hT3_w8 : ∀ x ∈ T3, 8 ≤ sc.ctx.w x := fun x hx => by
              have := sc.ctx.av_ge_sub v₀ x (hT3_av x hx).1; have := (hT3_av x hx).2; omega
            have hT3_m2 : ∀ x ∈ T3, 2 ≤ sc.ctx.m x := fun x hx => by
              have := hT3_w8 x hx; have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
            let T3_2 := T3.filter fun x => sc.ctx.m x ≤ 2
            let T3_3 := T3.filter fun x => 3 ≤ sc.ctx.m x
            have hm2_le1 : T3_2.card ≤ 1 := by
              by_contra h2
              obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ T3_2.card)
              obtain ⟨x₁, x₂, hx12, hs2eq⟩ := card_eq_two.mp hs2c
              have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
              have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
              have hpair := sc.ctx.av_add_av_ge v₀ hx12 (hT3_av x₁ h1.1).1 (hT3_av x₂ h2'.1).1
              have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
              have := (hT3_av x₁ h1.1).2; have := (hT3_av x₂ h2'.1).2; omega
            have hsp : T3 = T3_2 ∪ T3_3 := by
              ext x; simp only [T3_2, T3_3, mem_union, mem_filter]
              exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
                fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
            have hdj : Disjoint T3_2 T3_3 := disjoint_left.mpr fun x h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
            have hsum_T3 : 8 ≤ ∑ x ∈ T3, sc.ctx.m x := by
              rw [hsp, sum_union hdj]
              have s2 : 2 * T3_2.card ≤ ∑ x ∈ T3_2, sc.ctx.m x := by
                calc 2 * T3_2.card = ∑ _x ∈ T3_2, 2 := by simp [mul_comm]
                  _ ≤ ∑ x ∈ T3_2, sc.ctx.m x := sum_le_sum fun x hx => hT3_m2 x (mem_filter.mp hx).1
              have s3 : 3 * T3_3.card ≤ ∑ x ∈ T3_3, sc.ctx.m x := by
                calc 3 * T3_3.card = ∑ _x ∈ T3_3, 3 := by simp [mul_comm]
                  _ ≤ ∑ x ∈ T3_3, sc.ctx.m x := sum_le_sum fun x hx => (mem_filter.mp hx).2
              omega
            have hm_s0 : sc.ctx.m c_s0 = 1 := by have := sc.ctx.m_ge1 c_s0; omega
            have hb_s0 : 1 ≤ sc.ctx.b c_s0 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 v₀; omega) (mem_filter.mp hcs0_m).2
            have hw_s0 : sc.ctx.w c_s0 = 3 := by have := sc.ctx.hw_eq c_s0; dsimp only [Ctx6H2.m] at hm_s0; omega
            have hT3_3_w11 : ∀ x ∈ T3_3, 11 ≤ sc.ctx.w x := fun x hx => by
              have hxT3 := (mem_filter.mp hx).1; have hmx3 := (mem_filter.mp hx).2
              have hbon := sc.ctx.av_ge_bonus_single v₀ x c_s0 (hT3_av x hxT3).1 (mem_filter.mp hcs0_m).2 hm_s0
              have := (hT3_av x hxT3).2; have := sc.ctx.hw_eq x; have := sc.ctx.ha_le2 x
              dsimp only [Ctx6H2.m] at hmx3; split_ifs at hbon <;> omega
            have hsum_wT3 : 30 ≤ ∑ x ∈ T3, sc.ctx.w x := by
              rw [hsp, sum_union hdj]
              have s2 : 8 * T3_2.card ≤ ∑ x ∈ T3_2, sc.ctx.w x := by
                calc 8 * T3_2.card = ∑ _x ∈ T3_2, 8 := by simp [mul_comm]
                  _ ≤ ∑ x ∈ T3_2, sc.ctx.w x := sum_le_sum fun x hx => hT3_w8 x (mem_filter.mp hx).1
              have s3 : 11 * T3_3.card ≤ ∑ x ∈ T3_3, sc.ctx.w x := by
                calc 11 * T3_3.card = ∑ _x ∈ T3_3, 11 := by simp [mul_comm]
                  _ ≤ ∑ x ∈ T3_3, sc.ctx.w x := sum_le_sum hT3_3_w11
              omega
            have htotw := congrArg (fun S => ∑ x ∈ S, sc.ctx.w x) huniv
            rw [sum_union hdj_all, sum_insert (by simp [hc2ncs, hcs0_ne2.symm] : c₂ ∉ ({cstar, c_s0} : Finset (Fin 6))), sum_pair hcs0_ncs.symm, sc.ctx.sum_w_eq] at htotw
            omega
        ·
          have hd0_12 : sc.ctx.d2 v₀ = 12 := by omega
          have hn7 : sc.ctx.n3 = 7 := by have := sc.ctx.hn3_rng; omega
          have hnotS0 : ∀ x : Fin 6, v₀ ∉ sc.ctx.S x := fun x hS => by
            have hpos : 1 ≤ (sc.ctx.inS v₀).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
            have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
          have hA0_4 : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).card = 4 := by rw [sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega
          have hcs_nA0 : cstar ∉ univ.filter fun x : Fin 6 => v₀ ∈ sc.A x := fun h => by
            have h0 := (mem_filter.mp h).2; rw [sc.hAfix cstar (by rw [hfix]; simp)] at h0; exact notMem_empty _ h0
          obtain ⟨c_out, hcout_m⟩ := card_pos.mp (by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hcs_nA0, hA0_4]; omega :
            0 < (univ \ insert cstar (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x)).card)
          have hcout_not := (mem_sdiff.mp hcout_m).2
          have hcout_ncs : c_out ≠ cstar := fun h => hcout_not (mem_insert.mpr (Or.inl h))
          have hcout_not0 : v₀ ∉ sc.A c_out := fun h => hcout_not (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
          have hcout_nec : c_out ≠ c := fun h => hcout_not0 (h ▸ hv0A)
          have hwc_ge : 12 - sc.degR R v₀ ≤ sc.ctx.w c := by have := sc.ctx.av_ge_sub v₀ c (hnotS0 c); omega
          have hwcs_ge : 12 - sc.degR R v₀ ≤ sc.ctx.w cstar := hwc_ge.trans hw_le_cs
          have hwout_ge : 12 - sc.degR R v₀ ≤ sc.ctx.w c_out := by
            have := (hsw3 v₀ hP0 c_out hcout_ncs hcout_not0).1; have := sc.ctx.av_ge_sub v₀ c_out (hnotS0 c_out); omega
          let R0 := (R.filter fun x => v₀ ∈ sc.A x).erase c
          have hR0c : R0.card = sc.degR R v₀ - 1 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hv0A⟩)]
          have hc_nR0 : c ∉ R0 := notMem_erase _ _
          have hcs_nR0 : cstar ∉ R0 := fun h => hR_ne_cs cstar (mem_filter.mp (mem_erase.mp h).2).1 rfl
          have hout_nR0 : c_out ∉ R0 := fun h => hcout_not0 (mem_filter.mp (mem_erase.mp h).2).2
          let T := insert c (insert cstar (insert c_out R0))
          have hTc : T.card = sc.degR R v₀ + 2 := by
            rw [card_insert_of_notMem (by simp [hR_ne_cs c hcR, hcout_nec.symm, hc_nR0]),
              card_insert_of_notMem (by simp [hcout_ncs.symm, hcs_nR0]), card_insert_of_notMem hout_nR0, hR0c]
            have := sc.degR_pos_of_mem hcR hv0A; omega
          have hsw := sc.ctx.sum_w_eq; have hsm := sc.ctx.sum_m_eq
          by_cases hdeg3 : sc.degR R v₀ = 3
          ·
            have hmc3 : 3 ≤ sc.ctx.m c := by have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; dsimp only [Ctx6H2.m]; omega
            have hmcs3 : 3 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; have := sc.ctx.ha_le2 cstar; dsimp only [Ctx6H2.m]; omega
            have hmout3 : 3 ≤ sc.ctx.m c_out := by have := sc.ctx.hw_eq c_out; have := sc.ctx.ha_le2 c_out; dsimp only [Ctx6H2.m]; omega
            have hsum_R0 : 4 ≤ ∑ x ∈ R0, sc.ctx.m x := by
              calc 4 = ∑ _x ∈ R0, 2 := by rw [sum_const, smul_eq_mul, hR0c, hdeg3]
                _ ≤ ∑ x ∈ R0, sc.ctx.m x := sum_le_sum fun x hx => by
                    have := hR_w6 x (mem_filter.mp (mem_erase.mp hx).2).1; have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
            have htot := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ T)
            rw [sum_insert (by simp [hR_ne_cs c hcR, hcout_nec.symm, hc_nR0]),
              sum_insert (by simp [hcout_ncs.symm, hcs_nR0]), sum_insert hout_nR0] at htot; omega
          ·
            have hsum_R0 : 6 * (sc.degR R v₀ - 1) ≤ ∑ x ∈ R0, sc.ctx.w x := by
              calc 6 * (sc.degR R v₀ - 1) = ∑ _x ∈ R0, 6 := by rw [sum_const, smul_eq_mul, hR0c, mul_comm]
                _ ≤ ∑ x ∈ R0, sc.ctx.w x := sum_le_sum fun x hx => hR_w6 x (mem_filter.mp (mem_erase.mp hx).2).1
            have hsum_T : 3 * (12 - sc.degR R v₀) + 6 * (sc.degR R v₀ - 1) ≤ ∑ x ∈ T, sc.ctx.w x := by
              rw [sum_insert (by simp [hR_ne_cs c hcR, hcout_nec.symm, hc_nR0]),
                sum_insert (by simp [hcout_ncs.symm, hcs_nR0]), sum_insert hout_nR0]; omega
            have hsumC : 3 * (4 - sc.degR R v₀) ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := by
              have hc : Tᶜ.card = 4 - sc.degR R v₀ := by rw [card_compl, Fintype.card_fin, hTc]; omega
              calc 3 * (4 - sc.degR R v₀) = ∑ _x ∈ Tᶜ, 3 := by rw [sum_const, smul_eq_mul, hc, mul_comm]
                _ ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := sum_le_sum fun x _ => sc.ctx.hw_ge3 x
            have haddw := sum_add_sum_compl T sc.ctx.w
            have := sc.degR_pos_of_mem hcR hv0A; omega
    ·
      rw [hdegE_v2 c] at hlt2
      have hdeg2_le : sc.degR R v₂ ≤ sc.ctx.d2 v₂ - 7 := by
        have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; exact this
      have hav2_ge1 := sc.hAval c v₂ hv2A
      have hd2_9 : sc.ctx.d2 v₂ = 9 := by omega
      have hn7 : sc.ctx.n3 = 7 := hno999 hd2_9
      have hdeg2_2 : sc.degR R v₂ = 2 := by omega
      have hav2_1 : sc.ctx.av v₂ c = 1 := by omega
      have hwc8 : 8 ≤ sc.ctx.w c := by have := sc.ctx.av_ge_sub v₂ c (sc.not_mem_S_of_mem_A hv2A); omega
      have hwcs8 : 8 ≤ sc.ctx.w cstar := hwc8.trans hw_le_cs
      obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hv2A⟩)]; change 0 < sc.degR R v₂ - 1; omega :
        0 < ((R.filter fun x => v₂ ∈ sc.A x).erase c).card)
      have hc2ne : c₂ ≠ c := (mem_erase.mp hc2m).1
      have hc2R : c₂ ∈ R := (mem_filter.mp (mem_erase.mp hc2m).2).1
      have hv2c2 : v₂ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
      have hA2_pair : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c, c₂} :=
        (eq_of_subset_of_card_le (fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv2A⟩
          rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv2c2⟩)
          (by rw [card_pair hc2ne.symm, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
      have hcs_notS2 : v₂ ∉ sc.ctx.S cstar := fun hS2 => by
        have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₂ x) ⊆ {c₂} := fun x hx => by
          by_contra hne2; have hne2' : x ≠ c₂ := fun h => hne2 (mem_singleton.mpr h)
          have hncs : x ≠ cstar := fun h => by subst h; have := sc.ctx.av_zero_of_mem_S hS2; have := (mem_filter.mp hx).2; omega
          have hnc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
          have hnot2 : v₂ ∉ sc.A x := fun h => by
            have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
            rcases mem_insert.mp hm with rfl | hm'; exact hnc rfl; exact hne2' (mem_singleton.mp hm')
          have := (hsw3 v₂ hP2 x hncs hnot2).1; have := (mem_filter.mp hx).2; omega
        have := ((sc.ctx.card_Uhi_ge hP2).2.1 hd2_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      let S3 := (univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∉ sc.ctx.S x
      have hS3_ge3 : 3 ≤ S3.card := by
        have h1 : (univ \ ({c₂, cstar} : Finset (Fin 6))).card = 4 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair (hR_ne_cs c₂ hc2R)]
        have hsp : (univ \ ({c₂, cstar} : Finset (Fin 6))) = S3 ∪ ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) := by
          ext x; simp only [S3, mem_union, mem_filter]; tauto
        have hdj : Disjoint S3 ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) :=
          disjoint_left.mpr fun x h1' h2' => (mem_filter.mp h1').2 (mem_filter.mp h2').2
        have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
        have hi2 : (sc.ctx.inS v₂).card = 1 := by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega
        have hle := card_le_card (show ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) ⊆ sc.ctx.inS v₂ from
          fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
        omega
      obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hS3_ge3
      exact sc.no_three_Slow1_one_w7_of_d9_n7 hn7 hd2_9 hT3c (fun x hx => by
        have hm := mem_filter.mp (hT3sub hx)
        have hne := (mem_sdiff.mp hm.1).2; simp [mem_insert, mem_singleton] at hne
        by_cases hxc : x = c; subst hxc; exact ⟨hm.2, by omega⟩
        have hnot2 : v₂ ∉ sc.A x := fun h => by
          have hmem : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
          rcases mem_insert.mp hmem with rfl | hmem'; exact hxc rfl; exact hne.1 (mem_singleton.mp hmem')
        have := (hsw3 v₂ hP2 x hne.2 hnot2).1; exact ⟨hm.2, by omega⟩)
        (fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this) hcs_notS2 (by omega)
  ·
    push Not at hfail1
    have hge0 := hfail1.1; have hge2 := hfail1.2
    have hb_ge2 : 2 ≤ b := by
      by_contra hlt; have hb1' : b = 1 := by omega
      obtain ⟨u, hum⟩ := card_pos.mp (by omega : 0 < ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b).card)
      have huA := (mem_filter.mp hum).1; have hult := (mem_filter.mp hum).2
      rw [hAc_eq] at huA; simp only [mem_insert, mem_singleton] at huA
      rcases huA with rfl | rfl | rfl <;> omega
    by_cases hb_2 : b = 2
    ·
      have hsub02 : ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b) ⊆ {v₀, v₂} := fun u hu => by
        have huA := (mem_filter.mp hu).1; have hult := (mem_filter.mp hu).2
        rw [hAc_eq] at huA; simp only [mem_insert, mem_singleton] at huA ⊢
        rcases huA with rfl | rfl | rfl; exact Or.inl rfl; omega; exact Or.inr rfl
      have heq02 : ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b) = {v₀, v₂} :=
        eq_of_subset_of_card_le hsub02 (by rw [card_pair h02]; omega)
      have hav2_eq : sc.ctx.av v₂ c = sc.degR R v₂ := by
        have := (mem_filter.mp (heq02 ▸ mem_insert_of_mem (mem_singleton_self v₂))).2
        rw [hdegE_v2 c] at this hge2; omega
      have hdeg2_pos : 1 ≤ sc.degR R v₂ := sc.degR_pos_of_mem hcR hv2A
      have hdeg2_le : sc.degR R v₂ ≤ sc.ctx.d2 v₂ - 7 := by
        have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; exact this
      by_cases hd2_8 : sc.ctx.d2 v₂ = 8
      · have hdeg2_1 : sc.degR R v₂ = 1 := by omega
        have hA2_eq : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c, hv2A⟩))
            (by rw [card_singleton, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
        have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₂ x) ⊆ {cstar} := fun x hx => by
          by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
          have hxc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
          have hnot2 : v₂ ∉ sc.A x := fun h => hxc (mem_singleton.mp (hA2_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
          have := (hsw3 v₂ hP2 x hncs hnot2).1; have := (mem_filter.mp hx).2; omega
        exact hno_Uhi2_sub_cs_d8 hd2_8 hsub
      · have hd2_9 : sc.ctx.d2 v₂ = 9 := by omega
        have hn7 : sc.ctx.n3 = 7 := hno999 hd2_9
        have hA2_2 : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x).card = 2 := by
          rw [sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega
        obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ c, hv2A⟩), hA2_2]; omega :
          0 < ((univ.filter fun x : Fin 6 => v₂ ∈ sc.A x).erase c).card)
        have hc2ne : c₂ ≠ c := (mem_erase.mp hc2m).1
        have hv2c2 : v₂ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
        have hc2ncs : c₂ ≠ cstar := fun h => by rw [h, sc.hAfix cstar (by rw [hfix]; simp)] at hv2c2; exact notMem_empty _ hv2c2
        have hA2_pair : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c, c₂} :=
          (eq_of_subset_of_card_le (fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv2A⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv2c2⟩)
            (by rw [card_pair hc2ne.symm, hA2_2])).symm
        by_cases hdeg2_1 : sc.degR R v₂ = 1
        ·
          have hwc8 : 8 ≤ sc.ctx.w c := by have := sc.ctx.av_ge_sub v₂ c (sc.not_mem_S_of_mem_A hv2A); omega
          have hwcs8 : 8 ≤ sc.ctx.w cstar := hwc8.trans hw_le_cs
          have hcs_notS2 : v₂ ∉ sc.ctx.S cstar := fun hS2 => by
            have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₂ x) ⊆ {c₂} := fun x hx => by
              by_contra hne2; have hne2' : x ≠ c₂ := fun h => hne2 (mem_singleton.mpr h)
              have hncs : x ≠ cstar := fun h => by subst h; have := sc.ctx.av_zero_of_mem_S hS2; have := (mem_filter.mp hx).2; omega
              have hnc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
              have hnot2 : v₂ ∉ sc.A x := fun h => by
                have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
                rcases mem_insert.mp hm with rfl | hm'; exact hnc rfl; exact hne2' (mem_singleton.mp hm')
              have := (hsw3 v₂ hP2 x hncs hnot2).1; have := (mem_filter.mp hx).2; omega
            have := ((sc.ctx.card_Uhi_ge hP2).2.1 hd2_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
          let S3 := (univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∉ sc.ctx.S x
          have hS3_ge3 : 3 ≤ S3.card := by
            have h1 : (univ \ ({c₂, cstar} : Finset (Fin 6))).card = 4 := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc2ncs]
            have hsp : (univ \ ({c₂, cstar} : Finset (Fin 6))) = S3 ∪ ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) := by
              ext x; simp only [S3, mem_union, mem_filter]; tauto
            have hdj : Disjoint S3 ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) :=
              disjoint_left.mpr fun x h1' h2' => (mem_filter.mp h1').2 (mem_filter.mp h2').2
            have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
            have hi2 : (sc.ctx.inS v₂).card = 1 := by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega
            have hle := card_le_card (show ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) ⊆ sc.ctx.inS v₂ from
              fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
            omega
          obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hS3_ge3
          exact sc.no_three_Slow1_one_w7_of_d9_n7 hn7 hd2_9 hT3c (fun x hx => by
            have hm := mem_filter.mp (hT3sub hx)
            have hne := (mem_sdiff.mp hm.1).2; simp [mem_insert, mem_singleton] at hne
            by_cases hxc : x = c; subst hxc; exact ⟨hm.2, by omega⟩
            have hnot2 : v₂ ∉ sc.A x := fun h => by
              have hmem : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
              rcases mem_insert.mp hmem with rfl | hmem'; exact hxc rfl; exact hne.1 (mem_singleton.mp hmem')
            have := (hsw3 v₂ hP2 x hne.2 hnot2).1; exact ⟨hm.2, by omega⟩)
            (fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this) hcs_notS2 (by omega)
        ·
          have hdeg2_2 : sc.degR R v₂ = 2 := by omega
          have hc2R : c₂ ∈ R := by
            have hsub : (R.filter fun x => v₂ ∈ sc.A x) ⊆ univ.filter fun x : Fin 6 => v₂ ∈ sc.A x :=
              fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
            have heq := eq_of_subset_of_card_le hsub (by rw [hA2_2]; change 2 ≤ sc.degR R v₂; omega)
            exact (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ c₂, hv2c2⟩)).1
          have hwc7 : 7 ≤ sc.ctx.w c := by have := sc.ctx.av_ge_sub v₂ c (sc.not_mem_S_of_mem_A hv2A); omega
          have hwcs7 : 7 ≤ sc.ctx.w cstar := hwc7.trans hw_le_cs
          by_cases hv2Scs : v₂ ∈ sc.ctx.S cstar
          ·
            have h8 := sc.n3_eq8_of_Slow2_ge4_d9 hd2_9 (by
              have h4 : (univ \ ({c₂, cstar} : Finset (Fin 6))).card = 4 := by
                rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc2ncs]
              have hi2_eq : sc.ctx.inS v₂ = {cstar} := (eq_of_subset_of_card_le
                (show ({cstar} : Finset (Fin 6)) ⊆ sc.ctx.inS v₂ from singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv2Scs⟩))
                (by rw [card_singleton]; have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega)).symm
              have hsub : univ \ ({c₂, cstar} : Finset (Fin 6)) ⊆ univ.filter fun x : Fin 6 => v₂ ∉ sc.ctx.S x ∧ sc.ctx.av v₂ x ≤ 2 :=
                fun x hx => by
                  have hne := (mem_sdiff.mp hx).2; simp [mem_insert, mem_singleton] at hne
                  have hnotS : v₂ ∉ sc.ctx.S x := fun h => hne.2 (mem_singleton.mp (hi2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
                  refine mem_filter.mpr ⟨mem_univ x, hnotS, ?_⟩
                  by_cases hxc : x = c; subst hxc; omega
                  have hnot2 : v₂ ∉ sc.A x := fun h => by
                    have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
                    rcases mem_insert.mp hm with rfl | hm'; exact hxc rfl; exact hne.1 (mem_singleton.mp hm')
                  have := (hsw3 v₂ hP2 x hne.2 hnot2).1; omega
              exact h4.ge.trans (card_le_card hsub))
            omega
          · let S3 := (univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∉ sc.ctx.S x
            have hS3_ge3 : 3 ≤ S3.card := by
              have h1 : (univ \ ({c₂, cstar} : Finset (Fin 6))).card = 4 := by
                rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc2ncs]
              have hsp : (univ \ ({c₂, cstar} : Finset (Fin 6))) = S3 ∪ ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) := by
                ext x; simp only [S3, mem_union, mem_filter]; tauto
              have hdj : Disjoint S3 ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) :=
                disjoint_left.mpr fun x h1' h2' => (mem_filter.mp h1').2 (mem_filter.mp h2').2
              have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
              have hi2 : (sc.ctx.inS v₂).card = 1 := by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega
              have hle := card_le_card (show ((univ \ ({c₂, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) ⊆ sc.ctx.inS v₂ from
                fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
              omega
            obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hS3_ge3
            have hbd := sc.Slow2_3_two_w6_d9_bounds hd2_9 hT3c (fun x hx => by
              have hm := mem_filter.mp (hT3sub hx)
              have hne := (mem_sdiff.mp hm.1).2; simp [mem_insert, mem_singleton] at hne
              by_cases hxc : x = c; subst hxc; exact ⟨hm.2, by omega⟩
              have hnot2 : v₂ ∉ sc.A x := fun h => by
                have hmem : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
                rcases mem_insert.mp hmem with rfl | hmem'; exact hxc rfl; exact hne.1 (mem_singleton.mp hmem')
              have := (hsw3 v₂ hP2 x hne.2 hnot2).1; exact ⟨hm.2, by omega⟩)
              hc2ncs (fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this)
              (fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this)
              (sc.not_mem_S_of_mem_A hv2c2) hv2Scs (hR_w6 c₂ hc2R) (by omega)
            omega
    ·
      have hb_eq3 : b = 3 := by omega
      have heq3 : ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b) = sc.A c :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hav0_le : sc.ctx.av v₀ c ≤ degE c v₀ + 1 := by have := (mem_filter.mp (heq3 ▸ hv0A)).2; omega
      have hav1_eq3 : sc.ctx.av v₁ c = 3 := by have := (mem_filter.mp (heq3 ▸ hv1A)).2; omega
      have hav2_le : sc.ctx.av v₂ c ≤ sc.degR R v₂ + 1 := by have := (mem_filter.mp (heq3 ▸ hv2A)).2; rw [hdegE_v2 c] at this; omega
      have hwc_6 := hR_w6 c hcR
      have hwcs_6 : 6 ≤ sc.ctx.w cstar := hwc_6.trans hw_le_cs
      by_cases hd2_8 : sc.ctx.d2 v₂ = 8
      ·
        have hA2_eq : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c, hv2A⟩))
            (by rw [card_singleton, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
        have hi1 : (sc.ctx.inS v₁).card = 1 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
        have hdj_1 : Disjoint ({c, cstar} : Finset (Fin 6)) (sc.ctx.inS v₁) := disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact sc.not_mem_S_of_mem_A hv1A (mem_filter.mp h2).2
          · rw [mem_singleton.mp h1'] at h2; exact hv1_notScs (mem_filter.mp h2).2
        let S3 := univ \ (({c, cstar} : Finset (Fin 6)) ∪ sc.ctx.inS v₁)
        have hS3c : S3.card = 3 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_union_of_disjoint hdj_1, card_pair (hR_ne_cs c hcR), hi1]
        have hS3_av2 : ∀ x ∈ S3, v₁ ∉ sc.ctx.S x ∧ sc.ctx.av v₁ x ≤ 2 := fun x hx => by
          have hnot := (mem_sdiff.mp hx).2
          have hnc : x ≠ c := fun h => hnot (mem_union.mpr (Or.inl (by simp [h])))
          have hncs : x ≠ cstar := fun h => hnot (mem_union.mpr (Or.inl (by simp [h])))
          have hnotS : v₁ ∉ sc.ctx.S x := fun h => hnot (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
          have hnot2 : v₂ ∉ sc.A x := fun h => hnc (mem_singleton.mp (hA2_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
          have hle1 : (sc.A x).card ≤ 1 := by
            have hs : sc.A x ⊆ {v₀} := fun u hu => by
              have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub x hu
              simp only [mem_insert, mem_singleton] at hu3
              rcases hu3 with rfl | rfl | rfl; exact mem_singleton_self _
              exact absurd hu (hnot1_all x hnc); exact absurd hu hnot2
            exact (card_le_card hs).trans (by rw [card_singleton])
          have := (hsw3 v₁ hP1 x hncs (hnot1_all x hnc)).2 hle1; exact ⟨hnotS, by omega⟩
        have ⟨hn8, _, _, _, hwcs_le7⟩ := sc.Slow2_3_two_w6_d9_bounds hd1_9 hS3c hS3_av2
          (hR_ne_cs c hcR) (by simp [S3]) (by simp [S3]) (sc.not_mem_S_of_mem_A hv1A) hv1_notScs hwc_6 hwcs_6
        let S3_3 := S3.filter fun x => 3 ≤ sc.ctx.m x
        have hS3_3_ge2 : 2 ≤ S3_3.card := by
          let S3_2 := S3.filter fun x => sc.ctx.m x ≤ 2
          have hm2_le1 : S3_2.card ≤ 1 := by
            by_contra h2
            obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ S3_2.card)
            obtain ⟨x₁, x₂, hx12, hs2eq⟩ := card_eq_two.mp hs2c
            have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
            have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
            have hpair := sc.ctx.av_add_av_ge v₁ hx12 (hS3_av2 x₁ h1.1).1 (hS3_av2 x₂ h2'.1).1
            have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
            have := (hS3_av2 x₁ h1.1).2; have := (hS3_av2 x₂ h2'.1).2; omega
          have hsp : S3 = S3_2 ∪ S3_3 := by
            ext x; simp only [S3_2, S3_3, mem_union, mem_filter]
            exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
              fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
          have hdj : Disjoint S3_2 S3_3 := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc; omega
        have hsub_inS0 : S3_3 ⊆ sc.ctx.inS v₀ := fun x hx => by
          have hxS3 := (mem_filter.mp hx).1; have hmx3 := (mem_filter.mp hx).2
          have hwx9 : 9 ≤ sc.ctx.w x := by have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m] at hmx3; omega
          refine mem_filter.mpr ⟨mem_univ x, ?_⟩
          by_contra hnotS0
          have := hcstar_maxw x hnotS0 (hS3_av2 x hxS3).1; omega
        have hi0 : (sc.ctx.inS v₀).card ≤ 1 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
        have := card_le_card hsub_inS0; omega
      ·
        have hd2_9 : sc.ctx.d2 v₂ = 9 := by omega
        have hn7 : sc.ctx.n3 = 7 := hno999 hd2_9
        have hA2_2 : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x).card = 2 := by
          rw [sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega
        obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ c, hv2A⟩), hA2_2]; omega :
          0 < ((univ.filter fun x : Fin 6 => v₂ ∈ sc.A x).erase c).card)
        have hc2ne : c₂ ≠ c := (mem_erase.mp hc2m).1
        have hv2c2 : v₂ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
        have hc2ncs : c₂ ≠ cstar := fun h => by rw [h, sc.hAfix cstar (by rw [hfix]; simp)] at hv2c2; exact notMem_empty _ hv2c2
        have hA2_pair : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c, c₂} :=
          (eq_of_subset_of_card_le (fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv2A⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv2c2⟩)
            (by rw [card_pair hc2ne.symm, hA2_2])).symm
        have hx_av1_le2 : ∀ x : Fin 6, x ≠ c → x ≠ c₂ → x ≠ cstar → sc.ctx.av v₁ x ≤ 2 := fun x h1 h2 h3 => by
          have hnot2 : v₂ ∉ sc.A x := fun h => by
            have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
            rcases mem_insert.mp hm with rfl | hm'; exact h1 rfl; exact h2 (mem_singleton.mp hm')
          have hle1 : (sc.A x).card ≤ 1 := by
            have hs : sc.A x ⊆ {v₀} := fun u hu => by
              have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub x hu
              simp only [mem_insert, mem_singleton] at hu3
              rcases hu3 with rfl | rfl | rfl; exact mem_singleton_self _
              exact absurd hu (hnot1_all x h1); exact absurd hu hnot2
            exact (card_le_card hs).trans (by rw [card_singleton])
          have := (hsw3 v₁ hP1 x h3 (hnot1_all x h1)).2 hle1; omega
        by_cases hv1Sc2 : v₁ ∈ sc.ctx.S c₂
        ·
          have hi1_eq : sc.ctx.inS v₁ = {c₂} := (eq_of_subset_of_card_le
            (show ({c₂} : Finset (Fin 6)) ⊆ sc.ctx.inS v₁ from singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hv1Sc2⟩))
            (by rw [card_singleton]; have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega)).symm
          let S3 := univ \ ({c, c₂, cstar} : Finset (Fin 6))
          have h3c : ({c, c₂, cstar} : Finset (Fin 6)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hc2ne.symm, hR_ne_cs c hcR]), card_pair hc2ncs]
          have hS3c : S3.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h3c]
          have hbd := sc.Slow2_3_two_w6_d9_bounds hd1_9 hS3c (fun x hx => by
            have hne := (mem_sdiff.mp hx).2; simp [mem_insert, mem_singleton] at hne
            have hnotS : v₁ ∉ sc.ctx.S x := fun h => hne.2.1 (mem_singleton.mp (hi1_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            exact ⟨hnotS, hx_av1_le2 x hne.1 hne.2.1 hne.2.2⟩)
            (hR_ne_cs c hcR) (by simp [S3]) (by simp [S3]) (sc.not_mem_S_of_mem_A hv1A) hv1_notScs hwc_6 hwcs_6
          omega
        ·
          by_cases hav2_le2 : sc.ctx.av v₂ c ≤ 2
          ·
            have hcs_notS2 : v₂ ∉ sc.ctx.S cstar := fun hS2 => by
              have h8 := sc.n3_eq8_of_Slow2_ge4_d9 hd2_9 (by
                have h4 : (univ \ ({c₂, cstar} : Finset (Fin 6))).card = 4 := by
                  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hc2ncs]
                have hi2_eq : sc.ctx.inS v₂ = {cstar} := (eq_of_subset_of_card_le
                  (show ({cstar} : Finset (Fin 6)) ⊆ sc.ctx.inS v₂ from singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hS2⟩))
                  (by rw [card_singleton]; have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega)).symm
                have hsub : univ \ ({c₂, cstar} : Finset (Fin 6)) ⊆ univ.filter fun x : Fin 6 => v₂ ∉ sc.ctx.S x ∧ sc.ctx.av v₂ x ≤ 2 :=
                  fun x hx => by
                    have hne := (mem_sdiff.mp hx).2; simp [mem_insert, mem_singleton] at hne
                    have hnotS : v₂ ∉ sc.ctx.S x := fun h => hne.2 (mem_singleton.mp (hi2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
                    refine mem_filter.mpr ⟨mem_univ x, hnotS, ?_⟩
                    by_cases hxc : x = c; subst hxc; omega
                    have hnot2 : v₂ ∉ sc.A x := fun h => by
                      have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
                      rcases mem_insert.mp hm with rfl | hm'; exact hxc rfl; exact hne.1 (mem_singleton.mp hm')
                    have := (hsw3 v₂ hP2 x hne.2 hnot2).1; omega
                exact h4.ge.trans (card_le_card hsub))
              omega
            have hwc7 : 7 ≤ sc.ctx.w c := by have := sc.ctx.av_ge_sub v₂ c (sc.not_mem_S_of_mem_A hv2A); omega
            have hwcs7 : 7 ≤ sc.ctx.w cstar := hwc7.trans hw_le_cs
            have hmcs2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
            obtain ⟨c_s2, hcs2_eq⟩ := card_eq_one.mp (by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega : (sc.ctx.inS v₂).card = 1)
            have hcs2_m : c_s2 ∈ sc.ctx.inS v₂ := hcs2_eq ▸ mem_singleton_self c_s2
            let U3 := univ \ ({c, c₂, cstar} : Finset (Fin 6))
            have h3c : ({c, c₂, cstar} : Finset (Fin 6)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hc2ne.symm, hR_ne_cs c hcR]), card_pair hc2ncs]
            have hU3c : U3.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h3c]
            have hS2_ge2 : 2 ≤ (U3.erase c_s2).card := by have := card_le_card_erase_add_one U3 c_s2; omega
            obtain ⟨S2, hS2sub, hS2c⟩ := exists_subset_card_eq hS2_ge2
            obtain ⟨x₁, x₂, hx12, hS2eq⟩ := card_eq_two.mp hS2c
            have hx1m := mem_erase.mp (hS2sub (hS2eq ▸ mem_insert_self _ _))
            have hx2m := mem_erase.mp (hS2sub (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
            have hx1ne : x₁ ≠ c ∧ x₁ ≠ c₂ ∧ x₁ ≠ cstar := by have := (mem_sdiff.mp hx1m.2).2; simp [mem_insert, mem_singleton] at this; exact this
            have hx2ne : x₂ ≠ c ∧ x₂ ≠ c₂ ∧ x₂ ≠ cstar := by have := (mem_sdiff.mp hx2m.2).2; simp [mem_insert, mem_singleton] at this; exact this
            have hx1notS : v₂ ∉ sc.ctx.S x₁ := fun h => hx1m.1 (mem_singleton.mp (hcs2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            have hx2notS : v₂ ∉ sc.ctx.S x₂ := fun h => hx2m.1 (mem_singleton.mp (hcs2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            have hx_av2_le1 : ∀ x, x ≠ c → x ≠ c₂ → x ≠ cstar → sc.ctx.av v₂ x ≤ 1 := fun x h1 h2 h3 => by
              have hnot2 : v₂ ∉ sc.A x := fun h => by
                have hm : x ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
                rcases mem_insert.mp hm with rfl | hm'; exact h1 rfl; exact h2 (mem_singleton.mp hm')
              have hle1 : (sc.A x).card ≤ 1 := by
                have hs : sc.A x ⊆ {v₀} := fun u hu => by
                  have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub x hu
                  simp only [mem_insert, mem_singleton] at hu3
                  rcases hu3 with rfl | rfl | rfl; exact mem_singleton_self _
                  exact absurd hu (hnot1_all x h1); exact absurd hu hnot2
                exact (card_le_card hs).trans (by rw [card_singleton])
              have := (hsw3 v₂ hP2 x h3 hnot2).2 hle1; omega
            have hx1_av1 := hx_av2_le1 x₁ hx1ne.1 hx1ne.2.1 hx1ne.2.2
            have hx2_av1 := hx_av2_le1 x₂ hx2ne.1 hx2ne.2.1 hx2ne.2.2
            have hx1_w8 : 8 ≤ sc.ctx.w x₁ := by have := sc.ctx.av_ge_sub v₂ x₁ hx1notS; omega
            have hx2_w8 : 8 ≤ sc.ctx.w x₂ := by have := sc.ctx.av_ge_sub v₂ x₂ hx2notS; omega
            have hx1_m2 : 2 ≤ sc.ctx.m x₁ := by have := sc.ctx.hw_eq x₁; dsimp only [Ctx6H2.m]; omega
            have hx2_m2 : 2 ≤ sc.ctx.m x₂ := by have := sc.ctx.hw_eq x₂; dsimp only [Ctx6H2.m]; omega
            have hpair := sc.ctx.av_add_av_ge v₂ hx12 hx1notS hx2notS
            have hsum_x_ge6 : 6 ≤ sc.ctx.m x₁ + sc.ctx.m x₂ := by
              by_contra hlt
              by_cases h1 : sc.ctx.m x₁ ≤ 2
              · have h2 : sc.ctx.m x₂ ≤ 3 := by omega
                have := Nat.mul_le_mul h1 h2; omega
              · have h2 : sc.ctx.m x₂ ≤ 2 := by omega
                have h1' : sc.ctx.m x₁ ≤ 3 := by omega
                have := Nat.mul_le_mul h1' h2; omega
            have hmc2 : 2 ≤ sc.ctx.m c := by have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
            let T4 : Finset (Fin 6) := {c, cstar, x₁, x₂}
            have hT4c : T4.card = 4 := by
              rw [card_insert_of_notMem (by simp [hR_ne_cs c hcR, hx1ne.1.symm, hx2ne.1.symm]),
                card_insert_of_notMem (by simp [hx1ne.2.2.symm, hx2ne.2.2.symm]), card_pair hx12]
            have hsum_T4 : 10 ≤ ∑ y ∈ T4, sc.ctx.m y := by
              rw [sum_insert (by simp [hR_ne_cs c hcR, hx1ne.1.symm, hx2ne.1.symm]),
                sum_insert (by simp [hx1ne.2.2.symm, hx2ne.2.2.symm]), sum_pair hx12]; omega
            have hsumCm : 2 ≤ ∑ y ∈ T4ᶜ, sc.ctx.m y := by
              have hc : T4ᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, hT4c]
              calc 2 = ∑ _y ∈ T4ᶜ, 1 := by rw [sum_const, smul_eq_mul, hc]
                _ ≤ ∑ y ∈ T4ᶜ, sc.ctx.m y := sum_le_sum fun y _ => sc.ctx.m_ge1 y
            have haddm := sum_add_sum_compl T4 sc.ctx.m; have := sc.ctx.sum_m_eq
            have hmc_eq2 : sc.ctx.m c = 2 := by
              rw [sum_insert (by simp [hR_ne_cs c hcR, hx1ne.1.symm, hx2ne.1.symm]),
                sum_insert (by simp [hx1ne.2.2.symm, hx2ne.2.2.symm]), sum_pair hx12] at haddm; omega
            have hx1_m3 : 3 ≤ sc.ctx.m x₁ := by
              by_contra hlt; have h2 : sc.ctx.m x₁ = 2 := by omega
              have hp := sc.ctx.av_add_av_ge v₂ hx1ne.1.symm (sc.not_mem_S_of_mem_A hv2A) hx1notS
              rw [hmc_eq2, h2] at hp; omega
            have hx2_m3 : 3 ≤ sc.ctx.m x₂ := by
              by_contra hlt; have h2 : sc.ctx.m x₂ = 2 := by omega
              have hp := sc.ctx.av_add_av_ge v₂ hx2ne.1.symm (sc.not_mem_S_of_mem_A hv2A) hx2notS
              rw [hmc_eq2, h2] at hp; omega
            have hcs2_nT4 : c_s2 ∉ T4 := by
              have hne_c : c_s2 ≠ c := fun h => sc.not_mem_S_of_mem_A hv2A (h ▸ (mem_filter.mp hcs2_m).2)
              have hne_cs : c_s2 ≠ cstar := fun h => hcs_notS2 (h ▸ (mem_filter.mp hcs2_m).2)
              simp [T4, hne_c, hne_cs, hx1m.1.symm, hx2m.1.symm]
            have hm_s2 : sc.ctx.m c_s2 = 1 := by
              have hmem : c_s2 ∈ T4ᶜ := mem_compl.mpr hcs2_nT4
              by_contra hne1; have hge2 : 2 ≤ sc.ctx.m c_s2 := by have := sc.ctx.m_ge1 c_s2; omega
              have h3 : 3 ≤ ∑ y ∈ T4ᶜ, sc.ctx.m y := by
                rw [← insert_erase hmem, sum_insert (notMem_erase _ _)]
                have hc1 : (T4ᶜ.erase c_s2).card = 1 := by rw [card_erase_of_mem hmem, card_compl, Fintype.card_fin, hT4c]
                have s1 : 1 ≤ ∑ y ∈ T4ᶜ.erase c_s2, sc.ctx.m y := by
                  calc 1 = ∑ _y ∈ T4ᶜ.erase c_s2, 1 := by rw [sum_const, smul_eq_mul, hc1]
                    _ ≤ ∑ y ∈ T4ᶜ.erase c_s2, sc.ctx.m y := sum_le_sum fun y _ => sc.ctx.m_ge1 y
                omega
              omega
            have ha_s2 : 1 ≤ sc.ctx.a c_s2 := sc.ctx.a_pos_of_d3_zero (by have := sc.ctx.deg12 v₂; omega) (mem_filter.mp hcs2_m).2
            have hw_s2 : sc.ctx.w c_s2 = 4 := by have := sc.ctx.hw_eq c_s2; dsimp only [Ctx6H2.m] at hm_s2; omega
            have hx1_w11 : 11 ≤ sc.ctx.w x₁ := by
              have hbon := sc.ctx.av_ge_bonus_single v₂ x₁ c_s2 hx1notS (mem_filter.mp hcs2_m).2 hm_s2
              have := sc.ctx.hw_eq x₁; have := sc.ctx.ha_le2 x₁; dsimp only [Ctx6H2.m] at hx1_m3; split_ifs at hbon <;> omega
            have hx2_w11 : 11 ≤ sc.ctx.w x₂ := by
              have hbon := sc.ctx.av_ge_bonus_single v₂ x₂ c_s2 hx2notS (mem_filter.mp hcs2_m).2 hm_s2
              have := sc.ctx.hw_eq x₂; have := sc.ctx.ha_le2 x₂; dsimp only [Ctx6H2.m] at hx2_m3; split_ifs at hbon <;> omega
            let T5 := insert c_s2 T4
            have hT5c : T5.card = 5 := by rw [card_insert_of_notMem hcs2_nT4, hT4c]
            have hsum_T5 : 40 ≤ ∑ y ∈ T5, sc.ctx.w y := by
              rw [sum_insert hcs2_nT4, sum_insert (by simp [hR_ne_cs c hcR, hx1ne.1.symm, hx2ne.1.symm]),
                sum_insert (by simp [hx1ne.2.2.symm, hx2ne.2.2.symm]), sum_pair hx12]; omega
            have hsumCw : 3 ≤ ∑ y ∈ T5ᶜ, sc.ctx.w y := by
              have hc : T5ᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hT5c]
              calc 3 = ∑ _y ∈ T5ᶜ, 3 := by rw [sum_const, smul_eq_mul, hc]
                _ ≤ ∑ y ∈ T5ᶜ, sc.ctx.w y := sum_le_sum fun y _ => sc.ctx.hw_ge3 y
            have haddw := sum_add_sum_compl T5 sc.ctx.w; have := sc.ctx.sum_w_eq; omega
          ·
            have hdeg2_2 : sc.degR R v₂ = 2 := by
              have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; omega
            have hav2_3 : sc.ctx.av v₂ c = 3 := by omega
            have hc2R : c₂ ∈ R := by
              have hsub : (R.filter fun x => v₂ ∈ sc.A x) ⊆ univ.filter fun x : Fin 6 => v₂ ∈ sc.A x :=
                fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
              have heq := eq_of_subset_of_card_le hsub (by rw [hA2_2]; change 2 ≤ sc.degR R v₂; omega)
              exact (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ c₂, hv2c2⟩)).1
            have hwc2_6 := hR_w6 c₂ hc2R
            obtain ⟨c_s1, hcs1_eq⟩ := card_eq_one.mp (by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega : (sc.ctx.inS v₁).card = 1)
            have hcs1_m : c_s1 ∈ sc.ctx.inS v₁ := hcs1_eq ▸ mem_singleton_self c_s1
            let U3 := univ \ ({c, c₂, cstar} : Finset (Fin 6))
            have h3c : ({c, c₂, cstar} : Finset (Fin 6)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hc2ne.symm, hR_ne_cs c hcR]), card_pair hc2ncs]
            have hU3c : U3.card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h3c]
            have hcs1_U3 : c_s1 ∈ U3 := mem_sdiff.mpr ⟨mem_univ _, by
              simp only [mem_insert, mem_singleton]; push Not
              exact ⟨fun h => sc.not_mem_S_of_mem_A hv1A (h ▸ (mem_filter.mp hcs1_m).2),
                fun h => hv1Sc2 (h ▸ (mem_filter.mp hcs1_m).2), fun h => hv1_notScs (h ▸ (mem_filter.mp hcs1_m).2)⟩⟩
            let S2 := U3.erase c_s1
            have hS2c : S2.card = 2 := by rw [card_erase_of_mem hcs1_U3, hU3c]
            obtain ⟨x₁, x₂, hx12, hS2eq⟩ := card_eq_two.mp hS2c
            have hx1m := mem_erase.mp (hS2eq ▸ mem_insert_self _ _)
            have hx2m := mem_erase.mp (hS2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hx1ne : x₁ ≠ c ∧ x₁ ≠ c₂ ∧ x₁ ≠ cstar := by have := (mem_sdiff.mp hx1m.2).2; simp [mem_insert, mem_singleton] at this; exact this
            have hx2ne : x₂ ≠ c ∧ x₂ ≠ c₂ ∧ x₂ ≠ cstar := by have := (mem_sdiff.mp hx2m.2).2; simp [mem_insert, mem_singleton] at this; exact this
            have hx1notS1 : v₁ ∉ sc.ctx.S x₁ := fun h => hx1m.1 (mem_singleton.mp (hcs1_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            have hx2notS1 : v₁ ∉ sc.ctx.S x₂ := fun h => hx2m.1 (mem_singleton.mp (hcs1_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            have hx1_av1 := hx_av1_le2 x₁ hx1ne.1 hx1ne.2.1 hx1ne.2.2
            have hx2_av1 := hx_av1_le2 x₂ hx2ne.1 hx2ne.2.1 hx2ne.2.2
            have hx1_m2 : 2 ≤ sc.ctx.m x₁ := by have := sc.ctx.av_ge_sub v₁ x₁ hx1notS1; have := sc.ctx.hw_eq x₁; dsimp only [Ctx6H2.m]; omega
            have hx2_m2 : 2 ≤ sc.ctx.m x₂ := by have := sc.ctx.av_ge_sub v₁ x₂ hx2notS1; have := sc.ctx.hw_eq x₂; dsimp only [Ctx6H2.m]; omega
            have hpair_x := sc.ctx.av_add_av_ge v₁ hx12 hx1notS1 hx2notS1
            have hsum_x_5 : 5 ≤ sc.ctx.m x₁ + sc.ctx.m x₂ := by
              by_contra hlt
              have a1 : sc.ctx.m x₁ ≤ 2 := by omega
              have a2 : sc.ctx.m x₂ ≤ 2 := by omega
              have := Nat.mul_le_mul a1 a2; omega
            have hmc2 : 2 ≤ sc.ctx.m c := by have := sc.ctx.hw_eq c; dsimp only [Ctx6H2.m]; omega
            have hmc2_2 : 2 ≤ sc.ctx.m c₂ := by have := sc.ctx.hw_eq c₂; dsimp only [Ctx6H2.m]; omega
            have hmcs2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
            have haddm := sum_add_sum_compl ({c, c₂, cstar} : Finset (Fin 6)) sc.ctx.m
            have hU3_eq : U3 = ({c, c₂, cstar} : Finset (Fin 6))ᶜ := by ext x; simp [U3]
            rw [← hU3_eq, sum_insert (by simp [hc2ne.symm, hR_ne_cs c hcR]), sum_pair hc2ncs, sc.ctx.sum_m_eq] at haddm
            have hU3m : ∑ y ∈ U3, sc.ctx.m y = sc.ctx.m c_s1 + (sc.ctx.m x₁ + sc.ctx.m x₂) := by
              rw [← insert_erase hcs1_U3, sum_insert (notMem_erase _ _)]; change sc.ctx.m c_s1 + ∑ y ∈ S2, sc.ctx.m y = _
              rw [hS2eq, sum_pair hx12]
            have hm_s1 : sc.ctx.m c_s1 = 1 := by have := sc.ctx.m_ge1 c_s1; omega
            have hm_cs_eq2 : sc.ctx.m cstar = 2 := by omega
            have hm_c2_eq2 : sc.ctx.m c₂ = 2 := by omega
            have ha_s1 : 1 ≤ sc.ctx.a c_s1 := sc.ctx.a_pos_of_d3_zero (by have := sc.ctx.deg12 v₁; omega) (mem_filter.mp hcs1_m).2
            have hw_s1 : sc.ctx.w c_s1 = 4 := by have := sc.ctx.hw_eq c_s1; dsimp only [Ctx6H2.m] at hm_s1; omega
            have hwcs_le8 : sc.ctx.w cstar ≤ 8 := by have := sc.ctx.hw_eq cstar; have := sc.ctx.ha_le2 cstar; dsimp only [Ctx6H2.m] at hm_cs_eq2; omega
            have hcs1_ne : c_s1 ≠ c ∧ c_s1 ≠ c₂ ∧ c_s1 ≠ cstar := by have := (mem_sdiff.mp hcs1_U3).2; simp [mem_insert, mem_singleton] at this; exact this
            have hcs1_inS2 : v₂ ∈ sc.ctx.S c_s1 := by
              by_contra hnotS2
              have hnot2 : v₂ ∉ sc.A c_s1 := fun h => by
                have hm : c_s1 ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ _, h⟩
                rcases mem_insert.mp hm with rfl | hm'; exact hcs1_ne.1 rfl; exact hcs1_ne.2.1 (mem_singleton.mp hm')
              have hle1 : (sc.A c_s1).card ≤ 1 := by
                have hs : sc.A c_s1 ⊆ {v₀} := fun u hu => by
                  have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c_s1 hu
                  simp only [mem_insert, mem_singleton] at hu3
                  rcases hu3 with rfl | rfl | rfl; exact mem_singleton_self _
                  exact absurd hu (hnot1_all c_s1 hcs1_ne.1); exact absurd hu hnot2
                exact (card_le_card hs).trans (by rw [card_singleton])
              have := (hsw3 v₂ hP2 c_s1 hcs1_ne.2.2 hnot2).2 hle1; have := sc.ctx.av_ge_sub v₂ c_s1 hnotS2; omega
            have hi2_eq : sc.ctx.inS v₂ = {c_s1} := (eq_of_subset_of_card_le
              (show ({c_s1} : Finset (Fin 6)) ⊆ sc.ctx.inS v₂ from singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hcs1_inS2⟩))
              (by rw [card_singleton]; have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega)).symm
            have hex_hilo : ∃ x_hi x_lo : Fin 6, ({x_hi, x_lo} : Finset (Fin 6)) = {x₁, x₂} ∧
                x_hi ≠ x_lo ∧ sc.ctx.m x_hi = 3 ∧ sc.ctx.m x_lo = 2 ∧ 10 ≤ sc.ctx.w x_hi ∧
                v₁ ∉ sc.ctx.S x_hi ∧ v₂ ∉ sc.ctx.S x_lo ∧ x_lo ≠ c ∧ x_lo ≠ c₂ ∧ x_lo ≠ cstar := by
              by_cases h1 : 3 ≤ sc.ctx.m x₁
              · have h1_eq : sc.ctx.m x₁ = 3 := by omega
                have h2_eq : sc.ctx.m x₂ = 2 := by omega
                have hw10 : 10 ≤ sc.ctx.w x₁ := by
                  have hbon := sc.ctx.av_ge_bonus_single v₁ x₁ c_s1 hx1notS1 (mem_filter.mp hcs1_m).2 hm_s1
                  have := sc.ctx.hw_eq x₁; have := sc.ctx.ha_le2 x₁; dsimp only [Ctx6H2.m] at h1_eq; split_ifs at hbon <;> omega
                have hx2_notS2 : v₂ ∉ sc.ctx.S x₂ := fun h => hx2m.1 (mem_singleton.mp (hi2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
                exact ⟨x₁, x₂, rfl, hx12, h1_eq, h2_eq, hw10, hx1notS1, hx2_notS2, hx2ne.1, hx2ne.2.1, hx2ne.2.2⟩
              · have h1_eq : sc.ctx.m x₁ = 2 := by omega
                have h2_eq : sc.ctx.m x₂ = 3 := by omega
                have hw10 : 10 ≤ sc.ctx.w x₂ := by
                  have hbon := sc.ctx.av_ge_bonus_single v₁ x₂ c_s1 hx2notS1 (mem_filter.mp hcs1_m).2 hm_s1
                  have := sc.ctx.hw_eq x₂; have := sc.ctx.ha_le2 x₂; dsimp only [Ctx6H2.m] at h2_eq; split_ifs at hbon <;> omega
                have hx1_notS2 : v₂ ∉ sc.ctx.S x₁ := fun h => hx1m.1 (mem_singleton.mp (hi2_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
                exact ⟨x₂, x₁, pair_comm _ _, hx12.symm, h2_eq, h1_eq, hw10, hx2notS1, hx1_notS2, hx1ne.1, hx1ne.2.1, hx1ne.2.2⟩
            obtain ⟨x_hi, x_lo, hpair_hl, hhl_ne, _, hmlo2, hwhi10, hhi_notS1, hlo_notS2, hlo_nc, hlo_nc2, hlo_ncs⟩ := hex_hilo
            have hhi_inS0 : v₀ ∈ sc.ctx.S x_hi := by
              by_contra hnotS0; have := hcstar_maxw x_hi hnotS0 hhi_notS1; omega
            have hd0_le10 : sc.ctx.d2 v₀ ≤ 10 := by
              have hpos : 1 ≤ (sc.ctx.inS v₀).card := card_pos.mpr ⟨x_hi, mem_filter.mpr ⟨mem_univ _, hhi_inS0⟩⟩
              have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
            have hi0_eq : sc.ctx.inS v₀ = {x_hi} := (eq_of_subset_of_card_le
              (show ({x_hi} : Finset (Fin 6)) ⊆ sc.ctx.inS v₀ from singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hhi_inS0⟩))
              (by rw [card_singleton]; have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega)).symm
            have hcs1_ne_hi : c_s1 ≠ x_hi := fun h => by subst h; omega
            have hcs1_notS0 : v₀ ∉ sc.ctx.S c_s1 := fun h => hcs1_ne_hi (mem_singleton.mp (hi0_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
            by_cases hv0_cs1 : v₀ ∈ sc.A c_s1
            ·
              have hA0_pair : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x) = {c, c_s1} := by
                have hle2 : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).card ≤ 2 := by rw [sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega
                exact (eq_of_subset_of_card_le (fun x hx => by
                  rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv0A⟩
                  rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv0_cs1⟩)
                  (by rw [card_pair hcs1_ne.1.symm]; omega)).symm
              have hv0_nc2 : v₀ ∉ sc.A c₂ := fun h => by
                have hm : c₂ ∈ ({c, c_s1} : Finset (Fin 6)) := hA0_pair ▸ mem_filter.mpr ⟨mem_univ _, h⟩
                rcases mem_insert.mp hm with rfl | hm'; exact hc2ne rfl; exact hcs1_ne.2.1 (mem_singleton.mp hm').symm
              have hAc2_sub : sc.A c₂ ⊆ {v₂} := fun u hu => by
                have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c₂ hu
                simp only [mem_insert, mem_singleton] at hu3
                rcases hu3 with rfl | rfl | rfl; exact absurd hu hv0_nc2; exact absurd hu (hnot1_all c₂ hc2ne); exact mem_singleton_self _
              have hav2_c2_1 : sc.ctx.av v₂ c₂ = 1 := by
                have h1 := sc.hAval c₂ v₂ hv2c2
                by_contra hge2; obtain ⟨b', hb1', hble', hbcard'⟩ := hall c₂ hc2R
                have hle1 : (sc.A c₂).card ≤ 1 := (card_le_card hAc2_sub).trans (by rw [card_singleton])
                have hemp : (sc.A c₂).filter (fun u => sc.ctx.av u c₂ + 1 < degE c₂ u + b') = ∅ := by
                  rw [filter_eq_empty_iff]; intro u hu; rw [mem_singleton.mp (hAc2_sub hu), hdegE_v2 c₂]; omega
                change b' ≤ ((sc.A c₂).filter fun u => sc.ctx.av u c₂ + 1 < degE c₂ u + b').card at hbcard'
                rw [hemp, card_empty] at hbcard'; omega
              have hlo_not2 : v₂ ∉ sc.A x_lo := fun h => by
                have hm : x_lo ∈ ({c, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ _, h⟩
                rcases mem_insert.mp hm with rfl | hm'; exact hlo_nc rfl; exact hlo_nc2 (mem_singleton.mp hm')
              have hlo_le1 : (sc.A x_lo).card ≤ 1 := by
                have hs : sc.A x_lo ⊆ {v₀} := fun u hu => by
                  have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub x_lo hu
                  simp only [mem_insert, mem_singleton] at hu3
                  rcases hu3 with rfl | rfl | rfl; exact mem_singleton_self _
                  exact absurd hu (hnot1_all x_lo hlo_nc); exact absurd hu hlo_not2
                exact (card_le_card hs).trans (by rw [card_singleton])
              have hlo_av2 : sc.ctx.av v₂ x_lo ≤ 2 := by have := (hsw3 v₂ hP2 x_lo hlo_ncs hlo_not2).2 hlo_le1; omega
              have hpair := sc.ctx.av_add_av_ge v₂ hlo_nc2.symm (sc.not_mem_S_of_mem_A hv2c2) hlo_notS2
              rw [hm_c2_eq2, hmlo2] at hpair; omega
            ·
              have hle1 : (sc.A c_s1).card ≤ 1 := by
                have hemp : sc.A c_s1 = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro u hu
                  have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c_s1 hu
                  simp only [mem_insert, mem_singleton] at hu3
                  rcases hu3 with rfl | rfl | rfl; exact hv0_cs1 hu; exact hnot1_all c_s1 hcs1_ne.1 hu
                  exact sc.not_mem_S_of_mem_A hu hcs1_inS2
                rw [hemp, card_empty]; omega
              have h1 := (hsw3 v₀ hP0 c_s1 hcs1_ne.2.2 hv0_cs1).2 hle1
              have h2 := sc.ctx.av_ge_sub v₀ c_s1 hcs1_notS0
              have h3 := hdegE_le c v₀ hP0; omega

set_option maxHeartbeats 800000 in
lemma P3B_eff_hex_good0 {cstar : Fin 6} (hfix : sc.fix_mask = {cstar})
    {v₀ v₁ v₂ : Fin 13} (hPeq : sc.ctx.P = {v₀, v₁, v₂})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hd01 : sc.ctx.d2 v₁ ≤ sc.ctx.d2 v₀) (hd12 : sc.ctx.d2 v₂ ≤ sc.ctx.d2 v₁)
    (hsum_d2 : 2 * (sc.ctx.d2 v₀ + sc.ctx.d2 v₁ + sc.ctx.d2 v₂) ≤ 102 - 6 * sc.ctx.n3)
    (hneed : ∀ v ∈ sc.ctx.P, sc.need v =
      if v = v₀ then sc.ctx.d2 v₀ - 8 else if v = v₁ then sc.ctx.d2 v₁ - 8 else sc.ctx.d2 v₂ - 7)
    (hv0_notScs : v₀ ∉ sc.ctx.S cstar) (hv1_notScs : v₁ ∉ sc.ctx.S cstar)
    (hcstar_maxw : ∀ c : Fin 6, v₀ ∉ sc.ctx.S c → v₁ ∉ sc.ctx.S c → sc.ctx.w c ≤ sc.ctx.w cstar)
    (hno999 : sc.ctx.d2 v₂ = 9 → sc.ctx.n3 = 7)
    (R : Finset (Fin 6)) (_hRne : R.Nonempty) (hcs_nR : cstar ∉ R)
    (hall : ∀ c ∈ R, ∃ b, 1 ≤ b ∧ b ≤ (sc.A c).card ∧
      b ≤ ((sc.A c).filter fun v => sc.ctx.av v c + 1 <
        sc.degR R v + (if v ∈ ({v₀, v₁} : Block13) ∧ Disjoint ({v₀, v₁} : Block13) (sc.ctx.S c) then 1 else 0) + b).card)
    (_hR_le2 : ∀ c ∈ R, (sc.A c).card ≤ 2) :
    1 ≤ sc.degR R v₀ → ∃ c ∈ R, v₀ ∈ sc.A c ∧
      sc.degR R v₀ + (if v₀ ∈ ({v₀, v₁} : Block13) ∧ Disjoint ({v₀, v₁} : Block13) (sc.ctx.S c) then 1 else 0) ≤ sc.ctx.av v₀ c := by
  let e0 : Block13 := {v₀, v₁}
  let degE (c : Fin 6) (v : Fin 13) : ℕ := sc.degR R v + (if v ∈ e0 ∧ Disjoint e0 (sc.ctx.S c) then 1 else 0)
  have hP0 : v₀ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP1 : v₁ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP2 : v₂ ∈ sc.ctx.P := hPeq ▸ by simp
  have hd0_ge8 := sc.ctx.d2_ge8_of_mem_P hP0
  have hd1_ge8 := sc.ctx.d2_ge8_of_mem_P hP1
  have hd2_ge8 := sc.ctx.d2_ge8_of_mem_P hP2
  have hd1_le9 : sc.ctx.d2 v₁ ≤ 9 := by by_contra h10; exact h01 (sc.ctx.Q10_unique (by omega) (by omega))
  have hd0_le12 := sc.ctx.d2_le12 v₀; have hd0_ne11 := sc.ctx.d2_ne11 v₀
  have hR_ne_cs : ∀ c ∈ R, c ≠ cstar := fun c hcR h => hcs_nR (h ▸ hcR)
  have hdisj_iff : ∀ c : Fin 6, Disjoint e0 (sc.ctx.S c) ↔ v₀ ∉ sc.ctx.S c ∧ v₁ ∉ sc.ctx.S c := fun c => by
    constructor
    · intro h; exact ⟨fun h0 => disjoint_left.mp h (by simp [e0]) h0, fun h1 => disjoint_left.mp h (by simp [e0]) h1⟩
    · rintro ⟨h0, h1⟩; exact disjoint_left.mpr fun x hx hS => by
        rcases mem_insert.mp hx with rfl | hx'; exact h0 hS; rw [mem_singleton.mp hx'] at hS; exact h1 hS
  have hdegE_le : ∀ c v, v ∈ sc.ctx.P → degE c v ≤ sc.ctx.d2 v - 7 := fun c v hvP => by
    have h1 := sc.degR_le_need (R := R) hvP
    have hv3 : v ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ hvP; simp only [mem_insert, mem_singleton] at hv3
    dsimp only [degE]; rw [hneed v hvP] at h1
    rcases hv3 with rfl | rfl | rfl <;> split_ifs <;> simp [e0, h01.symm, h02.symm, h12.symm] at * <;> omega
  have hdegE_v2 : ∀ c, degE c v₂ = sc.degR R v₂ := fun c => by
    dsimp only [degE]; rw [if_neg (by simp [e0, h02.symm, h12.symm]), add_zero]
  have hAc_le3 : ∀ c : Fin 6, (sc.A c).card ≤ 3 := fun c =>
    (card_le_card (sc.hAsub c)).trans (by rw [hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
  have hAc_ne : ∀ c ∈ R, 1 ≤ (sc.A c).card := fun c hcR => by
    obtain ⟨b, hb1, hble, _⟩ := hall c hcR; omega
  have hR_w6 : ∀ c ∈ R, 6 ≤ sc.ctx.w c := fun c hcR => by
    by_contra hlt5
    have hw4 : sc.ctx.w c ≤ 4 := by have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; omega
    obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
    have hle3 : b ≤ 3 := hble.trans (hAc_le3 c)
    have hemp : (sc.A c).filter (fun v => sc.ctx.av v c + 1 < degE c v + b) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hvA
      have hvP := sc.hAsub c hvA
      have h1 := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      have h2 := hdegE_le c v hvP; have h3 := sc.ctx.d2_ge8_of_mem_P hvP; omega
    change b ≤ ((sc.A c).filter fun v => sc.ctx.av v c + 1 < degE c v + b).card at hbcard
    rw [hemp, card_empty] at hbcard; omega
  have hno_Uhi2_sub_cs_d8 : ∀ {v : Fin 13}, sc.ctx.d2 v = 8 →
      (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c) ⊆ {cstar} → False := fun {v} hd8 hsub => by
    let T := univ \ (sc.ctx.inS v₀ ∪ sc.ctx.inS v₁)
    have hT2 : 2 ≤ T.card := by
      have hi0 : (sc.ctx.inS v₀).card ≤ 2 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
      have hi1 : (sc.ctx.inS v₁).card ≤ 2 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
      have hu := card_union_le (sc.ctx.inS v₀) (sc.ctx.inS v₁)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    exact sc.no_w_le_cstar_two_of_Uhi2_sub_cstar_d8 hd8 hsub hT2 fun c hc => by
      have hnot := (mem_sdiff.mp hc).2
      exact hcstar_maxw c (fun h => hnot (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))))
        (fun h => hnot (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))))
  intro hdeg1; by_contra hnone; push Not at hnone
  have hdeg0_le : sc.degR R v₀ ≤ sc.ctx.d2 v₀ - 8 := by
    have := sc.degR_le_need (R := R) hP0; rw [hneed v₀ hP0, if_pos rfl] at this; exact this
  have hd0_ge9 : 9 ≤ sc.ctx.d2 v₀ := by omega
  have hdeg0_all_le : ∀ c ∈ R, v₀ ∈ sc.A c → sc.ctx.av v₀ c ≤ sc.degR R v₀ := fun c hcR hv0c => by
    have := hnone c hcR hv0c; split_ifs at this <;> omega
  by_cases hstrict : ∀ c ∈ R, v₀ ∈ sc.A c → sc.ctx.av v₀ c < sc.degR R v₀
  ·
    obtain ⟨c₁, hc1m⟩ := card_pos.mp (by exact hdeg1 : 0 < (R.filter fun c => v₀ ∈ sc.A c).card)
    have hc1R : c₁ ∈ R := (mem_filter.mp hc1m).1; have hv0A1 : v₀ ∈ sc.A c₁ := (mem_filter.mp hc1m).2
    have hdeg2 : 2 ≤ sc.degR R v₀ := by have := sc.hAval c₁ v₀ hv0A1; have := hstrict c₁ hc1R hv0A1; omega
    have hUhi_sub : ((univ.filter fun c : Fin 6 => sc.degR R v₀ + 1 ≤ sc.ctx.av v₀ c).erase cstar) ⊆
        (univ.filter fun c : Fin 6 => v₀ ∈ sc.A c) \ (R.filter fun c => v₀ ∈ sc.A c) := fun c hc => by
      have hncs := (mem_erase.mp hc).1; have hav := (mem_filter.mp (mem_erase.mp hc).2).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ c, ?_⟩, fun hcR => ?_⟩
      · by_contra hnot
        have hcle2 : (sc.A c).card ≤ 2 := by
          have hs : sc.A c ⊆ sc.ctx.P.erase v₀ := fun u hu => mem_erase.mpr ⟨fun h => hnot (h ▸ hu), sc.hAsub c hu⟩
          exact (card_le_card hs).trans (by rw [card_erase_of_mem hP0, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
        have hsw := sc.hswap v₀ hP0 c₁ c (fun h => hnot (h ▸ hv0A1)) (by rw [hfix]; simp [hR_ne_cs c₁ hc1R])
          (by rw [hfix]; simp [hncs]) hv0A1 (by omega) hnot
        have := hstrict c₁ hc1R hv0A1; have hc1pos : 1 ≤ (sc.A c₁).card := card_pos.mpr ⟨v₀, hv0A1⟩; omega
      · have := hstrict c (mem_filter.mp hcR).1 (mem_filter.mp hcR).2; omega
    have hsubR : (R.filter fun c => v₀ ∈ sc.A c) ⊆ univ.filter fun c : Fin 6 => v₀ ∈ sc.A c :=
      fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
    have hle := card_le_card hUhi_sub
    rw [card_sdiff_of_subset hsubR, sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl] at hle
    have hdrop := card_le_card_erase_add_one (univ.filter fun c : Fin 6 => sc.degR R v₀ + 1 ≤ sc.ctx.av v₀ c) cstar
    have hU_at : ∀ t : ℕ, sc.degR R v₀ + 1 ≤ t →
        (univ.filter fun c : Fin 6 => t ≤ sc.ctx.av v₀ c).card ≤ (sc.ctx.d2 v₀ - 8) - sc.degR R v₀ + 1 := fun t ht => by
      have hm := card_le_card (show (univ.filter fun c : Fin 6 => t ≤ sc.ctx.av v₀ c) ⊆
        univ.filter fun c : Fin 6 => sc.degR R v₀ + 1 ≤ sc.ctx.av v₀ c from
        fun c hc => mem_filter.mpr ⟨mem_univ c, ht.trans (mem_filter.mp hc).2⟩)
      dsimp only [degR] at *; omega
    by_cases h10 : sc.ctx.d2 v₀ = 10
    · have := (sc.ctx.card_Uhi_ge hP0).2.2.1 h10; have := hU_at 3 (by omega); omega
    · have hd0_12 : sc.ctx.d2 v₀ = 12 := by omega
      have ⟨_, h4, h5⟩ := (sc.ctx.card_Uhi_ge hP0).2.2.2 hd0_12
      by_cases hd2' : sc.degR R v₀ = 2
      ·
        have hnotS0 : ∀ x : Fin 6, v₀ ∉ sc.ctx.S x := fun x hS => by
          have hpos : 1 ≤ (sc.ctx.inS v₀).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
          have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
        obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hc1R, hv0A1⟩)]; change 0 < sc.degR R v₀ - 1; omega :
          0 < ((R.filter fun x => v₀ ∈ sc.A x).erase c₁).card)
        have hc12 : c₁ ≠ c₂ := (mem_erase.mp hc2m).1.symm
        have hc2R : c₂ ∈ R := (mem_filter.mp (mem_erase.mp hc2m).2).1
        have hv0A2 : v₀ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
        have hav1_1 : sc.ctx.av v₀ c₁ = 1 := by have := sc.hAval c₁ v₀ hv0A1; have := hstrict c₁ hc1R hv0A1; omega
        have hav2_1 : sc.ctx.av v₀ c₂ = 1 := by have := sc.hAval c₂ v₀ hv0A2; have := hstrict c₂ hc2R hv0A2; omega
        have hm1 : sc.ctx.m c₁ ≤ 3 := by have := sc.ctx.av_le_12_sub v₀ c₁ (hnotS0 c₁); have := sc.ctx.hw_eq c₁; dsimp only [Ctx6H2.m]; omega
        have hm2 : sc.ctx.m c₂ ≤ 3 := by have := sc.ctx.av_le_12_sub v₀ c₂ (hnotS0 c₂); have := sc.ctx.hw_eq c₂; dsimp only [Ctx6H2.m]; omega
        have hpair := sc.ctx.av_add_av_ge v₀ hc12 (hnotS0 c₁) (hnotS0 c₂)
        have := Nat.mul_le_mul hm1 hm2; omega
      · by_cases hd3' : sc.degR R v₀ = 3
        · have := hU_at 4 (by omega); omega
        · have := hU_at 5 (by omega); omega
  ·
    push Not at hstrict
    obtain ⟨c₁, hc1R, hv0A1, hav1_ge⟩ := hstrict
    have hav1_eq : sc.ctx.av v₀ c₁ = sc.degR R v₀ := by have := hdeg0_all_le c₁ hc1R hv0A1; omega
    have hdj1 : Disjoint e0 (sc.ctx.S c₁) := by
      have hlt := hnone c₁ hc1R hv0A1
      by_contra hndj; dsimp only [e0] at hndj; rw [if_neg (by tauto)] at hlt; omega
    have hw1_le_cs : sc.ctx.w c₁ ≤ sc.ctx.w cstar :=
      hcstar_maxw c₁ ((hdisj_iff c₁).mp hdj1).1 ((hdisj_iff c₁).mp hdj1).2
    have hnot0_le : ∀ x : Fin 6, x ≠ cstar → v₀ ∉ sc.A x →
        sc.ctx.av v₀ x ≤ sc.degR R v₀ + 1 ∧ ((sc.A x).card ≤ 1 → sc.ctx.av v₀ x ≤ sc.degR R v₀) := fun x hncs hnot => by
      by_cases h0 : sc.ctx.av v₀ x = 0; exact ⟨by omega, fun _ => by omega⟩
      have hxle2 : (sc.A x).card ≤ 2 := by
        have hs : sc.A x ⊆ sc.ctx.P.erase v₀ := fun u hu => mem_erase.mpr ⟨fun h => hnot (h ▸ hu), sc.hAsub x hu⟩
        exact (card_le_card hs).trans (by rw [card_erase_of_mem hP0, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
      have hsw := sc.hswap v₀ hP0 c₁ x (fun h => hnot (h ▸ hv0A1)) (by rw [hfix]; simp [hR_ne_cs c₁ hc1R])
        (by rw [hfix]; simp [hncs]) hv0A1 (by omega) hnot
      have hc1pos : 1 ≤ (sc.A c₁).card := card_pos.mpr ⟨v₀, hv0A1⟩
      exact ⟨by omega, fun h1 => by omega⟩
    have h2_le1 : ((univ.filter fun x : Fin 6 => x ≠ cstar ∧ v₀ ∉ sc.A x ∧ 2 ≤ (sc.A x).card)).card ≤ 1 := by
      have hsub : (univ.filter fun x : Fin 6 => x ≠ cstar ∧ v₀ ∉ sc.A x ∧ 2 ≤ (sc.A x).card) ⊆
          univ.filter fun x : Fin 6 => v₁ ∈ sc.A x := fun x hx => by
        obtain ⟨_, _, hnot0, hge2⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_univ x, ?_⟩
        by_contra hnot1
        have hs : sc.A x ⊆ {v₂} := fun u hu => by
          have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub x hu
          simp only [mem_insert, mem_singleton] at hu3
          rcases hu3 with rfl | rfl | rfl; exact absurd hu hnot0; exact absurd hu hnot1; exact mem_singleton_self _
        have := (card_le_card hs).trans (by rw [card_singleton]); omega
      exact (card_le_card hsub).trans (by rw [sc.hAdeg v₁ hP1, hneed v₁ hP1, if_neg h01.symm, if_pos rfl]; omega)
    by_cases hd0_9 : sc.ctx.d2 v₀ = 9
    ·
      have hdeg0_1 : sc.degR R v₀ = 1 := by omega
      have hA0_eq : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x) = {c₁} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c₁, hv0A1⟩))
          (by rw [card_singleton, sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega)).symm
      have hwc1_8 : 8 ≤ sc.ctx.w c₁ := by have := sc.ctx.av_ge_sub v₀ c₁ (sc.not_mem_S_of_mem_A hv0A1); omega
      have hwcs_8 : 8 ≤ sc.ctx.w cstar := hwc1_8.trans hw1_le_cs
      let Bad := univ.filter fun x : Fin 6 => x ≠ cstar ∧ v₀ ∉ sc.A x ∧ 2 ≤ (sc.A x).card
      have hBad_le1 : Bad.card ≤ 1 := h2_le1
      have hi0 : (sc.ctx.inS v₀).card = 1 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
      by_cases hBad0 : Bad.card = 0
      ·
        have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₀ x) ⊆ {cstar} := fun x hx => by
          by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
          have hne1 : x ≠ c₁ := fun h => by subst h; have := (mem_filter.mp hx).2; omega
          have hnot0 : v₀ ∉ sc.A x := fun h => hne1 (mem_singleton.mp (hA0_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
          have hle1 : (sc.A x).card ≤ 1 := by
            by_contra h2; have : 1 ≤ Bad.card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hncs, hnot0, by omega⟩⟩; omega
          have := (hnot0_le x hncs hnot0).2 hle1; have := (mem_filter.mp hx).2; omega
        have := ((sc.ctx.card_Uhi_ge hP0).2.1 hd0_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
      ·
        obtain ⟨x_hi, hxhi_eq⟩ := card_eq_one.mp (by omega : Bad.card = 1)
        have hxhi_m := mem_filter.mp (hxhi_eq ▸ mem_singleton_self x_hi)
        have hxhi_ncs : x_hi ≠ cstar := hxhi_m.2.1
        have hxhi_not0 : v₀ ∉ sc.A x_hi := hxhi_m.2.2.1
        have hxhi_notS : v₀ ∉ sc.ctx.S x_hi := fun hS => by
          have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₀ x) ⊆ {cstar} := fun x hx => by
            by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
            have hne1 : x ≠ c₁ := fun h => by subst h; have := (mem_filter.mp hx).2; omega
            have hnot0 : v₀ ∉ sc.A x := fun h => hne1 (mem_singleton.mp (hA0_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
            by_cases hxh : x = x_hi; subst hxh; have := sc.ctx.av_zero_of_mem_S hS; have := (mem_filter.mp hx).2; omega
            have hle1 : (sc.A x).card ≤ 1 := by
              by_contra h2; exact hxh (mem_singleton.mp (hxhi_eq ▸ mem_filter.mpr ⟨mem_univ _, hncs, hnot0, by omega⟩))
            have := (hnot0_le x hncs hnot0).2 hle1; have := (mem_filter.mp hx).2; omega
          have := ((sc.ctx.card_Uhi_ge hP0).2.1 hd0_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        have hwxhi_7 : 7 ≤ sc.ctx.w x_hi := by have := (hnot0_le x_hi hxhi_ncs hxhi_not0).1; have := sc.ctx.av_ge_sub v₀ x_hi hxhi_notS; omega
        have hdj : Disjoint ({x_hi, cstar} : Finset (Fin 6)) (sc.ctx.inS v₀) := disjoint_left.mpr fun x h1 h2 => by
          rcases mem_insert.mp h1 with rfl | h1'
          · exact hxhi_notS (mem_filter.mp h2).2
          · rw [mem_singleton.mp h1'] at h2; exact hv0_notScs (mem_filter.mp h2).2
        let S3 := univ \ (({x_hi, cstar} : Finset (Fin 6)) ∪ sc.ctx.inS v₀)
        have hS3c : S3.card = 3 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdj, card_pair hxhi_ncs, hi0]
        exact sc.no_Slow1_3_w8_w6_d9 hd0_9 hS3c (fun x hx => by
          have hnot := (mem_sdiff.mp hx).2
          have hne_hi : x ≠ x_hi := fun h => hnot (mem_union.mpr (Or.inl (by simp [h])))
          have hncs : x ≠ cstar := fun h => hnot (mem_union.mpr (Or.inl (by simp [h])))
          have hnotS : v₀ ∉ sc.ctx.S x := fun h => hnot (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
          by_cases h1 : x = c₁; subst h1; exact ⟨hnotS, by omega⟩
          have hnot0 : v₀ ∉ sc.A x := fun h => h1 (mem_singleton.mp (hA0_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
          have hle1 : (sc.A x).card ≤ 1 := by
            by_contra h2; exact hne_hi (mem_singleton.mp (hxhi_eq ▸ mem_filter.mpr ⟨mem_univ _, hncs, hnot0, by omega⟩))
          have := (hnot0_le x hncs hnot0).2 hle1; exact ⟨hnotS, by omega⟩)
          hxhi_ncs.symm (by simp [S3]) (by simp [S3]) hv0_notScs hxhi_notS (by omega) (by omega) (by omega)
    · by_cases hd0_10 : sc.ctx.d2 v₀ = 10
      ·
        have hA0_2 : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).card = 2 := by rw [sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega
        obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ c₁, hv0A1⟩), hA0_2]; omega :
          0 < ((univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).erase c₁).card)
        have hc2ne : c₂ ≠ c₁ := (mem_erase.mp hc2m).1
        have hv0c2 : v₀ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
        have hc2ncs : c₂ ≠ cstar := fun h => by rw [h, sc.hAfix cstar (by rw [hfix]; simp)] at hv0c2; exact notMem_empty _ hv0c2
        have hA0_pair : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x) = {c₁, c₂} :=
          (eq_of_subset_of_card_le (fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv0A1⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv0c2⟩)
            (by rw [card_pair hc2ne.symm, hA0_2])).symm
        have hi0 : (sc.ctx.inS v₀).card = 1 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
        obtain ⟨c_s0, hcs0_eq⟩ := card_eq_one.mp hi0
        have hcs0_m : c_s0 ∈ sc.ctx.inS v₀ := hcs0_eq ▸ mem_singleton_self c_s0
        have hcs0_ne1 : c_s0 ≠ c₁ := fun h => sc.not_mem_S_of_mem_A hv0A1 (h ▸ (mem_filter.mp hcs0_m).2)
        have hcs0_ne2 : c_s0 ≠ c₂ := fun h => sc.not_mem_S_of_mem_A hv0c2 (h ▸ (mem_filter.mp hcs0_m).2)
        have hcs0_ncs : c_s0 ≠ cstar := fun h => hv0_notScs (h ▸ (mem_filter.mp hcs0_m).2)
        let S2 := univ \ ({c₁, c₂, cstar, c_s0} : Finset (Fin 6))
        have h4c : ({c₁, c₂, cstar, c_s0} : Finset (Fin 6)).card = 4 := by
          rw [card_insert_of_notMem (by simp [hc2ne.symm, hR_ne_cs c₁ hc1R, hcs0_ne1.symm]),
            card_insert_of_notMem (by simp [hc2ncs, hcs0_ne2.symm]), card_pair hcs0_ncs.symm]
        have hS2c : S2.card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h4c]
        obtain ⟨y₁, y₂, hy12, hS2eq⟩ := card_eq_two.mp hS2c
        have hy1m : y₁ ∈ S2 := hS2eq ▸ mem_insert_self _ _
        have hy2m : y₂ ∈ S2 := hS2eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hy1ne : y₁ ≠ c₁ ∧ y₁ ≠ c₂ ∧ y₁ ≠ cstar ∧ y₁ ≠ c_s0 := by have := (mem_sdiff.mp hy1m).2; simp [mem_insert, mem_singleton] at this; exact this
        have hy2ne : y₂ ≠ c₁ ∧ y₂ ≠ c₂ ∧ y₂ ≠ cstar ∧ y₂ ≠ c_s0 := by have := (mem_sdiff.mp hy2m).2; simp [mem_insert, mem_singleton] at this; exact this
        have hy1notS : v₀ ∉ sc.ctx.S y₁ := fun h => hy1ne.2.2.2 (mem_singleton.mp (hcs0_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
        have hy2notS : v₀ ∉ sc.ctx.S y₂ := fun h => hy2ne.2.2.2 (mem_singleton.mp (hcs0_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩))
        have hy1not0 : v₀ ∉ sc.A y₁ := fun h => by
          have hm : y₁ ∈ ({c₁, c₂} : Finset (Fin 6)) := hA0_pair ▸ mem_filter.mpr ⟨mem_univ _, h⟩
          rcases mem_insert.mp hm with rfl | hm'; exact hy1ne.1 rfl; exact hy1ne.2.1 (mem_singleton.mp hm')
        have hy2not0 : v₀ ∉ sc.A y₂ := fun h => by
          have hm : y₂ ∈ ({c₁, c₂} : Finset (Fin 6)) := hA0_pair ▸ mem_filter.mpr ⟨mem_univ _, h⟩
          rcases mem_insert.mp hm with rfl | hm'; exact hy2ne.1 rfl; exact hy2ne.2.1 (mem_singleton.mp hm')
        have hy_one_le1 : (sc.A y₁).card ≤ 1 ∨ (sc.A y₂).card ≤ 1 := by
          by_contra hboth; push Not at hboth
          have hsub : ({y₁, y₂} : Finset (Fin 6)) ⊆ univ.filter fun x : Fin 6 => x ≠ cstar ∧ v₀ ∉ sc.A x ∧ 2 ≤ (sc.A x).card := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hy1ne.2.2.1, hy1not0, by omega⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hy2ne.2.2.1, hy2not0, by omega⟩
          have := (by rw [card_pair hy12] : 2 = ({y₁, y₂} : Finset (Fin 6)).card).trans_le (card_le_card hsub); omega
        have hdj_all : Disjoint S2 ({c₁, c₂, cstar, c_s0} : Finset (Fin 6)) := disjoint_sdiff_self_left
        have huniv : S2 ∪ ({c₁, c₂, cstar, c_s0} : Finset (Fin 6)) = univ := by ext x; simp [S2]; tauto
        have htotm := congrArg (fun S => ∑ x ∈ S, sc.ctx.m x) huniv
        rw [sum_union hdj_all, hS2eq, sum_pair hy12, sum_insert (by simp [hc2ne.symm, hR_ne_cs c₁ hc1R, hcs0_ne1.symm]),
          sum_insert (by simp [hc2ncs, hcs0_ne2.symm]), sum_pair hcs0_ncs.symm, sc.ctx.sum_m_eq] at htotm
        have hn3r := sc.ctx.hn3_rng
        by_cases hdeg1' : sc.degR R v₀ = 1
        ·
          have hmc1_3 : 3 ≤ sc.ctx.m c₁ := by have := sc.ctx.av_ge_sub v₀ c₁ (sc.not_mem_S_of_mem_A hv0A1); have := sc.ctx.hw_eq c₁; have := sc.ctx.ha_le2 c₁; dsimp only [Ctx6H2.m]; omega
          have hmcs_3 : 3 ≤ sc.ctx.m cstar := by have := sc.ctx.av_ge_sub v₀ c₁ (sc.not_mem_S_of_mem_A hv0A1); have := sc.ctx.hw_eq cstar; have := sc.ctx.ha_le2 cstar; dsimp only [Ctx6H2.m]; omega
          have hy1_av2 : sc.ctx.av v₀ y₁ ≤ 2 := by have := (hnot0_le y₁ hy1ne.2.2.1 hy1not0).1; omega
          have hy2_av2 : sc.ctx.av v₀ y₂ ≤ 2 := by have := (hnot0_le y₂ hy2ne.2.2.1 hy2not0).1; omega
          have hy1_m2 : 2 ≤ sc.ctx.m y₁ := by have := sc.ctx.av_ge_sub v₀ y₁ hy1notS; have := sc.ctx.hw_eq y₁; dsimp only [Ctx6H2.m]; omega
          have hy2_m2 : 2 ≤ sc.ctx.m y₂ := by have := sc.ctx.av_ge_sub v₀ y₂ hy2notS; have := sc.ctx.hw_eq y₂; dsimp only [Ctx6H2.m]; omega
          have hsum_3_9 : 9 ≤ sc.ctx.m c₁ + sc.ctx.m y₁ + sc.ctx.m y₂ := by
            by_cases h4 : 4 ≤ sc.ctx.m c₁
            · rcases hy_one_le1 with h1 | h2
              · have hy1_m3 : 3 ≤ sc.ctx.m y₁ := by
                  have := (hnot0_le y₁ hy1ne.2.2.1 hy1not0).2 h1; have := sc.ctx.av_ge_sub v₀ y₁ hy1notS
                  have := sc.ctx.hw_eq y₁; have := sc.ctx.ha_le2 y₁; dsimp only [Ctx6H2.m]; omega
                omega
              · have hy2_m3 : 3 ≤ sc.ctx.m y₂ := by
                  have := (hnot0_le y₂ hy2ne.2.2.1 hy2not0).2 h2; have := sc.ctx.av_ge_sub v₀ y₂ hy2notS
                  have := sc.ctx.hw_eq y₂; have := sc.ctx.ha_le2 y₂; dsimp only [Ctx6H2.m]; omega
                omega
            · have hc1_3 : sc.ctx.m c₁ = 3 := by omega
              have h1 : 3 ≤ sc.ctx.m y₁ := by
                by_contra hlt; have h2 : sc.ctx.m y₁ = 2 := by omega
                have hp := sc.ctx.av_add_av_ge v₀ hy1ne.1.symm (sc.not_mem_S_of_mem_A hv0A1) hy1notS
                rw [hc1_3, h2] at hp; omega
              have h2 : 3 ≤ sc.ctx.m y₂ := by
                by_contra hlt; have h2' : sc.ctx.m y₂ = 2 := by omega
                have hp := sc.ctx.av_add_av_ge v₀ hy2ne.1.symm (sc.not_mem_S_of_mem_A hv0A1) hy2notS
                rw [hc1_3, h2'] at hp; omega
              omega
          have := sc.ctx.m_ge1 c₂; have := sc.ctx.m_ge1 c_s0; omega
        ·
          have hdeg2' : sc.degR R v₀ = 2 := by omega
          have hc2R : c₂ ∈ R := by
            have hsub : (R.filter fun x => v₀ ∈ sc.A x) ⊆ univ.filter fun x : Fin 6 => v₀ ∈ sc.A x :=
              fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
            have heq := eq_of_subset_of_card_le hsub (by rw [hA0_2]; change 2 ≤ sc.degR R v₀; omega)
            exact (mem_filter.mp (heq ▸ mem_filter.mpr ⟨mem_univ c₂, hv0c2⟩)).1
          have hav2_le2 : sc.ctx.av v₀ c₂ ≤ 2 := by have := hdeg0_all_le c₂ hc2R hv0c2; omega
          have hwc1_8 : 8 ≤ sc.ctx.w c₁ := by have := sc.ctx.av_ge_sub v₀ c₁ (sc.not_mem_S_of_mem_A hv0A1); omega
          have hwc2_8 : 8 ≤ sc.ctx.w c₂ := by have := sc.ctx.av_ge_sub v₀ c₂ (sc.not_mem_S_of_mem_A hv0c2); omega
          have hwcs_8 : 8 ≤ sc.ctx.w cstar := hwc1_8.trans hw1_le_cs
          have hmcs_2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
          have hex_lh : ∃ y_lo y_hi : Fin 6, ({y_lo, y_hi} : Finset (Fin 6)) = {y₁, y₂} ∧ y_lo ≠ y_hi ∧
              y_lo ≠ c₁ ∧ y_lo ≠ c₂ ∧ v₀ ∉ sc.ctx.S y_lo ∧ sc.ctx.av v₀ y_lo ≤ 2 ∧ 7 ≤ sc.ctx.w y_hi := by
            rcases hy_one_le1 with h1 | h2
            · exact ⟨y₁, y₂, rfl, hy12, hy1ne.1, hy1ne.2.1, hy1notS, by have := (hnot0_le y₁ hy1ne.2.2.1 hy1not0).2 h1; omega,
                by have := (hnot0_le y₂ hy2ne.2.2.1 hy2not0).1; have := sc.ctx.av_ge_sub v₀ y₂ hy2notS; omega⟩
            · exact ⟨y₂, y₁, pair_comm _ _, hy12.symm, hy2ne.1, hy2ne.2.1, hy2notS, by have := (hnot0_le y₂ hy2ne.2.2.1 hy2not0).2 h2; omega,
                by have := (hnot0_le y₁ hy1ne.2.2.1 hy1not0).1; have := sc.ctx.av_ge_sub v₀ y₁ hy1notS; omega⟩
          obtain ⟨y_lo, y_hi, hpair_lh, hlh_ne, hlo_n1, hlo_n2, hlo_notS, hlo_av2, hwhi7⟩ := hex_lh
          have hmhi2 : 2 ≤ sc.ctx.m y_hi := by have := sc.ctx.hw_eq y_hi; dsimp only [Ctx6H2.m]; omega
          let T3 : Finset (Fin 6) := {c₁, c₂, y_lo}
          have hT3c : T3.card = 3 := by rw [card_insert_of_notMem (by simp [hc2ne.symm, hlo_n1.symm]), card_pair hlo_n2.symm]
          have hT3_av2 : ∀ x ∈ T3, v₀ ∉ sc.ctx.S x ∧ sc.ctx.av v₀ x ≤ 2 := fun x hx => by
            simp only [T3, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact ⟨sc.not_mem_S_of_mem_A hv0A1, by omega⟩
            · exact ⟨sc.not_mem_S_of_mem_A hv0c2, hav2_le2⟩
            · exact ⟨hlo_notS, hlo_av2⟩
          have hT3_w8 : ∀ x ∈ T3, 8 ≤ sc.ctx.w x := fun x hx => by
            have := sc.ctx.av_ge_sub v₀ x (hT3_av2 x hx).1; have := (hT3_av2 x hx).2; omega
          have hT3_m2 : ∀ x ∈ T3, 2 ≤ sc.ctx.m x := fun x hx => by
            have := hT3_w8 x hx; have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
          let T3_2 := T3.filter fun x => sc.ctx.m x ≤ 2
          let T3_3 := T3.filter fun x => 3 ≤ sc.ctx.m x
          have hm2_le1 : T3_2.card ≤ 1 := by
            by_contra h2
            obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ T3_2.card)
            obtain ⟨a₁, a₂, ha12, hs2eq⟩ := card_eq_two.mp hs2c
            have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
            have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
            have hpair := sc.ctx.av_add_av_ge v₀ ha12 (hT3_av2 a₁ h1.1).1 (hT3_av2 a₂ h2'.1).1
            have hmul : sc.ctx.m a₁ * sc.ctx.m a₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
            have := (hT3_av2 a₁ h1.1).2; have := (hT3_av2 a₂ h2'.1).2; omega
          have hsp : T3 = T3_2 ∪ T3_3 := by
            ext x; simp only [T3_2, T3_3, mem_union, mem_filter]
            exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
              fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
          have hdj : Disjoint T3_2 T3_3 := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
          have hsum_T3 : 8 ≤ ∑ x ∈ T3, sc.ctx.m x := by
            rw [hsp, sum_union hdj]
            have s2 : 2 * T3_2.card ≤ ∑ x ∈ T3_2, sc.ctx.m x := by
              calc 2 * T3_2.card = ∑ _x ∈ T3_2, 2 := by simp [mul_comm]
                _ ≤ ∑ x ∈ T3_2, sc.ctx.m x := sum_le_sum fun x hx => hT3_m2 x (mem_filter.mp hx).1
            have s3 : 3 * T3_3.card ≤ ∑ x ∈ T3_3, sc.ctx.m x := by
              calc 3 * T3_3.card = ∑ _x ∈ T3_3, 3 := by simp [mul_comm]
                _ ≤ ∑ x ∈ T3_3, sc.ctx.m x := sum_le_sum fun x hx => (mem_filter.mp hx).2
            omega
          have hS2_m : sc.ctx.m y₁ + sc.ctx.m y₂ = sc.ctx.m y_lo + sc.ctx.m y_hi := by
            have := congrArg (fun S => ∑ x ∈ S, sc.ctx.m x) hpair_lh
            rw [sum_pair hlh_ne, sum_pair hy12] at this; exact this.symm
          have hT3_m : ∑ x ∈ T3, sc.ctx.m x = sc.ctx.m c₁ + sc.ctx.m c₂ + sc.ctx.m y_lo := by
            rw [sum_insert (by simp [hc2ne.symm, hlo_n1.symm]), sum_pair hlo_n2.symm]; omega
          have hm_s0 : sc.ctx.m c_s0 = 1 := by have := sc.ctx.m_ge1 c_s0; omega
          have hb_s0 : 1 ≤ sc.ctx.b c_s0 := sc.ctx.b_pos_of_d4_zero (by have := sc.ctx.deg12 v₀; omega) (mem_filter.mp hcs0_m).2
          have hw_s0 : sc.ctx.w c_s0 = 3 := by have := sc.ctx.hw_eq c_s0; dsimp only [Ctx6H2.m] at hm_s0; omega
          have hT3_3_w11 : ∀ x ∈ T3_3, 11 ≤ sc.ctx.w x := fun x hx => by
            have hxT3 := (mem_filter.mp hx).1; have hmx3 := (mem_filter.mp hx).2
            have hbon := sc.ctx.av_ge_bonus_single v₀ x c_s0 (hT3_av2 x hxT3).1 (mem_filter.mp hcs0_m).2 hm_s0
            have := (hT3_av2 x hxT3).2; have := sc.ctx.hw_eq x; have := sc.ctx.ha_le2 x
            dsimp only [Ctx6H2.m] at hmx3; split_ifs at hbon <;> omega
          have hsum_wT3 : 30 ≤ ∑ x ∈ T3, sc.ctx.w x := by
            rw [hsp, sum_union hdj]
            have s2 : 8 * T3_2.card ≤ ∑ x ∈ T3_2, sc.ctx.w x := by
              calc 8 * T3_2.card = ∑ _x ∈ T3_2, 8 := by simp [mul_comm]
                _ ≤ ∑ x ∈ T3_2, sc.ctx.w x := sum_le_sum fun x hx => hT3_w8 x (mem_filter.mp hx).1
            have s3 : 11 * T3_3.card ≤ ∑ x ∈ T3_3, sc.ctx.w x := by
              calc 11 * T3_3.card = ∑ _x ∈ T3_3, 11 := by simp [mul_comm]
                _ ≤ ∑ x ∈ T3_3, sc.ctx.w x := sum_le_sum hT3_3_w11
            omega
          have hS2_w : sc.ctx.w y₁ + sc.ctx.w y₂ = sc.ctx.w y_lo + sc.ctx.w y_hi := by
            have := congrArg (fun S => ∑ x ∈ S, sc.ctx.w x) hpair_lh
            rw [sum_pair hlh_ne, sum_pair hy12] at this; exact this.symm
          have hT3_w : ∑ x ∈ T3, sc.ctx.w x = sc.ctx.w c₁ + sc.ctx.w c₂ + sc.ctx.w y_lo := by
            rw [sum_insert (by simp [hc2ne.symm, hlo_n1.symm]), sum_pair hlo_n2.symm]; omega
          have htotw := congrArg (fun S => ∑ x ∈ S, sc.ctx.w x) huniv
          rw [sum_union hdj_all, hS2eq, sum_pair hy12, sum_insert (by simp [hc2ne.symm, hR_ne_cs c₁ hc1R, hcs0_ne1.symm]),
            sum_insert (by simp [hc2ncs, hcs0_ne2.symm]), sum_pair hcs0_ncs.symm, sc.ctx.sum_w_eq] at htotw
          omega
      ·
        have hd0_12 : sc.ctx.d2 v₀ = 12 := by omega
        have hn7 : sc.ctx.n3 = 7 := by have := sc.ctx.hn3_rng; omega
        have hnotS0 : ∀ x : Fin 6, v₀ ∉ sc.ctx.S x := fun x hS => by
          have hpos : 1 ≤ (sc.ctx.inS v₀).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
          have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
        have hA0_4 : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).card = 4 := by rw [sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega
        have hcs_nA0 : cstar ∉ univ.filter fun x : Fin 6 => v₀ ∈ sc.A x := fun h => by
          have h0 := (mem_filter.mp h).2; rw [sc.hAfix cstar (by rw [hfix]; simp)] at h0; exact notMem_empty _ h0
        obtain ⟨c_out, hcout_m⟩ := card_pos.mp (by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hcs_nA0, hA0_4]; omega :
          0 < (univ \ insert cstar (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x)).card)
        have hcout_not := (mem_sdiff.mp hcout_m).2
        have hcout_ncs : c_out ≠ cstar := fun h => hcout_not (mem_insert.mpr (Or.inl h))
        have hcout_not0 : v₀ ∉ sc.A c_out := fun h => hcout_not (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
        have hcout_ne1 : c_out ≠ c₁ := fun h => hcout_not0 (h ▸ hv0A1)
        have hwc1_ge : 12 - sc.degR R v₀ ≤ sc.ctx.w c₁ := by have := sc.ctx.av_ge_sub v₀ c₁ (hnotS0 c₁); omega
        have hwcs_ge : 12 - sc.degR R v₀ ≤ sc.ctx.w cstar := hwc1_ge.trans hw1_le_cs
        have hwout_ge : 11 - sc.degR R v₀ ≤ sc.ctx.w c_out := by
          have := (hnot0_le c_out hcout_ncs hcout_not0).1; have := sc.ctx.av_ge_sub v₀ c_out (hnotS0 c_out); omega
        let R0 := (R.filter fun x => v₀ ∈ sc.A x).erase c₁
        have hR0c : R0.card = sc.degR R v₀ - 1 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hc1R, hv0A1⟩)]
        have hc1_nR0 : c₁ ∉ R0 := notMem_erase _ _
        have hcs_nR0 : cstar ∉ R0 := fun h => hR_ne_cs cstar (mem_filter.mp (mem_erase.mp h).2).1 rfl
        have hout_nR0 : c_out ∉ R0 := fun h => hcout_not0 (mem_filter.mp (mem_erase.mp h).2).2
        let T := insert c₁ (insert cstar (insert c_out R0))
        have hTc : T.card = sc.degR R v₀ + 2 := by
          rw [card_insert_of_notMem (by simp [hR_ne_cs c₁ hc1R, hcout_ne1.symm, hc1_nR0]),
            card_insert_of_notMem (by simp [hcout_ncs.symm, hcs_nR0]), card_insert_of_notMem hout_nR0, hR0c]; omega
        have hsw := sc.ctx.sum_w_eq; have hsm := sc.ctx.sum_m_eq
        by_cases hdeg1' : sc.degR R v₀ = 1
        ·
          have hsumC : 9 ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := by
            have hc : Tᶜ.card = 3 := by rw [card_compl, Fintype.card_fin, hTc, hdeg1']
            calc 9 = ∑ _x ∈ Tᶜ, 3 := by rw [sum_const, smul_eq_mul, hc]
              _ ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := sum_le_sum fun x _ => sc.ctx.hw_ge3 x
          have hR0_emp : R0 = ∅ := card_eq_zero.mp (by rw [hR0c, hdeg1'])
          have hsum_T : sc.ctx.w c₁ + sc.ctx.w cstar + sc.ctx.w c_out = ∑ x ∈ T, sc.ctx.w x := by
            rw [sum_insert (by simp [hR_ne_cs c₁ hc1R, hcout_ne1.symm, hc1_nR0]),
              sum_insert (by simp [hcout_ncs.symm, hcs_nR0]), sum_insert hout_nR0, hR0_emp, sum_empty]; omega
          have haddw := sum_add_sum_compl T sc.ctx.w
          have hwout_10 : sc.ctx.w c_out = 10 := by omega
          have hcout_ge2 : 2 ≤ (sc.A c_out).card := by
            by_contra h1; have := (hnot0_le c_out hcout_ncs hcout_not0).2 (by omega)
            have := sc.ctx.av_ge_sub v₀ c_out (hnotS0 c_out); omega
          have hv1_cout : v₁ ∈ sc.A c_out := by
            by_contra hnot1
            have hs : sc.A c_out ⊆ {v₂} := fun u hu => by
              have hu3 : u ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c_out hu
              simp only [mem_insert, mem_singleton] at hu3
              rcases hu3 with rfl | rfl | rfl; exact absurd hu hcout_not0; exact absurd hu hnot1; exact mem_singleton_self _
            have := (card_le_card hs).trans (by rw [card_singleton]); omega
          have hd1_9 : sc.ctx.d2 v₁ = 9 := by
            have h1 : 1 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ sc.A x).card := card_pos.mpr ⟨c_out, mem_filter.mpr ⟨mem_univ _, hv1_cout⟩⟩
            rw [sc.hAdeg v₁ hP1, hneed v₁ hP1, if_neg h01.symm, if_pos rfl] at h1; omega
          obtain ⟨c_s1, hcs1_eq⟩ := card_eq_one.mp (by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega : (sc.ctx.inS v₁).card = 1)
          have hcs1_m : c_s1 ∈ sc.ctx.inS v₁ := hcs1_eq ▸ mem_singleton_self c_s1
          have hcs1_Tc : c_s1 ∈ Tᶜ := mem_compl.mpr fun h => by
            simp only [T, hR0_emp, mem_insert, notMem_empty, or_false] at h
            rcases h with h1 | h1 | h1
            · exact ((hdisj_iff c₁).mp hdj1).2 (h1 ▸ (mem_filter.mp hcs1_m).2)
            · exact hv1_notScs (h1 ▸ (mem_filter.mp hcs1_m).2)
            · exact sc.not_mem_S_of_mem_A hv1_cout (h1 ▸ (mem_filter.mp hcs1_m).2)
          have ha_s1 : 1 ≤ sc.ctx.a c_s1 := sc.ctx.a_pos_of_d3_zero (by have := sc.ctx.deg12 v₁; omega) (mem_filter.mp hcs1_m).2
          have hw_s1 : 4 ≤ sc.ctx.w c_s1 := by have := sc.ctx.hw_eq c_s1; omega
          have hsumC10 : 10 ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := by
            rw [← insert_erase hcs1_Tc, sum_insert (notMem_erase _ _)]
            have hc2 : (Tᶜ.erase c_s1).card = 2 := by rw [card_erase_of_mem hcs1_Tc, card_compl, Fintype.card_fin, hTc, hdeg1']
            have s2 : 6 ≤ ∑ x ∈ Tᶜ.erase c_s1, sc.ctx.w x := by
              calc 6 = ∑ _x ∈ Tᶜ.erase c_s1, 3 := by rw [sum_const, smul_eq_mul, hc2]
                _ ≤ ∑ x ∈ Tᶜ.erase c_s1, sc.ctx.w x := sum_le_sum fun x _ => sc.ctx.hw_ge3 x
            omega
          omega
        ·
          have hsum_R0 : (12 - sc.degR R v₀) * (sc.degR R v₀ - 1) ≤ ∑ x ∈ R0, sc.ctx.w x := by
            calc (12 - sc.degR R v₀) * (sc.degR R v₀ - 1) = ∑ _x ∈ R0, (12 - sc.degR R v₀) := by rw [sum_const, smul_eq_mul, hR0c, mul_comm]
              _ ≤ ∑ x ∈ R0, sc.ctx.w x := sum_le_sum fun x hx => by
                  have hxR := (mem_filter.mp (mem_erase.mp hx).2).1; have hv0x := (mem_filter.mp (mem_erase.mp hx).2).2
                  have := hdeg0_all_le x hxR hv0x; have := sc.ctx.av_ge_sub v₀ x (hnotS0 x); omega
          have hsum_T : 2 * (12 - sc.degR R v₀) + (11 - sc.degR R v₀) + (12 - sc.degR R v₀) * (sc.degR R v₀ - 1) ≤ ∑ x ∈ T, sc.ctx.w x := by
            rw [sum_insert (by simp [hR_ne_cs c₁ hc1R, hcout_ne1.symm, hc1_nR0]),
              sum_insert (by simp [hcout_ncs.symm, hcs_nR0]), sum_insert hout_nR0]; omega
          have hsumC : 3 * (4 - sc.degR R v₀) ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := by
            have hc : Tᶜ.card = 4 - sc.degR R v₀ := by rw [card_compl, Fintype.card_fin, hTc]; omega
            calc 3 * (4 - sc.degR R v₀) = ∑ _x ∈ Tᶜ, 3 := by rw [sum_const, smul_eq_mul, hc, mul_comm]
              _ ≤ ∑ x ∈ Tᶜ, sc.ctx.w x := sum_le_sum fun x _ => sc.ctx.hw_ge3 x
          have haddw := sum_add_sum_compl T sc.ctx.w
          by_cases hd2' : sc.degR R v₀ = 2
          · rw [hd2'] at hsum_T hsumC; omega
          · by_cases hd3' : sc.degR R v₀ = 3
            · rw [hd3'] at hsum_T hsumC; omega
            · have hd4' : sc.degR R v₀ = 4 := by omega
              rw [hd4'] at hsum_T hsumC; omega

set_option maxHeartbeats 800000 in
/-- Exact `R = ∅` for `3B` with fixed edge `e0 = {v₀, v₁}` (`cstar ∉ R`, `v₀, v₁ ∉ S cstar`,
    `hcstar_maxw`, `degR_eff R c v = degR R v + (if v ∈ {v₀, v₁} ∧ Disjoint {v₀, v₁} (S c) then 1 else 0)`). -/
lemma R_empty_P3B_eff {cstar : Fin 6} (hfix : sc.fix_mask = {cstar})
    {v₀ v₁ v₂ : Fin 13} (hPeq : sc.ctx.P = {v₀, v₁, v₂})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (hd01 : sc.ctx.d2 v₁ ≤ sc.ctx.d2 v₀) (hd12 : sc.ctx.d2 v₂ ≤ sc.ctx.d2 v₁)
    (hsum_d2 : 2 * (sc.ctx.d2 v₀ + sc.ctx.d2 v₁ + sc.ctx.d2 v₂) ≤ 102 - 6 * sc.ctx.n3)
    (hneed : ∀ v ∈ sc.ctx.P, sc.need v =
      if v = v₀ then sc.ctx.d2 v₀ - 8 else if v = v₁ then sc.ctx.d2 v₁ - 8 else sc.ctx.d2 v₂ - 7)
    (hv0_notScs : v₀ ∉ sc.ctx.S cstar) (hv1_notScs : v₁ ∉ sc.ctx.S cstar)
    (hcstar_maxw : ∀ c : Fin 6, v₀ ∉ sc.ctx.S c → v₁ ∉ sc.ctx.S c → sc.ctx.w c ≤ sc.ctx.w cstar)
    (hsh0 : ∀ x ∈ sc.ctx.P, ∀ y ∈ sc.ctx.P, x ≠ y → ({x, y} : Block13) ∈ sc.ctx.L2) :
    ∀ R : Finset (Fin 6), R.Nonempty → cstar ∉ R →
      ∃ c ∈ R, ∀ b : ℕ, 1 ≤ b → b ≤ (sc.A c).card →
        ((sc.A c).filter fun v => sc.ctx.av v c + 1 <
          sc.degR R v + (if v ∈ ({v₀, v₁} : Block13) ∧ Disjoint ({v₀, v₁} : Block13) (sc.ctx.S c) then 1 else 0) + b).card < b := by
  intro R hRne hcs_nR; by_contra hall; push Not at hall
  let e0 : Block13 := {v₀, v₁}
  let degE (c : Fin 6) (v : Fin 13) : ℕ := sc.degR R v + (if v ∈ e0 ∧ Disjoint e0 (sc.ctx.S c) then 1 else 0)
  have hP0 : v₀ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP1 : v₁ ∈ sc.ctx.P := hPeq ▸ by simp
  have hP2 : v₂ ∈ sc.ctx.P := hPeq ▸ by simp
  have hd0_ge8 := sc.ctx.d2_ge8_of_mem_P hP0
  have hd1_ge8 := sc.ctx.d2_ge8_of_mem_P hP1
  have hd2_ge8 := sc.ctx.d2_ge8_of_mem_P hP2
  have hd1_le9 : sc.ctx.d2 v₁ ≤ 9 := by by_contra h10; exact h01 (sc.ctx.Q10_unique (by omega) (by omega))
  have hd0_le12 := sc.ctx.d2_le12 v₀; have hd0_ne11 := sc.ctx.d2_ne11 v₀
  have hR_ne_cs : ∀ c ∈ R, c ≠ cstar := fun c hcR h => hcs_nR (h ▸ hcR)
  have hdisj_iff : ∀ c : Fin 6, Disjoint e0 (sc.ctx.S c) ↔ v₀ ∉ sc.ctx.S c ∧ v₁ ∉ sc.ctx.S c := fun c => by
    constructor
    · intro h; exact ⟨fun h0 => disjoint_left.mp h (by simp [e0]) h0, fun h1 => disjoint_left.mp h (by simp [e0]) h1⟩
    · rintro ⟨h0, h1⟩; exact disjoint_left.mpr fun x hx hS => by
        rcases mem_insert.mp hx with rfl | hx'; exact h0 hS; rw [mem_singleton.mp hx'] at hS; exact h1 hS
  have hdegE_le : ∀ c v, v ∈ sc.ctx.P → degE c v ≤ sc.ctx.d2 v - 7 := fun c v hvP => by
    have h1 := sc.degR_le_need (R := R) hvP
    have hv3 : v ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ hvP; simp only [mem_insert, mem_singleton] at hv3
    dsimp only [degE]; rw [hneed v hvP] at h1
    rcases hv3 with rfl | rfl | rfl <;> split_ifs <;> simp [e0, h01.symm, h02.symm, h12.symm] at * <;> omega
  have hdegE_v2 : ∀ c, degE c v₂ = sc.degR R v₂ := fun c => by
    dsimp only [degE]; rw [if_neg (by simp [e0, h02.symm, h12.symm]), add_zero]
  have hAc_le3 : ∀ c : Fin 6, (sc.A c).card ≤ 3 := fun c =>
    (card_le_card (sc.hAsub c)).trans (by rw [hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
  have hAc_ne : ∀ c ∈ R, 1 ≤ (sc.A c).card := fun c hcR => by
    obtain ⟨b, hb1, hble, _⟩ := hall c hcR; omega
  have hR_w6 : ∀ c ∈ R, 6 ≤ sc.ctx.w c := fun c hcR => by
    by_contra hlt5
    have hw4 : sc.ctx.w c ≤ 4 := by have := sc.ctx.hw_eq c; have := sc.ctx.ha_le2 c; omega
    obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
    have hle3 : b ≤ 3 := hble.trans (hAc_le3 c)
    have hemp : (sc.A c).filter (fun v => sc.ctx.av v c + 1 < degE c v + b) = ∅ := by
      rw [filter_eq_empty_iff]; intro v hvA
      have hvP := sc.hAsub c hvA
      have h1 := sc.ctx.av_ge_sub v c (sc.not_mem_S_of_mem_A hvA)
      have h2 := hdegE_le c v hvP; have h3 := sc.ctx.d2_ge8_of_mem_P hvP; omega
    change b ≤ ((sc.A c).filter fun v => sc.ctx.av v c + 1 < degE c v + b).card at hbcard
    rw [hemp, card_empty] at hbcard; omega
  have hno_Uhi2_sub_cs_d8 : ∀ {v : Fin 13}, sc.ctx.d2 v = 8 →
      (univ.filter fun c : Fin 6 => 2 ≤ sc.ctx.av v c) ⊆ {cstar} → False := fun {v} hd8 hsub => by
    let T := univ \ (sc.ctx.inS v₀ ∪ sc.ctx.inS v₁)
    have hT2 : 2 ≤ T.card := by
      have hi0 : (sc.ctx.inS v₀).card ≤ 2 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
      have hi1 : (sc.ctx.inS v₁).card ≤ 2 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
      have hu := card_union_le (sc.ctx.inS v₀) (sc.ctx.inS v₁)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
    exact sc.no_w_le_cstar_two_of_Uhi2_sub_cstar_d8 hd8 hsub hT2 fun c hc => by
      have hnot := (mem_sdiff.mp hc).2
      exact hcstar_maxw c (fun h => hnot (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))))
        (fun h => hnot (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))))
  have hno999 : sc.ctx.d2 v₂ = 9 → sc.ctx.n3 = 7 := sc.no_d2_999_n8_of_3B hPeq h01 h02 h12 hd01 hd12 hsh0
  have hR_le2 := sc.P3B_eff_no_Ac3 hfix hPeq h01 h02 h12 hd01 hd12 hsum_d2 hneed hv0_notScs hv1_notScs hcstar_maxw hno999 R hRne hcs_nR hall
  have hex_good2 : 1 ≤ sc.degR R v₂ → ∃ c ∈ R, v₂ ∈ sc.A c ∧ sc.degR R v₂ ≤ sc.ctx.av v₂ c := by
    intro hdeg1; by_contra hnone; push Not at hnone
    obtain ⟨c₁, hc1m⟩ := card_pos.mp (by exact hdeg1 : 0 < (R.filter fun c => v₂ ∈ sc.A c).card)
    have hc1R : c₁ ∈ R := (mem_filter.mp hc1m).1; have hv2A1 : v₂ ∈ sc.A c₁ := (mem_filter.mp hc1m).2
    have hav1_lt := hnone c₁ hc1R hv2A1
    have hdeg2_le : sc.degR R v₂ ≤ sc.ctx.d2 v₂ - 7 := by
      have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; exact this
    have hd2_9 : sc.ctx.d2 v₂ = 9 := by have := sc.hAval c₁ v₂ hv2A1; omega
    have hd1_9 : sc.ctx.d2 v₁ = 9 := by omega
    have hdeg2_2 : sc.degR R v₂ = 2 := by have := sc.hAval c₁ v₂ hv2A1; omega
    have hn7 : sc.ctx.n3 = 7 := hno999 hd2_9
    obtain ⟨c₂, hc2m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨hc1R, hv2A1⟩)]; change 0 < sc.degR R v₂ - 1; omega :
      0 < ((R.filter fun x => v₂ ∈ sc.A x).erase c₁).card)
    have hc12 : c₁ ≠ c₂ := (mem_erase.mp hc2m).1.symm
    have hc2R : c₂ ∈ R := (mem_filter.mp (mem_erase.mp hc2m).2).1
    have hv2A2 : v₂ ∈ sc.A c₂ := (mem_filter.mp (mem_erase.mp hc2m).2).2
    have hA2_pair : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c₁, c₂} :=
      (eq_of_subset_of_card_le (fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv2A1⟩
        rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv2A2⟩)
        (by rw [card_pair hc12, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
    have h8 := sc.n3_eq8_of_Slow2_ge4_d9 hd2_9 (by
      have hsub : univ \ insert cstar (sc.ctx.inS v₂) ⊆ univ.filter fun x : Fin 6 => v₂ ∉ sc.ctx.S x ∧ sc.ctx.av v₂ x ≤ 2 :=
        fun x hx => by
          have hnot := (mem_sdiff.mp hx).2
          have hncs : x ≠ cstar := fun h => hnot (mem_insert.mpr (Or.inl h))
          have hnotS : v₂ ∉ sc.ctx.S x := fun h => hnot (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
          refine mem_filter.mpr ⟨mem_univ x, hnotS, ?_⟩
          by_cases h1 : x = c₁; subst h1; omega
          by_cases h2 : x = c₂; · subst x; have := hnone c₂ hc2R hv2A2; omega
          have hnot2 : v₂ ∉ sc.A x := fun h => by
            have hm : x ∈ ({c₁, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
            rcases mem_insert.mp hm with rfl | hm'; exact h1 rfl; exact h2 (mem_singleton.mp hm')
          by_cases h0 : sc.ctx.av v₂ x = 0; omega
          have hxle2 : (sc.A x).card ≤ 2 := by
            have hs : sc.A x ⊆ sc.ctx.P.erase v₂ := fun u hu => mem_erase.mpr ⟨fun h => hnot2 (h ▸ hu), sc.hAsub x hu⟩
            exact (card_le_card hs).trans (by rw [card_erase_of_mem hP2, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
          have hsw := sc.hswap v₂ hP2 c₁ x (fun h => h1 h.symm) (by rw [hfix]; simp [hR_ne_cs c₁ hc1R])
            (by rw [hfix]; simp [hncs]) hv2A1 (by omega) hnot2
          have hc1pos : 1 ≤ (sc.A c₁).card := card_pos.mpr ⟨v₂, hv2A1⟩; omega
      have hi2 : (sc.ctx.inS v₂).card = 1 := by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega
      have h4 : 4 ≤ (univ \ insert cstar (sc.ctx.inS v₂)).card := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have := card_insert_le cstar (sc.ctx.inS v₂); omega
      exact h4.trans (card_le_card hsub))
    omega
  have hex_good0 : 1 ≤ sc.degR R v₀ → ∃ c ∈ R, v₀ ∈ sc.A c ∧ degE c v₀ ≤ sc.ctx.av v₀ c :=
    sc.P3B_eff_hex_good0 hfix hPeq h01 h02 h12 hd01 hd12 hsum_d2 hneed hv0_notScs hv1_notScs hcstar_maxw hno999 R hRne hcs_nR hall hR_le2
  by_cases hd1_8 : sc.ctx.d2 v₁ = 8
  ·
    have hd2_8 : sc.ctx.d2 v₂ = 8 := by omega
    have hAc_sub02 : ∀ c : Fin 6, sc.A c ⊆ {v₀, v₂} := fun c v hv => by
      have hv3 : v ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c hv; simp only [mem_insert, mem_singleton] at hv3 ⊢
      rcases hv3 with hv0 | hv1 | hv2
      · exact Or.inl hv0
      · rw [hv1] at hv
        have h1 : 1 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ sc.A x).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
        rw [sc.hAdeg v₁ hP1, hneed v₁ hP1, if_neg h01.symm, if_pos rfl] at h1; omega
      · exact Or.inr hv2
    have hv2_ge2 : ∀ c ∈ R, v₂ ∈ sc.A c → 2 ≤ sc.ctx.av v₂ c := fun c hcR hv2A => by
      by_contra hlt2
      have hA2_eq : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c, hv2A⟩))
          (by rw [card_singleton, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
      have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₂ x) ⊆ {cstar} := fun x hx => by
        by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
        have hxc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
        have hnot2 : v₂ ∉ sc.A x := fun h => hxc (mem_singleton.mp (hA2_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
        have hxle1 : (sc.A x).card ≤ 1 := by
          have hs : sc.A x ⊆ {v₀} := fun u hu => by
            rcases mem_insert.mp (hAc_sub02 x hu) with rfl | h2'; exact mem_singleton_self _; exact absurd hu (mem_singleton.mp h2' ▸ hnot2)
          exact (card_le_card hs).trans (by rw [card_singleton])
        have havx := (mem_filter.mp hx).2
        have hsw := sc.hswap v₂ hP2 c x hxc.symm (by rw [hfix]; simp [hR_ne_cs c hcR]) (by rw [hfix]; simp [hncs]) hv2A (by omega) hnot2
        have hcpos : 1 ≤ (sc.A c).card := card_pos.mpr ⟨v₂, hv2A⟩; omega
      exact hno_Uhi2_sub_cs_d8 hd2_8 hsub
    have hdeg0_pos : 1 ≤ sc.degR R v₀ := by
      obtain ⟨c, hcR⟩ := hRne; obtain ⟨u, huA⟩ := card_pos.mp (hAc_ne c hcR)
      rcases mem_insert.mp (hAc_sub02 c huA) with hu0 | hu2
      · rw [hu0] at huA; exact sc.degR_pos_of_mem hcR huA
      · by_contra h0; rw [mem_singleton.mp hu2] at huA
        have hsub : sc.A c ⊆ {v₂} := fun x hx => by
          rcases mem_insert.mp (hAc_sub02 c hx) with rfl | hx2
          · have := sc.degR_pos_of_mem hcR hx; omega
          · exact hx2
        obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
        have hle1 : (sc.A c).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
        have hdeg2_1 : sc.degR R v₂ = 1 := by have := sc.degR_pos_of_mem hcR huA; have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; omega
        have hemp : (sc.A c).filter (fun x => sc.ctx.av x c + 1 < degE c x + b) = ∅ := by
          rw [filter_eq_empty_iff]; intro x hx; rw [mem_singleton.mp (hsub hx), hdegE_v2 c]; have := hv2_ge2 c hcR huA; omega
        change b ≤ ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b).card at hbcard
        rw [hemp, card_empty] at hbcard; omega
    obtain ⟨c0, hc0R, hv0c0, hgv0⟩ := hex_good0 hdeg0_pos
    obtain ⟨b, hb1, hble, hbcard⟩ := hall c0 hc0R
    change b ≤ ((sc.A c0).filter fun x => sc.ctx.av x c0 + 1 < degE c0 x + b).card at hbcard
    have hle2 := hR_le2 c0 hc0R
    have hdeg2_le1 : sc.degR R v₂ ≤ 1 := by have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; omega
    by_cases hb1' : b = 1
    · have hemp : (sc.A c0).filter (fun x => sc.ctx.av x c0 + 1 < degE c0 x + b) = ∅ := by
        rw [filter_eq_empty_iff]; intro x hx
        rcases mem_insert.mp (hAc_sub02 c0 hx) with rfl | hx2; omega
        rw [mem_singleton.mp hx2] at hx ⊢; rw [hdegE_v2 c0]; have := hv2_ge2 c0 hc0R hx; omega
      rw [hemp, card_empty] at hbcard; omega
    · have hb2' : b = 2 := by omega
      have hsub : (sc.A c0).filter (fun x => sc.ctx.av x c0 + 1 < degE c0 x + b) ⊆ {v₀} := fun x hx => by
        have h1 := (mem_filter.mp hx).1; have h2 := (mem_filter.mp hx).2
        rcases mem_insert.mp (hAc_sub02 c0 h1) with rfl | h1'; exact mem_singleton_self _
        rw [mem_singleton.mp h1'] at h1 h2; rw [hdegE_v2 c0] at h2; have := hv2_ge2 c0 hc0R h1; omega
      have := (card_le_card hsub).trans (by rw [card_singleton]); omega
  ·
    have hd1_9 : sc.ctx.d2 v₁ = 9 := by omega
    have hneed1 : sc.need v₁ = 1 := by rw [hneed v₁ hP1, if_neg h01.symm, if_pos rfl]; omega
    have hv1_safe : ∀ c ∈ R, v₁ ∈ sc.A c → degE c v₁ ≤ sc.ctx.av v₁ c ∧ ((sc.A c).card = 2 → degE c v₁ + 1 ≤ sc.ctx.av v₁ c) := by
      intro c hcR hv1A
      have hdeg1_1 : sc.degR R v₁ = 1 := by have := sc.degR_pos_of_mem hcR hv1A; have := sc.degR_le_need (R := R) hP1; omega
      have hA1_eq : (univ.filter fun x : Fin 6 => v₁ ∈ sc.A x) = {c} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c, hv1A⟩))
          (by rw [card_singleton, sc.hAdeg v₁ hP1, hneed1])).symm
      have hnot1_all : ∀ x : Fin 6, x ≠ c → v₁ ∉ sc.A x := fun x hne h =>
        hne (mem_singleton.mp (hA1_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
      have hav1_ge2 : 2 ≤ sc.ctx.av v₁ c := by
        by_contra hlt2
        by_cases hc2 : (sc.A c).card = 2
        · have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₁ x) ⊆ {cstar} := fun x hx => by
            by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
            have hxc : x ≠ c := fun h => by subst h; have := (mem_filter.mp hx).2; omega
            have hxle2 : (sc.A x).card ≤ 2 := by
              have hs : sc.A x ⊆ sc.ctx.P.erase v₁ := fun u hu => mem_erase.mpr ⟨fun h => hnot1_all x hxc (h ▸ hu), sc.hAsub x hu⟩
              exact (card_le_card hs).trans (by rw [card_erase_of_mem hP1, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
            have havx := (mem_filter.mp hx).2
            have hsw := sc.hswap v₁ hP1 c x (Ne.symm hxc) (by rw [hfix]; simp [hR_ne_cs c hcR]) (by rw [hfix]; simp [hncs]) hv1A (by omega) (hnot1_all x hxc)
            omega
          have := ((sc.ctx.card_Uhi_ge hP1).2.1 hd1_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        · have hc1 : (sc.A c).card = 1 := by have := hR_le2 c hcR; have := hAc_ne c hcR; omega
          have hAc_sub : sc.A c ⊆ {v₁} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv1A) (by rw [card_singleton]; omega)).symm.subset
          have hdj : Disjoint e0 (sc.ctx.S c) := by
            by_contra hndj
            obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
            have hemp : (sc.A c).filter (fun x => sc.ctx.av x c + 1 < degE c x + b) = ∅ := by
              rw [filter_eq_empty_iff]; intro x hx; rw [mem_singleton.mp (hAc_sub hx)]
              dsimp only [degE]; rw [if_neg (by tauto)]; have := sc.hAval c v₁ hv1A; omega
            change b ≤ ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b).card at hbcard
            rw [hemp, card_empty] at hbcard; omega
          have hwcs8 : 8 ≤ sc.ctx.w cstar := by
            have := sc.ctx.av_ge_sub v₁ c (sc.not_mem_S_of_mem_A hv1A)
            have := hcstar_maxw c ((hdisj_iff c).mp hdj).1 ((hdisj_iff c).mp hdj).2; omega
          have hmcs2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
          let Sl := univ \ insert cstar (sc.ctx.inS v₁)
          have hi1 : (sc.ctx.inS v₁).card = 1 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
          have hcs_ninS1 : cstar ∉ sc.ctx.inS v₁ := fun h => hv1_notScs (mem_filter.mp h).2
          have hSl4 : Sl.card = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hcs_ninS1, hi1]
          have hSl_av2 : ∀ x ∈ Sl, v₁ ∉ sc.ctx.S x ∧ sc.ctx.av v₁ x ≤ 2 := fun x hx => by
            have hnot := (mem_sdiff.mp hx).2
            have hncs : x ≠ cstar := fun h => hnot (mem_insert.mpr (Or.inl h))
            have hnotS : v₁ ∉ sc.ctx.S x := fun h => hnot (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
            by_cases hxc : x = c; subst hxc; exact ⟨hnotS, by omega⟩
            by_cases h0 : sc.ctx.av v₁ x = 0; exact ⟨hnotS, by omega⟩
            have hxle2 : (sc.A x).card ≤ 2 := by
              have hs : sc.A x ⊆ sc.ctx.P.erase v₁ := fun u hu => mem_erase.mpr ⟨fun h => hnot1_all x hxc (h ▸ hu), sc.hAsub x hu⟩
              exact (card_le_card hs).trans (by rw [card_erase_of_mem hP1, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
            have hsw := sc.hswap v₁ hP1 c x (Ne.symm hxc) (by rw [hfix]; simp [hR_ne_cs c hcR]) (by rw [hfix]; simp [hncs]) hv1A (by omega) (hnot1_all x hxc)
            exact ⟨hnotS, by omega⟩
          have hSl_m2 : ∀ x ∈ Sl, 2 ≤ sc.ctx.m x := fun x hx => by
            have := sc.ctx.av_ge_sub v₁ x (hSl_av2 x hx).1; have := (hSl_av2 x hx).2; have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
          let Sl2 := Sl.filter fun x => sc.ctx.m x ≤ 2
          let Sl3 := Sl.filter fun x => 3 ≤ sc.ctx.m x
          have hm2_le1 : Sl2.card ≤ 1 := by
            by_contra h2
            obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ Sl2.card)
            obtain ⟨x₁, x₂, hx12, hs2eq⟩ := card_eq_two.mp hs2c
            have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
            have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
            have hpair := sc.ctx.av_add_av_ge v₁ hx12 (hSl_av2 x₁ h1.1).1 (hSl_av2 x₂ h2'.1).1
            have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
            have := (hSl_av2 x₁ h1.1).2; have := (hSl_av2 x₂ h2'.1).2; omega
          have hsp : Sl = Sl2 ∪ Sl3 := by
            ext x; simp only [Sl2, Sl3, mem_union, mem_filter]
            exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
              fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
          have hdj' : Disjoint Sl2 Sl3 := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj'] at hsc
          have hsum_Sl : 11 ≤ ∑ x ∈ Sl, sc.ctx.m x := by
            rw [hsp, sum_union hdj']
            have s2 : 2 * Sl2.card ≤ ∑ x ∈ Sl2, sc.ctx.m x := by
              calc 2 * Sl2.card = ∑ _x ∈ Sl2, 2 := by simp [mul_comm]
                _ ≤ ∑ x ∈ Sl2, sc.ctx.m x := sum_le_sum fun x hx => hSl_m2 x (mem_filter.mp hx).1
            have s3 : 3 * Sl3.card ≤ ∑ x ∈ Sl3, sc.ctx.m x := by
              calc 3 * Sl3.card = ∑ _x ∈ Sl3, 3 := by simp [mul_comm]
                _ ≤ ∑ x ∈ Sl3, sc.ctx.m x := sum_le_sum fun x hx => (mem_filter.mp hx).2
            omega
          have hsum_inS : 1 ≤ ∑ x ∈ sc.ctx.inS v₁, sc.ctx.m x := by
            calc 1 = ∑ _x ∈ sc.ctx.inS v₁, 1 := by rw [sum_const, smul_eq_mul, hi1]
              _ ≤ ∑ x ∈ sc.ctx.inS v₁, sc.ctx.m x := sum_le_sum fun x _ => sc.ctx.m_ge1 x
          have hdj_all : Disjoint Sl (insert cstar (sc.ctx.inS v₁)) := disjoint_sdiff_self_left
          have htot := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ (Sl ∪ insert cstar (sc.ctx.inS v₁)))
          rw [sum_union hdj_all, sum_insert hcs_ninS1] at htot
          have := sc.ctx.sum_m_eq; have := sc.ctx.hn3_rng; omega
      refine ⟨by dsimp only [degE]; split_ifs <;> omega, fun hc2 => ?_⟩
      by_cases hdj : Disjoint e0 (sc.ctx.S c)
      ·
        dsimp only [degE]; rw [if_pos ⟨by simp [e0], hdj⟩]
        by_contra hlt3
        have hav1_2 : sc.ctx.av v₁ c = 2 := by omega
        have hwcs7 : 7 ≤ sc.ctx.w cstar := by
          have := sc.ctx.av_ge_sub v₁ c (sc.not_mem_S_of_mem_A hv1A)
          have := hcstar_maxw c ((hdisj_iff c).mp hdj).1 ((hdisj_iff c).mp hdj).2; omega
        have hmcs2 : 2 ≤ sc.ctx.m cstar := by have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
        let Sl := univ \ insert cstar (sc.ctx.inS v₁)
        have hi1 : (sc.ctx.inS v₁).card = 1 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
        have hcs_ninS1 : cstar ∉ sc.ctx.inS v₁ := fun h => hv1_notScs (mem_filter.mp h).2
        have hSl4 : Sl.card = 4 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hcs_ninS1, hi1]
        have hSl_av2 : ∀ x ∈ Sl, v₁ ∉ sc.ctx.S x ∧ sc.ctx.av v₁ x ≤ 2 := fun x hx => by
          have hnot := (mem_sdiff.mp hx).2
          have hncs : x ≠ cstar := fun h => hnot (mem_insert.mpr (Or.inl h))
          have hnotS : v₁ ∉ sc.ctx.S x := fun h => hnot (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
          by_cases hxc : x = c; subst hxc; exact ⟨hnotS, by omega⟩
          by_cases h0 : sc.ctx.av v₁ x = 0; exact ⟨hnotS, by omega⟩
          have hxle2 : (sc.A x).card ≤ 2 := by
            have hs : sc.A x ⊆ sc.ctx.P.erase v₁ := fun u hu => mem_erase.mpr ⟨fun h => hnot1_all x hxc (h ▸ hu), sc.hAsub x hu⟩
            exact (card_le_card hs).trans (by rw [card_erase_of_mem hP1, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
          have hsw := sc.hswap v₁ hP1 c x (Ne.symm hxc) (by rw [hfix]; simp [hR_ne_cs c hcR]) (by rw [hfix]; simp [hncs]) hv1A (by omega) (hnot1_all x hxc)
          exact ⟨hnotS, by omega⟩
        have hSl_m2 : ∀ x ∈ Sl, 2 ≤ sc.ctx.m x := fun x hx => by
          have := sc.ctx.av_ge_sub v₁ x (hSl_av2 x hx).1; have := (hSl_av2 x hx).2; have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
        let Sl2 := Sl.filter fun x => sc.ctx.m x ≤ 2
        let Sl3 := Sl.filter fun x => 3 ≤ sc.ctx.m x
        have hm2_le1 : Sl2.card ≤ 1 := by
          by_contra h2
          obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ Sl2.card)
          obtain ⟨x₁, x₂, hx12, hs2eq⟩ := card_eq_two.mp hs2c
          have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
          have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
          have hpair := sc.ctx.av_add_av_ge v₁ hx12 (hSl_av2 x₁ h1.1).1 (hSl_av2 x₂ h2'.1).1
          have hmul : sc.ctx.m x₁ * sc.ctx.m x₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
          have := (hSl_av2 x₁ h1.1).2; have := (hSl_av2 x₂ h2'.1).2; omega
        have hsp : Sl = Sl2 ∪ Sl3 := by
          ext x; simp only [Sl2, Sl3, mem_union, mem_filter]
          exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
            fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
        have hdj' : Disjoint Sl2 Sl3 := disjoint_left.mpr fun x h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj'] at hsc
        have hsum_Sl : 11 ≤ ∑ x ∈ Sl, sc.ctx.m x := by
          rw [hsp, sum_union hdj']
          have s2 : 2 * Sl2.card ≤ ∑ x ∈ Sl2, sc.ctx.m x := by
            calc 2 * Sl2.card = ∑ _x ∈ Sl2, 2 := by simp [mul_comm]
              _ ≤ ∑ x ∈ Sl2, sc.ctx.m x := sum_le_sum fun x hx => hSl_m2 x (mem_filter.mp hx).1
          have s3 : 3 * Sl3.card ≤ ∑ x ∈ Sl3, sc.ctx.m x := by
            calc 3 * Sl3.card = ∑ _x ∈ Sl3, 3 := by simp [mul_comm]
              _ ≤ ∑ x ∈ Sl3, sc.ctx.m x := sum_le_sum fun x hx => (mem_filter.mp hx).2
          omega
        have hsum_inS : 1 ≤ ∑ x ∈ sc.ctx.inS v₁, sc.ctx.m x := by
          calc 1 = ∑ _x ∈ sc.ctx.inS v₁, 1 := by rw [sum_const, smul_eq_mul, hi1]
            _ ≤ ∑ x ∈ sc.ctx.inS v₁, sc.ctx.m x := sum_le_sum fun x _ => sc.ctx.m_ge1 x
        have hdj_all : Disjoint Sl (insert cstar (sc.ctx.inS v₁)) := disjoint_sdiff_self_left
        have htot := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ (Sl ∪ insert cstar (sc.ctx.inS v₁)))
        rw [sum_union hdj_all, sum_insert hcs_ninS1] at htot
        have := sc.ctx.sum_m_eq; have := sc.ctx.hn3_rng; omega
      · dsimp only [degE]; rw [if_neg (by tauto)]; omega
    have hcan_of_good2 : ∀ (c : Fin 6) (v u : Fin 13), c ∈ R → ({v, u} : Block13) = {v₀, v₂} →
        v ∈ sc.A c → degE c v ≤ sc.ctx.av v c → (u ∉ sc.A c ∨ degE c u + 1 ≤ sc.ctx.av u c) → False := by
      intro c v u hcR hpair hvA hgv hu_ok
      have hvu : v ≠ u := by
        have := congrArg Finset.card hpair; rw [card_pair h02] at this
        intro h; subst h; rw [pair_eq_singleton, card_singleton] at this; omega
      obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
      change b ≤ ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b).card at hbcard
      have hle2 := hR_le2 c hcR
      by_cases hb1' : b = 1
      · have hemp : (sc.A c).filter (fun x => sc.ctx.av x c + 1 < degE c x + b) = ∅ := by
          rw [filter_eq_empty_iff]; intro x hxA
          have hx3 : x ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c hxA; simp only [mem_insert, mem_singleton] at hx3
          by_cases hx1 : x = v₁
          · subst hx1; have := (hv1_safe c hcR hxA).1; omega
          · have hxv : x ∈ ({v, u} : Block13) := by
              rw [hpair]; simp only [mem_insert, mem_singleton] at hx3 ⊢
              rcases hx3 with rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hx1; exact Or.inr rfl
            rcases mem_insert.mp hxv with rfl | hxu; omega
            rw [mem_singleton.mp hxu] at hxA ⊢; rcases hu_ok with hnu | hgu; exact absurd hxA hnu; omega
        rw [hemp, card_empty] at hbcard; omega
      · have hb2' : b = 2 := by omega
        have hc2 : (sc.A c).card = 2 := by omega
        have hsub : (sc.A c).filter (fun x => sc.ctx.av x c + 1 < degE c x + b) ⊆ {v} := fun x hx => by
          have hxA := (mem_filter.mp hx).1; have hxlt := (mem_filter.mp hx).2
          have hx3 : x ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c hxA; simp only [mem_insert, mem_singleton] at hx3
          by_cases hx1 : x = v₁
          · subst hx1; have := (hv1_safe c hcR hxA).2 hc2; omega
          · have hxv : x ∈ ({v, u} : Block13) := by
              rw [hpair]; simp only [mem_insert, mem_singleton] at hx3 ⊢
              rcases hx3 with rfl | rfl | rfl; exact Or.inl rfl; exact absurd rfl hx1; exact Or.inr rfl
            rcases mem_insert.mp hxv with rfl | hxu; exact mem_singleton_self _
            rw [mem_singleton.mp hxu] at hxA hxlt; rcases hu_ok with hnu | hgu; exact absurd hxA hnu; omega
        have := (card_le_card hsub).trans (by rw [card_singleton]); omega
    have hdeg02_pos : 1 ≤ sc.degR R v₀ ∧ 1 ≤ sc.degR R v₂ := by
      obtain ⟨c, hcR⟩ := hRne
      have hex02 : ∃ x ∈ sc.A c, x ∈ ({v₀, v₂} : Block13) := by
        by_contra hno; push Not at hno
        have hsub : sc.A c ⊆ {v₁} := fun x hx => by
          have hx3 : x ∈ ({v₀, v₁, v₂} : Block13) := hPeq ▸ sc.hAsub c hx; simp only [mem_insert, mem_singleton] at hx3 ⊢
          rcases hx3 with rfl | rfl | rfl; exact absurd (by simp) (hno x hx); rfl; exact absurd (by simp) (hno x hx)
        obtain ⟨u, huA⟩ := card_pos.mp (hAc_ne c hcR)
        have hu1 : u = v₁ := mem_singleton.mp (hsub huA); rw [hu1] at huA
        obtain ⟨b, hb1, hble, hbcard⟩ := hall c hcR
        have hle1 : (sc.A c).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
        have hemp : (sc.A c).filter (fun x => sc.ctx.av x c + 1 < degE c x + b) = ∅ := by
          rw [filter_eq_empty_iff]; intro x hxA; rw [mem_singleton.mp (hsub hxA)]; have := (hv1_safe c hcR huA).1; omega
        change b ≤ ((sc.A c).filter fun x => sc.ctx.av x c + 1 < degE c x + b).card at hbcard
        rw [hemp, card_empty] at hbcard; omega
      obtain ⟨x, hxA, hx02⟩ := hex02
      rcases mem_insert.mp hx02 with hx0 | hx'
      · rw [hx0] at hxA
        have h0 : 1 ≤ sc.degR R v₀ := sc.degR_pos_of_mem hcR hxA
        obtain ⟨c0, hc0R, hv0c0, hgv0⟩ := hex_good0 h0
        have hv2c0 : v₂ ∈ sc.A c0 := by by_contra hnot; exact hcan_of_good2 c0 v₀ v₂ hc0R rfl hv0c0 hgv0 (Or.inl hnot)
        exact ⟨h0, sc.degR_pos_of_mem hc0R hv2c0⟩
      · rw [mem_singleton.mp hx'] at hxA
        have h2 : 1 ≤ sc.degR R v₂ := sc.degR_pos_of_mem hcR hxA
        obtain ⟨c2, hc2R, hv2c2, hgv2⟩ := hex_good2 h2
        have hv0c2 : v₀ ∈ sc.A c2 := by
          by_contra hnot; exact hcan_of_good2 c2 v₂ v₀ hc2R (pair_comm _ _) hv2c2 (by rw [hdegE_v2]; exact hgv2) (Or.inl hnot)
        exact ⟨sc.degR_pos_of_mem hc2R hv0c2, h2⟩
    obtain ⟨c0, hc0R, hv0c0, hgv0⟩ := hex_good0 hdeg02_pos.1
    have hv2c0 : v₂ ∈ sc.A c0 := by by_contra hnot; exact hcan_of_good2 c0 v₀ v₂ hc0R rfl hv0c0 hgv0 (Or.inl hnot)
    have hc0_eq2 : (sc.A c0).card = 2 := by
      have hge := (by rw [card_pair h02] : 2 = ({v₀, v₂} : Block13).card).trans_le
        (card_le_card (show ({v₀, v₂} : Block13) ⊆ sc.A c0 from fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'; exact hv0c0; rw [mem_singleton.mp hx']; exact hv2c0))
      have := hR_le2 c0 hc0R; omega
    have hav2_c0_le : sc.ctx.av v₂ c0 ≤ sc.degR R v₂ := by
      by_contra hgt; exact hcan_of_good2 c0 v₀ v₂ hc0R rfl hv0c0 hgv0 (Or.inr (by rw [hdegE_v2]; omega))
    have hdeg2_le2 : sc.degR R v₂ ≤ 2 := by have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; omega
    by_cases hdeg2_1 : sc.degR R v₂ = 1
    ·
      have hav2_c0_1 : sc.ctx.av v₂ c0 = 1 := by have := sc.hAval c0 v₂ hv2c0; omega
      by_cases hd2_8 : sc.ctx.d2 v₂ = 8
      · have hA2_eq : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c0} :=
          (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ c0, hv2c0⟩))
            (by rw [card_singleton, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
        have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₂ x) ⊆ {cstar} := fun x hx => by
          by_contra hcs; have hncs : x ≠ cstar := fun h => hcs (mem_singleton.mpr h)
          have hxc : x ≠ c0 := fun h => by subst h; have := (mem_filter.mp hx).2; omega
          have hnot2 : v₂ ∉ sc.A x := fun h => hxc (mem_singleton.mp (hA2_eq ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
          have hxle2 : (sc.A x).card ≤ 2 := by
            have hs : sc.A x ⊆ sc.ctx.P.erase v₂ := fun u hu => mem_erase.mpr ⟨fun h => hnot2 (h ▸ hu), sc.hAsub x hu⟩
            exact (card_le_card hs).trans (by rw [card_erase_of_mem hP2, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
          have havx := (mem_filter.mp hx).2
          have hsw := sc.hswap v₂ hP2 c0 x hxc.symm (by rw [hfix]; simp [hR_ne_cs c0 hc0R]) (by rw [hfix]; simp [hncs]) hv2c0 (by omega) hnot2
          omega
        exact hno_Uhi2_sub_cs_d8 hd2_8 hsub
      ·
        have hd2_9 : sc.ctx.d2 v₂ = 9 := by omega
        have hn7 : sc.ctx.n3 = 7 := hno999 hd2_9
        have hA2_2 : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x).card = 2 := by
          rw [sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega
        obtain ⟨c_out, hcout_m⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ c0, hv2c0⟩), hA2_2]; omega :
          0 < ((univ.filter fun x : Fin 6 => v₂ ∈ sc.A x).erase c0).card)
        have hcout_ne : c_out ≠ c0 := (mem_erase.mp hcout_m).1
        have hv2_out : v₂ ∈ sc.A c_out := (mem_filter.mp (mem_erase.mp hcout_m).2).2
        have hcout_ncs : c_out ≠ cstar := fun h => by rw [h, sc.hAfix cstar (by rw [hfix]; simp)] at hv2_out; exact notMem_empty _ hv2_out
        have hA2_pair : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c0, c_out} :=
          (eq_of_subset_of_card_le (fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv2c0⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv2_out⟩)
            (by rw [card_pair hcout_ne.symm, hA2_2])).symm
        have hx_av1 : ∀ x : Fin 6, x ≠ cstar → x ≠ c_out → sc.ctx.av v₂ x ≤ 1 := fun x h2 h1 => by
          by_cases h0 : x = c0; subst h0; omega
          have hnot2 : v₂ ∉ sc.A x := fun h => by
            have hm : x ∈ ({c0, c_out} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
            rcases mem_insert.mp hm with rfl | hm'; exact h0 rfl; exact h1 (mem_singleton.mp hm')
          have hxle2 : (sc.A x).card ≤ 2 := by
            have hs : sc.A x ⊆ sc.ctx.P.erase v₂ := fun u hu => mem_erase.mpr ⟨fun h => hnot2 (h ▸ hu), sc.hAsub x hu⟩
            exact (card_le_card hs).trans (by rw [card_erase_of_mem hP2, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
          by_cases ha0 : sc.ctx.av v₂ x = 0; omega
          have hsw := sc.hswap v₂ hP2 c0 x (fun h => h0 h.symm) (by rw [hfix]; simp [hR_ne_cs c0 hc0R]) (by rw [hfix]; simp [h2]) hv2c0 (by omega) hnot2
          omega
        have hcs_notS2 : v₂ ∉ sc.ctx.S cstar := fun hS2 => by
          have hsub : (univ.filter fun x : Fin 6 => 2 ≤ sc.ctx.av v₂ x) ⊆ {c_out} := fun x hx => by
            by_contra hne; have hne' : x ≠ c_out := fun h => hne (mem_singleton.mpr h)
            have hncs : x ≠ cstar := fun h => by subst h; have := sc.ctx.av_zero_of_mem_S hS2; have := (mem_filter.mp hx).2; omega
            have := hx_av1 x hncs hne'; have := (mem_filter.mp hx).2; omega
          have := ((sc.ctx.card_Uhi_ge hP2).2.1 hd2_9).1; have := (card_le_card hsub).trans (by rw [card_singleton]); omega
        let S3 := (univ \ ({c_out, cstar} : Finset (Fin 6))).filter fun x => v₂ ∉ sc.ctx.S x
        have hS3_ge3 : 3 ≤ S3.card := by
          have h1 : (univ \ ({c_out, cstar} : Finset (Fin 6))).card = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hcout_ncs]
          have hsp : (univ \ ({c_out, cstar} : Finset (Fin 6))) = S3 ∪ ((univ \ ({c_out, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) := by
            ext x; simp only [S3, mem_union, mem_filter]; tauto
          have hdj : Disjoint S3 ((univ \ ({c_out, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) :=
            disjoint_left.mpr fun x h1' h2' => (mem_filter.mp h1').2 (mem_filter.mp h2').2
          have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
          have hi2 : (sc.ctx.inS v₂).card = 1 := by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega
          have hle := card_le_card (show ((univ \ ({c_out, cstar} : Finset (Fin 6))).filter fun x => v₂ ∈ sc.ctx.S x) ⊆ sc.ctx.inS v₂ from
            fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
          omega
        obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hS3_ge3
        have hT3_av1 : ∀ x ∈ T3, v₂ ∉ sc.ctx.S x ∧ sc.ctx.av v₂ x ≤ 1 := fun x hx => by
          have hm := mem_filter.mp (hT3sub hx); have hne := (mem_sdiff.mp hm.1).2; simp [mem_insert, mem_singleton] at hne
          exact ⟨hm.2, hx_av1 x hne.2 hne.1⟩
        have hwcs8 : 8 ≤ sc.ctx.w cstar := by
          have hlt : (sc.ctx.inS v₀ ∪ sc.ctx.inS v₁).card < T3.card := by
            have hi0 : (sc.ctx.inS v₀).card ≤ 1 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
            have hi1 : (sc.ctx.inS v₁).card = 1 := by have := sc.ctx.inS_card v₁; have := sc.ctx.deg12 v₁; omega
            have hu := card_union_le (sc.ctx.inS v₀) (sc.ctx.inS v₁); omega
          obtain ⟨z, hzT3, hzn⟩ := exists_mem_notMem_of_card_lt_card hlt
          have hzw : 8 ≤ sc.ctx.w z := by have := sc.ctx.av_ge_sub v₂ z (hT3_av1 z hzT3).1; have := (hT3_av1 z hzT3).2; omega
          exact hzw.trans (hcstar_maxw z (fun h => hzn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))))
            (fun h => hzn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))))
        exact sc.no_three_Slow1_one_w7_of_d9_n7 hn7 hd2_9 hT3c hT3_av1
          (fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this) hcs_notS2 (by omega)
    ·
      have hdeg2_2 : sc.degR R v₂ = 2 := by omega
      have hd2_9 : sc.ctx.d2 v₂ = 9 := by have := sc.degR_le_need (R := R) hP2; rw [hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm] at this; omega
      have hn7 : sc.ctx.n3 = 7 := hno999 hd2_9
      obtain ⟨c_hi, hchiR, hv2_hi, hgv2⟩ := hex_good2 hdeg02_pos.2
      have hv0_hi : v₀ ∈ sc.A c_hi := by
        by_contra hnot; exact hcan_of_good2 c_hi v₂ v₀ hchiR (pair_comm _ _) hv2_hi (by rw [hdegE_v2]; exact hgv2) (Or.inl hnot)
      have hchi_eq2 : (sc.A c_hi).card = 2 := by
        have hge := (by rw [card_pair h02] : 2 = ({v₀, v₂} : Block13).card).trans_le
          (card_le_card (show ({v₀, v₂} : Block13) ⊆ sc.A c_hi from fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact hv0_hi; rw [mem_singleton.mp hx']; exact hv2_hi))
        have := hR_le2 c_hi hchiR; omega
      by_cases h3ex : ∃ c₂ ∈ R, v₂ ∈ sc.A c₂ ∧ 3 ≤ sc.ctx.av v₂ c₂
      ·
        obtain ⟨c₂, hc2R, hv2c2, h3c2⟩ := h3ex
        have hne02 : c0 ≠ c₂ := fun h => by subst h; omega
        have hv0c2 : v₀ ∈ sc.A c₂ := by
          by_contra hnot; exact hcan_of_good2 c₂ v₂ v₀ hc2R (pair_comm _ _) hv2c2 (by rw [hdegE_v2]; omega) (Or.inl hnot)
        have hc2_eq2 : (sc.A c₂).card = 2 := by
          have hge := (by rw [card_pair h02] : 2 = ({v₀, v₂} : Block13).card).trans_le
            (card_le_card (show ({v₀, v₂} : Block13) ⊆ sc.A c₂ from fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'; exact hv0c2; rw [mem_singleton.mp hx']; exact hv2c2))
          have := hR_le2 c₂ hc2R; omega
        have hav0_2_lt : sc.ctx.av v₀ c₂ < degE c₂ v₀ := by
          by_contra hge; exact hcan_of_good2 c₂ v₀ v₂ hc2R rfl hv0c2 (by omega) (Or.inr (by rw [hdegE_v2]; omega))
        have hav0_2_le : sc.ctx.av v₀ c₂ ≤ sc.degR R v₀ := by dsimp only [degE] at hav0_2_lt; split_ifs at hav0_2_lt <;> omega
        have hA2_pair : (univ.filter fun x : Fin 6 => v₂ ∈ sc.A x) = {c0, c₂} :=
          (eq_of_subset_of_card_le (fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv2c0⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv2c2⟩)
            (by rw [card_pair hne02, sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; omega)).symm
        have hdeg0_ge2 : 2 ≤ sc.degR R v₀ := by
          have hs : ({c0, c₂} : Finset (Fin 6)) ⊆ R.filter fun x => v₀ ∈ sc.A x := fun x hx => by
            rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨hc0R, hv0c0⟩
            rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hc2R, hv0c2⟩
          exact (by rw [card_pair hne02] : 2 = ({c0, c₂} : Finset (Fin 6)).card).trans_le (card_le_card hs)
        have hdeg0_le : sc.degR R v₀ ≤ sc.ctx.d2 v₀ - 8 := by
          have := sc.degR_le_need (R := R) hP0; rw [hneed v₀ hP0, if_pos rfl] at this; exact this
        have hnot0_le : ∀ x : Fin 6, x ≠ cstar → v₀ ∉ sc.A x → sc.ctx.av v₀ x ≤ sc.ctx.av v₀ c₂ := fun x hncs hnot => by
          by_cases h0 : sc.ctx.av v₀ x = 0; omega
          have hxle2 : (sc.A x).card ≤ 2 := by
            have hs : sc.A x ⊆ sc.ctx.P.erase v₀ := fun u hu => mem_erase.mpr ⟨fun h => hnot (h ▸ hu), sc.hAsub x hu⟩
            exact (card_le_card hs).trans (by rw [card_erase_of_mem hP0, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
          have hsw := sc.hswap v₀ hP0 c₂ x (fun h => hnot (h ▸ hv0c2)) (by rw [hfix]; simp [hR_ne_cs c₂ hc2R])
            (by rw [hfix]; simp [hncs]) hv0c2 (by omega) hnot
          omega
        have hother_lt : ∀ x ∈ R, v₀ ∈ sc.A x → x ≠ c0 → sc.ctx.av v₀ x ≤ sc.degR R v₀ := fun x hxR hv0x hnc0 => by
          by_cases hh : x = c₂; subst hh; exact hav0_2_le
          have hnot2 : v₂ ∉ sc.A x := fun h => by
            have hm : x ∈ ({c0, c₂} : Finset (Fin 6)) := hA2_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
            rcases mem_insert.mp hm with rfl | hm'; exact hnc0 rfl; exact hh (mem_singleton.mp hm')
          have hlt : sc.ctx.av v₀ x < degE x v₀ := by
            by_contra hge; exact hcan_of_good2 x v₀ v₂ hxR rfl hv0x (by omega) (Or.inl hnot2)
          dsimp only [degE] at hlt; split_ifs at hlt <;> omega
        by_cases h10 : sc.ctx.d2 v₀ = 10
        ·
          have hdeg0_2 : sc.degR R v₀ = 2 := by omega
          have hA0_pair : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x) = {c0, c₂} :=
            (eq_of_subset_of_card_le (fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨mem_univ _, hv0c0⟩
              rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hv0c2⟩)
              (by rw [card_pair hne02, sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega)).symm
          have hmc0_2 : 2 ≤ sc.ctx.m c0 := by have := hR_w6 c0 hc0R; have := sc.ctx.hw_eq c0; dsimp only [Ctx6H2.m]; omega
          let S3 := (univ \ ({c0, cstar} : Finset (Fin 6))).filter fun x => v₀ ∉ sc.ctx.S x
          have hS3_ge3 : 3 ≤ S3.card := by
            have h1 : (univ \ ({c0, cstar} : Finset (Fin 6))).card = 4 := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair (hR_ne_cs c0 hc0R)]
            have hsp : (univ \ ({c0, cstar} : Finset (Fin 6))) = S3 ∪ ((univ \ ({c0, cstar} : Finset (Fin 6))).filter fun x => v₀ ∈ sc.ctx.S x) := by
              ext x; simp only [S3, mem_union, mem_filter]; tauto
            have hdj : Disjoint S3 ((univ \ ({c0, cstar} : Finset (Fin 6))).filter fun x => v₀ ∈ sc.ctx.S x) :=
              disjoint_left.mpr fun x h1' h2' => (mem_filter.mp h1').2 (mem_filter.mp h2').2
            have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
            have hi0 : (sc.ctx.inS v₀).card = 1 := by have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
            have hle := card_le_card (show ((univ \ ({c0, cstar} : Finset (Fin 6))).filter fun x => v₀ ∈ sc.ctx.S x) ⊆ sc.ctx.inS v₀ from
              fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
            omega
          obtain ⟨T3, hT3sub, hT3c⟩ := exists_subset_card_eq hS3_ge3
          have hT3_av : ∀ x ∈ T3, v₀ ∉ sc.ctx.S x ∧ sc.ctx.av v₀ x ≤ sc.ctx.av v₀ c₂ := fun x hx => by
            have hm := mem_filter.mp (hT3sub hx); have hne := (mem_sdiff.mp hm.1).2; simp [mem_insert, mem_singleton] at hne
            by_cases hh : x = c₂; subst hh; exact ⟨hm.2, le_rfl⟩
            have hnot0 : v₀ ∉ sc.A x := fun h => by
              have hmem : x ∈ ({c0, c₂} : Finset (Fin 6)) := hA0_pair ▸ mem_filter.mpr ⟨mem_univ x, h⟩
              rcases mem_insert.mp hmem with rfl | hmem'; exact hne.1 rfl; exact hh (mem_singleton.mp hmem')
            exact ⟨hm.2, hnot0_le x hne.2 hnot0⟩
          have hc0_nT3 : c0 ∉ T3 := fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this
          have hcs_nT3 : cstar ∉ T3 := fun h => by have := (mem_sdiff.mp (mem_filter.mp (hT3sub h)).1).2; simp at this
          have haddm := sum_add_sum_compl (insert c0 (insert cstar T3)) sc.ctx.m
          have hT5c : (insert c0 (insert cstar T3)).card = 5 := by
            rw [card_insert_of_notMem (by simp [hR_ne_cs c0 hc0R, hc0_nT3]), card_insert_of_notMem hcs_nT3, hT3c]
          have hsumC : 1 ≤ ∑ x ∈ (insert c0 (insert cstar T3))ᶜ, sc.ctx.m x := by
            have hc : (insert c0 (insert cstar T3))ᶜ.card = 1 := by rw [card_compl, Fintype.card_fin, hT5c]
            calc 1 = ∑ _x ∈ (insert c0 (insert cstar T3))ᶜ, 1 := by rw [sum_const, smul_eq_mul, hc]
              _ ≤ ∑ x ∈ (insert c0 (insert cstar T3))ᶜ, sc.ctx.m x := sum_le_sum fun x _ => sc.ctx.m_ge1 x
          rw [sum_insert (by simp [hR_ne_cs c0 hc0R, hc0_nT3]), sum_insert hcs_nT3, sc.ctx.sum_m_eq] at haddm
          by_cases hav0_1 : sc.ctx.av v₀ c₂ ≤ 1
          ·
            have hsum_T3 : 9 ≤ ∑ x ∈ T3, sc.ctx.m x := by
              calc 9 = ∑ _x ∈ T3, 3 := by rw [sum_const, smul_eq_mul, hT3c]
                _ ≤ ∑ x ∈ T3, sc.ctx.m x := sum_le_sum fun x hx => by
                    have := sc.ctx.av_ge_sub v₀ x (hT3_av x hx).1; have := (hT3_av x hx).2
                    have := sc.ctx.hw_eq x; have := sc.ctx.ha_le2 x; dsimp only [Ctx6H2.m]; omega
            have := sc.ctx.m_ge1 cstar; omega
          ·
            have hdj2 : Disjoint e0 (sc.ctx.S c₂) := by
              dsimp only [degE] at hav0_2_lt; by_contra hndj; rw [if_neg (by tauto)] at hav0_2_lt; omega
            have hmcs2 : 2 ≤ sc.ctx.m cstar := by
              have := sc.ctx.av_ge_sub v₀ c₂ (sc.not_mem_S_of_mem_A hv0c2)
              have := hcstar_maxw c₂ ((hdisj_iff c₂).mp hdj2).1 ((hdisj_iff c₂).mp hdj2).2
              have := sc.ctx.hw_eq cstar; dsimp only [Ctx6H2.m]; omega
            have hT3_m2 : ∀ x ∈ T3, 2 ≤ sc.ctx.m x := fun x hx => by
              have := sc.ctx.av_ge_sub v₀ x (hT3_av x hx).1; have := (hT3_av x hx).2
              have := sc.ctx.hw_eq x; dsimp only [Ctx6H2.m]; omega
            let T3_2 := T3.filter fun x => sc.ctx.m x ≤ 2
            let T3_3 := T3.filter fun x => 3 ≤ sc.ctx.m x
            have hm2_le1 : T3_2.card ≤ 1 := by
              by_contra h2
              obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq (by omega : 2 ≤ T3_2.card)
              obtain ⟨a₁, a₂, ha12, hs2eq⟩ := card_eq_two.mp hs2c
              have h1 := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
              have h2' := mem_filter.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
              have hpair := sc.ctx.av_add_av_ge v₀ ha12 (hT3_av a₁ h1.1).1 (hT3_av a₂ h2'.1).1
              have hmul : sc.ctx.m a₁ * sc.ctx.m a₂ ≤ 4 := Nat.mul_le_mul h1.2 h2'.2
              have := (hT3_av a₁ h1.1).2; have := (hT3_av a₂ h2'.1).2; omega
            have hsp : T3 = T3_2 ∪ T3_3 := by
              ext x; simp only [T3_2, T3_3, mem_union, mem_filter]
              exact ⟨fun hx => by by_cases h : sc.ctx.m x ≤ 2; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩,
                fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
            have hdj : Disjoint T3_2 T3_3 := disjoint_left.mpr fun x h1 h2 => by
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
            have hsc := congrArg Finset.card hsp; rw [card_union_of_disjoint hdj] at hsc
            have hsum_T3 : 8 ≤ ∑ x ∈ T3, sc.ctx.m x := by
              rw [hsp, sum_union hdj]
              have s2 : 2 * T3_2.card ≤ ∑ x ∈ T3_2, sc.ctx.m x := by
                calc 2 * T3_2.card = ∑ _x ∈ T3_2, 2 := by simp [mul_comm]
                  _ ≤ ∑ x ∈ T3_2, sc.ctx.m x := sum_le_sum fun x hx => hT3_m2 x (mem_filter.mp hx).1
              have s3 : 3 * T3_3.card ≤ ∑ x ∈ T3_3, sc.ctx.m x := by
                calc 3 * T3_3.card = ∑ _x ∈ T3_3, 3 := by simp [mul_comm]
                  _ ≤ ∑ x ∈ T3_3, sc.ctx.m x := sum_le_sum fun x hx => (mem_filter.mp hx).2
              omega
            omega
        ·
          have h12' : sc.ctx.d2 v₀ = 12 := by clear * - hd0_le12 hd0_ne11 h10 hdeg0_le hdeg0_ge2; omega
          have hnotS0 : ∀ x : Fin 6, v₀ ∉ sc.ctx.S x := fun x hS => by
            have hpos : 1 ≤ (sc.ctx.inS v₀).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
            have := sc.ctx.inS_card v₀; have := sc.ctx.deg12 v₀; omega
          have hwc2_le9 : sc.ctx.w c₂ ≤ 9 := by have := sc.ctx.av_le_12_sub v₂ c₂ (sc.not_mem_S_of_mem_A hv2c2); omega
          have hav0_2_ge3 : 3 ≤ sc.ctx.av v₀ c₂ := by have := sc.ctx.av_ge_sub v₀ c₂ (hnotS0 c₂); omega
          have hA0_4 : (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x).card = 4 := by rw [sc.hAdeg v₀ hP0, hneed v₀ hP0, if_pos rfl]; omega
          have hcs_not0 : cstar ∉ univ.filter fun x : Fin 6 => v₀ ∈ sc.A x := fun h => by
            have h0 := (mem_filter.mp h).2; rw [sc.hAfix cstar (by rw [hfix]; simp)] at h0; exact notMem_empty _ h0
          obtain ⟨c_out, hcout_m⟩ := card_pos.mp (by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hcs_not0, hA0_4]; omega :
            0 < (univ \ insert cstar (univ.filter fun x : Fin 6 => v₀ ∈ sc.A x)).card)
          have hcout_not := (mem_sdiff.mp hcout_m).2
          have hcout_ncs : c_out ≠ cstar := fun h => hcout_not (mem_insert.mpr (Or.inl h))
          have hcout_not0 : v₀ ∉ sc.A c_out := fun h => hcout_not (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
          by_cases hd3' : sc.degR R v₀ = 3
          ·
            have hdj2 : Disjoint e0 (sc.ctx.S c₂) := by
              dsimp only [degE] at hav0_2_lt; by_contra hndj; rw [if_neg (by tauto)] at hav0_2_lt; omega
            have hmc2_3 : 3 ≤ sc.ctx.m c₂ := by have := sc.ctx.av_ge_sub v₀ c₂ (hnotS0 c₂); have := sc.ctx.hw_eq c₂; have := sc.ctx.ha_le2 c₂; dsimp only [Ctx6H2.m]; omega
            have hmcs_3 : 3 ≤ sc.ctx.m cstar := by
              have := sc.ctx.av_ge_sub v₀ c₂ (hnotS0 c₂); have := hcstar_maxw c₂ ((hdisj_iff c₂).mp hdj2).1 ((hdisj_iff c₂).mp hdj2).2
              have := sc.ctx.hw_eq cstar; have := sc.ctx.ha_le2 cstar; dsimp only [Ctx6H2.m]; omega
            have hmout_3 : 3 ≤ sc.ctx.m c_out := by
              have := hnot0_le c_out hcout_ncs hcout_not0; have := sc.ctx.av_ge_sub v₀ c_out (hnotS0 c_out)
              have := sc.ctx.hw_eq c_out; have := sc.ctx.ha_le2 c_out; dsimp only [Ctx6H2.m]; omega
            obtain ⟨c₃, hc3m⟩ := card_pos.mp (by
              have hs2 : ({c0, c₂} : Finset (Fin 6)) ⊆ R.filter fun x => v₀ ∈ sc.A x := fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'; exact mem_filter.mpr ⟨hc0R, hv0c0⟩
                rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hc2R, hv0c2⟩
              rw [card_sdiff_of_subset hs2, card_pair hne02]; change 0 < sc.degR R v₀ - 2; omega :
              0 < ((R.filter fun x => v₀ ∈ sc.A x) \ {c0, c₂}).card)
            have hc3R := (mem_filter.mp (mem_sdiff.mp hc3m).1).1; have hv0c3 := (mem_filter.mp (mem_sdiff.mp hc3m).1).2
            have hc3ne : c₃ ≠ c0 ∧ c₃ ≠ c₂ := by have := (mem_sdiff.mp hc3m).2; simp [mem_insert, mem_singleton] at this; exact this
            have hmc3_3 : 3 ≤ sc.ctx.m c₃ := by
              have := hother_lt c₃ hc3R hv0c3 hc3ne.1; have := sc.ctx.av_ge_sub v₀ c₃ (hnotS0 c₃)
              have := sc.ctx.hw_eq c₃; have := sc.ctx.ha_le2 c₃; dsimp only [Ctx6H2.m]; omega
            have hmc0_2 : 2 ≤ sc.ctx.m c0 := by have := hR_w6 c0 hc0R; have := sc.ctx.hw_eq c0; dsimp only [Ctx6H2.m]; omega
            have hcout_ne : c_out ≠ c₂ ∧ c_out ≠ c₃ ∧ c_out ≠ c0 :=
              ⟨fun h => hcout_not0 (h ▸ hv0c2), fun h => hcout_not0 (h ▸ hv0c3), fun h => hcout_not0 (h ▸ hv0c0)⟩
            let T5 : Finset (Fin 6) := {c₂, cstar, c_out, c₃, c0}
            have htot := sum_le_sum_of_subset (f := sc.ctx.m) (subset_univ T5)
            rw [sum_insert (by simp [hR_ne_cs c₂ hc2R, hcout_ne.1.symm, hc3ne.2.symm, hne02.symm]),
              sum_insert (by simp [hcout_ncs.symm, (hR_ne_cs c₃ hc3R).symm, (hR_ne_cs c0 hc0R).symm]),
              sum_insert (by simp [hcout_ne.2.1, hcout_ne.2.2]), sum_pair hc3ne.1] at htot
            have := sc.ctx.sum_m_eq; omega
          ·
            have hd4' : sc.degR R v₀ = 4 := by omega
            have hR0_eq : (R.filter fun x => v₀ ∈ sc.A x) = univ.filter fun x : Fin 6 => v₀ ∈ sc.A x :=
              eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩) (by rw [hA0_4]; change 4 ≤ sc.degR R v₀; omega)
            let M4 := univ \ ({c0, cstar} : Finset (Fin 6))
            have hM4c : M4.card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair (hR_ne_cs c0 hc0R)]
            have hM4_w8 : ∀ x ∈ M4, 8 ≤ sc.ctx.w x := fun x hx => by
              have hne := (mem_sdiff.mp hx).2; simp [mem_insert, mem_singleton] at hne
              by_cases hA : v₀ ∈ sc.A x
              · have hxR : x ∈ R := (mem_filter.mp (hR0_eq ▸ mem_filter.mpr ⟨mem_univ x, hA⟩)).1
                have := hother_lt x hxR hA hne.1; have := sc.ctx.av_ge_sub v₀ x (hnotS0 x); omega
              · have := hnot0_le x hne.2 hA; have := sc.ctx.av_ge_sub v₀ x (hnotS0 x); omega
            have haddw := sum_add_sum_compl ({c0, cstar} : Finset (Fin 6)) sc.ctx.w
            have hM4_eq : M4 = ({c0, cstar} : Finset (Fin 6))ᶜ := by ext x; simp [M4]
            rw [← hM4_eq, sum_pair (hR_ne_cs c0 hc0R), sc.ctx.sum_w_eq] at haddw
            have hwc0_6 := hR_w6 c0 hc0R
            by_cases hav0_4 : sc.ctx.av v₀ c₂ = 4
            · have hdj2 : Disjoint e0 (sc.ctx.S c₂) := by
                dsimp only [degE] at hav0_2_lt; by_contra hndj; rw [if_neg (by tauto)] at hav0_2_lt; omega
              have hwcs8 : 8 ≤ sc.ctx.w cstar := by
                have := sc.ctx.av_ge_sub v₀ c₂ (hnotS0 c₂)
                have := hcstar_maxw c₂ ((hdisj_iff c₂).mp hdj2).1 ((hdisj_iff c₂).mp hdj2).2; omega
              have hsum_M4 : 32 ≤ ∑ x ∈ M4, sc.ctx.w x := by
                calc 32 = ∑ _x ∈ M4, 8 := by rw [sum_const, smul_eq_mul, hM4c]
                  _ ≤ ∑ x ∈ M4, sc.ctx.w x := sum_le_sum hM4_w8
              omega
            · have hav0_3 : sc.ctx.av v₀ c₂ = 3 := by omega
              have hwc2_9 : 9 ≤ sc.ctx.w c₂ := by have := sc.ctx.av_ge_sub v₀ c₂ (hnotS0 c₂); omega
              have hwout_9 : 9 ≤ sc.ctx.w c_out := by
                have := hnot0_le c_out hcout_ncs hcout_not0; have := sc.ctx.av_ge_sub v₀ c_out (hnotS0 c_out); omega
              have hc2_M4 : c₂ ∈ M4 := mem_sdiff.mpr ⟨mem_univ _, by simp [hne02.symm, hR_ne_cs c₂ hc2R]⟩
              have hcout_ne0 : c_out ≠ c0 := fun h => hcout_not0 (h ▸ hv0c0)
              have hcout_M4 : c_out ∈ M4 := mem_sdiff.mpr ⟨mem_univ _, by simp [hcout_ne0, hcout_ncs]⟩
              have hne2o : c₂ ≠ c_out := fun h => hcout_not0 (h ▸ hv0c2)
              have hsub2 : ({c₂, c_out} : Finset (Fin 6)) ⊆ M4 := fun x hx => by
                rcases mem_insert.mp hx with rfl | hx'; exact hc2_M4; rw [mem_singleton.mp hx']; exact hcout_M4
              have hsum_M4 : 34 ≤ ∑ x ∈ M4, sc.ctx.w x := by
                rw [← sdiff_union_of_subset hsub2, sum_union disjoint_sdiff_self_left, sum_pair hne2o]
                have hc2 : (M4 \ {c₂, c_out}).card = 2 := by rw [card_sdiff_of_subset hsub2, hM4c, card_pair hne2o]
                have s2 : 16 ≤ ∑ x ∈ M4 \ {c₂, c_out}, sc.ctx.w x := by
                  calc 16 = ∑ _x ∈ M4 \ {c₂, c_out}, 8 := by rw [sum_const, smul_eq_mul, hc2]
                    _ ≤ ∑ x ∈ M4 \ {c₂, c_out}, sc.ctx.w x := sum_le_sum fun x hx => hM4_w8 x (mem_sdiff.mp hx).1
                omega
              have := sc.ctx.hw_ge3 cstar; omega
      ·
        push Not at h3ex
        have hA2_eqR : (R.filter fun x => v₂ ∈ sc.A x) = univ.filter fun x : Fin 6 => v₂ ∈ sc.A x :=
          eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩)
            (by rw [sc.hAdeg v₂ hP2, hneed v₂ hP2, if_neg h02.symm, if_neg h12.symm]; change _ ≤ sc.degR R v₂; omega)
        have h8 := sc.n3_eq8_of_Slow2_ge4_d9 hd2_9 (by
          have hsub : univ \ insert cstar (sc.ctx.inS v₂) ⊆ univ.filter fun x : Fin 6 => v₂ ∉ sc.ctx.S x ∧ sc.ctx.av v₂ x ≤ 2 :=
            fun x hx => by
              have hnot := (mem_sdiff.mp hx).2
              have hncs : x ≠ cstar := fun h => hnot (mem_insert.mpr (Or.inl h))
              have hnotS : v₂ ∉ sc.ctx.S x := fun h => hnot (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
              refine mem_filter.mpr ⟨mem_univ x, hnotS, ?_⟩
              by_cases hA : v₂ ∈ sc.A x
              · have hxR : x ∈ R := (mem_filter.mp (hA2_eqR ▸ mem_filter.mpr ⟨mem_univ x, hA⟩)).1
                have := h3ex x hxR hA; omega
              · by_cases h0 : sc.ctx.av v₂ x = 0; omega
                have hxle2 : (sc.A x).card ≤ 2 := by
                  have hs : sc.A x ⊆ sc.ctx.P.erase v₂ := fun u hu => mem_erase.mpr ⟨fun h => hA (h ▸ hu), sc.hAsub x hu⟩
                  exact (card_le_card hs).trans (by rw [card_erase_of_mem hP2, hPeq, card_insert_of_notMem (by simp [h01, h02]), card_pair h12])
                have hsw := sc.hswap v₂ hP2 c_hi x (fun h => hA (h ▸ hv2_hi)) (by rw [hfix]; simp [hR_ne_cs c_hi hchiR])
                  (by rw [hfix]; simp [hncs]) hv2_hi (by omega) hA
                have hhi_le2 : sc.ctx.av v₂ c_hi ≤ 2 := by have := h3ex c_hi hchiR hv2_hi; omega
                omega
          have hi2 : (sc.ctx.inS v₂).card = 1 := by have := sc.ctx.inS_card v₂; have := sc.ctx.deg12 v₂; omega
          have h4 : 4 ≤ (univ \ insert cstar (sc.ctx.inS v₂)).card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            have := card_insert_le cstar (sc.ctx.inS v₂); omega
          exact h4.trans (card_le_card hsub))
        omega

end Sched6H2

end E19H2

namespace E19H2

set_option maxHeartbeats 600000 in
/-- Build `Ctx6H2` from the `ROOT.R1.H2` hypotheses and `|Q10| ≤ 1`. -/
lemma build_Ctx6H2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3lo : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (h6 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hQ10 : (univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1) :
    ∃ ctx : Ctx6H2, ctx.L = L := by
  let L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one⟩ :=
    exists_w2min_col_h2 L hb4 hn4 hL3lo hL3hi hno3 (k := 6) (by omega) h6
  exact ⟨{
    L := L
    L3 := L3
    hL3_def := rfl
    hsize := hsize
    hlin := hlin
    hcov := hcov
    hb4 := hb4
    hn4 := hn4
    hW12 := hW12
    hL3_lo := hL3lo
    hL3_hi := hL3hi
    hno3 := hno3
    c3 := c3
    hc3 := hc3
    S := fun c => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    hS_def := fun _ => rfl
    a := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
    b := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
    w := fun c => ((L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1).card
    ha_def := fun _ => rfl
    hb_def := fun _ => rfl
    hw_def := fun _ => rfl
    hw_sort := hw_sort
    hw_eq := hw_eq
    ha_le2 := ha_le2
    hsum_a := hsum_a
    n3 := (L.filter fun b => b.card = 3).card
    hn3_def := rfl
    hsum_b := hsum_b
    hn3_rng := hn3_rng
    hw_ge3 := hw_ge3
    hw_le13 := hw_le13
    hw2_inter := hw2_inter
    hlight_one := hlight_one
    hQ10 := hQ10
  }, rfl⟩

namespace Ctx6H2

variable (ctx : Ctx6H2)

/-- Unified `k = 6` extremal closer wrapping `extremal_close_of_forest_precover`. -/
lemma close_from_precover
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (N0 : Fin 6 → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ ctx.L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjS : ∀ c, ∀ e ∈ N0 c, Disjoint e (ctx.S c))
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (T : Block13) (hTP : T ⊆ ctx.P)
    (keep : Finset Block13) (hkeep_sub : keep ⊆ Finset.univ.biUnion N0)
    (hP_targ : ∀ v ∈ ctx.P, ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 7)
    (hP_strict : ∀ v ∈ ctx.P, v ∉ T → ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hT_forest : ∀ B ⊆ T, B.Nonempty →
      ∃ x ∈ B, (((ctx.L.filter fun e => e.card = 2) \ keep).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    False := by
  have hs_out : ∀ u : Fin 13, u ∉ ctx.P → 3 ≤ 2 * ctx.d4 u + ctx.d3 u := fun u hu => by
    have hd7 : ctx.d2 u ≤ 7 := by by_contra h8; exact hu (mem_filter.mpr ⟨mem_univ u, by omega⟩)
    have := ctx.deg12 u; omega
  exact extremal_close_of_forest_precover ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 hMcore (k := 6) (by omega)
    (fun A => ctx.c3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩)
    (fun A B hne hi => ctx.hc3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩ ⟨B.1, by rw [ctx.hL3_def]; exact B.2⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hi)
    N0 hN0_sub hN0_match
    (fun A e he => by
      have hdisj := hN0_disjS (ctx.c3 ⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩) e he
      refine hdisj.symm.mono_left fun u hu => ?_
      rw [ctx.hS_def]
      exact mem_biUnion.mpr ⟨⟨A.1, by rw [ctx.hL3_def]; exact A.2⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu⟩)
    hN0_pdisj ctx.P T hTP keep hkeep_sub hP_targ hP_strict
    (fun u hu => by by_contra h8; exact hu (mem_filter.mpr ⟨mem_univ u, by dsimp only [d2]; omega⟩))
    (fun u hu w hw _ => by have := hs_out u hu; have := hs_out w hw; dsimp only [d4, d3] at *; omega)
    (fun u hu w₁ _ w₂ _ h1 h2 => by
      have hsu := hs_out u hu
      have hd1 : 10 ≤ ctx.d2 w₁ := by have := ctx.deg12 w₁; dsimp only [d4, d3] at *; omega
      have hd2 : 10 ≤ ctx.d2 w₂ := by have := ctx.deg12 w₂; dsimp only [d4, d3] at *; omega
      exact ctx.Q10_unique hd1 hd2)
    hT_forest

/-- Build a `Φ`-minimal `Sched6H2` (`cA = 2, cAv = 3`) whenever `need v` fits in available non-fixed colors. -/
lemma exists_Sched6H2 (fix_mask : Finset (Fin 6)) (need : Fin 13 → ℕ)
    (hneed_le : ∀ v ∈ ctx.P, need v ≤ (univ.filter fun c : Fin 6 => c ∉ fix_mask ∧ 1 ≤ ctx.av v c).card) :
    ∃ sc : Sched6H2, sc.ctx = ctx ∧ sc.need = need ∧ sc.fix_mask = fix_mask := by
  have hav_le13 : ∀ (v : Fin 13) (c : Fin 6), ctx.av v c ≤ 13 := fun v c => by
    have h1 := ctx.d2_le12 v
    have h2 : ctx.av v c ≤ ctx.d2 v := card_le_card (filter_subset _ _)
    omega
  have hex : ∃ A : Fin 6 → Block13,
      (∀ c, A c ⊆ ctx.P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ ctx.av v c) ∧
      (∀ v ∈ ctx.P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ 13) ∧
      (∀ c ∈ fix_mask, A c = ∅) := by
    let Cv : ∀ v ∈ ctx.P, Finset (Fin 6) := fun v hv => (exists_subset_card_eq (hneed_le v hv)).choose
    have hCv_sub : ∀ v (hv : v ∈ ctx.P), Cv v hv ⊆ univ.filter fun c : Fin 6 => c ∉ fix_mask ∧ 1 ≤ ctx.av v c :=
      fun v hv => (exists_subset_card_eq (hneed_le v hv)).choose_spec.1
    have hCv_card : ∀ v (hv : v ∈ ctx.P), (Cv v hv).card = need v :=
      fun v hv => (exists_subset_card_eq (hneed_le v hv)).choose_spec.2
    let A0 : Fin 6 → Block13 := fun c => ctx.P.filter fun v => if hv : v ∈ ctx.P then c ∈ Cv v hv else False
    refine ⟨A0, fun c => filter_subset _ _, fun c v hv => ?_, fun v hv => ?_, fun c => ?_, fun c hc => ?_⟩
    · have hvP := (mem_filter.mp hv).1; have hcv := (mem_filter.mp hv).2
      rw [dif_pos hvP] at hcv
      exact (mem_filter.mp (hCv_sub v hvP hcv)).2.2
    · have heq : (univ.filter fun c : Fin 6 => v ∈ A0 c) = Cv v hv := by
        ext c; dsimp only [A0]; rw [mem_filter, mem_filter]; simp [hv]
      rw [heq, hCv_card v hv]
    · exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    · rw [eq_empty_iff_forall_notMem]; intro v hv
      have hvP := (mem_filter.mp hv).1; have hcv := (mem_filter.mp hv).2
      rw [dif_pos hvP] at hcv
      exact (mem_filter.mp (hCv_sub v hvP hcv)).2.1 hc
  obtain ⟨A, hAsub, hAval, hAdeg, _, hAfix, hswap⟩ :=
    exists_Phi_min_schedule_gen (k := 6) (by omega) ctx.P ctx.av need (fun _ => 13) hav_le13 2 3 fix_mask (fun _ => ∅) hex
  refine ⟨{
    ctx := ctx
    need := need
    fix_mask := fix_mask
    A := A
    hAsub := hAsub
    hAval := hAval
    hAdeg := hAdeg
    hAfix := hAfix
    hswap := fun v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 => by
      have hle12 : (A c₂).card + 1 ≤ 13 := by
        have hsub : A c₂ ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hv2 (h ▸ hu), mem_univ u⟩
        have := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
        omega
      exact hswap v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hle12
  }, rfl, rfl, rfl⟩

/-- Helper: either `close_d2_12_special` closes the goal, or `d2 v - 7 ≤ |{c | 1 ≤ av v c}|` for all `v ∈ P`. -/
lemma can_use_or_close
    (hMcore : ∃ M ⊆ ctx.L, (∀ a ∈ ctx.L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(ctx.L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∀ v ∈ ctx.P, ctx.d2 v - 7 ≤ (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).card := by
  intro v hvP
  by_cases hle10 : ctx.d2 v ≤ 10
  · exact (ctx.can_use_d2_le10 hvP hle10).1
  · have hd12 : ctx.d2 v = 12 := by have := ctx.d2_le12 v; have := ctx.d2_ne11 v; omega
    by_cases h5 : 5 ≤ (univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c).card
    · omega
    · have hnotS : ∀ c : Fin 6, v ∉ ctx.S c := fun c hS => by
        have hpos : 1 ≤ (ctx.inS v).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hS⟩⟩
        have := ctx.inS_card v; have := ctx.deg12 v; omega
      let U := univ.filter fun c : Fin 6 => 1 ≤ ctx.av v c
      let Z := univ.filter fun c : Fin 6 => v ∉ ctx.S c ∧ ctx.av v c = 0
      have hu : U ∪ Z = univ := by
        ext c; simp only [U, Z, mem_union, mem_filter, mem_univ, true_and]
        by_cases ha : 1 ≤ ctx.av v c; exact ⟨fun _ => trivial, fun _ => Or.inl ha⟩
        exact ⟨fun _ => trivial, fun _ => Or.inr ⟨hnotS c, by omega⟩⟩
      have hdj : Disjoint U Z := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.2; omega
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint hdj, card_univ, Fintype.card_fin] at hc
      have hZ2 : 2 ≤ Z.card := by change ¬ 5 ≤ U.card at h5; omega
      exact False.elim (ctx.close_d2_12_special hMcore hd12 hZ2)

end Ctx6H2
end E19H2

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro L L3 P6 hsize hlin hcov hMcore hL3lo hL3hi _hLlo _hLhi hW12 hb4 hn4 hno3 h6 hQ10 hP3 hsh0
  obtain ⟨ctx, hctxL⟩ := E19H2.build_Ctx6H2 L hsize hlin hcov hL3lo hL3hi hW12 hb4 hn4 hno3 h6 hQ10
  subst hctxL
  exfalso
  have hcan := ctx.can_use_or_close hMcore
  have hP3' : ctx.P.card = 3 := hP3
  have hPne : ctx.P.Nonempty := card_pos.mp (by omega)
  obtain ⟨v₀, hv0P, hv0max⟩ := exists_max_image ctx.P ctx.d2 hPne
  have hrem2 : (ctx.P.erase v₀).card = 2 := by rw [card_erase_of_mem hv0P, hP3]
  obtain ⟨u₁, u₂, hu12, hrem_eq⟩ := card_eq_two.mp hrem2
  have hu1m : u₁ ∈ ctx.P.erase v₀ := hrem_eq ▸ mem_insert_self _ _
  have hu2m : u₂ ∈ ctx.P.erase v₀ := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  suffices hsorted : ∀ (v₁ v₂ : Fin 13), v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      ctx.P = {v₀, v₁, v₂} → ctx.d2 v₁ ≤ ctx.d2 v₀ → ctx.d2 v₂ ≤ ctx.d2 v₁ → False by
    by_cases hle : ctx.d2 u₂ ≤ ctx.d2 u₁
    · exact hsorted u₁ u₂ (mem_erase.mp hu1m).1.symm (mem_erase.mp hu2m).1.symm hu12
        (by rw [← insert_erase hv0P, hrem_eq]) (hv0max u₁ (mem_erase.mp hu1m).2) hle
    · exact hsorted u₂ u₁ (mem_erase.mp hu2m).1.symm (mem_erase.mp hu1m).1.symm hu12.symm
        (by rw [← insert_erase hv0P, hrem_eq, pair_comm]) (hv0max u₂ (mem_erase.mp hu2m).2) (by omega)
  intro v₁ v₂ h01 h02 h12 hPeq hd01 hd12
  have hv1P : v₁ ∈ ctx.P := hPeq ▸ by simp
  have hv2P : v₂ ∈ ctx.P := hPeq ▸ by simp
  have hpair := E19H2.pair_eq_S_out ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.P
  dsimp only at hpair; rw [hP3, ← ctx.hn3_def] at hpair
  have hsumP : ∑ v ∈ ctx.P, (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ctx.d2 v₀ + ctx.d2 v₁ + ctx.d2 v₂ := by
    rw [hPeq, sum_insert (by simp [h01, h02]), sum_pair h12]; dsimp only [E19H2.Ctx6H2.d2]; omega
  rw [hsumP] at hpair
  have hsum_d2 : 2 * (ctx.d2 v₀ + ctx.d2 v₁ + ctx.d2 v₂) ≤ 102 - 6 * ctx.n3 := by have := ctx.hn3_rng; omega
  obtain ⟨cstar, hn0, hn1, hcstar_maxw, hcan0, hcan1, hcan2⟩ :=
    ctx.exists_cstar_3B hv0P hv1P hv2P h01 h02 h12 hd01 hd12 hcan hsh0
  let need_free : Fin 13 → ℕ := fun v =>
    if v ∈ ctx.P then (if v = v₀ then ctx.d2 v₀ - 8 else if v = v₁ then ctx.d2 v₁ - 8 else ctx.d2 v₂ - 7) else 0
  obtain ⟨sc, hsc_ctx, hsc_need, hsc_fix⟩ := ctx.exists_Sched6H2 {cstar} need_free (fun v hv => by
    simp only [need_free, if_pos hv, mem_singleton]
    have hv3 : v ∈ ({v₀, v₁, v₂} : E19H2.Block13) := hPeq ▸ hv; simp only [mem_insert, mem_singleton] at hv3
    rcases hv3 with rfl | rfl | rfl
    · rw [if_pos rfl]; exact hcan0
    · rw [if_neg h01.symm, if_pos rfl]; exact hcan1
    · rw [if_neg h02.symm, if_neg h12.symm]; exact hcan2)
  subst hsc_ctx
  have hno_core := sc.R_empty_P3B_eff hsc_fix hPeq h01 h02 h12 hd01 hd12 hsum_d2
    (fun v hv => by rw [hsc_need]; dsimp only [need_free]; rw [if_pos hv]) hn0 hn1 hcstar_maxw hsh0
  have hAcs : sc.A cstar = ∅ := sc.hAfix cstar (by rw [hsc_fix]; exact mem_singleton_self cstar)
  obtain ⟨N0, hsub, hmatch, hdisjS, hpdisj, he0_in, hcov'⟩ := E19H2.build_precover_fixed_edge sc.ctx.L sc.ctx.S cstar
    v₀ v₁ h01 (hsh0 v₀ hv0P v₁ hv1P h01) hn0 hn1 sc.A hAcs need_free
    (fun v => by
      by_cases hv : v ∈ sc.ctx.P
      · rw [sc.hAdeg v hv, hsc_need]
      · dsimp only [need_free]; rw [if_neg hv]; exact Nat.zero_le _)
    hno_core
  exact sc.ctx.close_from_precover hMcore N0 hsub hmatch hdisjS hpdisj sc.ctx.P Subset.rfl {{v₀, v₁}}
    (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨cstar, mem_univ cstar, he0_in⟩))
    (fun v hv => by
      have hsp := card_sdiff_add_card_inter (sc.ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hcv := hcov' v
      have hv3 : v ∈ ({v₀, v₁, v₂} : E19H2.Block13) := hPeq ▸ hv; simp only [mem_insert, mem_singleton] at hv3
      rcases hv3 with rfl | rfl | rfl
      · have hin : v ∈ ({v, v₁} : E19H2.Block13) := by simp
        dsimp only [need_free] at hcv; rw [if_pos hv, if_pos rfl, if_pos hin] at hcv
        have := sc.ctx.d2_ge8_of_mem_P hv; dsimp only [E19H2.Ctx6H2.d2] at *; omega
      · have hin : v ∈ ({v₀, v} : E19H2.Block13) := by simp
        dsimp only [need_free] at hcv; rw [if_pos hv, if_neg h01.symm, if_pos rfl, if_pos hin] at hcv
        have := sc.ctx.d2_ge8_of_mem_P hv; dsimp only [E19H2.Ctx6H2.d2] at *; omega
      · dsimp only [need_free] at hcv; rw [if_pos hv, if_neg h02.symm, if_neg h12.symm] at hcv
        have := sc.ctx.d2_ge8_of_mem_P hv; dsimp only [E19H2.Ctx6H2.d2] at *; omega)
    (fun v hv hnot => absurd hv hnot)
    (E19H2.forest_of_card_le3_missing sc.ctx.L {{v₀, v₁}} sc.ctx.P (by omega) v₀ v₁ h01 hv0P hv1P (by simp))

end
