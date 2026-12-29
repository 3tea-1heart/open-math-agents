import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1` (`n = 13`, `n_4 = 5`, `|L_3| = 11`, `|Light| = 1`, `¬ DC1`)

Proves `H1` under the 3-way `|Light|` reduction of `N45.H1.R1.H2.R1.H1.R1.H2.R1.H2`.
From `∃ c0, ∑ w_c^2 ≤ 259` we pick a `∑ w_c^2`-minimal sorted proper 6-coloring `c3` and deduce
`|Light| = 1` (hence `w c ≤ 8` and `cap c ≥ 4` for all `c`) and `¬ DC1` (from `¬ ∃ c3, ∑ w_c^2 ≤ 252` when `|P| = 4`).
We construct a `Phi`-minimal schedule with `(cA, cAv) = (20, 21)`, peel to a stuck core `R`, close `|PR R| ∈ {1, 2}`
via Hall base matchings, rule out `|PR R| ≥ 3` via `pr3_contra_L1`, and finish with `extremal_close_of_precover`.
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19N45K6Mid

private abbrev Block13 := Finset (Fin 13)

private lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · rw [card_erase_of_mem h]; have := card_pos.mpr ⟨a, h⟩; omega
  · rw [erase_eq_of_notMem h]; omega

private lemma mem_L3_filter {L L3 : Finset Block13} (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (A : ↑L3) : A.1 ∈ L ∧ 3 ≤ A.1.card := by
  have h : A.1 ∈ L.filter fun b => 3 ≤ b.card := hL3_def ▸ A.2
  exact mem_filter.mp h


private lemma staircase_matching (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2) :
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
private lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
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

private lemma exists_staircase_enum (At : Block13) (score : Fin 13 → ℕ)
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

private lemma exists_peel_order_to_core {k : ℕ} (CanLast : Finset (Fin k) → Fin k → Prop) :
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

private lemma build_precover_from_base (L : Finset Block13)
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

private lemma edge_of_N2 (L : Finset Block13)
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

private lemma card_N2_sdiff_eq_avail (L : Finset Block13)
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

private lemma card_N2_eq_d2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  have h := card_N2_sdiff_eq_avail L hlin v ∅ (notMem_empty v)
  simp only [sdiff_empty, disjoint_empty_right, filter_true] at h
  exact h

private lemma base_match_one_vertex (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (S : Fin k → Block13)
    (R : Finset (Fin k)) (A_all : Fin k → Block13) (v₀ : Fin 13)
    (hsub : ∀ c ∈ R, A_all c ⊆ {v₀})
    (hnotS : ∀ c ∈ R, v₀ ∈ A_all c → v₀ ∉ S c)
    (hav1 : ∀ c ∈ R, v₀ ∈ A_all c →
      1 ≤ ((L.filter fun e => e.card = 2 ∧ v₀ ∈ e).filter fun e => Disjoint e (S c)).card)
    (hpair : ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v₀ ∈ A_all c₁ → v₀ ∈ A_all c₂ →
      (R.filter fun c => v₀ ∈ A_all c).card ≤
        ((((L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ S c₁) ∪
         (((L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ S c₂)).card) :
    ∃ N_base : Fin k → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ A_all c, ∃ e ∈ N_base c, v ∈ e) := by
  let N2v := (L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀
  let R1 := R.filter fun c => v₀ ∈ A_all c
  let X : ↑R1 → Finset (Fin 13) := fun c => N2v \ S c.1
  have hhall : ∀ T : Finset ↑R1, T.card ≤ (T.biUnion X).card := by
    intro T
    by_cases h0 : T.card = 0
    · omega
    · by_cases h1 : T.card = 1
      · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
        rw [singleton_biUnion, card_singleton]
        have hcR := (mem_filter.mp c.2).1
        have hvc := (mem_filter.mp c.2).2
        change 1 ≤ (N2v \ S c.1).card
        rw [card_N2_sdiff_eq_avail L hlin v₀ (S c.1) (hnotS c.1 hcR hvc)]
        exact hav1 c.1 hcR hvc
      · have hge2 : 2 ≤ T.card := by omega
        obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
        obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
        have hc1T : c₁ ∈ T := hs2sub (hs2eq ▸ mem_insert_self _ _)
        have hc2T : c₂ ∈ T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hTle : T.card ≤ R1.card := by
          calc T.card ≤ (univ : Finset ↑R1).card := card_le_card (subset_univ T)
            _ = R1.card := by simp
        have hsubU : X c₁ ∪ X c₂ ⊆ T.biUnion X :=
          union_subset (subset_biUnion_of_mem X hc1T) (subset_biUnion_of_mem X hc2T)
        exact hTle.trans ((hpair c₁.1 (mem_filter.mp c₁.2).1 c₂.1 (mem_filter.mp c₂.2).1
          (fun h => hne (Subtype.ext h)) (mem_filter.mp c₁.2).2 (mem_filter.mp c₂.2).2).trans (card_le_card hsubU))
  obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective X).mp hhall
  let N_base : Fin k → Finset Block13 := fun c =>
    if h : c ∈ R1 then {({v₀, f ⟨c, h⟩} : Block13)} else ∅
  refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
    · rw [mem_singleton.mp he]
      obtain ⟨hL, h2, _⟩ := edge_of_N2 L hlin (mem_sdiff.mp (hfmem ⟨c, hc⟩)).1
      exact mem_filter.mpr ⟨hL, h2⟩
    · exact absurd he (notMem_empty e)
  · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with hc
    · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
    · exact absurd h1 (notMem_empty e₁)
  · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
    · rw [mem_singleton.mp he]
      have hfs := mem_sdiff.mp (hfmem ⟨c, hc⟩)
      have hvnot := hnotS c (mem_filter.mp hc).1 (mem_filter.mp hc).2
      exact disjoint_left.mpr fun x hx hxS => by
        rcases mem_insert.mp hx with rfl | hx'
        · exact hvnot hxS
        · exact hfs.2 (mem_singleton.mp hx' ▸ hxS)
    · exact absurd he (notMem_empty e)
  · intro c₁ c₂ hne; dsimp only [N_base]; split_ifs with h1 h2 h3
    · rw [disjoint_singleton]
      intro heq
      have hne1 := (edge_of_N2 L hlin (mem_sdiff.mp (hfmem ⟨c₁, h1⟩)).1).2.2
      have hmem1 : f ⟨c₁, h1⟩ ∈ ({v₀, f ⟨c₂, h2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hmem1 with h | h
      · exact hne1 h
      · exact hne (congrArg Subtype.val (hfinj (mem_singleton.mp h)))
    · exact disjoint_empty_right _
    · exact disjoint_empty_left _
    · exact disjoint_empty_left _
  · intro c hc; dsimp only [N_base]; rw [dif_neg (fun h => hc (mem_filter.mp h).1)]
  · intro c hcR v hvA
    have hv0 : v = v₀ := mem_singleton.mp (hsub c hcR hvA)
    subst hv0
    have hc1 : c ∈ R1 := mem_filter.mpr ⟨hcR, hvA⟩
    refine ⟨{v, f ⟨c, hc1⟩}, ?_, mem_insert_self _ _⟩
    simp [N_base, hc1]

private lemma base_match_two_vertices (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (S : Fin k → Block13)
    (R : Finset (Fin k)) (A_all : Fin k → Block13) (v₁ v₂ : Fin 13) (hv12 : v₁ ≠ v₂)
    (hsub : ∀ c ∈ R, A_all c ⊆ {v₁, v₂})
    (hnotS : ∀ c ∈ R, ∀ v ∈ A_all c, v ∉ S c)
    (hcond :
      (∃ c₀, R = {c₀} ∧ (S c₀).card = 11 ∧
        ∀ v ∈ A_all c₀, 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₀)).card) ∨
      (2 ≤ R.card ∧
        (∀ c ∈ R, ∀ v ∈ A_all c,
          2 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card) ∧
        (∀ v ∈ ({v₁, v₂} : Block13), ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v ∈ A_all c₁ → v ∈ A_all c₂ →
          (R.filter fun c => v ∈ A_all c).card + 2 ≤
            ((((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ S c₁) ∪
             (((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ S c₂)).card))) :
    ∃ N_base : Fin k → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ A_all c, ∃ e ∈ N_base c, v ∈ e) := by
  let N2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  rcases hcond with ⟨c₀, rfl, hw11, hav1⟩ | ⟨hR2, hav2, hpair⟩
  ·
    by_cases hemp : A_all c₀ = ∅
    · refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
        fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl, ?_⟩
      intro c hc v hv; rw [mem_singleton.mp hc, hemp] at hv; exact absurd hv (notMem_empty v)
    · obtain ⟨v, hvA⟩ := nonempty_iff_ne_empty.mpr hemp
      obtain ⟨e₀, he₀⟩ := card_pos.mp (hav1 v hvA)
      obtain ⟨he₀Lv, he₀disj⟩ := mem_filter.mp he₀
      obtain ⟨he₀L, he₀2, hve₀⟩ := mem_filter.mp he₀Lv
      have he₀sub : e₀ ⊆ univ \ S c₀ := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, fun hxS => disjoint_left.mp he₀disj hx hxS⟩
      have hcomp2 : (univ \ S c₀).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
      have he₀eq : e₀ = univ \ S c₀ := eq_of_subset_of_card_le he₀sub (by omega)
      let N_base : Fin k → Finset Block13 := fun c => if c = c₀ then {e₀} else ∅
      refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
        · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨he₀L, he₀2⟩
        · exact absurd he (notMem_empty e)
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with hc
        · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
        · exact absurd h1 (notMem_empty e₁)
      · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
        · subst hc; rw [mem_singleton.mp he]; exact he₀disj
        · exact absurd he (notMem_empty e)
      · intro c₁ c₂ hne; dsimp only [N_base]; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
      · intro c hc; dsimp only [N_base]; rw [if_neg (fun h => hc (mem_singleton.mpr h))]
      · intro c hc u hu
        have hceq : c = c₀ := mem_singleton.mp hc; subst hceq
        refine ⟨e₀, by simp [N_base], ?_⟩
        rw [he₀eq]; exact mem_sdiff.mpr ⟨mem_univ u, hnotS c (mem_singleton_self c) u hu⟩
  ·
    let R1 := R.filter fun c => v₁ ∈ A_all c
    let R2 := R.filter fun c => v₂ ∈ A_all c
    have hav_N2 : ∀ c ∈ R, ∀ v ∈ A_all c, 2 ≤ (N2 v \ S c).card := fun c hc v hv => by
      rw [card_N2_sdiff_eq_avail L hlin v (S c) (hnotS c hc v hv)]; exact hav2 c hc v hv
    by_cases hedge : ({v₁, v₂} : Block13) ∈ L
    ·
      have hedge2 : ({v₁, v₂} : Block13).card = 2 := card_pair hv12
      have hv1_N2_v2 : v₁ ∈ N2 v₂ := mem_biUnion.mpr ⟨{v₁, v₂},
        mem_filter.mpr ⟨hedge, hedge2, mem_insert_of_mem (mem_singleton_self v₂)⟩,
        mem_erase.mpr ⟨hv12, mem_insert_self v₁ {v₂}⟩⟩
      by_cases hsh : (R1 ∩ R2).Nonempty
      ·
        obtain ⟨c₀, hc₀sh, hc₀min⟩ := exists_min_image (R1 ∩ R2) (fun c => (N2 v₂ \ S c).card) hsh
        have hc₀R1 : c₀ ∈ R1 := (mem_inter.mp hc₀sh).1
        have hc₀R2 : c₀ ∈ R2 := (mem_inter.mp hc₀sh).2
        have hc₀R : c₀ ∈ R := (mem_filter.mp hc₀R1).1
        have hv1c₀ : v₁ ∈ A_all c₀ := (mem_filter.mp hc₀R1).2
        have hv2c₀ : v₂ ∈ A_all c₀ := (mem_filter.mp hc₀R2).2
        let R1' := R1.erase c₀
        let R2' := R2.erase c₀
        have hsh_ge3 : ∀ c ∈ R1', c ∈ R2' → 3 ≤ (N2 v₂ \ S c).card := by
          intro c hc1' hc2'
          have hne : c ≠ c₀ := (mem_erase.mp hc1').1
          have hcR1 : c ∈ R1 := (mem_erase.mp hc1').2
          have hcR2 : c ∈ R2 := (mem_erase.mp hc2').2
          have hcR : c ∈ R := (mem_filter.mp hcR1).1
          have hv1c : v₁ ∈ A_all c := (mem_filter.mp hcR1).2
          have hv2c : v₂ ∈ A_all c := (mem_filter.mp hcR2).2
          have hv1_inter : v₁ ∈ (N2 v₂ \ S c₀) ∩ (N2 v₂ \ S c) :=
            mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv1_N2_v2, hnotS c₀ hc₀R v₁ hv1c₀⟩,
              mem_sdiff.mpr ⟨hv1_N2_v2, hnotS c hcR v₁ hv1c⟩⟩
          have hinter_pos : 1 ≤ ((N2 v₂ \ S c₀) ∩ (N2 v₂ \ S c)).card := card_pos.mpr ⟨v₁, hv1_inter⟩
          have hsum := card_union_add_card_inter (N2 v₂ \ S c₀) (N2 v₂ \ S c)
          have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₀ hc₀R c hcR hne.symm hv2c₀ hv2c
          have hR2_ge2 : 2 ≤ R2.card := by
            have hsub2 : ({c₀, c} : Finset (Fin k)) ⊆ R2 := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'; exact hc₀R2; rw [mem_singleton.mp hx']; exact hcR2
            have := card_le_card hsub2; rw [card_pair hne.symm] at this; exact this
          have hmin : (N2 v₂ \ S c₀).card ≤ (N2 v₂ \ S c).card := hc₀min c (mem_inter.mpr ⟨hcR1, hcR2⟩)
          change R2.card + 2 ≤ ((N2 v₂ \ S c₀) ∪ (N2 v₂ \ S c)).card at hu_ge
          omega
        let X1 : ↑R1' → Finset (Fin 13) := fun c => (N2 v₁ \ S c.1).erase v₂
        have hhall1 : ∀ T : Finset ↑R1', T.card ≤ (T.biUnion X1).card := by
          intro T
          by_cases h0 : T.card = 0; · omega
          by_cases h1 : T.card = 1
          · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
            rw [singleton_biUnion, card_singleton]
            have hcR1 := (mem_erase.mp c.2).2
            have h2 := hav_N2 c.1 (mem_filter.mp hcR1).1 v₁ (mem_filter.mp hcR1).2
            have hpred := card_le_card_erase_add_one (N2 v₁ \ S c.1) (v₂)
            change 1 ≤ ((N2 v₁ \ S c.1).erase v₂).card; omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R1'.card :=
              (card_le_card (subset_univ T)).trans (by simp)
            have hR1'card : R1'.card + 1 = R1.card := by
              have h1 := card_erase_of_mem hc₀R1; have h2 := card_pos.mpr ⟨c₀, hc₀R1⟩; change (R1.erase c₀).card + 1 = R1.card; omega
            have hc1R1 := (mem_erase.mp c₁.2).2; have hc2R1 := (mem_erase.mp c₂.2).2
            have hu_ge := hpair v₁ (mem_insert_self v₁ {v₂}) c₁.1 (mem_filter.mp hc1R1).1
              c₂.1 (mem_filter.mp hc2R1).1 (fun h => hne (Subtype.ext h))
              (mem_filter.mp hc1R1).2 (mem_filter.mp hc2R1).2
            have hsubU : ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).erase v₂ ⊆ T.biUnion X1 := by
              intro u hu
              obtain ⟨huv2, huU⟩ := mem_erase.mp hu
              rcases mem_union.mp huU with h | h
              · exact mem_biUnion.mpr ⟨c₁, hc1T, mem_erase.mpr ⟨huv2, h⟩⟩
              · exact mem_biUnion.mpr ⟨c₂, hc2T, mem_erase.mpr ⟨huv2, h⟩⟩
            have hcard_er := card_le_card_erase_add_one ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)) (v₂)
            have hle := card_le_card hsubU
            change R1.card + 2 ≤ ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card at hu_ge; omega
        obtain ⟨f1, hf1inj, hf1mem⟩ := (all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
        let Y2 : ↑R2' → Finset (Fin 13) := fun c =>
          if h : c.1 ∈ R1' then ((N2 v₂ \ S c.1).erase v₁).erase (f1 ⟨c.1, h⟩)
          else (N2 v₂ \ S c.1).erase v₁
        have hhall2 : ∀ T : Finset ↑R2', T.card ≤ (T.biUnion Y2).card := by
          intro T
          by_cases h0 : T.card = 0; · omega
          by_cases h1 : T.card = 1
          · obtain ⟨c, rfl⟩ := card_eq_one.mp h1
            rw [singleton_biUnion, card_singleton]
            dsimp only [Y2]; split_ifs with hc1'
            · have h3 := hsh_ge3 c.1 hc1' c.2
              have h1e := card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁)
              have h2e := card_le_card_erase_add_one ((N2 v₂ \ S c.1).erase v₁) (f1 ⟨c.1, hc1'⟩)
              omega
            · have hcR2 := (mem_erase.mp c.2).2
              have h2 := hav_N2 c.1 (mem_filter.mp hcR2).1 v₂ (mem_filter.mp hcR2).2
              have h1e := card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁)
              omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R2'.card :=
              (card_le_card (subset_univ T)).trans (by simp)
            have hR2'card : R2'.card + 1 = R2.card := by
              have h1 := card_erase_of_mem hc₀R2; have h2 := card_pos.mpr ⟨c₀, hc₀R2⟩; change (R2.erase c₀).card + 1 = R2.card; omega
            have hc1R2 := (mem_erase.mp c₁.2).2; have hc2R2 := (mem_erase.mp c₂.2).2
            have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₁.1 (mem_filter.mp hc1R2).1
              c₂.1 (mem_filter.mp hc2R2).1 (fun h => hne (Subtype.ext h))
              (mem_filter.mp hc1R2).2 (mem_filter.mp hc2R2).2
            let bad : Block13 := {v₁} ∪
              (if h : c₁.1 ∈ R1' then {f1 ⟨c₁.1, h⟩} else ∅) ∪
              (if h : c₂.1 ∈ R1' then {f1 ⟨c₂.1, h⟩} else ∅)
            have hbad_le : bad.card ≤ 3 := by
              have h1b : ({v₁} : Block13).card = 1 := card_singleton v₁
              have h2b : (if h : c₁.1 ∈ R1' then ({f1 ⟨c₁.1, h⟩} : Block13) else ∅).card ≤ 1 := by split_ifs <;> simp
              have h3b : (if h : c₂.1 ∈ R1' then ({f1 ⟨c₂.1, h⟩} : Block13) else ∅).card ≤ 1 := by split_ifs <;> simp
              have hcu1 := card_union_le ({v₁} ∪ (if h : c₁.1 ∈ R1' then ({f1 ⟨c₁.1, h⟩} : Block13) else ∅)) (if h : c₂.1 ∈ R1' then ({f1 ⟨c₂.1, h⟩} : Block13) else ∅)
              have hcu2 := card_union_le ({v₁} : Block13) (if h : c₁.1 ∈ R1' then ({f1 ⟨c₁.1, h⟩} : Block13) else ∅)
              dsimp only [bad]; omega
            have hsubU : ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) \ bad ⊆ T.biUnion Y2 := by
              intro u hu
              obtain ⟨huU, hunot⟩ := mem_sdiff.mp hu
              have huv1 : u ≠ v₁ := fun h => hunot (mem_union_left _ (mem_union_left _ (by simp [h])))
              rcases mem_union.mp huU with h | h
              · refine mem_biUnion.mpr ⟨c₁, hc1T, ?_⟩
                dsimp only [Y2]; split_ifs with hc1'
                · refine mem_erase.mpr ⟨fun hf => hunot ?_, mem_erase.mpr ⟨huv1, h⟩⟩
                  exact mem_union_left _ (mem_union_right _ (by simp [hc1', hf]))
                · exact mem_erase.mpr ⟨huv1, h⟩
              · refine mem_biUnion.mpr ⟨c₂, hc2T, ?_⟩
                dsimp only [Y2]; split_ifs with hc2'
                · refine mem_erase.mpr ⟨fun hf => hunot ?_, mem_erase.mpr ⟨huv1, h⟩⟩
                  exact mem_union_right _ (by simp [hc2', hf])
                · exact mem_erase.mpr ⟨huv1, h⟩
            have hsdiff := card_sdiff_add_card_inter ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) bad
            have hinter := card_le_card (inter_subset_right (s₁ := (N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) (s₂ := bad))
            have hle := card_le_card hsubU
            change R2.card + 2 ≤ ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).card at hu_ge; omega
        obtain ⟨f2, hf2inj, hf2mem⟩ := (all_card_le_biUnion_card_iff_exists_injective Y2).mp hhall2
        let E1 : Fin k → Finset Block13 := fun c => if h : c ∈ R1' then {({v₁, f1 ⟨c, h⟩} : Block13)} else ∅
        let E2 : Fin k → Finset Block13 := fun c => if h : c ∈ R2' then {({v₂, f2 ⟨c, h⟩} : Block13)} else ∅
        let N_base : Fin k → Finset Block13 := fun c => if c = c₀ then {({v₁, v₂} : Block13)} else E1 c ∪ E2 c
        have hf1_props : ∀ (c : ↑R1'), f1 c ≠ v₂ ∧ f1 c ≠ v₁ ∧ ({v₁, f1 c} : Block13) ∈ L ∧
            ({v₁, f1 c} : Block13).card = 2 ∧ Disjoint ({v₁, f1 c} : Block13) (S c.1) := by
          intro c
          have hmem := hf1mem c
          have hne2 : f1 c ≠ v₂ := (mem_erase.mp hmem).1
          have hsd := mem_sdiff.mp (mem_erase.mp hmem).2
          obtain ⟨hL, h2, hne1⟩ := edge_of_N2 L hlin hsd.1
          have hcR1 := (mem_erase.mp c.2).2
          have hv1not := hnotS c.1 (mem_filter.mp hcR1).1 v₁ (mem_filter.mp hcR1).2
          refine ⟨hne2, hne1, hL, h2, disjoint_left.mpr fun x hx hxS => ?_⟩
          rcases mem_insert.mp hx with rfl | hx'; exact hv1not hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
        have hf2_props : ∀ (c : ↑R2'), f2 c ≠ v₁ ∧ f2 c ≠ v₂ ∧ ({v₂, f2 c} : Block13) ∈ L ∧
            ({v₂, f2 c} : Block13).card = 2 ∧ Disjoint ({v₂, f2 c} : Block13) (S c.1) ∧
            ∀ (h : c.1 ∈ R1'), f2 c ≠ f1 ⟨c.1, h⟩ := by
          intro c
          have hmem := hf2mem c
          dsimp only [Y2] at hmem
          have hne1 : f2 c ≠ v₁ ∧ f2 c ∈ N2 v₂ \ S c.1 ∧ ∀ (h : c.1 ∈ R1'), f2 c ≠ f1 ⟨c.1, h⟩ := by
            split_ifs at hmem with hc1'
            · exact ⟨(mem_erase.mp (mem_erase.mp hmem).2).1, (mem_erase.mp (mem_erase.mp hmem).2).2,
                fun h => (mem_erase.mp hmem).1⟩
            · exact ⟨(mem_erase.mp hmem).1, (mem_erase.mp hmem).2, fun h => absurd h hc1'⟩
          have hsd := mem_sdiff.mp hne1.2.1
          obtain ⟨hL, h2, hne2⟩ := edge_of_N2 L hlin hsd.1
          have hcR2 := (mem_erase.mp c.2).2
          have hv2not := hnotS c.1 (mem_filter.mp hcR2).1 v₂ (mem_filter.mp hcR2).2
          refine ⟨hne1.1, hne2, hL, h2, disjoint_left.mpr fun x hx hxS => ?_, hne1.2.2⟩
          rcases mem_insert.mp hx with rfl | hx'; exact hv2not hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
        have hE1_v2 : ∀ c e, e ∈ E1 c → v₂ ∉ e := fun c e he => by
          dsimp only [E1] at he; split_ifs at he with hc
          · rw [mem_singleton.mp he]; intro hm
            rcases mem_insert.mp hm with h | h
            · exact hv12 h.symm
            · exact (hf1_props ⟨c, hc⟩).1 (mem_singleton.mp h).symm
          · exact absurd he (notMem_empty e)
        have hE2_v1 : ∀ c e, e ∈ E2 c → v₁ ∉ e := fun c e he => by
          dsimp only [E2] at he; split_ifs at he with hc
          · rw [mem_singleton.mp he]; intro hm
            rcases mem_insert.mp hm with h | h
            · exact hv12 h
            · exact (hf2_props ⟨c, hc⟩).1 (mem_singleton.mp h).symm
          · exact absurd he (notMem_empty e)
        refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
          · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨hedge, hedge2⟩
          · rcases mem_union.mp he with h1 | h2
            · dsimp only [E1] at h1; split_ifs at h1 with hc1
              · rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨(hf1_props ⟨c, hc1⟩).2.2.1, (hf1_props ⟨c, hc1⟩).2.2.2.1⟩
              · exact absurd h1 (notMem_empty e)
            · dsimp only [E2] at h2; split_ifs at h2 with hc2
              · rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨(hf2_props ⟨c, hc2⟩).2.2.1, (hf2_props ⟨c, hc2⟩).2.2.2.1⟩
              · exact absurd h2 (notMem_empty e)
        · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with hc
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
          · have hpair_disj : ∀ (hc1 : c ∈ R1') (hc2 : c ∈ R2'),
                Disjoint ({v₁, f1 ⟨c, hc1⟩} : Block13) ({v₂, f2 ⟨c, hc2⟩} : Block13) := fun hc1 hc2 =>
              disjoint_left.mpr fun x hx1 hx2 => by
                rcases mem_insert.mp hx1 with rfl | hx1'
                · rcases mem_insert.mp hx2 with h | hx2'
                  · exact hv12 h
                  · exact (hf2_props ⟨c, hc2⟩).1 (mem_singleton.mp hx2').symm
                · rw [mem_singleton.mp hx1'] at hx2
                  rcases mem_insert.mp hx2 with h | hx2'
                  · exact (hf1_props ⟨c, hc1⟩).1 h
                  · exact (hf2_props ⟨c, hc2⟩).2.2.2.2.2 hc1 (mem_singleton.mp hx2').symm
            rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
            · dsimp only [E1] at h1a h2a; split_ifs at h1a h2a with hc1
              · exact absurd ((mem_singleton.mp h1a).trans (mem_singleton.mp h2a).symm) hne
              · exact absurd h1a (notMem_empty _)
            · dsimp only [E1] at h1a; dsimp only [E2] at h2b
              split_ifs at h1a with hc1; swap; exact absurd h1a (notMem_empty _)
              split_ifs at h2b with hc2; swap; exact absurd h2b (notMem_empty _)
              rw [mem_singleton.mp h1a, mem_singleton.mp h2b]; exact hpair_disj hc1 hc2
            · dsimp only [E2] at h1b; dsimp only [E1] at h2a
              split_ifs at h1b with hc2; swap; exact absurd h1b (notMem_empty _)
              split_ifs at h2a with hc1; swap; exact absurd h2a (notMem_empty _)
              rw [mem_singleton.mp h1b, mem_singleton.mp h2a]; exact (hpair_disj hc1 hc2).symm
            · dsimp only [E2] at h1b h2b; split_ifs at h1b h2b with hc2
              · exact absurd ((mem_singleton.mp h1b).trans (mem_singleton.mp h2b).symm) hne
              · exact absurd h1b (notMem_empty _)
        · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
          · subst hc; rw [mem_singleton.mp he]
            exact disjoint_left.mpr fun x hx hxS => by
              rcases mem_insert.mp hx with hx1 | hx'
              · exact hnotS c hc₀R v₁ hv1c₀ (hx1 ▸ hxS)
              · exact hnotS c hc₀R v₂ hv2c₀ (mem_singleton.mp hx' ▸ hxS)
          · rcases mem_union.mp he with h1 | h2
            · dsimp only [E1] at h1; split_ifs at h1 with hc1
              · rw [mem_singleton.mp h1]; exact (hf1_props ⟨c, hc1⟩).2.2.2.2
              · exact absurd h1 (notMem_empty e)
            · dsimp only [E2] at h2; split_ifs at h2 with hc2
              · rw [mem_singleton.mp h2]; exact (hf2_props ⟨c, hc2⟩).2.2.2.2.1
              · exact absurd h2 (notMem_empty e)
        · intro c₁ c₂ hne
          refine disjoint_left.mpr fun e h1 h2 => ?_
          dsimp only [N_base] at h1 h2
          split_ifs at h1 with hc1 <;> split_ifs at h2 with hc2
          · exact hne (hc1.trans hc2.symm)
          · rw [mem_singleton.mp h1] at h2
            rcases mem_union.mp h2 with h2a | h2b
            · exact hE1_v2 c₂ _ h2a (mem_insert_of_mem (mem_singleton_self v₂))
            · exact hE2_v1 c₂ _ h2b (mem_insert_self v₁ {v₂})
          · rw [mem_singleton.mp h2] at h1
            rcases mem_union.mp h1 with h1a | h1b
            · exact hE1_v2 c₁ _ h1a (mem_insert_of_mem (mem_singleton_self v₂))
            · exact hE2_v1 c₁ _ h1b (mem_insert_self v₁ {v₂})
          · rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
            · dsimp only [E1] at h1a h2a
              split_ifs at h1a with k1; swap; exact absurd h1a (notMem_empty _)
              split_ifs at h2a with k2; swap; exact absurd h2a (notMem_empty _)
              have heq := (mem_singleton.mp h1a).symm.trans (mem_singleton.mp h2a)
              have hm : f1 ⟨c₁, k1⟩ ∈ ({v₁, f1 ⟨c₂, k2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hm with h | h
              · exact (hf1_props ⟨c₁, k1⟩).2.1 h
              · exact hne (congrArg Subtype.val (hf1inj (mem_singleton.mp h)))
            · have hv1in : v₁ ∈ e := by
                dsimp only [E1] at h1a; split_ifs at h1a with k1
                · rw [mem_singleton.mp h1a]; exact mem_insert_self _ _
                · exact absurd h1a (notMem_empty _)
              exact hE2_v1 c₂ e h2b hv1in
            · have hv2in : v₂ ∈ e := by
                dsimp only [E2] at h1b; split_ifs at h1b with k1
                · rw [mem_singleton.mp h1b]; exact mem_insert_self _ _
                · exact absurd h1b (notMem_empty _)
              exact hE1_v2 c₂ e h2a hv2in
            · dsimp only [E2] at h1b h2b
              split_ifs at h1b with k1; swap; exact absurd h1b (notMem_empty _)
              split_ifs at h2b with k2; swap; exact absurd h2b (notMem_empty _)
              have heq := (mem_singleton.mp h1b).symm.trans (mem_singleton.mp h2b)
              have hm : f2 ⟨c₁, k1⟩ ∈ ({v₂, f2 ⟨c₂, k2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases mem_insert.mp hm with h | h
              · exact (hf2_props ⟨c₁, k1⟩).2.1 h
              · exact hne (congrArg Subtype.val (hf2inj (mem_singleton.mp h)))
        · intro c hcR
          have hne : c ≠ c₀ := fun h => hcR (h ▸ hc₀R)
          have h1 : c ∉ R1' := fun h => hcR (mem_filter.mp (mem_erase.mp h).2).1
          have h2 : c ∉ R2' := fun h => hcR (mem_filter.mp (mem_erase.mp h).2).1
          simp [N_base, E1, E2, hne, h1, h2]
        · intro c hcR v hvA
          by_cases hcc : c = c₀
          · subst hcc
            refine ⟨{v₁, v₂}, by simp [N_base], hsub c hcR hvA⟩
          · rcases mem_insert.mp (hsub c hcR hvA) with rfl | hv2'
            · have hc1 : c ∈ R1' := mem_erase.mpr ⟨hcc, mem_filter.mpr ⟨hcR, hvA⟩⟩
              refine ⟨{v, f1 ⟨c, hc1⟩}, ?_, mem_insert_self _ _⟩
              simp [N_base, E1, hcc, hc1]
            · rw [mem_singleton.mp hv2'] at hvA ⊢
              have hc2 : c ∈ R2' := mem_erase.mpr ⟨hcc, mem_filter.mpr ⟨hcR, hvA⟩⟩
              refine ⟨{v₂, f2 ⟨c, hc2⟩}, ?_, mem_insert_self _ _⟩
              simp [N_base, E2, hcc, hc2]
      ·
        rw [not_nonempty_iff_eq_empty] at hsh
        let X1 : ↑R1 → Finset (Fin 13) := fun c => (N2 v₁ \ S c.1).erase v₂
        let Y2 : ↑R2 → Finset (Fin 13) := fun c => (N2 v₂ \ S c.1).erase v₁
        have hhall1 : ∀ T : Finset ↑R1, T.card ≤ (T.biUnion X1).card := by
          intro T
          by_cases h0 : T.card = 0; · omega
          by_cases h1 : T.card = 1
          · obtain ⟨c, rfl⟩ := card_eq_one.mp h1; rw [singleton_biUnion, card_singleton]
            have h2 := hav_N2 c.1 (mem_filter.mp c.2).1 v₁ (mem_filter.mp c.2).2
            have := card_le_card_erase_add_one (N2 v₁ \ S c.1) (v₂)
            change 1 ≤ ((N2 v₁ \ S c.1).erase v₂).card; omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R1.card := (card_le_card (subset_univ T)).trans (by simp)
            have hu_ge := hpair v₁ (mem_insert_self v₁ {v₂}) c₁.1 (mem_filter.mp c₁.2).1
              c₂.1 (mem_filter.mp c₂.2).1 (fun h => hne (Subtype.ext h))
              (mem_filter.mp c₁.2).2 (mem_filter.mp c₂.2).2
            have hsubU : ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).erase v₂ ⊆ T.biUnion X1 := fun u hu => by
              obtain ⟨huv2, huU⟩ := mem_erase.mp hu
              rcases mem_union.mp huU with h | h
              · exact mem_biUnion.mpr ⟨c₁, hc1T, mem_erase.mpr ⟨huv2, h⟩⟩
              · exact mem_biUnion.mpr ⟨c₂, hc2T, mem_erase.mpr ⟨huv2, h⟩⟩
            have := card_le_card_erase_add_one ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)) (v₂)
            have := card_le_card hsubU
            change R1.card + 2 ≤ ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card at hu_ge; omega
        have hhall2 : ∀ T : Finset ↑R2, T.card ≤ (T.biUnion Y2).card := by
          intro T
          by_cases h0 : T.card = 0; · omega
          by_cases h1 : T.card = 1
          · obtain ⟨c, rfl⟩ := card_eq_one.mp h1; rw [singleton_biUnion, card_singleton]
            have h2 := hav_N2 c.1 (mem_filter.mp c.2).1 v₂ (mem_filter.mp c.2).2
            have := card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁)
            change 1 ≤ ((N2 v₂ \ S c.1).erase v₁).card; omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R2.card := (card_le_card (subset_univ T)).trans (by simp)
            have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₁.1 (mem_filter.mp c₁.2).1
              c₂.1 (mem_filter.mp c₂.2).1 (fun h => hne (Subtype.ext h))
              (mem_filter.mp c₁.2).2 (mem_filter.mp c₂.2).2
            have hsubU : ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).erase v₁ ⊆ T.biUnion Y2 := fun u hu => by
              obtain ⟨huv1, huU⟩ := mem_erase.mp hu
              rcases mem_union.mp huU with h | h
              · exact mem_biUnion.mpr ⟨c₁, hc1T, mem_erase.mpr ⟨huv1, h⟩⟩
              · exact mem_biUnion.mpr ⟨c₂, hc2T, mem_erase.mpr ⟨huv1, h⟩⟩
            have := card_le_card_erase_add_one ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) (v₁)
            have := card_le_card hsubU; change R2.card + 2 ≤ ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).card at hu_ge; omega
        obtain ⟨f1, hf1inj, hf1mem⟩ := (all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
        obtain ⟨f2, hf2inj, hf2mem⟩ := (all_card_le_biUnion_card_iff_exists_injective Y2).mp hhall2
        let N_base : Fin k → Finset Block13 := fun c =>
          if h1 : c ∈ R1 then {({v₁, f1 ⟨c, h1⟩} : Block13)}
          else if h2 : c ∈ R2 then {({v₂, f2 ⟨c, h2⟩} : Block13)} else ∅
        have hdisj12 : ∀ c, c ∈ R1 → c ∉ R2 := fun c h1 h2 => by
          have : c ∈ R1 ∩ R2 := mem_inter.mpr ⟨h1, h2⟩; rw [hsh] at this; exact notMem_empty c this
        refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro c e he; dsimp only [N_base] at he; split_ifs at he with h1 h2
          · rw [mem_singleton.mp he]
            obtain ⟨hL, h2e, _⟩ := edge_of_N2 L hlin (mem_sdiff.mp (mem_erase.mp (hf1mem ⟨c, h1⟩)).2).1
            exact mem_filter.mpr ⟨hL, h2e⟩
          · rw [mem_singleton.mp he]
            obtain ⟨hL, h2e, _⟩ := edge_of_N2 L hlin (mem_sdiff.mp (mem_erase.mp (hf2mem ⟨c, h2⟩)).2).1
            exact mem_filter.mpr ⟨hL, h2e⟩
          · exact absurd he (notMem_empty e)
        · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with k1 k2
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
          · exact absurd h1 (notMem_empty e₁)
        · intro c e he; dsimp only [N_base] at he; split_ifs at he with h1 h2
          · rw [mem_singleton.mp he]
            have hsd := mem_sdiff.mp (mem_erase.mp (hf1mem ⟨c, h1⟩)).2
            have hvnot := hnotS c (mem_filter.mp h1).1 v₁ (mem_filter.mp h1).2
            exact disjoint_left.mpr fun x hx hxS => by
              rcases mem_insert.mp hx with rfl | hx'; exact hvnot hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
          · rw [mem_singleton.mp he]
            have hsd := mem_sdiff.mp (mem_erase.mp (hf2mem ⟨c, h2⟩)).2
            have hvnot := hnotS c (mem_filter.mp h2).1 v₂ (mem_filter.mp h2).2
            exact disjoint_left.mpr fun x hx hxS => by
              rcases mem_insert.mp hx with rfl | hx'; exact hvnot hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
          · exact absurd he (notMem_empty e)
        · intro c₁ c₂ hne; refine disjoint_left.mpr fun e h1 h2 => ?_
          dsimp only [N_base] at h1 h2
          split_ifs at h1 with k1 l1 <;> split_ifs at h2 with k2 l2
          · have heq := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)
            have hne1 := (edge_of_N2 L hlin (mem_sdiff.mp (mem_erase.mp (hf1mem ⟨c₁, k1⟩)).2).1).2.2
            have hm : f1 ⟨c₁, k1⟩ ∈ ({v₁, f1 ⟨c₂, k2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h | h; exact hne1 h; exact hne (congrArg Subtype.val (hf1inj (mem_singleton.mp h)))
          · have heq := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)
            have hm : v₂ ∈ ({v₁, f1 ⟨c₁, k1⟩} : Block13) := heq.symm ▸ mem_insert_self _ _
            rcases mem_insert.mp hm with h | h; exact hv12 h.symm
            exact (mem_erase.mp (hf1mem ⟨c₁, k1⟩)).1 (mem_singleton.mp h).symm
          · exact absurd h2 (notMem_empty _)
          · have heq := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)
            have hm : v₁ ∈ ({v₂, f2 ⟨c₁, l1⟩} : Block13) := heq.symm ▸ mem_insert_self _ _
            rcases mem_insert.mp hm with h | h; exact hv12 h
            exact (mem_erase.mp (hf2mem ⟨c₁, l1⟩)).1 (mem_singleton.mp h).symm
          · have heq := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)
            have hne2 := (edge_of_N2 L hlin (mem_sdiff.mp (mem_erase.mp (hf2mem ⟨c₁, l1⟩)).2).1).2.2
            have hm : f2 ⟨c₁, l1⟩ ∈ ({v₂, f2 ⟨c₂, l2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases mem_insert.mp hm with h | h; exact hne2 h; exact hne (congrArg Subtype.val (hf2inj (mem_singleton.mp h)))
          · exact absurd h2 (notMem_empty _)
          · exact absurd h1 (notMem_empty _)
          · exact absurd h1 (notMem_empty _)
          · exact absurd h1 (notMem_empty _)
        · intro c hcR
          have h1 : c ∉ R1 := fun h => hcR (mem_filter.mp h).1
          have h2 : c ∉ R2 := fun h => hcR (mem_filter.mp h).1
          simp [N_base, h1, h2]
        · intro c hcR v hvA
          rcases mem_insert.mp (hsub c hcR hvA) with rfl | hv2'
          · have h1 : c ∈ R1 := mem_filter.mpr ⟨hcR, hvA⟩
            exact ⟨{v, f1 ⟨c, h1⟩}, by simp [N_base, h1], mem_insert_self _ _⟩
          · rw [mem_singleton.mp hv2'] at hvA ⊢
            have h2 : c ∈ R2 := mem_filter.mpr ⟨hcR, hvA⟩
            have h1 : c ∉ R1 := fun h => hdisj12 c h h2
            exact ⟨{v₂, f2 ⟨c, h2⟩}, by simp [N_base, h1, h2], mem_insert_self _ _⟩
    ·
      have hv2_not_N2 : v₂ ∉ N2 v₁ := fun h => hedge (edge_of_N2 L hlin h).1
      have hv1_not_N2 : v₁ ∉ N2 v₂ := fun h => by
        have hL := (edge_of_N2 L hlin h).1
        rw [pair_comm] at hL; exact hedge hL
      let X1 : ↑R1 → Finset (Fin 13) := fun c => N2 v₁ \ S c.1
      have hhall1 : ∀ T : Finset ↑R1, T.card ≤ (T.biUnion X1).card := by
        intro T
        by_cases h0 : T.card = 0; · omega
        by_cases h1 : T.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp h1; rw [singleton_biUnion, card_singleton]
          have := hav_N2 c.1 (mem_filter.mp c.2).1 v₁ (mem_filter.mp c.2).2; change 1 ≤ (N2 v₁ \ S c.1).card; omega
        · have hge2 : 2 ≤ T.card := by omega
          obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
          obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
          have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
          have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hTle : T.card ≤ R1.card := (card_le_card (subset_univ T)).trans (by simp)
          have hu_ge := hpair v₁ (mem_insert_self v₁ {v₂}) c₁.1 (mem_filter.mp c₁.2).1
            c₂.1 (mem_filter.mp c₂.2).1 (fun h => hne (Subtype.ext h))
            (mem_filter.mp c₁.2).2 (mem_filter.mp c₂.2).2
          have hsubU : X1 c₁ ∪ X1 c₂ ⊆ T.biUnion X1 :=
            union_subset (subset_biUnion_of_mem X1 hc1T) (subset_biUnion_of_mem X1 hc2T)
          have hle : ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card ≤ (T.biUnion X1).card := card_le_card hsubU
          change R1.card + 2 ≤ ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card at hu_ge; omega
      obtain ⟨f1, hf1inj, hf1mem⟩ := (all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
      let Y2 : ↑R2 → Finset (Fin 13) := fun c =>
        if h : c.1 ∈ R1 then (N2 v₂ \ S c.1).erase (f1 ⟨c.1, h⟩) else N2 v₂ \ S c.1
      have hhall2 : ∀ T : Finset ↑R2, T.card ≤ (T.biUnion Y2).card := by
        intro T
        by_cases h0 : T.card = 0; · omega
        by_cases h1 : T.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp h1; rw [singleton_biUnion, card_singleton]
          have h2 := hav_N2 c.1 (mem_filter.mp c.2).1 v₂ (mem_filter.mp c.2).2
          dsimp only [Y2]; split_ifs with hc1
          · have := card_le_card_erase_add_one (N2 v₂ \ S c.1) (f1 ⟨c.1, hc1⟩); omega
          · omega
        · have hge2 : 2 ≤ T.card := by omega
          obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
          obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
          have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
          have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hTle : T.card ≤ R2.card := (card_le_card (subset_univ T)).trans (by simp)
          have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₁.1 (mem_filter.mp c₁.2).1
            c₂.1 (mem_filter.mp c₂.2).1 (fun h => hne (Subtype.ext h))
            (mem_filter.mp c₁.2).2 (mem_filter.mp c₂.2).2
          let bad : Block13 :=
            (if h : c₁.1 ∈ R1 then {f1 ⟨c₁.1, h⟩} else ∅) ∪
            (if h : c₂.1 ∈ R1 then {f1 ⟨c₂.1, h⟩} else ∅)
          have hbad_le : bad.card ≤ 2 := by
            have h1b : (if h : c₁.1 ∈ R1 then ({f1 ⟨c₁.1, h⟩} : Block13) else ∅).card ≤ 1 := by split_ifs <;> simp
            have h2b : (if h : c₂.1 ∈ R1 then ({f1 ⟨c₂.1, h⟩} : Block13) else ∅).card ≤ 1 := by split_ifs <;> simp
            have := card_union_le (if h : c₁.1 ∈ R1 then ({f1 ⟨c₁.1, h⟩} : Block13) else ∅)
              (if h : c₂.1 ∈ R1 then ({f1 ⟨c₂.1, h⟩} : Block13) else ∅)
            dsimp only [bad]; omega
          have hsubU : ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) \ bad ⊆ T.biUnion Y2 := fun u hu => by
            obtain ⟨huU, hunot⟩ := mem_sdiff.mp hu
            rcases mem_union.mp huU with h | h
            · refine mem_biUnion.mpr ⟨c₁, hc1T, ?_⟩; dsimp only [Y2]; split_ifs with hc1
              · exact mem_erase.mpr ⟨fun hf => hunot (mem_union_left _ (by simp [hc1, hf])), h⟩
              · exact h
            · refine mem_biUnion.mpr ⟨c₂, hc2T, ?_⟩; dsimp only [Y2]; split_ifs with hc2
              · exact mem_erase.mpr ⟨fun hf => hunot (mem_union_right _ (by simp [hc2, hf])), h⟩
              · exact h
          have hsdiff := card_sdiff_add_card_inter ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) bad
          have hinter := card_le_card (inter_subset_right (s₁ := (N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) (s₂ := bad))
          have hle := card_le_card hsubU; change R2.card + 2 ≤ ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).card at hu_ge; omega
      obtain ⟨f2, hf2inj, hf2mem⟩ := (all_card_le_biUnion_card_iff_exists_injective Y2).mp hhall2
      let E1 : Fin k → Finset Block13 := fun c => if h : c ∈ R1 then {({v₁, f1 ⟨c, h⟩} : Block13)} else ∅
      let E2 : Fin k → Finset Block13 := fun c => if h : c ∈ R2 then {({v₂, f2 ⟨c, h⟩} : Block13)} else ∅
      let N_base : Fin k → Finset Block13 := fun c => E1 c ∪ E2 c
      have hf1_p : ∀ (c : ↑R1), f1 c ≠ v₂ ∧ f1 c ≠ v₁ ∧ ({v₁, f1 c} : Block13) ∈ L ∧
          ({v₁, f1 c} : Block13).card = 2 ∧ Disjoint ({v₁, f1 c} : Block13) (S c.1) := by
        intro c
        have hsd := mem_sdiff.mp (hf1mem c)
        have hne2 : f1 c ≠ v₂ := fun h => hv2_not_N2 (h ▸ hsd.1)
        obtain ⟨hL, h2, hne1⟩ := edge_of_N2 L hlin hsd.1
        have hv1not := hnotS c.1 (mem_filter.mp c.2).1 v₁ (mem_filter.mp c.2).2
        refine ⟨hne2, hne1, hL, h2, disjoint_left.mpr fun x hx hxS => ?_⟩
        rcases mem_insert.mp hx with rfl | hx'; exact hv1not hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
      have hf2_p : ∀ (c : ↑R2), f2 c ≠ v₁ ∧ f2 c ≠ v₂ ∧ ({v₂, f2 c} : Block13) ∈ L ∧
          ({v₂, f2 c} : Block13).card = 2 ∧ Disjoint ({v₂, f2 c} : Block13) (S c.1) ∧
          ∀ (h : c.1 ∈ R1), f2 c ≠ f1 ⟨c.1, h⟩ := by
        intro c
        have hmem := hf2mem c; dsimp only [Y2] at hmem
        have hcore : f2 c ∈ N2 v₂ \ S c.1 ∧ ∀ (h : c.1 ∈ R1), f2 c ≠ f1 ⟨c.1, h⟩ := by
          split_ifs at hmem with hc1
          · exact ⟨(mem_erase.mp hmem).2, fun _ => (mem_erase.mp hmem).1⟩
          · exact ⟨hmem, fun h => absurd h hc1⟩
        have hsd := mem_sdiff.mp hcore.1
        have hne1 : f2 c ≠ v₁ := fun h => hv1_not_N2 (h ▸ hsd.1)
        obtain ⟨hL, h2, hne2⟩ := edge_of_N2 L hlin hsd.1
        have hv2not := hnotS c.1 (mem_filter.mp c.2).1 v₂ (mem_filter.mp c.2).2
        refine ⟨hne1, hne2, hL, h2, disjoint_left.mpr fun x hx hxS => ?_, hcore.2⟩
        rcases mem_insert.mp hx with rfl | hx'; exact hv2not hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
      have hE1_v2 : ∀ c e, e ∈ E1 c → v₂ ∉ e := fun c e he => by
        dsimp only [E1] at he; split_ifs at he with hc
        · rw [mem_singleton.mp he]; intro hm; rcases mem_insert.mp hm with h | h
          · exact hv12 h.symm
          · exact (hf1_p ⟨c, hc⟩).1 (mem_singleton.mp h).symm
        · exact absurd he (notMem_empty e)
      have hE2_v1 : ∀ c e, e ∈ E2 c → v₁ ∉ e := fun c e he => by
        dsimp only [E2] at he; split_ifs at he with hc
        · rw [mem_singleton.mp he]; intro hm; rcases mem_insert.mp hm with h | h
          · exact hv12 h
          · exact (hf2_p ⟨c, hc⟩).1 (mem_singleton.mp h).symm
        · exact absurd he (notMem_empty e)
      refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c e he; rcases mem_union.mp he with h1 | h2
        · dsimp only [E1] at h1; split_ifs at h1 with hc1
          · rw [mem_singleton.mp h1]; exact mem_filter.mpr ⟨(hf1_p ⟨c, hc1⟩).2.2.1, (hf1_p ⟨c, hc1⟩).2.2.2.1⟩
          · exact absurd h1 (notMem_empty e)
        · dsimp only [E2] at h2; split_ifs at h2 with hc2
          · rw [mem_singleton.mp h2]; exact mem_filter.mpr ⟨(hf2_p ⟨c, hc2⟩).2.2.1, (hf2_p ⟨c, hc2⟩).2.2.2.1⟩
          · exact absurd h2 (notMem_empty e)
      · intro c e₁ h1 e₂ h2 hne
        have hpd : ∀ (hc1 : c ∈ R1) (hc2 : c ∈ R2),
            Disjoint ({v₁, f1 ⟨c, hc1⟩} : Block13) ({v₂, f2 ⟨c, hc2⟩} : Block13) := fun hc1 hc2 =>
          disjoint_left.mpr fun x hx1 hx2 => by
            rcases mem_insert.mp hx1 with rfl | hx1'
            · rcases mem_insert.mp hx2 with h | hx2'
              · exact hv12 h
              · exact (hf2_p ⟨c, hc2⟩).1 (mem_singleton.mp hx2').symm
            · rw [mem_singleton.mp hx1'] at hx2
              rcases mem_insert.mp hx2 with h | hx2'
              · exact (hf1_p ⟨c, hc1⟩).1 h
              · exact (hf2_p ⟨c, hc2⟩).2.2.2.2.2 hc1 (mem_singleton.mp hx2').symm
        rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
        · dsimp only [E1] at h1a h2a; split_ifs at h1a h2a with hc1
          · exact absurd ((mem_singleton.mp h1a).trans (mem_singleton.mp h2a).symm) hne
          · exact absurd h1a (notMem_empty _)
        · dsimp only [E1] at h1a; dsimp only [E2] at h2b
          split_ifs at h1a with hc1; swap; exact absurd h1a (notMem_empty _)
          split_ifs at h2b with hc2; swap; exact absurd h2b (notMem_empty _)
          rw [mem_singleton.mp h1a, mem_singleton.mp h2b]; exact hpd hc1 hc2
        · dsimp only [E2] at h1b; dsimp only [E1] at h2a
          split_ifs at h1b with hc2; swap; exact absurd h1b (notMem_empty _)
          split_ifs at h2a with hc1; swap; exact absurd h2a (notMem_empty _)
          rw [mem_singleton.mp h1b, mem_singleton.mp h2a]; exact (hpd hc1 hc2).symm
        · dsimp only [E2] at h1b h2b; split_ifs at h1b h2b with hc2
          · exact absurd ((mem_singleton.mp h1b).trans (mem_singleton.mp h2b).symm) hne
          · exact absurd h1b (notMem_empty _)
      · intro c e he; rcases mem_union.mp he with h1 | h2
        · dsimp only [E1] at h1; split_ifs at h1 with hc1
          · rw [mem_singleton.mp h1]; exact (hf1_p ⟨c, hc1⟩).2.2.2.2
          · exact absurd h1 (notMem_empty e)
        · dsimp only [E2] at h2; split_ifs at h2 with hc2
          · rw [mem_singleton.mp h2]; exact (hf2_p ⟨c, hc2⟩).2.2.2.2.1
          · exact absurd h2 (notMem_empty e)
      · intro c₁ c₂ hne; refine disjoint_left.mpr fun e h1 h2 => ?_
        rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
        · dsimp only [E1] at h1a h2a
          split_ifs at h1a with k1; swap; exact absurd h1a (notMem_empty _)
          split_ifs at h2a with k2; swap; exact absurd h2a (notMem_empty _)
          have heq := (mem_singleton.mp h1a).symm.trans (mem_singleton.mp h2a)
          have hm : f1 ⟨c₁, k1⟩ ∈ ({v₁, f1 ⟨c₂, k2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hm with h | h; exact (hf1_p ⟨c₁, k1⟩).2.1 h
          exact hne (congrArg Subtype.val (hf1inj (mem_singleton.mp h)))
        · have hv1in : v₁ ∈ e := by
            dsimp only [E1] at h1a; split_ifs at h1a with k1
            · rw [mem_singleton.mp h1a]; exact mem_insert_self _ _
            · exact absurd h1a (notMem_empty _)
          exact hE2_v1 c₂ e h2b hv1in
        · have hv2in : v₂ ∈ e := by
            dsimp only [E2] at h1b; split_ifs at h1b with k1
            · rw [mem_singleton.mp h1b]; exact mem_insert_self _ _
            · exact absurd h1b (notMem_empty _)
          exact hE1_v2 c₂ e h2a hv2in
        · dsimp only [E2] at h1b h2b
          split_ifs at h1b with k1; swap; exact absurd h1b (notMem_empty _)
          split_ifs at h2b with k2; swap; exact absurd h2b (notMem_empty _)
          have heq := (mem_singleton.mp h1b).symm.trans (mem_singleton.mp h2b)
          have hm : f2 ⟨c₁, k1⟩ ∈ ({v₂, f2 ⟨c₂, k2⟩} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases mem_insert.mp hm with h | h; exact (hf2_p ⟨c₁, k1⟩).2.1 h
          exact hne (congrArg Subtype.val (hf2inj (mem_singleton.mp h)))
      · intro c hcR
        have h1 : c ∉ R1 := fun h => hcR (mem_filter.mp h).1
        have h2 : c ∉ R2 := fun h => hcR (mem_filter.mp h).1
        simp [N_base, E1, E2, h1, h2]
      · intro c hcR v hvA
        rcases mem_insert.mp (hsub c hcR hvA) with rfl | hv2'
        · have h1 : c ∈ R1 := mem_filter.mpr ⟨hcR, hvA⟩
          exact ⟨{v, f1 ⟨c, h1⟩}, by simp [N_base, E1, h1], mem_insert_self _ _⟩
        · rw [mem_singleton.mp hv2'] at hvA ⊢
          have h2 : c ∈ R2 := mem_filter.mpr ⟨hcR, hvA⟩
          exact ⟨{v₂, f2 ⟨c, h2⟩}, by simp [N_base, E2, h2], mem_insert_self _ _⟩


private lemma sum_d2_eq_twice_L2 (L : Finset Block13) :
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

private lemma pair_bound_subset (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (S : Block13) :
    2 * (∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) +
      6 * (L.filter fun b => b.card = 3).card ≤
      S.card * (S.card - 1) + 96 := by
  let L2 := L.filter fun e => e.card = 2
  let L3 := L.filter fun b => 3 ≤ b.card
  let L4 := L.filter fun b => b.card = 4
  let L3_3 := L.filter fun b => b.card = 3
  have hL3_part : L3.card = L4.card + L3_3.card := by
    have hu : L3 = L4 ∪ L3_3 := by
      ext b; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hbL, hb3⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, h4⟩ | ⟨hbL, h3⟩) <;> exact ⟨hbL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hu, card_union_of_disjoint hd]
  have hL_part : L.card = L3.card + L2.card := by
    have hu : L = L3 ∪ L2 := by
      ext b; simp only [L3, L2, mem_filter, mem_union]
      constructor
      · intro hbL; have := hsize b hbL; by_cases h3 : 3 ≤ b.card; exact Or.inl ⟨hbL, h3⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, _⟩ | ⟨hbL, _⟩) <;> exact hbL
    have hd : Disjoint L3 L2 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hu, card_union_of_disjoint hd]
  have h78 := count_4_3_eq_78 L hsize hlin hcov hb4
  have hL2_card : L2.card + 3 * L3_3.card = 48 := by
    change 3 * L4.card + 2 * L3.card + L.card = 78 at h78
    change L4.card = 5 at hn4
    omega
  let Q := Finset.univ \ S
  have hsum_all : (∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) +
      (∑ v ∈ Q, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) = 2 * L2.card := by
    rw [← sum_d2_eq_twice_L2 L]
    have hu : S ∪ Q = Finset.univ := by ext v; simp [Q]
    have hd : Disjoint S Q := disjoint_sdiff_self_right
    rw [← sum_union hd, hu]
  have hsum_S : ∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ∑ e ∈ L2, (e ∩ S).card := by
    have h1 : ∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
        ∑ v ∈ S, ∑ e ∈ L2, if v ∈ e then 1 else 0 := sum_congr rfl fun v _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext e; simp [L2, and_assoc]
    rw [h1, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
  have hsum_Q : ∑ v ∈ Q, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
      ∑ e ∈ L2, (e ∩ Q).card := by
    have h1 : ∑ v ∈ Q, (L.filter fun e => e.card = 2 ∧ v ∈ e).card =
        ∑ v ∈ Q, ∑ e ∈ L2, if v ∈ e then 1 else 0 := sum_congr rfl fun v _ => by
      rw [sum_boole, Nat.cast_id]; congr 1; ext e; simp [L2, and_assoc]
    rw [h1, sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp [and_comm]
  have hdiff : ∑ e ∈ L2, (e ∩ S).card ≤
      (∑ e ∈ L2, (e ∩ Q).card) + 2 * (L2.filter fun e => e ⊆ S).card := by
    have hpt : ∀ e ∈ L2, (e ∩ S).card ≤ (e ∩ Q).card + (if e ⊆ S then 2 else 0) := fun e he => by
      have he2 : e.card = 2 := (mem_filter.mp he).2
      have hpart : (e ∩ S).card + (e ∩ Q).card = e.card := by
        have hu : (e ∩ S) ∪ (e ∩ Q) = e := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
        have hd : Disjoint (e ∩ S) (e ∩ Q) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← card_union_of_disjoint hd, hu]
      split_ifs with hsub
      · omega
      · have hlt : (e ∩ S).card < 2 := by
          by_contra hge
          have heq : e ∩ S = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact hsub (heq ▸ inter_subset_right)
        omega
    have hsum_le := sum_le_sum hpt
    rw [sum_add_distrib] at hsum_le
    have h2 : ∑ e ∈ L2, (if e ⊆ S then 2 else 0) = 2 * (L2.filter fun e => e ⊆ S).card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    omega
  have hL2S_le : 2 * (L2.filter fun e => e ⊆ S).card ≤ S.card * (S.card - 1) := by
    have hsub : L2.filter (fun e => e ⊆ S) ⊆ S.powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2⟩
    have hle := card_le_card hsub
    rw [card_powersetCard, Nat.choose_two_right] at hle
    have hdiv := Nat.mul_div_le (S.card * (S.card - 1)) 2
    omega
  change 2 * (∑ v ∈ S, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) + 6 * L3_3.card ≤ S.card * (S.card - 1) + 96
  omega

private lemma avail_le_sub_w (L : Finset Block13)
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

private lemma biUnion_inter_card_le (L : Finset Block13)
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

private lemma avail_union_pair_bound (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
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

private lemma sum_update_two {m : ℕ} (f g : Fin m → ℕ) (c₁ c₂ : Fin m) (hne : c₁ ≠ c₂)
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




private lemma exists_w2min_col6_56 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL3_lo : 10 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hex6 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let n3 := (L.filter fun b => b.card = 3).card
    ∃ c3 : ↑L3 → Fin 6,
      let S := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
      let a := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
      let b := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
      let w := fun c : Fin 6 => (S c).card
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ i j : Fin 6, i ≤ j → w j ≤ w i) ∧
      (∀ c, w c = 4 * a c + 3 * b c) ∧
      (∀ c, a c ≤ 2) ∧
      (∑ c : Fin 6, a c = 5) ∧
      (∑ c : Fin 6, b c = n3) ∧
      (5 ≤ n3 ∧ n3 ≤ 6) ∧
      (∀ c, 3 ≤ w c) ∧
      (∀ c, w c ≤ 13) ∧
      (∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty) ∧
      (∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1) ∧
      (∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3) ∧
      (∀ col : ↑L3 → Fin 6, (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
        ∑ c : Fin 6, w c ^ 2 ≤ ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2) := by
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
    rw [hu, card_union_of_disjoint hd]; change L4.card + n3 = 5 + n3; change L4.card = 5 at hn4; omega
  have hn3_rng : 5 ≤ n3 ∧ n3 ≤ 6 := by
    change 10 ≤ L3.card at hL3_lo; change L3.card ≤ 11 at hL3_hi; omega
  let Sfn : (↑L3 → Fin 6) → Fin 6 → Block13 := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 → Fin 6) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hVne : Valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := hex6; exact ⟨c0, mem_filter.mpr ⟨mem_univ c0, hc0⟩⟩
  obtain ⟨c0, hc0V, hc0min⟩ := exists_min_image Valid (fun col => ∑ c : Fin 6, (Sfn col c).card ^ 2) hVne
  obtain ⟨perm, hperm⟩ := exists_monotone_perm 6 (fun c => 13 - (Sfn c0 c).card)
  let c3 : ↑L3 → Fin 6 := fun A => perm.symm (c0 A)
  have hc0 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B := (mem_filter.mp hc0V).2
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hi h =>
    hc0 A B hAB hi (perm.symm.injective h)
  have hSfn_eq : ∀ c : Fin 6, Sfn c3 c = Sfn c0 (perm c) := fun c => by
    simp only [Sfn, c3]; congr 1; ext A; simp [Equiv.symm_apply_eq]
  have hc3min : ∀ col ∈ Valid, ∑ c : Fin 6, (Sfn c3 c).card ^ 2 ≤ ∑ c : Fin 6, (Sfn col c).card ^ 2 := by
    intro col hcol
    have hsum_eq : ∑ c : Fin 6, (Sfn c3 c).card ^ 2 = ∑ c : Fin 6, (Sfn c0 c).card ^ 2 := by
      calc ∑ c : Fin 6, (Sfn c3 c).card ^ 2 = ∑ c : Fin 6, (Sfn c0 (perm c)).card ^ 2 :=
            sum_congr rfl fun c _ => by rw [hSfn_eq c]
        _ = ∑ c : Fin 6, (Sfn c0 c).card ^ 2 := Equiv.sum_comp perm (fun c => (Sfn c0 c).card ^ 2)
    rw [hsum_eq]; exact hc0min col hcol
  let S := Sfn c3
  let a : Fin 6 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b : Fin 6 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w : Fin 6 → ℕ := fun c => (S c).card
  have hw_le13 : ∀ c : Fin 6, w c ≤ 13 := fun c =>
    (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hw_mono : ∀ i j : Fin 6, i ≤ j → w j ≤ w i := fun i j hij => by
    have h1 := hperm i j hij
    have hi : (Sfn c0 (perm i)).card ≤ 13 := (card_le_card (subset_univ _)).trans (by simp)
    have hj : (Sfn c0 (perm j)).card ≤ 13 := (card_le_card (subset_univ _)).trans (by simp)
    change (Sfn c3 j).card ≤ (Sfn c3 i).card
    rw [hSfn_eq i, hSfn_eq j]; omega
  have hpw_disj : ∀ (col : ↑L3 → Fin 6), (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∀ c : Fin 6, (Sfn col c).card = ∑ A ∈ L3.attach.filter (fun A => col A = c), A.1.card := by
    intro col hcol c
    refine card_biUnion fun A hA B hB hne => ?_
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, huA, huB⟩ := hnd
    exact hcol A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hw_eq : ∀ c : Fin 6, w c = 4 * a c + 3 * b c := by
    intro c
    change (Sfn c3 c).card = 4 * a c + 3 * b c
    rw [hpw_disj c3 hc3 c]
    let Fc := L3.attach.filter fun A => c3 A = c
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : Fc = F4 ∪ F3 := by
      ext A; simp only [Fc, F4, F3, mem_filter, mem_union, mem_attach, true_and]
      have hA3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
      have hA4 : A.1.card ≤ 4 := hb4 A.1 (mem_filter.mp A.2).1
      constructor
      · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    change ∑ A ∈ Fc, A.1.card = 4 * F4.card + 3 * F3.card
    rw [hu, sum_union hd]
    have h4 : ∑ A ∈ F4, A.1.card = 4 * F4.card := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 4 * F4.card := by simp [mul_comm]
    have h3 : ∑ A ∈ F3, A.1.card = 3 * F3.card := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mem_filter.mp hA).2.2
        _ = 3 * F3.card := by simp [mul_comm]
    omega
  have ha_le2 : ∀ c : Fin 6, a c ≤ 2 := by
    intro c; by_contra hgt
    have hge3 : 3 ≤ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card := by
      change ¬ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card ≤ 2 at hgt; omega
    obtain ⟨s3, hs3sub, hs3card⟩ := exists_subset_card_eq hge3
    obtain ⟨A₁, A₂, A₃, h12, h13, h23, hs3eq⟩ := card_eq_three.mp hs3card
    have hm1 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y : ↑L3, X ≠ Y → c3 X = c → c3 Y = c → Disjoint X.1 Y.1 := fun X Y hne hX hY => by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, huX, huY⟩ := hnd; exact hc3 X Y hne ⟨u, mem_inter.mpr ⟨huX, huY⟩⟩ (hX.trans hY.symm)
    exact hno3 ⟨A₁.1, (mem_filter.mp A₁.2).1, A₂.1, (mem_filter.mp A₂.2).1, A₃.1, (mem_filter.mp A₃.2).1,
      (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2, (mem_filter.mp hm3).2.2,
      hdisj A₁ A₂ h12 (mem_filter.mp hm1).2.1 (mem_filter.mp hm2).2.1,
      hdisj A₁ A₃ h13 (mem_filter.mp hm1).2.1 (mem_filter.mp hm3).2.1,
      hdisj A₂ A₃ h23 (mem_filter.mp hm2).2.1 (mem_filter.mp hm3).2.1⟩
  have hsum_a : ∑ c : Fin 6, a c = 5 := by
    have h1 : ∑ c : Fin 6, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
      rw [← card_biUnion (by intro c₁ _ c₂ _ hne; exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))]
      congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
      exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
    rw [h1]
    have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun x => x.card = 4).card :=
      card_bij (fun A _ => A.1)
        (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩)
    rw [h2, hn4]
  have hsum_b : ∑ c : Fin 6, b c = n3 := by
    have h1 : ∑ c : Fin 6, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
      rw [← card_biUnion (by intro c₁ _ c₂ _ hne; exact disjoint_left.mpr fun A h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))]
      congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
      exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
    rw [h1]
    exact card_bij (fun A _ => A.1)
      (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, mem_filter.mpr ⟨(mem_filter.mp hx).1, by have := (mem_filter.mp hx).2; omega⟩⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hx).2⟩, rfl⟩)
  have hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty := by
    intro c₁ c₂ A hcA hlt
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hdisjA : Disjoint A.1 (S c₂) := disjoint_iff_inter_eq_empty.mpr hemp
    have hne12 : c₁ ≠ c₂ := fun h => by subst h; omega
    let c3' : ↑L3 → Fin 6 := fun X => if X = A then c₂ else c3 X
    have hc3' : ∀ X Y : ↑L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c3' X ≠ c3' Y := by
      intro X Y hXY hXYi
      dsimp only [c3']; split_ifs with hX hY hY
      · exact absurd (hX.trans hY.symm) hXY
      · subst hX; intro hcY; obtain ⟨u, hu⟩ := hXYi
        have huS2 : u ∈ S c₂ := mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨mem_attach _ _, hcY.symm⟩, (mem_inter.mp hu).2⟩
        exact disjoint_left.mp hdisjA (mem_inter.mp hu).1 huS2
      · subst hY; intro hcX; obtain ⟨u, hu⟩ := hXYi
        have huS2 : u ∈ S c₂ := mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, hcX⟩, (mem_inter.mp hu).1⟩
        exact disjoint_left.mp hdisjA (mem_inter.mp hu).2 huS2
      · exact hc3 X Y hXY hXYi
    have hc3'V : c3' ∈ Valid := mem_filter.mpr ⟨mem_univ c3', hc3'⟩
    have hmin_ineq := hc3min c3' hc3'V
    have hS1' : (Sfn c3' c₁).card + A.1.card = w c₁ := by
      rw [hpw_disj c3' hc3' c₁]; change (∑ X ∈ L3.attach.filter fun X => c3' X = c₁, X.1.card) + A.1.card = (Sfn c3 c₁).card
      rw [hpw_disj c3 hc3 c₁]
      have hfilt : L3.attach.filter (fun X => c3' X = c₁) = (L3.attach.filter fun X => c3 X = c₁).erase A := by
        ext X; simp only [c3', mem_filter, mem_erase, mem_attach, true_and]
        by_cases hXA : X = A
        · subst hXA; simp [hne12.symm]
        · simp [hXA]
      rw [hfilt, add_comm]; exact add_sum_erase _ (fun X : ↑L3 => X.1.card) (mem_filter.mpr ⟨mem_attach _ _, hcA⟩)
    have hS2' : (Sfn c3' c₂).card = w c₂ + A.1.card := by
      rw [hpw_disj c3' hc3' c₂]; change ∑ X ∈ L3.attach.filter fun X => c3' X = c₂, X.1.card = (Sfn c3 c₂).card + A.1.card
      rw [hpw_disj c3 hc3 c₂]
      have hfilt : L3.attach.filter (fun X => c3' X = c₂) = insert A (L3.attach.filter fun X => c3 X = c₂) := by
        ext X; simp only [c3', mem_filter, mem_insert, mem_attach, true_and]
        by_cases hXA : X = A; · subst hXA; simp
        · simp [hXA]
      have hAnot : A ∉ L3.attach.filter fun X => c3 X = c₂ := fun h => hne12 (hcA.symm.trans (mem_filter.mp h).2)
      rw [hfilt, sum_insert hAnot, add_comm]
    have hSother : ∀ c : Fin 6, c ≠ c₁ → c ≠ c₂ → (Sfn c3' c).card ^ 2 = (Sfn c3 c).card ^ 2 := fun c h1 h2 => by
      congr 2; ext u; simp only [Sfn, c3', mem_biUnion, mem_filter, mem_attach, true_and]
      constructor
      · rintro ⟨X, hcX, hu⟩; split_ifs at hcX with hXA
        · exact absurd hcX.symm h2
        · exact ⟨X, hcX, hu⟩
      · rintro ⟨X, hcX, hu⟩; refine ⟨X, ?_, hu⟩
        have hXA : X ≠ A := fun h => h1 (hcX.symm.trans (h ▸ hcA))
        simp [hXA, hcX]
    have hupd := sum_update_two (fun c => (Sfn c3 c).card ^ 2) (fun c => (Sfn c3' c).card ^ 2) c₁ c₂ hne12 hSother
    have hA_pos : 0 < A.1.card := by have := (mem_filter.mp A.2).2; omega
    have hsq : (Sfn c3' c₁).card ^ 2 + (Sfn c3' c₂).card ^ 2 < w c₁ ^ 2 + w c₂ ^ 2 := by nlinarith
    change ∑ c : Fin 6, (Sfn c3 c).card ^ 2 ≤ ∑ c : Fin 6, (Sfn c3' c).card ^ 2 at hmin_ineq
    change (∑ c : Fin 6, (Sfn c3' c).card ^ 2) + (w c₁ ^ 2 + w c₂ ^ 2) =
      (∑ c : Fin 6, (Sfn c3 c).card ^ 2) + ((Sfn c3' c₁).card ^ 2 + (Sfn c3' c₂).card ^ 2) at hupd
    omega
  have hw_ge3 : ∀ c : Fin 6, 3 ≤ w c := by
    intro c; by_contra hlt
    have hw0 : w c = 0 := by
      have h1 := hw_eq c; change ¬ 3 ≤ w c at hlt
      have ha0 : a c = 0 := by omega
      have hb0 : b c = 0 := by omega
      omega
    have hex_ge2 : ∃ c₁ : Fin 6, 2 ≤ a c₁ + b c₁ := by
      by_contra hall; push Not at hall
      have hle : ∑ x : Fin 6, (a x + b x) ≤ 6 :=
        (sum_le_sum fun x _ => show a x + b x ≤ 1 by have := hall x; omega).trans (by simp)
      rw [sum_add_distrib, hsum_a, hsum_b] at hle; omega
    obtain ⟨c₁, hge2⟩ := hex_ge2
    have hFc1 : 2 ≤ (L3.attach.filter fun A => c3 A = c₁).card := by
      have h1 := hw_eq c₁
      have h2 := hpw_disj c3 hc3 c₁
      have h3 : (Sfn c3 c₁).card ≤ 4 * (L3.attach.filter fun A => c3 A = c₁).card := by
        rw [h2]; exact (sum_le_sum fun A _ => hb4 A.1 (mem_filter.mp A.2).1).trans (by simp [mul_comm])
      change w c₁ ≤ _ at h3; omega
    obtain ⟨A, hAf⟩ := card_pos.mp (show 0 < (L3.attach.filter fun A => c3 A = c₁).card by omega)
    have hA_le4 : A.1.card ≤ 4 := hb4 A.1 (mem_filter.mp A.2).1
    have hw1_gt : w c + A.1.card < w c₁ := by have := hw_eq c₁; omega
    obtain ⟨u, hu⟩ := hw2_inter c₁ c A (mem_filter.mp hAf).2 hw1_gt
    have hpos : 0 < w c := card_pos.mpr ⟨u, (mem_inter.mp hu).2⟩
    omega
  have hlight_one : ∀ c : Fin 6, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1 := by
    intro c hle
    have hpos : 1 ≤ (L3.attach.filter fun A => c3 A = c).card := by
      by_contra h0; push Not at h0
      have hemp : L3.attach.filter (fun A => c3 A = c) = ∅ := card_eq_zero.mp (by omega)
      have hw0 : w c = 0 := by change (Sfn c3 c).card = 0; simp [Sfn, hemp]
      have := hw_ge3 c; omega
    have hle1 : (L3.attach.filter fun A => c3 A = c).card ≤ 1 := by
      have h1 := hpw_disj c3 hc3 c
      have h2 : 3 * (L3.attach.filter fun A => c3 A = c).card ≤ w c := by
        change _ ≤ (Sfn c3 c).card; rw [h1]
        exact (by simp [mul_comm] : 3 * (L3.attach.filter fun A => c3 A = c).card = ∑ _A ∈ L3.attach.filter fun A => c3 A = c, 3).trans_le
          (sum_le_sum fun A _ => (mem_filter.mp A.2).2)
      omega
    omega
  have hm_le3_of_w3 : ∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3 := by
    intro cL cH hwL; by_contra hgt
    have hge4 : 4 ≤ a cH + b cH := by omega
    have hwH : 12 ≤ w cH := by have := hw_eq cH; have := ha_le2 cH; omega
    let FH := L3.attach.filter fun A => c3 A = cH
    have hFH_card : FH.card = a cH + b cH := by
      let F4 := L3.attach.filter fun A => c3 A = cH ∧ A.1.card = 4
      let F3 := L3.attach.filter fun A => c3 A = cH ∧ A.1.card = 3
      have hu : FH = F4 ∪ F3 := by
        ext A; simp only [FH, F4, F3, mem_filter, mem_union, mem_attach, true_and]
        have hA3 := (mem_filter.mp A.2).2; have hA4 := hb4 A.1 (mem_filter.mp A.2).1
        constructor
        · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
        have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
      rw [hu, card_union_of_disjoint hd]
    have hmeet : ∀ A ∈ FH, (A.1 ∩ S cL).Nonempty := fun A hA =>
      hw2_inter cH cL A (mem_filter.mp hA).2 (by have := hb4 A.1 (mem_filter.mp A.2).1; omega)
    have hpw : (FH : Set ↑L3).PairwiseDisjoint (fun A => A.1 ∩ S cL) := fun A hA B hB hne => by
      have hdisj : Disjoint A.1 B.1 := by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
        exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
      exact hdisj.mono inter_subset_left inter_subset_left
    have hle : FH.card ≤ (S cL).card := by
      calc FH.card = ∑ _A ∈ FH, 1 := by simp
        _ ≤ ∑ A ∈ FH, (A.1 ∩ S cL).card := sum_le_sum fun A hA => card_pos.mpr (hmeet A hA)
        _ = (FH.biUnion fun A => A.1 ∩ S cL).card := (card_biUnion hpw).symm
        _ ≤ (S cL).card := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    change _ ≤ w cL at hle; omega
  exact ⟨c3, hc3, hw_mono, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, fun col hcol => hc3min col (mem_filter.mpr ⟨mem_univ col, hcol⟩)⟩

private lemma avail_ge_exact_bonus (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b : Fin k → ℕ)
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw2_inter : ∀ (c₁ c₂ : Fin k) (A : ↑L3), c3 A = c₁ → (S c₂).card + A.1.card < (S c₁).card → (A.1 ∩ S c₂).Nonempty)
    (hlight_one : ∀ c, (S c).card ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1)
    (v : Fin 13) (c : Fin k) (hvS : v ∉ S c) :
    let d2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let n_in_w3 := (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ (S (c3 A)).card = 3).card
    let in_w4 := (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ (S (c3 A)).card = 4).card
    let d4_ge5 := (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ 5 ≤ (S (c3 A)).card).card
    let bf3 := min 2 ((if 8 ≤ (S c).card then a c else 0) + (if 7 ≤ (S c).card then b c else 0))
    let bf4 := min 3 (max ((if 9 ≤ (S c).card then a c else 0) + (if 8 ≤ (S c).card then b c else 0))
      (if a c = 2 then 1 else 0))
    let p4b := if a c = 2 then d4_ge5 else 0
    d2v + n_in_w3 * bf3 + in_w4 * bf4 + p4b ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + (S c).card := by
  intro d2v n_in_w3 in_w4 d4_ge5 bf3 bf4 p4b
  let N2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  let Bv := L3.attach.filter fun A => v ∈ A.1
  have hBv_disj_N2 : ∀ A ∈ Bv, Disjoint (A.1.erase v) N2v := fun A hA =>
    disjoint_left.mpr fun u huA huN => by
      obtain ⟨huv, huA'⟩ := mem_erase.mp huA
      obtain ⟨hL, h2, _⟩ := edge_of_N2 L hlin huN
      have hAL := (mem_L3_filter hL3_def A).1
      have hA3 := (mem_L3_filter hL3_def A).2
      have hvA := (mem_filter.mp hA).2
      have hne : ({v, u} : Block13) ≠ A.1 := fun h => by rw [h] at h2; omega
      have hsub : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ A.1 := fun x hx =>
        mem_inter.mpr ⟨hx, by rcases mem_insert.mp hx with rfl | hx'; exact hvA; rw [mem_singleton.mp hx']; exact huA'⟩
      have := (card_le_card hsub).trans (hlin _ hL A.1 hAL hne)
      omega
  have hBv_pw : (Bv : Set ↑L3).PairwiseDisjoint (fun A => A.1.erase v) := fun A hA B hB hne =>
    disjoint_left.mpr fun u huA huB => by
      have huv := (mem_erase.mp huA).1
      have hAL := (mem_L3_filter hL3_def A).1
      have hBL := (mem_L3_filter hL3_def B).1
      have hsub : ({v, u} : Block13) ⊆ A.1 ∩ B.1 := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩
        · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨(mem_erase.mp huA).2, (mem_erase.mp huB).2⟩
      have := (card_le_card hsub).trans (hlin A.1 hAL B.1 hBL (fun h => hne (Subtype.ext h)))
      rw [card_pair huv.symm] at this; omega
  have hsub_sdiff : Bv.biUnion (fun A => A.1 ∩ S c) ⊆ S c \ N2v := biUnion_subset.mpr fun A hA u hu => by
    obtain ⟨huA, huS⟩ := mem_inter.mp hu
    have huv : u ≠ v := fun h => hvS (h ▸ huS)
    exact mem_sdiff.mpr ⟨huS, disjoint_left.mp (hBv_disj_N2 A hA) (mem_erase.mpr ⟨huv, huA⟩)⟩
  have hpw_S : (Bv : Set ↑L3).PairwiseDisjoint (fun A => A.1 ∩ S c) := fun A hA B hB hne =>
    (hBv_pw hA hB hne).mono
      (fun u hu => mem_erase.mpr ⟨fun h => hvS (by have hm := (mem_inter.mp hu).2; rwa [h] at hm), (mem_inter.mp hu).1⟩)
      (fun u hu => mem_erase.mpr ⟨fun h => hvS (by have hm := (mem_inter.mp hu).2; rwa [h] at hm), (mem_inter.mp hu).1⟩)
  have hbonus_le : ∑ A ∈ Bv, (A.1 ∩ S c).card ≤ (S c \ N2v).card := by
    rw [← card_biUnion hpw_S]; exact card_le_card hsub_sdiff
  have hN2_id : (N2v \ S c).card + (S c).card = d2v + (S c \ N2v).card := by
    have h1 := card_sdiff_add_card_inter N2v (S c)
    have h2 := card_sdiff_add_card_inter (S c) N2v
    rw [inter_comm] at h2
    have hd := card_N2_eq_d2 L hlin v
    change N2v.card = d2v at hd; omega
  have hav_eq : (N2v \ S c).card = ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card :=
    card_N2_sdiff_eq_avail L hlin v (S c) hvS
  have hmeet_cnt : ∀ (A : ↑L3), (S (c3 A)).card ≤ 4 →
      ∀ (F : Finset ↑L3), (∀ X ∈ F, c3 X = c ∧ (S (c3 A)).card + X.1.card < (S c).card) →
      F.card ≤ (A.1 ∩ S c).card := by
    intro A hle4 F hF
    have hSA_eq : S (c3 A) = A.1 := by
      obtain ⟨B₀, hB₀⟩ := card_eq_one.mp (hlight_one (c3 A) hle4)
      have hAeq : A = B₀ := mem_singleton.mp (hB₀ ▸ mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
      rw [hS_def (c3 A), hB₀, singleton_biUnion, ← hAeq]
    have hpwF : (F : Set ↑L3).PairwiseDisjoint (fun X => X.1 ∩ A.1) := fun X hX Y hY hne => by
      have hd : Disjoint X.1 Y.1 := by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, hu1, hu2⟩ := hnd
        exact hc3 X Y hne ⟨u, mem_inter.mpr ⟨hu1, hu2⟩⟩ ((hF X hX).1.trans (hF Y hY).1.symm)
      exact hd.mono inter_subset_left inter_subset_left
    have hsubF : F.biUnion (fun X => X.1 ∩ A.1) ⊆ A.1 ∩ S c := biUnion_subset.mpr fun X hX u hu =>
      mem_inter.mpr ⟨(mem_inter.mp hu).2, by rw [hS_def c]; exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_attach _ _, (hF X hX).1⟩, (mem_inter.mp hu).1⟩⟩
    calc F.card = ∑ _X ∈ F, 1 := by simp
      _ ≤ ∑ X ∈ F, (X.1 ∩ A.1).card := sum_le_sum fun X hX => by
          rw [← hSA_eq]; exact card_pos.mpr (hw2_inter c (c3 A) X (hF X hX).1 (hF X hX).2)
      _ = (F.biUnion fun X => X.1 ∩ A.1).card := (card_biUnion hpwF).symm
      _ ≤ (A.1 ∩ S c).card := card_le_card hsubF
  have hmeet_a2 : ∀ (A : ↑L3), A.1.card = 4 → a c = 2 → 1 ≤ (A.1 ∩ S c).card := by
    intro A hA4 ha2
    have hge2 : 2 ≤ (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4).card := by rw [← ha_def c]; omega
    obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
    obtain ⟨X₁, X₂, h12, hs2eq⟩ := card_eq_two.mp hs2card
    have hm1 := hs2sub (hs2eq ▸ mem_insert_self _ _)
    have hm2 := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hd12 : Disjoint X₁.1 X₂.1 := by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, hu1, hu2⟩ := hnd
      exact hc3 X₁ X₂ h12 ⟨u, mem_inter.mpr ⟨hu1, hu2⟩⟩ ((mem_filter.mp hm1).2.1.trans (mem_filter.mp hm2).2.1.symm)
    refine card_pos.mpr ?_
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hAd : Disjoint A.1 (S c) := disjoint_iff_inter_eq_empty.mpr hemp
    have hsub1 : X₁.1 ⊆ S c := by rw [hS_def c]; exact subset_biUnion_of_mem (u := fun Z : ↑L3 => Z.1) (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hm1).2.1⟩)
    have hsub2 : X₂.1 ⊆ S c := by rw [hS_def c]; exact subset_biUnion_of_mem (u := fun Z : ↑L3 => Z.1) (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hm2).2.1⟩)
    exact hno3 ⟨A.1, (mem_L3_filter hL3_def A).1, X₁.1, (mem_L3_filter hL3_def X₁).1,
      X₂.1, (mem_L3_filter hL3_def X₂).1, hA4, (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2,
      hAd.mono_right hsub1, hAd.mono_right hsub2, hd12⟩
  let B3 := L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ (S (c3 A)).card = 3
  let B4 := L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ (S (c3 A)).card = 4
  let B4hi := L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ 5 ≤ (S (c3 A)).card
  have hsubU : B3 ∪ B4 ∪ B4hi ⊆ Bv := union_subset (union_subset
    (fun A hA => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2.1⟩)
    (fun A hA => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2.1⟩))
    (fun A hA => mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA).2.1⟩)
  have hd34 : Disjoint B3 B4 := disjoint_left.mpr fun A h1 h2 => by
    have := (mem_filter.mp h1).2.2.1; have := (mem_filter.mp h2).2.2.1; omega
  have hd34hi : Disjoint (B3 ∪ B4) B4hi := disjoint_left.mpr fun A h1 h2 => by
    have h5 := (mem_filter.mp h2).2.2.2
    rcases mem_union.mp h1 with ha | hb
    · have := (mem_filter.mp ha).2.2.2; omega
    · have := (mem_filter.mp hb).2.2.2; omega
  have hB3_lb : ∀ A ∈ B3, bf3 ≤ (A.1 ∩ S c).card := fun A hA => by
    have hwA : (S (c3 A)).card = 3 := (mem_filter.mp hA).2.2.2
    let F4 := if 8 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4 else ∅
    let F3 := if 7 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3 else ∅
    have hdF : Disjoint F4 F3 := disjoint_left.mpr fun X h1 h2 => by
      dsimp only [F4, F3] at h1 h2; split_ifs at h1 <;> split_ifs at h2
      · have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
      all_goals exact absurd ‹_› (notMem_empty _)
    have hle := hmeet_cnt A (by omega) (F4 ∪ F3) (fun X hX => by
      rcases mem_union.mp hX with h1 | h2
      · dsimp only [F4] at h1; split_ifs at h1 with h8
        · exact ⟨(mem_filter.mp h1).2.1, by have := (mem_filter.mp h1).2.2; omega⟩
        · exact absurd h1 (notMem_empty _)
      · dsimp only [F3] at h2; split_ifs at h2 with h7
        · exact ⟨(mem_filter.mp h2).2.1, by have := (mem_filter.mp h2).2.2; omega⟩
        · exact absurd h2 (notMem_empty _))
    rw [card_union_of_disjoint hdF] at hle
    have hF4c : F4.card = if 8 ≤ (S c).card then a c else 0 := by dsimp only [F4]; split_ifs <;> simp [ha_def]
    have hF3c : F3.card = if 7 ≤ (S c).card then b c else 0 := by dsimp only [F3]; split_ifs <;> simp [hb_def]
    rw [hF4c, hF3c] at hle
    exact (min_le_right _ _).trans hle
  have hB4_lb : ∀ A ∈ B4, bf4 ≤ (A.1 ∩ S c).card := fun A hA => by
    have hwA : (S (c3 A)).card = 4 := (mem_filter.mp hA).2.2.2
    have hA4 : A.1.card = 4 := (mem_filter.mp hA).2.2.1
    let F4 := if 9 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4 else ∅
    let F3 := if 8 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3 else ∅
    have hdF : Disjoint F4 F3 := disjoint_left.mpr fun X h1 h2 => by
      dsimp only [F4, F3] at h1 h2; split_ifs at h1 <;> split_ifs at h2
      · have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
      all_goals exact absurd ‹_› (notMem_empty _)
    have hle1 := hmeet_cnt A (by omega) (F4 ∪ F3) (fun X hX => by
      rcases mem_union.mp hX with h1 | h2
      · dsimp only [F4] at h1; split_ifs at h1 with h9
        · exact ⟨(mem_filter.mp h1).2.1, by have := (mem_filter.mp h1).2.2; omega⟩
        · exact absurd h1 (notMem_empty _)
      · dsimp only [F3] at h2; split_ifs at h2 with h8
        · exact ⟨(mem_filter.mp h2).2.1, by have := (mem_filter.mp h2).2.2; omega⟩
        · exact absurd h2 (notMem_empty _))
    rw [card_union_of_disjoint hdF] at hle1
    have hF4c : F4.card = if 9 ≤ (S c).card then a c else 0 := by dsimp only [F4]; split_ifs <;> simp [ha_def]
    have hF3c : F3.card = if 8 ≤ (S c).card then b c else 0 := by dsimp only [F3]; split_ifs <;> simp [hb_def]
    rw [hF4c, hF3c] at hle1
    have hle2 : (if a c = 2 then 1 else 0) ≤ (A.1 ∩ S c).card := by
      split_ifs with ha2; exact hmeet_a2 A hA4 ha2; exact Nat.zero_le _
    exact (min_le_right _ _).trans (max_le hle1 hle2)
  have hB4hi_lb : ∀ A ∈ B4hi, (if a c = 2 then 1 else 0) ≤ (A.1 ∩ S c).card := fun A hA => by
    split_ifs with ha2; exact hmeet_a2 A (mem_filter.mp hA).2.2.1 ha2; exact Nat.zero_le _
  have hsum_ge : n_in_w3 * bf3 + in_w4 * bf4 + p4b ≤ ∑ A ∈ Bv, (A.1 ∩ S c).card := by
    have h1 : n_in_w3 * bf3 ≤ ∑ A ∈ B3, (A.1 ∩ S c).card := by
      calc n_in_w3 * bf3 = ∑ _A ∈ B3, bf3 := by simp [B3, n_in_w3]
        _ ≤ ∑ A ∈ B3, (A.1 ∩ S c).card := sum_le_sum hB3_lb
    have h2 : in_w4 * bf4 ≤ ∑ A ∈ B4, (A.1 ∩ S c).card := by
      calc in_w4 * bf4 = ∑ _A ∈ B4, bf4 := by simp [B4, in_w4]
        _ ≤ ∑ A ∈ B4, (A.1 ∩ S c).card := sum_le_sum hB4_lb
    have h3 : p4b ≤ ∑ A ∈ B4hi, (A.1 ∩ S c).card := by
      calc p4b = ∑ _A ∈ B4hi, (if a c = 2 then 1 else 0) := by
            dsimp only [p4b, d4_ge5, B4hi]; split_ifs <;> simp
        _ ≤ ∑ A ∈ B4hi, (A.1 ∩ S c).card := sum_le_sum hB4hi_lb
    have hU := sum_le_sum_of_subset hsubU (f := fun A : ↑L3 => (A.1 ∩ S c).card)
    rw [sum_union hd34hi, sum_union hd34] at hU
    omega
  omega

private lemma P_counting_bounds_56 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hL3_lo : 10 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 11) :
    let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let P := univ.filter fun v : Fin 13 => 8 ≤ d2 v
    let n3 := (L.filter fun b => b.card = 3).card
    (5 ≤ n3 ∧ n3 ≤ 6) ∧
    (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 ∧
    3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 ∧
    (∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨
              (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
              (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨
              (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8)) ∧
    2 * (∑ v ∈ P, d2 v) + 6 * n3 ≤ P.card * (P.card - 1) + 96 ∧
    (n3 = 5 → P.card ≤ 5) ∧
    (n3 = 6 → P.card ≤ 4) := by
  intro d2 d3 d4 P n3
  have hn3_rng : 5 ≤ n3 ∧ n3 ≤ 6 := by
    let L3 := L.filter fun b => 3 ≤ b.card
    let L4 := L.filter fun b => b.card = 4
    let L3_3 := L.filter fun b => b.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hcard : L3.card = L4.card + L3_3.card := by rw [hu, card_union_of_disjoint hd]
    change 10 ≤ L3.card at hL3_lo; change L3.card ≤ 11 at hL3_hi; change L4.card = 5 at hn4
    have hL33 : L3_3.card = n3 := rfl; omega
  have hc00_le1 : (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 := by
    let W := (L.filter fun b => 3 ≤ b.card).biUnion id
    let Z := univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0
    have hdisj : Disjoint W Z := disjoint_left.mpr fun v hvW hvZ => by
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvW
      obtain ⟨hbL, hb3⟩ := mem_filter.mp hb; have hb4v := hb4 b hbL
      have ⟨hd4, hd3⟩ := (mem_filter.mp hvZ).2
      by_cases h4 : b.card = 4
      · have : 0 < d4 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hvb⟩⟩; omega
      · have : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, by omega, hvb⟩⟩; omega
    have hle : (W ∪ Z).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    rw [card_union_of_disjoint hdisj] at hle; change 12 ≤ W.card at hW12; change Z.card ≤ 1; omega
  have h3w0_w1 : 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 := by
    have hmag := magic_L4_identities L hsize hlin hcov hb4
    dsimp only at hmag; obtain ⟨h1, h2, h3, h4⟩ := hmag; rw [hn4] at h2 h4
    have heq0 : (univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0) =
        (univ.filter fun v : Fin 13 => d4 v = 0) := by
      ext v; simp only [mem_filter, mem_univ, true_and, d4]
      have : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
        ext b; simp [and_assoc]
      rw [this]
    have heq1 : (univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1) =
        (univ.filter fun v : Fin 13 => d4 v = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and, d4]
      have : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
        ext b; simp [and_assoc]
      rw [this]
    rw [heq0] at h1; rw [heq1] at h1 h2; omega
  have htypes : ∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨
      (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨ (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨ (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8) := by
    intro v hvP
    have hd2_ge8 : 8 ≤ d2 v := (mem_filter.mp hvP).2
    have hdeg := deg_eq_12_gen L hsize hlin hcov hb4 v
    change d2 v + 3 * d4 v + 2 * d3 v = 12 at hdeg
    omega
  have hpair := pair_bound_subset L hsize hlin hcov hb4 hn4 P
  have hP_le13 : P.card ≤ 13 := (card_le_card (subset_univ P)).trans (by simp)
  have hsum_d2_lb : 9 * P.card - (univ.filter fun v : Fin 13 => d4 v = 0).card ≤ ∑ v ∈ P, d2 v := by
    let P0 := P.filter fun v => d4 v = 0
    let P1 := P.filter fun v => d4 v ≠ 0
    have hu : P = P0 ∪ P1 := by ext v; simp [P0, P1]; tauto
    have hd : Disjoint P0 P1 := disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hPc : P.card = P0.card + P1.card := by rw [hu, card_union_of_disjoint hd]
    have hP0_le : P0.card ≤ (univ.filter fun v : Fin 13 => d4 v = 0).card :=
      card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
    have hsum : ∑ v ∈ P, d2 v = (∑ v ∈ P0, d2 v) + ∑ v ∈ P1, d2 v := by rw [hu, sum_union hd]
    have h0 : 8 * P0.card ≤ ∑ v ∈ P0, d2 v := by
      calc 8 * P0.card = ∑ _v ∈ P0, 8 := by simp [mul_comm]
        _ ≤ ∑ v ∈ P0, d2 v := sum_le_sum fun v hv => (mem_filter.mp (mem_filter.mp hv).1).2
    have h1 : 9 * P1.card ≤ ∑ v ∈ P1, d2 v := by
      calc 9 * P1.card = ∑ _v ∈ P1, 9 := by simp [mul_comm]
        _ ≤ ∑ v ∈ P1, d2 v := sum_le_sum fun v hv => by
            have ht := htypes v (mem_filter.mp hv).1
            have hne := (mem_filter.mp hv).2
            rcases ht with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hd2⟩ | ⟨h, _, _⟩ <;> omega
    omega
  have hP_le9 : P.card ≤ 9 := by
    have hsub : P ⊆ (univ.filter fun v : Fin 13 => d4 v = 0) ∪ (univ.filter fun v : Fin 13 => d4 v = 1) :=
      fun v hv => by
        rcases htypes v hv with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, h⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hP_le5 : n3 = 5 → P.card ≤ 5 := by
    intro hn5
    have hw0_le3 : (univ.filter fun v : Fin 13 => d4 v = 0).card ≤ 3 := by omega
    have hpair' : 2 * (∑ v ∈ P, d2 v) + 6 * n3 ≤ P.card * (P.card - 1) + 96 := hpair
    by_contra hgt
    have hP6 : 6 ≤ P.card := by omega
    have hquad : 2 * (9 * P.card - 3) + 30 ≤ P.card * (P.card - 1) + 96 := by omega
    interval_cases hPc : P.card <;> omega
  have hP_le4 : n3 = 6 → P.card ≤ 4 := by
    intro hn6
    have hw0_le3 : (univ.filter fun v : Fin 13 => d4 v = 0).card ≤ 3 := by omega
    have hpair' : 2 * (∑ v ∈ P, d2 v) + 6 * n3 ≤ P.card * (P.card - 1) + 96 := hpair
    by_contra hgt
    have hP5 : 5 ≤ P.card := by omega
    have hquad : 2 * (9 * P.card - 3) + 36 ≤ P.card * (P.card - 1) + 96 := by omega
    interval_cases hPc : P.card <;> omega
  exact ⟨hn3_rng, hc00_le1, h3w0_w1, htypes, hpair, hP_le5, hP_le4⟩

private lemma exists_Phi_min_schedule
    (P : Block13) (avail : Fin 13 → Fin 6 → ℕ) (need : Fin 13 → ℕ) (cap : Fin 6 → ℕ)
    (hav_le13 : ∀ v c, avail v c ≤ 13)
    (cA cAv : ℕ) (fix_mask : Finset (Fin 6)) (A_fix : Fin 6 → Block13)
    (hex : ∃ A : Fin 6 → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) ∧
      (∀ c ∈ fix_mask, A c = A_fix c)) :
    ∃ A : Fin 6 → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) ∧
      (∀ c ∈ fix_mask, A c = A_fix c) ∧
      (∀ v ∈ P, ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → c₁ ∉ fix_mask → c₂ ∉ fix_mask →
        v ∈ A c₁ → 1 ≤ avail v c₂ → v ∉ A c₂ → (A c₂).card + 1 ≤ cap c₂ →
        cA * ((A c₁).card : ℤ) - cA * ((A c₂).card + 1 : ℤ) ≤
          cAv * ((avail v c₁ : ℤ) - (avail v c₂ : ℤ)) ∧
        (cA * ((A c₁).card : ℤ) - cA * ((A c₂).card + 1 : ℤ) =
          cAv * ((avail v c₁ : ℤ) - (avail v c₂ : ℤ)) →
          ∑ u ∈ A c₁, need u ≤ (∑ u ∈ A c₂, need u) + need v)) := by
  let Valid : (Fin 6 → Block13) → Prop := fun A =>
    (∀ c, A c ⊆ P) ∧
    (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
    (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
    (∀ c, (A c).card ≤ cap c) ∧
    (∀ c ∈ fix_mask, A c = A_fix c)
  let Mbig : ℕ := 100000
  let phi : (Fin 6 → Block13) → ℕ := fun A =>
    Mbig * (cA * (∑ c : Fin 6, (A c).card ^ 2) + 2 * cAv * (∑ c : Fin 6, ∑ v ∈ A c, (13 - avail v c))) +
    ∑ c : Fin 6, (∑ u ∈ A c, need u) ^ 2
  have hexn : ∃ n : ℕ, ∃ A : Fin 6 → Block13, Valid A ∧ phi A = n := by
    obtain ⟨A₀, h1, h2, h3, h4, h5⟩ := hex
    exact ⟨phi A₀, A₀, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  obtain ⟨A, hAV, hAphi⟩ := Nat.find_spec hexn
  have hAmin : ∀ A' : Fin 6 → Block13, Valid A' → phi A ≤ phi A' := fun A' hA' =>
    hAphi ▸ Nat.find_min' hexn ⟨A', hA', rfl⟩
  obtain ⟨hAsub, hAval, hAdeg, hAcap, hAfix⟩ := hAV
  refine ⟨A, hAsub, hAval, hAdeg, hAcap, hAfix, ?_⟩
  intro v hvP c₁ c₂ hne hc1nf hc2nf hv1 hav2 hv2 hroom
  let A' : Fin 6 → Block13 := fun c =>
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
        have h1 : (univ.filter fun c : Fin 6 => u ∈ A' c) = insert c₂ ((univ.filter fun c : Fin 6 => u ∈ A c).erase c₁) := by
          ext c; simp only [A', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases hc1 : c = c₁
          · subst hc1; simp [hne]
          · by_cases hc2 : c = c₂
            · subst hc2; simp [hne.symm]
            · simp [hc1, hc2]
        rw [h1]
        have hc2not : c₂ ∉ (univ.filter fun c : Fin 6 => u ∈ A c).erase c₁ := fun h => hv2 (mem_filter.mp (mem_erase.mp h).2).2
        have hc1in : c₁ ∈ univ.filter fun c : Fin 6 => u ∈ A c := mem_filter.mpr ⟨mem_univ c₁, hv1⟩
        rw [card_insert_of_notMem hc2not, card_erase_of_mem hc1in, hAdeg u huP]
        have hpos : 1 ≤ need u := by rw [← hAdeg u huP]; exact card_pos.mpr ⟨c₁, hc1in⟩
        omega
      · have h1 : (univ.filter fun c : Fin 6 => u ∈ A' c) = univ.filter fun c : Fin 6 => u ∈ A c := by
          ext c; simp only [A', mem_filter, mem_univ, true_and]
          split_ifs with k1 k2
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
  have hS_sn := sum_update_two (fun c => (∑ u ∈ A c, need u) ^ 2)
    (fun c => (∑ u ∈ A' c, need u) ^ 2) c₁ c₂ hne (fun c h1 h2 => by simp [A', h1, h2])
  have hA1av : (∑ u ∈ A' c₁, (13 - avail u c₁)) + (13 - avail v c₁) = ∑ u ∈ A c₁, (13 - avail u c₁) := by
    have h1 : A' c₁ = (A c₁).erase v := by simp [A']
    rw [h1, add_comm]; exact add_sum_erase _ (fun u => 13 - avail u c₁) hv1
  have hA2av : (∑ u ∈ A' c₂, (13 - avail u c₂)) = (∑ u ∈ A c₂, (13 - avail u c₂)) + (13 - avail v c₂) := by
    have h1 : A' c₂ = insert v (A c₂) := by simp [A', hne.symm]
    rw [h1, sum_insert hv2, add_comm]
  have hA1sn : (∑ u ∈ A' c₁, need u) + need v = ∑ u ∈ A c₁, need u := by
    have h1 : A' c₁ = (A c₁).erase v := by simp [A']
    rw [h1, add_comm]; exact add_sum_erase _ need hv1
  have hA2sn : (∑ u ∈ A' c₂, need u) = (∑ u ∈ A c₂, need u) + need v := by
    have h1 : A' c₂ = insert v (A c₂) := by simp [A', hne.symm]
    rw [h1, sum_insert hv2, add_comm]
  have hsn_bnd : ∀ (X : Fin 6 → Block13), (∀ c, X c ⊆ P) → (∀ v ∈ P, (univ.filter fun c => v ∈ X c).card = need v) →
      ∑ c : Fin 6, (∑ u ∈ X c, need u) ^ 2 < Mbig := by
    intro X hXsub hXdeg
    have hneed_le : ∀ u ∈ P, need u ≤ 6 := fun u hu => by
      rw [← hXdeg u hu]; exact (card_le_card (subset_univ _)).trans (by simp)
    have hP_le : P.card ≤ 13 := (card_le_card (subset_univ P)).trans (by simp)
    have hpt : ∀ c : Fin 6, (∑ u ∈ X c, need u) ^ 2 ≤ 78 ^ 2 := fun c => by
      have h1 : ∑ u ∈ X c, need u ≤ 78 := by
        calc ∑ u ∈ X c, need u ≤ ∑ _u ∈ X c, 6 := sum_le_sum fun u hu => hneed_le u (hXsub c hu)
          _ = 6 * (X c).card := by simp [mul_comm]
          _ ≤ 6 * 13 := Nat.mul_le_mul_left 6 ((card_le_card (hXsub c)).trans hP_le)
          _ = 78 := by norm_num
      rw [sq, sq]; exact Nat.mul_le_mul h1 h1
    calc ∑ c : Fin 6, (∑ u ∈ X c, need u) ^ 2 ≤ ∑ _c : Fin 6, 78 ^ 2 := sum_le_sum fun c _ => hpt c
      _ = 6 * 78 ^ 2 := by simp
      _ < Mbig := by norm_num [Mbig]
  have hsnA := hsn_bnd A hAsub hAdeg
  have hsnA' := hsn_bnd A' hA'V.1 hA'V.2.2.1
  let P1 := cA * (∑ c : Fin 6, (A c).card ^ 2) + 2 * cAv * (∑ c : Fin 6, ∑ u ∈ A c, (13 - avail u c))
  let P2 := cA * (∑ c : Fin 6, (A' c).card ^ 2) + 2 * cAv * (∑ c : Fin 6, ∑ u ∈ A' c, (13 - avail u c))
  have hP12 : P1 ≤ P2 := by
    change Mbig * P1 + _ ≤ Mbig * P2 + _ at hle; omega
  have h13_1 := hav_le13 v c₁
  have h13_2 := hav_le13 v c₂
  have hPdiff : ((P2 : ℤ) - (P1 : ℤ)) =
      2 * (cA * ((A c₂).card + 1 : ℤ) - cA * ((A c₁).card : ℤ) +
        cAv * ((avail v c₁ : ℤ) - (avail v c₂ : ℤ))) := by
    have hsq_z : ((∑ c : Fin 6, (A' c).card ^ 2 : ℕ) : ℤ) - ((∑ c : Fin 6, (A c).card ^ 2 : ℕ) : ℤ) =
        2 * (((A c₂).card : ℤ) + 1 - ((A c₁).card : ℤ)) := by
      have h1 : ((A' c₁).card : ℤ) = ((A c₁).card : ℤ) - 1 := by omega
      have h2 : ((A' c₂).card : ℤ) = ((A c₂).card : ℤ) + 1 := by omega
      have hs : ((∑ c : Fin 6, (A' c).card ^ 2 : ℕ) : ℤ) + (((A c₁).card : ℤ) ^ 2 + ((A c₂).card : ℤ) ^ 2) =
          ((∑ c : Fin 6, (A c).card ^ 2 : ℕ) : ℤ) + (((A' c₁).card : ℤ) ^ 2 + ((A' c₂).card : ℤ) ^ 2) := by
        exact_mod_cast hS_sq
      rw [h1, h2] at hs; linarith
    have hav_z : ((∑ c : Fin 6, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) -
        ((∑ c : Fin 6, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) =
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
      have hs : ((∑ c : Fin 6, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) +
          (((∑ u ∈ A c₁, (13 - avail u c₁) : ℕ) : ℤ) + ((∑ u ∈ A c₂, (13 - avail u c₂) : ℕ) : ℤ)) =
          ((∑ c : Fin 6, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) +
          (((∑ u ∈ A' c₁, (13 - avail u c₁) : ℕ) : ℤ) + ((∑ u ∈ A' c₂, (13 - avail u c₂) : ℕ) : ℤ)) := by
        exact_mod_cast hS_av
      linarith
    have hP1z : (P1 : ℤ) = (cA : ℤ) * ((∑ c : Fin 6, (A c).card ^ 2 : ℕ) : ℤ) + 2 * (cAv : ℤ) * ((∑ c : Fin 6, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ) := by push_cast [P1]; ring
    have hP2z : (P2 : ℤ) = (cA : ℤ) * ((∑ c : Fin 6, (A' c).card ^ 2 : ℕ) : ℤ) + 2 * (cAv : ℤ) * ((∑ c : Fin 6, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) := by push_cast [P2]; ring
    rw [hP1z, hP2z]
    calc (cA : ℤ) * ((∑ c : Fin 6, (A' c).card ^ 2 : ℕ) : ℤ) + 2 * (cAv : ℤ) * ((∑ c : Fin 6, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) -
        ((cA : ℤ) * ((∑ c : Fin 6, (A c).card ^ 2 : ℕ) : ℤ) + 2 * (cAv : ℤ) * ((∑ c : Fin 6, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ))
        = (cA : ℤ) * (((∑ c : Fin 6, (A' c).card ^ 2 : ℕ) : ℤ) - ((∑ c : Fin 6, (A c).card ^ 2 : ℕ) : ℤ)) +
          2 * (cAv : ℤ) * (((∑ c : Fin 6, ∑ u ∈ A' c, (13 - avail u c) : ℕ) : ℤ) - ((∑ c : Fin 6, ∑ u ∈ A c, (13 - avail u c) : ℕ) : ℤ)) := by ring
      _ = 2 * (cA * ((A c₂).card + 1 : ℤ) - cA * ((A c₁).card : ℤ) + cAv * ((avail v c₁ : ℤ) - (avail v c₂ : ℤ))) := by rw [hsq_z, hav_z]; ring
  refine ⟨by linarith, fun htie => ?_⟩
  have hPeq : P1 = P2 := by omega
  have hsn_le : ∑ c : Fin 6, (∑ u ∈ A c, need u) ^ 2 ≤ ∑ c : Fin 6, (∑ u ∈ A' c, need u) ^ 2 := by
    change Mbig * P1 + _ ≤ Mbig * P2 + _ at hle; rw [hPeq] at hle; omega
  have h1 : (∑ u ∈ A' c₁, need u) ^ 2 + (∑ u ∈ A' c₂, need u) ^ 2 ≥
      (∑ u ∈ A c₁, need u) ^ 2 + (∑ u ∈ A c₂, need u) ^ 2 := by omega
  have hneed_pos : 0 < need v := by
    rw [← hAdeg v hvP]; exact card_pos.mpr ⟨c₁, mem_filter.mpr ⟨mem_univ c₁, hv1⟩⟩
  have h1z : ((∑ u ∈ A c₁, need u : ℕ) : ℤ) ^ 2 + ((∑ u ∈ A c₂, need u : ℕ) : ℤ) ^ 2 ≤ ((∑ u ∈ A' c₁, need u : ℕ) : ℤ) ^ 2 + ((∑ u ∈ A' c₂, need u : ℕ) : ℤ) ^ 2 := by exact_mod_cast h1
  have ha1z : ((∑ u ∈ A' c₁, need u : ℕ) : ℤ) = ((∑ u ∈ A c₁, need u : ℕ) : ℤ) - (need v : ℤ) := by omega
  have ha2z : ((∑ u ∈ A' c₂, need u : ℕ) : ℤ) = ((∑ u ∈ A c₂, need u : ℕ) : ℤ) + (need v : ℤ) := by omega
  rw [ha1z, ha2z] at h1z
  have hdiff : 2 * (need v : ℤ) * (((∑ u ∈ A c₂, need u : ℕ) : ℤ) + (need v : ℤ) - ((∑ u ∈ A c₁, need u : ℕ) : ℤ)) ≥ 0 := by linarith
  have hnv : (0 : ℤ) < (need v : ℤ) := by exact_mod_cast hneed_pos
  have hge0 : ((∑ u ∈ A c₂, need u : ℕ) : ℤ) + (need v : ℤ) - ((∑ u ∈ A c₁, need u : ℕ) : ℤ) ≥ 0 := by nlinarith only [hdiff, hnv]
  omega

private lemma avail_zero_of_mem_S (L : Finset Block13) (S : Block13) (v : Fin 13) (hvS : v ∈ S) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hdisj
  exact disjoint_left.mp hdisj (mem_filter.mp he).2.2 hvS

private lemma not_mem_S_of_avail_pos (L : Finset Block13) (S : Block13) (v : Fin 13)
    (hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card) :
    v ∉ S := fun hvS => by
  have := avail_zero_of_mem_S L S v hvS; omega

private lemma avail_ge_d2_sub_w (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (S : Block13) (v : Fin 13) (hvS : v ∉ S) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card + S.card := by
  rw [← card_N2_sdiff_eq_avail L hlin v S hvS, ← card_N2_eq_d2 L hlin v]
  let N2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  change N2v.card ≤ (N2v \ S).card + S.card
  have h1 := card_sdiff_add_card_inter N2v S
  have h2 : (N2v ∩ S).card ≤ S.card := card_le_card inter_subset_right
  omega

private lemma color_block_count_eq_a_add_b (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4) {k : ℕ} (c3 : ↑L3 → Fin k) (c : Fin k) :
    (L3.attach.filter fun A => c3 A = c).card =
      (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card +
      (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card := by
  let F := L3.attach.filter fun A => c3 A = c
  let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
  let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
  have hu : F = F4 ∪ F3 := by
    ext A; simp only [F, F4, F3, mem_filter, mem_attach, true_and, mem_union]
    constructor
    · intro hc
      obtain ⟨hL, h3⟩ := mem_L3_filter hL3_def A
      have h4 := hb4 A.1 hL
      by_cases he : A.1.card = 4
      · exact Or.inl ⟨hc, he⟩
      · exact Or.inr ⟨hc, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
    have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  change F.card = F4.card + F3.card
  rw [hu, card_union_of_disjoint hd]

private lemma avail_add_avail_ge (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (c3 : ↑L3 → Fin k) (S : Fin k → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b : Fin k → ℕ)
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (v : Fin 13) (c₁ c₂ : Fin k) (hne : c₁ ≠ c₂) (hv1 : v ∉ S c₁) (hv2 : v ∉ S c₂) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₁)).card +
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card +
      (a c₁ + b c₁) * (a c₂ + b c₂) := by
  have hu := avail_union_pair_bound L L3 hL3_def hlin c3 S hS_def v c₁ c₂ hne
  have hm1 : (L3.attach.filter fun A => c3 A = c₁).card = a c₁ + b c₁ := by
    rw [ha_def c₁, hb_def c₁]; exact color_block_count_eq_a_add_b L L3 hL3_def hb4 c3 c₁
  have hm2 : (L3.attach.filter fun A => c3 A = c₂).card = a c₂ + b c₂ := by
    rw [ha_def c₂, hb_def c₂]; exact color_block_count_eq_a_add_b L L3 hL3_def hb4 c3 c₂
  rw [hm1, hm2] at hu
  have hle := card_union_le
    (((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ S c₁)
    (((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ S c₂)
  rw [card_N2_sdiff_eq_avail L hlin v (S c₁) hv1, card_N2_sdiff_eq_avail L hlin v (S c₂) hv2] at hle
  omega

private lemma inS_card_eq_d3_add_d4 (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13) (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (v : Fin 13) :
    (univ.filter fun c : Fin 6 => v ∈ S c).card =
      (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
  let Bv := L3.attach.filter fun A => v ∈ A.1
  have himg : univ.filter (fun c : Fin 6 => v ∈ S c) = Bv.image c3 := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_image, Bv]
    rw [hS_def c, mem_biUnion]
    constructor
    · rintro ⟨A, hA, hvA⟩; exact ⟨A, ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hA).2⟩
    · rintro ⟨A, ⟨_, hvA⟩, rfl⟩; exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩
  have hinj : Set.InjOn c3 Bv := fun A hA B hB hEq => by
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hEq
  rw [himg, card_image_of_injOn hinj]
  let B4 := L.filter fun b => b.card = 4 ∧ v ∈ b
  let B3 := L.filter fun b => b.card = 3 ∧ v ∈ b
  have hbij : Bv.card = (B4 ∪ B3).card := by
    have hval : Bv.image Subtype.val = B4 ∪ B3 := by
      ext x; simp only [mem_image, Bv, B4, B3, mem_filter, mem_attach, true_and, mem_union]
      constructor
      · rintro ⟨A, hvA, rfl⟩
        obtain ⟨hL, h3⟩ := mem_L3_filter hL3_def A
        have h4 := hb4 A.1 hL
        by_cases hc : A.1.card = 4
        · exact Or.inl ⟨hL, hc, hvA⟩
        · exact Or.inr ⟨hL, by omega, hvA⟩
      · rintro (⟨hL, h4, hv⟩ | ⟨hL, h3, hv⟩)
        · exact ⟨⟨x, hL3_def ▸ mem_filter.mpr ⟨hL, by omega⟩⟩, hv, rfl⟩
        · exact ⟨⟨x, hL3_def ▸ mem_filter.mpr ⟨hL, by omega⟩⟩, hv, rfl⟩
    rw [← hval, card_image_of_injective _ Subtype.val_injective]
  have hdisj : Disjoint B4 B3 := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
  rw [hbij, card_union_of_disjoint hdisj]


private lemma sched_exists_L1_fast (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (hL3_eq11 : L3.card = 11)
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13) (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b w : Fin 6 → ℕ)
    (hw_def : ∀ c, w c = (S c).card)
    (hw_sort : ∀ i j : Fin 6, i ≤ j → w j ≤ w i)
    (hw_eq : ∀ c, w c = 4 * a c + 3 * b c)
    (hsum_a : ∑ c : Fin 6, a c = 5)
    (hsum_b6 : ∑ c : Fin 6, b c = 6)
    (hw_ge3 : ∀ c, 3 ≤ w c)
    (hL1 : (univ.filter fun c : Fin 6 => w c ≤ 4).card = 1)
    (s : Fin 13)
    (hs00 : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 → v = s) :
    let P := univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let avail := fun (v : Fin 13) (c : Fin 6) =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
    let need := fun v : Fin 13 =>
      if v = s then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 7
      else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6
    let cap := fun c : Fin 6 => 2 * ((13 - w c) / 2)
    ∃ A : Fin 6 → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) := by
  intro P avail need cap
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hPb := P_counting_bounds_56 L hsize hlin hcov hb4 hn4 hW12 (by omega) (by omega)
  dsimp only at hPb
  obtain ⟨_, _, _, htypes, _, _, hP_le4_fn⟩ := hPb
  have hn3_6 : (L.filter fun x => x.card = 3).card = 6 := by
    let L4 := L.filter fun x => x.card = 4
    let L3_3 := L.filter fun x => x.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc : L3.card = L4.card + L3_3.card := by rw [hu, card_union_of_disjoint hd]
    change L3.card = 11 at hL3_eq11; change L4.card = 5 at hn4; change L3_3.card = 6; omega
  have hP_le4 : P.card ≤ 4 := hP_le4_fn hn3_6
  have hLeq5 : (univ.filter fun c : Fin 6 => w c ≤ 4) = {5} := by
    have h5L : (5 : Fin 6) ∈ univ.filter fun c : Fin 6 => w c ≤ 4 := by
      obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (univ.filter fun c : Fin 6 => w c ≤ 4).card)
      exact mem_filter.mpr ⟨mem_univ 5, (hw_sort cL 5 (Fin.le_last cL)).trans (mem_filter.mp hcL).2⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr h5L) (by rw [card_singleton]; omega)).symm
  have h5m : (5 : Fin 6) ∈ univ.filter fun c : Fin 6 => w c ≤ 4 := by rw [hLeq5]; exact mem_singleton_self 5
  have hw5_le4 : w 5 ≤ 4 := (mem_filter.mp h5m).2
  have hw_gt4 : ∀ c : Fin 6, c ≠ 5 → 6 ≤ w c := fun c hc5 => by
    have hnot : ¬ w c ≤ 4 := fun h => hc5 (mem_singleton.mp (hLeq5 ▸ mem_filter.mpr ⟨mem_univ c, h⟩))
    have := hw_eq c; omega
  have hm_sum : ∑ x : Fin 6, (a x + b x) = 11 := by rw [sum_add_distrib, hsum_a, hsum_b6]
  have hw_le8 : ∀ c : Fin 6, w c ≤ 8 := fun c => by
    have hm5 : a 5 + b 5 = 1 := by have := hw_eq 5; have := hw_ge3 5; omega
    have hm_ge2 : ∀ x : Fin 6, x ≠ 5 → 2 ≤ a x + b x := fun x hx => by have := hw_gt4 x hx; have := hw_eq x; omega
    rw [Fin.sum_univ_six] at hm_sum
    have := hm_ge2 0 (by decide); have := hm_ge2 1 (by decide); have := hm_ge2 2 (by decide)
    have := hm_ge2 3 (by decide); have := hm_ge2 4 (by decide)
    have hmc : a c + b c ≤ 2 := by
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by fin_cases c <;> simp
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have := hw_eq c; omega
  have hw8_le2 : (univ.filter fun c : Fin 6 => w c = 8).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hsum_w : ∑ c : Fin 6, w c = 38 := by
      have h1 : ∑ c : Fin 6, w c = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      rw [h1, sum_add_distrib, ← mul_sum, ← mul_sum, hsum_a, hsum_b6]; rfl
    have h5not8 : (5 : Fin 6) ∉ univ.filter fun c : Fin 6 => w c = 8 := fun h => by have := (mem_filter.mp h).2; omega
    let E := (univ : Finset (Fin 6)).erase 5
    have hE5 : E.card = 5 := by rw [card_erase_of_mem (mem_univ 5), card_univ, Fintype.card_fin]
    have hsum_E : ∑ c ∈ E, w c = 38 - w 5 := by
      have := add_sum_erase (univ : Finset (Fin 6)) w (mem_univ 5); change w 5 + ∑ c ∈ E, w c = ∑ c : Fin 6, w c at this; omega
    have hsub8 : (univ.filter fun c : Fin 6 => w c = 8) ⊆ E := fun c hc =>
      mem_erase.mpr ⟨fun h => h5not8 (h ▸ hc), mem_univ c⟩
    have hsp := sum_sdiff hsub8 (f := w)
    have h1 : ∑ c ∈ univ.filter (fun c : Fin 6 => w c = 8), w c = 8 * (univ.filter fun c : Fin 6 => w c = 8).card := by
      rw [show ∑ c ∈ univ.filter (fun c : Fin 6 => w c = 8), w c = ∑ _c ∈ univ.filter (fun c : Fin 6 => w c = 8), 8 from
        sum_congr rfl fun c hc => (mem_filter.mp hc).2, sum_const, smul_eq_mul]; omega
    have h2 : 6 * (E \ univ.filter fun c : Fin 6 => w c = 8).card ≤ ∑ c ∈ E \ univ.filter (fun c : Fin 6 => w c = 8), w c := by
      calc 6 * (E \ univ.filter fun c : Fin 6 => w c = 8).card
          = ∑ _c ∈ E \ univ.filter (fun c : Fin 6 => w c = 8), 6 := by rw [sum_const, smul_eq_mul]; omega
        _ ≤ _ := sum_le_sum fun c hc => hw_gt4 c (mem_erase.mp (mem_sdiff.mp hc).1).1
    have hsd := card_sdiff_of_subset hsub8
    have := hw_ge3 5; omega
  have hneed_le : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin 6 => 1 ≤ avail v c).card := fun v hvP => by
    have hinS := inS_card_eq_d3_add_d4 L L3 rfl hb4 c3 hc3 S hS_def v
    rcases htypes v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · have hvs := hs00 v hvP h12
      have hsub : (univ : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c _ => by
        have hvS : v ∉ S c := fun h => by
          have := (card_pos (s := univ.filter fun x : Fin 6 => v ∈ S x)).mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have h8c := hw_le8 c; rw [← hw_def c] at h1
        exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hle := card_le_card hsub; rw [card_univ, Fintype.card_fin] at hle
      dsimp only [need]; rw [if_pos hvs, h12]; omega
    · have hsub : (univ.filter fun c : Fin 6 => v ∉ S c) ⊆ univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c hc => by
        have h1 := avail_ge_d2_sub_w L hlin (S c) v (mem_filter.mp hc).2
        have h8c := hw_le8 c; rw [← hw_def c] at h1
        exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ S c)
      rw [card_univ, Fintype.card_fin] at hsp
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
    · have hsub : (univ.filter fun c : Fin 6 => v ∉ S c) ⊆ univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c hc => by
        have h1 := avail_ge_d2_sub_w L hlin (S c) v (mem_filter.mp hc).2
        have h8c := hw_le8 c; rw [← hw_def c] at h1
        exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ S c)
      rw [card_univ, Fintype.card_fin] at hsp
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
    · have hsub : ((univ.filter fun c : Fin 6 => v ∉ S c) \ (univ.filter fun c : Fin 6 => w c = 8)) ⊆
          univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c hc => by
        have hvS := (mem_filter.mp (mem_sdiff.mp hc).1).2
        have hne8 : w c ≠ 8 := fun h8c => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ c, h8c⟩)
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have h8c := hw_le8 c; rw [← hw_def c] at h1
        exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ S c)
      rw [card_univ, Fintype.card_fin] at hsp
      have hsd := card_sdiff_add_card_inter (univ.filter fun c : Fin 6 => v ∉ S c) (univ.filter fun c : Fin 6 => w c = 8)
      have hi : ((univ.filter fun c : Fin 6 => v ∉ S c) ∩ (univ.filter fun c : Fin 6 => w c = 8)).card ≤ 2 :=
        (card_le_card inter_subset_right).trans hw8_le2
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
  have hpick : ∀ v ∈ P, ∃ Cv : Finset (Fin 6), (∀ c ∈ Cv, 1 ≤ avail v c) ∧ Cv.card = need v := fun v hvP => by
    obtain ⟨Cv, hsub, hcard⟩ := exists_subset_card_eq (hneed_le v hvP)
    exact ⟨Cv, fun c hc => (mem_filter.mp (hsub hc)).2, hcard⟩
  let Cv : Fin 13 → Finset (Fin 6) := fun v => if hv : v ∈ P then (hpick v hv).choose else ∅
  let A : Fin 6 → Block13 := fun c => P.filter fun v => c ∈ Cv v
  refine ⟨A, fun c => filter_subset _ _, ?_, ?_, ?_⟩
  · intro c v hv
    obtain ⟨hvP, hcCv⟩ := mem_filter.mp hv
    dsimp only [Cv] at hcCv; rw [dif_pos hvP] at hcCv
    exact (hpick v hvP).choose_spec.1 c hcCv
  · intro v hvP
    have heq : (univ.filter fun c : Fin 6 => v ∈ A c) = (hpick v hvP).choose := by
      ext c; simp [A, Cv, hvP]
    rw [heq]; exact (hpick v hvP).choose_spec.2
  · intro c
    have h8 := hw_le8 c
    have hcap4 : 4 ≤ cap c := by dsimp only [cap]; omega
    exact (card_le_card (filter_subset _ P)).trans (hP_le4.trans hcap4)


private structure Ctx6 where
  L : Finset Block13
  L3 : Finset Block13
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hW12 : 12 ≤ (L3.biUnion id).card
  hL3_eq11 : L3.card = 11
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
  hsum_b : ∑ c : Fin 6, b c = 6
  hw_ge3 : ∀ c, 3 ≤ w c
  hw_le13 : ∀ c, w c ≤ 13
  hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty
  hlight_one : ∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1
  hm_le3_of_w3 : ∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3
  s : Fin 13
  hsP : s ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  hs00 : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 → v = s
  A : Fin 6 → Block13
  cA : ℕ
  cAv : ℕ
  fix_mask : Finset (Fin 6)
  hAsub : ∀ c, A c ⊆ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  hAval : ∀ c, ∀ v ∈ A c, 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  hAdeg : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    (univ.filter fun c : Fin 6 => v ∈ A c).card =
      if v = s then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 7
      else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6
  hAcap : ∀ c, (A c).card ≤ 2 * ((13 - w c) / 2)
  hswap : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → c₁ ∉ fix_mask → c₂ ∉ fix_mask →
    v ∈ A c₁ →
    1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card →
    v ∉ A c₂ →
    (A c₂).card + 1 ≤ 2 * ((13 - w c₂) / 2) →
    cA * ((A c₁).card : ℤ) - cA * ((A c₂).card + 1 : ℤ) ≤
      cAv * ((((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₁)).card : ℤ) -
             (((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card : ℤ))

namespace Ctx6

variable (ctx : Ctx6)

private abbrev d2 (v : Fin 13) : ℕ := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card
private abbrev d3 (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev d4 (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev P : Block13 := univ.filter fun v : Fin 13 => 8 ≤ ctx.d2 v
private abbrev m (c : Fin 6) : ℕ := ctx.a c + ctx.b c
private abbrev cap (c : Fin 6) : ℕ := 2 * ((13 - ctx.w c) / 2)
private abbrev avail (v : Fin 13) (c : Fin 6) : ℕ :=
  ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card
private abbrev need (v : Fin 13) : ℕ := if v = ctx.s then ctx.d2 v - 7 else ctx.d2 v - 6
private abbrev degR (R : Finset (Fin 6)) (v : Fin 13) : ℕ := (R.filter fun c => v ∈ ctx.A c).card
private abbrev PR (R : Finset (Fin 6)) : Block13 := R.biUnion ctx.A
private abbrev Light : Finset (Fin 6) := univ.filter fun c : Fin 6 => ctx.w c ≤ 4
private abbrev Heavy : Finset (Fin 6) := univ.filter fun c : Fin 6 => 6 ≤ ctx.w c
private abbrev CanLast (R : Finset (Fin 6)) (c : Fin 6) : Prop :=
  ∀ b : ℕ, ((ctx.A c).filter fun v => ctx.avail v c < (R.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c').card + (b + 1)).card ≤ b

private lemma w_ne5 (c : Fin 6) : ctx.w c ≠ 5 := by
  have := ctx.hw_eq c; rcases Nat.eq_zero_or_pos (ctx.a c) with h0 | h1 <;> omega

private lemma m_ge1 (c : Fin 6) : 1 ≤ ctx.m c := by
  dsimp only [m]; have := ctx.hw_eq c; have := ctx.hw_ge3 c; omega

private lemma m_eq1_iff (c : Fin 6) : ctx.m c = 1 ↔ ctx.w c ≤ 4 := by
  dsimp only [m]; have := ctx.hw_eq c; have := ctx.hw_ge3 c
  constructor
  · intro h; omega
  · intro h; rcases Nat.eq_zero_or_pos (ctx.a c) with h0 | h1 <;> omega

private lemma m_ge2_iff (c : Fin 6) : 2 ≤ ctx.m c ↔ 6 ≤ ctx.w c := by
  have h1 := ctx.m_ge1 c; have h2 := ctx.m_eq1_iff c; have h5 := ctx.w_ne5 c; omega

private lemma sum_w : ∑ c : Fin 6, ctx.w c = 38 := by
  calc ∑ c : Fin 6, ctx.w c = ∑ c : Fin 6, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_eq c
    _ = 4 * ∑ c : Fin 6, ctx.a c + 3 * ∑ c : Fin 6, ctx.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 38 := by rw [ctx.hsum_a, ctx.hsum_b]

private lemma sum_m : ∑ c : Fin 6, ctx.m c = 11 := by
  rw [show (∑ c : Fin 6, ctx.m c) = (∑ c : Fin 6, ctx.a c) + ∑ c : Fin 6, ctx.b c from sum_add_distrib,
      ctx.hsum_a, ctx.hsum_b]

private lemma n3_eq6 : (ctx.L.filter fun b => b.card = 3).card = 6 := by
  let L4 := ctx.L.filter fun b => b.card = 4
  let L3_3 := ctx.L.filter fun b => b.card = 3
  have hu : ctx.L3 = L4 ∪ L3_3 := by
    rw [ctx.hL3_def]; ext x; simp only [L4, L3_3, mem_filter, mem_union]
    constructor
    · rintro ⟨hxL, hx3⟩; have := ctx.hb4 x hxL
      by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
    · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
  have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hc : ctx.L3.card = L4.card + L3_3.card := by rw [hu, card_union_of_disjoint hd]
  have h4 : L4.card = 5 := ctx.hn4
  change L3_3.card = 6
  have := ctx.hL3_eq11; omega

private lemma P_bounds :
    (univ.filter fun v : Fin 13 => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card ≤ 1 ∧
    3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
      (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 ∧
    (∀ v ∈ ctx.P, (ctx.d4 v = 0 ∧ ctx.d3 v = 0 ∧ ctx.d2 v = 12) ∨
                  (ctx.d4 v = 0 ∧ ctx.d3 v = 1 ∧ ctx.d2 v = 10) ∨
                  (ctx.d4 v = 1 ∧ ctx.d3 v = 0 ∧ ctx.d2 v = 9) ∨
                  (ctx.d4 v = 0 ∧ ctx.d3 v = 2 ∧ ctx.d2 v = 8)) ∧
    2 * (∑ v ∈ ctx.P, ctx.d2 v) + 36 ≤ ctx.P.card * (ctx.P.card - 1) + 96 ∧
    ctx.P.card ≤ 4 := by
  have h := P_counting_bounds_56 ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4
    (ctx.hL3_def ▸ ctx.hW12) (by rw [← ctx.hL3_def, ctx.hL3_eq11]; omega) (by rw [← ctx.hL3_def, ctx.hL3_eq11])
  dsimp only at h
  have hn6 := ctx.n3_eq6
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2.2 hn6⟩
  have hp := h.2.2.2.2.1; rw [hn6] at hp; exact hp

private lemma P_card_le4 : ctx.P.card ≤ 4 := ctx.P_bounds.2.2.2.2

private lemma not_mem_S_of_mem_A {c : Fin 6} {v : Fin 13} (hv : v ∈ ctx.A c) : v ∉ ctx.S c :=
  not_mem_S_of_avail_pos ctx.L (ctx.S c) v (ctx.hAval c v hv)

private lemma avail_ge_sub (v : Fin 13) (c : Fin 6) (hvS : v ∉ ctx.S c) :
    ctx.d2 v ≤ ctx.avail v c + ctx.w c := by
  have h := avail_ge_d2_sub_w ctx.L ctx.hlin (ctx.S c) v hvS
  rw [← ctx.hw_def c] at h; exact h

private lemma avail_le_12_sub (v : Fin 13) (c : Fin 6) (hvS : v ∉ ctx.S c) :
    ctx.avail v c + ctx.w c ≤ 12 := by
  have h := avail_le_sub_w ctx.L ctx.hlin v (ctx.S c) hvS
  have h12 : ctx.w c ≤ 12 := by
    have : ctx.S c ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvS (h ▸ hu), mem_univ u⟩
    have := (card_le_card this).trans (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
    rw [ctx.hw_def c]; exact this
  rw [← ctx.hw_def c] at h; dsimp only [avail]; omega

private lemma w_le11_of_A_ne {c : Fin 6} (hne : (ctx.A c).Nonempty) : ctx.w c ≤ 11 := by
  obtain ⟨v, hv⟩ := hne
  have h1 : 1 ≤ ctx.avail v c := ctx.hAval c v hv
  have h2 := ctx.avail_le_12_sub v c (ctx.not_mem_S_of_mem_A hv); omega

private lemma avail_add_avail (v : Fin 13) {c₁ c₂ : Fin 6} (hne : c₁ ≠ c₂)
    (hv1 : v ∉ ctx.S c₁) (hv2 : v ∉ ctx.S c₂) :
    ctx.d2 v ≤ ctx.avail v c₁ + ctx.avail v c₂ + ctx.m c₁ * ctx.m c₂ :=
  avail_add_avail_ge ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.hb4 ctx.c3 ctx.S ctx.hS_def
    ctx.a ctx.b ctx.ha_def ctx.hb_def v c₁ c₂ hne hv1 hv2

private lemma inS_card (v : Fin 13) :
    (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card = ctx.d4 v + ctx.d3 v :=
  inS_card_eq_d3_add_d4 ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 ctx.hc3 ctx.S ctx.hS_def v

private lemma sum_Ac_eq_sum_need : ∑ c : Fin 6, (ctx.A c).card = ∑ v ∈ ctx.P, ctx.need v := by
  trans ∑ c : Fin 6, ∑ v ∈ ctx.P, if v ∈ ctx.A c then 1 else 0
  · refine sum_congr rfl fun c _ => ?_
    rw [sum_boole, Nat.cast_id]
    congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => ⟨mem_filter.mp (ctx.hAsub c h), h⟩, fun h => h.2⟩
  · rw [sum_comm]; refine sum_congr rfl fun v hv => ?_
    rw [sum_boole, Nat.cast_id]; exact ctx.hAdeg v hv

private lemma degR_le_need (R : Finset (Fin 6)) {v : Fin 13} (hvP : v ∈ ctx.P) :
    ctx.degR R v ≤ ctx.need v := by
  dsimp only [degR, need]; rw [← ctx.hAdeg v hvP]
  exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩

private lemma degR_pos_of_mem_A {R : Finset (Fin 6)} {c : Fin 6} {v : Fin 13}
    (hcR : c ∈ R) (hvA : v ∈ ctx.A c) : 1 ≤ ctx.degR R v :=
  card_pos.mpr ⟨c, mem_filter.mpr ⟨hcR, hvA⟩⟩

private lemma degR_erase_eq {R : Finset (Fin 6)} {c : Fin 6} {v : Fin 13}
    (hcR : c ∈ R) (hvA : v ∈ ctx.A c) :
    (R.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c').card + 1 = ctx.degR R v := by
  have heq : (R.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c') = (R.filter fun c' => v ∈ ctx.A c').erase c := by
    ext c'; simp only [mem_filter, mem_erase]; tauto
  have hmem : c ∈ R.filter fun c' => v ∈ ctx.A c' := mem_filter.mpr ⟨hcR, hvA⟩
  rw [heq, card_erase_of_mem hmem]
  have hpos : 1 ≤ ctx.degR R v := ctx.degR_pos_of_mem_A hcR hvA
  dsimp only [degR] at hpos ⊢; omega

private lemma stuck_witness {R : Finset (Fin 6)} {c : Fin 6}
    (hcR : c ∈ R) (hstuck : ¬ ctx.CanLast R c) :
    ∃ b : ℕ, b < (ctx.A c).card ∧
      b + 1 ≤ ((ctx.A c).filter fun v => ctx.avail v c + 1 ≤ ctx.degR R v + b).card := by
  dsimp only [CanLast] at hstuck; push Not at hstuck
  obtain ⟨b, hb⟩ := hstuck
  have heq : ((ctx.A c).filter fun v => ctx.avail v c < (R.filter fun c' => c' ≠ c ∧ v ∈ ctx.A c').card + (b + 1)) =
      ((ctx.A c).filter fun v => ctx.avail v c + 1 ≤ ctx.degR R v + b) := by
    ext v; simp only [mem_filter]
    constructor
    · rintro ⟨hv, hlt⟩; have := ctx.degR_erase_eq hcR hv; exact ⟨hv, by omega⟩
    · rintro ⟨hv, hle⟩; have := ctx.degR_erase_eq hcR hv; exact ⟨hv, by omega⟩
  rw [heq] at hb
  have hle : ((ctx.A c).filter fun v => ctx.avail v c + 1 ≤ ctx.degR R v + b).card ≤ (ctx.A c).card :=
    card_le_card (filter_subset _ _)
  exact ⟨b, by omega, by omega⟩

private lemma A_nonempty_of_stuck {R : Finset (Fin 6)} {c : Fin 6}
    (hcR : c ∈ R) (hstuck : ¬ ctx.CanLast R c) : (ctx.A c).Nonempty := by
  obtain ⟨b, hb, _⟩ := ctx.stuck_witness hcR hstuck; exact card_pos.mp (by omega)

private lemma no_light_in_R {R : Finset (Fin 6)}
    (hstuck : ∀ c ∈ R, ¬ ctx.CanLast R c) : ∀ c ∈ R, 6 ≤ ctx.w c := by
  intro c hcR
  by_contra hlt
  have hwc4 : ctx.w c ≤ 4 := by have := ctx.w_ne5 c; omega
  obtain ⟨b, hb_lt, hb_ge⟩ := ctx.stuck_witness hcR (hstuck c hcR)
  let B := (ctx.A c).filter fun v => ctx.avail v c + 1 ≤ ctx.degR R v + b
  have hB_le : B.card ≤ 4 := (card_le_card ((filter_subset _ _).trans (ctx.hAsub c))).trans ctx.P_card_le4
  have hb_ge3 : 3 ≤ b := by
    have hBpos : 0 < B.card := by change b + 1 ≤ B.card at hb_ge; omega
    obtain ⟨v, hv⟩ := card_pos.mp hBpos
    have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
    have hvP := ctx.hAsub c hvA
    have h8 : 8 ≤ ctx.d2 v := (mem_filter.mp hvP).2
    have hav := ctx.avail_ge_sub v c (ctx.not_mem_S_of_mem_A hvA)
    have hdeg := ctx.degR_le_need R hvP
    dsimp only [need] at hdeg; split_ifs at hdeg <;> omega
  have hb_eq3 : b = 3 := by change b + 1 ≤ B.card at hb_ge; omega
  have hs_notB : ctx.s ∉ B := fun hsB => by
    have hsA := (mem_filter.mp hsB).1; have hle := (mem_filter.mp hsB).2
    have h8 : 8 ≤ ctx.d2 ctx.s := (mem_filter.mp ctx.hsP).2
    have hav := ctx.avail_ge_sub ctx.s c (ctx.not_mem_S_of_mem_A hsA)
    have hdeg := ctx.degR_le_need R ctx.hsP
    dsimp only [need] at hdeg; rw [if_pos rfl] at hdeg; omega
  have hB_sub : B ⊆ ctx.P.erase ctx.s := fun v hv =>
    mem_erase.mpr ⟨fun h => hs_notB (h ▸ hv), ctx.hAsub c (mem_filter.mp hv).1⟩
  have hP4 : ctx.P.card ≤ 4 := ctx.P_card_le4
  have hB_le3 : B.card ≤ 3 := (card_le_card hB_sub).trans (by rw [card_erase_of_mem ctx.hsP]; dsimp only [P, d2] at hP4; omega)
  change b + 1 ≤ B.card at hb_ge; omega

private lemma stuck_uses_all_light {R : Finset (Fin 6)}
    (hcA : ctx.cA = 20) (hcAv : ctx.cAv = 21) (hfix : ctx.fix_mask = ∅)
    {c : Fin 6} {b : ℕ} (hb2 : b ≤ 2) (hb_lt : b < (ctx.A c).card)
    {v : Fin 13} (hvA : v ∈ ctx.A c) (hvb : ctx.avail v c + 1 ≤ ctx.degR R v + b)
    {cL : Fin 6} (hcL : ctx.w cL ≤ 4) (hvSL : v ∉ ctx.S cL) :
    v ∈ ctx.A cL := by
  by_contra hvnot
  have hvP := ctx.hAsub c hvA
  have hne : c ≠ cL := fun h => hvnot (h ▸ hvA)
  have havL : ctx.d2 v ≤ ctx.avail v cL + 4 := by have := ctx.avail_ge_sub v cL hvSL; omega
  have h8 : 8 ≤ ctx.d2 v := (mem_filter.mp hvP).2
  have hP4 : ctx.P.card ≤ 4 := ctx.P_card_le4
  have hAcL3 : (ctx.A cL).card ≤ 3 := by
    have hsub : ctx.A cL ⊆ ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), ctx.hAsub cL hu⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP]; dsimp only [P, d2] at hP4; omega)
  have hroom : (ctx.A cL).card + 1 ≤ ctx.cap cL := by dsimp only [cap]; omega
  have hsw := ctx.hswap v hvP c cL hne (by simp [hfix]) (by simp [hfix]) hvA (by dsimp only [avail, d2] at havL h8 ⊢; omega) hvnot hroom
  have hdeg := ctx.degR_le_need R hvP
  dsimp only [need, avail, d2] at hdeg havL hvb h8 ⊢
  rw [hcA, hcAv] at hsw
  split_ifs at hdeg <;> omega

private lemma avail_ge2_of_d2_9_a2 {v : Fin 13} (hvP : v ∈ ctx.P) (hd9 : ctx.d2 v = 9)
    {c : Fin 6} (ha2 : ctx.a c = 2) (hw8 : ctx.w c = 8) (hvS : v ∉ ctx.S c) :
    2 ≤ ctx.avail v c := by
  have hb := ctx.P_bounds
  have hd4_1 : ctx.d4 v = 1 := by
    rcases hb.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ <;> omega
  obtain ⟨B, hBf⟩ := card_pos.mp (by omega : 0 < ctx.d4 v)
  obtain ⟨hBL, hB4, hvB⟩ := mem_filter.mp hBf
  let B' : ↑ctx.L3 := ⟨B, ctx.hL3_def ▸ mem_filter.mpr ⟨hBL, by omega⟩⟩
  have hbon := avail_ge_exact_bonus ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.hno3 ctx.c3 ctx.hc3 ctx.S ctx.hS_def
    ctx.a ctx.b ctx.ha_def ctx.hb_def
    (fun c₁ c₂ A h1 h2 => ctx.hw2_inter c₁ c₂ A h1 (by rw [ctx.hw_def c₁, ctx.hw_def c₂]; exact h2))
    (fun c' hc' => ctx.hlight_one c' (by rw [ctx.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (ctx.S c').card = ctx.w c' := fun c' => (ctx.hw_def c').symm
  simp_rw [hrew] at hbon
  by_cases hwB4 : ctx.w (ctx.c3 B') = 4
  · have hin4 : 1 ≤ (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ ctx.w (ctx.c3 A) = 4).card :=
      card_pos.mpr ⟨B', mem_filter.mpr ⟨mem_attach _ _, hvB, hB4, hwB4⟩⟩
    have hbf : 1 ≤ min 3 (max ((if 9 ≤ ctx.w c then ctx.a c else 0) + (if 8 ≤ ctx.w c then ctx.b c else 0)) (if ctx.a c = 2 then 1 else 0)) := by
      rw [if_pos ha2]; omega
    have hmul : 1 ≤ (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ ctx.w (ctx.c3 A) = 4).card *
        min 3 (max ((if 9 ≤ ctx.w c then ctx.a c else 0) + (if 8 ≤ ctx.w c then ctx.b c else 0)) (if ctx.a c = 2 then 1 else 0)) :=
      calc 1 = 1 * 1 := by norm_num
        _ ≤ _ := Nat.mul_le_mul hin4 hbf
    dsimp only [avail, d2] at hd9 ⊢; omega
  · have hwB5 : 5 ≤ ctx.w (ctx.c3 B') := by
      have haB : 1 ≤ ctx.a (ctx.c3 B') := by
        rw [ctx.ha_def]; exact card_pos.mpr ⟨B', mem_filter.mpr ⟨mem_attach _ _, rfl, hB4⟩⟩
      have := ctx.hw_eq (ctx.c3 B'); omega
    have hge5 : 1 ≤ (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ 5 ≤ ctx.w (ctx.c3 A)).card :=
      card_pos.mpr ⟨B', mem_filter.mpr ⟨mem_attach _ _, hvB, hB4, hwB5⟩⟩
    simp only [ha2, ↓reduceIte] at hbon; dsimp only [avail, d2] at hd9 ⊢; omega

private lemma w_eq3_of_mem_S_light_d4_0 {v : Fin 13} (hd4 : ctx.d4 v = 0)
    {cL : Fin 6} (hw4 : ctx.w cL ≤ 4) (hvS : v ∈ ctx.S cL) : ctx.w cL = 3 := by
  rw [ctx.hS_def cL, mem_biUnion] at hvS
  obtain ⟨A0, hA0f, hvA0⟩ := hvS
  obtain ⟨hA0L, hA03⟩ := mem_L3_filter ctx.hL3_def A0
  have h4 := ctx.hb4 A0.1 hA0L
  have hA0_3 : A0.1.card = 3 := by
    by_contra hne3
    have : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
    omega
  have hb1 : 1 ≤ ctx.b cL := by
    rw [ctx.hb_def cL]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_3⟩⟩
  have := ctx.hw_eq cL; omega

private lemma w_eq4_of_mem_S_light_d3_0 {v : Fin 13} (hd3 : ctx.d3 v = 0)
    {cL : Fin 6} (hw4 : ctx.w cL ≤ 4) (hvS : v ∈ ctx.S cL) : ctx.w cL = 4 := by
  rw [ctx.hS_def cL, mem_biUnion] at hvS
  obtain ⟨A0, hA0f, hvA0⟩ := hvS
  obtain ⟨hA0L, hA03⟩ := mem_L3_filter ctx.hL3_def A0
  have h4 := ctx.hb4 A0.1 hA0L
  have hA0_4 : A0.1.card = 4 := by
    by_contra hne4
    have : 1 ≤ ctx.d3 v := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
    omega
  have ha1 : 1 ≤ ctx.a cL := by
    rw [ctx.ha_def cL]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_4⟩⟩
  have := ctx.hw_eq cL; omega

private lemma avail_ge2_of_d2_ge9_w8 {v : Fin 13} (hvP : v ∈ ctx.P) (h9 : 9 ≤ ctx.d2 v)
    {c : Fin 6} (hw8 : ctx.w c ≤ 8) (hvS : v ∉ ctx.S c) : 2 ≤ ctx.avail v c := by
  by_cases h10 : 10 ≤ ctx.d2 v
  · have := ctx.avail_ge_sub v c hvS; omega
  · have hd9 : ctx.d2 v = 9 := by omega
    by_cases hw7 : ctx.w c ≤ 7
    · have := ctx.avail_ge_sub v c hvS; omega
    · have hw8e : ctx.w c = 8 := by omega
      have ha2 : ctx.a c = 2 := by have := ctx.hw_eq c; have := ctx.ha_le2 c; omega
      exact ctx.avail_ge2_of_d2_9_a2 hvP hd9 ha2 hw8e hvS

private lemma P4_profile (hP4 : ctx.P.card = 4) :
    (∑ v ∈ ctx.P, ctx.d2 v) ≤ 36 ∧
    (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 ∧
    (∀ v ∈ ctx.P, ctx.d2 v ≠ 12) ∧
    (ctx.P.filter fun v => ctx.d2 v = 10).card ≤ 1 := by
  have hPb := ctx.P_bounds
  have hsum36 : (∑ v ∈ ctx.P, ctx.d2 v) ≤ 36 := by
    have := hPb.2.2.2.1; rw [hP4] at this; omega
  have hw0_le2 : (ctx.P.filter fun v => ctx.d4 v = 0).card ≤ 2 := by
    have hsplit : (ctx.P.filter fun v => ctx.d4 v = 0).card +
        (ctx.P.filter fun v => ctx.d4 v = 1).card = ctx.P.card := by
      have hu : (ctx.P.filter fun v => ctx.d4 v = 0) ∪ (ctx.P.filter fun v => ctx.d4 v = 1) = ctx.P := by
        ext v; constructor
        · intro h; rcases mem_union.mp h with h1 | h2
          · exact (mem_filter.mp h1).1
          · exact (mem_filter.mp h2).1
        · intro hvP; rcases hPb.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h4⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h4⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hvP, h4⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h4⟩)
      have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0) (ctx.P.filter fun v => ctx.d4 v = 1) :=
        disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← card_union_of_disjoint hd, hu]
    have hsub0 : (ctx.P.filter fun v => ctx.d4 v = 0) ⊆ univ.filter fun v => ctx.d4 v = 0 :=
      fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    have hsub1 : (ctx.P.filter fun v => ctx.d4 v = 1) ⊆ univ.filter fun v => ctx.d4 v = 1 :=
      fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    have h0 := card_le_card hsub0; have h1 := card_le_card hsub1; have h9 := hPb.2.1
    omega
  have hno12 : ∀ v ∈ ctx.P, ctx.d2 v ≠ 12 := by
    intro v hvP h12
    have hsum_er : ∑ u ∈ ctx.P.erase v, ctx.d2 u ≤ 24 := by
      have := add_sum_erase ctx.P ctx.d2 hvP; omega
    have hall8 : ∀ u ∈ ctx.P.erase v, ctx.d2 u = 8 := by
      intro u hu
      have hle_er : (ctx.P.erase v).card = 3 := by rw [card_erase_of_mem hvP, hP4]
      have hge : ∑ w ∈ ctx.P.erase v, 8 ≤ ∑ w ∈ ctx.P.erase v, ctx.d2 w :=
        sum_le_sum fun w hw => (mem_filter.mp (mem_of_mem_erase hw)).2
      have hge' : ∑ w ∈ (ctx.P.erase v).erase u, 8 ≤ ∑ w ∈ (ctx.P.erase v).erase u, ctx.d2 w :=
        sum_le_sum fun w hw => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hw))).2
      rw [sum_const, smul_eq_mul, card_erase_of_mem hu, hle_er] at hge'
      have hadd := add_sum_erase (ctx.P.erase v) ctx.d2 hu
      have hu8 : 8 ≤ ctx.d2 u := (mem_filter.mp (mem_of_mem_erase hu)).2
      omega
    have hsub : ctx.P ⊆ ctx.P.filter fun u => ctx.d4 u = 0 := by
      intro u huP
      by_cases huv : u = v
      · subst huv; rcases hPb.2.2.1 u huP with ⟨h4, _, _⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact mem_filter.mpr ⟨huP, h4⟩
        · omega
        · omega
        · omega
      · have h8 := hall8 u (mem_erase.mpr ⟨huv, huP⟩)
        rcases hPb.2.2.1 u huP with ⟨_, _, h12'⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩
        · omega
        · omega
        · omega
        · exact mem_filter.mpr ⟨huP, h4⟩
    have := card_le_card hsub; omega
  have ht10 : (ctx.P.filter fun v => ctx.d2 v = 10).card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := one_lt_card.mp hgt
    have hu1P := (mem_filter.mp hu₁).1; have hd1 := (mem_filter.mp hu₁).2
    have hu2P := (mem_filter.mp hu₂).1; have hd2 := (mem_filter.mp hu₂).2
    let Q := (ctx.P.erase u₁).erase u₂
    have hQcard : Q.card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hu2P⟩), card_erase_of_mem hu1P, hP4]
    have hsumQ : ∑ w ∈ Q, ctx.d2 w ≤ 16 := by
      have h1 := add_sum_erase ctx.P ctx.d2 hu1P
      have h2 := add_sum_erase (ctx.P.erase u₁) ctx.d2 (mem_erase.mpr ⟨hne.symm, hu2P⟩)
      change ctx.d2 u₂ + ∑ w ∈ Q, ctx.d2 w = ∑ w ∈ ctx.P.erase u₁, ctx.d2 w at h2
      omega
    have hsub : ctx.P ⊆ ctx.P.filter fun w => ctx.d4 w = 0 := by
      intro w hwP
      by_cases hw1 : w = u₁
      · subst hw1; rcases hPb.2.2.1 w hwP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩ <;>
          first | exact mem_filter.mpr ⟨hwP, h4⟩ | omega
      · by_cases hw2 : w = u₂
        · subst hw2; rcases hPb.2.2.1 w hwP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩ <;>
            first | exact mem_filter.mpr ⟨hwP, h4⟩ | omega
        · have hwQ : w ∈ Q := mem_erase.mpr ⟨hw2, mem_erase.mpr ⟨hw1, hwP⟩⟩
          have hge' : ∑ x ∈ Q.erase w, 8 ≤ ∑ x ∈ Q.erase w, ctx.d2 x :=
            sum_le_sum fun x hx => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx)))).2
          rw [sum_const, smul_eq_mul, card_erase_of_mem hwQ, hQcard] at hge'
          have hadd := add_sum_erase Q ctx.d2 hwQ
          have hw8 : 8 ≤ ctx.d2 w := (mem_filter.mp hwP).2
          have hweq8 : ctx.d2 w = 8 := by omega
          rcases hPb.2.2.1 w hwP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩
          · omega
          · omega
          · omega
          · exact mem_filter.mpr ⟨hwP, h4⟩
    have := card_le_card hsub; omega
  exact ⟨hsum36, hw0_le2, hno12, ht10⟩

private structure Gen6Ctx where
  x : Ctx6
  hcA : x.cA = 20
  hcAv : x.cAv = 21
  hfix : x.fix_mask = ∅
  hsmax : ∀ v ∈ x.P, x.d2 v ≤ x.d2 x.s
  hnot_dc1 : ¬ (x.P.card = 4 ∧ x.w 0 ≤ 8 ∧ 6 ≤ x.w 4 ∧ x.w 5 = 4)
  hnot_dc2 : ¬ (x.P.card = 3 ∧ (∀ v ∈ x.P, 10 ≤ x.d2 v) ∧
    10 ≤ x.w 0 ∧ 9 ≤ x.w 1 ∧ 6 ≤ x.w 2 ∧ x.w 2 ≤ 7 ∧ x.w 3 ≤ 4)

namespace Gen6Ctx

variable (g : Gen6Ctx)

private lemma Light_Heavy_card : g.x.Heavy.card + g.x.Light.card = 6 := by
  have hd : Disjoint g.x.Heavy g.x.Light := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu : g.x.Heavy ∪ g.x.Light = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.x.w_ne5 c; omega
  rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

private lemma swap_nat {v : Fin 13} (hvP : v ∈ g.x.P) {c₁ c₂ : Fin 6}
    (hv1 : v ∈ g.x.A c₁) (hav2 : 1 ≤ g.x.avail v c₂) (hv2 : v ∉ g.x.A c₂)
    (hcap : (g.x.A c₂).card + 1 ≤ g.x.cap c₂) :
    20 * (g.x.A c₁).card + 21 * g.x.avail v c₂ ≤
      20 * ((g.x.A c₂).card + 1) + 21 * g.x.avail v c₁ := by
  have hne : c₁ ≠ c₂ := fun h => hv2 (h ▸ hv1)
  have hsw := g.x.hswap v hvP c₁ c₂ hne (by simp [g.hfix]) (by simp [g.hfix]) hv1 hav2 hv2 hcap
  rw [g.hcA, g.hcAv] at hsw
  dsimp only [Ctx6.avail] at ⊢; omega

private lemma Ac_le3_of_not_mem {v : Fin 13} (hvP : v ∈ g.x.P) {c : Fin 6} (hvnot : v ∉ g.x.A c) :
    (g.x.A c).card ≤ g.x.P.card - 1 := by
  have hsub : g.x.A c ⊆ g.x.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.x.hAsub c hu⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP])

private lemma Ac_eq_erase_of_card3 {v : Fin 13} (hvP : v ∈ g.x.P) {c : Fin 6}
    (hvnot : v ∉ g.x.A c) (h3 : 3 ≤ (g.x.A c).card) :
    g.x.P.card = 4 ∧ g.x.A c = g.x.P.erase v := by
  have hsub : g.x.A c ⊆ g.x.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.x.hAsub c hu⟩
  have hP4 : g.x.P.card ≤ 4 := g.x.P_card_le4
  have her : (g.x.P.erase v).card = g.x.P.card - 1 := card_erase_of_mem hvP
  have hle := card_le_card hsub
  have hPeq4 : g.x.P.card = 4 := by omega
  exact ⟨hPeq4, eq_of_subset_of_card_le hsub (by omega)⟩

private lemma uses_light_of_avail_le_Ac {c cL : Fin 6} {v : Fin 13}
    (hvA : v ∈ g.x.A c) (hAc3 : (g.x.A c).card ≤ 3) (hav : g.x.avail v c ≤ (g.x.A c).card)
    (hcL : g.x.w cL ≤ 4) (hvSL : v ∉ g.x.S cL) :
    v ∈ g.x.A cL := by
  by_contra hvnot
  have hvP := g.x.hAsub c hvA
  have h8 : 8 ≤ g.x.d2 v := (mem_filter.mp hvP).2
  have havL : 4 ≤ g.x.avail v cL := by have := g.x.avail_ge_sub v cL hvSL; omega
  have hP4 : g.x.P.card ≤ 4 := g.x.P_card_le4
  have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnot).trans (by omega)
  have hroom : (g.x.A cL).card + 1 ≤ g.x.cap cL := by dsimp only [Ctx6.cap]; omega
  have hsw := g.swap_nat hvP hvA (by omega) hvnot hroom
  omega

private lemma degR_add_light_le {R : Finset (Fin 6)} (hR : ∀ c ∈ R, 6 ≤ g.x.w c)
    {c : Fin 6} {b : ℕ} (hb2 : b ≤ 2) (hb_lt : b < (g.x.A c).card)
    {v : Fin 13} (hvA : v ∈ g.x.A c) (hvb : g.x.avail v c + 1 ≤ g.x.degR R v + b) :
    g.x.degR R v + g.x.Light.card ≤ g.x.need v + (g.x.Light.filter fun cL => v ∈ g.x.S cL).card := by
  have hvP := g.x.hAsub c hvA
  have hLuse : g.x.Light.filter (fun cL => v ∉ g.x.S cL) ⊆ univ.filter (fun c' : Fin 6 => v ∈ g.x.A c') := by
    intro cL hcL
    have hcLw := (mem_filter.mp (mem_filter.mp hcL).1).2
    have hvSL := (mem_filter.mp hcL).2
    exact mem_filter.mpr ⟨mem_univ _, g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix hb2 hb_lt hvA hvb hcLw hvSL⟩
  have hRuse : R.filter (fun c' => v ∈ g.x.A c') ⊆ univ.filter (fun c' : Fin 6 => v ∈ g.x.A c') :=
    fun c' hc' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc').2⟩
  have hdisj : Disjoint (R.filter fun c' => v ∈ g.x.A c') (g.x.Light.filter fun cL => v ∉ g.x.S cL) :=
    disjoint_left.mpr fun c' h1 h2 => by
      have := hR c' (mem_filter.mp h1).1
      have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
  have hcard : (R.filter fun c' => v ∈ g.x.A c').card + (g.x.Light.filter fun cL => v ∉ g.x.S cL).card ≤
      g.x.need v := by
    rw [← card_union_of_disjoint hdisj]
    have hdeg := g.x.hAdeg v hvP; change (univ.filter fun c : Fin 6 => v ∈ g.x.A c).card = g.x.need v at hdeg
    rw [← hdeg]
    exact card_le_card (union_subset hRuse hLuse)
  have hsplit := card_filter_add_card_filter_not (s := g.x.Light) (p := fun cL => v ∈ g.x.S cL)
  dsimp only [Ctx6.degR] at ⊢; omega

private lemma avail_ge_w3_multi {v : Fin 13} (hd4_0 : g.x.d4 v = 0)
    {c : Fin 6} (hw7 : 7 ≤ g.x.w c) (hvS : v ∉ g.x.S c) :
    g.x.d2 v + (g.x.Light.filter fun cL => v ∈ g.x.S cL).card * (if 8 ≤ g.x.w c then 2 else 1) ≤
      g.x.avail v c + g.x.w c := by
  have hbon := avail_ge_exact_bonus g.x.L g.x.L3 g.x.hL3_def g.x.hlin g.x.hno3 g.x.c3 g.x.hc3
    g.x.S g.x.hS_def g.x.a g.x.b g.x.ha_def g.x.hb_def
    (fun c₁ c₂ A h1 h2 => g.x.hw2_inter c₁ c₂ A h1 (by rw [g.x.hw_def c₁, g.x.hw_def c₂]; exact h2))
    (fun c' hc' => g.x.hlight_one c' (by rw [g.x.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (g.x.S c').card = g.x.w c' := fun c' => (g.x.hw_def c').symm
  simp_rw [hrew] at hbon
  have hwe := g.x.hw_eq c; have ha2 := g.x.ha_le2 c
  have hbf : (if 8 ≤ g.x.w c then 2 else 1) ≤
      min 2 ((if 8 ≤ g.x.w c then g.x.a c else 0) + (if 7 ≤ g.x.w c then g.x.b c else 0)) := by
    rw [if_pos hw7]; split_ifs with h8 <;> omega
  have hc3_le : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card ≤
      (g.x.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.x.w (g.x.c3 A) = 3).card := by
    have hex : ∀ cL ∈ g.x.Light.filter (fun cL => v ∈ g.x.S cL),
        ∃ A ∈ g.x.L3.attach.filter (fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.x.w (g.x.c3 A) = 3), g.x.c3 A = cL := by
      intro cL hcL
      have hcLw := (mem_filter.mp (mem_filter.mp hcL).1).2
      have hvSL := (mem_filter.mp hcL).2
      have hw3 := g.x.w_eq3_of_mem_S_light_d4_0 hd4_0 hcLw hvSL
      rw [g.x.hS_def cL, mem_biUnion] at hvSL
      obtain ⟨A, hAf, hvA⟩ := hvSL
      have hc3A := (mem_filter.mp hAf).2
      obtain ⟨X, hX⟩ := card_eq_one.mp (g.x.hlight_one cL (by omega))
      have hAX : A = X := mem_singleton.mp (hX ▸ hAf)
      have hSA : g.x.S cL = A.1 := by rw [g.x.hS_def cL, hX, singleton_biUnion, hAX]
      have hA3 : A.1.card = 3 := by rw [← hSA, ← g.x.hw_def cL, hw3]
      exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA, hA3, hc3A.symm ▸ hw3⟩, hc3A⟩
    choose f hf1 hf2 using fun (x : ↑(g.x.Light.filter fun cL => v ∈ g.x.S cL)) => hex x.1 x.2
    have hfinj : Function.Injective f := fun x y h => Subtype.ext ((hf2 x).symm.trans (congrArg g.x.c3 h |>.trans (hf2 y)))
    calc _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := card_le_card fun A hA => by obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact hf1 x
  have hmul := Nat.mul_le_mul hc3_le hbf
  dsimp only [Ctx6.avail, Ctx6.d2] at ⊢; omega

private lemma sum_m_Heavy : (∑ c ∈ g.x.Heavy, g.x.m c) + g.x.Light.card = 11 := by
  have hd : Disjoint g.x.Heavy g.x.Light := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu : g.x.Heavy ∪ g.x.Light = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.x.w_ne5 c; omega
  have hL : ∑ c ∈ g.x.Light, g.x.m c = g.x.Light.card := by
    calc _ = ∑ _c ∈ g.x.Light, 1 := sum_congr rfl fun c hc => (g.x.m_eq1_iff c).mpr (mem_filter.mp hc).2
      _ = _ := by simp
  have hsm := g.x.sum_m
  rw [← hu, sum_union hd, hL] at hsm; exact hsm

private lemma heavy_m2_of_Light1 (hL1 : g.x.Light.card = 1) {c : Fin 6} (hcH : 6 ≤ g.x.w c) :
    g.x.m c = 2 ∧ g.x.w c ≤ 8 ∧ 4 ≤ g.x.cap c := by
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  have hc_mem : c ∈ g.x.Heavy := mem_filter.mpr ⟨mem_univ c, hcH⟩
  have her : (g.x.Heavy.erase c).card = 4 := by rw [card_erase_of_mem hc_mem]; omega
  have hge : 8 ≤ ∑ c' ∈ g.x.Heavy.erase c, g.x.m c' := by
    calc 8 = ∑ _c' ∈ g.x.Heavy.erase c, 2 := by simp [her]
      _ ≤ _ := sum_le_sum fun c' hc' => (g.x.m_ge2_iff c').mpr (mem_filter.mp (mem_of_mem_erase hc')).2
  have hadd := add_sum_erase g.x.Heavy g.x.m hc_mem
  have hm2 : g.x.m c = 2 := by have := (g.x.m_ge2_iff c).mpr hcH; omega
  have hw8 : g.x.w c ≤ 8 := by dsimp only [Ctx6.m] at hm2; have := g.x.hw_eq c; have := g.x.ha_le2 c; omega
  exact ⟨hm2, hw8, by dsimp only [Ctx6.cap]; omega⟩

private lemma avail_le_d2_add_m_sub_w {v : Fin 13} {c : Fin 6}
    (hd1 : g.x.d4 v + g.x.d3 v = 1) (hvnotS : v ∉ g.x.S c) :
    g.x.avail v c + g.x.w c ≤ g.x.d2 v + g.x.m c := by
  have hexB : ∃ B ∈ g.x.L3, v ∈ B := by
    have hpos : 0 < (g.x.L.filter fun b => b.card = 4 ∧ v ∈ b).card + (g.x.L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
      dsimp only [Ctx6.d4, Ctx6.d3] at hd1; omega
    by_cases h4 : 0 < (g.x.L.filter fun b => b.card = 4 ∧ v ∈ b).card
    · obtain ⟨B, hB⟩ := card_pos.mp h4
      exact ⟨B, g.x.hL3_def ▸ mem_filter.mpr ⟨(mem_filter.mp hB).1, by have := (mem_filter.mp hB).2.1; omega⟩, (mem_filter.mp hB).2.2⟩
    · obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < (g.x.L.filter fun b => b.card = 3 ∧ v ∈ b).card)
      exact ⟨B, g.x.hL3_def ▸ mem_filter.mpr ⟨(mem_filter.mp hB).1, by have := (mem_filter.mp hB).2.1; omega⟩, (mem_filter.mp hB).2.2⟩
  obtain ⟨B, hBL3, hvB⟩ := hexB
  have hBL : B ∈ g.x.L := (mem_filter.mp (g.x.hL3_def ▸ hBL3)).1
  have hBS_le : (B ∩ g.x.S c).card ≤ g.x.m c := by
    have hsub : B ∩ g.x.S c ⊆ (g.x.L3.attach.filter fun A => g.x.c3 A = c).biUnion fun A => B ∩ A.1 := by
      intro u hu
      obtain ⟨huB, huS⟩ := mem_inter.mp hu
      obtain ⟨A, hAf, huA⟩ := mem_biUnion.mp (g.x.hS_def c ▸ huS)
      exact mem_biUnion.mpr ⟨A, hAf, mem_inter.mpr ⟨huB, huA⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ A ∈ g.x.L3.attach.filter (fun A => g.x.c3 A = c), (B ∩ A.1).card ≤
        ∑ _A ∈ g.x.L3.attach.filter (fun A => g.x.c3 A = c), 1 :=
      sum_le_sum fun A hA => by
        have hne : B ≠ A.1 := fun heq => hvnotS (g.x.hS_def c ▸ mem_biUnion.mpr ⟨A, hA, heq ▸ hvB⟩)
        have hA_in : A.1 ∈ g.x.L.filter (fun b => 3 ≤ b.card) := by rw [← g.x.hL3_def]; exact A.2
        exact g.x.hlin B hBL A.1 (mem_filter.mp hA_in).1 hne
    rw [sum_const, smul_eq_mul, mul_one,
        color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c,
        ← g.x.ha_def c, ← g.x.hb_def c] at h2
    exact h1.trans h2
  have h2edge : ∀ u ∈ g.x.S c \ B, ∃ e ∈ g.x.L.filter (fun e => e.card = 2 ∧ v ∈ e), u ∈ e := fun u hu => by
    have huS := (mem_sdiff.mp hu).1; have huB := (mem_sdiff.mp hu).2
    have huv : v ≠ u := fun h => huB (h ▸ hvB)
    obtain ⟨e, heL, hve, hue⟩ := g.x.hcov v u huv
    have he2 : e.card = 2 := by
      have hge2 := g.x.hsize e heL; have hle4 := g.x.hb4 e heL
      by_contra hne2
      have he3 : 3 ≤ e.card := by omega
      have heneB : e ≠ B := fun h => huB (h ▸ hue)
      have hB3 := (mem_filter.mp (g.x.hL3_def ▸ hBL3)).2
      have hB4 := g.x.hb4 B hBL
      have h2sub : ({e, B} : Finset Block13) ⊆ (g.x.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪
          (g.x.L.filter fun b => b.card = 3 ∧ v ∈ b) := fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · by_cases h4 : x.card = 4
          · exact mem_union_left _ (mem_filter.mpr ⟨heL, h4, hve⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨heL, by omega, hve⟩)
        · by_cases h4 : x.card = 4
          · exact mem_union_left _ (mem_filter.mpr ⟨hBL, h4, hvB⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hBL, by omega, hvB⟩)
      have hle := (card_pair heneB).symm.trans_le ((card_le_card h2sub).trans (card_union_le _ _))
      dsimp only [Ctx6.d4, Ctx6.d3] at hd1; omega
    exact ⟨e, mem_filter.mpr ⟨heL, he2, hve⟩, hue⟩
  let E2 := g.x.L.filter fun e => e.card = 2 ∧ v ∈ e
  let Ehit := E2.filter fun e => ¬ Disjoint e (g.x.S c)
  have hf_ex : ∀ u : ↑(g.x.S c \ B), ∃ e ∈ Ehit, u.1 ∈ e := fun u => by
    obtain ⟨e, he2, hue⟩ := h2edge u.1 u.2
    exact ⟨e, mem_filter.mpr ⟨he2, fun hd => disjoint_left.mp hd hue (mem_sdiff.mp u.2).1⟩, hue⟩
  let f : ↑(g.x.S c \ B) → Block13 := fun u => (hf_ex u).choose
  have hfinj : Function.Injective f := fun u₁ u₂ heq => by
    have he1 := (mem_filter.mp (hf_ex u₁).choose_spec.1).1
    have hu1e := (hf_ex u₁).choose_spec.2
    have hu2e : u₂.1 ∈ f u₁ := heq ▸ (hf_ex u₂).choose_spec.2
    have hve := (mem_filter.mp he1).2.2; have he2 := (mem_filter.mp he1).2.1
    have hv1 : v ≠ u₁.1 := fun h => (mem_sdiff.mp u₁.2).2 (h ▸ hvB)
    have hv2 : v ≠ u₂.1 := fun h => (mem_sdiff.mp u₂.2).2 (h ▸ hvB)
    by_contra hne
    have h12 : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
    have hsub3 : ({v, u₁.1, u₂.1} : Block13) ⊆ f u₁ := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({v, u₁.1, u₂.1} : Block13).card = 3 := by
      rw [card_insert_of_notMem (by simp [hv1, hv2]), card_pair h12]
    change (f u₁).card = 2 at he2
    have := h3.symm.trans_le (card_le_card hsub3); omega
  have hhit_ge : (g.x.S c \ B).card ≤ Ehit.card := by
    calc (g.x.S c \ B).card = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ Ehit.card := card_le_card fun e he => by obtain ⟨u, _, rfl⟩ := mem_image.mp he; exact (hf_ex u).choose_spec.1
  have hsp_S := card_sdiff_add_card_inter (g.x.S c) B
  rw [inter_comm] at hsp_S
  have hsp_E := card_filter_add_card_filter_not (s := E2) (p := fun e => Disjoint e (g.x.S c))
  rw [g.x.hw_def c]
  change (g.x.S c \ B).card ≤ (E2.filter fun e => ¬ Disjoint e (g.x.S c)).card at hhit_ge
  change (E2.filter fun e => Disjoint e (g.x.S c)).card + (g.x.S c).card ≤ E2.card + g.x.m c
  omega

private lemma pr3_contra_L1_P4 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    (hPR3 : 3 ≤ (g.x.PR R).card) (hL1 : g.x.Light.card = 1) (hP4 : g.x.P.card = 4) : False := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hR_subH : R ⊆ g.x.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  have hHL := g.Light_Heavy_card
  have hH_card : g.x.Heavy.card = 5 := by omega
  have hLeq5 : g.x.Light = {5} := by
    have h5L : (5 : Fin 6) ∈ g.x.Light := by
      obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < g.x.Light.card)
      exact mem_filter.mpr ⟨mem_univ 5, (g.x.hw_sort cL 5 (Fin.le_last cL)).trans (mem_filter.mp hcL).2⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr h5L) (by rw [card_singleton]; omega)).symm
  have h5L : (5 : Fin 6) ∈ g.x.Light := hLeq5 ▸ mem_singleton_self 5
  have hHeq : g.x.Heavy = univ.erase 5 := by
    ext c; simp only [Ctx6.Heavy, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h6 heq; subst heq; have := (mem_filter.mp h5L).2; omega
    · intro hne5; have hnotL : c ∉ g.x.Light := fun h => hne5 (mem_singleton.mp (hLeq5 ▸ h))
      have hgt4 : ¬ g.x.w c ≤ 4 := fun h => hnotL (mem_filter.mpr ⟨mem_univ c, h⟩)
      have := g.x.w_ne5 c; omega
  have hH_m2 : ∀ c ∈ g.x.Heavy, g.x.m c = 2 ∧ g.x.w c ≤ 8 ∧ 4 ≤ g.x.cap c := fun c hc =>
    g.heavy_m2_of_Light1 hL1 (mem_filter.mp hc).2
  have hw0_8 : g.x.w 0 ≤ 8 := (hH_m2 0 (by rw [hHeq]; exact mem_erase.mpr ⟨by decide, mem_univ 0⟩)).2.1
  have h4H : (4 : Fin 6) ∈ g.x.Heavy := by rw [hHeq]; exact mem_erase.mpr ⟨by decide, mem_univ 4⟩
  have hw4_6 : 6 ≤ g.x.w 4 := (mem_filter.mp h4H).2
  have hw5_3 : g.x.w 5 = 3 := by
    have h3 := g.x.hw_ge3 5; have h4 := (mem_filter.mp h5L).2
    have hne4 : g.x.w 5 ≠ 4 := fun h => g.hnot_dc1 ⟨hP4, hw0_8, hw4_6, h⟩; omega
  have ⟨hsum36, hw0_le2, hno12, ht10⟩ := g.x.P4_profile hP4
  have hs_ge9 : 9 ≤ g.x.d2 g.x.s := by
    have hsp := card_filter_add_card_filter_not (s := g.x.P) (p := fun u => g.x.d4 u = 0)
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.x.P.filter fun u => ¬ g.x.d4 u = 0).card)
    have huP := (mem_filter.mp hu).1; have hne0 := (mem_filter.mp hu).2
    have hu9 : g.x.d2 u = 9 := by
      rcases g.x.P_bounds.2.2.1 u huP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;>
        first | exact absurd h4 hne0 | exact h9
    exact hu9 ▸ g.hsmax u huP
  have hs_le10 : g.x.d2 g.x.s ≤ 10 := by
    have := hno12 g.x.s g.x.hsP
    rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  have hd10_eq_s : ∀ v ∈ g.x.P, g.x.d2 v = 10 → v = g.x.s := fun v hvP h10 => by
    by_contra hne
    have hs10 : g.x.d2 g.x.s = 10 := by have := h10 ▸ g.hsmax v hvP; omega
    have hsub : ({v, g.x.s} : Block13) ⊆ g.x.P.filter fun x => g.x.d2 x = 10 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hvP, h10⟩
      · exact mem_filter.mpr ⟨g.x.hsP, hs10⟩
    have := (card_pair hne).symm.trans_le (card_le_card hsub); omega
  have hd9_notS5 : ∀ v ∈ g.x.P, g.x.d2 v = 9 → v ∉ g.x.S 5 := fun v hvP h9 hvS5 => by
    have hd3_0 : g.x.d3 v = 0 := by
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h3, _⟩ | ⟨_, _, h⟩ <;> omega
    have hw4 := g.x.w_eq4_of_mem_S_light_d3_0 hd3_0 (mem_filter.mp h5L).2 hvS5; omega
  have h10_inS5_av4 : ∀ v ∈ g.x.P, g.x.d2 v = 10 → v ∈ g.x.S 5 → ∀ c ∈ g.x.Heavy, v ∉ g.x.S c → 4 ≤ g.x.avail v c :=
    fun v hvP h10 hvS5 c hcH hvnotS => by
      have hd4_0 : g.x.d4 v = 0 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
      by_cases hw6 : g.x.w c ≤ 6
      · have := g.x.avail_ge_sub v c hvnotS; omega
      · have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvnotS
        have h1 : 1 ≤ (g.x.Light.filter fun cL => v ∈ g.x.S cL).card :=
          card_pos.mpr ⟨5, mem_filter.mpr ⟨h5L, hvS5⟩⟩
        have := (hH_m2 c hcH).2.1
        split_ifs at hb <;> omega
  have h8_inS5_av2 : ∀ v ∈ g.x.P, g.x.d2 v = 8 → v ∈ g.x.S 5 → ∀ c ∈ g.x.Heavy, v ∉ g.x.S c → 2 ≤ g.x.avail v c :=
    fun v hvP h8 hvS5 c hcH hvnotS => by
      have hd4_0 : g.x.d4 v = 0 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
      by_cases hw6 : g.x.w c ≤ 6
      · have := g.x.avail_ge_sub v c hvnotS; omega
      · have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvnotS
        have h1 : 1 ≤ (g.x.Light.filter fun cL => v ∈ g.x.S cL).card :=
          card_pos.mpr ⟨5, mem_filter.mpr ⟨h5L, hvS5⟩⟩
        have := (hH_m2 c hcH).2.1
        split_ifs at hb <;> omega
  have hd9_inA5 : ∀ c ∈ g.x.Heavy, 3 ≤ (g.x.A c).card → ∀ v ∈ g.x.A c, g.x.d2 v = 9 → v ∈ g.x.A 5 :=
    fun c hcH hAc3 v hvA h9 => by
      by_contra hnot5
      have hvP := g.x.hAsub c hvA; have hvnotS5 := hd9_notS5 v hvP h9
      have hav5 : 6 ≤ g.x.avail v 5 := by have := g.x.avail_ge_sub v 5 hvnotS5; omega
      have hd1 : g.x.d4 v + g.x.d3 v = 1 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
      have ⟨hmc, _, _⟩ := hH_m2 c hcH
      have hwc6 := (mem_filter.mp hcH).2
      have havc_le5 : g.x.avail v c ≤ 5 := by
        have := g.avail_le_d2_add_m_sub_w hd1 (g.x.not_mem_S_of_mem_A hvA); omega
      have hA5_le3 : (g.x.A 5).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot5).trans (by omega)
      have hcap5 : (g.x.A 5).card + 1 ≤ g.x.cap 5 := by dsimp only [Ctx6.cap]; omega
      have hsw := g.swap_nat hvP hvA (by omega) hnot5 hcap5; omega
  have hno_b0 : ∀ c ∈ R, ∀ v ∈ g.x.A c, ¬ (g.x.avail v c + 1 ≤ g.x.degR R v) := fun c hcR v hvA hlt => by
    have hvP := g.x.hAsub c hvA; have hvnotS := g.x.not_mem_S_of_mem_A hvA
    have hpos : 0 < (g.x.A c).card := card_pos.mpr ⟨v, hvA⟩
    have hdl := g.degR_add_light_le hR_heavy (b := 0) (by omega) hpos hvA (by omega); rw [hL1] at hdl
    have ⟨_, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hL_le1 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
    rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
    · exact hno12 v hvP h12
    · have hvs := hd10_eq_s v hvP h10
      by_cases hvS5 : v ∈ g.x.S 5
      · have hav4 := h10_inS5_av4 v hvP h10 hvS5 c (hR_subH hcR) hvnotS
        dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h10] at hdl; omega
      · have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by
          rw [hLeq5, filter_singleton, if_neg hvS5, card_empty]
        have hav2 : 2 ≤ g.x.avail v c := by have := g.x.avail_ge_sub v c hvnotS; omega
        dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h10, hL0] at hdl; omega
    · have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by
        rw [hLeq5, filter_singleton, if_neg (hd9_notS5 v hvP h9), card_empty]
      have hav2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS
      dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
    · have hnes : v ≠ g.x.s := fun h => by rw [h] at h8; omega
      by_cases hvS5 : v ∈ g.x.S 5
      · have hav2 := h8_inS5_av2 v hvP h8 hvS5 c (hR_subH hcR) hvnotS
        dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, h8] at hdl; omega
      · have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by
          rw [hLeq5, filter_singleton, if_neg hvS5, card_empty]
        have hav1 : 1 ≤ g.x.avail v c := g.x.hAval c v hvA
        dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, h8, hL0] at hdl; omega
  have hb1_props : ∀ c ∈ R, 2 ≤ ((g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 1).card →
      (g.x.A c).card = 2 ∧ g.x.d2 g.x.s = 9 ∧ ∀ v ∈ g.x.A c, g.x.d2 v = 8 ∧ v ∈ g.x.S 5 := by
    intro c hcR hge2
    let B1 := (g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 1
    change 2 ≤ B1.card at hge2
    have hAc_ge2 : 2 ≤ (g.x.A c).card := hge2.trans (card_le_card (filter_subset _ _))
    have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hB1_d8 : ∀ v ∈ B1, g.x.d2 v = 8 ∧ v ∈ g.x.S 5 ∧ g.x.avail v c = 2 := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
      have hvP := g.x.hAsub c hvA; have hvnotS := g.x.not_mem_S_of_mem_A hvA
      have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hvA hvb; rw [hL1] at hdl
      have hLuse : v ∉ g.x.S 5 → v ∈ g.x.A 5 := fun hvS5 =>
        g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hvA hvb (mem_filter.mp h5L).2 hvS5
      have hL_le1 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · exact False.elim (hno12 v hvP h12)
      · have hvs := hd10_eq_s v hvP h10
        by_cases hvS5 : v ∈ g.x.S 5
        · have hav4 := h10_inS5_av4 v hvP h10 hvS5 c (hR_subH hcR) hvnotS
          dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h10] at hdl; omega
        · have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by
            rw [hLeq5, filter_singleton, if_neg hvS5, card_empty]
          have hav2 : g.x.avail v c = 2 := by
            have := g.x.avail_ge_sub v c hvnotS
            dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h10, hL0] at hdl; omega
          have hAinH : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card ≤ 2 := by
            have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v ∈ g.x.A x := fun h => by
              have := (mem_filter.mp (mem_filter.mp h).1).2; omega
            have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v ∈ g.x.A x) ⊆ univ.filter fun x => v ∈ g.x.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse hvS5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
            have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
            rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos hvs, h10] at hle; omega
          have hSinH : (g.x.Heavy.filter fun x => v ∈ g.x.S x).card ≤ 1 := by
            have := g.x.inS_card v
            exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
          obtain ⟨c', hc's⟩ := card_pos.mp (by
            have hsub := union_subset (filter_subset (fun x => v ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v ∈ g.x.S x) g.x.Heavy)
            have hle := (card_union_le (g.x.Heavy.filter fun x => v ∈ g.x.A x) (g.x.Heavy.filter fun x => v ∈ g.x.S x)).trans (by omega : _ ≤ 3)
            rw [card_sdiff_of_subset hsub]; omega :
            0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v ∈ g.x.S x))).card)
          have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
          have hvnotA' : v ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
          have hvnotS' : v ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
          have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
          have hadd := g.x.avail_add_avail v (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hvA)) hvnotS hvnotS'; rw [hmc, hm', h10, hav2] at hadd
          have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
          have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); omega
      ·
        have hvnotS5 := hd9_notS5 v hvP h9
        have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by
          rw [hLeq5, filter_singleton, if_neg hvnotS5, card_empty]
        have hav2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS
        have hnes : v ≠ g.x.s := fun hvs => by dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h9, hL0] at hdl; omega
        have hav_eq2 : g.x.avail v c = 2 := by dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, h9, hL0] at hdl; omega
        have hAinH : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card ≤ 2 := by
          have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v ∈ g.x.A x) ⊆ univ.filter fun x => v ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse hvnotS5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
          have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hnes, h9] at hle; omega
        have hSinH : (g.x.Heavy.filter fun x => v ∈ g.x.S x).card ≤ 1 := by
          have := g.x.inS_card v
          exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
        obtain ⟨c₁', hc1's, c₂', hc2's, hne12'⟩ := one_lt_card.mp (by
          have hsub := union_subset (filter_subset (fun x => v ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v ∈ g.x.S x) g.x.Heavy)
          have hle := (card_union_le (g.x.Heavy.filter fun x => v ∈ g.x.A x) (g.x.Heavy.filter fun x => v ∈ g.x.S x)).trans (by omega : _ ≤ 3)
          rw [card_sdiff_of_subset hsub]; omega :
          1 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v ∈ g.x.S x))).card)
        have hfree_eq : ∀ c' ∈ g.x.Heavy \ ((g.x.Heavy.filter fun x => v ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v ∈ g.x.S x)),
            (g.x.A c).card = 2 ∧ g.x.A c' = g.x.P.erase v := fun c' hc's => by
          have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
          have hvnotA' : v ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
          have hvnotS' : v ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
          have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
          have hadd := g.x.avail_add_avail v (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hvA)) hvnotS hvnotS'; rw [hmc, hm', h9, hav_eq2] at hadd
          have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
          have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega)
          exact ⟨by omega, (g.Ac_eq_erase_of_card3 hvP hvnotA' (by omega)).2⟩
        have ⟨hAc_eq2, hAc1'_eq⟩ := hfree_eq c₁' hc1's
        have ⟨_, hAc2'_eq⟩ := hfree_eq c₂' hc2's
        have hB1_eq : B1 = g.x.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        obtain ⟨u, huB1⟩ := card_pos.mp (by rw [card_erase_of_mem hv]; omega : 0 < (B1.erase v).card)
        have huv := (mem_erase.mp huB1).1; have huB := (mem_erase.mp huB1).2
        have huA := (mem_filter.mp huB).1; have hub := (mem_filter.mp huB).2; have huP := g.x.hAsub c huA
        have huAc1' : u ∈ g.x.A c₁' := by rw [hAc1'_eq]; exact mem_erase.mpr ⟨huv, huP⟩
        have huAc2' : u ∈ g.x.A c₂' := by rw [hAc2'_eq]; exact mem_erase.mpr ⟨huv, huP⟩
        have hnec1 : c ≠ c₁' := fun h => (mem_sdiff.mp hc1's).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hc1's).1, h ▸ hvA⟩))
        have hnec2 : c ≠ c₂' := fun h => (mem_sdiff.mp hc2's).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hc2's).1, h ▸ hvA⟩))
        have h3u : 3 ≤ (g.x.Heavy.filter fun x => u ∈ g.x.A x).card := by
          calc 3 = ({c, c₁', c₂'} : Finset (Fin 6)).card := by
                rw [card_insert_of_notMem (by simp [hnec1, hnec2]), card_pair hne12']
            _ ≤ _ := card_le_card fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨hR_subH hcR, huA⟩
                · exact mem_filter.mpr ⟨(mem_sdiff.mp hc1's).1, huAc1'⟩
                · exact mem_filter.mpr ⟨(mem_sdiff.mp hc2's).1, huAc2'⟩
        by_cases huS5 : u ∈ g.x.S 5
        ·
          have hdu10 : g.x.d2 u = 10 := by
            have hdeg := g.x.hAdeg u huP; change (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card = g.x.need u at hdeg
            have hle3 : 3 ≤ g.x.need u := h3u.trans (by rw [← hdeg]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have := hno12 u huP
            rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
            · omega
            · exact h
            · exact absurd huS5 (hd9_notS5 u huP h)
            · dsimp only [Ctx6.need] at hle3; split_ifs at hle3 <;> omega
          have hus := hd10_eq_s u huP hdu10
          have hav4 := h10_inS5_av4 u huP hdu10 huS5 c (hR_subH hcR) (g.x.not_mem_S_of_mem_A huA)
          have hdl_u := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) huA hub; rw [hL1] at hdl_u
          have hLu : (g.x.Light.filter fun cL => u ∈ g.x.S cL).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
          dsimp only [Ctx6.need] at hdl_u; rw [if_pos hus, hdu10] at hdl_u; omega
        · have huA5 : u ∈ g.x.A 5 :=
            g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) huA hub (mem_filter.mp h5L).2 huS5
          have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => u ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => u ∈ g.x.A x) ⊆ univ.filter fun x => u ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, huA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
          have hdeg := g.x.hAdeg u huP; change (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card = g.x.need u at hdeg
          have hneed_le3 : g.x.need u ≤ 3 := by
            have := hno12 u huP
            rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
            · omega
            · have hus := hd10_eq_s u huP h; dsimp only [Ctx6.need]; rw [if_pos hus, h]
            · dsimp only [Ctx6.need]; split_ifs <;> omega
            · dsimp only [Ctx6.need]; split_ifs <;> omega
          omega
      ·
        have hnes : v ≠ g.x.s := fun h => by rw [h] at h8; omega
        by_cases hvS5 : v ∈ g.x.S 5
        · have hav2 := h8_inS5_av2 v hvP h8 hvS5 c (hR_subH hcR) hvnotS
          have hneed2 : g.x.need v = 2 := by dsimp only [Ctx6.need]; rw [if_neg hnes, h8]
          have hdeg_le := g.x.degR_le_need R hvP
          exact ⟨h8, hvS5, by omega⟩
        · exfalso
          have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by
            rw [hLeq5, filter_singleton, if_neg hvS5, card_empty]
          have hav1 : g.x.avail v c = 1 := by
            have hav1_pos : 1 ≤ g.x.avail v c := g.x.hAval c v hvA
            dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, h8, hL0] at hdl; omega
          have hAinH : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card ≤ 1 := by
            have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v ∈ g.x.A x := fun h => by
              have := (mem_filter.mp (mem_filter.mp h).1).2; omega
            have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v ∈ g.x.A x) ⊆ univ.filter fun x => v ∈ g.x.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse hvS5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
            have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
            rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hnes, h8] at hle; omega
          have hSinH : (g.x.Heavy.filter fun x => v ∈ g.x.S x).card ≤ 2 := by
            have := g.x.inS_card v
            exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
          obtain ⟨c', hc's⟩ := card_pos.mp (by
            have hsub := union_subset (filter_subset (fun x => v ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v ∈ g.x.S x) g.x.Heavy)
            have hle := (card_union_le (g.x.Heavy.filter fun x => v ∈ g.x.A x) (g.x.Heavy.filter fun x => v ∈ g.x.S x)).trans (by omega : _ ≤ 3)
            rw [card_sdiff_of_subset hsub]; omega :
            0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v ∈ g.x.S x))).card)
          have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
          have hvnotA' : v ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
          have hvnotS' : v ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
          have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
          have hadd := g.x.avail_add_avail v (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hvA)) hvnotS hvnotS'; rw [hmc, hm', h8, hav1] at hadd
          have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
          have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); omega
    obtain ⟨v₁, hv1B, v₂, hv2B, hv12⟩ := one_lt_card.mp (by omega : 1 < B1.card)
    have hv1A := (mem_filter.mp hv1B).1; have hv2A := (mem_filter.mp hv2B).1
    have hv1P := g.x.hAsub c hv1A; have hv2P := g.x.hAsub c hv2A
    have ⟨hv1_8, hv1S5, hv1_av2⟩ := hB1_d8 v₁ hv1B
    have ⟨hv2_8, hv2S5, _⟩ := hB1_d8 v₂ hv2B
    have hs_eq9 : g.x.d2 g.x.s = 9 := by
      by_contra hne9; have hs10 : g.x.d2 g.x.s = 10 := by omega
      have hs_d4 : g.x.d4 g.x.s = 0 := by
        rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
      have hv1_d4 : g.x.d4 v₁ = 0 := by
        rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
      have hv2_d4 : g.x.d4 v₂ = 0 := by
        rcases g.x.P_bounds.2.2.1 v₂ hv2P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
      have h1s : v₁ ≠ g.x.s := fun h => by rw [h] at hv1_8; omega
      have h2s : v₂ ≠ g.x.s := fun h => by rw [h] at hv2_8; omega
      have hsub : ({g.x.s, v₁, v₂} : Block13) ⊆ g.x.P.filter fun v => g.x.d4 v = 0 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨g.x.hsP, hs_d4⟩
        · exact mem_filter.mpr ⟨hv1P, hv1_d4⟩
        · exact mem_filter.mpr ⟨hv2P, hv2_d4⟩
      have h3 : ({g.x.s, v₁, v₂} : Block13).card = 3 := by
        rw [card_insert_of_notMem (by simp [h1s.symm, h2s.symm]), card_pair hv12]
      have := h3.symm.trans_le (card_le_card hsub); omega
    have hAc_eq2 : (g.x.A c).card = 2 := by
      by_contra hne2; have hAc3 : 3 ≤ (g.x.A c).card := by omega
      have h1s : v₁ ≠ g.x.s := fun h => by rw [h] at hv1_8; omega
      have h2s : v₂ ≠ g.x.s := fun h => by rw [h] at hv2_8; omega
      have hsumA_le9 : ∑ x : Fin 6, (g.x.A x).card ≤ 9 := by
        have hsum_eq : ∑ x : Fin 6, (g.x.A x).card = ∑ v ∈ g.x.P, g.x.need v := by
          calc ∑ x : Fin 6, (g.x.A x).card
              = ∑ x : Fin 6, ∑ v ∈ g.x.P, if v ∈ g.x.A x then 1 else 0 := by
                  refine sum_congr rfl fun x _ => ?_
                  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (g.x.hAsub x)]
            _ = ∑ v ∈ g.x.P, ∑ x : Fin 6, if v ∈ g.x.A x then 1 else 0 := sum_comm
            _ = ∑ v ∈ g.x.P, (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card := by
                  refine sum_congr rfl fun v _ => by rw [card_filter]
            _ = ∑ v ∈ g.x.P, g.x.need v := sum_congr rfl fun v hv => g.x.hAdeg v hv
        rw [hsum_eq]
        have h3sub : ({g.x.s, v₁, v₂} : Block13) ⊆ g.x.P := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact g.x.hsP
          · exact hv1P
          · exact hv2P
        have h3card : ({g.x.s, v₁, v₂} : Block13).card = 3 := by
          rw [card_insert_of_notMem (by simp [h1s.symm, h2s.symm]), card_pair hv12]
        have hsp := sum_sdiff h3sub (f := g.x.need)
        have hsum3 : ∑ v ∈ ({g.x.s, v₁, v₂} : Block13), g.x.need v = 6 := by
          rw [sum_insert (by simp [h1s.symm, h2s.symm]), sum_pair hv12]
          dsimp only [Ctx6.need]; rw [if_pos rfl, if_neg h1s, if_neg h2s, hs_eq9, hv1_8, hv2_8]; rfl
        have hrest : ∑ v ∈ g.x.P \ {g.x.s, v₁, v₂}, g.x.need v ≤ ∑ _v ∈ g.x.P \ {g.x.s, v₁, v₂}, 3 :=
          sum_le_sum fun v hv => by
            have hvP := (mem_sdiff.mp hv).1
            have hle9 := (g.hsmax v hvP).trans hs_eq9.le
            dsimp only [Ctx6.need]; split_ifs <;> omega
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset h3sub, hP4, h3card] at hrest
        omega
      have hdeg1_ge2 : 2 ≤ g.x.degR R v₁ := by have := (mem_filter.mp hv1B).2; omega
      obtain ⟨c₂, hc2f⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hv1A⟩)]; change 0 < g.x.degR R v₁ - 1; omega :
        0 < ((R.filter fun x => v₁ ∈ g.x.A x).erase c).card)
      have hc2_nec := (mem_erase.mp hc2f).1
      have hc2R := (mem_filter.mp (mem_erase.mp hc2f).2).1
      have hv1A2 := (mem_filter.mp (mem_erase.mp hc2f).2).2
      have hAc2_ge2 : 2 ≤ (g.x.A c₂).card := by
        obtain ⟨b2, hb2_lt, hb2_ge⟩ := g.x.stuck_witness hc2R (hstuck c₂ hc2R)
        by_cases h0 : b2 = 0
        · rw [h0] at hb2_ge
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c₂).filter fun w => g.x.avail w c₂ + 1 ≤ g.x.degR R w + 0).card)
          exact False.elim (hno_b0 c₂ hc2R w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega))
        · omega
      have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 2 := by
        have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
        have hle : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card :=
          card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg h1s, hv1_8] at hle; exact hle
      have hSinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x).card ≤ 1 := by
        have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₁ ∈ g.x.S x := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x) ⊆ univ.filter fun x => v₁ ∈ g.x.S x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hv1S5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, g.x.inS_card v₁] at hle
        have hd43 : g.x.d4 v₁ + g.x.d3 v₁ = 2 := by
          rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ <;> omega
        omega
      obtain ⟨c₁', hc1's, c₂', hc2's, hne12'⟩ := one_lt_card.mp (by
        have hsub := union_subset (filter_subset (fun x => v₁ ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v₁ ∈ g.x.S x) g.x.Heavy)
        have hle := (card_union_le (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)).trans (by omega : _ ≤ 3)
        rw [card_sdiff_of_subset hsub]; omega :
        1 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x))).card)
      have hfree_ge2 : ∀ c' ∈ g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)),
          2 ≤ (g.x.A c').card := fun c' hc's => by
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have hvnotA' : v₁ ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
        have hvnotS' : v₁ ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
        have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
        have hadd := g.x.avail_add_avail v₁ (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hv1A)) (g.x.not_mem_S_of_mem_A hv1A) hvnotS'
        rw [hmc, hm', hv1_8, hv1_av2] at hadd
        have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hvnotA').trans (by omega)
        have hsw := g.swap_nat hv1P hv1A (by omega) hvnotA' (by omega); omega
      have hAc1'_ge2 := hfree_ge2 c₁' hc1's; have hAc2'_ge2 := hfree_ge2 c₂' hc2's
      have hA5_ge1 : 1 ≤ (g.x.A 5).card := by
        obtain ⟨u, hu⟩ := card_pos.mp (by
          have hsub : ({v₁, v₂} : Block13) ⊆ g.x.A c := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          rw [card_sdiff_of_subset hsub, card_pair hv12]; omega : 0 < (g.x.A c \ {v₁, v₂}).card)
        have huA := (mem_sdiff.mp hu).1; have hunot := (mem_sdiff.mp hu).2
        have huP := g.x.hAsub c huA
        have hv1_d4 : g.x.d4 v₁ = 0 := by
          rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
        have hv2_d4 : g.x.d4 v₂ = 0 := by
          rcases g.x.P_bounds.2.2.1 v₂ hv2P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
        have hd4_eq : g.x.P.filter (fun x => g.x.d4 x = 0) = {v₁, v₂} :=
          (eq_of_subset_of_card_le (fun x hx => by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩)
            (by rw [card_pair hv12]; omega)).symm
        have hu9 : g.x.d2 u = 9 := by
          have hud4 : g.x.d4 u ≠ 0 := fun h0 => hunot (hd4_eq ▸ mem_filter.mpr ⟨huP, h0⟩)
          rcases g.x.P_bounds.2.2.1 u huP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;>
            first | exact absurd h4 hud4 | exact h9
        exact card_pos.mpr ⟨u, hd9_inA5 c (hR_subH hcR) hAc3 u huA hu9⟩
      have hc1'H := (mem_sdiff.mp hc1's).1; have hc2'H := (mem_sdiff.mp hc2's).1
      have hv1not1' : v₁ ∉ g.x.A c₁' := fun h => (mem_sdiff.mp hc1's).2 (mem_union_left _ (mem_filter.mpr ⟨hc1'H, h⟩))
      have hv1not2' : v₁ ∉ g.x.A c₂' := fun h => (mem_sdiff.mp hc2's).2 (mem_union_left _ (mem_filter.mpr ⟨hc2'H, h⟩))
      have hne_c_1' : c ≠ c₁' := fun h => hv1not1' (h ▸ hv1A)
      have hne_c_2' : c ≠ c₂' := fun h => hv1not2' (h ▸ hv1A)
      have hne_c2_1' : c₂ ≠ c₁' := fun h => hv1not1' (h ▸ hv1A2)
      have hne_c2_2' : c₂ ≠ c₂' := fun h => hv1not2' (h ▸ hv1A2)
      have hc_ne5 : c ≠ 5 := fun h => by have := hR_heavy c hcR; rw [h] at this; omega
      have hc2_ne5 : c₂ ≠ 5 := fun h => by have := hR_heavy c₂ hc2R; rw [h] at this; omega
      have hc1'_ne5 : c₁' ≠ 5 := fun h => by have := (mem_filter.mp hc1'H).2; rw [h] at this; omega
      have hc2'_ne5 : c₂' ≠ 5 := fun h => by have := (mem_filter.mp hc2'H).2; rw [h] at this; omega
      have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, c₂, c₁', c₂', 5} : Finset (Fin 6)))
      rw [sum_insert (by simp [hc2_nec.symm, hne_c_1', hne_c_2', hc_ne5]),
          sum_insert (by simp [hne_c2_1', hne_c2_2', hc2_ne5]),
          sum_insert (by simp [hne12', hc1'_ne5]),
          sum_pair hc2'_ne5] at hle
      omega
    have hB1_eq : B1 = g.x.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact ⟨hAc_eq2, hs_eq9, fun v hv => ⟨(hB1_d8 v (hB1_eq.symm ▸ hv)).1, (hB1_d8 v (hB1_eq.symm ▸ hv)).2.1⟩⟩
  have hno_b2 : ∀ c ∈ R, 3 ≤ (g.x.A c).card →
      ¬ (3 ≤ ((g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 2).card) := by
    intro c hcR hAc3 hge3
    let B2 := (g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 2
    change 3 ≤ B2.card at hge3
    have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    let V9 := g.x.P.filter fun v => g.x.d2 v = 9
    have hV9_ge2 : 2 ≤ V9.card := by
      have hsub : (g.x.P.filter fun v => ¬ g.x.d4 v = 0) ⊆ V9 := fun v hv => by
        have hvP := (mem_filter.mp hv).1; have hne0 := (mem_filter.mp hv).2
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;>
          first | exact absurd h4 hne0 | exact mem_filter.mpr ⟨hvP, h9⟩
      have hsp := card_filter_add_card_filter_not (s := g.x.P) (p := fun v => g.x.d4 v = 0)
      have := card_le_card hsub; omega
    have hs_notB2_of9 : g.x.d2 g.x.s = 9 → g.x.s ∉ B2 := fun hs9 hsB => by
      have hsA := (mem_filter.mp hsB).1; have hsb := (mem_filter.mp hsB).2
      have hsnotS := g.x.not_mem_S_of_mem_A hsA; have hsnotS5 := hd9_notS5 g.x.s g.x.hsP hs9
      have hL0 : (g.x.Light.filter fun cL => g.x.s ∈ g.x.S cL).card = 0 := by
        rw [hLeq5, filter_singleton, if_neg hsnotS5, card_empty]
      have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hsA hsb; rw [hL1, hL0] at hdl
      have hsA5 : g.x.s ∈ g.x.A 5 := hd9_inA5 c (hR_subH hcR) hAc3 g.x.s hsA hs9
      have hav2 : g.x.avail g.x.s c = 2 := by
        have := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hwc8 hsnotS
        dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, hs9] at hdl; omega
      have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 1 := by
        have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hsA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs9] at hle; omega
      have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
        have := g.x.inS_card g.x.s
        have hd43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 1 := by
          rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
        exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
      obtain ⟨c', hc's⟩ := card_pos.mp (by
        have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
        have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 2)
        rw [card_sdiff_of_subset hsub]; omega :
        0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
      have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
      have hsnotA' : g.x.s ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
      have hsnotS' : g.x.s ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
      have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
      have hadd := g.x.avail_add_avail g.x.s (c₁ := c) (c₂ := c') (fun h => hsnotA' (h ▸ hsA)) hsnotS hsnotS'; rw [hmc, hm', hs9, hav2] at hadd
      have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotA').trans (by omega)
      have hsw := g.swap_nat g.x.hsP hsA (by omega) hsnotA' (by omega); omega
    have hex_u : ∃ u ∈ B2, g.x.d2 u = 9 ∧ u ≠ g.x.s := by
      by_cases hs9 : g.x.d2 g.x.s = 9
      · have hsnotB := hs_notB2_of9 hs9
        have hB2_sub : B2 ⊆ g.x.P.erase g.x.s := fun v hv =>
          mem_erase.mpr ⟨fun h => hsnotB (h ▸ hv), g.x.hAsub c (mem_filter.mp hv).1⟩
        have hB2_eq : B2 = g.x.P.erase g.x.s := eq_of_subset_of_card_le hB2_sub (by
          have her := card_erase_of_mem g.x.hsP; change (g.x.P.erase g.x.s).card = g.x.P.card - 1 at her; omega)
        obtain ⟨u, hu⟩ := card_pos.mp (by
          have hle := card_erase_le (s := V9) (a := g.x.s)
          have her : (V9.erase g.x.s).card = V9.card - 1 := card_erase_of_mem (mem_filter.mpr ⟨g.x.hsP, hs9⟩)
          omega : 0 < (V9.erase g.x.s).card)
        have hues := (mem_erase.mp hu).1; have huV9 := (mem_erase.mp hu).2
        exact ⟨u, hB2_eq.symm ▸ mem_erase.mpr ⟨hues, (mem_filter.mp huV9).1⟩, (mem_filter.mp huV9).2, hues⟩
      · have hs10 : g.x.d2 g.x.s = 10 := by omega
        obtain ⟨u, hu⟩ := card_pos.mp (by
          have h1 := card_union_add_card_inter B2 V9
          have h2 : (B2 ∪ V9).card ≤ g.x.P.card := card_le_card (union_subset (fun x hx => g.x.hAsub c (mem_filter.mp hx).1) (filter_subset _ _))
          omega : 0 < (B2 ∩ V9).card)
        have huB := (mem_inter.mp hu).1; have hu9 := (mem_filter.mp (mem_inter.mp hu).2).2
        exact ⟨u, huB, hu9, fun h => by rw [h] at hu9; omega⟩
    obtain ⟨u, huB2, hu9, hues⟩ := hex_u
    have huA := (mem_filter.mp huB2).1; have hub := (mem_filter.mp huB2).2
    have huP := g.x.hAsub c huA; have hunotS := g.x.not_mem_S_of_mem_A huA
    have hunotS5 := hd9_notS5 u huP hu9
    have hL0u : (g.x.Light.filter fun cL => u ∈ g.x.S cL).card = 0 := by
      rw [hLeq5, filter_singleton, if_neg hunotS5, card_empty]
    have hdlu := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) huA hub; rw [hL1, hL0u] at hdlu
    have huA5 : u ∈ g.x.A 5 := hd9_inA5 c (hR_subH hcR) hAc3 u huA hu9
    have hdeg_le2 : g.x.degR R u ≤ 2 := by dsimp only [Ctx6.need] at hdlu; rw [if_neg hues, hu9] at hdlu; omega
    have hav_ge2 := g.x.avail_ge2_of_d2_ge9_w8 huP (by omega) hwc8 hunotS
    have hAinHu : (g.x.Heavy.filter fun x => u ∈ g.x.A x).card ≤ 2 := by
      have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => u ∈ g.x.A x := fun h => by
        have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => u ∈ g.x.A x) ⊆ univ.filter fun x => u ∈ g.x.A x :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, huA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
      have hdeg := g.x.hAdeg u huP; change (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card = g.x.need u at hdeg
      rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hues, hu9] at hle; omega
    have hSinHu : (g.x.Heavy.filter fun x => u ∈ g.x.S x).card = 1 := by
      have hd43 : g.x.d4 u + g.x.d3 u = 1 := by
        rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
      have heq : g.x.Heavy.filter (fun x => u ∈ g.x.S x) = univ.filter fun x => u ∈ g.x.S x := by
        ext x; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        intro huSx
        have hne5 : x ≠ 5 := fun h => hunotS5 (h ▸ huSx)
        have hxH : x ∈ g.x.Heavy := by rw [hHeq]; exact mem_erase.mpr ⟨hne5, mem_univ x⟩
        exact (mem_filter.mp hxH).2
      rw [heq, g.x.inS_card u]; omega
    obtain ⟨cS, hcS_eq⟩ := card_eq_one.mp hSinHu
    have hcSf : cS ∈ g.x.Heavy.filter fun x => u ∈ g.x.S x := hcS_eq ▸ mem_singleton_self cS
    have hcSH := (mem_filter.mp hcSf).1; have huScS := (mem_filter.mp hcSf).2
    obtain ⟨d₁, hd1s, d₂, hd2s, hne_d12⟩ := one_lt_card.mp (by
      have hsub := union_subset (filter_subset (fun x => u ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => u ∈ g.x.S x) g.x.Heavy)
      have hle := (card_union_le (g.x.Heavy.filter fun x => u ∈ g.x.A x) (g.x.Heavy.filter fun x => u ∈ g.x.S x)).trans (by omega : _ ≤ 3)
      rw [card_sdiff_of_subset hsub]; omega :
      1 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => u ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => u ∈ g.x.S x))).card)
    have hd1H := (mem_sdiff.mp hd1s).1; have h1notU := (mem_sdiff.mp hd1s).2
    have hd2H := (mem_sdiff.mp hd2s).1; have h2notU := (mem_sdiff.mp hd2s).2
    have hunotAd1 : u ∉ g.x.A d₁ := fun h => h1notU (mem_union_left _ (mem_filter.mpr ⟨hd1H, h⟩))
    have hunotSd1 : u ∉ g.x.S d₁ := fun h => h1notU (mem_union_right _ (mem_filter.mpr ⟨hd1H, h⟩))
    have hunotAd2 : u ∉ g.x.A d₂ := fun h => h2notU (mem_union_left _ (mem_filter.mpr ⟨hd2H, h⟩))
    have hunotSd2 : u ∉ g.x.S d₂ := fun h => h2notU (mem_union_right _ (mem_filter.mpr ⟨hd2H, h⟩))
    have ⟨hmd1, hwd1_8, hcapd1⟩ := hH_m2 d₁ hd1H
    have ⟨hmd2, hwd2_8, hcapd2⟩ := hH_m2 d₂ hd2H
    have hav3 : g.x.avail u c = 3 := by
      by_contra hne3; have hav2 : g.x.avail u c = 2 := by omega
      have hadd := g.x.avail_add_avail u (c₁ := c) (c₂ := d₁) (fun h => hunotAd1 (h ▸ huA)) hunotS hunotSd1
      rw [hmc, hmd1, hu9, hav2] at hadd
      have hAd1_3 : (g.x.A d₁).card ≤ 3 := (g.Ac_le3_of_not_mem huP hunotAd1).trans (by omega)
      have hsw := g.swap_nat huP huA (by omega) hunotAd1 (by omega); omega
    have hdeg2u : g.x.degR R u = 2 := by omega
    obtain ⟨c₂, hc2f⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, huA⟩)]; change 0 < g.x.degR R u - 1; omega :
      0 < ((R.filter fun x => u ∈ g.x.A x).erase c).card)
    have hc2_nec := (mem_erase.mp hc2f).1
    have hc2R := (mem_filter.mp (mem_erase.mp hc2f).2).1
    have huA2 := (mem_filter.mp (mem_erase.mp hc2f).2).2
    have hR_ge3_of_ne8 : ∀ x ∈ R, ∀ w ∈ g.x.A x, g.x.d2 w ≠ 8 → 3 ≤ (g.x.A x).card := fun x hxR w hwA hwne8 => by
      obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
      by_cases h0 : bx = 0
      · rw [h0] at hbx_ge
        obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((g.x.A x).filter fun y => g.x.avail y x + 1 ≤ g.x.degR R y + 0).card)
        exact False.elim (hno_b0 x hxR y (mem_filter.mp hy).1 (by have := (mem_filter.mp hy).2; omega))
      · by_cases h1 : bx = 1
        · rw [h1] at hbx_ge
          exact absurd ((hb1_props x hxR hbx_ge).2.2 w hwA).1 hwne8
        · omega
    have hAc2_ge3 : 3 ≤ (g.x.A c₂).card := hR_ge3_of_ne8 c₂ hc2R u huA2 (by omega)
    have hadd12 := g.x.avail_add_avail u hne_d12 hunotSd1 hunotSd2; rw [hmd1, hmd2, hu9] at hadd12
    have hpair_c' : ∃ c₁' c₂' : Fin 6, c₁' ∈ g.x.Heavy ∧ c₂' ∈ g.x.Heavy ∧ c₁' ≠ c₂' ∧
        u ∉ g.x.A c₁' ∧ u ∉ g.x.S c₁' ∧ u ∉ g.x.A c₂' ∧ u ∉ g.x.S c₂' ∧
        2 ≤ (g.x.A c₁').card ∧ 1 ≤ (g.x.A c₂').card := by
      have hav_d1 := g.x.avail_ge2_of_d2_ge9_w8 huP (by omega) hwd1_8 hunotSd1
      have hav_d2 := g.x.avail_ge2_of_d2_ge9_w8 huP (by omega) hwd2_8 hunotSd2
      have hAd1_3 : (g.x.A d₁).card ≤ 3 := (g.Ac_le3_of_not_mem huP hunotAd1).trans (by omega)
      have hAd2_3 : (g.x.A d₂).card ≤ 3 := (g.Ac_le3_of_not_mem huP hunotAd2).trans (by omega)
      have hsw1 := g.swap_nat huP huA (by omega) hunotAd1 (by omega)
      have hsw2 := g.swap_nat huP huA (by omega) hunotAd2 (by omega)
      by_cases h1 : 3 ≤ g.x.avail u d₁
      · exact ⟨d₁, d₂, hd1H, hd2H, hne_d12, hunotAd1, hunotSd1, hunotAd2, hunotSd2, by omega, by omega⟩
      · exact ⟨d₂, d₁, hd2H, hd1H, hne_d12.symm, hunotAd2, hunotSd2, hunotAd1, hunotSd1, by omega, by omega⟩
    obtain ⟨c₁', c₂', hc1'H, hc2'H, hne12', hunotA1, hunotS1, hunotA2, hunotS2, hAc1'_ge2, hAc2'_ge1⟩ := hpair_c'
    have hne_c_1' : c ≠ c₁' := fun h => hunotA1 (h ▸ huA)
    have hne_c_2' : c ≠ c₂' := fun h => hunotA2 (h ▸ huA)
    have hne_c_S : c ≠ cS := fun h => hunotS (h ▸ huScS)
    have hne_c_5 : c ≠ 5 := fun h => by have := hR_heavy c hcR; rw [h] at this; omega
    have hne_c2_1' : c₂ ≠ c₁' := fun h => hunotA1 (h ▸ huA2)
    have hne_c2_2' : c₂ ≠ c₂' := fun h => hunotA2 (h ▸ huA2)
    have hne_c2_S : c₂ ≠ cS := fun h => g.x.not_mem_S_of_mem_A huA2 (h ▸ huScS)
    have hne_c2_5 : c₂ ≠ 5 := fun h => by have := hR_heavy c₂ hc2R; rw [h] at this; omega
    have hne_1'_S : c₁' ≠ cS := fun h => hunotS1 (h ▸ huScS)
    have hne_1'_5 : c₁' ≠ 5 := fun h => by have := (mem_filter.mp hc1'H).2; rw [h] at this; omega
    have hne_2'_S : c₂' ≠ cS := fun h => hunotS2 (h ▸ huScS)
    have hne_2'_5 : c₂' ≠ 5 := fun h => by have := (mem_filter.mp hc2'H).2; rw [h] at this; omega
    have hne_S_5 : cS ≠ 5 := fun h => by have := (mem_filter.mp hcSH).2; rw [h] at this; omega
    have huniv6 : (univ : Finset (Fin 6)) = {c, c₂, c₁', c₂', cS, 5} := by
      refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
      rw [card_insert_of_notMem (by simp [hc2_nec.symm, hne_c_1', hne_c_2', hne_c_S, hne_c_5]),
          card_insert_of_notMem (by simp [hne_c2_1', hne_c2_2', hne_c2_S, hne_c2_5]),
          card_insert_of_notMem (by simp [hne12', hne_1'_S, hne_1'_5]),
          card_insert_of_notMem (by simp [hne_2'_S, hne_2'_5]),
          card_pair hne_S_5, card_univ, Fintype.card_fin]
    have hsum6 : ∑ x : Fin 6, (g.x.A x).card =
        (g.x.A c).card + (g.x.A c₂).card + (g.x.A c₁').card + (g.x.A c₂').card + (g.x.A cS).card + (g.x.A 5).card := by
      conv_lhs => rw [huniv6]
      rw [sum_insert (by simp [hc2_nec.symm, hne_c_1', hne_c_2', hne_c_S, hne_c_5]),
          sum_insert (by simp [hne_c2_1', hne_c2_2', hne_c2_S, hne_c2_5]),
          sum_insert (by simp [hne12', hne_1'_S, hne_1'_5]),
          sum_insert (by simp [hne_2'_S, hne_2'_5]),
          sum_pair hne_S_5]
      omega
    have hsumA_eq : ∑ x : Fin 6, (g.x.A x).card = ∑ v ∈ g.x.P, g.x.need v := by
      calc ∑ x : Fin 6, (g.x.A x).card
          = ∑ x : Fin 6, ∑ v ∈ g.x.P, if v ∈ g.x.A x then 1 else 0 := by
              refine sum_congr rfl fun x _ => ?_
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (g.x.hAsub x)]
        _ = ∑ v ∈ g.x.P, ∑ x : Fin 6, if v ∈ g.x.A x then 1 else 0 := sum_comm
        _ = ∑ v ∈ g.x.P, (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card := by
              refine sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ v ∈ g.x.P, g.x.need v := sum_congr rfl fun v hv => g.x.hAdeg v hv
    have hneed_add25 : (∑ v ∈ g.x.P, g.x.need v) + 25 = ∑ v ∈ g.x.P, g.x.d2 v := by
      have h1 : ∑ v ∈ g.x.P, (g.x.need v + (if v = g.x.s then 7 else 6)) = ∑ v ∈ g.x.P, g.x.d2 v := by
        refine sum_congr rfl fun v hv => ?_
        have hge8 : 8 ≤ g.x.d2 v := (mem_filter.mp hv).2
        dsimp only [Ctx6.need]; split_ifs <;> omega
      rw [sum_add_distrib] at h1
      have h2 : ∑ v ∈ g.x.P, (if v = g.x.s then 7 else 6) = 25 := by
        rw [← add_sum_erase _ _ g.x.hsP, if_pos rfl]
        have h3 : ∑ v ∈ g.x.P.erase g.x.s, (if v = g.x.s then 7 else 6) = ∑ _v ∈ g.x.P.erase g.x.s, 6 :=
          sum_congr rfl fun v hv => if_neg (mem_erase.mp hv).1
        rw [h3, sum_const, smul_eq_mul, card_erase_of_mem g.x.hsP, hP4]
      omega
    have hV9_inA5 : V9 ∩ (g.x.A c ∪ g.x.A c₂) ⊆ g.x.A 5 := fun v hv => by
      have hv9 := (mem_filter.mp (mem_inter.mp hv).1).2
      rcases mem_union.mp (mem_inter.mp hv).2 with h1 | h2
      · exact hd9_inA5 c (hR_subH hcR) hAc3 v h1 hv9
      · exact hd9_inA5 c₂ (hR_subH hc2R) hAc2_ge3 v h2 hv9
    by_cases hs9 : g.x.d2 g.x.s = 9
    ·
      have hsum_d2 : ∑ v ∈ g.x.P, g.x.d2 v = 32 + V9.card := by
        have hsp := sum_filter_add_sum_filter_not g.x.P (fun v => g.x.d2 v = 9) g.x.d2
        have h1 : ∑ v ∈ V9, g.x.d2 v = 9 * V9.card := by
          rw [show ∑ v ∈ V9, g.x.d2 v = ∑ _v ∈ V9, 9 from sum_congr rfl fun v hv => (mem_filter.mp hv).2,
              sum_const, smul_eq_mul]; omega
        have h2 : ∑ v ∈ g.x.P.filter (fun v => ¬ g.x.d2 v = 9), g.x.d2 v = 8 * (g.x.P.filter fun v => ¬ g.x.d2 v = 9).card := by
          have h8 : ∀ v ∈ g.x.P.filter (fun v => ¬ g.x.d2 v = 9), g.x.d2 v = 8 := fun v hv => by
            have hvP := (mem_filter.mp hv).1; have hne9 := (mem_filter.mp hv).2
            have hge8 : 8 ≤ g.x.d2 v := (mem_filter.mp hvP).2
            have hle9 := (g.hsmax v hvP).trans hs9.le; omega
          rw [sum_congr rfl h8, sum_const, smul_eq_mul]; omega
        have hsp_c := card_filter_add_card_filter_not (s := g.x.P) (p := fun v => g.x.d2 v = 9)
        change (∑ v ∈ V9, g.x.d2 v) + (∑ v ∈ g.x.P.filter fun v => ¬ g.x.d2 v = 9, g.x.d2 v) = ∑ v ∈ g.x.P, g.x.d2 v at hsp
        change V9.card + (g.x.P.filter fun v => ¬ g.x.d2 v = 9).card = g.x.P.card at hsp_c
        omega
      have hA5_ge : V9.card - 1 ≤ (g.x.A 5).card := by
        have h1 := card_union_add_card_inter V9 (g.x.A c)
        have h2 : (V9 ∪ g.x.A c).card ≤ g.x.P.card := card_le_card (union_subset (filter_subset _ _) (g.x.hAsub c))
        have h3 : (V9 ∩ g.x.A c).card ≤ (g.x.A 5).card :=
          card_le_card fun v hv => hV9_inA5 (mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_union_left _ (mem_inter.mp hv).2⟩)
        omega
      omega
    ·
      have hs10 : g.x.d2 g.x.s = 10 := by omega
      have hV9_sub_er : V9 ⊆ g.x.P.erase g.x.s := fun v hv =>
        mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hv).2; rw [h] at this; omega, (mem_filter.mp hv).1⟩
      have hsum_d2 : ∑ v ∈ g.x.P, g.x.d2 v = 34 + V9.card := by
        have hsP' : g.x.s ∈ g.x.P := g.x.hsP
        rw [← add_sum_erase _ _ hsP', hs10]
        have hsp := sum_sdiff hV9_sub_er (f := g.x.d2)
        have h1 : ∑ v ∈ V9, g.x.d2 v = 9 * V9.card := by
          rw [show ∑ v ∈ V9, g.x.d2 v = ∑ _v ∈ V9, 9 from sum_congr rfl fun v hv => (mem_filter.mp hv).2,
              sum_const, smul_eq_mul]; omega
        have h2 : ∑ v ∈ g.x.P.erase g.x.s \ V9, g.x.d2 v = 8 * (g.x.P.erase g.x.s \ V9).card := by
          have h8 : ∀ v ∈ g.x.P.erase g.x.s \ V9, g.x.d2 v = 8 := fun v hv => by
            have hve := (mem_sdiff.mp hv).1; have hvnot9 := (mem_sdiff.mp hv).2
            have hvP := mem_of_mem_erase hve; have hves := (mem_erase.mp hve).1
            have hne10 : g.x.d2 v ≠ 10 := fun h10 => by
              have hsub2 : ({g.x.s, v} : Block13) ⊆ g.x.P.filter fun x => g.x.d2 x = 10 := fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨g.x.hsP, hs10⟩
                · exact mem_filter.mpr ⟨hvP, h10⟩
              have := (card_pair hves.symm).symm.trans_le (card_le_card hsub2); omega
            have hne9 : g.x.d2 v ≠ 9 := fun h9 => hvnot9 (mem_filter.mpr ⟨hvP, h9⟩)
            have hge8 : 8 ≤ g.x.d2 v := (mem_filter.mp hvP).2
            have hle10 := (g.hsmax v hvP).trans hs10.le; omega
          rw [sum_congr rfl h8, sum_const, smul_eq_mul]; omega
        have hsd_c := card_sdiff_of_subset hV9_sub_er
        have her_c : (g.x.P.erase g.x.s).card = g.x.P.card - 1 := card_erase_of_mem g.x.hsP
        have hV9_le3 : V9.card ≤ 3 := (card_le_card hV9_sub_er).trans (by omega)
        omega
      have hV9_eq2 : V9.card = 2 := by omega
      have hsum11 : ∑ x : Fin 6, (g.x.A x).card = 11 := by omega
      have hA5_ge1 : 1 ≤ (g.x.A 5).card := card_pos.mpr ⟨u, huA5⟩
      have hkill_u2_miss : ∀ u₂ ∈ V9, u₂ ∉ g.x.A c → u₂ ∉ g.x.A c₂ → u₂ ∉ g.x.A 5 → (g.x.A cS).card = 0 → False :=
        fun u₂ hu2V9 hnotc hnotc2 hnot5 hcS0 => by
          have hu2P := (mem_filter.mp hu2V9).1; have hu2_9 := (mem_filter.mp hu2V9).2
          have hu2_nes : u₂ ≠ g.x.s := fun h => by rw [h] at hu2_9; omega
          have hsub : univ.filter (fun x : Fin 6 => u₂ ∈ g.x.A x) ⊆ {c₁', c₂'} := fun x hx => by
            have hu2Ax := (mem_filter.mp hx).2
            have hx6 : x ∈ ({c, c₂, c₁', c₂', cS, 5} : Finset (Fin 6)) := huniv6 ▸ mem_univ x
            simp only [mem_insert, mem_singleton] at hx6
            rcases hx6 with rfl | rfl | h1' | h2' | rfl | rfl
            · exact absurd hu2Ax hnotc
            · exact absurd hu2Ax hnotc2
            · rw [h1']; exact mem_insert_self c₁' {c₂'}
            · rw [h2']; exact mem_insert_of_mem (mem_singleton_self c₂')
            · exact absurd (card_pos.mpr ⟨u₂, hu2Ax⟩) (by omega)
            · exact absurd hu2Ax hnot5
          have hle := (card_le_card hsub).trans (by rw [card_pair hne12'])
          have hdeg := g.x.hAdeg u₂ hu2P; change (univ.filter fun x : Fin 6 => u₂ ∈ g.x.A x).card = g.x.need u₂ at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hu2_nes, hu2_9] at hle; omega
      obtain ⟨u₂, hu2er⟩ := card_pos.mp (by
        rw [card_erase_of_mem (mem_filter.mpr ⟨huP, hu9⟩), hV9_eq2]; omega : 0 < (V9.erase u).card)
      have hu2_neu := (mem_erase.mp hu2er).1; have hu2V9 := (mem_erase.mp hu2er).2
      by_cases hs_in : g.x.s ∈ g.x.A c ∨ g.x.s ∈ g.x.A c₂
      ·
        have hex_cs : ∃ c_s ∈ ({c, c₂} : Finset (Fin 6)), g.x.s ∈ g.x.A c_s := by
          rcases hs_in with h1 | h2
          · exact ⟨c, mem_insert_self c {c₂}, h1⟩
          · exact ⟨c₂, mem_insert_of_mem (mem_singleton_self c₂), h2⟩
        obtain ⟨c_s, hcs_12, hsAcs⟩ := hex_cs
        have hcsR : c_s ∈ R := by simp only [mem_insert, mem_singleton] at hcs_12; rcases hcs_12 with rfl | rfl <;> assumption
        have huAcs : u ∈ g.x.A c_s := by simp only [mem_insert, mem_singleton] at hcs_12; rcases hcs_12 with rfl | rfl <;> assumption
        have hAcs_ge3 : 3 ≤ (g.x.A c_s).card := by simp only [mem_insert, mem_singleton] at hcs_12; rcases hcs_12 with rfl | rfl <;> assumption
        have hAcs_eq3 : (g.x.A c_s).card = 3 := by
          by_contra hne3
          have h4 : (g.x.A c_s).card = 4 := by have hle : (g.x.A c_s).card ≤ g.x.P.card := card_le_card (g.x.hAsub c_s); omega
          have hEq : g.x.A c_s = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c_s) (by omega)
          have hA5_2 : 2 ≤ (g.x.A 5).card := by
            have hsub : V9 ⊆ g.x.A 5 := fun v hv => hd9_inA5 c_s (hR_subH hcsR) (by omega) v (by rw [hEq]; exact (mem_filter.mp hv).1) (mem_filter.mp hv).2
            exact hV9_eq2 ▸ card_le_card hsub
          simp only [mem_insert, mem_singleton] at hcs_12
          rcases hcs_12 with rfl | rfl <;> omega
        by_cases hsA5 : g.x.s ∈ g.x.A 5
        · have hA5_ge2 : 2 ≤ (g.x.A 5).card := by
            have hsub : ({u, g.x.s} : Block13) ⊆ g.x.A 5 := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            exact (card_pair hues).symm.trans_le (card_le_card hsub)
          have hA5_eq : g.x.A 5 = {u, g.x.s} := by
            have hsub : ({u, g.x.s} : Block13) ⊆ g.x.A 5 := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
            exact (eq_of_subset_of_card_le hsub (by rw [card_pair hues]; omega)).symm
          have hu2_not5 : u₂ ∉ g.x.A 5 := fun h => by
            rw [hA5_eq] at h; simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl
            · exact hu2_neu rfl
            · have := (mem_filter.mp hu2V9).2; omega
          exact hkill_u2_miss u₂ hu2V9
            (fun h => hu2_not5 (hd9_inA5 c (hR_subH hcR) hAc3 u₂ h (mem_filter.mp hu2V9).2))
            (fun h => hu2_not5 (hd9_inA5 c₂ (hR_subH hc2R) hAc2_ge3 u₂ h (mem_filter.mp hu2V9).2))
            hu2_not5 (by omega)
        ·
          obtain ⟨bs, hbs_lt, hbs_ge⟩ := g.x.stuck_witness hcsR (hstuck c_s hcsR)
          have hbs2 : bs = 2 := by
            by_cases h0 : bs = 0
            · rw [h0] at hbs_ge
              obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c_s).filter fun w => g.x.avail w c_s + 1 ≤ g.x.degR R w + 0).card)
              exact False.elim (hno_b0 c_s hcsR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega))
            · by_cases h1 : bs = 1
              · rw [h1] at hbs_ge; exact absurd ((hb1_props c_s hcsR hbs_ge).2.2 u huAcs).1 (by omega)
              · omega
          rw [hbs2] at hbs_ge
          have hBcs_eq : ((g.x.A c_s).filter fun w => g.x.avail w c_s + 1 ≤ g.x.degR R w + 2) = g.x.A c_s :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hsm : g.x.s ∈ (g.x.A c_s).filter fun w => g.x.avail w c_s + 1 ≤ g.x.degR R w + 2 := by
            rw [hBcs_eq]; exact hsAcs
          have hsb : g.x.avail g.x.s c_s + 1 ≤ g.x.degR R g.x.s + 2 := (mem_filter.mp hsm).2
          have hsS5 : g.x.s ∈ g.x.S 5 := by
            by_contra hnot5
            exact hsA5 (g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hsAcs hsb (mem_filter.mp h5L).2 hnot5)
          have hav_s4 := h10_inS5_av4 g.x.s g.x.hsP hs10 hsS5 c_s (hR_subH hcsR) (g.x.not_mem_S_of_mem_A hsAcs)
          have hdeg_s3 : 3 ≤ g.x.degR R g.x.s := by omega
          obtain ⟨c₃, hc3f⟩ := card_pos.mp (by
            have hle := card_sdiff_add_card_inter (R.filter fun x => g.x.s ∈ g.x.A x) ({c, c₂} : Finset (Fin 6))
            have hi : ((R.filter fun x => g.x.s ∈ g.x.A x) ∩ {c, c₂}).card ≤ 2 :=
              (card_le_card inter_subset_right).trans (by rw [card_pair hc2_nec.symm])
            change 3 ≤ (R.filter fun x => g.x.s ∈ g.x.A x).card at hdeg_s3; omega :
            0 < ((R.filter fun x => g.x.s ∈ g.x.A x) \ {c, c₂}).card)
          have hc3R := (mem_filter.mp (mem_sdiff.mp hc3f).1).1
          have hsA3 := (mem_filter.mp (mem_sdiff.mp hc3f).1).2
          have hc3not12 := (mem_sdiff.mp hc3f).2
          have hAc3_ge3 : 3 ≤ (g.x.A c₃).card := hR_ge3_of_ne8 c₃ hc3R g.x.s hsA3 (by omega)
          have hc3_6 : c₃ ∈ ({c, c₂, c₁', c₂', cS, 5} : Finset (Fin 6)) := huniv6 ▸ mem_univ c₃
          simp only [mem_insert, mem_singleton] at hc3_6
          rcases hc3_6 with h | h | rfl | rfl | rfl | rfl
          · rw [h] at hc3not12; exact hc3not12 (mem_insert_self c {c₂})
          · rw [h] at hc3not12; exact hc3not12 (mem_insert_of_mem (mem_singleton_self c₂))
          ·
            have hA5_eq : g.x.A 5 = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr huA5) (by rw [card_singleton]; omega)).symm
            have hu2_not5 : u₂ ∉ g.x.A 5 := fun h => hu2_neu (mem_singleton.mp (hA5_eq ▸ h))
            exact hkill_u2_miss u₂ hu2V9
              (fun h => hu2_not5 (hd9_inA5 c (hR_subH hcR) hAc3 u₂ h (mem_filter.mp hu2V9).2))
              (fun h => hu2_not5 (hd9_inA5 c₂ (hR_subH hc2R) hAc2_ge3 u₂ h (mem_filter.mp hu2V9).2))
              hu2_not5 (by omega)
          · omega
          · omega
          · have := hR_heavy 5 hc3R; omega
      ·
        push Not at hs_in
        have hAc_er : g.x.A c = g.x.P.erase g.x.s := by
          have hsub : g.x.A c ⊆ g.x.P.erase g.x.s := fun v hv => mem_erase.mpr ⟨fun h => hs_in.1 (h ▸ hv), g.x.hAsub c hv⟩
          have her := card_erase_of_mem g.x.hsP; change (g.x.P.erase g.x.s).card = g.x.P.card - 1 at her
          exact eq_of_subset_of_card_le hsub (by omega)
        have hA5_ge2 : 2 ≤ (g.x.A 5).card := by
          have hsub : V9 ⊆ g.x.A 5 := fun v hv => hd9_inA5 c (hR_subH hcR) hAc3 v (by rw [hAc_er]; exact hV9_sub_er hv) (mem_filter.mp hv).2
          exact hV9_eq2 ▸ card_le_card hsub
        by_cases hsA5 : g.x.s ∈ g.x.A 5
        · have hA5_ge3 : 3 ≤ (g.x.A 5).card := by
            have hnot : g.x.s ∉ V9 := fun h => by have := (mem_filter.mp h).2; omega
            have hsub : insert g.x.s V9 ⊆ g.x.A 5 :=
              insert_subset hsA5 (fun v hv => hd9_inA5 c (hR_subH hcR) hAc3 v (by rw [hAc_er]; exact hV9_sub_er hv) (mem_filter.mp hv).2)
            have hle := card_le_card hsub; rw [card_insert_of_notMem hnot, hV9_eq2] at hle; omega
          omega
        · have hsAcS : g.x.s ∈ g.x.A cS := by
            by_contra hsnotS
            have hsub : univ.filter (fun x : Fin 6 => g.x.s ∈ g.x.A x) ⊆ {c₁', c₂'} := fun x hx => by
              have hsAx := (mem_filter.mp hx).2
              have hx6 : x ∈ ({c, c₂, c₁', c₂', cS, 5} : Finset (Fin 6)) := huniv6 ▸ mem_univ x
              simp only [mem_insert, mem_singleton] at hx6
              rcases hx6 with rfl | rfl | h1' | h2' | rfl | rfl
              · exact absurd hsAx hs_in.1
              · exact absurd hsAx hs_in.2
              · rw [h1']; exact mem_insert_self c₁' {c₂'}
              · rw [h2']; exact mem_insert_of_mem (mem_singleton_self c₂')
              · exact absurd hsAx hsnotS
              · exact absurd hsAx hsA5
            have hle := (card_le_card hsub).trans (by rw [card_pair hne12'])
            have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
            rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; omega
          have hAcS_ge1 : 1 ≤ (g.x.A cS).card := card_pos.mpr ⟨g.x.s, hsAcS⟩
          omega
  have hno_b3 : ∀ c ∈ R, (g.x.A c).card ≠ 4 := fun c hcR h4 => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    by_cases h0 : b = 0
    · rw [h0] at hb_ge
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 0).card)
      exact hno_b0 c hcR v (mem_filter.mp hv).1 (by have := (mem_filter.mp hv).2; omega)
    · by_cases h1 : b = 1
      · rw [h1] at hb_ge; have := (hb1_props c hcR hb_ge).1; omega
      · by_cases h2 : b = 2
        · rw [h2] at hb_ge; exact hno_b2 c hcR (by omega) hb_ge
        · have hb3 : b = 3 := by omega
          have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
          have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
          rw [hb3] at hb_ge
          have hBeq : ((g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 3) = g.x.P := by
            rw [hAc_eqP] at hb_ge ⊢; exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP4]; exact hb_ge)
          have hav_le_deg : ∀ v ∈ g.x.P, g.x.avail v c ≤ g.x.degR R v + 2 := fun v hv => by
            have hvm : v ∈ (g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 3 := hBeq.symm ▸ hv
            have := (mem_filter.mp hvm).2; omega
          have hsA : g.x.s ∈ g.x.A c := by rw [hAc_eqP]; exact g.x.hsP
          have hsnotS := g.x.not_mem_S_of_mem_A hsA
          have hsum_all_le11 : ∑ x : Fin 6, (g.x.A x).card ≤ 11 := by
            rw [g.x.sum_Ac_eq_sum_need]
            have h1 := add_sum_erase g.x.P g.x.need g.x.hsP
            have h2 := add_sum_erase g.x.P g.x.d2 g.x.hsP
            have her3 : (g.x.P.erase g.x.s).card = 3 := by
              have her := card_erase_of_mem g.x.hsP; change (g.x.P.erase g.x.s).card = g.x.P.card - 1 at her; omega
            have hadd6 : ∑ v ∈ g.x.P.erase g.x.s, (g.x.need v + 6) = ∑ v ∈ g.x.P.erase g.x.s, g.x.d2 v :=
              sum_congr rfl fun v hv => by
                have hne := (mem_erase.mp hv).1; have h8 : 8 ≤ g.x.d2 v := (mem_filter.mp (mem_of_mem_erase hv)).2
                dsimp only [Ctx6.need]; rw [if_neg hne]; omega
            rw [sum_add_distrib, sum_const, smul_eq_mul, her3] at hadd6
            have hns : g.x.need g.x.s = g.x.d2 g.x.s - 7 := by dsimp only [Ctx6.need]; rw [if_pos rfl]
            rw [hns] at h1; omega
          have hA5_ge2 : 2 ≤ (g.x.A 5).card := by
            have hsp := card_filter_add_card_filter_not (s := g.x.P) (p := fun v => g.x.d4 v = 0)
            have hsub : (g.x.P.filter fun v => ¬ g.x.d4 v = 0) ⊆ g.x.A 5 := fun v hv => by
              have hvP := (mem_filter.mp hv).1; have hne0 := (mem_filter.mp hv).2
              have hv9 : g.x.d2 v = 9 := by
                rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9⟩ | ⟨h4', _, _⟩ <;>
                  first | exact absurd h4' hne0 | exact h9
              exact hd9_inA5 c (hR_subH hcR) (by omega) v (by rw [hAc_eqP]; exact hvP) hv9
            exact (by omega : 2 ≤ (g.x.P.filter fun v => ¬ g.x.d4 v = 0).card).trans (card_le_card hsub)
          by_cases hs9 : g.x.d2 g.x.s = 9
          ·
            have hsA5 := hd9_inA5 c (hR_subH hcR) (by omega) g.x.s hsA hs9
            have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card = 1 := by
              have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
                have := (mem_filter.mp (mem_filter.mp h).1).2; omega
              have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hsA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
              have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
              rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs9] at hle
              have hpos : 1 ≤ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨hR_subH hcR, hsA⟩⟩
              omega
            have hdeg1 : g.x.degR R g.x.s = 1 := by
              have hle : g.x.degR R g.x.s ≤ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card :=
                card_le_card fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
              have hpos := g.x.degR_pos_of_mem_A hcR hsA; omega
            have havs_le3 : g.x.avail g.x.s c ≤ 3 := by have := hav_le_deg g.x.s g.x.hsP; omega
            have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
              have := g.x.inS_card g.x.s
              have hd43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 1 := by
                rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ <;> omega
              exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
            let Free := g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))
            have hFree_ge3 : 3 ≤ Free.card := by
              have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
              have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 2)
              dsimp only [Free]; rw [card_sdiff_of_subset hsub]; omega
            have hF_ge2 : ∀ x ∈ Free, 2 ≤ (g.x.A x).card := fun x hx => by
              have hxH := (mem_sdiff.mp hx).1; have hnotU := (mem_sdiff.mp hx).2
              have hsnotAx : g.x.s ∉ g.x.A x := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hxH, h⟩))
              have hsnotSx : g.x.s ∉ g.x.S x := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hxH, h⟩))
              have ⟨_, hwx8, hcapx⟩ := hH_m2 x hxH
              have havx := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hwx8 hsnotSx
              have hAx3 : (g.x.A x).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotAx).trans (by omega)
              have hsw := g.swap_nat g.x.hsP hsA (by omega) hsnotAx (by omega); rw [h4] at hsw; omega
            have hdisj : Disjoint ({c, 5} : Finset (Fin 6)) Free := disjoint_left.mpr fun x h1 h2 => by
              have hxH := (mem_sdiff.mp h2).1; have hnotU := (mem_sdiff.mp h2).2
              simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl
              · exact hnotU (mem_union_left _ (mem_filter.mpr ⟨hxH, hsA⟩))
              · have := (mem_filter.mp hxH).2; omega
            have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, 5} ∪ Free))
            have hc_ne5 : c ≠ 5 := fun h => by have := hR_heavy c hcR; rw [h] at this; omega
            rw [sum_union hdisj, sum_pair hc_ne5, h4] at hle
            have hsumF : 6 ≤ ∑ x ∈ Free, (g.x.A x).card := by
              calc 6 ≤ Free.card * 2 := by omega
                _ = ∑ _x ∈ Free, 2 := by simp
                _ ≤ _ := sum_le_sum hF_ge2
            omega
          ·
            have hs10 : g.x.d2 g.x.s = 10 := by omega
            have hR_eq4 : ∀ x ∈ R, (g.x.A x).card = 4 := fun x hxR => by
              obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
              by_cases h0 : bx = 0
              · rw [h0] at hbx_ge
                obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A x).filter fun v => g.x.avail v x + 1 ≤ g.x.degR R v + 0).card)
                exact False.elim (hno_b0 x hxR v (mem_filter.mp hv).1 (by have := (mem_filter.mp hv).2; omega))
              · by_cases h1 : bx = 1
                · rw [h1] at hbx_ge; have := (hb1_props x hxR hbx_ge).2.1; omega
                · by_cases h2 : bx = 2
                  · rw [h2] at hbx_ge; exact False.elim (hno_b2 x hxR (hbx_ge.trans (card_le_card (filter_subset _ _))) hbx_ge)
                  · have hle : (g.x.A x).card ≤ g.x.P.card := card_le_card (g.x.hAsub x); omega
            by_cases hdeg2 : 2 ≤ g.x.degR R g.x.s
            ·
              obtain ⟨c₂, hc2f⟩ := card_pos.mp (by
                rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hsA⟩)]; change 0 < g.x.degR R g.x.s - 1; omega :
                0 < ((R.filter fun x => g.x.s ∈ g.x.A x).erase c).card)
              have hc2_ne := (mem_erase.mp hc2f).1; have hc2R := (mem_filter.mp (mem_erase.mp hc2f).2).1
              have hAc2_4 := hR_eq4 c₂ hc2R
              by_cases hdeg3 : 3 ≤ g.x.degR R g.x.s
              · obtain ⟨c₃, hc3f⟩ := card_pos.mp (by
                  rw [card_erase_of_mem hc2f, card_erase_of_mem (mem_filter.mpr ⟨hcR, hsA⟩)]; change 0 < g.x.degR R g.x.s - 2; omega :
                  0 < (((R.filter fun x => g.x.s ∈ g.x.A x).erase c).erase c₂).card)
                have hc3_ne2 := (mem_erase.mp hc3f).1; have hc3_ne1 := (mem_erase.mp (mem_erase.mp hc3f).2).1
                have hc3R := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc3f).2).2).1
                have hAc3_4 := hR_eq4 c₃ hc3R
                have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, c₂, c₃} : Finset (Fin 6)))
                rw [sum_insert (by simp [hc2_ne.symm, hc3_ne1.symm]), sum_pair hc3_ne2.symm, h4, hAc2_4, hAc3_4] at hle; omega
              ·
                have hdeg_eq2 : g.x.degR R g.x.s = 2 := by omega
                have havs_le4 : g.x.avail g.x.s c ≤ 4 := by have := hav_le_deg g.x.s g.x.hsP; omega
                by_cases hsS5 : g.x.s ∈ g.x.S 5
                · have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 3 := by
                    have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
                    have hle : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card :=
                      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
                    rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; exact hle
                  have hSinH0 : ∀ x ∈ g.x.Heavy, g.x.s ∉ g.x.S x := fun x hxH hsSx => by
                    have hne5 : x ≠ 5 := fun h => by have := (mem_filter.mp hxH).2; rw [h] at this; omega
                    have h2 : 2 ≤ (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card := by
                      calc 2 = ({x, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
                        _ ≤ _ := card_le_card fun y hy => by
                            simp only [mem_insert, mem_singleton] at hy
                            rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
                    have := g.x.inS_card g.x.s
                    have hd43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 1 := by
                      rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
                    omega
                  obtain ⟨c', hc'f⟩ := card_pos.mp (by
                    have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => g.x.s ∈ g.x.A x); omega :
                    0 < (g.x.Heavy.filter fun x => g.x.s ∉ g.x.A x).card)
                  have hc'H := (mem_filter.mp hc'f).1; have hsnotA' := (mem_filter.mp hc'f).2
                  have ⟨_, _, hcap'⟩ := hH_m2 c' hc'H
                  have havs' := h10_inS5_av4 g.x.s g.x.hsP hs10 hsS5 c' hc'H (hSinH0 c' hc'H)
                  have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotA').trans (by omega)
                  have hsw := g.swap_nat g.x.hsP hsA (by omega) hsnotA' (by omega); rw [h4] at hsw
                  have hc'_ne1 : c' ≠ c := fun h => hsnotA' (h ▸ hsA)
                  have hc'_ne2 : c' ≠ c₂ := fun h => hsnotA' (h ▸ (mem_filter.mp (mem_erase.mp hc2f).2).2)
                  have hc_ne5 : c ≠ 5 := fun h => by have := hR_heavy c hcR; rw [h] at this; omega
                  have hc2_ne5 : c₂ ≠ 5 := fun h => by have := hR_heavy c₂ hc2R; rw [h] at this; omega
                  have hc'_ne5 : c' ≠ 5 := fun h => by have := (mem_filter.mp hc'H).2; rw [h] at this; omega
                  have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, c₂, c', 5} : Finset (Fin 6)))
                  rw [sum_insert (by simp [hc2_ne.symm, hc'_ne1.symm, hc_ne5]),
                      sum_insert (by simp [hc'_ne2.symm, hc2_ne5]), sum_pair hc'_ne5, h4, hAc2_4] at hle; omega
                ·
                  have hsA5 : g.x.s ∈ g.x.A 5 := by
                    by_contra hnot5
                    have hav5 : 7 ≤ g.x.avail g.x.s 5 := by have := g.x.avail_ge_sub g.x.s 5 hsS5; omega
                    have hA5_le3 : (g.x.A 5).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hnot5).trans (by omega)
                    have hcap5 : (g.x.A 5).card + 1 ≤ g.x.cap 5 := by dsimp only [Ctx6.cap]; omega
                    have hsw := g.swap_nat g.x.hsP hsA (by omega) hnot5 hcap5; rw [h4] at hsw; omega
                  have hA5_ge3 : 3 ≤ (g.x.A 5).card := by
                    have hsp := card_filter_add_card_filter_not (s := g.x.P) (p := fun v => g.x.d4 v = 0)
                    have hs_d4 : g.x.d4 g.x.s = 0 := by
                      rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨h4', _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
                    have hsnot : g.x.s ∉ g.x.P.filter fun v => ¬ g.x.d4 v = 0 := fun h => (mem_filter.mp h).2 hs_d4
                    have hsub : insert g.x.s (g.x.P.filter fun v => ¬ g.x.d4 v = 0) ⊆ g.x.A 5 :=
                      insert_subset hsA5 fun v hv => by
                        have hvP := (mem_filter.mp hv).1; have hne0 := (mem_filter.mp hv).2
                        have hv9 : g.x.d2 v = 9 := by
                          rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9⟩ | ⟨h4', _, _⟩ <;>
                            first | exact absurd h4' hne0 | exact h9
                        exact hd9_inA5 c (hR_subH hcR) (by omega) v (by rw [hAc_eqP]; exact hvP) hv9
                    have hle := card_le_card hsub; rw [card_insert_of_notMem hsnot] at hle; omega
                  have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
                    have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
                      have := (mem_filter.mp (mem_filter.mp h).1).2; omega
                    have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, hsA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                    have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
                    have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
                    rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; omega
                  have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
                    have := g.x.inS_card g.x.s
                    have hd43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 1 := by
                      rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
                    exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
                  obtain ⟨c', hc's⟩ := card_pos.mp (by
                    have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
                    have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 3)
                    rw [card_sdiff_of_subset hsub]; omega :
                    0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
                  have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
                  have hsnotA' : g.x.s ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
                  have hsnotS' : g.x.s ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
                  have ⟨_, hwc'8, hcap'⟩ := hH_m2 c' hc'H
                  have havs' : 2 ≤ g.x.avail g.x.s c' := by have := g.x.avail_ge_sub g.x.s c' hsnotS'; omega
                  have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotA').trans (by omega)
                  have hsw := g.swap_nat g.x.hsP hsA (by omega) hsnotA' (by omega); rw [h4] at hsw
                  have hc'_ne1 : c' ≠ c := fun h => hsnotA' (h ▸ hsA)
                  have hc'_ne2 : c' ≠ c₂ := fun h => hsnotA' (h ▸ (mem_filter.mp (mem_erase.mp hc2f).2).2)
                  have hc_ne5 : c ≠ 5 := fun h => by have := hR_heavy c hcR; rw [h] at this; omega
                  have hc2_ne5 : c₂ ≠ 5 := fun h => by have := hR_heavy c₂ hc2R; rw [h] at this; omega
                  have hc'_ne5 : c' ≠ 5 := fun h => by have := (mem_filter.mp hc'H).2; rw [h] at this; omega
                  have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, c₂, c', 5} : Finset (Fin 6)))
                  rw [sum_insert (by simp [hc2_ne.symm, hc'_ne1.symm, hc_ne5]),
                      sum_insert (by simp [hc'_ne2.symm, hc2_ne5]), sum_pair hc'_ne5, h4, hAc2_4] at hle; omega
            ·
              have hdeg1 : g.x.degR R g.x.s = 1 := by have := g.x.degR_pos_of_mem_A hcR hsA; omega
              have havs_le3 : g.x.avail g.x.s c ≤ 3 := by have := hav_le_deg g.x.s g.x.hsP; omega
              have hsnotS5 : g.x.s ∉ g.x.S 5 := fun hsS5 => by
                have := h10_inS5_av4 g.x.s g.x.hsP hs10 hsS5 c (hR_subH hcR) hsnotS; omega
              have hsA5 : g.x.s ∈ g.x.A 5 := by
                by_contra hnot5
                have hav5 : 7 ≤ g.x.avail g.x.s 5 := by have := g.x.avail_ge_sub g.x.s 5 hsnotS5; omega
                have hA5_le3 : (g.x.A 5).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hnot5).trans (by omega)
                have hcap5 : (g.x.A 5).card + 1 ≤ g.x.cap 5 := by dsimp only [Ctx6.cap]; omega
                have hsw := g.swap_nat g.x.hsP hsA (by omega) hnot5 hcap5; rw [h4] at hsw; omega
              have hA5_ge3 : 3 ≤ (g.x.A 5).card := by
                have hsp := card_filter_add_card_filter_not (s := g.x.P) (p := fun v => g.x.d4 v = 0)
                have hs_d4 : g.x.d4 g.x.s = 0 := by
                  rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨h4', _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
                have hsnot : g.x.s ∉ g.x.P.filter fun v => ¬ g.x.d4 v = 0 := fun h => (mem_filter.mp h).2 hs_d4
                have hsub : insert g.x.s (g.x.P.filter fun v => ¬ g.x.d4 v = 0) ⊆ g.x.A 5 :=
                  insert_subset hsA5 fun v hv => by
                    have hvP := (mem_filter.mp hv).1; have hne0 := (mem_filter.mp hv).2
                    have hv9 : g.x.d2 v = 9 := by
                      rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9⟩ | ⟨h4', _, _⟩ <;>
                        first | exact absurd h4' hne0 | exact h9
                    exact hd9_inA5 c (hR_subH hcR) (by omega) v (by rw [hAc_eqP]; exact hvP) hv9
                have hle := card_le_card hsub; rw [card_insert_of_notMem hsnot] at hle; omega
              have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
                have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
                  have := (mem_filter.mp (mem_filter.mp h).1).2; omega
                have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
                  insert_subset (mem_filter.mpr ⟨mem_univ _, hsA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
                have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
                rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; omega
              have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
                have := g.x.inS_card g.x.s
                have hd43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 1 := by
                  rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
                exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
              obtain ⟨c₁', hc1's, c₂', hc2's, hne12'⟩ := one_lt_card.mp (by
                have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
                have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 3)
                rw [card_sdiff_of_subset hsub]; omega :
                1 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
              have hc1'H := (mem_sdiff.mp hc1's).1; have h1notU := (mem_sdiff.mp hc1's).2
              have hc2'H := (mem_sdiff.mp hc2's).1; have h2notU := (mem_sdiff.mp hc2's).2
              have hsnotA1 : g.x.s ∉ g.x.A c₁' := fun h => h1notU (mem_union_left _ (mem_filter.mpr ⟨hc1'H, h⟩))
              have hsnotS1 : g.x.s ∉ g.x.S c₁' := fun h => h1notU (mem_union_right _ (mem_filter.mpr ⟨hc1'H, h⟩))
              have hsnotA2 : g.x.s ∉ g.x.A c₂' := fun h => h2notU (mem_union_left _ (mem_filter.mpr ⟨hc2'H, h⟩))
              have hsnotS2 : g.x.s ∉ g.x.S c₂' := fun h => h2notU (mem_union_right _ (mem_filter.mpr ⟨hc2'H, h⟩))
              have ⟨hm1', hw1'8, hcap1'⟩ := hH_m2 c₁' hc1'H
              have ⟨hm2', hw2'8, hcap2'⟩ := hH_m2 c₂' hc2'H
              have hav1' : 2 ≤ g.x.avail g.x.s c₁' := by have := g.x.avail_ge_sub g.x.s c₁' hsnotS1; omega
              have hav2' : 2 ≤ g.x.avail g.x.s c₂' := by have := g.x.avail_ge_sub g.x.s c₂' hsnotS2; omega
              have hadd12 := g.x.avail_add_avail g.x.s hne12' hsnotS1 hsnotS2; rw [hm1', hm2', hs10] at hadd12
              have hAc1'3 : (g.x.A c₁').card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotA1).trans (by omega)
              have hAc2'3 : (g.x.A c₂').card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotA2).trans (by omega)
              have hsw1 := g.swap_nat g.x.hsP hsA (by omega) hsnotA1 (by omega); rw [h4] at hsw1
              have hsw2 := g.swap_nat g.x.hsP hsA (by omega) hsnotA2 (by omega); rw [h4] at hsw2
              have hc1'_nec : c₁' ≠ c := fun h => hsnotA1 (h ▸ hsA)
              have hc2'_nec : c₂' ≠ c := fun h => hsnotA2 (h ▸ hsA)
              have hc_ne5 : c ≠ 5 := fun h => by have := hR_heavy c hcR; rw [h] at this; omega
              have hc1'_ne5 : c₁' ≠ 5 := fun h => by have := (mem_filter.mp hc1'H).2; rw [h] at this; omega
              have hc2'_ne5 : c₂' ≠ 5 := fun h => by have := (mem_filter.mp hc2'H).2; rw [h] at this; omega
              have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, c₁', c₂', 5} : Finset (Fin 6)))
              rw [sum_insert (by simp [hc1'_nec.symm, hc2'_nec.symm, hc_ne5]),
                  sum_insert (by simp [hne12', hc1'_ne5]), sum_pair hc2'_ne5, h4] at hle; omega
  have hPR_sub : g.x.PR R ⊆ g.x.P.filter fun v => g.x.d4 v = 0 := fun v hv => by
    obtain ⟨c, hcR, hvA⟩ := mem_biUnion.mp hv
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    have hAc_le3 : (g.x.A c).card ≤ 3 := by
      have hle : (g.x.A c).card ≤ g.x.P.card := card_le_card (g.x.hAsub c)
      have := hno_b3 c hcR; omega
    have hb1 : b = 1 := by
      by_cases h0 : b = 0
      · rw [h0] at hb_ge
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 0).card)
        exact False.elim (hno_b0 c hcR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega))
      · by_cases h2 : b = 2
        · rw [h2] at hb_ge
          exact False.elim (hno_b2 c hcR (hb_ge.trans (card_le_card (filter_subset _ _))) hb_ge)
        · omega
    rw [hb1] at hb_ge
    have hv8 := ((hb1_props c hcR hb_ge).2.2 v hvA).1
    have hvP := g.x.hAsub c hvA
    have hd4 : g.x.d4 v = 0 := by
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
    exact mem_filter.mpr ⟨hvP, hd4⟩
  have := hPR3.trans ((card_le_card hPR_sub).trans hw0_le2); omega
set_option maxHeartbeats 800000 in
private lemma pr3_contra_L1_P3 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    (hPR3 : 3 ≤ (g.x.PR R).card) (hL1 : g.x.Light.card = 1) (hP3 : g.x.P.card = 3) : False := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hR_subH : R ⊆ g.x.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  have hHL := g.Light_Heavy_card
  have hH_card : g.x.Heavy.card = 5 := by omega
  have hLeq5 : g.x.Light = {5} := by
    have h5L : (5 : Fin 6) ∈ g.x.Light := by
      obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < g.x.Light.card)
      exact mem_filter.mpr ⟨mem_univ 5, (g.x.hw_sort cL 5 (Fin.le_last cL)).trans (mem_filter.mp hcL).2⟩
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr h5L) (by rw [card_singleton]; omega)).symm
  have h5L : (5 : Fin 6) ∈ g.x.Light := hLeq5 ▸ mem_singleton_self 5
  have hw5_bnd : 3 ≤ g.x.w 5 ∧ g.x.w 5 ≤ 4 := ⟨g.x.hw_ge3 5, (mem_filter.mp h5L).2⟩
  have hH_m2 : ∀ c ∈ g.x.Heavy, g.x.m c = 2 ∧ g.x.w c ≤ 8 ∧ 4 ≤ g.x.cap c := fun c hc =>
    g.heavy_m2_of_Light1 hL1 (mem_filter.mp hc).2
  have her2 : (g.x.P.erase g.x.s).card = 2 := by
    have her := card_erase_of_mem g.x.hsP; change (g.x.P.erase g.x.s).card = g.x.P.card - 1 at her; omega
  obtain ⟨v₁, v₂, hv12, hPer_eq⟩ := card_eq_two.mp her2
  have hv1er : v₁ ∈ g.x.P.erase g.x.s := hPer_eq ▸ mem_insert_self v₁ {v₂}
  have hv2er : v₂ ∈ g.x.P.erase g.x.s := hPer_eq ▸ mem_insert_of_mem (mem_singleton_self v₂)
  have hv1s : v₁ ≠ g.x.s := (mem_erase.mp hv1er).1; have hv1P : v₁ ∈ g.x.P := mem_of_mem_erase hv1er
  have hv2s : v₂ ≠ g.x.s := (mem_erase.mp hv2er).1; have hv2P : v₂ ∈ g.x.P := mem_of_mem_erase hv2er
  have hP_eq : g.x.P = {g.x.s, v₁, v₂} := by
    have hsP' : g.x.s ∈ g.x.P := g.x.hsP
    rw [← insert_erase hsP', hPer_eq]
  have hAc_le3 : ∀ c : Fin 6, (g.x.A c).card ≤ 3 := fun c => (card_le_card (g.x.hAsub c)).trans hP3.le
  have hAc_le2_not : ∀ {v : Fin 13}, v ∈ g.x.P → ∀ {c : Fin 6}, v ∉ g.x.A c → (g.x.A c).card ≤ 2 := by
    intro v hvP c hvnot; exact (g.Ac_le3_of_not_mem hvP hvnot).trans (by omega)
  have hAc_eq_er2 : ∀ {v : Fin 13}, v ∈ g.x.P → ∀ {c : Fin 6}, v ∉ g.x.A c → 2 ≤ (g.x.A c).card →
      g.x.A c = g.x.P.erase v := by
    intro v hvP c hvnot h2
    have hsub : g.x.A c ⊆ g.x.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.x.hAsub c hu⟩
    have her := card_erase_of_mem hvP; change (g.x.P.erase v).card = g.x.P.card - 1 at her
    exact eq_of_subset_of_card_le hsub (by omega)
  have hm2_swap_ge2 : ∀ {c c' : Fin 6} {v : Fin 13}, c ∈ g.x.Heavy → c' ∈ g.x.Heavy →
      v ∈ g.x.A c → 2 ≤ (g.x.A c).card → v ∉ g.x.A c' → v ∉ g.x.S c' →
      g.x.d2 v ≤ 2 * g.x.avail v c + 4 := by
    intro c c' v hcH hc'H hvA hAc2 hvnotA' hvnotS'
    have hvP := g.x.hAsub c hvA
    have ⟨hmc, _, _⟩ := hH_m2 c hcH; have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
    have hadd := g.x.avail_add_avail v (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hvA)) (g.x.not_mem_S_of_mem_A hvA) hvnotS'
    rw [hmc, hm'] at hadd
    by_cases hav0 : g.x.avail v c' = 0
    · omega
    · have hle2 := hAc_le2_not hvP hvnotA'
      have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); omega
  have hm2_swap_ge1 : ∀ {c c' : Fin 6} {v : Fin 13}, c ∈ g.x.Heavy → c' ∈ g.x.Heavy →
      v ∈ g.x.A c → v ∉ g.x.A c' → v ∉ g.x.S c' →
      g.x.d2 v ≤ 2 * g.x.avail v c + 5 := by
    intro c c' v hcH hc'H hvA hvnotA' hvnotS'
    have hvP := g.x.hAsub c hvA
    have ⟨hmc, _, _⟩ := hH_m2 c hcH; have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
    have hadd := g.x.avail_add_avail v (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hvA)) (g.x.not_mem_S_of_mem_A hvA) hvnotS'
    rw [hmc, hm'] at hadd
    by_cases hav0 : g.x.avail v c' = 0
    · omega
    · have hle2 := hAc_le2_not hvP hvnotA'
      have hpos : 1 ≤ (g.x.A c).card := card_pos.mpr ⟨v, hvA⟩
      have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); omega
  have h10_inS5_av4 : ∀ v ∈ g.x.P, g.x.d2 v = 10 → v ∈ g.x.S 5 → ∀ c ∈ g.x.Heavy, v ∉ g.x.S c → 4 ≤ g.x.avail v c :=
    fun v hvP h10 hvS5 c hcH hvnotS => by
      have hd4_0 : g.x.d4 v = 0 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
      by_cases hw6 : g.x.w c ≤ 6
      · have := g.x.avail_ge_sub v c hvnotS; omega
      · have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvnotS
        have h1 : 1 ≤ (g.x.Light.filter fun cL => v ∈ g.x.S cL).card :=
          card_pos.mpr ⟨5, mem_filter.mpr ⟨h5L, hvS5⟩⟩
        have := (hH_m2 c hcH).2.1
        split_ifs at hb <;> omega
  have h8_inS5_av2 : ∀ v ∈ g.x.P, g.x.d2 v = 8 → v ∈ g.x.S 5 → ∀ c ∈ g.x.Heavy, v ∉ g.x.S c → 2 ≤ g.x.avail v c :=
    fun v hvP h8 hvS5 c hcH hvnotS => by
      have hd4_0 : g.x.d4 v = 0 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
      by_cases hw6 : g.x.w c ≤ 6
      · have := g.x.avail_ge_sub v c hvnotS; omega
      · have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvnotS
        have h1 : 1 ≤ (g.x.Light.filter fun cL => v ∈ g.x.S cL).card :=
          card_pos.mpr ⟨5, mem_filter.mpr ⟨h5L, hvS5⟩⟩
        have := (hH_m2 c hcH).2.1
        split_ifs at hb <;> omega
  have hHeavy_w8_le2 : (g.x.Heavy.filter fun c => g.x.w c = 8).card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hdisjHL : Disjoint g.x.Heavy g.x.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have huHL : g.x.Heavy ∪ g.x.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
    have hsum_w := g.x.sum_w; rw [← huHL, sum_union hdisjHL, hLeq5, sum_singleton] at hsum_w
    have hsp := sum_filter_add_sum_filter_not g.x.Heavy (fun c => g.x.w c = 8) g.x.w
    have hsp_c := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun c => g.x.w c = 8)
    have h1 : (g.x.Heavy.filter fun c => g.x.w c = 8).card * 8 ≤ ∑ c ∈ g.x.Heavy.filter (fun c => g.x.w c = 8), g.x.w c := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun c hc => (mem_filter.mp hc).2.ge
    have h2 : (g.x.Heavy.filter fun c => ¬ g.x.w c = 8).card * 6 ≤ ∑ c ∈ g.x.Heavy.filter (fun c => ¬ g.x.w c = 8), g.x.w c := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun c hc => (mem_filter.mp (mem_filter.mp hc).1).2
    omega
  have hHeavy_er_w8_le1 : g.x.w 5 = 4 → ∀ c₀ ∈ g.x.Heavy, 7 ≤ g.x.w c₀ →
      ((g.x.Heavy.erase c₀).filter fun c => g.x.w c = 8).card ≤ 1 := fun hw5_4 c₀ hc0H hwc0_7 => by
    by_contra hgt; push Not at hgt
    have hdisjHL : Disjoint g.x.Heavy g.x.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have huHL : g.x.Heavy ∪ g.x.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
    have hsum_w := g.x.sum_w; rw [← huHL, sum_union hdisjHL, hLeq5, sum_singleton, hw5_4] at hsum_w
    have hadd0 := add_sum_erase g.x.Heavy g.x.w hc0H
    have her4 : (g.x.Heavy.erase c₀).card = 4 := by rw [card_erase_of_mem hc0H, hH_card]
    have hsp := sum_filter_add_sum_filter_not (g.x.Heavy.erase c₀) (fun c => g.x.w c = 8) g.x.w
    have hsp_c := card_filter_add_card_filter_not (s := g.x.Heavy.erase c₀) (p := fun c => g.x.w c = 8)
    have h1 : ((g.x.Heavy.erase c₀).filter fun c => g.x.w c = 8).card * 8 ≤
        ∑ c ∈ (g.x.Heavy.erase c₀).filter (fun c => g.x.w c = 8), g.x.w c := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun c hc => (mem_filter.mp hc).2.ge
    have h2 : ((g.x.Heavy.erase c₀).filter fun c => ¬ g.x.w c = 8).card * 6 ≤
        ∑ c ∈ (g.x.Heavy.erase c₀).filter (fun c => ¬ g.x.w c = 8), g.x.w c := by
      rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun c hc => (mem_filter.mp (mem_erase.mp (mem_filter.mp hc).1).2).2
    omega
  have hs_notB1 : g.x.d2 g.x.s ≤ 10 → ∀ c ∈ R, 2 ≤ (g.x.A c).card → g.x.s ∈ g.x.A c →
      ¬ (g.x.avail g.x.s c + 1 ≤ g.x.degR R g.x.s + 1) := fun hs10 c hcR hAc2 hsA hsb => by
    have hsnotS := g.x.not_mem_S_of_mem_A hsA
    have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hsA hsb; rw [hL1] at hdl
    have hLuse : g.x.s ∉ g.x.S 5 → g.x.s ∈ g.x.A 5 := fun hsS5 =>
      g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hsA hsb (mem_filter.mp h5L).2 hsS5
    have ⟨_, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hL_le1 : (g.x.Light.filter fun cL => g.x.s ∈ g.x.S cL).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
    rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · omega
    · by_cases hsS5 : g.x.s ∈ g.x.S 5
      · have hav4 := h10_inS5_av4 g.x.s g.x.hsP h10 hsS5 c (hR_subH hcR) hsnotS
        dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h10] at hdl; omega
      · have hL0 : (g.x.Light.filter fun cL => g.x.s ∈ g.x.S cL).card = 0 := by
          rw [hLeq5, filter_singleton, if_neg hsS5, card_empty]
        have hav2 : g.x.avail g.x.s c = 2 := by
          have := g.x.avail_ge_sub g.x.s c hsnotS
          dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h10, hL0] at hdl; omega
        have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
          have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse hsS5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
          have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, h10] at hle; omega
        have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
          have := g.x.inS_card g.x.s
          exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
        obtain ⟨c', hc's⟩ := card_pos.mp (by
          have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
          have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 3)
          rw [card_sdiff_of_subset hsub]; omega :
          0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have := hm2_swap_ge2 (hR_subH hcR) hc'H hsA hAc2
          (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩)))
          (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))); omega
    · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hwc8 hsnotS
      have hdeg2 : g.x.degR R g.x.s ≤ 2 := by dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h9] at hdl; omega
      have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        have hle : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card :=
          card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, h9] at hle; exact hle
      have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
        have := g.x.inS_card g.x.s
        exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
      obtain ⟨c', hc's⟩ := card_pos.mp (by
        have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
        have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 3)
        rw [card_sdiff_of_subset hsub]; omega :
        0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
      have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
      have := hm2_swap_ge2 (hR_subH hcR) hc'H hsA hAc2
        (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩)))
        (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))); omega
    · by_cases hsS5 : g.x.s ∈ g.x.S 5
      · have hav2 := h8_inS5_av2 g.x.s g.x.hsP h8 hsS5 c (hR_subH hcR) hsnotS
        dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h8] at hdl; omega
      · have hL0 : (g.x.Light.filter fun cL => g.x.s ∈ g.x.S cL).card = 0 := by
          rw [hLeq5, filter_singleton, if_neg hsS5, card_empty]
        have := g.x.degR_pos_of_mem_A hcR hsA
        dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h8, hL0] at hdl; omega
  have hb0_char : ∀ c ∈ R, ∀ v ∈ g.x.A c, g.x.avail v c + 1 ≤ g.x.degR R v →
      g.x.d2 v = 9 ∧ v ≠ g.x.s ∧ v ∈ g.x.S 5 ∧ g.x.w 5 = 4 ∧
      g.x.degR R v = 3 ∧ g.x.avail v c = 2 ∧ (g.x.A c).card = 1 ∧ 7 ≤ g.x.w c := by
    intro c hcR v hvA hlt
    have hvP := g.x.hAsub c hvA; have hvnotS := g.x.not_mem_S_of_mem_A hvA
    have hpos : 0 < (g.x.A c).card := card_pos.mpr ⟨v, hvA⟩
    have hdl := g.degR_add_light_le hR_heavy (b := 0) (by omega) hpos hvA (by omega); rw [hL1] at hdl
    have hLuse : v ∉ g.x.S 5 → v ∈ g.x.A 5 := fun hvS5 =>
      g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 0) (by omega) hpos hvA (by omega) (mem_filter.mp h5L).2 hvS5
    have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hL_le1 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
    rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · have hvs := g.x.hs00 v hvP h12
      have hvnotS5 : v ∉ g.x.S 5 := fun h => by
        have := (card_pos (s := univ.filter fun x : Fin 6 => v ∈ g.x.S x)).mpr ⟨5, mem_filter.mpr ⟨mem_univ _, h⟩⟩
        rw [g.x.inS_card v] at this; omega
      have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hvnotS5, card_empty]
      have hav4 : 4 ≤ g.x.avail v c := by have := g.x.avail_ge_sub v c hvnotS; omega
      dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h12, hL0] at hdl; omega
    · by_cases hvS5 : v ∈ g.x.S 5
      · have hav4 := h10_inS5_av4 v hvP h10 hvS5 c (hR_subH hcR) hvnotS
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hvS5, card_empty]
        have hav2 : g.x.avail v c = 2 := by
          have := g.x.avail_ge_sub v c hvnotS; dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        have hAinH : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card ≤ 3 := by
          have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v ∈ g.x.A x) ⊆ univ.filter fun x => v ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse hvS5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
          have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
        have hSinH : (g.x.Heavy.filter fun x => v ∈ g.x.S x).card ≤ 1 := by
          have := g.x.inS_card v
          exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
        obtain ⟨c', hc's⟩ := card_pos.mp (by
          have hsub := union_subset (filter_subset (fun x => v ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v ∈ g.x.S x) g.x.Heavy)
          have hle := (card_union_le (g.x.Heavy.filter fun x => v ∈ g.x.A x) (g.x.Heavy.filter fun x => v ∈ g.x.S x)).trans (by omega : _ ≤ 4)
          rw [card_sdiff_of_subset hsub]; omega :
          0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v ∈ g.x.S x))).card)
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have := hm2_swap_ge1 (hR_subH hcR) hc'H hvA
          (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩)))
          (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))); omega
    · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS
      have hnes : v ≠ g.x.s := fun hvs => by dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h9] at hdl; omega
      have hdeg3 : g.x.degR R v = 3 := by dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, h9] at hdl; omega
      have hav_eq2 : g.x.avail v c = 2 := by omega
      have hvS5 : v ∈ g.x.S 5 := by
        by_contra hnot5
        have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hnot5, card_empty]
        dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, h9, hL0] at hdl; omega
      have hw5_4 := g.x.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp h5L).2 hvS5
      have hwc7 : 7 ≤ g.x.w c := by have := g.x.avail_ge_sub v c hvnotS; omega
      have hAc1 : (g.x.A c).card = 1 := by
        by_contra hne1; have hAc2 : 2 ≤ (g.x.A c).card := by omega
        have hAinH : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card ≤ 3 := by
          have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
          have hle : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card :=
            card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hnes, h9] at hle; exact hle
        obtain ⟨c', hc'f⟩ := card_pos.mp (by
          have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => v ∈ g.x.A x); omega :
          0 < (g.x.Heavy.filter fun x => v ∉ g.x.A x).card)
        have hc'H := (mem_filter.mp hc'f).1; have hvnotA' := (mem_filter.mp hc'f).2
        have hvnotS' : v ∉ g.x.S c' := fun hvS' => by
          have hne5 : c' ≠ 5 := fun h => by have := (mem_filter.mp hc'H).2; rw [h] at this; omega
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card := by
            calc 2 = ({c', 5} : Finset (Fin 6)).card := (card_pair hne5).symm
              _ ≤ _ := card_le_card fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          have := g.x.inS_card v; omega
        have := hm2_swap_ge2 (hR_subH hcR) hc'H hvA hAc2 hvnotA' hvnotS'; omega
      exact ⟨h9, hnes, hvS5, hw5_4, hdeg3, hav_eq2, hAc1, hwc7⟩
    · by_cases hvS5 : v ∈ g.x.S 5
      · have hav2 := h8_inS5_av2 v hvP h8 hvS5 c (hR_subH hcR) hvnotS
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hL0 : (g.x.Light.filter fun cL => v ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hvS5, card_empty]
        have hav1_pos : 1 ≤ g.x.avail v c := g.x.hAval c v hvA
        rw [hL0] at hdl; dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
  have hno_b0 : ∀ c ∈ R, ∀ v ∈ g.x.A c, ¬ (g.x.avail v c + 1 ≤ g.x.degR R v) := fun c hcR v hvA hlt => by
    obtain ⟨hv9, hvnes, hvS5, hw5_4, hdeg3, hav_eq2, hAc1, hwc7⟩ := hb0_char c hcR v hvA hlt
    have hvP := g.x.hAsub c hvA; have hvnotS := g.x.not_mem_S_of_mem_A hvA
    have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hAc_eqv : g.x.A c = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvA) (by simp [hAc1])).symm
    have hHv_eq : univ.filter (fun x : Fin 6 => v ∈ g.x.A x) = R.filter fun x => v ∈ g.x.A x := by
      refine (eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) ?_).symm
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
      rw [hdeg]; dsimp only [Ctx6.need]; rw [if_neg hvnes, hv9]; change 3 ≤ g.x.degR R v; omega
    have hSinH0 : ∀ x ∈ g.x.Heavy, v ∉ g.x.S x := fun x hxH hvSx => by
      have hne5 : x ≠ 5 := fun h => by have := (mem_filter.mp hxH).2; rw [h] at this; omega
      have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card := by
        calc 2 = ({x, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
          _ ≤ _ := card_le_card fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have hd43 : g.x.d4 v + g.x.d3 v = 1 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
      have := g.x.inS_card v; omega
    have hAinH3 : (g.x.Heavy.filter fun x => v ∈ g.x.A x).card = 3 := by
      have heq : g.x.Heavy.filter (fun x => v ∈ g.x.A x) = R.filter fun x => v ∈ g.x.A x := by
        ext x; constructor
        · intro h; exact hHv_eq ▸ mem_filter.mpr ⟨mem_univ x, (mem_filter.mp h).2⟩
        · intro h; exact mem_filter.mpr ⟨hR_subH (mem_filter.mp h).1, (mem_filter.mp h).2⟩
      rw [heq]; exact hdeg3
    obtain ⟨c₁', hc1'f, c₂', hc2'f, hne12'⟩ := one_lt_card.mp (by
      have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => v ∈ g.x.A x); omega :
      1 < (g.x.Heavy.filter fun x => v ∉ g.x.A x).card)
    have hc1'H := (mem_filter.mp hc1'f).1; have hvnotA1 := (mem_filter.mp hc1'f).2
    have hc2'H := (mem_filter.mp hc2'f).1; have hvnotA2 := (mem_filter.mp hc2'f).2
    have hfree_eq : ∀ c' ∈ g.x.Heavy, v ∉ g.x.A c' → g.x.A c' = g.x.P.erase v := fun c' hc'H hvnotA' => by
      have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
      have hadd := g.x.avail_add_avail v (c₁ := c) (c₂ := c') (fun h => hvnotA' (h ▸ hvA)) hvnotS (hSinH0 c' hc'H)
      rw [hmc, hm', hv9, hav_eq2] at hadd
      have hle2 := hAc_le2_not hvP hvnotA'
      have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); rw [hAc1, hav_eq2] at hsw
      exact hAc_eq_er2 hvP hvnotA' (by omega)
    have hAc1'_eq := hfree_eq c₁' hc1'H hvnotA1
    have hAc2'_eq := hfree_eq c₂' hc2'H hvnotA2
    obtain ⟨c₂, hc2f, c₃, hc3f, hne23⟩ := one_lt_card.mp (by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hvA⟩)]; change 1 < g.x.degR R v - 1; omega :
      1 < ((R.filter fun x => v ∈ g.x.A x).erase c).card)
    have hc2_nec := (mem_erase.mp hc2f).1; have hc2R := (mem_filter.mp (mem_erase.mp hc2f).2).1
    have hvA2 := (mem_filter.mp (mem_erase.mp hc2f).2).2
    have hc3_nec := (mem_erase.mp hc3f).1; have hc3R := (mem_filter.mp (mem_erase.mp hc3f).2).1
    have hvA3 := (mem_filter.mp (mem_erase.mp hc3f).2).2
    have hge2_of_v : ∀ x ∈ R, x ≠ c → v ∈ g.x.A x → 2 ≤ (g.x.A x).card := fun x hxR hxnec hvAx => by
      by_contra hlt2; have hAx1 : (g.x.A x).card = 1 := by have := card_pos.mpr ⟨v, hvAx⟩; omega
      have hAx_eq : g.x.A x = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvAx) (by simp [hAx1])).symm
      obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
      have hbx0 : bx = 0 := by omega
      rw [hbx0] at hbx_ge
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 0).card)
      have hwv : w = v := mem_singleton.mp (hAx_eq ▸ (mem_filter.mp hw).1)
      have ⟨hmx, _, _⟩ := hH_m2 x (hR_subH hxR)
      have hadd := g.x.avail_add_avail v hxnec.symm hvnotS (g.x.not_mem_S_of_mem_A hvAx)
      rw [hmc, hmx, hv9, hav_eq2] at hadd
      have hle := (mem_filter.mp hw).2; rw [hwv, hdeg3] at hle; omega
    have hAc2_ge2 := hge2_of_v c₂ hc2R hc2_nec hvA2
    have hAc3_ge2 := hge2_of_v c₃ hc3R hc3_nec hvA3
    have hs_erv : g.x.s ∈ g.x.P.erase v := mem_erase.mpr ⟨hvnes.symm, g.x.hsP⟩
    have herv2 : (g.x.P.erase v).card = 2 := by
      have her := card_erase_of_mem hvP; change (g.x.P.erase v).card = g.x.P.card - 1 at her; omega
    obtain ⟨u, huer⟩ := card_pos.mp (by rw [card_erase_of_mem hs_erv, herv2]; omega : 0 < ((g.x.P.erase v).erase g.x.s).card)
    have hus := (mem_erase.mp huer).1; have huv := (mem_erase.mp (mem_erase.mp huer).2).1
    have huP := mem_of_mem_erase (mem_erase.mp huer).2
    have hsAc1' : g.x.s ∈ g.x.A c₁' := by rw [hAc1'_eq]; exact hs_erv
    have hsAc2' : g.x.s ∈ g.x.A c₂' := by rw [hAc2'_eq]; exact hs_erv
    have huAc1' : u ∈ g.x.A c₁' := by rw [hAc1'_eq]; exact (mem_erase.mp huer).2
    have huAc2' : u ∈ g.x.A c₂' := by rw [hAc2'_eq]; exact (mem_erase.mp huer).2
    have hAc1'_2 : (g.x.A c₁').card = 2 := by rw [hAc1'_eq, herv2]
    have hAc2'_2 : (g.x.A c₂').card = 2 := by rw [hAc2'_eq, herv2]
    by_cases hs10 : g.x.d2 g.x.s ≤ 10
    ·
      have hc'_notR : ∀ c' ∈ g.x.Heavy, g.x.A c' = g.x.P.erase v → c' ∉ R := fun c' hc'H hAeq hc'R => by
        have h2c' : (g.x.A c').card = 2 := by rw [hAeq, herv2]
        obtain ⟨b', hb'_lt, hb'_ge⟩ := g.x.stuck_witness hc'R (hstuck c' hc'R)
        by_cases h0 : b' = 0
        · rw [h0] at hb'_ge
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 0).card)
          have := (hb0_char c' hc'R w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)).2.2.2.2.2.2.1; omega
        · have hb'1 : b' = 1 := by omega
          rw [hb'1] at hb'_ge
          have hBeq : ((g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 1) = g.x.A c' :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hsA' : g.x.s ∈ g.x.A c' := by rw [hAeq]; exact hs_erv
          have hsm : g.x.s ∈ (g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 1 := hBeq.symm ▸ hsA'
          exact hs_notB1 hs10 c' hc'R (by omega) hsA' (mem_filter.mp hsm).2
      have hc1'_notR := hc'_notR c₁' hc1'H hAc1'_eq
      have hc2'_notR := hc'_notR c₂' hc2'H hAc2'_eq
      have hs_in_c23 : ∀ x ∈ ({c₂, c₃} : Finset (Fin 6)), g.x.s ∈ g.x.A x := fun x hx => by
        have hxR : x ∈ R := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        have hAx2 : 2 ≤ (g.x.A x).card := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        by_contra hsnotx
        have hx_sub : g.x.A x ⊆ {v, u} := fun w hw => by
          have hwP := g.x.hAsub x hw
          have hwnes : w ≠ g.x.s := fun h => hsnotx (h ▸ hw)
          have hwer : w ∈ g.x.P.erase g.x.s := mem_erase.mpr ⟨hwnes, hwP⟩
          have hvu : g.x.P.erase g.x.s = {v, u} := by
            have hsub2 : ({v, u} : Block13) ⊆ g.x.P.erase g.x.s := fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact mem_erase.mpr ⟨hvnes, hvP⟩
              · exact mem_erase.mpr ⟨hus, huP⟩
            exact (eq_of_subset_of_card_le hsub2 (by rw [card_pair huv.symm, her2])).symm
          exact hvu ▸ hwer
        have hAx_eq : g.x.A x = {v, u} := eq_of_subset_of_card_le hx_sub (by rw [card_pair huv.symm]; omega)
        have huAx : u ∈ g.x.A x := hAx_eq ▸ mem_insert_of_mem (mem_singleton_self u)
        obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
        have hbx1 : bx = 1 := by
          by_cases h0 : bx = 0
          · rw [h0] at hbx_ge
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 0).card)
            have := (hb0_char x hxR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)).2.2.2.2.2.2.1; omega
          · rw [hAx_eq, card_pair huv.symm] at hbx_lt; omega
        rw [hbx1] at hbx_ge
        have hBeq : ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 1) = g.x.A x :=
          eq_of_subset_of_card_le (filter_subset _ _) (by have h2 : (g.x.A x).card = 2 := (by rw [hAx_eq, card_pair huv.symm]); omega)
        have hum : u ∈ (g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 1 := hBeq.symm ▸ huAx
        have hub := (mem_filter.mp hum).2
        have ⟨_, hwx8, _⟩ := hH_m2 x (hR_subH hxR)
        have hu_le10 : g.x.d2 u ≤ 10 := (g.hsmax u huP).trans hs10
        have hdisjR12 : Disjoint (R.filter fun y => u ∈ g.x.A y) ({c₁', c₂'} : Finset (Fin 6)) :=
          disjoint_left.mpr fun y h1 h2 => by
            simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl <;> [exact hc1'_notR (mem_filter.mp h1).1; exact hc2'_notR (mem_filter.mp h1).1]
        have hsubU : (R.filter fun y => u ∈ g.x.A y) ∪ {c₁', c₂'} ⊆ univ.filter fun y => u ∈ g.x.A y :=
          union_subset (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
            (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
        have hleU := card_le_card hsubU
        have hdegu := g.x.hAdeg u huP; change (univ.filter fun y : Fin 6 => u ∈ g.x.A y).card = g.x.need u at hdegu
        rw [card_union_of_disjoint hdisjR12, card_pair hne12', hdegu] at hleU
        change g.x.degR R u + 2 ≤ g.x.need u at hleU
        rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · omega
        · have hu_notS5 : u ∉ g.x.S 5 := fun huS5 => by
            have := g.x.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp h5L).2 huS5; omega
          have huA5 : u ∈ g.x.A 5 :=
            g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) huAx hub (mem_filter.mp h5L).2 hu_notS5
          have hnot5 : (5 : Fin 6) ∉ (R.filter fun y => u ∈ g.x.A y) ∪ {c₁', c₂'} := fun h => by
            rcases mem_union.mp h with h1 | h2
            · have := hR_heavy 5 (mem_filter.mp h1).1; omega
            · simp only [mem_insert, mem_singleton] at h2
              rcases h2 with h | h <;> [have := (mem_filter.mp hc1'H).2; have := (mem_filter.mp hc2'H).2] <;> rw [← h] at this <;> omega
          have hsub5 : insert (5 : Fin 6) ((R.filter fun y => u ∈ g.x.A y) ∪ {c₁', c₂'}) ⊆ univ.filter fun y => u ∈ g.x.A y :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, huA5⟩) hsubU
          have hle5 := card_le_card hsub5
          rw [card_insert_of_notMem hnot5, card_union_of_disjoint hdisjR12, card_pair hne12', hdegu] at hle5
          have hav2 : 2 ≤ g.x.avail u x := by have := g.x.avail_ge_sub u x (g.x.not_mem_S_of_mem_A huAx); omega
          change g.x.degR R u + 2 + 1 ≤ g.x.need u at hle5; dsimp only [Ctx6.need] at hle5; rw [if_neg hus, h10] at hle5; omega
        · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 huP (by omega) hwx8 (g.x.not_mem_S_of_mem_A huAx)
          dsimp only [Ctx6.need] at hleU; rw [if_neg hus, h9] at hleU; omega
        · have := g.x.degR_pos_of_mem_A hxR huAx
          dsimp only [Ctx6.need] at hleU; rw [if_neg hus, h8] at hleU; omega
      have hsAc2 := hs_in_c23 c₂ (mem_insert_self c₂ {c₃})
      have hsAc3 := hs_in_c23 c₃ (mem_insert_of_mem (mem_singleton_self c₃))
      have h4s : 4 ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card := by
        have h21 : c₂ ≠ c₁' := fun h => hc1'_notR (h ▸ hc2R)
        have h22 : c₂ ≠ c₂' := fun h => hc2'_notR (h ▸ hc2R)
        have h31 : c₃ ≠ c₁' := fun h => hc1'_notR (h ▸ hc3R)
        have h32 : c₃ ≠ c₂' := fun h => hc2'_notR (h ▸ hc3R)
        calc 4 = ({c₂, c₃, c₁', c₂'} : Finset (Fin 6)).card := by
              rw [card_insert_of_notMem (by simp [hne23, h21, h22]),
                  card_insert_of_notMem (by simp [h31, h32]), card_pair hne12']
          _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have hdegs := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdegs
      rw [hdegs] at h4s; dsimp only [Ctx6.need] at h4s; rw [if_pos rfl] at h4s; omega
    ·
      have hs12 : g.x.d2 g.x.s = 12 := by
        rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
      have hsnotS_all : ∀ x : Fin 6, g.x.s ∉ g.x.S x := fun x hx => by
        have hd43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 0 := by
          rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have := (card_pos (s := univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y)).mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
        rw [g.x.inS_card g.x.s] at this; omega
      have hs_av_eq : ∀ x : Fin 6, g.x.avail g.x.s x = 12 - g.x.w x := fun x => by
        have h1 := g.x.avail_ge_sub g.x.s x (hsnotS_all x)
        have h2 := g.x.avail_le_12_sub g.x.s x (hsnotS_all x); omega
      have hs_all_other : ∀ x : Fin 6, x ≠ c → g.x.s ∈ g.x.A x := fun x hxnec => by
        have hsnotc : g.x.s ∉ g.x.A c := fun h => hvnes (mem_singleton.mp (hAc_eqv ▸ h)).symm
        have hsub : univ.filter (fun y : Fin 6 => g.x.s ∈ g.x.A y) ⊆ univ.erase c := fun y hy =>
          mem_erase.mpr ⟨fun h => hsnotc (h ▸ (mem_filter.mp hy).2), mem_univ y⟩
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.A y).card = g.x.need g.x.s at hdeg
        have h5 : (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.A y).card = 5 := by
          rw [hdeg]; dsimp only [Ctx6.need]; rw [if_pos rfl, hs12]
        have her5 : (univ.erase c : Finset (Fin 6)).card = 5 := by rw [card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
        have heq := eq_of_subset_of_card_le hsub (by omega)
        have hm : x ∈ univ.filter fun y : Fin 6 => g.x.s ∈ g.x.A y := by
          rw [heq]; exact mem_erase.mpr ⟨hxnec, mem_univ x⟩
        exact (mem_filter.mp hm).2
      have hw8_le1 := hHeavy_er_w8_le1 hw5_4 c (hR_subH hcR) hwc7
      have hnot_both_inR : ¬ (c₁' ∈ R ∧ c₂' ∈ R) := fun ⟨h1R, h2R⟩ => by
        have hw8_of : ∀ c' ∈ R, g.x.A c' = g.x.P.erase v → g.x.w c' = 8 := fun c' hc'R hAeq => by
          have h2c' : (g.x.A c').card = 2 := by rw [hAeq, herv2]
          obtain ⟨b', hb'_lt, hb'_ge⟩ := g.x.stuck_witness hc'R (hstuck c' hc'R)
          have hb'1 : b' = 1 := by
            by_cases h0 : b' = 0
            · rw [h0] at hb'_ge
              obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 0).card)
              have := (hb0_char c' hc'R w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)).2.2.2.2.2.2.1; omega
            · omega
          rw [hb'1] at hb'_ge
          have hBeq : ((g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 1) = g.x.A c' :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hsA' : g.x.s ∈ g.x.A c' := by rw [hAeq]; exact hs_erv
          have hsm : g.x.s ∈ (g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 1 := hBeq.symm ▸ hsA'
          have hsb' := (mem_filter.mp hsm).2
          have hdeg_le4 : g.x.degR R g.x.s ≤ 4 := by
            have hsub : R.filter (fun x => g.x.s ∈ g.x.A x) ⊆ g.x.Heavy.erase c := fun x hx =>
              mem_erase.mpr ⟨fun h => hvnes (mem_singleton.mp (hAc_eqv ▸ (h ▸ (mem_filter.mp hx).2))).symm, hR_subH (mem_filter.mp hx).1⟩
            exact (card_le_card hsub).trans (by rw [card_erase_of_mem (hR_subH hcR), hH_card])
          have ⟨_, hwc'8, _⟩ := hH_m2 c' (hR_subH hc'R)
          have := hs_av_eq c'; omega
        have hsub2 : ({c₁', c₂'} : Finset (Fin 6)) ⊆ (g.x.Heavy.erase c).filter fun x => g.x.w x = 8 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with h | h
          · rw [h]; exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => hvnotA1 (h0 ▸ hvA), hc1'H⟩, hw8_of c₁' h1R hAc1'_eq⟩
          · rw [h]; exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 => hvnotA2 (h0 ▸ hvA), hc2'H⟩, hw8_of c₂' h2R hAc2'_eq⟩
        have := (card_pair hne12').symm.trans_le (card_le_card hsub2); omega
      have hdeg_s_le3 : g.x.degR R g.x.s ≤ 3 := by
        have hex_out : ∃ c_o ∈ g.x.Heavy.erase c, c_o ∉ R := by
          by_cases h1R : c₁' ∈ R
          · exact ⟨c₂', mem_erase.mpr ⟨fun h => hvnotA2 (h ▸ hvA), hc2'H⟩, fun h2R => hnot_both_inR ⟨h1R, h2R⟩⟩
          · exact ⟨c₁', mem_erase.mpr ⟨fun h => hvnotA1 (h ▸ hvA), hc1'H⟩, h1R⟩
        obtain ⟨c_o, hco_er, hco_notR⟩ := hex_out
        have hsub : R.filter (fun x => g.x.s ∈ g.x.A x) ⊆ (g.x.Heavy.erase c).erase c_o := fun x hx =>
          mem_erase.mpr ⟨fun h => hco_notR (h ▸ (mem_filter.mp hx).1),
            mem_erase.mpr ⟨fun h => hvnes (mem_singleton.mp (hAc_eqv ▸ (h ▸ (mem_filter.mp hx).2))).symm, hR_subH (mem_filter.mp hx).1⟩⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hco_er, card_erase_of_mem (hR_subH hcR), hH_card])
      have hex_ck : ∃ ck ∈ ({c₂, c₃} : Finset (Fin 6)), g.x.w ck ≤ 7 := by
        by_contra hall; push Not at hall
        have hsub2 : ({c₂, c₃} : Finset (Fin 6)) ⊆ (g.x.Heavy.erase c).filter fun x => g.x.w x = 8 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with h | h
          · rw [h]; have hgt7 := hall c₂ (mem_insert_self c₂ {c₃}); have ⟨_, h8, _⟩ := hH_m2 c₂ (hR_subH hc2R)
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hc2_nec, hR_subH hc2R⟩, by omega⟩
          · rw [h]; have hgt7 := hall c₃ (mem_insert_of_mem (mem_singleton_self c₃)); have ⟨_, h8, _⟩ := hH_m2 c₃ (hR_subH hc3R)
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hc3_nec, hR_subH hc3R⟩, by omega⟩
        have := (card_pair hne23).symm.trans_le (card_le_card hsub2); omega
      obtain ⟨ck, hck23, hwck7⟩ := hex_ck
      have hckR : ck ∈ R := by simp only [mem_insert, mem_singleton] at hck23; rcases hck23 with rfl | rfl <;> assumption
      have hck_nec : ck ≠ c := by simp only [mem_insert, mem_singleton] at hck23; rcases hck23 with rfl | rfl <;> assumption
      have hsAck : g.x.s ∈ g.x.A ck := hs_all_other ck hck_nec
      have hav_s_ck : 5 ≤ g.x.avail g.x.s ck := by have := hs_av_eq ck; omega
      obtain ⟨bk, hbk_lt, hbk_ge⟩ := g.x.stuck_witness hckR (hstuck ck hckR)
      have hbk_ne0 : bk ≠ 0 := fun h0 => by
        rw [h0] at hbk_ge
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + 0).card)
        have h1 := (hb0_char ck hckR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)).2.2.2.2.2.2.1
        have h2 : 2 ≤ (g.x.A ck).card := by simp only [mem_insert, mem_singleton] at hck23; rcases hck23 with rfl | rfl <;> assumption
        omega
      have hs_notBk : g.x.s ∉ (g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + bk := fun h => by
        have := (mem_filter.mp h).2; have := hAc_le3 ck; omega
      have hBk_le : ((g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + bk).card ≤ (g.x.A ck).card - 1 := by
        have hsub : ((g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + bk) ⊆ (g.x.A ck).erase g.x.s :=
          fun w hw => mem_erase.mpr ⟨fun h => hs_notBk (h ▸ hw), (mem_filter.mp hw).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsAck])
      have hbk1 : bk = 1 := by have := hAc_le3 ck; omega
      have hAck3 : (g.x.A ck).card = 3 := by have := hAc_le3 ck; omega
      have hAck_eqP : g.x.A ck = g.x.P := eq_of_subset_of_card_le (g.x.hAsub ck) (by omega)
      rw [hbk1] at hbk_ge hs_notBk
      have hBk_eq : ((g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + 1) = g.x.P.erase g.x.s := by
        have hsub : ((g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + 1) ⊆ g.x.P.erase g.x.s :=
          fun w hw => mem_erase.mpr ⟨fun h => hs_notBk (h ▸ hw), g.x.hAsub ck (mem_filter.mp hw).1⟩
        exact eq_of_subset_of_card_le hsub (by omega)
      have huBk : u ∈ (g.x.A ck).filter fun w => g.x.avail w ck + 1 ≤ g.x.degR R w + 1 := by
        rw [hBk_eq]; exact mem_erase.mpr ⟨hus, huP⟩
      have huAck := (mem_filter.mp huBk).1; have hubk := (mem_filter.mp huBk).2
      have hc'_notR' : ∀ c' ∈ g.x.Heavy, g.x.A c' = g.x.P.erase v → c' ∉ R := fun c' hc'H hAeq hc'R => by
        have h2c' : (g.x.A c').card = 2 := by rw [hAeq, herv2]
        obtain ⟨b', hb'_lt, hb'_ge⟩ := g.x.stuck_witness hc'R (hstuck c' hc'R)
        have hb'1 : b' = 1 := by
          by_cases h0 : b' = 0
          · rw [h0] at hb'_ge
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 0).card)
            have := (hb0_char c' hc'R w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)).2.2.2.2.2.2.1; omega
          · omega
        rw [hb'1] at hb'_ge
        have hBeq : ((g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 1) = g.x.A c' :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hsA' : g.x.s ∈ g.x.A c' := by rw [hAeq]; exact hs_erv
        have hsm : g.x.s ∈ (g.x.A c').filter fun w => g.x.avail w c' + 1 ≤ g.x.degR R w + 1 := hBeq.symm ▸ hsA'
        have hsb' := (mem_filter.mp hsm).2
        have ⟨_, hwc'8, _⟩ := hH_m2 c' hc'H
        have := hs_av_eq c'; omega
      have hc1'_notR := hc'_notR' c₁' hc1'H hAc1'_eq
      have hc2'_notR := hc'_notR' c₂' hc2'H hAc2'_eq
      have hdisjR12 : Disjoint (R.filter fun y => u ∈ g.x.A y) ({c₁', c₂'} : Finset (Fin 6)) :=
        disjoint_left.mpr fun y h1 h2 => by
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl <;> [exact hc1'_notR (mem_filter.mp h1).1; exact hc2'_notR (mem_filter.mp h1).1]
      have hsubU : (R.filter fun y => u ∈ g.x.A y) ∪ {c₁', c₂'} ⊆ univ.filter fun y => u ∈ g.x.A y :=
        union_subset (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
          (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
      have hleU := card_le_card hsubU
      have hdegu := g.x.hAdeg u huP; change (univ.filter fun y : Fin 6 => u ∈ g.x.A y).card = g.x.need u at hdegu
      rw [card_union_of_disjoint hdisjR12, card_pair hne12', hdegu] at hleU
      change g.x.degR R u + 2 ≤ g.x.need u at hleU
      rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · exact hus (g.x.hs00 u huP h12)
      · have hu_notS5 : u ∉ g.x.S 5 := fun huS5 => by
          have := g.x.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp h5L).2 huS5; omega
        have huA5 : u ∈ g.x.A 5 :=
          g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) huAck hubk (mem_filter.mp h5L).2 hu_notS5
        have hnot5 : (5 : Fin 6) ∉ (R.filter fun y => u ∈ g.x.A y) ∪ {c₁', c₂'} := fun h => by
          rcases mem_union.mp h with h1 | h2
          · have := hR_heavy 5 (mem_filter.mp h1).1; omega
          · simp only [mem_insert, mem_singleton] at h2
            rcases h2 with h | h <;> [have := (mem_filter.mp hc1'H).2; have := (mem_filter.mp hc2'H).2] <;> rw [← h] at this <;> omega
        have hsub5 : insert (5 : Fin 6) ((R.filter fun y => u ∈ g.x.A y) ∪ {c₁', c₂'}) ⊆ univ.filter fun y => u ∈ g.x.A y :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, huA5⟩) hsubU
        have hle5 := card_le_card hsub5
        rw [card_insert_of_notMem hnot5, card_union_of_disjoint hdisjR12, card_pair hne12', hdegu] at hle5
        have hav2 : 2 ≤ g.x.avail u ck := by have := g.x.avail_ge_sub u ck (g.x.not_mem_S_of_mem_A huAck); omega
        change g.x.degR R u + 2 + 1 ≤ g.x.need u at hle5; dsimp only [Ctx6.need] at hle5; rw [if_neg hus, h10] at hle5; omega
      · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 huP (by omega) (by omega) (g.x.not_mem_S_of_mem_A huAck)
        dsimp only [Ctx6.need] at hleU; rw [if_neg hus, h9] at hleU; omega
      · have := g.x.degR_pos_of_mem_A hckR huAck
        dsimp only [Ctx6.need] at hleU; rw [if_neg hus, h8] at hleU; omega
  have hR_ge2 : ∀ c ∈ R, 2 ≤ (g.x.A c).card := fun c hcR => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    by_cases h0 : b = 0
    · rw [h0] at hb_ge
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.avail v c + 1 ≤ g.x.degR R v + 0).card)
      exact False.elim (hno_b0 c hcR v (mem_filter.mp hv).1 (by have := (mem_filter.mp hv).2; omega))
    · omega
  have hkill_b1_AcP : (∀ x ∈ R, g.x.s ∈ g.x.A x → (g.x.A x).card = 3) →
      ∀ c₀ ∈ R, (g.x.A c₀).card = 3 →
      g.x.avail v₁ c₀ ≤ g.x.degR R v₁ → g.x.avail v₂ c₀ ≤ g.x.degR R v₂ → False := by
    intro hRs3 c₀ hc0R hAc0_3 hv1b hv2b
    have hAc0_eqP : g.x.A c₀ = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c₀) (by omega)
    have hv1A0 : v₁ ∈ g.x.A c₀ := by rw [hAc0_eqP]; exact hv1P
    have hv2A0 : v₂ ∈ g.x.A c₀ := by rw [hAc0_eqP]; exact hv2P
    have hv1notS0 := g.x.not_mem_S_of_mem_A hv1A0
    have ⟨hm0, hw0_8, _⟩ := hH_m2 c₀ (hR_subH hc0R)
    have hR_has_v2 : ∀ x ∈ R, v₂ ∈ g.x.A x := fun x hxR => by
      by_cases hsAx : g.x.s ∈ g.x.A x
      · have h3 := hRs3 x hxR hsAx
        have hEq : g.x.A x = g.x.P := eq_of_subset_of_card_le (g.x.hAsub x) (by omega)
        rw [hEq]; exact hv2P
      · have h2 := hR_ge2 x hxR
        have hEq := hAc_eq_er2 g.x.hsP hsAx h2
        rw [hEq]; exact hv2er
    have hdl1 := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hv1A0 (by omega); rw [hL1] at hdl1
    have hLuse1 : v₁ ∉ g.x.S 5 → v₁ ∈ g.x.A 5 := fun h =>
      g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hv1A0 (by omega) (mem_filter.mp h5L).2 h
    have hLuse2 : v₂ ∉ g.x.S 5 → v₂ ∈ g.x.A 5 := fun h =>
      g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hv2A0 (by omega) (mem_filter.mp h5L).2 h
    have hL_le1 : (g.x.Light.filter fun cL => v₁ ∈ g.x.S cL).card ≤ 1 := (card_le_card (filter_subset _ _)).trans (by omega)
    have hc'_notR : ∀ c' ∈ g.x.Heavy, g.x.A c' = g.x.P.erase v₁ → c' ∉ R := fun c' _ hEq hc'R => by
      have hsA' : g.x.s ∈ g.x.A c' := by rw [hEq]; exact mem_erase.mpr ⟨hv1s.symm, g.x.hsP⟩
      have h3 := hRs3 c' hc'R hsA'
      have her := card_erase_of_mem hv1P; change (g.x.P.erase v₁).card = g.x.P.card - 1 at her; rw [hEq] at h3; omega
    rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · exact hv1s (g.x.hs00 v₁ hv1P h12)
    ·
      by_cases hv1S5 : v₁ ∈ g.x.S 5
      · have hav4 := h10_inS5_av4 v₁ hv1P h10 hv1S5 c₀ (hR_subH hc0R) hv1notS0
        have hdeg4 : g.x.degR R v₁ = 4 := by dsimp only [Ctx6.need] at hdl1; rw [if_neg hv1s, h10] at hdl1; omega
        have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 4 := by
          have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
          have hle : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card :=
            card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h10] at hle; exact hle
        obtain ⟨c', hc'f⟩ := card_pos.mp (by
          have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => v₁ ∈ g.x.A x); omega :
          0 < (g.x.Heavy.filter fun x => v₁ ∉ g.x.A x).card)
        have hc'H := (mem_filter.mp hc'f).1; have hv1notA' := (mem_filter.mp hc'f).2
        have hv1notS' : v₁ ∉ g.x.S c' := fun hv1S' => by
          have hne5 : c' ≠ 5 := fun h => by have := (mem_filter.mp hc'H).2; rw [h] at this; omega
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.S x).card := by
            calc 2 = ({c', 5} : Finset (Fin 6)).card := (card_pair hne5).symm
              _ ≤ _ := card_le_card fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          have := g.x.inS_card v₁; omega
        have ⟨_, _, hcap'⟩ := hH_m2 c' hc'H
        have hav4' := h10_inS5_av4 v₁ hv1P h10 hv1S5 c' hc'H hv1notS'
        have hle2 := hAc_le2_not hv1P hv1notA'
        have hsw := g.swap_nat hv1P hv1A0 (by omega) hv1notA' (by omega); rw [hAc0_3] at hsw
        have hAc'_eq := hAc_eq_er2 hv1P hv1notA' (by omega)
        have hc'notR := hc'_notR c' hc'H hAc'_eq
        have hv2A' : v₂ ∈ g.x.A c' := by rw [hAc'_eq]; exact mem_erase.mpr ⟨hv12.symm, hv2P⟩
        have h5v2 : 5 ≤ (univ.filter fun x : Fin 6 => v₂ ∈ g.x.A x).card := by
          have hnot : c' ∉ R.filter fun x => v₁ ∈ g.x.A x := fun h => hc'notR (mem_filter.mp h).1
          have hsub : insert c' (R.filter fun x => v₁ ∈ g.x.A x) ⊆ univ.filter fun x => v₂ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hv2A'⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, hR_has_v2 x (mem_filter.mp hx).1⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle; change g.x.degR R v₁ + 1 ≤ _ at hle; omega
        have hdeg2 := g.x.hAdeg v₂ hv2P; change (univ.filter fun x : Fin 6 => v₂ ∈ g.x.A x).card = g.x.need v₂ at hdeg2
        have hv2_le10 : g.x.d2 v₂ ≤ 10 := by
          rcases g.x.P_bounds.2.2.1 v₂ hv2P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact absurd (g.x.hs00 v₂ hv2P h) hv2s
          · omega
          · omega
          · omega
        rw [hdeg2] at h5v2; dsimp only [Ctx6.need] at h5v2; rw [if_neg hv2s] at h5v2; omega
      ·
        have hL0 : (g.x.Light.filter fun cL => v₁ ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hv1S5, card_empty]
        have hdeg_le3 : g.x.degR R v₁ ≤ 3 := by dsimp only [Ctx6.need] at hdl1; rw [if_neg hv1s, h10, hL0] at hdl1; omega
        have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 3 := by
          have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₁ ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ⊆ univ.filter fun x => v₁ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse1 hv1S5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
          have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h10] at hle; omega
        have hSinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x).card ≤ 1 := by
          have := g.x.inS_card v₁
          exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
        obtain ⟨c', hc's⟩ := card_pos.mp (by
          have hsub := union_subset (filter_subset (fun x => v₁ ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v₁ ∈ g.x.S x) g.x.Heavy)
          have hle := (card_union_le (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)).trans (by omega : _ ≤ 4)
          rw [card_sdiff_of_subset hsub]; omega :
          0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x))).card)
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have hv1notA' : v₁ ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
        have hv1notS' : v₁ ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
        have hav_ge3 : 3 ≤ g.x.avail v₁ c₀ := by have := hm2_swap_ge2 (hR_subH hc0R) hc'H hv1A0 (by omega) hv1notA' hv1notS'; omega
        have hdeg3 : g.x.degR R v₁ = 3 := by omega
        have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
        have hadd := g.x.avail_add_avail v₁ (c₁ := c₀) (c₂ := c') (fun h => hv1notA' (h ▸ hv1A0)) hv1notS0 hv1notS'; rw [hm0, hm', h10] at hadd
        have hle2 := hAc_le2_not hv1P hv1notA'
        have hsw := g.swap_nat hv1P hv1A0 (by omega) hv1notA' (by omega); rw [hAc0_3] at hsw
        have hAc'_eq := hAc_eq_er2 hv1P hv1notA' (by omega)
        have hc'notR := hc'_notR c' hc'H hAc'_eq
        have hv2A' : v₂ ∈ g.x.A c' := by rw [hAc'_eq]; exact mem_erase.mpr ⟨hv12.symm, hv2P⟩
        have hnot : c' ∉ R.filter fun x => v₁ ∈ g.x.A x := fun h => hc'notR (mem_filter.mp h).1
        have h4v2 : 4 ≤ (g.x.Heavy.filter fun x => v₂ ∈ g.x.A x).card := by
          have hsub : insert c' (R.filter fun x => v₁ ∈ g.x.A x) ⊆ g.x.Heavy.filter fun x => v₂ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨hc'H, hv2A'⟩) (fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, hR_has_v2 x (mem_filter.mp hx).1⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle; change g.x.degR R v₁ + 1 ≤ _ at hle; omega
        have hdeg2 := g.x.hAdeg v₂ hv2P; change (univ.filter fun x : Fin 6 => v₂ ∈ g.x.A x).card = g.x.need v₂ at hdeg2
        have hv2_10 : g.x.d2 v₂ = 10 := by
          have hle := h4v2.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          rw [hdeg2] at hle
          rcases g.x.P_bounds.2.2.1 v₂ hv2P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact absurd (g.x.hs00 v₂ hv2P h) hv2s
          · exact h
          · dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, h] at hle; omega
          · dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, h] at hle; omega
        by_cases hv2S5 : v₂ ∈ g.x.S 5
        · have hav2_4 := h10_inS5_av4 v₂ hv2P hv2_10 hv2S5 c₀ (hR_subH hc0R) (g.x.not_mem_S_of_mem_A hv2A0)
          have hdeg2_le3 : g.x.degR R v₂ ≤ 3 := by
            have hnotc' : c' ∉ R.filter fun x => v₂ ∈ g.x.A x := fun h => hc'notR (mem_filter.mp h).1
            have hsub : insert c' (R.filter fun x => v₂ ∈ g.x.A x) ⊆ univ.filter fun x => v₂ ∈ g.x.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hv2A'⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_insert_of_notMem hnotc', hdeg2] at hle
            change g.x.degR R v₂ + 1 ≤ g.x.need v₂ at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, hv2_10] at hle; omega
          omega
        · have hv2A5 := hLuse2 hv2S5
          have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₂ ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₂ ∈ g.x.A x) ⊆ univ.filter fun x => v₂ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hv2A5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, hdeg2] at hle
          dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, hv2_10] at hle; omega
    ·
      have hv1S5 : v₁ ∈ g.x.S 5 := by
        by_contra hnot5
        have hL0 : (g.x.Light.filter fun cL => v₁ ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hnot5, card_empty]
        have hdeg_le2 : g.x.degR R v₁ ≤ 2 := by dsimp only [Ctx6.need] at hdl1; rw [if_neg hv1s, h9, hL0] at hdl1; omega
        have hav2 : g.x.avail v₁ c₀ = 2 := by have := g.x.avail_ge2_of_d2_ge9_w8 hv1P (by omega) hw0_8 hv1notS0; omega
        have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 2 := by
          have hnot5' : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₁ ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ⊆ univ.filter fun x => v₁ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse1 hnot5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5'] at hle
          have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h9] at hle; omega
        have hSinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x).card ≤ 1 := by
          have := g.x.inS_card v₁
          exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
        obtain ⟨c', hc's⟩ := card_pos.mp (by
          have hsub := union_subset (filter_subset (fun x => v₁ ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v₁ ∈ g.x.S x) g.x.Heavy)
          have hle := (card_union_le (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)).trans (by omega : _ ≤ 3)
          rw [card_sdiff_of_subset hsub]; omega :
          0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x))).card)
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have := hm2_swap_ge2 (hR_subH hc0R) hc'H hv1A0 (by omega)
          (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩)))
          (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))); omega
      have hw5_4 := g.x.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp h5L).2 hv1S5
      have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 3 := by
        have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
        have hle : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card :=
          card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h9] at hle; exact hle
      obtain ⟨c₁', hc1'f, c₂', hc2'f, hne12'⟩ := one_lt_card.mp (by
        have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => v₁ ∈ g.x.A x); omega :
        1 < (g.x.Heavy.filter fun x => v₁ ∉ g.x.A x).card)
      have hc1'H := (mem_filter.mp hc1'f).1; have hv1notA1 := (mem_filter.mp hc1'f).2
      have hc2'H := (mem_filter.mp hc2'f).1; have hv1notA2 := (mem_filter.mp hc2'f).2
      have hnotS_H : ∀ x ∈ g.x.Heavy, v₁ ∉ g.x.S x := fun x hxH hv1Sx => by
        have hne5 : x ≠ 5 := fun h => by have := (mem_filter.mp hxH).2; rw [h] at this; omega
        have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v₁ ∈ g.x.S y).card := by
          calc 2 = ({x, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
            _ ≤ _ := card_le_card fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have := g.x.inS_card v₁; omega
      have hav_ge3 : 3 ≤ g.x.avail v₁ c₀ := by have := hm2_swap_ge2 (hR_subH hc0R) hc1'H hv1A0 (by omega) hv1notA1 (hnotS_H c₁' hc1'H); omega
      have hdeg3 : g.x.degR R v₁ = 3 := by dsimp only [Ctx6.need] at hdl1; rw [if_neg hv1s, h9] at hdl1; omega
      have ⟨hm1', _, hcap1'⟩ := hH_m2 c₁' hc1'H; have ⟨hm2', _, hcap2'⟩ := hH_m2 c₂' hc2'H
      have hadd12 := g.x.avail_add_avail v₁ hne12' (hnotS_H c₁' hc1'H) (hnotS_H c₂' hc2'H); rw [hm1', hm2', h9] at hadd12
      have hex_c' : ∃ c' ∈ g.x.Heavy, g.x.A c' = g.x.P.erase v₁ := by
        by_cases h1 : 3 ≤ g.x.avail v₁ c₁'
        · have hle2 := hAc_le2_not hv1P hv1notA1
          have hsw := g.swap_nat hv1P hv1A0 (by omega) hv1notA1 (by omega); rw [hAc0_3] at hsw
          exact ⟨c₁', hc1'H, hAc_eq_er2 hv1P hv1notA1 (by omega)⟩
        · have h2 : 3 ≤ g.x.avail v₁ c₂' := by omega
          have hle2 := hAc_le2_not hv1P hv1notA2
          have hsw := g.swap_nat hv1P hv1A0 (by omega) hv1notA2 (by omega); rw [hAc0_3] at hsw
          exact ⟨c₂', hc2'H, hAc_eq_er2 hv1P hv1notA2 (by omega)⟩
      obtain ⟨c', hc'H, hAc'_eq⟩ := hex_c'
      have hc'notR := hc'_notR c' hc'H hAc'_eq
      have hv2A' : v₂ ∈ g.x.A c' := by rw [hAc'_eq]; exact mem_erase.mpr ⟨hv12.symm, hv2P⟩
      have hnot : c' ∉ R.filter fun x => v₁ ∈ g.x.A x := fun h => hc'notR (mem_filter.mp h).1
      have h4v2 : 4 ≤ (g.x.Heavy.filter fun x => v₂ ∈ g.x.A x).card := by
        have hsub : insert c' (R.filter fun x => v₁ ∈ g.x.A x) ⊆ g.x.Heavy.filter fun x => v₂ ∈ g.x.A x :=
          insert_subset (mem_filter.mpr ⟨hc'H, hv2A'⟩) (fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, hR_has_v2 x (mem_filter.mp hx).1⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot] at hle; change g.x.degR R v₁ + 1 ≤ _ at hle; omega
      have hdeg2 := g.x.hAdeg v₂ hv2P; change (univ.filter fun x : Fin 6 => v₂ ∈ g.x.A x).card = g.x.need v₂ at hdeg2
      have hv2_10 : g.x.d2 v₂ = 10 ∧ g.x.d4 v₂ = 0 := by
        have hle := h4v2.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        rw [hdeg2] at hle
        rcases g.x.P_bounds.2.2.1 v₂ hv2P with ⟨_, _, h⟩ | ⟨h4', _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact absurd (g.x.hs00 v₂ hv2P h) hv2s
        · exact ⟨h, h4'⟩
        · dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, h] at hle; omega
        · dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, h] at hle; omega
      have hv2notS5 : v₂ ∉ g.x.S 5 := fun h => by have := g.x.w_eq3_of_mem_S_light_d4_0 hv2_10.2 (mem_filter.mp h5L).2 h; omega
      have hv2A5 := hLuse2 hv2notS5
      have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₂ ∈ g.x.A x := fun h => by
        have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₂ ∈ g.x.A x) ⊆ univ.filter fun x => v₂ ∈ g.x.A x :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hv2A5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, hdeg2] at hle
      dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, hv2_10.1] at hle; omega
    ·
      have hv1S5 : v₁ ∈ g.x.S 5 := by
        by_contra hnot5
        have hL0 : (g.x.Light.filter fun cL => v₁ ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hnot5, card_empty]
        have hav1 : g.x.avail v₁ c₀ = 1 := by
          have hav1_pos : 1 ≤ g.x.avail v₁ c₀ := g.x.hAval c₀ v₁ hv1A0
          dsimp only [Ctx6.need] at hdl1; rw [if_neg hv1s, h8, hL0] at hdl1; omega
        have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 1 := by
          have hnot5' : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₁ ∈ g.x.A x := fun h => by
            have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ⊆ univ.filter fun x => v₁ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hLuse1 hnot5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5'] at hle
          have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
          rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h8] at hle; omega
        have hSinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x).card ≤ 2 := by
          have := g.x.inS_card v₁
          exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
        obtain ⟨c', hc's⟩ := card_pos.mp (by
          have hsub := union_subset (filter_subset (fun x => v₁ ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v₁ ∈ g.x.S x) g.x.Heavy)
          have hle := (card_union_le (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)).trans (by omega : _ ≤ 3)
          rw [card_sdiff_of_subset hsub]; omega :
          0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x))).card)
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have := hm2_swap_ge2 (hR_subH hc0R) hc'H hv1A0 (by omega)
          (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩)))
          (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))); omega
      have hav2 := h8_inS5_av2 v₁ hv1P h8 hv1S5 c₀ (hR_subH hc0R) hv1notS0
      have hdeg2 : g.x.degR R v₁ = 2 := by dsimp only [Ctx6.need] at hdl1; rw [if_neg hv1s, h8] at hdl1; omega
      have hav_eq2 : g.x.avail v₁ c₀ = 2 := by omega
      have hAinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ 2 := by
        have hdeg := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg
        have hle : (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card :=
          card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h8] at hle; exact hle
      have hSinH : (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x).card ≤ 1 := by
        have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₁ ∈ g.x.S x := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x) ⊆ univ.filter fun x => v₁ ∈ g.x.S x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hv1S5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, g.x.inS_card v₁] at hle; omega
      obtain ⟨c₁', hc1's, c₂', hc2's, hne12'⟩ := one_lt_card.mp (by
        have hsub := union_subset (filter_subset (fun x => v₁ ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => v₁ ∈ g.x.S x) g.x.Heavy)
        have hle := (card_union_le (g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)).trans (by omega : _ ≤ 3)
        rw [card_sdiff_of_subset hsub]; omega :
        1 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x))).card)
      have hfree_eq : ∀ c' ∈ g.x.Heavy \ ((g.x.Heavy.filter fun x => v₁ ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => v₁ ∈ g.x.S x)),
          g.x.A c' = g.x.P.erase v₁ ∧ c' ∉ R := fun c' hc's => by
        have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
        have hv1notA' : v₁ ∉ g.x.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩))
        have hv1notS' : v₁ ∉ g.x.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))
        have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
        have hadd := g.x.avail_add_avail v₁ (c₁ := c₀) (c₂ := c') (fun h => hv1notA' (h ▸ hv1A0)) hv1notS0 hv1notS'; rw [hm0, hm', h8, hav_eq2] at hadd
        have hle2 := hAc_le2_not hv1P hv1notA'
        have hsw := g.swap_nat hv1P hv1A0 (by omega) hv1notA' (by omega); rw [hAc0_3, hav_eq2] at hsw
        have hEq := hAc_eq_er2 hv1P hv1notA' (by omega)
        exact ⟨hEq, hc'_notR c' hc'H hEq⟩
      have ⟨hAc1'_eq, hc1'notR⟩ := hfree_eq c₁' hc1's
      have ⟨hAc2'_eq, hc2'notR⟩ := hfree_eq c₂' hc2's
      have hv2A1' : v₂ ∈ g.x.A c₁' := by rw [hAc1'_eq]; exact mem_erase.mpr ⟨hv12.symm, hv2P⟩
      have hv2A2' : v₂ ∈ g.x.A c₂' := by rw [hAc2'_eq]; exact mem_erase.mpr ⟨hv12.symm, hv2P⟩
      have hdisjR12 : Disjoint (R.filter fun x => v₁ ∈ g.x.A x) ({c₁', c₂'} : Finset (Fin 6)) :=
        disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl <;> [exact hc1'notR (mem_filter.mp h1).1; exact hc2'notR (mem_filter.mp h1).1]
      have h4v2 : 4 ≤ (g.x.Heavy.filter fun x => v₂ ∈ g.x.A x).card := by
        have hsub : (R.filter fun x => v₁ ∈ g.x.A x) ∪ {c₁', c₂'} ⊆ g.x.Heavy.filter fun x => v₂ ∈ g.x.A x :=
          union_subset (fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, hR_has_v2 x (mem_filter.mp hx).1⟩)
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;>
              [exact mem_filter.mpr ⟨(mem_sdiff.mp hc1's).1, hv2A1'⟩; exact mem_filter.mpr ⟨(mem_sdiff.mp hc2's).1, hv2A2'⟩])
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisjR12, card_pair hne12'] at hle
        change g.x.degR R v₁ + 2 ≤ _ at hle; omega
      have hdeg2_v2 := g.x.hAdeg v₂ hv2P; change (univ.filter fun x : Fin 6 => v₂ ∈ g.x.A x).card = g.x.need v₂ at hdeg2_v2
      have hv2_10 : g.x.d2 v₂ = 10 := by
        have hle := h4v2.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        rw [hdeg2_v2] at hle
        rcases g.x.P_bounds.2.2.1 v₂ hv2P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact absurd (g.x.hs00 v₂ hv2P h) hv2s
        · exact h
        · dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, h] at hle; omega
        · dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, h] at hle; omega
      by_cases hv2S5 : v₂ ∈ g.x.S 5
      · have hav2_4 := h10_inS5_av4 v₂ hv2P hv2_10 hv2S5 c₀ (hR_subH hc0R) (g.x.not_mem_S_of_mem_A hv2A0)
        have hdisj2 : Disjoint (R.filter fun x => v₂ ∈ g.x.A x) ({c₁', c₂'} : Finset (Fin 6)) :=
          disjoint_left.mpr fun x h1 h2 => by
            simp only [mem_insert, mem_singleton] at h2
            rcases h2 with rfl | rfl <;> [exact hc1'notR (mem_filter.mp h1).1; exact hc2'notR (mem_filter.mp h1).1]
        have hsub : (R.filter fun x => v₂ ∈ g.x.A x) ∪ {c₁', c₂'} ⊆ univ.filter fun x => v₂ ∈ g.x.A x :=
          union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj2, card_pair hne12', hdeg2_v2] at hle
        change g.x.degR R v₂ + 2 ≤ g.x.need v₂ at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, hv2_10] at hle; omega
      · have hv2A5 := hLuse2 hv2S5
        have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => v₂ ∈ g.x.A x := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => v₂ ∈ g.x.A x) ⊆ univ.filter fun x => v₂ ∈ g.x.A x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hv2A5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, hdeg2_v2] at hle
        dsimp only [Ctx6.need] at hle; rw [if_neg hv2s, hv2_10] at hle; omega
  have hRs3_of_le10 : g.x.d2 g.x.s ≤ 10 → ∀ x ∈ R, g.x.s ∈ g.x.A x → (g.x.A x).card = 3 :=
    fun hs10 x hxR hsAx => by
      by_contra hne3; have h2 : (g.x.A x).card = 2 := by have := hR_ge2 x hxR; have := hAc_le3 x; omega
      obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
      have hbx1 : bx = 1 := by
        by_cases h0 : bx = 0
        · rw [h0] at hbx_ge
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 0).card)
          exact False.elim (hno_b0 x hxR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega))
        · omega
      rw [hbx1] at hbx_ge
      have hBeq : ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 1) = g.x.A x :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hsm : g.x.s ∈ (g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 1 := hBeq.symm ▸ hsAx
      exact hs_notB1 hs10 x hxR (by omega) hsAx (mem_filter.mp hsm).2
  have hex_b2_of_le10 : g.x.d2 g.x.s ≤ 10 → ∃ c ∈ R, (g.x.A c).card = 3 ∧
      ∀ v ∈ g.x.P, g.x.avail v c ≤ g.x.degR R v + 1 := fun hs10 => by
    have hsPR : g.x.s ∈ g.x.PR R := by
      have hPR_eq : g.x.PR R = g.x.P := eq_of_subset_of_card_le
        (biUnion_subset.mpr fun x _ => g.x.hAsub x) (by omega)
      rw [hPR_eq]; exact g.x.hsP
    obtain ⟨c, hcR, hsAc⟩ := mem_biUnion.mp hsPR
    have hAc3 := hRs3_of_le10 hs10 c hcR hsAc
    have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    have hb_ne0 : b ≠ 0 := fun h0 => by
      rw [h0] at hb_ge
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 0).card)
      exact hno_b0 c hcR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)
    by_cases hb1 : b = 1
    · rw [hb1] at hb_ge
      have hsnotB : g.x.s ∉ (g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1 := fun h =>
        hs_notB1 hs10 c hcR (by omega) hsAc (mem_filter.mp h).2
      have hB_eq : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1) = g.x.P.erase g.x.s := by
        have hsub : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1) ⊆ g.x.P.erase g.x.s :=
          fun w hw => mem_erase.mpr ⟨fun h => hsnotB (h ▸ hw), g.x.hAsub c (mem_filter.mp hw).1⟩
        exact eq_of_subset_of_card_le hsub (by omega)
      have hv1m : v₁ ∈ (g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1 := hB_eq.symm ▸ hv1er
      have hv2m : v₂ ∈ (g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1 := hB_eq.symm ▸ hv2er
      exact False.elim (hkill_b1_AcP (hRs3_of_le10 hs10) c hcR hAc3
        (by have := (mem_filter.mp hv1m).2; omega) (by have := (mem_filter.mp hv2m).2; omega))
    · have hb2 : b = 2 := by omega
      rw [hb2] at hb_ge
      have hBeq : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 2) = g.x.P := by
        rw [hAc_eqP] at hb_ge ⊢; exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP3]; exact hb_ge)
      exact ⟨c, hcR, hAc3, fun v hvP => by have := (mem_filter.mp (hBeq.symm ▸ hvP)).2; omega⟩
  rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨hs4, hs3, hs12⟩ | ⟨hs4, hs3, hs10⟩ | ⟨hs4, hs3, hs9⟩ | ⟨hs4, hs3, hs8⟩
  ·
    have hsnotS_all : ∀ x : Fin 6, g.x.s ∉ g.x.S x := fun x hx => by
      have := (card_pos (s := univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y)).mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
      rw [g.x.inS_card g.x.s] at this; omega
    have hs_av_eq : ∀ x : Fin 6, g.x.avail g.x.s x = 12 - g.x.w x := fun x => by
      have h1 := g.x.avail_ge_sub g.x.s x (hsnotS_all x)
      have h2 := g.x.avail_le_12_sub g.x.s x (hsnotS_all x); omega
    have hsA5 : g.x.s ∈ g.x.A 5 := by
      by_contra hnot5
      have hs_inH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).Nonempty := by
        apply card_pos.mp
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        have hsub : univ.filter (fun x : Fin 6 => g.x.s ∈ g.x.A x) ⊆ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x :=
          fun x hx => by
            have hx5 : x ≠ 5 := fun h => hnot5 (h ▸ (mem_filter.mp hx).2)
            have hxH : x ∈ g.x.Heavy := by
              by_contra hnotH
              have hle4 : g.x.w x ≤ 4 := by have := g.x.w_ne5 x; have : ¬ 6 ≤ g.x.w x := fun h => hnotH (mem_filter.mpr ⟨mem_univ x, h⟩); omega
              exact hx5 (mem_singleton.mp (hLeq5 ▸ mem_filter.mpr ⟨mem_univ x, hle4⟩))
            exact mem_filter.mpr ⟨hxH, (mem_filter.mp hx).2⟩
        have hle := card_le_card hsub; rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs12] at hle; omega
      obtain ⟨c, hc⟩ := hs_inH
      have hcH := (mem_filter.mp hc).1; have hsAc := (mem_filter.mp hc).2
      have hA5_le2 := hAc_le2_not g.x.hsP hnot5
      have hcap5 : (g.x.A 5).card + 1 ≤ g.x.cap 5 := by dsimp only [Ctx6.cap]; omega
      have hpos : 1 ≤ (g.x.A c).card := card_pos.mpr ⟨g.x.s, hsAc⟩
      have hav5 := hs_av_eq 5; have havc := hs_av_eq c; have hwc6 := (mem_filter.mp hcH).2
      have hsw := g.swap_nat g.x.hsP hsAc (by omega) hnot5 hcap5; omega
    let Hs := g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x
    have hHs_card : Hs.card = 4 := by
      have hnot5 : (5 : Fin 6) ∉ Hs := fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      have heq : insert (5 : Fin 6) Hs = univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x := by
        ext x; simp only [mem_insert, Hs, mem_filter, mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨_, h⟩) <;> assumption
        · intro h; by_cases hx5 : x = 5
          · exact Or.inl hx5
          · right; refine ⟨?_, h⟩
            by_contra hnotH; have := g.x.w_ne5 x
            have hL : x ∈ g.x.Light := mem_filter.mpr ⟨mem_univ x, by omega⟩
            exact hx5 (mem_singleton.mp (hLeq5 ▸ hL))
      have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
      have hc := congrArg Finset.card heq; rw [card_insert_of_notMem hnot5, hdeg] at hc
      dsimp only [Ctx6.need] at hc; rw [if_pos rfl, hs12] at hc; omega
    obtain ⟨c₅, hc5eq⟩ := card_eq_one.mp (by
      have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => g.x.s ∈ g.x.A x)
      change Hs.card + _ = g.x.Heavy.card at this; omega :
      (g.x.Heavy.filter fun x => g.x.s ∉ g.x.A x).card = 1)
    have hc5f : c₅ ∈ g.x.Heavy.filter fun x => g.x.s ∉ g.x.A x := hc5eq ▸ mem_singleton_self c₅
    have hc5H := (mem_filter.mp hc5f).1; have hsnotA5 := (mem_filter.mp hc5f).2
    have hHs_eq_er : Hs = g.x.Heavy.erase c₅ := by
      ext x; constructor
      · intro h; exact mem_erase.mpr ⟨fun heq => hsnotA5 (heq ▸ (mem_filter.mp h).2), (mem_filter.mp h).1⟩
      · intro h; have hxH := (mem_erase.mp h).2; have hxne := (mem_erase.mp h).1
        refine mem_filter.mpr ⟨hxH, ?_⟩
        by_contra hnot; exact hxne (mem_singleton.mp (hc5eq ▸ mem_filter.mpr ⟨hxH, hnot⟩))
    by_cases hdeg_le3 : g.x.degR R g.x.s ≤ 3
    ·
      have hRs3 : ∀ x ∈ R, g.x.s ∈ g.x.A x → (g.x.A x).card = 3 := fun x hxR hsAx => by
        by_contra hne3; have h2 : (g.x.A x).card = 2 := by have := hR_ge2 x hxR; have := hAc_le3 x; omega
        obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
        have hbx1 : bx = 1 := by
          by_cases h0 : bx = 0
          · rw [h0] at hbx_ge
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 0).card)
            exact False.elim (hno_b0 x hxR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega))
          · omega
        rw [hbx1] at hbx_ge
        have hBeq : ((g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 1) = g.x.A x :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hsm : g.x.s ∈ (g.x.A x).filter fun w => g.x.avail w x + 1 ≤ g.x.degR R w + 1 := hBeq.symm ▸ hsAx
        have hsb := (mem_filter.mp hsm).2; have ⟨_, hwx8, _⟩ := hH_m2 x (hR_subH hxR); have := hs_av_eq x; omega
      have hsPR : g.x.s ∈ g.x.PR R := by
        have hPR_eq : g.x.PR R = g.x.P := eq_of_subset_of_card_le (biUnion_subset.mpr fun x _ => g.x.hAsub x) (by omega)
        rw [hPR_eq]; exact g.x.hsP
      have hex_c0 : ∃ c₀ ∈ R, (g.x.A c₀).card = 3 ∧
          g.x.avail v₁ c₀ ≤ g.x.degR R v₁ ∧ g.x.avail v₂ c₀ ≤ g.x.degR R v₂ := by
        by_cases hdeg3 : g.x.degR R g.x.s = 3
        ·
          have hsub8 : ((R.filter fun x => g.x.s ∈ g.x.A x).filter fun x => g.x.w x = 8) ⊆
              g.x.Heavy.filter fun x => g.x.w x = 8 := fun x hx =>
            mem_filter.mpr ⟨hR_subH (mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
          have hle2 := (card_le_card hsub8).trans hHeavy_w8_le2
          obtain ⟨c₀, hc0f⟩ := card_pos.mp (by
            have := card_filter_add_card_filter_not (s := R.filter fun x => g.x.s ∈ g.x.A x) (p := fun x => g.x.w x = 8)
            change _ + _ = g.x.degR R g.x.s at this; omega :
            0 < ((R.filter fun x => g.x.s ∈ g.x.A x).filter fun x => ¬ g.x.w x = 8).card)
          have hc0R := (mem_filter.mp (mem_filter.mp hc0f).1).1
          have hsAc0 := (mem_filter.mp (mem_filter.mp hc0f).1).2
          have hne8 := (mem_filter.mp hc0f).2
          have ⟨_, hw0_8, _⟩ := hH_m2 c₀ (hR_subH hc0R)
          have hav5 : 5 ≤ g.x.avail g.x.s c₀ := by have := hs_av_eq c₀; omega
          have hAc0_3 := hRs3 c₀ hc0R hsAc0
          obtain ⟨b0, hb0_lt, hb0_ge⟩ := g.x.stuck_witness hc0R (hstuck c₀ hc0R)
          have hb0_ne0 : b0 ≠ 0 := fun h0 => by
            rw [h0] at hb0_ge
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + 0).card)
            exact hno_b0 c₀ hc0R w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)
          have hsnotB : g.x.s ∉ (g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + b0 := fun h => by
            have := (mem_filter.mp h).2; omega
          have hB_sub : ((g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + b0) ⊆ g.x.P.erase g.x.s :=
            fun w hw => mem_erase.mpr ⟨fun h => hsnotB (h ▸ hw), g.x.hAsub c₀ (mem_filter.mp hw).1⟩
          have hb0_1 : b0 = 1 := by have := hb0_ge.trans (card_le_card hB_sub); omega
          rw [hb0_1] at hb0_ge hB_sub
          have hB_eq := eq_of_subset_of_card_le hB_sub (by omega)
          have hv1m : v₁ ∈ (g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + 1 := hB_eq.symm ▸ hv1er
          have hv2m : v₂ ∈ (g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + 1 := hB_eq.symm ▸ hv2er
          exact ⟨c₀, hc0R, hAc0_3, by have := (mem_filter.mp hv1m).2; omega, by have := (mem_filter.mp hv2m).2; omega⟩
        ·
          obtain ⟨c₀, hc0R, hsAc0⟩ := mem_biUnion.mp hsPR
          have ⟨_, hw0_8, _⟩ := hH_m2 c₀ (hR_subH hc0R)
          have hav4 : 4 ≤ g.x.avail g.x.s c₀ := by have := hs_av_eq c₀; omega
          have hAc0_3 := hRs3 c₀ hc0R hsAc0
          obtain ⟨b0, hb0_lt, hb0_ge⟩ := g.x.stuck_witness hc0R (hstuck c₀ hc0R)
          have hb0_ne0 : b0 ≠ 0 := fun h0 => by
            rw [h0] at hb0_ge
            obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + 0).card)
            exact hno_b0 c₀ hc0R w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)
          have hsnotB : g.x.s ∉ (g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + b0 := fun h => by
            have := (mem_filter.mp h).2; omega
          have hB_sub : ((g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + b0) ⊆ g.x.P.erase g.x.s :=
            fun w hw => mem_erase.mpr ⟨fun h => hsnotB (h ▸ hw), g.x.hAsub c₀ (mem_filter.mp hw).1⟩
          have hb0_1 : b0 = 1 := by have := hb0_ge.trans (card_le_card hB_sub); omega
          rw [hb0_1] at hb0_ge hB_sub
          have hB_eq := eq_of_subset_of_card_le hB_sub (by omega)
          have hv1m : v₁ ∈ (g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + 1 := hB_eq.symm ▸ hv1er
          have hv2m : v₂ ∈ (g.x.A c₀).filter fun w => g.x.avail w c₀ + 1 ≤ g.x.degR R w + 1 := hB_eq.symm ▸ hv2er
          exact ⟨c₀, hc0R, hAc0_3, by have := (mem_filter.mp hv1m).2; omega, by have := (mem_filter.mp hv2m).2; omega⟩
      obtain ⟨c₀, hc0R, hAc0_3, hv1b, hv2b⟩ := hex_c0
      exact False.elim (hkill_b1_AcP hRs3 c₀ hc0R hAc0_3 hv1b hv2b)
    ·
      have hdeg4 : g.x.degR R g.x.s = 4 := by
        have hle : g.x.degR R g.x.s ≤ Hs.card :=
          card_le_card fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
        omega
      have hHs_subR : Hs ⊆ R := by
        have heq : R.filter (fun x => g.x.s ∈ g.x.A x) = Hs :=
          eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩) (by change Hs.card ≤ g.x.degR R g.x.s; omega)
        intro x hx; exact (mem_filter.mp (heq.symm ▸ hx)).1
      have hHs_le7_AcP : ∀ c ∈ Hs, g.x.w c ≤ 7 → g.x.A c = g.x.P ∧
          (∃ b, 1 ≤ b ∧ b ≤ 2 ∧ g.x.avail v₁ c + 1 ≤ g.x.degR R v₁ + b ∧ g.x.avail v₂ c + 1 ≤ g.x.degR R v₂ + b ∧
            (b = 2 → g.x.w c = 7)) := fun c hcHs hwc7 => by
        have hcR := hHs_subR hcHs; have hsAc := (mem_filter.mp hcHs).2
        have hav5 : 5 ≤ g.x.avail g.x.s c := by have := hs_av_eq c; omega
        obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
        have hb_ne0 : b ≠ 0 := fun h0 => by
          rw [h0] at hb_ge
          obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 0).card)
          exact hno_b0 c hcR w (mem_filter.mp hw).1 (by have := (mem_filter.mp hw).2; omega)
        by_cases hb1 : b = 1
        · rw [hb1] at hb_ge
          have hsnotB : g.x.s ∉ (g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1 := fun h => by
            have := (mem_filter.mp h).2; omega
          have hB_sub : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1) ⊆ (g.x.A c).erase g.x.s :=
            fun w hw => mem_erase.mpr ⟨fun h => hsnotB (h ▸ hw), (mem_filter.mp hw).1⟩
          have hAc3 : (g.x.A c).card = 3 := by
            have hle := hb_ge.trans ((card_le_card hB_sub).trans (by rw [card_erase_of_mem hsAc]))
            have := hAc_le3 c; omega
          have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
          have hB_eq : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1) = g.x.P.erase g.x.s := by
            have hB_sub' : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 1) ⊆ g.x.P.erase g.x.s := by
              rw [← hAc_eqP]; exact hB_sub
            exact eq_of_subset_of_card_le hB_sub' (by omega)
          have hv1m := hB_eq.symm ▸ hv1er; have hv2m := hB_eq.symm ▸ hv2er
          exact ⟨hAc_eqP, 1, by omega, by omega, (mem_filter.mp hv1m).2, (mem_filter.mp hv2m).2, fun h => by omega⟩
        · have hb2 : b = 2 := by have := hAc_le3 c; omega
          have hAc3 : (g.x.A c).card = 3 := by have := hAc_le3 c; omega
          have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
          rw [hb2] at hb_ge
          have hB_eq : ((g.x.A c).filter fun w => g.x.avail w c + 1 ≤ g.x.degR R w + 2) = g.x.P := by
            rw [hAc_eqP] at hb_ge ⊢; exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP3]; exact hb_ge)
          have hsP' : g.x.s ∈ g.x.P := g.x.hsP
          have hsm := hB_eq.symm ▸ hsP'; have hv1m := hB_eq.symm ▸ hv1P; have hv2m := hB_eq.symm ▸ hv2P
          have hsb := (mem_filter.mp hsm).2
          have hwc7e : g.x.w c = 7 := by have := hs_av_eq c; omega
          exact ⟨hAc_eqP, 2, by omega, by omega, (mem_filter.mp hv1m).2, (mem_filter.mp hv2m).2, fun _ => hwc7e⟩
      have hHs_card2_w8 : ∀ c ∈ Hs, (g.x.A c).card = 2 → g.x.w c = 8 := fun c hcHs h2 => by
        by_contra hne8
        have ⟨_, hwc8, _⟩ := hH_m2 c (mem_filter.mp hcHs).1
        have hEq := (hHs_le7_AcP c hcHs (by omega)).1; rw [hEq, hP3] at h2; omega
      by_cases hAc5_0 : (g.x.A c₅).card = 0
      ·
        have hHs_le7_w6 : ∀ c ∈ Hs, g.x.w c ≤ 7 → g.x.w c₅ = 8 ∧ g.x.w c = 6 := fun c hcHs hwc7 => by
          have hAc_eqP := (hHs_le7_AcP c hcHs hwc7).1
          have hAc3 : (g.x.A c).card = 3 := by rw [hAc_eqP, hP3]
          have ⟨_, hwc5_8, hcap5⟩ := hH_m2 c₅ hc5H
          have hwc6 := (mem_filter.mp (mem_filter.mp hcHs).1).2
          have havc := hs_av_eq c; have hav5 := hs_av_eq c₅
          have hsw := g.swap_nat g.x.hsP (mem_filter.mp hcHs).2 (by omega) hsnotA5 (by omega)
          rw [hAc3, hAc5_0] at hsw; omega
        have hHs_le7_ge2 : 2 ≤ (Hs.filter fun c => g.x.w c ≤ 7).card := by
          have hsub8 : (Hs.filter fun c => ¬ g.x.w c ≤ 7) ⊆ g.x.Heavy.filter fun c => g.x.w c = 8 := fun c hc => by
            have hcH := (mem_filter.mp (mem_filter.mp hc).1).1; have hgt := (mem_filter.mp hc).2
            have ⟨_, h8, _⟩ := hH_m2 c hcH; exact mem_filter.mpr ⟨hcH, by omega⟩
          have hsp := card_filter_add_card_filter_not (s := Hs) (p := fun c => g.x.w c ≤ 7)
          have := (card_le_card hsub8).trans hHeavy_w8_le2; omega
        obtain ⟨c_ex, hc_ex⟩ := card_pos.mp (by omega : 0 < (Hs.filter fun c => g.x.w c ≤ 7).card)
        have hwc5_8 := (hHs_le7_w6 c_ex (mem_filter.mp hc_ex).1 (mem_filter.mp hc_ex).2).1
        have hHs_w6_ge3 : 3 ≤ (Hs.filter fun c => g.x.w c = 6).card := by
          have hsub8 : insert c₅ (Hs.filter fun c => ¬ g.x.w c ≤ 7) ⊆ g.x.Heavy.filter fun c => g.x.w c = 8 :=
            insert_subset (mem_filter.mpr ⟨hc5H, hwc5_8⟩) fun c hc => by
              have hcH := (mem_filter.mp (mem_filter.mp hc).1).1; have hgt := (mem_filter.mp hc).2
              have ⟨_, h8, _⟩ := hH_m2 c hcH; exact mem_filter.mpr ⟨hcH, by omega⟩
          have hc5not : c₅ ∉ Hs.filter fun c => ¬ g.x.w c ≤ 7 := fun h => hsnotA5 (mem_filter.mp (mem_filter.mp h).1).2
          have hle1 : (Hs.filter fun c => ¬ g.x.w c ≤ 7).card ≤ 1 := by
            have := (card_le_card hsub8).trans hHeavy_w8_le2; rw [card_insert_of_notMem hc5not] at this; omega
          have hsp := card_filter_add_card_filter_not (s := Hs) (p := fun c => g.x.w c ≤ 7)
          have hsub6 : (Hs.filter fun c => g.x.w c ≤ 7) ⊆ Hs.filter fun c => g.x.w c = 6 := fun c hc =>
            mem_filter.mpr ⟨(mem_filter.mp hc).1, (hHs_le7_w6 c (mem_filter.mp hc).1 (mem_filter.mp hc).2).2⟩
          exact (by omega : 3 ≤ (Hs.filter fun c => g.x.w c ≤ 7).card).trans (card_le_card hsub6)
        have hw5_4 : g.x.w 5 = 4 := by
          have hdisjHL : Disjoint g.x.Heavy g.x.Light := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have huHL : g.x.Heavy ∪ g.x.Light = univ := by
            ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
          have hsum_w := g.x.sum_w; rw [← huHL, sum_union hdisjHL, hLeq5, sum_singleton] at hsum_w
          have hadd5 := add_sum_erase g.x.Heavy g.x.w hc5H
          rw [← hHs_eq_er] at hadd5
          have hsp := sum_filter_add_sum_filter_not Hs (fun c => g.x.w c = 6) g.x.w
          have hsp_c := card_filter_add_card_filter_not (s := Hs) (p := fun c => g.x.w c = 6)
          have h1 : ∑ c ∈ Hs.filter (fun c => g.x.w c = 6), g.x.w c ≤ (Hs.filter fun c => g.x.w c = 6).card * 6 := by
            rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun c hc => (mem_filter.mp hc).2.le
          have h2 : ∑ c ∈ Hs.filter (fun c => ¬ g.x.w c = 6), g.x.w c ≤ (Hs.filter fun c => ¬ g.x.w c = 6).card * 8 := by
            rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun c hc => (hH_m2 c (mem_filter.mp (mem_filter.mp hc).1).1).2.1
          omega
        obtain ⟨c₁, hc1f⟩ := card_pos.mp (by omega : 0 < (Hs.filter fun c => g.x.w c = 6).card)
        have hc1Hs := (mem_filter.mp hc1f).1; have hwc1_6 := (mem_filter.mp hc1f).2
        have ⟨hAc1_eqP, b1, hb1_ge1, hb1_le2, hv1b1, _, hb1_w7⟩ := hHs_le7_AcP c₁ hc1Hs (by omega)
        have hb1_1 : b1 = 1 := by by_contra hne; have := hb1_w7 (by omega); omega
        have h3v1 : 3 ≤ g.x.degR R v₁ := by
          have hsub : (Hs.filter fun c => g.x.w c = 6) ⊆ R.filter fun c => v₁ ∈ g.x.A c := fun c hc => by
            have hEq := (hHs_le7_AcP c (mem_filter.mp hc).1 (by have := (mem_filter.mp hc).2; omega)).1
            exact mem_filter.mpr ⟨hHs_subR (mem_filter.mp hc).1, by rw [hEq]; exact hv1P⟩
          exact hHs_w6_ge3.trans (card_le_card hsub)
        have hv1Ac1 : v₁ ∈ g.x.A c₁ := by rw [hAc1_eqP]; exact hv1P
        have hv1notA5 : v₁ ∉ g.x.A c₅ := fun h => by have := card_pos.mpr ⟨v₁, h⟩; omega
        have hdeg1 := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg1
        rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · exact False.elim (hv1s (g.x.hs00 v₁ hv1P h12))
        ·
          have hv1notS5 : v₁ ∉ g.x.S 5 := fun h => by have := g.x.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp h5L).2 h; omega
          have hv1A5 : v₁ ∈ g.x.A 5 :=
            g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by rw [hAc1_eqP, hP3]; omega)
              hv1Ac1 (by omega) (mem_filter.mp h5L).2 hv1notS5
          have hnot5 : (5 : Fin 6) ∉ R.filter fun x => v₁ ∈ g.x.A x := fun h => by have := hR_heavy 5 (mem_filter.mp h).1; omega
          have hsub : insert (5 : Fin 6) (R.filter fun x => v₁ ∈ g.x.A x) ⊆ univ.filter fun x => v₁ ∈ g.x.A x :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, hv1A5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, hdeg1] at hle
          have hav4 : 4 ≤ g.x.avail v₁ c₁ := by have := g.x.avail_ge_sub v₁ c₁ (g.x.not_mem_S_of_mem_A hv1Ac1); omega
          change g.x.degR R v₁ + 1 ≤ g.x.need v₁ at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h10] at hle; omega
        ·
          have hdeg_eq3 : g.x.degR R v₁ = 3 := by
            have hle := g.x.degR_le_need R hv1P; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h9] at hle; omega
          have hav3 : g.x.avail v₁ c₁ = 3 := by have := g.x.avail_ge_sub v₁ c₁ (g.x.not_mem_S_of_mem_A hv1Ac1); omega
          have hv1S5 : v₁ ∈ g.x.S 5 := by
            by_contra hnot5
            have hv1A5 : v₁ ∈ g.x.A 5 :=
              g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by rw [hAc1_eqP, hP3]; omega)
                hv1Ac1 (by omega) (mem_filter.mp h5L).2 hnot5
            have hnot5' : (5 : Fin 6) ∉ R.filter fun x => v₁ ∈ g.x.A x := fun h => by have := hR_heavy 5 (mem_filter.mp h).1; omega
            have hsub : insert (5 : Fin 6) (R.filter fun x => v₁ ∈ g.x.A x) ⊆ univ.filter fun x => v₁ ∈ g.x.A x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hv1A5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5', hdeg1] at hle
            change g.x.degR R v₁ + 1 ≤ g.x.need v₁ at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h9] at hle; omega
          have hv1notSc5 : v₁ ∉ g.x.S c₅ := fun hS5 => by
            have hne5 : c₅ ≠ 5 := fun h => by have := (mem_filter.mp hc5H).2; rw [h] at this; omega
            have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.S x).card := by
              calc 2 = ({c₅, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
                _ ≤ _ := card_le_card fun x hx => by
                    simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
            have := g.x.inS_card v₁; omega
          have ⟨_, hwc5_8', hcap5⟩ := hH_m2 c₅ hc5H
          have hav5 := g.x.avail_ge2_of_d2_ge9_w8 hv1P (by omega) hwc5_8' hv1notSc5
          have hsw := g.swap_nat hv1P hv1Ac1 (by omega) hv1notA5 (by omega)
          rw [hAc1_eqP, hP3, hAc5_0, hav3] at hsw; omega
        · have hle := g.x.degR_le_need R hv1P; dsimp only [Ctx6.need] at hle; rw [if_neg hv1s, h8] at hle; omega
      ·
        obtain ⟨u, huAc5⟩ := card_pos.mp (by omega : 0 < (g.x.A c₅).card)
        have huP := g.x.hAsub c₅ huAc5
        have hus : u ≠ g.x.s := fun h => hsnotA5 (h ▸ huAc5)
        have huer : u ∈ g.x.P.erase g.x.s := mem_erase.mpr ⟨hus, huP⟩
        obtain ⟨w, hwer⟩ := card_pos.mp (by rw [card_erase_of_mem huer, her2]; omega : 0 < ((g.x.P.erase g.x.s).erase u).card)
        have hwu := (mem_erase.mp hwer).1; have hws := (mem_erase.mp (mem_erase.mp hwer).2).1
        have hwP := mem_of_mem_erase (mem_erase.mp hwer).2
        have hPer_uw : g.x.P.erase g.x.s = {u, w} := by
          have hsub : ({u, w} : Block13) ⊆ g.x.P.erase g.x.s := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> [exact huer; exact (mem_erase.mp hwer).2]
          exact (eq_of_subset_of_card_le hsub (by rw [card_pair hwu.symm, her2])).symm
        obtain ⟨c₁, hc1f, c₂, hc2f, hne12⟩ := one_lt_card.mp (by
          have hsub8 : (Hs.filter fun c => ¬ g.x.w c ≤ 7) ⊆ g.x.Heavy.filter fun c => g.x.w c = 8 := fun c hc => by
            have hcH := (mem_filter.mp (mem_filter.mp hc).1).1; have hgt := (mem_filter.mp hc).2
            have ⟨_, h8, _⟩ := hH_m2 c hcH; exact mem_filter.mpr ⟨hcH, by omega⟩
          have hsp := card_filter_add_card_filter_not (s := Hs) (p := fun c => g.x.w c ≤ 7)
          have := (card_le_card hsub8).trans hHeavy_w8_le2; omega :
          1 < (Hs.filter fun c => g.x.w c ≤ 7).card)
        have hc1Hs := (mem_filter.mp hc1f).1; have hwc1_7 := (mem_filter.mp hc1f).2
        have hc2Hs := (mem_filter.mp hc2f).1; have hwc2_7 := (mem_filter.mp hc2f).2
        have ⟨hAc1_eqP, b1, hb1_ge1, hb1_le2, hv1b1, hv2b1, hb1_w7⟩ := hHs_le7_AcP c₁ hc1Hs hwc1_7
        have ⟨hAc2_eqP, b2, hb2_ge1, hb2_le2, hv1b2, hv2b2, hb2_w7⟩ := hHs_le7_AcP c₂ hc2Hs hwc2_7
        have hub1 : g.x.avail u c₁ + 1 ≤ g.x.degR R u + b1 := by
          have : u = v₁ ∨ u = v₂ := by
            have := hPer_eq ▸ huer; simp only [mem_insert, mem_singleton] at this; exact this
          rcases this with rfl | rfl <;> assumption
        have hwb1 : g.x.avail w c₁ + 1 ≤ g.x.degR R w + b1 := by
          have : w = v₁ ∨ w = v₂ := by
            have := hPer_eq ▸ (mem_erase.mp hwer).2; simp only [mem_insert, mem_singleton] at this; exact this
          rcases this with rfl | rfl <;> assumption
        have hub2 : g.x.avail u c₂ + 1 ≤ g.x.degR R u + b2 := by
          have : u = v₁ ∨ u = v₂ := by
            have := hPer_eq ▸ huer; simp only [mem_insert, mem_singleton] at this; exact this
          rcases this with rfl | rfl <;> assumption
        have huAc1 : u ∈ g.x.A c₁ := by rw [hAc1_eqP]; exact huP
        have huAc2 : u ∈ g.x.A c₂ := by rw [hAc2_eqP]; exact huP
        have hwAc1 : w ∈ g.x.A c₁ := by rw [hAc1_eqP]; exact hwP
        have hwAc2 : w ∈ g.x.A c₂ := by rw [hAc2_eqP]; exact hwP
        have hc2_er1 : c₂ ∈ Hs.erase c₁ := mem_erase.mpr ⟨hne12.symm, hc2Hs⟩
        obtain ⟨c₃, c₄, hne34, hHs34⟩ := card_eq_two.mp (by
          rw [card_erase_of_mem hc2_er1, card_erase_of_mem hc1Hs, hHs_card] : ((Hs.erase c₁).erase c₂).card = 2)
        have hc3er : c₃ ∈ (Hs.erase c₁).erase c₂ := hHs34 ▸ mem_insert_self c₃ {c₄}
        have hc4er : c₄ ∈ (Hs.erase c₁).erase c₂ := hHs34 ▸ mem_insert_of_mem (mem_singleton_self c₄)
        have hc3Hs : c₃ ∈ Hs := (mem_erase.mp (mem_erase.mp hc3er).2).2
        have hc4Hs : c₄ ∈ Hs := (mem_erase.mp (mem_erase.mp hc4er).2).2
        have h1ne5 : c₁ ≠ c₅ := fun h => hsnotA5 (h ▸ (mem_filter.mp hc1Hs).2)
        have h2ne5 : c₂ ≠ c₅ := fun h => hsnotA5 (h ▸ (mem_filter.mp hc2Hs).2)
        have h3ne5 : c₃ ≠ c₅ := fun h => hsnotA5 (h ▸ (mem_filter.mp hc3Hs).2)
        have h4ne5 : c₄ ≠ c₅ := fun h => hsnotA5 (h ▸ (mem_filter.mp hc4Hs).2)
        have h3ne1 : c₃ ≠ c₁ := (mem_erase.mp (mem_erase.mp hc3er).2).1
        have h3ne2 : c₃ ≠ c₂ := (mem_erase.mp hc3er).1
        have h4ne1 : c₄ ≠ c₁ := (mem_erase.mp (mem_erase.mp hc4er).2).1
        have h4ne2 : c₄ ≠ c₂ := (mem_erase.mp hc4er).1
        have hsum_w6 : g.x.w c₁ + g.x.w c₂ + g.x.w c₃ + g.x.w c₄ + g.x.w c₅ + g.x.w 5 = 38 := by
          have huniv : ({c₁, c₂, c₃, c₄, c₅, 5} : Finset (Fin 6)) = univ := by
            refine eq_of_subset_of_card_le (subset_univ _) ?_
            have h1_5 : c₁ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc1Hs).1).2; rw [h] at this; omega
            have h2_5 : c₂ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc2Hs).1).2; rw [h] at this; omega
            have h3_5 : c₃ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc3Hs).1).2; rw [h] at this; omega
            have h4_5 : c₄ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc4Hs).1).2; rw [h] at this; omega
            have h5_5 : c₅ ≠ 5 := fun h => by have := (mem_filter.mp hc5H).2; rw [h] at this; omega
            rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm, h4ne1.symm, h1ne5, h1_5]),
                card_insert_of_notMem (by simp [h3ne2.symm, h4ne2.symm, h2ne5, h2_5]),
                card_insert_of_notMem (by simp [hne34, h3ne5, h3_5]),
                card_insert_of_notMem (by simp [h4ne5, h4_5]),
                card_pair h5_5, card_univ, Fintype.card_fin]
          have h1_5 : c₁ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc1Hs).1).2; rw [h] at this; omega
          have h2_5 : c₂ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc2Hs).1).2; rw [h] at this; omega
          have h3_5 : c₃ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc3Hs).1).2; rw [h] at this; omega
          have h4_5 : c₄ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc4Hs).1).2; rw [h] at this; omega
          have h5_5 : c₅ ≠ 5 := fun h => by have := (mem_filter.mp hc5H).2; rw [h] at this; omega
          have hsw := g.x.sum_w; rw [← huniv,
            sum_insert (by simp [hne12, h3ne1.symm, h4ne1.symm, h1ne5, h1_5]),
            sum_insert (by simp [h3ne2.symm, h4ne2.symm, h2ne5, h2_5]),
            sum_insert (by simp [hne34, h3ne5, h3_5]),
            sum_insert (by simp [h4ne5, h4_5]), sum_pair h5_5] at hsw; omega
        have hnotu_w8 : ∀ x ∈ Hs, u ∉ g.x.A x → g.x.w x = 8 ∧ w ∈ g.x.A x := fun x hxHs hunotx => by
          have h2x := hR_ge2 x (hHs_subR hxHs)
          have hle2 := hAc_le2_not huP hunotx
          have hEq := hAc_eq_er2 huP hunotx h2x
          have hw8 := hHs_card2_w8 x hxHs (by omega)
          exact ⟨hw8, by rw [hEq]; exact mem_erase.mpr ⟨hwu, hwP⟩⟩
        have hdegu := g.x.hAdeg u huP; change (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card = g.x.need u at hdegu
        have hdegw := g.x.hAdeg w hwP; change (univ.filter fun x : Fin 6 => w ∈ g.x.A x).card = g.x.need w at hdegw
        have hw_le10 : g.x.d2 w ≤ 10 := by
          rcases g.x.P_bounds.2.2.1 w hwP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
          · exact absurd (g.x.hs00 w hwP h) hws
          · omega
          · omega
          · omega
        rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨hu4, hu3, hu10⟩ | ⟨hu4, hu3, hu9⟩ | ⟨hu4, hu3, hu8⟩
        · exact False.elim (hus (g.x.hs00 u huP h12))
        ·
          by_cases huS5 : u ∈ g.x.S 5
          ·
            have hw5_3 := g.x.w_eq3_of_mem_S_light_d4_0 hu4 (mem_filter.mp h5L).2 huS5
            have hu_notboth : ¬ (u ∈ g.x.A c₃ ∧ u ∈ g.x.A c₄) := fun ⟨h3, h4⟩ => by
              have h5 : 5 ≤ (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card := by
                calc 5 = ({c₁, c₂, c₃, c₄, c₅} : Finset (Fin 6)).card := by
                      rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm, h4ne1.symm, h1ne5]),
                          card_insert_of_notMem (by simp [h3ne2.symm, h4ne2.symm, h2ne5]),
                          card_insert_of_notMem (by simp [hne34, h3ne5]), card_pair h4ne5]
                  _ ≤ _ := card_le_card fun x hx => by
                      simp only [mem_insert, mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
              rw [hdegu] at h5; dsimp only [Ctx6.need] at h5; rw [if_neg hus, hu10] at h5; omega
            have hu_one : u ∈ g.x.A c₃ ∨ u ∈ g.x.A c₄ := by
              by_contra hnot; push Not at hnot
              have hsub : univ.filter (fun x : Fin 6 => u ∈ g.x.A x) ⊆ {c₁, c₂, c₅} := fun x hx => by
                have huAx := (mem_filter.mp hx).2
                have hx5 : x ≠ 5 := fun h => g.x.not_mem_S_of_mem_A (h ▸ huAx) huS5
                have hxH : x ∈ g.x.Heavy := by
                  by_contra hnotH; have := g.x.w_ne5 x
                  have hle4 : g.x.w x ≤ 4 := by by_contra hgt; exact hnotH (mem_filter.mpr ⟨mem_univ x, by omega⟩)
                  exact hx5 (mem_singleton.mp (hLeq5 ▸ mem_filter.mpr ⟨mem_univ x, hle4⟩))
                by_cases hxc5 : x = c₅
                · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr hxc5))
                · have hxHs : x ∈ Hs := hHs_eq_er.symm ▸ mem_erase.mpr ⟨hxc5, hxH⟩
                  by_cases hx1 : x = c₁
                  · exact mem_insert.mpr (Or.inl hx1)
                  · by_cases hx2 : x = c₂
                    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hx2))
                    · have hm : x ∈ ({c₃, c₄} : Finset (Fin 6)) := hHs34 ▸ mem_erase.mpr ⟨hx2, mem_erase.mpr ⟨hx1, hxHs⟩⟩
                      simp only [mem_insert, mem_singleton] at hm
                      rcases hm with rfl | rfl <;> [exact absurd huAx hnot.1; exact absurd huAx hnot.2]
              have hle := (card_le_card hsub).trans (card_le_three)
              rw [hdegu] at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hus, hu10] at hle; omega
            have hkill_sym : ∀ ca cb : Fin 6, ca ∈ Hs → cb ∈ Hs → ca ≠ cb →
                ca ≠ c₁ → ca ≠ c₂ → cb ≠ c₁ → cb ≠ c₂ → ca ≠ c₅ → cb ≠ c₅ →
                g.x.w c₁ + g.x.w c₂ + g.x.w ca + g.x.w cb + g.x.w c₅ + g.x.w 5 = 38 →
                u ∈ g.x.A ca → u ∉ g.x.A cb → False :=
              fun ca cb hcaHs hcbHs hneab ha1 ha2 hb1 hb2 ha5 hb5 hsum_ab huAca hunotcb => by
                have ⟨hwcb8, hwAcb⟩ := hnotu_w8 cb hcbHs hunotcb
                by_cases hc5R : c₅ ∈ R
                ·
                  have hAc5_eq : g.x.A c₅ = {u, w} := by
                    have h2 := hR_ge2 c₅ hc5R; rw [← hPer_uw]; exact hAc_eq_er2 g.x.hsP hsnotA5 h2
                  have hwAc5 : w ∈ g.x.A c₅ := hAc5_eq ▸ mem_insert_of_mem (mem_singleton_self w)
                  have hw_notAca : w ∉ g.x.A ca := fun hwAca => by
                    have h5w : 5 ≤ (univ.filter fun x : Fin 6 => w ∈ g.x.A x).card := by
                      calc 5 = ({c₁, c₂, ca, cb, c₅} : Finset (Fin 6)).card := by
                            rw [card_insert_of_notMem (by simp [hne12, ha1.symm, hb1.symm, h1ne5]),
                                card_insert_of_notMem (by simp [ha2.symm, hb2.symm, h2ne5]),
                                card_insert_of_notMem (by simp [hneab, ha5]), card_pair hb5]
                        _ ≤ _ := card_le_card fun x hx => by
                            simp only [mem_insert, mem_singleton] at hx
                            rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
                    rw [hdegw] at h5w; dsimp only [Ctx6.need] at h5w; rw [if_neg hws] at h5w; omega
                  have h4w : 4 ≤ (g.x.Heavy.filter fun x => w ∈ g.x.A x).card := by
                    calc 4 = ({c₁, c₂, cb, c₅} : Finset (Fin 6)).card := by
                          rw [card_insert_of_notMem (by simp [hne12, hb1.symm, h1ne5]),
                              card_insert_of_notMem (by simp [hb2.symm, h2ne5]), card_pair hb5]
                      _ ≤ _ := card_le_card fun x hx => by
                          simp only [mem_insert, mem_singleton] at hx
                          rcases hx with rfl | rfl | rfl | rfl
                          · exact mem_filter.mpr ⟨(mem_filter.mp hc1Hs).1, hwAc1⟩
                          · exact mem_filter.mpr ⟨(mem_filter.mp hc2Hs).1, hwAc2⟩
                          · exact mem_filter.mpr ⟨(mem_filter.mp hcbHs).1, hwAcb⟩
                          · exact mem_filter.mpr ⟨hc5H, hwAc5⟩
                  have hw10 : g.x.d2 w = 10 ∧ g.x.d4 w + g.x.d3 w = 1 := by
                    have hle := h4w.trans (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                    rw [hdegw] at hle
                    rcases g.x.P_bounds.2.2.1 w hwP with ⟨_, _, h⟩ | ⟨h4', h3', h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
                    · exact absurd (g.x.hs00 w hwP h) hws
                    · exact ⟨h, by omega⟩
                    · dsimp only [Ctx6.need] at hle; rw [if_neg hws, h] at hle; omega
                    · dsimp only [Ctx6.need] at hle; rw [if_neg hws, h] at hle; omega
                  have hwnotA5 : w ∉ g.x.A 5 := fun hwA5 => by
                    have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => w ∈ g.x.A x := fun h => by
                      have := (mem_filter.mp (mem_filter.mp h).1).2; omega
                    have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => w ∈ g.x.A x) ⊆ univ.filter fun x => w ∈ g.x.A x :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, hwA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                    have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, hdegw] at hle
                    dsimp only [Ctx6.need] at hle; rw [if_neg hws, hw10.1] at hle; omega
                  have hwS5 : w ∈ g.x.S 5 := by
                    by_contra hnotS5
                    exact hwnotA5 (g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb1_le2 (by rw [hAc1_eqP, hP3]; omega)
                      hwAc1 hwb1 (mem_filter.mp h5L).2 hnotS5)
                  have hab_cb : g.x.a cb = 2 := by
                    have := g.x.hw_eq cb; have ⟨hmcb, _, _⟩ := hH_m2 cb (mem_filter.mp hcbHs).1; dsimp only [Ctx6.m] at hmcb; omega
                  obtain ⟨B1, hB1f, B2, hB2f, hB12⟩ := one_lt_card.mp (by rw [← g.x.ha_def cb]; omega :
                    1 < (g.x.L3.attach.filter fun A => g.x.c3 A = cb ∧ A.1.card = 4).card)
                  have hB1c := (mem_filter.mp hB1f).2.1; have hB1_4 := (mem_filter.mp hB1f).2.2
                  have hB2c := (mem_filter.mp hB2f).2.1; have hB2_4 := (mem_filter.mp hB2f).2.2
                  obtain ⟨y1, hy1⟩ := g.x.hw2_inter cb 5 B1 hB1c (by omega)
                  obtain ⟨y2, hy2⟩ := g.x.hw2_inter cb 5 B2 hB2c (by omega)
                  have hy1B1 := (mem_inter.mp hy1).1; have hy1S5 := (mem_inter.mp hy1).2
                  have hy2B2 := (mem_inter.mp hy2).1; have hy2S5 := (mem_inter.mp hy2).2
                  have hy12 : y1 ≠ y2 := fun heq => g.x.hc3 B1 B2 hB12 ⟨y1, mem_inter.mpr ⟨hy1B1, heq ▸ hy2B2⟩⟩ (hB1c.trans hB2c.symm)
                  have hy1Scb : y1 ∈ g.x.S cb := g.x.hS_def cb ▸ mem_biUnion.mpr ⟨B1, mem_filter.mpr ⟨mem_attach _ _, hB1c⟩, hy1B1⟩
                  have hy2Scb : y2 ∈ g.x.S cb := g.x.hS_def cb ▸ mem_biUnion.mpr ⟨B2, mem_filter.mpr ⟨mem_attach _ _, hB2c⟩, hy2B2⟩
                  have hu_notScb : u ∉ g.x.S cb := fun huScb => by
                    have hcb5 : cb ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hcbHs).1).2; rw [h] at this; omega
                    have h2 : 2 ≤ (univ.filter fun x : Fin 6 => u ∈ g.x.S x).card := by
                      calc 2 = ({cb, 5} : Finset (Fin 6)).card := (card_pair hcb5).symm
                        _ ≤ _ := card_le_card fun x hx => by
                            simp only [mem_insert, mem_singleton] at hx
                            rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
                    have := g.x.inS_card u; omega
                  have hw_notScb : w ∉ g.x.S cb := fun hwScb => by
                    have hcb5 : cb ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hcbHs).1).2; rw [h] at this; omega
                    have h2 : 2 ≤ (univ.filter fun x : Fin 6 => w ∈ g.x.S x).card := by
                      calc 2 = ({cb, 5} : Finset (Fin 6)).card := (card_pair hcb5).symm
                        _ ≤ _ := card_le_card fun x hx => by
                            simp only [mem_insert, mem_singleton] at hx
                            rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
                    have := g.x.inS_card w; omega
                  have hsub4 : ({u, w, y1, y2} : Block13) ⊆ g.x.S 5 := fun x hx => by
                    simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl | rfl | rfl <;> assumption
                  have hy1u : y1 ≠ u := fun h => hu_notScb (h ▸ hy1Scb)
                  have hy2u : y2 ≠ u := fun h => hu_notScb (h ▸ hy2Scb)
                  have hy1w : y1 ≠ w := fun h => hw_notScb (h ▸ hy1Scb)
                  have hy2w : y2 ≠ w := fun h => hw_notScb (h ▸ hy2Scb)
                  have h4c : ({u, w, y1, y2} : Block13).card = 4 := by
                    rw [card_insert_of_notMem (by simp [hwu.symm, hy1u.symm, hy2u.symm]),
                        card_insert_of_notMem (by simp [hy1w.symm, hy2w.symm]), card_pair hy12]
                  have := h4c.symm.trans_le (card_le_card hsub4); rw [← g.x.hw_def 5] at this; omega
                ·
                  have hdeg_u_le3 : g.x.degR R u ≤ 3 := by
                    have hnotc5 : c₅ ∉ R.filter fun x => u ∈ g.x.A x := fun h => hc5R (mem_filter.mp h).1
                    have hsub : insert c₅ (R.filter fun x => u ∈ g.x.A x) ⊆ univ.filter fun x => u ∈ g.x.A x :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, huAc5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                    have hle := card_le_card hsub; rw [card_insert_of_notMem hnotc5, hdegu] at hle
                    change g.x.degR R u + 1 ≤ g.x.need u at hle; dsimp only [Ctx6.need] at hle; rw [if_neg hus, hu10] at hle; omega
                  have hav_u1 := h10_inS5_av4 u huP hu10 huS5 c₁ (mem_filter.mp hc1Hs).1 (g.x.not_mem_S_of_mem_A huAc1)
                  have hav_u2 := h10_inS5_av4 u huP hu10 huS5 c₂ (mem_filter.mp hc2Hs).1 (g.x.not_mem_S_of_mem_A huAc2)
                  have hwc1_eq7 := hb1_w7 (by omega)
                  have hwc2_eq7 := hb2_w7 (by omega)
                  have hwca6 := (mem_filter.mp (mem_filter.mp hcaHs).1).2
                  have hwc5_6 := (mem_filter.mp hc5H).2
                  have hwca_7 : g.x.w ca ≤ 7 := by omega
                  have hwc5_7 : g.x.w c₅ ≤ 7 := by omega
                  have hAca_eqP := (hHs_le7_AcP ca hcaHs hwca_7).1
                  have hwAca : w ∈ g.x.A ca := by rw [hAca_eqP]; exact hwP
                  have hAc5_2 : (g.x.A c₅).card = 2 := by
                    have hle2 := hAc_le2_not g.x.hsP hsnotA5
                    have ⟨_, _, hcap5⟩ := hH_m2 c₅ hc5H
                    have havs1 := hs_av_eq c₁; have havs5 := hs_av_eq c₅
                    have hsw := g.swap_nat g.x.hsP (mem_filter.mp hc1Hs).2 (by omega) hsnotA5 (by omega)
                    rw [hAc1_eqP, hP3] at hsw; omega
                  have hAc5_eq : g.x.A c₅ = {u, w} := by rw [← hPer_uw]; exact hAc_eq_er2 g.x.hsP hsnotA5 (by omega)
                  have hwAc5 : w ∈ g.x.A c₅ := hAc5_eq ▸ mem_insert_of_mem (mem_singleton_self w)
                  have h5w : 5 ≤ (univ.filter fun x : Fin 6 => w ∈ g.x.A x).card := by
                    calc 5 = ({c₁, c₂, ca, cb, c₅} : Finset (Fin 6)).card := by
                          rw [card_insert_of_notMem (by simp [hne12, ha1.symm, hb1.symm, h1ne5]),
                              card_insert_of_notMem (by simp [ha2.symm, hb2.symm, h2ne5]),
                              card_insert_of_notMem (by simp [hneab, ha5]), card_pair hb5]
                      _ ≤ _ := card_le_card fun x hx => by
                          simp only [mem_insert, mem_singleton] at hx
                          rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
                  rw [hdegw] at h5w; dsimp only [Ctx6.need] at h5w; rw [if_neg hws] at h5w; omega
            rcases hu_one with hu3' | hu4'
            · exact False.elim (hkill_sym c₃ c₄ hc3Hs hc4Hs hne34 h3ne1 h3ne2 h4ne1 h4ne2 h3ne5 h4ne5 hsum_w6 hu3' (fun h => hu_notboth ⟨hu3', h⟩))
            · exact False.elim (hkill_sym c₄ c₃ hc4Hs hc3Hs hne34.symm h4ne1 h4ne2 h3ne1 h3ne2 h4ne5 h3ne5 (by omega) hu4' (fun h => hu_notboth ⟨h, hu4'⟩))
          ·
            have huA5 : u ∈ g.x.A 5 :=
              g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb1_le2 (by rw [hAc1_eqP, hP3]; omega)
                huAc1 hub1 (mem_filter.mp h5L).2 huS5
            have hu_Aeq : univ.filter (fun x : Fin 6 => u ∈ g.x.A x) = {c₁, c₂, c₅, 5} := by
              have h1_5 : c₁ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc1Hs).1).2; rw [h] at this; omega
              have h2_5 : c₂ ≠ 5 := fun h => by have := (mem_filter.mp (mem_filter.mp hc2Hs).1).2; rw [h] at this; omega
              have h5_5 : c₅ ≠ 5 := fun h => by have := (mem_filter.mp hc5H).2; rw [h] at this; omega
              have h4 : ({c₁, c₂, c₅, 5} : Finset (Fin 6)).card = 4 := by
                rw [card_insert_of_notMem (by simp [hne12, h1ne5, h1_5]),
                    card_insert_of_notMem (by simp [h2ne5, h2_5]), card_pair h5_5]
              refine (eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
              · rw [hdegu, h4]; dsimp only [Ctx6.need]; rw [if_neg hus, hu10]
            have hunot3 : u ∉ g.x.A c₃ := fun h => by
              have hm : c₃ ∈ ({c₁, c₂, c₅, 5} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
              simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact h3ne1 rfl
              · exact h3ne2 rfl
              · exact h3ne5 rfl
              · have := (mem_filter.mp (mem_filter.mp hc3Hs).1).2; omega
            have hunot4 : u ∉ g.x.A c₄ := fun h => by
              have hm : c₄ ∈ ({c₁, c₂, c₅, 5} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
              simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact h4ne1 rfl
              · exact h4ne2 rfl
              · exact h4ne5 rfl
              · have := (mem_filter.mp (mem_filter.mp hc4Hs).1).2; omega
            have ⟨hwc3_8, hwAc3⟩ := hnotu_w8 c₃ hc3Hs hunot3
            have ⟨hwc4_8, hwAc4⟩ := hnotu_w8 c₄ hc4Hs hunot4
            by_cases hc5R : c₅ ∈ R
            · have hAc5_eq : g.x.A c₅ = {u, w} := by rw [← hPer_uw]; exact hAc_eq_er2 g.x.hsP hsnotA5 (hR_ge2 c₅ hc5R)
              have hwAc5 : w ∈ g.x.A c₅ := hAc5_eq ▸ mem_insert_of_mem (mem_singleton_self w)
              have h5w : 5 ≤ (univ.filter fun x : Fin 6 => w ∈ g.x.A x).card := by
                calc 5 = ({c₁, c₂, c₃, c₄, c₅} : Finset (Fin 6)).card := by
                      rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm, h4ne1.symm, h1ne5]),
                          card_insert_of_notMem (by simp [h3ne2.symm, h4ne2.symm, h2ne5]),
                          card_insert_of_notMem (by simp [hne34, h3ne5]), card_pair h4ne5]
                  _ ≤ _ := card_le_card fun x hx => by
                      simp only [mem_insert, mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
              rw [hdegw] at h5w; dsimp only [Ctx6.need] at h5w; rw [if_neg hws] at h5w; omega
            ·
              have hdeg_u_le2 : g.x.degR R u ≤ 2 := by
                have hsub : R.filter (fun x => u ∈ g.x.A x) ⊆ {c₁, c₂} := fun x hx => by
                  have hm : x ∈ ({c₁, c₂, c₅, 5} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
                  simp only [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl | rfl | rfl
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_singleton_self _)
                  · exact absurd (mem_filter.mp hx).1 hc5R
                  · have := hR_heavy 5 (mem_filter.mp hx).1; omega
                exact (card_le_card hsub).trans (by rw [card_pair hne12])
              have hwc1_7e : g.x.w c₁ = 7 := by have := g.x.avail_ge_sub u c₁ (g.x.not_mem_S_of_mem_A huAc1); omega
              have hwc2_7e : g.x.w c₂ = 7 := by have := g.x.avail_ge_sub u c₂ (g.x.not_mem_S_of_mem_A huAc2); omega
              have hwc5_6 := (mem_filter.mp hc5H).2; omega
        ·
          have hu_Aeq : univ.filter (fun x : Fin 6 => u ∈ g.x.A x) = {c₁, c₂, c₅} := by
            have h3 : ({c₁, c₂, c₅} : Finset (Fin 6)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hne12, h1ne5]), card_pair h2ne5]
            refine (eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
            · rw [hdegu, h3]; dsimp only [Ctx6.need]; rw [if_neg hus, hu9]
          have huS5 : u ∈ g.x.S 5 := by
            by_contra hnotS5
            have huA5 : u ∈ g.x.A 5 :=
              g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb1_le2 (by rw [hAc1_eqP, hP3]; omega)
                huAc1 hub1 (mem_filter.mp h5L).2 hnotS5
            have hm : (5 : Fin 6) ∈ ({c₁, c₂, c₅} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, huA5⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h | h
            · have := (mem_filter.mp (mem_filter.mp hc1Hs).1).2; rw [← h] at this; omega
            · have := (mem_filter.mp (mem_filter.mp hc2Hs).1).2; rw [← h] at this; omega
            · have := (mem_filter.mp hc5H).2; rw [← h] at this; omega
          have hw5_4 := g.x.w_eq4_of_mem_S_light_d3_0 hu3 (mem_filter.mp h5L).2 huS5
          have hunot3 : u ∉ g.x.A c₃ := fun h => by
            have hm : c₃ ∈ ({c₁, c₂, c₅} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> [exact h3ne1 rfl; exact h3ne2 rfl; exact h3ne5 rfl]
          have hunot4 : u ∉ g.x.A c₄ := fun h => by
            have hm : c₄ ∈ ({c₁, c₂, c₅} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> [exact h4ne1 rfl; exact h4ne2 rfl; exact h4ne5 rfl]
          have ⟨hwc3_8, hwAc3⟩ := hnotu_w8 c₃ hc3Hs hunot3
          have ⟨hwc4_8, hwAc4⟩ := hnotu_w8 c₄ hc4Hs hunot4
          have hwc1_6 : g.x.w c₁ = 6 := by
            have := (mem_filter.mp (mem_filter.mp hc1Hs).1).2; have := (mem_filter.mp (mem_filter.mp hc2Hs).1).2
            have := (mem_filter.mp hc5H).2; omega
          have hb1_1 : b1 = 1 := by by_contra hne; have := hb1_w7 (by omega); omega
          have hav_u1_3 : 3 ≤ g.x.avail u c₁ := by have := g.x.avail_ge_sub u c₁ (g.x.not_mem_S_of_mem_A huAc1); omega
          have hc5R : c₅ ∈ R := by
            by_contra hnotR
            have hsub : R.filter (fun x => u ∈ g.x.A x) ⊆ {c₁, c₂} := fun x hx => by
              have hm : x ∈ ({c₁, c₂, c₅} : Finset (Fin 6)) := hu_Aeq ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
              simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact mem_insert_self _ _
              · exact mem_insert_of_mem (mem_singleton_self _)
              · exact absurd (mem_filter.mp hx).1 hnotR
            have hle2 := (card_le_card hsub).trans (by rw [card_pair hne12]); change g.x.degR R u ≤ 2 at hle2; omega
          have hAc5_eq : g.x.A c₅ = {u, w} := by rw [← hPer_uw]; exact hAc_eq_er2 g.x.hsP hsnotA5 (hR_ge2 c₅ hc5R)
          have hwAc5 : w ∈ g.x.A c₅ := hAc5_eq ▸ mem_insert_of_mem (mem_singleton_self w)
          have h5w : 5 ≤ (univ.filter fun x : Fin 6 => w ∈ g.x.A x).card := by
            calc 5 = ({c₁, c₂, c₃, c₄, c₅} : Finset (Fin 6)).card := by
                  rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm, h4ne1.symm, h1ne5]),
                      card_insert_of_notMem (by simp [h3ne2.symm, h4ne2.symm, h2ne5]),
                      card_insert_of_notMem (by simp [hne34, h3ne5]), card_pair h4ne5]
              _ ≤ _ := card_le_card fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          rw [hdegw] at h5w; dsimp only [Ctx6.need] at h5w; rw [if_neg hws] at h5w; omega
        ·
          have h3u : 3 ≤ (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card := by
            calc 3 = ({c₁, c₂, c₅} : Finset (Fin 6)).card := by
                  rw [card_insert_of_notMem (by simp [hne12, h1ne5]), card_pair h2ne5]
              _ ≤ _ := card_le_card fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          rw [hdegu] at h3u; dsimp only [Ctx6.need] at h3u; rw [if_neg hus, hu8] at h3u; omega
  ·
    obtain ⟨c, hcR, hAc3, hav_le⟩ := hex_b2_of_le10 (by omega)
    have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
    have hsAc : g.x.s ∈ g.x.A c := by rw [hAc_eqP]; exact g.x.hsP
    have hsnotS := g.x.not_mem_S_of_mem_A hsAc
    have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hRs3 := hRs3_of_le10 (by omega)
    by_cases hsS5 : g.x.s ∈ g.x.S 5
    ·
      have hav4 := h10_inS5_av4 g.x.s g.x.hsP hs10 hsS5 c (hR_subH hcR) hsnotS
      have hdeg_le := g.x.degR_le_need R g.x.hsP; dsimp only [Ctx6.need] at hdeg_le; rw [if_pos rfl, hs10] at hdeg_le
      have hav_le_s := hav_le g.x.s g.x.hsP
      have hdeg3 : g.x.degR R g.x.s = 3 := by omega
      have hav_eq4 : g.x.avail g.x.s c = 4 := by omega
      have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card = 3 := by
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        have hle : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 3 := by
          have h0 : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card :=
            card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
          rw [hdeg] at h0; dsimp only [Ctx6.need] at h0; rw [if_pos rfl, hs10] at h0; exact h0
        have hge : 3 ≤ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card :=
          hdeg3.ge.trans (card_le_card fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
        omega
      obtain ⟨c₁', hc1'f, c₂', hc2'f, hne12'⟩ := one_lt_card.mp (by
        have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => g.x.s ∈ g.x.A x); omega :
        1 < (g.x.Heavy.filter fun x => g.x.s ∉ g.x.A x).card)
      have hc1'H := (mem_filter.mp hc1'f).1; have hsnotA1 := (mem_filter.mp hc1'f).2
      have hc2'H := (mem_filter.mp hc2'f).1; have hsnotA2 := (mem_filter.mp hc2'f).2
      have hnotS_H : ∀ x ∈ g.x.Heavy, g.x.s ∉ g.x.S x := fun x hxH hsSx => by
        have hne5 : x ≠ 5 := fun h => by have := (mem_filter.mp hxH).2; rw [h] at this; omega
        have h2 : 2 ≤ (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card := by
          calc 2 = ({x, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
            _ ≤ _ := card_le_card fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have := g.x.inS_card g.x.s; omega
      have hfree_eq : ∀ c' ∈ g.x.Heavy, g.x.s ∉ g.x.A c' → g.x.A c' = g.x.P.erase g.x.s := fun c' hc'H hsnotA' => by
        have ⟨_, _, hcap'⟩ := hH_m2 c' hc'H
        have hav4' := h10_inS5_av4 g.x.s g.x.hsP hs10 hsS5 c' hc'H (hnotS_H c' hc'H)
        have hle2 := hAc_le2_not g.x.hsP hsnotA'
        have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotA' (by omega); rw [hAc3, hav_eq4] at hsw
        exact hAc_eq_er2 g.x.hsP hsnotA' (by omega)
      have hAc1'_eq := hfree_eq c₁' hc1'H hsnotA1; have hAc2'_eq := hfree_eq c₂' hc2'H hsnotA2
      have hdisj : Disjoint (R.filter fun x => g.x.s ∈ g.x.A x) ({c₁', c₂'} : Finset (Fin 6)) :=
        disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl <;> [exact hsnotA1 (mem_filter.mp h1).2; exact hsnotA2 (mem_filter.mp h1).2]
      have h5v1 : 5 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card := by
        have hsub : (R.filter fun x => g.x.s ∈ g.x.A x) ∪ {c₁', c₂'} ⊆ univ.filter fun x => v₁ ∈ g.x.A x :=
          union_subset (fun x hx => by
            have h3 := hRs3 x (mem_filter.mp hx).1 (mem_filter.mp hx).2
            have hEq : g.x.A x = g.x.P := eq_of_subset_of_card_le (g.x.hAsub x) (by omega)
            exact mem_filter.mpr ⟨mem_univ _, by rw [hEq]; exact hv1P⟩)
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
                            · exact mem_filter.mpr ⟨mem_univ _, by rw [hAc1'_eq]; exact hv1er⟩
                            · exact mem_filter.mpr ⟨mem_univ _, by rw [hAc2'_eq]; exact hv1er⟩)
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_pair hne12'] at hle
        change g.x.degR R g.x.s + 2 ≤ _ at hle; omega
      have hdeg1 := g.x.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.x.A x).card = g.x.need v₁ at hdeg1
      have hv1_10 : g.x.d2 v₁ ≤ 10 := (g.hsmax v₁ hv1P).trans (by omega)
      rw [hdeg1] at h5v1; dsimp only [Ctx6.need] at h5v1; rw [if_neg hv1s] at h5v1; omega
    ·
      have hsA5 : g.x.s ∈ g.x.A 5 :=
        g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hsAc (by have := hav_le g.x.s g.x.hsP; omega)
          (mem_filter.mp h5L).2 hsS5
      have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
        have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hsA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5] at hle
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; omega
      have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card = 1 := by
        have heq : g.x.Heavy.filter (fun x => g.x.s ∈ g.x.S x) = univ.filter fun x : Fin 6 => g.x.s ∈ g.x.S x := by
          ext x; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
          intro hsSx
          have hx5 : x ≠ 5 := fun h => hsS5 (h ▸ hsSx)
          by_contra hnotH; have := g.x.w_ne5 x
          exact hx5 (mem_singleton.mp (hLeq5 ▸ mem_filter.mpr ⟨mem_univ x, by omega⟩))
        rw [heq, g.x.inS_card g.x.s]; omega
      obtain ⟨c₅, hc5eq⟩ := card_eq_one.mp hSinH
      have hc5f : c₅ ∈ g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x := hc5eq ▸ mem_singleton_self c₅
      have hc5H := (mem_filter.mp hc5f).1; have hsSc5 := (mem_filter.mp hc5f).2
      obtain ⟨c₁', hc1's, c₂', hc2's, hne12'⟩ := one_lt_card.mp (by
        have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
        have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 3)
        rw [card_sdiff_of_subset hsub]; omega :
        1 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
      have hc1'H := (mem_sdiff.mp hc1's).1; have h1notU := (mem_sdiff.mp hc1's).2
      have hc2'H := (mem_sdiff.mp hc2's).1; have h2notU := (mem_sdiff.mp hc2's).2
      have hsnotA1 : g.x.s ∉ g.x.A c₁' := fun h => h1notU (mem_union_left _ (mem_filter.mpr ⟨hc1'H, h⟩))
      have hsnotS1 : g.x.s ∉ g.x.S c₁' := fun h => h1notU (mem_union_right _ (mem_filter.mpr ⟨hc1'H, h⟩))
      have hsnotA2 : g.x.s ∉ g.x.A c₂' := fun h => h2notU (mem_union_left _ (mem_filter.mpr ⟨hc2'H, h⟩))
      have hsnotS2 : g.x.s ∉ g.x.S c₂' := fun h => h2notU (mem_union_right _ (mem_filter.mpr ⟨hc2'H, h⟩))
      have hav3 : 3 ≤ g.x.avail g.x.s c := by have := hm2_swap_ge2 (hR_subH hcR) hc1'H hsAc (by omega) hsnotA1 hsnotS1; omega
      have hdeg2 : g.x.degR R g.x.s = 2 := by
        have hle : g.x.degR R g.x.s ≤ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card :=
          card_le_card fun x hx => mem_filter.mpr ⟨hR_subH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
        have := hav_le g.x.s g.x.hsP; omega
      have hav_eq3 : g.x.avail g.x.s c = 3 := by have := hav_le g.x.s g.x.hsP; omega
      have hfree_eq : ∀ c' ∈ g.x.Heavy, g.x.s ∉ g.x.A c' → g.x.s ∉ g.x.S c' → g.x.A c' = g.x.P.erase g.x.s :=
        fun c' hc'H hsnotA' hsnotS' => by
          have ⟨hm', _, hcap'⟩ := hH_m2 c' hc'H
          have hadd := g.x.avail_add_avail g.x.s (c₁ := c) (c₂ := c') (fun h => hsnotA' (h ▸ hsAc)) hsnotS hsnotS'; rw [hmc, hm', hs10, hav_eq3] at hadd
          have hle2 := hAc_le2_not g.x.hsP hsnotA'
          have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotA' (by omega); rw [hAc3, hav_eq3] at hsw
          exact hAc_eq_er2 g.x.hsP hsnotA' (by omega)
      have hAc1'_eq := hfree_eq c₁' hc1'H hsnotA1 hsnotS1
      have hAc2'_eq := hfree_eq c₂' hc2'H hsnotA2 hsnotS2
      have hdisj : Disjoint (R.filter fun x => g.x.s ∈ g.x.A x) ({c₁', c₂'} : Finset (Fin 6)) :=
        disjoint_left.mpr fun x h1 h2 => by
          simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl <;> [exact hsnotA1 (mem_filter.mp h1).2; exact hsnotA2 (mem_filter.mp h1).2]
      have hv_Aeq : ∀ v ∈ ({v₁, v₂} : Block13), g.x.d2 v = 10 ∧
          univ.filter (fun x : Fin 6 => v ∈ g.x.A x) = (R.filter fun x => g.x.s ∈ g.x.A x) ∪ {c₁', c₂'} := fun v hv => by
        have hvP : v ∈ g.x.P := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
        have hves : v ≠ g.x.s := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
        have hsub : (R.filter fun x => g.x.s ∈ g.x.A x) ∪ {c₁', c₂'} ⊆ univ.filter fun x => v ∈ g.x.A x :=
          union_subset (fun x hx => by
            have h3 := hRs3 x (mem_filter.mp hx).1 (mem_filter.mp hx).2
            have hEq : g.x.A x = g.x.P := eq_of_subset_of_card_le (g.x.hAsub x) (by omega)
            exact mem_filter.mpr ⟨mem_univ _, by rw [hEq]; exact hvP⟩)
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
                            · exact mem_filter.mpr ⟨mem_univ _, by rw [hAc1'_eq]; exact mem_erase.mpr ⟨hves, hvP⟩⟩
                            · exact mem_filter.mpr ⟨mem_univ _, by rw [hAc2'_eq]; exact mem_erase.mpr ⟨hves, hvP⟩⟩)
        have h4 : ((R.filter fun x => g.x.s ∈ g.x.A x) ∪ {c₁', c₂'}).card = 4 := by
          rw [card_union_of_disjoint hdisj, card_pair hne12']; change g.x.degR R g.x.s + 2 = 4; omega
        have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
        have hv10 : g.x.d2 v = 10 := by
          have hle := card_le_card hsub; rw [h4, hdeg] at hle
          have hmax := g.hsmax v hvP; dsimp only [Ctx6.need] at hle; rw [if_neg hves] at hle; omega
        exact ⟨hv10, (eq_of_subset_of_card_le hsub (by rw [h4, hdeg]; dsimp only [Ctx6.need]; rw [if_neg hves, hv10])).symm⟩
      have ⟨hv1_10, hv1_Aeq⟩ := hv_Aeq v₁ (mem_insert_self v₁ {v₂})
      have ⟨_, hv2_Aeq⟩ := hv_Aeq v₂ (mem_insert_of_mem (mem_singleton_self v₂))
      have hc5_notU : c₅ ∉ (R.filter fun x => g.x.s ∈ g.x.A x) ∪ {c₁', c₂'} := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact g.x.not_mem_S_of_mem_A (mem_filter.mp h1).2 hsSc5
        · simp only [mem_insert, mem_singleton] at h2
          rcases h2 with rfl | rfl <;> [exact hsnotS1 hsSc5; exact hsnotS2 hsSc5]
      have hAc5_0 : (g.x.A c₅).card = 0 := by
        refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
        have hvP : v ∈ g.x.P := g.x.hAsub c₅ hv
        rw [hP_eq] at hvP; simp only [mem_insert, mem_singleton] at hvP
        rcases hvP with rfl | rfl | rfl
        · exact g.x.not_mem_S_of_mem_A hv hsSc5
        · exact hc5_notU (hv1_Aeq ▸ mem_filter.mpr ⟨mem_univ _, hv⟩)
        · exact hc5_notU (hv2_Aeq ▸ mem_filter.mpr ⟨mem_univ _, hv⟩)
      have hv1Ac : v₁ ∈ g.x.A c := by rw [hAc_eqP]; exact hv1P
      have hv1S5 : v₁ ∈ g.x.S 5 := by
        by_contra hnotS5
        have hv1A5 : v₁ ∈ g.x.A 5 :=
          g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hv1Ac
            (by have := hav_le v₁ hv1P; omega) (mem_filter.mp h5L).2 hnotS5
        have hm : (5 : Fin 6) ∈ (R.filter fun x => g.x.s ∈ g.x.A x) ∪ {c₁', c₂'} := by
          rw [← hv1_Aeq]; exact mem_filter.mpr ⟨mem_univ _, hv1A5⟩
        rcases mem_union.mp hm with h1 | h2
        · have := hR_heavy 5 (mem_filter.mp h1).1; omega
        · simp only [mem_insert, mem_singleton] at h2
          rcases h2 with h | h <;> [have := (mem_filter.mp hc1'H).2; have := (mem_filter.mp hc2'H).2] <;> rw [← h] at this <;> omega
      have hv1notSc5 : v₁ ∉ g.x.S c₅ := fun hv1Sc5 => by
        have hne5 : c₅ ≠ 5 := fun h => by have := (mem_filter.mp hc5H).2; rw [h] at this; omega
        have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.x.S x).card := by
          calc 2 = ({c₅, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
            _ ≤ _ := card_le_card fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
        have hd43 : g.x.d4 v₁ + g.x.d3 v₁ = 1 := by
          rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have := g.x.inS_card v₁; omega
      have hv1notAc5 : v₁ ∉ g.x.A c₅ := fun h => by have := card_pos.mpr ⟨v₁, h⟩; omega
      have ⟨_, _, hcap5⟩ := hH_m2 c₅ hc5H
      have hav1_c5 := h10_inS5_av4 v₁ hv1P hv1_10 hv1S5 c₅ hc5H hv1notSc5
      have hav1_c_le5 : g.x.avail v₁ c ≤ 5 := by
        have := hav_le v₁ hv1P; have hdeg_le := g.x.degR_le_need R hv1P
        dsimp only [Ctx6.need] at hdeg_le; rw [if_neg hv1s, hv1_10] at hdeg_le; omega
      have hsw := g.swap_nat hv1P hv1Ac (by omega) hv1notAc5 (by omega); rw [hAc3, hAc5_0] at hsw; omega
  ·
    obtain ⟨c, hcR, hAc3, hav_le⟩ := hex_b2_of_le10 (by omega)
    have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
    have hsAc : g.x.s ∈ g.x.A c := by rw [hAc_eqP]; exact g.x.hsP
    have hsnotS := g.x.not_mem_S_of_mem_A hsAc
    have ⟨hmc, hwc8, _⟩ := hH_m2 c (hR_subH hcR)
    have hav_ge2 := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hwc8 hsnotS
    have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hsAc (by have := hav_le g.x.s g.x.hsP; omega)
    rw [hL1] at hdl
    have hsS5 : g.x.s ∈ g.x.S 5 := by
      by_contra hnot5
      have hL0 : (g.x.Light.filter fun cL => g.x.s ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hnot5, card_empty]
      have hdeg1 : g.x.degR R g.x.s = 1 := by
        have := g.x.degR_pos_of_mem_A hcR hsAc; dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, hs9, hL0] at hdl; omega
      have hav_eq2 : g.x.avail g.x.s c = 2 := by have := hav_le g.x.s g.x.hsP; omega
      have hsA5 : g.x.s ∈ g.x.A 5 :=
        g.x.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hsAc
          (by have := hav_le g.x.s g.x.hsP; omega) (mem_filter.mp h5L).2 hnot5
      have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 1 := by
        have hnot5' : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x := fun h => by
          have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hsA5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5'] at hle
        have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs9] at hle; omega
      have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
        have := g.x.inS_card g.x.s
        exact (card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩).trans (by omega)
      obtain ⟨c', hc's⟩ := card_pos.mp (by
        have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
        have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 2)
        rw [card_sdiff_of_subset hsub]; omega :
        0 < (g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))).card)
      have hc'H := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
      have := hm2_swap_ge2 (hR_subH hcR) hc'H hsAc (by omega)
        (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H, h⟩)))
        (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H, h⟩))); omega
    have hnotS_H : ∀ x ∈ g.x.Heavy, g.x.s ∉ g.x.S x := fun x hxH hsSx => by
      have hne5 : x ≠ 5 := fun h => by have := (mem_filter.mp hxH).2; rw [h] at this; omega
      have h2 : 2 ≤ (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card := by
        calc 2 = ({x, 5} : Finset (Fin 6)).card := (card_pair hne5).symm
          _ ≤ _ := card_le_card fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := g.x.inS_card g.x.s; omega
    have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
      have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
      have hle : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card :=
        card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
      rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs9] at hle; exact hle
    let Free := g.x.Heavy.filter fun x => g.x.s ∉ g.x.A x
    have hFree_ge3 : 3 ≤ Free.card := by
      have := card_filter_add_card_filter_not (s := g.x.Heavy) (p := fun x => g.x.s ∈ g.x.A x)
      change _ + Free.card = g.x.Heavy.card at this; omega
    obtain ⟨c₁', hc1'F⟩ := card_pos.mp (by omega : 0 < Free.card)
    have hav3 : 3 ≤ g.x.avail g.x.s c := by
      have := hm2_swap_ge2 (hR_subH hcR) (mem_filter.mp hc1'F).1 hsAc (by omega) (mem_filter.mp hc1'F).2 (hnotS_H c₁' (mem_filter.mp hc1'F).1); omega
    have hdeg2 : g.x.degR R g.x.s = 2 := by
      have hle := g.x.degR_le_need R g.x.hsP; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs9] at hle
      have := hav_le g.x.s g.x.hsP; omega
    have hav_eq3 : g.x.avail g.x.s c = 3 := by have := hav_le g.x.s g.x.hsP; omega
    obtain ⟨c₂, hc2f⟩ := card_pos.mp (by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hsAc⟩)]; change 0 < g.x.degR R g.x.s - 1; omega :
      0 < ((R.filter fun x => g.x.s ∈ g.x.A x).erase c).card)
    have hc2_nec := (mem_erase.mp hc2f).1; have hc2R := (mem_filter.mp (mem_erase.mp hc2f).2).1
    have hsAc2 := (mem_filter.mp (mem_erase.mp hc2f).2).2
    have hAc2_ge2 := hR_ge2 c₂ hc2R
    have hF_ge1 : ∀ x ∈ Free, 1 ≤ (g.x.A x).card := fun x hx => by
      have hxH := (mem_filter.mp hx).1; have hsnotAx := (mem_filter.mp hx).2
      have ⟨_, hwx8, hcapx⟩ := hH_m2 x hxH
      have havx := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hwx8 (hnotS_H x hxH)
      have hle2 := hAc_le2_not g.x.hsP hsnotAx
      have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotAx (by omega); rw [hAc3, hav_eq3] at hsw; omega
    have hF_ge2_of3 : ∀ x ∈ Free, 3 ≤ g.x.avail g.x.s x → 2 ≤ (g.x.A x).card := fun x hx hav3' => by
      have hxH := (mem_filter.mp hx).1; have hsnotAx := (mem_filter.mp hx).2
      have ⟨_, _, hcapx⟩ := hH_m2 x hxH
      have hle2 := hAc_le2_not g.x.hsP hsnotAx
      have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotAx (by omega); rw [hAc3, hav_eq3] at hsw; omega
    have hF_le2_card : (Free.filter fun x => g.x.avail g.x.s x ≤ 2).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x₁, hx1, x₂, hx2, hne12⟩ := one_lt_card.mp (by omega : 1 < (Free.filter fun x => g.x.avail g.x.s x ≤ 2).card)
      have ⟨hm1, _, _⟩ := hH_m2 x₁ (mem_filter.mp (mem_filter.mp hx1).1).1
      have ⟨hm2, _, _⟩ := hH_m2 x₂ (mem_filter.mp (mem_filter.mp hx2).1).1
      have hadd := g.x.avail_add_avail g.x.s hne12 (hnotS_H x₁ (mem_filter.mp (mem_filter.mp hx1).1).1)
        (hnotS_H x₂ (mem_filter.mp (mem_filter.mp hx2).1).1)
      have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2; rw [hm1, hm2, hs9] at hadd; omega
    have hsumF_ge5 : 5 ≤ ∑ x ∈ Free, (g.x.A x).card := by
      have hsp := sum_filter_add_sum_filter_not Free (fun x => g.x.avail g.x.s x ≤ 2) (fun x => (g.x.A x).card)
      have hsp_c := card_filter_add_card_filter_not (s := Free) (p := fun x => g.x.avail g.x.s x ≤ 2)
      have h1 : (Free.filter fun x => g.x.avail g.x.s x ≤ 2).card ≤
          ∑ x ∈ Free.filter (fun x => g.x.avail g.x.s x ≤ 2), (g.x.A x).card := by
        calc _ = ∑ _x ∈ Free.filter (fun x => g.x.avail g.x.s x ≤ 2), 1 := by simp
          _ ≤ _ := sum_le_sum fun x hx => hF_ge1 x (mem_filter.mp hx).1
      have h2 : (Free.filter fun x => ¬ g.x.avail g.x.s x ≤ 2).card * 2 ≤
          ∑ x ∈ Free.filter (fun x => ¬ g.x.avail g.x.s x ≤ 2), (g.x.A x).card := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun x hx => hF_ge2_of3 x (mem_filter.mp hx).1 (by have := (mem_filter.mp hx).2; omega)
      omega
    have hdisj : Disjoint ({c, c₂} : Finset (Fin 6)) Free := disjoint_left.mpr fun x h1 h2 => by
      simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl | rfl <;> exact (mem_filter.mp h2).2 (by assumption)
    have hsum_all_le8 : ∑ x : Fin 6, (g.x.A x).card ≤ 8 := by
      rw [g.x.sum_Ac_eq_sum_need, hP_eq, sum_insert (by simp [hv1s.symm, hv2s.symm]), sum_pair hv12]
      have h1 := g.hsmax v₁ hv1P; have h2 := g.hsmax v₂ hv2P
      dsimp only [Ctx6.need]; rw [if_pos rfl, if_neg hv1s, if_neg hv2s, hs9]; omega
    have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ ({c, c₂} ∪ Free))
    rw [sum_union hdisj, sum_pair hc2_nec.symm, hAc3] at hle; omega
  ·
    obtain ⟨c, hcR, hAc3, hav_le⟩ := hex_b2_of_le10 (by omega)
    have hAc_eqP : g.x.A c = g.x.P := eq_of_subset_of_card_le (g.x.hAsub c) (by omega)
    have hsAc : g.x.s ∈ g.x.A c := by rw [hAc_eqP]; exact g.x.hsP
    have hsnotS := g.x.not_mem_S_of_mem_A hsAc
    have ⟨hmc, _, _⟩ := hH_m2 c (hR_subH hcR)
    have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hsAc (by have := hav_le g.x.s g.x.hsP; omega)
    rw [hL1] at hdl
    have hdeg1 : g.x.degR R g.x.s = 1 := by
      have hpos := g.x.degR_pos_of_mem_A hcR hsAc
      have hle := g.x.degR_le_need R g.x.hsP; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs8] at hle; omega
    have hsS5 : g.x.s ∈ g.x.S 5 := by
      by_contra hnot5
      have hL0 : (g.x.Light.filter fun cL => g.x.s ∈ g.x.S cL).card = 0 := by rw [hLeq5, filter_singleton, if_neg hnot5, card_empty]
      dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, hs8, hL0] at hdl; omega
    have hav2 : g.x.avail g.x.s c = 2 := by
      have hge := h8_inS5_av2 g.x.s g.x.hsP hs8 hsS5 c (hR_subH hcR) hsnotS
      have := hav_le g.x.s g.x.hsP; omega
    have hAinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card = 1 := by
      have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
      have hle : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card :=
        card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
      rw [hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs8] at hle
      have hpos : 1 ≤ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨hR_subH hcR, hsAc⟩⟩
      omega
    have hSinH : (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
      have hnot5 : (5 : Fin 6) ∉ g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x := fun h => by
        have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      have hsub : insert (5 : Fin 6) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x) ⊆ univ.filter fun x => g.x.s ∈ g.x.S x :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hsS5⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hnot5, g.x.inS_card g.x.s] at hle; omega
    let Free := g.x.Heavy \ ((g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x))
    have hFree_ge3 : 3 ≤ Free.card := by
      have hsub := union_subset (filter_subset (fun x => g.x.s ∈ g.x.A x) g.x.Heavy) (filter_subset (fun x => g.x.s ∈ g.x.S x) g.x.Heavy)
      have hle := (card_union_le (g.x.Heavy.filter fun x => g.x.s ∈ g.x.A x) (g.x.Heavy.filter fun x => g.x.s ∈ g.x.S x)).trans (by omega : _ ≤ 2)
      dsimp only [Free]; rw [card_sdiff_of_subset hsub]; omega
    have hF_ge2 : ∀ x ∈ Free, 2 ≤ (g.x.A x).card := fun x hx => by
      have hxH := (mem_sdiff.mp hx).1; have hnotU := (mem_sdiff.mp hx).2
      have hsnotAx : g.x.s ∉ g.x.A x := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hxH, h⟩))
      have hsnotSx : g.x.s ∉ g.x.S x := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hxH, h⟩))
      have ⟨_, _, hcapx⟩ := hH_m2 x hxH
      have havx := h8_inS5_av2 g.x.s g.x.hsP hs8 hsS5 x hxH hsnotSx
      have hle2 := hAc_le2_not g.x.hsP hsnotAx
      have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotAx (by omega); rw [hAc3, hav2] at hsw; omega
    have hsum_all_le5 : ∑ x : Fin 6, (g.x.A x).card ≤ 5 := by
      rw [g.x.sum_Ac_eq_sum_need, hP_eq, sum_insert (by simp [hv1s.symm, hv2s.symm]), sum_pair hv12]
      have h1 := g.hsmax v₁ hv1P; have h2 := g.hsmax v₂ hv2P
      dsimp only [Ctx6.need]; rw [if_pos rfl, if_neg hv1s, if_neg hv2s, hs8]; omega
    have hle := sum_le_sum_of_subset (f := fun x => (g.x.A x).card) (subset_univ Free)
    have hsumF : 6 ≤ ∑ x ∈ Free, (g.x.A x).card := by
      calc 6 ≤ Free.card * 2 := by omega
        _ = ∑ _x ∈ Free, 2 := by simp
        _ ≤ _ := sum_le_sum hF_ge2
    omega

private lemma pr3_contra_L1 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    (hPR3 : 3 ≤ (g.x.PR R).card) (hL1 : g.x.Light.card = 1) : False := by
  have hP4_le := g.x.P_card_le4
  have hP3_ge : 3 ≤ g.x.P.card := hPR3.trans (card_le_card (biUnion_subset.mpr fun c _ => g.x.hAsub c))
  by_cases hP4 : g.x.P.card = 4
  · exact g.pr3_contra_L1_P4 hstuck hPR3 hL1 hP4
  · exact g.pr3_contra_L1_P3 hstuck hPR3 hL1 (by omega)

private lemma pr1_ok_L1 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    {v₀ : Fin 13} (_hPR1 : g.x.PR R = {v₀}) (hL1 : g.x.Light.card = 1) :
    ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v₀ ∈ g.x.A c₁ → v₀ ∈ g.x.A c₂ →
      g.x.degR R v₀ ≤
        ((((g.x.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ g.x.S c₁) ∪
         (((g.x.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ g.x.S c₂)).card := by
  intro c₁ hc1R c₂ hc2R hne hv1 hv2
  have hR_heavy := g.x.no_light_in_R hstuck
  have hvP := g.x.hAsub c₁ hv1
  have hm1 := (g.heavy_m2_of_Light1 hL1 (hR_heavy c₁ hc1R)).1
  have hm2 := (g.heavy_m2_of_Light1 hL1 (hR_heavy c₂ hc2R)).1
  have hu := avail_union_pair_bound g.x.L g.x.L3 g.x.hL3_def g.x.hlin g.x.c3 g.x.S g.x.hS_def v₀ c₁ c₂ hne
  have hc1_eq : (g.x.L3.attach.filter fun A => g.x.c3 A = c₁).card = 2 := by
    rw [color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c₁, ← g.x.ha_def c₁, ← g.x.hb_def c₁]; exact hm1
  have hc2_eq : (g.x.L3.attach.filter fun A => g.x.c3 A = c₂).card = 2 := by
    rw [color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c₂, ← g.x.ha_def c₂, ← g.x.hb_def c₂]; exact hm2
  rw [hc1_eq, hc2_eq] at hu
  have hdeg_le := g.x.degR_le_need R hvP
  have h8 : 8 ≤ (g.x.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).card := (mem_filter.mp hvP).2
  dsimp only [Ctx6.degR, Ctx6.need, Ctx6.d2] at hdeg_le ⊢
  split_ifs at hdeg_le <;> omega

private lemma pr2_gen_ok_L1 {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.x.PR R = {v₁, v₂}) (hL1 : g.x.Light.card = 1) :
    (∃ c₀, R = {c₀} ∧ (g.x.S c₀).card = 11 ∧
      ∀ v ∈ g.x.A c₀, 1 ≤ ((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (g.x.S c₀)).card) ∨
    (2 ≤ R.card ∧
      (∀ c ∈ R, ∀ v ∈ g.x.A c,
        2 ≤ ((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (g.x.S c)).card) ∧
      (∀ v ∈ ({v₁, v₂} : Block13), ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v ∈ g.x.A c₁ → v ∈ g.x.A c₂ →
        (R.filter fun c => v ∈ g.x.A c).card + 2 ≤
          ((((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ g.x.S c₁) ∪
           (((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ g.x.S c₂)).card)) := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hR_subH : R ⊆ g.x.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  have hAc_sub : ∀ c ∈ R, g.x.A c ⊆ {v₁, v₂} := fun c hc v hv => hPR ▸ mem_biUnion.mpr ⟨c, hc, hv⟩
  have hAc_le2 : ∀ c ∈ R, (g.x.A c).card ≤ 2 := fun c hc =>
    (card_le_card (hAc_sub c hc)).trans (by rw [card_pair hv12])
  have hav2_all : ∀ c ∈ R, ∀ v ∈ g.x.A c, 2 ≤ g.x.avail v c := fun c hcR v hvA => by
    by_contra hlt
    have hvP := g.x.hAsub c hvA
    have hav1 : g.x.avail v c = 1 := by have : 1 ≤ g.x.avail v c := g.x.hAval c v hvA; omega
    have ⟨hmc, hwc8, _⟩ := g.heavy_m2_of_Light1 hL1 (hR_heavy c hcR)
    have h8 : g.x.d2 v = 8 ∧ g.x.d4 v = 0 ∧ g.x.d3 v = 2 := by
      have hge8 : 8 ≤ g.x.d2 v := (mem_filter.mp hvP).2
      have hle9 : g.x.d2 v ≤ 9 := by have := g.x.avail_ge_sub v c (g.x.not_mem_S_of_mem_A hvA); omega
      have hne9 : g.x.d2 v ≠ 9 := fun h9 => by
        have := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 (g.x.not_mem_S_of_mem_A hvA); omega
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, h8e⟩
      · omega
      · omega
      · omega
      · exact ⟨h8e, h4, h3⟩
    obtain ⟨cL, hcL⟩ := card_eq_one.mp hL1
    have hcL_mem : cL ∈ g.x.Light := hcL ▸ mem_singleton_self cL
    have hvnotSL : v ∉ g.x.S cL := fun hvSL => by
      have hwc7 : 7 ≤ g.x.w c := by have := g.x.avail_ge_sub v c (g.x.not_mem_S_of_mem_A hvA); omega
      have hb := g.avail_ge_w3_multi h8.2.1 hwc7 (g.x.not_mem_S_of_mem_A hvA)
      have h1L : 1 ≤ (g.x.Light.filter fun x => v ∈ g.x.S x).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨hcL_mem, hvSL⟩⟩
      split_ifs at hb <;> omega
    have hvAL : v ∈ g.x.A cL :=
      g.uses_light_of_avail_le_Ac hvA (by have := hAc_le2 c hcR; omega)
        (by have := card_pos.mpr ⟨v, hvA⟩; omega) (mem_filter.mp hcL_mem).2 hvnotSL
    have hne_cL : c ≠ cL := fun h => by have := hR_heavy c hcR; have := (mem_filter.mp hcL_mem).2; rw [h] at *; omega
    have hA_eq : univ.filter (fun x : Fin 6 => v ∈ g.x.A x) = {c, cL} := by
      have hsub : ({c, cL} : Finset (Fin 6)) ⊆ univ.filter fun x => v ∈ g.x.A x := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have hle2 : (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card ≤ 2 := by
        have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
        rw [hdeg]; dsimp only [Ctx6.need]; split_ifs <;> omega
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne_cL]; omega)).symm
    have hdeg1 : g.x.degR R v = 1 := by
      have hfeq : R.filter (fun x => v ∈ g.x.A x) = {c} := by
        ext x; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hxR, hvAx⟩
          have hm : x ∈ ({c, cL} : Finset (Fin 6)) := hA_eq ▸ mem_filter.mpr ⟨mem_univ _, hvAx⟩
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl
          · rfl
          · have := hR_heavy x hxR; have := (mem_filter.mp hcL_mem).2; omega
        · rintro rfl; exact ⟨hcR, hvA⟩
      dsimp only [Ctx6.degR]; rw [hfeq, card_singleton]
    have hAc_eq2 : (g.x.A c).card = 2 := by
      by_contra hne2
      have h1 : (g.x.A c).card = 1 := by have := card_pos.mpr ⟨v, hvA⟩; have := hAc_le2 c hcR; omega
      obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
      have hb0 : b = 0 := by omega
      rw [hb0] at hb_ge
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun u => g.x.avail u c + 1 ≤ g.x.degR R u + 0).card)
      have huv : u = v := by
        obtain ⟨x, hx⟩ := card_eq_one.mp h1
        exact (mem_singleton.mp (hx ▸ (mem_filter.mp hu).1)).trans (mem_singleton.mp (hx ▸ hvA)).symm
      have hle := (mem_filter.mp hu).2; rw [huv, hav1, hdeg1] at hle; omega
    have hHL := g.Light_Heavy_card
    have her4 : (g.x.Heavy.erase c).card = 4 := by rw [card_erase_of_mem (hR_subH hcR)]; omega
    have hSinH : ((g.x.Heavy.erase c).filter fun x => v ∈ g.x.S x).card ≤ 2 := by
      calc _ ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card :=
            card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
        _ = 2 := by rw [g.x.inS_card v, h8.2.1, h8.2.2]
    have hex' : ((g.x.Heavy.erase c).filter fun x => v ∉ g.x.S x).Nonempty := by
      apply card_pos.mp
      have := card_filter_add_card_filter_not (s := g.x.Heavy.erase c) (p := fun x => v ∈ g.x.S x); omega
    obtain ⟨c', hc'f⟩ := hex'
    have hc'er := (mem_filter.mp hc'f).1; have hvnotS' := (mem_filter.mp hc'f).2
    have hne_c' := (mem_erase.mp hc'er).1
    have hvnotA' : v ∉ g.x.A c' := fun h => by
      have hm : c' ∈ ({c, cL} : Finset (Fin 6)) := hA_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hne_c' rfl
      · have := (mem_filter.mp (mem_erase.mp hc'er).2).2; have := (mem_filter.mp hcL_mem).2; omega
    have ⟨hm', _, hcap'⟩ := g.heavy_m2_of_Light1 hL1 (mem_filter.mp (mem_erase.mp hc'er).2).2
    have hadd := g.x.avail_add_avail v hne_c'.symm (g.x.not_mem_S_of_mem_A hvA) hvnotS'
    rw [hmc, hm', h8.1, hav1] at hadd
    have hP4 := g.x.P_card_le4
    have hAc'3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
    have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega)
    rw [hAc_eq2, hav1] at hsw; omega
  have hR2 : 2 ≤ R.card := by
    by_contra hlt
    have hR1 : R.card = 1 := by have := card_pos.mpr hRne; omega
    obtain ⟨c₀, rfl⟩ := card_eq_one.mp hR1
    have hc0R : c₀ ∈ ({c₀} : Finset (Fin 6)) := mem_singleton_self c₀
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hc0R (hstuck c₀ hc0R)
    have hb_le1 : b ≤ 1 := by have := hAc_le2 c₀ hc0R; omega
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c₀).filter fun v => g.x.avail v c₀ + 1 ≤ g.x.degR {c₀} v + b).card)
    have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
    have hdeg1 : g.x.degR {c₀} v ≤ 1 := (card_le_card (filter_subset _ _)).trans (by rw [card_singleton])
    have hav2 := hav2_all c₀ hc0R v hvA; omega
  refine Or.inr ⟨hR2, hav2_all, fun v hv c₁ hc₁R c₂ hc₂R hne hvA1 hvA2 => ?_⟩
  have hvP := g.x.hAsub c₁ hvA1
  have hm1 := (g.heavy_m2_of_Light1 hL1 (hR_heavy c₁ hc₁R)).1
  have hm2 := (g.heavy_m2_of_Light1 hL1 (hR_heavy c₂ hc₂R)).1
  have hu := avail_union_pair_bound g.x.L g.x.L3 g.x.hL3_def g.x.hlin g.x.c3 g.x.S g.x.hS_def v c₁ c₂ hne
  have hc1_eq : (g.x.L3.attach.filter fun A => g.x.c3 A = c₁).card = 2 := by
    rw [color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c₁, ← g.x.ha_def c₁, ← g.x.hb_def c₁]; exact hm1
  have hc2_eq : (g.x.L3.attach.filter fun A => g.x.c3 A = c₂).card = 2 := by
    rw [color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c₂, ← g.x.ha_def c₂, ← g.x.hb_def c₂]; exact hm2
  rw [hc1_eq, hc2_eq] at hu
  have hdeg_le := g.x.degR_le_need R hvP
  have h8 : 8 ≤ (g.x.L.filter fun e => e.card = 2 ∧ v ∈ e).card := (mem_filter.mp hvP).2
  dsimp only [Ctx6.degR, Ctx6.need, Ctx6.d2] at hdeg_le
  split_ifs at hdeg_le <;> omega


private lemma build_precover_gen6 (hL1 : g.x.Light.card = 1)
    (hpr3 : ∀ R : Finset (Fin 6), R.Nonempty → (∀ c ∈ R, ¬ g.x.CanLast R c) → 3 ≤ (g.x.PR R).card → False) :
    ∃ N0 : Fin 6 → Finset Block13,
      (∀ c, N0 c ⊆ g.x.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ B : ↑g.x.L3, ∀ e ∈ N0 (g.x.c3 B), Disjoint B.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v ∈ g.x.P, g.x.need v ≤
        ((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  obtain ⟨R, m, cols, hcols_inj, hcols_out, hcols_surj, hstuck, hpeel⟩ :=
    exists_peel_order_to_core g.x.CanLast
  have hbase : ∃ N_base : Fin 6 → Finset Block13,
      (∀ c, N_base c ⊆ g.x.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (g.x.S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ g.x.A c, ∃ e ∈ N_base c, v ∈ e) := by
    by_cases hRne : R.Nonempty
    · by_cases hPR1 : (g.x.PR R).card = 1
      · obtain ⟨v₀, hv0⟩ := card_eq_one.mp hPR1
        exact base_match_one_vertex g.x.L g.x.hlin g.x.S R g.x.A v₀
          (fun c hcR v hvA => hv0 ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
          (fun c _ hvA => g.x.not_mem_S_of_mem_A hvA)
          (fun c _ hvA => g.x.hAval c v₀ hvA)
          (g.pr1_ok_L1 hstuck hv0 hL1)
      · by_cases hPR2 : (g.x.PR R).card = 2
        · obtain ⟨v₁, v₂, hv12, hv12eq⟩ := card_eq_two.mp hPR2
          exact base_match_two_vertices g.x.L g.x.hlin g.x.S R g.x.A v₁ v₂ hv12
            (fun c hcR v hvA => hv12eq ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
            (fun c _ v hvA => g.x.not_mem_S_of_mem_A hvA)
            (g.pr2_gen_ok_L1 hRne hstuck hv12 hv12eq hL1)
        · have hPR_pos : 1 ≤ (g.x.PR R).card := by
            obtain ⟨c, hcR⟩ := hRne
            obtain ⟨v, hvA⟩ := g.x.A_nonempty_of_stuck hcR (hstuck c hcR)
            exact card_pos.mpr ⟨v, mem_biUnion.mpr ⟨c, hcR, hvA⟩⟩
          exact False.elim (hpr3 R hRne hstuck (by omega))
    · rw [not_nonempty_iff_eq_empty] at hRne
      exact ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
        fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl,
        fun _ hc => absurd (hRne ▸ hc) (notMem_empty _)⟩
  obtain ⟨N_base, hNb_sub, hNb_match, hNb_disjS, hNb_pdisj, hNb_out, hNb_cov⟩ := hbase
  let needP : Fin 13 → ℕ := fun v => if v ∈ g.x.P then g.x.need v else 0
  have hneedP : ∀ v : Fin 13, needP v ≤
      (R.filter fun c => v ∈ g.x.A c).card + (univ.filter fun t : Fin m => v ∈ g.x.A (cols t)).card := by
    intro v; dsimp only [needP]; split_ifs with hvP
    · have himg_eq : (univ.filter fun t : Fin m => v ∈ g.x.A (cols t)).image cols =
          (univ \ R).filter fun c => v ∈ g.x.A c := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨hcols_out t, ht⟩
        · rintro ⟨hc_out, hvA⟩; obtain ⟨t, rfl⟩ := hcols_surj c hc_out; exact ⟨t, hvA, rfl⟩
      have hcard_img : (univ.filter fun t : Fin m => v ∈ g.x.A (cols t)).card =
          ((univ \ R).filter fun c => v ∈ g.x.A c).card := by
        rw [← himg_eq, card_image_of_injective _ hcols_inj]
      have hdisj : Disjoint (R.filter fun c => v ∈ g.x.A c) ((univ \ R).filter fun c => v ∈ g.x.A c) :=
        disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hunion : (R.filter fun c => v ∈ g.x.A c) ∪ ((univ \ R).filter fun c => v ∈ g.x.A c) =
          univ.filter fun c : Fin 6 => v ∈ g.x.A c := by
        ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hcR : c ∈ R <;> tauto
      rw [hcard_img, ← card_union_of_disjoint hdisj, hunion, g.x.hAdeg v hvP]
    · omega
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ g.x.A (cols t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + ((R.filter fun c => f i ∈ g.x.A c).card +
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ g.x.A (cols t')).card) ≤
        ((g.x.L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (g.x.S (cols t))).card := by
    intro t
    let U := R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols
    let prev : Fin 13 → ℕ := fun v =>
      (R.filter fun c => v ∈ g.x.A c).card + (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ g.x.A (cols t')).card
    have hprev_eq : ∀ v : Fin 13, (U.filter fun c' => c' ≠ cols t ∧ v ∈ g.x.A c').card = prev v := fun v => by
      have himg : (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ g.x.A (cols t')).image cols =
          ((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ g.x.A c' := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t', ⟨hlt, hvA⟩, rfl⟩
          exact ⟨⟨t', by omega, rfl⟩, fun h => by have := hcols_inj h; omega, hvA⟩
        · rintro ⟨⟨t', hle, rfl⟩, hne, hvA⟩
          have hlt : t'.1 < t.1 := by
            by_contra hge; exact hne (congrArg cols (Fin.ext (by omega)))
          exact ⟨t', ⟨hlt, hvA⟩, rfl⟩
      have hdisj : Disjoint (R.filter fun c' => v ∈ g.x.A c')
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ g.x.A c') :=
        disjoint_left.mpr fun c h1 h2 => by
          obtain ⟨t', _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
          exact hcols_out t' (mem_filter.mp h1).1
      have hunion : U.filter (fun c' => c' ≠ cols t ∧ v ∈ g.x.A c') =
          (R.filter fun c' => v ∈ g.x.A c') ∪
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ g.x.A c') := by
        ext c; simp only [U, mem_filter, mem_union]
        constructor
        · rintro ⟨hR | hI, hne, hvA⟩
          · exact Or.inl ⟨hR, hvA⟩
          · exact Or.inr ⟨hI, hne, hvA⟩
        · rintro (⟨hR, hvA⟩ | ⟨hI, hne, hvA⟩)
          · exact ⟨Or.inl hR, fun h => hcols_out t (h ▸ hR), hvA⟩
          · exact ⟨Or.inr hI, hne, hvA⟩
      rw [hunion, card_union_of_disjoint hdisj, ← himg, card_image_of_injective _ hcols_inj]
    let score : Fin 13 → ℕ := fun v => g.x.avail v (cols t) - prev v
    have hcnt : ∀ b : ℕ, ((g.x.A (cols t)).filter fun v => score v ≤ b).card ≤ b := fun b => by
      have heq : (g.x.A (cols t)).filter (fun v => score v ≤ b) =
          (g.x.A (cols t)).filter fun v => g.x.avail v (cols t) < (U.filter fun c' => c' ≠ cols t ∧ v ∈ g.x.A c').card + (b + 1) := by
        ext v; simp only [mem_filter, score, hprev_eq v]; exact and_congr_right fun _ => by omega
      rw [heq]; exact hpeel t b
    obtain ⟨r, f, hfinj, hfimg, hsc⟩ := exists_staircase_enum (g.x.A (cols t)) score hcnt
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hi := hsc i; dsimp only [score, prev, Ctx6.avail] at hi; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_from_base g.x.L g.x.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
      g.x.A hNb_cov cols hcols_inj hcols_out needP hneedP hstair
  refine ⟨N0, hN0_sub, hN0_match, fun B e he => ?_, hN0_pdisj, fun v hvP => by
    have := hN0_cov v; dsimp only [needP] at this; rw [if_pos hvP] at this; exact this⟩
  have hsub : B.1 ⊆ g.x.S (g.x.c3 B) := by
    rw [g.x.hS_def (g.x.c3 B)]
    exact subset_biUnion_of_mem (u := fun X : ↑g.x.L3 => X.1) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  exact (hN0_disjS (g.x.c3 B) e he).symm.mono_left hsub


end Gen6Ctx

end Ctx6

end E19N45K6Mid

private lemma sum_sq_ge260 (a x y z b c : ℕ) (ha : 9 ≤ a) (ha13 : a ≤ 13)
    (hb3 : 3 ≤ b) (hb4 : b ≤ 4) (hc3 : 3 ≤ c) (hc4 : c ≤ 4) (hs : a + x + y + z + b + c = 38) :
    260 ≤ a ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + b ^ 2 + c ^ 2 := by
  have hcs : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    zify; nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((x : ℤ) - z)]
  have hxyz : x + y + z = 38 - a - b - c := by omega
  rw [hxyz] at hcs
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3eq11 hW12 hb4 hn4 hno3 h6_259 hnotdc1_252
  exfalso
  let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let P := univ.filter fun v : Fin 13 => 8 ≤ d2 v
  have hstar_w : ∀ u : Fin 13, u ∉ P → ∀ w : Fin 13, w ∉ P → u ≠ w →
      6 - 2 < (2 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + (L.filter fun b => b.card = 3 ∧ u ∈ b).card) +
              (2 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card + (L.filter fun b => b.card = 3 ∧ w ∈ b).card) := by
    intro u hu w hw _
    have hdu7 : d2 u ≤ 7 := by by_contra h; exact hu (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hdw7 : d2 w ≤ 7 := by by_contra h; exact hw (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have h1 := deg_eq_12_gen L hsize hlin hcov hb4 u
    have h2 := deg_eq_12_gen L hsize hlin hcov hb4 w
    change d2 u + 3 * (L.filter fun b => b.card = 4 ∧ u ∈ b).card + 2 * (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 12 at h1
    change d2 w + 3 * (L.filter fun b => b.card = 4 ∧ w ∈ b).card + 2 * (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 12 at h2
    omega
  have hno_over_gen : ∀ (N0 : Fin 6 → Finset (Finset (Fin 13))) (c3 : ↑L3 → Fin 6)
      (N : Fin 6 → Finset (Finset (Fin 13))),
      let L2 := L.filter fun e => e.card = 2
      let rem := fun (F : Fin 6 → Finset (Finset (Fin 13))) (v : Fin 13) =>
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
      let Phi := fun (F : Fin 6 → Finset (Finset (Fin 13))) => ∑ v : Fin 13, (rem F v - (13 - 6))
      let Valid := fun (F : Fin 6 → Finset (Finset (Fin 13))) =>
        (∀ c, F c ⊆ L2) ∧
        (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
        (∀ v ∈ P, rem F v ≤ rem N0 v)
      Valid N →
      (∀ N', Valid N' → 100 * Phi N + (78 - (Finset.univ.biUnion N).card) ≤
        100 * Phi N' + (78 - (Finset.univ.biUnion N').card)) →
      ∀ u : Fin 13, u ∉ P → rem N u ≤ 13 - 6 := by
    intro N0 c3 N _ rem _ _ _ _ u hu
    have hdu7 : d2 u ≤ 7 := by by_contra h; exact hu (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    exact (card_le_card sdiff_subset).trans hdu7
  obtain ⟨c0, hc0, hc0_259⟩ := h6_259
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, _, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, hc3min⟩ :=
    E19N45K6Mid.exists_w2min_col6_56 L hb4 hn4 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega) hno3 ⟨c0, hc0⟩
  dsimp only at hw_sort hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw_le13 hw2_inter hlight_one hm_le3_of_w3 hc3min
  let S := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w := fun c : Fin 6 => (S c).card
  have hw_eq' : ∀ c : Fin 6, w c = 4 * a c + 3 * b c := hw_eq
  have hw_sort' : ∀ i j : Fin 6, i ≤ j → w j ≤ w i := hw_sort
  have hw_ge3' : ∀ c : Fin 6, 3 ≤ w c := hw_ge3
  have hn3_6 : (L.filter fun x => x.card = 3).card = 6 := by
    let L4 := L.filter fun x => x.card = 4
    let L3_3 := L.filter fun x => x.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hc : L3.card = L4.card + L3_3.card := by rw [hu, card_union_of_disjoint hd]
    change L4.card = 5 at hn4; change L3_3.card = 6; omega
  have hsum_b6 : ∑ c : Fin 6, b c = 6 := by
    change ∑ c : Fin 6, b c = (L.filter fun x => x.card = 3).card at hsum_b; rw [hsum_b, hn3_6]
  have hsum_w : ∑ c : Fin 6, w c = 38 := by
    have h1 : ∑ c : Fin 6, w c = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq' c
    rw [h1, sum_add_distrib, ← mul_sum, ← mul_sum, hsum_a, hsum_b6]; rfl
  have hsum_sq259 : ∑ c : Fin 6, w c ^ 2 ≤ 259 := (hc3min c0 hc0).trans hc0_259
  have hLcard : (univ.filter fun c : Fin 6 => w c ≤ 4).card = 1 := by
    have hm_sum : ∑ c : Fin 6, (a c + b c) = 11 := by rw [sum_add_distrib, hsum_a, hsum_b6]
    have hge1 : 1 ≤ (univ.filter fun c : Fin 6 => w c ≤ 4).card := by
      by_contra h0; push Not at h0
      have hall2 : ∀ c : Fin 6, 2 ≤ a c + b c := fun c => by
        have hgt4 : ¬ w c ≤ 4 := fun h => by
          have := (card_pos (s := univ.filter fun x : Fin 6 => w x ≤ 4)).mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h⟩⟩; omega
        have := hw_eq' c; omega
      have h12 : 12 ≤ ∑ c : Fin 6, (a c + b c) := by
        calc 12 = ∑ _c : Fin 6, 2 := by decide
          _ ≤ _ := sum_le_sum fun c _ => hall2 c
      omega
    have hle1 : (univ.filter fun c : Fin 6 => w c ≤ 4).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hw4 : w 4 ≤ 4 := by
        by_contra h4
        have hsub : (univ.filter fun c : Fin 6 => w c ≤ 4) ⊆ {5} := fun c hc => by
          have hcw := (mem_filter.mp hc).2
          have hc5 : c = 5 := by
            by_contra hne
            have hle4 : c ≤ 4 := show c.1 ≤ 4 by have : c.1 ≠ 5 := fun h => hne (Fin.ext h); omega
            have hw4c : w 4 ≤ w c := hw_sort' c 4 hle4; omega
          exact mem_singleton.mpr hc5
        have hle := (card_le_card hsub).trans (by rw [card_singleton]); omega
      have hw5 : w 5 ≤ 4 := (hw_sort' 4 5 (by decide)).trans hw4
      have hw0_9 : 9 ≤ w 0 := by
        by_contra h8
        have hm_le2 : ∀ c : Fin 6, a c + b c ≤ 2 := fun c => by
          have hwc8 := (hw_sort' 0 c (Fin.zero_le c)).trans (by omega : w 0 ≤ 8)
          have := hw_eq' c; omega
        have hm4 : a 4 + b 4 = 1 := by have := hw_eq' 4; have := hw_ge3' 4; omega
        have hm5 : a 5 + b 5 = 1 := by have := hw_eq' 5; have := hw_ge3' 5; omega
        rw [Fin.sum_univ_six] at hm_sum
        have := hm_le2 0; have := hm_le2 1; have := hm_le2 2; have := hm_le2 3; omega
      have hge3_4 := hw_ge3' 4; have hge3_5 := hw_ge3' 5; have hw0_13 : w 0 ≤ 13 := hw_le13 0
      rw [Fin.sum_univ_six] at hsum_w hsum_sq259
      have := sum_sq_ge260 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) hw0_9 hw0_13 hge3_4 hw4 hge3_5 hw5 hsum_w
      omega
    omega
  by_cases hPne : P.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hPne
    refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      P 0 (fun v hv => absurd (hPne ▸ hv) (notMem_empty _))
      (fun v hv _ => absurd (hPne ▸ hv) (notMem_empty _)) hstar_w (hno_over_gen (fun _ => ∅) c3)
  have hnot_dc2 : ¬ (P.card = 3 ∧ (∀ v ∈ P, 10 ≤ d2 v) ∧ 10 ≤ w 0 ∧ 9 ≤ w 1 ∧ 6 ≤ w 2 ∧ w 2 ≤ 7 ∧ w 3 ≤ 4) := by
    rintro ⟨_, _, _, _, _, _, hw3⟩
    have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => w c ≤ 4 := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hw3⟩
      · exact mem_filter.mpr ⟨mem_univ _, (hw_sort' 3 4 (by decide)).trans hw3⟩
      · exact mem_filter.mpr ⟨mem_univ _, (hw_sort' 3 5 (by decide)).trans hw3⟩
    have h3 : 3 ≤ (univ.filter fun c : Fin 6 => w c ≤ 4).card := by
      calc 3 = ({3, 4, 5} : Finset (Fin 6)).card := by decide
        _ ≤ _ := card_le_card hsub
    omega
  have hnot_dc1 : ¬ (P.card = 4 ∧ w 0 ≤ 8 ∧ 6 ≤ w 4 ∧ w 5 = 4) := by
    rintro ⟨hP4, hw0, hw4, hw5⟩
    have hsq252 : ∑ c : Fin 6, w c ^ 2 ≤ 252 := by
      have hq : ∀ x : ℕ, 6 ≤ x → x ≤ 8 → x ^ 2 + 48 ≤ 14 * x := fun x h1 h2 => by interval_cases x <;> decide
      have h0 := hq (w 0) ((hw_sort' 0 4 (by decide)).trans' hw4) hw0
      have h1 := hq (w 1) ((hw_sort' 1 4 (by decide)).trans' hw4) ((hw_sort' 0 1 (by decide)).trans hw0)
      have h2 := hq (w 2) ((hw_sort' 2 4 (by decide)).trans' hw4) ((hw_sort' 0 2 (by decide)).trans hw0)
      have h3 := hq (w 3) ((hw_sort' 3 4 (by decide)).trans' hw4) ((hw_sort' 0 3 (by decide)).trans hw0)
      have h4 := hq (w 4) hw4 ((hw_sort' 0 4 (by decide)).trans hw0)
      rw [Fin.sum_univ_six, hw5] at hsum_w ⊢
      omega
    exact hnotdc1_252 hP4 ⟨c3, hc3, hsq252⟩
  obtain ⟨s, hsP, hsmax⟩ := P.exists_max_image d2 hPne
  have hs00 : ∀ v ∈ P, d2 v = 12 → v = s := fun v hvP h12 => by
    by_contra hne
    have hs12 : d2 s = 12 := by
      have hge := h12 ▸ hsmax v hvP
      have hd12 := deg_eq_12_gen L hsize hlin hcov hb4 s
      change d2 s + 3 * (L.filter fun b => b.card = 4 ∧ s ∈ b).card + 2 * (L.filter fun b => b.card = 3 ∧ s ∈ b).card = 12 at hd12
      omega
    have hnotW : ∀ x : Fin 13, d2 x = 12 → x ∉ L3.biUnion id := fun x hx12 hxW => by
      obtain ⟨B, hBL3, hxB⟩ := mem_biUnion.mp hxW
      have hBL := (mem_filter.mp hBL3).1; have hB3 := (mem_filter.mp hBL3).2
      have hB4 := hb4 B hBL
      have hd12 := deg_eq_12_gen L hsize hlin hcov hb4 x
      change d2 x + 3 * (L.filter fun b => b.card = 4 ∧ x ∈ b).card + 2 * (L.filter fun b => b.card = 3 ∧ x ∈ b).card = 12 at hd12
      by_cases h4 : B.card = 4
      · have : 0 < (L.filter fun b => b.card = 4 ∧ x ∈ b).card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBL, h4, hxB⟩⟩; omega
      · have : 0 < (L.filter fun b => b.card = 3 ∧ x ∈ b).card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBL, by omega, hxB⟩⟩; omega
    have hsub : L3.biUnion id ⊆ (univ.erase v).erase s := fun x hx =>
      mem_erase.mpr ⟨fun h => hnotW s hs12 (h ▸ hx), mem_erase.mpr ⟨fun h => hnotW v h12 (h ▸ hx), mem_univ x⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne, mem_univ s⟩), card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨A0, hA0sub, hA0val, hA0deg, hA0cap⟩ :=
    E19N45K6Mid.sched_exists_L1_fast L L3 rfl hsize hlin hcov hb4 hn4 hW12 hL3eq11
      c3 hc3 S (fun _ => rfl) a b w (fun _ => rfl)
      hw_sort hw_eq hsum_a hsum_b6 hw_ge3 hLcard s hs00
  dsimp only at hA0sub hA0val hA0deg hA0cap
  have hav_le13 : ∀ (v : Fin 13) (c : Fin 6),
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card ≤ 13 := fun v c => by
    have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card (filter_subset _ _)
    have hd12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 at hd12
    omega
  obtain ⟨A, hAsub, hAval, hAdeg, hAcap, _, hswap⟩ :=
    E19N45K6Mid.exists_Phi_min_schedule P
      (fun v c => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card)
      (fun v => if v = s then d2 v - 7 else d2 v - 6)
      (fun c => 2 * ((13 - w c) / 2))
      hav_le13 20 21 ∅ (fun _ => ∅)
      ⟨A0, hA0sub, hA0val, hA0deg, hA0cap, fun _ h => absurd h (notMem_empty _)⟩
  let ctx : E19N45K6Mid.Ctx6 :=
    { L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov, hb4 := hb4,
      hn4 := hn4, hW12 := hW12, hL3_eq11 := hL3eq11, hno3 := hno3,
      c3 := c3, hc3 := hc3, S := S, hS_def := fun _ => rfl, a := a, b := b, w := w,
      ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
      hw_sort := hw_sort, hw_eq := hw_eq, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b6,
      hw_ge3 := hw_ge3, hw_le13 := hw_le13, hw2_inter := hw2_inter, hlight_one := hlight_one,
      hm_le3_of_w3 := hm_le3_of_w3, s := s, hsP := hsP, hs00 := hs00,
      A := A, cA := 20, cAv := 21, fix_mask := ∅,
      hAsub := hAsub, hAval := hAval, hAdeg := hAdeg, hAcap := hAcap,
      hswap := fun v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hroom => (hswap v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hroom).1 }
  let g : E19N45K6Mid.Ctx6.Gen6Ctx :=
    { x := ctx, hcA := rfl, hcAv := rfl, hfix := rfl, hsmax := hsmax, hnot_dc1 := hnot_dc1, hnot_dc2 := hnot_dc2 }
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    g.build_precover_gen6 hLcard (fun R _ hstuck hPR3 => g.pr3_contra_L1 hstuck hPR3 hLcard)
  refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 N0
    hN0_sub hN0_match hN0_disjB hN0_pdisj P s ?_ ?_ hstar_w (hno_over_gen N0 c3)
  · intro v hv
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hc : (if v = s then d2 v - 7 else d2 v - 6) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
      convert hN0_cov v hv
    have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤ 13 - 6 := by
      dsimp only [d2] at hc; split_ifs at hc <;> omega
    convert hle
  · intro v hv hne
    have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hc : (if v = s then d2 v - 7 else d2 v - 6) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
      convert hN0_cov v hv
    have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤ 12 - 6 := by
      dsimp only [d2] at hc; rw [if_neg hne] at hc; omega
    convert hle

end
