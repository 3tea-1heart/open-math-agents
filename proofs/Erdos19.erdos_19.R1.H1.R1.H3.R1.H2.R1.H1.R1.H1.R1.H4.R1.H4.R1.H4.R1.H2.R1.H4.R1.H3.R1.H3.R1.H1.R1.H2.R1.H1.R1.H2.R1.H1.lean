import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1` (`n = 13`, `n_4 = 5`, `|L_3| = 11`, Direct Case 1)

Proves Direct Case 1 (`|P| = 4` and a proper 6-coloring of `L_3` with `∑ w_c^2 ≤ 252`, forcing `w 0 ≤ 8`, `6 ≤ w 4`, `w 5 = 4`).
We construct a `Phi`-minimal schedule with `(cA, cAv) = (22, 21)`, fixed color `A 5 = P \ S 5`, and `c5_first` tight vertex `s ∈ P`,
peel to a stuck core `R`, close `|PR R| ∈ {1, 2}` via Hall base matchings, rule out `|PR R| ≥ 3` via `DC1Ctx`, and finish with `extremal_close_of_precover`.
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

-- Section 1: Staircase matching, base-precover extension, and Hall base cases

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

/-- Pure back-to-front peeling to a stuck core `R ⊆ univ`. -/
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

/-- Extend a valid base precover `(R, N_base)` by a peeled suffix `cols : Fin m → Fin k`. -/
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

/-- Helper: map `L_2` neighbor `u ∈ N2 v \ S c` to the 2-edge `{v, u} ∈ L_2`. -/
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

/-- 1-vertex Hall base case: covers `P_R ⊆ {v₀}` on `R`. -/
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

/-- 2-vertex Hall base case: covers `P_R ⊆ {v₁, v₂}` (`v₁ ≠ v₂`) on `R` (`|R| ≥ 2` or `|R| = 1, w = 11`). -/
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
  · -- Single w=11 color: univ \ S c₀ has size 2, so any nonempty A_all c₀ is covered by 1 edge!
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
  · -- |R| >= 2
    let R1 := R.filter fun c => v₁ ∈ A_all c
    let R2 := R.filter fun c => v₂ ∈ A_all c
    have hav_N2 : ∀ c ∈ R, ∀ v ∈ A_all c, 2 ≤ (N2 v \ S c).card := fun c hc v hv => by
      rw [card_N2_sdiff_eq_avail L hlin v (S c) (hnotS c hc v hv)]; exact hav2 c hc v hv
    by_cases hedge : ({v₁, v₂} : Block13) ∈ L
    · -- {v₁, v₂} is a 2-edge in L
      have hedge2 : ({v₁, v₂} : Block13).card = 2 := card_pair hv12
      have hv1_N2_v2 : v₁ ∈ N2 v₂ := mem_biUnion.mpr ⟨{v₁, v₂},
        mem_filter.mpr ⟨hedge, hedge2, mem_insert_of_mem (mem_singleton_self v₂)⟩,
        mem_erase.mpr ⟨hv12, mem_insert_self v₁ {v₂}⟩⟩
      by_cases hsh : (R1 ∩ R2).Nonempty
      · -- Pick c₀ ∈ R1 ∩ R2 minimizing |N2 v₂ \ S c₀|
        obtain ⟨c₀, hc₀sh, hc₀min⟩ := exists_min_image (R1 ∩ R2) (fun c => (N2 v₂ \ S c).card) hsh
        have hc₀R1 : c₀ ∈ R1 := (mem_inter.mp hc₀sh).1
        have hc₀R2 : c₀ ∈ R2 := (mem_inter.mp hc₀sh).2
        have hc₀R : c₀ ∈ R := (mem_filter.mp hc₀R1).1
        have hv1c₀ : v₁ ∈ A_all c₀ := (mem_filter.mp hc₀R1).2
        have hv2c₀ : v₂ ∈ A_all c₀ := (mem_filter.mp hc₀R2).2
        let R1' := R1.erase c₀
        let R2' := R2.erase c₀
        -- Every c ∈ (R1 ∩ R2).erase c₀ has |N2 v₂ \ S c| ≥ 3!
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
        -- Hall on R1' with X1 c = (N2 v₁ \ S c).erase v₂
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
        -- Hall on R2' with Y2 c = if h : c ∈ R1' then ((N2 v₂ \ S c).erase v₁).erase (f1 ⟨c, h⟩) else (N2 v₂ \ S c).erase v₁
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
      · -- R1 ∩ R2 = ∅, with {v₁, v₂} ∈ L: run Hall on R1 avoiding v₂, and on R2 avoiding v₁!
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
    · -- {v₁, v₂} ∉ L: v₂ ∉ N2 v₁ and v₁ ∉ N2 v₂!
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

-- Section 2: Pair-counting and `L_4` block-degree bounds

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

/-- Upper bound: `avail v c ≤ 12 - w c` when `v ∉ S c`. -/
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

/-- Color intersection bound: `|(F₁.biUnion id) ∩ (F₂.biUnion id)| ≤ F₁.card * F₂.card` for distinct-color block families. -/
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

/-- Pairwise union lower bound: `|(N2 v \ S c₁) ∪ (N2 v \ S c₂)| ≥ d2 v - m c₁ * m c₂` (and hence `avail v c₁ + avail v c₂ ≥ d2 v - m c₁ * m c₂`). -/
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

/-- Two `(1, 0)` vertices inside the same 4-block have identical `N_2` neighborhoods and identical `avail`. -/
private lemma same_quad_avail_eq (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {Q B : Block13} (hQL : Q ∈ L) (hQ4 : Q.card = 4)
    {u v : Fin 13} (huQ : u ∈ Q) (hvQ : v ∈ Q)
    (hu1 : (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1)
    (hu3 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0)
    (hv1 : (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1)
    (hv3 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0)
    (huB : u ∉ B) (hvB : v ∉ B) :
    ((L.filter fun e => e.card = 2 ∧ u ∈ e).filter fun e => Disjoint e B).card =
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  have hN2_eq : ∀ w ∈ Q, (L.filter fun b => b.card = 4 ∧ w ∈ b).card = 1 →
      (L.filter fun b => b.card = 3 ∧ w ∈ b).card = 0 →
      ((L.filter fun e => e.card = 2 ∧ w ∈ e).biUnion fun e => e.erase w) = univ \ Q := by
    intro w hwQ hw1 hw3
    ext z; simp only [mem_biUnion, mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨heL, he2, hwe⟩, hzw, hze⟩ hzQ
      have hne : e ≠ Q := fun h => by subst h; omega
      have hsub : ({w, z} : Block13) ⊆ e ∩ Q := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨hwe, hwQ⟩
        · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨hze, hzQ⟩
      have := (card_le_card hsub).trans (hlin e heL Q hQL hne)
      rw [card_pair hzw.symm] at this; omega
    · intro hzQ
      have hzw : z ≠ w := fun h => hzQ (h ▸ hwQ)
      obtain ⟨e, heL, hwe, hze⟩ := hcov w z hzw.symm
      have he_le4 := hb4 e heL; have he_ge2 := hsize e heL
      have he2 : e.card = 2 := by
        by_contra hne2
        by_cases h4 : e.card = 4
        · have heQ : e = Q := by
            obtain ⟨b0, hb0⟩ := card_eq_one.mp hw1
            have h1 : e ∈ L.filter fun b => b.card = 4 ∧ w ∈ b := mem_filter.mpr ⟨heL, h4, hwe⟩
            have h2 : Q ∈ L.filter fun b => b.card = 4 ∧ w ∈ b := mem_filter.mpr ⟨hQL, hQ4, hwQ⟩
            rw [hb0] at h1 h2; exact (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
          exact hzQ (heQ ▸ hze)
        · have h3 : e.card = 3 := by omega
          have hpos : 0 < (L.filter fun b => b.card = 3 ∧ w ∈ b).card :=
            card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h3, hwe⟩⟩
          omega
      exact ⟨e, ⟨heL, he2, hwe⟩, hzw, hze⟩
  rw [← card_N2_sdiff_eq_avail L hlin u B huB, ← card_N2_sdiff_eq_avail L hlin v B hvB,
    hN2_eq u huQ hu1 hu3, hN2_eq v hvQ hv1 hv3]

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



-- Section 3: Sorted `∑ w^2`-minimal 6-coloring, exact bonuses, and color-intersection bounds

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
  -- Sort colors by descending weight!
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

/-- Exact additive bonus lower bound for `avail v c` from all `L_3`-blocks through `v`. -/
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
  -- S c \ N2v contains ⋃_{A ∈ Bv} (A.1 ∩ S c) (since v ∉ S c -> A.1 ∩ S c ⊆ A.1.erase v)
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
  -- Helper: count blocks of color c meeting a single-block color A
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
  -- Helper: any 4-block A meets S c when a c = 2 (by hno3)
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
  -- Split Bv into B3, B4, B4hi (pairwise disjoint subsets of Bv)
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



set_option maxHeartbeats 400000 in

/-- Generic `Phi`-minimal schedule on `P` with weights `(cA, cAv)` and optional fixed color `c_fix`. -/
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
  -- Compute exact differences of each sum between A and A'!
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
  -- Primary term comparison: let P1 = primary(A), P2 = primary(A')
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


/-- Fast schedule existence for Direct Case 1 (`n_3 = 6, |P| = 4, w 0 ≤ 8, 6 ≤ w 4, w 5 = 4`). -/
private lemma sched_exists_dc1_fast (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (hL3_eq11 : L3.card = 11)
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13) (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (w : Fin 6 → ℕ) (hw_def : ∀ c, w c = (S c).card)
    (hw_sort : ∀ i j : Fin 6, i ≤ j → w j ≤ w i)
    (hsum_w : ∑ c : Fin 6, w c = 38)
    (hP4 : (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 4)
    (hw0_8 : w 0 ≤ 8) (hw4_6 : 6 ≤ w 4) (hw5_4 : w 5 = 4)
    (hno12 : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≠ 12)
    (s : Fin 13) :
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
      (∀ c, (A c).card ≤ cap c) ∧
      (∀ c ∈ ({5} : Finset (Fin 6)), A c = P \ S 5) := by
  intro P avail need cap
  have hPb := P_counting_bounds_56 L hsize hlin hcov hb4 hn4 (hL3_def ▸ hW12) (by rw [← hL3_def]; omega) (by rw [← hL3_def]; omega)
  dsimp only at hPb
  obtain ⟨_, _, _, htypes, _, _, _⟩ := hPb
  have hav5 : ∀ v ∈ P, v ∉ S 5 → 1 ≤ avail v 5 := fun v hvP hvS5 => by
    have h1 := avail_ge_d2_sub_w L hlin (S 5) v hvS5
    have h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := (mem_filter.mp hvP).2
    rw [← hw_def 5] at h1; dsimp only [avail]; omega
  have hw2_le7 : w 2 ≤ 7 := by
    have hsw : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = 38 := by
      have := hsum_w; rw [Fin.sum_univ_six] at this; omega
    have := hw_sort 0 1 (by decide); have := hw_sort 1 2 (by decide)
    have := hw_sort 2 3 (by decide); have := hw_sort 3 4 (by decide)
    omega
  have hneed_le : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin 6 => 1 ≤ avail v c).card := fun v hvP => by
    have hinS := inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
    rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · exact absurd h12 (hno12 v hvP)
    · have hsub : (univ.filter fun c : Fin 6 => v ∉ S c) ⊆ univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c hc => by
        have hvS := (mem_filter.mp hc).2
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have hwc : w c ≤ 8 := (hw_sort 0 c (Fin.zero_le c)).trans hw0_8
        rw [← hw_def c] at h1; exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ S c)
      rw [card_univ, Fintype.card_fin] at hcomp
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
    · have hsub : (univ.filter fun c : Fin 6 => v ∉ S c) ⊆ univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c hc => by
        have hvS := (mem_filter.mp hc).2
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have hwc : w c ≤ 8 := (hw_sort 0 c (Fin.zero_le c)).trans hw0_8
        rw [← hw_def c] at h1; exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hcomp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun c => v ∈ S c)
      rw [card_univ, Fintype.card_fin] at hcomp
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
    · let T7 : Finset (Fin 6) := {2, 3, 4, 5}
      have hT7_card : T7.card = 4 := by decide
      have hsub : (T7 \ univ.filter fun c : Fin 6 => v ∈ S c) ⊆ univ.filter fun c : Fin 6 => 1 ≤ avail v c := fun c hc => by
        have hcT := (mem_sdiff.mp hc).1
        have hvS : v ∉ S c := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ c, h⟩)
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have hwc7 : w c ≤ 7 := by
          have hc2 : (2 : Fin 6) ≤ c := by
            simp only [T7, mem_insert, mem_singleton] at hcT
            rcases hcT with rfl | rfl | rfl | rfl <;> decide
          exact (hw_sort 2 c hc2).trans hw2_le7
        rw [← hw_def c] at h1; exact mem_filter.mpr ⟨mem_univ c, by dsimp only [avail]; omega⟩
      have hsd := card_sdiff_add_card_inter T7 (univ.filter fun c : Fin 6 => v ∈ S c)
      have hint : (T7 ∩ univ.filter fun c : Fin 6 => v ∈ S c).card ≤ (univ.filter fun c : Fin 6 => v ∈ S c).card :=
        card_le_card inter_subset_right
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
  have hpick : ∀ v ∈ P, ∃ Cv : Finset (Fin 6),
      (∀ c ∈ Cv, 1 ≤ avail v c) ∧
      Cv.card = need v ∧
      ((5 : Fin 6) ∈ Cv ↔ v ∉ S 5) := by
    intro v hvP
    let U := univ.filter fun c : Fin 6 => 1 ≤ avail v c
    by_cases hvS5 : v ∉ S 5
    · have h5U : (5 : Fin 6) ∈ U := mem_filter.mpr ⟨mem_univ _, hav5 v hvP hvS5⟩
      have hneed_pos : 1 ≤ need v := by
        have h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := (mem_filter.mp hvP).2
        dsimp only [need]; split_ifs <;> omega
      have hle : need v - 1 ≤ (U.erase 5).card := by
        rw [card_erase_of_mem h5U]; have h := hneed_le v hvP; change need v ≤ U.card at h; omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hle
      refine ⟨insert 5 T, ?_, ?_, ?_⟩
      · intro c hc; rcases mem_insert.mp hc with rfl | hcT
        · exact hav5 v hvP hvS5
        · exact (mem_filter.mp (erase_subset 5 U (hTsub hcT))).2
      · have h5n : (5 : Fin 6) ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
        rw [card_insert_of_notMem h5n, hTcard]; omega
      · simp [hvS5]
    · push Not at hvS5
      have h5nU : (5 : Fin 6) ∉ U := fun h => not_mem_S_of_avail_pos L (S 5) v (mem_filter.mp h).2 hvS5
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (hneed_le v hvP)
      refine ⟨T, fun c hc => (mem_filter.mp (hTsub hc)).2, hTcard, ?_⟩
      exact ⟨fun h => absurd (hTsub h) h5nU, fun h => absurd hvS5 h⟩
  let Cv : Fin 13 → Finset (Fin 6) := fun v => if hv : v ∈ P then (hpick v hv).choose else ∅
  let A : Fin 6 → Block13 := fun c => P.filter fun v => c ∈ Cv v
  refine ⟨A, fun c => filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro c v hv
    obtain ⟨hvP, hcCv⟩ := mem_filter.mp hv
    dsimp only [Cv] at hcCv
    rw [dif_pos hvP] at hcCv
    exact (hpick v hvP).choose_spec.1 c hcCv
  · intro v hvP
    have heq : (univ.filter fun c : Fin 6 => v ∈ A c) = (hpick v hvP).choose := by
      ext c; simp [A, Cv, hvP]
    rw [heq]; exact (hpick v hvP).choose_spec.2.1
  · intro c
    have hwc : w c ≤ 8 := (hw_sort 0 c (Fin.zero_le c)).trans hw0_8
    have hcap4 : 4 ≤ cap c := by dsimp only [cap]; omega
    exact (card_le_card (filter_subset _ P)).trans (by change P.card ≤ cap c; change P.card = 4 at hP4; omega)
  · intro c hc; rw [mem_singleton.mp hc]
    ext v; simp only [A, Cv, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hvP, h5⟩; rw [dif_pos hvP] at h5; exact ⟨hvP, ((hpick v hvP).choose_spec.2.2).mp h5⟩
    · rintro ⟨hvP, hns⟩; refine ⟨hvP, ?_⟩; rw [dif_pos hvP]; exact ((hpick v hvP).choose_spec.2.2).mpr hns

-- Section 5.2: Unified context `Ctx6` (`n_3 = 6`, `|P| ≤ 4`) and nuclear peeling lemmas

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

private lemma light_heavy_card : ctx.Light.card + ctx.Heavy.card = 6 := by
  have hu : ctx.Light ∪ ctx.Heavy = univ := by
    ext c; simp only [Light, Heavy, mem_union, mem_filter, mem_univ, true_and, iff_true]; have := ctx.w_ne5 c; omega
  have hd : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

private lemma light_ge1 : 1 ≤ ctx.Light.card := by
  by_contra h0
  have hH6 : ctx.Heavy.card = 6 := by have := ctx.light_heavy_card; omega
  have hsm : 12 ≤ ∑ c : Fin 6, ctx.m c := by
    calc 12 = ∑ _c : Fin 6, 2 := by simp
      _ ≤ ∑ c : Fin 6, ctx.m c := sum_le_sum fun c _ => by
          have heq : ctx.Heavy = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [hH6])
          have hcH : c ∈ ctx.Heavy := by rw [heq]; exact mem_univ c
          exact (ctx.m_ge2_iff c).mpr (mem_filter.mp hcH).2
  have := ctx.sum_m; omega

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

private lemma m_le3_of_A_ne {c : Fin 6} (hne : (ctx.A c).Nonempty) : ctx.m c ≤ 3 := by
  dsimp only [m]; have h11 := ctx.w_le11_of_A_ne hne; have := ctx.hw_eq c; have := ctx.ha_le2 c; omega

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

/-- Nuclear Lemma 1: For `n_3 = 6` (`|P| ≤ 4`), `R ⊆ Heavy` ALWAYS (both General and DC1)! -/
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

/-- Exact `avail v c ≥ 2` for `d2 v = 9`, `a c = 2`, `w c = 8`. -/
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

/-- Section 5.3a: `|P_R| = 1` satisfies `base_match_one_vertex` (unified for General AND DC1)! -/
private lemma pr1_ok {R : Finset (Fin 6)}
    (hstuck : ∀ c ∈ R, ¬ ctx.CanLast R c)
    (hw0_8 : ctx.w 0 ≤ 8)
    {v₀ : Fin 13} (hPR1 : ctx.PR R = {v₀}) :
    ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v₀ ∈ ctx.A c₁ → v₀ ∈ ctx.A c₂ →
      ctx.degR R v₀ ≤
        ((((ctx.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ ctx.S c₁) ∪
         (((ctx.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ ctx.S c₂)).card := by
  intro c₁ hc1R c₂ hc2R hne hv1 hv2
  have hu := avail_union_pair_bound ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.c3 ctx.S ctx.hS_def v₀ c₁ c₂ hne
  have hm1 : (ctx.L3.attach.filter fun A => ctx.c3 A = c₁).card = ctx.m c₁ := by
    dsimp only [m]; rw [ctx.ha_def c₁, ctx.hb_def c₁]; exact color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 c₁
  have hm2 : (ctx.L3.attach.filter fun A => ctx.c3 A = c₂).card = ctx.m c₂ := by
    dsimp only [m]; rw [ctx.ha_def c₂, ctx.hb_def c₂]; exact color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 c₂
  rw [hm1, hm2] at hu
  suffices h : ctx.degR R v₀ + ctx.m c₁ * ctx.m c₂ ≤ ctx.d2 v₀ by dsimp only [d2] at h; omega
  by_contra hlt
  have hv₀P : v₀ ∈ ctx.P := ctx.hAsub c₁ hv1
  have hA_eq : ∀ c ∈ R, ctx.A c = {v₀} := fun c hc => by
    have hsub : ctx.A c ⊆ {v₀} := hPR1 ▸ subset_biUnion_of_mem ctx.A hc
    have hneA := ctx.A_nonempty_of_stuck hc (hstuck c hc)
    obtain ⟨u, huA⟩ := hneA
    have hu0 : u = v₀ := mem_singleton.mp (hsub huA)
    exact eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact card_pos.mpr ⟨u, huA⟩)
  have hdeg_eq : ctx.degR R v₀ = R.card := by
    dsimp only [degR]; congr 1; ext c; simp only [mem_filter, and_iff_left_iff_imp]
    intro hc; rw [hA_eq c hc]; exact mem_singleton_self v₀
  have hdeg_le : R.card ≤ ctx.need v₀ := by rw [← hdeg_eq]; exact ctx.degR_le_need R hv₀P
  have hR_ge2 : 2 ≤ R.card := by
    have h1 : ({c₁, c₂} : Finset (Fin 6)) ⊆ R := insert_subset hc1R (singleton_subset_iff.mpr hc2R)
    have := card_le_card h1; rw [card_pair hne] at this; exact this
  have hm1_le3 : ctx.m c₁ ≤ 3 := ctx.m_le3_of_A_ne ⟨v₀, hv1⟩
  have hm2_le3 : ctx.m c₂ ≤ 3 := ctx.m_le3_of_A_ne ⟨v₀, hv2⟩
  have hneed_le : ctx.need v₀ ≤ ctx.d2 v₀ - 6 := by dsimp only [need]; split_ifs <;> omega
  -- Hence m c1 * m c2 >= 7 -> m c1 = 3 AND m c2 = 3!
  have hm12_eq3 : ctx.m c₁ = 3 ∧ ctx.m c₂ = 3 := by
    constructor <;> by_contra hne3
    · have : ctx.m c₁ * ctx.m c₂ ≤ 6 := Nat.mul_le_mul (show ctx.m c₁ ≤ 2 by omega) hm2_le3
      omega
    · have : ctx.m c₁ * ctx.m c₂ ≤ 6 := Nat.mul_le_mul hm1_le3 (show ctx.m c₂ ≤ 2 by omega)
      omega
  have hwc1_8 : ctx.w c₁ ≤ 8 := (ctx.hw_sort 0 c₁ (Fin.zero_le c₁)).trans hw0_8
  have := ctx.hw_eq c₁; dsimp only [m] at hm12_eq3; omega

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

/-- Helper: when `m c = 2` for `c` and `c₂`, `avail v c ≥ 2` whenever `d2 v ≥ 9` and `w c ≤ 8`. -/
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

/-- Section 5.3b (DC1): `|P_R| = 2` satisfies `base_match_two_vertices` in Direct Case 1! -/
private lemma pr2_dc1_ok {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ ctx.CanLast R c)
    (hcA : ctx.cA = 22) (hcAv : ctx.cAv = 21) (hfix : ctx.fix_mask = {5})
    (hP4 : ctx.P.card = 4) (hw0_8 : ctx.w 0 ≤ 8) (hw5_4 : ctx.w 5 = 4)
    (hA5 : ctx.A 5 = ctx.P \ ctx.S 5)
    {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂) (hPR2 : ctx.PR R = {v₁, v₂}) :
    2 ≤ R.card ∧
    (∀ c ∈ R, ∀ v ∈ ctx.A c, 2 ≤ ctx.avail v c) ∧
    (∀ v ∈ ({v₁, v₂} : Block13), ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v ∈ ctx.A c₁ → v ∈ ctx.A c₂ →
      ctx.degR R v + 2 ≤
        ((((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c₁) ∪
         (((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c₂)).card) := by
  have hR_heavy : ∀ c ∈ R, 6 ≤ ctx.w c := ctx.no_light_in_R hstuck
  have h5_notR : (5 : Fin 6) ∉ R := fun h => by have := hR_heavy 5 h; omega
  have hRm2 : ∀ c ∈ R, ctx.m c = 2 := fun c hc => by
    have h1 := (ctx.m_ge2_iff c).mpr (hR_heavy c hc)
    have h2 : ctx.w c ≤ 8 := (ctx.hw_sort 0 c (Fin.zero_le c)).trans hw0_8
    have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m] at h1 ⊢; omega
  have hdeg_le_d2 : ∀ v ∈ ctx.P, ctx.degR R v ≤ ctx.d2 v - 6 ∧ (ctx.d4 v = 0 → ctx.degR R v ≤ ctx.d2 v - 7) := by
    intro v hvP
    have h1 := ctx.degR_le_need R hvP
    refine ⟨by dsimp only [need] at h1; split_ifs at h1 <;> omega, fun hd4 => ?_⟩
    have hvnotS5 : v ∉ ctx.S 5 := fun h => by
      have := ctx.w_eq3_of_mem_S_light_d4_0 hd4 (by omega) h; omega
    have hvA5 : v ∈ ctx.A 5 := by rw [hA5]; exact mem_sdiff.mpr ⟨hvP, hvnotS5⟩
    have hsub : insert (5 : Fin 6) (R.filter fun c => v ∈ ctx.A c) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.A c := by
      intro c hc; rcases mem_insert.mp hc with rfl | hcR
      · exact mem_filter.mpr ⟨mem_univ _, hvA5⟩
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcR).2⟩
    have h5n : (5 : Fin 6) ∉ R.filter fun c => v ∈ ctx.A c := fun h => h5_notR (mem_filter.mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem h5n, ctx.hAdeg v hvP] at hle
    dsimp only [degR, d2]; split_ifs at hle <;> omega
  -- Key: NO c in R, v in A c can have avail v c = 1!
  have hav_ge2 : ∀ c ∈ R, ∀ v ∈ ctx.A c, 2 ≤ ctx.avail v c := by
    intro c hcR v hvA
    by_contra hlt
    have hvP := ctx.hAsub c hvA
    have hav1 : ctx.avail v c = 1 := by have h := ctx.hAval c v hvA; dsimp only [avail] at hlt ⊢; omega
    have hwc8 : ctx.w c ≤ 8 := (ctx.hw_sort 0 c (Fin.zero_le c)).trans hw0_8
    have hd8 : ctx.d2 v = 8 ∧ ctx.d4 v = 0 ∧ ctx.d3 v = 2 := by
      rcases ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, h3, h8⟩
      · have := ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 (ctx.not_mem_S_of_mem_A hvA); omega
      · have := ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 (ctx.not_mem_S_of_mem_A hvA); omega
      · have := ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 (ctx.not_mem_S_of_mem_A hvA); omega
      · exact ⟨h8, h4, h3⟩
    have hdeg1 : ctx.degR R v = 1 := by
      have h1 := (hdeg_le_d2 v hvP).2 hd8.2.1
      have h2 := ctx.degR_pos_of_mem_A hcR hvA; omega
    have hAc_le2 : (ctx.A c).card ≤ 2 := by
      have hsub : ctx.A c ⊆ {v₁, v₂} := hPR2 ▸ subset_biUnion_of_mem ctx.A hcR
      exact (card_le_card hsub).trans (by rw [card_pair hv12])
    -- Since degR v = 1 and avail v c = 1, c cannot have |A c| = 1 (it would peel!). So |A c| = 2, A c = {v, v'}.
    have hAc2 : (ctx.A c).card = 2 := by
      by_contra hne2
      have hAc1 : (ctx.A c).card = 1 := by have := card_pos.mpr ⟨v, hvA⟩; omega
      obtain ⟨b, hb_lt, hb_ge⟩ := ctx.stuck_witness hcR (hstuck c hcR)
      have hb0 : b = 0 := by omega
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((ctx.A c).filter fun u => ctx.avail u c + 1 ≤ ctx.degR R u + b).card)
      have huv : u = v := by
        have heq : {v} = ctx.A c := eq_of_subset_of_card_le (singleton_subset_iff.mpr hvA) (by simp [hAc1])
        exact mem_singleton.mp (heq.symm ▸ (mem_filter.mp hu).1)
      have := (mem_filter.mp hu).2; subst huv; omega
    have hAc_eq : ctx.A c = {v₁, v₂} := eq_of_subset_of_card_le (hPR2 ▸ subset_biUnion_of_mem ctx.A hcR) (by rw [card_pair hv12]; omega)
    -- v has need v = 2 and uses {c, 5}, so v skips ALL c2 in {0..4} \ ({c} U inS v) (at least 2 colors!)
    have hvnotS5 : v ∉ ctx.S 5 := fun h => by have := ctx.w_eq3_of_mem_S_light_d4_0 hd8.2.1 (by omega) h; omega
    have hvA5 : v ∈ ctx.A 5 := by rw [hA5]; exact mem_sdiff.mpr ⟨hvP, hvnotS5⟩
    have hc_ne5 : c ≠ 5 := fun h => h5_notR (h ▸ hcR)
    have hv_only : ∀ c₂ : Fin 6, c₂ ≠ c → c₂ ≠ 5 → v ∉ ctx.A c₂ := by
      intro c₂ hne1 hne2 hvA2
      have hsub : ({c, 5, c₂} : Finset (Fin 6)) ⊆ univ.filter fun x => v ∈ ctx.A x := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have h3 : ({c, 5, c₂} : Finset (Fin 6)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hc_ne5, hne1.symm]), card_pair hne2.symm]
      have hle := card_le_card hsub; rw [h3, ctx.hAdeg v hvP] at hle
      dsimp only [d2] at hd8; split_ifs at hle <;> omega
    -- At least 2 colors in {0..4} \ {c} do not contain v in S
    let Skip := (univ.erase 5).erase c |>.filter fun c₂ => v ∉ ctx.S c₂
    have hSkip_ge2 : 2 ≤ Skip.card := by
      have hInS : ((univ.erase 5).erase c |>.filter fun c₂ => v ∈ ctx.S c₂).card ≤ 2 := by
        have hle := ctx.inS_card v
        have hsub : ((univ.erase 5).erase c |>.filter fun c₂ => v ∈ ctx.S c₂) ⊆ univ.filter fun c₂ : Fin 6 => v ∈ ctx.S c₂ :=
          fun x hx => mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩
        exact (card_le_card hsub).trans (by omega)
      have hpart : Skip.card + ((univ.erase 5).erase c |>.filter fun c₂ => v ∈ ctx.S c₂).card = ((univ.erase 5).erase c).card := by
        have hd_sk : Disjoint Skip ((univ.erase 5).erase c |>.filter fun c₂ => v ∈ ctx.S c₂) :=
          disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
        rw [← card_union_of_disjoint hd_sk]
        congr 1; ext x; simp only [Skip, mem_union, mem_filter]; tauto
      have h4 : ((univ.erase 5).erase c).card = 4 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hc_ne5, mem_univ c⟩), card_erase_of_mem (mem_univ 5), card_univ, Fintype.card_fin]
      omega
    -- Every c2 in Skip has m c2 = 2, cap c2 >= 4, and v notin A c2 -> |A c2| = 3!
    have hSkip_Ac3 : ∀ c₂ ∈ Skip, (ctx.A c₂).card = 3 := by
      intro c₂ hc2
      have hc2_in := (mem_filter.mp hc2).1
      have hvSc2 := (mem_filter.mp hc2).2
      have hc2_nec : c₂ ≠ c := (mem_erase.mp hc2_in).1
      have hc2_ne5 : c₂ ≠ 5 := (mem_erase.mp (mem_erase.mp hc2_in).2).1
      have hv_notA2 : v ∉ ctx.A c₂ := hv_only c₂ hc2_nec hc2_ne5
      have hAc2_le3 : (ctx.A c₂).card ≤ 3 := by
        have hsub : ctx.A c₂ ⊆ ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hv_notA2 (h ▸ hu), ctx.hAsub c₂ hu⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP]; dsimp only [P, d2] at hP4; omega)
      have hwc2_8 : ctx.w c₂ ≤ 8 := (ctx.hw_sort 0 c₂ (Fin.zero_le c₂)).trans hw0_8
      have hmc2 : ctx.m c₂ ≤ 2 := by have := ctx.hw_eq c₂; have := ctx.ha_le2 c₂; dsimp only [m]; omega
      have hu := ctx.avail_add_avail v hc2_nec.symm (ctx.not_mem_S_of_mem_A hvA) hvSc2
      have hmc : ctx.m c = 2 := hRm2 c hcR
      have hav2_ge3 : 3 ≤ ctx.avail v c₂ := by
        have hmul : ctx.m c * ctx.m c₂ ≤ 4 := Nat.mul_le_mul (show ctx.m c ≤ 2 by omega) hmc2
        omega
      have hroom : (ctx.A c₂).card + 1 ≤ ctx.cap c₂ := by dsimp only [cap]; omega
      have hsw := ctx.hswap v hvP c c₂ hc2_nec.symm (by simp [hfix, hc_ne5]) (by simp [hfix, hc2_ne5]) hvA
        (by dsimp only [avail] at hav2_ge3 ⊢; omega) hv_notA2 hroom
      rw [hcA, hcAv] at hsw; dsimp only [avail] at hav1 hav2_ge3; omega
    -- Hence every c2 in Skip has A c2 = P \ {v}, so c2 notin R and v' in A c2 for ALL c2 in Skip!
    obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq hSkip_ge2
    obtain ⟨ca, cb, hneab, hs2eq⟩ := card_eq_two.mp hs2c
    have hcaS : ca ∈ Skip := hs2sub (hs2eq ▸ mem_insert_self _ _)
    have hcbS : cb ∈ Skip := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hAca : ctx.A ca = ctx.P.erase v := eq_of_subset_of_card_le
      (fun u hu => mem_erase.mpr ⟨fun h => hv_only ca (mem_erase.mp (mem_filter.mp hcaS).1).1 (mem_erase.mp (mem_erase.mp (mem_filter.mp hcaS).1).2).1 (h ▸ hu), ctx.hAsub ca hu⟩)
      (by rw [card_erase_of_mem hvP, hSkip_Ac3 ca hcaS]; dsimp only [P, d2] at hP4; omega)
    have hAcb : ctx.A cb = ctx.P.erase v := eq_of_subset_of_card_le
      (fun u hu => mem_erase.mpr ⟨fun h => hv_only cb (mem_erase.mp (mem_filter.mp hcbS).1).1 (mem_erase.mp (mem_erase.mp (mem_filter.mp hcbS).1).2).1 (h ▸ hu), ctx.hAsub cb hu⟩)
      (by rw [card_erase_of_mem hvP, hSkip_Ac3 cb hcbS]; dsimp only [P, d2] at hP4; omega)
    have hca_notR : ca ∉ R := fun h => by
      have hsub : ctx.A ca ⊆ {v₁, v₂} := by rw [← hPR2]; exact subset_biUnion_of_mem ctx.A h
      have hle : (ctx.A ca).card ≤ 2 := (card_le_card hsub).trans (by rw [card_pair hv12])
      have := hSkip_Ac3 ca hcaS; omega
    have hcb_notR : cb ∉ R := fun h => by
      have hsub : ctx.A cb ⊆ {v₁, v₂} := by rw [← hPR2]; exact subset_biUnion_of_mem ctx.A h
      have hle : (ctx.A cb).card ≤ 2 := (card_le_card hsub).trans (by rw [card_pair hv12])
      have := hSkip_Ac3 cb hcbS; omega
    -- Let v' be the other vertex in A c = {v1, v2}
    have hex_v' : ∃ v' ∈ ctx.A c, v' ≠ v := by
      have hpos : 0 < ((ctx.A c).erase v).card := by rw [card_erase_of_mem hvA, hAc2]; omega
      obtain ⟨v', hv'⟩ := card_pos.mp hpos; exact ⟨v', mem_of_mem_erase hv', (mem_erase.mp hv').1⟩
    obtain ⟨v', hv'A, hv'ne⟩ := hex_v'
    have hv'P : v' ∈ ctx.P := ctx.hAsub c hv'A
    have hv'ca : v' ∈ ctx.A ca := by rw [hAca]; exact mem_erase.mpr ⟨hv'ne, hv'P⟩
    have hv'cb : v' ∈ ctx.A cb := by rw [hAcb]; exact mem_erase.mpr ⟨hv'ne, hv'P⟩
    -- Count degR R v' <= need v' - 2 (minus 1 more if v' in A 5)!
    have hdeg_v' : ctx.degR R v' + 2 + (if v' ∈ ctx.A 5 then 1 else 0) ≤ ctx.need v' := by
      let OutV := ({ca, cb} : Finset (Fin 6)) ∪ (if v' ∈ ctx.A 5 then {5} else ∅)
      have hdRO : Disjoint (R.filter fun x => v' ∈ ctx.A x) OutV := disjoint_left.mpr fun x h1 h2 => by
        have hxR := (mem_filter.mp h1).1
        simp only [OutV, mem_union, mem_insert, mem_singleton] at h2
        rcases h2 with (rfl | rfl) | h5
        · exact hca_notR hxR
        · exact hcb_notR hxR
        · split_ifs at h5
          · exact h5_notR (mem_singleton.mp h5 ▸ hxR)
          · exact absurd h5 (notMem_empty x)
      have hsub : (R.filter fun x => v' ∈ ctx.A x) ∪ OutV ⊆ univ.filter fun x : Fin 6 => v' ∈ ctx.A x := by
        intro x hx; rcases mem_union.mp hx with h1 | h2
        · exact mem_filter.mpr ⟨mem_univ x, (mem_filter.mp h1).2⟩
        · simp only [OutV, mem_union, mem_insert, mem_singleton] at h2
          rcases h2 with (rfl | rfl) | h5
          · exact mem_filter.mpr ⟨mem_univ _, hv'ca⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv'cb⟩
          · split_ifs at h5 with h5m
            · exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp h5 ▸ h5m⟩
            · exact absurd h5 (notMem_empty x)
      have hOcard : OutV.card = 2 + (if v' ∈ ctx.A 5 then 1 else 0) := by
        have hca5 : ca ≠ 5 := (mem_erase.mp (mem_erase.mp (mem_filter.mp hcaS).1).2).1
        have hcb5 : cb ≠ 5 := (mem_erase.mp (mem_erase.mp (mem_filter.mp hcbS).1).2).1
        dsimp only [OutV]; split_ifs
        · rw [card_union_of_disjoint (disjoint_singleton_right.mpr (by simp [hca5.symm, hcb5.symm])), card_pair hneab, card_singleton]
        · rw [union_empty, card_pair hneab]
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdRO, hOcard, ctx.hAdeg v' hv'P] at hle
      dsimp only [degR, need, d2]; omega
    -- Since c is stuck (A c = {v, v'}, degR v = 1, avail v c = 1), check b_c in {0, 1}:
    -- At b = 0: v has avail 1 >= degR 1 (not in B_0), so v' must be in B_0 -> avail v' c + 1 <= degR v'
    -- At b = 1: both v and v' must be in B_1 -> avail v' c <= degR v'
    -- In BOTH cases: avail v' c <= degR v'!
    have hav_v'_le : ctx.avail v' c ≤ ctx.degR R v' := by
      obtain ⟨b, hb_lt, hb_ge⟩ := ctx.stuck_witness hcR (hstuck c hcR)
      have hb1 : b ≤ 1 := by omega
      by_cases hb0 : b = 0
      · obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((ctx.A c).filter fun u => ctx.avail u c + 1 ≤ ctx.degR R u + b).card)
        have huv : u ≠ v := fun h => by have := (mem_filter.mp hu).2; subst h; omega
        have hu_eq : u = v' := by
          have h1 : u ∈ ({v₁, v₂} : Block13) := hAc_eq ▸ (mem_filter.mp hu).1
          have h2 : v ∈ ({v₁, v₂} : Block13) := hAc_eq ▸ hvA
          have h3 : v' ∈ ({v₁, v₂} : Block13) := hAc_eq ▸ hv'A
          simp only [mem_insert, mem_singleton] at h1 h2 h3
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> tauto
        have := (mem_filter.mp hu).2; subst hu_eq; omega
      · have hb_eq1 : b = 1 := by omega
        have hBeq : ((ctx.A c).filter fun u => ctx.avail u c + 1 ≤ ctx.degR R u + 1) = ctx.A c :=
          eq_of_subset_of_card_le (filter_subset _ _) (by rw [hb_eq1] at hb_ge; omega)
        have hv'B : v' ∈ (ctx.A c).filter fun u => ctx.avail u c + 1 ≤ ctx.degR R u + 1 := by rw [hBeq]; exact hv'A
        have := (mem_filter.mp hv'B).2; omega
    -- Now case split d2 v': EVERY case gives avail v' c > degR R v'!
    rcases ctx.P_bounds.2.2.1 v' hv'P with ⟨h4, _, h12⟩ | ⟨h4, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, _, h8⟩
    · have hv'5 : v' ∈ ctx.A 5 := by rw [hA5]; exact mem_sdiff.mpr ⟨hv'P, fun h => by have := ctx.w_eq3_of_mem_S_light_d4_0 h4 (by omega) h; omega⟩
      have hav4 : 4 ≤ ctx.avail v' c := by have := ctx.avail_ge_sub v' c (ctx.not_mem_S_of_mem_A hv'A); omega
      have hvs : v' = ctx.s := ctx.hs00 v' hv'P h12
      rw [if_pos hv'5] at hdeg_v'; dsimp only [need] at hdeg_v'; rw [if_pos hvs] at hdeg_v'; omega
    · have hv'5 : v' ∈ ctx.A 5 := by rw [hA5]; exact mem_sdiff.mpr ⟨hv'P, fun h => by have := ctx.w_eq3_of_mem_S_light_d4_0 h4 (by omega) h; omega⟩
      have hav2 : 2 ≤ ctx.avail v' c := by have := ctx.avail_ge_sub v' c (ctx.not_mem_S_of_mem_A hv'A); omega
      rw [if_pos hv'5] at hdeg_v'; dsimp only [need] at hdeg_v'; split_ifs at hdeg_v' <;> omega
    · have hav2 := ctx.avail_ge2_of_d2_ge9_w8 hv'P (by omega) hwc8 (ctx.not_mem_S_of_mem_A hv'A)
      dsimp only [need] at hdeg_v'; split_ifs at hdeg_v' <;> omega
    · have hv'5 : v' ∈ ctx.A 5 := by rw [hA5]; exact mem_sdiff.mpr ⟨hv'P, fun h => by have := ctx.w_eq3_of_mem_S_light_d4_0 h4 (by omega) h; omega⟩
      have hpos : 1 ≤ ctx.degR R v' := ctx.degR_pos_of_mem_A hcR hv'A
      rw [if_pos hv'5] at hdeg_v'; dsimp only [need] at hdeg_v'; split_ifs at hdeg_v' <;> omega
  -- From hav_ge2, R.card >= 2 (if R = {c0}, degR = 1 and avail >= 2 -> c0 peels!)
  have hR_ge2 : 2 ≤ R.card := by
    by_contra hlt
    have hR1 : R.card = 1 := by have := card_pos.mpr hRne; omega
    obtain ⟨c₀, rfl⟩ := card_eq_one.mp hR1
    obtain ⟨b, hb_lt, hb_ge⟩ := ctx.stuck_witness (mem_singleton_self c₀) (hstuck c₀ (mem_singleton_self c₀))
    have hAc_le2 : (ctx.A c₀).card ≤ 2 := by
      have hsub : ctx.A c₀ ⊆ {v₁, v₂} := by rw [← hPR2]; exact subset_biUnion_of_mem ctx.A (mem_singleton_self c₀)
      exact (card_le_card hsub).trans (by rw [card_pair hv12])
    have hb1 : b ≤ 1 := by omega
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((ctx.A c₀).filter fun u => ctx.avail u c₀ + 1 ≤ ctx.degR {c₀} u + b).card)
    have huA := (mem_filter.mp hu).1; have hle := (mem_filter.mp hu).2
    have hdeg1 : ctx.degR {c₀} u = 1 := by dsimp only [degR]; rw [filter_singleton, if_pos huA, card_singleton]
    have hav2 := hav_ge2 c₀ (mem_singleton_self c₀) u huA
    omega
  -- Finally, pair union bound: m c1 = m c2 = 2 -> d2 v - 4 >= degR R v + 2!
  refine ⟨hR_ge2, hav_ge2, fun v hv c₁ hc1R c₂ hc2R hne hv1 hv2 => ?_⟩
  have hu := avail_union_pair_bound ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.c3 ctx.S ctx.hS_def v c₁ c₂ hne
  have hm1 : (ctx.L3.attach.filter fun A => ctx.c3 A = c₁).card = 2 := by
    rw [color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 c₁, ← ctx.ha_def c₁, ← ctx.hb_def c₁]
    exact hRm2 c₁ hc1R
  have hm2 : (ctx.L3.attach.filter fun A => ctx.c3 A = c₂).card = 2 := by
    rw [color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 c₂, ← ctx.ha_def c₂, ← ctx.hb_def c₂]
    exact hRm2 c₂ hc2R
  rw [hm1, hm2] at hu
  have hvP := ctx.hAsub c₁ hv1
  rcases ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, h12⟩ | ⟨h4, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, _, h8⟩
  · have := (hdeg_le_d2 v hvP).2 h4; dsimp only [d2] at h12 this; omega
  · have := (hdeg_le_d2 v hvP).2 h4; dsimp only [d2] at h10 this; omega
  · have := (hdeg_le_d2 v hvP).1; dsimp only [d2] at h9 this; omega
  · have := (hdeg_le_d2 v hvP).2 h4; have hpos := ctx.degR_pos_of_mem_A hc1R hv1
    have hge2 : 2 ≤ ctx.degR R v := by
      have hsub : ({c₁, c₂} : Finset (Fin 6)) ⊆ R.filter fun c => v ∈ ctx.A c :=
        insert_subset (mem_filter.mpr ⟨hc1R, hv1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc2R, hv2⟩))
      exact (by rw [card_pair hne] : 2 = ({c₁, c₂} : Finset (Fin 6)).card) ▸ card_le_card hsub
    dsimp only [d2] at h8 this; omega

/-- Reusable `|P| = 4` counting profile (used in both DC1 and General):
    `∑_{v ∈ P} d2 v ≤ 36`, at most 2 vertices with `d4 = 0`, zero vertices with `d2 = 12`,
    and at most 1 vertex with `d2 = 10`. -/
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

/-- In DC1 (`w 5 = 4`), all vertices of `P ∩ S 5` lie in the unique 4-block of color 5,
    have `(d4, d3, d2) = (1, 0, 9)`, lie in no `S c` for `c ≠ 5`, and share the exact same `avail`. -/
private lemma dc1_S5_props (hw5_4 : ctx.w 5 = 4) :
    (∀ v ∈ ctx.P ∩ ctx.S 5, ctx.d4 v = 1 ∧ ctx.d3 v = 0 ∧ ctx.d2 v = 9 ∧ ∀ c : Fin 6, c ≠ 5 → v ∉ ctx.S c) ∧
    (∀ u ∈ ctx.P ∩ ctx.S 5, ∀ v ∈ ctx.P ∩ ctx.S 5, ∀ c : Fin 6, c ≠ 5 → ctx.avail u c = ctx.avail v c) := by
  have hcard1 : (ctx.L3.attach.filter fun A => ctx.c3 A = 5).card = 1 := ctx.hlight_one 5 (by omega)
  obtain ⟨Q, hQeq⟩ := card_eq_one.mp hcard1
  have hQmem : Q ∈ ctx.L3.attach.filter fun A => ctx.c3 A = 5 := by rw [hQeq]; exact mem_singleton_self Q
  have hQL3 : Q.1 ∈ ctx.L3 := Q.2
  have hQL : Q.1 ∈ ctx.L := by have h := Q.2; simp only [ctx.hL3_def, mem_filter] at h; exact h.1
  have hS5_eq : ctx.S 5 = Q.1 := by rw [ctx.hS_def 5, hQeq, singleton_biUnion]
  have hQ4 : Q.1.card = 4 := by have := ctx.hw_def 5; rw [hS5_eq] at this; omega
  have hbase : ∀ v ∈ ctx.P ∩ ctx.S 5, ctx.d4 v = 1 ∧ ctx.d3 v = 0 ∧ ctx.d2 v = 9 ∧ ∀ c : Fin 6, c ≠ 5 → v ∉ ctx.S c := by
    intro v hv
    have hvP := (mem_inter.mp hv).1; have hvS5 := (mem_inter.mp hv).2
    have hvQ : v ∈ Q.1 := hS5_eq ▸ hvS5
    have hd4_pos : 1 ≤ ctx.d4 v := card_pos.mpr ⟨Q.1, mem_filter.mpr ⟨hQL, hQ4, hvQ⟩⟩
    rcases ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, h3, h9⟩ | ⟨h4, _, _⟩
    · omega
    · omega
    · refine ⟨h4, h3, h9, fun c hc5 hvSc => ?_⟩
      have hin := ctx.inS_card v
      have hpair : ({c, (5 : Fin 6)} : Finset (Fin 6)) ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c' :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hvSc⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hvS5⟩))
      have hle := card_le_card hpair
      rw [card_pair hc5] at hle; omega
    · omega
  refine ⟨hbase, fun u hu v hv c hc5 => ?_⟩
  have h1 := hbase u hu; have h2 := hbase v hv
  exact same_quad_avail_eq ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 hQL hQ4
    (hS5_eq ▸ (mem_inter.mp hu).2) (hS5_eq ▸ (mem_inter.mp hv).2)
    h1.1 h1.2.1 h2.1 h2.2.1 (h1.2.2.2 c hc5) (h2.2.2.2 c hc5)

/-- In DC1 (`|P| = 4, w 0 ≤ 8, w 5 = 4`), `|P ∩ S 5| ≤ 3`. -/
private lemma dc1_K_le3 (hP4 : ctx.P.card = 4) (hw0_8 : ctx.w 0 ≤ 8) (hw5_4 : ctx.w 5 = 4) :
    (ctx.P ∩ ctx.S 5).card ≤ 3 := by
  by_contra hgt; push Not at hgt
  have hK4 : (ctx.P ∩ ctx.S 5).card = 4 := le_antisymm ((card_le_card inter_subset_left).trans (le_of_eq hP4)) hgt
  have hPS5 : ctx.P = ctx.S 5 := by
    have h1 : ctx.P ∩ ctx.S 5 = ctx.P := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : ctx.P ∩ ctx.S 5 = ctx.S 5 := eq_of_subset_of_card_le inter_subset_right (by have := ctx.hw_def 5; omega)
    exact h1.symm.trans h2
  have hS5p := (ctx.dc1_S5_props hw5_4).1
  have hm_all : ∀ c : Fin 6, c ≠ 5 → ctx.m c = 2 := by
    have hm5 : ctx.m 5 = 1 := (ctx.m_eq1_iff 5).mpr (by omega)
    have hle2 : ∀ c : Fin 6, c ≠ 5 → ctx.m c ≤ 2 := fun c _ => by
      have hw8 : ctx.w c ≤ 8 := (ctx.hw_sort 0 c (Fin.zero_le c)).trans hw0_8
      have := ctx.hw_eq c; have := ctx.ha_le2 c; dsimp only [m]; omega
    intro c hc
    have hcE : c ∈ (univ : Finset (Fin 6)).erase 5 := mem_erase.mpr ⟨hc, mem_univ _⟩
    have hsum1 : ctx.m 5 + ∑ c' ∈ (univ : Finset (Fin 6)).erase 5, ctx.m c' = 11 := by
      rw [add_sum_erase univ ctx.m (mem_univ 5)]; exact ctx.sum_m
    have hsum2 := add_sum_erase ((univ : Finset (Fin 6)).erase 5) ctx.m hcE
    have hoth : ∑ c' ∈ ((univ : Finset (Fin 6)).erase 5).erase c, ctx.m c' ≤ 8 := by
      calc ∑ c' ∈ ((univ : Finset (Fin 6)).erase 5).erase c, ctx.m c'
          ≤ ∑ _c' ∈ ((univ : Finset (Fin 6)).erase 5).erase c, 2 :=
            sum_le_sum fun c' hc' => hle2 c' (mem_erase.mp (mem_of_mem_erase hc')).1
        _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcE, card_erase_of_mem (mem_univ 5), card_univ, Fintype.card_fin]
    have := hle2 c hc; omega
  have hw01 : 7 ≤ ctx.w 0 ∧ 7 ≤ ctx.w 1 := by
    have hsw := ctx.sum_w; rw [Fin.sum_univ_six] at hsw
    have h01 := ctx.hw_sort 0 1 (by decide); have h12 := ctx.hw_sort 1 2 (by decide)
    have h23 := ctx.hw_sort 2 3 (by decide); have h34 := ctx.hw_sort 3 4 (by decide)
    omega
  obtain ⟨v, hvP⟩ := card_pos.mp (by omega : 0 < ctx.P.card)
  have hvI : v ∈ ctx.P ∩ ctx.S 5 := mem_inter.mpr ⟨hvP, hPS5 ▸ hvP⟩
  have hv9 := (hS5p v hvI).2.2.1
  have hvnot0 := (hS5p v hvI).2.2.2 0 (by decide)
  have hvnot1 := (hS5p v hvI).2.2.2 1 (by decide)
  have hadd := ctx.avail_add_avail v (by decide : (0 : Fin 6) ≠ 1) hvnot0 hvnot1
  rw [hm_all 0 (by decide), hm_all 1 (by decide)] at hadd
  -- Since `S 5 = P`, every `x ∈ S 5` has `x ∉ S c` for `c ≠ 5`, so `S 5` is disjoint from `S 0` and `S 1`,
  -- hence `avail v c ≤ (univ \ (S 5 ∪ S c)).card = 13 - 4 - w c = 9 - w c`!
  have hav_le : ∀ c : Fin 6, c ≠ 5 → ctx.avail v c ≤ 9 - ctx.w c := by
    intro c hc5
    have hdisj : Disjoint (ctx.S 5) (ctx.S c) := disjoint_left.mpr fun x hx5 hxc =>
      (hS5p x (mem_inter.mpr ⟨hPS5.symm ▸ hx5, hx5⟩)).2.2.2 c hc5 hxc
    have hcard_eq : ctx.avail v c = (((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c).card := by
      dsimp only [avail]
      exact (card_N2_sdiff_eq_avail ctx.L ctx.hlin v (ctx.S c) ((hS5p v hvI).2.2.2 c hc5)).symm
    have hsub : ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ ctx.S c ⊆
        univ \ (ctx.S 5 ∪ ctx.S c) := by
      intro x hx
      rw [mem_sdiff] at hx ⊢
      refine ⟨mem_univ _, fun hxu => ?_⟩
      rcases mem_union.mp hxu with hx5 | hxc
      · rcases mem_biUnion.mp hx.1 with ⟨e, he, hxe⟩
        have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2.1; have hve := (mem_filter.mp he).2.2
        have hxv := (mem_erase.mp hxe).1; have hxe' := (mem_erase.mp hxe).2
        have hcard1 := ctx.hlight_one 5 (by omega)
        obtain ⟨Q, hQeq⟩ := card_eq_one.mp hcard1
        have hQmem : Q ∈ ctx.L3.attach.filter fun A => ctx.c3 A = 5 := by rw [hQeq]; exact mem_singleton_self Q
        have hQL : Q.1 ∈ ctx.L := by have h := Q.2; simp only [ctx.hL3_def, mem_filter] at h; exact h.1
        have hS5_eq : ctx.S 5 = Q.1 := by rw [ctx.hS_def 5, hQeq, singleton_biUnion]
        have hQ4 : Q.1.card = 4 := by have := ctx.hw_def 5; rw [hS5_eq] at this; omega
        have hne : e ≠ Q.1 := fun h => by rw [h] at he2; omega
        have hpair : ({v, x} : Block13) ⊆ e ∩ Q.1 :=
          insert_subset (mem_inter.mpr ⟨hve, hS5_eq ▸ (hPS5 ▸ hvP)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxe', hS5_eq ▸ hx5⟩))
        have hle := (card_le_card hpair).trans (ctx.hlin e heL Q.1 hQL hne)
        rw [card_pair hxv.symm] at hle; omega
      · exact hx.2 hxc
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdisj,
      ← ctx.hw_def 5, ← ctx.hw_def c] at hle
    omega
  have h0 := hav_le 0 (by decide); have h1 := hav_le 1 (by decide)
  omega

end Ctx6

/-- Bundled Direct Case 1 context (`|P| = 4`, `w 0 ≤ 8`, `w 5 = 4`, `|PR R| ≥ 3`) for modular,
    fast-compiling `pr3_contra_dc1`. -/
private structure DC1Ctx where
  ctx : Ctx6
  R : Finset (Fin 6)
  hRne : R.Nonempty
  hstuck : ∀ c ∈ R, ¬ ctx.CanLast R c
  hcA : ctx.cA = 22
  hcAv : ctx.cAv = 21
  hfix : ctx.fix_mask = {5}
  hP4 : ctx.P.card = 4
  hw0_8 : ctx.w 0 ≤ 8
  hw5_4 : ctx.w 5 = 4
  hA5 : ctx.A 5 = ctx.P \ ctx.S 5
  hs_c5 : (ctx.P ∩ ctx.S 5).Nonempty → ctx.s ∈ ctx.S 5
  hPR3 : 3 ≤ (ctx.PR R).card

namespace DC1Ctx

variable (dc : DC1Ctx)

private abbrev H (_dc : DC1Ctx) : Finset (Fin 6) := univ.erase 5
private abbrev K : ℕ := (dc.ctx.P ∩ dc.ctx.S 5).card
private abbrev degH (v : Fin 13) : ℕ := (dc.H.filter fun c => v ∈ dc.ctx.A c).card
private abbrev F (v : Fin 13) : Finset (Fin 6) := dc.H.filter fun c => v ∉ dc.ctx.S c ∧ v ∉ dc.ctx.A c
private abbrev H3 : Block13 := dc.ctx.P.filter fun v => dc.degH v = 3

private lemma H_card : dc.H.card = 5 := by simp [H]
private lemma R_heavy : ∀ c ∈ dc.R, 6 ≤ dc.ctx.w c := dc.ctx.no_light_in_R dc.hstuck
private lemma not_mem_R_5 : (5 : Fin 6) ∉ dc.R := fun h => by have := dc.R_heavy 5 h; have := dc.hw5_4; omega
private lemma R_sub_H : dc.R ⊆ dc.H := fun _ hc => mem_erase.mpr ⟨fun h => dc.not_mem_R_5 (h ▸ hc), mem_univ _⟩
private lemma degR_le_degH (v : Fin 13) : dc.ctx.degR dc.R v ≤ dc.degH v :=
  card_le_card fun _ hc => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩

private lemma Hm2 {c : Fin 6} (hc : c ∈ dc.H) : dc.ctx.m c = 2 := by
  have hm5 : dc.ctx.m 5 = 1 := (dc.ctx.m_eq1_iff 5).mpr (by have := dc.hw5_4; omega)
  have hle2 : ∀ c' : Fin 6, c' ≠ 5 → dc.ctx.m c' ≤ 2 := fun c' _ => by
    have hw8 : dc.ctx.w c' ≤ 8 := (dc.ctx.hw_sort 0 c' (Fin.zero_le c')).trans dc.hw0_8
    have := dc.ctx.hw_eq c'; have := dc.ctx.ha_le2 c'; dsimp only [Ctx6.m]; omega
  have hsum1 : dc.ctx.m 5 + ∑ c' ∈ dc.H, dc.ctx.m c' = 11 := by
    rw [add_sum_erase univ dc.ctx.m (mem_univ 5)]; exact dc.ctx.sum_m
  have hsum2 := add_sum_erase dc.H dc.ctx.m hc
  have hoth : ∑ c' ∈ dc.H.erase c, dc.ctx.m c' ≤ 8 := by
    calc ∑ c' ∈ dc.H.erase c, dc.ctx.m c'
        ≤ ∑ _c' ∈ dc.H.erase c, 2 := sum_le_sum fun c' hc' => hle2 c' (mem_erase.mp (mem_of_mem_erase hc')).1
      _ = 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc, dc.H_card]
  have := hle2 c (mem_erase.mp hc).1; omega

private lemma Hcap {c : Fin 6} (_ : c ∈ dc.H) : 4 ≤ dc.ctx.cap c := by
  have hw8 : dc.ctx.w c ≤ 8 := (dc.ctx.hw_sort 0 c (Fin.zero_le c)).trans dc.hw0_8
  dsimp only [Ctx6.cap]; omega

private lemma Pprof : (∑ v ∈ dc.ctx.P, dc.ctx.d2 v) ≤ 36 ∧
    (dc.ctx.P.filter fun v => dc.ctx.d4 v = 0).card ≤ 2 ∧
    (∀ v ∈ dc.ctx.P, dc.ctx.d2 v ≠ 12) ∧
    (dc.ctx.P.filter fun v => dc.ctx.d2 v = 10).card ≤ 1 := dc.ctx.P4_profile dc.hP4
private lemma S5p : (∀ v ∈ dc.ctx.P ∩ dc.ctx.S 5, dc.ctx.d4 v = 1 ∧ dc.ctx.d3 v = 0 ∧ dc.ctx.d2 v = 9 ∧ ∀ c : Fin 6, c ≠ 5 → v ∉ dc.ctx.S c) ∧
    (∀ u ∈ dc.ctx.P ∩ dc.ctx.S 5, ∀ v ∈ dc.ctx.P ∩ dc.ctx.S 5, ∀ c : Fin 6, c ≠ 5 → dc.ctx.avail u c = dc.ctx.avail v c) :=
  dc.ctx.dc1_S5_props dc.hw5_4
private lemma K_le3 : dc.K ≤ 3 := dc.ctx.dc1_K_le3 dc.hP4 dc.hw0_8 dc.hw5_4

private lemma not_S5_of_d2_ne9 {v : Fin 13} (hvP : v ∈ dc.ctx.P) (hne9 : dc.ctx.d2 v ≠ 9) : v ∉ dc.ctx.S 5 :=
  fun h => hne9 (dc.S5p.1 v (mem_inter.mpr ⟨hvP, h⟩)).2.2.1

private lemma Ac_le3_of_mem_F {v : Fin 13} {c' : Fin 6} (hvP : v ∈ dc.ctx.P) (hc'F : c' ∈ dc.F v) :
    (dc.ctx.A c').card ≤ 3 := by
  have hss : dc.ctx.A c' ⊂ dc.ctx.P := Finset.ssubset_iff_subset_ne.mpr
    ⟨dc.ctx.hAsub c', fun h => (mem_filter.mp hc'F).2.2 (h ▸ hvP)⟩
  have := card_lt_card hss; have := dc.hP4; omega

private lemma degH_eq {v : Fin 13} (hvP : v ∈ dc.ctx.P) :
    dc.degH v = if v ∈ dc.ctx.S 5 then dc.ctx.need v else dc.ctx.need v - 1 := by
  have hadeg := dc.ctx.hAdeg v hvP
  have hsplit : (univ.filter fun c : Fin 6 => v ∈ dc.ctx.A c).card =
      dc.degH v + (if v ∈ dc.ctx.A 5 then 1 else 0) := by
    dsimp only [degH, H]
    by_cases h5 : v ∈ dc.ctx.A 5
    · rw [if_pos h5]
      have heq : (univ.filter fun c : Fin 6 => v ∈ dc.ctx.A c).erase 5 =
          (univ.erase 5).filter fun c => v ∈ dc.ctx.A c := by
        ext c; simp only [mem_erase, mem_filter, mem_univ, true_and]; tauto
      have hmem5 : (5 : Fin 6) ∈ univ.filter fun c : Fin 6 => v ∈ dc.ctx.A c := mem_filter.mpr ⟨mem_univ _, h5⟩
      rw [← heq, card_erase_add_one hmem5]
    · rw [if_neg h5, add_zero]
      congr 1; ext c; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      exact ⟨fun h => ⟨fun hc => h5 (hc ▸ h), h⟩, fun h => h.2⟩
  have hv5 : v ∈ dc.ctx.A 5 ↔ v ∉ dc.ctx.S 5 := by rw [dc.hA5, mem_sdiff]; exact ⟨fun h => h.2, fun h => ⟨hvP, h⟩⟩
  dsimp only [Ctx6.need, Ctx6.d2] at hadeg ⊢
  by_cases hvS5 : v ∈ dc.ctx.S 5
  · rw [if_pos hvS5]; rw [if_neg (mt hv5.mp (not_not.mpr hvS5))] at hsplit; omega
  · rw [if_neg hvS5]; rw [if_pos (hv5.mpr hvS5)] at hsplit; omega

private lemma sum_H_exact : ∑ c ∈ dc.H, (dc.ctx.A c).card + 29 = (∑ v ∈ dc.ctx.P, dc.ctx.d2 v) + dc.K := by
  have hA5_card : (dc.ctx.A 5).card + dc.K = 4 := by
    dsimp only [K]; rw [dc.hA5, card_sdiff_add_card_inter, dc.hP4]
  have htot := dc.ctx.sum_Ac_eq_sum_need
  have h5add : (dc.ctx.A 5).card + ∑ c ∈ dc.H, (dc.ctx.A c).card = ∑ c : Fin 6, (dc.ctx.A c).card :=
    add_sum_erase univ (fun c => (dc.ctx.A c).card) (mem_univ 5)
  have hsum_need : ∑ v ∈ dc.ctx.P, dc.ctx.need v + 25 = ∑ v ∈ dc.ctx.P, dc.ctx.d2 v := by
    have h1 := add_sum_erase dc.ctx.P dc.ctx.need dc.ctx.hsP
    have h2 := add_sum_erase dc.ctx.P dc.ctx.d2 dc.ctx.hsP
    have hrest : ∑ v ∈ dc.ctx.P.erase dc.ctx.s, dc.ctx.need v + 18 = ∑ v ∈ dc.ctx.P.erase dc.ctx.s, dc.ctx.d2 v := by
      have hstep : ∑ v ∈ dc.ctx.P.erase dc.ctx.s, (dc.ctx.need v + 6) = ∑ v ∈ dc.ctx.P.erase dc.ctx.s, dc.ctx.d2 v :=
        sum_congr rfl fun v hv => by
          dsimp only [Ctx6.need]; rw [if_neg (mem_erase.mp hv).1]
          have := (mem_filter.mp (mem_of_mem_erase hv)).2; dsimp only [Ctx6.d2] at this ⊢; omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem dc.ctx.hsP, dc.hP4] at hstep; omega
    have hs8 : 8 ≤ dc.ctx.d2 dc.ctx.s := (mem_filter.mp dc.ctx.hsP).2
    have hns : dc.ctx.need dc.ctx.s = dc.ctx.d2 dc.ctx.s - 7 := by dsimp only [Ctx6.need]; rw [if_pos rfl]
    omega
  omega

private lemma sum_H_le : ∑ c ∈ dc.H, (dc.ctx.A c).card ≤ 7 + dc.K := by
  have := dc.sum_H_exact; have := dc.Pprof.1; omega

private lemma sum_degH : ∑ v ∈ dc.ctx.P, dc.degH v = ∑ c ∈ dc.H, (dc.ctx.A c).card := by
  dsimp only [degH]; simp_rw [card_filter]; rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (dc.ctx.hAsub c)]

private lemma sum_degR : ∑ v ∈ dc.ctx.P, dc.ctx.degR dc.R v = ∑ c ∈ dc.R, (dc.ctx.A c).card := by
  dsimp only [Ctx6.degR]; simp_rw [card_filter]; rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (dc.ctx.hAsub c)]

private lemma F_card {v : Fin 13} (_ : v ∈ dc.ctx.P) :
    (dc.F v).card + dc.degH v + (dc.H.filter fun c => v ∈ dc.ctx.S c).card = 5 := by
  have hdisj1 : Disjoint (dc.F v) (dc.H.filter fun c => v ∈ dc.ctx.A c) :=
    disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.2 (mem_filter.mp h2).2
  have hdisj2 : Disjoint (dc.F v ∪ dc.H.filter fun c => v ∈ dc.ctx.A c) (dc.H.filter fun c => v ∈ dc.ctx.S c) :=
    disjoint_left.mpr fun c h1 h2 => by
      rcases mem_union.mp h1 with hF | hA
      · exact (mem_filter.mp hF).2.1 (mem_filter.mp h2).2
      · exact dc.ctx.not_mem_S_of_mem_A (mem_filter.mp hA).2 (mem_filter.mp h2).2
  have hunion : (dc.F v ∪ dc.H.filter fun c => v ∈ dc.ctx.A c) ∪ (dc.H.filter fun c => v ∈ dc.ctx.S c) = dc.H := by
    ext c; simp only [F, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hcH
      by_cases hS : v ∈ dc.ctx.S c
      · exact Or.inr ⟨hcH, hS⟩
      · by_cases hA : v ∈ dc.ctx.A c
        · exact Or.inl (Or.inr ⟨hcH, hA⟩)
        · exact Or.inl (Or.inl ⟨hcH, hS, hA⟩)
  rw [← card_union_of_disjoint hdisj1, ← card_union_of_disjoint hdisj2, hunion, dc.H_card]

private lemma inSH_eq {v : Fin 13} (hvP : v ∈ dc.ctx.P) :
    (dc.H.filter fun c => v ∈ dc.ctx.S c).card = if v ∈ dc.ctx.S 5 then 0 else dc.ctx.d3 v + dc.ctx.d4 v := by
  by_cases hv5 : v ∈ dc.ctx.S 5
  · rw [if_pos hv5]
    exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hcH =>
      (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.2 c (mem_erase.mp hcH).1)
  · rw [if_neg hv5, add_comm, ← dc.ctx.inS_card v]
    congr 1; ext c; simp only [H, mem_filter, mem_erase, mem_univ, true_and, and_true]
    exact ⟨fun h => h.2, fun h => ⟨fun hc => hv5 (hc ▸ h), h⟩⟩

private lemma degH_le3 {v : Fin 13} (hvP : v ∈ dc.ctx.P) :
    dc.degH v ≤ 3 ∧ (dc.degH v = 3 ↔ v ≠ dc.ctx.s ∧ (v ∈ dc.ctx.S 5 ∨ dc.ctx.d2 v = 10)) := by
  have hdeq := dc.degH_eq hvP; have hno12 := dc.Pprof.2.2.1 v hvP
  rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
  · exact absurd h12 hno12
  · have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
    rw [if_neg hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
    by_cases hvs : v = dc.ctx.s
    · rw [if_pos hvs] at hdeq; exact ⟨by omega, ⟨fun h => by omega, fun h => absurd hvs h.1⟩⟩
    · rw [if_neg hvs] at hdeq; exact ⟨by omega, ⟨fun _ => ⟨hvs, Or.inr h10⟩, fun _ => by omega⟩⟩
  · by_cases hv5 : v ∈ dc.ctx.S 5
    · rw [if_pos hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
      by_cases hvs : v = dc.ctx.s
      · rw [if_pos hvs] at hdeq; exact ⟨by omega, ⟨fun h => by omega, fun h => absurd hvs h.1⟩⟩
      · rw [if_neg hvs] at hdeq; exact ⟨by omega, ⟨fun _ => ⟨hvs, Or.inl hv5⟩, fun _ => by omega⟩⟩
    · rw [if_neg hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
      by_cases hvs : v = dc.ctx.s
      · rw [if_pos hvs] at hdeq; exact ⟨by omega, ⟨fun h => by omega, fun h => absurd hvs h.1⟩⟩
      · rw [if_neg hvs] at hdeq; exact ⟨by omega, ⟨fun h => by omega, fun h => by rcases h.2 with h5 | h10; exact absurd h5 hv5; omega⟩⟩
  · have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
    rw [if_neg hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
    by_cases hvs : v = dc.ctx.s
    · rw [if_pos hvs] at hdeq; exact ⟨by omega, ⟨fun h => by omega, fun h => absurd hvs h.1⟩⟩
    · rw [if_neg hvs] at hdeq; exact ⟨by omega, ⟨fun h => by omega, fun h => by rcases h.2 with h5 | h10; exact absurd h5 hv5; omega⟩⟩

private lemma d2_ge9_of_degH_ge2 {v : Fin 13} (hvP : v ∈ dc.ctx.P) (h2 : 2 ≤ dc.degH v) : 9 ≤ dc.ctx.d2 v := by
  by_contra hlt; push Not at hlt
  have h8 : dc.ctx.d2 v = 8 := by have := (mem_filter.mp hvP).2; omega
  have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
  have hdeq := dc.degH_eq hvP; rw [if_neg hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
  split_ifs at hdeq <;> omega

private lemma H3_le2 : dc.H3.card ≤ 2 := by
  have hsub : dc.H3 ⊆ (dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s ∪ (dc.ctx.P.filter fun v => dc.ctx.d2 v = 10) := by
    intro v hv; have hvP := (mem_filter.mp hv).1
    rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp hv).2) with ⟨hvs, hv5 | h10⟩
    · exact mem_union_left _ (mem_erase.mpr ⟨hvs, mem_inter.mpr ⟨hvP, hv5⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hvP, h10⟩)
  by_cases hK3 : dc.K = 3
  · have ht10_0 : (dc.ctx.P.filter fun v => dc.ctx.d2 v = 10).card = 0 := by
      by_contra hne; obtain ⟨u, hu⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
      have huP := (mem_filter.mp hu).1; have hu10 := (mem_filter.mp hu).2
      have hu5 := dc.not_S5_of_d2_ne9 huP (by omega)
      have hsum_ge : ∑ v ∈ insert u (dc.ctx.P ∩ dc.ctx.S 5), dc.ctx.d2 v = 37 := by
        rw [sum_insert (fun h => hu5 (mem_inter.mp h).2), hu10]
        have h9 : ∑ v ∈ dc.ctx.P ∩ dc.ctx.S 5, dc.ctx.d2 v = ∑ _v ∈ dc.ctx.P ∩ dc.ctx.S 5, 9 :=
          sum_congr rfl fun v hv => (dc.S5p.1 v hv).2.2.1
        rw [h9, sum_const, smul_eq_mul]; change 10 + dc.K * 9 = 37; omega
      have hsub' : insert u (dc.ctx.P ∩ dc.ctx.S 5) ⊆ dc.ctx.P := insert_subset huP inter_subset_left
      have := sum_le_sum_of_subset hsub' (f := dc.ctx.d2)
      have := dc.Pprof.1; omega
    have hs5 : dc.ctx.s ∈ dc.ctx.P ∩ dc.ctx.S 5 := mem_inter.mpr ⟨dc.ctx.hsP, dc.hs_c5 (card_pos.mp (by dsimp only [K] at hK3; omega))⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s) (dc.ctx.P.filter fun v => dc.ctx.d2 v = 10)
    rw [card_erase_of_mem hs5, ht10_0] at h2; dsimp only [K] at hK3; omega
  · by_cases hK0 : dc.K = 0
    · have hemp : dc.ctx.P ∩ dc.ctx.S 5 = ∅ := card_eq_zero.mp hK0
      have h1 := card_le_card hsub
      have h2 := card_union_le ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s) (dc.ctx.P.filter fun v => dc.ctx.d2 v = 10)
      rw [hemp, erase_empty] at h1 h2; rw [card_empty] at h2; have := dc.Pprof.2.2.2; omega
    · have hs5 : dc.ctx.s ∈ dc.ctx.P ∩ dc.ctx.S 5 := mem_inter.mpr ⟨dc.ctx.hsP, dc.hs_c5 (card_pos.mp (by dsimp only [K] at hK0; omega))⟩
      have h1 := card_le_card hsub
      have h2 := card_union_le ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s) (dc.ctx.P.filter fun v => dc.ctx.d2 v = 10)
      rw [card_erase_of_mem hs5] at h2; have := dc.Pprof.2.2.2; have hKle := dc.K_le3; dsimp only [K] at hK3 hK0 hKle; omega

private lemma F_ge {v : Fin 13} (hvP : v ∈ dc.ctx.P) :
    1 ≤ (dc.F v).card ∧ (v ∉ dc.H3 → 2 ≤ (dc.F v).card) ∧ (v = dc.ctx.s ∧ v ∈ dc.ctx.S 5 → (dc.F v).card = 3) := by
  have hFc := dc.F_card hvP; have hinS := dc.inSH_eq hvP; have hdeq := dc.degH_eq hvP
  have hno12 := dc.Pprof.2.2.1 v hvP
  rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
  · exact absurd h12 hno12
  · have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
    rw [if_neg hv5] at hinS hdeq; dsimp only [Ctx6.need] at hdeq
    refine ⟨by split_ifs at hdeq <;> omega, fun hvH3 => ?_, fun h => absurd h.2 hv5⟩
    have hne3 : dc.degH v ≠ 3 := fun h => hvH3 (mem_filter.mpr ⟨hvP, h⟩)
    split_ifs at hdeq <;> omega
  · by_cases hv5 : v ∈ dc.ctx.S 5
    · rw [if_pos hv5] at hinS hdeq; dsimp only [Ctx6.need] at hdeq
      refine ⟨by split_ifs at hdeq <;> omega, fun _ => by split_ifs at hdeq <;> omega, fun h => ?_⟩
      rw [if_pos h.1] at hdeq; omega
    · rw [if_neg hv5] at hinS hdeq; dsimp only [Ctx6.need] at hdeq
      refine ⟨by split_ifs at hdeq <;> omega, fun _ => by split_ifs at hdeq <;> omega, fun h => absurd h.2 hv5⟩
  · have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
    rw [if_neg hv5] at hinS hdeq; dsimp only [Ctx6.need] at hdeq
    refine ⟨by split_ifs at hdeq <;> omega, fun _ => by split_ifs at hdeq <;> omega, fun h => absurd h.2 hv5⟩

private lemma pair_lb {v : Fin 13} {c₁ c₂ : Fin 6} (_ : v ∈ dc.ctx.P)
    (hc1 : c₁ ∈ dc.H) (hc2 : c₂ ∈ dc.H) (hne : c₁ ≠ c₂) (hS1 : v ∉ dc.ctx.S c₁) (hS2 : v ∉ dc.ctx.S c₂) :
    dc.ctx.d2 v - 4 ≤ dc.ctx.avail v c₁ + dc.ctx.avail v c₂ := by
  have hadd := dc.ctx.avail_add_avail v hne hS1 hS2
  rw [dc.Hm2 hc1, dc.Hm2 hc2] at hadd; omega

private lemma swapH {v : Fin 13} {c₁ c₂ : Fin 6} (hvP : v ∈ dc.ctx.P)
    (hc1 : c₁ ∈ dc.H) (hc2F : c₂ ∈ dc.F v) (hvA1 : v ∈ dc.ctx.A c₁) :
    (dc.ctx.avail v c₂ = 0 → dc.ctx.d2 v - 4 ≤ dc.ctx.avail v c₁) ∧
    (1 ≤ dc.ctx.avail v c₂ →
      22 * ((dc.ctx.A c₁).card : ℤ) - 22 * ((dc.ctx.A c₂).card + 1 : ℤ) ≤
      21 * ((dc.ctx.avail v c₁ : ℤ) - (dc.ctx.avail v c₂ : ℤ))) := by
  have hc2H := (mem_filter.mp hc2F).1; have hvS2 := (mem_filter.mp hc2F).2.1; have hvA2 := (mem_filter.mp hc2F).2.2
  have hne : c₁ ≠ c₂ := fun h => hvA2 (h ▸ hvA1)
  have hS1 := dc.ctx.not_mem_S_of_mem_A hvA1
  refine ⟨fun h0 => by have := dc.pair_lb hvP hc1 hc2H hne hS1 hvS2; omega, fun hpos => ?_⟩
  have hc1_nf : c₁ ∉ dc.ctx.fix_mask := by rw [dc.hfix, mem_singleton]; exact (mem_erase.mp hc1).1
  have hc2_nf : c₂ ∉ dc.ctx.fix_mask := by rw [dc.hfix, mem_singleton]; exact (mem_erase.mp hc2H).1
  have hroom : (dc.ctx.A c₂).card + 1 ≤ dc.ctx.cap c₂ := by
    have := dc.Ac_le3_of_mem_F hvP hc2F; have := dc.Hcap hc2H; omega
  have hs := dc.ctx.hswap v hvP c₁ c₂ hne hc1_nf hc2_nf hvA1 hpos hvA2 hroom
  rw [dc.hcA, dc.hcAv] at hs; exact hs

private lemma sw_cor {v : Fin 13} {c₁ c₂ : Fin 6} (hvP : v ∈ dc.ctx.P)
    (hc1 : c₁ ∈ dc.H) (hc2F : c₂ ∈ dc.F v) (hvA1 : v ∈ dc.ctx.A c₁) :
    ((dc.ctx.A c₂).card + 3 ≤ (dc.ctx.A c₁).card → dc.ctx.d2 v - 1 ≤ 2 * dc.ctx.avail v c₁) ∧
    ((dc.ctx.A c₂).card + 2 ≤ (dc.ctx.A c₁).card → dc.ctx.d2 v - 2 ≤ 2 * dc.ctx.avail v c₁) ∧
    ((dc.ctx.A c₂).card + 1 ≤ (dc.ctx.A c₁).card → dc.ctx.d2 v - 4 ≤ 2 * dc.ctx.avail v c₁) ∧
    ((dc.ctx.A c₂).card ≤ (dc.ctx.A c₁).card → dc.ctx.d2 v - 5 ≤ 2 * dc.ctx.avail v c₁) ∧
    (2 * dc.ctx.avail v c₁ ≤ dc.ctx.d2 v - 5 → (dc.ctx.A c₁).card ≤ (dc.ctx.A c₂).card) ∧
    (2 * dc.ctx.avail v c₁ ≤ dc.ctx.d2 v - 6 → (dc.ctx.A c₁).card + 1 ≤ (dc.ctx.A c₂).card) ∧
    (2 * dc.ctx.avail v c₁ ≤ dc.ctx.d2 v - 7 → (dc.ctx.A c₁).card + 2 ≤ (dc.ctx.A c₂).card) := by
  have hc2H := (mem_filter.mp hc2F).1; have hvS2 := (mem_filter.mp hc2F).2.1; have hvA2 := (mem_filter.mp hc2F).2.2
  have hne : c₁ ≠ c₂ := fun h => hvA2 (h ▸ hvA1)
  have hp := dc.pair_lb hvP hc1 hc2H hne (dc.ctx.not_mem_S_of_mem_A hvA1) hvS2
  have hsw := dc.swapH hvP hc1 hc2F hvA1
  have hd8 : 8 ≤ dc.ctx.d2 v := (mem_filter.mp hvP).2
  by_cases h0 : dc.ctx.avail v c₂ = 0
  · have hbig := hsw.1 h0
    refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega⟩
  · have hsw' := hsw.2 (Nat.pos_of_ne_zero h0)
    refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun h => by omega, fun h => by omega, fun h => by omega⟩

private lemma nonlow {v : Fin 13} {c : Fin 6} (hvP : v ∈ dc.ctx.P)
    (hge : dc.ctx.d2 v - 4 ≤ 2 * dc.ctx.avail v c) :
    dc.degH v ≤ dc.ctx.avail v c ∧ (v ∉ dc.H3 → dc.degH v + 1 ≤ dc.ctx.avail v c) := by
  have h3 := dc.degH_le3 hvP; have hno12 := dc.Pprof.2.2.1 v hvP; have hdeq := dc.degH_eq hvP
  rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
  · exact absurd h12 hno12
  · exact ⟨by omega, fun h => by have : dc.degH v ≠ 3 := fun h3' => h (mem_filter.mpr ⟨hvP, h3'⟩); omega⟩
  · exact ⟨by omega, fun h => by have : dc.degH v ≠ 3 := fun h3' => h (mem_filter.mpr ⟨hvP, h3'⟩); omega⟩
  · have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
    rw [if_neg hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
    exact ⟨by split_ifs at hdeq <;> omega, fun _ => by split_ifs at hdeq <;> omega⟩

/-- Step 1: Every `c ∈ R` satisfies `|A c| ≤ 3`. -/
private lemma R_Ac_le3 {c : Fin 6} (hcR : c ∈ dc.R) : (dc.ctx.A c).card ≤ 3 := by
  by_contra hgt; push Not at hgt
  have hcH := dc.R_sub_H hcR
  have hAc4 : (dc.ctx.A c).card = 4 := le_antisymm ((card_le_card (dc.ctx.hAsub c)).trans (le_of_eq dc.hP4)) hgt
  have hAcP : dc.ctx.A c = dc.ctx.P := eq_of_subset_of_card_le (dc.ctx.hAsub c) (by rw [dc.hP4, hAc4])
  have hsum_er : ∑ c' ∈ dc.H.erase c, (dc.ctx.A c').card ≤ 3 + dc.K := by
    have := add_sum_erase dc.H (fun c' => (dc.ctx.A c').card) hcH; have := dc.sum_H_le; omega
  have hall_ge : ∀ v ∈ dc.ctx.P, dc.ctx.d2 v - 4 ≤ 2 * dc.ctx.avail v c := fun v hvP => by
    obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hvP).1; omega : 0 < (dc.F v).card)
    have hlt := dc.Ac_le3_of_mem_F hvP hc'F
    exact (dc.sw_cor hvP hcH hc'F (hAcP ▸ hvP)).2.2.1 (by omega)
  have hs_big : dc.degH dc.ctx.s + 3 ≤ dc.ctx.avail dc.ctx.s c := by
    have hsF_sum : ∑ c' ∈ dc.F dc.ctx.s, (dc.ctx.A c').card ≤ 4 + dc.K - dc.degH dc.ctx.s := by
      have hsub : dc.F dc.ctx.s ⊆ (dc.H.erase c) \ ((dc.H.erase c).filter fun c' => dc.ctx.s ∈ dc.ctx.A c') := by
        intro c' hc'F
        have hc'H := (mem_filter.mp hc'F).1; have hsA' := (mem_filter.mp hc'F).2.2
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hsA' (h ▸ hAcP ▸ dc.ctx.hsP), hc'H⟩, fun h => hsA' (mem_filter.mp h).2⟩
      have hother_card : ((dc.H.erase c).filter fun c' => dc.ctx.s ∈ dc.ctx.A c').card = dc.degH dc.ctx.s - 1 := by
        have heq : (dc.H.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').erase c =
            (dc.H.erase c).filter fun c' => dc.ctx.s ∈ dc.ctx.A c' := by
          ext c'; simp only [mem_erase, mem_filter]; tauto
        rw [← heq, card_erase_of_mem (mem_filter.mpr ⟨hcH, hAcP ▸ dc.ctx.hsP⟩)]
      have hother_sum : dc.degH dc.ctx.s - 1 ≤ ∑ c' ∈ (dc.H.erase c).filter fun c' => dc.ctx.s ∈ dc.ctx.A c', (dc.ctx.A c').card := by
        calc dc.degH dc.ctx.s - 1 = ∑ _c' ∈ (dc.H.erase c).filter fun c' => dc.ctx.s ∈ dc.ctx.A c', 1 := by
              rw [sum_const, smul_eq_mul, mul_one, hother_card]
          _ ≤ _ := sum_le_sum fun c' hc' => card_pos.mpr ⟨dc.ctx.s, (mem_filter.mp hc').2⟩
      have hpart := sum_sdiff (filter_subset (fun c' => dc.ctx.s ∈ dc.ctx.A c') (dc.H.erase c)) (f := fun c' => (dc.ctx.A c').card)
      have hle := sum_le_sum_of_subset hsub (f := fun c' => (dc.ctx.A c').card)
      omega
    have hFs_lt : 4 + dc.K - dc.degH dc.ctx.s < 2 * (dc.F dc.ctx.s).card := by
      by_cases hK0 : dc.K = 0
      · have hs5 : dc.ctx.s ∉ dc.ctx.S 5 := fun h => by
          have := card_pos.mpr ⟨dc.ctx.s, mem_inter.mpr ⟨dc.ctx.hsP, h⟩⟩; change 0 < dc.K at this; omega
        have hFc := dc.F_card dc.ctx.hsP; have hinS := dc.inSH_eq dc.ctx.hsP; have hdeq := dc.degH_eq dc.ctx.hsP
        rw [if_neg hs5] at hinS hdeq; dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq
        have hno12 := dc.Pprof.2.2.1 dc.ctx.s dc.ctx.hsP
        rcases dc.ctx.P_bounds.2.2.1 dc.ctx.s dc.ctx.hsP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · exact absurd h12 hno12
        · omega
        · omega
        · have hpos : 1 ≤ dc.degH dc.ctx.s := card_pos.mpr ⟨c, mem_filter.mpr ⟨hcH, hAcP ▸ dc.ctx.hsP⟩⟩; omega
      · have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := dc.hs_c5 (card_pos.mp (by dsimp only [K] at hK0; omega))
        have hFs3 := (dc.F_ge dc.ctx.hsP).2.2 ⟨rfl, hs5⟩
        have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
        have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
        dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; have := dc.K_le3; omega
    have hex1 : ∃ c' ∈ dc.F dc.ctx.s, (dc.ctx.A c').card ≤ 1 := by
      by_contra hall2; push Not at hall2
      have hge : 2 * (dc.F dc.ctx.s).card ≤ ∑ c' ∈ dc.F dc.ctx.s, (dc.ctx.A c').card := by
        calc 2 * (dc.F dc.ctx.s).card = ∑ _c' ∈ dc.F dc.ctx.s, 2 := by rw [sum_const, smul_eq_mul]; ring
          _ ≤ _ := sum_le_sum fun c' hc' => hall2 c' hc'
      omega
    obtain ⟨c', hc'F, hc'1⟩ := hex1
    have hav := (dc.sw_cor dc.ctx.hsP hcH hc'F (hAcP ▸ dc.ctx.hsP)).1 (by omega)
    have hdeq := dc.degH_eq dc.ctx.hsP; dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq
    have hno12 := dc.Pprof.2.2.1 dc.ctx.s dc.ctx.hsP
    rcases dc.ctx.P_bounds.2.2.1 dc.ctx.s dc.ctx.hsP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
    · exact absurd h12 hno12
    · rw [if_neg (dc.not_S5_of_d2_ne9 dc.ctx.hsP (by omega))] at hdeq; omega
    · by_cases hs5 : dc.ctx.s ∈ dc.ctx.S 5
      · rw [if_pos hs5] at hdeq
        by_contra hlt5; push Not at hlt5
        have hFs3 := (dc.F_ge dc.ctx.hsP).2.2 ⟨rfl, hs5⟩
        have hno0 : ∀ c0 ∈ dc.F dc.ctx.s, 1 ≤ (dc.ctx.A c0).card := fun c0 hc0 => by
          by_contra h0; push Not at h0
          have hsw0 := dc.swapH dc.ctx.hsP hcH hc0 (hAcP ▸ dc.ctx.hsP)
          by_cases ha0 : dc.ctx.avail dc.ctx.s c0 = 0
          · have := hsw0.1 ha0; omega
          · have h1 := hsw0.2 (Nat.pos_of_ne_zero ha0)
            have hp := dc.pair_lb dc.ctx.hsP hcH (mem_filter.mp hc0).1
              (fun h => (mem_filter.mp hc0).2.2 (h ▸ hAcP ▸ dc.ctx.hsP))
              (dc.ctx.not_mem_S_of_mem_A (hAcP ▸ dc.ctx.hsP)) (mem_filter.mp hc0).2.1
            omega
        have hno_two1 : ∀ c1 ∈ dc.F dc.ctx.s, ∀ c2 ∈ dc.F dc.ctx.s, c1 ≠ c2 →
            (dc.ctx.A c1).card ≤ 1 → (dc.ctx.A c2).card ≤ 1 → False := fun c1 hc1 c2 hc2 hne h1 h2 => by
          have hsw1 := dc.swapH dc.ctx.hsP hcH hc1 (hAcP ▸ dc.ctx.hsP)
          have hsw2 := dc.swapH dc.ctx.hsP hcH hc2 (hAcP ▸ dc.ctx.hsP)
          by_cases ha1 : dc.ctx.avail dc.ctx.s c1 = 0
          · have := hsw1.1 ha1; omega
          · by_cases ha2 : dc.ctx.avail dc.ctx.s c2 = 0
            · have := hsw2.1 ha2; omega
            · have hs1 := hsw1.2 (Nat.pos_of_ne_zero ha1); have hs2 := hsw2.2 (Nat.pos_of_ne_zero ha2)
              have hp := dc.pair_lb dc.ctx.hsP (mem_filter.mp hc1).1 (mem_filter.mp hc2).1 hne
                (mem_filter.mp hc1).2.1 (mem_filter.mp hc2).2.1
              omega
        have hFs_sum_ge5 : 5 ≤ ∑ x ∈ dc.F dc.ctx.s, (dc.ctx.A x).card := by
          have hadd := add_sum_erase (dc.F dc.ctx.s) (fun x => (dc.ctx.A x).card) hc'F
          have hoth : 4 ≤ ∑ x ∈ (dc.F dc.ctx.s).erase c', (dc.ctx.A x).card := by
            calc 4 = ∑ _x ∈ (dc.F dc.ctx.s).erase c', 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc'F, hFs3]
              _ ≤ _ := sum_le_sum fun x hx => by
                by_contra hlt2; push Not at hlt2
                exact hno_two1 c' hc'F x (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm hc'1 (by omega)
          have := hno0 c' hc'F; omega
        have hK3 : dc.K = 3 := by have := dc.K_le3; omega
        have hc'eq1 : (dc.ctx.A c').card = 1 := le_antisymm hc'1 (hno0 c' hc'F)
        have hFs_sub : dc.F dc.ctx.s ⊆ dc.H.erase c := fun x hx =>
          mem_erase.mpr ⟨fun h => (mem_filter.mp hx).2.2 (h ▸ hAcP ▸ dc.ctx.hsP), (mem_filter.mp hx).1⟩
        have hrest1 : ((dc.H.erase c) \ dc.F dc.ctx.s).card = 1 := by
          rw [card_sdiff_of_subset hFs_sub, card_erase_of_mem hcH, dc.H_card, hFs3]
        obtain ⟨c4, hc4eq⟩ := card_eq_one.mp hrest1
        have hc4m : c4 ∈ (dc.H.erase c) \ dc.F dc.ctx.s := by rw [hc4eq]; exact mem_singleton_self c4
        have hc4H := mem_of_mem_erase (mem_sdiff.mp hc4m).1
        have hsA4 : dc.ctx.s ∈ dc.ctx.A c4 := by
          by_contra hns; exact (mem_sdiff.mp hc4m).2 (mem_filter.mpr ⟨hc4H,
            (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, hns⟩)
        have hpart := sum_sdiff hFs_sub (f := fun x => (dc.ctx.A x).card)
        rw [hc4eq, sum_singleton] at hpart
        have hc4_1 : (dc.ctx.A c4).card = 1 := by have := card_pos.mpr ⟨dc.ctx.s, hsA4⟩; omega
        have hS5er2 : ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s).card = 2 := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)]; change dc.K - 1 = 2; omega
        have hex_v : ∃ v ∈ (dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s, v ∉ dc.ctx.A c' := by
          by_contra hall; push Not at hall; have := card_le_card hall; omega
        obtain ⟨v, hvm, hv_notA'⟩ := hex_v
        have hvs := (mem_erase.mp hvm).1
        have hvP := (mem_inter.mp (mem_of_mem_erase hvm)).1; have hv5 := (mem_inter.mp (mem_of_mem_erase hvm)).2
        have hv_notA4 : v ∉ dc.ctx.A c4 := fun h => by
          have hle := card_le_card (insert_subset hsA4 (singleton_subset_iff.mpr h))
          rw [card_pair hvs.symm] at hle; omega
        have hc'Fv : c' ∈ dc.F v := mem_filter.mpr ⟨(mem_filter.mp hc'F).1,
          (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.2 c' (mem_erase.mp (mem_filter.mp hc'F).1).1, hv_notA'⟩
        have hc4Fv : c4 ∈ dc.F v := mem_filter.mpr ⟨hc4H,
          (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, hv_notA4⟩
        have hne_c4 : c' ≠ c4 := fun h => (mem_sdiff.mp hc4m).2 (h ▸ hc'F)
        have hsw1 := dc.swapH hvP hcH hc'Fv (hAcP ▸ hvP)
        have hsw2 := dc.swapH hvP hcH hc4Fv (hAcP ▸ hvP)
        have heq_av := dc.S5p.2 v (mem_inter.mpr ⟨hvP, hv5⟩) dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) c (mem_erase.mp hcH).1
        have hv9 := (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.1
        by_cases ha1 : dc.ctx.avail v c' = 0
        · have := hsw1.1 ha1; omega
        · by_cases ha2 : dc.ctx.avail v c4 = 0
          · have := hsw2.1 ha2; omega
          · have hs1 := hsw1.2 (Nat.pos_of_ne_zero ha1); have hs2 := hsw2.2 (Nat.pos_of_ne_zero ha2)
            have hp := dc.pair_lb hvP (mem_filter.mp hc'F).1 hc4H hne_c4 (mem_filter.mp hc'Fv).2.1 (mem_filter.mp hc4Fv).2.1
            omega
      · rw [if_neg hs5] at hdeq; omega
    · rw [if_neg (dc.not_S5_of_d2_ne9 dc.ctx.hsP (by omega))] at hdeq; omega
  obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
  set B := (dc.ctx.A c).filter fun v => dc.ctx.avail v c + 1 ≤ dc.ctx.degR dc.R v + b
  have hBsub : B ⊆ dc.ctx.P := (filter_subset _ _).trans (dc.ctx.hAsub c)
  have hs_notB : dc.ctx.s ∉ B := fun hsB => by
    have hle := (mem_filter.mp hsB).2
    have hB4 : B.card ≤ 4 := (card_le_card hBsub).trans (le_of_eq dc.hP4)
    have := dc.degR_le_degH dc.ctx.s; omega
  have hB_le3 : B.card ≤ 3 := by
    have hsub : B ⊆ dc.ctx.P.erase dc.ctx.s := fun v hv => mem_erase.mpr ⟨fun h => hs_notB (h ▸ hv), hBsub hv⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem dc.ctx.hsP, dc.hP4])
  have hb_le2 : b ≤ 2 := by omega
  have hb_ne0 : b ≠ 0 := by
    intro hb0; subst hb0
    obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < B.card)
    have hle := (mem_filter.mp hvB).2
    have := (dc.nonlow (hBsub hvB) (hall_ge v (hBsub hvB))).1
    have := dc.degR_le_degH v; omega
  by_cases hb1 : b = 1
  · subst hb1
    have hBH3 : B ⊆ dc.H3 := fun v hvB => by
      have hvP := hBsub hvB; have hle := (mem_filter.mp hvB).2
      by_contra hnot
      have := (dc.nonlow hvP (hall_ge v hvP)).2 hnot; have := dc.degR_le_degH v; omega
    have hH3_eq2 : dc.H3.card = 2 := le_antisymm dc.H3_le2 (by have := card_le_card hBH3; omega)
    have hB_eq_H3 : B = dc.H3 := eq_of_subset_of_card_le hBH3 (by omega)
    have hex_vS5 : ∃ v ∈ dc.H3, v ∈ dc.ctx.S 5 := by
      by_contra hall; push Not at hall
      have hsub : dc.H3 ⊆ dc.ctx.P.filter fun v => dc.ctx.d2 v = 10 := fun v hv => by
        have hvP := (mem_filter.mp hv).1
        rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp hv).2).2 with hv5 | h10
        · exact absurd hv5 (hall v hv)
        · exact mem_filter.mpr ⟨hvP, h10⟩
      have := (card_le_card hsub).trans dc.Pprof.2.2.2; omega
    obtain ⟨v, hvH3, hvS5⟩ := hex_vS5
    have hvP := (mem_filter.mp hvH3).1
    have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := dc.hs_c5 ⟨v, mem_inter.mpr ⟨hvP, hvS5⟩⟩
    have heq_av := dc.S5p.2 v (mem_inter.mpr ⟨hvP, hvS5⟩) dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) c (mem_erase.mp hcH).1
    have hle := (mem_filter.mp (hB_eq_H3 ▸ hvH3)).2
    have hdeg_s : dc.degH dc.ctx.s = 2 := by
      have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
      have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
      dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; omega
    have := dc.degR_le_degH v; have := (mem_filter.mp hvH3).2; omega
  · have hb2 : b = 2 := by omega
    subst hb2
    have hex_u : ∃ u ∈ B, u ∉ dc.H3 := by
      by_contra hall; push Not at hall; have := (card_le_card hall).trans dc.H3_le2; omega
    obtain ⟨u, huB, hu_notH3⟩ := hex_u
    have huP := hBsub huB; have hu_le := (mem_filter.mp huB).2
    have hFu2 := (dc.F_ge huP).2.1 hu_notH3
    have hFu_ge3 : ∀ c' ∈ dc.F u, 3 ≤ (dc.ctx.A c').card := fun c' hc'F => by
      by_contra hlt; push Not at hlt
      have hav := (dc.sw_cor huP hcH hc'F (hAcP ▸ huP)).2.1 (by omega)
      have hne3 : dc.degH u ≠ 3 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, h⟩)
      have hno12 := dc.Pprof.2.2.1 u huP; have hdeq := dc.degH_eq huP
      have hus : u ≠ dc.ctx.s := fun h => hs_notB (h ▸ huB)
      have hle3 := (dc.degH_le3 huP).1; have hdr := dc.degR_le_degH u
      rcases dc.ctx.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
      · exact absurd h12 hno12
      · omega
      · omega
      · rw [if_neg (dc.not_S5_of_d2_ne9 huP (by omega))] at hdeq
        dsimp only [Ctx6.need] at hdeq; rw [if_neg hus] at hdeq; omega
    have hFu_sub : dc.F u ⊆ dc.H.erase c := fun c' hc'F =>
      mem_erase.mpr ⟨fun h => (mem_filter.mp hc'F).2.2 (h ▸ hAcP ▸ huP), (mem_filter.mp hc'F).1⟩
    have hFu_sum : 3 * (dc.F u).card ≤ ∑ c' ∈ dc.F u, (dc.ctx.A c').card := by
      calc 3 * (dc.F u).card = ∑ _c' ∈ dc.F u, 3 := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ _ := sum_le_sum hFu_ge3
    have hFu_le : ∑ c' ∈ dc.F u, (dc.ctx.A c').card ≤ 3 + dc.K := (sum_le_sum_of_subset hFu_sub).trans hsum_er
    have hK3 : dc.K = 3 := by have := dc.K_le3; omega
    have hrest0 : ∑ c' ∈ (dc.H.erase c) \ dc.F u, (dc.ctx.A c').card = 0 := by
      have hp := sum_sdiff hFu_sub (f := fun c' => (dc.ctx.A c').card); omega
    have hu_deg1 : dc.degH u = 1 := by
      have heq : dc.H.filter (fun c' => u ∈ dc.ctx.A c') = {c} := by
        ext c'; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hc'H, huA'⟩; by_contra hne
          have hc'm : c' ∈ (dc.H.erase c) \ dc.F u :=
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hc'H⟩, fun h => (mem_filter.mp h).2.2 huA'⟩
          have hpos : 1 ≤ (dc.ctx.A c').card := card_pos.mpr ⟨u, huA'⟩
          have := single_le_sum (f := fun x => (dc.ctx.A x).card) (fun _ _ => Nat.zero_le _) hc'm
          omega
        · rintro rfl; exact ⟨hcH, hAcP ▸ huP⟩
      dsimp only [degH]; rw [heq, card_singleton]
    have hu5 : u ∉ dc.ctx.S 5 := fun h => by
      have hus : u ≠ dc.ctx.s := fun h' => hs_notB (h' ▸ huB)
      have := (dc.degH_le3 huP).2.mpr ⟨hus, Or.inl h⟩; omega
    have hu8 : dc.ctx.d2 u = 8 := by
      have hdeq := dc.degH_eq huP; rw [if_neg hu5] at hdeq
      have hus : u ≠ dc.ctx.s := fun h => hs_notB (h ▸ huB)
      dsimp only [Ctx6.need] at hdeq; rw [if_neg hus] at hdeq
      have hno12 := dc.Pprof.2.2.1 u huP
      rcases dc.ctx.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩ <;> omega
    have hsum35 : ∑ v ∈ dc.ctx.P, dc.ctx.d2 v = 35 := by
      have hPeq : insert u (dc.ctx.P ∩ dc.ctx.S 5) = dc.ctx.P := eq_of_subset_of_card_le
        (insert_subset huP inter_subset_left) (by rw [card_insert_of_notMem (fun h => hu5 (mem_inter.mp h).2), dc.hP4]; change 4 ≤ dc.K + 1; omega)
      rw [← hPeq, sum_insert (fun h => hu5 (mem_inter.mp h).2), hu8]
      have h9 : ∑ v ∈ dc.ctx.P ∩ dc.ctx.S 5, dc.ctx.d2 v = ∑ _v ∈ dc.ctx.P ∩ dc.ctx.S 5, 9 :=
        sum_congr rfl fun v hv => (dc.S5p.1 v hv).2.2.1
      rw [h9, sum_const, smul_eq_mul]; change 8 + dc.K * 9 = 35; omega
    have hex := dc.sum_H_exact; rw [hsum35] at hex
    have her := add_sum_erase dc.H (fun c' => (dc.ctx.A c').card) hcH
    have hle := sum_le_sum_of_subset hFu_sub (f := fun c' => (dc.ctx.A c').card)
    omega

/-- Step 2: Every `c ∈ R` with `|A c| = 3` has `b = 2` (`∀ v ∈ A c, avail v c ≤ degR R v + 1`),
    `∀ v ∈ A c \ H3, ∀ c' ∈ F v, 2 ≤ |A c'|`, and `∀ v ∈ A c, |{c' ∈ F v : |A c'| ≤ 1}| ≤ 1`. -/
private lemma Ac3_props {c : Fin 6} (hcR : c ∈ dc.R) (hAc3 : (dc.ctx.A c).card = 3) :
    (∀ v ∈ dc.ctx.A c, dc.ctx.avail v c ≤ dc.ctx.degR dc.R v + 1) ∧
    (∀ v ∈ dc.ctx.A c, v ∉ dc.H3 → ∀ c' ∈ dc.F v, 2 ≤ (dc.ctx.A c').card) ∧
    (∀ v ∈ dc.ctx.A c, ((dc.F v).filter fun c' => (dc.ctx.A c').card ≤ 1).card ≤ 1) := by
  have hcH := dc.R_sub_H hcR
  have hge_degH : ∀ v ∈ dc.ctx.A c, dc.degH v ≤ dc.ctx.avail v c := fun v hvA => by
    have hvP := dc.ctx.hAsub c hvA
    obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hvP).1; omega : 0 < (dc.F v).card)
    have hge5 := (dc.sw_cor hvP hcH hc'F hvA).2.2.2.1 (by have := dc.Ac_le3_of_mem_F hvP hc'F; omega)
    have hno12 := dc.Pprof.2.2.1 v hvP; have hdeq := dc.degH_eq hvP; have h3 := (dc.degH_le3 hvP).1
    rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
    · exact absurd h12 hno12
    · omega
    · by_contra hlt; push Not at hlt
      have hd3 : dc.degH v = 3 := by omega
      have hav2 : dc.ctx.avail v c = 2 := by omega
      have hv5 : v ∈ dc.ctx.S 5 := by rcases ((dc.degH_le3 hvP).2.mp hd3).2 with h5 | h10; exact h5; omega
      have hFv2 : (dc.F v).card = 2 := by
        have hFc := dc.F_card hvP; have hinS := dc.inSH_eq hvP; rw [if_pos hv5] at hinS; omega
      have hall3 : ∀ c'' ∈ dc.F v, (dc.ctx.A c'').card = 3 := fun c'' hc''F => by
        have hlt3 := dc.Ac_le3_of_mem_F hvP hc''F
        by_contra hne3; have := (dc.sw_cor hvP hcH hc''F hvA).2.2.1 (by omega); omega
      have hother_card : (((dc.H.erase c) \ dc.F v).filter fun c'' => v ∈ dc.ctx.A c'').card = 2 := by
        have heq : ((dc.H.erase c) \ dc.F v).filter (fun c'' => v ∈ dc.ctx.A c'') =
            (dc.H.filter fun c'' => v ∈ dc.ctx.A c'').erase c := by
          ext c''; simp only [mem_filter, mem_sdiff, mem_erase, F]
          exact ⟨fun ⟨⟨⟨hne, hH⟩, _⟩, hA⟩ => ⟨hne, hH, hA⟩, fun ⟨hne, hH, hA⟩ => ⟨⟨⟨hne, hH⟩, fun h => h.2.2 hA⟩, hA⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hcH, hvA⟩)]; dsimp only [degH] at hd3; omega
      have hother_sum : 2 ≤ ∑ c'' ∈ (dc.H.erase c) \ dc.F v, (dc.ctx.A c'').card := by
        calc 2 = ∑ _c'' ∈ ((dc.H.erase c) \ dc.F v).filter (fun c'' => v ∈ dc.ctx.A c''), 1 := by
              rw [sum_const, smul_eq_mul, mul_one, hother_card]
          _ ≤ ∑ c'' ∈ ((dc.H.erase c) \ dc.F v).filter (fun c'' => v ∈ dc.ctx.A c''), (dc.ctx.A c'').card :=
              sum_le_sum fun c'' hc'' => card_pos.mpr ⟨v, (mem_filter.mp hc'').2⟩
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      have hFv_sub : dc.F v ⊆ dc.H.erase c := fun c'' hc'' =>
        mem_erase.mpr ⟨fun h => (mem_filter.mp hc'').2.2 (h ▸ hvA), (mem_filter.mp hc'').1⟩
      have hFv_sum : ∑ c'' ∈ dc.F v, (dc.ctx.A c'').card = 6 := by
        rw [sum_congr rfl hall3, sum_const, smul_eq_mul, hFv2]
      have hp := sum_sdiff hFv_sub (f := fun c'' => (dc.ctx.A c'').card)
      have her := add_sum_erase dc.H (fun c'' => (dc.ctx.A c'').card) hcH
      have := dc.sum_H_le; have := dc.K_le3; omega
    · rw [if_neg (dc.not_S5_of_d2_ne9 hvP (by omega))] at hdeq
      dsimp only [Ctx6.need] at hdeq; split_ifs at hdeq <;> omega
  obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
  set B := (dc.ctx.A c).filter fun v => dc.ctx.avail v c + 1 ≤ dc.ctx.degR dc.R v + b
  have hb_le2 : b ≤ 2 := by have := (card_le_card (show B ⊆ dc.ctx.A c from filter_subset _ _)).trans (le_of_eq hAc3); omega
  have hb_ne0 : b ≠ 0 := by
    intro hb0; subst hb0
    obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < B.card)
    have := hge_degH v (mem_filter.mp hvB).1; have := (mem_filter.mp hvB).2; have := dc.degR_le_degH v; omega
  have hb_ne1 : b ≠ 1 := by
    intro hb1; subst hb1
    have hno_u : ∀ u ∈ B, u ∈ dc.H3 := by
      intro u huB
      by_contra hu_notH3
      have huA := (mem_filter.mp huB).1; have huP := dc.ctx.hAsub c huA; have hle := (mem_filter.mp huB).2
      have hdr := dc.degR_le_degH u; have hge := hge_degH u huA
      have hne3 : dc.degH u ≠ 3 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, h⟩)
      obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge huP).1; omega : 0 < (dc.F u).card)
      have hge5 := (dc.sw_cor huP hcH hc'F huA).2.2.2.1 (by have := dc.Ac_le3_of_mem_F huP hc'F; omega)
      have hdeq := dc.degH_eq huP; have hno12 := dc.Pprof.2.2.1 u huP
      -- Must have `d2 u = 9, u ∉ S 5, degH u = 2, avail u c = 2`!
      have hu_props : dc.ctx.d2 u = 9 ∧ u ∉ dc.ctx.S 5 ∧ dc.degH u = 2 ∧ dc.ctx.avail u c = 2 := by
        rcases dc.ctx.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact absurd h12 hno12
        · have := (dc.degH_le3 huP).1; omega
        · by_cases hu5 : u ∈ dc.ctx.S 5
          · have hus : u = dc.ctx.s := by by_contra hne; exact hne3 ((dc.degH_le3 huP).2.mpr ⟨hne, Or.inl hu5⟩)
            have hFs3 := (dc.F_ge huP).2.2 ⟨hus, hu5⟩
            have hex2 : ∃ c'' ∈ dc.F u, (dc.ctx.A c'').card ≤ 2 := by
              by_contra hall3; push Not at hall3
              have hge9 : 9 ≤ ∑ c'' ∈ dc.F u, (dc.ctx.A c'').card := by
                calc 9 = ∑ _c'' ∈ dc.F u, 3 := by rw [sum_const, smul_eq_mul, hFs3]
                  _ ≤ _ := sum_le_sum hall3
              have hsub : dc.F u ⊆ dc.H.erase c := fun c'' hc'' =>
                mem_erase.mpr ⟨fun h => (mem_filter.mp hc'').2.2 (h ▸ huA), (mem_filter.mp hc'').1⟩
              have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hcH
              have := sum_le_sum_of_subset hsub (f := fun x => (dc.ctx.A x).card)
              have := dc.sum_H_le; have := dc.K_le3; omega
            obtain ⟨c'', hc''F, hc''2⟩ := hex2
            have := (dc.sw_cor huP hcH hc''F huA).2.2.1 (by omega)
            rw [if_pos hu5] at hdeq; dsimp only [Ctx6.need] at hdeq; rw [if_pos hus] at hdeq; omega
          · have := (dc.degH_le3 huP).1; exact ⟨h9, hu5, by omega, by omega⟩
        · rw [if_neg (dc.not_S5_of_d2_ne9 huP (by omega))] at hdeq
          dsimp only [Ctx6.need] at hdeq; split_ifs at hdeq <;> omega
      obtain ⟨hu9, hu5, hudeg2, huav2⟩ := hu_props
      have hFu2 : (dc.F u).card = 2 := by
        have hFc := dc.F_card huP; have hinS := dc.inSH_eq huP; rw [if_neg hu5] at hinS
        rcases dc.ctx.P_bounds.2.2.1 u huP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h8⟩
        · exact absurd h12 hno12
        · omega
        · omega
        · omega
      have hall3 : ∀ c'' ∈ dc.F u, (dc.ctx.A c'').card = 3 := fun c'' hc''F => by
        have hlt3 := dc.Ac_le3_of_mem_F huP hc''F
        by_contra hne3; have := (dc.sw_cor huP hcH hc''F huA).2.2.1 (by omega); omega
      have hFu_sub : dc.F u ⊆ dc.H.erase c := fun c'' hc'' =>
        mem_erase.mpr ⟨fun h => (mem_filter.mp hc'').2.2 (h ▸ huA), (mem_filter.mp hc'').1⟩
      have hFu_sum : ∑ c'' ∈ dc.F u, (dc.ctx.A c'').card = 6 := by
        rw [sum_congr rfl hall3, sum_const, smul_eq_mul, hFu2]
      have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hcH
      have hp := sum_sdiff hFu_sub (f := fun x => (dc.ctx.A x).card)
      have hrest_ge1 : 1 ≤ ∑ c'' ∈ (dc.H.erase c) \ dc.F u, (dc.ctx.A c'').card := by
        have hcard1 : ((dc.H.filter fun c'' => u ∈ dc.ctx.A c'').erase c).card = 1 := by
          rw [card_erase_of_mem (mem_filter.mpr ⟨hcH, huA⟩)]; dsimp only [degH] at hudeg2; omega
        obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < ((dc.H.filter fun c'' => u ∈ dc.ctx.A c'').erase c).card)
        have hne := (mem_erase.mp hc1).1; have hm := mem_filter.mp (mem_erase.mp hc1).2
        have hc1m : c1 ∈ (dc.H.erase c) \ dc.F u :=
          mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hm.1⟩, fun h => (mem_filter.mp h).2.2 hm.2⟩
        exact Nat.le_trans (Nat.succ_le_of_lt (card_pos.mpr ⟨u, hm.2⟩))
          (single_le_sum (f := fun x => (dc.ctx.A x).card) (fun _ _ => Nat.zero_le _) hc1m)
      have hrest_card2 : ((dc.H.erase c) \ dc.F u).card = 2 := by
        rw [card_sdiff_of_subset hFu_sub, card_erase_of_mem hcH, dc.H_card, hFu2]
      have hK3 : dc.K = 3 := by have := dc.sum_H_le; have := dc.K_le3; omega
      have hrest_eq1 : ∑ c'' ∈ (dc.H.erase c) \ dc.F u, (dc.ctx.A c'').card = 1 := by
        have := dc.sum_H_le; omega
      have hex0 : ∃ c0 ∈ (dc.H.erase c) \ dc.F u, (dc.ctx.A c0).card = 0 := by
        by_contra hall1; push Not at hall1
        have hge2 : 2 ≤ ∑ c'' ∈ (dc.H.erase c) \ dc.F u, (dc.ctx.A c'').card := by
          calc 2 = ∑ _c'' ∈ (dc.H.erase c) \ dc.F u, 1 := by rw [sum_const, smul_eq_mul, mul_one, hrest_card2]
            _ ≤ _ := sum_le_sum fun c'' hc'' => Nat.pos_of_ne_zero (hall1 c'' hc'')
        omega
      obtain ⟨c0, hc0m, hc0_0⟩ := hex0
      obtain ⟨w, hwB, hwu⟩ := exists_mem_ne (by omega : 1 < B.card) u
      have hwA := (mem_filter.mp hwB).1; have hwP : w ∈ dc.ctx.P := dc.ctx.hAsub c hwA
      have hw5 : w ∈ dc.ctx.S 5 := by
        have hPeq : insert u (dc.ctx.P ∩ dc.ctx.S 5) = dc.ctx.P := eq_of_subset_of_card_le
          (insert_subset huP inter_subset_left)
          (by rw [card_insert_of_notMem (fun h => hu5 (mem_inter.mp h).2), dc.hP4]; change 4 ≤ dc.K + 1; omega)
        rw [← hPeq] at hwP; rcases mem_insert.mp hwP with rfl | h; exact absurd rfl hwu; exact (mem_inter.mp h).2
      have hc0H := mem_of_mem_erase (mem_sdiff.mp hc0m).1
      have hc0F : c0 ∈ dc.F w := mem_filter.mpr ⟨hc0H,
        (dc.S5p.1 w (mem_inter.mpr ⟨hwP, hw5⟩)).2.2.2 c0 (mem_erase.mp hc0H).1,
        fun h => by have := card_pos.mpr ⟨w, h⟩; omega⟩
      have hav5 := (dc.sw_cor hwP hcH hc0F hwA).1 (by omega)
      have hw9 := (dc.S5p.1 w (mem_inter.mpr ⟨hwP, hw5⟩)).2.2.1
      have hwle := (mem_filter.mp hwB).2; have := dc.degR_le_degH w; have := (dc.degH_le3 hwP).1
      omega
    have hH3_eq2 : dc.H3.card = 2 := le_antisymm dc.H3_le2 (by have := card_le_card hno_u; omega)
    have hB_eq_H3 : B = dc.H3 := eq_of_subset_of_card_le hno_u (by omega)
    have hH3_sub : dc.H3 ⊆ dc.ctx.A c := hB_eq_H3 ▸ filter_subset _ _
    have hH3_av3 : ∀ v ∈ dc.H3, dc.ctx.avail v c = 3 := fun v hvH3 => by
      have hle := (mem_filter.mp (hB_eq_H3 ▸ hvH3)).2; have hge := hge_degH v (hH3_sub hvH3)
      have h3 := (mem_filter.mp hvH3).2; have := dc.degR_le_degH v; omega
    have hH3_Fge2 : ∀ v ∈ dc.H3, ∀ c' ∈ dc.F v, 2 ≤ (dc.ctx.A c').card := fun v hvH3 c' hc'F => by
      by_contra hlt; push Not at hlt
      have hvP := (mem_filter.mp hvH3).1
      have hav := (dc.sw_cor hvP hcH hc'F (hH3_sub hvH3)).2.1 (by omega)
      have hav3 := hH3_av3 v hvH3
      rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp hvH3).2).2 with hv5 | h10
      · have hv9 := (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.1; omega
      · omega
    have hex_vS5 : ∃ v ∈ dc.H3, v ∈ dc.ctx.S 5 := by
      by_contra hall; push Not at hall
      have hsub : dc.H3 ⊆ dc.ctx.P.filter fun v => dc.ctx.d2 v = 10 := fun v hv => by
        have hvP := (mem_filter.mp hv).1
        rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp hv).2).2 with hv5 | h10
        · exact absurd hv5 (hall v hv)
        · exact mem_filter.mpr ⟨hvP, h10⟩
      have := (card_le_card hsub).trans dc.Pprof.2.2.2; omega
    obtain ⟨v, hvH3, hvS5⟩ := hex_vS5
    have hvP := (mem_filter.mp hvH3).1
    have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := dc.hs_c5 ⟨v, mem_inter.mpr ⟨hvP, hvS5⟩⟩
    have hK_ge2 : 2 ≤ dc.K := by
      have hne : v ≠ dc.ctx.s := ((dc.degH_le3 hvP).2.mp (mem_filter.mp hvH3).2).1
      have hle := card_le_card (insert_subset (mem_inter.mpr ⟨hvP, hvS5⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)))
      rw [card_pair hne] at hle; exact hle
    have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hcH
    by_cases hsA : dc.ctx.s ∈ dc.ctx.A c
    · have hsav3 : dc.ctx.avail dc.ctx.s c = 3 := by
        rw [dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) v (mem_inter.mpr ⟨hvP, hvS5⟩) c (mem_erase.mp hcH).1]
        exact hH3_av3 v hvH3
      have hFs3 := (dc.F_ge dc.ctx.hsP).2.2 ⟨rfl, hs5⟩
      have hFs_ge2 : ∀ c' ∈ dc.F dc.ctx.s, 2 ≤ (dc.ctx.A c').card := fun c' hc'F => by
        by_contra hlt; push Not at hlt
        have hav := (dc.sw_cor dc.ctx.hsP hcH hc'F hsA).2.1 (by omega)
        have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1; omega
      have hFs_sum : 6 ≤ ∑ c' ∈ dc.F dc.ctx.s, (dc.ctx.A c').card := by
        calc 6 = ∑ _c' ∈ dc.F dc.ctx.s, 2 := by rw [sum_const, smul_eq_mul, hFs3]
          _ ≤ _ := sum_le_sum hFs_ge2
      have hFs_sub : dc.F dc.ctx.s ⊆ dc.H.erase c := fun c' hc' =>
        mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hsA), (mem_filter.mp hc').1⟩
      have hother_card : ((dc.H.erase c) \ dc.F dc.ctx.s).card = 1 := by
        rw [card_sdiff_of_subset hFs_sub, card_erase_of_mem hcH, dc.H_card, hFs3]
      obtain ⟨c1, hc1eq⟩ := card_eq_one.mp hother_card
      have hc1m : c1 ∈ (dc.H.erase c) \ dc.F dc.ctx.s := by rw [hc1eq]; exact mem_singleton_self c1
      have hc1H := mem_of_mem_erase (mem_sdiff.mp hc1m).1
      have hsA1 : dc.ctx.s ∈ dc.ctx.A c1 := by
        by_contra hns; exact (mem_sdiff.mp hc1m).2 (mem_filter.mpr ⟨hc1H,
          (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c1 (mem_erase.mp hc1H).1, hns⟩)
      have hpart := sum_sdiff hFs_sub (f := fun x => (dc.ctx.A x).card)
      rw [hc1eq, sum_singleton] at hpart
      have hAc1_eq1 : (dc.ctx.A c1).card = 1 := by
        have := card_pos.mpr ⟨dc.ctx.s, hsA1⟩; have := dc.sum_H_le; have := dc.K_le3; omega
      have hv_notA1 : v ∉ dc.ctx.A c1 := fun hvA1 => by
        have hne : v ≠ dc.ctx.s := ((dc.degH_le3 hvP).2.mp (mem_filter.mp hvH3).2).1
        have hle := card_le_card (insert_subset hsA1 (singleton_subset_iff.mpr hvA1))
        rw [card_pair hne.symm] at hle; omega
      have hc1Fv : c1 ∈ dc.F v := mem_filter.mpr ⟨hc1H,
        (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hvS5⟩)).2.2.2 c1 (mem_erase.mp hc1H).1, hv_notA1⟩
      have := hH3_Fge2 v hvH3 c1 hc1Fv; omega
    · obtain ⟨w, hwH3, hwv⟩ := exists_mem_ne (by omega : 1 < dc.H3.card) v
      have hwP := (mem_filter.mp hwH3).1
      have hex1 : ∃ c1 ∈ dc.H.erase c, (dc.ctx.A c1).card ≤ 1 := by
        by_contra hall2; push Not at hall2
        have hge8 : 8 ≤ ∑ c' ∈ dc.H.erase c, (dc.ctx.A c').card := by
          calc 8 = ∑ _c' ∈ dc.H.erase c, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcH, dc.H_card]
            _ ≤ _ := sum_le_sum hall2
        have := dc.sum_H_le; have := dc.K_le3; omega
      by_cases hK3 : dc.K = 3
      · obtain ⟨c1, hc1er, hc1_le1⟩ := hex1
        have hc1H := mem_of_mem_erase hc1er
        have hw5 : w ∈ dc.ctx.S 5 := by
          rcases ((dc.degH_le3 hwP).2.mp (mem_filter.mp hwH3).2).2 with h5 | h10
          · exact h5
          · have hw5' := dc.not_S5_of_d2_ne9 hwP (by omega)
            have hsum_ge : ∑ x ∈ insert w (dc.ctx.P ∩ dc.ctx.S 5), dc.ctx.d2 x = 37 := by
              rw [sum_insert (fun h => hw5' (mem_inter.mp h).2), h10]
              have h9 : ∑ x ∈ dc.ctx.P ∩ dc.ctx.S 5, dc.ctx.d2 x = ∑ _x ∈ dc.ctx.P ∩ dc.ctx.S 5, 9 :=
                sum_congr rfl fun x hx => (dc.S5p.1 x hx).2.2.1
              rw [h9, sum_const, smul_eq_mul]; change 10 + dc.K * 9 = 37; omega
            have hsub' : insert w (dc.ctx.P ∩ dc.ctx.S 5) ⊆ dc.ctx.P := insert_subset hwP inter_subset_left
            have := sum_le_sum_of_subset hsub' (f := dc.ctx.d2)
            have := dc.Pprof.1; omega
        by_cases hvA1 : v ∈ dc.ctx.A c1
        · have hwA1 : w ∉ dc.ctx.A c1 := fun hw1 => by
            have hle := card_le_card (insert_subset hvA1 (singleton_subset_iff.mpr hw1))
            rw [card_pair hwv.symm] at hle; omega
          have hc1Fw : c1 ∈ dc.F w := mem_filter.mpr ⟨hc1H,
            (dc.S5p.1 w (mem_inter.mpr ⟨hwP, hw5⟩)).2.2.2 c1 (mem_erase.mp hc1H).1, hwA1⟩
          have := hH3_Fge2 w hwH3 c1 hc1Fw; omega
        · have hc1Fv : c1 ∈ dc.F v := mem_filter.mpr ⟨hc1H,
            (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hvS5⟩)).2.2.2 c1 (mem_erase.mp hc1H).1, hvA1⟩
          have := hH3_Fge2 v hvH3 c1 hc1Fv; omega
      · have hK2 : dc.K = 2 := by have := dc.K_le3; omega
        have hw5 : w ∉ dc.ctx.S 5 := fun hw5' => by
          have hne_s := ((dc.degH_le3 hwP).2.mp (mem_filter.mp hwH3).2).1
          have hne_vs := ((dc.degH_le3 hvP).2.mp (mem_filter.mp hvH3).2).1
          have hle := card_le_card (insert_subset (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)
            (insert_subset (mem_inter.mpr ⟨hvP, hvS5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwP, hw5'⟩))))
          rw [card_insert_of_notMem (by simp [hne_vs.symm, hne_s.symm]), card_pair hwv.symm] at hle
          change 3 ≤ dc.K at hle; omega
        have hw10 : dc.ctx.d2 w = 10 := by
          rcases ((dc.degH_le3 hwP).2.mp (mem_filter.mp hwH3).2).2 with h5 | h10
          · exact absurd h5 hw5
          · exact h10
        have hFv2 : (dc.F v).card = 2 := by
          have hFc := dc.F_card hvP; have hinS := dc.inSH_eq hvP; rw [if_pos hvS5] at hinS
          have := (mem_filter.mp hvH3).2; omega
        have hFv_sub : dc.F v ⊆ dc.H.erase c := fun c' hc' =>
          mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hH3_sub hvH3), (mem_filter.mp hc').1⟩
        have hrest_eq : (dc.H.erase c) \ dc.F v = (dc.H.filter fun c' => v ∈ dc.ctx.A c').erase c := by
          ext c'; simp only [mem_sdiff, mem_erase, mem_filter, F]
          exact ⟨fun ⟨⟨hne, hc'H⟩, hnot⟩ => ⟨hne, hc'H, by by_contra hvA'; exact hnot ⟨hc'H,
            (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hvS5⟩)).2.2.2 c' hc'H.1, hvA'⟩⟩,
            fun ⟨hne, hc'H, hvA'⟩ => ⟨⟨hne, hc'H⟩, fun h => h.2.2 hvA'⟩⟩
        have hrest_card : ((dc.H.erase c) \ dc.F v).card = 2 := by
          rw [hrest_eq, card_erase_of_mem (mem_filter.mpr ⟨hcH, hH3_sub hvH3⟩)]
          have h3 := (mem_filter.mp hvH3).2; dsimp only [degH] at h3; omega
        have hrest_ge1 : ∀ c' ∈ (dc.H.erase c) \ dc.F v, 1 ≤ (dc.ctx.A c').card := fun c' hc' => by
          rw [hrest_eq] at hc'; exact card_pos.mpr ⟨v, (mem_filter.mp (mem_erase.mp hc').2).2⟩
        have hpart := sum_sdiff hFv_sub (f := fun x => (dc.ctx.A x).card)
        have hFv_ge4 : 4 ≤ ∑ c' ∈ dc.F v, (dc.ctx.A c').card := by
          calc 4 = ∑ _c' ∈ dc.F v, 2 := by rw [sum_const, smul_eq_mul, hFv2]
            _ ≤ _ := sum_le_sum (hH3_Fge2 v hvH3)
        have hrest_eq1 : ∀ c' ∈ (dc.H.erase c) \ dc.F v, (dc.ctx.A c').card = 1 := fun c' hc' => by
          have h1 := hrest_ge1 c' hc'
          have hoth : 1 ≤ ∑ x ∈ ((dc.H.erase c) \ dc.F v).erase c', (dc.ctx.A x).card := by
            calc 1 = ∑ _x ∈ ((dc.H.erase c) \ dc.F v).erase c', 1 := by
                  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc', hrest_card]
              _ ≤ _ := sum_le_sum fun x hx => hrest_ge1 x (mem_of_mem_erase hx)
          have hadd := add_sum_erase ((dc.H.erase c) \ dc.F v) (fun x => (dc.ctx.A x).card) hc'
          have := dc.sum_H_le; omega
        have hex_wF : ∃ c' ∈ (dc.H.erase c) \ dc.F v, w ∉ dc.ctx.S c' := by
          by_contra hallS; push Not at hallS
          have hsub : (dc.H.erase c) \ dc.F v ⊆ dc.H.filter fun c' => w ∈ dc.ctx.S c' :=
            fun c' hc' => mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, hallS c' hc'⟩
          have hinSw := dc.inSH_eq hwP; rw [if_neg hw5] at hinSw
          rcases dc.ctx.P_bounds.2.2.1 w hwP with ⟨_, _, h12⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
          · exact absurd h12 (dc.Pprof.2.2.1 w hwP)
          · have := card_le_card hsub; omega
          · omega
          · omega
        obtain ⟨c1, hc1m, hwS1⟩ := hex_wF
        have hc1H := mem_of_mem_erase (mem_sdiff.mp hc1m).1
        have hc1' : c1 ∈ (dc.H.filter fun c' => v ∈ dc.ctx.A c').erase c := hrest_eq ▸ hc1m
        have hvA1 : v ∈ dc.ctx.A c1 := (mem_filter.mp (mem_erase.mp hc1').2).2
        have hwA1 : w ∉ dc.ctx.A c1 := fun hw1 => by
          have h1 := hrest_eq1 c1 hc1m
          have hle := card_le_card (insert_subset hvA1 (singleton_subset_iff.mpr hw1))
          rw [card_pair hwv.symm] at hle; omega
        have := hH3_Fge2 w hwH3 c1 (mem_filter.mpr ⟨hc1H, hwS1, hwA1⟩); have := hrest_eq1 c1 hc1m; omega
  have hb2 : b = 2 := by omega
  subst hb2
  have hBeq : B = dc.ctx.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hpart1 : ∀ v ∈ dc.ctx.A c, dc.ctx.avail v c ≤ dc.ctx.degR dc.R v + 1 := fun v hvA => by
    have := (mem_filter.mp (hBeq.symm ▸ hvA)).2; omega
  refine ⟨hpart1, fun v hvA hv_notH3 c' hc'F => ?_, fun v hvA => ?_⟩
  · by_contra hlt; push Not at hlt
    have hvP := dc.ctx.hAsub c hvA
    have hav := (dc.sw_cor hvP hcH hc'F hvA).2.1 (by omega)
    have hne3 : dc.degH v ≠ 3 := fun h => hv_notH3 (mem_filter.mpr ⟨hvP, h⟩)
    have hno12 := dc.Pprof.2.2.1 v hvP; have hdeq := dc.degH_eq hvP
    have h3 := (dc.degH_le3 hvP).1; have hdr := dc.degR_le_degH v; have hle := hpart1 v hvA
    rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
    · exact absurd h12 hno12
    · omega
    · omega
    · rw [if_neg (dc.not_S5_of_d2_ne9 hvP (by omega))] at hdeq
      dsimp only [Ctx6.need] at hdeq; split_ifs at hdeq <;> omega
  · by_contra hgt; push Not at hgt
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := one_lt_card.mp hgt
    have hvP := dc.ctx.hAsub c hvA
    have hc1F := (mem_filter.mp hc₁).1; have hc1_1 := (mem_filter.mp hc₁).2
    have hc2F := (mem_filter.mp hc₂).1; have hc2_1 := (mem_filter.mp hc₂).2
    have hp12 := dc.pair_lb hvP (mem_filter.mp hc1F).1 (mem_filter.mp hc2F).1 hne
      (mem_filter.mp hc1F).2.1 (mem_filter.mp hc2F).2.1
    have hsw1 := dc.swapH hvP hcH hc1F hvA; have hsw2 := dc.swapH hvP hcH hc2F hvA
    have hle := hpart1 v hvA; have hdr := dc.degR_le_degH v; have h3 := (dc.degH_le3 hvP).1
    have hno12 := dc.Pprof.2.2.1 v hvP; have hdeq := dc.degH_eq hvP
    have hbig : dc.ctx.d2 v ≤ 2 * dc.ctx.avail v c := by
      have hv8 : 8 ≤ dc.ctx.d2 v := (mem_filter.mp hvP).2
      by_cases h01 : dc.ctx.avail v c₁ = 0
      · have := hsw1.1 h01; omega
      · by_cases h02 : dc.ctx.avail v c₂ = 0
        · have := hsw2.1 h02; omega
        · have h1 := hsw1.2 (Nat.pos_of_ne_zero h01); have h2 := hsw2.2 (Nat.pos_of_ne_zero h02); omega
    rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
    · exact absurd h12 hno12
    · omega
    · omega
    · rw [if_neg (dc.not_S5_of_d2_ne9 hvP (by omega))] at hdeq
      dsimp only [Ctx6.need] at hdeq; split_ifs at hdeq <;> omega

/-- If `c ∈ R` has `|A c| = 3`, `v ∈ A c ∩ S 5`, and `c' ∈ H` has `|A c'| = 0`, then `avail v c ≥ 4`,
    `avail v c' ≤ 1`, and every `c'' ∈ H \ {c'}` satisfies `4 ≤ avail x c''` for all `x ∈ P ∩ S 5`. -/
private lemma Ac3_zero_forces_f4 {c : Fin 6} (hcR : c ∈ dc.R) (hAc3 : (dc.ctx.A c).card = 3)
    {v : Fin 13} (hvA : v ∈ dc.ctx.A c) (hv5 : v ∈ dc.ctx.S 5) {c' : Fin 6} (hc'H : c' ∈ dc.H)
    (hc'0 : (dc.ctx.A c').card = 0) :
    4 ≤ dc.ctx.avail v c ∧ dc.ctx.degR dc.R v = 3 ∧
    ∀ c'' ∈ dc.H, c'' ≠ c' → ∀ x ∈ dc.ctx.P ∩ dc.ctx.S 5, 4 ≤ dc.ctx.avail x c'' := by
  have hvP := dc.ctx.hAsub c hvA; have hcH := dc.R_sub_H hcR
  have hvA' : v ∉ dc.ctx.A c' := fun h => by have := card_pos.mpr ⟨v, h⟩; omega
  have hc'F : c' ∈ dc.F v := mem_filter.mpr ⟨hc'H,
    (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.2 c' (mem_erase.mp hc'H).1, hvA'⟩
  have hav4 := (dc.sw_cor hvP hcH hc'F hvA).1 (by omega)
  have hv9 := (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.1
  have hle := (dc.Ac3_props hcR hAc3).1 v hvA
  have hdegR3 : dc.ctx.degR dc.R v = 3 := by have := dc.degR_le_degH v; have := (dc.degH_le3 hvP).1; omega
  have hav'_le1 : dc.ctx.avail v c' ≤ 1 := by
    by_contra hge2; push Not at hge2
    have hsw := (dc.swapH hvP hcH hc'F hvA).2 (by omega)
    rw [hAc3, hc'0] at hsw; omega
  refine ⟨by omega, hdegR3, fun c'' hc''H hne x hxI => ?_⟩
  have hp := dc.pair_lb hvP hc'H hc''H hne.symm
    (mem_filter.mp hc'F).2.1 ((dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.2 c'' (mem_erase.mp hc''H).1)
  have heq := dc.S5p.2 x hxI v (mem_inter.mpr ⟨hvP, hv5⟩) c'' (mem_erase.mp hc''H).1
  omega

/-- Step 3a: `2 ≤ R.card`. -/
private lemma R_ge2 : 2 ≤ dc.R.card := by
  by_contra hlt; push Not at hlt
  have hR1 : dc.R.card = 1 := le_antisymm (by omega) (card_pos.mpr dc.hRne)
  obtain ⟨c₀, hReq⟩ := card_eq_one.mp hR1
  have hc0R : c₀ ∈ dc.R := by rw [hReq]; exact mem_singleton_self c₀
  have hPR_eq : dc.ctx.PR dc.R = dc.ctx.A c₀ := by dsimp only [Ctx6.PR]; rw [hReq, singleton_biUnion]
  have hAc0_3 : (dc.ctx.A c₀).card = 3 := le_antisymm (dc.R_Ac_le3 hc0R) (by rw [← hPR_eq]; exact dc.hPR3)
  have hall2 : ∀ v ∈ dc.ctx.A c₀, dc.ctx.avail v c₀ ≤ 2 := fun v hvA => by
    have hle := (dc.Ac3_props hc0R hAc0_3).1 v hvA
    have hdeg1 : dc.ctx.degR dc.R v = 1 := by dsimp only [Ctx6.degR]; rw [hReq, filter_singleton, if_pos hvA, card_singleton]
    omega
  have hex9 : ∃ v ∈ dc.ctx.A c₀, dc.ctx.d2 v = 9 := by
    by_contra hall; push Not at hall
    have hsub : dc.ctx.A c₀ ⊆ dc.ctx.P.filter fun v => dc.ctx.d4 v = 0 := fun v hvA => by
      have hvP := dc.ctx.hAsub c₀ hvA
      rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩
      · exact mem_filter.mpr ⟨hvP, h4⟩
      · exact mem_filter.mpr ⟨hvP, h4⟩
      · exact absurd h9 (hall v hvA)
      · exact mem_filter.mpr ⟨hvP, h4⟩
    have := (card_le_card hsub).trans dc.Pprof.2.1; omega
  obtain ⟨v, hvA, hv9⟩ := hex9
  have hvP := dc.ctx.hAsub c₀ hvA; have hc0H := dc.R_sub_H hc0R; have hav2 := hall2 v hvA
  have hFv_3 : ∀ c' ∈ dc.F v, (dc.ctx.A c').card = 3 := fun c' hc'F => by
    have hlt3 := dc.Ac_le3_of_mem_F hvP hc'F
    by_contra hne3; have := (dc.sw_cor hvP hc0H hc'F hvA).2.2.1 (by omega); omega
  have hFv_ge2 : 2 ≤ (dc.F v).card := by
    by_cases hv5 : v ∈ dc.ctx.S 5
    · have hFc := dc.F_card hvP; have hinS := dc.inSH_eq hvP; rw [if_pos hv5] at hinS
      have := (dc.degH_le3 hvP).1; omega
    · exact (dc.F_ge hvP).2.1 fun h => by
        rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp h).2).2 with h5 | h10; exact hv5 h5; omega
  have hFv_sub : dc.F v ⊆ dc.H.erase c₀ := fun c' hc' =>
    mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hvA), (mem_filter.mp hc').1⟩
  have hFv_sum : 3 * (dc.F v).card = ∑ c' ∈ dc.F v, (dc.ctx.A c').card := by
    rw [sum_congr rfl hFv_3, sum_const, smul_eq_mul]; ring
  have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hc0H
  have hp := sum_sdiff hFv_sub (f := fun x => (dc.ctx.A x).card)
  have hFv_eq2 : (dc.F v).card = 2 := by have := dc.sum_H_le; have := dc.K_le3; omega
  have hrest_card : ((dc.H.erase c₀) \ dc.F v).card = 2 := by
    rw [card_sdiff_of_subset hFv_sub, card_erase_of_mem hc0H, dc.H_card, hFv_eq2]
  have hrest_le1 : ∑ c' ∈ (dc.H.erase c₀) \ dc.F v, (dc.ctx.A c').card ≤ 1 := by
    have := dc.sum_H_le; have := dc.K_le3; omega
  have hex0 : ∃ c1 ∈ (dc.H.erase c₀) \ dc.F v, (dc.ctx.A c1).card = 0 := by
    by_contra hall1; push Not at hall1
    have hge2 : 2 ≤ ∑ c' ∈ (dc.H.erase c₀) \ dc.F v, (dc.ctx.A c').card := by
      calc 2 = ∑ _c' ∈ (dc.H.erase c₀) \ dc.F v, 1 := by rw [sum_const, smul_eq_mul, mul_one, hrest_card]
        _ ≤ _ := sum_le_sum fun c' hc' => Nat.pos_of_ne_zero (hall1 c' hc')
    omega
  obtain ⟨c1, hc1m, hc1_0⟩ := hex0
  have hK_ge2 : 2 ≤ dc.K := by have := dc.sum_H_le; omega
  have hmeet : (dc.ctx.A c₀ ∩ (dc.ctx.P ∩ dc.ctx.S 5)).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hle := card_le_card (show dc.ctx.A c₀ ∪ (dc.ctx.P ∩ dc.ctx.S 5) ⊆ dc.ctx.P from union_subset (dc.ctx.hAsub c₀) inter_subset_left)
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hemp), hAc0_3, dc.hP4] at hle
    change 3 + dc.K ≤ 4 at hle; omega
  obtain ⟨w, hwI⟩ := hmeet
  have := (dc.Ac3_zero_forces_f4 hc0R hAc0_3 (mem_inter.mp hwI).1 (mem_inter.mp (mem_inter.mp hwI).2).2
    (mem_of_mem_erase (mem_sdiff.mp hc1m).1) hc1_0).1
  have := hall2 w (mem_inter.mp hwI).1; omega

/-- If `c₀ ∈ R` has `|A c₀| = 3` and `s ∈ S 5`, then `s ∉ A c₀`. -/
private lemma Ac3_s_not_mem_of_S5 {c₀ : Fin 6} (hc0R : c₀ ∈ dc.R) (hAc0_3 : (dc.ctx.A c₀).card = 3)
    (hs5 : dc.ctx.s ∈ dc.ctx.S 5) : dc.ctx.s ∉ dc.ctx.A c₀ := by
  intro hsA0
  have hc0H := dc.R_sub_H hc0R; have hp0 := dc.Ac3_props hc0R hAc0_3
  have hs_notH3 : dc.ctx.s ∉ dc.H3 := fun h => ((dc.degH_le3 dc.ctx.hsP).2.mp (mem_filter.mp h).2).1 rfl
  have hFs3 := (dc.F_ge dc.ctx.hsP).2.2 ⟨rfl, hs5⟩
  have hFs_sub : dc.F dc.ctx.s ⊆ dc.H.erase c₀ := fun c' hc' =>
    mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hsA0), (mem_filter.mp hc').1⟩
  have hFs_sum : 6 ≤ ∑ c' ∈ dc.F dc.ctx.s, (dc.ctx.A c').card := by
    calc 6 = ∑ _c' ∈ dc.F dc.ctx.s, 2 := by rw [sum_const, smul_eq_mul, hFs3]
      _ ≤ _ := sum_le_sum (hp0.2.1 dc.ctx.s hsA0 hs_notH3)
  have hother_card : ((dc.H.erase c₀) \ dc.F dc.ctx.s).card = 1 := by
    rw [card_sdiff_of_subset hFs_sub, card_erase_of_mem hc0H, dc.H_card, hFs3]
  obtain ⟨c4, hc4eq⟩ := card_eq_one.mp hother_card
  have hc4m : c4 ∈ (dc.H.erase c₀) \ dc.F dc.ctx.s := by rw [hc4eq]; exact mem_singleton_self c4
  have hc4H := mem_of_mem_erase (mem_sdiff.mp hc4m).1
  have hsA4 : dc.ctx.s ∈ dc.ctx.A c4 := by
    by_contra hns; exact (mem_sdiff.mp hc4m).2 (mem_filter.mpr ⟨hc4H,
      (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, hns⟩)
  have hpart := sum_sdiff hFs_sub (f := fun x => (dc.ctx.A x).card)
  rw [hc4eq, sum_singleton] at hpart
  have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hc0H
  have hAc4_1 : (dc.ctx.A c4).card = 1 := by
    have := card_pos.mpr ⟨dc.ctx.s, hsA4⟩; have := dc.sum_H_le; have := dc.K_le3; omega
  have hK3 : dc.K = 3 := by have := dc.sum_H_le; have := dc.K_le3; omega
  have hsub_s : ((dc.ctx.A c₀).erase dc.ctx.s ∩ ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s)).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hle := card_le_card (show (dc.ctx.A c₀).erase dc.ctx.s ∪ (dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s ⊆ dc.ctx.P.erase dc.ctx.s from
      union_subset (erase_subset_erase dc.ctx.s (dc.ctx.hAsub c₀)) (erase_subset_erase dc.ctx.s inter_subset_left))
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hemp), card_erase_of_mem hsA0,
      card_erase_of_mem (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩), card_erase_of_mem dc.ctx.hsP, hAc0_3, dc.hP4] at hle
    change 2 + (dc.K - 1) ≤ 3 at hle; omega
  obtain ⟨v, hvI⟩ := hsub_s
  have hvA0 := mem_of_mem_erase (mem_inter.mp hvI).1
  have hvs := (mem_erase.mp (mem_inter.mp hvI).1).1
  have hvP := (mem_inter.mp (mem_of_mem_erase (mem_inter.mp hvI).2)).1
  have hv5 := (mem_inter.mp (mem_of_mem_erase (mem_inter.mp hvI).2)).2
  have hv_notA4 : v ∉ dc.ctx.A c4 := fun h => by
    have hle := card_le_card (insert_subset hsA4 (singleton_subset_iff.mpr h))
    rw [card_pair hvs.symm] at hle; omega
  have hc4Fv : c4 ∈ dc.F v := mem_filter.mpr ⟨hc4H,
    (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, hv_notA4⟩
  have hav4 := (dc.sw_cor hvP hc0H hc4Fv hvA0).2.1 (by omega)
  have hv9 := (dc.S5p.1 v (mem_inter.mpr ⟨hvP, hv5⟩)).2.2.1
  have hsav_eq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) v (mem_inter.mpr ⟨hvP, hv5⟩) c₀ (mem_erase.mp hc0H).1
  have hsle := hp0.1 dc.ctx.s hsA0
  have hdegs : dc.degH dc.ctx.s = 2 := by
    have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
    have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
    dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; omega
  have := dc.degR_le_degH dc.ctx.s; omega

/-- If `c₀ ∈ R` has `|A c₀| = 3` and `v0 ∈ A c₀ ∩ S 5`, then NO color in `H` has `|A c'| = 0`. -/
private lemma Ac3_no0_of_S5 {c₀ : Fin 6} (hc0R : c₀ ∈ dc.R) (hAc0_3 : (dc.ctx.A c₀).card = 3)
    {v0 : Fin 13} (hv0A0 : v0 ∈ dc.ctx.A c₀) (hv05 : v0 ∈ dc.ctx.S 5)
    {c' : Fin 6} (hc'H : c' ∈ dc.H) : 1 ≤ (dc.ctx.A c').card := by
  by_contra hlt; push Not at hlt
  have hc'0 : (dc.ctx.A c').card = 0 := by omega
  have hfz := dc.Ac3_zero_forces_f4 hc0R hAc0_3 hv0A0 hv05 hc'H hc'0
  have hv0P := dc.ctx.hAsub c₀ hv0A0
  have hc'notR : c' ∉ dc.R := fun h => by
    have := card_pos.mpr (dc.ctx.A_nonempty_of_stuck h (dc.hstuck c' h)); omega
  have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := dc.hs_c5 ⟨v0, mem_inter.mpr ⟨hv0P, hv05⟩⟩
  have hs_notA0 : dc.ctx.s ∉ dc.ctx.A c₀ := dc.Ac3_s_not_mem_of_S5 hc0R hAc0_3 hs5
  have hA0_eq : dc.ctx.A c₀ = dc.ctx.P.erase dc.ctx.s := eq_of_subset_of_card_le
    (fun v hv => mem_erase.mpr ⟨fun h => hs_notA0 (h ▸ hv), dc.ctx.hAsub c₀ hv⟩)
    (by rw [card_erase_of_mem dc.ctx.hsP, dc.hP4, hAc0_3])
  -- `v0` is in 2 OTHER colors `c₁ ≠ c₂` of `R.erase c₀` (`degR R v0 = 3`)!
  have hR_v0_er : ((dc.R.filter fun c => v0 ∈ dc.ctx.A c).erase c₀).card = 2 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hc0R, hv0A0⟩)]; exact by dsimp only [Ctx6.degR] at hfz; omega
  obtain ⟨c₁, hc1m, c₂, hc2m, hne12⟩ := one_lt_card.mp (by omega : 1 < ((dc.R.filter fun c => v0 ∈ dc.ctx.A c).erase c₀).card)
  have hc1R := (mem_filter.mp (mem_of_mem_erase hc1m)).1; have hv0A1 := (mem_filter.mp (mem_of_mem_erase hc1m)).2
  have hc2R := (mem_filter.mp (mem_of_mem_erase hc2m)).1; have hv0A2 := (mem_filter.mp (mem_of_mem_erase hc2m)).2
  have hc1ne0 := (mem_erase.mp hc1m).1; have hc2ne0 := (mem_erase.mp hc2m).1
  -- For any `c ∈ R` with `v0 ∈ A c` and `|A c| ≤ 2`: `v0 ∉ B_c`, so `|A c| = 2`, `b = 0`,
  -- and the other vertex `y ∈ A c \ {v0}` satisfies `y ∈ H3 \ S 5` (`d2 y = 10`) AND `avail y c = 2`!
  have hle2_u10 : ∀ c ∈ dc.R, v0 ∈ dc.ctx.A c → (dc.ctx.A c).card ≤ 2 →
      ∃ y ∈ dc.ctx.A c, y ∈ dc.H3 ∧ y ∉ dc.ctx.S 5 ∧ dc.ctx.d2 y = 10 ∧ dc.ctx.avail y c = 2 := by
    intro c hcR hv0Ac hle2
    have hcH := dc.R_sub_H hcR
    have hc_ne' : c ≠ c' := fun h => hc'notR (h ▸ hcR)
    have hv0_av4 := hfz.2.2 c hcH hc_ne' v0 (mem_inter.mpr ⟨hv0P, hv05⟩)
    obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
    set Bc := (dc.ctx.A c).filter fun y => dc.ctx.avail y c + 1 ≤ dc.ctx.degR dc.R y + b
    have hb_le1 : b ≤ 1 := by have := (card_le_card (show Bc ⊆ dc.ctx.A c from filter_subset _ _)).trans hle2; omega
    have hv0_notB : v0 ∉ Bc := fun h => by have := (mem_filter.mp h).2; omega
    have hB_le1 : Bc.card ≤ 1 := by
      have hsub : Bc ⊆ (dc.ctx.A c).erase v0 := fun y hy => mem_erase.mpr ⟨fun h => hv0_notB (h ▸ hy), (mem_filter.mp hy).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv0Ac]; omega)
    have hb0 : b = 0 := by omega
    subst hb0
    obtain ⟨y, hyB⟩ := card_pos.mp (by omega : 0 < Bc.card)
    have hyA := (mem_filter.mp hyB).1; have hyle := (mem_filter.mp hyB).2
    have hyP := dc.ctx.hAsub c hyA; have hyv0 : y ≠ v0 := fun h => hv0_notB (h ▸ hyB)
    have hAc2 : (dc.ctx.A c).card = 2 := le_antisymm hle2 (by
      have := card_le_card (insert_subset hv0Ac (singleton_subset_iff.mpr hyA)); rw [card_pair hyv0.symm] at this; exact this)
    have hy_not5 : y ∉ dc.ctx.S 5 := fun hy5 => by
      have := hfz.2.2 c hcH hc_ne' y (mem_inter.mpr ⟨hyP, hy5⟩)
      have := dc.degR_le_degH y; have := (dc.degH_le3 hyP).1; omega
    have hy_av_ge2 : 2 ≤ dc.ctx.avail y c := by
      by_contra hlt2; push Not at hlt2
      have hy_av1 : dc.ctx.avail y c = 1 := by have hpos : 1 ≤ dc.ctx.avail y c := dc.ctx.hAval c y hyA; omega
      have hy_deg2 : 2 ≤ dc.degH y := by have := dc.degR_le_degH y; omega
      have hy9 := dc.d2_ge9_of_degH_ge2 hyP hy_deg2
      obtain ⟨c'', hc''F⟩ := card_pos.mp (by have := (dc.F_ge hyP).1; omega : 0 < (dc.F y).card)
      have hge4 := (dc.sw_cor hyP hcH hc''F hyA).2.2.2.2.2.2 (by omega)
      have hlt4 := dc.Ac_le3_of_mem_F hyP hc''F; omega
    have hy_deg3 : dc.degH y = 3 := by have := dc.degR_le_degH y; have := (dc.degH_le3 hyP).1; omega
    have hy10 : dc.ctx.d2 y = 10 := by
      rcases ((dc.degH_le3 hyP).2.mp hy_deg3).2 with h5 | h10; exact absurd h5 hy_not5; exact h10
    exact ⟨y, hyA, mem_filter.mpr ⟨hyP, hy_deg3⟩, hy_not5, hy10, by have := dc.degR_le_degH y; omega⟩
  -- For ANY `c ∈ R` with `|A c| = 3`: `A c = P.erase s = A c₀`!
  have hAc3_eq : ∀ c ∈ dc.R, (dc.ctx.A c).card = 3 → dc.ctx.A c = dc.ctx.P.erase dc.ctx.s := fun c hcR h3 => by
    have hns := dc.Ac3_s_not_mem_of_S5 hcR h3 hs5
    exact eq_of_subset_of_card_le (fun v hv => mem_erase.mpr ⟨fun h => hns (h ▸ hv), dc.ctx.hAsub c hv⟩)
      (by rw [card_erase_of_mem dc.ctx.hsP, dc.hP4, h3])
  -- Check if EITHER `c₁` or `c₂` has `|A| = 3`!
  -- If `|A c₁| = 3`: `A c₁ = P.erase s = A c₀`.
  --   Pick `u ∈ P.erase s \ H3` (`|H3| ≤ 2`, `|P.erase s| = 3`!): `u ∈ A c₀ ∩ A c₁` (`degH u = 2`),
  --   so `u ∉ A c₂` (else `degH u ≥ 3`, contradicting `u ∉ H3`!), so `|A c₂| ≤ 2`!
  --   Then by `hle2_u10 c₂`, `∃ y ∈ H3 \ S 5` with `d2 y = 10` (`y ∈ P.erase s = A c₀ = A c₁`)!
  --   Then `P.erase s` contains `v0` (d2=9), `y` (d2=10), AND `u` (d2=8, since `∑ d2 ≤ 36` and `s` has d2=9!!)!
  --   Then `u ∈ A c₀ ∩ A c₁` has `degH u ≥ 2`, contradicting `d2 u = 8 ⇒ degH u ≤ 1`!!
  -- If BOTH `|A c₁| ≤ 2` AND `|A c₂| ≤ 2`: by `hle2_u10`, BOTH give `y₁, y₂` with `d2 = 10` (`y₁ = y₂` since `t10 ≤ 1`!),
  --   and `avail y₁ c₁ = 2 ∧ avail y₁ c₂ = 2`, contradicting `avail y₁ c₁ + avail y₁ c₂ ≥ 10 - 4 = 6`!!
  by_cases h1_3 : (dc.ctx.A c₁).card = 3
  · have hA1_eq := hAc3_eq c₁ hc1R h1_3
    have hex_u : ∃ u ∈ dc.ctx.P.erase dc.ctx.s, u ∉ dc.H3 := by
      by_contra hall; push Not at hall
      have hle := (card_le_card hall).trans dc.H3_le2
      rw [card_erase_of_mem dc.ctx.hsP, dc.hP4] at hle; omega
    obtain ⟨u, huPs, hu_notH3⟩ := hex_u
    have huP := mem_of_mem_erase huPs
    have hu_notA2 : u ∉ dc.ctx.A c₂ := fun huA2 => by
      have hle := card_le_card (show ({c₀, c₁, c₂} : Finset (Fin 6)) ⊆ dc.H.filter fun c => u ∈ dc.ctx.A c from
        insert_subset (mem_filter.mpr ⟨dc.R_sub_H hc0R, hA0_eq.symm ▸ huPs⟩)
          (insert_subset (mem_filter.mpr ⟨dc.R_sub_H hc1R, hA1_eq.symm ▸ huPs⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.R_sub_H hc2R, huA2⟩))))
      rw [card_insert_of_notMem (by simp [hc1ne0.symm, hc2ne0.symm]), card_pair hne12] at hle
      have h3 := (dc.degH_le3 huP).1
      exact hu_notH3 (mem_filter.mpr ⟨huP, le_antisymm h3 hle⟩)
    have h2_le2 : (dc.ctx.A c₂).card ≤ 2 := by
      have hle3 := dc.R_Ac_le3 hc2R
      by_contra hgt; have h3 : (dc.ctx.A c₂).card = 3 := by omega
      exact hu_notA2 ((hAc3_eq c₂ hc2R h3).symm ▸ huPs)
    obtain ⟨y, hyA2, _, hy5, hy10, _⟩ := hle2_u10 c₂ hc2R hv0A2 h2_le2
    have hyP := dc.ctx.hAsub c₂ hyA2
    -- `P = {s, v0, y, u}` (`s` has d2=9, `v0` has d2=9, `y` has d2=10) ⇒ `d2 u = 8`, contradicting `degH u ≥ 2`!
    have hu_deg2 : 2 ≤ dc.degH u := by
      have hle := card_le_card (show ({c₀, c₁} : Finset (Fin 6)) ⊆ dc.H.filter fun c => u ∈ dc.ctx.A c from
        insert_subset (mem_filter.mpr ⟨dc.R_sub_H hc0R, hA0_eq.symm ▸ huPs⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.R_sub_H hc1R, hA1_eq.symm ▸ huPs⟩)))
      rw [card_pair hc1ne0.symm] at hle; exact hle
    have hu9 := dc.d2_ge9_of_degH_ge2 huP hu_deg2
    have hne_sv : dc.ctx.s ≠ v0 := fun h => hs_notA0 (h ▸ hv0A0)
    have hne_sy : dc.ctx.s ≠ y := fun h => hy5 (h ▸ hs5)
    have hne_vy : v0 ≠ y := fun h => hy5 (h ▸ hv05)
    have hne_us : u ≠ dc.ctx.s := (mem_erase.mp huPs).1
    have hne_uv : u ≠ v0 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, by
      have := dc.degR_le_degH v0; have := (dc.degH_le3 hv0P).1; rw [h]; omega⟩)
    have hne_uy : u ≠ y := fun h => hu_notH3 (mem_filter.mpr ⟨huP, (dc.degH_le3 huP).2.mpr ⟨hne_us, Or.inr (h ▸ hy10)⟩⟩)
    have hPsub : ({dc.ctx.s, v0, y, u} : Block13) ⊆ dc.ctx.P :=
      insert_subset dc.ctx.hsP (insert_subset hv0P (insert_subset hyP (singleton_subset_iff.mpr huP)))
    have hsum_ge := sum_le_sum_of_subset hPsub (f := dc.ctx.d2)
    rw [sum_insert (by simp [hne_sv, hne_sy, hne_us.symm]),
      sum_insert (by simp [hne_vy, hne_uv.symm]), sum_pair hne_uy.symm,
      (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1,
      (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.1, hy10] at hsum_ge
    have := dc.Pprof.1; omega
  · by_cases h2_3 : (dc.ctx.A c₂).card = 3
    · have hA2_eq := hAc3_eq c₂ hc2R h2_3
      have hex_u : ∃ u ∈ dc.ctx.P.erase dc.ctx.s, u ∉ dc.H3 := by
        by_contra hall; push Not at hall
        have hle := (card_le_card hall).trans dc.H3_le2
        rw [card_erase_of_mem dc.ctx.hsP, dc.hP4] at hle; omega
      obtain ⟨u, huPs, hu_notH3⟩ := hex_u
      have huP := mem_of_mem_erase huPs
      have h1_le2 : (dc.ctx.A c₁).card ≤ 2 := by have := dc.R_Ac_le3 hc1R; omega
      obtain ⟨y, hyA1, _, hy5, hy10, _⟩ := hle2_u10 c₁ hc1R hv0A1 h1_le2
      have hyP := dc.ctx.hAsub c₁ hyA1
      have hu_deg2 : 2 ≤ dc.degH u := by
        have hle := card_le_card (show ({c₀, c₂} : Finset (Fin 6)) ⊆ dc.H.filter fun c => u ∈ dc.ctx.A c from
          insert_subset (mem_filter.mpr ⟨dc.R_sub_H hc0R, hA0_eq.symm ▸ huPs⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.R_sub_H hc2R, hA2_eq.symm ▸ huPs⟩)))
        rw [card_pair hc2ne0.symm] at hle; exact hle
      have hu9 := dc.d2_ge9_of_degH_ge2 huP hu_deg2
      have hne_sv : dc.ctx.s ≠ v0 := fun h => hs_notA0 (h ▸ hv0A0)
      have hne_sy : dc.ctx.s ≠ y := fun h => hy5 (h ▸ hs5)
      have hne_vy : v0 ≠ y := fun h => hy5 (h ▸ hv05)
      have hne_us : u ≠ dc.ctx.s := (mem_erase.mp huPs).1
      have hne_uv : u ≠ v0 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, by
        have := dc.degR_le_degH v0; have := (dc.degH_le3 hv0P).1; rw [h]; omega⟩)
      have hne_uy : u ≠ y := fun h => hu_notH3 (mem_filter.mpr ⟨huP, (dc.degH_le3 huP).2.mpr ⟨hne_us, Or.inr (h ▸ hy10)⟩⟩)
      have hPsub : ({dc.ctx.s, v0, y, u} : Block13) ⊆ dc.ctx.P :=
        insert_subset dc.ctx.hsP (insert_subset hv0P (insert_subset hyP (singleton_subset_iff.mpr huP)))
      have hsum_ge := sum_le_sum_of_subset hPsub (f := dc.ctx.d2)
      rw [sum_insert (by simp [hne_sv, hne_sy, hne_us.symm]),
        sum_insert (by simp [hne_vy, hne_uv.symm]), sum_pair hne_uy.symm,
        (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1,
        (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.1, hy10] at hsum_ge
      have := dc.Pprof.1; omega
    · have h1_le2 : (dc.ctx.A c₁).card ≤ 2 := by have := dc.R_Ac_le3 hc1R; omega
      have h2_le2 : (dc.ctx.A c₂).card ≤ 2 := by have := dc.R_Ac_le3 hc2R; omega
      obtain ⟨y₁, hy1A, _, _, hy1_10, hy1_av2⟩ := hle2_u10 c₁ hc1R hv0A1 h1_le2
      obtain ⟨y₂, hy2A, _, _, hy2_10, hy2_av2⟩ := hle2_u10 c₂ hc2R hv0A2 h2_le2
      have hy12 : y₁ = y₂ := by
        by_contra hne
        have hle := card_le_card (show ({y₁, y₂} : Block13) ⊆ dc.ctx.P.filter fun v => dc.ctx.d2 v = 10 from
          insert_subset (mem_filter.mpr ⟨dc.ctx.hAsub c₁ hy1A, hy1_10⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.ctx.hAsub c₂ hy2A, hy2_10⟩)))
        rw [card_pair hne] at hle; have := dc.Pprof.2.2.2; omega
      subst hy12
      have hp := dc.pair_lb (dc.ctx.hAsub c₁ hy1A) (dc.R_sub_H hc1R) (dc.R_sub_H hc2R) hne12
        (dc.ctx.not_mem_S_of_mem_A hy1A) (dc.ctx.not_mem_S_of_mem_A hy2A)
      omega

/-- Step 3b: No `c₀ ∈ R` has `|A c₀| = 3` when `K ≤ 1`. -/
private lemma no_Ac3_K1 {c₀ : Fin 6} (hc0R : c₀ ∈ dc.R) (hAc0_3 : (dc.ctx.A c₀).card = 3) (hK1 : dc.K ≤ 1) : False := by
  have hc0H := dc.R_sub_H hc0R; have hp0 := dc.Ac3_props hc0R hAc0_3
  have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hc0H
  have hsum_er : ∑ c' ∈ dc.H.erase c₀, (dc.ctx.A c').card ≤ 5 := by have := dc.sum_H_le; omega
  have hex_u : ∃ u ∈ dc.ctx.A c₀, u ∉ dc.H3 := by
    by_contra hall; push Not at hall; have := (card_le_card hall).trans dc.H3_le2; omega
  obtain ⟨u, huA0, hu_notH3⟩ := hex_u
  have huP := dc.ctx.hAsub c₀ huA0
  have hH3_le1 : dc.H3.card ≤ 1 := by
    have hsub : dc.H3 ⊆ dc.ctx.P.filter fun v => dc.ctx.d2 v = 10 := fun v hv => by
      have hvP := (mem_filter.mp hv).1
      rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp hv).2).2 with hv5 | h10
      · have hne_s := ((dc.degH_le3 hvP).2.mp (mem_filter.mp hv).2).1
        have hs5 := dc.hs_c5 ⟨v, mem_inter.mpr ⟨hvP, hv5⟩⟩
        have hle := card_le_card (show ({v, dc.ctx.s} : Block13) ⊆ dc.ctx.P ∩ dc.ctx.S 5 from
          insert_subset (mem_inter.mpr ⟨hvP, hv5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)))
        rw [card_pair hne_s] at hle; change 2 ≤ dc.K at hle; omega
      · exact mem_filter.mpr ⟨hvP, h10⟩
    exact (card_le_card hsub).trans dc.Pprof.2.2.2
  let Big := (dc.H.erase c₀).filter fun c' => 2 ≤ (dc.ctx.A c').card
  have hBig_le2 : Big.card ≤ 2 := by
    by_contra hgt3; push Not at hgt3
    have hge6 : 6 ≤ ∑ c' ∈ Big, (dc.ctx.A c').card := by
      calc 6 ≤ 2 * Big.card := by omega
        _ = ∑ _c' ∈ Big, 2 := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ _ := sum_le_sum fun c' hc' => (mem_filter.mp hc').2
    have := (sum_le_sum_of_subset (show Big ⊆ dc.H.erase c₀ from filter_subset _ _)).trans hsum_er; omega
  have hFu_Big : ∀ v ∈ dc.ctx.A c₀, v ∉ dc.H3 → dc.F v = Big := fun v hvA hv_not => by
    have hsub : dc.F v ⊆ Big := fun c' hc' => mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hvA), (mem_filter.mp hc').1⟩, hp0.2.1 v hvA hv_not c' hc'⟩
    have hge2 := (dc.F_ge (dc.ctx.hAsub c₀ hvA)).2.1 hv_not
    exact eq_of_subset_of_card_le hsub (by omega)
  have hBig_eq2 : Big.card = 2 := by have hge2 := (dc.F_ge huP).2.1 hu_notH3; rw [hFu_Big u huA0 hu_notH3] at hge2; omega
  have hex_u2 : ∃ u₂ ∈ dc.ctx.A c₀, u₂ ∉ dc.H3 ∧ u₂ ≠ u := by
    have hgt1 : 1 < (dc.ctx.A c₀ \ dc.H3).card := by
      have := card_sdiff_add_card_inter (dc.ctx.A c₀) dc.H3
      have := (card_le_card (show dc.ctx.A c₀ ∩ dc.H3 ⊆ dc.H3 from inter_subset_right)).trans hH3_le1; omega
    obtain ⟨u₂, hu2m, hne⟩ := exists_mem_ne hgt1 u
    exact ⟨u₂, (mem_sdiff.mp hu2m).1, (mem_sdiff.mp hu2m).2, hne⟩
  obtain ⟨u₂, hu2A0, hu2_notH3, hu2_ne⟩ := hex_u2
  have hBig_eq_rem : ∀ c' ∈ Big, dc.ctx.A c' = (dc.ctx.P.erase u).erase u₂ := fun c' hc' => by
    have hc'Fu : c' ∈ dc.F u := (hFu_Big u huA0 hu_notH3).symm ▸ hc'
    have hc'Fu2 : c' ∈ dc.F u₂ := (hFu_Big u₂ hu2A0 hu2_notH3).symm ▸ hc'
    have hsub : dc.ctx.A c' ⊆ (dc.ctx.P.erase u).erase u₂ := fun x hx =>
      mem_erase.mpr ⟨fun h => (mem_filter.mp hc'Fu2).2.2 (h ▸ hx),
        mem_erase.mpr ⟨fun h => (mem_filter.mp hc'Fu).2.2 (h ▸ hx), dc.ctx.hAsub c' hx⟩⟩
    have hrem2 : ((dc.ctx.P.erase u).erase u₂).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hu2_ne, dc.ctx.hAsub c₀ hu2A0⟩), card_erase_of_mem huP, dc.hP4]
    exact eq_of_subset_of_card_le hsub (by have := (mem_filter.mp hc').2; omega)
  have hno_u3 : ∀ u₃ ∈ dc.ctx.A c₀, u₃ ≠ u → u₃ ≠ u₂ → u₃ ∈ dc.H3 := fun u₃ hu3A0 hu31 hu32 => by
    by_contra hu3_notH3
    obtain ⟨c1, hc1Big⟩ := card_pos.mp (by omega : 0 < Big.card)
    have hc1Fu3 : c1 ∈ dc.F u₃ := (hFu_Big u₃ hu3A0 hu3_notH3).symm ▸ hc1Big
    have hsub : dc.ctx.A c1 ⊆ dc.ctx.P \ {u, u₂, u₃} := fun x hx =>
      mem_sdiff.mpr ⟨dc.ctx.hAsub c1 hx, fun h => by
        simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h
        · rw [h] at hx; exact (mem_filter.mp ((hFu_Big u huA0 hu_notH3).symm ▸ hc1Big)).2.2 hx
        · rw [h] at hx; exact (mem_filter.mp ((hFu_Big u₂ hu2A0 hu2_notH3).symm ▸ hc1Big)).2.2 hx
        · rw [h] at hx; exact (mem_filter.mp hc1Fu3).2.2 hx⟩
    have hcard3 : ({u, u₂, u₃} : Block13).card = 3 := by
      rw [card_insert_of_notMem (by simp [hu2_ne.symm, hu31.symm]), card_pair hu32.symm]
    have hsub3 : ({u, u₂, u₃} : Block13) ⊆ dc.ctx.P :=
      insert_subset huP (insert_subset (dc.ctx.hAsub c₀ hu2A0) (singleton_subset_iff.mpr (dc.ctx.hAsub c₀ hu3A0)))
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset hsub3, dc.hP4, hcard3] at hle
    have := (mem_filter.mp hc1Big).2; omega
  have hpos_x : 0 < (((dc.ctx.A c₀).erase u).erase u₂).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hu2_ne, hu2A0⟩), card_erase_of_mem huA0, hAc0_3]; omega
  obtain ⟨x, hxm⟩ := card_pos.mp hpos_x
  have hxA0 := mem_of_mem_erase (mem_of_mem_erase hxm)
  have hxu2 := (mem_erase.mp hxm).1; have hxu := (mem_erase.mp (mem_of_mem_erase hxm)).1
  have hxH3 : x ∈ dc.H3 := hno_u3 x hxA0 hxu hxu2
  have hxH3eq : dc.H3 = {x} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxH3) (by rw [card_singleton]; exact hH3_le1)).symm
  have hxP := (mem_filter.mp hxH3).1
  have hx_in_Big : ∀ c' ∈ Big, x ∈ dc.ctx.A c' := fun c' hc' => by
    rw [hBig_eq_rem c' hc']; exact mem_erase.mpr ⟨hxu2, mem_erase.mpr ⟨hxu, hxP⟩⟩
  have hBig_all2 : ∀ c' ∈ Big, (dc.ctx.A c').card = 2 := fun c' hc' => by
    rw [hBig_eq_rem c' hc', card_erase_of_mem (mem_erase.mpr ⟨hu2_ne, dc.ctx.hAsub c₀ hu2A0⟩), card_erase_of_mem huP, dc.hP4]
  have hrest_le1 : ∑ c' ∈ (dc.H.erase c₀) \ Big, (dc.ctx.A c').card ≤ 1 := by
    have hBig_sum : ∑ c' ∈ Big, (dc.ctx.A c').card = 4 := by
      rw [sum_congr rfl hBig_all2, sum_const, smul_eq_mul, hBig_eq2]
    have hp := sum_sdiff (show Big ⊆ dc.H.erase c₀ from filter_subset _ _) (f := fun y => (dc.ctx.A y).card)
    omega
  have hrest_notR : ∀ c3 ∈ (dc.H.erase c₀) \ Big, c3 ∉ dc.R := by
    intro c3 hc3m hc3R
    have hc3H := mem_of_mem_erase (mem_sdiff.mp hc3m).1
    have hc3_pos : 1 ≤ (dc.ctx.A c3).card := card_pos.mpr (dc.ctx.A_nonempty_of_stuck hc3R (dc.hstuck c3 hc3R))
    have hc3_1 : (dc.ctx.A c3).card = 1 := le_antisymm
      ((single_le_sum (f := fun y => (dc.ctx.A y).card) (fun _ _ => Nat.zero_le _) hc3m).trans hrest_le1) hc3_pos
    obtain ⟨v, hvEq⟩ := card_eq_one.mp hc3_1
    have hvA3 : v ∈ dc.ctx.A c3 := by rw [hvEq]; exact mem_singleton_self v
    have hvP := dc.ctx.hAsub c3 hvA3
    have hvx : v ≠ x := by
      intro h; rw [h] at hvA3
      have hsub : insert c₀ (insert c3 Big) ⊆ dc.H.filter fun c' => x ∈ dc.ctx.A c' :=
        insert_subset (mem_filter.mpr ⟨hc0H, hxA0⟩)
          (insert_subset (mem_filter.mpr ⟨hc3H, hvA3⟩)
            (fun c' hc' => mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hc').1, hx_in_Big c' hc'⟩))
      have hc0_not : c₀ ∉ insert c3 Big := by
        simp only [mem_insert, not_or]
        exact ⟨(mem_erase.mp (mem_sdiff.mp hc3m).1).1.symm, fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl⟩
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hc0_not, card_insert_of_notMem (mem_sdiff.mp hc3m).2, hBig_eq2] at hle
      have := (dc.degH_le3 hxP).1; change 4 ≤ dc.degH x at hle; omega
    have hv_notH3 : v ∉ dc.H3 := fun h => by rw [hxH3eq, mem_singleton] at h; exact hvx h
    obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hc3R (dc.hstuck c3 hc3R)
    set Bc3 := (dc.ctx.A c3).filter fun y => dc.ctx.avail y c3 + 1 ≤ dc.ctx.degR dc.R y + b
    have hb0 : b = 0 := by have := (card_le_card (show Bc3 ⊆ dc.ctx.A c3 from filter_subset _ _)).trans (le_of_eq hc3_1); omega
    subst hb0
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Bc3.card)
    have hyA := (mem_filter.mp hy).1; rw [hvEq, mem_singleton] at hyA
    have hvle := (mem_filter.mp hy).2; rw [hyA] at hvle
    have hpos_av : 1 ≤ dc.ctx.avail v c3 := dc.ctx.hAval c3 v hvA3
    have hv_deg2 : dc.degH v = 2 := by
      have hdr := dc.degR_le_degH v; have h3 := (dc.degH_le3 hvP).1
      have hne3 : dc.degH v ≠ 3 := fun h => hv_notH3 (mem_filter.mpr ⟨hvP, h⟩); omega
    have hv_av1 : dc.ctx.avail v c3 = 1 := by have := dc.degR_le_degH v; omega
    have hv9 := dc.d2_ge9_of_degH_ge2 hvP (by omega)
    have hv_notBig : ∀ c' ∈ Big, v ∉ dc.ctx.A c' := fun c' hc' hvA' => by
      have hsub : insert c3 Big ⊆ dc.H.filter fun c'' => v ∈ dc.ctx.A c'' :=
        insert_subset (mem_filter.mpr ⟨hc3H, hvA3⟩)
          (fun c'' hc'' => mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hc'').1,
            by rw [hBig_eq_rem c'' hc'']; rw [hBig_eq_rem c' hc'] at hvA'; exact hvA'⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem (mem_sdiff.mp hc3m).2, hBig_eq2] at hle
      change 3 ≤ dc.degH v at hle; omega
    have hvA0 : v ∈ dc.ctx.A c₀ := by
      obtain ⟨c1, hc1Big⟩ := card_pos.mp (by omega : 0 < Big.card)
      have hnb := hv_notBig c1 hc1Big; rw [hBig_eq_rem c1 hc1Big, mem_erase, mem_erase] at hnb
      by_cases hvu2 : v = u₂; exact hvu2 ▸ hu2A0
      by_cases hvu : v = u; exact hvu ▸ huA0
      exact absurd ⟨hvu2, hvu, hvP⟩ hnb
    obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hvP).1; omega : 0 < (dc.F v).card)
    have hc'ne : c' ≠ c₀ := fun h => (mem_filter.mp hc'F).2.2 (h ▸ hvA0)
    have hge3 := (dc.sw_cor hvP hc3H hc'F hvA3).2.2.2.2.2.2 (by omega)
    have hle2 : (dc.ctx.A c').card ≤ 2 := by
      by_cases hc'B : c' ∈ Big
      · rw [hBig_all2 c' hc'B]
      · exact ((single_le_sum (f := fun y => (dc.ctx.A y).card) (fun _ _ => Nat.zero_le _)
          (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hc'ne, (mem_filter.mp hc'F).1⟩, hc'B⟩)).trans hrest_le1).trans (by omega)
    omega
  have hRsub : dc.R ⊆ insert c₀ Big := fun c hcR => by
    by_cases hc : c = c₀
    · exact mem_insert.mpr (Or.inl hc)
    · by_cases hB : c ∈ Big
      · exact mem_insert_of_mem hB
      · exact absurd hcR (hrest_notR c (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hc, dc.R_sub_H hcR⟩, hB⟩))
  have hRB_ne : (dc.R ∩ Big).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hsub1 : dc.R ⊆ {c₀} := fun c hcR => by
      rcases mem_insert.mp (hRsub hcR) with rfl | hB
      · exact mem_singleton_self _
      · exact absurd (mem_inter.mpr ⟨hcR, hB⟩) (by rw [hemp]; exact notMem_empty _)
    have := (card_le_card hsub1).trans (by rw [card_singleton]); have := dc.R_ge2; omega
  have hrem_x_card : (((dc.ctx.P.erase u).erase u₂).erase x).card = 1 := by
    have hx_in : x ∈ (dc.ctx.P.erase u).erase u₂ := mem_erase.mpr ⟨hxu2, mem_erase.mpr ⟨hxu, hxP⟩⟩
    rw [card_erase_of_mem hx_in, card_erase_of_mem (mem_erase.mpr ⟨hu2_ne, dc.ctx.hAsub c₀ hu2A0⟩), card_erase_of_mem huP, dc.hP4]
  obtain ⟨z, hzEq⟩ := card_eq_one.mp hrem_x_card
  have hzmem : z ∈ ((dc.ctx.P.erase u).erase u₂).erase x := by rw [hzEq]; exact mem_singleton_self z
  have hzx : z ≠ x := (mem_erase.mp hzmem).1
  have hzP := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hzmem))
  have hz_notA0 : z ∉ dc.ctx.A c₀ := fun hzA0 => by
    have h3eq : ({u, u₂, x} : Block13) = dc.ctx.A c₀ := eq_of_subset_of_card_le
      (insert_subset huA0 (insert_subset hu2A0 (singleton_subset_iff.mpr hxA0)))
      (by rw [hAc0_3, card_insert_of_notMem (by simp [hu2_ne.symm, hxu.symm]), card_pair hxu2.symm])
    rw [← h3eq] at hzA0; simp only [mem_insert, mem_singleton] at hzA0
    rcases hzA0 with h | h | h
    · exact (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hzmem))).1 h
    · exact (mem_erase.mp (mem_of_mem_erase hzmem)).1 h
    · exact hzx h
  have hBig_pair : ∀ c' ∈ Big, dc.ctx.A c' = {x, z} := fun c' hc' => by
    rw [hBig_eq_rem c' hc']
    have hx_in : x ∈ (dc.ctx.P.erase u).erase u₂ := mem_erase.mpr ⟨hxu2, mem_erase.mpr ⟨hxu, hxP⟩⟩
    rw [← insert_erase hx_in, hzEq]
  have hz_deg2 : dc.degH z = 2 := by
    have hge2 : 2 ≤ dc.degH z := by
      have hsub : Big ⊆ dc.H.filter fun c' => z ∈ dc.ctx.A c' := fun c' hc' =>
        mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hc').1, by rw [hBig_pair c' hc']; simp⟩
      exact hBig_eq2 ▸ card_le_card hsub
    have h3 := (dc.degH_le3 hzP).1
    have hne3 : dc.degH z ≠ 3 := fun h => hzx (by have : z ∈ dc.H3 := mem_filter.mpr ⟨hzP, h⟩; rw [hxH3eq, mem_singleton] at this; exact this)
    omega
  have hz9 := dc.d2_ge9_of_degH_ge2 hzP (by omega)
  have hx10 : dc.ctx.d2 x = 10 := by
    rcases ((dc.degH_le3 hxP).2.mp (mem_filter.mp hxH3).2).2 with hx5 | h10
    · have hne_s := ((dc.degH_le3 hxP).2.mp (mem_filter.mp hxH3).2).1
      have hs5 := dc.hs_c5 ⟨x, mem_inter.mpr ⟨hxP, hx5⟩⟩
      have hle := card_le_card (show ({x, dc.ctx.s} : Block13) ⊆ dc.ctx.P ∩ dc.ctx.S 5 from
        insert_subset (mem_inter.mpr ⟨hxP, hx5⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)))
      rw [card_pair hne_s] at hle; change 2 ≤ dc.K at hle; omega
    · exact h10
  have hRB_z_le : ∀ c ∈ dc.R ∩ Big, dc.ctx.avail z c ≤ dc.ctx.degR dc.R z ∧ 2 ≤ dc.ctx.avail z c := fun c hcRB => by
    have hcR := (mem_inter.mp hcRB).1; have hcB := (mem_inter.mp hcRB).2; have hcH := dc.R_sub_H hcR
    have hxAc : x ∈ dc.ctx.A c := by rw [hBig_pair c hcB]; simp
    have hzAc : z ∈ dc.ctx.A c := by rw [hBig_pair c hcB]; simp
    have hAc2 : (dc.ctx.A c).card = 2 := by rw [hBig_pair c hcB, card_pair hzx.symm]
    have hx_av3 : 3 ≤ dc.ctx.avail x c := by
      by_contra hlt3; push Not at hlt3
      obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hxP).1; omega : 0 < (dc.F x).card)
      have hc'ne : c' ≠ c₀ := fun h => (mem_filter.mp hc'F).2.2 (h ▸ hxA0)
      have hge3 := (dc.sw_cor hxP hcH hc'F hxAc).2.2.2.2.2.1 (by omega)
      have hle2 : (dc.ctx.A c').card ≤ 2 := by
        by_cases hc'B : c' ∈ Big; rw [hBig_all2 c' hc'B]
        exact ((single_le_sum (f := fun y => (dc.ctx.A y).card) (fun _ _ => Nat.zero_le _)
          (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hc'ne, (mem_filter.mp hc'F).1⟩, hc'B⟩)).trans hrest_le1).trans (by omega)
      omega
    have hz_av2 : 2 ≤ dc.ctx.avail z c := by
      by_contra hlt2; push Not at hlt2
      obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hzP).1; omega : 0 < (dc.F z).card)
      have hge4 := (dc.sw_cor hzP hcH hc'F hzAc).2.2.2.2.2.2 (by omega)
      have hlt4 := dc.Ac_le3_of_mem_F hzP hc'F; omega
    obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
    set Bc := (dc.ctx.A c).filter fun v => dc.ctx.avail v c + 1 ≤ dc.ctx.degR dc.R v + b
    have hb_le1 : b ≤ 1 := by have := (card_le_card (show Bc ⊆ dc.ctx.A c from filter_subset _ _)).trans (le_of_eq hAc2); omega
    have hb_ne0 : b ≠ 0 := by
      intro hb0; subst hb0
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < Bc.card)
      have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
      rw [hBig_pair c hcB] at hvA; simp only [mem_insert, mem_singleton] at hvA
      rcases hvA with h | h
      · rw [h] at hle; have := dc.degR_le_degH x; have := (dc.degH_le3 hxP).1; omega
      · rw [h] at hle; have := dc.degR_le_degH z; omega
    have hb1 : b = 1 := by omega
    subst hb1
    have hBc_eq : Bc = dc.ctx.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hzle := (mem_filter.mp (hBc_eq.symm ▸ hzAc)).2
    exact ⟨by omega, hz_av2⟩
  have hdegRz_eq : dc.ctx.degR dc.R z = (dc.R ∩ Big).card := by
    dsimp only [Ctx6.degR]; congr 1; ext c; simp only [mem_filter, mem_inter]
    exact ⟨fun ⟨hcR, hzAc⟩ => by rcases mem_insert.mp (hRsub hcR) with rfl | hB; exact absurd hzAc hz_notA0; exact ⟨hcR, hB⟩,
      fun ⟨hcR, hB⟩ => ⟨hcR, by rw [hBig_pair c hB]; simp⟩⟩
  obtain ⟨c₁, hc1RB⟩ := hRB_ne
  have hRB_ge2 : 2 ≤ (dc.R ∩ Big).card := by have := hRB_z_le c₁ hc1RB; omega
  obtain ⟨c₂, hc2RB, hne12⟩ := exists_mem_ne (by omega : 1 < (dc.R ∩ Big).card) c₁
  have h1 := hRB_z_le c₁ hc1RB; have h2 := hRB_z_le c₂ hc2RB
  have hRB_le2 : (dc.R ∩ Big).card ≤ 2 := (card_le_card inter_subset_right).trans (le_of_eq hBig_eq2)
  have hp12 := dc.pair_lb hzP (dc.R_sub_H (mem_inter.mp hc1RB).1) (dc.R_sub_H (mem_inter.mp hc2RB).1) hne12.symm
    (dc.ctx.not_mem_S_of_mem_A (by rw [hBig_pair c₁ (mem_inter.mp hc1RB).2]; simp))
    (dc.ctx.not_mem_S_of_mem_A (by rw [hBig_pair c₂ (mem_inter.mp hc2RB).2]; simp))
  omega

/-- Step 3c: No `c₀ ∈ R` has `|A c₀| = 3` when `K = 2`. -/
private lemma no_Ac3_K2 {c₀ : Fin 6} (hc0R : c₀ ∈ dc.R) (hAc0_3 : (dc.ctx.A c₀).card = 3) (hK2 : dc.K = 2) : False := by
  have hc0H := dc.R_sub_H hc0R; have hp0 := dc.Ac3_props hc0R hAc0_3
  have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := dc.hs_c5 (card_pos.mp (by dsimp only [K] at hK2; omega))
  have hs_notA0 : dc.ctx.s ∉ dc.ctx.A c₀ := dc.Ac3_s_not_mem_of_S5 hc0R hAc0_3 hs5
  have hA0_eq : dc.ctx.A c₀ = dc.ctx.P.erase dc.ctx.s := eq_of_subset_of_card_le
    (fun v hv => mem_erase.mpr ⟨fun h => hs_notA0 (h ▸ hv), dc.ctx.hAsub c₀ hv⟩)
    (by rw [card_erase_of_mem dc.ctx.hsP, dc.hP4, hAc0_3])
  have hpos_v0 : 0 < ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s).card := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)]; change 0 < dc.K - 1; omega
  obtain ⟨v0, hv0m⟩ := card_pos.mp hpos_v0
  have hv0_ne_s := (mem_erase.mp hv0m).1
  have hv0P := (mem_inter.mp (mem_of_mem_erase hv0m)).1
  have hv05 := (mem_inter.mp (mem_of_mem_erase hv0m)).2
  have hv0A0 : v0 ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hv0_ne_s, hv0P⟩
  have hall_pos : ∀ c' ∈ dc.H, 1 ≤ (dc.ctx.A c').card := fun c' hc'H => dc.Ac3_no0_of_S5 hc0R hAc0_3 hv0A0 hv05 hc'H
  have hs_deg2 : dc.degH dc.ctx.s = 2 := by
    have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
    have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
    dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; omega
  have hex_u : ∃ u ∈ dc.ctx.A c₀, u ∉ dc.H3 := by
    by_contra hall; push Not at hall; have := (card_le_card hall).trans dc.H3_le2; omega
  obtain ⟨u, huA0, hu_notH3⟩ := hex_u
  have huP := dc.ctx.hAsub c₀ huA0
  let Big := (dc.H.erase c₀).filter fun c' => 2 ≤ (dc.ctx.A c').card
  let Sm := (dc.H.erase c₀) \ Big
  have hSm_eq1 : ∀ c' ∈ Sm, (dc.ctx.A c').card = 1 := fun c' hc' => by
    have h1 := hall_pos c' (mem_of_mem_erase (mem_sdiff.mp hc').1)
    have hlt : ¬ 2 ≤ (dc.ctx.A c').card := fun h => (mem_sdiff.mp hc').2 (mem_filter.mpr ⟨(mem_sdiff.mp hc').1, h⟩)
    omega
  have hFu_sub_Big : dc.F u ⊆ Big := fun c' hc' => mem_filter.mpr
    ⟨mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ huA0), (mem_filter.mp hc').1⟩, hp0.2.1 u huA0 hu_notH3 c' hc'⟩
  have hBig_ge2 : 2 ≤ Big.card := ((dc.F_ge huP).2.1 hu_notH3).trans (card_le_card hFu_sub_Big)
  have hpart := sum_sdiff (show Big ⊆ dc.H.erase c₀ from filter_subset _ _) (f := fun x => (dc.ctx.A x).card)
  change ∑ x ∈ Sm, (dc.ctx.A x).card + ∑ x ∈ Big, (dc.ctx.A x).card = _ at hpart
  have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hc0H
  have hBig_sum_ge : 2 * Big.card ≤ ∑ c' ∈ Big, (dc.ctx.A c').card := by
    calc 2 * Big.card = ∑ _c' ∈ Big, 2 := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun c' hc' => (mem_filter.mp hc').2
  have hSm_sum : ∑ c' ∈ Sm, (dc.ctx.A c').card = Sm.card := by
    rw [sum_congr rfl hSm_eq1, sum_const, smul_eq_mul, mul_one]
  have hcard_sum : Sm.card + Big.card = 4 := by
    rw [card_sdiff_add_card_eq_card (show Big ⊆ dc.H.erase c₀ from filter_subset _ _), card_erase_of_mem hc0H, dc.H_card]
  have hsum_er_le6 : ∑ c' ∈ dc.H.erase c₀, (dc.ctx.A c').card ≤ 6 := by have := dc.sum_H_le; omega
  have hBig_eq2 : Big.card = 2 := by omega
  have hSm_eq2 : Sm.card = 2 := by omega
  have hBig_all2 : ∀ c' ∈ Big, (dc.ctx.A c').card = 2 := fun c' hc' => by
    have h2 := (mem_filter.mp hc').2
    have hoth : 2 ≤ ∑ x ∈ Big.erase c', (dc.ctx.A x).card := by
      calc 2 = ∑ _x ∈ Big.erase c', 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc', hBig_eq2]
        _ ≤ _ := sum_le_sum fun x hx => (mem_filter.mp (mem_of_mem_erase hx)).2
    have := add_sum_erase Big (fun x => (dc.ctx.A x).card) hc'; omega
  have hv0_in_Sm : ∃ c3 ∈ Sm, v0 ∈ dc.ctx.A c3 := by
    by_contra hall; push Not at hall
    have hsub : Sm ⊆ (dc.F v0).filter fun c' => (dc.ctx.A c').card ≤ 1 := fun c' hc' => by
      have hc'H := mem_of_mem_erase (mem_sdiff.mp hc').1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc'H,
        (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c' (mem_erase.mp hc'H).1, hall c' hc'⟩, by rw [hSm_eq1 c' hc']⟩
    have := (card_le_card hsub).trans (hp0.2.2 v0 hv0A0); omega
  obtain ⟨c3, hc3Sm, hv0A3⟩ := hv0_in_Sm
  obtain ⟨c4, hc4Sm, hc4ne3⟩ := exists_mem_ne (by omega : 1 < Sm.card) c3
  have hc3H := mem_of_mem_erase (mem_sdiff.mp hc3Sm).1
  have hc4H := mem_of_mem_erase (mem_sdiff.mp hc4Sm).1
  have hAc3_eq : dc.ctx.A c3 = {v0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv0A3) (by rw [hSm_eq1 c3 hc3Sm, card_singleton])).symm
  by_cases hv0A4 : v0 ∈ dc.ctx.A c4
  · have hAc4_eq : dc.ctx.A c4 = {v0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv0A4) (by rw [hSm_eq1 c4 hc4Sm, card_singleton])).symm
    have hv0_notBig : ∀ c' ∈ Big, v0 ∉ dc.ctx.A c' := fun c' hc' hv0A' => by
      have hsub : ({c₀, c3, c4, c'} : Finset (Fin 6)) ⊆ dc.H.filter fun x => v0 ∈ dc.ctx.A x :=
        insert_subset (mem_filter.mpr ⟨hc0H, hv0A0⟩)
          (insert_subset (mem_filter.mpr ⟨hc3H, hv0A3⟩)
            (insert_subset (mem_filter.mpr ⟨hc4H, hv0A4⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hc').1, hv0A'⟩))))
      have hne03 : c₀ ≠ c3 := (mem_erase.mp (mem_sdiff.mp hc3Sm).1).1.symm
      have hne04 : c₀ ≠ c4 := (mem_erase.mp (mem_sdiff.mp hc4Sm).1).1.symm
      have hne0' : c₀ ≠ c' := (mem_erase.mp (mem_filter.mp hc').1).1.symm
      have hne3' : c3 ≠ c' := fun h => (mem_sdiff.mp hc3Sm).2 (h ▸ hc')
      have hne4' : c4 ≠ c' := fun h => (mem_sdiff.mp hc4Sm).2 (h ▸ hc')
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne03, hne04, hne0']),
        card_insert_of_notMem (by simp [hc4ne3.symm, hne3']), card_pair hne4'] at hle
      have := (dc.degH_le3 hv0P).1; change 4 ≤ dc.degH v0 at hle; omega
    have hFu_eq : dc.F u = Big := eq_of_subset_of_card_le hFu_sub_Big (by have := (dc.F_ge huP).2.1 hu_notH3; omega)
    have huv0 : u ≠ v0 := fun h => hu_notH3 (mem_filter.mpr ⟨huP,
      (dc.degH_le3 huP).2.mpr ⟨fun h' => hs_notA0 (h' ▸ huA0), Or.inl (h ▸ hv05)⟩⟩)
    have hx_card : (((dc.ctx.A c₀).erase v0).erase u).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv0, huA0⟩), card_erase_of_mem hv0A0, hAc0_3]
    obtain ⟨x, hxEq⟩ := card_eq_one.mp hx_card
    have hxm : x ∈ ((dc.ctx.A c₀).erase v0).erase u := by rw [hxEq]; exact mem_singleton_self x
    have hxu := (mem_erase.mp hxm).1; have hxv0 := (mem_erase.mp (mem_of_mem_erase hxm)).1
    have hxA0 := mem_of_mem_erase (mem_of_mem_erase hxm); have hxP := dc.ctx.hAsub c₀ hxA0
    have hxs : x ≠ dc.ctx.s := fun h => hs_notA0 (h ▸ hxA0)
    have hBig_sx : ∀ c' ∈ Big, dc.ctx.A c' = {dc.ctx.s, x} := fun c' hc' => by
      have hsub : dc.ctx.A c' ⊆ {dc.ctx.s, x} := fun y hy => by
        have hyP := dc.ctx.hAsub c' hy
        have hyne_v0 : y ≠ v0 := fun h => hv0_notBig c' hc' (h ▸ hy)
        have hyne_u : y ≠ u := fun h => (mem_filter.mp (hFu_eq.symm ▸ hc')).2.2 (h ▸ hy)
        by_cases hys : y = dc.ctx.s
        · exact mem_insert.mpr (Or.inl hys)
        · have hyA0 : y ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hys, hyP⟩
          have hym : y ∈ ((dc.ctx.A c₀).erase v0).erase u := mem_erase.mpr ⟨hyne_u, mem_erase.mpr ⟨hyne_v0, hyA0⟩⟩
          rw [hxEq, mem_singleton] at hym; exact mem_insert_of_mem (mem_singleton.mpr hym)
      exact eq_of_subset_of_card_le hsub (by rw [card_pair hxs.symm, hBig_all2 c' hc'])
    have hx5 : x ∉ dc.ctx.S 5 := fun hx5' => by
      have hle := card_le_card (show ({dc.ctx.s, v0, x} : Block13) ⊆ dc.ctx.P ∩ dc.ctx.S 5 from
        insert_subset (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)
          (insert_subset (mem_inter.mpr ⟨hv0P, hv05⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxP, hx5'⟩))))
      rw [card_insert_of_notMem (by simp [hv0_ne_s.symm, hxs.symm]), card_pair hxv0.symm] at hle
      change 3 ≤ dc.K at hle; omega
    have hx_deg3 : dc.degH x = 3 := by
      have hsub : insert c₀ Big ⊆ dc.H.filter fun c' => x ∈ dc.ctx.A c' :=
        insert_subset (mem_filter.mpr ⟨hc0H, hxA0⟩)
          (fun c' hc' => mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hc').1, by rw [hBig_sx c' hc']; simp⟩)
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl), hBig_eq2] at hle
      exact le_antisymm (dc.degH_le3 hxP).1 hle
    have hx10 : dc.ctx.d2 x = 10 := by
      rcases ((dc.degH_le3 hxP).2.mp hx_deg3).2 with h5 | h10; exact absurd h5 hx5; exact h10
    have hex_xF : ∃ c' ∈ Sm, x ∉ dc.ctx.S c' := by
      by_contra hallS; push Not at hallS
      have hsub : Sm ⊆ dc.H.filter fun c' => x ∈ dc.ctx.S c' :=
        fun c' hc' => mem_filter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hc').1, hallS c' hc'⟩
      have hinSx := dc.inSH_eq hxP; rw [if_neg hx5] at hinSx
      rcases dc.ctx.P_bounds.2.2.1 x hxP with ⟨_, _, h12⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
      · exact absurd h12 (dc.Pprof.2.2.1 x hxP)
      · have := card_le_card hsub; omega
      · omega
      · omega
    obtain ⟨cx, hcxSm, hxScx⟩ := hex_xF
    have hcxH := mem_of_mem_erase (mem_sdiff.mp hcxSm).1
    have hx_notAcx : x ∉ dc.ctx.A cx := fun h => by
      have hSm_pair : Sm = {c3, c4} := (eq_of_subset_of_card_le
        (insert_subset hc3Sm (singleton_subset_iff.mpr hc4Sm)) (by rw [card_pair hc4ne3.symm, hSm_eq2])).symm
      rw [hSm_pair] at hcxSm; rcases mem_insert.mp hcxSm with rfl | h4
      · rw [hAc3_eq, mem_singleton] at h; exact hxv0 h
      · rw [mem_singleton.mp h4, hAc4_eq, mem_singleton] at h; exact hxv0 h
    have hcxFx : cx ∈ dc.F x := mem_filter.mpr ⟨hcxH, hxScx, hx_notAcx⟩
    have hx_av4 := (dc.sw_cor hxP hc0H hcxFx hxA0).2.1 (by rw [hSm_eq1 cx hcxSm]; omega)
    have hx_degR3 : dc.ctx.degR dc.R x = 3 := by have := hp0.1 x hxA0; have := dc.degR_le_degH x; omega
    have hBig_subR : Big ⊆ dc.R := by
      have hsub : dc.R.filter (fun c' => x ∈ dc.ctx.A c') ⊆ dc.H.filter (fun c' => x ∈ dc.ctx.A c') :=
        fun c' hc' => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc').1, (mem_filter.mp hc').2⟩
      have heq := eq_of_subset_of_card_le hsub (by change dc.degH x ≤ dc.ctx.degR dc.R x; omega)
      intro c' hc'; exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hc').1,
        by rw [hBig_sx c' hc']; simp⟩)).1
    obtain ⟨c₁, hc1B⟩ := card_pos.mp (by omega : 0 < Big.card)
    obtain ⟨c₂, hc2B, hne12⟩ := exists_mem_ne (by omega : 1 < Big.card) c₁
    have hs_av_le2 : ∀ c' ∈ Big, dc.ctx.avail dc.ctx.s c' ≤ 2 := fun c' hc' => by
      have hc'R := hBig_subR hc'; have hc'H := dc.R_sub_H hc'R
      have hxA' : x ∈ dc.ctx.A c' := by rw [hBig_sx c' hc']; simp
      have hsA' : dc.ctx.s ∈ dc.ctx.A c' := by rw [hBig_sx c' hc']; simp
      have hAc'2 : (dc.ctx.A c').card = 2 := by rw [hBig_sx c' hc', card_pair hxs.symm]
      have hx_av3 : 3 ≤ dc.ctx.avail x c' := by
        by_contra hlt3; push Not at hlt3
        have hge3 := (dc.sw_cor hxP hc'H hcxFx hxA').2.2.2.2.2.1 (by omega)
        rw [hSm_eq1 cx hcxSm] at hge3; omega
      have hs_av2 : 2 ≤ dc.ctx.avail dc.ctx.s c' := by
        by_contra hlt2; push Not at hlt2
        have hc3Fs : c3 ∈ dc.F dc.ctx.s := mem_filter.mpr ⟨hc3H,
          (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c3 (mem_erase.mp hc3H).1,
          fun h => by rw [hAc3_eq, mem_singleton] at h; exact hv0_ne_s h.symm⟩
        have hge4 := (dc.sw_cor dc.ctx.hsP hc'H hc3Fs hsA').2.2.2.2.2.2
          (by have := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1; omega)
        rw [hSm_eq1 c3 hc3Sm] at hge4; omega
      obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hc'R (dc.hstuck c' hc'R)
      set Bc := (dc.ctx.A c').filter fun y => dc.ctx.avail y c' + 1 ≤ dc.ctx.degR dc.R y + b
      have hb_le1 : b ≤ 1 := by have := (card_le_card (show Bc ⊆ dc.ctx.A c' from filter_subset _ _)).trans (le_of_eq hAc'2); omega
      have hb_ne0 : b ≠ 0 := by
        intro hb0; subst hb0
        obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Bc.card)
        have hyA := (mem_filter.mp hy).1; have hle := (mem_filter.mp hy).2
        rw [hBig_sx c' hc'] at hyA; simp only [mem_insert, mem_singleton] at hyA
        rcases hyA with h | h
        · rw [h] at hle; have := dc.degR_le_degH dc.ctx.s; omega
        · rw [h] at hle; have := dc.degR_le_degH x; omega
      have hb1 : b = 1 := by omega
      subst hb1
      have hBc_eq : Bc = dc.ctx.A c' := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hsle := (mem_filter.mp (hBc_eq.symm ▸ hsA')).2
      have := dc.degR_le_degH dc.ctx.s; omega
    have h1 := hs_av_le2 c₁ hc1B; have h2 := hs_av_le2 c₂ hc2B
    have hp12 := dc.pair_lb dc.ctx.hsP (dc.R_sub_H (hBig_subR hc1B)) (dc.R_sub_H (hBig_subR hc2B)) hne12.symm
      (dc.ctx.not_mem_S_of_mem_A (by rw [hBig_sx c₁ hc1B]; simp))
      (dc.ctx.not_mem_S_of_mem_A (by rw [hBig_sx c₂ hc2B]; simp))
    have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1; omega
  · have hc4Fv0 : c4 ∈ dc.F v0 := mem_filter.mpr ⟨hc4H,
      (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, hv0A4⟩
    have hv09 := (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.1
    have hav4 := (dc.sw_cor hv0P hc0H hc4Fv0 hv0A0).2.1 (by rw [hSm_eq1 c4 hc4Sm]; omega)
    have hv0_degR3 : dc.ctx.degR dc.R v0 = 3 := by have := hp0.1 v0 hv0A0; have := dc.degR_le_degH v0; have := (dc.degH_le3 hv0P).1; omega
    have hc3R : c3 ∈ dc.R := by
      have hsub : dc.R.filter (fun c' => v0 ∈ dc.ctx.A c') ⊆ dc.H.filter (fun c' => v0 ∈ dc.ctx.A c') :=
        fun c' hc' => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc').1, (mem_filter.mp hc').2⟩
      have heq := eq_of_subset_of_card_le hsub (by have := (dc.degH_le3 hv0P).1; change dc.degH v0 ≤ dc.ctx.degR dc.R v0; omega)
      exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hc3H, hv0A3⟩)).1
    obtain ⟨b3, hb3_lt⟩ := dc.ctx.stuck_witness hc3R (dc.hstuck c3 hc3R)
    set B3 := (dc.ctx.A c3).filter fun y => dc.ctx.avail y c3 + 1 ≤ dc.ctx.degR dc.R y + b3
    have hb3_0 : b3 = 0 := by have := (card_le_card (show B3 ⊆ dc.ctx.A c3 from filter_subset _ _)).trans (le_of_eq (hSm_eq1 c3 hc3Sm)); omega
    subst hb3_0
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < B3.card)
    have hyA := (mem_filter.mp hy).1; rw [hAc3_eq, mem_singleton] at hyA
    have hv0_av3_le2 : dc.ctx.avail v0 c3 ≤ 2 := by have := (mem_filter.mp hy).2; rw [hyA] at this; omega
    have hp34 := dc.pair_lb hv0P hc3H hc4H hc4ne3.symm (dc.ctx.not_mem_S_of_mem_A hv0A3) (mem_filter.mp hc4Fv0).2.1
    have hsw := (dc.swapH hv0P hc0H hc4Fv0 hv0A0).2 (by omega)
    rw [hAc0_3, hSm_eq1 c4 hc4Sm] at hsw; have := hp0.1 v0 hv0A0; omega

/-- Step 3d: No `c₀ ∈ R` has `|A c₀| = 3` when `K = 3`. -/
private lemma no_Ac3_K3 {c₀ : Fin 6} (hc0R : c₀ ∈ dc.R) (hAc0_3 : (dc.ctx.A c₀).card = 3) (hK3 : dc.K = 3) : False := by
  have hc0H := dc.R_sub_H hc0R; have hp0 := dc.Ac3_props hc0R hAc0_3
  have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := dc.hs_c5 (card_pos.mp (by dsimp only [K] at hK3; omega))
  have hs_notA0 : dc.ctx.s ∉ dc.ctx.A c₀ := dc.Ac3_s_not_mem_of_S5 hc0R hAc0_3 hs5
  have hA0_eq : dc.ctx.A c₀ = dc.ctx.P.erase dc.ctx.s := eq_of_subset_of_card_le
    (fun v hv => mem_erase.mpr ⟨fun h => hs_notA0 (h ▸ hv), dc.ctx.hAsub c₀ hv⟩)
    (by rw [card_erase_of_mem dc.ctx.hsP, dc.hP4, hAc0_3])
  have hS5_er2 : ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s).card = 2 := by
    rw [card_erase_of_mem (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)]; change dc.K - 1 = 2; omega
  obtain ⟨v0, hv0m, v1, hv1m, hv01⟩ := one_lt_card.mp (by omega : 1 < ((dc.ctx.P ∩ dc.ctx.S 5).erase dc.ctx.s).card)
  have hv0P := (mem_inter.mp (mem_of_mem_erase hv0m)).1; have hv05 := (mem_inter.mp (mem_of_mem_erase hv0m)).2
  have hv1P := (mem_inter.mp (mem_of_mem_erase hv1m)).1; have hv15 := (mem_inter.mp (mem_of_mem_erase hv1m)).2
  have hv0_ne_s := (mem_erase.mp hv0m).1; have hv1_ne_s := (mem_erase.mp hv1m).1
  have hv0A0 : v0 ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hv0_ne_s, hv0P⟩
  have hv1A0 : v1 ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hv1_ne_s, hv1P⟩
  have hv09 := (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.1
  have hv19 := (dc.S5p.1 v1 (mem_inter.mpr ⟨hv1P, hv15⟩)).2.2.1
  have hall_pos : ∀ c' ∈ dc.H, 1 ≤ (dc.ctx.A c').card := fun c' hc'H => dc.Ac3_no0_of_S5 hc0R hAc0_3 hv0A0 hv05 hc'H
  have hs_deg2 : dc.degH dc.ctx.s = 2 := by
    have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
    have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
    dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; omega
  have hex_u : ∃ u ∈ dc.ctx.A c₀, u ∉ dc.H3 := by
    by_contra hall; push Not at hall; have := (card_le_card hall).trans dc.H3_le2; omega
  obtain ⟨u, huA0, hu_notH3⟩ := hex_u
  have huP := dc.ctx.hAsub c₀ huA0
  have hu_ne0 : u ≠ v0 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, (dc.degH_le3 huP).2.mpr ⟨fun h' => hs_notA0 (h' ▸ huA0), Or.inl (h ▸ hv05)⟩⟩)
  have hu_ne1 : u ≠ v1 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, (dc.degH_le3 huP).2.mpr ⟨fun h' => hs_notA0 (h' ▸ huA0), Or.inl (h ▸ hv15)⟩⟩)
  have h3eq : ({v0, v1, u} : Block13) = dc.ctx.A c₀ := eq_of_subset_of_card_le
    (insert_subset hv0A0 (insert_subset hv1A0 (singleton_subset_iff.mpr huA0)))
    (by rw [hAc0_3, card_insert_of_notMem (by simp [hv01, hu_ne0.symm]), card_pair hu_ne1.symm])
  have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) hc0H
  have hsum_er_le7 : ∑ c' ∈ dc.H.erase c₀, (dc.ctx.A c').card ≤ 7 := by have := dc.sum_H_le; omega
  let Sm := (dc.H.erase c₀).filter fun c' => (dc.ctx.A c').card = 1
  have hSm_pos : 1 ≤ Sm.card := by
    by_contra h0; push Not at h0
    have hge8 : 8 ≤ ∑ c' ∈ dc.H.erase c₀, (dc.ctx.A c').card := by
      calc 8 = ∑ _c' ∈ dc.H.erase c₀, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc0H, dc.H_card]
        _ ≤ _ := sum_le_sum fun c' hc' => by
          have h1 := hall_pos c' (mem_of_mem_erase hc')
          have hne1 : (dc.ctx.A c').card ≠ 1 := fun h => by
            have : c' ∈ Sm := mem_filter.mpr ⟨hc', h⟩; have := card_pos.mpr ⟨c', this⟩; omega
          omega
    omega
  obtain ⟨c4, hc4Sm⟩ := card_pos.mp hSm_pos
  have hc4er := (mem_filter.mp hc4Sm).1; have hc4H := mem_of_mem_erase hc4er; have hc4_1 := (mem_filter.mp hc4Sm).2
  have hf0_ge4 : 4 ≤ dc.ctx.avail v0 c₀ ∧ 4 ≤ dc.ctx.avail v1 c₀ := by
    have heq := dc.S5p.2 v0 (mem_inter.mpr ⟨hv0P, hv05⟩) v1 (mem_inter.mpr ⟨hv1P, hv15⟩) c₀ (mem_erase.mp hc0H).1
    by_cases h04 : v0 ∈ dc.ctx.A c4
    · have h14 : v1 ∉ dc.ctx.A c4 := fun h => by
        have hle := card_le_card (insert_subset h04 (singleton_subset_iff.mpr h))
        rw [card_pair hv01] at hle; omega
      have hc4F : c4 ∈ dc.F v1 := mem_filter.mpr ⟨hc4H, (dc.S5p.1 v1 (mem_inter.mpr ⟨hv1P, hv15⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, h14⟩
      have := (dc.sw_cor hv1P hc0H hc4F hv1A0).2.1 (by omega); omega
    · have hc4F : c4 ∈ dc.F v0 := mem_filter.mpr ⟨hc4H, (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, h04⟩
      have := (dc.sw_cor hv0P hc0H hc4F hv0A0).2.1 (by omega); omega
  have hv0_degR3 : dc.ctx.degR dc.R v0 = 3 := by have := hp0.1 v0 hv0A0; have := dc.degR_le_degH v0; have := (dc.degH_le3 hv0P).1; omega
  have hv1_degR3 : dc.ctx.degR dc.R v1 = 3 := by have := hp0.1 v1 hv1A0; have := dc.degR_le_degH v1; have := (dc.degH_le3 hv1P).1; omega
  have hv0_subR : ∀ c' ∈ dc.H, v0 ∈ dc.ctx.A c' → c' ∈ dc.R := fun c' hc'H hvA' => by
    have hsub : dc.R.filter (fun x => v0 ∈ dc.ctx.A x) ⊆ dc.H.filter (fun x => v0 ∈ dc.ctx.A x) :=
      fun x hx => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have heq := eq_of_subset_of_card_le hsub (by have := (dc.degH_le3 hv0P).1; change dc.degH v0 ≤ dc.ctx.degR dc.R v0; omega)
    exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hc'H, hvA'⟩)).1
  have hv1_subR : ∀ c' ∈ dc.H, v1 ∈ dc.ctx.A c' → c' ∈ dc.R := fun c' hc'H hvA' => by
    have hsub : dc.R.filter (fun x => v1 ∈ dc.ctx.A x) ⊆ dc.H.filter (fun x => v1 ∈ dc.ctx.A x) :=
      fun x hx => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have heq := eq_of_subset_of_card_le hsub (by have := (dc.degH_le3 hv1P).1; change dc.degH v1 ≤ dc.ctx.degR dc.R v1; omega)
    exact (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hc'H, hvA'⟩)).1
  have hs_hit_le2 : ∀ c' ∈ dc.H, (dc.ctx.A c').card = 2 → dc.ctx.s ∈ dc.ctx.A c' →
      (v0 ∈ dc.ctx.A c' ∨ v1 ∈ dc.ctx.A c') → dc.ctx.avail v0 c' ≤ 2 := fun c' hc'H hAc'2 hsA' hhit' => by
    have hc'R : c' ∈ dc.R := by rcases hhit' with h0 | h1; exact hv0_subR c' hc'H h0; exact hv1_subR c' hc'H h1
    by_contra hge3; push Not at hge3
    obtain ⟨b', hb'_lt⟩ := dc.ctx.stuck_witness hc'R (dc.hstuck c' hc'R)
    set B' := (dc.ctx.A c').filter fun y => dc.ctx.avail y c' + 1 ≤ dc.ctx.degR dc.R y + b'
    have hb'_le1 : b' ≤ 1 := by have := (card_le_card (show B' ⊆ dc.ctx.A c' from filter_subset _ _)).trans (le_of_eq hAc'2); omega
    have hs_notB' : dc.ctx.s ∉ B' := fun h => by
      have hle := (mem_filter.mp h).2
      have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) v0 (mem_inter.mpr ⟨hv0P, hv05⟩) c' (mem_erase.mp hc'H).1
      have := dc.degR_le_degH dc.ctx.s; omega
    have hB'_le1 : B'.card ≤ 1 := by
      have hsub : B' ⊆ (dc.ctx.A c').erase dc.ctx.s := fun y hy => mem_erase.mpr ⟨fun h => hs_notB' (h ▸ hy), (mem_filter.mp hy).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsA', hAc'2])
    have hb'_0 : b' = 0 := by omega
    subst hb'_0
    obtain ⟨y, hyB'⟩ := card_pos.mp (by omega : 0 < B'.card)
    have hyA' := (mem_filter.mp hyB').1; have hyle := (mem_filter.mp hyB').2
    have hys : y ≠ dc.ctx.s := fun h => hs_notB' (h ▸ hyB')
    have hy_eq : y = v0 ∨ y = v1 := by
      rcases hhit' with h0 | h1
      · left; by_contra hne
        have hle := card_le_card (insert_subset hsA' (insert_subset h0 (singleton_subset_iff.mpr hyA')))
        rw [card_insert_of_notMem (by simp [hv0_ne_s.symm, hys.symm]), card_pair (Ne.symm hne)] at hle; omega
      · right; by_contra hne
        have hle := card_le_card (insert_subset hsA' (insert_subset h1 (singleton_subset_iff.mpr hyA')))
        rw [card_insert_of_notMem (by simp [hv1_ne_s.symm, hys.symm]), card_pair (Ne.symm hne)] at hle; omega
    rcases hy_eq with h | h
    · rw [h] at hyle; omega
    · rw [h] at hyle; have heq := dc.S5p.2 v1 (mem_inter.mpr ⟨hv1P, hv15⟩) v0 (mem_inter.mpr ⟨hv0P, hv05⟩) c' (mem_erase.mp hc'H).1; omega
  by_cases hSm_hit : ∃ c3 ∈ Sm, v0 ∈ dc.ctx.A c3 ∨ v1 ∈ dc.ctx.A c3
  · obtain ⟨c3, hc3Sm, hhit⟩ := hSm_hit
    have hc3er := (mem_filter.mp hc3Sm).1; have hc3H := mem_of_mem_erase hc3er; have hc3_1 := (mem_filter.mp hc3Sm).2
    have hf3_le2 : dc.ctx.avail v0 c3 ≤ 2 := by
      have hfc3 : ∀ v ∈ ({v0, v1} : Block13), v ∈ dc.ctx.A c3 → dc.ctx.avail v0 c3 ≤ 2 := fun v hv hvA3 => by
        have hc3R : c3 ∈ dc.R := by
          rcases mem_insert.mp hv with rfl | h1; exact hv0_subR c3 hc3H hvA3
          rw [mem_singleton.mp h1] at hvA3; exact hv1_subR c3 hc3H hvA3
        have hAc3_eq : dc.ctx.A c3 = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvA3) (by rw [hc3_1, card_singleton])).symm
        obtain ⟨b3, hb3_lt⟩ := dc.ctx.stuck_witness hc3R (dc.hstuck c3 hc3R)
        set B3 := (dc.ctx.A c3).filter fun y => dc.ctx.avail y c3 + 1 ≤ dc.ctx.degR dc.R y + b3
        have hb3_0 : b3 = 0 := by have := (card_le_card (show B3 ⊆ dc.ctx.A c3 from filter_subset _ _)).trans (le_of_eq hc3_1); omega
        subst hb3_0
        obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < B3.card)
        have hyA := (mem_filter.mp hy).1; rw [hAc3_eq, mem_singleton] at hyA
        have hle := (mem_filter.mp hy).2; rw [hyA] at hle
        rcases mem_insert.mp hv with h0 | h1
        · rw [h0] at hle; omega
        · rw [mem_singleton.mp h1] at hle
          have heq := dc.S5p.2 v0 (mem_inter.mpr ⟨hv0P, hv05⟩) v1 (mem_inter.mpr ⟨hv1P, hv15⟩) c3 (mem_erase.mp hc3H).1; omega
      rcases hhit with h0 | h1; exact hfc3 v0 (by simp) h0; exact hfc3 v1 (by simp) h1
    have hf_ge3 : ∀ c' ∈ dc.H, c' ≠ c3 → 3 ≤ dc.ctx.avail v0 c' := fun c' hc'H hne => by
      have hp3 := dc.pair_lb hv0P hc3H hc'H hne.symm
        ((dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c3 (mem_erase.mp hc3H).1)
        ((dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c' (mem_erase.mp hc'H).1)
      omega
    have hSm_eq : Sm = {c3} := by
      by_contra hne_s
      have hgt1 : 1 < Sm.card := by
        by_contra hle1; exact hne_s ((eq_of_subset_of_card_le (singleton_subset_iff.mpr hc3Sm) (by rw [card_singleton]; omega)).symm)
      obtain ⟨c', hc'Sm, hc'ne3⟩ := exists_mem_ne hgt1 c3
      have hc'H := mem_of_mem_erase (mem_filter.mp hc'Sm).1; have hc'_1 := (mem_filter.mp hc'Sm).2
      have hf'3 := hf_ge3 c' hc'H hc'ne3
      by_cases h0' : v0 ∈ dc.ctx.A c'
      · have h1' : v1 ∉ dc.ctx.A c' := fun h => by
          have hle := card_le_card (insert_subset h0' (singleton_subset_iff.mpr h))
          rw [card_pair hv01] at hle; omega
        have hc'F : c' ∈ dc.F v1 := mem_filter.mpr ⟨hc'H, (dc.S5p.1 v1 (mem_inter.mpr ⟨hv1P, hv15⟩)).2.2.2 c' (mem_erase.mp hc'H).1, h1'⟩
        have heq' := dc.S5p.2 v0 (mem_inter.mpr ⟨hv0P, hv05⟩) v1 (mem_inter.mpr ⟨hv1P, hv15⟩) c' (mem_erase.mp hc'H).1
        have hsw := (dc.swapH hv1P hc0H hc'F hv1A0).2 (by omega)
        rw [hAc0_3, hc'_1] at hsw; have := hp0.1 v1 hv1A0; omega
      · have hc'F : c' ∈ dc.F v0 := mem_filter.mpr ⟨hc'H, (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c' (mem_erase.mp hc'H).1, h0'⟩
        have hsw := (dc.swapH hv0P hc0H hc'F hv0A0).2 (by omega)
        rw [hAc0_3, hc'_1] at hsw; have := hp0.1 v0 hv0A0; omega
    let T := (dc.H.erase c₀).erase c3
    have hTcard : T.card = 3 := by rw [card_erase_of_mem hc3er, card_erase_of_mem hc0H, dc.H_card]
    have hT_all2 : ∀ c' ∈ T, (dc.ctx.A c').card = 2 := fun c' hc'T => by
      have hge2 : ∀ x ∈ T, 2 ≤ (dc.ctx.A x).card := fun x hx => by
        have h1 := hall_pos x (mem_of_mem_erase (mem_of_mem_erase hx))
        have hne1 : (dc.ctx.A x).card ≠ 1 := fun h => by
          have hxSm : x ∈ Sm := mem_filter.mpr ⟨mem_of_mem_erase hx, h⟩
          rw [hSm_eq, mem_singleton] at hxSm; exact (mem_erase.mp hx).1 hxSm
        omega
      have hsumT : ∑ x ∈ T, (dc.ctx.A x).card ≤ 6 := by
        have := add_sum_erase (dc.H.erase c₀) (fun x => (dc.ctx.A x).card) hc3er
        change (dc.ctx.A c3).card + ∑ x ∈ T, (dc.ctx.A x).card = _ at this; omega
      have hoth : 4 ≤ ∑ x ∈ T.erase c', (dc.ctx.A x).card := by
        calc 4 = ∑ _x ∈ T.erase c', 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc'T, hTcard]
          _ ≤ _ := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
      have := add_sum_erase T (fun x => (dc.ctx.A x).card) hc'T; have := hge2 c' hc'T; omega
    have hs_notA3 : dc.ctx.s ∉ dc.ctx.A c3 := fun hs3 => by
      rcases hhit with h0 | h1
      · have hle := card_le_card (insert_subset h0 (singleton_subset_iff.mpr hs3)); rw [card_pair hv0_ne_s] at hle; omega
      · have hle := card_le_card (insert_subset h1 (singleton_subset_iff.mpr hs3)); rw [card_pair hv1_ne_s] at hle; omega
    have hTs_card : (T.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').card = 2 := by
      have heq : T.filter (fun c' => dc.ctx.s ∈ dc.ctx.A c') = dc.H.filter (fun c' => dc.ctx.s ∈ dc.ctx.A c') := by
        ext c'; simp only [T, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, _, hH⟩, hsA⟩ => ⟨hH, hsA⟩, fun ⟨hH, hsA⟩ => ⟨⟨fun h => hs_notA3 (h ▸ hsA), fun h => hs_notA0 (h ▸ hsA), hH⟩, hsA⟩⟩
      rw [heq]; exact hs_deg2
    have hex_c1 : ∃ c1 ∈ T, dc.ctx.s ∈ dc.ctx.A c1 ∧ (v0 ∈ dc.ctx.A c1 ∨ v1 ∈ dc.ctx.A c1) := by
      by_contra hall; push Not at hall
      have hT_nos : (T \ T.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').card = 1 := by
        rw [card_sdiff_of_subset (filter_subset _ _), hTcard, hTs_card]
      have h2inT : ∃ v ∈ ({v0, v1} : Block13), (T.filter fun c' => v ∈ dc.ctx.A c').card = 2 := by
        rcases hhit with h0 | h1
        · refine ⟨v1, by simp, ?_⟩
          have h1not3 : v1 ∉ dc.ctx.A c3 := fun h => by
            have hle := card_le_card (insert_subset h0 (singleton_subset_iff.mpr h)); rw [card_pair hv01] at hle; omega
          have heq : T.filter (fun c' => v1 ∈ dc.ctx.A c') = (dc.H.filter fun c' => v1 ∈ dc.ctx.A c').erase c₀ := by
            ext c'; simp only [T, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hne0, hH⟩, hvA⟩ => ⟨hne0, hH, hvA⟩, fun ⟨hne0, hH, hvA⟩ => ⟨⟨fun h => h1not3 (h ▸ hvA), hne0, hH⟩, hvA⟩⟩
          rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hc0H, hv1A0⟩)]
          have h3 := (dc.degH_le3 hv1P).2.mpr ⟨hv1_ne_s, Or.inl hv15⟩; dsimp only [degH] at h3; omega
        · refine ⟨v0, by simp, ?_⟩
          have h0not3 : v0 ∉ dc.ctx.A c3 := fun h => by
            have hle := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h)); rw [card_pair hv01.symm] at hle; omega
          have heq : T.filter (fun c' => v0 ∈ dc.ctx.A c') = (dc.H.filter fun c' => v0 ∈ dc.ctx.A c').erase c₀ := by
            ext c'; simp only [T, mem_filter, mem_erase]
            exact ⟨fun ⟨⟨_, hne0, hH⟩, hvA⟩ => ⟨hne0, hH, hvA⟩, fun ⟨hne0, hH, hvA⟩ => ⟨⟨fun h => h0not3 (h ▸ hvA), hne0, hH⟩, hvA⟩⟩
          rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hc0H, hv0A0⟩)]
          have h3 := (dc.degH_le3 hv0P).2.mpr ⟨hv0_ne_s, Or.inl hv05⟩; dsimp only [degH] at h3; omega
      obtain ⟨v, hv, hv2T⟩ := h2inT
      have hsub : T.filter (fun c' => v ∈ dc.ctx.A c') ⊆ T \ T.filter (fun c' => dc.ctx.s ∈ dc.ctx.A c') := fun c' hc' =>
        mem_sdiff.mpr ⟨(mem_filter.mp hc').1, fun hs' => by
          have hno := hall c' (mem_filter.mp hc').1 (mem_filter.mp hs').2
          rcases mem_insert.mp hv with h0 | h1
          · rw [h0] at hc'; exact hno.1 (mem_filter.mp hc').2
          · rw [mem_singleton.mp h1] at hc'; exact hno.2 (mem_filter.mp hc').2⟩
      have := card_le_card hsub; omega
    obtain ⟨c1, hc1T, hsA1, hhit1⟩ := hex_c1
    have hc1H := mem_of_mem_erase (mem_of_mem_erase hc1T)
    have hf1_2 := hs_hit_le2 c1 hc1H (hT_all2 c1 hc1T) hsA1 hhit1
    have hf1_3 := hf_ge3 c1 hc1H (mem_erase.mp hc1T).1; omega
  · push Not at hSm_hit
    have hSm_le1 : Sm.card ≤ 1 := by
      have hsub : Sm ⊆ (dc.F v0).filter fun c' => (dc.ctx.A c').card ≤ 1 := fun c' hc' => by
        have hc'H := mem_of_mem_erase (mem_filter.mp hc').1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hc'H, (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c' (mem_erase.mp hc'H).1,
          (hSm_hit c' hc').1⟩, by rw [(mem_filter.mp hc').2]⟩
      exact (card_le_card hsub).trans (hp0.2.2 v0 hv0A0)
    have hSm_eq : Sm = {c4} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc4Sm) (by rw [card_singleton]; omega)).symm
    let T := (dc.H.erase c₀).erase c4
    have hTcard : T.card = 3 := by rw [card_erase_of_mem hc4er, card_erase_of_mem hc0H, dc.H_card]
    have hT_all2 : ∀ c' ∈ T, (dc.ctx.A c').card = 2 := fun c' hc'T => by
      have hge2 : ∀ x ∈ T, 2 ≤ (dc.ctx.A x).card := fun x hx => by
        have h1 := hall_pos x (mem_of_mem_erase (mem_of_mem_erase hx))
        have hne1 : (dc.ctx.A x).card ≠ 1 := fun h => by
          have hxSm : x ∈ Sm := mem_filter.mpr ⟨mem_of_mem_erase hx, h⟩
          rw [hSm_eq, mem_singleton] at hxSm; exact (mem_erase.mp hx).1 hxSm
        omega
      have hsumT : ∑ x ∈ T, (dc.ctx.A x).card ≤ 6 := by
        have := add_sum_erase (dc.H.erase c₀) (fun x => (dc.ctx.A x).card) hc4er
        change (dc.ctx.A c4).card + ∑ x ∈ T, (dc.ctx.A x).card = _ at this; omega
      have hoth : 4 ≤ ∑ x ∈ T.erase c', (dc.ctx.A x).card := by
        calc 4 = ∑ _x ∈ T.erase c', 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc'T, hTcard]
          _ ≤ _ := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
      have := add_sum_erase T (fun x => (dc.ctx.A x).card) hc'T; have := hge2 c' hc'T; omega
    by_cases hsA4 : dc.ctx.s ∈ dc.ctx.A c4
    · have hT_s1 : (T.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').card = 1 := by
        have heq : T.filter (fun c' => dc.ctx.s ∈ dc.ctx.A c') = (dc.H.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').erase c4 := by
          ext c'; simp only [T, mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne4, _, hH⟩, hsA⟩ => ⟨hne4, hH, hsA⟩, fun ⟨hne4, hH, hsA⟩ => ⟨⟨hne4, fun h => hs_notA0 (h ▸ hsA), hH⟩, hsA⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hc4H, hsA4⟩)]; dsimp only [degH] at hs_deg2; omega
      obtain ⟨c1, hc1sEq⟩ := card_eq_one.mp hT_s1
      have hc1sm : c1 ∈ T.filter fun c' => dc.ctx.s ∈ dc.ctx.A c' := by rw [hc1sEq]; exact mem_singleton_self c1
      have hc1T := (mem_filter.mp hc1sm).1; have hsA1 := (mem_filter.mp hc1sm).2
      have hc1H := mem_of_mem_erase (mem_of_mem_erase hc1T); have hc1ne4 := (mem_erase.mp hc1T).1
      have hc4Fv0 : c4 ∈ dc.F v0 := mem_filter.mpr ⟨hc4H,
        (dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c4 (mem_erase.mp hc4H).1, (hSm_hit c4 hc4Sm).1⟩
      have hf4_le2 : dc.ctx.avail v0 c4 ≤ 2 := by
        by_contra hge3; push Not at hge3
        have hsw := (dc.swapH hv0P hc0H hc4Fv0 hv0A0).2 (by omega)
        rw [hAc0_3, hc4_1] at hsw; have := hp0.1 v0 hv0A0; omega
      have hf1_ge3 : 3 ≤ dc.ctx.avail v0 c1 := by
        have hp14 := dc.pair_lb hv0P hc1H hc4H hc1ne4
          ((dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c1 (mem_erase.mp hc1H).1)
          ((dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c4 (mem_erase.mp hc4H).1)
        omega
      have hno_hit1 : v0 ∉ dc.ctx.A c1 ∧ v1 ∉ dc.ctx.A c1 := by
        constructor
        · intro h0; have := hs_hit_le2 c1 hc1H (hT_all2 c1 hc1T) hsA1 (Or.inl h0); omega
        · intro h1; have := hs_hit_le2 c1 hc1H (hT_all2 c1 hc1T) hsA1 (Or.inr h1); omega
      have hus : u ≠ dc.ctx.s := fun h => hs_notA0 (h ▸ huA0)
      have hAc1_su : dc.ctx.A c1 = {dc.ctx.s, u} := by
        have hsub : dc.ctx.A c1 ⊆ {dc.ctx.s, u} := fun y hy => by
          by_cases hys : y = dc.ctx.s; exact mem_insert.mpr (Or.inl hys)
          have hyA0 : y ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hys, dc.ctx.hAsub c1 hy⟩
          rw [← h3eq] at hyA0; simp only [mem_insert, mem_singleton] at hyA0
          rcases hyA0 with h | h | h
          · rw [h] at hy; exact absurd hy hno_hit1.1
          · rw [h] at hy; exact absurd hy hno_hit1.2
          · exact mem_insert_of_mem (mem_singleton.mpr h)
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hus.symm, hT_all2 c1 hc1T])
      have huA1 : u ∈ dc.ctx.A c1 := by rw [hAc1_su]; simp
      have hu_deg2 : dc.degH u = 2 := by
        have hne01 : c₀ ≠ c1 := (mem_erase.mp (mem_of_mem_erase hc1T)).1.symm
        have hle := card_le_card (show ({c₀, c1} : Finset (Fin 6)) ⊆ dc.H.filter fun c' => u ∈ dc.ctx.A c' from
          insert_subset (mem_filter.mpr ⟨hc0H, huA0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc1H, huA1⟩)))
        rw [card_pair hne01] at hle
        have h3 := (dc.degH_le3 huP).1; have hne3 : dc.degH u ≠ 3 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, h⟩)
        change 2 ≤ dc.degH u at hle; omega
      have hu9 := dc.d2_ge9_of_degH_ge2 huP (by omega)
      have hc1_notR : c1 ∉ dc.R := fun hc1R => by
        obtain ⟨b1, hb1_lt⟩ := dc.ctx.stuck_witness hc1R (dc.hstuck c1 hc1R)
        set B1 := (dc.ctx.A c1).filter fun y => dc.ctx.avail y c1 + 1 ≤ dc.ctx.degR dc.R y + b1
        have hAc1_2 := hT_all2 c1 hc1T
        have hb1_le1 : b1 ≤ 1 := by have := (card_le_card (show B1 ⊆ dc.ctx.A c1 from filter_subset _ _)).trans (le_of_eq hAc1_2); omega
        have hs_notB1 : dc.ctx.s ∉ B1 := fun h => by
          have hle := (mem_filter.mp h).2
          have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) v0 (mem_inter.mpr ⟨hv0P, hv05⟩) c1 (mem_erase.mp hc1H).1
          have := dc.degR_le_degH dc.ctx.s; omega
        have hB1_le1 : B1.card ≤ 1 := by
          have hsub : B1 ⊆ (dc.ctx.A c1).erase dc.ctx.s := fun y hy => mem_erase.mpr ⟨fun h => hs_notB1 (h ▸ hy), (mem_filter.mp hy).1⟩
          exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsA1, hAc1_2])
        have hb1_0 : b1 = 0 := by omega
        subst hb1_0
        obtain ⟨y, hyB1⟩ := card_pos.mp (by omega : 0 < B1.card)
        have hyA1 := (mem_filter.mp hyB1).1; have hyle := (mem_filter.mp hyB1).2
        rw [hAc1_su] at hyA1; rcases mem_insert.mp hyA1 with hys | hyu
        · exact hs_notB1 (hys ▸ hyB1)
        · rw [mem_singleton.mp hyu] at hyle
          have hu_av1 : dc.ctx.avail u c1 = 1 := by
            have hpos : 1 ≤ dc.ctx.avail u c1 := dc.ctx.hAval c1 u huA1
            have := dc.degR_le_degH u; omega
          obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge huP).1; omega : 0 < (dc.F u).card)
          have hge4 := (dc.sw_cor huP hc1H hc'F huA1).2.2.2.2.2.2 (by omega)
          have hlt4 := dc.Ac_le3_of_mem_F huP hc'F; omega
      have hu_degR1 : dc.ctx.degR dc.R u = 1 := by
        have heq : dc.R.filter (fun c' => u ∈ dc.ctx.A c') = {c₀} := by
          ext c'; simp only [mem_filter, mem_singleton]
          exact ⟨fun ⟨hc'R, huA'⟩ => by
            by_contra hne0
            have hne1 : c' ≠ c1 := fun h => hc1_notR (h ▸ hc'R)
            have hle := card_le_card (show ({c₀, c1, c'} : Finset (Fin 6)) ⊆ dc.H.filter fun x => u ∈ dc.ctx.A x from
              insert_subset (mem_filter.mpr ⟨hc0H, huA0⟩)
                (insert_subset (mem_filter.mpr ⟨hc1H, huA1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.R_sub_H hc'R, huA'⟩))))
            rw [card_insert_of_notMem (by simp [(mem_erase.mp (mem_of_mem_erase hc1T)).1.symm, Ne.symm hne0]),
              card_pair hne1.symm] at hle; change 3 ≤ dc.degH u at hle; omega,
            fun h => by subst h; exact ⟨hc0R, huA0⟩⟩
        dsimp only [Ctx6.degR]; rw [heq, card_singleton]
      obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge huP).1; omega : 0 < (dc.F u).card)
      have hc'ne0 : c' ≠ c₀ := fun h => (mem_filter.mp hc'F).2.2 (h ▸ huA0)
      have hc'le2 : (dc.ctx.A c').card ≤ 2 := by
        by_cases hc'4 : c' = c4; rw [hc'4, hc4_1]; omega
        rw [hT_all2 c' (mem_erase.mpr ⟨hc'4, mem_erase.mpr ⟨hc'ne0, (mem_filter.mp hc'F).1⟩⟩)]
      have hav3 := (dc.sw_cor huP hc0H hc'F huA0).2.2.1 (by omega)
      have hle := hp0.1 u huA0; omega
    · have hT_s2 : (T.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').card = 2 := by
        have heq : T.filter (fun c' => dc.ctx.s ∈ dc.ctx.A c') = dc.H.filter (fun c' => dc.ctx.s ∈ dc.ctx.A c') := by
          ext c'; simp only [T, mem_filter, mem_erase]
          exact ⟨fun ⟨⟨_, _, hH⟩, hsA⟩ => ⟨hH, hsA⟩, fun ⟨hH, hsA⟩ => ⟨⟨fun h => hsA4 (h ▸ hsA), fun h => hs_notA0 (h ▸ hsA), hH⟩, hsA⟩⟩
        rw [heq]; exact hs_deg2
      have huA4 : u ∈ dc.ctx.A c4 := by
        obtain ⟨y, hyA4⟩ := card_pos.mp (by omega : 0 < (dc.ctx.A c4).card)
        have hys : y ≠ dc.ctx.s := fun h => hsA4 (h ▸ hyA4)
        have hyA0 : y ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hys, dc.ctx.hAsub c4 hyA4⟩
        rw [← h3eq] at hyA0; simp only [mem_insert, mem_singleton] at hyA0
        rcases hyA0 with h | h | h
        · rw [h] at hyA4; exact absurd hyA4 (hSm_hit c4 hc4Sm).1
        · rw [h] at hyA4; exact absurd hyA4 (hSm_hit c4 hc4Sm).2
        · rw [← h]; exact hyA4
      have hu_notT : ∀ c' ∈ T, u ∉ dc.ctx.A c' := fun c' hc'T huA' => by
        have hc'H := mem_of_mem_erase (mem_of_mem_erase hc'T)
        have hle := card_le_card (show ({c₀, c4, c'} : Finset (Fin 6)) ⊆ dc.H.filter fun x => u ∈ dc.ctx.A x from
          insert_subset (mem_filter.mpr ⟨hc0H, huA0⟩)
            (insert_subset (mem_filter.mpr ⟨hc4H, huA4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc'H, huA'⟩))))
        rw [card_insert_of_notMem (by simp [(mem_erase.mp hc4er).1.symm, (mem_erase.mp (mem_of_mem_erase hc'T)).1.symm]),
          card_pair (mem_erase.mp hc'T).1.symm] at hle
        have h3 := (dc.degH_le3 huP).1; have hne3 : dc.degH u ≠ 3 := fun h => hu_notH3 (mem_filter.mpr ⟨huP, h⟩)
        change 3 ≤ dc.degH u at hle; omega
      obtain ⟨c₁, hc1m, c₂, hc2m, hne12⟩ := one_lt_card.mp (by omega : 1 < (T.filter fun c' => dc.ctx.s ∈ dc.ctx.A c').card)
      have hc1T := (mem_filter.mp hc1m).1; have hsA1 := (mem_filter.mp hc1m).2
      have hc2T := (mem_filter.mp hc2m).1; have hsA2 := (mem_filter.mp hc2m).2
      have hhit_of_Ts : ∀ c' ∈ T, dc.ctx.s ∈ dc.ctx.A c' → v0 ∈ dc.ctx.A c' ∨ v1 ∈ dc.ctx.A c' := fun c' hc'T hsA' => by
        obtain ⟨y, hyA', hys⟩ := exists_mem_ne (by rw [hT_all2 c' hc'T]; omega : 1 < (dc.ctx.A c').card) dc.ctx.s
        have hyA0 : y ∈ dc.ctx.A c₀ := hA0_eq.symm ▸ mem_erase.mpr ⟨hys, dc.ctx.hAsub c' hyA'⟩
        rw [← h3eq] at hyA0; simp only [mem_insert, mem_singleton] at hyA0
        rcases hyA0 with h | h | h
        · rw [h] at hyA'; exact Or.inl hyA'
        · rw [h] at hyA'; exact Or.inr hyA'
        · rw [h] at hyA'; exact absurd hyA' (hu_notT c' hc'T)
      have hc1H := mem_of_mem_erase (mem_of_mem_erase hc1T)
      have hc2H := mem_of_mem_erase (mem_of_mem_erase hc2T)
      have hf1 := hs_hit_le2 c₁ hc1H (hT_all2 c₁ hc1T) hsA1 (hhit_of_Ts c₁ hc1T hsA1)
      have hf2 := hs_hit_le2 c₂ hc2H (hT_all2 c₂ hc2T) hsA2 (hhit_of_Ts c₂ hc2T hsA2)
      have hp12 := dc.pair_lb hv0P hc1H hc2H hne12
        ((dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c₁ (mem_erase.mp hc1H).1)
        ((dc.S5p.1 v0 (mem_inter.mpr ⟨hv0P, hv05⟩)).2.2.2 c₂ (mem_erase.mp hc2H).1)
      omega

/-- Step 3: Every `c ∈ R` satisfies `|A c| ≤ 2`. -/
private lemma R_Ac_le2 {c : Fin 6} (hcR : c ∈ dc.R) : (dc.ctx.A c).card ≤ 2 := by
  by_contra hgt; push Not at hgt
  have h3 : (dc.ctx.A c).card = 3 := le_antisymm (dc.R_Ac_le3 hcR) hgt
  by_cases hK1 : dc.K ≤ 1
  · exact dc.no_Ac3_K1 hcR h3 hK1
  · by_cases hK2 : dc.K = 2
    · exact dc.no_Ac3_K2 hcR h3 hK2
    · exact dc.no_Ac3_K3 hcR h3 (by have := dc.K_le3; omega)

/-- Step 4: `3 ≤ |R|`. -/
private lemma R_ge3 : 3 ≤ dc.R.card := by
  by_contra hlt; push Not at hlt
  have hR2 : dc.R.card = 2 := by have := dc.R_ge2; omega
  obtain ⟨c₁, c₂, hne12, hReq⟩ := card_eq_two.mp hR2
  have hc1R : c₁ ∈ dc.R := by rw [hReq]; simp
  have hc2R : c₂ ∈ dc.R := by rw [hReq]; simp
  have hle1 := dc.R_Ac_le2 hc1R; have hle2 := dc.R_Ac_le2 hc2R
  have hPR_eq : dc.ctx.PR dc.R = dc.ctx.A c₁ ∪ dc.ctx.A c₂ := by
    dsimp only [Ctx6.PR]; rw [hReq, biUnion_insert, singleton_biUnion]
  have hcu := card_union_add_card_inter (dc.ctx.A c₁) (dc.ctx.A c₂)
  have hPR_le4 : (dc.ctx.A c₁ ∪ dc.ctx.A c₂).card ≤ 4 :=
    (card_le_card (union_subset (dc.ctx.hAsub c₁) (dc.ctx.hAsub c₂))).trans (le_of_eq dc.hP4)
  have hPR_ge3 : 3 ≤ (dc.ctx.A c₁ ∪ dc.ctx.A c₂).card := by rw [← hPR_eq]; exact dc.hPR3
  by_cases hinter : (dc.ctx.A c₁ ∩ dc.ctx.A c₂).Nonempty
  · obtain ⟨x, hxI⟩ := hinter
    have hx1 := (mem_inter.mp hxI).1; have hx2 := (mem_inter.mp hxI).2
    have hAc1_2 : (dc.ctx.A c₁).card = 2 := by have := card_pos.mpr ⟨x, hxI⟩; omega
    have hAc2_2 : (dc.ctx.A c₂).card = 2 := by have := card_pos.mpr ⟨x, hxI⟩; omega
    have hinter1 : (dc.ctx.A c₁ ∩ dc.ctx.A c₂).card = 1 := by have := card_pos.mpr ⟨x, hxI⟩; omega
    have hinter_eq : dc.ctx.A c₁ ∩ dc.ctx.A c₂ = {x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxI) (by rw [card_singleton]; omega)).symm
    have hdegR_x : dc.ctx.degR dc.R x = 2 := by
      dsimp only [Ctx6.degR]; rw [hReq, filter_insert, if_pos hx1, filter_singleton, if_pos hx2, card_pair hne12]
    have hdegR_other : ∀ c ∈ dc.R, ∀ y ∈ dc.ctx.A c, y ≠ x → dc.ctx.degR dc.R y = 1 := fun c hc y hyA hyx => by
      dsimp only [Ctx6.degR]; rw [hReq] at hc ⊢
      rcases mem_insert.mp hc with hc1 | hc2
      · rw [hc1] at hyA
        have hy2 : y ∉ dc.ctx.A c₂ := fun h => hyx (by have := mem_inter.mpr ⟨hyA, h⟩; rw [hinter_eq, mem_singleton] at this; exact this)
        simp [filter_insert, filter_singleton, hyA, hy2]
      · rw [mem_singleton.mp hc2] at hyA
        have hy1 : y ∉ dc.ctx.A c₁ := fun h => hyx (by have := mem_inter.mpr ⟨h, hyA⟩; rw [hinter_eq, mem_singleton] at this; exact this)
        simp [filter_insert, filter_singleton, hy1, hyA]
    have hx_le2 : ∀ c ∈ dc.R, dc.ctx.avail x c ≤ 2 := fun c hc => by
      have hc' := hReq ▸ hc
      have hxA : x ∈ dc.ctx.A c := by rcases mem_insert.mp hc' with h1 | h2; exact h1 ▸ hx1; exact (mem_singleton.mp h2) ▸ hx2
      have hAc2 : (dc.ctx.A c).card = 2 := by rcases mem_insert.mp hc' with h1 | h2; exact h1 ▸ hAc1_2; exact (mem_singleton.mp h2) ▸ hAc2_2
      obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hc (dc.hstuck c hc)
      set Bc := (dc.ctx.A c).filter fun y => dc.ctx.avail y c + 1 ≤ dc.ctx.degR dc.R y + b
      have hb_le1 : b ≤ 1 := by have := (card_le_card (show Bc ⊆ dc.ctx.A c from filter_subset _ _)).trans (le_of_eq hAc2); omega
      by_cases hb0 : b = 0
      · subst hb0
        obtain ⟨y, hyB⟩ := card_pos.mp (by omega : 0 < Bc.card)
        have hyA := (mem_filter.mp hyB).1; have hyle := (mem_filter.mp hyB).2
        by_cases hyx : y = x
        · rw [hyx] at hyle; omega
        · have := hdegR_other c hc y hyA hyx; have : 1 ≤ dc.ctx.avail y c := dc.ctx.hAval c y hyA; omega
      · have hb1 : b = 1 := by omega
        subst hb1
        have hBeq : Bc = dc.ctx.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have := (mem_filter.mp (hBeq.symm ▸ hxA)).2; omega
    have hxP := dc.ctx.hAsub c₁ hx1
    have hxd2_ge9 := dc.d2_ge9_of_degH_ge2 hxP (by have := dc.degR_le_degH x; omega)
    have h1 := hx_le2 c₁ hc1R; have h2 := hx_le2 c₂ hc2R
    have hp12 := dc.pair_lb hxP (dc.R_sub_H hc1R) (dc.R_sub_H hc2R) hne12
      (dc.ctx.not_mem_S_of_mem_A hx1) (dc.ctx.not_mem_S_of_mem_A hx2)
    omega
  · rw [not_nonempty_iff_eq_empty] at hinter
    have hdisj : Disjoint (dc.ctx.A c₁) (dc.ctx.A c₂) := disjoint_iff_inter_eq_empty.mpr hinter
    have hsz : ∃ c ∈ dc.R, (dc.ctx.A c).card = 2 := by
      rw [hinter, card_empty] at hcu
      by_cases h1 : (dc.ctx.A c₁).card = 2
      · exact ⟨c₁, hc1R, h1⟩
      · exact ⟨c₂, hc2R, by omega⟩
    obtain ⟨c, hcR, hAc2⟩ := hsz
    have hdeg1 : ∀ y ∈ dc.ctx.A c, dc.ctx.degR dc.R y = 1 := fun y hyA => by
      dsimp only [Ctx6.degR]; have hc' := hReq ▸ hcR; rw [hReq]
      rcases mem_insert.mp hc' with h1 | h2
      · rw [h1] at hyA
        have hy2 : y ∉ dc.ctx.A c₂ := disjoint_left.mp hdisj hyA
        simp [filter_insert, filter_singleton, hyA, hy2]
      · rw [mem_singleton.mp h2] at hyA
        have hy1 : y ∉ dc.ctx.A c₁ := disjoint_right.mp hdisj hyA
        simp [filter_insert, filter_singleton, hy1, hyA]
    obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
    set Bc := (dc.ctx.A c).filter fun y => dc.ctx.avail y c + 1 ≤ dc.ctx.degR dc.R y + b
    have hb_le1 : b ≤ 1 := by have := (card_le_card (show Bc ⊆ dc.ctx.A c from filter_subset _ _)).trans (le_of_eq hAc2); omega
    have hb_ne0 : b ≠ 0 := by
      intro hb0; subst hb0
      obtain ⟨y, hyB⟩ := card_pos.mp (by omega : 0 < Bc.card)
      have hyA := (mem_filter.mp hyB).1; have hyle := (mem_filter.mp hyB).2
      have := hdeg1 y hyA; have : 1 ≤ dc.ctx.avail y c := dc.ctx.hAval c y hyA; omega
    have hb1 : b = 1 := by omega
    subst hb1
    have hBeq : Bc = dc.ctx.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hall8 : ∀ y ∈ dc.ctx.A c, dc.ctx.d2 y = 8 := fun y hyA => by
      have hyP := dc.ctx.hAsub c hyA
      have hyav1 : dc.ctx.avail y c = 1 := by
        have := (mem_filter.mp (hBeq.symm ▸ hyA)).2; have := hdeg1 y hyA; have : 1 ≤ dc.ctx.avail y c := dc.ctx.hAval c y hyA; omega
      by_contra hne8
      have hge9 : 9 ≤ dc.ctx.d2 y := by have : 8 ≤ dc.ctx.d2 y := (mem_filter.mp hyP).2; omega
      obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hyP).1; omega : 0 < (dc.F y).card)
      have hge4 := (dc.sw_cor hyP (dc.R_sub_H hcR) hc'F hyA).2.2.2.2.2.2 (by omega)
      have hlt4 := dc.Ac_le3_of_mem_F hyP hc'F; omega
    obtain ⟨y, hyA⟩ := card_pos.mp (by omega : 0 < (dc.ctx.A c).card)
    have hyP := dc.ctx.hAsub c hyA; have hy8 := hall8 y hyA
    have hyav1 : dc.ctx.avail y c = 1 := by
      have := (mem_filter.mp (hBeq.symm ▸ hyA)).2; have := hdeg1 y hyA; have : 1 ≤ dc.ctx.avail y c := dc.ctx.hAval c y hyA; omega
    have hy_notH3 : y ∉ dc.H3 := fun h => by
      rcases ((dc.degH_le3 hyP).2.mp (mem_filter.mp h).2).2 with hy5 | h10
      · exact dc.not_S5_of_d2_ne9 hyP (by omega) hy5
      · omega
    have hFy2 := (dc.F_ge hyP).2.1 hy_notH3
    have hFy_ge3 : ∀ c' ∈ dc.F y, 3 ≤ (dc.ctx.A c').card := fun c' hc'F => by
      have := (dc.sw_cor hyP (dc.R_sub_H hcR) hc'F hyA).2.2.2.2.2.1 (by omega); omega
    have hFy_sub : dc.F y ⊆ dc.H.erase c := fun c' hc' =>
      mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hyA), (mem_filter.mp hc').1⟩
    have hFy_sum : 6 ≤ ∑ c' ∈ dc.F y, (dc.ctx.A c').card := by
      calc 6 ≤ 3 * (dc.F y).card := by omega
        _ = ∑ _c' ∈ dc.F y, 3 := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ _ := sum_le_sum hFy_ge3
    have hK_le2 : dc.K ≤ 2 := by
      have hdisj5 : Disjoint (dc.ctx.A c) (dc.ctx.P ∩ dc.ctx.S 5) := disjoint_left.mpr fun z hzA hz5 =>
        dc.not_S5_of_d2_ne9 (dc.ctx.hAsub c hzA) (by rw [hall8 z hzA]; omega) (mem_inter.mp hz5).2
      have hle := card_le_card (show dc.ctx.A c ∪ (dc.ctx.P ∩ dc.ctx.S 5) ⊆ dc.ctx.P from union_subset (dc.ctx.hAsub c) inter_subset_left)
      rw [card_union_of_disjoint hdisj5, hAc2, dc.hP4] at hle; change 2 + dc.K ≤ 4 at hle; omega
    have hsumH_ge9 : 9 ≤ ∑ c' ∈ dc.H, (dc.ctx.A c').card := by
      let c_oth := if c = c₁ then c₂ else c₁
      have hcoth_R : c_oth ∈ dc.R := by dsimp only [c_oth]; split_ifs <;> assumption
      have hcoth_ne : c_oth ≠ c := by
        dsimp only [c_oth]; have hc' := hReq ▸ hcR
        rcases mem_insert.mp hc' with h1 | h2
        · simp [h1, hne12.symm]
        · rw [mem_singleton.mp h2, if_neg hne12.symm]; exact hne12
      have hcoth_notF : c_oth ∉ dc.F y := fun h => by have := hFy_ge3 c_oth h; have := dc.R_Ac_le2 hcoth_R; omega
      have hcoth_pos : 1 ≤ (dc.ctx.A c_oth).card := card_pos.mpr (dc.ctx.A_nonempty_of_stuck hcoth_R (dc.hstuck c_oth hcoth_R))
      have hcoth_m : c_oth ∈ (dc.H.erase c) \ dc.F y := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hcoth_ne, dc.R_sub_H hcoth_R⟩, hcoth_notF⟩
      have h1 := single_le_sum (f := fun x => (dc.ctx.A x).card) (fun _ _ => Nat.zero_le _) hcoth_m
      have hp := sum_sdiff hFy_sub (f := fun x => (dc.ctx.A x).card)
      have her := add_sum_erase dc.H (fun x => (dc.ctx.A x).card) (dc.R_sub_H hcR)
      omega
    have hAc_sub0 : dc.ctx.A c ⊆ dc.ctx.P.filter fun z => dc.ctx.d4 z = 0 := fun z hzA => by
      have hzP := dc.ctx.hAsub c hzA; have hz8 := hall8 z hzA
      rcases dc.ctx.P_bounds.2.2.1 z hzP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩
      · exact absurd h12 (dc.Pprof.2.2.1 z hzP)
      · omega
      · omega
      · exact mem_filter.mpr ⟨hzP, h4⟩
    have hsum34 : ∑ z ∈ dc.ctx.P, dc.ctx.d2 z = 34 := by
      have hp := sum_sdiff (show dc.ctx.A c ⊆ dc.ctx.P from dc.ctx.hAsub c) (f := dc.ctx.d2)
      have h16 : ∑ z ∈ dc.ctx.A c, dc.ctx.d2 z = 16 := by rw [sum_congr rfl hall8, sum_const, smul_eq_mul, hAc2]
      have h18 : ∑ z ∈ dc.ctx.P \ dc.ctx.A c, dc.ctx.d2 z = 18 := by
        have hall9 : ∀ z ∈ dc.ctx.P \ dc.ctx.A c, dc.ctx.d2 z = 9 := fun z hz => by
          have hzP := (mem_sdiff.mp hz).1; have hz_not := (mem_sdiff.mp hz).2
          have hz_d4 : dc.ctx.d4 z ≠ 0 := fun h0 => by
            have hle := card_le_card (insert_subset (mem_filter.mpr ⟨hzP, h0⟩) hAc_sub0)
            rw [card_insert_of_notMem hz_not, hAc2] at hle; have := dc.Pprof.2.1; omega
          rcases dc.ctx.P_bounds.2.2.1 z hzP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;> omega
        rw [sum_congr rfl hall9, sum_const, smul_eq_mul, card_sdiff_of_subset (dc.ctx.hAsub c), dc.hP4, hAc2]
      omega
    have := dc.sum_H_exact; omega

/-- Step 5: Every `c ∈ R` and `v ∈ A c` satisfy `2 ≤ avail v c`. -/
private lemma all_av2 {c : Fin 6} {v : Fin 13} (hcR : c ∈ dc.R) (hvA : v ∈ dc.ctx.A c) :
    2 ≤ dc.ctx.avail v c := by
  by_contra hlt2; push Not at hlt2
  have hvP := dc.ctx.hAsub c hvA; have hcH := dc.R_sub_H hcR
  have hav1 : dc.ctx.avail v c = 1 := by have : 1 ≤ dc.ctx.avail v c := dc.ctx.hAval c v hvA; omega
  have hAc_le2 := dc.R_Ac_le2 hcR
  have hR_ge3 := dc.R_ge3
  rcases dc.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
  · exact absurd h12 (dc.Pprof.2.2.1 v hvP)
  · by_cases hAc2 : (dc.ctx.A c).card = 2
    · obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hvP).1; omega : 0 < (dc.F v).card)
      have hge4 := (dc.sw_cor hvP hcH hc'F hvA).2.2.2.2.2.2 (by omega)
      have hlt4 := dc.Ac_le3_of_mem_F hvP hc'F; omega
    · have hAc1 : (dc.ctx.A c).card = 1 := by have := card_pos.mpr ⟨v, hvA⟩; omega
      have hFv_3 : ∀ c' ∈ dc.F v, (dc.ctx.A c').card = 3 := fun c' hc'F => by
        have hge3 := (dc.sw_cor hvP hcH hc'F hvA).2.2.2.2.2.2 (by omega)
        have hlt4 := dc.Ac_le3_of_mem_F hvP hc'F; omega
      have hex_u8 : ∃ u8 ∈ dc.ctx.P, dc.ctx.d2 u8 = 8 := by
        by_contra hall; push Not at hall
        have hge9 : ∀ w ∈ dc.ctx.P.erase v, 9 ≤ dc.ctx.d2 w := fun w hw => by
          have := (mem_filter.mp (mem_of_mem_erase hw)).2; have := hall w (mem_of_mem_erase hw); omega
        have hsum_ge : 37 ≤ ∑ w ∈ dc.ctx.P, dc.ctx.d2 w := by
          rw [← add_sum_erase dc.ctx.P dc.ctx.d2 hvP, h10]
          have h27 : 27 ≤ ∑ w ∈ dc.ctx.P.erase v, dc.ctx.d2 w := by
            calc 27 = ∑ _w ∈ dc.ctx.P.erase v, 9 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvP, dc.hP4]
              _ ≤ _ := sum_le_sum hge9
          omega
        have := dc.Pprof.1; omega
      obtain ⟨u8, hu8P, hu8_8⟩ := hex_u8
      have hu8_deg1 : dc.degH u8 ≤ 1 := by
        have hdeq := dc.degH_eq hu8P; rw [if_neg (dc.not_S5_of_d2_ne9 hu8P (by omega))] at hdeq
        dsimp only [Ctx6.need] at hdeq; split_ifs at hdeq <;> omega
      obtain ⟨c1, hc1F⟩ := card_pos.mp (by have := (dc.F_ge hvP).1; omega : 0 < (dc.F v).card)
      have hAc1_eq : dc.ctx.A c1 = dc.ctx.P.erase v := eq_of_subset_of_card_le
        (fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp hc1F).2.2 (h ▸ hx), dc.ctx.hAsub c1 hx⟩)
        (by rw [card_erase_of_mem hvP, dc.hP4, hFv_3 c1 hc1F])
      have hc1_notR : c1 ∉ dc.R := fun h => by have := dc.R_Ac_le2 h; have := hFv_3 c1 hc1F; omega
      have hvs : v ≠ dc.ctx.s := by
        intro hvs_eq
        have hs_notH3 : dc.ctx.s ∉ dc.H3 := fun h => ((dc.degH_le3 dc.ctx.hsP).2.mp (mem_filter.mp h).2).1 rfl
        have hFs2 := (dc.F_ge dc.ctx.hsP).2.1 hs_notH3
        have hsub : dc.F dc.ctx.s ⊆ dc.H.filter fun c' => u8 ∈ dc.ctx.A c' := fun c' hc' => by
          have hc'Fv : c' ∈ dc.F v := hvs_eq ▸ hc'
          have hA' : dc.ctx.A c' = dc.ctx.P.erase dc.ctx.s := eq_of_subset_of_card_le
            (fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp hc').2.2 (h ▸ hx), dc.ctx.hAsub c' hx⟩)
            (by rw [card_erase_of_mem dc.ctx.hsP, dc.hP4, hFv_3 c' hc'Fv])
          have hu8_ne : u8 ≠ dc.ctx.s := fun h => by rw [h, ← hvs_eq] at hu8_8; omega
          exact mem_filter.mpr ⟨(mem_filter.mp hc').1, hA'.symm ▸ mem_erase.mpr ⟨hu8_ne, hu8P⟩⟩
        have := card_le_card hsub; change (dc.F dc.ctx.s).card ≤ dc.degH u8 at this; omega
      have hu8_notPR : u8 ∉ dc.ctx.PR dc.R := fun hu8PR => by
        rcases mem_biUnion.mp hu8PR with ⟨c', hc'R, hu8A'⟩
        have hne : c' ≠ c1 := fun h => hc1_notR (h ▸ hc'R)
        have hu8_nev : u8 ≠ v := fun h => by rw [h] at hu8_8; omega
        have hle := card_le_card (show ({c', c1} : Finset (Fin 6)) ⊆ dc.H.filter fun x => u8 ∈ dc.ctx.A x from
          insert_subset (mem_filter.mpr ⟨dc.R_sub_H hc'R, hu8A'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hc1F).1, hAc1_eq.symm ▸ mem_erase.mpr ⟨hu8_nev, hu8P⟩⟩)))
        rw [card_pair hne] at hle; change 2 ≤ dc.degH u8 at hle; omega
      have hs_ne_u8 : dc.ctx.s ≠ u8 := by
        intro hsu
        have hsA1 : dc.ctx.s ∈ dc.ctx.A c1 := hAc1_eq.symm ▸ mem_erase.mpr ⟨hvs.symm, dc.ctx.hsP⟩
        have hs8 : dc.ctx.d2 dc.ctx.s = 8 := hsu ▸ hu8_8
        have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_neg (dc.not_S5_of_d2_ne9 dc.ctx.hsP (by omega))] at hdeq
        dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq
        have hpos : 1 ≤ dc.degH dc.ctx.s := card_pos.mpr ⟨c1, mem_filter.mpr ⟨(mem_filter.mp hc1F).1, hsA1⟩⟩
        omega
      have hsPR : dc.ctx.s ∈ dc.ctx.PR dc.R := by
        have hPReq : dc.ctx.PR dc.R = dc.ctx.P.erase u8 := eq_of_subset_of_card_le
          (fun x hx => mem_erase.mpr ⟨fun h => hu8_notPR (h ▸ hx), by rcases mem_biUnion.mp hx with ⟨c', _, hxA⟩; exact dc.ctx.hAsub c' hxA⟩)
          (by rw [card_erase_of_mem hu8P, dc.hP4]; exact dc.hPR3)
        rw [hPReq]; exact mem_erase.mpr ⟨hs_ne_u8, dc.ctx.hsP⟩
      rcases mem_biUnion.mp hsPR with ⟨cs, hcsR, hsAcs⟩
      have hs_degR1 : dc.ctx.degR dc.R dc.ctx.s = 1 := by
        have hle : dc.ctx.degR dc.R dc.ctx.s + 1 ≤ dc.degH dc.ctx.s := by
          have hsub : insert c1 (dc.R.filter fun c' => dc.ctx.s ∈ dc.ctx.A c') ⊆ dc.H.filter fun c' => dc.ctx.s ∈ dc.ctx.A c' :=
            insert_subset (mem_filter.mpr ⟨(mem_filter.mp hc1F).1, hAc1_eq.symm ▸ mem_erase.mpr ⟨hvs.symm, dc.ctx.hsP⟩⟩)
              (fun c' hc' => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc').1, (mem_filter.mp hc').2⟩)
          have h1not : c1 ∉ dc.R.filter fun c' => dc.ctx.s ∈ dc.ctx.A c' := fun h => hc1_notR (mem_filter.mp h).1
          have := card_le_card hsub; rw [card_insert_of_notMem h1not] at this; exact this
        have hs_notH3 : dc.ctx.s ∉ dc.H3 := fun h => ((dc.degH_le3 dc.ctx.hsP).2.mp (mem_filter.mp h).2).1 rfl
        have h3 := (dc.degH_le3 dc.ctx.hsP).1
        have hne3 : dc.degH dc.ctx.s ≠ 3 := fun h => hs_notH3 (mem_filter.mpr ⟨dc.ctx.hsP, h⟩)
        have hpos := dc.ctx.degR_pos_of_mem_A hcsR hsAcs; omega
      have hs9 : dc.ctx.d2 dc.ctx.s = 9 := by
        rcases dc.ctx.P_bounds.2.2.1 dc.ctx.s dc.ctx.hsP with ⟨_, _, h12⟩ | ⟨_, _, h10'⟩ | ⟨_, _, h9'⟩ | ⟨_, _, h8'⟩
        · exact absurd h12 (dc.Pprof.2.2.1 dc.ctx.s dc.ctx.hsP)
        · have hle := card_le_card (show ({v, dc.ctx.s} : Block13) ⊆ dc.ctx.P.filter fun x => dc.ctx.d2 x = 10 from
            insert_subset (mem_filter.mpr ⟨hvP, h10⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.ctx.hsP, h10'⟩)))
          rw [card_pair hvs] at hle; have := dc.Pprof.2.2.2; omega
        · exact h9'
        · have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_neg (dc.not_S5_of_d2_ne9 dc.ctx.hsP (by omega))] at hdeq
          dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq
          have hpos := dc.ctx.degR_pos_of_mem_A hcsR hsAcs; have := dc.degR_le_degH dc.ctx.s; omega
      obtain ⟨bs, hbs_lt⟩ := dc.ctx.stuck_witness hcsR (dc.hstuck cs hcsR)
      set Bs := (dc.ctx.A cs).filter fun y => dc.ctx.avail y cs + 1 ≤ dc.ctx.degR dc.R y + bs
      have hAcs_le2 := dc.R_Ac_le2 hcsR
      have hbs_le1 : bs ≤ 1 := by have := (card_le_card (show Bs ⊆ dc.ctx.A cs from filter_subset _ _)).trans hAcs_le2; omega
      have hs_notBs : dc.ctx.s ∉ Bs := fun hsB => by
        have hle := (mem_filter.mp hsB).2
        have hs_av1 : dc.ctx.avail dc.ctx.s cs = 1 := by have : 1 ≤ dc.ctx.avail dc.ctx.s cs := dc.ctx.hAval cs dc.ctx.s hsAcs; omega
        have hbs1 : bs = 1 := by omega
        have hAcs_2 : (dc.ctx.A cs).card = 2 := by have := (card_le_card (show Bs ⊆ dc.ctx.A cs from filter_subset _ _)).trans hAcs_le2; omega
        obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge dc.ctx.hsP).1; omega : 0 < (dc.F dc.ctx.s).card)
        have hge4 := (dc.sw_cor dc.ctx.hsP (dc.R_sub_H hcsR) hc'F hsAcs).2.2.2.2.2.2 (by omega)
        have hlt4 := dc.Ac_le3_of_mem_F dc.ctx.hsP hc'F; omega
      have hBs_le1 : Bs.card ≤ 1 := by
        have hsub : Bs ⊆ (dc.ctx.A cs).erase dc.ctx.s := fun y hy => mem_erase.mpr ⟨fun h => hs_notBs (h ▸ hy), (mem_filter.mp hy).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsAcs]; omega)
      have hbs0 : bs = 0 := by omega
      subst hbs0
      obtain ⟨y, hyBs⟩ := card_pos.mp (by omega : 0 < Bs.card)
      have hyAcs := (mem_filter.mp hyBs).1; have hyle := (mem_filter.mp hyBs).2
      have hys : y ≠ dc.ctx.s := fun h => hs_notBs (h ▸ hyBs)
      have hAcs2 : (dc.ctx.A cs).card = 2 := le_antisymm hAcs_le2 (by
        have := card_le_card (insert_subset hsAcs (singleton_subset_iff.mpr hyAcs)); rw [card_pair hys.symm] at this; exact this)
      by_cases hyv : y = v
      · rw [hyv] at hyle hyAcs
        have hcs_ne_c : cs ≠ c := fun h => by rw [h] at hAcs2; omega
        have hp := dc.pair_lb hvP hcH (dc.R_sub_H hcsR) hcs_ne_c.symm
          (dc.ctx.not_mem_S_of_mem_A hvA) (dc.ctx.not_mem_S_of_mem_A hyAcs)
        have := dc.degR_le_degH v; have := (dc.degH_le3 hvP).1; omega
      · have hyP := dc.ctx.hAsub cs hyAcs
        have hyA1 : y ∈ dc.ctx.A c1 := hAc1_eq.symm ▸ mem_erase.mpr ⟨hyv, hyP⟩
        have hy_degR_le2 : dc.ctx.degR dc.R y ≤ 2 := by
          have hsub : insert c1 (dc.R.filter fun c' => y ∈ dc.ctx.A c') ⊆ dc.H.filter fun c' => y ∈ dc.ctx.A c' :=
            insert_subset (mem_filter.mpr ⟨(mem_filter.mp hc1F).1, hyA1⟩)
              (fun c' hc' => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc').1, (mem_filter.mp hc').2⟩)
          have h1not : c1 ∉ dc.R.filter fun c' => y ∈ dc.ctx.A c' := fun h => hc1_notR (mem_filter.mp h).1
          have hle := card_le_card hsub; rw [card_insert_of_notMem h1not] at hle
          change dc.ctx.degR dc.R y + 1 ≤ dc.degH y at hle; have := (dc.degH_le3 hyP).1; omega
        have hy_av1 : dc.ctx.avail y cs = 1 := by have : 1 ≤ dc.ctx.avail y cs := dc.ctx.hAval cs y hyAcs; omega
        have hy_d2_ge9 := dc.d2_ge9_of_degH_ge2 hyP (by have := dc.degR_le_degH y; omega)
        obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hyP).1; omega : 0 < (dc.F y).card)
        have hge4 := (dc.sw_cor hyP (dc.R_sub_H hcsR) hc'F hyAcs).2.2.2.2.2.2 (by omega)
        have hlt4 := dc.Ac_le3_of_mem_F hyP hc'F; omega
  · by_cases hAc2 : (dc.ctx.A c).card = 2
    · obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hvP).1; omega : 0 < (dc.F v).card)
      have hge4 := (dc.sw_cor hvP hcH hc'F hvA).2.2.2.2.2.2 (by omega)
      have hlt4 := dc.Ac_le3_of_mem_F hvP hc'F; omega
    · have hAc1 : (dc.ctx.A c).card = 1 := by have := card_pos.mpr ⟨v, hvA⟩; omega
      have hFv2 : 2 ≤ (dc.F v).card := by
        by_cases hv5 : v ∈ dc.ctx.S 5
        · have hFc := dc.F_card hvP; have hinS := dc.inSH_eq hvP; rw [if_pos hv5] at hinS
          have := (dc.degH_le3 hvP).1; omega
        · exact (dc.F_ge hvP).2.1 fun h => by
            rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp h).2).2 with h5 | h10
            · exact hv5 h5
            · omega
      have hFv_3 : ∀ c' ∈ dc.F v, (dc.ctx.A c').card = 3 := fun c' hc'F => by
        have hge3 := (dc.sw_cor hvP hcH hc'F hvA).2.2.2.2.2.2 (by omega)
        have hlt4 := dc.Ac_le3_of_mem_F hvP hc'F; omega
      have hFv_disjR : Disjoint dc.R (dc.F v) := disjoint_left.mpr fun c' hc'R hc'F => by
        have := dc.R_Ac_le2 hc'R; have := hFv_3 c' hc'F; omega
      have hR_le3_card : dc.R.card + (dc.F v).card ≤ 5 := by
        rw [← card_union_of_disjoint hFv_disjR]
        exact (card_le_card (union_subset dc.R_sub_H (filter_subset _ _))).trans (le_of_eq dc.H_card)
      have hR3 : dc.R.card = 3 := by omega
      have hFv_eq2 : (dc.F v).card = 2 := by omega
      have hR_sum_le4 : ∑ c' ∈ dc.R, (dc.ctx.A c').card ≤ 4 := by
        have hsu := sum_le_sum_of_subset (show dc.R ∪ dc.F v ⊆ dc.H from union_subset dc.R_sub_H (filter_subset _ _)) (f := fun x => (dc.ctx.A x).card)
        rw [sum_union hFv_disjR, sum_congr rfl hFv_3, sum_const, smul_eq_mul, hFv_eq2] at hsu
        have := dc.sum_H_le; have := dc.K_le3; omega
      let R1 := dc.R.filter fun c' => (dc.ctx.A c').card = 1
      have hR1_ge2 : 2 ≤ R1.card := by
        by_contra hlt; push Not at hlt
        have hge5 : 5 ≤ ∑ c' ∈ dc.R, (dc.ctx.A c').card := by
          have hp := sum_sdiff (show R1 ⊆ dc.R from filter_subset _ _) (f := fun x => (dc.ctx.A x).card)
          have h1 : ∑ c' ∈ R1, (dc.ctx.A c').card = R1.card := by
            rw [sum_congr rfl (fun x hx => (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_one]
          have h2 : 2 * (dc.R \ R1).card ≤ ∑ c' ∈ dc.R \ R1, (dc.ctx.A c').card := by
            calc 2 * (dc.R \ R1).card = ∑ _c' ∈ dc.R \ R1, 2 := by rw [sum_const, smul_eq_mul]; ring
              _ ≤ _ := sum_le_sum fun x hx => by
                have hpos := card_pos.mpr (dc.ctx.A_nonempty_of_stuck (mem_sdiff.mp hx).1 (dc.hstuck x (mem_sdiff.mp hx).1))
                have hne1 : (dc.ctx.A x).card ≠ 1 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
                omega
          have hcs : (dc.R \ R1).card + R1.card = 3 := by rw [card_sdiff_add_card_eq_card (show R1 ⊆ dc.R from filter_subset _ _), hR3]
          omega
        omega
      obtain ⟨c₁, hc1, c₂, hc2, hne12⟩ := one_lt_card.mp (by omega : 1 < R1.card)
      have hc1R := (mem_filter.mp hc1).1; have hAc1_1 := (mem_filter.mp hc1).2
      have hc2R := (mem_filter.mp hc2).1; have hAc2_1 := (mem_filter.mp hc2).2
      obtain ⟨x₁, hx1Eq⟩ := card_eq_one.mp hAc1_1
      obtain ⟨x₂, hx2Eq⟩ := card_eq_one.mp hAc2_1
      have hdeg_ge2_of_1 : ∀ c' ∈ dc.R, ∀ x, dc.ctx.A c' = {x} → 2 ≤ dc.ctx.degR dc.R x ∧ dc.ctx.avail x c' + 1 ≤ dc.ctx.degR dc.R x :=
        fun c' hc'R x hEq => by
          obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hc'R (dc.hstuck c' hc'R)
          have hb0 : b = 0 := by rw [hEq, card_singleton] at hb_lt; omega
          subst hb0
          obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((dc.ctx.A c').filter fun y => dc.ctx.avail y c' + 1 ≤ dc.ctx.degR dc.R y + 0).card)
          have hyA := (mem_filter.mp hy).1; rw [hEq, mem_singleton] at hyA
          have hle := (mem_filter.mp hy).2; rw [hyA] at hle
          have hpos : 1 ≤ dc.ctx.avail x c' := dc.ctx.hAval c' x (by rw [hEq]; exact mem_singleton_self x)
          exact ⟨by omega, by omega⟩
      have h1 := hdeg_ge2_of_1 c₁ hc1R x₁ hx1Eq; have h2 := hdeg_ge2_of_1 c₂ hc2R x₂ hx2Eq
      have hx1_eq_x2 : x₁ = x₂ := by
        by_contra hne
        have hx1PR : x₁ ∈ dc.ctx.PR dc.R := mem_biUnion.mpr ⟨c₁, hc1R, by rw [hx1Eq]; simp⟩
        have hx2PR : x₂ ∈ dc.ctx.PR dc.R := mem_biUnion.mpr ⟨c₂, hc2R, by rw [hx2Eq]; simp⟩
        have hge5 : 5 ≤ ∑ x ∈ dc.ctx.PR dc.R, dc.ctx.degR dc.R x := by
          have hpair_sub : ({x₁, x₂} : Block13) ⊆ dc.ctx.PR dc.R := insert_subset hx1PR (singleton_subset_iff.mpr hx2PR)
          have hp := sum_sdiff hpair_sub (f := dc.ctx.degR dc.R)
          have hrem_ge1 : (dc.ctx.PR dc.R \ {x₁, x₂}).card ≤ ∑ x ∈ dc.ctx.PR dc.R \ {x₁, x₂}, dc.ctx.degR dc.R x := by
            calc (dc.ctx.PR dc.R \ {x₁, x₂}).card = ∑ _x ∈ dc.ctx.PR dc.R \ {x₁, x₂}, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ _ := sum_le_sum fun x hx => by
                rcases mem_biUnion.mp (mem_sdiff.mp hx).1 with ⟨c', hc'R, hxA'⟩
                exact dc.ctx.degR_pos_of_mem_A hc'R hxA'
          rw [card_sdiff_of_subset hpair_sub, card_pair hne] at hrem_ge1
          rw [sum_pair hne] at hp; have := dc.hPR3; omega
        have hPR_subP : dc.ctx.PR dc.R ⊆ dc.ctx.P := fun x hx => by rcases mem_biUnion.mp hx with ⟨c', _, hxA⟩; exact dc.ctx.hAsub c' hxA
        have := (sum_le_sum_of_subset hPR_subP (f := dc.ctx.degR dc.R)).trans (le_trans (le_of_eq dc.sum_degR) hR_sum_le4)
        omega
      rw [← hx1_eq_x2] at hx2Eq h2
      have hx1_deg2 : dc.ctx.degR dc.R x₁ = 2 := by
        have hx1PR : x₁ ∈ dc.ctx.PR dc.R := mem_biUnion.mpr ⟨c₁, hc1R, by rw [hx1Eq]; simp⟩
        have hadd := add_sum_erase (dc.ctx.PR dc.R) (dc.ctx.degR dc.R) hx1PR
        have hrem : 2 ≤ ∑ x ∈ (dc.ctx.PR dc.R).erase x₁, dc.ctx.degR dc.R x := by
          calc 2 ≤ ((dc.ctx.PR dc.R).erase x₁).card := by rw [card_erase_of_mem hx1PR]; have := dc.hPR3; omega
            _ = ∑ _x ∈ (dc.ctx.PR dc.R).erase x₁, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ ≤ _ := sum_le_sum fun x hx => by
              rcases mem_biUnion.mp (mem_of_mem_erase hx) with ⟨c', hc'R, hxA'⟩; exact dc.ctx.degR_pos_of_mem_A hc'R hxA'
        have hPR_subP : dc.ctx.PR dc.R ⊆ dc.ctx.P := fun x hx => by rcases mem_biUnion.mp hx with ⟨c', _, hxA⟩; exact dc.ctx.hAsub c' hxA
        have := (sum_le_sum_of_subset hPR_subP (f := dc.ctx.degR dc.R)).trans (le_trans (le_of_eq dc.sum_degR) hR_sum_le4)
        omega
      have hx1P : x₁ ∈ dc.ctx.P := dc.ctx.hAsub c₁ (by rw [hx1Eq]; simp)
      have hp12 := dc.pair_lb hx1P (dc.R_sub_H hc1R) (dc.R_sub_H hc2R) hne12
        (dc.ctx.not_mem_S_of_mem_A (by rw [hx1Eq]; simp)) (dc.ctx.not_mem_S_of_mem_A (by rw [hx2Eq]; simp))
      have hx18 : 8 ≤ dc.ctx.d2 x₁ := (mem_filter.mp hx1P).2; omega
  · have hv5 := dc.not_S5_of_d2_ne9 hvP (by omega)
    have hv_notH3 : v ∉ dc.H3 := fun h => by
      rcases ((dc.degH_le3 hvP).2.mp (mem_filter.mp h).2).2 with h5 | h10
      · exact hv5 h5
      · omega
    have hFv2 := (dc.F_ge hvP).2.1 hv_notH3
    have hAc2 : (dc.ctx.A c).card = 2 := by
      by_contra hne2
      have hAc1 : (dc.ctx.A c).card = 1 := by have := card_pos.mpr ⟨v, hvA⟩; omega
      obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
      have hb0 : b = 0 := by omega
      subst hb0
      have hAceq : dc.ctx.A c = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hvA) (by rw [hAc1, card_singleton])).symm
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < ((dc.ctx.A c).filter fun y => dc.ctx.avail y c + 1 ≤ dc.ctx.degR dc.R y + 0).card)
      have hyA := (mem_filter.mp hy).1; rw [hAceq, mem_singleton] at hyA
      have hle := (mem_filter.mp hy).2; rw [hyA] at hle
      have hdeq := dc.degH_eq hvP; rw [if_neg hv5] at hdeq; dsimp only [Ctx6.need] at hdeq
      have := dc.degR_le_degH v; split_ifs at hdeq <;> omega
    have hFv_3 : ∀ c' ∈ dc.F v, 3 ≤ (dc.ctx.A c').card := fun c' hc'F => by
      have := (dc.sw_cor hvP hcH hc'F hvA).2.2.2.2.2.1 (by omega); omega
    have hFv_disjR : Disjoint dc.R (dc.F v) := disjoint_left.mpr fun c' hc'R hc'F => by
      have := dc.R_Ac_le2 hc'R; have := hFv_3 c' hc'F; omega
    have hR_sum_ge4 : 4 ≤ ∑ c' ∈ dc.R, (dc.ctx.A c').card := by
      have hadd := add_sum_erase dc.R (fun x => (dc.ctx.A x).card) hcR
      have hoth : 2 ≤ ∑ c' ∈ dc.R.erase c, (dc.ctx.A c').card := by
        calc 2 ≤ (dc.R.erase c).card := by rw [card_erase_of_mem hcR]; omega
          _ = ∑ _c' ∈ dc.R.erase c, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun c' hc' => card_pos.mpr (dc.ctx.A_nonempty_of_stuck (mem_of_mem_erase hc') (dc.hstuck c' (mem_of_mem_erase hc')))
      omega
    have hFv_sum : 6 ≤ ∑ c' ∈ dc.F v, (dc.ctx.A c').card := by
      calc 6 ≤ 3 * (dc.F v).card := by omega
        _ = ∑ _c' ∈ dc.F v, 3 := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ _ := sum_le_sum hFv_3
    have hH_ge10 : 10 ≤ ∑ c' ∈ dc.H, (dc.ctx.A c').card := by
      have hsu := sum_le_sum_of_subset (show dc.R ∪ dc.F v ⊆ dc.H from union_subset dc.R_sub_H (filter_subset _ _)) (f := fun x => (dc.ctx.A x).card)
      rw [sum_union hFv_disjR] at hsu; omega
    have hK3 : dc.K = 3 := by have := dc.sum_H_le; have := dc.K_le3; omega
    have hPeq : insert v (dc.ctx.P ∩ dc.ctx.S 5) = dc.ctx.P := eq_of_subset_of_card_le
      (insert_subset hvP inter_subset_left) (by rw [card_insert_of_notMem (fun h => hv5 (mem_inter.mp h).2), dc.hP4]; change 4 ≤ dc.K + 1; omega)
    have hsum35 : ∑ x ∈ dc.ctx.P, dc.ctx.d2 x = 35 := by
      rw [← hPeq, sum_insert (fun h => hv5 (mem_inter.mp h).2), h8]
      have h9 : ∑ x ∈ dc.ctx.P ∩ dc.ctx.S 5, dc.ctx.d2 x = ∑ _x ∈ dc.ctx.P ∩ dc.ctx.S 5, 9 :=
        sum_congr rfl fun x hx => (dc.S5p.1 x hx).2.2.1
      rw [h9, sum_const, smul_eq_mul]; change 8 + dc.K * 9 = 35; omega
    have := dc.sum_H_exact; omega

private lemma slot_uniq {v : Fin 13} {c₁ c₂ : Fin 6} (hvP : v ∈ dc.ctx.P)
    (hc1R : c₁ ∈ dc.R) (hc2R : c₂ ∈ dc.R) (hv1 : v ∈ dc.ctx.A c₁) (hv2 : v ∈ dc.ctx.A c₂)
    (ha1 : dc.ctx.avail v c₁ = 2) (ha2 : dc.ctx.avail v c₂ = 2) (hd9 : 9 ≤ dc.ctx.d2 v) : c₁ = c₂ := by
  by_contra hne
  have hp := dc.pair_lb hvP (dc.R_sub_H hc1R) (dc.R_sub_H hc2R) hne
    (dc.ctx.not_mem_S_of_mem_A hv1) (dc.ctx.not_mem_S_of_mem_A hv2)
  omega

private lemma c_classify {c : Fin 6} (hcR : c ∈ dc.R) :
    (∃ x ∈ dc.ctx.A c, x ∈ dc.H3 ∧ dc.ctx.degR dc.R x = 3 ∧ dc.ctx.avail x c = 2) ∨
    ((dc.ctx.A c).card = 2 ∧ ∀ v ∈ dc.ctx.A c, 2 ≤ dc.ctx.degR dc.R v ∧ dc.ctx.avail v c ≤ dc.ctx.degR dc.R v ∧
      (v ∉ dc.H3 → dc.ctx.degR dc.R v = 2 ∧ dc.ctx.avail v c = 2 ∧ 9 ≤ dc.ctx.d2 v)) := by
  obtain ⟨b, hb_lt⟩ := dc.ctx.stuck_witness hcR (dc.hstuck c hcR)
  set Bc := (dc.ctx.A c).filter fun y => dc.ctx.avail y c + 1 ≤ dc.ctx.degR dc.R y + b
  have hAc_le2 := dc.R_Ac_le2 hcR
  have hb_le1 : b ≤ 1 := by have := (card_le_card (show Bc ⊆ dc.ctx.A c from filter_subset _ _)).trans hAc_le2; omega
  by_cases hb0 : b = 0
  · subst hb0; left
    obtain ⟨x, hxB⟩ := card_pos.mp (by omega : 0 < Bc.card)
    have hxA := (mem_filter.mp hxB).1; have hxle := (mem_filter.mp hxB).2
    have hxav2 := dc.all_av2 hcR hxA
    have hdr := dc.degR_le_degH x; have h3 := (dc.degH_le3 (dc.ctx.hAsub c hxA)).1
    exact ⟨x, hxA, mem_filter.mpr ⟨dc.ctx.hAsub c hxA, by omega⟩, by omega, by omega⟩
  · have hb1 : b = 1 := by omega
    subst hb1; right
    have hAc2 : (dc.ctx.A c).card = 2 := le_antisymm hAc_le2 (by have := card_le_card (show Bc ⊆ dc.ctx.A c from filter_subset _ _); omega)
    have hBeq : Bc = dc.ctx.A c := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    refine ⟨hAc2, fun v hvA => ?_⟩
    have hvle := (mem_filter.mp (hBeq.symm ▸ hvA)).2
    have hvav2 := dc.all_av2 hcR hvA
    have hvP := dc.ctx.hAsub c hvA
    have hdr := dc.degR_le_degH v; have h3 := (dc.degH_le3 hvP).1
    refine ⟨by omega, by omega, fun hv_notH3 => ?_⟩
    have hne3 : dc.degH v ≠ 3 := fun h => hv_notH3 (mem_filter.mpr ⟨hvP, h⟩)
    exact ⟨by omega, by omega, dc.d2_ge9_of_degH_ge2 hvP (by omega)⟩

/-- Step 6a: `|H3| = 0` contradiction. -/
private lemma contra_H3_0 (hH3_0 : dc.H3.card = 0) : False := by
  have hall_pair : ∀ c ∈ dc.R, ∀ v ∈ dc.ctx.A c, dc.ctx.avail v c = 2 ∧ 9 ≤ dc.ctx.d2 v := fun c hcR v hvA => by
    rcases dc.c_classify hcR with ⟨x, _, hxH3, _⟩ | ⟨_, hall⟩
    · have := card_pos.mpr ⟨x, hxH3⟩; omega
    · have hv_not : v ∉ dc.H3 := fun h => by have := card_pos.mpr ⟨v, h⟩; omega
      have h := (hall v hvA).2.2 hv_not; exact ⟨h.2.1, h.2.2⟩
  have hAc2 : ∀ c ∈ dc.R, (dc.ctx.A c).card = 2 := fun c hcR => by
    rcases dc.c_classify hcR with ⟨x, _, hxH3, _⟩ | ⟨h2, _⟩
    · have := card_pos.mpr ⟨x, hxH3⟩; omega
    · exact h2
  have hdegR_le1 : ∀ v ∈ dc.ctx.P, dc.ctx.degR dc.R v ≤ 1 := fun v hvP => by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    have h1 := hall_pair c₁ (mem_filter.mp hc1).1 v (mem_filter.mp hc1).2
    have h2 := hall_pair c₂ (mem_filter.mp hc2).1 v (mem_filter.mp hc2).2
    exact hne (dc.slot_uniq hvP (mem_filter.mp hc1).1 (mem_filter.mp hc2).1
      (mem_filter.mp hc1).2 (mem_filter.mp hc2).2 h1.1 h2.1 h1.2)
  have hsum_le4 : ∑ v ∈ dc.ctx.P, dc.ctx.degR dc.R v ≤ 4 := by
    calc ∑ v ∈ dc.ctx.P, dc.ctx.degR dc.R v ≤ ∑ _v ∈ dc.ctx.P, 1 := sum_le_sum hdegR_le1
      _ = 4 := by rw [sum_const, smul_eq_mul, mul_one, dc.hP4]
  have hsum_ge6 : 6 ≤ ∑ c ∈ dc.R, (dc.ctx.A c).card := by
    calc 6 ≤ 2 * dc.R.card := by have := dc.R_ge3; omega
      _ = ∑ _c ∈ dc.R, 2 := by rw [sum_const, smul_eq_mul]; ring
      _ = _ := sum_congr rfl fun c hc => (hAc2 c hc).symm
  rw [dc.sum_degR] at hsum_le4; omega

/-- Step 6b: `|H3| = 1` contradiction. -/
private lemma contra_H3_1 (hH3_1 : dc.H3.card = 1) : False := by
  obtain ⟨x, hxEq⟩ := card_eq_one.mp hH3_1
  have hxH3 : x ∈ dc.H3 := by rw [hxEq]; exact mem_singleton_self x
  have hxP := (mem_filter.mp hxH3).1
  let Rx := dc.R.filter fun c => x ∈ dc.ctx.A c ∧ dc.ctx.avail x c = 2
  have hx_d2_ge9 := dc.d2_ge9_of_degH_ge2 hxP (by have := (mem_filter.mp hxH3).2; omega)
  have hRx_le1 : Rx.card ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    exact hne (dc.slot_uniq hxP (mem_filter.mp hc1).1 (mem_filter.mp hc2).1
      (mem_filter.mp hc1).2.1 (mem_filter.mp hc2).2.1 (mem_filter.mp hc1).2.2 (mem_filter.mp hc2).2.2 hx_d2_ge9)
  have hnotRx : ∀ c ∈ dc.R \ Rx, ∃ v ∈ dc.ctx.A c, v ≠ x ∧ dc.ctx.degR dc.R v = 2 ∧ dc.ctx.avail v c = 2 ∧ 9 ≤ dc.ctx.d2 v := by
    intro c hc
    have hcR := (mem_sdiff.mp hc).1; have hnot := (mem_sdiff.mp hc).2
    rcases dc.c_classify hcR with ⟨y, hyA, hyH3, _, hyav2⟩ | ⟨hAc2, hall⟩
    · have hyx : y = x := by rw [hxEq, mem_singleton] at hyH3; exact hyH3
      rw [hyx] at hyA hyav2; exact absurd (mem_filter.mpr ⟨hcR, hyA, hyav2⟩) hnot
    · obtain ⟨v, hvA, hvx⟩ := exists_mem_ne (by omega : 1 < (dc.ctx.A c).card) x
      have hv_notH3 : v ∉ dc.H3 := fun h => hvx (by rw [hxEq, mem_singleton] at h; exact h)
      have hv := (hall v hvA).2.2 hv_notH3
      exact ⟨v, hvA, hvx, hv.1, hv.2.1, hv.2.2⟩
  have hdiff_ge2 : 2 ≤ (dc.R \ Rx).card := by
    rw [card_sdiff_of_subset (show Rx ⊆ dc.R from filter_subset _ _)]; have := dc.R_ge3; omega
  obtain ⟨c₁, hc1, c₂, hc2, hne12⟩ := one_lt_card.mp (by omega : 1 < (dc.R \ Rx).card)
  obtain ⟨v₁, hv1A1, hv1x, hv1_deg2, hv1_av2, hv1_9⟩ := hnotRx c₁ hc1
  obtain ⟨v₂, hv2A2, hv2x, hv2_deg2, hv2_av2, hv2_9⟩ := hnotRx c₂ hc2
  have hv12 : v₁ ≠ v₂ := fun heq => by
    rw [heq] at hv1A1 hv1_av2
    exact hne12 (dc.slot_uniq (dc.ctx.hAsub c₂ hv2A2) (mem_sdiff.mp hc1).1 (mem_sdiff.mp hc2).1
      hv1A1 hv2A2 hv1_av2 hv2_av2 hv2_9)
  have hin_Rx : ∀ (ci : Fin 6) (vi : Fin 13), ci ∈ dc.R \ Rx → vi ∈ dc.ctx.A ci → vi ≠ x →
      dc.ctx.degR dc.R vi = 2 → dc.ctx.avail vi ci = 2 → 9 ≤ dc.ctx.d2 vi → ∃ c' ∈ Rx, vi ∈ dc.ctx.A c' := by
    intro ci vi hci hviA _ hdeg2 hav2 hd9
    have hciR := (mem_sdiff.mp hci).1
    obtain ⟨c', hc'm, hc'ne⟩ := exists_mem_ne (by dsimp only [Ctx6.degR] at hdeg2; omega : 1 < (dc.R.filter fun c => vi ∈ dc.ctx.A c).card) ci
    have hc'R := (mem_filter.mp hc'm).1; have hviA' := (mem_filter.mp hc'm).2
    have hviP := dc.ctx.hAsub ci hviA
    have hp := dc.pair_lb hviP (dc.R_sub_H hciR) (dc.R_sub_H hc'R) hc'ne.symm
      (dc.ctx.not_mem_S_of_mem_A hviA) (dc.ctx.not_mem_S_of_mem_A hviA')
    have hav3 : 3 ≤ dc.ctx.avail vi c' := by omega
    refine ⟨c', ?_, hviA'⟩
    rcases dc.c_classify hc'R with ⟨y, hyA, hyH3, _, hyav2⟩ | ⟨_, hall⟩
    · have hyx : y = x := by rw [hxEq, mem_singleton] at hyH3; exact hyH3
      rw [hyx] at hyA hyav2; exact mem_filter.mpr ⟨hc'R, hyA, hyav2⟩
    · have := (hall vi hviA').2.1; omega
  obtain ⟨c1', hc1'Rx, hv1A1'⟩ := hin_Rx c₁ v₁ hc1 hv1A1 hv1x hv1_deg2 hv1_av2 hv1_9
  obtain ⟨c2', hc2'Rx, hv2A2'⟩ := hin_Rx c₂ v₂ hc2 hv2A2 hv2x hv2_deg2 hv2_av2 hv2_9
  have hc12' : c1' = c2' := by
    by_contra hne
    have hle := card_le_card (insert_subset hc1'Rx (singleton_subset_iff.mpr hc2'Rx))
    rw [card_pair hne] at hle; omega
  rw [← hc12'] at hv2A2'
  have hxA1' := (mem_filter.mp hc1'Rx).2.1
  have hle3 := card_le_card (insert_subset hxA1' (insert_subset hv1A1' (singleton_subset_iff.mpr hv2A2')))
  rw [card_insert_of_notMem (by simp [hv1x.symm, hv2x.symm]), card_pair hv12] at hle3
  have := dc.R_Ac_le2 (mem_filter.mp hc1'Rx).1; omega

/-- Step 6c: `|H3| = 2` with `K = 3` (`x₁, x₂ ∈ S 5`). -/
private lemma contra_H3_2_K3 {x₁ x₂ : Fin 13} (hx12 : x₁ ≠ x₂) (hH3eq : dc.H3 = {x₁, x₂})
    (hs5 : dc.ctx.s ∈ dc.ctx.S 5) (hx1_5 : x₁ ∈ dc.ctx.S 5) (hx2_5 : x₂ ∈ dc.ctx.S 5) : False := by
  have hx1H3 : x₁ ∈ dc.H3 := by rw [hH3eq]; simp
  have hx2H3 : x₂ ∈ dc.H3 := by rw [hH3eq]; simp
  have hx1P := (mem_filter.mp hx1H3).1; have hx2P := (mem_filter.mp hx2H3).1
  have hx1_ne_s : x₁ ≠ dc.ctx.s := ((dc.degH_le3 hx1P).2.mp (mem_filter.mp hx1H3).2).1
  have hx2_ne_s : x₂ ≠ dc.ctx.s := ((dc.degH_le3 hx2P).2.mp (mem_filter.mp hx2H3).2).1
  have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
  have hs_deg2 : dc.degH dc.ctx.s = 2 := by
    have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
    dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; omega
  have hs_inR_low : ∀ c ∈ dc.R, dc.ctx.s ∈ dc.ctx.A c → dc.ctx.avail dc.ctx.s c = 2 := by
    intro c hcR hsAc
    by_contra hne2
    have hge3 : 3 ≤ dc.ctx.avail dc.ctx.s c := by have := dc.all_av2 hcR hsAc; omega
    rcases dc.c_classify hcR with ⟨y, hyA, hyH3, _, hyav2⟩ | ⟨_, hall⟩
    · have hy5 : y ∈ dc.ctx.S 5 := by rw [hH3eq] at hyH3; rcases mem_insert.mp hyH3 with h1 | h2; exact h1 ▸ hx1_5; exact (mem_singleton.mp h2) ▸ hx2_5
      have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) y (mem_inter.mpr ⟨dc.ctx.hAsub c hyA, hy5⟩) c (mem_erase.mp (dc.R_sub_H hcR)).1
      omega
    · have := (hall dc.ctx.s hsAc).2.1; have := dc.degR_le_degH dc.ctx.s; omega
  have hs_degR_le1 : dc.ctx.degR dc.R dc.ctx.s ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    exact hne (dc.slot_uniq dc.ctx.hsP (mem_filter.mp hc1).1 (mem_filter.mp hc2).1
      (mem_filter.mp hc1).2 (mem_filter.mp hc2).2
      (hs_inR_low c₁ (mem_filter.mp hc1).1 (mem_filter.mp hc1).2)
      (hs_inR_low c₂ (mem_filter.mp hc2).1 (mem_filter.mp hc2).2) (by omega))
  have hP_rem : (dc.ctx.P \ {dc.ctx.s, x₁, x₂}).card = 1 := by
    have hsub : ({dc.ctx.s, x₁, x₂} : Block13) ⊆ dc.ctx.P := insert_subset dc.ctx.hsP (insert_subset hx1P (singleton_subset_iff.mpr hx2P))
    rw [card_sdiff_of_subset hsub, dc.hP4, card_insert_of_notMem (by simp [hx1_ne_s.symm, hx2_ne_s.symm]), card_pair hx12]
  obtain ⟨u, huEq⟩ := card_eq_one.mp hP_rem
  have hum : u ∈ dc.ctx.P \ {dc.ctx.s, x₁, x₂} := by rw [huEq]; exact mem_singleton_self u
  have huP := (mem_sdiff.mp hum).1
  have hu_nes : u ≠ dc.ctx.s := fun h => (mem_sdiff.mp hum).2 (by simp [h])
  have hu_nx1 : u ≠ x₁ := fun h => (mem_sdiff.mp hum).2 (by simp [h])
  have hu_nx2 : u ≠ x₂ := fun h => (mem_sdiff.mp hum).2 (by simp [h])
  have hu_notH3 : u ∉ dc.H3 := fun h => by rw [hH3eq] at h; rcases mem_insert.mp h with h1 | h2; exact hu_nx1 h1; exact hu_nx2 (mem_singleton.mp h2)
  let Rstar := dc.R.filter fun c => dc.ctx.avail dc.ctx.s c = 2
  let Ru := dc.R.filter fun c => u ∈ dc.ctx.A c ∧ dc.ctx.avail u c = 2
  have hRstar_le1 : Rstar.card ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    have hp := dc.pair_lb dc.ctx.hsP (dc.R_sub_H (mem_filter.mp hc1).1) (dc.R_sub_H (mem_filter.mp hc2).1) hne
      ((dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c₁ (mem_erase.mp (dc.R_sub_H (mem_filter.mp hc1).1)).1)
      ((dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c₂ (mem_erase.mp (dc.R_sub_H (mem_filter.mp hc2).1)).1)
    have := (mem_filter.mp hc1).2; have := (mem_filter.mp hc2).2; omega
  have hRu_le1 : Ru.card ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    have hle := card_le_card (show ({c₁, c₂} : Finset (Fin 6)) ⊆ dc.H.filter fun c => u ∈ dc.ctx.A c from
      insert_subset (mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc1).1, (mem_filter.mp hc1).2.1⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hc2).1, (mem_filter.mp hc2).2.1⟩)))
    rw [card_pair hne] at hle
    exact hne (dc.slot_uniq huP (mem_filter.mp hc1).1 (mem_filter.mp hc2).1
      (mem_filter.mp hc1).2.1 (mem_filter.mp hc2).2.1 (mem_filter.mp hc1).2.2 (mem_filter.mp hc2).2.2
      (dc.d2_ge9_of_degH_ge2 huP hle))
  let RH := dc.R \ (Rstar ∪ Ru)
  have hRH_eq : ∀ c ∈ RH, dc.ctx.A c = {x₁, x₂} ∧ dc.ctx.degR dc.R x₁ = 3 ∧ dc.ctx.degR dc.R x₂ = 3 := by
    intro c hc
    have hcR := (mem_sdiff.mp hc).1; have hnot := (mem_sdiff.mp hc).2
    have hnot_star : dc.ctx.avail dc.ctx.s c ≠ 2 := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hcR, h⟩))
    have hnot_u : ¬ (u ∈ dc.ctx.A c ∧ dc.ctx.avail u c = 2) := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hcR, h⟩))
    rcases dc.c_classify hcR with ⟨y, hyA, hyH3, _, hyav2⟩ | ⟨hAc2, hall⟩
    · have hy5 : y ∈ dc.ctx.S 5 := by rw [hH3eq] at hyH3; rcases mem_insert.mp hyH3 with h1 | h2; exact h1 ▸ hx1_5; exact (mem_singleton.mp h2) ▸ hx2_5
      have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) y (mem_inter.mpr ⟨dc.ctx.hAsub c hyA, hy5⟩) c (mem_erase.mp (dc.R_sub_H hcR)).1
      exact absurd (heq.trans hyav2) hnot_star
    · have hsub : dc.ctx.A c ⊆ {x₁, x₂} := fun y hyA => by
        have hyP := dc.ctx.hAsub c hyA
        by_cases hyH3 : y ∈ dc.H3
        · rw [← hH3eq]; exact hyH3
        · have hy := (hall y hyA).2.2 hyH3
          by_cases hys : y = dc.ctx.s
          · exact absurd (hys ▸ hy.2.1) hnot_star
          · have hyu : y = u := by
              have hym : y ∈ dc.ctx.P \ {dc.ctx.s, x₁, x₂} := mem_sdiff.mpr ⟨hyP, fun hm => by
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with h | h | h
                · exact hys h
                · exact hyH3 (h ▸ hx1H3)
                · exact hyH3 (h ▸ hx2H3)⟩
              rw [huEq, mem_singleton] at hym; exact hym
            exact absurd ⟨hyu ▸ hyA, hyu ▸ hy.2.1⟩ hnot_u
      have hAceq : dc.ctx.A c = {x₁, x₂} := eq_of_subset_of_card_le hsub (by rw [card_pair hx12, hAc2])
      have h1 := (hall x₁ (by rw [hAceq]; simp)).2.1
      have h2 := (hall x₂ (by rw [hAceq]; simp)).2.1
      have h1av := dc.all_av2 hcR (by rw [hAceq]; simp : x₁ ∈ dc.ctx.A c)
      have heq1 := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) x₁ (mem_inter.mpr ⟨hx1P, hx1_5⟩) c (mem_erase.mp (dc.R_sub_H hcR)).1
      have heq2 := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) x₂ (mem_inter.mpr ⟨hx2P, hx2_5⟩) c (mem_erase.mp (dc.R_sub_H hcR)).1
      have := dc.degR_le_degH x₁; have := (dc.degH_le3 hx1P).1
      have := dc.degR_le_degH x₂; have := (dc.degH_le3 hx2P).1
      exact ⟨hAceq, by omega, by omega⟩
  have hU_subR : Rstar ∪ Ru ⊆ dc.R := union_subset (filter_subset _ _) (filter_subset _ _)
  have hRH_pos : 1 ≤ RH.card := by
    have hu_le2 : (Rstar ∪ Ru).card ≤ 2 := (card_union_le Rstar Ru).trans (by omega)
    have hsp := card_sdiff_add_card_eq_card hU_subR; change RH.card + (Rstar ∪ Ru).card = dc.R.card at hsp
    have := dc.R_ge3; omega
  obtain ⟨cH, hcH_m⟩ := card_pos.mp hRH_pos
  have hx1_degR3 := (hRH_eq cH hcH_m).2.1
  have hx2_degR3 := (hRH_eq cH hcH_m).2.2
  have hRH_ne3 : RH.card ≠ 3 := by
    intro h3
    have hex_c : ∃ c ∈ Rstar ∪ Ru, True := by
      by_contra hall; push Not at hall
      have hR_eq : dc.R = RH := by ext c; simp only [RH, mem_sdiff]; exact ⟨fun hcR => ⟨hcR, fun hm => hall c hm⟩, fun h => h.1⟩
      have hsub : dc.ctx.PR dc.R ⊆ {x₁, x₂} := fun y hy => by
        rcases mem_biUnion.mp hy with ⟨c, hcR, hyA⟩
        rw [(hRH_eq c (hR_eq ▸ hcR)).1] at hyA; exact hyA
      have := (card_le_card hsub).trans (by rw [card_pair hx12]); have := dc.hPR3; omega
    obtain ⟨c, hcU, _⟩ := hex_c
    have hcR : c ∈ dc.R := hU_subR hcU
    have hc_notRH : c ∉ RH := fun h => (mem_sdiff.mp h).2 hcU
    have hno_x1 : x₁ ∉ dc.ctx.A c := fun hx1A => by
      have hsub : insert c RH ⊆ dc.R.filter fun c' => x₁ ∈ dc.ctx.A c' :=
        insert_subset (mem_filter.mpr ⟨hcR, hx1A⟩)
          (fun c' hc' => mem_filter.mpr ⟨(mem_sdiff.mp hc').1, by rw [(hRH_eq c' hc').1]; simp⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hc_notRH, h3] at hle; change 4 ≤ dc.ctx.degR dc.R x₁ at hle; omega
    have hno_x2 : x₂ ∉ dc.ctx.A c := fun hx2A => by
      have hsub : insert c RH ⊆ dc.R.filter fun c' => x₂ ∈ dc.ctx.A c' :=
        insert_subset (mem_filter.mpr ⟨hcR, hx2A⟩)
          (fun c' hc' => mem_filter.mpr ⟨(mem_sdiff.mp hc').1, by rw [(hRH_eq c' hc').1]; simp⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hc_notRH, h3] at hle; change 4 ≤ dc.ctx.degR dc.R x₂ at hle; omega
    rcases dc.c_classify hcR with ⟨y, hyA, hyH3, _, _⟩ | ⟨hAc2, hall⟩
    · rw [hH3eq] at hyH3; rcases mem_insert.mp hyH3 with h1 | h2
      · exact hno_x1 (h1 ▸ hyA)
      · exact hno_x2 ((mem_singleton.mp h2) ▸ hyA)
    · have hsub : dc.ctx.A c ⊆ {dc.ctx.s, u} := fun y hyA => by
        by_cases hys : y = dc.ctx.s
        · exact mem_insert.mpr (Or.inl hys)
        · have hym : y ∈ dc.ctx.P \ {dc.ctx.s, x₁, x₂} := mem_sdiff.mpr ⟨dc.ctx.hAsub c hyA, fun hm => by
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h | h
            · exact hys h
            · exact hno_x1 (h ▸ hyA)
            · exact hno_x2 (h ▸ hyA)⟩
          rw [huEq, mem_singleton] at hym; exact mem_insert_of_mem (mem_singleton.mpr hym)
      have hAceq : dc.ctx.A c = {dc.ctx.s, u} := eq_of_subset_of_card_le hsub (by rw [card_pair hu_nes.symm, hAc2])
      have := (hall dc.ctx.s (by rw [hAceq]; simp)).1; omega
  have hRH_le2 : RH.card ≤ 2 := by
    have hsub : RH ⊆ dc.R.filter fun c => x₁ ∈ dc.ctx.A c := fun c hc =>
      mem_filter.mpr ⟨(mem_sdiff.mp hc).1, by rw [(hRH_eq c hc).1]; simp⟩
    have hle := card_le_card hsub; change RH.card ≤ dc.ctx.degR dc.R x₁ at hle; omega
  have hR_ne3 : dc.R.card ≠ 3 := fun hR3 => by
    have hx1_all : ∀ c ∈ dc.R, x₁ ∈ dc.ctx.A c := fun c hcR => by
      have heq := eq_of_subset_of_card_le (filter_subset (fun c' => x₁ ∈ dc.ctx.A c') dc.R) (by change dc.R.card ≤ dc.ctx.degR dc.R x₁; omega)
      have hm : c ∈ dc.R.filter (fun c' => x₁ ∈ dc.ctx.A c') := heq.symm ▸ hcR; exact (mem_filter.mp hm).2
    have hx2_all : ∀ c ∈ dc.R, x₂ ∈ dc.ctx.A c := fun c hcR => by
      have heq := eq_of_subset_of_card_le (filter_subset (fun c' => x₂ ∈ dc.ctx.A c') dc.R) (by change dc.R.card ≤ dc.ctx.degR dc.R x₂; omega)
      have hm : c ∈ dc.R.filter (fun c' => x₂ ∈ dc.ctx.A c') := heq.symm ▸ hcR; exact (mem_filter.mp hm).2
    have hsub : dc.ctx.PR dc.R ⊆ {x₁, x₂} := fun y hy => by
      rcases mem_biUnion.mp hy with ⟨c, hcR, hyA⟩
      have hAceq : dc.ctx.A c = {x₁, x₂} := (eq_of_subset_of_card_le
        (insert_subset (hx1_all c hcR) (singleton_subset_iff.mpr (hx2_all c hcR)))
        (by rw [card_pair hx12]; exact dc.R_Ac_le2 hcR)).symm
      exact hAceq ▸ hyA
    have := (card_le_card hsub).trans (by rw [card_pair hx12]); have := dc.hPR3; omega
  have hU_le2 : (Rstar ∪ Ru).card ≤ 2 := (card_union_le Rstar Ru).trans (by omega)
  have hcard_split : RH.card + (Rstar ∪ Ru).card = dc.R.card := card_sdiff_add_card_eq_card hU_subR
  have hR4 : dc.R.card = 4 := by have := dc.R_ge3; omega
  have hRH_2 : RH.card = 2 := by omega
  have hU_eq2 : (Rstar ∪ Ru).card = 2 := by omega
  have hRs1 : Rstar.card = 1 := by have := card_union_le Rstar Ru; omega
  have hRu1 : Ru.card = 1 := by have := card_union_le Rstar Ru; omega
  obtain ⟨cs, hcsEq⟩ := card_eq_one.mp hRs1
  obtain ⟨cu, hcuEq⟩ := card_eq_one.mp hRu1
  have hcs_m : cs ∈ Rstar := by rw [hcsEq]; exact mem_singleton_self cs
  have hcu_m : cu ∈ Ru := by rw [hcuEq]; exact mem_singleton_self cu
  have hcsR := (mem_filter.mp hcs_m).1; have hcuR := (mem_filter.mp hcu_m).1
  have hne_su : cs ≠ cu := fun heq => by
    rw [heq] at hcsEq; rw [hcsEq, hcuEq, union_idempotent, card_singleton] at hU_eq2; omega
  have huAcu := (mem_filter.mp hcu_m).2.1
  have hcu_b1 : dc.ctx.degR dc.R u = 2 := by
    rcases dc.c_classify hcuR with ⟨y, hyA, hyH3, _, hyav2⟩ | ⟨_, hall⟩
    · have hy5 : y ∈ dc.ctx.S 5 := by rw [hH3eq] at hyH3; rcases mem_insert.mp hyH3 with h1 | h2; exact h1 ▸ hx1_5; exact (mem_singleton.mp h2) ▸ hx2_5
      have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) y (mem_inter.mpr ⟨dc.ctx.hAsub cu hyA, hy5⟩) cu (mem_erase.mp (dc.R_sub_H hcuR)).1
      have hcu_in : cu ∈ Rstar := mem_filter.mpr ⟨hcuR, heq.trans hyav2⟩
      rw [hcsEq, mem_singleton] at hcu_in; exact absurd hcu_in.symm hne_su
    · exact ((hall u huAcu).2.2 hu_notH3).1
  have huAcs : u ∈ dc.ctx.A cs := by
    obtain ⟨c', hc'm, hc'ne⟩ := exists_mem_ne (by dsimp only [Ctx6.degR] at hcu_b1; omega : 1 < (dc.R.filter fun c => u ∈ dc.ctx.A c).card) cu
    have hc'R := (mem_filter.mp hc'm).1; have huA' := (mem_filter.mp hc'm).2
    by_cases hc'RH : c' ∈ RH
    · rw [(hRH_eq c' hc'RH).1] at huA'; rcases mem_insert.mp huA' with h1 | h2
      · exact absurd h1 hu_nx1
      · exact absurd (mem_singleton.mp h2) hu_nx2
    · have hc'U : c' ∈ Rstar ∪ Ru := by by_contra hnot; exact hc'RH (mem_sdiff.mpr ⟨hc'R, hnot⟩)
      rcases mem_union.mp hc'U with h1 | h2
      · rw [hcsEq, mem_singleton] at h1; exact h1 ▸ huA'
      · rw [hcuEq, mem_singleton] at h2; exact absurd h2 hc'ne
  have hsAcs : dc.ctx.s ∈ dc.ctx.A cs := by
    have hHR1 : (dc.H \ dc.R).card = 1 := by rw [card_sdiff_of_subset dc.R_sub_H, dc.H_card, hR4]
    have hsR_pos : 1 ≤ dc.ctx.degR dc.R dc.ctx.s := by
      have hsub : dc.H.filter (fun c => dc.ctx.s ∈ dc.ctx.A c) ⊆ (dc.R.filter fun c => dc.ctx.s ∈ dc.ctx.A c) ∪ (dc.H \ dc.R) :=
        fun c hc => by
          by_cases hcR : c ∈ dc.R
          · exact mem_union_left _ (mem_filter.mpr ⟨hcR, (mem_filter.mp hc).2⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hc).1, hcR⟩)
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      change dc.degH dc.ctx.s ≤ dc.ctx.degR dc.R dc.ctx.s + (dc.H \ dc.R).card at hle; omega
    obtain ⟨c', hc'm⟩ := card_pos.mp hsR_pos
    have hc'R := (mem_filter.mp hc'm).1; have hsA' := (mem_filter.mp hc'm).2
    have hc'st : c' ∈ Rstar := mem_filter.mpr ⟨hc'R, hs_inR_low c' hc'R hsA'⟩
    rw [hcsEq, mem_singleton] at hc'st; exact hc'st ▸ hsA'
  have hAcs_su : dc.ctx.A cs = {dc.ctx.s, u} := (eq_of_subset_of_card_le
    (insert_subset hsAcs (singleton_subset_iff.mpr huAcs)) (by rw [card_pair hu_nes.symm]; exact dc.R_Ac_le2 hcsR)).symm
  have hx1Acu : x₁ ∈ dc.ctx.A cu := by
    by_contra hnx1
    have hsub : dc.R.filter (fun c => x₁ ∈ dc.ctx.A c) ⊆ RH := fun c hc => by
      have hcR := (mem_filter.mp hc).1; have hx1A := (mem_filter.mp hc).2
      refine mem_sdiff.mpr ⟨hcR, fun hU => ?_⟩
      rcases mem_union.mp hU with h1 | h2
      · rw [hcsEq, mem_singleton] at h1; rw [h1, hAcs_su] at hx1A
        rcases mem_insert.mp hx1A with h | h; exact hx1_ne_s h; exact hu_nx1 (mem_singleton.mp h).symm
      · rw [hcuEq, mem_singleton] at h2; exact hnx1 (h2 ▸ hx1A)
    have := card_le_card hsub; change dc.ctx.degR dc.R x₁ ≤ RH.card at this; omega
  have hx2Acu : x₂ ∈ dc.ctx.A cu := by
    by_contra hnx2
    have hsub : dc.R.filter (fun c => x₂ ∈ dc.ctx.A c) ⊆ RH := fun c hc => by
      have hcR := (mem_filter.mp hc).1; have hx2A := (mem_filter.mp hc).2
      refine mem_sdiff.mpr ⟨hcR, fun hU => ?_⟩
      rcases mem_union.mp hU with h1 | h2
      · rw [hcsEq, mem_singleton] at h1; rw [h1, hAcs_su] at hx2A
        rcases mem_insert.mp hx2A with h | h; exact hx2_ne_s h; exact hu_nx2 (mem_singleton.mp h).symm
      · rw [hcuEq, mem_singleton] at h2; exact hnx2 (h2 ▸ hx2A)
    have := card_le_card hsub; change dc.ctx.degR dc.R x₂ ≤ RH.card at this; omega
  have hle3 := card_le_card (insert_subset huAcu (insert_subset hx1Acu (singleton_subset_iff.mpr hx2Acu)))
  rw [card_insert_of_notMem (by simp [hu_nx1, hu_nx2]), card_pair hx12] at hle3
  have := dc.R_Ac_le2 hcuR; omega

/-- Step 6d: `|H3| = 2` with `K = 2` (`H3 = {v2, u10}`, `v2 ∈ S 5`, `d2 u10 = 10`). -/
private lemma contra_H3_2_K2 {v2 u10 : Fin 13} (hvu : v2 ≠ u10) (hH3_vu : dc.H3 = {v2, u10})
    (hs5 : dc.ctx.s ∈ dc.ctx.S 5) (hv25 : v2 ∈ dc.ctx.S 5) (hu10_10 : dc.ctx.d2 u10 = 10) : False := by
  have hv2H3 : v2 ∈ dc.H3 := by rw [hH3_vu]; simp
  have hu10H3 : u10 ∈ dc.H3 := by rw [hH3_vu]; simp
  have hv2P := (mem_filter.mp hv2H3).1; have hu10P := (mem_filter.mp hu10H3).1
  have hv2s : v2 ≠ dc.ctx.s := ((dc.degH_le3 hv2P).2.mp (mem_filter.mp hv2H3).2).1
  have hu10s : u10 ≠ dc.ctx.s := ((dc.degH_le3 hu10P).2.mp (mem_filter.mp hu10H3).2).1
  have hs9 := (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.1
  have hs_deg2 : dc.degH dc.ctx.s = 2 := by
    have hdeq := dc.degH_eq dc.ctx.hsP; rw [if_pos hs5] at hdeq
    dsimp only [Ctx6.need] at hdeq; rw [if_pos rfl] at hdeq; omega
  have hP_rem : (dc.ctx.P \ {dc.ctx.s, v2, u10}).card = 1 := by
    have hsub : ({dc.ctx.s, v2, u10} : Block13) ⊆ dc.ctx.P := insert_subset dc.ctx.hsP (insert_subset hv2P (singleton_subset_iff.mpr hu10P))
    rw [card_sdiff_of_subset hsub, dc.hP4, card_insert_of_notMem (by simp [hv2s.symm, hu10s.symm]), card_pair hvu]
  obtain ⟨u8, hu8Eq⟩ := card_eq_one.mp hP_rem
  have hu8m : u8 ∈ dc.ctx.P \ {dc.ctx.s, v2, u10} := by rw [hu8Eq]; exact mem_singleton_self u8
  have hu8P := (mem_sdiff.mp hu8m).1
  have hu8s : u8 ≠ dc.ctx.s := fun h => (mem_sdiff.mp hu8m).2 (by simp [h])
  have hu8_8 : dc.ctx.d2 u8 = 8 := by
    have hPeq : insert u8 {dc.ctx.s, v2, u10} = dc.ctx.P := eq_of_subset_of_card_le
      (insert_subset hu8P (insert_subset dc.ctx.hsP (insert_subset hv2P (singleton_subset_iff.mpr hu10P))))
      (by rw [card_insert_of_notMem (mem_sdiff.mp hu8m).2, card_insert_of_notMem (by simp [hv2s.symm, hu10s.symm]), card_pair hvu, dc.hP4])
    have hsum := dc.Pprof.1
    rw [← hPeq, sum_insert (mem_sdiff.mp hu8m).2, sum_insert (by simp [hv2s.symm, hu10s.symm]), sum_pair hvu,
      hs9, (dc.S5p.1 v2 (mem_inter.mpr ⟨hv2P, hv25⟩)).2.2.1, hu10_10] at hsum
    have := (mem_filter.mp hu8P).2; omega
  have hu8_deg1 : dc.degH u8 = 1 := by
    have hdeq := dc.degH_eq hu8P; rw [if_neg (dc.not_S5_of_d2_ne9 hu8P (by omega))] at hdeq
    dsimp only [Ctx6.need] at hdeq; rw [if_neg hu8s] at hdeq; omega
  let Rstar := dc.R.filter fun c => dc.ctx.avail dc.ctx.s c = 2
  let R10 := dc.R.filter fun c => u10 ∈ dc.ctx.A c ∧ dc.ctx.avail u10 c = 2
  have hRstar_le1 : Rstar.card ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    have hp := dc.pair_lb dc.ctx.hsP (dc.R_sub_H (mem_filter.mp hc1).1) (dc.R_sub_H (mem_filter.mp hc2).1) hne
      ((dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c₁ (mem_erase.mp (dc.R_sub_H (mem_filter.mp hc1).1)).1)
      ((dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c₂ (mem_erase.mp (dc.R_sub_H (mem_filter.mp hc2).1)).1)
    have := (mem_filter.mp hc1).2; have := (mem_filter.mp hc2).2; omega
  have hR10_le1 : R10.card ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt1
    exact hne (dc.slot_uniq hu10P (mem_filter.mp hc1).1 (mem_filter.mp hc2).1
      (mem_filter.mp hc1).2.1 (mem_filter.mp hc2).2.1 (mem_filter.mp hc1).2.2 (mem_filter.mp hc2).2.2 (by omega))
  let RH := dc.R \ (Rstar ∪ R10)
  have hRH_eq : ∀ c ∈ RH, dc.ctx.A c = {v2, u10} ∧ dc.ctx.degR dc.R v2 = 3 ∧ dc.ctx.degR dc.R u10 = 3 := by
    intro c hc
    have hcR := (mem_sdiff.mp hc).1; have hnot := (mem_sdiff.mp hc).2
    have hnot_star : dc.ctx.avail dc.ctx.s c ≠ 2 := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hcR, h⟩))
    have hnot_10 : ¬ (u10 ∈ dc.ctx.A c ∧ dc.ctx.avail u10 c = 2) := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hcR, h⟩))
    rcases dc.c_classify hcR with ⟨y, hyA, hyH3, _, hyav2⟩ | ⟨hAc2, hall⟩
    · rw [hH3_vu] at hyH3; rcases mem_insert.mp hyH3 with h1 | h2
      · rw [h1] at hyav2
        have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) v2 (mem_inter.mpr ⟨hv2P, hv25⟩) c (mem_erase.mp (dc.R_sub_H hcR)).1
        exact absurd (heq.trans hyav2) hnot_star
      · rw [mem_singleton.mp h2] at hyA hyav2; exact absurd ⟨hyA, hyav2⟩ hnot_10
    · have hsub : dc.ctx.A c ⊆ {v2, u10} := fun y hyA => by
        have hyP := dc.ctx.hAsub c hyA
        by_cases hyH3 : y ∈ dc.H3
        · rw [← hH3_vu]; exact hyH3
        · have hy := (hall y hyA).2.2 hyH3
          by_cases hys : y = dc.ctx.s
          · exact absurd (hys ▸ hy.2.1) hnot_star
          · have hy8 : y = u8 := by
              have hym : y ∈ dc.ctx.P \ {dc.ctx.s, v2, u10} := mem_sdiff.mpr ⟨hyP, fun hm => by
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with h | h | h
                · exact hys h
                · exact hyH3 (h ▸ hv2H3)
                · exact hyH3 (h ▸ hu10H3)⟩
              rw [hu8Eq, mem_singleton] at hym; exact hym
            have := hy8 ▸ hy.2.2; omega
      have hAceq : dc.ctx.A c = {v2, u10} := eq_of_subset_of_card_le hsub (by rw [card_pair hvu, hAc2])
      have hv2_av3 : 3 ≤ dc.ctx.avail v2 c := by
        have h1 := dc.all_av2 hcR (by rw [hAceq]; simp : v2 ∈ dc.ctx.A c)
        have heq := dc.S5p.2 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩) v2 (mem_inter.mpr ⟨hv2P, hv25⟩) c (mem_erase.mp (dc.R_sub_H hcR)).1
        omega
      have hu10_av3 : 3 ≤ dc.ctx.avail u10 c := by
        have h1 := dc.all_av2 hcR (by rw [hAceq]; simp : u10 ∈ dc.ctx.A c)
        have hne2 : dc.ctx.avail u10 c ≠ 2 := fun h => hnot_10 ⟨by rw [hAceq]; simp, h⟩
        omega
      have h1 := (hall v2 (by rw [hAceq]; simp)).2.1
      have h2 := (hall u10 (by rw [hAceq]; simp)).2.1
      have := dc.degR_le_degH v2; have := (dc.degH_le3 hv2P).1
      have := dc.degR_le_degH u10; have := (dc.degH_le3 hu10P).1
      exact ⟨hAceq, by omega, by omega⟩
  have hU_subR : Rstar ∪ R10 ⊆ dc.R := union_subset (filter_subset _ _) (filter_subset _ _)
  have hRH_pos : 1 ≤ RH.card := by
    have hu_le2 : (Rstar ∪ R10).card ≤ 2 := (card_union_le Rstar R10).trans (by omega)
    have hsp := card_sdiff_add_card_eq_card hU_subR; change RH.card + (Rstar ∪ R10).card = dc.R.card at hsp
    have := dc.R_ge3; omega
  obtain ⟨cH, hcH_m⟩ := card_pos.mp hRH_pos
  have hv2_degR3 := (hRH_eq cH hcH_m).2.1
  have hu10_degR3 := (hRH_eq cH hcH_m).2.2
  have hRH_ne3 : RH.card ≠ 3 := by
    intro h3
    have hex_c : ∃ c ∈ Rstar ∪ R10, True := by
      by_contra hall; push Not at hall
      have hR_eq : dc.R = RH := by ext c; simp only [RH, mem_sdiff]; exact ⟨fun hcR => ⟨hcR, fun hm => hall c hm⟩, fun h => h.1⟩
      have hsub : dc.ctx.PR dc.R ⊆ {v2, u10} := fun y hy => by
        rcases mem_biUnion.mp hy with ⟨c, hcR, hyA⟩
        rw [(hRH_eq c (hR_eq ▸ hcR)).1] at hyA; exact hyA
      have := (card_le_card hsub).trans (by rw [card_pair hvu]); have := dc.hPR3; omega
    obtain ⟨c, hcU, _⟩ := hex_c
    have hcR : c ∈ dc.R := hU_subR hcU
    have hc_notRH : c ∉ RH := fun h => (mem_sdiff.mp h).2 hcU
    have hno_v2 : v2 ∉ dc.ctx.A c := fun h => by
      have hsub : insert c RH ⊆ dc.R.filter fun c' => v2 ∈ dc.ctx.A c' :=
        insert_subset (mem_filter.mpr ⟨hcR, h⟩)
          (fun c' hc' => mem_filter.mpr ⟨(mem_sdiff.mp hc').1, by rw [(hRH_eq c' hc').1]; simp⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hc_notRH, h3] at hle; change 4 ≤ dc.ctx.degR dc.R v2 at hle; omega
    have hno_u10 : u10 ∉ dc.ctx.A c := fun h => by
      have hsub : insert c RH ⊆ dc.R.filter fun c' => u10 ∈ dc.ctx.A c' :=
        insert_subset (mem_filter.mpr ⟨hcR, h⟩)
          (fun c' hc' => mem_filter.mpr ⟨(mem_sdiff.mp hc').1, by rw [(hRH_eq c' hc').1]; simp⟩)
      have hle := card_le_card hsub; rw [card_insert_of_notMem hc_notRH, h3] at hle; change 4 ≤ dc.ctx.degR dc.R u10 at hle; omega
    rcases dc.c_classify hcR with ⟨y, hyA, hyH3, _, _⟩ | ⟨hAc2, hall⟩
    · rw [hH3_vu] at hyH3; rcases mem_insert.mp hyH3 with h1 | h2
      · exact hno_v2 (h1 ▸ hyA)
      · exact hno_u10 ((mem_singleton.mp h2) ▸ hyA)
    · have hsub : dc.ctx.A c ⊆ {dc.ctx.s, u8} := fun y hyA => by
        by_cases hys : y = dc.ctx.s
        · exact mem_insert.mpr (Or.inl hys)
        · have hym : y ∈ dc.ctx.P \ {dc.ctx.s, v2, u10} := mem_sdiff.mpr ⟨dc.ctx.hAsub c hyA, fun hm => by
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h | h
            · exact hys h
            · exact hno_v2 (h ▸ hyA)
            · exact hno_u10 (h ▸ hyA)⟩
          rw [hu8Eq, mem_singleton] at hym; exact mem_insert_of_mem (mem_singleton.mpr hym)
      have hAceq : dc.ctx.A c = {dc.ctx.s, u8} := eq_of_subset_of_card_le hsub (by rw [card_pair hu8s.symm, hAc2])
      have := (hall u8 (by rw [hAceq]; simp)).1; have := dc.degR_le_degH u8; omega
  have hRH_le2 : RH.card ≤ 2 := by
    have hsub : RH ⊆ dc.R.filter fun c => v2 ∈ dc.ctx.A c := fun c hc =>
      mem_filter.mpr ⟨(mem_sdiff.mp hc).1, by rw [(hRH_eq c hc).1]; simp⟩
    have := card_le_card hsub; change RH.card ≤ dc.ctx.degR dc.R v2 at this; omega
  have hR_ne3 : dc.R.card ≠ 3 := fun hR3 => by
    have hv2_all : ∀ c ∈ dc.R, v2 ∈ dc.ctx.A c := fun c hcR => by
      have heq := eq_of_subset_of_card_le (filter_subset (fun c' => v2 ∈ dc.ctx.A c') dc.R) (by change dc.R.card ≤ dc.ctx.degR dc.R v2; omega)
      have hm : c ∈ dc.R.filter (fun c' => v2 ∈ dc.ctx.A c') := heq.symm ▸ hcR; exact (mem_filter.mp hm).2
    have hu10_all : ∀ c ∈ dc.R, u10 ∈ dc.ctx.A c := fun c hcR => by
      have heq := eq_of_subset_of_card_le (filter_subset (fun c' => u10 ∈ dc.ctx.A c') dc.R) (by change dc.R.card ≤ dc.ctx.degR dc.R u10; omega)
      have hm : c ∈ dc.R.filter (fun c' => u10 ∈ dc.ctx.A c') := heq.symm ▸ hcR; exact (mem_filter.mp hm).2
    have hsub : dc.ctx.PR dc.R ⊆ {v2, u10} := fun y hy => by
      rcases mem_biUnion.mp hy with ⟨c, hcR, hyA⟩
      have hAceq : dc.ctx.A c = {v2, u10} := (eq_of_subset_of_card_le
        (insert_subset (hv2_all c hcR) (singleton_subset_iff.mpr (hu10_all c hcR)))
        (by rw [card_pair hvu]; exact dc.R_Ac_le2 hcR)).symm
      exact hAceq ▸ hyA
    have := (card_le_card hsub).trans (by rw [card_pair hvu]); have := dc.hPR3; omega
  have hU_le2 : (Rstar ∪ R10).card ≤ 2 := (card_union_le Rstar R10).trans (by omega)
  have hcard_split : RH.card + (Rstar ∪ R10).card = dc.R.card := card_sdiff_add_card_eq_card hU_subR
  have hR4 : dc.R.card = 4 := by have := dc.R_ge3; omega
  have hRH_2 : RH.card = 2 := by omega
  have hU_eq2 : (Rstar ∪ R10).card = 2 := by omega
  have hR10_1 : R10.card = 1 := by have := card_union_le Rstar R10; omega
  obtain ⟨c10, hc10Eq⟩ := card_eq_one.mp hR10_1
  have hc10_m : c10 ∈ R10 := by rw [hc10Eq]; exact mem_singleton_self c10
  have hc10R := (mem_filter.mp hc10_m).1
  have hu10A10 := (mem_filter.mp hc10_m).2.1
  have hu10_av2 := (mem_filter.mp hc10_m).2.2
  have hH_le2 : ∀ c' ∈ dc.H, (dc.ctx.A c').card ≤ 2 := fun c' hc'H => by
    by_cases hc'R : c' ∈ dc.R
    · exact dc.R_Ac_le2 hc'R
    · have hno_v2 : v2 ∉ dc.ctx.A c' := fun h => by
        have hsub : insert c' (dc.R.filter fun x => v2 ∈ dc.ctx.A x) ⊆ dc.H.filter fun x => v2 ∈ dc.ctx.A x :=
          insert_subset (mem_filter.mpr ⟨hc'H, h⟩) (fun x hx => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem (fun hm => hc'R (mem_filter.mp hm).1)] at hle
        have := (dc.degH_le3 hv2P).1; change dc.ctx.degR dc.R v2 + 1 ≤ dc.degH v2 at hle; omega
      have hno_u10 : u10 ∉ dc.ctx.A c' := fun h => by
        have hsub : insert c' (dc.R.filter fun x => u10 ∈ dc.ctx.A x) ⊆ dc.H.filter fun x => u10 ∈ dc.ctx.A x :=
          insert_subset (mem_filter.mpr ⟨hc'H, h⟩) (fun x hx => mem_filter.mpr ⟨dc.R_sub_H (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub; rw [card_insert_of_notMem (fun hm => hc'R (mem_filter.mp hm).1)] at hle
        have := (dc.degH_le3 hu10P).1; change dc.ctx.degR dc.R u10 + 1 ≤ dc.degH u10 at hle; omega
      have hsub : dc.ctx.A c' ⊆ {dc.ctx.s, u8} := fun y hy => by
        by_cases hys : y = dc.ctx.s
        · exact mem_insert.mpr (Or.inl hys)
        · have hym : y ∈ dc.ctx.P \ {dc.ctx.s, v2, u10} := mem_sdiff.mpr ⟨dc.ctx.hAsub c' hy, fun hm => by
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h | h
            · exact hys h
            · exact hno_v2 (h ▸ hy)
            · exact hno_u10 (h ▸ hy)⟩
          rw [hu8Eq, mem_singleton] at hym; exact mem_insert_of_mem (mem_singleton.mpr hym)
      exact (card_le_card hsub).trans (by rw [card_pair hu8s.symm])
  have hAc10_1 : (dc.ctx.A c10).card = 1 := by
    obtain ⟨c', hc'F⟩ := card_pos.mp (by have := (dc.F_ge hu10P).1; omega : 0 < (dc.F u10).card)
    have hge := (dc.sw_cor hu10P (dc.R_sub_H hc10R) hc'F hu10A10).2.2.2.2.2.1 (by omega)
    have hle2 := hH_le2 c' (mem_filter.mp hc'F).1
    have hpos := card_pos.mpr ⟨u10, hu10A10⟩; omega
  have hAc10_eq : dc.ctx.A c10 = {u10} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu10A10) (by rw [hAc10_1, card_singleton])).symm
  have hRs1 : Rstar.card = 1 := by have := card_union_le Rstar R10; omega
  obtain ⟨cs, hcsEq⟩ := card_eq_one.mp hRs1
  have hcs_m : cs ∈ Rstar := by rw [hcsEq]; exact mem_singleton_self cs
  have hcsR := (mem_filter.mp hcs_m).1; have hs_av2 := (mem_filter.mp hcs_m).2
  have hne_s10 : cs ≠ c10 := fun heq => by
    rw [heq] at hcsEq; rw [hcsEq, hc10Eq, union_idempotent, card_singleton] at hU_eq2; omega
  have hsum9 : ∑ c ∈ dc.H, (dc.ctx.A c).card = 9 := by
    rw [← dc.sum_degH]
    have hPeq : insert u8 {dc.ctx.s, v2, u10} = dc.ctx.P := eq_of_subset_of_card_le
      (insert_subset hu8P (insert_subset dc.ctx.hsP (insert_subset hv2P (singleton_subset_iff.mpr hu10P))))
      (by rw [card_insert_of_notMem (mem_sdiff.mp hu8m).2, card_insert_of_notMem (by simp [hv2s.symm, hu10s.symm]), card_pair hvu, dc.hP4])
    rw [← hPeq, sum_insert (mem_sdiff.mp hu8m).2, sum_insert (by simp [hv2s.symm, hu10s.symm]), sum_pair hvu,
      hu8_deg1, hs_deg2, (dc.degH_le3 hv2P).2.mpr ⟨hv2s, Or.inl hv25⟩,
      (dc.degH_le3 hu10P).2.mpr ⟨hu10s, Or.inr hu10_10⟩]
    rfl
  have hAcs2 : (dc.ctx.A cs).card = 2 := by
    have hHR1 : (dc.H \ dc.R).card = 1 := by rw [card_sdiff_of_subset dc.R_sub_H, dc.H_card, hR4]
    obtain ⟨c5, hc5Eq⟩ := card_eq_one.mp hHR1
    have hc5m : c5 ∈ dc.H \ dc.R := by rw [hc5Eq]; exact mem_singleton_self c5
    have hcs_notRH : cs ∉ RH := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hcs_m)
    have hc10_notRH : c10 ∉ RH := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hc10_m)
    have hcs_not_ins : cs ∉ insert c10 RH := fun h => by rcases mem_insert.mp h with h1 | h2; exact hne_s10 h1; exact hcs_notRH h2
    have hR_eq : dc.R = insert cs (insert c10 RH) := (eq_of_subset_of_card_le
      (insert_subset hcsR (insert_subset hc10R sdiff_subset))
      (by rw [card_insert_of_notMem hcs_not_ins, card_insert_of_notMem hc10_notRH, hRH_2, hR4])).symm
    have hpart := sum_sdiff dc.R_sub_H (f := fun c => (dc.ctx.A c).card)
    rw [hc5Eq, sum_singleton, hR_eq,
      sum_insert hcs_not_ins, sum_insert hc10_notRH,
      sum_congr rfl (fun c hc => by rw [(hRH_eq c hc).1, card_pair hvu]),
      sum_const, smul_eq_mul, hRH_2, hAc10_1] at hpart
    have hc5_le2 := hH_le2 c5 (mem_sdiff.mp hc5m).1
    have hcs_le2 := dc.R_Ac_le2 hcsR; omega
  have hsAcs : dc.ctx.s ∈ dc.ctx.A cs := by
    have hHR1 : (dc.H \ dc.R).card = 1 := by rw [card_sdiff_of_subset dc.R_sub_H, dc.H_card, hR4]
    by_contra hns
    have hsub : dc.H.filter (fun c => dc.ctx.s ∈ dc.ctx.A c) ⊆ dc.H \ dc.R := fun c hc => by
      refine mem_sdiff.mpr ⟨(mem_filter.mp hc).1, fun hcR => ?_⟩
      have hsAc := (mem_filter.mp hc).2
      by_cases hcRH : c ∈ RH
      · rw [(hRH_eq c hcRH).1] at hsAc; rcases mem_insert.mp hsAc with h1 | h2
        · exact hv2s h1.symm
        · exact hu10s (mem_singleton.mp h2).symm
      · have hcU : c ∈ Rstar ∪ R10 := by by_contra hn; exact hcRH (mem_sdiff.mpr ⟨hcR, hn⟩)
        rcases mem_union.mp hcU with h1 | h2
        · rw [hcsEq, mem_singleton] at h1; exact hns (h1 ▸ hsAc)
        · rw [hc10Eq, mem_singleton] at h2; rw [h2, hAc10_eq, mem_singleton] at hsAc; exact hu10s hsAc.symm
    have := card_le_card hsub; change dc.degH dc.ctx.s ≤ (dc.H \ dc.R).card at this; omega
  have hc10Fs : c10 ∈ dc.F dc.ctx.s := mem_filter.mpr ⟨dc.R_sub_H hc10R,
    (dc.S5p.1 dc.ctx.s (mem_inter.mpr ⟨dc.ctx.hsP, hs5⟩)).2.2.2 c10 (mem_erase.mp (dc.R_sub_H hc10R)).1,
    fun h => by rw [hAc10_eq, mem_singleton] at h; exact hu10s h.symm⟩
  have hle := (dc.sw_cor dc.ctx.hsP (dc.R_sub_H hcsR) hc10Fs hsAcs).2.2.2.2.1 (by omega)
  omega

/-- Master DC1 contradiction (`|PR R| ≥ 3` is impossible). -/
private lemma contra (dc : DC1Ctx) : False := by
  by_cases h0 : dc.H3.card = 0
  · exact dc.contra_H3_0 h0
  · by_cases h1 : dc.H3.card = 1
    · exact dc.contra_H3_1 h1
    · have h2 : dc.H3.card = 2 := by have := dc.H3_le2; omega
      obtain ⟨x₁, x₂, hx12, hH3eq⟩ := card_eq_two.mp h2
      have hx1H3 : x₁ ∈ dc.H3 := by rw [hH3eq]; simp
      have hx2H3 : x₂ ∈ dc.H3 := by rw [hH3eq]; simp
      have hx1P := (mem_filter.mp hx1H3).1; have hx2P := (mem_filter.mp hx2H3).1
      have hex_S5 : x₁ ∈ dc.ctx.S 5 ∨ x₂ ∈ dc.ctx.S 5 := by
        by_contra hno; push Not at hno
        have h10_1 : dc.ctx.d2 x₁ = 10 := by
          rcases ((dc.degH_le3 hx1P).2.mp (mem_filter.mp hx1H3).2).2 with h5 | h10; exact absurd h5 hno.1; exact h10
        have h10_2 : dc.ctx.d2 x₂ = 10 := by
          rcases ((dc.degH_le3 hx2P).2.mp (mem_filter.mp hx2H3).2).2 with h5 | h10; exact absurd h5 hno.2; exact h10
        have hle := card_le_card (show ({x₁, x₂} : Block13) ⊆ dc.ctx.P.filter fun v => dc.ctx.d2 v = 10 from
          insert_subset (mem_filter.mpr ⟨hx1P, h10_1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx2P, h10_2⟩)))
        rw [card_pair hx12] at hle; have := dc.Pprof.2.2.2; omega
      have hs5 : dc.ctx.s ∈ dc.ctx.S 5 := by
        rcases hex_S5 with h1 | h2
        · exact dc.hs_c5 ⟨x₁, mem_inter.mpr ⟨hx1P, h1⟩⟩
        · exact dc.hs_c5 ⟨x₂, mem_inter.mpr ⟨hx2P, h2⟩⟩
      by_cases hboth5 : x₁ ∈ dc.ctx.S 5 ∧ x₂ ∈ dc.ctx.S 5
      · exact dc.contra_H3_2_K3 hx12 hH3eq hs5 hboth5.1 hboth5.2
      · rcases hex_S5 with h1 | h2
        · have h2n : x₂ ∉ dc.ctx.S 5 := fun h => hboth5 ⟨h1, h⟩
          have hx2_10 : dc.ctx.d2 x₂ = 10 := by
            rcases ((dc.degH_le3 hx2P).2.mp (mem_filter.mp hx2H3).2).2 with h5 | h10; exact absurd h5 h2n; exact h10
          exact dc.contra_H3_2_K2 hx12 hH3eq hs5 h1 hx2_10
        · have h1n : x₁ ∉ dc.ctx.S 5 := fun h => hboth5 ⟨h, h2⟩
          have hx1_10 : dc.ctx.d2 x₁ = 10 := by
            rcases ((dc.degH_le3 hx1P).2.mp (mem_filter.mp hx1H3).2).2 with h5 | h10; exact absurd h5 h1n; exact h10
          exact dc.contra_H3_2_K2 hx12.symm (by rw [hH3eq, pair_comm]) hs5 h2 hx1_10

end DC1Ctx

namespace Ctx6

/-- Direct Case 1 `|PR R| ≥ 3` contradiction, via modular `DC1Ctx`. -/
private lemma pr3_contra_dc1 (ctx : Ctx6) {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ ctx.CanLast R c)
    (hcA : ctx.cA = 22) (hcAv : ctx.cAv = 21) (hfix : ctx.fix_mask = {5})
    (hP4 : ctx.P.card = 4) (hw0_8 : ctx.w 0 ≤ 8) (hw5_4 : ctx.w 5 = 4)
    (hA5 : ctx.A 5 = ctx.P \ ctx.S 5)
    (hs_c5 : (ctx.P ∩ ctx.S 5).Nonempty → ctx.s ∈ ctx.S 5)
    (hPR3 : 3 ≤ (ctx.PR R).card) : False :=
  (DC1Ctx.mk ctx R hRne hstuck hcA hcAv hfix hP4 hw0_8 hw5_4 hA5 hs_c5 hPR3).contra

/-- Build a full 6-color precover on `P` in Direct Case 1 via peeling to a stuck core `R`. -/
private lemma build_precover_dc1 (ctx : Ctx6)
    (hcA : ctx.cA = 22) (hcAv : ctx.cAv = 21) (hfix : ctx.fix_mask = {5})
    (hP4 : ctx.P.card = 4) (hw0_8 : ctx.w 0 ≤ 8) (hw5_4 : ctx.w 5 = 4)
    (hA5 : ctx.A 5 = ctx.P \ ctx.S 5)
    (hs_c5 : (ctx.P ∩ ctx.S 5).Nonempty → ctx.s ∈ ctx.S 5) :
    ∃ N0 : Fin 6 → Finset Block13,
      (∀ c, N0 c ⊆ ctx.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ B : ↑ctx.L3, ∀ e ∈ N0 (ctx.c3 B), Disjoint B.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v ∈ ctx.P, ctx.need v ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  obtain ⟨R, m, cols, hcols_inj, hcols_out, hcols_surj, hstuck, hpeel⟩ :=
    exists_peel_order_to_core ctx.CanLast
  have hbase : ∃ N_base : Fin 6 → Finset Block13,
      (∀ c, N_base c ⊆ ctx.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (ctx.S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ ctx.A c, ∃ e ∈ N_base c, v ∈ e) := by
    by_cases hRne : R.Nonempty
    · by_cases hPR1 : (ctx.PR R).card = 1
      · obtain ⟨v₀, hv0⟩ := card_eq_one.mp hPR1
        exact base_match_one_vertex ctx.L ctx.hlin ctx.S R ctx.A v₀
          (fun c hcR v hvA => hv0 ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
          (fun c _ hvA => ctx.not_mem_S_of_mem_A hvA)
          (fun c _ hvA => ctx.hAval c v₀ hvA)
          (ctx.pr1_ok hstuck hw0_8 hv0)
      · by_cases hPR2 : (ctx.PR R).card = 2
        · obtain ⟨v₁, v₂, hv12, hv12eq⟩ := card_eq_two.mp hPR2
          exact base_match_two_vertices ctx.L ctx.hlin ctx.S R ctx.A v₁ v₂ hv12
            (fun c hcR v hvA => hv12eq ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
            (fun c _ v hvA => ctx.not_mem_S_of_mem_A hvA)
            (Or.inr (ctx.pr2_dc1_ok hRne hstuck hcA hcAv hfix hP4 hw0_8 hw5_4 hA5 hv12 hv12eq))
        · have hPR_pos : 1 ≤ (ctx.PR R).card := by
            obtain ⟨c, hcR⟩ := hRne
            obtain ⟨v, hvA⟩ := ctx.A_nonempty_of_stuck hcR (hstuck c hcR)
            exact card_pos.mpr ⟨v, mem_biUnion.mpr ⟨c, hcR, hvA⟩⟩
          exact False.elim (ctx.pr3_contra_dc1 hRne hstuck hcA hcAv hfix hP4 hw0_8 hw5_4 hA5 hs_c5 (by omega))
    · rw [not_nonempty_iff_eq_empty] at hRne
      exact ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
        fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl,
        fun _ hc => absurd (hRne ▸ hc) (notMem_empty _)⟩
  obtain ⟨N_base, hNb_sub, hNb_match, hNb_disjS, hNb_pdisj, hNb_out, hNb_cov⟩ := hbase
  let needP : Fin 13 → ℕ := fun v => if v ∈ ctx.P then ctx.need v else 0
  have hneedP : ∀ v : Fin 13, needP v ≤
      (R.filter fun c => v ∈ ctx.A c).card + (univ.filter fun t : Fin m => v ∈ ctx.A (cols t)).card := by
    intro v; dsimp only [needP]; split_ifs with hvP
    · have himg_eq : (univ.filter fun t : Fin m => v ∈ ctx.A (cols t)).image cols =
          (univ \ R).filter fun c => v ∈ ctx.A c := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨hcols_out t, ht⟩
        · rintro ⟨hc_out, hvA⟩; obtain ⟨t, rfl⟩ := hcols_surj c hc_out; exact ⟨t, hvA, rfl⟩
      have hcard_img : (univ.filter fun t : Fin m => v ∈ ctx.A (cols t)).card =
          ((univ \ R).filter fun c => v ∈ ctx.A c).card := by
        rw [← himg_eq, card_image_of_injective _ hcols_inj]
      have hdisj : Disjoint (R.filter fun c => v ∈ ctx.A c) ((univ \ R).filter fun c => v ∈ ctx.A c) :=
        disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hunion : (R.filter fun c => v ∈ ctx.A c) ∪ ((univ \ R).filter fun c => v ∈ ctx.A c) =
          univ.filter fun c : Fin 6 => v ∈ ctx.A c := by
        ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hcR : c ∈ R <;> tauto
      rw [hcard_img, ← card_union_of_disjoint hdisj, hunion, ctx.hAdeg v hvP]
    · omega
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ ctx.A (cols t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + ((R.filter fun c => f i ∈ ctx.A c).card +
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ ctx.A (cols t')).card) ≤
        ((ctx.L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (ctx.S (cols t))).card := by
    intro t
    let U := R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols
    let prev : Fin 13 → ℕ := fun v =>
      (R.filter fun c => v ∈ ctx.A c).card + (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ ctx.A (cols t')).card
    have hprev_eq : ∀ v : Fin 13, (U.filter fun c' => c' ≠ cols t ∧ v ∈ ctx.A c').card = prev v := fun v => by
      have himg : (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ ctx.A (cols t')).image cols =
          ((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ ctx.A c' := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t', ⟨hlt, hvA⟩, rfl⟩
          exact ⟨⟨t', by omega, rfl⟩, fun h => by have := hcols_inj h; omega, hvA⟩
        · rintro ⟨⟨t', hle, rfl⟩, hne, hvA⟩
          have hlt : t'.1 < t.1 := by
            by_contra hge; exact hne (congrArg cols (Fin.ext (by omega)))
          exact ⟨t', ⟨hlt, hvA⟩, rfl⟩
      have hdisj : Disjoint (R.filter fun c' => v ∈ ctx.A c')
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ ctx.A c') :=
        disjoint_left.mpr fun c h1 h2 => by
          obtain ⟨t', _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
          exact hcols_out t' (mem_filter.mp h1).1
      have hunion : U.filter (fun c' => c' ≠ cols t ∧ v ∈ ctx.A c') =
          (R.filter fun c' => v ∈ ctx.A c') ∪
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ ctx.A c') := by
        ext c; simp only [U, mem_filter, mem_union]
        constructor
        · rintro ⟨hR | hI, hne, hvA⟩
          · exact Or.inl ⟨hR, hvA⟩
          · exact Or.inr ⟨hI, hne, hvA⟩
        · rintro (⟨hR, hvA⟩ | ⟨hI, hne, hvA⟩)
          · exact ⟨Or.inl hR, fun h => hcols_out t (h ▸ hR), hvA⟩
          · exact ⟨Or.inr hI, hne, hvA⟩
      rw [hunion, card_union_of_disjoint hdisj, ← himg, card_image_of_injective _ hcols_inj]
    let score : Fin 13 → ℕ := fun v => ctx.avail v (cols t) - prev v
    have hcnt : ∀ b : ℕ, ((ctx.A (cols t)).filter fun v => score v ≤ b).card ≤ b := fun b => by
      have heq : (ctx.A (cols t)).filter (fun v => score v ≤ b) =
          (ctx.A (cols t)).filter fun v => ctx.avail v (cols t) < (U.filter fun c' => c' ≠ cols t ∧ v ∈ ctx.A c').card + (b + 1) := by
        ext v; simp only [mem_filter, score, hprev_eq v]; exact and_congr_right fun _ => by omega
      rw [heq]; exact hpeel t b
    obtain ⟨r, f, hfinj, hfimg, hsc⟩ := exists_staircase_enum (ctx.A (cols t)) score hcnt
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hi := hsc i; dsimp only [score, prev, avail] at hi; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_from_base ctx.L ctx.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
      ctx.A hNb_cov cols hcols_inj hcols_out needP hneedP hstair
  refine ⟨N0, hN0_sub, hN0_match, fun B e he => ?_, hN0_pdisj, fun v hvP => by
    have := hN0_cov v; dsimp only [needP] at this; rw [if_pos hvP] at this; exact this⟩
  have hsub : B.1 ⊆ ctx.S (ctx.c3 B) := by
    rw [ctx.hS_def (ctx.c3 B)]
    exact subset_biUnion_of_mem (u := fun X : ↑ctx.L3 => X.1) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  exact (hN0_disjS (ctx.c3 B) e he).symm.mono_left hsub

end Ctx6

/-- Pure arithmetic: `∑ w_i = 38`, `∑ w_i^2 ≤ 252`, sorted `≥ 3`, `≠ 5`, `w5 ≤ 4` forces `w0 ≤ 8 ∧ 6 ≤ w4 ∧ w5 = 4`. -/
private lemma dc1_w_prof (w0 w1 w2 w3 w4 w5 : ℕ)
    (hsum : w0 + w1 + w2 + w3 + w4 + w5 = 38)
    (hsq : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2 ≤ 252)
    (h01 : w1 ≤ w0) (h12 : w2 ≤ w1) (h23 : w3 ≤ w2) (h34 : w4 ≤ w3) (h45 : w5 ≤ w4)
    (h5lo : 3 ≤ w5) (h5hi : w5 ≤ 4) (h4ne5 : w4 ≠ 5) :
    w0 ≤ 8 ∧ 6 ≤ w4 ∧ w5 = 4 := by
  have hz : (w0 : ℤ) + w1 + w2 + w3 + w4 + w5 = 38 := by omega
  have hqz : (w0 : ℤ)^2 + (w1 : ℤ)^2 + (w2 : ℤ)^2 + (w3 : ℤ)^2 + (w4 : ℤ)^2 + (w5 : ℤ)^2 ≤ 252 := by exact_mod_cast hsq
  have hw5_4 : w5 = 4 := by
    by_contra hne
    have h3 : (w5 : ℤ) = 3 := by omega
    have h1 : 0 ≤ ((w0 : ℤ) - 7)^2 + ((w1 : ℤ) - 7)^2 + ((w2 : ℤ) - 7)^2 + ((w3 : ℤ) - 7)^2 + ((w4 : ℤ) - 7)^2 := by positivity
    have h2 : ((w0 : ℤ) - 7)^2 + ((w1 : ℤ) - 7)^2 + ((w2 : ℤ) - 7)^2 + ((w3 : ℤ) - 7)^2 + ((w4 : ℤ) - 7)^2 =
        ((w0 : ℤ)^2 + (w1 : ℤ)^2 + (w2 : ℤ)^2 + (w3 : ℤ)^2 + (w4 : ℤ)^2 + (w5 : ℤ)^2) - (w5 : ℤ)^2 -
        14 * ((w0 : ℤ) + w1 + w2 + w3 + w4) + 245 := by ring
    have h5sq : (w5 : ℤ)^2 = 9 := by rw [h3]; norm_num
    linarith
  have hw4_6 : 6 ≤ w4 := by
    by_contra hlt
    have h4 : (w4 : ℤ) = 4 := by omega
    have h5 : (w5 : ℤ) = 4 := by omega
    have h1 : 0 ≤ (2 * (w0 : ℤ) - 15)^2 + (2 * (w1 : ℤ) - 15)^2 + (2 * (w2 : ℤ) - 15)^2 + (2 * (w3 : ℤ) - 15)^2 := by positivity
    have h2 : (2 * (w0 : ℤ) - 15)^2 + (2 * (w1 : ℤ) - 15)^2 + (2 * (w2 : ℤ) - 15)^2 + (2 * (w3 : ℤ) - 15)^2 =
        4 * (((w0 : ℤ)^2 + (w1 : ℤ)^2 + (w2 : ℤ)^2 + (w3 : ℤ)^2 + (w4 : ℤ)^2 + (w5 : ℤ)^2) - (w4 : ℤ)^2 - (w5 : ℤ)^2) -
        60 * ((w0 : ℤ) + w1 + w2 + w3) + 900 := by ring
    have h45sq : (w4 : ℤ)^2 + (w5 : ℤ)^2 = 32 := by rw [h4, h5]; norm_num
    linarith
  have hw0_8 : w0 ≤ 8 := by
    by_contra hgt
    have h5 : (w5 : ℤ) = 4 := by omega
    have h5sq : (w5 : ℤ)^2 = 16 := by rw [h5]; norm_num
    have hcs : 0 ≤ ((w1 : ℤ) - w2)^2 + ((w1 : ℤ) - w3)^2 + ((w1 : ℤ) - w4)^2 +
        ((w2 : ℤ) - w3)^2 + ((w2 : ℤ) - w4)^2 + ((w3 : ℤ) - w4)^2 := by positivity
    have hcs_id : ((w1 : ℤ) - w2)^2 + ((w1 : ℤ) - w3)^2 + ((w1 : ℤ) - w4)^2 +
        ((w2 : ℤ) - w3)^2 + ((w2 : ℤ) - w4)^2 + ((w3 : ℤ) - w4)^2 =
        4 * ((w1 : ℤ)^2 + (w2 : ℤ)^2 + (w3 : ℤ)^2 + (w4 : ℤ)^2) - ((w1 : ℤ) + w2 + w3 + w4)^2 := by ring
    have hs14 : (w1 : ℤ) + w2 + w3 + w4 = 34 - w0 := by omega
    have h09 : 0 ≤ (w0 : ℤ) - 9 := by omega
    have hsq0 : 0 ≤ ((w0 : ℤ) - 9)^2 := by positivity
    have hq_id : 4 * (w0 : ℤ)^2 + (34 - (w0 : ℤ))^2 + 4 * 16 - 4 * 252 =
        5 * ((w0 : ℤ) - 9)^2 + 22 * ((w0 : ℤ) - 9) + 5 := by ring
    rw [hs14] at hcs_id
    linarith
  exact ⟨hw0_8, hw4_6, hw5_4⟩

end E19N45K6Mid

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3eq11 _hLlo _hLhi hW12 hb4 hn4 hno3 hP4 h6w2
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
  obtain ⟨c0, hc0, hc0w2⟩ := h6w2
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, _, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, hw2min⟩ :=
    E19N45K6Mid.exists_w2min_col6_56 L hb4 hn4 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega) hno3 ⟨c0, hc0⟩
  dsimp only at hw_sort hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw_le13 hw2_inter hlight_one hm_le3_of_w3 hw2min
  let S := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w := fun c : Fin 6 => (S c).card
  have hw_sort' : ∀ i j : Fin 6, i ≤ j → w j ≤ w i := hw_sort
  have hw_eq' : ∀ c : Fin 6, w c = 4 * a c + 3 * b c := hw_eq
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
  have hsum_a5 : ∑ c : Fin 6, a c = 5 := hsum_a
  have hsum_b6 : ∑ c : Fin 6, b c = 6 := by change ∑ c : Fin 6, b c = (L.filter fun x => x.card = 3).card at hsum_b; rw [hsum_b, hn3_6]
  have hsum_w : ∑ c : Fin 6, w c = 38 := by
    calc ∑ c : Fin 6, w c = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq' c
      _ = 4 * ∑ c : Fin 6, a c + 3 * ∑ c : Fin 6, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 38 := by rw [hsum_a5, hsum_b6]
  have hw_sq_le : ∑ c : Fin 6, w c ^ 2 ≤ 252 := (hw2min c0 hc0).trans hc0w2
  have hw_ne5 : ∀ c : Fin 6, w c ≠ 5 := fun c => by
    have := hw_eq' c; rcases Nat.eq_zero_or_pos (a c) with h0 | h1 <;> omega
  have hw5_le4 : w 5 ≤ 4 := by
    by_contra hgt; push Not at hgt
    have hall6 : ∀ c : Fin 6, 6 ≤ w c := fun c => by
      have := hw_sort' c 5 (Fin.le_last c); have := hw_ne5 5; omega
    have hall_m2 : ∀ c : Fin 6, 2 ≤ a c + b c := fun c => by
      have := hw_eq' c; have := hall6 c; omega
    have hge12 : 12 ≤ ∑ c : Fin 6, (a c + b c) := by
      calc 12 = ∑ _c : Fin 6, 2 := by simp
        _ ≤ _ := sum_le_sum fun c _ => hall_m2 c
    rw [sum_add_distrib, hsum_a5, hsum_b6] at hge12; omega
  have hw_prof : w 0 ≤ 8 ∧ 6 ≤ w 4 ∧ w 5 = 4 :=
    E19N45K6Mid.dc1_w_prof (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
      (by have h := hsum_w; rw [Fin.sum_univ_six] at h; exact h)
      (by have h := hw_sq_le; rw [Fin.sum_univ_six] at h; exact h)
      (hw_sort' 0 1 (by decide)) (hw_sort' 1 2 (by decide)) (hw_sort' 2 3 (by decide))
      (hw_sort' 3 4 (by decide)) (hw_sort' 4 5 (by decide))
      (hw_ge3' 5) hw5_le4 (hw_ne5 4)
  have hno12 : ∀ v ∈ P, d2 v ≠ 12 := by
    have hPb := E19N45K6Mid.P_counting_bounds_56 L hsize hlin hcov hb4 hn4 hW12 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega)
    dsimp only at hPb
    obtain ⟨_, _, h3w0_c1, htypes, hsum_d2_le, _, _⟩ := hPb
    have hsum36 : (∑ v ∈ P, d2 v) ≤ 36 := by
      have h1 : 2 * (∑ v ∈ P, d2 v) + 6 * (L.filter fun x => x.card = 3).card ≤ P.card * (P.card - 1) + 96 := hsum_d2_le
      have hP4' : P.card = 4 := hP4
      rw [hP4', hn3_6] at h1; omega
    have hw0_le2 : (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≤ 2 := by
      have hsplit : (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
          (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = P.card := by
        have hu : (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0) ∪
            (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) = P := by
          ext v; constructor
          · intro h; rcases mem_union.mp h with h1 | h2
            · exact (mem_filter.mp h1).1
            · exact (mem_filter.mp h2).1
          · intro hvP; rcases htypes v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩
            · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h4⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h4⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hvP, h4⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h4⟩)
        have hd : Disjoint (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0)
            (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) :=
          disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        rw [← card_union_of_disjoint hd, hu]
      have hsub0 : (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0) ⊆
          univ.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
      have hsub1 : (P.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) ⊆
          univ.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
      have h0 := card_le_card hsub0; have h1 := card_le_card hsub1; have hP4' : P.card = 4 := hP4
      have h3w0' : 3 * (univ.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
          (univ.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 9 := h3w0_c1
      omega
    intro v hvP h12
    have hsum_er : ∑ u ∈ P.erase v, d2 u ≤ 24 := by
      have := add_sum_erase P d2 hvP; omega
    have hall8 : ∀ u ∈ P.erase v, d2 u = 8 := by
      intro u hu
      have hle_er : (P.erase v).card = 3 := by rw [card_erase_of_mem hvP]; have hP4' : P.card = 4 := hP4; omega
      have hge' : ∑ w ∈ (P.erase v).erase u, 8 ≤ ∑ w ∈ (P.erase v).erase u, d2 w :=
        sum_le_sum fun w hw => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hw))).2
      rw [sum_const, smul_eq_mul, card_erase_of_mem hu, hle_er] at hge'
      have hadd := add_sum_erase (P.erase v) d2 hu
      have hu8 : 8 ≤ d2 u := (mem_filter.mp (mem_of_mem_erase hu)).2
      omega
    have hsub : P ⊆ P.filter fun u => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0 := by
      intro u huP
      by_cases huv : u = v
      · subst huv
        rcases htypes u huP with ⟨h4, _, _⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact mem_filter.mpr ⟨huP, h4⟩
        · change d2 u = 10 at h10; omega
        · change d2 u = 9 at h9; omega
        · change d2 u = 8 at h8; omega
      · have h8 := hall8 u (mem_erase.mpr ⟨huv, huP⟩)
        rcases htypes u huP with ⟨_, _, h12'⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩
        · change d2 u = 12 at h12'; omega
        · change d2 u = 10 at h10; omega
        · change d2 u = 9 at h9; omega
        · exact mem_filter.mpr ⟨huP, h4⟩
    have := card_le_card hsub; have hP4' : P.card = 4 := hP4; omega
  have hPpos : 0 < P.card := by rw [show P.card = 4 from hP4]; omega
  let s : Fin 13 := if h : (P ∩ S 5).Nonempty then h.choose else (card_pos.mp hPpos).choose
  have hsP : s ∈ P := by
    dsimp only [s]; split_ifs with h
    · exact (mem_inter.mp h.choose_spec).1
    · exact (card_pos.mp hPpos).choose_spec
  have hs_c5 : (P ∩ S 5).Nonempty → s ∈ S 5 := fun h => by
    dsimp only [s]; rw [dif_pos h]; exact (mem_inter.mp h.choose_spec).2
  have hs00 : ∀ v ∈ P, d2 v = 12 → v = s := fun v hvP h12 => absurd h12 (hno12 v hvP)
  obtain ⟨A0, hA0sub, hA0val, hA0deg, hA0cap, hA0fix⟩ :=
    E19N45K6Mid.sched_exists_dc1_fast L L3 rfl hsize hlin hcov hb4 hn4 hW12 hL3eq11
      c3 hc3 S (fun _ => rfl) w (fun _ => rfl) hw_sort hsum_w hP4 hw_prof.1 hw_prof.2.1 hw_prof.2.2 hno12 s
  dsimp only at hA0sub hA0val hA0deg hA0cap hA0fix
  have hav_le13 : ∀ (v : Fin 13) (c : Fin 6),
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card ≤ 13 := fun v c => by
    have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card ≤
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card := card_le_card (filter_subset _ _)
    have hd12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card +
      2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 at hd12
    omega
  obtain ⟨A, hAsub, hAval, hAdeg, hAcap, hAfix, hswap⟩ :=
    E19N45K6Mid.exists_Phi_min_schedule P
      (fun v c => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card)
      (fun v => if v = s then d2 v - 7 else d2 v - 6)
      (fun c => 2 * ((13 - w c) / 2))
      hav_le13 22 21 {5} (fun _ => P \ S 5)
      ⟨A0, hA0sub, hA0val, hA0deg, hA0cap, hA0fix⟩
  let ctx : E19N45K6Mid.Ctx6 :=
    { L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov, hb4 := hb4,
      hn4 := hn4, hW12 := hW12, hL3_eq11 := hL3eq11, hno3 := hno3,
      c3 := c3, hc3 := hc3, S := S, hS_def := fun _ => rfl, a := a, b := b, w := w,
      ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
      hw_sort := hw_sort, hw_eq := hw_eq, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b6,
      hw_ge3 := hw_ge3, hw_le13 := hw_le13, hw2_inter := hw2_inter, hlight_one := hlight_one,
      hm_le3_of_w3 := hm_le3_of_w3, s := s, hsP := hsP, hs00 := hs00,
      A := A, cA := 22, cAv := 21, fix_mask := {5},
      hAsub := hAsub, hAval := hAval, hAdeg := hAdeg, hAcap := hAcap,
      hswap := fun v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hroom => (hswap v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hroom).1 }
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    ctx.build_precover_dc1 rfl rfl rfl hP4 hw_prof.1 hw_prof.2.2 (hAfix 5 (mem_singleton_self 5)) hs_c5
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
