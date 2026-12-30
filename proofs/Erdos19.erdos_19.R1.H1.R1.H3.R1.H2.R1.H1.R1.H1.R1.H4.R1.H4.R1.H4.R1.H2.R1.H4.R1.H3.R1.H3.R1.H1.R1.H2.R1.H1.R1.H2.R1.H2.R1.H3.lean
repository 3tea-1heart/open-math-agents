import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3` (`n = 13`, `n_4 = 5`, `|L_3| = 11`, `3 ≤ |Light|` (including Direct Case 2))

Proves `H3` under the 3-way `|Light|` reduction of `N45.H1.R1.H2.R1.H1.R1.H2.R1.H2`.
We sort the given `∑ w_c^2`-minimal proper 6-coloring of `L_3` preserving `|Light|`, construct a `Phi`-minimal schedule
with `(cA, cAv) = (20, 21)`, peel to a stuck core `R`, close `|PR R| ∈ {1, 2}` via Hall base matchings,
rule out `|PR R| ≥ 3` via `Gen6Ctx`, and finish with `extremal_close_of_precover`.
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

set_option maxHeartbeats 600000 in
private lemma sort_given_w2min_col6_56 (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL3_lo : 10 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c0 : ↑L3 → Fin 6)
    (hc0 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B)
    (hc0min_in : ∀ col : ↑L3 → Fin 6,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∑ c : Fin 6, ((L3.attach.filter fun A => c0 A = c).biUnion fun A => A.1).card ^ 2 ≤
      ∑ c : Fin 6, ((L3.attach.filter fun A => col A = c).biUnion fun A => A.1).card ^ 2) :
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
      ((univ.filter fun c : Fin 6 => w c ≤ 4).card =
       (univ.filter fun c : Fin 6 => ((L3.attach.filter fun A => c0 A = c).biUnion fun A => A.1).card ≤ 4).card) := by
  intro n3
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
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
  have hc0min : ∀ col ∈ Valid, ∑ c : Fin 6, (Sfn c0 c).card ^ 2 ≤ ∑ c : Fin 6, (Sfn col c).card ^ 2 :=
    fun col hcol => hc0min_in col (mem_filter.mp hcol).2
  -- Sort colors by descending weight!
  obtain ⟨perm, hperm⟩ := exists_monotone_perm 6 (fun c => 13 - (Sfn c0 c).card)
  let c3 : ↑L3 → Fin 6 := fun A => perm.symm (c0 A)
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
  have hLcard_eq : (univ.filter fun c : Fin 6 => w c ≤ 4).card =
      (univ.filter fun c : Fin 6 => (Sfn c0 c).card ≤ 4).card := by
    have himg : (univ.filter fun c : Fin 6 => w c ≤ 4).image perm = univ.filter fun c : Fin 6 => (Sfn c0 c).card ≤ 4 := by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; change (Sfn c3 x).card ≤ 4 at hx; rwa [← hSfn_eq x]
      · intro hc; refine ⟨perm.symm c, ?_, perm.apply_symm_apply c⟩
        change (Sfn c3 (perm.symm c)).card ≤ 4; rw [hSfn_eq, perm.apply_symm_apply]; exact hc
    rw [← himg, card_image_of_injective _ perm.injective]
  exact ⟨c3, hc3, hw_mono, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, hLcard_eq⟩

/-- `w2min_cover`: `w cL = 3 ∧ m cH ≥ 3 ⇒ S cL ⊆ S cH`, and `w cL = 4 ∧ m cH ≥ 4 ⇒ S cL ⊆ S cH`. -/
private lemma w2min_cover (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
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

/-- If a `(0, 0)` vertex `v₀` exists, every other `v ∉ S c` has `avail v c ≥ 1`. -/
private lemma avail_ge1_of_00_mem (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {v₀ v : Fin 13} (hne : v₀ ≠ v)
    (h04 : (L.filter fun b => b.card = 4 ∧ v₀ ∈ b).card = 0)
    (h03 : (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card = 0)
    {B : Block13} (hv₀B : v₀ ∉ B) (hvB : v ∉ B) :
    1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  obtain ⟨e, heL, hv₀e, hve⟩ := hcov v₀ v hne
  have he2 : e.card = 2 := by
    have hge := hsize e heL; have hle := hb4 e heL
    by_contra hne2
    by_cases h4 : e.card = 4
    · have : 0 < (L.filter fun b => b.card = 4 ∧ v₀ ∈ b).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h4, hv₀e⟩⟩; omega
    · have : 0 < (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, by omega, hv₀e⟩⟩; omega
  have he_eq : e = {v₀, v} := (eq_of_subset_of_card_le (fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'; exact hv₀e; rw [mem_singleton.mp hx']; exact hve) (by rw [card_pair hne]; omega)).symm
  refine card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨heL, he2, hve⟩, ?_⟩⟩
  rw [he_eq]; exact disjoint_left.mpr fun x hx hxB => by
    rcases mem_insert.mp hx with rfl | hx'; exact hv₀B hxB; exact hvB (mem_singleton.mp hx' ▸ hxB)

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
/-- Direct Case 2: `n_3 = 6, |P| = 3, ∀ v ∈ P, 10 ≤ d_2 v, w 0 ≥ 10, w 1 ≥ 9, 6 ≤ w 2 ≤ 7, w 3 ≤ 4`. -/
private lemma direct_case_2_precover (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b : Fin 6 → ℕ)
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw_eq : ∀ c, (S c).card = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 6, a c = 5)
    (hsum_b : ∑ c : Fin 6, b c = 6)
    (hw_ge3 : ∀ c, 3 ≤ (S c).card)
    (hw_mono : ∀ i j : Fin 6, i ≤ j → (S j).card ≤ (S i).card)
    (hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → (S c₂).card + A.1.card < (S c₁).card → (A.1 ∩ S c₂).Nonempty)
    (hm_le3_of_w3 : ∀ cL cH : Fin 6, (S cL).card = 3 → a cH + b cH ≤ 3)
    (hP_card : (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 3)
    (hP_ge10 : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
      10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card)
    (hc00_le1 : (univ.filter fun v : Fin 13 =>
      (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card ≤ 1)
    (hw0 : 10 ≤ (S 0).card) (hw1 : 9 ≤ (S 1).card)
    (hw2lo : 6 ≤ (S 2).card) (hw2hi : (S 2).card ≤ 7) (hw3 : (S 3).card ≤ 4) :
    let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let P := univ.filter fun v : Fin 13 => 8 ≤ d2 v
    ∃ (s : Fin 13), s ∈ P ∧
      ∃ N0 : Fin 6 → Finset Block13,
        (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
        (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
        (∀ v : Fin 13, (if v ∈ P then (if v = s then d2 v - 7 else d2 v - 6) else 0) ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  intro d2 P
  let avail := fun (v : Fin 13) (c : Fin 6) =>
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  have hsum_w : ∑ c : Fin 6, (S c).card = 38 := by
    calc ∑ c : Fin 6, (S c).card = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * (∑ c : Fin 6, a c) + 3 * (∑ c : Fin 6, b c) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 38 := by rw [hsum_a, hsum_b]
  have hsum6 : (S 0).card + (S 1).card + (S 2).card + (S 3).card + (S 4).card + (S 5).card = 38 := by
    simpa [Fin.sum_univ_six] using hsum_w
  have hw4le : (S 4).card ≤ 4 := (hw_mono 3 4 (by decide)).trans hw3
  have hw5le : (S 5).card ≤ 4 := (hw_mono 3 5 (by decide)).trans hw3
  have hw0le : (S 0).card ≤ 11 := by
    by_cases hw53 : (S 5).card = 3
    · have := hm_le3_of_w3 5 0 hw53; have := hw_eq 0; have := ha_le2 0; omega
    · have := hw_ge3 5; have := hw_mono 4 5 (by decide); have := hw_mono 3 4 (by decide); omega
  have hw1le : (S 1).card ≤ 11 := (hw_mono 0 1 (by decide)).trans hw0le
  have hm_eq : ∀ c : Fin 6, (L3.attach.filter fun A => c3 A = c).card = a c + b c := fun c => by
    let Fc := L3.attach.filter fun A => c3 A = c
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : Fc = F4 ∪ F3 := by
      ext A; simp only [Fc, F4, F3, mem_filter, mem_union, mem_attach, true_and]
      have h3 := (mem_L3_filter hL3_def A).2; have h4 := hb4 A.1 (mem_L3_filter hL3_def A).1
      constructor
      · intro h; by_cases hc : A.1.card = 4; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hd : Disjoint F4 F3 := disjoint_left.mpr fun A h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    rw [ha_def c, hb_def c]; change Fc.card = F4.card + F3.card; rw [hu, card_union_of_disjoint hd]
  have hm0_eq3 : a 0 + b 0 = 3 := by have := hw_eq 0; have := ha_le2 0; omega
  have hm1_eq3 : a 1 + b 1 = 3 := by have := hw_eq 1; have := ha_le2 1; omega
  have hP_deg : ∀ v ∈ P, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧
      ((L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 ∧ d2 v = 12 ∨
       (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1 ∧ d2 v = 10) := fun v hv => by
    have hdeg := deg_eq_12_gen L hsize hlin hcov hb4 v
    have h10 : 10 ≤ d2 v := hP_ge10 v hv; change d2 v + 3 * (L.filter fun b => b.card = 4 ∧ v ∈ b).card + 2 * (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 12 at hdeg; omega
  -- For any v ∈ P, v lies in at most ONE color S c (0 if d2=12, 1 if d2=10)!
  have hP_unique_col : ∀ v ∈ P, ∀ c₁ c₂ : Fin 6, v ∈ S c₁ → v ∈ S c₂ → c₁ = c₂ := by
    intro v hv c₁ c₂ h1 h2
    rw [hS_def c₁] at h1; rw [hS_def c₂] at h2
    obtain ⟨A₁, hA1, hv1⟩ := mem_biUnion.mp h1
    obtain ⟨A₂, hA2, hv2⟩ := mem_biUnion.mp h2
    have hA1m := mem_L3_filter hL3_def A₁; have hA2m := mem_L3_filter hL3_def A₂
    have hd40 := (hP_deg v hv).1
    have hA1_3 : A₁.1.card = 3 := by
      have := hb4 A₁.1 hA1m.1
      by_contra hne; have h4 : A₁.1.card = 4 := by omega
      have : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := card_pos.mpr ⟨A₁.1, mem_filter.mpr ⟨hA1m.1, h4, hv1⟩⟩
      omega
    have hA2_3 : A₂.1.card = 3 := by
      have := hb4 A₂.1 hA2m.1
      by_contra hne; have h4 : A₂.1.card = 4 := by omega
      have : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := card_pos.mpr ⟨A₂.1, mem_filter.mpr ⟨hA2m.1, h4, hv2⟩⟩
      omega
    have hd3_le1 : (L.filter fun b => b.card = 3 ∧ v ∈ b).card ≤ 1 := by
      rcases (hP_deg v hv).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hAeq : A₁ = A₂ := by
      by_contra hne
      have h2c : 2 ≤ (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
        have hsub : ({A₁.1, A₂.1} : Finset Block13) ⊆ L.filter fun b => b.card = 3 ∧ v ∈ b := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_filter.mpr ⟨hA1m.1, hA1_3, hv1⟩
          · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨hA2m.1, hA2_3, hv2⟩
        have := card_le_card hsub; rw [card_pair (fun h => hne (Subtype.ext h))] at this; exact this
      omega
    exact (mem_filter.mp hA1).2.symm.trans (hAeq ▸ (mem_filter.mp hA2).2)
  -- For every v ∈ P and every c ∈ {3, 4, 5}, v ∉ S c!
  have hP_not_light : ∀ v ∈ P, ∀ c : Fin 6, 3 ≤ c.1 → v ∉ S c := by
    intro v hv c hc_ge3 hvS
    have hwc_le4 : (S c).card ≤ 4 := (hw_mono 3 c (show (3 : Fin 6) ≤ c from hc_ge3)).trans hw3
    have hwc_ge3 := hw_ge3 c
    by_cases hwc3 : (S c).card = 3
    · have hsub0 : S c ⊆ S 0 := w2min_cover L L3 hL3_def hb4 c3 hc3 S hS_def hw2_inter
        (by rw [hm_eq 0]; omega) (by omega)
      have heq := hP_unique_col v hv c 0 hvS (hsub0 hvS)
      have : c.1 = 0 := congrArg Fin.val heq; omega
    · have hwc4 : (S c).card = 4 := by omega
      have hbc0 : b c = 0 := by have := hw_eq c; omega
      rw [hS_def c] at hvS; obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp hvS
      have hAm := mem_L3_filter hL3_def A; have hA4 := hb4 A.1 hAm.1
      have hA_eq4 : A.1.card = 4 := by
        by_contra hne
        have : 0 < b c := by
          rw [hb_def c]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, by omega⟩⟩
        omega
      have : 0 < (L.filter fun b => b.card = 4 ∧ v ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAm.1, hA_eq4, hvA⟩⟩
      have := (hP_deg v hv).1; omega
  have hav_light : ∀ v ∈ P, ∀ c : Fin 6, 3 ≤ c.1 → d2 v - 4 ≤ avail v c := fun v hv c hc_ge3 => by
    have h1 : d2 v - (S c).card ≤ avail v c := avail_L2_ge_sub_card L hlin v (S c) (hP_not_light v hv c hc_ge3)
    have hwc_le4 : (S c).card ≤ 4 := (hw_mono 3 c (show (3 : Fin 6) ≤ c from hc_ge3)).trans hw3
    omega
  -- Helper: finish from a valid base precover on R ⊆ {0, 1, 2} where every v ∈ P has need v ≤ |{c ∈ R : v ∈ A c}| + 3!
  have hfinish_from_012 : ∀ (s : Fin 13), s ∈ P →
      ∀ (R : Finset (Fin 6)) (N_base : Fin 6 → Finset Block13) (A_base : Fin 6 → Block13),
        (∀ c ∈ R, c.1 ≤ 2) →
        (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) →
        (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) →
        (∀ c, ∀ e ∈ N_base c, Disjoint e (S c)) →
        (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) →
        (∀ c, c ∉ R → N_base c = ∅) →
        (∀ c ∈ R, ∀ v ∈ A_base c, ∃ e ∈ N_base c, v ∈ e) →
        (∀ v ∈ P, (if v = s then d2 v - 7 else d2 v - 6) ≤ (R.filter fun c => v ∈ A_base c).card + 3) →
        (∀ v ∈ P, (R.filter fun c => v ∈ A_base c).card + 3 ≤ d2 v - 6) →
        ∃ N0 : Fin 6 → Finset Block13,
          (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
          (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
          (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
          (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
          (∀ v : Fin 13, (if v ∈ P then (if v = s then d2 v - 7 else d2 v - 6) else 0) ≤
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
    intro s hsP R N_base A_base hR012 hsub hmatch hdisjS hpdisj hout hcovB hneedB hcapB
    let cols : Fin 3 → Fin 6 := fun t => ⟨t.1 + 3, by omega⟩
    let A_all : Fin 6 → Block13 := fun c => if c ∈ R then A_base c else if 3 ≤ c.1 then P else ∅
    have hcols_inj : Function.Injective cols := fun i j h => Fin.ext (by have := Fin.mk.inj h; omega)
    have hcols_out : ∀ t : Fin 3, cols t ∉ R := fun t h => by have := hR012 (cols t) h; dsimp only [cols] at this; omega
    have hA_col : ∀ t : Fin 3, A_all (cols t) = P := fun t => by
      dsimp only [A_all]; rw [if_neg (hcols_out t), if_pos (by dsimp only [cols]; omega)]
    have hA_R : ∀ c ∈ R, A_all c = A_base c := fun c hc => by simp [A_all, hc]
    refine build_precover_from_base L S R N_base hsub hmatch hdisjS hpdisj hout A_all
      (fun c hc v hv => hcovB c hc v (by rwa [hA_R c hc] at hv)) cols hcols_inj hcols_out
      (fun v => if v ∈ P then (if v = s then d2 v - 7 else d2 v - 6) else 0) ?_ ?_
    · intro v
      by_cases hvP : v ∈ P
      · rw [if_pos hvP]
        have h3 : (univ.filter fun t : Fin 3 => v ∈ A_all (cols t)).card = 3 := by
          have : (univ.filter fun t : Fin 3 => v ∈ A_all (cols t)) = univ := by
            ext t; simp [hA_col t, hvP]
          rw [this]; simp
        have hR_eq : (R.filter fun c => v ∈ A_all c) = R.filter fun c => v ∈ A_base c := by
          ext c; simp only [mem_filter]; constructor
          · rintro ⟨hc, hv⟩; exact ⟨hc, by rwa [hA_R c hc] at hv⟩
          · rintro ⟨hc, hv⟩; exact ⟨hc, by rwa [hA_R c hc]⟩
        rw [h3, hR_eq]; exact hneedB v hvP
      · rw [if_neg hvP]; exact Nat.zero_le _
    · intro t
      rw [hA_col t]
      obtain ⟨v₁, v₂, v₃, h12, h13, h23, hPeq⟩ := card_eq_three.mp hP_card
      let f : Fin 3 → Fin 13 := fun i => match i.1 with | 0 => v₁ | 1 => v₂ | _ => v₃
      have hfinj : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;> first | rfl | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
      have hPimg : P = univ.image f := by
        have hPeq' : P = {v₁, v₂, v₃} := hPeq
        rw [hPeq']; ext x; simp only [mem_insert, mem_singleton, mem_image, mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
      refine ⟨3, f, hfinj, hPimg, fun i => ?_⟩
      have hfiP : f i ∈ P := hPimg ▸ mem_image_of_mem f (mem_univ i)
      have hav := hav_light (f i) hfiP (cols t) (by dsimp only [cols]; omega)
      have hR_eq : (R.filter fun c => f i ∈ A_all c).card = (R.filter fun c => f i ∈ A_base c).card := by
        congr 1; ext c; simp only [mem_filter]; constructor
        · rintro ⟨hc, hv⟩; exact ⟨hc, by rwa [hA_R c hc] at hv⟩
        · rintro ⟨hc, hv⟩; exact ⟨hc, by rwa [hA_R c hc]⟩
      have hlt_le : (univ.filter fun t' : Fin 3 => t'.1 < t.1 ∧ f i ∈ A_all (cols t')).card ≤ 2 := by
        have hsub_t : (univ.filter fun t' : Fin 3 => t'.1 < t.1 ∧ f i ∈ A_all (cols t')) ⊆ univ.erase t := fun t' ht' =>
          mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp ht').2.1; omega, mem_univ t'⟩
        have := card_le_card hsub_t; rw [card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin] at this; exact this
      have hcb := hcapB (f i) hfiP
      have hfi_deg := (hP_deg (f i) hfiP).2
      have hi3 : i.1 ≤ 2 := by omega
      change (i.1 + 1) + ((R.filter fun c => f i ∈ A_all c).card + (univ.filter fun t' : Fin 3 => t'.1 < t.1 ∧ f i ∈ A_all (cols t')).card) ≤ avail (f i) (cols t)
      rw [hR_eq]
      rcases hfi_deg with ⟨_, h12d⟩ | ⟨_, h10d⟩ <;> omega
  -- Helper: when u ∈ P has d2 u = 12, {u, v} ∈ L2 for every v ≠ u!
  have h00_edge : ∀ u ∈ P, d2 u = 12 → ∀ v : Fin 13, v ≠ u → ({u, v} : Block13) ∈ L ∧ ({u, v} : Block13).card = 2 := by
    intro u hu h12 v hvu
    have hu4 := (hP_deg u hu).1
    have hu3 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 0 := by
      rcases (hP_deg u hu).2 with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
    obtain ⟨e, heL, hue, hve⟩ := hcov u v hvu.symm
    have he2 : e.card = 2 := by
      have hge := hsize e heL; have hle := hb4 e heL; by_contra hne
      by_cases h4 : e.card = 4
      · have : 0 < (L.filter fun b => b.card = 4 ∧ u ∈ b).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h4, hue⟩⟩; omega
      · have h3 : e.card = 3 := by omega
        have : 0 < (L.filter fun b => b.card = 3 ∧ u ∈ b).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h3, hue⟩⟩; omega
    have heq : ({u, v} : Block13) = e := eq_of_subset_of_card_le (fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'; exact hue; rw [mem_singleton.mp hx']; exact hve) (by rw [card_pair hvu.symm]; omega)
    exact ⟨heq ▸ heL, card_pair hvu.symm⟩
  -- Helper: pick single edge for vertex v in color c when avail v c ≥ 1
  have hpick1 : ∀ v c, 1 ≤ avail v c → ∃ e ∈ L.filter (fun e => e.card = 2), v ∈ e ∧ Disjoint e (S c) := fun v c h => by
    obtain ⟨e, he⟩ := card_pos.mp h
    obtain ⟨heLv, hdisj⟩ := mem_filter.mp he; obtain ⟨heL, he2, hve⟩ := mem_filter.mp heLv
    exact ⟨e, mem_filter.mpr ⟨heL, he2⟩, hve, hdisj⟩
  -- Split Case A (exists v₀ ∈ P with d2 v₀ = 12) vs Case B (all v ∈ P have d2 v = 10)
  by_cases hex12 : ∃ v₀ ∈ P, d2 v₀ = 12
  · obtain ⟨v₀, hv₀P, hv₀12⟩ := hex12
    have hP_er : (P.erase v₀).card = 2 := by rw [card_erase_of_mem hv₀P]; change P.card = 3 at hP_card; omega
    obtain ⟨v₁, v₂, hv12, hP_er_eq⟩ := card_eq_two.mp hP_er
    have hv₁P : v₁ ∈ P := mem_of_mem_erase (hP_er_eq ▸ mem_insert_self _ _)
    have hv₂P : v₂ ∈ P := mem_of_mem_erase (hP_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hv1ne0 : v₁ ≠ v₀ := (mem_erase.mp (hP_er_eq ▸ mem_insert_self _ _)).1
    have hv2ne0 : v₂ ≠ v₀ := (mem_erase.mp (hP_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hP_tri : ∀ v ∈ P, v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v hv => by
      by_cases h0 : v = v₀; exact Or.inl h0
      have hm : v ∈ P.erase v₀ := mem_erase.mpr ⟨h0, hv⟩
      rw [hP_er_eq] at hm; rcases mem_insert.mp hm with rfl | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_singleton.mp h2))
    have hv1_10 : d2 v₁ = 10 := by
      rcases (hP_deg v₁ hv₁P).2 with ⟨h3, h12⟩ | ⟨_, h10⟩
      · exfalso; have h0 := (hP_deg v₀ hv₀P).1; have h03 : (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card = 0 := by
          rcases (hP_deg v₀ hv₀P).2 with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
        have hsub : ({v₀, v₁} : Block13) ⊆ univ.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧
            (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_filter.mpr ⟨mem_univ _, h0, h03⟩
          · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, (hP_deg v₁ hv₁P).1, h3⟩
        have := card_le_card hsub; rw [card_pair hv1ne0.symm] at this; omega
      · exact h10
    have hv2_10 : d2 v₂ = 10 := by
      rcases (hP_deg v₂ hv₂P).2 with ⟨h3, h12⟩ | ⟨_, h10⟩
      · exfalso; have h0 := (hP_deg v₀ hv₀P).1; have h03 : (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card = 0 := by
          rcases (hP_deg v₀ hv₀P).2 with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
        have hsub : ({v₀, v₂} : Block13) ⊆ univ.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧
            (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_filter.mpr ⟨mem_univ _, h0, h03⟩
          · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, (hP_deg v₂ hv₂P).1, h3⟩
        have := card_le_card hsub; rw [card_pair hv2ne0.symm] at this; omega
      · exact h10
    have hv0_notS : ∀ c : Fin 6, v₀ ∉ S c := fun c hvS => by
      rw [hS_def c] at hvS; obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hvS
      have hAm := mem_L3_filter hL3_def A; have hA4 := hb4 A.1 hAm.1
      have h04 := (hP_deg v₀ hv₀P).1
      have h03 : (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card = 0 := by
        rcases (hP_deg v₀ hv₀P).2 with ⟨h, _⟩ | ⟨_, h⟩; exact h; omega
      by_cases h4 : A.1.card = 4
      · have : 0 < (L.filter fun b => b.card = 4 ∧ v₀ ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAm.1, h4, hvA⟩⟩; omega
      · have : 0 < (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAm.1, by omega, hvA⟩⟩; omega
    -- Subcase A1: v₁ ∈ S 2 ∧ v₂ ∈ S 2 -> N_base 0 = {{v₀, v₁}}, N_base 1 = {{v₀, v₂}}!
    -- Subcase A2: v₁ ∈ S 2 ∧ v₂ ∉ S 2 -> N_base 0 = {{v₀, v₁}}, N_base 2 = {{v₀, v₂}}!
    -- Subcase A3: v₁ ∉ S 2 ∧ v₂ ∈ S 2 -> N_base 0 = {{v₀, v₂}}, N_base 2 = {{v₀, v₁}}!
    -- Subcase A4: v₁ ∉ S 2 ∧ v₂ ∉ S 2 -> N_base 0 = {{v₀, v₁}} (if v₁ ∉ S 0) or N_base 1 = {{v₀, v₁}}, N_base 2 = {{v₀, v₂}}!
    -- WAIT A SECOND!! Look at Subcases A1-A4 ALL TOGETHER:
    -- Since v₁ lies in at most ONE of {S 0, S 1, S 2}, pick c₁ ∈ {0, 1} with v₁ ∉ S c₁!
    -- Wait: if v₂ ∉ S 2, pick c₂ = 2 (v₂ ∉ S 2, c₂ ≠ c₁)!
    -- If v₂ ∈ S 2, then v₂ ∉ S 0 ∧ v₂ ∉ S 1, so pick c₂ ∈ {0, 1} \ {c₁} (v₂ ∉ S c₂, c₂ ≠ c₁)!
    -- THEN {v₀, v₁} is disjoint from S c₁ AND {v₀, v₂} is disjoint from S c₂!!
    -- AND {v₀, v₁} ≠ {v₀, v₂} (since v₁ ≠ v₂)!!
    -- OH!! MY!! GOD!! THAT UNIFIES ALL FOUR SUBCASES A1-A4 IN 10 LINES!!
    have hex_c1 : ∃ c₁ : Fin 6, c₁.1 ≤ 1 ∧ v₁ ∉ S c₁ := by
      by_cases h0 : v₁ ∈ S 0
      · exact ⟨1, by decide, fun h1 => by have := hP_unique_col v₁ hv₁P 0 1 h0 h1; exact absurd this (by decide)⟩
      · exact ⟨0, by decide, h0⟩
    obtain ⟨c₁, hc1_le1, hv1_notS⟩ := hex_c1
    have hex_c2 : ∃ c₂ : Fin 6, c₂.1 ≤ 2 ∧ c₂ ≠ c₁ ∧ v₂ ∉ S c₂ := by
      by_cases h2 : v₂ ∈ S 2
      · let c₂ : Fin 6 := if c₁ = 0 then 1 else 0
        have hc2_ne : c₂ ≠ c₁ := by
          dsimp only [c₂]; split_ifs with h
          · rw [h]; decide
          · exact fun hc => h hc.symm
        have hc2_le : c₂.1 ≤ 2 := by dsimp only [c₂]; split_ifs <;> decide
        exact ⟨c₂, hc2_le, hc2_ne, fun hv2S => by
          have := hP_unique_col v₂ hv₂P 2 c₂ h2 hv2S
          dsimp only [c₂] at this; split_ifs at this <;> exact absurd this (by decide)⟩
      · exact ⟨2, by decide, fun h => by subst h; omega, h2⟩
    obtain ⟨c₂, hc2_le2, hc21, hv2_notS⟩ := hex_c2
    obtain ⟨he1L, he1_2⟩ := h00_edge v₀ hv₀P hv₀12 v₁ hv1ne0
    obtain ⟨he2L, he2_2⟩ := h00_edge v₀ hv₀P hv₀12 v₂ hv2ne0
    let R : Finset (Fin 6) := {c₁, c₂}
    let N_base : Fin 6 → Finset Block13 := fun c =>
      if c = c₁ then {({v₀, v₁} : Block13)} else if c = c₂ then {({v₀, v₂} : Block13)} else ∅
    let A_base : Fin 6 → Block13 := fun c =>
      if c = c₁ then {v₀, v₁} else if c = c₂ then {v₀, v₂} else ∅
    refine ⟨v₀, hv₀P, ?_⟩
    refine hfinish_from_012 v₀ hv₀P R N_base A_base ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c hc; rcases mem_insert.mp hc with rfl | hc'
      · omega
      · rw [mem_singleton.mp hc']; exact hc2_le2
    · intro c e he; dsimp only [N_base] at he; split_ifs at he with h1 h2
      · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨he1L, he1_2⟩
      · rw [mem_singleton.mp he]; exact mem_filter.mpr ⟨he2L, he2_2⟩
      · exact absurd he (notMem_empty e)
    · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with k1 k2
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
      · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
      · exact absurd h1 (notMem_empty e₁)
    · intro c e he; dsimp only [N_base] at he; split_ifs at he with h1 h2
      · subst h1; rw [mem_singleton.mp he]
        exact disjoint_left.mpr fun x hx hxS => by
          rcases mem_insert.mp hx with rfl | hx'; exact hv0_notS c hxS; exact hv1_notS (mem_singleton.mp hx' ▸ hxS)
      · subst h2; rw [mem_singleton.mp he]
        exact disjoint_left.mpr fun x hx hxS => by
          rcases mem_insert.mp hx with rfl | hx'; exact hv0_notS c hxS; exact hv2_notS (mem_singleton.mp hx' ▸ hxS)
      · exact absurd he (notMem_empty e)
    · intro a₁ a₂ hne; refine disjoint_left.mpr fun e h1 h2 => ?_
      dsimp only [N_base] at h1 h2
      split_ifs at h1 with k1 l1 <;> split_ifs at h2 with k2 l2
      · exact hne (k1.trans k2.symm)
      · have heq := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)
        have hm : v₁ ∈ ({v₀, v₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self v₁)
        rcases mem_insert.mp hm with h | h; exact hv1ne0 h; exact hv12 (mem_singleton.mp h)
      · exact notMem_empty e h2
      · have heq := (mem_singleton.mp h1).symm.trans (mem_singleton.mp h2)
        have hm : v₂ ∈ ({v₀, v₁} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self v₂)
        rcases mem_insert.mp hm with h | h; exact hv2ne0 h; exact hv12 (mem_singleton.mp h).symm
      · exact hne (l1.trans l2.symm)
      · exact notMem_empty e h2
      · exact notMem_empty e h1
      · exact notMem_empty e h1
      · exact notMem_empty e h1
    · intro c hc; dsimp only [N_base]
      have h1 : c ≠ c₁ := fun h => hc (by simp [R, h])
      have h2 : c ≠ c₂ := fun h => hc (by simp [R, h])
      simp [h1, h2]
    · intro c hc v hv; dsimp only [N_base, A_base] at hv ⊢; split_ifs at hv ⊢ with h1 h2
      · exact ⟨{v₀, v₁}, mem_singleton_self _, hv⟩
      · exact ⟨{v₀, v₂}, mem_singleton_self _, hv⟩
      · exact absurd hv (notMem_empty v)
    · intro v hv
      have hc0_eq : (R.filter fun c => v₀ ∈ A_base c).card = 2 := by
        have : R.filter (fun c => v₀ ∈ A_base c) = R := by
          ext c; simp only [mem_filter, R, A_base, mem_insert, mem_singleton]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          rcases h with rfl | rfl; simp; simp [hc21]
        rw [this, card_pair hc21.symm]
      have hc1_eq : (R.filter fun c => v₁ ∈ A_base c).card = 1 := by
        have : R.filter (fun c => v₁ ∈ A_base c) = {c₁} := by
          ext c; simp only [mem_filter, R, A_base, mem_insert, mem_singleton]
          refine ⟨?_, fun h => ⟨Or.inl h, by simp [h]⟩⟩
          rintro ⟨rfl | rfl, hm⟩; rfl
          rw [if_neg hc21, if_pos rfl] at hm
          rcases mem_insert.mp hm with h | h; exact absurd h hv1ne0; exact absurd (mem_singleton.mp h) hv12
        rw [this, card_singleton]
      have hc2_eq : (R.filter fun c => v₂ ∈ A_base c).card = 1 := by
        have : R.filter (fun c => v₂ ∈ A_base c) = {c₂} := by
          ext c; simp only [mem_filter, R, A_base, mem_insert, mem_singleton]
          refine ⟨?_, fun h => ⟨Or.inr h, by simp [h, hc21]⟩⟩
          rintro ⟨rfl | rfl, hm⟩
          · rw [if_pos rfl] at hm
            rcases mem_insert.mp hm with h | h; exact absurd h hv2ne0; exact absurd (mem_singleton.mp h) hv12.symm
          · rfl
        rw [this, card_singleton]
      rcases hP_tri v hv with rfl | rfl | rfl
      · rw [if_pos rfl, hc0_eq, hv₀12]
      · rw [if_neg hv1ne0, hc1_eq, hv1_10]
      · rw [if_neg hv2ne0, hc2_eq, hv2_10]
    · intro v hv
      rcases hP_tri v hv with rfl | rfl | rfl
      · rw [hv₀12]
        have : (R.filter fun c => v ∈ A_base c).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by rw [card_pair hc21.symm])
        omega
      · rw [hv1_10]
        have hsub : (R.filter fun c => v ∈ A_base c) ⊆ {c₁} := fun c hc => by
          obtain ⟨hcR, hm⟩ := mem_filter.mp hc
          rcases mem_insert.mp hcR with rfl | hc2
          · exact mem_singleton_self _
          · rw [mem_singleton.mp hc2] at hm; dsimp only [A_base] at hm; rw [if_neg hc21, if_pos rfl] at hm
            rcases mem_insert.mp hm with h | h; exact absurd h hv1ne0; exact absurd (mem_singleton.mp h) hv12
        have := (card_le_card hsub).trans (card_singleton _).le; omega
      · rw [hv2_10]
        have hsub : (R.filter fun c => v ∈ A_base c) ⊆ {c₂} := fun c hc => by
          obtain ⟨hcR, hm⟩ := mem_filter.mp hc
          rcases mem_insert.mp hcR with rfl | hc2
          · dsimp only [A_base] at hm; rw [if_pos rfl] at hm
            rcases mem_insert.mp hm with h | h; exact absurd h hv2ne0; exact absurd (mem_singleton.mp h) hv12.symm
          · exact hc2
        have := (card_le_card hsub).trans (card_singleton _).le; omega
  · -- Case B: every v ∈ P has d2 v = 10 (type (0, 1))!
    push Not at hex12
    have hP_10 : ∀ v ∈ P, d2 v = 10 := fun v hv => by
      rcases (hP_deg v hv).2 with ⟨_, h12⟩ | ⟨_, h10⟩
      · exact absurd h12 (hex12 v hv)
      · exact h10
    -- Pick s ∈ P preferring v ∈ S 2 if any exists
    have hex_s : ∃ s ∈ P, (∃ u ∈ P, u ∈ S 2) → s ∈ S 2 := by
      by_cases h2 : ∃ u ∈ P, u ∈ S 2
      · obtain ⟨u, huP, hu2⟩ := h2; exact ⟨u, huP, fun _ => hu2⟩
      · obtain ⟨u, huP⟩ := card_pos.mp (by change P.card = 3 at hP_card; omega : 0 < P.card); exact ⟨u, huP, fun hh => absurd hh h2⟩
    obtain ⟨s, hsP, hs_pref⟩ := hex_s
    have hP_er : (P.erase s).card = 2 := by rw [card_erase_of_mem hsP]; change P.card = 3 at hP_card; omega
    obtain ⟨u₁, u₂, hu12, hP_er_eq⟩ := card_eq_two.mp hP_er
    have hu₁P : u₁ ∈ P := mem_of_mem_erase (hP_er_eq ▸ mem_insert_self _ _)
    have hu₂P : u₂ ∈ P := mem_of_mem_erase (hP_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hu1nes : u₁ ≠ s := (mem_erase.mp (hP_er_eq ▸ mem_insert_self _ _)).1
    have hu2nes : u₂ ≠ s := (mem_erase.mp (hP_er_eq ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hP_tri : ∀ v ∈ P, v = s ∨ v = u₁ ∨ v = u₂ := fun v hv => by
      by_cases h0 : v = s; exact Or.inl h0
      have hm : v ∈ P.erase s := mem_erase.mpr ⟨h0, hv⟩
      rw [hP_er_eq] at hm; rcases mem_insert.mp hm with rfl | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_singleton.mp h2))
    -- Helper: finish when we have valid edges e₁ (for u₁ in c₁ ≤ 2) and e₂ (for u₂ in c₂ ≤ 2)
    have hfinish_pair : ∀ (c₁ c₂ : Fin 6) (e₁ e₂ : Block13),
        c₁.1 ≤ 2 → c₂.1 ≤ 2 →
        e₁ ∈ L.filter (fun e => e.card = 2) → e₂ ∈ L.filter (fun e => e.card = 2) →
        u₁ ∈ e₁ → u₂ ∈ e₂ → Disjoint e₁ (S c₁) → Disjoint e₂ (S c₂) →
        (c₁ = c₂ → e₁ = e₂ ∨ Disjoint e₁ e₂) → (c₁ ≠ c₂ → e₁ ≠ e₂) →
        ∃ N0 : Fin 6 → Finset Block13,
          (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
          (∀ c, ∀ x ∈ N0 c, ∀ y ∈ N0 c, x ≠ y → Disjoint x y) ∧
          (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
          (∀ a₁ a₂, a₁ ≠ a₂ → Disjoint (N0 a₁) (N0 a₂)) ∧
          (∀ v : Fin 13, (if v ∈ P then (if v = s then d2 v - 7 else d2 v - 6) else 0) ≤
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
      intro c₁ c₂ e₁ e₂ hc1 hc2 he1 he2 hu1e1 hu2e2 hd1 hd2 hsame hdiff
      let R : Finset (Fin 6) := {c₁, c₂}
      let N_base : Fin 6 → Finset Block13 := fun c =>
        (if c = c₁ then {e₁} else ∅) ∪ (if c = c₂ then {e₂} else ∅)
      let A_base : Fin 6 → Block13 := fun c =>
        (if c = c₁ then {u₁} else ∅) ∪ (if c = c₂ then {u₂} else ∅)
      refine hfinish_from_012 s hsP R N_base A_base ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro c hc; rcases mem_insert.mp hc with rfl | hc'; exact hc1; rw [mem_singleton.mp hc']; exact hc2
      · intro c e he; rcases mem_union.mp he with h1 | h2
        · split_ifs at h1 with k; rw [mem_singleton.mp h1]; exact he1; exact absurd h1 (notMem_empty _)
        · split_ifs at h2 with k; rw [mem_singleton.mp h2]; exact he2; exact absurd h2 (notMem_empty _)
      · intro c x hx y hy hxy
        rcases mem_union.mp hx with h1 | h2 <;> rcases mem_union.mp hy with k1 | k2
        · split_ifs at h1 k1 with a; exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp k1).symm) hxy; exact absurd h1 (notMem_empty _)
        · split_ifs at h1 with a; swap; exact absurd h1 (notMem_empty _)
          split_ifs at k2 with b; swap; exact absurd k2 (notMem_empty _)
          rw [mem_singleton.mp h1, mem_singleton.mp k2] at hxy ⊢
          rcases hsame (a.symm.trans b) with h | h; exact absurd h hxy; exact h
        · split_ifs at h2 with a; swap; exact absurd h2 (notMem_empty _)
          split_ifs at k1 with b; swap; exact absurd k1 (notMem_empty _)
          rw [mem_singleton.mp h2, mem_singleton.mp k1] at hxy ⊢
          rcases hsame (b.symm.trans a) with h | h; exact absurd h.symm hxy; exact h.symm
        · split_ifs at h2 k2 with a; exact absurd ((mem_singleton.mp h2).trans (mem_singleton.mp k2).symm) hxy; exact absurd h2 (notMem_empty _)
      · intro c e he; rcases mem_union.mp he with h1 | h2
        · split_ifs at h1 with k; subst k; rw [mem_singleton.mp h1]; exact hd1; exact absurd h1 (notMem_empty _)
        · split_ifs at h2 with k; subst k; rw [mem_singleton.mp h2]; exact hd2; exact absurd h2 (notMem_empty _)
      · intro a₁ a₂ hne; refine disjoint_left.mpr fun e h1 h2 => ?_
        rcases mem_union.mp h1 with h1a | h1b <;> rcases mem_union.mp h2 with h2a | h2b
        · split_ifs at h1a with k1; swap; exact absurd h1a (notMem_empty _)
          split_ifs at h2a with k2; swap; exact absurd h2a (notMem_empty _)
          exact hne (k1.trans k2.symm)
        · split_ifs at h1a with k1; swap; exact absurd h1a (notMem_empty _)
          split_ifs at h2b with k2; swap; exact absurd h2b (notMem_empty _)
          exact hdiff (fun hc => hne (k1.trans (hc.trans k2.symm))) ((mem_singleton.mp h1a).symm.trans (mem_singleton.mp h2b))
        · split_ifs at h1b with k1; swap; exact absurd h1b (notMem_empty _)
          split_ifs at h2a with k2; swap; exact absurd h2a (notMem_empty _)
          exact hdiff (fun hc => hne (k1.trans (hc.symm.trans k2.symm))) ((mem_singleton.mp h2a).symm.trans (mem_singleton.mp h1b))
        · split_ifs at h1b with k1; swap; exact absurd h1b (notMem_empty _)
          split_ifs at h2b with k2; swap; exact absurd h2b (notMem_empty _)
          exact hne (k1.trans k2.symm)
      · intro c hc; dsimp only [N_base]
        have h1 : c ≠ c₁ := fun h => hc (by simp [R, h])
        have h2 : c ≠ c₂ := fun h => hc (by simp [R, h])
        simp [h1, h2]
      · intro c hc v hv; dsimp only [N_base, A_base] at hv ⊢
        rcases mem_union.mp hv with h1 | h2
        · split_ifs at h1 with k; rw [mem_singleton.mp h1]; exact ⟨e₁, by simp [k], hu1e1⟩; exact absurd h1 (notMem_empty _)
        · split_ifs at h2 with k; rw [mem_singleton.mp h2]; exact ⟨e₂, by simp [k], hu2e2⟩; exact absurd h2 (notMem_empty _)
      · intro v hv
        rcases hP_tri v hv with rfl | rfl | rfl
        · rw [if_pos rfl, hP_10 v hv]; omega
        · rw [if_neg hu1nes, hP_10 v hv]
          have : 1 ≤ (R.filter fun c => v ∈ A_base c).card :=
            card_pos.mpr ⟨c₁, mem_filter.mpr ⟨by simp [R], by simp [A_base]⟩⟩
          omega
        · rw [if_neg hu2nes, hP_10 v hv]
          have : 1 ≤ (R.filter fun c => v ∈ A_base c).card :=
            card_pos.mpr ⟨c₂, mem_filter.mpr ⟨by simp [R], by simp [A_base]⟩⟩
          omega
      · intro v hv
        rcases hP_tri v hv with rfl | rfl | rfl
        · rw [hP_10 v hv]
          have h0 : (R.filter fun c => v ∈ A_base c).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
            have hm := (mem_filter.mp hc).2; dsimp only [A_base] at hm
            rcases mem_union.mp hm with h1 | h2
            · split_ifs at h1 with k; exact hu1nes (mem_singleton.mp h1).symm; exact absurd h1 (notMem_empty _)
            · split_ifs at h2 with k; exact hu2nes (mem_singleton.mp h2).symm; exact absurd h2 (notMem_empty _)
          rw [h0]; omega
        · rw [hP_10 v hv]
          have h1 : (R.filter fun c => v ∈ A_base c).card ≤ 1 := by
            have hsub : (R.filter fun c => v ∈ A_base c) ⊆ {c₁} := fun c hc => by
              have hm := (mem_filter.mp hc).2; dsimp only [A_base] at hm
              rcases mem_union.mp hm with h1 | h2
              · split_ifs at h1 with k; exact mem_singleton.mpr k; exact absurd h1 (notMem_empty _)
              · split_ifs at h2 with k; exact absurd (mem_singleton.mp h2) hu12; exact absurd h2 (notMem_empty _)
            exact (card_le_card hsub).trans (by simp)
          omega
        · rw [hP_10 v hv]
          have h1 : (R.filter fun c => v ∈ A_base c).card ≤ 1 := by
            have hsub : (R.filter fun c => v ∈ A_base c) ⊆ {c₂} := fun c hc => by
              have hm := (mem_filter.mp hc).2; dsimp only [A_base] at hm
              rcases mem_union.mp hm with h1 | h2
              · split_ifs at h1 with k; exact absurd (mem_singleton.mp h1) hu12.symm; exact absurd h1 (notMem_empty _)
              · split_ifs at h2 with k; exact mem_singleton.mpr k; exact absurd h2 (notMem_empty _)
            exact (card_le_card hsub).trans (by simp)
          omega
    -- Now check whether u₁ ∉ S 2 and/or u₂ ∉ S 2!
    refine ⟨s, hsP, ?_⟩
    have hav2_ge3 : ∀ u ∈ P, u ∉ S 2 → 3 ≤ avail u 2 := fun u hu hnot => by
      have h1 : d2 u - (S 2).card ≤ avail u 2 := avail_L2_ge_sub_card L hlin u (S 2) hnot
      have := hP_10 u hu; omega
    have h01_pos : ∀ u ∈ P, u ∈ S 2 → 1 ≤ avail u 0 + avail u 1 := fun u hu hu2 => by
      have hu0 : u ∉ S 0 := fun h => absurd (hP_unique_col u hu 2 0 hu2 h) (by decide)
      have hu1 : u ∉ S 1 := fun h => absurd (hP_unique_col u hu 2 1 hu2 h) (by decide)
      have hpb := avail_union_pair_bound L L3 hL3_def hlin c3 S hS_def u 0 1 (by decide)
      rw [hm_eq 0, hm_eq 1, hm0_eq3, hm1_eq3] at hpb
      have hcu := card_union_le (((L.filter fun e => e.card = 2 ∧ u ∈ e).biUnion fun e => e.erase u) \ S 0)
        (((L.filter fun e => e.card = 2 ∧ u ∈ e).biUnion fun e => e.erase u) \ S 1)
      rw [card_N2_sdiff_eq_avail L hlin u (S 0) hu0, card_N2_sdiff_eq_avail L hlin u (S 1) hu1] at hcu
      have h10 := hP_10 u hu
      change d2 u - 3 * 3 ≤ _ at hpb
      change _ ≤ avail u 0 + avail u 1 at hcu; omega
    by_cases h1in2 : u₁ ∈ S 2
    · by_cases h2in2 : u₂ ∈ S 2
      · -- Both u₁, u₂ ∈ S 2 (and s ∈ S 2 by preference!)
        have h1pos := h01_pos u₁ hu₁P h1in2
        have h2pos := h01_pos u₂ hu₂P h2in2
        by_cases hcross1 : 1 ≤ avail u₁ 0 ∧ 1 ≤ avail u₂ 1
        · obtain ⟨e₁, he1, hu1e, hd1⟩ := hpick1 u₁ 0 hcross1.1
          obtain ⟨e₂, he2, hu2e, hd2⟩ := hpick1 u₂ 1 hcross1.2
          by_cases heq : e₁ = e₂
          · -- e₁ = {u₁, u₂} is disjoint from S 0, covers BOTH u₁ and u₂ in color 0!
            exact hfinish_pair 0 0 e₁ e₁ (by decide) (by decide) he1 he1 hu1e (heq ▸ hu2e) hd1 hd1 (fun _ => Or.inl rfl) (fun h => absurd rfl h)
          · exact hfinish_pair 0 1 e₁ e₂ (by decide) (by decide) he1 he2 hu1e hu2e hd1 hd2 (fun h => absurd h (by decide)) (fun _ => heq)
        · by_cases hcross2 : 1 ≤ avail u₁ 1 ∧ 1 ≤ avail u₂ 0
          · obtain ⟨e₁, he1, hu1e, hd1⟩ := hpick1 u₁ 1 hcross2.1
            obtain ⟨e₂, he2, hu2e, hd2⟩ := hpick1 u₂ 0 hcross2.2
            by_cases heq : e₁ = e₂
            · exact hfinish_pair 1 1 e₁ e₁ (by decide) (by decide) he1 he1 hu1e (heq ▸ hu2e) hd1 hd1 (fun _ => Or.inl rfl) (fun h => absurd rfl h)
            · exact hfinish_pair 1 0 e₁ e₂ (by decide) (by decide) he1 he2 hu1e hu2e hd1 hd2 (fun h => absurd h (by decide)) (fun _ => heq)
          · -- Both u₁, u₂ have avail = 0 on one of {0, 1}, and >= 1 on the other!
            have hsame_col : ∃ c₀ : Fin 6, c₀.1 ≤ 1 ∧ avail u₁ (if c₀ = 0 then 1 else 0) = 0 ∧
                avail u₂ (if c₀ = 0 then 1 else 0) = 0 ∧ 1 ≤ avail u₁ c₀ ∧ 1 ≤ avail u₂ c₀ := by
              by_cases h10 : 1 ≤ avail u₁ 0
              · have h21 : avail u₂ 1 = 0 := by omega
                have h20 : 1 ≤ avail u₂ 0 := by omega
                have h11 : avail u₁ 1 = 0 := by omega
                exact ⟨0, by decide, h11, h21, h10, h20⟩
              · have h11 : 1 ≤ avail u₁ 1 := by omega
                have h20 : avail u₂ 0 = 0 := by omega
                have h21 : 1 ≤ avail u₂ 1 := by omega
                have h10z : avail u₁ 0 = 0 := by omega
                exact ⟨1, by decide, by simpa using h10z, by simpa using h20, h11, h21⟩
            obtain ⟨c₀, hc0_le1, hz1, hz2, hp1, hp2⟩ := hsame_col
            let c_bad : Fin 6 := if c₀ = 0 then 1 else 0
            have hne_cb : c₀ ≠ c_bad := by
              dsimp only [c_bad]; split_ifs with h
              · rw [h]; decide
              · exact h
            -- If {u₁, u₂} ∈ L2, it is disjoint from S c₀ (since u₁, u₂ ∉ S c₀) and covers BOTH in c₀!
            by_cases he12 : ({u₁, u₂} : Block13) ∈ L
            · have hu1_not : u₁ ∉ S c₀ := fun h => by
                have := hP_unique_col u₁ hu₁P 2 c₀ h1in2 h
                have : 2 = c₀.1 := congrArg Fin.val this; omega
              have hu2_not : u₂ ∉ S c₀ := fun h => by
                have := hP_unique_col u₂ hu₂P 2 c₀ h2in2 h
                have : 2 = c₀.1 := congrArg Fin.val this; omega
              have hd : Disjoint ({u₁, u₂} : Block13) (S c₀) := disjoint_left.mpr fun x hx hxS => by
                rcases mem_insert.mp hx with rfl | hx'; exact hu1_not hxS; exact hu2_not (mem_singleton.mp hx' ▸ hxS)
              exact hfinish_pair c₀ c₀ {u₁, u₂} {u₁, u₂} (by omega) (by omega)
                (mem_filter.mpr ⟨he12, card_pair hu12⟩) (mem_filter.mpr ⟨he12, card_pair hu12⟩)
                (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hd hd (fun _ => Or.inl rfl) (fun h => absurd rfl h)
            · -- {u₁, u₂} ∉ L -> u₁, u₂ lie in the SAME 3-block T of S 2!
              obtain ⟨T, hTL, hu1T, hu2T⟩ := hcov u₁ u₂ hu12
              have hT3 : T.card = 3 := by
                have hge := hsize T hTL; have hle := hb4 T hTL
                have hne2 : T.card ≠ 2 := fun h2 => by
                  have hsub : ({u₁, u₂} : Block13) ⊆ T := fun x hx => by
                    rcases mem_insert.mp hx with rfl | hx'; exact hu1T; rw [mem_singleton.mp hx']; exact hu2T
                  have heq : ({u₁, u₂} : Block13) = T := eq_of_subset_of_card_le hsub (by rw [card_pair hu12]; omega)
                  exact he12 (heq ▸ hTL)
                have hne4 : T.card ≠ 4 := fun h4 => by
                  have : 0 < (L.filter fun b => b.card = 4 ∧ u₁ ∈ b).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTL, h4, hu1T⟩⟩
                  have := (hP_deg u₁ hu₁P).1; omega
                omega
              -- If avail u₁ c₀ ≥ 2, pick e₁ for u₁, then pick e₂ ≠ e₁ disjoint from e₁ for u₂?
              -- Wait: N2 u₁ = N2 u₂ = univ \ T! So avail u₁ c₀ = avail u₂ c₀!
              -- If avail u₁ c₀ ≥ 2, pick two DISTINCT vertices x₁ ≠ x₂ ∈ (univ \ T) \ S c₀ -> {u₁, x₁} and {u₂, x₂} are DISJOINT!
              have hN2_T : ∀ u ∈ P, u ∈ T → ((L.filter fun e => e.card = 2 ∧ u ∈ e).biUnion fun e => e.erase u) = univ \ T := by
                intro u huP huT
                ext z; simp only [mem_biUnion, mem_filter, mem_erase, mem_sdiff, mem_univ, true_and]
                constructor
                · rintro ⟨e, ⟨heL, he2, hue⟩, hzu, hze⟩ hzT
                  have hne : e ≠ T := fun h => by subst h; omega
                  have hsub : ({u, z} : Block13) ⊆ e ∩ T := fun x hx => by
                    rcases mem_insert.mp hx with rfl | hx'; exact mem_inter.mpr ⟨hue, huT⟩
                    rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨hze, hzT⟩
                  have := (card_le_card hsub).trans (hlin e heL T hTL hne); rw [card_pair hzu.symm] at this; omega
                · intro hzT
                  have hzu : z ≠ u := fun h => hzT (h ▸ huT)
                  obtain ⟨e, heL, hue, hze⟩ := hcov u z hzu.symm
                  have he2 : e.card = 2 := by
                    have hge := hsize e heL; have hle := hb4 e heL; by_contra hne2
                    by_cases h4 : e.card = 4
                    · have : 0 < (L.filter fun b => b.card = 4 ∧ u ∈ b).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h4, hue⟩⟩
                      have := (hP_deg u huP).1; omega
                    · have h3 : e.card = 3 := by omega
                      have hd3_1 : (L.filter fun b => b.card = 3 ∧ u ∈ b).card = 1 := by
                        rcases (hP_deg u huP).2 with ⟨_, h12⟩ | ⟨h1, _⟩; exact absurd h12 (hex12 u huP); exact h1
                      obtain ⟨b0, hb0⟩ := card_eq_one.mp hd3_1
                      have heq1 : e = b0 := mem_singleton.mp (hb0 ▸ mem_filter.mpr ⟨heL, h3, hue⟩)
                      have heq2 : T = b0 := mem_singleton.mp (hb0 ▸ mem_filter.mpr ⟨hTL, hT3, huT⟩)
                      exact hzT ((heq1.trans heq2.symm) ▸ hze)
                  exact ⟨e, ⟨heL, he2, hue⟩, hzu, hze⟩
              have hu1_not0 : u₁ ∉ S c₀ := fun h => by have := hP_unique_col u₁ hu₁P 2 c₀ h1in2 h; have : 2 = c₀.1 := congrArg Fin.val this; omega
              have hu2_not0 : u₂ ∉ S c₀ := fun h => by have := hP_unique_col u₂ hu₂P 2 c₀ h2in2 h; have : 2 = c₀.1 := congrArg Fin.val this; omega
              have hu1_notb : u₁ ∉ S c_bad := fun h => by
                have := hP_unique_col u₁ hu₁P 2 c_bad h1in2 h
                dsimp only [c_bad] at this; split_ifs at this <;> exact absurd this (by decide)
              have hu2_notb : u₂ ∉ S c_bad := fun h => by
                have := hP_unique_col u₂ hu₂P 2 c_bad h2in2 h
                dsimp only [c_bad] at this; split_ifs at this <;> exact absurd this (by decide)
              have hcard_c0 : ((univ \ T) \ S c₀).card = avail u₁ c₀ := by
                rw [← hN2_T u₁ hu₁P hu1T, card_N2_sdiff_eq_avail L hlin u₁ (S c₀) hu1_not0]
              by_cases hav_ge2 : 2 ≤ avail u₁ c₀
              · obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq (by omega : 2 ≤ ((univ \ T) \ S c₀).card)
                obtain ⟨x₁, x₂, hx12, hs2eq⟩ := card_eq_two.mp hs2card
                have hx1m := mem_sdiff.mp (hs2sub (hs2eq ▸ mem_insert_self _ _))
                have hx2m := mem_sdiff.mp (hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _)))
                have hx1N1 : x₁ ∈ (L.filter fun e => e.card = 2 ∧ u₁ ∈ e).biUnion fun e => e.erase u₁ := by rw [hN2_T u₁ hu₁P hu1T]; exact hx1m.1
                have hx2N2 : x₂ ∈ (L.filter fun e => e.card = 2 ∧ u₂ ∈ e).biUnion fun e => e.erase u₂ := by rw [hN2_T u₂ hu₂P hu2T]; exact hx2m.1
                obtain ⟨hL1, h21, hx1u1⟩ := edge_of_N2 L hlin hx1N1
                obtain ⟨hL2, h22, hx2u2⟩ := edge_of_N2 L hlin hx2N2
                have hx1notT : x₁ ∉ T := (mem_sdiff.mp hx1m.1).2
                have hx2notT : x₂ ∉ T := (mem_sdiff.mp hx2m.1).2
                have hdisj12 : Disjoint ({u₁, x₁} : Block13) ({u₂, x₂} : Block13) :=
                  disjoint_left.mpr fun z hz1 hz2 => by
                    rcases mem_insert.mp hz1 with rfl | hz1'
                    · rcases mem_insert.mp hz2 with h | hz2'
                      · exact hu12 h
                      · exact hx2notT (mem_singleton.mp hz2' ▸ hu1T)
                    · rw [mem_singleton.mp hz1'] at hz2
                      rcases mem_insert.mp hz2 with h | hz2'
                      · exact hx1notT (h ▸ hu2T)
                      · exact hx12 (mem_singleton.mp hz2')
                have hd1 : Disjoint ({u₁, x₁} : Block13) (S c₀) := disjoint_left.mpr fun z hz hzS => by
                  rcases mem_insert.mp hz with rfl | hz'; exact hu1_not0 hzS; exact hx1m.2 (mem_singleton.mp hz' ▸ hzS)
                have hd2 : Disjoint ({u₂, x₂} : Block13) (S c₀) := disjoint_left.mpr fun z hz hzS => by
                  rcases mem_insert.mp hz with rfl | hz'; exact hu2_not0 hzS; exact hx2m.2 (mem_singleton.mp hz' ▸ hzS)
                exact hfinish_pair c₀ c₀ {u₁, x₁} {u₂, x₂} (by omega) (by omega)
                  (mem_filter.mpr ⟨hL1, h21⟩) (mem_filter.mpr ⟨hL2, h22⟩)
                  (mem_insert_self _ _) (mem_insert_self _ _) hd1 hd2 (fun _ => Or.inr hdisj12) (fun h => absurd rfl h)
              · -- avail u₁ c₀ = 1 AND avail u₁ c_bad = 0 -> GEOMETRICALLY IMPOSSIBLE!
                exfalso
                have hav_eq1 : ((univ \ T) \ S c₀).card = 1 := by omega
                have hcb_sub : univ \ T ⊆ S c_bad := by
                  have h0 : ((univ \ T) \ S c_bad).card = 0 := by
                    rw [← hN2_T u₁ hu₁P hu1T, card_N2_sdiff_eq_avail L hlin u₁ (S c_bad) hu1_notb]; exact hz1
                  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
                have hTL3 : T ∈ L3 := by rw [hL3_def]; exact mem_filter.mpr ⟨hTL, by omega⟩
                have hT_c3 : c3 ⟨T, hTL3⟩ = 2 := by
                  rw [hS_def 2] at h1in2; obtain ⟨A, hAf, hu1A⟩ := mem_biUnion.mp h1in2
                  have hAm := mem_L3_filter hL3_def A; have hA4 := hb4 A.1 hAm.1
                  have hA3 : A.1.card = 3 := by
                    by_contra hne; have : 0 < (L.filter fun b => b.card = 4 ∧ u₁ ∈ b).card :=
                      card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAm.1, by omega, hu1A⟩⟩
                    have := (hP_deg u₁ hu₁P).1; omega
                  have hd3_1 : (L.filter fun b => b.card = 3 ∧ u₁ ∈ b).card = 1 := by
                    rcases (hP_deg u₁ hu₁P).2 with ⟨_, h12⟩ | ⟨h1, _⟩; exact absurd h12 (hex12 u₁ hu₁P); exact h1
                  obtain ⟨b0, hb0⟩ := card_eq_one.mp hd3_1
                  have hmA : A.1 ∈ L.filter fun b => b.card = 3 ∧ u₁ ∈ b := mem_filter.mpr ⟨hAm.1, hA3, hu1A⟩
                  have hmT : T ∈ L.filter fun b => b.card = 3 ∧ u₁ ∈ b := mem_filter.mpr ⟨hTL, hT3, hu1T⟩
                  rw [hb0] at hmA hmT
                  have heq : A.1 = T := (mem_singleton.mp hmA).trans (mem_singleton.mp hmT).symm
                  have hsub_eq : (⟨T, hTL3⟩ : ↑L3) = A := Subtype.ext heq.symm
                  rw [hsub_eq]; exact (mem_filter.mp hAf).2
                -- Note: |univ \ T| = 10, so |S c_bad| ≥ 10!
                have hUT_card : (univ \ T).card = 10 := by rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT3]
                -- Also |S c₀ ∩ (univ \ T)| = 9!
                have hSc0_inter : ((univ \ T) ∩ S c₀).card = 9 := by
                  have := card_sdiff_add_card_inter (univ \ T) (S c₀); omega
                -- Since univ \ T ⊆ S c_bad, |(S c_bad ∩ S c₀)| ≥ 9, and ≤ m c_bad * m c₀ = 9!
                -- Wait: what if |S c_bad| = 11? Then S c_bad meets T (size 3), so some vertex of T is in S c_bad!
                --Wait: u₁, u₂ ∉ S c_bad! Only the 3rd vertex of T could be in S c_bad, wait: that 3rd vertex is NOT necessarily s!
                -- Wait: we ALSO know |S c_bad ∩ S c₀| ≤ m c_bad * m c₀ = 9!
                -- AND look at S 2: w 2 ∈ {6, 7}, so S 2 contains T (card 3) PLUS another block B₂ ∈ L3 of color 2 disjoint from T!
                -- Thus B₂ ⊆ univ \ T ⊆ S c_bad!!
                have hex_B2 : ∃ B₂ : ↑L3, c3 B₂ = 2 ∧ Disjoint B₂.1 T ∧ 3 ≤ B₂.1.card := by
                  have hm2_ge2 : 2 ≤ (L3.attach.filter fun A => c3 A = 2).card := by
                    rw [hm_eq 2]; have := hw_eq 2; have := ha_le2 2; omega
                  let Tsub : ↑L3 := ⟨T, hTL3⟩
                  have hTmem : Tsub ∈ L3.attach.filter fun A => c3 A = 2 := mem_filter.mpr ⟨mem_attach _ _, hT_c3⟩
                  have hpos : 0 < ((L3.attach.filter fun A => c3 A = 2).erase Tsub).card := by
                    rw [card_erase_of_mem hTmem]; omega
                  obtain ⟨B₂, hB2⟩ := card_pos.mp hpos
                  have hBne := (mem_erase.mp hB2).1; have hBc := (mem_filter.mp (mem_erase.mp hB2).2).2
                  have hdisj : Disjoint B₂.1 T := by
                    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨z, hz1, hz2⟩ := hnd
                    exact hc3 B₂ Tsub hBne ⟨z, mem_inter.mpr ⟨hz1, hz2⟩⟩ (hBc.trans hT_c3.symm)
                  exact ⟨B₂, hBc, hdisj, (mem_L3_filter hL3_def B₂).2⟩
                -- Wait: if B₂.card = 4 (w 2 = 7): B₂ ⊆ univ \ T ⊆ S c_bad, impossible since |B₂ ∩ S c_bad| ≤ m c_bad = 3!
                -- Wait: what if B₂.card = 3 (w 2 = 6)? Then w 0 + w 1 = 38 - 6 - (w3+w4+w5) ≥ 20!
                -- If w 0 = 10, w 1 = 10: then w c₀ = 10 -> S c₀ has 10 vertices, and only 9 in univ \ T, so 1 in T!
                -- And S c_bad has 10 vertices (= univ \ T) so S c_bad = univ \ T!
                -- Wait: if w c₀ = 10 AND w c_bad = 10, then S c₀ has 1 vertex in T -> that's the 3rd vertex of T, which is s?
                -- Wait: if s ∈ T, then s ∈ P so s ∉ S c₀ AND s ∉ S c_bad!
                -- Check if s ∉ T: then s ∈ univ \ T ⊆ S c_bad! Wait: s ∈ S 2 by hs_pref!
                -- Since s ∈ S 2, s ∉ S c_bad AND s ∉ S c₀!!
                -- AND s ∉ T means s ∈ univ \ T ⊆ S c_bad -> CONTRADICTION!
                -- Therefore s ∈ T, so T = {s, u₁, u₂}, so T ∩ S c₀ = ∅ AND T ∩ S c_bad = ∅!!
                have hs2 : s ∈ S 2 := hs_pref ⟨u₁, hu₁P, h1in2⟩
                have hs_notb : s ∉ S c_bad := fun h => by
                  have := hP_unique_col s hsP 2 c_bad hs2 h
                  dsimp only [c_bad] at this; split_ifs at this <;> exact absurd this (by decide)
                have hs_not0 : s ∉ S c₀ := fun h => by
                  have := hP_unique_col s hsP 2 c₀ hs2 h
                  have : 2 = c₀.1 := congrArg Fin.val this; omega
                have hsT : s ∈ T := by by_contra hnot; exact hs_notb (hcb_sub (mem_sdiff.mpr ⟨mem_univ s, hnot⟩))
                have hT_eq : T = {s, u₁, u₂} := (eq_of_subset_of_card_le (fun x hx => by
                  rcases mem_insert.mp hx with rfl | hx'; exact hsT
                  rcases mem_insert.mp hx' with rfl | hx''; exact hu1T; rw [mem_singleton.mp hx'']; exact hu2T)
                  (by rw [card_insert_of_notMem (by simp [hu1nes.symm, hu2nes.symm]), card_pair hu12, hT3])).symm
                have hScb_sub : S c_bad ⊆ univ \ T := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxT => by
                  rw [hT_eq] at hxT; rcases mem_insert.mp hxT with rfl | hx'
                  · exact hs_notb hx
                  · rcases mem_insert.mp hx' with rfl | hx''; exact hu1_notb hx; exact hu2_notb (mem_singleton.mp hx'' ▸ hx)⟩
                have hSc0_sub : S c₀ ⊆ univ \ T := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxT => by
                  rw [hT_eq] at hxT; rcases mem_insert.mp hxT with rfl | hx'
                  · exact hs_not0 hx
                  · rcases mem_insert.mp hx' with rfl | hx''; exact hu1_not0 hx; exact hu2_not0 (mem_singleton.mp hx'' ▸ hx)⟩
                have hScb_le10 : (S c_bad).card ≤ 10 := (card_le_card hScb_sub).trans (by omega)
                have hSc0_eq9 : (S c₀).card = 9 := by
                  have : (univ \ T) ∩ S c₀ = S c₀ := inter_eq_right.mpr hSc0_sub
                  rw [this] at hSc0_inter; exact hSc0_inter
                have hw2_eq7 : (S 2).card = 7 := by
                  have h01 : (S 0).card + (S 1).card = (S c₀).card + (S c_bad).card := by
                    have hc0_01 : c₀ = 0 ∨ c₀ = 1 := by
                      have hlt : c₀.1 = 0 ∨ c₀.1 = 1 := by omega
                      rcases hlt with h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Fin.ext h)]
                    rcases hc0_01 with rfl | rfl
                    · simp only [c_bad, ↓reduceIte, Fin.isValue]
                    · simp only [c_bad, ↓reduceIte, Fin.isValue, show (1 : Fin 6) ≠ 0 by decide]; omega
                  omega
                obtain ⟨B₂, hB2c, hB2disj, _⟩ := hex_B2
                have hB2_card4 : B₂.1.card = 4 := by
                  have ha2_eq1 : a 2 = 1 := by have := hw_eq 2; have := ha_le2 2; omega
                  have hb2_eq1 : b 2 = 1 := by have := hw_eq 2; have := ha_le2 2; omega
                  by_contra hne4
                  have hB2_3 : B₂.1.card = 3 := by have := hb4 B₂.1 (mem_L3_filter hL3_def B₂).1; have := (mem_L3_filter hL3_def B₂).2; omega
                  have h2b : 2 ≤ b 2 := by
                    rw [hb_def 2]
                    have hT_sub : (⟨T, hTL3⟩ : ↑L3) ≠ B₂ := fun h => by
                      have hne : B₂.1.Nonempty := card_pos.mp (by omega)
                      obtain ⟨z, hz⟩ := hne; have hval : T = B₂.1 := congrArg Subtype.val h; exact disjoint_left.mp hB2disj hz (hval ▸ hz)
                    have hsub2 : ({⟨T, hTL3⟩, B₂} : Finset ↑L3) ⊆
                        L3.attach.filter fun A => c3 A = 2 ∧ A.1.card = 3 := fun X hX => by
                      rcases mem_insert.mp hX with rfl | hX'
                      · exact mem_filter.mpr ⟨mem_attach _ _, hT_c3, hT3⟩
                      · rw [mem_singleton.mp hX']; exact mem_filter.mpr ⟨mem_attach _ _, hB2c, hB2_3⟩
                    have := card_le_card hsub2; rw [card_pair hT_sub] at this; exact this
                  omega
                have hB2_sub : B₂.1 ⊆ S c_bad := fun x hx =>
                  hcb_sub (mem_sdiff.mpr ⟨mem_univ x, fun hxT => disjoint_left.mp hB2disj hx hxT⟩)
                have hB2_inter_le : (B₂.1 ∩ S c_bad).card ≤ 3 := by
                  have h1 := biUnion_inter_card_le L hlin {B₂.1}
                    ((L3.attach.filter fun A => c3 A = c_bad).image Subtype.val)
                    (fun b hb => by rw [mem_singleton.mp hb]; exact (mem_L3_filter hL3_def B₂).1)
                    (fun b hb => by obtain ⟨A, _, rfl⟩ := mem_image.mp hb; exact (mem_L3_filter hL3_def A).1)
                    (disjoint_singleton_left.mpr fun hm => by
                      obtain ⟨A, hAf, heq⟩ := mem_image.mp hm
                      have hAeq : A = B₂ := Subtype.ext heq
                      have : c_bad = 2 := (mem_filter.mp hAf).2.symm.trans (hAeq ▸ hB2c)
                      dsimp only [c_bad] at this; split_ifs at this <;> exact absurd this (by decide))
                  have hS_eq : ((L3.attach.filter fun A => c3 A = c_bad).image Subtype.val).biUnion id = S c_bad := by
                    rw [hS_def c_bad]; ext z; simp only [mem_biUnion, mem_image, id_eq]
                    exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, hz⟩ => ⟨A, hA, hz⟩, fun ⟨A, hA, hz⟩ => ⟨A.1, ⟨A, hA, rfl⟩, hz⟩⟩
                  rw [singleton_biUnion, id_eq, hS_eq, card_singleton, one_mul,
                    card_image_of_injective _ Subtype.val_injective, hm_eq c_bad] at h1
                  have hmc : a c_bad + b c_bad = 3 := by dsimp only [c_bad]; split_ifs <;> assumption
                  omega
                rw [inter_eq_left.mpr hB2_sub] at hB2_inter_le; omega
      · -- u₁ ∈ S 2, u₂ ∉ S 2: pick c₁ ∈ {0, 1} for u₁, and c₂ = 2 for u₂!
        have h1pos := h01_pos u₁ hu₁P h1in2
        have hex_c1 : ∃ c₁ : Fin 6, c₁.1 ≤ 1 ∧ 1 ≤ avail u₁ c₁ := by
          by_cases h0 : 1 ≤ avail u₁ 0; exact ⟨0, by decide, h0⟩; exact ⟨1, by decide, by omega⟩
        obtain ⟨c₁, hc1_le1, hav1⟩ := hex_c1
        obtain ⟨e₁, he1, hu1e, hd1⟩ := hpick1 u₁ c₁ hav1
        have hav2 := hav2_ge3 u₂ hu₂P h2in2
        let Av2 := (L.filter fun e => e.card = 2 ∧ u₂ ∈ e).filter fun e => Disjoint e (S 2)
        have hpos2 : 0 < (Av2.erase e₁).card := by
          have := card_le_card_erase_add_one Av2 e₁; change 3 ≤ Av2.card at hav2; omega
        obtain ⟨e₂, he2er⟩ := card_pos.mp hpos2
        obtain ⟨he2ne, he2f⟩ := mem_erase.mp he2er
        obtain ⟨he2Lv, hd2⟩ := mem_filter.mp he2f; obtain ⟨he2L, he2_2, hu2e⟩ := mem_filter.mp he2Lv
        exact hfinish_pair c₁ 2 e₁ e₂ (by omega) (by decide) he1 (mem_filter.mpr ⟨he2L, he2_2⟩)
          hu1e hu2e hd1 hd2 (fun h => by have : c₁.1 = 2 := congrArg Fin.val h; omega) (fun _ => he2ne.symm)
    · by_cases h2in2 : u₂ ∈ S 2
      · -- u₁ ∉ S 2, u₂ ∈ S 2: symmetric!
        have h2pos := h01_pos u₂ hu₂P h2in2
        have hex_c2 : ∃ c₂ : Fin 6, c₂.1 ≤ 1 ∧ 1 ≤ avail u₂ c₂ := by
          by_cases h0 : 1 ≤ avail u₂ 0; exact ⟨0, by decide, h0⟩; exact ⟨1, by decide, by omega⟩
        obtain ⟨c₂, hc2_le1, hav2⟩ := hex_c2
        obtain ⟨e₂, he2, hu2e, hd2⟩ := hpick1 u₂ c₂ hav2
        have hav1 := hav2_ge3 u₁ hu₁P h1in2
        let Av1 := (L.filter fun e => e.card = 2 ∧ u₁ ∈ e).filter fun e => Disjoint e (S 2)
        have hpos1 : 0 < (Av1.erase e₂).card := by
          have := card_le_card_erase_add_one Av1 e₂; change 3 ≤ Av1.card at hav1; omega
        obtain ⟨e₁, he1er⟩ := card_pos.mp hpos1
        obtain ⟨he1ne, he1f⟩ := mem_erase.mp he1er
        obtain ⟨he1Lv, hd1⟩ := mem_filter.mp he1f; obtain ⟨he1L, he1_2, hu1e⟩ := mem_filter.mp he1Lv
        exact hfinish_pair 2 c₂ e₁ e₂ (by decide) (by omega) (mem_filter.mpr ⟨he1L, he1_2⟩) he2
          hu1e hu2e hd1 hd2 (fun h => by have : 2 = c₂.1 := congrArg Fin.val h; omega) (fun _ => he1ne)
      · -- Both u₁ ∉ S 2 and u₂ ∉ S 2: BOTH covered in color 2 (avail ≥ 3 each)!
        have hav1 := hav2_ge3 u₁ hu₁P h1in2
        have hav2 := hav2_ge3 u₂ hu₂P h2in2
        obtain ⟨e₁, he1, hu1e, hd1⟩ := hpick1 u₁ 2 (by omega)
        by_cases hu2in : u₂ ∈ e₁
        · exact hfinish_pair 2 2 e₁ e₁ (by decide) (by decide) he1 he1 hu1e hu2in hd1 hd1 (fun _ => Or.inl rfl) (fun h => absurd rfl h)
        · -- Pick e₂ ∈ avail(u₂, 2) disjoint from e₁ (at most 2 edges through u₂ meet e₁ since e₁.card = 2, and avail ≥ 3!)
          let N2u2 := (L.filter fun e => e.card = 2 ∧ u₂ ∈ e).biUnion fun e => e.erase u₂
          have hcard3 : 3 ≤ (N2u2 \ S 2).card := by
            rw [card_N2_sdiff_eq_avail L hlin u₂ (S 2) h2in2]; exact hav2
          have hpos : 0 < ((N2u2 \ S 2) \ e₁).card := by
            have hsd := card_sdiff_add_card_inter (N2u2 \ S 2) e₁
            have hle := card_le_card (inter_subset_right (s₁ := N2u2 \ S 2) (s₂ := e₁))
            have he12 : e₁.card = 2 := (mem_filter.mp he1).2
            omega
          obtain ⟨x, hx⟩ := card_pos.mp hpos
          obtain ⟨hxNS, hxn1⟩ := mem_sdiff.mp hx
          obtain ⟨hxN, hxS2⟩ := mem_sdiff.mp hxNS
          obtain ⟨hL2, h22, hxu2⟩ := edge_of_N2 L hlin hxN
          have hd2 : Disjoint ({u₂, x} : Block13) (S 2) := disjoint_left.mpr fun z hz hzS => by
            rcases mem_insert.mp hz with rfl | hz'; exact h2in2 hzS; exact hxS2 (mem_singleton.mp hz' ▸ hzS)
          have hdisj12 : Disjoint e₁ ({u₂, x} : Block13) := disjoint_right.mpr fun z hz2 hz1 => by
            rcases mem_insert.mp hz2 with rfl | hz2'; exact hu2in hz1; exact hxn1 (mem_singleton.mp hz2' ▸ hz1)
          exact hfinish_pair 2 2 e₁ {u₂, x} (by decide) (by decide) he1 (mem_filter.mpr ⟨hL2, h22⟩)
            hu1e (mem_insert_self _ _) hd1 hd2 (fun _ => Or.inr hdisj12) (fun h => absurd rfl h)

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

private lemma can_use_ge_need_56 (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (hL3_lo : 10 ≤ L3.card) (hL3_hi : L3.card ≤ 11)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13) (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b w : Fin 6 → ℕ)
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw_def : ∀ c, w c = (S c).card)
    (hw_eq : ∀ c, w c = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 6, a c = 5)
    (hsum_b : ∑ c : Fin 6, b c = (L.filter fun x => x.card = 3).card)
    (hw_ge3 : ∀ c, 3 ≤ w c)
    (hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty)
    (hlight_one : ∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1)
    (hm_le3_of_w3 : ∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3) :
    (∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 10 →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6 ≤
        (univ.filter fun c : Fin 6 =>
          1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card) ∧
    (∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 →
      5 ≤ (univ.filter fun c : Fin 6 =>
          1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card) := by
  have hPb := P_counting_bounds_56 L hsize hlin hcov hb4 hn4 (hL3_def ▸ hW12) (hL3_def ▸ hL3_lo) (hL3_def ▸ hL3_hi)
  dsimp only at hPb
  obtain ⟨hn3_rng, _, _, htypes, _, _, _⟩ := hPb
  have hsum_w : ∑ c : Fin 6, w c = 20 + 3 * (L.filter fun x => x.card = 3).card := by
    calc ∑ c : Fin 6, w c = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * ∑ c : Fin 6, a c + 3 * ∑ c : Fin 6, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * (L.filter fun x => x.card = 3).card := by rw [hsum_a, hsum_b]
  have hsum_w_le : ∑ c : Fin 6, w c ≤ 38 := by omega
  have hsum_m : ∑ c : Fin 6, (a c + b c) ≤ 11 := by
    rw [sum_add_distrib, hsum_a, hsum_b]; omega
  have hm_ge1 : ∀ c : Fin 6, 1 ≤ a c + b c := fun c => by have := hw_ge3 c; have := hw_eq c; omega
  have hw_ge_lb : ∀ (U : Finset (Fin 6)) (t : ℕ), (∀ c ∈ U, t ≤ w c) →
      U.card * t + (6 - U.card) * 3 ≤ ∑ c : Fin 6, w c := by
    intro U t hUt
    have hsplit : ∑ c : Fin 6, w c = (∑ c ∈ U, w c) + ∑ c ∈ univ \ U, w c := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ U)]
    have h1 : U.card * t ≤ ∑ c ∈ U, w c := by
      calc U.card * t = ∑ _c ∈ U, t := by simp
        _ ≤ ∑ c ∈ U, w c := sum_le_sum hUt
    have h2 : (univ \ U).card * 3 ≤ ∑ c ∈ univ \ U, w c := by
      calc (univ \ U).card * 3 = ∑ _c ∈ univ \ U, 3 := by simp
        _ ≤ ∑ c ∈ univ \ U, w c := sum_le_sum fun c _ => hw_ge3 c
    have hcu : (univ \ U).card = 6 - U.card := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    omega
  have hbon : ∀ v c, v ∉ S c →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
        (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card *
          min 2 ((if 8 ≤ w c then a c else 0) + (if 7 ≤ w c then b c else 0)) +
        (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card *
          min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card + w c := by
    intro v c hvS
    have h := avail_ge_exact_bonus L L3 hL3_def hlin hno3 c3 hc3 S hS_def a b ha_def hb_def
      (fun c₁ c₂ A h1 h2 => hw2_inter c₁ c₂ A h1 (by rw [hw_def c₁, hw_def c₂]; exact h2))
      (fun c' hc' => hlight_one c' (by rw [hw_def c']; exact hc')) v c hvS
    dsimp only at h
    have hrew : ∀ c', (S c').card = w c' := fun c' => (hw_def c').symm
    simp_rw [hrew] at h
    omega
  constructor
  · intro v hvP hle10
    have hinS := inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
    let InS := univ.filter fun c : Fin 6 => v ∈ S c
    let Out := univ.filter fun c : Fin 6 => v ∉ S c
    let Zero := Out.filter fun c : Fin 6 => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0
    let Pos := univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
    have hOut_c : Out.card + InS.card = 6 := by
      have h1 : Out ∪ InS = univ := by ext c; simp [Out, InS]; tauto
      have h2 : Disjoint Out InS := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have h3 := card_union_of_disjoint h2; rw [h1, card_univ, Fintype.card_fin] at h3; omega
    have hPos_c : Pos.card + Zero.card = Out.card := by
      have h1 : Pos ∪ Zero = Out := by
        ext c; simp only [Pos, Zero, Out, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro (h | ⟨h1, _⟩); exact not_mem_S_of_avail_pos L (S c) v h; exact h1
        · intro h; by_cases hp : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
          exact Or.inl hp; exact Or.inr ⟨h, by omega⟩
      have h2 : Disjoint Pos Zero := disjoint_left.mpr fun c h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← card_union_of_disjoint h2, h1]
    have hZ_w : ∀ c ∈ Zero, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c := fun c hc => by
      have h1 := avail_ge_d2_sub_w L hlin (S c) v (mem_filter.mp (mem_filter.mp hc).1).2
      have h2 := (mem_filter.mp hc).2
      rw [← hw_def c] at h1; omega
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6 ≤ Pos.card
    rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨hd4, hd3, h10⟩ | ⟨hd4, hd3, h9⟩ | ⟨hd4, hd3, h8⟩
    · omega
    · -- d2 v = 10, d4 = 0, d3 = 1: need 4 <= Pos.card, i.e., Zero.card <= 1
      by_contra hlt
      have hInS1 : InS.card = 1 := by change InS.card = _ at hinS; omega
      have hZ2 : 2 ≤ Zero.card := by omega
      obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq hZ2
      obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2c
      have hc1Z : c₁ ∈ Zero := hs2sub (hs2eq ▸ mem_insert_self _ _)
      have hc2Z : c₂ ∈ Zero := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hw1 : 10 ≤ w c₁ := by have := hZ_w c₁ hc1Z; omega
      have hw2 : 10 ≤ w c₂ := by have := hZ_w c₂ hc2Z; omega
      have hv1 : v ∉ S c₁ := (mem_filter.mp (mem_filter.mp hc1Z).1).2
      have hv2 : v ∉ S c₂ := (mem_filter.mp (mem_filter.mp hc2Z).1).2
      have hav1 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₁)).card = 0 := (mem_filter.mp hc1Z).2
      have hav2 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card = 0 := (mem_filter.mp hc2Z).2
      have hu := avail_add_avail_ge L L3 hL3_def hlin hb4 c3 S hS_def a b ha_def hb_def v c₁ c₂ hne hv1 hv2
      have hmm : 10 ≤ (a c₁ + b c₁) * (a c₂ + b c₂) := by omega
      have hm1_ge3 : 3 ≤ a c₁ + b c₁ := by have := hw_eq c₁; have := ha_le2 c₁; omega
      have hm2_ge3 : 3 ≤ a c₂ + b c₂ := by have := hw_eq c₂; have := ha_le2 c₂; omega
      have hm_other : ∑ c ∈ (univ.erase c₁).erase c₂, (a c + b c) + (a c₁ + b c₁) + (a c₂ + b c₂) =
          ∑ c : Fin 6, (a c + b c) := by
        have hc2_in : c₂ ∈ univ.erase c₁ := mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩
        rw [add_assoc, add_comm (a c₁ + b c₁) (a c₂ + b c₂), ← add_assoc,
            sum_erase_add _ _ hc2_in, sum_erase_add _ _ (mem_univ c₁)]
      have hm_other_ge4 : 4 ≤ ∑ c ∈ (univ.erase c₁).erase c₂, (a c + b c) := by
        have hc4 : ((univ.erase c₁).erase c₂).card = 4 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩), card_erase_of_mem (mem_univ c₁),
              card_univ, Fintype.card_fin]
        calc 4 = ∑ _c ∈ (univ.erase c₁).erase c₂, 1 := by simp [hc4]
          _ ≤ ∑ c ∈ (univ.erase c₁).erase c₂, (a c + b c) := sum_le_sum fun c _ => hm_ge1 c
      have hm_ge4 : 4 ≤ a c₁ + b c₁ ∨ 4 ≤ a c₂ + b c₂ := by
        by_contra h; push Not at h
        have : (a c₁ + b c₁) * (a c₂ + b c₂) ≤ 9 :=
          Nat.mul_le_mul (show a c₁ + b c₁ ≤ 3 by omega) (show a c₂ + b c₂ ≤ 3 by omega)
        omega
      have hrest_eq4 : ∑ c ∈ (univ.erase c₁).erase c₂, (a c + b c) = 4 := by omega
      have hrest_m1 : ∀ c ∈ (univ.erase c₁).erase c₂, a c + b c = 1 := by
        intro c hc
        by_contra hne1
        have hge2 : 2 ≤ a c + b c := by have := hm_ge1 c; omega
        have hsum_er : 3 ≤ ∑ c' ∈ ((univ.erase c₁).erase c₂).erase c, (a c' + b c') := by
          have hcard3 : (((univ.erase c₁).erase c₂).erase c).card = 3 := by
            rw [card_erase_of_mem hc, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩),
                card_erase_of_mem (mem_univ c₁), card_univ, Fintype.card_fin]
          calc 3 = ∑ _c' ∈ ((univ.erase c₁).erase c₂).erase c, 1 := by simp [hcard3]
            _ ≤ ∑ c' ∈ ((univ.erase c₁).erase c₂).erase c, (a c' + b c') := sum_le_sum fun c' _ => hm_ge1 c'
        have hadd := sum_erase_add ((univ.erase c₁).erase c₂) (fun c' => a c' + b c') hc
        omega
      obtain ⟨c_a, hc_a⟩ := card_pos.mp (by omega : 0 < InS.card)
      have hvca : v ∈ S c_a := (mem_filter.mp hc_a).2
      have hca_ne1 : c_a ≠ c₁ := fun h => hv1 (h ▸ hvca)
      have hca_ne2 : c_a ≠ c₂ := fun h => hv2 (h ▸ hvca)
      have hca_in : c_a ∈ (univ.erase c₁).erase c₂ := mem_erase.mpr ⟨hca_ne2, mem_erase.mpr ⟨hca_ne1, mem_univ c_a⟩⟩
      have hca_m1 := hrest_m1 c_a hca_in
      rw [hS_def c_a, mem_biUnion] at hvca
      obtain ⟨A0, hA0f, hvA0⟩ := hvca
      have hA0c : c3 A0 = c_a := (mem_filter.mp hA0f).2
      obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
      have hA0_card3 : A0.1.card = 3 := by
        have h4 := hb4 A0.1 hA0L
        by_contra hne3
        have h4e : A0.1.card = 4 := by omega
        have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, h4e, hvA0⟩⟩
        omega
      have hb_ca : 1 ≤ b c_a := by
        rw [hb_def c_a]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hA0c, hA0_card3⟩⟩
      have hw_ca3 : w c_a = 3 := by have := hw_eq c_a; omega
      rcases hm_ge4 with h | h
      · have := hm_le3_of_w3 c_a c₁ hw_ca3; omega
      · have := hm_le3_of_w3 c_a c₂ hw_ca3; omega
    · -- d2 v = 9, d4 = 1, d3 = 0: need 3 <= Pos.card, i.e. Zero.card <= 2
      by_contra hlt
      have hInS1 : InS.card = 1 := by change InS.card = _ at hinS; omega
      have hZ3 : 3 ≤ Zero.card := by omega
      obtain ⟨c_a, hc_a⟩ := card_pos.mp (by omega : 0 < InS.card)
      have hvca : v ∈ S c_a := (mem_filter.mp hc_a).2
      have hca_notZ : c_a ∉ Zero := fun h => (mem_filter.mp (mem_filter.mp h).1).2 hvca
      have ha_ca : 1 ≤ a c_a := by
        rw [hS_def c_a, mem_biUnion] at hvca
        obtain ⟨A0, hA0f, hvA0⟩ := hvca
        obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
        have h4 := hb4 A0.1 hA0L
        have hA0_card4 : A0.1.card = 4 := by
          by_contra hne4
          have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
          omega
        rw [ha_def c_a]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_card4⟩⟩
      have hw_ca4 : 4 ≤ w c_a := by have := hw_eq c_a; omega
      have hZ_sum : Zero.card * 9 + w c_a + (5 - Zero.card) * 3 ≤ ∑ c : Fin 6, w c := by
        have hU : Zero ⊆ univ.erase c_a := fun c hc => mem_erase.mpr ⟨fun h => hca_notZ (h ▸ hc), mem_univ c⟩
        have hsp1 := sum_erase_add univ w (mem_univ c_a)
        have hsp2 : ∑ c ∈ univ.erase c_a, w c = (∑ c ∈ Zero, w c) + ∑ c ∈ (univ.erase c_a) \ Zero, w c := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hU]
        have h1 : Zero.card * 9 ≤ ∑ c ∈ Zero, w c := by
          calc Zero.card * 9 = ∑ _c ∈ Zero, 9 := by simp
            _ ≤ ∑ c ∈ Zero, w c := sum_le_sum fun c hc => by have := hZ_w c hc; omega
        have h2 : ((univ.erase c_a) \ Zero).card * 3 ≤ ∑ c ∈ (univ.erase c_a) \ Zero, w c := by
          calc ((univ.erase c_a) \ Zero).card * 3 = ∑ _c ∈ (univ.erase c_a) \ Zero, 3 := by simp
            _ ≤ ∑ c ∈ (univ.erase c_a) \ Zero, w c := sum_le_sum fun c _ => hw_ge3 c
        have hc2 : ((univ.erase c_a) \ Zero).card = 5 - Zero.card := by
          rw [card_sdiff_of_subset hU, card_erase_of_mem (mem_univ c_a), card_univ, Fintype.card_fin]
        omega
      have hw_ca_eq4 : w c_a = 4 := by have := hw_eq c_a; omega
      have hinw4 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card := by
        rw [hS_def c_a, mem_biUnion] at hvca
        obtain ⟨A0, hA0f, hvA0⟩ := hvca
        obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
        have h4 := hb4 A0.1 hA0L
        have hA0_card4 : A0.1.card = 4 := by
          by_contra hne4
          have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
          omega
        exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hvA0, hA0_card4, (mem_filter.mp hA0f).2.symm ▸ hw_ca_eq4⟩⟩
      have hZ_w11 : ∀ c ∈ Zero, 11 ≤ w c := fun c hc => by
        have hwc9 : 9 ≤ w c := by have := hZ_w c hc; omega
        have hm3 : 3 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
        have hb0 := hbon v c (mem_filter.mp (mem_filter.mp hc).1).2
        have hav0 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0 := (mem_filter.mp hc).2
        have hbf : 2 ≤ min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) := by
          rw [if_pos hwc9, if_pos (by omega : 8 ≤ w c)]; omega
        have hmul : 2 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card *
            min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) :=
          calc 2 = 1 * 2 := by norm_num
            _ ≤ _ := Nat.mul_le_mul hinw4 hbf
        omega
      have hZ_sum11 := hw_ge_lb Zero 11 hZ_w11
      omega
    · -- d2 v = 8, d4 = 0, d3 = 2: need 2 <= Pos.card, i.e. Zero.card <= 2
      by_contra hlt
      have hInS2 : InS.card = 2 := by change InS.card = _ at hinS; omega
      have hZ3 : 3 ≤ Zero.card := by omega
      by_cases hex3 : ∃ c ∈ InS, w c = 3
      · obtain ⟨c_a, hc_a, hwa3⟩ := hex3
        have hvca : v ∈ S c_a := (mem_filter.mp hc_a).2
        have hinw3 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card := by
          rw [hS_def c_a, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hvA0, hA0_card3, (mem_filter.mp hA0f).2.symm ▸ hwa3⟩⟩
        have hZ_w10 : ∀ c ∈ Zero, 10 ≤ w c := fun c hc => by
          have hwc8 : 8 ≤ w c := by have := hZ_w c hc; omega
          have hm2 : 2 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
          have hb0 := hbon v c (mem_filter.mp (mem_filter.mp hc).1).2
          have hav0 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0 := (mem_filter.mp hc).2
          have hbf : 2 ≤ min 2 ((if 8 ≤ w c then a c else 0) + (if 7 ≤ w c then b c else 0)) := by
            rw [if_pos hwc8, if_pos (by omega : 7 ≤ w c)]; omega
          have hmul : 2 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card *
              min 2 ((if 8 ≤ w c then a c else 0) + (if 7 ≤ w c then b c else 0)) :=
            calc 2 = 1 * 2 := by norm_num
              _ ≤ _ := Nat.mul_le_mul hinw3 hbf
          omega
        have hsum10 := hw_ge_lb Zero 10 hZ_w10
        omega
      · push Not at hex3
        have hInS_w6 : ∀ c ∈ InS, 6 ≤ w c := fun c hc => by
          have hvca : v ∈ S c := (mem_filter.mp hc).2
          rw [hS_def c, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          have hbc : 1 ≤ b c := by
            rw [hb_def c]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_card3⟩⟩
          have hwe := hw_eq c; have hne3 := hex3 c hc
          rcases Nat.eq_zero_or_pos (a c) with ha0 | ha1 <;> omega
        have hdisj : Disjoint Zero InS := disjoint_left.mpr fun c h1 h2 =>
          (mem_filter.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).2
        have hsum_part : (∑ c ∈ Zero, w c) + (∑ c ∈ InS, w c) + (∑ c ∈ univ \ (Zero ∪ InS), w c) = ∑ c : Fin 6, w c := by
          rw [← sum_union hdisj, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
        have h1 : Zero.card * 8 ≤ ∑ c ∈ Zero, w c := by
          calc Zero.card * 8 = ∑ _c ∈ Zero, 8 := by simp
            _ ≤ ∑ c ∈ Zero, w c := sum_le_sum fun c hc => by have := hZ_w c hc; omega
        have h2 : InS.card * 6 ≤ ∑ c ∈ InS, w c := by
          calc InS.card * 6 = ∑ _c ∈ InS, 6 := by simp
            _ ≤ ∑ c ∈ InS, w c := sum_le_sum hInS_w6
        have h3 : (univ \ (Zero ∪ InS)).card * 3 ≤ ∑ c ∈ univ \ (Zero ∪ InS), w c := by
          calc (univ \ (Zero ∪ InS)).card * 3 = ∑ _c ∈ univ \ (Zero ∪ InS), 3 := by simp
            _ ≤ ∑ c ∈ univ \ (Zero ∪ InS), w c := sum_le_sum fun c _ => hw_ge3 c
        have hc3' : (univ \ (Zero ∪ InS)).card = 6 - (Zero.card + InS.card) := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdisj]
        have htot : Zero.card + InS.card ≤ 6 := by
          rw [← card_union_of_disjoint hdisj]; exact (card_le_card (subset_univ _)).trans (by simp)
        omega
  · -- d2 v = 12: at most one color can have w c >= 12 (since m c >= 4 for w c >= 12 and sum m <= 11)
    intro v hvP h12
    have hInS0 : (univ.filter fun c : Fin 6 => v ∈ S c).card = 0 := by
      have hin := inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
      rcases htypes v hvP with ⟨hd4, hd3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    let Z12 := univ.filter fun c : Fin 6 => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0
    have hZ_m4 : ∀ c ∈ Z12, 4 ≤ a c + b c := fun c hc => by
      have hvS : v ∉ S c := fun h => by
        have : 1 ≤ (univ.filter fun c' : Fin 6 => v ∈ S c').card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, h⟩⟩
        omega
      have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
      have h2 := (mem_filter.mp hc).2
      rw [← hw_def c] at h1
      have hwe := hw_eq c; have ha2 := ha_le2 c
      rcases Nat.eq_zero_or_pos (a c) with ha0 | ha1
      · omega
      · by_cases ha1e : a c = 1 <;> omega
    have hZ_le1 : Z12.card ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ Z12.card := by omega
      have hsp : ∑ c : Fin 6, (a c + b c) = (∑ c ∈ Z12, (a c + b c)) + ∑ c ∈ univ \ Z12, (a c + b c) := by
        rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ Z12)]
      have h1 : Z12.card * 4 ≤ ∑ c ∈ Z12, (a c + b c) := by
        calc Z12.card * 4 = ∑ _c ∈ Z12, 4 := by simp
          _ ≤ ∑ c ∈ Z12, (a c + b c) := sum_le_sum hZ_m4
      have h3 : (6 - Z12.card) * 1 ≤ ∑ c ∈ univ \ Z12, (a c + b c) := by
        have hc : (univ \ Z12).card = 6 - Z12.card := by
          rw [card_sdiff_of_subset (subset_univ Z12), card_univ, Fintype.card_fin]
        calc (6 - Z12.card) * 1 = ∑ _c ∈ univ \ Z12, 1 := by simp [hc]
          _ ≤ ∑ c ∈ univ \ Z12, (a c + b c) := sum_le_sum fun c _ => hm_ge1 c
      have hZle6 : Z12.card ≤ 6 := (card_le_card (subset_univ Z12)).trans (by simp)
      omega
    have hPosZ : (univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card + Z12.card = 6 := by
      have hu : (univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card) ∪ Z12 = univ := by
        ext c; simp only [Z12, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have hd : Disjoint (univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card) Z12 :=
        disjoint_left.mpr fun c h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]
    omega

/-- Generic Hall-obstruction theorem for degree-constrained schedule existence on `Fin 6`. -/
private lemma exists_sched_of_hall (P : Block13) (avail : Fin 13 → Fin 6 → ℕ)
    (need : Fin 13 → ℕ) (cap : Fin 6 → ℕ)
    (hneed_le : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin 6 => 1 ≤ avail v c).card)
    (hhall : ∀ T : Finset (Fin 6), (∀ c ∈ T, cap c < P.card) → (∀ c ∈ T, ∃ v ∈ P, 1 ≤ avail v c) → T.Nonempty →
      ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) ≤ ∑ c ∈ T, cap c) :
    ∃ A : Fin 6 → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) := by
  let Valid0 : (Fin 6 → Block13) → Prop := fun A =>
    (∀ c, A c ⊆ P) ∧
    (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
    (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v)
  let ov : (Fin 6 → Block13) → ℕ := fun A => ∑ c : Fin 6, ((A c).card - cap c)
  have hex0 : ∃ n : ℕ, ∃ A : Fin 6 → Block13, Valid0 A ∧ ov A = n := by
    have hpick : ∀ v ∈ P, ∃ Cv : Finset (Fin 6),
        (∀ c ∈ Cv, 1 ≤ avail v c) ∧ Cv.card = need v := fun v hv => by
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (hneed_le v hv)
      exact ⟨T, fun c hc => (mem_filter.mp (hTs hc)).2, hTc⟩
    let A0 : Fin 6 → Block13 := fun c => P.filter fun v => if hv : v ∈ P then c ∈ (hpick v hv).choose else False
    refine ⟨ov A0, A0, ⟨fun c => filter_subset _ _, fun c v hv => ?_, fun v hv => ?_⟩, rfl⟩
    · have hvP := (mem_filter.mp hv).1
      have hc := (mem_filter.mp hv).2
      rw [dif_pos hvP] at hc
      exact (hpick v hvP).choose_spec.1 c hc
    · have heq : (univ.filter fun c : Fin 6 => v ∈ A0 c) = (hpick v hv).choose := by ext c; simp [A0, hv]
      rw [heq]; exact (hpick v hv).choose_spec.2
  let m_min := Nat.find hex0
  obtain ⟨A, hAV, hAov⟩ := Nat.find_spec hex0
  have hmin : ∀ A' : Fin 6 → Block13, Valid0 A' → m_min ≤ ov A' := fun A' hA' =>
    Nat.find_min' hex0 ⟨A', hA', rfl⟩
  by_cases hm0 : m_min = 0
  · refine ⟨A, hAV.1, hAV.2.1, hAV.2.2, fun c => ?_⟩
    have h0 : ∑ c' : Fin 6, ((A c').card - cap c') = 0 := hm0 ▸ hAov
    have hle := single_le_sum (f := fun c' : Fin 6 => (A c').card - cap c') (fun _ _ => Nat.zero_le _) (mem_univ c)
    omega
  · -- Augmenting path induction: no minimal-overflow schedule has an injective path from C_over to an under-cap color
    have hno_path : ∀ (r : ℕ) (B : Fin 6 → Block13), Valid0 B → ov B = m_min →
        ∀ (f : Fin (r + 1) → Fin 6), Function.Injective f →
        cap (f ⟨0, by omega⟩) < (B (f ⟨0, by omega⟩)).card →
        (∀ i : Fin r, ∃ v ∈ B (f ⟨i.1, by omega⟩), 1 ≤ avail v (f ⟨i.1 + 1, by omega⟩) ∧ v ∉ B (f ⟨i.1 + 1, by omega⟩)) →
        cap (f ⟨r, by omega⟩) ≤ (B (f ⟨r, by omega⟩)).card := by
      intro r
      induction r with
      | zero =>
        intro B _ _ f _ h0 _; exact le_of_lt h0
      | succ k ih =>
        intro B hBV hBov f hfinj h0 hstep
        by_contra hlt
        push Not at hlt
        let f_pre : Fin (k + 1) → Fin 6 := fun j => f ⟨j.1, by omega⟩
        have hfpre_inj : Function.Injective f_pre := fun i j hij =>
          Fin.ext (by have := Fin.mk.inj (hfinj hij); omega)
        have hfk_ge : cap (f ⟨k, by omega⟩) ≤ (B (f ⟨k, by omega⟩)).card :=
          ih B hBV hBov f_pre hfpre_inj h0 (fun i => hstep ⟨i.1, by omega⟩)
        let c₁ := f ⟨k, by omega⟩
        let c₂ := f ⟨k + 1, by omega⟩
        have hc12 : c₁ ≠ c₂ := fun h => by have := Fin.mk.inj (hfinj h); omega
        obtain ⟨v, hv1, hav2, hv2⟩ := hstep ⟨k, by omega⟩
        have hvP : v ∈ P := hBV.1 c₁ hv1
        let B' : Fin 6 → Block13 := fun c =>
          if c = c₁ then (B c₁).erase v else if c = c₂ then insert v (B c₂) else B c
        have hB'V : Valid0 B' := by
          refine ⟨?_, ?_, ?_⟩
          · intro c; dsimp only [B']; split_ifs
            · exact (erase_subset v _).trans (hBV.1 c₁)
            · exact insert_subset hvP (hBV.1 c₂)
            · exact hBV.1 c
          · intro c u hu; dsimp only [B'] at hu; split_ifs at hu with k1 k2
            · subst k1; exact hBV.2.1 c₁ u (mem_of_mem_erase hu)
            · subst k2; rcases mem_insert.mp hu with rfl | hu'; exact hav2; exact hBV.2.1 c₂ u hu'
            · exact hBV.2.1 c u hu
          · intro u huP
            by_cases huv : u = v
            · subst huv
              have h1 : (univ.filter fun c : Fin 6 => u ∈ B' c) = insert c₂ ((univ.filter fun c : Fin 6 => u ∈ B c).erase c₁) := by
                ext c; simp only [B', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
                by_cases h1c : c = c₁
                · subst h1c; simp [hc12]
                · by_cases h2c : c = c₂
                  · subst h2c; simp [hc12.symm]
                  · simp [h1c, h2c]
              rw [h1]
              have hc2not : c₂ ∉ (univ.filter fun c : Fin 6 => u ∈ B c).erase c₁ := fun h => hv2 (mem_filter.mp (mem_erase.mp h).2).2
              have hc1in : c₁ ∈ univ.filter fun c : Fin 6 => u ∈ B c := mem_filter.mpr ⟨mem_univ c₁, hv1⟩
              rw [card_insert_of_notMem hc2not, card_erase_of_mem hc1in, hBV.2.2 u huP]
              have hpos : 1 ≤ need u := by rw [← hBV.2.2 u huP]; exact card_pos.mpr ⟨c₁, hc1in⟩
              omega
            · have h1 : (univ.filter fun c : Fin 6 => u ∈ B' c) = univ.filter fun c : Fin 6 => u ∈ B c := by
                ext c; simp only [B', mem_filter, mem_univ, true_and]; split_ifs with k1 k2
                · subst k1; exact mem_erase.trans (by simp [huv])
                · subst k2; exact mem_insert.trans (by simp [huv])
                · rfl
              rw [h1, hBV.2.2 u huP]
        have hS := sum_update_two (fun c => (B c).card - cap c) (fun c => (B' c).card - cap c) c₁ c₂ hc12
          (fun c h1 h2 => by simp [B', h1, h2])
        have hB1 : (B' c₁).card + 1 = (B c₁).card := by
          have hv1' : v ∈ B c₁ := hv1
          have : B' c₁ = (B c₁).erase v := by simp [B']
          rw [this, card_erase_of_mem hv1']
          have hpos1 : 0 < (B c₁).card := card_pos.mpr ⟨v, hv1'⟩
          omega
        have hB2 : (B' c₂).card = (B c₂).card + 1 := by
          have : B' c₂ = insert v (B c₂) := by simp [B', hc12.symm]
          rw [this, card_insert_of_notMem hv2]
        have hlt2 : (B c₂).card < cap c₂ := hlt
        have hge1 : cap c₁ ≤ (B c₁).card := hfk_ge
        have hov2 : (B' c₂).card - cap c₂ = 0 ∧ (B c₂).card - cap c₂ = 0 := by omega
        by_cases hgt1 : cap c₁ < (B c₁).card
        · have hov_lt : ov B' < m_min := by dsimp only [ov] at hBov ⊢; omega
          have := hmin B' hB'V; omega
        · have heq1 : (B c₁).card = cap c₁ := by omega
          have hov_eq : ov B' = m_min := by dsimp only [ov] at hBov ⊢; omega
          have hstep' : ∀ i : Fin k, ∃ u ∈ B' (f_pre ⟨i.1, by omega⟩),
              1 ≤ avail u (f_pre ⟨i.1 + 1, by omega⟩) ∧ u ∉ B' (f_pre ⟨i.1 + 1, by omega⟩) := by
            intro i
            obtain ⟨u, hu1, hau, hu2⟩ := hstep ⟨i.1, by omega⟩
            have hne1 : f_pre ⟨i.1, by omega⟩ ≠ c₁ := fun h => by
              dsimp only [f_pre, c₁] at h
              have hi := i.2; have := Fin.mk.inj (hfinj h); omega
            have hne2 : f_pre ⟨i.1, by omega⟩ ≠ c₂ := fun h => by
              dsimp only [f_pre, c₂] at h
              have hi := i.2; have := Fin.mk.inj (hfinj h); omega
            have hne3 : f_pre ⟨i.1 + 1, by omega⟩ ≠ c₂ := fun h => by
              dsimp only [f_pre, c₂] at h
              have hi := i.2; have := Fin.mk.inj (hfinj h); omega
            have hmem1 : u ∈ B' (f_pre ⟨i.1, by omega⟩) := by
              change u ∈ (if f_pre ⟨i.1, by omega⟩ = c₁ then (B c₁).erase v else if f_pre ⟨i.1, by omega⟩ = c₂ then insert v (B c₂) else B (f_pre ⟨i.1, by omega⟩))
              rw [if_neg hne1, if_neg hne2]; exact hu1
            refine ⟨u, hmem1, hau, ?_⟩
            change u ∉ (if f_pre ⟨i.1 + 1, by omega⟩ = c₁ then (B c₁).erase v else if f_pre ⟨i.1 + 1, by omega⟩ = c₂ then insert v (B c₂) else B (f_pre ⟨i.1 + 1, by omega⟩))
            by_cases hk1 : f_pre ⟨i.1 + 1, by omega⟩ = c₁
            · rw [if_pos hk1]
              have hu2' : u ∉ B c₁ := by convert hu2 using 2; exact congrArg B hk1.symm
              exact fun h => hu2' (mem_of_mem_erase h)
            · rw [if_neg hk1, if_neg hne3]; exact hu2
          have h0' : cap (f_pre ⟨0, by omega⟩) < (B' (f_pre ⟨0, by omega⟩)).card := by
            have hne1 : f_pre ⟨0, by omega⟩ ≠ c₁ := fun h => by
              have h0_c1 : cap c₁ < (B c₁).card := h ▸ h0
              omega
            have hne2 : f_pre ⟨0, by omega⟩ ≠ c₂ := fun h => by have := Fin.mk.inj (hfinj h); omega
            change cap (f_pre ⟨0, by omega⟩) < (if f_pre ⟨0, by omega⟩ = c₁ then (B c₁).erase v else if f_pre ⟨0, by omega⟩ = c₂ then insert v (B c₂) else B (f_pre ⟨0, by omega⟩)).card
            rw [if_neg hne1, if_neg hne2]; exact h0
          have hcontra := ih B' hB'V hov_eq f_pre hfpre_inj h0' hstep'
          have hfk_eq : f_pre ⟨k, by omega⟩ = c₁ := rfl
          rw [hfk_eq] at hcontra; omega
    -- Define T as reachable set from C_over in A
    let T := univ.filter fun c : Fin 6 =>
      ∃ (r : ℕ) (f : Fin (r + 1) → Fin 6), Function.Injective f ∧
        cap (f ⟨0, by omega⟩) < (A (f ⟨0, by omega⟩)).card ∧
        f ⟨r, by omega⟩ = c ∧
        ∀ i : Fin r, ∃ v ∈ A (f ⟨i.1, by omega⟩), 1 ≤ avail v (f ⟨i.1 + 1, by omega⟩) ∧ v ∉ A (f ⟨i.1 + 1, by omega⟩)
    have hT_ge : ∀ c ∈ T, cap c ≤ (A c).card := fun c hc => by
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mem_filter.mp hc).2
      rw [← hlast]; exact hno_path r A hAV hAov f hinj h0 hst
    have hCover_sub : ∀ c : Fin 6, cap c < (A c).card → c ∈ T := fun c hc => by
      refine mem_filter.mpr ⟨mem_univ c, 0, fun _ => c, fun i j _ => Fin.ext (by have := i.2; have := j.2; omega), hc, rfl, fun i => Fin.elim0 i⟩
    have hex_over : ∃ c₀ : Fin 6, cap c₀ < (A c₀).card := by
      by_contra h; push Not at h
      have h0 : ov A = 0 := sum_eq_zero fun c _ => by have := h c; omega
      omega
    have hT_closed : ∀ c₁ ∈ T, ∀ v ∈ A c₁, ∀ c₂ : Fin 6, c₂ ∉ T → 1 ≤ avail v c₂ → v ∈ A c₂ := by
      intro c₁ hc1 v hv1 c₂ hc2n hav2
      by_contra hv2
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mem_filter.mp hc1).2
      have hc2_not_f : ∀ j : Fin (r + 1), f j ≠ c₂ := fun j hfj => by
        apply hc2n
        let g : Fin (j.1 + 1) → Fin 6 := fun i => f ⟨i.1, by omega⟩
        refine mem_filter.mpr ⟨mem_univ c₂, j.1, g, fun a b hab => Fin.ext (by have := Fin.mk.inj (hinj hab); omega),
          h0, hfj, fun i => hst ⟨i.1, by omega⟩⟩
      let f' : Fin (r + 2) → Fin 6 := fun j => if h : j.1 < r + 1 then f ⟨j.1, h⟩ else c₂
      have hf'inj : Function.Injective f' := fun i j hij => by
        dsimp only [f'] at hij; split_ifs at hij with hi hj hj
        · exact Fin.ext (Fin.mk.inj (hinj hij))
        · exact absurd hij (hc2_not_f _)
        · exact absurd hij.symm (hc2_not_f _)
        · exact Fin.ext (by have := i.2; have := j.2; omega)
      apply hc2n
      refine mem_filter.mpr ⟨mem_univ c₂, r + 1, f', hf'inj, ?_, ?_, ?_⟩
      · simpa [f'] using h0
      · simp [f']
      · intro i
        have hi_lt : i.1 < r + 1 := i.2
        by_cases hi : i.1 < r
        · have h1 : f' ⟨i.1, by omega⟩ = f ⟨i.1, by omega⟩ := dif_pos (show i.1 < r + 1 by omega)
          have h2 : f' ⟨i.1 + 1, by omega⟩ = f ⟨i.1 + 1, by omega⟩ := dif_pos (show i.1 + 1 < r + 1 by omega)
          rw [h1, h2]; exact hst ⟨i.1, hi⟩
        · have hi_eq : i.1 = r := by omega
          have h1 : f' ⟨i.1, by omega⟩ = c₁ := by
            have hd : f' ⟨i.1, by omega⟩ = f ⟨i.1, by omega⟩ := dif_pos (show i.1 < r + 1 by omega)
            rw [hd]; convert hlast using 2; exact Fin.ext hi_eq
          have h2 : f' ⟨i.1 + 1, by omega⟩ = c₂ := dif_neg (show ¬ (i.1 + 1 < r + 1) by omega)
          rw [h1, h2]; exact ⟨v, hv1, hav2, hv2⟩
    -- Shrink T to T' = {c in T : cap c < P.card}
    let T' := T.filter fun c => cap c < P.card
    have hT'_ne : T'.Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hex_over
      have hc0P : (A c₀).card ≤ P.card := card_le_card (hAV.1 c₀)
      exact ⟨c₀, mem_filter.mpr ⟨hCover_sub c₀ hc₀, by omega⟩⟩
    have hT_diff_full : ∀ c ∈ T, c ∉ T' → A c = P ∧ cap c = P.card := fun c hcT hcn => by
      have hge : P.card ≤ cap c := by by_contra h; exact hcn (mem_filter.mpr ⟨hcT, by omega⟩)
      have hle1 : cap c ≤ (A c).card := hT_ge c hcT
      have hle2 : (A c).card ≤ P.card := card_le_card (hAV.1 c)
      exact ⟨eq_of_subset_of_card_le (hAV.1 c) (by omega), by omega⟩
    have hT'_closed : ∀ c₁ ∈ T', ∀ v ∈ A c₁, ∀ c₂ : Fin 6, c₂ ∉ T' → 1 ≤ avail v c₂ → v ∈ A c₂ := by
      intro c₁ hc1 v hv1 c₂ hc2n hav2
      by_cases hc2T : c₂ ∈ T
      · rw [(hT_diff_full c₂ hc2T hc2n).1]; exact hAV.1 c₁ hv1
      · exact hT_closed c₁ (mem_filter.mp hc1).1 v hv1 c₂ hc2T hav2
    have hsum_strict : ∑ c ∈ T', cap c < ∑ c ∈ T', (A c).card := by
      obtain ⟨c₀, hc₀⟩ := hex_over
      have hc0T' : c₀ ∈ T' := mem_filter.mpr ⟨hCover_sub c₀ hc₀, lt_of_lt_of_le hc₀ (card_le_card (hAV.1 c₀))⟩
      exact sum_lt_sum (fun c hc => hT_ge c (mem_filter.mp hc).1) ⟨c₀, hc0T', hc₀⟩
    have hdbl : ∑ c ∈ T', (A c).card = ∑ v ∈ P, (T'.filter fun c => v ∈ A c).card := by
      trans ∑ c ∈ T', ∑ v ∈ P, if v ∈ A c then 1 else 0
      · refine sum_congr rfl fun c _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => ⟨hAV.1 c h, h⟩, fun h => h.2⟩
      · rw [sum_comm]; refine sum_congr rfl fun v _ => ?_; rw [sum_boole, Nat.cast_id]
    have hpt : ∀ v ∈ P, (T'.filter fun c => v ∈ A c).card ≤ need v - (univ.filter fun c : Fin 6 => c ∉ T' ∧ 1 ≤ avail v c).card := by
      intro v hvP
      by_cases h0 : (T'.filter fun c => v ∈ A c).card = 0
      · omega
      · obtain ⟨c₁, hc1⟩ := card_pos.mp (by omega : 0 < (T'.filter fun c => v ∈ A c).card)
        have hpart : (T'.filter fun c => v ∈ A c).card + ((univ \ T').filter fun c => v ∈ A c).card = need v := by
          rw [← hAV.2.2 v hvP, ← card_union_of_disjoint]
          · congr 1; ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
          · exact disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        have hsub : (univ.filter fun c : Fin 6 => c ∉ T' ∧ 1 ≤ avail v c) ⊆ (univ \ T').filter fun c => v ∈ A c := by
          intro c₂ hc2
          obtain ⟨_, hc2n, hav2⟩ := mem_filter.mp hc2
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ c₂, hc2n⟩,
            hT'_closed c₁ (mem_filter.mp hc1).1 v (mem_filter.mp hc1).2 c₂ hc2n hav2⟩
        have hle := card_le_card hsub
        omega
    have hT'_pos : ∀ c ∈ T', ∃ v ∈ P, 1 ≤ avail v c := fun c hc => by
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mem_filter.mp (mem_filter.mp hc).1).2
      cases r with
      | zero =>
        have hpos : 0 < (A c).card := by rw [← hlast]; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨v, hAV.1 c hv, hAV.2.1 c v hv⟩
      | succ k =>
        obtain ⟨v, hv1, hav2, _⟩ := hst ⟨k, by omega⟩
        have hlast' : f ⟨k + 1, by omega⟩ = c := hlast
        rw [hlast'] at hav2
        exact ⟨v, hAV.1 _ hv1, hav2⟩
    have hhall_fail := hhall T' (fun c hc => (mem_filter.mp hc).2) hT'_pos hT'_ne
    have hle_sum : ∑ c ∈ T', (A c).card ≤ ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T' ∧ 1 ≤ avail v c).card) := by
      rw [hdbl]; exact sum_le_sum hpt
    omega

/-- Schedule existence for the General Case (`cap c = 2 * ((13 - w c) / 2)`). -/
private lemma sched_exists_general (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ (L3.biUnion id).card)
    (hL3_lo : 10 ≤ L3.card) (hL3_hi : L3.card ≤ 11)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑L3 → Fin 6) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13) (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b w : Fin 6 → ℕ)
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw_def : ∀ c, w c = (S c).card)
    (hw_eq : ∀ c, w c = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c, a c ≤ 2)
    (hsum_a : ∑ c : Fin 6, a c = 5)
    (hsum_b : ∑ c : Fin 6, b c = (L.filter fun x => x.card = 3).card)
    (hw_ge3 : ∀ c, 3 ≤ w c)
    (hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty)
    (hlight_one : ∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1)
    (hm_le3_of_w3 : ∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3)
    (s : Fin 13)
    (hsP : s ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card)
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
  have ⟨hcu10, hcu12⟩ := can_use_ge_need_56 L L3 hL3_def hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi hno3
    c3 hc3 S hS_def a b w ha_def hb_def hw_def hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw2_inter hlight_one hm_le3_of_w3
  have hPb := P_counting_bounds_56 L hsize hlin hcov hb4 hn4 (hL3_def ▸ hW12) (hL3_def ▸ hL3_lo) (hL3_def ▸ hL3_hi)
  dsimp only at hPb
  obtain ⟨hn3_rng, hc00_le1, h3w0_w1, htypes, hpair, hP_le5, hP_le4⟩ := hPb
  have hP_le5_all : P.card ≤ 5 := by
    by_cases h5 : (L.filter fun b => b.card = 3).card = 5
    · exact hP_le5 h5
    · exact (hP_le4 (by omega)).trans (by omega)
  have hsum_w : ∑ c : Fin 6, w c = 20 + 3 * (L.filter fun x => x.card = 3).card := by
    calc ∑ c : Fin 6, w c = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * ∑ c : Fin 6, a c + 3 * ∑ c : Fin 6, b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * (L.filter fun x => x.card = 3).card := by rw [hsum_a, hsum_b]
  have hneed_le : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin 6 => 1 ≤ avail v c).card := fun v hvP => by
    rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
    · have hvs : v = s := hs00 v hvP h12
      have h := hcu12 v hvP h12
      dsimp only [need, avail]; rw [if_pos hvs]; omega
    · have h := hcu10 v hvP (by omega); dsimp only [need, avail]; split_ifs <;> omega
    · have h := hcu10 v hvP (by omega); dsimp only [need, avail]; split_ifs <;> omega
    · have h := hcu10 v hvP (by omega); dsimp only [need, avail]; split_ifs <;> omega
  have hbon : ∀ v c, v ∉ S c →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
        (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card *
          min 2 ((if 8 ≤ w c then a c else 0) + (if 7 ≤ w c then b c else 0)) +
        (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card *
          min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) ≤
        avail v c + w c := by
    intro v c hvS
    have h := avail_ge_exact_bonus L L3 hL3_def hlin hno3 c3 hc3 S hS_def a b ha_def hb_def
      (fun c₁ c₂ A h1 h2 => hw2_inter c₁ c₂ A h1 (by rw [hw_def c₁, hw_def c₂]; exact h2))
      (fun c' hc' => hlight_one c' (by rw [hw_def c']; exact hc')) v c hvS
    dsimp only at h
    have hrew : ∀ c', (S c').card = w c' := fun c' => (hw_def c').symm
    simp_rw [hrew] at h
    dsimp only [avail]; omega
  -- Helper: sum of w on disjoint subsets U1, U2 with lower bounds t1, t2
  have hw_sum2 : ∀ (U1 U2 : Finset (Fin 6)) (t1 t2 : ℕ), Disjoint U1 U2 →
      (∀ c ∈ U1, t1 ≤ w c) → (∀ c ∈ U2, t2 ≤ w c) →
      U1.card * t1 + U2.card * t2 + (6 - (U1.card + U2.card)) * 3 ≤ ∑ c : Fin 6, w c := by
    intro U1 U2 t1 t2 hd h1 h2
    have htot : U1.card + U2.card ≤ 6 := by
      rw [← card_union_of_disjoint hd]; exact (card_le_card (subset_univ _)).trans (by simp)
    have hsp : (∑ c ∈ U1, w c) + (∑ c ∈ U2, w c) + (∑ c ∈ univ \ (U1 ∪ U2), w c) = ∑ c : Fin 6, w c := by
      rw [← sum_union hd, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have s1 : U1.card * t1 ≤ ∑ c ∈ U1, w c := calc U1.card * t1 = ∑ _c ∈ U1, t1 := by simp
      _ ≤ _ := sum_le_sum h1
    have s2 : U2.card * t2 ≤ ∑ c ∈ U2, w c := calc U2.card * t2 = ∑ _c ∈ U2, t2 := by simp
      _ ≤ _ := sum_le_sum h2
    have s3 : (6 - (U1.card + U2.card)) * 3 ≤ ∑ c ∈ univ \ (U1 ∪ U2), w c := by
      have hc : (univ \ (U1 ∪ U2)).card = 6 - (U1.card + U2.card) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hd]
      calc (6 - (U1.card + U2.card)) * 3 = ∑ _c ∈ univ \ (U1 ∪ U2), 3 := by simp [hc]
        _ ≤ _ := sum_le_sum fun c _ => hw_ge3 c
    omega
  apply exists_sched_of_hall P avail need cap hneed_le
  intro T hTcap hTpos hTne
  have hTw11 : ∀ c ∈ T, w c ≤ 11 := fun c hc => by
    obtain ⟨v, _, hav⟩ := hTpos c hc
    have hle := avail_le_sub_w L hlin v (S c) (not_mem_S_of_avail_pos L (S c) v hav)
    rw [← hw_def c] at hle; dsimp only [avail] at hav; omega
  have hTw8 : ∀ c ∈ T, 8 ≤ w c := fun c hc => by
    have h := hTcap c hc; dsimp only [cap] at h; omega
  have hT_rle : ∀ v ∈ P, need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card ≤ T.card := fun v hvP => by
    have h1 := hneed_le v hvP
    have hsub : (univ.filter fun c : Fin 6 => 1 ≤ avail v c) ⊆
        (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c) ∪ T := fun c hc => by
      by_cases hcT : c ∈ T
      · exact mem_union_right _ hcT
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hcT, (mem_filter.mp hc).2⟩)
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- Helper: count colors outside T with v notin S c and avail v c = 0
  have hout_decomp : ∀ v ∈ P,
      let Out := univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c
      let InS := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∈ S c
      let Z := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0
      Out.card + InS.card + Z.card + T.card = 6 ∧
      Disjoint T Z ∧ Disjoint T InS ∧ Disjoint Z InS ∧
      (∀ c ∈ Z, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c) ∧
      InS.card ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
    intro v _ Out InS Z
    have hd1 : Disjoint T Z := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2.1 h1
    have hd2 : Disjoint T InS := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2.1 h1
    have hd3 : Disjoint Z InS := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.2
    have hd4 : Disjoint Out InS := disjoint_left.mpr fun c h1 h2 =>
      not_mem_S_of_avail_pos L (S c) v (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
    have hd5 : Disjoint Out Z := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2.2; omega
    have hd6 : Disjoint Out T := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2.1 h2
    have hu : Out ∪ InS ∪ Z ∪ T = univ := by
      ext c; simp only [Out, InS, Z, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hcT : c ∈ T
      · exact Or.inr hcT
      · by_cases hvS : v ∈ S c
        · exact Or.inl (Or.inl (Or.inr ⟨hcT, hvS⟩))
        · by_cases hp : 1 ≤ avail v c
          · exact Or.inl (Or.inl (Or.inl ⟨hcT, hp⟩))
          · exact Or.inl (Or.inr ⟨hcT, hvS, by omega⟩)
    have hcard : Out.card + InS.card + Z.card + T.card = 6 := by
      have h1 : (Out ∪ InS ∪ Z ∪ T).card = 6 := by rw [hu, card_univ, Fintype.card_fin]
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd6, hd2.symm⟩, hd1.symm⟩),
          card_union_of_disjoint (disjoint_union_left.mpr ⟨hd5, hd3.symm⟩),
          card_union_of_disjoint hd4] at h1
      exact h1
    have hZw : ∀ c ∈ Z, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c := fun c hc => by
      have h1 := avail_ge_d2_sub_w L hlin (S c) v (mem_filter.mp hc).2.2.1
      have h2 := (mem_filter.mp hc).2.2.2
      rw [← hw_def c] at h1; dsimp only [avail] at h2; omega
    have hInSle : InS.card ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
      rw [← inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v]
      exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2.2⟩
    exact ⟨hcard, hd1, hd2, hd3, hZw, hInSle⟩
  -- Key lemma: if T subset {w >= 10} (or |T| = 1 and sum w = 35), then d2 v in {8, 9} gives r v = 0!
  have hd2_89_zero : ∀ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 →
      ((∀ c ∈ T, 10 ≤ w c) ∨ (T.card = 1 ∧ ∑ c : Fin 6, w c = 35)) →
      need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card = 0 := by
    intro v hvP hle9 hcond
    by_contra hpos
    obtain ⟨hcard, hdTZ, hdTI, hdZI, hZw, hInSle⟩ := hout_decomp v hvP
    let Out := univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c
    let InS := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∈ S c
    let Z := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0
    change Out.card + InS.card + Z.card + T.card = 6 at hcard
    change Disjoint T Z at hdTZ
    change Disjoint T InS at hdTI
    change Disjoint Z InS at hdZI
    change ∀ c ∈ Z, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c at hZw
    change InS.card ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card at hInSle
    change need v - Out.card ≠ 0 at hpos
    have hTle2 : T.card ≤ 2 := by
      rcases hcond with h10 | ⟨h1, _⟩
      · have := hw_sum2 T ∅ 10 0 (disjoint_empty_right T) h10 (fun _ h => absurd h (notMem_empty _))
        simp at this; omega
      · omega
    rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨hd4, hd3, h9⟩ | ⟨hd4, hd3, h8⟩
    · omega
    · omega
    · -- d2 v = 9, d4 = 1, d3 = 0: need v <= 3, so Out.card <= 2 -> InS.card + Z.card + T.card >= 4
      have hOut2 : Out.card ≤ 2 := by dsimp only [need] at hpos; split_ifs at hpos <;> omega
      have hInS1 : InS.card ≤ 1 := by omega
      have hZT : 3 ≤ Z.card + T.card := by omega
      by_cases hInS0 : InS.card = 0
      · have hZT4 : 4 ≤ Z.card + T.card := by omega
        rcases hcond with h10 | ⟨h1, h35⟩
        · have := hw_sum2 T Z 10 9 hdTZ h10 (fun c hc => by have := hZw c hc; omega)
          omega
        · have := hw_sum2 T Z 8 9 hdTZ hTw8 (fun c hc => by have := hZw c hc; omega)
          omega
      · have hInSeq1 : InS.card = 1 := by omega
        obtain ⟨c_a, hc_a⟩ := card_pos.mp (by omega : 0 < InS.card)
        have hvca : v ∈ S c_a := (mem_filter.mp hc_a).2.2
        have ha_ca : 1 ≤ a c_a := by
          rw [hS_def c_a, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card4 : A0.1.card = 4 := by
            by_contra hne4
            have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          rw [ha_def c_a]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_card4⟩⟩
        have hw_ca4 : 4 ≤ w c_a := by have := hw_eq c_a; omega
        have hca_notTZ : c_a ∉ T ∪ Z := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact disjoint_left.mp hdTI h1 hc_a
          · exact disjoint_left.mp hdZI h2 hc_a
        have hsp : (∑ c ∈ T, w c) + (∑ c ∈ Z, w c) + w c_a + (∑ c ∈ (univ \ (T ∪ Z)).erase c_a, w c) = ∑ c : Fin 6, w c := by
          have hmem : c_a ∈ univ \ (T ∪ Z) := mem_sdiff.mpr ⟨mem_univ c_a, hca_notTZ⟩
          have h1 := sum_erase_add (univ \ (T ∪ Z)) w hmem
          have h2 : (∑ c ∈ T, w c) + (∑ c ∈ Z, w c) + (∑ c ∈ univ \ (T ∪ Z), w c) = ∑ c : Fin 6, w c := by
            rw [← sum_union hdTZ, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
          omega
        have hrest_c : ((univ \ (T ∪ Z)).erase c_a).card = 5 - (T.card + Z.card) := by
          have hmem : c_a ∈ univ \ (T ∪ Z) := mem_sdiff.mpr ⟨mem_univ c_a, hca_notTZ⟩
          rw [card_erase_of_mem hmem, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdTZ]; omega
        have hrest_s : (5 - (T.card + Z.card)) * 3 ≤ ∑ c ∈ (univ \ (T ∪ Z)).erase c_a, w c := by
          calc (5 - (T.card + Z.card)) * 3 = ∑ _c ∈ (univ \ (T ∪ Z)).erase c_a, 3 := by rw [← hrest_c]; simp
            _ ≤ _ := sum_le_sum fun c _ => hw_ge3 c
        have hZs : Z.card * 9 ≤ ∑ c ∈ Z, w c := by
          calc Z.card * 9 = ∑ _c ∈ Z, 9 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by have := hZw c hc; omega
        rcases hcond with h10 | ⟨h1, h35⟩
        · have hTge1 : 1 ≤ T.card := card_pos.mpr hTne
          have hTs : T.card * 10 ≤ ∑ c ∈ T, w c := by
            calc T.card * 10 = ∑ _c ∈ T, 10 := by simp
              _ ≤ _ := sum_le_sum h10
          have hw_ca_eq4 : w c_a = 4 := by
            have hwe := hw_eq c_a
            rcases Nat.eq_zero_or_pos (b c_a) with hb0 | hb1 <;> omega
          have hinw4 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card := by
            rw [hS_def c_a, mem_biUnion] at hvca
            obtain ⟨A0, hA0f, hvA0⟩ := hvca
            obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
            have h4 := hb4 A0.1 hA0L
            have hA0_card4 : A0.1.card = 4 := by
              by_contra hne4
              have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
              omega
            exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hvA0, hA0_card4, (mem_filter.mp hA0f).2.symm ▸ hw_ca_eq4⟩⟩
          have hZ11 : Z.card * 11 ≤ ∑ c ∈ Z, w c := by
            calc Z.card * 11 = ∑ _c ∈ Z, 11 := by simp
              _ ≤ ∑ c ∈ Z, w c := sum_le_sum fun c hc => by
                have hwc9 : 9 ≤ w c := by have := hZw c hc; omega
                have hm3 : 3 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
                have hb0 := hbon v c (mem_filter.mp hc).2.2.1
                have hav0 : avail v c = 0 := (mem_filter.mp hc).2.2.2
                have hbf : 2 ≤ min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) := by
                  rw [if_pos hwc9, if_pos (by omega : 8 ≤ w c)]; omega
                have hmul : 2 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card *
                    min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) :=
                  calc 2 = 1 * 2 := by norm_num
                    _ ≤ _ := Nat.mul_le_mul hinw4 hbf
                omega
          omega
        · have hTs : T.card * 8 ≤ ∑ c ∈ T, w c := by
            calc T.card * 8 = ∑ _c ∈ T, 8 := by simp
              _ ≤ _ := sum_le_sum hTw8
          omega
    · -- d2 v = 8, d4 = 0, d3 = 2: need v <= 2, so Out.card <= 1 -> InS.card + Z.card + T.card >= 5
      have hOut1 : Out.card ≤ 1 := by dsimp only [need] at hpos; split_ifs at hpos <;> omega
      have hInS2 : InS.card ≤ 2 := by omega
      have hZT3 : 3 ≤ Z.card + T.card := by omega
      by_cases hex3 : ∃ c ∈ InS, w c = 3
      · obtain ⟨c_a, hc_a, hwa3⟩ := hex3
        have hvca : v ∈ S c_a := (mem_filter.mp hc_a).2.2
        have hinw3 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card := by
          rw [hS_def c_a, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hvA0, hA0_card3, (mem_filter.mp hA0f).2.symm ▸ hwa3⟩⟩
        have hZw10 : ∀ c ∈ Z, 10 ≤ w c := fun c hc => by
          have hwc8 : 8 ≤ w c := by have := hZw c hc; omega
          have hm2 : 2 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
          have hb0 := hbon v c (mem_filter.mp hc).2.2.1
          have hav0 : avail v c = 0 := (mem_filter.mp hc).2.2.2
          have hbf : 2 ≤ min 2 ((if 8 ≤ w c then a c else 0) + (if 7 ≤ w c then b c else 0)) := by
            rw [if_pos hwc8, if_pos (by omega : 7 ≤ w c)]; omega
          have hmul : 2 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card *
              min 2 ((if 8 ≤ w c then a c else 0) + (if 7 ≤ w c then b c else 0)) :=
            calc 2 = 1 * 2 := by norm_num
              _ ≤ _ := Nat.mul_le_mul hinw3 hbf
          omega
        rcases hcond with h10 | ⟨h1, h35⟩
        · have := hw_sum2 T Z 10 10 hdTZ h10 hZw10; omega
        · have := hw_sum2 T Z 8 10 hdTZ hTw8 hZw10; omega
      · push Not at hex3
        have hInS6 : ∀ c ∈ InS, 6 ≤ w c := fun c hc => by
          have hvca : v ∈ S c := (mem_filter.mp hc).2.2
          rw [hS_def c, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          have hbc : 1 ≤ b c := by
            rw [hb_def c]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_card3⟩⟩
          have hwe := hw_eq c; have hne3 := hex3 c hc
          rcases Nat.eq_zero_or_pos (a c) with ha0 | ha1 <;> omega
        have hdTZ_I : Disjoint (T ∪ Z) InS := disjoint_union_left.mpr ⟨hdTI, hdZI⟩
        have hTZ_lb : (T.card + Z.card) * 8 ≤ ∑ c ∈ T ∪ Z, w c := by
          rw [sum_union hdTZ]
          have s1 : T.card * 8 ≤ ∑ c ∈ T, w c := calc T.card * 8 = ∑ _c ∈ T, 8 := by simp
            _ ≤ _ := sum_le_sum hTw8
          have s2 : Z.card * 8 ≤ ∑ c ∈ Z, w c := calc Z.card * 8 = ∑ _c ∈ Z, 8 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by have := hZw c hc; omega
          omega
        have htot : (T ∪ Z).card + InS.card ≤ 6 := by
          rw [← card_union_of_disjoint hdTZ_I]; exact (card_le_card (subset_univ _)).trans (by simp)
        have hsp : (∑ c ∈ T ∪ Z, w c) + (∑ c ∈ InS, w c) + (∑ c ∈ univ \ (T ∪ Z ∪ InS), w c) = ∑ c : Fin 6, w c := by
          rw [← sum_union hdTZ_I, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
        have hIs : InS.card * 6 ≤ ∑ c ∈ InS, w c := calc InS.card * 6 = ∑ _c ∈ InS, 6 := by simp
          _ ≤ _ := sum_le_sum hInS6
        have hRs : (6 - ((T ∪ Z).card + InS.card)) * 3 ≤ ∑ c ∈ univ \ (T ∪ Z ∪ InS), w c := by
          have hc : (univ \ (T ∪ Z ∪ InS)).card = 6 - ((T ∪ Z).card + InS.card) := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_union_of_disjoint hdTZ_I]
          calc (6 - ((T ∪ Z).card + InS.card)) * 3 = ∑ _c ∈ univ \ (T ∪ Z ∪ InS), 3 := by rw [← hc]; simp
            _ ≤ _ := sum_le_sum fun c _ => hw_ge3 c
        have hcardTZ : (T ∪ Z).card = T.card + Z.card := card_union_of_disjoint hdTZ
        rcases hcond with h10 | ⟨h1, h35⟩
        · have hTs10 : T.card * 10 ≤ ∑ c ∈ T, w c := calc T.card * 10 = ∑ _c ∈ T, 10 := by simp
            _ ≤ _ := sum_le_sum h10
          have hZs8 : Z.card * 8 ≤ ∑ c ∈ Z, w c := calc Z.card * 8 = ∑ _c ∈ Z, 8 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by have := hZw c hc; omega
          rw [sum_union hdTZ] at hsp; omega
        · omega
  -- Split P.card <= 4 vs P.card = 5!
  by_cases hP4 : P.card ≤ 4
  · have hT10 : ∀ c ∈ T, 10 ≤ w c := fun c hc => by
      have h := hTcap c hc; dsimp only [cap] at h; omega
    have hTcap2 : ∀ c ∈ T, cap c = 2 := fun c hc => by
      have h1 := hT10 c hc; have h2 := hTw11 c hc; dsimp only [cap]; omega
    have hsum_cap : ∑ c ∈ T, cap c = 2 * T.card := by
      calc ∑ c ∈ T, cap c = ∑ _c ∈ T, 2 := sum_congr rfl hTcap2
        _ = 2 * T.card := by simp [mul_comm]
    have hTle2 : T.card ≤ 2 := by
      have := hw_sum2 T ∅ 10 0 (disjoint_empty_right T) hT10 (fun _ h => absurd h (notMem_empty _))
      simp at this; omega
    let P10 := P.filter fun v => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    have hsum_P10 : ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) =
        ∑ v ∈ P10, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) := by
      symm; refine sum_subset (filter_subset _ P) fun v hvP hvn => ?_
      have hle9 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
        by_contra h; exact hvn (mem_filter.mpr ⟨hvP, by omega⟩)
      exact hd2_89_zero v hvP hle9 (Or.inl hT10)
    rw [hsum_P10, hsum_cap]
    by_cases hP10_le2 : P10.card ≤ 2
    · calc ∑ v ∈ P10, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
          ≤ ∑ _v ∈ P10, T.card := sum_le_sum fun v hv => hT_rle v (mem_filter.mp hv).1
        _ = P10.card * T.card := by simp
        _ ≤ 2 * T.card := Nat.mul_le_mul_right T.card hP10_le2
    · -- P10.card >= 3: then P10.card = 3 and P.card = 3 (since w0 <= 3, 3*w0 + c1 <= 9 -> c1 = 0 -> P = P10!)
      have hP10_w0 : P10 ⊆ univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 := fun v hv => by
        have hvP := (mem_filter.mp hv).1; have h10 := (mem_filter.mp hv).2
        rcases htypes v hvP with ⟨hd4, _, _⟩ | ⟨hd4, _, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact mem_filter.mpr ⟨mem_univ v, hd4⟩
        · exact mem_filter.mpr ⟨mem_univ v, hd4⟩
        · omega
        · omega
      have hP10_le3 : P10.card ≤ 3 := by
        have := card_le_card hP10_w0; omega
      have hP10_eq3 : P10.card = 3 := by omega
      have hTge1 : 1 ≤ T.card := card_pos.mpr hTne
      by_cases hT1 : T.card = 1
      · -- T.card = 1, cap = 2: show either s contributes 0, or some v != s contributes 0!
        by_cases hs12 : (L.filter fun e => e.card = 2 ∧ s ∈ e).card = 12
        · -- s has (0,0): if r s = 0 done; if r s >= 1 then some c1 notin T has w c1 >= 12 -> avail_ge1_of_00_mem gives r v = 0 for v != s!
          have hsP : s ∈ P := mem_filter.mpr ⟨mem_univ s, by omega⟩
          have hs_00 : (L.filter fun b => b.card = 4 ∧ s ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ s ∈ b).card = 0 := by
            rcases htypes s hsP with ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have hother0 : ∀ v ∈ P10, v ≠ s → need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card = 0 := by
            intro v hv hvne
            have hvP := (mem_filter.mp hv).1; have h10 := (mem_filter.mp hv).2
            have hv10 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧
                (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧
                (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1 := by
              rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨h4, h3, h10'⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
              · exact absurd (hs00 v hvP h12) hvne
              · exact ⟨h10', h4, h3⟩
              · omega
              · omega
            obtain ⟨hcard, _, _, _, _, hInSle⟩ := hout_decomp v hvP
            have hZ0 : (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0).card = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro c _ ⟨_, hvS, hav0⟩
              have hsNotS : s ∉ S c := fun hsS => by
                have := inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def s
                have hpos : 1 ≤ (univ.filter fun c' : Fin 6 => s ∈ S c').card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ c, hsS⟩⟩
                omega
              have hge1 := avail_ge1_of_00_mem L hsize hcov hb4 hvne.symm hs_00.1 hs_00.2 hsNotS hvS
              dsimp only [avail] at hav0; omega
            dsimp only [need]; rw [if_neg hvne]; omega
          have hsum_le1 : ∑ v ∈ P10, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) ≤ 1 := by
            by_cases hsP10 : s ∈ P10
            · rw [← add_sum_erase _ _ hsP10]
              have h0 : ∑ v ∈ P10.erase s, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) = 0 :=
                sum_eq_zero fun v hv => hother0 v (mem_of_mem_erase hv) (mem_erase.mp hv).1
              have h1 := hT_rle s hsP; omega
            · have h0 : ∑ v ∈ P10, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) = 0 :=
                sum_eq_zero fun v hv => hother0 v hv (fun h => hsP10 (h ▸ hv))
              omega
          omega
        · -- No (0,0) vertex in P10, so every v in P10 has d2 v = 10; and P10.card = 3 with 3*w0 + c1 <= 9 -> P = P10, so s in P10 and r s = 0!
          have hs_in_P10 : s ∈ P10 := by
            by_contra hsn
            have hsub : insert s P10 ⊆ P := insert_subset hsP (filter_subset _ P)
            have hP4e : P.card = 4 := by
              have h1 := card_le_card hsub; rw [card_insert_of_notMem hsn] at h1; omega
            have hsd4_0 : (L.filter fun b => b.card = 4 ∧ s ∈ b).card = 0 → False := fun h0 => by
              have hsub4 : insert s P10 ⊆ univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 :=
                insert_subset (mem_filter.mpr ⟨mem_univ s, h0⟩) hP10_w0
              have h1 := card_le_card hsub4; rw [card_insert_of_notMem hsn] at h1; omega
            rcases htypes s hsP with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h0, _, _⟩
            · exact hsd4_0 h0
            · exact hsd4_0 h0
            · have hge1 : 1 ≤ (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card :=
                card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ s, h1⟩⟩
              have hge3 : 3 ≤ (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card :=
                hP10_eq3 ▸ card_le_card hP10_w0
              omega
            · exact hsd4_0 h0
          have hrs0 : need s - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail s c).card = 0 := by
            by_contra hpos
            have hs10 : (L.filter fun e => e.card = 2 ∧ s ∈ e).card = 10 ∧
                (L.filter fun b => b.card = 4 ∧ s ∈ b).card = 0 ∧
                (L.filter fun b => b.card = 3 ∧ s ∈ b).card = 1 := by
              have h10 := (mem_filter.mp hs_in_P10).2
              rcases htypes s hsP with ⟨_, _, h12⟩ | ⟨h4, h3, h10'⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
              · exact absurd h12 hs12
              · exact ⟨h10', h4, h3⟩
              · omega
              · omega
            obtain ⟨hcard, hdTZ, _, _, hZw, hInSle⟩ := hout_decomp s hsP
            have hneeds : need s = 3 := by dsimp only [need]; rw [if_pos rfl]; omega
            have hZ2 : 2 ≤ (univ.filter fun c : Fin 6 => c ∉ T ∧ s ∉ S c ∧ avail s c = 0).card := by omega
            have := hw_sum2 T (univ.filter fun c : Fin 6 => c ∉ T ∧ s ∉ S c ∧ avail s c = 0) 10 10 hdTZ hT10
              (fun c hc => by have := hZw c hc; omega)
            omega
          rw [← add_sum_erase _ _ hs_in_P10, hrs0, zero_add]
          calc ∑ v ∈ P10.erase s, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
              ≤ ∑ _v ∈ P10.erase s, 1 := sum_le_sum fun v hv => by have := hT_rle v (mem_filter.mp (mem_of_mem_erase hv)).1; omega
            _ = (P10.erase s).card := by simp
            _ = 2 := by rw [card_erase_of_mem hs_in_P10]; omega
            _ = 2 * T.card := by omega
      · -- T.card = 2, cap = 4: every v in P10 has r v <= 1 (since r v = 2 -> sum w >= 39)!
        have hr1 : ∀ v ∈ P10, need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card ≤ 1 := by
          intro v hv
          by_contra hgt
          have hvP := (mem_filter.mp hv).1; have h10 := (mem_filter.mp hv).2
          obtain ⟨hcard, hdTZ, _, _, hZw, hInSle⟩ := hout_decomp v hvP
          rcases htypes v hvP with ⟨hd4, hd3, h12⟩ | ⟨hd4, hd3, h10'⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
          · have hvs : v = s := hs00 v hvP h12
            have hneed5 : need v = 5 := by dsimp only [need]; rw [if_pos hvs]; omega
            have hZ1 : 1 ≤ (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0).card := by omega
            have := hw_sum2 T (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0) 10 12 hdTZ hT10
              (fun c hc => by have := hZw c hc; omega)
            omega
          · have hneed4 : need v ≤ 4 := by dsimp only [need]; split_ifs <;> omega
            have hZ1 : 1 ≤ (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0).card := by omega
            have := hw_sum2 T (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0) 10 10 hdTZ hT10
              (fun c hc => by have := hZw c hc; omega)
            omega
          · omega
          · omega
        calc ∑ v ∈ P10, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
            ≤ ∑ _v ∈ P10, 1 := sum_le_sum hr1
          _ = P10.card := by simp
          _ ≤ 2 * T.card := by omega
  · -- P.card = 5: n3 = 5, sum w = 35, every v in P has d2 v in {8, 9}!
    have hP5 : P.card = 5 := by omega
    have hn3_5 : (L.filter fun b => b.card = 3).card = 5 := by
      by_contra hne
      have h6 : (L.filter fun b => b.card = 3).card = 6 := by omega
      have hle4 := hP_le4 h6
      change P.card ≤ 4 at hle4; omega
    have hsum35 : ∑ c : Fin 6, w c = 35 := by omega
    have hd2_le9 : ∀ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
      intro v hvP
      by_contra hgt
      have hv10 : 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by omega
      -- Compute sum d2 >= 45 > 43!
      let P0 := P.filter fun u => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0
      let P1 := P.filter fun u => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1
      have hu : P = P0 ∪ P1 := by
        ext u; simp only [P0, P1, mem_union, mem_filter]
        constructor
        · intro huP; rcases htypes u huP with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
          · exact Or.inl ⟨huP, h⟩
          · exact Or.inl ⟨huP, h⟩
          · exact Or.inr ⟨huP, h⟩
          · exact Or.inl ⟨huP, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hd : Disjoint P0 P1 := disjoint_left.mpr fun u h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hP01 : P0.card + P1.card = 5 := by rw [← card_union_of_disjoint hd, ← hu, hP5]
      have hP0_le : P0.card ≤ (univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0).card :=
        card_le_card fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩
      have hP1_le : P1.card ≤ (univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1).card :=
        card_le_card fun u hu => mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩
      have hP0_le2 : P0.card ≤ 2 := by omega
      have hvP0 : v ∈ P0 := by
        rcases htypes v hvP with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact mem_filter.mpr ⟨hvP, h⟩
        · exact mem_filter.mpr ⟨hvP, h⟩
        · omega
        · omega
      have hsum_P0 : 8 * (P0.card - 1) + 10 ≤ ∑ u ∈ P0, (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
        rw [← add_sum_erase _ _ hvP0]
        have h1 : 8 * (P0.erase v).card ≤ ∑ u ∈ P0.erase v, (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
          calc 8 * (P0.erase v).card = ∑ _u ∈ P0.erase v, 8 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun u hu => (mem_filter.mp (mem_filter.mp (mem_of_mem_erase hu)).1).2
        rw [card_erase_of_mem hvP0] at h1; omega
      have hsum_P1 : 9 * P1.card ≤ ∑ u ∈ P1, (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
        calc 9 * P1.card = ∑ _u ∈ P1, 9 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun u hu => by
              have huP := (mem_filter.mp hu).1; have hd4 := (mem_filter.mp hu).2
              rcases htypes u huP with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h9⟩ | ⟨h, _, _⟩ <;> omega
      have hsum_tot : ∑ u ∈ P, (L.filter fun e => e.card = 2 ∧ u ∈ e).card =
          (∑ u ∈ P0, (L.filter fun e => e.card = 2 ∧ u ∈ e).card) +
          (∑ u ∈ P1, (L.filter fun e => e.card = 2 ∧ u ∈ e).card) := by rw [hu, sum_union hd]
      have hpair' : 2 * (∑ u ∈ P, (L.filter fun e => e.card = 2 ∧ u ∈ e).card) + 6 * 5 ≤ 5 * 4 + 96 := by
        have hp := hpair; change 2 * (∑ u ∈ P, (L.filter fun e => e.card = 2 ∧ u ∈ e).card) + 6 * (L.filter fun b => b.card = 3).card ≤ P.card * (P.card - 1) + 96 at hp
        rw [hP5, hn3_5] at hp; exact hp
      have hP0_pos : 1 ≤ P0.card := card_pos.mpr ⟨v, hvP0⟩
      omega
    have hTle3 : T.card ≤ 3 := by
      have := hw_sum2 T ∅ 8 0 (disjoint_empty_right T) hTw8 (fun _ h => absurd h (notMem_empty _))
      simp at this; omega
    have hTge1 : 1 ≤ T.card := card_pos.mpr hTne
    by_cases hT1 : T.card = 1
    · have h0 : ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) = 0 :=
        sum_eq_zero fun v hv => hd2_89_zero v hv (hd2_le9 v hv) (Or.inr ⟨hT1, hsum35⟩)
      omega
    · by_cases hT2 : T.card = 2
      · -- Every v in P has r v <= 1
        have hr1 : ∀ v ∈ P, need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card ≤ 1 := by
          intro v hvP
          by_contra hgt
          obtain ⟨hcard, hdTZ, hdTI, hdZI, hZw, hInSle⟩ := hout_decomp v hvP
          let Z := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0
          change (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card + (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∈ S c).card + Z.card + T.card = 6 at hcard
          change Disjoint T Z at hdTZ
          change ∀ c ∈ Z, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c at hZw
          rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨hd4, hd3, h9⟩ | ⟨hd4, hd3, h8⟩
          · have := hd2_le9 v hvP; omega
          · have := hd2_le9 v hvP; omega
          · have hneed3 : need v ≤ 3 := by dsimp only [need]; split_ifs <;> omega
            have hZ2 : 2 ≤ Z.card := by omega
            have := hw_sum2 T Z 8 9 hdTZ hTw8 (fun c hc => by have := hZw c hc; omega)
            omega
          · have hneed2 : need v ≤ 2 := by dsimp only [need]; split_ifs <;> omega
            have hZ2 : 2 ≤ Z.card := by omega
            have := hw_sum2 T Z 8 8 hdTZ hTw8 (fun c hc => by have := hZw c hc; omega)
            -- Note 2*8 + 2*8 + 2*3 = 38 > 35!
            omega
        by_cases hex89 : ∃ c ∈ T, w c ≤ 9
        · obtain ⟨c₀, hc₀T, hc₀9⟩ := hex89
          have hcap_ge : 6 ≤ ∑ c ∈ T, cap c := by
            rw [← add_sum_erase _ _ hc₀T]
            have hc₀4 : 4 ≤ cap c₀ := by dsimp only [cap]; omega
            have hrest : 2 ≤ ∑ c ∈ T.erase c₀, cap c := by
              have hne : (T.erase c₀).Nonempty := card_pos.mp (by rw [card_erase_of_mem hc₀T]; omega)
              obtain ⟨c₁, hc₁⟩ := hne
              have hc1_2 : 2 ≤ cap c₁ := by have := hTw11 c₁ (mem_of_mem_erase hc₁); dsimp only [cap]; omega
              exact hc1_2.trans (single_le_sum (fun _ _ => Nat.zero_le _) hc₁)
            omega
          calc ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
              ≤ ∑ _v ∈ P, 1 := sum_le_sum hr1
            _ = 5 := by simp [hP5]
            _ ≤ ∑ c ∈ T, cap c := by omega
        · push Not at hex89
          have hT10 : ∀ c ∈ T, 10 ≤ w c := fun c hc => by have := hex89 c hc; omega
          have h0 : ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card) = 0 :=
            sum_eq_zero fun v hv => hd2_89_zero v hv (hd2_le9 v hv) (Or.inl hT10)
          omega
      · -- T.card = 3: every c notin T has w c <= 4, at most one c in T has w c >= 10, so sum cap >= 10 >= 5 >= sum r!
        have hT3 : T.card = 3 := by omega
        have hout_w4 : ∀ c : Fin 6, c ∉ T → w c ≤ 4 := fun c hc => by
          by_contra hgt
          have hwc6 : 6 ≤ w c := by
            have := hw_eq c; have := hw_ge3 c
            rcases Nat.eq_zero_or_pos (a c) with ha0 | ha1 <;> omega
          have hd : Disjoint T {c} := disjoint_singleton_right.mpr hc
          have := hw_sum2 T {c} 8 6 hd hTw8 (fun x hx => by rw [mem_singleton.mp hx]; exact hwc6)
          simp at this; omega
        have hr1 : ∀ v ∈ P, need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card ≤ 1 := by
          intro v hvP
          obtain ⟨hcard, _, _, _, _, hInSle⟩ := hout_decomp v hvP
          have hZ0 : (univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro c _ ⟨hcT, hvS, hav0⟩
            have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
            have h2 := hout_w4 c hcT
            have h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := (mem_filter.mp hvP).2
            rw [← hw_def c] at h1; dsimp only [avail] at hav0; omega
          rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨hd4, hd3, h9⟩ | ⟨hd4, hd3, h8⟩
          · have := hd2_le9 v hvP; omega
          · have := hd2_le9 v hvP; omega
          · dsimp only [need]; split_ifs <;> omega
          · dsimp only [need]; split_ifs <;> omega
        have hT10_le1 : (T.filter fun c => 10 ≤ w c).card ≤ 1 := by
          by_contra hgt
          let T10 := T.filter fun c => 10 ≤ w c
          let T8 := T \ T10
          have hd : Disjoint T10 T8 := disjoint_sdiff
          have hu : T10 ∪ T8 = T := union_sdiff_of_subset (filter_subset _ T)
          have hcard : T10.card + T8.card = 3 := by rw [← card_union_of_disjoint hd, hu, hT3]
          have hgt' : 2 ≤ T10.card := by change ¬ T10.card ≤ 1 at hgt; omega
          have := hw_sum2 T10 T8 10 8 hd (fun c hc => (mem_filter.mp hc).2) (fun c hc => hTw8 c (mem_sdiff.mp hc).1)
          omega
        have hcap_ge10 : 10 ≤ ∑ c ∈ T, cap c := by
          let T10 := T.filter fun c => 10 ≤ w c
          let T8 := T \ T10
          have hd : Disjoint T10 T8 := disjoint_sdiff
          have hu : T10 ∪ T8 = T := union_sdiff_of_subset (filter_subset _ T)
          have hcard : T10.card + T8.card = 3 := by rw [← card_union_of_disjoint hd, hu, hT3]
          have hT10_le1' : T10.card ≤ 1 := hT10_le1
          rw [← hu, sum_union hd]
          have s1 : T10.card * 2 ≤ ∑ c ∈ T10, cap c := calc T10.card * 2 = ∑ _c ∈ T10, 2 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by have := hTw11 c (mem_filter.mp hc).1; dsimp only [cap]; omega
          have s2 : T8.card * 4 ≤ ∑ c ∈ T8, cap c := calc T8.card * 4 = ∑ _c ∈ T8, 4 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by
              have hnot10 : ¬ 10 ≤ w c := fun h => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, h⟩)
              dsimp only [cap]; omega
          omega
        calc ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
            ≤ ∑ _v ∈ P, 1 := sum_le_sum hr1
          _ = 5 := by simp [hP5]
          _ ≤ ∑ c ∈ T, cap c := by omega


/-- Fast `base_match_two_vertices` when `R = {c₀}` and `(S c₀).card = 11`. -/
private lemma base_match_two_vertices_R1 (L : Finset Block13)
    {k : ℕ} (S : Fin k → Block13)
    (R : Finset (Fin k)) (A_all : Fin k → Block13)
    (hnotS : ∀ c ∈ R, ∀ v ∈ A_all c, v ∉ S c)
    (hcond : ∃ c₀, R = {c₀} ∧ (S c₀).card = 11 ∧
      ∀ v ∈ A_all c₀, 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₀)).card) :
    ∃ N_base : Fin k → Finset Block13,
      (∀ c, N_base c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ A_all c, ∃ e ∈ N_base c, v ∈ e) := by
  obtain ⟨c₀, rfl, hw11, hav1⟩ := hcond
  by_cases hemp : A_all c₀ = ∅
  · refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
      fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl, ?_⟩
    intro c hc v hv; rw [mem_singleton.mp hc, hemp] at hv; exact absurd hv (notMem_empty v)
  · obtain ⟨v, hvA⟩ := nonempty_iff_ne_empty.mpr hemp
    obtain ⟨e₀, he₀⟩ := card_pos.mp (hav1 v hvA)
    obtain ⟨he₀Lv, he₀disj⟩ := mem_filter.mp he₀
    obtain ⟨he₀L, he₀2, _⟩ := mem_filter.mp he₀Lv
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

/-- Nuclear Lemma 2: In General (`cA = 20, cAv = 21, fix_mask = ∅`), any stuck witness `v ∈ B_c` with `b ≤ 2` uses EVERY light color outside `inS v`! -/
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
    (hmode : (ctx.cA = 20 ∧ ctx.cAv = 21 ∧ ctx.fix_mask = ∅) ∨
             (ctx.cA = 22 ∧ ctx.cAv = 21 ∧ ctx.fix_mask = {5} ∧ ctx.w 0 ≤ 8 ∧ ctx.w 5 = 4))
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
  rcases hmode with ⟨hcA, hcAv, hfix⟩ | ⟨_, _, _, hw0_8, _⟩
  · -- General case: m c1 = m c2 = 3 -> every other c in R has m c >= 2 -> R.card <= 3 and Light.card >= 3!
    have hR_heavy : ∀ c ∈ R, 6 ≤ ctx.w c := ctx.no_light_in_R hstuck
    have hR_m2 : ∀ c ∈ R, 2 ≤ ctx.m c := fun c hc => (ctx.m_ge2_iff c).mpr (hR_heavy c hc)
    have hsum_m_eq := ctx.sum_m
    have hR_le3 : R.card ≤ 3 := by
      have hsp : ∑ c : Fin 6, ctx.m c = ctx.m c₁ + ctx.m c₂ + (∑ c ∈ (R.erase c₁).erase c₂, ctx.m c) +
          ∑ c ∈ univ \ R, ctx.m c := by
        have h1 : ∑ c ∈ R, ctx.m c = ctx.m c₁ + ctx.m c₂ + ∑ c ∈ (R.erase c₁).erase c₂, ctx.m c := by
          have hc2in : c₂ ∈ R.erase c₁ := mem_erase.mpr ⟨hne.symm, hc2R⟩
          rw [← add_sum_erase R ctx.m hc1R, ← add_sum_erase (R.erase c₁) ctx.m hc2in]; omega
        have h2 : (∑ c ∈ R, ctx.m c) + ∑ c ∈ univ \ R, ctx.m c = ∑ c : Fin 6, ctx.m c := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ R)]
        omega
      have s1 : 2 * (R.card - 2) ≤ ∑ c ∈ (R.erase c₁).erase c₂, ctx.m c := by
        have hc : ((R.erase c₁).erase c₂).card = R.card - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hc2R⟩), card_erase_of_mem hc1R]; omega
        calc 2 * (R.card - 2) = ∑ _c ∈ (R.erase c₁).erase c₂, 2 := by simp [hc, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => hR_m2 c (mem_of_mem_erase (mem_of_mem_erase hc))
      have s2 : (6 - R.card) ≤ ∑ c ∈ univ \ R, ctx.m c := by
        have hc : (univ \ R).card = 6 - R.card := by
          rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin]
        calc 6 - R.card = ∑ _c ∈ univ \ R, 1 := by simp [hc]
          _ ≤ _ := sum_le_sum fun c _ => ctx.m_ge1 c
      have hR6 : R.card ≤ 6 := (card_le_card (subset_univ R)).trans (by simp)
      omega
    have hL_ge3 : 3 ≤ ctx.Light.card := by
      have hc1H : c₁ ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c₁, hR_heavy c₁ hc1R⟩
      have hc2H : c₂ ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ c₂, hR_heavy c₂ hc2R⟩
      have hsp : ∑ c : Fin 6, ctx.m c = ctx.m c₁ + ctx.m c₂ + (∑ c ∈ (ctx.Heavy.erase c₁).erase c₂, ctx.m c) +
          ∑ c ∈ ctx.Light, ctx.m c := by
        have h1 : ∑ c ∈ ctx.Heavy, ctx.m c = ctx.m c₁ + ctx.m c₂ + ∑ c ∈ (ctx.Heavy.erase c₁).erase c₂, ctx.m c := by
          have hc2in : c₂ ∈ ctx.Heavy.erase c₁ := mem_erase.mpr ⟨hne.symm, hc2H⟩
          rw [← add_sum_erase ctx.Heavy ctx.m hc1H, ← add_sum_erase (ctx.Heavy.erase c₁) ctx.m hc2in]; omega
        have h2 : (∑ c ∈ ctx.Heavy, ctx.m c) + ∑ c ∈ ctx.Light, ctx.m c = ∑ c : Fin 6, ctx.m c := by
          have hu : ctx.Heavy ∪ ctx.Light = univ := by
            ext c; simp only [Heavy, Light, mem_union, mem_filter, mem_univ, true_and, iff_true]; have := ctx.w_ne5 c; omega
          have hd : Disjoint ctx.Heavy ctx.Light := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [← sum_union hd, hu]
        omega
      have hH_ge2 : 2 ≤ ctx.Heavy.card := by
        have hsub : ({c₁, c₂} : Finset (Fin 6)) ⊆ ctx.Heavy := insert_subset hc1H (singleton_subset_iff.mpr hc2H)
        have := card_le_card hsub; rw [card_pair hne] at this; exact this
      have s1 : 2 * (ctx.Heavy.card - 2) ≤ ∑ c ∈ (ctx.Heavy.erase c₁).erase c₂, ctx.m c := by
        have hc : ((ctx.Heavy.erase c₁).erase c₂).card = ctx.Heavy.card - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hc2H⟩), card_erase_of_mem hc1H]; omega
        calc 2 * (ctx.Heavy.card - 2) = ∑ _c ∈ (ctx.Heavy.erase c₁).erase c₂, 2 := by simp [hc, mul_comm]
          _ ≤ _ := sum_le_sum fun c hc => (ctx.m_ge2_iff c).mpr (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hc))).2
      have s2 : ctx.Light.card ≤ ∑ c ∈ ctx.Light, ctx.m c := calc ctx.Light.card = ∑ _c ∈ ctx.Light, 1 := by simp
        _ ≤ _ := sum_le_sum fun c _ => ctx.m_ge1 c
      have := ctx.light_heavy_card; omega
    -- c1 is stuck at b = 0 (since A c1 = {v0} has card 1), so v0 uses EVERY light color outside inS v0!
    obtain ⟨b1, hb1_lt, hb1_ge⟩ := ctx.stuck_witness hc1R (hstuck c₁ hc1R)
    have hb1_0 : b1 = 0 := by rw [hA_eq c₁ hc1R, card_singleton] at hb1_lt; omega
    have hv1_stuck : ctx.avail v₀ c₁ + 1 ≤ ctx.degR R v₀ + 0 := by
      have hneB : ((ctx.A c₁).filter fun v => ctx.avail v c₁ + 1 ≤ ctx.degR R v + b1).Nonempty := card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hneB
      have hu0 : u = v₀ := mem_singleton.mp ((hA_eq c₁ hc1R) ▸ (mem_filter.mp hu).1)
      have := (mem_filter.mp hu).2; subst hu0; omega
    have huse_L : ∀ cL ∈ ctx.Light, v₀ ∉ ctx.S cL → v₀ ∈ ctx.A cL := fun cL hcL hvSL =>
      ctx.stuck_uses_all_light hcA hcAv hfix (by omega) (by rw [hA_eq c₁ hc1R, card_singleton]; omega) hv1 hv1_stuck
        (mem_filter.mp hcL).2 hvSL
    -- Any cL with w cL = 3 cannot contain v0 (by w2min_cover: S cL subset S c1 since m c1 = 3!)
    have hnot_w3 : ∀ cL : Fin 6, ctx.w cL = 3 → v₀ ∉ ctx.S cL := fun cL hw3 hvS => by
      have hwc1_9 : 9 ≤ ctx.w c₁ := by have := ctx.hw_eq c₁; dsimp only [m] at hm12_eq3; omega
      have hcov3 := w2min_cover ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 ctx.hc3 ctx.S ctx.hS_def
        (fun a b A h1 h2 => ctx.hw2_inter a b A h1 (by rw [ctx.hw_def a, ctx.hw_def b]; exact h2))
        (by rw [← ctx.hw_def cL, color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 c₁, ← ctx.ha_def c₁, ← ctx.hb_def c₁]; dsimp only [m] at hm12_eq3; omega)
        (by rw [← ctx.hw_def cL, ← ctx.hw_def c₁]; omega)
      exact ctx.not_mem_S_of_mem_A hv1 (hcov3 hvS)
    -- Count colors used by v0: R (disjoint from Light) union (Light \ inS v0)
    let L_out := ctx.Light.filter fun cL => v₀ ∉ ctx.S cL
    have hdRL : Disjoint R L_out := disjoint_left.mpr fun c h1 h2 => by
      have := hR_heavy c h1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    have hsub_A : R ∪ L_out ⊆ univ.filter fun c : Fin 6 => v₀ ∈ ctx.A c := fun c hc => by
      rcases mem_union.mp hc with h1 | h2
      · exact mem_filter.mpr ⟨mem_univ c, (hA_eq c h1) ▸ mem_singleton_self v₀⟩
      · exact mem_filter.mpr ⟨mem_univ c, huse_L c (mem_filter.mp h2).1 (mem_filter.mp h2).2⟩
    have hneed_ge : R.card + L_out.card ≤ ctx.need v₀ := by
      dsimp only [need]; rw [← ctx.hAdeg v₀ hv₀P, ← card_union_of_disjoint hdRL]; exact card_le_card hsub_A
    have hL_in_le : (ctx.Light.filter fun cL => v₀ ∈ ctx.S cL).card ≤ ctx.d4 v₀ + ctx.d3 v₀ := by
      rw [← ctx.inS_card v₀]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
    have hL_split : L_out.card + (ctx.Light.filter fun cL => v₀ ∈ ctx.S cL).card = ctx.Light.card := by
      have hd_io : Disjoint L_out (ctx.Light.filter fun cL => v₀ ∈ ctx.S cL) :=
        disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
      rw [← card_union_of_disjoint hd_io]
      congr 1; ext c; simp only [L_out, mem_union, mem_filter]; tauto
    rcases ctx.P_bounds.2.2.1 v₀ hv₀P with ⟨hd4, hd3, h12⟩ | ⟨hd4, hd3, h10⟩ | ⟨hd4, hd3, h9⟩ | ⟨hd4, hd3, h8⟩
    · have h1 : ctx.m c₁ * ctx.m c₂ = 9 := by rw [hm12_eq3.1, hm12_eq3.2]
      omega
    · -- d2 v0 = 10, d4 = 0, d3 = 1: any cL in Light containing v0 must have w cL = 3, impossible by hnot_w3!
      have hLin0 : (ctx.Light.filter fun cL => v₀ ∈ ctx.S cL).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro cL hcL hvS
        have hwc4 := (mem_filter.mp hcL).2
        have hwc3 : ctx.w cL = 3 := by
          rw [ctx.hS_def cL, mem_biUnion] at hvS
          obtain ⟨A0, hA0f, hvA0⟩ := hvS
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter ctx.hL3_def A0
          have h4 := ctx.hb4 A0.1 hA0L
          have hA0_3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ ctx.d4 v₀ := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          have hb1 : 1 ≤ ctx.b cL := by
            rw [ctx.hb_def cL]; exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hA0f).2, hA0_3⟩⟩
          have := ctx.hw_eq cL; omega
        exact hnot_w3 cL hwc3 hvS
      dsimp only [need] at hneed_ge; split_ifs at hneed_ge <;> omega
    · dsimp only [need] at hneed_ge; split_ifs at hneed_ge <;> omega
    · dsimp only [need] at hneed_ge; split_ifs at hneed_ge <;> omega
  · -- DC1: w 0 <= 8 -> every color has w c <= 8 -> m c <= 2, contradicting m c1 = 3!
    have hw1_8 : ctx.w c₁ ≤ 8 := (ctx.hw_sort 0 c₁ (Fin.zero_le c₁)).trans hw0_8
    dsimp only [m] at hm12_eq3
    have := ctx.hw_eq c₁; have := ctx.ha_le2 c₁; omega

-- Shared geometric helpers on `Ctx6` for `pr2_ok` and `pr3_contra`

private lemma w2min_cover_w3 {cL cH : Fin 6} (hw3 : ctx.w cL = 3) (hm3 : 3 ≤ ctx.m cH) :
    ctx.S cL ⊆ ctx.S cH := by
  have hwcH : 9 ≤ ctx.w cH := by have := ctx.hw_eq cH; dsimp only [m] at hm3; omega
  exact w2min_cover ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 ctx.hc3 ctx.S ctx.hS_def
    (fun a b A h1 h2 => ctx.hw2_inter a b A h1 (by rw [ctx.hw_def a, ctx.hw_def b]; exact h2))
    (by rw [← ctx.hw_def cL, color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 cH,
            ← ctx.ha_def cH, ← ctx.hb_def cH]; dsimp only [m] at hm3; omega)
    (by rw [← ctx.hw_def cL, ← ctx.hw_def cH]; omega)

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

private lemma avail_ge_12_sub_of_in_w4 {v : Fin 13} (hvP : v ∈ ctx.P) (hd9 : ctx.d2 v = 9)
    {cL : Fin 6} (hw4 : ctx.w cL = 4) (hvSL : v ∈ ctx.S cL)
    {c : Fin 6} (hw9 : 9 ≤ ctx.w c) (hvS : v ∉ ctx.S c) :
    12 ≤ ctx.avail v c + ctx.w c := by
  have hd3_0 : ctx.d3 v = 0 := by
    rcases ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h3, _⟩ | ⟨_, _, h⟩ <;> omega
  have hin4 : 1 ≤ (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ ctx.w (ctx.c3 A) = 4).card := by
    rw [ctx.hS_def cL, mem_biUnion] at hvSL
    obtain ⟨A0, hA0f, hvA0⟩ := hvSL
    obtain ⟨hA0L, hA03⟩ := mem_L3_filter ctx.hL3_def A0
    have h4 := ctx.hb4 A0.1 hA0L
    have hA0_4 : A0.1.card = 4 := by
      by_contra hne4
      have : 1 ≤ ctx.d3 v := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
      omega
    exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hvA0, hA0_4, (mem_filter.mp hA0f).2.symm ▸ hw4⟩⟩
  have hm3 : 3 ≤ ctx.a c + ctx.b c := by have := ctx.hw_eq c; have := ctx.ha_le2 c; omega
  have hbon := avail_ge_exact_bonus ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.hno3 ctx.c3 ctx.hc3 ctx.S ctx.hS_def
    ctx.a ctx.b ctx.ha_def ctx.hb_def
    (fun c₁ c₂ A h1 h2 => ctx.hw2_inter c₁ c₂ A h1 (by rw [ctx.hw_def c₁, ctx.hw_def c₂]; exact h2))
    (fun c' hc' => ctx.hlight_one c' (by rw [ctx.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (ctx.S c').card = ctx.w c' := fun c' => (ctx.hw_def c').symm
  simp_rw [hrew] at hbon
  have hbf : 3 ≤ min 3 (max ((if 9 ≤ ctx.w c then ctx.a c else 0) + (if 8 ≤ ctx.w c then ctx.b c else 0)) (if ctx.a c = 2 then 1 else 0)) := by
    rw [if_pos hw9, if_pos (by omega : 8 ≤ ctx.w c)]; omega
  have hmul : 3 ≤ (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ ctx.w (ctx.c3 A) = 4).card *
      min 3 (max ((if 9 ≤ ctx.w c then ctx.a c else 0) + (if 8 ≤ ctx.w c then ctx.b c else 0)) (if ctx.a c = 2 then 1 else 0)) :=
    calc 3 = 1 * 3 := by norm_num
      _ ≤ _ := Nat.mul_le_mul hin4 hbf
  dsimp only [avail, d2] at hd9 ⊢; omega

private lemma avail_ge_bonus_w3 {v : Fin 13} (hd4 : ctx.d4 v = 0)
    {cL : Fin 6} (hw3 : ctx.w cL = 3) (hvSL : v ∈ ctx.S cL)
    {c : Fin 6} (hw7 : 7 ≤ ctx.w c) (hvS : v ∉ ctx.S c) :
    ctx.d2 v + (if 8 ≤ ctx.w c then 2 else 1) ≤ ctx.avail v c + ctx.w c := by
  have hin3 : 1 ≤ (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ ctx.w (ctx.c3 A) = 3).card := by
    rw [ctx.hS_def cL, mem_biUnion] at hvSL
    obtain ⟨A0, hA0f, hvA0⟩ := hvSL
    obtain ⟨hA0L, hA03⟩ := mem_L3_filter ctx.hL3_def A0
    have h4 := ctx.hb4 A0.1 hA0L
    have hA0_3 : A0.1.card = 3 := by
      by_contra hne3
      have : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A0.1, mem_filter.mpr ⟨hA0L, by omega, hvA0⟩⟩
      omega
    exact card_pos.mpr ⟨A0, mem_filter.mpr ⟨mem_attach _ _, hvA0, hA0_3, (mem_filter.mp hA0f).2.symm ▸ hw3⟩⟩
  have hbon := avail_ge_exact_bonus ctx.L ctx.L3 ctx.hL3_def ctx.hlin ctx.hno3 ctx.c3 ctx.hc3 ctx.S ctx.hS_def
    ctx.a ctx.b ctx.ha_def ctx.hb_def
    (fun c₁ c₂ A h1 h2 => ctx.hw2_inter c₁ c₂ A h1 (by rw [ctx.hw_def c₁, ctx.hw_def c₂]; exact h2))
    (fun c' hc' => ctx.hlight_one c' (by rw [ctx.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (ctx.S c').card = ctx.w c' := fun c' => (ctx.hw_def c').symm
  simp_rw [hrew] at hbon
  have hwe := ctx.hw_eq c; have ha2 := ctx.ha_le2 c
  have hbf : (if 8 ≤ ctx.w c then 2 else 1) ≤
      min 2 ((if 8 ≤ ctx.w c then ctx.a c else 0) + (if 7 ≤ ctx.w c then ctx.b c else 0)) := by
    rw [if_pos hw7]; split_ifs with h8 <;> omega
  have hmul : (if 8 ≤ ctx.w c then 2 else 1) ≤
      (ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ ctx.w (ctx.c3 A) = 3).card *
      min 2 ((if 8 ≤ ctx.w c then ctx.a c else 0) + (if 7 ≤ ctx.w c then ctx.b c else 0)) :=
    calc (if 8 ≤ ctx.w c then 2 else 1) = 1 * (if 8 ≤ ctx.w c then 2 else 1) := by ring
      _ ≤ _ := Nat.mul_le_mul hin3 hbf
  dsimp only [avail, d2] at ⊢; omega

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

/-- If `w cL = 4` and `9 ≤ w cH` (`3 ≤ m cH`), every block of color `cH` intersects `S cL`,
    so `(P ∩ S cL).card ≤ 1` (since every `v ∈ P ∩ S cL` has `d4 v = 1, d3 v = 0`, hence `v ∉ S cH`). -/
private lemma P_inter_S4_le1 {cL cH : Fin 6} (hwL : ctx.w cL = 4) (hwH : 9 ≤ ctx.w cH) :
    (ctx.P.filter fun v => v ∈ ctx.S cL).card ≤ 1 := by
  have hmH : 3 ≤ ctx.m cH := by dsimp only [m]; have := ctx.hw_eq cH; have := ctx.ha_le2 cH; omega
  have hB_card : (ctx.L3.attach.filter fun A => ctx.c3 A = cH).card = ctx.m cH := by
    dsimp only [m]; rw [ctx.ha_def cH, ctx.hb_def cH]
    exact color_block_count_eq_a_add_b ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 cH
  have hpick : ∀ A ∈ ctx.L3.attach.filter (fun A => ctx.c3 A = cH), ∃ u, u ∈ A.1 ∩ ctx.S cL := by
    intro A hA
    have hcA := (mem_filter.mp hA).2
    have hA4 : A.1.card ≤ 4 := ctx.hb4 A.1 (mem_L3_filter ctx.hL3_def A).1
    exact ctx.hw2_inter cH cL A hcA (by omega)
  choose f hf using fun (A : ↑(ctx.L3.attach.filter fun A => ctx.c3 A = cH)) => hpick A.1 A.2
  have hfinj : Function.Injective f := by
    intro A₁ A₂ heq
    by_contra hne
    have hne1 : A₁.1 ≠ A₂.1 := fun h => hne (Subtype.ext h)
    have h1 := mem_inter.mp (hf A₁)
    have h2 := mem_inter.mp (hf A₂)
    have hne_c := ctx.hc3 A₁.1 A₂.1 hne1 ⟨f A₁, mem_inter.mpr ⟨h1.1, heq ▸ h2.1⟩⟩
    exact hne_c ((mem_filter.mp A₁.2).2.trans (mem_filter.mp A₂.2).2.symm)
  have hfsub : univ.image f ⊆ ctx.S cH ∩ ctx.S cL := by
    intro u hu
    obtain ⟨A, _, rfl⟩ := mem_image.mp hu
    have h1 := mem_inter.mp (hf A)
    exact mem_inter.mpr ⟨ctx.hS_def cH ▸ mem_biUnion.mpr ⟨A.1, A.2, h1.1⟩, h1.2⟩
  have hSH_ge3 : 3 ≤ (ctx.S cH ∩ ctx.S cL).card := by
    calc 3 ≤ (ctx.L3.attach.filter fun A => ctx.c3 A = cH).card := by omega
      _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ (ctx.S cH ∩ ctx.S cL).card := card_le_card hfsub
  have hdisj : Disjoint (ctx.P.filter fun v => v ∈ ctx.S cL) (ctx.S cH ∩ ctx.S cL) := by
    refine disjoint_left.mpr fun v hv1 hv2 => ?_
    have hvP := (mem_filter.mp hv1).1; have hvSL := (mem_filter.mp hv1).2
    have hvSH := (mem_inter.mp hv2).1
    have hne_c : cL ≠ cH := fun h => by rw [h] at hwL; omega
    -- `v ∈ S cL` (`w cL = 4`) means `v` lies in a 4-block, so `d4 v = 1`, `d3 v = 0`, `inS_card v = 1`
    rw [ctx.hS_def cL, mem_biUnion] at hvSL
    obtain ⟨B, hBf, hvB⟩ := hvSL
    have h1 := ctx.hlight_one cL (by omega)
    have hB_eq : ctx.S cL = B.1 := by
      obtain ⟨X, hX⟩ := card_eq_one.mp h1
      have hBX : B = X := mem_singleton.mp (hX ▸ hBf)
      rw [ctx.hS_def cL, hX, singleton_biUnion, hBX]
    have hB4 : B.1.card = 4 := by rw [← hB_eq, ← ctx.hw_def cL, hwL]
    have hd4_pos : 1 ≤ ctx.d4 v := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_L3_filter ctx.hL3_def B).1, hB4, hvB⟩⟩
    have hd43 : ctx.d4 v + ctx.d3 v = 1 := by
      rcases ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, _, _⟩ <;> omega
    have h2 : 2 ≤ (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card := by
      have hsub : ({cL, cH} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.S c := by
        intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, ctx.hS_def c ▸ mem_biUnion.mpr ⟨B, hBf, hvB⟩⟩
        · exact mem_filter.mpr ⟨mem_univ _, hvSH⟩
      calc 2 = ({cL, cH} : Finset (Fin 6)).card := (card_pair hne_c).symm
        _ ≤ _ := card_le_card hsub
    have := ctx.inS_card v; omega
  have hunion : (ctx.P.filter fun v => v ∈ ctx.S cL) ∪ (ctx.S cH ∩ ctx.S cL) ⊆ ctx.S cL :=
    union_subset (fun v hv => (mem_filter.mp hv).2) inter_subset_right
  have hle4 : ((ctx.P.filter fun v => v ∈ ctx.S cL) ∪ (ctx.S cH ∩ ctx.S cL)).card ≤ 4 := by
    calc _ ≤ (ctx.S cL).card := card_le_card hunion
      _ = ctx.w cL := (ctx.hw_def cL).symm
      _ = 4 := hwL
  rw [card_union_of_disjoint hdisj] at hle4; omega

private structure Gen6Ctx where
  ctx : Ctx6
  hcA : ctx.cA = 20
  hcAv : ctx.cAv = 21
  hfix : ctx.fix_mask = ∅
  hsmax : ∀ v ∈ ctx.P, ctx.d2 v ≤ ctx.d2 ctx.s
  hnot_dc1 : ¬ (ctx.P.card = 4 ∧ ctx.w 0 ≤ 8 ∧ 6 ≤ ctx.w 4 ∧ ctx.w 5 = 4)
  hnot_dc2 : ¬ (ctx.P.card = 3 ∧ (∀ v ∈ ctx.P, 10 ≤ ctx.d2 v) ∧
    10 ≤ ctx.w 0 ∧ 9 ≤ ctx.w 1 ∧ 6 ≤ ctx.w 2 ∧ ctx.w 2 ≤ 7 ∧ ctx.w 3 ≤ 4)

namespace Gen6Ctx

variable (g : Gen6Ctx)

private lemma Light_Heavy_card : g.ctx.Heavy.card + g.ctx.Light.card = 6 := by
  have hd : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu : g.ctx.Heavy ∪ g.ctx.Light = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.ctx.w_ne5 c; omega
  rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]

private lemma Light_bounds : 1 ≤ g.ctx.Light.card ∧ g.ctx.Light.card ≤ 4 := by
  have hHL := g.Light_Heavy_card
  have hsum_m := g.ctx.sum_m
  have hd : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu : g.ctx.Heavy ∪ g.ctx.Light = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.ctx.w_ne5 c; omega
  have h1 : 1 ≤ g.ctx.Light.card := by
    by_contra h0; push Not at h0
    have hge12 : 12 ≤ ∑ c : Fin 6, g.ctx.m c := by
      calc 12 = ∑ _c : Fin 6, 2 := by simp
        _ ≤ ∑ c : Fin 6, g.ctx.m c := sum_le_sum fun c _ => by
          have hcL : c ∉ g.ctx.Light := fun h => by have := card_pos.mpr ⟨c, h⟩; omega
          have h5 := g.ctx.w_ne5 c
          have hw6 : 6 ≤ g.ctx.w c := by simp only [Ctx6.Light, mem_filter, mem_univ, true_and] at hcL; omega
          exact (g.ctx.m_ge2_iff c).mpr hw6
    omega
  have h4 : g.ctx.Light.card ≤ 4 := by
    by_contra h5; push Not at h5
    have hsum_w := g.ctx.sum_w
    have hsplit : (∑ c ∈ g.ctx.Heavy, g.ctx.w c) + ∑ c ∈ g.ctx.Light, g.ctx.w c = 38 := by
      rw [← sum_union hd, hu]; exact hsum_w
    have hHle : ∑ c ∈ g.ctx.Heavy, g.ctx.w c ≤ g.ctx.Heavy.card * 13 := by
      calc _ ≤ ∑ _c ∈ g.ctx.Heavy, 13 := sum_le_sum fun c _ => g.ctx.hw_le13 c
        _ = _ := by rw [sum_const, smul_eq_mul]
    have hLle : ∑ c ∈ g.ctx.Light, g.ctx.w c ≤ g.ctx.Light.card * 4 := by
      calc _ ≤ ∑ _c ∈ g.ctx.Light, 4 := sum_le_sum fun c hc => (mem_filter.mp hc).2
        _ = _ := by rw [sum_const, smul_eq_mul]
    omega
  exact ⟨h1, h4⟩

private lemma swap_nat {v : Fin 13} (hvP : v ∈ g.ctx.P) {c₁ c₂ : Fin 6}
    (hv1 : v ∈ g.ctx.A c₁) (hav2 : 1 ≤ g.ctx.avail v c₂) (hv2 : v ∉ g.ctx.A c₂)
    (hcap : (g.ctx.A c₂).card + 1 ≤ g.ctx.cap c₂) :
    20 * (g.ctx.A c₁).card + 21 * g.ctx.avail v c₂ ≤
      20 * ((g.ctx.A c₂).card + 1) + 21 * g.ctx.avail v c₁ := by
  have hne : c₁ ≠ c₂ := fun h => hv2 (h ▸ hv1)
  have hsw := g.ctx.hswap v hvP c₁ c₂ hne (by simp [g.hfix]) (by simp [g.hfix]) hv1 hav2 hv2 hcap
  rw [g.hcA, g.hcAv] at hsw
  dsimp only [Ctx6.avail] at ⊢; omega

private lemma Ac_le3_of_not_mem {v : Fin 13} (hvP : v ∈ g.ctx.P) {c : Fin 6} (hvnot : v ∉ g.ctx.A c) :
    (g.ctx.A c).card ≤ g.ctx.P.card - 1 := by
  have hsub : g.ctx.A c ⊆ g.ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.ctx.hAsub c hu⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hvP])

private lemma Ac_eq_erase_of_card3 {v : Fin 13} (hvP : v ∈ g.ctx.P) {c : Fin 6}
    (hvnot : v ∉ g.ctx.A c) (h3 : 3 ≤ (g.ctx.A c).card) :
    g.ctx.P.card = 4 ∧ g.ctx.A c = g.ctx.P.erase v := by
  have hsub : g.ctx.A c ⊆ g.ctx.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.ctx.hAsub c hu⟩
  have hP4 : g.ctx.P.card ≤ 4 := g.ctx.P_card_le4
  have her : (g.ctx.P.erase v).card = g.ctx.P.card - 1 := card_erase_of_mem hvP
  have hle := card_le_card hsub
  have hPeq4 : g.ctx.P.card = 4 := by omega
  exact ⟨hPeq4, eq_of_subset_of_card_le hsub (by omega)⟩

private lemma uses_light_of_avail_le_Ac {c cL : Fin 6} {v : Fin 13}
    (hvA : v ∈ g.ctx.A c) (hAc3 : (g.ctx.A c).card ≤ 3) (hav : g.ctx.avail v c ≤ (g.ctx.A c).card)
    (hcL : g.ctx.w cL ≤ 4) (hvSL : v ∉ g.ctx.S cL) :
    v ∈ g.ctx.A cL := by
  by_contra hvnot
  have hvP := g.ctx.hAsub c hvA
  have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
  have havL : 4 ≤ g.ctx.avail v cL := by have := g.ctx.avail_ge_sub v cL hvSL; omega
  have hP4 : g.ctx.P.card ≤ 4 := g.ctx.P_card_le4
  have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnot).trans (by omega)
  have hroom : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by dsimp only [Ctx6.cap]; omega
  have hsw := g.swap_nat hvP hvA (by omega) hvnot hroom
  omega

private lemma degR_add_light_le {R : Finset (Fin 6)} (hR : ∀ c ∈ R, 6 ≤ g.ctx.w c)
    {c : Fin 6} {b : ℕ} (hb2 : b ≤ 2) (hb_lt : b < (g.ctx.A c).card)
    {v : Fin 13} (hvA : v ∈ g.ctx.A c) (hvb : g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b) :
    g.ctx.degR R v + g.ctx.Light.card ≤ g.ctx.need v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
  have hvP := g.ctx.hAsub c hvA
  have hLuse : g.ctx.Light.filter (fun cL => v ∉ g.ctx.S cL) ⊆ univ.filter (fun c' : Fin 6 => v ∈ g.ctx.A c') := by
    intro cL hcL
    have hcLw := (mem_filter.mp (mem_filter.mp hcL).1).2
    have hvSL := (mem_filter.mp hcL).2
    exact mem_filter.mpr ⟨mem_univ _, g.ctx.stuck_uses_all_light g.hcA g.hcAv g.hfix hb2 hb_lt hvA hvb hcLw hvSL⟩
  have hRuse : R.filter (fun c' => v ∈ g.ctx.A c') ⊆ univ.filter (fun c' : Fin 6 => v ∈ g.ctx.A c') :=
    fun c' hc' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc').2⟩
  have hdisj : Disjoint (R.filter fun c' => v ∈ g.ctx.A c') (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
    disjoint_left.mpr fun c' h1 h2 => by
      have := hR c' (mem_filter.mp h1).1
      have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
  have hcard : (R.filter fun c' => v ∈ g.ctx.A c').card + (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL).card ≤
      g.ctx.need v := by
    rw [← card_union_of_disjoint hdisj]
    have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun c : Fin 6 => v ∈ g.ctx.A c).card = g.ctx.need v at hdeg
    rw [← hdeg]
    exact card_le_card (union_subset hRuse hLuse)
  have hsplit := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
  dsimp only [Ctx6.degR] at ⊢; omega

/-- Bonus from light colors containing `v` for `9 ≤ w c` (`m c = 3`):
    - If `v ∈ S cL` with `w cL = 4`, then `d2 v = 9` and `d2 v + 3 ≤ avail v c + w c`.
    - If `v` lies in `k` light colors with `w cL = 3`, then `d2 v + 2 * k ≤ avail v c + w c`. -/
private lemma avail_ge_bonus_m3 {v : Fin 13} {c : Fin 6}
    (hw9 : 9 ≤ g.ctx.w c) (hvS : v ∉ g.ctx.S c) :
    g.ctx.d2 v + 3 * (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card +
      2 * (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card ≤
      g.ctx.avail v c + g.ctx.w c := by
  have hm3 : 3 ≤ g.ctx.m c := by dsimp only [Ctx6.m]; have := g.ctx.hw_eq c; have := g.ctx.ha_le2 c; omega
  have hbon := avail_ge_exact_bonus g.ctx.L g.ctx.L3 g.ctx.hL3_def g.ctx.hlin g.ctx.hno3 g.ctx.c3 g.ctx.hc3
    g.ctx.S g.ctx.hS_def g.ctx.a g.ctx.b g.ctx.ha_def g.ctx.hb_def
    (fun c₁ c₂ A h1 h2 => g.ctx.hw2_inter c₁ c₂ A h1 (by rw [g.ctx.hw_def c₁, g.ctx.hw_def c₂]; exact h2))
    (fun c' hc' => g.ctx.hlight_one c' (by rw [g.ctx.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (g.ctx.S c').card = g.ctx.w c' := fun c' => (g.ctx.hw_def c').symm
  simp_rw [hrew] at hbon
  have hbf4 : 3 ≤ min 3 (max ((if 9 ≤ g.ctx.w c then g.ctx.a c else 0) + (if 8 ≤ g.ctx.w c then g.ctx.b c else 0))
      (if g.ctx.a c = 2 then 1 else 0)) := by
    rw [if_pos hw9, if_pos (by omega)]; dsimp only [Ctx6.m] at hm3; omega
  have hbf3 : 2 ≤ min 2 ((if 8 ≤ g.ctx.w c then g.ctx.a c else 0) + (if 7 ≤ g.ctx.w c then g.ctx.b c else 0)) := by
    rw [if_pos (by omega), if_pos (by omega)]; dsimp only [Ctx6.m] at hm3; omega
  -- Map light colors `cL` containing `v` to blocks `A ∈ L3.attach` with `v ∈ A.1`
  have hc4_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card ≤
      (g.ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ g.ctx.w (g.ctx.c3 A) = 4).card := by
    have hex : ∀ cL ∈ g.ctx.Light.filter (fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4),
        ∃ A ∈ g.ctx.L3.attach.filter (fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ g.ctx.w (g.ctx.c3 A) = 4), g.ctx.c3 A = cL := by
      intro cL hcL
      have hvSL := (mem_filter.mp hcL).2.1; have hw4 := (mem_filter.mp hcL).2.2
      rw [g.ctx.hS_def cL, mem_biUnion] at hvSL
      obtain ⟨A, hAf, hvA⟩ := hvSL
      have hc3A := (mem_filter.mp hAf).2
      obtain ⟨X, hX⟩ := card_eq_one.mp (g.ctx.hlight_one cL (by omega))
      have hAX : A = X := mem_singleton.mp (hX ▸ hAf)
      have hSA : g.ctx.S cL = A.1 := by rw [g.ctx.hS_def cL, hX, singleton_biUnion, hAX]
      have hA4 : A.1.card = 4 := by rw [← hSA, ← g.ctx.hw_def cL, hw4]
      exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA, hA4, hc3A.symm ▸ hw4⟩, hc3A⟩
    choose f hf1 hf2 using fun (x : ↑(g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4)) => hex x.1 x.2
    have hfinj : Function.Injective f := fun x y h => Subtype.ext ((hf2 x).symm.trans (congrArg g.ctx.c3 h |>.trans (hf2 y)))
    calc _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := card_le_card fun A hA => by obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact hf1 x
  have hc3_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card ≤
      (g.ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.ctx.w (g.ctx.c3 A) = 3).card := by
    have hex : ∀ cL ∈ g.ctx.Light.filter (fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3),
        ∃ A ∈ g.ctx.L3.attach.filter (fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.ctx.w (g.ctx.c3 A) = 3), g.ctx.c3 A = cL := by
      intro cL hcL
      have hvSL := (mem_filter.mp hcL).2.1; have hw3 := (mem_filter.mp hcL).2.2
      rw [g.ctx.hS_def cL, mem_biUnion] at hvSL
      obtain ⟨A, hAf, hvA⟩ := hvSL
      have hc3A := (mem_filter.mp hAf).2
      obtain ⟨X, hX⟩ := card_eq_one.mp (g.ctx.hlight_one cL (by omega))
      have hAX : A = X := mem_singleton.mp (hX ▸ hAf)
      have hSA : g.ctx.S cL = A.1 := by rw [g.ctx.hS_def cL, hX, singleton_biUnion, hAX]
      have hA3 : A.1.card = 3 := by rw [← hSA, ← g.ctx.hw_def cL, hw3]
      exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA, hA3, hc3A.symm ▸ hw3⟩, hc3A⟩
    choose f hf1 hf2 using fun (x : ↑(g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3)) => hex x.1 x.2
    have hfinj : Function.Injective f := fun x y h => Subtype.ext ((hf2 x).symm.trans (congrArg g.ctx.c3 h |>.trans (hf2 y)))
    calc _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := card_le_card fun A hA => by obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact hf1 x
  have hm4 := Nat.mul_le_mul hc4_le hbf4
  have hm3' := Nat.mul_le_mul hc3_le hbf3
  dsimp only [Ctx6.avail, Ctx6.d2] at ⊢; omega

/-- Helper: partition `Light.filter (v ∈ S ·)` into `w = 4` and `w = 3`. -/
private lemma light_inS_split (v : Fin 13) :
    (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card +
      (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card =
    (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
  have hd : Disjoint (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4)
      (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3) :=
    disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hu : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4) ∪
      (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3) =
      g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL := by
    ext c; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨hL, hv, _⟩ | ⟨hL, hv, _⟩) <;> exact ⟨hL, hv⟩
    · rintro ⟨hL, hv⟩
      have h3 := g.ctx.hw_ge3 c; have h4 : g.ctx.w c ≤ 4 := hL.2
      by_cases hw4 : g.ctx.w c = 4
      · exact Or.inl ⟨hL, hv, hw4⟩
      · exact Or.inr ⟨hL, hv, by omega⟩
  rw [← card_union_of_disjoint hd, hu]

/-- For `v ∈ P`, if `w cL = 4` and `v ∈ S cL`, then `d4 v = 1, d3 v = 0, d2 v = 9`. -/
private lemma d2_eq9_of_mem_S_light4 {v : Fin 13} (hvP : v ∈ g.ctx.P) {cL : Fin 6}
    (hw4 : g.ctx.w cL = 4) (hvSL : v ∈ g.ctx.S cL) :
    g.ctx.d4 v = 1 ∧ g.ctx.d3 v = 0 ∧ g.ctx.d2 v = 9 := by
  have hS := hvSL
  rw [g.ctx.hS_def cL, mem_biUnion] at hS
  obtain ⟨B, hBf, hvB⟩ := hS
  obtain ⟨X, hX⟩ := card_eq_one.mp (g.ctx.hlight_one cL (by omega))
  have hBX : B = X := mem_singleton.mp (hX ▸ hBf)
  have hSB : g.ctx.S cL = B.1 := by rw [g.ctx.hS_def cL, hX, singleton_biUnion, hBX]
  have hB4 : B.1.card = 4 := by rw [← hSB, ← g.ctx.hw_def cL, hw4]
  have hd4_pos : 1 ≤ g.ctx.d4 v := card_pos.mpr ⟨B.1, mem_filter.mpr ⟨(mem_L3_filter g.ctx.hL3_def B).1, hB4, hvB⟩⟩
  rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, h3, h2⟩ | ⟨h4, _, _⟩
  · omega
  · omega
  · exact ⟨h4, h3, h2⟩
  · omega

/-- If `v ∈ P` has `d2 v = 8` and lies in `k` `w = 3` light colors, then for `6 ≤ w c ≤ 8`,
    `avail v c ≥ 8 - w c + k * (if 8 ≤ w c then 2 else if 7 ≤ w c then 1 else 0)`. -/
private lemma avail_ge_w3_multi {v : Fin 13} (hd4_0 : g.ctx.d4 v = 0)
    {c : Fin 6} (hw7 : 7 ≤ g.ctx.w c) (hvS : v ∉ g.ctx.S c) :
    g.ctx.d2 v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card * (if 8 ≤ g.ctx.w c then 2 else 1) ≤
      g.ctx.avail v c + g.ctx.w c := by
  have hbon := avail_ge_exact_bonus g.ctx.L g.ctx.L3 g.ctx.hL3_def g.ctx.hlin g.ctx.hno3 g.ctx.c3 g.ctx.hc3
    g.ctx.S g.ctx.hS_def g.ctx.a g.ctx.b g.ctx.ha_def g.ctx.hb_def
    (fun c₁ c₂ A h1 h2 => g.ctx.hw2_inter c₁ c₂ A h1 (by rw [g.ctx.hw_def c₁, g.ctx.hw_def c₂]; exact h2))
    (fun c' hc' => g.ctx.hlight_one c' (by rw [g.ctx.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (g.ctx.S c').card = g.ctx.w c' := fun c' => (g.ctx.hw_def c').symm
  simp_rw [hrew] at hbon
  have hwe := g.ctx.hw_eq c; have ha2 := g.ctx.ha_le2 c
  have hbf : (if 8 ≤ g.ctx.w c then 2 else 1) ≤
      min 2 ((if 8 ≤ g.ctx.w c then g.ctx.a c else 0) + (if 7 ≤ g.ctx.w c then g.ctx.b c else 0)) := by
    rw [if_pos hw7]; split_ifs with h8 <;> omega
  have hc3_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤
      (g.ctx.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.ctx.w (g.ctx.c3 A) = 3).card := by
    have hex : ∀ cL ∈ g.ctx.Light.filter (fun cL => v ∈ g.ctx.S cL),
        ∃ A ∈ g.ctx.L3.attach.filter (fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.ctx.w (g.ctx.c3 A) = 3), g.ctx.c3 A = cL := by
      intro cL hcL
      have hcLw := (mem_filter.mp (mem_filter.mp hcL).1).2
      have hvSL := (mem_filter.mp hcL).2
      have hw3 := g.ctx.w_eq3_of_mem_S_light_d4_0 hd4_0 hcLw hvSL
      rw [g.ctx.hS_def cL, mem_biUnion] at hvSL
      obtain ⟨A, hAf, hvA⟩ := hvSL
      have hc3A := (mem_filter.mp hAf).2
      obtain ⟨X, hX⟩ := card_eq_one.mp (g.ctx.hlight_one cL (by omega))
      have hAX : A = X := mem_singleton.mp (hX ▸ hAf)
      have hSA : g.ctx.S cL = A.1 := by rw [g.ctx.hS_def cL, hX, singleton_biUnion, hAX]
      have hA3 : A.1.card = 3 := by rw [← hSA, ← g.ctx.hw_def cL, hw3]
      exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA, hA3, hc3A.symm ▸ hw3⟩, hc3A⟩
    choose f hf1 hf2 using fun (x : ↑(g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL)) => hex x.1 x.2
    have hfinj : Function.Injective f := fun x y h => Subtype.ext ((hf2 x).symm.trans (congrArg g.ctx.c3 h |>.trans (hf2 y)))
    calc _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := card_le_card fun A hA => by obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact hf1 x
  have hmul := Nat.mul_le_mul hc3_le hbf
  dsimp only [Ctx6.avail, Ctx6.d2] at ⊢; omega

/-- Helper: if `v ∈ P`, `d2 v = 8` and `v` is in 2 light colors, then for `6 ≤ w c ≤ 8` with `v ∉ S c`, `2 ≤ avail v c`. -/
private lemma avail_ge2_of_d2_8_two_light {v : Fin 13} (hvP : v ∈ g.ctx.P) (hd8 : g.ctx.d2 v = 8)
    (h2L : 2 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
    {c : Fin 6} (hw8 : g.ctx.w c ≤ 8) (hvS : v ∉ g.ctx.S c) :
    2 ≤ g.ctx.avail v c := by
  by_cases hw6 : g.ctx.w c ≤ 6
  · have := g.ctx.avail_ge_sub v c hvS; omega
  · have hd4_0 : g.ctx.d4 v = 0 := by
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
    have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvS
    split_ifs at hb <;> omega

/-- Helper: `sum_{c ∈ Heavy} m c + Light.card = 11`. -/
private lemma sum_m_Heavy : (∑ c ∈ g.ctx.Heavy, g.ctx.m c) + g.ctx.Light.card = 11 := by
  have hd : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu : g.ctx.Heavy ∪ g.ctx.Light = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.ctx.w_ne5 c; omega
  have hL : ∑ c ∈ g.ctx.Light, g.ctx.m c = g.ctx.Light.card := by
    calc _ = ∑ _c ∈ g.ctx.Light, 1 := sum_congr rfl fun c hc => (g.ctx.m_eq1_iff c).mpr (mem_filter.mp hc).2
      _ = _ := by simp
  have hsm := g.ctx.sum_m
  rw [← hu, sum_union hd, hL] at hsm; exact hsm

/-- When `Light.card = 1`, every heavy color has `m c = 2` (so `w c ≤ 8` and `4 ≤ cap c`). -/
private lemma heavy_m2_of_Light1 (hL1 : g.ctx.Light.card = 1) {c : Fin 6} (hcH : 6 ≤ g.ctx.w c) :
    g.ctx.m c = 2 ∧ g.ctx.w c ≤ 8 ∧ 4 ≤ g.ctx.cap c := by
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  have hc_mem : c ∈ g.ctx.Heavy := mem_filter.mpr ⟨mem_univ c, hcH⟩
  have her : (g.ctx.Heavy.erase c).card = 4 := by rw [card_erase_of_mem hc_mem]; omega
  have hge : 8 ≤ ∑ c' ∈ g.ctx.Heavy.erase c, g.ctx.m c' := by
    calc 8 = ∑ _c' ∈ g.ctx.Heavy.erase c, 2 := by simp [her]
      _ ≤ _ := sum_le_sum fun c' hc' => (g.ctx.m_ge2_iff c').mpr (mem_filter.mp (mem_of_mem_erase hc')).2
  have hadd := add_sum_erase g.ctx.Heavy g.ctx.m hc_mem
  have hm2 : g.ctx.m c = 2 := by have := (g.ctx.m_ge2_iff c).mpr hcH; omega
  have hw8 : g.ctx.w c ≤ 8 := by dsimp only [Ctx6.m] at hm2; have := g.ctx.hw_eq c; have := g.ctx.ha_le2 c; omega
  exact ⟨hm2, hw8, by dsimp only [Ctx6.cap]; omega⟩

/-- When `Light.card = 3`, `Heavy = {0, 1, 2}`, `Light = {3, 4, 5}`, and `w 2 ≤ 8` (`m 2 = 2`, `4 ≤ cap 2`). -/
private lemma heavy_profile_of_Light3 (hL3 : g.ctx.Light.card = 3) :
    g.ctx.Heavy = {0, 1, 2} ∧ g.ctx.Light = {3, 4, 5} ∧
    g.ctx.m 2 = 2 ∧ g.ctx.w 2 ≤ 8 ∧ 4 ≤ g.ctx.cap 2 := by
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  -- By monotonicity of `w`, `w 2 ≥ 6` and `w 3 ≤ 4`
  have hw2_ge6 : 6 ≤ g.ctx.w 2 := by
    by_contra hlt
    have hw2_4 : g.ctx.w 2 ≤ 4 := by have := g.ctx.w_ne5 2; omega
    have hsub : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ g.ctx.Light := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact mem_filter.mpr ⟨mem_univ _, (g.ctx.hw_sort 2 _ (by decide)).trans hw2_4⟩
    have h4 : 4 ≤ g.ctx.Light.card := (by decide : 4 = ({2, 3, 4, 5} : Finset (Fin 6)).card).trans_le (card_le_card hsub)
    omega
  have hw3_le4 : g.ctx.w 3 ≤ 4 := by
    by_contra hgt
    have hw3_6 : 6 ≤ g.ctx.w 3 := by have := g.ctx.w_ne5 3; omega
    have hsub : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ g.ctx.Heavy := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact mem_filter.mpr ⟨mem_univ _, hw3_6.trans (g.ctx.hw_sort _ 3 (by decide))⟩
    have h4 : 4 ≤ g.ctx.Heavy.card := (by decide : 4 = ({0, 1, 2, 3} : Finset (Fin 6)).card).trans_le (card_le_card hsub)
    omega
  have hH_eq : g.ctx.Heavy = {0, 1, 2} := by
    ext c; simp only [Ctx6.Heavy, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    fin_cases c
    · change 6 ≤ g.ctx.w 0 ↔ (0 : Fin 6) = 0 ∨ (0 : Fin 6) = 1 ∨ (0 : Fin 6) = 2
      simp only [true_or, iff_true]; exact hw2_ge6.trans (g.ctx.hw_sort 0 2 (by decide))
    · change 6 ≤ g.ctx.w 1 ↔ (1 : Fin 6) = 0 ∨ (1 : Fin 6) = 1 ∨ (1 : Fin 6) = 2
      simp only [true_or, or_true, iff_true]; exact hw2_ge6.trans (g.ctx.hw_sort 1 2 (by decide))
    · change 6 ≤ g.ctx.w 2 ↔ (2 : Fin 6) = 0 ∨ (2 : Fin 6) = 1 ∨ (2 : Fin 6) = 2
      simp only [or_true, iff_true]; exact hw2_ge6
    · change 6 ≤ g.ctx.w 3 ↔ (3 : Fin 6) = 0 ∨ (3 : Fin 6) = 1 ∨ (3 : Fin 6) = 2
      simp only [Fin.reduceEq, or_self, iff_false]; omega
    · change 6 ≤ g.ctx.w 4 ↔ (4 : Fin 6) = 0 ∨ (4 : Fin 6) = 1 ∨ (4 : Fin 6) = 2
      simp only [Fin.reduceEq, or_self, iff_false]; have := g.ctx.hw_sort 3 4 (by decide); omega
    · change 6 ≤ g.ctx.w 5 ↔ (5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1 ∨ (5 : Fin 6) = 2
      simp only [Fin.reduceEq, or_self, iff_false]; have := g.ctx.hw_sort 3 5 (by decide); omega
  have hL_eq : g.ctx.Light = {3, 4, 5} := by
    ext c; simp only [Ctx6.Light, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    fin_cases c
    · change g.ctx.w 0 ≤ 4 ↔ (0 : Fin 6) = 3 ∨ (0 : Fin 6) = 4 ∨ (0 : Fin 6) = 5
      simp only [Fin.reduceEq, or_self, iff_false]; have := hw2_ge6.trans (g.ctx.hw_sort 0 2 (by decide)); omega
    · change g.ctx.w 1 ≤ 4 ↔ (1 : Fin 6) = 3 ∨ (1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5
      simp only [Fin.reduceEq, or_self, iff_false]; have := hw2_ge6.trans (g.ctx.hw_sort 1 2 (by decide)); omega
    · change g.ctx.w 2 ≤ 4 ↔ (2 : Fin 6) = 3 ∨ (2 : Fin 6) = 4 ∨ (2 : Fin 6) = 5
      simp only [Fin.reduceEq, or_self, iff_false]; omega
    · change g.ctx.w 3 ≤ 4 ↔ (3 : Fin 6) = 3 ∨ (3 : Fin 6) = 4 ∨ (3 : Fin 6) = 5
      simp only [true_or, iff_true]; exact hw3_le4
    · change g.ctx.w 4 ≤ 4 ↔ (4 : Fin 6) = 3 ∨ (4 : Fin 6) = 4 ∨ (4 : Fin 6) = 5
      simp only [true_or, or_true, iff_true]; exact (g.ctx.hw_sort 3 4 (by decide)).trans hw3_le4
    · change g.ctx.w 5 ≤ 4 ↔ (5 : Fin 6) = 3 ∨ (5 : Fin 6) = 4 ∨ (5 : Fin 6) = 5
      simp only [or_true, iff_true]; exact (g.ctx.hw_sort 3 5 (by decide)).trans hw3_le4
  have hsm3 : g.ctx.m 0 + g.ctx.m 1 + g.ctx.m 2 = 8 := by
    rw [hH_eq] at hsm; simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, sum_singleton] at hsm; omega
  have hm2 : g.ctx.m 2 = 2 := by
    have hm2_ge : 2 ≤ g.ctx.m 2 := (g.ctx.m_ge2_iff 2).mpr hw2_ge6
    by_contra hne
    have hm2_3 : 3 ≤ g.ctx.m 2 := by omega
    have hw2_9 : 9 ≤ g.ctx.w 2 := by dsimp only [Ctx6.m] at hm2_3; have := g.ctx.hw_eq 2; omega
    have hw1_9 : 9 ≤ g.ctx.w 1 := hw2_9.trans (g.ctx.hw_sort 1 2 (by decide))
    have hw0_9 : 9 ≤ g.ctx.w 0 := hw2_9.trans (g.ctx.hw_sort 0 2 (by decide))
    have hm1_3 : 3 ≤ g.ctx.m 1 := by dsimp only [Ctx6.m]; have := g.ctx.hw_eq 1; have := g.ctx.ha_le2 1; omega
    have hm0_3 : 3 ≤ g.ctx.m 0 := by dsimp only [Ctx6.m]; have := g.ctx.hw_eq 0; have := g.ctx.ha_le2 0; omega
    omega
  have hw2_le8 : g.ctx.w 2 ≤ 8 := by dsimp only [Ctx6.m] at hm2; have := g.ctx.hw_eq 2; have := g.ctx.ha_le2 2; omega
  exact ⟨hH_eq, hL_eq, hm2, hw2_le8, by dsimp only [Ctx6.cap]; omega⟩

/-- Part A of `pr2_gen_ok`: if `R = {c₀}` is stuck and `|PR R| = 2`, then `w c₀ = 11`. -/
private lemma pr2_gen_partA {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c)
    {c₀ : Fin 6} (hR : R = {c₀}) (hPR2 : (g.ctx.PR R).card = 2)
    (hL34 : 3 ≤ g.ctx.Light.card) :
    g.ctx.w c₀ = 11 := by
  have hc0R : c₀ ∈ R := hR ▸ mem_singleton_self c₀
  have hR_heavy := g.ctx.no_light_in_R hstuck
  have hw6 : 6 ≤ g.ctx.w c₀ := hR_heavy c₀ hc0R
  have hAc0_eq : g.ctx.A c₀ = g.ctx.PR R := by dsimp only [Ctx6.PR]; rw [hR, singleton_biUnion]
  have hAc0_2 : (g.ctx.A c₀).card = 2 := hAc0_eq.symm ▸ hPR2
  have hw_le11 : g.ctx.w c₀ ≤ 11 := g.ctx.w_le11_of_A_ne (card_pos.mp (by omega))
  by_contra hne11
  have hw_le10 : g.ctx.w c₀ ≤ 10 := by omega
  have hdeg1 : ∀ v ∈ g.ctx.A c₀, g.ctx.degR R v = 1 := fun v hv => by
    dsimp only [Ctx6.degR]; rw [hR, filter_singleton, if_pos hv, card_singleton]
  obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hc0R (hstuck c₀ hc0R)
  have hb1 : b = 1 := by
    by_contra hne1
    have hb0 : b = 0 := by omega
    rw [hb0] at hb_ge
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c₀).filter fun v => g.ctx.avail v c₀ + 1 ≤ g.ctx.degR R v + 0).card)
    have hvA := (mem_filter.mp hv).1; have hle := (mem_filter.mp hv).2
    have h1 : 1 ≤ g.ctx.avail v c₀ := g.ctx.hAval c₀ v hvA; have hd := hdeg1 v hvA; omega
  rw [hb1] at hb_ge
  have hBeq : ((g.ctx.A c₀).filter fun v => g.ctx.avail v c₀ + 1 ≤ g.ctx.degR R v + 1) = g.ctx.A c₀ :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hAc0_2]; exact hb_ge)
  have hav1 : ∀ v ∈ g.ctx.A c₀, g.ctx.avail v c₀ = 1 := fun v hv => by
    have hle := (mem_filter.mp (hBeq.symm ▸ hv)).2
    have h1 : 1 ≤ g.ctx.avail v c₀ := g.ctx.hAval c₀ v hv; have hd := hdeg1 v hv; omega
  have hLuse : ∀ v ∈ g.ctx.A c₀, ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun v hv cL hcL hvSL =>
    g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hv
      (by have := hav1 v hv; have := hdeg1 v hv; omega) (mem_filter.mp hcL).2 hvSL
  have hdegL : ∀ v ∈ g.ctx.A c₀, 1 + g.ctx.Light.card ≤ g.ctx.need v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card :=
    fun v hv => by
      have h := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hv
        (by have := hav1 v hv; have := hdeg1 v hv; omega)
      rw [hdeg1 v hv] at h; exact h
  obtain ⟨v₁, v₂, hv12, hv12eq⟩ := card_eq_two.mp hAc0_2
  have hv1A : v₁ ∈ g.ctx.A c₀ := hv12eq ▸ mem_insert_self v₁ {v₂}
  have hv2A : v₂ ∈ g.ctx.A c₀ := hv12eq ▸ mem_insert_of_mem (mem_singleton_self v₂)
  have hv1P := g.ctx.hAsub c₀ hv1A; have hv2P := g.ctx.hAsub c₀ hv2A
  by_cases hw8 : g.ctx.w c₀ ≤ 8
  · -- Subcase 1: `w c₀ ≤ 8`: both `v₁, v₂` have `d2 = 8`, `v_i ∉ S cL` for all light `cL`, so `|Light| = 1`
    have hd8 : ∀ v ∈ g.ctx.A c₀, g.ctx.d2 v = 8 ∧ g.ctx.d4 v = 0 ∧ g.ctx.d3 v = 2 := fun v hv => by
      have hvP := g.ctx.hAsub c₀ hv
      have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
      have hle9 : g.ctx.d2 v ≤ 9 := by have := g.ctx.avail_ge_sub v c₀ (g.ctx.not_mem_S_of_mem_A hv); have := hav1 v hv; omega
      have hne9 : g.ctx.d2 v ≠ 9 := fun h9 => by
        have := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw8 (g.ctx.not_mem_S_of_mem_A hv)
        have := hav1 v hv; omega
      have h8e : g.ctx.d2 v = 8 := by omega
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩
      · omega
      · omega
      · omega
      · exact ⟨h8e, h4, h3⟩
    have hw7 : 7 ≤ g.ctx.w c₀ := by
      have := g.ctx.avail_ge_sub v₁ c₀ (g.ctx.not_mem_S_of_mem_A hv1A)
      have := (hd8 v₁ hv1A).1; have := hav1 v₁ hv1A; omega
    have hnoL : ∀ v ∈ g.ctx.A c₀, (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := fun v hv => by
      have hbon := g.avail_ge_w3_multi (hd8 v hv).2.1 hw7 (g.ctx.not_mem_S_of_mem_A hv)
      have := (hd8 v hv).1; have := hav1 v hv
      split_ifs at hbon <;> omega
    have hL1 : g.ctx.Light.card = 1 := by
      have h1 := g.Light_bounds.1
      have hdl := hdegL v₁ hv1A; rw [hnoL v₁ hv1A] at hdl
      have hd := (hd8 v₁ hv1A).1; dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
    have hneed1 : g.ctx.need v₁ = 2 := by
      have hdl := hdegL v₁ hv1A; rw [hnoL v₁ hv1A, hL1] at hdl
      have hd := (hd8 v₁ hv1A).1; dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
    -- `v₁` uses `c₀` and the unique light color `cL`, so `v₁ ∉ A c'` for all `c' ∈ Heavy.erase c₀` (4 colors)
    obtain ⟨cL, hcL⟩ := card_eq_one.mp hL1
    have hcL_mem : cL ∈ g.ctx.Light := hcL ▸ mem_singleton_self cL
    have hv1_notSL : v₁ ∉ g.ctx.S cL := fun h => by
      have hpos : 0 < (g.ctx.Light.filter fun c => v₁ ∈ g.ctx.S c).card :=
        card_pos.mpr ⟨cL, mem_filter.mpr ⟨hcL_mem, h⟩⟩
      have := hnoL v₁ hv1A; omega
    have hv1_AL : v₁ ∈ g.ctx.A cL := hLuse v₁ hv1A cL hcL_mem hv1_notSL
    have hne_c0L : c₀ ≠ cL := fun h => by have := (mem_filter.mp hcL_mem).2; rw [← h] at this; omega
    have hA1_eq : (univ.filter fun c : Fin 6 => v₁ ∈ g.ctx.A c) = {c₀, cL} := by
      refine eq_of_subset_of_card_le ?_ ?_ |>.symm
      · intro c hc; simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, hv1A⟩
        · exact mem_filter.mpr ⟨mem_univ _, hv1_AL⟩
      · have hdeg := g.ctx.hAdeg v₁ hv1P; change (univ.filter fun c : Fin 6 => v₁ ∈ g.ctx.A c).card = g.ctx.need v₁ at hdeg
        rw [hdeg, hneed1, card_pair hne_c0L]
    have hHL := g.Light_Heavy_card
    have hc0H : c₀ ∈ g.ctx.Heavy := mem_filter.mpr ⟨mem_univ _, hw6⟩
    have her4 : (g.ctx.Heavy.erase c₀).card = 4 := by rw [card_erase_of_mem hc0H]; omega
    have hinS2 : (univ.filter fun c : Fin 6 => v₁ ∈ g.ctx.S c).card = 2 := by
      rw [g.ctx.inS_card v₁, (hd8 v₁ hv1A).2.1, (hd8 v₁ hv1A).2.2]
    have hex_c' : ((g.ctx.Heavy.erase c₀).filter fun c' => v₁ ∉ g.ctx.S c').Nonempty := by
      apply card_pos.mp
      have hsp := card_filter_add_card_filter_not (s := g.ctx.Heavy.erase c₀) (p := fun c' => v₁ ∈ g.ctx.S c')
      have hle : ((g.ctx.Heavy.erase c₀).filter fun c' => v₁ ∈ g.ctx.S c').card ≤ 2 := by
        rw [← hinS2]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
      omega
    obtain ⟨c', hc'f⟩ := hex_c'
    have hc'er := (mem_filter.mp hc'f).1; have hv1_notSc' := (mem_filter.mp hc'f).2
    have hne_c' : c' ≠ c₀ := (mem_erase.mp hc'er).1
    have hc'H : 6 ≤ g.ctx.w c' := (mem_filter.mp (mem_erase.mp hc'er).2).2
    have hv1_notAc' : v₁ ∉ g.ctx.A c' := fun h => by
      have hm : c' ∈ ({c₀, cL} : Finset (Fin 6)) := hA1_eq ▸ mem_filter.mpr ⟨mem_univ _, h⟩
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hne_c' rfl
      · have := (mem_filter.mp hcL_mem).2; omega
    have hm0 := (g.heavy_m2_of_Light1 hL1 hw6).1
    have ⟨hm', _, hcap'⟩ := g.heavy_m2_of_Light1 hL1 hc'H
    have hadd := g.ctx.avail_add_avail v₁ hne_c'.symm (g.ctx.not_mem_S_of_mem_A hv1A) hv1_notSc'
    rw [hm0, hm', (hd8 v₁ hv1A).1, hav1 v₁ hv1A] at hadd
    have hP4 : g.ctx.P.card ≤ 4 := g.ctx.P_card_le4
    have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hv1_notAc').trans (by omega)
    have hsw := g.swap_nat hv1P hv1A (by omega) hv1_notAc' (by omega)
    rw [hAc0_2, hav1 v₁ hv1A] at hsw; omega
  · -- Subcase 2: `9 ≤ w c₀ ≤ 10` (`m c₀ = 3`, `Light.card ∈ {2, 3, 4}`)
    have hw9 : 9 ≤ g.ctx.w c₀ := by omega
    have hm0 : 3 ≤ g.ctx.m c₀ := by dsimp only [Ctx6.m]; have := g.ctx.hw_eq c₀; have := g.ctx.ha_le2 c₀; omega
    have hL_ge2 : 2 ≤ g.ctx.Light.card := by
      by_contra hlt
      have hL1 : g.ctx.Light.card = 1 := by have := g.Light_bounds.1; omega
      have := (g.heavy_m2_of_Light1 hL1 hw6).1; omega
    -- Bound `(Light.filter (v ∈ S ·)).card` via `avail_ge_bonus_m3`
    have hLinS : ∀ v ∈ g.ctx.A c₀,
        (g.ctx.d2 v = 8 ∧ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 1) ∨
        ((g.ctx.d2 v = 9 ∨ g.ctx.d2 v = 10) ∧ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0) := fun v hv => by
      have hvP := g.ctx.hAsub c₀ hv
      have hbon := g.avail_ge_bonus_m3 hw9 (g.ctx.not_mem_S_of_mem_A hv)
      have hsp := g.light_inS_split v
      have hav := hav1 v hv
      have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
      have hle11 : g.ctx.d2 v ≤ 11 := by have := g.ctx.avail_ge_sub v c₀ (g.ctx.not_mem_S_of_mem_A hv); omega
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, h3, h9⟩ | ⟨_, _, h8e⟩
      · omega
      · exact Or.inr ⟨Or.inr h10, by omega⟩
      · have hc3_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card = 0 := by
          by_contra hpos
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card)
          have h4 := g.ctx.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2.1
          have := (mem_filter.mp hcL).2.2; omega
        exact Or.inr ⟨Or.inl h9, by omega⟩
      · exact Or.inl ⟨h8e, by omega⟩
    have hL_le3 : g.ctx.Light.card ≤ 3 := by
      have hdl := hdegL v₁ hv1A
      rcases hLinS v₁ hv1A with ⟨h8, hle1⟩ | ⟨h910, h0⟩
      · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
    by_cases hL3 : g.ctx.Light.card = 3
    · -- `Light.card = 3` → contradicts `hnot_dc2`
      have h10_all : ∀ v ∈ g.ctx.A c₀, g.ctx.d2 v = 10 ∧ g.ctx.need v = 4 ∧ v ≠ g.ctx.s ∧
          (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := fun v hv => by
        have hdl := hdegL v hv
        rcases hLinS v hv with ⟨h8, hle1⟩ | ⟨h910, h0⟩
        · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · dsimp only [Ctx6.need] at hdl ⊢
          rcases h910 with h9 | h10
          · split_ifs at hdl <;> omega
          · split_ifs at hdl ⊢ with hvs
            · omega
            · exact ⟨h10, by omega, hvs, h0⟩
      have hd1_10 := (h10_all v₁ hv1A).1; have hd2_10 := (h10_all v₂ hv2A).1
      have hv1s := (h10_all v₁ hv1A).2.2.1; have hv2s := (h10_all v₂ hv2A).2.2.1
      have hP_ne4 : g.ctx.P.card ≠ 4 := fun hP4 => by
        have ht10 := (g.ctx.P4_profile hP4).2.2.2
        have hsub : ({v₁, v₂} : Block13) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_filter.mpr ⟨hv1P, hd1_10⟩
          · exact mem_filter.mpr ⟨hv2P, hd2_10⟩
        have := (card_pair hv12).symm.trans_le (card_le_card hsub); omega
      have hsub3 : ({v₁, v₂, g.ctx.s} : Block13) ⊆ g.ctx.P := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hv1P
        · exact hv2P
        · exact g.ctx.hsP
      have h3card : ({v₁, v₂, g.ctx.s} : Block13).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv12, hv1s]), card_pair hv2s]
      have hP4 := g.ctx.P_card_le4
      have hP_eq3 : g.ctx.P.card = 3 := by have := h3card.symm.trans_le (card_le_card hsub3); omega
      have hP_eq : g.ctx.P = {v₁, v₂, g.ctx.s} := eq_of_subset_of_card_le hsub3 (by omega) |>.symm
      have hP_ge10 : ∀ v ∈ g.ctx.P, 10 ≤ g.ctx.d2 v := fun v hv => by
        rw [hP_eq] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        · omega
        · have := g.hsmax v₁ hv1P; omega
      obtain ⟨hH_eq, hL_eq, hm2, hw2_le8, hcap2⟩ := g.heavy_profile_of_Light3 hL3
      -- Both `v₁, v₂` use ONLY `{c₀} ∪ Light` (4 colors = `need`), so `v₁, v₂ ∉ A c'` for `c' ∈ Heavy.erase c₀`
      have hnotA_other : ∀ v ∈ g.ctx.A c₀, ∀ c' ∈ g.ctx.Heavy.erase c₀, v ∉ g.ctx.A c' := fun v hv c' hc' hvAc' => by
        have hno0 := (h10_all v hv).2.2.2
        have hdisj1 : Disjoint ({c₀, c'} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun c h1 h2 => by
          have hcLw := (mem_filter.mp h2).2
          simp only [mem_insert, mem_singleton] at h1
          rcases h1 with rfl | rfl
          · omega
          · have := (mem_filter.mp (mem_erase.mp hc').2).2; omega
        have hsubA : ({c₀, c'} : Finset (Fin 6)) ∪ g.ctx.Light ⊆ univ.filter fun c => v ∈ g.ctx.A c := by
          refine union_subset ?_ ?_
          · intro c hc; simp only [mem_insert, mem_singleton] at hc
            rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          · intro cL hcL
            have hvnotS : v ∉ g.ctx.S cL := fun h => by
              have := (card_pos (s := g.ctx.Light.filter fun c => v ∈ g.ctx.S c)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega
            exact mem_filter.mpr ⟨mem_univ _, hLuse v hv cL hcL hvnotS⟩
        have h5 : 5 ≤ (univ.filter fun c => v ∈ g.ctx.A c).card := by
          calc 5 = ({c₀, c'} : Finset (Fin 6)).card + g.ctx.Light.card := by
                rw [card_pair (mem_erase.mp hc').1.symm, hL3]
            _ = (({c₀, c'} : Finset (Fin 6)) ∪ g.ctx.Light).card := (card_union_of_disjoint hdisj1).symm
            _ ≤ _ := card_le_card hsubA
        have hdeg := g.ctx.hAdeg v (g.ctx.hAsub c₀ hv)
        change (univ.filter fun c : Fin 6 => v ∈ g.ctx.A c).card = g.ctx.need v at hdeg
        rw [hdeg, (h10_all v hv).2.1] at h5; omega
      -- For `c' ∈ Heavy.erase c₀`, `A c' ⊆ {s}`, so `(A c').card ≤ 1`
      have hAc'_le1 : ∀ c' ∈ g.ctx.Heavy.erase c₀, (g.ctx.A c').card ≤ 1 := fun c' hc' => by
        have hsub : g.ctx.A c' ⊆ {g.ctx.s} := fun v hv => by
          have hvP : v ∈ g.ctx.P := g.ctx.hAsub c' hv; rw [hP_eq] at hvP; simp only [mem_insert, mem_singleton] at hvP ⊢
          rcases hvP with hv1 | hv2 | hvs
          · exact False.elim (hnotA_other v₁ hv1A c' hc' (hv1 ▸ hv))
          · exact False.elim (hnotA_other v₂ hv2A c' hc' (hv2 ▸ hv))
          · exact hvs
        exact (card_le_card hsub).trans (by simp)
      -- Any `c' ∈ Heavy.erase c₀` with `w c' ≤ 8` must contain `v₁` in `S c'`
      have hv1_inS_of_w8 : ∀ c' ∈ g.ctx.Heavy.erase c₀, g.ctx.w c' ≤ 8 → v₁ ∈ g.ctx.S c' := fun c' hc' hw' => by
        by_contra hnotS
        have hav' : 2 ≤ g.ctx.avail v₁ c' := by have := g.ctx.avail_ge_sub v₁ c' hnotS; omega
        have hcap' : (g.ctx.A c').card + 1 ≤ g.ctx.cap c' := by
          have := hAc'_le1 c' hc'; dsimp only [Ctx6.cap]; omega
        have hsw := g.swap_nat hv1P hv1A (by omega) (hnotA_other v₁ hv1A c' hc') hcap'
        have := hAc'_le1 c' hc'; rw [hAc0_2, hav1 v₁ hv1A] at hsw; omega
      -- `c₀ ≠ 2` (since `w 2 ≤ 8 < 9 ≤ w c₀`), so `2 ∈ Heavy.erase c₀`, hence `v₁ ∈ S 2`
      have hc0_ne2 : c₀ ≠ 2 := fun h => by rw [h] at hw9; omega
      have h2_er : (2 : Fin 6) ∈ g.ctx.Heavy.erase c₀ := mem_erase.mpr ⟨hc0_ne2.symm, hH_eq ▸ by decide⟩
      have hv1_S2 : v₁ ∈ g.ctx.S 2 := hv1_inS_of_w8 2 h2_er hw2_le8
      -- Since `d2 v₁ = 10` (`d4 = 0, d3 = 1`), `v₁` lies in a 3-block of color 2 (`b 2 ≥ 1`, so `w 2 ≤ 7`)
      -- AND `v₁ ∉ S c` for all `c ≠ 2`!
      have hd1_43 : g.ctx.d4 v₁ = 0 ∧ g.ctx.d3 v₁ = 1 := by
        rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
      have hw2_le7 : g.ctx.w 2 ≤ 7 := by
        by_contra hgt
        have hw2_8 : g.ctx.w 2 = 8 := by omega
        have hb2_0 : g.ctx.b 2 = 0 := by have := g.ctx.hw_eq 2; have := g.ctx.ha_le2 2; omega
        have hS2 := hv1_S2; rw [g.ctx.hS_def 2, mem_biUnion] at hS2
        obtain ⟨A, hAf, hv1A'⟩ := hS2
        have hAL := (mem_L3_filter g.ctx.hL3_def A).1; have hA3 := (mem_L3_filter g.ctx.hL3_def A).2
        have hA4 := g.ctx.hb4 A.1 hAL
        by_cases hcard4 : A.1.card = 4
        · have : 1 ≤ g.ctx.d4 v₁ := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, hcard4, hv1A'⟩⟩; omega
        · have : 1 ≤ g.ctx.b 2 := by
            rw [g.ctx.hb_def 2]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, by omega⟩⟩
          omega
      have hc0_in01 : c₀ = 0 ∨ c₀ = 1 := by
        have hm : c₀ ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ mem_filter.mpr ⟨mem_univ _, hw6⟩
        simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hc0_ne2]
      have hw1_ge9 : 9 ≤ g.ctx.w 1 := by
        let c1 : Fin 6 := if c₀ = 0 then 1 else 0
        have hc1_er : c1 ∈ g.ctx.Heavy.erase c₀ := by
          rcases hc0_in01 with rfl | rfl <;> simp [c1, hH_eq]
        have hv1_notS1 : v₁ ∉ g.ctx.S c1 := fun hS1 => by
          have hc1_ne2 : c1 ≠ 2 := by rcases hc0_in01 with rfl | rfl <;> decide
          have h2 : 2 ≤ (univ.filter fun c : Fin 6 => v₁ ∈ g.ctx.S c).card := by
            calc 2 = ({(2 : Fin 6), c1} : Finset (Fin 6)).card := (card_pair hc1_ne2.symm).symm
              _ ≤ _ := card_le_card fun c hc => by
                simp only [mem_insert, mem_singleton] at hc
                rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          have := g.ctx.inS_card v₁; omega
        have hwc1_9 : 9 ≤ g.ctx.w c1 := by
          by_contra hlt; exact hv1_notS1 (hv1_inS_of_w8 c1 hc1_er (by omega))
        rcases hc0_in01 with rfl | rfl
        · simpa [c1] using hwc1_9
        · exact hw9
      have h3L : (3 : Fin 6) ∈ g.ctx.Light := hL_eq.symm ▸ (by decide : (3 : Fin 6) ∈ ({3, 4, 5} : Finset (Fin 6)))
      have h2H : (2 : Fin 6) ∈ g.ctx.Heavy := hH_eq.symm ▸ (by decide : (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)))
      have hw3_le4 : g.ctx.w 3 ≤ 4 := (mem_filter.mp h3L).2
      have hw2_ge6 : 6 ≤ g.ctx.w 2 := (mem_filter.mp h2H).2
      have hw0_ge10 : 10 ≤ g.ctx.w 0 := by
        have hsw := g.ctx.sum_w
        rw [Fin.sum_univ_six] at hsw
        have h4 : g.ctx.w 4 ≤ 4 := (g.ctx.hw_sort 3 4 (by decide)).trans hw3_le4
        have h5 : g.ctx.w 5 ≤ 4 := (g.ctx.hw_sort 3 5 (by decide)).trans hw3_le4
        have h01 := g.ctx.hw_sort 0 1 (by decide)
        omega
      exact g.hnot_dc2 ⟨hP_eq3, hP_ge10, hw0_ge10, hw1_ge9, hw2_ge6, hw2_le7, hw3_le4⟩
    · omega

/-- Part B of `|PR R| = 2` for `3 ≤ |Light|`: `2 ≤ R.card` is impossible! -/
private lemma pr2_gen_partB_L34 {R : Finset (Fin 6)} (hR2 : 2 ≤ R.card)
    (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.ctx.PR R = {v₁, v₂}) (hL34 : 3 ≤ g.ctx.Light.card) : False := by
  have hR_heavy := g.ctx.no_light_in_R hstuck
  have hR_subH : R ⊆ g.ctx.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  have hAc_sub : ∀ c ∈ R, g.ctx.A c ⊆ {v₁, v₂} := fun c hc v hv => hPR ▸ mem_biUnion.mpr ⟨c, hc, hv⟩
  have hAc_le2 : ∀ c ∈ R, (g.ctx.A c).card ≤ 2 := fun c hc =>
    (card_le_card (hAc_sub c hc)).trans (by rw [card_pair hv12])
  have ⟨hL_ge1, hL_le4⟩ := g.Light_bounds
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  -- Rule out `Light.card = 4`: `Heavy` has 2 colors, `∑ m = 7`, so `∃ cH ∈ Heavy, m cH ≥ 4`, `w cH ≥ 12`, `cH ∉ R`
  have hne4 : g.ctx.Light.card ≠ 4 := fun hL4 => by
    have hex4 : ∃ cH ∈ g.ctx.Heavy, 4 ≤ g.ctx.m cH := by
      by_contra hall; push Not at hall
      have hle : ∑ c ∈ g.ctx.Heavy, g.ctx.m c ≤ 6 := by
        calc _ ≤ ∑ _c ∈ g.ctx.Heavy, 3 := sum_le_sum fun c hc => by have := hall c hc; omega
          _ = g.ctx.Heavy.card * 3 := by simp
          _ = 6 := by omega
      omega
    obtain ⟨cH, hcH, hm4⟩ := hex4
    have hw12 : 12 ≤ g.ctx.w cH := by dsimp only [Ctx6.m] at hm4; have := g.ctx.hw_eq cH; omega
    have hnotR : cH ∉ R := fun hR => by
      have := g.ctx.w_le11_of_A_ne (g.ctx.A_nonempty_of_stuck hR (hstuck cH hR)); omega
    have hsub : R ⊆ g.ctx.Heavy.erase cH := fun c hc => mem_erase.mpr ⟨fun h => hnotR (h ▸ hc), hR_subH hc⟩
    have := (card_le_card hsub).trans (by rw [card_erase_of_mem hcH]; omega : (g.ctx.Heavy.erase cH).card ≤ 1)
    omega
  -- Rule out `Light.card = 3`
  have hne3 : g.ctx.Light.card ≠ 3 := fun hL3 => by
    obtain ⟨hH_eq, hL_eq, hm2, hw2_le8, hcap2⟩ := g.heavy_profile_of_Light3 hL3
    have h2_notR : (2 : Fin 6) ∉ R := fun h2R => by
      obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness h2R (hstuck 2 h2R)
      have hb1 : b ≤ 1 := by have := hAc_le2 2 h2R; omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A 2).filter fun v => g.ctx.avail v 2 + 1 ≤ g.ctx.degR R v + b).card)
      have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
      have hvP := g.ctx.hAsub 2 hvA
      have hdl := g.degR_add_light_le hR_heavy (by omega) hb_lt hvA hvb
      rw [hL3] at hdl
      have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
        rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
      have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
      have hav_sub := g.ctx.avail_ge_sub v 2 hvnotS
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
        · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · have hav4 : 4 ≤ g.ctx.avail v 2 := by
            by_cases hw6e : g.ctx.w 2 ≤ 6
            · omega
            · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw2_le8 hvnotS
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have h2L : 2 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
          have := g.ctx.degR_pos_of_mem_A h2R hvA; dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 h2L hw2_le8 hvnotS
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
    have hReq : R = {0, 1} := by
      have hsub : R ⊆ {0, 1} := fun c hc => by
        have hm : c ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hc
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hc h2_notR
      exact eq_of_subset_of_card_le hsub (by rw [card_pair (by decide : (0 : Fin 6) ≠ 1)]; omega)
    -- Helper: any `c ∈ R` and `v ∈ A c` with `degR R v = 2` and `v ∈ B_c` has `v ∉ A 2` and `4 ≤ avail v 2`
    have hdeg2_to2 : ∀ c ∈ R, ∀ b ≤ 1, b < (g.ctx.A c).card → ∀ v ∈ g.ctx.A c,
        g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b → g.ctx.degR R v = 2 →
        v ∉ g.ctx.A 2 ∧ 4 ≤ g.ctx.avail v 2 := fun c _ b hb1 hb_lt v hvA hvb hdeg2 => by
      have hvP := g.ctx.hAsub c hvA
      have hdl := g.degR_add_light_le hR_heavy (by omega) hb_lt hvA hvb
      rw [hL3, hdeg2] at hdl
      have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
        rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
      have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
        g.ctx.stuck_uses_all_light g.hcA g.hcAv g.hfix (by omega) hb_lt hvA hvb (mem_filter.mp hcL).2 hvSL
      -- Check exact `need v`: `degR R v + (3 - |Light ∩ inS v|) = need v` so `v ∉ A 2`!
      have htight_eq : 2 + (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL).card = g.ctx.need v ∧
          (g.ctx.d2 v = 12 ∨ (g.ctx.d2 v = 10 ∧ g.ctx.d4 v = 0 ∧ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1)) := by
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · have hvs := g.ctx.hs00 v hvP h12
          have hneed5 : g.ctx.need v = 5 := by dsimp only [Ctx6.need]; rw [if_pos hvs, h12]
          exact ⟨by omega, Or.inl h12⟩
        · dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ with hvs
          · omega
          · exact ⟨by omega, Or.inr ⟨h10, h4, by omega⟩⟩
        · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      have hvnotA2 : v ∉ g.ctx.A 2 := fun hvA2 => by
        have hdisj : Disjoint (R.filter fun c' => v ∈ g.ctx.A c') (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
          disjoint_left.mpr fun c' h1 h2 => by
            have := hR_heavy c' (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
        have h2notU : (2 : Fin 6) ∉ (R.filter fun c' => v ∈ g.ctx.A c') ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) := fun h => by
          rcases mem_union.mp h with h1 | h2
          · exact h2_notR (mem_filter.mp h1).1
          · rw [hL_eq] at h2; simp only [mem_filter, mem_insert, mem_singleton, Fin.reduceEq, or_self, false_and] at h2
        have hsub : insert (2 : Fin 6) ((R.filter fun c' => v ∈ g.ctx.A c') ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL)) ⊆
            univ.filter fun c' => v ∈ g.ctx.A c' := insert_subset (mem_filter.mpr ⟨mem_univ _, hvA2⟩)
          (union_subset (fun c' hc' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc').2⟩)
            (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
        have hle := card_le_card hsub
        rw [card_insert_of_notMem h2notU, card_union_of_disjoint hdisj] at hle
        have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun c' : Fin 6 => v ∈ g.ctx.A c').card = g.ctx.need v at hdeg
        rw [hdeg] at hle; change g.ctx.degR R v + _ + 1 ≤ _ at hle; omega
      have hvnotS2 : v ∉ g.ctx.S 2 := fun hvS2 => by
        rcases htight_eq.2 with h12 | ⟨h10, h4, h1L⟩
        · have h43 : g.ctx.d4 v + g.ctx.d3 v = 0 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have h1 : 1 ≤ (univ.filter fun c' : Fin 6 => v ∈ g.ctx.S c').card :=
            card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, hvS2⟩⟩
          have := g.ctx.inS_card v; omega
        · have h43 : g.ctx.d4 v + g.ctx.d3 v = 1 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
          have hne2 : cL ≠ 2 := fun h => by
            have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this
            have := (mem_filter.mp (hH_eq.symm ▸ (by decide : (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6))))).2; omega
          have h2 : 2 ≤ (univ.filter fun c' : Fin 6 => v ∈ g.ctx.S c').card := by
            calc 2 = ({cL, (2 : Fin 6)} : Finset (Fin 6)).card := (card_pair hne2).symm
              _ ≤ _ := card_le_card fun c' hc' => by
                simp only [mem_insert, mem_singleton] at hc'
                rcases hc' with rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
                · exact mem_filter.mpr ⟨mem_univ _, hvS2⟩
          have := g.ctx.inS_card v; omega
      have hav4 : 4 ≤ g.ctx.avail v 2 := by
        rcases htight_eq.2 with h12 | ⟨h10, h4, h1L⟩
        · have := g.ctx.avail_ge_sub v 2 hvnotS2; omega
        · by_cases hw6e : g.ctx.w 2 ≤ 6
          · have := g.ctx.avail_ge_sub v 2 hvnotS2; omega
          · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS2; rw [h1L] at hb; split_ifs at hb <;> omega
      exact ⟨hvnotA2, hav4⟩
    -- Neither `0` nor `1` can have `(A c).card = 1`
    have hAc2 : ∀ c ∈ R, (g.ctx.A c).card = 2 := fun c hcR => by
      have hpos : 1 ≤ (g.ctx.A c).card := card_pos.mpr (g.ctx.A_nonempty_of_stuck hcR (hstuck c hcR))
      have hle2 := hAc_le2 c hcR
      by_contra hne2
      have h1 : (g.ctx.A c).card = 1 := by omega
      obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
      have hb0 : b = 0 := by omega
      rw [hb0] at hb_ge
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
      have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
      have hav1 : 1 ≤ g.ctx.avail v c := g.ctx.hAval c v hvA
      have hdeg_le2 : g.ctx.degR R v ≤ 2 := by
        dsimp only [Ctx6.degR]; exact (card_le_card (filter_subset _ _)).trans (by rw [hReq, card_pair (by decide)])
      have hdeg2 : g.ctx.degR R v = 2 := by omega
      have ⟨hvnotA2, hav4⟩ := hdeg2_to2 c hcR 0 (by omega) (by omega) v hvA hvb hdeg2
      have hvP := g.ctx.hAsub c hvA
      have hP4 := g.ctx.P_card_le4
      have hAc2_le3 : (g.ctx.A 2).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA2).trans (by omega)
      have hsw := g.swap_nat hvP hvA (by omega) hvnotA2 (by omega)
      rw [h1] at hsw; omega
    have h0R : (0 : Fin 6) ∈ R := hReq ▸ mem_insert_self 0 {1}
    have h1R : (1 : Fin 6) ∈ R := hReq ▸ mem_insert_of_mem (mem_singleton_self 1)
    have hA0_eq : g.ctx.A 0 = {v₁, v₂} := eq_of_subset_of_card_le (hAc_sub 0 h0R) (by rw [card_pair hv12, hAc2 0 h0R])
    have hA1_eq : g.ctx.A 1 = {v₁, v₂} := eq_of_subset_of_card_le (hAc_sub 1 h1R) (by rw [card_pair hv12, hAc2 1 h1R])
    obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness h0R (hstuck 0 h0R)
    have hb1 : b ≤ 1 := by have := hAc2 0 h0R; omega
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A 0).filter fun v => g.ctx.avail v 0 + 1 ≤ g.ctx.degR R v + b).card)
    have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
    have hdeg2 : g.ctx.degR R v = 2 := by
      have hvA1 : v ∈ g.ctx.A 1 := hA1_eq.symm ▸ (hA0_eq ▸ hvA)
      have hfeq : R.filter (fun c => v ∈ g.ctx.A c) = {0, 1} := by
        rw [hReq]; ext c; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hvA⟩
          · exact ⟨Or.inr rfl, hvA1⟩
      dsimp only [Ctx6.degR]; rw [hfeq, card_pair (by decide)]
    have ⟨hvnotA2, hav4⟩ := hdeg2_to2 0 h0R b hb1 hb_lt v hvA hvb hdeg2
    have hvP := g.ctx.hAsub 0 hvA
    have hP4 := g.ctx.P_card_le4
    have hAc2_le3 : (g.ctx.A 2).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA2).trans (by omega)
    have hsw := g.swap_nat hvP hvA (by omega) hvnotA2 (by omega)
    rw [hAc2 0 h0R] at hsw; omega
  omega

/-- Unified `pr2_gen_ok`: `|PR R| = 2` satisfies `base_match_two_vertices` in General mode! -/
private lemma pr2_gen_ok {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.ctx.PR R = {v₁, v₂}) (hL34 : 3 ≤ g.ctx.Light.card) :
    ∃ c₀, R = {c₀} ∧ (g.ctx.S c₀).card = 11 ∧
      ∀ v ∈ g.ctx.A c₀, 1 ≤ ((g.ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (g.ctx.S c₀)).card := by
  by_cases hR1 : R.card = 1
  · obtain ⟨c₀, rfl⟩ := card_eq_one.mp hR1
    have hw11 := g.pr2_gen_partA hstuck rfl (by rw [hPR, card_pair hv12]) hL34
    exact ⟨c₀, rfl, by rw [← g.ctx.hw_def c₀, hw11], fun v hv => g.ctx.hAval c₀ v hv⟩
  · have hR2 : 2 ≤ R.card := by have := card_pos.mpr hRne; omega
    exact False.elim (g.pr2_gen_partB_L34 hR2 hstuck hv12 hPR hL34)

/-- Helper: when `|Light| = 4`, `3 ≤ |PR R|` is impossible. -/
private lemma pr3_contra_L4 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c)
    (hPR3 : 3 ≤ (g.ctx.PR R).card) (hL4 : g.ctx.Light.card = 4) : False := by
  have hR_heavy := g.ctx.no_light_in_R hstuck
  have hR_subH : R ⊆ g.ctx.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  -- `Heavy` has 2 colors with `∑ m = 7`, so `m 0 ≥ 4` (`w 0 ≥ 12`), hence `0 ∉ R` and `R = {c₁}`!
  have hex4 : ∃ cH ∈ g.ctx.Heavy, 4 ≤ g.ctx.m cH := by
    by_contra hall; push Not at hall
    have hle : ∑ c ∈ g.ctx.Heavy, g.ctx.m c ≤ 6 := by
      calc _ ≤ ∑ _c ∈ g.ctx.Heavy, 3 := sum_le_sum fun c hc => by have := hall c hc; omega
        _ = g.ctx.Heavy.card * 3 := by simp
        _ = 6 := by omega
    omega
  obtain ⟨cH, hcH, hm4⟩ := hex4
  have hw12 : 12 ≤ g.ctx.w cH := by dsimp only [Ctx6.m] at hm4; have := g.ctx.hw_eq cH; omega
  have hnotR : cH ∉ R := fun hR => by
    have := g.ctx.w_le11_of_A_ne (g.ctx.A_nonempty_of_stuck hR (hstuck cH hR)); omega
  have hR_sub1 : R ⊆ g.ctx.Heavy.erase cH := fun c hc => mem_erase.mpr ⟨fun h => hnotR (h ▸ hc), hR_subH hc⟩
  have hR_le1 : R.card ≤ 1 := (card_le_card hR_sub1).trans (by rw [card_erase_of_mem hcH]; omega)
  have hR_pos : 0 < R.card := by
    by_contra h0; push Not at h0
    rw [card_eq_zero.mp (by omega : R.card = 0)] at hPR3
    simp only [Ctx6.PR, biUnion_empty, card_empty] at hPR3; omega
  obtain ⟨c, hReq⟩ := card_eq_one.mp (by omega : R.card = 1)
  have hcR : c ∈ R := hReq ▸ mem_singleton_self c
  have hAc_eq : g.ctx.A c = g.ctx.PR R := by dsimp only [Ctx6.PR]; rw [hReq, singleton_biUnion]
  have hAc_ge3 : 3 ≤ (g.ctx.A c).card := hAc_eq.symm ▸ hPR3
  have hwc_le9 : g.ctx.w c ≤ 9 := by
    have hcap := g.ctx.hAcap c; omega
  have hwc_ge9 : 9 ≤ g.ctx.w c := by
    have hdisj : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : g.ctx.Heavy ∪ g.ctx.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.ctx.w_ne5 x; omega
    have hsw := g.ctx.sum_w; rw [← hu, sum_union hdisj] at hsw
    have hL_le16 : ∑ x ∈ g.ctx.Light, g.ctx.w x ≤ 16 := by
      calc _ ≤ ∑ _x ∈ g.ctx.Light, 4 := sum_le_sum fun x hx => (mem_filter.mp hx).2
        _ = 16 := by simp [hL4]
    have hHeq : g.ctx.Heavy = {cH, c} := by
      have hsub : ({cH, c} : Finset (Fin 6)) ⊆ g.ctx.Heavy := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hcH
        · exact hR_subH hcR
      have hne : cH ≠ c := fun h => hnotR (h ▸ hcR)
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne]; omega)).symm
    have hne : cH ≠ c := fun h => hnotR (h ▸ hcR)
    rw [hHeq, sum_pair hne] at hsw; have := g.ctx.hw_le13 cH; omega
  have hwc9 : g.ctx.w c = 9 := by omega
  have hdeg1 : ∀ v ∈ g.ctx.A c, g.ctx.degR R v = 1 := fun v hv => by
    dsimp only [Ctx6.degR]; rw [hReq, filter_singleton, if_pos hv, card_singleton]
  obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
  have hP4 := g.ctx.P_card_le4
  have hAc_le4 : (g.ctx.A c).card ≤ 4 := (card_le_card (g.ctx.hAsub c)).trans hP4
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b).card)
  have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
  have hvP := g.ctx.hAsub c hvA
  have hav_le3 : g.ctx.avail v c ≤ 3 := by have := hdeg1 v hvA; omega
  -- Every light color `cL` outside `inS v` is used by `v` (since `avail v cL ≥ d2 v - 4 ≥ 4 > 3 ≥ avail v c`!)
  have hvL : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL => by
    by_contra hvnot
    have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
    have havL : 4 ≤ g.ctx.avail v cL := by have := g.ctx.avail_ge_sub v cL hvSL; have := (mem_filter.mp hcL).2; omega
    have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnot).trans (by omega)
    have hcapL : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by have := (mem_filter.mp hcL).2; dsimp only [Ctx6.cap]; omega
    have hsw := g.swap_nat hvP hvA (by omega) hvnot hcapL; omega
  have hdisj : Disjoint ({c} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
    disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; omega
  have hsubA : ({c} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
      univ.filter fun x => v ∈ g.ctx.A x := union_subset
    (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hvA⟩)
    (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hvL cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
  have hleA := card_le_card hsubA
  have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
  rw [card_union_of_disjoint hdisj, card_singleton, hdeg] at hleA
  have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
  have hbon := g.avail_ge_bonus_m3 (by omega : 9 ≤ g.ctx.w c) (g.ctx.not_mem_S_of_mem_A hvA)
  have hspL := g.light_inS_split v
  have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
    rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
  -- Also all 4 light colors have `w = 4` (since `13 + 9 + 16 = 38`), so `w = 3` light count is 0!
  have hLw4 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 4 := fun cL hcL => by
    by_contra hne4
    have hw3 : g.ctx.w cL ≤ 3 := by have := (mem_filter.mp hcL).2; omega
    have hdisjHL : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have huHL : g.ctx.Heavy ∪ g.ctx.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.ctx.w_ne5 x; omega
    have hsw := g.ctx.sum_w; rw [← huHL, sum_union hdisjHL] at hsw
    have hH_le22 : ∑ x ∈ g.ctx.Heavy, g.ctx.w x ≤ 22 := by
      have hne : cH ≠ c := fun h => hnotR (h ▸ hcR)
      have hHeq : g.ctx.Heavy = {cH, c} := (eq_of_subset_of_card_le (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> [exact hcH; exact hR_subH hcR])
        (by rw [card_pair hne]; omega)).symm
      rw [hHeq, sum_pair hne]; have := g.ctx.hw_le13 cH; omega
    have haddL := add_sum_erase g.ctx.Light g.ctx.w hcL
    have hLer : ∑ x ∈ g.ctx.Light.erase cL, g.ctx.w x ≤ 12 := by
      calc _ ≤ ∑ _x ∈ g.ctx.Light.erase cL, 4 := sum_le_sum fun x hx => (mem_filter.mp (mem_of_mem_erase hx)).2
        _ = (g.ctx.Light.erase cL).card * 4 := by simp
        _ = 12 := by rw [card_erase_of_mem hcL, hL4]
    omega
  have hc3_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card = 0 := by
    by_contra hpos
    obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card)
    have := hLw4 cL (mem_filter.mp hcL).1; have := (mem_filter.mp hcL).2.2; omega
  rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
  · have hP4' : g.ctx.P.card = 4 := by
      have hav3 : 3 ≤ g.ctx.avail v c := by have := g.ctx.avail_ge_sub v c (g.ctx.not_mem_S_of_mem_A hvA); omega
      have := hdeg1 v hvA
      have hAc4 : (g.ctx.A c).card = 4 := by omega
      have hle : (g.ctx.A c).card ≤ g.ctx.P.card := card_le_card (g.ctx.hAsub c)
      omega
    exact absurd h12 ((g.ctx.P4_profile hP4').2.2.1 v hvP)
  · have hc4_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card = 0 := by
      by_contra hpos
      obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)
      have := (g.d2_eq9_of_mem_S_light4 hvP (mem_filter.mp hcL).2.2 (mem_filter.mp hcL).2.1).2.2; omega
    dsimp only [Ctx6.need] at hleA; split_ifs at hleA <;> omega
  · dsimp only [Ctx6.need] at hleA; split_ifs at hleA <;> omega
  · have hc4_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card = 0 := by
      by_contra hpos
      obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)
      have := (g.d2_eq9_of_mem_S_light4 hvP (mem_filter.mp hcL).2.2 (mem_filter.mp hcL).2.1).2.2; omega
    dsimp only [Ctx6.need] at hleA; split_ifs at hleA <;> omega

/-- Helper: when `|Light| = 3`, `3 ≤ |PR R|` is impossible. -/
private lemma pr3_contra_L3 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c)
    (hPR3 : 3 ≤ (g.ctx.PR R).card) (hL3 : g.ctx.Light.card = 3) : False := by
  have hR_heavy := g.ctx.no_light_in_R hstuck
  have hR_subH : R ⊆ g.ctx.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  obtain ⟨hH_eq, hL_eq, hm2, hw2_le8, hcap2⟩ := g.heavy_profile_of_Light3 hL3
  have h3L : (3 : Fin 6) ∈ g.ctx.Light := hL_eq.symm ▸ (by decide : (3 : Fin 6) ∈ ({3, 4, 5} : Finset (Fin 6)))
  have h2H : (2 : Fin 6) ∈ g.ctx.Heavy := hH_eq.symm ▸ (by decide : (2 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)))
  have hw3_le4 : g.ctx.w 3 ≤ 4 := (mem_filter.mp h3L).2
  have hw2_ge6 : 6 ≤ g.ctx.w 2 := (mem_filter.mp h2H).2
  have hw0_ge9 : 9 ≤ g.ctx.w 0 := by
    have hsw := g.ctx.sum_w; rw [Fin.sum_univ_six] at hsw
    have h4 := (g.ctx.hw_sort 3 4 (by decide)).trans hw3_le4
    have h5 := (g.ctx.hw_sort 3 5 (by decide)).trans hw3_le4
    have h01 := g.ctx.hw_sort 0 1 (by decide)
    have h02 := g.ctx.hw_sort 0 2 (by decide); omega
  -- Helper: number of `d2 = 9` vertices in `P` that lie in a `w = 4` light color is `≤ #{cL ∈ Light : w cL = 4}`
  have hd9_le_Lw4 : (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
      1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card).card ≤
      (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card := by
    let V9 := g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
      1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card
    have hex : ∀ v ∈ V9, ∃ cL ∈ g.ctx.Light.filter (fun cL => g.ctx.w cL = 4), v ∈ g.ctx.S cL := fun v hv => by
      obtain ⟨cL, hcL⟩ := card_pos.mp (mem_filter.mp hv).2.2
      exact ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2.2⟩, (mem_filter.mp hcL).2.1⟩
    choose f hf1 hf2 using fun (v : ↑V9) => hex v.1 v.2
    have hfinj : Function.Injective f := by
      intro u v heq; by_contra hne
      have hne1 : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
      have hle1 := g.ctx.P_inter_S4_le1 (mem_filter.mp (hf1 u)).2 hw0_ge9
      have hsub : ({u.1, v.1} : Block13) ⊆ g.ctx.P.filter fun x => x ∈ g.ctx.S (f u) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_filter.mp u.2).1, hf2 u⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp v.2).1, heq ▸ hf2 v⟩
      have := (card_pair hne1).symm.trans_le (card_le_card hsub); omega
    calc V9.card = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := card_le_card fun cL hcL => by obtain ⟨v, _, rfl⟩ := mem_image.mp hcL; exact hf1 v
  -- Step 1: Every `c ∈ R` has a stuck witness with `b ≤ 2`! (Rule out `b = 3`.)
  have hstuck_b2 : ∀ c ∈ R, ∃ b ≤ 2, b < (g.ctx.A c).card ∧
      b + 1 ≤ ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b).card := fun c hcR => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
    by_cases hb2 : b ≤ 2
    · exact ⟨b, hb2, hb_lt, hb_ge⟩
    · exfalso
      have hP4_le := g.ctx.P_card_le4
      have hAc_le4 : (g.ctx.A c).card ≤ 4 := (card_le_card (g.ctx.hAsub c)).trans hP4_le
      have hb3 : b = 3 := by omega
      have hAc4 : (g.ctx.A c).card = 4 := by omega
      have hP4 : g.ctx.P.card = 4 := by
        have hle : (g.ctx.A c).card ≤ g.ctx.P.card := card_le_card (g.ctx.hAsub c); omega
      have hAc_eqP : g.ctx.A c = g.ctx.P := eq_of_subset_of_card_le (g.ctx.hAsub c) (by omega)
      have hwc_le9 : g.ctx.w c ≤ 9 := by have := g.ctx.hAcap c; omega
      rw [hb3] at hb_ge
      have hBeq : ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 3) = g.ctx.P := by
        rw [hAc_eqP] at hb_ge ⊢; exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP4]; exact hb_ge)
      have hav_le_deg : ∀ v ∈ g.ctx.P, g.ctx.avail v c ≤ g.ctx.degR R v + 2 := fun v hv => by
        have hvm : v ∈ (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 3 := hBeq.symm ▸ hv
        have := (mem_filter.mp hvm).2; omega
      have ⟨_, hw0_le2, hno12, ht10⟩ := g.ctx.P4_profile hP4
      -- `s ∈ P` MUST use every `cL ∈ Light \ inS s` (since `need s = d2 s - 7`, so `d2 s - 4 ≤ degR R s + 2` fails!)
      have hsL : ∀ cL ∈ g.ctx.Light, g.ctx.s ∉ g.ctx.S cL → g.ctx.s ∈ g.ctx.A cL := fun cL hcL hsSL => by
        by_contra hnot
        have hsA : g.ctx.s ∈ g.ctx.A c := hAc_eqP.symm ▸ g.ctx.hsP
        have havL : g.ctx.d2 g.ctx.s ≤ g.ctx.avail g.ctx.s cL + 4 := by
          have := g.ctx.avail_ge_sub g.ctx.s cL hsSL; have := (mem_filter.mp hcL).2; omega
        have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hnot).trans (by omega)
        have hcapL : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by have := (mem_filter.mp hcL).2; dsimp only [Ctx6.cap]; omega
        have h8 : 8 ≤ g.ctx.d2 g.ctx.s := (mem_filter.mp g.ctx.hsP).2
        have hsw := g.swap_nat g.ctx.hsP hsA (by omega) hnot hcapL
        have hdeg_s := g.ctx.degR_le_need R g.ctx.hsP
        have hav_s := hav_le_deg g.ctx.s g.ctx.hsP
        rw [hAc4] at hsw; dsimp only [Ctx6.need] at hdeg_s; rw [if_pos rfl] at hdeg_s; omega
      have hs_degL : g.ctx.degR R g.ctx.s + 3 ≤ g.ctx.need g.ctx.s + (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card := by
        have hdisj : Disjoint (R.filter fun x => g.ctx.s ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) :=
          disjoint_left.mpr fun x h1 h2 => by
            have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
        have hsub : (R.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) ⊆
            univ.filter fun x => g.ctx.s ∈ g.ctx.A x := union_subset
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hsL cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
        have hle := card_le_card hsub
        have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP
        change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => g.ctx.s ∈ g.ctx.S cL)
        rw [card_union_of_disjoint hdisj, hdeg] at hle; change g.ctx.degR R g.ctx.s + _ ≤ _ at hle; omega
      have hs_deg_pos : 1 ≤ g.ctx.degR R g.ctx.s := g.ctx.degR_pos_of_mem_A hcR (hAc_eqP.symm ▸ g.ctx.hsP)
      -- At least 2 vertices of `P` have `d4 = 1, d2 = 9`, so `9 ≤ d2 s` (by `hsmax`), hence `d2 s = 10`!
      have hex_d9 : ∃ u ∈ g.ctx.P, g.ctx.d2 u = 9 := by
        have hsp := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun u => g.ctx.d4 u = 0)
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.ctx.P.filter fun u => ¬ g.ctx.d4 u = 0).card)
        have huP := (mem_filter.mp hu).1; have hne0 := (mem_filter.mp hu).2
        rcases g.ctx.P_bounds.2.2.1 u huP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩
        · exact absurd h4 hne0
        · exact absurd h4 hne0
        · exact ⟨u, huP, h9⟩
        · exact absurd h4 hne0
      obtain ⟨u9, hu9P, hd9⟩ := hex_d9
      have hs_ge9 : 9 ≤ g.ctx.d2 g.ctx.s := hd9 ▸ g.hsmax u9 hu9P
      have hs_ne12 := hno12 g.ctx.s g.ctx.hsP
      have hinS_s : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card ≤ g.ctx.d4 g.ctx.s + g.ctx.d3 g.ctx.s := by
        rw [← g.ctx.inS_card g.ctx.s]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
      have hs10 : g.ctx.d2 g.ctx.s = 10 ∧ g.ctx.d4 g.ctx.s = 0 ∧
          (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 1 ∧ g.ctx.degR R g.ctx.s = 1 := by
        rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨_, _, h8⟩
        · omega
        · dsimp only [Ctx6.need] at hs_degL; rw [if_pos rfl, h10] at hs_degL
          exact ⟨h10, h4, by omega, by omega⟩
        · dsimp only [Ctx6.need] at hs_degL; rw [if_pos rfl, h9] at hs_degL; omega
        · omega
      -- Now `avail s c ≤ 3`, while `s` is in a `w = 3` light color → forces `w c = 9`!
      have hwc9 : g.ctx.w c = 9 := by
        have hav_s3 : g.ctx.avail g.ctx.s c ≤ 3 := by have := hav_le_deg g.ctx.s g.ctx.hsP; omega
        by_contra hne9
        have hwc8 : g.ctx.w c ≤ 8 := by omega
        have hsAc : g.ctx.s ∈ g.ctx.A c := by rw [hAc_eqP]; exact g.ctx.hsP
        have hvnotS := g.ctx.not_mem_S_of_mem_A hsAc
        by_cases hwc6 : g.ctx.w c ≤ 6
        · have := g.ctx.avail_ge_sub g.ctx.s c hvnotS; omega
        · have hb := g.avail_ge_w3_multi hs10.2.1 (by omega) hvnotS; rw [hs10.2.2.1] at hb; split_ifs at hb <;> omega
      -- Since `w c = 9`, EVERY `v ∈ P` has `avail v c ≤ 3` (`avail + 9 ≤ 12`), so EVERY `v ∈ P` uses all `Light \ inS v`!
      have hvL_all : ∀ v ∈ g.ctx.P, g.ctx.degR R v + 3 ≤ g.ctx.need v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card :=
        fun v hvP => by
          have hvA : v ∈ g.ctx.A c := hAc_eqP.symm ▸ hvP
          have hv_av3 : g.ctx.avail v c ≤ 3 := by
            have := g.ctx.avail_le_12_sub v c (g.ctx.not_mem_S_of_mem_A hvA); omega
          have huse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL => by
            by_contra hnot
            have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
            have havL : 4 ≤ g.ctx.avail v cL := by
              have := g.ctx.avail_ge_sub v cL hvSL; have := (mem_filter.mp hcL).2; omega
            have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
            have hcapL : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by have := (mem_filter.mp hcL).2; dsimp only [Ctx6.cap]; omega
            have hsw := g.swap_nat hvP hvA (by omega) hnot hcapL; rw [hAc4] at hsw; omega
          have hdisj : Disjoint (R.filter fun x => v ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
            disjoint_left.mpr fun x h1 h2 => by
              have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
          have hsub : (R.filter fun x => v ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
              univ.filter fun x => v ∈ g.ctx.A x := union_subset
            (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            (fun cL hcL => mem_filter.mpr ⟨mem_univ _, huse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
          have hle := card_le_card hsub
          have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
          have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
          rw [card_union_of_disjoint hdisj, hdeg] at hle; change g.ctx.degR R v + _ ≤ _ at hle; omega
      -- Every `v ∈ P.erase s` has `d2 v ∈ {8, 9}` (since `d2 ≠ 12` and `t10 ≤ 1` with `d2 s = 10`).
      -- Since `s ∈ S cL_s` (`w cL_s = 3`), `#{w=4 light} ≤ 2`, so at most 2 of `P.erase s` have `d2 = 9`;
      -- hence at least 1 has `d2 = 8` → forces `#{w=3 light} ≥ 2` → `#{w=4 light} ≤ 1` → at most 1 of `P.erase s` has `d2 = 9` → contradiction with `hw0_le2`!
      have hLw4_le2 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 2 := by
        obtain ⟨cLs, hcLs⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card)
        have hw3s := g.ctx.w_eq3_of_mem_S_light_d4_0 hs10.2.1 (mem_filter.mp (mem_filter.mp hcLs).1).2 (mem_filter.mp hcLs).2
        have hsub : g.ctx.Light.filter (fun cL => g.ctx.w cL = 4) ⊆ g.ctx.Light.erase cLs := fun cL hcL =>
          mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hcL).2; rw [h] at this; omega, (mem_filter.mp hcL).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_filter.mp hcLs).1, hL3])
      have hd9_sub : (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0) ⊆
          (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) := by
        intro v hv
        have hvP := (mem_filter.mp hv).1; have hne0 := (mem_filter.mp hv).2
        have h9 : g.ctx.d2 v = 9 ∧ g.ctx.d3 v = 0 := by
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, h3, h9⟩ | ⟨h4, _, _⟩ <;>
            first | exact absurd h4 hne0 | exact ⟨h9, h3⟩
        have hdl := hvL_all v hvP
        have hdeg_pos := g.ctx.degR_pos_of_mem_A hcR (hAc_eqP.symm ▸ hvP)
        have hLpos : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        obtain ⟨cL, hcL⟩ := card_pos.mp hLpos
        have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 h9.2 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
        exact mem_filter.mpr ⟨hvP, h9.1, card_pos.mpr ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2, hw4⟩⟩⟩
      have hne0_ge2 : 2 ≤ (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0).card := by
        have := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun v => g.ctx.d4 v = 0); omega
      have hne0_eq2 : (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0).card = 2 := by
        have := (card_le_card hd9_sub).trans hd9_le_Lw4; omega
      have hd40_eq2 : (g.ctx.P.filter fun v => g.ctx.d4 v = 0).card = 2 := by
        have := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun v => g.ctx.d4 v = 0); omega
      -- Pick `v8 ∈ (P.filter (d4 = 0)).erase s`: must have `d2 v8 = 8` (since `t10 ≤ 1` and `d2 s = 10`!)
      have hs_in0 : g.ctx.s ∈ g.ctx.P.filter fun v => g.ctx.d4 v = 0 := mem_filter.mpr ⟨g.ctx.hsP, hs10.2.1⟩
      obtain ⟨v8, hv8⟩ := card_pos.mp (by rw [card_erase_of_mem hs_in0, hd40_eq2]; omega :
        0 < ((g.ctx.P.filter fun v => g.ctx.d4 v = 0).erase g.ctx.s).card)
      have hv8_ne := (mem_erase.mp hv8).1
      have hv8P := (mem_filter.mp (mem_erase.mp hv8).2).1
      have hv8_d4 := (mem_filter.mp (mem_erase.mp hv8).2).2
      have hv8_ne10 : g.ctx.d2 v8 ≠ 10 := fun h10 => by
        have hsub : ({v8, g.ctx.s} : Block13) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hv8P, h10⟩
          · exact mem_filter.mpr ⟨g.ctx.hsP, hs10.1⟩
        have := (card_pair hv8_ne).symm.trans_le (card_le_card hsub); omega
      have hv8_8 : g.ctx.d2 v8 = 8 := by
        have := hno12 v8 hv8P
        rcases g.ctx.P_bounds.2.2.1 v8 hv8P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h8⟩ <;> omega
      have hdl8 := hvL_all v8 hv8P
      have hdeg8 := g.ctx.degR_pos_of_mem_A hcR (hAc_eqP.symm ▸ hv8P)
      have h2L8 : 2 ≤ (g.ctx.Light.filter fun cL => v8 ∈ g.ctx.S cL).card := by
        dsimp only [Ctx6.need] at hdl8; split_ifs at hdl8 <;> omega
      have hLw3_ge2 : 2 ≤ (g.ctx.Light.filter fun cL => g.ctx.w cL = 3).card := by
        calc 2 ≤ (g.ctx.Light.filter fun cL => v8 ∈ g.ctx.S cL).card := h2L8
          _ ≤ _ := card_le_card fun cL hcL => mem_filter.mpr ⟨(mem_filter.mp hcL).1,
                g.ctx.w_eq3_of_mem_S_light_d4_0 hv8_d4 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2⟩
      have hLw4_le1 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 1 := by
        have hdisj : Disjoint (g.ctx.Light.filter fun cL => g.ctx.w cL = 4)
            (g.ctx.Light.filter fun cL => g.ctx.w cL = 3) := disjoint_left.mpr fun x h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hle := card_le_card (union_subset (filter_subset (fun cL => g.ctx.w cL = 4) g.ctx.Light)
          (filter_subset (fun cL => g.ctx.w cL = 3) g.ctx.Light))
        rw [card_union_of_disjoint hdisj] at hle; omega
      have := (card_le_card hd9_sub).trans hd9_le_Lw4; omega
  -- Step 2: `2 ∉ R`!
  have h2_notR : (2 : Fin 6) ∉ R := fun h2R => by
    obtain ⟨b, hb2, hb_lt, hb_ge⟩ := hstuck_b2 2 h2R
    let B2 := (g.ctx.A 2).filter fun v => g.ctx.avail v 2 + 1 ≤ g.ctx.degR R v + b
    -- Every `v ∈ B2` forces `b = 2, degR R v = 1, avail v 2 = 2, v ≠ s` AND classifies by `w 2 ∈ {6, 7, 8}`!
    have hB2_props : ∀ v ∈ B2, b = 2 ∧ g.ctx.degR R v = 1 ∧ g.ctx.avail v 2 = 2 ∧ v ≠ g.ctx.s ∧
        ((g.ctx.w 2 = 6 ∧ g.ctx.d2 v = 8 ∧ g.ctx.d4 v = 0) ∨
         (g.ctx.w 2 = 7 ∧ g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) ∨
         (g.ctx.w 2 = 8 ∧ ((g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) ∨
                           g.ctx.d2 v = 10))) := fun v hv => by
      have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
      have hvP := g.ctx.hAsub 2 hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
      have hdl := g.degR_add_light_le hR_heavy hb2 hb_lt hvA hvb; rw [hL3] at hdl
      have hdeg_pos := g.ctx.degR_pos_of_mem_A h2R hvA
      have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
        rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
      have hav_sub := g.ctx.avail_ge_sub v 2 hvnotS
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · have hvs := g.ctx.hs00 v hvP h12; dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h12] at hdl; omega
      · by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
        · dsimp only [Ctx6.need] at hdl; split_ifs at hdl with hvs
          · omega
          · exact ⟨by omega, by omega, by omega, hvs, Or.inr (Or.inr ⟨by omega, Or.inr h10⟩)⟩
        · have hav4 : 4 ≤ g.ctx.avail v 2 := by
            by_cases hw6e : g.ctx.w 2 = 6
            · omega
            · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw2_le8 hvnotS
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl with hvs
        · omega
        · have hLpos : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by omega
          obtain ⟨cL, hcL⟩ := card_pos.mp hLpos
          have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
          have h1L4 : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card :=
            card_pos.mpr ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2, hw4⟩⟩
          by_cases hw7 : g.ctx.w 2 = 7
          · exact ⟨by omega, by omega, by omega, hvs, Or.inr (Or.inl ⟨hw7, h9, h1L4⟩)⟩
          · exact ⟨by omega, by omega, by omega, hvs, Or.inr (Or.inr ⟨by omega, Or.inl ⟨h9, h1L4⟩⟩)⟩
      · have h2L : 2 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 h2L hw2_le8 hvnotS
        have hd1' : g.ctx.degR R v = 1 := by dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        have hwc6 : g.ctx.w 2 = 6 := by
          by_contra hne6
          have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl with hvs
        · omega
        · exact ⟨by omega, by omega, by omega, hvs, Or.inl ⟨hwc6, h8, h4⟩⟩
    obtain ⟨v0, hv0⟩ := card_pos.mp (by change b + 1 ≤ B2.card at hb_ge; omega : 0 < B2.card)
    have hb_eq2 : b = 2 := (hB2_props v0 hv0).1
    have hB2_ge3 : 3 ≤ B2.card := by change b + 1 ≤ B2.card at hb_ge; omega
    have hA2_ge3 : 3 ≤ (g.ctx.A 2).card := hB2_ge3.trans (card_le_card (filter_subset _ _))
    have hB2_sub_er : B2 ⊆ g.ctx.P.erase g.ctx.s := fun v hv =>
      mem_erase.mpr ⟨(hB2_props v hv).2.2.2.1, g.ctx.hAsub 2 (mem_filter.mp hv).1⟩
    have hP4 : g.ctx.P.card = 4 := by
      have hle4 := g.ctx.P_card_le4
      have h3 := hB2_ge3.trans (card_le_card hB2_sub_er)
      have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
    have hB2_eq : B2 = g.ctx.P.erase g.ctx.s := eq_of_subset_of_card_le hB2_sub_er (by
      have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega)
    have ⟨_, hw0_le2, _, ht10⟩ := g.ctx.P4_profile hP4
    have hA1_sub : g.ctx.A 1 ⊆ {g.ctx.s} := fun v hv => by
      by_contra hnes
      have hvB2 : v ∈ B2 := hB2_eq.symm ▸ mem_erase.mpr ⟨mem_singleton.not.mp hnes, g.ctx.hAsub 1 hv⟩
      have hvA2 := (mem_filter.mp hvB2).1; have hvb := (mem_filter.mp hvB2).2
      have hdl := g.degR_add_light_le hR_heavy hb2 hb_lt hvA2 hvb; rw [hL3] at hdl
      have hdeg1 := (hB2_props v hvB2).2.1
      have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
        g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb2 hb_lt hvA2 hvb (mem_filter.mp hcL).2 hvSL
      have h1notU : (1 : Fin 6) ∉ ({(2 : Fin 6)} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact (by decide : (1 : Fin 6) ≠ 2) (mem_singleton.mp h1)
        · rw [hL_eq] at h2; simp only [mem_filter, mem_insert, mem_singleton, Fin.reduceEq, or_self, false_and] at h2
      have hdisj : Disjoint ({(2 : Fin 6)} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
        disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      have hsubA : insert (1 : Fin 6) ({(2 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL)) ⊆
          univ.filter fun x => v ∈ g.ctx.A x := insert_subset (mem_filter.mpr ⟨mem_univ _, hv⟩)
        (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hvA2⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
      have hle := card_le_card hsubA
      have hdeg := g.ctx.hAdeg v (g.ctx.hAsub 1 hv)
      change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
      have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
      rw [card_insert_of_notMem h1notU, card_union_of_disjoint hdisj, card_singleton, hdeg] at hle
      have h21 := (hB2_props v hvB2).2.2.2.2
      have hvP := g.ctx.hAsub 1 hv
      have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
        rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
      rcases h21 with ⟨_, h8, _⟩ | ⟨_, h9, _⟩ | ⟨_, ⟨h9, _⟩ | h10⟩
      · rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ <;>
          [omega; omega; omega; (dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega)]
      · rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;>
          [omega; omega; (dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega); omega]
      · rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;>
          [omega; omega; (dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega); omega]
      · have hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := by
          by_contra hpos
          have hd4_0 : g.ctx.d4 v = 0 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have hb := g.avail_ge_w3_multi hd4_0 (by omega) (g.ctx.not_mem_S_of_mem_A hvA2)
          have := (hB2_props v hvB2).2.2.1; split_ifs at hb <;> omega
        dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
    have hA1_le1 : (g.ctx.A 1).card ≤ 1 := (card_le_card hA1_sub).trans (by simp)
    -- Split by `w 2 = 6`, `w 2 = 7`, `w 2 = 8`
    rcases (hB2_props v0 hv0).2.2.2.2 with ⟨hw2_6, _, _⟩ | ⟨hw2_7, _, _⟩ | ⟨hw2_8, _⟩
    · -- `w 2 = 6`: all 3 vertices of `B2` have `d4 = 0`, contradicting `hw0_le2`!
      have hsub : B2 ⊆ g.ctx.P.filter fun v => g.ctx.d4 v = 0 := fun v hv => by
        rcases (hB2_props v hv).2.2.2.2 with ⟨_, _, h4⟩ | ⟨h7, _, _⟩ | ⟨h8, _⟩
        · exact mem_filter.mpr ⟨g.ctx.hAsub 2 (mem_filter.mp hv).1, h4⟩
        · omega
        · omega
      have := hB2_ge3.trans (card_le_card hsub); omega
    · -- `w 2 = 7`: all 3 vertices of `B2` have `d2 = 9, v ∈ S cL (w cL = 4)`, so all 3 light colors have `w = 4`, `w 1 ≤ 9`!
      have hB2_sub9 : B2 ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
          1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card := fun v hv => by
        rcases (hB2_props v hv).2.2.2.2 with ⟨h6, _, _⟩ | ⟨_, h9, hL4⟩ | ⟨h8, _⟩
        · omega
        · exact mem_filter.mpr ⟨g.ctx.hAsub 2 (mem_filter.mp hv).1, h9, hL4⟩
        · omega
      have hLw4_3 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card = 3 := by
        have hle3 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 3 :=
          (card_le_card (filter_subset _ _)).trans (by omega)
        have hge3 := hB2_ge3.trans ((card_le_card hB2_sub9).trans hd9_le_Lw4); omega
      have hLw4_all : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 4 := fun cL hcL => by
        have heq : g.ctx.Light.filter (fun cL => g.ctx.w cL = 4) = g.ctx.Light :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hmem : cL ∈ g.ctx.Light.filter fun cL => g.ctx.w cL = 4 := heq.symm ▸ hcL
        exact (mem_filter.mp hmem).2
      have hw1_le9 : g.ctx.w 1 ≤ 9 := by
        have hsw := g.ctx.sum_w; rw [Fin.sum_univ_six] at hsw
        have h3 := hLw4_all 3 h3L
        have h4 := hLw4_all 4 (hL_eq.symm ▸ by decide)
        have h5 := hLw4_all 5 (hL_eq.symm ▸ by decide)
        have h01 := g.ctx.hw_sort 0 1 (by decide); omega
      -- Pick `v0 ∈ B2`: `d2 v0 = 9`, `v0 ∉ A 1`, `v0 ∉ S 1`, `avail v0 1 ≥ 2`, `cap 1 ≥ 4` → `swap_nat v0 2 1` contradiction!
      have hv0A2 := (mem_filter.mp hv0).1; have hv0P := g.ctx.hAsub 2 hv0A2
      have hv0_nes := (hB2_props v0 hv0).2.2.2.1
      have hv0_notA1 : v0 ∉ g.ctx.A 1 := fun h => hv0_nes (mem_singleton.mp (hA1_sub h))
      have hv0_9 : g.ctx.d2 v0 = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v0 ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card := by
        rcases (hB2_props v0 hv0).2.2.2.2 with ⟨h6, _, _⟩ | ⟨_, h9, hL4⟩ | ⟨h8, _⟩
        · omega
        · exact ⟨h9, hL4⟩
        · omega
      have hv0_notS1 : v0 ∉ g.ctx.S 1 := fun hS1 => by
        obtain ⟨cL, hcL⟩ := card_pos.mp hv0_9.2
        have hne : cL ≠ 1 := fun h => by have := (mem_filter.mp hcL).2.2; rw [h] at this; have := hw2_ge6.trans (g.ctx.hw_sort 1 2 (by decide)); omega
        have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v0 ∈ g.ctx.S x).card := by
          calc 2 = ({cL, (1 : Fin 6)} : Finset (Fin 6)).card := (card_pair hne).symm
            _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2.1⟩
              · exact mem_filter.mpr ⟨mem_univ _, hS1⟩
        have hd43 : g.ctx.d4 v0 + g.ctx.d3 v0 = 1 := by
          rcases g.ctx.P_bounds.2.2.1 v0 hv0P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
        have := g.ctx.inS_card v0; omega
      have hav1 : 2 ≤ g.ctx.avail v0 1 := by
        by_cases hw1_8 : g.ctx.w 1 ≤ 8
        · exact g.ctx.avail_ge2_of_d2_ge9_w8 hv0P (by omega) hw1_8 hv0_notS1
        · have hbon := g.avail_ge_bonus_m3 (by omega : 9 ≤ g.ctx.w 1) hv0_notS1; omega
      have hcap1 : (g.ctx.A 1).card + 1 ≤ g.ctx.cap 1 := by dsimp only [Ctx6.cap]; omega
      have hsw := g.swap_nat hv0P hv0A2 (by omega) hv0_notA1 hcap1
      have := (hB2_props v0 hv0).2.2.1; omega
    · -- `w 2 = 8`: at least 2 vertices of `B2` have `d2 = 9, v ∈ S cL (w cL = 4)` (by `ht10`), so `w 3 = w 4 = 4`, `w 1 ≤ 9`!
      have hB2_d9 : 2 ≤ (B2.filter fun v => g.ctx.d2 v = 9 ∧
          1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card).card := by
        have hsub10 : (B2.filter fun v => g.ctx.d2 v = 10) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 :=
          fun v hv => mem_filter.mpr ⟨g.ctx.hAsub 2 (mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
        have hle1 : (B2.filter fun v => g.ctx.d2 v = 10).card ≤ 1 := (card_le_card hsub10).trans ht10
        have hsub9 : (B2.filter fun v => ¬ g.ctx.d2 v = 10) ⊆ B2.filter fun v => g.ctx.d2 v = 9 ∧
            1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card := fun v hv => by
          have hvB := (mem_filter.mp hv).1; have hne10 := (mem_filter.mp hv).2
          rcases (hB2_props v hvB).2.2.2.2 with ⟨h6, _, _⟩ | ⟨h7, _, _⟩ | ⟨_, ⟨h9, hL4⟩ | h10⟩
          · omega
          · omega
          · exact mem_filter.mpr ⟨hvB, h9, hL4⟩
          · exact absurd h10 hne10
        have hsp := card_filter_add_card_filter_not (s := B2) (p := fun v => g.ctx.d2 v = 10)
        exact (by omega : 2 ≤ (B2.filter fun v => ¬ g.ctx.d2 v = 10).card).trans (card_le_card hsub9)
      have hLw4_ge2 : 2 ≤ (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card := by
        have hsub : (B2.filter fun v => g.ctx.d2 v = 9 ∧
            1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) ⊆
            (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
              1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) :=
          fun v hv => mem_filter.mpr ⟨g.ctx.hAsub 2 (mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
        exact hB2_d9.trans ((card_le_card hsub).trans hd9_le_Lw4)
      have hw1_le9 : g.ctx.w 1 ≤ 9 := by
        have hsumL_ge11 : 11 ≤ g.ctx.w 3 + g.ctx.w 4 + g.ctx.w 5 := by
          have hdisj : Disjoint (g.ctx.Light.filter fun cL => g.ctx.w cL = 4)
              (g.ctx.Light.filter fun cL => ¬ g.ctx.w cL = 4) :=
            disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
          have hu : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4) ∪
              (g.ctx.Light.filter fun cL => ¬ g.ctx.w cL = 4) = g.ctx.Light := by
            ext x; simp only [mem_union, mem_filter]; by_cases h : g.ctx.w x = 4 <;> tauto
          have hsumL : ∑ cL ∈ g.ctx.Light, g.ctx.w cL = g.ctx.w 3 + g.ctx.w 4 + g.ctx.w 5 := by
            rw [hL_eq]; simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self,
              not_false_eq_true, sum_singleton]; omega
          have hge11 : 11 ≤ ∑ cL ∈ g.ctx.Light, g.ctx.w cL := by
            rw [← hu, sum_union hdisj]
            have h4 : ∑ cL ∈ g.ctx.Light.filter (fun cL => g.ctx.w cL = 4), g.ctx.w cL =
                (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card * 4 := by
              rw [sum_congr rfl fun cL hcL => (mem_filter.mp hcL).2, sum_const, smul_eq_mul]
            have h3 : (g.ctx.Light.filter fun cL => ¬ g.ctx.w cL = 4).card * 3 ≤
                ∑ cL ∈ g.ctx.Light.filter (fun cL => ¬ g.ctx.w cL = 4), g.ctx.w cL := by
              calc _ = ∑ _cL ∈ g.ctx.Light.filter (fun cL => ¬ g.ctx.w cL = 4), 3 := by simp
                _ ≤ _ := sum_le_sum fun cL _ => g.ctx.hw_ge3 cL
            have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => g.ctx.w cL = 4)
            omega
          omega
        have hsw := g.ctx.sum_w; rw [Fin.sum_univ_six] at hsw
        have h01 := g.ctx.hw_sort 0 1 (by decide); omega
      obtain ⟨v9, hv9⟩ := card_pos.mp (by omega : 0 < (B2.filter fun v => g.ctx.d2 v = 9 ∧
        1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card).card)
      have hv9B := (mem_filter.mp hv9).1; have hv9_9 := (mem_filter.mp hv9).2.1; have hv9_L4 := (mem_filter.mp hv9).2.2
      have hv9A2 := (mem_filter.mp hv9B).1; have hv9P := g.ctx.hAsub 2 hv9A2
      have hv9_nes := (hB2_props v9 hv9B).2.2.2.1
      have hv9_notA1 : v9 ∉ g.ctx.A 1 := fun h => by
        -- `v9` uses `2` + 2 light colors = 3 = `need v9`, so `v9 ∉ A 1`!
        have hv9b := (mem_filter.mp hv9B).2
        have hLuse : ∀ cL ∈ g.ctx.Light, v9 ∉ g.ctx.S cL → v9 ∈ g.ctx.A cL := fun cL hcL hvSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb2 hb_lt hv9A2 hv9b (mem_filter.mp hcL).2 hvSL
        have h1notU : (1 : Fin 6) ∉ ({(2 : Fin 6)} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v9 ∉ g.ctx.S cL) := fun hu => by
          rcases mem_union.mp hu with h1 | h2
          · exact (by decide : (1 : Fin 6) ≠ 2) (mem_singleton.mp h1)
          · rw [hL_eq] at h2; simp only [mem_filter, mem_insert, mem_singleton, Fin.reduceEq, or_self, false_and] at h2
        have hdisj : Disjoint ({(2 : Fin 6)} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v9 ∉ g.ctx.S cL) :=
          disjoint_singleton_left.mpr fun hu => by have := (mem_filter.mp (mem_filter.mp hu).1).2; omega
        have hsubA : insert (1 : Fin 6) ({(2 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => v9 ∉ g.ctx.S cL)) ⊆
            univ.filter fun x => v9 ∈ g.ctx.A x := insert_subset (mem_filter.mpr ⟨mem_univ _, h⟩)
          (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hv9A2⟩)
            (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
        have hle := card_le_card hsubA
        have hdeg := g.ctx.hAdeg v9 hv9P; change (univ.filter fun x : Fin 6 => v9 ∈ g.ctx.A x).card = g.ctx.need v9 at hdeg
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v9 ∈ g.ctx.S cL)
        have hinS_le : (g.ctx.Light.filter fun cL => v9 ∈ g.ctx.S cL).card ≤ 1 := by
          have hd43 : g.ctx.d4 v9 + g.ctx.d3 v9 = 1 := by
            rcases g.ctx.P_bounds.2.2.1 v9 hv9P with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h'⟩ <;> omega
          rw [← hd43, ← g.ctx.inS_card v9]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
        rw [card_insert_of_notMem h1notU, card_union_of_disjoint hdisj, card_singleton, hdeg] at hle
        dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
      have hv9_notS1 : v9 ∉ g.ctx.S 1 := fun hS1 => by
        obtain ⟨cL, hcL⟩ := card_pos.mp hv9_L4
        have hne : cL ≠ 1 := fun h => by have := (mem_filter.mp hcL).2.2; rw [h] at this; have := hw2_ge6.trans (g.ctx.hw_sort 1 2 (by decide)); omega
        have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v9 ∈ g.ctx.S x).card := by
          calc 2 = ({cL, (1 : Fin 6)} : Finset (Fin 6)).card := (card_pair hne).symm
            _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2.1⟩
              · exact mem_filter.mpr ⟨mem_univ _, hS1⟩
        have hd43 : g.ctx.d4 v9 + g.ctx.d3 v9 = 1 := by
          rcases g.ctx.P_bounds.2.2.1 v9 hv9P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
        have := g.ctx.inS_card v9; omega
      have hav1 : 2 ≤ g.ctx.avail v9 1 := by
        by_cases hw1_8 : g.ctx.w 1 ≤ 8
        · exact g.ctx.avail_ge2_of_d2_ge9_w8 hv9P (by omega) hw1_8 hv9_notS1
        · have hbon := g.avail_ge_bonus_m3 (by omega : 9 ≤ g.ctx.w 1) hv9_notS1; omega
      have hcap1 : (g.ctx.A 1).card + 1 ≤ g.ctx.cap 1 := by dsimp only [Ctx6.cap]; omega
      have hsw := g.swap_nat hv9P hv9A2 (by omega) hv9_notA1 hcap1
      have := (hB2_props v9 hv9B).2.2.1; omega
  -- Step 3: Now `R ⊆ {0, 1}` and `2 ∉ R` (`w 2 ≤ 8, cap 2 ≥ 4`)!
  have hR_sub01 : R ⊆ {0, 1} := fun c hc => by
    have hm : c ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hc
    simp only [mem_insert, mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hc h2_notR
  -- Helper: any `c ∈ R` and `v ∈ A c` with `v ∈ B_c` (`b ≤ 2`) CANNOT have `degR R v = 2`!
  have hno_deg2 : ∀ c ∈ R, ∀ b ≤ 2, b < (g.ctx.A c).card → ∀ v ∈ g.ctx.A c,
      g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b → g.ctx.degR R v ≠ 2 := fun c hcR b hb2 hb_lt v hvA hvb hdeg2 => by
    have hvP := g.ctx.hAsub c hvA
    have hdl := g.degR_add_light_le hR_heavy hb2 hb_lt hvA hvb; rw [hL3, hdeg2] at hdl
    have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
      rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
    have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
      g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb2 hb_lt hvA hvb (mem_filter.mp hcL).2 hvSL
    have htight : 2 + (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL).card = g.ctx.need v ∧
        (g.ctx.d2 v = 12 ∨ (g.ctx.d2 v = 10 ∧ g.ctx.d4 v = 0 ∧ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1)) := by
      have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · have hvs := g.ctx.hs00 v hvP h12
        have hneed5 : g.ctx.need v = 5 := by dsimp only [Ctx6.need]; rw [if_pos hvs, h12]
        exact ⟨by omega, Or.inl h12⟩
      · dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ with hvs
        · omega
        · exact ⟨by omega, Or.inr ⟨h10, h4, by omega⟩⟩
      · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
    have hvnotA2 : v ∉ g.ctx.A 2 := fun hvA2 => by
      have hdisj : Disjoint (R.filter fun c' => v ∈ g.ctx.A c') (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
        disjoint_left.mpr fun c' h1 h2 => by
          have := hR_heavy c' (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      have h2notU : (2 : Fin 6) ∉ (R.filter fun c' => v ∈ g.ctx.A c') ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact h2_notR (mem_filter.mp h1).1
        · rw [hL_eq] at h2; simp only [mem_filter, mem_insert, mem_singleton, Fin.reduceEq, or_self, false_and] at h2
      have hsub : insert (2 : Fin 6) ((R.filter fun c' => v ∈ g.ctx.A c') ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL)) ⊆
          univ.filter fun c' => v ∈ g.ctx.A c' := insert_subset (mem_filter.mpr ⟨mem_univ _, hvA2⟩)
        (union_subset (fun c' hc' => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc').2⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
      have hle := card_le_card hsub
      rw [card_insert_of_notMem h2notU, card_union_of_disjoint hdisj] at hle
      have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun c' : Fin 6 => v ∈ g.ctx.A c').card = g.ctx.need v at hdeg
      rw [hdeg] at hle; change g.ctx.degR R v + _ + 1 ≤ _ at hle; omega
    have hvnotS2 : v ∉ g.ctx.S 2 := fun hvS2 => by
      rcases htight.2 with h12 | ⟨h10, h4, h1L⟩
      · have h43 : g.ctx.d4 v + g.ctx.d3 v = 0 := by
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have h1 : 1 ≤ (univ.filter fun c' : Fin 6 => v ∈ g.ctx.S c').card :=
          card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, hvS2⟩⟩
        have := g.ctx.inS_card v; omega
      · have h43 : g.ctx.d4 v + g.ctx.d3 v = 1 := by
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
        have hne2 : cL ≠ 2 := fun h => by
          have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this; omega
        have h2 : 2 ≤ (univ.filter fun c' : Fin 6 => v ∈ g.ctx.S c').card := by
          calc 2 = ({cL, (2 : Fin 6)} : Finset (Fin 6)).card := (card_pair hne2).symm
            _ ≤ _ := card_le_card fun c' hc' => by
              simp only [mem_insert, mem_singleton] at hc'
              rcases hc' with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, hvS2⟩
        have := g.ctx.inS_card v; omega
    have hav4 : 4 ≤ g.ctx.avail v 2 := by
      rcases htight.2 with h12 | ⟨h10, h4, h1L⟩
      · have := g.ctx.avail_ge_sub v 2 hvnotS2; omega
      · by_cases hw6e : g.ctx.w 2 ≤ 6
        · have := g.ctx.avail_ge_sub v 2 hvnotS2; omega
        · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS2; rw [h1L] at hb; split_ifs at hb <;> omega
    have hP4 := g.ctx.P_card_le4
    have hAc2_le3 : (g.ctx.A 2).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA2).trans (by omega)
    have hsw := g.swap_nat hvP hvA (by omega) hvnotA2 (by omega)
    omega
  -- Therefore EVERY `c ∈ R` and EVERY `v ∈ B_c` has `degR R v = 1` (since `R ⊆ {0, 1}` ⇒ `degR ≤ 2`)!
  have hdeg1_all : ∀ c ∈ R, ∀ b ≤ 2, b < (g.ctx.A c).card → ∀ v ∈ g.ctx.A c,
      g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b → g.ctx.degR R v = 1 := fun c hcR b hb2 hb_lt v hvA hvb => by
    have hpos := g.ctx.degR_pos_of_mem_A hcR hvA
    have hle2 : g.ctx.degR R v ≤ 2 := by
      dsimp only [Ctx6.degR]; exact (card_le_card ((filter_subset _ _).trans hR_sub01)).trans (by rw [card_pair (by decide)])
    have hne2 := hno_deg2 c hcR b hb2 hb_lt v hvA hvb; omega
  -- Step 4: No `c ∈ R` can have `w c ≤ 9`! (Since `w c ≤ 8` contradicts `2 ∉ R` / `w 2 ≤ 8`? Wait `w 1` could be 7 or 8!)
  -- Actually: ANY `c ∈ R ⊆ {0, 1}` with `w c ≤ 9`!
  -- Wait: if `w c ≤ 8`, then `w 2 ≤ w c ≤ 8`, AND `v ∈ B_c` with `degR R v = 1`:
  -- Wait: if `w c ≤ 8` (only possible when `c = 1` and `w 0 ≥ 12`, `[12, 7, 7, 4, 4, 4]` or `[12, 8, 6, 4, 4, 4]` or `[13, 7, 6, 4, 4, 4]`!),
  -- then `R = {1}` (`0 ∉ R`), and `c = 1` has `w 1 ≤ 8` → `swap_nat v 1 2` kills it just like `2 ∉ R`!
  -- Let's check BOTH `w c ≤ 8` and `w c = 9` cleanly!
  have hwc_ge10 : ∀ c ∈ R, 10 ≤ g.ctx.w c := fun c hcR => by
    by_contra hlt
    have hwc9 : g.ctx.w c ≤ 9 := by omega
    obtain ⟨b, hb2, hb_lt, hb_ge⟩ := hstuck_b2 c hcR
    let Bc := (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + b
    have hb_ge1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0] at hb_ge hb_lt
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
      have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
      have hd1 := hdeg1_all c hcR 0 (by omega) hb_lt v hvA hvb
      have h1 : 1 ≤ g.ctx.avail v c := g.ctx.hAval c v hvA; omega
    by_cases hwc_eq9 : g.ctx.w c = 9
    · -- `w c = 9`: every `v ∈ Bc` has `degR = 1, d2 v = 10, v ≠ s, |Light ∩ inS v| = 0, v ∉ A 2` → contradicts `hnot_dc2`!
      have hBc10 : ∀ v ∈ Bc, g.ctx.d2 v = 10 ∧ v ≠ g.ctx.s ∧ v ∉ g.ctx.A 2 ∧ g.ctx.avail v c ≤ b := fun v hv => by
        have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
        have hvP := g.ctx.hAsub c hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
        have hd1 := hdeg1_all c hcR b hb2 hb_lt v hvA hvb
        have hdl := g.degR_add_light_le hR_heavy hb2 hb_lt hvA hvb; rw [hL3, hd1] at hdl
        have hbon := g.avail_ge_bonus_m3 (by omega : 9 ≤ g.ctx.w c) hvnotS
        have hspL := g.light_inS_split v
        have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb2 hb_lt hvA hvb (mem_filter.mp hcL).2 hvSL
        have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
          rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · have := g.ctx.avail_ge_sub v c hvnotS; omega
        · have hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := by
            by_contra hpos; omega
          have hvs : v ≠ g.ctx.s := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl with h
            · omega
            · exact h
          have hvnotA2 : v ∉ g.ctx.A 2 := fun hvA2 => by
            have hne_c2 : c ≠ 2 := fun h => h2_notR (h ▸ hcR)
            have hdisj : Disjoint ({c, (2 : Fin 6)} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
              have := (mem_filter.mp h2).2; simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl <;> omega
            have hsubA : ({c, (2 : Fin 6)} : Finset (Fin 6)) ∪ g.ctx.Light ⊆ univ.filter fun x => v ∈ g.ctx.A x :=
              union_subset
                (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                  have := (card_pos (s := g.ctx.Light.filter fun x => v ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
            have hle := card_le_card hsubA
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
            rw [card_union_of_disjoint hdisj, card_pair hne_c2, hL3, hdeg] at hle
            dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
          exact ⟨h10, hvs, hvnotA2, by omega⟩
        · have hc3_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card = 0 := by
            by_contra hpos
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card)
            have := g.ctx.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2.1
            have := (mem_filter.mp hcL).2.2; omega
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · have hc4_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card = 0 := by
            by_contra hpos
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)
            have := (g.d2_eq9_of_mem_S_light4 hvP (mem_filter.mp hcL).2.2 (mem_filter.mp hcL).2.1).2.2; omega
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      have hBc_ge2 : 2 ≤ Bc.card := by change b + 1 ≤ Bc.card at hb_ge; omega
      obtain ⟨v₁, hv1B, v₂, hv2B, hv12⟩ := one_lt_card.mp (by omega : 1 < Bc.card)
      have hv1P := g.ctx.hAsub c (mem_filter.mp hv1B).1; have hv2P := g.ctx.hAsub c (mem_filter.mp hv2B).1
      have ⟨hd1_10, hv1s, hv1notA2, hav1_le⟩ := hBc10 v₁ hv1B
      have ⟨hd2_10, hv2s, hv2notA2, _⟩ := hBc10 v₂ hv2B
      have hP_ne4 : g.ctx.P.card ≠ 4 := fun hP4 => by
        have ht10 := (g.ctx.P4_profile hP4).2.2.2
        have hsub : ({v₁, v₂} : Block13) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 := by
          intro v hv; simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
        have := (card_pair hv12).symm.trans_le (card_le_card hsub); omega
      have hsub3 : ({v₁, v₂, g.ctx.s} : Block13) ⊆ g.ctx.P := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hv1P
        · exact hv2P
        · exact g.ctx.hsP
      have h3card : ({v₁, v₂, g.ctx.s} : Block13).card = 3 := by
        rw [card_insert_of_notMem (by simp [hv12, hv1s]), card_pair hv2s]
      have hP4_le := g.ctx.P_card_le4
      have hP_eq3 : g.ctx.P.card = 3 := by have := h3card.symm.trans_le (card_le_card hsub3); omega
      have hP_eq : g.ctx.P = {v₁, v₂, g.ctx.s} := (eq_of_subset_of_card_le hsub3 (by omega)).symm
      have hP_ge10 : ∀ v ∈ g.ctx.P, 10 ≤ g.ctx.d2 v := fun v hv => by
        rw [hP_eq] at hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · omega
        · omega
        · have := g.hsmax v₁ hv1P; omega
      have hA2_le1 : (g.ctx.A 2).card ≤ 1 := by
        have hsub : g.ctx.A 2 ⊆ {g.ctx.s} := fun v hv => by
          have hvP : v ∈ g.ctx.P := g.ctx.hAsub 2 hv; rw [hP_eq] at hvP; simp only [mem_insert, mem_singleton] at hvP ⊢
          rcases hvP with h1 | h2 | hs
          · exact absurd (h1 ▸ hv) hv1notA2
          · exact absurd (h2 ▸ hv) hv2notA2
          · exact hs
        exact (card_le_card hsub).trans (by simp)
      have hv1_S2 : v₁ ∈ g.ctx.S 2 := by
        by_contra hv1notS2
        have hav2 : 2 ≤ g.ctx.avail v₁ 2 := by have := g.ctx.avail_ge_sub v₁ 2 hv1notS2; omega
        have hsw := g.swap_nat hv1P (mem_filter.mp hv1B).1 (by omega) hv1notA2 (by omega)
        omega
      have hw2_le7 : g.ctx.w 2 ≤ 7 := by
        by_contra hgt
        have hw2_8 : g.ctx.w 2 = 8 := by omega
        have hb2_0 : g.ctx.b 2 = 0 := by have := g.ctx.hw_eq 2; have := g.ctx.ha_le2 2; omega
        have hd1_4 : g.ctx.d4 v₁ = 0 := by
          rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have hS2 := hv1_S2; rw [g.ctx.hS_def 2, mem_biUnion] at hS2
        obtain ⟨A, hAf, hv1A'⟩ := hS2
        have hAL := (mem_L3_filter g.ctx.hL3_def A).1; have hA3 := (mem_L3_filter g.ctx.hL3_def A).2
        have hA4 := g.ctx.hb4 A.1 hAL
        by_cases hcard4 : A.1.card = 4
        · have : 1 ≤ g.ctx.d4 v₁ := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, hcard4, hv1A'⟩⟩; omega
        · have : 1 ≤ g.ctx.b 2 := by
            rw [g.ctx.hb_def 2]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, by omega⟩⟩
          omega
      have hw1_ge9 : 9 ≤ g.ctx.w 1 := by
        have hm := hR_sub01 hcR; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · -- `c = 0, w 0 = 9`, so `w 1 ≤ 9`; `sum_w = 38, w 2 ≤ 7, w 3+w 4+w 5 ≤ 12 ⇒ 9 + w 1 + 7 + 12 ≥ 38 ⇒ w 1 ≥ 10`, contradiction!
          have hsw := g.ctx.sum_w; rw [Fin.sum_univ_six] at hsw
          have h4 := (g.ctx.hw_sort 3 4 (by decide)).trans hw3_le4
          have h5 := (g.ctx.hw_sort 3 5 (by decide)).trans hw3_le4
          have h01 := g.ctx.hw_sort 0 1 (by decide); omega
        · omega
      have hw0_ge10 : 10 ≤ g.ctx.w 0 := by
        have hsw := g.ctx.sum_w; rw [Fin.sum_univ_six] at hsw
        have h4 := (g.ctx.hw_sort 3 4 (by decide)).trans hw3_le4
        have h5 := (g.ctx.hw_sort 3 5 (by decide)).trans hw3_le4
        have h01 := g.ctx.hw_sort 0 1 (by decide); omega
      exact g.hnot_dc2 ⟨hP_eq3, hP_ge10, hw0_ge10, hw1_ge9, hw2_ge6, hw2_le7, hw3_le4⟩
    · -- `w c ≤ 8`: then `c = 1` (since `w 0 ≥ 9`), `w 0 ≥ 12` (by `sum_w = 38`), so `0 ∉ R`, `R = {1}`, `w 2 ≤ w 1 ≤ 8`!
      have hwc8 : g.ctx.w c ≤ 8 := by omega
      have hc1 : c = 1 := by
        have hm := hR_sub01 hcR; simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        · omega
        · rfl
      subst hc1
      -- Now `w 1 ≤ 8`, EVERY `v ∈ B1` has `degR = 1, b = 2, avail v 1 = 2, v ≠ s`, so `P.card = 4, B1 = P.erase s`, `A 2 ⊆ {s}`!
      have hB1_props : ∀ v ∈ Bc, b = 2 ∧ g.ctx.avail v 1 = 2 ∧ v ≠ g.ctx.s ∧ v ∉ g.ctx.A 2 ∧
          ((g.ctx.w 1 = 6 ∧ g.ctx.d4 v = 0) ∨
           (g.ctx.w 1 = 7 ∧ g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) ∨
           (g.ctx.w 1 = 8 ∧ ((g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) ∨
                             g.ctx.d2 v = 10))) := fun v hv => by
        have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
        have hvP := g.ctx.hAsub 1 hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
        have hd1 := hdeg1_all 1 hcR b hb2 hb_lt v hvA hvb
        have hdl := g.degR_add_light_le hR_heavy hb2 hb_lt hvA hvb; rw [hL3, hd1] at hdl
        have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix hb2 hb_lt hvA hvb (mem_filter.mp hcL).2 hvSL
        have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
          rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
        have hav_sub := g.ctx.avail_ge_sub v 1 hvnotS
        have mk_notA2 : 1 + (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL).card = g.ctx.need v → v ∉ g.ctx.A 2 := fun heq hvA2 => by
          have hdisj : Disjoint ({(1 : Fin 6)} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
            disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; have := hR_heavy 1 hcR; omega
          have h2notU : (2 : Fin 6) ∉ ({(1 : Fin 6)} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) := fun h => by
            rcases mem_union.mp h with h1 | h2
            · exact (by decide : (2 : Fin 6) ≠ 1) (mem_singleton.mp h1)
            · rw [hL_eq] at h2; simp only [mem_filter, mem_insert, mem_singleton, Fin.reduceEq, or_self, false_and] at h2
          have hsubA : insert (2 : Fin 6) ({(1 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL)) ⊆
              univ.filter fun x => v ∈ g.ctx.A x := insert_subset (mem_filter.mpr ⟨mem_univ _, hvA2⟩)
            (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hvA⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
          have hle := card_le_card hsubA
          have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
          rw [card_insert_of_notMem h2notU, card_union_of_disjoint hdisj, card_singleton, hdeg] at hle; omega
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · have hvs := g.ctx.hs00 v hvP h12; dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h12] at hdl; omega
        · by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
          · dsimp only [Ctx6.need] at hdl; split_ifs at hdl with hvs
            · omega
            · have hneed4 : g.ctx.need v = 4 := by dsimp only [Ctx6.need]; rw [if_neg hvs, h10]
              exact ⟨by omega, by omega, hvs, mk_notA2 (by omega), Or.inr (Or.inr ⟨by omega, Or.inr h10⟩)⟩
          · have hav4 : 4 ≤ g.ctx.avail v 1 := by
              have h16 := hR_heavy 1 hcR
              by_cases hw6e : g.ctx.w 1 = 6
              · omega
              · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl with hvs
          · omega
          · have hL1' : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 := by omega
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
            have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
            have h1L4 : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card :=
              card_pos.mpr ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2, hw4⟩⟩
            have hneed3 : g.ctx.need v = 3 := by dsimp only [Ctx6.need]; rw [if_neg hvs, h9]
            by_cases hw7 : g.ctx.w 1 = 7
            · exact ⟨by omega, by omega, hvs, mk_notA2 (by omega), Or.inr (Or.inl ⟨hw7, h9, h1L4⟩)⟩
            · exact ⟨by omega, by omega, hvs, mk_notA2 (by omega), Or.inr (Or.inr ⟨by omega, Or.inl ⟨h9, h1L4⟩⟩)⟩
        · have h2L : 2 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 h2L hwc8 hvnotS
          have hw1_6 : g.ctx.w 1 = 6 := by
            by_contra hne6
            have h16 := hR_heavy 1 hcR
            have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl with hvs
          · omega
          · have hneed2 : g.ctx.need v = 2 := by dsimp only [Ctx6.need]; rw [if_neg hvs, h8]
            exact ⟨by omega, by omega, hvs, mk_notA2 (by omega), Or.inl ⟨hw1_6, h4⟩⟩
      obtain ⟨v0, hv0⟩ := card_pos.mp (by change b + 1 ≤ Bc.card at hb_ge; omega : 0 < Bc.card)
      have hb_eq2 := (hB1_props v0 hv0).1
      have hBc_ge3 : 3 ≤ Bc.card := by change b + 1 ≤ Bc.card at hb_ge; omega
      have hA1_ge3 : 3 ≤ (g.ctx.A 1).card := hBc_ge3.trans (card_le_card (filter_subset _ _))
      have hBc_sub : Bc ⊆ g.ctx.P.erase g.ctx.s := fun v hv =>
        mem_erase.mpr ⟨(hB1_props v hv).2.2.1, g.ctx.hAsub 1 (mem_filter.mp hv).1⟩
      have hP4 : g.ctx.P.card = 4 := by
        have hle4 := g.ctx.P_card_le4; have h3 := hBc_ge3.trans (card_le_card hBc_sub)
        have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
      have hBc_eq : Bc = g.ctx.P.erase g.ctx.s := eq_of_subset_of_card_le hBc_sub (by
        have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega)
      have ⟨_, hw0_le2, _, ht10⟩ := g.ctx.P4_profile hP4
      have hA2_le1 : (g.ctx.A 2).card ≤ 1 := by
        have hsub : g.ctx.A 2 ⊆ {g.ctx.s} := fun v hv => by
          by_contra hne
          exact (hB1_props v (hBc_eq.symm ▸ mem_erase.mpr ⟨mem_singleton.not.mp hne, g.ctx.hAsub 2 hv⟩)).2.2.2.1 hv
        exact (card_le_card hsub).trans (by simp)
      -- Either `w 1 = 6` (contradicts `hw0_le2`), or `∃ v9 ∈ Bc` with `d2 v9 = 9, v9 ∈ S cL (w cL = 4)` → `swap_nat v9 1 2`!
      rcases (hB1_props v0 hv0).2.2.2.2 with ⟨hw1_6, _⟩ | ⟨_, h9, hL4⟩ | ⟨_, _⟩
      · have hsub : Bc ⊆ g.ctx.P.filter fun v => g.ctx.d4 v = 0 := fun v hv => by
          rcases (hB1_props v hv).2.2.2.2 with ⟨_, h4⟩ | ⟨h7, _, _⟩ | ⟨h8, _⟩
          · exact mem_filter.mpr ⟨g.ctx.hAsub 1 (mem_filter.mp hv).1, h4⟩
          · omega
          · omega
        have := hBc_ge3.trans (card_le_card hsub); omega
      · have hv0A := (mem_filter.mp hv0).1; have hv0P := g.ctx.hAsub 1 hv0A
        have hv0_notS2 : v0 ∉ g.ctx.S 2 := fun hS2 => by
          obtain ⟨cL, hcL⟩ := card_pos.mp hL4
          have hne : cL ≠ 2 := fun h => by have := (mem_filter.mp hcL).2.2; rw [h] at this; omega
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v0 ∈ g.ctx.S x).card := by
            calc 2 = ({cL, (2 : Fin 6)} : Finset (Fin 6)).card := (card_pair hne).symm
              _ ≤ _ := card_le_card fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> [exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2.1⟩; exact mem_filter.mpr ⟨mem_univ _, hS2⟩]
          have hd43 : g.ctx.d4 v0 + g.ctx.d3 v0 = 1 := by
            rcases g.ctx.P_bounds.2.2.1 v0 hv0P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
          have := g.ctx.inS_card v0; omega
        have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hv0P (by omega) hw2_le8 hv0_notS2
        have hsw := g.swap_nat hv0P hv0A (by omega) (hB1_props v0 hv0).2.2.2.1 (by omega)
        have := (hB1_props v0 hv0).2.1; omega
      · have hex9 : (Bc.filter fun v => ¬ g.ctx.d2 v = 10).Nonempty := by
          apply card_pos.mp
          have hsub10 : (Bc.filter fun v => g.ctx.d2 v = 10) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 :=
            fun v hv => mem_filter.mpr ⟨g.ctx.hAsub 1 (mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
          have hle1 := (card_le_card hsub10).trans ht10
          have hsp := card_filter_add_card_filter_not (s := Bc) (p := fun v => g.ctx.d2 v = 10); omega
        obtain ⟨v9, hv9⟩ := hex9
        have hv9B := (mem_filter.mp hv9).1; have hv9_ne10 := (mem_filter.mp hv9).2
        have ⟨h9, hL4⟩ : g.ctx.d2 v9 = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v9 ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card := by
          rcases (hB1_props v9 hv9B).2.2.2.2 with ⟨h6, _⟩ | ⟨h7, h9, hL4⟩ | ⟨_, ⟨h9, hL4⟩ | h10⟩
          · have := (hB1_props v0 hv0).2.2.2.2; omega
          · exact ⟨h9, hL4⟩
          · exact ⟨h9, hL4⟩
          · exact absurd h10 hv9_ne10
        have hv9A := (mem_filter.mp hv9B).1; have hv9P := g.ctx.hAsub 1 hv9A
        have hv9_notS2 : v9 ∉ g.ctx.S 2 := fun hS2 => by
          obtain ⟨cL, hcL⟩ := card_pos.mp hL4
          have hne : cL ≠ 2 := fun h => by have := (mem_filter.mp hcL).2.2; rw [h] at this; omega
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v9 ∈ g.ctx.S x).card := by
            calc 2 = ({cL, (2 : Fin 6)} : Finset (Fin 6)).card := (card_pair hne).symm
              _ ≤ _ := card_le_card fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> [exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2.1⟩; exact mem_filter.mpr ⟨mem_univ _, hS2⟩]
          have hd43 : g.ctx.d4 v9 + g.ctx.d3 v9 = 1 := by
            rcases g.ctx.P_bounds.2.2.1 v9 hv9P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
          have := g.ctx.inS_card v9; omega
        have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hv9P (by omega) hw2_le8 hv9_notS2
        have hsw := g.swap_nat hv9P hv9A (by omega) (hB1_props v9 hv9B).2.2.2.1 (by omega)
        have := (hB1_props v9 hv9B).2.1; omega
  -- Step 5: Now every `c ∈ R ⊆ {0, 1}` has `w c ≥ 10` (`cap c ≤ 2`), so `R = {0, 1}`, `A 0` and `A 1` disjoint of size 2!
  have hAc_le2 : ∀ c ∈ R, (g.ctx.A c).card ≤ 2 := fun c hcR => by
    have h10 := hwc_ge10 c hcR; have hcap := g.ctx.hAcap c; omega
  have hReq : R = {0, 1} := by
    have hR2 : 2 ≤ R.card := by
      by_contra hlt
      have hPR_le2 : (g.ctx.PR R).card ≤ 2 := by
        calc (g.ctx.PR R).card ≤ ∑ c ∈ R, (g.ctx.A c).card := card_biUnion_le
          _ ≤ ∑ _c ∈ R, 2 := sum_le_sum hAc_le2
          _ = R.card * 2 := by simp
          _ ≤ 2 := by omega
      omega
    exact eq_of_subset_of_card_le hR_sub01 (by rw [card_pair (by decide)]; omega)
  have h0R : (0 : Fin 6) ∈ R := hReq ▸ mem_insert_self 0 {1}
  have h1R : (1 : Fin 6) ∈ R := hReq ▸ mem_insert_of_mem (mem_singleton_self 1)
  have hAc_props : ∀ c ∈ R, (g.ctx.A c).card = 2 ∧
      ∀ v ∈ g.ctx.A c, g.ctx.degR R v = 1 ∧ g.ctx.avail v c = 1 ∧
        (g.ctx.w c = 10 → g.ctx.d2 v = 10) ∧
        (g.ctx.d2 v = 9 → 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card) := fun c hcR => by
    obtain ⟨b, hb2, hb_lt, hb_ge⟩ := hstuck_b2 c hcR
    have hle2 := hAc_le2 c hcR
    have hb1 : b = 1 := by
      by_contra hne1
      have hb0 : b = 0 := by omega
      rw [hb0] at hb_ge hb_lt
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
      have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
      have hd1 := hdeg1_all c hcR 0 (by omega) hb_lt v hvA hvb
      have h1 : 1 ≤ g.ctx.avail v c := g.ctx.hAval c v hvA; omega
    have hAc2 : (g.ctx.A c).card = 2 := by omega
    rw [hb1] at hb_ge
    have hBeq : ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1) = g.ctx.A c :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hAc2]; exact hb_ge)
    refine ⟨hAc2, fun v hvA => ?_⟩
    have hvm : v ∈ (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1 := hBeq.symm ▸ hvA
    have hvb := (mem_filter.mp hvm).2
    have hd1 := hdeg1_all c hcR 1 (by omega) (by omega) v hvA hvb
    have hav1 : g.ctx.avail v c = 1 := by have : 1 ≤ g.ctx.avail v c := g.ctx.hAval c v hvA; omega
    have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hvA hvb; rw [hL3, hd1] at hdl
    have hvP := g.ctx.hAsub c hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
    have hwc10 := hwc_ge10 c hcR
    have hbon := g.avail_ge_bonus_m3 (by omega : 9 ≤ g.ctx.w c) hvnotS
    have hspL := g.light_inS_split v
    refine ⟨hd1, hav1, fun hwc_eq10 => ?_, fun hd9 => ?_⟩
    · rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, h3, h9⟩ | ⟨h4, _, h8⟩
      · have := g.ctx.avail_ge_sub v c hvnotS; omega
      · exact h10
      · have hc3_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card = 0 := by
          by_contra hpos
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card)
          have := g.ctx.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2.1
          have := (mem_filter.mp hcL).2.2; omega
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hc4_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card = 0 := by
          by_contra hpos
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)
          have := (g.d2_eq9_of_mem_S_light4 hvP (mem_filter.mp hcL).2.2 (mem_filter.mp hcL).2.1).2.2; omega
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
    · have hLpos : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      obtain ⟨cL, hcL⟩ := card_pos.mp hLpos
      have hd3_0 : g.ctx.d3 v = 0 := by
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h3, _⟩ | ⟨_, _, h⟩ <;> omega
      have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 hd3_0 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
      exact card_pos.mpr ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2, hw4⟩⟩
  have hdisj01 : Disjoint (g.ctx.A 0) (g.ctx.A 1) := disjoint_left.mpr fun v h0 h1 => by
    have hd1 := ((hAc_props 0 h0R).2 v h0).1
    have h2 : 2 ≤ g.ctx.degR R v := by
      dsimp only [Ctx6.degR]
      calc 2 = ({(0 : Fin 6), 1} : Finset (Fin 6)).card := (card_pair (by decide)).symm
        _ ≤ _ := card_le_card fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
    omega
  have hPR_eq : g.ctx.PR R = g.ctx.A 0 ∪ g.ctx.A 1 := by
    dsimp only [Ctx6.PR]; rw [hReq, biUnion_insert, singleton_biUnion]
  have hP4 : g.ctx.P.card = 4 := by
    have hle4 := g.ctx.P_card_le4
    have hsub : g.ctx.A 0 ∪ g.ctx.A 1 ⊆ g.ctx.P := union_subset (g.ctx.hAsub 0) (g.ctx.hAsub 1)
    have h4 : 4 = (g.ctx.A 0 ∪ g.ctx.A 1).card := by
      rw [card_union_of_disjoint hdisj01, (hAc_props 0 h0R).1, (hAc_props 1 h1R).1]
    have := h4.trans_le (card_le_card hsub); omega
  have hP_eq : g.ctx.P = g.ctx.A 0 ∪ g.ctx.A 1 :=
    (eq_of_subset_of_card_le (union_subset (g.ctx.hAsub 0) (g.ctx.hAsub 1))
      (by rw [card_union_of_disjoint hdisj01, (hAc_props 0 h0R).1, (hAc_props 1 h1R).1, hP4])).symm
  have ⟨_, hw0_le2, _, ht10⟩ := g.ctx.P4_profile hP4
  by_cases hw1_10 : g.ctx.w 1 = 10
  · have hsub10 : g.ctx.A 1 ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 := fun v hv =>
      mem_filter.mpr ⟨g.ctx.hAsub 1 hv, ((hAc_props 1 h1R).2 v hv).2.2.1 hw1_10⟩
    have := (card_le_card hsub10).trans ht10; rw [(hAc_props 1 h1R).1] at this; omega
  · have hw1_11 : g.ctx.w 1 = 11 := by
      have := hwc_ge10 1 h1R; have := g.ctx.w_le11_of_A_ne (g.ctx.A_nonempty_of_stuck h1R (hstuck 1 h1R)); omega
    have hw0_11 : g.ctx.w 0 = 11 := by
      have := g.ctx.hw_sort 0 1 (by decide); have := g.ctx.w_le11_of_A_ne (g.ctx.A_nonempty_of_stuck h0R (hstuck 0 h0R)); omega
    have ha0_2 : g.ctx.a 0 = 2 := by have := g.ctx.hw_eq 0; have := g.ctx.ha_le2 0; omega
    have ha1_2 : g.ctx.a 1 = 2 := by have := g.ctx.hw_eq 1; have := g.ctx.ha_le2 1; omega
    have hLw4_le1 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 1 := by
      have hsa := g.ctx.hsum_a; rw [Fin.sum_univ_six] at hsa
      have hle : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ g.ctx.a 3 + g.ctx.a 4 + g.ctx.a 5 := by
        calc _ = ∑ _cL ∈ g.ctx.Light.filter (fun cL => g.ctx.w cL = 4), 1 := by simp
          _ ≤ ∑ cL ∈ g.ctx.Light.filter (fun cL => g.ctx.w cL = 4), g.ctx.a cL :=
                sum_le_sum fun cL hcL => by have := g.ctx.hw_eq cL; have := (mem_filter.mp hcL).2; omega
          _ ≤ ∑ cL ∈ g.ctx.Light, g.ctx.a cL := sum_le_sum_of_subset (filter_subset _ _)
          _ = g.ctx.a 3 + g.ctx.a 4 + g.ctx.a 5 := by
                rw [hL_eq]; simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self,
                  not_false_eq_true, sum_singleton]; omega
      omega
    have hd9_ge2 : 2 ≤ (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
        1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card).card := by
      have hsub : (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
          1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card := fun v hv => by
        have hvP := (mem_filter.mp hv).1; have hne0 := (mem_filter.mp hv).2
        have h9 : g.ctx.d2 v = 9 := by
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;>
            first | exact absurd h4 hne0 | exact h9
        have hmem : v ∈ g.ctx.A 0 ∪ g.ctx.A 1 := hP_eq ▸ hvP
        rcases mem_union.mp hmem with h0 | h1
        · exact mem_filter.mpr ⟨hvP, h9, ((hAc_props 0 h0R).2 v h0).2.2.2 h9⟩
        · exact mem_filter.mpr ⟨hvP, h9, ((hAc_props 1 h1R).2 v h1).2.2.2 h9⟩
      have hsp := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun v => g.ctx.d4 v = 0)
      exact (by omega : 2 ≤ (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0).card).trans (card_le_card hsub)
    omega

/-- Build a full 6-color precover on `P` in General mode via peeling to a stuck core `R`. -/
private lemma build_precover_gen6 (hL34 : 3 ≤ g.ctx.Light.card)
    (hpr3 : ∀ R : Finset (Fin 6), R.Nonempty → (∀ c ∈ R, ¬ g.ctx.CanLast R c) → 3 ≤ (g.ctx.PR R).card → False) :
    ∃ N0 : Fin 6 → Finset Block13,
      (∀ c, N0 c ⊆ g.ctx.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ B : ↑g.ctx.L3, ∀ e ∈ N0 (g.ctx.c3 B), Disjoint B.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v ∈ g.ctx.P, g.ctx.need v ≤
        ((g.ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  obtain ⟨R, m, cols, hcols_inj, hcols_out, hcols_surj, hstuck, hpeel⟩ :=
    exists_peel_order_to_core g.ctx.CanLast
  have hbase : ∃ N_base : Fin 6 → Finset Block13,
      (∀ c, N_base c ⊆ g.ctx.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (g.ctx.S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ g.ctx.A c, ∃ e ∈ N_base c, v ∈ e) := by
    by_cases hRne : R.Nonempty
    · by_cases hPR1 : (g.ctx.PR R).card = 1
      · obtain ⟨v₀, hv0⟩ := card_eq_one.mp hPR1
        exact base_match_one_vertex g.ctx.L g.ctx.hlin g.ctx.S R g.ctx.A v₀
          (fun c hcR v hvA => hv0 ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
          (fun c _ hvA => g.ctx.not_mem_S_of_mem_A hvA)
          (fun c _ hvA => g.ctx.hAval c v₀ hvA)
          (g.ctx.pr1_ok hstuck (Or.inl ⟨g.hcA, g.hcAv, g.hfix⟩) hv0)
      · by_cases hPR2 : (g.ctx.PR R).card = 2
        · obtain ⟨v₁, v₂, hv12, hv12eq⟩ := card_eq_two.mp hPR2
          exact base_match_two_vertices_R1 g.ctx.L g.ctx.S R g.ctx.A
            (fun c _ v hvA => g.ctx.not_mem_S_of_mem_A hvA)
            (g.pr2_gen_ok hRne hstuck hv12 hv12eq hL34)
        · have hPR_pos : 1 ≤ (g.ctx.PR R).card := by
            obtain ⟨c, hcR⟩ := hRne
            obtain ⟨v, hvA⟩ := g.ctx.A_nonempty_of_stuck hcR (hstuck c hcR)
            exact card_pos.mpr ⟨v, mem_biUnion.mpr ⟨c, hcR, hvA⟩⟩
          exact False.elim (hpr3 R hRne hstuck (by omega))
    · rw [not_nonempty_iff_eq_empty] at hRne
      exact ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
        fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl,
        fun _ hc => absurd (hRne ▸ hc) (notMem_empty _)⟩
  obtain ⟨N_base, hNb_sub, hNb_match, hNb_disjS, hNb_pdisj, hNb_out, hNb_cov⟩ := hbase
  let needP : Fin 13 → ℕ := fun v => if v ∈ g.ctx.P then g.ctx.need v else 0
  have hneedP : ∀ v : Fin 13, needP v ≤
      (R.filter fun c => v ∈ g.ctx.A c).card + (univ.filter fun t : Fin m => v ∈ g.ctx.A (cols t)).card := by
    intro v; dsimp only [needP]; split_ifs with hvP
    · have himg_eq : (univ.filter fun t : Fin m => v ∈ g.ctx.A (cols t)).image cols =
          (univ \ R).filter fun c => v ∈ g.ctx.A c := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨hcols_out t, ht⟩
        · rintro ⟨hc_out, hvA⟩; obtain ⟨t, rfl⟩ := hcols_surj c hc_out; exact ⟨t, hvA, rfl⟩
      have hcard_img : (univ.filter fun t : Fin m => v ∈ g.ctx.A (cols t)).card =
          ((univ \ R).filter fun c => v ∈ g.ctx.A c).card := by
        rw [← himg_eq, card_image_of_injective _ hcols_inj]
      have hdisj : Disjoint (R.filter fun c => v ∈ g.ctx.A c) ((univ \ R).filter fun c => v ∈ g.ctx.A c) :=
        disjoint_left.mpr fun c h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      have hunion : (R.filter fun c => v ∈ g.ctx.A c) ∪ ((univ \ R).filter fun c => v ∈ g.ctx.A c) =
          univ.filter fun c : Fin 6 => v ∈ g.ctx.A c := by
        ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hcR : c ∈ R <;> tauto
      rw [hcard_img, ← card_union_of_disjoint hdisj, hunion, g.ctx.hAdeg v hvP]
    · omega
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ g.ctx.A (cols t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + ((R.filter fun c => f i ∈ g.ctx.A c).card +
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ g.ctx.A (cols t')).card) ≤
        ((g.ctx.L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (g.ctx.S (cols t))).card := by
    intro t
    let U := R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols
    let prev : Fin 13 → ℕ := fun v =>
      (R.filter fun c => v ∈ g.ctx.A c).card + (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ g.ctx.A (cols t')).card
    have hprev_eq : ∀ v : Fin 13, (U.filter fun c' => c' ≠ cols t ∧ v ∈ g.ctx.A c').card = prev v := fun v => by
      have himg : (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ g.ctx.A (cols t')).image cols =
          ((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ g.ctx.A c' := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t', ⟨hlt, hvA⟩, rfl⟩
          exact ⟨⟨t', by omega, rfl⟩, fun h => by have := hcols_inj h; omega, hvA⟩
        · rintro ⟨⟨t', hle, rfl⟩, hne, hvA⟩
          have hlt : t'.1 < t.1 := by
            by_contra hge; exact hne (congrArg cols (Fin.ext (by omega)))
          exact ⟨t', ⟨hlt, hvA⟩, rfl⟩
      have hdisj : Disjoint (R.filter fun c' => v ∈ g.ctx.A c')
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ g.ctx.A c') :=
        disjoint_left.mpr fun c h1 h2 => by
          obtain ⟨t', _, rfl⟩ := mem_image.mp (mem_filter.mp h2).1
          exact hcols_out t' (mem_filter.mp h1).1
      have hunion : U.filter (fun c' => c' ≠ cols t ∧ v ∈ g.ctx.A c') =
          (R.filter fun c' => v ∈ g.ctx.A c') ∪
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ g.ctx.A c') := by
        ext c; simp only [U, mem_filter, mem_union]
        constructor
        · rintro ⟨hR | hI, hne, hvA⟩
          · exact Or.inl ⟨hR, hvA⟩
          · exact Or.inr ⟨hI, hne, hvA⟩
        · rintro (⟨hR, hvA⟩ | ⟨hI, hne, hvA⟩)
          · exact ⟨Or.inl hR, fun h => hcols_out t (h ▸ hR), hvA⟩
          · exact ⟨Or.inr hI, hne, hvA⟩
      rw [hunion, card_union_of_disjoint hdisj, ← himg, card_image_of_injective _ hcols_inj]
    let score : Fin 13 → ℕ := fun v => g.ctx.avail v (cols t) - prev v
    have hcnt : ∀ b : ℕ, ((g.ctx.A (cols t)).filter fun v => score v ≤ b).card ≤ b := fun b => by
      have heq : (g.ctx.A (cols t)).filter (fun v => score v ≤ b) =
          (g.ctx.A (cols t)).filter fun v => g.ctx.avail v (cols t) < (U.filter fun c' => c' ≠ cols t ∧ v ∈ g.ctx.A c').card + (b + 1) := by
        ext v; simp only [mem_filter, score, hprev_eq v]; exact and_congr_right fun _ => by omega
      rw [heq]; exact hpeel t b
    obtain ⟨r, f, hfinj, hfimg, hsc⟩ := exists_staircase_enum (g.ctx.A (cols t)) score hcnt
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hi := hsc i; dsimp only [score, prev, Ctx6.avail] at hi; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_from_base g.ctx.L g.ctx.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
      g.ctx.A hNb_cov cols hcols_inj hcols_out needP hneedP hstair
  refine ⟨N0, hN0_sub, hN0_match, fun B e he => ?_, hN0_pdisj, fun v hvP => by
    have := hN0_cov v; dsimp only [needP] at this; rw [if_pos hvP] at this; exact this⟩
  have hsub : B.1 ⊆ g.ctx.S (g.ctx.c3 B) := by
    rw [g.ctx.hS_def (g.ctx.c3 B)]
    exact subset_biUnion_of_mem (u := fun X : ↑g.ctx.L3 => X.1) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  exact (hN0_disjS (g.ctx.c3 B) e he).symm.mono_left hsub

end Gen6Ctx

end Ctx6

end E19N45K6Mid

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro L L3 hsize hlin hcov hMcore hL3eq11 hW12 hb4 hn4 hno3 h6min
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
  obtain ⟨c0, hc0, hc0min, hL0⟩ := h6min
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, _, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, hLcard_eq⟩ :=
    E19N45K6Mid.sort_given_w2min_col6_56 L L3 rfl hb4 hn4 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega) hno3 c0 hc0 hc0min
  dsimp only at hw_sort hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw_le13 hw2_inter hlight_one hm_le3_of_w3 hLcard_eq
  let S := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w := fun c : Fin 6 => (S c).card
  have hLcard : 3 ≤ (univ.filter fun c : Fin 6 => w c ≤ 4).card := by
    change (univ.filter fun c : Fin 6 => w c ≤ 4).card =
      (univ.filter fun c : Fin 6 => ((L3.attach.filter fun A => c0 A = c).biUnion fun A => A.1).card ≤ 4).card at hLcard_eq
    rw [hLcard_eq]; exact hL0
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
  by_cases hPne : P.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hPne
    refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      P 0 (fun v hv => absurd (hPne ▸ hv) (notMem_empty _))
      (fun v hv _ => absurd (hPne ▸ hv) (notMem_empty _)) hstar_w (hno_over_gen (fun _ => ∅) c3)
  by_cases hdc2 : P.card = 3 ∧ (∀ v ∈ P, 10 ≤ d2 v) ∧ 10 ≤ w 0 ∧ 9 ≤ w 1 ∧ 6 ≤ w 2 ∧ w 2 ≤ 7 ∧ w 3 ≤ 4
  · obtain ⟨hP3, hP10, hw0, hw1, hw2lo, hw2hi, hw3⟩ := hdc2
    have hPb := E19N45K6Mid.P_counting_bounds_56 L hsize hlin hcov hb4 hn4 hW12 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega)
    dsimp only at hPb
    obtain ⟨s, hsP, N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
      E19N45K6Mid.direct_case_2_precover L L3 rfl hsize hlin hcov hb4 c3 hc3 S (fun _ => rfl) a b
        (fun _ => rfl) (fun _ => rfl) hw_eq ha_le2 hsum_a hsum_b6 hw_ge3 hw_sort hw2_inter hm_le3_of_w3
        hP3 hP10 hPb.2.1 hw0 hw1 hw2lo hw2hi hw3
    refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 N0
      hN0_sub hN0_match (fun B e he => ?_) hN0_pdisj P s ?_ ?_ hstar_w (hno_over_gen N0 c3)
    · have hsub : B.1 ⊆ S (c3 B) := subset_biUnion_of_mem (u := fun X : ↑L3 => X.1) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
      exact (hN0_disjS (c3 B) e he).symm.mono_left hsub
    · intro v hv
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hc := hN0_cov v; rw [if_pos hv] at hc
      have hc' : (if v = s then d2 v - 7 else d2 v - 6) ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
        convert hc
      have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤ 13 - 6 := by
        dsimp only [d2] at hc'; split_ifs at hc' <;> omega
      convert hle
    · intro v hv hne
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hc := hN0_cov v; rw [if_pos hv, if_neg hne] at hc
      have hc' : d2 v - 6 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
        convert hc
      have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤ 12 - 6 := by
        dsimp only [d2] at hc'; omega
      convert hle
  have hnot_dc2 := hdc2
  have hnot_dc1 : ¬ (P.card = 4 ∧ w 0 ≤ 8 ∧ 6 ≤ w 4 ∧ w 5 = 4) := by
    rintro ⟨_, _, hw4, _⟩
    have hsub : (univ.filter fun c : Fin 6 => w c ≤ 4) ⊆ {5} := fun c hc => by
      have h4 := (mem_filter.mp hc).2
      have hne5 : c = 5 := by
        by_contra hne
        have hle4 : c ≤ 4 := show c.1 ≤ 4 by have : c.1 ≠ 5 := fun h => hne (Fin.ext h); omega
        have hw4c : w 4 ≤ w c := hw_sort c 4 hle4
        omega
      exact mem_singleton.mpr hne5
    have hle1 : (univ.filter fun c : Fin 6 => w c ≤ 4).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
    omega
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
    E19N45K6Mid.sched_exists_general L L3 rfl hsize hlin hcov hb4 hn4 hW12
      (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega) hno3
      c3 hc3 S (fun _ => rfl) a b w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw2_inter hlight_one hm_le3_of_w3 s hsP hs00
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
    { ctx := ctx, hcA := rfl, hcAv := rfl, hfix := rfl, hsmax := hsmax, hnot_dc1 := hnot_dc1, hnot_dc2 := hnot_dc2 }
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ :=
    g.build_precover_gen6 hLcard (fun R _ hstuck hPR3 => by
      have ⟨_, hL4⟩ := g.Light_bounds
      have hL34 : 3 ≤ g.ctx.Light.card := hLcard
      by_cases h3 : g.ctx.Light.card = 3
      · exact g.pr3_contra_L3 hstuck hPR3 h3
      · exact g.pr3_contra_L4 hstuck hPR3 (by omega))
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
