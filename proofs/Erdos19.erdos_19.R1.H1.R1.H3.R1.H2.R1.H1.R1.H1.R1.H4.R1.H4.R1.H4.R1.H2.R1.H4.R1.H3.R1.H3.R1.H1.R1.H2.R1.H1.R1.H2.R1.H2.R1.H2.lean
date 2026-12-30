import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2` (`n = 13`, `n_4 = 5`, `|L_3| = 11`, `|Light| = 2`)

Proves `H2` under the 3-way `|Light|` reduction of `N45.H1.R1.H2.R1.H1.R1.H2.R1.H2`.
We sort the given `∑ w_c^2`-minimal proper 6-coloring of `L_3` preserving `|Light|`, construct a `Phi`-minimal schedule
with `(cA, cAv) = (20, 21)`, peel to a stuck core `R`, close `|PR R| ∈ {1, 2}` via Hall base matchings,
rule out `|PR R| ≥ 3` via `Gen6Ctx`, and finish with `extremal_close_of_precover`.
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19N45K6Mid

private abbrev Block13 := Finset (Fin 13)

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


/-- Fast schedule existence for `|Light| = 2` (`n_3 = 6, |P| ≤ 4, w 1 ≤ 8`, avoiding color `0`). -/
private lemma sched_exists_L2_fast (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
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
    (ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw_def : ∀ c, w c = (S c).card)
    (hw_sort : ∀ i j : Fin 6, i ≤ j → w j ≤ w i)
    (hw_eq : ∀ c, w c = 4 * a c + 3 * b c)
    (hsum_a : ∑ c : Fin 6, a c = 5)
    (hsum_b6 : ∑ c : Fin 6, b c = 6)
    (hw_ge3 : ∀ c, 3 ≤ w c)
    (hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty)
    (hlight_one : ∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1)
    (hL2 : (univ.filter fun c : Fin 6 => w c ≤ 4).card = 2)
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
    change L3.card = 11 at hL3_eq11
    change L4.card = 5 at hn4; change L3_3.card = 6; omega
  have hP_le4 : P.card ≤ 4 := hP_le4_fn hn3_6
  have hLeq : (univ.filter fun c : Fin 6 => w c ≤ 4) = {4, 5} := by
    have hw4 : w 4 ≤ 4 := by
      by_contra hgt
      have hsub : (univ.filter fun c : Fin 6 => w c ≤ 4) ⊆ {5} := fun x hx => by
        have hx4 := (mem_filter.mp hx).2
        have hx5 : x = 5 := by
          by_contra hne
          have hle4 : x ≤ 4 := show x.1 ≤ 4 by have : x.1 ≠ 5 := fun h => hne (Fin.ext h); omega
          have := hw_sort x 4 hle4; omega
        exact mem_singleton.mpr hx5
      have h1 : (univ.filter fun c : Fin 6 => w c ≤ 4).card ≤ 1 := (card_le_card hsub).trans (by rw [card_singleton])
      omega
    have hw3 : ¬ w 3 ≤ 4 := fun h3 => by
      have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ univ.filter fun x : Fin 6 => w x ≤ 4 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, h3⟩
        · exact mem_filter.mpr ⟨mem_univ _, (hw_sort 3 4 (by decide)).trans h3⟩
        · exact mem_filter.mpr ⟨mem_univ _, (hw_sort 3 5 (by decide)).trans h3⟩
      have h3c : 3 ≤ (univ.filter fun x : Fin 6 => w x ≤ 4).card := by
        calc 3 = ({3, 4, 5} : Finset (Fin 6)).card := by decide
          _ ≤ _ := card_le_card hsub
      omega
    ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro h
      have hgt3 : (3 : Fin 6) < c := by
        by_contra hle; push Not at hle; have := hw_sort c 3 hle; omega
      have hval : c.1 = 4 ∨ c.1 = 5 := by omega
      rcases hval with h4v | h5v
      · exact Or.inl (Fin.ext h4v)
      · exact Or.inr (Fin.ext h5v)
    · rintro (rfl | rfl)
      · exact hw4
      · exact (hw_sort 4 5 (by decide)).trans hw4
  have hmemL : ∀ c : Fin 6, c ∈ ({4, 5} : Finset (Fin 6)) → w c ≤ 4 := fun c hc => by
    have : c ∈ univ.filter fun x : Fin 6 => w x ≤ 4 := by rw [hLeq]; exact hc
    exact (mem_filter.mp this).2
  have hw_le8 : ∀ c : Fin 6, c ≠ 0 → w c ≤ 8 := fun c hc0 => by
    have hm_sum : ∑ x : Fin 6, (a x + b x) = 11 := by rw [sum_add_distrib, hsum_a, hsum_b6]
    have hm_eq1 : ∀ x : Fin 6, w x ≤ 4 → a x + b x = 1 := fun x hx => by
      have := hw_eq x; have := hw_ge3 x; omega
    have hm_ge2 : ∀ x : Fin 6, ¬ w x ≤ 4 → 2 ≤ a x + b x := fun x hx => by
      have := hw_eq x; omega
    have hw4_le4 : w 4 ≤ 4 := hmemL 4 (by decide)
    have hw5_le4 : w 5 ≤ 4 := hmemL 5 (by decide)
    have h0_ge : ¬ w 0 ≤ 4 := fun h => by have : (0 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)) := hLeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩; simp at this
    have h1_ge : ¬ w 1 ≤ 4 := fun h => by have : (1 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)) := hLeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩; simp at this
    have h2_ge : ¬ w 2 ≤ 4 := fun h => by have : (2 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)) := hLeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩; simp at this
    have h3_ge : ¬ w 3 ≤ 4 := fun h => by have : (3 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)) := hLeq ▸ mem_filter.mpr ⟨mem_univ _, h⟩; simp at this
    have hm0_ge3 : 3 ≤ a 0 + b 0 := by
      by_contra hlt
      have hm0_2 : a 0 + b 0 = 2 := by have := hm_ge2 0 h0_ge; omega
      have hle2 : ∀ x : Fin 6, a x + b x ≤ 2 := fun x => by
        by_cases hxL : w x ≤ 4
        · have := hm_eq1 x hxL; omega
        · have hw08 : w 0 ≤ 8 := by have := hw_eq 0; omega
          have hwx8 : w x ≤ 8 := (hw_sort 0 x (Fin.zero_le x)).trans hw08
          have := hw_eq x; omega
      rw [Fin.sum_univ_six] at hm_sum
      have := hle2 1; have := hle2 2; have := hle2 3; have := hm_eq1 4 hw4_le4; have := hm_eq1 5 hw5_le4; omega
    rw [Fin.sum_univ_six] at hm_sum
    have := hm_ge2 1 h1_ge; have := hm_ge2 2 h2_ge; have := hm_ge2 3 h3_ge
    have := hm_eq1 4 hw4_le4; have := hm_eq1 5 hw5_le4
    have hmc_le2 : a c + b c ≤ 2 := by
      have hne0 : c.1 ≠ 0 := fun h => hc0 (Fin.ext h)
      have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
        have : c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 ∨ c.1 = 5 := by omega
        rcases this with h | h | h | h | h <;> [exact Or.inl (Fin.ext h); exact Or.inr (Or.inl (Fin.ext h));
          exact Or.inr (Or.inr (Or.inl (Fin.ext h))); exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))));
          exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))]
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
    have := hw_eq c; omega
  let T : Finset (Fin 6) := univ.erase 0
  have hT_card : T.card = 5 := by rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  have hneed_le : ∀ v ∈ P, need v ≤ (T.filter fun c => 1 ≤ avail v c).card := fun v hvP => by
    have hinS := inS_card_eq_d3_add_d4 L L3 rfl hb4 c3 hc3 S hS_def v
    rcases htypes v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · have hvs := hs00 v hvP h12
      have hsub : T ⊆ T.filter fun c => 1 ≤ avail v c := fun c hc => by
        have hvS : v ∉ S c := fun h => by
          have := (card_pos (s := univ.filter fun x : Fin 6 => v ∈ S x)).mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have h8 := hw_le8 c (mem_erase.mp hc).1
        rw [← hw_def c] at h1; exact mem_filter.mpr ⟨hc, by dsimp only [avail]; omega⟩
      have hle := card_le_card hsub; dsimp only [need]; rw [if_pos hvs, h12]; omega
    · have hsub : (T.filter fun c => v ∉ S c) ⊆ T.filter fun c => 1 ≤ avail v c := fun c hc => by
        have hcT := (mem_filter.mp hc).1; have hvS := (mem_filter.mp hc).2
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have h8 := hw_le8 c (mem_erase.mp hcT).1
        rw [← hw_def c] at h1; exact mem_filter.mpr ⟨hcT, by dsimp only [avail]; omega⟩
      have hsp := card_filter_add_card_filter_not (s := T) (p := fun c => v ∈ S c)
      have hSinT : (T.filter fun c => v ∈ S c).card ≤ 1 :=
        (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (by omega)
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
    · have hsub : (T.filter fun c => v ∉ S c) ⊆ T.filter fun c => 1 ≤ avail v c := fun c hc => by
        have hcT := (mem_filter.mp hc).1; have hvS := (mem_filter.mp hc).2
        have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
        have h8 := hw_le8 c (mem_erase.mp hcT).1
        rw [← hw_def c] at h1; exact mem_filter.mpr ⟨hcT, by dsimp only [avail]; omega⟩
      have hsp := card_filter_add_card_filter_not (s := T) (p := fun c => v ∈ S c)
      have hSinT : (T.filter fun c => v ∈ S c).card ≤ 1 :=
        (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (by omega)
      have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
    · by_cases h45 : v ∉ S 4 ∧ v ∉ S 5
      · have hsub : ({4, 5} : Finset (Fin 6)) ⊆ T.filter fun c => 1 ≤ avail v c := by
          intro c hc; simp only [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl
          · have h1 := avail_ge_d2_sub_w L hlin (S 4) v h45.1
            have hw4 : w 4 ≤ 4 := hmemL 4 (by decide)
            rw [← hw_def 4] at h1; exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide, mem_univ _⟩, by dsimp only [avail]; omega⟩
          · have h1 := avail_ge_d2_sub_w L hlin (S 5) v h45.2
            have hw5 : w 5 ≤ 4 := hmemL 5 (by decide)
            rw [← hw_def 5] at h1; exact mem_filter.mpr ⟨mem_erase.mpr ⟨by decide, mem_univ _⟩, by dsimp only [avail]; omega⟩
        have h2 : 2 ≤ (T.filter fun c => 1 ≤ avail v c).card := by
          calc 2 = ({4, 5} : Finset (Fin 6)).card := by decide
            _ ≤ _ := card_le_card hsub
        dsimp only [need]; split_ifs <;> omega
      · -- `v ∈ S cL` for some `cL ∈ {4, 5}` (`w cL = 3`): EVERY `c ∈ T` with `v ∉ S c` has `1 ≤ avail v c`!
        have hexL : ∃ cL ∈ ({4, 5} : Finset (Fin 6)), v ∈ S cL := by
          by_cases h4m : v ∈ S 4
          · exact ⟨4, mem_insert_self 4 {5}, h4m⟩
          · exact ⟨5, mem_insert_of_mem (mem_singleton_self 5), by tauto⟩
        obtain ⟨cL, hcL45, hvSL⟩ := hexL
        have hwL_le4 : w cL ≤ 4 := hmemL cL hcL45
        have hwL3 : w cL = 3 := by
          obtain ⟨B, hBf, hvB⟩ := mem_biUnion.mp (hS_def cL ▸ hvSL)
          have hB4 : B.1.card ≠ 4 := fun h4B => by
            have := (card_pos (s := L.filter fun b => b.card = 4 ∧ v ∈ b)).mpr ⟨B.1, mem_filter.mpr ⟨(mem_filter.mp B.2).1, h4B, hvB⟩⟩; omega
          have hB3 : B.1.card = 3 := by have := hb4 B.1 (mem_filter.mp B.2).1; have := (mem_filter.mp B.2).2; omega
          have h1 := hlight_one cL hwL_le4
          obtain ⟨B0, hBeq⟩ := card_eq_one.mp h1
          have hBB0 : B = B0 := mem_singleton.mp (hBeq ▸ hBf)
          rw [hw_def cL, hS_def cL, hBeq, singleton_biUnion, ← hBB0, hB3]
        have hsub : (T.filter fun c => v ∉ S c) ⊆ T.filter fun c => 1 ≤ avail v c := fun c hc => by
          have hcT := (mem_filter.mp hc).1; have hvS := (mem_filter.mp hc).2
          have h8c := hw_le8 c (mem_erase.mp hcT).1
          by_cases hwc7 : w c ≤ 7
          · have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
            rw [← hw_def c] at h1; exact mem_filter.mpr ⟨hcT, by dsimp only [avail]; omega⟩
          · -- `w c = 8` (`a c = 2, b c = 0`): `hw2_inter` on `cL` (`w cL = 3`, `3 + 4 < 8`) gives 2 blocks of `c` hitting `S cL`!
            have hwc8 : w c = 8 := by omega
            have ha2 : a c = 2 := by have := hw_eq c; omega
            obtain ⟨B1, hB1f, B2, hB2f, hB12⟩ := one_lt_card.mp (by rw [← ha_def c]; omega :
              1 < (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card)
            have hB1c := (mem_filter.mp hB1f).2.1; have hB1_4 := (mem_filter.mp hB1f).2.2
            have hB2c := (mem_filter.mp hB2f).2.1; have hB2_4 := (mem_filter.mp hB2f).2.2
            obtain ⟨u1, hu1⟩ := hw2_inter c cL B1 hB1c (by omega)
            obtain ⟨u2, hu2⟩ := hw2_inter c cL B2 hB2c (by omega)
            have hu1B1 := (mem_inter.mp hu1).1; have hu1SL := (mem_inter.mp hu1).2
            have hu2B2 := (mem_inter.mp hu2).1; have hu2SL := (mem_inter.mp hu2).2
            have hu12 : u1 ≠ u2 := fun heq => by
              exact hc3 B1 B2 hB12 ⟨u1, mem_inter.mpr ⟨hu1B1, heq ▸ hu2B2⟩⟩ (hB1c.trans hB2c.symm)
            have hu1Sc : u1 ∈ S c := hS_def c ▸ mem_biUnion.mpr ⟨B1, mem_filter.mpr ⟨mem_attach _ _, hB1c⟩, hu1B1⟩
            have hu2Sc : u2 ∈ S c := hS_def c ▸ mem_biUnion.mpr ⟨B2, mem_filter.mpr ⟨mem_attach _ _, hB2c⟩, hu2B2⟩
            -- `S cL` is a single 3-block containing `v, u1, u2`, so `{v, u1}` and `{v, u2}` are NOT 2-edges!
            obtain ⟨BL, hBLf, hvBL⟩ := mem_biUnion.mp (hS_def cL ▸ hvSL)
            have hBL_eq : S cL = BL.1 := by
              obtain ⟨B0, hBeq⟩ := card_eq_one.mp (hlight_one cL hwL_le4)
              have hBB0 : BL = B0 := mem_singleton.mp (hBeq ▸ hBLf)
              rw [hS_def cL, hBeq, singleton_biUnion, ← hBB0]
            have hu1BL : u1 ∈ BL.1 := hBL_eq ▸ hu1SL
            have hu2BL : u2 ∈ BL.1 := hBL_eq ▸ hu2SL
            have hnot2 : ∀ u ∈ ({u1, u2} : Block13), ∀ e ∈ L.filter (fun e => e.card = 2 ∧ v ∈ e), u ∉ e := fun u hu e he hue => by
              have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2.1; have hve := (mem_filter.mp he).2.2
              have huBL : u ∈ BL.1 := by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
              have huv : u ≠ v := fun h => hvS (h ▸ (by simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption))
              have hne : e ≠ BL.1 := fun h => by have := (mem_filter.mp BL.2).2; rw [← h] at this; omega
              have hle1 := hlin e heL BL.1 (mem_filter.mp BL.2).1 hne
              have h2sub : ({u, v} : Block13) ⊆ e ∩ BL.1 := fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
              have := (card_pair huv).symm.trans_le (card_le_card h2sub); omega
            have h1 := avail_ge_d2_sub_w L hlin (S c \ {u1, u2}) v (fun h => hvS (mem_sdiff.mp h).1)
            have hsub2 : ({u1, u2} : Block13) ⊆ S c := fun u hu => by
              simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
            have hsc_card : (S c \ {u1, u2}).card = 6 := by
              rw [card_sdiff_of_subset hsub2, card_pair hu12, ← hw_def c]; omega
            have hdisj_eq : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c \ {u1, u2})).card ≤ avail v c :=
              card_le_card fun e he => by
                obtain ⟨heL, hed⟩ := mem_filter.mp he
                refine mem_filter.mpr ⟨heL, disjoint_left.mpr fun x hxe hxS => ?_⟩
                by_cases hx12 : x ∈ ({u1, u2} : Block13)
                · exact hnot2 x hx12 e heL hxe
                · exact disjoint_left.mp hed hxe (mem_sdiff.mpr ⟨hxS, hx12⟩)
            exact mem_filter.mpr ⟨hcT, by omega⟩
        have hsp := card_filter_add_card_filter_not (s := T) (p := fun c => v ∈ S c)
        have hSinT : (T.filter fun c => v ∈ S c).card ≤ 2 :=
          (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩).trans (by omega)
        have hle := card_le_card hsub; dsimp only [need]; split_ifs <;> omega
  have hpick : ∀ v ∈ P, ∃ Cv : Finset (Fin 6), Cv ⊆ T ∧ (∀ c ∈ Cv, 1 ≤ avail v c) ∧ Cv.card = need v := fun v hvP => by
    obtain ⟨Cv, hsub, hcard⟩ := exists_subset_card_eq (hneed_le v hvP)
    exact ⟨Cv, fun c hc => (mem_filter.mp (hsub hc)).1, fun c hc => (mem_filter.mp (hsub hc)).2, hcard⟩
  let Cv : Fin 13 → Finset (Fin 6) := fun v => if hv : v ∈ P then (hpick v hv).choose else ∅
  let A : Fin 6 → Block13 := fun c => P.filter fun v => c ∈ Cv v
  refine ⟨A, fun c => filter_subset _ _, ?_, ?_, ?_⟩
  · intro c v hv
    obtain ⟨hvP, hcCv⟩ := mem_filter.mp hv
    dsimp only [Cv] at hcCv; rw [dif_pos hvP] at hcCv
    exact (hpick v hvP).choose_spec.2.1 c hcCv
  · intro v hvP
    have heq : (univ.filter fun c : Fin 6 => v ∈ A c) = (hpick v hvP).choose := by
      ext c; simp [A, Cv, hvP]
    rw [heq]; exact (hpick v hvP).choose_spec.2.2
  · intro c
    by_cases hc0 : c = 0
    · subst hc0
      have hemp : A 0 = ∅ := by
        ext v; simp only [A, Cv, mem_filter, notMem_empty, iff_false, not_and]
        intro hvP h0; rw [dif_pos hvP] at h0
        exact (mem_erase.mp ((hpick v hvP).choose_spec.1 h0)).1 rfl
      rw [hemp, card_empty]; exact Nat.zero_le _
    · have h8 := hw_le8 c hc0
      have hcap4 : 4 ≤ cap c := by dsimp only [cap]; omega
      exact (card_le_card (filter_subset _ P)).trans (hP_le4.trans hcap4)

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

/-- When `Light.card = 2`, `0` is the unique heavy color with `m 0 = 3` (`9 ≤ w 0`),
    and every `c ∈ Heavy.erase 0` has `m c = 2` (`w c ≤ 8`, `4 ≤ cap c`). -/
private lemma heavy_profile_of_Light2 (hL2 : g.ctx.Light.card = 2) :
    g.ctx.m 0 = 3 ∧ 9 ≤ g.ctx.w 0 ∧
    ∀ c ∈ g.ctx.Heavy, c ≠ 0 → g.ctx.m c = 2 ∧ g.ctx.w c ≤ 8 ∧ 4 ≤ g.ctx.cap c := by
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  have h0H : (0 : Fin 6) ∈ g.ctx.Heavy := by
    by_contra hnot
    have hw4 : g.ctx.w 0 ≤ 4 := by
      simp only [Ctx6.Heavy, mem_filter, mem_univ, true_and] at hnot
      have := g.ctx.w_ne5 0; omega
    have hall : ∀ c : Fin 6, c ∈ g.ctx.Light := fun c =>
      mem_filter.mpr ⟨mem_univ c, (g.ctx.hw_sort 0 c (Fin.zero_le c)).trans hw4⟩
    have h6 : g.ctx.Light.card = 6 := by
      rw [show g.ctx.Light = univ from eq_univ_of_forall hall, card_univ, Fintype.card_fin]
    omega
  -- Some heavy color has `m ≥ 3` (since `∑_{Heavy} m = 9` on 4 colors)
  have hex3 : ∃ c ∈ g.ctx.Heavy, 3 ≤ g.ctx.m c := by
    by_contra hall; push Not at hall
    have hle : ∑ c ∈ g.ctx.Heavy, g.ctx.m c ≤ 8 := by
      calc _ ≤ ∑ _c ∈ g.ctx.Heavy, 2 := sum_le_sum fun c hc => by have := hall c hc; omega
        _ = g.ctx.Heavy.card * 2 := by simp
        _ = 8 := by omega
    omega
  obtain ⟨c3, hc3H, hm3⟩ := hex3
  -- `w 0 ≥ w c3 ≥ 9`, so `m 0 ≥ 3`
  have hw3 : 9 ≤ g.ctx.w c3 := by dsimp only [Ctx6.m] at hm3; have := g.ctx.hw_eq c3; omega
  have hw0 : 9 ≤ g.ctx.w 0 := hw3.trans (g.ctx.hw_sort 0 c3 (Fin.zero_le c3))
  have hm0_ge3 : 3 ≤ g.ctx.m 0 := by dsimp only [Ctx6.m]; have := g.ctx.hw_eq 0; have := g.ctx.ha_le2 0; omega
  have her : (g.ctx.Heavy.erase 0).card = 3 := by rw [card_erase_of_mem h0H]; omega
  have hge6 : 6 ≤ ∑ c' ∈ g.ctx.Heavy.erase 0, g.ctx.m c' := by
    calc 6 = ∑ _c' ∈ g.ctx.Heavy.erase 0, 2 := by simp [her]
      _ ≤ _ := sum_le_sum fun c' hc' => (g.ctx.m_ge2_iff c').mpr (mem_filter.mp (mem_of_mem_erase hc')).2
  have hadd0 := add_sum_erase g.ctx.Heavy g.ctx.m h0H
  have hm0 : g.ctx.m 0 = 3 := by omega
  have hsum_er : ∑ c' ∈ g.ctx.Heavy.erase 0, g.ctx.m c' = 6 := by omega
  refine ⟨hm0, hw0, fun c hcH hne => ?_⟩
  have hcmem : c ∈ g.ctx.Heavy.erase 0 := mem_erase.mpr ⟨hne, hcH⟩
  have her2 : ((g.ctx.Heavy.erase 0).erase c).card = 2 := by rw [card_erase_of_mem hcmem, her]
  have hge4 : 4 ≤ ∑ c' ∈ (g.ctx.Heavy.erase 0).erase c, g.ctx.m c' := by
    calc 4 = ∑ _c' ∈ (g.ctx.Heavy.erase 0).erase c, 2 := by simp [her2]
      _ ≤ _ := sum_le_sum fun c' hc' => (g.ctx.m_ge2_iff c').mpr
        (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hc'))).2
  have haddc := add_sum_erase (g.ctx.Heavy.erase 0) g.ctx.m hcmem
  have hmc2 : g.ctx.m c = 2 := by have := (g.ctx.m_ge2_iff c).mpr (mem_filter.mp hcH).2; omega
  have hwc8 : g.ctx.w c ≤ 8 := by dsimp only [Ctx6.m] at hmc2; have := g.ctx.hw_eq c; have := g.ctx.ha_le2 c; omega
  exact ⟨hmc2, hwc8, by dsimp only [Ctx6.cap]; omega⟩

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
    {c₀ : Fin 6} (hR : R = {c₀}) (hPR2 : (g.ctx.PR R).card = 2) :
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
    · -- `Light.card = 2`: `Heavy.erase 0` has 3 colors all with `m = 2, w ≤ 8, cap ≥ 4`
      have hL2 : g.ctx.Light.card = 2 := by omega
      obtain ⟨hm0_eq, hw0_9, hH2⟩ := g.heavy_profile_of_Light2 hL2
      have hc0_eq0 : c₀ = 0 := by
        by_contra hne0
        have := (hH2 c₀ (mem_filter.mpr ⟨mem_univ _, hw6⟩) hne0).2.1; omega
      subst hc0_eq0
      have hHL := g.Light_Heavy_card
      have h0H : (0 : Fin 6) ∈ g.ctx.Heavy := mem_filter.mpr ⟨mem_univ _, hw6⟩
      have her3 : (g.ctx.Heavy.erase 0).card = 3 := by rw [card_erase_of_mem h0H]; omega
      -- For each `v ∈ A 0`, find `c' ∈ Heavy.erase 0` with `v ∉ S c' ∧ v ∉ A c' ∧ 2 ≤ avail v c'`
      have hfind : ∀ v ∈ g.ctx.A 0,
          (∃ c' ∈ g.ctx.Heavy.erase 0, v ∉ g.ctx.S c' ∧ v ∉ g.ctx.A c' ∧ 2 ≤ g.ctx.avail v c') ∧
          (g.ctx.d2 v ≤ 9 → ∀ c' ∈ g.ctx.Heavy.erase 0, v ∉ g.ctx.A c') := fun v hv => by
        have hvP := g.ctx.hAsub 0 hv
        have hdl := hdegL v hv
        have hinS_eq := g.ctx.inS_card v
        rcases hLinS v hv with ⟨h8, hle1⟩ | ⟨h910, h0⟩
        · -- `d2 v = 8`: `|Light ∩ inS v| = 1`, `need v = 2` (filled by `0` + other light color)
          have h1L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          have hneed2 : g.ctx.need v = 2 := by
            dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
          have hnoA : ∀ c' ∈ g.ctx.Heavy.erase 0, v ∉ g.ctx.A c' := fun c' hc' hvAc' => by
            have hdisj : Disjoint ({(0 : Fin 6), c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
              disjoint_left.mpr fun c h1 h2 => by
                have hcLw := (mem_filter.mp (mem_filter.mp h2).1).2
                simp only [mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl
                · omega
                · have := (mem_filter.mp (mem_erase.mp hc').2).2; omega
            have hLnot1 : (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL).card = 1 := by
              have := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL); omega
            have hsub : ({(0 : Fin 6), c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
                univ.filter fun c => v ∈ g.ctx.A c := union_subset
              (fun c hc => by simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse v hv cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
            have h3 : 3 ≤ (univ.filter fun c => v ∈ g.ctx.A c).card := by
              calc 3 = ({(0 : Fin 6), c'} : Finset (Fin 6)).card + (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL).card := by
                    rw [card_pair (mem_erase.mp hc').1.symm, hLnot1]
                _ = _ := (card_union_of_disjoint hdisj).symm
                _ ≤ _ := card_le_card hsub
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun c : Fin 6 => v ∈ g.ctx.A c).card = g.ctx.need v at hdeg
            rw [hdeg, hneed2] at h3; omega
          have hd43 : g.ctx.d4 v = 0 ∧ g.ctx.d3 v = 2 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ <;> omega
          have hSinH : ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c').card ≤ 1 := by
            have hdisj : Disjoint ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c')
                (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) := disjoint_left.mpr fun c h1 h2 => by
              have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
              have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
            have hsub : ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c') ∪
                (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆ univ.filter fun c => v ∈ g.ctx.S c :=
              union_subset (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
                (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
            have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, h1L, hinS_eq] at hle; omega
          have hex : ((g.ctx.Heavy.erase 0).filter fun c' => v ∉ g.ctx.S c').Nonempty := by
            apply card_pos.mp
            have := card_filter_add_card_filter_not (s := g.ctx.Heavy.erase 0) (p := fun c' => v ∈ g.ctx.S c'); omega
          obtain ⟨c', hc'f⟩ := hex
          have hc'er := (mem_filter.mp hc'f).1; have hvnotS := (mem_filter.mp hc'f).2
          have hwc'8 := (hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1).2.1
          have hav2 : 2 ≤ g.ctx.avail v c' := by
            by_cases hw6' : g.ctx.w c' ≤ 6
            · have := g.ctx.avail_ge_sub v c' hvnotS; omega
            · have hb := g.avail_ge_w3_multi hd43.1 (by omega) hvnotS
              rw [h1L] at hb; split_ifs at hb <;> omega
          exact ⟨⟨c', hc'er, hvnotS, hnoA c' hc'er, hav2⟩, fun _ => hnoA⟩
        · rcases h910 with h9 | h10
          · -- `d2 v = 9`: `|Light ∩ inS v| = 0`, `need v = 3` (filled by `0` + Light)
            have hneed3 : g.ctx.need v = 3 := by
              dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
            have hnoA : ∀ c' ∈ g.ctx.Heavy.erase 0, v ∉ g.ctx.A c' := fun c' hc' hvAc' => by
              have hdisj : Disjoint ({(0 : Fin 6), c'} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun c h1 h2 => by
                have hcLw := (mem_filter.mp h2).2; simp only [mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl
                · omega
                · have := (mem_filter.mp (mem_erase.mp hc').2).2; omega
              have hsub : ({(0 : Fin 6), c'} : Finset (Fin 6)) ∪ g.ctx.Light ⊆ univ.filter fun c => v ∈ g.ctx.A c :=
                union_subset
                  (fun c hc => by simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse v hv cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun c => v ∈ g.ctx.S c)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
              have h4 : 4 ≤ (univ.filter fun c => v ∈ g.ctx.A c).card := by
                calc 4 = ({(0 : Fin 6), c'} : Finset (Fin 6)).card + g.ctx.Light.card := by
                      rw [card_pair (mem_erase.mp hc').1.symm, hL2]
                  _ = _ := (card_union_of_disjoint hdisj).symm
                  _ ≤ _ := card_le_card hsub
              have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun c : Fin 6 => v ∈ g.ctx.A c).card = g.ctx.need v at hdeg
              rw [hdeg, hneed3] at h4; omega
            have hd43 : g.ctx.d4 v + g.ctx.d3 v = 1 := by
              rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
            have hex : ((g.ctx.Heavy.erase 0).filter fun c' => v ∉ g.ctx.S c').Nonempty := by
              apply card_pos.mp
              have hsp := card_filter_add_card_filter_not (s := g.ctx.Heavy.erase 0) (p := fun c' => v ∈ g.ctx.S c')
              have hle : ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c').card ≤ 1 := by
                rw [← hd43, ← hinS_eq]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
              omega
            obtain ⟨c', hc'f⟩ := hex
            have hc'er := (mem_filter.mp hc'f).1; have hvnotS := (mem_filter.mp hc'f).2
            have hwc'8 := (hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1).2.1
            have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc'8 hvnotS
            exact ⟨⟨c', hc'er, hvnotS, hnoA c' hc'er, hav2⟩, fun _ => hnoA⟩
          · -- `d2 v = 10`: `|Light ∩ inS v| = 0`, `need v ≤ 4`, uses `0` + Light (3 colors), at most 1 in `Heavy.erase 0`
            have hAinH : ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.A c').card ≤ 1 := by
              have hdisj1 : Disjoint ({(0 : Fin 6)} ∪ g.ctx.Light) ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.A c') :=
                disjoint_left.mpr fun c h1 h2 => by
                  have hc' := (mem_filter.mp h2).1
                  rcases mem_union.mp h1 with h0' | hL'
                  · exact (mem_erase.mp hc').1 (mem_singleton.mp h0')
                  · have := (mem_filter.mp (mem_erase.mp hc').2).2; have := (mem_filter.mp hL').2; omega
              have hdisj0L : Disjoint ({(0 : Fin 6)} : Finset (Fin 6)) g.ctx.Light := disjoint_singleton_left.mpr fun h => by
                have := (mem_filter.mp h).2; omega
              have hsub : ({(0 : Fin 6)} ∪ g.ctx.Light) ∪ ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.A c') ⊆
                  univ.filter fun c => v ∈ g.ctx.A c := union_subset
                (union_subset (fun c hc => by rw [mem_singleton.mp hc]; exact mem_filter.mpr ⟨mem_univ _, hv⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse v hv cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun c => v ∈ g.ctx.S c)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩))
                (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
              have hle := card_le_card hsub
              have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun c : Fin 6 => v ∈ g.ctx.A c).card = g.ctx.need v at hdeg
              rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj0L, card_singleton, hL2, hdeg] at hle
              dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
            have hd43 : g.ctx.d4 v + g.ctx.d3 v = 1 := by
              rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
            have hSinH : ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c').card ≤ 1 := by
              rw [← hd43, ← hinS_eq]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
            have hex : ((g.ctx.Heavy.erase 0) \ (((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c') ∪
                ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.A c'))).Nonempty := by
              apply card_pos.mp
              have hsub : ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c') ∪
                  ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.A c') ⊆ g.ctx.Heavy.erase 0 :=
                union_subset (filter_subset _ _) (filter_subset _ _)
              have hle : (((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.S c') ∪
                  ((g.ctx.Heavy.erase 0).filter fun c' => v ∈ g.ctx.A c')).card ≤ 2 :=
                (card_union_le _ _).trans (by omega)
              rw [card_sdiff_of_subset hsub]; omega
            obtain ⟨c', hc's⟩ := hex
            have hc'er := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
            have hvnotS : v ∉ g.ctx.S c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'er, h⟩))
            have hvnotA : v ∉ g.ctx.A c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'er, h⟩))
            have hwc'8 := (hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1).2.1
            have hav2 : 2 ≤ g.ctx.avail v c' := by have := g.ctx.avail_ge_sub v c' hvnotS; omega
            exact ⟨⟨c', hc'er, hvnotS, hvnotA, hav2⟩, fun hle9 => by omega⟩
      -- Apply `swap_nat` to both `v₁` and `v₂` → forces `P.card = 4`, `v₂ ∈ A c₁`, `v₁ ∈ A c₂`, so `d2 v₁ = d2 v₂ = 10`!
      obtain ⟨⟨c₁, hc1er, _, hv1_notAc1, hav1_c1⟩, hnoA1⟩ := hfind v₁ hv1A
      obtain ⟨⟨c₂, hc2er, _, hv2_notAc2, hav2_c2⟩, hnoA2⟩ := hfind v₂ hv2A
      have hcap1 := (hH2 c₁ (mem_erase.mp hc1er).2 (mem_erase.mp hc1er).1).2.2
      have hcap2 := (hH2 c₂ (mem_erase.mp hc2er).2 (mem_erase.mp hc2er).1).2.2
      have hP4 : g.ctx.P.card ≤ 4 := g.ctx.P_card_le4
      have hAc1_le3 : (g.ctx.A c₁).card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hv1_notAc1).trans (by omega)
      have hAc2_le3 : (g.ctx.A c₂).card ≤ 3 := (g.Ac_le3_of_not_mem hv2P hv2_notAc2).trans (by omega)
      have hsw1 := g.swap_nat hv1P hv1A (by omega) hv1_notAc1 (by omega)
      have hsw2 := g.swap_nat hv2P hv2A (by omega) hv2_notAc2 (by omega)
      rw [hAc0_2, hav1 v₁ hv1A] at hsw1; rw [hAc0_2, hav1 v₂ hv2A] at hsw2
      have ⟨hPeq4, hAc1_eq⟩ := g.Ac_eq_erase_of_card3 hv1P hv1_notAc1 (by omega)
      have ⟨_, hAc2_eq⟩ := g.Ac_eq_erase_of_card3 hv2P hv2_notAc2 (by omega)
      have hv2_inAc1 : v₂ ∈ g.ctx.A c₁ := hAc1_eq.symm ▸ mem_erase.mpr ⟨hv12.symm, hv2P⟩
      have hv1_inAc2 : v₁ ∈ g.ctx.A c₂ := hAc2_eq.symm ▸ mem_erase.mpr ⟨hv12, hv1P⟩
      have hd1_10 : g.ctx.d2 v₁ = 10 := by
        rcases hLinS v₁ hv1A with ⟨h8, _⟩ | ⟨h9 | h10, _⟩
        · exact False.elim (hnoA1 (by omega) c₂ hc2er hv1_inAc2)
        · exact False.elim (hnoA1 (by omega) c₂ hc2er hv1_inAc2)
        · exact h10
      have hd2_10 : g.ctx.d2 v₂ = 10 := by
        rcases hLinS v₂ hv2A with ⟨h8, _⟩ | ⟨h9 | h10, _⟩
        · exact False.elim (hnoA2 (by omega) c₁ hc1er hv2_inAc1)
        · exact False.elim (hnoA2 (by omega) c₁ hc1er hv2_inAc1)
        · exact h10
      have ht10 := (g.ctx.P4_profile hPeq4).2.2.2
      have hsub : ({v₁, v₂} : Block13) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 10 := by
        intro v hv; simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_filter.mpr ⟨hv1P, hd1_10⟩
        · exact mem_filter.mpr ⟨hv2P, hd2_10⟩
      have := (card_pair hv12).symm.trans_le (card_le_card hsub); omega

/-- Helper for `pr2_gen_partB`: for `w c ≤ 8` and `v ∈ P`, `v ∉ S c`,
    `avail v c + 1 ≤ need v - 2 + |Light ∩ inS v|` is impossible (rules out `b = 0` and extra non-`R` heavy usage in `|Light| = 2`). -/
private lemma no_tight_w8_L2 {v : Fin 13} (hvP : v ∈ g.ctx.P) {c : Fin 6}
    (hw6 : 6 ≤ g.ctx.w c) (hw8 : g.ctx.w c ≤ 8) (hvS : v ∉ g.ctx.S c)
    (htight : g.ctx.avail v c + 3 ≤ g.ctx.need v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card) :
    False := by
  have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
    rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
  have hav_sub := g.ctx.avail_ge_sub v c hvS
  rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
  · dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega
  · by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
    · dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega
    · have hav4 : 4 ≤ g.ctx.avail v c := by
        by_cases hw6e : g.ctx.w c = 6
        · omega
        · have hb := g.avail_ge_w3_multi h4 (by omega) hvS; split_ifs at hb <;> omega
      dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega
  · have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw8 hvS
    dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega
  · by_cases hL2 : 2 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card
    · have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 hL2 hw8 hvS
      dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega
    · have hav1 : 1 ≤ g.ctx.avail v c := by
        by_cases hw7 : g.ctx.w c ≤ 7
        · omega
        · by_cases hL1 : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card
          · have hb := g.avail_ge_w3_multi h4 (by omega) hvS; split_ifs at hb <;> omega
          · dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega
      dsimp only [Ctx6.need] at htight; split_ifs at htight <;> omega

/-- Part B of `|PR R| = 2` for `|Light| = 2`: `2 ≤ R.card` is impossible! -/
private lemma pr2_gen_partB_L2 {R : Finset (Fin 6)} (hR2 : 2 ≤ R.card)
    (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.ctx.PR R = {v₁, v₂}) (hL2 : g.ctx.Light.card = 2) : False := by
  have hR_heavy := g.ctx.no_light_in_R hstuck
  have hR_subH : R ⊆ g.ctx.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  have hAc_sub : ∀ c ∈ R, g.ctx.A c ⊆ {v₁, v₂} := fun c hc v hv => hPR ▸ mem_biUnion.mpr ⟨c, hc, hv⟩
  have hAc_le2 : ∀ c ∈ R, (g.ctx.A c).card ≤ 2 := fun c hc =>
    (card_le_card (hAc_sub c hc)).trans (by rw [card_pair hv12])
  have hHL := g.Light_Heavy_card
  -- Rule out `Light.card = 2`
  have hne2 : False := by
    obtain ⟨hm0, hw0_9, hH2⟩ := g.heavy_profile_of_Light2 hL2
    -- Step 1: Every `c ∈ R` with `c ≠ 0` has `A c = {v₁, v₂}` and every `v ∈ {v₁, v₂}` is in `B_c` with `b = 1`
    have hR_H2_props : ∀ c ∈ R, c ≠ 0 →
        g.ctx.A c = {v₁, v₂} ∧
        ∀ v ∈ ({v₁, v₂} : Block13),
          g.ctx.avail v c ≤ g.ctx.degR R v ∧
          g.ctx.degR R v + 2 ≤ g.ctx.need v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ∧
          (∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL) := fun c hcR hc0 => by
      have ⟨_, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
      obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
      have hb_le1 : b ≤ 1 := by have := hAc_le2 c hcR; omega
      have hb_ne0 : b ≠ 0 := fun hb0 => by
        rw [hb0] at hb_ge hb_lt
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
        have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
        have hdl := g.degR_add_light_le hR_heavy (b := 0) (by omega) hb_lt hvA hvb
        rw [hL2] at hdl
        exact g.no_tight_w8_L2 (g.ctx.hAsub c hvA) (hR_heavy c hcR) hwc8 (g.ctx.not_mem_S_of_mem_A hvA) (by omega)
      have hb1 : b = 1 := by omega
      have hAc_eq : g.ctx.A c = {v₁, v₂} := eq_of_subset_of_card_le (hAc_sub c hcR) (by rw [card_pair hv12]; omega)
      have hAc_card2 : (g.ctx.A c).card = 2 := by rw [hAc_eq, card_pair hv12]
      rw [hb1] at hb_ge
      have hBeq : ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1) = g.ctx.A c :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [hAc_card2]; exact hb_ge)
      refine ⟨hAc_eq, fun v hv => ?_⟩
      have hvA : v ∈ g.ctx.A c := hAc_eq.symm ▸ hv
      have hvm : v ∈ (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1 := hBeq.symm ▸ hvA
      have hvb : g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1 := (mem_filter.mp hvm).2
      have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hvA hvb
      rw [hL2] at hdl
      exact ⟨by omega, hdl, fun cL hcL hvSL =>
        g.ctx.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hvA hvb (mem_filter.mp hcL).2 hvSL⟩
    -- Pick `c ∈ R` with `c ≠ 0`
    have hex_c : (R.erase 0).Nonempty := card_pos.mp (by
      by_cases h0R : (0 : Fin 6) ∈ R
      · rw [card_erase_of_mem h0R]; omega
      · rw [erase_eq_of_notMem h0R]; omega)
    obtain ⟨c, hc_er⟩ := hex_c
    have hc0 := (mem_erase.mp hc_er).1; have hcR := (mem_erase.mp hc_er).2
    have ⟨hmc, hwc8, hcapc⟩ := hH2 c (hR_subH hcR) hc0
    have ⟨hAc_eq, hB_all⟩ := hR_H2_props c hcR hc0
    have hv1_in : v₁ ∈ ({v₁, v₂} : Block13) := mem_insert_self v₁ {v₂}
    have hv2_in : v₂ ∈ ({v₁, v₂} : Block13) := mem_insert_of_mem (mem_singleton_self v₂)
    have hv1A : v₁ ∈ g.ctx.A c := hAc_eq.symm ▸ hv1_in
    have hv2A : v₂ ∈ g.ctx.A c := hAc_eq.symm ▸ hv2_in
    have hv1P := g.ctx.hAsub c hv1A; have hv2P := g.ctx.hAsub c hv2A
    have ⟨hav1_le, hdl1, hLuse1⟩ := hB_all v₁ hv1_in
    have ⟨hav2_le, hdl2, hLuse2⟩ := hB_all v₂ hv2_in
    -- Helper: if `v₂ ∈ A c'` for some `c' ∉ R`, `c' ∈ Heavy`, then `no_tight_w8_L2` kills `v₂`!
    have hv2_not_out : ∀ c' ∈ g.ctx.Heavy, c' ∉ R → v₂ ∉ g.ctx.A c' := fun c' hc'H hc'notR hv2Ac' => by
      have hdisj1 : Disjoint (R.filter fun x => v₂ ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => v₂ ∉ g.ctx.S cL) :=
        disjoint_left.mpr fun x h1 h2 => by
          have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      have hc'notU : c' ∉ (R.filter fun x => v₂ ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v₂ ∉ g.ctx.S cL) := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact hc'notR (mem_filter.mp h1).1
        · have := (mem_filter.mp hc'H).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      have hsub : insert c' ((R.filter fun x => v₂ ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v₂ ∉ g.ctx.S cL)) ⊆
          univ.filter fun x => v₂ ∈ g.ctx.A x := insert_subset (mem_filter.mpr ⟨mem_univ _, hv2Ac'⟩)
        (union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse2 cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
      have hle := card_le_card hsub
      rw [card_insert_of_notMem hc'notU, card_union_of_disjoint hdisj1] at hle
      have hdeg := g.ctx.hAdeg v₂ hv2P; change (univ.filter fun x : Fin 6 => v₂ ∈ g.ctx.A x).card = g.ctx.need v₂ at hdeg
      rw [hdeg] at hle
      have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v₂ ∈ g.ctx.S cL)
      change g.ctx.degR R v₂ + _ + 1 ≤ _ at hle
      exact g.no_tight_w8_L2 hv2P (hR_heavy c hcR) hwc8 (g.ctx.not_mem_S_of_mem_A hv2A) (by omega)
    have h0H : (0 : Fin 6) ∈ g.ctx.Heavy := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have hH2_card : (g.ctx.Heavy.erase 0).card = 3 := by rw [card_erase_of_mem h0H]; omega
    have hinS1_le : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card ≤ g.ctx.d4 v₁ + g.ctx.d3 v₁ := by
      rw [← g.ctx.inS_card v₁]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
    have hv1_notSc := g.ctx.not_mem_S_of_mem_A hv1A
    have hav1_sub := g.ctx.avail_ge_sub v₁ c hv1_notSc
    have hP4 := g.ctx.P_card_le4
    -- Case split on `d2 v₁ ∈ {12, 10, 9, 8}`
    rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
    · have hvs := g.ctx.hs00 v₁ hv1P h12
      dsimp only [Ctx6.need] at hdl1; rw [if_pos hvs, h12] at hdl1; omega
    · -- `d2 v₁ = 10`
      by_cases hL0 : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 0
      · have hdeg1_eq2 : g.ctx.degR R v₁ = 2 := by dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
        have hav1_eq2 : g.ctx.avail v₁ c = 2 := by omega
        have hneed1_4 : g.ctx.need v₁ = 4 := by dsimp only [Ctx6.need] at hdl1 ⊢; split_ifs at hdl1 ⊢ <;> omega
        -- `v₁` uses ONLY `R` (2 colors) and `Light` (2 colors), so `v₁ ∉ A c'` for all `c' ∈ Heavy \ R`
        have hex_c2 : ((R.filter fun x => v₁ ∈ g.ctx.A x).erase c).Nonempty := card_pos.mp (by
          rw [card_erase_of_mem (mem_filter.mpr ⟨hcR, hv1A⟩)]; change g.ctx.degR R v₁ - 1 > 0; omega)
        obtain ⟨c₂, hc2f⟩ := hex_c2
        have hc2_ne := (mem_erase.mp hc2f).1
        have hc2R := (mem_filter.mp (mem_erase.mp hc2f).2).1
        have hv1A2 := (mem_filter.mp (mem_erase.mp hc2f).2).2
        by_cases hc2_0 : c₂ = 0
        · -- `v₁ ∈ A 0` and `v₁ ∈ A c`, so `v₁` uses ONLY `c` in `Heavy.erase 0`, and `inS_card = 1`, so `∃ c' ∈ H2` outside `A, S`
          have hA_inH2 : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x) = {c} := by
            have hdisj : Disjoint (R.filter fun x => v₁ ∈ g.ctx.A x) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
              have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp h2).2; omega
            have hAeq : univ.filter (fun x : Fin 6 => v₁ ∈ g.ctx.A x) =
                (R.filter fun x => v₁ ∈ g.ctx.A x) ∪ g.ctx.Light := by
              refine eq_of_subset_of_card_le ?_ ?_ |>.symm
              · exact union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse1 cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun c => v₁ ∈ g.ctx.S c)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
              · have hdeg := g.ctx.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.A x).card = g.ctx.need v₁ at hdeg
                rw [hdeg, hneed1_4, card_union_of_disjoint hdisj, hL2]; change _ ≤ g.ctx.degR R v₁ + 2; omega
            have hReq2 : R.filter (fun x => v₁ ∈ g.ctx.A x) = {c, c₂} := by
              refine eq_of_subset_of_card_le ?_ ?_ |>.symm
              · intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
              · rw [card_pair hc2_ne.symm]; change g.ctx.degR R v₁ ≤ 2; omega
            ext x; simp only [mem_filter, mem_erase, mem_singleton]
            constructor
            · rintro ⟨⟨hx0, hxH⟩, hv1Ax⟩
              have hm : x ∈ (R.filter fun y => v₁ ∈ g.ctx.A y) ∪ g.ctx.Light := hAeq ▸ mem_filter.mpr ⟨mem_univ _, hv1Ax⟩
              rcases mem_union.mp hm with hR' | hL'
              · rw [hReq2] at hR'; simp only [mem_insert, mem_singleton] at hR'
                rcases hR' with rfl | rfl
                · rfl
                · exact absurd hc2_0 hx0
              · have := hxH.2; have := (mem_filter.mp hL').2; omega
            · rintro rfl; exact ⟨⟨hc0, mem_filter.mp (hR_subH hcR)⟩, hv1A⟩
          have hSinH2 : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.S x).card ≤ 1 := by
            have := g.ctx.inS_card v₁
            calc _ ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.S x).card :=
                  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
              _ = 1 := by omega
          have hex' : ((g.ctx.Heavy.erase 0) \ (((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x) ∪
              ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.S x))).Nonempty := by
            apply card_pos.mp
            have hsub : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x) ∪
                ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.S x) ⊆ g.ctx.Heavy.erase 0 :=
              union_subset (filter_subset _ _) (filter_subset _ _)
            have hle : (((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x) ∪
                ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.S x)).card ≤ 2 :=
              (card_union_le _ _).trans (by rw [hA_inH2, card_singleton]; omega)
            rw [card_sdiff_of_subset hsub]; omega
          obtain ⟨c', hc's⟩ := hex'
          have hc'er := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
          have hv1notA' : v₁ ∉ g.ctx.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'er, h⟩))
          have hv1notS' : v₁ ∉ g.ctx.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'er, h⟩))
          have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1
          have hne_cc' : c ≠ c' := fun h => hv1notA' (h ▸ hv1A)
          have hadd := g.ctx.avail_add_avail v₁ hne_cc' hv1_notSc hv1notS'
          rw [hmc, hm', h10, hav1_eq2] at hadd
          have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hv1notA').trans (by omega)
          have hsw := g.swap_nat hv1P hv1A (by omega) hv1notA' (by omega)
          rw [hAc_eq, card_pair hv12, hav1_eq2] at hsw; omega
        · -- `c₂ ≠ 0`: both `c, c₂ ∈ R ∩ H2`, so `avail_add_avail v₁ c c₂` gives `4 ≤ avail v₁ c₂`, contradicting `avail v₁ c₂ ≤ 2`!
          have ⟨hm2, _, _⟩ := hH2 c₂ (hR_subH hc2R) hc2_0
          have ⟨_, hB2⟩ := hR_H2_props c₂ hc2R hc2_0
          have hav2_le2 := (hB2 v₁ hv1_in).1
          have hadd := g.ctx.avail_add_avail v₁ hc2_ne.symm hv1_notSc (g.ctx.not_mem_S_of_mem_A hv1A2)
          rw [hmc, hm2, h10, hav1_eq2] at hadd; omega
      · have hav4 : 4 ≤ g.ctx.avail v₁ c := by
          have hwc6 := hR_heavy c hcR
          by_cases hw6e : g.ctx.w c = 6
          · omega
          · have hb := g.avail_ge_w3_multi h4 (by omega) hv1_notSc; split_ifs at hb <;> omega
        dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
    · -- `d2 v₁ = 9`
      have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hv1P (by omega) hwc8 hv1_notSc
      have hdeg1_2 : g.ctx.degR R v₁ = 2 := by dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
      have hav1_2 : g.ctx.avail v₁ c = 2 := by omega
      have h1L : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 1 := by
        dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
      have hneed1_3 : g.ctx.need v₁ = 3 := by dsimp only [Ctx6.need] at hdl1 ⊢; split_ifs at hdl1 ⊢ <;> omega
      -- `v₁` uses 1 light color (`Light \ inS`), so at most 2 heavy colors in `A⁻¹ v₁`; pick `c' ∈ Heavy.erase 0` with `v₁ ∉ A c'`
      have hAinH2 : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x).card ≤ 2 := by
        have hdisj : Disjoint ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x)
            (g.ctx.Light.filter fun cL => v₁ ∉ g.ctx.S cL) := disjoint_left.mpr fun x h1 h2 => by
          have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
          have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
        have hsub : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x) ∪
            (g.ctx.Light.filter fun cL => v₁ ∉ g.ctx.S cL) ⊆ univ.filter fun x => v₁ ∈ g.ctx.A x :=
          union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse1 cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
        have hle := card_le_card hsub
        have hdeg := g.ctx.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.A x).card = g.ctx.need v₁ at hdeg
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v₁ ∈ g.ctx.S cL)
        rw [card_union_of_disjoint hdisj, hdeg, hneed1_3] at hle; omega
      have hex' : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∉ g.ctx.A x).Nonempty := by
        apply card_pos.mp
        have := card_filter_add_card_filter_not (s := g.ctx.Heavy.erase 0) (p := fun x => v₁ ∈ g.ctx.A x); omega
      obtain ⟨c', hc'f⟩ := hex'
      have hc'er := (mem_filter.mp hc'f).1; have hv1notA' := (mem_filter.mp hc'f).2
      have hv1notS' : v₁ ∉ g.ctx.S c' := fun hv1S' => by
        obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card)
        have hne' : cL ≠ c' := fun h => by
          have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this
          have := (mem_filter.mp (mem_erase.mp hc'er).2).2; omega
        have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.S x).card := by
          calc 2 = ({cL, c'} : Finset (Fin 6)).card := (card_pair hne').symm
            _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, hv1S'⟩
        have := g.ctx.inS_card v₁; omega
      have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1
      have hne_cc' : c ≠ c' := fun h => hv1notA' (h ▸ hv1A)
      have hadd := g.ctx.avail_add_avail v₁ hne_cc' hv1_notSc hv1notS'
      rw [hmc, hm', h9, hav1_2] at hadd
      have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hv1notA').trans (by omega)
      have hsw := g.swap_nat hv1P hv1A (by omega) hv1notA' (by omega)
      rw [hAc_eq, card_pair hv12, hav1_2] at hsw
      have ⟨_, hAc'_eq⟩ := g.Ac_eq_erase_of_card3 hv1P hv1notA' (by omega)
      have hc'notR : c' ∉ R := fun hR => by have := hAc_le2 c' hR; omega
      exact hv2_not_out c' (mem_erase.mp hc'er).2 hc'notR (hAc'_eq.symm ▸ mem_erase.mpr ⟨hv12.symm, hv2P⟩)
    · -- `d2 v₁ = 8`
      have hdeg1_pos := g.ctx.degR_pos_of_mem_A hcR hv1A
      have hL_pos : 1 ≤ (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card := by
        dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
      by_cases hL1' : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 1
      · have hdeg1_1 : g.ctx.degR R v₁ = 1 := by dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
        have hav1_1 : g.ctx.avail v₁ c = 1 := by have : 1 ≤ g.ctx.avail v₁ c := g.ctx.hAval c v₁ hv1A; omega
        have hneed1_2 : g.ctx.need v₁ = 2 := by dsimp only [Ctx6.need] at hdl1 ⊢; split_ifs at hdl1 ⊢ <;> omega
        -- `v₁` uses `c` and the other light color, so `v₁ ∉ A c'` for all `c' ∈ (Heavy.erase 0).erase c` (2 colors)
        have hnotA_other : ∀ c' ∈ (g.ctx.Heavy.erase 0).erase c, v₁ ∉ g.ctx.A c' := fun c' hc' hv1A' => by
          have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v₁ ∉ g.ctx.S cL) :=
            disjoint_left.mpr fun x h1 h2 => by
              have hcLw := (mem_filter.mp (mem_filter.mp h2).1).2
              simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl
              · have := hR_heavy x hcR; omega
              · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc').2).2).2; omega
          have hsub : ({c, c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v₁ ∉ g.ctx.S cL) ⊆
              univ.filter fun x => v₁ ∈ g.ctx.A x := union_subset
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
            (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse1 cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
          have hle := card_le_card hsub
          have hdeg := g.ctx.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.A x).card = g.ctx.need v₁ at hdeg
          have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v₁ ∈ g.ctx.S cL)
          rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hdeg, hneed1_2] at hle; omega
        have hSinH : (((g.ctx.Heavy.erase 0).erase c).filter fun x => v₁ ∈ g.ctx.S x).card ≤ 1 := by
          have hdisj : Disjoint (((g.ctx.Heavy.erase 0).erase c).filter fun x => v₁ ∈ g.ctx.S x)
              (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp h1).1).2).2).2
            have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
          have hsub : (((g.ctx.Heavy.erase 0).erase c).filter fun x => v₁ ∈ g.ctx.S x) ∪
              (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) ⊆ univ.filter fun x => v₁ ∈ g.ctx.S x :=
            union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hL1', g.ctx.inS_card v₁] at hle; omega
        have her2 : ((g.ctx.Heavy.erase 0).erase c).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hc0, hR_subH hcR⟩), hH2_card]
        have hex' : (((g.ctx.Heavy.erase 0).erase c).filter fun x => v₁ ∉ g.ctx.S x).Nonempty := by
          apply card_pos.mp
          have := card_filter_add_card_filter_not (s := (g.ctx.Heavy.erase 0).erase c) (p := fun x => v₁ ∈ g.ctx.S x); omega
        obtain ⟨c', hc'f⟩ := hex'
        have hc'er2 := (mem_filter.mp hc'f).1; have hv1notS' := (mem_filter.mp hc'f).2
        have hc'er := (mem_erase.mp hc'er2).2
        have hv1notA' := hnotA_other c' hc'er2
        have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1
        have hadd := g.ctx.avail_add_avail v₁ (mem_erase.mp hc'er2).1.symm hv1_notSc hv1notS'
        rw [hmc, hm', h8, hav1_1] at hadd
        have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hv1notA').trans (by omega)
        have hsw := g.swap_nat hv1P hv1A (by omega) hv1notA' (by omega)
        rw [hAc_eq, card_pair hv12, hav1_1] at hsw; omega
      · -- `|Light ∩ inS v₁| = 2`: both light colors have `w = 3`, so `w c = 6`, and any `c' ∈ H2` with `v₁ ∉ A c'` has `w c' ≥ 7`
        have h2L : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 2 := by omega
        have hav2 := g.avail_ge2_of_d2_8_two_light hv1P h8 (by omega) hwc8 hv1_notSc
        have hdeg1_2 : g.ctx.degR R v₁ = 2 := by dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
        have hav1_2 : g.ctx.avail v₁ c = 2 := by omega
        have hneed1_2 : g.ctx.need v₁ = 2 := by dsimp only [Ctx6.need] at hdl1 ⊢; split_ifs at hdl1 ⊢ <;> omega
        have hwc_6 : g.ctx.w c = 6 := by
          by_contra hne6
          have hb := g.avail_ge_w3_multi h4 (by omega) hv1_notSc; rw [h2L] at hb; split_ifs at hb <;> omega
        -- Both light colors have `w = 3` (since `Light.card = 2` and `Light.filter (v₁ ∈ S ·)` has card 2)
        have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
          have hLeq : g.ctx.Light.filter (fun x => v₁ ∈ g.ctx.S x) = g.ctx.Light :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hv1SL := (mem_filter.mp (hLeq.symm ▸ hcL)).2
          exact g.ctx.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp hcL).2 hv1SL
        -- Pick `c' ∈ Heavy.erase 0` with `v₁ ∉ A c'` (since `need v₁ = 2 < 3 = |H2|`)
        have hAinH2 : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∈ g.ctx.A x).card ≤ 2 := by
          have hdeg := g.ctx.hAdeg v₁ hv1P; change (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.A x).card = g.ctx.need v₁ at hdeg
          rw [← hneed1_2, ← hdeg]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
        have hex' : ((g.ctx.Heavy.erase 0).filter fun x => v₁ ∉ g.ctx.A x).Nonempty := by
          apply card_pos.mp
          have := card_filter_add_card_filter_not (s := g.ctx.Heavy.erase 0) (p := fun x => v₁ ∈ g.ctx.A x); omega
        obtain ⟨c', hc'f⟩ := hex'
        have hc'er := (mem_filter.mp hc'f).1; have hv1notA' := (mem_filter.mp hc'f).2
        have hv1notS' : v₁ ∉ g.ctx.S c' := fun hv1S' => by
          have hdisj : Disjoint ({c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) :=
            disjoint_singleton_left.mpr fun h => by
              have := (mem_filter.mp (mem_erase.mp hc'er).2).2; have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : ({c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) ⊆
              univ.filter fun x => v₁ ∈ g.ctx.S x := union_subset
            (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hv1S'⟩)
            (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_singleton, h2L, g.ctx.inS_card v₁] at hle; omega
        -- `w c' ≥ 7` (cannot have two `w = 6` colors in `H2` when both light colors have `w = 3` and `w 0 ≤ 11`)
        have hwc'_ge7 : 7 ≤ g.ctx.w c' := by
          by_contra hlt
          have hwc'_6 : g.ctx.w c' = 6 := by have := (mem_filter.mp (mem_erase.mp hc'er).2).2; omega
          have hne_cc' : c' ≠ c := fun h => hv1notA' (h ▸ hv1A)
          have hw0_11 : g.ctx.w 0 ≤ 11 := by
            have := g.ctx.hw_eq 0; have := g.ctx.ha_le2 0; dsimp only [Ctx6.m] at hm0; omega
          have hdisjHL : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have huHL : g.ctx.Heavy ∪ g.ctx.Light = univ := by
            ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.ctx.w_ne5 x; omega
          have hsum_w := g.ctx.sum_w; rw [← huHL, sum_union hdisjHL] at hsum_w
          have hsumL : ∑ cL ∈ g.ctx.Light, g.ctx.w cL = 6 := by
            calc _ = ∑ _cL ∈ g.ctx.Light, 3 := sum_congr rfl hLw3
              _ = 6 := by simp [hL2]
          have hadd0 := add_sum_erase g.ctx.Heavy g.ctx.w h0H
          have haddc := add_sum_erase (g.ctx.Heavy.erase 0) g.ctx.w (mem_erase.mpr ⟨hc0, hR_subH hcR⟩)
          have hc'_in : c' ∈ (g.ctx.Heavy.erase 0).erase c := mem_erase.mpr ⟨hne_cc', hc'er⟩
          have haddc' := add_sum_erase ((g.ctx.Heavy.erase 0).erase c) g.ctx.w hc'_in
          have hrem1 : (((g.ctx.Heavy.erase 0).erase c).erase c').card = 1 := by
            rw [card_erase_of_mem hc'_in, card_erase_of_mem (mem_erase.mpr ⟨hc0, hR_subH hcR⟩), hH2_card]
          have hrem_le8 : ∑ x ∈ ((g.ctx.Heavy.erase 0).erase c).erase c', g.ctx.w x ≤ 8 := by
            calc _ ≤ ∑ _x ∈ ((g.ctx.Heavy.erase 0).erase c).erase c', 8 :=
                  sum_le_sum fun x hx => (hH2 x (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
                    (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1).2.1
              _ = 8 := by simp [hrem1]
          omega
        have ⟨_, _, hcap'⟩ := hH2 c' (mem_erase.mp hc'er).2 (mem_erase.mp hc'er).1
        have hav3 : 3 ≤ g.ctx.avail v₁ c' := by
          have hb := g.avail_ge_w3_multi h4 hwc'_ge7 hv1notS'; rw [h2L] at hb; split_ifs at hb <;> omega
        have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hv1P hv1notA').trans (by omega)
        have hsw := g.swap_nat hv1P hv1A (by omega) hv1notA' (by omega)
        rw [hAc_eq, card_pair hv12, hav1_2] at hsw
        have ⟨_, hAc'_eq⟩ := g.Ac_eq_erase_of_card3 hv1P hv1notA' (by omega)
        have hc'notR : c' ∉ R := fun hR => by have := hAc_le2 c' hR; omega
        exact hv2_not_out c' (mem_erase.mp hc'er).2 hc'notR (hAc'_eq.symm ▸ mem_erase.mpr ⟨hv12.symm, hv2P⟩)
  exact hne2

/-- Unified `pr2_gen_ok`: `|PR R| = 2` satisfies `base_match_two_vertices` in General mode! -/
private lemma pr2_gen_ok {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.ctx.PR R = {v₁, v₂}) (hL2 : g.ctx.Light.card = 2) :
    ∃ c₀, R = {c₀} ∧ (g.ctx.S c₀).card = 11 ∧
      ∀ v ∈ g.ctx.A c₀, 1 ≤ ((g.ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (g.ctx.S c₀)).card := by
  by_cases hR1 : R.card = 1
  · obtain ⟨c₀, rfl⟩ := card_eq_one.mp hR1
    have hw11 := g.pr2_gen_partA hstuck rfl (by rw [hPR, card_pair hv12])
    exact ⟨c₀, rfl, by rw [← g.ctx.hw_def c₀, hw11], fun v hv => g.ctx.hAval c₀ v hv⟩
  · have hR2 : 2 ≤ R.card := by have := card_pos.mpr hRne; omega
    exact False.elim (g.pr2_gen_partB_L2 hR2 hstuck hv12 hPR hL2)

set_option maxHeartbeats 800000 in
/-- Helper: when `|Light| = 2`, `3 ≤ |PR R|` is impossible. -/
private lemma pr3_contra_L2 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.ctx.CanLast R c)
    (hPR3 : 3 ≤ (g.ctx.PR R).card) (hL2 : g.ctx.Light.card = 2) : False := by
  have hR_heavy := g.ctx.no_light_in_R hstuck
  have hR_subH : R ⊆ g.ctx.Heavy := fun c hc => mem_filter.mpr ⟨mem_univ c, hR_heavy c hc⟩
  obtain ⟨hm0, hw0_9, hH2⟩ := g.heavy_profile_of_Light2 hL2
  have hHL := g.Light_Heavy_card
  have h0H : (0 : Fin 6) ∈ g.ctx.Heavy := mem_filter.mpr ⟨mem_univ _, by omega⟩
  let H2 : Finset (Fin 6) := g.ctx.Heavy.erase 0
  have hH2_card : H2.card = 3 := by dsimp only [H2]; rw [card_erase_of_mem h0H]; omega
  -- Helper: number of `d2 = 9` vertices in `P` lying in a `w = 4` light color is `≤ #{cL ∈ Light : w cL = 4}`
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
      have hle1 := g.ctx.P_inter_S4_le1 (mem_filter.mp (hf1 u)).2 hw0_9
      have hsub : ({u.1, v.1} : Block13) ⊆ g.ctx.P.filter fun x => x ∈ g.ctx.S (f u) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_filter.mp u.2).1, hf2 u⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp v.2).1, heq ▸ hf2 v⟩
      have := (card_pair hne1).symm.trans_le (card_le_card hsub); omega
    calc V9.card = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := card_le_card fun cL hcL => by obtain ⟨v, _, rfl⟩ := mem_image.mp hcL; exact hf1 v
  -- Helper: cannot have two distinct `w = 6` colors in `H2` when both light colors have `w = 3`
  have hno_two_w6 : (∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3) →
      ∀ c₁ ∈ H2, ∀ c₂ ∈ H2, c₁ ≠ c₂ → g.ctx.w c₁ = 6 → 7 ≤ g.ctx.w c₂ := fun hLw3 c₁ hc1 c₂ hc2 hne hw1_6 => by
    by_contra hlt
    have hw2_6 : g.ctx.w c₂ = 6 := by have := (mem_filter.mp (mem_erase.mp hc2).2).2; omega
    have hw0_11 : g.ctx.w 0 ≤ 11 := by
      have := g.ctx.hw_eq 0; have := g.ctx.ha_le2 0; dsimp only [Ctx6.m] at hm0; omega
    have hdisjHL : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have huHL : g.ctx.Heavy ∪ g.ctx.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.ctx.w_ne5 x; omega
    have hsum_w := g.ctx.sum_w; rw [← huHL, sum_union hdisjHL] at hsum_w
    have hsumL : ∑ cL ∈ g.ctx.Light, g.ctx.w cL = 6 := by
      calc _ = ∑ _cL ∈ g.ctx.Light, 3 := sum_congr rfl hLw3
        _ = 6 := by simp [hL2]
    have hadd0 := add_sum_erase g.ctx.Heavy g.ctx.w h0H
    change g.ctx.w 0 + ∑ x ∈ H2, g.ctx.w x = ∑ x ∈ g.ctx.Heavy, g.ctx.w x at hadd0
    have hadd1 := add_sum_erase H2 g.ctx.w hc1
    have hc2_er : c₂ ∈ H2.erase c₁ := mem_erase.mpr ⟨hne.symm, hc2⟩
    have hadd2 := add_sum_erase (H2.erase c₁) g.ctx.w hc2_er
    have hrem1 : ((H2.erase c₁).erase c₂).card = 1 := by
      rw [card_erase_of_mem hc2_er, card_erase_of_mem hc1, hH2_card]
    have hrem_le8 : ∑ x ∈ (H2.erase c₁).erase c₂, g.ctx.w x ≤ 8 := by
      calc _ ≤ ∑ _x ∈ (H2.erase c₁).erase c₂, 8 :=
            sum_le_sum fun x hx => (hH2 x (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
              (mem_erase.mp (mem_erase.mp (mem_erase.mp hx).2).2).1).2.1
        _ = 8 := by simp [hrem1]
    omega
  -- Helper: `∃ c3 ∈ H2, w c3 ≤ 7` (since `w 0 ≥ 9`, `w 4 + w 5 ≥ 6`, `w 1 + w 2 + w 3 ≤ 23`)
  have hex_H2_le7 : ∃ c3 ∈ H2, g.ctx.w c3 ≤ 7 := by
    by_contra hall; push Not at hall
    have hdisjHL : Disjoint g.ctx.Heavy g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have huHL : g.ctx.Heavy ∪ g.ctx.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.ctx.w_ne5 x; omega
    have hsum_w := g.ctx.sum_w; rw [← huHL, sum_union hdisjHL] at hsum_w
    have hL6 : 6 ≤ ∑ cL ∈ g.ctx.Light, g.ctx.w cL := by
      calc 6 = ∑ _cL ∈ g.ctx.Light, 3 := by simp [hL2]
        _ ≤ _ := sum_le_sum fun cL _ => g.ctx.hw_ge3 cL
    have hH2_24 : 24 ≤ ∑ x ∈ H2, g.ctx.w x := by
      calc 24 = ∑ _x ∈ H2, 8 := by simp [hH2_card]
        _ ≤ _ := sum_le_sum fun x hx => by have := hall x hx; omega
    have hadd0 := add_sum_erase g.ctx.Heavy g.ctx.w h0H
    change g.ctx.w 0 + ∑ x ∈ H2, g.ctx.w x = ∑ x ∈ g.ctx.Heavy, g.ctx.w x at hadd0
    omega
  -- Helper: for any `c ∈ R ∩ H2`, `b = 0` is impossible (by `no_tight_w8_L2`)!
  have hH2_no_b0 : ∀ c ∈ R, c ≠ 0 → ∀ v ∈ g.ctx.A c,
      ¬ (g.ctx.avail v c + 1 ≤ g.ctx.degR R v) := fun c hcR hc0 v hvA hlt => by
    have ⟨_, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
    have hpos : 0 < (g.ctx.A c).card := card_pos.mpr ⟨v, hvA⟩
    have hdl := g.degR_add_light_le hR_heavy (b := 0) (by omega) hpos hvA (by omega)
    rw [hL2] at hdl
    exact g.no_tight_w8_L2 (g.ctx.hAsub c hvA) (hR_heavy c hcR) hwc8 (g.ctx.not_mem_S_of_mem_A hvA) (by omega)
  -- Helper: `b = 1` on `c ∈ R ∩ H2` with `3 ≤ (A c).card` is IMPOSSIBLE!
  have hH2_no_b1_of_ge3 : ∀ c ∈ R, c ≠ 0 → 3 ≤ (g.ctx.A c).card →
      ¬ (2 ≤ ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1).card) :=
    fun c hcR hc0 hAc3 hge2 => by
      have ⟨hmc, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
      let B1 := (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1
      -- Every `v ∈ B1` MUST have `d2 v = 10, v ≠ s, |Light ∩ inS v| = 0, degR R v = 2, avail v c = 2`,
      -- AND there exists `c₂ ∈ R ∩ H2` (`c₂ ≠ c`) with `v ∈ A c₂` and `4 ≤ avail v c₂`!
      have hB1_10 : ∀ v ∈ B1, g.ctx.d2 v = 10 ∧ v ≠ g.ctx.s ∧
          ∃ c₂ ∈ R, c₂ ≠ 0 ∧ c₂ ≠ c ∧ v ∈ g.ctx.A c₂ ∧ 4 ≤ g.ctx.avail v c₂ := fun v hv => by
        have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
        have hvP := g.ctx.hAsub c hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
        have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hvA hvb; rw [hL2] at hdl
        have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hvA hvb (mem_filter.mp hcL).2 hvSL
        have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
          rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
        have hav_sub := g.ctx.avail_ge_sub v c hvnotS
        have hP4 := g.ctx.P_card_le4
        -- Helper: if `∃ c' ∈ H2, v ∉ A c' ∧ v ∉ S c'`, then `d2 v - 4 ≤ 2 * avail v c`!
        have hm2_bound : ∀ c' ∈ H2, v ∉ g.ctx.A c' → v ∉ g.ctx.S c' → g.ctx.d2 v ≤ 2 * g.ctx.avail v c + 4 :=
          fun c' hc' hvnotA' hvnotS' => by
            have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc').2 (mem_erase.mp hc').1
            have hne' : c ≠ c' := fun h => hvnotA' (h ▸ hvA)
            have hadd := g.ctx.avail_add_avail v hne' hvnotS hvnotS'
            rw [hmc, hm'] at hadd
            have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
            by_cases hav0 : g.ctx.avail v c' = 0
            · omega
            · have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega)
              omega
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · have hvs := g.ctx.hs00 v hvP h12; dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h12] at hdl; omega
        · by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
          · have hdeg2 : g.ctx.degR R v = 2 := by dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
            have hav2 : g.ctx.avail v c = 2 := by omega
            have hvs : v ≠ g.ctx.s := by
              dsimp only [Ctx6.need] at hdl; split_ifs at hdl with h
              · omega
              · exact h
            have hneed4 : g.ctx.need v = 4 := by dsimp only [Ctx6.need]; rw [if_neg hvs, h10]
            -- `v` cannot have `c' ∈ H2` outside `A, S` (else `10 ≤ 4 + 4` false!)
            have hno_free : ∀ c' ∈ H2, v ∈ g.ctx.A c' ∨ v ∈ g.ctx.S c' := fun c' hc' => by
              by_contra hnot; push Not at hnot; have := hm2_bound c' hc' hnot.1 hnot.2; omega
            have hSinH2 : (H2.filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
              have := g.ctx.inS_card v
              calc _ ≤ (univ.filter fun x : Fin 6 => v ∈ g.ctx.S x).card :=
                    card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
                _ = 1 := by omega
            have hAinH2_ge2 : 2 ≤ (H2.filter fun x => v ∈ g.ctx.A x).card := by
              have hu : (H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x) = H2 := by
                ext x; simp only [mem_union, mem_filter]
                exact ⟨fun h => by rcases h with h1 | h2 <;> [exact h1.1; exact h2.1],
                       fun hx => (hno_free x hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
              have := card_union_le (H2.filter fun x => v ∈ g.ctx.A x) (H2.filter fun x => v ∈ g.ctx.S x)
              rw [hu, hH2_card] at this; omega
            -- `v` uses ONLY `R` (2 colors) and `Light` (2 colors), so `H2.filter (v ∈ A ·) ⊆ R`!
            have hAeq : univ.filter (fun x : Fin 6 => v ∈ g.ctx.A x) = (R.filter fun x => v ∈ g.ctx.A x) ∪ g.ctx.Light := by
              have hdisj : Disjoint (R.filter fun x => v ∈ g.ctx.A x) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp h2).2; omega
              refine (eq_of_subset_of_card_le ?_ ?_).symm
              · exact union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun x => v ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
              · have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
                rw [hdeg, hneed4, card_union_of_disjoint hdisj, hL2]; change _ ≤ g.ctx.degR R v + 2; omega
            have hcH2 : c ∈ H2 := mem_erase.mpr ⟨hc0, hR_subH hcR⟩
            obtain ⟨c₂, hc2f⟩ := card_pos.mp (by
              rw [card_erase_of_mem (mem_filter.mpr ⟨hcH2, hvA⟩)]; omega :
              0 < ((H2.filter fun x => v ∈ g.ctx.A x).erase c).card)
            have hc2_ne := (mem_erase.mp hc2f).1
            have hc2H2 := (mem_filter.mp (mem_erase.mp hc2f).2).1
            have hvA2 := (mem_filter.mp (mem_erase.mp hc2f).2).2
            have hc2R : c₂ ∈ R := by
              have hm : c₂ ∈ (R.filter fun x => v ∈ g.ctx.A x) ∪ g.ctx.Light := hAeq ▸ mem_filter.mpr ⟨mem_univ _, hvA2⟩
              rcases mem_union.mp hm with h1 | h2
              · exact (mem_filter.mp h1).1
              · have := (mem_filter.mp (mem_erase.mp hc2H2).2).2; have := (mem_filter.mp h2).2; omega
            have ⟨hm2, _, _⟩ := hH2 c₂ (mem_erase.mp hc2H2).2 (mem_erase.mp hc2H2).1
            have hadd := g.ctx.avail_add_avail v hc2_ne.symm hvnotS (g.ctx.not_mem_S_of_mem_A hvA2)
            rw [hmc, hm2, h10, hav2] at hadd
            exact ⟨h10, hvs, c₂, hc2R, (mem_erase.mp hc2H2).1, hc2_ne, hvA2, by omega⟩
          · have hav4 : 4 ≤ g.ctx.avail v c := by
              have h6 := hR_heavy c hcR
              by_cases hw6e : g.ctx.w c = 6
              · omega
              · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · -- `d2 v = 9`: `avail v c = 2, degR = 2, |L ∩ S| = 1`, pick `c' ∈ H2` outside `A, S` → `9 ≤ 4 + 4` false!
          have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS
          have h1L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          have hneed3 : g.ctx.need v = 3 := by dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
          have hAinH2 : (H2.filter fun x => v ∈ g.ctx.A x).card ≤ 2 := by
            have hdisj : Disjoint (H2.filter fun x => v ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
                have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
            have hsub : (H2.filter fun x => v ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
                univ.filter fun x => v ∈ g.ctx.A x := union_subset
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
            have hle := card_le_card hsub
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
            have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
            rw [card_union_of_disjoint hdisj, hdeg, hneed3] at hle; omega
          obtain ⟨c', hc'f⟩ := card_pos.mp (by
            have := card_filter_add_card_filter_not (s := H2) (p := fun x => v ∈ g.ctx.A x); omega :
            0 < (H2.filter fun x => v ∉ g.ctx.A x).card)
          have hc'H2 := (mem_filter.mp hc'f).1; have hvnotA' := (mem_filter.mp hc'f).2
          have hvnotS' : v ∉ g.ctx.S c' := fun hS' => by
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
            have hne' : cL ≠ c' := fun h => by
              have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this
              have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
            have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v ∈ g.ctx.S x).card := by
              calc 2 = ({cL, c'} : Finset (Fin 6)).card := (card_pair hne').symm
                _ ≤ _ := card_le_card fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> [exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩; exact mem_filter.mpr ⟨mem_univ _, hS'⟩]
            have := g.ctx.inS_card v; omega
          have := hm2_bound c' hc'H2 hvnotA' hvnotS'; omega
        · -- `d2 v = 8`: `|L ∩ S| ∈ {1, 2}` → both killed by `c' ∈ H2` outside `A, S`!
          have hdeg_pos := g.ctx.degR_pos_of_mem_A hcR hvA
          have hLpos : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          by_cases hL1' : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1
          · have hav1 : g.ctx.avail v c = 1 := by
              have : 1 ≤ g.ctx.avail v c := g.ctx.hAval c v hvA
              dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
            have hneed2 : g.ctx.need v = 2 := by dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
            have hA_inH2 : (H2.filter fun x => v ∈ g.ctx.A x).card ≤ 1 := by
              have hdisj : Disjoint (H2.filter fun x => v ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
                disjoint_left.mpr fun x h1 h2 => by
                  have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
                  have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
              have hsub : (H2.filter fun x => v ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
                  univ.filter fun x => v ∈ g.ctx.A x := union_subset
                (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
              have hle := card_le_card hsub
              have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
              have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
              rw [card_union_of_disjoint hdisj, hdeg, hneed2] at hle; omega
            have hSinH2 : (H2.filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
              have hdisj : Disjoint (H2.filter fun x => v ∈ g.ctx.S x) (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) :=
                disjoint_left.mpr fun x h1 h2 => by
                  have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
                  have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
              have hsub : (H2.filter fun x => v ∈ g.ctx.S x) ∪ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆
                  univ.filter fun x => v ∈ g.ctx.S x := union_subset
                (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hL1', g.ctx.inS_card v] at hle; omega
            obtain ⟨c', hc's⟩ := card_pos.mp (by
              have hsub : (H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x) ⊆ H2 :=
                union_subset (filter_subset _ _) (filter_subset _ _)
              have hle := (card_union_le (H2.filter fun x => v ∈ g.ctx.A x) (H2.filter fun x => v ∈ g.ctx.S x)).trans (by omega : _ ≤ 2)
              rw [card_sdiff_of_subset hsub]; omega :
              0 < (H2 \ ((H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x))).card)
            have hc'H2 := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
            have hvnotA' : v ∉ g.ctx.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H2, h⟩))
            have hvnotS' : v ∉ g.ctx.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H2, h⟩))
            have := hm2_bound c' hc'H2 hvnotA' hvnotS'; omega
          · have h2L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 2 := by omega
            have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 (by omega) hwc8 hvnotS
            have hneed2 : g.ctx.need v = 2 := by dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
            have hwc6 : g.ctx.w c = 6 := by
              by_contra hne6
              have h6 := hR_heavy c hcR
              have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; rw [h2L] at hb
              dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> split_ifs at hb <;> omega
            have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
              have heq : g.ctx.Light.filter (fun x => v ∈ g.ctx.S x) = g.ctx.Light :=
                eq_of_subset_of_card_le (filter_subset _ _) (by omega)
              have hm : cL ∈ g.ctx.Light.filter fun x => v ∈ g.ctx.S x := heq.symm ▸ hcL
              exact g.ctx.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp hcL).2 (mem_filter.mp hm).2
            have hAinH2 : (H2.filter fun x => v ∈ g.ctx.A x).card ≤ 2 := by
              have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
              rw [← hneed2, ← hdeg]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
            obtain ⟨c', hc'f⟩ := card_pos.mp (by
              have := card_filter_add_card_filter_not (s := H2) (p := fun x => v ∈ g.ctx.A x); omega :
              0 < (H2.filter fun x => v ∉ g.ctx.A x).card)
            have hc'H2 := (mem_filter.mp hc'f).1; have hvnotA' := (mem_filter.mp hc'f).2
            have hvnotS' : v ∉ g.ctx.S c' := fun hS' => by
              have hdisj : Disjoint ({c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) :=
                disjoint_singleton_left.mpr fun h => by
                  have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; have := (mem_filter.mp (mem_filter.mp h).1).2; omega
              have hsub : ({c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆
                  univ.filter fun x => v ∈ g.ctx.S x := union_subset
                (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hS'⟩)
                (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_singleton, h2L, g.ctx.inS_card v] at hle; omega
            have hwc'_ge7 := hno_two_w6 hLw3 c (mem_erase.mpr ⟨hc0, hR_subH hcR⟩) c' hc'H2 (fun h => hvnotA' (h ▸ hvA)) hwc6
            have ⟨_, _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
            have hav3 : 3 ≤ g.ctx.avail v c' := by
              have hb := g.avail_ge_w3_multi h4 hwc'_ge7 hvnotS'; rw [h2L] at hb; split_ifs at hb <;> omega
            have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega)
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      -- Now `B1` has `≥ 2` vertices `v₁ ≠ v₂`, BOTH `d2 = 10, ≠ s`, so `P = {v₁, v₂, s}` (`P.card = 3`)!
      change 2 ≤ B1.card at hge2
      obtain ⟨v₁, hv1B, v₂, hv2B, hv12⟩ := one_lt_card.mp (by omega : 1 < B1.card)
      have hv1P := g.ctx.hAsub c (mem_filter.mp hv1B).1; have hv2P := g.ctx.hAsub c (mem_filter.mp hv2B).1
      obtain ⟨hd1, hv1s, c₂, hc2R, hc2_0, hc2_ne, hv1A2, hav1_c2⟩ := hB1_10 v₁ hv1B
      obtain ⟨hd2, hv2s, c₃, hc3R, hc3_0, hc3_ne, hv2A3, hav2_c3⟩ := hB1_10 v₂ hv2B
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
      -- Look at `c₂ ∈ R ∩ H2`: `v₁ ∈ A c₂` has `degR R v₁ = 2` and `avail v₁ c₂ ≥ 4`, so `v₁ ∉ B_{c₂}` for ANY `b ≤ 2`!
      have hdeg1_2 : g.ctx.degR R v₁ = 2 := by
        have hv1A := (mem_filter.mp hv1B).1; have hv1b := (mem_filter.mp hv1B).2
        have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hv1A hv1b; rw [hL2] at hdl
        have hav_ge2 : 2 ≤ g.ctx.avail v₁ c := by have := g.ctx.avail_ge_sub v₁ c (g.ctx.not_mem_S_of_mem_A hv1A); omega
        have hL0 : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 0 := by
          by_contra hpos
          have hd4_0 : g.ctx.d4 v₁ = 0 := by
            rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have h6 := hR_heavy c hcR
          have hav4 : 4 ≤ g.ctx.avail v₁ c := by
            by_cases hw6e : g.ctx.w c = 6
            · have := g.ctx.avail_ge_sub v₁ c (g.ctx.not_mem_S_of_mem_A hv1A); omega
            · have hb := g.avail_ge_w3_multi hd4_0 (by omega) (g.ctx.not_mem_S_of_mem_A hv1A); split_ifs at hb <;> omega
          have hinS : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card ≤ 1 := by
            have hd43 : g.ctx.d4 v₁ + g.ctx.d3 v₁ = 1 := by
              rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
            rw [← hd43, ← g.ctx.inS_card v₁]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
          dsimp only [Ctx6.need] at hdl; rw [if_neg hv1s, hd1] at hdl; omega
        dsimp only [Ctx6.need] at hdl; rw [if_neg hv1s, hd1, hL0] at hdl; omega
      obtain ⟨b2, hb2_lt, hb2_ge⟩ := g.ctx.stuck_witness hc2R (hstuck c₂ hc2R)
      have hb2_le2 : b2 ≤ 2 := by have := (card_le_card (g.ctx.hAsub c₂)).trans (by omega : g.ctx.P.card ≤ 3); omega
      have hb2_ne0 : b2 ≠ 0 := fun h0 => by
        rw [h0] at hb2_ge
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c₂).filter fun u => g.ctx.avail u c₂ + 1 ≤ g.ctx.degR R u + 0).card)
        exact hH2_no_b0 c₂ hc2R hc2_0 u (mem_filter.mp hu).1 (by have := (mem_filter.mp hu).2; omega)
      -- Since `v₁ ∉ B_{c₂}` (as `4 + 1 ≤ 2 + b2` is false for `b2 ≤ 2`!), `B_{c₂} ⊆ {v₂, s}`!
      let Bc2 := (g.ctx.A c₂).filter fun u => g.ctx.avail u c₂ + 1 ≤ g.ctx.degR R u + b2
      have hv1_notBc2 : v₁ ∉ Bc2 := fun h => by have := (mem_filter.mp h).2; omega
      have hBc2_sub : Bc2 ⊆ {v₂, g.ctx.s} := fun u hu => by
        have huP : u ∈ g.ctx.P := g.ctx.hAsub c₂ (mem_filter.mp hu).1
        rw [hP_eq] at huP; simp only [mem_insert, mem_singleton] at huP ⊢
        rcases huP with rfl | rfl | rfl
        · exact absurd hu hv1_notBc2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hBc2_le2 : Bc2.card ≤ 2 := (card_le_card hBc2_sub).trans (by rw [card_pair hv2s])
      have hb2_eq1 : b2 = 1 := by change b2 + 1 ≤ Bc2.card at hb2_ge; omega
      have hBc2_eq : Bc2 = {v₂, g.ctx.s} := eq_of_subset_of_card_le hBc2_sub (by
        rw [card_pair hv2s]; change b2 + 1 ≤ Bc2.card at hb2_ge; omega)
      -- Hence `v₂ ∈ B_{c₂}` (and `s ∈ B_{c₂}` with `b2 = 1`!):
      -- Wait: `s ∈ B_{c₂}` with `b2 = 1` and `10 ≤ d2 s` (by `hsmax`)!
      have hsBc2 : g.ctx.s ∈ Bc2 := hBc2_eq.symm ▸ mem_insert_of_mem (mem_singleton_self g.ctx.s)
      have hsA2 := (mem_filter.mp hsBc2).1; have hsb2 := (mem_filter.mp hsBc2).2
      rw [hb2_eq1] at hsb2
      have hdl_s := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hsA2 hsb2; rw [hL2] at hdl_s
      have hs_ge10 : 10 ≤ g.ctx.d2 g.ctx.s := hd1 ▸ g.hsmax v₁ hv1P
      have ⟨hm2, hw2_8, _⟩ := hH2 c₂ (hR_subH hc2R) hc2_0
      have hs_notS2 := g.ctx.not_mem_S_of_mem_A hsA2
      have havs_sub := g.ctx.avail_ge_sub g.ctx.s c₂ hs_notS2
      rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
      · have hL0 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 0 := by
          have := g.ctx.inS_card g.ctx.s
          have hle : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
            card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
          omega
        dsimp only [Ctx6.need] at hdl_s; rw [if_pos rfl, h12, hL0] at hdl_s; omega
      · -- `d2 s = 10`: `need s = 3`! If `|L ∩ S| = 0`, `degR R s ≤ 1`, contradicting `avail s c₂ ≥ 2`!
        -- If `|L ∩ S| = 1`, `avail s c₂ ≥ 4`, contradicting `degR R s ≤ 2`!
        by_cases hLs0 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 0
        · dsimp only [Ctx6.need] at hdl_s; rw [if_pos rfl, h10, hLs0] at hdl_s; omega
        · have hav4 : 4 ≤ g.ctx.avail g.ctx.s c₂ := by
            have h6 := hR_heavy c₂ hc2R
            by_cases hw6e : g.ctx.w c₂ = 6
            · omega
            · have hb := g.avail_ge_w3_multi h4 (by omega) hs_notS2; split_ifs at hb <;> omega
          have hLs1 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card ≤ 1 := by
            have := g.ctx.inS_card g.ctx.s
            calc _ ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
                  card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
              _ = 1 := by omega
          dsimp only [Ctx6.need] at hdl_s; rw [if_pos rfl, h10] at hdl_s; omega
      · omega
      · omega
  -- Step 1: No `c ∈ R ∩ H2` has `b = 2` (and hence no `c ∈ R ∩ H2` has `(A c).card = 3`!)
  have hH2_no_b2 : ∀ c ∈ R, c ≠ 0 → 3 ≤ (g.ctx.A c).card →
      ¬ (3 ≤ ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 2).card) :=
    fun c hcR hc0 hAc3 hge3 => by
      have ⟨hmc, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
      let B2 := (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 2
      have hP4_le := g.ctx.P_card_le4
      -- Helper: `s ∉ B2`! (Kills BOTH `d2 s = 12` and `d2 s ≤ 10`!)
      have hs_notB2 : g.ctx.s ∉ B2 := fun hsB => by
        have hsA := (mem_filter.mp hsB).1; have hsb := (mem_filter.mp hsB).2
        have hsnotS := g.ctx.not_mem_S_of_mem_A hsA
        have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hsA hsb; rw [hL2] at hdl
        have hLuse : ∀ cL ∈ g.ctx.Light, g.ctx.s ∉ g.ctx.S cL → g.ctx.s ∈ g.ctx.A cL := fun cL hcL hsSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hsA hsb (mem_filter.mp hcL).2 hsSL
        have hinS_le : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card ≤ g.ctx.d4 g.ctx.s + g.ctx.d3 g.ctx.s := by
          rw [← g.ctx.inS_card g.ctx.s]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
        have hav_sub := g.ctx.avail_ge_sub g.ctx.s c hsnotS
        have hm2_s : ∀ c' ∈ H2, g.ctx.s ∉ g.ctx.A c' → g.ctx.s ∉ g.ctx.S c' → g.ctx.d2 g.ctx.s ≤ 2 * g.ctx.avail g.ctx.s c + 4 :=
          fun c' hc' hsnotA' hsnotS' => by
            have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc').2 (mem_erase.mp hc').1
            have hne' : c ≠ c' := fun h => hsnotA' (h ▸ hsA)
            have hadd := g.ctx.avail_add_avail g.ctx.s hne' hsnotS hsnotS'
            rw [hmc, hm'] at hadd
            have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsnotA').trans (by omega)
            by_cases hav0 : g.ctx.avail g.ctx.s c' = 0
            · omega
            · have hsw := g.swap_nat g.ctx.hsP hsA (by omega) hsnotA' (by omega); omega
        rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · -- `d2 s = 12`: `avail s c = 4, degR R s = 3`, pick `c3 ∈ H2` with `w c3 ≤ 7` → `avail s c3 ≥ 5`!
          have hdeg3 : g.ctx.degR R g.ctx.s = 3 := by dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h12] at hdl; omega
          have hav4 : g.ctx.avail g.ctx.s c = 4 := by omega
          obtain ⟨c3, hc3H2, hw3_7⟩ := hex_H2_le7
          have hsnotS3 : g.ctx.s ∉ g.ctx.S c3 := fun hS3 => by
            have h1 : 1 ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
              card_pos.mpr ⟨c3, mem_filter.mpr ⟨mem_univ _, hS3⟩⟩
            have := g.ctx.inS_card g.ctx.s; omega
          have hav3_5 : 5 ≤ g.ctx.avail g.ctx.s c3 := by have := g.ctx.avail_ge_sub g.ctx.s c3 hsnotS3; omega
          by_cases hsA3 : g.ctx.s ∈ g.ctx.A c3
          · -- `s ∈ A c3`: since `s` uses 3 heavy colors total and `degR R s = 3`, `c3 ∈ R`!
            have hc3R : c3 ∈ R := by
              by_contra hnotR
              have hdisj : Disjoint (R.filter fun x => g.ctx.s ∈ g.ctx.A x) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp h2).2; omega
              have hc3notU : c3 ∉ (R.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ g.ctx.Light := fun h => by
                rcases mem_union.mp h with h1 | h2
                · exact hnotR (mem_filter.mp h1).1
                · have := (mem_filter.mp (mem_erase.mp hc3H2).2).2; have := (mem_filter.mp h2).2; omega
              have hsub : insert c3 ((R.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ g.ctx.Light) ⊆
                  univ.filter fun x => g.ctx.s ∈ g.ctx.A x := insert_subset (mem_filter.mpr ⟨mem_univ _, hsA3⟩)
                (union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun x => g.ctx.s ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩))
              have hle := card_le_card hsub
              have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP
              change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
              rw [card_insert_of_notMem hc3notU, card_union_of_disjoint hdisj, hL2, hdeg] at hle
              change g.ctx.degR R g.ctx.s + 2 + 1 ≤ _ at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, h12] at hle; omega
            -- `s ∉ B_{c3}` for any `b ≤ 2`, AND `P.card = 3` (since `d2 s = 12` rules out `P.card = 4` by `P4_profile`)!
            have hP_ne4 : g.ctx.P.card ≠ 4 := fun hP4 => (g.ctx.P4_profile hP4).2.2.1 g.ctx.s g.ctx.hsP h12
            have hP_le3 : g.ctx.P.card ≤ 3 := by omega
            have hAc3_le3 : (g.ctx.A c3).card ≤ 3 := (card_le_card (g.ctx.hAsub c3)).trans hP_le3
            obtain ⟨b3, hb3_lt, hb3_ge⟩ := g.ctx.stuck_witness hc3R (hstuck c3 hc3R)
            have hb3_ne0 : b3 ≠ 0 := fun h0 => by
              rw [h0] at hb3_ge
              obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c3).filter fun u => g.ctx.avail u c3 + 1 ≤ g.ctx.degR R u + 0).card)
              exact hH2_no_b0 c3 hc3R (mem_erase.mp hc3H2).1 u (mem_filter.mp hu).1 (by have := (mem_filter.mp hu).2; omega)
            have hs_notB3 : g.ctx.s ∉ (g.ctx.A c3).filter fun u => g.ctx.avail u c3 + 1 ≤ g.ctx.degR R u + b3 := fun h => by
              have := (mem_filter.mp h).2; omega
            have hB3_le : ((g.ctx.A c3).filter fun u => g.ctx.avail u c3 + 1 ≤ g.ctx.degR R u + b3).card ≤ (g.ctx.A c3).card - 1 := by
              have hsub : ((g.ctx.A c3).filter fun u => g.ctx.avail u c3 + 1 ≤ g.ctx.degR R u + b3) ⊆ (g.ctx.A c3).erase g.ctx.s :=
                fun u hu => mem_erase.mpr ⟨fun h => hs_notB3 (h ▸ hu), (mem_filter.mp hu).1⟩
              exact (card_le_card hsub).trans (by rw [card_erase_of_mem hsA3])
            have hb3_1 : b3 = 1 := by omega
            have hAc3_3 : (g.ctx.A c3).card = 3 := by omega
            rw [hb3_1] at hb3_ge
            exact hH2_no_b1_of_ge3 c3 hc3R (mem_erase.mp hc3H2).1 (by omega) hb3_ge
          · -- `s ∉ A c3`: `swap_nat s c c3` (`avail s c3 ≥ 5 > 4 = avail s c`, `|A c| ≥ 3`) gives `(A c3).card ≥ 4`!
            have ⟨_, _, hcap3⟩ := hH2 c3 (mem_erase.mp hc3H2).2 (mem_erase.mp hc3H2).1
            have hAc3_le3 : (g.ctx.A c3).card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsA3).trans (by omega)
            have hsw := g.swap_nat g.ctx.hsP hsA (by omega) hsA3 (by omega); omega
        · -- `d2 s = 10`: `need s = 3`!
          by_cases hL0 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 0
          · have hdeg1 : g.ctx.degR R g.ctx.s = 1 := by
              have := g.ctx.degR_pos_of_mem_A hcR hsA
              dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h10, hL0] at hdl; omega
            have hav2 : g.ctx.avail g.ctx.s c = 2 := by omega
            have hAinH2 : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x).card ≤ 1 := by
              have hdisj : Disjoint (H2.filter fun x => g.ctx.s ∈ g.ctx.A x) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2; have := (mem_filter.mp h2).2; omega
              have hsub : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ g.ctx.Light ⊆ univ.filter fun x => g.ctx.s ∈ g.ctx.A x :=
                union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun x => g.ctx.s ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
              have hle := card_le_card hsub
              have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP
              change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
              rw [card_union_of_disjoint hdisj, hL2, hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, h10] at hle; omega
            have hSinH2 : (H2.filter fun x => g.ctx.s ∈ g.ctx.S x).card ≤ 1 := by
              have := g.ctx.inS_card g.ctx.s
              calc _ ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
                    card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
                _ = 1 := by omega
            obtain ⟨c', hc's⟩ := card_pos.mp (by
              have hsub : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ (H2.filter fun x => g.ctx.s ∈ g.ctx.S x) ⊆ H2 :=
                union_subset (filter_subset _ _) (filter_subset _ _)
              have hle := (card_union_le (H2.filter fun x => g.ctx.s ∈ g.ctx.A x) (H2.filter fun x => g.ctx.s ∈ g.ctx.S x)).trans (by omega : _ ≤ 2)
              rw [card_sdiff_of_subset hsub]; omega :
              0 < (H2 \ ((H2.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ (H2.filter fun x => g.ctx.s ∈ g.ctx.S x))).card)
            have hc'H2 := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
            have := hm2_s c' hc'H2 (fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H2, h⟩)))
              (fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H2, h⟩))); omega
          · have hav4 : 4 ≤ g.ctx.avail g.ctx.s c := by
              have h6 := hR_heavy c hcR
              by_cases hw6e : g.ctx.w c = 6
              · omega
              · have hb := g.avail_ge_w3_multi h4 (by omega) hsnotS; split_ifs at hb <;> omega
            dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h10] at hdl; omega
        · -- `d2 s = 9`: `need s = 2`, `degR R s = 1`, `avail s c = 2` → killed by `c' ∈ H2` outside `A, S`!
          have hdeg1 : g.ctx.degR R g.ctx.s = 1 := by
            have := g.ctx.degR_pos_of_mem_A hcR hsA
            dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h9] at hdl; omega
          have h1L : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 1 := by
            dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h9] at hdl; omega
          have hav2 : g.ctx.avail g.ctx.s c = 2 := by
            have := g.ctx.avail_ge2_of_d2_ge9_w8 g.ctx.hsP (by omega) hwc8 hsnotS; omega
          have hAinH2 : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x).card ≤ 1 := by
            have hdisj : Disjoint (H2.filter fun x => g.ctx.s ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
                have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
            have hsub : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) ⊆
                univ.filter fun x => g.ctx.s ∈ g.ctx.A x := union_subset
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
            have hle := card_le_card hsub
            have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP
            change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
            have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => g.ctx.s ∈ g.ctx.S cL)
            rw [card_union_of_disjoint hdisj, hdeg] at hle; dsimp only [Ctx6.need] at hle; rw [if_pos rfl, h9] at hle; omega
          obtain ⟨c', hc'f⟩ := card_pos.mp (by
            have := card_filter_add_card_filter_not (s := H2) (p := fun x => g.ctx.s ∈ g.ctx.A x); omega :
            0 < (H2.filter fun x => g.ctx.s ∉ g.ctx.A x).card)
          have hc'H2 := (mem_filter.mp hc'f).1; have hsnotA' := (mem_filter.mp hc'f).2
          have hsnotS' : g.ctx.s ∉ g.ctx.S c' := fun hS' => by
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card)
            have hne' : cL ≠ c' := fun h => by
              have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this
              have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
            have h2 : 2 ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card := by
              calc 2 = ({cL, c'} : Finset (Fin 6)).card := (card_pair hne').symm
                _ ≤ _ := card_le_card fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> [exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩; exact mem_filter.mpr ⟨mem_univ _, hS'⟩]
            have := g.ctx.inS_card g.ctx.s; omega
          have := hm2_s c' hc'H2 hsnotA' hsnotS'; omega
        · -- `d2 s = 8`: `need s = 1`, `degR = 1`, `|L ∩ S| = 2`, `w c = 6`, `w 4 = w 5 = 3` → `c' ∈ H2` has `w c' ≥ 7`, `avail s c' ≥ 3`!
          have hdeg1 : g.ctx.degR R g.ctx.s = 1 := by
            have := g.ctx.degR_pos_of_mem_A hcR hsA
            dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h8] at hdl; omega
          have h2L : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 2 := by
            dsimp only [Ctx6.need] at hdl; rw [if_pos rfl, h8] at hdl; omega
          have hav2 := g.avail_ge2_of_d2_8_two_light g.ctx.hsP h8 (by omega) hwc8 hsnotS
          have hwc6 : g.ctx.w c = 6 := by
            by_contra hne6
            have h6 := hR_heavy c hcR
            have hb := g.avail_ge_w3_multi h4 (by omega) hsnotS; rw [h2L] at hb; split_ifs at hb <;> omega
          have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
            have heq : g.ctx.Light.filter (fun x => g.ctx.s ∈ g.ctx.S x) = g.ctx.Light :=
              eq_of_subset_of_card_le (filter_subset _ _) (by omega)
            have hm : cL ∈ g.ctx.Light.filter fun x => g.ctx.s ∈ g.ctx.S x := heq.symm ▸ hcL
            exact g.ctx.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp hcL).2 (mem_filter.mp hm).2
          have hAinH2 : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x).card ≤ 1 := by
            have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP
            change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
            have hle : (H2.filter fun x => g.ctx.s ∈ g.ctx.A x).card ≤ g.ctx.need g.ctx.s := by
              rw [← hdeg]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
            dsimp only [Ctx6.need] at hle; rw [if_pos rfl, h8] at hle; omega
          obtain ⟨c', hc'f⟩ := card_pos.mp (by
            have := card_filter_add_card_filter_not (s := H2) (p := fun x => g.ctx.s ∈ g.ctx.A x); omega :
            0 < (H2.filter fun x => g.ctx.s ∉ g.ctx.A x).card)
          have hc'H2 := (mem_filter.mp hc'f).1; have hsnotA' := (mem_filter.mp hc'f).2
          have hsnotS' : g.ctx.s ∉ g.ctx.S c' := fun hS' => by
            have hdisj : Disjoint ({c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL) :=
              disjoint_singleton_left.mpr fun h => by
                have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; have := (mem_filter.mp (mem_filter.mp h).1).2; omega
            have hsub : ({c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL) ⊆
                univ.filter fun x => g.ctx.s ∈ g.ctx.S x := union_subset
              (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hS'⟩)
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_singleton, h2L, g.ctx.inS_card g.ctx.s] at hle; omega
          have hwc'_ge7 := hno_two_w6 hLw3 c (mem_erase.mpr ⟨hc0, hR_subH hcR⟩) c' hc'H2 (fun h => hsnotA' (h ▸ hsA)) hwc6
          have ⟨_, _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
          have hav3 : 3 ≤ g.ctx.avail g.ctx.s c' := by
            have hb := g.avail_ge_w3_multi h4 hwc'_ge7 hsnotS'; rw [h2L] at hb; split_ifs at hb <;> omega
          have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsnotA').trans (by omega)
          have hsw := g.swap_nat g.ctx.hsP hsA (by omega) hsnotA' (by omega); omega
      -- Now `s ∉ B2` and `3 ≤ B2.card`, so `P.card = 4` and `B2 = P.erase s`!
      change 3 ≤ B2.card at hge3
      have hB2_sub : B2 ⊆ g.ctx.P.erase g.ctx.s := fun v hv =>
        mem_erase.mpr ⟨fun h => hs_notB2 (h ▸ hv), g.ctx.hAsub c (mem_filter.mp hv).1⟩
      have hP4 : g.ctx.P.card = 4 := by
        have h3 := hge3.trans (card_le_card hB2_sub)
        have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
      have hB2_eq : B2 = g.ctx.P.erase g.ctx.s := eq_of_subset_of_card_le hB2_sub (by
        have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega)
      have hB2_eq3 : B2.card = 3 := by
        rw [hB2_eq]; have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
      have ⟨_, hw0_le2, hno12, ht10⟩ := g.ctx.P4_profile hP4
      -- Every `v ∈ P.erase s = B2` with `d2 v = 9` MUST lie in a `w = 4` light color (else `degR ≤ 1, avail ≤ 2` killed by `m2_bound`!),
      -- and every `v ∈ P.erase s` with `d2 v = 8` MUST lie in a `w = 3` light color (`1 ≤ |L ∩ S|`)!
      have hB2_d9_L4 : ∀ v ∈ B2, g.ctx.d2 v = 9 → 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card :=
        fun v hv h9 => by
          have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
          have hvP := g.ctx.hAsub c hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
          have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hvA hvb; rw [hL2] at hdl
          have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
            g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hvA hvb (mem_filter.mp hcL).2 hvSL
          by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
          · have hdeg1 : g.ctx.degR R v = 1 := by
              have := g.ctx.degR_pos_of_mem_A hcR hvA
              dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
            have hav2 : g.ctx.avail v c = 2 := by
              have := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS; omega
            have hAinH2 : (H2.filter fun x => v ∈ g.ctx.A x).card ≤ 1 := by
              have hdisj : Disjoint (H2.filter fun x => v ∈ g.ctx.A x) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2; have := (mem_filter.mp h2).2; omega
              have hsub : (H2.filter fun x => v ∈ g.ctx.A x) ∪ g.ctx.Light ⊆ univ.filter fun x => v ∈ g.ctx.A x :=
                union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                    have := (card_pos (s := g.ctx.Light.filter fun x => v ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
              have hle := card_le_card hsub
              have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
              rw [card_union_of_disjoint hdisj, hL2, hdeg] at hle; dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
            have hSinH2 : (H2.filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
              have hd43 : g.ctx.d4 v + g.ctx.d3 v = 1 := by
                rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
              rw [← hd43, ← g.ctx.inS_card v]; exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
            obtain ⟨c', hc's⟩ := card_pos.mp (by
              have hsub : (H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x) ⊆ H2 :=
                union_subset (filter_subset _ _) (filter_subset _ _)
              have hle := (card_union_le (H2.filter fun x => v ∈ g.ctx.A x) (H2.filter fun x => v ∈ g.ctx.S x)).trans (by omega : _ ≤ 2)
              rw [card_sdiff_of_subset hsub]; omega :
              0 < (H2 \ ((H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x))).card)
            have hc'H2 := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
            have hvnotA' : v ∉ g.ctx.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H2, h⟩))
            have hvnotS' : v ∉ g.ctx.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H2, h⟩))
            have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
            have hne' : c ≠ c' := fun h => hvnotA' (h ▸ hvA)
            have hadd := g.ctx.avail_add_avail v hne' hvnotS hvnotS'
            rw [hmc, hm', h9, hav2] at hadd
            have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); omega
          · obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
            have hd3_0 : g.ctx.d3 v = 0 := by
              rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h3, _⟩ | ⟨_, _, h⟩ <;> omega
            have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 hd3_0 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
            exact card_pos.mpr ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2, hw4⟩⟩
      -- By `P4_profile` (`#(d4 = 0) ≤ 2`, `d2 ≠ 12`) and `hsmax`: `d2 s ∈ {9, 10}`!
      have hs_ge9 : 9 ≤ g.ctx.d2 g.ctx.s := by
        have hsp := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun u => g.ctx.d4 u = 0)
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.ctx.P.filter fun u => ¬ g.ctx.d4 u = 0).card)
        have huP := (mem_filter.mp hu).1; have hne0 := (mem_filter.mp hu).2
        have hu9 : g.ctx.d2 u = 9 := by
          rcases g.ctx.P_bounds.2.2.1 u huP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;>
            first | exact absurd h4 hne0 | exact h9
        exact hu9 ▸ g.hsmax u huP
      have hs_le10 : g.ctx.d2 g.ctx.s ≤ 10 := by
        have := hno12 g.ctx.s g.ctx.hsP
        rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h12⟩ | ⟨_, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩ <;> omega
      -- Every `v ∈ B2` has `d2 v ∈ {8, 9}` (if `d2 s = 10`, `t10 ≤ 1` rules out `d2 v = 10`; if `d2 s = 9`, `hsmax` rules it out!)
      have hB2_le9 : ∀ v ∈ B2, g.ctx.d2 v ≤ 9 := fun v hv => by
        have hvP := g.ctx.hAsub c (mem_filter.mp hv).1
        have hnes : v ≠ g.ctx.s := fun h => hs_notB2 (h ▸ hv)
        by_cases hs10 : g.ctx.d2 g.ctx.s = 10
        · have hne10 : g.ctx.d2 v ≠ 10 := fun h10 => by
            have hsub : ({v, g.ctx.s} : Block13) ⊆ g.ctx.P.filter fun x => g.ctx.d2 x = 10 := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨hvP, h10⟩
              · exact mem_filter.mpr ⟨g.ctx.hsP, hs10⟩
            have := (card_pair hnes).symm.trans_le (card_le_card hsub); omega
          have := hno12 v hvP
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        · have := g.hsmax v hvP; omega
      -- Count `d2 = 9` in `B2`: `≤ #{w=4 light} ≤ 2`, so at least 1 vertex `v8 ∈ B2` has `d2 v8 = 8`!
      -- That forces `#{w=3 light} ≥ 1` ⇒ `#{w=4 light} ≤ 1` ⇒ at most 1 vertex in `B2` has `d2 = 9` ⇒ at least 2 vertices `v8₁ ≠ v8₂ ∈ B2` have `d2 = 8`!
      have hB2_9_le : (B2.filter fun v => g.ctx.d2 v = 9).card ≤ (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card := by
        have hsub : (B2.filter fun v => g.ctx.d2 v = 9) ⊆ g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧
            1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card := fun v hv =>
          mem_filter.mpr ⟨g.ctx.hAsub c (mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2,
            hB2_d9_L4 v (mem_filter.mp hv).1 (mem_filter.mp hv).2⟩
        exact (card_le_card hsub).trans hd9_le_Lw4
      have hB2_8_pos : 1 ≤ (B2.filter fun v => g.ctx.d2 v = 8).card := by
        have hle2 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 2 :=
          (card_le_card (filter_subset _ _)).trans (by omega)
        have hsp := card_filter_add_card_filter_not (s := B2) (p := fun v => g.ctx.d2 v = 9)
        have hsub : (B2.filter fun v => ¬ g.ctx.d2 v = 9) ⊆ B2.filter fun v => g.ctx.d2 v = 8 := fun v hv => by
          have hvB := (mem_filter.mp hv).1; have hne9 := (mem_filter.mp hv).2
          have h8ge : 8 ≤ g.ctx.d2 v := (mem_filter.mp (g.ctx.hAsub c (mem_filter.mp hvB).1)).2
          have h9le := hB2_le9 v hvB; exact mem_filter.mpr ⟨hvB, by omega⟩
        exact (by omega : 1 ≤ (B2.filter fun v => ¬ g.ctx.d2 v = 9).card).trans (card_le_card hsub)
      -- Every `v8 ∈ B2` with `d2 v8 = 8` lies in a `w = 3` light color (`1 ≤ |L ∩ S|`)!
      have hv8_inL3 : ∀ v ∈ B2, g.ctx.d2 v = 8 → 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card :=
        fun v hv h8 => by
          have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2; have hvP := g.ctx.hAsub c hvA
          have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hvA hvb; rw [hL2] at hdl
          have hdeg_pos := g.ctx.degR_pos_of_mem_A hcR hvA
          have hLpos : 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          obtain ⟨cL, hcL⟩ := card_pos.mp hLpos
          have hd4_0 : g.ctx.d4 v = 0 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
          have hw3 := g.ctx.w_eq3_of_mem_S_light_d4_0 hd4_0 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
          exact card_pos.mpr ⟨cL, mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2, hw3⟩⟩
      obtain ⟨v8_0, hv8_0⟩ := card_pos.mp hB2_8_pos
      have hLw3_ge1 : 1 ≤ (g.ctx.Light.filter fun cL => g.ctx.w cL = 3).card :=
        (hv8_inL3 v8_0 (mem_filter.mp hv8_0).1 (mem_filter.mp hv8_0).2).trans
          (card_le_card fun cL hcL => mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2.2⟩)
      have hLw4_le1 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 1 := by
        have hdisj : Disjoint (g.ctx.Light.filter fun cL => g.ctx.w cL = 4) (g.ctx.Light.filter fun cL => g.ctx.w cL = 3) :=
          disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hle := card_le_card (union_subset (filter_subset (fun cL => g.ctx.w cL = 4) g.ctx.Light)
          (filter_subset (fun cL => g.ctx.w cL = 3) g.ctx.Light))
        rw [card_union_of_disjoint hdisj] at hle; omega
      have hB2_8_ge2 : 2 ≤ (B2.filter fun v => g.ctx.d2 v = 8).card := by
        have hsp := card_filter_add_card_filter_not (s := B2) (p := fun v => g.ctx.d2 v = 9)
        have hsub : (B2.filter fun v => ¬ g.ctx.d2 v = 9) ⊆ B2.filter fun v => g.ctx.d2 v = 8 := fun v hv => by
          have hvB := (mem_filter.mp hv).1; have hne9 := (mem_filter.mp hv).2
          have h8ge : 8 ≤ g.ctx.d2 v := (mem_filter.mp (g.ctx.hAsub c (mem_filter.mp hvB).1)).2
          have h9le := hB2_le9 v hvB; exact mem_filter.mpr ⟨hvB, by omega⟩
        exact (by omega : 2 ≤ (B2.filter fun v => ¬ g.ctx.d2 v = 9).card).trans (card_le_card hsub)
      -- If `d2 s = 10` (`d4 s = 0`), then `s` + 2 vertices of `B2` with `d2 = 8` gives 3 vertices with `d4 = 0`, contradicting `hw0_le2`!
      have hs_eq9 : g.ctx.d2 g.ctx.s = 9 := by
        by_contra hne9
        have hs10 : g.ctx.d2 g.ctx.s = 10 := by omega
        have hs_d4 : g.ctx.d4 g.ctx.s = 0 := by
          rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have hsub : insert g.ctx.s (B2.filter fun v => g.ctx.d2 v = 8) ⊆ g.ctx.P.filter fun v => g.ctx.d4 v = 0 := by
          refine insert_subset (mem_filter.mpr ⟨g.ctx.hsP, hs_d4⟩) fun v hv => ?_
          have hvP := g.ctx.hAsub c (mem_filter.mp (mem_filter.mp hv).1).1; have h8 := (mem_filter.mp hv).2
          have h4 : g.ctx.d4 v = 0 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
          exact mem_filter.mpr ⟨hvP, h4⟩
        have hsnot : g.ctx.s ∉ B2.filter fun v => g.ctx.d2 v = 8 := fun h => hs_notB2 (mem_filter.mp h).1
        have := card_le_card hsub; rw [card_insert_of_notMem hsnot] at this; omega
      -- Now `d2 s = 9`, `B2` has `2` vertices `v₁ ≠ v₂` with `d2 = 8`, AND `1` vertex `v9` with `d2 = 9` (`v9` needs a `w = 4` light color!).
      -- So `#{w=4 light} = 1` and `#{w=3 light} = 1`, hence BOTH `v₁, v₂` have `|Light ∩ inS| = 1`, `need = 2`, `v_i ∉ A c'` for all `c' ∈ H2.erase c`!
      -- Swap `v₁` from `c` (`|A c| ≥ 3, avail v₁ c = 2`) into `c' ∈ H2.erase c` (`v₁ ∉ S c', avail v₁ c' ≥ 2`) → `A c' = P.erase v₁ ∋ v₂`, contradiction!
      have hB2_8_eq2 : (B2.filter fun v => g.ctx.d2 v = 8).card = 2 := by
        have hsub : (B2.filter fun v => g.ctx.d2 v = 8) ⊆ g.ctx.P.filter fun v => g.ctx.d4 v = 0 := fun v hv => by
          have hvP := g.ctx.hAsub c (mem_filter.mp (mem_filter.mp hv).1).1; have h8 := (mem_filter.mp hv).2
          have h4 : g.ctx.d4 v = 0 := by
            rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
          exact mem_filter.mpr ⟨hvP, h4⟩
        have := (card_le_card hsub).trans hw0_le2; omega
      have hLw4_eq1 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card = 1 := by
        have hsp := card_filter_add_card_filter_not (s := B2) (p := fun v => g.ctx.d2 v = 8)
        have hsub9 : (B2.filter fun v => ¬ g.ctx.d2 v = 8) ⊆ B2.filter fun v => g.ctx.d2 v = 9 := fun v hv => by
          have hvB := (mem_filter.mp hv).1; have hne8 := (mem_filter.mp hv).2
          have h8ge : 8 ≤ g.ctx.d2 v := (mem_filter.mp (g.ctx.hAsub c (mem_filter.mp hvB).1)).2
          have h9le := hB2_le9 v hvB; exact mem_filter.mpr ⟨hvB, by omega⟩
        have := (by omega : 1 ≤ (B2.filter fun v => ¬ g.ctx.d2 v = 8).card).trans ((card_le_card hsub9).trans hB2_9_le); omega
      obtain ⟨v₁, hv1f, v₂, hv2f, hv12⟩ := one_lt_card.mp (by omega : 1 < (B2.filter fun v => g.ctx.d2 v = 8).card)
      have hv1B := (mem_filter.mp hv1f).1; have hv1_8 := (mem_filter.mp hv1f).2
      have hv2B := (mem_filter.mp hv2f).1; have hv2_8 := (mem_filter.mp hv2f).2
      have hv1A := (mem_filter.mp hv1B).1; have hv2A := (mem_filter.mp hv2B).1
      have hv1P := g.ctx.hAsub c hv1A; have hv2P := g.ctx.hAsub c hv2A
      -- For BOTH `v ∈ {v₁, v₂}`: `|Light ∩ inS v| = 1`, `need v = 2`, so `v ∉ A c'` for all `c' ∈ H2.erase c`!
      have hv8_no_otherH2 : ∀ v ∈ B2, g.ctx.d2 v = 8 →
          (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 ∧
          (∀ c' ∈ H2.erase c, v ∉ g.ctx.A c') := fun v hv h8 => by
        have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2; have hvP := g.ctx.hAsub c hvA
        have hnes : v ≠ g.ctx.s := fun h => hs_notB2 (h ▸ hv)
        have hneed2 : g.ctx.need v = 2 := by dsimp only [Ctx6.need]; rw [if_neg hnes, h8]
        have hd4_0 : g.ctx.d4 v = 0 := by
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
        have h1L_ge := hv8_inL3 v hv h8
        have h1L_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 1 := by
          have hsub : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆ g.ctx.Light.filter fun cL => g.ctx.w cL = 3 :=
            fun cL hcL => mem_filter.mpr ⟨(mem_filter.mp hcL).1,
              g.ctx.w_eq3_of_mem_S_light_d4_0 hd4_0 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2⟩
          have hdisj : Disjoint (g.ctx.Light.filter fun cL => g.ctx.w cL = 4) (g.ctx.Light.filter fun cL => g.ctx.w cL = 3) :=
            disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hle := card_le_card (union_subset (filter_subset (fun cL => g.ctx.w cL = 4) g.ctx.Light)
            (filter_subset (fun cL => g.ctx.w cL = 3) g.ctx.Light))
          rw [card_union_of_disjoint hdisj] at hle
          exact (card_le_card hsub).trans (by omega)
        have h1L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 := by
          have := h1L_ge.trans (card_le_card fun cL hcL => mem_filter.mpr ⟨(mem_filter.mp hcL).1, (mem_filter.mp hcL).2.1⟩); omega
        refine ⟨h1L, fun c' hc' hvA' => ?_⟩
        have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hvA hvb (mem_filter.mp hcL).2 hvSL
        have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
          disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp (mem_filter.mp h2).1).2; simp only [mem_insert, mem_singleton] at h1
            rcases h1 with rfl | rfl
            · have := hR_heavy x hcR; omega
            · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc').2).2).2; omega
        have hsub : ({c, c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
            univ.filter fun x => v ∈ g.ctx.A x := union_subset
          (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
        have hle := card_le_card hsub
        have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
        rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hdeg, hneed2] at hle; omega
      have ⟨hv1_1L, hv1_noH2⟩ := hv8_no_otherH2 v₁ hv1B hv1_8
      have ⟨_, hv2_noH2⟩ := hv8_no_otherH2 v₂ hv2B hv2_8
      -- Pick `c' ∈ H2.erase c` with `v₁ ∉ S c'` (2 colors in `H2.erase c`, at most 1 in `inS v₁`!)
      have her2 : (H2.erase c).card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc0, hR_subH hcR⟩), hH2_card]
      have hSinH : ((H2.erase c).filter fun x => v₁ ∈ g.ctx.S x).card ≤ 1 := by
        have hdisj : Disjoint ((H2.erase c).filter fun x => v₁ ∈ g.ctx.S x) (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) :=
          disjoint_left.mpr fun x h1 h2 => by
            have := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp h1).1).2).2).2
            have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
        have hsub : ((H2.erase c).filter fun x => v₁ ∈ g.ctx.S x) ∪ (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) ⊆
            univ.filter fun x => v₁ ∈ g.ctx.S x := union_subset
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hd43 : g.ctx.d4 v₁ + g.ctx.d3 v₁ = 2 := by
          rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ <;> omega
        have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hv1_1L, g.ctx.inS_card v₁] at hle; omega
      obtain ⟨c', hc'f⟩ := card_pos.mp (by
        have := card_filter_add_card_filter_not (s := H2.erase c) (p := fun x => v₁ ∈ g.ctx.S x); omega :
        0 < ((H2.erase c).filter fun x => v₁ ∉ g.ctx.S x).card)
      have hc'er := (mem_filter.mp hc'f).1; have hv1notS' := (mem_filter.mp hc'f).2
      have hv1notA' := hv1_noH2 c' hc'er
      have hv2notA' := hv2_noH2 c' hc'er
      have hc'H2 := (mem_erase.mp hc'er).2
      have ⟨_, hwc'8, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
      have hd4_1 : g.ctx.d4 v₁ = 0 := by
        rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
      have hav1_c' : 2 ≤ g.ctx.avail v₁ c' := by
        by_cases hw6' : g.ctx.w c' ≤ 6
        · have := g.ctx.avail_ge_sub v₁ c' hv1notS'; omega
        · have hb := g.avail_ge_w3_multi hd4_1 (by omega) hv1notS'; rw [hv1_1L] at hb; split_ifs at hb <;> omega
      have hav1_c_le2 : g.ctx.avail v₁ c ≤ 2 := by
        have hvb := (mem_filter.mp hv1B).2
        have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (by omega) hv1A hvb; rw [hL2, hv1_1L] at hdl
        have hnes : v₁ ≠ g.ctx.s := fun h => hs_notB2 (h ▸ hv1B)
        dsimp only [Ctx6.need] at hdl; rw [if_neg hnes, hv1_8] at hdl; omega
      -- Since `v₁ ∉ A c'` and `v₂ ∉ A c'`, `(A c').card ≤ 2`!
      have hAc'_sub : g.ctx.A c' ⊆ (g.ctx.P.erase v₁).erase v₂ := fun u hu =>
        mem_erase.mpr ⟨fun h => hv2notA' (h ▸ hu), mem_erase.mpr ⟨fun h => hv1notA' (h ▸ hu), g.ctx.hAsub c' hu⟩⟩
      have hPer12_card : ((g.ctx.P.erase v₁).erase v₂).card = 2 := by
        have her1 := card_erase_of_mem hv1P; change (g.ctx.P.erase v₁).card = g.ctx.P.card - 1 at her1
        have hv2er : v₂ ∈ g.ctx.P.erase v₁ := mem_erase.mpr ⟨hv12.symm, hv2P⟩
        rw [card_erase_of_mem hv2er, her1, hP4]
      have hAc'_le2 : (g.ctx.A c').card ≤ 2 := (card_le_card hAc'_sub).trans hPer12_card.le
      have hsw := g.swap_nat hv1P hv1A (by omega) hv1notA' (by omega)
      -- `|A c'| ≤ 1` immediately contradicts `hsw` (`20*3 + 21*2 = 102 > 20*2 + 21*2 = 82`), so `|A c'| = 2`,
      -- forcing `A c' = (P.erase v₁).erase v₂ = {s, v9}`!
      have hAc'_eq2 : (g.ctx.A c').card = 2 := by omega
      have hAc'_eq_er : g.ctx.A c' = (g.ctx.P.erase v₁).erase v₂ :=
        eq_of_subset_of_card_le hAc'_sub (by rw [hPer12_card, hAc'_eq2])
      -- Pick the unique `d2 = 9` vertex `v9 ∈ B2`!
      obtain ⟨v9, hv9f⟩ := card_pos.mp (by
        have hsp := card_filter_add_card_filter_not (s := B2) (p := fun v => g.ctx.d2 v = 8)
        have hsub9 : (B2.filter fun v => ¬ g.ctx.d2 v = 8) ⊆ B2.filter fun v => g.ctx.d2 v = 9 := fun v hv => by
          have hvB := (mem_filter.mp hv).1; have hne8 := (mem_filter.mp hv).2
          have h8ge : 8 ≤ g.ctx.d2 v := (mem_filter.mp (g.ctx.hAsub c (mem_filter.mp hvB).1)).2
          have h9le := hB2_le9 v hvB; exact mem_filter.mpr ⟨hvB, by omega⟩
        exact (by omega : 0 < (B2.filter fun v => ¬ g.ctx.d2 v = 8).card).trans_le (card_le_card hsub9) :
        0 < (B2.filter fun v => g.ctx.d2 v = 9).card)
      have hv9B := (mem_filter.mp hv9f).1; have hv9_9 := (mem_filter.mp hv9f).2
      have hv9A := (mem_filter.mp hv9B).1; have hv9b := (mem_filter.mp hv9B).2
      have hv9P := g.ctx.hAsub c hv9A
      have hv9_nes : v9 ≠ g.ctx.s := fun h => hs_notB2 (h ▸ hv9B)
      have hv9_ne1 : v9 ≠ v₁ := fun h => by rw [h] at hv9_9; omega
      have hv9_ne2 : v9 ≠ v₂ := fun h => by rw [h] at hv9_9; omega
      have hv9Ac' : v9 ∈ g.ctx.A c' := by rw [hAc'_eq_er]; exact mem_erase.mpr ⟨hv9_ne2, mem_erase.mpr ⟨hv9_ne1, hv9P⟩⟩
      have hs_ne1 : g.ctx.s ≠ v₁ := fun h => hs_notB2 (h ▸ hv1B)
      have hs_ne2 : g.ctx.s ≠ v₂ := fun h => hs_notB2 (h ▸ hv2B)
      have hsAc' : g.ctx.s ∈ g.ctx.A c' := by rw [hAc'_eq_er]; exact mem_erase.mpr ⟨hs_ne2, mem_erase.mpr ⟨hs_ne1, g.ctx.hsP⟩⟩
      -- `v9 ∈ S cL4` (`w cL4 = 4`), `v9` uses `{c, c', cL3}` (`3 = need v9`)!
      obtain ⟨cL4, hcL4f⟩ := card_pos.mp (hB2_d9_L4 v9 hv9B hv9_9)
      have hcL4_L := (mem_filter.mp hcL4f).1; have hv9SL4 := (mem_filter.mp hcL4f).2.1; have hwL4 := (mem_filter.mp hcL4f).2.2
      obtain ⟨cL3, hcL3er⟩ := card_pos.mp (by rw [card_erase_of_mem hcL4_L, hL2]; omega : 0 < (g.ctx.Light.erase cL4).card)
      have hcL3_ne := (mem_erase.mp hcL3er).1; have hcL3_L := (mem_erase.mp hcL3er).2
      have hv9notSL3 : v9 ∉ g.ctx.S cL3 := fun hS3 => by
        have hd43 : g.ctx.d4 v9 + g.ctx.d3 v9 = 1 := by
          rcases g.ctx.P_bounds.2.2.1 v9 hv9P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
        have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v9 ∈ g.ctx.S x).card := by
          calc 2 = ({cL4, cL3} : Finset (Fin 6)).card := (card_pair hcL3_ne.symm).symm
            _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, hv9SL4⟩
              · exact mem_filter.mpr ⟨mem_univ _, hS3⟩
        have := g.ctx.inS_card v9; omega
      have hv9AL3 : v9 ∈ g.ctx.A cL3 :=
        g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 2) (by omega) (by omega) hv9A hv9b (mem_filter.mp hcL3_L).2 hv9notSL3
      have hv9_Aeq : univ.filter (fun x : Fin 6 => v9 ∈ g.ctx.A x) = {c, c', cL3} := by
        have h3 : ({c, c', cL3} : Finset (Fin 6)).card = 3 := by
          have hc_ne' : c ≠ c' := (mem_erase.mp hc'er).1.symm
          have hc_neL : c ≠ cL3 := fun h => by have := hR_heavy c hcR; rw [h] at this; have := (mem_filter.mp hcL3_L).2; omega
          have hc'_neL : c' ≠ cL3 := fun h => by have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; rw [h] at this; have := (mem_filter.mp hcL3_L).2; omega
          rw [card_insert_of_notMem (by simp [hc_ne', hc_neL]), card_pair hc'_neL]
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hv9A⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv9Ac'⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv9AL3⟩
        · have hdeg := g.ctx.hAdeg v9 hv9P; change (univ.filter fun x : Fin 6 => v9 ∈ g.ctx.A x).card = g.ctx.need v9 at hdeg
          rw [hdeg, h3]; dsimp only [Ctx6.need]; rw [if_neg hv9_nes, hv9_9]
      -- Pick the 3rd color `c'' ∈ (H2.erase c).erase c'`: `v₁, v₂, v9 ∉ A c''` ⇒ `(A c'').card ≤ 1`, and `v9 ∉ S c''`!
      obtain ⟨c'', hc''er⟩ := card_pos.mp (by rw [card_erase_of_mem hc'er, her2]; omega : 0 < ((H2.erase c).erase c').card)
      have hc''_nec' := (mem_erase.mp hc''er).1; have hc''er1 := (mem_erase.mp hc''er).2
      have hc''_nec := (mem_erase.mp hc''er1).1; have hc''H2 := (mem_erase.mp hc''er1).2
      have hv9notA'' : v9 ∉ g.ctx.A c'' := fun hA'' => by
        have hm : c'' ∈ ({c, c', cL3} : Finset (Fin 6)) := hv9_Aeq ▸ mem_filter.mpr ⟨mem_univ _, hA''⟩
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hc''_nec rfl
        · exact hc''_nec' rfl
        · have := (mem_filter.mp (mem_erase.mp hc''H2).2).2; have := (mem_filter.mp hcL3_L).2; omega
      have hv9notS'' : v9 ∉ g.ctx.S c'' := fun hS'' => by
        have hneL : cL4 ≠ c'' := fun h => by
          have := (mem_filter.mp hcL4_L).2; rw [h] at this; have := (mem_filter.mp (mem_erase.mp hc''H2).2).2; omega
        have hd43 : g.ctx.d4 v9 + g.ctx.d3 v9 = 1 := by
          rcases g.ctx.P_bounds.2.2.1 v9 hv9P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
        have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v9 ∈ g.ctx.S x).card := by
          calc 2 = ({cL4, c''} : Finset (Fin 6)).card := (card_pair hneL).symm
            _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, hv9SL4⟩
              · exact mem_filter.mpr ⟨mem_univ _, hS''⟩
        have := g.ctx.inS_card v9; omega
      have hAc''_le1 : (g.ctx.A c'').card ≤ 1 := by
        have hsub : g.ctx.A c'' ⊆ {g.ctx.s} := fun u hu => by
          have huP := g.ctx.hAsub c'' hu
          by_contra hnes; rw [mem_singleton] at hnes
          have huB2 : u ∈ B2 := by rw [hB2_eq]; exact mem_erase.mpr ⟨hnes, huP⟩
          have hu_le9 := hB2_le9 u huB2
          by_cases hu8 : g.ctx.d2 u = 8
          · exact (hv8_no_otherH2 u huB2 hu8).2 c'' hc''er1 hu
          · have hu9 : g.ctx.d2 u = 9 := by have : 8 ≤ g.ctx.d2 u := (mem_filter.mp huP).2; omega
            have hu_eq9 : u = v9 := by
              by_contra hne9
              have hsub2 : ({u, v9} : Block13) ⊆ B2.filter fun x => g.ctx.d2 x = 9 := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨huB2, hu9⟩
                · exact mem_filter.mpr ⟨hv9B, hv9_9⟩
              have := (card_pair hne9).symm.trans_le (card_le_card hsub2); omega
            exact hv9notA'' (hu_eq9 ▸ hu)
        exact (card_le_card hsub).trans (by simp)
      -- Swap `v9` from `c` (`|A c| ≥ 3`) to `c''` (`|A c''| ≤ 1`, `avail v9 c'' ≥ 2`): forces `3 ≤ avail v9 c` ⇒ `2 ≤ degR R v9` ⇒ `c' ∈ R`!
      have ⟨_, hwc''8, hcap''⟩ := hH2 c'' (mem_erase.mp hc''H2).2 (mem_erase.mp hc''H2).1
      have hav9'' : 2 ≤ g.ctx.avail v9 c'' := g.ctx.avail_ge2_of_d2_ge9_w8 hv9P (by omega) hwc''8 hv9notS''
      have hsw9 := g.swap_nat hv9P hv9A (by omega) hv9notA'' (by omega)
      have hdeg9_2 : 2 ≤ g.ctx.degR R v9 := by omega
      have hc'R : c' ∈ R := by
        by_contra hnotR
        have hsub : R.filter (fun x => v9 ∈ g.ctx.A x) ⊆ {c} := fun x hx => by
          have hm : x ∈ ({c, c', cL3} : Finset (Fin 6)) := hv9_Aeq ▸ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact mem_singleton_self _
          · exact absurd (mem_filter.mp hx).1 hnotR
          · have := hR_heavy x (mem_filter.mp hx).1; have := (mem_filter.mp hcL3_L).2; omega
        have := hdeg9_2.trans (card_le_card hsub); simp at this
      -- Now `c' ∈ R ∩ H2` with `(A c').card = 2`: `b = 1` (`hH2_no_b0`), so `s ∈ B_{c'}`, forcing `s` to use BOTH `cL4` and `cL3` (`3 > 2 = need s`)!
      obtain ⟨b', hb'_lt, hb'_ge⟩ := g.ctx.stuck_witness hc'R (hstuck c' hc'R)
      have hb'1 : b' = 1 := by
        by_contra hne1; have hb'0 : b' = 0 := by omega
        rw [hb'0] at hb'_ge
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c').filter fun u => g.ctx.avail u c' + 1 ≤ g.ctx.degR R u + 0).card)
        exact hH2_no_b0 c' hc'R (mem_erase.mp hc'H2).1 u (mem_filter.mp hu).1 (by have := (mem_filter.mp hu).2; omega)
      rw [hb'1] at hb'_ge
      have hB'eq : ((g.ctx.A c').filter fun u => g.ctx.avail u c' + 1 ≤ g.ctx.degR R u + 1) = g.ctx.A c' :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hsm : g.ctx.s ∈ (g.ctx.A c').filter fun u => g.ctx.avail u c' + 1 ≤ g.ctx.degR R u + 1 := hB'eq.symm ▸ hsAc'
      have hsb' : g.ctx.avail g.ctx.s c' + 1 ≤ g.ctx.degR R g.ctx.s + 1 := (mem_filter.mp hsm).2
      have hsnotSL4 : g.ctx.s ∉ g.ctx.S cL4 := fun hsS4 => by
        have hle1 := g.ctx.P_inter_S4_le1 hwL4 hw0_9
        have hsub2 : ({v9, g.ctx.s} : Block13) ⊆ g.ctx.P.filter fun x => x ∈ g.ctx.S cL4 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hv9P, hv9SL4⟩
          · exact mem_filter.mpr ⟨g.ctx.hsP, hsS4⟩
        have := (card_pair hv9_nes).symm.trans_le (card_le_card hsub2); omega
      have hsnotSL3 : g.ctx.s ∉ g.ctx.S cL3 := fun hsS3 => by
        have hs_d3 : g.ctx.d3 g.ctx.s = 0 := by
          rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h3, _⟩ | ⟨_, _, h⟩ <;> omega
        have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 hs_d3 (mem_filter.mp hcL3_L).2 hsS3
        have hsub2 : ({cL4, cL3} : Finset (Fin 6)) ⊆ g.ctx.Light.filter fun cL => g.ctx.w cL = 4 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_filter.mpr ⟨hcL4_L, hwL4⟩
          · exact mem_filter.mpr ⟨hcL3_L, hw4⟩
        have := (card_pair hcL3_ne.symm).symm.trans_le (card_le_card hsub2); omega
      have hsAL4 : g.ctx.s ∈ g.ctx.A cL4 :=
        g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hsAc' hsb' (mem_filter.mp hcL4_L).2 hsnotSL4
      have hsAL3 : g.ctx.s ∈ g.ctx.A cL3 :=
        g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hsAc' hsb' (mem_filter.mp hcL3_L).2 hsnotSL3
      have h3s : 3 ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card := by
        have hc'_neL4 : c' ≠ cL4 := fun h => by have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; rw [h] at this; have := (mem_filter.mp hcL4_L).2; omega
        have hc'_neL3 : c' ≠ cL3 := fun h => by have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; rw [h] at this; have := (mem_filter.mp hcL3_L).2; omega
        calc 3 = ({c', cL4, cL3} : Finset (Fin 6)).card := by
              rw [card_insert_of_notMem (by simp [hc'_neL4, hc'_neL3]), card_pair hcL3_ne.symm]
          _ ≤ _ := card_le_card fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, hsAc'⟩
              · exact mem_filter.mpr ⟨mem_univ _, hsAL4⟩
              · exact mem_filter.mpr ⟨mem_univ _, hsAL3⟩
      have hdeg_s := g.ctx.hAdeg g.ctx.s g.ctx.hsP; change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg_s
      dsimp only [Ctx6.need] at hdeg_s; rw [if_pos rfl, hs_eq9] at hdeg_s; omega
  -- Step 2: Therefore NO `c ∈ R ∩ H2` can have `(A c).card = 3`, AND check `(A c).card = 4` (for ALL `c ∈ R`)!
  have hH2_ne3 : ∀ c ∈ R, c ≠ 0 → (g.ctx.A c).card ≠ 3 := fun c hcR hc0 h3 => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
    by_cases hb0 : b = 0
    · rw [hb0] at hb_ge
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
      exact hH2_no_b0 c hcR hc0 v (mem_filter.mp hv).1 (by have := (mem_filter.mp hv).2; omega)
    · by_cases hb1 : b = 1
      · rw [hb1] at hb_ge; exact hH2_no_b1_of_ge3 c hcR hc0 (by omega) hb_ge
      · have hb2 : b = 2 := by omega
        rw [hb2] at hb_ge; exact hH2_no_b2 c hcR hc0 (by omega) hb_ge
  -- Also rule out `(A 0).card = 4` (if `0 ∈ R`, `w 0 = 9`, `avail v 0 ≤ 3`, every `v ∈ P` uses `Light \ inS v`, `∑_{H2} |A c'| ≤ 4`)!
  have hA0_ne4 : (0 : Fin 6) ∈ R → (g.ctx.A 0).card ≠ 4 := fun h0R hA0_4 => by
    have hP4_le := g.ctx.P_card_le4
    have hP4 : g.ctx.P.card = 4 := by have hle : (g.ctx.A 0).card ≤ g.ctx.P.card := card_le_card (g.ctx.hAsub 0); omega
    have hA0_eqP : g.ctx.A 0 = g.ctx.P := eq_of_subset_of_card_le (g.ctx.hAsub 0) (by omega)
    have hw0_9e : g.ctx.w 0 = 9 := by have := g.ctx.hAcap 0; omega
    have ⟨hsum36, hw0_le2, hno12, _⟩ := g.ctx.P4_profile hP4
    -- Every `v ∈ P` has `avail v 0 ≤ 3`, so `v` uses all `Light \ inS v`!
    have hvL_all : ∀ v ∈ g.ctx.P, ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun v hvP cL hcL hvSL => by
      by_contra hnot
      have hvA0 : v ∈ g.ctx.A 0 := by rw [hA0_eqP]; exact hvP
      have hv_av3 : g.ctx.avail v 0 ≤ 3 := by have := g.ctx.avail_le_12_sub v 0 (g.ctx.not_mem_S_of_mem_A hvA0); omega
      have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
      have havL : 4 ≤ g.ctx.avail v cL := by have := g.ctx.avail_ge_sub v cL hvSL; have := (mem_filter.mp hcL).2; omega
      have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
      have hcapL : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by have := (mem_filter.mp hcL).2; dsimp only [Ctx6.cap]; omega
      have hsw := g.swap_nat hvP hvA0 (by omega) hnot hcapL; rw [hA0_4] at hsw; omega
    -- Bound `∑_{c' ∈ H2} (A c').card ≤ 4`!
    have hsum_H2_le4 : ∑ c' ∈ H2, (g.ctx.A c').card ≤ 4 := by
      have hswap_sum : ∑ c' ∈ H2, (g.ctx.A c').card = ∑ v ∈ g.ctx.P, (H2.filter fun c' => v ∈ g.ctx.A c').card := by
        trans ∑ c' ∈ H2, ∑ v ∈ g.ctx.P, if v ∈ g.ctx.A c' then 1 else 0
        · refine sum_congr rfl fun c' _ => ?_
          rw [sum_boole, Nat.cast_id]; congr 1; ext v; constructor
          · intro h; exact mem_filter.mpr ⟨g.ctx.hAsub c' h, h⟩
          · intro h; exact (mem_filter.mp h).2
        · rw [sum_comm]; refine sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
      rw [hswap_sum]
      have hpt : ∀ v ∈ g.ctx.P, (H2.filter fun c' => v ∈ g.ctx.A c').card ≤
          if v = g.ctx.s then 1 else if g.ctx.d2 v = 10 then 2 else 1 := fun v hvP => by
        have hdisj1 : Disjoint ({(0 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL))
            (H2.filter fun c' => v ∈ g.ctx.A c') := disjoint_left.mpr fun x h1 h2 => by
          have hxH2 := (mem_filter.mp h2).1
          rcases mem_union.mp h1 with h0' | hL'
          · exact (mem_erase.mp hxH2).1 (mem_singleton.mp h0')
          · have := (mem_filter.mp (mem_erase.mp hxH2).2).2; have := (mem_filter.mp (mem_filter.mp hL').1).2; omega
        have hdisj0L : Disjoint ({(0 : Fin 6)} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
          disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; omega
        have hsub : ({(0 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL)) ∪ (H2.filter fun c' => v ∈ g.ctx.A c') ⊆
            univ.filter fun x => v ∈ g.ctx.A x := union_subset
          (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, by rw [hA0_eqP]; exact hvP⟩)
            (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hvL_all v hvP cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hle := card_le_card hsub
        have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
        have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
        rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj0L, card_singleton, hdeg] at hle
        have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
          rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
        have := hno12 v hvP
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · omega
        · dsimp only [Ctx6.need] at hle; split_ifs at hle ⊢ <;> omega
        · dsimp only [Ctx6.need] at hle; split_ifs at hle ⊢ <;> omega
        · dsimp only [Ctx6.need] at hle; split_ifs at hle ⊢ <;> omega
      -- Wait: if `v ≠ s` has `d2 v = 10`, then `d2 s ≥ 10` (`hsmax`), so `d2 s = 10`, contradicting `t10 ≤ 1`!
      -- Therefore EVERY `v ∈ P` has `(H2.filter (v ∈ A ·)).card ≤ 1`!
      have hpt1 : ∀ v ∈ g.ctx.P, (H2.filter fun c' => v ∈ g.ctx.A c').card ≤ 1 := fun v hvP => by
        have h := hpt v hvP
        by_cases hvs : v = g.ctx.s
        · rw [if_pos hvs] at h; exact h
        · rw [if_neg hvs] at h
          by_cases h10 : g.ctx.d2 v = 10
          · exfalso
            have hs10 : g.ctx.d2 g.ctx.s = 10 := by
              have hge := h10 ▸ g.hsmax v hvP; have := hno12 g.ctx.s g.ctx.hsP
              rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> omega
            have ht10 := (g.ctx.P4_profile hP4).2.2.2
            have hsub : ({v, g.ctx.s} : Block13) ⊆ g.ctx.P.filter fun x => g.ctx.d2 x = 10 := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨hvP, h10⟩
              · exact mem_filter.mpr ⟨g.ctx.hsP, hs10⟩
            have := (card_pair hvs).symm.trans_le (card_le_card hsub); omega
          · rw [if_neg h10] at h; exact h
      calc ∑ v ∈ g.ctx.P, (H2.filter fun c' => v ∈ g.ctx.A c').card ≤ ∑ _v ∈ g.ctx.P, 1 := sum_le_sum hpt1
        _ = 4 := by simp [hP4]
    -- Now look at `s ∈ P`: `d2 s ∈ {9, 10}`, `(H2.filter (s ∈ A ·)).card ≤ 1`, `(H2.filter (s ∈ S ·)).card ≤ 1`,
    -- Wait: if `(H2.filter (s ∉ A ∧ s ∉ S))` has a color `c'` with `(A c').card ≤ 1`, then `20*4 + 21*2 = 122 > 20*2 + 21*3 = 103`, FALSE!
    -- Even better: ALL `c' ∈ H2` with `s ∉ A c' ∧ s ∉ S c'` must have `(A c').card ≥ 2`!
    -- And if `s` has `|H2 ∩ (A⁻¹ s ∪ inS s)| ≤ 1`, then `≥ 2` colors of `H2` have `(A c').card ≥ 2`, plus `s ∈ A c''` ⇒ `∑_{H2} ≥ 5`!
    -- Let's check BOTH `d2 s = 9` and `d2 s = 10`:
    have hs_ge9 : 9 ≤ g.ctx.d2 g.ctx.s := by
      have hsp := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun u => g.ctx.d4 u = 0)
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.ctx.P.filter fun u => ¬ g.ctx.d4 u = 0).card)
      have huP := (mem_filter.mp hu).1; have hne0 := (mem_filter.mp hu).2
      have hu9 : g.ctx.d2 u = 9 := by
        rcases g.ctx.P_bounds.2.2.1 u huP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h9⟩ | ⟨h4, _, _⟩ <;>
          first | exact absurd h4 hne0 | exact h9
      exact hu9 ▸ g.hsmax u huP
    have hsA0 : g.ctx.s ∈ g.ctx.A 0 := by rw [hA0_eqP]; exact g.ctx.hsP
    have hs_av3 : g.ctx.avail g.ctx.s 0 ≤ 3 := by have := g.ctx.avail_le_12_sub g.ctx.s 0 (g.ctx.not_mem_S_of_mem_A hsA0); omega
    have hfree_ge2 : ∀ c' ∈ H2, g.ctx.s ∉ g.ctx.A c' → g.ctx.s ∉ g.ctx.S c' → 2 ≤ (g.ctx.A c').card :=
      fun c' hc' hsnotA' hsnotS' => by
        have ⟨_, hwc'8, hcap'⟩ := hH2 c' (mem_erase.mp hc').2 (mem_erase.mp hc').1
        have hav2 : 2 ≤ g.ctx.avail g.ctx.s c' := g.ctx.avail_ge2_of_d2_ge9_w8 g.ctx.hsP hs_ge9 hwc'8 hsnotS'
        have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsnotA').trans (by omega)
        have hsw := g.swap_nat g.ctx.hsP hsA0 (by omega) hsnotA' (by omega)
        rw [hA0_4] at hsw; omega
    -- Also if `c₁', c₂' ∈ H2` are BOTH free for `s`, then `avail s c₁' + avail s c₂' ≥ 5 ⇒ max ≥ 3`,
    -- and for that `c'` with `avail ≥ 3`, `swap_nat` gives `20*4 + 21*3 = 143 ≤ 20*((A c').card + 1) + 63 ⇒ (A c').card ≥ 3`,
    -- so `(A c₁').card + (A c₂').card ≥ 3 + 2 = 5 > 4 ≥ ∑_{H2} |A|`, CONTRADICTION!!
    -- Check: how many colors of `H2` are free for `s`?
    -- `|H2 ∩ A⁻¹ s| ≤ need s - 1 - (2 - |L ∩ S s|)`, `|H2 ∩ inS s| ≤ (d4 s + d3 s) - |L ∩ S s|`!
    -- SUM: `|H2 ∩ (A⁻¹ s ∪ inS s)| ≤ need s + d4 s + d3 s - 3`:
    -- If `d2 s = 9` (`need = 2, d4+d3 = 1`): `2 + 1 - 3 = 0` → ALL 3 colors of `H2` are free!
    -- If `d2 s = 10` (`need = 3, d4+d3 = 1`): `3 + 1 - 3 = 1` → AT LEAST 2 colors of `H2` are free!
    have hused_le1 : ((H2.filter fun c' => g.ctx.s ∈ g.ctx.A c') ∪ (H2.filter fun c' => g.ctx.s ∈ g.ctx.S c')).card ≤ 1 := by
      have hdisj1 : Disjoint ({(0 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL))
          (H2.filter fun c' => g.ctx.s ∈ g.ctx.A c') := disjoint_left.mpr fun x h1 h2 => by
        have hxH2 := (mem_filter.mp h2).1
        rcases mem_union.mp h1 with h0' | hL'
        · exact (mem_erase.mp hxH2).1 (mem_singleton.mp h0')
        · have := (mem_filter.mp (mem_erase.mp hxH2).2).2; have := (mem_filter.mp (mem_filter.mp hL').1).2; omega
      have hdisj0L : Disjoint ({(0 : Fin 6)} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) :=
        disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp (mem_filter.mp h).1).2; omega
      have hsubA : ({(0 : Fin 6)} ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL)) ∪
          (H2.filter fun c' => g.ctx.s ∈ g.ctx.A c') ⊆ univ.filter fun x => g.ctx.s ∈ g.ctx.A x := union_subset
        (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hsA0⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hvL_all g.ctx.s g.ctx.hsP cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
        (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      have hleA := card_le_card hsubA
      have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP
      change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
      have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => g.ctx.s ∈ g.ctx.S cL)
      rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj0L, card_singleton, hdeg] at hleA
      have hdisjS : Disjoint (H2.filter fun c' => g.ctx.s ∈ g.ctx.S c') (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL) :=
        disjoint_left.mpr fun x h1 h2 => by
          have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      have hsubS : (H2.filter fun c' => g.ctx.s ∈ g.ctx.S c') ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL) ⊆
          univ.filter fun x => g.ctx.s ∈ g.ctx.S x := union_subset
        (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      have hleS := card_le_card hsubS; rw [card_union_of_disjoint hdisjS, g.ctx.inS_card g.ctx.s] at hleS
      have hcu := card_union_le (H2.filter fun c' => g.ctx.s ∈ g.ctx.A c') (H2.filter fun c' => g.ctx.s ∈ g.ctx.S c')
      have := hno12 g.ctx.s g.ctx.hsP
      rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨_, _, h8⟩
      · omega
      · dsimp only [Ctx6.need] at hleA; rw [if_pos rfl, h10] at hleA; omega
      · dsimp only [Ctx6.need] at hleA; rw [if_pos rfl, h9] at hleA; omega
      · omega
    let Free := H2 \ ((H2.filter fun c' => g.ctx.s ∈ g.ctx.A c') ∪ (H2.filter fun c' => g.ctx.s ∈ g.ctx.S c'))
    have hFree_ge2 : 2 ≤ Free.card := by
      have hsub : (H2.filter fun c' => g.ctx.s ∈ g.ctx.A c') ∪ (H2.filter fun c' => g.ctx.s ∈ g.ctx.S c') ⊆ H2 :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      dsimp only [Free]; rw [card_sdiff_of_subset hsub]; omega
    obtain ⟨c₁, hc1F, c₂, hc2F, hne12⟩ := one_lt_card.mp (by omega : 1 < Free.card)
    have hc1H2 := (mem_sdiff.mp hc1F).1; have h1notU := (mem_sdiff.mp hc1F).2
    have hc2H2 := (mem_sdiff.mp hc2F).1; have h2notU := (mem_sdiff.mp hc2F).2
    have hsnotA1 : g.ctx.s ∉ g.ctx.A c₁ := fun h => h1notU (mem_union_left _ (mem_filter.mpr ⟨hc1H2, h⟩))
    have hsnotS1 : g.ctx.s ∉ g.ctx.S c₁ := fun h => h1notU (mem_union_right _ (mem_filter.mpr ⟨hc1H2, h⟩))
    have hsnotA2 : g.ctx.s ∉ g.ctx.A c₂ := fun h => h2notU (mem_union_left _ (mem_filter.mpr ⟨hc2H2, h⟩))
    have hsnotS2 : g.ctx.s ∉ g.ctx.S c₂ := fun h => h2notU (mem_union_right _ (mem_filter.mpr ⟨hc2H2, h⟩))
    have hge2_1 := hfree_ge2 c₁ hc1H2 hsnotA1 hsnotS1
    have hge2_2 := hfree_ge2 c₂ hc2H2 hsnotA2 hsnotS2
    have ⟨hm1, _, hcap1⟩ := hH2 c₁ (mem_erase.mp hc1H2).2 (mem_erase.mp hc1H2).1
    have ⟨hm2, _, hcap2⟩ := hH2 c₂ (mem_erase.mp hc2H2).2 (mem_erase.mp hc2H2).1
    have hadd := g.ctx.avail_add_avail g.ctx.s hne12 hsnotS1 hsnotS2
    rw [hm1, hm2] at hadd
    have h5 : 5 ≤ (g.ctx.A c₁).card + (g.ctx.A c₂).card := by
      by_cases hav1_3 : 3 ≤ g.ctx.avail g.ctx.s c₁
      · have hAc1_3 : (g.ctx.A c₁).card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsnotA1).trans (by omega)
        have hsw := g.swap_nat g.ctx.hsP hsA0 (by omega) hsnotA1 (by omega); rw [hA0_4] at hsw; omega
      · have hav2_3 : 3 ≤ g.ctx.avail g.ctx.s c₂ := by omega
        have hAc2_3 : (g.ctx.A c₂).card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsnotA2).trans (by omega)
        have hsw := g.swap_nat g.ctx.hsP hsA0 (by omega) hsnotA2 (by omega); rw [hA0_4] at hsw; omega
    have hsub12 : ({c₁, c₂} : Finset (Fin 6)) ⊆ H2 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have hle_sum : (g.ctx.A c₁).card + (g.ctx.A c₂).card ≤ ∑ c' ∈ H2, (g.ctx.A c').card := by
      rw [← sum_pair (f := fun c' => (g.ctx.A c').card) hne12]; exact sum_le_sum_of_subset hsub12
    omega
  -- Also rule out `(A c).card = 4` for `c ∈ R ∩ H2`!
  have hH2_ne4 : ∀ c ∈ R, c ≠ 0 → (g.ctx.A c).card ≠ 4 := fun c hcR hc0 h4 => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
    by_cases hb0 : b = 0
    · rw [hb0] at hb_ge
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
      exact hH2_no_b0 c hcR hc0 v (mem_filter.mp hv).1 (by have := (mem_filter.mp hv).2; omega)
    · by_cases hb1 : b = 1
      · rw [hb1] at hb_ge; exact hH2_no_b1_of_ge3 c hcR hc0 (by omega) hb_ge
      · by_cases hb2 : b = 2
        · rw [hb2] at hb_ge; exact hH2_no_b2 c hcR hc0 (by omega) hb_ge
        · -- `b = 3`, `(A c).card = 4`, `P.card = 4`, `A c = P`, `B_c = P`!
          have hb3 : b = 3 := by omega
          have hP4_le := g.ctx.P_card_le4
          have hP4 : g.ctx.P.card = 4 := by have hle : (g.ctx.A c).card ≤ g.ctx.P.card := card_le_card (g.ctx.hAsub c); omega
          have hAc_eqP : g.ctx.A c = g.ctx.P := eq_of_subset_of_card_le (g.ctx.hAsub c) (by omega)
          have ⟨hsum36, hw0_le2, hno12, ht10⟩ := g.ctx.P4_profile hP4
          have ⟨hmc, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
          rw [hb3] at hb_ge
          have hBeq : ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 3) = g.ctx.P := by
            rw [hAc_eqP] at hb_ge ⊢; exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hP4]; exact hb_ge)
          have hav_le_deg : ∀ v ∈ g.ctx.P, g.ctx.avail v c ≤ g.ctx.degR R v + 2 := fun v hv => by
            have hvm : v ∈ (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 3 := hBeq.symm ▸ hv
            have := (mem_filter.mp hvm).2; omega
          -- `s ∈ P` uses all `Light \ inS s` (since `need s = d2 s - 7`)!
          have hsA : g.ctx.s ∈ g.ctx.A c := by rw [hAc_eqP]; exact g.ctx.hsP
          have hsL : ∀ cL ∈ g.ctx.Light, g.ctx.s ∉ g.ctx.S cL → g.ctx.s ∈ g.ctx.A cL := fun cL hcL hsSL => by
            by_contra hnot
            have havL : g.ctx.d2 g.ctx.s ≤ g.ctx.avail g.ctx.s cL + 4 := by
              have := g.ctx.avail_ge_sub g.ctx.s cL hsSL; have := (mem_filter.mp hcL).2; omega
            have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hnot).trans (by omega)
            have hcapL : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by have := (mem_filter.mp hcL).2; dsimp only [Ctx6.cap]; omega
            have h8 : 8 ≤ g.ctx.d2 g.ctx.s := (mem_filter.mp g.ctx.hsP).2
            have hsw := g.swap_nat g.ctx.hsP hsA (by omega) hnot hcapL
            have hdeg_s := g.ctx.degR_le_need R g.ctx.hsP; have hav_s := hav_le_deg g.ctx.s g.ctx.hsP
            rw [h4] at hsw; dsimp only [Ctx6.need] at hdeg_s; rw [if_pos rfl] at hdeg_s; omega
          -- Universal trick for `b = 3` (`A c = P`): if `c' ∈ H2.erase c` has `A c' = P.erase s`, then EVERY `v ∈ P.erase s` uses all `Light \ inS v`!
          -- (If `v ∈ P.erase s` skips `cL ∈ Light \ inS v`, then `degR R v = need v`, so `v ∈ A c' ⇒ c' ∈ R`, contradicting `hH2_ne3`!)
          have hP_er_usesL : ∀ c' ∈ H2.erase c, g.ctx.A c' = g.ctx.P.erase g.ctx.s →
              ∀ v ∈ g.ctx.P.erase g.ctx.s, ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL :=
            fun c' hc' hAc'_eq v hve cL hcL hvSL => by
              by_contra hnot
              have hvP := mem_of_mem_erase hve
              have hvA : v ∈ g.ctx.A c := by rw [hAc_eqP]; exact hvP
              have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2
              have havL : g.ctx.d2 v ≤ g.ctx.avail v cL + 4 := by
                have := g.ctx.avail_ge_sub v cL hvSL; have := (mem_filter.mp hcL).2; omega
              have hAcL3 : (g.ctx.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
              have hcapL : (g.ctx.A cL).card + 1 ≤ g.ctx.cap cL := by have := (mem_filter.mp hcL).2; dsimp only [Ctx6.cap]; omega
              have hsw := g.swap_nat hvP hvA (by omega) hnot hcapL; rw [h4] at hsw
              have hav_v := hav_le_deg v hvP; have hdeg_v := g.ctx.degR_le_need R hvP
              have hdeg_eq : g.ctx.degR R v = g.ctx.need v := by dsimp only [Ctx6.need] at hdeg_v ⊢; split_ifs at hdeg_v ⊢ <;> omega
              have hReq_v : R.filter (fun x => v ∈ g.ctx.A x) = univ.filter fun x => v ∈ g.ctx.A x := by
                refine eq_of_subset_of_card_le (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩) ?_
                have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
                rw [hdeg]; exact hdeg_eq.ge
              have hvAc' : v ∈ g.ctx.A c' := by rw [hAc'_eq]; exact hve
              have hc'R : c' ∈ R := (mem_filter.mp (hReq_v.symm ▸ (mem_filter.mpr ⟨mem_univ c', hvAc'⟩ : c' ∈ univ.filter fun x => v ∈ g.ctx.A x))).1
              have hAc'_3 : (g.ctx.A c').card = 3 := by
                rw [hAc'_eq]; have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
              exact hH2_ne3 c' hc'R (mem_erase.mp (mem_erase.mp hc').2).1 hAc'_3
          have hs_ge9 : 9 ≤ g.ctx.d2 g.ctx.s := by
            have hsp := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun u => g.ctx.d4 u = 0)
            obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.ctx.P.filter fun u => ¬ g.ctx.d4 u = 0).card)
            have huP := (mem_filter.mp hu).1; have hne0 := (mem_filter.mp hu).2
            have hu9 : g.ctx.d2 u = 9 := by
              rcases g.ctx.P_bounds.2.2.1 u huP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9⟩ | ⟨h4', _, _⟩ <;>
                first | exact absurd h4' hne0 | exact h9
            exact hu9 ▸ g.hsmax u huP
          have hs_degL : g.ctx.degR R g.ctx.s + 2 ≤ g.ctx.need g.ctx.s + (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card := by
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
          have hs_deg_pos : 1 ≤ g.ctx.degR R g.ctx.s := g.ctx.degR_pos_of_mem_A hcR hsA
          have her2 : (H2.erase c).card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc0, hR_subH hcR⟩), hH2_card]
          have hno12s := hno12 g.ctx.s g.ctx.hsP
          have hsum_need_le11 : ∑ v ∈ g.ctx.P, g.ctx.need v ≤ 11 := by
            have heq : (∑ v ∈ g.ctx.P, g.ctx.need v) + 25 = ∑ v ∈ g.ctx.P, g.ctx.d2 v := by
              have h1 := add_sum_erase g.ctx.P g.ctx.need g.ctx.hsP
              have h2 := add_sum_erase g.ctx.P g.ctx.d2 g.ctx.hsP
              have h3 : (∑ v ∈ g.ctx.P.erase g.ctx.s, g.ctx.need v) + 18 = ∑ v ∈ g.ctx.P.erase g.ctx.s, g.ctx.d2 v := by
                have her3 : (g.ctx.P.erase g.ctx.s).card = 3 := by
                  have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
                have hadd6 : ∑ v ∈ g.ctx.P.erase g.ctx.s, (g.ctx.need v + 6) = ∑ v ∈ g.ctx.P.erase g.ctx.s, g.ctx.d2 v :=
                  sum_congr rfl fun v hv => by
                    have hne := (mem_erase.mp hv).1; have h8 : 8 ≤ g.ctx.d2 v := (mem_filter.mp (mem_of_mem_erase hv)).2
                    dsimp only [Ctx6.need]; rw [if_neg hne]; omega
                rw [sum_add_distrib, sum_const, smul_eq_mul, her3] at hadd6; exact hadd6
              have hs8 : 8 ≤ g.ctx.d2 g.ctx.s := (mem_filter.mp g.ctx.hsP).2
              have hns : g.ctx.need g.ctx.s = g.ctx.d2 g.ctx.s - 7 := by dsimp only [Ctx6.need]; rw [if_pos rfl]
              rw [hns] at h1; omega
            omega
          have hsum_all_le11 : ∑ x : Fin 6, (g.ctx.A x).card ≤ 11 := by rw [g.ctx.sum_Ac_eq_sum_need]; exact hsum_need_le11
          rcases g.ctx.P_bounds.2.2.1 g.ctx.s g.ctx.hsP with ⟨_, _, h12⟩ | ⟨hs4, hs3, hs10⟩ | ⟨hs4, hs3, hs9⟩ | ⟨_, _, h8⟩
          · omega
          · -- `d2 s = 10` (`d4 s = 0, d3 s = 1, need s = 3`)
            have hinS_s : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card ≤ 1 := by
              have := g.ctx.inS_card g.ctx.s
              calc _ ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
                    card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
                _ = 1 := by omega
            by_cases hLs0 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 0
            · -- `|L ∩ S s| = 0`: `degR R s = 1`, `avail s c ≤ 3`, `s` uses `c` + both light colors (`= 3 = need s`)!
              have hdeg1 : g.ctx.degR R g.ctx.s = 1 := by dsimp only [Ctx6.need] at hs_degL; rw [if_pos rfl, hs10, hLs0] at hs_degL; omega
              have havs_le3 : g.ctx.avail g.ctx.s c ≤ 3 := by have := hav_le_deg g.ctx.s g.ctx.hsP; omega
              have hs_noH2 : ∀ c' ∈ H2.erase c, g.ctx.s ∉ g.ctx.A c' := fun c' hc' hsA' => by
                have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                  have := (mem_filter.mp h2).2; simp only [mem_insert, mem_singleton] at h1
                  rcases h1 with rfl | rfl
                  · have := hR_heavy x hcR; omega
                  · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc').2).2).2; omega
                have hsub : ({c, c'} : Finset (Fin 6)) ∪ g.ctx.Light ⊆ univ.filter fun x => g.ctx.s ∈ g.ctx.A x :=
                  union_subset (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
                    (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hsL cL hcL (fun h => by
                      have := (card_pos (s := g.ctx.Light.filter fun x => g.ctx.s ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
                have hle := card_le_card hsub
                have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP; change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
                rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hL2, hdeg] at hle
                dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; omega
              have hSinH : ((H2.erase c).filter fun x => g.ctx.s ∈ g.ctx.S x).card ≤ 1 := by
                have := g.ctx.inS_card g.ctx.s
                calc _ ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
                      card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
                  _ = 1 := by omega
              obtain ⟨c', hc'f⟩ := card_pos.mp (by
                have := card_filter_add_card_filter_not (s := H2.erase c) (p := fun x => g.ctx.s ∈ g.ctx.S x); omega :
                0 < ((H2.erase c).filter fun x => g.ctx.s ∉ g.ctx.S x).card)
              have hc'er := (mem_filter.mp hc'f).1; have hsnotS' := (mem_filter.mp hc'f).2
              have hc'H2 := (mem_erase.mp hc'er).2
              have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
              have hadd := g.ctx.avail_add_avail g.ctx.s (mem_erase.mp hc'er).1.symm (g.ctx.not_mem_S_of_mem_A hsA) hsnotS'
              rw [hmc, hm', hs10] at hadd
              have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP (hs_noH2 c' hc'er)).trans (by omega)
              have hsw := g.swap_nat g.ctx.hsP hsA (by omega) (hs_noH2 c' hc'er) (by omega); rw [h4] at hsw
              have hAc'_eq := (g.Ac_eq_erase_of_card3 g.ctx.hsP (hs_noH2 c' hc'er) (by omega)).2
              have hvL := hP_er_usesL c' hc'er hAc'_eq
              -- Now `s` uses both light colors (2), AND every `v ∈ P.erase s` uses `c, c'` + `Light \ inS v`!
              -- By `P4_profile`, at least 2 vertices `v₁, v₂ ∈ P.erase s` have `d2 = 9`, so `|Light ∩ A⁻¹ v| ≥ 1` for each,
              -- AND `∑_{Light} |A cL| ≤ 11 - 4 - 3 = 4`, so `s` (2) + `v₁` (≥1) + `v₂` (≥1) + `v₃` (≥0) = 4!
              -- Thus `v₁, v₂` each lie in a `w = 4` light color (2 `w = 4` light colors by `P_inter_S4_le1`!),
              -- leaving `0` light uses for `v₃` (`|Light ∩ inS v₃| = 2`, impossible since both light colors have `w = 4`!)!
              have hsumL_le4 : ∑ cL ∈ g.ctx.Light, (g.ctx.A cL).card ≤ 4 := by
                have hdisj1 : Disjoint ({c, c'} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                  have := (mem_filter.mp h2).2; simp only [mem_insert, mem_singleton] at h1
                  rcases h1 with rfl | rfl
                  · have := hR_heavy x hcR; omega
                  · have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
                have hle := sum_le_sum_of_subset (f := fun x => (g.ctx.A x).card) (subset_univ ({c, c'} ∪ g.ctx.Light))
                rw [sum_union hdisj1, sum_pair (mem_erase.mp hc'er).1.symm, h4] at hle
                have hAc'_card : (g.ctx.A c').card = 3 := by
                  rw [hAc'_eq]; have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
                omega
              have hsumL_eq : ∑ cL ∈ g.ctx.Light, (g.ctx.A cL).card =
                  ∑ v ∈ g.ctx.P, (g.ctx.Light.filter fun cL => v ∈ g.ctx.A cL).card := by
                trans ∑ cL ∈ g.ctx.Light, ∑ v ∈ g.ctx.P, if v ∈ g.ctx.A cL then 1 else 0
                · refine sum_congr rfl fun cL _ => ?_
                  rw [sum_boole, Nat.cast_id]; congr 1; ext v; constructor
                  · intro h; exact mem_filter.mpr ⟨g.ctx.hAsub cL h, h⟩
                  · intro h; exact (mem_filter.mp h).2
                · rw [sum_comm]; refine sum_congr rfl fun v _ => by rw [sum_boole, Nat.cast_id]
              have hs_L2 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.A cL).card = 2 := by
                have heq : g.ctx.Light.filter (fun cL => g.ctx.s ∈ g.ctx.A cL) = g.ctx.Light :=
                  eq_of_subset_of_card_le (filter_subset _ _) (by
                    have hsub : g.ctx.Light ⊆ g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.A cL := fun cL hcL =>
                      mem_filter.mpr ⟨hcL, hsL cL hcL (fun h => by
                        have := (card_pos (s := g.ctx.Light.filter fun x => g.ctx.s ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩
                    exact card_le_card hsub)
                rw [heq, hL2]
              have hv_Lcard : ∀ v ∈ g.ctx.P.erase g.ctx.s,
                  (g.ctx.Light.filter fun cL => v ∈ g.ctx.A cL).card = 2 - (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card :=
                fun v hve => by
                  have heq : g.ctx.Light.filter (fun cL => v ∈ g.ctx.A cL) = g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL := by
                    ext cL; constructor
                    · intro h; obtain ⟨hL, hA⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hL, g.ctx.not_mem_S_of_mem_A hA⟩
                    · intro h; obtain ⟨hL, hS⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hL, hvL v hve cL hL hS⟩
                  rw [heq]; have := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL); omega
              -- Sum over `P.erase s` of `|Light ∩ A⁻¹ v|` is `≤ 2`, so `∑_{v ∈ P.erase s} |Light ∩ inS v| ≥ 4`!
              have hsum_inS_ge4 : 4 ≤ ∑ v ∈ g.ctx.P.erase g.ctx.s, (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card := by
                have hadd := add_sum_erase g.ctx.P (fun v => (g.ctx.Light.filter fun cL => v ∈ g.ctx.A cL).card) g.ctx.hsP
                rw [hsumL_eq] at hsumL_le4
                have hsum2 : ∑ v ∈ g.ctx.P.erase g.ctx.s, ((g.ctx.Light.filter fun cL => v ∈ g.ctx.A cL).card +
                    (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card) = 6 := by
                  have her3 : (g.ctx.P.erase g.ctx.s).card = 3 := by
                    have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
                  calc _ = ∑ _v ∈ g.ctx.P.erase g.ctx.s, 2 := sum_congr rfl fun v hv => by
                        have hle2 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
                        rw [hv_Lcard v hv]; omega
                    _ = 6 := by simp [her3]
                rw [sum_add_distrib] at hsum2; omega
              -- Yet at least 2 vertices of `P.erase s` have `d4 = 1` (`inS_card = 1`), and the 3rd has `inS_card ≤ 2`!
              -- Even better: `∑_{v ∈ P.erase s} |Light ∩ inS v| ≤ 1 + 1 + 2 = 4`, so EQUALITY holds:
              -- both `d4 = 1` vertices lie in `w = 4` light colors (2 of them by `P_inter_S4_le1`), AND the 3rd has `|Light ∩ inS| = 2` (2 `w = 3` light colors!) — contradiction!
              have hne0_ge2 : 2 ≤ ((g.ctx.P.erase g.ctx.s).filter fun v => ¬ g.ctx.d4 v = 0).card := by
                have hsp := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun v => g.ctx.d4 v = 0)
                have heq : (g.ctx.P.erase g.ctx.s).filter (fun v => ¬ g.ctx.d4 v = 0) = g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0 := by
                  ext v; simp only [mem_filter, mem_erase]
                  exact ⟨fun ⟨⟨_, hP⟩, hne⟩ => ⟨hP, hne⟩, fun ⟨hP, hne⟩ => ⟨⟨fun h => hne (h ▸ hs4), hP⟩, hne⟩⟩
                rw [heq]; omega
              have hle_inS : ∀ v ∈ g.ctx.P.erase g.ctx.s,
                  (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ if g.ctx.d4 v = 0 then 2 else 1 := fun v hv => by
                have hvP := mem_of_mem_erase hv
                have hle : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
                  rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
                rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4', h3', _⟩ | ⟨h4', h3', _⟩ | ⟨h4', h3', _⟩ | ⟨h4', h3', _⟩ <;>
                  (split_ifs <;> omega)
              have hex_d40 : ((g.ctx.P.erase g.ctx.s).filter fun v => g.ctx.d4 v = 0).Nonempty := by
                apply card_pos.mp; by_contra h0; push Not at h0
                have hle3 : ∑ v ∈ g.ctx.P.erase g.ctx.s, (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 3 := by
                  have her3 : (g.ctx.P.erase g.ctx.s).card = 3 := by
                    have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her; omega
                  calc _ ≤ ∑ _v ∈ g.ctx.P.erase g.ctx.s, 1 := sum_le_sum fun v hv => by
                        have hne : g.ctx.d4 v ≠ 0 := fun h4' => by
                          have := (card_pos (s := (g.ctx.P.erase g.ctx.s).filter fun v => g.ctx.d4 v = 0)).mpr ⟨v, mem_filter.mpr ⟨hv, h4'⟩⟩; omega
                        have := hle_inS v hv; rw [if_neg hne] at this; exact this
                    _ = 3 := by simp [her3]
                omega
              obtain ⟨v3, hv3f⟩ := hex_d40
              have hv3er := (mem_filter.mp hv3f).1; have hv3_d4 := (mem_filter.mp hv3f).2
              -- Since `d4 s = 0` and `d4 v3 = 0`, `hw0_le2` forces ALL OTHER 2 vertices of `(P.erase s).erase v3` to have `d4 = 1`!
              have hall_d41 : ∀ v ∈ (g.ctx.P.erase g.ctx.s).erase v3, g.ctx.d4 v ≠ 0 := fun v hv h4' => by
                have hvP := mem_of_mem_erase (mem_of_mem_erase hv)
                have hv_ne3 := (mem_erase.mp hv).1; have hv_nes := (mem_erase.mp (mem_of_mem_erase hv)).1
                have hv3_nes := (mem_erase.mp hv3er).1
                have hsub : ({g.ctx.s, v3, v} : Block13) ⊆ g.ctx.P.filter fun x => g.ctx.d4 x = 0 := by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact mem_filter.mpr ⟨g.ctx.hsP, hs4⟩
                  · exact mem_filter.mpr ⟨mem_of_mem_erase hv3er, hv3_d4⟩
                  · exact mem_filter.mpr ⟨hvP, h4'⟩
                have h3 : ({g.ctx.s, v3, v} : Block13).card = 3 := by
                  rw [card_insert_of_notMem (by simp [hv3_nes.symm, hv_nes.symm]), card_pair hv_ne3.symm]
                have := h3.symm.trans_le (card_le_card hsub); omega
              have hadd3 := add_sum_erase (g.ctx.P.erase g.ctx.s) (fun v => (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card) hv3er
              have her2' : ((g.ctx.P.erase g.ctx.s).erase v3).card = 2 := by
                have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her
                rw [card_erase_of_mem hv3er, her, hP4]
              have hsum_rest_le2 : ∑ v ∈ (g.ctx.P.erase g.ctx.s).erase v3, (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 2 := by
                calc _ ≤ ∑ _v ∈ (g.ctx.P.erase g.ctx.s).erase v3, 1 := sum_le_sum fun v hv => by
                      have := hle_inS v (mem_of_mem_erase hv); rw [if_neg (hall_d41 v hv)] at this; exact this
                  _ = 2 := by simp [her2']
              have hv3_le2 : (g.ctx.Light.filter fun cL => v3 ∈ g.ctx.S cL).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
              have hv3_eq2 : (g.ctx.Light.filter fun cL => v3 ∈ g.ctx.S cL).card = 2 := by omega
              -- Hence BOTH light colors have `w = 3` (since `d4 v3 = 0`!), so NO `d4 = 1` vertex can lie in any light color!
              have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
                have heq : g.ctx.Light.filter (fun x => v3 ∈ g.ctx.S x) = g.ctx.Light :=
                  eq_of_subset_of_card_le (filter_subset _ _) (by omega)
                have hm : cL ∈ g.ctx.Light.filter fun x => v3 ∈ g.ctx.S x := heq.symm ▸ hcL
                exact g.ctx.w_eq3_of_mem_S_light_d4_0 hv3_d4 (mem_filter.mp hcL).2 (mem_filter.mp hm).2
              have hrest_0 : ∑ v ∈ (g.ctx.P.erase g.ctx.s).erase v3, (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := by
                refine sum_eq_zero fun v hv => ?_
                have hvP := mem_of_mem_erase (mem_of_mem_erase hv); have hne0 := hall_d41 v hv
                have hd3_0 : g.ctx.d3 v = 0 := by
                  rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, h3', _⟩ | ⟨h4', _, _⟩ <;>
                    first | exact absurd h4' hne0 | exact h3'
                by_contra hpos
                obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card)
                have h4' := g.ctx.w_eq4_of_mem_S_light_d3_0 hd3_0 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2
                have := hLw3 cL (mem_filter.mp hcL).1; omega
              omega
            · -- `|L ∩ S s| = 1`: `s ∈ S cLs` (`w cLs = 3`), `degR R s = 2, avail s c = 4`, `∃ c' ∈ H2.erase c` with `s ∉ A c', s ∉ S c'`, `A c' = P.erase s`!
              have hLs1 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 1 := by omega
              have havs_ge4 : 4 ≤ g.ctx.avail g.ctx.s c := by
                have h6 := hR_heavy c hcR
                by_cases hw6e : g.ctx.w c = 6
                · have := g.ctx.avail_ge_sub g.ctx.s c (g.ctx.not_mem_S_of_mem_A hsA); omega
                · have hb := g.avail_ge_w3_multi hs4 (by omega) (g.ctx.not_mem_S_of_mem_A hsA); rw [hLs1] at hb; split_ifs at hb <;> omega
              have hdeg2 : g.ctx.degR R g.ctx.s = 2 := by
                have := hav_le_deg g.ctx.s g.ctx.hsP
                dsimp only [Ctx6.need] at hs_degL; rw [if_pos rfl, hs10, hLs1] at hs_degL; omega
              have havs_4 : g.ctx.avail g.ctx.s c = 4 := by have := hav_le_deg g.ctx.s g.ctx.hsP; omega
              have hAinH : ((H2.erase c).filter fun x => g.ctx.s ∈ g.ctx.A x).card ≤ 1 := by
                have hdisj1 : Disjoint ({c} ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL))
                    ((H2.erase c).filter fun x => g.ctx.s ∈ g.ctx.A x) := disjoint_left.mpr fun x h1 h2 => by
                  have hxer := (mem_filter.mp h2).1
                  rcases mem_union.mp h1 with hc' | hL'
                  · exact (mem_erase.mp hxer).1 (mem_singleton.mp hc')
                  · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hxer).2).2).2; have := (mem_filter.mp (mem_filter.mp hL').1).2; omega
                have hdisj0L : Disjoint ({c} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) :=
                  disjoint_singleton_left.mpr fun h => by have := hR_heavy c hcR; have := (mem_filter.mp (mem_filter.mp h).1).2; omega
                have hsub : ({c} ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL)) ∪
                    ((H2.erase c).filter fun x => g.ctx.s ∈ g.ctx.A x) ⊆ univ.filter fun x => g.ctx.s ∈ g.ctx.A x :=
                  union_subset (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hsA⟩)
                    (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hsL cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
                    (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
                have hle := card_le_card hsub
                have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP; change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
                have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => g.ctx.s ∈ g.ctx.S cL)
                rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj0L, card_singleton, hdeg] at hle
                dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs10] at hle; omega
              obtain ⟨c', hc'f⟩ := card_pos.mp (by
                have := card_filter_add_card_filter_not (s := H2.erase c) (p := fun x => g.ctx.s ∈ g.ctx.A x); omega :
                0 < ((H2.erase c).filter fun x => g.ctx.s ∉ g.ctx.A x).card)
              have hc'er := (mem_filter.mp hc'f).1; have hsnotA' := (mem_filter.mp hc'f).2
              have hc'H2 := (mem_erase.mp hc'er).2
              have hsnotS' : g.ctx.s ∉ g.ctx.S c' := fun hS' => by
                obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card)
                have hne' : cL ≠ c' := fun h => by
                  have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this
                  have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
                have h2 : 2 ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card := by
                  calc 2 = ({cL, c'} : Finset (Fin 6)).card := (card_pair hne').symm
                    _ ≤ _ := card_le_card fun x hx => by
                      simp only [mem_insert, mem_singleton] at hx
                      rcases hx with rfl | rfl <;> [exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩; exact mem_filter.mpr ⟨mem_univ _, hS'⟩]
                have := g.ctx.inS_card g.ctx.s; omega
              have ⟨_, hwc'8, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
              have havs'_ge4 : 4 ≤ g.ctx.avail g.ctx.s c' := by
                by_cases hw6' : g.ctx.w c' ≤ 6
                · have := g.ctx.avail_ge_sub g.ctx.s c' hsnotS'; omega
                · have hb := g.avail_ge_w3_multi hs4 (by omega) hsnotS'; rw [hLs1] at hb; split_ifs at hb <;> omega
              have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP hsnotA').trans (by omega)
              have hsw := g.swap_nat g.ctx.hsP hsA (by omega) hsnotA' (by omega); rw [h4, havs_4] at hsw
              have hAc'_eq := (g.Ac_eq_erase_of_card3 g.ctx.hsP hsnotA' (by omega)).2
              have hvL := hP_er_usesL c' hc'er hAc'_eq
              -- Since `s ∈ S cLs` (`w cLs = 3`), `#{w=4 light} ≤ 1`, while `P.erase s` has `≥ 2` `d2 = 9` vertices!
              -- By `hd9_le_Lw4`, at least ONE `d2 = 9` vertex `v2 ∈ P.erase s` has `|Light ∩ inS v2| = 0`, so `v2` uses `c, c'` + BOTH light colors (`4 > 3 = need v2`)!
              have hLw4_le1 : (g.ctx.Light.filter fun cL => g.ctx.w cL = 4).card ≤ 1 := by
                obtain ⟨cLs, hcLs⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card)
                have hw3 := g.ctx.w_eq3_of_mem_S_light_d4_0 hs4 (mem_filter.mp (mem_filter.mp hcLs).1).2 (mem_filter.mp hcLs).2
                have hsub : g.ctx.Light.filter (fun cL => g.ctx.w cL = 4) ⊆ g.ctx.Light.erase cLs := fun cL hcL =>
                  mem_erase.mpr ⟨fun h => by have := (mem_filter.mp hcL).2; rw [h] at this; omega, (mem_filter.mp hcL).1⟩
                exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_filter.mp hcLs).1, hL2])
              have hd9_all_ge2 : 2 ≤ (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0).card := by
                have := card_filter_add_card_filter_not (s := g.ctx.P) (p := fun v => g.ctx.d4 v = 0); omega
              obtain ⟨v2, hv2⟩ := card_pos.mp (by
                have hle1 := hd9_le_Lw4.trans hLw4_le1
                have hdiff := card_sdiff_add_card_inter (g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0)
                  (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)
                have hinter : ((g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0) ∩
                    (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)).card ≤ 1 :=
                  (card_le_card inter_subset_right).trans hle1
                omega : 0 < ((g.ctx.P.filter fun v => ¬ g.ctx.d4 v = 0) \
                  (g.ctx.P.filter fun v => g.ctx.d2 v = 9 ∧ 1 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)).card)
              have hv2_in := (mem_sdiff.mp hv2).1; have hv2_out := (mem_sdiff.mp hv2).2
              have hv2P := (mem_filter.mp hv2_in).1; have hv2_ne0 := (mem_filter.mp hv2_in).2
              have hv2_nes : v2 ≠ g.ctx.s := fun h => hv2_ne0 (h ▸ hs4)
              have hv2_er : v2 ∈ g.ctx.P.erase g.ctx.s := mem_erase.mpr ⟨hv2_nes, hv2P⟩
              have hv2_9 : g.ctx.d2 v2 = 9 ∧ g.ctx.d3 v2 = 0 := by
                rcases g.ctx.P_bounds.2.2.1 v2 hv2P with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, h3', h9⟩ | ⟨h4', _, _⟩ <;>
                  first | exact absurd h4' hv2_ne0 | exact ⟨h9, h3'⟩
              have hv2_noSL : ∀ cL ∈ g.ctx.Light, v2 ∉ g.ctx.S cL := fun cL hcL hv2S => by
                have hw4 := g.ctx.w_eq4_of_mem_S_light_d3_0 hv2_9.2 (mem_filter.mp hcL).2 hv2S
                exact hv2_out (mem_filter.mpr ⟨hv2P, hv2_9.1, card_pos.mpr ⟨cL, mem_filter.mpr ⟨hcL, hv2S, hw4⟩⟩⟩)
              have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp h2).2; simp only [mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl
                · have := hR_heavy x hcR; omega
                · have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
              have hsubA : ({c, c'} : Finset (Fin 6)) ∪ g.ctx.Light ⊆ univ.filter fun x => v2 ∈ g.ctx.A x :=
                union_subset (fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact mem_filter.mpr ⟨mem_univ _, by rw [hAc_eqP]; exact hv2P⟩
                  · exact mem_filter.mpr ⟨mem_univ _, by rw [hAc'_eq]; exact hv2_er⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hvL v2 hv2_er cL hcL (hv2_noSL cL hcL)⟩)
              have hle := card_le_card hsubA
              have hdeg := g.ctx.hAdeg v2 hv2P; change (univ.filter fun x : Fin 6 => v2 ∈ g.ctx.A x).card = g.ctx.need v2 at hdeg
              rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc'er).1.symm, hL2, hdeg] at hle
              dsimp only [Ctx6.need] at hle; rw [if_neg hv2_nes, hv2_9.1] at hle; omega
          · -- `d2 s = 9` (`d4 s = 1, d3 s = 0, need s = 2`): `s ∈ S cLs` (`w cLs = 4`), `degR R s = 1`, `s ∉ A c', s ∉ S c'` for BOTH `c' ∈ H2.erase c`!
            have hinS_s : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card ≤ 1 := by
              have := g.ctx.inS_card g.ctx.s
              calc _ ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card :=
                    card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
                _ = 1 := by omega
            have hLs1 : (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card = 1 := by
              dsimp only [Ctx6.need] at hs_degL; rw [if_pos rfl, hs9] at hs_degL; omega
            have hdeg1 : g.ctx.degR R g.ctx.s = 1 := by dsimp only [Ctx6.need] at hs_degL; rw [if_pos rfl, hs9, hLs1] at hs_degL; omega
            have havs_le3 : g.ctx.avail g.ctx.s c ≤ 3 := by have := hav_le_deg g.ctx.s g.ctx.hsP; omega
            obtain ⟨cLs, hcLs⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card)
            have hcLs_L := (mem_filter.mp hcLs).1; have hs_inSL := (mem_filter.mp hcLs).2
            have hw4s := g.ctx.w_eq4_of_mem_S_light_d3_0 hs3 (mem_filter.mp hcLs_L).2 hs_inSL
            have hs_noH2 : ∀ c' ∈ H2.erase c, g.ctx.s ∉ g.ctx.A c' ∧ g.ctx.s ∉ g.ctx.S c' := fun c' hc' => by
              have hc'H2 := (mem_erase.mp hc').2
              refine ⟨fun hsA' => ?_, fun hsS' => ?_⟩
              · have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) :=
                  disjoint_left.mpr fun x h1 h2 => by
                    have := (mem_filter.mp (mem_filter.mp h2).1).2; simp only [mem_insert, mem_singleton] at h1
                    rcases h1 with rfl | rfl
                    · have := hR_heavy x hcR; omega
                    · have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
                have hsub : ({c, c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => g.ctx.s ∉ g.ctx.S cL) ⊆
                    univ.filter fun x => g.ctx.s ∈ g.ctx.A x := union_subset
                  (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
                  (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hsL cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
                have hle := card_le_card hsub
                have hdeg := g.ctx.hAdeg g.ctx.s g.ctx.hsP; change (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.A x).card = g.ctx.need g.ctx.s at hdeg
                have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => g.ctx.s ∈ g.ctx.S cL)
                rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hdeg] at hle
                dsimp only [Ctx6.need] at hle; rw [if_pos rfl, hs9] at hle; omega
              · have hne' : cLs ≠ c' := fun h => by
                  have := (mem_filter.mp hcLs_L).2; rw [h] at this; have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
                have h2 : 2 ≤ (univ.filter fun x : Fin 6 => g.ctx.s ∈ g.ctx.S x).card := by
                  calc 2 = ({cLs, c'} : Finset (Fin 6)).card := (card_pair hne').symm
                    _ ≤ _ := card_le_card fun x hx => by
                      simp only [mem_insert, mem_singleton] at hx
                      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
                have := g.ctx.inS_card g.ctx.s; omega
            obtain ⟨c₁', c₂', hne12', her2_eq⟩ := card_eq_two.mp her2
            have hc1'er : c₁' ∈ H2.erase c := her2_eq ▸ mem_insert_self c₁' {c₂'}
            have hc2'er : c₂' ∈ H2.erase c := her2_eq ▸ mem_insert_of_mem (mem_singleton_self c₂')
            have ⟨hm1', hw1'8, hcap1'⟩ := hH2 c₁' (mem_erase.mp (mem_erase.mp hc1'er).2).2 (mem_erase.mp (mem_erase.mp hc1'er).2).1
            have ⟨hm2', hw2'8, hcap2'⟩ := hH2 c₂' (mem_erase.mp (mem_erase.mp hc2'er).2).2 (mem_erase.mp (mem_erase.mp hc2'er).2).1
            have hadd := g.ctx.avail_add_avail g.ctx.s hne12' (hs_noH2 c₁' hc1'er).2 (hs_noH2 c₂' hc2'er).2
            rw [hm1', hm2', hs9] at hadd
            have hav1'_ge2 := g.ctx.avail_ge2_of_d2_ge9_w8 g.ctx.hsP (by omega) hw1'8 (hs_noH2 c₁' hc1'er).2
            have hav2'_ge2 := g.ctx.avail_ge2_of_d2_ge9_w8 g.ctx.hsP (by omega) hw2'8 (hs_noH2 c₂' hc2'er).2
            have hAc1'_le3 : (g.ctx.A c₁').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP (hs_noH2 c₁' hc1'er).1).trans (by omega)
            have hAc2'_le3 : (g.ctx.A c₂').card ≤ 3 := (g.Ac_le3_of_not_mem g.ctx.hsP (hs_noH2 c₂' hc2'er).1).trans (by omega)
            have hsw1 := g.swap_nat g.ctx.hsP hsA (by omega) (hs_noH2 c₁' hc1'er).1 (by omega)
            have hsw2 := g.swap_nat g.ctx.hsP hsA (by omega) (hs_noH2 c₂' hc2'er).1 (by omega)
            rw [h4] at hsw1 hsw2
            -- One of `c₁', c₂'` has `avail ≥ 3` → `A c' = P.erase s`, AND the other has `(A c'').card ≥ 2`,
            -- so `∑_{Light} |A cL| ≤ 11 - 4 - 3 - 2 = 2`!
            -- Meanwhile `s` uses `1` light color (`Light.erase cLs`), AND by `P_inter_S4_le1`, NO `v ∈ P.erase s` lies in `S cLs`,
            -- so ALL 3 vertices of `P.erase s` use `cLs` (by `hP_er_usesL`)! Giving `∑_{Light} |A cL| ≥ 1 + 3 = 4 > 2`, contradiction!
            have hex_eq : ∃ c' ∈ H2.erase c, g.ctx.A c' = g.ctx.P.erase g.ctx.s ∧ 5 ≤ (g.ctx.A c₁').card + (g.ctx.A c₂').card := by
              by_cases hav1_3 : 3 ≤ g.ctx.avail g.ctx.s c₁'
              · exact ⟨c₁', hc1'er, (g.Ac_eq_erase_of_card3 g.ctx.hsP (hs_noH2 c₁' hc1'er).1 (by omega)).2, by omega⟩
              · exact ⟨c₂', hc2'er, (g.Ac_eq_erase_of_card3 g.ctx.hsP (hs_noH2 c₂' hc2'er).1 (by omega)).2, by omega⟩
            obtain ⟨c', hc'er, hAc'_eq, hsum5⟩ := hex_eq
            have hvL := hP_er_usesL c' hc'er hAc'_eq
            have hAcLs_ge3 : 3 ≤ (g.ctx.A cLs).card := by
              have hsub : g.ctx.P.erase g.ctx.s ⊆ g.ctx.A cLs := fun v hve => by
                have hvP := mem_of_mem_erase hve; have hnes := (mem_erase.mp hve).1
                have hvnotS : v ∉ g.ctx.S cLs := fun hvS => by
                  have hle1 := g.ctx.P_inter_S4_le1 hw4s hw0_9
                  have hsub2 : ({v, g.ctx.s} : Block13) ⊆ g.ctx.P.filter fun x => x ∈ g.ctx.S cLs := by
                    intro x hx; simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl
                    · exact mem_filter.mpr ⟨hvP, hvS⟩
                    · exact mem_filter.mpr ⟨g.ctx.hsP, hs_inSL⟩
                  have := (card_pair hnes).symm.trans_le (card_le_card hsub2); omega
                exact hvL v hve cLs hcLs_L hvnotS
              have her := card_erase_of_mem g.ctx.hsP; change (g.ctx.P.erase g.ctx.s).card = g.ctx.P.card - 1 at her
              exact (by omega : 3 ≤ (g.ctx.P.erase g.ctx.s).card).trans (card_le_card hsub)
            obtain ⟨cLo, hcLo⟩ := card_pos.mp (by rw [card_erase_of_mem hcLs_L, hL2]; omega : 0 < (g.ctx.Light.erase cLs).card)
            have hcLo_ne := (mem_erase.mp hcLo).1; have hcLo_L := (mem_erase.mp hcLo).2
            have hsnotSLo : g.ctx.s ∉ g.ctx.S cLo := fun hsSLo => by
              have h2 : 2 ≤ (g.ctx.Light.filter fun cL => g.ctx.s ∈ g.ctx.S cL).card := by
                calc 2 = ({cLs, cLo} : Finset (Fin 6)).card := (card_pair hcLo_ne.symm).symm
                  _ ≤ _ := card_le_card fun x hx => by
                    simp only [mem_insert, mem_singleton] at hx
                    rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by assumption⟩
              omega
            have hAcLo_ge1 : 1 ≤ (g.ctx.A cLo).card := card_pos.mpr ⟨g.ctx.s, hsL cLo hcLo_L hsnotSLo⟩
            have hdisj : Disjoint ({c, c₁', c₂'} : Finset (Fin 6)) ({cLs, cLo} : Finset (Fin 6)) :=
              disjoint_left.mpr fun x h1 h2 => by
                have hxL : g.ctx.w x ≤ 4 := by
                  simp only [mem_insert, mem_singleton] at h2
                  rcases h2 with rfl | rfl
                  · exact (mem_filter.mp hcLs_L).2
                  · exact (mem_filter.mp hcLo_L).2
                simp only [mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl | rfl
                · have := hR_heavy x hcR; omega
                · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc1'er).2).2).2; omega
                · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc2'er).2).2).2; omega
            have hle := sum_le_sum_of_subset (f := fun x => (g.ctx.A x).card)
              (subset_univ (({c, c₁', c₂'} : Finset (Fin 6)) ∪ {cLs, cLo}))
            have hc_not12 : c ∉ ({c₁', c₂'} : Finset (Fin 6)) := fun h => by
              simp only [mem_insert, mem_singleton] at h
              rcases h with rfl | rfl
              · exact (mem_erase.mp hc1'er).1 rfl
              · exact (mem_erase.mp hc2'er).1 rfl
            rw [sum_union hdisj, sum_insert hc_not12, sum_pair hne12', sum_pair hcLo_ne.symm, h4] at hle; omega
          · omega
  -- Step 3: Now EVERY `c ∈ R ∩ H2` has `(A c).card ≤ 2` (so `b = 1, (A c).card = 2, B_c = A c`!), and `(A 0).card ≤ 3`!
  have hH2_le2 : ∀ c ∈ R, c ≠ 0 → (g.ctx.A c).card = 2 ∧
      ∀ v ∈ g.ctx.A c, g.ctx.avail v c ≤ g.ctx.degR R v ∧
        g.ctx.degR R v + 2 ≤ g.ctx.need v + (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ∧
        (∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL) := fun c hcR hc0 => by
    have hP4 := g.ctx.P_card_le4
    have hle4 : (g.ctx.A c).card ≤ 4 := (card_le_card (g.ctx.hAsub c)).trans hP4
    have hne3 := hH2_ne3 c hcR hc0; have hne4 := hH2_ne4 c hcR hc0
    obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness hcR (hstuck c hcR)
    have hb_ne0 : b ≠ 0 := fun h0 => by
      rw [h0] at hb_ge
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 0).card)
      exact hH2_no_b0 c hcR hc0 v (mem_filter.mp hv).1 (by have := (mem_filter.mp hv).2; omega)
    have hb1 : b = 1 := by omega
    have hAc2 : (g.ctx.A c).card = 2 := by omega
    rw [hb1] at hb_ge
    have hBeq : ((g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1) = g.ctx.A c :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hAc2]; exact hb_ge)
    refine ⟨hAc2, fun v hvA => ?_⟩
    have hvm : v ∈ (g.ctx.A c).filter fun v => g.ctx.avail v c + 1 ≤ g.ctx.degR R v + 1 := hBeq.symm ▸ hvA
    have hvb := (mem_filter.mp hvm).2
    have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) (by omega) hvA hvb; rw [hL2] at hdl
    exact ⟨by omega, hdl, fun cL hcL hvSL =>
      g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (b := 1) (by omega) (by omega) hvA hvb (mem_filter.mp hcL).2 hvSL⟩
  -- For EVERY `c ∈ R ∩ H2` and EVERY `v ∈ A c`: `v ∉ A c'` for all `c' ∈ Heavy \ R`, AND `degR R v = 2`, `avail v c = 2`!
  have hH2_no_out : ∀ c ∈ R, c ≠ 0 → ∀ v ∈ g.ctx.A c, ∀ c' ∈ g.ctx.Heavy, c' ∉ R → v ∉ g.ctx.A c' :=
    fun c hcR hc0 v hvA c' hc'H hc'notR hvA' => by
      have ⟨_, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
      have ⟨hav_le, _, hLuse⟩ := (hH2_le2 c hcR hc0).2 v hvA
      have hdisj1 : Disjoint (R.filter fun x => v ∈ g.ctx.A x) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
        disjoint_left.mpr fun x h1 h2 => by
          have := hR_heavy x (mem_filter.mp h1).1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      have hc'notU : c' ∉ (R.filter fun x => v ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact hc'notR (mem_filter.mp h1).1
        · have := (mem_filter.mp hc'H).2; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
      have hsub : insert c' ((R.filter fun x => v ∈ g.ctx.A x) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL)) ⊆
          univ.filter fun x => v ∈ g.ctx.A x := insert_subset (mem_filter.mpr ⟨mem_univ _, hvA'⟩)
        (union_subset (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩))
      have hle := card_le_card hsub
      have hvP := g.ctx.hAsub c hvA
      have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
      have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
      rw [card_insert_of_notMem hc'notU, card_union_of_disjoint hdisj1, hdeg] at hle
      change g.ctx.degR R v + _ + 1 ≤ _ at hle
      exact g.no_tight_w8_L2 hvP (hR_heavy c hcR) hwc8 (g.ctx.not_mem_S_of_mem_A hvA) (by omega)
  have hH2_deg2 : ∀ c ∈ R, c ≠ 0 → ∀ v ∈ g.ctx.A c, g.ctx.degR R v = 2 ∧ g.ctx.avail v c = 2 :=
    fun c hcR hc0 v hvA => by
      have ⟨hmc, hwc8, _⟩ := hH2 c (hR_subH hcR) hc0
      have ⟨hAc2, hB⟩ := hH2_le2 c hcR hc0
      have ⟨hav_le, hdl, hLuse⟩ := hB v hvA
      have hvP := g.ctx.hAsub c hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
      have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ g.ctx.d4 v + g.ctx.d3 v := by
        rw [← g.ctx.inS_card v]; exact card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
      have hav_sub := g.ctx.avail_ge_sub v c hvnotS
      have hP4 := g.ctx.P_card_le4
      rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · have hvs := g.ctx.hs00 v hvP h12; dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h12] at hdl; omega
      · by_cases hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0
        · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · have hav4 : 4 ≤ g.ctx.avail v c := by
            have h6 := hR_heavy c hcR
            by_cases hw6e : g.ctx.w c = 6
            · omega
            · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS; split_ifs at hb <;> omega
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hav2 := g.ctx.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc8 hvnotS
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      · have hdeg_pos := g.ctx.degR_pos_of_mem_A hcR hvA
        by_cases h2L : 2 ≤ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card
        · have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 h2L hwc8 hvnotS
          dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        · -- `|L ∩ S| = 1`: `degR = 1, avail = 1`, swap `v` to `c' ∈ H2.erase c` (`v ∉ A c', v ∉ S c'`, `avail ≥ 2`) → `A c' = P.erase v ∋ u`, `c' ∉ R`, contradicts `hH2_no_out`!
          have h1L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 := by
            dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          have hdeg1 : g.ctx.degR R v = 1 := by dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          have hav1 : g.ctx.avail v c = 1 := by have : 1 ≤ g.ctx.avail v c := g.ctx.hAval c v hvA; omega
          have hneed2 : g.ctx.need v = 2 := by dsimp only [Ctx6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
          have hnoA_other : ∀ c' ∈ H2.erase c, v ∉ g.ctx.A c' := fun c' hc' hvA' => by
            have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_filter.mp h2).1).2; simp only [mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl
                · have := hR_heavy x hcR; omega
                · have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hc').2).2).2; omega
            have hsub : ({c, c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
                univ.filter fun x => v ∈ g.ctx.A x := union_subset
              (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
            have hle := card_le_card hsub
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
            have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
            rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hdeg, hneed2] at hle; omega
          have her2 : (H2.erase c).card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc0, hR_subH hcR⟩), hH2_card]
          have hSinH : ((H2.erase c).filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
            have hdisj : Disjoint ((H2.erase c).filter fun x => v ∈ g.ctx.S x) (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp h1).1).2).2).2
                have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
            have hsub : ((H2.erase c).filter fun x => v ∈ g.ctx.S x) ∪ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆
                univ.filter fun x => v ∈ g.ctx.S x := union_subset
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, h1L, g.ctx.inS_card v] at hle; omega
          obtain ⟨c', hc'f⟩ := card_pos.mp (by
            have := card_filter_add_card_filter_not (s := H2.erase c) (p := fun x => v ∈ g.ctx.S x); omega :
            0 < ((H2.erase c).filter fun x => v ∉ g.ctx.S x).card)
          have hc'er := (mem_filter.mp hc'f).1; have hvnotS' := (mem_filter.mp hc'f).2
          have hvnotA' := hnoA_other c' hc'er
          have hc'H2 := (mem_erase.mp hc'er).2
          have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
          have hadd := g.ctx.avail_add_avail v (mem_erase.mp hc'er).1.symm hvnotS hvnotS'
          rw [hmc, hm', h8, hav1] at hadd
          have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
          have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); rw [hAc2, hav1] at hsw; omega
  -- Step 4: Rule out `2 ≤ (R ∩ H2).card`, `(R ∩ H2).card = 1`, and `(R ∩ H2).card = 0`!
  by_cases hRH2_ge2 : 2 ≤ (R.erase 0).card
  · -- Pick `c₁ ≠ c₂ ∈ R.erase 0`: `A c₁ = A c₂` contradicts `hno_two_w6`; `A c₁ ≠ A c₂` gives `w c₂ ≤ 7 ∧ w c₂ = 8`!
    obtain ⟨c₁, hc1e, c₂, hc2e, hne12⟩ := one_lt_card.mp (by omega : 1 < (R.erase 0).card)
    have hc1_0 := (mem_erase.mp hc1e).1; have hc1R := (mem_erase.mp hc1e).2
    have hc2_0 := (mem_erase.mp hc2e).1; have hc2R := (mem_erase.mp hc2e).2
    have ⟨hm1, hw1_8, hcap1⟩ := hH2 c₁ (hR_subH hc1R) hc1_0
    have ⟨hm2, hw2_8, hcap2⟩ := hH2 c₂ (hR_subH hc2R) hc2_0
    have hAc1_2 := (hH2_le2 c₁ hc1R hc1_0).1; have hAc2_2 := (hH2_le2 c₂ hc2R hc2_0).1
    by_cases heqA : g.ctx.A c₁ = g.ctx.A c₂
    · obtain ⟨v, hv1⟩ := card_pos.mp (by omega : 0 < (g.ctx.A c₁).card)
      have hv2 : v ∈ g.ctx.A c₂ := heqA ▸ hv1
      have hvP := g.ctx.hAsub c₁ hv1
      have hav1 := (hH2_deg2 c₁ hc1R hc1_0 v hv1).2; have hav2 := (hH2_deg2 c₂ hc2R hc2_0 v hv2).2
      have hadd := g.ctx.avail_add_avail v hne12 (g.ctx.not_mem_S_of_mem_A hv1) (g.ctx.not_mem_S_of_mem_A hv2)
      rw [hm1, hm2, hav1, hav2] at hadd
      have h8 : g.ctx.d2 v = 8 := by have : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2; omega
      have hd4_0 : g.ctx.d4 v = 0 := by
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
      have h2L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 2 := by
        have hdl := ((hH2_le2 c₁ hc1R hc1_0).2 v hv1).2.1
        have hd2 := (hH2_deg2 c₁ hc1R hc1_0 v hv1).1
        have hle2 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
        dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
      have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
        have heq : g.ctx.Light.filter (fun x => v ∈ g.ctx.S x) = g.ctx.Light :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hm : cL ∈ g.ctx.Light.filter fun x => v ∈ g.ctx.S x := heq.symm ▸ hcL
        exact g.ctx.w_eq3_of_mem_S_light_d4_0 hd4_0 (mem_filter.mp hcL).2 (mem_filter.mp hm).2
      have hw1_6 : g.ctx.w c₁ = 6 := by
        by_contra hne6
        have h6 := hR_heavy c₁ hc1R
        have hb := g.avail_ge_w3_multi hd4_0 (by omega) (g.ctx.not_mem_S_of_mem_A hv1); rw [h2L] at hb; split_ifs at hb <;> omega
      have hw2_6 : g.ctx.w c₂ = 6 := by
        by_contra hne6
        have h6 := hR_heavy c₂ hc2R
        have hb := g.avail_ge_w3_multi hd4_0 (by omega) (g.ctx.not_mem_S_of_mem_A hv2); rw [h2L] at hb; split_ifs at hb <;> omega
      have := hno_two_w6 hLw3 c₁ (mem_erase.mpr ⟨hc1_0, hR_subH hc1R⟩) c₂ (mem_erase.mpr ⟨hc2_0, hR_subH hc2R⟩) hne12 hw1_6; omega
    · -- `A c₁ ≠ A c₂`: pick `v ∈ A c₁ \ A c₂` → forces `w c₁ = 8 ∧ w c₂ ≤ 7`; symmetrically `u ∈ A c₂ \ A c₁` → `w c₂ = 8`!
      have hdiff_imp : ∀ x ∈ R.erase 0, ∀ y ∈ R.erase 0, x ≠ y → (g.ctx.A x \ g.ctx.A y).Nonempty →
          g.ctx.w x = 8 ∧ g.ctx.w y ≤ 7 := fun x hx y hy hxy hne_diff => by
        obtain ⟨v, hvsd⟩ := hne_diff
        have hvAx := (mem_sdiff.mp hvsd).1; have hvnotAy := (mem_sdiff.mp hvsd).2
        have hx0 := (mem_erase.mp hx).1; have hxR := (mem_erase.mp hx).2
        have hy0 := (mem_erase.mp hy).1; have hyR := (mem_erase.mp hy).2
        have ⟨hmx, hwx8, _⟩ := hH2 x (hR_subH hxR) hx0
        have ⟨hmy, hwy8, hcapy⟩ := hH2 y (hR_subH hyR) hy0
        have hAx2 := (hH2_le2 x hxR hx0).1; have hAy2 := (hH2_le2 y hyR hy0).1
        have ⟨hdeg2, hav2⟩ := hH2_deg2 x hxR hx0 v hvAx
        have hdl := ((hH2_le2 x hxR hx0).2 v hvAx).2.1
        have hvP := g.ctx.hAsub x hvAx; have hvnotSx := g.ctx.not_mem_S_of_mem_A hvAx
        -- Must have `v ∈ S y` (else `avail v y ≥ 3 ⇒ swap_nat v x y` gives `(A y).card ≥ 3`, contradicting `hAy2`!)
        have hvSy : v ∈ g.ctx.S y := by
          by_contra hvnotSy
          have hav_y3 : 3 ≤ g.ctx.avail v y := by
            by_cases h8 : g.ctx.d2 v = 8
            · have hd4_0 : g.ctx.d4 v = 0 := by
                rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
              have h2L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 2 := by
                have hle2 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
                dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
              have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
                have heq : g.ctx.Light.filter (fun z => v ∈ g.ctx.S z) = g.ctx.Light :=
                  eq_of_subset_of_card_le (filter_subset _ _) (by omega)
                have hm : cL ∈ g.ctx.Light.filter fun z => v ∈ g.ctx.S z := heq.symm ▸ hcL
                exact g.ctx.w_eq3_of_mem_S_light_d4_0 hd4_0 (mem_filter.mp hcL).2 (mem_filter.mp hm).2
              have hwx6 : g.ctx.w x = 6 := by
                by_contra hne6; have h6 := hR_heavy x hxR
                have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvnotSx; rw [h2L] at hb; split_ifs at hb <;> omega
              have hwy7 := hno_two_w6 hLw3 x (mem_erase.mpr ⟨hx0, hR_subH hxR⟩) y (mem_erase.mpr ⟨hy0, hR_subH hyR⟩) hxy hwx6
              have hb := g.avail_ge_w3_multi hd4_0 hwy7 hvnotSy; rw [h2L] at hb; split_ifs at hb <;> omega
            · have h9ge : 9 ≤ g.ctx.d2 v := by have : 8 ≤ g.ctx.d2 v := (mem_filter.mp hvP).2; omega
              have hadd := g.ctx.avail_add_avail v hxy hvnotSx hvnotSy; rw [hmx, hmy, hav2] at hadd; omega
          have hsw := g.swap_nat hvP hvAx (by omega) hvnotAy (by omega); rw [hAx2, hAy2, hav2] at hsw; omega
        -- Since `v ∈ S y`, `v` cannot have `d2 v = 8` (`|L ∩ S| = 2`) or `d2 v = 9` (`|L ∩ S| = 1`), so `d2 v = 10` (`d4 = 0, d3 = 1`)!
        have hv10 : g.ctx.d2 v = 10 ∧ g.ctx.d4 v = 0 := by
          have hinS_le : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card + 1 ≤ g.ctx.d4 v + g.ctx.d3 v := by
            have hdisj : Disjoint ({y} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) :=
              disjoint_singleton_left.mpr fun h => by have := hR_heavy y hyR; have := (mem_filter.mp (mem_filter.mp h).1).2; omega
            have hsub : ({y} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆
                univ.filter fun z => v ∈ g.ctx.S z := union_subset
              (fun z hz => by rw [mem_singleton.mp hz]; exact mem_filter.mpr ⟨mem_univ _, hvSy⟩)
              (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩)
            have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_singleton, g.ctx.inS_card v] at hle; omega
          rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨_, _, h12⟩ | ⟨h4, _, h10⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
          · have := g.ctx.avail_ge_sub v x hvnotSx; omega
          · exact ⟨h10, h4⟩
          · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
          · dsimp only [Ctx6.need] at hdl; split_ifs at hdl <;> omega
        have hwx_eq8 : g.ctx.w x = 8 := by have := g.ctx.avail_ge_sub v x hvnotSx; omega
        have hwy_le7 : g.ctx.w y ≤ 7 := by
          by_contra hgt
          have hwy_eq8 : g.ctx.w y = 8 := by omega
          have hby_0 : g.ctx.b y = 0 := by have := g.ctx.hw_eq y; have := g.ctx.ha_le2 y; omega
          have hSy := hvSy; rw [g.ctx.hS_def y, mem_biUnion] at hSy
          obtain ⟨A, hAf, hvA'⟩ := hSy
          have hAL := (mem_L3_filter g.ctx.hL3_def A).1; have hA3 := (mem_L3_filter g.ctx.hL3_def A).2
          have hA4 := g.ctx.hb4 A.1 hAL
          by_cases hcard4 : A.1.card = 4
          · have : 1 ≤ g.ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL, hcard4, hvA'⟩⟩; omega
          · have : 1 ≤ g.ctx.b y := by
              rw [g.ctx.hb_def y]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, by omega⟩⟩
            omega
        exact ⟨hwx_eq8, hwy_le7⟩
      have hne1 : (g.ctx.A c₁ \ g.ctx.A c₂).Nonempty := by
        by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
        exact heqA (eq_of_subset_of_card_le hempty (by omega))
      have hne2 : (g.ctx.A c₂ \ g.ctx.A c₁).Nonempty := by
        by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
        exact heqA (eq_of_subset_of_card_le hempty (by omega)).symm
      have h1 := hdiff_imp c₁ hc1e c₂ hc2e hne12 hne1
      have h2 := hdiff_imp c₂ hc2e c₁ hc1e hne12.symm hne2
      omega
  · -- Now `(R.erase 0).card ≤ 1`!
    by_cases hRH2_1 : (R.erase 0).card = 1
    · -- `R ∩ H2 = {c₁}`, `|A c₁| = 2`, every `v ∈ A c₁` has `degR = 2, avail = 2`, and uses NO color in `H2.erase c₁` (2 colors)!
      obtain ⟨c₁, hc1eq⟩ := card_eq_one.mp hRH2_1
      have hc1e : c₁ ∈ R.erase 0 := hc1eq ▸ mem_singleton_self c₁
      have hc1_0 := (mem_erase.mp hc1e).1; have hc1R := (mem_erase.mp hc1e).2
      have ⟨hm1, hw1_8, _⟩ := hH2 c₁ (hR_subH hc1R) hc1_0
      have hAc1_2 := (hH2_le2 c₁ hc1R hc1_0).1
      obtain ⟨v₁, v₂, hv12, hAc1_eq⟩ := card_eq_two.mp hAc1_2
      have hv1A : v₁ ∈ g.ctx.A c₁ := hAc1_eq ▸ mem_insert_self v₁ {v₂}
      have hv2A : v₂ ∈ g.ctx.A c₁ := hAc1_eq ▸ mem_insert_of_mem (mem_singleton_self v₂)
      have hv1P := g.ctx.hAsub c₁ hv1A; have hv2P := g.ctx.hAsub c₁ hv2A
      have ⟨hdeg1, hav1⟩ := hH2_deg2 c₁ hc1R hc1_0 v₁ hv1A
      have hdl1 := ((hH2_le2 c₁ hc1R hc1_0).2 v₁ hv1A).2.1
      have hnotR_er : ∀ c' ∈ H2.erase c₁, c' ∉ R := fun c' hc' hc'R => by
        have hm : c' ∈ R.erase 0 := mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hc').2).1, hc'R⟩
        rw [hc1eq] at hm; exact (mem_erase.mp hc').1 (mem_singleton.mp hm)
      have hv1_noH2 : ∀ c' ∈ H2.erase c₁, v₁ ∉ g.ctx.A c' := fun c' hc' =>
        hH2_no_out c₁ hc1R hc1_0 v₁ hv1A c' (mem_erase.mp (mem_erase.mp hc').2).2 (hnotR_er c' hc')
      have hv2_noH2 : ∀ c' ∈ H2.erase c₁, v₂ ∉ g.ctx.A c' := fun c' hc' =>
        hH2_no_out c₁ hc1R hc1_0 v₂ hv2A c' (mem_erase.mp (mem_erase.mp hc').2).2 (hnotR_er c' hc')
      have her2 : (H2.erase c₁).card = 2 := by rw [card_erase_of_mem (mem_erase.mpr ⟨hc1_0, hR_subH hc1R⟩), hH2_card]
      have hv1_notS1 := g.ctx.not_mem_S_of_mem_A hv1A
      have hP4 := g.ctx.P_card_le4
      -- Every `c' ∈ H2.erase c₁` has `v₁, v₂ ∉ A c'`, so `(A c').card ≤ 2`!
      have hAc'_le2 : ∀ c' ∈ H2.erase c₁, (g.ctx.A c').card ≤ 2 := fun c' hc' => by
        have hsub : g.ctx.A c' ⊆ (g.ctx.P.erase v₁).erase v₂ := fun u hu =>
          mem_erase.mpr ⟨fun h => hv2_noH2 c' hc' (h ▸ hu), mem_erase.mpr ⟨fun h => hv1_noH2 c' hc' (h ▸ hu), g.ctx.hAsub c' hu⟩⟩
        have her1 := card_erase_of_mem hv1P; change (g.ctx.P.erase v₁).card = g.ctx.P.card - 1 at her1
        have hv2er : v₂ ∈ g.ctx.P.erase v₁ := mem_erase.mpr ⟨hv12.symm, hv2P⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv2er, her1]; omega)
      -- Pick `c' ∈ H2.erase c₁` with `v₁ ∉ S c'` and `avail v₁ c' ≥ 3` → `swap_nat v₁ c₁ c'` gives `(A c').card ≥ 3`, contradiction!
      rcases g.ctx.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · have := g.ctx.avail_ge_sub v₁ c₁ hv1_notS1; omega
      · -- `d2 v₁ = 10`: `inS_card = 1`, so `∃ c' ∈ H2.erase c₁` with `v₁ ∉ S c'`, `avail v₁ c' ≥ 4`!
        have hSinH : ((H2.erase c₁).filter fun x => v₁ ∈ g.ctx.S x).card ≤ 1 := by
          have := g.ctx.inS_card v₁
          calc _ ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.S x).card :=
                card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
            _ = 1 := by omega
        obtain ⟨c', hc'f⟩ := card_pos.mp (by
          have := card_filter_add_card_filter_not (s := H2.erase c₁) (p := fun x => v₁ ∈ g.ctx.S x); omega :
          0 < ((H2.erase c₁).filter fun x => v₁ ∉ g.ctx.S x).card)
        have hc'er := (mem_filter.mp hc'f).1; have hv1notS' := (mem_filter.mp hc'f).2
        have hc'H2 := (mem_erase.mp hc'er).2
        have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
        have hadd := g.ctx.avail_add_avail v₁ (mem_erase.mp hc'er).1.symm hv1_notS1 hv1notS'
        rw [hm1, hm', h10, hav1] at hadd
        have hle2 := hAc'_le2 c' hc'er
        have hsw := g.swap_nat hv1P hv1A (by omega) (hv1_noH2 c' hc'er) (by omega); rw [hAc1_2, hav1] at hsw; omega
      · -- `d2 v₁ = 9`: `|L ∩ S| = 1`, so `v₁ ∉ S c'` for ALL `c' ∈ H2.erase c₁`, `avail v₁ c' ≥ 3`!
        have h1L : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 1 := by
          have hle1 : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card ≤ 1 := by
            have := g.ctx.inS_card v₁
            calc _ ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.S x).card :=
                  card_le_card fun cL hcL => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩
              _ = 1 := by omega
          dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
        obtain ⟨c', hc'er⟩ := card_pos.mp (by omega : 0 < (H2.erase c₁).card)
        have hc'H2 := (mem_erase.mp hc'er).2
        have hv1notS' : v₁ ∉ g.ctx.S c' := fun hS' => by
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card)
          have hne' : cL ≠ c' := fun h => by
            have := (mem_filter.mp (mem_filter.mp hcL).1).2; rw [h] at this
            have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; omega
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v₁ ∈ g.ctx.S x).card := by
            calc 2 = ({cL, c'} : Finset (Fin 6)).card := (card_pair hne').symm
              _ ≤ _ := card_le_card fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl <;> [exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hcL).2⟩; exact mem_filter.mpr ⟨mem_univ _, hS'⟩]
          have := g.ctx.inS_card v₁; omega
        have ⟨hm', _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
        have hadd := g.ctx.avail_add_avail v₁ (mem_erase.mp hc'er).1.symm hv1_notS1 hv1notS'
        rw [hm1, hm', h9, hav1] at hadd
        have hle2 := hAc'_le2 c' hc'er
        have hsw := g.swap_nat hv1P hv1A (by omega) (hv1_noH2 c' hc'er) (by omega); rw [hAc1_2, hav1] at hsw; omega
      · -- `d2 v₁ = 8`: `|L ∩ S| = 2`, `w c₁ = 6`, `w 4 = w 5 = 3`, `c' ∈ H2.erase c₁` has `w c' ≥ 7`, `avail v₁ c' ≥ 3`!
        have h2L : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card = 2 := by
          have hle2 : (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL).card ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
          dsimp only [Ctx6.need] at hdl1; split_ifs at hdl1 <;> omega
        have hLw3 : ∀ cL ∈ g.ctx.Light, g.ctx.w cL = 3 := fun cL hcL => by
          have heq : g.ctx.Light.filter (fun z => v₁ ∈ g.ctx.S z) = g.ctx.Light :=
            eq_of_subset_of_card_le (filter_subset _ _) (by omega)
          have hm : cL ∈ g.ctx.Light.filter fun z => v₁ ∈ g.ctx.S z := heq.symm ▸ hcL
          exact g.ctx.w_eq3_of_mem_S_light_d4_0 h4 (mem_filter.mp hcL).2 (mem_filter.mp hm).2
        have hw1_6 : g.ctx.w c₁ = 6 := by
          by_contra hne6; have h6 := hR_heavy c₁ hc1R
          have hb := g.avail_ge_w3_multi h4 (by omega) hv1_notS1; rw [h2L] at hb; split_ifs at hb <;> omega
        obtain ⟨c', hc'er⟩ := card_pos.mp (by omega : 0 < (H2.erase c₁).card)
        have hc'H2 := (mem_erase.mp hc'er).2
        have hv1notS' : v₁ ∉ g.ctx.S c' := fun hS' => by
          have hdisj : Disjoint ({c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) :=
            disjoint_singleton_left.mpr fun h => by
              have := (mem_filter.mp (mem_erase.mp hc'H2).2).2; have := (mem_filter.mp (mem_filter.mp h).1).2; omega
          have hsub : ({c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v₁ ∈ g.ctx.S cL) ⊆
              univ.filter fun x => v₁ ∈ g.ctx.S x := union_subset
            (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hS'⟩)
            (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, card_singleton, h2L, g.ctx.inS_card v₁] at hle; omega
        have hwc'_7 := hno_two_w6 hLw3 c₁ (mem_erase.mpr ⟨hc1_0, hR_subH hc1R⟩) c' hc'H2 (mem_erase.mp hc'er).1.symm hw1_6
        have ⟨_, _, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
        have hav3 : 3 ≤ g.ctx.avail v₁ c' := by
          have hb := g.avail_ge_w3_multi h4 hwc'_7 hv1notS'; rw [h2L] at hb; split_ifs at hb <;> omega
        have hle2 := hAc'_le2 c' hc'er
        have hsw := g.swap_nat hv1P hv1A (by omega) (hv1_noH2 c' hc'er) (by omega); rw [hAc1_2, hav1] at hsw; omega
    · -- `(R.erase 0).card = 0`: `R = {0}`, `(A 0).card = 3`, `w 0 = 9`, `b ≤ 2`, `avail v 0 ≤ 2` for `v ∈ B_0`!
      have hReq : R = {0} := by
        have h0 : (R.erase 0).card = 0 := by omega
        have hsub : R ⊆ {0} := fun c hc => by
          by_contra hne
          have := card_pos.mpr ⟨c, mem_erase.mpr ⟨mem_singleton.not.mp hne, hc⟩⟩; omega
        have hRpos : 0 < R.card := by
          by_contra h0'; push Not at h0'
          rw [card_eq_zero.mp (by omega : R.card = 0)] at hPR3; simp only [Ctx6.PR, biUnion_empty, card_empty] at hPR3; omega
        exact eq_of_subset_of_card_le hsub (by rw [card_singleton]; omega)
      have h0R : (0 : Fin 6) ∈ R := hReq ▸ mem_singleton_self 0
      have hA0_eq : g.ctx.A 0 = g.ctx.PR R := by dsimp only [Ctx6.PR]; rw [hReq, singleton_biUnion]
      have hP4_le := g.ctx.P_card_le4
      have hA0_3 : (g.ctx.A 0).card = 3 := by
        have hge3 : 3 ≤ (g.ctx.A 0).card := by rw [hA0_eq]; exact hPR3
        have hle4 : (g.ctx.A 0).card ≤ 4 := (card_le_card (g.ctx.hAsub 0)).trans hP4_le
        have hne4 := hA0_ne4 h0R; omega
      have hw0_9e : g.ctx.w 0 = 9 := by have := g.ctx.hAcap 0; omega
      have hdeg1 : ∀ v ∈ g.ctx.A 0, g.ctx.degR R v = 1 := fun v hv => by
        dsimp only [Ctx6.degR]; rw [hReq, filter_singleton, if_pos hv, card_singleton]
      obtain ⟨b, hb_lt, hb_ge⟩ := g.ctx.stuck_witness h0R (hstuck 0 h0R)
      let B0 := (g.ctx.A 0).filter fun v => g.ctx.avail v 0 + 1 ≤ g.ctx.degR R v + b
      have hb_ge1 : 1 ≤ b := by
        by_contra h0; have hb0 : b = 0 := by omega
        rw [hb0] at hb_ge
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.ctx.A 0).filter fun v => g.ctx.avail v 0 + 1 ≤ g.ctx.degR R v + 0).card)
        have hvA := (mem_filter.mp hv).1; have h1 : 1 ≤ g.ctx.avail v 0 := g.ctx.hAval 0 v hvA
        have := hdeg1 v hvA; have := (mem_filter.mp hv).2; omega
      -- Every `v ∈ B0` has `b = 2` and `d4 v = 0`, AND `v = s` is impossible when `P.card = 3`!
      have hB0_props : ∀ v ∈ B0, b = 2 ∧ g.ctx.d4 v = 0 ∧ (v = g.ctx.s → g.ctx.P.card = 4) := fun v hv => by
        have hvA := (mem_filter.mp hv).1; have hvb := (mem_filter.mp hv).2
        have hvP := g.ctx.hAsub 0 hvA; have hvnotS := g.ctx.not_mem_S_of_mem_A hvA
        have hd1 := hdeg1 v hvA
        have hdl := g.degR_add_light_le hR_heavy (by omega) hb_lt hvA hvb; rw [hL2, hd1] at hdl
        have hLuse : ∀ cL ∈ g.ctx.Light, v ∉ g.ctx.S cL → v ∈ g.ctx.A cL := fun cL hcL hvSL =>
          g.ctx.stuck_uses_all_light (R := R) g.hcA g.hcAv g.hfix (by omega) hb_lt hvA hvb (mem_filter.mp hcL).2 hvSL
        have hbon := g.avail_ge_bonus_m3 hw0_9 hvnotS; have hspL := g.light_inS_split v
        rcases g.ctx.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
        · have := g.ctx.avail_ge_sub v 0 hvnotS; omega
        · -- `d2 v = 10`: `|L ∩ S| = 0`, `|H2 ∩ A⁻¹ v| ≤ 1` (`0` if `v = s`), `|H2 ∩ S v| ≤ 1`!
          have hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := by
            by_contra hpos; omega
          have hAinH2 : (H2.filter fun x => v ∈ g.ctx.A x).card ≤ if v = g.ctx.s then 0 else 1 := by
            have hdisj1 : Disjoint ({(0 : Fin 6)} ∪ g.ctx.Light) (H2.filter fun x => v ∈ g.ctx.A x) :=
              disjoint_left.mpr fun x h1 h2 => by
                have hxH2 := (mem_filter.mp h2).1
                rcases mem_union.mp h1 with h0' | hL'
                · exact (mem_erase.mp hxH2).1 (mem_singleton.mp h0')
                · have := (mem_filter.mp (mem_erase.mp hxH2).2).2; have := (mem_filter.mp hL').2; omega
            have hdisj0L : Disjoint ({(0 : Fin 6)} : Finset (Fin 6)) g.ctx.Light :=
              disjoint_singleton_left.mpr fun h => by have := (mem_filter.mp h).2; omega
            have hsub : ({(0 : Fin 6)} ∪ g.ctx.Light) ∪ (H2.filter fun x => v ∈ g.ctx.A x) ⊆ univ.filter fun x => v ∈ g.ctx.A x :=
              union_subset (union_subset (fun x hx => by rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨mem_univ _, hvA⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                  have := (card_pos (s := g.ctx.Light.filter fun x => v ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩))
                (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
            rw [card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj0L, card_singleton, hL2, hdeg] at hle
            dsimp only [Ctx6.need] at hle; split_ifs at hle ⊢ <;> omega
          have hSinH2 : (H2.filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
            have := g.ctx.inS_card v
            calc _ ≤ (univ.filter fun x : Fin 6 => v ∈ g.ctx.S x).card :=
                  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
              _ = 1 := by omega
          have hb2 : b = 2 := by
            have hA1 : (H2.filter fun x => v ∈ g.ctx.A x).card ≤ 1 := by split_ifs at hAinH2 <;> omega
            obtain ⟨c', hc's⟩ := card_pos.mp (by
              have hsub : (H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x) ⊆ H2 :=
                union_subset (filter_subset _ _) (filter_subset _ _)
              have hle := (card_union_le (H2.filter fun x => v ∈ g.ctx.A x) (H2.filter fun x => v ∈ g.ctx.S x)).trans (by omega : _ ≤ 2)
              rw [card_sdiff_of_subset hsub]; omega :
              0 < (H2 \ ((H2.filter fun x => v ∈ g.ctx.A x) ∪ (H2.filter fun x => v ∈ g.ctx.S x))).card)
            have hc'H2 := (mem_sdiff.mp hc's).1; have hnotU := (mem_sdiff.mp hc's).2
            have hvnotA' : v ∉ g.ctx.A c' := fun h => hnotU (mem_union_left _ (mem_filter.mpr ⟨hc'H2, h⟩))
            have hvnotS' : v ∉ g.ctx.S c' := fun h => hnotU (mem_union_right _ (mem_filter.mpr ⟨hc'H2, h⟩))
            have ⟨_, hwc'8, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
            have hav' : 2 ≤ g.ctx.avail v c' := by have := g.ctx.avail_ge_sub v c' hvnotS'; omega
            have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotA').trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) hvnotA' (by omega); rw [hA0_3] at hsw; omega
          refine ⟨hb2, h4, fun hvs => ?_⟩
          rw [if_pos hvs] at hAinH2
          have hnoA : ∀ c' ∈ H2, v ∉ g.ctx.A c' := fun c' hc' hvA' => by
            have := (card_pos (s := H2.filter fun x => v ∈ g.ctx.A x)).mpr ⟨c', mem_filter.mpr ⟨hc', hvA'⟩⟩; omega
          obtain ⟨c₁, hc1f, c₂, hc2f, hne12⟩ := one_lt_card.mp (by
            have := card_filter_add_card_filter_not (s := H2) (p := fun x => v ∈ g.ctx.S x); omega :
            1 < (H2.filter fun x => v ∉ g.ctx.S x).card)
          have hc1H2 := (mem_filter.mp hc1f).1; have hvnotS1 := (mem_filter.mp hc1f).2
          have hc2H2 := (mem_filter.mp hc2f).1; have hvnotS2 := (mem_filter.mp hc2f).2
          have ⟨hm1, _, hcap1⟩ := hH2 c₁ (mem_erase.mp hc1H2).2 (mem_erase.mp hc1H2).1
          have ⟨hm2, _, hcap2⟩ := hH2 c₂ (mem_erase.mp hc2H2).2 (mem_erase.mp hc2H2).1
          have hadd := g.ctx.avail_add_avail v hne12 hvnotS1 hvnotS2; rw [hm1, hm2, h10] at hadd
          by_cases hav1_3 : 3 ≤ g.ctx.avail v c₁
          · have hAc1_3 : (g.ctx.A c₁).card ≤ 3 := (g.Ac_le3_of_not_mem hvP (hnoA c₁ hc1H2)).trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) (hnoA c₁ hc1H2) (by omega); rw [hA0_3] at hsw
            exact (g.Ac_eq_erase_of_card3 hvP (hnoA c₁ hc1H2) (by omega)).1
          · have hav2_3 : 3 ≤ g.ctx.avail v c₂ := by omega
            have hAc2_3 : (g.ctx.A c₂).card ≤ 3 := (g.Ac_le3_of_not_mem hvP (hnoA c₂ hc2H2)).trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) (hnoA c₂ hc2H2) (by omega); rw [hA0_3] at hsw
            exact (g.Ac_eq_erase_of_card3 hvP (hnoA c₂ hc2H2) (by omega)).1
        · -- `d2 v = 9`: `|L ∩ S| = 0`, `v ∉ A c'` for ALL `c' ∈ H2`, `∃ c₁ ≠ c₂ ∈ H2` outside `S`, `max avail ≥ 3` → contradiction!
          have hc3_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card = 0 := by
            by_contra hpos
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 3).card)
            have := g.ctx.w_eq4_of_mem_S_light_d3_0 h3 (mem_filter.mp (mem_filter.mp hcL).1).2 (mem_filter.mp hcL).2.1
            have := (mem_filter.mp hcL).2.2; omega
          have hL0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 0 := by omega
          have hnoA : ∀ c' ∈ H2, v ∉ g.ctx.A c' := fun c' hc' hvA' => by
            have hdisj : Disjoint ({(0 : Fin 6), c'} : Finset (Fin 6)) g.ctx.Light := disjoint_left.mpr fun x h1 h2 => by
              have := (mem_filter.mp h2).2; simp only [mem_insert, mem_singleton] at h1
              rcases h1 with rfl | rfl
              · omega
              · have := (mem_filter.mp (mem_erase.mp hc').2).2; omega
            have hsub : ({(0 : Fin 6), c'} : Finset (Fin 6)) ∪ g.ctx.Light ⊆ univ.filter fun x => v ∈ g.ctx.A x :=
              union_subset (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
                (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL hcL (fun h => by
                  have := (card_pos (s := g.ctx.Light.filter fun x => v ∈ g.ctx.S x)).mpr ⟨cL, mem_filter.mpr ⟨hcL, h⟩⟩; omega)⟩)
            have hle := card_le_card hsub
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
            rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hL2, hdeg] at hle
            dsimp only [Ctx6.need] at hle; split_ifs at hle <;> omega
          have hSinH2 : (H2.filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
            have := g.ctx.inS_card v
            calc _ ≤ (univ.filter fun x : Fin 6 => v ∈ g.ctx.S x).card :=
                  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
              _ = 1 := by omega
          obtain ⟨c₁, hc1f, c₂, hc2f, hne12⟩ := one_lt_card.mp (by
            have := card_filter_add_card_filter_not (s := H2) (p := fun x => v ∈ g.ctx.S x); omega :
            1 < (H2.filter fun x => v ∉ g.ctx.S x).card)
          have hc1H2 := (mem_filter.mp hc1f).1; have hvnotS1 := (mem_filter.mp hc1f).2
          have hc2H2 := (mem_filter.mp hc2f).1; have hvnotS2 := (mem_filter.mp hc2f).2
          have ⟨hm1, _, hcap1⟩ := hH2 c₁ (mem_erase.mp hc1H2).2 (mem_erase.mp hc1H2).1
          have ⟨hm2, _, hcap2⟩ := hH2 c₂ (mem_erase.mp hc2H2).2 (mem_erase.mp hc2H2).1
          have hadd := g.ctx.avail_add_avail v hne12 hvnotS1 hvnotS2; rw [hm1, hm2, h9] at hadd
          by_cases hav1_3 : 3 ≤ g.ctx.avail v c₁
          · have hAc1_3 : (g.ctx.A c₁).card ≤ 3 := (g.Ac_le3_of_not_mem hvP (hnoA c₁ hc1H2)).trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) (hnoA c₁ hc1H2) (by omega); rw [hA0_3] at hsw; omega
          · have hav2_3 : 3 ≤ g.ctx.avail v c₂ := by omega
            have hAc2_3 : (g.ctx.A c₂).card ≤ 3 := (g.Ac_le3_of_not_mem hvP (hnoA c₂ hc2H2)).trans (by omega)
            have hsw := g.swap_nat hvP hvA (by omega) (hnoA c₂ hc2H2) (by omega); rw [hA0_3] at hsw; omega
        · -- `d2 v = 8`: `v = s` impossible (`|L ∩ S| = 2 ⇒ avail v 0 ≥ 5`), `v ≠ s ⇒ |L ∩ S| = 1, b = 2`!
          have hc4_0 : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card = 0 := by
            by_contra hpos
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL ∧ g.ctx.w cL = 4).card)
            have := (g.d2_eq9_of_mem_S_light4 hvP (mem_filter.mp hcL).2.2 (mem_filter.mp hcL).2.1).2.2; omega
          have hv_nes : v ≠ g.ctx.s := fun hvs => by
            dsimp only [Ctx6.need] at hdl; rw [if_pos hvs, h8] at hdl; omega
          have h1L : (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL).card = 1 := by
            dsimp only [Ctx6.need] at hdl; rw [if_neg hv_nes, h8] at hdl; omega
          have hneed2 : g.ctx.need v = 2 := by dsimp only [Ctx6.need]; rw [if_neg hv_nes, h8]
          have hnoA : ∀ c' ∈ H2, v ∉ g.ctx.A c' := fun c' hc' hvA' => by
            have hdisj : Disjoint ({(0 : Fin 6), c'} : Finset (Fin 6)) (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_filter.mp h2).1).2; simp only [mem_insert, mem_singleton] at h1
                rcases h1 with rfl | rfl
                · omega
                · have := (mem_filter.mp (mem_erase.mp hc').2).2; omega
            have hsub : ({(0 : Fin 6), c'} : Finset (Fin 6)) ∪ (g.ctx.Light.filter fun cL => v ∉ g.ctx.S cL) ⊆
                univ.filter fun x => v ∈ g.ctx.A x := union_subset
              (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mem_filter.mpr ⟨mem_univ _, hLuse cL (mem_filter.mp hcL).1 (mem_filter.mp hcL).2⟩)
            have hle := card_le_card hsub
            have hdeg := g.ctx.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.ctx.A x).card = g.ctx.need v at hdeg
            have hsp := card_filter_add_card_filter_not (s := g.ctx.Light) (p := fun cL => v ∈ g.ctx.S cL)
            rw [card_union_of_disjoint hdisj, card_pair (mem_erase.mp hc').1.symm, hdeg, hneed2] at hle; omega
          have hSinH2 : (H2.filter fun x => v ∈ g.ctx.S x).card ≤ 1 := by
            have hdisj : Disjoint (H2.filter fun x => v ∈ g.ctx.S x) (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) :=
              disjoint_left.mpr fun x h1 h2 => by
                have := (mem_filter.mp (mem_erase.mp (mem_filter.mp h1).1).2).2
                have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
            have hsub : (H2.filter fun x => v ∈ g.ctx.S x) ∪ (g.ctx.Light.filter fun cL => v ∈ g.ctx.S cL) ⊆
                univ.filter fun x => v ∈ g.ctx.S x := union_subset
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
            have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, h1L, g.ctx.inS_card v] at hle; omega
          obtain ⟨c', hc'f⟩ := card_pos.mp (by
            have := card_filter_add_card_filter_not (s := H2) (p := fun x => v ∈ g.ctx.S x); omega :
            0 < (H2.filter fun x => v ∉ g.ctx.S x).card)
          have hc'H2 := (mem_filter.mp hc'f).1; have hvnotS' := (mem_filter.mp hc'f).2
          have ⟨_, hwc'8, hcap'⟩ := hH2 c' (mem_erase.mp hc'H2).2 (mem_erase.mp hc'H2).1
          have hav' : 2 ≤ g.ctx.avail v c' := by
            by_cases hw6' : g.ctx.w c' ≤ 6
            · have := g.ctx.avail_ge_sub v c' hvnotS'; omega
            · have hb := g.avail_ge_w3_multi h4 (by omega) hvnotS'; rw [h1L] at hb; split_ifs at hb <;> omega
          have hAc'3 : (g.ctx.A c').card ≤ 3 := (g.Ac_le3_of_not_mem hvP (hnoA c' hc'H2)).trans (by omega)
          have hsw := g.swap_nat hvP hvA (by omega) (hnoA c' hc'H2) (by omega); rw [hA0_3] at hsw
          exact ⟨by omega, h4, fun hvs => absurd hvs hv_nes⟩
      obtain ⟨v0, hv0⟩ := card_pos.mp (by change b + 1 ≤ B0.card at hb_ge; omega : 0 < B0.card)
      have hb2 := (hB0_props v0 hv0).1
      have hB0_ge3 : 3 ≤ B0.card := by change b + 1 ≤ B0.card at hb_ge; omega
      have hB0_eq : B0 = g.ctx.A 0 := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hP4 : g.ctx.P.card = 4 := by
        by_contra hne4
        have hP_eq3 : g.ctx.P.card = 3 := by have hle : (g.ctx.A 0).card ≤ g.ctx.P.card := card_le_card (g.ctx.hAsub 0); omega
        have hA0_eqP : g.ctx.A 0 = g.ctx.P := eq_of_subset_of_card_le (g.ctx.hAsub 0) (by omega)
        have hsB0 : g.ctx.s ∈ B0 := by rw [hB0_eq, hA0_eqP]; exact g.ctx.hsP
        exact hne4 ((hB0_props g.ctx.s hsB0).2.2 rfl)
      have hsub : B0 ⊆ g.ctx.P.filter fun v => g.ctx.d4 v = 0 := fun v hv =>
        mem_filter.mpr ⟨g.ctx.hAsub 0 (mem_filter.mp hv).1, (hB0_props v hv).2.1⟩
      have hw0_le2 := (g.ctx.P4_profile hP4).2.1
      have := hB0_ge3.trans (card_le_card hsub); omega

/-- Build a full 6-color precover on `P` in General mode via peeling to a stuck core `R`. -/
private lemma build_precover_gen6 (hL2 : g.ctx.Light.card = 2)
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
            (g.pr2_gen_ok hRne hstuck hv12 hv12eq hL2)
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hLcard : (univ.filter fun c : Fin 6 => w c ≤ 4).card = 2 := by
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
  have hnot_dc2 : ¬ (P.card = 3 ∧ (∀ v ∈ P, 10 ≤ d2 v) ∧ 10 ≤ w 0 ∧ 9 ≤ w 1 ∧ 6 ≤ w 2 ∧ w 2 ≤ 7 ∧ w 3 ≤ 4) := by
    rintro ⟨_, _, _, _, _, _, hw3⟩
    have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => w c ≤ 4 := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hw3⟩
      · exact mem_filter.mpr ⟨mem_univ _, (hw_sort 3 4 (by decide)).trans hw3⟩
      · exact mem_filter.mpr ⟨mem_univ _, (hw_sort 3 5 (by decide)).trans hw3⟩
    have h3 : 3 ≤ (univ.filter fun c : Fin 6 => w c ≤ 4).card := by
      calc 3 = ({3, 4, 5} : Finset (Fin 6)).card := by decide
        _ ≤ _ := card_le_card hsub
    omega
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
    E19N45K6Mid.sched_exists_L2_fast L L3 rfl hsize hlin hcov hb4 hn4 hW12 hL3eq11
      c3 hc3 S (fun _ => rfl) a b w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hw_sort hw_eq hsum_a hsum_b6 hw_ge3 hw2_inter hlight_one hLcard s hs00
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
    g.build_precover_gen6 hLcard (fun R _ hstuck hPR3 => g.pr3_contra_L2 hstuck hPR3 hLcard)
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
