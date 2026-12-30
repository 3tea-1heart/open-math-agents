import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1` (`n = 13`, `n_4 = 5`, `7 ≤ |L_3| ≤ 9`, `∃ 6-coloring`)

We take a `∑ w(c)^2`-minimal proper 6-coloring of `L_3` (`2 ≤ n_3 ≤ 4`, so `∑ w(c) = 20 + 3 n_3 ≤ 32`
and at least `d ≥ 7 - n_3 ≥ 3` colors have `w(c) ≤ 4`), then an `E_w`-minimal schedule on
`P_6' = {v : d_2(v) ≥ 8}` with single tight vertex `s ∈ P_6'` of maximum `d_2`. Ordering active
colors heavy-first (`w ≥ 6` before `w ≤ 4`), then descending `(W, not_s, w)`, satisfies the
staircase condition of `build_precover_dynamic_future`, and `E19H43Core.extremal_close_of_precover`
closes the leaf.
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19N45K6Small

private abbrev Block13 := Finset (Fin 13)

-- Section 1: Staircase matching and dynamic-future precover engine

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

set_option maxHeartbeats 800000 in
private lemma build_precover_dynamic_future (L : Finset Block13)
    {k m : ℕ} (S : Fin k → Block13)
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Block13)
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset Block13 := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩; exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v; rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by ext t'; simp
    rw [hfilt]; have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset Block13 := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : Block13 → Fin m := fun e =>
        if h : e ∈ Ev then ⟨(hex_col e h).choose.1, by omega⟩ else t
      have hg_maps : ∀ e ∈ Ev, g e ∈ Tv := fun e he => by
        simp only [g, dif_pos he, Tv, mem_filter, mem_univ, true_and]
        refine ⟨(hex_col e he).choose.2, fun hvS => ?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec) (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose := Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂ (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2 (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ := hstair t
    let Iact : Finset (Fin r) := Finset.univ.filter fun i : Fin r => mdegPrev (f i) + fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r := Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card → Fin 13 := fun j => f (emb j)
    have hfAct_inj : Function.Injective fAct := hfinj.comp emb.injective
    have hfAct_deg : ∀ j : Fin Iact.card, j.1 + 1 ≤ (Eavail.filter fun e => fAct j ∈ e).card := by
      intro j
      have hj_le : j.1 ≤ (emb j).1 := by
        have hmono : ∀ n : ℕ, ∀ (a : Fin Iact.card), a.1 = n → a.1 ≤ (emb a).1 := by
          intro n
          induction n with
          | zero => intro a ha; omega
          | succ n ihn =>
            intro a ha
            let a' : Fin Iact.card := ⟨n, by omega⟩
            have h1 := ihn a' rfl
            have h2 : emb a' < emb a := emb.strictMono (by change n < a.1; omega)
            change n ≤ (emb a').1 at h1; change (emb a').1 < (emb a).1 at h2; omega
        exact hmono j.1 j rfl
      have hmemI : emb j ∈ Iact := orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j)) + fut (f (emb j)) < need (f (emb j)) := (mem_filter.mp hmemI).2
      have hle_pf := hmdeg_le_pf (f (emb j))
      have hdeg_all := hfdeg (emb j)
      let v := f (emb j)
      let AllAvail := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨he2v, hdj⟩ := mem_filter.mp heA
        obtain ⟨heL, hec2, hve⟩ := mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩, fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)⟩, hdj⟩, hve⟩
      have hc1 : AllAvail.card ≤ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card + mdegPrev v := by
        have hsu : AllAvail ⊆ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)) ∪
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
          by_cases h : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card ≤
          (Eavail.filter fun e => fAct j ∈ e).card := by
        convert card_le_card hsub_av using 2
      change (emb j).1 + 1 + min _ (need v - 1 - fut v) ≤ AllAvail.card at hdeg_all
      change mdegPrev v + fut v < need v at hact
      change mdegPrev v ≤ _ at hle_pf
      omega
    obtain ⟨Mnew, hMnewE, hMnew_match, hMnew_cov⟩ := staircase_matching Eavail hEavail2 Iact.card fAct hfAct_inj hfAct_deg
    let M' : Fin (s + 1) → Finset Block13 := fun i =>
      if h : i.1 < s then M ⟨i.1, h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M' = usedE ∪ Mnew := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, usedE]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [M'] at hi; split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
        · exact Or.inr hi
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨⟨i.1, by omega⟩, by simp [M', i.2, hi]⟩
        · exact ⟨⟨s, by omega⟩, by simp [M', hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE := disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with h
      · exact hsub ⟨i.1, h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i; dsimp only [M']; split_ifs with h
      · exact hmatch ⟨i.1, h⟩
      · exact hMnew_match
    · intro i e he; dsimp only [M'] at he; split_ifs at he with h
      · exact hdisjS ⟨i.1, h⟩ e he
      · have hti : (⟨i.1, lt_of_lt_of_le i.2 hsm⟩ : Fin m) = t := Fin.ext (by have := i.2; change i.1 = s; omega)
        rw [hti]; exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card =
          (if v ∈ A t then 1 else 0) + fut v := by
        have hdisj_f : Disjoint (if v ∈ A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2 => ?_
            rw [mem_singleton.mp h1] at h2; have := (mem_filter.mp h2).2.1; omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (if v ∈ A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases ht' : t' = t
          · subst ht'; split_ifs with hv <;> simp [t, hv]
          · have hne : t'.1 ≠ s := fun h => ht' (Fin.ext h)
            split_ifs <;> simp [t, ht'] <;> omega
        rw [hun, card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev := hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t').card = fut v := rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v + fut v < need v
        · obtain ⟨i, _, rfl⟩ := mem_image.mp (hAf ▸ hvA)
          have hiI : i ∈ Iact := mem_filter.mpr ⟨mem_univ i, hact⟩
          have hex_j : ∃ j : Fin Iact.card, emb j = i := by
            have := Finset.range_orderEmbOfFin Iact rfl
            have hm : i ∈ Set.range emb := by rw [this]; exact hiI
            exact hm
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMnew, hve⟩ := hMnew_cov j
          dsimp only [fAct] at hve; rw [hj] at hve
          have heL2v : e ∈ L.filter fun e => e.card = 2 ∧ f i ∈ e := by
            have heL2 := (mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩
          have he_not_prev : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
              (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v, mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc := card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i) + 1 ≤ _ at hinc
          change need (f i) - fut (f i) ≤ _
          change need (f i) - (1 + fut (f i)) ≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - fut v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card
        change need v - (0 + fut v) ≤ mdegPrev v at hcov_prev
        omega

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

/-- Every 4-block in a linear `n_4 = 5` family on `Fin 13` with no 3 disjoint 4-blocks
    contains at most 3 vertices of `W_1` (`d_4(v) = 1`). -/
private lemma quad_w1_le_three (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (B : Block13) (hBL : B ∈ L) (hB4 : B.card = 4) :
    (B.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ (B.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card := by omega
  have hall1 : ∀ v ∈ B, (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := by
    have heq : B.filter (fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1) = B :=
      eq_of_subset_of_card_le (filter_subset _ B) (by omega)
    intro v hv
    have hv' : v ∈ B.filter fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := by rw [heq]; exact hv
    exact (mem_filter.mp hv').2
  let L4 := L.filter fun b => b.card = 4
  have hB_mem : B ∈ L4 := mem_filter.mpr ⟨hBL, hB4⟩
  let R := L4.erase B
  have hR_card : R.card = 4 := by rw [card_erase_of_mem hB_mem]; change L4.card = 5 at hn4; omega
  -- Every b ∈ R is disjoint from B
  have hR_disjB : ∀ b ∈ R, Disjoint b B := fun b hb => disjoint_left.mpr fun v hvb hvB => by
    have hbL : b ∈ L := (mem_filter.mp (mem_of_mem_erase hb)).1
    have hb4' : b.card = 4 := (mem_filter.mp (mem_of_mem_erase hb)).2
    have hne : b ≠ B := (mem_erase.mp hb).1
    have hsub : ({b, B} : Finset Block13) ⊆ L.filter fun x => x.card = 4 ∧ v ∈ x :=
      insert_subset (mem_filter.mpr ⟨hbL, hb4', hvb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hBL, hB4, hvB⟩))
    have hc := card_le_card hsub
    rw [card_pair hne, hall1 v hvB] at hc; omega
  -- Hence every two distinct blocks in R must intersect (by hno3)
  have hR_pw : ∀ b₁ ∈ R, ∀ b₂ ∈ R, b₁ ≠ b₂ → (b₁ ∩ b₂).Nonempty := fun b₁ h1 b₂ h2 hne => by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hno3 ⟨B, hBL, b₁, (mem_filter.mp (mem_of_mem_erase h1)).1, b₂, (mem_filter.mp (mem_of_mem_erase h2)).1,
      hB4, (mem_filter.mp (mem_of_mem_erase h1)).2, (mem_filter.mp (mem_of_mem_erase h2)).2,
      (hR_disjB b₁ h1).symm, (hR_disjB b₂ h2).symm, disjoint_iff_inter_eq_empty.mpr hemp⟩
  -- Count via magic_L4_identities!
  have hmag := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmag
  obtain ⟨hsum_w, hsum_d, hsum_c, _⟩ := hmag
  -- Every pair in R.offDiag intersects, and R.offDiag.card = 4 * 3 = 12,
  -- while B is disjoint from R so c2x2 = 12, and all 4 vertices of B are in w1 (so w1 >= 4)!
  have hRoff_sub : R.offDiag ⊆ L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty := fun p hp => by
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_of_mem_erase h1, mem_of_mem_erase h2, hne⟩, hR_pw p.1 h1 p.2 h2 hne⟩
  have hc2x2_eq : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card = 12 := by
    have hge : 12 ≤ (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card := by
      have h1 := card_le_card hRoff_sub
      rw [offDiag_card, hR_card] at h1; exact h1
    have hle : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty).card ≤ 12 := by
      have hsub2 : (L4.offDiag.filter fun p => (p.1 ∩ p.2).Nonempty) ⊆ R.offDiag := fun p hp => by
        obtain ⟨hp_off, hne_i⟩ := mem_filter.mp hp
        obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp_off
        have h1ne : p.1 ≠ B := fun h => by
          subst h; exact disjoint_iff_inter_eq_empty.mp (hR_disjB p.2 (mem_erase.mpr ⟨hne.symm, h2⟩)).symm |> fun he => by
            obtain ⟨x, hx⟩ := hne_i; rw [he] at hx; exact notMem_empty x hx
        have h2ne : p.2 ≠ B := fun h => by
          subst h; exact disjoint_iff_inter_eq_empty.mp (hR_disjB p.1 (mem_erase.mpr ⟨hne, h1⟩)) |> fun he => by
            obtain ⟨x, hx⟩ := hne_i; rw [he] at hx; exact notMem_empty x hx
        exact mem_offDiag.mpr ⟨mem_erase.mpr ⟨h1ne, h1⟩, mem_erase.mpr ⟨h2ne, h2⟩, hne⟩
      have h1 := card_le_card hsub2
      rw [offDiag_card, hR_card] at h1; exact h1
    omega
  dsimp only [L4] at hc2x2_eq
  rw [hn4] at hsum_d
  rw [hc2x2_eq] at hsum_c
  omega

/-- Two distinct 4-blocks cannot both be disjoint from two other distinct 4-blocks on `Fin 13`. -/
private lemma no_two_disj_two_quads (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {D₁ D₂ E₁ E₂ : Block13}
    (hD₁L : D₁ ∈ L) (hD₂L : D₂ ∈ L) (hE₁L : E₁ ∈ L) (hE₂L : E₂ ∈ L)
    (hD₁4 : D₁.card = 4) (hD₂4 : D₂.card = 4) (hE₁4 : E₁.card = 4) (hE₂4 : E₂.card = 4)
    (hDne : D₁ ≠ D₂) (hEne : E₁ ≠ E₂)
    (h11 : Disjoint D₁ E₁) (h12 : Disjoint D₁ E₂)
    (h21 : Disjoint D₂ E₁) (h22 : Disjoint D₂ E₂) : False := by
  have hD : 7 ≤ (D₁ ∪ D₂).card := by
    have h1 := card_union_add_card_inter D₁ D₂
    have h2 := hlin D₁ hD₁L D₂ hD₂L hDne
    omega
  have hE : 7 ≤ (E₁ ∪ E₂).card := by
    have h1 := card_union_add_card_inter E₁ E₂
    have h2 := hlin E₁ hE₁L E₂ hE₂L hEne
    omega
  have hdisj : Disjoint (D₁ ∪ D₂) (E₁ ∪ E₂) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h11, h12⟩, disjoint_union_right.mpr ⟨h21, h22⟩⟩
  have hle : ((D₁ ∪ D₂) ∪ (E₁ ∪ E₂)).card ≤ 13 :=
    (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  rw [card_union_of_disjoint hdisj] at hle
  omega

/-- With `n_4 = 5` and `|W0| ≥ 2`, no 4-block can be disjoint from two other distinct 4-blocks. -/
private lemma no_quad_disj_two_quads_of_w0_ge2 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (_hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hw0 : 2 ≤ (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card)
    {D₁ D₂ E : Block13}
    (hD₁L : D₁ ∈ L) (hD₂L : D₂ ∈ L) (hEL : E ∈ L)
    (hD₁4 : D₁.card = 4) (hD₂4 : D₂.card = 4) (hE4 : E.card = 4)
    (hDne : D₁ ≠ D₂) (h1 : Disjoint D₁ E) (h2 : Disjoint D₂ E) : False := by
  let W0 := univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0
  have hD : 7 ≤ (D₁ ∪ D₂).card := by
    have h := card_union_add_card_inter D₁ D₂
    have hi := hlin D₁ hD₁L D₂ hD₂L hDne
    omega
  have hDE : Disjoint (D₁ ∪ D₂) E := disjoint_union_left.mpr ⟨h1, h2⟩
  have h11 : 11 ≤ ((D₁ ∪ D₂) ∪ E).card := by rw [card_union_of_disjoint hDE]; omega
  have hW0_disj : Disjoint ((D₁ ∪ D₂) ∪ E) W0 := disjoint_right.mpr fun v hvW hvU => by
    have h0 := (mem_filter.mp hvW).2
    have hpos : ∀ b ∈ L, b.card = 4 → v ∈ b → False := fun b hbL hb4 hvb => by
      have : 0 < (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, hb4, hvb⟩⟩
      omega
    rcases mem_union.mp hvU with h12 | hE
    · rcases mem_union.mp h12 with hD1 | hD2
      · exact hpos D₁ hD₁L hD₁4 hD1
      · exact hpos D₂ hD₂L hD₂4 hD2
    · exact hpos E hEL hE4 hE
  have hall_eq : ((D₁ ∪ D₂) ∪ E) ∪ W0 = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hW0_disj, card_univ, Fintype.card_fin]
    change 2 ≤ W0.card at hw0
    omega
  have hex4 : ∃ Q ∈ L, Q.card = 4 ∧ Q ≠ D₁ ∧ Q ≠ D₂ ∧ Q ≠ E := by
    have hgt : ({D₁, D₂, E} : Finset Block13).card < (L.filter fun b => b.card = 4).card := by
      have : ({D₁, D₂, E} : Finset Block13).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
      omega
    obtain ⟨Q, hQL4, hQnot⟩ := exists_mem_notMem_of_card_lt_card hgt
    obtain ⟨hQL, hQ4⟩ := mem_filter.mp hQL4
    exact ⟨Q, hQL, hQ4, fun h => hQnot (by simp [h]), fun h => hQnot (by simp [h]), fun h => hQnot (by simp [h])⟩
  obtain ⟨Q, hQL, hQ4, hQD1, hQD2, hQE⟩ := hex4
  have hQsub : Q ⊆ (D₁ ∪ D₂) ∪ E := fun v hvQ => by
    have hmem : v ∈ ((D₁ ∪ D₂) ∪ E) ∪ W0 := by rw [hall_eq]; exact mem_univ v
    rcases mem_union.mp hmem with hU | hW
    · exact hU
    · exfalso
      have h0 := (mem_filter.mp hW).2
      have : 0 < (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨Q, mem_filter.mpr ⟨hQL, hQ4, hvQ⟩⟩
      omega
  have hQsub2 : Q ⊆ (Q ∩ D₁) ∪ (Q ∩ D₂) ∪ (Q ∩ E) := fun v hvQ => by
    rcases mem_union.mp (hQsub hvQ) with h12 | hE
    · rcases mem_union.mp h12 with hD1 | hD2
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hvQ, hD1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hvQ, hD2⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hvQ, hE⟩)
  have hle := (card_le_card hQsub2).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hi1 := hlin Q hQL D₁ hD₁L hQD1
  have hi2 := hlin Q hQL D₂ hD₂L hQD2
  have hi3 := hlin Q hQL E hEL hQE
  omega

/-- Generic back-to-front peeling order on `Fin m`. -/
private lemma exists_peel_order {m : ℕ} (CanLast : Finset (Fin m) → Fin m → Prop)
    (hpeel : ∀ U : Finset (Fin m), U.Nonempty → ∃ c ∈ U, CanLast U c) :
    ∃ ord : Fin m ≃ Fin m,
      ∀ t : Fin m, CanLast (univ.filter fun c => (ord.symm c).1 ≤ t.1) (ord t) := by
  suffices h : ∀ (r : ℕ) (U : Finset (Fin m)), U.card = r →
      ∃ f : Fin r → Fin m, Function.Injective f ∧ univ.image f = U ∧
        ∀ i : Fin r, CanLast (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f j = c) (f i) by
    obtain ⟨f, hfinj, hfimg, hfcan⟩ := h m univ (by simp)
    have hbij : Function.Bijective f :=
      ⟨hfinj, fun y => by
        have hy : y ∈ univ.image f := hfimg.symm ▸ mem_univ y
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact ⟨x, rfl⟩⟩
    let ord : Fin m ≃ Fin m := Equiv.ofBijective f hbij
    refine ⟨ord, fun t => ?_⟩
    have heq : (univ.filter fun c => (ord.symm c).1 ≤ t.1) =
        (univ.filter fun c => ∃ j : Fin m, j.1 ≤ t.1 ∧ f j = c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hle; exact ⟨ord.symm c, hle, ord.apply_symm_apply c⟩
      · rintro ⟨j, hle, rfl⟩
        have : ord.symm (f j) = j := ord.symm_apply_apply j
        rw [this]; exact hle
    rw [heq]; exact hfcan t
  intro r
  induction r with
  | zero =>
    intro U hU
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [card_eq_zero.mp hU]; simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro U hU
    obtain ⟨c_last, hcU, hcan⟩ := hpeel U (card_pos.mp (by omega))
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [card_erase_of_mem hcU, hU]; omega)
    let f : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq => by
      have hm : f0 j ∈ U.erase c_last := hf0img ▸ mem_image_of_mem f0 (mem_univ j)
      exact (mem_erase.mp hm).1 heq
    have hfinj : Function.Injective f := fun i j hij => by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hf0inj hij))
      · exact absurd hij (hf0_ne ⟨i.1, hi⟩)
      · exact absurd hij.symm (hf0_ne ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hfimg : univ.image f = U := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with hi
        · exact mem_of_mem_erase (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, Nat.lt_succ_self r⟩, by dsimp only [f]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxc.symm⟩
        · have hx' : x ∈ univ.image f0 := hf0img.symm ▸ mem_erase.mpr ⟨hxc, hxU⟩
          obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          exact ⟨(⟨j.1, by omega⟩ : Fin (r + 1)), by dsimp only [f]; rw [dif_pos j.2]⟩
    refine ⟨f, hfinj, hfimg, fun i => ?_⟩
    by_cases hi : i.1 < r
    · have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) =
          (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f0 j = c) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hle, rfl⟩
          have hjr : j.1 < r := by omega
          exact ⟨⟨j.1, hjr⟩, hle, by dsimp only [f]; rw [dif_pos hjr]⟩
        · rintro ⟨j, hle, rfl⟩
          exact ⟨⟨j.1, by omega⟩, hle, by dsimp only [f]; rw [dif_pos j.2]⟩
      rw [heq]; dsimp only [f]; rw [dif_pos hi]; exact hf0can ⟨i.1, hi⟩
    · have hir : i.1 = r := by omega
      have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) = U := by
        rw [← hfimg]; ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
      rw [heq]; dsimp only [f]; rw [dif_neg hi]; exact hcan

-- Section 3: Sum-of-squares minimal 6-coloring and weight structure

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

private lemma exists_w2min_col6 (L : Finset Block13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL3_lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 9)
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
      (∀ c, w c = 4 * a c + 3 * b c) ∧
      (∀ c, a c ≤ 2) ∧
      (∑ c : Fin 6, a c = 5) ∧
      (∑ c : Fin 6, b c = n3) ∧
      (2 ≤ n3 ∧ n3 ≤ 4) ∧
      (∀ c, 3 ≤ w c) ∧
      (∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty) ∧
      (∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1) ∧
      ((univ.filter fun c : Fin 6 => 9 ≤ w c).card ≤ 1) ∧
      ((univ.filter fun c : Fin 6 => 8 ≤ w c).card ≤ 2) ∧
      ((univ.filter fun c : Fin 6 => 6 ≤ w c).card ≤ n3 - 1) := by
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
  have hn3_rng : 2 ≤ n3 ∧ n3 ≤ 4 := by
    change 7 ≤ L3.card at hL3_lo; change L3.card ≤ 9 at hL3_hi; omega
  let Sfn : (↑L3 → Fin 6) → Fin 6 → Block13 := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 → Fin 6) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hVne : Valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := hex6
    exact ⟨c0, mem_filter.mpr ⟨mem_univ c0, hc0⟩⟩
  obtain ⟨c3, hc3V, hc3min⟩ := exists_min_image Valid (fun col => ∑ c : Fin 6, (Sfn col c).card ^ 2) hVne
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := (mem_filter.mp hc3V).2
  let S : Fin 6 → Block13 := Sfn c3
  let a : Fin 6 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b : Fin 6 → ℕ := fun c => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w : Fin 6 → ℕ := fun c => (S c).card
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
    have hm1 : A₁ ∈ L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4 := hs3sub (hs3eq ▸ mem_insert_self _ _)
    have hm2 : A₂ ∈ L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hm3 : A₃ ∈ L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4 := hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hdisj : ∀ X Y : ↑L3, X ≠ Y → c3 X = c → c3 Y = c → Disjoint X.1 Y.1 := fun X Y hne hX hY => by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, huX, huY⟩ := hnd
      exact hc3 X Y hne ⟨u, mem_inter.mpr ⟨huX, huY⟩⟩ (hX.trans hY.symm)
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
  have hsum_w : ∑ c : Fin 6, w c = 20 + 3 * n3 := by
    calc ∑ c : Fin 6, w c = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * (∑ c : Fin 6, a c) + 3 * (∑ c : Fin 6, b c) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * n3 := by rw [hsum_a, hsum_b]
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
      · subst hX; intro heq
        have hYsub : Y.1 ⊆ S c₂ := subset_biUnion_of_mem (fun Z : ↑L3 => Z.1) (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩)
        obtain ⟨u, hu⟩ := hXYi
        exact disjoint_left.mp hdisjA (mem_inter.mp hu).1 (hYsub (mem_inter.mp hu).2)
      · subst hY; intro heq
        have hXsub : X.1 ⊆ S c₂ := subset_biUnion_of_mem (fun Z : ↑L3 => Z.1) (mem_filter.mpr ⟨mem_attach _ _, heq⟩)
        obtain ⟨u, hu⟩ := hXYi
        exact disjoint_left.mp hdisjA (mem_inter.mp hu).2 (hXsub (mem_inter.mp hu).1)
      · exact hc3 X Y hXY hXYi
    have hc3'V : c3' ∈ Valid := mem_filter.mpr ⟨mem_univ c3', hc3'⟩
    have hmin := hc3min c3' hc3'V
    have hother : ∀ c : Fin 6, c ≠ c₁ → c ≠ c₂ → (Sfn c3' c).card ^ 2 = (Sfn c3 c).card ^ 2 := by
      intro c h1 h2; congr 2; ext x; simp only [Sfn, mem_biUnion, mem_filter, mem_attach, true_and, c3']
      constructor
      · rintro ⟨X, hXc, hx⟩; split_ifs at hXc with hXA; exact absurd hXc.symm h2; exact ⟨X, hXc, hx⟩
      · rintro ⟨X, hXc, hx⟩; refine ⟨X, ?_, hx⟩; split_ifs with hXA; subst hXA; exact absurd (hXc.symm.trans hcA) h1; exact hXc
    have hcard1 : (Sfn c3' c₁).card + A.1.card = w c₁ := by
      rw [hpw_disj c3' hc3' c₁]; change _ + A.1.card = (Sfn c3 c₁).card; rw [hpw_disj c3 hc3 c₁]
      have hfeq : (L3.attach.filter fun X => c3' X = c₁) = (L3.attach.filter fun X => c3 X = c₁).erase A := by
        ext X; simp only [mem_filter, mem_attach, true_and, mem_erase, c3']
        constructor
        · intro h; split_ifs at h with hXA; exact absurd h hne12.symm; exact ⟨hXA, h⟩
        · rintro ⟨hXA, h⟩; rw [if_neg hXA]; exact h
      rw [hfeq, add_comm]; exact add_sum_erase _ (fun X : ↑L3 => X.1.card) (mem_filter.mpr ⟨mem_attach _ _, hcA⟩)
    have hcard2 : (Sfn c3' c₂).card = w c₂ + A.1.card := by
      rw [hpw_disj c3' hc3' c₂]; change _ = (Sfn c3 c₂).card + A.1.card; rw [hpw_disj c3 hc3 c₂]
      have hfeq : (L3.attach.filter fun X => c3' X = c₂) = insert A (L3.attach.filter fun X => c3 X = c₂) := by
        ext X; simp only [mem_filter, mem_attach, true_and, mem_insert, c3']
        constructor
        · intro h; by_cases hXA : X = A; exact Or.inl hXA; rw [if_neg hXA] at h; exact Or.inr h
        · rintro (rfl | h); rw [if_pos rfl]; by_cases hXA : X = A; rw [if_pos hXA]; rw [if_neg hXA]; exact h
      have hAnot : A ∉ L3.attach.filter fun X => c3 X = c₂ := fun h => hne12 (hcA.symm.trans (mem_filter.mp h).2)
      rw [hfeq, sum_insert hAnot, add_comm]
    have hsum_eq := sum_update_two (fun c => (Sfn c3 c).card ^ 2) (fun c => (Sfn c3' c).card ^ 2) c₁ c₂ hne12 hother
    have hApos : 3 ≤ A.1.card := (mem_filter.mp A.2).2
    nlinarith
  have hw_ge3 : ∀ c : Fin 6, 3 ≤ w c := by
    intro c₂; by_contra hlt
    have hw2_0 : w c₂ = 0 := by
      have h1 := hw_eq c₂; have h2 := ha_le2 c₂; rcases Nat.eq_zero_or_pos (a c₂) with ha0 | hapos
      · rcases Nat.eq_zero_or_pos (b c₂) with hb0 | hbpos <;> omega
      · omega
    have hS2_emp : S c₂ = ∅ := card_eq_zero.mp hw2_0
    have hex_big : ∃ c₁ : Fin 6, 5 ≤ w c₁ := by
      by_contra hall; push Not at hall
      have hle24 : ∑ c : Fin 6, w c ≤ 24 := by
        calc ∑ c : Fin 6, w c ≤ ∑ _c : Fin 6, 4 := sum_le_sum fun c _ => Nat.le_of_lt_succ (hall c)
          _ = 24 := by simp
      omega
    obtain ⟨c₁, hc1⟩ := hex_big
    have hFne : (L3.attach.filter fun A => c3 A = c₁).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have : w c₁ = 0 := by change (Sfn c3 c₁).card = 0; rw [hpw_disj c3 hc3 c₁, hemp]; simp
      omega
    obtain ⟨A, hA⟩ := hFne
    have hA4 : A.1.card ≤ 4 := hb4 A.1 (mem_filter.mp A.2).1
    obtain ⟨x, hx⟩ := hw2_inter c₁ c₂ A (mem_filter.mp hA).2 (by omega)
    rw [hS2_emp, inter_empty] at hx; exact notMem_empty x hx
  have hlight_one : ∀ c : Fin 6, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1 := by
    intro c hwc
    have h1 := hw_eq c; have h3 := hw_ge3 c
    have hpart : (L3.attach.filter fun A => c3 A = c).card = a c + b c := by
      have hu : (L3.attach.filter fun A => c3 A = c) =
          (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4) ∪
          (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3) := by
        ext A; simp only [mem_filter, mem_union, mem_attach, true_and]
        have hA3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
        have hA4 : A.1.card ≤ 4 := hb4 A.1 (mem_filter.mp A.2).1
        constructor
        · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have hd : Disjoint (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4)
          (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3) :=
        disjoint_left.mpr fun A h1 h2 => by have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
      rw [hu, card_union_of_disjoint hd]
    omega
  have hsum_w2b : ∑ c : Fin 6, (w c + 2 * b c) = 20 + 5 * n3 := by
    rw [sum_add_distrib, ← mul_sum, hsum_w, hsum_b]; omega
  have hw2b_ge4 : ∀ c : Fin 6, 4 ≤ w c + 2 * b c := fun c => by
    have h1 := hw_eq c; have h3 := hw_ge3 c
    rcases Nat.eq_zero_or_pos (b c) with hb0 | hbpos <;> omega
  have hcnt9 : (univ.filter fun c : Fin 6 => 9 ≤ w c).card ≤ 1 := by
    by_contra hgt
    let H9 := univ.filter fun c : Fin 6 => 9 ≤ w c
    have hge2 : 2 ≤ H9.card := by change ¬ H9.card ≤ 1 at hgt; omega
    have hlb : ∑ c : Fin 6, (w c + 2 * b c) ≥ 4 * 6 + 9 * H9.card := by
      have hpt : ∀ c : Fin 6, 4 + (if c ∈ H9 then 9 else 0) ≤ w c + 2 * b c := fun c => by
        split_ifs with h
        · have h9 : 9 ≤ w c := (mem_filter.mp h).2
          have h1 := hw_eq c; have h2 := ha_le2 c
          have : a c = 0 ∨ a c = 1 ∨ a c = 2 := by omega
          rcases this with ha | ha | ha <;> omega
        · exact hw2b_ge4 c
      have hs := sum_le_sum (s := univ) fun c _ => hpt c
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at hs
      omega
    omega
  have hcnt8 : (univ.filter fun c : Fin 6 => 8 ≤ w c).card ≤ 2 := by
    by_contra hgt
    let H8 := univ.filter fun c : Fin 6 => 8 ≤ w c
    have hge3 : 3 ≤ H8.card := by change ¬ H8.card ≤ 2 at hgt; omega
    by_cases hall2 : ∀ c ∈ H8, a c = 2
    · have hsum_ge : 2 * H8.card ≤ ∑ c : Fin 6, a c := by
        calc 2 * H8.card = ∑ _c ∈ H8, 2 := by simp [mul_comm]
          _ = ∑ c ∈ H8, a c := sum_congr rfl fun c hc => (hall2 c hc).symm
          _ ≤ ∑ c : Fin 6, a c := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      omega
    · push Not at hall2
      obtain ⟨c0, hc0H, hc0ne⟩ := hall2
      have hc0_14 : 14 ≤ w c0 + 2 * b c0 := by
        have h8 : 8 ≤ w c0 := (mem_filter.mp hc0H).2
        have h1 := hw_eq c0; have h2 := ha_le2 c0
        have : a c0 = 0 ∨ a c0 = 1 := by omega
        rcases this with ha | ha <;> omega
      have hpt : ∀ c : Fin 6, 4 + (if c = c0 then 10 else if c ∈ H8 then 4 else 0) ≤ w c + 2 * b c := fun c => by
        split_ifs with h1 h2
        · subst h1; omega
        · have h8 : 8 ≤ w c := (mem_filter.mp h2).2; omega
        · exact hw2b_ge4 c
      have hs := sum_le_sum (s := univ) fun c _ => hpt c
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
      have hite : ∑ c : Fin 6, (if c = c0 then 10 else if c ∈ H8 then 4 else 0) = 10 + 4 * (H8.card - 1) := by
        rw [← add_sum_erase _ _ (mem_univ c0), if_pos rfl]
        have h2 : ∑ c ∈ univ.erase c0, (if c = c0 then 10 else if c ∈ H8 then 4 else 0) =
            ∑ c ∈ univ.erase c0, (if c ∈ H8.erase c0 then 4 else 0) :=
          sum_congr rfl fun c hc => by
            rw [if_neg (mem_erase.mp hc).1]; by_cases h : c ∈ H8
            · rw [if_pos h, if_pos (mem_erase.mpr ⟨(mem_erase.mp hc).1, h⟩)]
            · rw [if_neg h, if_neg (fun h' => h (mem_of_mem_erase h'))]
        rw [h2, sum_ite_mem, inter_eq_right.mpr (erase_subset_erase c0 (subset_univ H8)), sum_const, smul_eq_mul,
            card_erase_of_mem hc0H, mul_comm]
      omega
  have hcnt_heavy : (univ.filter fun c : Fin 6 => 6 ≤ w c).card ≤ n3 - 1 := by
    let H6 := univ.filter fun c : Fin 6 => 6 ≤ w c
    have hpt : ∀ c : Fin 6, 1 + (if c ∈ H6 then 1 else 0) ≤ a c + b c := fun c => by
      have := hw_eq c; have := hw_ge3 c
      split_ifs with h
      · have h6 : 6 ≤ w c := (mem_filter.mp h).2; omega
      · omega
    have hs := sum_le_sum (s := univ) fun c _ => hpt c
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        sum_ite_mem, univ_inter, sum_const, smul_eq_mul, hsum_a, hsum_b] at hs
    change H6.card ≤ n3 - 1
    omega
  exact ⟨c3, hc3, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw2_inter, hlight_one, hcnt9, hcnt8, hcnt_heavy⟩

-- Section 4: Vertex set P, counting bounds, feasibility, and E_w-minimal schedule

private lemma P_counting_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hL3_lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 9) :
    let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let P := univ.filter fun v : Fin 13 => 8 ≤ d2 v
    let n3 := (L.filter fun b => b.card = 3).card
    (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 ∧
    3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 ∧
    (∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨
              (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
              (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨
              (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8)) ∧
    (P.Nonempty →
      P.card ≤ 9 - n3 ∧
      20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 47 ∧
      (n3 = 2 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 46) ∧
      20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 + (∑ v ∈ P, (d4 v + d3 v)) ≤ 53 ∧
      (n3 = 3 → P.card = 6 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 46) ∧
      (n3 = 4 → 2 ≤ (P.filter fun v => 10 ≤ d2 v).card → P.card ≤ 4) ∧
      (n3 = 4 → (P.filter fun v => 10 ≤ d2 v).card = 0 →
        20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 + (∑ v ∈ P, (d4 v + d3 v)) ≤ 51) ∧
      (n3 = 4 → P.card = 5 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 = 47 →
        (P.filter fun v => d4 v = 0 ∧ d3 v = 1).card = 1 ∧ (P.filter fun v => d4 v = 1 ∧ d3 v = 0).card = 4) ∧
      (n3 = 3 → P.card = 5 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 = 47 →
        (P.filter fun v => d4 v = 0 ∧ d3 v = 0).card = 1) ∧
      (n3 = 2 → P.card = 7 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 = 46 →
        (P.filter fun v => d4 v = 1 ∧ d3 v = 0).card = 7) ∧
      (n3 = 3 → P.card = 5 → (P.filter fun v => 10 ≤ d2 v).card = 0 →
        20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 43) ∧
      (n3 = 4 → P.card = 5 → (P.filter fun v => 10 ≤ d2 v).card = 0 →
        1 ≤ (P.filter fun v => d4 v = 0 ∧ d3 v = 2).card →
        20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 45) ∧
      (n3 = 4 → P.card = 5 →
        20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 + (∑ v ∈ P, (d4 v + d3 v)) ≤ 52) ∧
      (n3 = 4 → P.card = 5 → 1 ≤ (P.filter fun v => d4 v = 0 ∧ d3 v = 2).card →
        20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 46) ∧
      (n3 = 2 → P.card = 7 → (P.filter fun v => 10 ≤ d2 v).card = 0) ∧
      (n3 = 4 → P.card = 5 → (P.filter fun v => d4 v = 0 ∧ d3 v = 0).card = 0)) := by
  intro d2 d3 d4 P n3
  have hn3_rng : 2 ≤ n3 ∧ n3 ≤ 4 := by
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
    change 7 ≤ L3.card at hL3_lo; change L3.card ≤ 9 at hL3_hi
    change L4.card = 5 at hn4
    have hL33 : L3_3.card = n3 := rfl
    omega
  have hc00_le1 : (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 := by
    let W := (L.filter fun b => 3 ≤ b.card).biUnion id
    let Z := univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0
    have hdisj : Disjoint W Z := disjoint_left.mpr fun v hvW hvZ => by
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvW
      obtain ⟨hbL, hb3⟩ := mem_filter.mp hb
      have hb4v := hb4 b hbL
      have ⟨hd4, hd3⟩ := (mem_filter.mp hvZ).2
      by_cases h4 : b.card = 4
      · have hpos : 0 < d4 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, h4, hvb⟩⟩; omega
      · have hpos : 0 < d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL, by omega, hvb⟩⟩; omega
    have hle : (W ∪ Z).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    rw [card_union_of_disjoint hdisj] at hle
    change 12 ≤ W.card at hW12; change Z.card ≤ 1; omega
  have h3w0_w1 : 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 := by
    have hmag := magic_L4_identities L hsize hlin hcov hb4
    dsimp only at hmag
    obtain ⟨h1, h2, h3, h4⟩ := hmag
    rw [hn4] at h2 h4
    have heq0 : (univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0) =
        (univ.filter fun v : Fin 13 => d4 v = 0) := by
      ext v; simp only [mem_filter, mem_univ, true_and, d4]
      have hsub : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
        ext b; simp [and_assoc]
      rw [hsub]
    have heq1 : (univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 1) =
        (univ.filter fun v : Fin 13 => d4 v = 1) := by
      ext v; simp only [mem_filter, mem_univ, true_and, d4]
      have hsub : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
        ext b; simp [and_assoc]
      rw [hsub]
    rw [heq0] at h1
    rw [heq1] at h1 h2
    omega
  have htypes : ∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨
      (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
      (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨
      (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8) := by
    intro v hv
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    have hge8 : 8 ≤ d2 v := (mem_filter.mp hv).2
    change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
    have hd4le : d4 v ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (d4 v) with h4 | h4
    · have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h3 | h3 | h3
      · exact Or.inl ⟨h4, h3, by omega⟩
      · exact Or.inr (Or.inl ⟨h4, h3, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h4, h3, by omega⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  refine ⟨hc00_le1, h3w0_w1, htypes, fun hPne => ?_⟩
  let P00 := P.filter fun v => d4 v = 0 ∧ d3 v = 0
  let P01 := P.filter fun v => d4 v = 0 ∧ d3 v = 1
  let P10 := P.filter fun v => d4 v = 1 ∧ d3 v = 0
  let P02 := P.filter fun v => d4 v = 0 ∧ d3 v = 2
  have hc00 : P00.card ≤ 1 := (card_le_card (fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩)).trans hc00_le1
  have hP_part : P.card = P00.card + P01.card + P10.card + P02.card := by
    have hpt : ∀ v ∈ P, (1 : ℕ) =
        (if d4 v = 0 ∧ d3 v = 0 then 1 else 0) +
        (if d4 v = 0 ∧ d3 v = 1 then 1 else 0) +
        (if d4 v = 1 ∧ d3 v = 0 then 1 else 0) +
        (if d4 v = 0 ∧ d3 v = 2 then 1 else 0) := fun v hv => by
      rcases htypes v hv with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ <;> simp [h4, h3]
    calc P.card = ∑ _v ∈ P, 1 := by simp
      _ = ∑ v ∈ P, ((if d4 v = 0 ∧ d3 v = 0 then 1 else 0) +
            (if d4 v = 0 ∧ d3 v = 1 then 1 else 0) +
            (if d4 v = 1 ∧ d3 v = 0 then 1 else 0) +
            (if d4 v = 0 ∧ d3 v = 2 then 1 else 0)) := sum_congr rfl hpt
      _ = P00.card + P01.card + P10.card + P02.card := by
            simp only [sum_add_distrib, sum_boole, Nat.cast_id, P00, P01, P10, P02]
  have hsum_d2 : ∑ v ∈ P, d2 v = 12 * P00.card + 10 * P01.card + 9 * P10.card + 8 * P02.card := by
    have hpt : ∀ v ∈ P, d2 v =
        (if d4 v = 0 ∧ d3 v = 0 then 12 else 0) +
        (if d4 v = 0 ∧ d3 v = 1 then 10 else 0) +
        (if d4 v = 1 ∧ d3 v = 0 then 9 else 0) +
        (if d4 v = 0 ∧ d3 v = 2 then 8 else 0) := fun v hv => by
      rcases htypes v hv with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> simp [h4, h3, h2]
    calc ∑ v ∈ P, d2 v = ∑ v ∈ P, ((if d4 v = 0 ∧ d3 v = 0 then 12 else 0) +
            (if d4 v = 0 ∧ d3 v = 1 then 10 else 0) +
            (if d4 v = 1 ∧ d3 v = 0 then 9 else 0) +
            (if d4 v = 0 ∧ d3 v = 2 then 8 else 0)) := sum_congr rfl hpt
      _ = 12 * P00.card + 10 * P01.card + 9 * P10.card + 8 * P02.card := by
            simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm, P00, P01, P10, P02]
  have hsum_d34 : ∑ v ∈ P, (d4 v + d3 v) = P01.card + P10.card + 2 * P02.card := by
    have hpt : ∀ v ∈ P, d4 v + d3 v =
        (if d4 v = 0 ∧ d3 v = 1 then 1 else 0) +
        (if d4 v = 1 ∧ d3 v = 0 then 1 else 0) +
        (if d4 v = 0 ∧ d3 v = 2 then 2 else 0) := fun v hv => by
      rcases htypes v hv with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ <;> simp [h4, h3]
    calc ∑ v ∈ P, (d4 v + d3 v) = ∑ v ∈ P, ((if d4 v = 0 ∧ d3 v = 1 then 1 else 0) +
            (if d4 v = 1 ∧ d3 v = 0 then 1 else 0) +
            (if d4 v = 0 ∧ d3 v = 2 then 2 else 0)) := sum_congr rfl hpt
      _ = P01.card + P10.card + 2 * P02.card := by
            simp only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm, one_mul, P01, P10, P02]
  have hw0_ge : P00.card + P01.card + P02.card ≤ (univ.filter fun v : Fin 13 => d4 v = 0).card := by
    have h1 : P00 ∪ P01 ∪ P02 ⊆ univ.filter fun v : Fin 13 => d4 v = 0 := fun v hv => by
      simp only [mem_union, P00, P01, P02, mem_filter] at hv
      rcases hv with (⟨_, h4, _⟩ | ⟨_, h4, _⟩) | ⟨_, h4, _⟩ <;> exact mem_filter.mpr ⟨mem_univ v, h4⟩
    have hd1 : Disjoint P00 P01 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    have hd2 : Disjoint (P00 ∪ P01) P02 := disjoint_left.mpr fun v h1 h2 => by
      have h2' := (mem_filter.mp h2).2.2
      rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2.2; omega)
    have hc := card_le_card h1
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc; exact hc
  have hw1_ge : P10.card ≤ (univ.filter fun v : Fin 13 => d4 v = 1).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2.1⟩
  have h3_9 : 3 * (P00.card + P01.card + P02.card) + P10.card ≤ 9 := by omega
  have hpair := pair_bound_subset L hsize hlin hcov hb4 hn4 P
  change 2 * (∑ v ∈ P, d2 v) + 6 * n3 ≤ P.card * (P.card - 1) + 96 at hpair
  have hPpos : 1 ≤ P.card := card_pos.mpr hPne
  have hPle9 : P.card ≤ 9 := by omega
  have hPge10_eq : (P.filter fun v => 10 ≤ d2 v).card = P00.card + P01.card := by
    have hu : (P.filter fun v => 10 ≤ d2 v) = P00 ∪ P01 := by
      ext v; simp only [mem_filter, mem_union, P00, P01]
      constructor
      · rintro ⟨hvP, h10⟩
        rcases htypes v hvP with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
        · exact Or.inl ⟨hvP, h4, h3⟩
        · exact Or.inr ⟨hvP, h4, h3⟩
        · omega
        · omega
      · rintro (⟨hvP, h4, h3⟩ | ⟨hvP, h4, h3⟩)
        · rcases htypes v hvP with ⟨_, _, h2⟩ | ⟨_, h3', _⟩ | ⟨h4', _, _⟩ | ⟨_, h3', _⟩
          · exact ⟨hvP, by omega⟩
          · omega
          · omega
          · omega
        · rcases htypes v hvP with ⟨_, h3', _⟩ | ⟨_, _, h2⟩ | ⟨h4', _, _⟩ | ⟨_, h3', _⟩
          · omega
          · exact ⟨hvP, by omega⟩
          · omega
          · omega
    have hd : Disjoint P00 P01 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
    rw [hu, card_union_of_disjoint hd]
  dsimp only [P00, P01, P10, P02] at hc00 hP_part hsum_d2 hsum_d34 hw0_ge hw1_ge h3_9 hPge10_eq
  have hp_cases : P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 ∨
      P.card = 6 ∨ P.card = 7 ∨ P.card = 8 ∨ P.card = 9 := by omega
  rcases hp_cases with hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    (rw [hp] at hpair; refine ⟨by omega, by omega, fun h1 => by omega, by omega,
      fun h1 h2 => by omega, fun h1 h2 => by omega, fun h1 h2 => by omega,
      fun h1 h2 h3 => ⟨by omega, by omega⟩, fun h1 h2 h3 => by omega, fun h1 h2 h3 => by omega,
      fun h1 h2 h3 => by omega, fun h1 h2 h3 h4 => by omega,
      fun h1 h2 => by omega, fun h1 h2 h3 => by omega,
      fun h1 h2 => by omega, fun h1 h2 => by omega⟩)

private lemma Ew_swap_arith {w1 w2 L1' L2 S1 S2 S3 S1' S2' S3' : ℕ}
    (_hw1 : w1 ≤ 13) (hw2 : w2 ≤ 13) (_hL1 : L1' + 1 ≤ 13) (_hL2 : L2 ≤ 13)
    (h1 : S1' + ((w1 + (L1' + 1)) ^ 2 + (w2 + L2) ^ 2) = S1 + ((w1 + L1') ^ 2 + (w2 + (L2 + 1)) ^ 2))
    (h2 : S2' + (w1 * (L1' + 1) + w2 * L2) = S2 + (w1 * L1' + w2 * (L2 + 1)))
    (h3 : S3' + ((L1' + 1) ^ 2 + L2 ^ 2) = S3 + (L1' ^ 2 + (L2 + 1) ^ 2))
    (hle : 10000 * S1 + 100 * S2 + S3 ≤ 10000 * S1' + 100 * S2' + S3') :
    w1 + (L1' + 1) ≤ w2 + L2 + 1 ∧ (w2 < w1 → w1 + (L1' + 1) ≤ w2 + L2) := by
  constructor <;> [nlinarith; (intro hlt; nlinarith)]

private lemma exists_Ew_min_schedule (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hL3_lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 9)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13)
    (hS_def : ∀ c, S c = ((L.filter fun b => 3 ≤ b.card).attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (a b : Fin 6 → ℕ)
    (hw_eq : ∀ c : Fin 6, (S c).card = 4 * a c + 3 * b c)
    (ha_le2 : ∀ c : Fin 6, a c ≤ 2)
    (hsum_a : ∑ c : Fin 6, a c = 5)
    (hsum_b : ∑ c : Fin 6, b c = (L.filter fun b => b.card = 3).card)
    (hw_ge3 : ∀ c : Fin 6, 3 ≤ (S c).card)
    (hcnt9 : (univ.filter fun c : Fin 6 => 9 ≤ (S c).card).card ≤ 1)
    (hcnt8 : (univ.filter fun c : Fin 6 => 8 ≤ (S c).card).card ≤ 2)
    (hPne : (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).Nonempty)
    (s : Fin 13) (hsP : s ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card)
    (hsmax : ∀ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card) :
    let w := fun c : Fin 6 => (S c).card
    let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let P := univ.filter fun v : Fin 13 => 8 ≤ d2 v
    let need := fun v : Fin 13 => if v ∈ P then (if v = s then d2 v - 7 else d2 v - 6) else 0
    let avail := fun v c => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
    ∃ A : Fin 6 → Block13,
      let W := fun c : Fin 6 => w c + (A c).card
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) ∧
      (∀ c₁ c₂ v, v ∈ A c₁ → v ∉ A c₂ → v ∉ S c₂ → 1 ≤ avail v c₂ →
        W c₁ ≤ W c₂ + 1 ∧ (w c₂ < w c₁ → W c₁ ≤ W c₂)) ∧
      (∑ c : Fin 6, W c = 20 + 3 * (L.filter fun b => b.card = 3).card + (∑ v ∈ P, d2 v) - 6 * P.card - 1) ∧
      (∀ c, w c ≤ 4 → W c ≤ 9) ∧
      (∀ c, 9 ≤ w c → (A c).card ≤ 1) := by
  intro w d2 P need avail
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
  let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  let n3 := (L.filter fun b => b.card = 3).card
  obtain ⟨hc00_le1, h3w0_w1, htypes, hPcnt⟩ := P_counting_bounds L hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi
  dsimp only at hc00_le1 h3w0_w1 htypes hPcnt
  obtain ⟨hPcard, hsumW_47, hsumW_46, hsumW_d34_53, _⟩ := hPcnt hPne
  change (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 at hc00_le1
  change 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card + (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 at h3w0_w1
  change ∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨ (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
    (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨ (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8) at htypes
  change P.card ≤ 9 - n3 at hPcard
  change 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 47 at hsumW_47
  change n3 = 2 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 ≤ 46 at hsumW_46
  change 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 + (∑ v ∈ P, (d4 v + d3 v)) ≤ 53 at hsumW_d34_53
  have hn3_le4 : n3 ≤ 4 := by
    have : L3.card = 5 + n3 := by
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
    change L3.card ≤ 9 at hL3_hi; omega
  have hw_eq' : ∀ c : Fin 6, w c = 4 * a c + 3 * b c := hw_eq
  have hw_ge3' : ∀ c : Fin 6, 3 ≤ w c := hw_ge3
  have hav_lb_all : ∀ (v : Fin 13) (c : Fin 6), v ∉ S c → d2 v - w c ≤ avail v c :=
    fun v c hvS => avail_L2_ge_sub_card L hlin v (S c) hvS
  have hsum_w : ∑ c : Fin 6, w c = 20 + 3 * n3 := by
    calc ∑ c : Fin 6, w c
        = ∑ c : Fin 6, (4 * a c + 3 * b c) := sum_congr rfl fun c _ => hw_eq c
      _ = 4 * (∑ c : Fin 6, a c) + 3 * (∑ c : Fin 6, b c) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 20 + 3 * n3 := by rw [hsum_a, hsum_b]
  -- Number of colors c with v ∈ S c equals d4 v + d3 v!
  have hinS_card : ∀ v : Fin 13, (univ.filter fun c : Fin 6 => v ∈ S c).card = d4 v + d3 v := by
    intro v
    have hL3v : (L3.attach.filter fun A => v ∈ A.1).card = d4 v + d3 v := by
      have h1 : (L3.attach.filter fun A => v ∈ A.1).card = (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
        card_bij (fun A _ => A.1)
          (fun A hA => mem_filter.mpr ⟨(mem_filter.mp A.2).1, (mem_filter.mp A.2).2, (mem_filter.mp hA).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun b hb => ⟨⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.2⟩, rfl⟩)
      rw [h1]
      have hu : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) =
          (L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (L.filter fun b => b.card = 3 ∧ v ∈ b) := by
        ext b; simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hbL, hb3, hvb⟩; have := hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
        · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨hbL, by omega, hvb⟩
      have hd : Disjoint (L.filter fun b => b.card = 4 ∧ v ∈ b) (L.filter fun b => b.card = 3 ∧ v ∈ b) :=
        disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      rw [hu, card_union_of_disjoint hd]
    rw [← hL3v]
    refine (card_bij (fun A _ => c3 A)
      (fun A hA => mem_filter.mpr ⟨mem_univ _, by rw [hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, (mem_filter.mp hA).2⟩⟩)
      (fun A hA B hB hcol => by
        by_contra hne
        exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hcol)
      (fun c hc => by
        have hmem := (mem_filter.mp hc).2
        rw [hS_def] at hmem
        obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hmem
        exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hA).2⟩)).symm
  -- Feasibility: every v ∈ P has at least need v valid colors!
  have hcand_ge : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin 6 => v ∉ S c ∧ 1 ≤ avail v c).card := by
    intro v hvP
    have hnotS : (univ.filter fun c : Fin 6 => v ∉ S c).card = 6 - (d4 v + d3 v) := by
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun c => v ∈ S c)
      rw [card_univ, Fintype.card_fin, hinS_card v] at hsp; omega
    have hav_lb : ∀ c : Fin 6, v ∉ S c → d2 v - w c ≤ avail v c := fun c hvS =>
      avail_L2_ge_sub_card L hlin v (S c) hvS
    have hneed_v : need v = if v = s then d2 v - 7 else d2 v - 6 := if_pos hvP
    rcases htypes v hvP with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩
    · -- (0, 0): d2 = 12, must be v = s since hc00_le1!
      have hvs : v = s := by
        by_contra hne
        have hs12 : d2 s = 12 := by
          have hsm : d2 v ≤ d2 s := hsmax v hvP
          rcases htypes s hsP with ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ <;> omega
        have hs00 : d4 s = 0 ∧ d3 s = 0 := by
          rcases htypes s hsP with ⟨a, b, _⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩
          · exact ⟨a, b⟩
          · omega
          · omega
          · omega
        have hsub : ({v, s} : Block13) ⊆ univ.filter fun u : Fin 13 => d4 u = 0 ∧ d3 u = 0 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, h4, h3⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs00⟩))
        have := card_le_card hsub; rw [card_pair hne] at this; omega
      have hsub : (univ.filter fun c : Fin 6 => w c ≤ 8) ⊆ univ.filter fun c : Fin 6 => v ∉ S c ∧ 1 ≤ avail v c := fun c hc => by
        have hvS : v ∉ S c := by
          intro hm; have hpos : 0 < (univ.filter fun c' : Fin 6 => v ∈ S c').card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hm⟩⟩
          rw [hinS_card v] at hpos; omega
        have h8 : w c ≤ 8 := (mem_filter.mp hc).2
        have := hav_lb c hvS
        exact mem_filter.mpr ⟨mem_univ _, hvS, by omega⟩
      have hge5 : 5 ≤ (univ.filter fun c : Fin 6 => w c ≤ 8).card := by
        have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun c => 9 ≤ w c)
        have heq : (univ.filter fun c : Fin 6 => ¬ 9 ≤ w c) = univ.filter fun c : Fin 6 => w c ≤ 8 := by
          ext c; simp only [mem_filter, mem_univ, true_and]; omega
        rw [card_univ, Fintype.card_fin, heq] at hsp
        change (univ.filter fun c : Fin 6 => 9 ≤ w c).card ≤ 1 at hcnt9
        omega
      have := card_le_card hsub; rw [hneed_v, if_pos hvs]; omega
    · -- (0, 1): d2 = 10, need <= 4, v ∉ S c for 5 colors, <= 1 has w >= 9
      have hsub : ((univ.filter fun c : Fin 6 => v ∉ S c) \ (univ.filter fun c : Fin 6 => 9 ≤ w c)) ⊆
          univ.filter fun c : Fin 6 => v ∉ S c ∧ 1 ≤ avail v c := fun c hc => by
        obtain ⟨h1, h2'⟩ := mem_sdiff.mp hc
        have hvS : v ∉ S c := (mem_filter.mp h1).2
        have hle8 : w c ≤ 8 := by have : ¬ 9 ≤ w c := fun h => h2' (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        have := hav_lb c hvS
        exact mem_filter.mpr ⟨mem_univ _, hvS, by omega⟩
      have hcard := card_le_card hsub
      have hsdiff := le_card_sdiff (univ.filter fun c : Fin 6 => 9 ≤ w c) (univ.filter fun c : Fin 6 => v ∉ S c)
      change (univ.filter fun c : Fin 6 => 9 ≤ w c).card ≤ 1 at hcnt9
      rw [hnotS] at hsdiff; split_ifs at hneed_v <;> omega
    · -- (1, 0): d2 = 9, need <= 3, v ∉ S c for 5 colors, <= 1 has w >= 9
      have hsub : ((univ.filter fun c : Fin 6 => v ∉ S c) \ (univ.filter fun c : Fin 6 => 9 ≤ w c)) ⊆
          univ.filter fun c : Fin 6 => v ∉ S c ∧ 1 ≤ avail v c := fun c hc => by
        obtain ⟨h1, h2'⟩ := mem_sdiff.mp hc
        have hvS : v ∉ S c := (mem_filter.mp h1).2
        have hle8 : w c ≤ 8 := by have : ¬ 9 ≤ w c := fun h => h2' (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        have := hav_lb c hvS
        exact mem_filter.mpr ⟨mem_univ _, hvS, by omega⟩
      have hcard := card_le_card hsub
      have hsdiff := le_card_sdiff (univ.filter fun c : Fin 6 => 9 ≤ w c) (univ.filter fun c : Fin 6 => v ∉ S c)
      change (univ.filter fun c : Fin 6 => 9 ≤ w c).card ≤ 1 at hcnt9
      rw [hnotS] at hsdiff; split_ifs at hneed_v <;> omega
    · -- (0, 2): d2 = 8, need <= 2, v ∉ S c for 4 colors, <= 2 have w >= 8
      have hsub : ((univ.filter fun c : Fin 6 => v ∉ S c) \ (univ.filter fun c : Fin 6 => 8 ≤ w c)) ⊆
          univ.filter fun c : Fin 6 => v ∉ S c ∧ 1 ≤ avail v c := fun c hc => by
        obtain ⟨h1, h2'⟩ := mem_sdiff.mp hc
        have hvS : v ∉ S c := (mem_filter.mp h1).2
        have hle7 : w c ≤ 7 := by have : ¬ 8 ≤ w c := fun h => h2' (mem_filter.mpr ⟨mem_univ _, h⟩); omega
        have := hav_lb c hvS
        exact mem_filter.mpr ⟨mem_univ _, hvS, by omega⟩
      have hcard := card_le_card hsub
      have hsdiff := le_card_sdiff (univ.filter fun c : Fin 6 => 8 ≤ w c) (univ.filter fun c : Fin 6 => v ∉ S c)
      change (univ.filter fun c : Fin 6 => 8 ≤ w c).card ≤ 2 at hcnt8
      rw [hnotS] at hsdiff; split_ifs at hneed_v <;> omega
  -- Construct an initial valid schedule A0
  have hex_sched : ∃ A : Fin 6 → Block13,
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v) := by
    let Cv : Fin 13 → Finset (Fin 6) := fun v =>
      if hv : v ∈ P then (exists_subset_card_eq (hcand_ge v hv)).choose else ∅
    have hCv : ∀ v (hv : v ∈ P), Cv v ⊆ (univ.filter fun c : Fin 6 => v ∉ S c ∧ 1 ≤ avail v c) ∧ (Cv v).card = need v := by
      intro v hv
      simp only [Cv, dif_pos hv]
      exact (exists_subset_card_eq (hcand_ge v hv)).choose_spec
    refine ⟨fun c => P.filter fun v => c ∈ Cv v, fun c => filter_subset _ P, fun c v hv => ?_, fun v hvP => ?_⟩
    · obtain ⟨hvP, hcCv⟩ := mem_filter.mp hv
      exact (mem_filter.mp ((hCv v hvP).1 hcCv)).2
    · have heq : (univ.filter fun c : Fin 6 => v ∈ P.filter fun u => c ∈ Cv u) = Cv v := by
        ext c; simp [hvP]
      rw [heq]; exact (hCv v hvP).2
  -- Minimize E_w over all valid schedules via Nat.find
  let ValidP : (Fin 6 → Block13) → Prop := fun A =>
    (∀ c, A c ⊆ P) ∧ (∀ c, ∀ v ∈ A c, v ∉ S c ∧ 1 ≤ avail v c) ∧
    (∀ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card = need v)
  let Ew : (Fin 6 → Block13) → ℕ := fun A =>
    10000 * (∑ c : Fin 6, (w c + (A c).card) ^ 2) +
    100 * (∑ c : Fin 6, w c * (A c).card) +
    (∑ c : Fin 6, (A c).card ^ 2)
  have hex_val : ∃ m : ℕ, ∃ A : Fin 6 → Block13, ValidP A ∧ Ew A = m := by
    obtain ⟨A0, h1, h2, h3⟩ := hex_sched
    exact ⟨Ew A0, A0, ⟨h1, h2, h3⟩, rfl⟩
  obtain ⟨A, ⟨hAsub, hAval, hAdeg⟩, hAEw⟩ := Nat.find_spec hex_val
  have hAmin : ∀ A' : Fin 6 → Block13, ValidP A' → Ew A ≤ Ew A' := fun A' hA' =>
    hAEw.symm ▸ Nat.find_min' hex_val ⟨A', hA', rfl⟩
  let W : Fin 6 → ℕ := fun c => w c + (A c).card
  -- E_w-minimality swap property
  have hswap : ∀ c₁ c₂ v, v ∈ A c₁ → v ∉ A c₂ → v ∉ S c₂ → 1 ≤ avail v c₂ →
      W c₁ ≤ W c₂ + 1 ∧ (w c₂ < w c₁ → W c₁ ≤ W c₂) := by
    intro c₁ c₂ v hv1 hv2 hvS2 hav2
    have hne : c₁ ≠ c₂ := fun h => hv2 (h ▸ hv1)
    let A' : Fin 6 → Block13 := fun c =>
      if c = c₁ then (A c₁).erase v else if c = c₂ then insert v (A c₂) else A c
    have hA'V : ValidP A' := by
      refine ⟨fun c => ?_, fun c u hu => ?_, fun u huP => ?_⟩
      · dsimp only [A']; split_ifs
        · exact (erase_subset v _).trans (hAsub c₁)
        · exact insert_subset (hAsub c₁ hv1) (hAsub c₂)
        · exact hAsub c
      · dsimp only [A'] at hu; split_ifs at hu with h1 h2
        · rw [h1]; exact hAval c₁ u (mem_of_mem_erase hu)
        · rw [h2]; rcases mem_insert.mp hu with rfl | hu2
          · exact ⟨hvS2, hav2⟩
          · exact hAval c₂ u hu2
        · exact hAval c u hu
      · by_cases huv : u = v
        · subst huv
          have hfeq : (univ.filter fun c : Fin 6 => u ∈ A' c) =
              insert c₂ ((univ.filter fun c : Fin 6 => u ∈ A c).erase c₁) := by
            ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase, A']
            by_cases hc1 : c = c₁
            · subst hc1; simp [hne]
            · by_cases hc2 : c = c₂
              · subst hc2; simp [hc1]
              · simp [hc1, hc2]
          have hc1m : c₁ ∈ univ.filter fun c : Fin 6 => u ∈ A c := mem_filter.mpr ⟨mem_univ _, hv1⟩
          have hc2n : c₂ ∉ (univ.filter fun c : Fin 6 => u ∈ A c).erase c₁ := fun h => hv2 (mem_filter.mp (mem_of_mem_erase h)).2
          rw [hfeq, card_insert_of_notMem hc2n, card_erase_of_mem hc1m, hAdeg u huP]
          have hpos : 1 ≤ (univ.filter fun c : Fin 6 => u ∈ A c).card := card_pos.mpr ⟨c₁, hc1m⟩
          rw [hAdeg u huP] at hpos; omega
        · have hfeq : (univ.filter fun c : Fin 6 => u ∈ A' c) = univ.filter fun c : Fin 6 => u ∈ A c := by
            ext c; simp only [mem_filter, mem_univ, true_and, A']
            split_ifs with h1 h2
            · rw [h1]; exact ⟨fun h => mem_of_mem_erase h, fun h => mem_erase.mpr ⟨huv, h⟩⟩
            · rw [h2]; exact ⟨fun h => (mem_insert.mp h).resolve_left huv, fun h => mem_insert_of_mem h⟩
            · exact Iff.rfl
          rw [hfeq, hAdeg u huP]
    have hle := hAmin A' hA'V
    have hL1pos : 1 ≤ (A c₁).card := card_pos.mpr ⟨v, hv1⟩
    obtain ⟨L1', hL1'⟩ := Nat.exists_eq_succ_of_ne_zero (show (A c₁).card ≠ 0 by omega)
    have hL1eq : (A c₁).card = L1' + 1 := hL1'
    have hA'1 : (A' c₁).card = L1' := by dsimp only [A']; rw [if_pos rfl, card_erase_of_mem hv1, hL1eq]; omega
    have hA'2 : (A' c₂).card = (A c₂).card + 1 := by
      dsimp only [A']; rw [if_neg hne.symm, if_pos rfl, card_insert_of_notMem hv2]
    have hsum1 := sum_update_two (fun c => (w c + (A c).card) ^ 2) (fun c => (w c + (A' c).card) ^ 2) c₁ c₂ hne
      (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
    have hsum2 := sum_update_two (fun c => w c * (A c).card) (fun c => w c * (A' c).card) c₁ c₂ hne
      (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
    have hsum3 := sum_update_two (fun c => (A c).card ^ 2) (fun c => (A' c).card ^ 2) c₁ c₂ hne
      (fun c h1 h2 => by dsimp only [A']; rw [if_neg h1, if_neg h2])
    have hw1_le : w c₁ ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    have hw2_le : w c₂ ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    have hL1_le : L1' + 1 ≤ 13 := by rw [← hL1eq]; exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    have hL2_le : (A c₂).card ≤ 13 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    dsimp only [Ew] at hle
    rw [hA'1, hA'2, hL1eq] at hsum1 hsum2 hsum3
    have hres := Ew_swap_arith hw1_le hw2_le hL1_le hL2_le hsum1 hsum2 hsum3 hle
    rw [← hL1eq] at hres
    exact hres
  -- Sum of L(c) = sum of need(v), hence sum of W(c)!
  have hsum_L : ∑ c : Fin 6, (A c).card = (∑ v ∈ P, d2 v) - 6 * P.card - 1 := by
    have h1 : ∑ c : Fin 6, (A c).card = ∑ v ∈ P, need v := by
      calc ∑ c : Fin 6, (A c).card
          = ∑ c : Fin 6, ∑ v ∈ P, if v ∈ A c then 1 else 0 := sum_congr rfl fun c _ => by
              rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
              exact ⟨fun h => ⟨hAsub c h, h⟩, fun h => h.2⟩
        _ = ∑ v ∈ P, ∑ c : Fin 6, if v ∈ A c then 1 else 0 := sum_comm
        _ = ∑ v ∈ P, (univ.filter fun c : Fin 6 => v ∈ A c).card := sum_congr rfl fun v _ => by
              rw [sum_boole, Nat.cast_id]
        _ = ∑ v ∈ P, need v := sum_congr rfl hAdeg
    rw [h1]
    have h2 : (∑ v ∈ P, need v) + 6 * P.card + 1 = ∑ v ∈ P, d2 v := by
      have hpt : ∀ v ∈ P, need v + 6 + (if v = s then 1 else 0) = d2 v := fun v hv => by
        have hd8 : 8 ≤ d2 v := (mem_filter.mp hv).2
        simp only [need, if_pos hv]; split_ifs <;> omega
      have hs := sum_congr rfl hpt
      simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq'] at hs
      have hsP' : s ∈ P := hsP
      rw [if_pos hsP'] at hs
      change (∑ v ∈ P, need v) + P.card * 6 + 1 = ∑ v ∈ P, d2 v at hs
      omega
    omega
  have hsum_W : ∑ c : Fin 6, W c = 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 6 * P.card - 1 := by
    have h1 : ∑ c : Fin 6, W c = (∑ c : Fin 6, w c) + ∑ c : Fin 6, (A c).card := sum_add_distrib
    have hd_ge : 6 * P.card + 1 ≤ ∑ v ∈ P, d2 v := by
      have h1' : ∑ v ∈ P, 8 ≤ ∑ v ∈ P, d2 v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      rw [sum_const, smul_eq_mul] at h1'
      have : 1 ≤ P.card := card_pos.mpr hPne
      omega
    rw [h1, hsum_w, hsum_L]; omega
  -- Light colors always have W(c) <= 9!
  have hW_light_le9 : ∀ c₁ : Fin 6, w c₁ ≤ 4 → W c₁ ≤ 9 := by
    intro c₁ hw1; by_contra hgt
    have hW1_ge10 : 10 ≤ W c₁ := by omega
    have hL1_ge6 : 6 ≤ (A c₁).card := by change 10 ≤ w c₁ + (A c₁).card at hW1_ge10; omega
    have hP02_le3 : (P.filter fun v => d4 v = 0 ∧ d3 v = 2).card ≤ 3 := by
      have hsub : (P.filter fun v => d4 v = 0 ∧ d3 v = 2) ⊆ univ.filter fun v : Fin 13 => d4 v = 0 :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
      have := card_le_card hsub; omega
    have hpt : ∀ c : Fin 6, c ≠ c₁ → 9 ≤ W c + (A c₁ ∩ S c).card := fun c hne => by
      by_cases hW9 : 9 ≤ W c
      · omega
      · by_cases hw8 : w c ≤ 7
        · have hsub : A c₁ \ A c ⊆ A c₁ ∩ S c := fun v hv => by
            obtain ⟨hv1, hvn⟩ := mem_sdiff.mp hv
            refine mem_inter.mpr ⟨hv1, ?_⟩
            by_contra hvS
            have hd8 : 8 ≤ d2 v := (mem_filter.mp (hAsub c₁ hv1)).2
            have hav := hav_lb_all v c hvS
            have hsw := (hswap c₁ c v hv1 hvn hvS (by omega)).1
            omega
          have hc1 := card_le_card hsub
          have hsdiff := le_card_sdiff (A c) (A c₁)
          have hw3 := hw_ge3' c
          change 9 ≤ w c + (A c).card + (A c₁ ∩ S c).card
          omega
        · by_cases hweq8 : w c = 8
          · let P02 := P.filter fun v => d4 v = 0 ∧ d3 v = 2
            have hsub : A c₁ \ A c ⊆ (A c₁ ∩ S c) ∪ P02 := fun v hv => by
              obtain ⟨hv1, hvn⟩ := mem_sdiff.mp hv
              by_cases hvS : v ∈ S c
              · exact mem_union_left _ (mem_inter.mpr ⟨hv1, hvS⟩)
              · by_cases hd9 : 9 ≤ d2 v
                · have hav := hav_lb_all v c hvS
                  have hsw := (hswap c₁ c v hv1 hvn hvS (by omega)).1
                  omega
                · rcases htypes v (hAsub c₁ hv1) with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, _⟩
                  · omega
                  · omega
                  · omega
                  · exact mem_union_right _ (mem_filter.mpr ⟨hAsub c₁ hv1, h4, h3⟩)
            have hc1 := (card_le_card hsub).trans (card_union_le _ _)
            have hsdiff := le_card_sdiff (A c) (A c₁)
            have hP02' : P02.card ≤ 3 := hP02_le3
            change 9 ≤ w c + (A c).card + (A c₁ ∩ S c).card
            omega
          · change 9 ≤ w c + (A c).card + (A c₁ ∩ S c).card; omega
    have hsum_ge : 55 ≤ (∑ c : Fin 6, W c) + ∑ c : Fin 6, (A c₁ ∩ S c).card := by
      have h1 : ∑ c : Fin 6, (if c = c₁ then 10 else 9) ≤ ∑ c : Fin 6, (W c + (A c₁ ∩ S c).card) :=
        sum_le_sum (s := univ) fun c _ => by
          split_ifs with h
          · subst h; omega
          · exact hpt c h
      rw [sum_add_distrib] at h1
      have h55 : ∑ c : Fin 6, (if c = c₁ then 10 else 9) = 55 := by
        rw [← add_sum_erase _ _ (mem_univ c₁), if_pos rfl]
        have hrem : ∑ c ∈ univ.erase c₁, (if c = c₁ then 10 else 9) = ∑ _c ∈ univ.erase c₁, 9 :=
          sum_congr rfl fun c hc => if_neg (mem_erase.mp hc).1
        rw [hrem, sum_const, card_erase_of_mem (mem_univ c₁), card_univ, Fintype.card_fin]
        norm_num
      omega
    have hsum_inter : ∑ c : Fin 6, (A c₁ ∩ S c).card ≤ ∑ v ∈ P, (d4 v + d3 v) := by
      calc ∑ c : Fin 6, (A c₁ ∩ S c).card
          = ∑ c : Fin 6, ∑ v ∈ A c₁, if v ∈ S c then 1 else 0 := sum_congr rfl fun c _ => by
              rw [sum_boole, Nat.cast_id]; rfl
        _ = ∑ v ∈ A c₁, ∑ c : Fin 6, if v ∈ S c then 1 else 0 := sum_comm
        _ = ∑ v ∈ A c₁, (univ.filter fun c : Fin 6 => v ∈ S c).card := sum_congr rfl fun v _ => by
              rw [sum_boole, Nat.cast_id]
        _ = ∑ v ∈ A c₁, (d4 v + d3 v) := sum_congr rfl fun v _ => hinS_card v
        _ ≤ ∑ v ∈ P, (d4 v + d3 v) := sum_le_sum_of_subset (hAsub c₁)
    omega
  -- Heavy colors with w(c) >= 9 always have L(c) <= 1!
  have hge9_L_le1 : ∀ c₁ : Fin 6, 9 ≤ w c₁ → (A c₁).card ≤ 1 := by
    intro c₁ hw1; by_contra hgt
    have hL1_ge2 : 2 ≤ (A c₁).card := by omega
    have hW1_ge11 : 11 ≤ W c₁ := by change 11 ≤ w c₁ + (A c₁).card; omega
    -- First show d >= 4 (i.e. at most 2 heavy colors, since w(c₁)+2b(c₁) >= 13 and sum(w+2b) <= 40)!
    let Light := univ.filter fun c : Fin 6 => w c ≤ 4
    have hd_ge4 : 4 ≤ Light.card := by
      by_contra hd_lt
      let Heavy := univ.filter fun c : Fin 6 => 6 ≤ w c
      have hpart : Light.card + Heavy.card = 6 := by
        have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun c => w c ≤ 4)
        have heq : (univ.filter fun c : Fin 6 => ¬ w c ≤ 4) = Heavy := by
          ext c; simp only [mem_filter, mem_univ, true_and, Heavy]
          have h1 := hw_eq' c; have h3 := hw_ge3' c
          have ha := ha_le2 c
          have : a c = 0 ∨ a c = 1 ∨ a c = 2 := by omega
          rcases this with h0 | h0 | h0 <;> omega
        rw [heq, card_univ, Fintype.card_fin] at hsp; exact hsp
      have hH_ge3 : 3 ≤ Heavy.card := by omega
      have hsum_w2b : ∑ c : Fin 6, (w c + 2 * b c) = 20 + 5 * n3 := by
        rw [sum_add_distrib, ← mul_sum, hsum_w, hsum_b]; omega
      have hpt : ∀ c : Fin 6, (if c = c₁ then 13 else if c ∈ Heavy then 8 else 4) ≤
          w c + 2 * b c := fun c => by
        have h1 := hw_eq' c; have h3 := hw_ge3' c; have ha := ha_le2 c
        split_ifs with hc1 hcH
        · subst hc1
          have : a c = 0 ∨ a c = 1 ∨ a c = 2 := by omega
          rcases this with h0 | h0 | h0 <;> omega
        · have h6 : 6 ≤ w c := (mem_filter.mp hcH).2
          have : a c = 0 ∨ a c = 1 ∨ a c = 2 := by omega
          rcases this with h0 | h0 | h0 <;> omega
        · rcases Nat.eq_zero_or_pos (b c) with hb0 | hbpos <;> omega
      have hs := sum_le_sum (s := univ) fun c _ => hpt c
      have hc1H : c₁ ∈ Heavy := mem_filter.mpr ⟨mem_univ _, by omega⟩
      have hlhs : ∑ c : Fin 6, (if c = c₁ then 13 else if c ∈ Heavy then 8 else 4) =
          13 + 8 * (Heavy.card - 1) + 4 * (6 - Heavy.card) := by
        rw [← add_sum_erase _ _ (mem_univ c₁), if_pos rfl]
        have h2 : ∑ c ∈ univ.erase c₁, (if c = c₁ then 13 else if c ∈ Heavy then 8 else 4) =
            ∑ c ∈ univ.erase c₁, (4 + if c ∈ Heavy.erase c₁ then 4 else 0) :=
          sum_congr rfl fun c hc => by
            rw [if_neg (mem_erase.mp hc).1]
            by_cases hm : c ∈ Heavy
            · rw [if_pos hm, if_pos (mem_erase.mpr ⟨(mem_erase.mp hc).1, hm⟩)]
            · rw [if_neg hm, if_neg (fun h' => hm (mem_of_mem_erase h'))]
        rw [h2, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ c₁), card_univ, Fintype.card_fin,
            sum_ite_mem, inter_eq_right.mpr (erase_subset_erase c₁ (subset_univ Heavy)), sum_const,
            card_erase_of_mem hc1H, smul_eq_mul, smul_eq_mul]
        omega
      omega
    -- Helper: any color c with w c >= 6 and W c >= 10 has A c ⊆ W0 (all v ∈ A c have d4 v = 0)!
    have hA_in_W0 : ∀ c : Fin 6, 6 ≤ w c → 10 ≤ W c → ∀ v ∈ A c, d4 v = 0 ∧ 10 ≤ d2 v := by
      intro c hwc hWc v hvA
      have hcov_L : ∀ c' ∈ Light, v ∈ A c' ∨ v ∈ S c' := fun c' hc' => by
        by_contra hnot; push Not at hnot
        have hw' : w c' ≤ 4 := (mem_filter.mp hc').2
        have hW' : W c' ≤ 9 := hW_light_le9 c' hw'
        have hd8 : 8 ≤ d2 v := (mem_filter.mp (hAsub c hvA)).2
        have hav := hav_lb_all v c' hnot.2
        have hsw := (hswap c c' v hvA hnot.1 hnot.2 (by omega)).2 (by omega)
        omega
      have hsub_L : Light ⊆ ((univ.filter fun c' : Fin 6 => v ∈ A c').erase c) ∪ (univ.filter fun c' : Fin 6 => v ∈ S c') := fun c' hc' => by
        rcases hcov_L c' hc' with hA' | hS'
        · have hne : c' ≠ c := fun h => by subst h; have := (mem_filter.mp hc').2; omega
          exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hA'⟩⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hS'⟩)
      have hcard := (card_le_card hsub_L).trans (card_union_le _ _)
      have hcm : c ∈ univ.filter fun c' : Fin 6 => v ∈ A c' := mem_filter.mpr ⟨mem_univ _, hvA⟩
      rw [card_erase_of_mem hcm, hAdeg v (hAsub c hvA), hinS_card v] at hcard
      have hnv : need v = if v = s then d2 v - 7 else d2 v - 6 := if_pos (hAsub c hvA)
      rcases htypes v (hAsub c hvA) with ⟨h4, _, h2⟩ | ⟨h4, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩
      · exact ⟨h4, by omega⟩
      · exact ⟨h4, by omega⟩
      · split_ifs at hnv <;> omega
      · split_ifs at hnv <;> omega
    -- Pick v ∈ A c₁ with v ≠ s (exists since (A c₁).card >= 2)!
    have hex_v : ∃ v ∈ A c₁, v ≠ s := by
      have hne : ((A c₁).erase s).Nonempty := by
        apply card_pos.mp
        by_cases h : s ∈ A c₁
        · rw [card_erase_of_mem h]; omega
        · rw [erase_eq_of_notMem h]; omega
      obtain ⟨v, hv⟩ := hne; exact ⟨v, mem_of_mem_erase hv, (mem_erase.mp hv).1⟩
    obtain ⟨v, hv1, hvne⟩ := hex_v
    obtain ⟨hv4, hv2_ge10⟩ := hA_in_W0 c₁ (by omega) (by omega) v hv1
    -- Since v ≠ s and c00 <= 1, v must be (0, 1) (d2 = 10, need = 4, d4 + d3 = 1)!
    have hv01 : d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10 := by
      rcases htypes v (hAsub c₁ hv1) with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · have hs12 : d2 s = 12 := by
          have hsm : d2 v ≤ d2 s := hsmax v (hAsub c₁ hv1)
          rcases htypes s hsP with ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ <;> omega
        have hs00 : d4 s = 0 ∧ d3 s = 0 := by
          rcases htypes s hsP with ⟨a, b, _⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩ | ⟨_, _, hs2⟩
          · exact ⟨a, b⟩
          · omega
          · omega
          · omega
        have hsub : ({v, s} : Block13) ⊆ univ.filter fun u : Fin 13 => d4 u = 0 ∧ d3 u = 0 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, h4, h3⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs00⟩))
        have := card_le_card hsub; rw [card_pair hvne] at this; omega
      · exact ⟨h4, h3, h2⟩
      · omega
      · omega
    -- At most 4 of the 5 colors c ≠ c₁ have v ∈ A c ∨ v ∈ S c, so some c₂ ≠ c₁ misses v!
    have hex_c2 : ∃ c₂ : Fin 6, c₂ ≠ c₁ ∧ v ∉ A c₂ ∧ v ∉ S c₂ := by
      by_contra hall; push Not at hall
      have hsub : (univ : Finset (Fin 6)).erase c₁ ⊆
          ((univ.filter fun c : Fin 6 => v ∈ A c).erase c₁) ∪ (univ.filter fun c : Fin 6 => v ∈ S c) := fun c hc => by
        by_cases hA' : v ∈ A c
        · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hc).1, mem_filter.mpr ⟨mem_univ _, hA'⟩⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hall c (mem_erase.mp hc).1 hA'⟩)
      have hcard := (card_le_card hsub).trans (card_union_le _ _)
      have hc1m : c₁ ∈ univ.filter fun c : Fin 6 => v ∈ A c := mem_filter.mpr ⟨mem_univ _, hv1⟩
      rw [card_erase_of_mem (mem_univ c₁), card_univ, Fintype.card_fin,
          card_erase_of_mem hc1m, hAdeg v (hAsub c₁ hv1), hinS_card v] at hcard
      have hnv : need v = 4 := by simp [need, if_pos (hAsub c₁ hv1), if_neg hvne, hv01.2.2]
      omega
    obtain ⟨c₂, hne21, hvnA2, hvnS2⟩ := hex_c2
    have hw2_le8 : w c₂ ≤ 8 := by
      by_contra h9
      have hsub : ({c₁, c₂} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => 9 ≤ w c :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hw1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by omega⟩))
      have := card_le_card hsub; rw [card_pair hne21.symm] at this
      change (univ.filter fun c : Fin 6 => 9 ≤ w c).card ≤ 1 at hcnt9; omega
    have hav2 := hav_lb_all v c₂ hvnS2
    have hW2_ge11 : 11 ≤ W c₂ := by
      have hsw := (hswap c₁ c₂ v hv1 hvnA2 hvnS2 (by omega)).2 (by omega); omega
    have hw2_ge6 : 6 ≤ w c₂ := by
      by_contra hlt; have : w c₂ ≤ 4 := by
        have h1 := hw_eq' c₂; have h3 := hw_ge3' c₂; have ha := ha_le2 c₂
        have : a c₂ = 0 ∨ a c₂ = 1 ∨ a c₂ = 2 := by omega
        rcases this with h0 | h0 | h0 <;> omega
      have := hW_light_le9 c₂ this; omega
    have hL2_ge3 : 3 ≤ (A c₂).card := by change 11 ≤ w c₂ + (A c₂).card at hW2_ge11; omega
    have hW0_ge4 : 4 ≤ (univ.filter fun u : Fin 13 => d4 u = 0).card := by
      have hsub : insert v (A c₂) ⊆ univ.filter fun u : Fin 13 => d4 u = 0 :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hv4⟩)
          (fun u hu => mem_filter.mpr ⟨mem_univ _, (hA_in_W0 c₂ hw2_ge6 (by omega) u hu).1⟩)
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hvnA2] at hc; omega
    omega
  exact ⟨A, hAsub, hAval, hAdeg, hswap, hsum_W, hW_light_le9, hge9_L_le1⟩

-- Section 5: Heavy static staircase, light backward peeling, and OMA.solution

/-- Helper: universal `avail` lower bound with `bonus` when `1 ≤ avail`. -/
private lemma avail_ge_with_bonus (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : Block13) (hvB : v ∉ B)
    (hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card) :
    let bonus := if (∃ bv ∈ L, 3 ≤ bv.card ∧ v ∈ bv ∧ (bv ∩ B).Nonempty) then 1 else 0
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - B.card + bonus ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  intro bonus
  dsimp only [bonus]
  split_ifs with hex
  · obtain ⟨bv, hbvL, hbv3, hvbv, hinter⟩ := hex
    have h1 := avail_L2_ge_sub_pred_of_inter L hlin v bv B hbvL hbv3 hvbv hvB hinter
    have hBpos : 1 ≤ B.card := by
      obtain ⟨z, hz⟩ := hinter; exact card_pos.mpr ⟨z, (mem_inter.mp hz).2⟩
    have h1' : (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (B.card - 1) ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := h1
    omega
  · have h2 := avail_L2_ge_sub_card L hlin v B hvB
    rw [add_zero]; exact h2

/-- Helper: `bonus = 1` when `v ∈ S c₂` with `w c₂ ≤ 4` and `w c₁ ≥ w c₂ + 5` (or `≥ w c₂ + 4 ∧ b c₁ ≥ 1`). -/
private lemma bonus_of_w2min (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (c3 : ↑L3 → Fin 6)
    (S : Fin 6 → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (b : Fin 6 → ℕ)
    (hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card)
    (hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3),
      c3 A = c₁ → (S c₂).card + A.1.card < (S c₁).card → (A.1 ∩ S c₂).Nonempty)
    (hlight_one : ∀ c, (S c).card ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1)
    {c₁ c₂ : Fin 6} {v : Fin 13}
    (hvS2 : v ∈ S c₂) (hw2 : (S c₂).card ≤ 4)
    (hgap : (S c₂).card + 5 ≤ (S c₁).card ∨ ((S c₂).card + 4 ≤ (S c₁).card ∧ 1 ≤ b c₁)) :
    ∃ bv ∈ L, 3 ≤ bv.card ∧ v ∈ bv ∧ (bv ∩ S c₁).Nonempty := by
  have hmem2 : v ∈ (L3.attach.filter fun A => c3 A = c₂).biUnion fun A => A.1 := by rw [← hS_def]; exact hvS2
  obtain ⟨B₂, hB₂f, hvB₂⟩ := mem_biUnion.mp hmem2
  have hB2m : B₂.1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3_def]; exact B₂.2
  have hB2L : B₂.1 ∈ L ∧ 3 ≤ B₂.1.card := mem_filter.mp hB2m
  have hS2_eq : S c₂ = B₂.1 := by
    obtain ⟨B₀, hB₀⟩ := card_eq_one.mp (hlight_one c₂ hw2)
    have hB2eq : B₂ = B₀ := mem_singleton.mp (hB₀ ▸ hB₂f)
    rw [hS_def c₂, hB₀, singleton_biUnion, ← hB2eq]
  rcases hgap with h5 | ⟨h4, hb1⟩
  · have hF1ne : (L3.attach.filter fun A => c3 A = c₁).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have h0 : (S c₁).card = 0 := by rw [hS_def c₁, hemp]; simp
      omega
    obtain ⟨A₁, hA₁f⟩ := hF1ne
    have hA₁m : A₁.1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3_def]; exact A₁.2
    have hA₁L : A₁.1 ∈ L := (mem_filter.mp hA₁m).1
    have hA₁4 : A₁.1.card ≤ 4 := hb4 A₁.1 hA₁L
    obtain ⟨z, hz⟩ := hw2_inter c₁ c₂ A₁ (mem_filter.mp hA₁f).2 (by omega)
    rw [hS2_eq] at hz
    have hzS1 : z ∈ S c₁ := by
      rw [hS_def c₁]; exact mem_biUnion.mpr ⟨A₁, hA₁f, (mem_inter.mp hz).1⟩
    exact ⟨B₂.1, hB2L.1, hB2L.2, hvB₂, ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, hzS1⟩⟩⟩
  · have hF1ne : (L3.attach.filter fun A => c3 A = c₁ ∧ A.1.card = 3).Nonempty :=
      card_pos.mp (by rw [← hb_def c₁]; omega)
    obtain ⟨A₁, hA₁f⟩ := hF1ne
    have hA₁c : c3 A₁ = c₁ := (mem_filter.mp hA₁f).2.1
    have hA₁3 : A₁.1.card = 3 := (mem_filter.mp hA₁f).2.2
    obtain ⟨z, hz⟩ := hw2_inter c₁ c₂ A₁ hA₁c (by omega)
    rw [hS2_eq] at hz
    have hzS1 : z ∈ S c₁ := by
      rw [hS_def c₁]; exact mem_biUnion.mpr ⟨A₁, mem_filter.mpr ⟨mem_attach _ _, hA₁c⟩, (mem_inter.mp hz).1⟩
    exact ⟨B₂.1, hB2L.1, hB2L.2, hvB₂, ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, hzS1⟩⟩⟩

/-- Helper: `bonus = 1` when `v` lies in a 4-block and `a c = 2` (by `hno3`). -/
private lemma bonus_of_a2 (L L3 : Finset Block13) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin 6 → Block13)
    (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    {c : Fin 6} {v : Fin 13}
    (hv4 : 1 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card)
    (ha2 : 2 ≤ (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card) :
    ∃ bv ∈ L, 3 ≤ bv.card ∧ v ∈ bv ∧ (bv ∩ S c).Nonempty := by
  obtain ⟨Q, hQf⟩ := card_pos.mp hv4
  obtain ⟨hQL, hQ4, hvQ⟩ := mem_filter.mp hQf
  obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq ha2
  obtain ⟨A₁, A₂, h12, hs2eq⟩ := card_eq_two.mp hs2card
  have hm1 := hs2sub (hs2eq ▸ mem_insert_self _ _)
  have hm2 := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hd12 : Disjoint A₁.1 A₂.1 := by
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, hu1, hu2⟩ := hnd
    exact hc3 A₁ A₂ h12 ⟨u, mem_inter.mpr ⟨hu1, hu2⟩⟩ ((mem_filter.mp hm1).2.1.trans (mem_filter.mp hm2).2.1.symm)
  refine ⟨Q, hQL, by omega, hvQ, ?_⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hQdisj : Disjoint Q (S c) := disjoint_iff_inter_eq_empty.mpr hemp
  have hsub1 : A₁.1 ⊆ S c := by
    rw [hS_def c]; exact subset_biUnion_of_mem (u := fun Z : ↑L3 => Z.1) (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hm1).2.1⟩)
  have hsub2 : A₂.1 ⊆ S c := by
    rw [hS_def c]; exact subset_biUnion_of_mem (u := fun Z : ↑L3 => Z.1) (mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hm2).2.1⟩)
  have hA1m : A₁.1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3_def]; exact A₁.2
  have hA2m : A₂.1 ∈ L.filter fun b => 3 ≤ b.card := by rw [← hL3_def]; exact A₂.2
  exact hno3 ⟨Q, hQL, A₁.1, (mem_filter.mp hA1m).1, A₂.1, (mem_filter.mp hA2m).1,
    hQ4, (mem_filter.mp hm1).2.2, (mem_filter.mp hm2).2.2,
    hQdisj.mono_right hsub1, hQdisj.mono_right hsub2, hd12⟩

/-- Universal stuck-color characterization for `CanLast U c`. -/
private lemma stuck_char (At : Block13) (w : ℕ) (score : Fin 13 → ℕ) (gain : Fin 13 → ℕ)
    (hscore_lb : ∀ v ∈ At, 7 + gain v - w ≤ score v)
    (hfail : ¬ ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    1 ≤ At.card ∧
    8 ≤ w + At.card ∧
    (w + At.card = 8 → ∀ v ∈ At, gain v = 0) ∧
    (w + At.card = 9 →
      (At.filter fun v => 1 ≤ gain v).card ≤ 1 ∨ ∀ v ∈ At, gain v ≤ 1) := by
  push Not at hfail
  obtain ⟨b, hb⟩ := hfail
  have hble : b < At.card := by
    have := card_le_card (filter_subset (fun v => score v ≤ b) At); omega
  have hLpos : 1 ≤ At.card := by omega
  have hWge8 : 8 ≤ w + At.card := by
    by_contra hlt
    have hempty : (At.filter fun v => score v ≤ b).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro v hv; have h1 := hscore_lb v (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2; omega
    omega
  refine ⟨hLpos, hWge8, fun hW8 v hv => ?_, fun hW9 => ?_⟩
  · by_contra hpos
    have hg1 : 1 ≤ gain v := by omega
    by_cases hblt : b < At.card - 1
    · have hempty : (At.filter fun u => score u ≤ b).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro u hu; have h1 := hscore_lb u (mem_filter.mp hu).1; have h2 := (mem_filter.mp hu).2; omega
      omega
    · have hbeq : b = At.card - 1 := by omega
      have hsub : At.filter (fun u => score u ≤ b) ⊆ At.erase v := fun u hu => by
        refine mem_erase.mpr ⟨fun huv => ?_, (mem_filter.mp hu).1⟩
        subst huv; have h1 := hscore_lb u hv; have h2 := (mem_filter.mp hu).2; omega
      have hc := card_le_card hsub; rw [card_erase_of_mem hv] at hc; omega
  · by_contra hnot; push Not at hnot
    obtain ⟨hge2, ⟨v₂, hv₂A, hg₂⟩⟩ := hnot
    have hAt_ge2 : 2 ≤ At.card := by
      have := card_le_card (filter_subset (fun v => 1 ≤ gain v) At); omega
    by_cases hblt : b < At.card - 2
    · have hempty : (At.filter fun u => score u ≤ b).card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro u hu; have h1 := hscore_lb u (mem_filter.mp hu).1; have h2 := (mem_filter.mp hu).2; omega
      omega
    · by_cases hbe2 : b = At.card - 2
      · have hdisj : Disjoint (At.filter fun u => score u ≤ b) (At.filter fun u => 1 ≤ gain u) :=
          disjoint_left.mpr fun u h1 h2 => by
            have := hscore_lb u (mem_filter.mp h1).1
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hle := card_le_card (union_subset (filter_subset (fun u => score u ≤ b) At) (filter_subset (fun u => 1 ≤ gain u) At))
        rw [card_union_of_disjoint hdisj] at hle; omega
      · have hbe1 : b = At.card - 1 := by omega
        have hsub : At.filter (fun u => score u ≤ b) ⊆ At.erase v₂ := fun u hu => by
          refine mem_erase.mpr ⟨fun huv => ?_, (mem_filter.mp hu).1⟩
          subst huv; have h1 := hscore_lb u hv₂A; have h2 := (mem_filter.mp hu).2; omega
        have hc := card_le_card hsub; rw [card_erase_of_mem hv₂A] at hc; omega

/-- Bundled context for `n_4 = 5`, `7 ≤ |L_3| ≤ 9`, `P.Nonempty`. -/
private structure Ctx where
  L : Finset Block13
  L3 : Finset Block13
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hW12 : 12 ≤ (L3.biUnion id).card
  hL3_lo : 7 ≤ L3.card
  hL3_hi : L3.card ≤ 9
  hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃
  c3 : ↑L3 → Fin 6
  hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  S : Fin 6 → Block13
  hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  a : Fin 6 → ℕ
  b : Fin 6 → ℕ
  ha_def : ∀ c, a c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  hb_def : ∀ c, b c = (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  hw_eq : ∀ c, (S c).card = 4 * a c + 3 * b c
  ha_le2 : ∀ c, a c ≤ 2
  hsum_a : ∑ c : Fin 6, a c = 5
  hsum_b : ∑ c : Fin 6, b c = (L.filter fun x => x.card = 3).card
  hn3_rng : 2 ≤ (L.filter fun x => x.card = 3).card ∧ (L.filter fun x => x.card = 3).card ≤ 4
  hw_ge3 : ∀ c, 3 ≤ (S c).card
  hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → (S c₂).card + A.1.card < (S c₁).card → (A.1 ∩ S c₂).Nonempty
  hlight_one : ∀ c, (S c).card ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1
  hcnt9 : (univ.filter fun c : Fin 6 => 9 ≤ (S c).card).card ≤ 1
  hcnt8 : (univ.filter fun c : Fin 6 => 8 ≤ (S c).card).card ≤ 2
  hcnt_heavy : (univ.filter fun c : Fin 6 => 6 ≤ (S c).card).card ≤ (L.filter fun x => x.card = 3).card - 1
  s : Fin 13
  hsP : s ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  hsmax : ∀ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card
  A : Fin 6 → Block13
  hAsub : ∀ c, A c ⊆ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  hAval : ∀ c, ∀ v ∈ A c, v ∉ S c ∧
    1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  hAdeg : ∀ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
    (univ.filter fun c : Fin 6 => v ∈ A c).card =
      if v = s then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 7
      else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6
  hswap : ∀ c₁ c₂ v, v ∈ A c₁ → v ∉ A c₂ → v ∉ S c₂ →
    1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card →
    (S c₁).card + (A c₁).card ≤ (S c₂).card + (A c₂).card + 1 ∧
    ((S c₂).card < (S c₁).card → (S c₁).card + (A c₁).card ≤ (S c₂).card + (A c₂).card)
  hsum_W : ∑ c : Fin 6, ((S c).card + (A c).card) =
    20 + 3 * (L.filter fun x => x.card = 3).card +
      (∑ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card) -
      6 * (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card - 1
  hW_light_le9 : ∀ c, (S c).card ≤ 4 → (S c).card + (A c).card ≤ 9
  hge9_L_le1 : ∀ c, 9 ≤ (S c).card → (A c).card ≤ 1
  hc00_le1 : (univ.filter fun v : Fin 13 =>
    (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card ≤ 1
  h3w0_w1 : 3 * (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card +
    (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≤ 9
  htypes : ∀ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
    ((L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 ∧
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12) ∨
    ((L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1 ∧
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10) ∨
    ((L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0 ∧
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9) ∨
    ((L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 2 ∧
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 8)
  hPcard : (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤
    9 - (L.filter fun x => x.card = 3).card
  hsumW_47 : ∑ c : Fin 6, ((S c).card + (A c).card) ≤ 47
  hsumW_46 : (L.filter fun x => x.card = 3).card = 2 → ∑ c : Fin 6, ((S c).card + (A c).card) ≤ 46
  hsumW_d34_53 : (∑ c : Fin 6, ((S c).card + (A c).card)) +
    (∑ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
      ((L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card)) ≤ 53
  h_n3_3_P6 : (L.filter fun x => x.card = 3).card = 3 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 6 →
    ∑ c : Fin 6, ((S c).card + (A c).card) ≤ 46
  h_n3_4_ge10 : (L.filter fun x => x.card = 3).card = 4 →
    2 ≤ ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 4
  h_n3_4_no10 : (L.filter fun x => x.card = 3).card = 4 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 0 →
    (∑ c : Fin 6, ((S c).card + (A c).card)) +
      (∑ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
        ((L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card)) ≤ 51
  h_n3_4_P5_47 : (L.filter fun x => x.card = 3).card = 4 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    ∑ c : Fin 6, ((S c).card + (A c).card) = 47 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 1).card = 1 ∧
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card = 4
  h_n3_3_P5_47 : (L.filter fun x => x.card = 3).card = 3 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    ∑ c : Fin 6, ((S c).card + (A c).card) = 47 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card = 1
  h_n3_2_P7_46 : (L.filter fun x => x.card = 3).card = 2 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 7 →
    ∑ c : Fin 6, ((S c).card + (A c).card) = 46 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card = 7
  h_n3_3_P5_no10 : (L.filter fun x => x.card = 3).card = 3 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 0 →
    ∑ c : Fin 6, ((S c).card + (A c).card) ≤ 43
  h_n3_4_P5_no10_02 : (L.filter fun x => x.card = 3).card = 4 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 0 →
    1 ≤ ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 2).card →
    ∑ c : Fin 6, ((S c).card + (A c).card) ≤ 45
  h_n3_4_P5_52 : (L.filter fun x => x.card = 3).card = 4 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    (∑ c : Fin 6, ((S c).card + (A c).card)) +
      (∑ v ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card,
        ((L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card)) ≤ 52
  h_n3_4_P5_02_46 : (L.filter fun x => x.card = 3).card = 4 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    1 ≤ ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 2).card →
    ∑ c : Fin 6, ((S c).card + (A c).card) ≤ 46
  h_n3_2_P7_no10 : (L.filter fun x => x.card = 3).card = 2 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 7 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 0
  h_n3_4_P5_no00 : (L.filter fun x => x.card = 3).card = 4 →
    (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5 →
    ((univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).filter
      fun v => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ v ∈ b).card = 0).card = 0

namespace Ctx

private abbrev d2 (ctx : Ctx) (v : Fin 13) : ℕ := (ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).card
private abbrev d3 (ctx : Ctx) (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev d4 (ctx : Ctx) (v : Fin 13) : ℕ := (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev P (ctx : Ctx) : Block13 := univ.filter fun v : Fin 13 => 8 ≤ ctx.d2 v
private abbrev n3 (ctx : Ctx) : ℕ := (ctx.L.filter fun x => x.card = 3).card
private abbrev w (ctx : Ctx) (c : Fin 6) : ℕ := (ctx.S c).card
private abbrev W (ctx : Ctx) (c : Fin 6) : ℕ := ctx.w c + (ctx.A c).card
private abbrev need (ctx : Ctx) (v : Fin 13) : ℕ :=
  if v ∈ ctx.P then (if v = ctx.s then ctx.d2 v - 7 else ctx.d2 v - 6) else 0
private abbrev avail (ctx : Ctx) (v : Fin 13) (c : Fin 6) : ℕ :=
  ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c)).card
private abbrev bonus (ctx : Ctx) (v : Fin 13) (c : Fin 6) : ℕ :=
  if (∃ bv ∈ ctx.L, 3 ≤ bv.card ∧ v ∈ bv ∧ (bv ∩ ctx.S c).Nonempty) then 1 else 0
private abbrev Light (ctx : Ctx) : Finset (Fin 6) := univ.filter fun c : Fin 6 => ctx.w c ≤ 4
private abbrev Heavy (ctx : Ctx) : Finset (Fin 6) := univ.filter fun c : Fin 6 => 6 ≤ ctx.w c
private abbrev pastA (ctx : Ctx) (U : Finset (Fin 6)) (c : Fin 6) (v : Fin 13) : ℕ :=
  ((U.erase c).filter fun c' => v ∈ ctx.A c').card
private abbrev futU (ctx : Ctx) (U : Finset (Fin 6)) (v : Fin 13) : ℕ :=
  ((univ \ U).filter fun c' => v ∈ ctx.A c').card
private abbrev CanLast (ctx : Ctx) (U : Finset (Fin 6)) (c : Fin 6) : Prop :=
  ∀ k : ℕ, ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ k).card ≤ k

private lemma w_dichotomy (ctx : Ctx) (c : Fin 6) : ctx.w c ≤ 4 ∨ 6 ≤ ctx.w c := by
  dsimp only [w]
  have h1 := ctx.hw_eq c; have h3 := ctx.hw_ge3 c; have ha := ctx.ha_le2 c
  have : ctx.a c = 0 ∨ ctx.a c = 1 ∨ ctx.a c = 2 := by omega
  rcases this with h0 | h0 | h0 <;> omega

private lemma light_add_heavy (ctx : Ctx) : ctx.Light.card + ctx.Heavy.card = 6 := by
  have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun c => ctx.w c ≤ 4)
  have heq : (univ.filter fun c : Fin 6 => ¬ ctx.w c ≤ 4) = ctx.Heavy := by
    ext c; simp only [mem_filter, mem_univ, true_and]
    have := ctx.w_dichotomy c; omega
  rw [heq, card_univ, Fintype.card_fin] at hsp; exact hsp

private lemma heavy_pos (ctx : Ctx) : 1 ≤ ctx.Heavy.card := by
  by_contra h0
  have hall : ∀ c : Fin 6, ctx.a c + ctx.b c ≤ 1 := fun c => by
    have hnot : ¬ 6 ≤ ctx.w c := fun h => by
      have : 1 ≤ ctx.Heavy.card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, h⟩⟩; omega
    dsimp only [w] at hnot
    have := ctx.hw_eq c; omega
  have hsum : ∑ c : Fin 6, (ctx.a c + ctx.b c) ≤ 6 :=
    (sum_le_sum (s := univ) fun c _ => hall c).trans (by simp)
  rw [sum_add_distrib, ctx.hsum_a, ctx.hsum_b] at hsum
  have := ctx.hn3_rng; omega

private lemma light_ge3 (ctx : Ctx) : 3 ≤ ctx.Light.card := by
  have := ctx.light_add_heavy
  have hch : ctx.Heavy.card ≤ ctx.n3 - 1 := ctx.hcnt_heavy
  have hnr : 2 ≤ ctx.n3 ∧ ctx.n3 ≤ 4 := ctx.hn3_rng
  omega

private lemma inS_card (ctx : Ctx) (v : Fin 13) :
    (univ.filter fun c : Fin 6 => v ∈ ctx.S c).card = ctx.d4 v + ctx.d3 v := by
  have hL3v : (ctx.L3.attach.filter fun A => v ∈ A.1).card = ctx.d4 v + ctx.d3 v := by
    have h1 : (ctx.L3.attach.filter fun A => v ∈ A.1).card = (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card :=
      card_bij (fun A _ => A.1)
        (fun A hA => by
          have hAm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
          have hm := mem_filter.mp hAm
          exact mem_filter.mpr ⟨hm.1, hm.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, by rw [ctx.hL3_def]; exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2.2⟩, rfl⟩)
    rw [h1]
    have hu : (ctx.L.filter fun b => 3 ≤ b.card ∧ v ∈ b) =
        (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) := by
      ext b; simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hbL, hb3, hvb⟩; have := ctx.hb4 b hbL; by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
      · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨hbL, by omega, hvb⟩
    have hd : Disjoint (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b) (ctx.L.filter fun b => b.card = 3 ∧ v ∈ b) :=
      disjoint_left.mpr fun b h1 h2 => by have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    rw [hu, card_union_of_disjoint hd]
  rw [← hL3v]
  refine (card_bij (fun A _ => ctx.c3 A)
    (fun A hA => mem_filter.mpr ⟨mem_univ _, by rw [ctx.hS_def]; exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, (mem_filter.mp hA).2⟩⟩)
    (fun A hA B hB hcol => by
      by_contra hne
      exact ctx.hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hcol)
    (fun c hc => by
      have hm := (mem_filter.mp hc).2; rw [ctx.hS_def] at hm
      obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp hm
      exact ⟨A, mem_filter.mpr ⟨mem_attach _ _, hvA⟩, (mem_filter.mp hA).2⟩)).symm

private lemma pastA_add_futU (ctx : Ctx) {U : Finset (Fin 6)} {c : Fin 6} (hcU : c ∈ U) {v : Fin 13} (hvA : v ∈ ctx.A c) :
    ctx.pastA U c v + 1 + ctx.futU U v = ctx.need v := by
  have hpart : (univ.filter fun c' : Fin 6 => v ∈ ctx.A c') =
      insert c (((U.erase c).filter fun c' => v ∈ ctx.A c') ∪ ((univ \ U).filter fun c' => v ∈ ctx.A c')) := by
    ext c'; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_erase, mem_sdiff]
    by_cases hcc : c' = c
    · subst hcc; simp [hvA]
    · by_cases hU : c' ∈ U <;> simp [hcc, hU]
  have hd : Disjoint ((U.erase c).filter fun c' => v ∈ ctx.A c') ((univ \ U).filter fun c' => v ∈ ctx.A c') :=
    disjoint_left.mpr fun c' h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_of_mem_erase (mem_filter.mp h1).1)
  have hnot : c ∉ ((U.erase c).filter fun c' => v ∈ ctx.A c') ∪ ((univ \ U).filter fun c' => v ∈ ctx.A c') := by
    simp [hcU]
  have hdeg := ctx.hAdeg v (ctx.hAsub c hvA)
  rw [hpart, card_insert_of_notMem hnot, card_union_of_disjoint hd] at hdeg
  dsimp only [pastA, futU, need, d2]
  rw [if_pos (ctx.hAsub c hvA)]
  omega

private lemma score_ge_gain (ctx : Ctx) {U : Finset (Fin 6)} {c : Fin 6} (hcU : c ∈ U) {v : Fin 13} (hvA : v ∈ ctx.A c) :
    7 + (ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0) - ctx.w c ≤
      ctx.avail v c - ctx.pastA U c v := by
  have hvS := (ctx.hAval c v hvA).1
  have hvpos := (ctx.hAval c v hvA).2
  have hav := avail_ge_with_bonus ctx.L ctx.hlin v (ctx.S c) hvS hvpos
  have hpf := ctx.pastA_add_futU hcU hvA
  have hnv : ctx.need v = if v = ctx.s then ctx.d2 v - 7 else ctx.d2 v - 6 := if_pos (ctx.hAsub c hvA)
  have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.hAsub c hvA)).2
  change ctx.d2 v - ctx.w c + ctx.bonus v c ≤ ctx.avail v c at hav
  split_ifs at hnv ⊢ <;> omega

private lemma S_inter_P10_le (ctx : Ctx) (c : Fin 6) :
    ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.S c).card ≤ 3 * ctx.a c := by
  let Fc := ctx.L3.attach.filter fun A => ctx.c3 A = c ∧ A.1.card = 4
  have hsub : (ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.S c ⊆
      Fc.biUnion fun A => A.1.filter fun v => ctx.d4 v = 1 := by
    intro v hv
    obtain ⟨hvP1, hvSc⟩ := mem_inter.mp hv
    have hd4v : ctx.d4 v = 1 := (mem_filter.mp hvP1).2
    have hd3v : ctx.d3 v = 0 := by
      have ht := ctx.htypes v (mem_filter.mp hvP1).1
      dsimp only [d4, d3] at hd4v ⊢
      rcases ht with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, h3, _⟩ | ⟨h4, _, _⟩ <;> first | exact h3 | omega
    rw [ctx.hS_def c] at hvSc
    obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp hvSc
    have hAm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
    have hAL : A.1 ∈ ctx.L ∧ 3 ≤ A.1.card := mem_filter.mp hAm
    have hA4 : A.1.card = 4 := by
      have hle4 := ctx.hb4 A.1 hAL.1
      by_contra hne
      have h3 : A.1.card = 3 := by omega
      have hpos : 0 < ctx.d3 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL.1, h3, hvA⟩⟩
      omega
    exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, hA4⟩, mem_filter.mpr ⟨hvA, hd4v⟩⟩
  calc ((ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.S c).card
      ≤ (Fc.biUnion fun A => A.1.filter fun v => ctx.d4 v = 1).card := card_le_card hsub
    _ ≤ ∑ A ∈ Fc, (A.1.filter fun v => ctx.d4 v = 1).card := card_biUnion_le
    _ ≤ ∑ _A ∈ Fc, 3 := sum_le_sum fun A hA => by
          have hAm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
          exact quad_w1_le_three ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.hno3 A.1
            (mem_filter.mp hAm).1 (mem_filter.mp hA).2.2
    _ = 3 * ctx.a c := by rw [sum_const, smul_eq_mul, mul_comm, ← ctx.ha_def c]

private lemma S_inter_W0_le (ctx : Ctx) (c : Fin 6) :
    ((ctx.P.filter fun v => ctx.d4 v = 0) ∩ ctx.S c).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
  card_le_card fun _v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2⟩

private lemma S_inter_P_le_of_w3 (ctx : Ctx) (c : Fin 6) (hw3 : ctx.w c = 3) :
    (ctx.P ∩ ctx.S c).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card := by
  dsimp only [w] at hw3
  have ha0 : ctx.a c = 0 := by have := ctx.hw_eq c; omega
  refine card_le_card fun v hv => ?_
  obtain ⟨hvP, hvSc⟩ := mem_inter.mp hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases ctx.htypes v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, _, _⟩
  · exact h4
  · exact h4
  · exfalso
    have h0 := ctx.S_inter_P10_le c
    rw [ha0] at h0
    have hpos : 1 ≤ ((ctx.P.filter fun u => ctx.d4 u = 1) ∩ ctx.S c).card :=
      card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hvP, h4⟩, hvSc⟩⟩
    omega
  · exact h4

private lemma S_inter_P_le_of_w4 (ctx : Ctx) (c : Fin 6) (hw4 : ctx.w c = 4) :
    (ctx.P ∩ ctx.S c).card ≤ 3 := by
  dsimp only [w] at hw4
  have ha1 : ctx.a c = 1 := by have := ctx.hw_eq c; omega
  have hb0 : ctx.b c = 0 := by have := ctx.hw_eq c; omega
  have hsub : ctx.P ∩ ctx.S c ⊆ (ctx.P.filter fun v => ctx.d4 v = 1) ∩ ctx.S c := fun v hv => by
    obtain ⟨hvP, hvSc⟩ := mem_inter.mp hv
    rw [ctx.hS_def c] at hvSc
    obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp hvSc
    have hAm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
    have hAL : A.1 ∈ ctx.L ∧ 3 ≤ A.1.card := mem_filter.mp hAm
    have hA4 : A.1.card = 4 := by
      have hle4 := ctx.hb4 A.1 hAL.1
      by_contra hne
      have hpos : 1 ≤ ctx.b c := by
        rw [ctx.hb_def c]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, by omega⟩⟩
      omega
    have hd4pos : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL.1, hA4, hvA⟩⟩
    have hd4eq1 : ctx.d4 v = 1 := by
      have ht := ctx.htypes v hvP; dsimp only [d4] at hd4pos ⊢
      rcases ht with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ <;> omega
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hvP, hd4eq1⟩, (ctx.hS_def c).symm ▸ mem_biUnion.mpr ⟨A, hAf, hvA⟩⟩
  have h1 := (card_le_card hsub).trans (ctx.S_inter_P10_le c)
  omega

private lemma W_ge6_of_L5 (ctx : Ctx) {c₁ c₂ : Fin 6}
    (hL1 : 5 ≤ (ctx.A c₁).card) (hW1 : 9 ≤ ctx.W c₁) : 6 ≤ ctx.W c₂ := by
  by_contra hlt
  dsimp only [W, w] at hW1 hlt ⊢
  have hw2_le4 : ctx.w c₂ ≤ 4 := by
    have := ctx.w_dichotomy c₂; dsimp only [w] at this ⊢; omega
  have hPge5 : 5 ≤ ctx.P.card := hL1.trans (card_le_card (ctx.hAsub c₁))
  have hw0_le2 : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 2 := by
    have hPsub : ctx.P ⊆ (univ.filter fun v : Fin 13 => ctx.d4 v = 0) ∪ (univ.filter fun v : Fin 13 => ctx.d4 v = 1) := by
      intro v hv
      rcases ctx.htypes v hv with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
    have hle := (card_le_card hPsub).trans (card_union_le _ _)
    have h39 : 3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
        (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 := ctx.h3w0_w1
    omega
  have hsub : ctx.A c₁ \ ctx.A c₂ ⊆ ctx.P ∩ ctx.S c₂ := fun v hv => by
    obtain ⟨hv1, hvn2⟩ := mem_sdiff.mp hv
    refine mem_inter.mpr ⟨ctx.hAsub c₁ hv1, ?_⟩
    by_contra hvS2
    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.hAsub c₁ hv1)).2
    have hav : ctx.d2 v - (ctx.S c₂).card ≤ ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c₂)).card :=
      avail_L2_ge_sub_card ctx.L ctx.hlin v (ctx.S c₂) hvS2
    dsimp only [w] at hw2_le4
    have hav1 : 1 ≤ ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (ctx.S c₂)).card := by omega
    have hsw := (ctx.hswap c₁ c₂ v hv1 hvn2 hvS2 hav1).1
    omega
  have hc := card_le_card hsub
  have hsdiff := le_card_sdiff (ctx.A c₂) (ctx.A c₁)
  have hw3 := ctx.hw_ge3 c₂
  dsimp only [w] at hw2_le4
  by_cases h3 : (ctx.S c₂).card = 3
  · have hle := ctx.S_inter_P_le_of_w3 c₂ h3; omega
  · have h4 : (ctx.S c₂).card = 4 := by omega
    have hle := ctx.S_inter_P_le_of_w4 c₂ h4; omega

private lemma S_inter_P_le_of_w6 (ctx : Ctx) (c : Fin 6) (hw6 : ctx.w c = 6) :
    (ctx.P ∩ ctx.S c).card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card := by
  dsimp only [w] at hw6
  have ha0 : ctx.a c = 0 := by have := ctx.hw_eq c; omega
  refine card_le_card fun v hv => ?_
  obtain ⟨hvP, hvSc⟩ := mem_inter.mp hv
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases ctx.htypes v hvP with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩
  · exact h4
  · exact h4
  · exfalso
    have h0 := ctx.S_inter_P10_le c; rw [ha0] at h0
    have hpos : 1 ≤ ((ctx.P.filter fun u => ctx.d4 u = 1) ∩ ctx.S c).card :=
      card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hvP, h4⟩, hvSc⟩⟩
    omega
  · exact h4

private lemma sum_w_eq (ctx : Ctx) : ∑ c : Fin 6, ctx.w c = 20 + 3 * ctx.n3 := by
  calc ∑ c : Fin 6, ctx.w c = ∑ c : Fin 6, (4 * ctx.a c + 3 * ctx.b c) := sum_congr rfl fun c _ => ctx.hw_eq c
    _ = 4 * (∑ c : Fin 6, ctx.a c) + 3 * (∑ c : Fin 6, ctx.b c) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 20 + 3 * ctx.n3 := by rw [ctx.hsum_a, ctx.hsum_b]

private lemma sum_inS_eq (ctx : Ctx) :
    ∑ c : Fin 6, (ctx.P ∩ ctx.S c).card = ∑ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v) := by
  calc ∑ c : Fin 6, (ctx.P ∩ ctx.S c).card
      = ∑ c : Fin 6, ∑ v ∈ ctx.P, if v ∈ ctx.S c then 1 else 0 := sum_congr rfl fun c _ => by
          rw [sum_boole, Nat.cast_id, filter_mem_eq_inter]
    _ = ∑ v ∈ ctx.P, ∑ c : Fin 6, if v ∈ ctx.S c then 1 else 0 := sum_comm
    _ = ∑ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v) := sum_congr rfl fun v _ => by
          rw [sum_boole, Nat.cast_id, ctx.inS_card v]

private lemma types (ctx : Ctx) (v : Fin 13) (hv : v ∈ ctx.P) :
    (ctx.d4 v = 0 ∧ ctx.d3 v = 0 ∧ ctx.d2 v = 12) ∨
    (ctx.d4 v = 0 ∧ ctx.d3 v = 1 ∧ ctx.d2 v = 10) ∨
    (ctx.d4 v = 1 ∧ ctx.d3 v = 0 ∧ ctx.d2 v = 9) ∨
    (ctx.d4 v = 0 ∧ ctx.d3 v = 2 ∧ ctx.d2 v = 8) := ctx.htypes v hv
private lemma Asub (ctx : Ctx) (c : Fin 6) : ctx.A c ⊆ ctx.P := ctx.hAsub c
private lemma Aval (ctx : Ctx) (c : Fin 6) (v : Fin 13) (hv : v ∈ ctx.A c) :
    v ∉ ctx.S c ∧ 1 ≤ ctx.avail v c := ctx.hAval c v hv
private lemma w_ge3 (ctx : Ctx) (c : Fin 6) : 3 ≤ ctx.w c := ctx.hw_ge3 c
private lemma w_eq (ctx : Ctx) (c : Fin 6) : ctx.w c = 4 * ctx.a c + 3 * ctx.b c := ctx.hw_eq c
private lemma W_light_le9 (ctx : Ctx) (c : Fin 6) (h : ctx.w c ≤ 4) : ctx.W c ≤ 9 := ctx.hW_light_le9 c h
private lemma cnt8 (ctx : Ctx) : (univ.filter fun c : Fin 6 => 8 ≤ ctx.w c).card ≤ 2 := ctx.hcnt8
private lemma cnt9 (ctx : Ctx) : (univ.filter fun c : Fin 6 => 9 ≤ ctx.w c).card ≤ 1 := ctx.hcnt9
private lemma cnt_heavy (ctx : Ctx) : ctx.Heavy.card ≤ ctx.n3 - 1 := ctx.hcnt_heavy
private lemma Pcard_le (ctx : Ctx) : ctx.P.card ≤ 9 - ctx.n3 := ctx.hPcard
private lemma sumW_le47 (ctx : Ctx) : ∑ c : Fin 6, ctx.W c ≤ 47 := ctx.hsumW_47
private lemma sumW_le46 (ctx : Ctx) (h : ctx.n3 = 2) : ∑ c : Fin 6, ctx.W c ≤ 46 := ctx.hsumW_46 h
private lemma n3_rng (ctx : Ctx) : 2 ≤ ctx.n3 ∧ ctx.n3 ≤ 4 := ctx.hn3_rng
private lemma sum_b_eq (ctx : Ctx) : ∑ c : Fin 6, ctx.b c = ctx.n3 := ctx.hsum_b
private lemma ge9_L_le1 (ctx : Ctx) (c : Fin 6) (h : 9 ≤ ctx.w c) : (ctx.A c).card ≤ 1 := ctx.hge9_L_le1 c h
private lemma smax (ctx : Ctx) (v : Fin 13) (hv : v ∈ ctx.P) : ctx.d2 v ≤ ctx.d2 ctx.s := ctx.hsmax v hv
private lemma Adeg (ctx : Ctx) (v : Fin 13) (hv : v ∈ ctx.P) :
    (univ.filter fun c : Fin 6 => v ∈ ctx.A c).card = if v = ctx.s then ctx.d2 v - 7 else ctx.d2 v - 6 := ctx.hAdeg v hv
private lemma c00_le1 (ctx : Ctx) : (univ.filter fun v : Fin 13 => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card ≤ 1 := ctx.hc00_le1
private lemma sumW_eq (ctx : Ctx) :
    ∑ c : Fin 6, ctx.W c = 20 + 3 * ctx.n3 + (∑ v ∈ ctx.P, ctx.d2 v) - 6 * ctx.P.card - 1 := ctx.hsum_W
private lemma sumW_d34_le53 (ctx : Ctx) :
    (∑ c : Fin 6, ctx.W c) + ∑ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v) ≤ 53 := ctx.hsumW_d34_53
private lemma n3_3_P6 (ctx : Ctx) (h1 : ctx.n3 = 3) (h2 : ctx.P.card = 6) : ∑ c : Fin 6, ctx.W c ≤ 46 := ctx.h_n3_3_P6 h1 h2
private lemma n3_4_ge10 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : 2 ≤ (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card) :
    ctx.P.card ≤ 4 := ctx.h_n3_4_ge10 h1 h2
private lemma n3_4_no10 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0) :
    (∑ c : Fin 6, ctx.W c) + ∑ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v) ≤ 51 := ctx.h_n3_4_no10 h1 h2
private lemma n3_4_P5_47 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : ctx.P.card = 5) (h3 : ∑ c : Fin 6, ctx.W c = 47) :
    (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 1).card = 1 ∧
    (ctx.P.filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0).card = 4 := ctx.h_n3_4_P5_47 h1 h2 h3
private lemma n3_3_P5_47 (ctx : Ctx) (h1 : ctx.n3 = 3) (h2 : ctx.P.card = 5) (h3 : ∑ c : Fin 6, ctx.W c = 47) :
    (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card = 1 := ctx.h_n3_3_P5_47 h1 h2 h3
private lemma n3_2_P7_46 (ctx : Ctx) (h1 : ctx.n3 = 2) (h2 : ctx.P.card = 7) (h3 : ∑ c : Fin 6, ctx.W c = 46) :
    (ctx.P.filter fun v => ctx.d4 v = 1 ∧ ctx.d3 v = 0).card = 7 := ctx.h_n3_2_P7_46 h1 h2 h3
private lemma n3_3_P5_no10 (ctx : Ctx) (h1 : ctx.n3 = 3) (h2 : ctx.P.card = 5) (h3 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0) :
    ∑ c : Fin 6, ctx.W c ≤ 43 := ctx.h_n3_3_P5_no10 h1 h2 h3
private lemma n3_4_P5_no10_02 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : ctx.P.card = 5)
    (h3 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0)
    (h4 : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card) :
    ∑ c : Fin 6, ctx.W c ≤ 45 := ctx.h_n3_4_P5_no10_02 h1 h2 h3 h4
private lemma n3_4_P5_52 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : ctx.P.card = 5) :
    (∑ c : Fin 6, ctx.W c) + ∑ v ∈ ctx.P, (ctx.d4 v + ctx.d3 v) ≤ 52 := ctx.h_n3_4_P5_52 h1 h2
private lemma n3_4_P5_02_46 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : ctx.P.card = 5)
    (h3 : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card) :
    ∑ c : Fin 6, ctx.W c ≤ 46 := ctx.h_n3_4_P5_02_46 h1 h2 h3
private lemma n3_2_P7_no10 (ctx : Ctx) (h1 : ctx.n3 = 2) (h2 : ctx.P.card = 7) :
    (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0 := ctx.h_n3_2_P7_no10 h1 h2
private lemma n3_4_P5_no00 (ctx : Ctx) (h1 : ctx.n3 = 4) (h2 : ctx.P.card = 5) :
    (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card = 0 := ctx.h_n3_4_P5_no00 h1 h2

private lemma w0_le_three (ctx : Ctx) : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 3 := by
  have h := ctx.h3w0_w1
  change 3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
    (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 at h
  omega

private lemma P_le_w0_add_w1 (ctx : Ctx) :
    ctx.P.card ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
      (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card := by
  have hsub : ctx.P ⊆ (univ.filter fun v : Fin 13 => ctx.d4 v = 0) ∪ (univ.filter fun v : Fin 13 => ctx.d4 v = 1) := by
    intro v hv
    rcases ctx.htypes v hv with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h4⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma w0_le2_of_Pge5 (ctx : Ctx) (h5 : 5 ≤ ctx.P.card) :
    (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 2 := by
  have h1 := ctx.P_le_w0_add_w1; have h2 := ctx.h3w0_w1
  change 3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
    (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 at h2; omega

private lemma P_le5_of_w0_ge2 (ctx : Ctx) (h2 : 2 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card) :
    ctx.P.card ≤ 5 := by
  have h1 := ctx.P_le_w0_add_w1; have h3 := ctx.h3w0_w1
  change 3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
    (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 at h3; omega

private lemma P_le3_of_w0_ge3 (ctx : Ctx) (h3 : 3 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card) :
    ctx.P.card ≤ 3 := by
  have h1 := ctx.P_le_w0_add_w1; have h2 := ctx.h3w0_w1
  change 3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card +
    (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 at h2; omega

private lemma swap_of_not_mem (ctx : Ctx) {c₁ c₂ : Fin 6} {v : Fin 13}
    (hv1 : v ∈ ctx.A c₁) (hvn2 : v ∉ ctx.A c₂) (hvS2 : v ∉ ctx.S c₂)
    (hgap : ctx.w c₂ + 1 ≤ ctx.d2 v) :
    ctx.W c₁ ≤ ctx.W c₂ + 1 ∧ (ctx.w c₂ < ctx.w c₁ → ctx.W c₁ ≤ ctx.W c₂) := by
  have hav : ctx.d2 v - ctx.w c₂ ≤ ctx.avail v c₂ := avail_L2_ge_sub_card ctx.L ctx.hlin v (ctx.S c₂) hvS2
  have hav1 : 1 ≤ ctx.avail v c₂ := by omega
  exact ctx.hswap c₁ c₂ v hv1 hvn2 hvS2 hav1

private lemma avail_ge1_of_bonus (ctx : Ctx) {c : Fin 6} {v : Fin 13}
    (hvS : v ∉ ctx.S c) (hle : ctx.w c ≤ ctx.d2 v) (hb : ctx.bonus v c = 1) :
    1 ≤ ctx.avail v c := by
  dsimp only [bonus] at hb
  split_ifs at hb with hex
  obtain ⟨bv, hbvL, hbv3, hvbv, hinter⟩ := hex
  have h1 := avail_L2_ge_sub_pred_of_inter ctx.L ctx.hlin v bv (ctx.S c) hbvL hbv3 hvbv hvS hinter
  have hpos : 1 ≤ ctx.w c := by have := ctx.w_ge3 c; omega
  change ctx.d2 v - (ctx.w c - 1) ≤ ctx.avail v c at h1
  omega

private lemma bonus_eq1_of_d4 (ctx : Ctx) {c : Fin 6} {v : Fin 13}
    (hd4 : 1 ≤ ctx.d4 v) (ha2 : 2 ≤ ctx.a c) : ctx.bonus v c = 1 := by
  dsimp only [bonus]
  rw [if_pos (bonus_of_a2 ctx.L ctx.L3 ctx.hL3_def ctx.hno3 ctx.c3 ctx.hc3 ctx.S ctx.hS_def hd4 (by rw [← ctx.ha_def c]; exact ha2))]

private lemma bonus_eq1_of_w2min (ctx : Ctx) (c₁ : Fin 6) {c₂ : Fin 6} {v : Fin 13}
    (hvS2 : v ∈ ctx.S c₂) (hw2 : ctx.w c₂ ≤ 4)
    (hgap : ctx.w c₂ + 5 ≤ ctx.w c₁ ∨ (ctx.w c₂ + 4 ≤ ctx.w c₁ ∧ 1 ≤ ctx.b c₁)) :
    ctx.bonus v c₁ = 1 := by
  dsimp only [bonus]
  rw [if_pos (bonus_of_w2min ctx.L ctx.L3 ctx.hL3_def ctx.hb4 ctx.c3 ctx.S ctx.hS_def ctx.b ctx.hb_def ctx.hw2_inter ctx.hlight_one hvS2 hw2 hgap)]

private lemma not_mem_S_of_d4_zero_w4 (ctx : Ctx) {c : Fin 6} {v : Fin 13}
    (hd4 : ctx.d4 v = 0) (hw4 : ctx.w c = 4) : v ∉ ctx.S c := by
  intro hvS
  dsimp only [w] at hw4
  have hb0 : ctx.b c = 0 := by have := ctx.hw_eq c; omega
  rw [ctx.hS_def c] at hvS
  obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp hvS
  have hAm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
  have hAL : A.1 ∈ ctx.L ∧ 3 ≤ A.1.card := mem_filter.mp hAm
  have hA4 : A.1.card = 4 := by
    have h4 := ctx.hb4 A.1 hAL.1
    by_contra hne
    have hpos : 1 ≤ ctx.b c := by
      rw [ctx.hb_def c]; exact card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hAf).2, by omega⟩⟩
    omega
  have hpos : 1 ≤ ctx.d4 v := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨hAL.1, hA4, hvA⟩⟩
  omega

private lemma heavy_W_ge_of_light_W9 (ctx : Ctx) {c₁ : Fin 6}
    (hw1 : ctx.w c₁ ≤ 4) (hW1 : 9 ≤ ctx.W c₁) (h : Fin 6) (hH : h ∈ ctx.Heavy) :
    7 ≤ ctx.W h ∧ (ctx.w h = 6 → 8 ≤ ctx.W h) := by
  have hwh : 6 ≤ ctx.w h := (mem_filter.mp hH).2
  have hL1 : 5 ≤ (ctx.A c₁).card := by dsimp only [W, w] at hW1 hw1; omega
  have hP5 : 5 ≤ ctx.P.card := hL1.trans (card_le_card (ctx.hAsub c₁))
  have hw0 : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 2 := ctx.w0_le2_of_Pge5 hP5
  have h6 : ctx.w h = 6 → 8 ≤ ctx.W h := fun hw6 => by
    by_contra hlt
    have hLh : (ctx.A h).card ≤ 1 := by dsimp only [W, w] at hlt hw6; omega
    have hSh : (ctx.P ∩ ctx.S h).card ≤ 2 := (ctx.S_inter_P_le_of_w6 h hw6).trans hw0
    have hsub : ctx.A c₁ \ (ctx.A h ∪ (ctx.P ∩ ctx.S h)) ⊆ ctx.A c₁ := sdiff_subset
    have hne : (ctx.A c₁ \ (ctx.A h ∪ (ctx.P ∩ ctx.S h))).Nonempty := by
      apply card_pos.mp
      have h1 := le_card_sdiff (ctx.A h ∪ (ctx.P ∩ ctx.S h)) (ctx.A c₁)
      have h2 := card_union_le (ctx.A h) (ctx.P ∩ ctx.S h)
      omega
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv1, hvnot⟩ := mem_sdiff.mp hv
    have hvnA : v ∉ ctx.A h := fun m => hvnot (mem_union_left _ m)
    have hvnS : v ∉ ctx.S h := fun m => hvnot (mem_union_right _ (mem_inter.mpr ⟨ctx.hAsub c₁ hv1, m⟩))
    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.hAsub c₁ hv1)).2
    have hsw := (ctx.swap_of_not_mem hv1 hvnA hvnS (by omega)).1
    omega
  refine ⟨?_, h6⟩
  by_cases hw6 : ctx.w h = 6
  · have := h6 hw6; omega
  · dsimp only [W]; omega

/-- Helper: in `Heavy` ordered by descending `w`, no color with `W c = 8` can fail `CanLast`. -/
private lemma heavy_W8_contra (ctx : Ctx) {U : Finset (Fin 6)} {c : Fin 6}
    (hUsub : U ⊆ ctx.Heavy) (hcU : c ∈ U)
    (hdesc : ∀ c' ∈ U.erase c, ctx.w c ≤ ctx.w c')
    (hfail : ¬ ctx.CanLast U c) (hW8 : ctx.W c = 8) : False := by
  have hwc6 : 6 ≤ ctx.w c := (mem_filter.mp (hUsub hcU)).2
  let gain := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
  have hst := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) gain
    (fun v hv => ctx.score_ge_gain hcU hv) hfail
  have hLpos : 1 ≤ (ctx.A c).card := hst.1
  have hgain0 : ∀ v ∈ ctx.A c, gain v = 0 := hst.2.2.1 hW8
  have hwc_le7 : ctx.w c ≤ 7 := by dsimp only [W] at hW8; omega
  have hf_le3 : ctx.Heavy.card ≤ 3 := by
    have := ctx.cnt_heavy; have := ctx.n3_rng
    change ctx.Heavy.card ≤ ctx.n3 - 1 at *; omega
  have ht_le : (U.erase c).card + 1 ≤ ctx.Heavy.card := by
    have h1 := card_le_card hUsub; rw [card_erase_of_mem hcU]; have := card_pos.mpr ⟨c, hcU⟩; omega
  obtain ⟨v, hvA⟩ := card_pos.mp hLpos
  have hgv0 : gain v = 0 := hgain0 v hvA
  have hbv0 : ctx.bonus v c = 0 := by dsimp only [gain] at hgv0; omega
  have hfv0 : ctx.futU U v = 0 := by dsimp only [gain] at hgv0; omega
  have hvs : v ≠ ctx.s := by dsimp only [gain] at hgv0; intro h; rw [if_pos h] at hgv0; omega
  have hpf := ctx.pastA_add_futU hcU hvA
  have hneed_v : ctx.need v = ctx.d2 v - 6 := by dsimp only [need]; rw [if_pos (ctx.Asub c hvA), if_neg hvs]
  have hpast_le : ctx.pastA U c v ≤ (U.erase c).card := card_le_card (filter_subset _ _)
  have hv_notA_light : ∀ cL ∈ ctx.Light, v ∉ ctx.A cL := fun cL hcL hvL => by
    have hcLnU : cL ∉ U := fun m => by
      have h1 := (mem_filter.mp hcL).2; have h2 := (mem_filter.mp (hUsub m)).2; omega
    have hpos : 1 ≤ ctx.futU U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, hvL⟩⟩
    omega
  rcases ctx.types v (ctx.Asub c hvA) with ⟨_, _, hd2⟩ | ⟨_, _, hd2⟩ | ⟨hd4, hd3, hd2⟩ | ⟨hd4, hd3, hd2⟩
  · omega
  · omega
  · -- (1,0): d2 = 9, need = 3 => t = 2, f = 3, d = 3, n3 = 4, |P| <= 5
    have hf3 : ctx.Heavy.card = 3 := by omega
    have hd3_light : ctx.Light.card = 3 := by have := ctx.light_add_heavy; omega
    have hn3_4 : ctx.n3 = 4 := by
      have := ctx.cnt_heavy; have := ctx.n3_rng
      change ctx.Heavy.card ≤ ctx.n3 - 1 at *; omega
    have hP5 : ctx.P.card ≤ 5 := by have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
    have hUeq : U = ctx.Heavy := eq_of_subset_of_card_le hUsub (by rw [card_erase_of_mem hcU] at ht_le hpast_le; omega)
    -- Every cL ∈ Light with v ∉ S cL has W cL >= 8, hence w cL = 4, L cL = 4, |P| = 5, A cL = P \ {v}!
    have hlight_char : ∀ cL ∈ ctx.Light, v ∉ ctx.S cL → ctx.w cL = 4 ∧ (ctx.A cL).card = 4 ∧ ctx.P.card = 5 := by
      intro cL hcL hvSL
      have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
      have hsw := (ctx.swap_of_not_mem hvA (hv_notA_light cL hcL) hvSL (by omega)).2 (by omega)
      have hsub : ctx.A cL ⊆ ctx.P.erase v := fun u hu =>
        mem_erase.mpr ⟨fun huv => hv_notA_light cL hcL (huv ▸ hu), ctx.Asub cL hu⟩
      have hLle : (ctx.A cL).card ≤ ctx.P.card - 1 := by
        have := card_le_card hsub; rw [card_erase_of_mem (ctx.Asub c hvA)] at this; exact this
      dsimp only [W] at hsw hW8; omega
    -- At most 1 light color contains v in S cL (since d4 + d3 = 1)
    have hnotS_ge2 : 2 ≤ (ctx.Light.filter fun cL => v ∉ ctx.S cL).card := by
      have hsp := card_filter_add_card_filter_not (s := ctx.Light) (fun cL => v ∈ ctx.S cL)
      have hle1 : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ 1 := by
        have := card_le_card (show ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c'
          from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        rw [ctx.inS_card v] at this; omega
      omega
    by_cases hw7 : ctx.w c = 7
    · -- All 3 light colors have w = 4 (two via hlight_char, and the third has v ∈ S cL if any, so w = 4 since d3 = 0)
      have hall_L4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
        by_cases hvSL : v ∈ ctx.S cL
        · have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
          have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
          by_contra hne
          have h3 : ctx.w cL = 3 := by omega
          have ha0 : ctx.a cL = 0 := by have := ctx.w_eq cL; omega
          have h0 := ctx.S_inter_P10_le cL; rw [ha0] at h0
          have hpos : 1 ≤ ((ctx.P.filter fun u => ctx.d4 u = 1) ∩ ctx.S cL).card :=
            card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨ctx.Asub c hvA, hd4⟩, hvSL⟩⟩
          omega
        · exact (hlight_char cL hcL hvSL).1
      have hsumL : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
        calc ∑ cL ∈ ctx.Light, ctx.w cL = ∑ _cL ∈ ctx.Light, 4 := sum_congr rfl hall_L4
          _ = 12 := by rw [sum_const, hd3_light]; rfl
      have hall_H7 : ∀ h ∈ ctx.Heavy, 7 ≤ ctx.w h := fun h hh => by
        by_cases hhc : h = c
        · subst hhc; omega
        · have := hdesc h (mem_erase.mpr ⟨hhc, hUeq.symm ▸ hh⟩); omega
      have hsumH : 21 ≤ ∑ h ∈ ctx.Heavy, ctx.w h := by
        calc 21 = ∑ _h ∈ ctx.Heavy, 7 := by rw [sum_const, hf3]; rfl
          _ ≤ ∑ h ∈ ctx.Heavy, ctx.w h := sum_le_sum hall_H7
      have hdisj : Disjoint ctx.Light ctx.Heavy := disjoint_left.mpr fun x h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hu : ctx.Light ∪ ctx.Heavy = univ := by
        ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ctx.w_dichotomy x
      have htot := ctx.sum_w_eq
      rw [← hu, sum_union hdisj] at htot; omega
    · -- w c = 6, L c = 2: second vertex u ∈ A c \ {v} also misses A cL, contradicting A cL = P \ {v}
      have hLc2 : (ctx.A c).card = 2 := by dsimp only [W] at hW8; omega
      obtain ⟨cL, hcLf⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v ∉ ctx.S cL).card)
      obtain ⟨hcL, hvSL⟩ := mem_filter.mp hcLf
      obtain ⟨_, hAL4, hPeq5⟩ := hlight_char cL hcL hvSL
      have hexu : ∃ u ∈ ctx.A c, u ≠ v := by
        obtain ⟨u, hu⟩ := card_pos.mp (show 0 < ((ctx.A c).erase v).card by rw [card_erase_of_mem hvA]; omega)
        exact ⟨u, (mem_erase.mp hu).2, (mem_erase.mp hu).1⟩
      obtain ⟨u, huA, huv⟩ := hexu
      have hgu0 : gain u = 0 := hgain0 u huA
      have hfu0 : ctx.futU U u = 0 := by dsimp only [gain] at hgu0; omega
      have hu_notAL : u ∉ ctx.A cL := fun m => by
        have hcLnU : cL ∉ U := fun hm => by
          have h1 := (mem_filter.mp hcL).2; have h2 := (mem_filter.mp (hUsub hm)).2; omega
        have hpos : 1 ≤ ctx.futU U u := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, m⟩⟩
        omega
      have hsub : ctx.A cL ⊆ (ctx.P.erase v).erase u := fun x hx =>
        mem_erase.mpr ⟨fun hxu => hu_notAL (hxu ▸ hx), mem_erase.mpr ⟨fun hxv => hv_notA_light cL hcL (hxv ▸ hx), ctx.Asub cL hx⟩⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨huv, ctx.Asub c huA⟩), card_erase_of_mem (ctx.Asub c hvA)] at hle
      omega
  · -- (0,2): d4 = 0, d3 = 2, d2 = 8, need = 2
    by_cases hw7 : ctx.w c = 7
    · -- w c = 7 => b c = 1; bonus = 0 => v ∉ S cL for all light cL; pastA = 1 => ∃ h0 ∈ U.erase c, v ∈ A h0 (so v ∉ S h0)
      have hb1 : 1 ≤ ctx.b c := by have := ctx.w_eq c; have := ctx.ha_le2 c; omega
      have hv_notS_light : ∀ cL ∈ ctx.Light, v ∉ ctx.S cL := fun cL hcL hvSL => by
        have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
        have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
        by_cases h4 : ctx.w cL = 4
        · exact ctx.not_mem_S_of_d4_zero_w4 hd4 h4 hvSL
        · have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inr ⟨by omega, hb1⟩); omega
      obtain ⟨h0, hh0f⟩ := card_pos.mp (show 0 < ((U.erase c).filter fun c' => v ∈ ctx.A c').card by change 0 < ctx.pastA U c v; omega)
      obtain ⟨hh0er, hvh0⟩ := mem_filter.mp hh0f
      have hh0H : h0 ∈ ctx.Heavy := hUsub (mem_of_mem_erase hh0er)
      have hne_h0c : h0 ≠ c := (mem_erase.mp hh0er).1
      have hsub : (univ.filter fun c' : Fin 6 => v ∈ ctx.S c') ⊆ (ctx.Heavy.erase c).erase h0 := fun c' hc' => by
        have hvSc' : v ∈ ctx.S c' := (mem_filter.mp hc').2
        have hc'H : c' ∈ ctx.Heavy := by
          rcases ctx.w_dichotomy c' with hL | hH
          · exact absurd hvSc' (hv_notS_light c' (mem_filter.mpr ⟨mem_univ _, hL⟩))
          · exact mem_filter.mpr ⟨mem_univ _, hH⟩
        refine mem_erase.mpr ⟨fun heq => (ctx.Aval h0 v hvh0).1 (heq ▸ hvSc'),
          mem_erase.mpr ⟨fun heq => (ctx.Aval c v hvA).1 (heq ▸ hvSc'), hc'H⟩⟩
      have hle := card_le_card hsub
      rw [ctx.inS_card v, card_erase_of_mem (mem_erase.mpr ⟨hne_h0c, hh0H⟩), card_erase_of_mem (hUsub hcU)] at hle
      omega
    · -- w c = 6, L c = 2: every u ∈ A c is (0,2), else if u is (1,0) handled, wait: check u ∈ A c \ {v}
      have hwc6_eq : ctx.w c = 6 := by omega
      have hLc2 : (ctx.A c).card = 2 := by dsimp only [W] at hW8; omega
      obtain ⟨u, hu⟩ := card_pos.mp (show 0 < ((ctx.A c).erase v).card by rw [card_erase_of_mem hvA]; omega)
      obtain ⟨huv, huA⟩ := mem_erase.mp hu
      have hgu0 : gain u = 0 := hgain0 u huA
      have hfu0 : ctx.futU U u = 0 := by dsimp only [gain] at hgu0; omega
      have hus : u ≠ ctx.s := by dsimp only [gain] at hgu0; intro h; rw [if_pos h] at hgu0; omega
      have hu_notA_light : ∀ cL ∈ ctx.Light, u ∉ ctx.A cL := fun cL hcL huL => by
        have hcLnU : cL ∉ U := fun m => by
          have h1 := (mem_filter.mp hcL).2; have h2 := (mem_filter.mp (hUsub m)).2; omega
        have hpos : 1 ≤ ctx.futU U u := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, huL⟩⟩
        omega
      -- Either u is (1,0) (then |P| <= 5 and A cL ⊆ P \ {v, u} gives <= 3 -> W cL <= 7), or u is (0,2) (w0 >= 2 -> |P| <= 5!)
      have hP5 : ctx.P.card ≤ 5 := by
        have hpfu := ctx.pastA_add_futU hcU huA
        have hneedu : ctx.need u = ctx.d2 u - 6 := by dsimp only [need]; rw [if_pos (ctx.Asub c huA), if_neg hus]
        have hpastu : ctx.pastA U c u ≤ (U.erase c).card := card_le_card (filter_subset _ _)
        rcases ctx.types u (ctx.Asub c huA) with ⟨_, _, hu2⟩ | ⟨_, _, hu2⟩ | ⟨_, _, hu2⟩ | ⟨hu4, _, _⟩
        · omega
        · omega
        · have hn3_4 : ctx.n3 = 4 := by
            have := ctx.cnt_heavy; have := ctx.n3_rng
            change ctx.Heavy.card ≤ ctx.n3 - 1 at *; omega
          have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
        · have hw0_2 : 2 ≤ (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card := by
            have hsub : ({v, u} : Block13) ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hd4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hu4⟩))
            have := card_le_card hsub; rw [card_pair huv.symm] at this; exact this
          exact ctx.P_le5_of_w0_ge2 hw0_2
      -- Now for every cL ∈ Light, v ∈ S cL (else W cL >= 8 vs L cL <= |P| - 2 <= 3 -> W cL <= 7)!
      have hv_inS_all : ∀ cL ∈ ctx.Light, v ∈ ctx.S cL := fun cL hcL => by
        by_contra hvSL
        have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
        have hsw := (ctx.swap_of_not_mem hvA (hv_notA_light cL hcL) hvSL (by omega)).2 (by omega)
        have hsub : ctx.A cL ⊆ (ctx.P.erase v).erase u := fun x hx =>
          mem_erase.mpr ⟨fun hxu => hu_notA_light cL hcL (hxu ▸ hx), mem_erase.mpr ⟨fun hxv => hv_notA_light cL hcL (hxv ▸ hx), ctx.Asub cL hx⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.mpr ⟨huv, ctx.Asub c huA⟩), card_erase_of_mem (ctx.Asub c hvA)] at hle
        dsimp only [W] at hsw hW8; omega
      have hle2 : ctx.Light.card ≤ 2 := by
        have := card_le_card (show ctx.Light ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c'
          from fun cL hcL => mem_filter.mpr ⟨mem_univ _, hv_inS_all cL hcL⟩)
        rw [ctx.inS_card v] at this; omega
      have := ctx.light_ge3; omega

/-- Helper: in `Heavy` ordered by descending `w`, no color with `W c = 9` can fail `CanLast`. -/
private lemma heavy_W9_contra (ctx : Ctx) {U : Finset (Fin 6)} {c : Fin 6}
    (hUsub : U ⊆ ctx.Heavy) (hcU : c ∈ U)
    (hdesc : ∀ c' ∈ U.erase c, ctx.w c ≤ ctx.w c')
    (hfail : ¬ ctx.CanLast U c) (hW9 : ctx.W c = 9) (hwc8 : ctx.w c ≤ 8) : False := by
  have hwc6 : 6 ≤ ctx.w c := (mem_filter.mp (hUsub hcU)).2
  let gain := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
  have hst := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) gain
    (fun v hv => ctx.score_ge_gain hcU hv) hfail
  have hLpos : 1 ≤ (ctx.A c).card := hst.1
  have hst9 := hst.2.2.2 hW9
  -- Helper: when W c = 9, for any v ∈ A c and cL ∈ Light, v ∉ A cL ∧ v ∉ S cL => W cL = 9 ∧ L cL >= 5 ∧ |P| >= 6
  have hmiss_L9 : ∀ v ∈ ctx.A c, ∀ cL ∈ ctx.Light, v ∉ ctx.A cL → v ∉ ctx.S cL →
      ctx.W cL = 9 ∧ 5 ≤ (ctx.A cL).card ∧ 6 ≤ ctx.P.card := fun v hvA cL hcL hvnA hvnS => by
    have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub c hvA)).2
    have hsw := (ctx.swap_of_not_mem hvA hvnA hvnS (by omega)).2 (by omega)
    have hle9 : ctx.W cL ≤ 9 := ctx.W_light_le9 cL hwL4
    have hW9L : ctx.W cL = 9 := by omega
    have hL5 : 5 ≤ (ctx.A cL).card := by dsimp only [W] at hW9L; omega
    have hsub : insert v (ctx.A cL) ⊆ ctx.P := insert_subset (ctx.Asub c hvA) (ctx.Asub cL)
    have hP6 : 6 ≤ ctx.P.card := by have := card_le_card hsub; rw [card_insert_of_notMem hvnA] at this; omega
    exact ⟨hW9L, hL5, hP6⟩
  -- Helper: if 3 light colors miss v (so 3 light colors have W = 9), sum W >= 48 > 47!
  have h3miss_contra : ∀ v ∈ ctx.A c, (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card ≤ 2 := by
    intro v hvA
    by_contra hge3
    let Mv := ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL
    have hMv3 : 3 ≤ Mv.card := by dsimp only [Mv]; omega
    obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < Mv.card)
    have ⟨hW1, hL1, _⟩ := hmiss_L9 v hvA c1 (mem_filter.mp hc1).1 (mem_filter.mp hc1).2.1 (mem_filter.mp hc1).2.2
    have hall6 : ∀ c' : Fin 6, 6 ≤ ctx.W c' := fun c' => ctx.W_ge6_of_L5 hL1 (by omega)
    have hcnMv : c ∉ Mv := fun hm => by
      have := (mem_filter.mp (mem_filter.mp hm).1).2; omega
    let Top := insert c Mv
    have hTop_card : 4 ≤ Top.card := by rw [card_insert_of_notMem hcnMv]; omega
    have hTop_W : ∀ x ∈ Top, 9 ≤ ctx.W x := fun x hx => by
      rcases mem_insert.mp hx with rfl | hxM
      · omega
      · exact (hmiss_L9 v hvA x (mem_filter.mp hxM).1 (mem_filter.mp hxM).2.1 (mem_filter.mp hxM).2.2).1.ge
    have hsp := sum_add_sum_compl Top (fun x : Fin 6 => ctx.W x)
    have h1 : 9 * Top.card ≤ ∑ x ∈ Top, ctx.W x := by
      calc 9 * Top.card = ∑ _x ∈ Top, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Top, ctx.W x := sum_le_sum hTop_W
    have h2 : 6 * Topᶜ.card ≤ ∑ x ∈ Topᶜ, ctx.W x := by
      calc 6 * Topᶜ.card = ∑ _x ∈ Topᶜ, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Topᶜ, ctx.W x := sum_le_sum fun x _ => hall6 x
    have hcomp : Top.card + Topᶜ.card = 6 := by
      rw [card_compl, Fintype.card_fin]; have := card_le_univ Top; rw [Fintype.card_fin] at this; omega
    have h47 := ctx.sumW_le47
    change ∑ x : Fin 6, ctx.W x ≤ 47 at h47
    omega
  -- Split on w c ∈ {8, 7, 6}
  by_cases hw8 : ctx.w c = 8
  · -- w c = 8, L c = 1
    have hLc1 : (ctx.A c).card = 1 := by dsimp only [W] at hW9; omega
    obtain ⟨v, hAc_eq⟩ := card_eq_one.mp hLc1
    have hvA : v ∈ ctx.A c := hAc_eq ▸ mem_singleton_self v
    -- Since CanLast fails on a singleton {v}, score v = 0!
    have hsc0 : ctx.avail v c - ctx.pastA U c v = 0 := by
      by_contra hpos
      apply hfail; intro k
      by_cases hk0 : k = 0
      · subst hk0
        have : ((ctx.A c).filter fun u => ctx.avail u c - ctx.pastA U c u ≤ 0) = ∅ := by
          rw [hAc_eq, eq_empty_iff_forall_notMem]; intro u hu
          have h1 := mem_singleton.mp (mem_filter.mp hu).1; subst h1
          have h2 := (mem_filter.mp hu).2; omega
        rw [this, card_empty]
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
    have hav_pos : 1 ≤ ctx.avail v c := (ctx.Aval c v hvA).2
    have hpast_pos : 1 ≤ ctx.pastA U c v := by omega
    -- U ⊆ {c' : 8 ≤ w c'} has card <= 2, so U.erase c = {h0} and pastA = 1, avail = 1!
    have hUsub8 : U ⊆ univ.filter fun c' : Fin 6 => 8 ≤ ctx.w c' := fun c' hc' => by
      by_cases hcc : c' = c
      · subst hcc; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      · exact mem_filter.mpr ⟨mem_univ _, by have := hdesc c' (mem_erase.mpr ⟨hcc, hc'⟩); omega⟩
    have hUle2 : U.card ≤ 2 := (card_le_card hUsub8).trans ctx.cnt8
    have ht1 : (U.erase c).card = 1 := by
      have hp1 : 1 ≤ (U.erase c).card := hpast_pos.trans (card_le_card (filter_subset _ _))
      rw [card_erase_of_mem hcU] at hp1 ⊢; omega
    obtain ⟨h0, hh0_eq⟩ := card_eq_one.mp ht1
    have hh0U : h0 ∈ U := mem_of_mem_erase (hh0_eq ▸ mem_singleton_self h0)
    have hne_h0c : h0 ≠ c := (mem_erase.mp (hh0_eq ▸ mem_singleton_self h0)).1
    have hwh0 : 8 ≤ ctx.w h0 := by have := hdesc h0 (hh0_eq ▸ mem_singleton_self h0); omega
    have hvh0 : v ∈ ctx.A h0 := by
      obtain ⟨x, hx⟩ := card_pos.mp hpast_pos
      have hx0 : x = h0 := mem_singleton.mp (hh0_eq ▸ (mem_filter.mp hx).1)
      exact hx0 ▸ (mem_filter.mp hx).2
    have hWh0 : 9 ≤ ctx.W h0 := by
      have : 1 ≤ (ctx.A h0).card := card_pos.mpr ⟨v, hvh0⟩
      dsimp only [W]; omega
    have hpast1 : ctx.pastA U c v = 1 := by
      have hle := card_le_card (filter_subset (fun c' => v ∈ ctx.A c') (U.erase c))
      change ctx.pastA U c v ≤ (U.erase c).card at hle; omega
    have hav1 : ctx.avail v c = 1 := by omega
    have hv_type : ctx.d4 v = 0 ∧ ctx.d3 v = 2 ∧ ctx.d2 v = 8 := by
      have hav_lb := avail_L2_ge_sub_card ctx.L ctx.hlin v (ctx.S c) (ctx.Aval c v hvA).1
      rcases ctx.types v (ctx.Asub c hvA) with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, _, h2⟩ | ⟨h4, h3, h2⟩
      · change ctx.d2 v - ctx.w c ≤ ctx.avail v c at hav_lb; omega
      · change ctx.d2 v - ctx.w c ≤ ctx.avail v c at hav_lb; omega
      · have ha2 : 2 ≤ ctx.a c := by have := ctx.w_eq c; have := ctx.ha_le2 c; omega
        have hb1 := ctx.bonus_eq1_of_d4 h4.ge ha2
        have hge := avail_ge_with_bonus ctx.L ctx.hlin v (ctx.S c) (ctx.Aval c v hvA).1 hav_pos
        change ctx.d2 v - ctx.w c + ctx.bonus v c ≤ ctx.avail v c at hge
        omega
      · exact ⟨h4, h3, h2⟩
    -- futU U v = 0 (since need v <= 2 and pastA = 1)
    have hpf := ctx.pastA_add_futU hcU hvA
    have hneed_le2 : ctx.need v ≤ 2 := by dsimp only [need]; rw [if_pos (ctx.Asub c hvA)]; split_ifs <;> omega
    have hfut0 : ctx.futU U v = 0 := by omega
    -- n3 >= 3 since f >= 2
    have hf2 : 2 ≤ ctx.Heavy.card := by
      have hsub : ({c, h0} : Finset (Fin 6)) ⊆ ctx.Heavy :=
        insert_subset (hUsub hcU) (singleton_subset_iff.mpr (hUsub hh0U))
      have := card_le_card hsub; rw [card_pair hne_h0c.symm] at this; exact this
    -- Light colors missing v in S: at least d - 2 >= 1, so |P| >= 6, hence n3 <= 3, so n3 = 3, f = 2, d = 4!
    have hMv_ge : ctx.Light.card - 2 ≤ (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card := by
      have hsp := card_filter_add_card_filter_not (s := ctx.Light) (fun cL => v ∈ ctx.S cL)
      have hle2 : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ 2 := by
        have := card_le_card (show ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c'
          from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        rw [ctx.inS_card v] at this; omega
      have heq : (ctx.Light.filter fun cL => v ∉ ctx.S cL) = ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL := by
        ext cL; simp only [mem_filter]
        refine ⟨fun ⟨hcL, hnS⟩ => ⟨hcL, fun hvAL => ?_, hnS⟩, fun ⟨hcL, _, hnS⟩ => ⟨hcL, hnS⟩⟩
        have hcLnU : cL ∉ U := fun hm => by
          have := hcL.2; have := (mem_filter.mp (hUsub hm)).2; omega
        have hpos : 1 ≤ ctx.futU U v := card_pos.mpr ⟨cL, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, hvAL⟩⟩
        omega
      rw [← heq]; omega
    have hd_ge3 := ctx.light_ge3
    obtain ⟨cL0, hcL0⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card)
    have ⟨_, hL5_0, hP6⟩ := hmiss_L9 v hvA cL0 (mem_filter.mp hcL0).1 (mem_filter.mp hcL0).2.1 (mem_filter.mp hcL0).2.2
    have hn3_3 : ctx.n3 = 3 := by
      have hP := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at hP
      have hch := ctx.cnt_heavy; change ctx.Heavy.card ≤ ctx.n3 - 1 at hch; omega
    have hf_eq2 : ctx.Heavy.card = 2 := by have := ctx.cnt_heavy; change ctx.Heavy.card ≤ ctx.n3 - 1 at this; omega
    have hd_eq4 : ctx.Light.card = 4 := by have := ctx.light_add_heavy; omega
    -- Now Top = {c, h0} ∪ Mv has card >= 4, all W >= 9, and the other 2 colors have W >= 6 => sum W >= 48 > 47!
    let Mv := ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL
    have hMv_ge2 : 2 ≤ Mv.card := by dsimp only [Mv]; omega
    have hdisj_H : Disjoint ({c, h0} : Finset (Fin 6)) Mv := disjoint_left.mpr fun x h1 h2 => by
      have hxL : ctx.w x ≤ 4 := (mem_filter.mp (mem_filter.mp h2).1).2
      rcases mem_insert.mp h1 with rfl | h1'
      · omega
      · rw [mem_singleton.mp h1'] at hxL; omega
    let Top := ({c, h0} : Finset (Fin 6)) ∪ Mv
    have hTop4 : 4 ≤ Top.card := by rw [card_union_of_disjoint hdisj_H, card_pair hne_h0c.symm]; omega
    have hall6 : ∀ c' : Fin 6, 6 ≤ ctx.W c' := fun c' => ctx.W_ge6_of_L5 hL5_0 (by
      have := (hmiss_L9 v hvA cL0 (mem_filter.mp hcL0).1 (mem_filter.mp hcL0).2.1 (mem_filter.mp hcL0).2.2).1; omega)
    have hTop9 : ∀ x ∈ Top, 9 ≤ ctx.W x := fun x hx => by
      rcases mem_union.mp hx with h1 | h2
      · rcases mem_insert.mp h1 with rfl | h1'
        · omega
        · rw [mem_singleton.mp h1']; exact hWh0
      · exact (hmiss_L9 v hvA x (mem_filter.mp h2).1 (mem_filter.mp h2).2.1 (mem_filter.mp h2).2.2).1.ge
    have hsp := sum_add_sum_compl Top (fun x : Fin 6 => ctx.W x)
    have h1 : 9 * Top.card ≤ ∑ x ∈ Top, ctx.W x := by
      calc 9 * Top.card = ∑ _x ∈ Top, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Top, ctx.W x := sum_le_sum hTop9
    have h2 : 6 * Topᶜ.card ≤ ∑ x ∈ Topᶜ, ctx.W x := by
      calc 6 * Topᶜ.card = ∑ _x ∈ Topᶜ, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Topᶜ, ctx.W x := sum_le_sum fun x _ => hall6 x
    have hcomp : Top.card + Topᶜ.card = 6 := by
      rw [card_compl, Fintype.card_fin]; have := card_le_univ Top; rw [Fintype.card_fin] at this; omega
    have h47 := ctx.sumW_le47; change ∑ x : Fin 6, ctx.W x ≤ 47 at h47; omega
  · -- w c ∈ {6, 7}: L c ∈ {2, 3}
    have hLge2 : 2 ≤ (ctx.A c).card := by dsimp only [W] at hW9; omega
    -- There exists v ∈ A c with gain v <= 1
    have hex_v1 : ∃ v ∈ ctx.A c, gain v ≤ 1 := by
      rcases hst9 with hle1 | hall1
      · have hgt : ((ctx.A c).filter fun v => 1 ≤ gain v).card < (ctx.A c).card := by omega
        obtain ⟨v, hvA, hvnot⟩ := exists_mem_notMem_of_card_lt_card hgt
        have : ¬ 1 ≤ gain v := fun h => hvnot (mem_filter.mpr ⟨hvA, h⟩)
        exact ⟨v, hvA, by omega⟩
      · obtain ⟨v, hvA⟩ := card_pos.mp hLpos
        exact ⟨v, hvA, hall1 v hvA⟩
    by_cases hw7 : ctx.w c = 7
    · -- w c = 7, L c = 2, b c = 1
      have hLc2 : (ctx.A c).card = 2 := by dsimp only [W] at hW9; omega
      have hb1 : 1 ≤ ctx.b c := by have := ctx.w_eq c; have := ctx.ha_le2 c; omega
      -- For any v ∈ A c: |M_v| + futU + |{cL ∈ Light : v ∈ S cL}| >= d
      have hmiss_lb : ∀ v ∈ ctx.A c,
          ctx.Light.card ≤ (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card +
            ctx.futU U v + (ctx.Light.filter fun cL => v ∈ ctx.S cL).card := fun v hvA => by
        have hsub : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL) ∪
            ((univ \ U).filter fun c' => v ∈ ctx.A c') ∪ (ctx.Light.filter fun cL => v ∈ ctx.S cL) := by
          intro cL hcL
          by_cases hS : v ∈ ctx.S cL
          · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hS⟩)
          · by_cases hA : v ∈ ctx.A cL
            · have hcLnU : cL ∉ U := fun hm => by
                have := (mem_filter.mp hcL).2; have := (mem_filter.mp (hUsub hm)).2; omega
              exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, hA⟩))
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hcL, hA, hS⟩))
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      -- For any v ∈ A c with gain v <= 1: |M_v| >= d - 2!
      have hmiss_ge_d2 : ∀ v ∈ ctx.A c, gain v ≤ 1 →
          ctx.Light.card - 2 ≤ (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card := fun v hvA hgv1 => by
        have hlb := hmiss_lb v hvA
        have hinS_le : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.d4 v + ctx.d3 v := by
          have := card_le_card (show ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c'
            from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          rw [ctx.inS_card v] at this; exact this
        rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩
        · dsimp only [gain] at hgv1; omega
        · dsimp only [gain] at hgv1; omega
        · dsimp only [gain] at hgv1; omega
        · by_cases hSL : (ctx.Light.filter fun cL => v ∈ ctx.S cL).Nonempty
          · obtain ⟨cL, hcLf⟩ := hSL
            obtain ⟨hcL, hvSL⟩ := mem_filter.mp hcLf
            have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
            have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
            have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hvSL
            have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inr ⟨by omega, hb1⟩)
            dsimp only [gain] at hgv1; omega
          · rw [not_nonempty_iff_eq_empty] at hSL
            rw [hSL, card_empty] at hlb
            dsimp only [gain] at hgv1; omega
      obtain ⟨v0, hv0A, hgv0⟩ := hex_v1
      have hMv0_ge : ctx.Light.card - 2 ≤ (ctx.Light.filter fun cL => v0 ∉ ctx.A cL ∧ v0 ∉ ctx.S cL).card :=
        hmiss_ge_d2 v0 hv0A hgv0
      have hd_ge3 := ctx.light_ge3
      obtain ⟨cL0, hcL0⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v0 ∉ ctx.A cL ∧ v0 ∉ ctx.S cL).card)
      have ⟨hW0, hL5_0, hP6⟩ := hmiss_L9 v0 hv0A cL0 (mem_filter.mp hcL0).1 (mem_filter.mp hcL0).2.1 (mem_filter.mp hcL0).2.2
      -- |P| >= 6 => n3 <= 3 => f <= 2 => d >= 4 => |Mv0| >= 2, and <= 2 by h3miss_contra => d = 4, f = 2, n3 = 3, |P| = 6!
      have hn3_le3 : ctx.n3 ≤ 3 := by have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
      have hf_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.cnt_heavy; change ctx.Heavy.card ≤ ctx.n3 - 1 at this; omega
      have hd_ge4 : 4 ≤ ctx.Light.card := by have := ctx.light_add_heavy; omega
      have hMv0_le2 := h3miss_contra v0 hv0A
      have hd_eq4 : ctx.Light.card = 4 := by omega
      have hf_eq2 : ctx.Heavy.card = 2 := by have := ctx.light_add_heavy; omega
      have hn3_eq3 : ctx.n3 = 3 := by have := ctx.cnt_heavy; change ctx.Heavy.card ≤ ctx.n3 - 1 at this; omega
      have hP_eq6 : ctx.P.card = 6 := by have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
      have hsum46 : ∑ x : Fin 6, ctx.W x ≤ 46 := ctx.n3_3_P6 hn3_eq3 hP_eq6
      -- Show pastA U c u = 0 for all u ∈ A c (since if h0 ∈ U.erase c then w h0 >= 7 and W h0 <= 7 => L h0 = 0!)
      have hpast0 : ∀ u ∈ ctx.A c, ctx.pastA U c u = 0 := fun u huA => by
        by_contra hpos
        obtain ⟨h0, hh0f⟩ := card_pos.mp (by dsimp only [pastA] at hpos; omega : 0 < ((U.erase c).filter fun c' => u ∈ ctx.A c').card)
        obtain ⟨hh0er, huh0⟩ := mem_filter.mp hh0f
        have hwh0 : 7 ≤ ctx.w h0 := by have := hdesc h0 hh0er; omega
        have hWh0 : 8 ≤ ctx.W h0 := by
          have : 1 ≤ (ctx.A h0).card := card_pos.mpr ⟨u, huh0⟩; dsimp only [W]; omega
        let Mv0 := ctx.Light.filter fun cL => v0 ∉ ctx.A cL ∧ v0 ∉ ctx.S cL
        have hall6 : ∀ x : Fin 6, 6 ≤ ctx.W x := fun x => ctx.W_ge6_of_L5 hL5_0 (by omega)
        have hcnMv : c ∉ Mv0 := fun hm => by have := (mem_filter.mp (mem_filter.mp hm).1).2; omega
        have hh0nMv : h0 ∉ Mv0 := fun hm => by have := (mem_filter.mp (mem_filter.mp hm).1).2; omega
        have hne_h0c : h0 ≠ c := (mem_erase.mp hh0er).1
        let Top := insert h0 (insert c Mv0)
        have hTop4 : 4 ≤ Top.card := by
          rw [card_insert_of_notMem (by simp [hne_h0c, hh0nMv]), card_insert_of_notMem hcnMv]; dsimp only [Mv0]; omega
        have hsp := sum_add_sum_compl Top (fun x : Fin 6 => ctx.W x)
        have h1 : 35 ≤ ∑ x ∈ Top, ctx.W x := by
          rw [sum_insert (by simp [hne_h0c, hh0nMv]), sum_insert hcnMv]
          have hMv_ge2 : 2 ≤ Mv0.card := by dsimp only [Mv0]; omega
          have hMv_sum : 9 * Mv0.card ≤ ∑ x ∈ Mv0, ctx.W x := by
            calc 9 * Mv0.card = ∑ _x ∈ Mv0, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ x ∈ Mv0, ctx.W x := sum_le_sum fun x hx =>
                (hmiss_L9 v0 hv0A x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).1.ge
          omega
        have h2 : 6 * Topᶜ.card ≤ ∑ x ∈ Topᶜ, ctx.W x := by
          calc 6 * Topᶜ.card = ∑ _x ∈ Topᶜ, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ x ∈ Topᶜ, ctx.W x := sum_le_sum fun x _ => hall6 x
        have hcomp : Top.card + Topᶜ.card = 6 := by
          rw [card_compl, Fintype.card_fin]; have := card_le_univ Top; rw [Fintype.card_fin] at this; omega
        have hTop_eq4 : Top.card = 4 := by
          rw [card_insert_of_notMem (by simp [hne_h0c, hh0nMv]), card_insert_of_notMem hcnMv]; dsimp only [Mv0]; omega
        omega
      -- Now every u ∈ A c has score u >= 2, proving CanLast U c!
      have hsc2 : ∀ u ∈ ctx.A c, 2 ≤ ctx.avail u c - ctx.pastA U c u := fun u huA => by
        rw [hpast0 u huA, Nat.sub_zero]
        have hav_ge := avail_ge_with_bonus ctx.L ctx.hlin u (ctx.S c) (ctx.Aval c u huA).1 (ctx.Aval c u huA).2
        change ctx.d2 u - ctx.w c + ctx.bonus u c ≤ ctx.avail u c at hav_ge
        rcases ctx.types u (ctx.Asub c huA) with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, _, h2⟩
        · omega
        · omega
        · omega
        · by_cases hSL : (ctx.Light.filter fun cL => u ∈ ctx.S cL).Nonempty
          · obtain ⟨cL, hcLf⟩ := hSL
            obtain ⟨hcL, huSL⟩ := mem_filter.mp hcLf
            have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
            have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
            have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h huSL
            have hb := ctx.bonus_eq1_of_w2min c huSL hwL4 (Or.inr ⟨by omega, hb1⟩)
            omega
          · exfalso
            rw [not_nonempty_iff_eq_empty] at hSL
            have hlb := hmiss_lb u huA
            rw [hSL, card_empty] at hlb
            have hpf := ctx.pastA_add_futU hcU huA
            have hneed_le2 : ctx.need u ≤ 2 := by dsimp only [need]; rw [if_pos (ctx.Asub c huA)]; split_ifs <;> omega
            have h3 := h3miss_contra u huA
            omega
      apply hfail; intro k
      by_cases hk2 : k < 2
      · have hempty : ((ctx.A c).filter fun u => ctx.avail u c - ctx.pastA U c u ≤ k) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro u hu
          have h1 := hsc2 u (mem_filter.mp hu).1; have h2 := (mem_filter.mp hu).2; omega
        rw [hempty, card_empty]; omega
      · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- w c = 6, L c = 3, a c = 0, b c = 2
      have hwc6_eq : ctx.w c = 6 := by omega
      have hLc3 : (ctx.A c).card = 3 := by dsimp only [W] at hW9; omega
      have ha0 : ctx.a c = 0 := by have := ctx.w_eq c; omega
      have hb2 : ctx.b c = 2 := by have := ctx.w_eq c; omega
      have hmiss_lb : ∀ v ∈ ctx.A c,
          ctx.Light.card ≤ (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card +
            ctx.futU U v + (ctx.Light.filter fun cL => v ∈ ctx.S cL).card := fun v hvA => by
        have hsub : ctx.Light ⊆ (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL) ∪
            ((univ \ U).filter fun c' => v ∈ ctx.A c') ∪ (ctx.Light.filter fun cL => v ∈ ctx.S cL) := by
          intro cL hcL
          by_cases hS : v ∈ ctx.S cL
          · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hS⟩)
          · by_cases hA : v ∈ ctx.A cL
            · have hcLnU : cL ∉ U := fun hm => by
                have := (mem_filter.mp hcL).2; have := (mem_filter.mp (hUsub hm)).2; omega
              exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, hA⟩))
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hcL, hA, hS⟩))
        exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      by_cases hn3_4 : ctx.n3 = 4
      · -- n3 = 4 => |P| <= 5 => M_v = ∅ for all v ∈ A c!
        have hP5 : ctx.P.card ≤ 5 := by have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
        have hMv0 : ∀ v ∈ ctx.A c, (ctx.Light.filter fun cL => v ∉ ctx.A cL ∧ v ∉ ctx.S cL).card = 0 := fun v hvA => by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro cL hcLf
          have ⟨_, _, hP6⟩ := hmiss_L9 v hvA cL (mem_filter.mp hcLf).1 (mem_filter.mp hcLf).2.1 (mem_filter.mp hcLf).2.2
          omega
        -- Every v ∈ A c with gain v <= 1 must be (0,2), v ≠ s, futU = 1, pastA = 0 => score v >= 2!
        have hsc_all : ∀ v ∈ ctx.A c, 2 ≤ ctx.avail v c - ctx.pastA U c v ∧
            (ctx.d4 v = 0 ∧ ctx.d3 v = 2 ∧ v ≠ ctx.s ∨ 3 ≤ ctx.avail v c - ctx.pastA U c v) := by
          intro v hvA
          by_cases hg2 : 2 ≤ gain v
          · have hsc := ctx.score_ge_gain hcU hvA
            change 7 + gain v - ctx.w c ≤ ctx.avail v c - ctx.pastA U c v at hsc
            exact ⟨by omega, Or.inr (by omega)⟩
          · have hlb := hmiss_lb v hvA; rw [hMv0 v hvA, zero_add] at hlb
            have hd_ge3 := ctx.light_ge3
            have hinS_le : (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.d4 v + ctx.d3 v := by
              have := card_le_card (show ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c'
                from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
              rw [ctx.inS_card v] at this; exact this
            rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, h2⟩
            · dsimp only [gain] at hg2; omega
            · dsimp only [gain] at hg2; omega
            · dsimp only [gain] at hg2; omega
            · have hfut1 : 1 ≤ ctx.futU U v := by omega
              have hvs : v ≠ ctx.s := fun h => by dsimp only [gain] at hg2; rw [if_pos h] at hg2; omega
              have hpf := ctx.pastA_add_futU hcU hvA
              have hneed2 : ctx.need v = 2 := by dsimp only [need]; rw [if_pos (ctx.Asub c hvA), if_neg hvs]; omega
              have hpast0 : ctx.pastA U c v = 0 := by omega
              have hav := avail_L2_ge_sub_card ctx.L ctx.hlin v (ctx.S c) (ctx.Aval c v hvA).1
              change ctx.d2 v - ctx.w c ≤ ctx.avail v c at hav
              exact ⟨by omega, Or.inl ⟨h4, h3, hvs⟩⟩
        -- At least one v ∈ A c has score >= 3 (else all 3 are (0,2) with v ≠ s => w0 >= 3 => |P| <= 3 => s ∈ A c!)
        have hex3 : ∃ v ∈ ctx.A c, 3 ≤ ctx.avail v c - ctx.pastA U c v := by
          by_contra hno3; push Not at hno3
          have hall02 : ∀ v ∈ ctx.A c, ctx.d4 v = 0 ∧ v ≠ ctx.s := fun v hvA => by
            rcases (hsc_all v hvA).2 with ⟨h4, _, hvs⟩ | h3
            · exact ⟨h4, hvs⟩
            · have := hno3 v hvA; omega
          have hw0_3 : 3 ≤ (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card := by
            have := card_le_card (show ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0
              from fun x hx => mem_filter.mpr ⟨mem_univ _, (hall02 x hx).1⟩)
            omega
          have hP3 := ctx.P_le3_of_w0_ge3 hw0_3
          have hAeqP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.Asub c) (by omega)
          exact (hall02 ctx.s (hAeqP.symm ▸ ctx.hsP)).2 rfl
        obtain ⟨v3, hv3A, hsc3⟩ := hex3
        apply hfail; intro k
        by_cases hk2 : k < 2
        · have hempty : ((ctx.A c).filter fun u => ctx.avail u c - ctx.pastA U c u ≤ k) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro u hu
            have h1 := (hsc_all u (mem_filter.mp hu).1).1; have h2 := (mem_filter.mp hu).2; omega
          rw [hempty, card_empty]; omega
        · by_cases hk3 : k = 2
          · subst hk3
            have hsub : ((ctx.A c).filter fun u => ctx.avail u c - ctx.pastA U c u ≤ 2) ⊆ (ctx.A c).erase v3 := fun u hu =>
              mem_erase.mpr ⟨fun huv => by subst huv; have := (mem_filter.mp hu).2; omega, (mem_filter.mp hu).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hv3A] at this; omega
          · exact (card_le_card (filter_subset _ _)).trans (by omega)
      · -- n3 <= 3: since b c = 2, at most 1 light color has b >= 1 (w = 3), so |{cL ∈ Light : v ∈ S cL}| <= 1 for (0,2)!
        have hn3_le3 : ctx.n3 ≤ 3 := by have := ctx.n3_rng; omega
        have hf_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.cnt_heavy; change ctx.Heavy.card ≤ ctx.n3 - 1 at this; omega
        have hd_ge4 : 4 ≤ ctx.Light.card := by have := ctx.light_add_heavy; omega
        have hlight_w3_le1 : (ctx.Light.filter fun cL => ctx.w cL = 3).card ≤ 1 := by
          have hsum_b := ctx.sum_b_eq
          have hsub : insert c (ctx.Light.filter fun cL => ctx.w cL = 3) ⊆ univ := subset_univ _
          have hcn : c ∉ ctx.Light.filter fun cL => ctx.w cL = 3 := fun hm => by
            have := (mem_filter.mp hm).2; omega
          have hle := sum_le_sum_of_subset (f := ctx.b) hsub
          rw [sum_insert hcn] at hle
          have hge1 : (ctx.Light.filter fun cL => ctx.w cL = 3).card ≤
              ∑ cL ∈ ctx.Light.filter fun cL => ctx.w cL = 3, ctx.b cL := by
            calc (ctx.Light.filter fun cL => ctx.w cL = 3).card
                = ∑ _cL ∈ ctx.Light.filter fun cL => ctx.w cL = 3, 1 := by simp
              _ ≤ ∑ cL ∈ ctx.Light.filter fun cL => ctx.w cL = 3, ctx.b cL := sum_le_sum fun cL hcL => by
                  have h3 := (mem_filter.mp hcL).2; have := ctx.w_eq cL; omega
          change ∑ x : Fin 6, ctx.b x = ctx.n3 at hsum_b; omega
        obtain ⟨v0, hv0A, hgv0⟩ := hex_v1
        have hinS_le1 : (ctx.Light.filter fun cL => v0 ∈ ctx.S cL).card ≤ 1 := by
          rcases ctx.types v0 (ctx.Asub c hv0A) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, _, _⟩
          · have := card_le_card (show ctx.Light.filter (fun cL => v0 ∈ ctx.S cL) ⊆ univ.filter fun x : Fin 6 => v0 ∈ ctx.S x
              from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩); rw [ctx.inS_card v0] at this; omega
          · have := card_le_card (show ctx.Light.filter (fun cL => v0 ∈ ctx.S cL) ⊆ univ.filter fun x : Fin 6 => v0 ∈ ctx.S x
              from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩); rw [ctx.inS_card v0] at this; omega
          · have := card_le_card (show ctx.Light.filter (fun cL => v0 ∈ ctx.S cL) ⊆ univ.filter fun x : Fin 6 => v0 ∈ ctx.S x
              from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩); rw [ctx.inS_card v0] at this; omega
          · have hsub : ctx.Light.filter (fun cL => v0 ∈ ctx.S cL) ⊆ ctx.Light.filter fun cL => ctx.w cL = 3 := fun cL hcL => by
              obtain ⟨hL, hvS⟩ := mem_filter.mp hcL
              have hw4 : ctx.w cL ≤ 4 := (mem_filter.mp hL).2
              have hw3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
              have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hvS
              exact mem_filter.mpr ⟨hL, by omega⟩
            exact (card_le_card hsub).trans hlight_w3_le1
        have hlb0 := hmiss_lb v0 hv0A
        have hMv0_ge2 : 2 ≤ (ctx.Light.filter fun cL => v0 ∉ ctx.A cL ∧ v0 ∉ ctx.S cL).card := by
          dsimp only [gain] at hgv0; omega
        have hMv0_le2 := h3miss_contra v0 hv0A
        have hd_eq4 : ctx.Light.card = 4 := by dsimp only [gain] at hgv0; omega
        have hf_eq2 : ctx.Heavy.card = 2 := by have := ctx.light_add_heavy; omega
        have hn3_eq3 : ctx.n3 = 3 := by have := ctx.cnt_heavy; change ctx.Heavy.card ≤ ctx.n3 - 1 at this; omega
        obtain ⟨cL0, hcL0⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v0 ∉ ctx.A cL ∧ v0 ∉ ctx.S cL).card)
        have ⟨hW0, hL5_0, hP6⟩ := hmiss_L9 v0 hv0A cL0 (mem_filter.mp hcL0).1 (mem_filter.mp hcL0).2.1 (mem_filter.mp hcL0).2.2
        have hP_eq6 : ctx.P.card = 6 := by have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
        have hsum46 : ∑ x : Fin 6, ctx.W x ≤ 46 := ctx.n3_3_P6 hn3_eq3 hP_eq6
        -- Every h0 ∈ U.erase c has w h0 >= 7 (since b c = 2 and n3 = 3 => b h0 <= 1 => w h0 != 6) and W h0 <= 7 => L h0 = 0!
        have hpast0 : ∀ u ∈ ctx.A c, ctx.pastA U c u = 0 := fun u huA => by
          by_contra hpos
          obtain ⟨h0, hh0f⟩ := card_pos.mp (by dsimp only [pastA] at hpos; omega : 0 < ((U.erase c).filter fun c' => u ∈ ctx.A c').card)
          obtain ⟨hh0er, huh0⟩ := mem_filter.mp hh0f
          have hne_h0c : h0 ≠ c := (mem_erase.mp hh0er).1
          have hwh0_ge6 : 6 ≤ ctx.w h0 := (mem_filter.mp (hUsub (mem_of_mem_erase hh0er))).2
          have hwh0_ne6 : ctx.w h0 ≠ 6 := fun h6 => by
            have hb0 : ctx.b h0 = 2 := by have := ctx.w_eq h0; omega
            have hle := sum_le_sum_of_subset (f := ctx.b) (show ({c, h0} : Finset (Fin 6)) ⊆ univ from subset_univ _)
            rw [sum_pair hne_h0c.symm] at hle
            have hsb := ctx.sum_b_eq; change ∑ x : Fin 6, ctx.b x = ctx.n3 at hsb; omega
          have hWh0 : 8 ≤ ctx.W h0 := by
            have : 1 ≤ (ctx.A h0).card := card_pos.mpr ⟨u, huh0⟩; dsimp only [W]; omega
          let Mv0 := ctx.Light.filter fun cL => v0 ∉ ctx.A cL ∧ v0 ∉ ctx.S cL
          have hall6 : ∀ x : Fin 6, 6 ≤ ctx.W x := fun x => ctx.W_ge6_of_L5 hL5_0 (by omega)
          have hcnMv : c ∉ Mv0 := fun hm => by have := (mem_filter.mp (mem_filter.mp hm).1).2; omega
          have hh0nMv : h0 ∉ Mv0 := fun hm => by have := (mem_filter.mp (mem_filter.mp hm).1).2; omega
          let Top := insert h0 (insert c Mv0)
          have hTop_eq4 : Top.card = 4 := by
            rw [card_insert_of_notMem (by simp [hne_h0c, hh0nMv]), card_insert_of_notMem hcnMv]; dsimp only [Mv0]; omega
          have hsp := sum_add_sum_compl Top (fun x : Fin 6 => ctx.W x)
          have h1 : 35 ≤ ∑ x ∈ Top, ctx.W x := by
            rw [sum_insert (by simp [hne_h0c, hh0nMv]), sum_insert hcnMv]
            have hMv_ge2 : 2 ≤ Mv0.card := by dsimp only [Mv0]; omega
            have hMv_sum : 9 * Mv0.card ≤ ∑ x ∈ Mv0, ctx.W x := by
              calc 9 * Mv0.card = ∑ _x ∈ Mv0, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ x ∈ Mv0, ctx.W x := sum_le_sum fun x hx =>
                  (hmiss_L9 v0 hv0A x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).1.ge
            omega
          have h2 : 6 * Topᶜ.card ≤ ∑ x ∈ Topᶜ, ctx.W x := by
            calc 6 * Topᶜ.card = ∑ _x ∈ Topᶜ, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ x ∈ Topᶜ, ctx.W x := sum_le_sum fun x _ => hall6 x
          have hcomp : Top.card + Topᶜ.card = 6 := by
            rw [card_compl, Fintype.card_fin]; have := card_le_univ Top; rw [Fintype.card_fin] at this; omega
          omega
        -- With pastA = 0: every u ∈ A c has score >= 2, and at least one has d2 >= 9 (score >= 3) since |P| = 6 > 3!
        have hsc2 : ∀ u ∈ ctx.A c, 2 ≤ ctx.avail u c - ctx.pastA U c u := fun u huA => by
          rw [hpast0 u huA, Nat.sub_zero]
          have hav := avail_L2_ge_sub_card ctx.L ctx.hlin u (ctx.S c) (ctx.Aval c u huA).1
          have hd8 : 8 ≤ ctx.d2 u := (mem_filter.mp (ctx.Asub c huA)).2
          change ctx.d2 u - ctx.w c ≤ ctx.avail u c at hav; omega
        have hex3 : ∃ u ∈ ctx.A c, 3 ≤ ctx.avail u c - ctx.pastA U c u := by
          by_contra hno3; push Not at hno3
          have hall0 : ∀ u ∈ ctx.A c, ctx.d4 u = 0 := fun u huA => by
            have hlt := hno3 u huA; rw [hpast0 u huA, Nat.sub_zero] at hlt
            have hav := avail_L2_ge_sub_card ctx.L ctx.hlin u (ctx.S c) (ctx.Aval c u huA).1
            change ctx.d2 u - ctx.w c ≤ ctx.avail u c at hav
            rcases ctx.types u (ctx.Asub c huA) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h2⟩ | ⟨h4, _, _⟩ <;> first | exact h4 | omega
          have hw0_3 : 3 ≤ (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card := by
            have := card_le_card (show ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0
              from fun x hx => mem_filter.mpr ⟨mem_univ _, hall0 x hx⟩); omega
          have := ctx.P_le3_of_w0_ge3 hw0_3; omega
        obtain ⟨v3, hv3A, hsc3⟩ := hex3
        apply hfail; intro k
        by_cases hk2 : k < 2
        · have hempty : ((ctx.A c).filter fun u => ctx.avail u c - ctx.pastA U c u ≤ k) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro u hu
            have h1 := hsc2 u (mem_filter.mp hu).1; have h2 := (mem_filter.mp hu).2; omega
          rw [hempty, card_empty]; omega
        · by_cases hk3 : k = 2
          · subst hk3
            have hsub : ((ctx.A c).filter fun u => ctx.avail u c - ctx.pastA U c u ≤ 2) ⊆ (ctx.A c).erase v3 := fun u hu =>
              mem_erase.mpr ⟨fun huv => by subst huv; have := (mem_filter.mp hu).2; omega, (mem_filter.mp hu).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem hv3A] at this; omega
          · exact (card_le_card (filter_subset _ _)).trans (by omega)

/-- Helper: in `Heavy` ordered by descending `w`, no color with `W c ≥ 10` can fail `CanLast`. -/
private lemma heavy_W10_contra (ctx : Ctx) {U : Finset (Fin 6)} {c : Fin 6}
    (hUsub : U ⊆ ctx.Heavy) (hcU : c ∈ U)
    (hfail : ¬ ctx.CanLast U c) (hW10 : 10 ≤ ctx.W c) (hwc8 : ctx.w c ≤ 8) : False := by
  have hwc6 : 6 ≤ ctx.w c := (mem_filter.mp (hUsub hcU)).2
  -- Key property of W c >= 10: every v ∈ A c and cL ∈ Light satisfies v ∈ A cL ∨ v ∈ S cL!
  have hcov_light : ∀ v ∈ ctx.A c, ∀ cL ∈ ctx.Light, v ∈ ctx.A cL ∨ v ∈ ctx.S cL := fun v hvA cL hcL => by
    by_contra hnot; push Not at hnot
    have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub c hvA)).2
    have hsw := (ctx.swap_of_not_mem hvA hnot.1 hnot.2 (by omega)).2 (by omega)
    have hle9 := ctx.W_light_le9 cL hwL4
    omega
  have hlight_sum : ∀ v ∈ ctx.A c,
      ctx.Light.card ≤ ctx.futU U v + (ctx.Light.filter fun cL => v ∈ ctx.S cL).card := fun v hvA => by
    have hsub : ctx.Light ⊆ ((univ \ U).filter fun c' => v ∈ ctx.A c') ∪ (ctx.Light.filter fun cL => v ∈ ctx.S cL) := fun cL hcL => by
      rcases hcov_light v hvA cL hcL with hA | hS
      · have hcLnU : cL ∉ U := fun hm => by
          have := (mem_filter.mp hcL).2; have := (mem_filter.mp (hUsub hm)).2; omega
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, hA⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hS⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hlight_inS_le : ∀ v : Fin 13, (ctx.Light.filter fun cL => v ∈ ctx.S cL).card ≤ ctx.d4 v + ctx.d3 v := fun v => by
    have := card_le_card (show ctx.Light.filter (fun cL => v ∈ ctx.S cL) ⊆ univ.filter fun c' : Fin 6 => v ∈ ctx.S c'
      from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    rw [ctx.inS_card v] at this; exact this
  -- Subcase 1: d >= 4
  by_cases hd4_ge : 4 ≤ ctx.Light.card
  · -- Every v ∈ A c is (0,0) or (0,1), has pastA = 0, and score >= 3; and |A c| <= w0 <= 3!
    have hA_char : ∀ v ∈ ctx.A c, ctx.d4 v = 0 ∧ 3 ≤ ctx.avail v c - ctx.pastA U c v := fun v hvA => by
      have hls := hlight_sum v hvA
      have hinS := hlight_inS_le v
      have hpf := ctx.pastA_add_futU hcU hvA
      have hnv : ctx.need v = if v = ctx.s then ctx.d2 v - 7 else ctx.d2 v - 6 := if_pos (ctx.Asub c hvA)
      have hav_b := avail_ge_with_bonus ctx.L ctx.hlin v (ctx.S c) (ctx.Aval c v hvA).1 (ctx.Aval c v hvA).2
      change ctx.d2 v - ctx.w c + ctx.bonus v c ≤ ctx.avail v c at hav_b
      rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩
      · have hp0 : ctx.pastA U c v = 0 := by
          have hvs : v = ctx.s := by
            by_contra hne
            have hs00 : ctx.d4 ctx.s = 0 ∧ ctx.d3 ctx.s = 0 := by
              have hsm := ctx.smax v (ctx.Asub c hvA)
              rcases ctx.types ctx.s ctx.hsP with ⟨a, b, _⟩ | ⟨_, _, s2⟩ | ⟨_, _, s2⟩ | ⟨_, _, s2⟩ <;> first | exact ⟨a, b⟩ | omega
            have hsub : ({v, ctx.s} : Block13) ⊆ univ.filter fun u : Fin 13 => ctx.d4 u = 0 ∧ ctx.d3 u = 0 :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h4, h3⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs00⟩))
            have := card_le_card hsub; rw [card_pair hne] at this; have := ctx.c00_le1; omega
          rw [if_pos hvs] at hnv; omega
        exact ⟨h4, by omega⟩
      · have hp0 : ctx.pastA U c v = 0 := by split_ifs at hnv <;> omega
        by_cases hw8 : ctx.w c = 8
        · have hSLne : (ctx.Light.filter fun cL => v ∈ ctx.S cL).Nonempty := by
            apply card_pos.mp; split_ifs at hnv <;> omega
          obtain ⟨cL, hcLf⟩ := hSLne
          obtain ⟨hcL, hvSL⟩ := mem_filter.mp hcLf
          have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
          have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
          have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hvSL
          have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inl (by omega))
          exact ⟨h4, by omega⟩
        · exact ⟨h4, by omega⟩
      · split_ifs at hnv <;> omega
      · split_ifs at hnv <;> omega
    have hAle3 : (ctx.A c).card ≤ 3 := by
      have := card_le_card (show ctx.A c ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0
        from fun v hv => mem_filter.mpr ⟨mem_univ _, (hA_char v hv).1⟩)
      exact this.trans ctx.w0_le_three
    apply hfail; intro k
    by_cases hk3 : k < 3
    · have hempty : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ k) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have h1 := (hA_char v (mem_filter.mp hv).1).2; have h2 := (mem_filter.mp hv).2; omega
      rw [hempty, card_empty]; omega
    · exact (card_le_card (filter_subset _ _)).trans (by omega)
  · -- Subcase 2: d = 3, f = 3, n3 = 4, |P| <= 5
    have hd_eq3 : ctx.Light.card = 3 := by have := ctx.light_ge3; omega
    have hf_eq3 : ctx.Heavy.card = 3 := by have := ctx.light_add_heavy; omega
    have hn3_eq4 : ctx.n3 = 4 := by
      have := ctx.cnt_heavy; have := ctx.n3_rng
      change ctx.Heavy.card ≤ ctx.n3 - 1 at *; omega
    have hP_le5 : ctx.P.card ≤ 5 := by have := ctx.Pcard_le; change ctx.P.card ≤ 9 - ctx.n3 at this; omega
    -- Every u ∈ A c ∩ (P10 ∪ P02) has pastA = 0, u ≠ s, u ∉ A h ∪ S h for all h ∈ Heavy.erase c, and W h >= W c - 1 (W c if w h < w c)!
    have h10_02_prop : ∀ u ∈ ctx.A c, ctx.d2 u ≤ 9 →
        ctx.pastA U c u = 0 ∧ u ≠ ctx.s ∧
        (∀ h ∈ ctx.Heavy.erase c, u ∉ ctx.A h ∧ u ∉ ctx.S h ∧
          (ctx.w h ≤ 8 → ctx.W c - 1 ≤ ctx.W h) ∧ (ctx.w h < ctx.w c → ctx.W c ≤ ctx.W h)) ∧
        (ctx.d4 u = 0 → (ctx.Light.filter fun cL => u ∈ ctx.S cL).card = 2) ∧
        (ctx.d4 u = 1 → (ctx.Light.filter fun cL => u ∈ ctx.S cL).card = 1) := by
      intro u huA hu9
      have hls := hlight_sum u huA
      have hinS := hlight_inS_le u
      have hpf := ctx.pastA_add_futU hcU huA
      have hnv : ctx.need u = if u = ctx.s then ctx.d2 u - 7 else ctx.d2 u - 6 := if_pos (ctx.Asub c huA)
      have hty := ctx.types u (ctx.Asub c huA)
      have hd43_eq : (ctx.Light.filter fun cL => u ∈ ctx.S cL).card = ctx.d4 u + ctx.d3 u := by
        rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> (try split_ifs at hnv) <;> omega
      have hp0 : ctx.pastA U c u = 0 := by
        rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> (try split_ifs at hnv) <;> omega
      have hus : u ≠ ctx.s := fun h => by
        rw [if_pos h] at hnv
        rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> omega
      have hfut_eq : ctx.futU U u = 3 - (ctx.d4 u + ctx.d3 u) := by
        rw [if_neg hus] at hnv
        rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> omega
      have hA_light_card : (ctx.Light.filter fun cL => u ∈ ctx.A cL).card = 3 - (ctx.d4 u + ctx.d3 u) := by
        have hsub : ctx.Light.filter (fun cL => u ∈ ctx.A cL) ⊆ (univ \ U).filter fun c' => u ∈ ctx.A c' := fun cL hcL => by
          obtain ⟨hL, huL⟩ := mem_filter.mp hcL
          have hcLnU : cL ∉ U := fun hm => by have := (mem_filter.mp hL).2; have := (mem_filter.mp (hUsub hm)).2; omega
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcLnU⟩, huL⟩
        have hle := card_le_card hsub
        have hge : 3 ≤ (ctx.Light.filter fun cL => u ∈ ctx.A cL).card + (ctx.Light.filter fun cL => u ∈ ctx.S cL).card := by
          have hs : ctx.Light ⊆ (ctx.Light.filter fun cL => u ∈ ctx.A cL) ∪ (ctx.Light.filter fun cL => u ∈ ctx.S cL) := fun cL hcL => by
            rcases hcov_light u huA cL hcL with hA | hS
            · exact mem_union_left _ (mem_filter.mpr ⟨hcL, hA⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hcL, hS⟩)
          have := (card_le_card hs).trans (card_union_le _ _); omega
        change (ctx.Light.filter fun cL => u ∈ ctx.A cL).card ≤ ctx.futU U u at hle
        omega
      refine ⟨hp0, hus, fun h hh => ?_, fun h4 => by rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨a, _, _⟩ | ⟨_, h3, _⟩ <;> omega,
        fun h4 => by rcases hty with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, h3, _⟩ | ⟨a, _, _⟩ <;> omega⟩
      have hwh6 : 6 ≤ ctx.w h := (mem_filter.mp (mem_of_mem_erase hh)).2
      have hne_hc : h ≠ c := (mem_erase.mp hh).1
      have hunS : u ∉ ctx.S h := fun hm => by
        have hsub : insert h (ctx.Light.filter fun cL => u ∈ ctx.S cL) ⊆ univ.filter fun x : Fin 6 => u ∈ ctx.S x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hm⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        have hhn : h ∉ ctx.Light.filter fun cL => u ∈ ctx.S cL := fun m => by have := (mem_filter.mp (mem_filter.mp m).1).2; omega
        have := card_le_card hsub; rw [card_insert_of_notMem hhn, ctx.inS_card u] at this; omega
      have hunA : u ∉ ctx.A h := fun hm => by
        have hsub : insert h (insert c (ctx.Light.filter fun cL => u ∈ ctx.A cL)) ⊆ univ.filter fun x : Fin 6 => u ∈ ctx.A x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hm⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ _, huA⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩))
        have hcn : c ∉ ctx.Light.filter fun cL => u ∈ ctx.A cL := fun m => by have := (mem_filter.mp (mem_filter.mp m).1).2; omega
        have hhn : h ∉ insert c (ctx.Light.filter fun cL => u ∈ ctx.A cL) := by
          simp only [mem_insert, not_or]; refine ⟨hne_hc, fun m => by have := (mem_filter.mp (mem_filter.mp m).1).2; omega⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hhn, card_insert_of_notMem hcn, ctx.Adeg u (ctx.Asub c huA), if_neg hus] at hc
        rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> omega
      have hav1_h : ctx.w h ≤ 8 → 1 ≤ ctx.avail u h := fun hwh8 => by
        rcases hty with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩
        · omega
        · omega
        · have := avail_L2_ge_sub_card ctx.L ctx.hlin u (ctx.S h) hunS
          change ctx.d2 u - ctx.w h ≤ ctx.avail u h at this; omega
        · by_cases h7 : ctx.w h ≤ 7
          · have := avail_L2_ge_sub_card ctx.L ctx.hlin u (ctx.S h) hunS
            change ctx.d2 u - ctx.w h ≤ ctx.avail u h at this; omega
          · have h8 : ctx.w h = 8 := by omega
            obtain ⟨cL, hcLf⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => u ∈ ctx.S cL).card)
            obtain ⟨hcL, huSL⟩ := mem_filter.mp hcLf
            have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
            have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
            have hne4 : ctx.w cL ≠ 4 := fun h4w => ctx.not_mem_S_of_d4_zero_w4 h4 h4w huSL
            have hb := ctx.bonus_eq1_of_w2min h huSL hwL4 (Or.inl (by omega))
            exact ctx.avail_ge1_of_bonus hunS (by omega) hb
      refine ⟨hunA, hunS, fun hwh8 => ?_, fun hlt => ?_⟩
      · have hsw := (ctx.hswap c h u huA hunA hunS (hav1_h hwh8)).1; change ctx.W c ≤ ctx.W h + 1 at hsw; omega
      · have hsw := (ctx.hswap c h u huA hunA hunS (hav1_h (by omega))).2 hlt; dsimp only [W]; omega
    -- Also every cL ∈ Light has A c ⊆ A cL ∪ (P ∩ S cL), so (A cL).card + (P ∩ S cL).card >= (A c).card
    have hlight_cov_card : ∀ cL ∈ ctx.Light, (ctx.A c).card ≤ (ctx.A cL).card + (ctx.P ∩ ctx.S cL).card := fun cL hcL => by
      have hsub : ctx.A c ⊆ ctx.A cL ∪ (ctx.P ∩ ctx.S cL) := fun v hv => by
        rcases hcov_light v hv cL hcL with hA | hS
        · exact mem_union_left _ hA
        · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub c hv, hS⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    -- Helper: sum (W + |P ∩ S|) <= 53, and <= 52 when |P| = 5!
    have hsum_all_le53 : ∑ x : Fin 6, (ctx.W x + (ctx.P ∩ ctx.S x).card) ≤ 53 := by
      rw [sum_add_distrib, ctx.sum_inS_eq]; exact ctx.sumW_d34_le53
    have hsum_P5_le52 : ctx.P.card = 5 → ∑ x : Fin 6, (ctx.W x + (ctx.P ∩ ctx.S x).card) ≤ 52 := fun h5 => by
      rw [sum_add_distrib, ctx.sum_inS_eq]; exact ctx.n3_4_P5_52 hn3_eq4 h5
    -- Helper: split Fin 6 = Heavy ∪ Light
    have hdisj_HL : Disjoint ctx.Heavy ctx.Light := disjoint_left.mpr fun x h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu_HL : ctx.Heavy ∪ ctx.Light = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      rcases ctx.w_dichotomy x with hL | hH; exact Or.inr hL; exact Or.inl hH
    -- Helper: universal score lower bounds for d = 3, W c >= 10!
    have hsc_lb : ∀ v ∈ ctx.A c,
        (ctx.d4 v = 0 ∧ ctx.d3 v = 0 → 11 - ctx.w c ≤ ctx.avail v c - ctx.pastA U c v) ∧
        (ctx.d4 v = 0 ∧ ctx.d3 v = 1 → (ctx.w c = 8 → 2 ≤ ctx.avail v c - ctx.pastA U c v) ∧
          (ctx.w c = 7 → 3 ≤ ctx.avail v c - ctx.pastA U c v) ∧
          (ctx.w c = 6 → 3 ≤ ctx.avail v c - ctx.pastA U c v ∧ (v = ctx.s → 4 ≤ ctx.avail v c - ctx.pastA U c v))) ∧
        (ctx.d4 v = 1 ∧ ctx.d3 v = 0 → (ctx.w c = 8 → 2 ≤ ctx.avail v c - ctx.pastA U c v) ∧
          (ctx.w c = 7 → 2 ≤ ctx.avail v c - ctx.pastA U c v) ∧
          (ctx.w c = 6 → 3 ≤ ctx.avail v c - ctx.pastA U c v)) ∧
        (ctx.d4 v = 0 ∧ ctx.d3 v = 2 → (ctx.w c = 8 → 1 ≤ ctx.avail v c - ctx.pastA U c v) ∧
          (ctx.w c = 7 → 2 ≤ ctx.avail v c - ctx.pastA U c v) ∧
          (ctx.w c = 6 → 2 ≤ ctx.avail v c - ctx.pastA U c v)) := by
      intro v hvA
      have hls := hlight_sum v hvA
      have hinS := hlight_inS_le v
      have hpf := ctx.pastA_add_futU hcU hvA
      have hnv : ctx.need v = if v = ctx.s then ctx.d2 v - 7 else ctx.d2 v - 6 := if_pos (ctx.Asub c hvA)
      have hav_b := avail_ge_with_bonus ctx.L ctx.hlin v (ctx.S c) (ctx.Aval c v hvA).1 (ctx.Aval c v hvA).2
      change ctx.d2 v - ctx.w c + ctx.bonus v c ≤ ctx.avail v c at hav_b
      refine ⟨fun ⟨h4, h3⟩ => ?_, fun ⟨h4, h3⟩ => ?_, fun ⟨h4, h3⟩ => ?_, fun ⟨h4, h3⟩ => ?_⟩
      · have h2 : ctx.d2 v = 12 := by
          rcases ctx.types v (ctx.Asub c hvA) with ⟨_, _, a⟩ | ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨_, b, _⟩ <;> omega
        have hvs : v = ctx.s := by
          by_contra hne
          have hs00 : ctx.d4 ctx.s = 0 ∧ ctx.d3 ctx.s = 0 := by
            have hsm := ctx.smax v (ctx.Asub c hvA)
            rcases ctx.types ctx.s ctx.hsP with ⟨a, b, _⟩ | ⟨_, _, s2⟩ | ⟨_, _, s2⟩ | ⟨_, _, s2⟩ <;> first | exact ⟨a, b⟩ | omega
          have hsub : ({v, ctx.s} : Block13) ⊆ univ.filter fun u : Fin 13 => ctx.d4 u = 0 ∧ ctx.d3 u = 0 :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, h4, h3⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs00⟩))
          have := card_le_card hsub; rw [card_pair hne] at this; have := ctx.c00_le1; omega
        rw [if_pos hvs] at hnv; omega
      · have h2 : ctx.d2 v = 10 := by
          rcases ctx.types v (ctx.Asub c hvA) with ⟨_, b, _⟩ | ⟨_, _, a⟩ | ⟨a, _, _⟩ | ⟨_, b, _⟩ <;> omega
        have hp_le1 : ctx.pastA U c v ≤ 1 := by split_ifs at hnv <;> omega
        have h_or : ctx.pastA U c v = 0 ∨ (ctx.Light.filter fun cL => v ∈ ctx.S cL).Nonempty := by
          by_cases hne : (ctx.Light.filter fun cL => v ∈ ctx.S cL).Nonempty
          · exact Or.inr hne
          · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, card_empty] at hls
            exact Or.inl (by split_ifs at hnv <;> omega)
        refine ⟨fun hw8 => ?_, fun hw7 => ?_, fun hw6 => ⟨by omega, fun hvs => by rw [if_pos hvs] at hnv; omega⟩⟩
        · rcases h_or with hp0 | ⟨cL, hcLf⟩
          · omega
          · obtain ⟨hcL, hvSL⟩ := mem_filter.mp hcLf
            have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
            have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
            have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hvSL
            have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inl (by omega)); omega
        · rcases h_or with hp0 | ⟨cL, hcLf⟩
          · omega
          · obtain ⟨hcL, hvSL⟩ := mem_filter.mp hcLf
            have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
            have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
            have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hvSL
            have hb1 : 1 ≤ ctx.b c := by have := ctx.w_eq c; have := ctx.ha_le2 c; omega
            have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inr ⟨by omega, hb1⟩); omega
      · have h2 : ctx.d2 v = 9 := by
          rcases ctx.types v (ctx.Asub c hvA) with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, a⟩ | ⟨a, _, _⟩ <;> omega
        have hp0 := (h10_02_prop v hvA (by omega)).1
        refine ⟨fun hw8 => ?_, fun hw7 => by omega, fun hw6 => by omega⟩
        have ha2 : 2 ≤ ctx.a c := by have := ctx.w_eq c; have := ctx.ha_le2 c; omega
        have hb := ctx.bonus_eq1_of_d4 h4.ge ha2; omega
      · have h2 : ctx.d2 v = 8 := by
          rcases ctx.types v (ctx.Asub c hvA) with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨_, _, a⟩ <;> omega
        have hp0 := (h10_02_prop v hvA (by omega)).1
        have hSL2 := (h10_02_prop v hvA (by omega)).2.2.2.1 h4
        obtain ⟨cL, hcLf⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v ∈ ctx.S cL).card)
        obtain ⟨hcL, hvSL⟩ := mem_filter.mp hcLf
        have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
        have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
        have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hvSL
        refine ⟨fun hw8 => ?_, fun hw7 => ?_, fun hw6 => by omega⟩
        · have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inl (by omega)); omega
        · have hb1 : 1 ≤ ctx.b c := by have := ctx.w_eq c; have := ctx.ha_le2 c; omega
          have hb := ctx.bonus_eq1_of_w2min c hvSL hwL4 (Or.inr ⟨by omega, hb1⟩); omega
    -- Extract the two other heavy colors h1 ≠ h2
    obtain ⟨h1, h2, hne12, hHer_eq⟩ := card_eq_two.mp (show (ctx.Heavy.erase c).card = 2 by rw [card_erase_of_mem (hUsub hcU), hf_eq3])
    have hh1er : h1 ∈ ctx.Heavy.erase c := hHer_eq ▸ mem_insert_self _ _
    have hh2er : h2 ∈ ctx.Heavy.erase c := hHer_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hne1c : h1 ≠ c := (mem_erase.mp hh1er).1
    have hne2c : h2 ≠ c := (mem_erase.mp hh2er).1
    have hHeavy_eq : ctx.Heavy = {c, h1, h2} := by
      rw [← insert_erase (hUsub hcU), hHer_eq]
    have hsum_Heavy : ∀ f : Fin 6 → ℕ, ∑ x ∈ ctx.Heavy, f x = f c + f h1 + f h2 := fun f => by
      rw [hHeavy_eq, sum_insert (by simp [hne1c.symm, hne2c.symm]), sum_pair hne12]; omega
    -- Split on w c = 8, 7, 6!
    by_cases hw8 : ctx.w c = 8
    · -- w c = 8: score >= 2 on (0,0),(0,1),(1,0), >= 1 on (0,2).
      -- Helper: if ∃ u ∈ A c with d2 u <= 9 and L c >= 3 (W c >= 11), sum (W + |P ∩ S|) >= 55 > 52!
      have hL3_10_02_contra : 3 ≤ (ctx.A c).card → (∃ u ∈ ctx.A c, ctx.d2 u ≤ 9) → False := by
        intro hL3 ⟨u, huA, hu9⟩
        have hp := h10_02_prop u huA hu9
        have hW11 : 11 ≤ ctx.W c := by dsimp only [W]; omega
        -- Since #{w >= 8} <= 2, at least one of h1, h2 has w <= 7!
        have hex_le7 : (ctx.w h1 ≤ 7 ∧ 9 ≤ ctx.W h2) ∨ (ctx.w h2 ≤ 7 ∧ 9 ≤ ctx.W h1) := by
          have hnot_both8 : ¬ (8 ≤ ctx.w h1 ∧ 8 ≤ ctx.w h2) := fun ⟨a1, a2⟩ => by
            have hsub : ctx.Heavy ⊆ univ.filter fun x : Fin 6 => 8 ≤ ctx.w x := by
              rw [hHeavy_eq]; intro x hx; rcases mem_insert.mp hx with rfl | hx'
              · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
              · rcases mem_insert.mp hx' with rfl | hx''
                · exact mem_filter.mpr ⟨mem_univ _, a1⟩
                · rw [mem_singleton.mp hx'']; exact mem_filter.mpr ⟨mem_univ _, a2⟩
            have := (card_le_card hsub).trans ctx.cnt8; omega
          have hWh_ge9 : ∀ h ∈ ctx.Heavy.erase c, 9 ≤ ctx.W h := fun h hh => by
            by_cases h8 : ctx.w h ≤ 8
            · have := (hp.2.2.1 h hh).2.2.1 h8; omega
            · dsimp only [W]; omega
          by_cases h17 : ctx.w h1 ≤ 7
          · exact Or.inl ⟨h17, hWh_ge9 h2 hh2er⟩
          · exact Or.inr ⟨by omega, hWh_ge9 h1 hh1er⟩
        have hboth : ∃ hb ∈ ctx.Heavy.erase c, ctx.w hb ≤ 7 ∧ 11 ≤ ctx.W hb ∧ 31 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
          rcases hex_le7 with ⟨h17, hW2_9⟩ | ⟨h27, hW1_9⟩
          · have hW1_11 := (hp.2.2.1 h1 hh1er).2.2.2 (by omega)
            exact ⟨h1, hh1er, h17, by omega, by rw [hsum_Heavy]; omega⟩
          · have hW2_11 := (hp.2.2.1 h2 hh2er).2.2.2 (by omega)
            exact ⟨h2, hh2er, h27, by omega, by rw [hsum_Heavy]; omega⟩
        obtain ⟨hb, hhber, hwb7, hWb11, hH31⟩ := hboth
        have hLb4 : 4 ≤ (ctx.A hb).card := by dsimp only [W] at hWb11; omega
        have hunAb : u ∉ ctx.A hb := (hp.2.2.1 hb hhber).1
        have hP5 : ctx.P.card = 5 := by
          have hsub : insert u (ctx.A hb) ⊆ ctx.P := insert_subset (ctx.Asub c huA) (ctx.Asub hb)
          have := card_le_card hsub; rw [card_insert_of_notMem hunAb] at this; omega
        have hPeq : insert u (ctx.A hb) = ctx.P := eq_of_subset_of_card_le (insert_subset (ctx.Asub c huA) (ctx.Asub hb))
          (by rw [card_insert_of_notMem hunAb]; omega)
        -- Every v ∈ P = {u} ∪ A hb is in A cL ∪ S cL for every cL ∈ Light!
        have hL5_all : ∀ cL ∈ ctx.Light, 5 ≤ (ctx.A cL).card + (ctx.P ∩ ctx.S cL).card := fun cL hcL => by
          have hsub : ctx.P ⊆ ctx.A cL ∪ (ctx.P ∩ ctx.S cL) := fun v hv => by
            rw [← hPeq] at hv; rcases mem_insert.mp hv with rfl | hvb
            · rcases hcov_light v huA cL hcL with hA | hS
              · exact mem_union_left _ hA
              · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub c huA, hS⟩)
            · by_cases hA : v ∈ ctx.A cL
              · exact mem_union_left _ hA
              · by_cases hS : v ∈ ctx.S cL
                · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub hb hvb, hS⟩)
                · exfalso
                  have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
                  have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub hb hvb)).2
                  have hwhb6 : 6 ≤ ctx.w hb := (mem_filter.mp (mem_of_mem_erase hhber)).2
                  have hsw := (ctx.swap_of_not_mem hvb hA hS (by omega)).2 (by omega)
                  have hle9 := ctx.W_light_le9 cL hwL4; omega
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        have hsumL : 24 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
          calc 24 = ∑ _cL ∈ ctx.Light, 8 := by rw [sum_const, hd_eq3]; rfl
            _ ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := sum_le_sum fun cL hcL => by
                have := hL5_all cL hcL; have := ctx.w_ge3 cL; dsimp only [W]; omega
        have h52 := hsum_P5_le52 hP5
        rw [← hu_HL, sum_union hdisj_HL] at h52
        have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
          sum_le_sum fun _ _ => Nat.le_add_right _ _
        omega
      -- Now split on whether A c has >= 2 vertices of (0,2), or L c >= 3
      by_cases h02_2 : 2 ≤ ((ctx.A c).filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card
      · -- >= 2 vertices of (0,2) in A c => h_b (w <= 7) has W >= 10 (L >= 3), |P| = 5, P = (0,0,3,2), sum W = 44 vs >= 46!
        let A02 := (ctx.A c).filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2
        obtain ⟨u0, hu0f⟩ := card_pos.mp (by dsimp only [A02]; omega : 0 < A02.card)
        have hu0A : u0 ∈ ctx.A c := (mem_filter.mp hu0f).1
        have hu0_4 : ctx.d4 u0 = 0 := (mem_filter.mp hu0f).2.1
        have hu0_3 : ctx.d3 u0 = 2 := (mem_filter.mp hu0f).2.2
        have hu0_2 : ctx.d2 u0 = 8 := by
          rcases ctx.types u0 (ctx.Asub c hu0A) with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h2⟩ <;> omega
        have hp0 := h10_02_prop u0 hu0A (by omega)
        -- Find hb ∈ Heavy.erase c with w hb <= 7
        have hex_hb : ∃ hb ∈ ctx.Heavy.erase c, ctx.w hb ≤ 7 := by
          by_contra hno; push Not at hno
          have hsub : ctx.Heavy ⊆ univ.filter fun x : Fin 6 => 8 ≤ ctx.w x := by
            rw [hHeavy_eq]; intro x hx; rcases mem_insert.mp hx with rfl | hx'
            · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            · rcases mem_insert.mp hx' with hxh1 | hx''
              · exact mem_filter.mpr ⟨mem_univ _, by subst hxh1; have := hno x hh1er; omega⟩
              · rw [mem_singleton.mp hx'']; exact mem_filter.mpr ⟨mem_univ _, by have := hno h2 hh2er; omega⟩
          have := (card_le_card hsub).trans ctx.cnt8; omega
        obtain ⟨hb, hhber, hwb7⟩ := hex_hb
        have hWb10 : 10 ≤ ctx.W hb := hW10.trans ((hp0.2.2.1 hb hhber).2.2.2 (by omega))
        have hLb3 : 3 ≤ (ctx.A hb).card := by dsimp only [W] at hWb10; omega
        have hdisj_b : Disjoint A02 (ctx.A hb) := disjoint_left.mpr fun u hu1 hu2 => by
          have huA := (mem_filter.mp hu1).1
          have hu2' : ctx.d2 u = 8 := by
            have ⟨a4, a3⟩ := (mem_filter.mp hu1).2
            rcases ctx.types u (ctx.Asub c huA) with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h2⟩ <;> omega
          exact (h10_02_prop u huA (by omega)).2.2.1 hb hhber |>.1 hu2
        have hA02_ge2 : 2 ≤ A02.card := h02_2
        have hP5 : ctx.P.card = 5 := by
          have hsub : A02 ∪ ctx.A hb ⊆ ctx.P := union_subset ((filter_subset _ _).trans (ctx.Asub c)) (ctx.Asub hb)
          have := card_le_card hsub; rw [card_union_of_disjoint hdisj_b] at this; omega
        have hA02_2 : A02.card = 2 := by
          have hsub : A02 ∪ ctx.A hb ⊆ ctx.P := union_subset ((filter_subset _ _).trans (ctx.Asub c)) (ctx.Asub hb)
          have := card_le_card hsub; rw [card_union_of_disjoint hdisj_b] at this; omega
        have hLb3_eq : (ctx.A hb).card = 3 := by
          have hsub : A02 ∪ ctx.A hb ⊆ ctx.P := union_subset ((filter_subset _ _).trans (ctx.Asub c)) (ctx.Asub hb)
          have := card_le_card hsub; rw [card_union_of_disjoint hdisj_b] at this; omega
        have hwb7_eq : ctx.w hb = 7 := by dsimp only [W] at hWb10; omega
        have hw0_2 : (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card = 2 := by
          have hge := card_le_card (show A02 ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0
            from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)
          have hle := ctx.w0_le2_of_Pge5 (by omega); omega
        -- Therefore A02 = P ∩ W0, so every v ∈ A hb = P \ A02 has d4 v = 1 (i.e. (1,0))!
        have hPeq : A02 ∪ ctx.A hb = ctx.P := eq_of_subset_of_card_le
          (union_subset ((filter_subset _ _).trans (ctx.Asub c)) (ctx.Asub hb))
          (by rw [card_union_of_disjoint hdisj_b]; omega)
        have hAb_10 : ∀ v ∈ ctx.A hb, ctx.d4 v = 1 := fun v hvb => by
          rcases ctx.types v (ctx.Asub hb hvb) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩
          · exfalso
            have hsub : insert v A02 ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h4⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)
            have hvnot : v ∉ A02 := disjoint_right.mp hdisj_b hvb
            have := card_le_card hsub; rw [card_insert_of_notMem hvnot] at this; omega
          · exfalso
            have hsub : insert v A02 ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h4⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)
            have hvnot : v ∉ A02 := disjoint_right.mp hdisj_b hvb
            have := card_le_card hsub; rw [card_insert_of_notMem hvnot] at this; omega
          · exact h4
          · exfalso
            have hsub : insert v A02 ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h4⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)
            have hvnot : v ∉ A02 := disjoint_right.mp hdisj_b hvb
            have := card_le_card hsub; rw [card_insert_of_notMem hvnot] at this; omega
        -- Every v ∈ P = A02 ∪ A hb is in A cL ∪ S cL for all cL ∈ Light!
        -- Two light colors have u0 ∈ S cL (so w cL = 3, a cL = 0, so ALL 3 vertices of A hb are in A cL -> W cL >= 6)
        -- Third light color has u0 ∉ S cL, so u0, u1 ∈ A cL (L cL >= 2, w cL >= 3 -> W cL >= 5)
        -- Heavy: W c >= 10, W hb >= 10, other heavy W >= 9 => sum W >= 29 + 6 + 6 + 5 = 46!
        -- Wait: compute exact sum W for P = (0,0,3,2): 20 + 12 + (3*9 + 2*8) - 30 - 1 = 44!
        have hsum_d2_eq : ∑ v ∈ ctx.P, ctx.d2 v = 43 := by
          rw [← hPeq, sum_union hdisj_b]
          have h1 : ∑ v ∈ A02, ctx.d2 v = 16 := by
            calc ∑ v ∈ A02, ctx.d2 v = ∑ _v ∈ A02, 8 := sum_congr rfl fun v hv => by
                  have ⟨h4, h3⟩ := (mem_filter.mp hv).2
                  rcases ctx.types v (ctx.Asub c (mem_filter.mp hv).1) with ⟨_, b, _⟩ | ⟨_, b, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h2⟩ <;> omega
              _ = 16 := by rw [sum_const, hA02_2]; rfl
          have h2 : ∑ v ∈ ctx.A hb, ctx.d2 v = 27 := by
            calc ∑ v ∈ ctx.A hb, ctx.d2 v = ∑ _v ∈ ctx.A hb, 9 := sum_congr rfl fun v hv => by
                  have h4 := hAb_10 v hv
                  rcases ctx.types v (ctx.Asub hb hv) with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, d2⟩ | ⟨a, _, _⟩ <;> omega
              _ = 27 := by rw [sum_const, hLb3_eq]; rfl
          omega
        have hsumW_44 : ∑ x : Fin 6, ctx.W x = 44 := by
          have hs := ctx.sumW_eq
          change ∑ x : Fin 6, ctx.W x = 20 + 3 * ctx.n3 + (∑ v ∈ ctx.P, ctx.d2 v) - 6 * ctx.P.card - 1 at hs
          omega
        -- Lower bound sum W >= 46!
        have hH_29 : 29 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
          have hWh_ge9 : ∀ h ∈ ctx.Heavy.erase c, 9 ≤ ctx.W h := fun h hh => by
            by_cases h8 : ctx.w h ≤ 8
            · have := (hp0.2.2.1 h hh).2.2.1 h8; omega
            · dsimp only [W]; omega
          rw [hsum_Heavy]
          have h1 := hWh_ge9 h1 hh1er; have h2 := hWh_ge9 h2 hh2er
          rcases mem_insert.mp (hHer_eq ▸ hhber) with rfl | h2'
          · omega
          · rw [mem_singleton.mp h2'] at hWb10; omega
        have hL_17 : 17 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
          let L3 := ctx.Light.filter fun cL => u0 ∈ ctx.S cL
          let Lother := ctx.Light \ L3
          have hL3_2 : L3.card = 2 := hp0.2.2.2.1 hu0_4
          have hLo_1 : Lother.card = 1 := by
            have := card_sdiff_add_card_eq_card (filter_subset (fun cL => u0 ∈ ctx.S cL) ctx.Light)
            dsimp only [Lother, L3] at *; omega
          have hW_L3 : ∀ cL ∈ L3, 6 ≤ ctx.W cL := fun cL hcLf => by
            have hcL : cL ∈ ctx.Light := (mem_filter.mp hcLf).1
            have hu0S : u0 ∈ ctx.S cL := (mem_filter.mp hcLf).2
            have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
            have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
            have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 hu0_4 h hu0S
            have hw3 : ctx.w cL = 3 := by omega
            have ha0 : ctx.a cL = 0 := by have := ctx.w_eq cL; omega
            have hsub : ctx.A hb ⊆ ctx.A cL := fun v hvb => by
              by_contra hvnA
              have hvnS : v ∉ ctx.S cL := fun hvS => by
                have h0 := ctx.S_inter_P10_le cL; rw [ha0] at h0
                have hpos : 1 ≤ ((ctx.P.filter fun x => ctx.d4 x = 1) ∩ ctx.S cL).card :=
                  card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨ctx.Asub hb hvb, hAb_10 v hvb⟩, hvS⟩⟩
                omega
              have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub hb hvb)).2
              have hsw := (ctx.swap_of_not_mem hvb hvnA hvnS (by omega)).2 (by omega)
              have hle9 := ctx.W_light_le9 cL hwL4; omega
            have := card_le_card hsub; dsimp only [W]; omega
          have hW_Lo : ∀ cL ∈ Lother, 5 ≤ ctx.W cL := fun cL hcLo => by
            have hcL : cL ∈ ctx.Light := (mem_sdiff.mp hcLo).1
            have hu0nS : u0 ∉ ctx.S cL := fun hm => (mem_sdiff.mp hcLo).2 (mem_filter.mpr ⟨hcL, hm⟩)
            -- Note: BOTH vertices of A02 must be in A cL (since A02 has size 2, or at least u0 ∈ A cL and another vertex!)
            -- Even simpler: every v ∈ A02 has v ∈ A cL ∨ v ∈ S cL; wait u0 ∉ S cL => u0 ∈ A cL;
            -- what about u1 ∈ A02 \ {u0}? If u1 ∈ S cL then w cL = 3 (b = 1) and u1 ∈ S cL gives 3 light colors with w = 3,
            -- so a cL = 0 for all 3 light colors -> ALL 3 vertices of A hb are in A cL -> L cL >= 3, W cL >= 6!
            by_cases hu1 : ∀ v ∈ A02, v ∈ ctx.A cL
            · have := card_le_card (show A02 ⊆ ctx.A cL from hu1); have := ctx.w_ge3 cL; dsimp only [W]; omega
            · push Not at hu1; obtain ⟨u1, hu1f, hu1nA⟩ := hu1
              have hu1S : u1 ∈ ctx.S cL := (hcov_light u1 (mem_filter.mp hu1f).1 cL hcL).resolve_left hu1nA
              have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
              have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
              have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 (mem_filter.mp hu1f).2.1 h hu1S
              have hw3 : ctx.w cL = 3 := by omega
              have ha0 : ctx.a cL = 0 := by have := ctx.w_eq cL; omega
              have hsub : ctx.A hb ⊆ ctx.A cL := fun v hvb => by
                by_contra hvnA
                have hvnS : v ∉ ctx.S cL := fun hvS => by
                  have h0 := ctx.S_inter_P10_le cL; rw [ha0] at h0
                  have hpos : 1 ≤ ((ctx.P.filter fun x => ctx.d4 x = 1) ∩ ctx.S cL).card :=
                    card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨ctx.Asub hb hvb, hAb_10 v hvb⟩, hvS⟩⟩
                  omega
                have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub hb hvb)).2
                have hsw := (ctx.swap_of_not_mem hvb hvnA hvnS (by omega)).2 (by omega)
                have hle9 := ctx.W_light_le9 cL hwL4; omega
              have := card_le_card hsub; dsimp only [W]; omega
          have hsp : L3 ∪ Lother = ctx.Light := union_sdiff_of_subset (filter_subset _ _)
          have hdj : Disjoint L3 Lother := disjoint_sdiff_self_right
          rw [← hsp, sum_union hdj]
          have h1 : 12 ≤ ∑ cL ∈ L3, ctx.W cL := by
            calc 12 = ∑ _cL ∈ L3, 6 := by rw [sum_const, hL3_2]; rfl
              _ ≤ ∑ cL ∈ L3, ctx.W cL := sum_le_sum hW_L3
          have h2 : 5 ≤ ∑ cL ∈ Lother, ctx.W cL := by
            calc 5 = ∑ _cL ∈ Lother, 5 := by rw [sum_const, hLo_1]; rfl
              _ ≤ ∑ cL ∈ Lother, ctx.W cL := sum_le_sum hW_Lo
          omega
        rw [← hu_HL, sum_union hdisj_HL] at hsumW_44; omega
      · -- At most 1 vertex of (0,2) in A c!
        have h02_le1 : ((ctx.A c).filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card ≤ 1 := by omega
        by_cases hLge3 : 3 ≤ (ctx.A c).card
        · -- If A c meets P10 ∪ P02, killed by hL3_10_02_contra!
          by_cases hmeet : ∃ u ∈ ctx.A c, ctx.d2 u ≤ 9
          · exact hL3_10_02_contra hLge3 hmeet
          · push Not at hmeet
            -- A c ⊆ P00 ∪ P01, so |A c| <= w0 <= 3 => |A c| = 3, w0 = 3 => |P| = 3 => A c = P!
            have hA0 : ∀ v ∈ ctx.A c, ctx.d4 v = 0 := fun v hv => by
              have h10 := hmeet v hv
              rcases ctx.types v (ctx.Asub c hv) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> first | exact h4 | omega
            have hw0_3 : 3 ≤ (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card := by
              have := card_le_card (show ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0
                from fun x hx => mem_filter.mpr ⟨mem_univ _, hA0 x hx⟩); omega
            have hP3 := ctx.P_le3_of_w0_ge3 hw0_3
            have hLc3 : (ctx.A c).card = 3 := by have := card_le_card (ctx.Asub c); omega
            have hAeqP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.Asub c) (by omega)
            -- Every v ∈ A c has score >= 2, and s ∈ A c has score >= 3!
            have hsc2 : ∀ v ∈ ctx.A c, 2 ≤ ctx.avail v c - ctx.pastA U c v := fun v hv => by
              have h10 := hmeet v hv
              rcases ctx.types v (ctx.Asub c hv) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · have := (hsc_lb v hv).1 ⟨h4, h3⟩; omega
              · exact (hsc_lb v hv).2.1 ⟨h4, h3⟩ |>.1 hw8
              · omega
              · omega
            have hs_sc3 : 3 ≤ ctx.avail ctx.s c - ctx.pastA U c ctx.s := by
              have hsA : ctx.s ∈ ctx.A c := hAeqP.symm ▸ ctx.hsP
              have h10 := hmeet ctx.s hsA
              rcases ctx.types ctx.s ctx.hsP with ⟨h4, h3, _⟩ | ⟨h4, h3, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · have := (hsc_lb ctx.s hsA).1 ⟨h4, h3⟩; omega
              · have hls := hlight_sum ctx.s hsA
                have hpf := ctx.pastA_add_futU hcU hsA
                have hnv : ctx.need ctx.s = 3 := by dsimp only [need]; rw [if_pos ctx.hsP, if_pos rfl]; omega
                have hinS := hlight_inS_le ctx.s
                have hp0 : ctx.pastA U c ctx.s = 0 := by omega
                have hSLne : (ctx.Light.filter fun cL => ctx.s ∈ ctx.S cL).Nonempty := by
                  apply card_pos.mp; omega
                obtain ⟨cL, hcLf⟩ := hSLne
                obtain ⟨hcL, hsSL⟩ := mem_filter.mp hcLf
                have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
                have hwL3 : 3 ≤ ctx.w cL := ctx.w_ge3 cL
                have hne4 : ctx.w cL ≠ 4 := fun h => ctx.not_mem_S_of_d4_zero_w4 h4 h hsSL
                have hb := ctx.bonus_eq1_of_w2min c hsSL hwL4 (Or.inl (by omega))
                have hav_b := avail_ge_with_bonus ctx.L ctx.hlin ctx.s (ctx.S c) (ctx.Aval c ctx.s hsA).1 (ctx.Aval c ctx.s hsA).2
                change ctx.d2 ctx.s - ctx.w c + ctx.bonus ctx.s c ≤ ctx.avail ctx.s c at hav_b
                omega
              · omega
              · omega
            apply hfail; intro k
            by_cases hk2 : k < 2
            · have hempty : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ k) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro v hv
                have h1 := hsc2 v (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2; omega
              rw [hempty, card_empty]; omega
            · by_cases hk3 : k = 2
              · subst hk3
                have hsub : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 2) ⊆ (ctx.A c).erase ctx.s := fun v hv =>
                  mem_erase.mpr ⟨fun hvs => by subst hvs; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have := card_le_card hsub; rw [card_erase_of_mem (hAeqP.symm ▸ ctx.hsP)] at this; omega
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
        · -- L c = 2, at most 1 vertex of (0,2) (score >= 1), other has score >= 2 => CanLast holds!
          have hLc2 : (ctx.A c).card = 2 := by dsimp only [W] at hW10; omega
          apply hfail; intro k
          by_cases hk0 : k = 0
          · subst hk0
            have hempty : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 0) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro v hv
              have hvA := (mem_filter.mp hv).1; have h0 := (mem_filter.mp hv).2
              rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩
              · have := (hsc_lb v hvA).1 ⟨h4, h3⟩; omega
              · have := (hsc_lb v hvA).2.1 ⟨h4, h3⟩ |>.1 hw8; omega
              · have := (hsc_lb v hvA).2.2.1 ⟨h4, h3⟩ |>.1 hw8; omega
              · have := (hsc_lb v hvA).2.2.2 ⟨h4, h3⟩ |>.1 hw8; omega
            rw [hempty, card_empty]
          · by_cases hk1 : k = 1
            · subst hk1
              have hsub : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 1) ⊆
                  (ctx.A c).filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2 := fun v hv => by
                have hvA := (mem_filter.mp hv).1; have h1 := (mem_filter.mp hv).2
                rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩
                · have := (hsc_lb v hvA).1 ⟨h4, h3⟩; omega
                · have := (hsc_lb v hvA).2.1 ⟨h4, h3⟩ |>.1 hw8; omega
                · have := (hsc_lb v hvA).2.2.1 ⟨h4, h3⟩ |>.1 hw8; omega
                · exact mem_filter.mpr ⟨hvA, h4, h3⟩
              exact (card_le_card hsub).trans h02_le1
            · exact (card_le_card (filter_subset _ _)).trans (by omega)
    · -- w c ∈ {6, 7}
      by_cases hw7 : ctx.w c = 7
      · -- w c = 7, L c >= 3: every v ∈ A c has score >= 2, and (0,0)/(0,1) have score >= 3!
        have hLc_ge3 : 3 ≤ (ctx.A c).card := by dsimp only [W] at hW10; omega
        by_cases hLge4 : 4 ≤ (ctx.A c).card
        · -- L c >= 4 (W c >= 11): A c meets P10 ∪ P02 (since w0 <= 3), and sum (W + |P ∩ S|) >= 54 > 53!
          have hmeet : ∃ u ∈ ctx.A c, ctx.d2 u ≤ 9 := by
            by_contra hno; push Not at hno
            have hsub : ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 := fun x hx => by
              have h10 := hno x hx
              rcases ctx.types x (ctx.Asub c hx) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> first | exact mem_filter.mpr ⟨mem_univ _, h4⟩ | omega
            have := (card_le_card hsub).trans ctx.w0_le_three; omega
          obtain ⟨u, huA, hu9⟩ := hmeet
          have hp := h10_02_prop u huA hu9
          have hW11 : 11 ≤ ctx.W c := by dsimp only [W]; omega
          -- Cannot have all 3 light colors w = 3 (else sum_Light a = 0 -> A c ∩ P10 = ∅ -> L c <= w0 <= 3)!
          have hsumL_w10 : 10 ≤ ∑ cL ∈ ctx.Light, ctx.w cL := by
            by_contra hlt
            have hall3 : ∀ cL ∈ ctx.Light, ctx.w cL = 3 := fun cL hcL => by
              by_contra hne
              have h4 : 4 ≤ ctx.w cL := by have := ctx.w_ge3 cL; omega
              have hsum : 10 ≤ ∑ x ∈ ctx.Light, ctx.w x := by
                rw [← insert_erase hcL, sum_insert (notMem_erase cL _)]
                have hrest : 6 ≤ ∑ x ∈ ctx.Light.erase cL, ctx.w x := by
                  calc 6 = ∑ _x ∈ ctx.Light.erase cL, 3 := by rw [sum_const, card_erase_of_mem hcL, hd_eq3]; rfl
                    _ ≤ ∑ x ∈ ctx.Light.erase cL, ctx.w x := sum_le_sum fun x _ => ctx.w_ge3 x
                omega
              omega
            -- Every v ∈ A c has d4 v = 0 (since if d4 v = 1, h10_02_prop gives some cL ∈ Light with v ∈ S cL, impossible for w cL = 3!)
            have hall0 : ∀ v ∈ ctx.A c, ctx.d4 v = 0 := fun v hvA => by
              rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, h2⟩ | ⟨h4, _, _⟩
              · exact h4
              · exact h4
              · exfalso
                have hSL1 := (h10_02_prop v hvA (by omega)).2.2.2.2 h4
                obtain ⟨cL, hcLf⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v ∈ ctx.S cL).card)
                have hw3 := hall3 cL (mem_filter.mp hcLf).1
                have ha0 : ctx.a cL = 0 := by have := ctx.w_eq cL; omega
                have h0 := ctx.S_inter_P10_le cL; rw [ha0] at h0
                have hpos : 1 ≤ ((ctx.P.filter fun x => ctx.d4 x = 1) ∩ ctx.S cL).card :=
                  card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨ctx.Asub c hvA, h4⟩, (mem_filter.mp hcLf).2⟩⟩
                omega
              · exact h4
            have := (card_le_card (show ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0
              from fun x hx => mem_filter.mpr ⟨mem_univ _, hall0 x hx⟩)).trans ctx.w0_le_three
            omega
          -- Heavy sum >= 31!
          have hH31 : 31 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
            have hsum_w := ctx.sum_w_eq
            rw [← hu_HL, sum_union hdisj_HL, hsum_Heavy] at hsum_w
            have hWh : ∀ h ∈ ctx.Heavy.erase c, (ctx.w h = 6 → 11 ≤ ctx.W h) ∧
                (7 ≤ ctx.w h → ctx.w h ≤ 8 → 10 ≤ ctx.W h) ∧ (9 ≤ ctx.w h → ctx.w h ≤ ctx.W h) := fun h hh =>
              ⟨fun h6 => hW11.trans ((hp.2.2.1 h hh).2.2.2 (by omega)),
               fun _ h8 => by have := (hp.2.2.1 h hh).2.2.1 h8; omega,
               fun _ => by dsimp only [W]; omega⟩
            have h1p := hWh h1 hh1er; have h2p := hWh h2 hh2er
            have hw1_6 : 6 ≤ ctx.w h1 := (mem_filter.mp (mem_of_mem_erase hh1er)).2
            have hw2_6 : 6 ≤ ctx.w h2 := (mem_filter.mp (mem_of_mem_erase hh2er)).2
            rw [hsum_Heavy]; omega
          -- If L c = 5: sum (W + |P ∩ S|) >= 31 + 10 + 15 = 56 > 53!
          -- If L c = 4 and |P| = 4: |P| = 4 -> sum (W + d4 + d3) <= 50 < 53!
          -- If L c = 4 and |P| = 5: z ∈ P \ A c contributes >= 1 to Light => sum >= 31 + 10 + 13 = 54 > 53!
          by_cases hL5 : 5 ≤ (ctx.A c).card
          · have hsumL : 25 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
              have h1 : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                  (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
              have h2 : 15 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                calc 15 = ∑ _cL ∈ ctx.Light, 5 := by rw [sum_const, hd_eq3]; rfl
                  _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum fun cL hcL =>
                    hL5.trans (hlight_cov_card cL hcL)
              omega
            rw [← hu_HL, sum_union hdisj_HL] at hsum_all_le53
            have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
              sum_le_sum fun _ _ => Nat.le_add_right _ _
            omega
          · have hLc4 : (ctx.A c).card = 4 := by omega
            by_cases hP4 : ctx.P.card = 4
            · -- Direct upper bound: |P| = 4, n3 = 4 => sum (W + d4 + d3) <= 50!
              have hsum50 : ∑ x : Fin 6, (ctx.W x + (ctx.P ∩ ctx.S x).card) ≤ 51 := by
                rw [sum_add_distrib, ctx.sum_inS_eq]
                have hs := ctx.sumW_eq
                change ∑ x : Fin 6, ctx.W x = 20 + 3 * ctx.n3 + (∑ v ∈ ctx.P, ctx.d2 v) - 6 * ctx.P.card - 1 at hs
                have hsum_d234 : ∑ v ∈ ctx.P, (ctx.d2 v + (ctx.d4 v + ctx.d3 v)) ≤ 44 := by
                  have hpt : ∀ v ∈ ctx.P, ctx.d2 v + (ctx.d4 v + ctx.d3 v) ≤
                      10 + (if ctx.d4 v = 0 ∧ ctx.d3 v = 0 then 2 else 0) +
                      (if ctx.d4 v = 0 ∧ ctx.d3 v = 1 then 1 else 0) := fun v hv => by
                    rcases ctx.types v hv with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> simp [h4, h3, h2]
                  calc ∑ v ∈ ctx.P, (ctx.d2 v + (ctx.d4 v + ctx.d3 v))
                      ≤ ∑ v ∈ ctx.P, (10 + (if ctx.d4 v = 0 ∧ ctx.d3 v = 0 then 2 else 0) +
                          (if ctx.d4 v = 0 ∧ ctx.d3 v = 1 then 1 else 0)) := sum_le_sum hpt
                    _ = 40 + 2 * (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card +
                          (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 1).card := by
                          rw [sum_add_distrib, sum_add_distrib, sum_const, hP4, smul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
                          omega
                    _ ≤ 44 := by
                          have hc00 : (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card ≤ 1 :=
                            (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩).trans ctx.c00_le1
                          have hc001 : (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card +
                              (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 1).card ≤ 3 := by
                            have hd : Disjoint (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0)
                                (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 1) :=
                              disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
                            have hsu : (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0) ∪
                                (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 1) ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0 :=
                              union_subset (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩)
                                (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩)
                            have := (card_le_card hsu).trans ctx.w0_le_three
                            rw [card_union_of_disjoint hd] at this; exact this
                          omega
                rw [sum_add_distrib] at hsum_d234; omega
              have hsumL : 22 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
                have h1 : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                    (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                  rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
                have h2 : 12 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                  calc 12 = ∑ _cL ∈ ctx.Light, 4 := by rw [sum_const, hd_eq3]; rfl
                    _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum fun cL hcL =>
                      hLc4.ge.trans (hlight_cov_card cL hcL)
                omega
              rw [← hu_HL, sum_union hdisj_HL] at hsum50
              have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
                sum_le_sum fun _ _ => Nat.le_add_right _ _
              omega
            · -- |P| = 5: sum <= 52, while Heavy >= 31, Light >= 10 + 12 = 22 => 31 + 22 = 53 > 52!
              have hP5 : ctx.P.card = 5 := by have := card_le_card (ctx.Asub c); omega
              have hsum52 := hsum_P5_le52 hP5
              have hsumL : 22 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
                have h1 : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                    (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                  rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
                have h2 : 12 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                  calc 12 = ∑ _cL ∈ ctx.Light, 4 := by rw [sum_const, hd_eq3]; rfl
                    _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum fun cL hcL =>
                      hLc4.ge.trans (hlight_cov_card cL hcL)
                omega
              rw [← hu_HL, sum_union hdisj_HL] at hsum52
              have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
                sum_le_sum fun _ _ => Nat.le_add_right _ _
              omega
        · -- L c = 3 (W c = 10): CanLast fails only if ALL 3 vertices of A c are in P10 ∪ P02!
          have hLc3 : (ctx.A c).card = 3 := by omega
          have hall_le9 : ∀ v ∈ ctx.A c, ctx.d2 v ≤ 9 := by
            by_contra hnot; push Not at hnot
            obtain ⟨v3, hv3A, hv3_10⟩ := hnot
            have hsc2 : ∀ v ∈ ctx.A c, 2 ≤ ctx.avail v c - ctx.pastA U c v := fun v hv => by
              rcases ctx.types v (ctx.Asub c hv) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩
              · have := (hsc_lb v hv).1 ⟨h4, h3⟩; omega
              · have := (hsc_lb v hv).2.1 ⟨h4, h3⟩ |>.2.1 hw7; omega
              · exact (hsc_lb v hv).2.2.1 ⟨h4, h3⟩ |>.2.1 hw7
              · exact (hsc_lb v hv).2.2.2 ⟨h4, h3⟩ |>.2.1 hw7
            have hsc3 : 3 ≤ ctx.avail v3 c - ctx.pastA U c v3 := by
              rcases ctx.types v3 (ctx.Asub c hv3A) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · have := (hsc_lb v3 hv3A).1 ⟨h4, h3⟩; omega
              · exact (hsc_lb v3 hv3A).2.1 ⟨h4, h3⟩ |>.2.1 hw7
              · omega
              · omega
            apply hfail; intro k
            by_cases hk2 : k < 2
            · have hempty : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ k) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro v hv
                have h1 := hsc2 v (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2; omega
              rw [hempty, card_empty]; omega
            · by_cases hk3 : k = 2
              · subst hk3
                have hsub : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 2) ⊆ (ctx.A c).erase v3 := fun v hv =>
                  mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                have := card_le_card hsub; rw [card_erase_of_mem hv3A] at this; omega
              · exact (card_le_card (filter_subset _ _)).trans (by omega)
          -- All 3 vertices of A c are in P10 ∪ P02 => disjoint from A h1, A h2 => L h1, L h2 <= |P| - 3 <= 2!
          obtain ⟨u0, hu0A⟩ := card_pos.mp (by omega : 0 < (ctx.A c).card)
          have hp0 := h10_02_prop u0 hu0A (hall_le9 u0 hu0A)
          have hdisj_h : ∀ h ∈ ctx.Heavy.erase c, Disjoint (ctx.A c) (ctx.A h) := fun h hh =>
            disjoint_left.mpr fun u hu1 hu2 => (h10_02_prop u hu1 (hall_le9 u hu1)).2.2.1 h hh |>.1 hu2
          have hLh_le : ∀ h ∈ ctx.Heavy.erase c, (ctx.A h).card + 3 ≤ ctx.P.card := fun h hh => by
            have := card_le_card (union_subset (ctx.Asub c) (ctx.Asub h))
            rw [card_union_of_disjoint (hdisj_h h hh)] at this; omega
          have hWh_ge9 : ∀ h ∈ ctx.Heavy.erase c, 9 ≤ ctx.W h ∧ 7 ≤ ctx.w h := fun h hh => by
            have hLle2 : (ctx.A h).card ≤ 2 := by have := hLh_le h hh; omega
            by_cases h8 : ctx.w h ≤ 8
            · have h9 := (hp0.2.2.1 h hh).2.2.1 h8
              refine ⟨by omega, ?_⟩
              by_contra hlt
              have h10 := (hp0.2.2.1 h hh).2.2.2 (by omega)
              dsimp only [W] at h10; omega
            · exact ⟨by dsimp only [W]; omega, by omega⟩
          -- Cannot have ∑_Light w = 9 (else all 3 light have w = 3 -> A c ⊆ P02 -> w0 >= 3 -> |P| = 3 -> L h1 = L h2 = 0 -> w h1, w h2 >= 9, impossible!)
          have hsumL_w10 : 10 ≤ ∑ cL ∈ ctx.Light, ctx.w cL := by
            by_contra hlt
            have hall3 : ∀ cL ∈ ctx.Light, ctx.w cL = 3 := fun cL hcL => by
              by_contra hne
              have h4 : 4 ≤ ctx.w cL := by have := ctx.w_ge3 cL; omega
              have hsum : 10 ≤ ∑ x ∈ ctx.Light, ctx.w x := by
                rw [← insert_erase hcL, sum_insert (notMem_erase cL _)]
                have hrest : 6 ≤ ∑ x ∈ ctx.Light.erase cL, ctx.w x := by
                  calc 6 = ∑ _x ∈ ctx.Light.erase cL, 3 := by rw [sum_const, card_erase_of_mem hcL, hd_eq3]; rfl
                    _ ≤ ∑ x ∈ ctx.Light.erase cL, ctx.w x := sum_le_sum fun x _ => ctx.w_ge3 x
                omega
              omega
            have hall0 : ∀ v ∈ ctx.A c, ctx.d4 v = 0 := fun v hvA => by
              rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, h2⟩ | ⟨h4, _, _⟩
              · exact h4
              · exact h4
              · exfalso
                have hSL1 := (h10_02_prop v hvA (by omega)).2.2.2.2 h4
                obtain ⟨cL, hcLf⟩ := card_pos.mp (by omega : 0 < (ctx.Light.filter fun cL => v ∈ ctx.S cL).card)
                have hw3 := hall3 cL (mem_filter.mp hcLf).1
                have ha0 : ctx.a cL = 0 := by have := ctx.w_eq cL; omega
                have h0 := ctx.S_inter_P10_le cL; rw [ha0] at h0
                have hpos : 1 ≤ ((ctx.P.filter fun x => ctx.d4 x = 1) ∩ ctx.S cL).card :=
                  card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨ctx.Asub c hvA, h4⟩, (mem_filter.mp hcLf).2⟩⟩
                omega
              · exact h4
            have hw0_3 : 3 ≤ (univ.filter fun x : Fin 13 => ctx.d4 x = 0).card := by
              have := card_le_card (show ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0
                from fun x hx => mem_filter.mpr ⟨mem_univ _, hall0 x hx⟩); omega
            have hP3 := ctx.P_le3_of_w0_ge3 hw0_3
            have hL1_0 : (ctx.A h1).card = 0 := by have := hLh_le h1 hh1er; omega
            have hL2_0 : (ctx.A h2).card = 0 := by have := hLh_le h2 hh2er; omega
            have hw1_9 : 9 ≤ ctx.w h1 := by have := (hWh_ge9 h1 hh1er).1; dsimp only [W] at this; omega
            have hw2_9 : 9 ≤ ctx.w h2 := by have := (hWh_ge9 h2 hh2er).1; dsimp only [W] at this; omega
            have hsub : ({h1, h2} : Finset (Fin 6)) ⊆ univ.filter fun x : Fin 6 => 9 ≤ ctx.w x :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, hw1_9⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hw2_9⟩))
            have := (card_le_card hsub).trans ctx.cnt9; rw [card_pair hne12] at this; omega
          -- Since sum_Light w >= 10, w h1 + w h2 <= 32 - 7 - 10 = 15, so some hb ∈ {h1, h2} has w hb = 7!
          -- Then L hb = 2 (since W hb >= 9 and L hb <= 2), |P| = 5, A c ∪ A hb = P!
          have hex_hb7 : ∃ hb ∈ ctx.Heavy.erase c, ctx.w hb = 7 := by
            have hsw := ctx.sum_w_eq; rw [← hu_HL, sum_union hdisj_HL, hsum_Heavy] at hsw
            have h17 := (hWh_ge9 h1 hh1er).2; have h27 := (hWh_ge9 h2 hh2er).2
            by_cases h1eq : ctx.w h1 = 7
            · exact ⟨h1, hh1er, h1eq⟩
            · exact ⟨h2, hh2er, by omega⟩
          obtain ⟨hb, hhber, hwb7⟩ := hex_hb7
          have hWb9 := (hWh_ge9 hb hhber).1
          have hLb2 : (ctx.A hb).card = 2 := by have := hLh_le hb hhber; dsimp only [W] at hWb9; omega
          have hP5 : ctx.P.card = 5 := by have := hLh_le hb hhber; omega
          have hPeq : ctx.A c ∪ ctx.A hb = ctx.P := eq_of_subset_of_card_le
            (union_subset (ctx.Asub c) (ctx.Asub hb))
            (by rw [card_union_of_disjoint (hdisj_h hb hhber)]; omega)
          -- Every v ∈ P = A c ∪ A hb is in A cL ∪ S cL for every cL ∈ Light (since W c >= 10 and W hb >= 9 with |P| = 5)!
          have hL5_all : ∀ cL ∈ ctx.Light, 5 ≤ (ctx.A cL).card + (ctx.P ∩ ctx.S cL).card := fun cL hcL => by
            have hsub : ctx.P ⊆ ctx.A cL ∪ (ctx.P ∩ ctx.S cL) := fun v hv => by
              rw [← hPeq] at hv; rcases mem_union.mp hv with hvc | hvb
              · rcases hcov_light v hvc cL hcL with hA | hS
                · exact mem_union_left _ hA
                · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub c hvc, hS⟩)
              · by_cases hA : v ∈ ctx.A cL
                · exact mem_union_left _ hA
                · by_cases hS : v ∈ ctx.S cL
                  · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub hb hvb, hS⟩)
                  · exfalso
                    have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
                    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub hb hvb)).2
                    have hsw := (ctx.swap_of_not_mem hvb hA hS (by omega)).2 (by omega)
                    have hL5L : 5 ≤ (ctx.A cL).card := by dsimp only [W] at hsw; omega
                    have hsubP : insert v (ctx.A cL) ⊆ ctx.P := insert_subset (ctx.Asub hb hvb) (ctx.Asub cL)
                    have := card_le_card hsubP; rw [card_insert_of_notMem hA] at this; omega
            have := (card_le_card hsub).trans (card_union_le _ _); omega
          -- Sum (W + |P ∩ S|) >= 28 + 10 + 15 = 53 > 52!
          have hH28 : 28 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
            rw [hsum_Heavy]; have := (hWh_ge9 h1 hh1er).1; have := (hWh_ge9 h2 hh2er).1; omega
          have hL25 : 25 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
            have h1 : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
              rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
            have h2 : 15 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
              calc 15 = ∑ _cL ∈ ctx.Light, 5 := by rw [sum_const, hd_eq3]; rfl
                _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum hL5_all
            omega
          have h52 := hsum_P5_le52 hP5
          rw [← hu_HL, sum_union hdisj_HL] at h52
          have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
            sum_le_sum fun _ _ => Nat.le_add_right _ _
          omega
      · -- w c = 6, L c ∈ {4, 5}, a c = 0, b c = 2
        have hwc6_eq : ctx.w c = 6 := by omega
        have hLc_ge4 : 4 ≤ (ctx.A c).card := by dsimp only [W] at hW10; omega
        have ha0 : ctx.a c = 0 := by have := ctx.w_eq c; omega
        -- Since a c = 0 and a h1, a h2 <= 2, sum_Light a >= 1 => sum_Light w >= 10!
        have hsumL_w10 : 10 ≤ ∑ cL ∈ ctx.Light, ctx.w cL := by
          have hsum_a := ctx.hsum_a; rw [← hu_HL, sum_union hdisj_HL, hsum_Heavy] at hsum_a
          have hLa1 : 1 ≤ ∑ cL ∈ ctx.Light, ctx.a cL := by have := ctx.ha_le2 h1; have := ctx.ha_le2 h2; omega
          have hge : ∑ cL ∈ ctx.Light, (3 + ctx.a cL) ≤ ∑ cL ∈ ctx.Light, ctx.w cL := sum_le_sum fun cL hcL => by
            have := ctx.w_eq cL; have := ctx.w_ge3 cL; omega
          rw [sum_add_distrib, sum_const, hd_eq3, smul_eq_mul] at hge; omega
        have hmeet : ∃ u ∈ ctx.A c, ctx.d2 u ≤ 9 := by
          by_contra hno; push Not at hno
          have hsub : ctx.A c ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 := fun x hx => by
            have h10 := hno x hx
            rcases ctx.types x (ctx.Asub c hx) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> first | exact mem_filter.mpr ⟨mem_univ _, h4⟩ | omega
          have := (card_le_card hsub).trans ctx.w0_le_three; omega
        obtain ⟨u0, hu0A, hu09⟩ := hmeet
        have hp0 := h10_02_prop u0 hu0A hu09
        by_cases hL5 : 5 ≤ (ctx.A c).card
        · -- L c = 5 (W c = 11, |P| = 5): Heavy >= 11 + 9 + 9 = 29, Light >= 10 + 15 = 25 => 54 > 52!
          have hP5 : ctx.P.card = 5 := by have := card_le_card (ctx.Asub c); omega
          have hW11 : 11 ≤ ctx.W c := by dsimp only [W]; omega
          have hWh9 : ∀ h ∈ ctx.Heavy.erase c, 9 ≤ ctx.W h := fun h hh => by
            by_cases h8 : ctx.w h ≤ 8
            · have := (hp0.2.2.1 h hh).2.2.1 h8; omega
            · dsimp only [W]; omega
          have hH29 : 29 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
            rw [hsum_Heavy]; have := hWh9 h1 hh1er; have := hWh9 h2 hh2er; omega
          have hL25 : 25 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
            have h1 : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
              rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
            have h2 : 15 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
              calc 15 = ∑ _cL ∈ ctx.Light, 5 := by rw [sum_const, hd_eq3]; rfl
                _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum fun cL hcL =>
                  hL5.trans (hlight_cov_card cL hcL)
            omega
          have h52 := hsum_P5_le52 hP5
          rw [← hu_HL, sum_union hdisj_HL] at h52
          have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
            sum_le_sum fun _ _ => Nat.le_add_right _ _
          omega
        · -- L c = 4 (W c = 10): score >= 2 on all, >= 3 on (0,0),(0,1),(1,0), >= 5 on (0,0), >= 4 on s=(0,1)!
          have hLc4 : (ctx.A c).card = 4 := by omega
          -- No v ∈ A c can have score >= 4 (else CanLast holds since <= 2 vertices of (0,2), rest >= 3)!
          have hno_sc4 : ∀ v ∈ ctx.A c, ctx.avail v c - ctx.pastA U c v ≤ 3 := by
            intro v4 hv4A; by_contra hge4
            have hsc2 : ∀ v ∈ ctx.A c, 2 ≤ ctx.avail v c - ctx.pastA U c v := fun v hv => by
              rcases ctx.types v (ctx.Asub c hv) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩
              · have := (hsc_lb v hv).1 ⟨h4, h3⟩; omega
              · have := (hsc_lb v hv).2.1 ⟨h4, h3⟩ |>.2.2 hwc6_eq |>.1; omega
              · have := (hsc_lb v hv).2.2.1 ⟨h4, h3⟩ |>.2.2 hwc6_eq; omega
              · exact (hsc_lb v hv).2.2.2 ⟨h4, h3⟩ |>.2.2 hwc6_eq
            have h02_le2 : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 2).card ≤ 2 := by
              have hsub : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 2) ⊆
                  univ.filter fun v : Fin 13 => ctx.d4 v = 0 := fun v hv => by
                have hvA := (mem_filter.mp hv).1; have hle2 := (mem_filter.mp hv).2
                rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩
                · exact mem_filter.mpr ⟨mem_univ _, h4⟩
                · exact mem_filter.mpr ⟨mem_univ _, h4⟩
                · have := (hsc_lb v hvA).2.2.1 ⟨h4, h3⟩ |>.2.2 hwc6_eq; omega
                · exact mem_filter.mpr ⟨mem_univ _, h4⟩
              by_contra h3
              have hw0_3 : 3 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card :=
                (by omega : 3 ≤ _).trans (card_le_card hsub)
              have hP3 := ctx.P_le3_of_w0_ge3 hw0_3
              have := card_le_card (ctx.Asub c); omega
            apply hfail; intro k
            by_cases hk2 : k < 2
            · have hempty : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ k) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro v hv
                have h1 := hsc2 v (mem_filter.mp hv).1; have h2 := (mem_filter.mp hv).2; omega
              rw [hempty, card_empty]; omega
            · by_cases hk2e : k = 2
              · subst hk2e; exact h02_le2
              · by_cases hk3 : k = 3
                · subst hk3
                  have hsub : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 3) ⊆ (ctx.A c).erase v4 := fun v hv =>
                    mem_erase.mpr ⟨fun h => by subst h; have := (mem_filter.mp hv).2; omega, (mem_filter.mp hv).1⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hv4A] at this; omega
                · exact (card_le_card (filter_subset _ _)).trans (by omega)
          have hWh9 : ∀ h ∈ ctx.Heavy.erase c, 9 ≤ ctx.W h := fun h hh => by
            by_cases h8 : ctx.w h ≤ 8
            · have := (hp0.2.2.1 h hh).2.2.1 h8; omega
            · dsimp only [W]; omega
          have hH28 : 28 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
            rw [hsum_Heavy]; have := hWh9 h1 hh1er; have := hWh9 h2 hh2er; omega
          by_cases hP4 : ctx.P.card = 4
          · -- A c = P, s ∈ A c, so s cannot be (0,0) or (0,1) => ∀ v ∈ P, d2 v <= 9 => sum (W + d4 + d3) <= 47 < 50!
            have hAeqP : ctx.A c = ctx.P := eq_of_subset_of_card_le (ctx.Asub c) (by omega)
            have hs9 : ctx.d2 ctx.s ≤ 9 := by
              have hsA : ctx.s ∈ ctx.A c := hAeqP.symm ▸ ctx.hsP
              have hsc3 := hno_sc4 ctx.s hsA
              rcases ctx.types ctx.s ctx.hsP with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
              · have := (hsc_lb ctx.s hsA).1 ⟨h4, h3⟩; omega
              · have := (hsc_lb ctx.s hsA).2.1 ⟨h4, h3⟩ |>.2.2 hwc6_eq |>.2 rfl; omega
              · omega
              · omega
            have hsum47 : ∑ x : Fin 6, (ctx.W x + (ctx.P ∩ ctx.S x).card) ≤ 47 := by
              rw [sum_add_distrib, ctx.sum_inS_eq]
              have hs := ctx.sumW_eq
              change ∑ x : Fin 6, ctx.W x = 20 + 3 * ctx.n3 + (∑ v ∈ ctx.P, ctx.d2 v) - 6 * ctx.P.card - 1 at hs
              have hsum40 : ∑ v ∈ ctx.P, (ctx.d2 v + (ctx.d4 v + ctx.d3 v)) ≤ 40 := by
                calc ∑ v ∈ ctx.P, (ctx.d2 v + (ctx.d4 v + ctx.d3 v))
                    ≤ ∑ _v ∈ ctx.P, 10 := sum_le_sum fun v hv => by
                      have hsm := ctx.smax v hv
                      rcases ctx.types v hv with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> omega
                  _ = 40 := by rw [sum_const, hP4]; rfl
              rw [sum_add_distrib] at hsum40; omega
            have hL22 : 22 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
              have h1 : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                  (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
              have h2 : 12 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                calc 12 = ∑ _cL ∈ ctx.Light, 4 := by rw [sum_const, hd_eq3]; rfl
                  _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum fun cL hcL =>
                    hLc4.ge.trans (hlight_cov_card cL hcL)
              omega
            rw [← hu_HL, sum_union hdisj_HL] at hsum47
            have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
              sum_le_sum fun _ _ => Nat.le_add_right _ _
            omega
          · -- |P| = 5: P00 = 0 (h_n3_4_P5_no00), |P_{>=10}| <= 1 (h_n3_4_ge10), and s = (0,1) cannot be in A c!
            -- So ALL 4 vertices of A c have d2 <= 9!
            have hP5 : ctx.P.card = 5 := by have := card_le_card (ctx.Asub c); omega
            have hno00 := ctx.n3_4_P5_no00 hn3_eq4 hP5
            have hge10_le1 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card ≤ 1 := by
              by_contra h2; have := ctx.n3_4_ge10 hn3_eq4 (by omega); omega
            have hall_le9 : ∀ v ∈ ctx.A c, ctx.d2 v ≤ 9 := fun v hvA => by
              by_contra h10
              have hv10 : v ∈ ctx.P.filter fun x => 10 ≤ ctx.d2 x := mem_filter.mpr ⟨ctx.Asub c hvA, by omega⟩
              have hv01 : ctx.d4 v = 0 ∧ ctx.d3 v = 1 := by
                rcases ctx.types v (ctx.Asub c hvA) with ⟨h4, h3, _⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
                · exfalso; have hpos : 1 ≤ (ctx.P.filter fun x => ctx.d4 x = 0 ∧ ctx.d3 x = 0).card :=
                    card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c hvA, h4, h3⟩⟩; omega
                · exact ⟨h4, h3⟩
                · omega
                · omega
              -- Since |P_{>=10}| <= 1 and v has d2 = 10, v MUST be s!
              have hvs : v = ctx.s := by
                by_contra hne
                have hs10 : 10 ≤ ctx.d2 ctx.s := by
                  have := ctx.smax v (ctx.Asub c hvA); omega
                have hsub : ({v, ctx.s} : Block13) ⊆ ctx.P.filter fun x => 10 ≤ ctx.d2 x :=
                  insert_subset hv10 (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsP, hs10⟩))
                have := card_le_card hsub; rw [card_pair hne] at this; omega
              have hsc4 := (hsc_lb v hvA).2.1 hv01 |>.2.2 hwc6_eq |>.2 hvs
              have hsc3 := hno_sc4 v hvA; omega
            -- Hence A c (size 4) is disjoint from A h1 and A h2 => L h1 <= 1 and L h2 <= 1!
            have hdisj_h : ∀ h ∈ ctx.Heavy.erase c, Disjoint (ctx.A c) (ctx.A h) := fun h hh =>
              disjoint_left.mpr fun u hu1 hu2 => (h10_02_prop u hu1 (hall_le9 u hu1)).2.2.1 h hh |>.1 hu2
            have hLh1 : ∀ h ∈ ctx.Heavy.erase c, (ctx.A h).card ≤ 1 := fun h hh => by
              have := card_le_card (union_subset (ctx.Asub c) (ctx.Asub h))
              rw [card_union_of_disjoint (hdisj_h h hh)] at this; omega
            -- With W h >= 9 and L h <= 1, w h1 >= 8 and w h2 >= 8; with sum_Light w >= 10, w h1 = w h2 = 8, L h1 = L h2 = 1!
            have hsw := ctx.sum_w_eq; rw [← hu_HL, sum_union hdisj_HL, hsum_Heavy] at hsw
            have hw1_8 : ctx.w h1 = 8 := by
              have := hWh9 h1 hh1er; have := hWh9 h2 hh2er; have := hLh1 h1 hh1er; have := hLh1 h2 hh2er
              dsimp only [W] at *; omega
            have hL1_1 : (ctx.A h1).card = 1 := by
              have := hWh9 h1 hh1er; have := hLh1 h1 hh1er; dsimp only [W] at *; omega
            have hPeq : ctx.A c ∪ ctx.A h1 = ctx.P := eq_of_subset_of_card_le
              (union_subset (ctx.Asub c) (ctx.Asub h1))
              (by rw [card_union_of_disjoint (hdisj_h h1 hh1er)]; omega)
            -- Every v ∈ P = A c ∪ A h1 is in A cL ∪ S cL for all cL ∈ Light (W h1 = 9, |P| = 5)!
            have hL5_all : ∀ cL ∈ ctx.Light, 5 ≤ (ctx.A cL).card + (ctx.P ∩ ctx.S cL).card := fun cL hcL => by
              have hsub : ctx.P ⊆ ctx.A cL ∪ (ctx.P ∩ ctx.S cL) := fun v hv => by
                rw [← hPeq] at hv; rcases mem_union.mp hv with hvc | hvh
                · rcases hcov_light v hvc cL hcL with hA | hS
                  · exact mem_union_left _ hA
                  · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub c hvc, hS⟩)
                · by_cases hA : v ∈ ctx.A cL
                  · exact mem_union_left _ hA
                  · by_cases hS : v ∈ ctx.S cL
                    · exact mem_union_right _ (mem_inter.mpr ⟨ctx.Asub h1 hvh, hS⟩)
                    · exfalso
                      have hwL4 : ctx.w cL ≤ 4 := (mem_filter.mp hcL).2
                      have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub h1 hvh)).2
                      have hsw1 := (ctx.swap_of_not_mem hvh hA hS (by omega)).2 (by omega)
                      have hW1_9 := hWh9 h1 hh1er
                      have hL5L : 5 ≤ (ctx.A cL).card := by dsimp only [W] at hsw1 hW1_9; omega
                      have hsubP : insert v (ctx.A cL) ⊆ ctx.P := insert_subset (ctx.Asub h1 hvh) (ctx.Asub cL)
                      have := card_le_card hsubP; rw [card_insert_of_notMem hA] at this; omega
              have := (card_le_card hsub).trans (card_union_le _ _); omega
            have hL25 : 25 ≤ ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) := by
              have h1' : ∑ cL ∈ ctx.Light, (ctx.W cL + (ctx.P ∩ ctx.S cL).card) =
                  (∑ cL ∈ ctx.Light, ctx.w cL) + ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                rw [← sum_add_distrib]; refine sum_congr rfl fun cL _ => by dsimp only [W]; omega
              have h2' : 15 ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := by
                calc 15 = ∑ _cL ∈ ctx.Light, 5 := by rw [sum_const, hd_eq3]; rfl
                  _ ≤ ∑ cL ∈ ctx.Light, ((ctx.A cL).card + (ctx.P ∩ ctx.S cL).card) := sum_le_sum hL5_all
              omega
            have h52 := hsum_P5_le52 hP5
            rw [← hu_HL, sum_union hdisj_HL] at h52
            have hH_le : ∑ x ∈ ctx.Heavy, ctx.W x ≤ ∑ x ∈ ctx.Heavy, (ctx.W x + (ctx.P ∩ ctx.S x).card) :=
              sum_le_sum fun _ _ => Nat.le_add_right _ _
            omega

/-- Stage 1: in descending-`w` order on `ctx.Heavy`, every heavy color satisfies `CanLast`. -/
private lemma heavy_staircase (ctx : Ctx) {U : Finset (Fin 6)} {c : Fin 6}
    (hUsub : U ⊆ ctx.Heavy) (hcU : c ∈ U)
    (hdesc : ∀ c' ∈ U.erase c, ctx.w c ≤ ctx.w c') : ctx.CanLast U c := by
  by_contra hfail
  -- First rule out w c >= 9: L c <= 1 and U ⊆ {c' : 9 ≤ w c'} (card <= 1) => pastA = 0, avail >= 1!
  by_cases hw9 : 9 ≤ ctx.w c
  · have hL1 : (ctx.A c).card ≤ 1 := ctx.ge9_L_le1 c hw9
    have hUsub9 : U ⊆ univ.filter fun c' : Fin 6 => 9 ≤ ctx.w c' := fun c' hc' => by
      by_cases hcc : c' = c
      · subst hcc; exact mem_filter.mpr ⟨mem_univ _, by omega⟩
      · exact mem_filter.mpr ⟨mem_univ _, by have := hdesc c' (mem_erase.mpr ⟨hcc, hc'⟩); omega⟩
    have hU1 : U.card ≤ 1 := (card_le_card hUsub9).trans ctx.cnt9
    have her0 : (U.erase c).card = 0 := by rw [card_erase_of_mem hcU]; omega
    apply hfail; intro k
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : ((ctx.A c).filter fun v => ctx.avail v c - ctx.pastA U c v ≤ 0) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have hvA := (mem_filter.mp hv).1; have h0 := (mem_filter.mp hv).2
        have hp0 : ctx.pastA U c v = 0 := by
          have := card_le_card (filter_subset (fun c' => v ∈ ctx.A c') (U.erase c)); dsimp only [pastA]; omega
        have hav1 := (ctx.Aval c v hvA).2
        omega
      rw [hempty, card_empty]
    · exact (card_le_card (filter_subset _ _)).trans (by omega)
  · have hwc8 : ctx.w c ≤ 8 := by omega
    let gain := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
    have hst := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) gain
      (fun v hv => ctx.score_ge_gain hcU hv) hfail
    have hW8 : 8 ≤ ctx.W c := hst.2.1
    by_cases heq8 : ctx.W c = 8
    · exact ctx.heavy_W8_contra hUsub hcU hdesc hfail heq8
    · by_cases heq9 : ctx.W c = 9
      · exact ctx.heavy_W9_contra hUsub hcU hdesc hfail heq9 hwc8
      · exact ctx.heavy_W10_contra hUsub hcU hfail (by omega) hwc8

/-- Geometric contradiction from two distinct light `w = 4` colors with `bonus = 0` on `F`. -/
private lemma no_two_light_w4_bonus0_contra (ctx : Ctx) {c₁ c₂ : Fin 6}
    (hne : c₁ ≠ c₂) (hw1 : ctx.w c₁ = 4) (hw2 : ctx.w c₂ = 4)
    {F : Block13} (hF : ∀ v ∈ F, ctx.bonus v c₁ = 0 ∧ ctx.bonus v c₂ = 0)
    (hcase : 4 ≤ (F.filter fun v => ctx.d4 v = 1).card ∨
      (2 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ∧ 1 ≤ (F.filter fun v => ctx.d4 v = 1).card)) :
    False := by
  have hQ_of_w4 : ∀ c : Fin 6, ctx.w c = 4 → ∃ Q ∈ ctx.L, Q.card = 4 ∧ ctx.S c = Q ∧
      ∃ A : ↑ctx.L3, A.1 = Q ∧ ctx.c3 A = c := fun c hwc4 => by
    have h1 := ctx.hlight_one c (by dsimp only [w] at hwc4; omega)
    obtain ⟨A, hAeq⟩ := card_eq_one.mp h1
    have hAm : A ∈ ctx.L3.attach.filter fun X => ctx.c3 X = c := hAeq ▸ mem_singleton_self A
    have hSeq : ctx.S c = A.1 := by rw [ctx.hS_def c, hAeq, singleton_biUnion]
    have hALm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
    have hAL : A.1 ∈ ctx.L := (mem_filter.mp hALm).1
    have hA4 : A.1.card = 4 := by dsimp only [w] at hwc4; rw [← hSeq]; exact hwc4
    exact ⟨A.1, hAL, hA4, hSeq, A, rfl, (mem_filter.mp hAm).2⟩
  obtain ⟨Q₁, hQ₁L, hQ₁4, hSQ₁, A₁, hA₁eq, hA₁c⟩ := hQ_of_w4 c₁ hw1
  obtain ⟨Q₂, hQ₂L, hQ₂4, hSQ₂, A₂, hA₂eq, hA₂c⟩ := hQ_of_w4 c₂ hw2
  have hQne : Q₁ ≠ Q₂ := fun heq => by
    have hAeq : A₁ = A₂ := Subtype.ext (hA₁eq.trans (heq.trans hA₂eq.symm))
    exact hne (hA₁c.symm.trans ((congrArg ctx.c3 hAeq).trans hA₂c))
  have hQv_disj : ∀ v ∈ F, ctx.d4 v = 1 →
      ∃ Q ∈ ctx.L, Q.card = 4 ∧ v ∈ Q ∧ Disjoint Q₁ Q ∧ Disjoint Q₂ Q := fun v hvF hd4 => by
    obtain ⟨Q, hQf⟩ := card_pos.mp (by dsimp only [d4] at hd4; omega : 0 < (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card)
    obtain ⟨hQL, hQ4, hvQ⟩ := mem_filter.mp hQf
    have hd1 : Disjoint Q₁ Q := by
      rw [disjoint_comm]; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzQ, hz1⟩ := hnd
      have hb : ctx.bonus v c₁ = 1 := by
        dsimp only [bonus]; rw [if_pos ⟨Q, hQL, by omega, hvQ, ⟨z, mem_inter.mpr ⟨hzQ, hSQ₁.symm ▸ hz1⟩⟩⟩]
      have := (hF v hvF).1; omega
    have hd2 : Disjoint Q₂ Q := by
      rw [disjoint_comm]; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨z, hzQ, hz2⟩ := hnd
      have hb : ctx.bonus v c₂ = 1 := by
        dsimp only [bonus]; rw [if_pos ⟨Q, hQL, by omega, hvQ, ⟨z, mem_inter.mpr ⟨hzQ, hSQ₂.symm ▸ hz2⟩⟩⟩]
      have := (hF v hvF).2; omega
    exact ⟨Q, hQL, hQ4, hvQ, hd1, hd2⟩
  rcases hcase with h4 | ⟨hw0, h1⟩
  · let F1 := F.filter fun v => ctx.d4 v = 1
    obtain ⟨v₁, hv₁f⟩ := card_pos.mp (by dsimp only [F1]; omega : 0 < F1.card)
    obtain ⟨E₁, hE₁L, hE₁4, hv₁E₁, h11, h21⟩ := hQv_disj v₁ (mem_filter.mp hv₁f).1 (mem_filter.mp hv₁f).2
    have hE1_le3 : (F1 ∩ E₁).card ≤ 3 := by
      have hsub : F1 ∩ E₁ ⊆ E₁.filter fun v => (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1 := fun v hv =>
        mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
      exact (card_le_card hsub).trans (quad_w1_le_three ctx.L ctx.hsize ctx.hlin ctx.hcov ctx.hb4 ctx.hn4 ctx.hno3 E₁ hE₁L hE₁4)
    have hne2 : (F1 \ E₁).Nonempty := by
      apply card_pos.mp
      have := card_inter_add_card_sdiff F1 E₁
      change 4 ≤ F1.card at h4; omega
    obtain ⟨v₂, hv₂sd⟩ := hne2
    obtain ⟨hv₂f, hv₂nE1⟩ := mem_sdiff.mp hv₂sd
    obtain ⟨E₂, hE₂L, hE₂4, hv₂E₂, h12, h22⟩ := hQv_disj v₂ (mem_filter.mp hv₂f).1 (mem_filter.mp hv₂f).2
    have hEne : E₁ ≠ E₂ := fun heq => hv₂nE1 (heq ▸ hv₂E₂)
    exact no_two_disj_two_quads ctx.L ctx.hlin hQ₁L hQ₂L hE₁L hE₂L hQ₁4 hQ₂4 hE₁4 hE₂4 hQne hEne h11 h12 h21 h22
  · obtain ⟨v₁, hv₁f⟩ := card_pos.mp (by omega : 0 < (F.filter fun v => ctx.d4 v = 1).card)
    obtain ⟨E₁, hE₁L, hE₁4, _, h11, h21⟩ := hQv_disj v₁ (mem_filter.mp hv₁f).1 (mem_filter.mp hv₁f).2
    exact no_quad_disj_two_quads_of_w0_ge2 ctx.L ctx.hlin ctx.hn4 ctx.hno3 hw0 hQ₁L hQ₂L hE₁L hQ₁4 hQ₂4 hE₁4 hQne h11 h21

/-- Stage 2, Case 1: no stuck `U_L ⊆ Light` can contain a `w = 3, W = 8` color. -/
private lemma light_peel_W8_w3 (ctx : Ctx) {U_L : Finset (Fin 6)} {c₀ : Fin 6}
    (hULsub : U_L ⊆ ctx.Light) (hc₀ : c₀ ∈ U_L)
    (hall_stuck : ∀ c ∈ U_L, ¬ ctx.CanLast (ctx.Heavy ∪ U_L) c)
    (hw3 : ctx.w c₀ = 3) (hW8 : ctx.W c₀ = 8) : False := by
  let U := ctx.Heavy ∪ U_L
  let R_L := ctx.Light \ U_L
  have hc₀U : c₀ ∈ U := mem_union_right _ hc₀
  let gain := fun v => ctx.bonus v c₀ + ctx.futU U v + if v = ctx.s then 1 else 0
  have hst := stuck_char (ctx.A c₀) (ctx.w c₀) (fun v => ctx.avail v c₀ - ctx.pastA U c₀ v) gain
    (fun v hv => ctx.score_ge_gain hc₀U hv) (hall_stuck c₀ hc₀)
  have hgain0 : ∀ v ∈ ctx.A c₀, gain v = 0 := hst.2.2.1 hW8
  have hL5 : (ctx.A c₀).card = 5 := by dsimp only [W] at hW8; omega
  have hsnA : ctx.s ∉ ctx.A c₀ := fun hm => by
    have h0 := hgain0 ctx.s hm; dsimp only [gain] at h0; rw [if_pos rfl] at h0; omega
  have hP6 : 6 ≤ ctx.P.card := by
    have hsub : insert ctx.s (ctx.A c₀) ⊆ ctx.P := insert_subset ctx.hsP (ctx.Asub c₀)
    have := card_le_card hsub; rw [card_insert_of_notMem hsnA] at this; omega
  have hn3_le3 : ctx.n3 ≤ 3 := by have := ctx.Pcard_le; omega
  have hdisj_HL : Disjoint ctx.Heavy ctx.Light := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu_HL : ctx.Heavy ∪ ctx.Light = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases ctx.w_dichotomy x with hL | hH; exact Or.inr hL; exact Or.inl hH
  -- Show R_L = ∅!
  have hRL_empty : R_L = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro c' hc'R
    obtain ⟨hc'L, hc'nUL⟩ := mem_sdiff.mp hc'R
    have hc'nU : c' ∉ U := fun hm => by
      rcases mem_union.mp hm with hH | hUL
      · exact disjoint_left.mp hdisj_HL hH hc'L
      · exact hc'nUL hUL
    have hdisj_A : Disjoint (ctx.A c₀) (ctx.A c') := disjoint_left.mpr fun v hv0 hv' => by
      have h0 := hgain0 v hv0
      have hpos : 1 ≤ ctx.futU U v := card_pos.mpr ⟨c', mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc'nU⟩, hv'⟩⟩
      dsimp only [gain] at h0; omega
    have hw'4 : ctx.w c' ≤ 4 := (mem_filter.mp hc'L).2
    -- Since |A c0| = 5 > 4 >= |S c'|, pick v ∈ A c0 \ S c'!
    have hne : (ctx.A c₀ \ ctx.S c').Nonempty := by
      apply card_pos.mp; have := le_card_sdiff (ctx.S c') (ctx.A c₀); dsimp only [w] at hw'4; omega
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv0, hvnS'⟩ := mem_sdiff.mp hv
    have hvnA' : v ∉ ctx.A c' := disjoint_left.mp hdisj_A hv0
    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub c₀ hv0)).2
    have hW7 : 7 ≤ ctx.W c' := by have := (ctx.swap_of_not_mem hv0 hvnA' hvnS' (by omega)).1; omega
    have hL'3 : 3 ≤ (ctx.A c').card := by dsimp only [W] at hW7; omega
    have hP8 : 8 ≤ ctx.P.card := by
      have := card_le_card (union_subset (ctx.Asub c₀) (ctx.Asub c'))
      rw [card_union_of_disjoint hdisj_A] at this; omega
    have := ctx.Pcard_le; have := ctx.n3_rng; omega
  have hUL_eq : U_L = ctx.Light := by
    apply eq_of_subset_of_card_le hULsub
    have := card_sdiff_add_card_eq_card hULsub
    change R_L.card + U_L.card = ctx.Light.card at this; rw [hRL_empty, card_empty] at this; omega
  -- Every light color has W >= 8 (by stuck_char)
  have hL_ge8 : ∀ cL ∈ ctx.Light, 8 ≤ ctx.W cL := fun cL hcL => by
    have hcUL : cL ∈ U_L := hUL_eq.symm ▸ hcL
    let g := fun v => ctx.bonus v cL + ctx.futU U v + if v = ctx.s then 1 else 0
    exact (stuck_char (ctx.A cL) (ctx.w cL) (fun v => ctx.avail v cL - ctx.pastA U cL v) g
      (fun v hv => ctx.score_ge_gain (mem_union_right _ hcUL) hv) (hall_stuck cL hcUL)).2.1
  have hsumL_W : 8 * ctx.Light.card ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
    calc 8 * ctx.Light.card = ∑ _cL ∈ ctx.Light, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ cL ∈ ctx.Light, ctx.W cL := sum_le_sum hL_ge8
  -- ∑_Light w <= 4 * d - 1 (since c0 ∈ Light has w c0 = 3!)
  have hsumL_w : ∑ cL ∈ ctx.Light, ctx.w cL ≤ 4 * ctx.Light.card - 1 := by
    have hc₀L : c₀ ∈ ctx.Light := hULsub hc₀
    have hsplit : ∑ cL ∈ ctx.Light, ctx.w cL = ctx.w c₀ + ∑ cL ∈ ctx.Light.erase c₀, ctx.w cL :=
      (add_sum_erase ctx.Light ctx.w hc₀L).symm
    have hrest : ∑ cL ∈ ctx.Light.erase c₀, ctx.w cL ≤ 4 * (ctx.Light.card - 1) := by
      calc ∑ cL ∈ ctx.Light.erase c₀, ctx.w cL ≤ ∑ _cL ∈ ctx.Light.erase c₀, 4 :=
            sum_le_sum fun x hx => (mem_filter.mp (mem_of_mem_erase hx)).2
        _ = 4 * (ctx.Light.card - 1) := by rw [sum_const, card_erase_of_mem hc₀L, smul_eq_mul, mul_comm]
    have := ctx.light_ge3; omega
  have hsum_w := ctx.sum_w_eq; rw [← hu_HL, sum_union hdisj_HL] at hsum_w
  -- Split on n3 = 2 vs n3 = 3!
  by_cases hn3_2 : ctx.n3 = 2
  · have hf1 : ctx.Heavy.card = 1 := by have := ctx.heavy_pos; have := ctx.cnt_heavy; omega
    have hd5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
    have hsumH : 7 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
      have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
      omega
    have h46 := ctx.sumW_le46 hn3_2; rw [← hu_HL, sum_union hdisj_HL] at h46; omega
  · have hn3_3 : ctx.n3 = 3 := by have := ctx.n3_rng; omega
    have hP6_eq : ctx.P.card = 6 := by have := ctx.Pcard_le; omega
    have h46 := ctx.n3_3_P6 hn3_3 hP6_eq; rw [← hu_HL, sum_union hdisj_HL] at h46
    have hf_le2 : ctx.Heavy.card ≤ 2 := by have := ctx.cnt_heavy; omega
    by_cases hf1 : ctx.Heavy.card = 1
    · have hd5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
      have hsumH : 10 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
        have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
        omega
      omega
    · have hf2 : ctx.Heavy.card = 2 := by have := ctx.heavy_pos; omega
      have hd4 : ctx.Light.card = 4 := by have := ctx.light_add_heavy; omega
      -- If any light color has W >= 9, 33 + 14 = 47 > 46!
      -- If all light colors have W = 8, then s ∉ A cL for all light colors, so s ∈ A h for some h ∈ Heavy => sum_Heavy W >= 15 => 32 + 15 = 47 > 46!
      by_cases hex9 : ∃ cL ∈ ctx.Light, 9 ≤ ctx.W cL
      · obtain ⟨c1, hc1L, hW1_9⟩ := hex9
        have h33 : 33 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
          rw [← insert_erase hc1L, sum_insert (notMem_erase c1 _)]
          have hrest : 24 ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := by
            calc 24 = ∑ _cL ∈ ctx.Light.erase c1, 8 := by rw [sum_const, card_erase_of_mem hc1L, hd4]; rfl
              _ ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := sum_le_sum fun x hx => hL_ge8 x (mem_of_mem_erase hx)
          omega
        have h14 : 14 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
          have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
          omega
        omega
      · push Not at hex9
        have hs_notL : ∀ cL ∈ ctx.Light, ctx.s ∉ ctx.A cL := fun cL hcL hsA => by
          have hcUL : cL ∈ U_L := hUL_eq.symm ▸ hcL
          let g := fun v => ctx.bonus v cL + ctx.futU U v + if v = ctx.s then 1 else 0
          have hstL := stuck_char (ctx.A cL) (ctx.w cL) (fun v => ctx.avail v cL - ctx.pastA U cL v) g
            (fun v hv => ctx.score_ge_gain (mem_union_right _ hcUL) hv) (hall_stuck cL hcUL)
          have hW8L : ctx.W cL = 8 := by have := hL_ge8 cL hcL; have := hex9 cL hcL; omega
          have h0 := hstL.2.2.1 hW8L ctx.s hsA
          dsimp only [g] at h0; rw [if_pos rfl] at h0; omega
        -- Since need s >= 1, ∃ h ∈ Heavy, s ∈ A h => sum_Heavy L >= 1 => sum_Heavy W >= 15!
        have hs_deg : 1 ≤ (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card := by
          rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl]
          have hd8 : 8 ≤ ctx.d2 ctx.s := (mem_filter.mp ctx.hsP).2; omega
        obtain ⟨hs_c, hsc_f⟩ := card_pos.mp hs_deg
        have hsc_A : ctx.s ∈ ctx.A hs_c := (mem_filter.mp hsc_f).2
        have hsc_H : hs_c ∈ ctx.Heavy := by
          rcases ctx.w_dichotomy hs_c with hL | hH
          · exact absurd hsc_A (hs_notL hs_c (mem_filter.mpr ⟨mem_univ _, hL⟩))
          · exact mem_filter.mpr ⟨mem_univ _, hH⟩
        have h15 : 15 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
          have hsp : ∑ h ∈ ctx.Heavy, ctx.W h = (∑ h ∈ ctx.Heavy, ctx.w h) + ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
            rw [← sum_add_distrib]
          have hL1 : 1 ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
            have h1 : 1 ≤ (ctx.A hs_c).card := card_pos.mpr ⟨ctx.s, hsc_A⟩
            exact h1.trans (single_le_sum (f := fun h => (ctx.A h).card) (fun _ _ => Nat.zero_le _) hsc_H)
          omega
        omega

/-- Stage 2, Case 2: no stuck `U_L ⊆ Light` can contain a `w = 4, W = 8` color (when no `w = 3, W = 8` exists). -/
private lemma light_peel_W8_w4 (ctx : Ctx) {U_L : Finset (Fin 6)} {c₀ : Fin 6}
    (hULsub : U_L ⊆ ctx.Light) (hc₀ : c₀ ∈ U_L)
    (hall_stuck : ∀ c ∈ U_L, ¬ ctx.CanLast (ctx.Heavy ∪ U_L) c)
    (hno_w3_W8 : ∀ c ∈ U_L, ctx.w c = 3 → 9 ≤ ctx.W c)
    (hw4 : ctx.w c₀ = 4) (hW8 : ctx.W c₀ = 8) : False := by
  let U := ctx.Heavy ∪ U_L
  let R_L := ctx.Light \ U_L
  have hc₀U : c₀ ∈ U := mem_union_right _ hc₀
  let gain := fun v => ctx.bonus v c₀ + ctx.futU U v + if v = ctx.s then 1 else 0
  have hst := stuck_char (ctx.A c₀) (ctx.w c₀) (fun v => ctx.avail v c₀ - ctx.pastA U c₀ v) gain
    (fun v hv => ctx.score_ge_gain hc₀U hv) (hall_stuck c₀ hc₀)
  have hgain0 : ∀ v ∈ ctx.A c₀, gain v = 0 := hst.2.2.1 hW8
  have hL4 : (ctx.A c₀).card = 4 := by dsimp only [W] at hW8; omega
  have hsnA : ctx.s ∉ ctx.A c₀ := fun hm => by
    have h0 := hgain0 ctx.s hm; dsimp only [gain] at h0; rw [if_pos rfl] at h0; omega
  have hP5 : 5 ≤ ctx.P.card := by
    have hsub : insert ctx.s (ctx.A c₀) ⊆ ctx.P := insert_subset ctx.hsP (ctx.Asub c₀)
    have := card_le_card hsub; rw [card_insert_of_notMem hsnA] at this; omega
  have hw0_le2 := ctx.w0_le2_of_Pge5 hP5
  have hdisj_HL : Disjoint ctx.Heavy ctx.Light := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu_HL : ctx.Heavy ∪ ctx.Light = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases ctx.w_dichotomy x with hL | hH; exact Or.inr hL; exact Or.inl hH
  -- Universal lower bound on W for c ∈ U_L: >= 8, and = 9 if w c = 3!
  have hUL_Wge8 : ∀ c ∈ U_L, 8 ≤ ctx.W c := fun c hc => by
    let g := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
    exact (stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) g
      (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hall_stuck c hc)).2.1
  -- Characterize every c' ∈ R_L: MUST have w c' = 4, L c' = 3, W c' = 7, |P| = 7, n3 = 2, A c' = P \ A c0!
  have hRL_char : ∀ c' ∈ R_L, ctx.w c' = 4 ∧ (ctx.A c').card = 3 ∧ ctx.W c' = 7 ∧
      ctx.P.card = 7 ∧ ctx.n3 = 2 ∧ ctx.A c' = ctx.P \ ctx.A c₀ := fun c' hc'R => by
    obtain ⟨hc'L, hc'nUL⟩ := mem_sdiff.mp hc'R
    have hc'nU : c' ∉ U := fun hm => by
      rcases mem_union.mp hm with hH | hUL
      · exact disjoint_left.mp hdisj_HL hH hc'L
      · exact hc'nUL hUL
    have hdisj_A : Disjoint (ctx.A c₀) (ctx.A c') := disjoint_left.mpr fun v hv0 hv' => by
      have h0 := hgain0 v hv0
      have hpos : 1 ≤ ctx.futU U v := card_pos.mpr ⟨c', mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc'nU⟩, hv'⟩⟩
      dsimp only [gain] at h0; omega
    have hw'4 : ctx.w c' ≤ 4 := (mem_filter.mp hc'L).2
    have hw'3 : 3 ≤ ctx.w c' := ctx.w_ge3 c'
    have hPS_le3 : (ctx.P ∩ ctx.S c').card ≤ 3 := by
      by_cases h3 : ctx.w c' = 3
      · exact (ctx.S_inter_P_le_of_w3 c' h3).trans (by omega)
      · exact ctx.S_inter_P_le_of_w4 c' (by omega)
    have hne : (ctx.A c₀ \ (ctx.P ∩ ctx.S c')).Nonempty := by
      apply card_pos.mp; have := le_card_sdiff (ctx.P ∩ ctx.S c') (ctx.A c₀); omega
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv0, hvnPS⟩ := mem_sdiff.mp hv
    have hvnS' : v ∉ ctx.S c' := fun m => hvnPS (mem_inter.mpr ⟨ctx.Asub c₀ hv0, m⟩)
    have hvnA' : v ∉ ctx.A c' := disjoint_left.mp hdisj_A hv0
    have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub c₀ hv0)).2
    have hsw := ctx.swap_of_not_mem hv0 hvnA' hvnS' (by omega)
    have hP_le7 : ctx.P.card ≤ 7 := by have := ctx.Pcard_le; have := ctx.n3_rng; omega
    have hdisj_le : (ctx.A c₀).card + (ctx.A c').card ≤ ctx.P.card := by
      have := card_le_card (union_subset (ctx.Asub c₀) (ctx.Asub c'))
      rw [card_union_of_disjoint hdisj_A] at this; exact this
    have hw'_eq4 : ctx.w c' = 4 := by
      by_contra hne4; have h3 : ctx.w c' = 3 := by omega
      have h8 := hsw.2 (by omega); dsimp only [W] at h8; omega
    have hW7 : ctx.W c' = 7 := by dsimp only [W] at hsw ⊢; omega
    have hL3 : (ctx.A c').card = 3 := by dsimp only [W] at hW7; omega
    have hP7 : ctx.P.card = 7 := by omega
    have hn3_2 : ctx.n3 = 2 := by have := ctx.Pcard_le; have := ctx.n3_rng; omega
    have hAeq : ctx.A c' = ctx.P \ ctx.A c₀ := eq_of_subset_of_card_le
      (fun u hu => mem_sdiff.mpr ⟨ctx.Asub c' hu, disjoint_right.mp hdisj_A hu⟩)
      (by have := card_sdiff_add_card_eq_card (ctx.Asub c₀); omega)
    exact ⟨hw'_eq4, hL3, hW7, hP7, hn3_2, hAeq⟩
  -- Split on R_L = ∅ vs R_L.Nonempty
  by_cases hRL : R_L = ∅
  · -- Subcase 2a: U_L = Light
    have hUL_eq : U_L = ctx.Light := by
      apply eq_of_subset_of_card_le hULsub
      have := card_sdiff_add_card_eq_card hULsub
      change R_L.card + U_L.card = ctx.Light.card at this; rw [hRL, card_empty] at this; omega
    have hL_ge8 : ∀ cL ∈ ctx.Light, 8 ≤ ctx.W cL := fun cL hcL => hUL_Wge8 cL (hUL_eq.symm ▸ hcL)
    have hL_w3_9 : ∀ cL ∈ ctx.Light, ctx.w cL = 3 → 9 ≤ ctx.W cL := fun cL hcL h3 =>
      hno_w3_W8 cL (hUL_eq.symm ▸ hcL) h3
    have hsum_w := ctx.sum_w_eq; rw [← hu_HL, sum_union hdisj_HL] at hsum_w
    -- Helper: if all light colors have W = 8, then s ∉ A cL for all cL ∈ Light!
    have hs_notL_of_all8 : (∀ cL ∈ ctx.Light, ctx.W cL = 8) → ∀ cL ∈ ctx.Light, ctx.s ∉ ctx.A cL := fun hall8 cL hcL hsA => by
      have hcUL : cL ∈ U_L := hUL_eq.symm ▸ hcL
      let g := fun v => ctx.bonus v cL + ctx.futU U v + if v = ctx.s then 1 else 0
      have hstL := stuck_char (ctx.A cL) (ctx.w cL) (fun v => ctx.avail v cL - ctx.pastA U cL v) g
        (fun v hv => ctx.score_ge_gain (mem_union_right _ hcUL) hv) (hall_stuck cL hcUL)
      have h0 := hstL.2.2.1 (hall8 cL hcL) ctx.s hsA
      dsimp only [g] at h0; rw [if_pos rfl] at h0; omega
    have hd_ge3 := ctx.light_ge3
    have hd_le5 : ctx.Light.card ≤ 5 := by have := ctx.light_add_heavy; have := ctx.heavy_pos; omega
    by_cases hd5 : ctx.Light.card = 5
    · -- d = 5, f = 1, n3 ∈ {2, 3}
      have hf1 : ctx.Heavy.card = 1 := by have := ctx.light_add_heavy; omega
      have hsumL_w : ∑ cL ∈ ctx.Light, ctx.w cL ≤ 20 := by
        calc ∑ cL ∈ ctx.Light, ctx.w cL ≤ ∑ _cL ∈ ctx.Light, 4 := sum_le_sum fun x hx => (mem_filter.mp hx).2
          _ = 20 := by rw [sum_const, hd5]; rfl
      have hsumL_W : 40 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
        calc 40 = ∑ _cL ∈ ctx.Light, 8 := by rw [sum_const, hd5]; rfl
          _ ≤ ∑ cL ∈ ctx.Light, ctx.W cL := sum_le_sum hL_ge8
      by_cases hn3_2 : ctx.n3 = 2
      · have h46 := ctx.sumW_le46 hn3_2; rw [← hu_HL, sum_union hdisj_HL] at h46
        have hH6 : 6 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
          have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
          omega
        -- Cannot have all light W = 8 (else s ∈ A h => sum_Heavy W >= 7 => 47 > 46); cannot have any light W >= 9 (else 41 + 6 = 47 > 46)!
        by_cases hex9 : ∃ cL ∈ ctx.Light, 9 ≤ ctx.W cL
        · obtain ⟨c1, hc1L, h9⟩ := hex9
          have h41 : 41 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
            rw [← insert_erase hc1L, sum_insert (notMem_erase c1 _)]
            have hr : 32 ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := by
              calc 32 = ∑ _cL ∈ ctx.Light.erase c1, 8 := by rw [sum_const, card_erase_of_mem hc1L, hd5]; rfl
                _ ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := sum_le_sum fun x hx => hL_ge8 x (mem_of_mem_erase hx)
            omega
          omega
        · push Not at hex9
          have hs_notL := hs_notL_of_all8 (fun cL hcL => by have := hL_ge8 cL hcL; have := hex9 cL hcL; omega)
          have hs_deg : 1 ≤ (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card := by
            rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl]
            have hd8 : 8 ≤ ctx.d2 ctx.s := (mem_filter.mp ctx.hsP).2; omega
          obtain ⟨hs_c, hsc_f⟩ := card_pos.mp hs_deg
          have hsc_A : ctx.s ∈ ctx.A hs_c := (mem_filter.mp hsc_f).2
          have hsc_H : hs_c ∈ ctx.Heavy := by
            rcases ctx.w_dichotomy hs_c with hL | hH
            · exact absurd hsc_A (hs_notL hs_c (mem_filter.mpr ⟨mem_univ _, hL⟩))
            · exact mem_filter.mpr ⟨mem_univ _, hH⟩
          have hH7 : 7 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
            have hsp : ∑ h ∈ ctx.Heavy, ctx.W h = (∑ h ∈ ctx.Heavy, ctx.w h) + ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
              rw [← sum_add_distrib]
            have hL1 : 1 ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card :=
              (Nat.succ_le_of_lt (card_pos.mpr ⟨ctx.s, hsc_A⟩)).trans (single_le_sum (f := fun h => (ctx.A h).card) (fun _ _ => Nat.zero_le _) hsc_H)
            omega
          omega
      · have hn3_ge3 : 3 ≤ ctx.n3 := by have := ctx.n3_rng; omega
        have h47 := ctx.sumW_le47; rw [← hu_HL, sum_union hdisj_HL] at h47
        have hH9 : 9 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
          have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
          omega
        omega
    · by_cases hd4 : ctx.Light.card = 4
      · -- d = 4, f = 2, n3 ∈ {3, 4}
        have hf2 : ctx.Heavy.card = 2 := by have := ctx.light_add_heavy; omega
        have hn3_ge3 : 3 ≤ ctx.n3 := by have := ctx.cnt_heavy; omega
        have h47 := ctx.sumW_le47; rw [← hu_HL, sum_union hdisj_HL] at h47
        by_cases hn3_4 : ctx.n3 = 4
        · have hsumL_w : ∑ cL ∈ ctx.Light, ctx.w cL ≤ 16 := by
            calc ∑ cL ∈ ctx.Light, ctx.w cL ≤ ∑ _cL ∈ ctx.Light, 4 := sum_le_sum fun x hx => (mem_filter.mp hx).2
              _ = 16 := by rw [sum_const, hd4]; rfl
          have hsumL_W : 32 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
            calc 32 = ∑ _cL ∈ ctx.Light, 8 := by rw [sum_const, hd4]; rfl
              _ ≤ ∑ cL ∈ ctx.Light, ctx.W cL := sum_le_sum hL_ge8
          have hH16 : 16 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
            have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
            omega
          omega
        · -- n3 = 3, d = 4, f = 2, |P| ∈ {5, 6}
          have hn3_3 : ctx.n3 = 3 := by have := ctx.n3_rng; omega
          let k3 := (ctx.Light.filter fun cL => ctx.w cL = 3).card
          have hsumL_w : ∑ cL ∈ ctx.Light, ctx.w cL = 16 - k3 := by
            have hpt : ∀ cL ∈ ctx.Light, ctx.w cL + (if ctx.w cL = 3 then 1 else 0) = 4 := fun cL hcL => by
              have h4 := (mem_filter.mp hcL).2; have h3 := ctx.w_ge3 cL; split_ifs <;> omega
            have hs : (∑ cL ∈ ctx.Light, ctx.w cL) + k3 = 16 := by
              calc (∑ cL ∈ ctx.Light, ctx.w cL) + k3
                  = ∑ cL ∈ ctx.Light, (ctx.w cL + if ctx.w cL = 3 then 1 else 0) := by
                      rw [sum_add_distrib, sum_boole, Nat.cast_id]
                _ = ∑ _cL ∈ ctx.Light, 4 := sum_congr rfl hpt
                _ = 16 := by rw [sum_const, hd4]; rfl
            omega
          have hsumL_W : 32 + k3 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
            have hpt : ∀ cL ∈ ctx.Light, 8 + (if ctx.w cL = 3 then 1 else 0) ≤ ctx.W cL := fun cL hcL => by
              split_ifs with h3
              · have := hL_w3_9 cL hcL h3; omega
              · have := hL_ge8 cL hcL; omega
            calc 32 + k3 = ∑ cL ∈ ctx.Light, (8 + if ctx.w cL = 3 then 1 else 0) := by
                  rw [sum_add_distrib, sum_const, hd4, sum_boole, Nat.cast_id]; rfl
              _ ≤ ∑ cL ∈ ctx.Light, ctx.W cL := sum_le_sum hpt
          have hsumH_w : ∑ h ∈ ctx.Heavy, ctx.w h = 13 + k3 := by omega
          have hsumH_W : 13 + k3 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
            have h1 : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
            omega
          by_cases hk3_pos : 1 ≤ k3
          · -- k3 >= 1 => sum W >= 45 + 2*k3 >= 47 => k3 = 1, sum W = 47, |P| = 5 (else sum W <= 46), P00 = {s}, need s = 5 => s ∈ A h1, A h2 => sum_Heavy W >= 16 => 49 > 47!
            have hk3_1 : k3 = 1 := by omega
            have hP5_eq : ctx.P.card = 5 := by
              by_contra hne5
              have hP6 : ctx.P.card = 6 := by have := ctx.Pcard_le; omega
              have h46 := ctx.n3_3_P6 hn3_3 hP6; rw [← hu_HL, sum_union hdisj_HL] at h46; omega
            have hsum47 : ∑ x : Fin 6, ctx.W x = 47 := by rw [← hu_HL, sum_union hdisj_HL]; omega
            have h00 := ctx.n3_3_P5_47 hn3_3 hP5_eq hsum47
            obtain ⟨v0, hv0f⟩ := card_pos.mp (by omega : 0 < (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card)
            have hv0P := (mem_filter.mp hv0f).1
            have hv0_d2 : ctx.d2 v0 = 12 := by
              have ⟨a, b⟩ := (mem_filter.mp hv0f).2
              rcases ctx.types v0 hv0P with ⟨_, _, d2⟩ | ⟨_, c, _⟩ | ⟨c, _, _⟩ | ⟨_, c, _⟩ <;> omega
            have hv0s : v0 = ctx.s := by
              by_contra hne
              have hs12 : ctx.d2 ctx.s = 12 := by
                have := ctx.smax v0 hv0P
                rcases ctx.types ctx.s ctx.hsP with ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ <;> omega
              have hs00 : ctx.d4 ctx.s = 0 ∧ ctx.d3 ctx.s = 0 := by
                rcases ctx.types ctx.s ctx.hsP with ⟨a, b, _⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ <;> first | exact ⟨a, b⟩ | omega
              have hsub : ({v0, ctx.s} : Block13) ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 ∧ ctx.d3 x = 0 :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv0f).2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs00⟩))
              have := (card_le_card hsub).trans ctx.c00_le1; rw [card_pair hne] at this; omega
            have hs_deg5 : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card = 5 := by
              rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl, ← hv0s, hv0_d2]
            -- Since s ∉ A c0, s MUST be in A c for all 5 other colors, in particular BOTH heavy colors!
            have hs_all_H : ∀ h ∈ ctx.Heavy, ctx.s ∈ ctx.A h := fun h hh => by
              by_contra hns
              have hsub : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c) ⊆ (univ.erase c₀).erase h := fun c hc =>
                mem_erase.mpr ⟨fun heq => hns (heq ▸ (mem_filter.mp hc).2),
                  mem_erase.mpr ⟨fun heq => hsnA (heq ▸ (mem_filter.mp hc).2), mem_univ c⟩⟩
              have hne_hc0 : h ≠ c₀ := fun heq => disjoint_left.mp hdisj_HL hh (heq ▸ hULsub hc₀)
              have := card_le_card hsub
              rw [card_erase_of_mem (mem_erase.mpr ⟨hne_hc0, mem_univ h⟩), card_erase_of_mem (mem_univ c₀), card_univ, Fintype.card_fin] at this
              omega
            have hH16 : 16 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
              have hsp : ∑ h ∈ ctx.Heavy, ctx.W h = (∑ h ∈ ctx.Heavy, ctx.w h) + ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
                rw [← sum_add_distrib]
              have hL2 : 2 ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
                calc 2 = ∑ _h ∈ ctx.Heavy, 1 := by rw [sum_const, hf2]; rfl
                  _ ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := sum_le_sum fun h hh => card_pos.mpr ⟨ctx.s, hs_all_H h hh⟩
              omega
            omega
          · -- k3 = 0: all 4 light colors have w = 4, sum_Heavy w = 13 (so w = 7, 6)!
            have hk3_0 : k3 = 0 := by omega
            obtain ⟨h1, h2, hne12, hHeq⟩ := card_eq_two.mp hf2
            have hh1H : h1 ∈ ctx.Heavy := hHeq ▸ mem_insert_self _ _
            have hh2H : h2 ∈ ctx.Heavy := hHeq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hw1_6 : 6 ≤ ctx.w h1 := (mem_filter.mp hh1H).2
            have hw2_6 : 6 ≤ ctx.w h2 := (mem_filter.mp hh2H).2
            have hsumH_pair : ctx.w h1 + ctx.w h2 = 13 := by rw [hHeq, sum_pair hne12] at hsumH_w; omega
            by_cases hex9 : ∃ cL ∈ ctx.Light, 9 ≤ ctx.W cL
            · -- Some light c1 has W = 9 => heavy w = 6 has W >= 8 and heavy w = 7 has W >= 7 => 33 + 8 + 7 = 48 > 47!
              obtain ⟨c1, hc1L, hW1_9⟩ := hex9
              have h33 : 33 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
                rw [← insert_erase hc1L, sum_insert (notMem_erase c1 _)]
                have hr : 24 ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := by
                  calc 24 = ∑ _cL ∈ ctx.Light.erase c1, 8 := by rw [sum_const, card_erase_of_mem hc1L, hd4]; rfl
                    _ ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := sum_le_sum fun x hx => hL_ge8 x (mem_of_mem_erase hx)
                omega
              have hw1_le4 : ctx.w c1 ≤ 4 := (mem_filter.mp hc1L).2
              have hH15 : 15 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
                rw [hHeq, sum_pair hne12]
                have p1 := ctx.heavy_W_ge_of_light_W9 hw1_le4 hW1_9 h1 hh1H
                have p2 := ctx.heavy_W_ge_of_light_W9 hw1_le4 hW1_9 h2 hh2H
                omega
              omega
            · -- All 4 light colors have W = 8 => s ∉ A cL for all light => need s <= 2 => s = (1,0) (since s = (0,2) gives |P| <= 3)!
              -- Then |P_{>=10}| = 0 and sum_Heavy W >= 13 + 2 = 15 => sum W >= 47, contradicting <= 46 (|P|=6) or <= 43 (|P|=5)!
              push Not at hex9
              have hs_notL := hs_notL_of_all8 (fun cL hcL => by have := hL_ge8 cL hcL; have := hex9 cL hcL; omega)
              have hs_sub : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy := fun c hc => by
                rcases ctx.w_dichotomy c with hL | hH
                · exact absurd (mem_filter.mp hc).2 (hs_notL c (mem_filter.mpr ⟨mem_univ _, hL⟩))
                · exact mem_filter.mpr ⟨mem_univ _, hH⟩
              have hs_le2 : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card ≤ 2 := (card_le_card hs_sub).trans (by omega)
              rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl] at hs_le2
              have hs_d2_9 : ctx.d2 ctx.s = 9 := by
                rcases ctx.types ctx.s ctx.hsP with ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩
                · omega
                · omega
                · exact d2
                · exfalso
                  have hall0 : ∀ v ∈ ctx.P, ctx.d4 v = 0 := fun v hv => by
                    have hsm := ctx.smax v hv
                    rcases ctx.types v hv with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, d2'⟩ | ⟨a, _, _⟩ <;> first | exact a | omega
                  have := (card_le_card (show ctx.P ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0
                    from fun v hv => mem_filter.mpr ⟨mem_univ _, hall0 v hv⟩)).trans ctx.w0_le_three
                  omega
              have hno10 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
                have := ctx.smax v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              have hH15 : 15 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
                have hsp : ∑ h ∈ ctx.Heavy, ctx.W h = (∑ h ∈ ctx.Heavy, ctx.w h) + ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
                  rw [← sum_add_distrib]
                have hL2 : 2 ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
                  have hsub2 : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy := hs_sub
                  have hdeg2 : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card = 2 := by
                    rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl, hs_d2_9]
                  calc 2 = ∑ _h ∈ univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c, 1 := by rw [sum_const, hdeg2]; rfl
                    _ ≤ ∑ h ∈ univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c, (ctx.A h).card :=
                        sum_le_sum fun h hh => card_pos.mpr ⟨ctx.s, (mem_filter.mp hh).2⟩
                    _ ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := sum_le_sum_of_subset hsub2
                omega
              by_cases hP6 : ctx.P.card = 6
              · have h46 := ctx.n3_3_P6 hn3_3 hP6; rw [← hu_HL, sum_union hdisj_HL] at h46; omega
              · have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
                have h43 := ctx.n3_3_P5_no10 hn3_3 hP5_eq hno10; rw [← hu_HL, sum_union hdisj_HL] at h43; omega
      · -- d = 3, f = 3, n3 = 4, |P| = 5
        have hd3 : ctx.Light.card = 3 := by omega
        have hf3 : ctx.Heavy.card = 3 := by have := ctx.light_add_heavy; omega
        have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
        have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
        -- Every light color has w = 4 (else w = 3 => W = 9 => L = 6 > 5 = |P|)!
        have hall_L4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
          by_contra hne4
          have h3 : ctx.w cL = 3 := by have := (mem_filter.mp hcL).2; have := ctx.w_ge3 cL; omega
          have h9 := hL_w3_9 cL hcL h3
          have hL6 : 6 ≤ (ctx.A cL).card := by dsimp only [W] at h9; omega
          have := card_le_card (ctx.Asub cL); omega
        have hsumL_w : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
          calc ∑ cL ∈ ctx.Light, ctx.w cL = ∑ _cL ∈ ctx.Light, 4 := sum_congr rfl hall_L4
            _ = 12 := by rw [sum_const, hd3]; rfl
        have hsumH_w : ∑ h ∈ ctx.Heavy, ctx.w h = 20 := by omega
        have h47 := ctx.sumW_le47; rw [← hu_HL, sum_union hdisj_HL] at h47
        -- Some heavy color h2 has w h2 = 6 (since 3 heavy colors sum to 20 < 21)!
        have hex_h6 : ∃ h ∈ ctx.Heavy, ctx.w h = 6 := by
          by_contra hno; push Not at hno
          have h21 : 21 ≤ ∑ h ∈ ctx.Heavy, ctx.w h := by
            calc 21 = ∑ _h ∈ ctx.Heavy, 7 := by rw [sum_const, hf3]; rfl
              _ ≤ ∑ h ∈ ctx.Heavy, ctx.w h := sum_le_sum fun h hh => by
                  have h6 := (mem_filter.mp hh).2; have hne6 := hno h hh; omega
          omega
        by_cases hex9 : ∃ cL ∈ ctx.Light, 9 ≤ ctx.W cL
        · -- Some light c1 has W = 9 => h2 (w = 6) has W >= 8 => sum_Heavy W >= 22, sum_Light W >= 25 => sum W = 47!
          -- By n3_4_P5_47, P01 = {s}, need s = 3, but s can only be in c1 and h2 (<= 2)!
          obtain ⟨c1, hc1L, hW1_9⟩ := hex9
          obtain ⟨h2, hh2H, hwh2_6⟩ := hex_h6
          have hWh2_8 : 8 ≤ ctx.W h2 := (ctx.heavy_W_ge_of_light_W9 (by have := hall_L4 c1 hc1L; omega) hW1_9 h2 hh2H).2 hwh2_6
          have hH22 : 22 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
            rw [← insert_erase hh2H, sum_insert (notMem_erase h2 _)]
            have hr : ∑ h ∈ ctx.Heavy.erase h2, ctx.w h ≤ ∑ h ∈ ctx.Heavy.erase h2, ctx.W h :=
              sum_le_sum fun _ _ => Nat.le_add_right _ _
            have hsw2 : ∑ h ∈ ctx.Heavy.erase h2, ctx.w h = 14 := by
              rw [← insert_erase hh2H, sum_insert (notMem_erase h2 _)] at hsumH_w; omega
            omega
          have hL25 : 25 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
            rw [← insert_erase hc1L, sum_insert (notMem_erase c1 _)]
            have hr : 16 ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := by
              calc 16 = ∑ _cL ∈ ctx.Light.erase c1, 8 := by rw [sum_const, card_erase_of_mem hc1L, hd3]; rfl
                _ ≤ ∑ cL ∈ ctx.Light.erase c1, ctx.W cL := sum_le_sum fun x hx => hL_ge8 x (mem_of_mem_erase hx)
            omega
          have hsum47 : ∑ x : Fin 6, ctx.W x = 47 := by rw [← hu_HL, sum_union hdisj_HL]; omega
          have ⟨hP01_1, _⟩ := ctx.n3_4_P5_47 hn3_4 hP5_eq hsum47
          have hs_01 : ctx.d2 ctx.s = 10 := by
            obtain ⟨v1, hv1f⟩ := card_pos.mp (by omega : 0 < (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 1).card)
            have hv1P := (mem_filter.mp hv1f).1
            have hv1_10 : ctx.d2 v1 = 10 := by
              have ⟨a, b⟩ := (mem_filter.mp hv1f).2
              rcases ctx.types v1 hv1P with ⟨_, c, _⟩ | ⟨_, _, d2⟩ | ⟨c, _, _⟩ | ⟨_, c, _⟩ <;> omega
            have hsm := ctx.smax v1 hv1P
            have hno00 := ctx.n3_4_P5_no00 hn3_4 hP5_eq
            rcases ctx.types ctx.s ctx.hsP with ⟨a, b, _⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩
            · exfalso; have hpos : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card :=
                card_pos.mpr ⟨ctx.s, mem_filter.mpr ⟨ctx.hsP, a, b⟩⟩; omega
            · exact d2
            · omega
            · omega
          -- Equality forces: every light c ≠ c1 has W = 8 (so s ∉ A c), and every heavy h ≠ h2 has L h = 0 (so s ∉ A h)!
          have hA_sub_2 : (univ.filter fun x : Fin 6 => ctx.s ∈ ctx.A x) ⊆ {c1, h2} := fun x hx => by
            have hsx : ctx.s ∈ ctx.A x := (mem_filter.mp hx).2
            by_cases hx1 : x = c1
            · exact mem_insert.mpr (Or.inl hx1)
            · by_cases hx2 : x = h2
              · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hx2))
              · exfalso
                rcases ctx.w_dichotomy x with hL | hH
                · have hxL : x ∈ ctx.Light := mem_filter.mpr ⟨mem_univ _, hL⟩
                  have hW8x : ctx.W x = 8 := by
                    by_contra hne8
                    have h9x : 9 ≤ ctx.W x := by have := hL_ge8 x hxL; omega
                    have hL26 : 26 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
                      rw [← insert_erase hc1L, sum_insert (notMem_erase c1 _)]
                      have hx_er : x ∈ ctx.Light.erase c1 := mem_erase.mpr ⟨hx1, hxL⟩
                      rw [← insert_erase hx_er, sum_insert (notMem_erase x _)]
                      have hr : 8 ≤ ∑ cL ∈ (ctx.Light.erase c1).erase x, ctx.W cL := by
                        calc 8 = ∑ _cL ∈ (ctx.Light.erase c1).erase x, 8 := by
                              rw [sum_const, card_erase_of_mem hx_er, card_erase_of_mem hc1L, hd3]; rfl
                          _ ≤ ∑ cL ∈ (ctx.Light.erase c1).erase x, ctx.W cL :=
                              sum_le_sum fun y hy => hL_ge8 y (mem_of_mem_erase (mem_of_mem_erase hy))
                      omega
                    omega
                  have hcUL : x ∈ U_L := hUL_eq.symm ▸ hxL
                  let g := fun v => ctx.bonus v x + ctx.futU U v + if v = ctx.s then 1 else 0
                  have hstx := stuck_char (ctx.A x) (ctx.w x) (fun v => ctx.avail v x - ctx.pastA U x v) g
                    (fun v hv => ctx.score_ge_gain (mem_union_right _ hcUL) hv) (hall_stuck x hcUL)
                  have h0 := hstx.2.2.1 hW8x ctx.s hsx; dsimp only [g] at h0; rw [if_pos rfl] at h0; omega
                · have hxH : x ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ _, hH⟩
                  have hLx1 : 1 ≤ (ctx.A x).card := card_pos.mpr ⟨ctx.s, hsx⟩
                  have hH23 : 23 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
                    rw [← insert_erase hh2H, sum_insert (notMem_erase h2 _)]
                    have hx_er : x ∈ ctx.Heavy.erase h2 := mem_erase.mpr ⟨hx2, hxH⟩
                    rw [← insert_erase hx_er, sum_insert (notMem_erase x _)]
                    have hrest : ∑ h ∈ (ctx.Heavy.erase h2).erase x, ctx.w h ≤ ∑ h ∈ (ctx.Heavy.erase h2).erase x, ctx.W h :=
                      sum_le_sum fun _ _ => Nat.le_add_right _ _
                    have hsw3 : ctx.w h2 + ctx.w x + ∑ h ∈ (ctx.Heavy.erase h2).erase x, ctx.w h = 20 := by
                      rw [← insert_erase hh2H, sum_insert (notMem_erase h2 _), ← insert_erase hx_er, sum_insert (notMem_erase x _)] at hsumH_w
                      omega
                    have hWx : ctx.w x + 1 ≤ ctx.W x := by dsimp only [W]; omega
                    omega
                  omega
          have hle2 := (card_le_card hA_sub_2).trans (card_insert_le _ _)
          rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl, hs_01] at hle2
          have : ({h2} : Finset (Fin 6)).card = 1 := card_singleton h2; omega
        · -- All 3 light colors have w = 4, W = 8 (L = 4), so A cL = P \ {s} and bonus = 0 on P \ {s}!
          push Not at hex9
          have hall8 : ∀ cL ∈ ctx.Light, ctx.W cL = 8 := fun cL hcL => by have := hL_ge8 cL hcL; have := hex9 cL hcL; omega
          have hs_notL := hs_notL_of_all8 hall8
          by_cases h02_pos : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card
          · -- |P02| >= 1: sum W <= 46, and <= 45 if |P_{>=10}| = 0; but need s comes purely from Heavy!
            have hs_sub : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c) ⊆ ctx.Heavy := fun c hc => by
              rcases ctx.w_dichotomy c with hL | hH
              · exact absurd (mem_filter.mp hc).2 (hs_notL c (mem_filter.mpr ⟨mem_univ _, hL⟩))
              · exact mem_filter.mpr ⟨mem_univ _, hH⟩
            have hH_ge : 20 + (ctx.d2 ctx.s - 7) ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by
              have hsp : ∑ h ∈ ctx.Heavy, ctx.W h = (∑ h ∈ ctx.Heavy, ctx.w h) + ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
                rw [← sum_add_distrib]
              have hdeg : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card = ctx.d2 ctx.s - 7 := by
                rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl]
              have hLge : ctx.d2 ctx.s - 7 ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := by
                calc ctx.d2 ctx.s - 7 = ∑ _h ∈ univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c, 1 := by rw [sum_const, hdeg]; simp
                  _ ≤ ∑ h ∈ univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c, (ctx.A h).card :=
                      sum_le_sum fun h hh => card_pos.mpr ⟨ctx.s, (mem_filter.mp hh).2⟩
                  _ ≤ ∑ h ∈ ctx.Heavy, (ctx.A h).card := sum_le_sum_of_subset hs_sub
              omega
            have hL24 : ∑ cL ∈ ctx.Light, ctx.W cL = 24 := by
              calc ∑ cL ∈ ctx.Light, ctx.W cL = ∑ _cL ∈ ctx.Light, 8 := sum_congr rfl hall8
                _ = 24 := by rw [sum_const, hd3]; rfl
            have h46 := ctx.n3_4_P5_02_46 hn3_4 hP5_eq h02_pos; rw [← hu_HL, sum_union hdisj_HL] at h46
            have hno00 := ctx.n3_4_P5_no00 hn3_4 hP5_eq
            rcases ctx.types ctx.s ctx.hsP with ⟨a, b, _⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩
            · have hpos : 1 ≤ (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card :=
                card_pos.mpr ⟨ctx.s, mem_filter.mpr ⟨ctx.hsP, a, b⟩⟩; omega
            · omega
            · have hno10 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0 := by
                rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
                have := ctx.smax v (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega
              have h45 := ctx.n3_4_P5_no10_02 hn3_4 hP5_eq hno10 h02_pos; rw [← hu_HL, sum_union hdisj_HL] at h45; omega
            · have hall0 : ∀ v ∈ ctx.P, ctx.d4 v = 0 := fun v hv => by
                have := ctx.smax v hv
                rcases ctx.types v hv with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, d2'⟩ | ⟨a, _, _⟩ <;> first | exact a | omega
              have := (card_le_card (show ctx.P ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0
                from fun v hv => mem_filter.mpr ⟨mem_univ _, hall0 v hv⟩)).trans ctx.w0_le_three
              omega
          · -- |P02| = 0 => P \ {s} ⊆ P10 (size 4), killed by no_two_light_w4_bonus0_contra!
            have h02_0 : (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card = 0 := by omega
            have hno00 := ctx.n3_4_P5_no00 hn3_4 hP5_eq
            have hge10_le1 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card ≤ 1 := by
              by_contra h2; have := ctx.n3_4_ge10 hn3_4 (by omega); omega
            have hA0_P10 : ∀ v ∈ ctx.A c₀, ctx.d4 v = 1 := fun v hv0 => by
              have hvs : v ≠ ctx.s := fun h => hsnA (h ▸ hv0)
              rcases ctx.types v (ctx.Asub c₀ hv0) with ⟨a, b, _⟩ | ⟨_, _, d2⟩ | ⟨h4, _, _⟩ | ⟨a, b, _⟩
              · exfalso; have hpos : 1 ≤ (ctx.P.filter fun x => ctx.d4 x = 0 ∧ ctx.d3 x = 0).card :=
                  card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c₀ hv0, a, b⟩⟩; omega
              · exfalso
                have hs10 : 10 ≤ ctx.d2 ctx.s := by have := ctx.smax v (ctx.Asub c₀ hv0); omega
                have hsub : ({v, ctx.s} : Block13) ⊆ ctx.P.filter fun x => 10 ≤ ctx.d2 x :=
                  insert_subset (mem_filter.mpr ⟨ctx.Asub c₀ hv0, by omega⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ctx.hsP, hs10⟩))
                have := card_le_card hsub; rw [card_pair hvs] at this; omega
              · exact h4
              · exfalso; have hpos : 1 ≤ (ctx.P.filter fun x => ctx.d4 x = 0 ∧ ctx.d3 x = 2).card :=
                  card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c₀ hv0, a, b⟩⟩; omega
            obtain ⟨c1, hc1er⟩ := card_pos.mp (show 0 < (ctx.Light.erase c₀).card by rw [card_erase_of_mem (hULsub hc₀), hd3]; omega)
            have hne10 : c1 ≠ c₀ := (mem_erase.mp hc1er).1
            have hc1L : c1 ∈ ctx.Light := mem_of_mem_erase hc1er
            have hA1_eq : ctx.A c1 = ctx.A c₀ := by
              have hsub1 : ctx.A c1 ⊆ ctx.P.erase ctx.s := fun v hv =>
                mem_erase.mpr ⟨fun h => hs_notL c1 hc1L (h ▸ hv), ctx.Asub c1 hv⟩
              have hsub0 : ctx.A c₀ ⊆ ctx.P.erase ctx.s := fun v hv =>
                mem_erase.mpr ⟨fun h => hsnA (h ▸ hv), ctx.Asub c₀ hv⟩
              have hL1_4 : (ctx.A c1).card = 4 := by have := hall8 c1 hc1L; have := hall_L4 c1 hc1L; dsimp only [W] at *; omega
              have h1 := eq_of_subset_of_card_le hsub1 (by rw [card_erase_of_mem (show ctx.s ∈ ctx.P from ctx.hsP)]; omega)
              have h0 := eq_of_subset_of_card_le hsub0 (by rw [card_erase_of_mem (show ctx.s ∈ ctx.P from ctx.hsP)]; omega)
              exact h1.trans h0.symm
            have hb1_0 : ∀ v ∈ ctx.A c₀, ctx.bonus v c1 = 0 := fun v hv0 => by
              have hv1 : v ∈ ctx.A c1 := hA1_eq.symm ▸ hv0
              have hc1UL : c1 ∈ U_L := hUL_eq.symm ▸ hc1L
              let g := fun u => ctx.bonus u c1 + ctx.futU U u + if u = ctx.s then 1 else 0
              have hst1 := stuck_char (ctx.A c1) (ctx.w c1) (fun u => ctx.avail u c1 - ctx.pastA U c1 u) g
                (fun u hu => ctx.score_ge_gain (mem_union_right _ hc1UL) hu) (hall_stuck c1 hc1UL)
              have h0 := hst1.2.2.1 (hall8 c1 hc1L) v hv1; dsimp only [g] at h0; omega
            have hF1 : ((ctx.A c₀).filter fun v => ctx.d4 v = 1).card = 4 := by
              rw [filter_true_of_mem hA0_P10, hL4]
            exact ctx.no_two_light_w4_bonus0_contra hne10.symm hw4 (hall_L4 c1 hc1L)
              (fun v hv0 => ⟨by have h0 := hgain0 v hv0; dsimp only [gain] at h0; omega, hb1_0 v hv0⟩)
              (Or.inl (by omega))
  · -- Subcase 2b: R_L.Nonempty => n3 = 2, |P| = 7, f = 1, d = 5, sum W <= 46!
    obtain ⟨c_out, hc_outR⟩ := nonempty_iff_ne_empty.mpr hRL
    obtain ⟨_, _, _, hP7, hn3_2, hAout_eq⟩ := hRL_char c_out hc_outR
    have hf1 : ctx.Heavy.card = 1 := by have := ctx.heavy_pos; have := ctx.cnt_heavy; omega
    have hd5 : ctx.Light.card = 5 := by have := ctx.light_add_heavy; omega
    have hno10 := ctx.n3_2_P7_no10 hn3_2 hP7
    have hsum46 := ctx.sumW_le46 hn3_2; rw [← hu_HL, sum_union hdisj_HL] at hsum46
    have hsum_w := ctx.sum_w_eq; rw [← hu_HL, sum_union hdisj_HL] at hsum_w
    -- Every v ∈ P has d2 v <= 9, so need s <= 2!
    have hs_le2 : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c).card ≤ 2 := by
      rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl]
      have hs9 : ctx.d2 ctx.s ≤ 9 := by
        by_contra h10
        have hpos : 1 ≤ (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card := card_pos.mpr ⟨ctx.s, mem_filter.mpr ⟨ctx.hsP, by omega⟩⟩
        omega
      omega
    -- Since s ∈ P \ A c0 = A c' for EVERY c' ∈ R_L, R_L.card <= 2!
    have hs_in_RL : ∀ c' ∈ R_L, ctx.s ∈ ctx.A c' := fun c' hc' => by
      rw [(hRL_char c' hc').2.2.2.2.2]; exact mem_sdiff.mpr ⟨ctx.hsP, hsnA⟩
    have hRL_le2 : R_L.card ≤ 2 := by
      have hsub : R_L ⊆ univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c := fun c hc => mem_filter.mpr ⟨mem_univ _, hs_in_RL c hc⟩
      exact (card_le_card hsub).trans hs_le2
    have hRL_pos : 1 ≤ R_L.card := card_pos.mpr ⟨c_out, hc_outR⟩
    have hUL_add_RL : R_L.card + U_L.card = 5 := by
      have := card_sdiff_add_card_eq_card hULsub; change R_L.card + U_L.card = ctx.Light.card at this; omega
    have hdisj_UR : Disjoint U_L R_L := disjoint_sdiff_self_right
    have hu_UR : U_L ∪ R_L = ctx.Light := union_sdiff_of_subset hULsub
    obtain ⟨h0, hh0_eq⟩ := card_eq_one.mp hf1
    have hh0H : h0 ∈ ctx.Heavy := hh0_eq ▸ mem_singleton_self h0
    have hwh0_ge6 : 6 ≤ ctx.w h0 := (mem_filter.mp hh0H).2
    -- Split on R_L.card = 1 vs R_L.card = 2!
    by_cases hRL1 : R_L.card = 1
    · -- k_out = 1, k_in = 4: sum_{U_L} W >= 32, W c_out = 7, W h0 >= 6!
      have hUL4 : U_L.card = 4 := by omega
      have hRL_eq : R_L = {c_out} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc_outR) (by simp [hRL1])).symm
      -- First show NO c ∈ U_L has W c = 9!
      have hall8 : ∀ c ∈ U_L, ctx.W c = 8 ∧ ctx.w c = 4 := fun c hc => by
        have hW8c := hUL_Wge8 c hc
        have hW_le8 : ctx.W c ≤ 8 := by
          by_contra h9
          have h33 : 33 ≤ ∑ x ∈ U_L, ctx.W x := by
            rw [← insert_erase hc, sum_insert (notMem_erase c _)]
            have hr : 24 ≤ ∑ x ∈ U_L.erase c, ctx.W x := by
              calc 24 = ∑ _x ∈ U_L.erase c, 8 := by rw [sum_const, card_erase_of_mem hc, hUL4]; rfl
                _ ≤ ∑ x ∈ U_L.erase c, ctx.W x := sum_le_sum fun x hx => hUL_Wge8 x (mem_of_mem_erase hx)
            omega
          have hWh0_7 : 7 ≤ ctx.W h0 := (ctx.heavy_W_ge_of_light_W9 (mem_filter.mp (hULsub hc)).2 (by omega) h0 hh0H).1
          have hWout7 := (hRL_char c_out hc_outR).2.2.1
          rw [← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton, hh0_eq, sum_singleton] at hsum46
          omega
        have hw4c : ctx.w c = 4 := by
          by_contra hne4
          have h3 : ctx.w c = 3 := by have := (mem_filter.mp (hULsub hc)).2; have := ctx.w_ge3 c; omega
          have := hno_w3_W8 c hc h3; omega
        exact ⟨by omega, hw4c⟩
      -- Every c ∈ U_L has W = 8 => futU = 0 on A c => A c disjoint from A c_out = P \ A c0 => A c = A c0!
      have hall_Aeq : ∀ c ∈ U_L, ctx.A c = ctx.A c₀ := fun c hc => by
        have ⟨hW8c, hw4c⟩ := hall8 c hc
        let g := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
        have hstc := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) g
          (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hall_stuck c hc)
        have hsub : ctx.A c ⊆ ctx.A c₀ := fun v hvc => by
          by_contra hvn0
          have hvout : v ∈ ctx.A c_out := by rw [hAout_eq]; exact mem_sdiff.mpr ⟨ctx.Asub c hvc, hvn0⟩
          have hc_out_nU : c_out ∉ U := fun hm => by
            rcases mem_union.mp hm with hH | hUL
            · exact disjoint_left.mp hdisj_HL hH (mem_sdiff.mp hc_outR).1
            · exact (mem_sdiff.mp hc_outR).2 hUL
          have hpos : 1 ≤ ctx.futU U v := card_pos.mpr ⟨c_out, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc_out_nU⟩, hvout⟩⟩
          have h0 := hstc.2.2.1 hW8c v hvc; dsimp only [g] at h0; omega
        have hL4c : (ctx.A c).card = 4 := by dsimp only [W] at hW8c; omega
        exact eq_of_subset_of_card_le hsub (by omega)
      -- Now pick u ∈ (P \ A c0).erase s with d4 u = 1 (exists since |(P \ A c0).erase s| = 2 and w0 <= 1 since |P| = 7)!
      have hw0_le1 : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 1 := by
        have h1 := ctx.P_le_w0_add_w1; have h2 := ctx.h3w0_w1
        change 3 * (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card + (univ.filter fun v : Fin 13 => ctx.d4 v = 1).card ≤ 9 at h2
        omega
      have hex_u : ∃ u ∈ (ctx.P \ ctx.A c₀).erase ctx.s, ctx.d4 u = 1 := by
        have hcard2 : ((ctx.P \ ctx.A c₀).erase ctx.s).card = 2 := by
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨show ctx.s ∈ ctx.P from ctx.hsP, hsnA⟩)]
          have := card_sdiff_add_card_eq_card (ctx.Asub c₀); omega
        by_contra hno; push Not at hno
        have hsub : (ctx.P \ ctx.A c₀).erase ctx.s ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0 := fun v hv => by
          have hvP := (mem_sdiff.mp (mem_of_mem_erase hv)).1
          have hne1 := hno v hv
          rcases ctx.types v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ <;> first | exact mem_filter.mpr ⟨mem_univ _, a⟩ | omega
        have := card_le_card hsub; omega
      obtain ⟨u, hu_er, hu_d4⟩ := hex_u
      have hus : u ≠ ctx.s := (mem_erase.mp hu_er).1
      have huP : u ∈ ctx.P := (mem_sdiff.mp (mem_of_mem_erase hu_er)).1
      have hun0 : u ∉ ctx.A c₀ := (mem_sdiff.mp (mem_of_mem_erase hu_er)).2
      have hu_d2 : ctx.d2 u = 9 := by
        rcases ctx.types u huP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, d2⟩ | ⟨a, _, _⟩ <;> omega
      -- u ∉ A c for all 4 colors in U_L, so u is only in {c_out, h0} => need u <= 2, contradicting need u = 3!
      have hu_sub : (univ.filter fun c : Fin 6 => u ∈ ctx.A c) ⊆ {c_out, h0} := fun c hc => by
        have huc := (mem_filter.mp hc).2
        by_cases h1 : c = c_out
        · exact mem_insert.mpr (Or.inl h1)
        · by_cases h2 : c = h0
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h2))
          · exfalso
            rcases ctx.w_dichotomy c with hL | hH
            · have hcL : c ∈ ctx.Light := mem_filter.mpr ⟨mem_univ _, hL⟩
              have hcUL : c ∈ U_L := by
                rw [← hu_UR] at hcL; rcases mem_union.mp hcL with h | h
                · exact h
                · rw [hRL_eq] at h; exact absurd (mem_singleton.mp h) h1
              rw [hall_Aeq c hcUL] at huc; exact hun0 huc
            · have hcH : c ∈ ctx.Heavy := mem_filter.mpr ⟨mem_univ _, hH⟩
              rw [hh0_eq] at hcH; exact h2 (mem_singleton.mp hcH)
      have hle2 := (card_le_card hu_sub).trans (card_insert_le _ _)
      rw [ctx.Adeg u huP, if_neg hus, hu_d2] at hle2
      have : ({h0} : Finset (Fin 6)).card = 1 := card_singleton h0; omega
    · -- k_out = 2, k_in = 3: EVERY v ∈ P \ A c0 has futU U v = 2!
      have hRL2 : R_L.card = 2 := by omega
      have hUL3 : U_L.card = 3 := by omega
      have hfut2 : ∀ v ∈ ctx.P \ ctx.A c₀, 2 ≤ ctx.futU U v := fun v hv => by
        have hsub : R_L ⊆ (univ \ U).filter fun c' => v ∈ ctx.A c' := fun c' hc' => by
          have hc'nU : c' ∉ U := fun hm => by
            rcases mem_union.mp hm with hH | hUL
            · exact disjoint_left.mp hdisj_HL hH (mem_sdiff.mp hc').1
            · exact (mem_sdiff.mp hc').2 hUL
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc'nU⟩, (hRL_char c' hc').2.2.2.2.2.symm ▸ hv⟩
        exact (by omega : 2 ≤ R_L.card).trans (card_le_card hsub)
      -- First: NO c ∈ U_L can have W c = 9!
      have hall8 : ∀ c ∈ U_L, ctx.W c = 8 ∧ ctx.w c = 4 := fun c hc => by
        have hW8c := hUL_Wge8 c hc
        have hW_le8 : ctx.W c ≤ 8 := by
          by_contra h9
          have hW9c : ctx.W c = 9 := by have := ctx.W_light_le9 c (mem_filter.mp (hULsub hc)).2; omega
          have hL5c : 5 ≤ (ctx.A c).card := by have := (mem_filter.mp (hULsub hc)).2; dsimp only [W] at hW9c; omega
          let g := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
          have hstc := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) g
            (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hall_stuck c hc)
          have hst9 := hstc.2.2.2 hW9c
          -- |A c ∩ (P \ A c0)| <= 1 (since every v ∈ P \ A c0 has futU >= 2 => gain >= 2)!
          have hinter_le1 : (ctx.A c ∩ (ctx.P \ ctx.A c₀)).card ≤ 1 := by
            rcases hst9 with hle1 | hall1
            · have hsub : ctx.A c ∩ (ctx.P \ ctx.A c₀) ⊆ (ctx.A c).filter fun v => 1 ≤ g v := fun v hv => by
                have hf2 := hfut2 v (mem_inter.mp hv).2
                exact mem_filter.mpr ⟨(mem_inter.mp hv).1, by dsimp only [g]; omega⟩
              exact (card_le_card hsub).trans hle1
            · rw [Nat.le_one_iff_eq_zero_or_eq_one]; left; rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
              have h1 := hall1 v (mem_inter.mp hv).1; have hf2 := hfut2 v (mem_inter.mp hv).2
              dsimp only [g] at h1; omega
          -- Since |A c| >= 5 and |A c ∩ (P \ A c0)| <= 1, |A c ∩ A c0| >= 4, so A c0 ⊆ A c!
          have hA0_sub : ctx.A c₀ ⊆ ctx.A c := by
            have hpart : ctx.A c = (ctx.A c ∩ ctx.A c₀) ∪ (ctx.A c ∩ (ctx.P \ ctx.A c₀)) := by
              ext v; simp only [mem_union, mem_inter, mem_sdiff]
              refine ⟨fun hvc => ?_, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
              by_cases hv0 : v ∈ ctx.A c₀
              · exact Or.inl ⟨hvc, hv0⟩
              · exact Or.inr ⟨hvc, ctx.Asub c hvc, hv0⟩
            have hle := (card_le_card (show ctx.A c ⊆ (ctx.A c ∩ ctx.A c₀) ∪ (ctx.A c ∩ (ctx.P \ ctx.A c₀)) from hpart.subset)).trans (card_union_le _ _)
            have heq : ctx.A c ∩ ctx.A c₀ = ctx.A c₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
            rw [← heq]; exact inter_subset_left
          -- Now pick v ∈ A c0 \ (P ∩ S c_out) (exists since |A c0| = 4 > 3 >= |P ∩ S c_out|) -> swap c (W=9) to c_out (W=7)!
          have hPS_le3 : (ctx.P ∩ ctx.S c_out).card ≤ 3 := ctx.S_inter_P_le_of_w4 c_out (hRL_char c_out hc_outR).1
          have hne : (ctx.A c₀ \ (ctx.P ∩ ctx.S c_out)).Nonempty := by
            apply card_pos.mp; have := le_card_sdiff (ctx.P ∩ ctx.S c_out) (ctx.A c₀); omega
          obtain ⟨v, hv⟩ := hne
          obtain ⟨hv0, hvnPS⟩ := mem_sdiff.mp hv
          have hvc : v ∈ ctx.A c := hA0_sub hv0
          have hvnAout : v ∉ ctx.A c_out := by rw [hAout_eq]; intro hm; exact (mem_sdiff.mp hm).2 hv0
          have hvnSout : v ∉ ctx.S c_out := fun hm => hvnPS (mem_inter.mpr ⟨ctx.Asub c₀ hv0, hm⟩)
          have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub c₀ hv0)).2
          have hwout4 : ctx.w c_out = 4 := (hRL_char c_out hc_outR).1
          have hWout7 : ctx.W c_out = 7 := (hRL_char c_out hc_outR).2.2.1
          have hsw := (ctx.swap_of_not_mem hvc hvnAout hvnSout (by omega)).1
          omega
        have hw4c : ctx.w c = 4 := by
          by_contra hne4
          have h3 : ctx.w c = 3 := by have := (mem_filter.mp (hULsub hc)).2; have := ctx.w_ge3 c; omega
          have := hno_w3_W8 c hc h3; omega
        exact ⟨by omega, hw4c⟩
      -- Every c ∈ U_L has w = 4, W = 8, A c = A c0, and bonus = 0 on A c0!
      have hall_Aeq : ∀ c ∈ U_L, ctx.A c = ctx.A c₀ ∧ ∀ v ∈ ctx.A c₀, ctx.bonus v c = 0 := fun c hc => by
        have ⟨hW8c, hw4c⟩ := hall8 c hc
        let g := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
        have hstc := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) g
          (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hall_stuck c hc)
        have hsub : ctx.A c ⊆ ctx.A c₀ := fun v hvc => by
          by_contra hvn0
          have hf2 := hfut2 v (mem_sdiff.mpr ⟨ctx.Asub c hvc, hvn0⟩)
          have h0 := hstc.2.2.1 hW8c v hvc; dsimp only [g] at h0; omega
        have hL4c : (ctx.A c).card = 4 := by dsimp only [W] at hW8c; omega
        have heq := eq_of_subset_of_card_le hsub (by omega)
        refine ⟨heq, fun v hv0 => ?_⟩
        have h0 := hstc.2.2.1 hW8c v (heq.symm ▸ hv0); dsimp only [g] at h0; omega
      -- Every v ∈ A c0 is in A c for all 3 colors of U_L => need v >= 3 => v = (1,0) (since |P_{>=10}| = 0)!
      have hA0_P10 : ∀ v ∈ ctx.A c₀, ctx.d4 v = 1 := fun v hv0 => by
        have hvs : v ≠ ctx.s := fun h => hsnA (h ▸ hv0)
        have hdeg3 : 3 ≤ (univ.filter fun c : Fin 6 => v ∈ ctx.A c).card := by
          have hsub : U_L ⊆ univ.filter fun c : Fin 6 => v ∈ ctx.A c := fun c hc =>
            mem_filter.mpr ⟨mem_univ _, (hall_Aeq c hc).1.symm ▸ hv0⟩
          exact (by omega : 3 ≤ U_L.card).trans (card_le_card hsub)
        rw [ctx.Adeg v (ctx.Asub c₀ hv0), if_neg hvs] at hdeg3
        have hv9 : ctx.d2 v ≤ 9 := by
          by_contra h10
          have hpos : 1 ≤ (ctx.P.filter fun x => 10 ≤ ctx.d2 x).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c₀ hv0, by omega⟩⟩
          omega
        rcases ctx.types v (ctx.Asub c₀ hv0) with ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨h4, _, _⟩ | ⟨_, _, d2⟩ <;> first | exact h4 | omega
      obtain ⟨c1, hc1er⟩ := card_pos.mp (show 0 < (U_L.erase c₀).card by rw [card_erase_of_mem hc₀, hUL3]; omega)
      have hne10 : c1 ≠ c₀ := (mem_erase.mp hc1er).1
      have hc1UL : c1 ∈ U_L := mem_of_mem_erase hc1er
      have hF1 : ((ctx.A c₀).filter fun v => ctx.d4 v = 1).card = 4 := by rw [filter_true_of_mem hA0_P10, hL4]
      exact ctx.no_two_light_w4_bonus0_contra hne10.symm hw4 (hall8 c1 hc1UL).2
        (fun v hv0 => ⟨(hall_Aeq c₀ hc₀).2 v hv0, (hall_Aeq c1 hc1UL).2 v hv0⟩)
        (Or.inl (by omega))

/-- Stage 2, Case 3: no stuck `U_L ⊆ Light` can have `∀ c ∈ U_L, W c = 9`. -/
private lemma light_peel_all_W9 (ctx : Ctx) {U_L : Finset (Fin 6)}
    (hULsub : U_L ⊆ ctx.Light) (hULne : U_L.Nonempty)
    (hall_stuck : ∀ c ∈ U_L, ¬ ctx.CanLast (ctx.Heavy ∪ U_L) c)
    (hall9 : ∀ c ∈ U_L, ctx.W c = 9) : False := by
  let U := ctx.Heavy ∪ U_L
  let R_L := ctx.Light \ U_L
  have hdisj_HL : Disjoint ctx.Heavy ctx.Light := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu_HL : ctx.Heavy ∪ ctx.Light = univ := by
    ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases ctx.w_dichotomy x with hL | hH; exact Or.inr hL; exact Or.inl hH
  have hdisj_UR : Disjoint U_L R_L := disjoint_sdiff_self_right
  have hu_UR : U_L ∪ R_L = ctx.Light := union_sdiff_of_subset hULsub
  obtain ⟨c1, hc1UL⟩ := hULne
  have hc1L : c1 ∈ ctx.Light := hULsub hc1UL
  have hw1_le4 : ctx.w c1 ≤ 4 := (mem_filter.mp hc1L).2
  have hW1_9 : ctx.W c1 = 9 := hall9 c1 hc1UL
  have hL1_ge5 : 5 ≤ (ctx.A c1).card := by dsimp only [W] at hW1_9; omega
  have hP5 : 5 ≤ ctx.P.card := hL1_ge5.trans (card_le_card (ctx.Asub c1))
  have hw0_le2 := ctx.w0_le2_of_Pge5 hP5
  have hall6 : ∀ c : Fin 6, 6 ≤ ctx.W c := fun c => ctx.W_ge6_of_L5 hL1_ge5 (by omega)
  have hH_ge7 : ∀ h ∈ ctx.Heavy, 7 ≤ ctx.W h ∧ (ctx.w h = 6 → 8 ≤ ctx.W h) := fun h hh =>
    ctx.heavy_W_ge_of_light_W9 hw1_le4 (by omega) h hh
  have h47 := ctx.sumW_le47
  have hLH6 := ctx.light_add_heavy
  have hd_ge3 := ctx.light_ge3
  -- Partition R_L into R_low (W <= 7) and R_hi (W >= 8)
  let R_low := R_L.filter fun c' => ctx.W c' ≤ 7
  let R_hi := R_L.filter fun c' => 8 ≤ ctx.W c'
  have hdisj_lh : Disjoint R_low R_hi := disjoint_left.mpr fun x h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu_lh : R_low ∪ R_hi = R_L := by
    ext x; simp only [R_low, R_hi, mem_union, mem_filter]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun h => by by_cases h7 : ctx.W x ≤ 7; exact Or.inl ⟨h, h7⟩; exact Or.inr ⟨h, by omega⟩⟩
  have hcard_tot : U_L.card + R_hi.card + R_low.card + ctx.Heavy.card = 6 := by
    have h1 := ctx.light_add_heavy
    have h2 : U_L.card + R_L.card = ctx.Light.card := by rw [← card_union_of_disjoint hdisj_UR, hu_UR]
    have h3 : R_low.card + R_hi.card = R_L.card := by rw [← card_union_of_disjoint hdisj_lh, hu_lh]
    omega
  -- Sum W lower bound: 9 * k_in + 8 * k_hi + 6 * k_low + 7 * f <= sum W <= 47!
  have hM_le : 9 * U_L.card + 8 * R_hi.card + 6 * R_low.card + 7 * ctx.Heavy.card ≤ ∑ x : Fin 6, ctx.W x := by
    rw [← hu_HL, sum_union hdisj_HL, ← hu_UR, sum_union hdisj_UR, ← hu_lh, sum_union hdisj_lh]
    have h1 : 9 * U_L.card ≤ ∑ x ∈ U_L, ctx.W x := by
      calc 9 * U_L.card = ∑ _x ∈ U_L, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
    have h2 : 8 * R_hi.card ≤ ∑ x ∈ R_hi, ctx.W x := by
      calc 8 * R_hi.card = ∑ _x ∈ R_hi, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ R_hi, ctx.W x := sum_le_sum fun x hx => (mem_filter.mp hx).2
    have h3 : 6 * R_low.card ≤ ∑ x ∈ R_low, ctx.W x := by
      calc 6 * R_low.card = ∑ _x ∈ R_low, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ R_low, ctx.W x := sum_le_sum fun x _ => hall6 x
    have h4 : 7 * ctx.Heavy.card ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
      calc 7 * ctx.Heavy.card = ∑ _x ∈ ctx.Heavy, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ ctx.Heavy, ctx.W x := sum_le_sum fun x hx => (hH_ge7 x hx).1
    omega
  -- Key intersection lower bounds for ANY c ∈ U_L and c' ∈ R_L:
  have hinter_low : ∀ c ∈ U_L, ∀ c' ∈ R_low,
      ctx.A c \ ctx.A c' ⊆ ctx.P ∩ ctx.S c' ∧
      (ctx.w c' = 3 → (ctx.A c).card - 2 ≤ (ctx.A c ∩ ctx.A c').card) ∧
      (ctx.w c' = 4 → (ctx.A c).card - 3 ≤ (ctx.A c ∩ ctx.A c').card) ∧
      (ctx.A c).card - 3 ≤ (ctx.A c ∩ ctx.A c').card := by
    intro c hc c' hc'
    have hc'R : c' ∈ R_L := (mem_filter.mp hc').1
    have hW'7 : ctx.W c' ≤ 7 := (mem_filter.mp hc').2
    have hWc9 : ctx.W c = 9 := hall9 c hc
    have hw'4 : ctx.w c' ≤ 4 := (mem_filter.mp (mem_sdiff.mp hc'R).1).2
    have hsub : ctx.A c \ ctx.A c' ⊆ ctx.P ∩ ctx.S c' := fun v hv => by
      obtain ⟨hvc, hvn'⟩ := mem_sdiff.mp hv
      refine mem_inter.mpr ⟨ctx.Asub c hvc, ?_⟩
      by_contra hvnS'
      have hd8 : 8 ≤ ctx.d2 v := (mem_filter.mp (ctx.Asub c hvc)).2
      have hsw := (ctx.swap_of_not_mem hvc hvn' hvnS' (by omega)).1
      omega
    have hsd := card_inter_add_card_sdiff (ctx.A c) (ctx.A c')
    have hle := card_le_card hsub
    refine ⟨hsub, fun h3 => by have := (ctx.S_inter_P_le_of_w3 c' h3).trans hw0_le2; omega,
      fun h4 => by have := ctx.S_inter_P_le_of_w4 c' h4; omega, ?_⟩
    by_cases h3 : ctx.w c' = 3
    · have := (ctx.S_inter_P_le_of_w3 c' h3).trans hw0_le2; omega
    · have hw'3 := ctx.w_ge3 c'; have := ctx.S_inter_P_le_of_w4 c' (by omega); omega
  have hinter_hi : ∀ c ∈ U_L, ∀ c' ∈ R_hi,
      (ctx.A c).card + (ctx.A c').card - ctx.P.card ≤ (ctx.A c ∩ ctx.A c').card := fun c _ c' _ => by
    have h1 := card_union_add_card_inter (ctx.A c) (ctx.A c')
    have h2 := card_le_card (union_subset (ctx.Asub c) (ctx.Asub c'))
    omega
  -- Key sum of futU identity for c ∈ U_L:
  have hsum_fut_eq : ∀ c ∈ U_L, ∑ v ∈ ctx.A c, ctx.futU U v = ∑ c' ∈ R_L, (ctx.A c ∩ ctx.A c').card := fun c _ => by
    have hU_compl : univ \ U = R_L := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, U, R_L, mem_union, not_or]
      constructor
      · rintro ⟨hnH, hnUL⟩
        rcases ctx.w_dichotomy x with hL | hH
        · exact ⟨mem_filter.mpr ⟨mem_univ _, hL⟩, hnUL⟩
        · exact absurd (show x ∈ ctx.Heavy from mem_filter.mpr ⟨mem_univ _, hH⟩) hnH
      · rintro ⟨hL, hnUL⟩
        exact ⟨fun hH => disjoint_left.mp hdisj_HL hH hL, hnUL⟩
    calc ∑ v ∈ ctx.A c, ctx.futU U v
        = ∑ v ∈ ctx.A c, ∑ c' ∈ R_L, if v ∈ ctx.A c' then 1 else 0 := sum_congr rfl fun v _ => by
            dsimp only [futU]; rw [hU_compl, sum_boole, Nat.cast_id]
      _ = ∑ c' ∈ R_L, ∑ v ∈ ctx.A c, if v ∈ ctx.A c' then 1 else 0 := sum_comm
      _ = ∑ c' ∈ R_L, (ctx.A c ∩ ctx.A c').card := sum_congr rfl fun c' _ => by
            rw [sum_boole, Nat.cast_id, filter_mem_eq_inter]
  -- Key stuck_char upper bound on sum of futU for c ∈ U_L:
  -- If sum_fut > R_L.card, then ∀ v ∈ A c, gain v <= 1 (so sum_fut + 1_{s ∈ A c} <= (A c).card)!
  have hstuck_sum : ∀ c ∈ U_L,
      (∑ v ∈ ctx.A c, ctx.futU U v) ≤ R_L.card ∨
      ((∀ v ∈ ctx.A c, ctx.bonus v c + ctx.futU U v + (if v = ctx.s then 1 else 0) ≤ 1) ∧
       (∑ v ∈ ctx.A c, ctx.futU U v) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ (ctx.A c).card) := fun c hc => by
    let g := fun v => ctx.bonus v c + ctx.futU U v + if v = ctx.s then 1 else 0
    have hst := stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA U c v) g
      (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hall_stuck c hc)
    rcases hst.2.2.2 (hall9 c hc) with hle1 | hall1
    · left
      have hU_compl : univ \ U = R_L := by
        ext x; simp only [mem_sdiff, mem_univ, true_and, U, R_L, mem_union, not_or]
        exact ⟨fun ⟨hnH, hnUL⟩ => ⟨by rcases ctx.w_dichotomy x with hL | hH; exact mem_filter.mpr ⟨mem_univ _, hL⟩; exact absurd (show x ∈ ctx.Heavy from mem_filter.mpr ⟨mem_univ _, hH⟩) hnH, hnUL⟩,
          fun ⟨hL, hnUL⟩ => ⟨fun hH => disjoint_left.mp hdisj_HL hH hL, hnUL⟩⟩
      have hfut_le_R : ∀ v, ctx.futU U v ≤ R_L.card := fun v => by
        dsimp only [futU]; rw [hU_compl]; exact card_le_card (filter_subset _ _)
      have hpt : ∀ v ∈ ctx.A c, ctx.futU U v ≤ if 1 ≤ g v then R_L.card else 0 := fun v _ => by
        split_ifs with h1; exact hfut_le_R v; dsimp only [g] at h1; omega
      calc ∑ v ∈ ctx.A c, ctx.futU U v
          ≤ ∑ v ∈ ctx.A c, (if 1 ≤ g v then R_L.card else 0) := sum_le_sum hpt
        _ = ((ctx.A c).filter fun v => 1 ≤ g v).card * R_L.card := by rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
        _ ≤ 1 * R_L.card := Nat.mul_le_mul_right _ hle1
        _ = R_L.card := one_mul _
    · right
      refine ⟨hall1, ?_⟩
      have hpt : ∀ v ∈ ctx.A c, ctx.futU U v + (if v = ctx.s then 1 else 0) ≤ 1 := fun v hv => by
        have := hall1 v hv; dsimp only [g] at this; omega
      have hs := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hs
      have hite : ∑ v ∈ ctx.A c, (if v = ctx.s then 1 else 0) = if ctx.s ∈ ctx.A c then 1 else 0 := by
        rw [sum_boole, Nat.cast_id]
        split_ifs with hm
        · have heq : ((ctx.A c).filter fun v => v = ctx.s) = {ctx.s} := by
            ext v; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hm, h⟩⟩
          rw [heq, card_singleton]
        · have heq : ((ctx.A c).filter fun v => v = ctx.s) = ∅ := by ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hv heq; exact hm (heq ▸ hv)
          rw [heq, card_empty]
      omega
  -- Now bound k_in <= 3 (else 4*9 + 2*6 = 48 > 47) and k_low <= 2 (else sum_fut >= 3*(L1-3) > L1 and > R_L.card)!
  have hkin_le3 : U_L.card ≤ 3 := by omega
  have hkin_pos : 1 ≤ U_L.card := card_pos.mpr ⟨c1, hc1UL⟩
  -- Compute a universal lower bound on sum_fut for c1:
  have hsf_lb : (ctx.A c1).card - 3 ≤ 3 ∧
      R_low.card * ((ctx.A c1).card - 3) + R_hi.card * ((ctx.A c1).card + 4 - ctx.P.card) ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
    have hL1_le6 : (ctx.A c1).card ≤ 6 := by have := ctx.w_ge3 c1; dsimp only [W] at hW1_9; omega
    refine ⟨by omega, ?_⟩
    rw [hsum_fut_eq c1 hc1UL, ← hu_lh, sum_union hdisj_lh]
    have h1 : R_low.card * ((ctx.A c1).card - 3) ≤ ∑ c' ∈ R_low, (ctx.A c1 ∩ ctx.A c').card := by
      calc R_low.card * ((ctx.A c1).card - 3) = ∑ _c' ∈ R_low, ((ctx.A c1).card - 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ c' ∈ R_low, (ctx.A c1 ∩ ctx.A c').card := sum_le_sum fun c' hc' => (hinter_low c1 hc1UL c' hc').2.2.2
    have h2 : R_hi.card * ((ctx.A c1).card + 4 - ctx.P.card) ≤ ∑ c' ∈ R_hi, (ctx.A c1 ∩ ctx.A c').card := by
      calc R_hi.card * ((ctx.A c1).card + 4 - ctx.P.card) = ∑ _c' ∈ R_hi, ((ctx.A c1).card + 4 - ctx.P.card) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ c' ∈ R_hi, (ctx.A c1 ∩ ctx.A c').card := sum_le_sum fun c' hc' => by
            have hW'8 : 8 ≤ ctx.W c' := (mem_filter.mp hc').2
            have hw'4 : ctx.w c' ≤ 4 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hc').1).1).2
            have hL'4 : 4 ≤ (ctx.A c').card := by dsimp only [W] at hW'8; omega
            have hi := hinter_hi c1 hc1UL c' hc'; omega
    omega
  have hsf_ge : R_low.card * ((ctx.A c1).card - 3) + R_hi.card * ((ctx.A c1).card + 4 - ctx.P.card) ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := hsf_lb.2
  have hP_le7 : ctx.P.card ≤ 7 := by have := ctx.Pcard_le; have := ctx.n3_rng; omega
  have hL1_le6 : (ctx.A c1).card ≤ 6 := by have := ctx.w_ge3 c1; dsimp only [W] at hW1_9; omega
  have hRL_card : R_L.card = R_low.card + R_hi.card := by rw [← hu_lh, card_union_of_disjoint hdisj_lh]
  -- Kill R_L.card >= 3 immediately!
  -- Wait: for EVERY c' ∈ R_low, term >= L1 - 3 >= 2; for EVERY c' ∈ R_hi, term >= L1 + 4 - P >= L1 - 3 >= 2 (since P <= 7)!
  -- So sum_fut >= R_L.card * (L1 - 3)!
  -- If R_L.card >= 3: sum_fut >= 3*(L1 - 3) > R_L.card (since 2*R_L > R_L) AND 3*(L1 - 3) > L1 (since 6 > 5, 9 > 6)!
  have hRL_le2 : R_L.card ≤ 2 := by
    by_contra hge3
    have hge_2RL : R_L.card * ((ctx.A c1).card - 3) ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
      have h1 : (ctx.A c1).card - 3 ≤ (ctx.A c1).card + 4 - ctx.P.card := by omega
      have h2 : R_hi.card * ((ctx.A c1).card - 3) ≤ R_hi.card * ((ctx.A c1).card + 4 - ctx.P.card) := Nat.mul_le_mul_left _ h1
      rw [hRL_card, add_mul]; omega
    rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩
    · have : R_L.card * 2 ≤ R_L.card * ((ctx.A c1).card - 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have : 3 * ((ctx.A c1).card - 3) ≤ R_L.card * ((ctx.A c1).card - 3) := Nat.mul_le_mul_right _ (by omega)
      omega
  -- Now R_L.card ∈ {0, 1, 2}! Split on R_L.card = 0, 1, 2!
  have hsum_w := ctx.sum_w_eq; rw [← hu_HL, sum_union hdisj_HL] at hsum_w
  have hHeavy_sum_ge_w : ∑ h ∈ ctx.Heavy, ctx.w h ≤ ∑ h ∈ ctx.Heavy, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
  -- Also whenever f = 3 (n3 = 4, d = 3, |P| = 5): every light c ∈ U_L has w = 4 (L = 5), and if ∑_Light w = 12 then sum_Heavy W >= 22!
  have hf3_sumH22 : ctx.Heavy.card = 3 → ∑ cL ∈ ctx.Light, ctx.w cL = 12 → 22 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := fun hf3 hLw12 => by
    have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
    have hHw20 : ∑ h ∈ ctx.Heavy, ctx.w h = 20 := by omega
    have hex6 : ∃ h ∈ ctx.Heavy, ctx.w h = 6 := by
      by_contra hno; push Not at hno
      have h21 : 21 ≤ ∑ h ∈ ctx.Heavy, ctx.w h := by
        calc 21 = ∑ _h ∈ ctx.Heavy, 7 := by rw [sum_const, hf3]; rfl
          _ ≤ ∑ h ∈ ctx.Heavy, ctx.w h := sum_le_sum fun h hh => by have := (mem_filter.mp hh).2; have := hno h hh; omega
      omega
    obtain ⟨h6, hh6H, hwh6⟩ := hex6
    have hWh6_8 := (hH_ge7 h6 hh6H).2 hwh6
    rw [← insert_erase hh6H, sum_insert (notMem_erase h6 _)]
    have hr : ∑ h ∈ ctx.Heavy.erase h6, ctx.w h ≤ ∑ h ∈ ctx.Heavy.erase h6, ctx.W h := sum_le_sum fun _ _ => Nat.le_add_right _ _
    have hsw2 : ∑ h ∈ ctx.Heavy.erase h6, ctx.w h = 14 := by
      rw [← insert_erase hh6H, sum_insert (notMem_erase h6 _)] at hHw20; omega
    omega
  -- Case split on R_L.card = 0, 1, 2:
  by_cases hRL0 : R_L.card = 0
  · -- R_L = ∅ => U_L = Light, k_in = d = 3 (since k_in <= 3 and d >= 3), f = 3, n3 = 4, |P| = 5!
    have hd3 : ctx.Light.card = 3 := by omega
    have hf3 : ctx.Heavy.card = 3 := by omega
    have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
    have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
    have hUL_eq : U_L = ctx.Light := by
      have := card_sdiff_add_card_eq_card hULsub; change R_L.card + U_L.card = ctx.Light.card at this
      exact eq_of_subset_of_card_le hULsub (by omega)
    have hall_L4 : ∀ cL ∈ ctx.Light, ctx.w cL = 4 := fun cL hcL => by
      have h9 := hall9 cL (hUL_eq.symm ▸ hcL)
      have h4 := (mem_filter.mp hcL).2; have h3 := ctx.w_ge3 cL
      have := card_le_card (ctx.Asub cL); dsimp only [W] at h9; omega
    have hLw12 : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
      calc ∑ cL ∈ ctx.Light, ctx.w cL = ∑ _cL ∈ ctx.Light, 4 := sum_congr rfl hall_L4
        _ = 12 := by rw [sum_const, hd3]; rfl
    have hH22 := hf3_sumH22 hf3 hLw12
    have hL27 : 27 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
      calc 27 = ∑ _cL ∈ ctx.Light, 9 := by rw [sum_const, hd3]; rfl
        _ ≤ ∑ cL ∈ ctx.Light, ctx.W cL := sum_le_sum fun x hx => (hall9 x (hUL_eq.symm ▸ hx)).ge
    rw [← hu_HL, sum_union hdisj_HL] at h47; omega
  · by_cases hRL1 : R_L.card = 1
    · -- R_L = {c_out}, k_in = d - 1 ∈ {2, 3} (f ∈ {2, 3})!
      obtain ⟨c_out, hRL_eq⟩ := card_eq_one.mp hRL1
      have hc_outR : c_out ∈ R_L := hRL_eq ▸ mem_singleton_self c_out
      have hc_outL : c_out ∈ ctx.Light := (mem_sdiff.mp hc_outR).1
      by_cases hf2 : ctx.Heavy.card = 2
      · -- f = 2, d = 4, k_in = 3, R_L = {c_out}: M = 27 + W c_out + 14 >= 47 => W c_out = 6 (R_low), sum W = 47, n3 = 3!
        have hn3_3 : ctx.n3 = 3 := by
          by_contra hne3
          have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
          have hLw16 : ∑ cL ∈ ctx.Light, ctx.w cL ≤ 16 := by
            calc ∑ cL ∈ ctx.Light, ctx.w cL ≤ ∑ _cL ∈ ctx.Light, 4 := sum_le_sum fun x hx => (mem_filter.mp hx).2
              _ = 16 := by rw [sum_const, show ctx.Light.card = 4 by omega]; rfl
          have hL33 : 33 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
            rw [← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton]
            have h27 : 27 ≤ ∑ x ∈ U_L, ctx.W x := by
              calc 27 = ∑ _x ∈ U_L, 9 := by rw [sum_const, show U_L.card = 3 by omega]; rfl
                _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
            have := hall6 c_out; omega
          rw [← hu_HL, sum_union hdisj_HL] at h47; omega
        have hP5_eq : ctx.P.card = 5 := by
          by_contra hne5
          have hP6 : ctx.P.card = 6 := by have := ctx.Pcard_le; omega
          have h46 := ctx.n3_3_P6 hn3_3 hP6; omega
        -- M = 47 forces sum W = 47, W c_out = 6, W h = 7 (L h = 0 for both h ∈ Heavy, since w h = 6 => W h >= 8)!
        -- By n3_3_P5_47, P00 = {s}, need s = 5, but L h = 0 for both heavy colors => need s <= 4!
        have hsum47 : ∑ x : Fin 6, ctx.W x = 47 := by omega
        have hW_out6 : ctx.W c_out = 6 := by
          have : R_hi.card = 0 := by omega
          have : R_low.card = 1 := by omega
          by_contra hne6
          have h7 : 7 ≤ ctx.W c_out := by have := hall6 c_out; omega
          rw [← hu_HL, sum_union hdisj_HL, ← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton] at h47
          have h27 : 27 ≤ ∑ x ∈ U_L, ctx.W x := by
            calc 27 = ∑ _x ∈ U_L, 9 := by rw [sum_const, show U_L.card = 3 by omega]; rfl
              _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
          have h14 : 14 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
            calc 14 = ∑ _x ∈ ctx.Heavy, 7 := by rw [sum_const, hf2]; rfl
              _ ≤ ∑ x ∈ ctx.Heavy, ctx.W x := sum_le_sum fun x hx => (hH_ge7 x hx).1
          omega
        have hH_L0 : ∀ h ∈ ctx.Heavy, (ctx.A h).card = 0 := fun h hh => by
          have hW7 : ctx.W h = 7 := by
            by_contra hne7
            have h8 : 8 ≤ ctx.W h := by have := (hH_ge7 h hh).1; omega
            rw [← hu_HL, sum_union hdisj_HL, ← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton] at h47
            have h27 : 27 ≤ ∑ x ∈ U_L, ctx.W x := by
              calc 27 = ∑ _x ∈ U_L, 9 := by rw [sum_const, show U_L.card = 3 by omega]; rfl
                _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
            have h15 : 15 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
              rw [← insert_erase hh, sum_insert (notMem_erase h _)]
              have hr : 7 ≤ ∑ x ∈ ctx.Heavy.erase h, ctx.W x := by
                calc 7 = ∑ _x ∈ ctx.Heavy.erase h, 7 := by rw [sum_const, card_erase_of_mem hh, hf2]; rfl
                  _ ≤ ∑ x ∈ ctx.Heavy.erase h, ctx.W x := sum_le_sum fun x hx => (hH_ge7 x (mem_of_mem_erase hx)).1
              omega
            omega
          have hw7 : 7 ≤ ctx.w h := by
            by_contra hlt
            have h6 : ctx.w h = 6 := by have := (mem_filter.mp hh).2; omega
            have := (hH_ge7 h hh).2 h6; omega
          dsimp only [W] at hW7; omega
        have h00 := ctx.n3_3_P5_47 hn3_3 hP5_eq hsum47
        obtain ⟨v0, hv0f⟩ := card_pos.mp (by omega : 0 < (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 0).card)
        have hv0P := (mem_filter.mp hv0f).1
        have hv0_d2 : ctx.d2 v0 = 12 := by
          have ⟨a, b⟩ := (mem_filter.mp hv0f).2
          rcases ctx.types v0 hv0P with ⟨_, _, d2⟩ | ⟨_, c, _⟩ | ⟨c, _, _⟩ | ⟨_, c, _⟩ <;> omega
        have hs_d2 : ctx.d2 ctx.s = 12 := by
          have := ctx.smax v0 hv0P
          rcases ctx.types ctx.s ctx.hsP with ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨_, _, d2⟩ <;> omega
        have hsub : (univ.filter fun c : Fin 6 => ctx.s ∈ ctx.A c) ⊆ ctx.Light := fun c hc => by
          rcases ctx.w_dichotomy c with hL | hH
          · exact mem_filter.mpr ⟨mem_univ _, hL⟩
          · exfalso; have h0 := hH_L0 c (mem_filter.mpr ⟨mem_univ _, hH⟩)
            have h1 : 1 ≤ (ctx.A c).card := card_pos.mpr ⟨ctx.s, (mem_filter.mp hc).2⟩; omega
        have hle4 := card_le_card hsub
        rw [ctx.Adeg ctx.s ctx.hsP, if_pos rfl, hs_d2] at hle4; omega
      · -- f = 3, d = 3, k_in = 2, n3 = 4, |P| = 5, R_L = {c_out}!
        have hf3 : ctx.Heavy.card = 3 := by have := ctx.light_ge3; omega
        have hd3 : ctx.Light.card = 3 := by omega
        have hUL2 : U_L.card = 2 := by omega
        have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
        have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
        -- Both colors in U_L have w = 4, L = 5, A c = P!
        have hUL_char : ∀ c ∈ U_L, ctx.w c = 4 ∧ (ctx.A c).card = 5 ∧ ctx.A c = ctx.P := fun c hc => by
          have h9 := hall9 c hc
          have h4 := (mem_filter.mp (hULsub hc)).2; have h3 := ctx.w_ge3 c
          have hle5 := card_le_card (ctx.Asub c)
          have hw4 : ctx.w c = 4 := by dsimp only [W] at h9; omega
          have hL5 : (ctx.A c).card = 5 := by dsimp only [W] at h9; omega
          exact ⟨hw4, hL5, eq_of_subset_of_card_le (ctx.Asub c) (by omega)⟩
        obtain ⟨c2, hc2er⟩ := card_pos.mp (show 0 < (U_L.erase c1).card by rw [card_erase_of_mem hc1UL, hUL2]; omega)
        have hne21 : c2 ≠ c1 := (mem_erase.mp hc2er).1
        have hc2UL : c2 ∈ U_L := mem_of_mem_erase hc2er
        have hAc1_P := (hUL_char c1 hc1UL).2.2
        have hAc2_P := (hUL_char c2 hc2UL).2.2
        -- Note: c_out has L c_out >= 2 (since W c_out >= 6 and w c_out <= 4), so sum_fut on c1 = L c_out >= 2 > 1 = R_L.card!
        have hLout_ge2 : 2 ≤ (ctx.A c_out).card := by
          have := hall6 c_out; have := (mem_filter.mp hc_outL).2; dsimp only [W] at *; omega
        have hsf_eq_out : ∀ c ∈ U_L, ∑ v ∈ ctx.A c, ctx.futU U v = (ctx.A c_out).card := fun c hc => by
          rw [hsum_fut_eq c hc, hRL_eq, sum_singleton, (hUL_char c hc).2.2, inter_eq_right.mpr (ctx.Asub c_out)]
        -- By hstuck_sum on c1 and c2: ∀ v ∈ P, bonus v c1 + futU U v + 1_{v=s} <= 1 AND same for c2!
        have hgain_le1 : ∀ c ∈ U_L, ∀ v ∈ ctx.P,
            ctx.bonus v c + ctx.futU U v + (if v = ctx.s then 1 else 0) ≤ 1 := fun c hc => by
          rcases hstuck_sum c hc with hle1 | ⟨hall1, _⟩
          · rw [hsf_eq_out c hc] at hle1; omega
          · intro v hv; exact hall1 v ((hUL_char c hc).2.2.symm ▸ hv)
        have hsnOut : ctx.s ∉ ctx.A c_out := fun hm => by
          have hc_out_nU : c_out ∉ U := fun m => by
            rcases mem_union.mp m with hH | hUL
            · exact disjoint_left.mp hdisj_HL hH hc_outL
            · exact (mem_sdiff.mp hc_outR).2 hUL
          have hfut1 : 1 ≤ ctx.futU U ctx.s := card_pos.mpr ⟨c_out, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc_out_nU⟩, hm⟩⟩
          have h1 := hgain_le1 c1 hc1UL ctx.s ctx.hsP; rw [if_pos rfl] at h1; omega
        -- Hence L c_out <= 4, so W c_out <= 8; in fact if W c_out = 8 then w c_out = 4, L c_out = 4 => ∑_Light w = 12 => sum_Heavy W >= 22 => 18 + 8 + 22 = 48 > 47!
        have hLout_le4 : (ctx.A c_out).card ≤ 4 := by
          have hsub : ctx.A c_out ⊆ ctx.P.erase ctx.s := fun v hv => mem_erase.mpr ⟨fun h => hsnOut (h ▸ hv), ctx.Asub c_out hv⟩
          have := card_le_card hsub; rw [card_erase_of_mem (show ctx.s ∈ ctx.P from ctx.hsP)] at this; omega
        have hWout_le7 : ctx.W c_out ≤ 7 := by
          by_contra h8
          have hwout4 : ctx.w c_out = 4 := by have := (mem_filter.mp hc_outL).2; dsimp only [W] at h8; omega
          have hLw12 : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
            rw [← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton]
            have h8' : ∑ x ∈ U_L, ctx.w x = 8 := by
              calc ∑ x ∈ U_L, ctx.w x = ∑ _x ∈ U_L, 4 := sum_congr rfl fun x hx => (hUL_char x hx).1
                _ = 8 := by rw [sum_const, hUL2]; rfl
            omega
          have hH22 := hf3_sumH22 hf3 hLw12
          rw [← hu_HL, sum_union hdisj_HL, ← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton] at h47
          have h18 : ∑ x ∈ U_L, ctx.W x = 18 := by
            calc ∑ x ∈ U_L, ctx.W x = ∑ _x ∈ U_L, 9 := sum_congr rfl hall9
              _ = 18 := by rw [sum_const, hUL2]; rfl
          omega
        -- Therefore c_out ∈ R_low! So P \ A c_out ⊆ S c_out, in particular s ∈ S c_out!
        have hc_out_low : c_out ∈ R_low := mem_filter.mpr ⟨hc_outR, hWout_le7⟩
        have hs_in_Sout : ctx.s ∈ ctx.S c_out := by
          have hsub := (hinter_low c1 hc1UL c_out hc_out_low).1
          rw [hAc1_P] at hsub
          exact (mem_inter.mp (hsub (mem_sdiff.mpr ⟨ctx.hsP, hsnOut⟩))).2
        -- Bonus = 0 for both c1, c2 on every v ∈ insert s (A c_out)!
        have hbonus0_F : ∀ v ∈ insert ctx.s (ctx.A c_out), ctx.bonus v c1 = 0 ∧ ctx.bonus v c2 = 0 := fun v hv => by
          rcases mem_insert.mp hv with rfl | hvout
          · have h1 := hgain_le1 c1 hc1UL ctx.s ctx.hsP; rw [if_pos rfl] at h1
            have h2 := hgain_le1 c2 hc2UL ctx.s ctx.hsP; rw [if_pos rfl] at h2
            exact ⟨by omega, by omega⟩
          · have hc_out_nU : c_out ∉ U := fun m => by
              rcases mem_union.mp m with hH | hUL
              · exact disjoint_left.mp hdisj_HL hH hc_outL
              · exact (mem_sdiff.mp hc_outR).2 hUL
            have hfut1 : 1 ≤ ctx.futU U v := card_pos.mpr ⟨c_out, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc_out_nU⟩, hvout⟩⟩
            have h1 := hgain_le1 c1 hc1UL v (ctx.Asub c_out hvout)
            have h2 := hgain_le1 c2 hc2UL v (ctx.Asub c_out hvout)
            exact ⟨by omega, by omega⟩
        -- Split on w c_out = 4 vs w c_out = 3!
        by_cases hwout4 : ctx.w c_out = 4
        · -- w c_out = 4: s ∈ S c_out => d4 s = 1 (s = (1,0)), so |P_{>=10}| = 0!
          -- And |P02| = 0 (else sum W <= 45 vs 18 + 6 + 22 = 46)!
          -- So A c_out ⊆ P10, and picking v ∈ A c_out gives Q_v ≠ Q_out both disjoint from Q_1, Q_2!
          have hs_d4_1 : ctx.d4 ctx.s = 1 := by
            rcases ctx.types ctx.s ctx.hsP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨h4, _, _⟩ | ⟨a, _, _⟩
            · exact absurd hs_in_Sout (ctx.not_mem_S_of_d4_zero_w4 a hwout4)
            · exact absurd hs_in_Sout (ctx.not_mem_S_of_d4_zero_w4 a hwout4)
            · exact h4
            · exact absurd hs_in_Sout (ctx.not_mem_S_of_d4_zero_w4 a hwout4)
          have hno10 : (ctx.P.filter fun v => 10 ≤ ctx.d2 v).card = 0 := by
            rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro v hv
            have hsm := ctx.smax v (mem_filter.mp hv).1; have h10 := (mem_filter.mp hv).2
            rcases ctx.types ctx.s ctx.hsP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, d2⟩ | ⟨a, _, _⟩ <;> omega
          have hLw12 : ∑ cL ∈ ctx.Light, ctx.w cL = 12 := by
            rw [← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton]
            have h8' : ∑ x ∈ U_L, ctx.w x = 8 := by
              calc ∑ x ∈ U_L, ctx.w x = ∑ _x ∈ U_L, 4 := sum_congr rfl fun x hx => (hUL_char x hx).1
                _ = 8 := by rw [sum_const, hUL2]; rfl
            omega
          have hH22 := hf3_sumH22 hf3 hLw12
          have h02_0 : (ctx.P.filter fun v => ctx.d4 v = 0 ∧ ctx.d3 v = 2).card = 0 := by
            by_contra hne0
            have h45 := ctx.n3_4_P5_no10_02 hn3_4 hP5_eq hno10 (by omega)
            rw [← hu_HL, sum_union hdisj_HL, ← hu_UR, sum_union hdisj_UR, hRL_eq, sum_singleton] at h45
            have h18 : ∑ x ∈ U_L, ctx.W x = 18 := by
              calc ∑ x ∈ U_L, ctx.W x = ∑ _x ∈ U_L, 9 := sum_congr rfl hall9
                _ = 18 := by rw [sum_const, hUL2]; rfl
            have := hall6 c_out; omega
          -- Pick v ∈ A c_out (nonempty since L c_out >= 2); v has d4 v = 1 and v ∉ S c_out = Q_out, so Q_v ≠ Q_out!
          obtain ⟨v, hvout⟩ := card_pos.mp (by omega : 0 < (ctx.A c_out).card)
          have hv_d4 : ctx.d4 v = 1 := by
            rcases ctx.types v (ctx.Asub c_out hvout) with ⟨_, _, d2⟩ | ⟨_, _, d2⟩ | ⟨h4, _, _⟩ | ⟨a, b, _⟩
            · exfalso; have hpos : 1 ≤ (ctx.P.filter fun x => 10 ≤ ctx.d2 x).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c_out hvout, by omega⟩⟩; omega
            · exfalso; have hpos : 1 ≤ (ctx.P.filter fun x => 10 ≤ ctx.d2 x).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c_out hvout, by omega⟩⟩; omega
            · exact h4
            · exfalso; have hpos : 1 ≤ (ctx.P.filter fun x => ctx.d4 x = 0 ∧ ctx.d3 x = 2).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨ctx.Asub c_out hvout, a, b⟩⟩; omega
          -- Directly invoke no_two_disj_two_quads on (Q1, Q2) and (Q_out, Q_v)!
          have hQ_of_w4 : ∀ c : Fin 6, ctx.w c = 4 → ∃ Q ∈ ctx.L, Q.card = 4 ∧ ctx.S c = Q ∧ ∃ A : ↑ctx.L3, A.1 = Q ∧ ctx.c3 A = c := fun c hwc4 => by
            obtain ⟨A, hAeq⟩ := card_eq_one.mp (ctx.hlight_one c (by dsimp only [w] at hwc4; omega))
            have hAm : A ∈ ctx.L3.attach.filter fun X => ctx.c3 X = c := hAeq ▸ mem_singleton_self A
            have hSeq : ctx.S c = A.1 := by rw [ctx.hS_def c, hAeq, singleton_biUnion]
            have hALm : A.1 ∈ ctx.L.filter fun b => 3 ≤ b.card := by rw [← ctx.hL3_def]; exact A.2
            exact ⟨A.1, (mem_filter.mp hALm).1, by dsimp only [w] at hwc4; rw [← hSeq]; exact hwc4, hSeq, A, rfl, (mem_filter.mp hAm).2⟩
          obtain ⟨Q1, hQ1L, hQ14, hSQ1, A1, hA1e, hA1c⟩ := hQ_of_w4 c1 (hUL_char c1 hc1UL).1
          obtain ⟨Q2, hQ2L, hQ24, hSQ2, A2, hA2e, hA2c⟩ := hQ_of_w4 c2 (hUL_char c2 hc2UL).1
          obtain ⟨Qout, hQoL, hQo4, hSQo, _, _, _⟩ := hQ_of_w4 c_out hwout4
          obtain ⟨Qv, hQvf⟩ := card_pos.mp (by dsimp only [d4] at hv_d4; omega : 0 < (ctx.L.filter fun b => b.card = 4 ∧ v ∈ b).card)
          obtain ⟨hQvL, hQv4, hvQv⟩ := mem_filter.mp hQvf
          have hQ12 : Q1 ≠ Q2 := fun h => hne21.symm (hA1c.symm.trans ((congrArg ctx.c3 (Subtype.ext (hA1e.trans (h.trans hA2e.symm)))).trans hA2c))
          have hQov : Qout ≠ Qv := fun h => (ctx.Aval c_out v hvout).1 (hSQo.symm ▸ h ▸ hvQv)
          have hdisj_of_b0 : ∀ (Q E : Block13) (c : Fin 6) (x : Fin 13), E ∈ ctx.L → E.card = 4 → x ∈ E →
              ctx.S c = Q → ctx.bonus x c = 0 → Disjoint Q E := fun Q E c x hEL hE4 hxE hSQ hb0 => by
            rw [disjoint_comm]; by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨z, hzE, hzQ⟩ := hnd
            have hb1 : ctx.bonus x c = 1 := by
              dsimp only [bonus]; rw [if_pos ⟨E, hEL, by omega, hxE, ⟨z, mem_inter.mpr ⟨hzE, hSQ.symm ▸ hzQ⟩⟩⟩]
            omega
          exact no_two_disj_two_quads ctx.L ctx.hlin hQ1L hQ2L hQoL hQvL hQ14 hQ24 hQo4 hQv4 hQ12 hQov
            (hdisj_of_b0 Q1 Qout c1 ctx.s hQoL hQo4 (hSQo ▸ hs_in_Sout) hSQ1 (hbonus0_F ctx.s (mem_insert_self _ _)).1)
            (hdisj_of_b0 Q1 Qv c1 v hQvL hQv4 hvQv hSQ1 (hbonus0_F v (mem_insert_of_mem hvout)).1)
            (hdisj_of_b0 Q2 Qout c2 ctx.s hQoL hQo4 (hSQo ▸ hs_in_Sout) hSQ2 (hbonus0_F ctx.s (mem_insert_self _ _)).2)
            (hdisj_of_b0 Q2 Qv c2 v hQvL hQv4 hvQv hSQ2 (hbonus0_F v (mem_insert_of_mem hvout)).2)
        · -- w c_out = 3: s ∈ S c_out => d4 s = 0 (since a c_out = 0), so |W0| >= 1!
          -- Every v ∈ P \ A c_out is in S c_out, hence has d4 v = 0!
          have hwout3 : ctx.w c_out = 3 := by have := (mem_filter.mp hc_outL).2; have := ctx.w_ge3 c_out; omega
          have haout0 : ctx.a c_out = 0 := by have := ctx.w_eq c_out; omega
          have hSout_d4_0 : ∀ v ∈ ctx.P, v ∈ ctx.S c_out → ctx.d4 v = 0 := fun v hvP hvS => by
            rcases ctx.types v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
            · exact a
            · exact a
            · exfalso; have h0 := ctx.S_inter_P10_le c_out; rw [haout0] at h0
              have hpos : 1 ≤ ((ctx.P.filter fun u => ctx.d4 u = 1) ∩ ctx.S c_out).card :=
                card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hvP, a⟩, hvS⟩⟩; omega
            · exact a
          have hs_d4_0 : ctx.d4 ctx.s = 0 := hSout_d4_0 ctx.s ctx.hsP hs_in_Sout
          by_cases hw0_2 : 2 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card
          · -- |W0| >= 2 and |A c_out| >= 3 (since W c_out >= 6, w c_out = 3), so A c_out contains a (1,0) vertex!
            have hLout_ge3 : 3 ≤ (ctx.A c_out).card := by have := hall6 c_out; dsimp only [W] at *; omega
            have h1 : 1 ≤ ((ctx.A c_out).filter fun v => ctx.d4 v = 1).card := by
              by_contra h0
              have hsub : ctx.A c_out ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0 := fun v hv => by
                rcases ctx.types v (ctx.Asub c_out hv) with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
                · exact mem_filter.mpr ⟨mem_univ _, a⟩
                · exact mem_filter.mpr ⟨mem_univ _, a⟩
                · exfalso; have : 1 ≤ ((ctx.A c_out).filter fun u => ctx.d4 u = 1).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, a⟩⟩; omega
                · exact mem_filter.mpr ⟨mem_univ _, a⟩
              have := card_le_card hsub; omega
            exact ctx.no_two_light_w4_bonus0_contra hne21.symm (hUL_char c1 hc1UL).1 (hUL_char c2 hc2UL).1
              (fun v hv => hbonus0_F v (mem_insert_of_mem hv)) (Or.inr ⟨hw0_2, h1⟩)
          · -- |W0| = 1 => {s} = W0, so ALL 4 vertices of P \ {s} have d4 = 1, hence A c_out = P \ {s} (since P \ A c_out ⊆ S c_out ⊆ W0)!
            have hw0_1 : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card = 1 := by
              have h1 : 1 ≤ (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card := card_pos.mpr ⟨ctx.s, mem_filter.mpr ⟨mem_univ _, hs_d4_0⟩⟩
              omega
            have hAout_4 : ((ctx.A c_out).filter fun v => ctx.d4 v = 1).card = 4 := by
              have hsub : ctx.P.erase ctx.s ⊆ (ctx.A c_out).filter fun v => ctx.d4 v = 1 := fun v hv => by
                obtain ⟨hvs, hvP⟩ := mem_erase.mp hv
                have hv_d4 : ctx.d4 v = 1 := by
                  rcases ctx.types v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩
                  · exfalso; have hsub2 : ({v, ctx.s} : Block13) ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs_d4_0⟩))
                    have := card_le_card hsub2; rw [card_pair hvs] at this; omega
                  · exfalso; have hsub2 : ({v, ctx.s} : Block13) ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs_d4_0⟩))
                    have := card_le_card hsub2; rw [card_pair hvs] at this; omega
                  · exact a
                  · exfalso; have hsub2 : ({v, ctx.s} : Block13) ⊆ univ.filter fun x : Fin 13 => ctx.d4 x = 0 :=
                      insert_subset (mem_filter.mpr ⟨mem_univ _, a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs_d4_0⟩))
                    have := card_le_card hsub2; rw [card_pair hvs] at this; omega
                have hvout : v ∈ ctx.A c_out := by
                  by_contra hvn
                  have hvS : v ∈ ctx.S c_out := by
                    have hsub2 := (hinter_low c1 hc1UL c_out hc_out_low).1; rw [hAc1_P] at hsub2
                    exact (mem_inter.mp (hsub2 (mem_sdiff.mpr ⟨hvP, hvn⟩))).2
                  have := hSout_d4_0 v hvP hvS; omega
                exact mem_filter.mpr ⟨hvout, hv_d4⟩
              have hge := card_le_card hsub; rw [card_erase_of_mem (show ctx.s ∈ ctx.P from ctx.hsP)] at hge
              have hle := (card_le_card (filter_subset (fun v => ctx.d4 v = 1) (ctx.A c_out))).trans hLout_le4; omega
            exact ctx.no_two_light_w4_bonus0_contra hne21.symm (hUL_char c1 hc1UL).1 (hUL_char c2 hc2UL).1
              (fun v hv => hbonus0_F v (mem_insert_of_mem hv)) (Or.inl (by omega))
    · -- R_L.card = 2!
      have hRL2 : R_L.card = 2 := by omega
      -- First kill R_hi.card = 2 (sum_fut >= 2*(L1+4-P) >= 6 when P <= 6, or M >= 47 on d=5, f=1)!
      -- Even simpler: check R_hi.card ∈ {2, 1, 0} cleanly!
      by_cases hRhi2 : R_hi.card = 2
      · -- R_hi = R_L (size 2), R_low = ∅, k_in = d - 2 ∈ {1, 2, 3}
        have hRlow0 : R_low.card = 0 := by omega
        -- If f = 1 (d = 5, k_in = 3): M = 27 + 16 + 7 = 50 > 47!
        -- If f = 2 (d = 4, k_in = 2): M = 18 + 16 + 14 = 48 > 47!
        -- If f = 3 (d = 3, k_in = 1, n3 = 4, |P| = 5): sum_fut >= 2*(5 + 4 - 5) = 8 > 5 and > 2!
        have hf3 : ctx.Heavy.card = 3 := by omega
        have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
        have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
        rw [hRlow0, hRhi2] at hsf_ge
        rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩ <;> omega
      · by_cases hRhi1 : R_hi.card = 1
        · -- R_hi = {c_hi}, R_low = {c_low}, R_L.card = 2!
          have hRlow1 : R_low.card = 1 := by omega
          rw [hRlow1, hRhi1] at hsf_ge
          -- If f = 1 (d = 5, k_in = 3): M = 27 + 8 + 6 + 7 = 48 > 47!
          -- If f = 3 (d = 3, k_in = 1, |P| = 5): sum_fut >= (5-3) + (5+4-5) = 6 > 5 and > 2!
          -- If f = 2 (d = 4, k_in = 2, n3 ∈ {3, 4}, |P| <= 6):
          --   if |P| = 5: sum_fut >= 2 + 4 = 6 > 5!
          --   if L1 = 6: sum_fut >= 3 + 4 = 7 > 6!
          --   if |P| = 6, L1 = 5 (w c1 = 4): n3 = 3, sum W <= 46 = M, equality => w h1 = w h2 = 7 => sum_Light w = 15,
          --     so either w c_low = 3 (inter >= 3 -> sum_fut >= 6 > 5) or w c_hi = 3 (L c_hi = 5 -> inter >= 4 -> sum_fut >= 6 > 5)!
          have hf_ne1 : ctx.Heavy.card ≠ 1 := by omega
          by_cases hf3 : ctx.Heavy.card = 3
          · have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
            have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
            rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩ <;> omega
          · have hf2 : ctx.Heavy.card = 2 := by have := ctx.heavy_pos; have := ctx.light_ge3; omega
            have hUL2 : U_L.card = 2 := by omega
            have hd4 : ctx.Light.card = 4 := by omega
            have hn3_ge3 : 3 ≤ ctx.n3 := by have := ctx.cnt_heavy; omega
            have hP_le6 : ctx.P.card ≤ 6 := by have := ctx.Pcard_le; omega
            have hP6 : ctx.P.card = 6 := by
              by_contra hne6
              have hP5_eq : ctx.P.card = 5 := by omega
              rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩ <;> omega
            have hn3_3 : ctx.n3 = 3 := by have := ctx.Pcard_le; omega
            have hL1_5 : (ctx.A c1).card = 5 := by
              by_contra hne5
              have hL1_6 : (ctx.A c1).card = 6 := by omega
              rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩ <;> omega
            have h46 := ctx.n3_3_P6 hn3_3 hP6
            -- Since M = 18 + 8 + 6 + 14 = 46 >= sum W, EVERY inequality in M is EQUALITY!
            -- So both heavy colors have W = 7 (hence w = 7, since w = 6 => W >= 8!), so sum_Heavy w = 14, sum_Light w = 15!
            obtain ⟨c_low, hRlow_eq⟩ := card_eq_one.mp hRlow1
            obtain ⟨c_hi, hRhi_eq⟩ := card_eq_one.mp hRhi1
            have hc_low_m : c_low ∈ R_low := hRlow_eq ▸ mem_singleton_self c_low
            have hc_hi_m : c_hi ∈ R_hi := hRhi_eq ▸ mem_singleton_self c_hi
            have hw_H7 : ∀ h ∈ ctx.Heavy, ctx.w h = 7 := fun h hh => by
              have hW7 : ctx.W h = 7 := by
                by_contra hne7
                have h8 : 8 ≤ ctx.W h := by have := (hH_ge7 h hh).1; omega
                rw [← hu_HL, sum_union hdisj_HL, ← hu_UR, sum_union hdisj_UR, ← hu_lh, sum_union hdisj_lh] at h46
                have h18 : 18 ≤ ∑ x ∈ U_L, ctx.W x := by
                  calc 18 = ∑ _x ∈ U_L, 9 := by rw [sum_const, hUL2]; rfl
                    _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
                have h8' : 8 ≤ ∑ x ∈ R_hi, ctx.W x := by rw [hRhi_eq, sum_singleton]; exact (mem_filter.mp hc_hi_m).2
                have h6' : 6 ≤ ∑ x ∈ R_low, ctx.W x := by rw [hRlow_eq, sum_singleton]; exact hall6 c_low
                have h15 : 15 ≤ ∑ x ∈ ctx.Heavy, ctx.W x := by
                  rw [← insert_erase hh, sum_insert (notMem_erase h _)]
                  have hr : 7 ≤ ∑ x ∈ ctx.Heavy.erase h, ctx.W x := by
                    calc 7 = ∑ _x ∈ ctx.Heavy.erase h, 7 := by rw [sum_const, card_erase_of_mem hh, hf2]; rfl
                      _ ≤ ∑ x ∈ ctx.Heavy.erase h, ctx.W x := sum_le_sum fun x hx => (hH_ge7 x (mem_of_mem_erase hx)).1
                  omega
                omega
              have hne6 : ctx.w h ≠ 6 := fun h6 => by have := (hH_ge7 h hh).2 h6; omega
              have hge6 := (mem_filter.mp hh).2; dsimp only [W] at hW7; omega
            have hHw14 : ∑ h ∈ ctx.Heavy, ctx.w h = 14 := by
              calc ∑ h ∈ ctx.Heavy, ctx.w h = ∑ _h ∈ ctx.Heavy, 7 := sum_congr rfl hw_H7
                _ = 14 := by rw [sum_const, hf2]; rfl
            have hLw15 : ∑ cL ∈ ctx.Light, ctx.w cL = 15 := by omega
            -- Therefore some cL ∈ Light has w cL = 3!
            have hex3 : ∃ cL ∈ ctx.Light, ctx.w cL = 3 := by
              by_contra hno; push Not at hno
              have h16 : 16 ≤ ∑ cL ∈ ctx.Light, ctx.w cL := by
                calc 16 = ∑ _cL ∈ ctx.Light, 4 := by rw [sum_const, hd4]; rfl
                  _ ≤ ∑ cL ∈ ctx.Light, ctx.w cL := sum_le_sum fun x hx => by have := ctx.w_ge3 x; have := hno x hx; omega
              omega
            obtain ⟨c3, hc3L, hw3⟩ := hex3
            -- If c3 ∈ U_L: L c3 = 6 => sum_fut on c3 >= 3 + 4 = 7 > 6!
            -- If c3 = c_low: inter(c1, c_low) >= 3 => sum_fut on c1 >= 3 + 3 = 6 > 5!
            -- If c3 = c_hi: L c_hi >= 5 => inter(c1, c_hi) >= 4 => sum_fut on c1 >= 2 + 4 = 6 > 5!
            by_cases hc3UL : c3 ∈ U_L
            · have hL3_6 : (ctx.A c3).card = 6 := by have := hall9 c3 hc3UL; dsimp only [W] at this; omega
              have hsf3 : 7 ≤ ∑ v ∈ ctx.A c3, ctx.futU U v := by
                rw [hsum_fut_eq c3 hc3UL, ← hu_lh, sum_union hdisj_lh, hRlow_eq, hRhi_eq, sum_singleton, sum_singleton]
                have h1 := (hinter_low c3 hc3UL c_low hc_low_m).2.2.2
                have h2 := hinter_hi c3 hc3UL c_hi hc_hi_m
                have hLhi4 : 4 ≤ (ctx.A c_hi).card := by
                  have := (mem_filter.mp hc_hi_m).2; have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hc_hi_m).1).1).2
                  dsimp only [W] at *; omega
                omega
              rcases hstuck_sum c3 hc3UL with hleR | ⟨_, hleL⟩ <;> omega
            · have hc3R : c3 ∈ R_L := mem_sdiff.mpr ⟨hc3L, hc3UL⟩
              rw [← hu_lh] at hc3R
              rcases mem_union.mp hc3R with hlo | hhi
              · rw [hRlow_eq] at hlo; rw [mem_singleton.mp hlo] at hw3
                have hsf6 : 6 ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
                  rw [hsum_fut_eq c1 hc1UL, ← hu_lh, sum_union hdisj_lh, hRlow_eq, hRhi_eq, sum_singleton, sum_singleton]
                  have h1 := (hinter_low c1 hc1UL c_low hc_low_m).2.1 hw3
                  have h2 := hinter_hi c1 hc1UL c_hi hc_hi_m
                  have hLhi4 : 4 ≤ (ctx.A c_hi).card := by
                    have := (mem_filter.mp hc_hi_m).2; have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hc_hi_m).1).1).2
                    dsimp only [W] at *; omega
                  omega
                rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩ <;> omega
              · rw [hRhi_eq] at hhi; rw [mem_singleton.mp hhi] at hw3
                have hsf6 : 6 ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
                  rw [hsum_fut_eq c1 hc1UL, ← hu_lh, sum_union hdisj_lh, hRlow_eq, hRhi_eq, sum_singleton, sum_singleton]
                  have h1 := (hinter_low c1 hc1UL c_low hc_low_m).2.2.2
                  have h2 := hinter_hi c1 hc1UL c_hi hc_hi_m
                  have hLhi5 : 5 ≤ (ctx.A c_hi).card := by
                    have := (mem_filter.mp hc_hi_m).2; dsimp only [W] at *; omega
                  omega
                rcases hstuck_sum c1 hc1UL with hleR | ⟨_, hleL⟩ <;> omega
        · -- R_hi = ∅, R_low = R_L (size 2)!
          have hRhi0 : R_hi.card = 0 := by omega
          have hRlow2 : R_low.card = 2 := by omega
          obtain ⟨r1, r2, hne_r12, hRlow_eq⟩ := card_eq_two.mp hRlow2
          have hr1_m : r1 ∈ R_low := hRlow_eq ▸ mem_insert_self _ _
          have hr2_m : r2 ∈ R_low := hRlow_eq ▸ mem_insert_of_mem (mem_singleton_self _)
          have hR_eq_Rlow : R_L = R_low := (eq_of_subset_of_card_le (filter_subset _ _) (by rw [hRL2, hRlow2])).symm
          -- Every c ∈ U_L has sum_fut >= 2*(L c - 3) >= 4 > 2 = R_L.card, so hstuck_sum gives gain <= 1 on A c!
          have hgain_le1 : ∀ c ∈ U_L, (∀ v ∈ ctx.A c, ctx.bonus v c + ctx.futU U v + (if v = ctx.s then 1 else 0) ≤ 1) ∧
              (∑ v ∈ ctx.A c, ctx.futU U v) + (if ctx.s ∈ ctx.A c then 1 else 0) ≤ (ctx.A c).card := fun c hc => by
            have hsf4 : 4 ≤ ∑ v ∈ ctx.A c, ctx.futU U v := by
              rw [hsum_fut_eq c hc, hR_eq_Rlow, hRlow_eq, sum_pair hne_r12]
              have h1 := (hinter_low c hc r1 hr1_m).2.2.2
              have h2 := (hinter_low c hc r2 hr2_m).2.2.2
              have hLc5 : 5 ≤ (ctx.A c).card := by have := hall9 c hc; have := (mem_filter.mp (hULsub hc)).2; dsimp only [W] at *; omega
              omega
            rcases hstuck_sum c hc with hle2 | hok
            · omega
            · exact hok
          -- Split on f = 3 (k_in = 1), f = 1 (k_in = 3), f = 2 (k_in = 2)!
          by_cases hf3 : ctx.Heavy.card = 3
          · -- f = 3, d = 3, k_in = 1, n3 = 4, |P| = 5, A c1 = P => s ∈ A c1 => s ∉ A r1, A r2 => s ∈ S r1 ∩ S r2 => d4 s + d3 s >= 2 => s = (0,2) => |P| <= 3!
            have hn3_4 : ctx.n3 = 4 := by have := ctx.cnt_heavy; have := ctx.n3_rng; omega
            have hP5_eq : ctx.P.card = 5 := by have := ctx.Pcard_le; omega
            have hAc1_P : ctx.A c1 = ctx.P := eq_of_subset_of_card_le (ctx.Asub c1) (by omega)
            have hs_in_r : ∀ r ∈ R_low, ctx.s ∈ ctx.S r := fun r hr => by
              have hsnA : ctx.s ∉ ctx.A r := fun hm => by
                have hrnU : r ∉ U := fun m => by
                  rcases mem_union.mp m with hH | hUL
                  · exact disjoint_left.mp hdisj_HL hH (mem_sdiff.mp (mem_filter.mp hr).1).1
                  · exact (mem_sdiff.mp (mem_filter.mp hr).1).2 hUL
                have hfut1 : 1 ≤ ctx.futU U ctx.s := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hrnU⟩, hm⟩⟩
                have h1 := (hgain_le1 c1 hc1UL).1 ctx.s (hAc1_P.symm ▸ ctx.hsP); rw [if_pos rfl] at h1; omega
              have hsub := (hinter_low c1 hc1UL r hr).1; rw [hAc1_P] at hsub
              exact (mem_inter.mp (hsub (mem_sdiff.mpr ⟨ctx.hsP, hsnA⟩))).2
            have hs_d34 : 2 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
              rw [← ctx.inS_card ctx.s]
              have hsub : ({r1, r2} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => ctx.s ∈ ctx.S c :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, hs_in_r r1 hr1_m⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs_in_r r2 hr2_m⟩))
              have := card_le_card hsub; rw [card_pair hne_r12] at this; exact this
            have hs_d2_8 : ctx.d2 ctx.s = 8 := by
              rcases ctx.types ctx.s ctx.hsP with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨_, _, d2⟩ <;> omega
            have hall0 : ∀ v ∈ ctx.P, ctx.d4 v = 0 := fun v hv => by
              have := ctx.smax v hv
              rcases ctx.types v hv with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, d2⟩ | ⟨a, _, _⟩ <;> first | exact a | omega
            have := (card_le_card (show ctx.P ⊆ univ.filter fun v : Fin 13 => ctx.d4 v = 0
              from fun v hv => mem_filter.mpr ⟨mem_univ _, hall0 v hv⟩)).trans ctx.w0_le_three
            omega
          · by_cases hf1 : ctx.Heavy.card = 1
            · -- f = 1, d = 5, k_in = 3: M = 46! If n3 = 3 then w h >= 9 => 48 > 47!
              -- So n3 = 2, sum W <= 46 = M, equality => W = (9,9,9,6,6,7), w h = 7 => sum_Light w = 19 (1 light color has w = 3)!
              have hd5 : ctx.Light.card = 5 := by omega
              have hUL3 : U_L.card = 3 := by omega
              have hn3_2 : ctx.n3 = 2 := by
                by_contra hne2
                have hn3_ge3 : 3 ≤ ctx.n3 := by have := ctx.n3_rng; omega
                have hLw20 : ∑ cL ∈ ctx.Light, ctx.w cL ≤ 20 := by
                  calc ∑ cL ∈ ctx.Light, ctx.w cL ≤ ∑ _cL ∈ ctx.Light, 4 := sum_le_sum fun x hx => (mem_filter.mp hx).2
                    _ = 20 := by rw [sum_const, hd5]; rfl
                have hHw9 : 9 ≤ ∑ h ∈ ctx.Heavy, ctx.W h := by omega
                have hL39 : 39 ≤ ∑ cL ∈ ctx.Light, ctx.W cL := by
                  rw [← hu_UR, sum_union hdisj_UR, hR_eq_Rlow, hRlow_eq, sum_pair hne_r12]
                  have h27 : 27 ≤ ∑ x ∈ U_L, ctx.W x := by
                    calc 27 = ∑ _x ∈ U_L, 9 := by rw [sum_const, hUL3]; rfl
                      _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
                  have := hall6 r1; have := hall6 r2; omega
                rw [← hu_HL, sum_union hdisj_HL] at h47; omega
              have h46 := ctx.sumW_le46 hn3_2
              -- Equality W = (9,9,9,6,6,7) => W r1 = W r2 = 6, w h = 7, sum_Light w = 19!
              obtain ⟨h0, hh0_eq⟩ := card_eq_one.mp hf1
              have hh0H : h0 ∈ ctx.Heavy := hh0_eq ▸ mem_singleton_self h0
              have hWh0_7 : ctx.W h0 = 7 := by
                by_contra hne7
                have h8 : 8 ≤ ctx.W h0 := by have := (hH_ge7 h0 hh0H).1; omega
                rw [← hu_HL, sum_union hdisj_HL, hh0_eq, sum_singleton, ← hu_UR, sum_union hdisj_UR, hR_eq_Rlow, hRlow_eq, sum_pair hne_r12] at h46
                have h27 : 27 ≤ ∑ x ∈ U_L, ctx.W x := by
                  calc 27 = ∑ _x ∈ U_L, 9 := by rw [sum_const, hUL3]; rfl
                    _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
                have := hall6 r1; have := hall6 r2; omega
              have hwh0_7 : ctx.w h0 = 7 := by
                have hne6 : ctx.w h0 ≠ 6 := fun h6 => by have := (hH_ge7 h0 hh0H).2 h6; omega
                have hge6 := (mem_filter.mp hh0H).2; dsimp only [W] at hWh0_7; omega
              have hWr_6 : ∀ r ∈ R_low, ctx.W r = 6 := fun r hr => by
                by_contra hne6
                have h7 : 7 ≤ ctx.W r := by have := hall6 r; omega
                rw [← hu_HL, sum_union hdisj_HL, hh0_eq, sum_singleton, ← hu_UR, sum_union hdisj_UR, hR_eq_Rlow] at h46
                have h27 : 27 ≤ ∑ x ∈ U_L, ctx.W x := by
                  calc 27 = ∑ _x ∈ U_L, 9 := by rw [sum_const, hUL3]; rfl
                    _ ≤ ∑ x ∈ U_L, ctx.W x := sum_le_sum fun x hx => (hall9 x hx).ge
                have h13 : 13 ≤ ∑ x ∈ R_low, ctx.W x := by
                  rw [← insert_erase hr, sum_insert (notMem_erase r _)]
                  have h6' : 6 ≤ ∑ x ∈ R_low.erase r, ctx.W x := by
                    calc 6 = ∑ _x ∈ R_low.erase r, 6 := by rw [sum_const, card_erase_of_mem hr, hRlow2]; rfl
                      _ ≤ ∑ x ∈ R_low.erase r, ctx.W x := sum_le_sum fun x _ => hall6 x
                  omega
                omega
              have hLw19 : ∑ cL ∈ ctx.Light, ctx.w cL = 19 := by rw [hh0_eq, sum_singleton] at hsum_w; omega
              -- Exactly ONE light color c3 has w c3 = 3 (since sum b = 2 and b h0 = 1)!
              have hex3 : ∃ c3 ∈ ctx.Light, ctx.w c3 = 3 := by
                by_contra hno; push Not at hno
                have h20 : 20 ≤ ∑ cL ∈ ctx.Light, ctx.w cL := by
                  calc 20 = ∑ _cL ∈ ctx.Light, 4 := by rw [sum_const, hd5]; rfl
                    _ ≤ ∑ cL ∈ ctx.Light, ctx.w cL := sum_le_sum fun x hx => by have := ctx.w_ge3 x; have := hno x hx; omega
                omega
              obtain ⟨c3, hc3L, hw3⟩ := hex3
              have hunique3 : ∀ x ∈ ctx.Light, x ≠ c3 → ctx.w x = 4 := fun x hx hne => by
                by_contra hne4
                have hx3 : ctx.w x = 3 := by have := (mem_filter.mp hx).2; have := ctx.w_ge3 x; omega
                have hle18 : ∑ cL ∈ ctx.Light, ctx.w cL ≤ 18 := by
                  rw [← insert_erase hc3L, sum_insert (notMem_erase c3 _)]
                  have hxer : x ∈ ctx.Light.erase c3 := mem_erase.mpr ⟨hne, hx⟩
                  rw [← insert_erase hxer, sum_insert (notMem_erase x _)]
                  have hr : ∑ cL ∈ (ctx.Light.erase c3).erase x, ctx.w cL ≤ 12 := by
                    calc ∑ cL ∈ (ctx.Light.erase c3).erase x, ctx.w cL ≤ ∑ _cL ∈ (ctx.Light.erase c3).erase x, 4 :=
                          sum_le_sum fun y hy => (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hy))).2
                      _ = 12 := by rw [sum_const, card_erase_of_mem hxer, card_erase_of_mem hc3L, hd5]; rfl
                  omega
                omega
              -- If c3 ∈ U_L: L c3 = 6, so |A c3 ∩ A r1| >= 3 and |A c3 ∩ A r2| >= 3, contradicting L r1 = 6 - 4 = 2!
              -- If c3 ∈ R_low: w c3 = 3, W c3 = 6 => L c3 = 3, while c1 ∈ U_L has L c1 = 5!
              --   If |P| = 7: w0 <= 1 => |A c1 ∩ A c3| >= 5 - 1 = 4 > 3 = L c3!
              --   If |P| <= 6: wait, w c3 = 3 => |A c1 ∩ A c3| >= 5 - 2 = 3, and |A c1 ∩ A r_other| >= 5 - 3 = 2,
              --     sum >= 5, so s ∉ A c1 => |P| >= 6 => |P| = 6, AND A c1 = A c2 = A c3_ul = P \ {s}!
              --     Wait: even simpler! If w c3 = 3 and c3 ∈ R_low, then ALL 3 colors in U_L have w = 4 (L = 5),
              --     r_other has w = 4 (L = 2), c3 has w = 3 (L = 3), h0 has w = 7 (L = 0), so sum L = 15 + 2 + 3 = 20!
              --     Wait: on |P| <= 6, n3 = 2, max sum W is: 20 + 6 + (12 + 10 + 9*4) - 36 - 1 = 47? No, sum L = 20 => sum W = 26 + 20 = 46!
              --     Check |A c1 ∩ A c3| >= 5 - w0: if w0 <= 1, 5 - 1 = 4 > 3 = L c3!
              --     What if w0 = 2 (|P| <= 5)? Wait: |P| = 5 => s ∈ A c1 => (sum_fut) + 1 <= 5 => sum_fut <= 4, contradicting 3 + 2 = 5!
              --     AND w0 = 2 => |P| <= 5 by P_le5_of_w0_ge2!!
              --     SO w0 <= 1 ALWAYS when |P| >= 6, which gives |A c1 ∩ A c3| >= 5 - 1 = 4 > 3 = L c3!!
              by_cases hc3UL : c3 ∈ U_L
              · have hL3_6 : (ctx.A c3).card = 6 := by have := hall9 c3 hc3UL; dsimp only [W] at this; omega
                have hne_r1 : r1 ≠ c3 := fun h => (mem_sdiff.mp (mem_filter.mp hr1_m).1).2 (h ▸ hc3UL)
                have hwr1_4 : ctx.w r1 = 4 := hunique3 r1 (mem_sdiff.mp (mem_filter.mp hr1_m).1).1 hne_r1
                have hLr1_2 : (ctx.A r1).card = 2 := by have := hWr_6 r1 hr1_m; dsimp only [W] at this; omega
                have hge3 := (hinter_low c3 hc3UL r1 hr1_m).2.2.1 hwr1_4
                have hle2 : (ctx.A c3 ∩ ctx.A r1).card ≤ (ctx.A r1).card := card_le_card inter_subset_right
                omega
              · have hc3_low : c3 ∈ R_low := hR_eq_Rlow ▸ mem_sdiff.mpr ⟨hc3L, hc3UL⟩
                have hLc3_3 : (ctx.A c3).card = 3 := by have := hWr_6 c3 hc3_low; dsimp only [W] at this; omega
                have hne_c1 : c1 ≠ c3 := fun h => hc3UL (h ▸ hc1UL)
                have hwc1_4 : ctx.w c1 = 4 := hunique3 c1 hc1L hne_c1
                have hLc1_5 : (ctx.A c1).card = 5 := by dsimp only [W] at hW1_9; omega
                -- First prove |P| >= 6 (since sum_fut on c1 >= 3 + 2 = 5 => s ∉ A c1 => |P| >= 6)!
                have hsf5 : 5 ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
                  rw [hsum_fut_eq c1 hc1UL, hR_eq_Rlow, ← insert_erase hc3_low, sum_insert (notMem_erase c3 _)]
                  obtain ⟨ro, hro_eq⟩ := card_eq_one.mp (show (R_low.erase c3).card = 1 by rw [card_erase_of_mem hc3_low, hRlow2])
                  rw [hro_eq, sum_singleton]
                  have h1 := (hinter_low c1 hc1UL c3 hc3_low).2.1 hw3
                  have h2 := (hinter_low c1 hc1UL ro (mem_of_mem_erase (hro_eq ▸ mem_singleton_self ro))).2.2.2
                  omega
                have hsn1 : ctx.s ∉ ctx.A c1 := fun hm => by
                  have h := (hgain_le1 c1 hc1UL).2; rw [if_pos hm] at h; omega
                have hP6 : 6 ≤ ctx.P.card := by
                  have := card_le_card (insert_subset (show ctx.s ∈ ctx.P from ctx.hsP) (ctx.Asub c1)); rw [card_insert_of_notMem hsn1] at this; omega
                -- Since |P| >= 6, w0 <= 1 (by P_le5_of_w0_ge2)!
                have hw0_le1 : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 1 := by
                  by_contra h2; have := ctx.P_le5_of_w0_ge2 (by omega); omega
                -- Then |A c1 ∩ A c3| >= 5 - |P ∩ S c3| >= 5 - w0 >= 4 > 3 = L c3!
                have hsub := (hinter_low c1 hc1UL c3 hc3_low).1
                have hsd := card_inter_add_card_sdiff (ctx.A c1) (ctx.A c3)
                have hPS1 := (ctx.S_inter_P_le_of_w3 c3 hw3).trans hw0_le1
                have hle3 : (ctx.A c1 ∩ ctx.A c3).card ≤ (ctx.A c3).card := card_le_card inter_subset_right
                have hle1 := (card_le_card hsub).trans hPS1
                omega
            · -- f = 2, d = 4, k_in = 2, R_low = {r1, r2}, n3 ∈ {3, 4}!
              have hf2 : ctx.Heavy.card = 2 := by have := ctx.heavy_pos; have := ctx.light_ge3; omega
              have hd4 : ctx.Light.card = 4 := by omega
              have hUL2 : U_L.card = 2 := by omega
              obtain ⟨c2, hc2er⟩ := card_pos.mp (show 0 < (U_L.erase c1).card by rw [card_erase_of_mem hc1UL, hUL2]; omega)
              have hne21 : c2 ≠ c1 := (mem_erase.mp hc2er).1
              have hc2UL : c2 ∈ U_L := mem_of_mem_erase hc2er
              -- First show both c1, c2 have w = 4 (L = 5): if w c = 3 (L = 6), sum_fut >= 3 + 3 = 6 => s ∉ A c => |P| >= 7, contradicting |P| <= 9 - 3 = 6!
              have hUL_w4 : ∀ c ∈ U_L, ctx.w c = 4 ∧ (ctx.A c).card = 5 := fun c hc => by
                have h9 := hall9 c hc; have h4 := (mem_filter.mp (hULsub hc)).2; have h3 := ctx.w_ge3 c
                by_cases hwc3 : ctx.w c = 3
                · exfalso
                  have hLc6 : (ctx.A c).card = 6 := by dsimp only [W] at h9; omega
                  have hsf6 : 6 ≤ ∑ v ∈ ctx.A c, ctx.futU U v := by
                    rw [hsum_fut_eq c hc, hR_eq_Rlow, hRlow_eq, sum_pair hne_r12]
                    have h1 := (hinter_low c hc r1 hr1_m).2.2.2
                    have h2 := (hinter_low c hc r2 hr2_m).2.2.2; omega
                  have hsn : ctx.s ∉ ctx.A c := fun hm => by have h := (hgain_le1 c hc).2; rw [if_pos hm] at h; omega
                  have hP7 : 7 ≤ ctx.P.card := by
                    have := card_le_card (insert_subset (show ctx.s ∈ ctx.P from ctx.hsP) (ctx.Asub c)); rw [card_insert_of_notMem hsn] at this; omega
                  have := ctx.Pcard_le; have := ctx.cnt_heavy; omega
                · exact ⟨by omega, by dsimp only [W] at h9; omega⟩
              -- Next rule out s ∈ A c1: if s ∈ A c1, then s ∉ A r1, A r2 (gain <= 1), so s ∈ S r1 ∩ S r2!
              --   Then neither r1, r2 can have w = 3 (else sum_fut >= 3 + 2 = 5, contradicting sum_fut + 1 <= 5!),
              --   so w r1 = w r2 = 4 => s ∈ S r1 ∩ S r2 => d4 s >= 2, impossible!
              have hsn_UL : ∀ c ∈ U_L, ctx.s ∉ ctx.A c := fun c hc hsA => by
                have hLc5 := (hUL_w4 c hc).2
                have hr_w4 : ∀ r ∈ R_low, ctx.w r = 4 := fun r hr => by
                  by_contra hne4
                  have h3 : ctx.w r = 3 := by have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1).2; have := ctx.w_ge3 r; omega
                  have hsf5 : 5 ≤ ∑ v ∈ ctx.A c, ctx.futU U v := by
                    rw [hsum_fut_eq c hc, hR_eq_Rlow, ← insert_erase hr, sum_insert (notMem_erase r _)]
                    obtain ⟨ro, hro_eq⟩ := card_eq_one.mp (show (R_low.erase r).card = 1 by rw [card_erase_of_mem hr, hRlow2])
                    rw [hro_eq, sum_singleton]
                    have h1 := (hinter_low c hc r hr).2.1 h3
                    have h2 := (hinter_low c hc ro (mem_of_mem_erase (hro_eq ▸ mem_singleton_self ro))).2.2.2; omega
                  have h := (hgain_le1 c hc).2; rw [if_pos hsA] at h; omega
                have hs_in_r : ∀ r ∈ R_low, ctx.s ∈ ctx.S r := fun r hr => by
                  have hsnA : ctx.s ∉ ctx.A r := fun hm => by
                    have hrnU : r ∉ U := fun m => by
                      rcases mem_union.mp m with hH | hUL
                      · exact disjoint_left.mp hdisj_HL hH (mem_sdiff.mp (mem_filter.mp hr).1).1
                      · exact (mem_sdiff.mp (mem_filter.mp hr).1).2 hUL
                    have hfut1 : 1 ≤ ctx.futU U ctx.s := card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hrnU⟩, hm⟩⟩
                    have h1 := (hgain_le1 c hc).1 ctx.s hsA; rw [if_pos rfl] at h1; omega
                  exact (mem_inter.mp ((hinter_low c hc r hr).1 (mem_sdiff.mpr ⟨hsA, hsnA⟩))).2
                have hs_d4_1 : ctx.d4 ctx.s = 1 := by
                  rcases ctx.types ctx.s ctx.hsP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨h4, _, _⟩ | ⟨a, _, _⟩
                  · exact absurd (hs_in_r r1 hr1_m) (ctx.not_mem_S_of_d4_zero_w4 a (hr_w4 r1 hr1_m))
                  · exact absurd (hs_in_r r1 hr1_m) (ctx.not_mem_S_of_d4_zero_w4 a (hr_w4 r1 hr1_m))
                  · exact h4
                  · exact absurd (hs_in_r r1 hr1_m) (ctx.not_mem_S_of_d4_zero_w4 a (hr_w4 r1 hr1_m))
                have hs_d3_0 : ctx.d3 ctx.s = 0 := by
                  rcases ctx.types ctx.s ctx.hsP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, h3, _⟩ | ⟨a, _, _⟩ <;> first | exact h3 | omega
                have hge2 : 2 ≤ ctx.d4 ctx.s + ctx.d3 ctx.s := by
                  rw [← ctx.inS_card ctx.s]
                  have hsub : ({r1, r2} : Finset (Fin 6)) ⊆ univ.filter fun x : Fin 6 => ctx.s ∈ ctx.S x :=
                    insert_subset (mem_filter.mpr ⟨mem_univ _, hs_in_r r1 hr1_m⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hs_in_r r2 hr2_m⟩))
                  have := card_le_card hsub; rw [card_pair hne_r12] at this; exact this
                omega
              -- Therefore s ∉ A c1, s ∉ A c2 => |P| = 6 (so w0 <= 1!), A c1 = A c2 = P \ {s}!
              have hP6 : ctx.P.card = 6 := by
                have h1 := card_le_card (insert_subset (show ctx.s ∈ ctx.P from ctx.hsP) (ctx.Asub c1)); rw [card_insert_of_notMem (hsn_UL c1 hc1UL)] at h1
                have h2 := ctx.Pcard_le; have h3 := ctx.cnt_heavy; have h4 := (hUL_w4 c1 hc1UL).2; omega
              have hw0_le1 : (univ.filter fun v : Fin 13 => ctx.d4 v = 0).card ≤ 1 := by
                by_contra h2; have := ctx.P_le5_of_w0_ge2 (by omega); omega
              have hAc1_eq : ctx.A c1 = ctx.P.erase ctx.s := eq_of_subset_of_card_le
                (fun v hv => mem_erase.mpr ⟨fun h => hsn_UL c1 hc1UL (h ▸ hv), ctx.Asub c1 hv⟩)
                (by rw [card_erase_of_mem (show ctx.s ∈ ctx.P from ctx.hsP), (hUL_w4 c1 hc1UL).2]; omega)
              have hAc2_eq : ctx.A c2 = ctx.P.erase ctx.s := eq_of_subset_of_card_le
                (fun v hv => mem_erase.mpr ⟨fun h => hsn_UL c2 hc2UL (h ▸ hv), ctx.Asub c2 hv⟩)
                (by rw [card_erase_of_mem (show ctx.s ∈ ctx.P from ctx.hsP), (hUL_w4 c2 hc2UL).2]; omega)
              -- Let F := {v ∈ P \ {s} : futU U v = 1}! Since sum_fut >= 4 and futU <= 1 on P \ {s}, |F| >= 4!
              -- And every v ∈ F has bonus v c1 = 0 ∧ bonus v c2 = 0!
              let F := (ctx.A c1).filter fun v => ctx.futU U v = 1
              have hF_ge4 : 4 ≤ F.card := by
                have hsf4 : 4 ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
                  rw [hsum_fut_eq c1 hc1UL, hR_eq_Rlow, hRlow_eq, sum_pair hne_r12]
                  have h1 := (hinter_low c1 hc1UL r1 hr1_m).2.2.2
                  have h2 := (hinter_low c1 hc1UL r2 hr2_m).2.2.2
                  have h5 := (hUL_w4 c1 hc1UL).2; omega
                have hpt : ∀ v ∈ ctx.A c1, ctx.futU U v = if ctx.futU U v = 1 then 1 else 0 := fun v hv => by
                  have h1 := (hgain_le1 c1 hc1UL).1 v hv; split_ifs <;> omega
                have heq : ∑ v ∈ ctx.A c1, ctx.futU U v = F.card := by
                  calc ∑ v ∈ ctx.A c1, ctx.futU U v = ∑ v ∈ ctx.A c1, (if ctx.futU U v = 1 then 1 else 0) := sum_congr rfl hpt
                    _ = F.card := by rw [sum_boole, Nat.cast_id]
                omega
              have hF_b0 : ∀ v ∈ F, ctx.bonus v c1 = 0 ∧ ctx.bonus v c2 = 0 := fun v hvF => by
                have hv1 : v ∈ ctx.A c1 := (mem_filter.mp hvF).1
                have hv2 : v ∈ ctx.A c2 := hAc2_eq.symm ▸ (hAc1_eq ▸ hv1)
                have hf1' : ctx.futU U v = 1 := (mem_filter.mp hvF).2
                have h1 := (hgain_le1 c1 hc1UL).1 v hv1
                have h2 := (hgain_le1 c2 hc2UL).1 v hv2
                exact ⟨by omega, by omega⟩
              -- If |F ∩ {d4 = 1}| >= 4: killed by no_two_light_w4_bonus0_contra!
              by_cases hF1_4 : 4 ≤ (F.filter fun v => ctx.d4 v = 1).card
              · exact ctx.no_two_light_w4_bonus0_contra hne21.symm (hUL_w4 c1 hc1UL).1 (hUL_w4 c2 hc2UL).1 hF_b0 (Or.inl hF1_4)
              · -- Else |F| = 4 and F contains the unique vertex u ∈ W0 (so u ∈ A c1 and d4 u = 0)!
                -- Since |F| = 4, sum_fut = 4, so BOTH r1 and r2 have w = 4 (if either had w = 3, |A c1 ∩ A r| >= 5 - 1 = 4 -> sum_fut >= 6)!
                -- Since w r1 = w r2 = 4 and d4 u = 0, u ∉ S r1 and u ∉ S r2 => u ∈ A r1 and u ∈ A r2 => futU U u = 2, contradicting gain <= 1!
                have hr_w4 : ∀ r ∈ R_low, ctx.w r = 4 := fun r hr => by
                  by_contra hne4
                  have h3 : ctx.w r = 3 := by have := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hr).1).1).2; have := ctx.w_ge3 r; omega
                  have hsub := (hinter_low c1 hc1UL r hr).1
                  have hsd := card_inter_add_card_sdiff (ctx.A c1) (ctx.A r)
                  have hPS1 := (ctx.S_inter_P_le_of_w3 r h3).trans hw0_le1
                  have hle1 := (card_le_card hsub).trans hPS1
                  have h5 := (hUL_w4 c1 hc1UL).2
                  have hsf6 : 6 ≤ ∑ v ∈ ctx.A c1, ctx.futU U v := by
                    rw [hsum_fut_eq c1 hc1UL, hR_eq_Rlow, ← insert_erase hr, sum_insert (notMem_erase r _)]
                    obtain ⟨ro, hro_eq⟩ := card_eq_one.mp (show (R_low.erase r).card = 1 by rw [card_erase_of_mem hr, hRlow2])
                    rw [hro_eq, sum_singleton]
                    have h2 := (hinter_low c1 hc1UL ro (mem_of_mem_erase (hro_eq ▸ mem_singleton_self ro))).2.2.2; omega
                  have hle5 := (hgain_le1 c1 hc1UL).2; omega
                have hex_u0 : ∃ u ∈ F, ctx.d4 u = 0 := by
                  by_contra hno; push Not at hno
                  have hsub : F ⊆ F.filter fun v => ctx.d4 v = 1 := fun v hv => by
                    have hvP := ctx.Asub c1 (mem_filter.mp hv).1
                    have hne0 := hno v hv
                    rcases ctx.types v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, _, _⟩ <;> first | exact mem_filter.mpr ⟨hv, a⟩ | omega
                  have := card_le_card hsub; omega
                obtain ⟨u, huF, hu4⟩ := hex_u0
                have hu1 : u ∈ ctx.A c1 := (mem_filter.mp huF).1
                have hu_in_r : ∀ r ∈ R_low, u ∈ ctx.A r := fun r hr => by
                  by_contra hun
                  have huS : u ∈ ctx.S r := (mem_inter.mp ((hinter_low c1 hc1UL r hr).1 (mem_sdiff.mpr ⟨hu1, hun⟩))).2
                  exact ctx.not_mem_S_of_d4_zero_w4 hu4 (hr_w4 r hr) huS
                have hfut2 : 2 ≤ ctx.futU U u := by
                  have hsub : R_low ⊆ (univ \ U).filter fun c' => u ∈ ctx.A c' := fun r hr => by
                    have hrnU : r ∉ U := fun m => by
                      rcases mem_union.mp m with hH | hUL
                      · exact disjoint_left.mp hdisj_HL hH (mem_sdiff.mp (mem_filter.mp hr).1).1
                      · exact (mem_sdiff.mp (mem_filter.mp hr).1).2 hUL
                    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hrnU⟩, hu_in_r r hr⟩
                  exact (by omega : 2 ≤ R_low.card).trans (card_le_card hsub)
                have h1 := (hgain_le1 c1 hc1UL).1 u hu1; omega

/-- Stage 2: every nonempty subset `U_L ⊆ ctx.Light` has a color `c ∈ U_L` satisfying `CanLast (Heavy ∪ U_L) c`. -/
private lemma light_peel_step (ctx : Ctx) {U_L : Finset (Fin 6)}
    (hULsub : U_L ⊆ ctx.Light) (hULne : U_L.Nonempty) :
    ∃ c ∈ U_L, ctx.CanLast (ctx.Heavy ∪ U_L) c := by
  by_contra hno; push Not at hno
  by_cases h1 : ∃ c ∈ U_L, ctx.w c = 3 ∧ ctx.W c = 8
  · obtain ⟨c₀, hc₀, hw3, hW8⟩ := h1
    exact ctx.light_peel_W8_w3 hULsub hc₀ hno hw3 hW8
  · push Not at h1
    have hno_w3_W8 : ∀ c ∈ U_L, ctx.w c = 3 → 9 ≤ ctx.W c := fun c hc hw3 => by
      let g := fun v => ctx.bonus v c + ctx.futU (ctx.Heavy ∪ U_L) v + if v = ctx.s then 1 else 0
      have h8 := (stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA (ctx.Heavy ∪ U_L) c v) g
        (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hno c hc)).2.1
      have hne8 := h1 c hc hw3; change 8 ≤ ctx.W c at h8; omega
    by_cases h2 : ∃ c ∈ U_L, ctx.w c = 4 ∧ ctx.W c = 8
    · obtain ⟨c₀, hc₀, hw4, hW8⟩ := h2
      exact ctx.light_peel_W8_w4 hULsub hc₀ hno hno_w3_W8 hw4 hW8
    · push Not at h2
      have hall9 : ∀ c ∈ U_L, ctx.W c = 9 := fun c hc => by
        let g := fun v => ctx.bonus v c + ctx.futU (ctx.Heavy ∪ U_L) v + if v = ctx.s then 1 else 0
        have h8 := (stuck_char (ctx.A c) (ctx.w c) (fun v => ctx.avail v c - ctx.pastA (ctx.Heavy ∪ U_L) c v) g
          (fun v hv => ctx.score_ge_gain (mem_union_right _ hc) hv) (hno c hc)).2.1
        have hw4 := (mem_filter.mp (hULsub hc)).2
        have hw3 := ctx.w_ge3 c
        have hle9 := ctx.W_light_le9 c hw4
        by_cases h3 : ctx.w c = 3
        · have := hno_w3_W8 c hc h3; omega
        · have hne8 := h2 c hc (by omega); change 8 ≤ ctx.W c at h8; omega
      exact ctx.light_peel_all_W9 hULsub hULne hno hall9

/-- Full 2-stage ordering on `Fin 6`: `Heavy` first (descending `w`), then `Light` (backward-peeled). -/
private lemma exists_full_order (ctx : Ctx) :
    ∃ ord : Fin 6 ≃ Fin 6,
      ∀ t : Fin 6, ctx.CanLast (univ.filter fun c => (ord.symm c).1 ≤ t.1) (ord t) := by
  suffices h : ∀ (r : ℕ) (U : Finset (Fin 6)), U.card = r → (U ⊆ ctx.Heavy ∨ ctx.Heavy ⊆ U) →
      ∃ f : Fin r → Fin 6, Function.Injective f ∧ univ.image f = U ∧
        ∀ i : Fin r, ctx.CanLast (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f j = c) (f i) by
    obtain ⟨f, hfinj, hfimg, hfcan⟩ := h 6 univ (by simp) (Or.inr (subset_univ _))
    have hbij : Function.Bijective f := ⟨hfinj, fun y => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp (hfimg.symm ▸ mem_univ y); exact ⟨x, rfl⟩⟩
    let ord : Fin 6 ≃ Fin 6 := Equiv.ofBijective f hbij
    refine ⟨ord, fun t => ?_⟩
    have heq : (univ.filter fun c => (ord.symm c).1 ≤ t.1) =
        (univ.filter fun c => ∃ j : Fin 6, j.1 ≤ t.1 ∧ f j = c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hle => ⟨ord.symm c, hle, ord.apply_symm_apply c⟩,
        fun ⟨j, hle, hj⟩ => by have : ord.symm (f j) = j := ord.symm_apply_apply j; rw [← hj, this]; exact hle⟩
    rw [heq]; exact hfcan t
  intro r
  induction r with
  | zero =>
    intro U hU _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [card_eq_zero.mp hU]; simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro U hU hinv
    have hUne : U.Nonempty := card_pos.mp (by omega)
    have hpick : ∃ c_last ∈ U, ctx.CanLast U c_last ∧ (U.erase c_last ⊆ ctx.Heavy ∨ ctx.Heavy ⊆ U.erase c_last) := by
      by_cases hsubH : U ⊆ ctx.Heavy
      · obtain ⟨c_min, hcU, hmin⟩ := exists_min_image U ctx.w hUne
        refine ⟨c_min, hcU, ctx.heavy_staircase hsubH hcU (fun c' hc' => hmin c' (mem_of_mem_erase hc')),
          Or.inl ((erase_subset _ _).trans hsubH)⟩
      · have hHsubU : ctx.Heavy ⊆ U := hinv.resolve_left hsubH
        let U_L := U \ ctx.Heavy
        have hULsub : U_L ⊆ ctx.Light := fun c hc => by
          have hnH := (mem_sdiff.mp hc).2
          rcases ctx.w_dichotomy c with hL | hH
          · exact mem_filter.mpr ⟨mem_univ _, hL⟩
          · exact absurd (show c ∈ ctx.Heavy from mem_filter.mpr ⟨mem_univ _, hH⟩) hnH
        have hULne : U_L.Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          exact hsubH (sdiff_eq_empty_iff_subset.mp hemp)
        have hUeq : ctx.Heavy ∪ U_L = U := union_sdiff_of_subset hHsubU
        obtain ⟨c_last, hcUL, hcan⟩ := ctx.light_peel_step hULsub hULne
        have hcU : c_last ∈ U := (mem_sdiff.mp hcUL).1
        have hcnH : c_last ∉ ctx.Heavy := (mem_sdiff.mp hcUL).2
        refine ⟨c_last, hcU, hUeq ▸ hcan, Or.inr (fun h hh => mem_erase.mpr ⟨fun heq => hcnH (heq ▸ hh), hHsubU hh⟩)⟩
    obtain ⟨c_last, hcU, hcan, hinv'⟩ := hpick
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [card_erase_of_mem hcU, hU]; omega) hinv'
    let f : Fin (r + 1) → Fin 6 := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq =>
      (mem_erase.mp (hf0img ▸ mem_image_of_mem f0 (mem_univ j))).1 heq
    have hfinj : Function.Injective f := fun i j hij => by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hf0inj hij))
      · exact absurd hij (hf0_ne ⟨i.1, hi⟩)
      · exact absurd hij.symm (hf0_ne ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hfimg : univ.image f = U := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with hi
        · exact mem_of_mem_erase (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, by omega⟩, by simp [f, hxc]⟩
        · obtain ⟨j, _, rfl⟩ := mem_image.mp (hf0img.symm ▸ mem_erase.mpr ⟨hxc, hxU⟩)
          exact ⟨⟨j.1, by omega⟩, by simp [f, j.2]⟩
    refine ⟨f, hfinj, hfimg, fun i => ?_⟩
    by_cases hi : i.1 < r
    · have hfeq : f i = f0 ⟨i.1, hi⟩ := by simp [f, hi]
      have hset : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) =
          (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f0 j = c) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨j, hjle, hfj⟩ => ⟨⟨j.1, by omega⟩, hjle, by simpa [f, show j.1 < r by omega] using hfj⟩,
          fun ⟨j, hjle, hfj⟩ => ⟨⟨j.1, by omega⟩, hjle, by simp [f, j.2, hfj]⟩⟩
      rw [hfeq, hset]; exact hf0can ⟨i.1, hi⟩
    · have hir : i.1 = r := by omega
      have hfeq : f i = c_last := by simp [f, hir]
      have hset : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) = U := by
        rw [← hfimg]; ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨j, _, hfj⟩ => ⟨j, hfj⟩, fun ⟨j, hfj⟩ => ⟨j, by omega, hfj⟩⟩
      rw [hfeq, hset]; exact hcan

private lemma build_precover (ctx : Ctx) :
    ∃ N0 : Fin 6 → Finset Block13,
      (∀ c, N0 c ⊆ ctx.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ B : ↑ctx.L3, ∀ e ∈ N0 (ctx.c3 B), Disjoint B.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, ctx.need v ≤ ((ctx.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  obtain ⟨ord, hord⟩ := ctx.exists_full_order
  have hneed_eq : ∀ v : Fin 13, ctx.need v ≤ (univ.filter fun t : Fin 6 => v ∈ ctx.A (ord t)).card := fun v => by
    by_cases hvP : v ∈ ctx.P
    · have hcard : (univ.filter fun t : Fin 6 => v ∈ ctx.A (ord t)).card = (univ.filter fun c : Fin 6 => v ∈ ctx.A c).card :=
        card_bij (fun t _ => ord t) (fun t ht => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h => ord.injective h)
          (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hc).2⟩, ord.apply_symm_apply c⟩)
      rw [hcard, ctx.Adeg v hvP]; dsimp only [need]; rw [if_pos hvP]
    · dsimp only [need]; rw [if_neg hvP]; exact Nat.zero_le _
  have hstair : ∀ t : Fin 6,
      ∃ (r : ℕ) (f : Fin r → Fin 13),
        Function.Injective f ∧ ctx.A (ord t) = univ.image f ∧
        ∀ i : Fin r, i.1 + 1 + min
          (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ ctx.S (ord t')).card
          (ctx.need (f i) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f i ∈ ctx.A (ord t')).card) ≤
          ((ctx.L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (ctx.S (ord t))).card := by
    intro t
    let Ut := univ.filter fun c : Fin 6 => (ord.symm c).1 ≤ t.1
    have hct : ord t ∈ Ut := mem_filter.mpr ⟨mem_univ _, by simp⟩
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ :=
      exists_staircase_enum (ctx.A (ord t))
        (fun v => ctx.avail v (ord t) - ctx.pastA Ut (ord t) v) (hord t)
    refine ⟨r, f, hfinj, hAf, fun i => ?_⟩
    have hfiA : f i ∈ ctx.A (ord t) := hAf.symm ▸ mem_image_of_mem f (mem_univ i)
    have hfut_eq : (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f i ∈ ctx.A (ord t')).card = ctx.futU Ut (f i) :=
      card_bij (fun t' _ => ord t')
        (fun t' ht' => mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => by
          have hle := (mem_filter.mp hm).2; rw [ord.symm_apply_apply] at hle
          have hlt := (mem_filter.mp ht').2.1; omega⟩, (mem_filter.mp ht').2.2⟩)
        (fun _ _ _ _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _,
          by have hnot : ¬ (ord.symm c).1 ≤ t.1 := fun hle => (mem_sdiff.mp (mem_filter.mp hc).1).2 (mem_filter.mpr ⟨mem_univ _, hle⟩)
             omega, by simpa using (mem_filter.mp hc).2⟩, ord.apply_symm_apply c⟩)
    have hpf := ctx.pastA_add_futU hct hfiA
    have hdeg := hfdeg i
    exact (Nat.add_le_add_left (min_le_right _ _) (i.1 + 1)).trans (by
      rw [hfut_eq]
      change i.1 + 1 + (ctx.need (f i) - 1 - ctx.futU Ut (f i)) ≤ ctx.avail (f i) (ord t)
      omega)
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future ctx.L ctx.S (fun t => ord t) ord.injective ctx.need (fun t => ctx.A (ord t)) hneed_eq hstair
  refine ⟨N0, hN0_sub, hN0_match, fun B e he => ?_, hN0_pdisj, hN0_cov⟩
  have hsub : B.1 ⊆ ctx.S (ctx.c3 B) := by
    rw [ctx.hS_def (ctx.c3 B)]
    exact subset_biUnion_of_mem (u := fun X : ↑ctx.L3 => X.1) (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
  exact (hN0_disjS (ctx.c3 B) e he).symm.mono_left hsub

end Ctx

end E19N45K6Small

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3_lo hL3_hi _hLlo _hLhi hW12 hb4 hn4 hno3 h6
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
  by_cases hPne : P.Nonempty
  · obtain ⟨s, hsP, hsmax⟩ := exists_max_image P d2 hPne
    obtain ⟨c3, hc3, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw2_inter, hlight_one, hcnt9, hcnt8, hcnt_heavy⟩ :=
      E19N45K6Small.exists_w2min_col6 L hb4 hn4 hL3_lo hL3_hi hno3 h6
    dsimp only at hw_eq ha_le2 hsum_a hsum_b hn3_rng hw_ge3 hw2_inter hlight_one hcnt9 hcnt8 hcnt_heavy
    let S := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    let a := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
    let b := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
    obtain ⟨A, hAsub, hAval, hAdeg, hswap, hsum_W, hW_light_le9, hge9_L_le1⟩ :=
      E19N45K6Small.exists_Ew_min_schedule L hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi
        c3 hc3 S (fun _ => rfl) a b hw_eq ha_le2 hsum_a hsum_b hw_ge3 hcnt9 hcnt8 hPne s hsP hsmax
    dsimp only at hAsub hAval hAdeg hswap hsum_W hW_light_le9 hge9_L_le1
    obtain ⟨hc00_le1, h3w0_w1, htypes, hPcnt⟩ :=
      E19N45K6Small.P_counting_bounds L hsize hlin hcov hb4 hn4 hW12 hL3_lo hL3_hi
    dsimp only at hc00_le1 h3w0_w1 htypes hPcnt
    obtain ⟨hPcard, hsumW_47, hsumW_46, hsumW_d34_53, h1, h2, h3, h4, h5, h6', h7, h8, h9, h10, h11, h12⟩ := hPcnt hPne
    let ctx : E19N45K6Small.Ctx :=
      { L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov, hb4 := hb4,
        hn4 := hn4, hW12 := hW12, hL3_lo := hL3_lo, hL3_hi := hL3_hi, hno3 := hno3,
        c3 := c3, hc3 := hc3, S := S, hS_def := fun _ => rfl, a := a, b := b,
        ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_eq := hw_eq, ha_le2 := ha_le2,
        hsum_a := hsum_a, hsum_b := hsum_b, hn3_rng := hn3_rng, hw_ge3 := hw_ge3,
        hw2_inter := hw2_inter, hlight_one := hlight_one, hcnt9 := hcnt9, hcnt8 := hcnt8,
        hcnt_heavy := hcnt_heavy, s := s, hsP := hsP, hsmax := hsmax,
        A := A, hAsub := hAsub, hAval := hAval,
        hAdeg := fun v hv => by have := hAdeg v hv; rw [if_pos hv] at this; exact this,
        hswap := hswap, hsum_W := hsum_W, hW_light_le9 := hW_light_le9, hge9_L_le1 := hge9_L_le1,
        hc00_le1 := hc00_le1, h3w0_w1 := h3w0_w1, htypes := htypes, hPcard := hPcard,
        hsumW_47 := by rw [hsum_W]; exact hsumW_47,
        hsumW_46 := fun hn => by rw [hsum_W]; exact hsumW_46 hn,
        hsumW_d34_53 := by rw [hsum_W]; exact hsumW_d34_53,
        h_n3_3_P6 := fun a b => by rw [hsum_W]; exact h1 a b,
        h_n3_4_ge10 := h2,
        h_n3_4_no10 := fun a b => by rw [hsum_W]; exact h3 a b,
        h_n3_4_P5_47 := fun a b c => h4 a b (by rw [← hsum_W]; exact c),
        h_n3_3_P5_47 := fun a b c => h5 a b (by rw [← hsum_W]; exact c),
        h_n3_2_P7_46 := fun a b c => h6' a b (by rw [← hsum_W]; exact c),
        h_n3_3_P5_no10 := fun a b c => by rw [hsum_W]; exact h7 a b c,
        h_n3_4_P5_no10_02 := fun a b c d => by rw [hsum_W]; exact h8 a b c d,
        h_n3_4_P5_52 := fun a b => by rw [hsum_W]; exact h9 a b,
        h_n3_4_P5_02_46 := fun a b c => by rw [hsum_W]; exact h10 a b c,
        h_n3_2_P7_no10 := h11,
        h_n3_4_P5_no00 := h12 }
    obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ := ctx.build_precover
    refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 N0
      hN0_sub hN0_match hN0_disjB hN0_pdisj P s ?_ ?_ hstar_w (hno_over_gen N0 c3)
    · intro v hv
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hc := hN0_cov v
      have hc' : (if v = s then d2 v - 7 else d2 v - 6) ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
        dsimp only [E19N45K6Small.Ctx.need] at hc; rw [if_pos hv] at hc; exact hc
      have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤ 13 - 6 := by
        dsimp only [d2] at hc'; split_ifs at hc' <;> omega
      convert hle
    · intro v hv hne
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
      have hc := hN0_cov v
      have hc' : d2 v - 6 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card := by
        dsimp only [E19N45K6Small.Ctx.need] at hc; rw [if_pos hv, if_neg hne] at hc; exact hc
      have hle : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N0).card ≤ 12 - 6 := by
        dsimp only [d2] at hc'; omega
      convert hle
  · rw [not_nonempty_iff_eq_empty] at hPne
    obtain ⟨c3, hc3⟩ := h6
    exact extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (fun _ => ∅)
      (fun _ => empty_subset _)
      (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ _ => disjoint_empty_left _)
      P ⟨0, by omega⟩
      (fun v hv => by rw [hPne] at hv; exact absurd hv (notMem_empty _))
      (fun v hv _ => by rw [hPne] at hv; exact absurd hv (notMem_empty _))
      hstar_w (hno_over_gen (fun _ => ∅) c3)

end
