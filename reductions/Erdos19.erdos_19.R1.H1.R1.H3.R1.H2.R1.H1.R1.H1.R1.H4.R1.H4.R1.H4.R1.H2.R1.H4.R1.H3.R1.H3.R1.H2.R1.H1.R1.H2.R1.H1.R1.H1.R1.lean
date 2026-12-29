import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1` (`n = 13`, `n_4 = 5`, `12 ≤ |L_3| ≤ 13`, `¬ ∃ 6-col`, `∃ 7-col`, `|Q10| ≤ 1`, `|P| ≤ 3`)

Splits `H1` (`|P| ≤ 3`) by the color-weight spectrum of a 7-coloring `c3` of `L_3`:
- `H1`: `2 ≤ |w12(c3)|` (at least two weight-12 colors);
- `H2`: `|Lg(c3)| ≤ 1` (at most one light color of weight `≤ 4`);
- `H3`: `2 ≤ |Lg(c3)| ∧ |w12(c3)| ≤ 1` (Branch A).
-/

section

open Finset E19H43Core
open scoped Classical
namespace E19L1
lemma staircase_matching (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) :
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
    let A' : (Finset (Fin 13)) := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset (Finset (Fin 13)) := M0.filter fun e => (e ∩ A').Nonempty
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
      let badPart (e : (Finset (Fin 13))) : (Finset (Fin 13)) := if e ⊆ A' then e else e \ A'
      let BAD : (Finset (Fin 13)) := M'.biUnion badPart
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
        have hpw : (M' : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : (Finset (Fin 13)) := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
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
      have hvw_E : ({v, w} : (Finset (Fin 13))) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : (Finset (Fin 13))) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : (Finset (Fin 13))) e := fun e he =>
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
              have hpair : ({u, w} : (Finset (Fin 13))) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : (Finset (Fin 13))) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : (Finset (Fin 13))) e := fun e he =>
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
lemma build_precover_dynamic_future (L : Finset (Finset (Fin 13)))
    {k m : ℕ} (S : Fin k → (Finset (Fin 13)))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → (Finset (Fin 13)))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset (Finset (Fin 13)),
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset (Finset (Fin 13)) := fun c =>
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
    let usedE : Finset (Finset (Fin 13)) := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset (Finset (Fin 13)) := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : (Finset (Fin 13)) → Fin m := fun e =>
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
    let M' : Fin (s + 1) → Finset (Finset (Fin 13)) := fun i =>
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
lemma exists_staircase_enum (At : (Finset (Fin 13))) (score : Fin 13 → ℕ)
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
  let sub : (Finset (Fin 13)) := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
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
lemma mem_L3_filter {L L3 : Finset (Finset (Fin 13))} (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (A : ↑L3) : A.1 ∈ L ∧ 3 ≤ A.1.card := by
  have h : A.1 ∈ L.filter fun b => 3 ≤ b.card := hL3_def ▸ A.2
  exact mem_filter.mp h
lemma edge_of_N2 (L : Finset (Finset (Fin 13)))
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {v u : Fin 13} (hvu : u ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) :
    ({v, u} : (Finset (Fin 13))) ∈ L ∧ ({v, u} : (Finset (Fin 13))).card = 2 ∧ u ≠ v := by
  obtain ⟨e, hef, hue⟩ := mem_biUnion.mp hvu
  obtain ⟨heL, he2, hve⟩ := mem_filter.mp hef
  obtain ⟨huv, heu⟩ := mem_erase.mp hue
  have hsub : ({v, u} : (Finset (Fin 13))) ⊆ e := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'
    · exact hve
    · rw [mem_singleton.mp hx']; exact heu
  have hcard2 : ({v, u} : (Finset (Fin 13))).card = 2 := by rw [card_pair huv.symm]
  have heq : ({v, u} : (Finset (Fin 13))) = e := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨heq ▸ heL, hcard2, huv⟩
lemma card_N2_sdiff_eq_avail (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : (Finset (Fin 13))) (hvB : v ∉ B) :
    (((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ B).card =
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card := by
  let N2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  let Av := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B
  refine card_bij (fun u _ => ({v, u} : (Finset (Fin 13)))) ?_ ?_ ?_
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
    have hu1 : u₁ ∈ ({v, u₂} : (Finset (Fin 13))) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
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
    have hsub : ({v, u} : (Finset (Fin 13))) ⊆ e := fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'
      · exact hve
      · rw [mem_singleton.mp hx']; exact mem_of_mem_erase hu_er
    have hne : u ≠ v := (mem_erase.mp hu_er).1
    exact eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm]; omega)
lemma card_N2_eq_d2 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v).card =
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  have h := card_N2_sdiff_eq_avail L hlin v ∅ (notMem_empty v)
  simp only [sdiff_empty, disjoint_empty_right, filter_true] at h
  exact h
lemma two_mul_L2_eq (L : Finset (Finset (Fin 13)))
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
lemma pair_eq_S_out (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (P : (Finset (Fin 13))) :
    let L2 := L.filter fun e => e.card = 2
    let n3 := (L.filter fun b => b.card = 3).card
    let non_e2 := (P.offDiag.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) ∉ L2).card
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
    let P_e2 := P.offDiag.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) ∈ L2
    have hsplit : P_e2.card + non_e2 = P.offDiag.card := by
      have hu : P.offDiag = P_e2 ∪ P.offDiag.filter (fun p => ({p.1, p.2} : (Finset (Fin 13))) ∉ L2) := by
        ext p; simp only [P_e2, mem_union, mem_filter]; tauto
      have hd : Disjoint P_e2 (P.offDiag.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) ∉ L2) :=
        disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hc := congrArg Finset.card hu
      rw [card_union_of_disjoint hd] at hc; exact hc.symm
    have hoff : P.offDiag.card = P.card * (P.card - 1) := by
      rw [offDiag_card]; cases P.card with | zero => simp | succ n => simp [Nat.mul_succ]
    have hP_e2 : P_e2.card = 2 * L2_in.card := by
      have hfib : P_e2.card = ∑ e ∈ L2_in, (P_e2.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) = e).card := by
        rw [← card_biUnion]
        · congr 1; ext p; simp only [mem_biUnion, mem_filter]
          constructor
          · intro hp; obtain ⟨hpO, hpL⟩ := mem_filter.mp hp
            obtain ⟨hp1, hp2, _⟩ := mem_offDiag.mp hpO
            refine ⟨{p.1, p.2}, mem_filter.mpr ⟨hpL, fun z hz => by rcases mem_insert.mp hz with rfl | hz'; exact hp1; rw [mem_singleton.mp hz']; exact hp2⟩, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro e₁ _ e₂ _ hne; exact disjoint_left.mpr fun p h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hfib]
      calc ∑ e ∈ L2_in, (P_e2.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) = e).card
          = ∑ _e ∈ L2_in, 2 := sum_congr rfl fun e he => by
            obtain ⟨heL2, heP⟩ := mem_filter.mp he
            obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
            have hset : (P_e2.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) = {x, y}) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩; simp only [P_e2, mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨⟨_, _, hab⟩, _⟩, heq⟩
                have ha : a ∈ ({x, y} : (Finset (Fin 13))) := heq ▸ mem_insert_self a {b}
                have hb : b ∈ ({x, y} : (Finset (Fin 13))) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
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
  change 2 * (∑ v ∈ P, (L.filter fun e => e.card = 2 ∧ v ∈ e).card) + non_e2 + 2 * L2_out.card = P.card * (P.card - 1) + (96 - 6 * n3)
  omega
lemma non_e2_pigeonhole (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {k : ℕ} (c3 : ↑L3 → Fin k)
    (P : (Finset (Fin 13))) :
    let L2 := L.filter fun e => e.card = 2
    let non_e2 := (P.offDiag.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) ∉ L2).card
    ∑ A ∈ L3.attach, (A.1 ∩ P).card * ((A.1 ∩ P).card - 1) ≤ non_e2 := by
  intro L2 non_e2
  let f : ↑L3 → Finset (Fin 13 × Fin 13) := fun A => (A.1 ∩ P).offDiag
  have hsub : L3.attach.biUnion f ⊆ P.offDiag.filter fun p => ({p.1, p.2} : (Finset (Fin 13))) ∉ L2 :=
    biUnion_subset.mpr fun A _ p hp => by
      obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hp
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨(mem_inter.mp hp1).2, (mem_inter.mp hp2).2, hne⟩, fun hL2 => ?_⟩
      obtain ⟨heL, he2⟩ := mem_filter.mp hL2
      have hAL := (mem_L3_filter hL3_def A).1
      have hA3 := (mem_L3_filter hL3_def A).2
      have hneA : ({p.1, p.2} : (Finset (Fin 13))) ≠ A.1 := fun h => by rw [h] at he2; omega
      have hs : ({p.1, p.2} : (Finset (Fin 13))) ⊆ ({p.1, p.2} : (Finset (Fin 13))) ∩ A.1 := fun z hz =>
        mem_inter.mpr ⟨hz, by rcases mem_insert.mp hz with rfl | hz'; exact (mem_inter.mp hp1).1; rw [mem_singleton.mp hz']; exact (mem_inter.mp hp2).1⟩
      have := (card_le_card hs).trans (hlin _ heL A.1 hAL hneA)
      rw [card_pair hne] at this; omega
  have hpw : (L3.attach : Set ↑L3).PairwiseDisjoint f := fun A _ B _ hne =>
    disjoint_left.mpr fun p hpA hpB => by
      obtain ⟨hp1A, hp2A, hpne⟩ := mem_offDiag.mp hpA
      obtain ⟨hp1B, hp2B, _⟩ := mem_offDiag.mp hpB
      have hs : ({p.1, p.2} : (Finset (Fin 13))) ⊆ A.1 ∩ B.1 := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_inter.mp hp1A).1, (mem_inter.mp hp1B).1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_inter.mp hp2A).1, (mem_inter.mp hp2B).1⟩
      have := (card_le_card hs).trans (hlin A.1 (mem_L3_filter hL3_def A).1 B.1 (mem_L3_filter hL3_def B).1 (fun h => hne (Subtype.ext h)))
      rw [card_pair hpne] at this; omega
  have _ := c3
  calc ∑ A ∈ L3.attach, (A.1 ∩ P).card * ((A.1 ∩ P).card - 1)
      = ∑ A ∈ L3.attach, (f A).card := sum_congr rfl fun A _ => by
        simp only [f, offDiag_card]; cases h : (A.1 ∩ P).card with | zero => simp | succ n => simp [Nat.mul_succ]
    _ = (L3.attach.biUnion f).card := (card_biUnion hpw).symm
    _ ≤ non_e2 := card_le_card hsub
lemma w3_le_two_of_n4_5 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5) :
    (univ.filter fun v : Fin 13 => 3 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card).card ≤ 2 := by
  let L4 := L.filter fun b => b.card = 4
  let V3 := univ.filter fun v : Fin 13 => 3 ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card
  by_contra hgt
  have hge3 : 3 ≤ V3.card := by change ¬ V3.card ≤ 2 at hgt; omega
  obtain ⟨s3, hs3sub, hs3c⟩ := exists_subset_card_eq hge3
  obtain ⟨u, v, w, huv, huw, hvw, hs3eq⟩ := card_eq_three.mp hs3c
  let Bu := L4.filter fun b => u ∈ b
  let Bv := L4.filter fun b => v ∈ b
  let Bw := L4.filter fun b => w ∈ b
  have hBu : 3 ≤ Bu.card := by
    have := (mem_filter.mp (hs3sub (hs3eq ▸ mem_insert_self _ _))).2
    convert this using 1; congr 1; ext b; simp [Bu, L4, and_assoc]
  have hBv : 3 ≤ Bv.card := by
    have := (mem_filter.mp (hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_self _ _)))).2
    convert this using 1; congr 1; ext b; simp [Bv, L4, and_assoc]
  have hBw : 3 ≤ Bw.card := by
    have := (mem_filter.mp (hs3sub (hs3eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2
    convert this using 1; congr 1; ext b; simp [Bw, L4, and_assoc]
  have hp : ∀ x y : Fin 13, x ≠ y → ((L4.filter fun b => x ∈ b) ∩ (L4.filter fun b => y ∈ b)).card ≤ 1 := by
    intro x y hxy; by_contra hgt2
    have h2 : 2 ≤ ((L4.filter fun b => x ∈ b) ∩ (L4.filter fun b => y ∈ b)).card := by omega
    obtain ⟨t2, ht2sub, ht2c⟩ := exists_subset_card_eq h2
    obtain ⟨b1, b2, h12, ht2eq⟩ := card_eq_two.mp ht2c
    have hm1 := ht2sub (ht2eq ▸ mem_insert_self _ _)
    have hm2 := ht2sub (ht2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have h1L := (mem_filter.mp (mem_filter.mp (mem_inter.mp hm1).1).1).1
    have h2L := (mem_filter.mp (mem_filter.mp (mem_inter.mp hm2).1).1).1
    have hx1 := (mem_filter.mp (mem_inter.mp hm1).1).2
    have hy1 := (mem_filter.mp (mem_inter.mp hm1).2).2
    have hx2 := (mem_filter.mp (mem_inter.mp hm2).1).2
    have hy2 := (mem_filter.mp (mem_inter.mp hm2).2).2
    have hsub : ({x, y} : (Finset (Fin 13))) ⊆ b1 ∩ b2 := fun z hz => by
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hx1, hx2⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hy1, hy2⟩
    have := (card_le_card hsub).trans (hlin b1 h1L b2 h2L h12)
    rw [card_pair hxy] at this; omega
  have huv_i : (Bu ∩ Bv).card ≤ 1 := hp u v huv
  have huw_i : (Bu ∩ Bw).card ≤ 1 := hp u w huw
  have hvw_i : (Bv ∩ Bw).card ≤ 1 := hp v w hvw
  have hsubU : Bu ∪ Bv ∪ Bw ⊆ L4 := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hle5 : (Bu ∪ Bv ∪ Bw).card ≤ 5 := (card_le_card hsubU).trans (le_of_eq hn4)
  have h1 := card_union_add_card_inter Bu Bv
  have h2 := card_union_add_card_inter (Bu ∪ Bv) Bw
  have h3 : ((Bu ∪ Bv) ∩ Bw).card ≤ (Bu ∩ Bw).card + (Bv ∩ Bw).card := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  have htri : (Bu ∩ Bv ∩ Bw).card ≤ 1 := (card_le_card inter_subset_left).trans huv_i
  by_cases hcol : (Bu ∩ Bv ∩ Bw).Nonempty
  · -- collinear: the unique block in Bu cap Bv cap Bw is also the unique block in each pairwise intersection!
    obtain ⟨b0, hb0⟩ := hcol
    have hb0uv : Bu ∩ Bv = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hb0).1) (by simp; omega)).symm
    have hb0uw : Bu ∩ Bw = {b0} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hb0).1).1, (mem_inter.mp hb0).2⟩)) (by simp; omega)).symm
    have hb0vw : Bv ∩ Bw = {b0} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hb0).1).2, (mem_inter.mp hb0).2⟩)) (by simp; omega)).symm
    have h3eq : ((Bu ∪ Bv) ∩ Bw).card = 1 := by
      rw [union_inter_distrib_right, hb0uw, hb0vw, union_idempotent, card_singleton]
    omega
  · omega
lemma P7_counting_bounds (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hL3_lo : 7 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hL3_hi : (L.filter fun b => 3 ≤ b.card).card ≤ 13) :
    let d2 := fun v : Fin 13 => (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let d3 := fun v : Fin 13 => (L.filter fun b => b.card = 3 ∧ v ∈ b).card
    let d4 := fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card
    let P := univ.filter fun v : Fin 13 => 7 ≤ d2 v
    let n3 := (L.filter fun b => b.card = 3).card
    (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 ∧
    3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 ∧
    P.card ≤ 8 ∧
    (∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨
              (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
              (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨
              (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8) ∨
              (d4 v = 1 ∧ d3 v = 1 ∧ d2 v = 7)) ∧
    (P.Nonempty →
      (5 ≤ P.card → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 5 * P.card - 1 ≤ 52) ∧
      (P.card = 4 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 5 * P.card - 1 ≤ 53) ∧
      (P.card ≤ 3 → 20 + 3 * n3 + (∑ v ∈ P, d2 v) - 5 * P.card - 1 ≤ 55)) := by
  intro d2 d3 d4 P n3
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
  have hmag := magic_L4_identities L hsize hlin hcov hb4
  dsimp only at hmag
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hmag
  rw [hn4] at hm2 hm4
  have heq_d4 : ∀ m : ℕ, (univ.filter fun v : Fin 13 => ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = m) =
      (univ.filter fun v : Fin 13 => d4 v = m) := fun m => by
    ext v; simp only [mem_filter, mem_univ, true_and, d4]
    have hsub : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) = L.filter fun b => b.card = 4 ∧ v ∈ b := by
      ext b; simp [and_assoc]
    rw [hsub]
  rw [heq_d4 0, heq_d4 1, heq_d4 2, heq_d4 3, heq_d4 4] at hm1
  rw [heq_d4 1, heq_d4 2, heq_d4 3, heq_d4 4] at hm2
  rw [heq_d4 2, heq_d4 3, heq_d4 4] at hm3
  have h3w0_w1 : 3 * (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 9 := by omega
  have hw3_le2 : (univ.filter fun v : Fin 13 => d4 v = 3).card +
      (univ.filter fun v : Fin 13 => d4 v = 4).card ≤ 2 := by
    have hle := w3_le_two_of_n4_5 L hlin hn4
    have hdisj : Disjoint (univ.filter fun v : Fin 13 => d4 v = 3) (univ.filter fun v : Fin 13 => d4 v = 4) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdisj]
    refine (card_le_card ?_).trans hle
    intro v hv; rcases mem_union.mp hv with h | h <;>
      exact mem_filter.mpr ⟨mem_univ v, by have h' := (mem_filter.mp h).2; dsimp only [d4] at h'; omega⟩
  have hW01_le8 : (univ.filter fun v : Fin 13 => d4 v = 0).card +
      (univ.filter fun v : Fin 13 => d4 v = 1).card ≤ 8 := by
    by_cases hw4 : (univ.filter fun v : Fin 13 => d4 v = 4).card = 0
    · omega
    · obtain ⟨v4, hv4⟩ := card_pos.mp (Nat.pos_of_ne_zero hw4)
      have hd4v4 : d4 v4 = 4 := (mem_filter.mp hv4).2
      have hex5 : ∃ b5 ∈ L, b5.card = 4 ∧ v4 ∉ b5 := by
        by_contra hall; push Not at hall
        have hsub : (L.filter fun b => b.card = 4) ⊆ (L.filter fun b => b.card = 4 ∧ v4 ∈ b) := fun b hb => by
          obtain ⟨hbL, hb4'⟩ := mem_filter.mp hb; exact mem_filter.mpr ⟨hbL, hb4', hall b hbL hb4'⟩
        have := card_le_card hsub; rw [hn4] at this; change 5 ≤ d4 v4 at this; omega
      obtain ⟨b5, hb5L, hb5_4, hv4_not⟩ := hex5
      have hb5_ge2 : ∀ x ∈ b5, 2 ≤ d4 x := by
        intro x hx
        have hxv4 : x ≠ v4 := fun h => hv4_not (h ▸ hx)
        have h12v4 := deg_eq_12_gen L hsize hlin hcov hb4 v4
        change d2 v4 + 3 * d4 v4 + 2 * d3 v4 = 12 at h12v4
        obtain ⟨e, heL, hv4e, hxe⟩ := hcov v4 x hxv4.symm
        have he4 : e.card = 4 := by
          have he2 := hsize e heL; have he4' := hb4 e heL
          by_cases h2 : e.card = 2
          · have : 1 ≤ d2 v4 := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h2, hv4e⟩⟩; omega
          · by_cases h3 : e.card = 3
            · have : 1 ≤ d3 v4 := card_pos.mpr ⟨e, mem_filter.mpr ⟨heL, h3, hv4e⟩⟩; omega
            · omega
        have he_ne : e ≠ b5 := fun h => hv4_not (h ▸ hv4e)
        have hsub : ({e, b5} : Finset (Finset (Fin 13))) ⊆ L.filter fun b => b.card = 4 ∧ x ∈ b :=
          insert_subset (mem_filter.mpr ⟨heL, he4, hxe⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb5L, hb5_4, hx⟩))
        have := card_le_card hsub; rw [card_pair he_ne] at this; exact this
      have hdisj : Disjoint ((univ.filter fun v : Fin 13 => d4 v = 0) ∪ (univ.filter fun v : Fin 13 => d4 v = 1)) (insert v4 b5) :=
        disjoint_left.mpr fun x hx1 hx2 => by
          rcases mem_insert.mp hx2 with rfl | hxb5
          · rcases mem_union.mp hx1 with h | h <;> (have := (mem_filter.mp h).2; omega)
          · have := hb5_ge2 x hxb5
            rcases mem_union.mp hx1 with h | h <;> (have := (mem_filter.mp h).2; omega)
      have hd01 : Disjoint (univ.filter fun v : Fin 13 => d4 v = 0) (univ.filter fun v : Fin 13 => d4 v = 1) :=
        disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have htot := (card_le_card (subset_univ (((univ.filter fun v : Fin 13 => d4 v = 0) ∪
          (univ.filter fun v : Fin 13 => d4 v = 1)) ∪ insert v4 b5))).trans (by rw [card_univ, Fintype.card_fin])
      rw [card_union_of_disjoint hdisj, card_union_of_disjoint hd01, card_insert_of_notMem hv4_not, hb5_4] at htot
      omega
  have hP_sub_W01 : P ⊆ (univ.filter fun v : Fin 13 => d4 v = 0) ∪ (univ.filter fun v : Fin 13 => d4 v = 1) := fun v hv => by
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    have h7 := (mem_filter.mp hv).2
    change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
    by_cases h0 : d4 v = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ v, h0⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ v, by omega⟩)
  have hPcard_le8 : P.card ≤ 8 := by
    have hd01 : Disjoint (univ.filter fun v : Fin 13 => d4 v = 0) (univ.filter fun v : Fin 13 => d4 v = 1) :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have := card_le_card hP_sub_W01
    rw [card_union_of_disjoint hd01] at this; omega
  have htypes : ∀ v ∈ P, (d4 v = 0 ∧ d3 v = 0 ∧ d2 v = 12) ∨
      (d4 v = 0 ∧ d3 v = 1 ∧ d2 v = 10) ∨
      (d4 v = 1 ∧ d3 v = 0 ∧ d2 v = 9) ∨
      (d4 v = 0 ∧ d3 v = 2 ∧ d2 v = 8) ∨
      (d4 v = 1 ∧ d3 v = 1 ∧ d2 v = 7) := by
    intro v hv
    have h12 := deg_eq_12_gen L hsize hlin hcov hb4 v
    have h7 : 7 ≤ d2 v := (mem_filter.mp hv).2
    change d2 v + 3 * d4 v + 2 * d3 v = 12 at h12
    have : d4 v = 0 ∨ d4 v = 1 := by omega
    rcases this with h4 | h4
    · have : d3 v = 0 ∨ d3 v = 1 ∨ d3 v = 2 := by omega
      rcases this with h3 | h3 | h3
      · left; omega
      · right; left; omega
      · right; right; right; left; omega
    · have : d3 v = 0 ∨ d3 v = 1 := by omega
      rcases this with h3 | h3
      · right; right; left; omega
      · right; right; right; right; omega
  refine ⟨hc00_le1, h3w0_w1, hPcard_le8, htypes, fun hPne => ?_⟩
  have hpeq := pair_eq_S_out L hsize hlin hcov hb4 hn4 P
  dsimp only at hpeq
  have hsum_d2_le : 2 * (∑ v ∈ P, d2 v) + (P.offDiag.filter fun q => ({q.1, q.2} : (Finset (Fin 13))) ∉ L.filter fun e => e.card = 2).card ≤
      P.card * (P.card - 1) + (96 - 6 * n3) := by dsimp only [d2, n3]; omega
  have hnon_e2_ge : ∀ k : ℕ, 5 + k ≤ (P.filter fun v => d4 v = 1).card →
      2 * k ≤ (P.offDiag.filter fun q => ({q.1, q.2} : (Finset (Fin 13))) ∉ L.filter fun e => e.card = 2).card := by
    intro k hk
    let L3 := L.filter fun b => 3 ≤ b.card
    let L4 := L.filter fun b => b.card = 4
    have hne2 := non_e2_pigeonhole L L3 rfl hlin (fun _ : ↑L3 => (0 : Fin 1)) P
    dsimp only at hne2
    let emb43 : ↑L4 ↪ ↑L3 := ⟨fun A => ⟨A.1, mem_filter.mpr ⟨(mem_filter.mp A.2).1, by have := (mem_filter.mp A.2).2; omega⟩⟩,
        fun A B h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hsub4 : L4.attach.map emb43 ⊆ L3.attach := fun _ _ => mem_attach _ _
    have hsum_ge : ∑ b ∈ L4, (b ∩ P).card * ((b ∩ P).card - 1) ≤
        ∑ A ∈ L3.attach, (A.1 ∩ P).card * ((A.1 ∩ P).card - 1) := by
      have h1 := sum_le_sum_of_subset hsub4 (f := fun A : ↑L3 => (A.1 ∩ P).card * ((A.1 ∩ P).card - 1))
      rw [sum_map] at h1
      calc ∑ b ∈ L4, (b ∩ P).card * ((b ∩ P).card - 1)
          = ∑ A ∈ L4.attach, (A.1 ∩ P).card * ((A.1 ∩ P).card - 1) := (sum_attach L4 _).symm
        _ ≤ _ := h1
    have hpt : ∀ b ∈ L4, 2 * ((b ∩ P).card - 1) ≤ (b ∩ P).card * ((b ∩ P).card - 1) := fun b _ => by
      cases (b ∩ P).card with | zero => simp | succ m => cases m with | zero => simp | succ m' => nlinarith
    have hsum_bP : (P.filter fun v => d4 v = 1).card ≤ ∑ b ∈ L4, (b ∩ P).card := by
      calc (P.filter fun v => d4 v = 1).card
          = ∑ v ∈ P.filter (fun v => d4 v = 1), d4 v := by
              rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2]; simp
        _ ≤ ∑ v ∈ P, d4 v := sum_le_sum_of_subset (filter_subset _ P)
        _ = ∑ b ∈ L4, (b ∩ P).card := by
            have hL4f : ∀ v ∈ P, d4 v = ∑ b ∈ L4, if v ∈ b then 1 else 0 := fun v _ => by
              rw [← sum_filter]; change (L.filter fun b => b.card = 4 ∧ v ∈ b).card = ∑ _b ∈ L4.filter (fun b => v ∈ b), 1
              rw [← card_eq_sum_ones]; congr 1; ext b; simp [L4, mem_filter, and_assoc]
            rw [sum_congr rfl hL4f, sum_comm]
            refine sum_congr rfl fun b _ => ?_
            simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
            congr 1; ext v; simp [mem_filter, mem_inter, and_comm]
    have hsum_m1 : 2 * ((∑ b ∈ L4, (b ∩ P).card) - 5) ≤ ∑ b ∈ L4, 2 * ((b ∩ P).card - 1) := by
      have hsub1 : ∀ b ∈ L4, (b ∩ P).card ≤ ((b ∩ P).card - 1) + 1 := fun b _ => by omega
      have hs := sum_le_sum hsub1
      rw [sum_add_distrib, sum_const, hn4, smul_eq_mul, mul_one] at hs
      rw [← mul_sum]
      omega
    have h2sum : ∑ b ∈ L4, 2 * ((b ∩ P).card - 1) ≤ ∑ b ∈ L4, (b ∩ P).card * ((b ∩ P).card - 1) :=
      sum_le_sum hpt
    omega
  have hP1_eq : (P.filter fun v => d4 v = 0).card + (P.filter fun v => d4 v = 1).card = P.card := by
    have hu : P = (P.filter fun v => d4 v = 0) ∪ (P.filter fun v => d4 v = 1) := by
      ext v; simp only [mem_union, mem_filter]
      constructor
      · intro hv; rcases htypes v hv with ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩ | ⟨h4,_⟩
        · exact Or.inl ⟨hv, h4⟩
        · exact Or.inl ⟨hv, h4⟩
        · exact Or.inr ⟨hv, h4⟩
        · exact Or.inl ⟨hv, h4⟩
        · exact Or.inr ⟨hv, h4⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hd : Disjoint (P.filter fun v => d4 v = 0) (P.filter fun v => d4 v = 1) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    conv_rhs => rw [hu, card_union_of_disjoint hd]
  have hP0_le : (P.filter fun v => d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => d4 v = 0).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have hP1_le : (P.filter fun v => d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => d4 v = 1).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
  have h3P0_P1 : 3 * (P.filter fun v => d4 v = 0).card + (P.filter fun v => d4 v = 1).card ≤ 9 := by omega
  have hsum_d2_ge : 7 * P.card ≤ ∑ v ∈ P, d2 v := by
    calc 7 * P.card = ∑ _v ∈ P, 7 := by simp [mul_comm]
      _ ≤ ∑ v ∈ P, d2 v := sum_le_sum fun v hv => (mem_filter.mp hv).2
  have hPpos : 1 ≤ P.card := card_pos.mpr hPne
  refine ⟨fun h5 => ?_, fun h4 => ?_, fun h3 => ?_⟩
  · have : P.card = 5 ∨ P.card = 6 ∨ P.card = 7 ∨ P.card = 8 := by omega
    rcases this with hp | hp | hp | hp
    · rw [hp] at hsum_d2_le hsum_d2_ge ⊢; omega
    · rw [hp] at hsum_d2_le hsum_d2_ge ⊢; omega
    · have hne2 := hnon_e2_ge 1 (by omega)
      rw [hp] at hsum_d2_le hsum_d2_ge ⊢; omega
    · have hne2 := hnon_e2_ge 3 (by omega)
      rw [hp] at hsum_d2_le hsum_d2_ge ⊢; omega
  · rw [h4] at hsum_d2_le hsum_d2_ge ⊢; omega
  · have : P.card = 1 ∨ P.card = 2 ∨ P.card = 3 := by omega
    have hsum_le_12_10 : ∑ v ∈ P, d2 v ≤ 10 * P.card + 2 := by
      have hpt : ∀ v ∈ P, d2 v ≤ 10 + (if d4 v = 0 ∧ d3 v = 0 then 2 else 0) := fun v hv => by
        rcases htypes v hv with ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ | ⟨h4, h3, h2⟩ <;> simp [h4, h3, h2]
      have hs := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm P.card 10, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hs
      have hsub00 : (P.filter fun v => d4 v = 0 ∧ d3 v = 0).card ≤ 1 :=
        (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩).trans hc00_le1
      omega
    have hn3_le8 : n3 ≤ 8 := by
      have : (L.filter fun b => 3 ≤ b.card).card = 5 + n3 := by
        have hu : (L.filter fun b => 3 ≤ b.card) = (L.filter fun b => b.card = 4) ∪ (L.filter fun b => b.card = 3) := by
          ext x; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨hL, h3'⟩; have := hb4 x hL; by_cases h4' : x.card = 4; exact Or.inl ⟨hL, h4'⟩; exact Or.inr ⟨hL, by omega⟩
          · rintro (⟨hL, h4'⟩ | ⟨hL, h3'⟩) <;> exact ⟨hL, by omega⟩
        have hd : Disjoint (L.filter fun b => b.card = 4) (L.filter fun b => b.card = 3) :=
          disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        rw [hu, card_union_of_disjoint hd, hn4]
      omega
    rcases this with hp | hp | hp
    · rw [hp] at hsum_le_12_10 hsum_d2_ge ⊢; omega
    · rw [hp] at hsum_le_12_10 hsum_d2_ge ⊢; omega
    · rw [hp] at hsum_d2_le hsum_d2_ge ⊢; omega
end E19L1

namespace E19H2H1Base
open E19L1
private lemma mF {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α} (h : a ∈ s.filter p) : a ∈ s /\ p a := mem_filter.mp h
private lemma mFr {α : Type*} {s : Finset α} {p : α -> Prop} [DecidablePred p] {a : α} (h : a ∈ s /\ p a) : a ∈ s.filter p := mem_filter.mpr h
private lemma mI {α : Type*} [DecidableEq α] {a b : α} {s : Finset α} (h : a ∈ insert b s) : a = b \/ a ∈ s := mem_insert.mp h
private lemma mS {α : Type*} {a b : α} (h : a ∈ ({b} : Finset α)) : a = b := mem_singleton.mp h
private lemma mfp {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s ∧ p a := Finset.mem_filter.mp h
private lemma mfr {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s ∧ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
private lemma clc {α : Type*} {s t : Finset α} (h : s ⊆ t) : s.card ≤ t.card := Finset.card_le_card h
private lemma eoscl {α : Type*} {s t : Finset α} (h : s ⊆ t) (hc : t.card ≤ s.card) : s = t := Finset.eq_of_subset_of_card_le h hc
private lemma csaci {α : Type*} [DecidableEq α] (s t : Finset α) : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
private lemma fs {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) : s.filter p ⊆ s := Finset.filter_subset p s
private lemma cuod {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint h
private lemma ceom {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem h
private lemma csos {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) : (t \ s).card = t.card - s.card := Finset.card_sdiff_of_subset h
private lemma dlp {α : Type*} {s t : Finset α} (h : ∀ a, a ∈ s → a ∉ t) : Disjoint s t := Finset.disjoint_left.mpr h
lemma build_precover_from_base (L : Finset (Finset (Fin 13)))
    {k m : ℕ} (S : Fin k -> (Finset (Fin 13)))
    (R : Finset (Fin k))
    (N_base : Fin k -> Finset (Finset (Fin 13)))
    (hNb_sub : ∀ c, N_base c ⊆ L.filter fun e => e.card = 2)
    (hNb_match : ∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
    (hNb_disjS : ∀ c, ∀ e ∈ N_base c, Disjoint e (S c))
    (hNb_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N_base j1) (N_base j2))
    (hNb_out : ∀ c, c ∉ R -> N_base c = ∅)
    (A_all : Fin k -> (Finset (Fin 13)))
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
    ∃ N0 : Fin k -> Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) /\
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) /\
      (∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2)) /\
      (∀ v : Fin 13, need v <=
        ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  let baseE : Finset (Finset (Fin 13)) := R.biUnion N_base
  have hbase_cov : ∀ v : Fin 13,
      (R.filter fun c => v ∈ A_all c).card <=
      ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ baseE).card := by
    intro v
    let Rv := R.filter fun c => v ∈ A_all c
    have hex : ∀ c ∈ Rv, ∃ e ∈ N_base c, v ∈ e := fun c hc =>
      hNb_cov c (mF hc).1 v (mF hc).2
    let f : Fin k -> (Finset (Fin 13)) := fun c => if h : c ∈ Rv then (hex c h).choose else ∅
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
      ∃ M : Fin s -> Finset (Finset (Fin 13)),
        (∀ i : Fin s, M i ⊆ L2) /\
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ -> Disjoint e₁ e₂) /\
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) /\
        (∀ i : Fin s, Disjoint (M i) baseE) /\
        (∀ i j : Fin s, i ≠ j -> Disjoint (M i) (M j)) /\
        (∀ v : Fin 13,
          need v - (univ.filter fun t' : Fin m => s <= t'.1 /\ v ∈ A_all (cols t')).card <=
          ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ (baseE ∪ univ.biUnion M)).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k -> Finset (Finset (Fin 13)) := fun c =>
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
    have hbi0 : (univ : Finset (Fin 0)).biUnion (Fin.elim0 : Fin 0 -> Finset (Finset (Fin 13))) = ∅ := by simp
    rw [hfilt, hbi0, union_empty]
    have h1 := hneed v; have h2 := hbase_cov v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hdisjB, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset (Finset (Fin 13)) := baseE ∪ univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 /\ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (univ.filter fun t' : Fin m => t.1 < t'.1 /\ v ∈ A_all (cols t')).card
    let Eavail : Finset (Finset (Fin 13)) := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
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
    let M' : Fin (s + 1) -> Finset (Finset (Fin 13)) := fun i => if h : i.1 < s then M ⟨i.1, h⟩ else Mt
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
lemma edge_of_N2 (L : Finset (Finset (Fin 13)))
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    {v u : Fin 13} (hvu : u ∈ (L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) :
    ({v, u} : (Finset (Fin 13))) ∈ L /\ ({v, u} : (Finset (Fin 13))).card = 2 /\ u ≠ v := by
  obtain ⟨e, hef, hue⟩ := mem_biUnion.mp hvu
  obtain ⟨heL, he2, hve⟩ := mF hef
  obtain ⟨huv, heu⟩ := mem_erase.mp hue
  have hsub : ({v, u} : (Finset (Fin 13))) ⊆ e := fun x hx => by
    rcases mI hx with rfl | hx'
    · exact hve
    · rw [mS hx']; exact heu
  have hcard2 : ({v, u} : (Finset (Fin 13))).card = 2 := by rw [card_pair huv.symm]
  have heq : ({v, u} : (Finset (Fin 13))) = e := eq_of_subset_of_card_le hsub (by omega)
  exact ⟨heq ▸ heL, hcard2, huv⟩
lemma card_N2_sdiff_eq_avail (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (v : Fin 13) (B : (Finset (Fin 13))) (hvB : v ∉ B) :
    (((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v) \ B).card =
      ((L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e B).card := by
  let N2v := (L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v
  let Av := (L.filter fun e => e.card = 2 /\ v ∈ e).filter fun e => Disjoint e B
  refine card_bij (fun u _ => ({v, u} : (Finset (Fin 13)))) ?_ ?_ ?_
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
    have hu1 : u₁ ∈ ({v, u₂} : (Finset (Fin 13))) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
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
    have hsub : ({v, u} : (Finset (Fin 13))) ⊆ e := fun x hx => by
      rcases mI hx with rfl | hx'
      · exact hve
      · rw [mS hx']; exact mem_of_mem_erase hu_er
    have hne : u ≠ v := (mem_erase.mp hu_er).1
    exact eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm]; omega)
lemma card_N2_eq_d2 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 /\ v ∈ e).biUnion fun e => e.erase v).card =
      (L.filter fun e => e.card = 2 /\ v ∈ e).card := by
  have h := card_N2_sdiff_eq_avail L hlin v ∅ (notMem_empty v)
  simp only [sdiff_empty, disjoint_empty_right, filter_true] at h
  exact h
lemma biUnion_inter_card_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (F₁ F₂ : Finset (Finset (Fin 13))) (hF1 : F₁ ⊆ L) (hF2 : F₂ ⊆ L) (hdisj : Disjoint F₁ F₂) :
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
lemma avail_union_pair_bound (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 <= b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    {k : ℕ} (c3 : ↑L3 -> Fin k) (S : Fin k -> (Finset (Fin 13)))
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
lemma extremal_close_of_forest_precover (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 <= a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b -> (a ∩ b).card <= 1)
    (hcov : ∀ i j : Fin 13, i ≠ j -> ∃ e ∈ L, i ∈ e /\ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card <= 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 <= b.card, a ∈ M) /\
      (∀ a ∈ M, 13 <= ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) /\
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 <= b.card) -> Fin k) (N : Fin k -> Finset (Finset (Fin 13))),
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
    (N0 : Fin k -> Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ -> Disjoint e₁ e₂)
    (hN0_disjB : ∀ A, ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ j1 j2, j1 ≠ j2 -> Disjoint (N0 j1) (N0 j2))
    (P T : (Finset (Fin 13))) (_hTP : T ⊆ P)
    (keep : Finset (Finset (Fin 13))) (hkeep_sub : keep ⊆ univ.biUnion N0)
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
  let rem := fun (F : Fin k -> Finset (Finset (Fin 13))) (v : Fin 13) =>
    ((L.filter fun e => e.card = 2 /\ v ∈ e) \ univ.biUnion F).card
  let key := fun (F : Fin k -> Finset (Finset (Fin 13))) => 78 - (univ.biUnion F).card
  let Valid := fun (F : Fin k -> Finset (Finset (Fin 13))) =>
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
    have hsub : L2.card <= L.card := card_le_card (filter_subset (fun e : (Finset (Fin 13)) => e.card = 2) L)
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
  have hedge_f : ∀ u w : Fin 13, u ≠ w -> ({u, w} : (Finset (Fin 13))) ∈ L2 \ univ.biUnion N ->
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
    let N' : Fin k -> Finset (Finset (Fin 13)) := fun c => if c = c0 then insert {u, w} (N c0) else N c
    have hbiU' : univ.biUnion N' = insert {u, w} (univ.biUnion N) := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨c, hc⟩; by_cases hcc0 : c = c0
        · subst hcc0; have hc' : f ∈ insert ({u, w} : (Finset (Fin 13))) (N c) := by simpa only [N', if_pos rfl] using hc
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
          have he₁' : e₁ ∈ insert ({u, w} : (Finset (Fin 13))) (N c) := by simpa only [N', if_pos rfl] using he₁
          have he₂' : e₂ ∈ insert ({u, w} : (Finset (Fin 13))) (N c) := by simpa only [N', if_pos rfl] using he₂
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
        · have hf' : f ∈ insert ({u, w} : (Finset (Fin 13))) (N c0) := by simpa only [N', hcc0, if_pos rfl] using hf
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
lemma exists_Phi_min_schedule_gen {k : ℕ} (hk8 : k <= 8)
    (P : (Finset (Fin 13))) (avail : Fin 13 -> Fin k -> ℕ) (need : Fin 13 -> ℕ) (cap : Fin k -> ℕ)
    (hav_le13 : ∀ v c, avail v c <= 13)
    (cA cAv : ℕ) (fm : Finset (Fin k)) (A_fix : Fin k -> (Finset (Fin 13)))
    (hex : ∃ A : Fin k -> (Finset (Fin 13)),
      (∀ c, A c ⊆ P) /\
      (∀ c, ∀ v ∈ A c, 1 <= avail v c) /\
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
      (∀ c, (A c).card <= cap c) /\
      (∀ c ∈ fm, A c = A_fix c)) :
    ∃ A : Fin k -> (Finset (Fin 13)),
      (∀ c, A c ⊆ P) /\
      (∀ c, ∀ v ∈ A c, 1 <= avail v c) /\
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
      (∀ c, (A c).card <= cap c) /\
      (∀ c ∈ fm, A c = A_fix c) /\
      (∀ v ∈ P, ∀ j1 j2 : Fin k, j1 ≠ j2 -> j1 ∉ fm -> j2 ∉ fm ->
        v ∈ A j1 -> 1 <= avail v j2 -> v ∉ A j2 -> (A j2).card + 1 <= cap j2 ->
        cA * (A j1).card + cAv * avail v j2 <= cA * ((A j2).card + 1) + cAv * avail v j1) := by
  let Valid : (Fin k -> (Finset (Fin 13))) -> Prop := fun A =>
    (∀ c, A c ⊆ P) /\ (∀ c, ∀ v ∈ A c, 1 <= avail v c) /\
    (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) /\
    (∀ c, (A c).card <= cap c) /\ (∀ c ∈ fm, A c = A_fix c)
  let phi : (Fin k -> (Finset (Fin 13))) -> ℕ := fun A =>
    cA * (∑ c : Fin k, (A c).card ^ 2) + 2 * cAv * (∑ c : Fin k, ∑ v ∈ A c, (13 - avail v c))
  have hexn : ∃ n : ℕ, ∃ A : Fin k -> (Finset (Fin 13)), Valid A /\ phi A = n := by
    obtain ⟨A₀, h1, h2, h3, h4, h5⟩ := hex; exact ⟨phi A₀, A₀, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  obtain ⟨A, hAV, hAphi⟩ := Nat.find_spec hexn
  have hAmin : ∀ A' : Fin k -> (Finset (Fin 13)), Valid A' -> phi A <= phi A' := fun A' hA' =>
    hAphi ▸ Nat.find_min' hexn ⟨A', hA', rfl⟩
  obtain ⟨hAsub, hAval, hAdeg, hAcap, hAfix⟩ := hAV
  refine ⟨A, hAsub, hAval, hAdeg, hAcap, hAfix, ?_⟩
  intro v hvP j1 j2 hne hc1nf hc2nf hv1 hav2 hv2 hroom
  let A' : Fin k -> (Finset (Fin 13)) := fun c =>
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
lemma avail_le_sub_w (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) (B : (Finset (Fin 13))) (hvB : v ∉ B) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card ≤ 12 - B.card := by
  rw [← card_N2_sdiff_eq_avail L hlin v B hvB]
  have hsub : ((L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) \ B ⊆
      (univ \ B).erase v := fun u hu => by
    obtain ⟨huN, huB⟩ := mem_sdiff.mp hu
    exact mem_erase.mpr ⟨(edge_of_N2 L hlin huN).2.2, mem_sdiff.mpr ⟨mem_univ u, huB⟩⟩
  have hle := clc hsub
  have hv_mem : v ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ v, hvB⟩
  rw [ceom hv_mem, csos (subset_univ B), card_univ, Fintype.card_fin] at hle
  omega
lemma avail_ge_exact_bonus (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → (Finset (Fin 13)))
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
    dlp fun u huA huN => by
      obtain ⟨huv, huA'⟩ := mem_erase.mp huA
      obtain ⟨hL, h2, _⟩ := edge_of_N2 L hlin huN
      have hAL := (mem_L3_filter hL3_def A).1
      have hA3 := (mem_L3_filter hL3_def A).2
      have hvA := (mfp hA).2
      have hne : ({v, u} : (Finset (Fin 13))) ≠ A.1 := fun h => by rw [h] at h2; omega
      have hsub : ({v, u} : (Finset (Fin 13))) ⊆ ({v, u} : (Finset (Fin 13))) ∩ A.1 := fun x hx =>
        mem_inter.mpr ⟨hx, by rcases mem_insert.mp hx with rfl | hx'; exact hvA; rw [mem_singleton.mp hx']; exact huA'⟩
      have := (clc hsub).trans (hlin _ hL A.1 hAL hne)
      omega
  have hBv_pw : (Bv : Set ↑L3).PairwiseDisjoint (fun A => A.1.erase v) := fun A hA B hB hne =>
    dlp fun u huA huB => by
      have huv := (mem_erase.mp huA).1
      have hAL := (mem_L3_filter hL3_def A).1
      have hBL := (mem_L3_filter hL3_def B).1
      have hsub : ({v, u} : (Finset (Fin 13))) ⊆ A.1 ∩ B.1 := fun x hx => by
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_inter.mpr ⟨(mfp hA).2, (mfp hB).2⟩
        · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨(mem_erase.mp huA).2, (mem_erase.mp huB).2⟩
      have := (clc hsub).trans (hlin A.1 hAL B.1 hBL (fun h => hne (Subtype.ext h)))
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
    rw [← card_biUnion hpw_S]; exact clc hsub_sdiff
  have hN2_id : (N2v \ S c).card + (S c).card = d2v + (S c \ N2v).card := by
    have h1 := csaci N2v (S c)
    have h2 := csaci (S c) N2v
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
      have hAeq : A = B₀ := mem_singleton.mp (hB₀ ▸ mfr ⟨mem_attach _ _, rfl⟩)
      rw [hS_def (c3 A), hB₀, singleton_biUnion, ← hAeq]
    have hpwF : (F : Set ↑L3).PairwiseDisjoint (fun X => X.1 ∩ A.1) := fun X hX Y hY hne => by
      have hd : Disjoint X.1 Y.1 := by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, hu1, hu2⟩ := hnd
        exact hc3 X Y hne ⟨u, mem_inter.mpr ⟨hu1, hu2⟩⟩ ((hF X hX).1.trans (hF Y hY).1.symm)
      exact hd.mono inter_subset_left inter_subset_left
    have hsubF : F.biUnion (fun X => X.1 ∩ A.1) ⊆ A.1 ∩ S c := biUnion_subset.mpr fun X hX u hu =>
      mem_inter.mpr ⟨(mem_inter.mp hu).2, by rw [hS_def c]; exact mem_biUnion.mpr ⟨X, mfr ⟨mem_attach _ _, (hF X hX).1⟩, (mem_inter.mp hu).1⟩⟩
    calc F.card = ∑ _X ∈ F, 1 := by simp
      _ ≤ ∑ X ∈ F, (X.1 ∩ A.1).card := sum_le_sum fun X hX => by
          rw [← hSA_eq]; exact card_pos.mpr (hw2_inter c (c3 A) X (hF X hX).1 (hF X hX).2)
      _ = (F.biUnion fun X => X.1 ∩ A.1).card := (card_biUnion hpwF).symm
      _ ≤ (A.1 ∩ S c).card := clc hsubF
  have hmeet_a2 : ∀ (A : ↑L3), A.1.card = 4 → a c = 2 → 1 ≤ (A.1 ∩ S c).card := by
    intro A hA4 ha2
    have hge2 : 2 ≤ (L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4).card := by rw [← ha_def c]; omega
    obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
    obtain ⟨X₁, X₂, h12, hs2eq⟩ := card_eq_two.mp hs2card
    have hm1 := hs2sub (hs2eq ▸ mem_insert_self _ _)
    have hm2 := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hd12 : Disjoint X₁.1 X₂.1 := by
      by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, hu1, hu2⟩ := hnd
      exact hc3 X₁ X₂ h12 ⟨u, mem_inter.mpr ⟨hu1, hu2⟩⟩ ((mfp hm1).2.1.trans (mfp hm2).2.1.symm)
    refine card_pos.mpr ?_
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hAd : Disjoint A.1 (S c) := disjoint_iff_inter_eq_empty.mpr hemp
    have hsub1 : X₁.1 ⊆ S c := by rw [hS_def c]; exact subset_biUnion_of_mem (u := fun Z : ↑L3 => Z.1) (mfr ⟨mem_attach _ _, (mfp hm1).2.1⟩)
    have hsub2 : X₂.1 ⊆ S c := by rw [hS_def c]; exact subset_biUnion_of_mem (u := fun Z : ↑L3 => Z.1) (mfr ⟨mem_attach _ _, (mfp hm2).2.1⟩)
    exact hno3 ⟨A.1, (mem_L3_filter hL3_def A).1, X₁.1, (mem_L3_filter hL3_def X₁).1,
      X₂.1, (mem_L3_filter hL3_def X₂).1, hA4, (mfp hm1).2.2, (mfp hm2).2.2,
      hAd.mono_right hsub1, hAd.mono_right hsub2, hd12⟩
  let B3 := L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ (S (c3 A)).card = 3
  let B4 := L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ (S (c3 A)).card = 4
  let B4hi := L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ 5 ≤ (S (c3 A)).card
  have hsubU : B3 ∪ B4 ∪ B4hi ⊆ Bv := union_subset (union_subset
    (fun A hA => mfr ⟨mem_attach _ _, (mfp hA).2.1⟩)
    (fun A hA => mfr ⟨mem_attach _ _, (mfp hA).2.1⟩))
    (fun A hA => mfr ⟨mem_attach _ _, (mfp hA).2.1⟩)
  have hd34 : Disjoint B3 B4 := dlp fun A h1 h2 => by
    have := (mfp h1).2.2.1; have := (mfp h2).2.2.1; omega
  have hd34hi : Disjoint (B3 ∪ B4) B4hi := dlp fun A h1 h2 => by
    have h5 := (mfp h2).2.2.2
    rcases mem_union.mp h1 with ha | hb
    · have := (mfp ha).2.2.2; omega
    · have := (mfp hb).2.2.2; omega
  have hB3_lb : ∀ A ∈ B3, bf3 ≤ (A.1 ∩ S c).card := fun A hA => by
    have hwA : (S (c3 A)).card = 3 := (mfp hA).2.2.2
    let F4 := if 8 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4 else ∅
    let F3 := if 7 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3 else ∅
    have hdF : Disjoint F4 F3 := dlp fun X h1 h2 => by
      dsimp only [F4, F3] at h1 h2; split_ifs at h1 <;> split_ifs at h2
      · have := (mfp h1).2.2; have := (mfp h2).2.2; omega
      all_goals exact absurd ‹_› (notMem_empty _)
    have hle := hmeet_cnt A (by omega) (F4 ∪ F3) (fun X hX => by
      rcases mem_union.mp hX with h1 | h2
      · dsimp only [F4] at h1; split_ifs at h1 with h8
        · exact ⟨(mfp h1).2.1, by have := (mfp h1).2.2; omega⟩
        · exact absurd h1 (notMem_empty _)
      · dsimp only [F3] at h2; split_ifs at h2 with h7
        · exact ⟨(mfp h2).2.1, by have := (mfp h2).2.2; omega⟩
        · exact absurd h2 (notMem_empty _))
    rw [cuod hdF] at hle
    have hF4c : F4.card = if 8 ≤ (S c).card then a c else 0 := by dsimp only [F4]; split_ifs <;> simp [ha_def]
    have hF3c : F3.card = if 7 ≤ (S c).card then b c else 0 := by dsimp only [F3]; split_ifs <;> simp [hb_def]
    rw [hF4c, hF3c] at hle
    exact (min_le_right _ _).trans hle
  have hB4_lb : ∀ A ∈ B4, bf4 ≤ (A.1 ∩ S c).card := fun A hA => by
    have hwA : (S (c3 A)).card = 4 := (mfp hA).2.2.2
    have hA4 : A.1.card = 4 := (mfp hA).2.2.1
    let F4 := if 9 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 4 else ∅
    let F3 := if 8 ≤ (S c).card then L3.attach.filter fun X => c3 X = c ∧ X.1.card = 3 else ∅
    have hdF : Disjoint F4 F3 := dlp fun X h1 h2 => by
      dsimp only [F4, F3] at h1 h2; split_ifs at h1 <;> split_ifs at h2
      · have := (mfp h1).2.2; have := (mfp h2).2.2; omega
      all_goals exact absurd ‹_› (notMem_empty _)
    have hle1 := hmeet_cnt A (by omega) (F4 ∪ F3) (fun X hX => by
      rcases mem_union.mp hX with h1 | h2
      · dsimp only [F4] at h1; split_ifs at h1 with h9
        · exact ⟨(mfp h1).2.1, by have := (mfp h1).2.2; omega⟩
        · exact absurd h1 (notMem_empty _)
      · dsimp only [F3] at h2; split_ifs at h2 with h8
        · exact ⟨(mfp h2).2.1, by have := (mfp h2).2.2; omega⟩
        · exact absurd h2 (notMem_empty _))
    rw [cuod hdF] at hle1
    have hF4c : F4.card = if 9 ≤ (S c).card then a c else 0 := by dsimp only [F4]; split_ifs <;> simp [ha_def]
    have hF3c : F3.card = if 8 ≤ (S c).card then b c else 0 := by dsimp only [F3]; split_ifs <;> simp [hb_def]
    rw [hF4c, hF3c] at hle1
    have hle2 : (if a c = 2 then 1 else 0) ≤ (A.1 ∩ S c).card := by
      split_ifs with ha2; exact hmeet_a2 A hA4 ha2; exact Nat.zero_le _
    exact (min_le_right _ _).trans (max_le hle1 hle2)
  have hB4hi_lb : ∀ A ∈ B4hi, (if a c = 2 then 1 else 0) ≤ (A.1 ∩ S c).card := fun A hA => by
    split_ifs with ha2; exact hmeet_a2 A (mfp hA).2.2.1 ha2; exact Nat.zero_le _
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
lemma avail_zero_of_mem_S (L : Finset (Finset (Fin 13))) (S : (Finset (Fin 13))) (v : Fin 13) (hvS : v ∈ S) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hdisj
  exact disjoint_left.mp hdisj (mfp he).2.2 hvS
lemma not_mem_S_of_avail_pos (L : Finset (Finset (Fin 13))) (S : (Finset (Fin 13))) (v : Fin 13)
    (hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card) :
    v ∉ S := fun hvS => by
  have := avail_zero_of_mem_S L S v hvS; omega
lemma avail_ge_d2_sub_w (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (S : (Finset (Fin 13))) (v : Fin 13) (hvS : v ∉ S) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card + S.card := by
  rw [← card_N2_sdiff_eq_avail L hlin v S hvS, ← card_N2_eq_d2 L hlin v]
  let N2v := (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v
  change N2v.card ≤ (N2v \ S).card + S.card
  have h1 := csaci N2v S
  have h2 : (N2v ∩ S).card ≤ S.card := clc inter_subset_right
  omega
lemma color_block_count_eq_a_add_b (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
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
  have hd : Disjoint F4 F3 := dlp fun A h1 h2 => by
    have := (mfp h1).2.2; have := (mfp h2).2.2; omega
  change F.card = F4.card + F3.card
  rw [hu, cuod hd]
lemma avail_add_avail_ge (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (c3 : ↑L3 → Fin k) (S : Fin k → (Finset (Fin 13)))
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
lemma inS_card_eq_d3_add_d4 (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    {k : ℕ} (c3 : ↑L3 → Fin k) (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (S : Fin k → (Finset (Fin 13))) (hS_def : ∀ c, S c = (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1)
    (v : Fin 13) :
    (univ.filter fun c : Fin k => v ∈ S c).card =
      (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
  let Bv := L3.attach.filter fun A => v ∈ A.1
  have himg : univ.filter (fun c : Fin k => v ∈ S c) = Bv.image c3 := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_image, Bv]
    rw [hS_def c, mem_biUnion]
    constructor
    · rintro ⟨A, hA, hvA⟩; exact ⟨A, ⟨mem_attach _ _, hvA⟩, (mfp hA).2⟩
    · rintro ⟨A, ⟨_, hvA⟩, rfl⟩; exact ⟨A, mfr ⟨mem_attach _ _, rfl⟩, hvA⟩
  have hinj : Set.InjOn c3 Bv := fun A hA B hB hEq => by
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mfp hA).2, (mfp hB).2⟩⟩ hEq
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
        · exact ⟨⟨x, hL3_def ▸ mfr ⟨hL, by omega⟩⟩, hv, rfl⟩
        · exact ⟨⟨x, hL3_def ▸ mfr ⟨hL, by omega⟩⟩, hv, rfl⟩
    rw [← hval, card_image_of_injective _ Subtype.val_injective]
  have hdisj : Disjoint B4 B3 := dlp fun x h1 h2 => by
    have := (mfp h1).2.1; have := (mfp h2).2.1; omega
  rw [hbij, cuod hdisj]
lemma exists_sched_of_hall {k : ℕ} (P : (Finset (Fin 13))) (avail : Fin 13 → Fin k → ℕ)
    (need : Fin 13 → ℕ) (cap : Fin k → ℕ)
    (hneed_le : ∀ v ∈ P, need v ≤ (univ.filter fun c : Fin k => 1 ≤ avail v c).card)
    (hhall : ∀ T : Finset (Fin k), (∀ c ∈ T, cap c < P.card) → (∀ c ∈ T, ∃ v ∈ P, 1 ≤ avail v c) → T.Nonempty →
      ∑ v ∈ P, (need v - (univ.filter fun c : Fin k => c ∉ T ∧ 1 ≤ avail v c).card) ≤ ∑ c ∈ T, cap c) :
    ∃ A : Fin k → (Finset (Fin 13)),
      (∀ c, A c ⊆ P) ∧
      (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
      (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v) ∧
      (∀ c, (A c).card ≤ cap c) := by
  let Valid0 : (Fin k → (Finset (Fin 13))) → Prop := fun A =>
    (∀ c, A c ⊆ P) ∧
    (∀ c, ∀ v ∈ A c, 1 ≤ avail v c) ∧
    (∀ v ∈ P, (univ.filter fun c : Fin k => v ∈ A c).card = need v)
  let ov : (Fin k → (Finset (Fin 13))) → ℕ := fun A => ∑ c : Fin k, ((A c).card - cap c)
  have hex0 : ∃ n : ℕ, ∃ A : Fin k → (Finset (Fin 13)), Valid0 A ∧ ov A = n := by
    have hpick : ∀ v ∈ P, ∃ Cv : Finset (Fin k),
        (∀ c ∈ Cv, 1 ≤ avail v c) ∧ Cv.card = need v := fun v hv => by
      obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (hneed_le v hv)
      exact ⟨T, fun c hc => (mfp (hTs hc)).2, hTc⟩
    let A0 : Fin k → (Finset (Fin 13)) := fun c => P.filter fun v => if hv : v ∈ P then c ∈ (hpick v hv).choose else False
    refine ⟨ov A0, A0, ⟨fun c => fs _ _, fun c v hv => ?_, fun v hv => ?_⟩, rfl⟩
    · have hvP := (mfp hv).1
      have hc := (mfp hv).2
      rw [dif_pos hvP] at hc
      exact (hpick v hvP).choose_spec.1 c hc
    · have heq : (univ.filter fun c : Fin k => v ∈ A0 c) = (hpick v hv).choose := by ext c; simp [A0, hv]
      rw [heq]; exact (hpick v hv).choose_spec.2
  let m_min := Nat.find hex0
  obtain ⟨A, hAV, hAov⟩ := Nat.find_spec hex0
  have hmin : ∀ A' : Fin k → (Finset (Fin 13)), Valid0 A' → m_min ≤ ov A' := fun A' hA' =>
    Nat.find_min' hex0 ⟨A', hA', rfl⟩
  by_cases hm0 : m_min = 0
  · refine ⟨A, hAV.1, hAV.2.1, hAV.2.2, fun c => ?_⟩
    have h0 : ∑ c' : Fin k, ((A c').card - cap c') = 0 := hm0 ▸ hAov
    have hle := single_le_sum (f := fun c' : Fin k => (A c').card - cap c') (fun _ _ => Nat.zero_le _) (mem_univ c)
    omega
  ·
    have hno_path : ∀ (r : ℕ) (B : Fin k → (Finset (Fin 13))), Valid0 B → ov B = m_min →
        ∀ (f : Fin (r + 1) → Fin k), Function.Injective f →
        cap (f ⟨0, by omega⟩) < (B (f ⟨0, by omega⟩)).card →
        (∀ i : Fin r, ∃ v ∈ B (f ⟨i.1, by omega⟩), 1 ≤ avail v (f ⟨i.1 + 1, by omega⟩) ∧ v ∉ B (f ⟨i.1 + 1, by omega⟩)) →
        cap (f ⟨r, by omega⟩) ≤ (B (f ⟨r, by omega⟩)).card := by
      intro r
      induction r with
      | zero =>
        intro B _ _ f _ h0 _; exact le_of_lt h0
      | succ r' ih =>
        intro B hBV hBov f hfinj h0 hstep
        by_contra hlt
        push Not at hlt
        let f_pre : Fin (r' + 1) → Fin k := fun j => f ⟨j.1, by omega⟩
        have hfpre_inj : Function.Injective f_pre := fun i j hij =>
          Fin.ext (by have := Fin.mk.inj (hfinj hij); omega)
        have hfk_ge : cap (f ⟨r', by omega⟩) ≤ (B (f ⟨r', by omega⟩)).card :=
          ih B hBV hBov f_pre hfpre_inj h0 (fun i => hstep ⟨i.1, by omega⟩)
        let c₁ := f ⟨r', by omega⟩
        let c₂ := f ⟨r' + 1, by omega⟩
        have hc12 : c₁ ≠ c₂ := fun h => by have := Fin.mk.inj (hfinj h); omega
        obtain ⟨v, hv1, hav2, hv2⟩ := hstep ⟨r', by omega⟩
        have hvP : v ∈ P := hBV.1 c₁ hv1
        let B' : Fin k → (Finset (Fin 13)) := fun c =>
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
              have h1 : (univ.filter fun c : Fin k => u ∈ B' c) = insert c₂ ((univ.filter fun c : Fin k => u ∈ B c).erase c₁) := by
                ext c; simp only [B', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
                by_cases h1c : c = c₁
                · subst h1c; simp [hc12]
                · by_cases h2c : c = c₂
                  · subst h2c; simp [hc12.symm]
                  · simp [h1c, h2c]
              rw [h1]
              have hc2not : c₂ ∉ (univ.filter fun c : Fin k => u ∈ B c).erase c₁ := fun h => hv2 (mfp (mem_erase.mp h).2).2
              have hc1in : c₁ ∈ univ.filter fun c : Fin k => u ∈ B c := mfr ⟨mem_univ c₁, hv1⟩
              rw [card_insert_of_notMem hc2not, ceom hc1in, hBV.2.2 u huP]
              have hpos : 1 ≤ need u := by rw [← hBV.2.2 u huP]; exact card_pos.mpr ⟨c₁, hc1in⟩
              omega
            · have h1 : (univ.filter fun c : Fin k => u ∈ B' c) = univ.filter fun c : Fin k => u ∈ B c := by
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
          rw [this, ceom hv1']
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
          have hstep' : ∀ i : Fin r', ∃ u ∈ B' (f_pre ⟨i.1, by omega⟩),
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
          have hfk_eq : f_pre ⟨r', by omega⟩ = c₁ := rfl
          rw [hfk_eq] at hcontra; omega
    let T := univ.filter fun c : Fin k =>
      ∃ (r : ℕ) (f : Fin (r + 1) → Fin k), Function.Injective f ∧
        cap (f ⟨0, by omega⟩) < (A (f ⟨0, by omega⟩)).card ∧
        f ⟨r, by omega⟩ = c ∧
        ∀ i : Fin r, ∃ v ∈ A (f ⟨i.1, by omega⟩), 1 ≤ avail v (f ⟨i.1 + 1, by omega⟩) ∧ v ∉ A (f ⟨i.1 + 1, by omega⟩)
    have hT_ge : ∀ c ∈ T, cap c ≤ (A c).card := fun c hc => by
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mfp hc).2
      rw [← hlast]; exact hno_path r A hAV hAov f hinj h0 hst
    have hCover_sub : ∀ c : Fin k, cap c < (A c).card → c ∈ T := fun c hc => by
      refine mfr ⟨mem_univ c, 0, fun _ => c, fun i j _ => Fin.ext (by have := i.2; have := j.2; omega), hc, rfl, fun i => Fin.elim0 i⟩
    have hex_over : ∃ c₀ : Fin k, cap c₀ < (A c₀).card := by
      by_contra h; push Not at h
      have h0 : ov A = 0 := sum_eq_zero fun c _ => by have := h c; omega
      omega
    have hT_closed : ∀ c₁ ∈ T, ∀ v ∈ A c₁, ∀ c₂ : Fin k, c₂ ∉ T → 1 ≤ avail v c₂ → v ∈ A c₂ := by
      intro c₁ hc1 v hv1 c₂ hc2n hav2
      by_contra hv2
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mfp hc1).2
      have hc2_not_f : ∀ j : Fin (r + 1), f j ≠ c₂ := fun j hfj => by
        apply hc2n
        let g : Fin (j.1 + 1) → Fin k := fun i => f ⟨i.1, by omega⟩
        refine mfr ⟨mem_univ c₂, j.1, g, fun a b hab => Fin.ext (by have := Fin.mk.inj (hinj hab); omega),
          h0, hfj, fun i => hst ⟨i.1, by omega⟩⟩
      let f' : Fin (r + 2) → Fin k := fun j => if h : j.1 < r + 1 then f ⟨j.1, h⟩ else c₂
      have hf'inj : Function.Injective f' := fun i j hij => by
        dsimp only [f'] at hij; split_ifs at hij with hi hj hj
        · exact Fin.ext (Fin.mk.inj (hinj hij))
        · exact absurd hij (hc2_not_f _)
        · exact absurd hij.symm (hc2_not_f _)
        · exact Fin.ext (by have := i.2; have := j.2; omega)
      apply hc2n
      refine mfr ⟨mem_univ c₂, r + 1, f', hf'inj, ?_, ?_, ?_⟩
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
    let T' := T.filter fun c => cap c < P.card
    have hT'_ne : T'.Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hex_over
      have hc0P : (A c₀).card ≤ P.card := clc (hAV.1 c₀)
      exact ⟨c₀, mfr ⟨hCover_sub c₀ hc₀, by omega⟩⟩
    have hT_diff_full : ∀ c ∈ T, c ∉ T' → A c = P ∧ cap c = P.card := fun c hcT hcn => by
      have hge : P.card ≤ cap c := by by_contra h; exact hcn (mfr ⟨hcT, by omega⟩)
      have hle1 : cap c ≤ (A c).card := hT_ge c hcT
      have hle2 : (A c).card ≤ P.card := clc (hAV.1 c)
      exact ⟨eoscl (hAV.1 c) (by omega), by omega⟩
    have hT'_closed : ∀ c₁ ∈ T', ∀ v ∈ A c₁, ∀ c₂ : Fin k, c₂ ∉ T' → 1 ≤ avail v c₂ → v ∈ A c₂ := by
      intro c₁ hc1 v hv1 c₂ hc2n hav2
      by_cases hc2T : c₂ ∈ T
      · rw [(hT_diff_full c₂ hc2T hc2n).1]; exact hAV.1 c₁ hv1
      · exact hT_closed c₁ (mfp hc1).1 v hv1 c₂ hc2T hav2
    have hsum_strict : ∑ c ∈ T', cap c < ∑ c ∈ T', (A c).card := by
      obtain ⟨c₀, hc₀⟩ := hex_over
      have hc0T' : c₀ ∈ T' := mfr ⟨hCover_sub c₀ hc₀, lt_of_lt_of_le hc₀ (clc (hAV.1 c₀))⟩
      exact sum_lt_sum (fun c hc => hT_ge c (mfp hc).1) ⟨c₀, hc0T', hc₀⟩
    have hdbl : ∑ c ∈ T', (A c).card = ∑ v ∈ P, (T'.filter fun c => v ∈ A c).card := by
      trans ∑ c ∈ T', ∑ v ∈ P, if v ∈ A c then 1 else 0
      · refine sum_congr rfl fun c _ => ?_
        rw [sum_boole, Nat.cast_id]
        congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => ⟨hAV.1 c h, h⟩, fun h => h.2⟩
      · rw [sum_comm]; refine sum_congr rfl fun v _ => ?_; rw [sum_boole, Nat.cast_id]
    have hpt : ∀ v ∈ P, (T'.filter fun c => v ∈ A c).card ≤ need v - (univ.filter fun c : Fin k => c ∉ T' ∧ 1 ≤ avail v c).card := by
      intro v hvP
      by_cases h0 : (T'.filter fun c => v ∈ A c).card = 0
      · omega
      · obtain ⟨c₁, hc1⟩ := card_pos.mp (by omega : 0 < (T'.filter fun c => v ∈ A c).card)
        have hpart : (T'.filter fun c => v ∈ A c).card + ((univ \ T').filter fun c => v ∈ A c).card = need v := by
          rw [← hAV.2.2 v hvP, ← cuod]
          · congr 1; ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
          · exact dlp fun c h1 h2 => (mem_sdiff.mp (mfp h2).1).2 (mfp h1).1
        have hsub : (univ.filter fun c : Fin k => c ∉ T' ∧ 1 ≤ avail v c) ⊆ (univ \ T').filter fun c => v ∈ A c := by
          intro c₂ hc2
          obtain ⟨_, hc2n, hav2⟩ := mfp hc2
          exact mfr ⟨mem_sdiff.mpr ⟨mem_univ c₂, hc2n⟩,
            hT'_closed c₁ (mfp hc1).1 v (mfp hc1).2 c₂ hc2n hav2⟩
        have hle := clc hsub
        omega
    have hT'_pos : ∀ c ∈ T', ∃ v ∈ P, 1 ≤ avail v c := fun c hc => by
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mfp (mfp hc).1).2
      cases r with
      | zero =>
        have hpos : 0 < (A c).card := by rw [← hlast]; omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨v, hAV.1 c hv, hAV.2.1 c v hv⟩
      | succ r' =>
        obtain ⟨v, hv1, hav2, _⟩ := hst ⟨r', by omega⟩
        have hlast' : f ⟨r' + 1, by omega⟩ = c := hlast
        rw [hlast'] at hav2
        exact ⟨v, hAV.1 _ hv1, hav2⟩
    have hhall_fail := hhall T' (fun c hc => (mfp hc).2) hT'_pos hT'_ne
    have hle_sum : ∑ c ∈ T', (A c).card ≤ ∑ v ∈ P, (need v - (univ.filter fun c : Fin k => c ∉ T' ∧ 1 ≤ avail v c).card) := by
      rw [hdbl]; exact sum_le_sum hpt
    omega
end E19H2H1Base

namespace E19P3Pure
private lemma mfp {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s ∧ p a := Finset.mem_filter.mp h
private lemma mfr {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s ∧ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
private lemma clc {α : Type*} {s t : Finset α} (h : s ⊆ t) : s.card ≤ t.card := Finset.card_le_card h
private lemma ceom {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem h
private lemma dlp {α : Type*} {s t : Finset α} (h : ∀ a, a ∈ s → a ∉ t) : Disjoint s t := Finset.disjoint_left.mpr h
lemma pair_eq_cases {a b c d : Fin 13} (h : ({a, b} : (Finset (Fin 13))) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 : a ∈ ({c, d} : (Finset (Fin 13))) := h ▸ mem_insert_self _ _
  have h2 : b ∈ ({c, d} : (Finset (Fin 13))) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  have h3 : c ∈ ({a, b} : (Finset (Fin 13))) := h.symm ▸ mem_insert_self _ _
  have h4 : d ∈ ({a, b} : (Finset (Fin 13))) := h.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> tauto
lemma pair_ne_of {a b c d : Fin 13} (h1 : a ≠ c ∨ b ≠ d) (h2 : a ≠ d ∨ b ≠ c) :
    ({a, b} : (Finset (Fin 13))) ≠ {c, d} := fun h => by
  rcases pair_eq_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.elim (fun h => h rfl) (fun h => h rfl)
  · exact h2.elim (fun h => h rfl) (fun h => h rfl)
lemma disj_pair_of_ne {a b c d : Fin 13} (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Disjoint ({a, b} : (Finset (Fin 13))) {c, d} := dlp fun z hz1 hz2 => by
  rcases mem_insert.mp hz1 with rfl | hz1 <;> rcases mem_insert.mp hz2 with h | hz2
  · exact h1 h
  · exact h2 (mem_singleton.mp hz2)
  · exact h3 ((mem_singleton.mp hz1).symm.trans h)
  · exact h4 ((mem_singleton.mp hz1).symm.trans (mem_singleton.mp hz2))
lemma single_match (x : (Finset (Fin 13))) :
    ∀ f1 ∈ ({x} : Finset (Finset (Fin 13))), ∀ f2 ∈ ({x} : Finset (Finset (Fin 13))), f1 ≠ f2 → Disjoint f1 f2 :=
  fun _ h1 _ h2 hne => absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
lemma pair_match {x y : (Finset (Fin 13))} (hd : Disjoint x y) :
    ∀ f1 ∈ ({x, y} : Finset (Finset (Fin 13))), ∀ f2 ∈ ({x, y} : Finset (Finset (Fin 13))), f1 ≠ f2 → Disjoint f1 f2 :=
  fun _ h1 _ h2 hne => by
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · rw [mem_singleton.mp h2']; exact hd
    · rw [mem_singleton.mp h1']; exact hd.symm
    · exact absurd ((mem_singleton.mp h1').trans (mem_singleton.mp h2').symm) hne
lemma disj_ss {x y : (Finset (Fin 13))} (h : x ≠ y) : Disjoint ({x} : Finset (Finset (Fin 13))) {y} :=
  dlp fun _ h1 h2 => h ((mem_singleton.mp h1).symm.trans (mem_singleton.mp h2))
lemma disj_sp {x y z : (Finset (Fin 13))} (h1 : x ≠ y) (h2 : x ≠ z) : Disjoint ({x} : Finset (Finset (Fin 13))) {y, z} :=
  dlp fun _ ha hb => by
    rcases mem_insert.mp hb with rfl | hb'
    · exact h1 (mem_singleton.mp ha).symm
    · exact h2 ((mem_singleton.mp ha).symm.trans (mem_singleton.mp hb'))
lemma disj_pp {x1 x2 y1 y2 : (Finset (Fin 13))} (h1 : x1 ≠ y1) (h2 : x1 ≠ y2) (h3 : x2 ≠ y1) (h4 : x2 ≠ y2) :
    Disjoint ({x1, x2} : Finset (Finset (Fin 13))) {y1, y2} :=
  dlp fun _ ha hb => by
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with h | hb'
    · exact h1 h
    · exact h2 (mem_singleton.mp hb')
    · exact h3 ((mem_singleton.mp ha').symm.trans h)
    · exact h4 ((mem_singleton.mp ha').symm.trans (mem_singleton.mp hb'))
lemma arith_wle8_sl0 {d4 d3 d2 n3 n4 lg deg w av : ℕ} {inT : Bool}
    (htype : (d4 = 0 ∧ d3 = 0 ∧ d2 = 12 ∧ inT = true) ∨
      (d4 = 0 ∧ d3 = 1 ∧ d2 = 10 ∧ inT = true) ∨
      (d4 = 1 ∧ d3 = 0 ∧ d2 = 9) ∨
      (d4 = 0 ∧ d3 = 2 ∧ d2 = 8) ∨
      (d4 = 1 ∧ d3 = 1 ∧ d2 = 7))
    (hn3 : n3 ≤ d3) (hn4 : n4 ≤ d4) (hlg : 2 ≤ lg) (hw6 : 6 ≤ w) (hw8 : w ≤ 8) (hdeg2 : 2 ≤ deg)
    (hdeg : deg + (lg - (n3 + n4)) ≤ (if inT then d2 - 6 else d2 - 5))
    (hlb6 : w = 6 → d2 + n3 + n4 - 6 ≤ av)
    (hlb7 : w = 7 → d2 + n3 + n4 - 7 ≤ av)
    (hlb8 : w = 8 → d2 + 2 * n3 + max n4 (if 1 ≤ d4 then 1 else 0) - 8 ≤ av)
    (hav : av ≤ deg - 1) :
    d2 = 9 ∧ inT = false ∧ lg = 2 ∧ n4 = 1 ∧ deg = 3 ∧ w = 8 ∧ av = 2 := by
  have hw : w = 6 ∨ w = 7 ∨ w = 8 := by omega
  rcases htype with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
  · cases inT <;> (rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega)
  · cases inT <;> (rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega)
  · cases inT <;> (rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega)
lemma arith_wle8_sl1 {d4 d3 d2 n3 n4 lg deg w av : ℕ}
    (htype : (d4 = 0 ∧ d3 = 0 ∧ d2 = 12) ∨
      (d4 = 0 ∧ d3 = 1 ∧ d2 = 10) ∨
      (d4 = 1 ∧ d3 = 0 ∧ d2 = 9) ∨
      (d4 = 0 ∧ d3 = 2 ∧ d2 = 8) ∨
      (d4 = 1 ∧ d3 = 1 ∧ d2 = 7))
    (hn3 : n3 ≤ d3) (hn4 : n4 ≤ d4) (hlg : 2 ≤ lg) (hw6 : 6 ≤ w) (hw8 : w ≤ 8) (hdeg1 : 1 ≤ deg) (hav1 : 1 ≤ av)
    (hdeg : deg + (lg - (n3 + n4)) ≤ d2 - 6)
    (hlb6 : w = 6 → d2 + n3 + n4 - 6 ≤ av)
    (hlb7 : w = 7 → d2 + n3 + n4 - 7 ≤ av)
    (hlb8 : w = 8 → d2 + 2 * n3 + max n4 (if 1 ≤ d4 then 1 else 0) - 8 ≤ av)
    (hav : av ≤ deg) :
    lg = 2 ∧ w = 8 ∧ ((d2 = 12 ∧ deg = 4) ∨ (deg = 2 ∧ av = 2 ∧ ((d2 = 10 ∧ n3 = 0) ∨ (d2 = 9 ∧ n4 = 1)))) := by
  have hw : w = 6 ∨ w = 7 ∨ w = 8 := by omega
  rcases htype with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
  · rcases hw with rfl | rfl | rfl <;> [have := hlb6 rfl; have := hlb7 rfl; have := hlb8 rfl] <;> simp at * <;> omega
lemma pick_distinct2 {A B : (Finset (Fin 13))} (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) (hU : 2 ≤ (A ∪ B).card) :
    ∃ x ∈ A, ∃ y ∈ B, x ≠ y := by
  by_cases h2 : 2 ≤ A.card
  · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < B.card)
    have hx_pos : 1 ≤ (A.erase y).card := by
      by_cases hm : y ∈ A; rw [ceom hm]; omega; rw [erase_eq_of_notMem hm]; omega
    obtain ⟨x, hx⟩ := card_pos.mp hx_pos
    exact ⟨x, mem_of_mem_erase hx, y, hy, (mem_erase.mp hx).1⟩
  · obtain ⟨x, hxeq⟩ := card_eq_one.mp (by omega : A.card = 1)
    have hxA : x ∈ A := hxeq ▸ mem_singleton_self x
    have hy_pos : 1 ≤ (B.erase x).card := by
      by_contra h0
      have hsub : A ∪ B ⊆ {x} := fun z hz => by
        rcases mem_union.mp hz with h | h
        · rw [hxeq] at h; exact h
        · by_contra hne; exact h0 (card_pos.mpr ⟨z, mem_erase.mpr ⟨fun h' => hne (mem_singleton.mpr h'), h⟩⟩)
      have := clc hsub; rw [card_singleton] at this; omega
    obtain ⟨y, hy⟩ := card_pos.mp hy_pos
    exact ⟨x, hxA, y, mem_of_mem_erase hy, (mem_erase.mp hy).1.symm⟩
end E19P3Pure

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7,
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    2 ≤ (univ.filter fun c : Fin 7 => 12 ≤ (S c).card).card) →
  (univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1 →
  (univ.filter fun v : Fin 13 => 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 3 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7,
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ (j1 j2 : Fin 7) (A : ↑L3), c3 A = j1 → (S j2).card + A.1.card < (S j1).card → (A.1 ∩ S j2).Nonempty) ∧
    (univ.filter fun c : Fin 7 => (S c).card ≤ 4).card ≤ 1) →
  (univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1 →
  (univ.filter fun v : Fin 13 => 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 3 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  12 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 49 →
  12 ≤ (L3.biUnion id).card → (∀ b ∈ L, b.card ≤ 4) →
  (L.filter fun b => b.card = 4).card = 5 →
  (¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
    b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
    Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
  (¬ ∃ c3 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
  (∃ c3 : ↑L3 → Fin 7,
    let S := fun c : Fin 7 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ (j1 j2 : Fin 7) (A : ↑L3), c3 A = j1 → (S j2).card + A.1.card < (S j1).card → (A.1 ∩ S j2).Nonempty) ∧
    2 ≤ (univ.filter fun c : Fin 7 => (S c).card ≤ 4).card ∧
    (univ.filter fun c : Fin 7 => 12 ≤ (S c).card).card ≤ 1) →
  (univ.filter fun v : Fin 13 => 10 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 1 →
  (univ.filter fun v : Fin 13 => 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 3 →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 h7 hq hp
  let Valid : Finset (↑L3 → Fin 7) := Finset.univ.filter fun c => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  let Sfn : (↑L3 → Fin 7) → Fin 7 → Finset (Fin 13) := fun c j => (L3.attach.filter fun A => c A = j).biUnion fun A => A.1
  have hVne : Valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := h7
    exact ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0⟩⟩
  obtain ⟨c3, hc3V, hc3min⟩ := Finset.exists_min_image Valid (fun c => ∑ j : Fin 7, (Sfn c j).card ^ 2) hVne
  have hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := (Finset.mem_filter.mp hc3V).2
  let S : Fin 7 → Finset (Fin 13) := Sfn c3
  have hw2_inter : ∀ (j1 j2 : Fin 7) (A : ↑L3), c3 A = j1 → (S j2).card + A.1.card < (S j1).card → (A.1 ∩ S j2).Nonempty := by
    intro j1 j2 A hcA hlt; by_contra hemp
    have hdj : Disjoint A.1 (S j2) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have hne12 : j1 ≠ j2 := fun h => by rw [h] at hlt; omega
    let c3' : ↑L3 → Fin 7 := fun X => if X = A then j2 else c3 X
    have hc3'V : c3' ∈ Valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c3', fun X Y hXY hi => ?_⟩
      dsimp only [c3']; by_cases hX : X = A <;> by_cases hY : Y = A <;> simp only [hX, hY, ↓reduceIte]
      · exact absurd (hX.trans hY.symm) hXY
      · intro h; subst hX; obtain ⟨u, hu⟩ := hi; obtain ⟨huA, huY⟩ := Finset.mem_inter.mp hu
        exact Finset.disjoint_left.mp hdj huA (Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h.symm⟩, huY⟩)
      · intro h; subst hY; obtain ⟨u, hu⟩ := hi; obtain ⟨huX, huA⟩ := Finset.mem_inter.mp hu
        exact Finset.disjoint_left.mp hdj huA (Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, huX⟩)
      · exact hc3 X Y hXY hi
    have hmin := hc3min c3' hc3'V
    have hSfn_c1 : Sfn c3' j1 = S j1 \ A.1 := by
      ext u; simp only [Sfn, S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨X, hcX, huX⟩; dsimp only [c3'] at hcX
        have hXA : X ≠ A := fun h => by rw [if_pos h] at hcX; exact hne12 hcX.symm
        rw [if_neg hXA] at hcX
        exact ⟨⟨X, hcX, huX⟩, fun huA => hc3 X A hXA ⟨u, Finset.mem_inter.mpr ⟨huX, huA⟩⟩ (hcX.trans hcA.symm)⟩
      · rintro ⟨⟨X, hcX, huX⟩, huA⟩; have hXA : X ≠ A := fun h => huA (h ▸ huX)
        exact ⟨X, by dsimp only [c3']; rw [if_neg hXA]; exact hcX, huX⟩
    have hAsub1 : A.1 ⊆ S j1 := fun u hu => Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcA⟩, hu⟩
    have hcard_c1 : (Sfn c3' j1).card = (S j1).card - A.1.card := by rw [hSfn_c1, Finset.card_sdiff_of_subset hAsub1]
    have hSfn_c2 : Sfn c3' j2 = S j2 ∪ A.1 := by
      ext u; simp only [Sfn, S, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_union]
      constructor
      · rintro ⟨X, hcX, huX⟩; dsimp only [c3'] at hcX
        by_cases hXA : X = A; exact Or.inr (hXA ▸ huX); rw [if_neg hXA] at hcX; exact Or.inl ⟨X, hcX, huX⟩
      · rintro (⟨X, hcX, huX⟩ | huA)
        · have hXA : X ≠ A := fun h => hne12 (hcA.symm.trans (h ▸ hcX))
          exact ⟨X, by dsimp only [c3']; rw [if_neg hXA]; exact hcX, huX⟩
        · exact ⟨A, by simp [c3'], huA⟩
    have hcard_c2 : (Sfn c3' j2).card = (S j2).card + A.1.card := by rw [hSfn_c2, Finset.card_union_of_disjoint hdj.symm]
    have hSfn_other : ∀ c : Fin 7, c ≠ j1 → c ≠ j2 → Sfn c3' c = Sfn c3 c := by
      intro c h1' h2'; ext u; simp only [Sfn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨X, hcX, huX⟩; have hcX' : (if X = A then j2 else c3 X) = c := hcX
        by_cases hXA : X = A; rw [if_pos hXA] at hcX'; exact absurd hcX'.symm h2'
        rw [if_neg hXA] at hcX'; exact ⟨X, hcX', huX⟩
      · rintro ⟨X, hcX, huX⟩; have hXA : X ≠ A := fun h => h1' (hcX.symm.trans (h ▸ hcA))
        exact ⟨X, by change (if X = A then j2 else c3 X) = c; rw [if_neg hXA]; exact hcX, huX⟩
    have hsum_upd := E19L1.sum_update_two (fun c => (Sfn c3 c).card ^ 2) (fun c => (Sfn c3' c).card ^ 2) j1 j2 hne12
      (fun c h1' h2' => by rw [hSfn_other c h1' h2'])
    have hsq_le : (S j1).card ^ 2 + (S j2).card ^ 2 ≤ (Sfn c3' j1).card ^ 2 + (Sfn c3' j2).card ^ 2 := by
      have hmin' : ∑ c : Fin 7, (Sfn c3 c).card ^ 2 ≤ ∑ c : Fin 7, (Sfn c3' c).card ^ 2 := hmin
      change (Sfn c3 j1).card ^ 2 + (Sfn c3 j2).card ^ 2 ≤ _; omega
    have hApos : 0 < A.1.card := by have := (E19L1.mem_L3_filter rfl A).2; omega
    have h1z : ((S j1).card : ℤ) ^ 2 + ((S j2).card : ℤ) ^ 2 ≤ ((Sfn c3' j1).card : ℤ) ^ 2 + ((Sfn c3' j2).card : ℤ) ^ 2 := by exact_mod_cast hsq_le
    have hc1z : ((Sfn c3' j1).card : ℤ) = ((S j1).card : ℤ) - (A.1.card : ℤ) := by omega
    have hc2z : ((Sfn c3' j2).card : ℤ) = ((S j2).card : ℤ) + (A.1.card : ℤ) := by omega
    rw [hc1z, hc2z] at h1z; nlinarith
  by_cases hw12 : 2 ≤ (Finset.univ.filter fun c : Fin 7 => 12 ≤ (S c).card).card
  · exact h1 L hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 ⟨c3, hc3, hw12⟩ hq hp
  · by_cases hlg : (Finset.univ.filter fun c : Fin 7 => (S c).card ≤ 4).card ≤ 1
    · exact h2 L hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 ⟨c3, hc3, hw2_inter, hlg⟩ hq hp
    · exact h3 L hsize hlin hcov hMcore hL3lo hL3hi hLlo hLhi hW12 hb4 hn4 hno3 hno6 ⟨c3, hc3, hw2_inter, Nat.lt_of_not_le hlg, Nat.le_of_lt_succ (Nat.lt_of_not_le hw12)⟩ hq hp

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

end
