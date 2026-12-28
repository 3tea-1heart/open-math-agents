import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1` (`n = 13`, `n_4 = 5`, `|L_3| = 10`, `∃ 6-coloring`, `|P| ≤ 4`)

Proves `H1` under the `|P|`-split reduction of `N45.H1.R1.H2.R1.H1.R1.H1`.
We choose a `∑ w_c^2`-minimal sorted proper 6-coloring of `L_3` (`|Light| ∈ {2, 3, 4}`),
build a `Phi`-minimal schedule with `(cA, cAv) = (20, 21)`, peel to a stuck core `R`,
close `|PR R| ∈ {1, 2}` via Hall base matchings, rule out `|PR R| ≥ 3` (and all of `|Light| = 4`),
and finish with `extremal_close_of_precover`.
-/

section

open Finset E19H43Core
open scoped Classical

namespace E19N45K6Mid

private lemma mfp {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s.filter p) : a ∈ s ∧ p a := Finset.mem_filter.mp h
private lemma mfr {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α}
    (h : a ∈ s ∧ p a) : a ∈ s.filter p := Finset.mem_filter.mpr h
private lemma clc {α : Type*} {s t : Finset α} (h : s ⊆ t) : s.card ≤ t.card := Finset.card_le_card h
private lemma eoscl {α : Type*} {s t : Finset α} (h : s ⊆ t) (hc : t.card ≤ s.card) : s = t := Finset.eq_of_subset_of_card_le h hc
private lemma cfacfn {α : Type*} {s : Finset α} (p : α → Prop) [DecidablePred p] : (s.filter p).card + (s.filter fun a => ¬ p a).card = s.card := Finset.card_filter_add_card_filter_not p
private lemma csaci {α : Type*} [DecidableEq α] (s t : Finset α) : (s \ t).card + (s ∩ t).card = s.card := Finset.card_sdiff_add_card_inter s t
private lemma fs {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) : s.filter p ⊆ s := Finset.filter_subset p s
private lemma cuod {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint h
private lemma ceom {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (h : a ∈ s) : (s.erase a).card = s.card - 1 := Finset.card_erase_of_mem h
private lemma csos {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) : (t \ s).card = t.card - s.card := Finset.card_sdiff_of_subset h
private lemma dlp {α : Type*} {s t : Finset α} (h : ∀ a, a ∈ s → a ∉ t) : Disjoint s t := Finset.disjoint_left.mpr h

private abbrev Block13 := Finset (Fin 13)
private lemma mem_L3_filter {L L3 : Finset Block13} (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (A : ↑L3) : A.1 ∈ L ∧ 3 ≤ A.1.card := by
  have h : A.1 ∈ L.filter fun b => 3 ≤ b.card := hL3_def ▸ A.2
  exact mfp h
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
    have hM'E : M' ⊆ E := (fs _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mfp h1).1 e₂ (mfp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mfr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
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
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mfp he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eoscl inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set Block13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (clc hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Block13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set Block13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          dlp fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mfp h1).1
            have he2 := hE2 e₂ (mfp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eoscl
              (insert_subset (mfp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eoscl
              (insert_subset (mfp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [ceom (mfp he).2, hE2 e (mfp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := clc (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mfp hevw_Ev).1
      have hv_evw : v ∈ evw := (mfp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eoscl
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
          dlp fun x hx hxe => by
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
              have he_eq : e = {u, w} := (eoscl hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset Block13 := insert ({v, w} : Block13) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Block13) e := fun e he =>
          dlp fun x hx hxe => by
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
    exact mfr ⟨(e0 (perm j)).2, (hmono j i (mfp hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mfp hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mfr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (clc hsub_le).trans (hcnt i.1); omega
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
      have hcard : (U.erase c₀).card = n := by rw [ceom hc₀U]; omega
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
      hNb_cov c (mfp hc).1 v (mfp hc).2
    let f : Fin k → Block13 := fun c => if h : c ∈ Rv then (hex c h).choose else ∅
    have hf_sub : Rv.image f ⊆ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ baseE := by
      intro e he
      obtain ⟨c, hcRv, rfl⟩ := mem_image.mp he
      have hcR : c ∈ R := (mfp hcRv).1
      have hspec := (hex c hcRv).choose_spec
      have hf_eq : f c = (hex c hcRv).choose := dif_pos hcRv
      rw [hf_eq]
      have heL2 := hNb_sub c hspec.1
      exact mem_inter.mpr ⟨mfr ⟨(mfp heL2).1, (mfp heL2).2, hspec.2⟩,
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
      _ ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ baseE).card := clc hf_sub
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
        intro t ht; have := (mfp ht).2.1; omega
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
      (mfp (mem_sdiff.mp (mfp he).1).1).2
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
        obtain ⟨heLv, heDisj⟩ := mfp heA
        obtain ⟨heL, he2, hve⟩ := mfp heLv
        have henotUsed : e ∉ usedE := fun h => henotU (mem_inter.mpr ⟨heLv, h⟩)
        exact mfr ⟨mfr ⟨mem_sdiff.mpr ⟨mfr ⟨heL, he2⟩, henotUsed⟩, heDisj⟩, hve⟩
      have h1 : Av.card - Uv.card ≤ (Av \ Uv).card := by
        have := csaci Av Uv
        have := clc (inter_subset_right (s₁ := Av) (s₂ := Uv))
        omega
      exact h1.trans (clc hsub_sdiff)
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
        exact mem_range.mpr (emb.strictMono (mfp hx).2)
      have hcard_l : ((univ.filter fun x : Fin r' => x.1 < j.1).image (fun x => (emb x).1)).card = j.1 := by
        rw [card_image_of_injective _ (fun x y h => emb.injective (Fin.ext h))]
        have : (univ.filter fun x : Fin r' => x.1 < j.1).image Fin.val = Finset.range j.1 := by
          ext n; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
          exact ⟨fun ⟨x, hx, hxn⟩ => hxn ▸ hx, fun hn => ⟨⟨n, lt_trans hn j.2⟩, hn, rfl⟩⟩
        rw [← card_image_of_injective _ Fin.val_injective, this, card_range]
      have := clc hsub_lt
      rw [hcard_l, card_range] at this; exact this
    have hgdeg : ∀ j : Fin r', j.1 + 1 ≤ (Eavail.filter fun e => g j ∈ e).card := by
      intro j
      let i : Fin r := emb j
      have hi_act : i ∈ active := orderEmbOfFin_mem active rfl j
      have hmdeg_lt : mdegPrev (f i) < need (f i) - fut (f i) := (mfp hi_act).2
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
        have hd1 : Disjoint Flt (insert t Fgt) := dlp fun t' h1 h2 => by
          have hlt := (mfp h1).2.1
          rcases mem_insert.mp h2 with rfl | hgt
          · omega
          · have := (mfp hgt).2.1; omega
        have htnot : t ∉ Fgt := fun h => by have := (mfp h).2.1; omega
        change F.card = Flt.card + 1 + Fgt.card
        rw [hu, cuod hd1, card_insert_of_notMem htnot]; omega
      have hneed_fi := hneed (f i)
      have hdeg_i := hdeg i
      have hge := hEdeg_ge (f i)
      have hjle := hj_le_emb j
      change j.1 + 1 ≤ (Eavail.filter fun e => f i ∈ e).card
      omega
    obtain ⟨Mt, hMtE, hMt_match, hMt_cov⟩ := staircase_matching Eavail hEavail2 r' g hginj hgdeg
    have hMt_L2 : Mt ⊆ L2 := fun e he => (mem_sdiff.mp (mfp (hMtE he)).1).1
    have hMt_disjS : ∀ e ∈ Mt, Disjoint e (S (cols t)) := fun e he => (mfp (hMtE he)).2
    have hMt_disjUsed : Disjoint Mt usedE := dlp fun e he1 he2 =>
      (mem_sdiff.mp (mfp (hMtE he1)).1).2 he2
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
        have htnot : t ∉ Fgt := fun h => by have := (mfp h).2.1; omega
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
        exact cuod (hMt_disjUsed.symm.mono inter_subset_right inter_subset_right)
      rw [hcard_union]
      by_cases hvAt : v ∈ A_all (cols t)
      · by_cases hlt : mdegPrev v < need v - fut v
        · have hvImg : v ∈ univ.image f := hAeq ▸ hvAt
          obtain ⟨i, _, rfl⟩ := mem_image.mp hvImg
          have hi_act : i ∈ active := mfr ⟨mem_univ i, hlt⟩
          have hi_rng : i ∈ Set.range emb := by
            have := range_orderEmbOfFin active rfl; rw [this]; exact hi_act
          obtain ⟨j, hj⟩ := hi_rng
          obtain ⟨e, heMt, hve⟩ := hMt_cov j
          have hve' : f i ∈ e := by rwa [show g j = f i from congrArg f hj] at hve
          have heL2 := hMt_L2 heMt
          have hpos : 1 ≤ ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ Mt).card :=
            card_pos.mpr ⟨e, mem_inter.mpr ⟨mfr ⟨(mfp heL2).1, (mfp heL2).2, hve'⟩, heMt⟩⟩
          rw [if_pos hvAt] at hprev; omega
        · omega
      · rw [if_neg hvAt, zero_add] at hprev; omega
private lemma edge_of_N2 (L : Finset Block13)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {v u : Fin 13} (hvu : u ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e).biUnion fun e => e.erase v) :
    ({v, u} : Block13) ∈ L ∧ ({v, u} : Block13).card = 2 ∧ u ≠ v := by
  obtain ⟨e, hef, hue⟩ := mem_biUnion.mp hvu
  obtain ⟨heL, he2, hve⟩ := mfp hef
  obtain ⟨huv, heu⟩ := mem_erase.mp hue
  have hsub : ({v, u} : Block13) ⊆ e := fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'
    · exact hve
    · rw [mem_singleton.mp hx']; exact heu
  have hcard2 : ({v, u} : Block13).card = 2 := by rw [card_pair huv.symm]
  have heq : ({v, u} : Block13) = e := eoscl hsub (by omega)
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
    refine mfr ⟨mfr ⟨hL, h2, mem_insert_self v {u}⟩, ?_⟩
    exact dlp fun x hx hxB => by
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
    obtain ⟨heLv, hdisj⟩ := mfp he
    obtain ⟨heL, he2, hve⟩ := mfp heLv
    have h1 : (e.erase v).card = 1 := by rw [ceom hve]; omega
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
    exact eoscl hsub (by rw [card_pair hne.symm]; omega)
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
        have hcR := (mfp c.2).1
        have hvc := (mfp c.2).2
        change 1 ≤ (N2v \ S c.1).card
        rw [card_N2_sdiff_eq_avail L hlin v₀ (S c.1) (hnotS c.1 hcR hvc)]
        exact hav1 c.1 hcR hvc
      · have hge2 : 2 ≤ T.card := by omega
        obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
        obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
        have hc1T : c₁ ∈ T := hs2sub (hs2eq ▸ mem_insert_self _ _)
        have hc2T : c₂ ∈ T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hTle : T.card ≤ R1.card := by
          calc T.card ≤ (univ : Finset ↑R1).card := clc (subset_univ T)
            _ = R1.card := by simp
        have hsubU : X c₁ ∪ X c₂ ⊆ T.biUnion X :=
          union_subset (subset_biUnion_of_mem X hc1T) (subset_biUnion_of_mem X hc2T)
        exact hTle.trans ((hpair c₁.1 (mfp c₁.2).1 c₂.1 (mfp c₂.2).1
          (fun h => hne (Subtype.ext h)) (mfp c₁.2).2 (mfp c₂.2).2).trans (clc hsubU))
  obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective X).mp hhall
  let N_base : Fin k → Finset Block13 := fun c =>
    if h : c ∈ R1 then {({v₀, f ⟨c, h⟩} : Block13)} else ∅
  refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
    · rw [mem_singleton.mp he]
      obtain ⟨hL, h2, _⟩ := edge_of_N2 L hlin (mem_sdiff.mp (hfmem ⟨c, hc⟩)).1
      exact mfr ⟨hL, h2⟩
    · exact absurd he (notMem_empty e)
  · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with hc
    · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
    · exact absurd h1 (notMem_empty e₁)
  · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
    · rw [mem_singleton.mp he]
      have hfs := mem_sdiff.mp (hfmem ⟨c, hc⟩)
      have hvnot := hnotS c (mfp hc).1 (mfp hc).2
      exact dlp fun x hx hxS => by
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
  · intro c hc; dsimp only [N_base]; rw [dif_neg (fun h => hc (mfp h).1)]
  · intro c hcR v hvA
    have hv0 : v = v₀ := mem_singleton.mp (hsub c hcR hvA)
    subst hv0
    have hc1 : c ∈ R1 := mfr ⟨hcR, hvA⟩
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
    _ = ∑ _e ∈ L2, 2 := sum_congr rfl fun e he => (mfp he).2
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
    have hd : Disjoint L4 L3_3 := dlp fun b h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    rw [hu, cuod hd]
  have hL_part : L.card = L3.card + L2.card := by
    have hu : L = L3 ∪ L2 := by
      ext b; simp only [L3, L2, mem_filter, mem_union]
      constructor
      · intro hbL; have := hsize b hbL; by_cases h3 : 3 ≤ b.card; exact Or.inl ⟨hbL, h3⟩; exact Or.inr ⟨hbL, by omega⟩
      · rintro (⟨hbL, _⟩ | ⟨hbL, _⟩) <;> exact hbL
    have hd : Disjoint L3 L2 := dlp fun b h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    rw [hu, cuod hd]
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
      have he2 : e.card = 2 := (mfp he).2
      have hpart : (e ∩ S).card + (e ∩ Q).card = e.card := by
        have hu : (e ∩ S) ∪ (e ∩ Q) = e := by ext x; simp only [mem_union, mem_inter, Q, mem_sdiff, mem_univ, true_and]; tauto
        have hd : Disjoint (e ∩ S) (e ∩ Q) := dlp fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        rw [← cuod hd, hu]
      split_ifs with hsub
      · omega
      · have hlt : (e ∩ S).card < 2 := by
          by_contra hge
          have heq : e ∩ S = e := eoscl inter_subset_left (by omega)
          exact hsub (heq ▸ inter_subset_right)
        omega
    have hsum_le := sum_le_sum hpt
    rw [sum_add_distrib] at hsum_le
    have h2 : ∑ e ∈ L2, (if e ⊆ S then 2 else 0) = 2 * (L2.filter fun e => e ⊆ S).card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]
    omega
  have hL2S_le : 2 * (L2.filter fun e => e ⊆ S).card ≤ S.card * (S.card - 1) := by
    have hsub : L2.filter (fun e => e ⊆ S) ⊆ S.powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨(mfp he).2, (mfp (mfp he).1).2⟩
    have hle := clc hsub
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
  have hle := clc hsub
  have hv_mem : v ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ v, hvB⟩
  rw [ceom hv_mem, csos (subset_univ B), card_univ, Fintype.card_fin] at hle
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
      ≤ ((F₁ ×ˢ F₂).biUnion fun p => p.1 ∩ p.2).card := clc hsub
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
  have hFdisj : Disjoint F1 F2 := dlp fun b h1 h2 => by
    obtain ⟨A₁, hA1, rfl⟩ := mem_image.mp h1
    obtain ⟨A₂, hA2, heq⟩ := mem_image.mp h2
    have hAeq : A₁ = A₂ := Subtype.ext heq.symm
    exact hne ((mfp hA1).2.symm.trans (hAeq ▸ (mfp hA2).2))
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
  have hsd := csaci N2v (S c₁ ∩ S c₂)
  have hle := clc (inter_subset_right (s₁ := N2v) (s₂ := S c₁ ∩ S c₂))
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
      (∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3) := by
  intro L3 n3
  have hn3_eq : L3.card = 5 + n3 := by
    let L4 := L.filter fun b => b.card = 4
    let L3_3 := L.filter fun b => b.card = 3
    have hu : L3 = L4 ∪ L3_3 := by
      ext x; simp only [L3, L4, L3_3, mem_filter, mem_union]
      constructor
      · rintro ⟨hxL, hx3⟩; have := hb4 x hxL; by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
      · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
    have hd : Disjoint L4 L3_3 := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    rw [hu, cuod hd]; change L4.card + n3 = 5 + n3; change L4.card = 5 at hn4; omega
  have hn3_rng : 5 ≤ n3 ∧ n3 ≤ 6 := by
    change 10 ≤ L3.card at hL3_lo; change L3.card ≤ 11 at hL3_hi; omega
  let Sfn : (↑L3 → Fin 6) → Fin 6 → Block13 := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 → Fin 6) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hVne : Valid.Nonempty := by
    obtain ⟨c0, hc0⟩ := hex6; exact ⟨c0, mfr ⟨mem_univ c0, hc0⟩⟩
  obtain ⟨c0, hc0V, hc0min⟩ := exists_min_image Valid (fun col => ∑ c : Fin 6, (Sfn col c).card ^ 2) hVne
  obtain ⟨perm, hperm⟩ := exists_monotone_perm 6 (fun c => 13 - (Sfn c0 c).card)
  let c3 : ↑L3 → Fin 6 := fun A => perm.symm (c0 A)
  have hc0 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B := (mfp hc0V).2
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
    (clc (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hw_mono : ∀ i j : Fin 6, i ≤ j → w j ≤ w i := fun i j hij => by
    have h1 := hperm i j hij
    have hi : (Sfn c0 (perm i)).card ≤ 13 := (clc (subset_univ _)).trans (by simp)
    have hj : (Sfn c0 (perm j)).card ≤ 13 := (clc (subset_univ _)).trans (by simp)
    change (Sfn c3 j).card ≤ (Sfn c3 i).card
    rw [hSfn_eq i, hSfn_eq j]; omega
  have hpw_disj : ∀ (col : ↑L3 → Fin 6), (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B) →
      ∀ c : Fin 6, (Sfn col c).card = ∑ A ∈ L3.attach.filter (fun A => col A = c), A.1.card := by
    intro col hcol c
    refine card_biUnion fun A hA B hB hne => ?_
    by_contra hnd; rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, huA, huB⟩ := hnd
    exact hcol A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
  have hw_eq : ∀ c : Fin 6, w c = 4 * a c + 3 * b c := by
    intro c
    change (Sfn c3 c).card = 4 * a c + 3 * b c
    rw [hpw_disj c3 hc3 c]
    let Fc := L3.attach.filter fun A => c3 A = c
    let F4 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4
    let F3 := L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3
    have hu : Fc = F4 ∪ F3 := by
      ext A; simp only [Fc, F4, F3, mem_filter, mem_union, mem_attach, true_and]
      have hA3 : 3 ≤ A.1.card := (mfp A.2).2
      have hA4 : A.1.card ≤ 4 := hb4 A.1 (mfp A.2).1
      constructor
      · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
    have hd : Disjoint F4 F3 := dlp fun A h1 h2 => by
      have := (mfp h1).2.2; have := (mfp h2).2.2; omega
    change ∑ A ∈ Fc, A.1.card = 4 * F4.card + 3 * F3.card
    rw [hu, sum_union hd]
    have h4 : ∑ A ∈ F4, A.1.card = 4 * F4.card := by
      calc ∑ A ∈ F4, A.1.card = ∑ _A ∈ F4, 4 := sum_congr rfl fun A hA => (mfp hA).2.2
        _ = 4 * F4.card := by simp [mul_comm]
    have h3 : ∑ A ∈ F3, A.1.card = 3 * F3.card := by
      calc ∑ A ∈ F3, A.1.card = ∑ _A ∈ F3, 3 := sum_congr rfl fun A hA => (mfp hA).2.2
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
    exact hno3 ⟨A₁.1, (mfp A₁.2).1, A₂.1, (mfp A₂.2).1, A₃.1, (mfp A₃.2).1,
      (mfp hm1).2.2, (mfp hm2).2.2, (mfp hm3).2.2,
      hdisj A₁ A₂ h12 (mfp hm1).2.1 (mfp hm2).2.1,
      hdisj A₁ A₃ h13 (mfp hm1).2.1 (mfp hm3).2.1,
      hdisj A₂ A₃ h23 (mfp hm2).2.1 (mfp hm3).2.1⟩
  have hsum_a : ∑ c : Fin 6, a c = 5 := by
    have h1 : ∑ c : Fin 6, a c = (L3.attach.filter fun A => A.1.card = 4).card := by
      rw [← card_biUnion (by intro c₁ _ c₂ _ hne; exact dlp fun A h1 h2 => hne ((mfp h1).2.1.symm.trans (mfp h2).2.1))]
      congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
      exact ⟨fun ⟨_, _, h4⟩ => h4, fun h4 => ⟨c3 A, rfl, h4⟩⟩
    rw [h1]
    have h2 : (L3.attach.filter fun A => A.1.card = 4).card = (L.filter fun x => x.card = 4).card :=
      card_bij (fun A _ => A.1)
        (fun A hA => mfr ⟨(mfp A.2).1, (mfp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, mfr ⟨(mfp hx).1, by have := (mfp hx).2; omega⟩⟩,
          mfr ⟨mem_attach _ _, (mfp hx).2⟩, rfl⟩)
    rw [h2, hn4]
  have hsum_b : ∑ c : Fin 6, b c = n3 := by
    have h1 : ∑ c : Fin 6, b c = (L3.attach.filter fun A => A.1.card = 3).card := by
      rw [← card_biUnion (by intro c₁ _ c₂ _ hne; exact dlp fun A h1 h2 => hne ((mfp h1).2.1.symm.trans (mfp h2).2.1))]
      congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_attach]
      exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨c3 A, rfl, h3⟩⟩
    rw [h1]
    exact card_bij (fun A _ => A.1)
      (fun A hA => mfr ⟨(mfp A.2).1, (mfp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, mfr ⟨(mfp hx).1, by have := (mfp hx).2; omega⟩⟩,
        mfr ⟨mem_attach _ _, (mfp hx).2⟩, rfl⟩)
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
        have huS2 : u ∈ S c₂ := mem_biUnion.mpr ⟨Y, mfr ⟨mem_attach _ _, hcY.symm⟩, (mem_inter.mp hu).2⟩
        exact disjoint_left.mp hdisjA (mem_inter.mp hu).1 huS2
      · subst hY; intro hcX; obtain ⟨u, hu⟩ := hXYi
        have huS2 : u ∈ S c₂ := mem_biUnion.mpr ⟨X, mfr ⟨mem_attach _ _, hcX⟩, (mem_inter.mp hu).1⟩
        exact disjoint_left.mp hdisjA (mem_inter.mp hu).2 huS2
      · exact hc3 X Y hXY hXYi
    have hc3'V : c3' ∈ Valid := mfr ⟨mem_univ c3', hc3'⟩
    have hmin_ineq := hc3min c3' hc3'V
    have hS1' : (Sfn c3' c₁).card + A.1.card = w c₁ := by
      rw [hpw_disj c3' hc3' c₁]; change (∑ X ∈ L3.attach.filter fun X => c3' X = c₁, X.1.card) + A.1.card = (Sfn c3 c₁).card
      rw [hpw_disj c3 hc3 c₁]
      have hfilt : L3.attach.filter (fun X => c3' X = c₁) = (L3.attach.filter fun X => c3 X = c₁).erase A := by
        ext X; simp only [c3', mem_filter, mem_erase, mem_attach, true_and]
        by_cases hXA : X = A
        · subst hXA; simp [hne12.symm]
        · simp [hXA]
      rw [hfilt, add_comm]; exact add_sum_erase _ (fun X : ↑L3 => X.1.card) (mfr ⟨mem_attach _ _, hcA⟩)
    have hS2' : (Sfn c3' c₂).card = w c₂ + A.1.card := by
      rw [hpw_disj c3' hc3' c₂]; change ∑ X ∈ L3.attach.filter fun X => c3' X = c₂, X.1.card = (Sfn c3 c₂).card + A.1.card
      rw [hpw_disj c3 hc3 c₂]
      have hfilt : L3.attach.filter (fun X => c3' X = c₂) = insert A (L3.attach.filter fun X => c3 X = c₂) := by
        ext X; simp only [c3', mem_filter, mem_insert, mem_attach, true_and]
        by_cases hXA : X = A; · subst hXA; simp
        · simp [hXA]
      have hAnot : A ∉ L3.attach.filter fun X => c3 X = c₂ := fun h => hne12 (hcA.symm.trans (mfp h).2)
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
    have hA_pos : 0 < A.1.card := by have := (mfp A.2).2; omega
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
        rw [h2]; exact (sum_le_sum fun A _ => hb4 A.1 (mfp A.2).1).trans (by simp [mul_comm])
      change w c₁ ≤ _ at h3; omega
    obtain ⟨A, hAf⟩ := card_pos.mp (show 0 < (L3.attach.filter fun A => c3 A = c₁).card by omega)
    have hA_le4 : A.1.card ≤ 4 := hb4 A.1 (mfp A.2).1
    have hw1_gt : w c + A.1.card < w c₁ := by have := hw_eq c₁; omega
    obtain ⟨u, hu⟩ := hw2_inter c₁ c A (mfp hAf).2 hw1_gt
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
          (sum_le_sum fun A _ => (mfp A.2).2)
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
        have hA3 := (mfp A.2).2; have hA4 := hb4 A.1 (mfp A.2).1
        constructor
        · intro hc; by_cases h4 : A.1.card = 4; exact Or.inl ⟨hc, h4⟩; exact Or.inr ⟨hc, by omega⟩
        · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      have hd : Disjoint F4 F3 := dlp fun A h1 h2 => by
        have := (mfp h1).2.2; have := (mfp h2).2.2; omega
      rw [hu, cuod hd]
    have hmeet : ∀ A ∈ FH, (A.1 ∩ S cL).Nonempty := fun A hA =>
      hw2_inter cH cL A (mfp hA).2 (by have := hb4 A.1 (mfp A.2).1; omega)
    have hpw : (FH : Set ↑L3).PairwiseDisjoint (fun A => A.1 ∩ S cL) := fun A hA B hB hne => by
      have hdisj : Disjoint A.1 B.1 := by
        by_contra hnd; rw [Finset.not_disjoint_iff] at hnd; obtain ⟨u, huA, huB⟩ := hnd
        exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
      exact hdisj.mono inter_subset_left inter_subset_left
    have hle : FH.card ≤ (S cL).card := by
      calc FH.card = ∑ _A ∈ FH, 1 := by simp
        _ ≤ ∑ A ∈ FH, (A.1 ∩ S cL).card := sum_le_sum fun A hA => card_pos.mpr (hmeet A hA)
        _ = (FH.biUnion fun A => A.1 ∩ S cL).card := (card_biUnion hpw).symm
        _ ≤ (S cL).card := clc (biUnion_subset.mpr fun _ _ => inter_subset_right)
    change _ ≤ w cL at hle; omega
  exact ⟨c3, hc3, hw_mono, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3⟩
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
    dlp fun u huA huN => by
      obtain ⟨huv, huA'⟩ := mem_erase.mp huA
      obtain ⟨hL, h2, _⟩ := edge_of_N2 L hlin huN
      have hAL := (mem_L3_filter hL3_def A).1
      have hA3 := (mem_L3_filter hL3_def A).2
      have hvA := (mfp hA).2
      have hne : ({v, u} : Block13) ≠ A.1 := fun h => by rw [h] at h2; omega
      have hsub : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ A.1 := fun x hx =>
        mem_inter.mpr ⟨hx, by rcases mem_insert.mp hx with rfl | hx'; exact hvA; rw [mem_singleton.mp hx']; exact huA'⟩
      have := (clc hsub).trans (hlin _ hL A.1 hAL hne)
      omega
  have hBv_pw : (Bv : Set ↑L3).PairwiseDisjoint (fun A => A.1.erase v) := fun A hA B hB hne =>
    dlp fun u huA huB => by
      have huv := (mem_erase.mp huA).1
      have hAL := (mem_L3_filter hL3_def A).1
      have hBL := (mem_L3_filter hL3_def B).1
      have hsub : ({v, u} : Block13) ⊆ A.1 ∩ B.1 := fun x hx => by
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
    · have : 0 < (L.filter fun b => b.card = 4 ∧ v₀ ∈ b).card := card_pos.mpr ⟨e, mfr ⟨heL, h4, hv₀e⟩⟩; omega
    · have : 0 < (L.filter fun b => b.card = 3 ∧ v₀ ∈ b).card := card_pos.mpr ⟨e, mfr ⟨heL, by omega, hv₀e⟩⟩; omega
  have he_eq : e = {v₀, v} := (eoscl (fun x hx => by
    rcases mem_insert.mp hx with rfl | hx'; exact hv₀e; rw [mem_singleton.mp hx']; exact hve) (by rw [card_pair hne]; omega)).symm
  refine card_pos.mpr ⟨e, mfr ⟨mfr ⟨heL, he2, hve⟩, ?_⟩⟩
  rw [he_eq]; exact dlp fun x hx hxB => by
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
    have hd : Disjoint L4 L3_3 := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    have hcard : L3.card = L4.card + L3_3.card := by rw [hu, cuod hd]
    change 10 ≤ L3.card at hL3_lo; change L3.card ≤ 11 at hL3_hi; change L4.card = 5 at hn4
    have hL33 : L3_3.card = n3 := rfl; omega
  have hc00_le1 : (univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0).card ≤ 1 := by
    let W := (L.filter fun b => 3 ≤ b.card).biUnion id
    let Z := univ.filter fun v : Fin 13 => d4 v = 0 ∧ d3 v = 0
    have hdisj : Disjoint W Z := dlp fun v hvW hvZ => by
      obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hvW
      obtain ⟨hbL, hb3⟩ := mfp hb; have hb4v := hb4 b hbL
      have ⟨hd4, hd3⟩ := (mfp hvZ).2
      by_cases h4 : b.card = 4
      · have : 0 < d4 v := card_pos.mpr ⟨b, mfr ⟨hbL, h4, hvb⟩⟩; omega
      · have : 0 < d3 v := card_pos.mpr ⟨b, mfr ⟨hbL, by omega, hvb⟩⟩; omega
    have hle : (W ∪ Z).card ≤ 13 := (clc (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    rw [cuod hdisj] at hle; change 12 ≤ W.card at hW12; change Z.card ≤ 1; omega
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
    have hd2_ge8 : 8 ≤ d2 v := (mfp hvP).2
    have hdeg := deg_eq_12_gen L hsize hlin hcov hb4 v
    change d2 v + 3 * d4 v + 2 * d3 v = 12 at hdeg
    omega
  have hpair := pair_bound_subset L hsize hlin hcov hb4 hn4 P
  have hP_le13 : P.card ≤ 13 := (clc (subset_univ P)).trans (by simp)
  have hsum_d2_lb : 9 * P.card - (univ.filter fun v : Fin 13 => d4 v = 0).card ≤ ∑ v ∈ P, d2 v := by
    let P0 := P.filter fun v => d4 v = 0
    let P1 := P.filter fun v => d4 v ≠ 0
    have hu : P = P0 ∪ P1 := by ext v; simp [P0, P1]; tauto
    have hd : Disjoint P0 P1 := dlp fun v h1 h2 => (mfp h2).2 (mfp h1).2
    have hPc : P.card = P0.card + P1.card := by rw [hu, cuod hd]
    have hP0_le : P0.card ≤ (univ.filter fun v : Fin 13 => d4 v = 0).card :=
      clc fun v hv => mfr ⟨mem_univ v, (mfp hv).2⟩
    have hsum : ∑ v ∈ P, d2 v = (∑ v ∈ P0, d2 v) + ∑ v ∈ P1, d2 v := by rw [hu, sum_union hd]
    have h0 : 8 * P0.card ≤ ∑ v ∈ P0, d2 v := by
      calc 8 * P0.card = ∑ _v ∈ P0, 8 := by simp [mul_comm]
        _ ≤ ∑ v ∈ P0, d2 v := sum_le_sum fun v hv => (mfp (mfp hv).1).2
    have h1 : 9 * P1.card ≤ ∑ v ∈ P1, d2 v := by
      calc 9 * P1.card = ∑ _v ∈ P1, 9 := by simp [mul_comm]
        _ ≤ ∑ v ∈ P1, d2 v := sum_le_sum fun v hv => by
            have ht := htypes v (mfp hv).1
            have hne := (mfp hv).2
            rcases ht with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hd2⟩ | ⟨h, _, _⟩ <;> omega
    omega
  have hP_le9 : P.card ≤ 9 := by
    have hsub : P ⊆ (univ.filter fun v : Fin 13 => d4 v = 0) ∪ (univ.filter fun v : Fin 13 => d4 v = 1) :=
      fun v hv => by
        rcases htypes v hv with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
        · exact mem_union_left _ (mfr ⟨mem_univ v, h⟩)
        · exact mem_union_left _ (mfr ⟨mem_univ v, h⟩)
        · exact mem_union_right _ (mfr ⟨mem_univ v, h⟩)
        · exact mem_union_left _ (mfr ⟨mem_univ v, h⟩)
    have hle := (clc hsub).trans (card_union_le _ _)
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
        have hc2not : c₂ ∉ (univ.filter fun c : Fin 6 => u ∈ A c).erase c₁ := fun h => hv2 (mfp (mem_erase.mp h).2).2
        have hc1in : c₁ ∈ univ.filter fun c : Fin 6 => u ∈ A c := mfr ⟨mem_univ c₁, hv1⟩
        rw [card_insert_of_notMem hc2not, ceom hc1in, hAdeg u huP]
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
    rw [h1, ceom hv1]; have := card_pos.mpr ⟨v, hv1⟩; omega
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
      rw [← hXdeg u hu]; exact (clc (subset_univ _)).trans (by simp)
    have hP_le : P.card ≤ 13 := (clc (subset_univ P)).trans (by simp)
    have hpt : ∀ c : Fin 6, (∑ u ∈ X c, need u) ^ 2 ≤ 78 ^ 2 := fun c => by
      have h1 : ∑ u ∈ X c, need u ≤ 78 := by
        calc ∑ u ∈ X c, need u ≤ ∑ _u ∈ X c, 6 := sum_le_sum fun u hu => hneed_le u (hXsub c hu)
          _ = 6 * (X c).card := by simp [mul_comm]
          _ ≤ 6 * 13 := Nat.mul_le_mul_left 6 ((clc (hXsub c)).trans hP_le)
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
    rw [← hAdeg v hvP]; exact card_pos.mpr ⟨c₁, mfr ⟨mem_univ c₁, hv1⟩⟩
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
  exact disjoint_left.mp hdisj (mfp he).2.2 hvS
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
  have h1 := csaci N2v S
  have h2 : (N2v ∩ S).card ≤ S.card := clc inter_subset_right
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
  have hd : Disjoint F4 F3 := dlp fun A h1 h2 => by
    have := (mfp h1).2.2; have := (mfp h2).2.2; omega
  change F.card = F4.card + F3.card
  rw [hu, cuod hd]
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
      rw [csos (subset_univ U), card_univ, Fintype.card_fin]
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
      have h2 : Disjoint Out InS := dlp fun c h1 h2 => (mfp h1).2 (mfp h2).2
      have h3 := cuod h2; rw [h1, card_univ, Fintype.card_fin] at h3; omega
    have hPos_c : Pos.card + Zero.card = Out.card := by
      have h1 : Pos ∪ Zero = Out := by
        ext c; simp only [Pos, Zero, Out, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro (h | ⟨h1, _⟩); exact not_mem_S_of_avail_pos L (S c) v h; exact h1
        · intro h; by_cases hp : 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
          exact Or.inl hp; exact Or.inr ⟨h, by omega⟩
      have h2 : Disjoint Pos Zero := dlp fun c h1 h2 => by
        have := (mfp h1).2; have := (mfp h2).2; omega
      rw [← cuod h2, h1]
    have hZ_w : ∀ c ∈ Zero, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c := fun c hc => by
      have h1 := avail_ge_d2_sub_w L hlin (S c) v (mfp (mfp hc).1).2
      have h2 := (mfp hc).2
      rw [← hw_def c] at h1; omega
    change (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6 ≤ Pos.card
    rcases htypes v hvP with ⟨_, _, h12⟩ | ⟨hd4, hd3, h10⟩ | ⟨hd4, hd3, h9⟩ | ⟨hd4, hd3, h8⟩
    · omega
    ·
      by_contra hlt
      have hInS1 : InS.card = 1 := by change InS.card = _ at hinS; omega
      have hZ2 : 2 ≤ Zero.card := by omega
      obtain ⟨s2, hs2sub, hs2c⟩ := exists_subset_card_eq hZ2
      obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2c
      have hc1Z : c₁ ∈ Zero := hs2sub (hs2eq ▸ mem_insert_self _ _)
      have hc2Z : c₂ ∈ Zero := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
      have hw1 : 10 ≤ w c₁ := by have := hZ_w c₁ hc1Z; omega
      have hw2 : 10 ≤ w c₂ := by have := hZ_w c₂ hc2Z; omega
      have hv1 : v ∉ S c₁ := (mfp (mfp hc1Z).1).2
      have hv2 : v ∉ S c₂ := (mfp (mfp hc2Z).1).2
      have hav1 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₁)).card = 0 := (mfp hc1Z).2
      have hav2 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card = 0 := (mfp hc2Z).2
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
          rw [ceom (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩), ceom (mem_univ c₁),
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
            rw [ceom hc, ceom (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩),
                ceom (mem_univ c₁), card_univ, Fintype.card_fin]
          calc 3 = ∑ _c' ∈ ((univ.erase c₁).erase c₂).erase c, 1 := by simp [hcard3]
            _ ≤ ∑ c' ∈ ((univ.erase c₁).erase c₂).erase c, (a c' + b c') := sum_le_sum fun c' _ => hm_ge1 c'
        have hadd := sum_erase_add ((univ.erase c₁).erase c₂) (fun c' => a c' + b c') hc
        omega
      obtain ⟨c_a, hc_a⟩ := card_pos.mp (by omega : 0 < InS.card)
      have hvca : v ∈ S c_a := (mfp hc_a).2
      have hca_ne1 : c_a ≠ c₁ := fun h => hv1 (h ▸ hvca)
      have hca_ne2 : c_a ≠ c₂ := fun h => hv2 (h ▸ hvca)
      have hca_in : c_a ∈ (univ.erase c₁).erase c₂ := mem_erase.mpr ⟨hca_ne2, mem_erase.mpr ⟨hca_ne1, mem_univ c_a⟩⟩
      have hca_m1 := hrest_m1 c_a hca_in
      rw [hS_def c_a, mem_biUnion] at hvca
      obtain ⟨A0, hA0f, hvA0⟩ := hvca
      have hA0c : c3 A0 = c_a := (mfp hA0f).2
      obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
      have hA0_card3 : A0.1.card = 3 := by
        have h4 := hb4 A0.1 hA0L
        by_contra hne3
        have h4e : A0.1.card = 4 := by omega
        have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, h4e, hvA0⟩⟩
        omega
      have hb_ca : 1 ≤ b c_a := by
        rw [hb_def c_a]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, hA0c, hA0_card3⟩⟩
      have hw_ca3 : w c_a = 3 := by have := hw_eq c_a; omega
      rcases hm_ge4 with h | h
      · have := hm_le3_of_w3 c_a c₁ hw_ca3; omega
      · have := hm_le3_of_w3 c_a c₂ hw_ca3; omega
    ·
      by_contra hlt
      have hInS1 : InS.card = 1 := by change InS.card = _ at hinS; omega
      have hZ3 : 3 ≤ Zero.card := by omega
      obtain ⟨c_a, hc_a⟩ := card_pos.mp (by omega : 0 < InS.card)
      have hvca : v ∈ S c_a := (mfp hc_a).2
      have hca_notZ : c_a ∉ Zero := fun h => (mfp (mfp h).1).2 hvca
      have ha_ca : 1 ≤ a c_a := by
        rw [hS_def c_a, mem_biUnion] at hvca
        obtain ⟨A0, hA0f, hvA0⟩ := hvca
        obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
        have h4 := hb4 A0.1 hA0L
        have hA0_card4 : A0.1.card = 4 := by
          by_contra hne4
          have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
          omega
        rw [ha_def c_a]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_card4⟩⟩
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
          rw [csos hU, ceom (mem_univ c_a), card_univ, Fintype.card_fin]
        omega
      have hw_ca_eq4 : w c_a = 4 := by have := hw_eq c_a; omega
      have hinw4 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card := by
        rw [hS_def c_a, mem_biUnion] at hvca
        obtain ⟨A0, hA0f, hvA0⟩ := hvca
        obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
        have h4 := hb4 A0.1 hA0L
        have hA0_card4 : A0.1.card = 4 := by
          by_contra hne4
          have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
          omega
        exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, hvA0, hA0_card4, (mfp hA0f).2.symm ▸ hw_ca_eq4⟩⟩
      have hZ_w11 : ∀ c ∈ Zero, 11 ≤ w c := fun c hc => by
        have hwc9 : 9 ≤ w c := by have := hZ_w c hc; omega
        have hm3 : 3 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
        have hb0 := hbon v c (mfp (mfp hc).1).2
        have hav0 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0 := (mfp hc).2
        have hbf : 2 ≤ min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) := by
          rw [if_pos hwc9, if_pos (by omega : 8 ≤ w c)]; omega
        have hmul : 2 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ w (c3 A) = 4).card *
            min 3 (max ((if 9 ≤ w c then a c else 0) + (if 8 ≤ w c then b c else 0)) (if a c = 2 then 1 else 0)) :=
          calc 2 = 1 * 2 := by norm_num
            _ ≤ _ := Nat.mul_le_mul hinw4 hbf
        omega
      have hZ_sum11 := hw_ge_lb Zero 11 hZ_w11
      omega
    ·
      by_contra hlt
      have hInS2 : InS.card = 2 := by change InS.card = _ at hinS; omega
      have hZ3 : 3 ≤ Zero.card := by omega
      by_cases hex3 : ∃ c ∈ InS, w c = 3
      · obtain ⟨c_a, hc_a, hwa3⟩ := hex3
        have hvca : v ∈ S c_a := (mfp hc_a).2
        have hinw3 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card := by
          rw [hS_def c_a, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, hvA0, hA0_card3, (mfp hA0f).2.symm ▸ hwa3⟩⟩
        have hZ_w10 : ∀ c ∈ Zero, 10 ≤ w c := fun c hc => by
          have hwc8 : 8 ≤ w c := by have := hZ_w c hc; omega
          have hm2 : 2 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
          have hb0 := hbon v c (mfp (mfp hc).1).2
          have hav0 : ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0 := (mfp hc).2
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
          have hvca : v ∈ S c := (mfp hc).2
          rw [hS_def c, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          have hbc : 1 ≤ b c := by
            rw [hb_def c]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_card3⟩⟩
          have hwe := hw_eq c; have hne3 := hex3 c hc
          rcases Nat.eq_zero_or_pos (a c) with ha0 | ha1 <;> omega
        have hdisj : Disjoint Zero InS := dlp fun c h1 h2 =>
          (mfp (mfp h1).1).2 (mfp h2).2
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
          rw [csos (subset_univ _), card_univ, Fintype.card_fin, cuod hdisj]
        have htot : Zero.card + InS.card ≤ 6 := by
          rw [← cuod hdisj]; exact (clc (subset_univ _)).trans (by simp)
        omega
  ·
    intro v hvP h12
    have hInS0 : (univ.filter fun c : Fin 6 => v ∈ S c).card = 0 := by
      have hin := inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v
      rcases htypes v hvP with ⟨hd4, hd3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    let Z12 := univ.filter fun c : Fin 6 => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card = 0
    have hZ_m4 : ∀ c ∈ Z12, 4 ≤ a c + b c := fun c hc => by
      have hvS : v ∉ S c := fun h => by
        have : 1 ≤ (univ.filter fun c' : Fin 6 => v ∈ S c').card := card_pos.mpr ⟨c, mfr ⟨mem_univ c, h⟩⟩
        omega
      have h1 := avail_ge_d2_sub_w L hlin (S c) v hvS
      have h2 := (mfp hc).2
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
          rw [csos (subset_univ Z12), card_univ, Fintype.card_fin]
        calc (6 - Z12.card) * 1 = ∑ _c ∈ univ \ Z12, 1 := by simp [hc]
          _ ≤ ∑ c ∈ univ \ Z12, (a c + b c) := sum_le_sum fun c _ => hm_ge1 c
      have hZle6 : Z12.card ≤ 6 := (clc (subset_univ Z12)).trans (by simp)
      omega
    have hPosZ : (univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card).card + Z12.card = 6 := by
      have hu : (univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card) ∪ Z12 = univ := by
        ext c; simp only [Z12, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
      have hd : Disjoint (univ.filter fun c : Fin 6 => 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card) Z12 :=
        dlp fun c h1 h2 => by
          have := (mfp h1).2; have := (mfp h2).2; omega
      rw [← cuod hd, hu, card_univ, Fintype.card_fin]
    omega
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
      exact ⟨T, fun c hc => (mfp (hTs hc)).2, hTc⟩
    let A0 : Fin 6 → Block13 := fun c => P.filter fun v => if hv : v ∈ P then c ∈ (hpick v hv).choose else False
    refine ⟨ov A0, A0, ⟨fun c => fs _ _, fun c v hv => ?_, fun v hv => ?_⟩, rfl⟩
    · have hvP := (mfp hv).1
      have hc := (mfp hv).2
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
  ·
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
              have hc2not : c₂ ∉ (univ.filter fun c : Fin 6 => u ∈ B c).erase c₁ := fun h => hv2 (mfp (mem_erase.mp h).2).2
              have hc1in : c₁ ∈ univ.filter fun c : Fin 6 => u ∈ B c := mfr ⟨mem_univ c₁, hv1⟩
              rw [card_insert_of_notMem hc2not, ceom hc1in, hBV.2.2 u huP]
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
    let T := univ.filter fun c : Fin 6 =>
      ∃ (r : ℕ) (f : Fin (r + 1) → Fin 6), Function.Injective f ∧
        cap (f ⟨0, by omega⟩) < (A (f ⟨0, by omega⟩)).card ∧
        f ⟨r, by omega⟩ = c ∧
        ∀ i : Fin r, ∃ v ∈ A (f ⟨i.1, by omega⟩), 1 ≤ avail v (f ⟨i.1 + 1, by omega⟩) ∧ v ∉ A (f ⟨i.1 + 1, by omega⟩)
    have hT_ge : ∀ c ∈ T, cap c ≤ (A c).card := fun c hc => by
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mfp hc).2
      rw [← hlast]; exact hno_path r A hAV hAov f hinj h0 hst
    have hCover_sub : ∀ c : Fin 6, cap c < (A c).card → c ∈ T := fun c hc => by
      refine mfr ⟨mem_univ c, 0, fun _ => c, fun i j _ => Fin.ext (by have := i.2; have := j.2; omega), hc, rfl, fun i => Fin.elim0 i⟩
    have hex_over : ∃ c₀ : Fin 6, cap c₀ < (A c₀).card := by
      by_contra h; push Not at h
      have h0 : ov A = 0 := sum_eq_zero fun c _ => by have := h c; omega
      omega
    have hT_closed : ∀ c₁ ∈ T, ∀ v ∈ A c₁, ∀ c₂ : Fin 6, c₂ ∉ T → 1 ≤ avail v c₂ → v ∈ A c₂ := by
      intro c₁ hc1 v hv1 c₂ hc2n hav2
      by_contra hv2
      obtain ⟨r, f, hinj, h0, hlast, hst⟩ := (mfp hc1).2
      have hc2_not_f : ∀ j : Fin (r + 1), f j ≠ c₂ := fun j hfj => by
        apply hc2n
        let g : Fin (j.1 + 1) → Fin 6 := fun i => f ⟨i.1, by omega⟩
        refine mfr ⟨mem_univ c₂, j.1, g, fun a b hab => Fin.ext (by have := Fin.mk.inj (hinj hab); omega),
          h0, hfj, fun i => hst ⟨i.1, by omega⟩⟩
      let f' : Fin (r + 2) → Fin 6 := fun j => if h : j.1 < r + 1 then f ⟨j.1, h⟩ else c₂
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
    have hT'_closed : ∀ c₁ ∈ T', ∀ v ∈ A c₁, ∀ c₂ : Fin 6, c₂ ∉ T' → 1 ≤ avail v c₂ → v ∈ A c₂ := by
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
    have hpt : ∀ v ∈ P, (T'.filter fun c => v ∈ A c).card ≤ need v - (univ.filter fun c : Fin 6 => c ∉ T' ∧ 1 ≤ avail v c).card := by
      intro v hvP
      by_cases h0 : (T'.filter fun c => v ∈ A c).card = 0
      · omega
      · obtain ⟨c₁, hc1⟩ := card_pos.mp (by omega : 0 < (T'.filter fun c => v ∈ A c).card)
        have hpart : (T'.filter fun c => v ∈ A c).card + ((univ \ T').filter fun c => v ∈ A c).card = need v := by
          rw [← hAV.2.2 v hvP, ← cuod]
          · congr 1; ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]; tauto
          · exact dlp fun c h1 h2 => (mem_sdiff.mp (mfp h2).1).2 (mfp h1).1
        have hsub : (univ.filter fun c : Fin 6 => c ∉ T' ∧ 1 ≤ avail v c) ⊆ (univ \ T').filter fun c => v ∈ A c := by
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
      | succ k =>
        obtain ⟨v, hv1, hav2, _⟩ := hst ⟨k, by omega⟩
        have hlast' : f ⟨k + 1, by omega⟩ = c := hlast
        rw [hlast'] at hav2
        exact ⟨v, hAV.1 _ hv1, hav2⟩
    have hhall_fail := hhall T' (fun c hc => (mfp hc).2) hT'_pos hT'_ne
    have hle_sum : ∑ c ∈ T', (A c).card ≤ ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T' ∧ 1 ≤ avail v c).card) := by
      rw [hdbl]; exact sum_le_sum hpt
    omega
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
  have hw_sum2 : ∀ (U1 U2 : Finset (Fin 6)) (t1 t2 : ℕ), Disjoint U1 U2 →
      (∀ c ∈ U1, t1 ≤ w c) → (∀ c ∈ U2, t2 ≤ w c) →
      U1.card * t1 + U2.card * t2 + (6 - (U1.card + U2.card)) * 3 ≤ ∑ c : Fin 6, w c := by
    intro U1 U2 t1 t2 hd h1 h2
    have htot : U1.card + U2.card ≤ 6 := by
      rw [← cuod hd]; exact (clc (subset_univ _)).trans (by simp)
    have hsp : (∑ c ∈ U1, w c) + (∑ c ∈ U2, w c) + (∑ c ∈ univ \ (U1 ∪ U2), w c) = ∑ c : Fin 6, w c := by
      rw [← sum_union hd, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have s1 : U1.card * t1 ≤ ∑ c ∈ U1, w c := calc U1.card * t1 = ∑ _c ∈ U1, t1 := by simp
      _ ≤ _ := sum_le_sum h1
    have s2 : U2.card * t2 ≤ ∑ c ∈ U2, w c := calc U2.card * t2 = ∑ _c ∈ U2, t2 := by simp
      _ ≤ _ := sum_le_sum h2
    have s3 : (6 - (U1.card + U2.card)) * 3 ≤ ∑ c ∈ univ \ (U1 ∪ U2), w c := by
      have hc : (univ \ (U1 ∪ U2)).card = 6 - (U1.card + U2.card) := by
        rw [csos (subset_univ _), card_univ, Fintype.card_fin, cuod hd]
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
      · exact mem_union_left _ (mfr ⟨mem_univ c, hcT, (mfp hc).2⟩)
    have h2 := (clc hsub).trans (card_union_le _ _)
    omega
  have hout_decomp : ∀ v ∈ P,
      let Out := univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c
      let InS := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∈ S c
      let Z := univ.filter fun c : Fin 6 => c ∉ T ∧ v ∉ S c ∧ avail v c = 0
      Out.card + InS.card + Z.card + T.card = 6 ∧
      Disjoint T Z ∧ Disjoint T InS ∧ Disjoint Z InS ∧
      (∀ c ∈ Z, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c) ∧
      InS.card ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
    intro v _ Out InS Z
    have hd1 : Disjoint T Z := dlp fun c h1 h2 => (mfp h2).2.1 h1
    have hd2 : Disjoint T InS := dlp fun c h1 h2 => (mfp h2).2.1 h1
    have hd3 : Disjoint Z InS := dlp fun c h1 h2 => (mfp h1).2.2.1 (mfp h2).2.2
    have hd4 : Disjoint Out InS := dlp fun c h1 h2 =>
      not_mem_S_of_avail_pos L (S c) v (mfp h1).2.2 (mfp h2).2.2
    have hd5 : Disjoint Out Z := dlp fun c h1 h2 => by
      have := (mfp h1).2.2; have := (mfp h2).2.2.2; omega
    have hd6 : Disjoint Out T := dlp fun c h1 h2 => (mfp h1).2.1 h2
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
      rw [cuod (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd6, hd2.symm⟩, hd1.symm⟩),
          cuod (disjoint_union_left.mpr ⟨hd5, hd3.symm⟩),
          cuod hd4] at h1
      exact h1
    have hZw : ∀ c ∈ Z, (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ w c := fun c hc => by
      have h1 := avail_ge_d2_sub_w L hlin (S c) v (mfp hc).2.2.1
      have h2 := (mfp hc).2.2.2
      rw [← hw_def c] at h1; dsimp only [avail] at h2; omega
    have hInSle : InS.card ≤ (L.filter fun b => b.card = 4 ∧ v ∈ b).card + (L.filter fun b => b.card = 3 ∧ v ∈ b).card := by
      rw [← inS_card_eq_d3_add_d4 L L3 hL3_def hb4 c3 hc3 S hS_def v]
      exact clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2.2⟩
    exact ⟨hcard, hd1, hd2, hd3, hZw, hInSle⟩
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
    ·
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
        have hvca : v ∈ S c_a := (mfp hc_a).2.2
        have ha_ca : 1 ≤ a c_a := by
          rw [hS_def c_a, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card4 : A0.1.card = 4 := by
            by_contra hne4
            have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          rw [ha_def c_a]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_card4⟩⟩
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
          rw [ceom hmem, csos (subset_univ _), card_univ, Fintype.card_fin, cuod hdTZ]; omega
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
              have : 1 ≤ (L.filter fun x => x.card = 3 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
              omega
            exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, hvA0, hA0_card4, (mfp hA0f).2.symm ▸ hw_ca_eq4⟩⟩
          have hZ11 : Z.card * 11 ≤ ∑ c ∈ Z, w c := by
            calc Z.card * 11 = ∑ _c ∈ Z, 11 := by simp
              _ ≤ ∑ c ∈ Z, w c := sum_le_sum fun c hc => by
                have hwc9 : 9 ≤ w c := by have := hZw c hc; omega
                have hm3 : 3 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
                have hb0 := hbon v c (mfp hc).2.2.1
                have hav0 : avail v c = 0 := (mfp hc).2.2.2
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
    ·
      have hOut1 : Out.card ≤ 1 := by dsimp only [need] at hpos; split_ifs at hpos <;> omega
      have hInS2 : InS.card ≤ 2 := by omega
      have hZT3 : 3 ≤ Z.card + T.card := by omega
      by_cases hex3 : ∃ c ∈ InS, w c = 3
      · obtain ⟨c_a, hc_a, hwa3⟩ := hex3
        have hvca : v ∈ S c_a := (mfp hc_a).2.2
        have hinw3 : 1 ≤ (L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ w (c3 A) = 3).card := by
          rw [hS_def c_a, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, hvA0, hA0_card3, (mfp hA0f).2.symm ▸ hwa3⟩⟩
        have hZw10 : ∀ c ∈ Z, 10 ≤ w c := fun c hc => by
          have hwc8 : 8 ≤ w c := by have := hZw c hc; omega
          have hm2 : 2 ≤ a c + b c := by have := hw_eq c; have := ha_le2 c; omega
          have hb0 := hbon v c (mfp hc).2.2.1
          have hav0 : avail v c = 0 := (mfp hc).2.2.2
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
          have hvca : v ∈ S c := (mfp hc).2.2
          rw [hS_def c, mem_biUnion] at hvca
          obtain ⟨A0, hA0f, hvA0⟩ := hvca
          obtain ⟨hA0L, hA03⟩ := mem_L3_filter hL3_def A0
          have h4 := hb4 A0.1 hA0L
          have hA0_card3 : A0.1.card = 3 := by
            by_contra hne3
            have : 1 ≤ (L.filter fun x => x.card = 4 ∧ v ∈ x).card := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
            omega
          have hbc : 1 ≤ b c := by
            rw [hb_def c]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_card3⟩⟩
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
          rw [← cuod hdTZ_I]; exact (clc (subset_univ _)).trans (by simp)
        have hsp : (∑ c ∈ T ∪ Z, w c) + (∑ c ∈ InS, w c) + (∑ c ∈ univ \ (T ∪ Z ∪ InS), w c) = ∑ c : Fin 6, w c := by
          rw [← sum_union hdTZ_I, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
        have hIs : InS.card * 6 ≤ ∑ c ∈ InS, w c := calc InS.card * 6 = ∑ _c ∈ InS, 6 := by simp
          _ ≤ _ := sum_le_sum hInS6
        have hRs : (6 - ((T ∪ Z).card + InS.card)) * 3 ≤ ∑ c ∈ univ \ (T ∪ Z ∪ InS), w c := by
          have hc : (univ \ (T ∪ Z ∪ InS)).card = 6 - ((T ∪ Z).card + InS.card) := by
            rw [csos (subset_univ _), card_univ, Fintype.card_fin, cuod hdTZ_I]
          calc (6 - ((T ∪ Z).card + InS.card)) * 3 = ∑ _c ∈ univ \ (T ∪ Z ∪ InS), 3 := by rw [← hc]; simp
            _ ≤ _ := sum_le_sum fun c _ => hw_ge3 c
        have hcardTZ : (T ∪ Z).card = T.card + Z.card := cuod hdTZ
        rcases hcond with h10 | ⟨h1, h35⟩
        · have hTs10 : T.card * 10 ≤ ∑ c ∈ T, w c := calc T.card * 10 = ∑ _c ∈ T, 10 := by simp
            _ ≤ _ := sum_le_sum h10
          have hZs8 : Z.card * 8 ≤ ∑ c ∈ Z, w c := calc Z.card * 8 = ∑ _c ∈ Z, 8 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by have := hZw c hc; omega
          rw [sum_union hdTZ] at hsp; omega
        · omega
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
      symm; refine sum_subset (fs _ P) fun v hvP hvn => ?_
      have hle9 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 9 := by
        by_contra h; exact hvn (mfr ⟨hvP, by omega⟩)
      exact hd2_89_zero v hvP hle9 (Or.inl hT10)
    rw [hsum_P10, hsum_cap]
    by_cases hP10_le2 : P10.card ≤ 2
    · calc ∑ v ∈ P10, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
          ≤ ∑ _v ∈ P10, T.card := sum_le_sum fun v hv => hT_rle v (mfp hv).1
        _ = P10.card * T.card := by simp
        _ ≤ 2 * T.card := Nat.mul_le_mul_right T.card hP10_le2
    ·
      have hP10_w0 : P10 ⊆ univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 := fun v hv => by
        have hvP := (mfp hv).1; have h10 := (mfp hv).2
        rcases htypes v hvP with ⟨hd4, _, _⟩ | ⟨hd4, _, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact mfr ⟨mem_univ v, hd4⟩
        · exact mfr ⟨mem_univ v, hd4⟩
        · omega
        · omega
      have hP10_le3 : P10.card ≤ 3 := by
        have := clc hP10_w0; omega
      have hP10_eq3 : P10.card = 3 := by omega
      have hTge1 : 1 ≤ T.card := card_pos.mpr hTne
      by_cases hT1 : T.card = 1
      ·
        by_cases hs12 : (L.filter fun e => e.card = 2 ∧ s ∈ e).card = 12
        ·
          have hsP : s ∈ P := mfr ⟨mem_univ s, by omega⟩
          have hs_00 : (L.filter fun b => b.card = 4 ∧ s ∈ b).card = 0 ∧ (L.filter fun b => b.card = 3 ∧ s ∈ b).card = 0 := by
            rcases htypes s hsP with ⟨h4, h3, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have hother0 : ∀ v ∈ P10, v ≠ s → need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card = 0 := by
            intro v hv hvne
            have hvP := (mfp hv).1; have h10 := (mfp hv).2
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
                have hpos : 1 ≤ (univ.filter fun c' : Fin 6 => s ∈ S c').card := card_pos.mpr ⟨c, mfr ⟨mem_univ c, hsS⟩⟩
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
        ·
          have hs_in_P10 : s ∈ P10 := by
            by_contra hsn
            have hsub : insert s P10 ⊆ P := insert_subset hsP (fs _ P)
            have hP4e : P.card = 4 := by
              have h1 := clc hsub; rw [card_insert_of_notMem hsn] at h1; omega
            have hsd4_0 : (L.filter fun b => b.card = 4 ∧ s ∈ b).card = 0 → False := fun h0 => by
              have hsub4 : insert s P10 ⊆ univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0 :=
                insert_subset (mfr ⟨mem_univ s, h0⟩) hP10_w0
              have h1 := clc hsub4; rw [card_insert_of_notMem hsn] at h1; omega
            rcases htypes s hsP with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h0, _, _⟩
            · exact hsd4_0 h0
            · exact hsd4_0 h0
            · have hge1 : 1 ≤ (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card :=
                card_pos.mpr ⟨s, mfr ⟨mem_univ s, h1⟩⟩
              have hge3 : 3 ≤ (univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card :=
                hP10_eq3 ▸ clc hP10_w0
              omega
            · exact hsd4_0 h0
          have hrs0 : need s - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail s c).card = 0 := by
            by_contra hpos
            have hs10 : (L.filter fun e => e.card = 2 ∧ s ∈ e).card = 10 ∧
                (L.filter fun b => b.card = 4 ∧ s ∈ b).card = 0 ∧
                (L.filter fun b => b.card = 3 ∧ s ∈ b).card = 1 := by
              have h10 := (mfp hs_in_P10).2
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
              ≤ ∑ _v ∈ P10.erase s, 1 := sum_le_sum fun v hv => by have := hT_rle v (mfp (mem_of_mem_erase hv)).1; omega
            _ = (P10.erase s).card := by simp
            _ = 2 := by rw [ceom hs_in_P10]; omega
            _ = 2 * T.card := by omega
      ·
        have hr1 : ∀ v ∈ P10, need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card ≤ 1 := by
          intro v hv
          by_contra hgt
          have hvP := (mfp hv).1; have h10 := (mfp hv).2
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
  ·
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
      have hd : Disjoint P0 P1 := dlp fun u h1 h2 => by
        have := (mfp h1).2; have := (mfp h2).2; omega
      have hP01 : P0.card + P1.card = 5 := by rw [← cuod hd, ← hu, hP5]
      have hP0_le : P0.card ≤ (univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 0).card :=
        clc fun u hu => mfr ⟨mem_univ u, (mfp hu).2⟩
      have hP1_le : P1.card ≤ (univ.filter fun u : Fin 13 => (L.filter fun b => b.card = 4 ∧ u ∈ b).card = 1).card :=
        clc fun u hu => mfr ⟨mem_univ u, (mfp hu).2⟩
      have hP0_le2 : P0.card ≤ 2 := by omega
      have hvP0 : v ∈ P0 := by
        rcases htypes v hvP with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h9⟩ | ⟨_, _, h8⟩
        · exact mfr ⟨hvP, h⟩
        · exact mfr ⟨hvP, h⟩
        · omega
        · omega
      have hsum_P0 : 8 * (P0.card - 1) + 10 ≤ ∑ u ∈ P0, (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
        rw [← add_sum_erase _ _ hvP0]
        have h1 : 8 * (P0.erase v).card ≤ ∑ u ∈ P0.erase v, (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
          calc 8 * (P0.erase v).card = ∑ _u ∈ P0.erase v, 8 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun u hu => (mfp (mfp (mem_of_mem_erase hu)).1).2
        rw [ceom hvP0] at h1; omega
      have hsum_P1 : 9 * P1.card ≤ ∑ u ∈ P1, (L.filter fun e => e.card = 2 ∧ u ∈ e).card := by
        calc 9 * P1.card = ∑ _u ∈ P1, 9 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun u hu => by
              have huP := (mfp hu).1; have hd4 := (mfp hu).2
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
      ·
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
            omega
        by_cases hex89 : ∃ c ∈ T, w c ≤ 9
        · obtain ⟨c₀, hc₀T, hc₀9⟩ := hex89
          have hcap_ge : 6 ≤ ∑ c ∈ T, cap c := by
            rw [← add_sum_erase _ _ hc₀T]
            have hc₀4 : 4 ≤ cap c₀ := by dsimp only [cap]; omega
            have hrest : 2 ≤ ∑ c ∈ T.erase c₀, cap c := by
              have hne : (T.erase c₀).Nonempty := card_pos.mp (by rw [ceom hc₀T]; omega)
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
      ·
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
            have h8 : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := (mfp hvP).2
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
          have hu : T10 ∪ T8 = T := union_sdiff_of_subset (fs _ T)
          have hcard : T10.card + T8.card = 3 := by rw [← cuod hd, hu, hT3]
          have hgt' : 2 ≤ T10.card := by change ¬ T10.card ≤ 1 at hgt; omega
          have := hw_sum2 T10 T8 10 8 hd (fun c hc => (mfp hc).2) (fun c hc => hTw8 c (mem_sdiff.mp hc).1)
          omega
        have hcap_ge10 : 10 ≤ ∑ c ∈ T, cap c := by
          let T10 := T.filter fun c => 10 ≤ w c
          let T8 := T \ T10
          have hd : Disjoint T10 T8 := disjoint_sdiff
          have hu : T10 ∪ T8 = T := union_sdiff_of_subset (fs _ T)
          have hcard : T10.card + T8.card = 3 := by rw [← cuod hd, hu, hT3]
          have hT10_le1' : T10.card ≤ 1 := hT10_le1
          rw [← hu, sum_union hd]
          have s1 : T10.card * 2 ≤ ∑ c ∈ T10, cap c := calc T10.card * 2 = ∑ _c ∈ T10, 2 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by have := hTw11 c (mfp hc).1; dsimp only [cap]; omega
          have s2 : T8.card * 4 ≤ ∑ c ∈ T8, cap c := calc T8.card * 4 = ∑ _c ∈ T8, 4 := by simp
            _ ≤ _ := sum_le_sum fun c hc => by
              have hnot10 : ¬ 10 ≤ w c := fun h => (mem_sdiff.mp hc).2 (mfr ⟨(mem_sdiff.mp hc).1, h⟩)
              dsimp only [cap]; omega
          omega
        calc ∑ v ∈ P, (need v - (univ.filter fun c : Fin 6 => c ∉ T ∧ 1 ≤ avail v c).card)
            ≤ ∑ _v ∈ P, 1 := sum_le_sum hr1
          _ = 5 := by simp [hP5]
          _ ≤ ∑ c ∈ T, cap c := by omega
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
    obtain ⟨he₀Lv, he₀disj⟩ := mfp he₀
    obtain ⟨he₀L, he₀2, _⟩ := mfp he₀Lv
    have he₀sub : e₀ ⊆ univ \ S c₀ := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ x, fun hxS => disjoint_left.mp he₀disj hx hxS⟩
    have hcomp2 : (univ \ S c₀).card = 2 := by
      rw [csos (subset_univ _), card_univ, Fintype.card_fin]; omega
    have he₀eq : e₀ = univ \ S c₀ := eoscl he₀sub (by omega)
    let N_base : Fin k → Finset Block13 := fun c => if c = c₀ then {e₀} else ∅
    refine ⟨N_base, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c e he; dsimp only [N_base] at he; split_ifs at he with hc
      · rw [mem_singleton.mp he]; exact mfr ⟨he₀L, he₀2⟩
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
private structure C6 where
  L : Finset Block13
  L3 : Finset Block13
  hL3_def : L3 = L.filter fun b => 3 ≤ b.card
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hb4 : ∀ b ∈ L, b.card ≤ 4
  hn4 : (L.filter fun b => b.card = 4).card = 5
  hW12 : 12 ≤ (L3.biUnion id).card
  hL3_eq10 : L3.card = 10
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
  hsum_b : ∑ c : Fin 6, b c = 5
  hw_ge3 : ∀ c, 3 ≤ w c
  hw_le13 : ∀ c, w c ≤ 13
  hw2_inter : ∀ (c₁ c₂ : Fin 6) (A : ↑L3), c3 A = c₁ → w c₂ + A.1.card < w c₁ → (A.1 ∩ S c₂).Nonempty
  hlight_one : ∀ c, w c ≤ 4 → (L3.attach.filter fun A => c3 A = c).card = 1
  hm_le3_of_w3 : ∀ cL cH : Fin 6, w cL = 3 → a cH + b cH ≤ 3
  s : Fin 13
  hsP : s ∈ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  hs00 : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 12 → v = s
  hP4 : (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card ≤ 4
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
namespace C6
variable (q : C6)
private abbrev d2 (v : Fin 13) : ℕ := (q.L.filter fun e => e.card = 2 ∧ v ∈ e).card
private abbrev d3 (v : Fin 13) : ℕ := (q.L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev d4 (v : Fin 13) : ℕ := (q.L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev P : Block13 := univ.filter fun v : Fin 13 => 8 ≤ q.d2 v
private abbrev m (c : Fin 6) : ℕ := q.a c + q.b c
private abbrev cap (c : Fin 6) : ℕ := 2 * ((13 - q.w c) / 2)
private abbrev av (v : Fin 13) (c : Fin 6) : ℕ :=
  ((q.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (q.S c)).card
private abbrev need (v : Fin 13) : ℕ := if v = q.s then q.d2 v - 7 else q.d2 v - 6
private abbrev dR (R : Finset (Fin 6)) (v : Fin 13) : ℕ := (R.filter fun c => v ∈ q.A c).card
private abbrev PR (R : Finset (Fin 6)) : Block13 := R.biUnion q.A
private abbrev Lg : Finset (Fin 6) := univ.filter fun c : Fin 6 => q.w c ≤ 4
private abbrev Hv : Finset (Fin 6) := univ.filter fun c : Fin 6 => 6 ≤ q.w c
private abbrev CanLast (R : Finset (Fin 6)) (c : Fin 6) : Prop :=
  ∀ b : ℕ, ((q.A c).filter fun v => q.av v c < (R.filter fun c' => c' ≠ c ∧ v ∈ q.A c').card + (b + 1)).card ≤ b
private lemma w_ne5 (c : Fin 6) : q.w c ≠ 5 := by
  have := q.hw_eq c; rcases Nat.eq_zero_or_pos (q.a c) with h0 | h1 <;> omega
private lemma m_ge1 (c : Fin 6) : 1 ≤ q.m c := by
  dsimp only [m]; have := q.hw_eq c; have := q.hw_ge3 c; omega
private lemma m_eq1_iff (c : Fin 6) : q.m c = 1 ↔ q.w c ≤ 4 := by
  dsimp only [m]; have := q.hw_eq c; have := q.hw_ge3 c
  constructor
  · intro h; omega
  · intro h; rcases Nat.eq_zero_or_pos (q.a c) with h0 | h1 <;> omega
private lemma m_ge2_iff (c : Fin 6) : 2 ≤ q.m c ↔ 6 ≤ q.w c := by
  have h1 := q.m_ge1 c; have h2 := q.m_eq1_iff c; have h5 := q.w_ne5 c; omega
private lemma sum_w : ∑ c : Fin 6, q.w c = 35 := by
  calc ∑ c : Fin 6, q.w c = ∑ c : Fin 6, (4 * q.a c + 3 * q.b c) := sum_congr rfl fun c _ => q.hw_eq c
    _ = 4 * ∑ c : Fin 6, q.a c + 3 * ∑ c : Fin 6, q.b c := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ = 35 := by rw [q.hsum_a, q.hsum_b]
private lemma sum_m : ∑ c : Fin 6, q.m c = 10 := by
  rw [show (∑ c : Fin 6, q.m c) = (∑ c : Fin 6, q.a c) + ∑ c : Fin 6, q.b c from sum_add_distrib,
      q.hsum_a, q.hsum_b]
private lemma n3_eq5 : (q.L.filter fun b => b.card = 3).card = 5 := by
  let L4 := q.L.filter fun b => b.card = 4
  let L3_3 := q.L.filter fun b => b.card = 3
  have hu : q.L3 = L4 ∪ L3_3 := by
    rw [q.hL3_def]; ext x; simp only [L4, L3_3, mem_filter, mem_union]
    constructor
    · rintro ⟨hxL, hx3⟩; have := q.hb4 x hxL
      by_cases h4 : x.card = 4; exact Or.inl ⟨hxL, h4⟩; exact Or.inr ⟨hxL, by omega⟩
    · rintro (⟨hxL, h4⟩ | ⟨hxL, h3⟩) <;> exact ⟨hxL, by omega⟩
  have hd : Disjoint L4 L3_3 := dlp fun x h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  have hc : q.L3.card = L4.card + L3_3.card := by rw [hu, cuod hd]
  have h4 : L4.card = 5 := q.hn4
  change L3_3.card = 5
  have := q.hL3_eq10; omega
private lemma P_bounds :
    (univ.filter fun v : Fin 13 => q.d4 v = 0 ∧ q.d3 v = 0).card ≤ 1 ∧
    3 * (univ.filter fun v : Fin 13 => q.d4 v = 0).card +
      (univ.filter fun v : Fin 13 => q.d4 v = 1).card ≤ 9 ∧
    (∀ v ∈ q.P, (q.d4 v = 0 ∧ q.d3 v = 0 ∧ q.d2 v = 12) ∨
                  (q.d4 v = 0 ∧ q.d3 v = 1 ∧ q.d2 v = 10) ∨
                  (q.d4 v = 1 ∧ q.d3 v = 0 ∧ q.d2 v = 9) ∨
                  (q.d4 v = 0 ∧ q.d3 v = 2 ∧ q.d2 v = 8)) ∧
    2 * (∑ v ∈ q.P, q.d2 v) + 30 ≤ q.P.card * (q.P.card - 1) + 96 ∧
    q.P.card ≤ 4 := by
  have h := P_counting_bounds_56 q.L q.hsize q.hlin q.hcov q.hb4 q.hn4
    (q.hL3_def ▸ q.hW12) (by rw [← q.hL3_def, q.hL3_eq10]) (by rw [← q.hL3_def, q.hL3_eq10]; omega)
  dsimp only at h
  have hn5 := q.n3_eq5
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, q.hP4⟩
  have hp := h.2.2.2.2.1; rw [hn5] at hp; exact hp
private lemma P_card_le4 : q.P.card ≤ 4 := q.hP4
private lemma P4_d4_le2 (hP4 : q.P.card = 4) :
    (q.P.filter fun v => q.d4 v = 0).card ≤ 2 ∧ (∑ v ∈ q.P, q.d2 v) ≤ 39 := by
  have hb := q.P_bounds
  have hsum39 : ∑ v ∈ q.P, q.d2 v ≤ 39 := by have := hb.2.2.2.1; rw [hP4] at this; omega
  have h01 : q.P.card = (q.P.filter fun v => q.d4 v = 0).card + (q.P.filter fun v => q.d4 v = 1).card := by
    have hsp := cfacfn (s := q.P) (p := fun v => q.d4 v = 0)
    have h1 : (q.P.filter fun v => ¬ q.d4 v = 0) = q.P.filter fun v => q.d4 v = 1 := by
      ext v; simp only [mem_filter]; constructor
      · rintro ⟨hv, hne⟩; refine ⟨hv, ?_⟩
        rcases hb.2.2.1 v (mfr hv) with ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ | ⟨h4, _, _⟩ <;> omega
      · rintro ⟨hv, h1⟩; exact ⟨hv, by omega⟩
    rw [h1] at hsp; omega
  have hsub0 : (q.P.filter fun v => q.d4 v = 0).card ≤ (univ.filter fun v : Fin 13 => q.d4 v = 0).card :=
    clc fun v hv => mfr ⟨mem_univ _, (mfp hv).2⟩
  have hsub1 : (q.P.filter fun v => q.d4 v = 1).card ≤ (univ.filter fun v : Fin 13 => q.d4 v = 1).card :=
    clc fun v hv => mfr ⟨mem_univ _, (mfp hv).2⟩
  have := hb.2.1; omega
private lemma light_heavy_card : q.Lg.card + q.Hv.card = 6 := by
  have hu : q.Lg ∪ q.Hv = univ := by
    ext c; simp only [Lg, Hv, mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 c; omega
  have hd : Disjoint q.Lg q.Hv := dlp fun c h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  rw [← cuod hd, hu, card_univ, Fintype.card_fin]
private lemma not_mem_S_of_mem_A {c : Fin 6} {v : Fin 13} (hv : v ∈ q.A c) : v ∉ q.S c :=
  not_mem_S_of_avail_pos q.L (q.S c) v (q.hAval c v hv)
private lemma avail_ge_sub (v : Fin 13) (c : Fin 6) (hvS : v ∉ q.S c) :
    q.d2 v ≤ q.av v c + q.w c := by
  have h := avail_ge_d2_sub_w q.L q.hlin (q.S c) v hvS
  rw [← q.hw_def c] at h; exact h
private lemma avail_le_12_sub (v : Fin 13) (c : Fin 6) (hvS : v ∉ q.S c) :
    q.av v c + q.w c ≤ 12 := by
  have h := avail_le_sub_w q.L q.hlin v (q.S c) hvS
  have h12 : q.w c ≤ 12 := by
    have : q.S c ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvS (h ▸ hu), mem_univ u⟩
    have := (clc this).trans (by rw [ceom (mem_univ v), card_univ, Fintype.card_fin])
    rw [q.hw_def c]; exact this
  rw [← q.hw_def c] at h; dsimp only [av]; omega
private lemma w_le11_of_A_ne {c : Fin 6} (hne : (q.A c).Nonempty) : q.w c ≤ 11 := by
  obtain ⟨v, hv⟩ := hne
  have h1 : 1 ≤ q.av v c := q.hAval c v hv
  have h2 := q.avail_le_12_sub v c (q.not_mem_S_of_mem_A hv); omega
private lemma m_le3_of_A_ne {c : Fin 6} (hne : (q.A c).Nonempty) : q.m c ≤ 3 := by
  dsimp only [m]; have h11 := q.w_le11_of_A_ne hne; have := q.hw_eq c; have := q.ha_le2 c; omega
private lemma avail_add_avail (v : Fin 13) {c₁ c₂ : Fin 6} (hne : c₁ ≠ c₂)
    (hv1 : v ∉ q.S c₁) (hv2 : v ∉ q.S c₂) :
    q.d2 v ≤ q.av v c₁ + q.av v c₂ + q.m c₁ * q.m c₂ :=
  avail_add_avail_ge q.L q.L3 q.hL3_def q.hlin q.hb4 q.c3 q.S q.hS_def
    q.a q.b q.ha_def q.hb_def v c₁ c₂ hne hv1 hv2
private lemma inS_card (v : Fin 13) :
    (univ.filter fun c : Fin 6 => v ∈ q.S c).card = q.d4 v + q.d3 v :=
  inS_card_eq_d3_add_d4 q.L q.L3 q.hL3_def q.hb4 q.c3 q.hc3 q.S q.hS_def v
private lemma degR_le_need (R : Finset (Fin 6)) {v : Fin 13} (hvP : v ∈ q.P) :
    q.dR R v ≤ q.need v := by
  dsimp only [dR, need]; rw [← q.hAdeg v hvP]
  exact clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
private lemma degR_pos_of_mem_A {R : Finset (Fin 6)} {c : Fin 6} {v : Fin 13}
    (hcR : c ∈ R) (hvA : v ∈ q.A c) : 1 ≤ q.dR R v :=
  card_pos.mpr ⟨c, mfr ⟨hcR, hvA⟩⟩
private lemma degR_erase_eq {R : Finset (Fin 6)} {c : Fin 6} {v : Fin 13}
    (hcR : c ∈ R) (hvA : v ∈ q.A c) :
    (R.filter fun c' => c' ≠ c ∧ v ∈ q.A c').card + 1 = q.dR R v := by
  have heq : (R.filter fun c' => c' ≠ c ∧ v ∈ q.A c') = (R.filter fun c' => v ∈ q.A c').erase c := by
    ext c'; simp only [mem_filter, mem_erase]; tauto
  have hmem : c ∈ R.filter fun c' => v ∈ q.A c' := mfr ⟨hcR, hvA⟩
  rw [heq, ceom hmem]
  have hpos : 1 ≤ q.dR R v := q.degR_pos_of_mem_A hcR hvA
  dsimp only [dR] at hpos ⊢; omega
private lemma stuck_witness {R : Finset (Fin 6)} {c : Fin 6}
    (hcR : c ∈ R) (hstuck : ¬ q.CanLast R c) :
    ∃ b : ℕ, b < (q.A c).card ∧
      b + 1 ≤ ((q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b).card := by
  dsimp only [CanLast] at hstuck; push Not at hstuck
  obtain ⟨b, hb⟩ := hstuck
  have heq : ((q.A c).filter fun v => q.av v c < (R.filter fun c' => c' ≠ c ∧ v ∈ q.A c').card + (b + 1)) =
      ((q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b) := by
    ext v; simp only [mem_filter]
    constructor
    · rintro ⟨hv, hlt⟩; have := q.degR_erase_eq hcR hv; exact ⟨hv, by omega⟩
    · rintro ⟨hv, hle⟩; have := q.degR_erase_eq hcR hv; exact ⟨hv, by omega⟩
  rw [heq] at hb
  have hle : ((q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b).card ≤ (q.A c).card :=
    clc (fs _ _)
  exact ⟨b, by omega, by omega⟩
private lemma A_nonempty_of_stuck {R : Finset (Fin 6)} {c : Fin 6}
    (hcR : c ∈ R) (hstuck : ¬ q.CanLast R c) : (q.A c).Nonempty := by
  obtain ⟨b, hb, _⟩ := q.stuck_witness hcR hstuck; exact card_pos.mp (by omega)
private lemma no_light_in_R {R : Finset (Fin 6)}
    (hstuck : ∀ c ∈ R, ¬ q.CanLast R c) : ∀ c ∈ R, 6 ≤ q.w c := by
  intro c hcR
  by_contra hlt
  have hwc4 : q.w c ≤ 4 := by have := q.w_ne5 c; omega
  obtain ⟨b, hb_lt, hb_ge⟩ := q.stuck_witness hcR (hstuck c hcR)
  let B := (q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b
  have hB_le : B.card ≤ 4 := (clc ((fs _ _).trans (q.hAsub c))).trans q.P_card_le4
  have hb_ge3 : 3 ≤ b := by
    have hBpos : 0 < B.card := by change b + 1 ≤ B.card at hb_ge; omega
    obtain ⟨v, hv⟩ := card_pos.mp hBpos
    have hvA := (mfp hv).1; have hle := (mfp hv).2
    have hvP := q.hAsub c hvA
    have h8 : 8 ≤ q.d2 v := (mfp hvP).2
    have hav := q.avail_ge_sub v c (q.not_mem_S_of_mem_A hvA)
    have hdeg := q.degR_le_need R hvP
    dsimp only [need] at hdeg; split_ifs at hdeg <;> omega
  have hb_eq3 : b = 3 := by change b + 1 ≤ B.card at hb_ge; omega
  have hs_notB : q.s ∉ B := fun hsB => by
    have hsA := (mfp hsB).1; have hle := (mfp hsB).2
    have h8 : 8 ≤ q.d2 q.s := (mfp q.hsP).2
    have hav := q.avail_ge_sub q.s c (q.not_mem_S_of_mem_A hsA)
    have hdeg := q.degR_le_need R q.hsP
    dsimp only [need] at hdeg; rw [if_pos rfl] at hdeg; omega
  have hB_sub : B ⊆ q.P.erase q.s := fun v hv =>
    mem_erase.mpr ⟨fun h => hs_notB (h ▸ hv), q.hAsub c (mfp hv).1⟩
  have hP4 : q.P.card ≤ 4 := q.P_card_le4
  have hB_le3 : B.card ≤ 3 := (clc hB_sub).trans (by rw [ceom q.hsP]; dsimp only [P, d2] at hP4; omega)
  change b + 1 ≤ B.card at hb_ge; omega
private lemma stuck_uses_all_light {R : Finset (Fin 6)}
    (hcA : q.cA = 20) (hcAv : q.cAv = 21) (hfix : q.fix_mask = ∅)
    {c : Fin 6} {b : ℕ} (hb2 : b ≤ 2) (hb_lt : b < (q.A c).card)
    {v : Fin 13} (hvA : v ∈ q.A c) (hvb : q.av v c + 1 ≤ q.dR R v + b)
    {cL : Fin 6} (hcL : q.w cL ≤ 4) (hvSL : v ∉ q.S cL) :
    v ∈ q.A cL := by
  by_contra hvnot
  have hvP := q.hAsub c hvA
  have hne : c ≠ cL := fun h => hvnot (h ▸ hvA)
  have havL : q.d2 v ≤ q.av v cL + 4 := by have := q.avail_ge_sub v cL hvSL; omega
  have h8 : 8 ≤ q.d2 v := (mfp hvP).2
  have hP4 : q.P.card ≤ 4 := q.P_card_le4
  have hAcL3 : (q.A cL).card ≤ 3 := by
    have hsub : q.A cL ⊆ q.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), q.hAsub cL hu⟩
    exact (clc hsub).trans (by rw [ceom hvP]; dsimp only [P, d2] at hP4; omega)
  have hroom : (q.A cL).card + 1 ≤ q.cap cL := by dsimp only [cap]; omega
  have hsw := q.hswap v hvP c cL hne (by simp [hfix]) (by simp [hfix]) hvA (by dsimp only [av, d2] at havL h8 ⊢; omega) hvnot hroom
  have hdeg := q.degR_le_need R hvP
  dsimp only [need, av, d2] at hdeg havL hvb h8 ⊢
  rw [hcA, hcAv] at hsw
  split_ifs at hdeg <;> omega
private lemma avail_ge2_of_d2_9_a2 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {c : Fin 6} (ha2 : q.a c = 2) (hw8 : q.w c = 8) (hvS : v ∉ q.S c) :
    2 ≤ q.av v c := by
  have hb := q.P_bounds
  have hd4_1 : q.d4 v = 1 := by
    rcases hb.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ | ⟨_, _, h⟩ <;> omega
  obtain ⟨B, hBf⟩ := card_pos.mp (by omega : 0 < q.d4 v)
  obtain ⟨hBL, hB4, hvB⟩ := mfp hBf
  let B' : ↑q.L3 := ⟨B, q.hL3_def ▸ mfr ⟨hBL, by omega⟩⟩
  have hbon := avail_ge_exact_bonus q.L q.L3 q.hL3_def q.hlin q.hno3 q.c3 q.hc3 q.S q.hS_def
    q.a q.b q.ha_def q.hb_def
    (fun c₁ c₂ A h1 h2 => q.hw2_inter c₁ c₂ A h1 (by rw [q.hw_def c₁, q.hw_def c₂]; exact h2))
    (fun c' hc' => q.hlight_one c' (by rw [q.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (q.S c').card = q.w c' := fun c' => (q.hw_def c').symm
  simp_rw [hrew] at hbon
  by_cases hwB4 : q.w (q.c3 B') = 4
  · have hin4 : 1 ≤ (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ q.w (q.c3 A) = 4).card :=
      card_pos.mpr ⟨B', mfr ⟨mem_attach _ _, hvB, hB4, hwB4⟩⟩
    have hbf : 1 ≤ min 3 (max ((if 9 ≤ q.w c then q.a c else 0) + (if 8 ≤ q.w c then q.b c else 0)) (if q.a c = 2 then 1 else 0)) := by
      rw [if_pos ha2]; omega
    have hmul : 1 ≤ (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ q.w (q.c3 A) = 4).card *
        min 3 (max ((if 9 ≤ q.w c then q.a c else 0) + (if 8 ≤ q.w c then q.b c else 0)) (if q.a c = 2 then 1 else 0)) :=
      calc 1 = 1 * 1 := by norm_num
        _ ≤ _ := Nat.mul_le_mul hin4 hbf
    dsimp only [av, d2] at hd9 ⊢; omega
  · have hwB5 : 5 ≤ q.w (q.c3 B') := by
      have haB : 1 ≤ q.a (q.c3 B') := by
        rw [q.ha_def]; exact card_pos.mpr ⟨B', mfr ⟨mem_attach _ _, rfl, hB4⟩⟩
      have := q.hw_eq (q.c3 B'); omega
    have hge5 : 1 ≤ (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ 5 ≤ q.w (q.c3 A)).card :=
      card_pos.mpr ⟨B', mfr ⟨mem_attach _ _, hvB, hB4, hwB5⟩⟩
    simp only [ha2, ↓reduceIte] at hbon; dsimp only [av, d2] at hd9 ⊢; omega
private lemma w_eq3_of_mem_S_light_d4_0 {v : Fin 13} (hd4 : q.d4 v = 0)
    {cL : Fin 6} (hw4 : q.w cL ≤ 4) (hvS : v ∈ q.S cL) : q.w cL = 3 := by
  rw [q.hS_def cL, mem_biUnion] at hvS
  obtain ⟨A0, hA0f, hvA0⟩ := hvS
  obtain ⟨hA0L, hA03⟩ := mem_L3_filter q.hL3_def A0
  have h4 := q.hb4 A0.1 hA0L
  have hA0_3 : A0.1.card = 3 := by
    by_contra hne3
    have : 1 ≤ q.d4 v := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
    omega
  have hb1 : 1 ≤ q.b cL := by
    rw [q.hb_def cL]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_3⟩⟩
  have := q.hw_eq cL; omega
private lemma w_eq4_of_mem_S_light_d3_0 {v : Fin 13} (hd3 : q.d3 v = 0)
    {cL : Fin 6} (hw4 : q.w cL ≤ 4) (hvS : v ∈ q.S cL) : q.w cL = 4 := by
  rw [q.hS_def cL, mem_biUnion] at hvS
  obtain ⟨A0, hA0f, hvA0⟩ := hvS
  obtain ⟨hA0L, hA03⟩ := mem_L3_filter q.hL3_def A0
  have h4 := q.hb4 A0.1 hA0L
  have hA0_4 : A0.1.card = 4 := by
    by_contra hne4
    have : 1 ≤ q.d3 v := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
    omega
  have ha1 : 1 ≤ q.a cL := by
    rw [q.ha_def cL]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_4⟩⟩
  have := q.hw_eq cL; omega
private lemma avail_ge_12_sub_of_in_w4 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {cL : Fin 6} (hw4 : q.w cL = 4) (hvSL : v ∈ q.S cL)
    {c : Fin 6} (hw9 : 9 ≤ q.w c) (hvS : v ∉ q.S c) :
    12 ≤ q.av v c + q.w c := by
  have hd3_0 : q.d3 v = 0 := by
    rcases q.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h3, _⟩ | ⟨_, _, h⟩ <;> omega
  have hin4 : 1 ≤ (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ q.w (q.c3 A) = 4).card := by
    rw [q.hS_def cL, mem_biUnion] at hvSL
    obtain ⟨A0, hA0f, hvA0⟩ := hvSL
    obtain ⟨hA0L, hA03⟩ := mem_L3_filter q.hL3_def A0
    have h4 := q.hb4 A0.1 hA0L
    have hA0_4 : A0.1.card = 4 := by
      by_contra hne4
      have : 1 ≤ q.d3 v := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
      omega
    exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, hvA0, hA0_4, (mfp hA0f).2.symm ▸ hw4⟩⟩
  have hm3 : 3 ≤ q.a c + q.b c := by have := q.hw_eq c; have := q.ha_le2 c; omega
  have hbon := avail_ge_exact_bonus q.L q.L3 q.hL3_def q.hlin q.hno3 q.c3 q.hc3 q.S q.hS_def
    q.a q.b q.ha_def q.hb_def
    (fun c₁ c₂ A h1 h2 => q.hw2_inter c₁ c₂ A h1 (by rw [q.hw_def c₁, q.hw_def c₂]; exact h2))
    (fun c' hc' => q.hlight_one c' (by rw [q.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (q.S c').card = q.w c' := fun c' => (q.hw_def c').symm
  simp_rw [hrew] at hbon
  have hbf : 3 ≤ min 3 (max ((if 9 ≤ q.w c then q.a c else 0) + (if 8 ≤ q.w c then q.b c else 0)) (if q.a c = 2 then 1 else 0)) := by
    rw [if_pos hw9, if_pos (by omega : 8 ≤ q.w c)]; omega
  have hmul : 3 ≤ (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ q.w (q.c3 A) = 4).card *
      min 3 (max ((if 9 ≤ q.w c then q.a c else 0) + (if 8 ≤ q.w c then q.b c else 0)) (if q.a c = 2 then 1 else 0)) :=
    calc 3 = 1 * 3 := by norm_num
      _ ≤ _ := Nat.mul_le_mul hin4 hbf
  dsimp only [av, d2] at hd9 ⊢; omega
private lemma avail_ge2_of_d2_ge9_w8 {v : Fin 13} (hvP : v ∈ q.P) (h9 : 9 ≤ q.d2 v)
    {c : Fin 6} (hw8 : q.w c ≤ 8) (hvS : v ∉ q.S c) : 2 ≤ q.av v c := by
  by_cases h10 : 10 ≤ q.d2 v
  · have := q.avail_ge_sub v c hvS; omega
  · have hd9 : q.d2 v = 9 := by omega
    by_cases hw7 : q.w c ≤ 7
    · have := q.avail_ge_sub v c hvS; omega
    · have hw8e : q.w c = 8 := by omega
      have ha2 : q.a c = 2 := by have := q.hw_eq c; have := q.ha_le2 c; omega
      exact q.avail_ge2_of_d2_9_a2 hvP hd9 ha2 hw8e hvS
private structure G6 where
  x : C6
  hcA : x.cA = 20
  hcAv : x.cAv = 21
  hfix : x.fix_mask = ∅
  hsmax : ∀ v ∈ x.P, x.d2 v ≤ x.d2 x.s
namespace G6
variable (g : G6)
private lemma Light_Heavy_card : g.x.Hv.card + g.x.Lg.card = 6 := by
  have hd : Disjoint g.x.Hv g.x.Lg := dlp fun c h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  have hu : g.x.Hv ∪ g.x.Lg = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.x.w_ne5 c; omega
  rw [← cuod hd, hu, card_univ, Fintype.card_fin]
private lemma Light_bounds : 2 ≤ g.x.Lg.card ∧ g.x.Lg.card ≤ 4 := by
  have hHL := g.Light_Heavy_card
  have hdisj : Disjoint g.x.Hv g.x.Lg := dlp fun c h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  have hu : g.x.Hv ∪ g.x.Lg = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.x.w_ne5 c; omega
  have h2 : 2 ≤ g.x.Lg.card := by
    have hH_m : 2 * g.x.Hv.card ≤ ∑ c ∈ g.x.Hv, g.x.m c := by
      calc 2 * g.x.Hv.card = ∑ _c ∈ g.x.Hv, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => (g.x.m_ge2_iff c).mpr (mfp hc).2
    have hL_m : ∑ c ∈ g.x.Lg, g.x.m c = g.x.Lg.card := by
      calc _ = ∑ _c ∈ g.x.Lg, 1 := sum_congr rfl fun c hc => (g.x.m_eq1_iff c).mpr (mfp hc).2
        _ = _ := by simp
    have hsm := g.x.sum_m; rw [← hu, sum_union hdisj, hL_m] at hsm; omega
  have h4 : g.x.Lg.card ≤ 4 := by
    by_contra h5; push Not at h5
    have hsplit : (∑ c ∈ g.x.Hv, g.x.w c) + ∑ c ∈ g.x.Lg, g.x.w c = 35 := by
      rw [← sum_union hdisj, hu]; exact g.x.sum_w
    have hHle : ∑ c ∈ g.x.Hv, g.x.w c ≤ g.x.Hv.card * 13 := by
      calc _ ≤ ∑ _c ∈ g.x.Hv, 13 := sum_le_sum fun c _ => g.x.hw_le13 c
        _ = _ := by rw [sum_const, smul_eq_mul]
    have hLle : ∑ c ∈ g.x.Lg, g.x.w c ≤ g.x.Lg.card * 4 := by
      calc _ ≤ ∑ _c ∈ g.x.Lg, 4 := sum_le_sum fun c hc => (mfp hc).2
        _ = _ := by rw [sum_const, smul_eq_mul]
    omega
  exact ⟨h2, h4⟩
private lemma swap_nat {v : Fin 13} (hvP : v ∈ g.x.P) {c₁ c₂ : Fin 6}
    (hv1 : v ∈ g.x.A c₁) (hav2 : 1 ≤ g.x.av v c₂) (hv2 : v ∉ g.x.A c₂)
    (hcap : (g.x.A c₂).card + 1 ≤ g.x.cap c₂) :
    20 * (g.x.A c₁).card + 21 * g.x.av v c₂ ≤
      20 * ((g.x.A c₂).card + 1) + 21 * g.x.av v c₁ := by
  have hne : c₁ ≠ c₂ := fun h => hv2 (h ▸ hv1)
  have hsw := g.x.hswap v hvP c₁ c₂ hne (by simp [g.hfix]) (by simp [g.hfix]) hv1 hav2 hv2 hcap
  rw [g.hcA, g.hcAv] at hsw
  dsimp only [C6.av] at ⊢; omega
private lemma Ac_le3_of_not_mem {v : Fin 13} (hvP : v ∈ g.x.P) {c : Fin 6} (hvnot : v ∉ g.x.A c) :
    (g.x.A c).card ≤ g.x.P.card - 1 := by
  have hsub : g.x.A c ⊆ g.x.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.x.hAsub c hu⟩
  exact (clc hsub).trans (by rw [ceom hvP])
private lemma Ac_eq_erase_of_card3 {v : Fin 13} (hvP : v ∈ g.x.P) {c : Fin 6}
    (hvnot : v ∉ g.x.A c) (h3 : 3 ≤ (g.x.A c).card) :
    g.x.P.card = 4 ∧ g.x.A c = g.x.P.erase v := by
  have hsub : g.x.A c ⊆ g.x.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), g.x.hAsub c hu⟩
  have hP4 : g.x.P.card ≤ 4 := g.x.P_card_le4
  have her : (g.x.P.erase v).card = g.x.P.card - 1 := ceom hvP
  have hle := clc hsub
  have hPeq4 : g.x.P.card = 4 := by omega
  exact ⟨hPeq4, eoscl hsub (by omega)⟩
private lemma degR_add_light_le {R : Finset (Fin 6)} (hR : ∀ c ∈ R, 6 ≤ g.x.w c)
    {c : Fin 6} {b : ℕ} (hb2 : b ≤ 2) (hb_lt : b < (g.x.A c).card)
    {v : Fin 13} (hvA : v ∈ g.x.A c) (hvb : g.x.av v c + 1 ≤ g.x.dR R v + b) :
    g.x.dR R v + g.x.Lg.card ≤ g.x.need v + (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := by
  have hvP := g.x.hAsub c hvA
  have hLuse : g.x.Lg.filter (fun cL => v ∉ g.x.S cL) ⊆ univ.filter (fun c' : Fin 6 => v ∈ g.x.A c') := by
    intro cL hcL
    have hcLw := (mfp (mfp hcL).1).2
    have hvSL := (mfp hcL).2
    exact mfr ⟨mem_univ _, g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix hb2 hb_lt hvA hvb hcLw hvSL⟩
  have hRuse : R.filter (fun c' => v ∈ g.x.A c') ⊆ univ.filter (fun c' : Fin 6 => v ∈ g.x.A c') :=
    fun c' hc' => mfr ⟨mem_univ _, (mfp hc').2⟩
  have hdisj : Disjoint (R.filter fun c' => v ∈ g.x.A c') (g.x.Lg.filter fun cL => v ∉ g.x.S cL) :=
    dlp fun c' h1 h2 => by
      have := hR c' (mfp h1).1
      have := (mfp (mfp h2).1).2; omega
  have hcard : (R.filter fun c' => v ∈ g.x.A c').card + (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card ≤
      g.x.need v := by
    rw [← cuod hdisj]
    have hdeg := g.x.hAdeg v hvP; change (univ.filter fun c : Fin 6 => v ∈ g.x.A c).card = g.x.need v at hdeg
    rw [← hdeg]
    exact clc (union_subset hRuse hLuse)
  have hsplit := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
  dsimp only [C6.dR] at ⊢; omega
private lemma avail_ge_w3_multi {v : Fin 13} (hd4_0 : g.x.d4 v = 0)
    {c : Fin 6} (hw7 : 7 ≤ g.x.w c) (hvS : v ∉ g.x.S c) :
    g.x.d2 v + (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card * (if 8 ≤ g.x.w c then 2 else 1) ≤
      g.x.av v c + g.x.w c := by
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
  have hc3_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤
      (g.x.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.x.w (g.x.c3 A) = 3).card := by
    have hex : ∀ cL ∈ g.x.Lg.filter (fun cL => v ∈ g.x.S cL),
        ∃ A ∈ g.x.L3.attach.filter (fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ g.x.w (g.x.c3 A) = 3), g.x.c3 A = cL := by
      intro cL hcL
      have hcLw := (mfp (mfp hcL).1).2
      have hvSL := (mfp hcL).2
      have hw3 := g.x.w_eq3_of_mem_S_light_d4_0 hd4_0 hcLw hvSL
      rw [g.x.hS_def cL, mem_biUnion] at hvSL
      obtain ⟨A, hAf, hvA⟩ := hvSL
      have hc3A := (mfp hAf).2
      obtain ⟨X, hX⟩ := card_eq_one.mp (g.x.hlight_one cL (by omega))
      have hAX : A = X := mem_singleton.mp (hX ▸ hAf)
      have hSA : g.x.S cL = A.1 := by rw [g.x.hS_def cL, hX, singleton_biUnion, hAX]
      have hA3 : A.1.card = 3 := by rw [← hSA, ← g.x.hw_def cL, hw3]
      exact ⟨A, mfr ⟨mem_attach _ _, hvA, hA3, hc3A.symm ▸ hw3⟩, hc3A⟩
    choose f hf1 hf2 using fun (x : ↑(g.x.Lg.filter fun cL => v ∈ g.x.S cL)) => hex x.1 x.2
    have hfinj : Function.Injective f := fun x y h => Subtype.ext ((hf2 x).symm.trans (congrArg g.x.c3 h |>.trans (hf2 y)))
    calc _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := clc fun A hA => by obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact hf1 x
  have hmul := Nat.mul_le_mul hc3_le hbf
  dsimp only [C6.av, C6.d2] at ⊢; omega
private lemma avail_ge2_of_d2_8_two_light {v : Fin 13} (hvP : v ∈ g.x.P) (hd8 : g.x.d2 v = 8)
    (h2L : 2 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
    {c : Fin 6} (hw8 : g.x.w c ≤ 8) (hvS : v ∉ g.x.S c) :
    2 ≤ g.x.av v c := by
  by_cases hw6 : g.x.w c ≤ 6
  · have := g.x.avail_ge_sub v c hvS; omega
  · have hd4_0 : g.x.d4 v = 0 := by
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, _, _⟩ <;> omega
    have hb := g.avail_ge_w3_multi hd4_0 (by omega) hvS
    split_ifs at hb <;> omega
private lemma sum_m_Heavy : (∑ c ∈ g.x.Hv, g.x.m c) + g.x.Lg.card = 10 := by
  have hd : Disjoint g.x.Hv g.x.Lg := dlp fun c h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  have hu : g.x.Hv ∪ g.x.Lg = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := g.x.w_ne5 c; omega
  have hL : ∑ c ∈ g.x.Lg, g.x.m c = g.x.Lg.card := by
    calc _ = ∑ _c ∈ g.x.Lg, 1 := sum_congr rfl fun c hc => (g.x.m_eq1_iff c).mpr (mfp hc).2
      _ = _ := by simp
  have hsm := g.x.sum_m
  rw [← hu, sum_union hd, hL] at hsm; exact hsm
private lemma avail_le_d2_add_m_mul_d34 {v : Fin 13} {c : Fin 6} (hvS : v ∉ g.x.S c) :
    g.x.av v c + g.x.w c ≤ g.x.d2 v + g.x.m c * (g.x.d4 v + g.x.d3 v) := by
  let E2 := g.x.L.filter fun e => e.card = 2 ∧ v ∈ e
  let N2 := E2.biUnion fun e => e.erase v
  let Bv := g.x.L3.filter fun B => v ∈ B
  have hN2_card : N2.card = g.x.d2 v := by
    have hbij : ∀ e ∈ E2, ∃ u : Fin 13, e.erase v = {u} := fun e he => by
      have he2 := (mfp he).2.1; have hve := (mfp he).2.2
      exact card_eq_one.mp (by rw [ceom hve, he2])
    have hinj : ∀ e₁ ∈ E2, ∀ e₂ ∈ E2, e₁ ≠ e₂ → Disjoint (e₁.erase v) (e₂.erase v) := fun e₁ h1 e₂ h2 hne =>
      dlp fun u hu1 hu2 => by
        have hv1 := (mfp h1).2.2; have hv2 := (mfp h2).2.2
        have huv : u ≠ v := (mem_erase.mp hu1).1
        have hsub : ({u, v} : Block13) ⊆ e₁ ∩ e₂ := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨mem_of_mem_erase hu1, mem_of_mem_erase hu2⟩
          · exact mem_inter.mpr ⟨hv1, hv2⟩
        have hle1 := g.x.hlin e₁ (mfp h1).1 e₂ (mfp h2).1 hne
        have := (card_pair huv).symm.trans_le (clc hsub); omega
    rw [card_biUnion (fun e₁ h1 e₂ h2 hne => hinj e₁ h1 e₂ h2 hne)]
    calc ∑ e ∈ E2, (e.erase v).card = ∑ _e ∈ E2, 1 := sum_congr rfl fun e he => by
          rw [ceom (mfp he).2.2, (mfp he).2.1]
      _ = g.x.d2 v := by simp [E2, C6.d2]
  have hav_eq : g.x.av v c = (N2 \ g.x.S c).card := by
    have hbij : (E2.filter fun e => Disjoint e (g.x.S c)).card = (N2 \ g.x.S c).card := by
      refine card_bij (fun e he => ((card_eq_one.mp (by
          rw [ceom (mfp (mfp he).1).2.2,
              (mfp (mfp he).1).2.1] : (e.erase v).card = 1)).choose)) ?_ ?_ ?_
      · intro e he
        have heE := (mfp he).1; have hdisj := (mfp he).2
        have hu := (card_eq_one.mp (by rw [ceom (mfp heE).2.2, (mfp heE).2.1])).choose_spec
        have hmem : _ ∈ e.erase v := hu.symm ▸ mem_singleton_self _
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, heE, hmem⟩, fun hS => disjoint_left.mp hdisj (mem_of_mem_erase hmem) hS⟩
      · intro e₁ h1 e₂ h2 heq
        have he1 := (mfp h1).1; have he2 := (mfp h2).1
        have hu1 := (card_eq_one.mp (by rw [ceom (mfp he1).2.2, (mfp he1).2.1])).choose_spec
        have hu2 := (card_eq_one.mp (by rw [ceom (mfp he2).2.2, (mfp he2).2.1])).choose_spec
        have hm1 : _ ∈ e₁.erase v := hu1.symm ▸ mem_singleton_self _
        have hm2 : _ ∈ e₂.erase v := heq ▸ (hu2.symm ▸ mem_singleton_self _)
        by_contra hne
        have huv : _ ≠ v := (mem_erase.mp hm1).1
        have hsub : ({_, v} : Block13) ⊆ e₁ ∩ e₂ := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨mem_of_mem_erase hm1, mem_of_mem_erase hm2⟩
          · exact mem_inter.mpr ⟨(mfp he1).2.2, (mfp he2).2.2⟩
        have hle1 := g.x.hlin e₁ (mfp he1).1 e₂ (mfp he2).1 hne
        have := (card_pair huv).symm.trans_le (clc hsub); omega
      · intro u hu
        obtain ⟨huN, huS⟩ := mem_sdiff.mp hu
        obtain ⟨e, heE, hue⟩ := mem_biUnion.mp huN
        have hdisj : Disjoint e (g.x.S c) := dlp fun x hxe hxS => by
          by_cases hxv : x = v
          · exact hvS (hxv ▸ hxS)
          · have hxe' : x ∈ e.erase v := mem_erase.mpr ⟨hxv, hxe⟩
            have h1 : (e.erase v).card = 1 := by rw [ceom (mfp heE).2.2, (mfp heE).2.1]
            have hxu : x = u := by
              obtain ⟨y, hy⟩ := card_eq_one.mp h1
              exact (mem_singleton.mp (hy ▸ hxe')).trans (mem_singleton.mp (hy ▸ hue)).symm
            exact huS (hxu ▸ hxS)
        refine ⟨e, mfr ⟨heE, hdisj⟩, ?_⟩
        have hu1 := (card_eq_one.mp (by rw [ceom (mfp heE).2.2, (mfp heE).2.1])).choose_spec
        exact (mem_singleton.mp (hu1 ▸ hue)).symm
    exact hbij
  have hS_sub : g.x.S c \ N2 ⊆ (g.x.L3.attach.filter fun A => g.x.c3 A = c).biUnion fun A =>
      Bv.biUnion fun B => A.1 ∩ B := fun u hu => by
    obtain ⟨huS, huN⟩ := mem_sdiff.mp hu
    obtain ⟨A, hAf, huA⟩ := mem_biUnion.mp (g.x.hS_def c ▸ huS)
    have huv : u ≠ v := fun h => hvS (h ▸ huS)
    obtain ⟨B, hBL, hvB, huB⟩ := g.x.hcov v u huv.symm
    have hB3 : 3 ≤ B.card := by
      by_contra hlt
      have hB2 : B.card = 2 := by have := g.x.hsize B hBL; omega
      exact huN (mem_biUnion.mpr ⟨B, mfr ⟨hBL, hB2, hvB⟩, mem_erase.mpr ⟨huv, huB⟩⟩)
    exact mem_biUnion.mpr ⟨A, hAf, mem_biUnion.mpr ⟨B, mfr ⟨g.x.hL3_def ▸ mfr ⟨hBL, hB3⟩, hvB⟩,
      mem_inter.mpr ⟨huA, huB⟩⟩⟩
  have hBv_card : Bv.card = g.x.d4 v + g.x.d3 v := by
    have hu : Bv = (g.x.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (g.x.L.filter fun b => b.card = 3 ∧ v ∈ b) := by
      ext b; simp only [Bv, g.x.hL3_def, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨hbL, hb3⟩, hvb⟩; have := g.x.hb4 b hbL
        by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
      · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
    have hd : Disjoint (g.x.L.filter fun b => b.card = 4 ∧ v ∈ b) (g.x.L.filter fun b => b.card = 3 ∧ v ∈ b) :=
      dlp fun b h1 h2 => by have := (mfp h1).2.1; have := (mfp h2).2.1; omega
    rw [hu, cuod hd]
  have hm_card : (g.x.L3.attach.filter fun A => g.x.c3 A = c).card = g.x.m c := by
    dsimp only [C6.m]; rw [g.x.ha_def c, g.x.hb_def c]
    exact color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c
  have hS_diff_le : (g.x.S c \ N2).card ≤ g.x.m c * (g.x.d4 v + g.x.d3 v) := by
    calc (g.x.S c \ N2).card
        ≤ ((g.x.L3.attach.filter fun A => g.x.c3 A = c).biUnion fun A => Bv.biUnion fun B => A.1 ∩ B).card :=
          clc hS_sub
      _ ≤ ∑ A ∈ g.x.L3.attach.filter (fun A => g.x.c3 A = c), (Bv.biUnion fun B => A.1 ∩ B).card :=
          card_biUnion_le
      _ ≤ ∑ _A ∈ g.x.L3.attach.filter (fun A => g.x.c3 A = c), Bv.card := sum_le_sum fun A hAf => by
          calc (Bv.biUnion fun B => A.1 ∩ B).card ≤ ∑ B ∈ Bv, (A.1 ∩ B).card := card_biUnion_le
            _ ≤ ∑ _B ∈ Bv, 1 := sum_le_sum fun B hB => by
                have hne : A.1 ≠ B := fun heq => hvS (g.x.hS_def c ▸ mem_biUnion.mpr ⟨A, hAf, heq ▸ (mfp hB).2⟩)
                let X : Block13 := A.1
                have hX3 : X ∈ g.x.L3 := A.2
                have hB3 : B ∈ g.x.L3 := (mfp hB).1
                rw [g.x.hL3_def] at hX3 hB3
                exact g.x.hlin X (mfp hX3).1 B (mfp hB3).1 hne
            _ = Bv.card := by simp
      _ = g.x.m c * (g.x.d4 v + g.x.d3 v) := by rw [sum_const, smul_eq_mul, hm_card, hBv_card]
  have hsp1 := csaci N2 (g.x.S c)
  have hsp2 := csaci (g.x.S c) N2
  rw [inter_comm] at hsp2
  have hwc := g.x.hw_def c
  omega
private lemma R_Light4_char {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c) (hL4 : g.x.Lg.card = 4) :
    ∃ c₀, R = {c₀} ∧ g.x.w c₀ = 11 ∧ (g.x.PR R).card = 2 := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hP4 := g.x.P_card_le4
  have hchar_c : ∀ c ∈ R, g.x.w c = 11 ∧ (g.x.A c).card = 2 ∧
      ∀ u ∈ g.x.A c, g.x.dR R u = 1 ∧ g.x.d4 u = 0 := fun c hcR => by
    have hwc6 : 6 ≤ g.x.w c := hR_heavy c hcR
    have hwc11 : g.x.w c ≤ 11 := g.x.w_le11_of_A_ne (g.x.A_nonempty_of_stuck hcR (hstuck c hcR))
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    let Bc := (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b
    have hAc_le4 : (g.x.A c).card ≤ 4 := (clc (g.x.hAsub c)).trans hP4
    have hb_le2 : b ≤ 2 := by
      by_contra hgt
      have hb3 : b = 3 := by omega
      have hAc4 : (g.x.A c).card = 4 := by omega
      have hP4_eq : g.x.P.card = 4 := by
        have hle := clc (g.x.hAsub c); change (g.x.A c).card ≤ g.x.P.card at hle; omega
      have hBc_eqP : Bc = g.x.P := eoscl ((fs _ _).trans (g.x.hAsub c)) (by change b + 1 ≤ Bc.card at hb_ge; omega)
      have hwc9 : g.x.w c ≤ 9 := by have := g.x.hAcap c; omega
      have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
      have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.x.P.filter fun v => ¬ g.x.d4 v = 0).card)
      have huP := (mfp hu).1; have hu4ne := (mfp hu).2
      have hu_d9 : g.x.d4 u = 1 ∧ g.x.d3 u = 0 ∧ g.x.d2 u = 9 := by
        rcases g.x.P_bounds.2.2.1 u huP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, b, d⟩ | ⟨a, _, _⟩ <;> omega
      have huBc : u ∈ Bc := by rw [hBc_eqP]; exact huP
      have huA := (mfp huBc).1; have hub := (mfp huBc).2
      have huL : ∀ cL ∈ g.x.Lg, u ∉ g.x.S cL → u ∈ g.x.A cL := fun cL hcL huSL => by
        by_contra hnot
        have havL : 5 ≤ g.x.av u cL := by have := g.x.avail_ge_sub u cL huSL; have := (mfp hcL).2; omega
        have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem huP hnot).trans (by omega)
        have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
        have hR2 : g.x.dR R u ≤ 2 := by
          have := g.Light_Heavy_card
          calc g.x.dR R u ≤ R.card := clc (fs _ _)
            _ ≤ g.x.Hv.card := clc fun x hx => mfr ⟨mem_univ _, hR_heavy x hx⟩
            _ = 2 := by omega
        have hsw := g.swap_nat huP huA (by omega) hnot hcapL
        rw [hAc4] at hsw; omega
      have hdisj : Disjoint ({c} : Finset (Fin 6)) (g.x.Lg.filter fun cL => u ∉ g.x.S cL) :=
        dlp fun x h1 h2 => by
          rw [mem_singleton.mp h1] at *; have := (mfp (mfp h2).1).2; omega
      have hsubA : ({c} : Finset (Fin 6)) ∪ (g.x.Lg.filter fun cL => u ∉ g.x.S cL) ⊆
          univ.filter fun x => u ∈ g.x.A x := union_subset
        (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx).symm ▸ huA⟩)
        (fun cL hcL => mfr ⟨mem_univ _, huL cL (mfp hcL).1 (mfp hcL).2⟩)
      have hleA := clc hsubA
      have hdeg := g.x.hAdeg u huP; change (univ.filter fun x : Fin 6 => u ∈ g.x.A x).card = g.x.need u at hdeg
      rw [cuod hdisj, card_singleton, hdeg] at hleA
      have hspL := cfacfn (s := g.x.Lg) (p := fun cL => u ∈ g.x.S cL)
      have hinS_le : (g.x.Lg.filter fun cL => u ∈ g.x.S cL).card ≤ 1 := by
        have := g.x.inS_card u
        exact (clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩).trans (by omega)
      dsimp only [C6.need] at hleA; split_ifs at hleA <;> omega
    have hall : ∀ v ∈ Bc, g.x.dR R v = 1 ∧ g.x.d4 v = 0 ∧ (v = g.x.s ∨ g.x.w c = 11) := fun v hv => by
      have hvA := (mfp hv).1; have hvb := (mfp hv).2
      have hvP := g.x.hAsub c hvA
      have hvS := g.x.not_mem_S_of_mem_A hvA
      have hdeg1 : 1 ≤ g.x.dR R v := g.x.degR_pos_of_mem_A hcR hvA
      have hvL : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
        g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix hb_le2 hb_lt hvA hvb (mfp hcL).2 hvSL
      have hdisj : Disjoint (R.filter fun x => v ∈ g.x.A x) (g.x.Lg.filter fun cL => v ∉ g.x.S cL) :=
        dlp fun x h1 h2 => by
          have := hR_heavy x (mfp h1).1; have := (mfp (mfp h2).1).2; omega
      have hsubA : (R.filter fun x => v ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => v ∉ g.x.S cL) ⊆
          univ.filter fun x => v ∈ g.x.A x := union_subset
        (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
        (fun cL hcL => mfr ⟨mem_univ _, hvL cL (mfp hcL).1 (mfp hcL).2⟩)
      have hleA := clc hsubA
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
      rw [cuod hdisj, hdeg] at hleA
      have hsp := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
      have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
        rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
      change g.x.dR R v + _ ≤ _ at hleA
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
      · have hvs := g.x.hs00 v hvP h12
        dsimp only [C6.need] at hleA; rw [if_pos hvs, h12] at hleA
        exact ⟨by omega, h4, Or.inl hvs⟩
      · have h1L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1 ∧ g.x.dR R v = 1 := by
          dsimp only [C6.need] at hleA; split_ifs at hleA <;> omega
        have hcap := g.x.hAcap c
        refine ⟨h1L.2, h4, Or.inr ?_⟩
        by_contra hne11
        by_cases hw6e : g.x.w c = 6
        · have := g.x.avail_ge_sub v c hvS; omega
        · have hb := g.avail_ge_w3_multi h4 (by omega) hvS; rw [h1L.1] at hb; split_ifs at hb <;> omega
      · exfalso; dsimp only [C6.need] at hleA; split_ifs at hleA <;> omega
      · exfalso; dsimp only [C6.need] at hleA; split_ifs at hleA <;> omega
    have hb_ge' : b + 1 ≤ Bc.card := hb_ge
    have hb_pos : 1 ≤ b := by
      by_contra h0; push Not at h0
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < Bc.card)
      have hvA := (mfp hv).1; have hvb := (mfp hv).2
      have h1 := (hall v hv).1; have hav1 : 1 ≤ g.x.av v c := g.x.hAval c v hvA; omega
    have hwc11_eq : g.x.w c = 11 := by
      by_contra hne11
      have hsub : Bc ⊆ {g.x.s} := fun v hv => mem_singleton.mpr ((hall v hv).2.2.resolve_right hne11)
      have := (clc hsub).trans (by rw [card_singleton]); omega
    have hcap2 : (g.x.A c).card ≤ 2 := by have := g.x.hAcap c; omega
    have hAc2 : (g.x.A c).card = 2 := by omega
    have hBc_eq : Bc = g.x.A c := eoscl (fs _ _) (by omega)
    exact ⟨hwc11_eq, hAc2, fun u hu => by have h := hall u (hBc_eq.symm ▸ hu); exact ⟨h.1, h.2.1⟩⟩
  by_cases hR1 : R.card = 1
  · obtain ⟨c₀, rfl⟩ := card_eq_one.mp hR1
    have hc := hchar_c c₀ (mem_singleton_self c₀)
    exact ⟨c₀, rfl, hc.1, by dsimp only [C6.PR]; rw [singleton_biUnion]; exact hc.2.1⟩
  · exfalso
    obtain ⟨c₁, hc1R, c₂, hc2R, hc12⟩ := one_lt_card.mp (by have := card_pos.mpr hRne; omega : 1 < R.card)
    have h1 := hchar_c c₁ hc1R; have h2 := hchar_c c₂ hc2R
    have hdisj : Disjoint (g.x.A c₁) (g.x.A c₂) := dlp fun u hu1 hu2 => by
      have h2d : 2 ≤ g.x.dR R u := (card_pair hc12).symm.trans_le (clc fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mfr ⟨hc1R, hu1⟩
        · exact mfr ⟨hc2R, hu2⟩)
      have := (h1.2.2 u hu1).1; omega
    have hu4 : (g.x.A c₁ ∪ g.x.A c₂).card = 4 := by rw [cuod hdisj, h1.2.1, h2.2.1]
    have hsub0 : g.x.A c₁ ∪ g.x.A c₂ ⊆ g.x.P.filter fun u => g.x.d4 u = 0 := fun u hu => by
      rcases mem_union.mp hu with h | h
      · exact mfr ⟨g.x.hAsub c₁ h, (h1.2.2 u h).2⟩
      · exact mfr ⟨g.x.hAsub c₂ h, (h2.2.2 u h).2⟩
    have hP4_eq : g.x.P.card = 4 := by
      have := clc (hsub0.trans (fs _ _)); omega
    have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
    have := clc hsub0; omega
private lemma pr1_ok_10 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    {v₀ : Fin 13} (hPR1 : g.x.PR R = {v₀}) :
    ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → v₀ ∈ g.x.A c₁ → v₀ ∈ g.x.A c₂ →
      g.x.dR R v₀ ≤
        ((((g.x.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ g.x.S c₁) ∪
         (((g.x.L.filter fun e => e.card = 2 ∧ v₀ ∈ e).biUnion fun e => e.erase v₀) \ g.x.S c₂)).card := by
  intro c₁ hc1R c₂ hc2R hne hv1 hv2
  have hu := avail_union_pair_bound g.x.L g.x.L3 g.x.hL3_def g.x.hlin g.x.c3 g.x.S g.x.hS_def v₀ c₁ c₂ hne
  have hm1 : (g.x.L3.attach.filter fun A => g.x.c3 A = c₁).card = g.x.m c₁ := by
    dsimp only [C6.m]; rw [g.x.ha_def c₁, g.x.hb_def c₁]
    exact color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c₁
  have hm2 : (g.x.L3.attach.filter fun A => g.x.c3 A = c₂).card = g.x.m c₂ := by
    dsimp only [C6.m]; rw [g.x.ha_def c₂, g.x.hb_def c₂]
    exact color_block_count_eq_a_add_b g.x.L g.x.L3 g.x.hL3_def g.x.hb4 g.x.c3 c₂
  rw [hm1, hm2] at hu
  suffices h : g.x.dR R v₀ + g.x.m c₁ * g.x.m c₂ ≤ g.x.d2 v₀ by dsimp only [C6.d2] at h; omega
  by_contra hlt
  have hv₀P : v₀ ∈ g.x.P := g.x.hAsub c₁ hv1
  have h8 : 8 ≤ g.x.d2 v₀ := (mfp hv₀P).2
  have hdeg_le : g.x.dR R v₀ ≤ g.x.need v₀ := g.x.degR_le_need R hv₀P
  have hneed_le : g.x.need v₀ ≤ g.x.d2 v₀ - 6 := by dsimp only [C6.need]; split_ifs <;> omega
  have hm1_le3 : g.x.m c₁ ≤ 3 := g.x.m_le3_of_A_ne ⟨v₀, hv1⟩
  have hm2_le3 : g.x.m c₂ ≤ 3 := g.x.m_le3_of_A_ne ⟨v₀, hv2⟩
  have hm12_eq3 : g.x.m c₁ = 3 ∧ g.x.m c₂ = 3 := by
    constructor <;> by_contra hne3
    · have : g.x.m c₁ * g.x.m c₂ ≤ 6 := Nat.mul_le_mul (show g.x.m c₁ ≤ 2 by omega) hm2_le3; omega
    · have : g.x.m c₁ * g.x.m c₂ ≤ 6 := Nat.mul_le_mul hm1_le3 (show g.x.m c₂ ≤ 2 by omega); omega
  have hL4 : g.x.Lg.card = 4 := by
    have hsm := g.x.sum_m
    have hsp : ∑ c : Fin 6, g.x.m c = g.x.m c₁ + g.x.m c₂ + ∑ c ∈ (univ.erase c₁).erase c₂, g.x.m c := by
      rw [← add_sum_erase univ g.x.m (mem_univ c₁), ← add_sum_erase (univ.erase c₁) g.x.m (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩)]; omega
    have hrest4 : ((univ.erase c₁).erase c₂).card = 4 := by
      rw [ceom (mem_erase.mpr ⟨hne.symm, mem_univ c₂⟩), ceom (mem_univ c₁), card_univ, Fintype.card_fin]
    have hrest_eq1 : ∀ c ∈ (univ.erase c₁).erase c₂, g.x.m c = 1 := fun c hc => by
      have hge1 := g.x.m_ge1 c
      have hadd := add_sum_erase ((univ.erase c₁).erase c₂) g.x.m hc
      have her3 : (((univ.erase c₁).erase c₂).erase c).card = 3 := by rw [ceom hc, hrest4]
      have hge3 : 3 ≤ ∑ x ∈ ((univ.erase c₁).erase c₂).erase c, g.x.m x := by
        calc 3 = ∑ _x ∈ ((univ.erase c₁).erase c₂).erase c, 1 := by simp [her3]
          _ ≤ _ := sum_le_sum fun x _ => g.x.m_ge1 x
      omega
    have hLeq : g.x.Lg = (univ.erase c₁).erase c₂ := by
      ext c; simp only [C6.Lg, mem_filter, mem_univ, true_and, mem_erase, and_true]
      constructor
      · intro hw4; have hm1c := (g.x.m_eq1_iff c).mpr hw4
        exact ⟨fun h => by rw [h] at hm1c; omega, fun h => by rw [h] at hm1c; omega⟩
      · rintro ⟨h2, h1⟩; exact (g.x.m_eq1_iff c).mp (hrest_eq1 c (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, mem_univ c⟩⟩))
    rw [hLeq, hrest4]
  obtain ⟨_, _, _, h2⟩ := g.R_Light4_char ⟨c₁, hc1R⟩ hstuck hL4
  rw [hPR1, card_singleton] at h2; omega
private lemma heavy_profile_of_Light2_10 (hL2 : g.x.Lg.card = 2) :
    g.x.Hv = {0, 1, 2, 3} ∧ g.x.Lg = {4, 5} ∧
    ∀ c ∈ g.x.Hv, g.x.m c = 2 ∧ g.x.w c ≤ 8 ∧ 4 ≤ g.x.cap c := by
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  have hw3_ge6 : 6 ≤ g.x.w 3 := by
    by_contra hlt
    have hw3_4 : g.x.w 3 ≤ 4 := by have := g.x.w_ne5 3; omega
    have hsub : ({3, 4, 5} : Finset (Fin 6)) ⊆ g.x.Lg := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;>
        exact mfr ⟨mem_univ _, (g.x.hw_sort 3 _ (by decide)).trans hw3_4⟩
    have h3 : 3 ≤ g.x.Lg.card := (by decide : 3 = ({3, 4, 5} : Finset (Fin 6)).card).trans_le (clc hsub)
    omega
  have hw4_le4 : g.x.w 4 ≤ 4 := by
    by_contra hgt
    have hw4_6 : 6 ≤ g.x.w 4 := by have := g.x.w_ne5 4; omega
    have hsub : ({0, 1, 2, 3, 4} : Finset (Fin 6)) ⊆ g.x.Hv := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;>
        exact mfr ⟨mem_univ _, hw4_6.trans (g.x.hw_sort _ 4 (by decide))⟩
    have h5 : 5 ≤ g.x.Hv.card := (by decide : 5 = ({0, 1, 2, 3, 4} : Finset (Fin 6)).card).trans_le (clc hsub)
    omega
  have hH_eq : g.x.Hv = {0, 1, 2, 3} := by
    ext c; simp only [C6.Hv, mem_filter, mem_univ, true_and]
    fin_cases c <;> dsimp only
    · exact iff_of_true (hw3_ge6.trans (g.x.hw_sort 0 3 (by decide))) (by decide)
    · exact iff_of_true (hw3_ge6.trans (g.x.hw_sort 1 3 (by decide))) (by decide)
    · exact iff_of_true (hw3_ge6.trans (g.x.hw_sort 2 3 (by decide))) (by decide)
    · exact iff_of_true hw3_ge6 (by decide)
    · exact iff_of_false (by change ¬ 6 ≤ g.x.w 4; omega) (by decide)
    · exact iff_of_false (by change ¬ 6 ≤ g.x.w 5; have := g.x.hw_sort 4 5 (by decide); omega) (by decide)
  have hL_eq : g.x.Lg = {4, 5} := by
    ext c; simp only [C6.Lg, mem_filter, mem_univ, true_and]
    fin_cases c <;> dsimp only
    · exact iff_of_false (by change ¬ g.x.w 0 ≤ 4; have := hw3_ge6.trans (g.x.hw_sort 0 3 (by decide)); omega) (by decide)
    · exact iff_of_false (by change ¬ g.x.w 1 ≤ 4; have := hw3_ge6.trans (g.x.hw_sort 1 3 (by decide)); omega) (by decide)
    · exact iff_of_false (by change ¬ g.x.w 2 ≤ 4; have := hw3_ge6.trans (g.x.hw_sort 2 3 (by decide)); omega) (by decide)
    · exact iff_of_false (by change ¬ g.x.w 3 ≤ 4; omega) (by decide)
    · exact iff_of_true hw4_le4 (by decide)
    · exact iff_of_true ((g.x.hw_sort 4 5 (by decide)).trans hw4_le4) (by decide)
  refine ⟨hH_eq, hL_eq, fun c hcH => ?_⟩
  have her : (g.x.Hv.erase c).card = 3 := by rw [ceom hcH]; omega
  have hge6 : 6 ≤ ∑ x ∈ g.x.Hv.erase c, g.x.m x := by
    calc 6 = ∑ _x ∈ g.x.Hv.erase c, 2 := by simp [her]
      _ ≤ _ := sum_le_sum fun x hx => (g.x.m_ge2_iff x).mpr (mfp (mem_of_mem_erase hx)).2
  have hadd := add_sum_erase g.x.Hv g.x.m hcH
  have hm2 : g.x.m c = 2 := by have := (g.x.m_ge2_iff c).mpr (mfp hcH).2; omega
  have hw8 : g.x.w c ≤ 8 := by dsimp only [C6.m] at hm2; have := g.x.hw_eq c; have := g.x.ha_le2 c; omega
  exact ⟨hm2, hw8, by dsimp only [C6.cap]; omega⟩
private lemma heavy_profile_of_Light3_10 (hL3 : g.x.Lg.card = 3) :
    g.x.Hv = {0, 1, 2} ∧ g.x.Lg = {3, 4, 5} ∧
    g.x.m 0 = 3 ∧ 9 ≤ g.x.w 0 ∧ g.x.w 0 ≤ 11 ∧
    ∀ c ∈ ({1, 2} : Finset (Fin 6)), g.x.m c = 2 ∧ g.x.w c ≤ 8 ∧ 4 ≤ g.x.cap c := by
  have hHL := g.Light_Heavy_card
  have hsm := g.sum_m_Heavy
  have hw2_ge6 : 6 ≤ g.x.w 2 := by
    by_contra hlt
    have hw2_4 : g.x.w 2 ≤ 4 := by have := g.x.w_ne5 2; omega
    have hsub : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ g.x.Lg := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact mfr ⟨mem_univ _, (g.x.hw_sort 2 _ (by decide)).trans hw2_4⟩
    have h4 : 4 ≤ g.x.Lg.card := (by decide : 4 = ({2, 3, 4, 5} : Finset (Fin 6)).card).trans_le (clc hsub)
    omega
  have hw3_le4 : g.x.w 3 ≤ 4 := by
    by_contra hgt
    have hw3_6 : 6 ≤ g.x.w 3 := by have := g.x.w_ne5 3; omega
    have hsub : ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ g.x.Hv := by
      intro c hc; simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;>
        exact mfr ⟨mem_univ _, hw3_6.trans (g.x.hw_sort _ 3 (by decide))⟩
    have h4 : 4 ≤ g.x.Hv.card := (by decide : 4 = ({0, 1, 2, 3} : Finset (Fin 6)).card).trans_le (clc hsub)
    omega
  have hH_eq : g.x.Hv = {0, 1, 2} := by
    ext c; simp only [C6.Hv, mem_filter, mem_univ, true_and]
    fin_cases c <;> dsimp only
    · exact iff_of_true (hw2_ge6.trans (g.x.hw_sort 0 2 (by decide))) (by decide)
    · exact iff_of_true (hw2_ge6.trans (g.x.hw_sort 1 2 (by decide))) (by decide)
    · exact iff_of_true hw2_ge6 (by decide)
    · exact iff_of_false (by change ¬ 6 ≤ g.x.w 3; omega) (by decide)
    · exact iff_of_false (by change ¬ 6 ≤ g.x.w 4; have := g.x.hw_sort 3 4 (by decide); omega) (by decide)
    · exact iff_of_false (by change ¬ 6 ≤ g.x.w 5; have := g.x.hw_sort 3 5 (by decide); omega) (by decide)
  have hL_eq : g.x.Lg = {3, 4, 5} := by
    ext c; simp only [C6.Lg, mem_filter, mem_univ, true_and]
    fin_cases c <;> dsimp only
    · exact iff_of_false (by change ¬ g.x.w 0 ≤ 4; have := hw2_ge6.trans (g.x.hw_sort 0 2 (by decide)); omega) (by decide)
    · exact iff_of_false (by change ¬ g.x.w 1 ≤ 4; have := hw2_ge6.trans (g.x.hw_sort 1 2 (by decide)); omega) (by decide)
    · exact iff_of_false (by change ¬ g.x.w 2 ≤ 4; omega) (by decide)
    · exact iff_of_true hw3_le4 (by decide)
    · exact iff_of_true ((g.x.hw_sort 3 4 (by decide)).trans hw3_le4) (by decide)
    · exact iff_of_true ((g.x.hw_sort 3 5 (by decide)).trans hw3_le4) (by decide)
  have hsm3 : g.x.m 0 + g.x.m 1 + g.x.m 2 = 7 := by
    rw [hH_eq] at hsm; simp only [sum_insert, mem_insert, mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true, sum_singleton] at hsm; omega
  have hm0_ge : 2 ≤ g.x.m 0 := (g.x.m_ge2_iff 0).mpr (hw2_ge6.trans (g.x.hw_sort 0 2 (by decide)))
  have hm1_ge : 2 ≤ g.x.m 1 := (g.x.m_ge2_iff 1).mpr (hw2_ge6.trans (g.x.hw_sort 1 2 (by decide)))
  have hm2_ge : 2 ≤ g.x.m 2 := (g.x.m_ge2_iff 2).mpr hw2_ge6
  have hex3 : ∃ c ∈ ({0, 1, 2} : Finset (Fin 6)), 3 ≤ g.x.m c := by
    by_contra hall; push Not at hall
    have := hall 0 (by decide); have := hall 1 (by decide); have := hall 2 (by decide); omega
  obtain ⟨c3, _, hm3⟩ := hex3
  have hw3_9 : 9 ≤ g.x.w c3 := by dsimp only [C6.m] at hm3; have := g.x.hw_eq c3; omega
  have hw0_9 : 9 ≤ g.x.w 0 := hw3_9.trans (g.x.hw_sort 0 c3 (Fin.zero_le c3))
  have hm0_3 : g.x.m 0 = 3 := by
    have : 3 ≤ g.x.m 0 := by dsimp only [C6.m]; have := g.x.hw_eq 0; have := g.x.ha_le2 0; omega
    omega
  have hw0_11 : g.x.w 0 ≤ 11 := by dsimp only [C6.m] at hm0_3; have := g.x.hw_eq 0; have := g.x.ha_le2 0; omega
  refine ⟨hH_eq, hL_eq, hm0_3, hw0_9, hw0_11, fun c hc => ?_⟩
  have hmc2 : g.x.m c = 2 := by
    simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;> omega
  have hwc8 : g.x.w c ≤ 8 := by dsimp only [C6.m] at hmc2; have := g.x.hw_eq c; have := g.x.ha_le2 c; omega
  exact ⟨hmc2, hwc8, by dsimp only [C6.cap]; omega⟩
private lemma no_tight_w8_L2 {v : Fin 13} (hvP : v ∈ g.x.P) {c : Fin 6}
    (hw6 : 6 ≤ g.x.w c) (hw8 : g.x.w c ≤ 8) (hvS : v ∉ g.x.S c)
    (htight : g.x.av v c + 3 ≤ g.x.need v + (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card) :
    False := by
  have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
    rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
  have hav_sub := g.x.avail_ge_sub v c hvS
  rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
  · dsimp only [C6.need] at htight; split_ifs at htight <;> omega
  · by_cases hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
    · dsimp only [C6.need] at htight; split_ifs at htight <;> omega
    · have hav4 : 4 ≤ g.x.av v c := by
        by_cases hw6e : g.x.w c = 6
        · omega
        · have hb := g.avail_ge_w3_multi h4 (by omega) hvS; split_ifs at hb <;> omega
      dsimp only [C6.need] at htight; split_ifs at htight <;> omega
  · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw8 hvS
    dsimp only [C6.need] at htight; split_ifs at htight <;> omega
  · by_cases hL2 : 2 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card
    · have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8 hL2 hw8 hvS
      dsimp only [C6.need] at htight; split_ifs at htight <;> omega
    · have hav1 : 1 ≤ g.x.av v c := by
        by_cases hw7 : g.x.w c ≤ 7
        · omega
        · by_cases hL1 : 1 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card
          · have hb := g.avail_ge_w3_multi h4 (by omega) hvS; split_ifs at hb <;> omega
          · dsimp only [C6.need] at htight; split_ifs at htight <;> omega
      dsimp only [C6.need] at htight; split_ifs at htight <;> omega
private lemma avail_ge2_of_w8_stuck {R : Finset (Fin 6)} (hR_heavy : ∀ x ∈ R, 6 ≤ g.x.w x)
    {c : Fin 6} (hcR : c ∈ R) (hw8 : g.x.w c ≤ 8)
    {b : ℕ} (hb2 : b ≤ 2) (hb_lt : b < (g.x.A c).card)
    {v : Fin 13} (hvA : v ∈ g.x.A c) (hvb : g.x.av v c + 1 ≤ g.x.dR R v + b) :
    2 ≤ g.x.av v c := by
  have hvP := g.x.hAsub c hvA
  have hvS := g.x.not_mem_S_of_mem_A hvA
  have hwc6 := hR_heavy c hcR
  have hav_sub := g.x.avail_ge_sub v c hvS
  have hdl := g.degR_add_light_le hR_heavy hb2 hb_lt hvA hvb
  have hL2 := g.Light_bounds.1
  have hdeg1 := g.x.degR_pos_of_mem_A hcR hvA
  rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4, h3, h12⟩ | ⟨h4, h3, h10⟩ | ⟨h4, h3, h9⟩ | ⟨h4, h3, h8⟩
  · omega
  · omega
  · exact g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw8 hvS
  · have hL_ge1 : 1 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := by
      dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    by_cases hw6e : g.x.w c = 6
    · omega
    · have hb := g.avail_ge_w3_multi h4 (by omega) hvS; split_ifs at hb <;> omega
private lemma pr2_gen_partA_10 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    {c₀ : Fin 6} (hR : R = {c₀}) (hPR2 : (g.x.PR R).card = 2) :
    g.x.w c₀ = 11 := by
  have hc0R : c₀ ∈ R := hR ▸ mem_singleton_self c₀
  have hR_heavy := g.x.no_light_in_R hstuck
  have hw6 : 6 ≤ g.x.w c₀ := hR_heavy c₀ hc0R
  have hAc0_eq : g.x.A c₀ = g.x.PR R := by dsimp only [C6.PR]; rw [hR, singleton_biUnion]
  have hAc0_2 : (g.x.A c₀).card = 2 := hAc0_eq.symm ▸ hPR2
  have hw_le11 : g.x.w c₀ ≤ 11 := g.x.w_le11_of_A_ne (card_pos.mp (by omega))
  by_contra hne11
  have hw_le10 : g.x.w c₀ ≤ 10 := by omega
  have hdeg1 : ∀ v ∈ g.x.A c₀, g.x.dR R v = 1 := fun v hv => by
    dsimp only [C6.dR]; rw [hR, filter_singleton, if_pos hv, card_singleton]
  obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hc0R (hstuck c₀ hc0R)
  have hb1 : b = 1 := by
    by_contra hne1
    have hb0 : b = 0 := by omega
    rw [hb0] at hb_ge
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c₀).filter fun v => g.x.av v c₀ + 1 ≤ g.x.dR R v + 0).card)
    have hvA := (mfp hv).1; have hvb := (mfp hv).2
    have := hdeg1 v hvA; have hav1 : 1 ≤ g.x.av v c₀ := g.x.hAval c₀ v hvA; omega
  rw [hb1] at hb_ge hb_lt
  have hB_eq : ((g.x.A c₀).filter fun v => g.x.av v c₀ + 1 ≤ g.x.dR R v + 1) = g.x.A c₀ :=
    eoscl (fs _ _) (by omega)
  have hav_eq1 : ∀ v ∈ g.x.A c₀, g.x.av v c₀ = 1 := fun v hv => by
    have hvm : v ∈ (g.x.A c₀).filter fun v => g.x.av v c₀ + 1 ≤ g.x.dR R v + 1 := hB_eq.symm ▸ hv
    have := (mfp hvm).2; have := hdeg1 v hv; have hav1 : 1 ≤ g.x.av v c₀ := g.x.hAval c₀ v hv; omega
  have ⟨hL2, hL4⟩ := g.Light_bounds
  by_cases h4 : g.x.Lg.card = 4
  · obtain ⟨c', hR', hw11', _⟩ := g.R_Light4_char ⟨c₀, hc0R⟩ hstuck h4
    have hce : c₀ = c' := mem_singleton.mp (hR' ▸ hc0R); rw [hce] at hw_le10; omega
  · by_cases h2 : g.x.Lg.card = 2
    · obtain ⟨_, _, hH2⟩ := g.heavy_profile_of_Light2_10 h2
      have hw8 := (hH2 c₀ (mfr ⟨mem_univ c₀, hw6⟩)).2.1
      obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < (g.x.A c₀).card)
      have hav2 := g.avail_ge2_of_w8_stuck hR_heavy hc0R hw8 (b := 1) (by omega) hb_lt hvA (by have := hdeg1 v hvA; have := hav_eq1 v hvA; omega)
      have := hav_eq1 v hvA; omega
    · have h3 : g.x.Lg.card = 3 := by omega
      obtain ⟨hH_eq, _, _, hw0_9, _, h12⟩ := g.heavy_profile_of_Light3_10 h3
      by_cases hc0_0 : c₀ = 0
      ·
        have hall10 : ∀ v ∈ g.x.A c₀, g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ g.x.d3 v = 1 ∧
            v ∉ g.x.A 1 ∧ v ∉ g.x.A 2 := fun v hvA => by
          have hvP := g.x.hAsub c₀ hvA
          have hvS := g.x.not_mem_S_of_mem_A hvA
          have hav1 := hav_eq1 v hvA
          have hvb : g.x.av v c₀ + 1 ≤ g.x.dR R v + 1 := by have := hdeg1 v hvA; omega
          have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) hb_lt hvA hvb
          rw [h3, hdeg1 v hvA] at hdl
          have hLuse : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
            g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 1) (by omega) hb_lt hvA hvb (mfp hcL).2 hvSL
          have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
            rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
          have hsp := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
          have hwc9 : 9 ≤ g.x.w c₀ := hc0_0 ▸ hw0_9
          have h10 : g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ g.x.d3 v = 1 ∧
              (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0 ∧ g.x.need v = 4 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
            · have := g.x.avail_ge_sub v c₀ hvS; omega
            · by_cases h0L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
              · dsimp only [C6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
              · have hb := g.avail_ge_w3_multi h4' (by omega) hvS
                have hm3 : 3 ≤ g.x.m c₀ := by dsimp only [C6.m]; have := g.x.hw_eq c₀; have := g.x.ha_le2 c₀; omega
                split_ifs at hb <;> omega
            · have h1L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1 := by
                dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
              obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
              have hwL4 := g.x.w_eq4_of_mem_S_light_d3_0 h3' (mfp (mfp hcL).1).2 (mfp hcL).2
              have := g.x.avail_ge_12_sub_of_in_w4 hvP h9' hwL4 (mfp hcL).2 hwc9 hvS; omega
            · have h2L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 2 := by
                dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
              have hb := g.avail_ge_w3_multi h4' (by omega) hvS
              have hm3 : 3 ≤ g.x.m c₀ := by dsimp only [C6.m]; have := g.x.hw_eq c₀; have := g.x.ha_le2 c₀; omega
              rw [h2L] at hb; split_ifs at hb <;> omega
          have hnotA : ∀ c' ∈ ({1, 2} : Finset (Fin 6)), v ∉ g.x.A c' := fun c' hc' hvAc' => by
            have hne0 : c' ≠ c₀ := by subst hc0_0; simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> decide
            have hc'm : c' ∈ ({0, 1, 2} : Finset (Fin 6)) := by
              simp only [mem_insert, mem_singleton] at hc' ⊢; rcases hc' with rfl | rfl <;> tauto
            have hc'H' : c' ∈ g.x.Hv := hH_eq.symm ▸ hc'm
            have hc'H : 6 ≤ g.x.w c' := (mfp hc'H').2
            have hdisj : Disjoint ({c₀, c'} : Finset (Fin 6)) g.x.Lg := dlp fun x h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1; have := (mfp h2).2
              rcases h1 with rfl | rfl <;> omega
            have hsub : ({c₀, c'} : Finset (Fin 6)) ∪ g.x.Lg ⊆ univ.filter fun x => v ∈ g.x.A x := union_subset
              (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mfr ⟨mem_univ _, hLuse cL hcL (fun hS => by
                have : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, hS⟩⟩; omega)⟩)
            have hle := clc hsub
            have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
            rw [cuod hdisj, card_pair hne0.symm, h3, hdeg] at hle; omega
          exact ⟨h10.1, h10.2.1, h10.2.2.1, hnotA 1 (by decide), hnotA 2 (by decide)⟩
        obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < (g.x.A c₀).card)
        have ⟨hd10, hd4, hd3, hvnotA1, hvnotA2⟩ := hall10 v hvA
        have hvP := g.x.hAsub c₀ hvA
        have hP4 := g.x.P_card_le4
        have hA1_le2 : (g.x.A 1).card ≤ 2 := by
          have hsub : g.x.A 1 ⊆ g.x.P \ g.x.A c₀ := fun u hu =>
            mem_sdiff.mpr ⟨g.x.hAsub 1 hu, fun h0 => (hall10 u h0).2.2.2.1 hu⟩
          exact (clc hsub).trans (by rw [csos (g.x.hAsub c₀), hAc0_2]; change g.x.P.card - 2 ≤ 2; omega)
        have hA2_le2 : (g.x.A 2).card ≤ 2 := by
          have hsub : g.x.A 2 ⊆ g.x.P \ g.x.A c₀ := fun u hu =>
            mem_sdiff.mpr ⟨g.x.hAsub 2 hu, fun h0 => (hall10 u h0).2.2.2.2 hu⟩
          exact (clc hsub).trans (by rw [csos (g.x.hAsub c₀), hAc0_2]; change g.x.P.card - 2 ≤ 2; omega)
        have hex_notS : ∃ c' ∈ ({1, 2} : Finset (Fin 6)), v ∉ g.x.S c' := by
          by_contra hall; push Not at hall
          have hsub : ({1, 2} : Finset (Fin 6)) ⊆ univ.filter fun x => v ∈ g.x.S x := fun x hx =>
            mfr ⟨mem_univ _, hall x hx⟩
          have hle := (card_pair (by decide : (1 : Fin 6) ≠ 2)).symm.trans_le (clc hsub)
          have := g.x.inS_card v; omega
        obtain ⟨c', hc'12, hvnotSc'⟩ := hex_notS
        have ⟨_, hwc'8, hcapc'4⟩ := h12 c' hc'12
        have havc'2 : 2 ≤ g.x.av v c' := by have := g.x.avail_ge_sub v c' hvnotSc'; omega
        have hAc'2 : (g.x.A c').card ≤ 2 := by simp only [mem_insert, mem_singleton] at hc'12; rcases hc'12 with rfl | rfl <;> assumption
        have hvnotAc' : v ∉ g.x.A c' := by simp only [mem_insert, mem_singleton] at hc'12; rcases hc'12 with rfl | rfl <;> assumption
        have hsw := g.swap_nat hvP hvA (by omega) hvnotAc' (by omega)
        have hav1 := hav_eq1 v hvA; rw [hAc0_2] at hsw; omega
      ·
        have hc012 : c₀ ∈ ({1, 2} : Finset (Fin 6)) := by
          have hm : c₀ ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ mfr ⟨mem_univ _, hw6⟩
          simp only [mem_insert, mem_singleton] at hm ⊢; tauto
        have hw8 := (h12 c₀ hc012).2.1
        obtain ⟨v, hvA⟩ := card_pos.mp (by omega : 0 < (g.x.A c₀).card)
        have hav2 := g.avail_ge2_of_w8_stuck hR_heavy hc0R hw8 (b := 1) (by omega) hb_lt hvA (by have := hdeg1 v hvA; have := hav_eq1 v hvA; omega)
        have := hav_eq1 v hvA; omega
private lemma pr2_gen_partB_10 {R : Finset (Fin 6)} (hR2 : 2 ≤ R.card)
    (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.x.PR R = {v₁, v₂}) : False := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hR_subH : R ⊆ g.x.Hv := fun c hc => mfr ⟨mem_univ c, hR_heavy c hc⟩
  have hAc_sub : ∀ c ∈ R, g.x.A c ⊆ {v₁, v₂} := fun c hc v hv => hPR ▸ mem_biUnion.mpr ⟨c, hc, hv⟩
  have hAc_le2 : ∀ c ∈ R, (g.x.A c).card ≤ 2 := fun c hc =>
    (clc (hAc_sub c hc)).trans (by rw [card_pair hv12])
  have ⟨hL2, hL4⟩ := g.Light_bounds
  by_cases h4 : g.x.Lg.card = 4
  · obtain ⟨c₀, hR1, _, _⟩ := g.R_Light4_char (card_pos.mp (by omega)) hstuck h4
    rw [hR1, card_singleton] at hR2; omega
  · by_cases h3 : g.x.Lg.card = 3
    · obtain ⟨hH_eq, _, _, _, _, h12⟩ := g.heavy_profile_of_Light3_10 h3
      have hnotR12 : ∀ c ∈ ({1, 2} : Finset (Fin 6)), c ∉ R := fun c hc12 hcR => by
        have hw8 := (h12 c hc12).2.1
        obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
        have hb1 : b ≤ 1 := by have := hAc_le2 c hcR; omega
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card)
        have hvA := (mfp hv).1; have hvb := (mfp hv).2
        have hvP := g.x.hAsub c hvA
        have hdl := g.degR_add_light_le hR_heavy (by omega) hb_lt hvA hvb
        rw [h3] at hdl
        have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
          rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
        have hvnotS := g.x.not_mem_S_of_mem_A hvA
        have hav_sub := g.x.avail_ge_sub v c hvnotS
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
        · have hvs := g.x.hs00 v hvP h12'; dsimp only [C6.need] at hdl; rw [if_pos hvs, h12'] at hdl; omega
        · by_cases hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
          · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
          · have hav4 : 4 ≤ g.x.av v c := by
              by_cases hw6e : g.x.w c ≤ 6
              · omega
              · have hb := g.avail_ge_w3_multi h4' (by omega) hvnotS; split_ifs at hb <;> omega
            dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
        · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw8 hvnotS
          dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
        · have h2L : 2 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := by
            have := g.x.degR_pos_of_mem_A hcR hvA; dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
          have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8' h2L hw8 hvnotS
          dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      have hRsub0 : R ⊆ {0} := fun c hc => by
        have hm : c ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hc
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · rfl
        · exact absurd hc (hnotR12 1 (by decide))
        · exact absurd hc (hnotR12 2 (by decide))
      have := (clc hRsub0).trans (by rw [card_singleton]); omega
    ·
      have h2 : g.x.Lg.card = 2 := by omega
      obtain ⟨hH_eq, hL_eq, hH2⟩ := g.heavy_profile_of_Light2_10 h2
      have hAc_eq : ∀ c ∈ R, g.x.A c = {v₁, v₂} ∧
          ∀ v ∈ ({v₁, v₂} : Block13), g.x.av v c ≤ g.x.dR R v ∧
            g.x.dR R v + 2 ≤ g.x.need v + (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := fun c hcR => by
        have hw8 := (hH2 c (hR_subH hcR)).2.1
        obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
        have hb_le1 : b ≤ 1 := by have := hAc_le2 c hcR; omega
        have hb1 : b = 1 := by
          by_contra hne1
          have hb0 : b = 0 := by omega
          rw [hb0] at hb_ge hb_lt
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 0).card)
          have hvA := (mfp hv).1; have hvb := (mfp hv).2
          have hdl := g.degR_add_light_le hR_heavy (b := 0) (by omega) hb_lt hvA hvb
          rw [h2] at hdl
          exact g.no_tight_w8_L2 (g.x.hAsub c hvA) (hR_heavy c hcR) hw8 (g.x.not_mem_S_of_mem_A hvA) (by omega)
        rw [hb1] at hb_ge hb_lt
        have hAeq : g.x.A c = {v₁, v₂} := eoscl (hAc_sub c hcR) (by rw [card_pair hv12]; omega)
        have hBeq : ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1) = {v₁, v₂} :=
          eoscl ((fs _ _).trans (hAeq ▸ Subset.rfl)) (by rw [card_pair hv12]; omega)
        refine ⟨hAeq, fun v hv => ?_⟩
        have hvm : v ∈ (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1 := hBeq.symm ▸ hv
        have hvA := (mfp hvm).1; have hvb := (mfp hvm).2
        have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) hb_lt hvA hvb
        rw [h2] at hdl; exact ⟨by omega, hdl⟩
      have hdeg_v1 : g.x.dR R v₁ = R.card := by
        dsimp only [C6.dR]; congr 1; ext c; simp only [mem_filter, and_iff_left_iff_imp]
        intro hcR; rw [(hAc_eq c hcR).1]; exact mem_insert_self v₁ {v₂}
      obtain ⟨c₁, hc1R, c₂, hc2R, hc12⟩ := one_lt_card.mp (by omega : 1 < R.card)
      have hv1A1 : v₁ ∈ g.x.A c₁ := (hAc_eq c₁ hc1R).1.symm ▸ mem_insert_self v₁ {v₂}
      have hv1A2 : v₁ ∈ g.x.A c₂ := (hAc_eq c₂ hc2R).1.symm ▸ mem_insert_self v₁ {v₂}
      have hv1P := g.x.hAsub c₁ hv1A1
      have ⟨hav1_le, hdl1⟩ := (hAc_eq c₁ hc1R).2 v₁ (mem_insert_self v₁ {v₂})
      have ⟨hav2_le, _⟩ := (hAc_eq c₂ hc2R).2 v₁ (mem_insert_self v₁ {v₂})
      rw [hdeg_v1] at hav1_le hav2_le hdl1
      have hinS_le : (g.x.Lg.filter fun cL => v₁ ∈ g.x.S cL).card ≤ g.x.d4 v₁ + g.x.d3 v₁ := by
        rw [← g.x.inS_card v₁]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
      have hm1 := (hH2 c₁ (hR_subH hc1R)).1; have hw1_8 := (hH2 c₁ (hR_subH hc1R)).2.1
      have hm2 := (hH2 c₂ (hR_subH hc2R)).1; have hw2_8 := (hH2 c₂ (hR_subH hc2R)).2.1
      have hadd := g.x.avail_add_avail v₁ hc12 (g.x.not_mem_S_of_mem_A hv1A1) (g.x.not_mem_S_of_mem_A hv1A2)
      rw [hm1, hm2] at hadd
      have hR_le3 : R.card ≤ 3 := by
        rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
        · have hvs := g.x.hs00 v₁ hv1P h12'; dsimp only [C6.need] at hdl1; rw [if_pos hvs, h12'] at hdl1; omega
        · dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
        · dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
        · dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
      by_cases hR3 : R.card = 3
      ·
        have hv1S1 := g.x.not_mem_S_of_mem_A hv1A1
        have hav_sub := g.x.avail_ge_sub v₁ c₁ hv1S1
        rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
        · omega
        · have h1L : (g.x.Lg.filter fun cL => v₁ ∈ g.x.S cL).card = 1 := by
            dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
          by_cases hw6e : g.x.w c₁ = 6
          · omega
          · have hb := g.avail_ge_w3_multi h4' (by omega) hv1S1; rw [h1L] at hb; split_ifs at hb <;> omega
        · dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
        · dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
      ·
        have hR2eq : R.card = 2 := by omega
        have hd8 : g.x.d2 v₁ = 8 := by
          rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have h4d0 : g.x.d4 v₁ = 0 := by
          rcases g.x.P_bounds.2.2.1 v₁ hv1P with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', _, _⟩ <;> omega
        have h2L : (g.x.Lg.filter fun cL => v₁ ∈ g.x.S cL).card = 2 := by
          have hle2 : (g.x.Lg.filter fun cL => v₁ ∈ g.x.S cL).card ≤ 2 := (clc (fs _ _)).trans (by omega)
          dsimp only [C6.need] at hdl1; split_ifs at hdl1 <;> omega
        have hw_eq6 : ∀ c ∈ ({c₁, c₂} : Finset (Fin 6)), g.x.w c = 6 := fun c hc => by
          simp only [mem_insert, mem_singleton] at hc
          by_contra hne6
          rcases hc with h | h
          · rw [h] at hne6
            have hb := g.avail_ge_w3_multi h4d0 (by have := hR_heavy c₁ hc1R; omega) (g.x.not_mem_S_of_mem_A hv1A1)
            rw [h2L] at hb; have ha2 := g.x.ha_le2 c₁; have hwe := g.x.hw_eq c₁; dsimp only [C6.m] at hm1
            split_ifs at hb <;> omega
          · rw [h] at hne6
            have hb := g.avail_ge_w3_multi h4d0 (by have := hR_heavy c₂ hc2R; omega) (g.x.not_mem_S_of_mem_A hv1A2)
            rw [h2L] at hb; have ha2 := g.x.ha_le2 c₂; have hwe := g.x.hw_eq c₂; dsimp only [C6.m] at hm2
            split_ifs at hb <;> omega
        have hL_w3 : ∀ cL ∈ g.x.Lg, g.x.w cL = 3 := fun cL hcL => by
          have hfeq : (g.x.Lg.filter fun cL => v₁ ∈ g.x.S cL) = g.x.Lg :=
            eoscl (fs _ _) (by omega)
          have hcLf : cL ∈ g.x.Lg.filter (fun cL => v₁ ∈ g.x.S cL) := hfeq.symm ▸ hcL
          exact g.x.w_eq3_of_mem_S_light_d4_0 h4d0 (mfp hcL).2 (mfp hcLf).2
        have hdisjHL : Disjoint g.x.Hv g.x.Lg := dlp fun x h1 h2 => by
          have := (mfp h1).2; have := (mfp h2).2; omega
        have huHL : g.x.Hv ∪ g.x.Lg = univ := by
          ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
        have hsw := g.x.sum_w; rw [← huHL, sum_union hdisjHL] at hsw
        have hLw_sum : ∑ x ∈ g.x.Lg, g.x.w x = 6 := by
          calc _ = ∑ _x ∈ g.x.Lg, 3 := sum_congr rfl fun x hx => hL_w3 x hx
            _ = 6 := by simp [h2]
        have hsub12 : ({c₁, c₂} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact hR_subH (by assumption)
        have hH_split : ∑ x ∈ g.x.Hv, g.x.w x = (∑ x ∈ ({c₁, c₂} : Finset (Fin 6)), g.x.w x) +
            ∑ x ∈ g.x.Hv \ {c₁, c₂}, g.x.w x := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub12]
        have hrest_card : (g.x.Hv \ {c₁, c₂}).card = 2 := by
          rw [csos hsub12, card_pair hc12]; have := g.Light_Heavy_card; omega
        have hrest_le16 : ∑ x ∈ g.x.Hv \ {c₁, c₂}, g.x.w x ≤ 16 := by
          calc _ ≤ ∑ _x ∈ g.x.Hv \ {c₁, c₂}, 8 := sum_le_sum fun x hx => (hH2 x (mem_sdiff.mp hx).1).2.1
            _ = 16 := by simp [hrest_card]
        rw [hH_split, sum_pair hc12, hw_eq6 c₁ (mem_insert_self _ _), hw_eq6 c₂ (mem_insert_of_mem (mem_singleton_self _))] at hsw
        omega
private lemma pr2_gen_ok_10 {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c) {v₁ v₂ : Fin 13} (hv12 : v₁ ≠ v₂)
    (hPR : g.x.PR R = {v₁, v₂}) :
    ∃ c₀, R = {c₀} ∧ (g.x.S c₀).card = 11 ∧
      ∀ v ∈ g.x.A c₀, 1 ≤ ((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (g.x.S c₀)).card := by
  by_cases hR1 : R.card = 1
  · obtain ⟨c₀, rfl⟩ := card_eq_one.mp hR1
    have hw11 := g.pr2_gen_partA_10 hstuck rfl (by rw [hPR, card_pair hv12])
    exact ⟨c₀, rfl, by rw [← g.x.hw_def c₀, hw11], fun v hv => g.x.hAval c₀ v hv⟩
  · have hR2 : 2 ≤ R.card := by have := card_pos.mpr hRne; omega
    exact False.elim (g.pr2_gen_partB_10 hR2 hstuck hv12 hPR)
private lemma pr3_contra_L3_10 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    (hPR3 : 3 ≤ (g.x.PR R).card) (hL3 : g.x.Lg.card = 3) : False := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hR_subH : R ⊆ g.x.Hv := fun c hc => mfr ⟨mem_univ c, hR_heavy c hc⟩
  obtain ⟨hH_eq, hL_eq, hm0_3, hw0_9, hw0_11, h12⟩ := g.heavy_profile_of_Light3_10 hL3
  have hP4 := g.x.P_card_le4
  have hb_ge2_12 : ∀ c ∈ ({1, 2} : Finset (Fin 6)), c ∈ R →
      ∀ b, b < (g.x.A c).card →
        b + 1 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card →
        2 ≤ b := fun c hc12 hcR b hb_lt hb_ge => by
    by_contra hlt
    have hb1 : b ≤ 1 := by omega
    have hw8 := (h12 c hc12).2.1
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card)
    have hvA := (mfp hv).1; have hvb := (mfp hv).2
    have hvP := g.x.hAsub c hvA
    have hdl := g.degR_add_light_le hR_heavy (by omega) hb_lt hvA hvb
    rw [hL3] at hdl
    have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
      rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
    have hvS := g.x.not_mem_S_of_mem_A hvA
    have hav_sub := g.x.avail_ge_sub v c hvS
    rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
    · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    · by_cases hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
      · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      · have hav4 : 4 ≤ g.x.av v c := by
          by_cases hw6e : g.x.w c ≤ 6
          · omega
          · have hb := g.avail_ge_w3_multi h4' (by omega) hvS; split_ifs at hb <;> omega
        dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    · have hav2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hw8 hvS
      dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    · have h2L : 2 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := by
        have := g.x.degR_pos_of_mem_A hcR hvA; dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      have hav2 := g.avail_ge2_of_d2_8_two_light hvP h8' h2L hw8 hvS
      dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
  have hno_b3 : ∀ c ∈ R, ∃ b ≤ 2, b < (g.x.A c).card ∧
      b + 1 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card := fun c hcR => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    by_cases hb2 : b ≤ 2
    · exact ⟨b, hb2, hb_lt, hb_ge⟩
    · exfalso
      have hAc_le4 : (g.x.A c).card ≤ 4 := (clc (g.x.hAsub c)).trans hP4
      have hb3 : b = 3 := by omega
      have hAc4 : (g.x.A c).card = 4 := by omega
      have hP4_eq : g.x.P.card = 4 := by
        have hle : (g.x.A c).card ≤ g.x.P.card := clc (g.x.hAsub c); omega
      have hAc_eqP : g.x.A c = g.x.P := eoscl (g.x.hAsub c) (by omega)
      have hwc_le9 : g.x.w c ≤ 9 := by have := g.x.hAcap c; omega
      rw [hb3] at hb_ge
      have hBeq : ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 3) = g.x.P := by
        rw [hAc_eqP] at hb_ge ⊢; exact eoscl (fs _ _) (by rw [hP4_eq]; exact hb_ge)
      have hav_le_deg : ∀ v ∈ g.x.P, g.x.av v c ≤ g.x.dR R v + 2 := fun v hv => by
        have hvm : v ∈ (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 3 := hBeq.symm ▸ hv
        have := (mfp hvm).2; omega
      have hsL : ∀ cL ∈ g.x.Lg, g.x.s ∉ g.x.S cL → g.x.s ∈ g.x.A cL := fun cL hcL hsSL => by
        by_contra hnot
        have hsA : g.x.s ∈ g.x.A c := hAc_eqP.symm ▸ g.x.hsP
        have havL : g.x.d2 g.x.s ≤ g.x.av g.x.s cL + 4 := by
          have := g.x.avail_ge_sub g.x.s cL hsSL; have := (mfp hcL).2; omega
        have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hnot).trans (by omega)
        have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
        have h8 : 8 ≤ g.x.d2 g.x.s := (mfp g.x.hsP).2
        have hsw := g.swap_nat g.x.hsP hsA (by omega) hnot hcapL
        have hdeg_s := g.x.degR_le_need R g.x.hsP
        have hav_s := hav_le_deg g.x.s g.x.hsP
        rw [hAc4] at hsw; dsimp only [C6.need] at hdeg_s; rw [if_pos rfl] at hdeg_s; omega
      have hs_degL : g.x.dR R g.x.s + 3 ≤ g.x.need g.x.s + (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card := by
        have hdisj : Disjoint (R.filter fun x => g.x.s ∈ g.x.A x) (g.x.Lg.filter fun cL => g.x.s ∉ g.x.S cL) :=
          dlp fun x h1 h2 => by
            have := hR_heavy x (mfp h1).1; have := (mfp (mfp h2).1).2; omega
        have hsub : (R.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => g.x.s ∉ g.x.S cL) ⊆
            univ.filter fun x => g.x.s ∈ g.x.A x := union_subset
          (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
          (fun cL hcL => mfr ⟨mem_univ _, hsL cL (mfp hcL).1 (mfp hcL).2⟩)
        have hle := clc hsub
        have hdeg := g.x.hAdeg g.x.s g.x.hsP
        change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        have hsp := cfacfn (s := g.x.Lg) (p := fun cL => g.x.s ∈ g.x.S cL)
        rw [cuod hdisj, hdeg] at hle; change g.x.dR R g.x.s + _ ≤ _ at hle; omega
      have hs_deg_pos : 1 ≤ g.x.dR R g.x.s := g.x.degR_pos_of_mem_A hcR (hAc_eqP.symm ▸ g.x.hsP)
      have hinS_s : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card ≤ g.x.d4 g.x.s + g.x.d3 g.x.s := by
        rw [← g.x.inS_card g.x.s]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
      have hsS : g.x.s ∉ g.x.S c := g.x.not_mem_S_of_mem_A (hAc_eqP.symm ▸ g.x.hsP)
      have hs_av_sub := g.x.avail_ge_sub g.x.s c hsS
      have hs_av_le := hav_le_deg g.x.s g.x.hsP
      have hs12 : g.x.d2 g.x.s = 12 ∧ g.x.dR R g.x.s ≤ 2 ∧ 8 ≤ g.x.w c := by
        rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
        · dsimp only [C6.need] at hs_degL; rw [if_pos rfl, h12'] at hs_degL
          exact ⟨h12', by omega, by omega⟩
        · exfalso
          have h1L : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card = 1 ∧ g.x.dR R g.x.s = 1 := by
            dsimp only [C6.need] at hs_degL; rw [if_pos rfl, h10'] at hs_degL; omega
          have hwc9 : g.x.w c = 9 := by
            by_contra hne9
            by_cases hw6e : g.x.w c = 6
            · omega
            · have hb := g.avail_ge_w3_multi h4' (by omega) hsS
              rw [h1L.1] at hb; split_ifs at hb <;> omega
          have hc0 : c = 0 := by
            have hm : c ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hcR
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · rfl
            · have := (h12 1 (by decide)).2.1; omega
            · have := (h12 2 (by decide)).2.1; omega
          have hs_notS1 : g.x.s ∉ g.x.S 1 := fun hsS1 => by
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card)
            have hne : cL ≠ 1 := fun h => by
              have := (mfp (mfp hcL).1).2; rw [h] at this
              have := (mfp (hH_eq.symm ▸ (by decide : (1 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6))))).2; omega
            have h2 : 2 ≤ (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card :=
              (card_pair hne).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
                · exact mfr ⟨mem_univ _, hsS1⟩)
            have := g.x.inS_card g.x.s; omega
          have h1H : (1 : Fin 6) ∈ g.x.Hv := hH_eq.symm ▸ (by decide : (1 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)))
          have hne1c : (1 : Fin 6) ≠ c := by rw [hc0]; decide
          have hs_notA1 : g.x.s ∉ g.x.A 1 := fun hsA1 => by
            have hdisj : Disjoint ({c, 1} : Finset (Fin 6)) (g.x.Lg.filter fun cL => g.x.s ∉ g.x.S cL) :=
              dlp fun y h1 h2 => by
                simp only [mem_insert, mem_singleton] at h1; have := (mfp (mfp h2).1).2
                rcases h1 with rfl | rfl
                · omega
                · have := (mfp h1H).2; omega
            have hsub : ({c, 1} : Finset (Fin 6)) ∪ (g.x.Lg.filter fun cL => g.x.s ∉ g.x.S cL) ⊆
                univ.filter fun y => g.x.s ∈ g.x.A y := union_subset
              (fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact mfr ⟨mem_univ _, hAc_eqP.symm ▸ g.x.hsP⟩
                · exact mfr ⟨mem_univ _, hsA1⟩)
              (fun cL hcL => mfr ⟨mem_univ _, hsL cL (mfp hcL).1 (mfp hcL).2⟩)
            have hle := clc hsub
            have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.A y).card = g.x.need g.x.s at hdeg
            have hsp := cfacfn (s := g.x.Lg) (p := fun cL => g.x.s ∈ g.x.S cL)
            rw [cuod hdisj, card_pair hne1c.symm, hdeg] at hle
            dsimp only [C6.need] at hle; rw [if_pos rfl, h10'] at hle; omega
          have hA1_le1 : (g.x.A 1).card ≤ 1 := by
            have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
            have hs0 : g.x.s ∈ g.x.P.filter fun v => g.x.d4 v = 0 := mfr ⟨g.x.hsP, h4'⟩
            have hsub : g.x.A 1 ⊆ (g.x.P.filter fun v => g.x.d4 v = 0).erase g.x.s := fun v hv => by
              have hvP := g.x.hAsub 1 hv
              refine mem_erase.mpr ⟨fun h => hs_notA1 (h ▸ hv), mfr ⟨hvP, ?_⟩⟩
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨a, b, h9'⟩ | ⟨a, _, _⟩
              · exact a
              · exact a
              · exfalso
                have hvAc : v ∈ g.x.A c := hAc_eqP.symm ▸ hvP
                have hvL : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL => by
                  by_contra hnot
                  have havL : 5 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
                  have havc : g.x.av v c ≤ 3 := by have := g.x.avail_le_12_sub v c (g.x.not_mem_S_of_mem_A hvAc); omega
                  have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
                  have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
                  have hsw := g.swap_nat hvP hvAc (by omega) hnot hcapL; rw [hAc4] at hsw; omega
                have hdisj : Disjoint ({c, 1} : Finset (Fin 6)) (g.x.Lg.filter fun cL => v ∉ g.x.S cL) :=
                  dlp fun y h1 h2 => by
                    simp only [mem_insert, mem_singleton] at h1; have := (mfp (mfp h2).1).2
                    rcases h1 with rfl | rfl <;> [omega; (have := (mfp h1H).2; omega)]
                have hsubA : ({c, 1} : Finset (Fin 6)) ∪ (g.x.Lg.filter fun cL => v ∉ g.x.S cL) ⊆
                    univ.filter fun y => v ∈ g.x.A y := union_subset
                  (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
                  (fun cL hcL => mfr ⟨mem_univ _, hvL cL (mfp hcL).1 (mfp hcL).2⟩)
                have hle := clc hsubA
                have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
                have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
                have hinS1 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := by
                  have := g.x.inS_card v; exact (clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩).trans (by omega)
                rw [cuod hdisj, card_pair hne1c.symm, hdeg] at hle
                have hnes : v ≠ g.x.s := fun h => by rw [h] at h9'; omega
                dsimp only [C6.need] at hle; rw [if_neg hnes, h9'] at hle; omega
              · exact a
            exact (clc hsub).trans (by rw [ceom hs0]; omega)
          have ⟨_, hw1_8, hcap1_4⟩ := h12 1 (by decide)
          have havs1 : 2 ≤ g.x.av g.x.s 1 := by have := g.x.avail_ge_sub g.x.s 1 hs_notS1; omega
          have hsAc : g.x.s ∈ g.x.A c := by rw [hAc_eqP]; exact g.x.hsP
          have hsw := g.swap_nat g.x.hsP hsAc (by omega) hs_notA1 (by omega)
          rw [hAc4] at hsw; omega
        · exfalso; dsimp only [C6.need] at hs_degL; rw [if_pos rfl, h9'] at hs_degL; omega
        · exfalso; dsimp only [C6.need] at hs_degL; rw [if_pos rfl, h8'] at hs_degL; omega
      have hs_notS_all : ∀ x : Fin 6, g.x.s ∉ g.x.S x := fun x hx => by
        have h43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 0 := by
          rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        have : 0 < (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card := card_pos.mpr ⟨x, mfr ⟨mem_univ _, hx⟩⟩
        have := g.x.inS_card g.x.s; omega
      have hs_inH_le2 : (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x).card ≤ 2 := by
        have hdisj : Disjoint (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) g.x.Lg :=
          dlp fun x h1 h2 => by
            have := (mfp (mfp h1).1).2; have := (mfp h2).2; omega
        have hsub : (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) ∪ g.x.Lg ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
          union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
            (fun cL hcL => mfr ⟨mem_univ _, hsL cL hcL (hs_notS_all cL)⟩)
        have hle := clc hsub
        have hdeg := g.x.hAdeg g.x.s g.x.hsP
        change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        rw [cuod hdisj, hL3, hdeg] at hle
        dsimp only [C6.need] at hle; rw [if_pos rfl, hs12.1] at hle; omega
      have hd9_only_c : ∀ v ∈ g.x.P, g.x.d2 v = 9 → ∀ x ∈ g.x.Hv, x ≠ c → v ∉ g.x.A x := fun v hvP hd9 x hxH hxne hvAx => by
        have hvA : v ∈ g.x.A c := hAc_eqP.symm ▸ hvP
        have hvL : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL => by
          by_contra hnot
          have havL : 5 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
          have hav_le4 : g.x.av v c ≤ 4 := by have := g.x.avail_le_12_sub v c (g.x.not_mem_S_of_mem_A hvA); omega
          have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
          have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
          have hsw := g.swap_nat hvP hvA (by omega) hnot hcapL; rw [hAc4] at hsw; omega
        have hdisj : Disjoint ({c, x} : Finset (Fin 6)) (g.x.Lg.filter fun cL => v ∉ g.x.S cL) :=
          dlp fun y h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1; have hLw := (mfp (mfp h2).1).2
            rcases h1 with hy | hy
            · rw [hy] at hLw; have := hR_heavy c hcR; omega
            · rw [hy] at hLw; have := (mfp hxH).2; omega
        have hsub : ({c, x} : Finset (Fin 6)) ∪ (g.x.Lg.filter fun cL => v ∉ g.x.S cL) ⊆
            univ.filter fun y => v ∈ g.x.A y := union_subset
          (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
          (fun cL hcL => mfr ⟨mem_univ _, hvL cL (mfp hcL).1 (mfp hcL).2⟩)
        have hle := clc hsub
        have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
        rw [cuod hdisj, card_pair hxne.symm, hdeg] at hle
        have hsp := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
        have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := by
          have h43 : g.x.d4 v + g.x.d3 v = 1 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ <;> omega
          rw [← h43, ← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
        have hne_s : v ≠ g.x.s := fun h => by rw [h] at hd9; omega
        dsimp only [C6.need] at hle; rw [if_neg hne_s, hd9] at hle; omega
      have hAx_le2 : ∀ x ∈ g.x.Hv, x ≠ c → (g.x.A x).card ≤ 2 := fun x hxH hxne => by
        have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
        have hsub : g.x.A x ⊆ g.x.P.filter fun v => g.x.d4 v = 0 := fun v hv => by
          have hvP := g.x.hAsub x hv
          refine mfr ⟨hvP, ?_⟩
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9'⟩ | ⟨h4', _, _⟩
          · exact h4'
          · exact h4'
          · exact absurd hv (hd9_only_c v hvP h9' x hxH hxne)
          · exact h4'
        exact (clc hsub).trans h0_le2
      have hex_not : ∃ x ∈ g.x.Hv, x ≠ c ∧ g.x.s ∉ g.x.A x := by
        have hsub : (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) ⊆ g.x.Hv := fs _ _
        have hsp := cfacfn (s := g.x.Hv) (p := fun x => g.x.s ∈ g.x.A x)
        have hH3 : g.x.Hv.card = 3 := by have := g.Light_Heavy_card; omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (g.x.Hv.filter fun x => g.x.s ∉ g.x.A x).card)
        have hxH := (mfp hx).1; have hxnot := (mfp hx).2
        have hxne : x ≠ c := fun h => hxnot (h ▸ (hAc_eqP.symm ▸ g.x.hsP))
        exact ⟨x, hxH, hxne, hxnot⟩
      obtain ⟨x, hxH, hxne, hs_notAx⟩ := hex_not
      have hAx2 := hAx_le2 x hxH hxne
      have hsAc : g.x.s ∈ g.x.A c := hAc_eqP.symm ▸ g.x.hsP
      have hAx1 : (g.x.A x).card ≤ 1 := by
        have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
        have hs0 : g.x.s ∈ g.x.P.filter fun v => g.x.d4 v = 0 := mfr ⟨g.x.hsP, by
          rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨h4', _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega⟩
        have hsub : g.x.A x ⊆ (g.x.P.filter fun v => g.x.d4 v = 0).erase g.x.s := fun v hv => by
          have hvP := g.x.hAsub x hv
          refine mem_erase.mpr ⟨fun h => hs_notAx (h ▸ hv), mfr ⟨hvP, ?_⟩⟩
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9'⟩ | ⟨h4', _, _⟩
          · exact h4'
          · exact h4'
          · exact absurd hv (hd9_only_c v hvP h9' x hxH hxne)
          · exact h4'
        exact (clc hsub).trans (by rw [ceom hs0]; omega)
      have hwx11 : g.x.w x ≤ 11 := by
        have hm : x ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hxH
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hw0_11
        · exact (h12 1 (by decide)).2.1.trans (by omega)
        · exact (h12 2 (by decide)).2.1.trans (by omega)
      have hcapx2 : 2 ≤ g.x.cap x := by dsimp only [C6.cap]; omega
      have havsx : 12 - g.x.w x ≤ g.x.av g.x.s x := by
        have := g.x.avail_ge_sub g.x.s x (hs_notS_all x); omega
      have hsw := g.swap_nat g.x.hsP hsAc (by omega) hs_notAx (by omega)
      rw [hAc4] at hsw
      by_cases hx0 : x = 0
      · subst hx0
        have hne_0c : c ≠ 0 := hxne.symm
        have hc12 : c ∈ ({1, 2} : Finset (Fin 6)) := by
          have hm : c ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hcR
          simp only [mem_insert, mem_singleton] at hm ⊢; tauto
        have hdeg2 : g.x.dR R g.x.s = 2 := by
          have hwc8 := (h12 c hc12).2.1; omega
        obtain ⟨c', hc'R, hc'ne, hsAc'⟩ : ∃ c' ∈ R, c' ≠ c ∧ g.x.s ∈ g.x.A c' := by
          have her : ((R.filter fun y => g.x.s ∈ g.x.A y).erase c).card = 1 := by
            rw [ceom (mfr ⟨hcR, hsAc⟩)]; change g.x.dR R g.x.s - 1 = 1; omega
          obtain ⟨c', hc'⟩ := card_pos.mp (by omega : 0 < ((R.filter fun y => g.x.s ∈ g.x.A y).erase c).card)
          exact ⟨c', (mfp (mem_of_mem_erase hc')).1, (mem_erase.mp hc').1, (mfp (mem_of_mem_erase hc')).2⟩
        have hc'12 : c' ∈ ({1, 2} : Finset (Fin 6)) := by
          have hm : c' ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hc'R
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl
          · exact absurd hsAc' hs_notAx
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hAc'2 := hAx_le2 c' (hR_subH hc'R) hc'ne
        obtain ⟨b', hb'_lt, hb'_ge⟩ := g.x.stuck_witness hc'R (hstuck c' hc'R)
        have := hb_ge2_12 c' hc'12 hc'R b' hb'_lt hb'_ge; omega
      ·
        have hx12 : x ∈ ({1, 2} : Finset (Fin 6)) := by
          have hm : x ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hxH
          simp only [mem_insert, mem_singleton] at hm ⊢; tauto
        have hwx8 := (h12 x hx12).2.1; omega
  have hnotR12 : ∀ c ∈ ({1, 2} : Finset (Fin 6)), c ∉ R := fun c hc12 hcR => by
    obtain ⟨b, hb_le2, hb_lt, hb_ge⟩ := hno_b3 c hcR
    have hb2 : b = 2 := by have := hb_ge2_12 c hc12 hcR b hb_lt hb_ge; omega
    rw [hb2] at hb_ge hb_lt
    let Bc := (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 2
    have hBc3 : 3 ≤ Bc.card := hb_ge
    have hw8 := (h12 c hc12).2.1
    have hmc2 := (h12 c hc12).1
    have hBc_props : ∀ v ∈ Bc, g.x.av v c = 2 ∧ g.x.dR R v = 1 ∧
        (∀ x ∈ g.x.Hv, x ≠ c → v ∉ g.x.A x) ∧
        ((g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0) ∨
         (g.x.d2 v = 9 ∧ g.x.d4 v = 1 ∧ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1) ∨
         (g.x.d2 v = 8 ∧ g.x.d4 v = 0 ∧ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 2)) := fun v hv => by
      have hvA := (mfp hv).1; have hvb := (mfp hv).2
      have hvP := g.x.hAsub c hvA
      have hvS := g.x.not_mem_S_of_mem_A hvA
      have hav2 := g.avail_ge2_of_w8_stuck hR_heavy hcR hw8 (b := 2) (by omega) hb_lt hvA hvb
      have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) hb_lt hvA hvb
      rw [hL3] at hdl
      have hLuse : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
        g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) hb_lt hvA hvb (mfp hcL).2 hvSL
      have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
        rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
      have hsp := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
      have hdeg1_pos := g.x.degR_pos_of_mem_A hcR hvA
      have hav_sub := g.x.avail_ge_sub v c hvS
      have hcore : g.x.dR R v = 1 ∧ g.x.av v c = 2 ∧
          1 + (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card = g.x.need v ∧
          ((g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0) ∨
           (g.x.d2 v = 9 ∧ g.x.d4 v = 1 ∧ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1) ∨
           (g.x.d2 v = 8 ∧ g.x.d4 v = 0 ∧ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 2)) := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
        · have hvs := g.x.hs00 v hvP h12'; dsimp only [C6.need] at hdl; rw [if_pos hvs, h12'] at hdl; omega
        · by_cases hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
          · dsimp only [C6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
          · have hav4 : 4 ≤ g.x.av v c := by
              by_cases hw6e : g.x.w c ≤ 6
              · omega
              · have hb := g.avail_ge_w3_multi h4' (by omega) hvS; split_ifs at hb <;> omega
            dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
        · dsimp only [C6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
        · dsimp only [C6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
      refine ⟨hcore.2.1, hcore.1, fun x hxH hxne hvAx => ?_, hcore.2.2.2⟩
      have hdisj : Disjoint ({c, x} : Finset (Fin 6)) (g.x.Lg.filter fun cL => v ∉ g.x.S cL) :=
        dlp fun y h1 h2 => by
          simp only [mem_insert, mem_singleton] at h1; have hLw := (mfp (mfp h2).1).2
          rcases h1 with hy | hy
          · rw [hy] at hLw; have := hR_heavy c hcR; omega
          · rw [hy] at hLw; have := (mfp hxH).2; omega
      have hsub : ({c, x} : Finset (Fin 6)) ∪ (g.x.Lg.filter fun cL => v ∉ g.x.S cL) ⊆
          univ.filter fun y => v ∈ g.x.A y := union_subset
        (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
        (fun cL hcL => mfr ⟨mem_univ _, hLuse cL (mfp hcL).1 (mfp hcL).2⟩)
      have hle := clc hsub
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
      rw [cuod hdisj, card_pair hxne.symm, hdeg] at hle; omega
    have hAx_le1 : ∀ x ∈ g.x.Hv, x ≠ c → (g.x.A x).card ≤ 1 := fun x hxH hxne => by
      have hsub : g.x.A x ⊆ g.x.P \ Bc := fun u hu =>
        mem_sdiff.mpr ⟨g.x.hAsub x hu, fun huB => (hBc_props u huB).2.2.1 x hxH hxne hu⟩
      have hBcP : Bc ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c)
      exact (clc hsub).trans (by rw [csos hBcP]; omega)
    let c' : Fin 6 := if c = 1 then 2 else 1
    have hc'12 : c' ∈ ({1, 2} : Finset (Fin 6)) := by
      simp only [mem_insert, mem_singleton] at hc12; rcases hc12 with rfl | rfl <;> decide
    have hc'ne : c' ≠ c := by simp only [mem_insert, mem_singleton] at hc12; rcases hc12 with rfl | rfl <;> decide
    have hc'm : c' ∈ ({0, 1, 2} : Finset (Fin 6)) := by simp only [mem_insert, mem_singleton] at hc'12 ⊢; tauto
    have hc'H : c' ∈ g.x.Hv := hH_eq.symm ▸ hc'm
    have hAc'1 := hAx_le1 c' hc'H hc'ne
    have ⟨_, hwc'8, hcapc'4⟩ := h12 c' hc'12
    obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < Bc.card)
    have hvA := (mfp hvB).1; have hvP := g.x.hAsub c hvA
    have ⟨hav2, _, hnot_other, htype⟩ := hBc_props v hvB
    have hAc_ge3 : 3 ≤ (g.x.A c).card := by omega
    by_cases hvSc' : v ∉ g.x.S c'
    ·
      have havc'2 : 2 ≤ g.x.av v c' := by
        rcases htype with ⟨h10, _, _⟩ | ⟨h9, _, _⟩ | ⟨h8, _, h2L⟩
        · have := g.x.avail_ge_sub v c' hvSc'; omega
        · exact g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc'8 hvSc'
        · exact g.avail_ge2_of_d2_8_two_light hvP h8 (by omega) hwc'8 hvSc'
      have hsw := g.swap_nat hvP hvA (by omega) (hnot_other c' hc'H hc'ne) (by omega); omega
    ·
      push Not at hvSc'
      have h0H : (0 : Fin 6) ∈ g.x.Hv := hH_eq.symm ▸ (by decide : (0 : Fin 6) ∈ ({0, 1, 2} : Finset (Fin 6)))
      have h0ne : (0 : Fin 6) ≠ c := by simp only [mem_insert, mem_singleton] at hc12; rcases hc12 with rfl | rfl <;> decide
      have h0ne' : (0 : Fin 6) ≠ c' := by by_cases h : c = 1 <;> simp [c', h]
      have hd10_notS0 : g.x.d2 v = 10 ∧ v ∉ g.x.S 0 := by
        rcases htype with ⟨h10, h4', _⟩ | ⟨h9, h4', h1L⟩ | ⟨h8, h4', h2L⟩
        · refine ⟨h10, fun hvS0 => ?_⟩
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card :=
            (card_pair h0ne').symm.trans_le (clc fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
          have h43 : g.x.d4 v + g.x.d3 v = 1 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨ha, hb, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have := g.x.inS_card v; omega
        · exfalso
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
          have hne_cL : cL ≠ c' := fun h => by
            have := (mfp (mfp hcL).1).2; rw [h] at this
            have := (mfp hc'H).2; omega
          have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card :=
            (card_pair hne_cL).symm.trans_le (clc fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
              · exact mfr ⟨mem_univ _, hvSc'⟩)
          have h43 : g.x.d4 v + g.x.d3 v = 1 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨ha, hb, _⟩ | ⟨_, _, h⟩ <;> omega
          have := g.x.inS_card v; omega
        · exfalso
          have hnot_in : c' ∉ g.x.Lg.filter fun cL => v ∈ g.x.S cL := fun h => by
            have := (mfp (mfp h).1).2; have := (mfp hc'H).2; omega
          have h3 : 3 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card := by
            have hsub : insert c' (g.x.Lg.filter fun cL => v ∈ g.x.S cL) ⊆ univ.filter fun x => v ∈ g.x.S x :=
              insert_subset (mfr ⟨mem_univ _, hvSc'⟩) fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩
            have := clc hsub; rw [card_insert_of_notMem hnot_in, h2L] at this; exact this
          have h43 : g.x.d4 v + g.x.d3 v = 2 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨ha, hb, _⟩ <;> omega
          have := g.x.inS_card v; omega
      have hadd := g.x.avail_add_avail v h0ne (c₁ := 0) (c₂ := c) hd10_notS0.2 (g.x.not_mem_S_of_mem_A hvA)
      rw [hm0_3, hmc2] at hadd
      have hA01 := hAx_le1 0 h0H h0ne
      have hcap0 : 2 ≤ g.x.cap 0 := by dsimp only [C6.cap]; omega
      have hsw := g.swap_nat hvP hvA (by omega) (hnot_other 0 h0H h0ne) (by omega); omega
  have hReq : R = {0} := by
    have hsub : R ⊆ {0} := fun c hc => by
      have hm : c ∈ ({0, 1, 2} : Finset (Fin 6)) := hH_eq ▸ hR_subH hc
      simp only [mem_insert, mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl
      · rfl
      · exact absurd hc (hnotR12 1 (by decide))
      · exact absurd hc (hnotR12 2 (by decide))
    have hRne : R.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp] at hPR3
      simp only [C6.PR, biUnion_empty, card_empty] at hPR3; omega
    exact eoscl hsub (by rw [card_singleton]; exact card_pos.mpr hRne)
  have h0R : (0 : Fin 6) ∈ R := hReq ▸ mem_singleton_self 0
  have hA0_eq : g.x.A 0 = g.x.PR R := by dsimp only [C6.PR]; rw [hReq, singleton_biUnion]
  have hA0_ge3 : 3 ≤ (g.x.A 0).card := hA0_eq.symm ▸ hPR3
  have hw0_eq9 : g.x.w 0 = 9 := by have := g.x.hAcap 0; omega
  have hdeg1 : ∀ v ∈ g.x.A 0, g.x.dR R v = 1 := fun v hv => by
    dsimp only [C6.dR]; rw [hReq, filter_singleton, if_pos hv, card_singleton]
  obtain ⟨b, hb_le2, hb_lt, hb_ge⟩ := hno_b3 0 h0R
  let B0 := (g.x.A 0).filter fun v => g.x.av v 0 + 1 ≤ g.x.dR R v + b
  have hB0_10 : ∀ v ∈ B0, g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ g.x.d3 v = 1 ∧
      v ∉ g.x.A 1 ∧ v ∉ g.x.A 2 ∧ g.x.av v 0 ≤ 2 := fun v hv => by
    have hvA := (mfp hv).1; have hvb := (mfp hv).2
    have hvP := g.x.hAsub 0 hvA; have hvS := g.x.not_mem_S_of_mem_A hvA
    have hdl := g.degR_add_light_le hR_heavy hb_le2 hb_lt hvA hvb
    rw [hL3, hdeg1 v hvA] at hdl
    have hLuse : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
      g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix hb_le2 hb_lt hvA hvb (mfp hcL).2 hvSL
    have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
      rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
    have hsp := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
    have hav_le2 : g.x.av v 0 ≤ 2 := by have := hdeg1 v hvA; omega
    have h10 : g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ g.x.d3 v = 1 ∧
        (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0 ∧ g.x.need v = 4 := by
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
      · have := g.x.avail_ge_sub v 0 hvS; omega
      · by_cases h0L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
        · dsimp only [C6.need] at hdl ⊢; split_ifs at hdl ⊢ <;> omega
        · have hb := g.avail_ge_w3_multi h4' (by omega) hvS; split_ifs at hb <;> omega
      · have h1L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1 := by
          dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
        obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
        have hwL4 := g.x.w_eq4_of_mem_S_light_d3_0 h3' (mfp (mfp hcL).1).2 (mfp hcL).2
        have := g.x.avail_ge_12_sub_of_in_w4 hvP h9' hwL4 (mfp hcL).2 hw0_9 hvS; omega
      · have h2L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 2 := by
          dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
        have hb := g.avail_ge_w3_multi h4' (by omega) hvS; rw [h2L] at hb; split_ifs at hb <;> omega
    have hnot12 : ∀ x ∈ ({1, 2} : Finset (Fin 6)), v ∉ g.x.A x := fun x hx hvAx => by
      have hne0 : x ≠ 0 := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> decide
      have hxm : x ∈ ({0, 1, 2} : Finset (Fin 6)) := by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> tauto
      have hxH' : x ∈ g.x.Hv := hH_eq.symm ▸ hxm
      have hxH : 6 ≤ g.x.w x := (mfp hxH').2
      have hdisj : Disjoint ({0, x} : Finset (Fin 6)) g.x.Lg := dlp fun y h1 h2 => by
        simp only [mem_insert, mem_singleton] at h1; have := (mfp h2).2
        rcases h1 with rfl | rfl <;> omega
      have hsub : ({0, x} : Finset (Fin 6)) ∪ g.x.Lg ⊆ univ.filter fun y => v ∈ g.x.A y := union_subset
        (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
        (fun cL hcL => mfr ⟨mem_univ _, hLuse cL hcL (fun hS => by
          have : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, hS⟩⟩; omega)⟩)
      have hle := clc hsub
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
      rw [cuod hdisj, card_pair hne0.symm, hL3, hdeg] at hle; omega
    exact ⟨h10.1, h10.2.1, h10.2.2.1, hnot12 1 (by decide), hnot12 2 (by decide), hav_le2⟩
  have hb_ge' : b + 1 ≤ B0.card := hb_ge
  have hb_pos : 1 ≤ b := by
    by_contra h0; push Not at h0
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < B0.card)
    have hvA := (mfp hv).1; have hvb := (mfp hv).2
    have := hdeg1 v hvA; have hav1 : 1 ≤ g.x.av v 0 := g.x.hAval 0 v hvA; omega
  obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < B0.card)
  have hvA := (mfp hvB).1; have hvP := g.x.hAsub 0 hvA
  have ⟨hd10, hd4, hd3, hvnotA1, hvnotA2, _⟩ := hB0_10 v hvB
  have hav_le_b : g.x.av v 0 ≤ b := by have := (mfp hvB).2; have := hdeg1 v hvA; omega
  have hex_notS : ∃ c' ∈ ({1, 2} : Finset (Fin 6)), v ∉ g.x.S c' := by
    by_contra hall; push Not at hall
    have h2 : 2 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card :=
      (card_pair (by decide : (1 : Fin 6) ≠ 2)).symm.trans_le
        (clc fun x hx => mfr ⟨mem_univ _, hall x hx⟩)
    have := g.x.inS_card v; omega
  obtain ⟨c', hc'12, hvnotSc'⟩ := hex_notS
  have ⟨_, hwc'8, hcapc'4⟩ := h12 c' hc'12
  have havc'2 : 2 ≤ g.x.av v c' := by have := g.x.avail_ge_sub v c' hvnotSc'; omega
  have hAc'_le : (g.x.A c').card ≤ 4 - (b + 1) := by
    have hsub : g.x.A c' ⊆ g.x.P \ B0 := fun u hu => mem_sdiff.mpr ⟨g.x.hAsub c' hu, fun huB => by
      simp only [mem_insert, mem_singleton] at hc'12
      rcases hc'12 with rfl | rfl
      · exact (hB0_10 u huB).2.2.2.1 hu
      · exact (hB0_10 u huB).2.2.2.2.1 hu⟩
    have hB0P : B0 ⊆ g.x.P := (fs _ _).trans (g.x.hAsub 0)
    exact (clc hsub).trans (by rw [csos hB0P]; omega)
  have hvnotAc' : v ∉ g.x.A c' := by
    simp only [mem_insert, mem_singleton] at hc'12; rcases hc'12 with rfl | rfl <;> assumption
  have hsw := g.swap_nat hvP hvA (by omega) hvnotAc' (by omega); omega
set_option maxHeartbeats 600000 in
private lemma pr3_contra_L2_10 {R : Finset (Fin 6)} (hstuck : ∀ c ∈ R, ¬ g.x.CanLast R c)
    (hPR3 : 3 ≤ (g.x.PR R).card) (hL2 : g.x.Lg.card = 2) : False := by
  have hR_heavy := g.x.no_light_in_R hstuck
  have hR_subH : R ⊆ g.x.Hv := fun c hc => mfr ⟨mem_univ c, hR_heavy c hc⟩
  obtain ⟨hH_eq, hL_eq, hH2⟩ := g.heavy_profile_of_Light2_10 hL2
  have hP4 := g.x.P_card_le4
  have hP_ge3 : 3 ≤ g.x.P.card := hPR3.trans (clc (biUnion_subset.mpr fun c _ => g.x.hAsub c))
  have hw1_ge7 : 7 ≤ g.x.w 1 := by
    by_contra hlt
    have hw1_6 : g.x.w 1 ≤ 6 := by omega
    have hw2_6 : g.x.w 2 ≤ 6 := (g.x.hw_sort 1 2 (by decide)).trans hw1_6
    have hw3_6 : g.x.w 3 ≤ 6 := (g.x.hw_sort 1 3 (by decide)).trans hw1_6
    have hw0_8 : g.x.w 0 ≤ 8 := (hH2 0 (hH_eq.symm ▸ (by decide : (0 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6))))).2.1
    have h4L : (4 : Fin 6) ∈ g.x.Lg := hL_eq.symm ▸ (by decide : (4 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)))
    have h5L : (5 : Fin 6) ∈ g.x.Lg := hL_eq.symm ▸ (by decide : (5 : Fin 6) ∈ ({4, 5} : Finset (Fin 6)))
    have hw4_4 : g.x.w 4 ≤ 4 := (mfp h4L).2
    have hw5_4 : g.x.w 5 ≤ 4 := (mfp h5L).2
    have hsw := g.x.sum_w; rw [Fin.sum_univ_six] at hsw; omega
  have hw0_ge7 : 7 ≤ g.x.w 0 := hw1_ge7.trans (g.x.hw_sort 0 1 (by decide))
  let degH := fun v : Fin 13 => (g.x.Hv.filter fun x => v ∈ g.x.A x).card
  have hsum_degH : ∑ x ∈ g.x.Hv, (g.x.A x).card = ∑ v ∈ g.x.P, degH v := by
    trans ∑ x ∈ g.x.Hv, ∑ v ∈ g.x.P, if v ∈ g.x.A x then 1 else 0
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => ⟨mfp (g.x.hAsub x h), h⟩, fun h => h.2⟩
    · rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
      rw [sum_boole, Nat.cast_id]
  have hex_Hle2 : ∃ c' ∈ g.x.Hv, (g.x.A c').card ≤ 2 := by
    by_contra hall; push Not at hall
    have hge12 : 12 ≤ ∑ x ∈ g.x.Hv, (g.x.A x).card := by
      calc 12 = ∑ _x ∈ g.x.Hv, 3 := by rw [sum_const, smul_eq_mul, hH_eq]; decide
        _ ≤ _ := sum_le_sum fun x hx => by have := hall x hx; omega
    have hdegH_le : ∀ v ∈ g.x.P, degH v ≤ if g.x.d4 v = 0 then 3 else 2 := fun v hvP => by
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
      have hdisj : Disjoint (g.x.Hv.filter fun x => v ∈ g.x.A x) (g.x.Lg.filter fun cL => v ∈ g.x.A cL) :=
        dlp fun x h1 h2 => by
          have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
      have hu : (g.x.Hv.filter fun x => v ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => v ∈ g.x.A cL) =
          univ.filter fun x => v ∈ g.x.A x := by
        ext x; simp only [C6.Hv, C6.Lg, mem_union, mem_filter, mem_univ, true_and]
        have := g.x.w_ne5 x
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases h6 : 6 ≤ g.x.w x; exact Or.inl ⟨h6, h⟩; exact Or.inr ⟨by omega, h⟩
      have hsp := cuod hdisj; rw [hu, hdeg] at hsp; change g.x.need v = degH v + _ at hsp
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
      ·
        rw [if_pos h4']
        have hvs := g.x.hs00 v hvP h12'
        have hvL : ∀ cL ∈ g.x.Lg, v ∈ g.x.A cL := fun cL hcL => by
          by_contra hnot
          have hvSL : v ∉ g.x.S cL := fun h => by
            have : 0 < (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card := card_pos.mpr ⟨cL, mfr ⟨mem_univ _, h⟩⟩
            have := g.x.inS_card v; omega
          have havL : 8 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
          have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
          have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
          obtain ⟨x, hx⟩ := card_pos.mp (by
            have : (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card ≤ 2 := (clc (fs _ _)).trans (by omega)
            dsimp only [C6.need] at hsp; rw [if_pos hvs, h12'] at hsp; omega : 0 < degH v)
          have hxH := (mfp hx).1; have hvAx := (mfp hx).2
          have havx6 : g.x.av v x ≤ 6 := by
            have := g.x.avail_le_12_sub v x (g.x.not_mem_S_of_mem_A hvAx); have := (mfp hxH).2; omega
          have hAx3 := hall x hxH
          have hsw := g.swap_nat hvP hvAx (by omega) hnot hcapL; omega
        have hL2' : (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = 2 := by
          rw [filter_true_of_mem hvL]; exact hL2
        dsimp only [C6.need] at hsp; rw [if_pos hvs, h12'] at hsp; omega
      ·
        rw [if_pos h4']
        by_contra hgt
        have hdeg4 : degH v = 4 := by
          have : degH v ≤ 4 := (clc (fs _ _)).trans (by rw [hH_eq]; decide); omega
        have hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = 0 := by
          dsimp only [C6.need] at hsp; split_ifs at hsp <;> omega
        have h0H : (0 : Fin 6) ∈ g.x.Hv := hH_eq.symm ▸ (by decide : (0 : Fin 6) ∈ ({0, 1, 2, 3} : Finset (Fin 6)))
        have hvA0 : v ∈ g.x.A 0 := by
          have hle : g.x.Hv.card ≤ (g.x.Hv.filter fun x => v ∈ g.x.A x).card := by
            have hc4 : g.x.Hv.card = 4 := by rw [hH_eq]; decide
            change g.x.Hv.card ≤ degH v; omega
          have heq : (g.x.Hv.filter fun x => v ∈ g.x.A x) = g.x.Hv :=
            eoscl (fs _ _) hle
          have h0f : (0 : Fin 6) ∈ g.x.Hv.filter fun x => v ∈ g.x.A x := heq.symm ▸ h0H
          exact (mfp h0f).2
        have hexL : ∃ cL ∈ g.x.Lg, v ∉ g.x.S cL := by
          have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
          have hinS : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := by
            have := g.x.inS_card v; exact (clc fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩).trans (by omega)
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card)
          exact ⟨cL, (mfp hcL).1, (mfp hcL).2⟩
        obtain ⟨cL, hcL, hvSL⟩ := hexL
        have hvnotL : v ∉ g.x.A cL := fun h => by
          have : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, h⟩⟩; omega
        have havL : 6 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
        have hav0 : g.x.av v 0 ≤ 5 := by have := g.x.avail_le_12_sub v 0 (g.x.not_mem_S_of_mem_A hvA0); omega
        have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotL).trans (by omega)
        have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
        have hA03 := hall 0 h0H
        have hsw := g.swap_nat hvP hvA0 (by omega) hvnotL hcapL; omega
      ·
        rw [if_neg (by omega : g.x.d4 v ≠ 0)]
        by_contra hgt
        have hdeg3 : degH v = 3 := by dsimp only [C6.need] at hsp; split_ifs at hsp <;> omega
        have hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = 0 := by
          dsimp only [C6.need] at hsp; split_ifs at hsp <;> omega
        have hex01 : ∃ x ∈ ({0, 1} : Finset (Fin 6)), v ∈ g.x.A x := by
          by_contra hnone; push Not at hnone
          have hsub : (g.x.Hv.filter fun x => v ∈ g.x.A x) ⊆ {2, 3} := fun x hx => by
            have hxH : x ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hH_eq ▸ (mfp hx).1
            have hvAx := (mfp hx).2
            simp only [mem_insert, mem_singleton] at hxH ⊢
            rcases hxH with rfl | rfl | rfl | rfl
            · exact absurd hvAx (hnone 0 (by decide))
            · exact absurd hvAx (hnone 1 (by decide))
            · exact Or.inl rfl
            · exact Or.inr rfl
          have := (clc hsub).trans (by decide : ({2, 3} : Finset (Fin 6)).card ≤ 2)
          change degH v ≤ 2 at this; omega
        obtain ⟨x, hx01, hvAx⟩ := hex01
        have hxm : x ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by simp only [mem_insert, mem_singleton] at hx01 ⊢; tauto
        have hxH : x ∈ g.x.Hv := hH_eq.symm ▸ hxm
        have hwx7 : 7 ≤ g.x.w x := by simp only [mem_insert, mem_singleton] at hx01; rcases hx01 with rfl | rfl <;> assumption
        have hmx2 := (hH2 x hxH).1
        have havx4 : g.x.av v x ≤ 4 := by
          have := g.avail_le_d2_add_m_mul_d34 (g.x.not_mem_S_of_mem_A hvAx); rw [hmx2] at this; omega
        have hexL : ∃ cL ∈ g.x.Lg, v ∉ g.x.S cL := by
          have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
          have hinS : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := by
            have := g.x.inS_card v; exact (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card)
          exact ⟨cL, (mfp hcL).1, (mfp hcL).2⟩
        obtain ⟨cL, hcL, hvSL⟩ := hexL
        have hvnotL : v ∉ g.x.A cL := fun h => by
          have : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, h⟩⟩; omega
        have havL : 5 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
        have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotL).trans (by omega)
        have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
        have hAx3 := hall x hxH
        have hsw := g.swap_nat hvP hvAx (by omega) hvnotL hcapL; omega
      ·
        rw [if_pos h4']; dsimp only [C6.need] at hsp; split_ifs at hsp <;> omega
    by_cases hP3 : g.x.P.card = 3
    · have hle9 : ∑ v ∈ g.x.P, degH v ≤ 9 := by
        calc _ ≤ ∑ _v ∈ g.x.P, 3 := sum_le_sum fun v hv => by have := hdegH_le v hv; split_ifs at this <;> omega
          _ = 9 := by simp [hP3]
      omega
    · have hP4_eq : g.x.P.card = 4 := by omega
      have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
      have hle10 : ∑ v ∈ g.x.P, degH v ≤ 10 := by
        calc _ ≤ ∑ v ∈ g.x.P, if g.x.d4 v = 0 then 3 else 2 := sum_le_sum fun v hv => hdegH_le v hv
          _ = ∑ v ∈ g.x.P, (2 + if g.x.d4 v = 0 then 1 else 0) := sum_congr rfl fun v _ => by split_ifs <;> omega
          _ = 2 * g.x.P.card + (g.x.P.filter fun v => g.x.d4 v = 0).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
          _ ≤ 10 := by omega
      omega
  have hno_b0 : ∀ c ∈ R, ∀ b, b < (g.x.A c).card →
      b + 1 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card →
      1 ≤ b := fun c hcR b hb_lt hb_ge => by
    by_contra h0; push Not at h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hb_lt hb_ge
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 0).card)
    have hvA := (mfp hv).1; have hvb := (mfp hv).2
    have hdl := g.degR_add_light_le hR_heavy (b := 0) (by omega) hb_lt hvA hvb
    rw [hL2] at hdl
    exact g.no_tight_w8_L2 (g.x.hAsub c hvA) (hR_heavy c hcR) (hH2 c (hR_subH hcR)).2.1
      (g.x.not_mem_S_of_mem_A hvA) (by omega)
  have hb1_props : ∀ c ∈ R, 1 < (g.x.A c).card →
      ∀ v ∈ g.x.A c, g.x.av v c + 1 ≤ g.x.dR R v + 1 →
        g.x.av v c = 2 ∧ g.x.dR R v = 2 ∧ degH v = 2 ∧
        (g.x.d2 v = 8 → g.x.w c = 6 ∧ (∀ cL ∈ g.x.Lg, g.x.w cL = 3)) ∧
        (g.x.d2 v = 10 ∨ g.x.d2 v = 9 ∨ g.x.d2 v = 8) ∧
        (g.x.d2 v = 9 → (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1) ∧
        (g.x.d2 v = 8 → (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 2) := fun c hcR h1lt v hvA hvb => by
    have hvP := g.x.hAsub c hvA; have hvS := g.x.not_mem_S_of_mem_A hvA
    have ⟨hmc2, hwc8, _⟩ := hH2 c (hR_subH hcR)
    have hav2 := g.avail_ge2_of_w8_stuck hR_heavy hcR hwc8 (b := 1) (by omega) h1lt hvA hvb
    have hdl := g.degR_add_light_le hR_heavy (b := 1) (by omega) h1lt hvA hvb
    rw [hL2] at hdl
    have hLuse : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
      g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 1) (by omega) h1lt hvA hvb (mfp hcL).2 hvSL
    have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
      rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
    have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
    have hdegH_eq : degH v + (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = g.x.need v := by
      have hdisj : Disjoint (g.x.Hv.filter fun x => v ∈ g.x.A x) (g.x.Lg.filter fun cL => v ∈ g.x.A cL) :=
        dlp fun x h1 h2 => by
          have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
      have hu : (g.x.Hv.filter fun x => v ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => v ∈ g.x.A cL) =
          univ.filter fun x => v ∈ g.x.A x := by
        ext x; simp only [C6.Hv, C6.Lg, mem_union, mem_filter, mem_univ, true_and]
        have := g.x.w_ne5 x
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases h6 : 6 ≤ g.x.w x; exact Or.inl ⟨h6, h⟩; exact Or.inr ⟨by omega, h⟩
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
      rw [← cuod hdisj, hu, hdeg]
    have hL_ge : (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card ≤ (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card :=
      clc fun cL hcL => mfr ⟨(mfp hcL).1, hLuse cL (mfp hcL).1 (mfp hcL).2⟩
    have hdegR_le_H : g.x.dR R v ≤ degH v :=
      clc fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
    have hav_sub := g.x.avail_ge_sub v c hvS
    rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
    · exfalso; have hvs := g.x.hs00 v hvP h12'; dsimp only [C6.need] at hdl; rw [if_pos hvs, h12'] at hdl; omega
    · by_cases hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
      · have h2 : g.x.av v c = 2 ∧ g.x.dR R v = 2 ∧ degH v = 2 := by
          dsimp only [C6.need] at hdl hdegH_eq; split_ifs at hdl hdegH_eq <;> omega
        exact ⟨h2.1, h2.2.1, h2.2.2, fun h => by omega, Or.inl h10', fun h => by omega, fun h => by omega⟩
      · exfalso
        have hav4 : 4 ≤ g.x.av v c := by
          by_cases hw6e : g.x.w c = 6
          · omega
          · have hb := g.avail_ge_w3_multi h4' (by have := hR_heavy c hcR; omega) hvS; split_ifs at hb <;> omega
        dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    · have h2 : g.x.av v c = 2 ∧ g.x.dR R v = 2 ∧ degH v = 2 ∧
          (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1 := by
        dsimp only [C6.need] at hdl hdegH_eq; split_ifs at hdl hdegH_eq <;> omega
      exact ⟨h2.1, h2.2.1, h2.2.2.1, fun h => by omega, Or.inr (Or.inl h9'), fun _ => h2.2.2.2, fun h => by omega⟩
    · have h2 : g.x.av v c = 2 ∧ g.x.dR R v = 2 ∧ degH v = 2 ∧
          (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 2 := by
        dsimp only [C6.need] at hdl hdegH_eq; split_ifs at hdl hdegH_eq <;> omega
      have hw6 : g.x.w c = 6 := by
        by_contra hne6
        have hb := g.avail_ge_w3_multi h4' (by have := hR_heavy c hcR; omega) hvS
        rw [h2.2.2.2] at hb; have ha2 := g.x.ha_le2 c; have hwe := g.x.hw_eq c; dsimp only [C6.m] at hmc2
        split_ifs at hb <;> omega
      have hLw3 : ∀ cL ∈ g.x.Lg, g.x.w cL = 3 := fun cL hcL => by
        have hfeq : (g.x.Lg.filter fun cL => v ∈ g.x.S cL) = g.x.Lg :=
          eoscl (fs _ _) (by omega)
        have hcLf : cL ∈ g.x.Lg.filter (fun cL => v ∈ g.x.S cL) := hfeq.symm ▸ hcL
        exact g.x.w_eq3_of_mem_S_light_d4_0 h4' (mfp hcL).2 (mfp hcLf).2
      exact ⟨h2.1, h2.2.1, h2.2.2.1, fun _ => ⟨hw6, hLw3⟩, Or.inr (Or.inr h8'), fun h => by omega, fun _ => h2.2.2.2⟩
  have hb1_disj : ∀ c₁ ∈ R, ∀ c₂ ∈ R, c₁ ≠ c₂ → 1 < (g.x.A c₁).card → 1 < (g.x.A c₂).card →
      ∀ v ∈ g.x.A c₁, v ∈ g.x.A c₂ →
        g.x.av v c₁ + 1 ≤ g.x.dR R v + 1 →
        g.x.av v c₂ + 1 ≤ g.x.dR R v + 1 → False := fun c₁ hc1 c₂ hc2 hne hlt1 hlt2 v hv1 hv2 hb1 hb2 => by
    have p1 := hb1_props c₁ hc1 hlt1 v hv1 hb1
    have p2 := hb1_props c₂ hc2 hlt2 v hv2 hb2
    have hadd := g.x.avail_add_avail v hne (c₁ := c₁) (c₂ := c₂)
      (g.x.not_mem_S_of_mem_A hv1) (g.x.not_mem_S_of_mem_A hv2)
    rw [(hH2 c₁ (hR_subH hc1)).1, (hH2 c₂ (hR_subH hc2)).1] at hadd
    have hd8 : g.x.d2 v = 8 := by rcases p1.2.2.2.2.1 with h | h | h <;> omega
    have ⟨hw1_6, hLw3⟩ := p1.2.2.2.1 hd8
    have ⟨hw2_6, _⟩ := p2.2.2.2.1 hd8
    have hdisjHL : Disjoint g.x.Hv g.x.Lg := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    have huHL : g.x.Hv ∪ g.x.Lg = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
    have hsw := g.x.sum_w; rw [← huHL, sum_union hdisjHL] at hsw
    have hLw6 : ∑ x ∈ g.x.Lg, g.x.w x = 6 := by
      calc _ = ∑ _x ∈ g.x.Lg, 3 := sum_congr rfl fun x hx => hLw3 x hx
        _ = 6 := by simp [hL2]
    have hsub12 : ({c₁, c₂} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact hR_subH (by assumption)
    have hHsp : ∑ x ∈ g.x.Hv, g.x.w x = (∑ x ∈ ({c₁, c₂} : Finset (Fin 6)), g.x.w x) +
        ∑ x ∈ g.x.Hv \ {c₁, c₂}, g.x.w x := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub12]
    have hrc : (g.x.Hv \ {c₁, c₂}).card = 2 := by
      rw [csos hsub12, card_pair hne]; have := g.Light_Heavy_card; omega
    have hr16 : ∑ x ∈ g.x.Hv \ {c₁, c₂}, g.x.w x ≤ 16 := by
      calc _ ≤ ∑ _x ∈ g.x.Hv \ {c₁, c₂}, 8 := sum_le_sum fun x hx => (hH2 x (mem_sdiff.mp hx).1).2.1
        _ = 16 := by simp [hrc]
    rw [hHsp, sum_pair hne, hw1_6, hw2_6] at hsw; omega
  have hno_b3 : ∀ c ∈ R, ∃ b ≤ 2, b < (g.x.A c).card ∧
      b + 1 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card := fun c hcR => by
    obtain ⟨b, hb_lt, hb_ge⟩ := g.x.stuck_witness hcR (hstuck c hcR)
    by_cases hb2 : b ≤ 2
    · exact ⟨b, hb2, hb_lt, hb_ge⟩
    · exfalso
      have hAc_le4 : (g.x.A c).card ≤ 4 := (clc (g.x.hAsub c)).trans hP4
      have hb3 : b = 3 := by omega
      have hAc4 : (g.x.A c).card = 4 := by omega
      have hP4_eq : g.x.P.card = 4 := by
        have hle : (g.x.A c).card ≤ g.x.P.card := clc (g.x.hAsub c); omega
      have hAc_eqP : g.x.A c = g.x.P := eoscl (g.x.hAsub c) (by omega)
      rw [hb3] at hb_ge
      have hBeq : ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 3) = g.x.P := by
        rw [hAc_eqP] at hb_ge ⊢; exact eoscl (fs _ _) (by rw [hP4_eq]; exact hb_ge)
      have hav_le_deg : ∀ v ∈ g.x.P, g.x.av v c ≤ g.x.dR R v + 2 := fun v hv => by
        have hvm : v ∈ (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 3 := hBeq.symm ▸ hv
        have := (mfp hvm).2; omega
      have ⟨hmc2, hwc8, _⟩ := hH2 c (hR_subH hcR)
      have hsL : ∀ cL ∈ g.x.Lg, g.x.s ∉ g.x.S cL → g.x.s ∈ g.x.A cL := fun cL hcL hsSL => by
        by_contra hnot
        have hsA : g.x.s ∈ g.x.A c := hAc_eqP.symm ▸ g.x.hsP
        have havL : g.x.d2 g.x.s ≤ g.x.av g.x.s cL + 4 := by
          have := g.x.avail_ge_sub g.x.s cL hsSL; have := (mfp hcL).2; omega
        have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hnot).trans (by omega)
        have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
        have h8 : 8 ≤ g.x.d2 g.x.s := (mfp g.x.hsP).2
        have hsw := g.swap_nat g.x.hsP hsA (by omega) hnot hcapL
        have hdeg_s := g.x.degR_le_need R g.x.hsP
        have hav_s := hav_le_deg g.x.s g.x.hsP
        rw [hAc4] at hsw; dsimp only [C6.need] at hdeg_s; rw [if_pos rfl] at hdeg_s; omega
      have hs_degH_le : degH g.x.s + 2 ≤ g.x.need g.x.s + (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card := by
        have hdisj : Disjoint (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) (g.x.Lg.filter fun cL => g.x.s ∉ g.x.S cL) :=
          dlp fun x h1 h2 => by
            have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
        have hsub : (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => g.x.s ∉ g.x.S cL) ⊆
            univ.filter fun x => g.x.s ∈ g.x.A x := union_subset
          (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
          (fun cL hcL => mfr ⟨mem_univ _, hsL cL (mfp hcL).1 (mfp hcL).2⟩)
        have hle := clc hsub
        have hdeg := g.x.hAdeg g.x.s g.x.hsP
        change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
        have hsp := cfacfn (s := g.x.Lg) (p := fun cL => g.x.s ∈ g.x.S cL)
        rw [cuod hdisj, hdeg] at hle; change degH g.x.s + _ ≤ _ at hle; omega
      have hs_degR_le : g.x.dR R g.x.s ≤ degH g.x.s :=
        clc fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
      have hs_degR_pos : 1 ≤ g.x.dR R g.x.s := g.x.degR_pos_of_mem_A hcR (hAc_eqP.symm ▸ g.x.hsP)
      have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
      have hs_ge9 : 9 ≤ g.x.d2 g.x.s := by
        have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (g.x.P.filter fun v => ¬ g.x.d4 v = 0).card)
        have huP := (mfp hu).1; have hne0 := (mfp hu).2
        have hd9 : g.x.d2 u = 9 := by
          rcases g.x.P_bounds.2.2.1 u huP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9'⟩ | ⟨h4', _, _⟩ <;> omega
        exact hd9 ▸ g.hsmax u huP
      have hdegH_of_big7 : ∀ x ∈ g.x.Hv, 7 ≤ g.x.w x → 3 ≤ (g.x.A x).card →
          ∀ v ∈ g.x.A x, (g.x.d2 v = 9 → degH v ≤ 2) ∧ (g.x.d2 v = 10 → degH v ≤ 3) := fun x hxH hwx7 hAx3 v hvAx => by
        have hvP := g.x.hAsub x hvAx
        have hmx2 := (hH2 x hxH).1
        have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
        have hdisj : Disjoint (g.x.Hv.filter fun y => v ∈ g.x.A y) (g.x.Lg.filter fun cL => v ∈ g.x.A cL) :=
          dlp fun y h1 h2 => by
            have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
        have hu : (g.x.Hv.filter fun y => v ∈ g.x.A y) ∪ (g.x.Lg.filter fun cL => v ∈ g.x.A cL) =
            univ.filter fun y => v ∈ g.x.A y := by
          ext y; simp only [C6.Hv, C6.Lg, mem_union, mem_filter, mem_univ, true_and]
          have := g.x.w_ne5 y
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h; by_cases h6 : 6 ≤ g.x.w y; exact Or.inl ⟨h6, h⟩; exact Or.inr ⟨by omega, h⟩
        have hsp := cuod hdisj; rw [hu, hdeg] at hsp; change g.x.need v = degH v + _ at hsp
        constructor
        · intro hd9; by_contra hgt
          have hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = 0 := by
            dsimp only [C6.need] at hsp; split_ifs at hsp <;> omega
          have h43 : g.x.d4 v + g.x.d3 v = 1 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ <;> omega
          have hexL : ∃ cL ∈ g.x.Lg, v ∉ g.x.S cL := by
            have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
            have hinS : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := by
              have := g.x.inS_card v; exact (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card)
            exact ⟨cL, (mfp hcL).1, (mfp hcL).2⟩
          obtain ⟨cL, hcL, hvSL⟩ := hexL
          have hvnotL : v ∉ g.x.A cL := fun h => by
            have : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, h⟩⟩; omega
          have havL : 5 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
          have havx4 : g.x.av v x ≤ 4 := by
            have := g.avail_le_d2_add_m_mul_d34 (g.x.not_mem_S_of_mem_A hvAx); rw [hmx2] at this; omega
          have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotL).trans (by omega)
          have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
          have hsw := g.swap_nat hvP hvAx (by omega) hvnotL hcapL; omega
        · intro hd10; by_contra hgt
          have hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = 0 := by
            dsimp only [C6.need] at hsp; split_ifs at hsp <;> omega
          have h43 : g.x.d4 v + g.x.d3 v = 1 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
          have hexL : ∃ cL ∈ g.x.Lg, v ∉ g.x.S cL := by
            have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
            have hinS : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ 1 := by
              have := g.x.inS_card v; exact (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card)
            exact ⟨cL, (mfp hcL).1, (mfp hcL).2⟩
          obtain ⟨cL, hcL, hvSL⟩ := hexL
          have hvnotL : v ∉ g.x.A cL := fun h => by
            have : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, h⟩⟩; omega
          have havL : 6 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL hvSL; have := (mfp hcL).2; omega
          have havx5 : g.x.av v x ≤ 5 := by have := g.x.avail_le_12_sub v x (g.x.not_mem_S_of_mem_A hvAx); omega
          have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hvnotL).trans (by omega)
          have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
          have hsw := g.swap_nat hvP hvAx (by omega) hvnotL hcapL; omega
      have hsAc : g.x.s ∈ g.x.A c := hAc_eqP.symm ▸ g.x.hsP
      have hsS : g.x.s ∉ g.x.S c := g.x.not_mem_S_of_mem_A hsAc
      have hs_av_le := hav_le_deg g.x.s g.x.hsP
      have hinS_s : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card ≤ g.x.d4 g.x.s + g.x.d3 g.x.s := by
        rw [← g.x.inS_card g.x.s]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
      rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨hs4, hs3, hs12⟩ | ⟨hs4, hs3, hs10⟩ | ⟨hs4, hs3, hs9⟩ | ⟨hs4, hs3, hs8⟩
      ·
        have hdegHs : degH g.x.s ≤ 3 := by dsimp only [C6.need] at hs_degH_le; rw [if_pos rfl, hs12] at hs_degH_le; omega
        have hwc7 : 7 ≤ g.x.w c := by have := g.x.avail_ge_sub g.x.s c hsS; omega
        have hs_notS_all : ∀ x : Fin 6, g.x.s ∉ g.x.S x := fun x hx => by
          have : 0 < (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card := card_pos.mpr ⟨x, mfr ⟨mem_univ _, hx⟩⟩
          have := g.x.inS_card g.x.s; omega
        have hsum10 : ∑ x ∈ g.x.Hv, (g.x.A x).card ≤ 10 := by
          rw [hsum_degH]
          have hbd : ∀ v ∈ g.x.P, degH v ≤ 2 + if g.x.d4 v = 0 then 1 else 0 := fun v hvP => by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, h12'⟩ | ⟨h4', _, h10'⟩ | ⟨h4', _, h9'⟩ | ⟨h4', _, h8'⟩
            · have := g.x.hs00 v hvP h12'; rw [this, if_pos (this ▸ h4')]; omega
            · rw [if_pos h4']; exact (hdegH_of_big7 c (hR_subH hcR) hwc7 (by omega) v (hAc_eqP.symm ▸ hvP)).2 h10'
            · rw [if_neg (by omega)]; exact (hdegH_of_big7 c (hR_subH hcR) hwc7 (by omega) v (hAc_eqP.symm ▸ hvP)).1 h9'
            · rw [if_pos h4']
              have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
              have hle : degH v ≤ g.x.need v := (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
              dsimp only [C6.need] at hle; split_ifs at hle <;> omega
          calc _ ≤ ∑ v ∈ g.x.P, (2 + if g.x.d4 v = 0 then 1 else 0) := sum_le_sum hbd
            _ = 2 * g.x.P.card + (g.x.P.filter fun v => g.x.d4 v = 0).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
            _ ≤ 10 := by omega
        have hex_c' : ∃ c' ∈ g.x.Hv, c' ≠ c ∧ g.x.s ∉ g.x.A c' := by
          have hsp := cfacfn (s := g.x.Hv) (p := fun x => g.x.s ∈ g.x.A x)
          change degH g.x.s + _ = _ at hsp
          have hH4 : g.x.Hv.card = 4 := by have := g.Light_Heavy_card; omega
          obtain ⟨c', hc'⟩ := card_pos.mp (by omega : 0 < (g.x.Hv.filter fun x => g.x.s ∉ g.x.A x).card)
          exact ⟨c', (mfp hc').1, fun h => (mfp hc').2 (h ▸ hsAc), (mfp hc').2⟩
        obtain ⟨c', hc'H, hc'ne, hs_notAc'⟩ := hex_c'
        have ⟨hmc'2, hwc'8, hcapc'4⟩ := hH2 c' hc'H
        have havsc'4 : 4 ≤ g.x.av g.x.s c' := by have := g.x.avail_ge_sub g.x.s c' (hs_notS_all c'); omega
        have hAc'_le3 : (g.x.A c').card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hs_notAc').trans (by omega)
        have hsw_s := g.swap_nat g.x.hsP hsAc (by omega) hs_notAc' (by omega); rw [hAc4] at hsw_s
        by_cases hAc'2 : (g.x.A c').card ≤ 2
        ·
          have hdegR3 : g.x.dR R g.x.s = 3 := by omega
          have hAc'eq2 : (g.x.A c').card = 2 := by omega
          have hR_er2 : ((R.filter fun x => g.x.s ∈ g.x.A x).erase c).card = 2 := by
            rw [ceom (mfr ⟨hcR, hsAc⟩)]; change g.x.dR R g.x.s - 1 = 2; omega
          obtain ⟨c₁, hc1m, c₂, hc2m, hc12⟩ := one_lt_card.mp (by omega : 1 < ((R.filter fun x => g.x.s ∈ g.x.A x).erase c).card)
          have hc1ne : c₁ ≠ c := (mem_erase.mp hc1m).1
          have hc2ne : c₂ ≠ c := (mem_erase.mp hc2m).1
          have hc1R : c₁ ∈ R := (mfp (mem_of_mem_erase hc1m)).1
          have hc2R : c₂ ∈ R := (mfp (mem_of_mem_erase hc2m)).1
          have hsA1 : g.x.s ∈ g.x.A c₁ := (mfp (mem_of_mem_erase hc1m)).2
          have hsA2 : g.x.s ∈ g.x.A c₂ := (mfp (mem_of_mem_erase hc2m)).2
          have hc1ne' : c₁ ≠ c' := fun h => hs_notAc' (h ▸ hsA1)
          have hc2ne' : c₂ ≠ c' := fun h => hs_notAc' (h ▸ hsA2)
          have hHeq4 : g.x.Hv = {c, c', c₁, c₂} := by
            have hsub : ({c, c', c₁, c₂} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> [exact hR_subH hcR; exact hc'H; exact hR_subH hc1R; exact hR_subH hc2R]
            have h4c : ({c, c', c₁, c₂} : Finset (Fin 6)).card = 4 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hc12]
              · simp [hc1ne'.symm, hc2ne'.symm]
              · simp [hc'ne.symm, hc1ne.symm, hc2ne.symm]
            exact (eoscl hsub (by have := g.Light_Heavy_card; omega)).symm
          have hsum4 : (g.x.A c).card + (g.x.A c').card + (g.x.A c₁).card + (g.x.A c₂).card ≤ 10 := by
            rw [hHeq4] at hsum10
            rw [sum_insert (by simp [hc'ne.symm, hc1ne.symm, hc2ne.symm]),
                sum_insert (by simp [hc1ne'.symm, hc2ne'.symm]), sum_pair hc12] at hsum10; omega
          have hex_le2 : ∃ x ∈ ({c₁, c₂} : Finset (Fin 6)), x ∈ R ∧ g.x.s ∈ g.x.A x ∧ (g.x.A x).card ≤ 2 := by
            by_cases h1 : (g.x.A c₁).card ≤ 2
            · exact ⟨c₁, by simp, hc1R, hsA1, h1⟩
            · exact ⟨c₂, by simp, hc2R, hsA2, by omega⟩
          obtain ⟨x, _, hxR, hsAx, hAx2⟩ := hex_le2
          obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
          have hbx1 : bx = 1 := by have := hno_b0 x hxR bx hbx_lt hbx_ge; omega
          rw [hbx1] at hbx_lt hbx_ge
          have hBx_eq : ((g.x.A x).filter fun v => g.x.av v x + 1 ≤ g.x.dR R v + 1) = g.x.A x :=
            eoscl (fs _ _) (by omega)
          have hsBx : g.x.s ∈ (g.x.A x).filter fun v => g.x.av v x + 1 ≤ g.x.dR R v + 1 := hBx_eq.symm ▸ hsAx
          have hp := hb1_props x hxR hbx_lt g.x.s hsAx (mfp hsBx).2
          rcases hp.2.2.2.2.1 with h | h | h <;> omega
        ·
          have hAc'eq3 : (g.x.A c').card = 3 := by omega
          have hAc'_eq : g.x.A c' = g.x.P.erase g.x.s := (g.Ac_eq_erase_of_card3 g.x.hsP hs_notAc' (by omega)).2
          have hH_er2 : ((g.x.Hv.erase c).erase c').card = 2 := by
            rw [ceom (mem_erase.mpr ⟨hc'ne, hc'H⟩), ceom (hR_subH hcR)]
            have := g.Light_Heavy_card; omega
          obtain ⟨c₁, hc1m, c₂, hc2m, hc12⟩ := one_lt_card.mp (by omega : 1 < ((g.x.Hv.erase c).erase c').card)
          have hc1ne' : c₁ ≠ c' := (mem_erase.mp hc1m).1
          have hc2ne' : c₂ ≠ c' := (mem_erase.mp hc2m).1
          have hc1ne : c₁ ≠ c := (mem_erase.mp (mem_of_mem_erase hc1m)).1
          have hc2ne : c₂ ≠ c := (mem_erase.mp (mem_of_mem_erase hc2m)).1
          have hc1H : c₁ ∈ g.x.Hv := mem_of_mem_erase (mem_of_mem_erase hc1m)
          have hc2H : c₂ ∈ g.x.Hv := mem_of_mem_erase (mem_of_mem_erase hc2m)
          have hHeq4 : g.x.Hv = {c, c', c₁, c₂} := by
            have hsub : ({c, c', c₁, c₂} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> [exact hR_subH hcR; exact hc'H; exact hc1H; exact hc2H]
            have h4c : ({c, c', c₁, c₂} : Finset (Fin 6)).card = 4 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hc12]
              · simp [hc1ne'.symm, hc2ne'.symm]
              · simp [hc'ne.symm, hc1ne.symm, hc2ne.symm]
            exact (eoscl hsub (by have := g.Light_Heavy_card; omega)).symm
          have hsum4 : (g.x.A c).card + (g.x.A c').card + (g.x.A c₁).card + (g.x.A c₂).card ≤ 10 := by
            rw [hHeq4] at hsum10
            rw [sum_insert (by simp [hc'ne.symm, hc1ne.symm, hc2ne.symm]),
                sum_insert (by simp [hc1ne'.symm, hc2ne'.symm]), sum_pair hc12] at hsum10; omega
          have hex_le1 : ∃ x ∈ ({c₁, c₂} : Finset (Fin 6)), x ∈ g.x.Hv ∧ (g.x.A x).card ≤ 1 := by
            by_cases h1 : (g.x.A c₁).card ≤ 1
            · exact ⟨c₁, by simp, hc1H, h1⟩
            · exact ⟨c₂, by simp, hc2H, by omega⟩
          obtain ⟨x, _, hxH, hAx1⟩ := hex_le1
          have hxnotR : x ∉ R := fun hxR => by
            obtain ⟨bx, hbx_lt, hbx_ge⟩ := g.x.stuck_witness hxR (hstuck x hxR)
            have := hno_b0 x hxR bx hbx_lt hbx_ge; omega
          have hdegR_le2 : g.x.dR R g.x.s ≤ 2 := by
            have hsub : (R.filter fun y => g.x.s ∈ g.x.A y) ⊆ (g.x.Hv.erase c').erase x := fun y hy => by
              have hyR := (mfp hy).1; have hsAy := (mfp hy).2
              exact mem_erase.mpr ⟨fun h => hxnotR (h ▸ hyR), mem_erase.mpr ⟨fun h => hs_notAc' (h ▸ hsAy), hR_subH hyR⟩⟩
            have hxne' : x ≠ c' := by
              have : x ∈ ({c₁, c₂} : Finset (Fin 6)) := by assumption
              simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl <;> assumption
            exact (clc hsub).trans (by
              rw [ceom (mem_erase.mpr ⟨hxne', hxH⟩), ceom hc'H]
              have := g.Light_Heavy_card; omega)
          have hwc_eq8 : g.x.w c = 8 := by have := g.x.avail_ge_sub g.x.s c hsS; omega
          have hex_v9 : ∃ v ∈ g.x.P, g.x.d2 v = 9 ∧ v ∉ g.x.A x := by
            have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
            have hge2 : 2 ≤ (g.x.P.filter fun v => ¬ g.x.d4 v = 0).card := by omega
            have hdiff : 1 ≤ ((g.x.P.filter fun v => ¬ g.x.d4 v = 0) \ g.x.A x).card := by
              have hle := clc (sdiff_subset (s := g.x.P.filter fun v => ¬ g.x.d4 v = 0) (t := g.x.A x))
              have hsp2 := csaci (g.x.P.filter fun v => ¬ g.x.d4 v = 0) (g.x.A x)
              have hi : ((g.x.P.filter fun v => ¬ g.x.d4 v = 0) ∩ g.x.A x).card ≤ (g.x.A x).card := clc inter_subset_right
              omega
            obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.P.filter fun v => ¬ g.x.d4 v = 0) \ g.x.A x).card)
            have hvP := (mfp (mem_sdiff.mp hv).1).1
            have hne0 := (mfp (mem_sdiff.mp hv).1).2
            have hd9 : g.x.d2 v = 9 := by
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, _⟩ | ⟨h4', _, _⟩ | ⟨_, _, h9'⟩ | ⟨h4', _, _⟩ <;> omega
            exact ⟨v, hvP, hd9, (mem_sdiff.mp hv).2⟩
          obtain ⟨v, hvP, hd9, hv_notAx⟩ := hex_v9
          have hvAc : v ∈ g.x.A c := hAc_eqP.symm ▸ hvP
          have havvc3 : g.x.av v c ≤ 3 := by
            have h43 : g.x.d4 v + g.x.d3 v = 1 := by
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ <;> omega
            have := g.avail_le_d2_add_m_mul_d34 (g.x.not_mem_S_of_mem_A hvAc); rw [hmc2] at this; omega
          by_cases hvSx : v ∉ g.x.S x
          · have ⟨_, hwx8, hcapx4⟩ := hH2 x hxH
            have havvx2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwx8 hvSx
            have hsw := g.swap_nat hvP hvAc (by omega) hv_notAx (by omega); rw [hAc4] at hsw; omega
          ·
            push Not at hvSx
            have hv_notSL : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL := fun cL hcL hvSL => by
              have hne : cL ≠ x := fun h => by have := (mfp hcL).2; rw [h] at this; have := (mfp hxH).2; omega
              have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card :=
                (card_pair hne).symm.trans_le (clc fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              have h43 : g.x.d4 v + g.x.d3 v = 1 := by
                rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', h3', _⟩ | ⟨_, _, h⟩ <;> omega
              have := g.x.inS_card v; omega
            have hvL : ∀ cL ∈ g.x.Lg, v ∈ g.x.A cL := fun cL hcL => by
              by_contra hnot
              have havL : 5 ≤ g.x.av v cL := by have := g.x.avail_ge_sub v cL (hv_notSL cL hcL); have := (mfp hcL).2; omega
              have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem hvP hnot).trans (by omega)
              have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
              have hsw := g.swap_nat hvP hvAc (by omega) hnot hcapL; rw [hAc4] at hsw; omega
            have hnes : v ≠ g.x.s := fun h => by rw [h] at hd9; omega
            have hvAc' : v ∈ g.x.A c' := hAc'_eq.symm ▸ mem_erase.mpr ⟨hnes, hvP⟩
            have hdisj : Disjoint ({c, c'} : Finset (Fin 6)) g.x.Lg := dlp fun y h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1; have hLw := (mfp h2).2
              rcases h1 with hy | hy
              · rw [hy] at hLw; have := hR_heavy c hcR; omega
              · rw [hy] at hLw; have := (mfp hc'H).2; omega
            have hsub : ({c, c'} : Finset (Fin 6)) ∪ g.x.Lg ⊆ univ.filter fun y => v ∈ g.x.A y := union_subset
              (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mfr ⟨mem_univ _, hvL cL hcL⟩)
            have hle := clc hsub
            have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
            rw [cuod hdisj, card_pair hc'ne.symm, hL2, hdeg] at hle
            dsimp only [C6.need] at hle; rw [if_neg hnes, hd9] at hle; omega
      ·
        have hdegHs2 : degH g.x.s ≤ 2 := by dsimp only [C6.need] at hs_degH_le; rw [if_pos rfl, hs10] at hs_degH_le; omega
        have hex_two3 : ∃ c₁ ∈ g.x.Hv.erase c, ∃ c₂ ∈ g.x.Hv.erase c, c₁ ≠ c₂ ∧
            (g.x.A c₁).card = 3 ∧ (g.x.A c₂).card = 3 ∧ g.x.s ∉ g.x.A c₁ ∧ g.x.s ∉ g.x.A c₂ := by
          by_cases h0L : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card = 0
          ·
            have hdeg1 : degH g.x.s = 1 := by dsimp only [C6.need] at hs_degH_le; rw [if_pos rfl, hs10] at hs_degH_le; omega
            have hs_notA_er : ∀ x ∈ g.x.Hv.erase c, g.x.s ∉ g.x.A x := fun x hx hsAx => by
              have h2 : 2 ≤ degH g.x.s := (card_pair (mem_erase.mp hx).1).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with h | h
                · rw [h]; exact mfr ⟨mem_of_mem_erase hx, hsAx⟩
                · rw [h]; exact mfr ⟨hR_subH hcR, hsAc⟩)
              omega
            have hsp := cfacfn (s := g.x.Hv.erase c) (p := fun x => g.x.s ∈ g.x.S x)
            have hSin : ((g.x.Hv.erase c).filter fun x => g.x.s ∈ g.x.S x).card ≤ 1 := by
              have := g.x.inS_card g.x.s; exact (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
            have her3 : (g.x.Hv.erase c).card = 3 := by rw [ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega
            obtain ⟨c₁, hc1m, c₂, hc2m, hc12⟩ := one_lt_card.mp (by omega : 1 < ((g.x.Hv.erase c).filter fun x => g.x.s ∉ g.x.S x).card)
            have h3_of : ∀ x ∈ (g.x.Hv.erase c).filter fun x => g.x.s ∉ g.x.S x, (g.x.A x).card = 3 := fun x hx => by
              have hxer := (mfp hx).1; have hsSx := (mfp hx).2
              have hxH := mem_of_mem_erase hxer; have hxne := (mem_erase.mp hxer).1
              have hsnotAx := hs_notA_er x hxer
              have ⟨hmx2, hwx8, hcapx4⟩ := hH2 x hxH
              have hAx3 : (g.x.A x).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotAx).trans (by omega)
              by_contra hne3
              have hAx2 : (g.x.A x).card ≤ 2 := by omega
              have havx : 2 ≤ g.x.av g.x.s x := by have := g.x.avail_ge_sub g.x.s x hsSx; omega
              have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotAx (by omega); rw [hAc4] at hsw
              have hadd := g.x.avail_add_avail g.x.s hxne.symm (c₁ := c) (c₂ := x) hsS hsSx
              rw [hmc2, hmx2] at hadd; omega
            exact ⟨c₁, (mfp hc1m).1, c₂, (mfp hc2m).1, hc12,
              h3_of c₁ hc1m, h3_of c₂ hc2m, hs_notA_er c₁ (mfp hc1m).1, hs_notA_er c₂ (mfp hc2m).1⟩
          ·
            have h1L : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card = 1 := by omega
            have hs_notS_H : ∀ x ∈ g.x.Hv, g.x.s ∉ g.x.S x := fun x hxH hsSx => by
              obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card)
              have hne : cL ≠ x := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp hxH).2; omega
              have h2 : 2 ≤ (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card :=
                (card_pair hne).symm.trans_le (clc fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy
                  rcases hy with rfl | rfl
                  · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
                  · exact mfr ⟨mem_univ _, hsSx⟩)
              have := g.x.inS_card g.x.s; omega
            have hsp := cfacfn (s := g.x.Hv) (p := fun x => g.x.s ∈ g.x.A x)
            change degH g.x.s + _ = _ at hsp
            have hH4 : g.x.Hv.card = 4 := by have := g.Light_Heavy_card; omega
            obtain ⟨c₁, hc1m, c₂, hc2m, hc12⟩ := one_lt_card.mp (by omega : 1 < (g.x.Hv.filter fun x => g.x.s ∉ g.x.A x).card)
            have h3_of : ∀ x ∈ g.x.Hv.filter fun x => g.x.s ∉ g.x.A x, (g.x.A x).card = 3 := fun x hx => by
              have hxH := (mfp hx).1; have hsnotAx := (mfp hx).2
              have ⟨_, hwx8, hcapx4⟩ := hH2 x hxH
              have hAx3 : (g.x.A x).card ≤ 3 := (g.Ac_le3_of_not_mem g.x.hsP hsnotAx).trans (by omega)
              have havx4 : 4 ≤ g.x.av g.x.s x := by
                by_cases hwx6 : g.x.w x = 6
                · have := g.x.avail_ge_sub g.x.s x (hs_notS_H x hxH); omega
                · have hb := g.avail_ge_w3_multi hs4 (by have := (mfp hxH).2; omega) (hs_notS_H x hxH)
                  rw [h1L] at hb; split_ifs at hb <;> omega
              have hsw := g.swap_nat g.x.hsP hsAc (by omega) hsnotAx (by omega); rw [hAc4] at hsw; omega
            have hc1ne : c₁ ≠ c := fun h => (mfp hc1m).2 (h ▸ hsAc)
            have hc2ne : c₂ ≠ c := fun h => (mfp hc2m).2 (h ▸ hsAc)
            exact ⟨c₁, mem_erase.mpr ⟨hc1ne, (mfp hc1m).1⟩, c₂, mem_erase.mpr ⟨hc2ne, (mfp hc2m).1⟩,
              hc12, h3_of c₁ hc1m, h3_of c₂ hc2m, (mfp hc1m).2, (mfp hc2m).2⟩
        obtain ⟨c₁, hc1er, c₂, hc2er, hc12, hAc1_3, hAc2_3, hsnot1, hsnot2⟩ := hex_two3
        have hsum_ge10 : 10 ≤ ∑ x ∈ g.x.Hv, (g.x.A x).card := by
          have hsub : ({c, c₁, c₂} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> [exact hR_subH hcR; exact mem_of_mem_erase hc1er; exact mem_of_mem_erase hc2er]
          calc 10 = (g.x.A c).card + (g.x.A c₁).card + (g.x.A c₂).card := by omega
            _ = ∑ x ∈ ({c, c₁, c₂} : Finset (Fin 6)), (g.x.A x).card := by
              rw [sum_insert (by simp [(mem_erase.mp hc1er).1.symm, (mem_erase.mp hc2er).1.symm]), sum_pair hc12]; omega
            _ ≤ _ := sum_le_sum_of_subset hsub
        have hex_big7 : ∃ x ∈ g.x.Hv, 7 ≤ g.x.w x ∧ 3 ≤ (g.x.A x).card ∧ g.x.P.erase g.x.s ⊆ g.x.A x := by
          by_cases hc01 : c = 0 ∨ c = 1
          · exact ⟨c, hR_subH hcR, by rcases hc01 with rfl | rfl <;> assumption, by omega,
              (erase_subset _ _).trans (hAc_eqP.symm ▸ Subset.rfl)⟩
          · have h12_01 : (c₁ = 0 ∨ c₁ = 1) ∨ (c₂ = 0 ∨ c₂ = 1) := by
              have hm0 : c ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hH_eq ▸ hR_subH hcR
              have hm1 : c₁ ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hH_eq ▸ mem_of_mem_erase hc1er
              have hm2 : c₂ ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hH_eq ▸ mem_of_mem_erase hc2er
              have hne1 := (mem_erase.mp hc1er).1; have hne2 := (mem_erase.mp hc2er).1
              simp only [mem_insert, mem_singleton] at hm0 hm1 hm2
              rcases hm0 with rfl | rfl | rfl | rfl <;> rcases hm1 with rfl | rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl | rfl <;> tauto
            rcases h12_01 with h1 | h2
            · exact ⟨c₁, mem_of_mem_erase hc1er, by rcases h1 with rfl | rfl <;> assumption, by omega,
                (g.Ac_eq_erase_of_card3 g.x.hsP hsnot1 (by omega)).2.symm ▸ Subset.rfl⟩
            · exact ⟨c₂, mem_of_mem_erase hc2er, by rcases h2 with rfl | rfl <;> assumption, by omega,
                (g.Ac_eq_erase_of_card3 g.x.hsP hsnot2 (by omega)).2.symm ▸ Subset.rfl⟩
        obtain ⟨x, hxH, hwx7, hAx3, hPsubAx⟩ := hex_big7
        have hsum_le9 : ∑ y ∈ g.x.Hv, (g.x.A y).card ≤ 9 := by
          rw [hsum_degH]
          have hbd : ∀ v ∈ g.x.P, degH v ≤ 2 + if v ≠ g.x.s ∧ g.x.d4 v = 0 then 1 else 0 := fun v hvP => by
            by_cases hvs : v = g.x.s
            · rw [if_neg (by simp [hvs]), hvs]; exact hdegHs2
            · have hvAx : v ∈ g.x.A x := hPsubAx (mem_erase.mpr ⟨hvs, hvP⟩)
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', _, h12'⟩ | ⟨h4', _, h10'⟩ | ⟨h4', _, h9'⟩ | ⟨h4', _, h8'⟩
              · have := g.hsmax v hvP; omega
              · rw [if_pos ⟨hvs, h4'⟩]; exact (hdegH_of_big7 x hxH hwx7 hAx3 v hvAx).2 h10'
              · rw [if_neg (by omega)]; exact (hdegH_of_big7 x hxH hwx7 hAx3 v hvAx).1 h9'
              · rw [if_pos ⟨hvs, h4'⟩]
                have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
                have hle : degH v ≤ g.x.need v := (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
                dsimp only [C6.need] at hle; split_ifs at hle <;> omega
          have hcnt_le1 : (g.x.P.filter fun v => v ≠ g.x.s ∧ g.x.d4 v = 0).card ≤ 1 := by
            have hsub : (g.x.P.filter fun v => v ≠ g.x.s ∧ g.x.d4 v = 0) ⊆ (g.x.P.filter fun v => g.x.d4 v = 0).erase g.x.s :=
              fun v hv => mem_erase.mpr ⟨(mfp hv).2.1, mfr ⟨(mfp hv).1, (mfp hv).2.2⟩⟩
            have hsm : g.x.s ∈ g.x.P.filter fun v => g.x.d4 v = 0 := mfr ⟨g.x.hsP, hs4⟩
            exact (clc hsub).trans (by rw [ceom hsm]; omega)
          calc _ ≤ ∑ v ∈ g.x.P, (2 + if v ≠ g.x.s ∧ g.x.d4 v = 0 then 1 else 0) := sum_le_sum hbd
            _ = 2 * g.x.P.card + (g.x.P.filter fun v => v ≠ g.x.s ∧ g.x.d4 v = 0).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
            _ ≤ 9 := by omega
        omega
      ·
        have hdeg1 : degH g.x.s = 1 ∧ (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card = 1 := by
          dsimp only [C6.need] at hs_degH_le; rw [if_pos rfl, hs9] at hs_degH_le; omega
        have hs_notA_er : ∀ x ∈ g.x.Hv.erase c, g.x.s ∉ g.x.A x := fun x hx hsAx => by
          have h2 : 2 ≤ degH g.x.s := (card_pair (mem_erase.mp hx).1).symm.trans_le (clc fun y hy => by
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with h | h
            · rw [h]; exact mfr ⟨mem_of_mem_erase hx, hsAx⟩
            · rw [h]; exact mfr ⟨hR_subH hcR, hsAc⟩)
          omega
        have hs_notS_er : ∀ x ∈ g.x.Hv.erase c, g.x.s ∉ g.x.S x := fun x hx hsSx => by
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card)
          have hne : cL ≠ x := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp (mem_of_mem_erase hx)).2; omega
          have h2 : 2 ≤ (univ.filter fun y : Fin 6 => g.x.s ∈ g.x.S y).card :=
            (card_pair hne).symm.trans_le (clc fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
              · exact mfr ⟨mem_univ _, hsSx⟩)
          have := g.x.inS_card g.x.s; omega
        have hge2_er : ∀ x ∈ g.x.Hv.erase c, 2 ≤ (g.x.A x).card := fun x hx => by
          by_contra hlt
          have ⟨_, hwx8, hcapx4⟩ := hH2 x (mem_of_mem_erase hx)
          have havx2 := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hwx8 (hs_notS_er x hx)
          have hsw := g.swap_nat g.x.hsP hsAc (by omega) (hs_notA_er x hx) (by omega); rw [hAc4] at hsw; omega
        have hatmost1_eq2 : ((g.x.Hv.erase c).filter fun x => (g.x.A x).card = 2).card ≤ 1 := by
          by_contra hgt
          obtain ⟨x₁, hx1m, x₂, hx2m, hx12⟩ := one_lt_card.mp (by omega : 1 < ((g.x.Hv.erase c).filter fun x => (g.x.A x).card = 2).card)
          have hx1er := (mfp hx1m).1; have hx1_2 := (mfp hx1m).2
          have hx2er := (mfp hx2m).1; have hx2_2 := (mfp hx2m).2
          have ⟨hm1, hw1, hcap1⟩ := hH2 x₁ (mem_of_mem_erase hx1er)
          have ⟨hm2, hw2, hcap2⟩ := hH2 x₂ (mem_of_mem_erase hx2er)
          have hav1 := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hw1 (hs_notS_er x₁ hx1er)
          have hav2 := g.x.avail_ge2_of_d2_ge9_w8 g.x.hsP (by omega) hw2 (hs_notS_er x₂ hx2er)
          have hsw1 := g.swap_nat g.x.hsP hsAc (by omega) (hs_notA_er x₁ hx1er) (by omega); rw [hAc4, hx1_2] at hsw1
          have hsw2 := g.swap_nat g.x.hsP hsAc (by omega) (hs_notA_er x₂ hx2er) (by omega); rw [hAc4, hx2_2] at hsw2
          have hadd := g.x.avail_add_avail g.x.s hx12 (c₁ := x₁) (c₂ := x₂) (hs_notS_er x₁ hx1er) (hs_notS_er x₂ hx2er)
          rw [hm1, hm2] at hadd; omega
        have hsum_ge12 : 12 ≤ ∑ x ∈ g.x.Hv, (g.x.A x).card := by
          rw [← add_sum_erase g.x.Hv (fun x => (g.x.A x).card) (hR_subH hcR)]
          have her3 : (g.x.Hv.erase c).card = 3 := by rw [ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega
          have h8 : 8 ≤ ∑ x ∈ g.x.Hv.erase c, (g.x.A x).card := by
            calc 8 ≤ 3 * (g.x.Hv.erase c).card - ((g.x.Hv.erase c).filter fun x => (g.x.A x).card = 2).card := by omega
              _ ≤ ∑ x ∈ g.x.Hv.erase c, (g.x.A x).card := by
                have hsp := sum_filter_add_sum_filter_not (g.x.Hv.erase c) (fun x => (g.x.A x).card = 2) (fun x => (g.x.A x).card)
                have s1 : 2 * ((g.x.Hv.erase c).filter fun x => (g.x.A x).card = 2).card ≤
                    ∑ x ∈ (g.x.Hv.erase c).filter fun x => (g.x.A x).card = 2, (g.x.A x).card := by
                  calc _ = ∑ _x ∈ (g.x.Hv.erase c).filter fun x => (g.x.A x).card = 2, 2 := by simp [mul_comm]
                    _ ≤ _ := sum_le_sum fun x hx => by have := (mfp hx).2; omega
                have s2 : 3 * ((g.x.Hv.erase c).filter fun x => ¬ (g.x.A x).card = 2).card ≤
                    ∑ x ∈ (g.x.Hv.erase c).filter fun x => ¬ (g.x.A x).card = 2, (g.x.A x).card := by
                  calc _ = ∑ _x ∈ (g.x.Hv.erase c).filter fun x => ¬ (g.x.A x).card = 2, 3 := by simp [mul_comm]
                    _ ≤ _ := sum_le_sum fun x hx => by have := hge2_er x (mfp hx).1; have := (mfp hx).2; omega
                have hcs := cfacfn (s := g.x.Hv.erase c) (p := fun x => (g.x.A x).card = 2)
                omega
          omega
        have hsum_le10 : ∑ x ∈ g.x.Hv, (g.x.A x).card ≤ 10 := by
          rw [hsum_degH, ← add_sum_erase g.x.P degH g.x.hsP]
          have h9 : ∑ v ∈ g.x.P.erase g.x.s, degH v ≤ 9 := by
            calc _ ≤ ∑ _v ∈ g.x.P.erase g.x.s, 3 := sum_le_sum fun v hv => by
                  have hvP := mem_of_mem_erase hv
                  have hmax := g.hsmax v hvP
                  have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
                  have hle : degH v ≤ g.x.need v := (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
                  dsimp only [C6.need] at hle; split_ifs at hle <;> omega
              _ = 9 := by rw [sum_const, smul_eq_mul, ceom g.x.hsP, hP4_eq]
          omega
        omega
      · omega
  have hR_b12 : ∀ c ∈ R, ∃ b, (b = 1 ∨ b = 2) ∧ b < (g.x.A c).card ∧
      b + 1 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + b).card := fun c hcR => by
    obtain ⟨b, hb2, hb_lt, hb_ge⟩ := hno_b3 c hcR
    have hb1 := hno_b0 c hcR b hb_lt hb_ge
    exact ⟨b, by omega, hb_lt, hb_ge⟩
  have hb2_deg_le2 : ∀ c ∈ R, 2 < (g.x.A c).card → ∀ v ∈ g.x.A c,
      g.x.av v c + 1 ≤ g.x.dR R v + 2 → g.x.dR R v ≤ 2 →
      degH v ≤ 2 ∧ (g.x.d2 v = 10 ∨ g.x.d2 v = 9 ∨ g.x.d2 v = 8) ∧
      (g.x.d2 v = 10 → (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0) := fun c hcR h2lt v hvA hvb hdeg2 => by
    have hvP := g.x.hAsub c hvA; have hvS := g.x.not_mem_S_of_mem_A hvA
    have ⟨_, hwc8, _⟩ := hH2 c (hR_subH hcR)
    have hLuse : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
      g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) h2lt hvA hvb (mfp hcL).2 hvSL
    have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
      rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
    have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
    have hdegH_eq : degH v + (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = g.x.need v := by
      have hdisj : Disjoint (g.x.Hv.filter fun x => v ∈ g.x.A x) (g.x.Lg.filter fun cL => v ∈ g.x.A cL) :=
        dlp fun x h1 h2 => by
          have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
      have hu : (g.x.Hv.filter fun x => v ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => v ∈ g.x.A cL) =
          univ.filter fun x => v ∈ g.x.A x := by
        ext x; simp only [C6.Hv, C6.Lg, mem_union, mem_filter, mem_univ, true_and]
        have := g.x.w_ne5 x
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases h6 : 6 ≤ g.x.w x; exact Or.inl ⟨h6, h⟩; exact Or.inr ⟨by omega, h⟩
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
      rw [← cuod hdisj, hu, hdeg]
    have hL_ge : (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card ≤ (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card :=
      clc fun cL hcL => mfr ⟨(mfp hcL).1, hLuse cL (mfp hcL).1 (mfp hcL).2⟩
    have hav_sub := g.x.avail_ge_sub v c hvS
    rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
    · omega
    · by_cases hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0
      · dsimp only [C6.need] at hdegH_eq; split_ifs at hdegH_eq <;> exact ⟨by omega, Or.inl h10', fun _ => hL0⟩
      · exfalso
        have hav4 : 4 ≤ g.x.av v c := by
          by_cases hw6e : g.x.w c = 6
          · omega
          · have hb := g.avail_ge_w3_multi h4' (by have := hR_heavy c hcR; omega) hvS; split_ifs at hb <;> omega
        omega
    · dsimp only [C6.need] at hdegH_eq; split_ifs at hdegH_eq <;> exact ⟨by omega, Or.inr (Or.inl h9'), fun h => by omega⟩
    · dsimp only [C6.need] at hdegH_eq; split_ifs at hdegH_eq <;> exact ⟨by omega, Or.inr (Or.inr h8'), fun h => by omega⟩
  have hR_pos : 1 ≤ R.card := by
    by_contra h0; push Not at h0
    rw [card_eq_zero.mp (by omega : R.card = 0)] at hPR3
    simp only [C6.PR, biUnion_empty, card_empty] at hPR3; omega
  have hR_le4 : R.card ≤ 4 := (clc hR_subH).trans (by have := g.Light_Heavy_card; omega)
  by_cases hR1 : R.card = 1
  · obtain ⟨c, hReq⟩ := card_eq_one.mp hR1
    have hcR : c ∈ R := hReq ▸ mem_singleton_self c
    have hAc_eq : g.x.A c = g.x.PR R := by dsimp only [C6.PR]; rw [hReq, singleton_biUnion]
    have hAc3 : 3 ≤ (g.x.A c).card := hAc_eq.symm ▸ hPR3
    have hdeg1 : ∀ v ∈ g.x.A c, g.x.dR R v = 1 := fun v hv => by
      dsimp only [C6.dR]; rw [hReq, filter_singleton, if_pos hv, card_singleton]
    obtain ⟨b, hb12, hb_lt, hb_ge⟩ := hR_b12 c hcR
    have hb2 : b = 2 := by
      rcases hb12 with rfl | rfl
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1).card)
        have hp := hb1_props c hcR hb_lt v (mfp hv).1 (mfp hv).2
        have := hdeg1 _ (mfp hv).1; omega
      · rfl
    rw [hb2] at hb_lt hb_ge
    let Bc := (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 2
    have hBc3 : 3 ≤ Bc.card := hb_ge
    have ⟨hmc2, hwc8, _⟩ := hH2 c (hR_subH hcR)
    have hBc_av2 : ∀ v ∈ Bc, g.x.av v c = 2 ∧ degH v ≤ 2 := fun v hv => by
      have hvA := (mfp hv).1; have hvb := (mfp hv).2
      have hav2 := g.avail_ge2_of_w8_stuck hR_heavy hcR hwc8 (b := 2) (by omega) hb_lt hvA hvb
      have hd1 := hdeg1 v hvA
      have hp := hb2_deg_le2 c hcR hb_lt v hvA hvb (by omega)
      exact ⟨by omega, hp.1⟩
    have hnot_free910 : ∀ v ∈ Bc, 9 ≤ g.x.d2 v → ∀ c' ∈ g.x.Hv.erase c, (g.x.A c').card ≤ 2 →
        v ∈ g.x.A c' ∨ v ∈ g.x.S c' := fun v hv hd9 c' hc'er hAc'2 => by
      by_contra hnot; push Not at hnot
      have hvA := (mfp hv).1; have hvP := g.x.hAsub c hvA
      have ⟨hmc'2, hwc'8, hcapc'4⟩ := hH2 c' (mem_of_mem_erase hc'er)
      have havc'1 : 1 ≤ g.x.av v c' := by have := g.x.avail_ge_sub v c' hnot.2; omega
      have hsw := g.swap_nat hvP hvA havc'1 hnot.1 (by omega)
      have hav2 := (hBc_av2 v hv).1
      have hadd := g.x.avail_add_avail v (mem_erase.mp hc'er).1.symm (c₁ := c) (c₂ := c')
        (g.x.not_mem_S_of_mem_A hvA) hnot.2
      rw [hmc2, hmc'2] at hadd; omega
    have hnot_free_le1 : ∀ v ∈ Bc, ∀ c' ∈ g.x.Hv.erase c, (g.x.A c').card ≤ 1 →
        v ∈ g.x.A c' ∨ v ∈ g.x.S c' := fun v hv c' hc'er hAc'1 => by
      by_contra hnot; push Not at hnot
      have hvA := (mfp hv).1; have hvP := g.x.hAsub c hvA
      have ⟨hmc'2, hwc'8, hcapc'4⟩ := hH2 c' (mem_of_mem_erase hc'er)
      have havc'1 : 1 ≤ g.x.av v c' := by
        have hadd := g.x.avail_add_avail v (mem_erase.mp hc'er).1.symm (c₁ := c) (c₂ := c')
          (g.x.not_mem_S_of_mem_A hvA) hnot.2
        have h8 : 8 ≤ g.x.d2 v := (mfp hvP).2
        have hav2 := (hBc_av2 v hv).1
        rw [hmc2, hmc'2] at hadd; omega
      have hsw := g.swap_nat hvP hvA havc'1 hnot.1 (by omega)
      have hav2 := (hBc_av2 v hv).1
      have hadd := g.x.avail_add_avail v (mem_erase.mp hc'er).1.symm (c₁ := c) (c₂ := c')
        (g.x.not_mem_S_of_mem_A hvA) hnot.2
      have h8 : 8 ≤ g.x.d2 v := (mfp hvP).2
      rw [hmc2, hmc'2] at hadd; omega
    have hsum_degH_le : ∑ x ∈ g.x.Hv, (g.x.A x).card ≤ if g.x.P.card = 3 then 6 else 9 := by
      rw [hsum_degH]
      by_cases hP3 : g.x.P.card = 3
      · rw [if_pos hP3]
        have hBeqP : Bc = g.x.P := eoscl ((fs _ _).trans (g.x.hAsub c)) (by omega)
        calc _ ≤ ∑ _v ∈ g.x.P, 2 := sum_le_sum fun v hv => (hBc_av2 v (hBeqP.symm ▸ hv)).2
          _ = 6 := by simp [hP3]
      · rw [if_neg hP3]
        have hP4_eq : g.x.P.card = 4 := by omega
        have hBcP : Bc ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c)
        have hsp : ∑ v ∈ g.x.P, degH v = (∑ v ∈ Bc, degH v) + ∑ v ∈ g.x.P \ Bc, degH v := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hBcP]
        have s1 : ∑ v ∈ Bc, degH v ≤ 2 * Bc.card := by
          calc _ ≤ ∑ _v ∈ Bc, 2 := sum_le_sum fun v hv => (hBc_av2 v hv).2
            _ = 2 * Bc.card := by simp [mul_comm]
        have s2 : ∑ v ∈ g.x.P \ Bc, degH v ≤ 4 * (g.x.P \ Bc).card := by
          calc _ ≤ ∑ _v ∈ g.x.P \ Bc, 4 := sum_le_sum fun v _ =>
                (clc (fs _ _)).trans (by rw [hH_eq]; decide)
            _ = 4 * (g.x.P \ Bc).card := by simp [mul_comm]
        by_cases hBc4 : Bc.card = 4
        · have hBeqP : Bc = g.x.P := eoscl hBcP (by omega)
          calc _ ≤ ∑ _v ∈ g.x.P, 2 := sum_le_sum fun v hv => (hBc_av2 v (hBeqP.symm ▸ hv)).2
            _ = 8 := by simp [hP4_eq]
            _ ≤ 9 := by omega
        · have hBc3_eq : Bc.card = 3 := by have := clc hBcP; omega
          have hrem1 : (g.x.P \ Bc).card = 1 := by rw [csos hBcP, hP4_eq, hBc3_eq]
          obtain ⟨u, hueq⟩ := card_eq_one.mp hrem1
          have huP : u ∈ g.x.P := (mem_sdiff.mp (hueq.symm ▸ mem_singleton_self u)).1
          have hunotB : u ∉ Bc := (mem_sdiff.mp (hueq.symm ▸ mem_singleton_self u)).2
          by_cases huAc : u ∈ g.x.A c
          ·
            have hdeg_s_le1_or : degH u ≤ 3 ∨ ∃ v ∈ Bc, degH v ≤ 1 := by
              by_cases hu4 : degH u ≤ 3
              · exact Or.inl hu4
              · right
                have hdu4 : degH u = 4 := by
                  have : degH u ≤ 4 := (clc (fs _ _)).trans (by rw [hH_eq]; decide); omega
                have hdu10 : g.x.d2 u = 10 ∧ u ≠ g.x.s := by
                  have hdeg := g.x.hAdeg u huP; change (univ.filter fun y : Fin 6 => u ∈ g.x.A y).card = g.x.need u at hdeg
                  have hle : degH u ≤ g.x.need u := (clc fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩).trans (by omega)
                  rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h12'⟩ | ⟨_, _, h10'⟩ | ⟨_, _, h9'⟩ | ⟨_, _, h8'⟩
                  · exact absurd (g.x.hs00 u huP h12') (by
                      have hvs := g.x.hs00 u huP h12'
                      have hvL : ∀ cL ∈ g.x.Lg, u ∈ g.x.A cL := fun cL hcL => by
                        by_contra hnot
                        have huSL : u ∉ g.x.S cL := fun h => by
                          have : 0 < (univ.filter fun y : Fin 6 => u ∈ g.x.S y).card := card_pos.mpr ⟨cL, mfr ⟨mem_univ _, h⟩⟩
                          have h43 : g.x.d4 u + g.x.d3 u = 0 := by
                            rcases g.x.P_bounds.2.2.1 u huP with ⟨a, b, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
                          have := g.x.inS_card u; omega
                        have havL : 8 ≤ g.x.av u cL := by have := g.x.avail_ge_sub u cL huSL; have := (mfp hcL).2; omega
                        have havc6 : g.x.av u c ≤ 6 := by
                          have := g.x.avail_le_12_sub u c (g.x.not_mem_S_of_mem_A huAc); have := hR_heavy c hcR; omega
                        have hAcL3 : (g.x.A cL).card ≤ 3 := (g.Ac_le3_of_not_mem huP hnot).trans (by omega)
                        have hcapL : (g.x.A cL).card + 1 ≤ g.x.cap cL := by have := (mfp hcL).2; dsimp only [C6.cap]; omega
                        have hsw := g.swap_nat huP huAc (by omega) hnot hcapL; omega
                      have hdisj : Disjoint (g.x.Hv.filter fun x => u ∈ g.x.A x) g.x.Lg :=
                        dlp fun x h1 h2 => by have := (mfp (mfp h1).1).2; have := (mfp h2).2; omega
                      have hsub : (g.x.Hv.filter fun x => u ∈ g.x.A x) ∪ g.x.Lg ⊆ univ.filter fun x => u ∈ g.x.A x :=
                        union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                          (fun cL hcL => mfr ⟨mem_univ _, hvL cL hcL⟩)
                      have hle' := clc hsub; rw [cuod hdisj, hL2, hdeg] at hle'
                      change degH u + _ ≤ _ at hle'
                      dsimp only [C6.need] at hle'; rw [if_pos hvs, h12'] at hle'; omega)
                  · exact ⟨h10', fun h => by dsimp only [C6.need] at hle; rw [if_pos h, h10'] at hle; omega⟩
                  · dsimp only [C6.need] at hle; split_ifs at hle <;> omega
                  · dsimp only [C6.need] at hle; split_ifs at hle <;> omega
                have hsBc : g.x.s ∈ Bc := by
                  by_contra hnot
                  have hsm : g.x.s ∈ g.x.P \ Bc := mem_sdiff.mpr ⟨g.x.hsP, hnot⟩
                  exact hdu10.2 (mem_singleton.mp (hueq ▸ hsm)).symm
                have hs10 : g.x.d2 g.x.s = 10 := by
                  have hmax := g.hsmax u huP
                  have hp := hb2_deg_le2 c hcR hb_lt g.x.s (mfp hsBc).1 (mfp hsBc).2 (by rw [hdeg1 _ (mfp hsBc).1]; omega)
                  rcases hp.2.1 with h | h | h <;> omega
                have hs0L : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card = 0 :=
                  (hb2_deg_le2 c hcR hb_lt g.x.s (mfp hsBc).1 (mfp hsBc).2 (by rw [hdeg1 _ (mfp hsBc).1]; omega)).2.2 hs10
                have hsL : ∀ cL ∈ g.x.Lg, g.x.s ∈ g.x.A cL := fun cL hcL =>
                  g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) hb_lt
                    (mfp hsBc).1 (mfp hsBc).2 (mfp hcL).2
                    (fun h => by have : 0 < (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card := card_pos.mpr ⟨cL, mfr ⟨hcL, h⟩⟩; omega)
                have hdisj : Disjoint (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) g.x.Lg :=
                  dlp fun x h1 h2 => by have := (mfp (mfp h1).1).2; have := (mfp h2).2; omega
                have hsub : (g.x.Hv.filter fun x => g.x.s ∈ g.x.A x) ∪ g.x.Lg ⊆ univ.filter fun x => g.x.s ∈ g.x.A x :=
                  union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                    (fun cL hcL => mfr ⟨mem_univ _, hsL cL hcL⟩)
                have hle' := clc hsub
                have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
                rw [cuod hdisj, hL2, hdeg] at hle'
                change degH g.x.s + _ ≤ _ at hle'
                dsimp only [C6.need] at hle'; rw [if_pos rfl, hs10] at hle'
                exact ⟨g.x.s, hsBc, by omega⟩
            rcases hdeg_s_le1_or with hu3 | ⟨v0, hv0B, hv0_1⟩
            · rw [hsp, hueq, sum_singleton]; omega
            · have s1' : ∑ v ∈ Bc, degH v ≤ 5 := by
                rw [← add_sum_erase Bc degH hv0B]
                have h2 : ∑ v ∈ Bc.erase v0, degH v ≤ 4 := by
                  calc _ ≤ ∑ _v ∈ Bc.erase v0, 2 := sum_le_sum fun v hv => (hBc_av2 v (mem_of_mem_erase hv)).2
                    _ = 4 := by rw [sum_const, smul_eq_mul, ceom hv0B, hBc3_eq]
                omega
              rw [hsp, hueq, sum_singleton]; have : degH u ≤ 4 := (clc (fs _ _)).trans (by rw [hH_eq]; decide); omega
          ·
            have hsub_u : (g.x.Hv.filter fun x => u ∈ g.x.A x) ⊆ g.x.Hv.erase c := fun x hx =>
              mem_erase.mpr ⟨fun h => huAc (h ▸ (mfp hx).2), (mfp hx).1⟩
            have hu3 : degH u ≤ 3 := (clc hsub_u).trans
              (by rw [ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega)
            rw [hsp, hueq, sum_singleton]; omega
    by_cases hex1 : ∃ c' ∈ g.x.Hv.erase c, (g.x.A c').card ≤ 1
    · obtain ⟨c', hc'er, hAc'1⟩ := hex1
      by_cases hall2 : ∀ x ∈ g.x.Hv.erase c, (g.x.A x).card ≤ 2
      · by_cases hex9 : ∃ v ∈ Bc, 9 ≤ g.x.d2 v
        · obtain ⟨v, hvB, hd9⟩ := hex9
          have hsub3 : g.x.Hv.erase c ⊆ ((g.x.Hv.erase c).filter fun x => v ∈ g.x.A x) ∪
              ((g.x.Hv.erase c).filter fun x => v ∈ g.x.S x) := fun x hx => by
            rcases hnot_free910 v hvB hd9 x hx (hall2 x hx) with hA | hS
            · exact mem_union_left _ (mfr ⟨hx, hA⟩)
            · exact mem_union_right _ (mfr ⟨hx, hS⟩)
          have hA_le1 : ((g.x.Hv.erase c).filter fun x => v ∈ g.x.A x).card ≤ 1 := by
            have h1 : (g.x.Hv.filter fun x => v ∈ g.x.A x).erase c = (g.x.Hv.erase c).filter fun x => v ∈ g.x.A x := by
              ext x; simp only [mem_erase, mem_filter]; tauto
            rw [← h1, ceom (mfr ⟨hR_subH hcR, (mfp hvB).1⟩)]
            change degH v - 1 ≤ 1; have := (hBc_av2 v hvB).2; omega
          have hS_le1 : ((g.x.Hv.erase c).filter fun x => v ∈ g.x.S x).card ≤ 1 := by
            have h43 : g.x.d4 v + g.x.d3 v ≤ 1 := by
              rcases g.x.P_bounds.2.2.1 v (g.x.hAsub c (mfp hvB).1) with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
            have := g.x.inS_card v
            exact (clc fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩).trans (by omega)
          have her3 : (g.x.Hv.erase c).card = 3 := by rw [ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega
          have hle := (clc hsub3).trans (card_union_le _ _); omega
        · push Not at hex9
          have hall8 : ∀ v ∈ Bc, g.x.d2 v = 8 ∧ g.x.d4 v = 0 := fun v hv => by
            have hlt := hex9 v hv
            rcases g.x.P_bounds.2.2.1 v (g.x.hAsub c (mfp hv).1) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4', _, h8'⟩ <;> omega
          by_cases hP3 : g.x.P.card = 3
          · have hBeqP : Bc = g.x.P := eoscl ((fs _ _).trans (g.x.hAsub c)) (by omega)
            have hsB : g.x.s ∈ Bc := hBeqP.symm ▸ g.x.hsP
            have hsA := (mfp hsB).1; have hsb := (mfp hsB).2
            have ⟨hs8, hs4⟩ := hall8 g.x.s hsB
            have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) hb_lt hsA hsb
            rw [hL2, hdeg1 g.x.s hsA] at hdl
            have h2L : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card = 2 := by
              have hle2 : (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL).card ≤ 2 := (clc (fs _ _)).trans (by omega)
              dsimp only [C6.need] at hdl; rw [if_pos rfl, hs8] at hdl; omega
            have hs_notA : g.x.s ∉ g.x.A c' := fun hsAc' => by
              have hdeg := g.x.hAdeg g.x.s g.x.hsP; change (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.A x).card = g.x.need g.x.s at hdeg
              have h2 : 2 ≤ g.x.need g.x.s := by
                rw [← hdeg]; exact (card_pair (mem_erase.mp hc'er).1.symm).symm.trans_le (clc fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              dsimp only [C6.need] at h2; rw [if_pos rfl, hs8] at h2; omega
            have hs_notS : g.x.s ∉ g.x.S c' := fun hsSc' => by
              have hnot : c' ∉ g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL := fun h => by
                have := (mfp (mfp h).1).2; have := (mfp (mem_of_mem_erase hc'er)).2; omega
              have h3 : 3 ≤ (univ.filter fun x : Fin 6 => g.x.s ∈ g.x.S x).card := by
                have hsub : insert c' (g.x.Lg.filter fun cL => g.x.s ∈ g.x.S cL) ⊆ univ.filter fun x => g.x.s ∈ g.x.S x :=
                  insert_subset (mfr ⟨mem_univ _, hsSc'⟩) fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩
                have := clc hsub; rw [card_insert_of_notMem hnot, h2L] at this; exact this
              have h43 : g.x.d4 g.x.s + g.x.d3 g.x.s = 2 := by
                rcases g.x.P_bounds.2.2.1 g.x.s g.x.hsP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ <;> omega
              have := g.x.inS_card g.x.s; omega
            rcases hnot_free_le1 g.x.s hsB c' hc'er hAc'1 with hA | hS
            · exact hs_notA hA
            · exact hs_notS hS
          · have hP4_eq : g.x.P.card = 4 := by omega
            have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
            have hsub : Bc ⊆ g.x.P.filter fun v => g.x.d4 v = 0 := fun v hv =>
              mfr ⟨g.x.hAsub c (mfp hv).1, (hall8 v hv).2⟩
            have := hBc3.trans (clc hsub); omega
      ·
        push Not at hall2
        obtain ⟨c₁, hc1er, hAc1_3⟩ := hall2
        have hc1ne' : c₁ ≠ c' := fun h => by rw [h] at hAc1_3; omega
        have her1 : (((g.x.Hv.erase c).erase c').erase c₁).card = 1 := by
          rw [ceom (mem_erase.mpr ⟨hc1ne', hc1er⟩), ceom hc'er, ceom (hR_subH hcR)]
          have := g.Light_Heavy_card; omega
        obtain ⟨c₂, hc2eq⟩ := card_eq_one.mp her1
        have hc2m : c₂ ∈ ((g.x.Hv.erase c).erase c').erase c₁ := hc2eq.symm ▸ mem_singleton_self c₂
        have hc2ne1 : c₂ ≠ c₁ := (mem_erase.mp hc2m).1
        have hc2ne' : c₂ ≠ c' := (mem_erase.mp (mem_of_mem_erase hc2m)).1
        have hc2er : c₂ ∈ g.x.Hv.erase c := mem_of_mem_erase (mem_of_mem_erase hc2m)
        have hc2ne : c₂ ≠ c := (mem_erase.mp hc2er).1
        have hHeq4 : g.x.Hv = {c, c', c₁, c₂} := by
          have hsub : ({c, c', c₁, c₂} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> [exact hR_subH hcR; exact mem_of_mem_erase hc'er; exact mem_of_mem_erase hc1er; exact mem_of_mem_erase hc2er]
          have h4c : ({c, c', c₁, c₂} : Finset (Fin 6)).card = 4 := by
            rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hc2ne1.symm]
            · simp [hc1ne'.symm, hc2ne'.symm]
            · simp [(mem_erase.mp hc'er).1.symm, (mem_erase.mp hc1er).1.symm, hc2ne.symm]
          exact (eoscl hsub (by have := g.Light_Heavy_card; omega)).symm
        have hsum4 : (g.x.A c).card + (g.x.A c').card + (g.x.A c₁).card + (g.x.A c₂).card = ∑ x ∈ g.x.Hv, (g.x.A x).card := by
          rw [hHeq4, sum_insert (by simp [(mem_erase.mp hc'er).1.symm, (mem_erase.mp hc1er).1.symm, hc2ne.symm]),
              sum_insert (by simp [hc1ne'.symm, hc2ne'.symm]), sum_pair hc2ne1.symm]; omega
        by_cases hP3 : g.x.P.card = 3
        · rw [if_pos hP3] at hsum_degH_le
          have hAc'0 : (g.x.A c').card = 0 := by omega
          have hAc2_0 : (g.x.A c₂).card = 0 := by omega
          obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < Bc.card)
          have hvA := (mfp hvB).1; have hvb := (mfp hvB).2
          have hvnot' : v ∉ g.x.A c' := fun h => by have := card_pos.mpr ⟨v, h⟩; omega
          have hvnot2 : v ∉ g.x.A c₂ := fun h => by have := card_pos.mpr ⟨v, h⟩; omega
          have hvSc' : v ∈ g.x.S c' := (hnot_free_le1 v hvB c' hc'er hAc'1).resolve_left hvnot'
          have hvSc2 : v ∈ g.x.S c₂ := (hnot_free_le1 v hvB c₂ hc2er (by omega)).resolve_left hvnot2
          have h2S : 2 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card :=
            (card_pair hc2ne'.symm).symm.trans_le (clc fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
          have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) hb_lt hvA hvb
          rw [hL2, hdeg1 v hvA] at hdl
          have hL0 : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 0 := by
            by_contra hpos
            obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
            have hne' : cL ≠ c' := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp (mem_of_mem_erase hc'er)).2; omega
            have hne2 : cL ≠ c₂ := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp (mem_of_mem_erase hc2er)).2; omega
            have h3S : 3 ≤ (univ.filter fun x : Fin 6 => v ∈ g.x.S x).card := by
              have hsub : ({cL, c', c₂} : Finset (Fin 6)) ⊆ univ.filter fun x => v ∈ g.x.S x := fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by first | exact (mfp hcL).2 | assumption⟩
              have hc3 : ({cL, c', c₂} : Finset (Fin 6)).card = 3 := by rw [card_insert_of_notMem (by simp [hne', hne2]), card_pair hc2ne'.symm]
              exact hc3.symm.trans_le (clc hsub)
            have h43 : g.x.d4 v + g.x.d3 v ≤ 2 := by
              rcases g.x.P_bounds.2.2.1 v (g.x.hAsub c hvA) with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega
            have := g.x.inS_card v; omega
          have h43 : g.x.d4 v + g.x.d3 v = 2 := by
            have := g.x.inS_card v
            rcases g.x.P_bounds.2.2.1 v (g.x.hAsub c hvA) with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega
          have hd8 : g.x.d2 v = 8 := by
            rcases g.x.P_bounds.2.2.1 v (g.x.hAsub c hvA) with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨_, _, h8⟩ <;> omega
          dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
        ·
          have hP4_eq : g.x.P.card = 4 := by omega
          rw [if_neg (by omega)] at hsum_degH_le
          have hex_v9 : ∃ v ∈ Bc, g.x.d2 v = 9 := by
            have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
            have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
            have hBcP : Bc ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c)
            have hiu := card_union_add_card_inter Bc (g.x.P.filter fun v => ¬ g.x.d4 v = 0)
            have hu4 : (Bc ∪ (g.x.P.filter fun v => ¬ g.x.d4 v = 0)).card ≤ 4 :=
              (clc (union_subset hBcP (fs _ _))).trans (by omega)
            obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (Bc ∩ (g.x.P.filter fun v => ¬ g.x.d4 v = 0)).card)
            have hvB := (mem_inter.mp hv).1; have hvP := (mfp (mem_inter.mp hv).2).1
            have hne0 := (mfp (mem_inter.mp hv).2).2
            have hd9 : g.x.d2 v = 9 := by
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
            exact ⟨v, hvB, hd9⟩
          obtain ⟨v, hvB, hd9⟩ := hex_v9
          have hvA := (mfp hvB).1; have hvb := (mfp hvB).2; have hvP := g.x.hAsub c hvA
          have h43_v : g.x.d4 v + g.x.d3 v = 1 := by
            rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
          have hLuse_v : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
            g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) hb_lt hvA hvb (mfp hcL).2 hvSL
          have hv_inSH_deg1 : ∀ x ∈ g.x.Hv, v ∈ g.x.S x → degH v = 1 ∧ (∀ y ∈ g.x.Hv, y ≠ x → v ∉ g.x.S y) := fun x hxH hvSx => by
            have hvnotS_other : ∀ y : Fin 6, y ≠ x → v ∉ g.x.S y := fun y hne hvSy => by
              have h2 : 2 ≤ (univ.filter fun z : Fin 6 => v ∈ g.x.S z).card :=
                (card_pair hne).symm.trans_le (clc fun z hz => by
                  simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              have := g.x.inS_card v; omega
            have hdisj : Disjoint (g.x.Hv.filter fun y => v ∈ g.x.A y) g.x.Lg :=
              dlp fun y h1 h2 => by have := (mfp (mfp h1).1).2; have := (mfp h2).2; omega
            have hsub : (g.x.Hv.filter fun y => v ∈ g.x.A y) ∪ g.x.Lg ⊆ univ.filter fun y => v ∈ g.x.A y :=
              union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
                (fun cL hcL => mfr ⟨mem_univ _, hLuse_v cL hcL (hvnotS_other cL (fun h => by
                  have := (mfp hcL).2; rw [h] at this; have := (mfp hxH).2; omega))⟩)
            have hle := clc hsub
            have hdeg := g.x.hAdeg v hvP; change (univ.filter fun y : Fin 6 => v ∈ g.x.A y).card = g.x.need v at hdeg
            rw [cuod hdisj, hL2, hdeg] at hle
            change degH v + _ ≤ _ at hle
            have h1 : degH v = 1 := by
              have : 1 ≤ degH v := card_pos.mpr ⟨c, mfr ⟨hR_subH hcR, hvA⟩⟩
              dsimp only [C6.need] at hle; split_ifs at hle <;> omega
            exact ⟨h1, fun y _ hne => hvnotS_other y hne⟩
          by_cases hvSc' : v ∈ g.x.S c'
          ·
            have ⟨hdegv1, hnotS_other⟩ := hv_inSH_deg1 c' (mem_of_mem_erase hc'er) hvSc'
            have hvnotAc2 : v ∉ g.x.A c₂ := fun h => by
              have h2 : 2 ≤ degH v := (card_pair hc2ne.symm).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with hy' | hy'
                · rw [hy']; exact mfr ⟨hR_subH hcR, hvA⟩
                · rw [hy']; exact mfr ⟨mem_of_mem_erase hc2er, h⟩)
              omega
            have hAc2_ge3 : 3 ≤ (g.x.A c₂).card := by
              by_contra hlt
              rcases hnot_free910 v hvB (by omega) c₂ hc2er (by omega) with hA | hS
              · exact hvnotAc2 hA
              · exact hnotS_other c₂ (mem_of_mem_erase hc2er) hc2ne' hS
            have hAc'0 : (g.x.A c').card = 0 := by omega
            have hsum_le8 : ∑ x ∈ g.x.Hv, (g.x.A x).card ≤ 8 := by
              rw [hsum_degH]
              have hBcP : Bc ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c)
              have hsp : ∑ u ∈ g.x.P, degH u = (∑ u ∈ Bc, degH u) + ∑ u ∈ g.x.P \ Bc, degH u := by
                rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hBcP]
              have s1 : ∑ u ∈ Bc, degH u ≤ 2 * Bc.card - 1 := by
                rw [← add_sum_erase Bc degH hvB]
                have h2 : ∑ u ∈ Bc.erase v, degH u ≤ 2 * (Bc.card - 1) := by
                  calc _ ≤ ∑ _u ∈ Bc.erase v, 2 := sum_le_sum fun u hu => (hBc_av2 u (mem_of_mem_erase hu)).2
                    _ = 2 * (Bc.card - 1) := by rw [sum_const, smul_eq_mul, ceom hvB, mul_comm]
                omega
              have s2 : ∑ u ∈ g.x.P \ Bc, degH u ≤ 3 * (g.x.P \ Bc).card := by
                calc _ ≤ ∑ _u ∈ g.x.P \ Bc, 3 := sum_le_sum fun u _ => by
                      have hsub : (g.x.Hv.filter fun x => u ∈ g.x.A x) ⊆ g.x.Hv.erase c' := fun x hx =>
                        mem_erase.mpr ⟨fun h => by have : 0 < (g.x.A c').card := card_pos.mpr ⟨u, h ▸ (mfp hx).2⟩; omega, (mfp hx).1⟩
                      exact (clc hsub).trans (by rw [ceom (mem_of_mem_erase hc'er)]; have := g.Light_Heavy_card; omega)
                  _ = 3 * (g.x.P \ Bc).card := by simp [mul_comm]
              have hBc_le4 : Bc.card ≤ 4 := (clc hBcP).trans (by omega)
              have hrc : (g.x.P \ Bc).card = 4 - Bc.card := by rw [csos hBcP, hP4_eq]
              omega
            omega
          ·
            have hvAc' : v ∈ g.x.A c' := (hnot_free_le1 v hvB c' hc'er hAc'1).resolve_right hvSc'
            have hAc'eq1 : (g.x.A c').card = 1 := by have : 0 < (g.x.A c').card := card_pos.mpr ⟨v, hvAc'⟩; omega
            have hAc2_le2 : (g.x.A c₂).card ≤ 2 := by omega
            have hdegv2 : degH v = 2 := by
              have h2 : 2 ≤ degH v := (card_pair (mem_erase.mp hc'er).1.symm).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with hy' | hy'
                · rw [hy']; exact mfr ⟨hR_subH hcR, hvA⟩
                · rw [hy']; exact mfr ⟨mem_of_mem_erase hc'er, hvAc'⟩)
              have := (hBc_av2 v hvB).2; omega
            have hvnotAc2 : v ∉ g.x.A c₂ := fun hvAc2 => by
              have h3 : 3 ≤ degH v := by
                have hsub : ({c, c', c₂} : Finset (Fin 6)) ⊆ g.x.Hv.filter fun y => v ∈ g.x.A y := fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy
                  rcases hy with hy' | hy' | hy'
                  · rw [hy']; exact mfr ⟨hR_subH hcR, hvA⟩
                  · rw [hy']; exact mfr ⟨mem_of_mem_erase hc'er, hvAc'⟩
                  · rw [hy']; exact mfr ⟨mem_of_mem_erase hc2er, hvAc2⟩
                have hc3 : ({c, c', c₂} : Finset (Fin 6)).card = 3 := by
                  rw [card_insert_of_notMem (by simp [(mem_erase.mp hc'er).1.symm, hc2ne.symm]), card_pair hc2ne'.symm]
                exact hc3.symm.trans_le (clc hsub)
              omega
            have hvSc2 : v ∈ g.x.S c₂ := (hnot_free910 v hvB (by omega) c₂ hc2er hAc2_le2).resolve_left hvnotAc2
            have := (hv_inSH_deg1 c₂ (mem_of_mem_erase hc2er) hvSc2).1; omega
    ·
      push Not at hex1
      have hge2_er : ∀ c' ∈ g.x.Hv.erase c, 2 ≤ (g.x.A c').card := fun c' hc' => by have := hex1 c' hc'; omega
      have hsum_ge9 : 9 ≤ ∑ x ∈ g.x.Hv, (g.x.A x).card := by
        rw [← add_sum_erase g.x.Hv (fun x => (g.x.A x).card) (hR_subH hcR)]
        have her3 : (g.x.Hv.erase c).card = 3 := by rw [ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega
        have h6 : 6 ≤ ∑ x ∈ g.x.Hv.erase c, (g.x.A x).card := by
          calc 6 = ∑ _x ∈ g.x.Hv.erase c, 2 := by simp [her3]
            _ ≤ _ := sum_le_sum hge2_er
        omega
      have hP4_eq : g.x.P.card = 4 := by by_contra hne; rw [if_pos (by omega)] at hsum_degH_le; omega
      rw [if_neg (by omega)] at hsum_degH_le
      have hall_eq2 : ∀ c' ∈ g.x.Hv.erase c, (g.x.A c').card = 2 := fun c' hc' => by
        have her2 : ((g.x.Hv.erase c).erase c').card = 2 := by
          rw [ceom hc', ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega
        have hadd1 := add_sum_erase g.x.Hv (fun x => (g.x.A x).card) (hR_subH hcR)
        have hadd2 := add_sum_erase (g.x.Hv.erase c) (fun x => (g.x.A x).card) hc'
        have h4 : 4 ≤ ∑ x ∈ (g.x.Hv.erase c).erase c', (g.x.A x).card := by
          calc 4 = ∑ _x ∈ (g.x.Hv.erase c).erase c', 2 := by simp [her2]
            _ ≤ _ := sum_le_sum fun x hx => hge2_er x (mem_of_mem_erase hx)
        have := hge2_er c' hc'; omega
      have hex_v9 : ∃ v ∈ Bc, g.x.d2 v = 9 := by
        have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
        have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
        have hge2 : 2 ≤ (g.x.P.filter fun v => ¬ g.x.d4 v = 0).card := by omega
        have hBcP : Bc ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c)
        have hiu := card_union_add_card_inter Bc (g.x.P.filter fun v => ¬ g.x.d4 v = 0)
        have hu4 : (Bc ∪ (g.x.P.filter fun v => ¬ g.x.d4 v = 0)).card ≤ 4 :=
          (clc (union_subset hBcP (fs _ _))).trans (by omega)
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (Bc ∩ (g.x.P.filter fun v => ¬ g.x.d4 v = 0)).card)
        have hvB := (mem_inter.mp hv).1; have hvP := (mfp (mem_inter.mp hv).2).1
        have hne0 := (mfp (mem_inter.mp hv).2).2
        have hd9 : g.x.d2 v = 9 := by
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
        exact ⟨v, hvB, hd9⟩
      obtain ⟨v, hvB, hd9⟩ := hex_v9
      have hsub3 : g.x.Hv.erase c ⊆ ((g.x.Hv.erase c).filter fun c' => v ∈ g.x.A c') ∪
          ((g.x.Hv.erase c).filter fun c' => v ∈ g.x.S c') := fun c' hc' => by
        rcases hnot_free910 v hvB (by omega) c' hc' (by rw [hall_eq2 c' hc']) with hA | hS
        · exact mem_union_left _ (mfr ⟨hc', hA⟩)
        · exact mem_union_right _ (mfr ⟨hc', hS⟩)
      have hA_le1 : ((g.x.Hv.erase c).filter fun c' => v ∈ g.x.A c').card ≤ 1 := by
        have h1 : (g.x.Hv.filter fun x => v ∈ g.x.A x).erase c = (g.x.Hv.erase c).filter fun x => v ∈ g.x.A x := by
          ext x; simp only [mem_erase, mem_filter]; tauto
        rw [← h1, ceom (mfr ⟨hR_subH hcR, (mfp hvB).1⟩)]
        change degH v - 1 ≤ 1; have := (hBc_av2 v hvB).2; omega
      have hS_le1 : ((g.x.Hv.erase c).filter fun c' => v ∈ g.x.S c').card ≤ 1 := by
        have h43 : g.x.d4 v + g.x.d3 v = 1 := by
          rcases g.x.P_bounds.2.2.1 v (g.x.hAsub c (mfp hvB).1) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
        have := g.x.inS_card v
        exact (clc fun c' hc' => mfr ⟨mem_univ _, (mfp hc').2⟩).trans (by omega)
      have her3 : (g.x.Hv.erase c).card = 3 := by rw [ceom (hR_subH hcR)]; have := g.Light_Heavy_card; omega
      have hle := (clc hsub3).trans (card_union_le _ _); omega
  have hR_ge2 : 2 ≤ R.card := by omega
  let R1 := R.filter fun c => 1 < (g.x.A c).card ∧
    2 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1).card
  let R2 := R \ R1
  have hR2_b2 : ∀ c ∈ R2, 2 < (g.x.A c).card ∧
      3 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 2).card := fun c hc => by
    have hcR := (mem_sdiff.mp hc).1; have hnot1 := (mem_sdiff.mp hc).2
    obtain ⟨b, hb12, hb_lt, hb_ge⟩ := hR_b12 c hcR
    rcases hb12 with rfl | rfl
    · exact absurd (mfr ⟨hcR, hb_lt, hb_ge⟩) hnot1
    · exact ⟨hb_lt, hb_ge⟩
  have hR1_le2 : R1.card ≤ 2 := by
    let B1fn := fun c : Fin 6 => (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1
    have hdisj : Set.PairwiseDisjoint (R1 : Set (Fin 6)) B1fn := fun c₁ h1 c₂ h2 hne =>
      dlp fun v hv1 hv2 =>
        hb1_disj c₁ (mfp h1).1 c₂ (mfp h2).1 hne
          (mfp h1).2.1 (mfp h2).2.1 v
          (mfp hv1).1 (mfp hv2).1 (mfp hv1).2 (mfp hv2).2
    have hsub : R1.biUnion B1fn ⊆ g.x.P := biUnion_subset.mpr fun c _ => (fs _ _).trans (g.x.hAsub c)
    have hge : 2 * R1.card ≤ (R1.biUnion B1fn).card := by
      rw [card_biUnion hdisj]
      calc 2 * R1.card = ∑ _c ∈ R1, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => (mfp hc).2.2
    have hle := clc hsub; omega
  have hR1_ne2 : R1.card ≠ 2 := fun hR1_2 => by
    let B1fn := fun c : Fin 6 => (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1
    have hdisj : Set.PairwiseDisjoint (R1 : Set (Fin 6)) B1fn := fun c₁ h1 c₂ h2 hne =>
      dlp fun v hv1 hv2 =>
        hb1_disj c₁ (mfp h1).1 c₂ (mfp h2).1 hne
          (mfp h1).2.1 (mfp h2).2.1 v
          (mfp hv1).1 (mfp hv2).1 (mfp hv1).2 (mfp hv2).2
    have hsub : R1.biUnion B1fn ⊆ g.x.P := biUnion_subset.mpr fun c _ => (fs _ _).trans (g.x.hAsub c)
    have hge4 : 4 ≤ (R1.biUnion B1fn).card := by
      rw [card_biUnion hdisj]
      calc 4 = ∑ _c ∈ R1, 2 := by simp [hR1_2]
        _ ≤ _ := sum_le_sum fun c hc => (mfp hc).2.2
    have hP4_eq : g.x.P.card = 4 := by have := clc hsub; omega
    have hUeqP : R1.biUnion B1fn = g.x.P := eoscl hsub (by omega)
    have hall_deg2 : ∀ v ∈ g.x.P, g.x.dR R v = 2 ∧ degH v = 2 ∧
        (g.x.d2 v = 9 → (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1) := fun v hvP => by
      obtain ⟨c, hc1, hvB⟩ := mem_biUnion.mp (hUeqP.symm ▸ hvP)
      have hp := hb1_props c (mfp hc1).1 (mfp hc1).2.1 v (mfp hvB).1 (mfp hvB).2
      exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1⟩
    by_cases hR4 : R.card = 4
    ·
      have hReqH : R = g.x.Hv := eoscl hR_subH (by have := g.Light_Heavy_card; omega)
      have hsum8 : ∑ c ∈ R, (g.x.A c).card = 8 := by
        rw [hReqH, hsum_degH]
        calc _ = ∑ _v ∈ g.x.P, 2 := sum_congr rfl fun v hv => (hall_deg2 v hv).2.1
          _ = 8 := by simp [hP4_eq]
      have hall_ge2 : ∀ c ∈ R, 2 ≤ (g.x.A c).card := fun c hc => by
        obtain ⟨b, hb12, hb_lt, _⟩ := hR_b12 c hc; rcases hb12 with rfl | rfl <;> omega
      have hR2_empty : R2 = ∅ := by
        by_contra hne
        obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.mpr hne
        have hcR := (mem_sdiff.mp hc).1; have h3 := (hR2_b2 c hc).1
        have hadd := add_sum_erase R (fun x => (g.x.A x).card) hcR
        have h6 : 6 ≤ ∑ x ∈ R.erase c, (g.x.A x).card := by
          calc 6 = ∑ _x ∈ R.erase c, 2 := by rw [sum_const, smul_eq_mul, ceom hcR, hR4]
            _ ≤ _ := sum_le_sum fun x hx => hall_ge2 x (mem_of_mem_erase hx)
        omega
      have hR1_eq : R1 = R := by
        have hsp := csaci R R1
        have hi : R ∩ R1 = R1 := inter_eq_right.mpr (fs _ _)
        rw [hi] at hsp; change R2.card + R1.card = R.card at hsp; rw [hR2_empty, card_empty] at hsp
        exact eoscl (fs _ _) (by omega)
      rw [hR1_eq] at hR1_2; omega
    ·
      have hex_c' : ∃ c' ∈ g.x.Hv \ R, True := by
        have hc : (g.x.Hv \ R).card = 4 - R.card := by rw [csos hR_subH]; have := g.Light_Heavy_card; omega
        obtain ⟨c', hc'⟩ := card_pos.mp (by omega : 0 < (g.x.Hv \ R).card); exact ⟨c', hc', trivial⟩
      obtain ⟨c', hc'm, _⟩ := hex_c'
      have hc'H := (mem_sdiff.mp hc'm).1; have hc'notR := (mem_sdiff.mp hc'm).2
      have hAc'0 : g.x.A c' = ∅ := by
        ext v; simp only [notMem_empty, iff_false]; intro hvAc'
        have hvP := g.x.hAsub c' hvAc'
        have hnot : c' ∉ R.filter fun x => v ∈ g.x.A x := fun h => hc'notR (mfp h).1
        have hsub : insert c' (R.filter fun x => v ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => v ∈ g.x.A x :=
          insert_subset (mfr ⟨hc'H, hvAc'⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
        have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
        have := hall_deg2 v hvP; change g.x.dR R v + 1 ≤ degH v at hle; omega
      have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
      have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (g.x.P.filter fun v => ¬ g.x.d4 v = 0).card)
      have hvP := (mfp hv).1; have hne0 := (mfp hv).2
      have hd9 : g.x.d2 v = 9 := by
        rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
      obtain ⟨c, hc1, hvB⟩ := mem_biUnion.mp (hUeqP.symm ▸ hvP)
      have hp := hb1_props c (mfp hc1).1 (mfp hc1).2.1 v (mfp hvB).1 (mfp hvB).2
      have h1L := hp.2.2.2.2.2.1 hd9
      have hvnotSc' : v ∉ g.x.S c' := fun hvSc' => by
        obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
        have hne : cL ≠ c' := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp hc'H).2; omega
        have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card :=
          (card_pair hne).symm.trans_le (clc fun y hy => by
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
            · exact mfr ⟨mem_univ _, hvSc'⟩)
        have h43 : g.x.d4 v + g.x.d3 v = 1 := by
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
        have := g.x.inS_card v; omega
      have ⟨_, hwc'8, hcapc'4⟩ := hH2 c' hc'H
      have havc'2 := g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc'8 hvnotSc'
      have hsw := g.swap_nat hvP (c₂ := c') (mfp hvB).1 (by omega) (by rw [hAc'0]; exact notMem_empty v) (by rw [hAc'0, card_empty]; omega)
      have hAc2 : 2 ≤ (g.x.A c).card := by have := (mfp hc1).2.1; omega
      rw [hAc'0, card_empty, hp.1] at hsw; omega
  have hR1_le1 : R1.card ≤ 1 := by omega
  have hR2_card : R2.card = R.card - R1.card := by
    have := csos (fs (fun c => 1 < (g.x.A c).card ∧
      2 ≤ ((g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 1).card) R)
    exact this
  have hb2_deg3 : ∀ c ∈ R2, ∀ v ∈ g.x.A c, g.x.av v c + 1 ≤ g.x.dR R v + 2 →
      g.x.dR R v ≤ 3 ∧
      (g.x.d2 v ≤ 9 → g.x.dR R v ≤ 2 ∧ degH v ≤ 2) ∧
      (g.x.dR R v = 3 → degH v = 3 ∧ g.x.av v c = 4 ∧
        ∀ x ∈ g.x.Hv, v ∉ g.x.S x ∧ 4 ≤ g.x.av v x) := fun c hc2 v hvA hvb => by
    have hcR := (mem_sdiff.mp hc2).1; have h2lt := (hR2_b2 c hc2).1
    have hvP := g.x.hAsub c hvA; have hvS := g.x.not_mem_S_of_mem_A hvA
    have ⟨_, hwc8, _⟩ := hH2 c (hR_subH hcR)
    have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) h2lt hvA hvb
    rw [hL2] at hdl
    have hLuse : ∀ cL ∈ g.x.Lg, v ∉ g.x.S cL → v ∈ g.x.A cL := fun cL hcL hvSL =>
      g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) h2lt hvA hvb (mfp hcL).2 hvSL
    have hinS_le : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card ≤ g.x.d4 v + g.x.d3 v := by
      rw [← g.x.inS_card v]; exact clc fun cL hcL => mfr ⟨mem_univ _, (mfp hcL).2⟩
    have hspL := cfacfn (s := g.x.Lg) (p := fun cL => v ∈ g.x.S cL)
    have hdegH_eq : degH v + (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card = g.x.need v := by
      have hdisj : Disjoint (g.x.Hv.filter fun x => v ∈ g.x.A x) (g.x.Lg.filter fun cL => v ∈ g.x.A cL) :=
        dlp fun x h1 h2 => by have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
      have hu : (g.x.Hv.filter fun x => v ∈ g.x.A x) ∪ (g.x.Lg.filter fun cL => v ∈ g.x.A cL) =
          univ.filter fun x => v ∈ g.x.A x := by
        ext x; simp only [C6.Hv, C6.Lg, mem_union, mem_filter, mem_univ, true_and]
        have := g.x.w_ne5 x
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases h6 : 6 ≤ g.x.w x; exact Or.inl ⟨h6, h⟩; exact Or.inr ⟨by omega, h⟩
      have hdeg := g.x.hAdeg v hvP; change (univ.filter fun x : Fin 6 => v ∈ g.x.A x).card = g.x.need v at hdeg
      rw [← cuod hdisj, hu, hdeg]
    have hL_ge : (g.x.Lg.filter fun cL => v ∉ g.x.S cL).card ≤ (g.x.Lg.filter fun cL => v ∈ g.x.A cL).card :=
      clc fun cL hcL => mfr ⟨(mfp hcL).1, hLuse cL (mfp hcL).1 (mfp hcL).2⟩
    have hdegR_le_H : g.x.dR R v ≤ degH v :=
      clc fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
    have hle3 : g.x.dR R v ≤ 3 := by
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h12'⟩ | ⟨_, _, h10'⟩ | ⟨_, _, h9'⟩ | ⟨_, _, h8'⟩
      · have hvs := g.x.hs00 v hvP h12'; dsimp only [C6.need] at hdl; rw [if_pos hvs, h12'] at hdl; omega
      · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    refine ⟨hle3, fun hdle9 => ?_, fun hdeg3 => ?_⟩
    · rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h12'⟩ | ⟨_, _, h10'⟩ | ⟨_, _, h9'⟩ | ⟨_, _, h8'⟩
      · omega
      · omega
      · dsimp only [C6.need] at hdl hdegH_eq; split_ifs at hdl hdegH_eq <;> omega
      · dsimp only [C6.need] at hdl hdegH_eq; split_ifs at hdl hdegH_eq <;> omega
    · rcases g.x.P_bounds.2.2.1 v hvP with ⟨h4', h3', h12'⟩ | ⟨h4', h3', h10'⟩ | ⟨h4', h3', h9'⟩ | ⟨h4', h3', h8'⟩
      · have hvs := g.x.hs00 v hvP h12'
        have hnotS : ∀ x ∈ g.x.Hv, v ∉ g.x.S x := fun x _ hvSx => by
          have : 0 < (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card := card_pos.mpr ⟨x, mfr ⟨mem_univ _, hvSx⟩⟩
          have := g.x.inS_card v; omega
        have hav4c : 4 ≤ g.x.av v c := by have := g.x.avail_ge_sub v c hvS; omega
        refine ⟨by dsimp only [C6.need] at hdegH_eq; rw [if_pos hvs, h12'] at hdegH_eq; omega, by omega, fun x hxH => ?_⟩
        have hwx8 := (hH2 x hxH).2.1
        exact ⟨hnotS x hxH, by have := g.x.avail_ge_sub v x (hnotS x hxH); omega⟩
      · have h1L : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card = 1 ∧ degH v = 3 := by
          dsimp only [C6.need] at hdl hdegH_eq; split_ifs at hdl hdegH_eq <;> omega
        have hnotS : ∀ x ∈ g.x.Hv, v ∉ g.x.S x := fun x hxH hvSx => by
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card)
          have hne : cL ≠ x := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp hxH).2; omega
          have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card :=
            (card_pair hne).symm.trans_le (clc fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
              · exact mfr ⟨mem_univ _, hvSx⟩)
          have := g.x.inS_card v; omega
        have hav4_of : ∀ x ∈ g.x.Hv, 4 ≤ g.x.av v x := fun x hxH => by
          have hwx8 := (hH2 x hxH).2.1
          by_cases hwx6 : g.x.w x = 6
          · have := g.x.avail_ge_sub v x (hnotS x hxH); omega
          · have hb := g.avail_ge_w3_multi h4' (by have := (mfp hxH).2; omega) (hnotS x hxH)
            rw [h1L.1] at hb; split_ifs at hb <;> omega
        have hav4c := hav4_of c (hR_subH hcR)
        exact ⟨h1L.2, by omega, fun x hxH => ⟨hnotS x hxH, hav4_of x hxH⟩⟩
      · exfalso; dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      · exfalso; dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
  have hR2_3_contra : 3 ≤ R2.card → False := fun hR2_3 => by
    let B2fn := fun c : Fin 6 => (g.x.A c).filter fun v => g.x.av v c + 1 ≤ g.x.dR R v + 2
    have hcovP : ∀ v ∈ g.x.P, ∃ c ∈ R2, v ∈ B2fn c := fun v hvP => by
      by_contra hnone; push Not at hnone
      have hP4_eq : g.x.P.card = 4 := by
        obtain ⟨c, hc2⟩ := card_pos.mp (by omega : 0 < R2.card)
        have hsub : B2fn c ⊆ g.x.P.erase v := fun u hu =>
          mem_erase.mpr ⟨fun h => hnone c hc2 (h ▸ hu), g.x.hAsub c (mfp hu).1⟩
        have h3 : 3 ≤ (B2fn c).card := (hR2_b2 c hc2).2
        have hle := clc hsub; rw [ceom hvP] at hle; omega
      have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
      have hsp := cfacfn (s := g.x.P) (p := fun u => g.x.d4 u = 0)
      have hge1 : 1 ≤ ((g.x.P.filter fun u => ¬ g.x.d4 u = 0).erase v).card := by
        by_cases hvm : v ∈ g.x.P.filter fun u => ¬ g.x.d4 u = 0
        · rw [ceom hvm]; omega
        · rw [erase_eq_of_notMem hvm]; omega
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < ((g.x.P.filter fun u => ¬ g.x.d4 u = 0).erase v).card)
      have hune : u ≠ v := (mem_erase.mp hu).1
      have huP := (mfp (mem_of_mem_erase hu)).1; have hne0 := (mfp (mem_of_mem_erase hu)).2
      have hd9 : g.x.d2 u = 9 := by
        rcases g.x.P_bounds.2.2.1 u huP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
      have hu_in_all : ∀ c ∈ R2, u ∈ B2fn c := fun c hc2 => by
        have hsub : B2fn c ⊆ g.x.P.erase v := fun w hw =>
          mem_erase.mpr ⟨fun h => hnone c hc2 (h ▸ hw), g.x.hAsub c (mfp hw).1⟩
        have heq : B2fn c = g.x.P.erase v := eoscl hsub (by
          rw [ceom hvP, hP4_eq]; exact (hR2_b2 c hc2).2)
        rw [heq]; exact mem_erase.mpr ⟨hune, huP⟩
      have hdeg3 : 3 ≤ g.x.dR R u := hR2_3.trans (clc fun c hc2 =>
        mfr ⟨(mem_sdiff.mp hc2).1, (mfp (hu_in_all c hc2)).1⟩)
      obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < R2.card)
      have := (hb2_deg3 c0 hc0 u (mfp (hu_in_all c0 hc0)).1 (mfp (hu_in_all c0 hc0)).2).2.1 (by omega)
      omega
    have hdegH_bd : ∀ v ∈ g.x.P, degH v ≤ 2 + if g.x.d4 v = 0 then 1 else 0 := fun v hvP => by
      obtain ⟨c, hc2, hvB⟩ := hcovP v hvP
      have hvA := (mfp hvB).1; have hvb := (mfp hvB).2
      have hp := hb2_deg3 c hc2 v hvA hvb
      by_cases hd9 : g.x.d2 v ≤ 9
      · have := (hp.2.1 hd9).2; split_ifs <;> omega
      · have h4_0 : g.x.d4 v = 0 := by
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
        rw [if_pos h4_0]
        by_cases h3 : g.x.dR R v = 3
        · have := (hp.2.2 h3).1; omega
        · have := (hb2_deg_le2 c (mem_sdiff.mp hc2).1 (hR2_b2 c hc2).1 v hvA hvb (by omega)).1; omega
    by_cases hR4 : R.card = 4
    ·
      have hReqH : R = g.x.Hv := eoscl hR_subH (by have := g.Light_Heavy_card; omega)
      have hge11 : 11 ≤ ∑ c ∈ R, (g.x.A c).card := by
        have hsp : ∑ c ∈ R, (g.x.A c).card = (∑ c ∈ R1, (g.x.A c).card) + ∑ c ∈ R2, (g.x.A c).card := by
          rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (fs _ _)]
        have s1 : 2 * R1.card ≤ ∑ c ∈ R1, (g.x.A c).card := by
          calc _ = ∑ _c ∈ R1, 2 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun c hc => by have := (mfp hc).2.1; omega
        have s2 : 3 * R2.card ≤ ∑ c ∈ R2, (g.x.A c).card := by
          calc _ = ∑ _c ∈ R2, 3 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun c hc => by have := (hR2_b2 c hc).1; omega
        omega
      have hle10 : ∑ c ∈ R, (g.x.A c).card ≤ 10 := by
        rw [hReqH, hsum_degH]
        by_cases hP3 : g.x.P.card = 3
        · calc _ ≤ ∑ _v ∈ g.x.P, 3 := sum_le_sum fun v hv => by have := hdegH_bd v hv; split_ifs at this <;> omega
            _ = 9 := by simp [hP3]
            _ ≤ 10 := by omega
        · have hP4_eq : g.x.P.card = 4 := by omega
          have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
          calc _ ≤ ∑ v ∈ g.x.P, (2 + if g.x.d4 v = 0 then 1 else 0) := sum_le_sum hdegH_bd
            _ = 2 * g.x.P.card + (g.x.P.filter fun v => g.x.d4 v = 0).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
            _ ≤ 10 := by omega
      omega
    ·
      have hR3 : R.card = 3 := by omega
      have hR2eq : R2 = R := eoscl sdiff_subset (by omega)
      have hdiff1 : (g.x.Hv \ R).card = 1 := by rw [csos hR_subH, hR3]; have := g.Light_Heavy_card; omega
      obtain ⟨c₄, hc4eq⟩ := card_eq_one.mp hdiff1
      have hc4H : c₄ ∈ g.x.Hv := (mem_sdiff.mp (hc4eq.symm ▸ mem_singleton_self c₄)).1
      have hc4notR : c₄ ∉ R := (mem_sdiff.mp (hc4eq.symm ▸ mem_singleton_self c₄)).2
      have hsumR_ge9 : 9 ≤ ∑ c ∈ R, (g.x.A c).card := by
        calc 9 = ∑ _c ∈ R, 3 := by simp [hR3]
          _ ≤ _ := sum_le_sum fun c hc => by have := (hR2_b2 c (hR2eq.symm ▸ hc)).1; omega
      have hsumH_sp : ∑ x ∈ g.x.Hv, (g.x.A x).card = (∑ c ∈ R, (g.x.A c).card) + (g.x.A c₄).card := by
        rw [← sum_singleton (f := fun x => (g.x.A x).card) c₄, ← hc4eq, ← sum_union disjoint_sdiff, union_sdiff_of_subset hR_subH]
      have hsumH_le : ∑ x ∈ g.x.Hv, (g.x.A x).card ≤ if g.x.P.card = 3 then 9 else 10 := by
        rw [hsum_degH]
        by_cases hP3 : g.x.P.card = 3
        · rw [if_pos hP3]
          calc _ ≤ ∑ _v ∈ g.x.P, 3 := sum_le_sum fun v hv => by have := hdegH_bd v hv; split_ifs at this <;> omega
            _ = 9 := by simp [hP3]
        · rw [if_neg hP3]
          have hP4_eq : g.x.P.card = 4 := by omega
          have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
          calc _ ≤ ∑ v ∈ g.x.P, (2 + if g.x.d4 v = 0 then 1 else 0) := sum_le_sum hdegH_bd
            _ = 2 * g.x.P.card + (g.x.P.filter fun v => g.x.d4 v = 0).card := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_boole, Nat.cast_id]
            _ ≤ 10 := by omega
      have hAc4_le1 : (g.x.A c₄).card ≤ 1 := by split_ifs at hsumH_le <;> omega
      have hex_deg3 : ∃ w ∈ g.x.P, g.x.dR R w = 3 := by
        by_contra hnone; push Not at hnone
        have hsum_degR : ∑ c ∈ R, (g.x.A c).card = ∑ v ∈ g.x.P, g.x.dR R v := by
          trans ∑ c ∈ R, ∑ v ∈ g.x.P, if v ∈ g.x.A c then 1 else 0
          · refine sum_congr rfl fun c _ => ?_
            rw [sum_boole, Nat.cast_id]; congr 1; ext v; simp only [mem_filter]
            exact ⟨fun h => ⟨mfp (g.x.hAsub c h), h⟩, fun h => h.2⟩
          · rw [sum_comm]; refine sum_congr rfl fun v _ => ?_; rw [sum_boole, Nat.cast_id]
        have hle8 : ∑ v ∈ g.x.P, g.x.dR R v ≤ 8 := by
          calc _ ≤ ∑ _v ∈ g.x.P, 2 := sum_le_sum fun v hv => by
                obtain ⟨c, hc2, hvB⟩ := hcovP v hv
                have := (hb2_deg3 c hc2 v (mfp hvB).1 (mfp hvB).2).1
                have := hnone v hv; omega
            _ = 2 * g.x.P.card := by simp [mul_comm]
            _ ≤ 8 := by omega
        omega
      obtain ⟨w, hwP, hdeg3⟩ := hex_deg3
      obtain ⟨c, hc2, hwB⟩ := hcovP w hwP
      have hwA := (mfp hwB).1; have hwb := (mfp hwB).2
      have ⟨hdegHw3, hav4c, hH_av4⟩ := (hb2_deg3 c hc2 w hwA hwb).2.2 hdeg3
      have hw_notAc4 : w ∉ g.x.A c₄ := fun hwAc4 => by
        have hnot : c₄ ∉ R.filter fun x => w ∈ g.x.A x := fun h => hc4notR (mfp h).1
        have hsub : insert c₄ (R.filter fun x => w ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => w ∈ g.x.A x :=
          insert_subset (mfr ⟨hc4H, hwAc4⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
        have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
        change g.x.dR R w + 1 ≤ degH w at hle; omega
      have hcap4 := (hH2 c₄ hc4H).2.2
      have hav4c4 := (hH_av4 c₄ hc4H).2
      have hAc3 : 3 ≤ (g.x.A c).card := by have := (hR2_b2 c hc2).1; omega
      have hsw := g.swap_nat hwP hwA (by omega) hw_notAc4 (by omega); omega
  have hR2_le2 : R2.card ≤ 2 := by by_contra h; exact hR2_3_contra (by omega)
  have hR_le3 : R.card ≤ 3 := by omega
  by_cases hR3 : R.card = 3
  ·
    have hR1_1 : R1.card = 1 := by omega
    have hR2_2 : R2.card = 2 := by omega
    obtain ⟨c₃, hc3eq⟩ := card_eq_one.mp hR1_1
    have hc3_1 : c₃ ∈ R1 := hc3eq.symm ▸ mem_singleton_self c₃
    have hc3R : c₃ ∈ R := (mfp hc3_1).1
    have hc3_1lt := (mfp hc3_1).2.1
    let B3 := (g.x.A c₃).filter fun v => g.x.av v c₃ + 1 ≤ g.x.dR R v + 1
    have hB3_ge2 : 2 ≤ B3.card := (mfp hc3_1).2.2
    obtain ⟨c₁, hc1_2, c₂, hc2_2, hc12⟩ := one_lt_card.mp (by omega : 1 < R2.card)
    have hc1R : c₁ ∈ R := (mem_sdiff.mp hc1_2).1; have hc2R : c₂ ∈ R := (mem_sdiff.mp hc2_2).1
    have hc1ne3 : c₁ ≠ c₃ := fun h => (mem_sdiff.mp hc1_2).2 (h ▸ hc3_1)
    have hc2ne3 : c₂ ≠ c₃ := fun h => (mem_sdiff.mp hc2_2).2 (h ▸ hc3_1)
    have hdiff1 : (g.x.Hv \ R).card = 1 := by rw [csos hR_subH, hR3]; have := g.Light_Heavy_card; omega
    obtain ⟨c₄, hc4eq⟩ := card_eq_one.mp hdiff1
    have hc4H : c₄ ∈ g.x.Hv := (mem_sdiff.mp (hc4eq.symm ▸ mem_singleton_self c₄)).1
    have hc4notR : c₄ ∉ R := (mem_sdiff.mp (hc4eq.symm ▸ mem_singleton_self c₄)).2
    have hB3_disj12 : Disjoint B3 (g.x.A c₁ ∩ g.x.A c₂) := dlp fun v hv3 hv12 => by
      have hp := hb1_props c₃ hc3R hc3_1lt v (mfp hv3).1 (mfp hv3).2
      have h3 : 3 ≤ g.x.dR R v := by
        have hsub : ({c₁, c₂, c₃} : Finset (Fin 6)) ⊆ R.filter fun x => v ∈ g.x.A x := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mfr ⟨by assumption, by first | exact (mem_inter.mp hv12).1 | exact (mem_inter.mp hv12).2 | exact (mfp hv3).1⟩
        have hc3 : ({c₁, c₂, c₃} : Finset (Fin 6)).card = 3 := by rw [card_insert_of_notMem (by simp [hc12, hc1ne3]), card_pair hc2ne3]
        exact hc3.symm.trans_le (clc hsub)
      omega
    have hA1_3 : 3 ≤ (g.x.A c₁).card := by have := (hR2_b2 c₁ hc1_2).1; omega
    have hA2_3 : 3 ≤ (g.x.A c₂).card := by have := (hR2_b2 c₂ hc2_2).1; omega
    have h12_ge2 : 2 ≤ (g.x.A c₁ ∩ g.x.A c₂).card := by
      have hiu := card_union_add_card_inter (g.x.A c₁) (g.x.A c₂)
      have hu4 : (g.x.A c₁ ∪ g.x.A c₂).card ≤ 4 := (clc (union_subset (g.x.hAsub c₁) (g.x.hAsub c₂))).trans hP4
      omega
    have hP4_eq : g.x.P.card = 4 := by
      have hsub : B3 ∪ (g.x.A c₁ ∩ g.x.A c₂) ⊆ g.x.P := union_subset ((fs _ _).trans (g.x.hAsub c₃)) (inter_subset_left.trans (g.x.hAsub c₁))
      have := (clc hsub); rw [cuod hB3_disj12] at this; omega
    have hB3_eq2 : B3.card = 2 := by
      have hsub : B3 ∪ (g.x.A c₁ ∩ g.x.A c₂) ⊆ g.x.P := union_subset ((fs _ _).trans (g.x.hAsub c₃)) (inter_subset_left.trans (g.x.hAsub c₁))
      have := clc hsub; rw [cuod hB3_disj12] at this; omega
    have h12_eq2 : (g.x.A c₁ ∩ g.x.A c₂).card = 2 := by
      have hsub : B3 ∪ (g.x.A c₁ ∩ g.x.A c₂) ⊆ g.x.P := union_subset ((fs _ _).trans (g.x.hAsub c₃)) (inter_subset_left.trans (g.x.hAsub c₁))
      have := clc hsub; rw [cuod hB3_disj12] at this; omega
    have hA1_eq3 : (g.x.A c₁).card = 3 := by
      have hiu := card_union_add_card_inter (g.x.A c₁) (g.x.A c₂)
      have hu4 : (g.x.A c₁ ∪ g.x.A c₂).card ≤ 4 := (clc (union_subset (g.x.hAsub c₁) (g.x.hAsub c₂))).trans hP4
      omega
    have hAc4_sub : g.x.A c₄ ⊆ g.x.A c₁ ∩ g.x.A c₂ := fun v hv4 => by
      have hvP := g.x.hAsub c₄ hv4
      have hUeqP : B3 ∪ (g.x.A c₁ ∩ g.x.A c₂) = g.x.P :=
        eoscl (union_subset ((fs _ _).trans (g.x.hAsub c₃)) (inter_subset_left.trans (g.x.hAsub c₁)))
          (by rw [cuod hB3_disj12]; omega)
      have hvU : v ∈ B3 ∪ (g.x.A c₁ ∩ g.x.A c₂) := by rw [hUeqP]; exact hvP
      rcases mem_union.mp hvU with hv3 | hv12
      · exfalso
        have hp := hb1_props c₃ hc3R hc3_1lt v (mfp hv3).1 (mfp hv3).2
        have hnot : c₄ ∉ R.filter fun x => v ∈ g.x.A x := fun h => hc4notR (mfp h).1
        have hsub : insert c₄ (R.filter fun x => v ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => v ∈ g.x.A x :=
          insert_subset (mfr ⟨hc4H, hv4⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
        have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
        change g.x.dR R v + 1 ≤ degH v at hle; omega
      · exact hv12
    have hAc4_le2 : (g.x.A c₄).card ≤ 2 := (clc hAc4_sub).trans (by omega)
    by_cases hAc4_eq2 : (g.x.A c₄).card = 2
    ·
      have hB1_eq : ((g.x.A c₁).filter fun v => g.x.av v c₁ + 1 ≤ g.x.dR R v + 2) = g.x.A c₁ :=
        eoscl (fs _ _) (by rw [hA1_eq3]; exact (hR2_b2 c₁ hc1_2).2)
      obtain ⟨w, hw12⟩ := card_pos.mp (by omega : 0 < (g.x.A c₁ ∩ g.x.A c₂).card)
      have hwAc4 : w ∈ g.x.A c₄ := (eoscl hAc4_sub (by omega)).symm ▸ hw12
      have hwA1 := (mem_inter.mp hw12).1; have hwA2 := (mem_inter.mp hw12).2
      have hwb1 := (mfp (hB1_eq.symm ▸ hwA1)).2
      have hdegH3 : 3 ≤ degH w := by
        have hsub : ({c₁, c₂, c₄} : Finset (Fin 6)) ⊆ g.x.Hv.filter fun x => w ∈ g.x.A x := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mfr ⟨by first | exact hR_subH hc1R | exact hR_subH hc2R | exact hc4H, by assumption⟩
        have hc3 : ({c₁, c₂, c₄} : Finset (Fin 6)).card = 3 := by
          have h14 : c₁ ≠ c₄ := fun h => hc4notR (h ▸ hc1R)
          rw [card_insert_of_notMem (by simp [hc12, h14]),
              card_pair (fun h : c₂ = c₄ => hc4notR (h ▸ hc2R))]
        exact hc3.symm.trans_le (clc hsub)
      have hdegR3 : g.x.dR R w = 3 := by
        have hle3 := (hb2_deg3 c₁ hc1_2 w hwA1 hwb1).1
        by_contra hne3
        have := (hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 w hwA1 hwb1 (by omega)).1; omega
      have hdegH_eq3 := ((hb2_deg3 c₁ hc1_2 w hwA1 hwb1).2.2 hdegR3).1
      have hnot : c₄ ∉ R.filter fun x => w ∈ g.x.A x := fun h => hc4notR (mfp h).1
      have hsub : insert c₄ (R.filter fun x => w ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => w ∈ g.x.A x :=
        insert_subset (mfr ⟨hc4H, hwAc4⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
      have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
      change g.x.dR R w + 1 ≤ degH w at hle; omega
    ·
      have hAc4_le1 : (g.x.A c₄).card ≤ 1 := by omega
      have hB1_eq : ((g.x.A c₁).filter fun v => g.x.av v c₁ + 1 ≤ g.x.dR R v + 2) = g.x.A c₁ :=
        eoscl (fs _ _) (by rw [hA1_eq3]; exact (hR2_b2 c₁ hc1_2).2)
      have hi_pos : 1 ≤ (B3 ∩ g.x.A c₁).card := by
        have hiu := card_union_add_card_inter B3 (g.x.A c₁)
        have hu4 : (B3 ∪ g.x.A c₁).card ≤ 4 := (clc (union_subset ((fs _ _).trans (g.x.hAsub c₃)) (g.x.hAsub c₁))).trans hP4
        omega
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (B3 ∩ g.x.A c₁).card)
      have huB3 := (mem_inter.mp hu).1; have huA1 := (mem_inter.mp hu).2
      have huA3 := (mfp huB3).1; have huP := g.x.hAsub c₃ huA3
      have hp3 := hb1_props c₃ hc3R hc3_1lt u huA3 (mfp huB3).2
      have hub1 := (mfp (hB1_eq.symm ▸ huA1)).2
      have hu_notAc4 : u ∉ g.x.A c₄ := fun h => disjoint_left.mp hB3_disj12 huB3 (hAc4_sub h)
      have hadd13 := g.x.avail_add_avail u hc1ne3 (c₁ := c₁) (c₂ := c₃)
        (g.x.not_mem_S_of_mem_A huA1) (g.x.not_mem_S_of_mem_A huA3)
      rw [(hH2 c₁ (hR_subH hc1R)).1, (hH2 c₃ (hR_subH hc3R)).1] at hadd13
      have hne10 : g.x.d2 u ≠ 10 := fun h10 => by omega
      have hu_notSc4 : u ∉ g.x.S c₄ := fun huSc4 => by
        rcases hp3.2.2.2.2.1 with h10 | h9 | h8
        · exact hne10 h10
        · have h1L := hp3.2.2.2.2.2.1 h9
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => u ∈ g.x.S cL).card)
          have hne : cL ≠ c₄ := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp hc4H).2; omega
          have h2 : 2 ≤ (univ.filter fun y : Fin 6 => u ∈ g.x.S y).card :=
            (card_pair hne).symm.trans_le (clc fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
              · exact mfr ⟨mem_univ _, huSc4⟩)
          have h43 : g.x.d4 u + g.x.d3 u = 1 := by
            rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
          have := g.x.inS_card u; omega
        · have h2L := hp3.2.2.2.2.2.2 h8
          have hnot : c₄ ∉ g.x.Lg.filter fun cL => u ∈ g.x.S cL := fun h => by
            have := (mfp (mfp h).1).2; have := (mfp hc4H).2; omega
          have h3 : 3 ≤ (univ.filter fun y : Fin 6 => u ∈ g.x.S y).card := by
            have hsub : insert c₄ (g.x.Lg.filter fun cL => u ∈ g.x.S cL) ⊆ univ.filter fun y => u ∈ g.x.S y :=
              insert_subset (mfr ⟨mem_univ _, huSc4⟩) fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩
            have := clc hsub; rw [card_insert_of_notMem hnot, h2L] at this; exact this
          have h43 : g.x.d4 u + g.x.d3 u = 2 := by
            rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ <;> omega
          have := g.x.inS_card u; omega
      have havc4_3 : 3 ≤ g.x.av u c₄ := by
        rcases hp3.2.2.2.2.1 with h10 | h9 | h8
        · exact absurd h10 hne10
        · have hadd34 := g.x.avail_add_avail u (fun h : c₃ = c₄ => hc4notR (h ▸ hc3R)) (c₁ := c₃) (c₂ := c₄)
            (g.x.not_mem_S_of_mem_A huA3) hu_notSc4
          rw [(hH2 c₃ (hR_subH hc3R)).1, (hH2 c₄ hc4H).1] at hadd34; omega
        · have ⟨hw3_6, hLw3⟩ := hp3.2.2.2.1 h8
          have h2L := hp3.2.2.2.2.2.2 h8
          have hwc4_7 : 7 ≤ g.x.w c₄ := by
            by_contra hlt
            have hwc4_6 : g.x.w c₄ = 6 := by have := (mfp hc4H).2; omega
            have hdisjHL : Disjoint g.x.Hv g.x.Lg := dlp fun x h1 h2 => by
              have := (mfp h1).2; have := (mfp h2).2; omega
            have huHL : g.x.Hv ∪ g.x.Lg = univ := by
              ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
            have hsw := g.x.sum_w; rw [← huHL, sum_union hdisjHL] at hsw
            have hLw6 : ∑ x ∈ g.x.Lg, g.x.w x = 6 := by
              calc _ = ∑ _x ∈ g.x.Lg, 3 := sum_congr rfl fun x hx => hLw3 x hx
                _ = 6 := by simp [hL2]
            have hne34 : c₃ ≠ c₄ := fun h => hc4notR (h ▸ hc3R)
            have hsub34 : ({c₃, c₄} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
              simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> [exact hR_subH hc3R; exact hc4H]
            have hHsp : ∑ x ∈ g.x.Hv, g.x.w x = (∑ x ∈ ({c₃, c₄} : Finset (Fin 6)), g.x.w x) +
                ∑ x ∈ g.x.Hv \ {c₃, c₄}, g.x.w x := by
              rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub34]
            have hrc : (g.x.Hv \ {c₃, c₄}).card = 2 := by
              rw [csos hsub34, card_pair hne34]; have := g.Light_Heavy_card; omega
            have hr16 : ∑ x ∈ g.x.Hv \ {c₃, c₄}, g.x.w x ≤ 16 := by
              calc _ ≤ ∑ _x ∈ g.x.Hv \ {c₃, c₄}, 8 := sum_le_sum fun x hx => (hH2 x (mem_sdiff.mp hx).1).2.1
                _ = 16 := by simp [hrc]
            rw [hHsp, sum_pair hne34, hw3_6, hwc4_6] at hsw; omega
          have hd4_0 : g.x.d4 u = 0 := by
            rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, _, _⟩ <;> omega
          have hb := g.avail_ge_w3_multi hd4_0 (by omega) hu_notSc4
          rw [h2L] at hb; have ha2 := g.x.ha_le2 c₄; have hwe := g.x.hw_eq c₄
          have hm4 := (hH2 c₄ hc4H).1; dsimp only [C6.m] at hm4
          split_ifs at hb <;> omega
      have hcap4 := (hH2 c₄ hc4H).2.2
      have hsw := g.swap_nat huP huA3 (by omega) hu_notAc4 (by omega)
      rw [hp3.1] at hsw; omega
  have hR2_eq : R.card = 2 := by omega
  have hdiff2 : (g.x.Hv \ R).card = 2 := by rw [csos hR_subH, hR2_eq]; have := g.Light_Heavy_card; omega
  obtain ⟨c₃, hc3m, c₄, hc4m, hc34⟩ := one_lt_card.mp (by omega : 1 < (g.x.Hv \ R).card)
  have hc3H := (mem_sdiff.mp hc3m).1; have hc3notR := (mem_sdiff.mp hc3m).2
  have hc4H := (mem_sdiff.mp hc4m).1; have hc4notR := (mem_sdiff.mp hc4m).2
  have hdegR_le2_all : ∀ v : Fin 13, g.x.dR R v ≤ 2 := fun v =>
    (clc (fs _ _)).trans (by omega)
  by_cases hR1_1 : R1.card = 1
  ·
    have hR2_1 : R2.card = 1 := by omega
    obtain ⟨c₁, hc1eq⟩ := card_eq_one.mp hR2_1
    obtain ⟨c₂, hc2eq⟩ := card_eq_one.mp hR1_1
    have hc1_2 : c₁ ∈ R2 := hc1eq.symm ▸ mem_singleton_self c₁
    have hc2_1 : c₂ ∈ R1 := hc2eq.symm ▸ mem_singleton_self c₂
    have hc1R : c₁ ∈ R := (mem_sdiff.mp hc1_2).1; have hc2R : c₂ ∈ R := (mfp hc2_1).1
    have hc12 : c₁ ≠ c₂ := fun h => (mem_sdiff.mp hc1_2).2 (h ▸ hc2_1)
    let B1 := (g.x.A c₁).filter fun v => g.x.av v c₁ + 1 ≤ g.x.dR R v + 2
    let B2 := (g.x.A c₂).filter fun v => g.x.av v c₂ + 1 ≤ g.x.dR R v + 1
    have hB1_3 : 3 ≤ B1.card := (hR2_b2 c₁ hc1_2).2
    have hB2_2 : 2 ≤ B2.card := (mfp hc2_1).2.2
    have hc2_1lt := (mfp hc2_1).2.1
    have hsum34_le3 : (g.x.A c₃).card + (g.x.A c₄).card ≤ 3 := by
      have hB2_disj3 : Disjoint B2 (g.x.A c₃) := dlp fun v hv2 hv3 => by
        have hp := hb1_props c₂ hc2R hc2_1lt v (mfp hv2).1 (mfp hv2).2
        have hnot : c₃ ∉ R.filter fun x => v ∈ g.x.A x := fun h => hc3notR (mfp h).1
        have hsub : insert c₃ (R.filter fun x => v ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => v ∈ g.x.A x :=
          insert_subset (mfr ⟨hc3H, hv3⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
        have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
        change g.x.dR R v + 1 ≤ degH v at hle; omega
      have hB2_disj4 : Disjoint B2 (g.x.A c₄) := dlp fun v hv2 hv4 => by
        have hp := hb1_props c₂ hc2R hc2_1lt v (mfp hv2).1 (mfp hv2).2
        have hnot : c₄ ∉ R.filter fun x => v ∈ g.x.A x := fun h => hc4notR (mfp h).1
        have hsub : insert c₄ (R.filter fun x => v ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => v ∈ g.x.A x :=
          insert_subset (mfr ⟨hc4H, hv4⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
        have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
        change g.x.dR R v + 1 ≤ degH v at hle; omega
      have hB2P : B2 ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c₂)
      have hA3_sub : g.x.A c₃ ⊆ g.x.P \ B2 := fun v hv => mem_sdiff.mpr ⟨g.x.hAsub c₃ hv, fun h2 => disjoint_left.mp hB2_disj3 h2 hv⟩
      have hA4_sub : g.x.A c₄ ⊆ g.x.P \ B2 := fun v hv => mem_sdiff.mpr ⟨g.x.hAsub c₄ hv, fun h2 => disjoint_left.mp hB2_disj4 h2 hv⟩
      have hPB2_le2 : (g.x.P \ B2).card ≤ 2 := by rw [csos hB2P]; omega
      by_contra hgt
      have hPB2_eq2 : (g.x.P \ B2).card = 2 := by
        have := clc hA3_sub; have := clc hA4_sub; omega
      have hA3_eq : g.x.A c₃ = g.x.P \ B2 := eoscl hA3_sub (by have := clc hA4_sub; omega)
      have hA4_eq : g.x.A c₄ = g.x.P \ B2 := eoscl hA4_sub (by have := clc hA3_sub; omega)
      have hB2_eq2 : B2.card = 2 := by rw [csos hB2P] at hPB2_eq2; omega
      have hdiff_pos : 1 ≤ (B1 \ B2).card := by
        have hsp := csaci B1 B2
        have hi : (B1 ∩ B2).card ≤ B2.card := clc inter_subset_right
        omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (B1 \ B2).card)
      have hvB1 := (mem_sdiff.mp hv).1; have hvnotB2 := (mem_sdiff.mp hv).2
      have hvA1 := (mfp hvB1).1; have hvP := g.x.hAsub c₁ hvA1
      have hv3 : v ∈ g.x.A c₃ := hA3_eq.symm ▸ mem_sdiff.mpr ⟨hvP, hvnotB2⟩
      have hv4 : v ∈ g.x.A c₄ := hA4_eq.symm ▸ mem_sdiff.mpr ⟨hvP, hvnotB2⟩
      have hdeg3 : 3 ≤ degH v := by
        have hsub : ({c₁, c₃, c₄} : Finset (Fin 6)) ⊆ g.x.Hv.filter fun x => v ∈ g.x.A x := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact mfr ⟨by first | exact hR_subH hc1R | exact hc3H | exact hc4H, by assumption⟩
        have hc3 : ({c₁, c₃, c₄} : Finset (Fin 6)).card = 3 := by
          have h13 : c₁ ≠ c₃ := fun h => hc3notR (h ▸ hc1R)
          have h14 : c₁ ≠ c₄ := fun h => hc4notR (h ▸ hc1R)
          rw [card_insert_of_notMem (by simp [h13, h14]),
              card_pair hc34]
        exact hc3.symm.trans_le (clc hsub)
      have := (hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 v hvA1 (mfp hvB1).2 (hdegR_le2_all v)).1; omega
    have hex_c' : ∃ c' ∈ ({c₃, c₄} : Finset (Fin 6)), c' ∈ g.x.Hv ∧ c' ∉ R ∧ (g.x.A c').card ≤ 1 := by
      by_cases h3 : (g.x.A c₃).card ≤ 1
      · exact ⟨c₃, by simp, hc3H, hc3notR, h3⟩
      · exact ⟨c₄, by simp, hc4H, hc4notR, by omega⟩
    obtain ⟨c', _, hc'H, hc'notR, hAc'1⟩ := hex_c'
    have hi_pos : 1 ≤ (B1 ∩ B2).card := by
      have hiu := card_union_add_card_inter B1 B2
      have hu4 : (B1 ∪ B2).card ≤ 4 := (clc (union_subset ((fs _ _).trans (g.x.hAsub c₁)) ((fs _ _).trans (g.x.hAsub c₂)))).trans hP4
      omega
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (B1 ∩ B2).card)
    have huB1 := (mem_inter.mp hu).1; have huB2 := (mem_inter.mp hu).2
    have huA1 := (mfp huB1).1; have huA2 := (mfp huB2).1; have huP := g.x.hAsub c₂ huA2
    have hp2 := hb1_props c₂ hc2R hc2_1lt u huA2 (mfp huB2).2
    have hu_notAc' : u ∉ g.x.A c' := fun huAc' => by
      have hnot : c' ∉ R.filter fun x => u ∈ g.x.A x := fun h => hc'notR (mfp h).1
      have hsub : insert c' (R.filter fun x => u ∈ g.x.A x) ⊆ g.x.Hv.filter fun x => u ∈ g.x.A x :=
        insert_subset (mfr ⟨hc'H, huAc'⟩) fun x hx => mfr ⟨hR_subH (mfp hx).1, (mfp hx).2⟩
      have hle := clc hsub; rw [card_insert_of_notMem hnot] at hle
      change g.x.dR R u + 1 ≤ degH u at hle; omega
    have hadd12 := g.x.avail_add_avail u hc12 (c₁ := c₁) (c₂ := c₂)
      (g.x.not_mem_S_of_mem_A huA1) (g.x.not_mem_S_of_mem_A huA2)
    rw [(hH2 c₁ (hR_subH hc1R)).1, (hH2 c₂ (hR_subH hc2R)).1] at hadd12
    have hub1 := (mfp huB1).2
    have hne10 : g.x.d2 u ≠ 10 := fun h10 => by omega
    have hu_notSc' : u ∉ g.x.S c' := fun huSc' => by
      rcases hp2.2.2.2.2.1 with h10 | h9 | h8
      · exact hne10 h10
      · have h1L := hp2.2.2.2.2.2.1 h9
        obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (g.x.Lg.filter fun cL => u ∈ g.x.S cL).card)
        have hne : cL ≠ c' := fun h => by have := (mfp (mfp hcL).1).2; rw [h] at this; have := (mfp hc'H).2; omega
        have h2 : 2 ≤ (univ.filter fun y : Fin 6 => u ∈ g.x.S y).card :=
          (card_pair hne).symm.trans_le (clc fun y hy => by
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact mfr ⟨mem_univ _, (mfp hcL).2⟩
            · exact mfr ⟨mem_univ _, huSc'⟩)
        have h43 : g.x.d4 u + g.x.d3 u = 1 := by
          rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
        have := g.x.inS_card u; omega
      · have h2L := hp2.2.2.2.2.2.2 h8
        have hnot : c' ∉ g.x.Lg.filter fun cL => u ∈ g.x.S cL := fun h => by
          have := (mfp (mfp h).1).2; have := (mfp hc'H).2; omega
        have h3 : 3 ≤ (univ.filter fun y : Fin 6 => u ∈ g.x.S y).card := by
          have hsub : insert c' (g.x.Lg.filter fun cL => u ∈ g.x.S cL) ⊆ univ.filter fun y => u ∈ g.x.S y :=
            insert_subset (mfr ⟨mem_univ _, huSc'⟩) fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩
          have := clc hsub; rw [card_insert_of_notMem hnot, h2L] at this; exact this
        have h43 : g.x.d4 u + g.x.d3 u = 2 := by
          rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ <;> omega
        have := g.x.inS_card u; omega
    have havc'_3 : 3 ≤ g.x.av u c' := by
      rcases hp2.2.2.2.2.1 with h10 | h9 | h8
      · exact absurd h10 hne10
      · have hadd2' := g.x.avail_add_avail u (fun h : c₂ = c' => hc'notR (h ▸ hc2R)) (c₁ := c₂) (c₂ := c')
          (g.x.not_mem_S_of_mem_A huA2) hu_notSc'
        rw [(hH2 c₂ (hR_subH hc2R)).1, (hH2 c' hc'H).1] at hadd2'; omega
      · have ⟨hw2_6, hLw3⟩ := hp2.2.2.2.1 h8
        have h2L := hp2.2.2.2.2.2.2 h8
        have hwc'_7 : 7 ≤ g.x.w c' := by
          by_contra hlt
          have hwc'_6 : g.x.w c' = 6 := by have := (mfp hc'H).2; omega
          have hdisjHL : Disjoint g.x.Hv g.x.Lg := dlp fun x h1 h2 => by
            have := (mfp h1).2; have := (mfp h2).2; omega
          have huHL : g.x.Hv ∪ g.x.Lg = univ := by
            ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := g.x.w_ne5 x; omega
          have hsw := g.x.sum_w; rw [← huHL, sum_union hdisjHL] at hsw
          have hLw6 : ∑ x ∈ g.x.Lg, g.x.w x = 6 := by
            calc _ = ∑ _x ∈ g.x.Lg, 3 := sum_congr rfl fun x hx => hLw3 x hx
              _ = 6 := by simp [hL2]
          have hne2' : c₂ ≠ c' := fun h => hc'notR (h ▸ hc2R)
          have hsub2' : ({c₂, c'} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> [exact hR_subH hc2R; exact hc'H]
          have hHsp : ∑ x ∈ g.x.Hv, g.x.w x = (∑ x ∈ ({c₂, c'} : Finset (Fin 6)), g.x.w x) +
              ∑ x ∈ g.x.Hv \ {c₂, c'}, g.x.w x := by
            rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hsub2']
          have hrc : (g.x.Hv \ {c₂, c'}).card = 2 := by
            rw [csos hsub2', card_pair hne2']; have := g.Light_Heavy_card; omega
          have hr16 : ∑ x ∈ g.x.Hv \ {c₂, c'}, g.x.w x ≤ 16 := by
            calc _ ≤ ∑ _x ∈ g.x.Hv \ {c₂, c'}, 8 := sum_le_sum fun x hx => (hH2 x (mem_sdiff.mp hx).1).2.1
              _ = 16 := by simp [hrc]
          rw [hHsp, sum_pair hne2', hw2_6, hwc'_6] at hsw; omega
        have hd4_0 : g.x.d4 u = 0 := by
          rcases g.x.P_bounds.2.2.1 u huP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, _, _⟩ <;> omega
        have hb := g.avail_ge_w3_multi hd4_0 (by omega) hu_notSc'
        rw [h2L] at hb; have ha2 := g.x.ha_le2 c'; have hwe := g.x.hw_eq c'
        have hm' := (hH2 c' hc'H).1; dsimp only [C6.m] at hm'
        split_ifs at hb <;> omega
    have hcap' := (hH2 c' hc'H).2.2
    have hsw := g.swap_nat huP huA2 (by omega) hu_notAc' (by omega)
    rw [hp2.1] at hsw; omega
  ·
    have hR2_2 : R2.card = 2 := by omega
    obtain ⟨c₁, hc1_2, c₂, hc2_2, hc12⟩ := one_lt_card.mp (by omega : 1 < R2.card)
    have hc1R : c₁ ∈ R := (mem_sdiff.mp hc1_2).1; have hc2R : c₂ ∈ R := (mem_sdiff.mp hc2_2).1
    have hReq12 : R = {c₁, c₂} := (eoscl (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      (by rw [card_pair hc12]; omega)).symm
    let B1 := (g.x.A c₁).filter fun v => g.x.av v c₁ + 1 ≤ g.x.dR R v + 2
    let B2 := (g.x.A c₂).filter fun v => g.x.av v c₂ + 1 ≤ g.x.dR R v + 2
    have hB1_3 : 3 ≤ B1.card := (hR2_b2 c₁ hc1_2).2
    have hB2_3 : 3 ≤ B2.card := (hR2_b2 c₂ hc2_2).2
    have hA1_3 : 3 ≤ (g.x.A c₁).card := by have := (hR2_b2 c₁ hc1_2).1; omega
    have hA2_3 : 3 ≤ (g.x.A c₂).card := by have := (hR2_b2 c₂ hc2_2).1; omega
    have h12_ge2 : 2 ≤ (B1 ∩ B2).card := by
      have hiu := card_union_add_card_inter B1 B2
      have hu4 : (B1 ∪ B2).card ≤ 4 := (clc (union_subset ((fs _ _).trans (g.x.hAsub c₁)) ((fs _ _).trans (g.x.hAsub c₂)))).trans hP4
      omega
    have hdisj12_34 : ∀ c' ∈ ({c₃, c₄} : Finset (Fin 6)), Disjoint (B1 ∩ B2) (g.x.A c') := fun c' hc' =>
      dlp fun v hv12 hv' => by
        have hvB1 := (mem_inter.mp hv12).1; have hvB2 := (mem_inter.mp hv12).2
        have hvA1 := (mfp hvB1).1; have hvA2 := (mfp hvB2).1
        have hdegH2 := (hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 v hvA1 (mfp hvB1).2 (hdegR_le2_all v)).1
        have hc'H' : c' ∈ g.x.Hv := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
        have hc'notR' : c' ∉ R := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
        have h3 : 3 ≤ degH v := by
          have hsub : ({c₁, c₂, c'} : Finset (Fin 6)) ⊆ g.x.Hv.filter fun x => v ∈ g.x.A x := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact mfr ⟨by first | exact hR_subH hc1R | exact hR_subH hc2R | exact hc'H', by assumption⟩
          have hc3 : ({c₁, c₂, c'} : Finset (Fin 6)).card = 3 := by
            have h1c' : c₁ ≠ c' := fun h => hc'notR' (h ▸ hc1R)
            rw [card_insert_of_notMem (by simp [hc12, h1c']),
                card_pair (fun h : c₂ = c' => hc'notR' (h ▸ hc2R))]
          exact hc3.symm.trans_le (clc hsub)
        omega
    have hv12_c'_bound : ∀ v ∈ B1 ∩ B2, ∀ c' ∈ ({c₃, c₄} : Finset (Fin 6)), v ∉ g.x.S c' →
        (g.x.A c').card ≤ 1 →
        (g.x.A c').card = 1 ∧ (g.x.A c₁).card = 3 ∧ (g.x.A c₂).card = 3 ∧
        g.x.av v c' ≤ 2 ∧ g.x.d2 v ≤ 9 := fun v hv12 c' hc' hvSc' hAc'1 => by
      have hvB1 := (mem_inter.mp hv12).1; have hvB2 := (mem_inter.mp hv12).2
      have hvA1 := (mfp hvB1).1; have hvA2 := (mfp hvB2).1; have hvP := g.x.hAsub c₁ hvA1
      have hc'H' : c' ∈ g.x.Hv := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
      have hc'notR' : c' ∉ R := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
      have hvnot' : v ∉ g.x.A c' := disjoint_left.mp (hdisj12_34 c' hc') hv12
      have hdeg2 : g.x.dR R v = 2 := by
        have h2 : 2 ≤ g.x.dR R v := (card_pair hc12).symm.trans_le (clc fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mfr ⟨by assumption, by assumption⟩)
        have := hdegR_le2_all v; omega
      have hav1_le3 : g.x.av v c₁ ≤ 3 := by have := (mfp hvB1).2; omega
      have hav2_le3 : g.x.av v c₂ ≤ 3 := by have := (mfp hvB2).2; omega
      have ⟨hmc'2, hwc'8, hcapc'4⟩ := hH2 c' hc'H'
      have hadd1' := g.x.avail_add_avail v (fun h : c₁ = c' => hc'notR' (h ▸ hc1R)) (c₁ := c₁) (c₂ := c')
        (g.x.not_mem_S_of_mem_A hvA1) hvSc'
      rw [(hH2 c₁ (hR_subH hc1R)).1, hmc'2] at hadd1'
      have havc'1 : 1 ≤ g.x.av v c' := by have : 8 ≤ g.x.d2 v := (mfp hvP).2; omega
      have hsw1 := g.swap_nat hvP hvA1 havc'1 hvnot' (by omega)
      have hsw2 := g.swap_nat hvP hvA2 havc'1 hvnot' (by omega)
      have havc'2 : 2 ≤ g.x.av v c' := by
        have hp1 := hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 v hvA1 (mfp hvB1).2 (by omega)
        rcases hp1.2.1 with h10 | h9 | h8
        · have := g.x.avail_ge_sub v c' hvSc'; omega
        · exact g.x.avail_ge2_of_d2_ge9_w8 hvP (by omega) hwc'8 hvSc'
        · have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (hR2_b2 c₁ hc1_2).1 hvA1 (mfp hvB1).2
          rw [hL2, hdeg2] at hdl
          have h2L : 2 ≤ (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card := by
            dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
          exact g.avail_ge2_of_d2_8_two_light hvP h8 h2L hwc'8 hvSc'
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    have hv12_notS_le9 : ∀ v ∈ B1 ∩ B2, g.x.d2 v ≤ 9 → ∀ c' ∈ ({c₃, c₄} : Finset (Fin 6)), v ∉ g.x.S c' := fun v hv12 hd9 c' hc' hvSc' => by
      have hvB1 := (mem_inter.mp hv12).1; have hvB2 := (mem_inter.mp hv12).2
      have hvA1 := (mfp hvB1).1; have hvA2 := (mfp hvB2).1; have hvP := g.x.hAsub c₁ hvA1
      have hc'H' : c' ∈ g.x.Hv := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
      have hdeg2 : g.x.dR R v = 2 := by
        have h2 : 2 ≤ g.x.dR R v := (card_pair hc12).symm.trans_le (clc fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mfr ⟨by assumption, by assumption⟩)
        have := hdegR_le2_all v; omega
      have hdl := g.degR_add_light_le hR_heavy (b := 2) (by omega) (hR2_b2 c₁ hc1_2).1 hvA1 (mfp hvB1).2
      rw [hL2, hdeg2] at hdl
      have hnot : c' ∉ g.x.Lg.filter fun cL => v ∈ g.x.S cL := fun h => by
        have := (mfp (mfp h).1).2; have := (mfp hc'H').2; omega
      have hle_inS : (g.x.Lg.filter fun cL => v ∈ g.x.S cL).card + 1 ≤ g.x.d4 v + g.x.d3 v := by
        rw [← g.x.inS_card v]
        have hsub : insert c' (g.x.Lg.filter fun cL => v ∈ g.x.S cL) ⊆ univ.filter fun y => v ∈ g.x.S y :=
          insert_subset (mfr ⟨mem_univ _, hvSc'⟩) fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩
        have := clc hsub; rw [card_insert_of_notMem hnot] at this; exact this
      rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, h9⟩ | ⟨a, b, h8⟩
      · omega
      · omega
      · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
      · dsimp only [C6.need] at hdl; split_ifs at hdl <;> omega
    by_cases h12_ge3 : 3 ≤ (B1 ∩ B2).card
    ·
      have h12P : B1 ∩ B2 ⊆ g.x.P := inter_subset_left.trans ((fs _ _).trans (g.x.hAsub c₁))
      have hA3_le1 : (g.x.A c₃).card ≤ 1 := by
        have hsub : g.x.A c₃ ⊆ g.x.P \ (B1 ∩ B2) := fun v hv => mem_sdiff.mpr ⟨g.x.hAsub c₃ hv, fun h => disjoint_left.mp (hdisj12_34 c₃ (by simp)) h hv⟩
        exact (clc hsub).trans (by rw [csos h12P]; omega)
      have hA4_le1 : (g.x.A c₄).card ≤ 1 := by
        have hsub : g.x.A c₄ ⊆ g.x.P \ (B1 ∩ B2) := fun v hv => mem_sdiff.mpr ⟨g.x.hAsub c₄ hv, fun h => disjoint_left.mp (hdisj12_34 c₄ (by simp)) h hv⟩
        exact (clc hsub).trans (by rw [csos h12P]; omega)
      by_cases hP3 : g.x.P.card = 3
      · have hA3_0 : (g.x.A c₃).card = 0 := by
          have hsub : g.x.A c₃ ⊆ g.x.P \ (B1 ∩ B2) := fun v hv => mem_sdiff.mpr ⟨g.x.hAsub c₃ hv, fun h => disjoint_left.mp (hdisj12_34 c₃ (by simp)) h hv⟩
          exact Nat.le_zero.mp ((clc hsub).trans (by rw [csos h12P]; omega))
        have hA4_0 : (g.x.A c₄).card = 0 := by
          have hsub : g.x.A c₄ ⊆ g.x.P \ (B1 ∩ B2) := fun v hv => mem_sdiff.mpr ⟨g.x.hAsub c₄ hv, fun h => disjoint_left.mp (hdisj12_34 c₄ (by simp)) h hv⟩
          exact Nat.le_zero.mp ((clc hsub).trans (by rw [csos h12P]; omega))
        obtain ⟨v, hv12⟩ := card_pos.mp (by omega : 0 < (B1 ∩ B2).card)
        have hex_notS : ∃ c' ∈ ({c₃, c₄} : Finset (Fin 6)), v ∉ g.x.S c' := by
          by_cases hd9 : g.x.d2 v ≤ 9
          · exact ⟨c₃, by simp, hv12_notS_le9 v hv12 hd9 c₃ (by simp)⟩
          · by_contra hall; push Not at hall
            have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card :=
              (card_pair hc34).symm.trans_le (clc fun y hy => mfr ⟨mem_univ _, hall y hy⟩)
            have hvP := g.x.hAsub c₁ (mfp (mem_inter.mp hv12).1).1
            have h43 : g.x.d4 v + g.x.d3 v ≤ 1 := by
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
            have := g.x.inS_card v; omega
        obtain ⟨c', hc', hvSc'⟩ := hex_notS
        have h0 : (g.x.A c').card = 0 := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
        have := (hv12_c'_bound v hv12 c' hc' hvSc' (by omega)).1; omega
      ·
        have hP4_eq : g.x.P.card = 4 := by omega
        have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
        have hsp := cfacfn (s := g.x.P) (p := fun v => g.x.d4 v = 0)
        have hiu := card_union_add_card_inter (B1 ∩ B2) (g.x.P.filter fun v => ¬ g.x.d4 v = 0)
        have hu4 : ((B1 ∩ B2) ∪ (g.x.P.filter fun v => ¬ g.x.d4 v = 0)).card ≤ 4 :=
          (clc (union_subset h12P (fs _ _))).trans (by omega)
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((B1 ∩ B2) ∩ (g.x.P.filter fun v => ¬ g.x.d4 v = 0)).card)
        have hv12 := (mem_inter.mp hv).1; have hvP := (mfp (mem_inter.mp hv).2).1
        have hne0 := (mfp (mem_inter.mp hv).2).2
        have hd9 : g.x.d2 v = 9 := by
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
        have hvnotS3 := hv12_notS_le9 v hv12 (by omega) c₃ (by simp)
        have hvnotS4 := hv12_notS_le9 v hv12 (by omega) c₄ (by simp)
        have hb3 := hv12_c'_bound v hv12 c₃ (by simp) hvnotS3 hA3_le1
        have hb4 := hv12_c'_bound v hv12 c₄ (by simp) hvnotS4 hA4_le1
        have hadd34 := g.x.avail_add_avail v hc34 (c₁ := c₃) (c₂ := c₄) hvnotS3 hvnotS4
        rw [(hH2 c₃ hc3H).1, (hH2 c₄ hc4H).1] at hadd34; omega
    ·
      have h12_eq2 : (B1 ∩ B2).card = 2 := by omega
      have hiu := card_union_add_card_inter B1 B2
      have hB1P : B1 ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c₁)
      have hB2P : B2 ⊆ g.x.P := (fs _ _).trans (g.x.hAsub c₂)
      have hu4 : (B1 ∪ B2).card ≤ 4 := (clc (union_subset hB1P hB2P)).trans hP4
      have hP4_eq : g.x.P.card = 4 := by
        have := clc (union_subset hB1P hB2P); omega
      have hB1_eq3 : B1.card = 3 := by omega
      have hB2_eq3 : B2.card = 3 := by omega
      have hUeqP : B1 ∪ B2 = g.x.P := eoscl (union_subset hB1P hB2P) (by omega)
      have hs1 : (B1 \ B2).card = 1 := by have := csaci B1 B2; omega
      have hs2 : (B2 \ B1).card = 1 := by have := csaci B2 B1; rw [inter_comm] at this; omega
      obtain ⟨v₃, hv3eq⟩ := card_eq_one.mp hs1
      obtain ⟨v₄, hv4eq⟩ := card_eq_one.mp hs2
      have hv3B1 : v₃ ∈ B1 := (mem_sdiff.mp (hv3eq.symm ▸ mem_singleton_self v₃)).1
      have hv3notB2 : v₃ ∉ B2 := (mem_sdiff.mp (hv3eq.symm ▸ mem_singleton_self v₃)).2
      have hv4B2 : v₄ ∈ B2 := (mem_sdiff.mp (hv4eq.symm ▸ mem_singleton_self v₄)).1
      have hv4notB1 : v₄ ∉ B1 := (mem_sdiff.mp (hv4eq.symm ▸ mem_singleton_self v₄)).2
      have hv34 : v₃ ≠ v₄ := fun h => hv3notB2 (h ▸ hv4B2)
      have hP_diff : g.x.P \ (B1 ∩ B2) = {v₃, v₄} := by
        ext x; simp only [mem_sdiff, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxP, hxnot12⟩
          rcases mem_union.mp (hUeqP.symm ▸ hxP) with hx1 | hx2
          · exact Or.inl (mem_singleton.mp (hv3eq ▸ mem_sdiff.mpr ⟨hx1, fun h2 => hxnot12 ⟨hx1, h2⟩⟩))
          · exact Or.inr (mem_singleton.mp (hv4eq ▸ mem_sdiff.mpr ⟨hx2, fun h1 => hxnot12 ⟨h1, hx2⟩⟩))
        · rintro (rfl | rfl)
          · exact ⟨hB1P hv3B1, fun h => hv3notB2 h.2⟩
          · exact ⟨hB2P hv4B2, fun h => hv4notB1 h.1⟩
      have hsumH_le8 : ∑ x ∈ g.x.Hv, (g.x.A x).card ≤ 8 := by
        rw [hsum_degH]
        calc _ ≤ ∑ _v ∈ g.x.P, 2 := sum_le_sum fun v hvP => by
              rcases mem_union.mp (hUeqP.symm ▸ hvP) with hv1 | hv2
              · exact (hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 v (mfp hv1).1 (mfp hv1).2 (hdegR_le2_all v)).1
              · exact (hb2_deg_le2 c₂ hc2R (hR2_b2 c₂ hc2_2).1 v (mfp hv2).1 (mfp hv2).2 (hdegR_le2_all v)).1
          _ = 8 := by simp [hP4_eq]
      have hHeq4 : g.x.Hv = {c₁, c₂, c₃, c₄} := by
        have hsub : ({c₁, c₂, c₃, c₄} : Finset (Fin 6)) ⊆ g.x.Hv := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> [exact hR_subH hc1R; exact hR_subH hc2R; exact hc3H; exact hc4H]
        have hc4 : ({c₁, c₂, c₃, c₄} : Finset (Fin 6)).card = 4 := by
          have h13 : c₁ ≠ c₃ := fun h => hc3notR (h ▸ hc1R)
          have h14 : c₁ ≠ c₄ := fun h => hc4notR (h ▸ hc1R)
          have h23 : c₂ ≠ c₃ := fun h => hc3notR (h ▸ hc2R)
          have h24 : c₂ ≠ c₄ := fun h => hc4notR (h ▸ hc2R)
          rw [card_insert_of_notMem (by simp [hc12, h13, h14]),
              card_insert_of_notMem (by simp [h23, h24]),
              card_pair hc34]
        exact (eoscl hsub (by have := g.Light_Heavy_card; omega)).symm
      have hsum4 : (g.x.A c₁).card + (g.x.A c₂).card + (g.x.A c₃).card + (g.x.A c₄).card ≤ 8 := by
        have h13 : c₁ ≠ c₃ := fun h => hc3notR (h ▸ hc1R)
        have h14 : c₁ ≠ c₄ := fun h => hc4notR (h ▸ hc1R)
        have h23 : c₂ ≠ c₃ := fun h => hc3notR (h ▸ hc2R)
        have h24 : c₂ ≠ c₄ := fun h => hc4notR (h ▸ hc2R)
        rw [hHeq4, sum_insert (by simp [hc12, h13, h14]),
            sum_insert (by simp [h23, h24]),
            sum_pair hc34] at hsumH_le8; omega
      have hAc34_pos : 1 ≤ (g.x.A c₃).card ∧ 1 ≤ (g.x.A c₄).card := by
        have hno0 : ∀ c' c'' : Fin 6, (c' = c₃ ∧ c'' = c₄) ∨ (c' = c₄ ∧ c'' = c₃) → (g.x.A c').card ≠ 0 := fun c' c'' hpair h0 => by
          have hc'm : c' ∈ ({c₃, c₄} : Finset (Fin 6)) := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hc''m : c'' ∈ ({c₃, c₄} : Finset (Fin 6)) := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          have hc'H' : c' ∈ g.x.Hv := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hc''H' : c'' ∈ g.x.Hv := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
          have hne_cc : c' ≠ c'' := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hc34; exact hc34.symm
          have hall10 : ∀ v ∈ B1 ∩ B2, g.x.d2 v = 10 ∧ g.x.d4 v = 0 ∧ v ∉ g.x.S c'' := fun v hv12 => by
            have hvSc' : v ∈ g.x.S c' := by
              by_contra hnot; have := (hv12_c'_bound v hv12 c' hc'm hnot (by omega)).1; omega
            have hd10 : g.x.d2 v = 10 := by
              have hvA1 := (mfp (mem_inter.mp hv12).1).1
              have hp1 := hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 v hvA1 (mfp (mem_inter.mp hv12).1).2 (hdegR_le2_all v)
              rcases hp1.2.1 with h10 | h9 | h8
              · exact h10
              · exact absurd hvSc' (hv12_notS_le9 v hv12 (by omega) c' hc'm)
              · exact absurd hvSc' (hv12_notS_le9 v hv12 (by omega) c' hc'm)
            have hvP := g.x.hAsub c₁ (mfp (mem_inter.mp hv12).1).1
            have h43 : g.x.d4 v = 0 ∧ g.x.d3 v = 1 := by
              rcases g.x.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
            refine ⟨hd10, h43.1, fun hvSc'' => ?_⟩
            have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v ∈ g.x.S y).card :=
              (card_pair hne_cc).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
            have := g.x.inS_card v; omega
          obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < (B1 ∩ B2).card)
          have hAc''_ge2 : 2 ≤ (g.x.A c'').card := by
            by_contra hlt
            have := (hv12_c'_bound v0 hv0 c'' hc''m (hall10 v0 hv0).2.2 (by omega)).2.2.2.2
            have := (hall10 v0 hv0).1; omega
          have hAc''_eq2 : (g.x.A c'').card = 2 := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hA1_eq3 : (g.x.A c₁).card = 3 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hA2_eq3 : (g.x.A c₂).card = 3 := by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
          have hA2_eq_B2 : g.x.A c₂ = B2 := (eoscl (fs _ _) (show (g.x.A c₂).card ≤ B2.card by omega)).symm
          have hAc''_eq : g.x.A c'' = {v₃, v₄} := by
            have hsub : g.x.A c'' ⊆ {v₃, v₄} := fun x hx =>
              hP_diff ▸ mem_sdiff.mpr ⟨g.x.hAsub c'' hx, fun h12 => disjoint_left.mp (hdisj12_34 c'' hc''m) h12 hx⟩
            exact eoscl hsub (by rw [card_pair hv34]; omega)
          have hv3_d9 : g.x.d2 v₃ = 9 := by
            have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
            have hsub0 : B1 ∩ B2 ⊆ g.x.P.filter fun v => g.x.d4 v = 0 := fun v hv =>
              mfr ⟨hB1P (mem_inter.mp hv).1, (hall10 v hv).2.1⟩
            have heq0 : g.x.P.filter (fun v => g.x.d4 v = 0) = B1 ∩ B2 :=
              (eoscl hsub0 (by omega)).symm
            have hv3_ne0 : g.x.d4 v₃ ≠ 0 := fun h4_0 =>
              hv3notB2 (mem_inter.mp (heq0 ▸ mfr ⟨hB1P hv3B1, h4_0⟩)).2
            rcases g.x.P_bounds.2.2.1 v₃ (hB1P hv3B1) with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
          have hv3A1 := (mfp hv3B1).1; have hv3b1 := (mfp hv3B1).2
          have hv3A'' : v₃ ∈ g.x.A c'' := hAc''_eq.symm ▸ mem_insert_self v₃ {v₄}
          have hv3notA2 : v₃ ∉ g.x.A c₂ := by rw [hA2_eq_B2]; exact hv3notB2
          have hdegR1 : g.x.dR R v₃ = 1 := by
            dsimp only [C6.dR]; rw [hReq12]
            have hf : ({c₁, c₂} : Finset (Fin 6)).filter (fun x => v₃ ∈ g.x.A x) = {c₁} := by
              ext x; simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hv3notA2
              · rintro rfl; exact ⟨Or.inl rfl, hv3A1⟩
            rw [hf, card_singleton]
          have hv3_notSc' : v₃ ∉ g.x.S c' := fun hv3Sc' => by
            have hnotS_L : ∀ cL ∈ g.x.Lg, v₃ ∉ g.x.S cL := fun cL hcL hv3SL => by
              have hne : cL ≠ c' := fun h => by have := (mfp hcL).2; rw [h] at this; have := (mfp hc'H').2; omega
              have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v₃ ∈ g.x.S y).card :=
                (card_pair hne).symm.trans_le (clc fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              have h43 : g.x.d4 v₃ + g.x.d3 v₃ = 1 := by
                rcases g.x.P_bounds.2.2.1 v₃ (hB1P hv3B1) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
              have := g.x.inS_card v₃; omega
            have hLuse : ∀ cL ∈ g.x.Lg, v₃ ∈ g.x.A cL := fun cL hcL =>
              g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) (hR2_b2 c₁ hc1_2).1 hv3A1 hv3b1
                (mfp hcL).2 (hnotS_L cL hcL)
            have hne1'' : c₁ ≠ c'' := fun h => by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc4notR (h ▸ hc1R); exact hc3notR (h ▸ hc1R)]
            have hdisj : Disjoint ({c₁, c''} : Finset (Fin 6)) g.x.Lg := dlp fun y h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1; have hLw := (mfp h2).2
              rcases h1 with hy | hy
              · rw [hy] at hLw; have := hR_heavy c₁ hc1R; omega
              · rw [hy] at hLw; have := (mfp hc''H').2; omega
            have hsub : ({c₁, c''} : Finset (Fin 6)) ∪ g.x.Lg ⊆ univ.filter fun y => v₃ ∈ g.x.A y := union_subset
              (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mfr ⟨mem_univ _, hLuse cL hcL⟩)
            have hle := clc hsub
            have hdeg := g.x.hAdeg v₃ (hB1P hv3B1); change (univ.filter fun y : Fin 6 => v₃ ∈ g.x.A y).card = g.x.need v₃ at hdeg
            rw [cuod hdisj, card_pair hne1'', hL2, hdeg] at hle
            dsimp only [C6.need] at hle; split_ifs at hle <;> omega
          have ⟨_, hwc'8, hcapc'4⟩ := hH2 c' hc'H'
          have havc'2 := g.x.avail_ge2_of_d2_ge9_w8 (hB1P hv3B1) (by omega) hwc'8 hv3_notSc'
          have hv3notAc' : v₃ ∉ g.x.A c' := fun h => by have := card_pos.mpr ⟨v₃, h⟩; omega
          have hsw := g.swap_nat (hB1P hv3B1) hv3A1 (by omega) hv3notAc' (by omega); omega
        exact ⟨by have := hno0 c₃ c₄ (Or.inl ⟨rfl, rfl⟩); omega, by have := hno0 c₄ c₃ (Or.inr ⟨rfl, rfl⟩); omega⟩
      have hA3_1 : (g.x.A c₃).card = 1 := by omega
      have hA4_1 : (g.x.A c₄).card = 1 := by omega
      have hA1_3' : (g.x.A c₁).card = 3 := by omega
      have hA2_3' : (g.x.A c₂).card = 3 := by omega
      have hA1_eq_B1 : g.x.A c₁ = B1 := (eoscl (fs _ _) (show (g.x.A c₁).card ≤ B1.card by omega)).symm
      have hA2_eq_B2 : g.x.A c₂ = B2 := (eoscl (fs _ _) (show (g.x.A c₂).card ≤ B2.card by omega)).symm
      have h12_d4_0 : ∀ v ∈ B1 ∩ B2, g.x.d4 v = 0 := fun v hv12 => by
        by_contra hne0
        have hvP := hB1P (mem_inter.mp hv12).1
        have hd9 : g.x.d2 v = 9 := by
          rcases g.x.P_bounds.2.2.1 v hvP with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
        have hns3 := hv12_notS_le9 v hv12 (by omega) c₃ (by simp)
        have hns4 := hv12_notS_le9 v hv12 (by omega) c₄ (by simp)
        have hb3 := hv12_c'_bound v hv12 c₃ (by simp) hns3 (by omega)
        have hb4 := hv12_c'_bound v hv12 c₄ (by simp) hns4 (by omega)
        have hadd34 := g.x.avail_add_avail v hc34 (c₁ := c₃) (c₂ := c₄) hns3 hns4
        rw [(hH2 c₃ hc3H).1, (hH2 c₄ hc4H).1] at hadd34; omega
      have hv3_d9 : g.x.d2 v₃ = 9 := by
        have ⟨h0_le2, _⟩ := g.x.P4_d4_le2 hP4_eq
        have hsub0 : B1 ∩ B2 ⊆ g.x.P.filter fun v => g.x.d4 v = 0 := fun v hv =>
          mfr ⟨hB1P (mem_inter.mp hv).1, h12_d4_0 v hv⟩
        have heq0 : g.x.P.filter (fun v => g.x.d4 v = 0) = B1 ∩ B2 :=
          (eoscl hsub0 (by omega)).symm
        have hv3_ne0 : g.x.d4 v₃ ≠ 0 := fun h4_0 =>
          hv3notB2 (mem_inter.mp (heq0 ▸ mfr ⟨hB1P hv3B1, h4_0⟩)).2
        rcases g.x.P_bounds.2.2.1 v₃ (hB1P hv3B1) with ⟨a, _, _⟩ | ⟨a, _, _⟩ | ⟨_, _, h9⟩ | ⟨a, _, _⟩ <;> omega
      have hv3A1 := (mfp hv3B1).1; have hv3b1 := (mfp hv3B1).2
      have hv3notA2 : v₃ ∉ g.x.A c₂ := by rw [hA2_eq_B2]; exact hv3notB2
      have hdegR1 : g.x.dR R v₃ = 1 := by
        dsimp only [C6.dR]; rw [hReq12]
        have hf : ({c₁, c₂} : Finset (Fin 6)).filter (fun x => v₃ ∈ g.x.A x) = {c₁} := by
          ext x; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hx⟩; rfl; exact absurd hx hv3notA2
          · rintro rfl; exact ⟨Or.inl rfl, hv3A1⟩
        rw [hf, card_singleton]
      have hex_free : ∃ c' ∈ ({c₃, c₄} : Finset (Fin 6)), v₃ ∉ g.x.A c' ∧ v₃ ∉ g.x.S c' := by
        have h43 : g.x.d4 v₃ + g.x.d3 v₃ = 1 := by
          rcases g.x.P_bounds.2.2.1 v₃ (hB1P hv3B1) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨a, b, _⟩ | ⟨_, _, h⟩ <;> omega
        have hdegH2 := (hb2_deg_le2 c₁ hc1R (hR2_b2 c₁ hc1_2).1 v₃ hv3A1 hv3b1 (by omega)).1
        by_cases h3A : v₃ ∈ g.x.A c₃
        ·
          have hv3not4 : v₃ ∉ g.x.A c₄ := fun h4A => by
            have h3 : 3 ≤ degH v₃ := by
              have hsub : ({c₁, c₃, c₄} : Finset (Fin 6)) ⊆ g.x.Hv.filter fun x => v₃ ∈ g.x.A x := fun x hx => by
                simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> exact mfr ⟨by first | exact hR_subH hc1R | exact hc3H | exact hc4H, by assumption⟩
              have hc3 : ({c₁, c₃, c₄} : Finset (Fin 6)).card = 3 := by
                have h13 : c₁ ≠ c₃ := fun h => hc3notR (h ▸ hc1R)
                have h14 : c₁ ≠ c₄ := fun h => hc4notR (h ▸ hc1R)
                rw [card_insert_of_notMem (by simp [h13, h14]), card_pair hc34]
              exact hc3.symm.trans_le (clc hsub)
            omega
          refine ⟨c₄, by simp, hv3not4, fun hv3S4 => ?_⟩
          have hnotSL : ∀ cL ∈ g.x.Lg, v₃ ∉ g.x.S cL := fun cL hcL hv3SL => by
            have hne : cL ≠ c₄ := fun h => by have := (mfp hcL).2; rw [h] at this; have := (mfp hc4H).2; omega
            have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v₃ ∈ g.x.S y).card :=
              (card_pair hne).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
            have := g.x.inS_card v₃; omega
          have hLuse : ∀ cL ∈ g.x.Lg, v₃ ∈ g.x.A cL := fun cL hcL =>
            g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) (hR2_b2 c₁ hc1_2).1 hv3A1 hv3b1
              (mfp hcL).2 (hnotSL cL hcL)
          have hdisj : Disjoint ({c₁, c₃} : Finset (Fin 6)) g.x.Lg := dlp fun y h1 h2 => by
            simp only [mem_insert, mem_singleton] at h1; have hLw := (mfp h2).2
            rcases h1 with hy | hy
            · rw [hy] at hLw; have := hR_heavy c₁ hc1R; omega
            · rw [hy] at hLw; have := (mfp hc3H).2; omega
          have hsub : ({c₁, c₃} : Finset (Fin 6)) ∪ g.x.Lg ⊆ univ.filter fun y => v₃ ∈ g.x.A y := union_subset
            (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
            (fun cL hcL => mfr ⟨mem_univ _, hLuse cL hcL⟩)
          have hle := clc hsub
          have hdeg := g.x.hAdeg v₃ (hB1P hv3B1); change (univ.filter fun y : Fin 6 => v₃ ∈ g.x.A y).card = g.x.need v₃ at hdeg
          rw [cuod hdisj, card_pair (fun h : c₁ = c₃ => hc3notR (h ▸ hc1R)), hL2, hdeg] at hle
          dsimp only [C6.need] at hle; split_ifs at hle <;> omega
        · by_cases h4A : v₃ ∈ g.x.A c₄
          · refine ⟨c₃, by simp, h3A, fun hv3S3 => ?_⟩
            have hnotSL : ∀ cL ∈ g.x.Lg, v₃ ∉ g.x.S cL := fun cL hcL hv3SL => by
              have hne : cL ≠ c₃ := fun h => by have := (mfp hcL).2; rw [h] at this; have := (mfp hc3H).2; omega
              have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v₃ ∈ g.x.S y).card :=
                (card_pair hne).symm.trans_le (clc fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              have := g.x.inS_card v₃; omega
            have hLuse : ∀ cL ∈ g.x.Lg, v₃ ∈ g.x.A cL := fun cL hcL =>
              g.x.stuck_uses_all_light g.hcA g.hcAv g.hfix (b := 2) (by omega) (hR2_b2 c₁ hc1_2).1 hv3A1 hv3b1
                (mfp hcL).2 (hnotSL cL hcL)
            have hdisj : Disjoint ({c₁, c₄} : Finset (Fin 6)) g.x.Lg := dlp fun y h1 h2 => by
              simp only [mem_insert, mem_singleton] at h1; have hLw := (mfp h2).2
              rcases h1 with hy | hy
              · rw [hy] at hLw; have := hR_heavy c₁ hc1R; omega
              · rw [hy] at hLw; have := (mfp hc4H).2; omega
            have hsub : ({c₁, c₄} : Finset (Fin 6)) ∪ g.x.Lg ⊆ univ.filter fun y => v₃ ∈ g.x.A y := union_subset
              (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              (fun cL hcL => mfr ⟨mem_univ _, hLuse cL hcL⟩)
            have hle := clc hsub
            have hdeg := g.x.hAdeg v₃ (hB1P hv3B1); change (univ.filter fun y : Fin 6 => v₃ ∈ g.x.A y).card = g.x.need v₃ at hdeg
            rw [cuod hdisj, card_pair (fun h : c₁ = c₄ => hc4notR (h ▸ hc1R)), hL2, hdeg] at hle
            dsimp only [C6.need] at hle; split_ifs at hle <;> omega
          ·
            by_cases h3S : v₃ ∉ g.x.S c₃
            · exact ⟨c₃, by simp, h3A, h3S⟩
            · push Not at h3S
              refine ⟨c₄, by simp, h4A, fun h4S => ?_⟩
              have h2 : 2 ≤ (univ.filter fun y : Fin 6 => v₃ ∈ g.x.S y).card :=
                (card_pair hc34).symm.trans_le (clc fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              have := g.x.inS_card v₃; omega
      obtain ⟨c', hc', hv3notA', hv3notS'⟩ := hex_free
      have hc'H' : c' ∈ g.x.Hv := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
      have hAc'1 : (g.x.A c').card = 1 := by simp only [mem_insert, mem_singleton] at hc'; rcases hc' with rfl | rfl <;> assumption
      have ⟨_, hwc'8, hcapc'4⟩ := hH2 c' hc'H'
      have havc'2 := g.x.avail_ge2_of_d2_ge9_w8 (hB1P hv3B1) (by omega) hwc'8 hv3notS'
      have hsw := g.swap_nat (hB1P hv3B1) hv3A1 (by omega) hv3notA' (by omega); omega
private lemma build_precover_n35_P4 :
    ∃ N0 : Fin 6 → Finset Block13,
      (∀ c, N0 c ⊆ g.x.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (B : ↑g.x.L3) (e : Block13), e ∈ N0 (g.x.c3 B) → Disjoint B.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v ∈ g.x.P, g.x.need v ≤ ((g.x.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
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
      · obtain ⟨v₀, hv₀eq⟩ := card_eq_one.mp hPR1
        exact base_match_one_vertex g.x.L g.x.hlin g.x.S R g.x.A v₀
          (fun c hcR v hvA => hv₀eq ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
          (fun c _ hvA => g.x.not_mem_S_of_mem_A hvA)
          (fun c _ hvA => g.x.hAval c v₀ hvA)
          (g.pr1_ok_10 hstuck hv₀eq)
      · by_cases hPR2 : (g.x.PR R).card = 2
        · obtain ⟨v₁, v₂, hv12, hv12eq⟩ := card_eq_two.mp hPR2
          exact base_match_two_vertices_R1 g.x.L g.x.S R g.x.A
            (fun c _ v hvA => g.x.not_mem_S_of_mem_A hvA)
            (g.pr2_gen_ok_10 hRne hstuck hv12 hv12eq)
        · exfalso
          have hPR_pos : 1 ≤ (g.x.PR R).card := by
            obtain ⟨c, hcR⟩ := hRne
            obtain ⟨v, hvA⟩ := g.x.A_nonempty_of_stuck hcR (hstuck c hcR)
            exact card_pos.mpr ⟨v, mem_biUnion.mpr ⟨c, hcR, hvA⟩⟩
          have hPR3 : 3 ≤ (g.x.PR R).card := by omega
          have ⟨hL2, hL4⟩ := g.Light_bounds
          by_cases h4 : g.x.Lg.card = 4
          · obtain ⟨_, _, _, h2⟩ := g.R_Light4_char hRne hstuck h4; omega
          · by_cases h3 : g.x.Lg.card = 3
            · exact g.pr3_contra_L3_10 hstuck hPR3 h3
            · exact g.pr3_contra_L2_10 hstuck hPR3 (by omega)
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
        dlp fun c h1 h2 => (mem_sdiff.mp (mfp h2).1).2 (mfp h1).1
      have hunion : (R.filter fun c => v ∈ g.x.A c) ∪ ((univ \ R).filter fun c => v ∈ g.x.A c) =
          univ.filter fun c : Fin 6 => v ∈ g.x.A c := by
        ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hcR : c ∈ R <;> tauto
      rw [hcard_img, ← cuod hdisj, hunion, g.x.hAdeg v hvP]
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
        dlp fun c h1 h2 => by
          obtain ⟨t', _, rfl⟩ := mem_image.mp (mfp h2).1
          exact hcols_out t' (mfp h1).1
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
      rw [hunion, cuod hdisj, ← himg, card_image_of_injective _ hcols_inj]
    let score : Fin 13 → ℕ := fun v => g.x.av v (cols t) - prev v
    have hcnt : ∀ b : ℕ, ((g.x.A (cols t)).filter fun v => score v ≤ b).card ≤ b := fun b => by
      have heq : (g.x.A (cols t)).filter (fun v => score v ≤ b) =
          (g.x.A (cols t)).filter fun v => g.x.av v (cols t) < (U.filter fun c' => c' ≠ cols t ∧ v ∈ g.x.A c').card + (b + 1) := by
        ext v; simp only [mem_filter, score, hprev_eq v]; exact and_congr_right fun _ => by omega
      rw [heq]; exact hpeel t b
    obtain ⟨r, f, hfinj, hfimg, hsc⟩ := exists_staircase_enum (g.x.A (cols t)) score hcnt
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hi := hsc i; dsimp only [score, prev, C6.av] at hi; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_from_base g.x.L g.x.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
      g.x.A hNb_cov cols hcols_inj hcols_out needP hneedP hstair
  refine ⟨N0, hN0_sub, hN0_match, fun B e he => ?_, hN0_pdisj, fun v hvP => by
    have := hN0_cov v; dsimp only [needP] at this; rw [if_pos hvP] at this; exact this⟩
  have hsub : B.1 ⊆ g.x.S (g.x.c3 B) := by
    rw [g.x.hS_def (g.x.c3 B)]
    exact subset_biUnion_of_mem (u := fun X : ↑g.x.L3 => X.1) (mfr ⟨mem_attach _ _, rfl⟩)
  exact (hN0_disjS (g.x.c3 B) e he).symm.mono_left hsub
end G6
end C6
end E19N45K6Mid
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3eq10 hLlo hLhi hW12 hb4 hn4 hno3 h6 hP4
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
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, _, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3⟩ :=
    E19N45K6Mid.exists_w2min_col6_56 L hb4 hn4 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega) hno3 h6
  dsimp only at hw_sort hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw_le13 hw2_inter hlight_one hm_le3_of_w3
  let S := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1
  let a := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 4).card
  let b := fun c : Fin 6 => (L3.attach.filter fun A => c3 A = c ∧ A.1.card = 3).card
  let w := fun c : Fin 6 => (S c).card
  have hn3_5 : (L.filter fun x => x.card = 3).card = 5 := by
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
    change L4.card = 5 at hn4; change L3_3.card = 5; omega
  have hsum_b5 : ∑ c : Fin 6, b c = 5 := by
    change ∑ c : Fin 6, b c = (L.filter fun x => x.card = 3).card at hsum_b; rw [hsum_b, hn3_5]
  by_cases hPne : P.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hPne
    refine extremal_close_of_precover L hsize hlin hcov hb4 hMcore (by omega) c3 hc3 (fun _ => ∅)
      (fun _ => empty_subset _) (fun _ _ h => absurd h (notMem_empty _))
      (fun _ _ h => absurd h (notMem_empty _)) (fun _ _ _ => disjoint_empty_left _)
      P 0 (fun v hv => absurd (hPne ▸ hv) (notMem_empty _))
      (fun v hv _ => absurd (hPne ▸ hv) (notMem_empty _)) hstar_w (hno_over_gen (fun _ => ∅) c3)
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
  let ctx : E19N45K6Mid.C6 :=
    { L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov, hb4 := hb4,
      hn4 := hn4, hW12 := hW12, hL3_eq10 := hL3eq10, hno3 := hno3,
      c3 := c3, hc3 := hc3, S := S, hS_def := fun _ => rfl, a := a, b := b, w := w,
      ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
      hw_sort := hw_sort, hw_eq := hw_eq, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b5,
      hw_ge3 := hw_ge3, hw_le13 := hw_le13, hw2_inter := hw2_inter, hlight_one := hlight_one,
      hm_le3_of_w3 := hm_le3_of_w3, s := s, hsP := hsP, hs00 := hs00, hP4 := hP4,
      A := A, cA := 20, cAv := 21, fix_mask := ∅,
      hAsub := hAsub, hAval := hAval, hAdeg := hAdeg, hAcap := hAcap,
      hswap := fun v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hroom => (hswap v hvP c₁ c₂ hne h1 h2 hv1 hav2 hv2 hroom).1 }
  let g : E19N45K6Mid.C6.G6 :=
    { x := ctx, hcA := rfl, hcAv := rfl, hfix := rfl, hsmax := hsmax }
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ := g.build_precover_n35_P4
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
