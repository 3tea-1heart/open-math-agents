import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1` (`n = 13`, `n_4 = 5`, `|L_3| = 10`, `|P| = 5`, `3 ≤ |Light|`)

Proves `H1` under the `∑ w_c^2`-minimal coloring split of `N45.H1.R1.H2.R1.H1.R1.H1.R1.H2`.
We sort the given `∑ w_c^2`-minimal proper 6-coloring of `L_3`, build an adaptive `Phi`-minimal schedule
with `(cA, cAv) = (if w 5 = 3 then 20 else 22, 21)`, peel to a stuck core `R`, close `R` via Hall base matching,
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
private lemma card_le_card_erase_add_one {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · rw [ceom h]; have := card_pos.mpr ⟨a, h⟩; omega
  · rw [erase_eq_of_notMem h]; omega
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
      obtain ⟨he₀Lv, he₀disj⟩ := mfp he₀
      obtain ⟨he₀L, he₀2, hve₀⟩ := mfp he₀Lv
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
  ·
    let R1 := R.filter fun c => v₁ ∈ A_all c
    let R2 := R.filter fun c => v₂ ∈ A_all c
    have hav_N2 : ∀ c ∈ R, ∀ v ∈ A_all c, 2 ≤ (N2 v \ S c).card := fun c hc v hv => by
      rw [card_N2_sdiff_eq_avail L hlin v (S c) (hnotS c hc v hv)]; exact hav2 c hc v hv
    by_cases hedge : ({v₁, v₂} : Block13) ∈ L
    ·
      have hedge2 : ({v₁, v₂} : Block13).card = 2 := card_pair hv12
      have hv1_N2_v2 : v₁ ∈ N2 v₂ := mem_biUnion.mpr ⟨{v₁, v₂},
        mfr ⟨hedge, hedge2, mem_insert_of_mem (mem_singleton_self v₂)⟩,
        mem_erase.mpr ⟨hv12, mem_insert_self v₁ {v₂}⟩⟩
      by_cases hsh : (R1 ∩ R2).Nonempty
      ·
        obtain ⟨c₀, hc₀sh, hc₀min⟩ := exists_min_image (R1 ∩ R2) (fun c => (N2 v₂ \ S c).card) hsh
        have hc₀R1 : c₀ ∈ R1 := (mem_inter.mp hc₀sh).1
        have hc₀R2 : c₀ ∈ R2 := (mem_inter.mp hc₀sh).2
        have hc₀R : c₀ ∈ R := (mfp hc₀R1).1
        have hv1c₀ : v₁ ∈ A_all c₀ := (mfp hc₀R1).2
        have hv2c₀ : v₂ ∈ A_all c₀ := (mfp hc₀R2).2
        let R1' := R1.erase c₀
        let R2' := R2.erase c₀
        have hsh_ge3 : ∀ c ∈ R1', c ∈ R2' → 3 ≤ (N2 v₂ \ S c).card := by
          intro c hc1' hc2'
          have hne : c ≠ c₀ := (mem_erase.mp hc1').1
          have hcR1 : c ∈ R1 := (mem_erase.mp hc1').2
          have hcR2 : c ∈ R2 := (mem_erase.mp hc2').2
          have hcR : c ∈ R := (mfp hcR1).1
          have hv1c : v₁ ∈ A_all c := (mfp hcR1).2
          have hv2c : v₂ ∈ A_all c := (mfp hcR2).2
          have hv1_inter : v₁ ∈ (N2 v₂ \ S c₀) ∩ (N2 v₂ \ S c) :=
            mem_inter.mpr ⟨mem_sdiff.mpr ⟨hv1_N2_v2, hnotS c₀ hc₀R v₁ hv1c₀⟩,
              mem_sdiff.mpr ⟨hv1_N2_v2, hnotS c hcR v₁ hv1c⟩⟩
          have hinter_pos : 1 ≤ ((N2 v₂ \ S c₀) ∩ (N2 v₂ \ S c)).card := card_pos.mpr ⟨v₁, hv1_inter⟩
          have hsum := card_union_add_card_inter (N2 v₂ \ S c₀) (N2 v₂ \ S c)
          have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₀ hc₀R c hcR hne.symm hv2c₀ hv2c
          have hR2_ge2 : 2 ≤ R2.card := by
            have hsub2 : ({c₀, c} : Finset (Fin k)) ⊆ R2 := fun x hx => by
              rcases mem_insert.mp hx with rfl | hx'; exact hc₀R2; rw [mem_singleton.mp hx']; exact hcR2
            have := clc hsub2; rw [card_pair hne.symm] at this; exact this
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
            have h2 := hav_N2 c.1 (mfp hcR1).1 v₁ (mfp hcR1).2
            have hpred := card_le_card_erase_add_one (N2 v₁ \ S c.1) (v₂)
            change 1 ≤ ((N2 v₁ \ S c.1).erase v₂).card; omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R1'.card :=
              (clc (subset_univ T)).trans (by simp)
            have hR1'card : R1'.card + 1 = R1.card := by
              have h1 := ceom hc₀R1; have h2 := card_pos.mpr ⟨c₀, hc₀R1⟩; change (R1.erase c₀).card + 1 = R1.card; omega
            have hc1R1 := (mem_erase.mp c₁.2).2; have hc2R1 := (mem_erase.mp c₂.2).2
            have hu_ge := hpair v₁ (mem_insert_self v₁ {v₂}) c₁.1 (mfp hc1R1).1
              c₂.1 (mfp hc2R1).1 (fun h => hne (Subtype.ext h))
              (mfp hc1R1).2 (mfp hc2R1).2
            have hsubU : ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).erase v₂ ⊆ T.biUnion X1 := by
              intro u hu
              obtain ⟨huv2, huU⟩ := mem_erase.mp hu
              rcases mem_union.mp huU with h | h
              · exact mem_biUnion.mpr ⟨c₁, hc1T, mem_erase.mpr ⟨huv2, h⟩⟩
              · exact mem_biUnion.mpr ⟨c₂, hc2T, mem_erase.mpr ⟨huv2, h⟩⟩
            have hcard_er := card_le_card_erase_add_one ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)) (v₂)
            have hle := clc hsubU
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
              have h2 := hav_N2 c.1 (mfp hcR2).1 v₂ (mfp hcR2).2
              have h1e := card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁)
              omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R2'.card :=
              (clc (subset_univ T)).trans (by simp)
            have hR2'card : R2'.card + 1 = R2.card := by
              have h1 := ceom hc₀R2; have h2 := card_pos.mpr ⟨c₀, hc₀R2⟩; change (R2.erase c₀).card + 1 = R2.card; omega
            have hc1R2 := (mem_erase.mp c₁.2).2; have hc2R2 := (mem_erase.mp c₂.2).2
            have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₁.1 (mfp hc1R2).1
              c₂.1 (mfp hc2R2).1 (fun h => hne (Subtype.ext h))
              (mfp hc1R2).2 (mfp hc2R2).2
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
            have hsdiff := csaci ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) bad
            have hinter := clc (inter_subset_right (s₁ := (N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) (s₂ := bad))
            have hle := clc hsubU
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
          have hv1not := hnotS c.1 (mfp hcR1).1 v₁ (mfp hcR1).2
          refine ⟨hne2, hne1, hL, h2, dlp fun x hx hxS => ?_⟩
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
          have hv2not := hnotS c.1 (mfp hcR2).1 v₂ (mfp hcR2).2
          refine ⟨hne1.1, hne2, hL, h2, dlp fun x hx hxS => ?_, hne1.2.2⟩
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
          · rw [mem_singleton.mp he]; exact mfr ⟨hedge, hedge2⟩
          · rcases mem_union.mp he with h1 | h2
            · dsimp only [E1] at h1; split_ifs at h1 with hc1
              · rw [mem_singleton.mp h1]; exact mfr ⟨(hf1_props ⟨c, hc1⟩).2.2.1, (hf1_props ⟨c, hc1⟩).2.2.2.1⟩
              · exact absurd h1 (notMem_empty e)
            · dsimp only [E2] at h2; split_ifs at h2 with hc2
              · rw [mem_singleton.mp h2]; exact mfr ⟨(hf2_props ⟨c, hc2⟩).2.2.1, (hf2_props ⟨c, hc2⟩).2.2.2.1⟩
              · exact absurd h2 (notMem_empty e)
        · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with hc
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
          · have hpair_disj : ∀ (hc1 : c ∈ R1') (hc2 : c ∈ R2'),
                Disjoint ({v₁, f1 ⟨c, hc1⟩} : Block13) ({v₂, f2 ⟨c, hc2⟩} : Block13) := fun hc1 hc2 =>
              dlp fun x hx1 hx2 => by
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
            exact dlp fun x hx hxS => by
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
          refine dlp fun e h1 h2 => ?_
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
          have h1 : c ∉ R1' := fun h => hcR (mfp (mem_erase.mp h).2).1
          have h2 : c ∉ R2' := fun h => hcR (mfp (mem_erase.mp h).2).1
          simp [N_base, E1, E2, hne, h1, h2]
        · intro c hcR v hvA
          by_cases hcc : c = c₀
          · subst hcc
            refine ⟨{v₁, v₂}, by simp [N_base], hsub c hcR hvA⟩
          · rcases mem_insert.mp (hsub c hcR hvA) with rfl | hv2'
            · have hc1 : c ∈ R1' := mem_erase.mpr ⟨hcc, mfr ⟨hcR, hvA⟩⟩
              refine ⟨{v, f1 ⟨c, hc1⟩}, ?_, mem_insert_self _ _⟩
              simp [N_base, E1, hcc, hc1]
            · rw [mem_singleton.mp hv2'] at hvA ⊢
              have hc2 : c ∈ R2' := mem_erase.mpr ⟨hcc, mfr ⟨hcR, hvA⟩⟩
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
            have h2 := hav_N2 c.1 (mfp c.2).1 v₁ (mfp c.2).2
            have := card_le_card_erase_add_one (N2 v₁ \ S c.1) (v₂)
            change 1 ≤ ((N2 v₁ \ S c.1).erase v₂).card; omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R1.card := (clc (subset_univ T)).trans (by simp)
            have hu_ge := hpair v₁ (mem_insert_self v₁ {v₂}) c₁.1 (mfp c₁.2).1
              c₂.1 (mfp c₂.2).1 (fun h => hne (Subtype.ext h))
              (mfp c₁.2).2 (mfp c₂.2).2
            have hsubU : ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).erase v₂ ⊆ T.biUnion X1 := fun u hu => by
              obtain ⟨huv2, huU⟩ := mem_erase.mp hu
              rcases mem_union.mp huU with h | h
              · exact mem_biUnion.mpr ⟨c₁, hc1T, mem_erase.mpr ⟨huv2, h⟩⟩
              · exact mem_biUnion.mpr ⟨c₂, hc2T, mem_erase.mpr ⟨huv2, h⟩⟩
            have := card_le_card_erase_add_one ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)) (v₂)
            have := clc hsubU
            change R1.card + 2 ≤ ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card at hu_ge; omega
        have hhall2 : ∀ T : Finset ↑R2, T.card ≤ (T.biUnion Y2).card := by
          intro T
          by_cases h0 : T.card = 0; · omega
          by_cases h1 : T.card = 1
          · obtain ⟨c, rfl⟩ := card_eq_one.mp h1; rw [singleton_biUnion, card_singleton]
            have h2 := hav_N2 c.1 (mfp c.2).1 v₂ (mfp c.2).2
            have := card_le_card_erase_add_one (N2 v₂ \ S c.1) (v₁)
            change 1 ≤ ((N2 v₂ \ S c.1).erase v₁).card; omega
          · have hge2 : 2 ≤ T.card := by omega
            obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
            obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
            have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
            have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
            have hTle : T.card ≤ R2.card := (clc (subset_univ T)).trans (by simp)
            have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₁.1 (mfp c₁.2).1
              c₂.1 (mfp c₂.2).1 (fun h => hne (Subtype.ext h))
              (mfp c₁.2).2 (mfp c₂.2).2
            have hsubU : ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).erase v₁ ⊆ T.biUnion Y2 := fun u hu => by
              obtain ⟨huv1, huU⟩ := mem_erase.mp hu
              rcases mem_union.mp huU with h | h
              · exact mem_biUnion.mpr ⟨c₁, hc1T, mem_erase.mpr ⟨huv1, h⟩⟩
              · exact mem_biUnion.mpr ⟨c₂, hc2T, mem_erase.mpr ⟨huv1, h⟩⟩
            have := card_le_card_erase_add_one ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) (v₁)
            have := clc hsubU; change R2.card + 2 ≤ ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).card at hu_ge; omega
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
            exact mfr ⟨hL, h2e⟩
          · rw [mem_singleton.mp he]
            obtain ⟨hL, h2e, _⟩ := edge_of_N2 L hlin (mem_sdiff.mp (mem_erase.mp (hf2mem ⟨c, h2⟩)).2).1
            exact mfr ⟨hL, h2e⟩
          · exact absurd he (notMem_empty e)
        · intro c e₁ h1 e₂ h2 hne; dsimp only [N_base] at h1 h2; split_ifs at h1 h2 with k1 k2
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
          · exact absurd ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm) hne
          · exact absurd h1 (notMem_empty e₁)
        · intro c e he; dsimp only [N_base] at he; split_ifs at he with h1 h2
          · rw [mem_singleton.mp he]
            have hsd := mem_sdiff.mp (mem_erase.mp (hf1mem ⟨c, h1⟩)).2
            have hvnot := hnotS c (mfp h1).1 v₁ (mfp h1).2
            exact dlp fun x hx hxS => by
              rcases mem_insert.mp hx with rfl | hx'; exact hvnot hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
          · rw [mem_singleton.mp he]
            have hsd := mem_sdiff.mp (mem_erase.mp (hf2mem ⟨c, h2⟩)).2
            have hvnot := hnotS c (mfp h2).1 v₂ (mfp h2).2
            exact dlp fun x hx hxS => by
              rcases mem_insert.mp hx with rfl | hx'; exact hvnot hxS; exact hsd.2 (mem_singleton.mp hx' ▸ hxS)
          · exact absurd he (notMem_empty e)
        · intro c₁ c₂ hne; refine dlp fun e h1 h2 => ?_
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
          have h1 : c ∉ R1 := fun h => hcR (mfp h).1
          have h2 : c ∉ R2 := fun h => hcR (mfp h).1
          simp [N_base, h1, h2]
        · intro c hcR v hvA
          rcases mem_insert.mp (hsub c hcR hvA) with rfl | hv2'
          · have h1 : c ∈ R1 := mfr ⟨hcR, hvA⟩
            exact ⟨{v, f1 ⟨c, h1⟩}, by simp [N_base, h1], mem_insert_self _ _⟩
          · rw [mem_singleton.mp hv2'] at hvA ⊢
            have h2 : c ∈ R2 := mfr ⟨hcR, hvA⟩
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
          have := hav_N2 c.1 (mfp c.2).1 v₁ (mfp c.2).2; change 1 ≤ (N2 v₁ \ S c.1).card; omega
        · have hge2 : 2 ≤ T.card := by omega
          obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
          obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
          have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
          have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hTle : T.card ≤ R1.card := (clc (subset_univ T)).trans (by simp)
          have hu_ge := hpair v₁ (mem_insert_self v₁ {v₂}) c₁.1 (mfp c₁.2).1
            c₂.1 (mfp c₂.2).1 (fun h => hne (Subtype.ext h))
            (mfp c₁.2).2 (mfp c₂.2).2
          have hsubU : X1 c₁ ∪ X1 c₂ ⊆ T.biUnion X1 :=
            union_subset (subset_biUnion_of_mem X1 hc1T) (subset_biUnion_of_mem X1 hc2T)
          have hle : ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card ≤ (T.biUnion X1).card := clc hsubU
          change R1.card + 2 ≤ ((N2 v₁ \ S c₁.1) ∪ (N2 v₁ \ S c₂.1)).card at hu_ge; omega
      obtain ⟨f1, hf1inj, hf1mem⟩ := (all_card_le_biUnion_card_iff_exists_injective X1).mp hhall1
      let Y2 : ↑R2 → Finset (Fin 13) := fun c =>
        if h : c.1 ∈ R1 then (N2 v₂ \ S c.1).erase (f1 ⟨c.1, h⟩) else N2 v₂ \ S c.1
      have hhall2 : ∀ T : Finset ↑R2, T.card ≤ (T.biUnion Y2).card := by
        intro T
        by_cases h0 : T.card = 0; · omega
        by_cases h1 : T.card = 1
        · obtain ⟨c, rfl⟩ := card_eq_one.mp h1; rw [singleton_biUnion, card_singleton]
          have h2 := hav_N2 c.1 (mfp c.2).1 v₂ (mfp c.2).2
          dsimp only [Y2]; split_ifs with hc1
          · have := card_le_card_erase_add_one (N2 v₂ \ S c.1) (f1 ⟨c.1, hc1⟩); omega
          · omega
        · have hge2 : 2 ≤ T.card := by omega
          obtain ⟨s2, hs2sub, hs2card⟩ := exists_subset_card_eq hge2
          obtain ⟨c₁, c₂, hne, hs2eq⟩ := card_eq_two.mp hs2card
          have hc1T := hs2sub (hs2eq ▸ mem_insert_self _ _)
          have hc2T := hs2sub (hs2eq ▸ mem_insert_of_mem (mem_singleton_self _))
          have hTle : T.card ≤ R2.card := (clc (subset_univ T)).trans (by simp)
          have hu_ge := hpair v₂ (mem_insert_of_mem (mem_singleton_self v₂)) c₁.1 (mfp c₁.2).1
            c₂.1 (mfp c₂.2).1 (fun h => hne (Subtype.ext h))
            (mfp c₁.2).2 (mfp c₂.2).2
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
          have hsdiff := csaci ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) bad
          have hinter := clc (inter_subset_right (s₁ := (N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)) (s₂ := bad))
          have hle := clc hsubU; change R2.card + 2 ≤ ((N2 v₂ \ S c₁.1) ∪ (N2 v₂ \ S c₂.1)).card at hu_ge; omega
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
        have hv1not := hnotS c.1 (mfp c.2).1 v₁ (mfp c.2).2
        refine ⟨hne2, hne1, hL, h2, dlp fun x hx hxS => ?_⟩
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
        have hv2not := hnotS c.1 (mfp c.2).1 v₂ (mfp c.2).2
        refine ⟨hne1, hne2, hL, h2, dlp fun x hx hxS => ?_, hcore.2⟩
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
          · rw [mem_singleton.mp h1]; exact mfr ⟨(hf1_p ⟨c, hc1⟩).2.2.1, (hf1_p ⟨c, hc1⟩).2.2.2.1⟩
          · exact absurd h1 (notMem_empty e)
        · dsimp only [E2] at h2; split_ifs at h2 with hc2
          · rw [mem_singleton.mp h2]; exact mfr ⟨(hf2_p ⟨c, hc2⟩).2.2.1, (hf2_p ⟨c, hc2⟩).2.2.2.1⟩
          · exact absurd h2 (notMem_empty e)
      · intro c e₁ h1 e₂ h2 hne
        have hpd : ∀ (hc1 : c ∈ R1) (hc2 : c ∈ R2),
            Disjoint ({v₁, f1 ⟨c, hc1⟩} : Block13) ({v₂, f2 ⟨c, hc2⟩} : Block13) := fun hc1 hc2 =>
          dlp fun x hx1 hx2 => by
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
      · intro c₁ c₂ hne; refine dlp fun e h1 h2 => ?_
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
        have h1 : c ∉ R1 := fun h => hcR (mfp h).1
        have h2 : c ∉ R2 := fun h => hcR (mfp h).1
        simp [N_base, E1, E2, h1, h2]
      · intro c hcR v hvA
        rcases mem_insert.mp (hsub c hcR hvA) with rfl | hv2'
        · have h1 : c ∈ R1 := mfr ⟨hcR, hvA⟩
          exact ⟨{v, f1 ⟨c, h1⟩}, by simp [N_base, E1, h1], mem_insert_self _ _⟩
        · rw [mem_singleton.mp hv2'] at hvA ⊢
          have h2 : c ∈ R2 := mfr ⟨hcR, hvA⟩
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
       (univ.filter fun c : Fin 6 => ((L3.attach.filter fun A => c0 A = c).biUnion fun A => A.1).card ≤ 4).card) ∧
      (∀ c0_i : Fin 6, ∃ c : Fin 6, w c = ((L3.attach.filter fun A => c0 A = c0_i).biUnion fun A => A.1).card) ∧
      (∀ c : Fin 6, ∃ c0_i : Fin 6, w c = ((L3.attach.filter fun A => c0 A = c0_i).biUnion fun A => A.1).card) := by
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
    have hd : Disjoint L4 L3_3 := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    rw [hu, cuod hd]; change L4.card + n3 = 5 + n3; change L4.card = 5 at hn4; omega
  have hn3_rng : 5 ≤ n3 ∧ n3 ≤ 6 := by
    change 10 ≤ L3.card at hL3_lo; change L3.card ≤ 11 at hL3_hi; omega
  let Sfn : (↑L3 → Fin 6) → Fin 6 → Block13 := fun col c =>
    (L3.attach.filter fun A => col A = c).biUnion fun A => A.1
  let Valid : Finset (↑L3 → Fin 6) :=
    univ.filter fun col => ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → col A ≠ col B
  have hc0min : ∀ col ∈ Valid, ∑ c : Fin 6, (Sfn c0 c).card ^ 2 ≤ ∑ c : Fin 6, (Sfn col c).card ^ 2 :=
    fun col hcol => hc0min_in col (mfp hcol).2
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
  have hLcard_eq : (univ.filter fun c : Fin 6 => w c ≤ 4).card =
      (univ.filter fun c : Fin 6 => (Sfn c0 c).card ≤ 4).card := by
    have himg : (univ.filter fun c : Fin 6 => w c ≤ 4).image perm = univ.filter fun c : Fin 6 => (Sfn c0 c).card ≤ 4 := by
      ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; change (Sfn c3 x).card ≤ 4 at hx; rwa [← hSfn_eq x]
      · intro hc; refine ⟨perm.symm c, ?_, perm.apply_symm_apply c⟩
        change (Sfn c3 (perm.symm c)).card ≤ 4; rw [hSfn_eq, perm.apply_symm_apply]; exact hc
    rw [← himg, card_image_of_injective _ perm.injective]
  have hw_from_c0 : ∀ c0_i : Fin 6, ∃ c : Fin 6, w c = (Sfn c0 c0_i).card := fun c0_i =>
    ⟨perm.symm c0_i, by change (Sfn c3 (perm.symm c0_i)).card = _; rw [hSfn_eq, perm.apply_symm_apply]⟩
  have hw_to_c0 : ∀ c : Fin 6, ∃ c0_i : Fin 6, w c = (Sfn c0 c0_i).card := fun c =>
    ⟨perm c, by change (Sfn c3 c).card = _; rw [hSfn_eq]⟩
  exact ⟨c3, hc3, hw_mono, hw_eq, ha_le2, hsum_a, hsum_b, hn3_rng, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, hLcard_eq, hw_from_c0, hw_to_c0⟩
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
      exact hc3 A B hne ⟨u, mem_inter.mpr ⟨huA, huB⟩⟩ ((mfp hA).2.trans (mfp hB).2.symm)
    exact hdisj.mono inter_subset_left inter_subset_left
  have hmeet : ∀ A ∈ FH, (A.1 ∩ S cL).Nonempty := fun A hA =>
    hw2_inter cH cL A (mfp hA).2 (by have := hb4 A.1 (mem_L3_filter hL3_def A).1; omega)
  have hsub : FH.biUnion (fun A => A.1 ∩ S cL) ⊆ S cH ∩ S cL := biUnion_subset.mpr fun A hA u hu =>
    mem_inter.mpr ⟨by rw [hS_def cH]; exact mem_biUnion.mpr ⟨A, hA, (mem_inter.mp hu).1⟩, (mem_inter.mp hu).2⟩
  have hge : (S cL).card ≤ (S cH ∩ S cL).card := by
    calc (S cL).card ≤ FH.card := hcard_le
      _ = ∑ _A ∈ FH, 1 := by simp
      _ ≤ ∑ A ∈ FH, (A.1 ∩ S cL).card := sum_le_sum fun A hA => card_pos.mpr (hmeet A hA)
      _ = (FH.biUnion fun A => A.1 ∩ S cL).card := (card_biUnion hpw).symm
      _ ≤ (S cH ∩ S cL).card := clc hsub
  have heq : S cH ∩ S cL = S cL := eoscl inter_subset_right hge
  exact heq ▸ inter_subset_left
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
private structure C5 where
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
  hsmax : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ (L.filter fun e => e.card = 2 ∧ s ∈ e).card
  hP5 : (univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card).card = 5
  A : Fin 6 → Block13
  cA : ℕ
  cAv : ℕ
  hcA : cA = if w 5 = 3 then 20 else 22
  hcAv : cAv = 21
  hAsub : ∀ c, A c ⊆ univ.filter fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  hAval : ∀ c, ∀ v ∈ A c, 1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card
  hAdeg : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    (univ.filter fun c : Fin 6 => v ∈ A c).card =
      if v = s then (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 7
      else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - 6
  hAcap : ∀ c, (A c).card ≤ 2 * ((13 - w c) / 2)
  hswap : ∀ v ∈ univ.filter (fun v : Fin 13 => 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card),
    ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ →
    v ∈ A c₁ →
    1 ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card →
    v ∉ A c₂ →
    (A c₂).card + 1 ≤ 2 * ((13 - w c₂) / 2) →
    cA * ((A c₁).card : ℤ) - cA * ((A c₂).card + 1 : ℤ) ≤
      cAv * ((((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₁)).card : ℤ) -
             (((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c₂)).card : ℤ))
namespace C5
variable (q : C5)
private abbrev d2 (v : Fin 13) : ℕ := (q.L.filter fun e => e.card = 2 ∧ v ∈ e).card
private abbrev d3 (v : Fin 13) : ℕ := (q.L.filter fun b => b.card = 3 ∧ v ∈ b).card
private abbrev d4 (v : Fin 13) : ℕ := (q.L.filter fun b => b.card = 4 ∧ v ∈ b).card
private abbrev P : Block13 := univ.filter fun v : Fin 13 => 8 ≤ q.d2 v
private abbrev P9 : Block13 := q.P.filter fun v => q.d2 v = 9
private abbrev P8 : Block13 := q.P.filter fun v => q.d2 v = 8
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
private lemma light_heavy_card : q.Lg.card + q.Hv.card = 6 := by
  have hu : q.Lg ∪ q.Hv = univ := by
    ext c; simp only [Lg, Hv, mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 c; omega
  have hd : Disjoint q.Lg q.Hv := dlp fun c h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  rw [← cuod hd, hu, card_univ, Fintype.card_fin]
private lemma sum_m_Heavy : (∑ c ∈ q.Hv, q.m c) + q.Lg.card = 10 := by
  have hd : Disjoint q.Hv q.Lg := dlp fun c h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  have hu : q.Hv ∪ q.Lg = univ := by
    ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    have := q.w_ne5 c; omega
  have hL : ∑ c ∈ q.Lg, q.m c = q.Lg.card := by
    calc _ = ∑ _c ∈ q.Lg, 1 := sum_congr rfl fun c hc => (q.m_eq1_iff c).mpr (mfp hc).2
      _ = _ := by simp
  have hsm := q.sum_m
  rw [← hu, sum_union hd, hL] at hsm; exact hsm
private lemma Light_bounds : 2 ≤ q.Lg.card ∧ q.Lg.card ≤ 4 := by
  have hlh := q.light_heavy_card
  have hsmH := q.sum_m_Heavy
  have h2 : 2 ≤ q.Lg.card := by
    by_contra hlt
    have hH5 : 5 ≤ q.Hv.card := by omega
    have s1 : 2 * q.Hv.card ≤ ∑ c ∈ q.Hv, q.m c :=
      calc 2 * q.Hv.card = ∑ _c ∈ q.Hv, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => (q.m_ge2_iff c).mpr (mfp hc).2
    omega
  have h4 : q.Lg.card ≤ 4 := by
    by_contra hgt
    have hH1 : q.Hv.card ≤ 1 := by omega
    have hswL : ∑ c ∈ q.Lg, q.w c ≤ 4 * q.Lg.card :=
      calc _ ≤ ∑ _c ∈ q.Lg, 4 := sum_le_sum fun c hc => (mfp hc).2
        _ = 4 * q.Lg.card := by simp [mul_comm]
    have hswH : ∑ c ∈ q.Hv, q.w c ≤ 13 * q.Hv.card :=
      calc _ ≤ ∑ _c ∈ q.Hv, 13 := sum_le_sum fun c _ => q.hw_le13 c
        _ = 13 * q.Hv.card := by simp [mul_comm]
    have hd : Disjoint q.Hv q.Lg := dlp fun c h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    have hu : q.Hv ∪ q.Lg = univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 c; omega
    have hsw := q.sum_w; rw [← hu, sum_union hd] at hsw; omega
  exact ⟨h2, h4⟩
private lemma w5_eq3_or_4 : q.w 5 = 3 ∨ q.w 5 = 4 := by
  have hL2 := q.Light_bounds.1
  have hw4 : q.w 5 ≤ 4 := by
    obtain ⟨c, hcL⟩ := card_pos.mp (by omega : 0 < q.Lg.card)
    exact (q.hw_sort c 5 (by omega)).trans (mfp hcL).2
  have hw3 := q.hw_ge3 5; omega
private lemma cA_cases : (q.w 5 = 3 ∧ q.cA = 20) ∨ (q.w 5 = 4 ∧ q.cA = 22) := by
  rcases q.w5_eq3_or_4 with h3 | h4
  · left; exact ⟨h3, by rw [q.hcA, if_pos h3]⟩
  · right; exact ⟨h4, by rw [q.hcA, if_neg (by omega)]⟩
private lemma P_bounds :
    (univ.filter fun v : Fin 13 => q.d4 v = 0 ∧ q.d3 v = 0).card ≤ 1 ∧
    3 * (univ.filter fun v : Fin 13 => q.d4 v = 0).card +
      (univ.filter fun v : Fin 13 => q.d4 v = 1).card ≤ 9 ∧
    (∀ v ∈ q.P, (q.d4 v = 0 ∧ q.d3 v = 0 ∧ q.d2 v = 12) ∨
                  (q.d4 v = 0 ∧ q.d3 v = 1 ∧ q.d2 v = 10) ∨
                  (q.d4 v = 1 ∧ q.d3 v = 0 ∧ q.d2 v = 9) ∨
                  (q.d4 v = 0 ∧ q.d3 v = 2 ∧ q.d2 v = 8)) ∧
    2 * (∑ v ∈ q.P, q.d2 v) + 30 ≤ q.P.card * (q.P.card - 1) + 96 := by
  have h := P_counting_bounds_56 q.L q.hsize q.hlin q.hcov q.hb4 q.hn4
    (q.hL3_def ▸ q.hW12) (by rw [← q.hL3_def, q.hL3_eq10]) (by rw [← q.hL3_def, q.hL3_eq10]; omega)
  dsimp only at h
  have hn5 := q.n3_eq5
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have hp := h.2.2.2.2.1; rw [hn5] at hp; exact hp
private lemma P5_facts :
    (∀ v ∈ q.P, q.d2 v = 8 ∨ q.d2 v = 9) ∧
    q.P9.card = 3 ∧
    q.P8.card = 2 ∧
    q.d2 q.s = 9 ∧
    ∑ v ∈ q.P, q.need v = 12 := by
  have hb := q.P_bounds
  let P0 := q.P.filter fun v => q.d4 v = 0
  let P1 := q.P.filter fun v => q.d4 v = 1
  have hu : q.P = P0 ∪ P1 := by
    ext v; simp only [P0, P1, mem_union, mem_filter]
    constructor
    · intro hv; rcases hb.2.2.1 v (mfr hv) with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
      · exact Or.inl ⟨hv, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hd : Disjoint P0 P1 := dlp fun v h1 h2 => by
    have := (mfp h1).2; have := (mfp h2).2; omega
  have hP01 : P0.card + P1.card = 5 := by rw [← cuod hd, ← hu, q.hP5]
  have hP0le : P0.card ≤ (univ.filter fun v : Fin 13 => q.d4 v = 0).card :=
    clc fun v hv => mfr ⟨mem_univ v, (mfp hv).2⟩
  have hP1le : P1.card ≤ (univ.filter fun v : Fin 13 => q.d4 v = 1).card :=
    clc fun v hv => mfr ⟨mem_univ v, (mfp hv).2⟩
  have hpair43 : ∑ v ∈ q.P, q.d2 v ≤ 43 := by
    have hp := hb.2.2.2; rw [q.hP5] at hp; omega
  have hP1_d2 : ∀ v ∈ P1, q.d2 v = 9 := fun v hv => by
    have hvP := (mfp hv).1; have h1 := (mfp hv).2
    rcases hb.2.2.1 v hvP with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h9⟩ | ⟨h, _, _⟩ <;> omega
  have hsum_lb : 8 * P0.card + 9 * P1.card ≤ ∑ v ∈ q.P, q.d2 v := by
    rw [hu, sum_union hd]
    have s0 : 8 * P0.card ≤ ∑ u ∈ P0, q.d2 u :=
      calc 8 * P0.card = ∑ _u ∈ P0, 8 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun u hu => (mfp (mfp hu).1).2
    have s1 : ∑ u ∈ P1, q.d2 u = 9 * P1.card :=
      calc ∑ u ∈ P1, q.d2 u = ∑ _u ∈ P1, 9 := sum_congr rfl hP1_d2
        _ = 9 * P1.card := by simp [mul_comm]
    omega
  have hP0_2 : P0.card = 2 := by have := hb.2.1; omega
  have hP1_3 : P1.card = 3 := by omega
  have hP0_d2 : ∀ v ∈ P0, q.d2 v = 8 := fun v hv => by
    by_contra hne
    have h10 : 10 ≤ q.d2 v := by
      rcases hb.2.2.1 v (mfp hv).1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨_, _, h⟩
      · omega
      · omega
      · have := (mfp hv).2; omega
      · omega
    have s0 : 18 ≤ ∑ u ∈ P0, q.d2 u := by
      rw [← add_sum_erase _ _ hv]
      have h1 : 8 ≤ ∑ u ∈ P0.erase v, q.d2 u := by
        have hc : (P0.erase v).card = 1 := by rw [ceom hv, hP0_2]
        calc 8 = ∑ _u ∈ P0.erase v, 8 := by simp [hc]
          _ ≤ _ := sum_le_sum fun u hu => (mfp (mfp (mem_of_mem_erase hu)).1).2
      omega
    have s1 : ∑ u ∈ P1, q.d2 u = 27 := by
      calc ∑ u ∈ P1, q.d2 u = ∑ _u ∈ P1, 9 := sum_congr rfl hP1_d2
        _ = 27 := by simp [hP1_3]
    have stot : ∑ u ∈ q.P, q.d2 u = (∑ u ∈ P0, q.d2 u) + ∑ u ∈ P1, q.d2 u := by rw [hu, sum_union hd]
    omega
  have hd2_89 : ∀ v ∈ q.P, q.d2 v = 8 ∨ q.d2 v = 9 := fun v hv => by
    rw [hu] at hv; rcases mem_union.mp hv with h0 | h1
    · exact Or.inl (hP0_d2 v h0)
    · exact Or.inr (hP1_d2 v h1)
  have hP9 : q.P9 = P1 := by
    ext v; simp only [P9, P1, mem_filter]
    constructor
    · rintro ⟨hv, h9⟩; refine ⟨hv, ?_⟩
      rcases hb.2.2.1 v (mfr hv) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h1, _, _⟩ | ⟨_, _, h⟩ <;> omega
    · rintro ⟨hv, h1⟩; exact ⟨hv, hP1_d2 v (mfr ⟨mfr hv, h1⟩)⟩
  have hP8 : q.P8 = P0 := by
    ext v; simp only [P8, P0, mem_filter]
    constructor
    · rintro ⟨hv, h8⟩; refine ⟨hv, ?_⟩
      rcases hb.2.2.1 v (mfr hv) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h0, _, _⟩ <;> omega
    · rintro ⟨hv, h0⟩; exact ⟨hv, hP0_d2 v (mfr ⟨mfr hv, h0⟩)⟩
  have hs9 : q.d2 q.s = 9 := by
    obtain ⟨v9, hv9⟩ := card_pos.mp (by rw [hP9, hP1_3]; omega : 0 < q.P9.card)
    have hle := q.hsmax v9 (mfp hv9).1
    have h9 := (mfp hv9).2
    dsimp only [d2] at hle h9 ⊢
    rcases hd2_89 q.s q.hsP with h8 | h9'
    · dsimp only [d2] at h8; omega
    · dsimp only [d2] at h9'; omega
  have hsum_need : ∑ v ∈ q.P, q.need v = 12 := by
    have hsum_d2 : ∑ v ∈ q.P, q.d2 v = 43 := by
      rw [hu, sum_union hd]
      have s0 : ∑ u ∈ P0, q.d2 u = 16 := by calc _ = ∑ _u ∈ P0, 8 := sum_congr rfl hP0_d2
        _ = 16 := by simp [hP0_2]
      have s1 : ∑ u ∈ P1, q.d2 u = 27 := by calc _ = ∑ _u ∈ P1, 9 := sum_congr rfl hP1_d2
        _ = 27 := by simp [hP1_3]
      omega
    have hsp : ∑ v ∈ q.P, (q.need v + 6) = (∑ v ∈ q.P, q.d2 v) - 1 := by
      have h1 : q.need q.s + 6 = q.d2 q.s - 1 := by
        dsimp only [need]; rw [if_pos rfl]; omega
      have h2 : ∑ v ∈ q.P.erase q.s, (q.need v + 6) = ∑ v ∈ q.P.erase q.s, q.d2 v := by
        refine sum_congr rfl fun v hv => ?_
        have hne := (mem_erase.mp hv).1; have h8 := (mfp (mem_of_mem_erase hv)).2
        dsimp only [need]; rw [if_neg hne]; omega
      have ha1 := add_sum_erase q.P (fun v => q.need v + 6) q.hsP
      have ha2 := add_sum_erase q.P (fun v => q.d2 v) q.hsP
      omega
    rw [sum_add_distrib] at hsp; simp [q.hP5] at hsp; omega
  exact ⟨hd2_89, hP9 ▸ hP1_3, hP8 ▸ hP0_2, hs9, hsum_need⟩
private lemma d4_d3_of_P9 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9) :
    q.d4 v = 1 ∧ q.d3 v = 0 := by
  rcases q.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ | ⟨_, _, h⟩ <;> omega
private lemma d4_d3_of_P8 {v : Fin 13} (hvP : v ∈ q.P) (hd8 : q.d2 v = 8) :
    q.d4 v = 0 ∧ q.d3 v = 2 := by
  rcases q.P_bounds.2.2.1 v hvP with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h4, h3, _⟩ <;> omega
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
private lemma avail_add_avail (v : Fin 13) {c₁ c₂ : Fin 6} (hne : c₁ ≠ c₂)
    (hv1 : v ∉ q.S c₁) (hv2 : v ∉ q.S c₂) :
    q.d2 v ≤ q.av v c₁ + q.av v c₂ + q.m c₁ * q.m c₂ :=
  avail_add_avail_ge q.L q.L3 q.hL3_def q.hlin q.hb4 q.c3 q.S q.hS_def
    q.a q.b q.ha_def q.hb_def v c₁ c₂ hne hv1 hv2
private lemma inS_card (v : Fin 13) :
    (univ.filter fun c : Fin 6 => v ∈ q.S c).card = q.d4 v + q.d3 v :=
  inS_card_eq_d3_add_d4 q.L q.L3 q.hL3_def q.hb4 q.c3 q.hc3 q.S q.hS_def v
private lemma not_mem_S_P9_of_a0 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {c : Fin 6} (ha0 : q.a c = 0) : v ∉ q.S c := fun hvS => by
  have hd3 := (q.d4_d3_of_P9 hvP hd9).2
  rw [q.hS_def c, mem_biUnion] at hvS
  obtain ⟨A0, hA0f, hvA0⟩ := hvS
  obtain ⟨hA0L, hA03⟩ := mem_L3_filter q.hL3_def A0
  have h4 := q.hb4 A0.1 hA0L
  have hA0_4 : A0.1.card = 4 := by
    by_contra hne4
    have : 1 ≤ q.d3 v := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
    omega
  have ha1 : 1 ≤ q.a c := by
    rw [q.ha_def c]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_4⟩⟩
  omega
private lemma not_mem_S_P8_of_b0 {v : Fin 13} (hvP : v ∈ q.P) (hd8 : q.d2 v = 8)
    {c : Fin 6} (hb0 : q.b c = 0) : v ∉ q.S c := fun hvS => by
  have hd4 := (q.d4_d3_of_P8 hvP hd8).1
  rw [q.hS_def c, mem_biUnion] at hvS
  obtain ⟨A0, hA0f, hvA0⟩ := hvS
  obtain ⟨hA0L, hA03⟩ := mem_L3_filter q.hL3_def A0
  have h4 := q.hb4 A0.1 hA0L
  have hA0_3 : A0.1.card = 3 := by
    by_contra hne3
    have : 1 ≤ q.d4 v := card_pos.mpr ⟨A0.1, mfr ⟨hA0L, by omega, hvA0⟩⟩
    omega
  have hb1 : 1 ≤ q.b c := by
    rw [q.hb_def c]; exact card_pos.mpr ⟨A0, mfr ⟨mem_attach _ _, (mfp hA0f).2, hA0_3⟩⟩
  omega
private lemma sum_Ac_eq12 : ∑ c : Fin 6, (q.A c).card = 12 := by
  have h1 : ∑ c : Fin 6, (q.A c).card = ∑ v ∈ q.P, q.need v := by
    trans ∑ c : Fin 6, ∑ v ∈ q.P, if v ∈ q.A c then 1 else 0
    · refine sum_congr rfl fun c _ => ?_
      rw [sum_boole, Nat.cast_id]
      congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => ⟨mfp (q.hAsub c h), h⟩, fun h => h.2⟩
    · rw [sum_comm]; refine sum_congr rfl fun v hv => ?_
      rw [sum_boole, Nat.cast_id]; exact q.hAdeg v hv
  rw [h1, q.P5_facts.2.2.2.2]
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
private lemma swap_nat {v : Fin 13} (hvP : v ∈ q.P) {c₁ c₂ : Fin 6}
    (hv1 : v ∈ q.A c₁) (hav2 : 1 ≤ q.av v c₂) (hv2 : v ∉ q.A c₂)
    (hroom : (q.A c₂).card + 1 ≤ q.cap c₂) :
    q.cA * (q.A c₁).card + q.cAv * q.av v c₂ ≤
      q.cA * ((q.A c₂).card + 1) + q.cAv * q.av v c₁ := by
  have hne : c₁ ≠ c₂ := fun h => hv2 (h ▸ hv1)
  have hsw := q.hswap v hvP c₁ c₂ hne hv1 hav2 hv2 hroom
  have hsw' : (q.cA : ℤ) * ((q.A c₁).card : ℤ) + (q.cAv : ℤ) * (q.av v c₂ : ℤ) ≤
      (q.cA : ℤ) * (((q.A c₂).card + 1 : ℕ) : ℤ) + (q.cAv : ℤ) * (q.av v c₁ : ℤ) := by
    dsimp only [av] at hsw ⊢; push_cast; linarith
  exact_mod_cast hsw'
private lemma avail_le_d2_add_m_mul_d34 {v : Fin 13} {c : Fin 6} (hvS : v ∉ q.S c) :
    q.av v c + q.w c ≤ q.d2 v + q.m c * (q.d4 v + q.d3 v) := by
  let E2 := q.L.filter fun e => e.card = 2 ∧ v ∈ e
  let N2 := E2.biUnion fun e => e.erase v
  let Bv := q.L3.filter fun B => v ∈ B
  have hN2_card : N2.card = q.d2 v := by
    have hinj : ∀ e₁ ∈ E2, ∀ e₂ ∈ E2, e₁ ≠ e₂ → Disjoint (e₁.erase v) (e₂.erase v) := fun e₁ h1 e₂ h2 hne =>
      dlp fun u hu1 hu2 => by
        have hv1 := (mfp h1).2.2; have hv2 := (mfp h2).2.2
        have huv : u ≠ v := (mem_erase.mp hu1).1
        have hsub : ({u, v} : Block13) ⊆ e₁ ∩ e₂ := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨mem_of_mem_erase hu1, mem_of_mem_erase hu2⟩
          · exact mem_inter.mpr ⟨hv1, hv2⟩
        have hle1 := q.hlin e₁ (mfp h1).1 e₂ (mfp h2).1 hne
        have := (card_pair huv).symm.trans_le (clc hsub); omega
    rw [card_biUnion (fun e₁ h1 e₂ h2 hne => hinj e₁ h1 e₂ h2 hne)]
    calc ∑ e ∈ E2, (e.erase v).card = ∑ _e ∈ E2, 1 := sum_congr rfl fun e he => by
          rw [ceom (mfp he).2.2, (mfp he).2.1]
      _ = q.d2 v := by simp [E2, d2]
  have hav_eq : q.av v c = (N2 \ q.S c).card := by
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
      have hle1 := q.hlin e₁ (mfp he1).1 e₂ (mfp he2).1 hne
      have := (card_pair huv).symm.trans_le (clc hsub); omega
    · intro u hu
      obtain ⟨huN, huS⟩ := mem_sdiff.mp hu
      obtain ⟨e, heE, hue⟩ := mem_biUnion.mp huN
      have hdisj : Disjoint e (q.S c) := dlp fun x hxe hxS => by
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
  have hS_sub : q.S c \ N2 ⊆ (q.L3.attach.filter fun A => q.c3 A = c).biUnion fun A =>
      Bv.biUnion fun B => A.1 ∩ B := fun u hu => by
    obtain ⟨huS, huN⟩ := mem_sdiff.mp hu
    obtain ⟨A, hAf, huA⟩ := mem_biUnion.mp (q.hS_def c ▸ huS)
    have huv : u ≠ v := fun h => hvS (h ▸ huS)
    obtain ⟨B, hBL, hvB, huB⟩ := q.hcov v u huv.symm
    have hB3 : 3 ≤ B.card := by
      by_contra hlt
      have hB2 : B.card = 2 := by have := q.hsize B hBL; omega
      exact huN (mem_biUnion.mpr ⟨B, mfr ⟨hBL, hB2, hvB⟩, mem_erase.mpr ⟨huv, huB⟩⟩)
    exact mem_biUnion.mpr ⟨A, hAf, mem_biUnion.mpr ⟨B, mfr ⟨q.hL3_def ▸ mfr ⟨hBL, hB3⟩, hvB⟩,
      mem_inter.mpr ⟨huA, huB⟩⟩⟩
  have hBv_card : Bv.card = q.d4 v + q.d3 v := by
    have hu : Bv = (q.L.filter fun b => b.card = 4 ∧ v ∈ b) ∪ (q.L.filter fun b => b.card = 3 ∧ v ∈ b) := by
      ext b; simp only [Bv, q.hL3_def, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨hbL, hb3⟩, hvb⟩; have := q.hb4 b hbL
        by_cases h4 : b.card = 4; exact Or.inl ⟨hbL, h4, hvb⟩; exact Or.inr ⟨hbL, by omega, hvb⟩
      · rintro (⟨hbL, h4, hvb⟩ | ⟨hbL, h3, hvb⟩) <;> exact ⟨⟨hbL, by omega⟩, hvb⟩
    have hd : Disjoint (q.L.filter fun b => b.card = 4 ∧ v ∈ b) (q.L.filter fun b => b.card = 3 ∧ v ∈ b) :=
      dlp fun b h1 h2 => by have := (mfp h1).2.1; have := (mfp h2).2.1; omega
    rw [hu, cuod hd]
  have hm_card : (q.L3.attach.filter fun A => q.c3 A = c).card = q.m c := by
    dsimp only [m]; rw [q.ha_def c, q.hb_def c]
    exact color_block_count_eq_a_add_b q.L q.L3 q.hL3_def q.hb4 q.c3 c
  have hS_diff_le : (q.S c \ N2).card ≤ q.m c * (q.d4 v + q.d3 v) := by
    calc (q.S c \ N2).card
        ≤ ((q.L3.attach.filter fun A => q.c3 A = c).biUnion fun A => Bv.biUnion fun B => A.1 ∩ B).card :=
          clc hS_sub
      _ ≤ ∑ A ∈ q.L3.attach.filter (fun A => q.c3 A = c), (Bv.biUnion fun B => A.1 ∩ B).card :=
          card_biUnion_le
      _ ≤ ∑ _A ∈ q.L3.attach.filter (fun A => q.c3 A = c), Bv.card := sum_le_sum fun A hAf => by
          calc (Bv.biUnion fun B => A.1 ∩ B).card ≤ ∑ B ∈ Bv, (A.1 ∩ B).card := card_biUnion_le
            _ ≤ ∑ _B ∈ Bv, 1 := sum_le_sum fun B hB => by
                have hne : A.1 ≠ B := fun heq => hvS (q.hS_def c ▸ mem_biUnion.mpr ⟨A, hAf, heq ▸ (mfp hB).2⟩)
                let X : Block13 := A.1
                have hX3 : X ∈ q.L3 := A.2
                have hB3 : B ∈ q.L3 := (mfp hB).1
                rw [q.hL3_def] at hX3 hB3
                exact q.hlin X (mfp hX3).1 B (mfp hB3).1 hne
            _ = Bv.card := by simp
      _ = q.m c * (q.d4 v + q.d3 v) := by rw [sum_const, smul_eq_mul, hm_card, hBv_card]
  have hsp1 := csaci N2 (q.S c)
  have hsp2 := csaci (q.S c) N2
  rw [inter_comm] at hsp2
  have hwc := q.hw_def c
  omega
private lemma avail_ge2_of_d2_9_a2 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {c : Fin 6} (ha2 : q.a c = 2) (hw8 : q.w c = 8) (hvS : v ∉ q.S c) :
    2 ≤ q.av v c := by
  have hd4_1 := (q.d4_d3_of_P9 hvP hd9).1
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
private lemma avail_ge2_P9_of_w8 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {c : Fin 6} (hw8 : q.w c ≤ 8) (hvS : v ∉ q.S c) : 2 ≤ q.av v c := by
  by_cases hw7 : q.w c ≤ 7
  · have := q.avail_ge_sub v c hvS; omega
  · have ha2 : q.a c = 2 := by have := q.hw_eq c; have := q.ha_le2 c; omega
    exact q.avail_ge2_of_d2_9_a2 hvP hd9 ha2 (by omega) hvS
private lemma w2min_cover_w3 {cL cH : Fin 6} (hw3 : q.w cL = 3) (hm3 : 3 ≤ q.m cH) :
    q.S cL ⊆ q.S cH := by
  have hwcH : 9 ≤ q.w cH := by have := q.hw_eq cH; dsimp only [m] at hm3; omega
  exact w2min_cover q.L q.L3 q.hL3_def q.hb4 q.c3 q.hc3 q.S q.hS_def
    (fun a b A h1 h2 => q.hw2_inter a b A h1 (by rw [q.hw_def a, q.hw_def b]; exact h2))
    (by rw [← q.hw_def cL, color_block_count_eq_a_add_b q.L q.L3 q.hL3_def q.hb4 q.c3 cH,
            ← q.ha_def cH, ← q.hb_def cH]; dsimp only [m] at hm3; omega)
    (by rw [← q.hw_def cL, ← q.hw_def cH]; omega)
private lemma w_eq3_of_mem_S_light_P8 {v : Fin 13} (hvP : v ∈ q.P) (hd8 : q.d2 v = 8)
    {cL : Fin 6} (hw4 : q.w cL ≤ 4) (hvS : v ∈ q.S cL) : q.w cL = 3 := by
  have hb1 : q.b cL ≠ 0 := fun h0 => q.not_mem_S_P8_of_b0 hvP hd8 h0 hvS
  have := q.hw_eq cL; omega
private lemma w_eq4_of_mem_S_light_P9 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {cL : Fin 6} (hw4 : q.w cL ≤ 4) (hvS : v ∈ q.S cL) : q.w cL = 4 := by
  have ha1 : q.a cL ≠ 0 := fun h0 => q.not_mem_S_P9_of_a0 hvP hd9 h0 hvS
  have := q.hw_eq cL; omega
private lemma avail_ge_12_sub_of_in_w4 {v : Fin 13} (hvP : v ∈ q.P) (hd9 : q.d2 v = 9)
    {cL : Fin 6} (hw4 : q.w cL = 4) (hvSL : v ∈ q.S cL)
    {c : Fin 6} (hw9 : 9 ≤ q.w c) (hvS : v ∉ q.S c) :
    12 ≤ q.av v c + q.w c := by
  have hd3_0 := (q.d4_d3_of_P9 hvP hd9).2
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
  have hbf : 3 ≤ min 3 (max ((if 9 ≤ q.w c then q.a c else 0) + (if 8 ≤ q.w c then q.b c else 0))
      (if q.a c = 2 then 1 else 0)) := by
    rw [if_pos hw9, if_pos (by omega)]; omega
  have hmul : 3 ≤ (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 4 ∧ q.w (q.c3 A) = 4).card *
      min 3 (max ((if 9 ≤ q.w c then q.a c else 0) + (if 8 ≤ q.w c then q.b c else 0))
        (if q.a c = 2 then 1 else 0)) :=
    calc 3 = 1 * 3 := by norm_num
      _ ≤ _ := Nat.mul_le_mul hin4 hbf
  dsimp only [av, d2] at hd9 ⊢; omega
private lemma avail_ge_w3_multi {v : Fin 13} (hvP : v ∈ q.P) (hd8 : q.d2 v = 8)
    {c : Fin 6} (hw7 : 7 ≤ q.w c) (hvS : v ∉ q.S c) :
    8 + (q.Lg.filter fun cL => v ∈ q.S cL).card * (if 8 ≤ q.w c then 2 else 1) ≤
      q.av v c + q.w c := by
  have hbon := avail_ge_exact_bonus q.L q.L3 q.hL3_def q.hlin q.hno3 q.c3 q.hc3
    q.S q.hS_def q.a q.b q.ha_def q.hb_def
    (fun c₁ c₂ A h1 h2 => q.hw2_inter c₁ c₂ A h1 (by rw [q.hw_def c₁, q.hw_def c₂]; exact h2))
    (fun c' hc' => q.hlight_one c' (by rw [q.hw_def c']; exact hc')) v c hvS
  dsimp only at hbon
  have hrew : ∀ c', (q.S c').card = q.w c' := fun c' => (q.hw_def c').symm
  simp_rw [hrew] at hbon
  have hwe := q.hw_eq c; have ha2 := q.ha_le2 c
  have hbf : (if 8 ≤ q.w c then 2 else 1) ≤
      min 2 ((if 8 ≤ q.w c then q.a c else 0) + (if 7 ≤ q.w c then q.b c else 0)) := by
    rw [if_pos hw7]; split_ifs with h8 <;> omega
  have hc3_le : (q.Lg.filter fun cL => v ∈ q.S cL).card ≤
      (q.L3.attach.filter fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ q.w (q.c3 A) = 3).card := by
    have hex : ∀ cL ∈ q.Lg.filter (fun cL => v ∈ q.S cL),
        ∃ A ∈ q.L3.attach.filter (fun A => v ∈ A.1 ∧ A.1.card = 3 ∧ q.w (q.c3 A) = 3), q.c3 A = cL := by
      intro cL hcL
      have hcLw := (mfp (mfp hcL).1).2
      have hvSL := (mfp hcL).2
      have hw3 := q.w_eq3_of_mem_S_light_P8 hvP hd8 hcLw hvSL
      rw [q.hS_def cL, mem_biUnion] at hvSL
      obtain ⟨A, hAf, hvA⟩ := hvSL
      have hc3A := (mfp hAf).2
      obtain ⟨X, hX⟩ := card_eq_one.mp (q.hlight_one cL (by omega))
      have hAX : A = X := mem_singleton.mp (hX ▸ hAf)
      have hSA : q.S cL = A.1 := by rw [q.hS_def cL, hX, singleton_biUnion, hAX]
      have hA3 : A.1.card = 3 := by rw [← hSA, ← q.hw_def cL, hw3]
      exact ⟨A, mfr ⟨mem_attach _ _, hvA, hA3, hc3A.symm ▸ hw3⟩, hc3A⟩
    choose f hf1 hf2 using fun (x : ↑(q.Lg.filter fun cL => v ∈ q.S cL)) => hex x.1 x.2
    have hfinj : Function.Injective f := fun x y h => Subtype.ext ((hf2 x).symm.trans (congrArg q.c3 h |>.trans (hf2 y)))
    calc _ = (univ.image f).card := by rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
      _ ≤ _ := clc fun A hA => by obtain ⟨x, _, rfl⟩ := mem_image.mp hA; exact hf1 x
  have hmul := Nat.mul_le_mul hc3_le hbf
  dsimp only [av, d2] at hd8 ⊢; omega
private lemma Lout_card_ge {v : Fin 13} (hvP : v ∈ q.P) :
    (q.d2 v = 9 → q.Lg.card ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card + 1) ∧
    (q.d2 v = 8 → q.Lg.card ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card + 2) := by
  have hsp := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.S cL)
  have hin : (q.Lg.filter fun cL => v ∈ q.S cL).card ≤ q.d4 v + q.d3 v := by
    rw [← q.inS_card v]
    exact clc fun c hc => mfr ⟨mem_univ c, (mfp hc).2⟩
  constructor
  · intro hd9; have := q.d4_d3_of_P9 hvP hd9; omega
  · intro hd8; have := q.d4_d3_of_P8 hvP hd8; omega
private lemma no_light_in_R {R : Finset (Fin 6)}
    (hstuck : ∀ c ∈ R, ¬ q.CanLast R c) : ∀ c ∈ R, 6 ≤ q.w c := by
  have hno3 : ∀ c ∈ R, q.w c ≠ 3 := fun c hcR hw3 => by
    obtain ⟨b, hb_lt, hb_ge⟩ := q.stuck_witness hcR (hstuck c hcR)
    let Bc := (q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b
    have hBc_le5 : Bc.card ≤ 5 := (clc ((fs _ _).trans (q.hAsub c))).trans (by rw [q.hP5])
    have hb_le4 : b ≤ 4 := by change b + 1 ≤ Bc.card at hb_ge; omega
    have hP5 := q.P5_facts
    have hs_notBc : q.s ∉ Bc := fun hs => by
      have hsA := (mfp hs).1; have hle := (mfp hs).2
      have hav := q.avail_ge_sub q.s c (q.not_mem_S_of_mem_A hsA)
      have hdeg := q.degR_le_need R q.hsP
      dsimp only [need] at hdeg; rw [if_pos rfl] at hdeg; omega
    have hBc_le4 : Bc.card ≤ 4 := by
      have hsub : Bc ⊆ q.P.erase q.s := fun v hv => mem_erase.mpr ⟨fun h => hs_notBc (h ▸ hv), q.hAsub c (mfp hv).1⟩
      exact (clc hsub).trans (by rw [ceom q.hsP, q.hP5])
    have hb_le3 : b ≤ 3 := by change b + 1 ≤ Bc.card at hb_ge; omega
    have hmem_bad : ∀ v ∈ Bc, (v ∈ q.P9 ∧ v ≠ q.s ∧ 3 ≤ b) := fun v hv => by
      have hvA := (mfp hv).1; have hle := (mfp hv).2
      have hvP := q.hAsub c hvA
      have hav := q.avail_ge_sub v c (q.not_mem_S_of_mem_A hvA)
      have hdeg := q.degR_le_need R hvP
      rcases hP5.1 v hvP with hd8 | hd9
      · dsimp only [need] at hdeg; split_ifs at hdeg with hvs
        · subst hvs; omega
        · omega
      · by_cases hvs : v = q.s
        · exact absurd (hvs ▸ hv) hs_notBc
        · dsimp only [need] at hdeg; rw [if_neg hvs] at hdeg
          exact ⟨mfr ⟨hvP, hd9⟩, hvs, by omega⟩
    have hsub : Bc ⊆ q.P9.erase q.s := fun v hv =>
      mem_erase.mpr ⟨(hmem_bad v hv).2.1, (hmem_bad v hv).1⟩
    have hcard2 : (q.P9.erase q.s).card = 2 := by
      rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]
    have hBc_le2 : Bc.card ≤ 2 := (clc hsub).trans (by omega)
    obtain ⟨v0, hv0⟩ := card_pos.mp (by change b + 1 ≤ Bc.card at hb_ge; omega : 0 < Bc.card)
    have := (hmem_bad v0 hv0).2.2; change b + 1 ≤ Bc.card at hb_ge; omega
  have hw4_props : ∀ c ∈ R, q.w c = 4 →
      ∃ b, (b = 3 ∨ b = 4) ∧ 4 ≤ (q.A c).card ∧
      let Bc := (q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b
      b + 1 ≤ Bc.card ∧ q.P8 ⊆ Bc ∧
      (b = 3 → Bc = q.P.erase q.s ∧ (∀ v ∈ q.P.erase q.s, q.dR R v = q.need v) ∧
        (∀ v ∈ q.P8, q.av v c = 4) ∧ (∀ u ∈ q.P9.erase q.s, q.av u c = 5)) ∧
      (b = 4 → Bc = q.P ∧ (q.A c).card = 5 ∧ q.av q.s c = 5 ∧
        q.dR R q.s = 2 ∧ ∀ v ∈ q.P8, q.av v c ≤ 5) := fun c hcR hw4 => by
    obtain ⟨b, hb_lt, hb_ge⟩ := q.stuck_witness hcR (hstuck c hcR)
    let Bc := (q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b
    have hP5 := q.P5_facts
    have hBc_le5 : Bc.card ≤ 5 := (clc ((fs _ _).trans (q.hAsub c))).trans (by rw [q.hP5])
    have hb_ge3 : 3 ≤ b := by
      by_contra hlt
      have hsub : Bc ⊆ q.P9.erase q.s := fun v hv => by
        have hvA := (mfp hv).1; have hle := (mfp hv).2
        have hvP := q.hAsub c hvA
        have hav := q.avail_ge_sub v c (q.not_mem_S_of_mem_A hvA)
        have hdeg := q.degR_le_need R hvP
        rcases hP5.1 v hvP with hd8 | hd9
        · dsimp only [need] at hdeg; split_ifs at hdeg with hvs
          · subst hvs; omega
          · omega
        · by_cases hvs : v = q.s
          · dsimp only [need] at hdeg; rw [if_pos hvs] at hdeg; omega
          · exact mem_erase.mpr ⟨hvs, mfr ⟨hvP, hd9⟩⟩
      have hcard2 : (q.P9.erase q.s).card = 2 := by
        rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]
      have hBc2 : Bc.card ≤ 2 := (clc hsub).trans (by omega)
      change b + 1 ≤ Bc.card at hb_ge
      obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < Bc.card)
      have hvA := (mfp hv0).1; have hle := (mfp hv0).2
      have hvP := q.hAsub c hvA
      have hav := q.avail_ge_sub v0 c (q.not_mem_S_of_mem_A hvA)
      have hdeg := q.degR_le_need R hvP
      rcases hP5.1 v0 hvP with hd8 | hd9
      · dsimp only [need] at hdeg; split_ifs at hdeg with hvs; subst hvs; omega; omega
      · dsimp only [need] at hdeg; split_ifs at hdeg <;> omega
    have hb34 : b = 3 ∨ b = 4 := by change b + 1 ≤ Bc.card at hb_ge; omega
    have hAc4 : 4 ≤ (q.A c).card := by omega
    have hBc_subP : Bc ⊆ q.P := (fs _ _).trans (q.hAsub c)
    have h3_eq : b = 3 → Bc = q.P.erase q.s := fun hb3 => by
      subst hb3
      have hs_not : q.s ∉ Bc := fun hs => by
        have hsA := (mfp hs).1; have hle := (mfp hs).2
        have hav := q.avail_ge_sub q.s c (q.not_mem_S_of_mem_A hsA)
        have hdeg := q.degR_le_need R q.hsP
        dsimp only [need] at hdeg; rw [if_pos rfl] at hdeg; omega
      have hsub : Bc ⊆ q.P.erase q.s := fun v hv => mem_erase.mpr ⟨fun h => hs_not (h ▸ hv), hBc_subP hv⟩
      have hc4 : (q.P.erase q.s).card = 4 := by rw [ceom q.hsP, q.hP5]
      exact eoscl hsub (by change 3 + 1 ≤ Bc.card at hb_ge; omega)
    have h4_eq : b = 4 → Bc = q.P := fun hb4 => by
      subst hb4; exact eoscl hBc_subP (by change 4 + 1 ≤ Bc.card at hb_ge; rw [q.hP5]; omega)
    have hP8_sub : q.P8 ⊆ Bc := fun v hv => by
      have hvP := (mfp hv).1; have hd8 := (mfp hv).2
      have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
      rcases hb34 with hb3 | hb4
      · rw [h3_eq hb3]; exact mem_erase.mpr ⟨hvs, hvP⟩
      · rw [h4_eq hb4]; exact hvP
    refine ⟨b, hb34, hAc4, hb_ge, hP8_sub, ?_, ?_⟩
    · intro hb3
      have heq := h3_eq hb3
      refine ⟨heq, fun v hv => ?_, fun v hv => ?_, fun u hu => ?_⟩
      · have hvB : v ∈ Bc := heq.symm ▸ hv
        have hvA := (mfp hvB).1; have hle := (mfp hvB).2
        have hvP := mem_of_mem_erase hv; have hvs := (mem_erase.mp hv).1
        have hav := q.avail_ge_sub v c (q.not_mem_S_of_mem_A hvA)
        have hdeg := q.degR_le_need R hvP
        dsimp only [need] at hdeg ⊢; rw [if_neg hvs] at hdeg ⊢
        rcases hP5.1 v hvP with hd8 | hd9 <;> omega
      · have hvB : v ∈ Bc := hP8_sub hv
        have hvA := (mfp hvB).1; have hle := (mfp hvB).2
        have hvP := (mfp hv).1; have hd8 := (mfp hv).2
        have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
        have hav := q.avail_ge_sub v c (q.not_mem_S_of_mem_A hvA)
        have hdeg := q.degR_le_need R hvP
        dsimp only [need] at hdeg; rw [if_neg hvs] at hdeg; omega
      · have huB : u ∈ Bc := heq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hu).1, (mfp (mem_of_mem_erase hu)).1⟩
        have huA := (mfp huB).1; have hle := (mfp huB).2
        have huP := (mfp (mem_of_mem_erase hu)).1; have hd9 := (mfp (mem_of_mem_erase hu)).2
        have hus := (mem_erase.mp hu).1
        have hav := q.avail_ge_sub u c (q.not_mem_S_of_mem_A huA)
        have hdeg := q.degR_le_need R huP
        dsimp only [need] at hdeg; rw [if_neg hus] at hdeg; omega
    · intro hb4
      have heq := h4_eq hb4
      have hsB : q.s ∈ Bc := heq.symm ▸ q.hsP
      have hsA := (mfp hsB).1; have hle := (mfp hsB).2
      have hav := q.avail_ge_sub q.s c (q.not_mem_S_of_mem_A hsA)
      have hdeg := q.degR_le_need R q.hsP
      dsimp only [need] at hdeg; rw [if_pos rfl] at hdeg
      have hAc5 : (q.A c).card = 5 := by
        have := (clc (q.hAsub c)).trans (by rw [q.hP5]); omega
      refine ⟨heq, hAc5, by omega, by omega, fun v hv => ?_⟩
      have hvB : v ∈ Bc := hP8_sub hv
      have hvA := (mfp hvB).1; have hlev := (mfp hvB).2
      have hvP := (mfp hv).1; have hd8 := (mfp hv).2
      have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
      have hdegv := q.degR_le_need R hvP
      dsimp only [need] at hdegv; rw [if_neg hvs] at hdegv; omega
  intro cL hcLR
  by_contra hlt
  have hw4 : q.w cL = 4 := by
    have h3 := q.hw_ge3 cL; have hne5 := q.w_ne5 cL; have hne3 := hno3 cL hcLR; omega
  have hP5 := q.P5_facts
  rcases q.cA_cases with ⟨hw5_3, hcA20⟩ | ⟨hw5_4, hcA22⟩
  ·
    have h5notR : (5 : Fin 6) ∉ R := fun h5R => hno3 5 h5R hw5_3
    have ha5_0 : q.a 5 = 0 := by have := q.hw_eq 5; omega
    obtain ⟨b, hb34, hAc4, _, _, h3, h4⟩ := hw4_props cL hcLR hw4
    rcases hb34 with rfl | rfl
    · obtain ⟨hBc_eq, hdeg_eq, _, hav_P9⟩ := h3 rfl
      have hnotA5 : ∀ u ∈ q.P9.erase q.s, u ∉ q.A 5 := fun u hu huA5 => by
        have huE : u ∈ q.P.erase q.s := mem_erase.mpr ⟨(mem_erase.mp hu).1, (mfp (mem_of_mem_erase hu)).1⟩
        have hdeq := hdeg_eq u huE
        have hsub : (R.filter fun c => u ∈ q.A c) ∪ {5} ⊆ univ.filter fun c : Fin 6 => u ∈ q.A c :=
          union_subset (fun c hc => mfr ⟨mem_univ _, (mfp hc).2⟩)
            (fun c hc => mfr ⟨mem_univ _, (mem_singleton.mp hc) ▸ huA5⟩)
        have hdisj : Disjoint (R.filter fun c => u ∈ q.A c) {5} :=
          disjoint_singleton_right.mpr fun h => h5notR (mfp h).1
        have hle := clc hsub
        rw [cuod hdisj, card_singleton, q.hAdeg u (mem_of_mem_erase huE)] at hle
        dsimp only [dR, need, d2] at hdeq hle; omega
      have hA5_le3 : (q.A 5).card ≤ 3 := by
        have hsub : q.A 5 ⊆ q.P \ (q.P9.erase q.s) := fun v hv =>
          mem_sdiff.mpr ⟨q.hAsub 5 hv, fun h => hnotA5 v h hv⟩
        have hP9sub : q.P9.erase q.s ⊆ q.P := fun v hv => (mfp (mem_of_mem_erase hv)).1
        have hc2 : (q.P9.erase q.s).card = 2 := by
          rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]
        have hle := clc hsub
        rw [csos hP9sub, q.hP5, hc2] at hle; exact hle
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]; omega : 0 < (q.P9.erase q.s).card)
      have huP := (mfp (mem_of_mem_erase hu)).1
      have hd9 := (mfp (mem_of_mem_erase hu)).2
      have huA : u ∈ q.A cL := (mfp (hBc_eq.symm ▸ mem_erase.mpr ⟨(mem_erase.mp hu).1, huP⟩)).1
      have hav5 := q.avail_ge_sub u 5 (q.not_mem_S_P9_of_a0 huP hd9 ha5_0)
      have hroom : (q.A 5).card + 1 ≤ q.cap 5 := by dsimp only [cap]; omega
      have hsw := q.swap_nat huP huA (by omega) (hnotA5 u hu) hroom
      have := hav_P9 u hu; rw [hcA20, q.hcAv] at hsw; omega
    · obtain ⟨hBc_eq, hAc5, havs5, hdegs, _⟩ := h4 rfl
      have hs_notA5 : q.s ∉ q.A 5 := fun hsA5 => by
        have hsub : (R.filter fun c => q.s ∈ q.A c) ∪ {5} ⊆ univ.filter fun c : Fin 6 => q.s ∈ q.A c :=
          union_subset (fun c hc => mfr ⟨mem_univ _, (mfp hc).2⟩)
            (fun c hc => mfr ⟨mem_univ _, (mem_singleton.mp hc) ▸ hsA5⟩)
        have hdisj : Disjoint (R.filter fun c => q.s ∈ q.A c) {5} :=
          disjoint_singleton_right.mpr fun h => h5notR (mfp h).1
        have hle := clc hsub
        rw [cuod hdisj, card_singleton, q.hAdeg q.s q.hsP] at hle
        dsimp only [dR, need, d2] at hdegs hle; rw [if_pos rfl] at hle
        have := hP5.2.2.2.1; dsimp only [d2] at this; omega
      have hA5_le4 : (q.A 5).card ≤ 4 := by
        have hsub : q.A 5 ⊆ q.P.erase q.s := fun v hv => mem_erase.mpr ⟨fun h => hs_notA5 (h ▸ hv), q.hAsub 5 hv⟩
        exact (clc hsub).trans (by rw [ceom q.hsP, q.hP5])
      have hsA : q.s ∈ q.A cL := (mfp (by rw [hBc_eq]; exact q.hsP)).1
      have hav5 := q.avail_ge_sub q.s 5 (q.not_mem_S_P9_of_a0 q.hsP hP5.2.2.2.1 ha5_0)
      have hroom : (q.A 5).card + 1 ≤ q.cap 5 := by dsimp only [cap]; omega
      have hsw := q.swap_nat q.hsP hsA (by omega) hs_notA5 hroom
      rw [hcA20, q.hcAv] at hsw; omega
  ·
    have hallL4 : ∀ c' ∈ q.Lg, q.w c' = 4 ∧ q.b c' = 0 := fun c' hc' => by
      have hle4 := (mfp hc').2
      have hge4 : 4 ≤ q.w c' := hw5_4 ▸ q.hw_sort c' 5 (by omega)
      have heq := q.hw_eq c'; exact ⟨by omega, by omega⟩
    have hHeavy_m2_of_L2 : q.Lg.card = 2 → ∀ c ∈ q.Hv, q.m c = 2 ∧ 6 ≤ q.w c ∧ q.w c ≤ 8 ∧ 4 ≤ q.cap c := by
      intro hL2 c hcH
      have hH4 : q.Hv.card = 4 := by have := q.light_heavy_card; omega
      have hsm : ∑ x ∈ q.Hv, q.m x = 8 := by have := q.sum_m_Heavy; omega
      have hm2 : q.m c = 2 := by
        have hge2 : ∀ x ∈ q.Hv, 2 ≤ q.m x := fun x hx => (q.m_ge2_iff x).mpr (mfp hx).2
        have hrest : 2 * (q.Hv.erase c).card ≤ ∑ x ∈ q.Hv.erase c, q.m x :=
          calc _ = ∑ _x ∈ q.Hv.erase c, 2 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
        rw [ceom hcH, hH4] at hrest
        rw [← add_sum_erase _ _ hcH] at hsm; have := hge2 c hcH; omega
      have hwe := q.hw_eq c; have ha2 := q.ha_le2 c; have hw6 := (mfp hcH).2
      dsimp only [m] at hm2; dsimp only [cap]; exact ⟨hm2, hw6, by omega, by omega⟩
    have hsumHL : (∑ c ∈ q.Hv, (q.A c).card) + ∑ c ∈ q.Lg, (q.A c).card = 12 := by
      have hd : Disjoint q.Hv q.Lg := dlp fun c h1 h2 => by
        have := (mfp h1).2; have := (mfp h2).2; omega
      have hu : q.Hv ∪ q.Lg = univ := by
        ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 c; omega
      have h12 := q.sum_Ac_eq12; rw [← hu, sum_union hd] at h12; exact h12
    have hno_b4 : ∀ c' ∈ R, q.w c' = 4 →
        ¬ (q.A c' = q.P ∧ q.av q.s c' = 5 ∧ ∀ v ∈ q.P8, q.av v c' ≤ 5) := fun c' hc'R hw4' ⟨hAcP, havs5, havP8⟩ => by
      have hc'L : c' ∈ q.Lg := mfr ⟨mem_univ c', by omega⟩
      have hAc5 : (q.A c').card = 5 := by rw [hAcP, q.hP5]
      have hL24 := q.Light_bounds
      by_cases hexP8 : ∃ c'' ∈ q.Lg.erase c', q.P8 ⊆ q.A c''
      · obtain ⟨c'', hc''e, hP8sub⟩ := hexP8
        have hc''ne : c'' ≠ c' := (mem_erase.mp hc''e).1
        have hc''L : c'' ∈ q.Lg := mem_of_mem_erase hc''e
        have hP8_sat : ∀ v ∈ q.P8, ∀ x : Fin 6, x ≠ c' → x ≠ c'' → v ∉ q.A x := fun v hvP8 x hx1 hx2 hvx => by
          have hvP := (mfp hvP8).1; have hd8 := (mfp hvP8).2
          have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
          have hsub : ({c', c'', x} : Finset (Fin 6)) ⊆ univ.filter fun y => v ∈ q.A y := fun y hy => by
            simp only [mem_insert, mem_singleton] at hy
            rcases hy with rfl | rfl | rfl
            · exact mfr ⟨mem_univ _, hAcP.symm ▸ hvP⟩
            · exact mfr ⟨mem_univ _, hP8sub hvP8⟩
            · exact mfr ⟨mem_univ _, hvx⟩
          have hc3 : ({c', c'', x} : Finset (Fin 6)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hc''ne.symm, hx1.symm]), card_pair hx2.symm]
          have hle := hc3.symm.trans_le (clc hsub)
          rw [q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [d2] at hd8; omega
        by_cases hL3 : 3 ≤ q.Lg.card
        · have hc_er : 1 ≤ ((q.Lg.erase c').erase c'').card := by
            rw [ceom hc''e, ceom hc'L]; omega
          obtain ⟨c3, hc3e⟩ := card_pos.mp hc_er
          have hc3ne2 := (mem_erase.mp hc3e).1
          have hc3ne1 := (mem_erase.mp (mem_of_mem_erase hc3e)).1
          have hc3L := mem_of_mem_erase (mem_of_mem_erase hc3e)
          have hAc3_le3 : (q.A c3).card ≤ 3 := by
            have hsub : q.A c3 ⊆ q.P \ q.P8 := fun v hv =>
              mem_sdiff.mpr ⟨q.hAsub c3 hv, fun hv8 => hP8_sat v hv8 c3 hc3ne1 hc3ne2 hv⟩
            have hle := clc hsub
            rw [csos (fs _ _), q.hP5, hP5.2.2.1] at hle; exact hle
          obtain ⟨v8, hv8⟩ := card_pos.mp (by rw [hP5.2.2.1]; omega : 0 < q.P8.card)
          have hv8P := (mfp hv8).1; have hd8 := (mfp hv8).2
          have hv8_notS : v8 ∉ q.S c3 := q.not_mem_S_P8_of_b0 hv8P hd8 (hallL4 c3 hc3L).2
          have hav3 := q.avail_ge_sub v8 c3 hv8_notS
          have hroom : (q.A c3).card + 1 ≤ q.cap c3 := by dsimp only [cap]; have := (hallL4 c3 hc3L).1; omega
          have hsw := q.swap_nat hv8P (hAcP.symm ▸ hv8P) (by have := (hallL4 c3 hc3L).1; omega)
            (hP8_sat v8 hv8 c3 hc3ne1 hc3ne2) hroom
          have := havP8 v8 hv8; have := (hallL4 c3 hc3L).1; rw [hcA22, q.hcAv] at hsw; omega
        ·
          have hL2 : q.Lg.card = 2 := by omega
          have hLeq : q.Lg = {c', c''} := (eoscl
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [card_pair hc''ne.symm, hL2])).symm
          have hAc''_ge2 : 2 ≤ (q.A c'').card := hP5.2.2.1 ▸ clc hP8sub
          have hsumH_eq : ∑ c ∈ q.Hv, (q.A c).card = 7 - (q.A c'').card := by
            rw [hLeq, sum_pair hc''ne.symm, hAc5] at hsumHL; omega
          have hH_swap : ∀ cH ∈ q.Hv, q.s ∉ q.A cH → q.s ∉ q.S cH → 2 ≤ (q.A cH).card := fun cH hcH hsA hsS => by
            have ⟨_, _, hw8, hcap4⟩ := hHeavy_m2_of_L2 hL2 cH hcH
            have havH := q.avail_ge2_P9_of_w8 q.hsP hP5.2.2.2.1 hw8 hsS
            by_contra hlt
            have hroom : (q.A cH).card + 1 ≤ q.cap cH := by omega
            have hsw := q.swap_nat q.hsP (by rw [hAcP]; exact q.hsP) (by omega) hsA hroom
            rw [hcA22, q.hcAv] at hsw; omega
          have hH_inS_le1 : (q.Hv.filter fun cH => q.s ∈ q.S cH).card ≤ 1 := by
            have h1 : (univ.filter fun y : Fin 6 => q.s ∈ q.S y).card = 1 := by
              rw [q.inS_card q.s]; have := q.d4_d3_of_P9 q.hsP hP5.2.2.2.1; omega
            exact (clc fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩).trans (by omega)
          have hH_inA_le1 : (q.Hv.filter fun cH => q.s ∈ q.A cH).card ≤ 1 := by
            have hdisj : Disjoint (q.Hv.filter fun cH => q.s ∈ q.A cH) {c'} :=
              disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; omega
            have hsub : (q.Hv.filter fun cH => q.s ∈ q.A cH) ∪ {c'} ⊆ univ.filter fun y => q.s ∈ q.A y :=
              union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ (by rw [hAcP]; exact q.hsP)⟩)
            have hle := clc hsub
            rw [cuod hdisj, card_singleton, q.hAdeg q.s q.hsP, if_pos rfl] at hle
            have := hP5.2.2.2.1; dsimp only [d2] at this; omega
          by_cases hsA'' : q.s ∈ q.A c''
          ·
            have hAc''_ge3 : 3 ≤ (q.A c'').card := by
              have hsub : insert q.s q.P8 ⊆ q.A c'' := insert_subset hsA'' hP8sub
              have hs_notP8 : q.s ∉ q.P8 := fun h => by have := (mfp h).2; omega
              have hle := clc hsub; rw [card_insert_of_notMem hs_notP8, hP5.2.2.1] at hle; exact hle
            have hH_missA : ∀ cH ∈ q.Hv, q.s ∉ q.A cH := fun cH hcH hsH => by
              have h1 : cH ≠ c' := fun h => by subst h; have := (mfp hcH).2; omega
              have h2 : cH ≠ c'' := fun h => by have := (mfp hcH).2; have h4 := (hallL4 c'' hc''L).1; rw [← h] at h4; omega
              have hsub : ({c', c'', cH} : Finset (Fin 6)) ⊆ univ.filter fun y => q.s ∈ q.A y := fun y hy => by
                simp only [mem_insert, mem_singleton] at hy
                rcases hy with rfl | rfl | rfl
                · exact mfr ⟨mem_univ _, by rw [hAcP]; exact q.hsP⟩
                · exact mfr ⟨mem_univ _, hsA''⟩
                · exact mfr ⟨mem_univ _, hsH⟩
              have hc3 : ({c', c'', cH} : Finset (Fin 6)).card = 3 := by
                rw [card_insert_of_notMem (by simp [hc''ne.symm, h1.symm]), card_pair h2.symm]
              have hle := hc3.symm.trans_le (clc hsub)
              rw [q.hAdeg q.s q.hsP, if_pos rfl] at hle
              have := hP5.2.2.2.1; dsimp only [d2] at this; omega
            let Hfree := q.Hv.filter fun cH => q.s ∉ q.S cH
            have hHf3 : 3 ≤ Hfree.card := by
              have hsp := cfacfn (s := q.Hv) (p := fun cH => q.s ∈ q.S cH)
              have hH4 : q.Hv.card = 4 := by have := q.light_heavy_card; omega
              dsimp only [Hfree]; omega
            have hsum6 : 6 ≤ ∑ cH ∈ q.Hv, (q.A cH).card :=
              calc 6 ≤ 2 * Hfree.card := by omega
                _ = ∑ _cH ∈ Hfree, 2 := by simp [mul_comm]
                _ ≤ ∑ cH ∈ Hfree, (q.A cH).card := sum_le_sum fun cH hcH =>
                    hH_swap cH (mfp hcH).1 (hH_missA cH (mfp hcH).1) (mfp hcH).2
                _ ≤ ∑ cH ∈ q.Hv, (q.A cH).card := sum_le_sum_of_subset (fs _ _)
            omega
          ·
            by_cases hsS'' : q.s ∉ q.S c''
            · have hav'' := q.avail_ge_sub q.s c'' hsS''
              have hroom : (q.A c'').card + 1 ≤ q.cap c'' := by
                dsimp only [cap]; have := (hallL4 c'' hc''L).1; have := (clc (q.hAsub c'')).trans (by rw [q.hP5]); omega
              have hsw := q.swap_nat q.hsP (by rw [hAcP]; exact q.hsP) (by have := (hallL4 c'' hc''L).1; omega) hsA'' hroom
              have hAc''_ge4 : 4 ≤ (q.A c'').card := by have := (hallL4 c'' hc''L).1; rw [hcA22, q.hcAv] at hsw; omega
              let Hfree := q.Hv.filter fun cH => q.s ∉ q.A cH ∧ q.s ∉ q.S cH
              have hHf2 : 2 ≤ Hfree.card := by
                have hH4 : q.Hv.card = 4 := by have := q.light_heavy_card; omega
                have hbad : (q.Hv.filter fun cH => q.s ∈ q.A cH ∨ q.s ∈ q.S cH).card ≤ 2 := by
                  have hsub : (q.Hv.filter fun cH => q.s ∈ q.A cH ∨ q.s ∈ q.S cH) ⊆
                      (q.Hv.filter fun cH => q.s ∈ q.A cH) ∪ (q.Hv.filter fun cH => q.s ∈ q.S cH) := by
                    intro x hx; simp only [mem_filter, mem_union] at hx ⊢; tauto
                  exact (clc hsub).trans ((card_union_le _ _).trans (by omega))
                have hsp := cfacfn (s := q.Hv) (p := fun cH => q.s ∈ q.A cH ∨ q.s ∈ q.S cH)
                have heq : (q.Hv.filter fun cH => ¬ (q.s ∈ q.A cH ∨ q.s ∈ q.S cH)) = Hfree := by
                  ext x; simp only [Hfree, mem_filter, not_or]
                rw [heq] at hsp; omega
              have hsum4 : 4 ≤ ∑ cH ∈ q.Hv, (q.A cH).card :=
                calc 4 ≤ 2 * Hfree.card := by omega
                  _ = ∑ _cH ∈ Hfree, 2 := by simp [mul_comm]
                  _ ≤ ∑ cH ∈ Hfree, (q.A cH).card := sum_le_sum fun cH hcH =>
                      hH_swap cH (mfp hcH).1 (mfp hcH).2.1 (mfp hcH).2.2
                  _ ≤ ∑ cH ∈ q.Hv, (q.A cH).card := sum_le_sum_of_subset (fs _ _)
              omega
            ·
              push Not at hsS''
              have hH_notS : ∀ cH ∈ q.Hv, q.s ∉ q.S cH := fun cH hcH hsH => by
                have hne : cH ≠ c'' := fun h => by have := (mfp hcH).2; have h4 := (hallL4 c'' hc''L).1; rw [← h] at h4; omega
                have h2 : 2 ≤ (univ.filter fun y : Fin 6 => q.s ∈ q.S y).card :=
                  (card_pair hne).symm.trans_le (clc fun y hy => by
                    simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
                rw [q.inS_card q.s] at h2; have := q.d4_d3_of_P9 q.hsP hP5.2.2.2.1; omega
              let Hfree := q.Hv.filter fun cH => q.s ∉ q.A cH
              have hHf3 : 3 ≤ Hfree.card := by
                have hsp := cfacfn (s := q.Hv) (p := fun cH => q.s ∈ q.A cH)
                have hH4 : q.Hv.card = 4 := by have := q.light_heavy_card; omega
                dsimp only [Hfree]; omega
              have hsum6 : 6 ≤ ∑ cH ∈ q.Hv, (q.A cH).card :=
                calc 6 ≤ 2 * Hfree.card := by omega
                  _ = ∑ _cH ∈ Hfree, 2 := by simp [mul_comm]
                  _ ≤ ∑ cH ∈ Hfree, (q.A cH).card := sum_le_sum fun cH hcH =>
                      hH_swap cH (mfp hcH).1 (mfp hcH).2 (hH_notS cH (mfp hcH).1)
                  _ ≤ ∑ cH ∈ q.Hv, (q.A cH).card := sum_le_sum_of_subset (fs _ _)
              omega
      ·
        push Not at hexP8
        have hall_ge4 : ∀ c'' ∈ q.Lg.erase c', 4 ≤ (q.A c'').card := fun c'' hc''e => by
          have hc''L := mem_of_mem_erase hc''e
          obtain ⟨v8, hv8, hv8not⟩ := not_subset.mp (hexP8 c'' hc''e)
          have hv8P := (mfp hv8).1; have hd8 := (mfp hv8).2
          have hv8_notS : v8 ∉ q.S c'' := q.not_mem_S_P8_of_b0 hv8P hd8 (hallL4 c'' hc''L).2
          have hav'' := q.avail_ge_sub v8 c'' hv8_notS
          have hAc''_le4 : (q.A c'').card ≤ 4 := by
            have hsub : q.A c'' ⊆ q.P.erase v8 := fun u hu => mem_erase.mpr ⟨fun h => hv8not (h ▸ hu), q.hAsub c'' hu⟩
            exact (clc hsub).trans (by rw [ceom hv8P, q.hP5])
          have hroom : (q.A c'').card + 1 ≤ q.cap c'' := by dsimp only [cap]; have := (hallL4 c'' hc''L).1; omega
          have hsw := q.swap_nat hv8P (hAcP.symm ▸ hv8P) (by have := (hallL4 c'' hc''L).1; omega) hv8not hroom
          have := havP8 v8 hv8; have := (hallL4 c'' hc''L).1; rw [hcA22, q.hcAv] at hsw; omega
        by_cases hL3 : 3 ≤ q.Lg.card
        · have hsumL : 13 ≤ ∑ c ∈ q.Lg, (q.A c).card := by
            rw [← add_sum_erase _ _ hc'L, hAc5]
            have hrest : 4 * (q.Lg.erase c').card ≤ ∑ c ∈ q.Lg.erase c', (q.A c).card :=
              calc _ = ∑ _c ∈ q.Lg.erase c', 4 := by simp [mul_comm]
                _ ≤ _ := sum_le_sum hall_ge4
            rw [ceom hc'L] at hrest; omega
          omega
        · have hL2 : q.Lg.card = 2 := by omega
          have hc1 : (q.Lg.erase c').card = 1 := by rw [ceom hc'L, hL2]
          obtain ⟨c'', hc''eq⟩ := card_eq_one.mp hc1
          have hc''e : c'' ∈ q.Lg.erase c' := hc''eq.symm ▸ mem_singleton_self c''
          have hc''ne := (mem_erase.mp hc''e).1
          have hc''L := mem_of_mem_erase hc''e
          have hAc''4 : (q.A c'').card = 4 := by
            obtain ⟨v8, hv8, hv8not⟩ := not_subset.mp (hexP8 c'' hc''e)
            have hsub : q.A c'' ⊆ q.P.erase v8 := fun u hu => mem_erase.mpr ⟨fun h => hv8not (h ▸ hu), q.hAsub c'' hu⟩
            have hle4 := (clc hsub).trans (by rw [ceom (mfp hv8).1, q.hP5])
            have hge4 := hall_ge4 c'' hc''e; omega
          obtain ⟨v8, hv8, hv8not⟩ := not_subset.mp (hexP8 c'' hc''e)
          have hAc''_eq : q.A c'' = q.P.erase v8 :=
            eoscl (fun u hu => mem_erase.mpr ⟨fun h => hv8not (h ▸ hu), q.hAsub c'' hu⟩)
              (by rw [ceom (mfp hv8).1, q.hP5, hAc''4])
          have hsA'' : q.s ∈ q.A c'' := by
            rw [hAc''_eq]; exact mem_erase.mpr ⟨fun h => by have := (mfp hv8).2; rw [← h] at this; omega, q.hsP⟩
          have hLeq : q.Lg = {c', c''} := (eoscl
            (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
            (by rw [card_pair hc''ne.symm, hL2])).symm
          have hsumH3 : ∑ cH ∈ q.Hv, (q.A cH).card = 3 := by
            rw [hLeq, sum_pair hc''ne.symm, hAc5, hAc''4] at hsumHL; omega
          have hH_missA : ∀ cH ∈ q.Hv, q.s ∉ q.A cH := fun cH hcH hsH => by
            have h1 : cH ≠ c' := fun h => by subst h; have := (mfp hcH).2; omega
            have h2 : cH ≠ c'' := fun h => by have := (mfp hcH).2; have h4 := (hallL4 c'' hc''L).1; rw [← h] at h4; omega
            have hsub : ({c', c'', cH} : Finset (Fin 6)) ⊆ univ.filter fun y => q.s ∈ q.A y := fun y hy => by
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact mfr ⟨mem_univ _, by rw [hAcP]; exact q.hsP⟩
              · exact mfr ⟨mem_univ _, hsA''⟩
              · exact mfr ⟨mem_univ _, hsH⟩
            have hc3 : ({c', c'', cH} : Finset (Fin 6)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hc''ne.symm, h1.symm]), card_pair h2.symm]
            have hle := hc3.symm.trans_le (clc hsub)
            rw [q.hAdeg q.s q.hsP, if_pos rfl] at hle
            have := hP5.2.2.2.1; dsimp only [d2] at this; omega
          let Hfree := q.Hv.filter fun cH => q.s ∉ q.S cH
          have hH_inS_le1 : (q.Hv.filter fun cH => q.s ∈ q.S cH).card ≤ 1 := by
            have h1 : (univ.filter fun y : Fin 6 => q.s ∈ q.S y).card = 1 := by
              rw [q.inS_card q.s]; have := q.d4_d3_of_P9 q.hsP hP5.2.2.2.1; omega
            exact (clc fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩).trans (by omega)
          have hHf3 : 3 ≤ Hfree.card := by
            have hsp := cfacfn (s := q.Hv) (p := fun cH => q.s ∈ q.S cH)
            have hH4 : q.Hv.card = 4 := by have := q.light_heavy_card; omega
            dsimp only [Hfree]; omega
          have hsum6 : 6 ≤ ∑ cH ∈ q.Hv, (q.A cH).card :=
            calc 6 ≤ 2 * Hfree.card := by omega
              _ = ∑ _cH ∈ Hfree, 2 := by simp [mul_comm]
              _ ≤ ∑ cH ∈ Hfree, (q.A cH).card := sum_le_sum fun cH hcH => by
                  have hcHH := (mfp hcH).1; have hsS := (mfp hcH).2
                  have ⟨_, _, hw8, hcap4⟩ := hHeavy_m2_of_L2 hL2 cH hcHH
                  have havH := q.avail_ge2_P9_of_w8 q.hsP hP5.2.2.2.1 hw8 hsS
                  by_contra hlt
                  have hsw := q.swap_nat q.hsP (by rw [hAcP]; exact q.hsP) (by omega) (hH_missA cH hcHH) (by omega)
                  rw [hcA22, q.hcAv] at hsw; omega
              _ ≤ ∑ cH ∈ q.Hv, (q.A cH).card := sum_le_sum_of_subset (fs _ _)
          omega
    have hb3_of_mem : ∀ c' ∈ R, q.w c' = 4 →
        4 ≤ (q.A c').card ∧ q.P.erase q.s ⊆ q.A c' ∧
        (∀ v ∈ q.P.erase q.s, q.dR R v = q.need v) ∧
        (∀ v ∈ q.P8, q.av v c' = 4) ∧ (∀ u ∈ q.P9.erase q.s, q.av u c' = 5) := fun c' hc'R hw4' => by
      obtain ⟨b', hb'34, hAc4', _, _, h3', h4'⟩ := hw4_props c' hc'R hw4'
      rcases hb'34 with rfl | rfl
      · obtain ⟨hBc_eq, hdeg_eq, hav8, hav9⟩ := h3' rfl
        exact ⟨hAc4', hBc_eq ▸ fs _ _, hdeg_eq, hav8, hav9⟩
      · obtain ⟨hBc_eq, hAc5', havs5, _, hav8le5⟩ := h4' rfl
        have hAcP : q.A c' = q.P := eoscl (q.hAsub c') (by rw [q.hP5, hAc5'])
        exact absurd ⟨hAcP, havs5, hav8le5⟩ (hno_b4 c' hc'R hw4')
    obtain ⟨hAcL4, hsubL, hdeg_eq, hav8L, hav9L⟩ := hb3_of_mem cL hcLR hw4
    have hallL_inR : ∀ c' ∈ q.Lg, c' ∈ R := fun c' hc'L => by
      by_contra hnotR
      have hAc'_sub : q.A c' ⊆ {q.s} := fun v hv => by
        by_contra hvs
        have hvE : v ∈ q.P.erase q.s := mem_erase.mpr ⟨by simpa using hvs, q.hAsub c' hv⟩
        have hdeq := hdeg_eq v hvE
        have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {c'} :=
          disjoint_singleton_right.mpr fun h => hnotR (mfp h).1
        have hsub : (R.filter fun x => v ∈ q.A x) ∪ {c'} ⊆ univ.filter fun x => v ∈ q.A x :=
          union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
            (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hv⟩)
        have hle := clc hsub
        rw [cuod hdisj, card_singleton, q.hAdeg v (q.hAsub c' hv)] at hle
        dsimp only [dR, need, d2] at hdeq hle; omega
      have hAc'_le1 : (q.A c').card ≤ 1 := (clc hAc'_sub).trans (by simp)
      obtain ⟨v8, hv8⟩ := card_pos.mp (by rw [hP5.2.2.1]; omega : 0 < q.P8.card)
      have hv8P := (mfp hv8).1; have hd8 := (mfp hv8).2
      have hv8s : v8 ≠ q.s := fun h => by rw [h] at hd8; omega
      have hv8A : v8 ∈ q.A cL := hsubL (mem_erase.mpr ⟨hv8s, hv8P⟩)
      have hv8notA' : v8 ∉ q.A c' := fun h => hv8s (mem_singleton.mp (hAc'_sub h))
      have hav' := q.avail_ge_sub v8 c' (q.not_mem_S_P8_of_b0 hv8P hd8 (hallL4 c' hc'L).2)
      have hroom : (q.A c').card + 1 ≤ q.cap c' := by dsimp only [cap]; have := (hallL4 c' hc'L).1; omega
      have hsw := q.swap_nat hv8P hv8A (by have := (hallL4 c' hc'L).1; omega) hv8notA' hroom
      have := hav8L v8 hv8; have := (hallL4 c' hc'L).1; rw [hcA22, q.hcAv] at hsw; omega
    have hallL_ge4 : ∀ c' ∈ q.Lg, 4 ≤ (q.A c').card := fun c' hc'L =>
      (hb3_of_mem c' (hallL_inR c' hc'L) (hallL4 c' hc'L).1).1
    have hsumL_ge : 4 * q.Lg.card ≤ ∑ c' ∈ q.Lg, (q.A c').card :=
      calc _ = ∑ _c' ∈ q.Lg, 4 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum hallL_ge4
    have hL24 := q.Light_bounds
    by_cases hL4 : q.Lg.card = 4
    · omega
    · by_cases hL3 : q.Lg.card = 3
      ·
        have hH0 : ∀ cH ∈ q.Hv, (q.A cH).card = 0 := fun cH hcH => by
          have hsumH0 : ∑ x ∈ q.Hv, (q.A x).card = 0 := by omega
          have hle := single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) hcH; omega
        have hH3 : q.Hv.card = 3 := by have := q.light_heavy_card; omega
        have hHeavy012 : q.Hv = {0, 1, 2} := by
          have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
            by_contra hnot
            have hxw4 : q.w x ≤ 4 := by have := q.w_ne5 x; simp only [Hv, mem_filter, mem_univ, true_and] at hnot; omega
            have hge : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ q.Lg := fun y hy => by
              have hxy : x ≤ y := by
                simp only [mem_insert, mem_singleton] at hx hy
                rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
              exact mfr ⟨mem_univ _, (q.hw_sort x y hxy).trans hxw4⟩
            have hle := clc hge; rw [show ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 by decide] at hle; omega
          exact (eoscl hsub (by rw [show ({0, 1, 2} : Finset (Fin 6)).card = 3 by decide, hH3])).symm
        have hsumwH : q.w 0 + q.w 1 + q.w 2 = 23 := by
          have hd : Disjoint q.Hv q.Lg := dlp fun c h1 h2 => by
            have := (mfp h1).2; have := (mfp h2).2; omega
          have hu : q.Hv ∪ q.Lg = univ := by
            ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 c; omega
          have hsw := q.sum_w; rw [← hu, sum_union hd] at hsw
          have hswL : ∑ c ∈ q.Lg, q.w c = 12 := by
            calc _ = ∑ _c ∈ q.Lg, 4 := sum_congr rfl fun c hc => (hallL4 c hc).1
              _ = 12 := by simp [hL3]
          rw [hHeavy012, sum_insert (by decide), sum_pair (by decide)] at hsw; omega
        have hw0_ge9 : 9 ≤ q.w 0 := by
          have hsm : q.m 0 + q.m 1 + q.m 2 = 7 := by
            have := q.sum_m_Heavy; rw [hHeavy012, sum_insert (by decide), sum_pair (by decide)] at this; omega
          have hm1 : 2 ≤ q.m 1 := (q.m_ge2_iff 1).mpr (mfp (hHeavy012.symm ▸ by decide : (1 : Fin 6) ∈ q.Hv)).2
          have hm2 : 2 ≤ q.m 2 := (q.m_ge2_iff 2).mpr (mfp (hHeavy012.symm ▸ by decide : (2 : Fin 6) ∈ q.Hv)).2
          have hm0_3 : 3 ≤ q.m 0 := by
            by_contra hlt
            have h02 : q.m 0 = 2 := by have := (q.m_ge2_iff 0).mpr (mfp (hHeavy012.symm ▸ by decide : (0 : Fin 6) ∈ q.Hv)).2; omega
            have h13 : 3 ≤ q.m 1 ∨ 3 ≤ q.m 2 := by omega
            rcases h13 with h | h
            · have := q.hw_eq 1; have := q.ha_le2 1; have := q.hw_eq 0; have := q.ha_le2 0
              have := q.hw_sort 0 1 (by decide); dsimp only [m] at h h02; omega
            · have := q.hw_eq 2; have := q.ha_le2 2; have := q.hw_eq 0; have := q.ha_le2 0
              have := q.hw_sort 0 2 (by decide); dsimp only [m] at h h02; omega
          have := q.hw_eq 0; dsimp only [m] at hm0_3; omega
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]; omega : 0 < (q.P9.erase q.s).card)
        have huP := (mfp (mem_of_mem_erase hu)).1; have hd9 := (mfp (mem_of_mem_erase hu)).2
        have hus := (mem_erase.mp hu).1
        have hexH : ∃ cH ∈ q.Hv, q.w cH ≤ 7 ∧ u ∉ q.S cH := by
          have hw12 : q.w 2 ≤ q.w 1 := q.hw_sort 1 2 (by decide)
          have hw2_6 : 6 ≤ q.w 2 := (mfp (hHeavy012.symm ▸ by decide : (2 : Fin 6) ∈ q.Hv)).2
          by_cases hw2eq6 : q.w 2 = 6
          · have ha2_0 : q.a 2 = 0 := by have := q.hw_eq 2; omega
            exact ⟨2, hHeavy012.symm ▸ by decide, by omega, q.not_mem_S_P9_of_a0 huP hd9 ha2_0⟩
          · have hw1_7 : q.w 1 = 7 ∧ q.w 2 = 7 := by omega
            by_cases huS2 : u ∉ q.S 2
            · exact ⟨2, hHeavy012.symm ▸ by decide, by omega, huS2⟩
            · push Not at huS2
              refine ⟨1, hHeavy012.symm ▸ by decide, by omega, fun huS1 => ?_⟩
              have h2 : 2 ≤ (univ.filter fun y : Fin 6 => u ∈ q.S y).card :=
                (card_pair (by decide : (1 : Fin 6) ≠ 2)).symm.trans_le (clc fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              rw [q.inS_card u] at h2; have := q.d4_d3_of_P9 huP hd9; omega
        obtain ⟨cH, hcHH, hwcH7, hu_notS⟩ := hexH
        have hAcH0 := hH0 cH hcHH
        have hu_notA : u ∉ q.A cH := fun h => by have := card_pos.mpr ⟨u, h⟩; omega
        have havH := q.avail_ge_sub u cH hu_notS
        have hroom : (q.A cH).card + 1 ≤ q.cap cH := by dsimp only [cap]; omega
        have hsw := q.swap_nat huP (hsubL (mem_erase.mpr ⟨hus, huP⟩)) (by omega) hu_notA hroom
        have := hav9L u hu; rw [hcA22, q.hcAv] at hsw; omega
      ·
        have hL2 : q.Lg.card = 2 := by omega
        have hH4 : q.Hv.card = 4 := by have := q.light_heavy_card; omega
        have hsumH_le4 : ∑ cH ∈ q.Hv, (q.A cH).card ≤ 4 := by omega
        obtain ⟨v8, hv8⟩ := card_pos.mp (by rw [hP5.2.2.1]; omega : 0 < q.P8.card)
        have hv8P := (mfp hv8).1; have hd8 := (mfp hv8).2
        have hv8s : v8 ≠ q.s := fun h => by rw [h] at hd8; omega
        have hH_notAv8 : ∀ cH ∈ q.Hv, v8 ∉ q.A cH := fun cH hcHH hv8H => by
          have hdisj : Disjoint q.Lg {cH} :=
            disjoint_singleton_right.mpr fun h => by have := (mfp h).2; have := (mfp hcHH).2; omega
          have hsub : q.Lg ∪ {cH} ⊆ univ.filter fun y => v8 ∈ q.A y := union_subset
            (fun y hy => mfr ⟨mem_univ _, (hb3_of_mem y (hallL_inR y hy) (hallL4 y hy).1).2.1 (mem_erase.mpr ⟨hv8s, hv8P⟩)⟩)
            (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hv8H⟩)
          have hle := clc hsub
          rw [cuod hdisj, card_singleton, hL2, q.hAdeg v8 hv8P, if_neg hv8s] at hle
          dsimp only [d2] at hd8; omega
        have hH_ge2_of_notSv8 : ∀ cH ∈ q.Hv, v8 ∉ q.S cH → 2 ≤ (q.A cH).card := fun cH hcHH hv8S => by
          have ⟨hm2, _, _, hcap4⟩ := hHeavy_m2_of_L2 hL2 cH hcHH
          have hne : cH ≠ cL := fun h => by subst h; have := (mfp hcHH).2; omega
          have hadd := q.avail_add_avail v8 hne hv8S (q.not_mem_S_P8_of_b0 hv8P hd8 (hallL4 cL (mfr ⟨mem_univ _, by omega⟩)).2)
          have hmL : q.m cL = 1 := (q.m_eq1_iff cL).mpr (by omega)
          have havL4 := hav8L v8 hv8
          rw [hm2, hmL] at hadd
          by_contra hlt
          have hsw := q.swap_nat hv8P (hsubL (mem_erase.mpr ⟨hv8s, hv8P⟩)) (by omega) (hH_notAv8 cH hcHH) (by omega)
          rw [hcA22, q.hcAv] at hsw; omega
        let Hout := q.Hv.filter fun cH => v8 ∉ q.S cH
        let Hin := q.Hv.filter fun cH => v8 ∈ q.S cH
        have hHin_le2 : Hin.card ≤ 2 := by
          have h2 : (univ.filter fun y : Fin 6 => v8 ∈ q.S y).card = 2 := by
            rw [q.inS_card v8]; have := q.d4_d3_of_P8 hv8P hd8; omega
          exact (clc fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩).trans (by omega)
        have hHsp := cfacfn (s := q.Hv) (p := fun cH => v8 ∈ q.S cH)
        have hHout_ge2 : 2 ≤ Hout.card := by dsimp only [Hout, Hin] at *; omega
        have hsum_out : 2 * Hout.card ≤ ∑ cH ∈ Hout, (q.A cH).card :=
          calc _ = ∑ _cH ∈ Hout, 2 := by simp [mul_comm]
            _ ≤ _ := sum_le_sum fun cH hcH => hH_ge2_of_notSv8 cH (mfp hcH).1 (mfp hcH).2
        have hsum_split : (∑ cH ∈ Hin, (q.A cH).card) + (∑ cH ∈ Hout, (q.A cH).card) = ∑ cH ∈ q.Hv, (q.A cH).card := by
          have hd : Disjoint Hin Hout := dlp fun x h1 h2 => (mfp h2).2 (mfp h1).2
          have hu : Hin ∪ Hout = q.Hv := by
            ext x; simp only [Hin, Hout, mem_union, mem_filter]; by_cases h : v8 ∈ q.S x <;> tauto
          rw [← sum_union hd, hu]
        have hHin_eq2 : Hin.card = 2 := by
          have hHsp' : Hin.card + Hout.card = q.Hv.card := hHsp
          omega
        have hHin_zero : ∀ cH ∈ Hin, (q.A cH).card = 0 := fun cH hcH => by
          have hle := single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) hcH; omega
        have hHin_w7 : ∀ cH ∈ Hin, q.w cH ≤ 7 := fun cH hcH => by
          have hcHH := (mfp hcH).1; have hv8S := (mfp hcH).2
          have ⟨hm2, _, hw8, _⟩ := hHeavy_m2_of_L2 hL2 cH hcHH
          have hbne : q.b cH ≠ 0 := fun h0 => q.not_mem_S_P8_of_b0 hv8P hd8 h0 hv8S
          have := q.hw_eq cH; dsimp only [m] at hm2; omega
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]; omega : 0 < (q.P9.erase q.s).card)
        have huP := (mfp (mem_of_mem_erase hu)).1; have hd9 := (mfp (mem_of_mem_erase hu)).2
        have hus := (mem_erase.mp hu).1
        obtain ⟨c1, c2, hc12, hHin_eq⟩ := card_eq_two.mp hHin_eq2
        have hc1in : c1 ∈ Hin := hHin_eq.symm ▸ mem_insert_self c1 {c2}
        have hc2in : c2 ∈ Hin := hHin_eq.symm ▸ mem_insert_of_mem (mem_singleton_self c2)
        have hex_notS : ∃ cH ∈ Hin, u ∉ q.S cH := by
          by_cases h1 : u ∉ q.S c1
          · exact ⟨c1, hc1in, h1⟩
          · push Not at h1
            refine ⟨c2, hc2in, fun h2 => ?_⟩
            have hge2 : 2 ≤ (univ.filter fun y : Fin 6 => u ∈ q.S y).card :=
              (card_pair hc12).symm.trans_le (clc fun y hy => by
                simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
            rw [q.inS_card u] at hge2; have := q.d4_d3_of_P9 huP hd9; omega
        obtain ⟨cH, hcHin, hu_notS⟩ := hex_notS
        have hAcH0 := hHin_zero cH hcHin
        have hu_notA : u ∉ q.A cH := fun h => by have := card_pos.mpr ⟨u, h⟩; omega
        have hwcH7 := hHin_w7 cH hcHin
        have havH := q.avail_ge_sub u cH hu_notS
        have hroom : (q.A cH).card + 1 ≤ q.cap cH := by dsimp only [cap]; omega
        have hsw := q.swap_nat huP (hsubL (mem_erase.mpr ⟨hus, huP⟩)) (by omega) hu_notA hroom
        have := hav9L u hu; rw [hcA22, q.hcAv] at hsw; omega
private lemma stuck_light_lb {R : Finset (Fin 6)} {c : Fin 6} {b : ℕ}
    (hb_lt : b < (q.A c).card) {v : Fin 13} (hvA : v ∈ q.A c)
    (hvb : q.av v c + 1 ≤ q.dR R v + b)
    {cL : Fin 6} (hcL : q.w cL ≤ 4) (hvSL : v ∉ q.S cL) (hvnot : v ∉ q.A cL) :
    (q.dR R v = 1 → q.d2 v = 9 → False) ∧
    (q.dR R v = 1 → q.d2 v = 8 → (q.A cL).card = 4 ∧ ((q.A c).card ≤ 4 → q.w cL = 4)) ∧
    (q.dR R v = 2 → q.d2 v = 9 → (q.A cL).card = 4 ∧ ((q.A c).card ≤ 4 → q.w cL = 4)) ∧
    (q.dR R v = 2 → q.d2 v = 8 → 3 ≤ (q.A cL).card ∧ (q.w cL = 3 → (q.A cL).card = 4)) ∧
    (q.dR R v = 3 → q.d2 v = 9 → 3 ≤ (q.A cL).card ∧ (q.w cL = 3 → (q.A cL).card = 4)) := by
  have hvP := q.hAsub c hvA
  have hAc_le5 : (q.A c).card ≤ 5 := (clc (q.hAsub c)).trans (by rw [q.hP5])
  have hAcL_le4 : (q.A cL).card ≤ 4 := by
    have hsub : q.A cL ⊆ q.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), q.hAsub cL hu⟩
    exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
  have havL := q.avail_ge_sub v cL hvSL
  have h8 : 8 ≤ q.d2 v := (mfp hvP).2
  have hroom : (q.A cL).card + 1 ≤ q.cap cL := by dsimp only [cap]; omega
  have hsw := q.swap_nat hvP hvA (by omega) hvnot hroom
  have hcA_rng : 20 ≤ q.cA ∧ q.cA ≤ 22 := by rcases q.cA_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hcAv21 := q.hcAv
  refine ⟨fun h1 h9 => ?_, fun h1 h8' => ?_, fun h2 h9 => ?_, fun h2 h8' => ?_, fun h3 h9 => ?_⟩
  · have hpos := q.hAval c v hvA; rw [hcAv21] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
  · have hpos := q.hAval c v hvA; rw [hcAv21] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;>
      exact ⟨by omega, fun h4 => by have := q.hw_ge3 cL; omega⟩
  · have hpos := q.hAval c v hvA; rw [hcAv21] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;>
      exact ⟨by omega, fun h4 => by have := q.hw_ge3 cL; omega⟩
  · have hpos := q.hAval c v hvA; rw [hcAv21] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> exact ⟨by omega, fun hw3 => by omega⟩
  · have hpos := q.hAval c v hvA; rw [hcAv21] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> exact ⟨by omega, fun hw3 => by omega⟩
private lemma light_swap_from_4 {c₁ c₂ : Fin 6} (hw1 : q.w c₁ = 4) (hA1 : (q.A c₁).card = 4)
    (_hc2L : q.w c₂ ≤ 4) :
    (q.w c₂ = 3 → (∃ u ∈ q.P9, u ∈ q.A c₁ ∧ u ∉ q.A c₂) → 3 ≤ (q.A c₂).card) ∧
    (q.w c₂ = 4 → (∃ v ∈ q.P8, v ∈ q.A c₁ ∧ v ∉ q.A c₂) →
      1 ≤ (q.A c₂).card ∧ (q.cA = 22 → 2 ≤ (q.A c₂).card)) := by
  have hm1 : q.m c₁ = 1 := (q.m_eq1_iff c₁).mpr (by omega)
  constructor
  · rintro hw2 ⟨u, hu9, hu1, hu2⟩
    have huP := (mfp hu9).1; have hd9 := (mfp hu9).2
    have ha2 : q.a c₂ = 0 := by have := q.hw_eq c₂; omega
    have hu_notS2 := q.not_mem_S_P9_of_a0 huP hd9 ha2
    have hav2 := q.avail_ge_sub u c₂ hu_notS2
    have hav1 := q.avail_le_d2_add_m_mul_d34 (q.not_mem_S_of_mem_A hu1)
    have h43 := q.d4_d3_of_P9 huP hd9
    have hAc2_le4 : (q.A c₂).card ≤ 4 := by
      have hsub : q.A c₂ ⊆ q.P.erase u := fun x hx => mem_erase.mpr ⟨fun h => hu2 (h ▸ hx), q.hAsub c₂ hx⟩
      exact (clc hsub).trans (by rw [ceom huP, q.hP5])
    have hroom : (q.A c₂).card + 1 ≤ q.cap c₂ := by dsimp only [cap]; omega
    have hsw := q.swap_nat huP hu1 (by omega) hu2 hroom
    rw [hm1] at hav1; rw [q.hcAv] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
  · rintro hw2 ⟨v, hv8, hv1, hv2⟩
    have hvP := (mfp hv8).1; have hd8 := (mfp hv8).2
    have hb2 : q.b c₂ = 0 := by have := q.hw_eq c₂; omega
    have hv_notS2 := q.not_mem_S_P8_of_b0 hvP hd8 hb2
    have hav2 := q.avail_ge_sub v c₂ hv_notS2
    have hav1 := q.avail_le_d2_add_m_mul_d34 (q.not_mem_S_of_mem_A hv1)
    have h43 := q.d4_d3_of_P8 hvP hd8
    have hAc2_le4 : (q.A c₂).card ≤ 4 := by
      have hsub : q.A c₂ ⊆ q.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hv2 (h ▸ hx), q.hAsub c₂ hx⟩
      exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
    have hroom : (q.A c₂).card + 1 ≤ q.cap c₂ := by dsimp only [cap]; omega
    have hsw := q.swap_nat hvP hv1 (by omega) hv2 hroom
    rw [hm1] at hav1; rw [q.hcAv] at hsw
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> exact ⟨by omega, fun h22 => by omega⟩
private lemma R_empty_of_Light4 {R : Finset (Fin 6)}
    (hstuck : ∀ c ∈ R, ¬ q.CanLast R c) (hL4 : q.Lg.card = 4) : R = ∅ := by
  by_contra hne
  obtain ⟨c, hcR⟩ := nonempty_iff_ne_empty.mpr hne
  have hR_heavy := q.no_light_in_R hstuck
  have hP5 := q.P5_facts
  have hH2 : q.Hv.card = 2 := by have := q.light_heavy_card; omega
  have hR_subH : R ⊆ q.Hv := fun x hx => mfr ⟨mem_univ _, hR_heavy x hx⟩
  have hdegR_le2 : ∀ v : Fin 13, q.dR R v ≤ 2 := fun v =>
    (clc ((fs _ _).trans hR_subH)).trans (by omega)
  have hsumHL : (∑ x ∈ q.Hv, (q.A x).card) + ∑ x ∈ q.Lg, (q.A x).card = 12 := by
    have hd : Disjoint q.Hv q.Lg := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    have hu : q.Hv ∪ q.Lg = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 x; omega
    have h12 := q.sum_Ac_eq12; rw [← hu, sum_union hd] at h12; exact h12
  have hHeavy01 : q.Hv = {0, 1} := by
    have hsub : ({0, 1} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
      by_contra hnot
      have hxw4 : q.w x ≤ 4 := by have := q.w_ne5 x; simp only [Hv, mem_filter, mem_univ, true_and] at hnot; omega
      have hge : ({1, 2, 3, 4, 5} : Finset (Fin 6)) ⊆ q.Lg := fun y hy => by
        have hxy : x ≤ y := by
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> decide
        exact mfr ⟨mem_univ _, (q.hw_sort x y hxy).trans hxw4⟩
      have hle := clc hge; rw [show ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 by decide] at hle; omega
    exact (eoscl hsub (by rw [show ({0, 1} : Finset (Fin 6)).card = 2 by decide, hH2])).symm
  have hw0_ge10 : 10 ≤ q.w 0 := by
    have hswL : ∑ x ∈ q.Lg, q.w x ≤ 16 :=
      calc _ ≤ ∑ _x ∈ q.Lg, 4 := sum_le_sum fun x hx => (mfp hx).2
        _ = 16 := by simp [hL4]
    have hd : Disjoint q.Hv q.Lg := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    have hu : q.Hv ∪ q.Lg = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 x; omega
    have hsw := q.sum_w; rw [← hu, sum_union hd, hHeavy01, sum_pair (by decide)] at hsw
    have := q.hw_sort 0 1 (by decide); omega
  have hA0_le2 : (q.A 0).card ≤ 2 := (q.hAcap 0).trans (by omega)
  have hno_P9_deg1 : ∀ x ∈ R, ∀ b < (q.A x).card, ∀ v ∈ q.A x,
      q.av v x + 1 ≤ q.dR R v + b → q.d2 v = 9 → q.dR R v ≠ 1 := fun x hxR b hb v hvA hvb hd9 hdeg1 => by
    have hvP := q.hAsub x hvA
    have hLout3 : 3 ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card := by
      have := (q.Lout_card_ge hvP).1 hd9; omega
    have hall : ∀ cL ∈ q.Lg.filter (fun cL => v ∉ q.S cL), v ∈ q.A cL := fun cL hcL => by
      by_contra hvnot
      exact (q.stuck_light_lb hb hvA hvb (mfp (mfp hcL).1).2 (mfp hcL).2 hvnot).1 hdeg1 hd9
    have hdisj : Disjoint (q.Lg.filter fun cL => v ∉ q.S cL) {x} :=
      disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy x hxR; omega
    have hsub : (q.Lg.filter fun cL => v ∉ q.S cL) ∪ {x} ⊆ univ.filter fun y => v ∈ q.A y :=
      union_subset (fun y hy => mfr ⟨mem_univ _, hall y hy⟩)
        (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hvA⟩)
    have hle := clc hsub
    rw [cuod hdisj, card_singleton, q.hAdeg v hvP] at hle
    dsimp only [d2] at hd9; split_ifs at hle <;> omega
  have hAc_le4_all : ∀ x ∈ R, (q.A x).card ≤ 4 := fun x hxR => by
    by_contra hgt
    have hAx5 : (q.A x).card = 5 := by have := (clc (q.hAsub x)).trans (by rw [q.hP5]); omega
    have hx1 : x = 1 := by
      have hxH := hR_subH hxR; rw [hHeavy01] at hxH; simp only [mem_insert, mem_singleton] at hxH
      rcases hxH with rfl | rfl; omega; rfl
    have hwx7 : q.w 1 ≤ 7 := by have := q.hAcap x; rw [hAx5] at this; rw [hx1] at this; omega
    have hw0_12 : 12 ≤ q.w 0 := by
      have hswL : ∑ y ∈ q.Lg, q.w y ≤ 16 :=
        calc _ ≤ ∑ _y ∈ q.Lg, 4 := sum_le_sum fun y hy => (mfp hy).2
          _ = 16 := by simp [hL4]
      have hd : Disjoint q.Hv q.Lg := dlp fun y h1 h2 => by
        have := (mfp h1).2; have := (mfp h2).2; omega
      have hu : q.Hv ∪ q.Lg = univ := by
        ext y; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 y; omega
      have hsw := q.sum_w; rw [← hu, sum_union hd, hHeavy01, sum_pair (by decide)] at hsw; omega
    have h0notR : (0 : Fin 6) ∉ R := fun h0R => by have := q.w_le11_of_A_ne (q.A_nonempty_of_stuck h0R (hstuck 0 h0R)); omega
    have hReq : R = {1} := by
      ext y; simp only [mem_singleton]; constructor
      · intro hy; have hyH := hR_subH hy; rw [hHeavy01] at hyH; simp only [mem_insert, mem_singleton] at hyH
        rcases hyH with rfl | rfl; exact absurd hy h0notR; rfl
      · rintro rfl; exact hx1 ▸ hxR
    obtain ⟨b, hb, hb_ge⟩ := q.stuck_witness hxR (hstuck x hxR)
    let Bc := (q.A x).filter fun v => q.av v x + 1 ≤ q.dR R v + b
    have hBc_sub : Bc ⊆ q.P8 := fun v hv => by
      have hvA := (mfp hv).1; have hvb := (mfp hv).2; have hvP := q.hAsub x hvA
      rcases hP5.1 v hvP with hd8 | hd9
      · exact mfr ⟨hvP, hd8⟩
      · exfalso; refine hno_P9_deg1 x hxR b hb v hvA hvb hd9 ?_
        dsimp only [dR]; rw [hReq, filter_singleton, if_pos (hx1 ▸ hvA), card_singleton]
    have hBc_le2 : Bc.card ≤ 2 := (clc hBc_sub).trans (by rw [hP5.2.2.1])
    have hb_le1 : b ≤ 1 := by change b + 1 ≤ Bc.card at hb_ge; omega
    obtain ⟨v8, hv8B⟩ := card_pos.mp (by change b + 1 ≤ Bc.card at hb_ge; omega : 0 < Bc.card)
    have hv8A := (mfp hv8B).1; have hvb := (mfp hv8B).2
    have hv8P := q.hAsub x hv8A; have hd8 := (mfp (hBc_sub hv8B)).2
    have hdeg1 : q.dR R v8 = 1 := by dsimp only [dR]; rw [hReq, filter_singleton, if_pos (hx1 ▸ hv8A), card_singleton]
    have hLout2 : 2 ≤ (q.Lg.filter fun cL => v8 ∉ q.S cL).card := by
      have := (q.Lout_card_ge hv8P).2 hd8; omega
    have hex_miss : ∃ cL ∈ q.Lg, v8 ∉ q.S cL ∧ v8 ∉ q.A cL := by
      by_contra hall; push Not at hall
      have hdisj : Disjoint (q.Lg.filter fun cL => v8 ∉ q.S cL) {x} :=
        disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy x hxR; omega
      have hsub : (q.Lg.filter fun cL => v8 ∉ q.S cL) ∪ {x} ⊆ univ.filter fun y => v8 ∈ q.A y :=
        union_subset (fun y hy => mfr ⟨mem_univ _, hall y (mfp hy).1 (mfp hy).2⟩)
          (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hv8A⟩)
      have hle := clc hsub
      have hv8s : v8 ≠ q.s := fun h => by rw [h] at hd8; omega
      rw [cuod hdisj, card_singleton, q.hAdeg v8 hv8P, if_neg hv8s] at hle
      dsimp only [d2] at hd8; omega
    obtain ⟨cL, hcL, hv8S, hv8not⟩ := hex_miss
    have havL := q.avail_ge_sub v8 cL hv8S
    have hAcL4 : (q.A cL).card ≤ 4 := by
      have hsub : q.A cL ⊆ q.P.erase v8 := fun u hu => mem_erase.mpr ⟨fun h => hv8not (h ▸ hu), q.hAsub cL hu⟩
      exact (clc hsub).trans (by rw [ceom hv8P, q.hP5])
    have hsw := q.swap_nat hv8P hv8A (by have := (mfp hcL).2; omega) hv8not (by dsimp only [cap]; have := (mfp hcL).2; omega)
    rw [q.hcAv] at hsw; have := (mfp hcL).2
    rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
  have hno_two_L4 : ∀ cL₁ cL₂ : Fin 6, cL₁ ≠ cL₂ → cL₁ ∈ q.Lg → cL₂ ∈ q.Lg →
      q.w cL₁ = 4 → q.w cL₂ = 4 → (q.A cL₁).card = 4 → (q.A cL₂).card = 4 →
      2 ≤ ∑ x ∈ q.Hv, (q.A x).card → False := fun cL₁ cL₂ hne12 h1L h2L hw1 hw2 hA1 hA2 hsumH2 => by
    let Lrem := (q.Lg.erase cL₁).erase cL₂
    have hLrem2 : Lrem.card = 2 := by
      rw [ceom (mem_erase.mpr ⟨hne12.symm, h2L⟩), ceom h1L, hL4]
    have hsum_rem : ∑ y ∈ Lrem, (q.A y).card ≤ 2 := by
      have h1 : ∑ y ∈ q.Lg, (q.A y).card = (q.A cL₁).card + (q.A cL₂).card + ∑ y ∈ Lrem, (q.A y).card := by
        have ha1 := add_sum_erase q.Lg (fun y => (q.A y).card) h1L
        have ha2 := add_sum_erase (q.Lg.erase cL₁) (fun y => (q.A y).card) (mem_erase.mpr ⟨hne12.symm, h2L⟩)
        dsimp only [Lrem]; omega
      omega
    obtain ⟨cL₃, cL₄, hne34, hLrem_eq⟩ := card_eq_two.mp hLrem2
    have h3L : cL₃ ∈ q.Lg := mem_of_mem_erase (mem_of_mem_erase (hLrem_eq.symm ▸ mem_insert_self cL₃ {cL₄}))
    have h4L : cL₄ ∈ q.Lg := mem_of_mem_erase (mem_of_mem_erase (hLrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self cL₄)))
    have hsum34 : (q.A cL₃).card + (q.A cL₄).card ≤ 2 := by
      rw [hLrem_eq, sum_pair hne34] at hsum_rem; exact hsum_rem
    have hP9_cap1 : 2 ≤ (q.P9 ∩ q.A cL₁).card := by
      have hsub : q.A cL₁ \ q.P8 ⊆ q.P9 ∩ q.A cL₁ := fun v hv => by
        obtain ⟨hv1, hv8⟩ := mem_sdiff.mp hv; have hvP := q.hAsub cL₁ hv1
        rcases hP5.1 v hvP with hd8 | hd9
        · exact absurd (mfr ⟨hvP, hd8⟩) hv8
        · exact mem_inter.mpr ⟨mfr ⟨hvP, hd9⟩, hv1⟩
      have hle := clc hsub
      have hsd := csaci (q.A cL₁) q.P8
      have hi : (q.A cL₁ ∩ q.P8).card ≤ 2 := (clc inter_subset_right).trans (by rw [hP5.2.2.1])
      omega
    have hno_w3_le1 : ∀ cL' ∈ ({cL₃, cL₄} : Finset (Fin 6)), q.w cL' = 3 → (q.A cL').card ≤ 1 → False := fun cL' _ hw3 hle1 => by
      have hex : ∃ u ∈ q.P9, u ∈ q.A cL₁ ∧ u ∉ q.A cL' := by
        by_contra hall; push Not at hall
        have hsub : q.P9 ∩ q.A cL₁ ⊆ q.A cL' := fun u hu => hall u (mem_inter.mp hu).1 (mem_inter.mp hu).2
        have := clc hsub; omega
      have := (q.light_swap_from_4 hw1 hA1 (by omega)).1 hw3 hex; omega
    have hP8_cap1 : 1 ≤ (q.P8 ∩ q.A cL₁).card := by
      have hsub : q.A cL₁ \ q.P9 ⊆ q.P8 ∩ q.A cL₁ := fun v hv => by
        obtain ⟨hv1, hv9⟩ := mem_sdiff.mp hv; have hvP := q.hAsub cL₁ hv1
        rcases hP5.1 v hvP with hd8 | hd9
        · exact mem_inter.mpr ⟨mfr ⟨hvP, hd8⟩, hv1⟩
        · exact absurd (mfr ⟨hvP, hd9⟩) hv9
      have hle := clc hsub
      have hsd := csaci (q.A cL₁) q.P9
      have hi : (q.A cL₁ ∩ q.P9).card ≤ 3 := (clc inter_subset_right).trans (by rw [hP5.2.1])
      omega
    have hno_w4_0 : ∀ cL' ∈ ({cL₃, cL₄} : Finset (Fin 6)), q.w cL' = 4 → (q.A cL').card = 0 → False := fun cL' _ hw4' h0 => by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (q.P8 ∩ q.A cL₁).card)
      have hvnot : v ∉ q.A cL' := fun h => by have := card_pos.mpr ⟨v, h⟩; omega
      have := (q.light_swap_from_4 hw1 hA1 (by omega)).2 hw4' ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2, hvnot⟩; omega
    rcases q.cA_cases with ⟨hw5_3, _⟩ | ⟨hw5_4, hcA22⟩
    ·
      have h5L : (5 : Fin 6) ∈ q.Lg := mfr ⟨mem_univ _, by omega⟩
      have h5rem : (5 : Fin 6) ∈ ({cL₃, cL₄} : Finset (Fin 6)) := by
        rw [← hLrem_eq]; exact mem_erase.mpr ⟨fun h => by rw [h] at hw5_3; omega, mem_erase.mpr ⟨fun h => by rw [h] at hw5_3; omega, h5L⟩⟩
      by_cases hA5_1 : (q.A 5).card ≤ 1
      · exact hno_w3_le1 5 h5rem hw5_3 hA5_1
      · have hA5_2 : (q.A 5).card = 2 := by
          simp only [mem_insert, mem_singleton] at h5rem; rcases h5rem with rfl | rfl <;> omega
        have hex0 : ∃ cL' ∈ ({cL₃, cL₄} : Finset (Fin 6)), cL' ∈ q.Lg ∧ (q.A cL').card = 0 := by
          simp only [mem_insert, mem_singleton] at h5rem
          rcases h5rem with rfl | rfl
          · exact ⟨cL₄, by simp, h4L, by omega⟩
          · exact ⟨cL₃, by simp, h3L, by omega⟩
        obtain ⟨cL', hcL'm, hcL'L, h0⟩ := hex0
        have hw34 : q.w cL' = 3 ∨ q.w cL' = 4 := by have := q.hw_ge3 cL'; have := (mfp hcL'L).2; omega
        rcases hw34 with hw3' | hw4'
        · exact hno_w3_le1 cL' hcL'm hw3' (by omega)
        · exact hno_w4_0 cL' hcL'm hw4' h0
    ·
      have hw3_4 : q.w cL₃ = 4 := by have := q.hw_sort cL₃ 5 (by omega); have := (mfp h3L).2; omega
      have hw4_4 : q.w cL₄ = 4 := by have := q.hw_sort cL₄ 5 (by omega); have := (mfp h4L).2; omega
      obtain ⟨v1, hv1⟩ := card_pos.mp (by omega : 0 < (q.P8 ∩ q.A cL₁).card)
      have hv1_8 := (mem_inter.mp hv1).1; have hv1_A1 := (mem_inter.mp hv1).2
      have hv1P := (mfp hv1_8).1; have hd8 := (mfp hv1_8).2
      have hv1s : v1 ≠ q.s := fun h => by rw [h] at hd8; omega
      have hnot_both : ¬ (v1 ∈ q.A cL₃ ∧ v1 ∈ q.A cL₄) := fun ⟨h3, h4⟩ => by
        have h13 : cL₁ ≠ cL₃ := fun h => (mem_erase.mp (mem_of_mem_erase (hLrem_eq.symm ▸ mem_insert_self cL₃ {cL₄}))).1 h.symm
        have h14 : cL₁ ≠ cL₄ := fun h => (mem_erase.mp (mem_of_mem_erase (hLrem_eq.symm ▸ mem_insert_of_mem (mem_singleton_self cL₄)))).1 h.symm
        have hsub : ({cL₁, cL₃, cL₄} : Finset (Fin 6)) ⊆ univ.filter fun y => v1 ∈ q.A y := fun y hy => by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
        have hc3 : ({cL₁, cL₃, cL₄} : Finset (Fin 6)).card = 3 := by
          rw [card_insert_of_notMem (by simp [h13, h14]), card_pair hne34]
        have hle := hc3.symm.trans_le (clc hsub)
        rw [q.hAdeg v1 hv1P, if_neg hv1s] at hle; dsimp only [d2] at hd8; omega
      by_cases h3_le1 : (q.A cL₃).card ≤ 1
      · by_cases h4_le1 : (q.A cL₄).card ≤ 1
        · by_cases hv1_3 : v1 ∉ q.A cL₃
          · have := (q.light_swap_from_4 hw1 hA1 (by omega)).2 hw3_4 ⟨v1, hv1_8, hv1_A1, hv1_3⟩; omega
          · push Not at hv1_3
            have hv1_4 : v1 ∉ q.A cL₄ := fun h4 => hnot_both ⟨hv1_3, h4⟩
            have := (q.light_swap_from_4 hw1 hA1 (by omega)).2 hw4_4 ⟨v1, hv1_8, hv1_A1, hv1_4⟩; omega
        · exact hno_w4_0 cL₃ (by simp) hw3_4 (by omega)
      · exact hno_w4_0 cL₄ (by simp) hw4_4 (by omega)
  obtain ⟨b, hb_lt, hb_ge⟩ := q.stuck_witness hcR (hstuck c hcR)
  let Bc := (q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b
  have hAc_le4 := hAc_le4_all c hcR
  have hBc_ne : Bc.Nonempty := card_pos.mp (by change b + 1 ≤ Bc.card at hb_ge; omega)
  by_cases hdeg2_ex : ∃ v ∈ Bc, q.dR R v = 2
  · obtain ⟨v, hvB, hdeg2⟩ := hdeg2_ex
    have hvA := (mfp hvB).1; have hvb := (mfp hvB).2; have hvP := q.hAsub c hvA
    have hReqH : R = q.Hv := eoscl hR_subH (by
      have h2 : 2 ≤ R.card := hdeg2 ▸ clc (fs _ _); omega)
    have hsumH2 : 2 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
      have h0R : (0 : Fin 6) ∈ R := by rw [hReqH, hHeavy01]; decide
      have h1R : (1 : Fin 6) ∈ R := by rw [hReqH, hHeavy01]; decide
      have h0p : 1 ≤ (q.A 0).card := card_pos.mpr (q.A_nonempty_of_stuck h0R (hstuck 0 h0R))
      have h1p : 1 ≤ (q.A 1).card := card_pos.mpr (q.A_nonempty_of_stuck h1R (hstuck 1 h1R))
      rw [hHeavy01, sum_pair (by decide)]; omega
    rcases hP5.1 v hvP with hd8 | hd9
    ·
      have hv_notAL : ∀ cL ∈ q.Lg, v ∉ q.A cL := fun cL hcL hvL => by
        have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
        have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {cL} :=
          disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcL).2; omega
        have hsub : (R.filter fun x => v ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v ∈ q.A x :=
          union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
            (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
        have hle := clc hsub
        rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle
        dsimp only [dR, d2] at hdeg2 hd8; omega
      let Lout := q.Lg.filter fun cL => v ∉ q.S cL
      let Lin := q.Lg.filter fun cL => v ∈ q.S cL
      have hLsp : Lin.card + Lout.card = 4 := by
        have := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.S cL)
        dsimp only [Lin, Lout]; omega
      have hLout_ge2 : 2 ≤ Lout.card := by have := (q.Lout_card_ge hvP).2 hd8; dsimp only [Lout]; omega
      have hall_ge3 : ∀ cL ∈ Lout, 3 ≤ (q.A cL).card ∧ (q.w cL = 3 → (q.A cL).card = 4) := fun cL hcL =>
        (q.stuck_light_lb hb_lt hvA hvb (mfp (mfp hcL).1).2 (mfp hcL).2
          (hv_notAL cL (mfp hcL).1)).2.2.2.1 hdeg2 hd8
      have hsum_out : 3 * Lout.card ≤ ∑ cL ∈ Lout, (q.A cL).card :=
        calc _ = ∑ _cL ∈ Lout, 3 := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun cL hcL => (hall_ge3 cL hcL).1
      have hsumL_le10 : ∑ cL ∈ q.Lg, (q.A cL).card ≤ 10 := by omega
      have hLout_le3 : Lout.card ≤ 3 := by
        have hle := sum_le_sum_of_subset (f := fun cL => (q.A cL).card) (fs (fun cL => v ∉ q.S cL) q.Lg)
        dsimp only [Lout] at hsum_out hle ⊢; omega
      by_cases hLout3 : Lout.card = 3
      ·
        have hLin1 : Lin.card = 1 := by omega
        obtain ⟨cL4, hcL4eq⟩ := card_eq_one.mp hLin1
        have hcL4m : cL4 ∈ Lin := hcL4eq.symm ▸ mem_singleton_self cL4
        have hcL4L := (mfp hcL4m).1; have hvSL4 := (mfp hcL4m).2
        have hw3_4 : q.w cL4 = 3 := q.w_eq3_of_mem_S_light_P8 hvP hd8 (mfp hcL4L).2 hvSL4
        have ha4_0 : q.a cL4 = 0 := by have := q.hw_eq cL4; omega
        have hsum_sp : (∑ cL ∈ Lin, (q.A cL).card) + (∑ cL ∈ Lout, (q.A cL).card) = ∑ cL ∈ q.Lg, (q.A cL).card := by
          have hd : Disjoint Lin Lout := dlp fun x h1 h2 => (mfp h2).2 (mfp h1).2
          have hu : Lin ∪ Lout = q.Lg := by ext x; simp only [Lin, Lout, mem_union, mem_filter]; by_cases h : v ∈ q.S x <;> tauto
          rw [← sum_union hd, hu]
        have hAcL4_le1 : (q.A cL4).card ≤ 1 := by rw [hcL4eq, sum_singleton] at hsum_sp; omega
        obtain ⟨cL1, hcL1⟩ := card_pos.mp (by omega : 0 < Lout.card)
        have hcL1L := (mfp hcL1).1
        have hAcL1_ge3 := (hall_ge3 cL1 hcL1).1
        have hP9_cap : 2 ≤ (q.P9 ∩ q.A cL1).card := by
          have hsub : q.A cL1 \ (q.P8.erase v) ⊆ q.P9 ∩ q.A cL1 := fun u hu => by
            obtain ⟨hu1, hu8⟩ := mem_sdiff.mp hu; have huP := q.hAsub cL1 hu1
            rcases hP5.1 u huP with h8 | h9
            · exact absurd (mem_erase.mpr ⟨fun h => hv_notAL cL1 hcL1L (by rwa [← h]), mfr ⟨huP, h8⟩⟩) hu8
            · exact mem_inter.mpr ⟨mfr ⟨huP, h9⟩, hu1⟩
          have hsd := csaci (q.A cL1) (q.P8.erase v)
          have hi : (q.A cL1 ∩ q.P8.erase v).card ≤ 1 :=
            (clc inter_subset_right).trans (by rw [ceom (mfr ⟨hvP, hd8⟩), hP5.2.2.1])
          have hle := clc hsub; omega
        obtain ⟨u, hu9, hu1, hu4⟩ : ∃ u ∈ q.P9, u ∈ q.A cL1 ∧ u ∉ q.A cL4 := by
          by_contra hall; push Not at hall
          have hsub : q.P9 ∩ q.A cL1 ⊆ q.A cL4 := fun u hu => hall u (mem_inter.mp hu).1 (mem_inter.mp hu).2
          have := clc hsub; omega
        have huP := (mfp hu9).1; have hud9 := (mfp hu9).2
        have hav4 := q.avail_ge_sub u cL4 (q.not_mem_S_P9_of_a0 huP hud9 ha4_0)
        have hav1 := q.avail_le_d2_add_m_mul_d34 (q.not_mem_S_of_mem_A hu1)
        have hm1 : q.m cL1 = 1 := (q.m_eq1_iff cL1).mpr (mfp hcL1L).2
        have h43 := q.d4_d3_of_P9 huP hud9
        have hsw := q.swap_nat huP hu1 (by omega) hu4 (by dsimp only [cap]; omega)
        have hcA20 : q.cA = 20 := by
          rcases q.cA_cases with ⟨_, h⟩ | ⟨hw5_4, _⟩
          · exact h
          · have := q.hw_sort cL4 5 (by omega); omega
        rw [hm1] at hav1; rw [hcA20, q.hcAv] at hsw
        have hw34 : q.w cL1 = 3 ∨ q.w cL1 = 4 := by have := q.hw_ge3 cL1; have := (mfp hcL1L).2; omega
        rcases hw34 with h3 | h4
        · have := (hall_ge3 cL1 hcL1).2 h3; omega
        · omega
      ·
        have hLin2 : Lin.card = 2 := by omega
        obtain ⟨cL3, hcL3m⟩ := card_pos.mp (by omega : 0 < Lin.card)
        have hcL3L := (mfp hcL3m).1; have hvSL3 := (mfp hcL3m).2
        have hw3_3 : q.w cL3 = 3 := q.w_eq3_of_mem_S_light_P8 hvP hd8 (mfp hcL3L).2 hvSL3
        have hm0_3 : 3 ≤ q.m 0 := by have := q.hw_eq 0; have := q.ha_le2 0; dsimp only [m]; omega
        have hvS0 : v ∈ q.S 0 := q.w2min_cover_w3 hw3_3 hm0_3 hvSL3
        have hvA0 : v ∈ q.A 0 := by
          by_contra hnot
          have hsub : R.filter (fun x => v ∈ q.A x) ⊆ {1} := fun x hx => by
            have hxH := hR_subH (mfp hx).1; rw [hHeavy01] at hxH
            simp only [mem_insert, mem_singleton] at hxH ⊢
            rcases hxH with rfl | rfl; exact absurd (mfp hx).2 hnot; rfl
          have hle := clc hsub; dsimp only [dR] at hdeg2; rw [card_singleton] at hle; omega
        exact q.not_mem_S_of_mem_A hvA0 hvS0
    ·
      let Lmiss := q.Lg.filter fun cL => v ∉ q.S cL ∧ v ∉ q.A cL
      have hLout3 : 3 ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card := by
        have := (q.Lout_card_ge hvP).1 hd9; omega
      have hLinA_le1 : (q.Lg.filter fun cL => v ∈ q.A cL).card ≤ 1 := by
        have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) (q.Lg.filter fun cL => v ∈ q.A cL) :=
          dlp fun x h1 h2 => by have := hR_heavy x (mfp h1).1; have := (mfp (mfp h2).1).2; omega
        have hsub : (R.filter fun x => v ∈ q.A x) ∪ (q.Lg.filter fun cL => v ∈ q.A cL) ⊆ univ.filter fun x => v ∈ q.A x :=
          union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
            (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
        have hle := clc hsub
        rw [cuod hdisj, q.hAdeg v hvP] at hle
        dsimp only [dR, d2] at hdeg2 hd9; split_ifs at hle <;> omega
      have hLmiss2 : 2 ≤ Lmiss.card := by
        have hsub : (q.Lg.filter fun cL => v ∉ q.S cL) \ (q.Lg.filter fun cL => v ∈ q.A cL) ⊆ Lmiss := fun x hx => by
          obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
          exact mfr ⟨(mfp h1).1, (mfp h1).2, fun hA => h2 (mfr ⟨(mfp h1).1, hA⟩)⟩
        have hle := clc hsub
        have hsd := csaci (q.Lg.filter fun cL => v ∉ q.S cL) (q.Lg.filter fun cL => v ∈ q.A cL)
        have hi : ((q.Lg.filter fun cL => v ∉ q.S cL) ∩ (q.Lg.filter fun cL => v ∈ q.A cL)).card ≤ 1 :=
          (clc inter_subset_right).trans hLinA_le1
        omega
      obtain ⟨cL₁, hcL1, cL₂, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < Lmiss.card)
      have h1 := (q.stuck_light_lb hb_lt hvA hvb (mfp (mfp hcL1).1).2
        (mfp hcL1).2.1 (mfp hcL1).2.2).2.2.1 hdeg2 hd9
      have h2 := (q.stuck_light_lb hb_lt hvA hvb (mfp (mfp hcL2).1).2
        (mfp hcL2).2.1 (mfp hcL2).2.2).2.2.1 hdeg2 hd9
      exact hno_two_L4 cL₁ cL₂ hne12 (mfp hcL1).1 (mfp hcL2).1 (h1.2 hAc_le4) (h2.2 hAc_le4) h1.1 h2.1 hsumH2
  ·
    push Not at hdeg2_ex
    have hall_deg1 : ∀ v ∈ Bc, q.dR R v = 1 := fun v hv => by
      have h1 := q.degR_pos_of_mem_A hcR (mfp hv).1
      have h2 := hdegR_le2 v; have hne2 := hdeg2_ex v hv; omega
    have hBc_sub8 : Bc ⊆ q.P8 := fun v hv => by
      have hvA := (mfp hv).1; have hvb := (mfp hv).2; have hvP := q.hAsub c hvA
      rcases hP5.1 v hvP with hd8 | hd9
      · exact mfr ⟨hvP, hd8⟩
      · exact absurd (hall_deg1 v hv) (hno_P9_deg1 c hcR b hb_lt v hvA hvb hd9)
    have hBc_le2 : Bc.card ≤ 2 := (clc hBc_sub8).trans (by rw [hP5.2.2.1])
    have hb_eq1 : b = 1 := by
      have hb_le1 : b ≤ 1 := by change b + 1 ≤ Bc.card at hb_ge; omega
      by_contra hne1
      have hb0 : b = 0 := by omega
      obtain ⟨v0, hv0⟩ := hBc_ne
      have hv0A := (mfp hv0).1; have hvb := (mfp hv0).2
      have hpos := q.hAval c v0 hv0A; have h1 := hall_deg1 v0 hv0; dsimp only [av] at hvb; omega
    have hBc_eqP8 : Bc = q.P8 := eoscl hBc_sub8 (by change b + 1 ≤ Bc.card at hb_ge; rw [hP5.2.2.1]; omega)
    have hsumH2 : 2 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
      have hAc2 : 2 ≤ (q.A c).card := by omega
      exact hAc2.trans (single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) (hR_subH hcR))
    obtain ⟨v1, v2, hv12, hP8eq⟩ := card_eq_two.mp hP5.2.2.1
    have hv1B : v1 ∈ Bc := hBc_eqP8.symm ▸ hP8eq.symm ▸ mem_insert_self v1 {v2}
    have hv2B : v2 ∈ Bc := hBc_eqP8.symm ▸ hP8eq.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
    have hv1A := (mfp hv1B).1; have hv1b := (mfp hv1B).2
    have hv2A := (mfp hv2B).1; have hv2b := (mfp hv2B).2
    have hv1P := q.hAsub c hv1A; have hv2P := q.hAsub c hv2A
    have hv1d8 : q.d2 v1 = 8 := (mfp (hBc_sub8 hv1B)).2
    have hv2d8 : q.d2 v2 = 8 := (mfp (hBc_sub8 hv2B)).2
    have hex1 : ∃ cL₁ ∈ q.Lg, v1 ∉ q.S cL₁ ∧ v1 ∉ q.A cL₁ := by
      by_contra hall; push Not at hall
      have hLout2 : 2 ≤ (q.Lg.filter fun cL => v1 ∉ q.S cL).card := by have := (q.Lout_card_ge hv1P).2 hv1d8; omega
      have hdisj : Disjoint (q.Lg.filter fun cL => v1 ∉ q.S cL) {c} :=
        disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
      have hsub : (q.Lg.filter fun cL => v1 ∉ q.S cL) ∪ {c} ⊆ univ.filter fun y => v1 ∈ q.A y :=
        union_subset (fun y hy => mfr ⟨mem_univ _, hall y (mfp hy).1 (mfp hy).2⟩)
          (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hv1A⟩)
      have hle := clc hsub
      have hv1s : v1 ≠ q.s := fun h => by rw [h] at hv1d8; omega
      rw [cuod hdisj, card_singleton, q.hAdeg v1 hv1P, if_neg hv1s] at hle
      dsimp only [d2] at hv1d8; omega
    obtain ⟨cL₁, h1L, hv1S1, hv1not1⟩ := hex1
    have h1prop := (q.stuck_light_lb hb_lt hv1A hv1b (mfp h1L).2 hv1S1 hv1not1).2.1 (hall_deg1 v1 hv1B) hv1d8
    have hA1eq : q.A cL₁ = q.P.erase v1 :=
      eoscl (fun u hu => mem_erase.mpr ⟨fun h => hv1not1 (h ▸ hu), q.hAsub cL₁ hu⟩)
        (by rw [ceom hv1P, q.hP5, h1prop.1])
    have hv2_in1 : v2 ∈ q.A cL₁ := hA1eq.symm ▸ mem_erase.mpr ⟨hv12.symm, hv2P⟩
    have hLout2 : 2 ≤ (q.Lg.filter fun cL => v2 ∉ q.S cL).card := by have := (q.Lout_card_ge hv2P).2 hv2d8; omega
    have her1 : 1 ≤ ((q.Lg.filter fun cL => v2 ∉ q.S cL).erase cL₁).card := by
      by_cases hmem : cL₁ ∈ q.Lg.filter fun cL => v2 ∉ q.S cL
      · rw [ceom hmem]; omega
      · rw [erase_eq_of_notMem hmem]; omega
    obtain ⟨cL₂, hcL2e⟩ := card_pos.mp her1
    have hne21 : cL₂ ≠ cL₁ := (mem_erase.mp hcL2e).1
    have h2L : cL₂ ∈ q.Lg := (mfp (mem_of_mem_erase hcL2e)).1
    have hv2S2 : v2 ∉ q.S cL₂ := (mfp (mem_of_mem_erase hcL2e)).2
    have hv2not2 : v2 ∉ q.A cL₂ := fun hv2A2 => by
      have hc1ne : c ≠ cL₁ := fun h => by have h6 := hR_heavy c hcR; have h4 := (mfp h1L).2; rw [← h] at h4; omega
      have hc2ne : c ≠ cL₂ := fun h => by have h6 := hR_heavy c hcR; have h4 := (mfp h2L).2; rw [← h] at h4; omega
      have hsub : ({c, cL₁, cL₂} : Finset (Fin 6)) ⊆ univ.filter fun y => v2 ∈ q.A y := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
      have hc3 : ({c, cL₁, cL₂} : Finset (Fin 6)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hc1ne, hc2ne]), card_pair hne21.symm]
      have hle := hc3.symm.trans_le (clc hsub)
      have hv2s : v2 ≠ q.s := fun h => by rw [h] at hv2d8; omega
      rw [q.hAdeg v2 hv2P, if_neg hv2s] at hle; dsimp only [d2] at hv2d8; omega
    have h2prop := (q.stuck_light_lb hb_lt hv2A hv2b (mfp h2L).2 hv2S2 hv2not2).2.1 (hall_deg1 v2 hv2B) hv2d8
    exact hno_two_L4 cL₁ cL₂ hne21.symm h1L h2L (h1prop.2 hAc_le4) (h2prop.2 hAc_le4) h1prop.1 h2prop.1 hsumH2
set_option maxHeartbeats 1200000 in
private lemma R_Light3_char {R : Finset (Fin 6)} (hRne : R.Nonempty)
    (hstuck : ∀ c ∈ R, ¬ q.CanLast R c) (hL3 : q.Lg.card = 3) :
    R = {0} ∧ q.w 0 = 11 ∧ (q.PR R).card = 2 := by
  have hR_heavy := q.no_light_in_R hstuck
  have hP5 := q.P5_facts
  have hH3 : q.Hv.card = 3 := by have := q.light_heavy_card; omega
  have hR_subH : R ⊆ q.Hv := fun x hx => mfr ⟨mem_univ _, hR_heavy x hx⟩
  have hsumHL : (∑ x ∈ q.Hv, (q.A x).card) + ∑ x ∈ q.Lg, (q.A x).card = 12 := by
    have hd : Disjoint q.Hv q.Lg := dlp fun x h1 h2 => by
      have := (mfp h1).2; have := (mfp h2).2; omega
    have hu : q.Hv ∪ q.Lg = univ := by
      ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := q.w_ne5 x; omega
    have h12 := q.sum_Ac_eq12; rw [← hu, sum_union hd] at h12; exact h12
  have hHeavy012 : q.Hv = {0, 1, 2} := by
    have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
      by_contra hnot
      have hxw4 : q.w x ≤ 4 := by have := q.w_ne5 x; simp only [Hv, mem_filter, mem_univ, true_and] at hnot; omega
      have hge : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ q.Lg := fun y hy => by
        have hxy : x ≤ y := by
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
        exact mfr ⟨mem_univ _, (q.hw_sort x y hxy).trans hxw4⟩
      have hle := clc hge; rw [show ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 by decide] at hle; omega
    exact (eoscl hsub (by rw [show ({0, 1, 2} : Finset (Fin 6)).card = 3 by decide, hH3])).symm
  have hm012 : q.m 0 = 3 ∧ q.m 1 = 2 ∧ q.m 2 = 2 := by
    have hsm : q.m 0 + q.m 1 + q.m 2 = 7 := by
      have := q.sum_m_Heavy; rw [hHeavy012, sum_insert (by decide), sum_pair (by decide)] at this; omega
    have hm0 : 2 ≤ q.m 0 := (q.m_ge2_iff 0).mpr (mfp (hHeavy012.symm ▸ by decide : (0 : Fin 6) ∈ q.Hv)).2
    have hm1 : 2 ≤ q.m 1 := (q.m_ge2_iff 1).mpr (mfp (hHeavy012.symm ▸ by decide : (1 : Fin 6) ∈ q.Hv)).2
    have hm2 : 2 ≤ q.m 2 := (q.m_ge2_iff 2).mpr (mfp (hHeavy012.symm ▸ by decide : (2 : Fin 6) ∈ q.Hv)).2
    have h0ge3 : 3 ≤ q.m 0 := by
      by_contra hlt
      have h13 : 3 ≤ q.m 1 ∨ 3 ≤ q.m 2 := by omega
      rcases h13 with h | h
      · have := q.hw_eq 1; have := q.ha_le2 1; have := q.hw_eq 0; have := q.ha_le2 0
        have := q.hw_sort 0 1 (by decide); dsimp only [m] at h hm0 hlt; omega
      · have := q.hw_eq 2; have := q.ha_le2 2; have := q.hw_eq 0; have := q.ha_le2 0
        have := q.hw_sort 0 2 (by decide); dsimp only [m] at h hm0 hlt; omega
    exact ⟨by omega, by omega, by omega⟩
  have hw0_ge9 : 9 ≤ q.w 0 := by have := q.hw_eq 0; dsimp only [m] at hm012; omega
  have hw12_le8 : ∀ x ∈ ({1, 2} : Finset (Fin 6)), 6 ≤ q.w x ∧ q.w x ≤ 8 := fun x hx => by
    have hxH : x ∈ q.Hv := hHeavy012.symm ▸ by simp only [mem_insert, mem_singleton] at hx ⊢; tauto
    have h6 := (mfp hxH).2
    have hm2 : q.m x = 2 := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hm012.2.1; exact hm012.2.2
    have := q.hw_eq x; have := q.ha_le2 x; dsimp only [m] at hm2; exact ⟨h6, by omega⟩
  have hP8_Lout2 : ∀ v ∈ q.P, q.d2 v = 8 →
      (q.Lg.filter fun cL => v ∈ q.S cL).card ≤ 1 ∧ 2 ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card := fun v hvP hd8 => by
    have hle1 : (q.Lg.filter fun cL => v ∈ q.S cL).card ≤ 1 := by
      by_contra hgt
      obtain ⟨c1, hc1, c2, hc2, hne12⟩ := one_lt_card.mp (by omega : 1 < (q.Lg.filter fun cL => v ∈ q.S cL).card)
      have hw1 : q.w c1 = 3 := q.w_eq3_of_mem_S_light_P8 hvP hd8 (mfp (mfp hc1).1).2 (mfp hc1).2
      have hvS0 : v ∈ q.S 0 := q.w2min_cover_w3 hw1 (by omega) (mfp hc1).2
      have h01 : (0 : Fin 6) ≠ c1 := fun h => by rw [← h] at hw1; omega
      have h02 : (0 : Fin 6) ≠ c2 := fun h => by have := (mfp (mfp hc2).1).2; rw [← h] at this; omega
      have hsub : ({0, c1, c2} : Finset (Fin 6)) ⊆ univ.filter fun y => v ∈ q.S y := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact mfr ⟨mem_univ _, hvS0⟩
        · exact mfr ⟨mem_univ _, (mfp hc1).2⟩
        · exact mfr ⟨mem_univ _, (mfp hc2).2⟩
      have hc3 : ({0, c1, c2} : Finset (Fin 6)).card = 3 := by
        rw [card_insert_of_notMem (by simp [h01, h02]), card_pair hne12]
      have hle := hc3.symm.trans_le (clc hsub)
      rw [q.inS_card v] at hle; have := q.d4_d3_of_P8 hvP hd8; omega
    have hsp := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.S cL)
    exact ⟨hle1, by omega⟩
  have hL3_third_pos : ∀ cL₁ cL₂ : Fin 6, cL₁ ≠ cL₂ → cL₁ ∈ q.Lg → cL₂ ∈ q.Lg →
      q.w cL₁ = 4 → q.w cL₂ = 4 → (q.A cL₁).card = 4 → (q.A cL₂).card = 4 →
      ∃ cL₃ ∈ q.Lg, cL₃ ≠ cL₁ ∧ cL₃ ≠ cL₂ ∧ 1 ≤ (q.A cL₃).card ∧
        (q.cA = 22 → q.A cL₁ = q.P.erase q.s → 2 ≤ (q.A cL₃).card) ∧
        (q.w cL₃ = 3 → 2 ≤ (q.A cL₃).card) := fun cL₁ cL₂ hne12 h1L h2L hw1 hw2 hA1 hA2 => by
    have hc1 : ((q.Lg.erase cL₁).erase cL₂).card = 1 := by
      rw [ceom (mem_erase.mpr ⟨hne12.symm, h2L⟩), ceom h1L, hL3]
    obtain ⟨cL₃, hcL3eq⟩ := card_eq_one.mp hc1
    have h3m : cL₃ ∈ (q.Lg.erase cL₁).erase cL₂ := hcL3eq.symm ▸ mem_singleton_self cL₃
    have h3ne2 := (mem_erase.mp h3m).1; have h3ne1 := (mem_erase.mp (mem_of_mem_erase h3m)).1
    have h3L := mem_of_mem_erase (mem_of_mem_erase h3m)
    have hP9_cap1 : 2 ≤ (q.P9 ∩ q.A cL₁).card := by
      have hsub : q.A cL₁ \ q.P8 ⊆ q.P9 ∩ q.A cL₁ := fun v hv => by
        obtain ⟨hv1, hv8⟩ := mem_sdiff.mp hv; have hvP := q.hAsub cL₁ hv1
        rcases hP5.1 v hvP with hd8 | hd9
        · exact absurd (mfr ⟨hvP, hd8⟩) hv8
        · exact mem_inter.mpr ⟨mfr ⟨hvP, hd9⟩, hv1⟩
      have hle := clc hsub; have hsd := csaci (q.A cL₁) q.P8
      have hi : (q.A cL₁ ∩ q.P8).card ≤ 2 := (clc inter_subset_right).trans (by rw [hP5.2.2.1])
      omega
    have hP8_cap1 : 1 ≤ (q.P8 ∩ q.A cL₁).card := by
      have hsub : q.A cL₁ \ q.P9 ⊆ q.P8 ∩ q.A cL₁ := fun v hv => by
        obtain ⟨hv1, hv9⟩ := mem_sdiff.mp hv; have hvP := q.hAsub cL₁ hv1
        rcases hP5.1 v hvP with hd8 | hd9
        · exact mem_inter.mpr ⟨mfr ⟨hvP, hd8⟩, hv1⟩
        · exact absurd (mfr ⟨hvP, hd9⟩) hv9
      have hle := clc hsub; have hsd := csaci (q.A cL₁) q.P9
      have hi : (q.A cL₁ ∩ q.P9).card ≤ 3 := (clc inter_subset_right).trans (by rw [hP5.2.1])
      omega
    have hw3_ge2 : q.w cL₃ = 3 → 2 ≤ (q.A cL₃).card := fun hw3 => by
      by_contra hlt
      have hex : ∃ u ∈ q.P9, u ∈ q.A cL₁ ∧ u ∉ q.A cL₃ := by
        by_contra hall; push Not at hall
        have := clc (show q.P9 ∩ q.A cL₁ ⊆ q.A cL₃ from fun u hu => hall u (mem_inter.mp hu).1 (mem_inter.mp hu).2)
        omega
      have := (q.light_swap_from_4 hw1 hA1 (mfp h3L).2).1 hw3 hex; omega
    have hpos : 1 ≤ (q.A cL₃).card := by
      by_cases hw3 : q.w cL₃ = 3
      · have := hw3_ge2 hw3; omega
      · have hw4 : q.w cL₃ = 4 := by have := q.hw_ge3 cL₃; have := (mfp h3L).2; omega
        by_contra h0
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (q.P8 ∩ q.A cL₁).card)
        have hvnot : v ∉ q.A cL₃ := fun h => by have := card_pos.mpr ⟨v, h⟩; omega
        have := (q.light_swap_from_4 hw1 hA1 (mfp h3L).2).2 hw4 ⟨v, (mem_inter.mp hv).1, (mem_inter.mp hv).2, hvnot⟩; omega
    refine ⟨cL₃, h3L, h3ne1, h3ne2, hpos, fun hcA22 hA1s => ?_, hw3_ge2⟩
    have hw4 : q.w cL₃ = 4 := by
      rcases q.cA_cases with ⟨_, h20⟩ | ⟨hw5_4, _⟩
      · omega
      · have := q.hw_sort cL₃ 5 (by omega); have := (mfp h3L).2; omega
    by_contra hlt
    have hP8sub1 : q.P8 ⊆ q.A cL₁ := fun v hv => by
      rw [hA1s]; exact mem_erase.mpr ⟨fun h => by have := (mfp hv).2; rw [h] at this; omega, (mfp hv).1⟩
    have hex : ∃ v ∈ q.P8, v ∈ q.A cL₁ ∧ v ∉ q.A cL₃ := by
      by_contra hall; push Not at hall
      have := clc (show q.P8 ⊆ q.A cL₃ from fun v hv => hall v hv (hP8sub1 hv))
      rw [hP5.2.2.1] at this; omega
    have := (q.light_swap_from_4 hw1 hA1 (mfp h3L).2).2 hw4 hex; omega
  have hno_s_in_Bc : ∀ c ∈ R, q.w c ≤ 10 → ∀ b < (q.A c).card, q.s ∈ q.A c →
      q.av q.s c + 1 ≤ q.dR R q.s + b → False := fun c hcR hwc10 b hb hsA hsb => by
    have hLout2 : 2 ≤ (q.Lg.filter fun cL => q.s ∉ q.S cL).card := by
      have := (q.Lout_card_ge q.hsP).1 hP5.2.2.2.1; omega
    have hdegs_le2 : q.dR R q.s ≤ 2 := by
      have := q.degR_le_need R q.hsP; dsimp only [need] at this; rw [if_pos rfl] at this; omega
    have hdegs_pos : 1 ≤ q.dR R q.s := q.degR_pos_of_mem_A hcR hsA
    by_cases hdeg1 : q.dR R q.s = 1
    · have hall : ∀ cL ∈ q.Lg.filter (fun cL => q.s ∉ q.S cL), q.s ∈ q.A cL := fun cL hcL => by
        by_contra hnot
        exact (q.stuck_light_lb hb hsA hsb (mfp (mfp hcL).1).2 (mfp hcL).2 hnot).1 hdeg1 hP5.2.2.2.1
      have hdisj : Disjoint (q.Lg.filter fun cL => q.s ∉ q.S cL) {c} :=
        disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
      have hsub : (q.Lg.filter fun cL => q.s ∉ q.S cL) ∪ {c} ⊆ univ.filter fun y => q.s ∈ q.A y :=
        union_subset (fun y hy => mfr ⟨mem_univ _, hall y hy⟩)
          (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hsA⟩)
      have hle := clc hsub
      rw [cuod hdisj, card_singleton, q.hAdeg q.s q.hsP, if_pos rfl] at hle
      have := hP5.2.2.2.1; dsimp only [d2] at this; omega
    · have hdeg2 : q.dR R q.s = 2 := by omega
      have hs_notAL : ∀ cL ∈ q.Lg, q.s ∉ q.A cL := fun cL hcL hsL => by
        have hdisj : Disjoint (R.filter fun x => q.s ∈ q.A x) {cL} :=
          disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcL).2; omega
        have hsub : (R.filter fun x => q.s ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => q.s ∈ q.A x :=
          union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
            (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hsL⟩)
        have hle := clc hsub
        rw [cuod hdisj, card_singleton, q.hAdeg q.s q.hsP, if_pos rfl] at hle
        have := hP5.2.2.2.1; dsimp only [dR, d2] at hdeg2 this; omega
      obtain ⟨cL₁, hcL1, cL₂, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < (q.Lg.filter fun cL => q.s ∉ q.S cL).card)
      have h1L := (mfp hcL1).1; have h2L := (mfp hcL2).1
      have h1p := (q.stuck_light_lb hb hsA hsb (mfp h1L).2 (mfp hcL1).2 (hs_notAL cL₁ h1L)).2.2.1 hdeg2 hP5.2.2.2.1
      have h2p := (q.stuck_light_lb hb hsA hsb (mfp h2L).2 (mfp hcL2).2 (hs_notAL cL₂ h2L)).2.2.1 hdeg2 hP5.2.2.2.1
      have hAc_le4 : (q.A c).card ≤ 4 := by
        have hsumL8 : 8 ≤ ∑ x ∈ q.Lg, (q.A x).card := by
          have hsub : ({cL₁, cL₂} : Finset (Fin 6)) ⊆ q.Lg := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hle := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsub
          rw [sum_pair hne12, h1p.1, h2p.1] at hle; exact hle
        have hleH := single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) (hR_subH hcR); omega
      obtain ⟨cL₃, h3L, h3ne1, h3ne2, h3pos, _, _⟩ := hL3_third_pos cL₁ cL₂ hne12 h1L h2L (h1p.2 hAc_le4) (h2p.2 hAc_le4) h1p.1 h2p.1
      have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
        (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (by rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
      have hsumH_le3 : ∑ x ∈ q.Hv, (q.A x).card ≤ 3 := by
        rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm, h1p.1, h2p.1] at hsumHL; omega
      have hA1eq : q.A cL₁ = q.P.erase q.s :=
        eoscl (fun u hu => mem_erase.mpr ⟨fun h => hs_notAL cL₁ h1L (h ▸ hu), q.hAsub cL₁ hu⟩)
          (by rw [ceom q.hsP, q.hP5, h1p.1])
      have hA2eq : q.A cL₂ = q.P.erase q.s :=
        eoscl (fun u hu => mem_erase.mpr ⟨fun h => hs_notAL cL₂ h2L (h ▸ hu), q.hAsub cL₂ hu⟩)
          (by rw [ceom q.hsP, q.hP5, h2p.1])
      have hex12 : ∃ c' ∈ R, c' ∈ ({1, 2} : Finset (Fin 6)) ∧ q.s ∈ q.A c' := by
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp (by dsimp only [dR] at hdeg2; omega : 1 < (R.filter fun x => q.s ∈ q.A x).card)
        by_cases hx1_0 : x1 = 0
        · have hx2_ne0 : x2 ≠ 0 := fun h => hne (hx1_0.trans h.symm)
          have hx2H := hR_subH (mfp hx2).1; rw [hHeavy012] at hx2H
          simp only [mem_insert, mem_singleton] at hx2H
          refine ⟨x2, (mfp hx2).1, ?_, (mfp hx2).2⟩
          rcases hx2H with h0 | h1 | h2; exact absurd h0 hx2_ne0; simp [h1]; simp [h2]
        · have hx1H := hR_subH (mfp hx1).1; rw [hHeavy012] at hx1H
          simp only [mem_insert, mem_singleton] at hx1H
          refine ⟨x1, (mfp hx1).1, ?_, (mfp hx1).2⟩
          rcases hx1H with h0 | h1 | h2; exact absurd h0 hx1_0; simp [h1]; simp [h2]
      obtain ⟨c', hc'R, hc'12, hsA'⟩ := hex12
      have hAc'_le2 : (q.A c').card ≤ 2 := by
        obtain ⟨c'', hc''⟩ := card_pos.mp (by
          rw [ceom (mfr ⟨hc'R, hsA'⟩)]; dsimp only [dR] at hdeg2; omega :
          0 < ((R.filter fun x => q.s ∈ q.A x).erase c').card)
        have hc''ne := (mem_erase.mp hc'' ).1
        have hc''H := hR_subH (mfp (mem_of_mem_erase hc'')).1
        have hc''pos : 1 ≤ (q.A c'').card := card_pos.mpr ⟨q.s, (mfp (mem_of_mem_erase hc'')).2⟩
        have hsub : ({c', c''} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hR_subH hc'R; exact hc''H
        have hle := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsub
        rw [sum_pair hc''ne.symm] at hle; omega
      obtain ⟨b', hb'_lt, hb'_ge⟩ := q.stuck_witness hc'R (hstuck c' hc'R)
      let Bc' := (q.A c').filter fun v => q.av v c' + 1 ≤ q.dR R v + b'
      have hb'_le1 : b' ≤ 1 := by omega
      have hBc'_sub : Bc' ⊆ {q.s} := fun v hv => by
        rw [mem_singleton]; by_contra hvs
        have hvA := (mfp hv).1; have hvb := (mfp hv).2; have hvP := q.hAsub c' hvA
        have hv1 : v ∈ q.A cL₁ := hA1eq.symm ▸ mem_erase.mpr ⟨hvs, hvP⟩
        have hv2 : v ∈ q.A cL₂ := hA2eq.symm ▸ mem_erase.mpr ⟨hvs, hvP⟩
        rcases hP5.1 v hvP with hd8 | hd9
        · have hc1 : c' ≠ cL₁ := fun h => by have := hR_heavy c' hc'R; have := (mfp h1L).2; rw [← h] at this; omega
          have hc2 : c' ≠ cL₂ := fun h => by have := hR_heavy c' hc'R; have := (mfp h2L).2; rw [← h] at this; omega
          have hsub : ({c', cL₁, cL₂} : Finset (Fin 6)) ⊆ univ.filter fun y => v ∈ q.A y := fun y hy => by
            simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
          have hc3 : ({c', cL₁, cL₂} : Finset (Fin 6)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hc1, hc2]), card_pair hne12]
          have hle := hc3.symm.trans_le (clc hsub)
          rw [q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [d2] at hd8; omega
        · have hdeg1 : q.dR R v ≤ 1 := by
            have hdisj : Disjoint (R.filter fun y => v ∈ q.A y) {cL₁, cL₂} := dlp fun y h1 h2 => by
              have hy6 := hR_heavy y (mfp h1).1
              simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl
              · have := (mfp h1L).2; omega
              · have := (mfp h2L).2; omega
            have hsub : (R.filter fun y => v ∈ q.A y) ∪ {cL₁, cL₂} ⊆ univ.filter fun y => v ∈ q.A y :=
              union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
                (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
            have hle := clc hsub
            rw [cuod hdisj, card_pair hne12, q.hAdeg v hvP, if_neg hvs] at hle
            dsimp only [dR, d2] at hd9 ⊢; omega
          have hav2 := q.avail_ge2_P9_of_w8 hvP hd9 (hw12_le8 c' hc'12).2 (q.not_mem_S_of_mem_A hvA)
          omega
      have hBc'_le1 : Bc'.card ≤ 1 := (clc hBc'_sub).trans (by simp)
      have hb'0 : b' = 0 := by change b' + 1 ≤ Bc'.card at hb'_ge; omega
      have hsB' : q.s ∈ Bc' := by
        obtain ⟨v, hv⟩ := card_pos.mp (by change b' + 1 ≤ Bc'.card at hb'_ge; omega : 0 < Bc'.card)
        exact mem_singleton.mp (hBc'_sub hv) ▸ hv
      have hsb' := (mfp hsB').2
      have hav2 := q.avail_ge2_P9_of_w8 q.hsP hP5.2.2.2.1 (hw12_le8 c' hc'12).2 (q.not_mem_S_of_mem_A hsA')
      omega
  have hall11 : ∀ c ∈ R, q.w c = 11 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨c0, hc0R, hne11⟩ := hnot
    have hwc0_le10 : q.w c0 ≤ 10 := by
      have := q.w_le11_of_A_ne (q.A_nonempty_of_stuck hc0R (hstuck c0 hc0R)); omega
    have hAc_le2_of_le10 : ∀ c ∈ R, q.w c ≤ 10 → (q.A c).card ≤ 2 := fun c hcR hwc10 => by
      by_contra hgt
      have hAc3 : 3 ≤ (q.A c).card := by omega
      have hwc9 : q.w c ≤ 9 := by have := q.hAcap c; omega
      obtain ⟨b, hb_lt, hb_ge⟩ := q.stuck_witness hcR (hstuck c hcR)
      let Bc := (q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b
      have hBc_sub : Bc ⊆ q.P.erase q.s := fun v hv =>
        mem_erase.mpr ⟨fun h => hno_s_in_Bc c hcR hwc10 b hb_lt (h ▸ (mfp hv).1) (h ▸ (mfp hv).2),
          q.hAsub c (mfp hv).1⟩
      have hBc_le4 : Bc.card ≤ 4 := (clc hBc_sub).trans (by rw [ceom q.hsP, q.hP5])
      have hb_le3 : b ≤ 3 := by change b + 1 ≤ Bc.card at hb_ge; omega
      have hP9_deg1 : ∀ u ∈ Bc, q.d2 u = 9 → q.dR R u = 1 → 2 ≤ b ∧ (q.w c = 9 → 3 ≤ b) := fun u huB hd9 hdeg1 => by
        have huA := (mfp huB).1; have hub := (mfp huB).2; have huP := q.hAsub c huA
        have hus : u ≠ q.s := (mem_erase.mp (hBc_sub huB)).1
        by_cases hw8 : q.w c ≤ 8
        · have hav2 := q.avail_ge2_P9_of_w8 huP hd9 hw8 (q.not_mem_S_of_mem_A huA)
          exact ⟨by omega, fun h => by omega⟩
        · have hw9 : q.w c = 9 := by omega
          have hall : ∀ cL ∈ q.Lg.filter (fun cL => u ∉ q.S cL), u ∈ q.A cL := fun cL hcL => by
            by_contra hnot
            exact (q.stuck_light_lb hb_lt huA hub (mfp (mfp hcL).1).2 (mfp hcL).2 hnot).1 hdeg1 hd9
          have hLout_le2 : (q.Lg.filter fun cL => u ∉ q.S cL).card ≤ 2 := by
            have hdisj : Disjoint (q.Lg.filter fun cL => u ∉ q.S cL) {c} :=
              disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; omega
            have hsub : (q.Lg.filter fun cL => u ∉ q.S cL) ∪ {c} ⊆ univ.filter fun y => u ∈ q.A y :=
              union_subset (fun y hy => mfr ⟨mem_univ _, hall y hy⟩)
                (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ huA⟩)
            have hle := clc hsub
            rw [cuod hdisj, card_singleton, q.hAdeg u huP, if_neg hus] at hle
            dsimp only [d2] at hd9; omega
          have hLin1 : 1 ≤ (q.Lg.filter fun cL => u ∈ q.S cL).card := by
            have hsp := cfacfn (s := q.Lg) (p := fun cL => u ∈ q.S cL); omega
          obtain ⟨cL₀, hcL0⟩ := card_pos.mp hLin1
          have hw4_0 : q.w cL₀ = 4 := q.w_eq4_of_mem_S_light_P9 huP hd9 (mfp (mfp hcL0).1).2 (mfp hcL0).2
          have hav3 := q.avail_ge_12_sub_of_in_w4 huP hd9 hw4_0 (mfp hcL0).2 (by omega) (q.not_mem_S_of_mem_A huA)
          exact ⟨by omega, fun _ => by omega⟩
      by_cases hb0 : b = 0
      ·
        obtain ⟨v, hvB⟩ := card_pos.mp (by change b + 1 ≤ Bc.card at hb_ge; omega : 0 < Bc.card)
        have hvA := (mfp hvB).1; have hvb := (mfp hvB).2; have hvP := q.hAsub c hvA
        have hvs : v ≠ q.s := (mem_erase.mp (hBc_sub hvB)).1
        have hpos := q.hAval c v hvA
        rcases hP5.1 v hvP with hd8 | hd9
        · have hdeg2 : q.dR R v = 2 := by
            have hle := q.degR_le_need R hvP; dsimp only [need] at hle; rw [if_neg hvs] at hle
            change 1 ≤ q.av v c at hpos; omega
          have hLout2 := (hP8_Lout2 v hvP hd8).2
          obtain ⟨cL, hcL⟩ := card_pos.mp (by omega : 0 < (q.Lg.filter fun cL => v ∉ q.S cL).card)
          have hcLL := (mfp hcL).1; have hvSL := (mfp hcL).2
          have hvnot : v ∉ q.A cL := fun hvL => by
            have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {cL} :=
              disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
            have hsub : (R.filter fun x => v ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v ∈ q.A x :=
              union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
            have hle := clc hsub
            rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle
            dsimp only [dR, d2] at hdeg2 hd8; omega
          have havL := q.avail_ge_sub v cL hvSL
          have hAcL4 : (q.A cL).card ≤ 4 := by
            have hsub : q.A cL ⊆ q.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), q.hAsub cL hu⟩
            exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
          have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
          rw [q.hcAv] at hsw; have := (mfp hcLL).2
          rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
        · have hdeg_le3 : q.dR R v ≤ 3 := by
            have hle := q.degR_le_need R hvP; dsimp only [need] at hle; rw [if_neg hvs] at hle; omega
          have hdeg_ge2 : 2 ≤ q.dR R v := by change 1 ≤ q.av v c at hpos; omega
          have hLout2 : 2 ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card := by have := (q.Lout_card_ge hvP).1 hd9; omega
          have hex_miss : ∃ cL ∈ q.Lg, v ∉ q.S cL ∧ v ∉ q.A cL := by
            by_contra hall; push Not at hall
            have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) (q.Lg.filter fun cL => v ∉ q.S cL) :=
              dlp fun x h1 h2 => by have := hR_heavy x (mfp h1).1; have := (mfp (mfp h2).1).2; omega
            have hsub : (R.filter fun x => v ∈ q.A x) ∪ (q.Lg.filter fun cL => v ∉ q.S cL) ⊆ univ.filter fun x => v ∈ q.A x :=
              union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                (fun x hx => mfr ⟨mem_univ _, hall x (mfp hx).1 (mfp hx).2⟩)
            have hle := clc hsub
            rw [cuod hdisj, q.hAdeg v hvP, if_neg hvs] at hle
            dsimp only [dR, d2] at hdeg_ge2 hd9; omega
          obtain ⟨cL, hcLL, hvSL, hvnot⟩ := hex_miss
          have havL := q.avail_ge_sub v cL hvSL
          have hAcL4 : (q.A cL).card ≤ 4 := by
            have hsub : q.A cL ⊆ q.P.erase v := fun u hu => mem_erase.mpr ⟨fun h => hvnot (h ▸ hu), q.hAsub cL hu⟩
            exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
          have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
          rw [q.hcAv] at hsw; have := (mfp hcLL).2
          rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
      · by_cases hb1 : b = 1
        ·
          have hBc_sub8 : Bc ⊆ q.P8 := fun u huB => by
            have huA := (mfp huB).1; have hub := (mfp huB).2; have huP := q.hAsub c huA
            have hus : u ≠ q.s := (mem_erase.mp (hBc_sub huB)).1
            rcases hP5.1 u huP with hd8 | hd9
            · exact mfr ⟨huP, hd8⟩
            · exfalso
              have hdeg_le3 : q.dR R u ≤ 3 := by
                have := q.degR_le_need R huP; dsimp only [need] at this; rw [if_neg hus] at this; omega
              have hdeg_pos : 1 ≤ q.dR R u := q.degR_pos_of_mem_A hcR huA
              by_cases h1 : q.dR R u = 1
              · have := (hP9_deg1 u huB hd9 h1).1; omega
              · have hLout2 : 2 ≤ (q.Lg.filter fun cL => u ∉ q.S cL).card := by have := (q.Lout_card_ge huP).1 hd9; omega
                by_cases h2 : q.dR R u = 2
                ·
                  have hex_miss : ∃ cL ∈ q.Lg, u ∉ q.S cL ∧ u ∉ q.A cL := by
                    by_contra hall; push Not at hall
                    have hdisj : Disjoint (R.filter fun x => u ∈ q.A x) (q.Lg.filter fun cL => u ∉ q.S cL) :=
                      dlp fun x h1 h2 => by have := hR_heavy x (mfp h1).1; have := (mfp (mfp h2).1).2; omega
                    have hsub : (R.filter fun x => u ∈ q.A x) ∪ (q.Lg.filter fun cL => u ∉ q.S cL) ⊆ univ.filter fun x => u ∈ q.A x :=
                      union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                        (fun x hx => mfr ⟨mem_univ _, hall x (mfp hx).1 (mfp hx).2⟩)
                    have hle := clc hsub
                    rw [cuod hdisj, q.hAdeg u huP, if_neg hus] at hle
                    dsimp only [dR, d2] at h2 hd9; omega
                  obtain ⟨cL, hcLL, huSL, hunot⟩ := hex_miss
                  have havL := q.avail_ge_sub u cL huSL
                  have hAcL4 : (q.A cL).card ≤ 4 := by
                    have hsub : q.A cL ⊆ q.P.erase u := fun x hx => mem_erase.mpr ⟨fun h => hunot (h ▸ hx), q.hAsub cL hx⟩
                    exact (clc hsub).trans (by rw [ceom huP, q.hP5])
                  have hsw := q.swap_nat huP huA (by have := (mfp hcLL).2; omega) hunot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
                  rw [q.hcAv] at hsw; have := (mfp hcLL).2
                  rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
                ·
                  have h3 : q.dR R u = 3 := by omega
                  have hu_notAL : ∀ cL ∈ q.Lg, u ∉ q.A cL := fun cL hcLL huL => by
                    have hdisj : Disjoint (R.filter fun x => u ∈ q.A x) {cL} :=
                      disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
                    have hsub : (R.filter fun x => u ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => u ∈ q.A x :=
                      union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                        (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ huL⟩)
                    have hle := clc hsub
                    rw [cuod hdisj, card_singleton, q.hAdeg u huP, if_neg hus] at hle
                    dsimp only [dR, d2] at h3 hd9; omega
                  obtain ⟨cL₁, hcL1, cL₂, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < (q.Lg.filter fun cL => u ∉ q.S cL).card)
                  have hA_eq : ∀ cL ∈ ({cL₁, cL₂} : Finset (Fin 6)), q.A cL = q.P.erase u := fun cL hcLm => by
                    have hcLf : cL ∈ q.Lg.filter fun x => u ∉ q.S x := by
                      simp only [mem_insert, mem_singleton] at hcLm; rcases hcLm with rfl | rfl <;> assumption
                    have hcLL := (mfp hcLf).1; have huSL := (mfp hcLf).2
                    have havL := q.avail_ge_sub u cL huSL
                    have hunot := hu_notAL cL hcLL
                    have hsub : q.A cL ⊆ q.P.erase u := fun x hx => mem_erase.mpr ⟨fun h => hunot (h ▸ hx), q.hAsub cL hx⟩
                    have hAcL4 : (q.A cL).card ≤ 4 := (clc hsub).trans (by rw [ceom huP, q.hP5])
                    have hsw := q.swap_nat huP huA (by have := (mfp hcLL).2; omega) hunot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
                    rw [q.hcAv] at hsw; have := (mfp hcLL).2
                    have h4 : (q.A cL).card = 4 := by rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
                    exact eoscl hsub (by rw [ceom huP, q.hP5, h4])
                  obtain ⟨w, hwE⟩ := card_pos.mp (by rw [ceom huB]; change b + 1 ≤ Bc.card at hb_ge; omega : 0 < (Bc.erase u).card)
                  have hwu := (mem_erase.mp hwE).1; have hwB := mem_of_mem_erase hwE
                  have hwA := (mfp hwB).1; have hwP := q.hAsub c hwA; have hws := (mem_erase.mp (hBc_sub hwB)).1
                  have hw1 : w ∈ q.A cL₁ := (hA_eq cL₁ (by simp)).symm ▸ mem_erase.mpr ⟨hwu, hwP⟩
                  have hw2 : w ∈ q.A cL₂ := (hA_eq cL₂ (by simp)).symm ▸ mem_erase.mpr ⟨hwu, hwP⟩
                  have h1L := (mfp hcL1).1; have h2L := (mfp hcL2).1
                  rcases hP5.1 w hwP with hwd8 | hwd9
                  · have hc1 : c ≠ cL₁ := fun h => by have := hR_heavy c hcR; have h4 := (mfp h1L).2; rw [← h] at h4; omega
                    have hc2 : c ≠ cL₂ := fun h => by have := hR_heavy c hcR; have h4 := (mfp h2L).2; rw [← h] at h4; omega
                    have hsub : ({c, cL₁, cL₂} : Finset (Fin 6)) ⊆ univ.filter fun y => w ∈ q.A y := fun y hy => by
                      simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
                    have hc3 : ({c, cL₁, cL₂} : Finset (Fin 6)).card = 3 := by
                      rw [card_insert_of_notMem (by simp [hc1, hc2]), card_pair hne12]
                    have hle := hc3.symm.trans_le (clc hsub)
                    rw [q.hAdeg w hwP, if_neg hws] at hle; dsimp only [d2] at hwd8; omega
                  · have hdegw1 : q.dR R w = 1 := by
                      have hposw := q.degR_pos_of_mem_A hcR hwA
                      have hdisj : Disjoint (R.filter fun y => w ∈ q.A y) {cL₁, cL₂} := dlp fun y h1 h2 => by
                        have hy6 := hR_heavy y (mfp h1).1
                        simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl
                        · have := (mfp h1L).2; omega
                        · have := (mfp h2L).2; omega
                      have hsub : (R.filter fun y => w ∈ q.A y) ∪ {cL₁, cL₂} ⊆ univ.filter fun y => w ∈ q.A y :=
                        union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
                          (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
                      have hle := clc hsub
                      rw [cuod hdisj, card_pair hne12, q.hAdeg w hwP, if_neg hws] at hle
                      dsimp only [dR, d2] at hposw hwd9 ⊢; omega
                    have := (hP9_deg1 w hwB hwd9 hdegw1).1; omega
          have hBc_eqP8 : Bc = q.P8 := eoscl hBc_sub8 (by change b + 1 ≤ Bc.card at hb_ge; rw [hP5.2.2.1]; omega)
          have hP8_deg2 : ∀ v ∈ q.P8, q.dR R v = 2 := fun v hv8 => by
            have hvB : v ∈ Bc := hBc_eqP8.symm ▸ hv8
            have hvA := (mfp hvB).1; have hvb := (mfp hvB).2
            have hvP := (mfp hv8).1; have hd8 := (mfp hv8).2
            have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
            have hle2 : q.dR R v ≤ 2 := by have := q.degR_le_need R hvP; dsimp only [need] at this; rw [if_neg hvs] at this; omega
            have hpos := q.degR_pos_of_mem_A hcR hvA
            by_contra hne2
            have h1 : q.dR R v = 1 := by omega
            have hLout2 := (hP8_Lout2 v hvP hd8).2
            have hex_miss : ∃ cL ∈ q.Lg, v ∉ q.S cL ∧ v ∉ q.A cL := by
              by_contra hall; push Not at hall
              have hdisj : Disjoint (q.Lg.filter fun cL => v ∉ q.S cL) {c} :=
                disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
              have hsub : (q.Lg.filter fun cL => v ∉ q.S cL) ∪ {c} ⊆ univ.filter fun x => v ∈ q.A x :=
                union_subset (fun x hx => mfr ⟨mem_univ _, hall x (mfp hx).1 (mfp hx).2⟩)
                  (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvA⟩)
              have hle := clc hsub
              rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [d2] at hd8; omega
            obtain ⟨cL, hcLL, hvSL, hvnot⟩ := hex_miss
            have havL := q.avail_ge_sub v cL hvSL
            have hAcL4 : (q.A cL).card ≤ 4 := by
              have hsub : q.A cL ⊆ q.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
              exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
            have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
            rw [q.hcAv] at hsw; have := (mfp hcLL).2
            rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
          obtain ⟨v1, hv1⟩ := card_pos.mp (by rw [hP5.2.2.1]; omega : 0 < q.P8.card)
          have hv1B : v1 ∈ Bc := hBc_eqP8.symm ▸ hv1
          have hv1A := (mfp hv1B).1; have hv1b := (mfp hv1B).2
          have hv1P := (mfp hv1).1; have hv1d8 := (mfp hv1).2
          obtain ⟨cL, hcL⟩ := card_pos.mp (by have := (hP8_Lout2 v1 hv1P hv1d8).2; omega : 0 < (q.Lg.filter fun cL => v1 ∉ q.S cL).card)
          have hcLL := (mfp hcL).1; have hv1SL := (mfp hcL).2
          have hmissP8 : ∀ v ∈ q.P8, v ∉ q.A cL := fun v hv8 hvL => by
            have hvP := (mfp hv8).1; have hd8 := (mfp hv8).2
            have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
            have hdeg2 := hP8_deg2 v hv8
            have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {cL} :=
              disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
            have hsub : (R.filter fun x => v ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v ∈ q.A x :=
              union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
            have hle := clc hsub
            rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle
            dsimp only [dR, d2] at hdeg2 hd8; omega
          have hAcL_le3 : (q.A cL).card ≤ 3 := by
            have hsub : q.A cL ⊆ q.P \ q.P8 := fun x hx => mem_sdiff.mpr ⟨q.hAsub cL hx, fun h8 => hmissP8 x h8 hx⟩
            have hle := clc hsub; rw [csos (fs _ _), q.hP5, hP5.2.2.1] at hle; exact hle
          have havL := q.avail_ge_sub v1 cL hv1SL
          have hdeg2 := hP8_deg2 v1 hv1
          have hsw := q.swap_nat hv1P hv1A (by have := (mfp hcLL).2; omega) (hmissP8 v1 hv1) (by dsimp only [cap]; have := (mfp hcLL).2; omega)
          rw [q.hcAv] at hsw; have := (mfp hcLL).2
          rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
        · by_cases hb3 : b = 3
          ·
            have hAc4 : 4 ≤ (q.A c).card := by omega
            have hBc_eq : Bc = q.P.erase q.s := eoscl hBc_sub
              (by rw [ceom q.hsP, q.hP5]; change b + 1 ≤ Bc.card at hb_ge; omega)
            obtain ⟨v1, v2, hv12, hP8eq⟩ := card_eq_two.mp hP5.2.2.1
            have hv1_8 : v1 ∈ q.P8 := hP8eq.symm ▸ mem_insert_self v1 {v2}
            have hv2_8 : v2 ∈ q.P8 := hP8eq.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
            have hv1P := (mfp hv1_8).1; have hv1d8 := (mfp hv1_8).2
            have hv2P := (mfp hv2_8).1; have hv2d8 := (mfp hv2_8).2
            have hv1s : v1 ≠ q.s := fun h => by rw [h] at hv1d8; omega
            have hv2s : v2 ≠ q.s := fun h => by rw [h] at hv2d8; omega
            have hv1B : v1 ∈ Bc := hBc_eq.symm ▸ mem_erase.mpr ⟨hv1s, hv1P⟩
            have hv2B : v2 ∈ Bc := hBc_eq.symm ▸ mem_erase.mpr ⟨hv2s, hv2P⟩
            have hv1A := (mfp hv1B).1; have hv1b := (mfp hv1B).2
            have hv2A := (mfp hv2B).1; have hv2b := (mfp hv2B).2
            have hdeg1_4 : ∀ v ∈ q.P8, q.dR R v = 1 → ∀ cL ∈ q.Lg, v ∉ q.S cL → v ∉ q.A cL →
                (q.A cL).card = 4 := fun v hv8 hdeg1 cL hcLL hvSL hvnot => by
              have hvP := (mfp hv8).1; have hd8 := (mfp hv8).2
              have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
              have hvB : v ∈ Bc := hBc_eq.symm ▸ mem_erase.mpr ⟨hvs, hvP⟩
              have hvA := (mfp hvB).1; have hvb := (mfp hvB).2
              have havL := q.avail_ge_sub v cL hvSL
              have hAcL4 : (q.A cL).card ≤ 4 := by
                have hsub : q.A cL ⊆ q.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
                exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
              have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
              rw [q.hcAv] at hsw; have := (mfp hcLL).2
              rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
            have hdeg2_3 : ∀ v ∈ q.P8, q.dR R v = 2 → ∀ cL ∈ q.Lg, v ∉ q.S cL →
                v ∉ q.A cL ∧ 3 ≤ (q.A cL).card ∧ (q.w cL = 3 → (q.A cL).card = 4) := fun v hv8 hdeg2 cL hcLL hvSL => by
              have hvP := (mfp hv8).1; have hd8 := (mfp hv8).2
              have hvs : v ≠ q.s := fun h => by rw [h] at hd8; omega
              have hvB : v ∈ Bc := hBc_eq.symm ▸ mem_erase.mpr ⟨hvs, hvP⟩
              have hvA := (mfp hvB).1; have hvb := (mfp hvB).2
              have hvnot : v ∉ q.A cL := fun hvL => by
                have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {cL} :=
                  disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
                have hsub : (R.filter fun x => v ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v ∈ q.A x :=
                  union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                    (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
                have hle := clc hsub
                rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle
                dsimp only [dR, d2] at hdeg2 hd8; omega
              have havL := q.avail_ge_sub v cL hvSL
              have hAcL4 : (q.A cL).card ≤ 4 := by
                have hsub : q.A cL ⊆ q.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
                exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
              have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
              rw [q.hcAv] at hsw; have := (mfp hcLL).2
              exact ⟨hvnot, by rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega,
                fun hw3 => by rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega⟩
            have hdeg1_le2 : q.dR R v1 ≤ 2 := by have := q.degR_le_need R hv1P; dsimp only [need] at this; rw [if_neg hv1s] at this; omega
            have hdeg1_pos : 1 ≤ q.dR R v1 := q.degR_pos_of_mem_A hcR hv1A
            by_cases hd1_2 : q.dR R v1 = 2
            ·
              have hsumH5 : 5 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
                obtain ⟨c', hc'⟩ := card_pos.mp (by rw [ceom (mfr ⟨hcR, hv1A⟩)]; dsimp only [dR] at hd1_2; omega :
                  0 < ((R.filter fun x => v1 ∈ q.A x).erase c).card)
                have hc'ne := (mem_erase.mp hc').1; have hc'H := hR_subH (mfp (mem_of_mem_erase hc')).1
                have hc'pos : 1 ≤ (q.A c').card := card_pos.mpr ⟨v1, (mfp (mem_of_mem_erase hc')).2⟩
                have hsub : ({c, c'} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hR_subH hcR; exact hc'H
                have hle := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsub
                rw [sum_pair hc'ne.symm] at hle; omega
              have hsumL_le7 : ∑ x ∈ q.Lg, (q.A x).card ≤ 7 := by omega
              obtain ⟨cL₁, hcL1, cL₂, hcL2, hne12⟩ := one_lt_card.mp (by have := (hP8_Lout2 v1 hv1P hv1d8).2; omega : 1 < (q.Lg.filter fun cL => v1 ∉ q.S cL).card)
              have h1L := (mfp hcL1).1; have h2L := (mfp hcL2).1
              have hp1 := hdeg2_3 v1 hv1_8 hd1_2 cL₁ h1L (mfp hcL1).2
              have hp2 := hdeg2_3 v1 hv1_8 hd1_2 cL₂ h2L (mfp hcL2).2
              have hc1 : ((q.Lg.erase cL₁).erase cL₂).card = 1 := by
                rw [ceom (mem_erase.mpr ⟨hne12.symm, h2L⟩), ceom h1L, hL3]
              obtain ⟨cL₃, hcL3eq⟩ := card_eq_one.mp hc1
              have h3m : cL₃ ∈ (q.Lg.erase cL₁).erase cL₂ := hcL3eq.symm ▸ mem_singleton_self cL₃
              have h3ne2 := (mem_erase.mp h3m).1; have h3ne1 := (mem_erase.mp (mem_of_mem_erase h3m)).1
              have h3L := mem_of_mem_erase (mem_of_mem_erase h3m)
              have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
                (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
                (by rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
              have hAcL3_le1 : (q.A cL₃).card ≤ 1 := by
                rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumL_le7; omega
              by_cases hv1S3 : v1 ∉ q.S cL₃
              · have := (hdeg2_3 v1 hv1_8 hd1_2 cL₃ h3L hv1S3).2.1; omega
              · push Not at hv1S3
                have hw3_3 : q.w cL₃ = 3 := q.w_eq3_of_mem_S_light_P8 hv1P hv1d8 (mfp h3L).2 hv1S3
                have ha3_0 : q.a cL₃ = 0 := by have := q.hw_eq cL₃; omega
                have hexu : ∃ u ∈ q.P9.erase q.s, u ∉ q.A cL₃ := by
                  by_contra hall; push Not at hall
                  have hle := clc (show q.P9.erase q.s ⊆ q.A cL₃ from fun u hu => hall u hu)
                  rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1] at hle; omega
                obtain ⟨u, huE, hunot3⟩ := hexu
                have hus := (mem_erase.mp huE).1
                have huP := (mfp (mem_of_mem_erase huE)).1; have hud9 := (mfp (mem_of_mem_erase huE)).2
                have huB : u ∈ Bc := hBc_eq.symm ▸ mem_erase.mpr ⟨hus, huP⟩
                have huA := (mfp huB).1; have hub := (mfp huB).2
                have hav3 := q.avail_ge_sub u cL₃ (q.not_mem_S_P9_of_a0 huP hud9 ha3_0)
                have hdegu3 : q.dR R u ≤ 3 := by have := q.degR_le_need R huP; dsimp only [need] at this; rw [if_neg hus] at this; omega
                have hsw := q.swap_nat huP huA (by omega) hunot3 (by dsimp only [cap]; omega)
                rw [q.hcAv] at hsw
                rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> omega
            ·
              have hd1_1 : q.dR R v1 = 1 := by omega
              have hex1 : ∃ cL₁ ∈ q.Lg, v1 ∉ q.S cL₁ ∧ v1 ∉ q.A cL₁ := by
                by_contra hall; push Not at hall
                have hLout2 := (hP8_Lout2 v1 hv1P hv1d8).2
                have hdisj : Disjoint (q.Lg.filter fun cL => v1 ∉ q.S cL) {c} :=
                  disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
                have hsub : (q.Lg.filter fun cL => v1 ∉ q.S cL) ∪ {c} ⊆ univ.filter fun x => v1 ∈ q.A x :=
                  union_subset (fun x hx => mfr ⟨mem_univ _, hall x (mfp hx).1 (mfp hx).2⟩)
                    (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hv1A⟩)
                have hle := clc hsub
                rw [cuod hdisj, card_singleton, q.hAdeg v1 hv1P, if_neg hv1s] at hle; dsimp only [d2] at hv1d8; omega
              obtain ⟨cL₁, h1L, hv1S1, hv1not1⟩ := hex1
              have hA1_4 := hdeg1_4 v1 hv1_8 hd1_1 cL₁ h1L hv1S1 hv1not1
              have hA1eq : q.A cL₁ = q.P.erase v1 :=
                eoscl (fun x hx => mem_erase.mpr ⟨fun h => hv1not1 (h ▸ hx), q.hAsub cL₁ hx⟩)
                  (by rw [ceom hv1P, q.hP5, hA1_4])
              have hv2_in1 : v2 ∈ q.A cL₁ := hA1eq.symm ▸ mem_erase.mpr ⟨hv12.symm, hv2P⟩
              have hd2_1 : q.dR R v2 = 1 := by
                have hpos2 := q.degR_pos_of_mem_A hcR hv2A
                have hdisj : Disjoint (R.filter fun x => v2 ∈ q.A x) {cL₁} :=
                  disjoint_singleton_right.mpr fun h => by have := hR_heavy cL₁ (mfp h).1; have := (mfp h1L).2; omega
                have hsub : (R.filter fun x => v2 ∈ q.A x) ∪ {cL₁} ⊆ univ.filter fun x => v2 ∈ q.A x :=
                  union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                    (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hv2_in1⟩)
                have hle := clc hsub
                rw [cuod hdisj, card_singleton, q.hAdeg v2 hv2P, if_neg hv2s] at hle
                dsimp only [dR, d2] at hpos2 hv2d8 ⊢; omega
              have hLout2_v2 := (hP8_Lout2 v2 hv2P hv2d8).2
              have her1 : 1 ≤ ((q.Lg.filter fun cL => v2 ∉ q.S cL).erase cL₁).card := by
                by_cases hmem : cL₁ ∈ q.Lg.filter fun cL => v2 ∉ q.S cL
                · rw [ceom hmem]; omega
                · rw [erase_eq_of_notMem hmem]; omega
              obtain ⟨cL₂, hcL2e⟩ := card_pos.mp her1
              have hne21 := (mem_erase.mp hcL2e).1
              have h2L := (mfp (mem_of_mem_erase hcL2e)).1
              have hv2S2 := (mfp (mem_of_mem_erase hcL2e)).2
              have hv2not2 : v2 ∉ q.A cL₂ := fun hv2A2 => by
                have hc1 : c ≠ cL₁ := fun h => by have := hR_heavy c hcR; have h4 := (mfp h1L).2; rw [← h] at h4; omega
                have hc2 : c ≠ cL₂ := fun h => by have := hR_heavy c hcR; have h4 := (mfp h2L).2; rw [← h] at h4; omega
                have hsub : ({c, cL₁, cL₂} : Finset (Fin 6)) ⊆ univ.filter fun y => v2 ∈ q.A y := fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
                have hc3 : ({c, cL₁, cL₂} : Finset (Fin 6)).card = 3 := by
                  rw [card_insert_of_notMem (by simp [hc1, hc2]), card_pair hne21.symm]
                have hle := hc3.symm.trans_le (clc hsub)
                rw [q.hAdeg v2 hv2P, if_neg hv2s] at hle; dsimp only [d2] at hv2d8; omega
              have hA2_4 := hdeg1_4 v2 hv2_8 hd2_1 cL₂ h2L hv2S2 hv2not2
              have hAc_eq4 : (q.A c).card = 4 := by
                have hsubL : ({cL₁, cL₂} : Finset (Fin 6)) ⊆ q.Lg := fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
                have hleL := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsubL
                rw [sum_pair hne21.symm, hA1_4, hA2_4] at hleL
                have hleH := single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) (hR_subH hcR); omega
              have hw1_4 := ((q.stuck_light_lb hb_lt hv1A hv1b (mfp h1L).2 hv1S1 hv1not1).2.1 hd1_1 hv1d8).2 (by omega)
              have hw2_4 := ((q.stuck_light_lb hb_lt hv2A hv2b (mfp h2L).2 hv2S2 hv2not2).2.1 hd2_1 hv2d8).2 (by omega)
              obtain ⟨cL₃, h3L, h3ne1, h3ne2, h3pos, _, _⟩ := hL3_third_pos cL₁ cL₂ hne21.symm h1L h2L hw1_4 hw2_4 hA1_4 hA2_4
              have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
                (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
                (by rw [card_insert_of_notMem (by simp [hne21.symm, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
              have hleH := single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) (hR_subH hcR)
              rw [hLeq, sum_insert (by simp [hne21.symm, h3ne1.symm]), sum_pair h3ne2.symm, hA1_4, hA2_4] at hsumHL; omega
          ·
            have hb2 : b = 2 := by omega
            have hBc_P8_ne : (Bc ∩ q.P8).Nonempty := by
              by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
              have hsub : Bc ⊆ q.P9.erase q.s := fun v hv => by
                have hvP := q.hAsub c (mfp hv).1; have hvs := (mem_erase.mp (hBc_sub hv)).1
                rcases hP5.1 v hvP with hd8 | hd9
                · exact absurd (mem_inter.mpr ⟨hv, mfr ⟨hvP, hd8⟩⟩) (hemp ▸ notMem_empty v)
                · exact mem_erase.mpr ⟨hvs, mfr ⟨hvP, hd9⟩⟩
              have hle := clc hsub
              rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1] at hle
              change b + 1 ≤ Bc.card at hb_ge; omega
            obtain ⟨v1, hv1m⟩ := hBc_P8_ne
            have hv1B := (mem_inter.mp hv1m).1; have hv1_8 := (mem_inter.mp hv1m).2
            have hv1A := (mfp hv1B).1; have hv1b := (mfp hv1B).2
            have hv1P := (mfp hv1_8).1; have hv1d8 := (mfp hv1_8).2
            have hv1s : v1 ≠ q.s := fun h => by rw [h] at hv1d8; omega
            have hdeg1_le2 : q.dR R v1 ≤ 2 := by have := q.degR_le_need R hv1P; dsimp only [need] at this; rw [if_neg hv1s] at this; omega
            have hdeg1_pos : 1 ≤ q.dR R v1 := q.degR_pos_of_mem_A hcR hv1A
            by_cases hd1_1 : q.dR R v1 = 1
            · rcases q.cA_cases with ⟨hw5_3, hcA20⟩ | ⟨hw5_4, hcA22⟩
              ·
                have hall : ∀ cL ∈ q.Lg.filter (fun cL => v1 ∉ q.S cL), v1 ∈ q.A cL := fun cL hcL => by
                  by_contra hvnot
                  have hcLL := (mfp hcL).1; have hvSL := (mfp hcL).2
                  have havL := q.avail_ge_sub v1 cL hvSL
                  have hAcL4 : (q.A cL).card ≤ 4 := by
                    have hsub : q.A cL ⊆ q.P.erase v1 := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
                    exact (clc hsub).trans (by rw [ceom hv1P, q.hP5])
                  have hsw := q.swap_nat hv1P hv1A (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
                  rw [hcA20, q.hcAv] at hsw; have := (mfp hcLL).2; omega
                have hLout2 := (hP8_Lout2 v1 hv1P hv1d8).2
                have hdisj : Disjoint (q.Lg.filter fun cL => v1 ∉ q.S cL) {c} :=
                  disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
                have hsub : (q.Lg.filter fun cL => v1 ∉ q.S cL) ∪ {c} ⊆ univ.filter fun x => v1 ∈ q.A x :=
                  union_subset (fun x hx => mfr ⟨mem_univ _, hall x hx⟩)
                    (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hv1A⟩)
                have hle := clc hsub
                rw [cuod hdisj, card_singleton, q.hAdeg v1 hv1P, if_neg hv1s] at hle; dsimp only [d2] at hv1d8; omega
              ·
                have hallL4 : ∀ cL ∈ q.Lg, q.w cL = 4 ∧ q.b cL = 0 := fun cL hcL => by
                  have hle4 := (mfp hcL).2; have hge4 := hw5_4 ▸ q.hw_sort cL 5 (by omega)
                  have := q.hw_eq cL; exact ⟨by omega, by omega⟩
                have hLmiss2 : 2 ≤ (q.Lg.filter fun cL => v1 ∉ q.A cL).card := by
                  have hin1 : (q.Lg.filter fun cL => v1 ∈ q.A cL).card ≤ 1 := by
                    have hdisj : Disjoint (q.Lg.filter fun cL => v1 ∈ q.A cL) {c} :=
                      disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
                    have hsub : (q.Lg.filter fun cL => v1 ∈ q.A cL) ∪ {c} ⊆ univ.filter fun x => v1 ∈ q.A x :=
                      union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                        (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hv1A⟩)
                    have hle := clc hsub
                    rw [cuod hdisj, card_singleton, q.hAdeg v1 hv1P, if_neg hv1s] at hle; dsimp only [d2] at hv1d8; omega
                  have hsp := cfacfn (s := q.Lg) (p := fun cL => v1 ∈ q.A cL); omega
                obtain ⟨cL₁, hcL1, cL₂, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < (q.Lg.filter fun cL => v1 ∉ q.A cL).card)
                have h1L := (mfp hcL1).1; have h2L := (mfp hcL2).1
                have hA4_of : ∀ cL ∈ ({cL₁, cL₂} : Finset (Fin 6)), q.A cL = q.P.erase v1 := fun cL hcLm => by
                  have hcLf : cL ∈ q.Lg.filter fun x => v1 ∉ q.A x := by
                    simp only [mem_insert, mem_singleton] at hcLm; rcases hcLm with rfl | rfl <;> assumption
                  have hcLL := (mfp hcLf).1; have hvnot := (mfp hcLf).2
                  have hvSL := q.not_mem_S_P8_of_b0 hv1P hv1d8 (hallL4 cL hcLL).2
                  have havL := q.avail_ge_sub v1 cL hvSL
                  have hsub : q.A cL ⊆ q.P.erase v1 := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
                  have hAcL4 : (q.A cL).card ≤ 4 := (clc hsub).trans (by rw [ceom hv1P, q.hP5])
                  have hsw := q.swap_nat hv1P hv1A (by have := (hallL4 cL hcLL).1; omega) hvnot (by dsimp only [cap]; have := (hallL4 cL hcLL).1; omega)
                  rw [hcA22, q.hcAv] at hsw; have := (hallL4 cL hcLL).1
                  have h4 : (q.A cL).card = 4 := by omega
                  exact eoscl hsub (by rw [ceom hv1P, q.hP5, h4])
                have hA1_4 : (q.A cL₁).card = 4 := by rw [hA4_of cL₁ (by simp), ceom hv1P, q.hP5]
                have hA2_4 : (q.A cL₂).card = 4 := by rw [hA4_of cL₂ (by simp), ceom hv1P, q.hP5]
                obtain ⟨cL₃, h3L, h3ne1, h3ne2, _, _, _⟩ := hL3_third_pos cL₁ cL₂ hne12 h1L h2L (hallL4 cL₁ h1L).1 (hallL4 cL₂ h2L).1 hA1_4 hA2_4
                have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
                  (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
                  (by rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
                have hAcL3_le1 : (q.A cL₃).card ≤ 1 := by
                  have hleH := single_le_sum (f := fun x => (q.A x).card) (fun _ _ => Nat.zero_le _) (hR_subH hcR)
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm, hA1_4, hA2_4] at hsumHL; omega
                obtain ⟨v2, hv2e⟩ := card_pos.mp (by rw [ceom hv1_8, hP5.2.2.1]; omega : 0 < (q.P8.erase v1).card)
                have hv2ne := (mem_erase.mp hv2e).1; have hv2_8 := mem_of_mem_erase hv2e
                have hv2P := (mfp hv2_8).1; have hv2d8 := (mfp hv2_8).2
                have hv2s : v2 ≠ q.s := fun h => by rw [h] at hv2d8; omega
                have hv2_1 : v2 ∈ q.A cL₁ := (hA4_of cL₁ (by simp)).symm ▸ mem_erase.mpr ⟨hv2ne, hv2P⟩
                have hv2_2 : v2 ∈ q.A cL₂ := (hA4_of cL₂ (by simp)).symm ▸ mem_erase.mpr ⟨hv2ne, hv2P⟩
                have hv2not3 : v2 ∉ q.A cL₃ := fun hv2_3 => by
                  have hsub : ({cL₁, cL₂, cL₃} : Finset (Fin 6)) ⊆ univ.filter fun y => v2 ∈ q.A y := fun y hy => by
                    simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
                  have hc3 : ({cL₁, cL₂, cL₃} : Finset (Fin 6)).card = 3 := by
                    rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm]
                  have hle := hc3.symm.trans_le (clc hsub)
                  rw [q.hAdeg v2 hv2P, if_neg hv2s] at hle; dsimp only [d2] at hv2d8; omega
                have := ((q.light_swap_from_4 (hallL4 cL₁ h1L).1 hA1_4 (mfp h3L).2).2 (hallL4 cL₃ h3L).1
                  ⟨v2, hv2_8, hv2_1, hv2not3⟩).2 hcA22; omega
            ·
              have hd1_2 : q.dR R v1 = 2 := by omega
              have hsumH4 : 4 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
                obtain ⟨c', hc'⟩ := card_pos.mp (by rw [ceom (mfr ⟨hcR, hv1A⟩)]; dsimp only [dR] at hd1_2; omega :
                  0 < ((R.filter fun x => v1 ∈ q.A x).erase c).card)
                have hc'ne := (mem_erase.mp hc').1; have hc'H := hR_subH (mfp (mem_of_mem_erase hc')).1
                have hc'pos : 1 ≤ (q.A c').card := card_pos.mpr ⟨v1, (mfp (mem_of_mem_erase hc')).2⟩
                have hsub : ({c, c'} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hR_subH hcR; exact hc'H
                have hle := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsub
                rw [sum_pair hc'ne.symm] at hle; omega
              have hLin1 : 1 ≤ (q.Lg.filter fun cL => v1 ∈ q.S cL).card := by
                have hHin1 : (q.Hv.filter fun x => v1 ∈ q.S x).card ≤ 1 := by
                  have hdisj : Disjoint (q.Hv.filter fun x => v1 ∈ q.S x) (R.filter fun x => v1 ∈ q.A x) :=
                    dlp fun x h1 h2 => q.not_mem_S_of_mem_A (mfp h2).2 (mfp h1).2
                  have hsub : (q.Hv.filter fun x => v1 ∈ q.S x) ∪ (R.filter fun x => v1 ∈ q.A x) ⊆ q.Hv :=
                    union_subset (fs _ _) ((fs _ _).trans hR_subH)
                  have hle := clc hsub; rw [cuod hdisj, hH3] at hle
                  dsimp only [dR] at hd1_2; omega
                have hu : (q.Hv.filter fun x => v1 ∈ q.S x) ∪ (q.Lg.filter fun cL => v1 ∈ q.S cL) = univ.filter fun x => v1 ∈ q.S x := by
                  ext x; simp only [mem_union, mem_filter, mem_univ, true_and, Hv, Lg]
                  have := q.w_ne5 x
                  exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h,
                    fun h => if hx : 6 ≤ q.w x then Or.inl ⟨hx, h⟩ else Or.inr ⟨by omega, h⟩⟩
                have hd : Disjoint (q.Hv.filter fun x => v1 ∈ q.S x) (q.Lg.filter fun cL => v1 ∈ q.S cL) :=
                  dlp fun x h1 h2 => by have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
                have hc2 : (univ.filter fun x : Fin 6 => v1 ∈ q.S x).card = 2 := by
                  rw [q.inS_card v1]; have := q.d4_d3_of_P8 hv1P hv1d8; omega
                rw [← hu, cuod hd] at hc2; omega
              have hLin_eq1 : (q.Lg.filter fun cL => v1 ∈ q.S cL).card = 1 := by
                have := (hP8_Lout2 v1 hv1P hv1d8).1; omega
              obtain ⟨cL₃, hcL3eq⟩ := card_eq_one.mp hLin_eq1
              have hcL3m : cL₃ ∈ q.Lg.filter fun cL => v1 ∈ q.S cL := hcL3eq.symm ▸ mem_singleton_self cL₃
              have h3L := (mfp hcL3m).1; have hv1S3 := (mfp hcL3m).2
              have hw3_3 : q.w cL₃ = 3 := q.w_eq3_of_mem_S_light_P8 hv1P hv1d8 (mfp h3L).2 hv1S3
              have ha3_0 : q.a cL₃ = 0 := by have := q.hw_eq cL₃; omega
              have hcA20 : q.cA = 20 := by
                rcases q.cA_cases with ⟨_, h⟩ | ⟨hw5_4, _⟩
                · exact h
                · have := q.hw_sort cL₃ 5 (by omega); omega
              have hLout_eq2 : (q.Lg.filter fun cL => v1 ∉ q.S cL).card = 2 := by
                have hsp := cfacfn (s := q.Lg) (p := fun cL => v1 ∈ q.S cL); omega
              obtain ⟨cL₁, cL₂, hne12, hLout_eq⟩ := card_eq_two.mp hLout_eq2
              have h1m : cL₁ ∈ q.Lg.filter fun cL => v1 ∉ q.S cL := hLout_eq.symm ▸ mem_insert_self cL₁ {cL₂}
              have h2m : cL₂ ∈ q.Lg.filter fun cL => v1 ∉ q.S cL := hLout_eq.symm ▸ mem_insert_of_mem (mem_singleton_self cL₂)
              have h1L := (mfp h1m).1; have h2L := (mfp h2m).1
              have h3ne1 : cL₃ ≠ cL₁ := fun h => (mfp h1m).2 (h ▸ hv1S3)
              have h3ne2 : cL₃ ≠ cL₂ := fun h => (mfp h2m).2 (h ▸ hv1S3)
              have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
                (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
                (by rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
              have hv1_notAL : ∀ cL ∈ q.Lg, v1 ∉ q.A cL := fun cL hcLL hvL => by
                have hdisj : Disjoint (R.filter fun x => v1 ∈ q.A x) {cL} :=
                  disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
                have hsub : (R.filter fun x => v1 ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v1 ∈ q.A x :=
                  union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                    (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
                have hle := clc hsub
                rw [cuod hdisj, card_singleton, q.hAdeg v1 hv1P, if_neg hv1s] at hle
                dsimp only [dR, d2] at hd1_2 hv1d8; omega
              have hge3_of : ∀ cL ∈ ({cL₁, cL₂} : Finset (Fin 6)), 3 ≤ (q.A cL).card := fun cL hcLm => by
                have hcLf : cL ∈ q.Lg.filter fun x => v1 ∉ q.S x := by
                  simp only [mem_insert, mem_singleton] at hcLm; rcases hcLm with rfl | rfl <;> assumption
                have hcLL := (mfp hcLf).1; have hvSL := (mfp hcLf).2
                have havL := q.avail_ge_sub v1 cL hvSL
                have hAcL4 : (q.A cL).card ≤ 4 := by
                  have hsub : q.A cL ⊆ q.P.erase v1 := fun x hx => mem_erase.mpr ⟨fun h => hv1_notAL cL hcLL (h ▸ hx), q.hAsub cL hx⟩
                  exact (clc hsub).trans (by rw [ceom hv1P, q.hP5])
                have hsw := q.swap_nat hv1P hv1A (by have := (mfp hcLL).2; omega) (hv1_notAL cL hcLL)
                  (by dsimp only [cap]; have := (mfp hcLL).2; omega)
                rw [hcA20, q.hcAv] at hsw; have := (mfp hcLL).2; omega
              have h1_ge3 := hge3_of cL₁ (by simp); have h2_ge3 := hge3_of cL₂ (by simp)
              have hAcL3_le2 : (q.A cL₃).card ≤ 2 := by
                rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
              have hP9_in3 : ∀ u ∈ Bc, q.d2 u = 9 → u ∈ q.A cL₃ := fun u huB hd9 => by
                by_contra hunot3
                have huA := (mfp huB).1; have hub := (mfp huB).2
                have huP := q.hAsub c huA; have hus := (mem_erase.mp (hBc_sub huB)).1
                have hdegu3 : q.dR R u ≤ 3 := by have := q.degR_le_need R huP; dsimp only [need] at this; rw [if_neg hus] at this; omega
                have hav3 := q.avail_ge_sub u cL₃ (q.not_mem_S_P9_of_a0 huP hd9 ha3_0)
                have hsw := q.swap_nat huP huA (by omega) hunot3 (by dsimp only [cap]; omega)
                rw [hcA20, q.hcAv] at hsw; omega
              have hw12_4 : q.w cL₁ = 4 ∧ q.w cL₂ = 4 ∧ (q.A cL₃).card = 2 := by
                have hno_w3 : ∀ cL ∈ ({cL₁, cL₂} : Finset (Fin 6)), q.w cL = 3 → (q.A cL).card = 4 := fun cL hcLm hw3 => by
                  have hcLf : cL ∈ q.Lg.filter fun x => v1 ∉ q.S x := by
                    simp only [mem_insert, mem_singleton] at hcLm; rcases hcLm with rfl | rfl <;> assumption
                  have hcLL := (mfp hcLf).1; have hvSL := (mfp hcLf).2
                  have havL := q.avail_ge_sub v1 cL hvSL
                  have hAcL4 : (q.A cL).card ≤ 4 := by
                    have hsub : q.A cL ⊆ q.P.erase v1 := fun x hx => mem_erase.mpr ⟨fun h => hv1_notAL cL hcLL (h ▸ hx), q.hAsub cL hx⟩
                    exact (clc hsub).trans (by rw [ceom hv1P, q.hP5])
                  have hsw := q.swap_nat hv1P hv1A (by omega) (hv1_notAL cL hcLL) (by dsimp only [cap]; omega)
                  rw [hcA20, q.hcAv] at hsw; omega
                have hno_le1 : (q.A cL₃).card ≤ 1 → False := fun hle1 => by
                  have hP9_cap1 : 2 ≤ (q.P9 ∩ q.A cL₁).card := by
                    have hsub : q.A cL₁ \ (q.P8.erase v1) ⊆ q.P9 ∩ q.A cL₁ := fun x hx => by
                      obtain ⟨hx1, hx8⟩ := mem_sdiff.mp hx; have hxP := q.hAsub cL₁ hx1
                      rcases hP5.1 x hxP with h8 | h9
                      · exact absurd (mem_erase.mpr ⟨fun h => hv1_notAL cL₁ h1L (by rwa [← h]), mfr ⟨hxP, h8⟩⟩) hx8
                      · exact mem_inter.mpr ⟨mfr ⟨hxP, h9⟩, hx1⟩
                    have hsd := csaci (q.A cL₁) (q.P8.erase v1)
                    have hi : (q.A cL₁ ∩ q.P8.erase v1).card ≤ 1 :=
                      (clc inter_subset_right).trans (by rw [ceom hv1_8, hP5.2.2.1])
                    have := clc hsub; omega
                  obtain ⟨u, hu9, hu1, hu3⟩ : ∃ u ∈ q.P9, u ∈ q.A cL₁ ∧ u ∉ q.A cL₃ := by
                    by_contra hall; push Not at hall
                    have := clc (show q.P9 ∩ q.A cL₁ ⊆ q.A cL₃ from fun u hu => hall u (mem_inter.mp hu).1 (mem_inter.mp hu).2)
                    omega
                  have huP := (mfp hu9).1; have hud9 := (mfp hu9).2
                  have hav3 := q.avail_ge_sub u cL₃ (q.not_mem_S_P9_of_a0 huP hud9 ha3_0)
                  have hav1 := q.avail_le_d2_add_m_mul_d34 (q.not_mem_S_of_mem_A hu1)
                  have hm1 : q.m cL₁ = 1 := (q.m_eq1_iff cL₁).mpr (mfp h1L).2
                  have h43 := q.d4_d3_of_P9 huP hud9
                  have hsw := q.swap_nat huP hu1 (by omega) hu3 (by dsimp only [cap]; omega)
                  rw [hm1] at hav1; rw [hcA20, q.hcAv] at hsw
                  by_cases hw3 : q.w cL₁ = 3
                  · have := hno_w3 cL₁ (by simp) hw3; omega
                  · have hw4 : q.w cL₁ = 4 := by have := q.hw_ge3 cL₁; have := (mfp h1L).2; omega
                    omega
                have h3_eq2 : (q.A cL₃).card = 2 := by by_contra hne; exact hno_le1 (by omega)
                have hw1_4 : q.w cL₁ = 4 := by
                  by_contra hne; have hw3 : q.w cL₁ = 3 := by have := q.hw_ge3 cL₁; have := (mfp h1L).2; omega
                  have := hno_w3 cL₁ (by simp) hw3
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
                have hw2_4 : q.w cL₂ = 4 := by
                  by_contra hne; have hw3 : q.w cL₂ = 3 := by have := q.hw_ge3 cL₂; have := (mfp h2L).2; omega
                  have := hno_w3 cL₂ (by simp) hw3
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
                exact ⟨hw1_4, hw2_4, h3_eq2⟩
              have hAc_eq3 : (q.A c).card = 3 := by
                have h123 : (q.A cL₁).card + (q.A cL₂).card + (q.A cL₃).card = 8 := by
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
                have hsumH_eq4 : ∑ x ∈ q.Hv, (q.A x).card = 4 := by
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
                obtain ⟨c', hc'⟩ := card_pos.mp (by rw [ceom (mfr ⟨hcR, hv1A⟩)]; dsimp only [dR] at hd1_2; omega :
                  0 < ((R.filter fun x => v1 ∈ q.A x).erase c).card)
                have hc'ne := (mem_erase.mp hc').1; have hc'H := hR_subH (mfp (mem_of_mem_erase hc')).1
                have hc'pos : 1 ≤ (q.A c').card := card_pos.mpr ⟨v1, (mfp (mem_of_mem_erase hc')).2⟩
                have hsub : ({c, c'} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hR_subH hcR; exact hc'H
                have hle := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsub
                rw [sum_pair hc'ne.symm] at hle; omega
              obtain ⟨c', hc'⟩ := card_pos.mp (by rw [ceom (mfr ⟨hcR, hv1A⟩)]; dsimp only [dR] at hd1_2; omega :
                0 < ((R.filter fun x => v1 ∈ q.A x).erase c).card)
              have hc'ne := (mem_erase.mp hc').1; have hc'R := (mfp (mem_of_mem_erase hc')).1
              have hv1A' := (mfp (mem_of_mem_erase hc')).2
              have hAc'1 : (q.A c').card = 1 := by
                have hsumH_eq4 : ∑ x ∈ q.Hv, (q.A x).card = 4 := by
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
                have hsub : ({c, c'} : Finset (Fin 6)) ⊆ q.Hv := fun x hx => by
                  simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hR_subH hcR; exact hR_subH hc'R
                have hle := sum_le_sum_of_subset (f := fun x => (q.A x).card) hsub
                rw [sum_pair hc'ne.symm, hAc_eq3] at hle
                have hpos' : 1 ≤ (q.A c').card := card_pos.mpr ⟨v1, hv1A'⟩; omega
              have hAcL1_eq3 : (q.A cL₁).card = 3 := by
                rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
              obtain ⟨b', hb'_lt, hb'_ge⟩ := q.stuck_witness hc'R (hstuck c' hc'R)
              have hb'0 : b' = 0 := by omega
              have hAc'eq : q.A c' = {v1} := eoscl (fun x hx => by
                have h1 : (q.A c').card = 1 := hAc'1
                obtain ⟨y, hy⟩ := card_eq_one.mp h1
                have hy1 : v1 = y := mem_singleton.mp (hy ▸ hv1A')
                rw [hy, ← hy1] at hx; exact hx) (by rw [card_singleton, hAc'1])
              have hav'1 : q.av v1 c' = 1 := by
                obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((q.A c').filter fun v => q.av v c' + 1 ≤ q.dR R v + b').card)
                have hxv1 : x = v1 := mem_singleton.mp (hAc'eq ▸ (mfp hx).1)
                have hle := (mfp hx).2; rw [hxv1, hd1_2, hb'0] at hle
                have hpos := q.hAval c' v1 hv1A'; change 1 ≤ q.av v1 c' at hpos; omega
              have hav1L := q.avail_ge_sub v1 cL₁ (mfp h1m).2
              have hsw := q.swap_nat hv1P hv1A' (by omega) (hv1_notAL cL₁ h1L) (by dsimp only [cap]; omega)
              rw [hcA20, q.hcAv] at hsw; omega
    have hdeg_ge2_of_le10 : ∀ c ∈ R, q.w c ≤ 10 → ∀ b < (q.A c).card,
        b + 1 ≤ ((q.A c).filter fun v => q.av v c + 1 ≤ q.dR R v + b).card →
        ∀ v ∈ q.A c, q.av v c + 1 ≤ q.dR R v + b → 2 ≤ q.dR R v := fun c hcR hwc10 b hb_lt hb_ge v hvA hvb => by
      have hAc2 := hAc_le2_of_le10 c hcR hwc10
      have hb_le1 : b ≤ 1 := by omega
      have hvP := q.hAsub c hvA
      have hvs : v ≠ q.s := fun h => hno_s_in_Bc c hcR hwc10 b hb_lt (h ▸ hvA) (h ▸ hvb)
      by_contra hlt
      have hdeg1 : q.dR R v = 1 := by have := q.degR_pos_of_mem_A hcR hvA; omega
      have hb1 : b = 1 := by
        by_contra hne1; have hb0 : b = 0 := by omega
        have hpos := q.hAval c v hvA; change 1 ≤ q.av v c at hpos; omega
      have hAc_eq2 : (q.A c).card = 2 := by omega
      rcases hP5.1 v hvP with hd8 | hd9
      ·
        rcases q.cA_cases with ⟨_, hcA20⟩ | ⟨hw5_4, hcA22⟩
        · have hall : ∀ cL ∈ q.Lg.filter (fun cL => v ∉ q.S cL), v ∈ q.A cL := fun cL hcL => by
            by_contra hvnot
            have hcLL := (mfp hcL).1; have hvSL := (mfp hcL).2
            have havL := q.avail_ge_sub v cL hvSL
            have hAcL4 : (q.A cL).card ≤ 4 := by
              have hsub : q.A cL ⊆ q.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
              exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
            have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
            rw [hcA20, q.hcAv] at hsw; have := (mfp hcLL).2; omega
          have hLout2 := (hP8_Lout2 v hvP hd8).2
          have hdisj : Disjoint (q.Lg.filter fun cL => v ∉ q.S cL) {c} :=
            disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
          have hsub : (q.Lg.filter fun cL => v ∉ q.S cL) ∪ {c} ⊆ univ.filter fun x => v ∈ q.A x :=
            union_subset (fun x hx => mfr ⟨mem_univ _, hall x hx⟩)
              (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvA⟩)
          have hle := clc hsub
          rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [d2] at hd8; omega
        · have hallL4 : ∀ cL ∈ q.Lg, q.w cL = 4 ∧ q.b cL = 0 := fun cL hcL => by
            have hle4 := (mfp hcL).2; have hge4 := hw5_4 ▸ q.hw_sort cL 5 (by omega)
            have := q.hw_eq cL; exact ⟨by omega, by omega⟩
          have hLmiss2 : 2 ≤ (q.Lg.filter fun cL => v ∉ q.A cL).card := by
            have hin1 : (q.Lg.filter fun cL => v ∈ q.A cL).card ≤ 1 := by
              have hdisj : Disjoint (q.Lg.filter fun cL => v ∈ q.A cL) {c} :=
                disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; have := hR_heavy c hcR; omega
              have hsub : (q.Lg.filter fun cL => v ∈ q.A cL) ∪ {c} ⊆ univ.filter fun x => v ∈ q.A x :=
                union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
                  (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvA⟩)
              have hle := clc hsub
              rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [d2] at hd8; omega
            have hsp := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.A cL); omega
          obtain ⟨cL₁, hcL1, cL₂, hcL2, hne12⟩ := one_lt_card.mp (by omega : 1 < (q.Lg.filter fun cL => v ∉ q.A cL).card)
          have h1L := (mfp hcL1).1; have h2L := (mfp hcL2).1
          have hA1eq : q.A cL₁ = q.P.erase v := by
            have hvnot := (mfp hcL1).2
            have hvSL := q.not_mem_S_P8_of_b0 hvP hd8 (hallL4 cL₁ h1L).2
            have h1p := (q.stuck_light_lb hb_lt hvA hvb (mfp h1L).2 hvSL hvnot).2.1 hdeg1 hd8
            exact eoscl (fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL₁ hx⟩)
              (by rw [ceom hvP, q.hP5, h1p.1])
          have hA2eq : q.A cL₂ = q.P.erase v := by
            have hvnot := (mfp hcL2).2
            have hvSL := q.not_mem_S_P8_of_b0 hvP hd8 (hallL4 cL₂ h2L).2
            have h2p := (q.stuck_light_lb hb_lt hvA hvb (mfp h2L).2 hvSL hvnot).2.1 hdeg1 hd8
            exact eoscl (fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL₂ hx⟩)
              (by rw [ceom hvP, q.hP5, h2p.1])
          let Bc := (q.A c).filter fun x => q.av x c + 1 ≤ q.dR R x + b
          have hvB : v ∈ Bc := mfr ⟨hvA, hvb⟩
          obtain ⟨w, hwE⟩ := card_pos.mp (by rw [ceom hvB]; change b + 1 ≤ Bc.card at hb_ge; omega : 0 < (Bc.erase v).card)
          have hwv := (mem_erase.mp hwE).1; have hwB := mem_of_mem_erase hwE
          have hwA := (mfp hwB).1; have hwb := (mfp hwB).2; have hwP := q.hAsub c hwA
          have hws : w ≠ q.s := fun h => hno_s_in_Bc c hcR hwc10 b hb_lt (h ▸ hwA) (h ▸ hwb)
          have hw1 : w ∈ q.A cL₁ := hA1eq.symm ▸ mem_erase.mpr ⟨hwv, hwP⟩
          have hw2 : w ∈ q.A cL₂ := hA2eq.symm ▸ mem_erase.mpr ⟨hwv, hwP⟩
          rcases hP5.1 w hwP with hwd8 | hwd9
          · have hc1 : c ≠ cL₁ := fun h => by have := hR_heavy c hcR; have h4 := (hallL4 cL₁ h1L).1; rw [← h] at h4; omega
            have hc2 : c ≠ cL₂ := fun h => by have := hR_heavy c hcR; have h4 := (hallL4 cL₂ h2L).1; rw [← h] at h4; omega
            have hsub : ({c, cL₁, cL₂} : Finset (Fin 6)) ⊆ univ.filter fun y => w ∈ q.A y := fun y hy => by
              simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
            have hc3 : ({c, cL₁, cL₂} : Finset (Fin 6)).card = 3 := by
              rw [card_insert_of_notMem (by simp [hc1, hc2]), card_pair hne12]
            have hle := hc3.symm.trans_le (clc hsub)
            rw [q.hAdeg w hwP, if_neg hws] at hle; dsimp only [d2] at hwd8; omega
          · have hdegw1 : q.dR R w = 1 := by
              have hposw := q.degR_pos_of_mem_A hcR hwA
              have hdisj : Disjoint (R.filter fun y => w ∈ q.A y) {cL₁, cL₂} := dlp fun y h1 h2 => by
                have hy6 := hR_heavy y (mfp h1).1
                simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl
                · have := (hallL4 y h1L).1; omega
                · have := (hallL4 y h2L).1; omega
              have hsub : (R.filter fun y => w ∈ q.A y) ∪ {cL₁, cL₂} ⊆ univ.filter fun y => w ∈ q.A y :=
                union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
                  (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
              have hle := clc hsub
              rw [cuod hdisj, card_pair hne12, q.hAdeg w hwP, if_neg hws] at hle
              dsimp only [dR, d2] at hposw hwd9 ⊢; omega
            by_cases hw8 : q.w c ≤ 8
            · have hav2 := q.avail_ge2_P9_of_w8 hwP hwd9 hw8 (q.not_mem_S_of_mem_A hwA); omega
            ·
              have hA1_4 : (q.A cL₁).card = 4 := by rw [hA1eq, ceom hvP, q.hP5]
              have hA2_4 : (q.A cL₂).card = 4 := by rw [hA2eq, ceom hvP, q.hP5]
              obtain ⟨cL₃, h3L, h3ne1, h3ne2, _, _, _⟩ := hL3_third_pos cL₁ cL₂ hne12 h1L h2L (hallL4 cL₁ h1L).1 (hallL4 cL₂ h2L).1 hA1_4 hA2_4
              have hwnot3 : w ∉ q.A cL₃ := fun hw3 => by
                have hc1 : c ≠ cL₁ := fun h => by have := hR_heavy c hcR; have h4 := (hallL4 cL₁ h1L).1; rw [← h] at h4; omega
                have hc2 : c ≠ cL₂ := fun h => by have := hR_heavy c hcR; have h4 := (hallL4 cL₂ h2L).1; rw [← h] at h4; omega
                have hc3' : c ≠ cL₃ := fun h => by have := hR_heavy c hcR; have h4 := (hallL4 cL₃ h3L).1; rw [← h] at h4; omega
                have hsub : ({c, cL₁, cL₂, cL₃} : Finset (Fin 6)) ⊆ univ.filter fun y => w ∈ q.A y := fun y hy => by
                  simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩
                have hc4 : ({c, cL₁, cL₂, cL₃} : Finset (Fin 6)).card = 4 := by
                  rw [card_insert_of_notMem (by simp [hc1, hc2, hc3']), card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm]
                have hle := hc4.symm.trans_le (clc hsub)
                rw [q.hAdeg w hwP, if_neg hws] at hle; dsimp only [d2] at hwd9; omega
              have hwS3 : w ∈ q.S cL₃ := by
                by_contra hnotS
                exact (q.stuck_light_lb hb_lt hwA hwb (mfp h3L).2 hnotS hwnot3).1 hdegw1 hwd9
              have hav2 := q.avail_ge_12_sub_of_in_w4 hwP hwd9 (hallL4 cL₃ h3L).1 hwS3 (by omega) (q.not_mem_S_of_mem_A hwA)
              omega
      ·
        by_cases hw8 : q.w c ≤ 8
        · have hav2 := q.avail_ge2_P9_of_w8 hvP hd9 hw8 (q.not_mem_S_of_mem_A hvA); omega
        · have hall : ∀ cL ∈ q.Lg.filter (fun cL => v ∉ q.S cL), v ∈ q.A cL := fun cL hcL => by
            by_contra hvnot
            exact (q.stuck_light_lb hb_lt hvA hvb (mfp (mfp hcL).1).2 (mfp hcL).2 hvnot).1 hdeg1 hd9
          have hLout_le2 : (q.Lg.filter fun cL => v ∉ q.S cL).card ≤ 2 := by
            have hdisj : Disjoint (q.Lg.filter fun cL => v ∉ q.S cL) {c} :=
              disjoint_singleton_right.mpr fun h => by have := (mfp (mfp h).1).2; omega
            have hsub : (q.Lg.filter fun cL => v ∉ q.S cL) ∪ {c} ⊆ univ.filter fun y => v ∈ q.A y :=
              union_subset (fun y hy => mfr ⟨mem_univ _, hall y hy⟩)
                (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hvA⟩)
            have hle := clc hsub
            rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [d2] at hd9; omega
          have hLin1 : 1 ≤ (q.Lg.filter fun cL => v ∈ q.S cL).card := by
            have hsp := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.S cL); omega
          obtain ⟨cL₀, hcL0⟩ := card_pos.mp hLin1
          have hw4_0 : q.w cL₀ = 4 := q.w_eq4_of_mem_S_light_P9 hvP hd9 (mfp (mfp hcL0).1).2 (mfp hcL0).2
          have hav2 := q.avail_ge_12_sub_of_in_w4 hvP hd9 hw4_0 (mfp hcL0).2 (by omega) (q.not_mem_S_of_mem_A hvA)
          omega
    obtain ⟨b0, hb0_lt, hb0_ge⟩ := q.stuck_witness hc0R (hstuck c0 hc0R)
    have hAc0_2 := hAc_le2_of_le10 c0 hc0R hwc0_le10
    obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < ((q.A c0).filter fun v => q.av v c0 + 1 ≤ q.dR R v + b0).card)
    have hvA := (mfp hvB).1; have hvb := (mfp hvB).2; have hvP := q.hAsub c0 hvA
    have hvs : v ≠ q.s := fun h => hno_s_in_Bc c0 hc0R hwc0_le10 b0 hb0_lt (h ▸ hvA) (h ▸ hvb)
    have hdeg2 := hdeg_ge2_of_le10 c0 hc0R hwc0_le10 b0 hb0_lt hb0_ge v hvA hvb
    rcases hP5.1 v hvP with hd8 | hd9
    ·
      have hdeg_eq2 : q.dR R v = 2 := by
        have := q.degR_le_need R hvP; dsimp only [need] at this; rw [if_neg hvs] at this; omega
      have hLin1 : 1 ≤ (q.Lg.filter fun cL => v ∈ q.S cL).card := by
        have hHin1 : (q.Hv.filter fun x => v ∈ q.S x).card ≤ 1 := by
          have hdisj : Disjoint (q.Hv.filter fun x => v ∈ q.S x) (R.filter fun x => v ∈ q.A x) :=
            dlp fun x h1 h2 => q.not_mem_S_of_mem_A (mfp h2).2 (mfp h1).2
          have hsub : (q.Hv.filter fun x => v ∈ q.S x) ∪ (R.filter fun x => v ∈ q.A x) ⊆ q.Hv :=
            union_subset (fs _ _) ((fs _ _).trans hR_subH)
          have hle := clc hsub; rw [cuod hdisj, hH3] at hle; dsimp only [dR] at hdeg_eq2; omega
        have hu : (q.Hv.filter fun x => v ∈ q.S x) ∪ (q.Lg.filter fun cL => v ∈ q.S cL) = univ.filter fun x => v ∈ q.S x := by
          ext x; simp only [mem_union, mem_filter, mem_univ, true_and, Hv, Lg]
          have := q.w_ne5 x
          exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h,
            fun h => if hx : 6 ≤ q.w x then Or.inl ⟨hx, h⟩ else Or.inr ⟨by omega, h⟩⟩
        have hd : Disjoint (q.Hv.filter fun x => v ∈ q.S x) (q.Lg.filter fun cL => v ∈ q.S cL) :=
          dlp fun x h1 h2 => by have := (mfp (mfp h1).1).2; have := (mfp (mfp h2).1).2; omega
        have hc2 : (univ.filter fun x : Fin 6 => v ∈ q.S x).card = 2 := by
          rw [q.inS_card v]; have := q.d4_d3_of_P8 hvP hd8; omega
        rw [← hu, cuod hd] at hc2; omega
      have hLin_eq1 : (q.Lg.filter fun cL => v ∈ q.S cL).card = 1 := by have := (hP8_Lout2 v hvP hd8).1; omega
      obtain ⟨cL₃, hcL3eq⟩ := card_eq_one.mp hLin_eq1
      have hcL3m : cL₃ ∈ q.Lg.filter fun cL => v ∈ q.S cL := hcL3eq.symm ▸ mem_singleton_self cL₃
      have h3L := (mfp hcL3m).1; have hvS3 := (mfp hcL3m).2
      have hw3_3 : q.w cL₃ = 3 := q.w_eq3_of_mem_S_light_P8 hvP hd8 (mfp h3L).2 hvS3
      have hcA20 : q.cA = 20 := by
        rcases q.cA_cases with ⟨_, h⟩ | ⟨hw5_4, _⟩; exact h; have := q.hw_sort cL₃ 5 (by omega); omega
      have hvS0 : v ∈ q.S 0 := q.w2min_cover_w3 hw3_3 (by omega) hvS3
      have hv_notA0 : v ∉ q.A 0 := fun h => q.not_mem_S_of_mem_A h hvS0
      have hc0_12 : c0 ∈ ({1, 2} : Finset (Fin 6)) := by
        have hH := hR_subH hc0R; rw [hHeavy012] at hH; simp only [mem_insert, mem_singleton] at hH ⊢
        rcases hH with rfl | h1 | h2; exact absurd hvA hv_notA0; exact Or.inl h1; exact Or.inr h2
      have hav0_ge2 : 2 ≤ q.av v c0 := by
        have ⟨h6, h8⟩ := hw12_le8 c0 hc0_12
        by_cases hw6 : q.w c0 = 6
        · have := q.avail_ge_sub v c0 (q.not_mem_S_of_mem_A hvA); omega
        · have hbon := q.avail_ge_w3_multi hvP hd8 (by omega) (q.not_mem_S_of_mem_A hvA)
          rw [hLin_eq1] at hbon; split_ifs at hbon <;> omega
      have hb0_1 : b0 = 1 := by omega
      have hAc0_eq2 : (q.A c0).card = 2 := by omega
      have hv_notAL : ∀ cL ∈ q.Lg, v ∉ q.A cL := fun cL hcLL hvL => by
        have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {cL} :=
          disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
        have hsub : (R.filter fun x => v ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v ∈ q.A x :=
          union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
            (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
        have hle := clc hsub
        rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle
        dsimp only [dR, d2] at hdeg_eq2 hd8; omega
      have hLout_eq2 : (q.Lg.filter fun cL => v ∉ q.S cL).card = 2 := by
        have hsp := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.S cL); omega
      obtain ⟨cL₁, cL₂, hne12, hLout_eq⟩ := card_eq_two.mp hLout_eq2
      have h1m : cL₁ ∈ q.Lg.filter fun cL => v ∉ q.S cL := hLout_eq.symm ▸ mem_insert_self cL₁ {cL₂}
      have h2m : cL₂ ∈ q.Lg.filter fun cL => v ∉ q.S cL := hLout_eq.symm ▸ mem_insert_of_mem (mem_singleton_self cL₂)
      have h1L := (mfp h1m).1; have h2L := (mfp h2m).1
      have hA_eq : ∀ cL ∈ ({cL₁, cL₂} : Finset (Fin 6)), q.A cL = q.P.erase v := fun cL hcLm => by
        have hcLf : cL ∈ q.Lg.filter fun x => v ∉ q.S x := by
          simp only [mem_insert, mem_singleton] at hcLm; rcases hcLm with rfl | rfl <;> assumption
        have hcLL := (mfp hcLf).1; have hvSL := (mfp hcLf).2
        have havL := q.avail_ge_sub v cL hvSL
        have hvnot := hv_notAL cL hcLL
        have hsub : q.A cL ⊆ q.P.erase v := fun x hx => mem_erase.mpr ⟨fun h => hvnot (h ▸ hx), q.hAsub cL hx⟩
        have hAcL4 : (q.A cL).card ≤ 4 := (clc hsub).trans (by rw [ceom hvP, q.hP5])
        have hsw := q.swap_nat hvP hvA (by have := (mfp hcLL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hcLL).2; omega)
        rw [hcA20, q.hcAv] at hsw; have := (mfp hcLL).2
        have h4 : (q.A cL).card = 4 := by omega
        exact eoscl hsub (by rw [ceom hvP, q.hP5, h4])
      let Bc0 := (q.A c0).filter fun x => q.av x c0 + 1 ≤ q.dR R x + b0
      have hvB0 : v ∈ Bc0 := hvB
      have hBc0_2 : 2 ≤ Bc0.card := by change b0 + 1 ≤ Bc0.card at hb0_ge; omega
      obtain ⟨w, hwE⟩ := card_pos.mp (by rw [ceom hvB0]; omega : 0 < (Bc0.erase v).card)
      have hwv := (mem_erase.mp hwE).1; have hwB := mem_of_mem_erase hwE
      have hwA := (mfp hwB).1; have hwb := (mfp hwB).2; have hwP := q.hAsub c0 hwA
      have hws : w ≠ q.s := fun h => hno_s_in_Bc c0 hc0R hwc0_le10 b0 hb0_lt (h ▸ hwA) (h ▸ hwb)
      have hw1 : w ∈ q.A cL₁ := (hA_eq cL₁ (by simp)).symm ▸ mem_erase.mpr ⟨hwv, hwP⟩
      have hw2 : w ∈ q.A cL₂ := (hA_eq cL₂ (by simp)).symm ▸ mem_erase.mpr ⟨hwv, hwP⟩
      have hdegw2 := hdeg_ge2_of_le10 c0 hc0R hwc0_le10 b0 hb0_lt hb0_ge w hwA hwb
      have hdisj : Disjoint (R.filter fun y => w ∈ q.A y) {cL₁, cL₂} := dlp fun y h1 h2 => by
        have hy6 := hR_heavy y (mfp h1).1
        simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl
        · have := (mfp h1L).2; omega
        · have := (mfp h2L).2; omega
      have hsub : (R.filter fun y => w ∈ q.A y) ∪ {cL₁, cL₂} ⊆ univ.filter fun y => w ∈ q.A y :=
        union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
          (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
      have hle := clc hsub
      rw [cuod hdisj, card_pair hne12, q.hAdeg w hwP, if_neg hws] at hle
      dsimp only [dR] at hdegw2
      rcases hP5.1 w hwP with hwd8 | hwd9
      · dsimp only [d2] at hwd8; omega
      · dsimp only [d2] at hwd9; omega
    ·
      have hdeg_le3 : q.dR R v ≤ 3 := by
        have := q.degR_le_need R hvP; dsimp only [need] at this; rw [if_neg hvs] at this; omega
      have hLout2 : 2 ≤ (q.Lg.filter fun cL => v ∉ q.S cL).card := by have := (q.Lout_card_ge hvP).1 hd9; omega
      by_cases hdeg_eq2 : q.dR R v = 2
      ·
        have hex_miss : ∃ cL₁ ∈ q.Lg, v ∉ q.S cL₁ ∧ v ∉ q.A cL₁ := by
          by_contra hall; push Not at hall
          have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) (q.Lg.filter fun cL => v ∉ q.S cL) :=
            dlp fun x h1 h2 => by have := hR_heavy x (mfp h1).1; have := (mfp (mfp h2).1).2; omega
          have hsub : (R.filter fun x => v ∈ q.A x) ∪ (q.Lg.filter fun cL => v ∉ q.S cL) ⊆ univ.filter fun x => v ∈ q.A x :=
            union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
              (fun x hx => mfr ⟨mem_univ _, hall x (mfp hx).1 (mfp hx).2⟩)
          have hle := clc hsub
          rw [cuod hdisj, q.hAdeg v hvP, if_neg hvs] at hle; dsimp only [dR, d2] at hdeg_eq2 hd9; omega
        obtain ⟨cL₁, h1L, hvS1, hvnot1⟩ := hex_miss
        have h1p := (q.stuck_light_lb hb0_lt hvA hvb (mfp h1L).2 hvS1 hvnot1).2.2.1 hdeg_eq2 hd9
        have hA1eq : q.A cL₁ = q.P.erase v :=
          eoscl (fun x hx => mem_erase.mpr ⟨fun h => hvnot1 (h ▸ hx), q.hAsub cL₁ hx⟩)
            (by rw [ceom hvP, q.hP5, h1p.1])
        have hcA22 : q.cA = 22 ∧ q.w 5 = 4 := by
          rcases q.cA_cases with ⟨hw5_3, hcA20⟩ | ⟨hw5_4, h22⟩
          · exfalso
            have hav1L := q.avail_ge_sub v cL₁ hvS1
            have hsw := q.swap_nat hvP hvA (by have := (mfp h1L).2; omega) hvnot1 (by dsimp only [cap]; have := (mfp h1L).2; omega)
            rw [hcA20, q.hcAv, h1p.1] at hsw; have := (mfp h1L).2; omega
          · exact ⟨h22, hw5_4⟩
        have hallL4 : ∀ cL ∈ q.Lg, q.w cL = 4 ∧ q.b cL = 0 := fun cL hcL => by
          have hle4 := (mfp hcL).2; have hge4 := hcA22.2 ▸ q.hw_sort cL 5 (by omega)
          have := q.hw_eq cL; exact ⟨by omega, by omega⟩
        have hP8_deg_le1 : ∀ x ∈ q.P8, q.dR R x ≤ 1 := fun x hx8 => by
          have hxP := (mfp hx8).1; have hxd8 := (mfp hx8).2
          have hHin2 : (q.Hv.filter fun y => x ∈ q.S y).card = 2 := by
            have heq : q.Hv.filter (fun y => x ∈ q.S y) = univ.filter fun y => x ∈ q.S y := by
              ext y; simp only [mem_filter, mem_univ, true_and]; constructor
              · exact fun h => h.2
              · intro hyS; refine ⟨?_, hyS⟩
                by_contra hnotH
                have hyL : y ∈ q.Lg := mfr ⟨mem_univ _, by have := q.w_ne5 y; omega⟩
                exact q.not_mem_S_P8_of_b0 hxP hxd8 (hallL4 y hyL).2 hyS
            rw [heq, q.inS_card x]; have := q.d4_d3_of_P8 hxP hxd8; omega
          have hdisj : Disjoint (q.Hv.filter fun y => x ∈ q.S y) (R.filter fun y => x ∈ q.A y) :=
            dlp fun y h1 h2 => q.not_mem_S_of_mem_A (mfp h2).2 (mfp h1).2
          have hsub : (q.Hv.filter fun y => x ∈ q.S y) ∪ (R.filter fun y => x ∈ q.A y) ⊆ q.Hv :=
            union_subset (fs _ _) ((fs _ _).trans hR_subH)
          have hle := clc hsub; rw [cuod hdisj, hHin2, hH3] at hle; dsimp only [dR]; omega
        have hex12 : ∃ c1 ∈ R, c1 ∈ ({1, 2} : Finset (Fin 6)) ∧ v ∈ q.A c1 := by
          obtain ⟨x1, hx1, x2, hx2, hne⟩ := one_lt_card.mp (by dsimp only [dR] at hdeg_eq2; omega : 1 < (R.filter fun x => v ∈ q.A x).card)
          by_cases hx1_0 : x1 = 0
          · have hx2_ne0 : x2 ≠ 0 := fun h => hne (hx1_0.trans h.symm)
            have hx2H := hR_subH (mfp hx2).1; rw [hHeavy012] at hx2H; simp only [mem_insert, mem_singleton] at hx2H
            refine ⟨x2, (mfp hx2).1, ?_, (mfp hx2).2⟩
            rcases hx2H with h0 | h1 | h2; exact absurd h0 hx2_ne0; simp [h1]; simp [h2]
          · have hx1H := hR_subH (mfp hx1).1; rw [hHeavy012] at hx1H; simp only [mem_insert, mem_singleton] at hx1H
            refine ⟨x1, (mfp hx1).1, ?_, (mfp hx1).2⟩
            rcases hx1H with h0 | h1 | h2; exact absurd h0 hx1_0; simp [h1]; simp [h2]
        obtain ⟨c1, hc1R, hc1_12, hvA1⟩ := hex12
        have hwc1_8 := (hw12_le8 c1 hc1_12).2
        have hAc1_2 := hAc_le2_of_le10 c1 hc1R (by omega)
        obtain ⟨b1, hb1_lt, hb1_ge⟩ := q.stuck_witness hc1R (hstuck c1 hc1R)
        let Bc1 := (q.A c1).filter fun x => q.av x c1 + 1 ≤ q.dR R x + b1
        have hBc1_sub : Bc1 ⊆ q.P9.erase q.s := fun x hx => by
          have hxA := (mfp hx).1; have hxb := (mfp hx).2; have hxP := q.hAsub c1 hxA
          have hxs : x ≠ q.s := fun h => hno_s_in_Bc c1 hc1R (by omega) b1 hb1_lt (h ▸ hxA) (h ▸ hxb)
          rcases hP5.1 x hxP with hxd8 | hxd9
          · have h2 := hdeg_ge2_of_le10 c1 hc1R (by omega) b1 hb1_lt hb1_ge x hxA hxb
            have h1 := hP8_deg_le1 x (mfr ⟨hxP, hxd8⟩); omega
          · exact mem_erase.mpr ⟨hxs, mfr ⟨hxP, hxd9⟩⟩
        have hex_u2 : ∃ u2 ∈ Bc1, u2 ≠ v := by
          by_cases hb1_0 : b1 = 0
          · obtain ⟨u2, hu2B⟩ := card_pos.mp (by change b1 + 1 ≤ Bc1.card at hb1_ge; omega : 0 < Bc1.card)
            refine ⟨u2, hu2B, fun heq => ?_⟩
            have hle := (mfp hu2B).2; rw [heq, hdeg_eq2, hb1_0] at hle
            have hav2 := q.avail_ge2_P9_of_w8 hvP hd9 hwc1_8 (q.not_mem_S_of_mem_A hvA1); omega
          · have hb1_1 : b1 = 1 := by omega
            have hcard2 : (q.P9.erase q.s).card = 2 := by
              rw [ceom (mfr ⟨q.hsP, hP5.2.2.2.1⟩), hP5.2.1]
            have hBc1_eq : Bc1 = q.P9.erase q.s := eoscl hBc1_sub (by change b1 + 1 ≤ Bc1.card at hb1_ge; omega)
            have hvP9e : v ∈ q.P9.erase q.s := mem_erase.mpr ⟨hvs, mfr ⟨hvP, hd9⟩⟩
            obtain ⟨u2, hu2e⟩ := card_pos.mp (by rw [ceom hvP9e, hcard2]; omega : 0 < ((q.P9.erase q.s).erase v).card)
            exact ⟨u2, hBc1_eq.symm ▸ mem_of_mem_erase hu2e, (mem_erase.mp hu2e).1⟩
        obtain ⟨u2, hu2B, hu2v⟩ := hex_u2
        have hu2A := (mfp hu2B).1; have hu2b := (mfp hu2B).2
        have hu2P := q.hAsub c1 hu2A; have hu2s := (mem_erase.mp (hBc1_sub hu2B)).1
        have hu2d9 : q.d2 u2 = 9 := (mfp (mem_of_mem_erase (hBc1_sub hu2B))).2
        have hu2_in1 : u2 ∈ q.A cL₁ := hA1eq.symm ▸ mem_erase.mpr ⟨hu2v, hu2P⟩
        have hdegu2_2 : q.dR R u2 = 2 := by
          have hge2 := hdeg_ge2_of_le10 c1 hc1R (by omega) b1 hb1_lt hb1_ge u2 hu2A hu2b
          have hdisj : Disjoint (R.filter fun y => u2 ∈ q.A y) {cL₁} :=
            disjoint_singleton_right.mpr fun h => by have := hR_heavy cL₁ (mfp h).1; have := (hallL4 cL₁ h1L).1; omega
          have hsub : (R.filter fun y => u2 ∈ q.A y) ∪ {cL₁} ⊆ univ.filter fun y => u2 ∈ q.A y :=
            union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
              (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hu2_in1⟩)
          have hle := clc hsub
          rw [cuod hdisj, card_singleton, q.hAdeg u2 hu2P, if_neg hu2s] at hle
          dsimp only [dR, d2] at hge2 hu2d9 ⊢; omega
        have hLout_u2 : 2 ≤ (q.Lg.filter fun cL => u2 ∉ q.S cL).card := by have := (q.Lout_card_ge hu2P).1 hu2d9; omega
        have her1 : 1 ≤ ((q.Lg.filter fun cL => u2 ∉ q.S cL).erase cL₁).card := by
          by_cases hmem : cL₁ ∈ q.Lg.filter fun cL => u2 ∉ q.S cL
          · rw [ceom hmem]; omega
          · rw [erase_eq_of_notMem hmem]; omega
        obtain ⟨cL₂, hcL2e⟩ := card_pos.mp her1
        have hne21 := (mem_erase.mp hcL2e).1
        have h2L := (mfp (mem_of_mem_erase hcL2e)).1
        have hu2S2 := (mfp (mem_of_mem_erase hcL2e)).2
        have hu2not2 : u2 ∉ q.A cL₂ := fun hu2A2 => by
          have hdisj : Disjoint (R.filter fun y => u2 ∈ q.A y) {cL₁, cL₂} := dlp fun y h1 h2 => by
            have hy6 := hR_heavy y (mfp h1).1
            simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl
            · have := (hallL4 y h1L).1; omega
            · have := (hallL4 y h2L).1; omega
          have hsub : (R.filter fun y => u2 ∈ q.A y) ∪ {cL₁, cL₂} ⊆ univ.filter fun y => u2 ∈ q.A y :=
            union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
              (fun y hy => by simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mfr ⟨mem_univ _, by assumption⟩)
          have hle := clc hsub
          rw [cuod hdisj, card_pair hne21.symm, q.hAdeg u2 hu2P, if_neg hu2s] at hle
          dsimp only [dR, d2] at hdegu2_2 hu2d9; omega
        have h2p := (q.stuck_light_lb hb1_lt hu2A hu2b (mfp h2L).2 hu2S2 hu2not2).2.2.1 hdegu2_2 hu2d9
        have hA2eq : q.A cL₂ = q.P.erase u2 :=
          eoscl (fun x hx => mem_erase.mpr ⟨fun h => hu2not2 (h ▸ hx), q.hAsub cL₂ hx⟩)
            (by rw [ceom hu2P, q.hP5, h2p.1])
        have hsumH4 : 4 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
          have hgeR : 4 ≤ ∑ x ∈ R, (q.A x).card := by
            have h1 : ∑ x ∈ R, (q.A x).card ≥ ∑ x ∈ R, (q.A x ∩ {v, u2}).card :=
              sum_le_sum fun x _ => clc inter_subset_left
            have h2 : ∑ x ∈ R, (q.A x ∩ {v, u2}).card = q.dR R v + q.dR R u2 := by
              trans ∑ x ∈ R, ∑ y ∈ ({v, u2} : Block13), if y ∈ q.A x then 1 else 0
              · refine sum_congr rfl fun x _ => ?_
                rw [sum_boole, Nat.cast_id]; congr 1; ext y; simp only [mem_inter, mem_filter]; tauto
              · rw [sum_comm, sum_pair hu2v.symm]; simp only [dR, sum_boole, Nat.cast_id]
            omega
          exact hgeR.trans (sum_le_sum_of_subset hR_subH)
        obtain ⟨cL₃, h3L, h3ne1, h3ne2, h3pos, _, _⟩ := hL3_third_pos cL₁ cL₂ hne21.symm h1L h2L (hallL4 cL₁ h1L).1 (hallL4 cL₂ h2L).1 h1p.1 h2p.1
        have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
          (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hne21.symm, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
        rw [hLeq, sum_insert (by simp [hne21.symm, h3ne1.symm]), sum_pair h3ne2.symm, h1p.1, h2p.1] at hsumHL; omega
      ·
        have hdeg_eq3 : q.dR R v = 3 := by omega
        have hReqH : R = q.Hv := eoscl hR_subH (by
          have h3 : 3 ≤ R.card := hdeg_eq3 ▸ clc (fs _ _); omega)
        have hLin_eq1 : (q.Lg.filter fun cL => v ∈ q.S cL).card = 1 := by
          have heq : q.Lg.filter (fun cL => v ∈ q.S cL) = univ.filter fun y => v ∈ q.S y := by
            ext y; simp only [mem_filter, mem_univ, true_and]; constructor
            · exact fun h => h.2
            · intro hyS; refine ⟨?_, hyS⟩
              by_contra hnotL
              have hyR : y ∈ R := hReqH.symm ▸ mfr ⟨mem_univ _, by have := q.w_ne5 y; omega⟩
              have hvAy : v ∈ q.A y := by
                have hR3 : R.card = 3 := by rw [hReqH, hH3]
                have hfull : R.filter (fun x => v ∈ q.A x) = R := eoscl (fs _ _) (by dsimp only [dR] at hdeg_eq3; omega)
                have hyf : y ∈ R.filter (fun x => v ∈ q.A x) := hfull.symm ▸ hyR
                exact (mfp hyf).2
              exact q.not_mem_S_of_mem_A hvAy hyS
          rw [heq, q.inS_card v]; have := q.d4_d3_of_P9 hvP hd9; omega
        obtain ⟨cL₃, hcL3eq⟩ := card_eq_one.mp hLin_eq1
        have hcL3m : cL₃ ∈ q.Lg.filter fun cL => v ∈ q.S cL := hcL3eq.symm ▸ mem_singleton_self cL₃
        have h3L := (mfp hcL3m).1; have hvS3 := (mfp hcL3m).2
        have hw4_3 : q.w cL₃ = 4 := q.w_eq4_of_mem_S_light_P9 hvP hd9 (mfp h3L).2 hvS3
        have hLout_eq2 : (q.Lg.filter fun cL => v ∉ q.S cL).card = 2 := by
          have hsp := cfacfn (s := q.Lg) (p := fun cL => v ∈ q.S cL); omega
        obtain ⟨cL₁, cL₂, hne12, hLout_eq⟩ := card_eq_two.mp hLout_eq2
        have h1m : cL₁ ∈ q.Lg.filter fun cL => v ∉ q.S cL := hLout_eq.symm ▸ mem_insert_self cL₁ {cL₂}
        have h2m : cL₂ ∈ q.Lg.filter fun cL => v ∉ q.S cL := hLout_eq.symm ▸ mem_insert_of_mem (mem_singleton_self cL₂)
        have h1L := (mfp h1m).1; have h2L := (mfp h2m).1
        have h3ne1 : cL₃ ≠ cL₁ := fun h => (mfp h1m).2 (h ▸ hvS3)
        have h3ne2 : cL₃ ≠ cL₂ := fun h => (mfp h2m).2 (h ▸ hvS3)
        have hLeq : q.Lg = {cL₁, cL₂, cL₃} := (eoscl
          (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
          (by rw [card_insert_of_notMem (by simp [hne12, h3ne1.symm]), card_pair h3ne2.symm, hL3])).symm
        have hv_notAL : ∀ cL ∈ q.Lg, v ∉ q.A cL := fun cL hcLL hvL => by
          have hdisj : Disjoint (R.filter fun x => v ∈ q.A x) {cL} :=
            disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
          have hsub : (R.filter fun x => v ∈ q.A x) ∪ {cL} ⊆ univ.filter fun x => v ∈ q.A x :=
            union_subset (fun x hx => mfr ⟨mem_univ _, (mfp hx).2⟩)
              (fun x hx => mfr ⟨mem_univ _, (mem_singleton.mp hx) ▸ hvL⟩)
          have hle := clc hsub
          rw [cuod hdisj, card_singleton, q.hAdeg v hvP, if_neg hvs] at hle
          dsimp only [dR, d2] at hdeg_eq3 hd9; omega
        have h1R : (1 : Fin 6) ∈ R := by rw [hReqH, hHeavy012]; decide
        have h2R : (2 : Fin 6) ∈ R := by rw [hReqH, hHeavy012]; decide
        have hvA1 : v ∈ q.A 1 := by
          have hR3 : R.card = 3 := by rw [hReqH, hH3]
          have hfull : R.filter (fun x => v ∈ q.A x) = R := eoscl (fs _ _) (by dsimp only [dR] at hdeg_eq3; omega)
          have h1f : (1 : Fin 6) ∈ R.filter (fun x => v ∈ q.A x) := hfull.symm ▸ h1R
          exact (mfp h1f).2
        have hvA2 : v ∈ q.A 2 := by
          have hR3 : R.card = 3 := by rw [hReqH, hH3]
          have hfull : R.filter (fun x => v ∈ q.A x) = R := eoscl (fs _ _) (by dsimp only [dR] at hdeg_eq3; omega)
          have h2f : (2 : Fin 6) ∈ R.filter (fun x => v ∈ q.A x) := hfull.symm ▸ h2R
          exact (mfp h2f).2
        have hA1_le2 := hAc_le2_of_le10 1 h1R (by have := (hw12_le8 1 (by decide)).2; omega)
        have hA2_le2 := hAc_le2_of_le10 2 h2R (by have := (hw12_le8 2 (by decide)).2; omega)
        have hnot_both1 : ¬ ((q.A 1).card = 1 ∧ (q.A 2).card = 1) := fun ⟨h1_1, h2_1⟩ => by
          have hav_le2 : ∀ c' ∈ ({1, 2} : Finset (Fin 6)), c' ∈ R → (q.A c').card = 1 → v ∈ q.A c' → q.av v c' ≤ 2 :=
            fun c' _ hc'R hc'1 hvA' => by
              obtain ⟨b', hb'_lt, hb'_ge⟩ := q.stuck_witness hc'R (hstuck c' hc'R)
              have hb'0 : b' = 0 := by omega
              obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < ((q.A c').filter fun u => q.av u c' + 1 ≤ q.dR R u + b').card)
              have hxv : x = v := by
                obtain ⟨y, hy⟩ := card_eq_one.mp hc'1
                exact (mem_singleton.mp (hy ▸ (mfp hx).1)).trans (mem_singleton.mp (hy ▸ hvA')).symm
              have hle := (mfp hx).2; rw [hxv, hdeg_eq3, hb'0] at hle; omega
          have h1av := hav_le2 1 (by decide) h1R h1_1 hvA1
          have h2av := hav_le2 2 (by decide) h2R h2_1 hvA2
          have hadd := q.avail_add_avail v (by decide : (1 : Fin 6) ≠ 2) (q.not_mem_S_of_mem_A hvA1) (q.not_mem_S_of_mem_A hvA2)
          rw [hm012.2.1, hm012.2.2] at hadd; omega
        have hex_c1 : ∃ c1 ∈ ({1, 2} : Finset (Fin 6)), c1 ∈ R ∧ (q.A c1).card = 2 ∧ v ∈ q.A c1 := by
          have h1p : 1 ≤ (q.A 1).card := card_pos.mpr ⟨v, hvA1⟩
          have h2p : 1 ≤ (q.A 2).card := card_pos.mpr ⟨v, hvA2⟩
          by_cases h1_2 : (q.A 1).card = 2
          · exact ⟨1, by decide, h1R, h1_2, hvA1⟩
          · exact ⟨2, by decide, h2R, by omega, hvA2⟩
        obtain ⟨c1, hc1_12, hc1R, hAc1_2, hvAc1⟩ := hex_c1
        have h1p := (q.stuck_light_lb hb0_lt hvA hvb (mfp h1L).2 (mfp h1m).2 (hv_notAL cL₁ h1L)).2.2.2.2 hdeg_eq3 hd9
        have h2p := (q.stuck_light_lb hb0_lt hvA hvb (mfp h2L).2 (mfp h2m).2 (hv_notAL cL₂ h2L)).2.2.2.2 hdeg_eq3 hd9
        obtain ⟨b1, hb1_lt, hb1_ge⟩ := q.stuck_witness hc1R (hstuck c1 hc1R)
        let Bc1 := (q.A c1).filter fun x => q.av x c1 + 1 ≤ q.dR R x + b1
        have hwc1_8 := (hw12_le8 c1 hc1_12).2
        by_cases hb1_0 : b1 = 0
        ·
          obtain ⟨u, huB⟩ := card_pos.mp (by change b1 + 1 ≤ Bc1.card at hb1_ge; omega : 0 < Bc1.card)
          have huA := (mfp huB).1; have hub := (mfp huB).2; have huP := q.hAsub c1 huA
          have hus : u ≠ q.s := fun h => hno_s_in_Bc c1 hc1R (by omega) b1 hb1_lt (h ▸ huA) (h ▸ hub)
          have hdegu2 := hdeg_ge2_of_le10 c1 hc1R (by omega) b1 hb1_lt hb1_ge u huA hub
          have hsumH4 : 4 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
            have h0p : 1 ≤ (q.A 0).card := card_pos.mpr ⟨v, by
              have hR3 : R.card = 3 := by rw [hReqH, hH3]
              have hfull : R.filter (fun x => v ∈ q.A x) = R := eoscl (fs _ _) (by dsimp only [dR] at hdeg_eq3; omega)
              have h0R' : (0 : Fin 6) ∈ R := by rw [hReqH, hHeavy012]; decide
              have h0f : (0 : Fin 6) ∈ R.filter (fun x => v ∈ q.A x) := hfull.symm ▸ h0R'
              exact (mfp h0f).2⟩
            have h1p : 1 ≤ (q.A 1).card := card_pos.mpr ⟨v, hvA1⟩
            have h2p : 1 ≤ (q.A 2).card := card_pos.mpr ⟨v, hvA2⟩
            rw [hHeavy012, sum_insert (by decide), sum_pair (by decide)]
            simp only [mem_insert, mem_singleton] at hc1_12; rcases hc1_12 with rfl | rfl <;> omega
          have htwo4 : ∀ x ∈ q.P, x ≠ q.s → x ∈ q.A c1 → q.av x c1 + 1 ≤ q.dR R x →
              (q.d2 x = 8 ∧ q.dR R x = 2 ∨ q.d2 x = 9 ∧ q.dR R x = 3) → False := fun x hxP hxs hxA hxb hcase => by
            have hx_notAL : ∀ cL ∈ q.Lg, x ∉ q.A cL := fun cL hcLL hxL => by
              have hdisj : Disjoint (R.filter fun y => x ∈ q.A y) {cL} :=
                disjoint_singleton_right.mpr fun h => by have := hR_heavy cL (mfp h).1; have := (mfp hcLL).2; omega
              have hsub : (R.filter fun y => x ∈ q.A y) ∪ {cL} ⊆ univ.filter fun y => x ∈ q.A y :=
                union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
                  (fun y hy => mfr ⟨mem_univ _, (mem_singleton.mp hy) ▸ hxL⟩)
              have hle := clc hsub
              rw [cuod hdisj, card_singleton, q.hAdeg x hxP, if_neg hxs] at hle
              rcases hcase with ⟨hd8', hd2'⟩ | ⟨hd9', hd3'⟩
              · dsimp only [dR, d2] at hd2' hd8'; omega
              · dsimp only [dR, d2] at hd3' hd9'; omega
            have hLout2x : 2 ≤ (q.Lg.filter fun cL => x ∉ q.S cL).card := by
              rcases hcase with ⟨hd8', _⟩ | ⟨hd9', _⟩
              · exact (hP8_Lout2 x hxP hd8').2
              · have := (q.Lout_card_ge hxP).1 hd9'; omega
            obtain ⟨l1, hl1, l2, hl2, hnel12⟩ := one_lt_card.mp (by omega : 1 < (q.Lg.filter fun cL => x ∉ q.S cL).card)
            have h4_of : ∀ l ∈ ({l1, l2} : Finset (Fin 6)), (q.A l).card = 4 ∧ q.w l = 4 := fun l hlm => by
              have hlf : l ∈ q.Lg.filter fun cL => x ∉ q.S cL := by
                simp only [mem_insert, mem_singleton] at hlm; rcases hlm with rfl | rfl <;> assumption
              have hlL := (mfp hlf).1; have hxSl := (mfp hlf).2
              have havl := q.avail_ge_sub x l hxSl
              have hxnot := hx_notAL l hlL
              have hAcL4 : (q.A l).card ≤ 4 := by
                have hsub : q.A l ⊆ q.P.erase x := fun z hz => mem_erase.mpr ⟨fun h => hxnot (h ▸ hz), q.hAsub l hz⟩
                exact (clc hsub).trans (by rw [ceom hxP, q.hP5])
              have hsw := q.swap_nat hxP hxA (by have := (mfp hlL).2; omega) hxnot (by dsimp only [cap]; have := (mfp hlL).2; omega)
              rw [q.hcAv] at hsw; have := (mfp hlL).2; have := q.hw_ge3 l
              rcases hcase with ⟨hd8', hd2'⟩ | ⟨hd9', hd3'⟩ <;>
                rcases q.cA_cases with ⟨_, hA⟩ | ⟨_, hA⟩ <;> rw [hA] at hsw <;> exact ⟨by omega, by omega⟩
            have hl1p := h4_of l1 (by simp); have hl2p := h4_of l2 (by simp)
            obtain ⟨l3, hl3L, hl3ne1, hl3ne2, hl3pos, _, _⟩ := hL3_third_pos l1 l2 hnel12 (mfp hl1).1 (mfp hl2).1 hl1p.2 hl2p.2 hl1p.1 hl2p.1
            have hLeq' : q.Lg = {l1, l2, l3} := (eoscl
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> first | exact (mfp hl1).1 | exact (mfp hl2).1 | exact hl3L)
              (by rw [card_insert_of_notMem (by simp [hnel12, hl3ne1.symm]), card_pair hl3ne2.symm, hL3])).symm
            rw [hLeq', sum_insert (by simp [hnel12, hl3ne1.symm]), sum_pair hl3ne2.symm, hl1p.1, hl2p.1] at hsumHL; omega
          rcases hP5.1 u huP with hud8 | hud9
          · have h2 : q.dR R u = 2 := by have := q.degR_le_need R huP; dsimp only [need] at this; rw [if_neg hus] at this; omega
            exact htwo4 u huP hus huA (by omega) (Or.inl ⟨hud8, h2⟩)
          · have h3 : q.dR R u = 3 := by
              have hle3 : q.dR R u ≤ 3 := by have := q.degR_le_need R huP; dsimp only [need] at this; rw [if_neg hus] at this; omega
              have hav2 := q.avail_ge2_P9_of_w8 huP hud9 hwc1_8 (q.not_mem_S_of_mem_A huA); omega
            exact htwo4 u huP hus huA (by omega) (Or.inr ⟨hud9, h3⟩)
        ·
          have hb1_1 : b1 = 1 := by omega
          have hBc1_eq : Bc1 = q.A c1 := eoscl (fs _ _) (by change b1 + 1 ≤ Bc1.card at hb1_ge; omega)
          have hvB1 : v ∈ Bc1 := hBc1_eq.symm ▸ hvAc1
          obtain ⟨w, hwE⟩ := card_pos.mp (by rw [ceom hvB1, hBc1_eq, hAc1_2]; omega : 0 < (Bc1.erase v).card)
          have hwv := (mem_erase.mp hwE).1; have hwB := mem_of_mem_erase hwE
          have hwA := (mfp hwB).1; have hwb := (mfp hwB).2; have hwP := q.hAsub c1 hwA
          have hws : w ≠ q.s := fun h => hno_s_in_Bc c1 hc1R (by omega) b1 hb1_lt (h ▸ hwA) (h ▸ hwb)
          have hdegw2 := hdeg_ge2_of_le10 c1 hc1R (by omega) b1 hb1_lt hb1_ge w hwA hwb
          have hsumH5 : 5 ≤ ∑ x ∈ q.Hv, (q.A x).card := by
            have hgeR : 5 ≤ ∑ x ∈ R, (q.A x).card := by
              have h1 : ∑ x ∈ R, (q.A x).card ≥ ∑ x ∈ R, (q.A x ∩ {v, w}).card :=
                sum_le_sum fun x _ => clc inter_subset_left
              have h2 : ∑ x ∈ R, (q.A x ∩ {v, w}).card = q.dR R v + q.dR R w := by
                trans ∑ x ∈ R, ∑ y ∈ ({v, w} : Block13), if y ∈ q.A x then 1 else 0
                · refine sum_congr rfl fun x _ => ?_
                  rw [sum_boole, Nat.cast_id]; congr 1; ext y; simp only [mem_inter, mem_filter]; tauto
                · rw [sum_comm, sum_pair hwv.symm]; simp only [dR, sum_boole, Nat.cast_id]
              omega
            exact hgeR.trans (sum_le_sum_of_subset hR_subH)
          rcases q.cA_cases with ⟨_, hcA20⟩ | ⟨hw5_4, hcA22⟩
          ·
            have hv1b := (mfp hvB1).2
            have h4_of : ∀ l ∈ ({cL₁, cL₂} : Finset (Fin 6)), (q.A l).card = 4 := fun l hlm => by
              have hlf : l ∈ q.Lg.filter fun cL => v ∉ q.S cL := by
                simp only [mem_insert, mem_singleton] at hlm; rcases hlm with rfl | rfl <;> assumption
              have hlL := (mfp hlf).1; have hvSl := (mfp hlf).2
              have havl := q.avail_ge_sub v l hvSl
              have hvnot := hv_notAL l hlL
              have hAcL4 : (q.A l).card ≤ 4 := by
                have hsub : q.A l ⊆ q.P.erase v := fun z hz => mem_erase.mpr ⟨fun h => hvnot (h ▸ hz), q.hAsub l hz⟩
                exact (clc hsub).trans (by rw [ceom hvP, q.hP5])
              have hsw := q.swap_nat hvP hvAc1 (by have := (mfp hlL).2; omega) hvnot (by dsimp only [cap]; have := (mfp hlL).2; omega)
              rw [hcA20, q.hcAv] at hsw; have := (mfp hlL).2; omega
            have h1_4 := h4_of cL₁ (by simp); have h2_4 := h4_of cL₂ (by simp)
            rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm, h1_4, h2_4] at hsumHL; omega
          ·
            have hallL4 : ∀ cL ∈ q.Lg, q.w cL = 4 ∧ q.b cL = 0 := fun cL hcL => by
              have hle4 := (mfp hcL).2; have hge4 := hw5_4 ▸ q.hw_sort cL 5 (by omega)
              have := q.hw_eq cL; exact ⟨by omega, by omega⟩
            have hAcL3_le1 : (q.A cL₃).card ≤ 1 := by
              rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
            by_cases h3_0 : (q.A cL₃).card = 0
            ·
              have hP8_cap1 : 1 ≤ (q.P8 ∩ q.A cL₁).card := by
                have hsub : q.A cL₁ \ (q.P9.erase v) ⊆ q.P8 ∩ q.A cL₁ := fun x hx => by
                  obtain ⟨hx1, hx9⟩ := mem_sdiff.mp hx; have hxP := q.hAsub cL₁ hx1
                  rcases hP5.1 x hxP with h8 | h9
                  · exact mem_inter.mpr ⟨mfr ⟨hxP, h8⟩, hx1⟩
                  · exact absurd (mem_erase.mpr ⟨fun h => hv_notAL cL₁ h1L (by rwa [← h]), mfr ⟨hxP, h9⟩⟩) hx9
                have hsd := csaci (q.A cL₁) (q.P9.erase v)
                have hi : (q.A cL₁ ∩ q.P9.erase v).card ≤ 2 :=
                  (clc inter_subset_right).trans (by rw [ceom (mfr ⟨hvP, hd9⟩), hP5.2.1])
                have := clc hsub; omega
              obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (q.P8 ∩ q.A cL₁).card)
              have hx8 := (mem_inter.mp hx).1; have hx1 := (mem_inter.mp hx).2
              have hxP := (mfp hx8).1; have hxd8 := (mfp hx8).2
              have hxnot3 : x ∉ q.A cL₃ := fun h => by have := card_pos.mpr ⟨x, h⟩; omega
              have hav3 := q.avail_ge_sub x cL₃ (q.not_mem_S_P8_of_b0 hxP hxd8 (hallL4 cL₃ h3L).2)
              have hav1 := q.avail_le_d2_add_m_mul_d34 (q.not_mem_S_of_mem_A hx1)
              have hm1 : q.m cL₁ = 1 := (q.m_eq1_iff cL₁).mpr (mfp h1L).2
              have h43 := q.d4_d3_of_P8 hxP hxd8
              have hsw := q.swap_nat hxP hx1 (by have := (hallL4 cL₃ h3L).1; omega) hxnot3 (by dsimp only [cap]; have := (hallL4 cL₃ h3L).1; omega)
              rw [hm1] at hav1; rw [hcA22, q.hcAv] at hsw
              have := (hallL4 cL₁ h1L).1; have := (hallL4 cL₃ h3L).1; omega
            ·
              have h3_1 : (q.A cL₃).card = 1 := by omega
              have h1_3 : (q.A cL₁).card = 3 := by rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
              have h2_3 : (q.A cL₂).card = 3 := by rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
              have hdegw_eq2 : q.dR R w = 2 := by
                have hsumH_eq5 : ∑ x ∈ q.Hv, (q.A x).card = 5 := by
                  rw [hLeq, sum_insert (by simp [hne12, h3ne1.symm]), sum_pair h3ne2.symm] at hsumHL; omega
                have hgeR : q.dR R v + q.dR R w ≤ ∑ x ∈ q.Hv, (q.A x).card := by
                  have h1 : ∑ x ∈ R, (q.A x).card ≥ ∑ x ∈ R, (q.A x ∩ {v, w}).card :=
                    sum_le_sum fun x _ => clc inter_subset_left
                  have h2 : ∑ x ∈ R, (q.A x ∩ {v, w}).card = q.dR R v + q.dR R w := by
                    trans ∑ x ∈ R, ∑ y ∈ ({v, w} : Block13), if y ∈ q.A x then 1 else 0
                    · refine sum_congr rfl fun x _ => ?_
                      rw [sum_boole, Nat.cast_id]; congr 1; ext y; simp only [mem_inter, mem_filter]; tauto
                    · rw [sum_comm, sum_pair hwv.symm]; simp only [dR, sum_boole, Nat.cast_id]
                  have := sum_le_sum_of_subset (f := fun x => (q.A x).card) hR_subH; omega
                omega
              rcases hP5.1 w hwP with hwd8 | hwd9
              · have hHin2 : (q.Hv.filter fun y => w ∈ q.S y).card = 2 := by
                  have heq : q.Hv.filter (fun y => w ∈ q.S y) = univ.filter fun y => w ∈ q.S y := by
                    ext y; simp only [mem_filter, mem_univ, true_and]; constructor
                    · exact fun h => h.2
                    · intro hyS; refine ⟨?_, hyS⟩
                      by_contra hnotH
                      have hyL : y ∈ q.Lg := mfr ⟨mem_univ _, by have := q.w_ne5 y; omega⟩
                      exact q.not_mem_S_P8_of_b0 hwP hwd8 (hallL4 y hyL).2 hyS
                  rw [heq, q.inS_card w]; have := q.d4_d3_of_P8 hwP hwd8; omega
                have hdisj : Disjoint (q.Hv.filter fun y => w ∈ q.S y) (R.filter fun y => w ∈ q.A y) :=
                  dlp fun y h1 h2 => q.not_mem_S_of_mem_A (mfp h2).2 (mfp h1).2
                have hsub : (q.Hv.filter fun y => w ∈ q.S y) ∪ (R.filter fun y => w ∈ q.A y) ⊆ q.Hv :=
                  union_subset (fs _ _) ((fs _ _).trans hR_subH)
                have hle := clc hsub; rw [cuod hdisj, hHin2, hH3] at hle; dsimp only [dR] at hdegw_eq2; omega
              · have hLout_w : 2 ≤ (q.Lg.filter fun cL => w ∉ q.S cL).card := by have := (q.Lout_card_ge hwP).1 hwd9; omega
                have hex_mw : ∃ cL ∈ q.Lg, w ∉ q.S cL ∧ w ∉ q.A cL := by
                  by_contra hall; push Not at hall
                  have hdisj : Disjoint (R.filter fun y => w ∈ q.A y) (q.Lg.filter fun cL => w ∉ q.S cL) :=
                    dlp fun y h1 h2 => by have := hR_heavy y (mfp h1).1; have := (mfp (mfp h2).1).2; omega
                  have hsub : (R.filter fun y => w ∈ q.A y) ∪ (q.Lg.filter fun cL => w ∉ q.S cL) ⊆ univ.filter fun y => w ∈ q.A y :=
                    union_subset (fun y hy => mfr ⟨mem_univ _, (mfp hy).2⟩)
                      (fun y hy => mfr ⟨mem_univ _, hall y (mfp hy).1 (mfp hy).2⟩)
                  have hle := clc hsub
                  rw [cuod hdisj, q.hAdeg w hwP, if_neg hws] at hle; dsimp only [dR, d2] at hdegw_eq2 hwd9; omega
                obtain ⟨cL, hcLL, hwSL, hwnot⟩ := hex_mw
                have h4 := ((q.stuck_light_lb hb1_lt hwA hwb (mfp hcLL).2 hwSL hwnot).2.2.1 hdegw_eq2 hwd9).1
                rw [hLeq] at hcLL; simp only [mem_insert, mem_singleton] at hcLL
                rcases hcLL with rfl | rfl | rfl <;> omega
  have hReq0 : R = {0} := by
    obtain ⟨c0, hc0R⟩ := hRne
    ext c; simp only [mem_singleton]; constructor
    · intro hcR
      have hw11 := hall11 c hcR
      have hcH := hR_subH hcR; rw [hHeavy012] at hcH; simp only [mem_insert, mem_singleton] at hcH
      rcases hcH with rfl | rfl | rfl
      · rfl
      · have := (hw12_le8 1 (by decide)).2; omega
      · have := (hw12_le8 2 (by decide)).2; omega
    · rintro rfl
      have h0eq : c0 = 0 := by
        have hw11 := hall11 c0 hc0R
        have hcH := hR_subH hc0R; rw [hHeavy012] at hcH; simp only [mem_insert, mem_singleton] at hcH
        rcases hcH with rfl | rfl | rfl; rfl
        · have := (hw12_le8 1 (by decide)).2; omega
        · have := (hw12_le8 2 (by decide)).2; omega
      exact h0eq ▸ hc0R
  have h0R : (0 : Fin 6) ∈ R := hReq0.symm ▸ mem_singleton_self 0
  have hw0_11 : q.w 0 = 11 := hall11 0 h0R
  have hA0_le2 : (q.A 0).card ≤ 2 := (q.hAcap 0).trans (by omega)
  obtain ⟨b, hb_lt, hb_ge⟩ := q.stuck_witness h0R (hstuck 0 h0R)
  have hA0_eq2 : (q.A 0).card = 2 := by
    by_contra hne2
    have hb0 : b = 0 := by omega
    obtain ⟨v, hvB⟩ := card_pos.mp (by omega : 0 < ((q.A 0).filter fun v => q.av v 0 + 1 ≤ q.dR R v + b).card)
    have hvA := (mfp hvB).1; have hvb := (mfp hvB).2
    have hdeg1 : q.dR R v = 1 := by dsimp only [dR]; rw [hReq0, filter_singleton, if_pos hvA, card_singleton]
    have hpos := q.hAval 0 v hvA; change 1 ≤ q.av v 0 at hpos; omega
  have hPR2 : (q.PR R).card = 2 := by dsimp only [PR]; rw [hReq0, singleton_biUnion, hA0_eq2]
  exact ⟨hReq0, hw0_11, hPR2⟩
private lemma build_precover_n35_P5_L34 (hL34 : 3 ≤ q.Lg.card) :
    ∃ N0 : Fin 6 → Finset Block13,
      (∀ c, N0 c ⊆ q.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ (B : ↑q.L3) (e : Block13), e ∈ N0 (q.c3 B) → Disjoint B.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v ∈ q.P, q.need v ≤ ((q.L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ univ.biUnion N0).card) := by
  obtain ⟨R, m, cols, hcols_inj, hcols_out, hcols_surj, hstuck, hpeel⟩ :=
    exists_peel_order_to_core q.CanLast
  have hbase : ∃ N_base : Fin 6 → Finset Block13,
      (∀ c, N_base c ⊆ q.L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N_base c, ∀ e₂ ∈ N_base c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N_base c, Disjoint e (q.S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N_base c₁) (N_base c₂)) ∧
      (∀ c, c ∉ R → N_base c = ∅) ∧
      (∀ c ∈ R, ∀ v ∈ q.A c, ∃ e ∈ N_base c, v ∈ e) := by
    by_cases hRne : R.Nonempty
    · have ⟨_, hL4⟩ := q.Light_bounds
      by_cases h4 : q.Lg.card = 4
      · exact absurd hRne (not_nonempty_iff_eq_empty.mpr (q.R_empty_of_Light4 hstuck h4))
      · obtain ⟨hReq0, hw0_11, hPR2⟩ := q.R_Light3_char hRne hstuck (by omega)
        obtain ⟨v₁, v₂, hv12, hv12eq⟩ := card_eq_two.mp hPR2
        exact base_match_two_vertices q.L q.hlin q.S R q.A v₁ v₂ hv12
          (fun c hcR v hvA => hv12eq ▸ mem_biUnion.mpr ⟨c, hcR, hvA⟩)
          (fun c _ v hvA => q.not_mem_S_of_mem_A hvA)
          (Or.inl ⟨0, hReq0, (q.hw_def 0).symm.trans hw0_11, fun v hvA => q.hAval 0 v hvA⟩)
    · rw [not_nonempty_iff_eq_empty] at hRne
      exact ⟨fun _ => ∅, fun _ => empty_subset _, fun _ _ h => absurd h (notMem_empty _),
        fun _ _ h => absurd h (notMem_empty _), fun _ _ _ => disjoint_empty_left _, fun _ _ => rfl,
        fun _ hc => absurd (hRne ▸ hc) (notMem_empty _)⟩
  obtain ⟨N_base, hNb_sub, hNb_match, hNb_disjS, hNb_pdisj, hNb_out, hNb_cov⟩ := hbase
  let needP : Fin 13 → ℕ := fun v => if v ∈ q.P then q.need v else 0
  have hneedP : ∀ v : Fin 13, needP v ≤
      (R.filter fun c => v ∈ q.A c).card + (univ.filter fun t : Fin m => v ∈ q.A (cols t)).card := by
    intro v; dsimp only [needP]; split_ifs with hvP
    · have himg_eq : (univ.filter fun t : Fin m => v ∈ q.A (cols t)).image cols =
          (univ \ R).filter fun c => v ∈ q.A c := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨hcols_out t, ht⟩
        · rintro ⟨hc_out, hvA⟩; obtain ⟨t, rfl⟩ := hcols_surj c hc_out; exact ⟨t, hvA, rfl⟩
      have hcard_img : (univ.filter fun t : Fin m => v ∈ q.A (cols t)).card =
          ((univ \ R).filter fun c => v ∈ q.A c).card := by
        rw [← himg_eq, card_image_of_injective _ hcols_inj]
      have hdisj : Disjoint (R.filter fun c => v ∈ q.A c) ((univ \ R).filter fun c => v ∈ q.A c) :=
        dlp fun c h1 h2 => (mem_sdiff.mp (mfp h2).1).2 (mfp h1).1
      have hunion : (R.filter fun c => v ∈ q.A c) ∪ ((univ \ R).filter fun c => v ∈ q.A c) =
          univ.filter fun c : Fin 6 => v ∈ q.A c := by
        ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hcR : c ∈ R <;> tauto
      rw [hcard_img, ← cuod hdisj, hunion, q.hAdeg v hvP]
    · omega
  have hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ q.A (cols t) = univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + ((R.filter fun c => f i ∈ q.A c).card +
          (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∈ q.A (cols t')).card) ≤
        ((q.L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (q.S (cols t))).card := by
    intro t
    let U := R ∪ (univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols
    let prev : Fin 13 → ℕ := fun v =>
      (R.filter fun c => v ∈ q.A c).card + (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ q.A (cols t')).card
    have hprev_eq : ∀ v : Fin 13, (U.filter fun c' => c' ≠ cols t ∧ v ∈ q.A c').card = prev v := fun v => by
      have himg : (univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∈ q.A (cols t')).image cols =
          ((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ q.A c' := by
        ext c; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t', ⟨hlt, hvA⟩, rfl⟩
          exact ⟨⟨t', by omega, rfl⟩, fun h => by have := hcols_inj h; omega, hvA⟩
        · rintro ⟨⟨t', hle, rfl⟩, hne, hvA⟩
          have hlt : t'.1 < t.1 := by
            by_contra hge; exact hne (congrArg cols (Fin.ext (by omega)))
          exact ⟨t', ⟨hlt, hvA⟩, rfl⟩
      have hdisj : Disjoint (R.filter fun c' => v ∈ q.A c')
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ q.A c') :=
        dlp fun c h1 h2 => by
          obtain ⟨t', _, rfl⟩ := mem_image.mp (mfp h2).1
          exact hcols_out t' (mfp h1).1
      have hunion : U.filter (fun c' => c' ≠ cols t ∧ v ∈ q.A c') =
          (R.filter fun c' => v ∈ q.A c') ∪
          (((univ.filter fun t' : Fin m => t'.1 ≤ t.1).image cols).filter fun c' => c' ≠ cols t ∧ v ∈ q.A c') := by
        ext c; simp only [U, mem_filter, mem_union]
        constructor
        · rintro ⟨hR | hI, hne, hvA⟩
          · exact Or.inl ⟨hR, hvA⟩
          · exact Or.inr ⟨hI, hne, hvA⟩
        · rintro (⟨hR, hvA⟩ | ⟨hI, hne, hvA⟩)
          · exact ⟨Or.inl hR, fun h => hcols_out t (h ▸ hR), hvA⟩
          · exact ⟨Or.inr hI, hne, hvA⟩
      rw [hunion, cuod hdisj, ← himg, card_image_of_injective _ hcols_inj]
    let score : Fin 13 → ℕ := fun v => q.av v (cols t) - prev v
    have hcnt : ∀ b : ℕ, ((q.A (cols t)).filter fun v => score v ≤ b).card ≤ b := fun b => by
      have heq : (q.A (cols t)).filter (fun v => score v ≤ b) =
          (q.A (cols t)).filter fun v => q.av v (cols t) < (U.filter fun c' => c' ≠ cols t ∧ v ∈ q.A c').card + (b + 1) := by
        ext v; simp only [mem_filter, score, hprev_eq v]; exact and_congr_right fun _ => by omega
      rw [heq]; exact hpeel t b
    obtain ⟨r, f, hfinj, hfimg, hsc⟩ := exists_staircase_enum (q.A (cols t)) score hcnt
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hi := hsc i; dsimp only [score, prev, C5.av] at hi; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_from_base q.L q.S R N_base hNb_sub hNb_match hNb_disjS hNb_pdisj hNb_out
      q.A hNb_cov cols hcols_inj hcols_out needP hneedP hstair
  refine ⟨N0, hN0_sub, hN0_match, fun B e he => ?_, hN0_pdisj, fun v hvP => by
    have := hN0_cov v; dsimp only [needP] at this; rw [if_pos hvP] at this; exact this⟩
  have hsub : B.1 ⊆ q.S (q.c3 B) := by
    rw [q.hS_def (q.c3 B)]
    exact subset_biUnion_of_mem (u := fun X : ↑q.L3 => X.1) (mfr ⟨mem_attach _ _, rfl⟩)
  exact (hN0_disjS (q.c3 B) e he).symm.mono_left hsub
end C5
end E19N45K6Mid
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL3eq10 hLlo hLhi hW12 hb4 hn4 hno3 h6c hP5ge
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
  obtain ⟨c0, hc0, hc0_min, hL3ge⟩ := h6c
  obtain ⟨c3, hc3, hw_sort, hw_eq, ha_le2, hsum_a, hsum_b, _, hw_ge3, hw_le13, hw2_inter, hlight_one, hm_le3_of_w3, hLcard_eq, hw_from_c0, hw_to_c0⟩ :=
    E19N45K6Mid.sort_given_w2min_col6_56 L L3 rfl hb4 hn4 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega) hno3 c0 hc0 hc0_min
  dsimp only at hw_sort hw_eq ha_le2 hsum_a hsum_b hw_ge3 hw_le13 hw2_inter hlight_one hm_le3_of_w3 hLcard_eq hw_from_c0 hw_to_c0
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
  have hP5 : P.card = 5 := by
    have hPb := E19N45K6Mid.P_counting_bounds_56 L hsize hlin hcov hb4 hn4 hW12 (by change 10 ≤ L3.card; omega) (by change L3.card ≤ 11; omega)
    dsimp only at hPb
    have hle5 := hPb.2.2.2.2.2.1 hn3_5
    change P.card ≤ 5 at hle5; change 5 ≤ P.card at hP5ge; omega
  have hPne : P.Nonempty := card_pos.mp (by omega)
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
  let cA_val : ℕ := if w 5 = 3 then 20 else 22
  obtain ⟨A, hAsub, hAval, hAdeg, hAcap, _, hswap⟩ :=
    E19N45K6Mid.exists_Phi_min_schedule P
      (fun v c => ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S c)).card)
      (fun v => if v = s then d2 v - 7 else d2 v - 6)
      (fun c => 2 * ((13 - w c) / 2))
      hav_le13 cA_val 21 ∅ (fun _ => ∅)
      ⟨A0, hA0sub, hA0val, hA0deg, hA0cap, fun _ h => absurd h (notMem_empty _)⟩
  let ctx : E19N45K6Mid.C5 :=
    { L := L, L3 := L3, hL3_def := rfl, hsize := hsize, hlin := hlin, hcov := hcov, hb4 := hb4,
      hn4 := hn4, hW12 := hW12, hL3_eq10 := hL3eq10, hno3 := hno3,
      c3 := c3, hc3 := hc3, S := S, hS_def := fun _ => rfl, a := a, b := b, w := w,
      ha_def := fun _ => rfl, hb_def := fun _ => rfl, hw_def := fun _ => rfl,
      hw_sort := hw_sort, hw_eq := hw_eq, ha_le2 := ha_le2, hsum_a := hsum_a, hsum_b := hsum_b5,
      hw_ge3 := hw_ge3, hw_le13 := hw_le13, hw2_inter := hw2_inter, hlight_one := hlight_one,
      hm_le3_of_w3 := hm_le3_of_w3, s := s, hsP := hsP, hsmax := hsmax, hP5 := hP5,
      A := A, cA := cA_val, cAv := 21, hcA := rfl, hcAv := rfl,
      hAsub := hAsub, hAval := hAval, hAdeg := hAdeg, hAcap := hAcap,
      hswap := fun v hvP c₁ c₂ hne hv1 hav2 hv2 hroom => (hswap v hvP c₁ c₂ hne (notMem_empty _) (notMem_empty _) hv1 hav2 hv2 hroom).1 }
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, hN0_cov⟩ := ctx.build_precover_n35_P5_L34 (by change 3 ≤ (univ.filter fun c : Fin 6 => w c ≤ 4).card; rw [hLcard_eq]; exact hL3ge)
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
