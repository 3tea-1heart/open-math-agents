import OMAReductions.R_g_mms_universal_constant_R1_H2_R1

-- Proof of g-mms-universal-constant.R1.H2.R1.H1 (n = 3, 4/5-MMS on R1+R2-irreducible NIDO instances)
-- Credit: @andreafulcheri

open Finset
open OMA.S_g_mms_universal_constant

private theorem two_partition_greedy {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (_hnn : ∀ g ∈ S, 0 ≤ v g) (hlt : ∀ g ∈ S, v g < 4 / 5)
    (hsum : (12 / 5 : ℝ) ≤ ∑ g ∈ S, v g) :
    ∃ X ⊆ S, (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g ∧ (4 / 5 : ℝ) ≤ ∑ g ∈ S \ X, v g := by
  let P : Finset (Finset (Fin m)) := S.powerset.filter (fun X => (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g)
  have hS : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by linarith⟩
  obtain ⟨X, hXP, hmin⟩ := exists_min_image P Finset.card ⟨S, hS⟩
  have hXS : X ⊆ S := mem_powerset.mp (mem_filter.mp hXP).1
  have hXge : (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g := (mem_filter.mp hXP).2
  have hXne : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hXge
    norm_num at hXge
  obtain ⟨g, hg⟩ := hXne
  have herase_lt : ∑ x ∈ X.erase g, v x < 4 / 5 := by
    by_contra hge
    push Not at hge
    have hm : X.erase g ∈ P := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset g X).trans hXS), hge⟩
    have hc := hmin _ hm
    have hltc : (X.erase g).card < X.card := card_erase_lt_of_mem hg
    omega
  have hXlt : ∑ x ∈ X, v x < 8 / 5 := by
    have heq : ∑ x ∈ X, v x = ∑ x ∈ X.erase g, v x + v g := (sum_erase_add X v hg).symm
    have hvg := hlt g (hXS hg)
    linarith
  have hsplit : ∑ x ∈ S \ X, v x + ∑ x ∈ X, v x = ∑ x ∈ S, v x := sum_sdiff hXS
  exact ⟨X, hXS, hXge, by linarith⟩

private theorem balanced_insert_step {m : ℕ} (v : Fin m → ℝ) (H L' : Finset (Fin m))
    (g : Fin m) (hg : g ∉ H ∪ L') (hvg_nn : 0 ≤ v g) (hvg_le : v g ≤ 3 / 5)
    (ih : ∃ X ⊆ H ∪ L',
      |∑ x ∈ X, v x - ∑ x ∈ (H ∪ L') \ X, v x| ≤ 3 / 5 ∨
      (∑ x ∈ X, v x < 4 / 5 ∧ ∑ x ∈ (H ∪ L') \ X, v x < 4 / 5)) :
    ∃ X' ⊆ H ∪ insert g L',
      |∑ x ∈ X', v x - ∑ x ∈ (H ∪ insert g L') \ X', v x| ≤ 3 / 5 ∨
      (∑ x ∈ X', v x < 4 / 5 ∧ ∑ x ∈ (H ∪ insert g L') \ X', v x < 4 / 5) := by
  obtain ⟨X, hXsub, hX⟩ := ih
  set Y := (H ∪ L') \ X with hYdef
  have hge_case : ∀ (A B : Finset (Fin m)), Disjoint A B → A ∪ B = H ∪ L' →
      ∑ x ∈ A, v x ≤ ∑ x ∈ B, v x →
      (|∑ x ∈ A, v x - ∑ x ∈ B, v x| ≤ 3 / 5 ∨
        (∑ x ∈ A, v x < 4 / 5 ∧ ∑ x ∈ B, v x < 4 / 5)) →
      ∃ X' ⊆ H ∪ insert g L',
        |∑ x ∈ X', v x - ∑ x ∈ (H ∪ insert g L') \ X', v x| ≤ 3 / 5 ∨
        (∑ x ∈ X', v x < 4 / 5 ∧ ∑ x ∈ (H ∪ insert g L') \ X', v x < 4 / 5) := by
    intro A B hdisj hunion hAB hP
    have hgA : g ∉ A := fun h => hg (hunion ▸ mem_union_left B h)
    have hgB : g ∉ B := fun h => hg (hunion ▸ mem_union_right A h)
    refine ⟨insert g A, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxA
      · exact mem_union_right H (mem_insert_self x L')
      · have hxHL : x ∈ H ∪ L' := hunion ▸ mem_union_left B hxA
        rcases mem_union.mp hxHL with hxH | hxL
        · exact mem_union_left _ hxH
        · exact mem_union_right _ (mem_insert_of_mem hxL)
    · have hsdiff : (H ∪ insert g L') \ insert g A = B := by
        ext x
        simp only [mem_sdiff, mem_union, mem_insert]
        constructor
        · rintro ⟨hxH | rfl | hxL, hxnot⟩
          · push Not at hxnot
            have : x ∈ A ∪ B := hunion.symm ▸ mem_union_left L' hxH
            exact (mem_union.mp this).resolve_left hxnot.2
          · exact absurd (Or.inl rfl) hxnot
          · push Not at hxnot
            have : x ∈ A ∪ B := hunion.symm ▸ mem_union_right H hxL
            exact (mem_union.mp this).resolve_left hxnot.2
        · intro hxB
          have hxHL : x ∈ H ∪ L' := hunion ▸ mem_union_right A hxB
          refine ⟨(mem_union.mp hxHL).elim Or.inl (fun h => Or.inr (Or.inr h)), ?_⟩
          intro h
          rcases h with rfl | hxA
          · exact hgB hxB
          · exact (Finset.disjoint_left.mp hdisj) hxA hxB
      rw [hsdiff, sum_insert hgA]
      rcases hP with hbal | ⟨hA, hB⟩
      · left
        rw [abs_le] at hbal ⊢
        constructor <;> linarith
      · by_cases hlt' : v g + ∑ x ∈ A, v x < 4 / 5
        · exact Or.inr ⟨hlt', hB⟩
        · left
          rw [abs_le]
          constructor <;> linarith
  have hdisj : Disjoint X Y := disjoint_sdiff_self_right
  have hunion : X ∪ Y = H ∪ L' := union_sdiff_of_subset hXsub
  by_cases hle : ∑ x ∈ X, v x ≤ ∑ x ∈ Y, v x
  · exact hge_case X Y hdisj hunion hle hX
  · push Not at hle
    exact hge_case Y X hdisj.symm (by rw [union_comm]; exact hunion) hle.le
      (hX.imp (fun h => by rwa [abs_sub_comm]) (fun h => h.symm))

private theorem two_partition_few_heavy {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m))
    (hnn : ∀ g ∈ S, 0 ≤ v g) (hlt : ∀ g ∈ S, v g < 4 / 5)
    (hsum : (11 / 5 : ℝ) < ∑ g ∈ S, v g)
    (hheavy : (S.filter (fun g => (3 / 5 : ℝ) < v g)).card ≤ 2) :
    ∃ X ⊆ S, (4 / 5 : ℝ) ≤ ∑ g ∈ X, v g ∧ (4 / 5 : ℝ) ≤ ∑ g ∈ S \ X, v g := by
  classical
  set H := S.filter (fun g => (3 / 5 : ℝ) < v g) with hHdef
  set L := S \ H with hLdef
  have hHsub : H ⊆ S := filter_subset _ S
  have hHL_disj : Disjoint H L := disjoint_sdiff_self_right
  have hHL_union : H ∪ L = S := union_sdiff_of_subset hHsub
  have hbase : ∃ X ⊆ H, ∑ x ∈ X, v x < 4 / 5 ∧ ∑ x ∈ H \ X, v x < 4 / 5 := by
    rcases H.eq_empty_or_nonempty with hE | ⟨a, ha⟩
    · refine ⟨∅, empty_subset _, ?_, ?_⟩
      · norm_num
      · simp [hE]
    · refine ⟨{a}, singleton_subset_iff.mpr ha, ?_, ?_⟩
      · simpa using hlt a (hHsub ha)
      · have hs : H \ {a} = H.erase a := by ext x; simp [and_comm]
        rw [hs]
        have hce : (H.erase a).card ≤ 1 := by
          have := card_erase_lt_of_mem ha
          omega
        rcases (H.erase a).eq_empty_or_nonempty with hE2 | ⟨b, hb⟩
        · simp [hE2]
        · have heq : H.erase a = {b} := by
            obtain ⟨c, hc⟩ := card_eq_one.mp (le_antisymm hce (card_pos.mpr ⟨b, hb⟩))
            rw [hc] at hb ⊢
            simp only [mem_singleton] at hb
            rw [hb]
          rw [heq, sum_singleton]
          exact hlt b (hHsub (mem_of_mem_erase hb))
  have hind : ∀ L' : Finset (Fin m), Disjoint H L' → (∀ g ∈ L', v g ≤ 3 / 5) →
      (∀ g ∈ L', 0 ≤ v g) →
      ∃ X ⊆ H ∪ L',
        |∑ x ∈ X, v x - ∑ x ∈ (H ∪ L') \ X, v x| ≤ 3 / 5 ∨
        (∑ x ∈ X, v x < 4 / 5 ∧ ∑ x ∈ (H ∪ L') \ X, v x < 4 / 5) := by
    intro L'
    induction L' using Finset.induction_on with
    | empty =>
      intro _ _ _
      obtain ⟨X, hXH, h1, h2⟩ := hbase
      exact ⟨X, by simpa using hXH, Or.inr ⟨by simpa using h1, by simpa using h2⟩⟩
    | @insert g L' hgL ih =>
      intro hdisj hle_L hnn_L
      have hgH : g ∉ H := fun h => (Finset.disjoint_left.mp hdisj) h (mem_insert_self g L')
      have hgHL' : g ∉ H ∪ L' := by simp [hgH, hgL]
      have ih' := ih (hdisj.mono_right (subset_insert g L'))
        (fun x hx => hle_L x (mem_insert_of_mem hx))
        (fun x hx => hnn_L x (mem_insert_of_mem hx))
      exact balanced_insert_step v H L' g hgHL'
        (hnn_L g (mem_insert_self g L')) (hle_L g (mem_insert_self g L')) ih'
  have hL_le : ∀ g ∈ L, v g ≤ 3 / 5 := by
    intro g hg
    have hgS : g ∈ S := (mem_sdiff.mp hg).1
    have hgH : g ∉ H := (mem_sdiff.mp hg).2
    by_contra hgt
    push Not at hgt
    exact hgH (mem_filter.mpr ⟨hgS, hgt⟩)
  have hL_nn : ∀ g ∈ L, 0 ≤ v g := fun g hg => hnn g (mem_sdiff.mp hg).1
  obtain ⟨X, hXS', hP⟩ := hind L hHL_disj hL_le hL_nn
  rw [hHL_union] at hXS' hP
  have htot : ∑ x ∈ S \ X, v x + ∑ x ∈ X, v x = ∑ x ∈ S, v x := sum_sdiff hXS'
  rcases hP with hbal | ⟨hXlt, hYlt⟩
  · rw [abs_le] at hbal
    exact ⟨X, hXS', by linarith, by linarith⟩
  · linarith

theorem OMA.solution : OMA.R_g_mms_universal_constant_R1_H2_R1.H1 := by
  intro m w P hw hant hP hR1 hR2
  classical
  have htot : ∀ i : Fin 3, ∑ g : Fin m, w i g = 3 := by
    intro i
    have hs := OMA.R_g_mms_universal_constant_R1_H2_R1.sum_bundle (w i) (P i)
    simp_rw [hP i] at hs
    simpa using hs.symm
  have hm4 : 4 ≤ m := by
    by_contra hm
    have hlt3 : m ≤ 3 := by omega
    have hle : ∑ g : Fin m, w 0 g ≤ (m : ℝ) * (4 / 5) := by
      calc ∑ g : Fin m, w 0 g ≤ ∑ _g : Fin m, (4 / 5 : ℝ) :=
            sum_le_sum fun g _ => (hR1 0 g).le
        _ = (m : ℝ) * (4 / 5) := by simp
    have hm_r : (m : ℝ) ≤ 3 := by exact_mod_cast hlt3
    linarith [htot 0]
  have hR2' := hR2 hm4
  let B : Fin 3 → Finset (Fin m) := fun k => univ.filter (fun g => P 0 g = k)
  have hB0 : ∀ k : Fin 3, ∑ g ∈ B k, w 0 g = 1 := fun k => hP 0 k
  have hBsum : ∀ i : Fin 3, ∑ k : Fin 3, ∑ g ∈ B k, w i g = 3 := by
    intro i
    have hs := OMA.R_g_mms_universal_constant_R1_H2_R1.sum_bundle (w i) (P 0)
    exact hs.trans (htot i)
  have hBcomp : ∀ i k : Fin 3, ∑ g ∈ univ \ B k, w i g = 3 - ∑ g ∈ B k, w i g := by
    intro i k
    have := sum_sdiff (subset_univ (B k)) (f := w i)
    linarith [htot i]
  by_cases hcase1 : ∃ k1 k2 : Fin 3, k1 ≠ k2 ∧
      (4 / 5 : ℝ) ≤ ∑ g ∈ B k1, w 1 g ∧ (4 / 5 : ℝ) ≤ ∑ g ∈ B k2, w 2 g
  · obtain ⟨k1, k2, hne, h1, h2⟩ := hcase1
    have hthird : ∀ k1 k2 : Fin 3, k1 ≠ k2 → ∃ k0 : Fin 3, k0 ≠ k1 ∧ k0 ≠ k2 := by decide
    obtain ⟨k0, hk01, hk02⟩ := hthird k1 k2 hne
    let a : Fin m → Fin 3 := fun g =>
      if P 0 g = k1 then 1 else if P 0 g = k2 then 2 else 0
    refine ⟨a, fun i => ?_⟩
    fin_cases i
    · have hf : univ.filter (fun g => a g = 0) = B k0 := by
        ext g
        simp only [a, B, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          split_ifs at h with h1g h2g
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · simp only [Fin.ext_iff, ne_eq] at h1g h2g hk01 hk02 ⊢
            have := (P 0 g).isLt
            have := k1.isLt
            have := k2.isLt
            have := k0.isLt
            omega
        · intro h
          rw [h, if_neg hk01, if_neg hk02]
      change (4 / 5 : ℝ) ≤ ∑ g ∈ univ.filter (fun g => a g = 0), w 0 g
      rw [hf, hB0 k0]; norm_num
    · have hf : univ.filter (fun g => a g = 1) = B k1 := by
        ext g
        simp only [a, B, mem_filter, mem_univ, true_and]
        split_ifs with h1g h2g <;> simp_all
      change (4 / 5 : ℝ) ≤ ∑ g ∈ univ.filter (fun g => a g = 1), w 1 g
      rw [hf]; exact h1
    · have hf : univ.filter (fun g => a g = 2) = B k2 := by
        ext g
        simp only [a, B, mem_filter, mem_univ, true_and]
        split_ifs with h1g h2g <;> simp_all
      change (4 / 5 : ℝ) ≤ ∑ g ∈ univ.filter (fun g => a g = 2), w 2 g
      rw [hf]; exact h2
  · push Not at hcase1
    have hex_ge1 : ∀ i : Fin 3, ∃ k : Fin 3, (1 : ℝ) ≤ ∑ g ∈ B k, w i g := by
      intro i
      by_contra h
      push Not at h
      have hs : ∑ k : Fin 3, ∑ g ∈ B k, w i g < 3 := by
        calc ∑ k : Fin 3, ∑ g ∈ B k, w i g < ∑ _k : Fin 3, (1 : ℝ) :=
              sum_lt_sum_of_nonempty univ_nonempty (fun k _ => h k)
          _ = 3 := by norm_num
      linarith [hBsum i]
    obtain ⟨k1s, hk1s⟩ := hex_ge1 1
    obtain ⟨k2s, hk2s⟩ := hex_ge1 2
    have hkeq : k1s = k2s := by
      by_contra hne
      have := hcase1 k1s k2s hne (by linarith)
      linarith
    subst hkeq
    set ks := k1s
    have hlt1 : ∀ k : Fin 3, k ≠ ks → ∑ g ∈ B k, w 1 g < 4 / 5 := by
      intro k hk
      by_contra hge
      push Not at hge
      have := hcase1 k ks hk hge
      linarith
    have hlt2 : ∀ k : Fin 3, k ≠ ks → ∑ g ∈ B k, w 2 g < 4 / 5 := by
      intro k hk
      exact hcase1 ks k hk.symm (by linarith)
    have hfinish : ∀ (k : Fin 3), k ≠ ks →
        (∃ X ⊆ univ \ B k, (4 / 5 : ℝ) ≤ ∑ g ∈ X, w 1 g ∧
          (4 / 5 : ℝ) ≤ ∑ g ∈ (univ \ B k) \ X, w 1 g) →
        ∃ a : Fin m → Fin 3, ∀ i, (4 / 5 : ℝ) ≤ bundle (w i) a i := by
      intro k hk ⟨X, hXsub, hX1, hY1⟩
      set Y := (univ \ B k) \ X with hYdef
      have hXYsum : ∑ g ∈ X, w 2 g + ∑ g ∈ Y, w 2 g = ∑ g ∈ univ \ B k, w 2 g := by
        rw [add_comm]; exact sum_sdiff hXsub
      have hS2 : (11 / 5 : ℝ) < ∑ g ∈ univ \ B k, w 2 g := by
        rw [hBcomp 2 k]; linarith [hlt2 k hk]
      have hdisjXY : Disjoint X Y := disjoint_sdiff_self_right
      have hdisjBX : Disjoint (B k) X :=
        disjoint_sdiff_self_right.mono_right hXsub
      have hdisjBY : Disjoint (B k) Y :=
        disjoint_sdiff_self_right.mono_right (sdiff_subset (s := univ \ B k) (t := X))
      have hpick : ∀ (X2 X1 : Finset (Fin m)), Disjoint (B k) X2 → Disjoint (B k) X1 →
          Disjoint X2 X1 → X2 ∪ X1 = univ \ B k →
          (4 / 5 : ℝ) ≤ ∑ g ∈ X1, w 1 g → (4 / 5 : ℝ) ≤ ∑ g ∈ X2, w 2 g →
          ∃ a : Fin m → Fin 3, ∀ i, (4 / 5 : ℝ) ≤ bundle (w i) a i := by
        intro X2 X1 hd2 hd1 hd21 hun h1v h2v
        let a : Fin m → Fin 3 := fun g =>
          if g ∈ B k then 0 else if g ∈ X1 then 1 else 2
        refine ⟨a, fun i => ?_⟩
        fin_cases i
        · have hf : univ.filter (fun g => a g = 0) = B k := by
            ext g; simp only [a, mem_filter, mem_univ, true_and]
            split_ifs with hb hx <;> simp_all
          change (4 / 5 : ℝ) ≤ ∑ g ∈ univ.filter (fun g => a g = 0), w 0 g
          rw [hf, hB0 k]; norm_num
        · have hf : univ.filter (fun g => a g = 1) = X1 := by
            ext g; simp only [a, mem_filter, mem_univ, true_and]
            constructor
            · intro h; split_ifs at h with hb hx
              · exact absurd h (by decide)
              · exact hx
              · exact absurd h (by decide)
            · intro hx
              have hnb : g ∉ B k := Finset.disjoint_right.mp hd1 hx
              simp [hnb, hx]
          change (4 / 5 : ℝ) ≤ ∑ g ∈ univ.filter (fun g => a g = 1), w 1 g
          rw [hf]; exact h1v
        · have hf : univ.filter (fun g => a g = 2) = X2 := by
            ext g; simp only [a, mem_filter, mem_univ, true_and]
            constructor
            · intro h
              split_ifs at h with hb hx
              · exact absurd h (by decide)
              · exact absurd h (by decide)
              · have hmem : g ∈ X2 ∪ X1 := hun.symm ▸ mem_sdiff.mpr ⟨mem_univ g, hb⟩
                exact (mem_union.mp hmem).resolve_right hx
            · intro hx2
              have hnb : g ∉ B k := Finset.disjoint_right.mp hd2 hx2
              have hn1 : g ∉ X1 := Finset.disjoint_left.mp hd21 hx2
              simp [hnb, hn1]
          change (4 / 5 : ℝ) ≤ ∑ g ∈ univ.filter (fun g => a g = 2), w 2 g
          rw [hf]; exact h2v
      by_cases h2X : (4 / 5 : ℝ) ≤ ∑ g ∈ X, w 2 g
      · exact hpick X Y hdisjBX hdisjBY hdisjXY (union_sdiff_of_subset hXsub) hY1 h2X
      · exact hpick Y X hdisjBY hdisjBX hdisjXY.symm
          (by rw [union_comm]; exact union_sdiff_of_subset hXsub) hX1 (by linarith)
    have hpair : ∀ x : Fin 3, ∃ k1 k2 : Fin 3, k1 ≠ x ∧ k2 ≠ x ∧ k1 ≠ k2 := by decide
    obtain ⟨k1, k2, hk1ne, hk2ne, hk12⟩ := hpair ks
    by_cases hle_k1 : ∑ g ∈ B k1, w 1 g ≤ 3 / 5
    · exact hfinish k1 hk1ne (two_partition_greedy (w 1) (univ \ B k1)
        (fun g _ => hw 1 g) (fun g _ => hR1 1 g) (by rw [hBcomp 1 k1]; linarith))
    by_cases hle_k2 : ∑ g ∈ B k2, w 1 g ≤ 3 / 5
    · exact hfinish k2 hk2ne (two_partition_greedy (w 1) (univ \ B k2)
        (fun g _ => hw 1 g) (fun g _ => hR1 1 g) (by rw [hBcomp 1 k2]; linarith))
    push Not at hle_k1 hle_k2
    by_cases hw2_le : w 1 ⟨2, by omega⟩ ≤ 3 / 5
    · refine hfinish k1 hk1ne (two_partition_few_heavy (w 1) (univ \ B k1)
        (fun g _ => hw 1 g) (fun g _ => hR1 1 g) (by rw [hBcomp 1 k1]; linarith [hlt1 k1 hk1ne]) ?_)
      have hsub : (univ \ B k1).filter (fun g => (3 / 5 : ℝ) < w 1 g) ⊆
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        intro g hg
        have hgt := (mem_filter.mp hg).2
        have hlt2v : g.val < 2 := by
          by_contra hge2
          have hle2 : (⟨2, by omega⟩ : Fin m) ≤ g := Fin.mk_le_mk.mpr (by omega)
          linarith [hant 1 hle2]
        simp only [mem_insert, mem_singleton, Fin.ext_iff]
        omega
      exact (card_le_card hsub).trans (by
        calc ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)).card ≤ 1 + 1 := card_le_two
          _ = 2 := by norm_num)
    · push Not at hw2_le
      have hBks_lt : ∑ g ∈ B ks, w 1 g < 9 / 5 := by
        have hsum3 : ∑ g ∈ B ks, w 1 g + ∑ g ∈ B k1, w 1 g + ∑ g ∈ B k2, w 1 g = 3 := by
          have hs := hBsum 1
          have h3 : (univ : Finset (Fin 3)) = {ks, k1, k2} := by
            ext x
            simp only [mem_univ, mem_insert, mem_singleton, true_iff, Fin.ext_iff]
            simp only [Fin.ext_iff, ne_eq] at hk1ne hk2ne hk12
            have := x.isLt; have := ks.isLt; have := k1.isLt; have := k2.isLt
            omega
          rw [h3, sum_insert (by simp [hk1ne.symm, hk2ne.symm]),
            sum_insert (by simp [hk12]), sum_singleton] at hs
          linarith
        linarith
      have htop_sub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]
      have htop_sum : (9 / 5 : ℝ) <
          ∑ g ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)), w 1 g := by
        rw [sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]), sum_singleton]
        have h0 : w 1 ⟨2, by omega⟩ ≤ w 1 ⟨0, by omega⟩ := hant 1 (Fin.mk_le_mk.mpr (by omega))
        have h1 : w 1 ⟨2, by omega⟩ ≤ w 1 ⟨1, by omega⟩ := hant 1 (Fin.mk_le_mk.mpr (by omega))
        linarith
      have hex_out : ∃ g0 ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)),
          g0 ∉ B ks := by
        by_contra hall
        push Not at hall
        have hle := sum_le_sum_of_subset_of_nonneg (s := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩})
          (t := B ks) (fun g hg => hall g hg) (fun g _ _ => hw 1 g)
        linarith
      obtain ⟨g0, hg0_top, hg0_out⟩ := hex_out
      have hk_ne : P 0 g0 ≠ ks := by
        intro heq
        exact hg0_out (mem_filter.mpr ⟨mem_univ _, heq⟩)
      set k := P 0 g0
      refine hfinish k hk_ne (two_partition_few_heavy (w 1) (univ \ B k)
        (fun g _ => hw 1 g) (fun g _ => hR1 1 g) (by rw [hBcomp 1 k]; linarith [hlt1 k hk_ne]) ?_)
      have h3_lt : w 1 ⟨3, by omega⟩ < 3 / 5 := by linarith [hR2' 1]
      have hsub : (univ \ B k).filter (fun g => (3 / 5 : ℝ) < w 1 g) ⊆
          ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)).erase g0 := by
        intro g hg
        have hg_notB : g ∉ B k := (mem_sdiff.mp (mem_filter.mp hg).1).2
        have hgt : (3 / 5 : ℝ) < w 1 g := (mem_filter.mp hg).2
        have hne_g0 : g ≠ g0 := by
          intro heq; subst heq
          exact hg_notB (mem_filter.mpr ⟨mem_univ _, rfl⟩)
        have hlt3v : g.val < 3 := by
          by_contra hge3
          have hle3 : (⟨3, by omega⟩ : Fin m) ≤ g := Fin.mk_le_mk.mpr (by omega)
          linarith [hant 1 hle3]
        refine mem_erase.mpr ⟨hne_g0, ?_⟩
        simp only [mem_insert, mem_singleton, Fin.ext_iff]
        omega
      calc ((univ \ B k).filter (fun g => (3 / 5 : ℝ) < w 1 g)).card
          ≤ (({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin m)).erase g0).card :=
            card_le_card hsub
        _ = 3 - 1 := by rw [card_erase_of_mem hg0_top, htop_sub]
        _ = 2 := by norm_num
