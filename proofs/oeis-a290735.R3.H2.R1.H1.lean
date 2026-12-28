import OMAReductions.R_oeis_a290735_R3_H2_R1

open Finset

namespace OMA.Proof_oeis_a290735_R3_H2_R1

private def bOf (k : ℕ) : ℕ := k + 1 + (3 - k % 3) % 3
private def dOf (k : ℕ) : ℕ := (2 * bOf k + 1) / 3

private lemma k_lt_bOf (k : ℕ) : k < bOf k := by
  unfold bOf; omega

private lemma three_mul_dOf (k : ℕ) : 3 * dOf k = 2 * bOf k + 1 := by
  unfold dOf bOf; omega

private lemma dOf_pos (k : ℕ) : 0 < dOf k := by
  have := three_mul_dOf k; omega

private def restP (x : ℕ × ℕ × Finset ℕ) : Prop :=
  let k := x.1
  let S := x.2.2
  let b := bOf k
  let d := dOf k
  let p := S.sup id
  k ∉ S ∧ x.2.1 < (insert k S).sup Nat.succ + (2 * k + 1) ∧
    (if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + d)

private def nearP (x y : ℕ × ℕ × Finset ℕ) : Prop :=
  (x.2.2 \ y.2.2).card + (y.2.2 \ x.2.2).card ≤ 3

private def step (x : ℕ × ℕ × Finset ℕ) : ℕ × ℕ × Finset ℕ :=
  let k := x.1
  let t := x.2.1
  let S := x.2.2
  let b := bOf k
  let d := dOf k
  let p := S.sup id
  if k ∈ S then
    (k, t + (2 * k + 1), S.erase k)
  else if (insert k S).sup Nat.succ + (2 * k + 1) ≤ t then
    (k, t - (2 * k + 1), insert k S)
  else if b ∈ S ∧ b < p then
    (k, t + d, insert (p + d) ((S.erase p).erase b))
  else if b ∉ S ∧ max b ((S.erase p).sup id) + d < p then
    (k, t - d, insert b (insert (p - d) (S.erase p)))
  else
    x

private lemma sup_id_mem_of_pos {S : Finset ℕ} (h : 0 < S.sup id) : S.sup id ∈ S := by
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at h
    simp at h
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup S hne id
  simpa [hmeq] using hm

private lemma sup_id_lt_of_erase {S : Finset ℕ} {i : ℕ} (hi : i ∈ S.erase (S.sup id)) :
    i < S.sup id := by
  have hmem := (mem_erase.mp hi).2
  have hne := (mem_erase.mp hi).1
  have hle : i ≤ S.sup id := Finset.le_sup (f := id) hmem
  exact lt_of_le_of_ne hle hne

private lemma sup_succ_eq_of_lt_max {k p : ℕ} {S : Finset ℕ}
    (hp : p ∈ S) (hmax : ∀ i ∈ S, i ≤ p) (hkp : k < p) :
    (insert k S).sup Nat.succ = p + 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    rcases mem_insert.mp hi with rfl | hi'
    · omega
    · exact Nat.succ_le_succ (hmax i hi')
  · exact Finset.le_sup (f := Nat.succ) (mem_insert_of_mem hp)

private lemma mem_T_iff {n : ℕ} {x : ℕ × ℕ × Finset ℕ} :
    x ∈ (range (n + 1) ×ˢ (range (n + 1) ×ˢ (range n).powerset)).filter
      (fun p => p.1 ≤ p.2.1 ∧ p.2.2 ⊆ Ico p.1 p.2.1 ∧ p.2.1 + (∑ i ∈ p.2.2, (2 * i + 1)) = n) ↔
      x.1 ≤ x.2.1 ∧ x.2.2 ⊆ Ico x.1 x.2.1 ∧ x.2.1 + (∑ i ∈ x.2.2, (2 * i + 1)) = n := by
  constructor
  · intro hx
    exact (mem_filter.mp hx).2
  · rintro ⟨hkt, hsub, hsum⟩
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_product.mpr ⟨mem_range.mpr (by omega), mem_powerset.mpr ?_⟩⟩, hkt, hsub, hsum⟩
    intro i hi
    have := mem_Ico.mp (hsub hi)
    exact mem_range.mpr (by omega)

private lemma sdiff_card_le_of_subset {A B : Finset ℕ} (h : A ⊆ B) : A.card ≤ B.card :=
  Finset.card_le_card h

private lemma step_props {n : ℕ} {x : ℕ × ℕ × Finset ℕ}
    (hx_kt : x.1 ≤ x.2.1)
    (hx_sub : x.2.2 ⊆ Ico x.1 x.2.1)
    (hx_sum : x.2.1 + (∑ i ∈ x.2.2, (2 * i + 1)) = n)
    (hx_odd : Odd x.2.2.card)
    (hx_nr : ¬ restP x) :
    let y := step x
    (y.1 ≤ y.2.1 ∧ y.2.2 ⊆ Ico y.1 y.2.1 ∧ y.2.1 + (∑ i ∈ y.2.2, (2 * i + 1)) = n) ∧
    Even y.2.2.card ∧
    y ≠ (n, n, ∅) ∧
    ¬ restP y ∧
    nearP x y ∧
    y.1 = x.1 ∧
    step y = x := by
  rcases x with ⟨k, t, S⟩
  dsimp only at hx_kt hx_sub hx_sum hx_odd hx_nr ⊢
  set b := bOf k
  set d := dOf k
  set p := S.sup id
  have hkb : k < b := k_lt_bOf k
  have h3d : 3 * d = 2 * b + 1 := three_mul_dOf k
  have hd_pos : 0 < d := dOf_pos k
  by_cases hkS : k ∈ S
  · -- Branch 1a: k ∈ S
    have hstep : step (k, t, S) = (k, t + (2 * k + 1), S.erase k) := by
      simp [step, hkS]
    rw [hstep]
    have hkt_lt : k < t := (mem_Ico.mp (hx_sub hkS)).2
    have hsum_er : (∑ i ∈ S.erase k, (2 * i + 1)) + (2 * k + 1) = ∑ i ∈ S, (2 * i + 1) :=
      Finset.sum_erase_add S (fun i => 2 * i + 1) hkS
    have hsum' : t + (2 * k + 1) + ∑ i ∈ S.erase k, (2 * i + 1) = n := by omega
    have hsub' : S.erase k ⊆ Ico k (t + (2 * k + 1)) := by
      intro i hi
      have h := mem_Ico.mp (hx_sub (mem_of_mem_erase hi))
      exact mem_Ico.mpr ⟨h.1, by omega⟩
    have hcard_er : (S.erase k).card + 1 = S.card := Finset.card_erase_add_one hkS
    have heven' : Even (S.erase k).card := by
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp hx_odd
      omega
    have hne' : (k, t + (2 * k + 1), S.erase k) ≠ (n, n, ∅) := by
      intro heq
      have hkn : k = n := congrArg Prod.fst heq
      omega
    have hsup_le : (insert k (S.erase k)).sup Nat.succ ≤ t := by
      rw [Finset.insert_erase hkS]
      apply Finset.sup_le
      intro i hi
      exact (mem_Ico.mp (hx_sub hi)).2
    have hnr' : ¬ restP (k, t + (2 * k + 1), S.erase k) := by
      unfold restP
      dsimp only
      omega
    have hnear' : nearP (k, t, S) (k, t + (2 * k + 1), S.erase k) := by
      unfold nearP
      dsimp only
      have h1 : S \ S.erase k ⊆ {k} := by
        intro i hi
        have := mem_sdiff.mp hi
        by_contra hik
        exact this.2 (mem_erase.mpr ⟨mem_singleton.not.mp hik, this.1⟩)
      have h2 : S.erase k \ S = ∅ := by
        ext i; simp only [mem_sdiff, mem_erase, notMem_empty, iff_false, not_and]
        exact fun h => absurd h.2
      rw [h2, card_empty, add_zero]
      exact le_trans (by simpa using sdiff_card_le_of_subset h1) (by omega)
    have hinv' : step (k, t + (2 * k + 1), S.erase k) = (k, t, S) := by
      have hk' : k ∉ S.erase k := notMem_erase k S
      have hslack' : (insert k (S.erase k)).sup Nat.succ + (2 * k + 1) ≤ t + (2 * k + 1) := by
        omega
      simp only [step, hk', ↓reduceIte]
      rw [if_pos hslack', Finset.insert_erase hkS]
      simp
    exact ⟨⟨by dsimp only; omega, hsub', hsum'⟩, heven', hne', hnr', hnear', rfl, hinv'⟩
  · by_cases hslack : (insert k S).sup Nat.succ + (2 * k + 1) ≤ t
    · -- Branch 1b: k ∉ S and enough slack
      have hstep : step (k, t, S) = (k, t - (2 * k + 1), insert k S) := by
        simp only [step, hkS, hslack, ↓reduceIte]
      rw [hstep]
      have hk_sup : k + 1 ≤ (insert k S).sup Nat.succ :=
        Finset.le_sup (f := Nat.succ) (mem_insert_self k S)
      have hsum_ins : ∑ i ∈ insert k S, (2 * i + 1) = (2 * k + 1) + ∑ i ∈ S, (2 * i + 1) :=
        Finset.sum_insert hkS
      have hsum' : t - (2 * k + 1) + ∑ i ∈ insert k S, (2 * i + 1) = n := by omega
      have hsub' : insert k S ⊆ Ico k (t - (2 * k + 1)) := by
        intro i hi
        have hi_le : i + 1 ≤ (insert k S).sup Nat.succ := Finset.le_sup (f := Nat.succ) hi
        rcases mem_insert.mp hi with rfl | hiS
        · exact mem_Ico.mpr ⟨le_rfl, by omega⟩
        · exact mem_Ico.mpr ⟨(mem_Ico.mp (hx_sub hiS)).1, by omega⟩
      have hcard_ins : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hkS
      have heven' : Even (insert k S).card := by
        rw [Nat.even_iff]
        have := Nat.odd_iff.mp hx_odd
        omega
      have hne' : (k, t - (2 * k + 1), insert k S) ≠ (n, n, ∅) := by
        intro heq
        have hemp : insert k S = ∅ := congrArg (fun z => z.2.2) heq
        exact (Finset.insert_ne_empty k S) hemp
      have hnr' : ¬ restP (k, t - (2 * k + 1), insert k S) := by
        unfold restP
        dsimp only
        intro h
        exact h.1 (mem_insert_self k S)
      have hnear' : nearP (k, t, S) (k, t - (2 * k + 1), insert k S) := by
        unfold nearP
        dsimp only
        have h1 : S \ insert k S = ∅ := by
          ext i; simp only [mem_sdiff, mem_insert, notMem_empty, iff_false, not_and]
          exact fun hi h => h (Or.inr hi)
        have h2 : insert k S \ S ⊆ {k} := by
          intro i hi
          rcases mem_insert.mp (mem_sdiff.mp hi).1 with heq | hiS
          · exact mem_singleton.mpr heq
          · exact absurd hiS (mem_sdiff.mp hi).2
        rw [h1, card_empty, zero_add]
        exact le_trans (by simpa using sdiff_card_le_of_subset h2) (by omega)
      have hinv' : step (k, t - (2 * k + 1), insert k S) = (k, t, S) := by
        have hk' : k ∈ insert k S := mem_insert_self k S
        simp only [step, hk', ↓reduceIte, Finset.erase_insert hkS, Prod.mk.injEq, true_and, and_true]
        omega
      exact ⟨⟨by dsimp only; omega, hsub', hsum'⟩, heven', hne', hnr', hnear', rfl, hinv'⟩
    · -- Branch 2: k ∉ S and insufficient slack
      have hslack_lt : t < (insert k S).sup Nat.succ + (2 * k + 1) := by omega
      have hc3 : ¬ (if b ∈ S then p ≤ b else p ≤ max b ((S.erase p).sup id) + d) := by
        intro hc
        exact hx_nr ⟨hkS, hslack_lt, hc⟩
      by_cases hbS : b ∈ S
      · -- Branch 2a: b ∈ S ∧ b < p
        have hbp : b < p := by
          simp only [hbS, ↓reduceIte] at hc3
          omega
        have hstep : step (k, t, S) = (k, t + d, insert (p + d) ((S.erase p).erase b)) := by
          simp only [step, hkS, hslack, ↓reduceIte]
          change (if b ∈ S ∧ b < p then (k, t + d, insert (p + d) ((S.erase p).erase b)) else _) = _
          rw [if_pos ⟨hbS, hbp⟩]
        rw [hstep]
        set S' := insert (p + d) ((S.erase p).erase b)
        have hpS : p ∈ S := sup_id_mem_of_pos (by omega)
        have hpt : p < t := (mem_Ico.mp (hx_sub hpS)).2
        have hb_er : b ∈ S.erase p := mem_erase.mpr ⟨by omega, hbS⟩
        have hpd_not : p + d ∉ (S.erase p).erase b := by
          intro h
          have hi : p + d ≤ p := by
            have := Finset.le_sup (f := id) (mem_of_mem_erase (mem_of_mem_erase h))
            exact this
          omega
        have hsum1 : (∑ i ∈ S.erase p, (2 * i + 1)) + (2 * p + 1) = ∑ i ∈ S, (2 * i + 1) :=
          Finset.sum_erase_add S (fun i => 2 * i + 1) hpS
        have hsum2 : (∑ i ∈ (S.erase p).erase b, (2 * i + 1)) + (2 * b + 1) =
            ∑ i ∈ S.erase p, (2 * i + 1) :=
          Finset.sum_erase_add (S.erase p) (fun i => 2 * i + 1) hb_er
        have hsum3 : ∑ i ∈ S', (2 * i + 1) =
            (2 * (p + d) + 1) + ∑ i ∈ (S.erase p).erase b, (2 * i + 1) :=
          Finset.sum_insert hpd_not
        have hsum' : t + d + ∑ i ∈ S', (2 * i + 1) = n := by omega
        have hsub' : S' ⊆ Ico k (t + d) := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi'
          · exact mem_Ico.mpr ⟨by omega, by omega⟩
          · have h := mem_Ico.mp (hx_sub (mem_of_mem_erase (mem_of_mem_erase hi')))
            exact mem_Ico.mpr ⟨h.1, by omega⟩
        have hcard1 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hpS
        have hcard2 : ((S.erase p).erase b).card + 1 = (S.erase p).card :=
          Finset.card_erase_add_one hb_er
        have hcard3 : S'.card = ((S.erase p).erase b).card + 1 :=
          Finset.card_insert_of_notMem hpd_not
        have heven' : Even S'.card := by
          rw [Nat.even_iff]
          have := Nat.odd_iff.mp hx_odd
          omega
        have hne' : (k, t + d, S') ≠ (n, n, ∅) := by
          intro heq
          have hemp : S' = ∅ := congrArg (fun z => z.2.2) heq
          exact (Finset.insert_ne_empty _ _) hemp
        have hkS' : k ∉ S' := by
          intro h
          rcases mem_insert.mp h with heq | h'
          · omega
          · exact hkS (mem_of_mem_erase (mem_of_mem_erase h'))
        have hbS' : b ∉ S' := by
          intro h
          rcases mem_insert.mp h with heq | h'
          · omega
          · exact (mem_erase.mp h').1 rfl
        have hsupS' : S'.sup id = p + d := by
          apply le_antisymm
          · apply Finset.sup_le
            intro i hi
            rcases mem_insert.mp hi with rfl | hi'
            · exact le_rfl
            · have : i ≤ p := Finset.le_sup (f := id) (mem_of_mem_erase (mem_of_mem_erase hi'))
              dsimp only [id_eq]; omega
          · exact Finset.le_sup (f := id) (mem_insert_self _ _)
        have hmax_er : ((S'.erase (p + d)).sup id) < p := by
          rw [show S'.erase (p + d) = (S.erase p).erase b from Finset.erase_insert hpd_not]
          by_cases hemp : ((S.erase p).erase b).Nonempty
          · obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup _ hemp id
            rw [hmeq]
            exact sup_id_lt_of_erase (mem_of_mem_erase hm)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
            simp only [sup_empty]
            change 0 < p
            omega
        have hsup_succ_S : (insert k S).sup Nat.succ = p + 1 :=
          sup_succ_eq_of_lt_max hpS (fun i hi => Finset.le_sup (f := id) hi) (by omega)
        have hsup_succ_S' : (insert k S').sup Nat.succ = p + d + 1 := by
          apply sup_succ_eq_of_lt_max (mem_insert_self _ _) _ (by omega)
          intro i hi
          rcases mem_insert.mp hi with rfl | hi'
          · exact le_rfl
          · have : i ≤ p := Finset.le_sup (f := id) (mem_of_mem_erase (mem_of_mem_erase hi'))
            omega
        have hnr' : ¬ restP (k, t + d, S') := by
          unfold restP
          dsimp only
          change ¬ (k ∉ S' ∧ t + d < (insert k S').sup Nat.succ + (2 * k + 1) ∧
            (if b ∈ S' then S'.sup id ≤ b else S'.sup id ≤ max b ((S'.erase (S'.sup id)).sup id) + d))
          rw [if_neg hbS', hsupS']
          intro h
          omega
        have hnear' : nearP (k, t, S) (k, t + d, S') := by
          unfold nearP
          dsimp only
          have h1 : S \ S' ⊆ {p, b} := by
            intro i hi
            have ⟨hiS, hiS'⟩ := mem_sdiff.mp hi
            by_cases hip : i = p
            · exact mem_insert.mpr (Or.inl hip)
            · by_cases hib : i = b
              · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hib))
              · exact absurd (mem_insert_of_mem (mem_erase.mpr ⟨hib, mem_erase.mpr ⟨hip, hiS⟩⟩)) hiS'
          have h2 : S' \ S ⊆ {p + d} := by
            intro i hi
            rcases mem_insert.mp (mem_sdiff.mp hi).1 with rfl | hi'
            · exact mem_singleton_self _
            · exact absurd (mem_of_mem_erase (mem_of_mem_erase hi')) (mem_sdiff.mp hi).2
          have hc1 : (S \ S').card ≤ 2 := (sdiff_card_le_of_subset h1).trans (Finset.card_le_two)
          have hc2 : (S' \ S).card ≤ 1 := by simpa using sdiff_card_le_of_subset h2
          omega
        have hinv' : step (k, t + d, S') = (k, t, S) := by
          have hnslack' : ¬ ((insert k S').sup Nat.succ + (2 * k + 1) ≤ t + d) := by omega
          have hcond2' : b ∉ S' ∧ max b ((S'.erase (S'.sup id)).sup id) + d < S'.sup id := by
            rw [hsupS']; exact ⟨hbS', by omega⟩
          simp only [step, hkS', hnslack', ↓reduceIte]
          change (if b ∈ S' ∧ b < S'.sup id then _ else
            if b ∉ S' ∧ max b ((S'.erase (S'.sup id)).sup id) + d < S'.sup id then
              (k, t + d - d, insert b (insert (S'.sup id - d) (S'.erase (S'.sup id)))) else _) = (k, t, S)
          rw [if_neg (fun h => hbS' h.1), if_pos hcond2', hsupS']
          rw [show S'.erase (p + d) = (S.erase p).erase b from Finset.erase_insert hpd_not]
          rw [show p + d - d = p by omega, show t + d - d = t by omega]
          congr 1; congr 1
          rw [Finset.insert_comm, Finset.insert_erase hb_er, Finset.insert_erase hpS]
        exact ⟨⟨by dsimp only; omega, hsub', hsum'⟩, heven', hne', hnr', hnear', rfl, hinv'⟩
      · -- Branch 2b: b ∉ S ∧ max b ((S.erase p).sup id) + d < p
        have hcond2 : max b ((S.erase p).sup id) + d < p := by
          simp only [hbS, ↓reduceIte] at hc3
          omega
        have hstep : step (k, t, S) = (k, t - d, insert b (insert (p - d) (S.erase p))) := by
          simp only [step, hkS, hslack, ↓reduceIte]
          change (if b ∈ S ∧ b < p then _ else
            if b ∉ S ∧ max b ((S.erase p).sup id) + d < p then
              (k, t - d, insert b (insert (p - d) (S.erase p))) else _) = _
          rw [if_neg (fun h => hbS h.1), if_pos ⟨hbS, hcond2⟩]
        rw [hstep]
        set q := (S.erase p).sup id
        set S' := insert b (insert (p - d) (S.erase p))
        have hbdp : b + d < p := by omega
        have hqdp : q + d < p := by omega
        have hpS : p ∈ S := sup_id_mem_of_pos (by omega)
        have hpt : p < t := (mem_Ico.mp (hx_sub hpS)).2
        have hpd_not : p - d ∉ S.erase p := by
          intro h
          have hi : p - d ≤ q := by
            have := Finset.le_sup (f := id) h
            simpa using this
          omega
        have hb_not_ins : b ∉ insert (p - d) (S.erase p) := by
          intro h
          rcases mem_insert.mp h with heq | h'
          · omega
          · exact hbS (mem_of_mem_erase h')
        have hsum1 : (∑ i ∈ S.erase p, (2 * i + 1)) + (2 * p + 1) = ∑ i ∈ S, (2 * i + 1) :=
          Finset.sum_erase_add S (fun i => 2 * i + 1) hpS
        have hsum2 : ∑ i ∈ S', (2 * i + 1) =
            (2 * b + 1) + ((2 * (p - d) + 1) + ∑ i ∈ S.erase p, (2 * i + 1)) := by
          change ∑ i ∈ insert b (insert (p - d) (S.erase p)), (2 * i + 1) = _
          rw [Finset.sum_insert hb_not_ins, Finset.sum_insert hpd_not]
        have hsum' : t - d + ∑ i ∈ S', (2 * i + 1) = n := by omega
        have hsub' : S' ⊆ Ico k (t - d) := by
          intro i hi
          rcases mem_insert.mp hi with rfl | hi'
          · exact mem_Ico.mpr ⟨by omega, by omega⟩
          · rcases mem_insert.mp hi' with rfl | hi''
            · exact mem_Ico.mpr ⟨by omega, by omega⟩
            · have hlow := (mem_Ico.mp (hx_sub (mem_of_mem_erase hi''))).1
              have hiq : i ≤ q := Finset.le_sup (f := id) hi''
              exact mem_Ico.mpr ⟨hlow, by omega⟩
        have hcard1 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hpS
        have hcard2 : S'.card = (S.erase p).card + 2 := by
          change (insert b (insert (p - d) (S.erase p))).card = _
          rw [Finset.card_insert_of_notMem hb_not_ins, Finset.card_insert_of_notMem hpd_not]
        have heven' : Even S'.card := by
          rw [Nat.even_iff]
          have := Nat.odd_iff.mp hx_odd
          omega
        have hne' : (k, t - d, S') ≠ (n, n, ∅) := by
          intro heq
          have hemp : S' = ∅ := congrArg (fun z => z.2.2) heq
          exact (Finset.insert_ne_empty _ _) hemp
        have hkS' : k ∉ S' := by
          intro h
          rcases mem_insert.mp h with heq | h'
          · omega
          · rcases mem_insert.mp h' with heq | h''
            · omega
            · exact hkS (mem_of_mem_erase h'')
        have hbS' : b ∈ S' := mem_insert_self _ _
        have hsupS' : S'.sup id = p - d := by
          apply le_antisymm
          · apply Finset.sup_le
            intro i hi
            rcases mem_insert.mp hi with rfl | hi'
            · dsimp only [id_eq]; omega
            · rcases mem_insert.mp hi' with rfl | hi''
              · exact le_rfl
              · have : i ≤ q := Finset.le_sup (f := id) hi''
                dsimp only [id_eq]; omega
          · exact Finset.le_sup (f := id) (mem_insert_of_mem (mem_insert_self _ _))
        have hsup_succ_S : (insert k S).sup Nat.succ = p + 1 :=
          sup_succ_eq_of_lt_max hpS (fun i hi => Finset.le_sup (f := id) hi) (by omega)
        have hsup_succ_S' : (insert k S').sup Nat.succ = p - d + 1 := by
          apply sup_succ_eq_of_lt_max (mem_insert_of_mem (mem_insert_self _ _)) _ (by omega)
          intro i hi
          rcases mem_insert.mp hi with rfl | hi'
          · omega
          · rcases mem_insert.mp hi' with rfl | hi''
            · exact le_rfl
            · have : i ≤ q := Finset.le_sup (f := id) hi''
              omega
        have hnr' : ¬ restP (k, t - d, S') := by
          unfold restP
          dsimp only
          change ¬ (k ∉ S' ∧ t - d < (insert k S').sup Nat.succ + (2 * k + 1) ∧
            (if b ∈ S' then S'.sup id ≤ b else S'.sup id ≤ max b ((S'.erase (S'.sup id)).sup id) + d))
          rw [if_pos hbS', hsupS']
          intro h
          omega
        have hnear' : nearP (k, t, S) (k, t - d, S') := by
          unfold nearP
          dsimp only
          have h1 : S \ S' ⊆ {p} := by
            intro i hi
            have ⟨hiS, hiS'⟩ := mem_sdiff.mp hi
            by_contra hip
            exact hiS' (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨mem_singleton.not.mp hip, hiS⟩)))
          have h2 : S' \ S ⊆ {b, p - d} := by
            intro i hi
            rcases mem_insert.mp (mem_sdiff.mp hi).1 with rfl | hi'
            · exact mem_insert.mpr (Or.inl rfl)
            · rcases mem_insert.mp hi' with rfl | hi''
              · exact mem_insert.mpr (Or.inr (mem_singleton_self _))
              · exact absurd (mem_of_mem_erase hi'') (mem_sdiff.mp hi).2
          have hc1 : (S \ S').card ≤ 1 := by simpa using sdiff_card_le_of_subset h1
          have hc2 : (S' \ S).card ≤ 2 := (sdiff_card_le_of_subset h2).trans (Finset.card_le_two)
          omega
        have hinv' : step (k, t - d, S') = (k, t, S) := by
          have hnslack' : ¬ ((insert k S').sup Nat.succ + (2 * k + 1) ≤ t - d) := by omega
          have hcond2a' : b ∈ S' ∧ b < S'.sup id := ⟨hbS', by rw [hsupS']; omega⟩
          simp only [step, hkS', hnslack', ↓reduceIte]
          change (if b ∈ S' ∧ b < S'.sup id then
            (k, t - d + d, insert (S'.sup id + d) ((S'.erase (S'.sup id)).erase b)) else _) = (k, t, S)
          rw [if_pos hcond2a', hsupS']
          have her1 : S'.erase (p - d) = insert b (S.erase p) := by
            change (insert b (insert (p - d) (S.erase p))).erase (p - d) = _
            rw [Finset.insert_comm, Finset.erase_insert (by
              intro h
              rcases mem_insert.mp h with heq | h'
              · omega
              · exact hpd_not h')]
          rw [her1, Finset.erase_insert (fun h => hbS (mem_of_mem_erase h))]
          rw [show p - d + d = p by omega, show t - d + d = t by omega, Finset.insert_erase hpS]
        exact ⟨⟨by dsimp only; omega, hsub', hsum'⟩, heven', hne', hnr', hnear', rfl, hinv'⟩

end OMA.Proof_oeis_a290735_R3_H2_R1

theorem OMA.solution : OMA.R_oeis_a290735_R3_H2_R1.H1 := by
  intro n T P N rest near
  refine ⟨OMA.Proof_oeis_a290735_R3_H2_R1.step, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxn := mem_filter.mp hx
    have hyn := mem_filter.mp hy
    have hxT := mem_filter.mp hxn.1
    have hyT := mem_filter.mp hyn.1
    have hxP := OMA.Proof_oeis_a290735_R3_H2_R1.mem_T_iff.mp hxT.1
    have hyP := OMA.Proof_oeis_a290735_R3_H2_R1.mem_T_iff.mp hyT.1
    have hrx : ¬ OMA.Proof_oeis_a290735_R3_H2_R1.restP x := hxn.2
    have hry : ¬ OMA.Proof_oeis_a290735_R3_H2_R1.restP y := hyn.2
    have hx_inv := (OMA.Proof_oeis_a290735_R3_H2_R1.step_props hxP.1 hxP.2.1 hxP.2.2 hxT.2 hrx).2.2.2.2.2.2
    have hy_inv := (OMA.Proof_oeis_a290735_R3_H2_R1.step_props hyP.1 hyP.2.1 hyP.2.2 hyT.2 hry).2.2.2.2.2.2
    rw [← hx_inv, hxy, hy_inv]
  · intro x hx hnr
    have hxT := mem_filter.mp hx
    have hxP := OMA.Proof_oeis_a290735_R3_H2_R1.mem_T_iff.mp hxT.1
    have h := OMA.Proof_oeis_a290735_R3_H2_R1.step_props hxP.1 hxP.2.1 hxP.2.2 hxT.2 hnr
    exact ⟨mem_erase.mpr ⟨h.2.2.1, mem_filter.mpr ⟨OMA.Proof_oeis_a290735_R3_H2_R1.mem_T_iff.mpr h.1, h.2.1⟩⟩,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
