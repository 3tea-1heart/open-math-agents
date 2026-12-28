import OMAReductions.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1

-- Proof of perfect-partition-derangements-reduced-latin-squares-every-n.R1.H2.R1.H1.R1.H2.R1.H2
-- (0/1 Gale-Ryser / Hoffman circulation theorem via alternating augmenting paths)
-- Credit: @andreafulcheri

open Finset

private def rowCnt {n : ℕ} (Y : Finset (Fin n × Fin n)) (i : Fin n) : ℕ :=
  (univ.filter fun j : Fin n => (i, j) ∈ Y).card

private def colCnt {n : ℕ} (Y : Finset (Fin n × Fin n)) (j : Fin n) : ℕ :=
  (univ.filter fun i : Fin n => (i, j) ∈ Y).card

private lemma rowCnt_eq_sum {n : ℕ} (Y : Finset (Fin n × Fin n)) (i : Fin n) :
    rowCnt Y i = ∑ j : Fin n, if (i, j) ∈ Y then 1 else 0 := by
  unfold rowCnt; simp

private lemma colCnt_eq_sum {n : ℕ} (Y : Finset (Fin n × Fin n)) (j : Fin n) :
    colCnt Y j = ∑ i : Fin n, if (i, j) ∈ Y then 1 else 0 := by
  unfold colCnt; simp

private lemma sum_rowCnt {n : ℕ} (Y : Finset (Fin n × Fin n)) :
    ∑ i : Fin n, rowCnt Y i = Y.card := by
  simp_rw [rowCnt_eq_sum]
  rw [← sum_product']
  simp

private lemma sum_colCnt {n : ℕ} (Y : Finset (Fin n × Fin n)) :
    ∑ j : Fin n, colCnt Y j = Y.card := by
  simp_rw [colCnt_eq_sum]
  rw [sum_comm, ← sum_product']
  simp

private inductive IsAlt {n : ℕ} (E Y : Finset (Fin n × Fin n)) :
    Fin n → Fin n → List (Fin n × Fin n) → Prop
  | single {i j} (h : (i, j) ∈ E \ Y) : IsAlt E Y i j [(i, j)]
  | step {i₁ j₁ i₂ j₂ rest}
      (hf : (i₁, j₁) ∈ E \ Y) (hb : (i₂, j₁) ∈ Y)
      (hrest : IsAlt E Y i₂ j₂ rest) :
      IsAlt E Y i₁ j₂ ((i₁, j₁) :: (i₂, j₁) :: rest)

private lemma find_fwd_suffix {n : ℕ} {E Y : Finset (Fin n × Fin n)}
    {u v : Fin n} {r : List (Fin n × Fin n)} (hr : IsAlt E Y u v r)
    {p q : Fin n} (hmem : (p, q) ∈ r) (hf : (p, q) ∈ E \ Y) :
    ∃ r', IsAlt E Y p v r' ∧ r'.length ≤ r.length := by
  induction hr with
  | single hfs =>
    simp only [List.mem_singleton] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
    exact ⟨[(p, q)], IsAlt.single hfs, le_rfl⟩
  | step hfs hbs hr' ihr =>
    simp only [List.mem_cons] at hmem
    rcases hmem with he | he | hm'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨_, IsAlt.step hfs hbs hr', le_rfl⟩
    · exact absurd (he ▸ hbs) (mem_sdiff.mp hf).2
    · obtain ⟨r'', hr'', hl⟩ := ihr hm'
      exact ⟨r'', hr'', by simp; omega⟩

private lemma find_bwd_suffix {n : ℕ} {E Y : Finset (Fin n × Fin n)}
    {u v : Fin n} {r : List (Fin n × Fin n)} (hr : IsAlt E Y u v r)
    {p q : Fin n} (hmem : (p, q) ∈ r) (hb : (p, q) ∈ Y) :
    ∃ r', IsAlt E Y p v r' ∧ r'.length + 2 ≤ r.length := by
  induction hr with
  | single hfs =>
    simp only [List.mem_singleton] at hmem
    exact absurd (hmem ▸ hb) (mem_sdiff.mp hfs).2
  | step hfs hbs hr' ihr =>
    simp only [List.mem_cons] at hmem
    rcases hmem with he | he | hm'
    · exact absurd (he ▸ hb) (mem_sdiff.mp hfs).2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨_, hr', by simp⟩
    · obtain ⟨r'', hr'', hl⟩ := ihr hm'
      exact ⟨r'', hr'', by simp; omega⟩

private lemma isAlt_shorten {n : ℕ} {E Y : Finset (Fin n × Fin n)}
    {i j : Fin n} {es : List (Fin n × Fin n)} (h : IsAlt E Y i j es)
    (hnd : ¬ es.Nodup) :
    ∃ es', IsAlt E Y i j es' ∧ es'.length < es.length := by
  induction h with
  | single _ => exact absurd (List.nodup_singleton _) hnd
  | @step i₁ j₁ i₂ j₂ rest hf hb hrest ih =>
    rw [List.nodup_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases hm1 : (i₁, j₁) ∈ ((i₂, j₁) :: rest)
    · simp only [List.mem_cons] at hm1
      rcases hm1 with he | hm1'
      · exact absurd (he ▸ hb) (mem_sdiff.mp hf).2
      · obtain ⟨r', hr', hl⟩ := find_fwd_suffix hrest hm1' hf
        exact ⟨r', hr', by simp; omega⟩
    · have hor := hnd hm1
      by_cases hm2 : (i₂, j₁) ∈ rest
      · obtain ⟨r', hr', hl⟩ := find_bwd_suffix hrest hm2 hb
        exact ⟨(i₁, j₁) :: (i₂, j₁) :: r', IsAlt.step hf hb hr', by simp; omega⟩
      · obtain ⟨r', hr', hl⟩ := ih (hor hm2)
        exact ⟨(i₁, j₁) :: (i₂, j₁) :: r', IsAlt.step hf hb hr', by simp; omega⟩

private lemma augment_alt {n : ℕ} {E : Finset (Fin n × Fin n)} :
    ∀ {k : ℕ} {Y : Finset (Fin n × Fin n)} {i j : Fin n} {es : List (Fin n × Fin n)},
      es.length = k → Y ⊆ E → IsAlt E Y i j es → es.Nodup →
      ∃ Y' : Finset (Fin n × Fin n), Y' ⊆ E ∧ Y'.card = Y.card + 1 ∧
        (∀ r : Fin n, rowCnt Y' r = rowCnt Y r + if r = i then 1 else 0) ∧
        (∀ c : Fin n, colCnt Y' c = colCnt Y c + if c = j then 1 else 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Y i j es hlen hYE h hnd
    cases h with
    | single hf =>
      have hfE : (i, j) ∈ E := (mem_sdiff.mp hf).1
      have hfY : (i, j) ∉ Y := (mem_sdiff.mp hf).2
      refine ⟨insert (i, j) Y, insert_subset hfE hYE, card_insert_of_notMem hfY, ?_, ?_⟩
      · intro r
        simp only [rowCnt_eq_sum]
        have : ∀ c : Fin n, (if (r, c) ∈ insert (i, j) Y then 1 else 0) =
            (if (r, c) ∈ Y then 1 else 0) + (if r = i ∧ c = j then 1 else 0) := by
          intro c
          by_cases hrc : r = i ∧ c = j
          · obtain ⟨rfl, rfl⟩ := hrc; simp [hfY]
          · have hne : (r, c) ≠ (i, j) := fun he => hrc (Prod.mk.inj he)
            simp [hne, hrc]
        simp_rw [this, sum_add_distrib]
        by_cases hri : r = i
        · subst hri; simp
        · simp [hri]
      · intro c
        simp only [colCnt_eq_sum]
        have : ∀ r : Fin n, (if (r, c) ∈ insert (i, j) Y then 1 else 0) =
            (if (r, c) ∈ Y then 1 else 0) + (if r = i ∧ c = j then 1 else 0) := by
          intro r
          by_cases hrc : r = i ∧ c = j
          · obtain ⟨rfl, rfl⟩ := hrc; simp [hfY]
          · have hne : (r, c) ≠ (i, j) := fun he => hrc (Prod.mk.inj he)
            simp [hne, hrc]
        simp_rw [this, sum_add_distrib]
        by_cases hcj : c = j
        · subst hcj; simp
        · simp [hcj]
    | step hf hb hrest =>
      rename_i j₁ i₂ rest
      rw [List.nodup_cons, List.nodup_cons] at hnd
      have hnot1 : (i, j₁) ∉ rest := fun hm => hnd.1 (List.mem_cons_of_mem _ hm)
      have hnot2 : (i₂, j₁) ∉ rest := hnd.2.1
      have hnd_rest : rest.Nodup := hnd.2.2
      have hne12 : (i, j₁) ≠ (i₂, j₁) := fun he => (mem_sdiff.mp hf).2 (he ▸ hb)
      let Y1 : Finset (Fin n × Fin n) := (insert (i, j₁) Y).erase (i₂, j₁)
      have hY1E : Y1 ⊆ E := (erase_subset _ _).trans (insert_subset (mem_sdiff.mp hf).1 hYE)
      have hY1_card : Y1.card = Y.card := by
        have hm : (i₂, j₁) ∈ insert (i, j₁) Y := mem_insert_of_mem hb
        rw [show Y1 = (insert (i, j₁) Y).erase (i₂, j₁) from rfl,
          card_erase_of_mem hm, card_insert_of_notMem (mem_sdiff.mp hf).2]
        omega
      have hrest1 : IsAlt E Y1 i₂ j rest := by
        have hconv : ∀ {u v : Fin n} {r : List (Fin n × Fin n)}, IsAlt E Y u v r →
            (i, j₁) ∉ r → (i₂, j₁) ∉ r → IsAlt E Y1 u v r := by
          intro u v r hr
          induction hr with
          | @single u' v' hfs =>
            intro hn1 hn2
            refine IsAlt.single (mem_sdiff.mpr ⟨(mem_sdiff.mp hfs).1, ?_⟩)
            intro hm
            have hne1 : (u', v') ≠ (i, j₁) := fun he => hn1 (by simp [he])
            have hm' := mem_of_mem_erase hm
            exact (mem_sdiff.mp hfs).2 ((mem_insert.mp hm').resolve_left hne1)
          | step hfs hbs hr' ihr =>
            intro hn1 hn2
            simp only [List.mem_cons, not_or] at hn1 hn2
            refine IsAlt.step (mem_sdiff.mpr ⟨(mem_sdiff.mp hfs).1, ?_⟩) ?_
              (ihr hn1.2.2 hn2.2.2)
            · intro hm
              have hm' := mem_of_mem_erase hm
              exact (mem_sdiff.mp hfs).2 ((mem_insert.mp hm').resolve_left (Ne.symm hn1.1))
            · exact mem_erase.mpr ⟨Ne.symm hn2.2.1, mem_insert_of_mem hbs⟩
        exact hconv hrest hnot1 hnot2
      have hlt_k : rest.length < k := by simp at hlen; omega
      obtain ⟨Y', hY'E, hY'_card, hrow, hcol⟩ := ih rest.length hlt_k rfl hY1E hrest1 hnd_rest
      refine ⟨Y', hY'E, by omega, ?_, ?_⟩
      · intro r
        rw [hrow r]
        have hrow1 : rowCnt Y1 r + (if r = i₂ then 1 else 0) =
            rowCnt Y r + (if r = i then 1 else 0) := by
          simp only [rowCnt_eq_sum]
          have hpt : ∀ c : Fin n,
              (if (r, c) ∈ Y1 then 1 else 0) + (if r = i₂ ∧ c = j₁ then 1 else 0) =
              (if (r, c) ∈ Y then 1 else 0) + (if r = i ∧ c = j₁ then 1 else 0) := by
            intro c
            by_cases h1 : r = i ∧ c = j₁
            · rcases h1 with ⟨hr_eq, hc_eq⟩
              have hm1 : (r, c) ∈ Y1 := by
                rw [hr_eq, hc_eq]; exact mem_erase.mpr ⟨hne12, mem_insert_self _ _⟩
              have hni : ¬ (r = i₂ ∧ c = j₁) := fun h => hne12 (by rw [← hr_eq, h.1])
              have hnm : (r, c) ∉ Y := by rw [hr_eq, hc_eq]; exact (mem_sdiff.mp hf).2
              rw [if_pos hm1, if_neg hni, if_neg hnm, if_pos ⟨hr_eq, hc_eq⟩]
            · by_cases h2 : r = i₂ ∧ c = j₁
              · rcases h2 with ⟨hr_eq, hc_eq⟩
                have hnm1 : (r, c) ∉ Y1 := by
                  rw [hr_eq, hc_eq]; exact fun hm => (mem_erase.mp hm).1 rfl
                have hmy : (r, c) ∈ Y := by rw [hr_eq, hc_eq]; exact hb
                rw [if_neg hnm1, if_pos ⟨hr_eq, hc_eq⟩, if_pos hmy, if_neg h1]
              · have hne1 : (r, c) ≠ (i, j₁) := fun he => h1 (Prod.mk.inj he)
                have hne2 : (r, c) ≠ (i₂, j₁) := fun he => h2 (Prod.mk.inj he)
                have hiff : (r, c) ∈ Y1 ↔ (r, c) ∈ Y := by simp [Y1, hne1, hne2]
                simp [hiff, h1, h2]
          have hs := sum_congr (s₁ := univ) rfl (fun c _ => hpt c)
          rw [sum_add_distrib, sum_add_distrib] at hs
          have hi2 : ∑ c : Fin n, (if r = i₂ ∧ c = j₁ then 1 else 0) = if r = i₂ then 1 else 0 := by
            by_cases hr : r = i₂ <;> simp [hr]
          have hi1 : ∑ c : Fin n, (if r = i ∧ c = j₁ then 1 else 0) = if r = i then 1 else 0 := by
            by_cases hr : r = i <;> simp [hr]
          omega
        omega
      · intro c
        rw [hcol c]
        have hcol1 : colCnt Y1 c = colCnt Y c := by
          simp only [colCnt_eq_sum]
          have hpt : ∀ r : Fin n,
              (if (r, c) ∈ Y1 then 1 else 0) + (if r = i₂ ∧ c = j₁ then 1 else 0) =
              (if (r, c) ∈ Y then 1 else 0) + (if r = i ∧ c = j₁ then 1 else 0) := by
            intro r
            by_cases h1 : r = i ∧ c = j₁
            · rcases h1 with ⟨hr_eq, hc_eq⟩
              have hm1 : (r, c) ∈ Y1 := by
                rw [hr_eq, hc_eq]; exact mem_erase.mpr ⟨hne12, mem_insert_self _ _⟩
              have hni : ¬ (r = i₂ ∧ c = j₁) := fun h => hne12 (by rw [← hr_eq, h.1])
              have hnm : (r, c) ∉ Y := by rw [hr_eq, hc_eq]; exact (mem_sdiff.mp hf).2
              rw [if_pos hm1, if_neg hni, if_neg hnm, if_pos ⟨hr_eq, hc_eq⟩]
            · by_cases h2 : r = i₂ ∧ c = j₁
              · rcases h2 with ⟨hr_eq, hc_eq⟩
                have hnm1 : (r, c) ∉ Y1 := by
                  rw [hr_eq, hc_eq]; exact fun hm => (mem_erase.mp hm).1 rfl
                have hmy : (r, c) ∈ Y := by rw [hr_eq, hc_eq]; exact hb
                rw [if_neg hnm1, if_pos ⟨hr_eq, hc_eq⟩, if_pos hmy, if_neg h1]
              · have hne1 : (r, c) ≠ (i, j₁) := fun he => h1 (Prod.mk.inj he)
                have hne2 : (r, c) ≠ (i₂, j₁) := fun he => h2 (Prod.mk.inj he)
                have hiff : (r, c) ∈ Y1 ↔ (r, c) ∈ Y := by simp [Y1, hne1, hne2]
                simp [hiff, h1, h2]
          have hs := sum_congr (s₁ := univ) rfl (fun r _ => hpt r)
          rw [sum_add_distrib, sum_add_distrib] at hs
          have hi2 : ∑ r : Fin n, (if r = i₂ ∧ c = j₁ then 1 else 0) = if c = j₁ then 1 else 0 := by
            by_cases hc : c = j₁ <;> simp [hc]
          have hi1 : ∑ r : Fin n, (if r = i ∧ c = j₁ then 1 else 0) = if c = j₁ then 1 else 0 := by
            by_cases hc : c = j₁ <;> simp [hc]
          omega
        omega

private inductive Reach {n : ℕ} (E Y : Finset (Fin n × Fin n)) (S₀ : Finset (Fin n)) :
    Fin n ⊕ Fin n → Prop
  | base {i} (h : i ∈ S₀) : Reach E Y S₀ (Sum.inl i)
  | fwd {i j} (hr : Reach E Y S₀ (Sum.inl i)) (he : (i, j) ∈ E \ Y) :
      Reach E Y S₀ (Sum.inr j)
  | bwd {i j} (hr : Reach E Y S₀ (Sum.inr j)) (he : (i, j) ∈ Y) :
      Reach E Y S₀ (Sum.inl i)

private lemma isAlt_append_step {n : ℕ} {E Y : Finset (Fin n × Fin n)}
    {i₀ j₁ i₁ j₂ : Fin n} {es : List (Fin n × Fin n)}
    (h : IsAlt E Y i₀ j₁ es) (hb : (i₁, j₁) ∈ Y) (hf : (i₁, j₂) ∈ E \ Y) :
    IsAlt E Y i₀ j₂ (es ++ [(i₁, j₁), (i₁, j₂)]) := by
  induction h with
  | single hf0 => exact IsAlt.step hf0 hb (IsAlt.single hf)
  | step hf0 hb0 _ ih => exact IsAlt.step hf0 hb0 (ih hb)

private lemma reach_to_alt {n : ℕ} {E Y : Finset (Fin n × Fin n)} {S₀ : Finset (Fin n)} :
    ∀ {x : Fin n ⊕ Fin n}, Reach E Y S₀ x →
      (∀ i, x = Sum.inl i → i ∈ S₀ ∨ ∃ j, (i, j) ∈ Y ∧ ∃ i₀ ∈ S₀, ∃ es, IsAlt E Y i₀ j es) ∧
      (∀ j, x = Sum.inr j → ∃ i₀ ∈ S₀, ∃ es, IsAlt E Y i₀ j es) := by
  intro x h
  induction h with
  | base hi =>
    constructor
    · intro _ he; cases he; exact Or.inl hi
    · intro _ he; cases he
  | @fwd i j _ he ih =>
    constructor
    · intro _ h; cases h
    · intro j' h
      cases h
      rcases ih.1 i rfl with hi | ⟨j0, hb0, i₀, hi₀, es, hes⟩
      · exact ⟨i, hi, [(i, j)], IsAlt.single he⟩
      · exact ⟨i₀, hi₀, es ++ [(i, j0), (i, j)], isAlt_append_step hes hb0 he⟩
  | @bwd i j _ he ih =>
    constructor
    · intro i' h
      cases h
      obtain ⟨i₀, hi₀, es, hes⟩ := ih.2 j rfl
      exact Or.inr ⟨j, he, i₀, hi₀, es, hes⟩
    · intro _ h; cases h

private lemma isAlt_reach {n : ℕ} {E Y : Finset (Fin n × Fin n)} {S₀ : Finset (Fin n)}
    {i₀ j : Fin n} {es : List (Fin n × Fin n)} (h : IsAlt E Y i₀ j es) :
    Reach E Y S₀ (Sum.inl i₀) → Reach E Y S₀ (Sum.inr j) := by
  induction h with
  | single hf => intro hr; exact Reach.fwd hr hf
  | step hf hb _ ih => intro hr; exact ih (Reach.bwd (Reach.fwd hr hf) hb)

theorem OMA.solution :
    OMA.R_perfect_partition_derangements_reduced_latin_squares_every_n_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro n r L U hLU hU1 hcond
  have hL_row : ∀ i : Fin n, ∑ j : Fin n, L i j ≤ r := fun i => by
    have h := hcond (univ.erase i) univ
    have hc : (univ.erase i)ᶜ = {i} := by ext x; simp
    have hce : (univ : Finset (Fin n))ᶜ = ∅ := by simp
    rw [hc, hce] at h
    simp only [sum_singleton, sum_empty, sum_const_zero, add_zero, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin] at h
    have hi : 1 ≤ n := Fin.pos i
    have hmul : r * (n - 1) + r = r * n := by
      rw [← mul_add_one, Nat.sub_add_cancel hi]
    omega
  have hL_col : ∀ j : Fin n, ∑ i : Fin n, L i j ≤ r := fun j => by
    have h := hcond ∅ {j}
    simp only [card_empty, mul_zero, zero_add, compl_empty, card_singleton, mul_one,
      sum_empty, sum_singleton, add_zero] at h
    exact h
  let rowD (i : Fin n) : ℕ := r - ∑ j : Fin n, L i j
  let colD (j : Fin n) : ℕ := r - ∑ i : Fin n, L i j
  let E : Finset (Fin n × Fin n) := univ.filter fun p => L p.1 p.2 < U p.1 p.2
  have hsum_rowD : ∑ i : Fin n, rowD i + ∑ i : Fin n, ∑ j : Fin n, L i j = r * n := by
    rw [← sum_add_distrib]
    have : ∀ i : Fin n, rowD i + ∑ j : Fin n, L i j = r := fun i => Nat.sub_add_cancel (hL_row i)
    simp_rw [this]; simp [mul_comm]
  have hsum_colD : ∑ j : Fin n, colD j + ∑ i : Fin n, ∑ j : Fin n, L i j = r * n := by
    rw [sum_comm (s := univ) (t := univ) (f := L), ← sum_add_distrib]
    have : ∀ j : Fin n, colD j + ∑ i : Fin n, L i j = r := fun j => Nat.sub_add_cancel (hL_col j)
    simp_rw [this]; simp [mul_comm]
  have hsum_DC : ∑ i : Fin n, rowD i = ∑ j : Fin n, colD j := by omega
  let valid (Y : Finset (Fin n × Fin n)) : Prop :=
    Y ⊆ E ∧ (∀ i : Fin n, rowCnt Y i ≤ rowD i) ∧ (∀ j : Fin n, colCnt Y j ≤ colD j)
  let F : Finset (Finset (Fin n × Fin n)) := E.powerset.filter valid
  have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    empty_subset _, fun _ => by simp [rowCnt], fun _ => by simp [colCnt]⟩⟩
  obtain ⟨Y, hYF, hYmax⟩ := exists_max_image F Finset.card hFne
  have hYv : valid Y := (mem_filter.mp hYF).2
  have hYE : Y ⊆ E := hYv.1
  have hYrow : ∀ i, rowCnt Y i ≤ rowD i := hYv.2.1
  have hYcol : ∀ j, colCnt Y j ≤ colD j := hYv.2.2
  have hfull : Y.card = ∑ i : Fin n, rowD i := by
    by_contra hne
    have hlt : Y.card < ∑ i : Fin n, rowD i :=
      lt_of_le_of_ne (by rw [← sum_rowCnt Y]; exact sum_le_sum fun i _ => hYrow i) hne
    let S₀ : Finset (Fin n) := univ.filter fun i => rowCnt Y i < rowD i
    let S : Finset (Fin n) := univ.filter fun i => Reach E Y S₀ (Sum.inl i)
    let T : Finset (Fin n) := univ.filter fun j => Reach E Y S₀ (Sum.inr j)
    by_cases haug : ∃ j ∈ T, colCnt Y j < colD j
    · obtain ⟨j_end, hjT, hj_lt⟩ := haug
      have hreach_j : Reach E Y S₀ (Sum.inr j_end) := (mem_filter.mp hjT).2
      have hex_alt : ∃ m : ℕ, ∃ i₀ ∈ S₀, ∃ j ∈ T, colCnt Y j < colD j ∧
          ∃ es, es.length = m ∧ IsAlt E Y i₀ j es := by
        obtain ⟨i₀, hi₀, es, hes⟩ := (reach_to_alt hreach_j).2 j_end rfl
        exact ⟨es.length, i₀, hi₀, j_end, hjT, hj_lt, es, rfl, hes⟩
      let m := Nat.find hex_alt
      obtain ⟨i₀, hi₀, j, _, hj_lt', es, hlen, hes⟩ := Nat.find_spec hex_alt
      have hnd : es.Nodup := by
        by_contra hnot
        obtain ⟨es', hes', hl'⟩ := isAlt_shorten hes hnot
        have : es'.length < m := by omega
        exact Nat.find_min hex_alt this ⟨i₀, hi₀, j,
          mem_filter.mpr ⟨mem_univ _, isAlt_reach hes' (Reach.base hi₀)⟩, hj_lt', es', rfl, hes'⟩
      obtain ⟨Y', hY'E, hY'_card, hrow', hcol'⟩ := augment_alt rfl hYE hes hnd
      have hY'v : valid Y' := by
        refine ⟨hY'E, fun r' => ?_, fun c' => ?_⟩
        · rw [hrow' r']
          by_cases hr' : r' = i₀
          · subst hr'; have := (mem_filter.mp hi₀).2; simp; omega
          · simp [hr', hYrow r']
        · rw [hcol' c']
          by_cases hc' : c' = j
          · subst hc'; simp; omega
          · simp [hc', hYcol c']
      have hY'F : Y' ∈ F := mem_filter.mpr ⟨mem_powerset.mpr hY'E, hY'v⟩
      have := hYmax Y' hY'F
      omega
    · push Not at haug
      have hT_eq : ∀ j ∈ T, colCnt Y j = colD j := fun j hj =>
        le_antisymm (hYcol j) (haug j hj)
      have hS₀_sub : S₀ ⊆ S := fun i hi => mem_filter.mpr ⟨mem_univ _, Reach.base hi⟩
      have hrow_strict : ∑ i ∈ S, rowCnt Y i < ∑ i ∈ S, rowD i := by
        have hlt_S₀ : ∃ i ∈ S₀, rowCnt Y i < rowD i := by
          by_contra hall
          push Not at hall
          have heq_all : ∀ i : Fin n, rowCnt Y i = rowD i := fun i => by
            refine le_antisymm (hYrow i) ?_
            by_contra hlt_i; push Not at hlt_i
            have := hall i (mem_filter.mpr ⟨mem_univ _, hlt_i⟩)
            omega
          have : Y.card = ∑ i : Fin n, rowD i := by
            rw [← sum_rowCnt Y]; exact sum_congr rfl fun i _ => heq_all i
          omega
        obtain ⟨i, hi₀, hi_lt⟩ := hlt_S₀
        exact sum_lt_sum (fun x _ => hYrow x) ⟨i, hS₀_sub hi₀, hi_lt⟩
      have hS_split : ∑ i ∈ S, rowCnt Y i =
          (∑ i ∈ S, ∑ j ∈ T, if (i, j) ∈ Y then 1 else 0) +
          (∑ i ∈ S, ∑ j ∈ Tᶜ, if (i, j) ∈ Y then 1 else 0) := by
        simp_rw [rowCnt_eq_sum]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ =>
          (sum_compl_add_sum T (fun j => if (i, j) ∈ Y then 1 else 0)).symm.trans (add_comm _ _)
      have hST_eq : ∑ i ∈ S, ∑ j ∈ T, (if (i, j) ∈ Y then 1 else 0) = ∑ j ∈ T, colCnt Y j := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [colCnt_eq_sum]
        refine sum_subset (subset_univ S) fun i _ hiS => ?_
        have hnotY : (i, j) ∉ Y := fun hy =>
          hiS (mem_filter.mpr ⟨mem_univ _, Reach.bwd (mem_filter.mp hj).2 hy⟩)
        simp [hnotY]
      have hSTc_eq : ∑ i ∈ S, ∑ j ∈ Tᶜ, (if (i, j) ∈ Y then 1 else 0) =
          ∑ i ∈ S, ∑ j ∈ Tᶜ, (U i j - L i j) := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        have hle := hLU i j
        have hu1 := hU1 i j
        by_cases hlt_ij : L i j < U i j
        · have hE : (i, j) ∈ E := mem_filter.mpr ⟨mem_univ _, hlt_ij⟩
          have hY : (i, j) ∈ Y := by
            by_contra hnotY
            have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ _,
              Reach.fwd (mem_filter.mp hi).2 (mem_sdiff.mpr ⟨hE, hnotY⟩)⟩
            exact (mem_compl.mp hj) hjT
          simp [hY]; omega
        · have hnotE : (i, j) ∉ E := by simp [E, hlt_ij]
          have hnotY : (i, j) ∉ Y := fun hy => hnotE (hYE hy)
          simp [hnotY]; omega
      have hST_colD : ∑ j ∈ T, colCnt Y j = ∑ j ∈ T, colD j := sum_congr rfl hT_eq
      have hcomb : ∑ j ∈ T, colD j + ∑ i ∈ S, ∑ j ∈ Tᶜ, (U i j - L i j) < ∑ i ∈ S, rowD i := by
        omega
      have horig := hcond S T
      have hL_S : ∑ i ∈ S, rowD i + ∑ i ∈ S, ∑ j : Fin n, L i j = r * S.card := by
        rw [← sum_add_distrib]
        have : ∀ i ∈ S, rowD i + ∑ j : Fin n, L i j = r := fun i _ => Nat.sub_add_cancel (hL_row i)
        simp [sum_congr rfl this, mul_comm]
      have hL_T : ∑ j ∈ T, colD j + ∑ j ∈ T, ∑ i : Fin n, L i j = r * T.card := by
        rw [← sum_add_distrib]
        have : ∀ j ∈ T, colD j + ∑ i : Fin n, L i j = r := fun j _ => Nat.sub_add_cancel (hL_col j)
        simp [sum_congr rfl this, mul_comm]
      have hL_spS : ∑ i ∈ S, ∑ j : Fin n, L i j =
          (∑ i ∈ S, ∑ j ∈ T, L i j) + (∑ i ∈ S, ∑ j ∈ Tᶜ, L i j) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ =>
          (sum_compl_add_sum T (L i)).symm.trans (add_comm _ _)
      have hL_spT : ∑ j ∈ T, ∑ i : Fin n, L i j =
          (∑ i ∈ S, ∑ j ∈ T, L i j) + (∑ i ∈ Sᶜ, ∑ j ∈ T, L i j) := by
        rw [sum_comm (s := S) (t := T), sum_comm (s := Sᶜ) (t := T), ← sum_add_distrib]
        refine sum_congr rfl fun j _ =>
          (sum_compl_add_sum S (fun i => L i j)).symm.trans (add_comm _ _)
      have hUL : ∑ i ∈ S, ∑ j ∈ Tᶜ, (U i j - L i j) + ∑ i ∈ S, ∑ j ∈ Tᶜ, L i j =
          ∑ i ∈ S, ∑ j ∈ Tᶜ, U i j := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hLU i j)
      omega
  -- Construct X i j = L i j + if (i, j) ∈ Y then 1 else 0
  have hYrow_eq : ∀ i : Fin n, rowCnt Y i = rowD i := by
    intro i
    refine le_antisymm (hYrow i) ?_
    by_contra hlt; push Not at hlt
    have := sum_lt_sum (fun x _ => hYrow x) ⟨i, mem_univ _, hlt⟩
    rw [sum_rowCnt Y] at this
    omega
  have hYcol_eq : ∀ j : Fin n, colCnt Y j = colD j := by
    intro j
    refine le_antisymm (hYcol j) ?_
    by_contra hlt; push Not at hlt
    have := sum_lt_sum (fun x _ => hYcol x) ⟨j, mem_univ _, hlt⟩
    rw [sum_colCnt Y] at this
    omega
  refine ⟨fun i j => L i j + if (i, j) ∈ Y then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only; omega
  · intro i j; dsimp only
    split_ifs with hy
    · have hlt : L i j < U i j := (mem_filter.mp (hYE hy)).2
      omega
    · simpa using hLU i j
  · intro i
    rw [sum_add_distrib, ← rowCnt_eq_sum Y i, hYrow_eq i]
    exact Nat.add_sub_cancel' (hL_row i)
  · intro j
    rw [sum_add_distrib, ← colCnt_eq_sum Y j, hYcol_eq j]
    exact Nat.add_sub_cancel' (hL_col j)
