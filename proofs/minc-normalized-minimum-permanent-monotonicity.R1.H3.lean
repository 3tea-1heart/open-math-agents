import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R1

-- Proof of step minc-normalized-minimum-permanent-monotonicity.R1.H3
-- Credit: @zebramaster

/-!
Positivity and bipartition connectivity of permanent-minimizing regular (0,1)-matrices

For any `k`-regular `(0,1)`-matrix `A` with `1 ≤ k`, double-counting ones across column subsets
verifies Hall's marriage condition and yields a permutation `σ` with `∀ j, A (σ j) j = 1`, hence
`0 < A.permanent`.

When `2 ≤ k` and `A` minimizes the permanent over `regular v k`, suppose a nontrivial row subset
`S` had no column meeting both `S` and `Sᶜ`. Then the columns split into `J₁` (supported inside
`S`) and `J₁ᶜ` (supported outside `S`) with `J₁.card = S.card`. Taking a perfect matching `σ₁` of
`A` and a disjoint perfect matching `σ₂` of the `(k - 1)`-regular matrix obtained by zeroing `σ₁`,
pick `j₁ ∈ J₁`, `j₂ ∉ J₁`, `a₁ = σ₁ j₁ ∈ S`, and `a₂ = σ₂ j₂ ∉ S`. Switching `(a₁, j₁)` and
`(a₂, j₂)` with `(a₁, j₂)` and `(a₂, j₁)` produces `B ∈ regular v k` whose valid permutations
inject into `PA.erase σ₁` via swapping `j₁` and `j₂` whenever `τ j₁ = a₂`, contradicting
minimality of `A.permanent`.
-/

open Finset OMA.S_minc_normalized_minimum_permanent_monotonicity

namespace OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H3

private lemma exists_perm_of_regular {v k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin v) (Fin v) ℕ} (hA : A ∈ regular v k) :
    ∃ σ : Equiv.Perm (Fin v), ∀ j : Fin v, A (σ j) j = 1 := by
  rcases hA with ⟨hA_le, hA_row, hA_col⟩
  let t : Fin v → Finset (Fin v) := fun j => univ.filter fun i : Fin v => A i j = 1
  have hhall : ∀ I : Finset (Fin v), I.card ≤ (I.biUnion t).card := by
    intro I
    have hmul : I.card * k ≤ (I.biUnion t).card * k := by
      calc I.card * k
          = ∑ _j ∈ I, k := by rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ j ∈ I, ∑ i : Fin v, A i j := by
            refine Finset.sum_congr rfl fun j _ => (hA_col j).symm
        _ = ∑ j ∈ I, ∑ i ∈ I.biUnion t, A i j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have hne1 : A i j ≠ 1 := by
              intro h1
              apply hi
              exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
            have hle := hA_le i j
            omega
        _ = ∑ i ∈ I.biUnion t, ∑ j ∈ I, A i j := Finset.sum_comm
        _ ≤ ∑ i ∈ I.biUnion t, ∑ j : Fin v, A i j := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ∑ _i ∈ I.biUnion t, k := by
            refine Finset.sum_congr rfl fun i _ => hA_row i
        _ = (I.biUnion t).card * k := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective (f := f)).mp hf_inj), fun j => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem j)).2

private lemma permanent_eq_card_perms {v : ℕ} {M : Matrix (Fin v) (Fin v) ℕ}
    (hM : ∀ i j, M i j ≤ 1) :
    M.permanent = (univ.filter fun σ : Equiv.Perm (Fin v) => ∀ j : Fin v, M (σ j) j = 1).card := by
  rw [Matrix.permanent]
  have hterm : ∀ σ : Equiv.Perm (Fin v),
      (∏ j : Fin v, M (σ j) j) = if (∀ j : Fin v, M (σ j) j = 1) then 1 else 0 := by
    intro σ
    split_ifs with h
    · exact Finset.prod_eq_one fun j _ => h j
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have h0 : M (σ j) j = 0 := by
        have hle := hM (σ j) j
        omega
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  calc ∑ σ : Equiv.Perm (Fin v), ∏ j : Fin v, M (σ j) j
      = ∑ σ : Equiv.Perm (Fin v), (if (∀ j : Fin v, M (σ j) j = 1) then (1 : ℕ) else 0) :=
        Finset.sum_congr rfl fun σ _ => hterm σ
    _ = (univ.filter fun σ : Equiv.Perm (Fin v) => ∀ j : Fin v, M (σ j) j = 1).card := by
        rw [Finset.sum_boole, Nat.cast_id]

private lemma sum_swap_two {α : Type*} [DecidableEq α] (s : Finset α)
    {u w : α} (hu : u ∈ s) (hw : w ∈ s) (huw : u ≠ w)
    (f g : α → ℕ)
    (hfu : f u = 1) (hfw : f w = 0)
    (hgu : g u = 0) (hgw : g w = 1)
    (hrest : ∀ x ∈ s, x ≠ u → x ≠ w → g x = f x) :
    ∑ x ∈ s, g x = ∑ x ∈ s, f x := by
  have h1 := Finset.add_sum_erase s g hu
  have h2 := Finset.add_sum_erase s f hu
  have hwu : w ∈ s.erase u := Finset.mem_erase.mpr ⟨huw.symm, hw⟩
  have h3 := Finset.add_sum_erase (s.erase u) g hwu
  have h4 := Finset.add_sum_erase (s.erase u) f hwu
  have h5 : ∑ x ∈ (s.erase u).erase w, g x = ∑ x ∈ (s.erase u).erase w, f x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    exact hrest x hx2.2 hx2.1 hx1.1
  omega

private lemma min_permanent_pos_and_connected :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H3 := by
  intro v k hk A hA hmin
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_of_regular hk hA
  have hA_le : ∀ i j, A i j ≤ 1 := hA.1
  have hA_row : ∀ i, ∑ j, A i j = k := hA.2.1
  have hA_col : ∀ j, ∑ i, A i j = k := hA.2.2
  have hpos : 0 < A.permanent := by
    rw [permanent_eq_card_perms hA_le]
    exact Finset.card_pos.mpr ⟨σ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁⟩⟩
  refine ⟨hpos, ?_⟩
  intro hk2 S hSne hSuniv
  by_contra hnocross
  push Not at hnocross
  let J₁ : Finset (Fin v) := univ.filter fun j : Fin v => ∀ i : Fin v, A i j = 1 → i ∈ S
  have hJ₁_in : ∀ j ∈ J₁, ∀ i : Fin v, A i j = 1 → i ∈ S :=
    fun j hj => (Finset.mem_filter.mp hj).2
  have hJ₁_out : ∀ j ∉ J₁, ∀ i : Fin v, A i j = 1 → i ∉ S := by
    intro j hj i hi hiS
    have hnot : ¬ (∀ b : Fin v, A b j = 1 → b ∈ S) := by
      intro hall
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    push Not at hnot
    obtain ⟨b, hb1, hbS⟩ := hnot
    exact hbS (hnocross j i b hi hb1 hiS)
  have hJ₁_card : J₁.card = S.card := by
    have hsum1 : ∑ i ∈ S, ∑ j : Fin v, A i j = S.card * k := by
      calc ∑ i ∈ S, ∑ j : Fin v, A i j
          = ∑ _i ∈ S, k := Finset.sum_congr rfl fun i _ => hA_row i
        _ = S.card * k := by rw [Finset.sum_const, smul_eq_mul]
    have hsum2 : ∑ i ∈ S, ∑ j : Fin v, A i j = J₁.card * k := by
      have hcolS : ∀ j : Fin v, (∑ i ∈ S, A i j) = if j ∈ J₁ then k else 0 := by
        intro j
        split_ifs with hj
        · rw [← hA_col j]
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hiS => ?_
          have hne1 : A i j ≠ 1 := fun h1 => hiS (hJ₁_in j hj i h1)
          have hle := hA_le i j
          omega
        · refine Finset.sum_eq_zero fun i hiS => ?_
          have hne1 : A i j ≠ 1 := fun h1 => hJ₁_out j hj i h1 hiS
          have hle := hA_le i j
          omega
      calc ∑ i ∈ S, ∑ j : Fin v, A i j
          = ∑ j : Fin v, ∑ i ∈ S, A i j := Finset.sum_comm
        _ = ∑ j : Fin v, (if j ∈ J₁ then k else 0) := Finset.sum_congr rfl fun j _ => hcolS j
        _ = ∑ _j ∈ J₁, k := by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = J₁.card * k := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (hsum2.symm.trans hsum1)
  have hJ₁_ne : J₁.Nonempty := Finset.card_pos.mp (hJ₁_card ▸ hSne.card_pos)
  obtain ⟨j₁, hj₁⟩ := hJ₁_ne
  have hJ₁_ne_univ : J₁ ≠ univ := by
    intro hEq
    apply hSuniv
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
    rw [← hJ₁_card, hEq]
  have hJ₂_ne : (univ \ J₁).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hJ₁_ne_univ (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (Finset.card_le_card hsub))
  obtain ⟨j₂, hj₂'⟩ := hJ₂_ne
  have hj₂ : j₂ ∉ J₁ := (Finset.mem_sdiff.mp hj₂').2
  have hj₁₂ : j₁ ≠ j₂ := fun h => hj₂ (h ▸ hj₁)
  let A' : Matrix (Fin v) (Fin v) ℕ := Matrix.of fun i j => if i = σ₁ j then 0 else A i j
  have hA'_reg : A' ∈ regular v (k - 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      dsimp [A']
      split_ifs
      · exact Nat.zero_le 1
      · exact hA_le i j
    · intro i
      have h1 := Finset.add_sum_erase (univ : Finset (Fin v)) (fun j => A' i j) (Finset.mem_univ (σ₁.symm i))
      have h2 := Finset.add_sum_erase (univ : Finset (Fin v)) (fun j => A i j) (Finset.mem_univ (σ₁.symm i))
      have h3 : A' i (σ₁.symm i) = 0 := by simp [A']
      have h4 : A i (σ₁.symm i) = 1 := by simpa using hσ₁ (σ₁.symm i)
      have h5 : ∑ j ∈ univ.erase (σ₁.symm i), A' i j = ∑ j ∈ univ.erase (σ₁.symm i), A i j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ σ₁ j := by
          intro heq
          have hj' : j = σ₁.symm i := by
            rw [heq, Equiv.symm_apply_apply]
          exact (Finset.mem_erase.mp hj).1 hj'
        simp [A', hne]
      have hrow := hA_row i
      omega
    · intro j
      have h1 := Finset.add_sum_erase (univ : Finset (Fin v)) (fun i => A' i j) (Finset.mem_univ (σ₁ j))
      have h2 := Finset.add_sum_erase (univ : Finset (Fin v)) (fun i => A i j) (Finset.mem_univ (σ₁ j))
      have h3 : A' (σ₁ j) j = 0 := by simp [A']
      have h4 : A (σ₁ j) j = 1 := hσ₁ j
      have h5 : ∑ i ∈ univ.erase (σ₁ j), A' i j = ∑ i ∈ univ.erase (σ₁ j), A i j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [A', (Finset.mem_erase.mp hi).1]
      have hcol := hA_col j
      omega
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_of_regular (by omega : 1 ≤ k - 1) hA'_reg
  have hσ₂_A : ∀ j : Fin v, A (σ₂ j) j = 1 := by
    intro j
    have h := hσ₂ j
    dsimp [A'] at h
    split_ifs at h with hEq
    exact h
  have hσ₂_ne : ∀ j : Fin v, σ₂ j ≠ σ₁ j := by
    intro j hEq
    have h := hσ₂ j
    dsimp [A'] at h
    rw [if_pos hEq] at h
    exact absurd h (by decide)
  let a₁ : Fin v := σ₁ j₁
  let a₂ : Fin v := σ₂ j₂
  have ha₁_A : A a₁ j₁ = 1 := hσ₁ j₁
  have ha₂_A : A a₂ j₂ = 1 := hσ₂_A j₂
  have ha₁_S : a₁ ∈ S := hJ₁_in j₁ hj₁ a₁ ha₁_A
  have ha₂_S : a₂ ∉ S := hJ₁_out j₂ hj₂ a₂ ha₂_A
  have ha₁₂ : a₁ ≠ a₂ := fun h => ha₂_S (h ▸ ha₁_S)
  have ha₁_j₂ : A a₁ j₂ = 0 := by
    have hne1 : A a₁ j₂ ≠ 1 := fun h1 => hJ₁_out j₂ hj₂ a₁ h1 ha₁_S
    have hle := hA_le a₁ j₂
    omega
  have ha₂_j₁ : A a₂ j₁ = 0 := by
    have hne1 : A a₂ j₁ ≠ 1 := fun h1 => ha₂_S (hJ₁_in j₁ hj₁ a₂ h1)
    have hle := hA_le a₂ j₁
    omega
  let B : Matrix (Fin v) (Fin v) ℕ := Matrix.of fun i j =>
    if (i = a₁ ∧ j = j₁) ∨ (i = a₂ ∧ j = j₂) then 0
    else if (i = a₁ ∧ j = j₂) ∨ (i = a₂ ∧ j = j₁) then 1
    else A i j
  have hB_le : ∀ i j : Fin v, B i j ≤ 1 := by
    intro i j
    dsimp [B]
    split_ifs
    · exact Nat.zero_le 1
    · exact le_rfl
    · exact hA_le i j
  have hB_reg : B ∈ regular v k := by
    refine ⟨hB_le, ?_, ?_⟩
    · intro i
      by_cases hi1 : i = a₁
      · subst hi1
        rw [← hA_row a₁]
        refine sum_swap_two univ (Finset.mem_univ j₁) (Finset.mem_univ j₂) hj₁₂
          (fun j => A a₁ j) (fun j => B a₁ j) ha₁_A ha₁_j₂ ?_ ?_ ?_
        · simp [B]
        · simp [B, hj₁₂.symm, ha₁₂]
        · intro j _ h1 h2
          simp [B, h1, h2, ha₁₂]
      · by_cases hi2 : i = a₂
        · subst hi2
          rw [← hA_row a₂]
          refine sum_swap_two univ (Finset.mem_univ j₂) (Finset.mem_univ j₁) hj₁₂.symm
            (fun j => A a₂ j) (fun j => B a₂ j) ha₂_A ha₂_j₁ ?_ ?_ ?_
          · simp [B]
          · simp [B, hj₁₂, ha₁₂.symm]
          · intro j _ h1 h2
            simp [B, h1, h2, ha₁₂.symm]
        · rw [← hA_row i]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [B, hi1, hi2]
    · intro j
      by_cases hj1' : j = j₁
      · rw [hj1', ← hA_col j₁]
        refine sum_swap_two univ (Finset.mem_univ a₁) (Finset.mem_univ a₂) ha₁₂
          (fun i => A i j₁) (fun i => B i j₁) ha₁_A ha₂_j₁ ?_ ?_ ?_
        · simp [B]
        · simp [B, hj₁₂, ha₁₂.symm]
        · intro i _ h1 h2
          simp [B, h1, h2, hj₁₂]
      · by_cases hj2' : j = j₂
        · rw [hj2', ← hA_col j₂]
          refine sum_swap_two univ (Finset.mem_univ a₂) (Finset.mem_univ a₁) ha₁₂.symm
            (fun i => A i j₂) (fun i => B i j₂) ha₂_A ha₁_j₂ ?_ ?_ ?_
          · simp [B]
          · simp [B, hj₁₂.symm, ha₁₂]
          · intro i _ h1 h2
            simp [B, h1, h2, hj₁₂.symm]
        · rw [← hA_col j]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [B, hj1', hj2']
  let PA : Finset (Equiv.Perm (Fin v)) := univ.filter fun σ => ∀ j, A (σ j) j = 1
  let PB : Finset (Equiv.Perm (Fin v)) := univ.filter fun τ => ∀ j, B (τ j) j = 1
  let Φ : Equiv.Perm (Fin v) → Equiv.Perm (Fin v) :=
    fun τ => if τ j₁ = a₂ then τ * Equiv.swap j₁ j₂ else τ
  have hB_other : ∀ {j i : Fin v}, j ≠ j₁ → j ≠ j₂ → B i j = A i j := by
    intro j i h1 h2
    simp [B, h1, h2]
  have hΦ_maps : ∀ τ ∈ PB, Φ τ ∈ PA.erase σ₁ := by
    intro τ hτ
    have hτB : ∀ j, B (τ j) j = 1 := (Finset.mem_filter.mp hτ).2
    have hτ_J₁_other : ∀ j ∈ J₁, j ≠ j₁ → τ j ∈ S := by
      intro j hj hne
      have hne2 : j ≠ j₂ := fun h => hj₂ (h ▸ hj)
      have hA1 : A (τ j) j = 1 := by rw [← hB_other hne hne2]; exact hτB j
      exact hJ₁_in j hj (τ j) hA1
    have hτ_J₂_other : ∀ j ∉ J₁, j ≠ j₂ → τ j ∉ S := by
      intro j hj hne
      have hne1 : j ≠ j₁ := fun h => hj (h ▸ hj₁)
      have hA1 : A (τ j) j = 1 := by rw [← hB_other hne1 hne]; exact hτB j
      exact hJ₁_out j hj (τ j) hA1
    by_cases hcase : τ j₁ = a₂
    · have hτj₂_S : τ j₂ ∈ S := by
        by_contra hnotS
        have hsub : S ⊆ (J₁.erase j₁).image τ := by
          intro x hxS
          let j := τ.symm x
          have hxj : τ j = x := τ.apply_symm_apply x
          have hj_in : j ∈ J₁ := by
            by_contra hj_out
            by_cases hjj₂ : j = j₂
            · exact hnotS (hjj₂ ▸ hxj ▸ hxS)
            · exact hτ_J₂_other j hj_out hjj₂ (hxj ▸ hxS)
          have hj_ne1 : j ≠ j₁ := by
            intro hEq
            have hx_a₂ : x = a₂ := by rw [← hxj, hEq, hcase]
            exact ha₂_S (hx_a₂ ▸ hxS)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne1, hj_in⟩, hxj⟩
        have hle : S.card ≤ (J₁.erase j₁).card := by
          calc S.card ≤ ((J₁.erase j₁).image τ).card := Finset.card_le_card hsub
            _ ≤ (J₁.erase j₁).card := Finset.card_image_le
        have hlt : (J₁.erase j₁).card < J₁.card := Finset.card_erase_lt_of_mem hj₁
        omega
      have hτj₂_eq : τ j₂ = a₁ := by
        by_contra hne
        have hB1 : B (τ j₂) j₂ = 1 := hτB j₂
        have hA1 : A (τ j₂) j₂ = 1 := by
          have hne2 : τ j₂ ≠ a₂ := fun h => ha₂_S (h ▸ hτj₂_S)
          dsimp [B] at hB1
          simp [hne, hne2, hj₁₂.symm] at hB1
          exact hB1
        exact hJ₁_out j₂ hj₂ (τ j₂) hA1 hτj₂_S
      have hΦ_eq : Φ τ = τ * Equiv.swap j₁ j₂ := if_pos hcase
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro hEq
        have h2 := congrArg (fun σ : Equiv.Perm (Fin v) => σ j₂) hEq
        rw [hΦ_eq] at h2
        simp [Equiv.swap_apply_right, hcase] at h2
        exact hσ₂_ne j₂ h2
      · intro j
        rw [hΦ_eq]
        by_cases h1 : j = j₁
        · subst h1
          simp [Equiv.swap_apply_left, hτj₂_eq, ha₁_A]
        · by_cases h2 : j = j₂
          · subst h2
            simp [Equiv.swap_apply_right, hcase, ha₂_A]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
            rw [← hB_other h1 h2]
            exact hτB j
    · have hτj₁_ne_a₁ : τ j₁ ≠ a₁ := by
        intro hEq
        have hB1 := hτB j₁
        rw [hEq] at hB1
        simp [B] at hB1
      have hτj₁_A : A (τ j₁) j₁ = 1 := by
        have hB1 := hτB j₁
        dsimp [B] at hB1
        simp [hcase, hτj₁_ne_a₁, hj₁₂] at hB1
        exact hB1
      have hτj₁_S : τ j₁ ∈ S := hJ₁_in j₁ hj₁ (τ j₁) hτj₁_A
      have himg_sub : J₁.image τ ⊆ S := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        by_cases h1 : j = j₁
        · exact h1 ▸ hτj₁_S
        · exact hτ_J₁_other j hj h1
      have himg_eq : J₁.image τ = S := by
        apply Finset.eq_of_subset_of_card_le himg_sub
        rw [Finset.card_image_of_injective _ τ.injective, hJ₁_card]
      have hτj₂_notS : τ j₂ ∉ S := by
        intro hS
        rw [← himg_eq] at hS
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hS
        exact hj₂ ((τ.injective hEq) ▸ hj)
      have hτj₂_ne_a₁ : τ j₂ ≠ a₁ := fun h => hτj₂_notS (h ▸ ha₁_S)
      have hτj₂_ne_a₂ : τ j₂ ≠ a₂ := by
        intro hEq
        have hB1 := hτB j₂
        rw [hEq] at hB1
        simp [B] at hB1
      have hτj₂_A : A (τ j₂) j₂ = 1 := by
        have hB1 := hτB j₂
        dsimp [B] at hB1
        simp [hτj₂_ne_a₁, hτj₂_ne_a₂, hj₁₂.symm] at hB1
        exact hB1
      have hΦ_eq : Φ τ = τ := if_neg hcase
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · intro hEq
        have h1 := congrArg (fun σ : Equiv.Perm (Fin v) => σ j₁) hEq
        rw [hΦ_eq] at h1
        exact hτj₁_ne_a₁ h1
      · intro j
        rw [hΦ_eq]
        by_cases h1 : j = j₁
        · exact h1 ▸ hτj₁_A
        · by_cases h2 : j = j₂
          · exact h2 ▸ hτj₂_A
          · rw [← hB_other h1 h2]
            exact hτB j
  have hΦ_j₁_iff : ∀ τ ∈ PB, (Φ τ) j₁ = a₁ ↔ τ j₁ = a₂ := by
    intro τ hτ
    have hτB : ∀ j, B (τ j) j = 1 := (Finset.mem_filter.mp hτ).2
    by_cases hcase : τ j₁ = a₂
    · constructor
      · intro _; exact hcase
      · intro _
        have hmem := hΦ_maps τ hτ
        have hΦ_eq : Φ τ = τ * Equiv.swap j₁ j₂ := if_pos hcase
        have hτj₂_S : τ j₂ ∈ S := by
          have hA1 : A ((Φ τ) j₁) j₁ = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2 j₁
          rw [hΦ_eq] at hA1
          simp [Equiv.swap_apply_left] at hA1
          exact hJ₁_in j₁ hj₁ (τ j₂) hA1
        have hτj₂_eq : τ j₂ = a₁ := by
          by_contra hne
          have hB1 := hτB j₂
          have hne2 : τ j₂ ≠ a₂ := fun h => ha₂_S (h ▸ hτj₂_S)
          dsimp [B] at hB1
          simp [hne, hne2, hj₁₂.symm] at hB1
          exact hJ₁_out j₂ hj₂ (τ j₂) hB1 hτj₂_S
        rw [hΦ_eq]
        simp [Equiv.swap_apply_left, hτj₂_eq]
    · constructor
      · intro hEq
        dsimp [Φ] at hEq
        rw [if_neg hcase] at hEq
        have hB1 := hτB j₁
        rw [hEq] at hB1
        simp [B] at hB1
      · intro h; exact absurd h hcase
  have hΦ_inj : Set.InjOn Φ (PB : Set (Equiv.Perm (Fin v))) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hEq
    have hiff : τ₁ j₁ = a₂ ↔ τ₂ j₁ = a₂ := by
      rw [← hΦ_j₁_iff τ₁ hτ₁, ← hΦ_j₁_iff τ₂ hτ₂, hEq]
    by_cases h1 : τ₁ j₁ = a₂
    · have h2 : τ₂ j₁ = a₂ := hiff.mp h1
      dsimp [Φ] at hEq
      rw [if_pos h1, if_pos h2] at hEq
      exact mul_right_cancel hEq
    · have h2 : τ₂ j₁ ≠ a₂ := fun hc => h1 (hiff.mpr hc)
      dsimp [Φ] at hEq
      rw [if_neg h1, if_neg h2] at hEq
      exact hEq
  have hPB_le : PB.card ≤ (PA.erase σ₁).card :=
    Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  have hσ₁_PA : σ₁ ∈ PA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁⟩
  have hlt : B.permanent < A.permanent := by
    rw [permanent_eq_card_perms hB_le, permanent_eq_card_perms hA_le]
    exact lt_of_le_of_lt hPB_le (Finset.card_erase_lt_of_mem hσ₁_PA)
  have hle_min : minPermanent v k ≤ B.permanent :=
    Nat.sInf_le ⟨B, hB_reg, rfl⟩
  omega

end OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H3

theorem OMA.solution :
    OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H3 :=
  OMA.Proof_minc_normalized_minimum_permanent_monotonicity_R1_H3.min_permanent_pos_and_connected
