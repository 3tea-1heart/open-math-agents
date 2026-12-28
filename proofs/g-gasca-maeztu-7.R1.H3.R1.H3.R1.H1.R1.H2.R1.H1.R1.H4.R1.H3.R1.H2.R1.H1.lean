import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1


private def shiftedSums (d : ℕ) : List ℕ :=
  let ps := ((List.range 26).filter fun a => 1 ≤ a && d % a == 0 && d / a ≤ 25).map
    fun a => a + d / a
  (ps.map (fun s => 50 + s) ++ ps.map (fun s => 50 - s)).dedup

private theorem no_six_aux :
    ∀ q ∈ List.range 26, ∀ r ∈ List.range 25,
      1 ≤ 25 * q + r →
        ∀ u₀ ∈ shiftedSums (25 * q + r),
          ((shiftedSums (25 * q + r)).filter fun u => decide (u₀ ≤ u ∧ u ≤ u₀ + 25)).length < 6 := by
  decide

private theorem no_six_in_window (d : ℕ) (hd_le : d < 626) (hd_pos : 1 ≤ d) :
    ∀ u₀ ∈ shiftedSums d,
      ((shiftedSums d).filter fun u => decide (u₀ ≤ u ∧ u ≤ u₀ + 25)).length < 6 := by
  have hq : d / 25 ∈ List.range 26 := List.mem_range.mpr (by omega)
  have hr : d % 25 ∈ List.range 25 := List.mem_range.mpr (by omega)
  have hdiv : 25 * (d / 25) + d % 25 = d := Nat.div_add_mod d 25
  simpa [hdiv] using no_six_aux (d / 25) hq (d % 25) hr (by omega)

private theorem mem_shiftedSums_pos {d a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 25)
    (hb2 : b ≤ 25) (hab : a * b = d) :
    50 + (a + b) ∈ shiftedSums d := by
  unfold shiftedSums
  rw [List.mem_dedup, List.mem_append]
  left
  rw [List.mem_map]
  refine ⟨a + b, ?_, rfl⟩
  rw [List.mem_map]
  refine ⟨a, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    have hmod : d % a = 0 := by rw [← hab]; exact Nat.mul_mod_right a b
    have hdiv : d / a = b := by rw [← hab]; exact Nat.mul_div_cancel_left b (by omega)
    simp [ha1, hmod, hdiv, hb2]
  · have hdiv : d / a = b := by rw [← hab]; exact Nat.mul_div_cancel_left b (by omega)
    rw [hdiv]

private theorem mem_shiftedSums_neg {d a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 25)
    (hb2 : b ≤ 25) (hab : a * b = d) :
    50 - (a + b) ∈ shiftedSums d := by
  unfold shiftedSums
  rw [List.mem_dedup, List.mem_append]
  right
  rw [List.mem_map]
  refine ⟨a + b, ?_, rfl⟩
  rw [List.mem_map]
  refine ⟨a, ?_, ?_⟩
  · rw [List.mem_filter, List.mem_range]
    refine ⟨by omega, ?_⟩
    have hmod : d % a = 0 := by rw [← hab]; exact Nat.mul_mod_right a b
    have hdiv : d / a = b := by rw [← hab]; exact Nat.mul_div_cancel_left b (by omega)
    simp [ha1, hmod, hdiv, hb2]
  · have hdiv : d / a = b := by rw [← hab]; exact Nat.mul_div_cancel_left b (by omega)
    rw [hdiv]

private theorem shifted_mem {d : ℕ} {a b : ℤ} (hd : 0 < d)
    (ha : -25 ≤ a ∧ a ≤ 25) (hb : -25 ≤ b ∧ b ≤ 25) (hab : a * b = (d : ℤ)) :
    (50 + a + b).toNat ∈ shiftedSums d ∧ ((50 + a + b).toNat : ℤ) = 50 + a + b := by
  have h50 : 0 ≤ 50 + a + b := by omega
  refine ⟨?_, Int.toNat_of_nonneg h50⟩
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hb_neg : b < 0 := by nlinarith
    have ha1 : 1 ≤ (-a).toNat := by omega
    have ha2 : (-a).toNat ≤ 25 := by omega
    have hb2 : (-b).toNat ≤ 25 := by omega
    have hmul : (-a).toNat * (-b).toNat = d := by
      have h1 : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      have h2 : ((-b).toNat : ℤ) = -b := Int.toNat_of_nonneg (by omega)
      zify
      rw [h1, h2]
      linarith
    have heq : (50 + a + b).toNat = 50 - ((-a).toNat + (-b).toNat) := by omega
    rw [heq]
    exact mem_shiftedSums_neg ha1 ha2 hb2 hmul
  · simp at hab; omega
  · have hb_pos : 0 < b := by nlinarith
    have ha1 : 1 ≤ a.toNat := by omega
    have ha2 : a.toNat ≤ 25 := by omega
    have hb2 : b.toNat ≤ 25 := by omega
    have hmul : a.toNat * b.toNat = d := by
      have h1 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have h2 : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      zify
      rw [h1, h2]
      exact hab
    have heq : (50 + a + b).toNat = 50 + (a.toNat + b.toNat) := by omega
    rw [heq]
    exact mem_shiftedSums_pos ha1 ha2 hb2 hmul

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro C hC L D hD h
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t₀, ht₀⟩ := hCne
  obtain ⟨i₀, j₀, k₀, ht₀_eq, hsum₀, hprod₀⟩ := h t₀ ht₀
  let Lz : ℤ := (j₀.val : ℤ) + (k₀.val : ℤ) - (i₀.val : ℤ)
  have hL : L = (Lz : ℚ) := by
    have : L = (j₀.val : ℚ) + (k₀.val : ℚ) - (i₀.val : ℚ) := by linarith
    rw [this]
    simp [Lz]
  let a₀ : ℤ := (i₀.val : ℤ) - (k₀.val : ℤ)
  let b₀ : ℤ := (i₀.val : ℤ) - (j₀.val : ℤ)
  have hD_eq : D = ((a₀ * b₀ : ℤ) : ℚ) := by
    rw [← hprod₀, hL]
    push_cast [Lz, a₀, b₀]
    ring
  have hDz_pos : 0 < a₀ * b₀ := by
    have : ((0 : ℤ) : ℚ) < ((a₀ * b₀ : ℤ) : ℚ) := by simpa [← hD_eq] using hD
    exact_mod_cast this
  have hDz_le : a₀ * b₀ ≤ 625 := by
    have hi0 : i₀.val < 26 := i₀.isLt
    have hj0 : j₀.val < 26 := j₀.isLt
    have hk0 : k₀.val < 26 := k₀.isLt
    have ha0 : -25 ≤ a₀ ∧ a₀ ≤ 25 := by omega
    have hb0 : -25 ≤ b₀ ∧ b₀ ≤ 25 := by omega
    nlinarith
  let d : ℕ := (a₀ * b₀).toNat
  have hd_eq : (d : ℤ) = a₀ * b₀ := Int.toNat_of_nonneg (by omega)
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d < 626 := by omega
  let I : Finset ℕ := (Finset.range 26).filter fun i => ((i : ℚ) ∈ C)
  have hCsub : C ⊆ I.image (fun i : ℕ => (i : ℚ)) := by
    intro t ht
    obtain ⟨i, _, _, rfl, _, _⟩ := h t ht
    rw [Finset.mem_image]
    refine ⟨i.val, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨i.isLt, ht⟩
  have hIcard : 6 ≤ I.card := by
    calc 6 = C.card := hC.symm
      _ ≤ (I.image (fun i : ℕ => (i : ℚ))).card := Finset.card_le_card hCsub
      _ ≤ I.card := Finset.card_image_le
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hIprop : ∀ i ∈ I,
      (50 + (i : ℤ) - Lz).toNat ∈ shiftedSums d ∧
        ((50 + (i : ℤ) - Lz).toNat : ℤ) = 50 + (i : ℤ) - Lz := by
    intro i hi
    have hiC : ((i : ℚ) ∈ C) := (Finset.mem_filter.mp hi).2
    obtain ⟨i', j, k, hi'_eq, hsum, hprod⟩ := h (i : ℚ) hiC
    have hii' : (i : ℤ) = (i'.val : ℤ) := by exact_mod_cast hi'_eq
    have hsumZ : (j.val : ℤ) + (k.val : ℤ) = (i : ℤ) + Lz := by
      have : ((j.val : ℤ) + (k.val : ℤ) : ℚ) = ((i : ℤ) + Lz : ℚ) := by
        push_cast; linarith [hL]
      exact_mod_cast this
    let a : ℤ := (i : ℤ) - (k.val : ℤ)
    let b : ℤ := (i : ℤ) - (j.val : ℤ)
    have hab : a * b = (d : ℤ) := by
      have h1 : (j.val : ℚ) - L = (a : ℚ) := by
        rw [hL]; push_cast [a]; linarith [show ((j.val : ℤ) + (k.val : ℤ) : ℚ) = ((i : ℤ) + Lz : ℚ) by exact_mod_cast hsumZ]
      have h2 : (k.val : ℚ) - L = (b : ℚ) := by
        rw [hL]; push_cast [b]; linarith [show ((j.val : ℤ) + (k.val : ℤ) : ℚ) = ((i : ℤ) + Lz : ℚ) by exact_mod_cast hsumZ]
      have h3 : ((a * b : ℤ) : ℚ) = ((d : ℤ) : ℚ) := by
        push_cast
        rw [← h1, ← h2, hprod, hD_eq]
        exact_mod_cast hd_eq.symm
      exact_mod_cast h3
    have hi26 : i < 26 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj26 : j.val < 26 := j.isLt
    have hk26 : k.val < 26 := k.isLt
    have hsum_ab : 50 + a + b = 50 + (i : ℤ) - Lz := by omega
    have hsm := shifted_mem (by omega : 0 < d) (by omega) (by omega) hab
    simpa [hsum_ab] using hsm
  let m := I.min' hIne
  have hm_mem : m ∈ I := Finset.min'_mem I hIne
  let u₀ : ℕ := (50 + (m : ℤ) - Lz).toNat
  have hu₀_mem : u₀ ∈ shiftedSums d := (hIprop m hm_mem).1
  have hu₀_eq : (u₀ : ℤ) = 50 + (m : ℤ) - Lz := (hIprop m hm_mem).2
  let f : ℕ → ℕ := fun i => (50 + (i : ℤ) - Lz).toNat
  have hf_inj : Set.InjOn f (I : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (hIprop i₁ hi₁).2
    have h2 := (hIprop i₂ hi₂).2
    have : ((f i₁ : ℕ) : ℤ) = ((f i₂ : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) heq
    dsimp [f] at this
    omega
  let W : List ℕ := (shiftedSums d).filter fun u => decide (u₀ ≤ u ∧ u ≤ u₀ + 25)
  have hsub : I.image f ⊆ W.toFinset := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨i, hi, rfl⟩ := hu
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨(hIprop i hi).1, ?_⟩
    have hm_le : m ≤ i := Finset.min'_le I i hi
    have hi_lt : i < 26 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hfi : ((f i : ℕ) : ℤ) = 50 + (i : ℤ) - Lz := (hIprop i hi).2
    simp only [decide_eq_true_eq]
    omega
  have hWcard : 6 ≤ W.length := by
    calc 6 ≤ I.card := hIcard
      _ = (I.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ W.toFinset.card := Finset.card_le_card hsub
      _ ≤ W.length := List.toFinset_card_le W
  have hlt : W.length < 6 :=
    no_six_in_window d hd_le hd_pos u₀ hu₀_mem
  omega

