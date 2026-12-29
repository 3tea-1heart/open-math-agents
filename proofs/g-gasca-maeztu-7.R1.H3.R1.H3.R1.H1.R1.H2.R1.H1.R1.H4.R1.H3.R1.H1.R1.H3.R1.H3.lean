import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Step g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H3.R1
-- Credit: @asher-lanzone

private def divCount (L G : ℕ) : ℕ :=
  (List.range L).countP fun b0 =>
    let b := b0 + 1
    G % b == 0 && G / b ≤ 23 - L

private lemma finite_divCount_bound :
    ((List.range 11).all fun L0 =>
      let L := L0 + 1
      (List.range (L * (23 - L))).all fun G0 =>
        decide (divCount L (G0 + 1) ≤ 5)) = true := by
  decide

private lemma divCount_le_five {L G : ℕ} (hL1 : 1 ≤ L) (hL2 : L ≤ 11)
    (hG1 : 1 ≤ G) (hG2 : G ≤ L * (23 - L)) :
    divCount L G ≤ 5 := by
  have h1 := List.all_eq_true.mp finite_divCount_bound (L - 1) (List.mem_range.mpr (by omega))
  dsimp only at h1
  rw [show L - 1 + 1 = L by omega] at h1
  have h2 := List.all_eq_true.mp h1 (G - 1) (List.mem_range.mpr (by omega))
  rw [show G - 1 + 1 = G by omega] at h2
  exact of_decide_eq_true h2

private lemma exists_two_leftover {L G : ℚ} {w : Fin 7 → ℚ} {T : Fin 6 → ℚ} (j : Fin 6)
    (hT : Function.Injective T)
    (hmem : ∀ k : Fin 6, (∃ i : Fin 7, w i = T k) ↔ k ≠ j)
    (hsum : (∑ i : Fin 7, w i) = (∑ k : Fin 6, T k) + L)
    (hsq : (∑ i : Fin 7, w i ^ 2) = (∑ k : Fin 6, T k ^ 2) + L ^ 2 + 2 * G) :
    ∃ i₁ i₂ : Fin 7,
      w i₁ + w i₂ = T j + L ∧
      (T j - w i₁) * (w i₂ - T j) = G := by
  classical
  have hpick : ∀ k : Fin 6, k ≠ j → ∃ i : Fin 7, w i = T k := fun k hk => (hmem k).mpr hk
  let φ : {k : Fin 6 // k ≠ j} → Fin 7 := fun k => Classical.choose (hpick k.1 k.2)
  have hφ : ∀ k : {k : Fin 6 // k ≠ j}, w (φ k) = T k.1 := fun k =>
    Classical.choose_spec (hpick k.1 k.2)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    apply hT
    rw [← hφ a, ← hφ b, hab]
  let S : Finset (Fin 7) := Finset.univ.image φ
  have hScard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
    have hcard : Fintype.card {k : Fin 6 // k ≠ j} = Fintype.card (Fin 6) - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [hcard]
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  obtain ⟨i₁, i₂, hne, hpair⟩ := Finset.card_eq_two.mp hcompl_card
  have hsumS : (∑ i ∈ S, w i) = ∑ k ∈ Finset.univ.erase j, T k := by
    rw [Finset.sum_image (fun a _ b _ hab => hφ_inj hab)]
    trans (∑ k : {k : Fin 6 // k ≠ j}, T k.1)
    · exact Finset.sum_congr rfl (fun k _ => hφ k)
    · rw [← Finset.sum_attach (Finset.univ.erase j) T]
      refine Finset.sum_bij (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro b _
        exact ⟨⟨b.1, (Finset.mem_erase.mp b.2).1⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have hsqS : (∑ i ∈ S, w i ^ 2) = ∑ k ∈ Finset.univ.erase j, T k ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab => hφ_inj hab)]
    trans (∑ k : {k : Fin 6 // k ≠ j}, T k.1 ^ 2)
    · exact Finset.sum_congr rfl (fun k _ => by rw [hφ k])
    · rw [← Finset.sum_attach (Finset.univ.erase j) (fun k => T k ^ 2)]
      refine Finset.sum_bij (fun k _ => ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ h
        exact Subtype.ext (Subtype.mk.inj h)
      · intro b _
        exact ⟨⟨b.1, (Finset.mem_erase.mp b.2).1⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have hsplit1 : (∑ i : Fin 7, w i) = (∑ i ∈ S, w i) + w i₁ + w i₂ := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hpair, Finset.sum_pair hne]
    ring
  have hsplit2 : (∑ i : Fin 7, w i ^ 2) = (∑ i ∈ S, w i ^ 2) + w i₁ ^ 2 + w i₂ ^ 2 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hpair, Finset.sum_pair hne]
    ring
  have hT1 : (∑ k : Fin 6, T k) = (∑ k ∈ Finset.univ.erase j, T k) + T j := by
    rw [add_comm, Finset.add_sum_erase _ T (Finset.mem_univ j)]
  have hT2 : (∑ k : Fin 6, T k ^ 2) = (∑ k ∈ Finset.univ.erase j, T k ^ 2) + T j ^ 2 := by
    rw [add_comm, Finset.add_sum_erase _ (fun k => T k ^ 2) (Finset.mem_univ j)]
  have hu1 : w i₁ + w i₂ = T j + L := by
    linarith [hsum, hsplit1, hsumS, hT1]
  have hu2 : w i₁ ^ 2 + w i₂ ^ 2 = T j ^ 2 + L ^ 2 + 2 * G := by
    linarith [hsq, hsplit2, hsqS, hT2]
  have hprod : (T j - w i₁) * (w i₂ - T j) = G := by
    linear_combination (T j - (w i₁ + w i₂ + T j + L) / 2) * hu1 + (1 / 2 : ℚ) * hu2
  exact ⟨i₁, i₂, hu1, hprod⟩

private lemma six_divisors_impossible {L G : ℕ} (hL1 : 1 ≤ L) (hL2 : L ≤ 11) (hG1 : 1 ≤ G)
    (f : Fin 6 → ℕ) (hf_inj : Function.Injective f)
    (hf_pos : ∀ j, 1 ≤ f j) (hf_le : ∀ j, f j ≤ L)
    (hf_dvd : ∀ j, G % f j = 0) (hf_quo : ∀ j, G / f j ≤ 23 - L) : False := by
  have hG2 : G ≤ L * (23 - L) := by
    have hmul : f 0 * (G / f 0) = G := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (hf_dvd 0))
    calc
      G = f 0 * (G / f 0) := hmul.symm
      _ ≤ L * (23 - L) := Nat.mul_le_mul (hf_le 0) (hf_quo 0)
  have hsub : (Finset.univ.image (fun j : Fin 6 => f j - 1)) ⊆
      (Finset.range L).filter (fun b0 => (G % (b0 + 1) == 0 && G / (b0 + 1) ≤ 23 - L) = true) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hpos := hf_pos j
    have hle := hf_le j
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [show f j - 1 + 1 = f j by omega]
    simp [hf_dvd j, hf_quo j]
  have hinj' : Function.Injective (fun j : Fin 6 => f j - 1) := by
    intro a b hab
    dsimp only at hab
    apply hf_inj
    have ha := hf_pos a
    have hb := hf_pos b
    omega
  have hcard6 : 6 ≤ ((Finset.range L).filter
      (fun b0 => (G % (b0 + 1) == 0 && G / (b0 + 1) ≤ 23 - L) = true)).card := by
    calc
      6 = (Finset.univ.image (fun j : Fin 6 => f j - 1)).card := by
        rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
  have hcount_eq : ((Finset.range L).filter
      (fun b0 => (G % (b0 + 1) == 0 && G / (b0 + 1) ≤ 23 - L) = true)).card = divCount L G := by
    unfold divCount
    rw [List.countP_eq_length_filter]
    have hndf : ((List.range L).filter
        (fun b0 => G % (b0 + 1) == 0 && G / (b0 + 1) ≤ 23 - L)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hndf]
    congr 1
    ext x
    simp
  have hle5 : divCount L G ≤ 5 := divCount_le_five hL1 hL2 hG1 hG2
  omega

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
  classical
  intro w T L G hT hG hmem hsums d a hd hfin
  let z : Fin 6 → Fin 7 → Fin 24 := fun j i => Classical.choose (hfin j i)
  have hz : ∀ j i, d * w j i + a = ((z j i).val : ℚ) := fun j i =>
    Classical.choose_spec (hfin j i)
  have ht_ex : ∀ k : Fin 6, ∃ t : Fin 24, d * T k + a = (t.val : ℚ) := by
    intro k
    let j₀ : Fin 6 := if k = 0 then 1 else 0
    have hkj : k ≠ j₀ := by
      dsimp [j₀]
      split_ifs with hk
      · subst hk; decide
      · exact hk
    obtain ⟨i₀, hi₀⟩ := (hmem j₀ k).mpr hkj
    exact ⟨z j₀ i₀, by rw [← hi₀, hz j₀ i₀]⟩
  let t : Fin 6 → Fin 24 := fun k => Classical.choose (ht_ex k)
  have ht : ∀ k : Fin 6, d * T k + a = ((t k).val : ℚ) := fun k =>
    Classical.choose_spec (ht_ex k)
  have ht_inj : Function.Injective t := by
    intro k₁ k₂ htk
    apply hT
    have hq : d * T k₁ + a = d * T k₂ + a := by rw [ht k₁, ht k₂, htk]
    have hmul : d * (T k₁ - T k₂) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | hsub
    · exact absurd rfl hd
    · linarith
  have hpair : ∀ j : Fin 6, ∃ u v : Fin 24,
      (u.val : ℚ) + (v.val : ℚ) = ((t j).val : ℚ) + (d * L + a) ∧
      (((t j).val : ℚ) - (u.val : ℚ)) * ((v.val : ℚ) - ((t j).val : ℚ)) = d ^ 2 * G := by
    intro j
    obtain ⟨i₁, i₂, hu1, hu2⟩ := exists_two_leftover j hT (hmem j) (hsums j).1 (hsums j).2
    refine ⟨z j i₁, z j i₂, ?_, ?_⟩
    · have h1 := hz j i₁
      have h2 := hz j i₂
      have h3 := ht j
      linear_combination d * hu1 - h1 - h2 + h3
    · have h1 := hz j i₁
      have h2 := hz j i₂
      have h3 := ht j
      calc
        (((t j).val : ℚ) - (z j i₁).val) * ((z j i₂).val - (t j).val)
            = ((d * T j + a) - (d * w j i₁ + a)) * ((d * w j i₂ + a) - (d * T j + a)) := by
              rw [← h1, ← h2, ← h3]
        _ = d ^ 2 * ((T j - w j i₁) * (w j i₂ - T j)) := by ring
        _ = d ^ 2 * G := by rw [hu2]
  have hdG_pos : (0 : ℚ) < d ^ 2 * G := mul_pos (sq_pos_of_ne_zero hd) hG
  obtain ⟨u₀, v₀, h0sum, h0prod⟩ := hpair 0
  let Lz : ℤ := (u₀.val : ℤ) + (v₀.val : ℤ) - ((t 0).val : ℤ)
  let Gz : ℤ := (((t 0).val : ℤ) - (u₀.val : ℤ)) * ((v₀.val : ℤ) - ((t 0).val : ℤ))
  have hLz : (Lz : ℚ) = d * L + a := by
    dsimp [Lz]; push_cast; linarith
  have hGz : (Gz : ℚ) = d ^ 2 * G := by
    dsimp [Gz]; push_cast; exact h0prod
  have hGz_pos : (0 : ℤ) < Gz := by
    have : ((0 : ℤ) : ℚ) < (Gz : ℚ) := by simpa [hGz] using hdG_pos
    exact_mod_cast this
  have hrow_int : ∀ j : Fin 6, ∃ m M : ℕ,
      m < (t j).val ∧ (t j).val < M ∧ M < 24 ∧
      (m : ℤ) + (M : ℤ) = ((t j).val : ℤ) + Lz ∧
      (((t j).val : ℤ) - (m : ℤ)) * ((M : ℤ) - ((t j).val : ℤ)) = Gz := by
    intro j
    obtain ⟨u, v, hjsum, hjprod⟩ := hpair j
    have hsum_z : (u.val : ℤ) + (v.val : ℤ) = ((t j).val : ℤ) + Lz := by
      have : ((u.val : ℤ) + (v.val : ℤ) : ℚ) = (((t j).val : ℤ) + Lz : ℚ) := by
        push_cast; linarith [hjsum, hLz]
      exact_mod_cast this
    have hprod_z : (((t j).val : ℤ) - (u.val : ℤ)) * ((v.val : ℤ) - ((t j).val : ℤ)) = Gz := by
      have : ((((t j).val : ℤ) - (u.val : ℤ)) * ((v.val : ℤ) - ((t j).val : ℤ)) : ℚ) = (Gz : ℚ) := by
        push_cast; linarith [hjprod, hGz]
      exact_mod_cast this
    by_cases huv : u.val ≤ v.val
    · refine ⟨u.val, v.val, ?_, ?_, v.isLt, hsum_z, hprod_z⟩
      · by_contra hge
        have h1 : (t j).val ≤ u.val := by omega
        have h2 : (t j).val ≤ v.val := by omega
        have : (((t j).val : ℤ) - (u.val : ℤ)) * ((v.val : ℤ) - ((t j).val : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      · by_contra hge
        have h1 : v.val ≤ (t j).val := by omega
        have h2 : u.val ≤ (t j).val := by omega
        have : (((t j).val : ℤ) - (u.val : ℤ)) * ((v.val : ℤ) - ((t j).val : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
    · refine ⟨v.val, u.val, ?_, ?_, u.isLt, by omega, by nlinarith⟩
      · by_contra hge
        have h1 : (t j).val ≤ v.val := by omega
        have h2 : (t j).val ≤ u.val := by omega
        have : (((t j).val : ℤ) - (u.val : ℤ)) * ((v.val : ℤ) - ((t j).val : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      · by_contra hge
        have h1 : u.val ≤ (t j).val := by omega
        have h2 : v.val ≤ (t j).val := by omega
        have : (((t j).val : ℤ) - (u.val : ℤ)) * ((v.val : ℤ) - ((t j).val : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
  obtain ⟨m₀, M₀, hm₀, hM₀, hM₀lt, h0sum_i, h0prod_i⟩ := hrow_int 0
  have hLz_lo : (1 : ℤ) ≤ Lz := by omega
  have hLz_hi : Lz ≤ 22 := by omega
  let Ln : ℕ := Lz.toNat
  let Gn : ℕ := Gz.toNat
  have hLn_eq : (Ln : ℤ) = Lz := Int.toNat_of_nonneg (by omega)
  have hGn_eq : (Gn : ℤ) = Gz := Int.toNat_of_nonneg (by omega)
  let mF : Fin 6 → ℕ := fun j => Classical.choose (hrow_int j)
  let MF : Fin 6 → ℕ := fun j => Classical.choose (Classical.choose_spec (hrow_int j))
  have hmM : ∀ j : Fin 6, mF j < (t j).val ∧ (t j).val < MF j ∧ MF j < 24 ∧
      (mF j : ℤ) + (MF j : ℤ) = ((t j).val : ℤ) + Lz ∧
      (((t j).val : ℤ) - (mF j : ℤ)) * ((MF j : ℤ) - ((t j).val : ℤ)) = Gz :=
    fun j => Classical.choose_spec (Classical.choose_spec (hrow_int j))
  let aF : Fin 6 → ℕ := fun j => (t j).val - mF j
  let bF : Fin 6 → ℕ := fun j => MF j - (t j).val
  have hab_mul : ∀ j : Fin 6, aF j * bF j = Gn := by
    intro j
    obtain ⟨hm, hM, _, _, hprod⟩ := hmM j
    have : ((aF j : ℕ) : ℤ) * ((bF j : ℕ) : ℤ) = (Gn : ℤ) := by
      dsimp [aF, bF]
      rw [Nat.cast_sub (Nat.le_of_lt hm), Nat.cast_sub (Nat.le_of_lt hM), hGn_eq]
      exact hprod
    exact_mod_cast this
  have hab_t : ∀ j : Fin 6, ((t j).val : ℤ) + (bF j : ℤ) = (Ln : ℤ) + (aF j : ℤ) := by
    intro j
    obtain ⟨hm, hM, _, hsum_i, _⟩ := hmM j
    dsimp [aF, bF]
    omega
  have ha_pos : ∀ j : Fin 6, 1 ≤ aF j := fun j => by have := (hmM j).1; dsimp [aF]; omega
  have hb_pos : ∀ j : Fin 6, 1 ≤ bF j := fun j => by have := (hmM j).2.1; dsimp [bF]; omega
  have ha_le : ∀ j : Fin 6, aF j ≤ 23 - Ln := by
    intro j
    obtain ⟨hm, hM, hMlt, hsum_i, _⟩ := hmM j
    dsimp [aF]
    omega
  have hb_le : ∀ j : Fin 6, bF j ≤ Ln := by
    intro j
    obtain ⟨hm, hM, hMlt, hsum_i, _⟩ := hmM j
    dsimp [bF]
    omega
  have ha_inj : Function.Injective aF := by
    intro j₁ j₂ haeq
    apply ht_inj
    apply Fin.ext
    have hmul1 := hab_mul j₁
    have hmul2 := hab_mul j₂
    have hapos := ha_pos j₁
    have hbeq : bF j₁ = bF j₂ := by
      have : aF j₁ * bF j₁ = aF j₁ * bF j₂ := by rw [hmul1, ← hmul2, haeq]
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have ht1 := hab_t j₁
    have ht2 := hab_t j₂
    omega
  have hb_inj : Function.Injective bF := by
    intro j₁ j₂ hbeq
    apply ht_inj
    apply Fin.ext
    have hmul1 := hab_mul j₁
    have hmul2 := hab_mul j₂
    have hbpos := hb_pos j₁
    have haeq : aF j₁ = aF j₂ := by
      have : aF j₁ * bF j₁ = aF j₂ * bF j₁ := by rw [hmul1, ← hmul2, hbeq]
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    have ht1 := hab_t j₁
    have ht2 := hab_t j₂
    omega
  by_cases hLhalf : Ln ≤ 11
  · exact six_divisors_impossible (L := Ln) (G := Gn) (by omega) hLhalf (by omega) bF hb_inj hb_pos hb_le
      (fun j => by rw [← hab_mul j]; exact Nat.mul_mod_left (aF j) (bF j))
      (fun j => by
        rw [← hab_mul j, Nat.mul_div_cancel _ (by have := hb_pos j; omega)]
        exact ha_le j)
  · exact six_divisors_impossible (L := 23 - Ln) (G := Gn) (by omega) (by omega) (by omega) aF ha_inj ha_pos
      ha_le
      (fun j => by rw [← hab_mul j]; exact Nat.mul_mod_right (aF j) (bF j))
      (fun j => by
        rw [← hab_mul j, Nat.mul_div_cancel_left _ (by have := ha_pos j; omega),
          show 23 - (23 - Ln) = Ln by omega]
        exact hb_le j)
