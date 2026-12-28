import OMAStatements.S_mo_121037_c2

open scoped Pointwise
open OMA.S_mo_121037_c2

namespace OMA.P_mo_121037_c2

open Filter

theorem upper (F : Finset ℤ → Finset ℤ) (h : ℕ) (α γ β : ℝ)
    (h1 : ∀ A : Finset ℤ, (F A).card ≤ A.card ^ h)
    (h2 : ∀ (n : ℕ) (A : Finset ℤ), 1 ≤ n → A ⊆ Finset.Icc 1 (n : ℤ) → (F A).card ≤ 3 * n)
    (hβ : min 1 ((h : ℝ) * γ) ≤ β) : PowerBound F α γ β := by
  refine ⟨3, fun n hn A hA _ hc => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  rcases min_le_iff.1 hβ with hb | hb
  · have := h2 n A hn hA
    have h3 : ((F A).card : ℝ) ≤ 3 * n := by exact_mod_cast this
    have h4 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn1 hb
    rw [Real.rpow_one] at h4
    linarith
  · have h3 : ((F A).card : ℝ) ≤ (A.card : ℝ) ^ h := by exact_mod_cast h1 A
    have h4 : (A.card : ℝ) ^ h ≤ ((n : ℝ) ^ γ) ^ h := by gcongr
    have h5 : ((n : ℝ) ^ γ) ^ h = (n : ℝ) ^ ((h : ℝ) * γ) := by
      rw [← Real.rpow_mul_natCast hn0, mul_comm]
    have h6 : (n : ℝ) ^ ((h : ℝ) * γ) ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn1 hb
    have h7 : (0 : ℝ) ≤ (n : ℝ) ^ β := by positivity
    linarith

theorem ev_mul_le (K a b : ℝ) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ a < (n : ℝ) ^ b := by
  have h := ((tendsto_rpow_atTop (sub_pos.2 hab)).comp tendsto_natCast_atTop_atTop
    : Tendsto (fun n : ℕ => (n : ℝ) ^ (b - a)) atTop atTop)
  filter_upwards [h.eventually_gt_atTop K, eventually_ge_atTop 1] with n h1 h2
  have h0 : (0 : ℝ) < n := by exact_mod_cast h2
  have h3 : (n : ℝ) ^ b = (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by
    rw [← Real.rpow_add h0]; ring_nf
  rw [h3]
  have : (0 : ℝ) < (n : ℝ) ^ a := by positivity
  exact mul_lt_mul_of_pos_right h1 this

theorem lower (F : Finset ℤ → Finset ℤ) (h : ℕ) (hh : 1 ≤ h) (α γ β : ℝ)
    (h0 : 0 ≤ α) (hαγ : α < γ) (hγ : γ ≤ 1)
    (hmono : ∀ A B : Finset ℤ, A ⊆ B → F A ⊆ F B)
    (hB : ∀ m : ℕ, 1 ≤ m → ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 ((m : ℤ) ^ h) ∧ B.card ≤ h * m ∧
      m ^ h ≤ (F B).card)
    (hP : PowerBound F α γ β) : min 1 ((h : ℝ) * γ) ≤ β := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hb1, hb2⟩ := lt_min_iff.1 hcon
  obtain ⟨C, hC⟩ := hP
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hγ0 : 0 < γ := by linarith
  obtain ⟨θ, ht1, ht2⟩ : ∃ θ, max 0 (β / h) < θ ∧ θ < min (1 / (h : ℝ)) γ := by
    apply exists_between
    refine max_lt (lt_min (by positivity) hγ0) (lt_min ?_ ?_)
    · gcongr
    · rw [div_lt_iff₀ hhpos]; linarith
  obtain ⟨hθ0, hθβ⟩ := max_lt_iff.1 ht1
  obtain ⟨hθh, hθγ⟩ := lt_min_iff.1 ht2
  have hθh' : (h : ℝ) * θ < 1 := by
    rw [lt_div_iff₀ hhpos] at hθh; linarith
  have hθβ' : β < (h : ℝ) * θ := by
    rw [div_lt_iff₀ hhpos] at hθβ; linarith
  have e1 := ev_mul_le (C * 2 ^ h) β ((h : ℝ) * θ) hθβ'
  have e2 := ev_mul_le h θ γ hθγ
  have e3 := ev_mul_le 2 α γ hαγ
  obtain ⟨n, h1, h2, h3, hn⟩ := (e1.and (e2.and (e3.and (eventually_ge_atTop 1)))).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hx1 : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1 hθ0.le
  have ha1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 h0
  have hgn : (n : ℝ) ^ γ ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 hγ
  have hpow : ((n : ℝ) ^ θ) ^ h = (n : ℝ) ^ ((h : ℝ) * θ) := by
    rw [← Real.rpow_mul_natCast hn0, mul_comm]
  set m := ⌊(n : ℝ) ^ θ⌋₊ with hm
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hx1)
  have hmle : (m : ℝ) ≤ (n : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hmgt : (n : ℝ) ^ θ < m + 1 := Nat.lt_floor_add_one _
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn : m ^ h ≤ n := by
    have : (m : ℝ) ^ h ≤ n := by
      calc (m : ℝ) ^ h ≤ ((n : ℝ) ^ θ) ^ h := by gcongr
        _ = (n : ℝ) ^ ((h : ℝ) * θ) := hpow
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hθh'.le
        _ = n := Real.rpow_one _
    exact_mod_cast this
  obtain ⟨B, hB1, hB2, hB3⟩ := hB m hm1
  have hBn : B ⊆ Finset.Icc 1 (n : ℤ) := by
    refine hB1.trans (Finset.Icc_subset_Icc le_rfl ?_)
    exact_mod_cast hmn
  have hBγ : (B.card : ℝ) ≤ (n : ℝ) ^ γ := by
    have : (B.card : ℝ) ≤ h * m := by exact_mod_cast hB2
    have : (h : ℝ) * m ≤ h * (n : ℝ) ^ θ := by gcongr
    linarith
  have hcγ : (⌈(n : ℝ) ^ α⌉₊ : ℝ) ≤ (n : ℝ) ^ γ := by
    have := Nat.ceil_lt_add_one (a := (n : ℝ) ^ α) (by positivity)
    linarith
  have hkγ : ((max B.card ⌈(n : ℝ) ^ α⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) ^ γ := by
    rw [Nat.cast_max]; exact max_le hBγ hcγ
  obtain ⟨A, hA1, hA2, hA3⟩ := Finset.exists_subsuperset_card_eq hBn
    (le_max_left B.card ⌈(n : ℝ) ^ α⌉₊) (by
      have : ((max B.card ⌈(n : ℝ) ^ α⌉₊ : ℕ) : ℝ) ≤ n := hkγ.trans hgn
      have : max B.card ⌈(n : ℝ) ^ α⌉₊ ≤ n := by exact_mod_cast this
      simpa using this)
  have key := hC n hn A hA2
    (by rw [hA3, Nat.cast_max]; exact (Nat.le_ceil _).trans (le_max_right _ _))
    (by rw [hA3]; exact hkγ)
  have h5 : (m : ℝ) ^ h ≤ ((F A).card : ℝ) := by
    exact_mod_cast hB3.trans (Finset.card_le_card (hmono _ _ hA1))
  have h6 : (n : ℝ) ^ ((h : ℝ) * θ) ≤ 2 ^ h * (m : ℝ) ^ h := by
    rw [← hpow, ← mul_pow]
    gcongr
    linarith
  have h7 : (2 : ℝ) ^ h * (m : ℝ) ^ h ≤ 2 ^ h * (C * (n : ℝ) ^ β) := by
    gcongr
    exact h5.trans key
  nlinarith

theorem dig (m x y k l : ℤ) (hk : 1 ≤ k) (hk' : k ≤ m) (hl : 1 ≤ l) (hl' : l ≤ m)
    (h : m * x - k = m * y - l) : x = y ∧ k = l := by
  have hxy : x = y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · nlinarith
    · nlinarith
  subst hxy
  exact ⟨rfl, by linarith⟩

theorem ap_card (m : ℕ) (c : ℤ) :
    ((Finset.Icc (1 : ℤ) m).image (fun i => c * i)).card ≤ m := by
  refine Finset.card_image_le.trans ?_
  simp

/-- the two-digit set -/
theorem base2 (F : Finset ℤ → Finset ℤ) (q : ℤ) (hq : q ≠ 0)
    (hF : ∀ (A : Finset ℤ), ∀ a ∈ A, ∀ b ∈ A, q * a - b ∈ F A) :
    ∀ m : ℕ, 1 ≤ m → ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 ((m : ℤ) ^ 2) ∧ B.card ≤ 2 * m ∧
      m ^ 2 ≤ (F B).card := by
  intro m hm
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  refine ⟨(Finset.Icc (1 : ℤ) m).image (fun i => 1 * i) ∪
    (Finset.Icc (1 : ℤ) m).image (fun i => (m : ℤ) * i), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;> constructor <;> nlinarith
  · refine (Finset.card_union_le _ _).trans ?_
    have := ap_card m 1
    have := ap_card m m
    omega
  · have hc : m ^ 2 = ((Finset.Icc (1 : ℤ) m) ×ˢ (Finset.Icc (1 : ℤ) m)).card := by
      simp [pow_two]
    rw [hc]
    refine Finset.card_le_card_of_injOn (fun p => q * (m * p.1) - 1 * p.2) ?_ ?_
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp
      exact hF _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp.1)) _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp.2))
    · rintro ⟨a, b⟩ hp ⟨c, d⟩ hp' h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hp hp' h
      obtain ⟨h1, h2⟩ := dig m (q * a) (q * c) b d hp.2.1 hp.2.2 hp'.2.1 hp'.2.2 (by linarith)
      rw [mul_left_cancel₀ hq h1, h2]

theorem base3 :
    ∀ m : ℕ, 1 ≤ m → ∃ B : Finset ℤ, B ⊆ Finset.Icc 1 ((m : ℤ) ^ 3) ∧ B.card ≤ 3 * m ∧
      m ^ 3 ≤ ((B + B) - B).card := by
  intro m hm
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hm2 : (m : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
  have hm3 : (m : ℤ) ^ 2 ≤ (m : ℤ) ^ 3 := by nlinarith [sq_nonneg (m : ℤ)]
  refine ⟨(Finset.Icc (1 : ℤ) m).image (fun i => 1 * i) ∪
    ((Finset.Icc (1 : ℤ) m).image (fun i => (m : ℤ) * i) ∪
    (Finset.Icc (1 : ℤ) m).image (fun i => (m : ℤ) ^ 2 * i)), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;>
      constructor <;> nlinarith
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_union_le ((Finset.Icc (1 : ℤ) m).image (fun i => (m : ℤ) * i))
      ((Finset.Icc (1 : ℤ) m).image (fun i => (m : ℤ) ^ 2 * i))
    have := ap_card m 1
    have := ap_card m m
    have := ap_card m ((m : ℤ) ^ 2)
    omega
  · have hc : m ^ 3 = ((Finset.Icc (1 : ℤ) m) ×ˢ (Finset.Icc (1 : ℤ) m) ×ˢ
        (Finset.Icc (1 : ℤ) m)).card := by
      simp; ring
    rw [hc]
    refine Finset.card_le_card_of_injOn
      (fun p => ((m : ℤ) ^ 2 * p.1 + m * p.2.1) - 1 * p.2.2) ?_ ?_
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp
      exact Finset.sub_mem_sub (Finset.add_mem_add
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp.1)))
        (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp.2.1))))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp.2.2))
    · rintro ⟨a, b, e⟩ hp ⟨c, d, f⟩ hp' h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hp hp' h
      obtain ⟨h1, h2⟩ := dig m (m * a + b) (m * c + d) e f hp.2.2.1 hp.2.2.2 hp'.2.2.1 hp'.2.2.2
        (by linarith)
      obtain ⟨h3, h4⟩ := dig m (a + 1) (c + 1) (m + 1 - b) (m + 1 - d)
        (by linarith [hp.2.1.2]) (by linarith [hp.2.1.1]) (by linarith [hp'.2.1.2])
        (by linarith [hp'.2.1.1]) (by linarith)
      have h5 : a = c := by linarith
      have h6 : b = d := by linarith
      rw [h5, h6, h2]

theorem card_le_of_range (T : Finset ℤ) (n : ℕ) (hn : 1 ≤ n)
    (h : ∀ x ∈ T, 1 - (n : ℤ) ≤ x ∧ x ≤ 2 * n) : T.card ≤ 3 * n := by
  have : T ⊆ Finset.Icc (1 - (n : ℤ)) (2 * n) := fun x hx => Finset.mem_Icc.2 (h x hx)
  have := Finset.card_le_card this
  rw [Int.card_Icc] at this
  omega

end OMA.P_mo_121037_c2

open OMA.P_mo_121037_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_121037_c2.main := by
  intro α γ β h0 h1 h2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact_mod_cast lower _ 2 (by norm_num) α γ β h0 h1 h2
      (fun A B hAB => Finset.sub_subset_sub hAB hAB)
      (base2 _ 1 one_ne_zero (fun A a ha b hb => by
        rw [one_mul]; exact Finset.sub_mem_sub ha hb)) h
  · refine upper _ 2 α γ β (fun A => ?_) (fun n A hn hA => ?_) (by exact_mod_cast h)
    · rw [pow_two]; exact Finset.card_sub_le
    · refine card_le_of_range _ n hn (fun x hx => ?_)
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 hx
      have := Finset.mem_Icc.1 (hA ha)
      have := Finset.mem_Icc.1 (hA hb)
      omega
  · exact_mod_cast lower _ 3 (by norm_num) α γ β h0 h1 h2
      (fun A B hAB => Finset.sub_subset_sub (Finset.add_subset_add hAB hAB) hAB) base3 h
  · refine upper _ 3 α γ β (fun A => ?_) (fun n A hn hA => ?_) (by exact_mod_cast h)
    · refine Finset.card_sub_le.trans ?_
      have : (A + A).card ≤ A.card * A.card := Finset.card_add_le
      calc (A + A).card * A.card ≤ A.card * A.card * A.card := Nat.mul_le_mul_right _ this
        _ = A.card ^ 3 := by ring
    · refine card_le_of_range _ n hn (fun x hx => ?_)
      obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_sub.1 hx
      obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.1 hy
      have := Finset.mem_Icc.1 (hA ha)
      have := Finset.mem_Icc.1 (hA hb)
      have := Finset.mem_Icc.1 (hA hc)
      omega
  · exact_mod_cast lower _ 2 (by norm_num) α γ β h0 h1 h2
      (fun A B hAB => Finset.sub_subset_sub (Finset.image_subset_image hAB) hAB)
      (base2 _ 2 two_ne_zero (fun A a ha b hb =>
        Finset.sub_mem_sub (Finset.mem_image_of_mem _ ha) hb)) h
  · refine upper _ 2 α γ β (fun A => ?_) (fun n A hn hA => ?_) (by exact_mod_cast h)
    · refine Finset.card_sub_le.trans ?_
      rw [pow_two]; exact Nat.mul_le_mul_right _ Finset.card_image_le
    · refine card_le_of_range _ n hn (fun x hx => ?_)
      obtain ⟨y, hy, b, hb, rfl⟩ := Finset.mem_sub.1 hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      have := Finset.mem_Icc.1 (hA ha)
      have := Finset.mem_Icc.1 (hA hb)
      omega
