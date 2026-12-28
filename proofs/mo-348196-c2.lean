import OMAStatements.S_mo_348196_c2

namespace OMA.P_mo_348196_c2
open OMA.S_mo_348196_c2

lemma gap_ge {a : ℕ → ℤ} (ha : StrictMono a) {p q : ℕ} (h : p ≤ q) :
    (q : ℤ) - p ≤ a q - a p := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := ha (Nat.lt_succ_self n)
    push_cast
    simp only [Nat.succ_eq_add_one] at this
    omega

/-- Positive upper density gives long windows of positive density. -/
lemma dense_windows {a : ℕ → ℤ} (ha : StrictMono a) (h : 0 < upperDensity (Set.range a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℤ, ∃ p q : ℕ, p < q ∧ N ≤ a q - a p ∧
      c * ((a q - a p : ℤ) : ℝ) ≤ (q : ℝ) - p := by
  obtain ⟨c, hc, hcl⟩ := exists_between h
  have hf := Filter.frequently_lt_of_lt_limsup
    (Filter.IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
      (Filter.Frequently.of_forall fun n => by positivity)) hcl
  refine ⟨c / 2, by positivity, fun N => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * (|(N : ℝ)| + 1)) / c)
  obtain ⟨n, hn, hcn⟩ := Filter.frequently_atTop.1 hf (M + 1)
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  rw [lt_div_iff₀ hn0] at hcn
  have hMn : (M : ℝ) < n := by exact_mod_cast hn
  have hbig : 2 * (|(N : ℝ)| + 1) < c * n := by
    have h1 := hM.trans hMn
    rw [div_lt_iff₀ hc] at h1
    linarith
  have hex : ∀ z : ℤ, ∃ k : ℕ, z ≤ a k := fun z => by
    refine ⟨(z - a 0).toNat, ?_⟩
    have := gap_ge ha (Nat.zero_le (z - a 0).toNat)
    push_cast at this
    omega
  classical
  let p := Nat.find (hex 0)
  let m := Nat.find (hex (n + 1))
  have hp : 0 ≤ a p := Nat.find_spec (hex 0)
  have hpm : ∀ k, k < p → a k < 0 := fun k hk => not_le.1 (Nat.find_min (hex 0) hk)
  have hmm : ∀ k, k < m → a k < n + 1 := fun k hk => not_le.1 (Nat.find_min (hex (n + 1)) hk)
  have hm : (n : ℤ) + 1 ≤ a m := Nat.find_spec (hex (n + 1))
  have hsub : Set.range a ∩ Set.Icc 0 (n : ℤ) ⊆ ((Finset.Ico p m).image a : Finset ℤ) := by
    rintro _ ⟨⟨k, rfl⟩, h0, h1⟩
    simp only [Finset.coe_image, Finset.coe_Ico]
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · by_contra hk
      have := hpm k (not_le.1 hk)
      omega
    · by_contra hk
      have := ha.monotone (not_lt.1 hk)
      omega
  have hcard : (Set.range a ∩ Set.Icc 0 (n : ℤ)).ncard ≤ m - p := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have hcard' : c * n < ((m - p : ℕ) : ℝ) := hcn.trans_le (by exact_mod_cast hcard)
  have hNabs := abs_nonneg (N : ℝ)
  have h2 : 2 < m - p := by
    have : (2 : ℝ) < ((m - p : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hcast : ((m - p : ℕ) : ℝ) = m - p := Nat.cast_sub (by omega)
  have hq : ((m - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hlow := gap_ge ha (show p ≤ m - 1 by omega)
  have hlow' : ((m - 1 : ℕ) : ℝ) - p ≤ ((a (m - 1) - a p : ℤ) : ℝ) := by exact_mod_cast hlow
  have hup : ((a (m - 1) - a p : ℤ) : ℝ) ≤ n := by
    have := hmm (m - 1) (by omega)
    have h3 : a (m - 1) - a p ≤ n := by omega
    exact_mod_cast h3
  refine ⟨p, m - 1, by omega, ?_, ?_⟩
  · have h4 : (N : ℝ) ≤ ((a (m - 1) - a p : ℤ) : ℝ) := by
      have := le_abs_self (N : ℝ)
      linarith
    exact_mod_cast h4
  · have := mul_le_mul_of_nonneg_left hup (half_pos hc).le
    linarith

/-- If all windows of length at least `N₀` have density at most `D`, the number of terms in any
window is controlled by its short gaps with weight `D` and its long gaps with weight `κ`. -/
lemma count_le {a : ℕ → ℤ} (ha : StrictMono a) {D κ N₀ : ℝ} {L : ℤ} (hD : 0 ≤ D)
    (hN₀ : 0 ≤ N₀) (hκ : 0 ≤ κ) (hL : N₀ + 1 ≤ κ * L)
    (hw : ∀ p q : ℕ, p < q → N₀ ≤ ((a q - a p : ℤ) : ℝ) →
      (q : ℝ) - p ≤ D * ((a q - a p : ℤ) : ℝ)) (p q : ℕ) (hpq : p ≤ q) :
    (q : ℝ) - p ≤ D * ((a q - a p : ℤ) : ℝ) - (D - κ) * (longGapLength a L p q : ℝ) + N₀ := by
  have hw' : ∀ r s : ℕ, r ≤ s → (s : ℝ) - r ≤ D * ((a s - a r : ℤ) : ℝ) + N₀ := by
    intro r s hrs
    have h1 : (s : ℝ) - r ≤ ((a s - a r : ℤ) : ℝ) := by exact_mod_cast gap_ge ha hrs
    have h0 : (0 : ℝ) ≤ (s : ℝ) - r := by
      have : (r : ℝ) ≤ s := by exact_mod_cast hrs
      linarith
    rcases hrs.eq_or_lt with rfl | hlt
    · simpa using hN₀
    · by_cases h : N₀ ≤ ((a s - a r : ℤ) : ℝ)
      · linarith [hw r s hlt h]
      · have := mul_nonneg hD (h0.trans h1)
        linarith
  have key : ∃ r : ℕ, p ≤ r ∧ r ≤ q ∧ longGapLength a L p r = longGapLength a L p q ∧
      (r : ℝ) - p ≤ D * ((a r - a p : ℤ) : ℝ) - (D - κ) * (longGapLength a L p r : ℝ) := by
    induction q, hpq using Nat.le_induction with
    | base => exact ⟨p, le_rfl, le_rfl, rfl, by simp [longGapLength]⟩
    | succ n hn ih =>
      obtain ⟨r, h1, h2, h3, h4⟩ := ih
      have hs : longGapLength a L p (n + 1) = longGapLength a L p n +
          if L < a (n + 1) - a n then a (n + 1) - a n else 0 := by
        unfold longGapLength
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ico_succ_top hn]
      by_cases hg : L < a (n + 1) - a n
      · rw [if_pos hg] at hs
        refine ⟨n + 1, by omega, le_rfl, rfl, ?_⟩
        have h5 := hw' r n h2
        rw [h3] at h4
        rw [hs]
        have h6 : κ * L ≤ κ * ((a (n + 1) - a n : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hg.le) hκ
        push_cast at *
        nlinarith
      · rw [if_neg hg, add_zero] at hs
        exact ⟨r, h1, by omega, by rw [hs, h3], h4⟩
  obtain ⟨r, h1, h2, h3, h4⟩ := key
  have h5 := hw' r q h2
  rw [h3] at h4
  push_cast at *
  nlinarith

end OMA.P_mo_348196_c2

open OMA.S_mo_348196_c2 OMA.P_mo_348196_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_348196_c2.main := by
  intro a ha hd ε hε
  obtain ⟨c, hc, hcw⟩ := dense_windows ha hd
  let C : Set ℝ := {c | ∀ N : ℤ, ∃ p q : ℕ, p < q ∧ N ≤ a q - a p ∧
      c * ((a q - a p : ℤ) : ℝ) ≤ (q : ℝ) - p}
  have hlen : ∀ p q : ℕ, p < q → (0 : ℝ) < ((a q - a p : ℤ) : ℝ) := fun p q h => by
    have := ha h
    exact_mod_cast (by omega : 0 < a q - a p)
  have hbdd : BddAbove C := by
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨p, q, hpq, -, h⟩ := hx 0
    have h1 : (q : ℝ) - p ≤ ((a q - a p : ℤ) : ℝ) := by exact_mod_cast gap_ge ha hpq.le
    exact le_of_mul_le_mul_right (by linarith) (hlen p q hpq)
  have hcC : c ∈ C := hcw
  set δ := sSup C with hδ
  have hδ0 : 0 < δ := hc.trans_le (le_csSup hbdd hcC)
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 12 * η = ε * δ := ⟨ε * δ / 12, by positivity, by ring⟩
  obtain ⟨x, hxC, hx⟩ := exists_lt_of_lt_csSup ⟨c, hcC⟩ (show δ - η < sSup C by linarith)
  have hnot : δ + η ∉ C := fun h => by linarith [le_csSup hbdd h]
  simp only [C, Set.mem_setOf_eq, not_forall] at hnot
  obtain ⟨N₁, hN₁⟩ := hnot
  push Not at hN₁
  let N₀ : ℝ := max (N₁ : ℝ) 0
  have hN₀ : 0 ≤ N₀ := le_max_right _ _
  obtain ⟨L, hL⟩ := exists_nat_gt ((N₀ + 1) / (δ / 2))
  rw [div_lt_iff₀ (by positivity)] at hL
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp at hL; linarith
    · exact h
  refine ⟨L, by exact_mod_cast hL0, fun N => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (N₀ / η)
  rw [div_lt_iff₀ hη] at hM
  obtain ⟨p, q, hpq, hNq, hdens⟩ := hxC (max N M)
  refine ⟨p, q, hpq, (le_max_left _ _).trans hNq, ?_⟩
  have hl := hlen p q hpq
  have hMl : (M : ℝ) ≤ ((a q - a p : ℤ) : ℝ) := by exact_mod_cast (le_max_right _ _).trans hNq
  have hcount := count_le (L := (L : ℤ)) (D := δ + η) (κ := δ / 2) (N₀ := N₀) ha (by positivity)
    hN₀ (by positivity) (by push_cast; linarith)
    (fun r s hrs h => (hN₁ r s hrs (by exact_mod_cast (le_max_left _ _).trans h)).le) p q hpq.le
  have hB : (0 : ℝ) ≤ (longGapLength a L p q : ℝ) := by
    have : 0 ≤ longGapLength a L p q :=
      Finset.sum_nonneg fun k _ => by have := ha (Nat.lt_succ_self k); simp at this; omega
    exact_mod_cast this
  rw [div_lt_iff₀ hl]
  generalize ((a q - a p : ℤ) : ℝ) = l at *
  generalize (longGapLength a L p q : ℝ) = B at *
  have h1 : (δ - η) * l ≤ x * l := mul_le_mul_of_nonneg_right hx.le hl.le
  have h2 : N₀ ≤ η * l := by nlinarith
  have h3 : 0 ≤ η * B := mul_nonneg hη.le hB
  have h4 : δ / 2 * B ≤ 3 * η * l := by nlinarith
  have h5 : 0 < ε * l * δ := by positivity
  have h6 : 3 * η * l = ε * l * δ / 4 := by linear_combination l / 4 * hηε
  by_contra hcon
  have h7 := mul_le_mul_of_nonneg_left (not_lt.1 hcon) hδ0.le
  nlinarith
