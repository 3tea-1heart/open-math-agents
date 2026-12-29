import OMAReductions.R_arxiv_1810_06660_R2_H2_R1_H1_R1
import Mathlib

-- Step arxiv-1810.06660.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-1810.06660.R2.H2.R1.H1.R1
-- Credit: @benfavre

namespace OMA.P_arxiv_1810_06660_R2_H2_R1_H1_R1_H1

open SimpleGraph Finset

/-! ### Section 1: Parameter reduction to (n, k, ℓ) = (50, 7, 0) -/

private def checkParamsM (m k : ℕ) : Bool :=
  if 6 ≤ k && 3 ≤ m && m ≤ k && k * m < 300 then
    let ℓ := k - m
    let n := 1 + k * m
    if 16 ≤ n && n ≤ 300 && n % 2 == 0 && 2 * k < n then
      let disc := if ℓ == 0 then 4 * k - 3 else (ℓ - 1) ^ 2 + 4 * (k - 1)
      let numAbs := if ℓ == 0 then n - 1 - 2 * k else 2 * k + (n - 1) * (ℓ - 1)
      (List.range 100).any fun d =>
        0 < d && d * d == disc && numAbs % d == 0 && numAbs / d < n && (n - 1 + numAbs / d) % 2 == 0
    else false
  else false

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private lemma checkParams_all_m :
    (List.range 50).all (fun m =>
      (List.range (300 / (if m == 0 then 1 else m) + 1)).all (fun k =>
        !(checkParamsM m k) || (k == 7 && m == 7))) = true := by
  decide

private lemma srg_params_eq_50_7_0 {n k ℓ d f g : ℕ}
    (hn300 : n ≤ 300) (hn16 : 16 ≤ n) (hk6 : 6 ≤ k) (h2k : 2 * k < n)
    (hd0 : 0 < d) (hsq : ((ℓ : ℤ) - 1) ^ 2 + 4 * ((k : ℤ) - 1) = (d : ℤ) ^ 2)
    (hfg : f + g = n - 1)
    (htrace : 2 * (k : ℤ) + ((n : ℤ) - 1) * ((ℓ : ℤ) - 1) + ((f : ℤ) - g) * d = 0)
    (heven : Even n)
    (hparam : k * (k - ℓ - 1) = (n - k - 1) * 1) :
    n = 50 ∧ k = 7 ∧ ℓ = 0 := by
  have hℓk : ℓ + 2 ≤ k := by
    by_contra h
    have h0 : k - ℓ - 1 = 0 := by omega
    rw [h0, mul_zero] at hparam
    omega
  let m := k - ℓ
  have hm_eq : k - m = ℓ := by dsimp [m]; omega
  have hmk : m ≤ k := by dsimp [m]; omega
  have hn_eq : n = 1 + k * m := by
    have hsub : m = (k - ℓ - 1) + 1 := by dsimp [m]; omega
    have h1 : k * m = k * (k - ℓ - 1) + k := by
      conv_lhs => rw [hsub]
      rw [mul_add, mul_one]
    omega
  have hkm_lt : k * m < 300 := by omega
  have hm_odd : ¬ Even m := by
    obtain ⟨t0, ht0⟩ := heven
    intro ⟨t, ht⟩
    have : k * m = 2 * (k * t) := by rw [ht]; ring
    omega
  have hm3 : 3 ≤ m := by
    by_contra h
    have : m = 2 := by dsimp [m] at *; omega
    exact hm_odd ⟨1, by omega⟩
  have hm50 : m < 50 := by nlinarith
  have hk_lt : k < 300 / (if m == 0 then 1 else m) + 1 := by
    have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
    rw [hm0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : k ≤ 299 / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 : 299 / m ≤ 300 / m := Nat.div_le_div_right (by omega)
    omega
  have hn_even : n % 2 = 0 := by obtain ⟨t0, ht0⟩ := heven; omega
  have hdisc : d * d = if ℓ == 0 then 4 * k - 3 else (ℓ - 1) ^ 2 + 4 * (k - 1) := by
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0; simp only [beq_self_eq_true, ↓reduceIte]
      have : ((d * d : ℕ) : ℤ) = ((4 * k - 3 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast
        have hsq' : (d : ℤ) * d = ((0 : ℤ) - 1) ^ 2 + 4 * ((k : ℤ) - 1) := by
          rw [← sq, ← hsq]; simp
        linarith
      exact_mod_cast this
    · have hℓne : (ℓ == 0) = false := beq_false_of_ne hℓ0
      rw [hℓne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have : ((d * d : ℕ) : ℤ) = (((ℓ - 1) ^ 2 + 4 * (k - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_sub (show 1 ≤ k by omega)]
        have hsq' : (d : ℤ) * d = ((ℓ : ℤ) - 1) ^ 2 + 4 * ((k : ℤ) - 1) := by rw [← sq, ← hsq]
        linarith
      exact_mod_cast this
  have hd100 : d < 100 := by
    have hk100 : k < 100 := by nlinarith only [hk6, hm3, hkm_lt]
    have hℓ100 : ℓ < 100 := by omega
    have hdd : d * d < 100 * 100 := by
      rw [hdisc]
      split_ifs
      · omega
      · have h1 : (ℓ - 1) ^ 2 ≤ 98 * 98 := by
          have : ℓ - 1 ≤ 98 := by omega
          nlinarith only [this]
        omega
    by_contra h
    have hdge : 100 ≤ d := by omega
    have : 100 * 100 ≤ d * d := Nat.mul_le_mul hdge hdge
    omega
  let numAbs : ℕ := if ℓ == 0 then n - 1 - 2 * k else 2 * k + (n - 1) * (ℓ - 1)
  have hnum_rel : (numAbs : ℤ) = if ℓ = 0 then ((f : ℤ) - g) * d else ((g : ℤ) - f) * d := by
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      simp only [numAbs, beq_self_eq_true, ↓reduceIte]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp only [Nat.cast_zero] at htrace
      push_cast; linarith
    · have hℓne : (ℓ == 0) = false := beq_false_of_ne hℓ0
      simp only [numAbs, hℓne, Bool.false_eq_true, ↓reduceIte, if_neg hℓ0]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ ℓ by omega)]
      linarith
  have hdiv_all : numAbs % d = 0 ∧ numAbs / d < n ∧ (n - 1 + numAbs / d) % 2 = 0 := by
    by_cases hℓ0 : ℓ = 0
    · rw [if_pos hℓ0] at hnum_rel
      have hg_le : g ≤ f := by nlinarith
      have hq : numAbs = (f - g) * d := by
        have : (numAbs : ℤ) = (((f - g) * d : ℕ) : ℤ) := by
          rw [hnum_rel]; push_cast [Nat.cast_sub hg_le]; ring
        exact_mod_cast this
      refine ⟨by rw [hq, Nat.mul_mod_left], ?_, ?_⟩
      · rw [hq, Nat.mul_div_cancel _ hd0]; omega
      · rw [hq, Nat.mul_div_cancel _ hd0]
        have : n - 1 + (f - g) = 2 * f := by omega
        omega
    · rw [if_neg hℓ0] at hnum_rel
      have hf_le : f ≤ g := by nlinarith
      have hq : numAbs = (g - f) * d := by
        have : (numAbs : ℤ) = (((g - f) * d : ℕ) : ℤ) := by
          rw [hnum_rel]; push_cast [Nat.cast_sub hf_le]; ring
        exact_mod_cast this
      refine ⟨by rw [hq, Nat.mul_mod_left], ?_, ?_⟩
      · rw [hq, Nat.mul_div_cancel _ hd0]; omega
      · rw [hq, Nat.mul_div_cancel _ hd0]
        have : n - 1 + (g - f) = 2 * g := by omega
        omega
  have hcm : checkParamsM m k = true := by
    unfold checkParamsM
    have hcond1 : (decide (6 ≤ k) && decide (3 ≤ m) && decide (m ≤ k) && decide (k * m < 300)) = true := by
      simp [hk6, hm3, hmk, hkm_lt]
    rw [if_pos hcond1]
    dsimp only
    rw [hm_eq, ← hn_eq]
    have hcond2 : (decide (16 ≤ n) && decide (n ≤ 300) && (n % 2 == 0) && decide (2 * k < n)) = true := by
      simp [hn16, hn300, hn_even, h2k]
    rw [if_pos hcond2]
    rw [List.any_eq_true]
    refine ⟨d, List.mem_range.mpr hd100, ?_⟩
    dsimp only [numAbs] at hdiv_all
    simp only [beq_iff_eq] at hdisc hdiv_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨hd0, hdisc⟩, hdiv_all.1⟩, hdiv_all.2.1⟩, hdiv_all.2.2⟩
  have hall1 := List.all_eq_true.mp checkParams_all_m m (List.mem_range.mpr hm50)
  have hall2 := List.all_eq_true.mp hall1 k (List.mem_range.mpr hk_lt)
  rw [hcm] at hall2
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hall2
  obtain ⟨hk7, hm7⟩ := hall2
  refine ⟨?_, hk7, ?_⟩
  · rw [hk7, hm7] at hn_eq; omega
  · omega

/-! ### Section 2: Explicit Hoffman-Singleton graph and its 7-edge-coloring -/

private def hosiAdjBool (u v : Fin 50) : Bool :=
  if u == v then false
  else if u.val < 25 ∧ v.val < 25 then
    (u.val / 5 == v.val / 5) && ((u.val % 5 + 1) % 5 == v.val % 5 || (v.val % 5 + 1) % 5 == u.val % 5)
  else if 25 ≤ u.val ∧ 25 ≤ v.val then
    let u' := u.val - 25
    let v' := v.val - 25
    (u' / 5 == v' / 5) && ((u' % 5 + 2) % 5 == v' % 5 || (v' % 5 + 2) % 5 == u' % 5)
  else if u.val < 25 then
    let i := u.val / 5
    let x := u.val % 5
    let j := (v.val - 25) / 5
    let y := (v.val - 25) % 5
    (i * j + x) % 5 == y
  else
    let i := v.val / 5
    let x := v.val % 5
    let j := (u.val - 25) / 5
    let y := (u.val - 25) % 5
    (i * j + x) % 5 == y

private def HoSi : SimpleGraph (Fin 50) where
  Adj u v := hosiAdjBool u v = true
  symm := ⟨by
    have : ∀ u v : Fin 50, hosiAdjBool u v = hosiAdjBool v u := by decide
    intro u v h; rwa [this]⟩
  loopless := ⟨by
    have : ∀ u : Fin 50, hosiAdjBool u u = false := by decide
    intro u h; rw [this] at h; exact Bool.noConfusion h⟩

private instance : DecidableRel HoSi.Adj := fun u v => inferInstanceAs (Decidable (hosiAdjBool u v = true))

private def hosiMates : Array (Array Nat) := #[
  #[35,2,1,4,3,9,44,39,41,5,11,10,45,28,31,33,17,16,42,46,34,43,48,40,37,27,29,25,13,26,32,14,30,15,20,0,38,24,36,7,23,8,18,21,6,12,19,49,22,47],
  #[30,36,32,48,34,31,7,6,9,8,39,33,27,14,13,25,37,38,28,35,42,26,23,22,29,15,21,12,18,24,0,5,2,11,4,19,1,16,17,10,43,44,20,40,41,47,49,45,3,46],
  #[40,46,37,33,44,25,32,27,47,42,48,49,34,30,29,19,26,18,17,15,21,20,31,28,45,5,16,7,23,14,13,22,6,3,12,38,39,2,35,36,0,43,9,41,4,24,1,8,10,11],
  #[25,41,27,43,29,6,5,46,35,30,32,12,11,44,47,16,15,49,19,18,38,22,21,36,33,0,28,2,26,4,9,34,10,24,31,8,23,39,20,37,42,1,40,3,13,48,7,14,45,17],
  #[1,0,47,38,39,49,45,33,28,29,25,26,13,12,40,36,34,41,31,43,24,30,27,32,20,10,11,22,8,9,21,18,23,7,16,37,15,35,3,4,14,17,44,19,42,6,48,2,46,5],
  #[45,31,3,2,49,43,26,8,7,48,41,42,36,37,38,44,40,27,39,29,46,47,35,24,23,28,6,17,25,19,33,1,34,30,32,22,12,13,14,18,16,10,11,5,15,0,20,21,9,4],
  #[4,26,42,28,0,37,38,40,34,36,14,35,43,46,10,47,48,30,45,32,25,39,44,49,41,20,1,29,3,27,17,33,19,31,8,11,9,5,6,21,7,24,2,12,22,18,13,15,16,23]
]

private def hosiMate (c : Fin 7) (u : Fin 50) : Fin 50 :=
  ⟨(hosiMates[c.val]!)[u.val]! % 50, Nat.mod_lt _ (by omega)⟩

private lemma hosiMate_inv : ∀ c : Fin 7, ∀ u : Fin 50, hosiMate c (hosiMate c u) = u := by
  decide

private lemma hosiMate_disj : ∀ c₁ c₂ : Fin 7, ∀ u : Fin 50, c₁ ≠ c₂ → hosiMate c₁ u ≠ hosiMate c₂ u := by
  decide

set_option maxRecDepth 4000 in
private lemma hosiMate_cover : ∀ u v : Fin 50, hosiAdjBool u v = true → ∃ c : Fin 7, hosiMate c u = v := by
  decide

private def hosiEdgeColor (u v : Fin 50) : Fin 7 :=
  if hosiMate 0 u == v then 0
  else if hosiMate 1 u == v then 1
  else if hosiMate 2 u == v then 2
  else if hosiMate 3 u == v then 3
  else if hosiMate 4 u == v then 4
  else if hosiMate 5 u == v then 5
  else 6

private lemma hosiEdgeColor_eq_of_mate {c : Fin 7} {u v : Fin 50} (h : hosiMate c u = v) :
    hosiEdgeColor u v = c := by
  have hc : ∀ x : Fin 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by decide
  rcases hc c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold hosiEdgeColor <;> simp only [beq_iff_eq]
  · rw [if_pos h]
  · rw [if_neg (fun h0 => hosiMate_disj 0 1 u (by decide) (h0.trans h.symm)), if_pos h]
  · rw [if_neg (fun h0 => hosiMate_disj 0 2 u (by decide) (h0.trans h.symm)),
        if_neg (fun h1 => hosiMate_disj 1 2 u (by decide) (h1.trans h.symm)), if_pos h]
  · rw [if_neg (fun h0 => hosiMate_disj 0 3 u (by decide) (h0.trans h.symm)),
        if_neg (fun h1 => hosiMate_disj 1 3 u (by decide) (h1.trans h.symm)),
        if_neg (fun h2 => hosiMate_disj 2 3 u (by decide) (h2.trans h.symm)), if_pos h]
  · rw [if_neg (fun h0 => hosiMate_disj 0 4 u (by decide) (h0.trans h.symm)),
        if_neg (fun h1 => hosiMate_disj 1 4 u (by decide) (h1.trans h.symm)),
        if_neg (fun h2 => hosiMate_disj 2 4 u (by decide) (h2.trans h.symm)),
        if_neg (fun h3 => hosiMate_disj 3 4 u (by decide) (h3.trans h.symm)), if_pos h]
  · rw [if_neg (fun h0 => hosiMate_disj 0 5 u (by decide) (h0.trans h.symm)),
        if_neg (fun h1 => hosiMate_disj 1 5 u (by decide) (h1.trans h.symm)),
        if_neg (fun h2 => hosiMate_disj 2 5 u (by decide) (h2.trans h.symm)),
        if_neg (fun h3 => hosiMate_disj 3 5 u (by decide) (h3.trans h.symm)),
        if_neg (fun h4 => hosiMate_disj 4 5 u (by decide) (h4.trans h.symm)), if_pos h]
  · rw [if_neg (fun h0 => hosiMate_disj 0 6 u (by decide) (h0.trans h.symm)),
        if_neg (fun h1 => hosiMate_disj 1 6 u (by decide) (h1.trans h.symm)),
        if_neg (fun h2 => hosiMate_disj 2 6 u (by decide) (h2.trans h.symm)),
        if_neg (fun h3 => hosiMate_disj 3 6 u (by decide) (h3.trans h.symm)),
        if_neg (fun h4 => hosiMate_disj 4 6 u (by decide) (h4.trans h.symm)),
        if_neg (fun h5 => hosiMate_disj 5 6 u (by decide) (h5.trans h.symm))]

private lemma hosiEdgeColor_symm (u v : Fin 50) : hosiEdgeColor u v = hosiEdgeColor v u := by
  have hiff : ∀ c : Fin 7, (hosiMate c u == v) = (hosiMate c v == u) := by
    intro c
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => h ▸ hosiMate_inv c u, fun h => h ▸ hosiMate_inv c v⟩
  unfold hosiEdgeColor
  rw [hiff 0, hiff 1, hiff 2, hiff 3, hiff 4, hiff 5]

private lemma hosiEdgeColor_proper :
    ∀ u v w : Fin 50, hosiAdjBool u v = true → hosiAdjBool u w = true → v ≠ w →
      hosiEdgeColor u v ≠ hosiEdgeColor u w := by
  intro u v w huv huw hne heq
  obtain ⟨c1, hc1⟩ := hosiMate_cover u v huv
  obtain ⟨c2, hc2⟩ := hosiMate_cover u w huw
  rw [hosiEdgeColor_eq_of_mate hc1, hosiEdgeColor_eq_of_mate hc2] at heq
  subst heq
  exact hne (hc1.symm.trans hc2)

private lemma hosi_lineGraph_colorable : HoSi.lineGraph.Colorable 7 := by
  refine ⟨SimpleGraph.Coloring.mk (fun e => Sym2.lift ⟨hosiEdgeColor, hosiEdgeColor_symm⟩ e.val) ?_⟩
  intro e₁ e₂ hadj
  rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, u, hu₁, hu₂⟩ := hadj
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with | _ a₁ b₁ =>
  induction s₂ using Sym2.ind with | _ a₂ b₂ =>
  simp only [Sym2.lift_mk]
  have h1 : HoSi.Adj a₁ b₁ := hs₁
  have h2 : HoSi.Adj a₂ b₂ := hs₂
  rw [Sym2.mem_iff] at hu₁ hu₂
  rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
  · exact hosiEdgeColor_proper u b₁ b₂ h1 h2 (fun h => hne (Subtype.ext (by subst h; rfl)))
  · rw [hosiEdgeColor_symm a₂ u]
    exact hosiEdgeColor_proper u b₁ a₂ h1 h2.symm (fun h => hne (Subtype.ext (by subst h; exact Sym2.eq_swap)))
  · rw [hosiEdgeColor_symm a₁ u]
    exact hosiEdgeColor_proper u a₁ b₂ h1.symm h2 (fun h => hne (Subtype.ext (by subst h; exact Sym2.eq_swap)))
  · rw [hosiEdgeColor_symm a₁ u, hosiEdgeColor_symm a₂ u]
    exact hosiEdgeColor_proper u a₁ a₂ h1.symm h2.symm (fun h => hne (Subtype.ext (by subst h; rfl)))

private lemma lineGraph_colorable_of_iso {G H : SimpleGraph (Fin 50)} (e : G ≃g H)
    {k : ℕ} (hH : H.lineGraph.Colorable k) : G.lineGraph.Colorable k := by
  obtain ⟨c⟩ := hH
  exact ⟨c.comp e.toCopy.toLineGraphEmbedding.toHom⟩

/-! ### Section 3: Finite ZMod 5 helper lemmas for Elkies's uniqueness proof -/

private lemma zmod5_eq : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  decide

private lemma zmod5_adj_iff (x y : ZMod 5) :
    (y = x + 1 ∨ y = x - 1) ↔ (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val := by
  decide +revert

private lemma zmod5_nonadj_iff (x y : ZMod 5) :
    (y = x + 2 ∨ y = x - 2) ↔ (x.val + 2) % 5 = y.val ∨ (y.val + 2) % 5 = x.val := by
  decide +revert

private lemma zmod5_bijection_affine :
    ∀ g : ZMod 5 → ZMod 5, Function.Injective g →
      (∀ x : ZMod 5, g (x + 1) = g x + 1 ∨ g (x + 1) = g x - 1) →
      ∃ (ε c : ZMod 5), (ε = 1 ∨ ε = 4) ∧ ∀ x : ZMod 5, g x = ε * x + c := by
  intro g hinj hstep
  have h01 := hstep 0
  have h12 := hstep 1
  have h23 := hstep 2
  have h34 := hstep 3
  rcases h01 with h01 | h01
  · refine ⟨1, g 0, Or.inl rfl, ?_⟩
    have h1 : g 1 = g 0 + 1 := by simpa using h01
    have h2 : g 2 = g 0 + 2 := by
      rcases h12 with h12 | h12
      · rw [show (2 : ZMod 5) = 1 + 1 by decide, h12, h1]; ring
      · exfalso; apply (show (2 : ZMod 5) ≠ 0 by decide)
        apply hinj; rw [show (2 : ZMod 5) = 1 + 1 by decide, h12, h1]; ring
    have h3 : g 3 = g 0 + 3 := by
      rcases h23 with h23 | h23
      · rw [show (3 : ZMod 5) = 2 + 1 by decide, h23, h2]; ring
      · exfalso; apply (show (3 : ZMod 5) ≠ 1 by decide)
        apply hinj; rw [show (3 : ZMod 5) = 2 + 1 by decide, h23, h2, h1]; ring
    have h4 : g 4 = g 0 + 4 := by
      rcases h34 with h34 | h34
      · rw [show (4 : ZMod 5) = 3 + 1 by decide, h34, h3]; ring
      · exfalso; apply (show (4 : ZMod 5) ≠ 2 by decide)
        apply hinj; rw [show (4 : ZMod 5) = 3 + 1 by decide, h34, h3, h2]; ring
    intro x
    rcases zmod5_eq x with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [h1]; ring
    · rw [h2]; ring
    · rw [h3]; ring
    · rw [h4]; ring
  · refine ⟨4, g 0, Or.inr rfl, ?_⟩
    have h1 : g 1 = g 0 - 1 := by simpa using h01
    have h2 : g 2 = g 0 - 2 := by
      rcases h12 with h12 | h12
      · exfalso; apply (show (2 : ZMod 5) ≠ 0 by decide)
        apply hinj; rw [show (2 : ZMod 5) = 1 + 1 by decide, h12, h1]; ring
      · rw [show (2 : ZMod 5) = 1 + 1 by decide, h12, h1]; ring
    have h3 : g 3 = g 0 - 3 := by
      rcases h23 with h23 | h23
      · exfalso; apply (show (3 : ZMod 5) ≠ 1 by decide)
        apply hinj; rw [show (3 : ZMod 5) = 2 + 1 by decide, h23, h2, h1]; ring
      · rw [show (3 : ZMod 5) = 2 + 1 by decide, h23, h2]; ring
    have h4 : g 4 = g 0 - 4 := by
      rcases h34 with h34 | h34
      · exfalso; apply (show (4 : ZMod 5) ≠ 2 by decide)
        apply hinj; rw [show (4 : ZMod 5) = 3 + 1 by decide, h34, h3, h2]; ring
      · rw [show (4 : ZMod 5) = 3 + 1 by decide, h34, h3]; ring
    have h4neg : (4 : ZMod 5) = -1 := by decide
    intro x
    rcases zmod5_eq x with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [h1, h4neg]; ring
    · rw [h2, h4neg]; ring
    · rw [h3, h4neg]; ring
    · rw [h4, h4neg]; ring

private lemma zmod5_no_fixed_affine {ε c : ZMod 5} (hε : ε = 1 ∨ ε = 4)
    (hfix : ∀ x : ZMod 5, ε * x + c ≠ x) : ε = 1 ∧ c ≠ 0 := by
  rcases hε with rfl | rfl
  · refine ⟨rfl, ?_⟩
    intro hc; exact hfix 0 (by simp [hc])
  · exfalso
    exact hfix (3 * c) (by
      have : (4 : ZMod 5) * (3 * c) + c = 3 * c := by
        have h10 : (10 : ZMod 5) = 0 := by decide
        calc (4 : ZMod 5) * (3 * c) + c = (10 : ZMod 5) * c + 3 * c := by ring
          _ = 3 * c := by rw [h10, zero_mul, zero_add]
      exact this)

private lemma zmod5_row_unique (r : ZMod 5 → ZMod 5) (h0 : r 0 = 0)
    (hinj : Function.Injective r)
    (hdiff : Function.Injective (fun j : ZMod 5 => r j - j)) :
    ∀ j : ZMod 5, r j = r 1 * j := by
  have h : ∀ (a b c d : ZMod 5),
      let r : ZMod 5 → ZMod 5 := fun j =>
        if j = 0 then 0 else if j = 1 then a else if j = 2 then b else if j = 3 then c else d
      (∀ x y : ZMod 5, r x = r y → x = y) →
      (∀ x y : ZMod 5, r x - x = r y - y → x = y) →
      ∀ j : ZMod 5, r j = a * j := by decide
  have hr : r = fun j =>
      if j = 0 then 0 else if j = 1 then r 1 else if j = 2 then r 2 else if j = 3 then r 3 else r 4 := by
    funext j; rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl
    · simp [h0]
    · simp [show (1 : ZMod 5) ≠ 0 by decide]
    · simp [show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide]
    · simp [show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide]
    · simp [show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]
  have hres := h (r 1) (r 2) (r 3) (r 4)
    (fun x y hxy => hinj (by rw [hr]; exact hxy))
    (fun x y hxy => hdiff (by dsimp only; rw [hr]; exact hxy))
  intro j
  have := hres j
  rwa [← hr] at this

private def mkP (b0 b1 b2 b3 b4 : Bool) : ZMod 5 → Bool :=
  fun i => if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else if i = 3 then b3 else b4

private lemma sum_32_of_rot (cnt : (ZMod 5 → Bool) → ℕ)
    (hcnt_rot : ∀ t : ZMod 5 → Bool, cnt (fun i => t (i + 1)) = cnt t) :
    ∑ t : ZMod 5 → Bool, cnt t =
      cnt (mkP true true true true true) + cnt (mkP false false false false false) +
      5 * cnt (mkP true true true true false) + 5 * cnt (mkP false false false false true) +
      5 * cnt (mkP true true true false false) + 5 * cnt (mkP false false false true true) +
      5 * cnt (mkP true true false true false) + 5 * cnt (mkP false false true false true) := by
  have hrot_step : ∀ b0 b1 b2 b3 b4, cnt (mkP b1 b2 b3 b4 b0) = cnt (mkP b0 b1 b2 b3 b4) := by
    intro b0 b1 b2 b3 b4
    have : mkP b1 b2 b3 b4 b0 = fun i => mkP b0 b1 b2 b3 b4 (i + 1) := by
      funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [this, hcnt_rot]
  have hbij : (∑ t : ZMod 5 → Bool, cnt t) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, cnt (mkP b0 b1 b2 b3 b4) := by
    let e : (ZMod 5 → Bool) ≃ Bool × Bool × Bool × Bool × Bool :=
      { toFun := fun t => (t 0, t 1, t 2, t 3, t 4)
        invFun := fun ⟨b0, b1, b2, b3, b4⟩ => mkP b0 b1 b2 b3 b4
        left_inv := fun t => by funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type]
    rfl
  rw [hbij]
  simp only [Fintype.sum_bool]
  have r1 : cnt (mkP true true true false true) = cnt (mkP true true true true false) := by rw [hrot_step]
  have r2 : cnt (mkP true true false true true) = cnt (mkP true true true true false) := by rw [hrot_step, r1]
  have r3 : cnt (mkP true false true true true) = cnt (mkP true true true true false) := by rw [hrot_step, r2]
  have r4 : cnt (mkP false true true true true) = cnt (mkP true true true true false) := by rw [hrot_step, r3]
  have s1 : cnt (mkP false false false true false) = cnt (mkP false false false false true) := by rw [hrot_step]
  have s2 : cnt (mkP false false true false false) = cnt (mkP false false false false true) := by rw [hrot_step, s1]
  have s3 : cnt (mkP false true false false false) = cnt (mkP false false false false true) := by rw [hrot_step, s2]
  have s4 : cnt (mkP true false false false false) = cnt (mkP false false false false true) := by rw [hrot_step, s3]
  have a1 : cnt (mkP true true false false true) = cnt (mkP true true true false false) := by rw [hrot_step]
  have a2 : cnt (mkP true false false true true) = cnt (mkP true true true false false) := by rw [hrot_step, a1]
  have a3 : cnt (mkP false false true true true) = cnt (mkP true true true false false) := by rw [hrot_step, a2]
  have a4 : cnt (mkP false true true true false) = cnt (mkP true true true false false) := by rw [hrot_step, a3]
  have b1 : cnt (mkP false false true true false) = cnt (mkP false false false true true) := by rw [hrot_step]
  have b2 : cnt (mkP false true true false false) = cnt (mkP false false false true true) := by rw [hrot_step, b1]
  have b3 : cnt (mkP true true false false false) = cnt (mkP false false false true true) := by rw [hrot_step, b2]
  have b4 : cnt (mkP true false false false true) = cnt (mkP false false false true true) := by rw [hrot_step, b3]
  have c1 : cnt (mkP true false true false true) = cnt (mkP true true false true false) := by rw [hrot_step]
  have c2 : cnt (mkP false true false true true) = cnt (mkP true true false true false) := by rw [hrot_step, c1]
  have c3 : cnt (mkP true false true true false) = cnt (mkP true true false true false) := by rw [hrot_step, c2]
  have c4 : cnt (mkP false true true false true) = cnt (mkP true true false true false) := by rw [hrot_step, c3]
  have d1 : cnt (mkP false true false true false) = cnt (mkP false false true false true) := by rw [hrot_step]
  have d2 : cnt (mkP true false true false false) = cnt (mkP false false true false true) := by rw [hrot_step, d1]
  have d3 : cnt (mkP false true false false true) = cnt (mkP false false true false true) := by rw [hrot_step, d2]
  have d4 : cnt (mkP true false false true false) = cnt (mkP false false true false true) := by rw [hrot_step, d3]
  rw [r1, r2, r3, r4, s1, s2, s3, s4, a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3, d4]
  ring

/-! ### Section 4: Uniqueness of SRG(50, 7, 0, 1) (Elkies's 5-cycle counting proof) -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private lemma srg50_iso_hosi (G : SimpleGraph (Fin 50)) [DecidableRel G.Adj]
    (hG : G.IsSRGWith 50 7 0 1) : Nonempty (G ≃g HoSi) := by
  -- 4a. Basic girth-5 and diameter-2 properties
  have hmemN : ∀ {u v : Fin 50}, v ∈ G.neighborFinset u ↔ G.Adj u v :=
    fun {u v} => SimpleGraph.mem_neighborFinset G u v
  have hdeg : ∀ v : Fin 50, (G.neighborFinset v).card = 7 := fun v => hG.regular v
  have hno_tri : ∀ {u v w : Fin 50}, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
    intro u v w huv hvw huw
    have h0 := hG.of_adj u w huw
    have hmem : v ∈ G.commonNeighbors u w := ⟨huv, hvw.symm⟩
    have hpos : 0 < Fintype.card (G.commonNeighbors u w) := Fintype.card_pos_iff.mpr ⟨⟨v, hmem⟩⟩
    omega
  have huniq : ∀ {u v : Fin 50}, u ≠ v → ¬ G.Adj u v → ∃! w : Fin 50, G.Adj u w ∧ G.Adj v w := by
    intro u v hne hna
    have h1 := hG.of_not_adj hne hna
    rw [Fintype.card_eq_one_iff] at h1
    obtain ⟨⟨w, hw⟩, hwu⟩ := h1
    refine ⟨w, hw, fun y hy => ?_⟩
    exact congrArg Subtype.val (hwu ⟨y, hy⟩)
  have hcommon_uniq : ∀ {a b x y : Fin 50}, a ≠ b →
      G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y := by
    intro a b x y hab hax hbx hay hby
    by_cases hadj : G.Adj a b
    · exact absurd hbx (hno_tri hadj.symm hax)
    · obtain ⟨w, _, hw⟩ := huniq hab hadj
      exact (hw x ⟨hax, hbx⟩).trans (hw y ⟨hay, hby⟩).symm
  have hno_C4 : ∀ {a b c d : Fin 50}, a ≠ c → b ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a := by
    intro a b c d hac hbd hab hbc hcd hda
    exact hbd (hcommon_uniq hac hab hbc.symm hda.symm hcd)
  -- 4b. Construct an initial 5-cycle p : ZMod 5 → Fin 50
  have h_exists_c5 : ∃ p : ZMod 5 → Fin 50, Function.Injective p ∧
      ∀ x y : ZMod 5, G.Adj (p x) (p y) ↔ y = x + 1 ∨ y = x - 1 := by
    let p0 : Fin 50 := 0
    have hp1_ex : (G.neighborFinset p0).Nonempty := Finset.card_pos.mp (by rw [hdeg]; omega)
    obtain ⟨p1, hp1⟩ := hp1_ex
    rw [SimpleGraph.mem_neighborFinset] at hp1
    have hp2_ex : ((G.neighborFinset p1).erase p0).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (hmemN.mpr hp1.symm), hdeg]; omega)
    obtain ⟨p2, hp2⟩ := hp2_ex
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp2
    have hp3_ex : ((G.neighborFinset p2).erase p1).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (hmemN.mpr hp2.2.symm), hdeg]; omega)
    obtain ⟨p3, hp3⟩ := hp3_ex
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp3
    have hp02 : p0 ≠ p2 := hp2.1.symm
    have hp13 : p1 ≠ p3 := hp3.1.symm
    have hp03_ne : p0 ≠ p3 := fun h => by subst h; exact hno_tri hp1 hp2.2 hp3.2.symm
    have hp03_na : ¬ G.Adj p0 p3 := fun h => hno_C4 hp02 hp13 hp1 hp2.2 hp3.2 h.symm
    obtain ⟨p4, ⟨hp04, hp34⟩, _⟩ := huniq hp03_ne hp03_na
    have hp14 : p1 ≠ p4 := fun h => by subst h; exact hno_tri hp2.2 hp3.2 hp34.symm
    have hp24 : p2 ≠ p4 := fun h => by subst h; exact hno_tri hp1 hp2.2 hp04
    let p : ZMod 5 → Fin 50 := fun x =>
      if x = 0 then p0 else if x = 1 then p1 else if x = 2 then p2 else if x = 3 then p3 else p4
    have hp_val : p 0 = p0 ∧ p 1 = p1 ∧ p 2 = p2 ∧ p 3 = p3 ∧ p 4 = p4 := by
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [p, show (1 : ZMod 5) ≠ 0 by decide]
      · simp [p, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide]
      · simp [p, show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide]
      · simp [p, show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]
    have hp_adj_cyc : ∀ x : ZMod 5, G.Adj (p x) (p (x + 1)) := by
      intro x; rcases zmod5_eq x with rfl | rfl | rfl | rfl | rfl
      · rw [zero_add, hp_val.1, hp_val.2.1]; exact hp1
      · rw [show (1 : ZMod 5) + 1 = 2 by decide, hp_val.2.1, hp_val.2.2.1]; exact hp2.2
      · rw [show (2 : ZMod 5) + 1 = 3 by decide, hp_val.2.2.1, hp_val.2.2.2.1]; exact hp3.2
      · rw [show (3 : ZMod 5) + 1 = 4 by decide, hp_val.2.2.2.1, hp_val.2.2.2.2]; exact hp34
      · rw [show (4 : ZMod 5) + 1 = 0 by decide, hp_val.2.2.2.2, hp_val.1]; exact hp04.symm
    have hp_inj : Function.Injective p := by
      intro x y hxy
      rcases zmod5_eq x with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_eq y with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [hp_val] at hxy
      all_goals try rfl
      all_goals first
        | exact absurd hxy hp1.ne | exact absurd hxy.symm hp1.ne
        | exact absurd hxy hp2.2.ne | exact absurd hxy.symm hp2.2.ne
        | exact absurd hxy hp3.2.ne | exact absurd hxy.symm hp3.2.ne
        | exact absurd hxy hp34.ne | exact absurd hxy.symm hp34.ne
        | exact absurd hxy hp04.ne | exact absurd hxy.symm hp04.ne
        | exact absurd hxy hp02 | exact absurd hxy.symm hp02
        | exact absurd hxy hp13 | exact absurd hxy.symm hp13
        | exact absurd hxy hp03_ne | exact absurd hxy.symm hp03_ne
        | exact absurd hxy hp14 | exact absurd hxy.symm hp14
        | exact absurd hxy hp24 | exact absurd hxy.symm hp24
    refine ⟨p, hp_inj, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hna
      have hxy_ne : x ≠ y := fun h0 => by subst h0; exact G.ne_of_adj h rfl
      have hcase : y = x + 2 ∨ y = x - 2 := by
        have : ∀ a b : ZMod 5, a ≠ b → ¬ (b = a + 1 ∨ b = a - 1) → b = a + 2 ∨ b = a - 2 := by decide
        exact this x y hxy_ne hna
      rcases hcase with rfl | rfl
      · exact hno_tri (hp_adj_cyc x) (hp_adj_cyc (x + 1)) (by rwa [show x + 1 + 1 = x + 2 by ring])
      · have h1 := hp_adj_cyc (x - 2)
        have h2 := hp_adj_cyc (x - 1)
        have heq1 : x - 2 + 1 = x - 1 := by ring
        have heq2 : x - 1 + 1 = x := by ring
        rw [heq1] at h1; rw [heq2] at h2
        exact hno_tri h1 h2 h.symm
    · rcases h with rfl | rfl
      · exact hp_adj_cyc x
      · have := hp_adj_cyc (x - 1)
        rw [sub_add_cancel] at this
        exact this.symm
  obtain ⟨p, hp_inj, hp_adj⟩ := h_exists_c5
  -- 4c. Partition V into A (25 vertices) and B (25 vertices), each 2-regular internally and 5-regular across
  let P0 : Finset (Fin 50) := Finset.univ.image p
  let fiber (x : ZMod 5) : Finset (Fin 50) := G.neighborFinset (p x) \ P0
  have hfiber_disj : ∀ x y : ZMod 5, x ≠ y → Disjoint (fiber x) (fiber y) := by
    intro x y hxy
    rw [Finset.disjoint_left]
    intro q hqx hqy
    simp only [fiber, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hqx hqy
    by_cases hadj : G.Adj (p x) (p y)
    · exact hno_tri hadj hqy.1 hqx.1
    · have hcase : y = x + 2 ∨ y = x - 2 := by
        have : ∀ a b : ZMod 5, a ≠ b → ¬ (b = a + 1 ∨ b = a - 1) → b = a + 2 ∨ b = a - 2 := by decide
        exact this x y hxy (fun h => hadj ((hp_adj x y).mpr h))
      rcases hcase with rfl | rfl
      · have h1 : G.Adj (p x) (p (x + 1)) := (hp_adj x (x + 1)).mpr (Or.inl rfl)
        have h2 : G.Adj (p (x + 2)) (p (x + 1)) :=
          ((hp_adj (x + 1) (x + 2)).mpr (Or.inl (by ring))).symm
        have heq := hcommon_uniq (fun h => hxy (hp_inj h)) hqx.1 hqy.1 h1 h2
        exact hqx.2 (heq ▸ Finset.mem_image_of_mem p (Finset.mem_univ (x + 1)))
      · have h1 : G.Adj (p x) (p (x - 1)) := (hp_adj x (x - 1)).mpr (Or.inr rfl)
        have h2 : G.Adj (p (x - 2)) (p (x - 1)) :=
          (hp_adj (x - 2) (x - 1)).mpr (Or.inl (by ring))
        have heq := hcommon_uniq (fun h => hxy (hp_inj h)) hqx.1 hqy.1 h1 h2
        exact hqx.2 (heq ▸ Finset.mem_image_of_mem p (Finset.mem_univ (x - 1)))
  have hfiber_card : ∀ x : ZMod 5, (fiber x).card = 5 := by
    intro x
    have hinter : G.neighborFinset (p x) ∩ P0 = {p (x + 1), p (x - 1)} := by
      ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, P0, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hadj, y, rfl⟩
        rcases (hp_adj x y).mp hadj with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨(hp_adj x _).mpr (Or.inl rfl), x + 1, rfl⟩
        · exact ⟨(hp_adj x _).mpr (Or.inr rfl), x - 1, rfl⟩
    have hne : p (x + 1) ≠ p (x - 1) := fun h => by
      have := hp_inj h
      have h0 : ∀ a : ZMod 5, a + 1 ≠ a - 1 := by decide
      exact h0 x this
    have hc : (G.neighborFinset (p x) ∩ P0).card = 2 := by
      rw [hinter, Finset.card_pair hne]
    have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset (p x)) P0
    rw [hdeg, hc] at hs
    exact Nat.add_right_cancel hs
  let B : Finset (Fin 50) := Finset.univ.biUnion fiber
  let A : Finset (Fin 50) := Finset.univ \ B
  have hB_card : B.card = 25 := by
    rw [Finset.card_biUnion (fun x _ y _ hxy => hfiber_disj x y hxy)]
    simp [hfiber_card]
  have hA_card : A.card = 25 := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 50)) B
    simp [hB_card] at this
    exact this
  have hP0_sub_A : P0 ⊆ A := by
    intro v hv
    simp only [A, Finset.mem_sdiff, Finset.mem_univ, true_and, B, Finset.mem_biUnion, fiber, not_exists]
    intro x hmem
    exact hmem.2 hv
  have hAB_part : ∀ v : Fin 50, v ∈ A ↔ v ∉ B := by
    intro v; simp [A]
  have hdegB_in_B : ∀ q ∈ B, (G.neighborFinset q ∩ B).card = 2 := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨x, _, hqx⟩ := hq
    have hq_adj_px : G.Adj (p x) q := (hmemN.mp (Finset.mem_sdiff.mp hqx).1)
    have hq_not_P0 : q ∉ P0 := (Finset.mem_sdiff.mp hqx).2
    have hq_uniq_P0 : ∀ y : ZMod 5, G.Adj (p y) q → y = x := by
      intro y hy
      by_contra hyx
      have hmem : q ∈ fiber y := Finset.mem_sdiff.mpr ⟨hmemN.mpr hy, hq_not_P0⟩
      exact Finset.disjoint_left.mp (hfiber_disj y x hyx) hmem hqx
    have hex_w : ∀ y : ZMod 5, (y = x + 2 ∨ y = x - 2) →
        ∃! w : Fin 50, G.Adj q w ∧ w ∈ fiber y := by
      intro y hy
      have hpy_ne : q ≠ p y := fun h => hq_not_P0 (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ y))
      have hpy_na : ¬ G.Adj q (p y) := fun h => by
        have hEq := hq_uniq_P0 y h.symm
        have hne := (by decide : ∀ a : ZMod 5, a + 2 ≠ a ∧ a - 2 ≠ a) x
        rcases hy with rfl | rfl
        · exact hne.1 hEq
        · exact hne.2 hEq
      obtain ⟨w, ⟨hqw, hpyw⟩, hwu⟩ := huniq hpy_ne hpy_na
      have hw_not_P0 : w ∉ P0 := by
        intro hwP0
        rw [Finset.mem_image] at hwP0
        obtain ⟨z, _, rfl⟩ := hwP0
        have hzx : z = x := hq_uniq_P0 z hqw.symm
        rw [hzx] at hpyw
        have := (hp_adj y x).mp hpyw
        rcases hy with rfl | rfl
        · exact (by decide : ∀ a : ZMod 5, ¬ (a = a + 2 + 1 ∨ a = a + 2 - 1)) x this
        · exact (by decide : ∀ a : ZMod 5, ¬ (a = a - 2 + 1 ∨ a = a - 2 - 1)) x this
      refine ⟨w, ⟨hqw, Finset.mem_sdiff.mpr ⟨hmemN.mpr hpyw, hw_not_P0⟩⟩, ?_⟩
      intro w' ⟨hqw', hw'f⟩
      exact hwu w' ⟨hqw', hmemN.mp (Finset.mem_sdiff.mp hw'f).1⟩
    obtain ⟨w1, ⟨hqw1, hw1f⟩, hw1u⟩ := hex_w (x + 2) (Or.inl rfl)
    obtain ⟨w2, ⟨hqw2, hw2f⟩, hw2u⟩ := hex_w (x - 2) (Or.inr rfl)
    have hw12 : w1 ≠ w2 := fun h => by
      subst h
      have hne : x + 2 ≠ x - 2 := (by decide : ∀ a : ZMod 5, a + 2 ≠ a - 2) x
      exact Finset.disjoint_left.mp (hfiber_disj _ _ hne) hw1f hw2f
    have hset : G.neighborFinset q ∩ B = {w1, w2} := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hqw, hwB⟩
        rw [Finset.mem_biUnion] at hwB
        obtain ⟨y, _, hwy⟩ := hwB
        have hpyw : G.Adj (p y) w := hmemN.mp (Finset.mem_sdiff.mp hwy).1
        have hyx : y ≠ x := fun h => by subst h; exact hno_tri hq_adj_px hqw hpyw
        have hy_na : ¬ (y = x + 1 ∨ y = x - 1) := by
          intro hxy1
          have hpxpy : G.Adj (p x) (p y) := (hp_adj x y).mpr hxy1
          have hqpy : q ≠ p y := fun h => hq_not_P0 (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ y))
          have hpxw : p x ≠ w := fun h => (Finset.mem_sdiff.mp hwy).2 (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ x))
          exact hno_C4 hpxw hqpy.symm hpxpy hpyw hqw.symm hq_adj_px.symm
        have hcase : y = x + 2 ∨ y = x - 2 :=
          (by decide : ∀ a b : ZMod 5, b ≠ a → ¬ (b = a + 1 ∨ b = a - 1) → b = a + 2 ∨ b = a - 2) x y hyx hy_na
        rcases hcase with rfl | rfl
        · exact Or.inl (hw1u w ⟨hqw, hwy⟩)
        · exact Or.inr (hw2u w ⟨hqw, hwy⟩)
      · rintro (rfl | rfl)
        · exact ⟨hqw1, Finset.mem_biUnion.mpr ⟨x + 2, Finset.mem_univ _, hw1f⟩⟩
        · exact ⟨hqw2, Finset.mem_biUnion.mpr ⟨x - 2, Finset.mem_univ _, hw2f⟩⟩
    rw [hset, Finset.card_pair hw12]
  have hdegB_in_A : ∀ q ∈ B, (G.neighborFinset q ∩ A).card = 5 := by
    intro q hq
    have hdisj : Disjoint (G.neighborFinset q ∩ A) (G.neighborFinset q ∩ B) := by
      rw [Finset.disjoint_left]; intro v hvA hvB
      exact (hAB_part v).mp (Finset.mem_inter.mp hvA).2 (Finset.mem_inter.mp hvB).2
    have hunion : (G.neighborFinset q ∩ A) ∪ (G.neighborFinset q ∩ B) = G.neighborFinset q := by
      ext v; simp [hAB_part]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hdeg, hdegB_in_B q hq] at hc
    omega
  have hdegA_in_B : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = 5 := by
    intro a ha
    by_cases haP : a ∈ P0
    · rw [Finset.mem_image] at haP
      obtain ⟨x, _, rfl⟩ := haP
      have heq : G.neighborFinset (p x) ∩ B = fiber x := by
        ext v
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, B, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hav, y, hvy⟩
          have hnotP : v ∉ P0 := (Finset.mem_sdiff.mp hvy).2
          exact Finset.mem_sdiff.mpr ⟨hmemN.mpr hav, hnotP⟩
        · intro hvx
          exact ⟨hmemN.mp (Finset.mem_sdiff.mp hvx).1, x, hvx⟩
      rw [heq, hfiber_card]
    · have hna_P0 : ∀ x : ZMod 5, ¬ G.Adj (p x) a := by
        intro x hadj
        have hmem : a ∈ fiber x := Finset.mem_sdiff.mpr ⟨hmemN.mpr hadj, haP⟩
        exact (hAB_part a).mp ha (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hmem⟩)
      have hex_f : ∀ x : ZMod 5, ∃! w : Fin 50, G.Adj a w ∧ w ∈ fiber x := by
        intro x
        have hne : a ≠ p x := fun h => haP (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ x))
        obtain ⟨w, ⟨haw, hpxw⟩, hwu⟩ := huniq hne (fun h => hna_P0 x h.symm)
        have hw_not_P0 : w ∉ P0 := by
          intro hwP
          rw [Finset.mem_image] at hwP
          obtain ⟨y, _, rfl⟩ := hwP
          exact hna_P0 y haw.symm
        refine ⟨w, ⟨haw, Finset.mem_sdiff.mpr ⟨hmemN.mpr hpxw, hw_not_P0⟩⟩, ?_⟩
        intro w' ⟨haw', hw'f⟩
        exact hwu w' ⟨haw', hmemN.mp (Finset.mem_sdiff.mp hw'f).1⟩
      choose wf hwf hwf_u using hex_f
      have hwf_inj : Function.Injective wf := by
        intro x y hxy
        by_contra hne
        exact Finset.disjoint_left.mp (hfiber_disj x y hne) (hwf x).2 (hxy ▸ (hwf y).2)
      have heq : G.neighborFinset a ∩ B = Finset.univ.image wf := by
        ext w
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨haw, hwB⟩
          rw [Finset.mem_biUnion] at hwB
          obtain ⟨x, _, hwx⟩ := hwB
          exact ⟨x, (hwf_u x w ⟨haw, hwx⟩).symm⟩
        · rintro ⟨x, rfl⟩
          exact ⟨(hwf x).1, Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, (hwf x).2⟩⟩
      rw [heq, Finset.card_image_of_injective _ hwf_inj]
      simp
  have hdegA_in_A : ∀ a ∈ A, (G.neighborFinset a ∩ A).card = 2 := by
    intro a ha
    have hdisj : Disjoint (G.neighborFinset a ∩ A) (G.neighborFinset a ∩ B) := by
      rw [Finset.disjoint_left]; intro v hvA hvB
      exact (hAB_part v).mp (Finset.mem_inter.mp hvA).2 (Finset.mem_inter.mp hvB).2
    have hunion : (G.neighborFinset a ∩ A) ∪ (G.neighborFinset a ∩ B) = G.neighborFinset a := by
      ext v; simp [hAB_part]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, hdeg, hdegA_in_B a ha] at hc
    omega
  -- 4d. Elkies's ordered 5-cycle counting -> every 3-edge path in A (resp. B) closes to a 5-cycle in A (resp. B)
  let IsC5 (c : ZMod 5 → Fin 50) : Prop :=
    (∀ i : ZMod 5, G.Adj (c i) (c (i + 1))) ∧ (∀ i : ZMod 5, c i ≠ c (i + 2))
  let C5 : Finset (ZMod 5 → Fin 50) := Finset.univ.filter IsC5
  -- Bijection between 3-edge non-backtracking paths (v0, v1, v2, v3) and C5
  let IsP3 (q : Fin 50 × Fin 50 × Fin 50 × Fin 50) : Prop :=
    G.Adj q.1 q.2.1 ∧ G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧
      q.2.2.1 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1
  have hP3_uniq_c5 : ∀ q : Fin 50 × Fin 50 × Fin 50 × Fin 50, IsP3 q →
      ∃! c : ZMod 5 → Fin 50, IsC5 c ∧ c 0 = q.1 ∧ c 1 = q.2.1 ∧ c 2 = q.2.2.1 ∧ c 3 = q.2.2.2 := by
    intro ⟨v0, v1, v2, v3⟩ ⟨h01, h12, h23, h20, h31⟩
    have h03_ne : v0 ≠ v3 := fun h => by subst h; exact hno_tri h01 h12 h23.symm
    have h03_na : ¬ G.Adj v0 v3 := fun h => hno_C4 h20.symm h31.symm h01 h12 h23 h.symm
    obtain ⟨v4, ⟨h04, h34⟩, hv4u⟩ := huniq h03_ne h03_na
    let c : ZMod 5 → Fin 50 := fun i =>
      if i = 0 then v0 else if i = 1 then v1 else if i = 2 then v2 else if i = 3 then v3 else v4
    have hc_val : c 0 = v0 ∧ c 1 = v1 ∧ c 2 = v2 ∧ c 3 = v3 ∧ c 4 = v4 := by
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · simp [c, show (1 : ZMod 5) ≠ 0 by decide]
      · simp [c, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide]
      · simp [c, show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide]
      · simp [c, show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]
    have hc_is : IsC5 c := by
      constructor
      · intro i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl
        · rw [zero_add, hc_val.1, hc_val.2.1]; exact h01
        · rw [show (1 : ZMod 5) + 1 = 2 by decide, hc_val.2.1, hc_val.2.2.1]; exact h12
        · rw [show (2 : ZMod 5) + 1 = 3 by decide, hc_val.2.2.1, hc_val.2.2.2.1]; exact h23
        · rw [show (3 : ZMod 5) + 1 = 4 by decide, hc_val.2.2.2.1, hc_val.2.2.2.2]; exact h34
        · rw [show (4 : ZMod 5) + 1 = 0 by decide, hc_val.2.2.2.2, hc_val.1]; exact h04.symm
      · intro i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl
        · rw [zero_add, hc_val.1, hc_val.2.2.1]; exact h20.symm
        · rw [show (1 : ZMod 5) + 2 = 3 by decide, hc_val.2.1, hc_val.2.2.2.1]; exact h31.symm
        · rw [show (2 : ZMod 5) + 2 = 4 by decide, hc_val.2.2.1, hc_val.2.2.2.2]; intro h; exact hno_tri h01 h12 (h ▸ h04)
        · rw [show (3 : ZMod 5) + 2 = 0 by decide, hc_val.2.2.2.1, hc_val.1]; exact h03_ne.symm
        · rw [show (4 : ZMod 5) + 2 = 1 by decide, hc_val.2.2.2.2, hc_val.2.1]; intro h; exact hno_tri h12 h23 (h ▸ h34.symm)
    refine ⟨c, ⟨hc_is, hc_val.1, hc_val.2.1, hc_val.2.2.1, hc_val.2.2.2.1⟩, ?_⟩
    intro c' ⟨hc', h0', h1', h2', h3'⟩
    have h4' : c' 4 = v4 := hv4u (c' 4) ⟨by
      have := hc'.1 4
      rw [show (4 : ZMod 5) + 1 = 0 by decide, h0'] at this
      exact this.symm, by
      have := hc'.1 3
      rw [show (3 : ZMod 5) + 1 = 4 by decide, h3'] at this
      exact this⟩
    funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl
    · rw [h0', hc_val.1]
    · rw [h1', hc_val.2.1]
    · rw [h2', hc_val.2.2.1]
    · rw [h3', hc_val.2.2.2.1]
    · rw [h4', hc_val.2.2.2.2]
  -- Helper: count C5 elements whose first 4 vertices lie in S0, S1, S2, S3
  have hcount_pat4 : ∀ (S0 S1 S2 S3 : Finset (Fin 50)) (d1 d2 d3 : ℕ),
      (∀ v ∈ S0, (G.neighborFinset v ∩ S1).card = d1) →
      (∀ v0 ∈ S0, ∀ v1 ∈ G.neighborFinset v0 ∩ S1, ((G.neighborFinset v1 \ {v0}) ∩ S2).card = d2) →
      (∀ v0 ∈ S0, ∀ v1 ∈ G.neighborFinset v0 ∩ S1, ∀ v2 ∈ (G.neighborFinset v1 \ {v0}) ∩ S2,
        ((G.neighborFinset v2 \ {v1}) ∩ S3).card = d3) →
      (C5.filter (fun c => c 0 ∈ S0 ∧ c 1 ∈ S1 ∧ c 2 ∈ S2 ∧ c 3 ∈ S3)).card =
        S0.card * d1 * d2 * d3 := by
    intro S0 S1 S2 S3 d1 d2 d3 hd1 hd2 hd3
    let Q := S0.sigma fun v0 => (G.neighborFinset v0 ∩ S1).sigma fun v1 =>
      ((G.neighborFinset v1 \ {v0}) ∩ S2).sigma fun v2 => (G.neighborFinset v2 \ {v1}) ∩ S3
    have hQ_card : Q.card = S0.card * d1 * d2 * d3 := by
      simp only [Q, Finset.card_sigma]
      have h1 : ∀ v0 ∈ S0, ∑ v1 ∈ G.neighborFinset v0 ∩ S1,
          ∑ v2 ∈ (G.neighborFinset v1 \ {v0}) ∩ S2, ((G.neighborFinset v2 \ {v1}) ∩ S3).card = d1 * d2 * d3 := by
        intro v0 hv0
        have h2 : ∀ v1 ∈ G.neighborFinset v0 ∩ S1,
            ∑ v2 ∈ (G.neighborFinset v1 \ {v0}) ∩ S2, ((G.neighborFinset v2 \ {v1}) ∩ S3).card = d2 * d3 := by
          intro v1 hv1
          rw [Finset.sum_congr rfl (fun v2 hv2 => hd3 v0 hv0 v1 hv1 v2 hv2), Finset.sum_const,
            hd2 v0 hv0 v1 hv1, smul_eq_mul]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, hd1 v0 hv0, smul_eq_mul, mul_assoc]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
    rw [← hQ_card]
    refine Finset.card_bij (fun c _ => ⟨c 0, ⟨c 1, ⟨c 2, c 3⟩⟩⟩) ?_ ?_ ?_
    · intro c hc
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨⟨hadj, hne2⟩, h0, h1, h2, h3⟩ := hc
      simp only [Q, Finset.mem_sigma, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      refine ⟨h0, ⟨hadj 0, h1⟩, ⟨⟨hadj 1, (hne2 0).symm⟩, h2⟩, ⟨hadj 2, (hne2 1).symm⟩, h3⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have h0 : c₁ 0 = c₂ 0 := congrArg Sigma.fst heq
      have h1 : c₁ 1 = c₂ 1 := by
        have := congrArg (fun x : Σ _ : Fin 50, Σ _ : Fin 50, Σ _ : Fin 50, Fin 50 => x.2.1) heq
        exact this
      have h2 : c₁ 2 = c₂ 2 := by
        have := congrArg (fun x : Σ _ : Fin 50, Σ _ : Fin 50, Σ _ : Fin 50, Fin 50 => x.2.2.1) heq
        exact this
      have h3 : c₁ 3 = c₂ 3 := by
        have := congrArg (fun x : Σ _ : Fin 50, Σ _ : Fin 50, Σ _ : Fin 50, Fin 50 => x.2.2.2) heq
        exact this
      have hp3 : IsP3 (c₁ 0, c₁ 1, c₁ 2, c₁ 3) :=
        ⟨hc₁.1.1 0, hc₁.1.1 1, hc₁.1.1 2, (hc₁.1.2 0).symm, (hc₁.1.2 1).symm⟩
      obtain ⟨c0, _, hc0u⟩ := hP3_uniq_c5 _ hp3
      exact (hc0u c₁ ⟨hc₁.1, rfl, rfl, rfl, rfl⟩).trans
        (hc0u c₂ ⟨hc₂.1, h0.symm, h1.symm, h2.symm, h3.symm⟩).symm
    · intro ⟨v0, ⟨v1, ⟨v2, v3⟩⟩⟩ hq
      simp only [Q, Finset.mem_sigma, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset] at hq
      obtain ⟨hv0, ⟨h01, hv1⟩, ⟨⟨h12, h20⟩, hv2⟩, ⟨h23, h31⟩, hv3⟩ := hq
      obtain ⟨c, ⟨hc, h0, h1, h2, h3⟩, _⟩ := hP3_uniq_c5 (v0, v1, v2, v3) ⟨h01, h12, h23, h20, h31⟩
      refine ⟨c, ?_, ?_⟩
      · simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hc, h0.symm ▸ hv0, h1.symm ▸ hv1, h2.symm ▸ hv2, h3.symm ▸ hv3⟩
      · simp [h0, h1, h2, h3]
  -- Count by ZMod 5 → Bool pattern
  let pat (c : ZMod 5 → Fin 50) : ZMod 5 → Bool := fun i => decide (c i ∈ A)
  let cnt (t : ZMod 5 → Bool) : ℕ := (C5.filter (fun c => pat c = t)).card
  have hcnt_rot : ∀ t : ZMod 5 → Bool, cnt (fun i => t (i + 1)) = cnt t := by
    intro t
    have hi41 : ∀ i : ZMod 5, i + 4 + 1 = i := by decide
    have hi14 : ∀ i : ZMod 5, i + 1 + 4 = i := by decide
    refine Finset.card_bij (fun c _ => fun i => c (i + 4)) ?_ ?_ ?_
    · intro c hc
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · have := hc.1.1 (i + 4); rwa [show i + 4 + 1 = i + 1 + 4 by ring] at this
      · have := hc.1.2 (i + 4); rwa [show i + 4 + 2 = i + 2 + 4 by ring] at this
      · funext i
        have := congrFun hc.2 (i + 4)
        simpa [pat, hi41 i] using this
    · intro c₁ _ c₂ _ heq
      funext i
      have := congrFun heq (i + 1)
      simpa [hi14 i] using this
    · intro c hc
      refine ⟨fun i => c (i + 1), ?_, by funext i; simp [hi41 i]⟩
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · have := hc.1.1 (i + 1); rwa [show i + 1 + 1 = i + 1 + 1 by rfl] at this
      · have := hc.1.2 (i + 1); rwa [show i + 1 + 2 = i + 2 + 1 by ring] at this
      · funext i; exact congrFun hc.2 (i + 1)
  have hC5_card : C5.card = 12600 := by
    have h := hcount_pat4 Finset.univ Finset.univ Finset.univ Finset.univ 7 6 6
      (fun v _ => by simp [hdeg])
      (fun v0 _ v1 hv1 => by
        simp only [Finset.inter_univ, Finset.sdiff_singleton_eq_erase] at hv1 ⊢
        rw [Finset.card_erase_of_mem (hmemN.mpr (hmemN.mp hv1).symm), hdeg])
      (fun _ _ v1 _ v2 hv2 => by
        have hv2' : G.Adj v1 v2 := hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1
        simp only [Finset.inter_univ, Finset.sdiff_singleton_eq_erase]
        rw [Finset.card_erase_of_mem (hmemN.mpr hv2'.symm), hdeg])
    have heq : C5.filter (fun c => c 0 ∈ (Finset.univ : Finset (Fin 50)) ∧ c 1 ∈ Finset.univ ∧
        c 2 ∈ Finset.univ ∧ c 3 ∈ Finset.univ) = C5 := by ext c; simp
    rw [heq] at h
    simpa using h
  -- Helper: split 4-vertex pattern into (last = true) + (last = false)
  have hsplit4 : ∀ (b0 b1 b2 b3 : Bool),
      cnt (mkP b0 b1 b2 b3 true) + cnt (mkP b0 b1 b2 b3 false) =
      (C5.filter (fun c => c 0 ∈ (if b0 then A else B) ∧ c 1 ∈ (if b1 then A else B) ∧
        c 2 ∈ (if b2 then A else B) ∧ c 3 ∈ (if b3 then A else B))).card := by
    intro b0 b1 b2 b3
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext c
      simp only [Finset.mem_union, Finset.mem_filter]
      have hmem : ∀ (v : Fin 50) (b : Bool), decide (v ∈ A) = b ↔ v ∈ (if b then A else B) := by
        intro v b; cases b <;> simp [hAB_part]
      constructor
      · rintro (⟨hc, hp⟩ | ⟨hc, hp⟩) <;> refine ⟨hc, ?_, ?_, ?_, ?_⟩
        · exact (hmem _ _).mp (congrFun hp 0)
        · exact (hmem _ _).mp (congrFun hp 1)
        · exact (hmem _ _).mp (congrFun hp 2)
        · exact (hmem _ _).mp (congrFun hp 3)
        · exact (hmem _ _).mp (congrFun hp 0)
        · exact (hmem _ _).mp (congrFun hp 1)
        · exact (hmem _ _).mp (congrFun hp 2)
        · exact (hmem _ _).mp (congrFun hp 3)
      · rintro ⟨hc, h0, h1, h2, h3⟩
        by_cases h4 : c 4 ∈ A
        · left; refine ⟨hc, ?_⟩; funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl
          · exact (hmem _ _).mpr h0
          · exact (hmem _ _).mpr h1
          · exact (hmem _ _).mpr h2
          · exact (hmem _ _).mpr h3
          · exact decide_eq_true h4
        · right; refine ⟨hc, ?_⟩; funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl
          · exact (hmem _ _).mpr h0
          · exact (hmem _ _).mpr h1
          · exact (hmem _ _).mpr h2
          · exact (hmem _ _).mpr h3
          · exact decide_eq_false h4
    · rw [Finset.disjoint_left]; intro c h1 h2
      have h1' := congrFun (Finset.mem_filter.mp h1).2 4
      have h2' := congrFun (Finset.mem_filter.mp h2).2 4
      rw [h1'] at h2'; exact Bool.noConfusion h2'
  -- Helper for (N(v) \ {u}) ∩ S cardinality
  have hsdiff_inter : ∀ (v u : Fin 50) (S : Finset (Fin 50)),
      G.Adj v u → ((G.neighborFinset v \ {u}) ∩ S).card =
        if u ∈ S then (G.neighborFinset v ∩ S).card - 1 else (G.neighborFinset v ∩ S).card := by
    intro v u S hvu
    have heq : (G.neighborFinset v \ {u}) ∩ S = (G.neighborFinset v ∩ S).erase u := by
      ext x; simp [and_comm, and_left_comm]
    rw [heq]
    split_ifs with hu
    · exact Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hmemN.mpr hvu, hu⟩)
    · rw [Finset.erase_eq_of_notMem (fun h => hu (Finset.mem_inter.mp h).2)]
  -- The 6 exact count equations
  have heq_AAAA : cnt (mkP true true true true true) + cnt (mkP true true true true false) = 50 := by
    rw [hsplit4]; simp only [↓reduceIte]
    rw [hcount_pat4 A A A A 2 1 1 hdegA_in_A
      (fun v0 hv0 v1 hv1 => by
        rw [hsdiff_inter v1 v0 A (hmemN.mp (Finset.mem_inter.mp hv1).1).symm,
          if_pos hv0, hdegA_in_A v1 (Finset.mem_inter.mp hv1).2])
      (fun _ _ v1 hv1 v2 hv2 => by
        rw [hsdiff_inter v2 v1 A (hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1).symm,
          if_pos (Finset.mem_inter.mp hv1).2, hdegA_in_A v2 (Finset.mem_inter.mp hv2).2]), hA_card]
  have heq_BBBB : cnt (mkP false false false false true) + cnt (mkP false false false false false) = 50 := by
    rw [hsplit4]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcount_pat4 B B B B 2 1 1 hdegB_in_B
      (fun v0 hv0 v1 hv1 => by
        rw [hsdiff_inter v1 v0 B (hmemN.mp (Finset.mem_inter.mp hv1).1).symm,
          if_pos hv0, hdegB_in_B v1 (Finset.mem_inter.mp hv1).2])
      (fun _ _ v1 hv1 v2 hv2 => by
        rw [hsdiff_inter v2 v1 B (hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1).symm,
          if_pos (Finset.mem_inter.mp hv1).2, hdegB_in_B v2 (Finset.mem_inter.mp hv2).2]), hB_card]
  have heq_AAAB : cnt (mkP true true true false true) + cnt (mkP true true true false false) = 250 := by
    rw [hsplit4]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcount_pat4 A A A B 2 1 5 hdegA_in_A
      (fun v0 hv0 v1 hv1 => by
        rw [hsdiff_inter v1 v0 A (hmemN.mp (Finset.mem_inter.mp hv1).1).symm,
          if_pos hv0, hdegA_in_A v1 (Finset.mem_inter.mp hv1).2])
      (fun _ _ v1 hv1 v2 hv2 => by
        rw [hsdiff_inter v2 v1 B (hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1).symm,
          if_neg ((hAB_part v1).mp (Finset.mem_inter.mp hv1).2), hdegA_in_B v2 (Finset.mem_inter.mp hv2).2]), hA_card]
  have heq_BBBA : cnt (mkP false false false true true) + cnt (mkP false false false true false) = 250 := by
    rw [hsplit4]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcount_pat4 B B B A 2 1 5 hdegB_in_B
      (fun v0 hv0 v1 hv1 => by
        rw [hsdiff_inter v1 v0 B (hmemN.mp (Finset.mem_inter.mp hv1).1).symm,
          if_pos hv0, hdegB_in_B v1 (Finset.mem_inter.mp hv1).2])
      (fun _ _ v1 hv1 v2 hv2 => by
        rw [hsdiff_inter v2 v1 A (hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1).symm,
          if_neg (fun h => (hAB_part v1).mp h (Finset.mem_inter.mp hv1).2), hdegB_in_A v2 (Finset.mem_inter.mp hv2).2]), hB_card]
  have heq_AABA : cnt (mkP true true false true true) + cnt (mkP true true false true false) = 1000 := by
    rw [hsplit4]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcount_pat4 A A B A 2 5 4 hdegA_in_A
      (fun v0 hv0 v1 hv1 => by
        rw [hsdiff_inter v1 v0 B (hmemN.mp (Finset.mem_inter.mp hv1).1).symm,
          if_neg ((hAB_part v0).mp hv0), hdegA_in_B v1 (Finset.mem_inter.mp hv1).2])
      (fun _ _ v1 hv1 v2 hv2 => by
        rw [hsdiff_inter v2 v1 A (hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1).symm,
          if_pos (Finset.mem_inter.mp hv1).2, hdegB_in_A v2 (Finset.mem_inter.mp hv2).2]), hA_card]
  have heq_BBAB : cnt (mkP false false true false true) + cnt (mkP false false true false false) = 1000 := by
    rw [hsplit4]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcount_pat4 B B A B 2 5 4 hdegB_in_B
      (fun v0 hv0 v1 hv1 => by
        rw [hsdiff_inter v1 v0 A (hmemN.mp (Finset.mem_inter.mp hv1).1).symm,
          if_neg (fun h => (hAB_part v0).mp h hv0), hdegB_in_A v1 (Finset.mem_inter.mp hv1).2])
      (fun _ _ v1 hv1 v2 hv2 => by
        rw [hsdiff_inter v2 v1 B (hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1).symm,
          if_pos (Finset.mem_inter.mp hv1).2, hdegA_in_B v2 (Finset.mem_inter.mp hv2).2]), hB_card]
  -- Sum over all 32 patterns in ZMod 5 → Bool equals 12600
  have hsum_all : ∑ t : ZMod 5 → Bool, cnt t = 12600 := by
    rw [← hC5_card]
    have := Finset.card_eq_sum_card_fiberwise (f := pat) (s := C5) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    exact this.symm
  -- Express every pattern in terms of the 8 orbit representatives via hcnt_rot
  have hrot_step : ∀ b0 b1 b2 b3 b4, cnt (mkP b1 b2 b3 b4 b0) = cnt (mkP b0 b1 b2 b3 b4) := by
    intro b0 b1 b2 b3 b4
    have : mkP b1 b2 b3 b4 b0 = fun i => mkP b0 b1 b2 b3 b4 (i + 1) := by
      funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [this, hcnt_rot]
  have hsum_32 := sum_32_of_rot cnt hcnt_rot
  have h41_eq : cnt (mkP true true true false true) = cnt (mkP true true true true false) := by rw [hrot_step]
  have h41_eq2 : cnt (mkP true true false true true) = cnt (mkP true true true true false) := by rw [hrot_step, h41_eq]
  have h14_eq : cnt (mkP false false false true false) = cnt (mkP false false false false true) := by rw [hrot_step]
  have h14_eq2 : cnt (mkP false false true false false) = cnt (mkP false false false false true) := by rw [hrot_step, h14_eq]
  have hn41_zero : cnt (mkP true true true true false) = 0 := by omega
  have hn14_zero : cnt (mkP false false false false true) = 0 := by omega
  -- 4e. Every 2-regular 25-vertex side with no 4-1 5-cycles decomposes into 5 disjoint 5-cycles!
  have hdecomp_5cycles : ∀ (S : Finset (Fin 50)), S.card = 25 →
      (∀ v ∈ S, (G.neighborFinset v ∩ S).card = 2) →
      (∀ c : ZMod 5 → Fin 50, IsC5 c → c 0 ∈ S → c 1 ∈ S → c 2 ∈ S → c 3 ∈ S → c 4 ∈ S) →
      ∃ F : ZMod 5 → ZMod 5 → Fin 50,
        (∀ i x, F i x ∈ S) ∧
        Function.Injective (fun p : ZMod 5 × ZMod 5 => F p.1 p.2) ∧
        (∀ i x, G.Adj (F i x) (F i (x + 1))) := by
    intro S hScard hSdeg hSclose
    -- Every v ∈ S lies on a unique 5-cycle inside S
    have hcyc_of : ∀ v ∈ S, ∃ c : ZMod 5 → Fin 50, IsC5 c ∧ c 0 = v ∧ ∀ i, c i ∈ S := by
      intro v hv
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by rw [hSdeg v hv]; omega)
      have hv1_adj : G.Adj v v1 := hmemN.mp (Finset.mem_inter.mp hv1).1
      have hv1_S : v1 ∈ S := (Finset.mem_inter.mp hv1).2
      have h2pos : 0 < ((G.neighborFinset v1 \ {v}) ∩ S).card := by
        rw [hsdiff_inter v1 v S hv1_adj.symm, if_pos hv, hSdeg v1 hv1_S]; omega
      obtain ⟨v2, hv2⟩ := Finset.card_pos.mp h2pos
      have hv2_adj : G.Adj v1 v2 := hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).1
      have hv2_ne : v2 ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).2
      have hv2_S : v2 ∈ S := (Finset.mem_inter.mp hv2).2
      have h3pos : 0 < ((G.neighborFinset v2 \ {v1}) ∩ S).card := by
        rw [hsdiff_inter v2 v1 S hv2_adj.symm, if_pos hv1_S, hSdeg v2 hv2_S]; omega
      obtain ⟨v3, hv3⟩ := Finset.card_pos.mp h3pos
      have hv3_adj : G.Adj v2 v3 := hmemN.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv3).1).1
      have hv3_ne : v3 ≠ v1 := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv3).1).2
      have hv3_S : v3 ∈ S := (Finset.mem_inter.mp hv3).2
      obtain ⟨c, ⟨hc, h0, h1, h2, h3⟩, _⟩ := hP3_uniq_c5 (v, v1, v2, v3) ⟨hv1_adj, hv2_adj, hv3_adj, hv2_ne, hv3_ne⟩
      have h4_S : c 4 ∈ S := hSclose c hc (h0.symm ▸ hv) (h1.symm ▸ hv1_S) (h2.symm ▸ hv2_S) (h3.symm ▸ hv3_S)
      refine ⟨c, hc, h0, fun i => ?_⟩
      fin_cases i
      · exact h0.symm ▸ hv
      · exact h1.symm ▸ hv1_S
      · exact h2.symm ▸ hv2_S
      · exact h3.symm ▸ hv3_S
      · exact h4_S
    -- Helper: any 5-cycle in S is closed under S-neighbors (since every vertex on it already has 2 neighbors on it!)
    have hcyc_closed : ∀ (c : ZMod 5 → Fin 50), IsC5 c → (∀ i, c i ∈ S) →
        Function.Injective c ∧ ∀ i w, w ∈ S → G.Adj (c i) w → w = c (i + 1) ∨ w = c (i - 1) := by
      intro c hc hcS
      have hinj : Function.Injective c := by
        intro i j hij
        by_contra hne
        have hcase : j = i + 1 ∨ j = i - 1 ∨ j = i + 2 ∨ j = i - 2 :=
          (by decide : ∀ a b : ZMod 5, a ≠ b → b = a + 1 ∨ b = a - 1 ∨ b = a + 2 ∨ b = a - 2) i j hne
        rcases hcase with rfl | rfl | rfl | rfl
        · exact G.ne_of_adj (hc.1 i) hij
        · have := hc.1 (i - 1); rw [sub_add_cancel] at this; exact G.ne_of_adj this hij.symm
        · exact hc.2 i hij
        · have := hc.2 (i - 2); rw [show i - 2 + 2 = i by ring] at this; exact this hij.symm
      refine ⟨hinj, fun i w hwS hadj => ?_⟩
      have h1 : c (i + 1) ∈ G.neighborFinset (c i) ∩ S :=
        Finset.mem_inter.mpr ⟨hmemN.mpr (hc.1 i), hcS _⟩
      have h2 : c (i - 1) ∈ G.neighborFinset (c i) ∩ S :=
        Finset.mem_inter.mpr ⟨hmemN.mpr (by
          have := hc.1 (i - 1); rw [sub_add_cancel] at this; exact this.symm), hcS _⟩
      have hne12 : c (i + 1) ≠ c (i - 1) := fun h =>
        (by decide : ∀ a : ZMod 5, a + 1 ≠ a - 1) i (hinj h)
      have hsub : ({c (i + 1), c (i - 1)} : Finset (Fin 50)) ⊆ G.neighborFinset (c i) ∩ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq : ({c (i + 1), c (i - 1)} : Finset (Fin 50)) = G.neighborFinset (c i) ∩ S :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12, hSdeg _ (hcS i)])
      have hwmem : w ∈ ({c (i + 1), c (i - 1)} : Finset (Fin 50)) := by
        rw [heq]; exact Finset.mem_inter.mpr ⟨hmemN.mpr hadj, hwS⟩
      simpa using hwmem
    -- Two 5-cycles in S are either disjoint or have the same image!
    have hcyc_disj_or_eq : ∀ c₁ c₂ : ZMod 5 → Fin 50, IsC5 c₁ → (∀ i, c₁ i ∈ S) →
        IsC5 c₂ → (∀ i, c₂ i ∈ S) →
        Disjoint (Finset.univ.image c₁) (Finset.univ.image c₂) ∨ Finset.univ.image c₁ = Finset.univ.image c₂ := by
      intro c₁ c₂ hc₁ hS₁ hc₂ hS₂
      by_cases h : Disjoint (Finset.univ.image c₁) (Finset.univ.image c₂)
      · exact Or.inl h
      · right
        rw [Finset.not_disjoint_iff] at h
        obtain ⟨v, hv1, hv2⟩ := h
        rw [Finset.mem_image] at hv1 hv2
        obtain ⟨i0, _, rfl⟩ := hv1
        obtain ⟨j0, _, hj0⟩ := hv2
        have hstep : ∀ (x : Fin 50), x ∈ Finset.univ.image c₂ → ∀ y ∈ S, G.Adj x y → y ∈ Finset.univ.image c₂ := by
          intro x hx y hy hadj
          rw [Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ := hx
          rcases (hcyc_closed c₂ hc₂ hS₂).2 j y hy hadj with rfl | rfl <;>
            exact Finset.mem_image_of_mem c₂ (Finset.mem_univ _)
        have hsub : Finset.univ.image c₁ ⊆ Finset.univ.image c₂ := by
          intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx
          have hmem : ∀ k : ℕ, c₁ (i0 + (k : ZMod 5)) ∈ Finset.univ.image c₂ := by
            intro k; induction k with
            | zero => simpa [← hj0] using Finset.mem_image_of_mem c₂ (Finset.mem_univ j0)
            | succ k ih =>
              have hadj := hc₁.1 (i0 + (k : ZMod 5))
              rw [show i0 + ((k + 1 : ℕ) : ZMod 5) = i0 + (k : ZMod 5) + 1 by push_cast; ring]
              exact hstep _ ih _ (hS₁ _) hadj
          have h := hmem (i - i0).val
          rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
        exact Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injective _ (hcyc_closed c₁ hc₁ hS₁).1,
            Finset.card_image_of_injective _ (hcyc_closed c₂ hc₂ hS₂).1])
    -- Pick 5 disjoint 5-cycles greedily!
    have hpick : ∀ k ≤ 5, ∃ (Cs : Fin k → (ZMod 5 → Fin 50)),
        (∀ t, IsC5 (Cs t) ∧ ∀ i, Cs t i ∈ S) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (Finset.univ.image (Cs t₁)) (Finset.univ.image (Cs t₂))) := by
      intro k hk
      induction k with
      | zero => exact ⟨Fin.elim0, fun t => t.elim0, fun t => t.elim0⟩
      | succ k ih =>
        obtain ⟨Cs, hCs, hdisj⟩ := ih (by omega)
        let U : Finset (Fin 50) := Finset.univ.biUnion (fun t : Fin k => Finset.univ.image (Cs t))
        have hU_sub : U ⊆ S := by
          intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨t, _, ht⟩ := hx
          rw [Finset.mem_image] at ht; obtain ⟨i, _, rfl⟩ := ht; exact (hCs t).2 i
        have hU_card : U.card = 5 * k := by
          rw [Finset.card_biUnion (fun t₁ _ t₂ _ hne => hdisj t₁ t₂ hne)]
          have : ∀ t : Fin k, (Finset.univ.image (Cs t)).card = 5 := fun t => by
            rw [Finset.card_image_of_injective _ (hcyc_closed (Cs t) (hCs t).1 (hCs t).2).1]; simp
          simp [this, mul_comm]
        have hrem : (S \ U).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub, hScard, hU_card]; omega)
        obtain ⟨v, hv⟩ := hrem
        rw [Finset.mem_sdiff] at hv
        obtain ⟨cnew, hcnew, hcnew0, hcnewS⟩ := hcyc_of v hv.1
        have hnew_disj : ∀ t : Fin k, Disjoint (Finset.univ.image (Cs t)) (Finset.univ.image cnew) := by
          intro t
          rcases hcyc_disj_or_eq (Cs t) cnew (hCs t).1 (hCs t).2 hcnew hcnewS with hd | heq
          · exact hd
          · exfalso
            have hv_in : v ∈ Finset.univ.image (Cs t) := by
              rw [heq]; exact hcnew0 ▸ Finset.mem_image_of_mem cnew (Finset.mem_univ 0)
            exact hv.2 (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hv_in⟩)
        refine ⟨Fin.snoc Cs cnew, fun t => ?_, fun t₁ t₂ hne => ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) t
          · simp [hcnew, hcnewS]
          · simp [hCs j]
        · revert hne
          refine Fin.lastCases ?_ (fun j₁ => ?_) t₁
          · refine Fin.lastCases (fun h => absurd rfl h) (fun j₂ _ => ?_) t₂
            simpa using (hnew_disj j₂).symm
          · refine Fin.lastCases (fun _ => ?_) (fun j₂ hne' => ?_) t₂
            · simpa using hnew_disj j₁
            · simp only [Fin.snoc_castSucc]
              exact hdisj j₁ j₂ (fun h => hne' (by rw [h]))
    obtain ⟨Cs, hCs, hdisj⟩ := hpick 5 le_rfl
    let F : ZMod 5 → ZMod 5 → Fin 50 := fun i x => Cs ⟨i.val, ZMod.val_lt i⟩ x
    refine ⟨F, fun i x => (hCs _).2 x, ?_, fun i x => (hCs _).1.1 x⟩
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
    dsimp only at heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hne' : (⟨i₁.val, ZMod.val_lt i₁⟩ : Fin 5) ≠ ⟨i₂.val, ZMod.val_lt i₂⟩ := fun h => by
        apply hne; exact (ZMod.val_injective 5) (congrArg Fin.val h)
      have h1 : F i₁ x₁ ∈ Finset.univ.image (Cs ⟨i₁.val, ZMod.val_lt i₁⟩) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ x₁)
      have h2 : F i₂ x₂ ∈ Finset.univ.image (Cs ⟨i₂.val, ZMod.val_lt i₂⟩) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ x₂)
      exact Finset.disjoint_left.mp (hdisj _ _ hne') h1 (heq ▸ h2)
    subst hi
    have hx : x₁ = x₂ := (hcyc_closed (Cs ⟨i₁.val, ZMod.val_lt i₁⟩) (hCs _).1 (hCs _).2).1 heq
    rw [hx]
  have hA_close : ∀ c : ZMod 5 → Fin 50, IsC5 c → c 0 ∈ A → c 1 ∈ A → c 2 ∈ A → c 3 ∈ A → c 4 ∈ A := by
    intro c hc h0 h1 h2 h3
    by_contra h4
    have hmem : c ∈ C5.filter (fun c => pat c = mkP true true true true false) := by
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hc, ?_⟩; funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl <;>
        simp [pat, mkP, h0, h1, h2, h3, h4] <;> decide
    have hpos : 0 < cnt (mkP true true true true false) := Finset.card_pos.mpr ⟨c, hmem⟩
    omega
  have hB_close : ∀ c : ZMod 5 → Fin 50, IsC5 c → c 0 ∈ B → c 1 ∈ B → c 2 ∈ B → c 3 ∈ B → c 4 ∈ B := by
    intro c hc h0 h1 h2 h3
    by_contra h4
    have hmem : c ∈ C5.filter (fun c => pat c = mkP false false false false true) := by
      simp only [C5, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hc, ?_⟩; funext i; rcases zmod5_eq i with rfl | rfl | rfl | rfl | rfl <;>
        simp [pat, mkP, hAB_part, h0, h1, h2, h3, h4] <;> decide
    have hpos : 0 < cnt (mkP false false false false true) := Finset.card_pos.mpr ⟨c, hmem⟩
    omega
  obtain ⟨P, hP_in, hP_inj, hP_adj⟩ := hdecomp_5cycles A hA_card hdegA_in_A hA_close
  obtain ⟨Qraw, hQraw_in, hQraw_inj, hQraw_adj⟩ := hdecomp_5cycles B hB_card hdegB_in_B hB_close
  have hP_inj' : ∀ {i₁ x₁ i₂ x₂}, P i₁ x₁ = P i₂ x₂ → i₁ = i₂ ∧ x₁ = x₂ :=
    fun h => Prod.mk.inj (@hP_inj (_, _) (_, _) h)
  have hQraw_inj' : ∀ {j₁ y₁ j₂ y₂}, Qraw j₁ y₁ = Qraw j₂ y₂ → j₁ = j₂ ∧ y₁ = y₂ :=
    fun h => Prod.mk.inj (@hQraw_inj (_, _) (_, _) h)
  -- Re-index Qraw by y ↦ 2 * y so Q j y ~ Q j (y ± 2)
  let Q : ZMod 5 → ZMod 5 → Fin 50 := fun j y => Qraw j (2 * y)
  have hQ_in : ∀ j y, Q j y ∈ B := fun j y => hQraw_in j (2 * y)
  have hQ_inj : Function.Injective (fun p : ZMod 5 × ZMod 5 => Q p.1 p.2) := by
    rintro ⟨j₁, y₁⟩ ⟨j₂, y₂⟩ heq
    have ⟨hj, hy⟩ := hQraw_inj' heq
    have hy' : y₁ = y₂ := by
      have h3 := congrArg (fun z : ZMod 5 => 3 * z) hy
      have h6 : (3 : ZMod 5) * 2 = 1 := by decide
      simpa [← mul_assoc, h6] using h3
    exact Prod.ext hj hy'
  have hQ_inj' : ∀ {j₁ y₁ j₂ y₂}, Q j₁ y₁ = Q j₂ y₂ → j₁ = j₂ ∧ y₁ = y₂ :=
    fun h => Prod.mk.inj (@hQ_inj (_, _) (_, _) h)
  have hQ_adj_2 : ∀ j y, G.Adj (Q j y) (Q j (y + 2)) := by
    intro j y
    have h := (hQraw_adj j (2 * y - 1)).symm
    have h1 : 2 * y - 1 + 1 = 2 * y := by ring
    have h2 : 2 * (y + 2) = 2 * y - 1 := by
      have : (4 : ZMod 5) = -1 := by decide
      calc 2 * (y + 2) = 2 * y + 4 := by ring
        _ = 2 * y + (-1) := by rw [this]
        _ = 2 * y - 1 := by ring
    rw [h1] at h
    simpa [Q, h2] using h
  -- 4f. Exact adjacency inside A and inside B, and unique cross-bijections f i j : ZMod 5 → ZMod 5
  have hP_surj : ∀ a ∈ A, ∃ i x, P i x = a := by
    have himg : Finset.univ.image (fun p : ZMod 5 × ZMod 5 => P p.1 p.2) = A :=
      Finset.eq_of_subset_of_card_le
        (fun a ha => by rw [Finset.mem_image] at ha; obtain ⟨⟨i, x⟩, _, rfl⟩ := ha; exact hP_in i x)
        (by rw [Finset.card_image_of_injective _ hP_inj, hA_card]; simp)
    intro a ha; rw [← himg, Finset.mem_image] at ha; obtain ⟨⟨i, x⟩, _, h⟩ := ha; exact ⟨i, x, h⟩
  have hQ_surj : ∀ b ∈ B, ∃ j y, Q j y = b := by
    have himg : Finset.univ.image (fun p : ZMod 5 × ZMod 5 => Q p.1 p.2) = B :=
      Finset.eq_of_subset_of_card_le
        (fun b hb => by rw [Finset.mem_image] at hb; obtain ⟨⟨j, y⟩, _, rfl⟩ := hb; exact hQ_in j y)
        (by rw [Finset.card_image_of_injective _ hQ_inj, hB_card]; simp)
    intro b hb; rw [← himg, Finset.mem_image] at hb; obtain ⟨⟨j, y⟩, _, h⟩ := hb; exact ⟨j, y, h⟩
  have hP_adj_iff : ∀ i₁ x₁ i₂ x₂, G.Adj (P i₁ x₁) (P i₂ x₂) ↔ i₁ = i₂ ∧ (x₂ = x₁ + 1 ∨ x₂ = x₁ - 1) := by
    intro i₁ x₁ i₂ x₂
    constructor
    · intro hadj
      have h1 : P i₁ (x₁ + 1) ∈ G.neighborFinset (P i₁ x₁) ∩ A :=
        Finset.mem_inter.mpr ⟨hmemN.mpr (hP_adj i₁ x₁), hP_in _ _⟩
      have h2 : P i₁ (x₁ - 1) ∈ G.neighborFinset (P i₁ x₁) ∩ A :=
        Finset.mem_inter.mpr ⟨hmemN.mpr (by
          have := hP_adj i₁ (x₁ - 1); rw [sub_add_cancel] at this; exact this.symm), hP_in _ _⟩
      have hne : P i₁ (x₁ + 1) ≠ P i₁ (x₁ - 1) := fun h =>
        (by decide : ∀ a : ZMod 5, a + 1 ≠ a - 1) x₁ (hP_inj' h).2
      have heq : ({P i₁ (x₁ + 1), P i₁ (x₁ - 1)} : Finset (Fin 50)) = G.neighborFinset (P i₁ x₁) ∩ A :=
        Finset.eq_of_subset_of_card_le
          (fun v hv => by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hne, hdegA_in_A _ (hP_in i₁ x₁)])
      have hmem : P i₂ x₂ ∈ ({P i₁ (x₁ + 1), P i₁ (x₁ - 1)} : Finset (Fin 50)) := by
        rw [heq]; exact Finset.mem_inter.mpr ⟨hmemN.mpr hadj, hP_in _ _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have hp := hP_inj' h; exact ⟨hp.1.symm, Or.inl hp.2⟩
      · have hp := hP_inj' h; exact ⟨hp.1.symm, Or.inr hp.2⟩
    · rintro ⟨rfl, rfl | rfl⟩
      · exact hP_adj i₁ x₁
      · have := hP_adj i₁ (x₁ - 1); rw [sub_add_cancel] at this; exact this.symm
  have hQ_adj_iff : ∀ j₁ y₁ j₂ y₂, G.Adj (Q j₁ y₁) (Q j₂ y₂) ↔ j₁ = j₂ ∧ (y₂ = y₁ + 2 ∨ y₂ = y₁ - 2) := by
    intro j₁ y₁ j₂ y₂
    constructor
    · intro hadj
      have h1 : Q j₁ (y₁ + 2) ∈ G.neighborFinset (Q j₁ y₁) ∩ B :=
        Finset.mem_inter.mpr ⟨hmemN.mpr (hQ_adj_2 j₁ y₁), hQ_in _ _⟩
      have h2 : Q j₁ (y₁ - 2) ∈ G.neighborFinset (Q j₁ y₁) ∩ B :=
        Finset.mem_inter.mpr ⟨hmemN.mpr (by
          have := hQ_adj_2 j₁ (y₁ - 2); rw [sub_add_cancel] at this; exact this.symm), hQ_in _ _⟩
      have hne : Q j₁ (y₁ + 2) ≠ Q j₁ (y₁ - 2) := fun h =>
        (by decide : ∀ a : ZMod 5, a + 2 ≠ a - 2) y₁ (hQ_inj' h).2
      have heq : ({Q j₁ (y₁ + 2), Q j₁ (y₁ - 2)} : Finset (Fin 50)) = G.neighborFinset (Q j₁ y₁) ∩ B :=
        Finset.eq_of_subset_of_card_le
          (fun v hv => by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hne, hdegB_in_B _ (hQ_in j₁ y₁)])
      have hmem : Q j₂ y₂ ∈ ({Q j₁ (y₁ + 2), Q j₁ (y₁ - 2)} : Finset (Fin 50)) := by
        rw [heq]; exact Finset.mem_inter.mpr ⟨hmemN.mpr hadj, hQ_in _ _⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · have hq := hQ_inj' h; exact ⟨hq.1.symm, Or.inl hq.2⟩
      · have hq := hQ_inj' h; exact ⟨hq.1.symm, Or.inr hq.2⟩
    · rintro ⟨rfl, rfl | rfl⟩
      · exact hQ_adj_2 j₁ y₁
      · have := hQ_adj_2 j₁ (y₁ - 2); rw [sub_add_cancel] at this; exact this.symm
  -- Every P i x has a unique neighbor in each Q j
  have hQ_at_most_one : ∀ (a : Fin 50) (ha : a ∈ A) (j y₁ y₂ : ZMod 5),
      G.Adj a (Q j y₁) → G.Adj a (Q j y₂) → y₁ = y₂ := by
    intro a ha j y₁ y₂ h1 h2
    by_contra hne
    by_cases hadj : G.Adj (Q j y₁) (Q j y₂)
    · exact hno_tri h1 hadj h2
    · have hcase : y₂ = y₁ + 1 ∨ y₂ = y₁ - 1 :=
        (by decide : ∀ u v : ZMod 5, u ≠ v → ¬ (v = u + 2 ∨ v = u - 2) → v = u + 1 ∨ v = u - 1)
          y₁ y₂ hne (fun h => hadj ((hQ_adj_iff j y₁ j y₂).mpr ⟨rfl, h⟩))
      rcases hcase with rfl | rfl
      · have hc1 : G.Adj (Q j y₁) (Q j (y₁ + 3)) :=
          (hQ_adj_iff j y₁ j (y₁ + 3)).mpr ⟨rfl, Or.inr (by rw [show (3 : ZMod 5) = -2 by decide]; ring)⟩
        have hc2 : G.Adj (Q j (y₁ + 1)) (Q j (y₁ + 3)) :=
          (hQ_adj_iff j (y₁ + 1) j (y₁ + 3)).mpr ⟨rfl, Or.inl (by ring)⟩
        have heq := hcommon_uniq (fun h => hne (hQ_inj' h).2) h1.symm h2.symm hc1 hc2
        exact (hAB_part a).mp ha (heq ▸ hQ_in j (y₁ + 3))
      · have hc1 : G.Adj (Q j y₁) (Q j (y₁ - 3)) :=
          (hQ_adj_iff j y₁ j (y₁ - 3)).mpr ⟨rfl, Or.inl (by rw [show (3 : ZMod 5) = -2 by decide]; ring)⟩
        have hc2 : G.Adj (Q j (y₁ - 1)) (Q j (y₁ - 3)) :=
          (hQ_adj_iff j (y₁ - 1) j (y₁ - 3)).mpr ⟨rfl, Or.inr (by ring)⟩
        have heq := hcommon_uniq (fun h => hne (hQ_inj' h).2) h1.symm h2.symm hc1 hc2
        exact (hAB_part a).mp ha (heq ▸ hQ_in j (y₁ - 3))
  have hP_at_most_one : ∀ (b : Fin 50) (hb : b ∈ B) (i x₁ x₂ : ZMod 5),
      G.Adj (P i x₁) b → G.Adj (P i x₂) b → x₁ = x₂ := by
    intro b hb i x₁ x₂ h1 h2
    by_contra hne
    by_cases hadj : G.Adj (P i x₁) (P i x₂)
    · exact hno_tri hadj h2 h1
    · have hcase : x₂ = x₁ + 2 ∨ x₂ = x₁ - 2 :=
        (by decide : ∀ u v : ZMod 5, u ≠ v → ¬ (v = u + 1 ∨ v = u - 1) → v = u + 2 ∨ v = u - 2)
          x₁ x₂ hne (fun h => hadj ((hP_adj_iff i x₁ i x₂).mpr ⟨rfl, h⟩))
      rcases hcase with rfl | rfl
      · have hc1 : G.Adj (P i x₁) (P i (x₁ + 1)) := (hP_adj_iff i x₁ i (x₁ + 1)).mpr ⟨rfl, Or.inl rfl⟩
        have hc2 : G.Adj (P i (x₁ + 2)) (P i (x₁ + 1)) := (hP_adj_iff i (x₁ + 2) i (x₁ + 1)).mpr ⟨rfl, Or.inr (by ring)⟩
        have heq := hcommon_uniq (fun h => hne (hP_inj' h).2) h1 h2 hc1 hc2
        exact (hAB_part (P i (x₁ + 1))).mp (hP_in i (x₁ + 1)) (heq ▸ hb)
      · have hc1 : G.Adj (P i x₁) (P i (x₁ - 1)) := (hP_adj_iff i x₁ i (x₁ - 1)).mpr ⟨rfl, Or.inr rfl⟩
        have hc2 : G.Adj (P i (x₁ - 2)) (P i (x₁ - 1)) := (hP_adj_iff i (x₁ - 2) i (x₁ - 1)).mpr ⟨rfl, Or.inl (by ring)⟩
        have heq := hcommon_uniq (fun h => hne (hP_inj' h).2) h1 h2 hc1 hc2
        exact (hAB_part (P i (x₁ - 1))).mp (hP_in i (x₁ - 1)) (heq ▸ hb)
  have hex_f : ∀ i j x : ZMod 5, ∃! y : ZMod 5, G.Adj (P i x) (Q j y) := by
    intro i j x
    -- P i x has 5 neighbors in B, and at most 1 in each of the 5 Q_j's, so exactly 1 in each Q_j!
    let S := G.neighborFinset (P i x) ∩ B
    have hS5 : S.card = 5 := hdegA_in_B (P i x) (hP_in i x)
    let proj : Fin 50 → ZMod 5 := fun b =>
      if hb : b ∈ B then Classical.choose (hQ_surj b hb) else 0
    have hproj_spec : ∀ b (hb : b ∈ B), ∃ y, Q (proj b) y = b := fun b hb => by
      simp only [proj, dif_pos hb]; exact Classical.choose_spec (hQ_surj b hb)
    have hproj_inj : Set.InjOn proj (S : Set (Fin 50)) := by
      intro b₁ hb₁ b₂ hb₂ heq
      obtain ⟨h1a, h1B⟩ := Finset.mem_inter.mp hb₁
      obtain ⟨h2a, h2B⟩ := Finset.mem_inter.mp hb₂
      obtain ⟨y₁, hy₁⟩ := hproj_spec b₁ h1B
      obtain ⟨y₂, hy₂⟩ := hproj_spec b₂ h2B
      rw [← heq] at hy₂
      have hy := hQ_at_most_one (P i x) (hP_in i x) (proj b₁) y₁ y₂
        (hy₁.symm ▸ hmemN.mp h1a)
        (hy₂.symm ▸ hmemN.mp h2a)
      rw [← hy₁, ← hy₂, hy]
    have himg : S.image proj = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hproj_inj, hS5]; simp)
    have hj_mem : j ∈ S.image proj := himg ▸ Finset.mem_univ j
    rw [Finset.mem_image] at hj_mem
    obtain ⟨b, hbS, hjb⟩ := hj_mem
    obtain ⟨hba, hbB⟩ := Finset.mem_inter.mp hbS
    obtain ⟨y, hy⟩ := hproj_spec b hbB
    rw [hjb] at hy
    have hadj_y : G.Adj (P i x) (Q j y) := by rw [hy]; exact hmemN.mp hba
    refine ⟨y, hadj_y, fun y' hy' => (hQ_at_most_one (P i x) (hP_in i x) j y y' hadj_y hy').symm⟩
  choose f hf hf_u using hex_f
  -- Each f i j is injective and maps adjacent vertices of P i to non-adjacent vertices of Q j (step ±1)
  have hf_affine : ∀ i j : ZMod 5, ∃ (ε c : ZMod 5), (ε = 1 ∨ ε = 4) ∧ ∀ x, f i j x = ε * x + c := by
    intro i j
    have hinj : Function.Injective (f i j) := fun x₁ x₂ h =>
      hP_at_most_one (Q j (f i j x₁)) (hQ_in j _) i x₁ x₂ (hf i j x₁) (h ▸ hf i j x₂)
    refine zmod5_bijection_affine (f i j) hinj (fun x => ?_)
    have hne : f i j (x + 1) ≠ f i j x := fun h => (by decide : ∀ a : ZMod 5, a + 1 ≠ a) x (hinj h)
    have hna : ¬ G.Adj (Q j (f i j x)) (Q j (f i j (x + 1))) := fun hadj =>
      hno_C4 (fun h => (hAB_part (P i x)).mp (hP_in i x) (by rw [h]; exact hQ_in j _))
        (fun h => (hAB_part (P i (x + 1))).mp (hP_in i (x + 1)) (by rw [h]; exact hQ_in j _))
        (hP_adj i x) (hf i j (x + 1)) hadj.symm (hf i j x).symm
    have hna' : ¬ (f i j (x + 1) = f i j x + 2 ∨ f i j (x + 1) = f i j x - 2) :=
      fun h => hna ((hQ_adj_iff j _ j _).mpr ⟨rfl, h⟩)
    exact (by decide : ∀ u v : ZMod 5, v ≠ u → ¬ (v = u + 2 ∨ v = u - 2) → v = u + 1 ∨ v = u - 1)
      (f i j x) (f i j (x + 1)) hne hna'
  choose εf cf hεf hf_eq using hf_affine
  -- 4g. Normalize coordinates on Q_j (so P 0 x ~ Q1 j x) and on P_i (so P1 i x ~ Q1 0 x)
  let Q1 : ZMod 5 → ZMod 5 → Fin 50 := fun j y => Q j (f 0 j y)
  have hQ1_adj_iff : ∀ j₁ y₁ j₂ y₂, G.Adj (Q1 j₁ y₁) (Q1 j₂ y₂) ↔ j₁ = j₂ ∧ (y₂ = y₁ + 2 ∨ y₂ = y₁ - 2) := by
    intro j₁ y₁ j₂ y₂
    rw [hQ_adj_iff]
    refine and_congr_right fun hjj => ?_
    subst hjj
    rw [hf_eq 0 j₁ y₂, hf_eq 0 j₁ y₁]
    have : ∀ (ε : ZMod 5), (ε = 1 ∨ ε = 4) → ∀ a b c : ZMod 5,
        (ε * b + c = ε * a + c + 2 ∨ ε * b + c = ε * a + c - 2) ↔ (b = a + 2 ∨ b = a - 2) := by decide
    exact this (εf 0 j₁) (hεf 0 j₁) y₁ y₂ (cf 0 j₁)
  -- For each i, P i x ~ Q1 0 (g i x) where g i is affine with slope ±1; invert to define P1!
  have hg0 : ∀ i : ZMod 5, ∃ (ε c : ZMod 5), (ε = 1 ∨ ε = 4) ∧ ∀ x, G.Adj (P i (ε * x + c)) (Q1 0 x) := by
    intro i
    let ε := εf i 0 * εf 0 0
    let c := εf i 0 * (cf 0 0 - cf i 0)
    have hε : ε = 1 ∨ ε = 4 := by
      dsimp [ε]; rcases hεf i 0 with h1 | h1 <;> rcases hεf 0 0 with h2 | h2 <;> rw [h1, h2] <;> decide
    refine ⟨ε, c, hε, fun y => ?_⟩
    have hsq : εf i 0 * εf i 0 = 1 := by rcases hεf i 0 with h1 | h1 <;> rw [h1] <;> decide
    have hval : f i 0 (ε * y + c) = f 0 0 y := by
      rw [hf_eq i 0, hf_eq 0 0]
      calc εf i 0 * (ε * y + c) + cf i 0
          = (εf i 0 * εf i 0) * (εf 0 0 * y + cf 0 0 - cf i 0) + cf i 0 := by dsimp [ε, c]; ring
        _ = εf 0 0 * y + cf 0 0 := by rw [hsq, one_mul]; ring
    simpa [Q1, ← hval] using hf i 0 (ε * y + c)
  choose εP cP hεP hP1_Q0 using hg0
  let P1 : ZMod 5 → ZMod 5 → Fin 50 := fun i x =>
    if i = 0 then P 0 x else P i (εP i * x + cP i)
  have hP1_in : ∀ i x, P1 i x ∈ A := by intro i x; dsimp [P1]; split_ifs <;> exact hP_in _ _
  have hQ1_in : ∀ j y, Q1 j y ∈ B := fun j y => hQ_in j _
  have hP1_adj_iff : ∀ i₁ x₁ i₂ x₂, G.Adj (P1 i₁ x₁) (P1 i₂ x₂) ↔ i₁ = i₂ ∧ (x₂ = x₁ + 1 ∨ x₂ = x₁ - 1) := by
    intro i₁ x₁ i₂ x₂
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
    · subst h1; subst h2; simp [P1, hP_adj_iff]
    · subst h1; simp [P1, h2, hP_adj_iff, Ne.symm h2]
    · subst h2; simp [P1, h1, hP_adj_iff]
    · simp only [P1, if_neg h1, if_neg h2, hP_adj_iff]
      refine and_congr_right fun hii => ?_
      subst hii
      have : ∀ (ε : ZMod 5), (ε = 1 ∨ ε = 4) → ∀ a b c : ZMod 5,
          (ε * b + c = ε * a + c + 1 ∨ ε * b + c = ε * a + c - 1) ↔ (b = a + 1 ∨ b = a - 1) := by decide
      exact this (εP i₁) (hεP i₁) x₁ x₂ (cP i₁)
  have hP1_0_Q1 : ∀ j x, G.Adj (P1 0 x) (Q1 j x) := fun j x => by simpa [P1, Q1] using hf 0 j x
  have hP1_Q1_0 : ∀ i x, G.Adj (P1 i x) (Q1 0 x) := by
    intro i x; dsimp [P1]; split_ifs with hi
    · subst hi; exact hP1_0_Q1 0 x
    · exact hP1_Q0 i x
  -- Now for every i, j: P1 i x ~ Q1 j (x + C i j) for a UNIQUE C i j : ZMod 5!
  have hcross_affine : ∀ i j : ZMod 5, ∃ C : ZMod 5, ∀ x : ZMod 5, G.Adj (P1 i x) (Q1 j (x + C)) := by
    intro i j
    by_cases hi : i = 0
    · subst hi; exact ⟨0, fun x => by simpa using hP1_0_Q1 j x⟩
    · by_cases hj : j = 0
      · subst hj; exact ⟨0, fun x => by simpa using hP1_Q1_0 i x⟩
      · -- Express P1 i x ~ Q1 j (g x) where g x = ε * x + c with ε ∈ {1, 4}
        have hsq : εf 0 j * εf 0 j = 1 := by rcases hεf 0 j with h | h <;> rw [h] <;> decide
        let ε : ZMod 5 := εf 0 j * εf i j * εP i
        let c : ZMod 5 := εf 0 j * (εf i j * cP i + cf i j - cf 0 j)
        have hε : ε = 1 ∨ ε = 4 := by
          dsimp [ε]
          rcases hεf 0 j with h1 | h1 <;> rcases hεf i j with h2 | h2 <;> rcases hεP i with h3 | h3 <;>
            rw [h1, h2, h3] <;> decide
        have hadj_g : ∀ x : ZMod 5, G.Adj (P1 i x) (Q1 j (ε * x + c)) := by
          intro x
          have hval : f 0 j (ε * x + c) = f i j (εP i * x + cP i) := by
            rw [hf_eq 0 j, hf_eq i j]
            calc εf 0 j * (ε * x + c) + cf 0 j
                = (εf 0 j * εf 0 j) * (εf i j * (εP i * x + cP i) + cf i j - cf 0 j) + cf 0 j := by
                  dsimp [ε, c]; ring
              _ = εf i j * (εP i * x + cP i) + cf i j := by rw [hsq, one_mul]; ring
          simpa [P1, if_neg hi, Q1, hval] using hf i j (εP i * x + cP i)
        -- No fixed point: ε * x + c ≠ x for all x (otherwise 4-cycle P1 i x - Q1 0 x - P1 0 x - Q1 j x)
        have hnofix : ∀ x : ZMod 5, ε * x + c ≠ x := by
          intro x hfix
          have h1 := hadj_g x; rw [hfix] at h1
          have hne_P : P1 i x ≠ P1 0 x := fun h => by
            dsimp [P1] at h; rw [if_neg hi] at h
            exact hi (hP_inj' h).1
          have hne_Q : Q1 0 x ≠ Q1 j x := fun h =>
            hj (hQ_inj' h).1.symm
          exact hno_C4 hne_P hne_Q (hP1_Q1_0 i x) (hP1_0_Q1 0 x).symm (hP1_0_Q1 j x) h1.symm
        obtain ⟨hε1, _⟩ := zmod5_no_fixed_affine hε hnofix
        exact ⟨c, fun x => by simpa [hε1] using hadj_g x⟩
  choose C hC using hcross_affine
  -- Exact cross adjacency iff
  have hP1_Q1_iff : ∀ i x j y, G.Adj (P1 i x) (Q1 j y) ↔ y = x + C i j := by
    intro i x j y
    constructor
    · intro hadj
      have h1 := hC i j x
      have hsame := hQ_at_most_one (P1 i x) (hP1_in i x) j (f 0 j y) (f 0 j (x + C i j)) hadj h1
      have hfinj : Function.Injective (f 0 j) := fun a b h => by
        rw [hf_eq 0 j, hf_eq 0 j] at h
        have : εf 0 j * a = εf 0 j * b := add_right_cancel h
        have hsq : εf 0 j * εf 0 j = 1 := by rcases hεf 0 j with h0 | h0 <;> rw [h0] <;> decide
        have := congrArg (fun z => εf 0 j * z) this
        simpa [← mul_assoc, hsq] using this
      exact hfinj hsame
    · rintro rfl; exact hC i j x
  -- 4h. Prove C 0 j = 0, C i 0 = 0, and 2x2 difference distinctness -> normalize C to i * j!
  have hC0j : ∀ j, C 0 j = 0 := fun j => by
    have := (hP1_Q1_iff 0 0 j 0).mp (hP1_0_Q1 j 0); simpa using this.symm
  have hCi0 : ∀ i, C i 0 = 0 := fun i => by
    have := (hP1_Q1_iff i 0 0 0).mp (hP1_Q1_0 i 0); simpa using this.symm
  have hC_diff : ∀ i₁ i₂ j₁ j₂ : ZMod 5, i₁ ≠ i₂ → j₁ ≠ j₂ →
      C i₁ j₁ - C i₂ j₁ ≠ C i₁ j₂ - C i₂ j₂ := by
    intro i₁ i₂ j₁ j₂ hi hj heq
    let x₂ : ZMod 5 := C i₁ j₁ - C i₂ j₁
    have h1 : G.Adj (P1 i₁ 0) (Q1 j₁ (C i₁ j₁)) := by simpa using hC i₁ j₁ 0
    have h2 : G.Adj (P1 i₂ x₂) (Q1 j₁ (C i₁ j₁)) := by
      have := hC i₂ j₁ x₂; rwa [show x₂ + C i₂ j₁ = C i₁ j₁ by dsimp [x₂]; ring] at this
    have h3 : G.Adj (P1 i₁ 0) (Q1 j₂ (C i₁ j₂)) := by simpa using hC i₁ j₂ 0
    have h4 : G.Adj (P1 i₂ x₂) (Q1 j₂ (C i₁ j₂)) := by
      have := hC i₂ j₂ x₂; rwa [show x₂ + C i₂ j₂ = C i₁ j₂ by dsimp [x₂]; rw [heq]; ring] at this
    have hneP : P1 i₁ 0 ≠ P1 i₂ x₂ := fun h => by
      dsimp [P1] at h
      by_cases h01 : i₁ = 0 <;> by_cases h02 : i₂ = 0
      · exact hi (h01.trans h02.symm)
      · rw [if_pos h01, if_neg h02] at h; exact h02 (hP_inj' h).1.symm
      · rw [if_neg h01, if_pos h02] at h; exact h01 (hP_inj' h).1
      · rw [if_neg h01, if_neg h02] at h; exact hi (hP_inj' h).1
    have hneQ : Q1 j₁ (C i₁ j₁) ≠ Q1 j₂ (C i₁ j₂) := fun h =>
      hj (hQ_inj' h).1
    exact hno_C4 hneP hneQ h1 h2.symm h4 h3.symm
  -- Permute Q1 by σQ (j ↦ C 1 j), then P1 by σP (i ↦ C i (σQ⁻¹ 1))
  have hσQ_inj : Function.Injective (fun j : ZMod 5 => C 1 j) := by
    intro j₁ j₂ heq
    by_contra hne
    have h := hC_diff 1 0 j₁ j₂ (by decide) hne
    rw [hC0j, hC0j, sub_zero, sub_zero] at h
    exact h heq
  let σQ : Equiv.Perm (ZMod 5) := Equiv.ofBijective (fun j => C 1 j) (Finite.injective_iff_bijective.mp hσQ_inj)
  have hσQ0 : σQ 0 = 0 := hCi0 1
  have hσQ_symm0 : σQ.symm 0 = 0 := by conv_lhs => rw [← hσQ0]; exact σQ.symm_apply_apply 0
  let C₁ : ZMod 5 → ZMod 5 → ZMod 5 := fun i j => C i (σQ.symm j)
  have hC₁_1j : ∀ j, C₁ 1 j = j := fun j => σQ.apply_symm_apply j
  have hC₁_0j : ∀ j, C₁ 0 j = 0 := fun j => hC0j _
  have hC₁_i0 : ∀ i, C₁ i 0 = 0 := fun i => by dsimp [C₁]; rw [hσQ_symm0]; exact hCi0 i
  have hσP_inj : Function.Injective (fun i : ZMod 5 => C₁ i 1) := by
    intro i₁ i₂ heq
    by_contra hne
    have h := hC_diff i₁ i₂ (σQ.symm 1) (σQ.symm 0) hne (fun h => (by decide : (1 : ZMod 5) ≠ 0) (σQ.symm.injective h))
    rw [hσQ_symm0, hCi0, hCi0, sub_zero] at h
    exact h (sub_eq_zero.mpr heq)
  let σP : Equiv.Perm (ZMod 5) := Equiv.ofBijective (fun i => C₁ i 1) (Finite.injective_iff_bijective.mp hσP_inj)
  have hσP0 : σP 0 = 0 := hC₁_0j 1
  have hσP1 : σP 1 = 1 := hC₁_1j 1
  have hσP_symm0 : σP.symm 0 = 0 := by conv_lhs => rw [← hσP0]; exact σP.symm_apply_apply 0
  have hσP_symm1 : σP.symm 1 = 1 := by conv_lhs => rw [← hσP1]; exact σP.symm_apply_apply 1
  let P2 : ZMod 5 → ZMod 5 → Fin 50 := fun i x => P1 (σP.symm i) x
  let Q2 : ZMod 5 → ZMod 5 → Fin 50 := fun j y => Q1 (σQ.symm j) y
  let C₂ : ZMod 5 → ZMod 5 → ZMod 5 := fun i j => C (σP.symm i) (σQ.symm j)
  have hC₂_eq : ∀ i j : ZMod 5, C₂ i j = i * j := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; intro j; simp [C₂, hσP_symm0, hC0j]
    · by_cases hi1 : i = 1
      · subst hi1; intro j; simp [C₂, hσP_symm1, show C 1 (σQ.symm j) = j from hC₁_1j j]
      · have h0 : C₂ i 0 = 0 := by dsimp [C₂]; rw [hσQ_symm0]; exact hCi0 _
        have h1 : C₂ i 1 = i := σP.apply_symm_apply i
        have hinj : Function.Injective (C₂ i) := by
          intro j₁ j₂ heq; by_contra hne
          have h := hC_diff (σP.symm i) 0 (σQ.symm j₁) (σQ.symm j₂)
            (fun h => hi0 (by rw [← hσP_symm0] at h; exact σP.symm.injective h))
            (fun h => hne (σQ.symm.injective h))
          rw [hC0j, hC0j, sub_zero, sub_zero] at h; exact h heq
        have hdiff : Function.Injective (fun j : ZMod 5 => C₂ i j - j) := by
          intro j₁ j₂ heq; by_contra hne
          have h := hC_diff (σP.symm i) 1 (σQ.symm j₁) (σQ.symm j₂)
            (fun h => hi1 (by rw [← hσP_symm1] at h; exact σP.symm.injective h))
            (fun h => hne (σQ.symm.injective h))
          have hr1 : C 1 (σQ.symm j₁) = j₁ := hC₁_1j j₁
          have hr2 : C 1 (σQ.symm j₂) = j₂ := hC₁_1j j₂
          rw [hr1, hr2] at h; exact h heq
        intro j
        have := zmod5_row_unique (C₂ i) h0 hinj hdiff j
        rwa [h1] at this
  have hC₂_eq' : ∀ i j : ZMod 5, C (σP.symm i) (σQ.symm j) = i * j := hC₂_eq
  -- 4i. Build the graph isomorphism HoSi ≃g G (and take symm)
  let φ : Fin 50 → Fin 50 := fun u =>
    if u.val < 25 then P2 ((u.val / 5 : ℕ) : ZMod 5) ((u.val % 5 : ℕ) : ZMod 5)
    else Q2 (((u.val - 25) / 5 : ℕ) : ZMod 5) (((u.val - 25) % 5 : ℕ) : ZMod 5)
  have hP1_inj' : ∀ {i₁ x₁ i₂ x₂}, P1 i₁ x₁ = P1 i₂ x₂ → i₁ = i₂ ∧ x₁ = x₂ := by
    intro i₁ x₁ i₂ x₂ heq
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
    · subst h1; subst h2; simp only [P1, ↓reduceIte] at heq; exact ⟨rfl, (hP_inj' heq).2⟩
    · subst h1; simp only [P1, ↓reduceIte, if_neg h2] at heq; exact absurd (hP_inj' heq).1.symm h2
    · subst h2; simp only [P1, if_neg h1, ↓reduceIte] at heq; exact absurd (hP_inj' heq).1 h1
    · simp only [P1, if_neg h1, if_neg h2] at heq
      have ⟨hi, hx⟩ := hP_inj' heq
      subst hi
      have hsq : εP i₁ * εP i₁ = 1 := by rcases hεP i₁ with h | h <;> rw [h] <;> decide
      have hx' := congrArg (fun z => εP i₁ * z) (add_right_cancel hx)
      exact ⟨rfl, by simpa [← mul_assoc, hsq] using hx'⟩
  have hQ1_inj' : ∀ {j₁ y₁ j₂ y₂}, Q1 j₁ y₁ = Q1 j₂ y₂ → j₁ = j₂ ∧ y₁ = y₂ := by
    intro j₁ y₁ j₂ y₂ heq
    have ⟨hj, hy⟩ := hQ_inj' heq
    subst hj
    rw [hf_eq 0 j₁, hf_eq 0 j₁] at hy
    have hsq : εf 0 j₁ * εf 0 j₁ = 1 := by rcases hεf 0 j₁ with h | h <;> rw [h] <;> decide
    have hy' := congrArg (fun z => εf 0 j₁ * z) (add_right_cancel hy)
    exact ⟨rfl, by simpa [← mul_assoc, hsq] using hy'⟩
  have hφ_inj : Function.Injective φ := by
    intro u v heq
    by_cases hu : u.val < 25 <;> by_cases hv : v.val < 25
    · simp only [φ, if_pos hu, if_pos hv, P2] at heq
      have ⟨hp1, hx⟩ := hP1_inj' heq
      have hi : ((u.val / 5 : ℕ) : ZMod 5) = ((v.val / 5 : ℕ) : ZMod 5) := σP.symm.injective hp1
      have hi' : u.val / 5 = v.val / 5 := by
        have := congrArg ZMod.val hi
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; exact this
      have hx' : u.val % 5 = v.val % 5 := by
        have := congrArg ZMod.val hx
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; exact this
      exact Fin.ext (by omega)
    · exfalso
      simp only [φ, if_pos hu, if_neg hv, P2, Q2] at heq
      exact (hAB_part _).mp (hP1_in _ _) (heq ▸ hQ1_in _ _)
    · exfalso
      simp only [φ, if_neg hu, if_pos hv, P2, Q2] at heq
      exact (hAB_part _).mp (hP1_in _ _) (heq.symm ▸ hQ1_in _ _)
    · simp only [φ, if_neg hu, if_neg hv, Q2] at heq
      have ⟨hq1, hy⟩ := hQ1_inj' heq
      have hj : (((u.val - 25) / 5 : ℕ) : ZMod 5) = (((v.val - 25) / 5 : ℕ) : ZMod 5) := σQ.symm.injective hq1
      have hj' : (u.val - 25) / 5 = (v.val - 25) / 5 := by
        have := congrArg ZMod.val hj
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; exact this
      have hy' : (u.val - 25) % 5 = (v.val - 25) % 5 := by
        have := congrArg ZMod.val hy
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; exact this
      exact Fin.ext (by omega)
  have hφ_adj : ∀ u v : Fin 50, G.Adj (φ u) (φ v) ↔ HoSi.Adj u v := by
    intro u v
    by_cases hu : u.val < 25 <;> by_cases hv : v.val < 25
    · simp only [φ, if_pos hu, if_pos hv, P2, hP1_adj_iff, HoSi, hosiAdjBool]
      by_cases huv : u = v
      · subst huv
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, iff_false, not_and]
        intro _; exact (by decide : ∀ a : ZMod 5, ¬ (a = a + 1 ∨ a = a - 1)) _
      · have hbe : (u == v) = false := by simp [huv]
        simp only [hbe, Bool.false_eq_true, hu, hv, and_self, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        rw [σP.symm.injective.eq_iff]
        have h1 : (((u.val / 5 : ℕ) : ZMod 5) = ((v.val / 5 : ℕ) : ZMod 5)) ↔ u.val / 5 = v.val / 5 := by
          constructor
          · intro h; have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
          · intro h; rw [h]
        have h2 := zmod5_adj_iff ((u.val % 5 : ℕ) : ZMod 5) ((v.val % 5 : ℕ) : ZMod 5)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
        rw [h1, h2]
    · simp only [φ, if_pos hu, if_neg hv, P2, Q2, hP1_Q1_iff, hC₂_eq', HoSi, hosiAdjBool]
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      have hbe : (u == v) = false := by simp [hne]
      have hnotboth : ¬ (u.val < 25 ∧ v.val < 25) := fun h => hv h.2
      have hnotboth2 : ¬ (25 ≤ u.val ∧ 25 ≤ v.val) := fun h => by omega
      simp only [hbe, Bool.false_eq_true, hnotboth, hnotboth2, ↓reduceIte, hu, hv, true_and, false_and, beq_iff_eq]
      constructor
      · intro h
        have hv' := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega)] at hv'
        have hlhs : (((u.val % 5 : ℕ) : ZMod 5) + ((u.val / 5 : ℕ) : ZMod 5) * (((v.val - 25) / 5 : ℕ) : ZMod 5)).val =
            ((u.val / 5) * ((v.val - 25) / 5) + u.val % 5) % 5 := by
          have : ((u.val % 5 : ℕ) : ZMod 5) + ((u.val / 5 : ℕ) : ZMod 5) * (((v.val - 25) / 5 : ℕ) : ZMod 5) =
              (((u.val / 5) * ((v.val - 25) / 5) + u.val % 5 : ℕ) : ZMod 5) := by push_cast; ring
          rw [this, ZMod.val_natCast]
        rw [hlhs] at hv'; exact hv'.symm
      · intro h
        have hcast : (((((u.val / 5) * ((v.val - 25) / 5) + u.val % 5) % 5 : ℕ) : ZMod 5)) =
            (((v.val - 25) % 5 : ℕ) : ZMod 5) := by rw [h]
        rw [ZMod.natCast_mod] at hcast
        push_cast at hcast
        rw [← hcast]; ring
    · simp only [φ, if_neg hu, if_pos hv, P2, Q2, HoSi, hosiAdjBool]
      rw [G.adj_comm, hP1_Q1_iff, hC₂_eq']
      have hne : u ≠ v := fun h => hu (h ▸ hv)
      have hbe : (u == v) = false := by simp [hne]
      have hnotboth : ¬ (u.val < 25 ∧ v.val < 25) := fun h => hu h.1
      have hnotboth2 : ¬ (25 ≤ u.val ∧ 25 ≤ v.val) := fun h => by omega
      simp only [hbe, Bool.false_eq_true, hnotboth, hnotboth2, ↓reduceIte, hu, hv, true_and, false_and, beq_iff_eq]
      constructor
      · intro h
        have hv' := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega)] at hv'
        have hlhs : (((v.val % 5 : ℕ) : ZMod 5) + ((v.val / 5 : ℕ) : ZMod 5) * (((u.val - 25) / 5 : ℕ) : ZMod 5)).val =
            ((v.val / 5) * ((u.val - 25) / 5) + v.val % 5) % 5 := by
          have : ((v.val % 5 : ℕ) : ZMod 5) + ((v.val / 5 : ℕ) : ZMod 5) * (((u.val - 25) / 5 : ℕ) : ZMod 5) =
              (((v.val / 5) * ((u.val - 25) / 5) + v.val % 5 : ℕ) : ZMod 5) := by push_cast; ring
          rw [this, ZMod.val_natCast]
        rw [hlhs] at hv'; exact hv'.symm
      · intro h
        have hcast : (((((v.val / 5) * ((u.val - 25) / 5) + v.val % 5) % 5 : ℕ) : ZMod 5)) =
            (((u.val - 25) % 5 : ℕ) : ZMod 5) := by rw [h]
        rw [ZMod.natCast_mod] at hcast
        push_cast at hcast
        rw [← hcast]; ring
    · simp only [φ, if_neg hu, if_neg hv, Q2, hQ1_adj_iff, HoSi, hosiAdjBool]
      by_cases huv : u = v
      · subst huv
        simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, iff_false, not_and]
        intro _; exact (by decide : ∀ a : ZMod 5, ¬ (a = a + 2 ∨ a = a - 2)) _
      · have hbe : (u == v) = false := by simp [huv]
        have hu' : 25 ≤ u.val := by omega
        have hv' : 25 ≤ v.val := by omega
        have hnotboth : ¬ (u.val < 25 ∧ v.val < 25) := fun h => hu h.1
        simp only [hbe, Bool.false_eq_true, hnotboth, hu', hv', and_self, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        rw [σQ.symm.injective.eq_iff]
        have h1 : ((((u.val - 25) / 5 : ℕ) : ZMod 5) = (((v.val - 25) / 5 : ℕ) : ZMod 5)) ↔
            (u.val - 25) / 5 = (v.val - 25) / 5 := by
          constructor
          · intro h; have := congrArg ZMod.val h
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
          · intro h; rw [h]
        have h2 := zmod5_nonadj_iff (((u.val - 25) % 5 : ℕ) : ZMod 5) (((v.val - 25) % 5 : ℕ) : ZMod 5)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
        rw [h1, h2]
  let e : HoSi ≃g G :=
    { toEquiv := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
      map_rel_iff' := fun {u v} => hφ_adj u v }
  exact ⟨e.symm⟩

end OMA.P_arxiv_1810_06660_R2_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H2_R1_H1_R1.H1 := by
  intro n k ℓ d f g hn300 G _ hG hn16 hk6 h2k hd0 hsq hfg htrace _ heven
  have hparam := SimpleGraph.IsSRGWith.param_eq G hG (by omega)
  obtain ⟨rfl, rfl, rfl⟩ :=
    OMA.P_arxiv_1810_06660_R2_H2_R1_H1_R1_H1.srg_params_eq_50_7_0
      hn300 hn16 hk6 h2k hd0 hsq hfg htrace heven hparam
  obtain ⟨e⟩ := OMA.P_arxiv_1810_06660_R2_H2_R1_H1_R1_H1.srg50_iso_hosi G hG
  exact OMA.P_arxiv_1810_06660_R2_H2_R1_H1_R1_H1.lineGraph_colorable_of_iso e
    OMA.P_arxiv_1810_06660_R2_H2_R1_H1_R1_H1.hosi_lineGraph_colorable
