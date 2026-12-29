import OMAStatements.S_mo_348196_c2

/-!
# Long intervals with arbitrarily little length in large gaps

Credit: @mjkang-estrella, using OpenAI Codex (gpt-6.3-astra).
Question by combimateur, https://mathoverflow.net/questions/348196
Corrected statement by @yhay81. Anthony Quas gave the positive answer
on MathOverflow by comparing densities on long intervals.

Here the proof proceeds by improving a uniform lower bound on mean
spacing, with an additive error independent of the endpoints. For a
sufficiently high threshold the bound survives if we deduct half the
length of every large gap. Indeed, that half pays for a fresh error
term at each cut. Failure of the desired conclusion then improves the
slope by ε/2 at the cost of a larger uniform error. Iteration contradicts
positive upper density, even if some initial terms are negative.
-/

namespace OMA.S_mo_348196_c2

private def Spacing (a : ℕ → ℤ) (c : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ p q : ℕ, p ≤ q →
    c * ((q : ℝ) - p) ≤ (a q : ℝ) - a p + B

private theorem unit_spacing {a : ℕ → ℤ} (ha : StrictMono a)
    {p q : ℕ} (hpq : p ≤ q) : (q : ℝ) - p ≤ (a q : ℝ) - a p := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q _ ih =>
    have h : (a q : ℝ) + 1 ≤ a (q+1) := by
      exact_mod_cast Int.add_one_le_of_lt (ha (Nat.lt_succ_self q))
    push_cast
    linarith

private theorem gaps_spacing {a : ℕ → ℤ} {c B : ℝ}
    (hb : ∀ p q : ℕ, p ≤ q → c * ((q : ℝ) - p) ≤ (a q : ℝ) - a p + B)
    {L : ℤ} (hl : 2 * (c + B) ≤ (L : ℝ)) (p q : ℕ) (hpq : p ≤ q) :
    c * ((q : ℝ) - p) + (longGapLength a L p q : ℝ) / 2 ≤ (a q : ℝ) - a p + B := by
  have aux : ∃ j : ℕ, j ≤ q ∧
      c * ((j : ℝ) - p) + (longGapLength a L p q : ℝ) / 2 ≤ (a j : ℝ) - a p := by
    induction q, hpq using Nat.le_induction with
    | base => exact ⟨p, le_rfl, by simp [longGapLength]⟩
    | succ q hq ih =>
      obtain ⟨j,hj,h⟩ := ih
      have e : longGapLength a L p (q+1) = longGapLength a L p q +
          if L < a (q+1) - a q then a (q+1) - a q else 0 := by
        simp only [longGapLength, Finset.sum_filter, Finset.sum_Ico_succ_top hq]
      rw [e]
      split_ifs with hg
      · refine ⟨q+1, le_rfl, ?_⟩
        have hg' : (L : ℝ) < (a (q+1) : ℝ) - a q := by exact_mod_cast hg
        push_cast
        linarith only [h, hg', hl, hb j q hj]
      · exact ⟨j, Nat.le_succ_of_le hj, by simpa only [add_zero] using h⟩
  obtain ⟨j,hj,h⟩ := aux
  linarith only [h, hb j q hj]

private theorem spacing_density {a : ℕ → ℤ} {c : ℝ} (hc : 0 < c) (hs : Spacing a c) :
    upperDensity (Set.range a) ≤ 3 / c := by
  obtain ⟨B,_,hb⟩ := hs
  unfold upperDensity
  apply Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ (x := (0:ℝ))
    (fun _ => by positivity))
  have t : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (Filter.eventually_ge_atTop (B - a 0)),
    t.eventually (Filter.eventually_ge_atTop c)] with n hB hn
  change c ≤ (n : ℝ) at hn
  change B - (a 0 : ℝ) ≤ (n : ℝ) at hB
  have hn' := hc.trans_le hn
  have hsub : Set.range a ∩ Set.Icc 0 (n : ℤ) ⊆ a '' Set.Iic ⌊2 * (n : ℝ) / c⌋₊ := by
    rintro y ⟨⟨k,rfl⟩,_,h⟩
    refine ⟨k, Nat.le_floor ((le_div_iff₀ hc).mpr ?_),rfl⟩
    have hak : (a k : ℝ) ≤ n := by exact_mod_cast h
    have hh := hb 0 k (Nat.zero_le k)
    push_cast at hh
    linarith
  have hfin := Set.finite_Iic ⌊2 * (n : ℝ) / c⌋₊
  have hcnt := (Set.ncard_le_ncard hsub (hfin.image a)).trans (Set.ncard_image_le hfin)
  rw [Set.ncard_Iic_nat] at hcnt
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcnt
  push_cast at hcast
  have he := (le_div_iff₀ hc).mp (Nat.floor_le (by positivity : 0 ≤ 2 * (n : ℝ) / c))
  apply (div_le_div_iff₀ hn' hc).mpr
  linarith only [mul_le_mul_of_nonneg_right hcast hc.le,he,hn]

private theorem result : ∀ a : ℕ → ℤ, StrictMono a → 0 < upperDensity (Set.range a) →
    ∀ ε : ℝ, 0 < ε → ∃ L : ℤ, 0 < L ∧ ∀ N : ℤ, ∃ p q : ℕ, p < q ∧ N ≤ a q - a p ∧
      (longGapLength a L p q : ℝ) / ((a q - a p : ℤ) : ℝ) < ε := by
  intro a ha hd ε hε
  by_contra h
  push Not at h
  have step (c : ℝ) (hc : 0 < c) (hs : Spacing a c) : Spacing a (c + ε/2) := by
    obtain ⟨B,hB,hb⟩ := hs
    obtain ⟨L,hL⟩ := exists_int_gt (2 * (c+B))
    have hL' : (0 : ℝ) < L := lt_trans (by positivity) hL
    obtain ⟨N,hN⟩ := h L (by exact_mod_cast hL')
    refine ⟨B + ε/2 * |(N : ℝ)|, by positivity, ?_⟩
    intro p q hpq
    have hu := unit_spacing ha hpq
    rcases hpq.eq_or_lt with heq|hlt
    · subst q
      simp only [sub_self, mul_zero, zero_add]
      positivity
    by_cases hh : N ≤ a q - a p
    · have hpos : (0 : ℝ) < (a q : ℝ) - a p := sub_pos.mpr (by exact_mod_cast ha hlt)
      have hfrac := hN p q hlt hh
      push_cast at hfrac
      have hlong := (le_div_iff₀ hpos).mp hfrac
      have hgs := gaps_spacing hb hL.le p q hlt.le
      linarith only [hlong, hgs, mul_le_mul_of_nonneg_left hu hε.le,
        mul_nonneg hε.le (abs_nonneg (N : ℝ))]
    · have hsm : (a q : ℝ) - a p < N := by exact_mod_cast lt_of_not_ge hh
      have ht := (hu.trans hsm.le).trans (le_abs_self _)
      linarith only [hb p q hpq, mul_le_mul_of_nonneg_left ht hε.le]
  have all (n : ℕ) : Spacing a (1 + (n : ℝ) * (ε/2)) := by
    induction n with
    | zero =>
      refine ⟨0, le_rfl, fun p q hpq => ?_⟩
      simpa using unit_spacing ha hpq
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact step _ (by positivity) ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((3 / upperDensity (Set.range a)) / (ε/2))
  have hsmall := (div_lt_iff₀ (by positivity : (0:ℝ) < ε/2)).mp hn
  have hh := (div_lt_iff₀ hd).mp hsmall
  have hu := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (n : ℝ) * (ε/2))).mp
    (spacing_density (by positivity) (all n))
  linarith only [hd,hh,hu]

end OMA.S_mo_348196_c2

theorem OMA.solution : type_of% @OMA.S_mo_348196_c2.main := by
  exact OMA.S_mo_348196_c2.result
