import OMAStatements.S_mo_284437_c2

namespace OMA.P_mo_284437_c2
open OMA.S_mo_284437_c2 Filter Topology unitInterval

noncomputable def l (x : ℝ) : ℝ := 1 + Real.log (1 + x)

lemma l_pos {x : ℝ} (hx : 0 < x) : 1 ≤ l x := by
  have := Real.log_nonneg (show (1:ℝ) ≤ 1 + x by linarith)
  unfold l; linarith

lemma l_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : l x ≤ l y := by
  have := Real.log_le_log (show (0:ℝ) < 1 + x by linarith) (show 1 + x ≤ 1 + y by linarith)
  unfold l; linarith

lemma l_half {x : ℝ} (hx : 0 < x) : l x ≤ 1 + l (1 / 2 * x) := by
  have h1 := Real.log_le_log (show (0:ℝ) < 1 + x by linarith)
    (show 1 + x ≤ 2 * (1 + 1 / 2 * x) by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have := Real.log_two_lt_d9
  unfold l; linarith

noncomputable def g (a b s : ℝ) : ℝ := (min a b + s) / (max a b + s)

lemma g_mem {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) : g a b s ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ min a b := le_min ha hb
  have h1 : min a b ≤ max a b := min_le_max
  unfold g
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

lemma g_comm (a b s : ℝ) : g a b s = g b a s := by
  unfold g; rw [min_comm, max_comm]

lemma g_mono {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (h : s ≤ t) :
    g a b s ≤ g a b t := by
  have h0 : 0 ≤ min a b := le_min ha hb
  have h1 : min a b ≤ max a b := min_le_max
  unfold g
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma g_shift (a b s : ℝ) : g (a + 1) (b + 1) s = g a b (1 + s) := by
  unfold g; rw [min_add_add_right, max_add_add_right]; ring_nf

lemma g_tri {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s) :
    g a b s * g b c s ≤ g a c s := by
  wlog hac : a ≤ c generalizing a c
  · have := this hc ha (le_of_not_ge hac)
    rw [g_comm a b, g_comm b c, g_comm a c, mul_comm]; exact this
  unfold g
  rw [min_eq_left hac, max_eq_right hac, div_mul_div_comm]
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    simp only [min_eq_left, max_eq_right, min_eq_right, max_eq_left, h1, h2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
  · nlinarith
  · have : (c + s) * (c + s) ≤ (b + s) * (b + s) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ a + s by linarith)]
  · have : (b + s) * (b + s) ≤ (a + s) * (a + s) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ c + s by linarith)]
  · obtain rfl : a = c := le_antisymm hac (h2.trans h1)
    nlinarith

lemma mem' (p q : ℕ) {x : ℝ} (hx : 0 < x) : g p q (l x) ∈ Set.Icc (0:ℝ) 1 :=
  g_mem (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith [l_pos hx])

noncomputable def F (p q : ℕ) (x : ℝ) : I := if h : 0 < x then ⟨g p q (l x), mem' p q h⟩ else 0

lemma F_pos (p q : ℕ) {x : ℝ} (h : 0 < x) : (F p q x : ℝ) = g p q (l x) := by simp [F, h]
lemma F_neg (p q : ℕ) {x : ℝ} (h : x ≤ 0) : F p q x = 0 := by simp [F, not_lt.2 h]

lemma F_dist (p q : ℕ) : IsDistFun (F p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    rcases le_or_gt x 0 with hx | hx
    · rw [F_neg _ _ hx]; exact unitInterval.nonneg'
    · rw [← Subtype.coe_le_coe, F_pos _ _ hx, F_pos _ _ (hx.trans_le h)]
      exact g_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith [l_pos hx]) (l_mono hx h)
  · intro x
    rcases le_or_gt x 0 with hx | hx
    · refine (continuousWithinAt_const (b := (0:I))).congr (fun y hy => F_neg _ _ ?_) (F_neg _ _ hx)
      exact (le_of_lt hy).trans hx
    · apply ContinuousAt.continuousWithinAt
      unfold ContinuousAt
      rw [tendsto_subtype_rng, F_pos _ _ hx]
      have hc : ContinuousAt (fun y => g p q (l y)) x := by
        have := l_pos hx
        have h1 : (max (p:ℝ) q + (1 + Real.log (1 + x))) ≠ 0 := by
          have : (0:ℝ) ≤ max (p:ℝ) q := le_max_of_le_left (Nat.cast_nonneg _)
          unfold l at *
          linarith
        have h2 : 1 + x ≠ 0 := by linarith
        unfold g l
        fun_prop (disch := assumption)
      refine hc.tendsto.congr' ?_
      filter_upwards [lt_mem_nhds hx] with y hy
      exact (F_pos _ _ hy).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with y hy
    exact (F_neg _ _ hy).symm
  · rw [tendsto_subtype_rng]
    have hl : Tendsto l atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
    have h2 : Tendsto (fun y => 1 - (max (p:ℝ) q - min (p:ℝ) q) / (max (p:ℝ) q + l y)) atTop
        (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hl))
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have := l_pos hy
    have h3 : (0:ℝ) ≤ max (p:ℝ) q := le_max_of_le_left (Nat.cast_nonneg _)
    rw [F_pos _ _ hy, g]
    have : max (p:ℝ) q + l y ≠ 0 := by linarith
    field_simp
    ring

lemma F_symm (p q : ℕ) : F p q = F q p := by
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [F_neg _ _ hx, F_neg _ _ hx]
  · apply Subtype.ext; rw [F_pos _ _ hx, F_pos _ _ hx, g_comm]

lemma F_self (p : ℕ) {x : ℝ} (hx : 0 < x) : F p p x = 1 := by
  apply Subtype.ext
  have := l_pos hx
  rw [F_pos _ _ hx, g, min_self, max_self, div_self (by positivity)]; rfl

lemma F_menger : IsMenger F (fun a b => a * b) := by
  refine ⟨⟨mul_comm, fun a b c d h1 h2 => mul_le_mul' h1 h2, fun a b c => (mul_assoc a b c).symm,
    mul_one⟩, F_dist, fun p q => F_neg _ _ le_rfl, ?_, F_symm, ?_⟩
  · intro p q
    refine ⟨fun h => ?_, fun h x hx => h ▸ F_self p hx⟩
    have h1 := congrArg Subtype.val (h 1 one_pos)
    have h2 := l_pos one_pos
    have h3 : (0:ℝ) ≤ max (p:ℝ) q := le_max_of_le_left (Nat.cast_nonneg _)
    rw [F_pos _ _ one_pos, g] at h1
    have h4 : min (p:ℝ) q + l 1 = max (p:ℝ) q + l 1 := by
      rwa [div_eq_iff (by linarith), Set.Icc.coe_one, one_mul] at h1
    have h5 : min (p:ℝ) q = max (p:ℝ) q := by linarith
    have h6 : (p:ℝ) = q := le_antisymm
      ((le_max_left _ _).trans (h5.symm.le.trans (min_le_right _ _)))
      ((le_max_right _ _).trans (h5.symm.le.trans (min_le_left _ _)))
    exact_mod_cast h6
  · intro p q r x y hx hy
    show F p q x * F q r y ≤ _
    rcases hx.eq_or_lt with rfl | hx
    · rw [F_neg _ _ le_rfl, zero_mul]; exact unitInterval.nonneg'
    rcases hy.eq_or_lt with rfl | hy
    · rw [F_neg q r le_rfl, mul_zero]; exact unitInterval.nonneg'
    have hxy : 0 < x + y := by linarith
    have a1 := l_pos hx
    have a2 := l_pos hy
    have a3 := l_pos hxy
    rw [← Subtype.coe_le_coe, Set.Icc.coe_mul, F_pos _ _ hx, F_pos _ _ hy, F_pos _ _ hxy]
    have hp : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
    refine le_trans ?_ (g_tri hp hq hr (show 0 < l (x + y) by linarith))
    exact mul_le_mul (g_mono hp hq (by linarith) (l_mono hx (by linarith)))
      (g_mono hq hr (by linarith) (l_mono hy (by linarith))) (g_mem hq hr (by linarith)).1
      (g_mem hp hq (by linarith)).1

lemma F_complete : IsComplete F := by
  intro u hu
  have hl := l_pos one_pos
  obtain ⟨M, hM⟩ := hu 1 one_pos (1 / 2) (by norm_num)
  -- the sequence is bounded from `M` on
  have hb : ∀ n ≥ M, (u n : ℝ) ≤ 2 * (u M + l 1) := by
    intro n hn
    have h := hM M le_rfl n hn
    have h0 : (0:ℝ) ≤ u M := Nat.cast_nonneg _
    have h1 : (u n : ℝ) ≤ max (u M : ℝ) (u n) := le_max_right _ _
    have h2 : min (u M : ℝ) (u n) ≤ u M := min_le_left _ _
    have h3 : (u M : ℝ) ≤ max (u M : ℝ) (u n) := le_max_left _ _
    rw [F_pos _ _ one_pos, g, gt_iff_lt, lt_div_iff₀ (by linarith)] at h
    linarith
  set B : ℝ := 2 * (u M + l 1) with hB
  have hBp : 0 < B + l 1 := by
    have h0 : (0:ℝ) ≤ u M := Nat.cast_nonneg _
    linarith
  obtain ⟨N, hN⟩ := hu 1 one_pos (1 / (B + l 1)) (by positivity)
  -- and constant from `max M N` on
  have hc : ∀ n ≥ max M N, u n = u (max M N) := by
    intro n hn
    have h := hN n (le_trans (le_max_right _ _) hn) (max M N) (le_max_right _ _)
    have b1 := hb n (le_trans (le_max_left _ _) hn)
    have b2 := hb (max M N) (le_max_left _ _)
    generalize u (max M N) = b at *
    generalize u n = a at *
    by_contra hne
    have h0 : (0:ℝ) ≤ a := Nat.cast_nonneg _
    have h3 : (a : ℝ) ≤ max (a : ℝ) b := le_max_left _ _
    have h4 : max (a : ℝ) b ≤ B := max_le b1 b2
    have h5 : min (a : ℝ) b + 1 ≤ max (a : ℝ) b := by
      have : min a b + 1 ≤ max a b := by omega
      exact_mod_cast this
    rw [F_pos _ _ one_pos, g, gt_iff_lt, lt_div_iff₀ (by linarith)] at h
    have h6 : 1 / (B + l 1) * (max (a : ℝ) b + l 1) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hBp]; linarith
    linarith
  refine ⟨u (max M N), fun ε hε lam hlam => ⟨max M N, fun n hn => ?_⟩⟩
  rw [hc n hn, F_self _ hε, Set.Icc.coe_one]
  linarith

lemma F_contr : IsContraction F Nat.succ := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun p q x hx => ?_⟩
  have h2 : 0 < 1 / 2 * x := by positivity
  rw [← Subtype.coe_le_coe, F_pos _ _ hx, F_pos _ _ h2, Nat.cast_succ, Nat.cast_succ, g_shift]
  exact g_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith [l_pos hx]) (l_half hx)

end OMA.P_mo_284437_c2

open OMA.P_mo_284437_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284437_c2.main) := by
  intro h
  obtain ⟨p, hp, -⟩ := h ℕ ⟨0⟩ (fun a b => a * b) F Nat.succ continuous_mul F_menger
    F_complete F_contr
  exact Nat.succ_ne_self p hp
