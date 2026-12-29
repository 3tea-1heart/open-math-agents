import OMAStatements.S_mo_255832_c2

namespace OMA.P_mo_255832_c2
open OMA.S_mo_255832_c2

lemma step {x y z : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hz : z < 0) :
    brun (x, y, z) = (max (x - y) y, min (x - y) y, z) := by
  have h1 : max y z = y := max_eq_left (by linarith)
  have h2 : min y z = z := min_eq_right (by linarith)
  have h3 : min (x - y) z = z := min_eq_right (by linarith)
  have h4 := max_add_min (x - y) y
  simp only [brun, h1, h2, h3, Prod.mk.injEq, true_and, and_true]
  linarith

lemma stepneg {x y z : ℝ} (hx : 0 < x) (hy : y < 0) (hz : z ≤ y) :
    brun (x, y, z) = (x - y, y, z) := by
  have h1 : max y z = y := max_eq_left hz
  have h2 : min y z = z := min_eq_right hz
  have h3 : min (x - y) z = z := min_eq_right (by linarith)
  have h4 : max (x - y) y = x - y := max_eq_left (by linarith)
  simp only [brun, h1, h2, h3, h4, Prod.mk.injEq, true_and, and_true]
  ring

lemma iterneg {x y z : ℝ} (hx : 0 < x) (hy : y < 0) (hz : z ≤ y) (n : ℕ) :
    brun^[n] (x, y, z) = (x - n * y, y, z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n : ℝ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.le
    rw [Function.iterate_succ_apply', ih, stepneg (by linarith) hy hz]
    push_cast
    simp only [Prod.mk.injEq, and_true]
    ring

lemma inv {r₁ r₂ z : ℝ} (h2 : 0 < r₂) (h12 : r₂ ≤ r₁) (hz : z < 0) (n : ℕ) :
    ∃ x y : ℝ, ∃ i j k l : ℕ, brun^[n] (r₁, r₂, z) = (x, y, z) ∧ 0 ≤ y ∧ y ≤ x ∧ 0 < x ∧
      r₁ = i * x + j * y ∧ r₂ = k * x + l * y := by
  induction n with
  | zero => exact ⟨r₁, r₂, 1, 0, 0, 1, by simp, h2.le, h12, by linarith, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x, y, i, j, k, l, he, hy, hxy, hx, e1, e2⟩ := ih
    rw [Function.iterate_succ_apply', he, step hy hxy hz]
    rcases le_total y (x - y) with h | h
    · refine ⟨x - y, y, i, i + j, k, k + l, by rw [max_eq_left h, min_eq_right h], hy, h,
        by rcases hy.eq_or_lt with h0 | h0 <;> linarith, ?_, ?_⟩ <;> push_cast <;> linarith
    · refine ⟨y, x - y, i + j, i, k + l, k, by rw [max_eq_right h, min_eq_left h],
        by linarith, h, by linarith, ?_, ?_⟩ <;> push_cast <;> linarith

lemma fix {z g : ℝ} (hz : z < 0) (hg : 0 < g) (N : ℕ) : ∀ I K : ℕ, I + K ≤ N → K ≤ I →
    ∃ m : ℕ, brun^[m + 1] ((I : ℝ) * g, (K : ℝ) * g, z) =
      brun^[m] ((I : ℝ) * g, (K : ℝ) * g, z) := by
  induction N with
  | zero =>
    intro I K h _
    obtain rfl : I = 0 := by omega
    obtain rfl : K = 0 := by omega
    refine ⟨0, ?_⟩
    simp [step le_rfl le_rfl hz]
  | succ N ih =>
    intro I K h hKI
    have hKI' : (K : ℝ) * g ≤ I * g := by gcongr
    have hs := step (x := I * g) (y := K * g) (by positivity) hKI' hz
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · refine ⟨0, ?_⟩
      have : 0 ≤ (I : ℝ) * g := by positivity
      simp only [Nat.cast_zero, zero_mul, sub_zero] at hs ⊢
      simp [hs, this]
    · have e : (I : ℝ) * g - K * g = ((I - K : ℕ) : ℝ) * g := by
        rw [Nat.cast_sub hKI]; ring
      rw [e] at hs
      rcases le_total K (I - K) with h' | h'
      · have h'' : (K : ℝ) * g ≤ ((I - K : ℕ) : ℝ) * g := by gcongr
        rw [max_eq_left h'', min_eq_right h''] at hs
        obtain ⟨m, hm⟩ := ih (I - K) K (by omega) h'
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hs, hm, Function.iterate_succ_apply, hs]⟩
      · have h'' : ((I - K : ℕ) : ℝ) * g ≤ (K : ℝ) * g := by gcongr
        rw [max_eq_right h'', min_eq_left h''] at hs
        obtain ⟨m, hm⟩ := ih K (I - K) (by omega) h'
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hs, hm, Function.iterate_succ_apply, hs]⟩

lemma commonDen (p : ℚ) (hp : 0 < p) (d : ℕ) (hd : 0 < d) :
    ((p.num.toNat * d : ℕ) : ℝ) * (1 / ((p.den : ℝ) * d)) = p := by
  have h1 : ((p.num.toNat : ℕ) : ℝ) = (p.num : ℝ) := by
    have : ((p.num.toNat : ℕ) : ℤ) = p.num := Int.toNat_of_nonneg (Rat.num_pos.2 hp).le
    exact_mod_cast this
  have h2 : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.den_nz
  have h3 : (d : ℝ) ≠ 0 := by positivity
  push_cast
  rw [h1]
  conv_rhs => rw [Rat.cast_def]
  field_simp

lemma ratPeriodic {p q : ℚ} {z : ℝ} (hq : 0 < q) (hpq : q ≤ p) (hz : z < 0) :
    EventuallyPeriodic ((p : ℝ), (q : ℝ), z) := by
  have hp : 0 < p := hq.trans_le hpq
  have e1 := commonDen p hp q.den q.den_pos
  have e2 := commonDen q hq p.den p.den_pos
  rw [mul_comm (q.den : ℝ)] at e2
  have hdp : (0 : ℝ) < p.den := by exact_mod_cast p.den_pos
  have hdq : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hg : (0 : ℝ) < 1 / ((p.den : ℝ) * q.den) := by positivity
  have hle : q.num.toNat * p.den ≤ p.num.toNat * q.den := by
    have : (q : ℝ) ≤ p := by exact_mod_cast hpq
    rw [← e1, ← e2] at this
    exact_mod_cast le_of_mul_le_mul_right this hg
  obtain ⟨m, hm⟩ := fix hz hg _ _ _ le_rfl hle
  rw [e1, e2] at hm
  exact ⟨m, m + 1, by omega, 1, one_ne_zero, by rw [hm, one_smul]⟩

lemma rational_of_periodic {r₁ r₂ z : ℝ} (h2 : 0 < r₂) (h12 : r₂ ≤ r₁) (hz : z < 0)
    (h : EventuallyPeriodic (r₁, r₂, z)) :
    ∃ g : ℝ, ∃ i k : ℕ, 0 < g ∧ r₁ = i * g ∧ r₂ = k * g := by
  obtain ⟨m, n, hmn, c, -, hc⟩ := h
  set S : ℕ → ℝ := fun n => (brun^[n] (r₁, r₂, z)).1 + (brun^[n] (r₁, r₂, z)).2.1 with hS
  have hstep : ∀ n, S (n + 1) = S n - (brun^[n] (r₁, r₂, z)).2.1 ∧
      0 ≤ (brun^[n] (r₁, r₂, z)).2.1 := by
    intro n
    obtain ⟨x, y, i, j, k, l, he, hy, hxy, hx, -, -⟩ := inv h2 h12 hz n
    simp only [hS, Function.iterate_succ_apply', he, step hy hxy hz, max_add_min]
    exact ⟨by ring, hy⟩
  have hanti : Antitone S := antitone_nat_of_succ_le fun n => by linarith [(hstep n).1, (hstep n).2]
  obtain ⟨x, y, i, j, k, l, he, hy, hxy, hx, e1, e2⟩ := inv h2 h12 hz m
  obtain ⟨x', y', _, _, _, _, he', -⟩ := inv h2 h12 hz n
  have hle := hanti (Nat.succ_le_of_lt hmn)
  have hs := (hstep m).1
  rw [he, he'] at hc
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have hc1 : c = 1 := by
    have : (c - 1) * z = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  subst hc1
  have hSn : S n = x' + y' := by simp only [hS, he']
  have hSm : S m = x + y := by simp only [hS, he]
  rw [he] at hs
  simp only [Nat.succ_eq_add_one] at hle hs
  have hy0 : y = 0 := by linarith
  subst hy0
  exact ⟨x, i, k, hx, by linarith, by linarith⟩

end OMA.P_mo_255832_c2

open OMA.S_mo_255832_c2 OMA.P_mo_255832_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_255832_c2.main := by
  intro a b r₁ r₂ r₃ h12 h23 hpoly
  have p0 := hpoly 0
  have p1 := hpoly 1
  have p2 := hpoly (-1)
  have hsum : r₃ = -(r₁ + r₂) := by linarith
  have hb : (b : ℝ) = r₁ * r₂ * (r₁ + r₂) := by rw [hsum] at p0; linarith
  have ha : (a : ℝ) = -(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
    rw [hsum] at p1 p2; linarith
  by_cases hb0 : b = 0
  · refine iff_of_true ?_ (Or.inl hb0)
    have h1 : 0 ≤ r₁ := by linarith
    have h2 : r₂ = 0 := by
      rw [hb0, Rat.cast_zero] at hb
      rcases mul_eq_zero.1 hb.symm with h | h
      · rcases mul_eq_zero.1 h with h | h <;> linarith
      · linarith
    subst h2
    refine ⟨0, 1, by omega, 1, one_ne_zero, ?_⟩
    have h3 : r₃ ≤ 0 := h23
    simp [brun, h1, h3, h3.trans h1]
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  have h2 : r₂ ≠ 0 := by rintro rfl; simp at hb; exact hb0 hb
  have h1 : 0 < r₁ := by
    rcases lt_or_ge 0 r₁ with h | h
    · exact h
    · exact absurd (by linarith : r₂ = 0) h2
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · refine iff_of_false ?_ ?_
    · rintro ⟨m, n, hmn, c, -, hc⟩
      rw [iterneg h1 hneg h23, iterneg h1 hneg h23] at hc
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hc
      obtain ⟨c1, c2, -⟩ := hc
      have hc1 : c = 1 := by
        have : (c - 1) * r₂ = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h h2
      subst hc1
      have : ((n : ℝ) - m) * r₂ = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · have : (m : ℝ) < n := by exact_mod_cast hmn
        linarith
      · exact h2 h
    · rintro (h | ⟨h, -⟩)
      · exact hb0 h
      · linarith
  have h3 : r₃ < 0 := by linarith
  constructor
  · intro h
    refine Or.inr ⟨hpos, ?_⟩
    obtain ⟨g, i, k, hg, e1, e2⟩ := rational_of_periodic hpos h12 h3 h
    have hi : (0 : ℝ) < i := by
      rw [e1] at h1; exact pos_of_mul_pos_left h1 hg.le
    have hk : (0 : ℝ) < k := by
      rw [e2] at hpos; exact pos_of_mul_pos_left hpos hg.le
    have hgq : g = (((b / (i * k * (i + k))) / (-a / (i ^ 2 + i * k + k ^ 2)) : ℚ) : ℝ) := by
      push_cast
      rw [ha, hb, e1, e2]
      field_simp
    generalize ((b / (i * k * (i + k))) / (-a / (i ^ 2 + i * k + k ^ 2)) : ℚ) = t at hgq
    refine ⟨i * t, k * t, -(i * t + k * t), ?_, ?_, ?_⟩ <;> push_cast <;> rw [← hgq]
    · exact e1
    · exact e2
    · rw [hsum, e1, e2]
  · rintro (h | ⟨-, p, q, s, rfl, rfl, rfl⟩)
    · exact absurd h hb0
    · exact ratPeriodic (by exact_mod_cast hpos) (by exact_mod_cast h12) h3
