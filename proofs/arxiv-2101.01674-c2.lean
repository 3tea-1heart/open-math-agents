import OMAStatements.S_arxiv_2101_01674_c2

open Complex Finset
open scoped commutatorElement
open OMA.S_arxiv_2101_01674_c2

namespace OMA.P_arxiv_2101_01674_c2

/-- one-factor S-entry in terms of z = A^2 -/
noncomputable def T (z : ℂ) (i j : ℕ) : ℂ :=
  (-1) ^ (i + j) * ((z ^ ((i + 1) * (j + 1)) - (z⁻¹) ^ ((i + 1) * (j + 1))) / (z - z⁻¹))

/-- fold a periodic even sum -/
lemma fold (p s : ℕ) (hp : 2 ≤ p) (hs : s < 2) (g : ℕ → ℂ) (h0 : g 0 = 0) (h1 : g p = 0)
    (hr : ∀ m, m ≤ 2 * p → g (2 * p - m) = g m) :
    ∑ t ∈ range p, g (2 * t + (1 - s)) = 2 * ∑ m ∈ range (p - 1), if m % 2 = s then g (m + 1) else 0 := by
  set h : ℕ → ℂ := fun M => if M % 2 = 1 - s then g M else 0 with hh
  have e1 : ∀ n, ∑ t ∈ range n, g (2 * t + (1 - s)) = ∑ M ∈ range (2 * n), h M := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ]
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl
      · simp [hh, Nat.add_mod]
      · simp [hh, Nat.add_mod]
  rw [e1]
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have e2 : ∑ M ∈ range (n + 1), h M = ∑ m ∈ range n, if m % 2 = s then g (m + 1) else 0 := by
    rw [sum_range_succ']
    have : h 0 = 0 := by simp [hh, h0]
    rw [this, add_zero]
    apply sum_congr rfl
    intro m _
    simp only [hh]
    have : (m + 1) % 2 = 1 - s ↔ m % 2 = s := by omega
    simp [this]
  have e3 : ∑ M ∈ range (n + 1), h (n + 1 + M) = ∑ m ∈ range n, if m % 2 = s then g (m + 1) else 0 := by
    rw [sum_range_succ']
    have : h (n + 1 + 0) = 0 := by simp [hh, h1]
    rw [this, add_zero, ← sum_range_reflect]
    apply sum_congr rfl
    intro m hm
    rw [mem_range] at hm
    have e : n + 1 + (n - 1 - m + 1) = 2 * (n + 1) - (m + 1) := by omega
    simp only [hh]
    rw [e, hr _ (by omega)]
    have : (2 * (n + 1) - (m + 1)) % 2 = 1 - s ↔ m % 2 = s := by omega
    simp [this]
  rw [two_mul (n + 1), sum_range_add, e2, e3, two_mul]
  rfl

/-- geometric sums -/
lemma geo (p : ℕ) (w : ℂ) (hw : IsPrimitiveRoot w p) (e : ℕ) :
    ∑ t ∈ range p, (w ^ e) ^ t = if p ∣ e then (p : ℂ) else 0 := by
  split_ifs with h
  · rw [(hw.pow_eq_one_iff_dvd e).2 h]; simp
  · have h1 : w ^ e ≠ 1 := fun h' => h ((hw.pow_eq_one_iff_dvd e).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow, sub_self, zero_div]

lemma key (p : ℕ) (hp : 2 ≤ p) (z ε : ℂ) (h1 : z ^ p = ε) (hε : ε = 1 ∨ ε = -1)
    (h2 : IsPrimitiveRoot (z ^ 2) p) (i j s : ℕ) (hi : i < p - 1) (hj : j < p - 1) (hs : s < 2) :
    ∑ m ∈ range (p - 1), (if m % 2 = s then T z i m * T z m j else 0) =
      (-1) ^ (i + j) * (-(p : ℂ) / (z - z⁻¹) ^ 2) *
        ((if i = j then 1 else 0) - ε ^ (1 - s) * (if i + j + 2 = p then 1 else 0)) := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h1
    rcases hε with h | h <;> simp [h] at h1
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  have hεi : ε⁻¹ = ε := by rcases hε with h | h <;> simp [h]
  have h2p : z ^ (2 * p) = 1 := by rw [two_mul, pow_add, h1, hε2]
  have h2' : IsPrimitiveRoot (z⁻¹ ^ 2) p := by rw [inv_pow]; exact h2.inv
  have h1' : z⁻¹ ^ p = ε := by rw [inv_pow, h1, hεi]
  -- g
  set g : ℕ → ℂ := fun m => (z ^ ((i + 1) * m) - z⁻¹ ^ ((i + 1) * m)) *
    (z ^ ((j + 1) * m) - z⁻¹ ^ ((j + 1) * m)) with hg
  have hflip : ∀ a m, m ≤ 2 * p → z ^ (a * (2 * p - m)) = z⁻¹ ^ (a * m) := by
    intro a m hm
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← mul_add,
      Nat.sub_add_cancel hm, mul_comm, pow_mul, h2p, one_pow]
  have hflip' : ∀ a m, m ≤ 2 * p → z⁻¹ ^ (a * (2 * p - m)) = z ^ (a * m) := by
    intro a m hm
    rw [inv_pow, hflip a m hm, inv_pow, inv_inv]
  have hf := fold p s hp hs g (by simp [hg])
    (by simp only [hg]; rw [mul_comm (i + 1), pow_mul, pow_mul, h1, h1']; simp)
    (by
      intro m hm
      simp only [hg]
      rw [hflip _ _ hm, hflip _ _ hm, hflip' _ _ hm, hflip' _ _ hm]; ring)
  have hsum : ∀ (w : ℂ) (e : ℕ), IsPrimitiveRoot (w ^ 2) p →
      ∑ t ∈ range p, w ^ (e * (2 * t + (1 - s))) = w ^ (e * (1 - s)) * if p ∣ e then (p : ℂ) else 0 := by
    intro w e hw
    rw [← geo p _ hw e, mul_sum]
    apply sum_congr rfl
    intro t _
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  -- wlog-free: difference exponent
  obtain ⟨d, w, hw, hwz, hd⟩ : ∃ (d : ℕ) (w : ℂ), IsPrimitiveRoot (w ^ 2) p ∧ w ≠ 0 ∧
      (∀ m, z ^ ((i + 1) * m) * z⁻¹ ^ ((j + 1) * m) = w ^ (d * m) ∧
        z⁻¹ ^ ((i + 1) * m) * z ^ ((j + 1) * m) = w⁻¹ ^ (d * m)) ∧ (p ∣ d ↔ i = j) ∧ (i = j → d = 0) := by
    rcases le_total j i with h | h
    · refine ⟨i - j, z, h2, hz, ?_, ?_, by omega⟩
      · intro m
        have e : (i + 1) * m = (i - j) * m + (j + 1) * m := by rw [← add_mul]; congr 1; omega
        have hz' := pow_ne_zero ((j + 1) * m) hz
        rw [e, pow_add, pow_add, inv_pow z ((j + 1) * m)]
        constructor
        · field_simp
        · field_simp
      · constructor
        · intro hh
          have := Nat.eq_zero_of_dvd_of_lt hh (by omega)
          omega
        · rintro rfl; simp
    · refine ⟨j - i, z⁻¹, h2', inv_ne_zero hz, ?_, ?_, by omega⟩
      · intro m
        have e : (j + 1) * m = (j - i) * m + (i + 1) * m := by rw [← add_mul]; congr 1; omega
        have hz' := pow_ne_zero ((i + 1) * m) hz
        rw [e, pow_add, pow_add, inv_pow z ((i + 1) * m), inv_inv]
        constructor
        · field_simp
        · field_simp
      · constructor
        · intro hh
          have := Nat.eq_zero_of_dvd_of_lt hh (by omega)
          omega
        · rintro rfl; simp
  have hw' : IsPrimitiveRoot (w⁻¹ ^ 2) p := by rw [inv_pow]; exact hw.inv
  have hgsum : ∑ t ∈ range p, g (2 * t + (1 - s)) =
      2 * p * (ε ^ (1 - s) * (if i + j + 2 = p then 1 else 0) - (if i = j then 1 else 0)) := by
    have : ∀ m, g m = z ^ ((i + j + 2) * m) + z⁻¹ ^ ((i + j + 2) * m) - w ^ (d * m) - w⁻¹ ^ (d * m) := by
      intro m
      simp only [hg]
      rw [← (hd.1 m).1, ← (hd.1 m).2, show (i + j + 2) * m = (i + 1) * m + (j + 1) * m by ring,
        pow_add, pow_add]
      ring
    simp only [this]
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hsum z _ h2, hsum _ _ h2', hsum _ _ hw,
      hsum _ _ hw']
    have hdiv : p ∣ i + j + 2 ↔ i + j + 2 = p := by
      constructor
      · rintro ⟨k, hk⟩
        have : k = 1 := by
          rcases Nat.lt_or_ge k 2 with h | h
          · interval_cases k
            · omega
            · rfl
          · have := Nat.mul_le_mul_left p h
            omega
        subst this; omega
      · intro h; rw [h]
    simp only [hdiv, hd.2.1]
    have c1 : ∀ b : ℕ, i + j + 2 = p → z ^ ((i + j + 2) * b) = ε ^ b ∧ z⁻¹ ^ ((i + j + 2) * b) = ε ^ b := by
      intro b h; rw [h, pow_mul, pow_mul, h1, h1']; simp
    have c2 := hd.2.2
    split_ifs with a b b
    · rw [(c1 _ a).1, (c1 _ a).2, c2 b]; simp; ring
    · rw [(c1 _ a).1, (c1 _ a).2]; ring
    · rw [c2 b]; simp; ring
    · simp
  have hden : ∑ m ∈ range (p - 1), (if m % 2 = s then T z i m * T z m j else 0) =
      (-1) ^ (i + j) / (z - z⁻¹) ^ 2 * ∑ m ∈ range (p - 1), if m % 2 = s then g (m + 1) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    split_ifs
    · simp only [T, hg]
      have : ((-1 : ℂ)) ^ (i + m) * (-1) ^ (m + j) = (-1) ^ (i + j) := by
        rw [← pow_add, show i + m + (m + j) = i + j + 2 * m by ring, pow_add, pow_mul]; simp
      rw [← this, mul_comm (m + 1) (j + 1)]
      generalize z ^ ((i + 1) * (m + 1)) - z⁻¹ ^ ((i + 1) * (m + 1)) = X
      generalize z ^ ((j + 1) * (m + 1)) - z⁻¹ ^ ((j + 1) * (m + 1)) = Y
      generalize z - z⁻¹ = W
      ring
    · simp
  rw [hden]
  have hh : ∑ m ∈ range (p - 1), (if m % 2 = s then g (m + 1) else 0) =
     p * (ε ^ (1 - s) * (if i + j + 2 = p then 1 else 0) - (if i = j then 1 else 0)) := by
    have := hf.symm.trans hgsum
    linear_combination this / 2
  rw [hh]; ring

lemma flip (p : ℕ) (z ε : ℂ) (h1 : z ^ p = ε) (hε : ε = 1 ∨ ε = -1) (i j : ℕ) (hi : i < p - 1) :
    T z (p - 2 - i) j = -((-1) ^ p * ε ^ (j + 1)) * T z i j := by
  have hz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h1
    rcases hε with h | h <;> simp [h] at h1
  have hεi : ε⁻¹ = ε := by rcases hε with h | h <;> simp [h]
  have h1' : z⁻¹ ^ p = ε := by rw [inv_pow, h1, hεi]
  have gen : ∀ w : ℂ, w ≠ 0 → w ^ p = ε → w ^ ((p - 2 - i + 1) * (j + 1)) = ε ^ (j + 1) * w⁻¹ ^ ((i + 1) * (j + 1)) := by
    intro w hw h
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hw), ← pow_add, ← add_mul,
      show p - 2 - i + 1 + (i + 1) = p by omega, pow_mul, h]
  unfold T
  rw [gen z hz h1, gen z⁻¹ (inv_ne_zero hz) h1', inv_inv]
  have : ((-1 : ℂ)) ^ (p - 2 - i + j) = (-1) ^ p * (-1) ^ (i + j) := by
    rw [← pow_add, show p + (i + j) = p - 2 - i + j + 2 * (i + 1) by omega, pow_add _ _ (2 * (i + 1)), pow_mul]; simp
  rw [this]; ring


/-! homs -/
lemma hom_iff (p : Fin 3 → ℕ) (q : Fin 3 → ℤ) :
    IsZ2Trivial (PresentedGroup (seifertRels p q)) ↔
      ∀ (x : Fin 3 → ZMod 2) (h : ZMod 2), (∀ k, (p k : ZMod 2) * x k + (q k : ZMod 2) * h = 0) →
        x 0 + x 1 + x 2 = 0 → x = 0 ∧ h = 0 := by
  constructor
  · intro H x h h1 h2
    let f : Option (Fin 3) → Multiplicative (ZMod 2) := fun o => Multiplicative.ofAdd (o.elim h x)
    have hf : ∀ w ∈ seifertRels p q, FreeGroup.lift f w = 1 := by
      rintro w (⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl)
      · simp only [map_mul, map_pow, map_zpow, FreeGroup.lift_apply_of, f, Option.elim]
        rw [← ofAdd_nsmul, ← ofAdd_zsmul, ← ofAdd_add, nsmul_eq_mul, zsmul_eq_mul, h1 k, ofAdd_zero]
      · rw [map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
      · simp only [map_mul, FreeGroup.lift_apply_of, f, Option.elim]
        rw [← ofAdd_add, ← ofAdd_add, h2, ofAdd_zero]
    have h3 := H (PresentedGroup.toGroup hf)
    have h4 : ∀ o, f o = 1 := by
      intro o
      rw [← PresentedGroup.toGroup.of hf, h3]; rfl
    refine ⟨funext fun k => ?_, ?_⟩
    · exact ofAdd_eq_one.1 (h4 (some k))
    · exact ofAdd_eq_one.1 (h4 none)
  · intro H f
    have hr : ∀ w ∈ seifertRels p q, f (PresentedGroup.mk _ w) = 1 := by
      intro w hw
      rw [PresentedGroup.one_of_mem hw, map_one]
    have := H (fun k => Multiplicative.toAdd (f (PresentedGroup.of (some k))))
      (Multiplicative.toAdd (f (PresentedGroup.of none))) ?_ ?_
    · apply PresentedGroup.ext
      rintro (_ | k)
      · exact this.2
      · exact congrFun this.1 k
    · intro k
      have := hr _ (Or.inl ⟨k, rfl⟩)
      simp only [map_mul, map_pow, map_zpow] at this
      have := congrArg Multiplicative.toAdd this
      simp [toAdd_mul, toAdd_pow, toAdd_zpow] at this
      exact this
    · have := hr _ (Or.inr (Or.inr rfl))
      simp only [map_mul] at this
      exact congrArg Multiplicative.toAdd this

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
lemma arith0 : ∀ P0 P1 P2 Q0 Q1 Q2 : ZMod 2, (P0 = 0 → Q0 = 1) → (P1 = 0 → Q1 = 1) → (P2 = 0 → Q2 = 1) →
    ((∀ x0 x1 x2 h : ZMod 2, P0 * x0 + Q0 * h = 0 → P1 * x1 + Q1 * h = 0 → P2 * x2 + Q2 * h = 0 →
        x0 + x1 + x2 = 0 → (x0 = 0 ∧ x1 = 0 ∧ x2 = 0) ∧ h = 0) ↔
      ((P0 = 1 ∧ P1 = 1 ∧ P2 = 1 ∧ Q0 + Q1 + Q2 = 1) ∨ (P0 = 0 ∧ P1 = 1 ∧ P2 = 1) ∨
        (P0 = 1 ∧ P1 = 0 ∧ P2 = 1) ∨ (P0 = 1 ∧ P1 = 1 ∧ P2 = 0))) := by
  decide +kernel

lemma arith : ∀ P Q : Fin 3 → ZMod 2, (∀ k, P k = 0 → Q k = 1) →
    ((∀ (x : Fin 3 → ZMod 2) (h : ZMod 2), (∀ k, P k * x k + Q k * h = 0) →
        x 0 + x 1 + x 2 = 0 → x = 0 ∧ h = 0) ↔
      ((P 0 = 1 ∧ P 1 = 1 ∧ P 2 = 1 ∧ Q 0 + Q 1 + Q 2 = 1) ∨ (P 0 = 0 ∧ P 1 = 1 ∧ P 2 = 1) ∨
        (P 0 = 1 ∧ P 1 = 0 ∧ P 2 = 1) ∨ (P 0 = 1 ∧ P 1 = 1 ∧ P 2 = 0))) := by
  intro P Q h
  rw [← arith0 _ _ _ _ _ _ (h 0) (h 1) (h 2)]
  constructor
  · intro H x0 x1 x2 t h0 h1 h2 h3
    have := H ![x0, x1, x2] t (by intro k; fin_cases k <;> assumption) h3
    exact ⟨⟨congrFun this.1 0, congrFun this.1 1, congrFun this.1 2⟩, this.2⟩
  · intro H x t h1 h2
    have := H _ _ _ t (h1 0) (h1 1) (h1 2) h2
    refine ⟨funext fun k => ?_, this.2⟩
    fin_cases k
    exacts [this.1.1, this.1.2.1, this.1.2.2]

lemma par (p : Fin 3 → ℕ) (q s r : Fin 3 → ℤ) (h : ∀ k, p k * s k - q k * r k = 1) (k : Fin 3)
    (hk : Even (p k)) : Odd (q k) := by
  have := h k
  rw [← Int.not_even_iff_odd]
  intro h2
  have h3 : Even (p k * s k - q k * r k : ℤ) :=
    ((Int.even_coe_nat _).2 hk |>.mul_right _).sub (h2.mul_right _)
  rw [this] at h3
  exact absurd h3 (by decide)

lemma triv_iff (p : Fin 3 → ℕ) (q s r : Fin 3 → ℤ) (h : ∀ k, p k * s k - q k * r k = 1) :
    IsZ2Trivial (PresentedGroup (seifertRels p q)) ↔
      ((Odd (p 0) ∧ Odd (p 1) ∧ Odd (p 2) ∧ Odd (q 0 + q 1 + q 2)) ∨
        (Even (p 0) ∧ Odd (p 1) ∧ Odd (p 2)) ∨
        (Odd (p 0) ∧ Even (p 1) ∧ Odd (p 2)) ∨ (Odd (p 0) ∧ Odd (p 1) ∧ Even (p 2))) := by
  rw [hom_iff, arith (fun k => (p k : ZMod 2)) (fun k => (q k : ZMod 2))]
  · simp only [ZMod.natCast_eq_one_iff_odd, ZMod.natCast_eq_zero_iff_even]
    rw [← ZMod.intCast_eq_one_iff_odd]
    push_cast
    rfl
  · intro k hk
    exact ZMod.intCast_eq_one_iff_odd.2 (par p q s r h k (ZMod.natCast_eq_zero_iff_even.1 hk))

/-! torus -/
lemma torus_hom (a b c d : ℤ) : ¬ IsZ2Trivial (PresentedGroup (torusRels a b c d)) := by
  intro H
  let f : Fin 3 → Multiplicative (ZMod 2) := ![1, 1, Multiplicative.ofAdd 1]
  have hf : ∀ w ∈ torusRels a b c d, FreeGroup.lift f w = 1 := by
    rintro w (rfl | rfl | rfl)
    · simp [f]
    · simp [f]
    · simp [f]
  have h3 := H (PresentedGroup.toGroup hf)
  have h4 : f 2 = 1 := by
    rw [← PresentedGroup.toGroup.of hf, h3]; rfl
  revert h4
  simp only [f]
  decide

lemma torus_det (N m : ℤ) : ¬ IsUnit (torusS N m).det := by
  rw [Matrix.det_zero_of_row_eq (i := Sum.inl 0) (j := Sum.inl 1) (by simp)]
  · simp
  · funext j
    rcases j with j | j <;> simp [torusS]

/-! the integers c_k -/
lemma cval_facts (p : ℕ) (q s r : ℤ) (h : p * s - q * r = 1) :
    IsCoprime (cval p q s r) p ∧ (Odd (cval p q s r) ↔ Odd q) := by
  unfold cval
  split_ifs with hq
  · refine ⟨⟨q, s - q ^ 2 * s, by linear_combination h⟩, ?_⟩
    simp only [hq, iff_true]
    have e : p * q * s - r = q + r * (q ^ 2 - 1) := by linear_combination q * h
    rw [e]
    exact hq.add_even ((Odd.sub_odd (hq.pow) odd_one).mul_left _)
  · refine ⟨⟨q, -(q ^ 2 * s + p - 2 - s * (p - 1) ^ 2), by linear_combination ((p : ℤ) - 1) ^ 2 * h⟩, ?_⟩
    simp only [hq, iff_false, Int.not_odd_iff_even]
    have hq' := Int.not_odd_iff_even.1 hq
    have hp : Odd (p : ℤ) := by
      by_contra hp
      have h3 : Even (p * s - q * r : ℤ) :=
        ((Int.not_odd_iff_even.1 hp).mul_right _).sub (hq'.mul_right _)
      rw [h] at h3
      exact absurd h3 (by decide)
    refine ((hq'.mul_left _).mul_right _).sub (Even.mul_left ?_ _)
    exact (hp.sub_odd odd_one).pow_of_ne_zero (by norm_num)

noncomputable def zz (p : ℕ) (c : ℤ) : ℂ := exp (Real.pi * I * c / p)

lemma zz_prim (p : ℕ) (hp : 2 ≤ p) (c : ℤ) (h : IsCoprime c p) : IsPrimitiveRoot (zz p c ^ 2) p := by
  have h1 := (Complex.isPrimitiveRoot_exp p (by omega)).zpow_of_gcd_eq_one c (Int.isCoprime_iff_gcd_eq_one.1 h)
  suffices e : zz p c ^ 2 = exp (2 * Real.pi * I / p) ^ c by
    rw [e]; exact h1
  unfold zz
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

lemma zz_pow (p : ℕ) (hp : 2 ≤ p) (c : ℤ) : zz p c ^ p = if Odd c then -1 else 1 := by
  have hp' : (p : ℂ) ≠ 0 := by norm_cast; omega
  unfold zz
  rw [← Complex.exp_nat_mul, show (p : ℂ) * (Real.pi * I * c / p) = c * (Real.pi * I) by field_simp,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_odd_iff_even.1 h).neg_one_zpow


lemma tlj_eq (p : ℕ) (c : ℤ) (i j : ℕ) : tljS (kauffman p c) i j = T (zz p c) i j := by
  have h2 : kauffman p c ^ (2 : ℤ) = zz p c := by
    unfold kauffman zz
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_pow, ← Complex.exp_nat_mul]
    norm_num
    congr 1
    ring
  have h3 : ∀ n : ℕ, kauffman p c ^ (2 * (n : ℤ)) = zz p c ^ n := by
    intro n; rw [zpow_mul, h2, zpow_natCast]
  have h4 : ∀ n : ℕ, kauffman p c ^ (-2 * (n : ℤ)) = (zz p c)⁻¹ ^ n := by
    intro n; rw [show -2 * (n : ℤ) = -(2 * n) by ring, zpow_neg, h3, inv_pow]
  unfold tljS qint T
  rw [show ((i : ℤ) + 1) * (j + 1) = (((i + 1) * (j + 1) : ℕ) : ℤ) by push_cast; ring, h3, h4,
    zpow_neg, h2]

/-- data attached to the three fibers -/
structure Good (p : Fin 3 → ℕ) (z ε : Fin 3 → ℂ) : Prop where
  two : ∀ k, 2 ≤ p k
  pow : ∀ k, z k ^ p k = ε k
  sgn : ∀ k, ε k = 1 ∨ ε k = -1
  prim : ∀ k, IsPrimitiveRoot (z k ^ 2) (p k)
  ev : ∀ k, Even (p k) → ε k = -1

noncomputable def M (p : Fin 3 → ℕ) (z : Fin 3 → ℂ) : Matrix (Label p) (Label p) ℂ :=
  Matrix.of fun i j => ∏ k, T (z k) (i.1 k : ℕ) (j.1 k : ℕ)

lemma sum_label (p : Fin 3 → ℕ) (f : Fin 3 → ℕ → ℂ) :
    ∑ m : Label p, ∏ k, f k (m.1 k : ℕ) =
      ∑ s ∈ range 2, ∏ k, ∑ m ∈ range (p k - 1), if m % 2 = s then f k m else 0 := by
  have h1 : ∀ s, ∏ k, ∑ m ∈ range (p k - 1), (if m % 2 = s then f k m else 0) =
      ∑ m : (k : Fin 3) → Fin (p k - 1), ∏ k, if (m k : ℕ) % 2 = s then f k (m k) else 0 := by
    intro s
    have : ∀ k, ∑ m ∈ range (p k - 1), (if m % 2 = s then f k m else 0) =
        ∑ m : Fin (p k - 1), if (m : ℕ) % 2 = s then f k m else 0 := fun k =>
      Finset.sum_range (fun m => if m % 2 = s then f k m else 0)
    simp only [this]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [h1]
  rw [sum_comm]
  rw [← Finset.sum_subtype (univ.filter fun j : (k : Fin 3) → Fin (p k - 1) =>
    ∀ k l, (j k : ℕ) % 2 = (j l : ℕ) % 2) (by simp) (fun j => ∏ k, f k (j k : ℕ)), Finset.sum_filter]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp only [Fin.prod_univ_three, Fin.forall_fin_succ, Fin.forall_fin_zero]
  have a0 := Nat.mod_two_eq_zero_or_one (j 0)
  have a1 := Nat.mod_two_eq_zero_or_one (j 1)
  have a2 := Nat.mod_two_eq_zero_or_one (j 2)
  rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
    simp [a0, a1, a2]

noncomputable def W (p : Fin 3 → ℕ) (ε : Fin 3 → ℂ) (a b : Fin 3 → ℕ) : ℂ :=
  ∑ s ∈ range 2, ∏ k, ((if a k = b k then 1 else 0) - ε k ^ (1 - s) * (if a k + b k + 2 = p k then 1 else 0))

lemma sq_apply (p : Fin 3 → ℕ) (z ε : Fin 3 → ℂ) (h : Good p z ε) (i j : Label p) :
    (M p z * M p z) i j = (∏ k, ((-1) ^ ((i.1 k : ℕ) + (j.1 k : ℕ)) * (-(p k : ℂ) / (z k - (z k)⁻¹) ^ 2))) *
      W p ε (fun k => i.1 k) (fun k => j.1 k) := by
  rw [Matrix.mul_apply]
  simp only [M, Matrix.of_apply, ← prod_mul_distrib]
  rw [sum_label p (fun k m => T (z k) (i.1 k) m * T (z k) m (j.1 k)), W, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  exact key (p k) (h.two k) (z k) (ε k) (h.pow k) (h.sgn k) (h.prim k) _ _ s (i.1 k).2 (j.1 k).2 (mem_range.1 hs)

lemma unit_of_W (p : Fin 3 → ℕ) (z ε : Fin 3 → ℂ) (h : Good p z ε) (C : ℂ) (hC : C ≠ 0)
    (hW : ∀ i j : Label p, W p ε (fun k => i.1 k) (fun k => j.1 k) = if i = j then C else 0) :
    IsUnit (M p z).det := by
  set K : ℂ := (∏ k, (-(p k : ℂ) / (z k - (z k)⁻¹) ^ 2)) * C with hK
  have hK0 : K ≠ 0 := by
    refine mul_ne_zero (prod_ne_zero_iff.2 fun k _ => ?_) hC
    have h2 := h.two k
    refine div_ne_zero (neg_ne_zero.2 (by norm_cast; omega)) (pow_ne_zero _ ?_)
    intro h3
    have h4 : z k ^ 2 = 1 := by
      have hz : z k ≠ 0 := by
        intro h0
        have := h.pow k
        rw [h0, zero_pow (by omega)] at this
        rcases h.sgn k with h' | h' <;> simp [h'] at this
      have : z k = (z k)⁻¹ := sub_eq_zero.1 h3
      rw [sq]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ hz
    have := h.prim k
    rw [h4] at this
    have := this.unique IsPrimitiveRoot.one
    omega
  have hS : M p z * M p z = K • (1 : Matrix (Label p) (Label p) ℂ) := by
    ext i j
    rw [sq_apply p z ε h, hW, Matrix.smul_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have : ∀ k, ((-1 : ℂ)) ^ ((i.1 k : ℕ) + (i.1 k : ℕ)) = 1 := fun k => Even.neg_one_pow ⟨_, rfl⟩
      simp only [this, one_mul, hK, smul_eq_mul, mul_one]
    · simp
  refine Matrix.isUnit_det_of_left_inverse (B := K⁻¹ • M p z) ?_
  rw [Matrix.smul_mul, hS, smul_smul, inv_mul_cancel₀ hK0, one_smul]

lemma label_eq (p : Fin 3 → ℕ) (i j : Label p) : i = j ↔
    ((i.1 0 : ℕ) = j.1 0 ∧ (i.1 1 : ℕ) = j.1 1 ∧ (i.1 2 : ℕ) = j.1 2) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    apply Subtype.ext
    funext k
    apply Fin.ext
    fin_cases k
    exacts [h0, h1, h2]

lemma ite3 (A B D : Prop) [Decidable A] [Decidable B] [Decidable D] (c : ℂ) :
    (if A ∧ B ∧ D then c else 0) =
      c * ((if A then 1 else 0) * (if B then 1 else 0) * (if D then 1 else 0)) := by
  by_cases A <;> by_cases B <;> by_cases D <;> simp_all

lemma W_num (p0 p1 p2 a0 a1 a2 b0 b1 b2 : ℕ) (e0 e1 e2 C : ℂ)
    (hC : (Odd p0 ∧ Odd p1 ∧ Odd p2 ∧ e0 * e1 * e2 = -1 ∧ C = 2) ∨
        (Even p0 ∧ Odd p1 ∧ Odd p2 ∧ e0 = -1 ∧ C = 2) ∨
        (Odd p0 ∧ Even p1 ∧ Odd p2 ∧ e1 = -1 ∧ C = 2) ∨
        (Odd p0 ∧ Odd p1 ∧ Even p2 ∧ e2 = -1 ∧ C = 2) ∨
        (p0 = 2 ∧ p1 = 2 ∧ Odd p2 ∧ e0 = -1 ∧ e1 = -1 ∧ C = 4) ∨
        (p0 = 2 ∧ Odd p1 ∧ p2 = 2 ∧ e0 = -1 ∧ e2 = -1 ∧ C = 4) ∨
        (Odd p0 ∧ p1 = 2 ∧ p2 = 2 ∧ e1 = -1 ∧ e2 = -1 ∧ C = 4) ∨
        (p0 = 2 ∧ p1 = 2 ∧ p2 = 2 ∧ e0 = -1 ∧ e1 = -1 ∧ e2 = -1 ∧ C = 8))
    (i1 : a0 % 2 = a1 % 2) (i2 : a0 % 2 = a2 % 2) (j1 : b0 % 2 = b1 % 2) (j2 : b0 % 2 = b2 % 2)
    (i0' : a0 < p0 - 1) (i1' : a1 < p1 - 1) (i2' : a2 < p2 - 1)
    (j0' : b0 < p0 - 1) (j1' : b1 < p1 - 1) (j2' : b2 < p2 - 1) :
    ((if a0 = b0 then 1 else 0) - e0 * (if a0 + b0 + 2 = p0 then 1 else 0)) *
      ((if a1 = b1 then 1 else 0) - e1 * (if a1 + b1 + 2 = p1 then 1 else 0)) *
      ((if a2 = b2 then 1 else 0) - e2 * (if a2 + b2 + 2 = p2 then 1 else 0)) +
    ((if a0 = b0 then 1 else 0) - (if a0 + b0 + 2 = p0 then 1 else 0)) *
      ((if a1 = b1 then 1 else 0) - (if a1 + b1 + 2 = p1 then 1 else 0)) *
      ((if a2 = b2 then 1 else 0) - (if a2 + b2 + 2 = p2 then 1 else 0)) =
    if a0 = b0 ∧ a1 = b1 ∧ a2 = b2 then C else 0 := by
  simp only [Nat.odd_iff, Nat.even_iff] at hC
  rw [ite3]
  rcases hC with ⟨c0, c1, c2, c3, rfl⟩ | ⟨c0, c1, c2, rfl, rfl⟩ | ⟨c0, c1, c2, rfl, rfl⟩ |
    ⟨c0, c1, c2, rfl, rfl⟩ | ⟨rfl, rfl, c2, rfl, rfl, rfl⟩ | ⟨rfl, c1, rfl, rfl, rfl, rfl⟩ |
    ⟨c0, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hpar : a0 % 2 = b0 % 2
    · have n0 : ¬ (a0 + b0 + 2 = p0) := by omega
      have n1 : ¬ (a1 + b1 + 2 = p1) := by omega
      have n2 : ¬ (a2 + b2 + 2 = p2) := by omega
      simp only [n0, n1, n2, if_false]
      ring
    · have n0 : ¬ (a0 = b0) := by omega
      have n1 : ¬ (a1 = b1) := by omega
      have n2 : ¬ (a2 = b2) := by omega
      simp only [n0, n1, n2, if_false]
      linear_combination (-((if a0 + b0 + 2 = p0 then 1 else 0) * (if a1 + b1 + 2 = p1 then 1 else 0) *
        (if a2 + b2 + 2 = p2 then 1 else 0))) * c3
  · by_cases hpar : a0 % 2 = b0 % 2
    · have n1 : ¬ (a1 + b1 + 2 = p1) := by omega
      have n2 : ¬ (a2 + b2 + 2 = p2) := by omega
      simp only [n1, n2, if_false]
      ring
    · have n1 : ¬ (a0 + b0 + 2 = p0) := by omega
      have n2 : ¬ (a0 = b0) := by omega
      simp only [n1, n2, if_false]
      ring
  · by_cases hpar : a0 % 2 = b0 % 2
    · have n1 : ¬ (a0 + b0 + 2 = p0) := by omega
      have n2 : ¬ (a2 + b2 + 2 = p2) := by omega
      simp only [n1, n2, if_false]
      ring
    · have n1 : ¬ (a1 + b1 + 2 = p1) := by omega
      have n2 : ¬ (a1 = b1) := by omega
      simp only [n1, n2, if_false]
      ring
  · by_cases hpar : a0 % 2 = b0 % 2
    · have n1 : ¬ (a0 + b0 + 2 = p0) := by omega
      have n2 : ¬ (a1 + b1 + 2 = p1) := by omega
      simp only [n1, n2, if_false]
      ring
    · have n1 : ¬ (a2 + b2 + 2 = p2) := by omega
      have n2 : ¬ (a2 = b2) := by omega
      simp only [n1, n2, if_false]
      ring
  · obtain rfl : a0 = 0 := by omega
    obtain rfl : b0 = 0 := by omega
    obtain rfl : a1 = 0 := by omega
    obtain rfl : b1 = 0 := by omega
    have n : ¬ (a2 + b2 + 2 = p2) := by omega
    simp only [n, if_false, if_true, zero_add]
    ring
  · obtain rfl : a0 = 0 := by omega
    obtain rfl : b0 = 0 := by omega
    obtain rfl : a2 = 0 := by omega
    obtain rfl : b2 = 0 := by omega
    have n : ¬ (a1 + b1 + 2 = p1) := by omega
    simp only [n, if_false, if_true, zero_add]
    ring
  · obtain rfl : a1 = 0 := by omega
    obtain rfl : b1 = 0 := by omega
    obtain rfl : a2 = 0 := by omega
    obtain rfl : b2 = 0 := by omega
    have n : ¬ (a0 + b0 + 2 = p0) := by omega
    simp only [n, if_false, if_true, zero_add]
    ring
  · obtain rfl : a0 = 0 := by omega
    obtain rfl : a1 = 0 := by omega
    obtain rfl : a2 = 0 := by omega
    obtain rfl : b0 = 0 := by omega
    obtain rfl : b1 = 0 := by omega
    obtain rfl : b2 = 0 := by omega
    norm_num

lemma W_eq (p : Fin 3 → ℕ) (ε : Fin 3 → ℂ) (C : ℂ)
    (hC : (Odd (p 0) ∧ Odd (p 1) ∧ Odd (p 2) ∧ ε 0 * ε 1 * ε 2 = -1 ∧ C = 2) ∨
        (Even (p 0) ∧ Odd (p 1) ∧ Odd (p 2) ∧ ε 0 = -1 ∧ C = 2) ∨
        (Odd (p 0) ∧ Even (p 1) ∧ Odd (p 2) ∧ ε 1 = -1 ∧ C = 2) ∨
        (Odd (p 0) ∧ Odd (p 1) ∧ Even (p 2) ∧ ε 2 = -1 ∧ C = 2) ∨
        ((p 0) = 2 ∧ (p 1) = 2 ∧ Odd (p 2) ∧ ε 0 = -1 ∧ ε 1 = -1 ∧ C = 4) ∨
        ((p 0) = 2 ∧ Odd (p 1) ∧ (p 2) = 2 ∧ ε 0 = -1 ∧ ε 2 = -1 ∧ C = 4) ∨
        (Odd (p 0) ∧ (p 1) = 2 ∧ (p 2) = 2 ∧ ε 1 = -1 ∧ ε 2 = -1 ∧ C = 4) ∨
        ((p 0) = 2 ∧ (p 1) = 2 ∧ (p 2) = 2 ∧ ε 0 = -1 ∧ ε 1 = -1 ∧ ε 2 = -1 ∧ C = 8))
    (i j : Label p) :
    W p ε (fun k => i.1 k) (fun k => j.1 k) = if i = j then C else 0 := by
  have := W_num _ _ _ _ _ _ _ _ _ _ _ _ C hC (i.2 0 1) (i.2 0 2) (j.2 0 1) (j.2 0 2)
    (i.1 0).2 (i.1 1).2 (i.1 2).2 (j.1 0).2 (j.1 1).2 (j.1 2).2
  simp only [label_eq p i j]
  rw [← this]
  unfold W
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  simp only [Fin.prod_univ_three, Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, one_mul]

lemma eq_rows (p : Fin 3 → ℕ) (z ε : Fin 3 → ℂ) (h : Good p z ε)
    (hC : (Odd (p 0) ∧ Odd (p 1) ∧ Odd (p 2) ∧ ε 0 * ε 1 * ε 2 = 1) ∨
      (Even (p 0) ∧ Even (p 1) ∧ ¬ (p 0 = 2 ∧ p 1 = 2)) ∨
      (Even (p 0) ∧ Even (p 2) ∧ ¬ (p 0 = 2 ∧ p 2 = 2)) ∨
      (Even (p 1) ∧ Even (p 2) ∧ ¬ (p 1 = 2 ∧ p 2 = 2))) : (M p z).det = 0 := by
  have t0 := h.two 0
  have t1 := h.two 1
  have t2 := h.two 2
  have hfl : ∀ k j, T (z k) (p k - 2) j = -((-1) ^ p k * ε k ^ (j + 1)) * T (z k) 0 j := fun k j =>
    flip (p k) (z k) (ε k) (h.pow k) (h.sgn k) 0 j (by have := h.two k; omega)
  let i0 : Label p := ⟨fun k => ⟨0, by have := h.two k; omega⟩, by simp⟩
  have hmk : ∀ v : Fin 3 → ℕ, (∀ k, v k < p k - 1) → (∀ k l, v k % 2 = v l % 2) →
      (∃ k, v k ≠ 0) → (∀ j : Label p, ∏ k, T (z k) (v k) (j.1 k) = ∏ k, T (z k) 0 (j.1 k)) →
      (M p z).det = 0 := by
    intro v h1 h2 ⟨k, h3⟩ h4
    refine Matrix.det_zero_of_row_eq (i := (⟨fun k => ⟨v k, h1 k⟩, h2⟩ : Label p)) (j := i0) ?_ ?_
    · intro h5
      exact h3 (congrArg (fun i : Label p => (i.1 k : ℕ)) h5)
    · funext j
      exact h4 j
  rcases hC with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · have hodd : ∀ k, Odd (p k) := by intro k; fin_cases k <;> assumption
    refine hmk (fun k => p k - 2) (fun k => by have := h.two k; omega) ?_ ⟨0, ?_⟩ ?_
    · intro k l
      have a := h.two k; have b := h.two l
      have a' := Nat.odd_iff.1 (hodd k); have b' := Nat.odd_iff.1 (hodd l)
      show (p k - 2) % 2 = (p l - 2) % 2
      omega
    · have a' := Nat.odd_iff.1 c0
      show p 0 - 2 ≠ 0
      omega
    · intro j
      simp only [hfl, (hodd _).neg_one_pow]
      rw [prod_mul_distrib]
      convert one_mul _ using 2
      have hp : ∀ k, ε k ^ ((j.1 k : ℕ) + 1) = ε k ^ ((j.1 0 : ℕ) + 1) := by
        intro k
        have := j.2 k 0
        have e2 : ε k ^ 2 = 1 := by rcases h.sgn k with h' | h' <;> simp [h']
        rw [← Nat.div_add_mod ((j.1 k : ℕ) + 1) 2, ← Nat.div_add_mod ((j.1 0 : ℕ) + 1) 2,
          pow_add, pow_mul, pow_add, pow_mul, e2, one_pow, one_pow]
        congr 2
        omega
      simp only [hp, neg_mul, one_mul, neg_neg]
      rw [prod_pow, Fin.prod_univ_three, c3, one_pow]
  all_goals
    have hs : ∀ (k : Fin 3), Even (p k) → ∀ j, T (z k) (p k - 2) j = (-1) ^ j * T (z k) 0 j := by
      intro k hk j
      rw [hfl, h.ev k hk, hk.neg_one_pow]; ring
    have hs' : ∀ (j : Label p) (k l : Fin 3), (-1 : ℂ) ^ (j.1 k : ℕ) * (-1) ^ (j.1 l : ℕ) = 1 := by
      intro j k l
      rw [← pow_add]
      have := j.2 k l
      exact Even.neg_one_pow (Nat.even_iff.2 (by omega))
    have e0 := Nat.even_iff.1 c0
    have e1 := Nat.even_iff.1 c1
  · refine hmk ![p 0 - 2, p 1 - 2, 0] ?_ ?_ ?_ ?_
    · intro k; fin_cases k <;> simp <;> omega
    · intro k l; fin_cases k <;> fin_cases l <;> simp <;> omega
    · by_cases hh : p 0 = 2
      · exact ⟨1, by simp; omega⟩
      · exact ⟨0, by simp; omega⟩
    · intro j
      simp only [Fin.prod_univ_three]
      simp only [Matrix.cons_val]
      rw [hs 0 c0, hs 1 c1]
      linear_combination (T (z 0) 0 (j.1 0) * T (z 1) 0 (j.1 1) * T (z 2) 0 (j.1 2)) * hs' j 0 1
  · refine hmk ![p 0 - 2, 0, p 2 - 2] ?_ ?_ ?_ ?_
    · intro k; fin_cases k <;> simp <;> omega
    · intro k l; fin_cases k <;> fin_cases l <;> simp <;> omega
    · by_cases hh : p 0 = 2
      · exact ⟨2, by simp; omega⟩
      · exact ⟨0, by simp; omega⟩
    · intro j
      simp only [Fin.prod_univ_three]
      simp only [Matrix.cons_val]
      rw [hs 0 c0, hs 2 c1]
      linear_combination (T (z 0) 0 (j.1 0) * T (z 1) 0 (j.1 1) * T (z 2) 0 (j.1 2)) * hs' j 0 2
  · refine hmk ![0, p 1 - 2, p 2 - 2] ?_ ?_ ?_ ?_
    · intro k; fin_cases k <;> simp <;> omega
    · intro k l; fin_cases k <;> fin_cases l <;> simp <;> omega
    · by_cases hh : p 1 = 2
      · exact ⟨2, by simp; omega⟩
      · exact ⟨1, by simp; omega⟩
    · intro j
      simp only [Fin.prod_univ_three]
      simp only [Matrix.cons_val]
      rw [hs 1 c0, hs 2 c1]
      linear_combination (T (z 0) 0 (j.1 0) * T (z 1) 0 (j.1 1) * T (z 2) 0 (j.1 2)) * hs' j 1 2

lemma two_even (p : Fin 3 → ℕ) (h : Exceptional p) :
    (p 0 = 2 ∧ p 1 = 2 ∧ (Odd (p 2) ∨ p 2 = 2)) ∨ (p 0 = 2 ∧ p 2 = 2 ∧ (Odd (p 1) ∨ p 1 = 2)) ∨
      (p 1 = 2 ∧ p 2 = 2 ∧ (Odd (p 0) ∨ p 0 = 2)) := by
  obtain ⟨k, l, m, h1, h2, h3, h4, h5, h6⟩ := h
  fin_cases k <;> fin_cases l <;> fin_cases m <;> simp_all

lemma final : type_of% @OMA.S_arxiv_2101_01674_c2.main := by
  refine ⟨?_, ?_⟩
  swap
  · intro a b c d c' _ _ _ _ _
    exact iff_of_false (torus_det _ _) (torus_hom a b c d)
  intro p q s r h2 hu
  set c : Fin 3 → ℤ := fun k => cval (p k) (q k) (s k) (r k) with hc
  set z : Fin 3 → ℂ := fun k => zz (p k) (c k) with hz
  set ε : Fin 3 → ℂ := fun k => if Odd (q k) then -1 else 1 with hε
  have hS : seifertS p q s r = M p z := by
    ext i j
    simp only [seifertS, M, Matrix.of_apply, tlj_eq]
    rfl
  have hcf := fun k => cval_facts (p k) (q k) (s k) (r k) (hu k)
  have hG : Good p z ε :=
    { two := h2
      pow := fun k => by
        simp only [hz, hε, zz_pow (p k) (h2 k)]
        simp only [hc, (hcf k).2]
      sgn := fun k => by simp only [hε]; split_ifs <;> simp
      prim := fun k => zz_prim (p k) (h2 k) (c k) (hcf k).1
      ev := fun k hk => by simp only [hε]; rw [if_pos (par p q s r hu k hk)] }
  have hprod : ε 0 * ε 1 * ε 2 = if Odd (q 0 + q 1 + q 2) then -1 else 1 := by
    simp only [hε, Int.odd_add]
    by_cases a0 : Odd (q 0) <;> by_cases a1 : Odd (q 1) <;> by_cases a2 : Odd (q 2) <;>
      simp_all [← Int.not_odd_iff_even]
  rw [hS, triv_iff p q s r hu]
  constructor
  · intro hE
    constructor
    · intro hdet
      by_contra hn
      have h0 : (M p z).det = 0 := by
        apply eq_rows p z ε hG
        by_cases a0 : Odd (p 0) <;> by_cases a1 : Odd (p 1) <;> by_cases a2 : Odd (p 2)
        · left
          refine ⟨a0, a1, a2, ?_⟩
          rw [hprod, if_neg]
          intro h; exact hn (Or.inl ⟨a0, a1, a2, h⟩)
        · exact absurd (Or.inr (Or.inr (Or.inr ⟨a0, a1, Nat.not_odd_iff_even.1 a2⟩))) hn
        · exact absurd (Or.inr (Or.inr (Or.inl ⟨a0, Nat.not_odd_iff_even.1 a1, a2⟩))) hn
        · right; right; right
          refine ⟨Nat.not_odd_iff_even.1 a1, Nat.not_odd_iff_even.1 a2, fun h => hE ?_⟩
          exact ⟨1, 2, 0, by decide, by decide, by decide, h.1, h.2, Or.inl a0⟩
        · exact absurd (Or.inr (Or.inl ⟨Nat.not_odd_iff_even.1 a0, a1, a2⟩)) hn
        · right; right; left
          refine ⟨Nat.not_odd_iff_even.1 a0, Nat.not_odd_iff_even.1 a2, fun h => hE ?_⟩
          exact ⟨0, 2, 1, by decide, by decide, by decide, h.1, h.2, Or.inl a1⟩
        · right; left
          refine ⟨Nat.not_odd_iff_even.1 a0, Nat.not_odd_iff_even.1 a1, fun h => hE ?_⟩
          exact ⟨0, 1, 2, by decide, by decide, by decide, h.1, h.2, Or.inl a2⟩
        · rw [Nat.not_odd_iff_even] at a0 a1 a2
          by_cases h : p 0 = 2 ∧ p 1 = 2
          · right; right; left
            refine ⟨a0, a2, fun h' => hE ?_⟩
            exact ⟨0, 1, 2, by decide, by decide, by decide, h.1, h.2, Or.inr h'.2⟩
          · right; left
            exact ⟨a0, a1, h⟩
      rw [h0] at hdet
      exact not_isUnit_zero hdet
    · intro h
      refine unit_of_W p z ε hG 2 two_ne_zero (W_eq p ε 2 ?_)
      rcases h with ⟨a0, a1, a2, a3⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
      · exact Or.inl ⟨a0, a1, a2, by rw [hprod, if_pos a3], rfl⟩
      · exact Or.inr (Or.inl ⟨a0, a1, a2, hG.ev 0 a0, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a0, a1, a2, hG.ev 1 a1, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a0, a1, a2, hG.ev 2 a2, rfl⟩)))
  · intro hE
    have hh := two_even p hE
    have ev2 : ∀ k, p k = 2 → ε k = -1 := fun k hk => hG.ev k (by rw [hk]; decide)
    constructor
    · rcases hh with ⟨a0, a1, a2 | a2⟩ | ⟨a0, a2, a1 | a1⟩ | ⟨a1, a2, a0 | a0⟩
      · refine unit_of_W p z ε hG 4 (by norm_num) (W_eq p ε 4 ?_)
        simp [a0, a1, a2, ev2 0 a0, ev2 1 a1]
      · refine unit_of_W p z ε hG 8 (by norm_num) (W_eq p ε 8 ?_)
        simp [a0, a1, a2, ev2 0 a0, ev2 1 a1, ev2 2 a2]
      · refine unit_of_W p z ε hG 4 (by norm_num) (W_eq p ε 4 ?_)
        simp [a0, a1, a2, ev2 0 a0, ev2 2 a2]
      · refine unit_of_W p z ε hG 8 (by norm_num) (W_eq p ε 8 ?_)
        simp [a0, a1, a2, ev2 0 a0, ev2 1 a1, ev2 2 a2]
      · refine unit_of_W p z ε hG 4 (by norm_num) (W_eq p ε 4 ?_)
        simp [a0, a1, a2, ev2 1 a1, ev2 2 a2]
      · refine unit_of_W p z ε hG 8 (by norm_num) (W_eq p ε 8 ?_)
        simp [a0, a1, a2, ev2 0 a0, ev2 1 a1, ev2 2 a2]
    · have n2 : ¬ Odd 2 := by decide
      rcases hh with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;> simp [a0, a1, n2]

end OMA.P_arxiv_2101_01674_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01674_c2.main :=
  OMA.P_arxiv_2101_01674_c2.final
