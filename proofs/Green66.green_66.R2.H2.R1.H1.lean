import OMAReductions.R_Green66_green_66_R2_H2_R1

open Finset

private def gcnt (a d h : ℕ) : ℕ := ((range h).filter fun j => d ∣ a + 4 * j).card

private lemma gcop {d : ℕ} (hd : d % 2 = 1) : Nat.Coprime d 4 := by
  have : Nat.Coprime d 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd)
  simpa using this.pow_right 2

private lemma guniq {a d j k : ℕ} (hd : d % 2 = 1) (hj : d ∣ a + 4 * j) (hk : d ∣ a + 4 * k)
    (hjk : j ≤ k) (hkd : k < j + d) : j = k := by
  have h1 : d ∣ 4 * (k - j) := by
    have := Nat.dvd_sub hk hj
    rwa [show a + 4 * k - (a + 4 * j) = 4 * (k - j) by omega] at this
  have h2 : d ∣ k - j := (gcop hd).dvd_of_dvd_mul_left h1
  have := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
  omega

private lemma gexist {a d : ℕ} (hd : d % 2 = 1) (s : ℕ) : ∃ j, s ≤ j ∧ j < s + d ∧ d ∣ a + 4 * j := by
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime 4 (gcop hd).symm
  let r : ZMod d := -((a + 4 * s : ℕ) : ZMod d) * (↑u⁻¹ : ZMod d)
  refine ⟨s + r.val, by omega, by have := r.val_lt; omega, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  have hu : (4 : ZMod d) * (↑u⁻¹ : ZMod d) = 1 := by
    have := u.mul_inv
    simp [u]
  have : ((a + 4 * (s + r.val) : ℕ) : ZMod d) = ((a + 4 * s : ℕ) : ZMod d) + 4 * r := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [this]
  simp only [r]
  linear_combination (-((a + 4 * s : ℕ) : ZMod d)) * hu

private lemma gblock {a d : ℕ} (hd : d % 2 = 1) (s : ℕ) :
    ((Ico s (s + d)).filter fun j => d ∣ a + 4 * j).card = 1 := by
  obtain ⟨j, hj1, hj2, hj⟩ := gexist (a := a) hd s
  rw [card_eq_one]
  refine ⟨j, ?_⟩
  ext k
  simp only [mem_filter, mem_Ico, mem_singleton]
  constructor
  · rintro ⟨⟨hk1, hk2⟩, hk⟩
    rcases le_total k j with h | h
    · exact guniq hd hk hj h (by omega)
    · exact (guniq hd hj hk h (by omega)).symm
  · rintro rfl; exact ⟨⟨hj1, hj2⟩, hj⟩

private lemma gbound {a d : ℕ} (hd : d % 2 = 1) (h : ℕ) :
    h ≤ d * (gcnt a d h + 1) ∧ d * gcnt a d h ≤ h + d := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    by_cases hlt : h < d
    · have : gcnt a d h ≤ 1 := by
        unfold gcnt
        rw [card_le_one]
        intro j hj k hk
        simp only [mem_filter, mem_range] at hj hk
        rcases le_total j k with e | e
        · exact guniq hd hj.2 hk.2 e (by omega)
        · exact (guniq hd hk.2 hj.2 e (by omega)).symm
      constructor
      · nlinarith
      · have := Nat.mul_le_mul_left d this
        omega
    · obtain ⟨t, rfl⟩ : ∃ t, h = t + d := ⟨h - d, by omega⟩
      have hd0 : 0 < d := by omega
      obtain ⟨i1, i2⟩ := ih t (by omega)
      have hs : gcnt a d (t + d) = gcnt a d t + 1 := by
        unfold gcnt
        rw [range_eq_Ico, range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le t) (Nat.le_add_right t d),
          filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive 0 t (t + d))),
          gblock hd t]
      rw [hs]
      constructor <;> nlinarith

private def gterm (a h d : ℕ) : ℤ := if d ≤ h / 8 then ZMod.χ₄ d * (gcnt a d h : ℤ) else 0

private lemma grewrite (a h : ℕ) (ha : a % 4 = 1) :
    (∑ j ∈ range h, ∑ d ∈ (a + 4*j).divisors with d ≤ h / 8, ZMod.χ₄ d) =
      ∑ d ∈ range (4 * (h / 32 + 1)), gterm a h d := by
  have key : ∀ j, (∑ d ∈ (a + 4*j).divisors with d ≤ h / 8, ZMod.χ₄ d) =
      ∑ d ∈ range (4 * (h / 32 + 1)), if d ≤ h / 8 ∧ d ∣ a + 4 * j then ZMod.χ₄ d else 0 := by
    intro j
    rw [← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_range]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨by omega, h2, h1⟩
    · rintro ⟨_, h2, h1⟩
      exact ⟨⟨h1, by omega⟩, h2⟩
  simp_rw [key]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  unfold gterm gcnt
  by_cases hd : d ≤ h / 8
  · simp only [hd, true_and, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  · simp [hd]

private lemma geven (a h d : ℕ) (hd : d % 2 = 0) : gterm a h d = 0 := by
  unfold gterm
  rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos hd]
  simp

private lemma gfour (a h i : ℕ) :
    ∑ d ∈ range (4 * (i + 1)), gterm a h d =
      (∑ d ∈ range (4 * i), gterm a h d) + (gterm a h (4 * i + 1) + gterm a h (4 * i + 3)) := by
  rw [show 4 * (i + 1) = 4 * i + 1 + 1 + 1 + 1 by ring]
  simp only [sum_range_succ]
  have e0 : gterm a h (4 * i) = 0 := geven a h _ (by omega)
  have e2 : gterm a h (4 * i + 1 + 1) = 0 := geven a h _ (by omega)
  rw [e0, e2, show 4 * i + 1 + 1 + 1 = 4 * i + 3 by ring]
  ring

private lemma gpos (a h i : ℕ) (hi : 4 * i + 1 ≤ h / 8) :
    gterm a h (4 * i + 1) = gcnt a (4 * i + 1) h := by
  unfold gterm
  rw [if_pos hi, ZMod.χ₄_nat_one_mod_four (by omega), one_mul]

private lemma gneg (a h i : ℕ) (hi : 4 * i + 3 ≤ h / 8) :
    gterm a h (4 * i + 3) = -(gcnt a (4 * i + 3) h : ℤ) := by
  unfold gterm
  rw [if_pos hi, ZMod.χ₄_nat_three_mod_four (by omega), neg_one_mul]

private lemma gpair (a h i : ℕ) : -2 ≤ gterm a h (4 * i + 1) + gterm a h (4 * i + 3) := by
  by_cases h1 : 4 * i + 1 ≤ h / 8
  · rw [gpos a h i h1]
    by_cases h3 : 4 * i + 3 ≤ h / 8
    · rw [gneg a h i h3]
      have b1 := (gbound (a := a) (d := 4 * i + 1) (by omega) h).1
      have b3 := (gbound (a := a) (d := 4 * i + 3) (by omega) h).2
      have c1 : (h : ℤ) ≤ (4 * i + 1) * ((gcnt a (4 * i + 1) h : ℤ) + 1) := by exact_mod_cast b1
      have c3 : (4 * (i : ℤ) + 3) * (gcnt a (4 * i + 3) h : ℤ) ≤ h + (4 * i + 3) := by exact_mod_cast b3
      by_contra hc
      push Not at hc
      have : (gcnt a (4 * i + 1) h : ℤ) + 1 ≤ (gcnt a (4 * i + 3) h : ℤ) - 2 := by linarith
      have hi0 : (0 : ℤ) ≤ i := by positivity
      have hh0 : (0 : ℤ) ≤ h := by positivity
      nlinarith
    · have : gterm a h (4 * i + 3) = 0 := by unfold gterm; rw [if_neg h3]
      rw [this]; omega
  · have e1 : gterm a h (4 * i + 1) = 0 := by unfold gterm; rw [if_neg h1]
    have e3 : gterm a h (4 * i + 3) = 0 := by unfold gterm; rw [if_neg (by omega)]
    rw [e1, e3]; norm_num

private lemma gfirst (a h : ℕ) (hh : 3 ≤ h / 8) :
    2 * (h : ℤ) - 3 ≤ 3 * ∑ d ∈ range (4 * 1), gterm a h d := by
  rw [show 1 = 0 + 1 from rfl, gfour]
  simp only [mul_zero, range_zero, sum_empty, zero_add]
  rw [gpos a h 0 (by omega), gneg a h 0 (by omega)]
  simp only [mul_zero, zero_add]
  have c1 : gcnt a 1 h = h := by simp [gcnt]
  have b3 := (gbound (a := a) (d := 3) (by omega) h).2
  rw [c1]
  omega

private lemma gall (a h : ℕ) (hh : 3 ≤ h / 8) (m : ℕ) :
    2 * (h : ℤ) - 3 - 6 * m ≤ 3 * ∑ d ∈ range (4 * (m + 1)), gterm a h d := by
  induction m with
  | zero => simpa using gfirst a h hh
  | succ m ih =>
    rw [gfour]
    have := gpair a h (m + 1)
    push_cast
    linarith

theorem OMA.solution : OMA.R_Green66_green_66_R2_H2_R1.H1 := by
  refine ⟨1000, fun h hh a ha => ?_⟩
  rw [grewrite a h ha]
  have := gall a h (by omega) (h / 32)
  have hm : 32 * ((h / 32 : ℕ) : ℤ) ≤ h := by exact_mod_cast Nat.mul_div_le h 32
  have hh' : (1000 : ℤ) ≤ h := by exact_mod_cast hh
  linarith
