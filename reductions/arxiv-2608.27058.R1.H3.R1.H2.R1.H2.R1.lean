import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H2_R1

/-!
For each odd prime, sign the pair of consecutive entries by the same alternating
sign. Along a progression of step (p-1)/2 in the pair index, each unit power
then has constant first difference modulo p². Thus two consecutive samples on
each progression determine every lift, including progressions with zero slope.
-/

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1

open OMA.S_arxiv_2608_27058

private lemma square_zero (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl

private lemma unit_step {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p) :
    ∃ z : ZMod (p ^ 2), (a : ZMod (p ^ 2)) ^ (p - 1) = 1 + (p : ZMod (p ^ 2)) * z := by
  obtain ⟨z, hz⟩ := (Nat.ModEq.pow_card_sub_one_eq_one hp ha).symm.dvd
  refine ⟨z, ?_⟩
  have eq := congrArg (fun x : ℤ => (x : ZMod (p ^ 2))) hz
  push_cast at eq
  exact sub_eq_iff_eq_add'.mp eq

private lemma linear_power {p : ℕ} (z : ZMod (p ^ 2)) (j : ℕ) :
    (1 + (p : ZMod (p ^ 2)) * z) ^ j = 1 + (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * z) := by
  have hz : ((p : ZMod (p ^ 2)) * z) ^ 2 = 0 := by
    rw [mul_pow, square_zero, zero_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ _ j, ih, Nat.cast_succ]
    linear_combination (j : ZMod (p ^ 2)) * hz

private lemma sample {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h b : ℕ) (hb : 1 ≤ b)
    (s : Finset ℕ) (w : ℕ → ZMod (p ^ 2)) (hs : ∀ a ∈ s, a.Coprime p)
    (hw : ∀ k : ℕ, 1 ≤ k →
      (-1 : ZMod (p ^ 2)) ^ k * (zigzag (2 * k + h) : ZMod (p ^ 2)) =
        ∑ a ∈ s, w a * (a : ZMod (p ^ 2)) ^ (2 * k)) :
    ∃ c : ZMod (p ^ 2), ∀ j : ℕ,
      (-1 : ZMod (p ^ 2)) ^ (b + j * ((p - 1) / 2)) *
        (zigzag (2 * (b + j * ((p - 1) / 2)) + h) : ZMod (p ^ 2)) =
        (-1 : ZMod (p ^ 2)) ^ b * (zigzag (2 * b + h) : ZMod (p ^ 2)) +
          (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c) := by
  have hz : ∀ a ∈ s, ∃ z : ZMod (p ^ 2),
      (a : ZMod (p ^ 2)) ^ (p - 1) = 1 + (p : ZMod (p ^ 2)) * z :=
    fun a ha => unit_step hp (hs a ha)
  choose! z hstep using hz
  refine ⟨∑ a ∈ s, w a * (a : ZMod (p ^ 2)) ^ (2 * b) * z a, ?_⟩
  intro j
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hd : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hind : 2 * (b + j * ((p - 1) / 2)) = 2 * b + (p - 1) * j := by
    rw [mul_add, mul_left_comm 2 j, hd, mul_comm j]
  rw [hw _ (by omega), hw b hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hind, pow_add, pow_mul _ (p - 1) j, hstep a ha, linear_power]
  ring

private lemma base_dvd {p h b j d : ℕ} (hp : p.Prime) (c : ZMod (p ^ 2))
    (hs : (-1 : ZMod (p ^ 2)) ^ (b + j * d) * (zigzag (2 * (b + j * d) + h) : ZMod (p ^ 2)) =
        (-1 : ZMod (p ^ 2)) ^ b * (zigzag (2 * b + h) : ZMod (p ^ 2)) +
          (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * c))
    (hz : (-1 : ZMod (p ^ 2)) ^ (b + j * d) * (zigzag (2 * (b + j * d) + h) : ZMod (p ^ 2)) = 0) :
    p ∣ zigzag (2 * b + h) := by
  let f := ZMod.castHom (show p ∣ p ^ 2 from dvd_pow_self _ (by decide)) (ZMod p)
  have he := congrArg f (hs.symm.trans hz)
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, mul_zero,
    add_zero, map_zero] at he
  rw [map_pow, map_neg, map_one] at he
  let _ : Fact p.Prime := ⟨hp⟩
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp he).resolve_left (by simp))

/-- Unit power expansions for the signed odd and even subsequences, starting
after the indices at which nonunit powers can contribute modulo p². -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ h : ℕ, h = 1 ∨ h = 2 →
    ∃ (s : Finset ℕ) (w : ℕ → ZMod (p ^ 2)), (∀ a ∈ s, a.Coprime p) ∧
      ∀ k : ℕ, 1 ≤ k →
        (-1 : ZMod (p ^ 2)) ^ k * (zigzag (2 * k + h) : ZMod (p ^ 2)) =
          ∑ a ∈ s, w a * (a : ZMod (p ^ 2)) ^ (2 * k)

/-- Only common zeros modulo p in the first block require a test.
A linear combination of the two coordinates must take the same nonzero
value on the first two samples. This also allows equal nonzero samples. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    let d := (p - 1) / 2
    let E (h k : ℕ) := (-1 : ZMod (p ^ 2)) ^ k * (zigzag (2 * k + h) : ZMod (p ^ 2))
    ∀ b : ℕ, 1 ≤ b → b ≤ d →
      p ∣ zigzag (2 * b + 1) → p ∣ zigzag (2 * b + 2) →
      ∃ u v : ZMod (p ^ 2),
        u * E 1 b + v * E 2 b ≠ 0 ∧
        u * E 1 (b + d) + v * E 2 (b + d) =
          u * E 1 b + v * E 2 b

theorem main : H1 → H2 → OMA.R_arxiv_2608_27058_R1_H3_R1_H2_R1.H2 := by
  intro expansion test p hp h5 k _ bad
  by_cases hk : k = 0
  · have h1 : zigzag 1 = 1 := by decide
    have hd := bad.1
    rw [hk, show 2 * 0 + 1 = 1 by rfl, h1] at hd
    exact hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
  let d := (p - 1) / 2
  let b := 1 + (k - 1) % d
  let j := (k - 1) / d
  have hd : 0 < d := by unfold d; omega
  have hb : 1 ≤ b := by unfold b; omega
  have hbd : b ≤ d := by
    have := Nat.mod_lt (k - 1) hd
    unfold b
    omega
  have decomp : b + j * d = k := by
    have he := Nat.mod_add_div (k - 1) d
    rw [mul_comm d] at he
    unfold b j
    omega
  have zeros (h : ℕ) (hz : p ^ 2 ∣ zigzag (2 * k + h)) :
      (-1 : ZMod (p ^ 2)) ^ (b + j * d) * (zigzag (2 * (b + j * d) + h) : ZMod (p ^ 2)) = 0 := by
    rw [decomp, (ZMod.natCast_eq_zero_iff _ _).mpr hz, mul_zero]
  have z₁ := zeros 1 bad.1
  have z₂ := zeros 2 bad.2
  obtain ⟨s, w, hs, hw⟩ := expansion p hp h5 1 (Or.inl rfl)
  obtain ⟨x, hx⟩ := sample hp h5 1 b hb s w hs hw
  obtain ⟨t, r, ht, hr⟩ := expansion p hp h5 2 (Or.inr rfl)
  obtain ⟨y, hy⟩ := sample hp h5 2 b hb t r ht hr
  obtain ⟨u, v, hn, he⟩ := test p hp h5 b hb hbd
    (base_dvd hp x (hx j) z₁) (base_dvd hp y (hy j) z₂)
  have hx1 := hx 1
  have hy1 := hy 1
  simp only [one_mul, Nat.cast_one] at hx1 hy1
  dsimp only at he hn
  rw [hx1, hy1] at he
  rw [hx] at z₁
  rw [hy] at z₂
  apply hn
  linear_combination u * z₁ + v * z₂ - (j : ZMod (p ^ 2)) * he

end OMA.R_arxiv_2608_27058_R1_H3_R1_H2_R1_H2_R1
