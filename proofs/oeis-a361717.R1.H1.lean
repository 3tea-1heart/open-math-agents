import OMAReductions.R_oeis_a361717_R1
import Mathlib

-- Credit: @vavo
-- Adapted from proofs/oeis-a361717.lean on upstream main (blob a3550c6c21c723acfedf82eda3b2e31b67190b99).
namespace A361717

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {e f : ℕ} {x y : ℚ}

/-! ### the predicate `x ∈ p^e ℤ_(p)` -/

private structure D (p e : ℕ) (x : ℚ) : Prop where
  h : padicNorm p x ≤ (p : ℚ)⁻¹ ^ e

private lemma D.add (hx : D p e x) (hy : D p e y) : D p e (x + y) :=
  ⟨padicNorm.nonarchimedean.trans (max_le hx.1 hy.1)⟩

private lemma D.sub (hx : D p e x) (hy : D p e y) : D p e (x - y) :=
  ⟨padicNorm.sub.trans (max_le hx.1 hy.1)⟩

private lemma D.neg (hx : D p e x) : D p e (-x) := ⟨(padicNorm.neg x).trans_le hx.1⟩

private lemma D.mul (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  refine ⟨?_⟩
  rw [padicNorm.mul, pow_add]
  exact mul_le_mul hx.1 hy.1 (padicNorm.nonneg _) (by positivity)

private lemma D.mul0 (hx : D p e x) (hy : D p 0 y) : D p e (x * y) := hx.mul hy

private lemma D.le (hx : D p e x) (h : f ≤ e) : D p f x :=
  ⟨hx.1.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (mod_cast hp.out.one_le)) h)⟩

private lemma D.pow0 (hx : D p 0 x) (n : ℕ) : D p 0 (x ^ n) := by
  refine ⟨?_⟩
  rw [pow_zero, IsAbsoluteValue.abv_pow (padicNorm p)]
  exact pow_le_one₀ (padicNorm.nonneg _) (hx.1.trans_eq (pow_zero _))

private lemma D.nat (n : ℕ) : D p 0 n := ⟨(padicNorm.of_nat n).trans_eq (pow_zero _).symm⟩

private lemma D.ofNat (n : ℕ) [n.AtLeastTwo] : D p 0 (OfNat.ofNat n) := D.nat n

private lemma D.one : D p 0 1 := ⟨by simp⟩

private lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) :=
  ⟨by rw [IsAbsoluteValue.abv_pow (padicNorm p), padicNorm.padicNorm_p_of_prime]⟩

private lemma D.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  ⟨padicNorm.sum_le' (fun i hi => (h i hi).1) (by positivity)⟩

private lemma D.inv (hx : padicNorm p x = 1) : D p 0 x⁻¹ :=
  ⟨by simp [IsAbsoluteValue.abv_inv (padicNorm p), hx]⟩

private lemma D.ucancel {u : ℕ} (hu : ¬ p ∣ u) (h : D p e (u * x)) : D p e x :=
  ⟨by simpa [padicNorm.mul, (padicNorm.nat_eq_one_iff u).2 hu] using h.1⟩

private lemma D.dvd {z : ℤ} (h : D p e z) : (p : ℤ) ^ e ∣ z := by
  exact_mod_cast padicNorm.dvd_iff_norm_le.2 (h.1.trans_eq (by rw [zpow_neg, zpow_natCast, inv_pow]))

private lemma D.ofDvd {z : ℤ} (h : (p : ℤ) ∣ z) : D p 1 z :=
  ⟨((padicNorm.dvd_iff_norm_le (n := 1)).1 (by simpa)).trans_eq (by simp [zpow_neg])⟩

private lemma D.congr (h : D p e x) (hxy : x = y) : D p e y := hxy ▸ h

private lemma unit {n : ℕ} (h0 : 0 < n) (h : n < p) : padicNorm p n = 1 :=
  (padicNorm.nat_eq_one_iff n).2 (Nat.not_dvd_of_pos_of_lt h0 h)

private lemma nd (h5 : 5 ≤ p) (n : ℕ) (h : 0 < n ∧ n < 5 := by omega) : ¬ p ∣ n :=
  Nat.not_dvd_of_pos_of_lt h.1 (by omega)

/-! ### harmonic numbers -/

/-- `Hn j n = ∑_{i=1}^{n} 1 / i^j` -/
private def Hn (j n : ℕ) : ℚ := ∑ i ∈ range n, ((i : ℚ) + 1)⁻¹ ^ j

private lemma Hn_succ (j n : ℕ) : Hn j (n + 1) = Hn j n + ((n : ℚ) + 1)⁻¹ ^ j := sum_range_succ _ _

private lemma inv_D0 {i : ℕ} (hi : i + 1 < p) : D p 0 ((i : ℚ) + 1)⁻¹ :=
  D.inv (mod_cast unit (Nat.succ_pos i) hi)

private lemma Hn_D0 (j : ℕ) {n : ℕ} (hn : n < p) : D p 0 (Hn j n) :=
  D.sum _ _ fun i hi => (inv_D0 (by have := mem_range.mp hi; omega)).pow0 j

/-! ### the terms of `a(p)` and their expansion -/

/-- `T p k = C(p-1,k)^2 C(p+k,k)` -/
private def T (p k : ℕ) : ℚ := ((p - 1).choose k : ℚ) ^ 2 * ((p + k).choose k : ℚ)

private lemma T_succ {k : ℕ} (hk : k + 1 < p) :
    T p (k + 1) = T p k * ((1 - p * ((k : ℚ) + 1)⁻¹) ^ 2 * (1 + p * ((k : ℚ) + 1)⁻¹)) := by
  have h1 := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq (p - 1) k)
  have h2 := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (p + k) k)
  push_cast [Nat.cast_sub (show k ≤ p - 1 by omega), Nat.cast_sub hp.out.one_le] at h1 h2
  have hk0 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [T, T, eq_div_of_mul_eq hk0 h1, ← add_assoc, eq_div_of_mul_eq hk0 h2.symm]
  field_simp
  ring

private def cA (k : ℕ) : ℚ := -6 * Hn 1 k

private def cB (k : ℕ) : ℚ := 3 * Hn 1 k ^ 2 - 9 * Hn 2 k

private def cC (k : ℕ) : ℚ := 9 * Hn 1 k * Hn 2 k - 2 * Hn 3 k - Hn 1 k ^ 3

/-- six times the third order expansion of `T p k` -/
private def E (p k : ℕ) : ℚ := 6 + p * cA k + p ^ 2 * cB k + p ^ 3 * cC k

private lemma T_expand : ∀ k < p, D p 4 (6 * T p k - E p k) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨by simp [T, E, cA, cB, cC, Hn]⟩
  | succ k ih =>
    intro hk
    have hk' : k < p := by omega
    obtain ⟨y, hy⟩ : ∃ y : ℚ, ((k : ℚ) + 1)⁻¹ = y := ⟨_, rfl⟩
    have hy0 : D p 0 y := hy ▸ inv_D0 hk
    have e : 6 * T p (k + 1) - E p (k + 1) = (6 * T p k - E p k) * ((1 - p * y) ^ 2 * (1 + p * y)) +
        (p : ℚ) ^ 4 * (y * (-cC k - cB k * y + cA k * y ^ 2 + p * y * (cB k * y - cC k) +
          (p * y) ^ 2 * cC k)) := by
      rw [T_succ hk]; simp only [E, cA, cB, cC, Hn_succ, hy]; ring
    rw [e]; unfold cA cB cC
    have h0 : ∀ j, D p 0 (Hn j k) := fun j => Hn_D0 j hk'
    refine ((ih hk').mul0 ?_).add ((D.ppow 4).mul0 ?_) <;>
      apply_rules (maxDepth := 200) [D.add, D.sub, D.neg, D.pow0, D.mul0, D.nat, D.ofNat, D.one, h0, hy0]

private lemma sum_E (q n : ℕ) : ∑ k ∈ range (n + 1), E q k =
    6 * (n + 1) - 6 * q * ((n + 1) * Hn 1 n - n) +
      q ^ 2 * ((n + 1) * (3 * Hn 1 n ^ 2 - 9 * Hn 2 n) - 6 * (n - 1) * Hn 1 n + 6 * n) +
      q ^ 3 * (9 * ∑ k ∈ range (n + 1), Hn 1 k * Hn 2 k + 3 / 2 * Hn 2 n + 6 * n +
        3 * (2 * n + 1) * (Hn 1 n ^ 2 / 2 - Hn 1 n) - (n + 1) * (Hn 1 n ^ 3 + 2 * Hn 3 n)) := by
  induction n with
  | zero => simp [E, cA, cB, cC, Hn]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1)]
    simp only [E, cA, cB, cC, Hn_succ]
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-! ### Wolstenholme -/

/-- `1/a ≡ -1/b (mod p)` when `a + b = p` -/
private lemma refl_pow {a b : ℕ} (h : a + b = p) (ha : 0 < a) (hb : 0 < b) (j : ℕ) :
    D p 1 ((a : ℚ)⁻¹ ^ j - (-(b : ℚ)⁻¹) ^ j) := by
  have hx := D.inv (unit (p := p) ha (by omega))
  have hy := D.inv (unit (p := p) hb (by omega))
  have e : (a : ℚ)⁻¹ - -(b : ℚ)⁻¹ = p ^ 1 * ((a : ℚ)⁻¹ * (b : ℚ)⁻¹) := by
    have : (a : ℚ) + b = p := mod_cast h
    rw [← this]; field_simp; ring
  rw [← geom_sum₂_mul, e]
  exact (D.sum _ _ fun i _ => (hx.pow0 _).mul0 (hy.neg.pow0 _)).mul ((D.ppow 1).mul0 (hx.mul0 hy))

/-- `∑_{i<p} 1/i^2 ≡ 0 (mod p)` for `p ≥ 5` -/
private lemma W2 (h5 : 5 ≤ p) : D p 1 (Hn 2 (p - 1)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have e0 : ∑ x : ZMod p, (x.val : ℚ)⁻¹ ^ 2 = Hn 2 (p - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    exact (Fin.sum_univ_eq_sum_range (fun i => (i : ℚ)⁻¹ ^ 2) _).trans
      (by rw [sum_range_succ']; simp [Hn])
  have h3 : D p 1 ((∑ x : ZMod p, (x.val : ℤ) ^ 2 : ℤ)) := D.ofDvd (by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp only [ZMod.natCast_zmod_val]
    exact FiniteField.sum_pow_lt_card_sub_one _ 2 (by rw [ZMod.card]; omega))
  have h4 : ∀ x : ZMod p, D p 1 ((x⁻¹.val : ℚ)⁻¹ ^ 2 - (x.val : ℚ) ^ 2) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨by simp⟩
    · have hu : 0 < x⁻¹.val := ZMod.val_pos.2 (inv_ne_zero hx)
      have hi := D.inv (unit (p := p) hu (ZMod.val_lt _))
      have hd : D p 1 ((1 - x⁻¹.val * x.val : ℤ)) := D.ofDvd (by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hx])
      push_cast at hd
      have : (x⁻¹.val : ℚ) ≠ 0 := by positivity
      have ht : D p 1 ((x⁻¹.val : ℚ)⁻¹ - x.val) := (hd.mul0 hi).congr
        (by rw [sub_mul, one_mul, mul_right_comm, mul_inv_cancel₀ this, one_mul])
      rw [sq_sub_sq]
      exact (hi.add (D.nat _)).mul ht
  rw [← e0, ← Equiv.sum_comp (Equiv.inv (ZMod p))]
  refine ((D.sum univ _ fun x _ => h4 x).add h3).congr ?_
  push_cast
  simp

/-- Wolstenholme: `∑_{i<p} 1/i ≡ 0 (mod p^2)` for `p ≥ 5` -/
private lemma W1 (h5 : 5 ≤ p) : D p 2 (Hn 1 (p - 1)) := by
  have href : ∑ i ∈ range (p - 1), (((p - 1 - 1 - i : ℕ) : ℚ) + 1)⁻¹ ^ 1 = Hn 1 (p - 1) :=
    sum_range_reflect (fun i => ((i : ℚ) + 1)⁻¹ ^ 1) (p - 1)
  have h2 : D p 1 (∑ i ∈ range (p - 1), ((i : ℚ) + 1)⁻¹ * (((p - 1 - 1 - i : ℕ) : ℚ) + 1)⁻¹ +
      Hn 2 (p - 1)) := by
    rw [Hn, ← sum_add_distrib]
    refine D.sum _ _ fun i hi => ?_
    have := mem_range.mp hi
    have h := refl_pow (p := p) (a := p - 1 - 1 - i + 1) (b := i + 1) (by omega) (by omega) (by omega) 1
    refine (h.mul0 (inv_D0 (by omega : i + 1 < p))).congr ?_
    push_cast; ring
  have h3 : D p 2 (Hn 1 (p - 1) + Hn 1 (p - 1)) := by
    have e : Hn 1 (p - 1) + Hn 1 (p - 1) = p ^ 1 *
        ∑ i ∈ range (p - 1), ((i : ℚ) + 1)⁻¹ * (((p - 1 - 1 - i : ℕ) : ℚ) + 1)⁻¹ := by
      nth_rw 2 [← href]
      rw [mul_sum, Hn, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      have : ((p - 1 - 1 - i : ℕ) : ℚ) + 1 + (i + 1) = p := by norm_cast; omega
      rw [pow_one, ← this]; field_simp
    rw [e]
    exact (D.ppow 1).mul (by simpa using h2.sub (W2 h5))
  exact D.ucancel (nd h5 2) (h3.congr (by push_cast; ring))

/-! ### reflection `k ↦ p - 1 - k` -/

private lemma refl_H {j : ℕ} (h0 : D p 1 (Hn j (p - 1))) :
    ∀ k < p, D p 1 (Hn j (p - 1 - k) + (-1) ^ j * Hn j k) := by
  intro k
  induction k with
  | zero => intro _; simpa [Hn] using h0
  | succ k ih =>
    intro hk
    obtain ⟨m, hm⟩ : ∃ m, p - 1 - k = m + 1 := ⟨p - 2 - k, by omega⟩
    have h := (ih (by omega)).sub
      (refl_pow (p := p) (a := m + 1) (b := k + 1) (by omega) (by omega) (by omega) j)
    rw [hm, Hn_succ] at h
    rw [show p - 1 - (k + 1) = m by omega, Hn_succ]
    refine h.congr ?_
    push_cast
    rw [neg_pow ((_ : ℚ)⁻¹)]
    ring

private lemma S12_D (h5 : 5 ≤ p) : D p 1 (∑ k ∈ range p, Hn 1 k * Hn 2 k) := by
  have href := sum_range_reflect (fun k => Hn 1 k * Hn 2 k) p
  have h : D p 1 (∑ k ∈ range p, (Hn 1 k * Hn 2 k + Hn 1 (p - 1 - k) * Hn 2 (p - 1 - k))) := by
    refine D.sum _ _ fun k hk => ?_
    have hk' := mem_range.mp hk
    have r1 := refl_H (j := 1) ((W1 h5).le (by norm_num)) k hk'
    have r2 := refl_H (j := 2) (W2 h5) k hk'
    refine ((r1.mul0 (Hn_D0 2 (n := p - 1 - k) (by omega))).add (r2.mul0 (Hn_D0 1 hk'))).congr ?_
    ring
  rw [sum_add_distrib, href] at h
  exact D.ucancel (nd h5 2) (h.congr (by push_cast; ring))

/-! ### Conjecture 1 -/

private lemma claim1 (h5 : 5 ≤ p) : (p : ℤ) ^ 4 ∣ OMA.S_oeis_a361717.a p := by
  apply D.dvd
  have hH2 := W1 h5
  have hH : D p 1 (Hn 1 (p - 1)) := hH2.le (by norm_num)
  have hG := W2 h5
  have hS := S12_D h5
  have hE : D p 4 (2 * ∑ k ∈ range p, E p k) := by
    have e : 2 * ∑ k ∈ range p, E p k = (p : ℚ) ^ 2 * (Hn 1 (p - 1) * 12) +
        p ^ 3 * (Hn 1 (p - 1) * Hn 1 (p - 1) * 3 - Hn 1 (p - 1) * 6 - Hn 2 (p - 1) * 15 +
          (∑ k ∈ range p, Hn 1 k * Hn 2 k) * 18) +
        p ^ 4 * (12 - 12 * Hn 1 (p - 1) + 6 * Hn 1 (p - 1) ^ 2 - 2 * Hn 1 (p - 1) ^ 3 -
          4 * Hn 3 (p - 1)) := by
      have s := sum_E p (p - 1)
      rw [Nat.sub_add_cancel hp.out.one_le, Nat.cast_pred hp.out.pos] at s
      rw [s]; ring
    rw [e]
    have h0 : ∀ j, D p 0 (Hn j (p - 1)) := fun j => Hn_D0 j (by omega)
    refine (((D.ppow 2).mul (hH2.mul0 (D.ofNat 12))).add ((D.ppow 3).mul (?_ : D p 1 _))).add
      ((D.ppow 4).mul0 ?_) <;> apply_rules [D.add, D.sub, D.pow0, D.mul0, D.ofNat, h0, hH, hG, hS]
  have h := ((D.sum _ _ fun k hk => T_expand k (mem_range.mp hk)).mul0 (D.ofNat 2)).add hE
  refine D.ucancel (nd h5 3) (D.ucancel (nd h5 4) (h.congr ?_))
  simp only [OMA.S_oeis_a361717.a, T, sum_sub_distrib, ← mul_sum]
  push_cast; ring

end A361717

theorem OMA.solution : OMA.R_oeis_a361717_R1.H1 := by
  intro p hp h5
  have : Fact p.Prime := ⟨hp⟩
  exact A361717.claim1 h5
