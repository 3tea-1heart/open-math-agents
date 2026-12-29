import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1

open Finset Filter

-- Minimize the sum of the elements while preserving a given prefix count.
def H1 : Prop :=
  ∀ (k q j : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (k^3) → A.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    ∃ B : Finset ℕ, B ⊆ Icc 1 (k^3) ∧ B.card = k ∧ (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) → u.sum = v.sum → u = v) ∧
      (∀ x ∈ B, ∀ y : ℕ, 1 ≤ y → y < x → y ∉ B →
        ¬ (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
          (∀ z ∈ u, z ∈ insert y (B.erase x)) → (∀ z ∈ v, z ∈ insert y (B.erase x)) →
          u.sum = v.sum → u = v)) ∧ (A.filter fun a => q * a ≤ j * k^3).card ≤ (B.filter fun a => q * a ≤ j * k^3).card

-- Use reflection for the opposite tail and round both endpoints up.
def H2 : Prop :=
  ∀ k q : ℕ, 0 < k → 0 < q →
    (∀ B : Finset ℕ, B ⊆ Icc 1 (k^3) → B.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ B) → (∀ x ∈ v, x ∈ B) → u.sum = v.sum → u = v) →
      ∀ j : ℕ, j ≤ q → q * (B.filter fun a => q * a ≤ j * k^3).card ≤ (j+1) * k) →
    ∀ (A : Finset ℕ) (N : ℕ), N ≤ k^3 → A ⊆ Icc 1 N → A.card = k →
      (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → (∀ a b : ℕ, a ≤ b → b ≤ N →
      q * k^2 * (A.filter fun x => a < x ∧ x ≤ b).card ≤ q * (b - a) + 4 * k^3)

-- With two summands fixed, a shifted residue tests at most two intervals.
def H3 : Prop :=
  ∀ (A : Finset ℕ) (N L q k : ℕ), 0 < k → 0 < N → L ≤ N →
    A ⊆ Icc 1 N → A.card = k → (∀ a b : ℕ, a ≤ b → b ≤ N →
      q * k^2 * (A.filter fun x => a < x ∧ x ≤ b).card ≤ q * (b - a) + 4 * k^3) →
    ∀ r : ℕ, q * (∑ i ∈ range L, ((A ×ˢ A ×ˢ A).filter fun t =>
      (t.1 + t.2.1 + t.2.2 + i) % N = r).card) ≤ q * L + 8 * k^3

-- Only this step remains open. It asks for a one-sided count of single
-- elements at fixed grid points in the exact cube, only on sets where
-- every left move into a hole forces a triple collision. There are no
-- shift parameters, modular correlations or sums over six elements.
def H4 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ᶠ k : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Icc 1 (k^3) → A.card = k → (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) → (∀ x ∈ A, ∀ y : ℕ, 1 ≤ y → y < x → y ∉ A →
        ¬ (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
          (∀ z ∈ u, z ∈ insert y (A.erase x)) → (∀ z ∈ v, z ∈ insert y (A.erase x)) →
          u.sum = v.sum → u = v)) →
    ∀ j : ℕ, j ≤ q → q * (A.filter fun a => q * a ≤ j * k^3).card ≤ (j+1) * k

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos241_erdos_241_R1_H2_R2.H3 := by
  intro compress tails shift stable δ hδ
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / δ)
  have hscale : 1 ≤ (d : ℝ) * δ := ((div_lt_iff₀ hδ).mp hd).le
  have hd0 : 0 < d := by
    exact_mod_cast (show (0 : ℝ) < d by exact lt_trans (by positivity) hd)
  let q := 32*d*d
  have hq : 8 ≤ q := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 32 hd0) hd0
    unfold q
    omega
  have hq0 : 0 < q := by omega
  obtain ⟨K, hK⟩ := eventually_atTop.1 (stable q hq0)
  filter_upwards [eventually_ge_atTop (K^3), eventually_ge_atTop (d*(18*d))]
    with N hNK hNd
  intro A ha hdA hdense count
  let k := A.card
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hNd
  have hnk : N ≤ k^3 := by exact_mod_cast hdense
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hnk
    omega
  have hkk : K ≤ k := by
    by_contra! h
    exact (not_lt_of_ge (hNK.trans hnk)) (Nat.pow_lt_pow_left h (by decide))
  have hi : (∀ a b : ℕ, a ≤ b → b ≤ N →
      q * k^2 * (A.filter fun x => a < x ∧ x ≤ b).card ≤ q * (b - a) + 4 * k^3) := by
    refine tails k q hk hq0 ?_ A N hnk ha rfl hdA
    intro B hb hc hu j hj
    obtain ⟨C, hs, hck, hcu, hstab, hg⟩ := compress k q j B hb hc hu
    exact (Nat.mul_le_mul_left q hg).trans (hK k hkk C hs hck hcu hstab j hj)
  have hkn : k^3 ≤ 2*N := by
    have ht := hi 0 N (Nat.zero_le _) le_rfl
    have hf : (A.filter fun x => 0 < x ∧ x ≤ N) = A :=
      filter_true_of_mem fun x hx => mem_Icc.mp (ha hx)
    rw [hf, Nat.sub_zero, show A.card = k from rfl] at ht
    apply le_of_mul_le_mul_left _ hq0
    linarith only [ht, Nat.mul_le_mul_right (k^3) hq]
  let L := N / d
  have hl : 18*d ≤ L := (Nat.le_div_iff_mul_le hd0).mpr (by rwa [mul_comm])
  have hlu : d*L ≤ N := Nat.mul_div_le N d
  have hln : L ≤ N := Nat.div_le_self _ _
  have hnl : N ≤ 2*d*L := by
    have hdL : d ≤ d*L := Nat.le_mul_of_pos_right d (by omega)
    have he : N % d + d * L = N := Nat.mod_add_div N d
    have hm := Nat.mod_lt N hd0
    linarith only [he, hm, hdL]
  have hlr : 18 * (d : ℝ) ≤ L := by exact_mod_cast hl
  have hur : (d : ℝ)*L ≤ N := by exact_mod_cast hlu
  refine ⟨L, ?_, ?_, ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hlr hδ.le, hscale]
  · nlinarith only [mul_le_mul_of_nonneg_left hur hδ.le,
      mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg L)]
  have hmax (r : ℕ) : (∑ i ∈ range L, count i r) ≤ (1+δ)*L := by
    have ht := shift A N L q k hk hn hln ha rfl hi r
    have he : q * (∑ i ∈ range L, ((A ×ˢ A ×ˢ A).filter fun t =>
        (t.1 + t.2.1 + t.2.2 + i) % N = r).card) ≤ q*L + 32*d*L := by
      linarith only [ht, hkn, hnl]
    have her : (q : ℝ) * (∑ i ∈ range L, count i r) ≤ (q : ℝ)*L + 32*d*L := by
      unfold count
      exact_mod_cast he
    have hh : 32*(d : ℝ) ≤ (q : ℝ)*δ := by
      unfold q
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg d)]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by positivity)
    linarith only [her, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg L)]
  have hmass : (∑ r ∈ range N, ∑ i ∈ range L, count i r) = (L : ℝ)*A.card^3 := by
    have bins (i : ℕ) : (∑ r ∈ range N, count i r) = (A.card : ℝ)^3 := by
      have hc := card_eq_sum_card_fiberwise (s := A ×ˢ A ×ˢ A) (t := range N)
        (f := fun t => (t.1 + t.2.1 + t.2.2 + i) % N)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ hn))
      unfold count
      rw [← Nat.cast_sum, ← hc, card_product, card_product]
      push_cast
      ring
    rw [sum_comm]
    simp [bins]
  refine (sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  calc
    _ ≤ ∑ r ∈ range N, (1+δ)*L * (∑ i ∈ range L, count i r) := by
      refine sum_le_sum fun r _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hmax r) (sum_nonneg fun i _ => Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum, hmass]; ring

end OMA.R_Erdos241_erdos_241_R1_H2_R2_H3_R1
