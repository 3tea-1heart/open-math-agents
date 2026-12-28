import OMAReductions.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Testing the doubling endpoint by dyadic concentration
Credit: @Zihanbubu.
Source: https://oeis.org/A390642.
I use greedy_invariants from the first reduction and the
normalized endpoint formulation of @flash631.
A squared-error fit on each dyadic prefix may choose its own
center. No value for a limit, or even convergence of these
centers, is built into the test.
-/

namespace OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1
open OMA.S_oeis_a390642 Finset Filter

def H1 : Prop :=
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  ∀ i j : ℕ, 0 < i → i ≤ j →
    (j:ℝ) * (u i - u j) ≤ 2*((j:ℝ) - i)

def H2 : Prop :=
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∃ c : ℝ,
    ∑ i ∈ range (2^k), (u i - c)^2 ≤ η * (2:ℝ)^k

theorem one_sided : H1 := by
  obtain ⟨mono,contact⟩ := OMA.R_oeis_a390642_R1.greedy_invariants
  have upper (k : ℕ) (hk : 0 < k) : a k ≤ k^2 := by
    cases k with
    | zero => omega
    | succ k =>
      have h := card_filter_le (range k ×ˢ range k)
        (fun ij : ℕ × ℕ => ij.1 ≤ ij.2 ∧ a (ij.1+1) + a (ij.2+1) ≤ a (k+1))
      rw [card_product,card_range] at h
      nlinarith [contact k]
  intro i j hpos hij
  let u := fun n : ℕ => (a n : ℝ) / (n : ℝ)^2
  have hi : (0:ℝ) < i := by exact_mod_cast hpos
  have hle : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hj : (0:ℝ) < j := hi.trans_le hle
  have hu : u i ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (i:ℝ)^2)).mpr
    rw [one_mul]
    exact_mod_cast upper i hpos
  have hi' : u i * (i:ℝ)^2 = a i := div_mul_cancel₀ _ (by positivity)
  have hj' : u j * (j:ℝ)^2 = a j := div_mul_cancel₀ _ (by positivity)
  have hav : (a i : ℝ) ≤ a j := by exact_mod_cast mono.monotone hij
  have incr : 0 ≤ (j:ℝ)^2 - (i:ℝ)^2 := by nlinarith
  change (j:ℝ)*(u i - u j) ≤ _
  apply le_of_mul_le_mul_left _ hj
  nlinarith only [hi',hj',hav,mul_le_mul_of_nonneg_right hu incr,sq_nonneg ((j:ℝ)-i)]

private lemma scale (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, 3*n < 2^k ∧ 2^k ≤ 6*n := by
  have hex : ∃ k : ℕ, 3*n < 2^k := ⟨3*n,Nat.lt_two_pow_self⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hl := Nat.find_spec hex
  have hp : 0 < Nat.find hex := by
    by_contra! h
    rw [show Nat.find hex = 0 by omega,pow_zero] at hl
    omega
  have prev : 2^(Nat.find hex - 1) ≤ 3*n :=
    le_of_not_gt (Nat.find_min hex (Nat.sub_lt hp (by decide)))
  calc
    2^Nat.find hex = 2^(Nat.find hex - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hp]
    _ ≤ _ := by omega

private lemma find_close (u : ℕ → ℝ) (N n R : ℕ) (c δ : ℝ)
    (hδ : 0 < δ) (hR : δ*n < (R:ℝ)+1)
    (fit : ∑ i ∈ range N, (u i-c)^2 ≤ δ^3*n)
    (s : Finset ℕ) (hs : s ⊆ range N) (card : s.card = R+1) :
    ∃ i ∈ s, |u i-c| < δ := by
  by_contra! all
  have lo : ∑ _i ∈ s, δ^2 ≤ ∑ i ∈ s, (u i-c)^2 := by
    apply sum_le_sum
    intro i hi
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (all i hi) 2
  have le := (lo.trans (sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => sq_nonneg (u i-c)))).trans fit
  rw [sum_const,card,nsmul_eq_mul] at le
  push_cast at le
  linarith [mul_lt_mul_of_pos_right hR (sq_pos_of_pos hδ)]

theorem main : H1 → H2 → OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ ε hε
  let u := fun n : ℕ => (a n : ℝ)/(n:ℝ)^2
  let δ := min (ε/6) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have dsmall : δ ≤ 1/2 := min_le_right _ _
  have derr : δ ≤ ε/6 := min_le_left _ _
  obtain ⟨K,hK⟩ := eventually_atTop.1 (h₂ (δ^3/6) (by positivity))
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℕ)^K)] with n hn
  intro _
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨k,hk,hb⟩ := scale n hn0
  have ge : K ≤ k := by
    by_contra! sm
    have := Nat.pow_le_pow_right (by decide : 0 < 2) sm.le
    omega
  obtain ⟨c,hc⟩ := hK k ge
  have fit : ∑ i ∈ range (2^k), (u i - c)^2 ≤ δ^3*n := by
    have b : (2:ℝ)^k ≤ 6*n := by exact_mod_cast hb
    apply hc.trans
    linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ δ^3)]
  let R := ⌊δ*n⌋₊
  have le : (R:ℝ) ≤ δ*n := Nat.floor_le (by positivity)
  have lt : δ*n < (R:ℝ)+1 := Nat.lt_floor_add_one _
  have rlt : R < n := by
    have h : (R:ℝ) < n := by nlinarith
    exact_mod_cast h
  have close := find_close u (2^k) n R c δ hd lt fit
  obtain ⟨i,hi,hci⟩ := close (Icc (n-R) n)
    (by intro i h; rw [mem_Icc] at h; rw [mem_range]; omega)
    (by rw [Nat.card_Icc]; omega)
  obtain ⟨j,hj,hcj⟩ := close (Icc (2*n) (2*n+R))
    (by intro j h; rw [mem_Icc] at h; rw [mem_range]; omega)
    (by rw [Nat.card_Icc]; omega)
  rw [mem_Icc] at hi hj
  have p : (n:ℝ) ≤ i+(R:ℝ) := by exact_mod_cast (show n ≤ i+R by omega)
  have q : (j:ℝ) ≤ 2*(n:ℝ)+R := by exact_mod_cast hj.2
  have r : (n:ℝ) ≤ j := by exact_mod_cast (show n ≤ j by omega)
  have a₁ : (n:ℝ)*(u i-u n) ≤ 2*((n:ℝ)-i) := h₁ i n (by omega) hi.2
  have a₂ : (j:ℝ)*(u (2*n)-u j) ≤ 2*((j:ℝ)-↑(2*n:ℕ)) := h₁ (2*n) j (by omega) hj.1
  push_cast at a₂
  have u₁ : u i-u n ≤ 2*δ := by
    apply le_of_mul_le_mul_left _ hn'
    linarith
  have u₂ : u (2*n)-u j ≤ 2*δ := by
    apply le_of_mul_le_mul_left _ (hn'.trans_le r)
    nlinarith
  change u (2*n) ≤ u n + ε
  rw [abs_lt] at hci hcj
  linarith

end OMA.R_oeis_a390642_R1_H1_R1_H2_R1_H1_R1_H1_R1
