import OMAReductions.R_oeis_a242242_R1
import Mathlib

/-!
Source: https://oeis.org/A242242, @para1lel's reduction #295396.
Credit: Justin Dehorty (@jdehorty), with OpenAI Codex assistance.
Number Rosette (https://doi.org/10.5281/zenodo.24490947) suggests
retaining both positions i,j in the orbit of 2. Squaring each bin pairs
two multipliers on that same grid. The diagonal and off-diagonal terms
admit separate estimates, independently of which multipliers collide.
H1 asks for the two correlations. H2 is purely a size inequality.
-/

open Finset
namespace OMA.R_oeis_a242242_R1_H3_R1

theorem square_bins {X : Type*} [Fintype X] [DecidableEq X] (m : ℕ) (g : ℕ → X)
    (u : ℕ → ℝ) :
    ∑ z : X, (∑ a ∈ Icc 1 m, if g a = z then u a else 0)^2 =
    ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m, if g a = g b then u a * u b else 0 := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  simp [eq_comm, mul_comm]

theorem sum_positions (m : ℕ) :
    (∑ a ∈ Icc 1 m, (a:ℝ))*2 = m * ((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    push_cast
    linarith

theorem energy_sum {X T : Type*} [Fintype X] [DecidableEq X]
    (m : ℕ) (g : ℕ → X) (s : Finset T) (u : T → ℕ → ℝ) (D C : ℝ)
    (hc : 0 ≤ C)
    (diag : ∀ a ∈ Icc 1 m, ∑ t ∈ s, u t a ^ 2 ≤ D + C * ((a:ℝ) + a))
    (cross : ∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, a ≠ b →
      ∑ t ∈ s, u t a * u t b ≤ C * ((a:ℝ) + b)) :
    (∑ t ∈ s, ∑ z : X, (∑ a ∈ Icc 1 m, if g a = z then u t a else 0)^2)
       ≤ m*D + C * (m:ℝ)^2 * (m+1) := by
  classical
  simp_rw [square_bins]
  have card : (Icc 1 m).card = m := by simp
  calc
    _ ≤ ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 m,
        ((if a = b then D else 0) + C * ((a:ℝ) + b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun b hb => ?_
          by_cases e : a = b
          · subst b
            simp only [if_true, ← pow_two]
            exact diag a ha
          simp only [if_neg e, zero_add]
          split_ifs with h
          · exact cross a ha b hb e
          · simp only [Finset.sum_const_zero]
            positivity
    _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          have inner : ∀ a ∈ Icc 1 m,
              (∑ b ∈ Icc 1 m, if a = b then D else (0:ℝ)) = D := by
            intro a ha
            simp [ha]
          rw [Finset.sum_congr rfl inner]
          simp only [Finset.sum_const, card, nsmul_eq_mul, ← Finset.mul_sum]
          have s := sum_positions m
          linear_combination C * (m:ℝ) * s

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (1000000 < p ∧ ¬((p-1)/2).Prime ∧
      ¬(p%4 = 3 ∧ IsPrimitiveRoot (4:ZMod p) ((p-1)/2) ∧
        24*((p-1)/2 - (p-1).totient - 1) + 3 < p)) →
    let L : ℕ := 2^(p-1).primeFactors.card
    let d := orderOf (2 : ZMod p)
    ¬ p ≤ 2^40 * L^24 → p ≤ 256*d*L^5 →
    let δ : ℝ := ∏ q ∈ (p-1).primeFactors, (1 - 1/(q:ℝ))
    let m := ⌈6 * (L:ℝ)^2 / δ^3⌉₊
    let n := (p-1)/(2*m)
    let D := δ * (1 - δ) * (n:ℝ)^2
    let C := δ^2 * (((L:ℝ) - 1)^2 + 1/8) * Real.sqrt p * ((n:ℝ) + (n:ℝ)^2 / d)
    let S := range n ×ˢ range n
    let G := (univ.filter fun u : (ZMod p)ˣ => orderOf u = p-1).image Units.val
    let U (t : ℕ × ℕ) (a : ℕ) : ℝ :=
      (if (2:ZMod p)^((t.1+t.2)*a) - 1 ∈ G then 1 else 0) - δ
    (∀ a ∈ Icc 1 m, ∑ t ∈ S, U t a ^ 2 ≤ D + C * ((a:ℝ) + a)) ∧
    (∀ a ∈ Icc 1 m, ∀ b ∈ Icc 1 m, a ≠ b →
      ∑ t ∈ S, U t a * U t b ≤ C * ((a:ℝ) + b))

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (1000000 < p ∧ ¬((p-1)/2).Prime ∧
      ¬(p%4 = 3 ∧ IsPrimitiveRoot (4:ZMod p) ((p-1)/2) ∧
        24*((p-1)/2 - (p-1).totient - 1) + 3 < p)) →
    let L : ℕ := 2^(p-1).primeFactors.card
    let d := orderOf (2 : ZMod p)
    ¬ p ≤ 2^40 * L^24 → p ≤ 256*d*L^5 →
    let δ : ℝ := ∏ q ∈ (p-1).primeFactors, (1 - 1/(q:ℝ))
    let m := ⌈6 * (L:ℝ)^2 / δ^3⌉₊
    let n := (p-1)/(2*m)
    let D := δ * (1 - δ) * (n:ℝ)^2
    let C := δ^2 * (((L:ℝ) - 1)^2 + 1/8) * Real.sqrt p * ((n:ℝ) + (n:ℝ)^2 / d)
    (0 < m ∧ 0 < n ∧ 2*n*m ≤ p-1 ∧ 2 * (L:ℝ) * Real.sqrt (2*(p:ℝ)) < n * δ) ∧
    0 < δ ∧ 4 * (L:ℝ)^2 * (m * D + C * (m:ℝ)^2 * (m + 1)) < ((m:ℝ)*n*δ^2)^2

theorem main : H1 → H2 → OMA.R_oeis_a242242_R1.H3 := by
  intro hc hs p hp hr hlarge hord
  let L : ℕ := 2^(p-1).primeFactors.card
  let d := orderOf (2 : ZMod p)
  let δ : ℝ := ∏ q ∈ (p-1).primeFactors, (1 - 1/(q:ℝ))
  let m := ⌈6 * (L:ℝ)^2 / δ^3⌉₊
  let n := (p-1)/(2*m)
  let D := δ * (1 - δ) * (n:ℝ)^2
  let C := δ^2 * (((L:ℝ) - 1)^2 + 1/8) * Real.sqrt p * ((n:ℝ) + (n:ℝ)^2 / d)
  let S := range n ×ˢ range n
  let G := (univ.filter fun u : (ZMod p)ˣ => orderOf u = p-1).image Units.val
  let U (t : ℕ × ℕ) (a : ℕ) : ℝ :=
    (if (2:ZMod p)^((t.1+t.2)*a) - 1 ∈ G then 1 else 0) - δ
  let T := m * D + C * (m:ℝ)^2 * (m+1)
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨diag,cross⟩ := hc p hr hlarge hord
  obtain ⟨hf,_,hsq⟩ := hs p hr hlarge hord
  let E (e : ℕ) := ∑ t ∈ S, ∑ z : ZMod p,
    (∑ a ∈ Icc 1 m, if (a : ZMod p)^e = z then U t a else 0)^2
  have hE (e : ℕ) : E e ≤ T :=
    energy_sum m (fun a => (a : ZMod p)^e) S U D C hC diag cross
  have hT : 0 ≤ T := by
    apply le_trans _ (hE 1)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hb : (∑ B ∈ (p-1).primeFactors.powerset, Real.sqrt (E ((p-1)/(∏ q ∈ B,q))))
      ≤ (L:ℝ) * Real.sqrt T := by
    calc
      _ ≤ ∑ _ ∈ (p-1).primeFactors.powerset, Real.sqrt T :=
        sum_le_sum fun _ _ => Real.sqrt_le_sqrt (hE _)
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_powerset]
  have hh : (2 * ((L:ℝ)*Real.sqrt T))^2 < ((m:ℝ)*n*δ^2)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hT]
    change 4 * (L:ℝ)^2 * T < ((m:ℝ)*n*δ^2)^2 at hsq
    convert hsq using 1; ring
  have ht : 2 * ((L:ℝ)*Real.sqrt T) < (m:ℝ)*n*δ^2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hh
  exact ⟨m,n,hf,lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) ht⟩

end OMA.R_oeis_a242242_R1_H3_R1
