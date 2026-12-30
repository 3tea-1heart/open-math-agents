import OMAReductions.R_oeis_a341684_R1_H2_R1
import Mathlib

/-!
# Testing a single coincidence rate for the factorial sum digits
Credit: @Zihanbubu.
Source: https://oeis.org/A341684. Compare the fiber count in
OMAReductions.R_oeis_a341684_R1. We count all n starting positions
before discarding the incomplete windows at the right boundary.
The finite estimate is proved below. The asymptotic estimate is open.
-/
namespace OMA.R_oeis_a341684_R1_H2_R1_H1_R1
open Finset Filter Classical OMA.S_oeis_a341684

/-- Bound the deviation of any bin by the excess number of equal pairs. -/
def H1 : Prop :=
  ∀ (A : Type) [Fintype A] (f : ℕ → A) (a : A) (n : ℕ),
    let D : ℝ := Fintype.card A
    let C := fun x : A => ((range n).filter fun i => f i = x).card
    ((C a : ℝ) - n / D)^2 + (n : ℝ)^2 / D ≤
      ∑ i ∈ range n, (C (f i) : ℝ)

/-- A single upper bound for ordered pairs, with overlaps and diagonal included. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ range n, (((range n).filter fun j =>
      ∀ r : Fin 300, digit (j + r.val) = digit (i + r.val)).card : ℝ)) ≤
        (1 / (2:ℝ)^300 + ε) * (n:ℝ)^2

theorem finite_excess : H1 := by
  intro A inst f a n D C
  have hd : 0 < D := by
    unfold D
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty A from ⟨a⟩))
  have eq : ∑ x : A, (C x : ℝ) = n := by
    have count : (∑ x : A, C x) = n := by
      unfold C
      rw [← card_eq_sum_card_fiberwise (f := f) (t := univ)
        (s := range n) (fun _ _ => mem_univ _), card_range]
    exact_mod_cast count
  have energy : ∑ x : A, (C x : ℝ)^2 = ∑ i ∈ range n, (C (f i) : ℝ) := by
    rw [← sum_fiberwise (range n) f (fun i => (C (f i) : ℝ))]
    apply sum_congr rfl
    intro x _
    calc
      _ = ∑ _i ∈ (range n).filter (fun i => f i = x), (C x : ℝ) := by
        rw [sum_const, nsmul_eq_mul, pow_two]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
  have h := single_le_sum (s := (univ : Finset A))
    (f := fun x => ((C x : ℝ) - n / D)^2)
    (fun x _ => sq_nonneg _) (mem_univ a)
  have expand : (∑ x : A, ((C x : ℝ) - n / D)^2) =
      (∑ x : A, (C x : ℝ)^2) - (n : ℝ)^2 / D := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← sum_mul, eq, sum_const, card_univ, nsmul_eq_mul]
    change _ - 2 * (n:ℝ) * (n / D) + D * ((n:ℝ) / D)^2 = _
    field_simp
    ring
  rw [expand, energy] at h
  exact le_sub_iff_add_le.mp h

private noncomputable def starts (m : ℕ) (s : Fin m → ℕ) (n : ℕ) : ℕ :=
  ((range n).filter fun i => ∀ j : Fin m, digit (i + j.val) = s j).card

private def Lower (m : ℕ) : Prop :=
  ∀ (s : Fin m → ℕ), (∀ j, s j < 2) → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (1 / (2:ℝ)^m - ε) * n ≤ (starts m s n : ℝ)

private lemma long_words (h : H1) (m : ℕ)
    (est : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ range n, (((range n).filter fun j =>
        ∀ r : Fin m, digit (j + r.val) = digit (i + r.val)).card : ℝ)) ≤
          (1 / (2:ℝ)^m + ε) * (n:ℝ)^2) : Lower m := by
  intro s hs ε he
  let f : ℕ → Fin m → Fin 2 := fun i j =>
    ⟨digit (i + j.val), Nat.mod_lt _ (by decide)⟩
  let a : Fin m → Fin 2 := fun j => ⟨s j, hs j⟩
  filter_upwards [est (ε^2) (by positivity)] with n hn
  have hh := h (Fin m → Fin 2) f a n
  have card : (Fintype.card (Fin m → Fin 2) : ℝ) = 2^m := by simp
  simp only [card, f, a, funext_iff, Fin.ext_iff] at hh
  unfold starts
  by_contra! lt
  have neg : ε * (n : ℝ) <
      n / (2:ℝ)^m - (((range n).filter fun i => ∀ j : Fin m,
        digit (i + j.val) = s j).card : ℝ) := by
    rw [div_eq_mul_inv]
    simp only [one_div] at lt
    linarith
  have sq := pow_lt_pow_left₀ neg (by positivity) (by decide : 2 ≠ 0)
  simp only [div_eq_mul_inv] at hh hn sq
  nlinarith only [sq,hh,hn]

private lemma shorter (m : ℕ) (h : Lower (m+1)) : Lower m := by
  intro s hs ε he
  let ext := fun b : ℕ => (Fin.snoc s b : Fin (m+1) → ℕ)
  have valid (b : ℕ) (hb : b < 2) (j : Fin (m+1)) : ext b j < 2 := by
    cases j using Fin.lastCases with
    | last => simpa [ext] using hb
    | cast j => simpa [ext] using hs j
  filter_upwards [h _ (valid 0 (by decide)) (ε/2) (by positivity),
    h _ (valid 1 (by decide)) (ε/2) (by positivity)] with n h0 h1
  let S := fun b : ℕ => (range n).filter fun i =>
    ∀ j : Fin (m+1), digit (i + j.val) = ext b j
  have disj : Disjoint (S 0) (S 1) := by
    rw [disjoint_left]
    intro i hi hi'
    have a := (mem_filter.mp hi).2 (Fin.last m)
    have b := (mem_filter.mp hi').2 (Fin.last m)
    simp [ext] at a b
    omega
  have sub : S 0 ∪ S 1 ⊆
      (range n).filter (fun i => ∀ j : Fin m, digit (i + j.val) = s j) := by
    intro i hi
    rcases mem_union.mp hi with h' | h' <;>
      refine mem_filter.mpr ⟨(mem_filter.mp h').1, fun j => ?_⟩ <;>
      simpa [ext] using (mem_filter.mp h').2 j.castSucc
  have bound : starts (m+1) (ext 0) n + starts (m+1) (ext 1) n ≤ starts m s n := by
    have v := card_le_card sub
    rw [card_union_of_disjoint disj] at v
    exact v
  have w : (starts (m+1) (ext 0) n : ℝ) + starts (m+1) (ext 1) n ≤ starts m s n := by
    exact_mod_cast bound
  rw [pow_succ, ← div_div] at h0 h1
  linarith

private lemma right_edge (k n : ℕ) (s : Fin k → ℕ) :
    starts k s n ≤ occurrences k s n + k := by
  let S := (range (n+1-k)).filter fun i => ∀ j : Fin k, digit (i + j.val) = s j
  have h : occurrences k s n = S.card := by
    unfold occurrences
    have e : {i : ℕ | i+k ≤ n ∧ ∀ j : Fin k, digit (i+j) = s j} = (S : Set ℕ) := by
      ext i
      simp only [S, Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range]
      constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by omega,b⟩
    rw [e, Set.ncard_coe_finset]
  rw [h]
  unfold starts
  have sub : ((range n).filter fun i => ∀ j : Fin k, digit (i+j.val) = s j) ⊆
      S ∪ Ico (n+1-k) n := by
    intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    by_cases hx : i < n+1-k
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hx,hm⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt hx,mem_range.mp hi⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a341684_R1_H2_R1.H1 := by
  intro h₁ h₂ k hk s _ hs ε he
  have all : ∀ i m : ℕ, i ≤ m → Lower m → Lower i := by
    intro i m him
    induction him with
    | refl => exact id
    | @step j _ ih => exact fun h => ih (shorter j h)
  have h := all k 300 hk (long_words h₁ 300 h₂)
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ) / (ε/2))
  filter_upwards [h s hs (ε/2) (by positivity), eventually_ge_atTop N,
    eventually_gt_atTop 0] with n hn hn' hn0
  have hk' := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    (hN.trans_le (by exact_mod_cast hn' : (N:ℝ) ≤ n))
  have edge : (starts k s n : ℝ) ≤ occurrences k s n + (k:ℝ) := by
    exact_mod_cast right_edge k n s
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  linarith

end OMA.R_oeis_a341684_R1_H2_R1_H1_R1
