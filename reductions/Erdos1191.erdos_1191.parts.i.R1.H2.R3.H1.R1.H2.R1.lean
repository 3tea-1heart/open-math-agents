import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
From a dense set without repeated positive differences, extract a ruler
starting at zero whose jump at rank i exceeds i. The thinning costs a
factor of four in rank. The dyadic hypotheses give deadlines at every
rank, so one can now search finite extensions with a fixed initial mark.
The jump bound makes old differences expire permanently. H3 certifies
that dropping them and skipping overlaps loses no collisions. H4 still
requires a uniform mathematical argument as K ranges over the naturals.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1

open Set

/-- Keep a subsequence with increasing lower bounds on consecutive gaps.
The index loss is at most four at every rank. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a →
    (∀ i j k l, i < j → k < l → a j - a i = a l - a k → j = l) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i, s i ≤ 4 * i) ∧
      ∀ i, 0 < i → a (s (i-1)) + i < a (s i)

/-- Convert the eventual dyadic bound to deadlines for every fourth mark. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (C N : ℕ), 0 < C →
    (∀ n ≥ N, 2 ^ n < C * (A ∩ Iic (2 ^ n)).ncard ^ 2 * n) →
    ∃ K : ℕ, ∀ i : ℕ, 0 < i →
      4 * i < (A ∩ Iic (K * i ^ 2 * (Nat.log 2 i + 1))).ncard

/-- Correctness of the finite search for arbitrary deadlines. -/
def H3 : Prop :=
  let clear (f : ℕ → ℕ) (d x : ℕ) : Bool :=
    (List.range d).all fun c =>
      (List.range (c+1)).all fun b =>
        (List.range b).all fun a =>
          decide (f b - f a ≤ d ∨ f b - f a ≠ x - f c)
  let live (u : ℕ → ℕ) (f : ℕ → ℕ) (d n : ℕ) : Bool :=
    Nat.rec (motive := fun _ => (ℕ → ℕ) → ℕ → Bool)
      (fun _ _ => true)
      (fun _ prev v j =>
        let lo := v (j-1) + j + 1
        (List.range' lo (u j + 1 - lo)).any fun x =>
          clear v j x && prev (Function.update v j x) (j+1)) n f d
  ∀ (u : ℕ → ℕ) (n : ℕ), live u (fun _ => 0) 1 n = true ↔
    ∃ g : ℕ → ℕ, g 0 = 0 ∧
      (∀ j, 0 < j → j ≤ n → g (j-1) + j < g j ∧ g j ≤ u j) ∧
      ∀ a b c d, a < b → c < d → b ≤ n → d ≤ n → g b - g a = g d - g c → b = d

/-- The only open step is finite exhaustion for each K. The search
starts at zero, with no eventual threshold. Unlike unrestricted rulers,
rank d requires a jump of at least d+1. This lets us permanently discard
every gap at most d, and the search tests only disjoint intervals.
At each proposed depth both the marks and the comparisons are bounded. -/
def H4 : Prop :=
  let clear (f : ℕ → ℕ) (d x : ℕ) : Bool :=
    (List.range d).all fun c =>
      (List.range (c+1)).all fun b =>
        (List.range b).all fun a =>
          decide (f b - f a ≤ d ∨ f b - f a ≠ x - f c)
  let live (u : ℕ → ℕ) (f : ℕ → ℕ) (d n : ℕ) : Bool :=
    Nat.rec (motive := fun _ => (ℕ → ℕ) → ℕ → Bool)
      (fun _ _ => true)
      (fun _ prev v j =>
        let lo := v (j-1) + j + 1
        (List.range' lo (u j + 1 - lo)).any fun x =>
          clear v j x && prev (Function.update v j x) (j+1)) n f d
  ∀ K : ℕ, ∃ n : ℕ, live (fun i => K * i ^ 2 * (Nat.log 2 i + 1))
    (fun _ => 0) 1 n = false

private lemma count_prefix (A : Set ℕ) [DecidablePred (· ∈ A)] (m : ℕ) :
    Nat.count (· ∈ A) (m+1) = (A ∩ Iic m).ncard := by
  rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [and_comm]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1.H2 := by
  classical
  intro thin deadlines check blocked A C N hC h
  obtain ⟨K,hK⟩ := deadlines A C N hC h
  let u := fun i : ℕ => K * i ^ 2 * (Nat.log 2 i + 1)
  let p := fun i : ℕ => i ∈ A
  have hc (i : ℕ) (hi : 0 < i) : 4*i < Nat.count p (u i + 1) := by
    rw [show Nat.count p (u i + 1) = _ from count_prefix A (u i)]
    exact hK i hi
  have hinf : (Set.ofPred p).Infinite := by
    intro hf
    have hlt := hc (hf.toFinset.card + 1) (by omega)
    have hle := Nat.count_le_card hf (u (hf.toFinset.card + 1) + 1)
    omega
  let a := Nat.nth p
  have ha : StrictMono a := Nat.nth_strictMono hinf
  have hm (i : ℕ) : a i ∈ A := Nat.nth_mem_of_infinite hinf i
  by_contra hbad
  have hu (i j k l : ℕ) (hij : i < j) (hkl : k < l)
      (e : a j - a i = a l - a k) : j = l := by
    have h₁ := ha hij
    have h₂ := ha hkl
    by_contra hne
    exact hbad ⟨a i, hm i, a j, hm j, a k, hm k, a l, hm l, h₁,
      fun eq => hne (ha.injective (by omega)), e⟩
  obtain ⟨s,hs,hsb,hgap⟩ := thin a ha hu
  obtain ⟨n,hn⟩ := blocked K
  apply Bool.false_ne_true
  refine hn.symm.trans ((check u n).2 ?_)
  let g := fun i => a (s i) - a (s 0)
  have hlow (i : ℕ) : a (s 0) ≤ a (s i) :=
    ha.monotone (hs.monotone (Nat.zero_le i))
  refine ⟨g, Nat.sub_self _, ?_, ?_⟩
  · intro j hj _
    constructor
    · have := hgap j hj
      have := hlow (j-1)
      unfold g
      omega
    · have he : a (4*j) < u j + 1 := Nat.nth_lt_of_lt_count (hc j hj)
      exact (Nat.sub_le _ _).trans ((ha.monotone (hsb j)).trans (Nat.le_of_lt_succ he))
  · intro r b c d hr hc' _ _ e
    have h₁ := hlow r
    have h₂ := hlow c
    have h₃ := ha (hs hr)
    have h₄ := ha (hs hc')
    unfold g at e
    exact hs.injective (hu _ _ _ _ (hs hr) (hs hc') (by omega))

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1
