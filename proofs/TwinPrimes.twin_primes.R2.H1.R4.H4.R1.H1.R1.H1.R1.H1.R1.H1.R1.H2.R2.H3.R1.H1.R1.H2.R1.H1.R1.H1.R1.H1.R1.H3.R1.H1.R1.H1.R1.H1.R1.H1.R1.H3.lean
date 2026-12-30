import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3`.

Reassembles the three dyadic partitions over `Nat.log 2` via `Finset.sum_fiberwise_of_maps_to`,
recombines the sign sums over `Bool` into `(Icc (-U) U).erase 0`, and collapses the ambient box
sum over `((Icc (-N) N).erase 0) ×ˢ (Icc 1 R)` to `T` via `Finset.sum_subset`.
-/

open Finset
open scoped Classical BigOperators

private lemma sum_dyadic (U : ℕ) (g : ℕ → ℂ) :
    (∑ l ∈ range (Nat.log 2 U + 1), ∑ m ∈ (Icc 1 U).filter (fun m => Nat.log 2 m = l), g m) =
    ∑ m ∈ Icc 1 U, g m := by
  refine Finset.sum_fiberwise_of_maps_to (fun m hm => ?_) g
  rw [mem_range]
  have hle : m ≤ U := (mem_Icc.mp hm).2
  have hlog : Nat.log 2 m ≤ Nat.log 2 U := Nat.log_mono_right hle
  omega

private lemma sum_signed (U : ℕ) (g : ℤ → ℂ) :
    (∑ σ : Bool, ∑ u ∈ Icc 1 U, g (if σ then (u : ℤ) else -(u : ℤ))) =
    ∑ s ∈ (Icc (-(U : ℤ)) (U : ℤ)).erase 0, g s := by
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  let P : Finset ℤ := (Icc 1 U).image (fun u : ℕ => (u : ℤ))
  let M : Finset ℤ := (Icc 1 U).image (fun u : ℕ => -(u : ℤ))
  have hP : (∑ u ∈ Icc 1 U, g (u : ℤ)) = ∑ s ∈ P, g s :=
    (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
  have hM : (∑ u ∈ Icc 1 U, g (-(u : ℤ))) = ∑ s ∈ M, g s :=
    (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
  have hdisj : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro s hsP hsM
    rcases mem_image.mp hsP with ⟨u, hu, rfl⟩
    rcases mem_image.mp hsM with ⟨v, hv, heq⟩
    have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
    have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
    omega
  have hunion : P ∪ M = (Icc (-(U : ℤ)) (U : ℤ)).erase 0 := by
    ext s
    simp only [P, M, mem_union, mem_image, mem_Icc, mem_erase]
    constructor
    · rintro (⟨u, ⟨hu1, huU⟩, rfl⟩ | ⟨v, ⟨hv1, hvU⟩, rfl⟩) <;> omega
    · rintro ⟨hne, hlo, hhi⟩
      by_cases hpos : 0 < s
      · left
        refine ⟨s.natAbs, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · right
        refine ⟨s.natAbs, ⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [hP, hM, ← Finset.sum_union hdisj, hunion]

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro T a R N J hT f
  dsimp only
  set d : ℕ → ℕ → Finset ℕ := fun U l => (Icc 1 U).filter (fun m => Nat.log 2 m = l)
  set sg : Bool → ℕ → ℤ := fun t m => if t then (m : ℤ) else -(m : ℤ)
  set inner : ℤ × ℕ → ℂ := fun p => ∑ s ∈ (Icc (-(J : ℤ)) (J : ℤ)).erase 0, f p s
  set F : ℤ × ℕ → ℂ := fun p => (if p ∈ T then a p else 0) * inner p
  -- Step 1: collapse the j-sum and σ-sum inside the RHS
  have step1 :
      ∀ r n : ℕ,
        (∑ j ∈ range (Nat.log 2 J + 1),
          ∑ σ : Bool, ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n,
            (if (sg τ m, z) ∈ T then a (sg τ m, z) else 0) *
              ∑ u ∈ d J j, f (sg τ m, z) (sg σ u)) =
        ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n, F (sg τ m, z) := by
    intro r n
    calc
      (∑ j ∈ range (Nat.log 2 J + 1),
          ∑ σ : Bool, ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n,
            (if (sg τ m, z) ∈ T then a (sg τ m, z) else 0) *
              ∑ u ∈ d J j, f (sg τ m, z) (sg σ u))
          = ∑ σ : Bool, ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n,
              ∑ j ∈ range (Nat.log 2 J + 1),
                (if (sg τ m, z) ∈ T then a (sg τ m, z) else 0) *
                  ∑ u ∈ d J j, f (sg τ m, z) (sg σ u) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ σ : Bool, ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n,
            (if (sg τ m, z) ∈ T then a (sg τ m, z) else 0) *
              ∑ u ∈ Icc 1 J, f (sg τ m, z) (sg σ u) := by
        refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ =>
          sum_congr rfl fun z _ => sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, sum_dyadic J (fun u => f (sg τ m, z) (sg σ u))]
      _ = ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n,
            ∑ σ : Bool,
              (if (sg τ m, z) ∈ T then a (sg τ m, z) else 0) *
                ∑ u ∈ Icc 1 J, f (sg τ m, z) (sg σ u) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n, F (sg τ m, z) := by
        refine sum_congr rfl fun τ _ => sum_congr rfl fun z _ => sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, sum_signed J (fun s => f (sg τ m, z) s)]
  -- Step 2: collapse the n-sum and r-sum and τ-sum
  have step2 :
      (∑ r ∈ range (Nat.log 2 R + 1), ∑ n ∈ range (Nat.log 2 N + 1),
        ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n, F (sg τ m, z)) =
      ∑ p ∈ ((Icc (-(N : ℤ)) (N : ℤ)).erase 0) ×ˢ (Icc 1 R), F p := by
    calc
      (∑ r ∈ range (Nat.log 2 R + 1), ∑ n ∈ range (Nat.log 2 N + 1),
          ∑ τ : Bool, ∑ z ∈ d R r, ∑ m ∈ d N n, F (sg τ m, z))
          = ∑ r ∈ range (Nat.log 2 R + 1), ∑ τ : Bool, ∑ z ∈ d R r,
              ∑ n ∈ range (Nat.log 2 N + 1), ∑ m ∈ d N n, F (sg τ m, z) := by
        refine sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        rw [Finset.sum_comm]
      _ = ∑ r ∈ range (Nat.log 2 R + 1), ∑ τ : Bool, ∑ z ∈ d R r,
            ∑ m ∈ Icc 1 N, F (sg τ m, z) := by
        refine sum_congr rfl fun r _ => sum_congr rfl fun τ _ => sum_congr rfl fun z _ => ?_
        exact sum_dyadic N (fun m => F (sg τ m, z))
      _ = ∑ τ : Bool, ∑ r ∈ range (Nat.log 2 R + 1), ∑ z ∈ d R r,
            ∑ m ∈ Icc 1 N, F (sg τ m, z) := Finset.sum_comm
      _ = ∑ τ : Bool, ∑ z ∈ Icc 1 R, ∑ m ∈ Icc 1 N, F (sg τ m, z) := by
        refine sum_congr rfl fun τ _ => ?_
        exact sum_dyadic R (fun z => ∑ m ∈ Icc 1 N, F (sg τ m, z))
      _ = ∑ z ∈ Icc 1 R, ∑ τ : Bool, ∑ m ∈ Icc 1 N, F (sg τ m, z) := Finset.sum_comm
      _ = ∑ z ∈ Icc 1 R, ∑ s ∈ (Icc (-(N : ℤ)) (N : ℤ)).erase 0, F (s, z) := by
        refine sum_congr rfl fun z _ => sum_signed N (fun s => F (s, z))
      _ = ∑ s ∈ (Icc (-(N : ℤ)) (N : ℤ)).erase 0, ∑ z ∈ Icc 1 R, F (s, z) := Finset.sum_comm
      _ = ∑ p ∈ ((Icc (-(N : ℤ)) (N : ℤ)).erase 0) ×ˢ (Icc 1 R), F p :=
        (Finset.sum_product' ((Icc (-(N : ℤ)) (N : ℤ)).erase 0) (Icc 1 R) (fun s z => F (s, z))).symm
  -- Step 3: reduce box sum to T
  have hT_sub : T ⊆ ((Icc (-(N : ℤ)) (N : ℤ)).erase 0) ×ˢ (Icc 1 R) := by
    intro p hp
    obtain ⟨h1ne, h1abs, h2pos, h2le⟩ := hT p hp
    refine mem_product.mpr ⟨mem_erase.mpr ⟨h1ne, mem_Icc.mpr ⟨?_, ?_⟩⟩, mem_Icc.mpr ⟨h2pos, h2le⟩⟩
    · have habs : p.1 = (p.1.natAbs : ℤ) ∨ p.1 = -(p.1.natAbs : ℤ) := Int.natAbs_eq p.1
      omega
    · have habs : p.1 = (p.1.natAbs : ℤ) ∨ p.1 = -(p.1.natAbs : ℤ) := Int.natAbs_eq p.1
      omega
  have step3 :
      (∑ p ∈ T, a p * inner p) =
      ∑ p ∈ ((Icc (-(N : ℤ)) (N : ℤ)).erase 0) ×ˢ (Icc 1 R), F p := by
    calc
      (∑ p ∈ T, a p * inner p) = ∑ p ∈ T, F p := by
        refine sum_congr rfl fun p hp => ?_
        simp only [F, if_pos hp]
      _ = ∑ p ∈ ((Icc (-(N : ℤ)) (N : ℤ)).erase 0) ×ˢ (Icc 1 R), F p := by
        refine Finset.sum_subset hT_sub fun p _ hpnot => ?_
        simp only [F, if_neg hpnot, zero_mul]
  rw [step3, ← step2]
  refine sum_congr rfl fun r _ => sum_congr rfl fun n _ => (step1 r n).symm
