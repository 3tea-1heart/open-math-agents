import OMAReductions.R_Erdos734_erdos_734_R1_H2_R1_H1_R1

namespace OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1_H1_R1

open Finset

/-- Partial labelled word construction at even orders `u`. -/
def H1 : Prop :=
  ∃ J K B L N : ℕ, ∀ u : ℕ, N ≤ u → Even u → ∃ q p m : ℕ, 2 ≤ q ∧ q ≤ p ∧ p ≤ J*q ∧
    u ≤ q*p ∧ q*p ≤ L*u ∧ ∃ (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p),
      (∀ i, 2 ≤ (S i).card) ∧
      (∀ i j : Fin m, i ≠ j → Set.InjOn (fun a => w i a-w j a) (↑(S i ∩ S j) : Set (Fin q))) ∧
      (q*(q-1)*p ≤ (∑ i, (S i).card*((S i).card-1))+2*B) ∧
      ∀ j : ℕ, ((univ : Finset (Fin m)).filter (fun i => j^2 ≤ (S i).card ∧ (S i).card < (j+1)^2)).card ≤ K*(2*j+1)

/-- Partial labelled word construction at odd orders `u`. -/
def H2 : Prop :=
  ∃ J K B L N : ℕ, ∀ u : ℕ, N ≤ u → Odd u → ∃ q p m : ℕ, 2 ≤ q ∧ q ≤ p ∧ p ≤ J*q ∧
    u ≤ q*p ∧ q*p ≤ L*u ∧ ∃ (S : Fin m → Finset (Fin q)) (w : Fin m → Fin q → ZMod p),
      (∀ i, 2 ≤ (S i).card) ∧
      (∀ i j : Fin m, i ≠ j → Set.InjOn (fun a => w i a-w j a) (↑(S i ∩ S j) : Set (Fin q))) ∧
      (q*(q-1)*p ≤ (∑ i, (S i).card*((S i).card-1))+2*B) ∧
      ∀ j : ℕ, ((univ : Finset (Fin m)).filter (fun i => j^2 ≤ (S i).card ∧ (S i).card < (j+1)^2)).card ≤ K*(2*j+1)

theorem main :
    H1 → H2 → OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨J1, K1, B1, L1, N1, h1⟩ ⟨J2, K2, B2, L2, N2, h2⟩
  refine ⟨max J1 J2, max K1 K2, max B1 B2, max L1 L2, max N1 N2, ?_⟩
  intro u hu
  rcases Nat.even_or_odd u with he | ho
  · rcases h1 u (le_trans (le_max_left N1 N2) hu) he with
      ⟨q, p, m, h2q, hqp, hpJ, huqp, hqpu, S, w, hS, hInj, hdef, hquota⟩
    refine ⟨q, p, m, h2q, hqp, ?_, huqp, ?_, S, w, hS, hInj, ?_, ?_⟩
    · exact le_trans hpJ (Nat.mul_le_mul_right q (le_max_left J1 J2))
    · exact le_trans hqpu (Nat.mul_le_mul_right u (le_max_left L1 L2))
    · exact le_trans hdef
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (le_max_left B1 B2)) _)
    · intro j
      exact le_trans (hquota j) (Nat.mul_le_mul_right (2 * j + 1) (le_max_left K1 K2))
  · rcases h2 u (le_trans (le_max_right N1 N2) hu) ho with
      ⟨q, p, m, h2q, hqp, hpJ, huqp, hqpu, S, w, hS, hInj, hdef, hquota⟩
    refine ⟨q, p, m, h2q, hqp, ?_, huqp, ?_, S, w, hS, hInj, ?_, ?_⟩
    · exact le_trans hpJ (Nat.mul_le_mul_right q (le_max_right J1 J2))
    · exact le_trans hqpu (Nat.mul_le_mul_right u (le_max_right L1 L2))
    · exact le_trans hdef
        (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (le_max_right B1 B2)) _)
    · intro j
      exact le_trans (hquota j) (Nat.mul_le_mul_right (2 * j + 1) (le_max_right K1 K2))

end OMA.R_Erdos734_erdos_734_R1_H2_R1_H1_R1_H1_R1
