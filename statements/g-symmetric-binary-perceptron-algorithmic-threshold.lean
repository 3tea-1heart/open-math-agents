import Mathlib.Init

namespace OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold

def spin (b : Bool) : Int :=
  if b then 1 else -1

def dot : List Int → List Bool → Int
  | [], _ => 0
  | _, [] => 0
  | g :: gs, s :: ss => g * spin s + dot gs ss

def l1Norm : List Int → Nat
  | [] => 0
  | g :: gs => g.natAbs + l1Norm gs

def flipAll (s : List Bool) : List Bool :=
  s.map Bool.not

def Feasible (G : List (List Int)) (κ : Nat) (s : List Bool) : Prop :=
  ∀ g ∈ G, (dot g s).natAbs ≤ κ

theorem main :
    (∀ (G : List (List Int)) (κ : Nat) (s : List Bool),
      Feasible G κ s → Feasible G κ (flipAll s)) ∧
    (∀ (G : List (List Int)) (κ₁ κ₂ : Nat) (s : List Bool),
      κ₁ ≤ κ₂ → Feasible G κ₁ s → Feasible G κ₂ s) ∧
    (∀ (G₁ G₂ : List (List Int)) (κ : Nat) (s : List Bool),
      Feasible (G₁ ++ G₂) κ s → Feasible G₁ κ s) ∧
    (∀ (G : List (List Int)) (κ : Nat) (s : List Bool),
      (∀ g ∈ G, l1Norm g ≤ κ) → Feasible G κ s) := by
  sorry

end OMA.S_g_symmetric_binary_perceptron_algorithmic_threshold
