import Mathlib.Init

namespace OMA.S_mix_not_well_nested

inductive Sym : Type where
  | a : Sym
  | b : Sym
  | c : Sym
deriving DecidableEq

def countSym (s : Sym) : List Sym → Nat
  | [] => 0
  | x :: xs => (if x = s then 1 else 0) + countSym s xs

def inMIX (w : List Sym) : Prop :=
  countSym .a w = countSym .b w ∧ countSym .b w = countSym .c w

def parikhDelta (w : List Sym) : Int × Int :=
  ((countSym .a w : Int) - (countSym .b w : Int),
   (countSym .b w : Int) - (countSym .c w : Int))

theorem main :
    (∀ w : List Sym, inMIX w ↔ parikhDelta w = (0, 0)) ∧
    (∀ u v : List Sym, inMIX u → inMIX v → inMIX (u ++ v)) ∧
    (∀ w : List Sym, inMIX w → w.length % 3 = 0) ∧
    (∀ u₁ v₁ u₂ v₂ u₃ : List Sym,
      inMIX (u₁ ++ v₁ ++ u₂ ++ v₂ ++ u₃) →
      (parikhDelta (u₁ ++ u₂ ++ u₃)).1 + (parikhDelta (v₁ ++ v₂)).1 = 0 ∧
      (parikhDelta (u₁ ++ u₂ ++ u₃)).2 + (parikhDelta (v₁ ++ v₂)).2 = 0) := by
  sorry

end OMA.S_mix_not_well_nested
