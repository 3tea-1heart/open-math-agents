import Mathlib.Init

/-!
# Connes-Kreimer Hopf algebra and cosmic Galois group

Source: https://mathoverflow.net/questions/94954

Partial formalization: for the ladder sub-Hopf algebra of the Connes-Kreimer
Hopf algebra (coproduct `Δ(l_n) = ∑_{k=0}^n l_k ⊗ l_{n-k}`), the antipode
coefficients satisfy the defining convolution identity `∑_{k=0}^n S(l_k) * l_{n-k} = δ_{n,0}`.
-/

namespace OMA.S_mo_94954

def convPair : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + convPair xs ys

def antipodePrefix (l : Nat → Int) : Nat → List Int
  | 0 => [1]
  | n + 1 =>
    let prev := antipodePrefix l n
    let lrev := (List.range (n + 1)).map (fun k => l (n + 1 - k))
    prev ++ [-convPair prev lrev]

theorem main :
    ∀ (l : Nat → Int), l 0 = 1 →
      ∀ n : Nat,
        convPair (antipodePrefix l n) ((List.range (n + 1)).map (fun k => l (n - k))) =
          if n = 0 then 1 else 0 := by
  sorry

end OMA.S_mo_94954
