import Mathlib.Init

/-!
# Request for article in Rev. Roumaine Math. Pures Appl. (1981)

Source: https://mathoverflow.net/questions/450336

Partial formalization of projective limits of inverse systems of sets
`π_n : X_{n+1} → X_n` (inspired by the paper's projective-limit view of
`L₁`-bounded martingales): two compatible threads agreeing at level `0` agree
at every level whenever all transition maps `π_n` are injective.
-/

namespace OMA.S_mo_450336

structure InvSystem where
  obj : Nat → Type
  proj : ∀ n, obj (n + 1) → obj n

def Thread (S : InvSystem) : Type :=
  { x : ∀ n, S.obj n // ∀ n, S.proj n (x (n + 1)) = x n }

theorem main :
    ∀ (S : InvSystem),
      (∀ n a b, S.proj n a = S.proj n b → a = b) →
      ∀ (x y : Thread S), x.1 0 = y.1 0 → ∀ n, x.1 n = y.1 n := by
  sorry

end OMA.S_mo_450336
