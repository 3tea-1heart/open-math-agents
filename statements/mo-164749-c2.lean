-- corrects: mo-164749
import Mathlib

/-!
# All integers from the smallest digit stream with a window filter

Source: https://mathoverflow.net/questions/164749 (asked by bobuhito)
Credit: @yhay81

The question: integers are written with `D` digits, each digit taking `B` values. Is it possible to
choose one cyclic stream of `B^D` digits and `D` relative window positions such that all `B^D`
integers come out when the windows move along the stream? The statement below says yes for all
`B ≥ 1` and `D ≥ 1`.

The former edition stated only the case `B = D = 4`. The source asks about `D` digits of `B` values
in general and wants the case `D = 4`, `B = 4` only if there is no general method.

Conventions. Digits are elements of `Fin B`. The stream is a function `s` on `ZMod (B ^ D)`, so
positions are taken cyclically. The window positions are `p : Fin D → ZMod (B ^ D)`, and at shift
`t` the `j`-th digit read is `s (t + p j)`. Since there are `B^D` shifts and `B^D` words, all words
come out exactly when the map from shifts to words is a bijection. The positions may be chosen
freely, as in the question. The cases `B = 0` and `D = 0` are left out as degenerate.

The solution is in the source: the answer by Nick Gill, like a comment by Gerhard Paseman, points to
De Bruijn sequences, and hobbs remarks that the window may be chosen with consecutive positions.

Not treated: the further question in the comments, whether a stream exists for every prescribed
choice of the window positions.
-/

namespace OMA.S_mo_164749_c2

/-- For every base `B ≥ 1` and length `D ≥ 1` there are a cyclic stream of `B^D` digits and `D`
window positions that read every `D`-digit word exactly once per cycle. -/
theorem main : ∀ B D : ℕ, 1 ≤ B → 1 ≤ D →
    ∃ s : ZMod (B ^ D) → Fin B, ∃ p : Fin D → ZMod (B ^ D),
      Function.Bijective (fun t : ZMod (B ^ D) => fun j : Fin D => s (t + p j)) := by
  sorry

end OMA.S_mo_164749_c2
