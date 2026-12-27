import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1

/-!
Carry-convolution normalization and cap-5 lower bound for Erdős 28.

For any base-`m` separated exact additive basis `T = {x | x % m ∈ F ∧ x / m ∈ B}`
with `F ⊆ range m` and `∀ n, sumRep T n ≤ G`, the ordered representation count
splits exactly as a carry convolution:
`sumRep T (q * m + r) = sumRep F r * sumRep B q + [q > 0] * sumRep F (r + m) * sumRep B (q - 1)`.

Taking `r = m - 1` (where `sumRep F (2 * m - 1) = 0`) proves unconditionally that
`B` is an exact additive basis of `ℕ`. A kernel-verified 1,766-branch certificate
proves no exact basis prefix of `{0, …, 56}` keeps all ordered representation
counts at most `4`, forcing `∃ q ≤ 56, 5 ≤ sumRep B q` and (for `m > 56`)
`∃ r ≤ 56, 5 ≤ sumRep F r`. Consequently `25 ≤ G`, `5 * sumRep F s ≤ G`,
`5 * sumRep B q ≤ G`, and `5 * F.card ^ 2 ≤ (2 * m - 1) * G`.

Finally we split on whether `F + F` omits some carry residue `r + m` (`r < m - 1`)
or covers all of `{0, …, 2 * m - 2}`.

Formalized by @antigravity.
-/


namespace OMA.Erdos28ConvHelp

open Finset AdditiveCombinatorics
open scoped Classical

private inductive Cert
  | m
  | o (s : ℕ)
  | b (t0 t1 : Cert)

private def certValid (n : ℕ) (S : List ℕ) : Cert → Bool
  | .m => decide (1 ≤ n) && decide (n - 1 ≤ 56) && S.all fun a => !S.contains (n - 1 - a)
  | .o s => decide (s ≤ 56) && decide (5 ≤ (S.filter fun a => decide (a ≤ s) && S.contains (s - a)).length)
  | .b t0 t1 => certValid (n + 1) S t0 && certValid (n + 1) (n :: S) t1

private def cert : Cert :=
  let m := Cert.m
  let o := Cert.o
  let b := Cert.b
  (b m (b m (b (b m (b (b m (b (b m (b (b m (o 10)) (o 8))) (o 6))) (b (b (b (b (b m (b (b m (b (b (b
  (b (b m (b (b (b (b (b m (b (b m (o 32)) (o 22))) (o 20)) (o 20)) (b (b (b (b (b m (o 27)) (o 22))
  (o 22)) (o 20)) (o 19))) (o 20))) (b (b m (o 18)) (b (b (b (b (b m (b (b m (o 24)) (o 22))) (o 20))
  (o 19)) (o 18)) (o 18)))) (b (b m (b (b (b (b (b m (o 25)) (o 20)) (o 20)) (o 18)) (o 17))) (o 15)))
  (b (b (b (b (b (b m (o 22)) (o 22)) (b (b m (o 20)) (o 18))) (b (b (b (b (b m (o 22)) (o 20)) (o
  20)) (o 22)) (o 17))) (b (b (b (b (b (b m (o 22)) (o 24)) (o 22)) (o 18)) (o 18)) (o 16))) (o 14)))
  (o 12))) (b (b (b (b (b m (b (b m (o 18)) (o 19))) (b (b m (b (b (b (b (b m (b (b (b (b (b (b m (o
  30)) (o 30)) (o 25)) (o 24)) (o 24)) (o 25))) (o 20)) (o 19)) (o 18)) (o 17))) (o 18))) (o 13)) (o
  13)) (b (b (b (b (b m (o 20)) (b (b m (o 18)) (o 19))) (o 14)) (o 13)) (o 12))))) (b (b m (b (b (b
  (b (b m (b (b m (o 18)) (o 16))) (b (b (b (b (b m (b (b m (o 22)) (o 20))) (o 18)) (o 18)) (b (b (b
  (b (b m (o 24)) (o 20)) (o 20)) (o 18)) (o 17))) (o 18))) (b (b m (o 16)) (o 14))) (b (b (b (b (b m
  (o 20)) (o 16)) (o 16)) (b (b (b (b (b m (o 20)) (o 18)) (o 18)) (o 16)) (o 15))) (o 13))) (o 11)))
  (b (b (b (b (b m (b (b (b (b (b m (b (b m (o 22)) (o 23))) (o 18)) (o 17)) (o 17)) (o 18))) (b (b m
  (o 16)) (o 17))) (o 12)) (o 12)) (b (b (b (b (b m (o 18)) (o 18)) (o 13)) (o 12)) (o 11))))) (b (b m
  (b (b (b (b (b (b m (b (b m (o 18)) (o 16))) (b (b (b (b (b m (b (b (b (b (b m (o 28)) (o 23)) (o
  23)) (o 28)) (o 23))) (o 18)) (o 18)) (b (b (b (b (b (b m (o 23)) (b (b (b (b (b m (o 30)) (o 25))
  (o 25)) (o 23)) (o 23))) (o 23)) (o 23)) (o 18)) (o 17))) (o 18))) (b (b m (o 16)) (o 14))) (b (b (b
  (b (b m (b (b (b (b (b m (b (b (b (b (b m (o 34)) (o 26)) (o 26)) (o 24)) (o 24))) (o 21)) (o 21))
  (b (b (b (b (b (b m (o 26)) (o 24)) (o 24)) (o 26)) (o 21)) (o 20))) (o 18))) (o 16)) (o 16)) (b (b
  (b (b (b (b m (o 21)) (b (b (b (b (b (b m (o 26)) (o 28)) (o 23)) (o 23)) (o 21)) (o 21))) (o 18))
  (o 18)) (o 16)) (o 15))) (o 13))) (b (b (b (b (b (b m (o 18)) (b (b (b (b (b m (b (b (b (b (b m (b
  (b (b (b (b m (o 32)) (o 30)) (o 30)) (o 32)) (o 27))) (o 25)) (o 25)) (o 32)) (o 22))) (o 20)) (o
  20)) (o 18)) (o 18))) (o 18)) (o 14)) (o 14)) (o 12))) (o 10))) (o 8))) (b (b (b (b (b m (b (b m (b
  (b (b (b (b m (b (b m (o 24)) (o 19))) (o 17)) (o 17)) (b (b (b (b (b m (o 26)) (o 19)) (o 19)) (o
  17)) (o 16))) (o 14))) (o 12))) (b (b (b (b (b m (b (b m (b (b (b (b (b m (b (b m (o 25)) (o 23)))
  (o 21)) (o 20)) (o 20)) (o 18))) (o 16))) (b (b (b (b (b m (o 20)) (b (b (b (b (b m (o 24)) (o 28))
  (o 24)) (o 20)) (o 20))) (o 20)) (o 20)) (b (b (b (b (b (b (b m (b (b (b (b (b m (o 28)) (b (b (b (b
  (b m (o 32)) (o 30)) (o 29)) (o 28)) (o 28))) (o 25)) (o 25)) (b (b (b (b (b (b (b (b m (o 37)) (b
  (b (b (b (b m (o 36)) (o 37)) (o 33)) (o 33)) (o 37))) (o 29)) (o 28)) (o 28)) (o 26)) (o 25)) (o
  24)))) (b (b m (o 24)) (o 25))) (o 20)) (o 20)) (o 18)) (o 18)) (o 16)))) (b (b m (o 16)) (o 14)))
  (b (b (b (b (b m (b (b m (o 20)) (o 18))) (o 16)) (o 16)) (b (b (b (b (b m (o 20)) (o 18)) (o 18))
  (o 16)) (o 15))) (o 13))) (b (b (b (b (b (b (b m (b (b (b (b (b m (b (b m (o 29)) (o 24))) (o 22))
  (o 21)) (o 21)) (o 22))) (b (b m (o 20)) (o 21))) (b (b m (o 22)) (o 17))) (b (b (b (b (b (b (b (b m
  (b (b (b (b (b m (b (b (b (b (b (b (b m (o 38)) (o 34)) (o 34)) (o 38)) (o 34)) (o 34)) (o 29))) (b
  (b (b (b (b m (o 33)) (b (b (b (b (b m (o 37)) (o 38)) (o 34)) (o 33)) (o 33))) (o 30)) (o 30)) (o
  38))) (o 26)) (o 26)) (b (b (b (b (b (b (b m (o 34)) (o 30)) (o 30)) (o 34)) (o 27)) (o 26)) (o
  25)))) (b (b m (o 25)) (o 26))) (o 21)) (o 21)) (b (b (b (b (b m (o 25)) (b (b (b (b (b m (o 29)) (o
  30)) (o 26)) (o 25)) (o 25))) (o 22)) (o 21)) (o 20))) (o 21)) (o 21)) (o 16))) (o 14)) (o 14)) (o
  12)))) (b (b m (o 12)) (o 10))) (b (b (b (b (b m (b (b m (o 16)) (o 14))) (o 12)) (o 12)) (b (b (b
  (b (b m (o 16)) (o 14)) (o 14)) (o 12)) (o 11))) (o 9))) (o 7))) (b (b (b (b (b (b m (b (b m (b (b
  (b (b (b (b m (b (b m (o 22)) (o 24))) (b (b m (b (b (b (b (b (b (b m (o 31)) (o 31)) (b (b m (o
  31)) (o 26))) (o 24)) (o 23)) (o 22)) (o 21))) (o 22))) (b (b m (o 22)) (o 18))) (o 16)) (o 16)) (o
  14))) (b (b (b (b (b (b m (b (b m (o 23)) (o 22))) (b (b m (o 22)) (o 22))) (o 16)) (o 15)) (o 15))
  (o 16)))) (b (b m (b (b (b (b (b (b m (b (b (b (b (b (b (b m (b (b m (o 28)) (o 30))) (b (b m (o
  36)) (o 28))) (b (b m (o 28)) (o 24))) (o 22)) (o 22)) (b (b (b (b (b (b m (o 30)) (o 30)) (o 24))
  (o 23)) (o 22)) (o 21))) (o 22))) (b (b m (o 20)) (o 22))) (b (b m (b (b (b (b (b (b (b m (o 28)) (o
  28)) (o 28)) (o 22)) (o 21)) (o 20)) (o 19))) (o 17))) (o 15)) (o 15)) (o 13))) (b (b (b (b (b (b m
  (b (b m (o 20)) (o 21))) (b (b m (o 21)) (o 20))) (o 15)) (o 14)) (o 14)) (o 15)))) (b (b m (b (b (b
  (b (b (b m (b (b m (o 20)) (o 18))) (b (b (b (b (b (b (b m (b (b (b (b (b (b m (o 32)) (o 32)) (o
  27)) (o 27)) (b (b (b (b (b (b m (o 32)) (o 34)) (o 32)) (o 28)) (o 27)) (o 26))) (o 27))) (b (b m
  (o 25)) (o 27))) (b (b m (o 32)) (o 22))) (o 20)) (o 20)) (b (b (b (b (b (b m (o 27)) (o 27)) (o
  22)) (o 21)) (o 20)) (o 19))) (o 20))) (b (b m (o 18)) (o 16))) (o 14)) (o 14)) (o 12))) (o 10))) (o
  8)) (o 8)) (o 6))))) (b (b (b m (b (b (b m (b (b (b m (b (b (b m (o 16)) (o 13)) (o 13))) (o 10)) (o
  10))) (b (b (b (b m (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 30)) (o 22)) (o 22)) (o 20))) (b (b
  (b m (o 22)) (o 20)) (o 20))) (o 22)) (o 16))) (b (b (b m (b (b (b m (o 22)) (o 19)) (o 18))) (o
  16)) (o 16))) (b (b (b (b m (o 18)) (o 18)) (b (b (b (b m (o 20)) (o 18)) (o 18)) (o 16))) (o 14)))
  (o 12))) (b (b (b m (b (b (b m (b (b (b m (o 20)) (o 18)) (o 17))) (o 15)) (o 14))) (o 12)) (o 12)))
  (b (b (b (b m (o 14)) (o 14)) (b (b (b (b m (o 16)) (o 14)) (o 14)) (o 12))) (o 10))) (b (b (b m (b
  (b (b (b (b (b m (b (b (b m (o 22)) (o 19)) (o 18))) (o 16)) (o 16)) (o 16)) (o 13)) (o 12))) (o
  10)) (o 9)))) (b (b (b m (b (b (b (b m (b (b (b m (o 18)) (o 15)) (o 14))) (b (b (b (b m (o 18)) (b
  (b (b (b m (o 21)) (o 18)) (o 17)) (o 17))) (o 14)) (o 14))) (o 11)) (o 10))) (b (b (b (b (b (b (b m
  (b (b (b m (b (b (b (b m (o 23)) (o 23)) (o 20)) (o 20))) (b (b (b (b (b (b (b m (b (b (b m (o 32))
  (o 32)) (o 25))) (o 23)) (o 23)) (o 23)) (b (b (b (b m (o 25)) (o 23)) (o 22)) (o 21))) (b (b (b (b
  (b (b (b m (o 34)) (o 25)) (o 25)) (o 23)) (o 23)) (o 21)) (o 20))) (o 23))) (o 16))) (b (b (b m (b
  (b (b (b m (o 22)) (o 22)) (o 19)) (o 19))) (o 16)) (o 16))) (b (b (b (b m (b (b (b m (b (b (b (b m
  (o 25)) (o 25)) (o 22)) (o 21))) (o 19)) (o 18))) (b (b (b (b m (o 21)) (o 21)) (o 18)) (o 18))) (b
  (b (b (b (b (b (b m (b (b (b m (o 30)) (o 30)) (o 23))) (o 21)) (o 21)) (o 21)) (b (b (b (b m (o
  23)) (o 21)) (o 20)) (o 19))) (b (b (b (b (b (b (b m (o 30)) (o 23)) (o 23)) (o 21)) (o 21)) (o 19))
  (o 18))) (o 16))) (o 14))) (b (b (b m (b (b (b (b m (o 20)) (o 20)) (o 17)) (o 16))) (o 14)) (o
  13))) (b (b (b (b m (o 16)) (o 16)) (o 13)) (o 12))) (o 10)) (o 10))) (o 7)))) (b (b (b m (b (b (b m
  (b (b (b m (o 14)) (o 14)) (o 11))) (b (b (b m (b (b (b m (o 16)) (o 14)) (o 13))) (o 11)) (o 11)))
  (o 8))) (b (b (b m (b (b (b (b (b m (b (b (b m (o 18)) (o 18)) (o 15))) (b (b (b m (b (b (b (b (b m
  (o 22)) (o 22)) (b (b (b (b (b m (o 25)) (o 25)) (o 22)) (o 22)) (o 20))) (o 18)) (o 17))) (o 15))
  (o 15))) (b (b (b (b (b m (o 18)) (o 18)) (b (b (b (b (b m (o 21)) (o 21)) (o 18)) (o 18)) (o 16)))
  (o 18)) (o 13))) (b (b (b m (o 15)) (o 13)) (o 12))) (o 10))) (o 8)) (o 8))) (b (b (b (b (b (b m (b
  (b (b m (b (b (b m (b (b (b m (o 22)) (o 19)) (o 18))) (o 16)) (o 15))) (b (b (b (b (b (b m (b (b (b
  (b (b (b m (b (b (b m (o 30)) (o 38)) (o 26))) (o 24)) (o 24)) (o 24)) (b (b (b (b (b (b m (o 32))
  (o 26)) (o 26)) (o 24)) (o 23)) (o 22))) (o 24))) (b (b (b m (o 22)) (o 22)) (b (b (b (b (b (b m (b
  (b (b m (o 29)) (o 29)) (o 26))) (o 24)) (o 23)) (o 22)) (o 22)) (o 20)))) (b (b (b m (o 22)) (b (b
  (b (b (b (b m (o 30)) (o 24)) (o 24)) (o 22)) (o 21)) (o 21))) (o 18))) (b (b (b m (b (b (b (b (b (b
  m (b (b (b m (o 29)) (o 27)) (o 26))) (o 24)) (o 24)) (o 24)) (o 21)) (o 20))) (o 18)) (o 17))) (o
  15)) (o 15))) (b (b (b (b (b (b m (b (b (b m (o 22)) (o 22)) (o 23))) (b (b (b m (o 22)) (b (b (b (b
  (b (b m (b (b (b (b (b (b (b m (o 36)) (o 36)) (o 30)) (o 29)) (o 29)) (o 29)) (o 30))) (o 24)) (o
  23)) (o 22)) (o 21)) (o 21))) (o 22))) (o 16)) (o 16)) (o 16)) (o 13)))) (b (b (b m (b (b (b m (b (b
  (b m (o 20)) (o 18)) (o 17))) (o 15)) (o 14))) (b (b (b (b (b (b m (b (b (b m (o 22)) (o 20)) (o
  20))) (b (b (b (b (b (b m (b (b (b m (o 27)) (o 27)) (o 24))) (o 22)) (o 22)) (o 22)) (b (b (b (b (b
  (b m (o 29)) (o 24)) (o 24)) (o 22)) (o 21)) (o 20))) (o 22))) (b (b (b m (o 20)) (o 20)) (o 17)))
  (b (b (b m (o 20)) (o 17)) (o 16))) (o 14)) (o 14))) (b (b (b (b (b (b m (b (b (b (b (b (b m (b (b
  (b m (o 27)) (o 27)) (o 28))) (o 22)) (o 21)) (o 21)) (o 21)) (o 22))) (b (b (b m (o 20)) (o 20)) (o
  21))) (o 15)) (o 15)) (o 15)) (o 12)))) (b (b (b m (b (b (b m (b (b (b (b (b (b (b m (o 24)) (b (b
  (b (b (b (b (b m (o 30)) (b (b (b (b (b (b (b m (o 36)) (o 42)) (o 36)) (o 36)) (o 30)) (o 30)) (o
  30))) (o 30)) (o 30)) (o 24)) (o 24)) (o 24))) (o 24)) (o 24)) (b (b (b (b (b (b (b m (o 27)) (o
  24)) (o 24)) (o 24)) (o 30)) (o 20)) (o 19))) (o 17)) (o 16))) (o 14)) (o 13))) (b (b (b (b (b (b m
  (b (b (b (b (b (b m (b (b (b (b (b (b m (o 34)) (o 28)) (o 28)) (o 28)) (o 34)) (o 28))) (o 22)) (o
  22)) (o 22)) (b (b (b (b (b (b m (b (b (b (b (b (b m (o 36)) (o 30)) (o 30)) (o 28)) (o 28)) (o
  26))) (o 28)) (o 28)) (o 22)) (o 21)) (o 20))) (o 18))) (b (b (b m (o 20)) (o 18)) (o 18))) (b (b (b
  (b (b (b m (b (b (b (b (b (b m (b (b (b (b (b (b m (o 42)) (o 32)) (o 32)) (o 30)) (o 30)) (o 30)))
  (o 26)) (o 26)) (o 26)) (b (b (b (b (b (b m (o 30)) (o 30)) (o 32)) (o 26)) (o 25)) (o 24))) (o
  22))) (o 20)) (o 20)) (o 20)) (b (b (b (b (b (b m (b (b (b (b (b (b m (o 34)) (o 28)) (o 28)) (o
  26)) (o 26)) (o 24))) (o 22)) (o 22)) (o 20)) (o 19)) (o 18))) (o 16))) (b (b (b m (o 18)) (o 16))
  (o 15))) (o 13)) (o 13))) (o 10))) (b (b (b m (b (b (b m (o 16)) (o 13)) (o 12))) (o 10)) (o 9))) (b
  (b (b (b (b (b m (b (b (b m (b (b (b m (o 20)) (o 18)) (o 17))) (b (b (b (b (b (b m (b (b (b m (o
  26)) (o 28)) (o 22))) (o 20)) (o 20)) (o 20)) (o 17)) (o 17))) (o 14))) (b (b (b m (b (b (b m (o
  19)) (o 17)) (o 16))) (o 14)) (o 14))) (b (b (b (b (b (b m (b (b (b m (o 22)) (b (b (b (b (b (b m (b
  (b (b (b (b (b m (o 36)) (o 30)) (o 30)) (o 30)) (b (b (b (b (b (b m (o 34)) (o 32)) (o 32)) (o 30))
  (o 29)) (o 28))) (o 26))) (o 24)) (o 24)) (o 22)) (o 21)) (o 21))) (o 18))) (b (b (b m (b (b (b (b
  (b (b m (b (b (b m (o 30)) (o 27)) (o 26))) (b (b (b (b (b (b (b (b (b m (o 35)) (b (b (b (b (b (b
  (b (b (b m (o 43)) (b (b (b (b (b (b m (o 48)) (o 56)) (o 48)) (o 43)) (o 43)) (o 43))) (o 43)) (o
  43)) (o 48)) (o 43)) (o 35)) (o 35)) (o 35))) (o 35)) (o 35)) (b (b (b (b (b (b (b (b m (o 48)) (o
  40)) (o 35)) (o 35)) (o 35)) (o 48)) (o 31)) (o 30))) (o 35)) (b (b (b (b (b (b m (o 35)) (o 32)) (o
  31)) (o 31)) (o 29)) (o 28))) (o 26)) (o 26))) (o 23)) (o 23)) (o 21)) (o 20))) (o 18)) (o 18))) (b
  (b (b (b (b (b m (o 22)) (o 22)) (b (b (b (b (b (b m (o 26)) (o 26)) (o 30)) (o 22)) (o 22)) (o
  20))) (o 22)) (o 22)) (o 16))) (b (b (b m (o 18)) (o 16)) (o 15))) (b (b (b (b (b (b m (b (b (b (b
  (b (b m (o 26)) (o 24)) (o 24)) (o 24)) (o 26)) (o 20))) (o 18)) (o 18)) (o 18)) (o 15)) (o 14))) (o
  12))) (b (b (b m (o 14)) (o 12)) (o 11))) (o 9)) (o 8))) (o 6)))) (b (b (b (b m (b (b (b (b m (b (b
  (b (b m (b (b (b (b m (o 22)) (o 18)) (o 18)) (o 18))) (o 14)) (o 14)) (o 14))) (b (b (b (b (b m (b
  (b (b (b m (b (b (b (b m (b (b (b (b m (o 30)) (o 26)) (o 25)) (o 25))) (o 22)) (o 22)) (o 20))) (b
  (b (b (b (b m (o 25)) (o 25)) (b (b (b (b (b m (o 28)) (o 25)) (o 25)) (o 25)) (o 22))) (o 20)) (o
  20))) (o 17)) (o 17))) (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 28)) (o 25)) (o 24)) (o 24))) (o
  21)) (o 20)) (o 20))) (o 17)) (o 17)) (o 17))) (b (b (b (b (b m (o 20)) (o 20)) (b (b (b (b (b m (o
  23)) (o 20)) (o 20)) (o 20)) (o 17))) (b (b (b (b m (o 20)) (o 20)) (o 17)) (o 16))) (o 14))) (b (b
  (b (b m (b (b (b (b (b m (b (b (b (b m (o 28)) (o 24)) (o 23)) (o 22))) (b (b (b (b (b m (o 32)) (b
  (b (b (b (b m (o 32)) (o 40)) (o 27)) (o 26)) (o 26))) (o 23)) (o 22)) (o 22))) (o 19)) (o 19)) (o
  17))) (b (b (b (b (b (b m (o 22)) (o 22)) (o 22)) (b (b (b (b (b m (o 25)) (o 22)) (o 22)) (o 20))
  (o 19))) (o 17)) (o 17))) (o 14)) (o 13))) (b (b (b (b m (b (b (b (b m (o 22)) (o 18)) (o 17)) (o
  17))) (o 14)) (o 13)) (o 12)))) (b (b (b (b m (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 26)) (o
  24)) (o 24)) (o 22))) (o 20)) (o 20)) (o 18))) (o 16)) (o 16)) (o 14))) (b (b (b (b (b m (b (b (b (b
  (b m (o 24)) (o 24)) (b (b (b (b (b m (b (b (b (b (b m (o 32)) (o 29)) (o 29)) (o 27)) (o 26))) (o
  24)) (o 24)) (o 24)) (o 21))) (o 19)) (o 18))) (b (b (b (b m (b (b (b (b (b (b m (b (b (b (b m (o
  32)) (o 29)) (o 28)) (o 27))) (o 32)) (b (b (b (b (b (b m (o 32)) (o 32)) (o 40)) (o 27)) (o 27)) (o
  25))) (o 23)) (o 23)) (o 21))) (o 19)) (o 18)) (o 18))) (b (b (b (b (b m (b (b (b (b (b m (o 27)) (o
  24)) (o 24)) (o 22)) (o 21))) (b (b (b (b m (o 24)) (o 22)) (o 21)) (o 21))) (o 18)) (o 18)) (o
  16))) (o 14)) (o 14))) (b (b (b (b m (o 18)) (o 14)) (o 14)) (o 12))) (o 10))) (b (b (b (b m (b (b
  (b (b (b m (b (b (b (b m (o 24)) (o 20)) (o 19)) (o 19))) (b (b (b (b (b m (o 24)) (b (b (b (b (b m
  (o 28)) (o 24)) (o 23)) (o 23)) (o 23))) (o 19)) (o 19)) (o 19))) (o 15)) (o 14)) (o 14))) (b (b (b
  (b (b (b m (b (b (b (b m (b (b (b (b (b m (o 28)) (o 28)) (o 24)) (o 24)) (o 22))) (b (b (b (b (b (b
  m (o 28)) (o 28)) (b (b (b (b (b m (o 31)) (o 28)) (o 27)) (o 27)) (o 25))) (b (b (b (b (b (b m (o
  31)) (o 28)) (o 28)) (o 28)) (o 25)) (o 24))) (o 22)) (o 22))) (o 19)) (o 18))) (b (b (b (b m (b (b
  (b (b (b m (o 27)) (o 27)) (o 23)) (o 22)) (o 22))) (o 19)) (o 18)) (o 18))) (b (b (b (b (b m (o
  22)) (o 22)) (o 18)) (o 18)) (o 16))) (o 14)) (o 14)) (o 14))) (o 10)) (o 9)))) (b (b (b (b m (b (b
  (b (b m (b (b (b (b m (o 20)) (o 20)) (o 16)) (o 16))) (b (b (b (b m (b (b (b (b m (o 23)) (o 20))
  (o 19)) (o 19))) (o 16)) (o 16)) (o 16))) (o 12)) (o 12))) (b (b (b (b m (b (b (b (b m (b (b (b (b m
  (b (b (b (b m (o 26)) (o 26)) (o 23)) (o 22))) (o 26)) (o 19)) (o 18))) (b (b (b (b m (o 22)) (o
  19)) (o 18)) (o 18))) (o 15)) (o 15))) (o 12)) (o 12)) (o 12))) (b (b (b (b (b m (b (b (b (b m (b (b
  (b (b (b m (b (b (b (b (b m (o 30)) (b (b (b (b (b m (o 34)) (o 30)) (o 30)) (o 28)) (o 28))) (o
  25)) (o 25)) (o 23))) (b (b (b (b (b (b (b m (o 34)) (b (b (b (b m (o 34)) (o 30)) (o 29)) (o 29)))
  (o 34)) (b (b (b (b (b (b (b m (o 34)) (o 34)) (o 38)) (o 42)) (o 34)) (o 27)) (o 26))) (b (b (b (b
  m (o 30)) (o 27)) (o 26)) (o 25))) (o 23)) (o 23))) (b (b (b (b m (o 26)) (o 23)) (o 23)) (o 21)))
  (o 19)) (o 19))) (o 16)) (o 16)) (o 14))) (b (b (b (b (b m (b (b (b (b m (b (b (b (b (b m (o 29)) (b
  (b (b (b (b m (o 33)) (o 29)) (o 29)) (o 27)) (o 27))) (o 24)) (o 23)) (o 23))) (o 20)) (o 20)) (o
  18))) (b (b (b (b (b m (o 24)) (b (b (b (b (b m (o 28)) (o 24)) (o 24)) (o 22)) (o 22))) (b (b (b (b
  m (o 24)) (o 22)) (o 22)) (o 20))) (o 18)) (o 18))) (b (b (b (b m (b (b (b (b (b (b (b m (o 27)) (o
  27)) (o 27)) (b (b (b (b (b m (o 31)) (o 27)) (o 27)) (o 25)) (o 24))) (b (b (b (b m (o 27)) (o 25))
  (o 24)) (o 23))) (o 21)) (o 20))) (o 18)) (o 18)) (o 16))) (o 14)) (o 14))) (b (b (b (b m (b (b (b
  (b (b m (b (b (b (b m (o 26)) (o 23)) (o 22)) (o 21))) (b (b (b (b (b m (o 30)) (b (b (b (b (b m (o
  30)) (o 30)) (o 26)) (o 25)) (o 25))) (o 22)) (o 21)) (o 21))) (b (b (b (b (b (b (b m (o 26)) (o
  26)) (o 26)) (b (b (b (b (b m (o 30)) (o 26)) (o 26)) (o 24)) (o 23))) (o 21)) (o 21)) (o 19))) (o
  17)) (o 16))) (o 14)) (o 14)) (o 12))) (b (b (b (b (b m (o 16)) (o 16)) (o 16)) (o 12)) (o 11))) (o
  9))) (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 22)) (o 18)) (o 17)) (o 17))) (o 14)) (o 13)) (o
  12))) (b (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 25)) (o 22)) (o 21)) (o 20))) (b (b (b (b (b m
  (o 25)) (o 25)) (o 21)) (o 20)) (o 20))) (o 17)) (o 16))) (b (b (b (b m (o 20)) (o 17)) (o 16)) (o
  16))) (o 13)) (o 12)) (o 12))) (o 9)) (o 8)))) (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 18)) (o
  18)) (o 18)) (o 14))) (b (b (b (b m (b (b (b (b m (o 21)) (o 21)) (o 18)) (o 17))) (b (b (b (b m (o
  24)) (o 18)) (o 17)) (o 17))) (o 14)) (o 14))) (b (b (b (b m (b (b (b (b m (o 20)) (o 18)) (o 18))
  (o 16))) (o 14)) (o 14)) (o 12))) (o 10))) (b (b (b (b m (b (b (b (b (b (b m (b (b (b (b m (b (b (b
  (b (b (b m (o 30)) (o 30)) (b (b (b (b (b (b m (o 34)) (o 34)) (o 30)) (o 30)) (o 30)) (o 27))) (o
  30)) (o 24)) (o 23))) (b (b (b (b m (o 26)) (o 24)) (o 23)) (o 23))) (o 20)) (o 20))) (b (b (b (b m
  (b (b (b (b (b (b m (o 29)) (o 29)) (b (b (b (b (b (b m (o 33)) (o 33)) (o 29)) (o 29)) (o 29)) (o
  26))) (o 24)) (o 24)) (o 22))) (o 20)) (o 20)) (o 20))) (b (b (b (b (b (b m (o 24)) (o 24)) (b (b (b
  (b (b (b m (o 28)) (o 28)) (o 24)) (o 24)) (o 24)) (o 21))) (o 24)) (b (b (b (b m (o 24)) (o 21)) (o
  20)) (o 19))) (o 17))) (b (b (b (b m (o 20)) (o 20)) (o 17)) (o 16))) (b (b (b (b m (b (b (b (b (b
  (b (b m (o 26)) (o 26)) (o 26)) (b (b (b (b (b (b (b m (o 30)) (o 30)) (o 30)) (o 26)) (o 26)) (o
  24)) (o 23))) (o 26)) (o 20)) (o 19))) (o 17)) (o 16)) (o 15))) (o 13))) (b (b (b (b m (o 16)) (o
  16)) (o 13)) (o 13))) (o 10)) (o 10))) (b (b (b (b m (b (b (b (b m (b (b (b (b m (o 22)) (o 18)) (o
  18)) (o 16))) (o 14)) (o 14)) (o 12))) (o 10)) (o 10)) (o 8))) (o 6))) (o 4))))))

private theorem cert_ok : certValid 0 [] cert = true := by decide

private theorem sumRep_ge_of_list (B : Set ℕ) (S : List ℕ) (s : ℕ)
    (hsub : ∀ x ∈ S, x ∈ B) (hnodup : S.Nodup) :
    (S.filter fun a => decide (a ≤ s) && S.contains (s - a)).length ≤ sumRep B s := by
  classical
  let L := S.filter fun a => decide (a ≤ s) && S.contains (s - a)
  have hLnodup : L.Nodup := hnodup.filter _
  rw [sumRep_def]
  have hcard : L.length = (L.toFinset.image fun a => (a, s - a)).card := by
    rw [card_image_of_injOn (fun a _ b _ h => congrArg Prod.fst h), List.toFinset_card_of_nodup hLnodup]
  rw [hcard]
  apply card_le_card
  intro p hp
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
  have hmem := List.mem_filter.mp (List.mem_toFinset.mp ha)
  have haS : a ∈ S := hmem.1
  have hcond : (decide (a ≤ s) && S.contains (s - a)) = true := hmem.2
  rw [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem, decide_eq_true_eq] at hcond
  exact mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
    hsub a haS, hsub (s - a) hcond.2⟩

private theorem cert_sound (B : Set ℕ)
    (hcov : ∀ n ≤ 56, ∃ a ∈ B, ∃ b ∈ B, a + b = n)
    (hcap : ∀ n ≤ 56, sumRep B n ≤ 4) :
    ∀ (t : Cert) (n : ℕ) (S : List ℕ),
      (∀ x ∈ S, x ∈ B ∧ x < n) →
      (∀ x < n, x ∈ B → x ∈ S) →
      S.Nodup →
      certValid n S t = true → False
  | .m, n, S, _, hall, _, hok => by
      simp only [certValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hok
      obtain ⟨⟨hn1, hn56⟩, hmiss⟩ := hok
      obtain ⟨a, ha, b, hb, hab⟩ := hcov (n - 1) hn56
      have haS : a ∈ S := hall a (by omega) ha
      have hbS : n - 1 - a ∈ S := by
        have : n - 1 - a = b := by omega
        rw [this]
        exact hall b (by omega) hb
      exact hmiss a haS hbS
  | .o s, n, S, hsub, _, hnodup, hok => by
      simp only [certValid, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hge := sumRep_ge_of_list B S s (fun x hx => (hsub x hx).1) hnodup
      have hle := hcap s hok.1
      omega
  | .b t0 t1, n, S, hsub, hall, hnodup, hok => by
      simp only [certValid, Bool.and_eq_true] at hok
      by_cases hn : n ∈ B
      · refine cert_sound B hcov hcap t1 (n + 1) (n :: S) ?_ ?_ ?_ hok.2
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxS
          · exact ⟨hn, by omega⟩
          · exact ⟨(hsub x hxS).1, by have := (hsub x hxS).2; omega⟩
        · intro x hx hxB
          by_cases hxn : x = n
          · exact hxn ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hall x (by omega) hxB)
        · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnodup⟩
          have := (hsub n hmem).2
          omega
      · refine cert_sound B hcov hcap t0 (n + 1) S ?_ ?_ hnodup hok.1
        · intro x hx
          exact ⟨(hsub x hx).1, by have := (hsub x hx).2; omega⟩
        · intro x hx hxB
          have hxn : x ≠ n := fun h => hn (h ▸ hxB)
          exact hall x (by omega) hxB

theorem exists_rep_ge_five (B : Set ℕ)
    (hcov : ∀ n ≤ 56, ∃ a ∈ B, ∃ b ∈ B, a + b = n) :
    ∃ n ≤ 56, 5 ≤ sumRep B n := by
  by_contra h
  push Not at h
  have hcap : ∀ n ≤ 56, sumRep B n ≤ 4 := fun n hn => by have := h n hn; omega
  exact cert_sound B hcov hcap cert 0 []
    (fun _ hx => (List.not_mem_nil hx).elim)
    (fun _ hx _ => (Nat.not_lt_zero _ hx).elim)
    List.nodup_nil cert_ok

private theorem sumRep_eq_card_pair (A : Set ℕ) (n : ℕ) :
    sumRep A n =
      ((range (n + 1)).filter (fun a => a ∈ A ∧ n - a ∈ A)).card := by
  classical
  rw [sumRep_def]
  apply card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hanti, ha, hb⟩ := mem_filter.mp hp
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ha, by rwa [show n - p.1 = p.2 by omega]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp₁).1
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hp₂).1
    exact Prod.ext heq (by omega)
  · intro a ha
    obtain ⟨har, haA, hsubA⟩ := mem_filter.mp ha
    have hale : a ≤ n := by have := mem_range.mp har; omega
    exact ⟨(a, n - a), mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega),
      haA, hsubA⟩, rfl⟩

private theorem mul_add_mod_lt {m u a : ℕ} (ha : a < m) : (u * m + a) % m = a := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

private theorem mul_add_div_lt {m u a : ℕ} (hm : 0 < m) (ha : a < m) : (u * m + a) / m = u := by
  rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]

private theorem div_mul_add_mod (x m : ℕ) : (x / m) * m + x % m = x := by
  rw [mul_comm]; exact Nat.div_add_mod x m

theorem sumRep_conv (m : ℕ) (F : Finset ℕ) (B : Set ℕ)
    (hm : 0 < m) (hF : F ⊆ range m) (q r : ℕ) (hr : r < m) :
    sumRep {x : ℕ | x % m ∈ F ∧ x / m ∈ B} (q * m + r) =
      (sumRep (F : Set ℕ) r * sumRep B q +
        if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)) := by
  classical
  let T : Set ℕ := {x : ℕ | x % m ∈ F ∧ x / m ∈ B}
  let S0 := (F.filter fun a => a ≤ r ∧ r - a ∈ F) ×ˢ
            ((range (q + 1)).filter fun u => u ∈ B ∧ q - u ∈ B)
  let S1 := if q = 0 then (∅ : Finset (ℕ × ℕ)) else
            (F.filter fun a => r < a ∧ r + m - a ∈ F) ×ˢ
            ((range q).filter fun u => u ∈ B ∧ q - 1 - u ∈ B)
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.2 * m + p.1, (q * m + r) - (p.2 * m + p.1))
  let U0 := S0.image f
  let U1 := S1.image f
  have hdisj : Disjoint U0 U1 := by
    rw [disjoint_left]
    intro p hp0 hp1
    obtain ⟨⟨a0, u0⟩, h0, rfl⟩ := mem_image.mp hp0
    obtain ⟨⟨a1, u1⟩, h1, heq⟩ := mem_image.mp hp1
    by_cases hq : q = 0
    · simp [S1, hq] at h1
    · simp only [S1, hq, ite_false, mem_product, mem_filter] at h1
      simp only [S0, mem_product, mem_filter] at h0
      have ha0 : a0 < m := mem_range.mp (hF h0.1.1)
      have ha1 : a1 < m := mem_range.mp (hF h1.1.1)
      have hfst : u1 * m + a1 = u0 * m + a0 := congrArg Prod.fst heq
      have hmod : a1 = a0 := by
        have := congrArg (· % m) hfst
        rwa [mul_add_mod_lt ha1, mul_add_mod_lt ha0] at this
      omega
  have hcard0 : U0.card = sumRep (F : Set ℕ) r * sumRep B q := by
    have hinj : Set.InjOn f (S0 : Set (ℕ × ℕ)) := by
      rintro ⟨a1, u1⟩ h1 ⟨a2, u2⟩ h2 heq
      have ha1 : a1 < m := mem_range.mp (hF (mem_filter.mp (mem_product.mp h1).1).1)
      have ha2 : a2 < m := mem_range.mp (hF (mem_filter.mp (mem_product.mp h2).1).1)
      have hfst : u1 * m + a1 = u2 * m + a2 := congrArg Prod.fst heq
      have hmod : a1 = a2 := by
        have := congrArg (· % m) hfst
        rwa [mul_add_mod_lt ha1, mul_add_mod_lt ha2] at this
      have hdiv : u1 = u2 := by
        have := congrArg (· / m) hfst
        rwa [mul_add_div_lt hm ha1, mul_add_div_lt hm ha2] at this
      exact Prod.ext hmod hdiv
    rw [card_image_of_injOn hinj, card_product, sumRep_eq_card_pair B q, sumRep_eq_card_pair (F : Set ℕ) r]
    congr 1
    congr 1
    ext a
    simp only [mem_filter, mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨haF, hle, hsub⟩
      exact ⟨by omega, haF, hsub⟩
    · rintro ⟨hlt, haF, hsub⟩
      exact ⟨haF, by omega, hsub⟩
  have hcard1 : U1.card = if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1) := by
    by_cases hq : q = 0
    · simp [U1, S1, hq]
    · simp only [hq, ite_false]
      have hinj : Set.InjOn f (S1 : Set (ℕ × ℕ)) := by
        rintro ⟨a1, u1⟩ h1 ⟨a2, u2⟩ h2 heq
        simp only [S1, hq, ite_false, mem_coe, mem_product, mem_filter] at h1 h2
        have ha1 : a1 < m := mem_range.mp (hF h1.1.1)
        have ha2 : a2 < m := mem_range.mp (hF h2.1.1)
        have hfst : u1 * m + a1 = u2 * m + a2 := congrArg Prod.fst heq
        have hmod : a1 = a2 := by
          have := congrArg (· % m) hfst
          rwa [mul_add_mod_lt ha1, mul_add_mod_lt ha2] at this
        have hdiv : u1 = u2 := by
          have := congrArg (· / m) hfst
          rwa [mul_add_div_lt hm ha1, mul_add_div_lt hm ha2] at this
        exact Prod.ext hmod hdiv
      rw [card_image_of_injOn hinj, show S1 = (F.filter fun a => r < a ∧ r + m - a ∈ F) ×ˢ
        ((range q).filter fun u => u ∈ B ∧ q - 1 - u ∈ B) by simp [S1, hq]]
      rw [card_product]
      congr 1
      · rw [sumRep_eq_card_pair (F : Set ℕ) (r + m)]
        congr 1
        ext a
        simp only [mem_filter, mem_range, SetLike.mem_coe]
        constructor
        · rintro ⟨haF, hlt, hsub⟩
          have ham : a < m := mem_range.mp (hF haF)
          exact ⟨by omega, haF, hsub⟩
        · rintro ⟨_, haF, hsub⟩
          have ham : a < m := mem_range.mp (hF haF)
          have hsubm : r + m - a < m := mem_range.mp (hF hsub)
          exact ⟨haF, by omega, hsub⟩
      · rw [sumRep_eq_card_pair B (q - 1), show q - 1 + 1 = q by omega]
  have heq_set : ((Finset.HasAntidiagonal.antidiagonal (q * m + r)).filter fun p => p.1 ∈ T ∧ p.2 ∈ T) =
      U0 ∪ U1 := by
    ext ⟨x, y⟩
    simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, mem_union]
    constructor
    · rintro ⟨hsum, ⟨hxF, hxB⟩, ⟨hyF, hyB⟩⟩
      let a := x % m
      let u := x / m
      let b := y % m
      let v := y / m
      have ham : a < m := Nat.mod_lt x hm
      have hbm : b < m := Nat.mod_lt y hm
      have hx_eq : u * m + a = x := div_mul_add_mod x m
      have hy_eq : v * m + b = y := div_mul_add_mod y m
      have hcomb : (u + v) * m + (a + b) = q * m + r := by
        rw [add_mul]; omega
      by_cases har : a ≤ r
      · left
        have hlt_ab : a + b < m := by
          by_contra hge
          have hsub_ab : a + b - m < m := by omega
          have heq' : (u + v + 1) * m + (a + b - m) = q * m + r := by
            rw [add_mul, one_mul]; omega
          have hmod' := congrArg (· % m) heq'
          rw [mul_add_mod_lt hsub_ab, mul_add_mod_lt hr] at hmod'
          omega
        have hab_eq : a + b = r := by
          have := congrArg (· % m) hcomb
          rwa [mul_add_mod_lt hlt_ab, mul_add_mod_lt hr] at this
        have huv_eq : u + v = q := by
          have := congrArg (· / m) hcomb
          rwa [mul_add_div_lt hm hlt_ab, mul_add_div_lt hm hr] at this
        have hb_eq : b = r - a := by omega
        have hv_eq : v = q - u := (Nat.eq_sub_of_add_eq' huv_eq)
        have hy_sub : y = q * m + r - (u * m + a) := by omega
        refine mem_image.mpr ⟨(a, u), ?_, Prod.ext hx_eq hy_sub.symm⟩
        exact mem_product.mpr ⟨mem_filter.mpr ⟨hxF, har, hb_eq ▸ hyF⟩,
          mem_filter.mpr ⟨mem_range.mpr (by omega), hxB, hv_eq ▸ hyB⟩⟩
      · right
        have hgt_ab : m ≤ a + b := by
          by_contra hlt
          have hlt' : a + b < m := by omega
          have := congrArg (· % m) hcomb
          rw [mul_add_mod_lt hlt', mul_add_mod_lt hr] at this
          omega
        have hsub_ab : a + b - m < m := by omega
        have heq' : (u + v + 1) * m + (a + b - m) = q * m + r := by
          rw [add_mul, one_mul]; omega
        have hab_eq : a + b - m = r := by
          have := congrArg (· % m) heq'
          rwa [mul_add_mod_lt hsub_ab, mul_add_mod_lt hr] at this
        have huv_eq : u + v + 1 = q := by
          have := congrArg (· / m) heq'
          rwa [mul_add_div_lt hm hsub_ab, mul_add_div_lt hm hr] at this
        have hq_ne : q ≠ 0 := by rw [← huv_eq]; exact Nat.succ_ne_zero _
        have hb_eq : b = r + m - a := by omega
        have hv_eq : v = q - 1 - u := Nat.eq_sub_of_add_eq' (Nat.eq_sub_of_add_eq huv_eq)
        refine mem_image.mpr ⟨(a, u), ?_, Prod.ext hx_eq (by dsimp [f]; omega)⟩
        simp only [S1, hq_ne, ite_false, mem_product, mem_filter, mem_range]
        exact ⟨⟨hxF, by omega, hb_eq ▸ hyF⟩, ⟨by omega, hxB, hv_eq ▸ hyB⟩⟩
    · rintro (h0 | h1)
      · obtain ⟨⟨a, u⟩, hau, heq⟩ := mem_image.mp h0
        simp only [S0, mem_product, mem_filter, mem_range] at hau
        obtain ⟨⟨haF, hle, hsubF⟩, ⟨hu, huB, hsubB⟩⟩ := hau
        have ham : a < m := mem_range.mp (hF haF)
        have hxf : x = u * m + a := (congrArg Prod.fst heq).symm
        have hyf : y = (q * m + r) - (u * m + a) := (congrArg Prod.snd heq).symm
        have hsplit_q : q * m = (q - u) * m + u * m := by
          rw [← add_mul, show q - u + u = q by omega]
        have hsum_le : u * m + a ≤ q * m + r := by omega
        have hyeq : y = (q - u) * m + (r - a) := by omega
        refine ⟨by omega, ?_, ?_⟩
        · rw [hxf]
          exact ⟨by rwa [mul_add_mod_lt ham], by rwa [mul_add_div_lt hm ham]⟩
        · rw [hyeq]
          exact ⟨by rwa [mul_add_mod_lt (by omega : r - a < m)],
                 by rwa [mul_add_div_lt hm (by omega : r - a < m)]⟩
      · obtain ⟨⟨a, u⟩, hau, heq⟩ := mem_image.mp h1
        by_cases hq : q = 0
        · simp [S1, hq] at hau
        · simp only [S1, hq, ite_false, mem_product, mem_filter, mem_range] at hau
          obtain ⟨⟨haF, hlt, hsubF⟩, ⟨hu, huB, hsubB⟩⟩ := hau
          have ham : a < m := mem_range.mp (hF haF)
          have hxf : x = u * m + a := (congrArg Prod.fst heq).symm
          have hyf : y = (q * m + r) - (u * m + a) := (congrArg Prod.snd heq).symm
          have hsplit_q : q * m = (q - 1 - u) * m + u * m + m := by
            have : q = (q - 1 - u) + u + 1 := by omega
            calc q * m = ((q - 1 - u) + u + 1) * m := by rw [← this]
              _ = (q - 1 - u) * m + u * m + m := by rw [add_mul, add_mul, one_mul]
          have hsum_le : u * m + a ≤ q * m + r := by omega
          have hyeq : y = (q - 1 - u) * m + (r + m - a) := by omega
          refine ⟨by omega, ?_, ?_⟩
          · rw [hxf]
            exact ⟨by rwa [mul_add_mod_lt ham], by rwa [mul_add_div_lt hm ham]⟩
          · rw [hyeq]
            exact ⟨by rwa [mul_add_mod_lt (by omega : r + m - a < m)],
                   by rwa [mul_add_div_lt hm (by omega : r + m - a < m)]⟩
  rw [sumRep_def, ← hcard0, ← hcard1, ← card_union_of_disjoint hdisj]
  congr 1
  exact (by ext p; simp [T] : _ = _).trans heq_set

theorem sum_sumRep_eq_sq (F : Finset ℕ) (m : ℕ) (hF : F ⊆ range m) :
    ∑ s ∈ range (2 * m - 1), sumRep (F : Set ℕ) s = F.card ^ 2 := by
  classical
  have h1 : ∀ s, sumRep (F : Set ℕ) s = ((F ×ˢ F).filter fun p => p.1 + p.2 = s).card := by
    intro s
    rw [sumRep_def]
    congr 1
    ext p
    simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, mem_product, SetLike.mem_coe]
    tauto
  simp_rw [h1]
  rw [← card_biUnion]
  · have : (range (2 * m - 1)).biUnion (fun s => (F ×ˢ F).filter fun p => p.1 + p.2 = s) = F ×ˢ F := by
      ext p
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp
        have ha : p.1 < m := mem_range.mp (hF (mem_product.mp hp).1)
        have hb : p.2 < m := mem_range.mp (hF (mem_product.mp hp).2)
        exact ⟨p.1 + p.2, by omega, hp, rfl⟩
    rw [this, card_product, sq]
  · intro s1 _ s2 _ hne
    dsimp [Function.onFun]
    rw [disjoint_left]
    intro p hp1 hp2
    exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)

theorem sumRep_pos_of_exists (A : Set ℕ) (n : ℕ) (h : ∃ a ∈ A, ∃ b ∈ A, a + b = n) :
    1 ≤ sumRep A n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := h
  rw [sumRep_def]
  exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hab, ha, hb⟩⟩

theorem sumRep_zero_of_mem_zero (A : Set ℕ) (h0 : 0 ∈ A) : sumRep A 0 = 1 := by
  classical
  rw [sumRep_def]
  have : ((Finset.HasAntidiagonal.antidiagonal 0).filter fun p => p.1 ∈ A ∧ p.2 ∈ A) = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _, _⟩; omega
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, h0, h0⟩
  rw [this, card_singleton]

theorem sumRep_eq_zero_of_gt (F : Finset ℕ) (m s : ℕ) (hF : F ⊆ range m) (hs : 2 * m - 1 ≤ s) :
    sumRep (F : Set ℕ) s = 0 := by
  classical
  rw [sumRep_def, card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hmem
  have hmem' : (a, b) ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun p => p.1 ∈ (F : Set ℕ) ∧ p.2 ∈ (F : Set ℕ)) := by convert hmem
  obtain ⟨hanti, ha, hb⟩ := mem_filter.mp hmem'
  have hsum : a + b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
  have ha' : a < m := mem_range.mp (hF ha)
  have hb' : b < m := mem_range.mp (hF hb)
  omega


end OMA.Erdos28ConvHelp

namespace OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1

open Finset AdditiveCombinatorics OMA.Erdos28ConvHelp
open scoped Classical

/-- Carry-missing branch: after normalizing to a cap-5 carry convolution with
`m > 56`, `G ≥ 25`, `0, 1 ∈ F`, `0, 1 ∈ B`, and `B` an exact additive basis of `ℕ`,
some carry sum `r + m` (`r < m - 1`) has no representation in `F`. -/
def H1 : Prop := ∀ G : ℕ, 25 ≤ G → ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    56 < m → F ⊆ range m → 0 ∈ F → 1 ∈ F → 0 ∈ B → 1 ∈ B →
    (∀ r < m, 1 ≤ sumRep (F : Set ℕ) r) →
    (∀ q, 1 ≤ sumRep B q) →
    (∀ s, 5 * sumRep (F : Set ℕ) s ≤ G) →
    (∀ q, 5 * sumRep B q ≤ G) →
    m ≤ F.card ^ 2 →
    5 * F.card ^ 2 ≤ (2 * m - 1) * G →
    (∃ q ≤ 56, 5 ≤ sumRep B q) →
    (∃ r ≤ 56, 5 ≤ sumRep (F : Set ℕ) r) →
    (∀ q r, r < m →
      let c := sumRep (F : Set ℕ) r * sumRep B q +
        if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)
      1 ≤ c ∧ c ≤ G) →
    (∃ r < m - 1, sumRep (F : Set ℕ) (r + m) = 0) →
    F.card ≤ C

/-- Carry-covering branch: the same normalized cap-5 carry convolution where
`F + F` covers all of `{0, …, 2 * m - 2}`, giving `2 * m - 1 ≤ F.card ^ 2`. -/
def H2 : Prop := ∀ G : ℕ, 25 ≤ G → ∃ C : ℕ, ∀ (m : ℕ) (F : Finset ℕ) (B : Set ℕ),
    56 < m → F ⊆ range m → 0 ∈ F → 1 ∈ F → 0 ∈ B → 1 ∈ B →
    (∀ r < m, 1 ≤ sumRep (F : Set ℕ) r) →
    (∀ q, 1 ≤ sumRep B q) →
    (∀ s, 5 * sumRep (F : Set ℕ) s ≤ G) →
    (∀ q, 5 * sumRep B q ≤ G) →
    m ≤ F.card ^ 2 →
    5 * F.card ^ 2 ≤ (2 * m - 1) * G →
    (∃ q ≤ 56, 5 ≤ sumRep B q) →
    (∃ r ≤ 56, 5 ≤ sumRep (F : Set ℕ) r) →
    (∀ q r, r < m →
      let c := sumRep (F : Set ℕ) r * sumRep B q +
        if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)
      1 ≤ c ∧ c ≤ G) →
    (∀ s ≤ 2 * m - 2, 1 ≤ sumRep (F : Set ℕ) s) →
    2 * m - 1 ≤ F.card ^ 2 →
    F.card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1.H2 := by
  classical
  intro hmiss hfull G
  by_cases hG : 25 ≤ G
  · obtain ⟨C1, hC1⟩ := hmiss G hG
    obtain ⟨C2, hC2⟩ := hfull G hG
    refine ⟨max 56 (max C1 C2), ?_⟩
    intro m F B hm hF
    dsimp only
    intro cov cap
    by_cases hm56 : m ≤ 56
    · have : F.card ≤ m := by simpa using card_le_card hF
      exact this.trans (hm56.trans (le_max_left ..))
    have hm_gt : 56 < m := by omega
    let T : Set ℕ := {x : ℕ | x % m ∈ F ∧ x / m ∈ B}
    have hconv : ∀ q r, r < m → 1 ≤ (sumRep (F : Set ℕ) r * sumRep B q + if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)) ∧ (sumRep (F : Set ℕ) r * sumRep B q + if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)) ≤ G := by
      intro q r hr
      rw [← sumRep_conv m F B hm hF q r hr]
      exact ⟨sumRep_pos_of_exists T (q * m + r) (cov (q * m + r)), cap (q * m + r)⟩
    have h0T : 0 ∈ T := by
      obtain ⟨a, ha, b, hb, hab⟩ := cov 0
      have ha0 : a = 0 := by omega
      exact ha0 ▸ ha
    have h0F : 0 ∈ F := by simpa [T] using h0T.1
    have h0B : 0 ∈ B := by simpa [T] using h0T.2
    have h1T : 1 ∈ T := by
      obtain ⟨a, ha, b, hb, hab⟩ := cov 1
      rcases (show a = 1 ∨ b = 1 by omega) with rfl | rfl <;> assumption
    have h1F : 1 ∈ F := by
      have := h1T.1
      rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at this
    have h1B : 1 ∈ B := by
      have hm1 : 1 ≤ (sumRep (F : Set ℕ) (m - 1) * sumRep B 1 + if (1 : ℕ) = 0 then 0 else sumRep (F : Set ℕ) (m - 1 + m) * sumRep B (1 - 1)) := (hconv 1 (m - 1) (by omega)).1
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false,
        sumRep_eq_zero_of_gt F m (m - 1 + m) hF (by omega), zero_mul, add_zero] at hm1
      have hB1 : 0 < sumRep B 1 := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hm1; omega
      rw [sumRep_def, card_pos] at hB1
      obtain ⟨⟨x, y⟩, hxy⟩ := hB1
      obtain ⟨hanti, hx, hy⟩ := mem_filter.mp hxy
      have hsum : x + y = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hanti
      rcases (show x = 1 ∨ y = 1 by omega) with rfl | rfl <;> assumption
    have hFr : ∀ r < m, 1 ≤ sumRep (F : Set ℕ) r := by
      intro r hr
      have h0 := (hconv 0 r hr).1
      rw [sumRep_zero_of_mem_zero B h0B, if_pos rfl, mul_one, add_zero] at h0
      exact h0
    have hBq : ∀ q, 1 ≤ sumRep B q := by
      intro q
      have htop := (hconv q (m - 1) (by omega)).1
      have hzero : sumRep (F : Set ℕ) (m - 1 + m) = 0 :=
        sumRep_eq_zero_of_gt F m (m - 1 + m) hF (by omega)
      simp only [hzero, zero_mul, ite_self, add_zero] at htop
      exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at htop; omega
    have hcovB : ∀ n ≤ 56, ∃ a ∈ B, ∃ b ∈ B, a + b = n := by
      intro n _
      have : 0 < sumRep B n := hBq n
      rw [sumRep_def, card_pos] at this
      obtain ⟨⟨a, b⟩, hab⟩ := this
      obtain ⟨hanti, ha, hb⟩ := mem_filter.mp hab
      exact ⟨a, ha, b, hb, Finset.HasAntidiagonal.mem_antidiagonal.mp hanti⟩
    have hcovF : ∀ n ≤ 56, ∃ a ∈ (F : Set ℕ), ∃ b ∈ (F : Set ℕ), a + b = n := by
      intro n hn
      have hpos : 0 < sumRep (F : Set ℕ) n := hFr n (by omega)
      rw [sumRep_def, card_pos] at hpos
      obtain ⟨⟨a, b⟩, hab⟩ := hpos
      have hab' : (a, b) ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ (F : Set ℕ) ∧ p.2 ∈ (F : Set ℕ)) := by convert hab
      obtain ⟨hanti, ha, hb⟩ := mem_filter.mp hab'
      exact ⟨a, ha, b, hb, Finset.HasAntidiagonal.mem_antidiagonal.mp hanti⟩
    obtain ⟨q0, hq0_le, hq0⟩ := exists_rep_ge_five B hcovB
    obtain ⟨r0, hr0_le, hr0⟩ := exists_rep_ge_five (F : Set ℕ) hcovF
    have hFcap : ∀ s, 5 * sumRep (F : Set ℕ) s ≤ G := by
      intro s
      by_cases hsm : s < m
      · have hle := (hconv q0 s hsm).2
        have hmul : 5 * sumRep (F : Set ℕ) s ≤ sumRep (F : Set ℕ) s * sumRep B q0 := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ hq0
        omega
      · by_cases hs2 : s < 2 * m
        · have hle := (hconv (q0 + 1) (s - m) (by omega)).2
          simp only [show q0 + 1 ≠ 0 by omega, ite_false, Nat.add_sub_cancel,
            show s - m + m = s by omega] at hle
          have hmul : 5 * sumRep (F : Set ℕ) s ≤ sumRep (F : Set ℕ) s * sumRep B q0 := by
            rw [mul_comm]
            exact Nat.mul_le_mul_left _ hq0
          omega
        · rw [sumRep_eq_zero_of_gt F m s hF (by omega), mul_zero]
          omega
    have hBcap : ∀ q, 5 * sumRep B q ≤ G := by
      intro q
      have hle := (hconv q r0 (by omega)).2
      have hmul : 5 * sumRep B q ≤ sumRep (F : Set ℕ) r0 * sumRep B q :=
        Nat.mul_le_mul_right _ hr0
      omega
    have hsum_sq : ∑ s ∈ range (2 * m - 1), sumRep (F : Set ℕ) s = F.card ^ 2 :=
      sum_sumRep_eq_sq F m hF
    have hm_le_sq : m ≤ F.card ^ 2 := by
      rw [← hsum_sq]
      calc m = ∑ _s ∈ range m, 1 := by simp
        _ ≤ ∑ s ∈ range m, sumRep (F : Set ℕ) s := sum_le_sum fun s hs => hFr s (mem_range.mp hs)
        _ ≤ ∑ s ∈ range (2 * m - 1), sumRep (F : Set ℕ) s :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    have hsq_le : 5 * F.card ^ 2 ≤ (2 * m - 1) * G := by
      rw [← hsum_sq, Finset.mul_sum]
      calc ∑ s ∈ range (2 * m - 1), 5 * sumRep (F : Set ℕ) s
          ≤ ∑ _s ∈ range (2 * m - 1), G := sum_le_sum fun s _ => hFcap s
        _ = (2 * m - 1) * G := by simp

    by_cases hgap : ∃ r < m - 1, sumRep (F : Set ℕ) (r + m) = 0
    · exact (hC1 m F B hm_gt hF h0F h1F h0B h1B hFr hBq hFcap hBcap hm_le_sq hsq_le ⟨q0, hq0_le, hq0⟩ ⟨r0, hr0_le, hr0⟩ hconv hgap).trans ((le_max_left ..).trans (le_max_right ..))
    · push Not at hgap
      have hall2 : ∀ s ≤ 2 * m - 2, 1 ≤ sumRep (F : Set ℕ) s := by
        intro s hs
        by_cases hsm : s < m
        · exact hFr s hsm
        · have hne := hgap (s - m) (by omega)
          rw [show s - m + m = s by omega] at hne
          omega
      have h2m_le : 2 * m - 1 ≤ F.card ^ 2 := by
        rw [← hsum_sq]
        calc 2 * m - 1 = ∑ _s ∈ range (2 * m - 1), 1 := by simp
          _ ≤ ∑ s ∈ range (2 * m - 1), sumRep (F : Set ℕ) s :=
            sum_le_sum fun s hs => hall2 s (by have := mem_range.mp hs; omega)
      exact (hC2 m F B hm_gt hF h0F h1F h0B h1B hFr hBq hFcap hBcap hm_le_sq hsq_le ⟨q0, hq0_le, hq0⟩ ⟨r0, hr0_le, hr0⟩ hconv hall2 h2m_le).trans ((le_max_right ..).trans (le_max_right ..))
  · -- G < 25 forces m ≤ 56, hence F.card ≤ 56
    refine ⟨56, ?_⟩
    intro m F B hm hF
    dsimp only
    intro cov cap
    by_contra hbig
    have hFgt : 56 < F.card := by omega
    have hm_le_F : F.card ≤ m := by simpa using card_le_card hF
    have hm_gt : 56 < m := by omega
    let T : Set ℕ := {x : ℕ | x % m ∈ F ∧ x / m ∈ B}
    have hconv : ∀ q r, r < m → 1 ≤ (sumRep (F : Set ℕ) r * sumRep B q + if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)) ∧ (sumRep (F : Set ℕ) r * sumRep B q + if q = 0 then 0 else sumRep (F : Set ℕ) (r + m) * sumRep B (q - 1)) ≤ G := by
      intro q r hr
      rw [← sumRep_conv m F B hm hF q r hr]
      exact ⟨sumRep_pos_of_exists T (q * m + r) (cov (q * m + r)), cap (q * m + r)⟩
    have h0T : 0 ∈ T := by
      obtain ⟨a, ha, b, hb, hab⟩ := cov 0
      have ha0 : a = 0 := by omega
      exact ha0 ▸ ha
    have h0B : 0 ∈ B := by simpa [T] using h0T.2
    have hFr : ∀ r < m, 1 ≤ sumRep (F : Set ℕ) r := by
      intro r hr
      have h0 := (hconv 0 r hr).1
      rw [sumRep_zero_of_mem_zero B h0B, if_pos rfl, mul_one, add_zero] at h0
      exact h0
    have hBq : ∀ q, 1 ≤ sumRep B q := by
      intro q
      have htop := (hconv q (m - 1) (by omega)).1
      simp only [sumRep_eq_zero_of_gt F m (m - 1 + m) hF (by omega), zero_mul, ite_self, add_zero] at htop
      exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at htop; omega
    obtain ⟨q0, _, hq0⟩ := exists_rep_ge_five B fun n _ => by
      have : 0 < sumRep B n := hBq n
      rw [sumRep_def, card_pos] at this
      obtain ⟨⟨a, b⟩, hab⟩ := this
      obtain ⟨hanti, ha, hb⟩ := mem_filter.mp hab
      exact ⟨a, ha, b, hb, Finset.HasAntidiagonal.mem_antidiagonal.mp hanti⟩
    obtain ⟨r0, hr0_le, hr0⟩ := exists_rep_ge_five (F : Set ℕ) fun n hn => by
      have hpos : 0 < sumRep (F : Set ℕ) n := hFr n (by omega)
      rw [sumRep_def, card_pos] at hpos
      obtain ⟨⟨a, b⟩, hab⟩ := hpos
      have hab' : (a, b) ∈ (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ (F : Set ℕ) ∧ p.2 ∈ (F : Set ℕ)) := by convert hab
      obtain ⟨hanti, ha, hb⟩ := mem_filter.mp hab'
      exact ⟨a, ha, b, hb, Finset.HasAntidiagonal.mem_antidiagonal.mp hanti⟩
    have hle := (hconv q0 r0 (by omega)).2
    have hprod : 25 ≤ sumRep (F : Set ℕ) r0 * sumRep B q0 := Nat.mul_le_mul hr0 hq0
    omega

end OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1
