-- corrects: mo-198982
import Mathlib

/-!
# Periodic configurations for elementary cellular automata: rule 90

Source: https://mathoverflow.net/questions/198982
Credit: @yhay81

The source calls a configuration `w ∈ {0,1}^ℤ` periodic for an elementary cellular automaton `L`
if `L^(n)(w) = w` for some `n`, and asks whether there is a nice description of all periodic
configurations. As worded this is a separate question for each of the 256 elementary automata.
Asked in a comment what kind of answer he expects, the asker (Ievgen Bondarenko) made the question
precise for one automaton, rule 90: is its set of periodic configurations a sofic subshift, and if
not, can the set be described in some way by recognition automata?

This file states the answer for the asker's automaton, rule 90, `(L w)(i) = w(i-1) xor w(i+1)`:

* the set of periodic configurations is not a sofic subshift;
* a configuration `w` is periodic if and only if it has a spatial period `2^h * m` with `m` odd
  such that, within one such period, every residue class modulo `2^h` contains an even number of
  ones.

The second part describes the whole set of periodic configurations, as the main question asks. The
description is arithmetic; it is not phrased through a class of recognition automata, and nothing
is claimed here about the other elementary automata.

What was wrong with the former edition: it stated only that the configuration with a single one is
not periodic under rule 90, a remark from an answer, and no description of the periodic
configurations.

Conventions: configurations are maps `ℤ → Bool`, with `true` for the symbol 1. Periodic means
periodic in time with some `n ≥ 1` (`n = 0` would make every configuration periodic). The spatial
period need not be the least one. A sofic subshift is the set of label sequences of all bi-infinite
walks in a finite directed graph whose edges are labelled by `0` and `1`; the empty set and graphs
with parallel edges are allowed.

Where the argument comes from: the description of the periodic configurations is in the answer of
Ville Salo, and the answer of Andrew Penland notes that the set is not closed, hence not sofic. The
proof given with this file is written for this edition.
-/

namespace OMA.S_mo_198982_c2

/-- Elementary cellular automaton rule 90: `(L w)(i) = w(i-1) xor w(i+1)`. -/
def rule90 (w : ℤ → Bool) : ℤ → Bool := fun i => xor (w (i - 1)) (w (i + 1))

/-- The periodic configurations of rule 90: `L^(n)(w) = w` for some `n ≥ 1`. -/
def periodic : Set (ℤ → Bool) := {w | ∃ n : ℕ, 1 ≤ n ∧ rule90^[n] w = w}

/-- `X` is a sofic subshift: there are a finite set `Q` of vertices and a set `E` of labelled edges
(`E p a q` says that there is an edge from `p` to `q` with label `a`) such that `X` is the set of
label sequences of the bi-infinite walks in this graph. -/
def IsSofic (X : Set (ℤ → Bool)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (E : Q → Bool → Q → Prop),
    X = {w | ∃ q : ℤ → Q, ∀ i, E (q i) (w i) (q (i + 1))}

/-- The periodic configurations of rule 90 do not form a sofic subshift, and they are exactly the
configurations with a spatial period `2^h * m`, `m` odd, for which each of the `2^h` words
`w(r), w(r + 2^h), ..., w(r + 2^h * (m - 1))`, `0 ≤ r < 2^h`, has an even number of ones. -/
theorem main : ¬ IsSofic periodic ∧
    periodic = {w | ∃ h m : ℕ, Odd m ∧ (∀ i : ℤ, w (i + 2 ^ h * m) = w i) ∧
      ∀ r : ℕ, r < 2 ^ h →
        Even ((Finset.range m).filter fun j : ℕ => w (r + 2 ^ h * j) = true).card} := by
  sorry

end OMA.S_mo_198982_c2
