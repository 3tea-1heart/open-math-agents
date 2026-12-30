import OMAStatements.S_oeis_a329454_c2
import Mathlib

namespace OMA_Helpers

theorem extend (x z : ℕ) (hx : x < z) :
    ∃ w : ℕ, z < w ∧ (z + w).Prime ∧ ¬ (x + w).Prime := by
  let k := 2 * z + 3
  let f := k.factorial
  have h := Nat.exists_infinite_primes (f + 2)
  let p := Nat.find h
  have hp : f + 2 ≤ p ∧ p.Prime := Nat.find_spec h
  -- Every number from f + 2 through f + k has a proper divisor.
  have gap : f + k < p := by
    by_contra! hle
    have hd : p - f ∣ f := Nat.dvd_factorial (by omega) (by omega)
    have hd' : p - f ∣ p := by
      simpa [Nat.add_sub_of_le (show f ≤ p by omega)] using
        dvd_add hd (dvd_refl (p - f))
    have hfpos : 0 < f := Nat.factorial_pos k
    exact Nat.not_prime_of_dvd_of_ne hd' (by omega) (by omega) hp.2
  -- By minimality of p, the smaller sum is still in the gap.
  unfold k at gap
  refine ⟨p - z, by omega, ?_, ?_⟩
  · rw [Nat.add_sub_of_le (by omega : z ≤ p)]
    exact hp.2
  · intro hq
    exact Nat.find_min h (show x + (p - z) < p by omega) ⟨by omega, hq⟩

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ
  lower : 2 ≤ x
  xy : x < y
  yz : y < z
  first : (x + y).Prime
  second : (y + z).Prime

namespace Triple

noncomputable def step (t : Triple) : Triple :=
  let h := extend t.x t.z (lt_trans t.xy t.yz)
  ⟨t.y, t.z, h.choose, le_trans t.lower t.xy.le, t.yz, h.choose_spec.1,
    t.second, h.choose_spec.2.1⟩

theorem far (t : Triple) : ¬ (t.x + t.step.z).Prime :=
  (extend t.x t.z (lt_trans t.xy t.yz)).choose_spec.2.2

theorem skip (t : Triple) : ¬ (t.x + t.z).Prime := by
  have h₁ := t.first.eq_two_or_odd
  have h₂ := t.second.eq_two_or_odd
  have hl := t.lower
  have hxy := t.xy
  have hyz := t.yz
  intro hp
  have h₃ := hp.eq_two_or_odd
  omega

end Triple

noncomputable def triples : ℕ → Triple
  | 0 => ⟨2, 3, 4, by decide, by decide, by decide, by decide, by decide⟩
  | n + 1 => (triples n).step

noncomputable def a (n : ℕ) : ℕ := (triples n).x

end OMA_Helpers

open OMA_Helpers OMA.S_oeis_a329454_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a329454_c2.main := by
  have hm : StrictMono a := strictMono_nat_of_lt_succ fun n => (triples n).xy
  refine ⟨a, hm.injective, ?_⟩
  intro n
  have h01 : (a n + a (n + 1)).Prime := (triples n).first
  have h12 : (a (n + 1) + a (n + 2)).Prime := (triples n).second
  have h23 : (a (n + 2) + a (n + 3)).Prime := (triples (n + 1)).second
  have h02 : ¬ (a n + a (n + 2)).Prime := (triples n).skip
  have h13 : ¬ (a (n + 1) + a (n + 3)).Prime := (triples (n + 1)).skip
  have h03 : ¬ (a n + a (n + 3)).Prime := (triples n).far
  have pairs : (Finset.univ.filter fun ij : Fin 4 × Fin 4 => ij.1 < ij.2) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  unfold primeSumCount
  rw [← Finset.filter_filter, pairs]
  simp [Finset.filter_insert, Finset.filter_singleton, h01, h12, h23, h02, h13, h03]
