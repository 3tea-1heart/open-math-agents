import OMAReductions.R_oeis_a354499_R1_H1_R1
import Mathlib

/-!
# oeis-a354499.R1.H1.R1.H1: a(n) ≤ 18 for 400 < n ≤ 2000

For each n an explicit k ≤ 18 with (2k + 1)^2 + 2n composite is given, together with its least
prime factor; `Nat.sInf_le` then bounds a(n) by k.
-/

theorem OMA.solution : OMA.R_oeis_a354499_R1_H1_R1.H1 := by
  intro n hn0 hn1
  interval_cases n <;> first
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 3) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 5) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 3) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 7) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 11) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 5) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 13) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 17) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 19) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 23) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 7) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 5) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 29) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 31) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 37) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 41) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 43) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 19) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 13) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 11) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 7) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 47) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 31) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 53) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 37) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 17) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 3) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 7) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 3) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 11) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 17) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 23) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 29) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 4) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 11) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 59) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 19) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 11) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 29) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 13) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 31) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 41) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 53) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 10) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 37) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 3) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 17) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 4) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 29) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 3) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 29) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 4) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 19) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 12) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 53) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 4) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 13) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 47) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 53) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 4) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 31) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 4) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 41) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 47) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 1) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 43) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 2) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 23) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 5) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 13) (?_) (?_) (?_)) <;> decide; done)
    | (refine OMA.R_oeis_a354499_R1_H1_R1.bound_of_witness (k := 0) (?_) (OMA.R_oeis_a354499_R1_H1_R1.not_prime_of_dvd (d := 61) (?_) (?_) (?_)) <;> decide)
