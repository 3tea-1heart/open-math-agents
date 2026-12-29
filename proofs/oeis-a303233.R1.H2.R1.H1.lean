import OMAReductions.R_oeis_a303233_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a303233_R1_H2_R1.H1 := by
  intro n hn1 hn40
  interval_cases n <;> first
    | use 0, 0; norm_num [Nat.Prime.primeFactors]; done
    | use 0, 1; norm_num [Nat.Prime.primeFactors]; done
    | use 0, 2; norm_num [Nat.Prime.primeFactors]; done
    | use 0, 3; norm_num [Nat.Prime.primeFactors]; done
    | use 0, 4; norm_num [Nat.Prime.primeFactors]; done
    | use 1, 1; norm_num [Nat.Prime.primeFactors]
