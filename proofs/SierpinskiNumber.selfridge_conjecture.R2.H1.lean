import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R2

/-!
Step `SierpinskiNumber.selfridge_conjecture.R2.H1`: hypothesis `H1` (`(78557 : ℕ).IsSierpinskiNumber`)
of reduction `SierpinskiNumber.selfridge_conjecture.R2`.

Attribution:
- Mathematical result: John Selfridge (1962), using the covering set `{3, 5, 7, 13, 19, 37, 73}`.
- Upstream formalization: `SierpinskiNumber.selfridge_78557` in `FormalConjectures.Wikipedia.SierpinskiNumber`.
- Reduction `R2`: `@zxcipo753`.
- This contribution (`@bdolan02`): application of the existing upstream theorem to registered step `H1`
  (no claim of new mathematics; minimality `H2` remains open).
-/

theorem OMA.solution : OMA.R_SierpinskiNumber_selfridge_conjecture_R2.H1 :=
  SierpinskiNumber.selfridge_78557
