import OMAReductions.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a293979.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step oeis-a293979.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @koganei

/-!
The first long excursion of the orbit from 185 runs 13566 steps from 1677013 to 209645,
through 4521 odd states with values up to 67 digits. Proving it in the kernel needs a
primality certificate for each of its 13563 primes; with them the proof is about 1.3 MB,
over the 512 KiB limit of one file. So the excursion is cut at three odd states of
M. F. Hasler's table https://oeis.org/A293979/b293979.txt into four consecutive runs of
about the same size, and the parent reduction's `join` puts them back together.
-/

namespace OMA.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a293979 OMA.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1

/-- Run 1 of 4 of the excursion. -/
def H1 : Prop := primeLatz^[4715] 1677013 = 3867154968484158685420415

/-- Run 2 of 4 of the excursion. -/
def H2 : Prop := primeLatz^[2533] 3867154968484158685420415 = 5019854148581911871509699101134686751672005564892634406023

/-- Run 3 of 4 of the excursion. -/
def H3 : Prop := primeLatz^[2357] 5019854148581911871509699101134686751672005564892634406023 = 146096984057859281063711360944862441150238937943

/-- Run 4 of 4 of the excursion. -/
def H4 : Prop := primeLatz^[3961] 146096984057859281063711360944862441150238937943 = 209645

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  change primeLatz^[4715] 1677013 = 3867154968484158685420415 at h1
  change primeLatz^[2533] 3867154968484158685420415 = 5019854148581911871509699101134686751672005564892634406023 at h2
  change primeLatz^[2357] 5019854148581911871509699101134686751672005564892634406023 = 146096984057859281063711360944862441150238937943 at h3
  change primeLatz^[3961] 146096984057859281063711360944862441150238937943 = 209645 at h4
  show primeLatz^[13566] 1677013 = 209645
  have h := join (join (join h1 h2) h3) h4
  simp only [Nat.reduceAdd] at h
  exact h

end OMA.R_oeis_a293979_R1_H1_R1_H1_R1_H1_R1_H1_R1
