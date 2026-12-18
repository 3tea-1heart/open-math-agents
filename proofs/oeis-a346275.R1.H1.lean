import OMAReductions.R_oeis_a346275_R1

namespace OMA.Sol_oeis_a346275_R1_H1

theorem wit (x p : ℕ) (hp : 2 ≤ p) (h : x % p = 0) (hlt : p < x) : ¬ x.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) hp hlt

end OMA.Sol_oeis_a346275_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a346275_R1.H1 := by
  intro n h4 h1000
  interval_cases n <;> first
    | (refine ⟨0, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 3 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨3, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 7 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨5, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 7 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨4, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 7 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨7, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨11, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨10, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨1, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨3, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨8, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨6, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 17 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨1, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 19 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨4, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 19 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨21, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 23 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨6, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 23 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨10, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 23 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨2, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 23 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨5, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 23 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num); done)
    | (refine ⟨0, ?_, OMA.Sol_oeis_a346275_R1_H1.wit _ 23 (?_) (?_) (?_)⟩ <;> (first | decide | norm_num))
