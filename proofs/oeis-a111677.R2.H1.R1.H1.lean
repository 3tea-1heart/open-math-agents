import OMAReductions.R_oeis_a111677_R2_H1_R1
import Mathlib

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a111677_R2_H1_R1.H1 := by
  intro d r ⟨hd, hr_le⟩ q _ _ hge hcop hnp
  subst hd
  have hq : q = 10000 := rfl
  rw [hq] at hge ⊢
  have hr_ge : 1000 ≤ r := by omega
  set k := r - 1000
  have hr_eq : r = 1000 + k := by omega
  have hk_le : k ≤ 25 := by omega
  rw [hr_eq] at hcop hnp ⊢
  interval_cases k
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 0) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact ⟨21001, by norm_num, by norm_num, by norm_num⟩
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 2) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact ⟨11003, by norm_num, by norm_num, by norm_num⟩
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 4) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exfalso; have hd5 : 5 ∣ Nat.gcd (1000 + 5) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd5; norm_num at hd5
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 6) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact ⟨61007, by norm_num, by norm_num, by norm_num⟩
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 8) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact False.elim (hnp (by norm_num))
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 10) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact ⟨21011, by norm_num, by norm_num, by norm_num⟩
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 12) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact False.elim (hnp (by norm_num))
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 14) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exfalso; have hd5 : 5 ∣ Nat.gcd (1000 + 15) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd5; norm_num at hd5
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 16) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact ⟨21017, by norm_num, by norm_num, by norm_num⟩
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 18) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact False.elim (hnp (by norm_num))
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 20) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact False.elim (hnp (by norm_num))
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 22) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exact ⟨21023, by norm_num, by norm_num, by norm_num⟩
  · exfalso; have hd2 : 2 ∣ Nat.gcd (1000 + 24) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd2; norm_num at hd2
  · exfalso; have hd5 : 5 ∣ Nat.gcd (1000 + 25) 10 := Nat.dvd_gcd (by norm_num) (by norm_num); rw [hcop.gcd_eq_one] at hd5; norm_num at hd5
