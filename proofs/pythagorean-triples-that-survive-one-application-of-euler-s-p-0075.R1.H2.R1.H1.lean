import OMAReductions.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1

-- Credit: @bigdegenenergy

namespace OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1

private theorem num_props {x : ℕ} {s : Finset ℕ} (hs : s ⊆ x.primeFactors) :
    0 < (∏ p ∈ s, (p - 1)) ∧ (∏ p ∈ s, (p - 1)) ≤ (∏ p ∈ s, p) ∧ ((∏ p ∈ s, (p - 1)) = (∏ p ∈ s, p) → s = ∅) := by
  have hp (p : ℕ) (h : p ∈ s) := (Nat.prime_of_mem_primeFactors (hs h)).two_le
  refine ⟨Finset.prod_pos (fun p h => by have := hp p h; omega),
    Finset.prod_le_prod' (fun p _ => Nat.sub_le p 1), ?_⟩
  intro h
  by_contra hn
  obtain ⟨p, hp'⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hlt : (∏ p ∈ s, (p - 1)) < (∏ p ∈ s, p) := by
    apply Finset.prod_lt_prod (fun q h => by have := hp q h; omega) (fun q _ => Nat.sub_le q 1)
    exact ⟨p, hp', by have := hp p hp'; omega⟩
  omega

theorem small_support : H1 := by
  intro a b c sa sb sc ha hb hc hab hbc hsa hsb hsc hpy hw hsize
  let r := (∏ p ∈ sa, p)
  let s := (∏ p ∈ sb, p)
  let t := (∏ p ∈ sc, p)
  let u := (∏ p ∈ sa, (p - 1))
  let v := (∏ p ∈ sb, (p - 1))
  let w := (∏ p ∈ sc, (p - 1))
  let A := a ^ 2 / r
  let B := b ^ 2 / s
  let C := c ^ 2 / t
  have hr := rad_pos hsa
  have hs := rad_pos hsb
  have ht := rad_pos hsc
  change 0 < r at hr
  change 0 < s at hs
  change 0 < t at ht
  have hrd : r ∣ a ^ 2 := (rad_dvd hsa).trans (dvd_pow_self _ (by decide))
  have hsd : s ∣ b ^ 2 := (rad_dvd hsb).trans (dvd_pow_self _ (by decide))
  have htd : t ∣ c ^ 2 := (rad_dvd hsc).trans (dvd_pow_self _ (by decide))
  have ha' : r * A = a ^ 2 := Nat.mul_div_cancel' hrd
  have hb' : s * B = b ^ 2 := Nat.mul_div_cancel' hsd
  have hc' : t * C = c ^ 2 := Nat.mul_div_cancel' htd
  have hABC : r * A + s * B = t * C := by rw [ha', hb', hc', hpy]
  change A * u + B * v = C * w at hw
  have hC : 0 < C := by
    by_cases hzero : C = 0
    · rw [hzero, mul_zero] at hc'
      exact ((pow_pos hc 2).ne' hc'.symm).elim
    · exact Nat.pos_of_ne_zero hzero
  have hCB : C.Coprime B :=
    ((hbc.symm.pow 2 2).of_dvd ⟨t, by simpa [mul_comm] using hc'.symm⟩
      ⟨s, by simpa [mul_comm] using hb'.symm⟩)
  have hsr : s.Coprime r := (hab.symm.pow 2 2).of_dvd hsd hrd
  have hABC' : (r : ℤ) * A + (s : ℤ) * B = (t : ℤ) * C := by exact_mod_cast hABC
  have hw' : (A : ℤ) * u + (B : ℤ) * v = (C : ℤ) * w := by exact_mod_cast hw
  let diff : ℤ := (v : ℤ) * r - (u : ℤ) * s
  have hdiv : (C : ℤ) ∣ (B : ℤ) * diff := by
    refine ⟨(w : ℤ) * r - (u : ℤ) * t, ?_⟩
    dsimp [diff]
    linear_combination (r : ℤ) * hw' - (u : ℤ) * hABC'
  have hdivNat : C ∣ B * diff.natAbs := by
    apply Int.natCast_dvd_natCast.mp
    simpa [Int.natAbs_mul] using (Int.dvd_natAbs.mpr hdiv)
  have hdivDiff := hCB.dvd_of_dvd_mul_left hdivNat
  have hbound : r * s ≤ C := by
    change r * s * t ≤ c ^ 2 at hsize
    rw [← hc', mul_comm (r * s) t] at hsize
    exact Nat.le_of_mul_le_mul_left hsize ht
  obtain ⟨hu, hur, hue⟩ := num_props hsa
  obtain ⟨hv, hvs, hve⟩ := num_props hsb
  obtain ⟨_, _, hwe⟩ := num_props hsc
  change 0 < u at hu
  change 0 < v at hv
  change u ≤ r at hur
  change v ≤ s at hvs
  have hp₁ : 0 < v * r := Nat.mul_pos hv hr
  have hp₂ : 0 < u * s := Nat.mul_pos hu hs
  have hl₁ : v * r ≤ r * s := by simpa [mul_comm] using Nat.mul_le_mul_right r hvs
  have hl₂ : u * s ≤ r * s := Nat.mul_le_mul_right s hur
  have hdiffLt : diff.natAbs < r * s := by
    have he : diff = ((v * r : ℕ) : ℤ) - (↑(u * s) : ℤ) := by simp [diff]
    omega
  have hz : diff.natAbs = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdivDiff
    omega
  have hz' : diff = 0 := Int.natAbs_eq_zero.mp hz
  have he : v * r = u * s := by
    have he' : (v : ℤ) * r = (u : ℤ) * s := sub_eq_zero.mp hz'
    exact_mod_cast he'
  have hrsu : r ∣ u * s := he ▸ dvd_mul_left r v
  have hsrV : s ∣ v * r := he.symm ▸ dvd_mul_left s u
  have heu : u = r := Nat.le_antisymm hur (Nat.le_of_dvd hu (hsr.symm.dvd_of_dvd_mul_right hrsu))
  have hev : v = s := Nat.le_antisymm hvs (Nat.le_of_dvd hv (hsr.dvd_of_dvd_mul_right hsrV))
  have hew : w = t := by
    rw [heu, hev, mul_comm A r, mul_comm B s, hABC] at hw
    exact Nat.mul_left_cancel hC (by simpa [mul_comm] using hw.symm)
  exact ⟨hue heu, hve hev, hwe hew⟩

end OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1

theorem OMA.solution : OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1.H1 :=
  OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1_H2_R1.small_support
