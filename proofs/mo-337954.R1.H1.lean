import OMAReductions.R_mo_337954_R1
import Mathlib

-- Credit: @GusEllerm
-- Credit: @bigdegenenergy
-- Credit: @xterLeVrai (shortening)

theorem OMA.solution : OMA.R_mo_337954_R1.H1 := by
  intro d X Y hsq hd hodd h3 hX hgt hc
  have hd0 : 0 < d := by omega
  -- Descend by the full squarefree factor at once.
  have sf : Squarefree (6 * d) := by
    have h6 : Squarefree (6 : ℕ) :=
      (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
        ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 3).squarefree⟩
    refine Nat.squarefree_mul_iff.mpr ⟨?_, h6, hsq⟩
    change Nat.Coprime (2 * 3) d
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k,hk⟩ := hodd; omega),
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3⟩
  obtain ⟨u, rfl⟩ := hX
  have hY : (6*d)^3 ∣ Y^2 := by
    apply (Nat.dvd_add_left (show (6*d)^3 ∣ 432*d^3*(d^3+12) from
      ⟨2*(d^3+12), by ring⟩)).mp
    rw [hc, mul_pow (6*d) u]
    exact dvd_mul_right _ _
  obtain ⟨v, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ((pow_dvd_pow (6*d) (by decide : 2 ≤ 3)).trans hY)
  have hv : 6*d ∣ v^2 := by
    obtain ⟨k,hk⟩ := hY
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (6*d)^2) ?_⟩
    linarith only [hk]
  obtain ⟨s, rfl⟩ := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hv
  have he : 6*d*s^2 + 2*(d^3+12) = u^3 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (6*d)^3)
    linarith only [hc]
  obtain ⟨x, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ u^3 from ⟨3*d*s^2+d^3+12, by linarith only [he]⟩)
  have h : 3*d*s^2 + d^3 + 12 = 4*x^3 := by linarith only [he]
  have hdx : d < x := Nat.lt_of_mul_lt_mul_left
    (show 12*d*d < 12*d*x by linarith only [hgt])
  refine ⟨x, s, hdx, ?_, ?_, h⟩
  · have hcube := Nat.pow_le_pow_left (show d+1 ≤ x from hdx) 3
    have hds : 3*d*d^2 < 3*d*s^2 := by nlinarith
    have : d^2 < s^2 := Nat.lt_of_mul_lt_mul_left hds
    nlinarith
  · rcases Nat.even_or_odd s with ⟨k, rfl⟩ | hs
    · obtain ⟨j, hj⟩ := hodd
      have : 3*d*(k+k)^2 + d^3 + 12 =
          2*(6*d*k^2 + 4*j^3 + 6*j^2 + 3*j + 6) + 1 := by rw [hj]; ring
      omega
    · exact hs
