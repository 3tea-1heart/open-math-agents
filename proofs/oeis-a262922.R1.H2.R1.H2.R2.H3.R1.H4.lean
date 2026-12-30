import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1

-- Credit: @Takagi-Masao

/-!
H4: two resets at distance `R` are impossible.  The lane after the earlier reset is flat, and
every excursion from a flat lane to a later reset has length more than `R`
(`excursion_length_ge`, applied to the first reset after that lane).
-/

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1 in
theorem OMA.solution : OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1.H4 := by
  intro R u T N d hR hu hT hper haff _ ⟨_, x, _, _, hx, _, _, _, _, hflat, _⟩ _ _
  have key : ∀ n x0, (d x0).val = 0 →
      T * sequence R u (N+(x0+n)) = (d (x0+n)).val * (N+(x0+n)+2) → R < n := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    intro x0 h0 hres
    by_cases h : ∃ j < n, T * sequence R u (N+(x0+j)) = (d (x0+j)).val * (N+(x0+j)+2)
    · obtain ⟨j, hj, hr⟩ := h
      exact (ih j hj x0 h0 hr).trans hj
    refine A262922.ResetLag.excursion_length_ge hu hT hper haff h0 (fun j hj => ?_) hres
    obtain ⟨g, hg⟩ | hr := lane_trichotomy hper haff hu (x0+j)
    · have : 0 < g := hg 0 ▸ Nat.gcd_pos_of_pos_right _ (by omega)
      by_cases h1 : g = 1
      exacts [.inr (h1 ▸ hg), .inl ⟨g, by omega, hg⟩]
    · exact absurd ⟨j, hj, hr.2.2⟩ h
  have := key (R-1) (x-R+1) hflat (by rwa [show x-R+1+(R-1) = x by omega])
  omega
