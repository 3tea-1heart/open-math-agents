import OMAReductions.R_mo_315313_R1

/- Adapted from proofs/mo-315313.lean on upstream/main, commit bd173cf2f9.
   SPDX-License-Identifier: Apache-2.0 -/

theorem OMA.solution : OMA.R_mo_315313_R1.H2 := by
  intro p hp _ _ _ _ ⟨x,z,hz,hxz,_,hn,_⟩
  intros
  -- x + z = 6k makes all six offsets integral after dividing by six.
  obtain ⟨k,rfl⟩ : ∃ k, x = 6*k-z := ⟨(x+z)/6, by omega⟩
  have q : (p:ℚ) = (6*k-z)^2-6*z^2 := by exact_mod_cast hn
  have q1 : (0:ℚ) < z := by exact_mod_cast hz
  have q2 : 17*(z:ℚ) < 6*k-z := by exact_mod_cast hxz
  refine CollisionTwoSections.make_row hp
    (a := ((-3*(12*k^2-8*k*z+3*z^2) : ℤ):ℚ)) (b := ((z*(3*k+4*z) : ℤ):ℚ))
    (c := (((3*k-z)*(12*k-5*z) : ℤ):ℚ)) (u := ((-(2*k+z)*(12*k-5*z) : ℤ):ℚ))
    (v := ((12*k^2-8*k*z+3*z^2 : ℤ):ℚ)) (w := ((2*(3*k+4*z)*(2*k-z) : ℤ):ℚ))
    ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ (by push_cast; ring) (by push_cast; ring) ?_
  push_cast
  simp only [abs_lt]
  and_intros
  all_goals
    (try intro h)
    first | nlinarith | (rw [q]; ring)
