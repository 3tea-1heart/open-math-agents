import OMAReductions.R_mo_514297_R2

-- Proof mo-514297.R2.H2:
-- If m = w^2, d ∣ m, and r^2 ≡ d [MOD m], then d = gcd(r^2, w^2) = gcd(r, w)^2.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_mo_514297_R2.H2 := by
  rintro _ d r ⟨w, rfl⟩ hd hr
  have hg := hr.gcd_eq
  rw [Nat.gcd_eq_left hd, ← pow_two w] at hg
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.exists_coprime r w
  refine ⟨r.gcd w, ?_⟩
  calc
    d = Nat.gcd (r ^ 2) (w ^ 2) := hg.symm
    _ = Nat.gcd ((a * r.gcd w) ^ 2) ((b * r.gcd w) ^ 2) :=
      congrArg₂ Nat.gcd (congrArg (· ^ 2) ha) (congrArg (· ^ 2) hb)
    _ = r.gcd w * r.gcd w := by
      rw [mul_pow, mul_pow, Nat.gcd_mul_right, (hab.pow 2 2).gcd_eq_one, one_mul, pow_two]
