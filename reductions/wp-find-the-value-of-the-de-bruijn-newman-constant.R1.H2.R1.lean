import OMAReductions.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1

/-!
# Conjugation Symmetry (`0 ≤ s.im`) and Critical-Strip Reduction for the De Bruijn–Newman Constant (`R1.H2`)

Unconditionally proves via complex conjugation (`riemannZeta_conj`) that any nontrivial zero
`s` of `riemannZeta` with `s.im < 0` reflects to a nontrivial zero `star s` with `0 < (star s).im`
and `(star s).re = s.re`, discharging the lower half-plane completely.

Splits `wp-find-the-value-of-the-de-bruijn-newman-constant.R1.H2` (`RiemannHypothesis`) in the
closed upper half-plane `0 ≤ s.im` into:
- `H1`: absence of nontrivial zeros on the real axis (`s.im = 0`) or outside the open critical
  strip (`s.re ≤ 0 ∨ 1 ≤ s.re`);
- `H2`: every zero of `riemannZeta` in the open upper critical strip (`0 < s.im`, `0 < s.re < 1`)
  lies on the critical line `s.re = 1 / 2`.
-/

namespace OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R1

private lemma not_trivial_conj {s : ℂ} (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) :
    ¬ ∃ n : ℕ, star s = -2 * (n + 1) := by
  rintro ⟨n, hn⟩
  apply hnt
  refine ⟨n, ?_⟩
  have h := congrArg star hn
  simpa using h

private lemma ne_one_conj {s : ℂ} (h1 : s ≠ 1) : star s ≠ 1 := by
  intro h
  apply h1
  have := congrArg star h
  simpa using this

/-- No nontrivial zeros in the closed upper half-plane outside the open critical strip
(`s.im = 0 ∨ s.re ≤ 0 ∨ 1 ≤ s.re`). -/
def H1 : Prop :=
  ∀ s : ℂ, 0 ≤ s.im → (s.im = 0 ∨ s.re ≤ 0 ∨ 1 ≤ s.re) →
    riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → False

/-- Open upper critical strip (`0 < s.im`, `0 < s.re < 1`): every zero lies on `s.re = 1 / 2`. -/
def H2 : Prop :=
  ∀ s : ℂ, 0 < s.im → 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

theorem main :
    H1 → H2 → OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1.H2 := by
  intro h1 h2 s hzero hnt hne1
  have hupper : ∀ z : ℂ, 0 ≤ z.im → riemannZeta z = 0 →
      (¬ ∃ n : ℕ, z = -2 * (n + 1)) → z ≠ 1 → z.re = 1 / 2 := by
    intro z hzim hzz hzn hzne1
    by_cases hout : z.im = 0 ∨ z.re ≤ 0 ∨ 1 ≤ z.re
    · exact absurd (h1 z hzim hout hzz hzn hzne1) id
    · push Not at hout
      exact h2 z (lt_of_le_of_ne hzim (Ne.symm hout.1)) hout.2.1 hout.2.2 hzz
  by_cases him : 0 ≤ s.im
  · exact hupper s him hzero hnt hne1
  · have him' : 0 ≤ (star s).im := by
      simp only [Complex.star_def, Complex.conj_im]
      linarith
    have hzero' : riemannZeta (star s) = 0 := by
      rw [Complex.star_def, riemannZeta_conj, hzero, map_zero]
    have hres := hupper (star s) him' hzero' (not_trivial_conj hnt) (ne_one_conj hne1)
    simpa [Complex.star_def] using hres

end OMA.R_wp_find_the_value_of_the_de_bruijn_newman_constant_R1_H2_R1
