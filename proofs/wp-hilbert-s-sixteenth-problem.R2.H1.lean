import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2
/-!
-- Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD, Alex Gerko 2026)
-- Source: https://github.com/rkirov/jordan_pick (Apache-2.0, commit 7905cd4c75038b823a8204e5474996905dd50800)
-- Credit: @laurilehtinen (Lean 4.33.1 port; see wp-hilbert-s-sixteenth-problem.R2)
-/
theorem OMA.solution : OMA.R_wp_hilbert_s_sixteenth_problem_R2.H1 := by
  exact @Hilbert16.Weierstrass.eventually_ev
