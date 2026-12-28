import OMAReductions.R_OeisA7406_conjecture_R1_H2_R3_H2_R1

-- Source: https://oeis.org/A007406
-- Credit: @PythonProgrammer77
private def squareSum253 : ℕ → ℚ
  | 0 => 0
  | n + 1 => squareSum253 n + 1 / ((n + 1 : ℕ) : ℚ)^2

private theorem sum253 (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)^2) = squareSum253 n := by
  induction n with
  | zero => simp [squareSum253]
  | succ i ih => rw [Finset.sum_Icc_succ_top (by omega), ih, squareSum253]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem pairs253 : ∀ p : Fin 301, p.val.Prime →
    ∀ n : Fin 301, 0 < n.val → n.val < p.val →
    p.val ^ 2 ∣ (squareSum253 n.val).num.natAbs → p.val = 7 ∧ n.val = 3 := by
  decide +kernel

private theorem seven253 : ∀ r : Fin 7,
    ¬ 7 ^ 3 ∣ (squareSum253 (3 * 7 + r.val)).num.natAbs := by
  decide +kernel

private theorem block253 (p t : ℕ) (hp : p ≤ 300) (prime : p.Prime)
    (ht : 0 < t) (h : t < p ∨ 17000 < p) (hdiv : p^2 ∣ OeisA7406.a t)
    (r : ℕ) (hr : r < p) : ¬ p^3 ∣ OeisA7406.a (t*p+r) := by
  unfold OeisA7406.a at hdiv ⊢
  rw [sum253] at hdiv ⊢
  obtain ⟨h7, h3⟩ : p = 7 ∧ t = 3 :=
    pairs253 ⟨p, by omega⟩ prime ⟨t, by omega⟩ ht (by change t < p; omega) hdiv
  subst p t
  exact seven253 ⟨r, hr⟩

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R3_H2_R1.H1 := by
  intro p hp prime h t ht hdiv _ r hr _
  exact block253 p t hp prime ht (.inr h) hdiv r hr
