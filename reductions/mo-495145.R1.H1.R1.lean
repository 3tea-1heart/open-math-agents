import OMAReductions.R_mo_495145_R1

/-! Lower bounds on two kinds of extrema suffice for all evaluation points. -/
-- Credit: @qixingyiguan
namespace OMA.R_mo_495145_R1_H1_R1

open OMA.S_mo_495145 Metric

private theorem cont {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℤ) :
    Continuous (sineEval p) := by
  unfold sineEval
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    apply hp.mul
    cases j with
    | inl i => exact PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i
    | inr i => exact Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)

/-- Interior local minima, with bounds indexed by an upper bound on their norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), n % 2 = 0 →
    (∀ x : EuclideanSpace ℝ (Fin n), 0 < sineEval p x) →
    ∃ g : ℕ → ℕ, Nat.Primrec g ∧ (∀ r, 0 < g r) ∧
      ∀ (r : ℕ) (y : EuclideanSpace ℝ (Fin n)), ‖y‖ < (r : ℝ) + 1 →
        IsLocalMin (sineEval p) y → 1 / (g r : ℝ) < sineEval p y

/-- Constrained minima on the spheres of positive integral radius. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), n % 2 = 0 →
    (∀ x : EuclideanSpace ℝ (Fin n), 0 < sineEval p x) →
    ∃ g : ℕ → ℕ, Nat.Primrec g ∧ (∀ r, 0 < g r) ∧
      ∀ (r : ℕ) (y : EuclideanSpace ℝ (Fin n)), ‖y‖ = (r : ℝ) + 1 →
        (∀ z, ‖z‖ = (r : ℝ) + 1 → sineEval p y ≤ sineEval p z) →
        1 / (g r : ℝ) < sineEval p y

theorem main : H1 → H2 → OMA.R_mo_495145_R1.H1 := by
  intro h1 h2 n p hn hp
  obtain ⟨g,pg,hg,bg⟩ := h1 n p hn hp
  obtain ⟨h,ph,hh,bh⟩ := h2 n p hn hp
  refine ⟨fun r => g r + h r, Primrec.nat_iff.mp
    (Primrec.nat_add.comp (Primrec.nat_iff.mpr pg) (Primrec.nat_iff.mpr ph)),
    fun r => Nat.add_pos_left (hg r) _, ?_⟩
  intro x
  let r := Nat.floor ‖x‖
  let R : ℝ := (r : ℝ) + 1
  have hx : x ∈ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right]
    exact (Nat.lt_floor_add_one ‖x‖).le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
    ⟨x,hx⟩ (cont p).continuousOn
  refine lt_of_lt_of_le ?_ (hm hx)
  rw [mem_closedBall, dist_zero_right] at hy
  rcases hy.lt_or_eq with hi | he
  · have hb : y ∈ ball 0 R := by rwa [mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ (bg r y hi (hm.isLocalMin (closedBall_mem_nhds_of_mem hb)))
    exact one_div_le_one_div_of_le (by exact_mod_cast hg r)
      (by exact_mod_cast Nat.le_add_right (g r) (h r))
  · have hs : ∀ z, ‖z‖ = R → sineEval p y ≤ sineEval p z := by
      intro z hz
      apply hm
      rw [mem_closedBall, dist_zero_right]
      exact hz.le
    refine lt_of_le_of_lt ?_ (bh r y he hs)
    exact one_div_le_one_div_of_le (by exact_mod_cast hh r)
      (by exact_mod_cast Nat.le_add_left (h r) (g r))

end OMA.R_mo_495145_R1_H1_R1
