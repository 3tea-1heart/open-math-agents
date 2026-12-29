import OMAReductions.R_lennard_jones_space_ground_state_hcp_R4

-- Step lennard-jones-space-ground-state-hcp.R4.H1: hypothesis H1 of reduction lennard-jones-space-ground-state-hcp.R4
-- Credit: @doncan-orozco
-- H1 := ∀ N : ℕ, 2 ≤ N → N ≤ 12 → ∀ x : Fin N → E3, Function.Injective x →     (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹) =       (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) →     ∃ γ : ℝ, 0 < γ ∧       (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) ≤         N * (latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ))
-- Proof: each pair gives 2 d^-6 - d^-12 ≤ 1, so the sum is at most N (N - 1) / 2 ≤ 6 N. At the ideal ratio
-- γ = √(8/3) every nonzero hcp point has norm ≥ 1, so Z_12 ≤ Z_6, and 12 points have norm 1, so Z_6 ≥ 12:
-- the ratio is at least Z_6 / 2 ≥ 6.
-- Source: reductions/lennard-jones-space-ground-state-hcp.R4.lean (hcpCoord to term_le_prodInvSq, copied)
-- Credit: @lee-pedri

namespace LJSmall

open OMA.S_lennard_jones_space_ground_state_hcp

def hcpCoord (q : (ℤ × ℤ × ℤ) × Bool) : ℤ × ℤ × ℤ :=
  let t : ℤ := if q.2 then 1 else 0
  (2 * q.1.1 + q.1.2.1 + t, 3 * q.1.2.1 + t, 2 * q.1.2.2 + t)

lemma hcpCoord_injective : Function.Injective hcpCoord := by
  rintro ⟨⟨a₁, b₁, c₁⟩, t₁⟩ ⟨⟨a₂, b₂, c₂⟩, t₂⟩ h
  simp only [hcpCoord, Prod.mk.injEq] at h
  cases t₁ <;> cases t₂ <;> simp_all <;> omega

lemma hcpCoord_eq_zero_iff (q : (ℤ × ℤ × ℤ) × Bool) :
    hcpCoord q = (0, 0, 0) ↔ q = ((0, 0, 0), false) := by
  rcases q with ⟨⟨a, b, c⟩, t⟩
  cases t <;> simp [hcpCoord] <;> omega

lemma hcpPoint_norm_sq (γ : ℝ) (q : (ℤ × ℤ × ℤ) × Bool) :
    ‖hcpPoint γ q.1 q.2‖ ^ 2 =
      ((hcpCoord q).1 : ℝ) ^ 2 / 4 + ((hcpCoord q).2.1 : ℝ) ^ 2 / 12 +
      ((hcpCoord q).2.2 : ℝ) ^ 2 * γ ^ 2 / 4 := by
  rcases q with ⟨⟨a, b, c⟩, t⟩
  have hsq : ‖hcpPoint γ (a, b, c) t‖ ^ 2 =
      (hcpPoint γ (a, b, c) t 0) ^ 2 + (hcpPoint γ (a, b, c) t 1) ^ 2 +
      (hcpPoint γ (a, b, c) t 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  rw [hsq]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3ne : Real.sqrt 3 ≠ 0 := by positivity
  cases t <;> simp only [hcpPoint, hcpCoord, Bool.false_eq_true, ↓reduceIte,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, add_zero] <;>
    field_simp [hs3ne] <;> rw [hs3] <;> ring

noncomputable def invSqZ (z : ℤ) : ℝ := (((z.natAbs : ℝ) + 1) ^ 2)⁻¹

lemma invSqZ_nonneg (z : ℤ) : 0 ≤ invSqZ z := by
  unfold invSqZ; positivity

lemma invSqZ_summable : Summable invSqZ := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      h.comp_injective (fun _ _ hab => Nat.succ.inj hab)
    refine hshift.congr fun n => ?_
    push_cast; rw [one_div]
  refine ⟨?_, ?_⟩ <;> refine hnat.congr fun n => ?_ <;> simp [invSqZ]

noncomputable def prodInvSq (p : ℤ × ℤ × ℤ) : ℝ :=
  invSqZ p.1 * (invSqZ p.2.1 * invSqZ p.2.2)

lemma prodInvSq_nonneg (p : ℤ × ℤ × ℤ) : 0 ≤ prodInvSq p := by
  unfold prodInvSq
  exact mul_nonneg (invSqZ_nonneg _) (mul_nonneg (invSqZ_nonneg _) (invSqZ_nonneg _))

lemma prodInvSq_summable : Summable prodInvSq := by
  unfold prodInvSq
  exact invSqZ_summable.mul_of_nonneg
    (invSqZ_summable.mul_of_nonneg invSqZ_summable
      (fun _ => invSqZ_nonneg _) (fun _ => invSqZ_nonneg _))
    (fun _ => invSqZ_nonneg _)
    (fun _ => mul_nonneg (invSqZ_nonneg _) (invSqZ_nonneg _))

lemma coord_sq_lower (p : ℤ × ℤ × ℤ) (hp : p ≠ (0, 0, 0)) :
    ((p.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2 ≤
      64 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 3 := by
  rcases p with ⟨u, v, w⟩
  have hM : 1 ≤ max u.natAbs (max v.natAbs w.natAbs) := by
    by_contra h
    push Not at h
    have h0 : u = 0 ∧ v = 0 ∧ w = 0 := by omega
    exact hp (by simp [h0.1, h0.2.1, h0.2.2])
  set m : ℕ := max u.natAbs (max v.natAbs w.natAbs)
  set M : ℝ := (m : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hu : (u.natAbs : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left _ _)
  have hv : (v.natAbs : ℝ) ≤ M :=
    Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hw : (w.natAbs : ℝ) ≤ M :=
    Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  have hnat_sq : ∀ z : ℤ, (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    intro z
    have hz : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by exact_mod_cast Int.natAbs_sq z
    have hr : (((z.natAbs ^ 2 : ℕ) : ℤ) : ℝ) = ((z ^ 2 : ℤ) : ℝ) := congrArg Int.cast hz
    simpa only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using hr
  have hsum : M ^ 2 ≤ (u : ℝ) ^ 2 + (v : ℝ) ^ 2 + (w : ℝ) ^ 2 := by
    rw [← hnat_sq u, ← hnat_sq v, ← hnat_sq w]
    have hcase : m = u.natAbs ∨ m = v.natAbs ∨ m = w.natAbs := by omega
    rcases hcase with h | h | h
    · have : M = (u.natAbs : ℝ) := congrArg Nat.cast h
      rw [this]; nlinarith [sq_nonneg (v.natAbs : ℝ), sq_nonneg (w.natAbs : ℝ)]
    · have : M = (v.natAbs : ℝ) := congrArg Nat.cast h
      rw [this]; nlinarith [sq_nonneg (u.natAbs : ℝ), sq_nonneg (w.natAbs : ℝ)]
    · have : M = (w.natAbs : ℝ) := congrArg Nat.cast h
      rw [this]; nlinarith [sq_nonneg (u.natAbs : ℝ), sq_nonneg (v.natAbs : ℝ)]
  have hprod : ((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) * ((w.natAbs : ℝ) + 1) ≤ 8 * M ^ 3 := by
    have h1 : (u.natAbs : ℝ) + 1 ≤ 2 * M := by linarith
    have h2 : (v.natAbs : ℝ) + 1 ≤ 2 * M := by linarith
    have h3 : (w.natAbs : ℝ) + 1 ≤ 2 * M := by linarith
    have h12 : ((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) ≤ (2 * M) * (2 * M) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    calc ((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) * ((w.natAbs : ℝ) + 1)
        ≤ (2 * M) * (2 * M) * (2 * M) := mul_le_mul h12 h3 (by positivity) (by positivity)
      _ = 8 * M ^ 3 := by ring
  have hsq : (((u.natAbs : ℝ) + 1) * ((v.natAbs : ℝ) + 1) * ((w.natAbs : ℝ) + 1)) ^ 2 ≤
      (8 * M ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
  have hM6 : (M ^ 2) ^ 3 ≤ ((u : ℝ) ^ 2 + (v : ℝ) ^ 2 + (w : ℝ) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hsum 3
  nlinarith [hsq, hM6]

lemma term_le_prodInvSq (γ : ℝ) (hγ : 0 < γ) (q : (ℤ × ℤ × ℤ) × Bool) :
    (if q = ((0, 0, 0), false) then 0 else ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ)) ≤
      (min γ 1) ^ (-6 : ℝ) * (12 ^ 3 * 64) * prodInvSq (hcpCoord q) := by
  set r := min γ 1
  have hr : 0 < r := lt_min hγ one_pos
  have hr1 : r ≤ 1 := min_le_right γ 1
  have hrγ : r ≤ γ := min_le_left γ 1
  split_ifs with hq
  · rw [mul_nonneg_iff_of_pos_left (by positivity)]
    exact prodInvSq_nonneg _
  · set p := hcpCoord q
    have hp : p ≠ (0, 0, 0) := by rwa [ne_eq, hcpCoord_eq_zero_iff]
    have hnorm_sq := hcpPoint_norm_sq γ q
    have hr_sq : r ^ 2 ≤ 1 := by nlinarith
    have hr_γ_sq : r ^ 2 ≤ γ ^ 2 := by nlinarith
    have hlow : r ^ 2 / 12 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ≤
        ‖hcpPoint γ q.1 q.2‖ ^ 2 := by
      rw [hnorm_sq]
      have h1 : r ^ 2 * (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p.1 : ℝ)]
      have h2 : r ^ 2 * (p.2.1 : ℝ) ^ 2 ≤ (p.2.1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p.2.1 : ℝ)]
      have h3 : r ^ 2 * (p.2.2 : ℝ) ^ 2 ≤ (p.2.2 : ℝ) ^ 2 * γ ^ 2 := by
        nlinarith [sq_nonneg (p.2.2 : ℝ)]
      nlinarith [h1, h2, h3, sq_nonneg (p.1 : ℝ)]
    have hpos_sum : 0 < (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 := by
      by_contra h
      push Not at h
      have h1 : (p.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
      have h2 : (p.2.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
      have h3 : (p.2.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2.1 : ℝ), sq_nonneg (p.2.2 : ℝ)]
      have : p = (0, 0, 0) := by
        rcases p with ⟨u, v, w⟩
        simp only [Prod.mk.injEq]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
      exact hp this
    have hnorm_pos : 0 < ‖hcpPoint γ q.1 q.2‖ := by
      have : 0 < ‖hcpPoint γ q.1 q.2‖ ^ 2 := lt_of_lt_of_le (by positivity) hlow
      nlinarith [norm_nonneg (hcpPoint γ q.1 q.2)]
    have hpow6 : (r ^ 2 / 12 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) ^ 3 ≤
        (‖hcpPoint γ q.1 q.2‖ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlow 3
    have hcoord := coord_sq_lower p hp
    have hlhs : ‖hcpPoint γ q.1 q.2‖ ^ (-6 : ℝ) = (‖hcpPoint γ q.1 q.2‖ ^ 6)⁻¹ := by
      rw [Real.rpow_neg hnorm_pos.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hrhs : r ^ (-6 : ℝ) = (r ^ 6)⁻¹ := by
      rw [Real.rpow_neg hr.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hlhs, hrhs]
    have hprod_eq : prodInvSq p = (((p.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2)⁻¹ := by
      unfold prodInvSq invSqZ
      rw [mul_inv, mul_inv, mul_assoc]
    rw [hprod_eq]
    have hkey : r ^ 6 * (((p.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.2.natAbs : ℝ) + 1) ^ 2) ≤ (12 ^ 3 * 64) * ‖hcpPoint γ q.1 q.2‖ ^ 6 := by
      calc r ^ 6 * (((p.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.1.natAbs : ℝ) + 1) ^ 2 *
            ((p.2.2.natAbs : ℝ) + 1) ^ 2)
          ≤ r ^ 6 * (64 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left hcoord (by positivity)
        _ = (12 ^ 3 * 64) * (r ^ 2 / 12 * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 +
            (p.2.2 : ℝ) ^ 2)) ^ 3 := by ring
        _ ≤ (12 ^ 3 * 64) * (‖hcpPoint γ q.1 q.2‖ ^ 2) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow6 (by positivity)
        _ = (12 ^ 3 * 64) * ‖hcpPoint γ q.1 q.2‖ ^ 6 := by ring
    have h6pos : 0 < ‖hcpPoint γ q.1 q.2‖ ^ 6 := by positivity
    rw [show (r ^ 6)⁻¹ * (12 ^ 3 * 64) * (((p.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2)⁻¹ =
      (12 ^ 3 * 64) / (r ^ 6 * (((p.1.natAbs : ℝ) + 1) ^ 2 *
        ((p.2.1.natAbs : ℝ) + 1) ^ 2 * ((p.2.2.natAbs : ℝ) + 1) ^ 2)) by field_simp]
    rw [inv_eq_one_div, div_le_div_iff₀ h6pos (by positivity)]
    linarith [hkey]

noncomputable def g0 : ℝ := Real.sqrt (8 / 3)

lemma g0_pos : 0 < g0 := Real.sqrt_pos.mpr (by norm_num)

lemma g0_sq : g0 ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)

def form (q : (ℤ × ℤ × ℤ) × Bool) : ℤ :=
  3 * (hcpCoord q).1 ^ 2 + (hcpCoord q).2.1 ^ 2 + 8 * (hcpCoord q).2.2 ^ 2

lemma norm_sq_g0 (q : (ℤ × ℤ × ℤ) × Bool) :
    ‖hcpPoint g0 q.1 q.2‖ ^ 2 = (form q : ℝ) / 12 := by
  rw [hcpPoint_norm_sq, g0_sq]
  unfold form
  push_cast
  ring

lemma sq_ge_one {z : ℤ} (h : z ≠ 0) : 1 ≤ z ^ 2 := by
  have := sq_pos_of_ne_zero h
  omega

lemma sq_ge_four {z : ℤ} (h : 2 ≤ z ∨ z ≤ -2) : 4 ≤ z ^ 2 := by
  rcases h with h | h <;> nlinarith

lemma form_ge (q : (ℤ × ℤ × ℤ) × Bool) (hq : q ≠ ((0, 0, 0), false)) : 12 ≤ form q := by
  rcases q with ⟨⟨a, b, c⟩, t⟩
  cases t
  · simp only [form, hcpCoord, Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · have ha : a ≠ 0 := by
          rintro rfl
          exact hq (by simp [hb, hc])
        subst hb hc
        nlinarith [sq_ge_one ha]
      · by_cases hu : 2 * a + b = 0
        · have h2 : 4 ≤ b ^ 2 := sq_ge_four (by omega)
          nlinarith [sq_nonneg (2 * a + b), sq_nonneg c]
        · nlinarith [sq_ge_one hu, sq_ge_one hb, sq_nonneg c]
    · nlinarith [sq_ge_one hc, sq_nonneg (2 * a + b), sq_nonneg b]
  · simp only [form, hcpCoord, ↓reduceIte]
    have hw : 1 ≤ (2 * c + 1) ^ 2 := sq_ge_one (by omega)
    by_cases hu : 2 * a + b + 1 = 0
    · have hv : 4 ≤ (3 * b + 1) ^ 2 := sq_ge_four (by omega)
      nlinarith [sq_nonneg (2 * a + b + 1)]
    · have hv : 1 ≤ (3 * b + 1) ^ 2 := sq_ge_one (by omega)
      nlinarith [sq_ge_one hu]

lemma one_le_norm (q : (ℤ × ℤ × ℤ) × Bool) (hq : q ≠ ((0, 0, 0), false)) :
    1 ≤ ‖hcpPoint g0 q.1 q.2‖ := by
  have h := norm_sq_g0 q
  have h12 : (12 : ℝ) ≤ (form q : ℝ) := by exact_mod_cast form_ge q hq
  nlinarith [norm_nonneg (hcpPoint g0 q.1 q.2)]

noncomputable def term (s : ℝ) (q : (ℤ × ℤ × ℤ) × Bool) : ℝ :=
  if q = ((0, 0, 0), false) then 0 else ‖hcpPoint g0 q.1 q.2‖ ^ (-s)

lemma term_nonneg (s : ℝ) (q : (ℤ × ℤ × ℤ) × Bool) : 0 ≤ term s q := by
  unfold term
  split_ifs <;> positivity

lemma summable_six : Summable (term 6) :=
  Summable.of_nonneg_of_le (term_nonneg 6) (term_le_prodInvSq g0 g0_pos)
    ((prodInvSq_summable.comp_injective hcpCoord_injective).mul_left _)

lemma twelve_le_six (q : (ℤ × ℤ × ℤ) × Bool) : term 12 q ≤ term 6 q := by
  unfold term
  split_ifs with hq
  · exact le_rfl
  · exact Real.rpow_le_rpow_of_exponent_le (one_le_norm q hq) (by norm_num)

lemma summable_twelve : Summable (term 12) :=
  Summable.of_nonneg_of_le (term_nonneg 12) twelve_le_six summable_six

def shell : Finset ((ℤ × ℤ × ℤ) × Bool) :=
  {((1, 0, 0), false), ((-1, 0, 0), false), ((0, 1, 0), false), ((0, -1, 0), false),
   ((1, -1, 0), false), ((-1, 1, 0), false), ((0, 0, 0), true), ((-1, 0, 0), true),
   ((0, -1, 0), true), ((0, 0, -1), true), ((-1, 0, -1), true), ((0, -1, -1), true)}

lemma shell_card : shell.card = 12 := by decide

lemma shell_form : ∀ q ∈ shell, q ≠ ((0, 0, 0), false) ∧ form q = 12 := by decide

lemma term_shell (s : ℝ) (q : (ℤ × ℤ × ℤ) × Bool) (hq : q ∈ shell) : term s q = 1 := by
  obtain ⟨h0, h12⟩ := shell_form q hq
  have h := norm_sq_g0 q
  rw [h12] at h
  have h1 : ‖hcpPoint g0 q.1 q.2‖ = 1 := by
    have h2 : ‖hcpPoint g0 q.1 q.2‖ ^ 2 = 1 := by rw [h]; norm_num
    nlinarith [norm_nonneg (hcpPoint g0 q.1 q.2)]
  unfold term
  rw [if_neg h0, h1, Real.one_rpow]

lemma twelve_le_tsum (s : ℝ) (hs : Summable (term s)) : 12 ≤ ∑' q, term s q := by
  have h := hs.sum_le_tsum shell (fun q _ => term_nonneg s q)
  rw [Finset.sum_congr rfl (term_shell s), Finset.sum_const, shell_card] at h
  simpa using h

lemma ratio_ge : 6 ≤ latticeSum 6 g0 ^ 2 / (2 * latticeSum 12 g0) := by
  have e6 : latticeSum 6 g0 = ∑' q, term 6 q := rfl
  have e12 : latticeSum 12 g0 = ∑' q, term 12 q := rfl
  have h6 := twelve_le_tsum 6 summable_six
  have h12 := twelve_le_tsum 12 summable_twelve
  have hle : ∑' q, term 12 q ≤ ∑' q, term 6 q :=
    summable_twelve.tsum_le_tsum twelve_le_six summable_six
  rw [e6, e12, le_div_iff₀ (by linarith)]
  nlinarith

lemma pair_count (N : ℕ) (hN : N ≤ 12) : ∑ i : Fin N, (Finset.Ioi i).card ≤ 6 * N := by
  interval_cases N <;> decide

lemma sum_le (N : ℕ) (hN : N ≤ 12) (x : Fin N → E3)
    (h : (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 12)⁻¹) =
      (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹)) :
    (∑ i, ∑ j ∈ Finset.Ioi i, ((dist (x i) (x j)) ^ 6)⁻¹) ≤ 6 * (N : ℝ) := by
  have hp : (∑ i, ∑ j ∈ Finset.Ioi i,
      (2 * ((dist (x i) (x j)) ^ 6)⁻¹ - ((dist (x i) (x j)) ^ 12)⁻¹)) ≤
      ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have e : ((dist (x i) (x j)) ^ 12)⁻¹ = (((dist (x i) (x j)) ^ 6)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
    rw [e]
    nlinarith [sq_nonneg (((dist (x i) (x j)) ^ 6)⁻¹ - 1)]
  have hc : (∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) ≤ 6 * (N : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast pair_count N hN
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hp
  linarith

end LJSmall

theorem OMA.solution : OMA.R_lennard_jones_space_ground_state_hcp_R4.H1 := by
  intro N _ hN x _ h
  refine ⟨LJSmall.g0, LJSmall.g0_pos, ?_⟩
  have h1 := LJSmall.sum_le N hN x h
  have h2 := mul_le_mul_of_nonneg_left LJSmall.ratio_ge (Nat.cast_nonneg (α := ℝ) N)
  linarith
