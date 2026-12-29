import OMAStatements.S_mo_292426
import Mathlib

namespace OMA_Helpers
open WeierstrassCurve WeierstrassCurve.Affine

lemma rank_prod_int (M N : Type) [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  have h := LinearMap.rank_range_add_rank_ker (LinearMap.fst ℤ M N)
  rw [← LinearMap.range_inr, rank_range_of_surjective _ LinearMap.fst_surjective,
    ← (LinearEquiv.ofInjective (LinearMap.inr ℤ M N) LinearMap.inr_injective).rank_eq] at h
  exact h.symm

lemma rank_pow (M : Type) [AddCommGroup M] (g : ℕ) :
    Module.rank ℤ (Fin g → M) = g * Module.rank ℤ M := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consLinearEquiv ℤ (fun _ : Fin (n+1) => M)).rank_eq, rank_prod_int, ih]
    push_cast
    ring

/-- y^2 = x^3 - 4 B x + B -/
def C (B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -4 * B, B⟩

def Good (B : ℤ) (k : ℕ) (P : (C B).toAffine.Point) : Prop :=
  ∃ (x y : ℚ) (h : (C B).toAffine.Nonsingular x y) (u w : ℤ), P = Point.some x y h ∧
    Odd u ∧ Odd w ∧ x * (4 ^ (k + 1) * w) = u

lemma good_double (B : ℤ) (k : ℕ) (P : (C B).toAffine.Point) (hP : Good B k P) :
    Good B (k + 1) (P + P) := by
  obtain ⟨x, y, h, u, w, rfl, hu, hw, hx⟩ := hP
  have heq : y ^ 2 = x ^ 3 - 4 * B * x + B := by
    have := ((C B).toAffine.equation_iff x y).1 h.1
    simp only [C] at this
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 4 ^ (k + 1) * w := ⟨_, rfl⟩
  have hdq : (d : ℚ) = 4 ^ (k + 1) * w := by rw [hd]; push_cast; ring
  rw [← hdq] at hx
  have hde : Even d := by
    rw [hd, pow_succ]
    exact ⟨4 ^ k * 2 * w, by ring⟩
  have hW : Odd (u ^ 3 - 4 * B * u * d ^ 2 + B * d ^ 3) := by
    obtain ⟨e, he⟩ := hde
    have h3 : Odd (u ^ 3) := hu.pow
    have : Even (- 4 * B * u * d ^ 2 + B * d ^ 3) :=
      ⟨- 2 * B * u * d ^ 2 + B * d ^ 2 * e, by rw [show d ^ 3 = d ^ 2 * d by ring]; nth_rw 3 [he]; ring⟩
    have := h3.add_even this
    convert this using 1
    ring
  have hU : Odd (u ^ 4 + 8 * B * u ^ 2 * d ^ 2 - 8 * B * u * d ^ 3 + 16 * B ^ 2 * d ^ 4) := by
    have h3 : Odd (u ^ 4) := hu.pow
    have : Even (8 * B * u ^ 2 * d ^ 2 - 8 * B * u * d ^ 3 + 16 * B ^ 2 * d ^ 4) :=
      ⟨4 * B * u ^ 2 * d ^ 2 - 4 * B * u * d ^ 3 + 8 * B ^ 2 * d ^ 4, by ring⟩
    have := h3.add_even this
    convert this using 1
    ring
  have hWq : ((u ^ 3 - 4 * B * u * d ^ 2 + B * d ^ 3 : ℤ) : ℚ) = y ^ 2 * d ^ 3 := by
    push_cast
    rw [heq, ← hx]
    ring
  have hy : y ≠ 0 := by
    rintro rfl
    have h0 : ((u ^ 3 - 4 * B * u * d ^ 2 + B * d ^ 3 : ℤ) : ℚ) = 0 := by rw [hWq]; ring
    have h1 := Int.cast_eq_zero.1 h0
    rw [h1] at hW
    exact absurd hW (by decide)
  have hne : y ≠ (C B).toAffine.negY x y := by
    simp only [Affine.negY, C]
    intro h
    apply hy
    linarith
  refine ⟨_, _, _, _, _, Point.add_self_of_Y_ne hne, hU, hw.mul hW, ?_⟩
  rw [slope_of_Y_ne rfl hne]
  have e : (4 : ℚ) ^ (k + 1 + 1) * ((w * (u ^ 3 - 4 * B * u * d ^ 2 + B * d ^ 3) : ℤ) : ℚ)
      = 4 * d * (y ^ 2 * d ^ 3) := by
    rw [Int.cast_mul, hWq, hdq]
    ring
  rw [e]
  simp only [Affine.addX, Affine.negY, C]
  push_cast
  rw [← hx]
  have h2 : y - (-y - 0 * x - 0) = 2 * y := by ring
  rw [h2]
  field_simp
  have h4 : y ^ 2 = x ^ 3 - 4 * B * x + B := heq
  linear_combination (-32 * x * d ^ 4) * h4

lemma good_pow (B : ℤ) (P : (C B).toAffine.Point) (hP : Good B 0 P) (k : ℕ) :
    Good B k (2 ^ k • P) := by
  induction k with
  | zero => simpa using hP
  | succ n ih =>
    have := good_double B n _ ih
    rwa [← two_nsmul, ← mul_nsmul, ← pow_succ] at this

lemma good_lt (B : ℤ) (P : (C B).toAffine.Point) (k l : ℕ) (hkl : k < l) (h1 : Good B k P)
    (h2 : Good B l P) : False := by
  obtain ⟨x, y, h, u, w, rfl, hu, hw, hx⟩ := h1
  obtain ⟨x', y', h', u', w', he, hu', hw', hx'⟩ := h2
  obtain ⟨rfl, rfl⟩ := (Point.some.injEq ..).mp he
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkl
  have : ((u * (4 ^ (m + 1) * w') : ℤ) : ℚ) = ((u' * w : ℤ) : ℚ) := by
    push_cast
    rw [← hx, ← hx']
    ring
  have h3 := Int.cast_injective this
  have h4 : Odd (u' * w) := hu'.mul hw
  rw [← h3, ← Int.not_even_iff_odd] at h4
  exact h4 ⟨u * (4 ^ m * 2 * w'), by ring⟩

lemma rank_pos_C (B : ℤ) : 1 ≤ Module.rank ℤ (C B).toAffine.Point := by
  rw [Cardinal.one_le_iff_ne_zero, Ne, rank_eq_zero_iff]
  intro H
  have hns : (C B).toAffine.Nonsingular (1/4) (1/8) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    simp only [C]
    refine ⟨by ring, Or.inr (by norm_num)⟩
  obtain ⟨a, ha, hP⟩ := H (Point.some _ _ hns)
  have hg : Good B 0 (Point.some _ _ hns) :=
    ⟨_, _, hns, 1, 1, rfl, by decide, by decide, by norm_num⟩
  have hf : IsOfFinAddOrder (Point.some _ _ hns) := isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, ha, hP⟩
  have hfin := finite_multiples.2 hf
  have hinj : Function.Injective (fun k : ℕ => 2 ^ k • Point.some _ _ hns) := by
    intro k l hkl
    have h1 := good_pow B _ hg k
    have h2 := good_pow B _ hg l
    simp only at hkl
    rcases lt_trichotomy k l with h | h | h
    · rw [hkl] at h1
      exact (good_lt B _ k l h h1 h2).elim
    · exact h
    · rw [hkl] at h1
      exact (good_lt B _ l k h h2 h1).elim
  refine (Set.infinite_range_of_injective hinj) (hfin.subset ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨2 ^ k, rfl⟩

lemma ne27 (B : ℤ) : (256 * B - 27 : ℚ) ≠ 0 := by
  intro h
  have : (256 * B - 27 : ℤ) = 0 := by exact_mod_cast h
  omega

lemma disc (B : ℤ) : (C B).Δ = 16 * B ^ 2 * (256 * B - 27) := by
  simp only [WeierstrassCurve.Δ, C, b₂, b₄, b₆, b₈]
  ring

lemma ell (B : ℤ) (hB : B ≠ 0) : (C B).IsElliptic := by
  constructor
  rw [disc, isUnit_iff_ne_zero]
  have : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  exact mul_ne_zero (by positivity) (ne27 B)

lemma j_eq (B : ℤ) (hB : B ≠ 0) [(C B).IsElliptic] :
    (C B).j = 1728 * 256 * B / (256 * B - 27) := by
  have h1 : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have h2 := ne27 B
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', disc]
  simp only [c₄, C, b₂, b₄]
  field_simp
  ring

lemma inf_j : {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ 1 ≤ Module.rank ℤ E.toAffine.Point}.Infinite := by
  have hinj : Function.Injective
      (fun n : ℕ => (1728 * 256 * ((n + 1 : ℤ) : ℚ) / (256 * ((n + 1 : ℤ) : ℚ) - 27))) := by
    intro m n h
    have h1 := ne27 (m + 1)
    have h2 := ne27 (n + 1)
    simp only at h
    rw [div_eq_div_iff h1 h2] at h
    push_cast at h
    have : (m : ℚ) = n := by linarith
    exact_mod_cast this
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  have h0 : (n + 1 : ℤ) ≠ 0 := by omega
  haveI := ell _ h0
  exact ⟨C (n + 1), this, j_eq _ h0, rank_pos_C _⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_292426.main := by
  have h1 : ∀ (E : WeierstrassCurve ℚ) (g : ℕ),
      OMA.S_mo_292426.powerRank E g = g * Module.rank ℤ E.toAffine.Point :=
    fun E g => OMA_Helpers.rank_pow _ g
  have h3 : ∀ g : ℕ, {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ (g : Cardinal) ≤ OMA.S_mo_292426.powerRank E g}.Infinite := by
    intro g
    refine OMA_Helpers.inf_j.mono ?_
    rintro j ⟨E, hE, hj, hr⟩
    refine ⟨E, hE, hj, ?_⟩
    rw [h1]
    exact le_mul_of_one_le_right zero_le hr
  refine ⟨h1, OMA_Helpers.inf_j, h3, ?_⟩
  intro g N hfin
  by_contra hlt
  refine h3 g (hfin.subset ?_)
  rintro j ⟨E, hE, hj, hr⟩
  exact ⟨E, hE, hj, lt_of_lt_of_le (by exact_mod_cast not_le.1 hlt) hr⟩
