import OMAStatements.S_mo_352615
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section

open Polynomial Filter Topology Set

/-- Just to the right of a radius `ρ` about `1`, a polynomial's norm is a monomial in the radius. -/
private theorem norm_eval_monomial {K : Type*} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]
    (ρ : ℝ) (Q : K[X]) : ∃ (k : ℕ) (C : ℝ),
    ∀ᶠ z in comap (‖· - 1‖) (𝓝[>] ρ), ‖Q.eval z‖ = C * ‖z - 1‖ ^ k := by
  have hQ : Q ∈ Submonoid.closure _ := IsAlgClosed.splits Q
  induction hQ using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨0, ‖a‖, by simp⟩
    have hz (z : K) (h : ‖z - 1‖ ≠ ‖a + 1‖) :
        ‖(X + C a).eval z‖ = max ‖z - 1‖ ‖a + 1‖ := by
      rw [← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h,
        sub_add_add_cancel, eval_add, eval_X, eval_C]
    by_cases ha : ‖a + 1‖ ≤ ρ
    · refine ⟨1, 1, (eventually_mem_nhdsWithin.comap _).mono fun z h => ?_⟩
      have := ha.trans_lt h
      rw [hz z this.ne', max_eq_left this.le, pow_one, one_mul]
    · refine ⟨0, ‖a + 1‖,
        (Eventually.comap (Ioo_mem_nhdsGT (not_le.1 ha)) _).mono fun z h => ?_⟩
      rw [hz z h.2.ne, max_eq_right h.2.le, pow_zero, mul_one]
  | one => exact ⟨0, 1, by simp⟩
  | mul f g _ _ hf hg =>
    obtain ⟨k, C, hf⟩ := hf
    obtain ⟨l, D, hg⟩ := hg
    exact ⟨k + l, C * D, (hf.and hg).mono fun z h => by
      rw [eval_mul, norm_mul, h.1, h.2, pow_add, mul_mul_mul_comm]⟩

/-- There is no continuation for `p = 2`: the single linear factor `X + 1` of the cyclotomic
polynomial makes the two radius exponents differ in parity. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352615.main) := by
  intro h
  obtain ⟨D, F, _, _, _, _, _, _, _, _, _, _, _, _, hconn, happ, hbranch, _, _, _, hteich, _⟩ :=
    h 2
  have h1 : (1 : PadicAlgCl 2) ∈ D := (hteich 1 ⟨1, one_pos, one_pow _⟩).1
  have h0 : (0 : PadicAlgCl 2) ∈ D := (hteich 0 ⟨1, one_pos, by simp⟩).1
  have hρ : ‖(2 : PadicComplex 2)‖ < 1 := by
    rw [← map_ofNat (algebraMap ℚ_[2] (PadicComplex 2)) 2, norm_algebraMap']
    exact_mod_cast Padic.norm_p_lt_one (p := 2)
  have hn (x : PadicAlgCl 2) : ‖(x : PadicComplex 2) - 1‖ = ‖x - 1‖ :=
    mod_cast PadicComplex.norm_extends 2 (x - 1)
  have hrad : Icc (0 : ℝ) 1 ⊆ closure ((fun x => ‖x - 1‖) '' D) :=
    (hconn 1 h1).out (subset_closure ⟨1, h1, by simp⟩) (subset_closure ⟨0, h0, by simp⟩)
  obtain ⟨A, B, -, hAB⟩ := happ (1 / 2) (by norm_num)
  obtain ⟨a, C, hA⟩ := norm_eval_monomial ‖(2 : PadicComplex 2)‖ A
  obtain ⟨b, E, hB⟩ := norm_eval_monomial ‖(2 : PadicComplex 2)‖ B
  obtain ⟨u, hu, hU⟩ := ((nhdsGT_basis _).comap _).eventually_iff.1 (hA.and hB)
  have pt (t : ℝ) (h2 : ‖(2 : PadicComplex 2)‖ < t) (ht : t ≤ min u 1) :
      ∃ s ∈ Ioo ‖(2 : PadicComplex 2)‖ t,
        s * (C * s ^ a) ^ 2 = (E * s ^ b) ^ 2 ∧ E * s ^ b ≠ 0 := by
    obtain ⟨m, hm⟩ := exists_between h2
    obtain ⟨_, hs, x, hx, rfl⟩ := mem_closure_iff.1 (hrad ⟨(norm_nonneg _).trans hm.1.le,
      hm.2.le.trans (ht.trans (min_le_right _ _))⟩) _ isOpen_Ioo hm
    refine ⟨_, hs, ?_⟩
    obtain ⟨hBx, hq⟩ := hAB x hx
    simp only [← hn] at hs ⊢
    obtain ⟨hAz, hBz⟩ := hU ⟨hs.1, hs.2.trans_le (ht.trans (min_le_left _ _))⟩
    have hf := congrArg norm (hbranch x hx)
    have hc : ‖(x : PadicComplex 2) + 1‖ = ‖(x : PadicComplex 2) - 1‖ := by
      rw [← sub_add_add_cancel (x : PadicComplex 2) 1 1, one_add_one_eq_two,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.1.ne', max_eq_left hs.1.le]
    simp [cyclotomic_two, hc] at hf
    have hF : 1 ≤ ‖F x‖ := (one_le_sq_iff₀ (norm_nonneg _)).1 <| hf.ge.trans <|
      mul_le_of_le_one_left (sq_nonneg _) (hs.2.le.trans (ht.trans (min_le_right _ _)))
    have hlt := hq.trans_le (show 1 / 2 ≤ ‖F x‖ by linarith)
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (x := A.eval (x : PadicComplex 2) / B.eval (x : PadicComplex 2) - F x) (y := F x) hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le, norm_div, div_eq_iff (norm_ne_zero_iff.2 hBx),
      hAz, hBz] at e
    exact ⟨by rw [e, mul_pow, ← mul_assoc, hf, one_mul], hBz ▸ norm_ne_zero_iff.2 hBx⟩
  obtain ⟨s, hs, e1, n1⟩ := pt _ (lt_min hu hρ) le_rfl
  obtain ⟨t, ht, e2, -⟩ := pt s hs.1 hs.2.le
  have hs0 : 0 < s := (norm_nonneg _).trans_lt hs.1
  have : (t / s) ^ (2 * a + 1) = (t / s) ^ (2 * b) := by
    rw [div_pow, div_pow, div_eq_div_iff (by positivity) (by positivity)]
    apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul n1))
    linear_combination s ^ (2 * a + 1) * e2 - t ^ (2 * a + 1) * e1
  have := pow_right_injective₀ (div_pos ((norm_nonneg _).trans_lt ht.1) hs0)
    ((div_lt_one hs0).2 ht.2).ne this
  omega

end
