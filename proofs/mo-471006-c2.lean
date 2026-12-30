import OMAStatements.S_mo_471006_c2

namespace OMA.P_mo_471006_c2

open Polynomial OMA.S_mo_471006_c2

/-- `q 0 = X - 2`, `q (n+1) = (q n)^2 - 2`: shifted Chebyshev polynomials. -/
noncomputable def q : ℕ → ℤ[X]
  | 0 => X - C 2
  | n + 1 => q n ^ 2 - C 2

lemma q_monic_deg (n : ℕ) : (q n).Monic ∧ (q n).natDegree = 2 ^ n := by
  induction n with
  | zero => exact ⟨monic_X_sub_C _, by simp only [q, natDegree_X_sub_C, pow_zero]⟩
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have h2 : (q n ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [hm.natDegree_pow, hd, pow_succ, mul_comm]
    have hpos : 0 < (q n ^ 2).natDegree := by rw [h2]; positivity
    constructor
    · refine (hm.pow 2).sub_of_left (lt_of_le_of_lt degree_C_le ?_)
      exact natDegree_pos_iff_degree_pos.mp hpos
    · simp only [q]
      rw [natDegree_sub_C, h2]

lemma q_mod (n : ℕ) : (q n).map (Int.castRingHom (ZMod 2)) = X ^ (2 ^ n) := by
  have h : (Int.castRingHom (ZMod 2)) 2 = 0 := by decide
  induction n with
  | zero => simp only [q, Polynomial.map_sub, map_X, map_C, h, C_0, sub_zero, pow_zero, pow_one]
  | succ n ih =>
    simp only [q, Polynomial.map_sub, Polynomial.map_pow, map_C, h, C_0, sub_zero, ih]
    rw [← pow_mul, pow_succ]

lemma q_zero (n : ℕ) : (q (n + 1)).coeff 0 = 2 := by
  induction n with
  | zero => simp [q, coeff_zero_eq_eval_zero]
  | succ n ih =>
    rw [coeff_zero_eq_eval_zero] at ih ⊢
    rw [q, eval_sub, eval_pow, ih, eval_C]; norm_num

lemma q_irr (n : ℕ) : Irreducible (q (n + 1)) := by
  obtain ⟨hm, hd⟩ := q_monic_deg (n + 1)
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {(2 : ℤ)}) ⟨?_, ?_, ?_⟩ hp hm.isPrimitive ?_
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro k hk
    rw [Ideal.mem_span_singleton]
    have h := congrArg (fun p => p.coeff k) (q_mod (n + 1))
    simp only [coeff_map, coeff_X_pow] at h
    rw [if_neg (by omega)] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  · rw [q_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; decide
  · rw [hd]; positivity

/-- The real polynomial. -/
noncomputable def r (n : ℕ) : ℝ[X] := (q n).map (Int.castRingHom ℝ)

lemma r_zero : r 0 = X - C 2 := by
  simp [r, q, (map_ofNat C 2 : (C (2 : ℝ) : ℝ[X]) = 2)]

lemma r_succ (n : ℕ) : r (n + 1) = r n ^ 2 - C 2 := by
  simp [r, q, (map_ofNat C 2 : (C (2 : ℝ) : ℝ[X]) = 2)]

lemma r_ne (n : ℕ) (c : ℝ) : r n - C c ≠ 0 := by
  intro h
  have h1 : (r n - C c).natDegree = 2 ^ n := by
    rw [natDegree_sub_C, r, (q_monic_deg n).1.natDegree_map, (q_monic_deg n).2]
  rw [h, natDegree_zero] at h1
  have : 0 < 2 ^ n := by positivity
  omega

lemma r_main (n : ℕ) : ∀ c : ℝ, -2 < c → c < 2 →
    (r n - C c).Splits ∧ (∀ x ∈ (r n - C c).roots, 0 < x ∧ x < 4) ∧
    (r n - C c).roots.sum = 2 * 2 ^ n + (if n = 0 then c else 0) := by
  induction n with
  | zero =>
    intro c h1 h2
    have e : r 0 - C c = X - C (2 + c) := by rw [r_zero, C_add]; ring
    rw [e]
    refine ⟨Splits.X_sub_C _, ?_, ?_⟩
    · intro x hx
      rw [roots_X_sub_C, Multiset.mem_singleton] at hx
      constructor <;> linarith
    · rw [roots_X_sub_C, Multiset.sum_singleton]; simp
  | succ n ih =>
    intro c h1 h2
    set s := Real.sqrt (2 + c) with hs
    have hss : s ^ 2 = 2 + c := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s < 2 := by nlinarith
    have e : r (n + 1) - C c = (r n - C s) * (r n - C (-s)) := by
      have : (C (s ^ 2) : ℝ[X]) = C (2 + c) := by rw [hss]
      rw [C_pow, C_add] at this
      rw [r_succ, C_neg]
      linear_combination this
    obtain ⟨a1, a2, a3⟩ := ih s (by linarith) hs2
    obtain ⟨b1, b2, b3⟩ := ih (-s) (by linarith) (by linarith)
    have hne := mul_ne_zero (r_ne n s) (r_ne n (-s))
    rw [e]
    refine ⟨a1.mul b1, ?_, ?_⟩
    · intro x hx
      rw [roots_mul hne, Multiset.mem_add] at hx
      exact hx.elim (a2 x) (b2 x)
    · rw [roots_mul hne, Multiset.sum_add, a3, b3, pow_succ, if_neg (Nat.succ_ne_zero n)]
      split_ifs <;> ring

lemma q_mem (n : ℕ) : q (n + 1) ∈ P 4 2 := by
  obtain ⟨hm, hd⟩ := q_monic_deg (n + 1)
  obtain ⟨h1, h2, h3⟩ := r_main (n + 1) 0 (by norm_num) (by norm_num)
  rw [C_0, sub_zero] at h1 h2 h3
  refine ⟨hm, q_irr n, h1, h2, ?_⟩
  change (r (n + 1)).roots.sum / _ = _
  rw [h3, hd, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp
  ring

end OMA.P_mo_471006_c2

open OMA.P_mo_471006_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471006_c2.main) := by
  intro h
  refine Set.infinite_of_injective_forall_mem (f := fun n => q (n + 1)) ?_ q_mem
    (h 4 2 (by norm_num) (by norm_num))
  intro a b hab
  have h1 := congrArg Polynomial.natDegree hab
  simp only [(q_monic_deg _).2] at h1
  have := Nat.pow_right_injective (le_refl 2) h1
  omega
