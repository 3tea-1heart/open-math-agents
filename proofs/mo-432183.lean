import OMAStatements.S_mo_432183
import Mathlib

/-!
# Prescribing the rational points of a hyperelliptic curve

Original problem: https://mathoverflow.net/questions/432183
Contribution by FelixGraeber, assisted by OpenAI Codex.

Fermat's theorem for cubes restricts the rational fibers of 3v²=4u³−1.
A cubic polynomial pencil and its Wronskian then produce squarefree
hyperelliptic pullbacks with prescribed ordinates and branch points.
Related work by Katerina Santicola, https://doi.org/10.1007/s40993-026-00783-6,
uses a variable superelliptic exponent and a change of coordinates.
-/

namespace FelixHyper
open Polynomial

/-- If singular roots of a family only occur at zeros of the Wronskian of `Q` and `M`,
then every infinite set of parameters contains a separable member. -/
private lemma pick (F : ℚ → ℚ[X]) (Q M : ℚ[X]) (hcop : IsCoprime Q M) (hm : 0 < M.natDegree)
    (S : Set ℚ) (hS : S.Infinite) (hf : ∀ z : ℂ, {c : ℚ | aeval z (F c) = 0}.Finite)
    (h : ∀ c : ℚ, c ≠ 0 → ∀ z : ℂ, aeval z (F c) = 0 → aeval z (derivative (F c)) = 0 →
      aeval z (derivative Q * M - Q * derivative M) = 0) :
    ∃ c ∈ S, (F c).Separable := by
  have hW : derivative Q * M - Q * derivative M ≠ 0 := fun he =>
    hm.ne' (derivative_eq_zero.mp
      (hcop.wronskian_eq_zero_iff.mp (by rw [wronskian]; linear_combination -he)).2)
  obtain ⟨c, hc, hn⟩ := (hS.sdiff ((((derivative Q * M - Q * derivative M).rootSet_finite ℂ).biUnion
    fun z _ => hf z).insert 0)).nonempty
  refine ⟨c, hc, (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr fun z => ?_⟩
  by_contra hz
  simp only [not_or, not_not] at hz
  exact hn (.inr (Set.mem_biUnion
    ((mem_rootSet_of_ne hW).mpr (h c (fun h0 => hn (.inl h0)) z hz.1 hz.2)) hz.1))

private lemma nodal_zero (s : Finset ℚ) (x : ℚ) : (Lagrange.nodal s id).eval x = 0 ↔ x ∈ s := by
  simp [Lagrange.eval_nodal, Finset.prod_eq_zero_iff, sub_eq_zero]

private lemma nodal_coprime (s : Finset ℚ) (H : ℚ[X]) (hn : ∀ x ∈ s, H.eval x ≠ 0) :
    IsCoprime (Lagrange.nodal s id) H :=
  IsCoprime.prod_left fun i hi =>
    ((irreducible_X_sub_C i).isCoprime_or_dvd H).resolve_right (mt dvd_iff_isRoot.mp (hn i hi))

/-- Strictly positive, squarefree interpolation over the rational numbers. -/
theorem positive_interp (D : Finset ℚ) (h : ℚ → ℚ) (hh : ∀ x ∈ D, 0 < h x) :
    ∃ H : ℚ[X], H.Separable ∧ (∀ x : ℚ, 0 < H.eval x) ∧ ∀ x ∈ D, H.eval x = h x := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨1, separable_one, by simp, by simp⟩
  let Q := ∑ x ∈ D, C (h x) * Lagrange.basis D id x ^ 2
  let M := Lagrange.nodal D id ^ 2
  have node (y : ℚ) (hy : y ∈ D) : Q.eval y = h y := by
    rw [eval_finsetSum, Finset.sum_eq_single_of_mem y hy fun j _ hj => ?_]
    · simp [show (Lagrange.basis D id y).eval y = 1 from
        Lagrange.eval_basis_self Function.injective_id.injOn hy]
    · simp [show (Lagrange.basis D id j).eval y = 0 from Lagrange.eval_basis_of_ne (v := id) hj hy]
  have hcop : IsCoprime Q M :=
    (nodal_coprime D Q fun y hy => node y hy ▸ (hh y hy).ne').symm.pow_right
  obtain ⟨c, hc, hs⟩ := pick (fun c => Q + C c * M) Q M hcop (by simp [M, natDegree_pow, hD.card_pos])
    _ (Set.Ioi_infinite 0)
    (fun z => ((finite_setOfPred_isRoot (p := C (aeval z Q) + X * C (aeval z M)) fun h => by
        have h0 := congrArg (eval 0) h
        have h1 := congrArg (eval 1) h
        simp at h0 h1
        simp [h0] at h1
        exact ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ Q M).mp hcop z).elim
          (· h0) (· h1)).preimage Rat.cast_injective.injOn).subset fun c hc => by simp at hc ⊢; linear_combination hc)
    (fun c _ z hz hd => by
      simp at hz hd ⊢
      linear_combination aeval z M * hd - aeval z (derivative M) * hz)
  refine ⟨_, hs, fun y => ?_, fun y hy => by simp [M, node y hy, (nodal_zero D y).2 hy]⟩
  have qpos : 0 ≤ Q.eval y := by
    rw [eval_finsetSum]
    exact Finset.sum_nonneg fun j hj => by simpa using mul_nonneg (hh j hj).le (sq_nonneg _)
  by_cases hy : y ∈ D
  · simpa [M, node y hy, (nodal_zero D y).2 hy] using hh y hy
  · have := mt (nodal_zero D y).1 hy
    have : 0 < c := hc
    simp [M]
    positivity

private lemma degree_facts (A B T : ℚ[X]) (ha : A ≠ 0) (hb : 0 < B.natDegree) (ht : T.Monic) :
    let Q := A * B ^ 2
    let M := T ^ 2 * (Q ^ 3 + 2)
    0 < M.natDegree ∧ ∀ c < 0, let f := C (1/3 : ℚ) * (A * (4 * (Q + C c * M) ^ 3 - Q ^ 3))
      6 ≤ f.natDegree ∧ Even f.natDegree ∧ f.leadingCoeff < 0 := by
  intro Q M
  have hB := ne_zero_of_natDegree_gt hb
  have hq : Q.natDegree = A.natDegree + 2 * B.natDegree := by
    rw [natDegree_mul ha (pow_ne_zero _ hB), natDegree_pow]
  have h2 : (2 : ℚ[X]).natDegree < (Q ^ 3).natDegree := by simp [natDegree_pow, hq]; omega
  have hn := natDegree_add_eq_left_of_natDegree_lt h2
  have hm : M.natDegree = 2 * T.natDegree + 3 * Q.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ ht.ne_zero) (ne_zero_of_natDegree_gt (hn ▸ h2)), hn,
      natDegree_pow, natDegree_pow]
  have hmc : M.leadingCoeff = Q.leadingCoeff ^ 3 := by
    simp [M, ht.leadingCoeff, leadingCoeff_add_of_degree_lt' (degree_lt_degree h2)]
  refine ⟨by omega, fun c hc => ?_⟩
  have hl : Q.natDegree < (C c * M).natDegree := by rw [natDegree_C_mul hc.ne]; omega
  have hp : (Q + C c * M).natDegree = M.natDegree := by
    rw [natDegree_add_eq_right_of_natDegree_lt hl, natDegree_C_mul hc.ne]
  have hpc : (Q + C c * M).leadingCoeff = c * M.leadingCoeff := by
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hl), leadingCoeff_mul, leadingCoeff_C]
  generalize Q + C c * M = P at hp hpc ⊢
  have h4 : (4 * P ^ 3).natDegree = 3 * M.natDegree := by
    rw [← C_ofNat, natDegree_C_mul (by norm_num), natDegree_pow, hp]
  have h3 : (Q ^ 3).natDegree < (4 * P ^ 3).natDegree := by rw [natDegree_pow, h4]; omega
  have h5 := (natDegree_sub_eq_left_of_natDegree_lt h3).trans h4
  intro f
  have hf : f.natDegree = A.natDegree + 3 * M.natDegree := by
    rw [natDegree_C_mul (by norm_num), natDegree_mul ha (ne_zero_of_natDegree_gt (n := 0) (by omega)), h5]
  refine ⟨by omega, Nat.even_iff.mpr (by omega), ?_⟩
  have := leadingCoeff_ne_zero.mpr ha
  have := leadingCoeff_ne_zero.mpr hB
  calc f.leadingCoeff = c ^ 3 * (4/3 * A.leadingCoeff ^ 10 * B.leadingCoeff ^ 18) := by
        rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
          leadingCoeff_sub_of_degree_lt (degree_lt_degree h3), leadingCoeff_mul, leadingCoeff_pow,
          hpc, hmc, ← C_ofNat, leadingCoeff_C]
        simp [Q]
        ring
    _ < 0 := mul_neg_of_neg_of_pos (Odd.pow_neg (by decide) hc) (by positivity)

private lemma recover {a b c m y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : y ^ 2 = a * (4 * (a * b ^ 2 + c * m) ^ 3 - (a * b ^ 2) ^ 3) / 3) : m = 0 := by
  have hy : y ^ 2 = (a ^ 2 * b ^ 3) ^ 2 := by
    by_contra e
    rw [sq_eq_sq_iff_eq_or_eq_neg, not_or] at e
    refine fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree (a ^ 2 * b ^ 3 + y)
      (a ^ 2 * b ^ 3 - y) (2 * a * b * (a * b ^ 2 + c * m)) (fun k => e.2 (by linear_combination k))
      (fun k => e.1 (by linear_combination -k)) (mul_ne_zero (by positivity) fun k => ?_)
      (by linear_combination 6 * (a ^ 2 * b ^ 3) * h)
    have : 0 < (a ^ 2 * b ^ 3) ^ 2 := by positivity
    rw [k] at h
    linarith [sq_nonneg y]
  simpa [hc] using (Odd.pow_injective (by decide : Odd 3))
    (show (a * b ^ 2 + c * m) ^ 3 = (a * b ^ 2) ^ 3 from
      mul_left_cancel₀ ha (by linear_combination 3/4 * hy - 3/4 * h))

theorem hyper_locus (S : Finset ℚ) (r : ℚ → ℚ) :
    ∃ f : ℚ[X], f.Separable ∧ 6 ≤ f.natDegree ∧ Even f.natDegree ∧ f.leadingCoeff < 0 ∧
      ∀ x y : ℚ, y ^ 2 = f.eval x ↔ x ∈ S ∧ (y = r x ∨ y = -(r x)) := by
  classical
  let Z := S.filter fun x => r x = 0
  let D := S.filter fun x => r x ≠ 0
  let J := Lagrange.nodal Z id
  let T := Lagrange.nodal D id
  have rd x (hx : x ∈ D) : r x ≠ 0 := (Finset.mem_filter.mp hx).2
  have jd x (hx : x ∈ D) : J.eval x ≠ 0 := by simp [J, Z, nodal_zero, rd x hx]
  obtain ⟨H, hHs, hHp, hHv⟩ := positive_interp D (fun x => |J.eval x * r x|⁻¹) fun x hx => by
    have := mul_ne_zero (jd x hx) (rd x hx)
    positivity
  obtain ⟨G, hGs, hGp, hGv⟩ := positive_interp D (fun x => |r x| / (x ^ 2 + 1)) fun x hx => by
    have := rd x hx
    positivity
  let A := J * H
  let B := G * (X ^ 2 + C 1)
  let Q := A * B ^ 2
  let M := T ^ 2 * (Q ^ 3 + 2)
  have hBd : 0 < B.natDegree := by
    rw [natDegree_mul hGs.ne_zero (monic_X_pow_add_C 1 two_ne_zero).ne_zero, natDegree_X_pow_add_C]
    omega
  have hB x : B.eval x ≠ 0 := by
    rw [eval_mul]
    exact mul_ne_zero (hGp x).ne' (by simp; positivity)
  have haEval x : A.eval x = 0 ↔ x ∈ S ∧ r x = 0 := by simp [A, J, Z, nodal_zero, (hHp x).ne']
  have haS : A.Separable := (separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ e => e).mul hHs
    (nodal_coprime Z H fun x _ => (hHp x).ne')
  have htq : IsCoprime T Q := nodal_coprime D Q fun x hx => by
    have : A.eval x ≠ 0 := fun he => rd x hx ((haEval x).mp he).2
    simp [Q, this, hB x]
  have hcop : IsCoprime Q M := htq.symm.pow_right.mul_right
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr fun z =>
      or_iff_not_imp_left.mpr fun e => by simp [not_not.mp e, map_ofNat])
  obtain ⟨hMd, hfacts⟩ := degree_facts A B T haS.ne_zero hBd Lagrange.nodal_monic
  have hk z := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ Q M).mp hcop z
  obtain ⟨c, hc, hs⟩ := pick (fun c => 4 * (Q + C c * M) ^ 3 - Q ^ 3) Q M hcop hMd _ (Set.Iio_infinite 0)
    (fun z => ((finite_setOfPred_isRoot
      (p := 4 * (C (aeval z Q) + X * C (aeval z M)) ^ 3 - C (aeval z Q) ^ 3) fun h => by
        have h0 := congrArg (eval 0) h
        have h1 := congrArg (eval 1) h
        simp at h0 h1
        have hq : aeval z Q = 0 := (pow_eq_zero_iff three_ne_zero).mp (by linear_combination h0 / 3)
        simp [hq] at h1
        exact (hk z).elim (· hq) (· h1)).preimage Rat.cast_injective.injOn).subset
          fun c hc => by simp [map_ofNat] at hc ⊢; linear_combination hc)
    (fun c hc z hz hd => by
      simp [derivative_pow, map_ofNat] at hz hd ⊢
      have hx : aeval z Q + c * aeval z M ≠ 0 := fun he => by
        have hq : aeval z Q = 0 := by simpa [he] using hz
        simp [hq, hc] at he
        exact (hk z).elim (· hq) (· he)
      have : (12 * c * (aeval z Q + c * aeval z M) ^ 2) *
          (aeval z (derivative Q) * aeval z M - aeval z Q * aeval z (derivative M)) = 0 := by
        linear_combination 3 * aeval z (derivative Q) * hz - aeval z Q * hd
      simpa [hc, hx] using this)
  replace hc : c < 0 := hc
  let f := C (1/3 : ℚ) * (A * (4 * (Q + C c * M) ^ 3 - Q ^ 3))
  have hfs : f.Separable := (haS.mul hs
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mpr fun z =>
      or_iff_not_imp_left.mpr fun e => by
        have hq : aeval z Q = 0 := by simp [Q, not_not.mp e]
        simp [hq, (hk z).resolve_left (not_not.mpr hq), hc.ne, map_ofNat])).unit_mul
    (isUnit_C.mpr (by norm_num))
  obtain ⟨h6, hev, hlc⟩ := hfacts c hc
  refine ⟨f, hfs, h6, hev, hlc, fun x y => ?_⟩
  have e : f.eval x = A.eval x * (4 * (A.eval x * B.eval x ^ 2 + c * M.eval x) ^ 3
      - (A.eval x * B.eval x ^ 2) ^ 3) / 3 := by
    simp [f, Q]
    ring
  rw [e, ← sq_eq_sq_iff_eq_or_eq_neg]
  by_cases ha : A.eval x = 0
  · obtain ⟨hx, hr⟩ := (haEval x).mp ha
    simp [ha, hx, hr]
  have hM : M.eval x = 0 ↔ x ∈ S ∧ r x ≠ 0 := by
    have : Q.eval x ^ 3 + 2 ≠ 0 := fun h =>
      fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree 1 1 (-Q.eval x) one_ne_zero one_ne_zero
        (neg_ne_zero.mpr fun e => by simp [e] at h) (by linear_combination h)
    simp [M, T, D, nodal_zero, this]
  have hR (hx : x ∈ S) (hr : r x ≠ 0) : (A.eval x ^ 2 * B.eval x ^ 3) ^ 2 = r x ^ 2 := by
    have hd : x ∈ D := Finset.mem_filter.mpr ⟨hx, hr⟩
    have := jd x hd
    have hb : B.eval x = |r x| := by
      simp [B, hGv x hd]
      field_simp
    have : A.eval x ^ 2 * B.eval x ^ 3 = |r x| := by
      rw [hb, eval_mul, hHv x hd, mul_pow, inv_pow, sq_abs]
      field_simp
      rw [sq_abs]
    rw [this, sq_abs]
  constructor
  · intro hy
    have hm := recover ha (hB x) hc.ne hy
    obtain ⟨hx, hr⟩ := hM.mp hm
    refine ⟨hx, ?_⟩
    rw [hy, hm, ← hR hx hr]
    ring
  · rintro ⟨hx, hy⟩
    have hr : r x ≠ 0 := fun h => ha ((haEval x).mpr ⟨hx, h⟩)
    rw [hy, hM.mpr ⟨hx, hr⟩, ← hR hx hr]
    ring

end FelixHyper

theorem OMA.solution : type_of% @OMA.S_mo_432183.main := FelixHyper.hyper_locus
