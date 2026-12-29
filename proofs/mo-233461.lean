import OMAStatements.S_mo_233461

namespace OMA.S_mo_233461

noncomputable section

private abbrev s : W := Equiv.swap 0 1
private abbrev t : W := Equiv.swap 1 2
private abbrev longest : W := Equiv.swap 0 2

private theorem casesW (w : W) :
    w = 1 ∨ w = s ∨ w = t ∨ w = t * s ∨ w = s * t ∨ w = longest := by
  have h : ({1, s, t, t * s, s * t, longest} : Finset W) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hw := h.symm ▸ Finset.mem_univ w
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hw

private abbrev q := Ideal.Quotient.mk relations
private abbrev a : Flag := q (MvPolynomial.X 0)
private abbrev y : Flag := q (MvPolynomial.X 1)
private abbrev b : Flag := a + y
private abbrev z : Flag := q (MvPolynomial.X 2)

private lemma elementary :
    a + y + z = 0 ∧ a * y + (a + y) * z = 0 ∧ a * y * z = 0 := by
  unfold a y z q
  simp only [← map_add, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨Ideal.subset_span ?_, Ideal.subset_span ?_, Ideal.subset_span ?_⟩ <;> simp

private lemma square : a * y = b ^ 2 := by
  obtain ⟨h₁, h₂, _⟩ := elementary
  unfold b
  linear_combination h₂ - (a + y) * h₁

private lemma cube : a ^ 3 = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := elementary
  linear_combination a ^ 2 * h₁ - a * h₂ + h₃

private def mon (d : ℕ × ℕ) : Flag := a ^ d.1 * b ^ d.2

private lemma mon_add (d e : ℕ × ℕ) : mon (d + e) = mon d * mon e := by
  simp only [mon, Prod.fst_add, Prod.snd_add, pow_add]
  ring

private lemma asMon (w : W) : schubert w = mon (weight w) := by
  rcases casesW w with rfl | rfl | rfl | rfl | rfl | rfl
  · change (1 : Flag) = a ^ 0 * b ^ 0
    simp
  · change a = a ^ 1 * b ^ 0
    simp
  · change b = a ^ 0 * b ^ 1
    simp
  · change a ^ 2 = a ^ 2 * b ^ 0
    simp
  · change a * y = a ^ 0 * b ^ 2
    simpa using square
  · change a ^ 2 * y = a ^ 2 * (a + y) ^ 1
    linear_combination -cube

private def indicator (d : ℕ × ℕ) : ℤ :=
  if d = (2, 1) ∨ d = (1, 2) then 1 else 0

private lemma dual_pair (u w : W) :
    indicator (weight u + weight (longest * w)) = if u = w then 1 else 0 := by
  rcases casesW u with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases casesW w with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- 令三个 Chern 根为 A, B-A, -B。取 A²B 和 AB² 两项的系数之和。
   下面对理想中任意元素验证该加法映射取零。 -/
open Polynomial

private abbrev Poly := Polynomial (Polynomial ℤ)
private abbrev A : Poly := C X
private abbrev B : Poly := X

private def substRoots : P →ₐ[ℤ] Poly :=
  MvPolynomial.aeval ![A, B - A, -B]

private def topCoeff : Poly →+ ℤ where
  toFun p := (p.coeff 1).coeff 2 + (p.coeff 2).coeff 1
  map_zero' := by simp
  map_add' p r := by simp only [coeff_add]; abel

private lemma shift {R : Type} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (p * X).coeff n = if 1 ≤ n then p.coeff (n - 1) else 0 := by
  simpa only [pow_one] using coeff_mul_X_pow' p 1 n

private lemma killQuad (p : Poly) :
    topCoeff (p * (A * (B - A) + (A + (B - A)) * -B)) = 0 := by
  rw [show p * (A * (B - A) + (A + (B - A)) * -B) =
    p * A * B - p * A * A - p * B * B by ring]
  norm_num [topCoeff, A, B, shift, coeff_mul_X_zero]

private lemma killCubic (p : Poly) :
    topCoeff (p * (A * (B - A) * -B)) = 0 := by
  rw [show p * (A * (B - A) * -B) =
    p * A * A * B - p * A * B * B by ring]
  norm_num [topCoeff, A, B, shift, coeff_mul_X_zero]

private lemma killIdeal (p : P) (hp : p ∈ relations) : topCoeff (substRoots p) = 0 := by
  obtain ⟨f, r, hr, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨g, h, rfl⟩ := Ideal.mem_span_pair.mp hr
  have h₀ : substRoots (MvPolynomial.X 0) = A := MvPolynomial.aeval_X _ _
  have h₁ : substRoots (MvPolynomial.X 1) = B - A := MvPolynomial.aeval_X _ _
  have h₂ : substRoots (MvPolynomial.X 2) = -B := MvPolynomial.aeval_X _ _
  simp only [map_add, map_mul, h₀, h₁, h₂, killQuad, killCubic]
  rw [show A + (B - A) + -B = 0 by ring]
  simp

private def integrate : Flag →+ ℤ :=
  QuotientAddGroup.lift relations.toAddSubgroup
    (topCoeff.comp substRoots.toRingHom.toAddMonoidHom) (fun {p} hp => killIdeal p hp)

private lemma onMon (d : ℕ × ℕ) : integrate (mon d) = indicator d := by
  rcases d with ⟨i, j⟩
  change integrate (q (MvPolynomial.X 0) ^ i *
    (q (MvPolynomial.X 0) + q (MvPolynomial.X 1)) ^ j) = _
  rw [← map_add, ← map_pow, ← map_pow, ← map_mul]
  change topCoeff (substRoots _) = _
  have ha : substRoots (MvPolynomial.X 0) = A := MvPolynomial.aeval_X _ _
  have hy : substRoots (MvPolynomial.X 1) = B - A := MvPolynomial.aeval_X _ _
  rw [map_mul, map_pow, map_pow, map_add, ha, hy, add_sub_cancel]
  change ((C (X : Polynomial ℤ) ^ i * X ^ j).coeff 1).coeff 2 +
    ((C (X : Polynomial ℤ) ^ i * X ^ j).coeff 2).coeff 1 = _
  rw [← map_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  simp only [indicator, Prod.mk.injEq]
  split_ifs <;> simp only [coeff_X_pow, coeff_zero] <;> grind

private lemma extract (c : W → ℤ) (w : W) :
    integrate ((∑ u, c u • schubert u) * schubert (longest * w)) = c w := by
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, asMon,
    ← mon_add, onMon, dual_pair]
  simp

private lemma independent : LinearIndependent ℤ schubert := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc w
  rw [← extract c w, hc, zero_mul, map_zero]

/- 生成性由两个除子类的乘法封闭性推出。 -/
private abbrev M := Submodule.span ℤ (Set.range schubert)

private lemma inSpan (w : W) : schubert w ∈ M :=
  Submodule.subset_span (Set.mem_range_self w)

private lemma stable (r : Flag) (hr : r ∈ M) : r * a ∈ M ∧ r * b ∈ M := by
  have hab : a * b = a ^ 2 + b ^ 2 := by
    rw [← square]
    unfold b
    ring
  have habb : a * b ^ 2 = a ^ 2 * b := by
    linear_combination -a * hab - cube
  have hb3 : b ^ 3 = 0 := by
    linear_combination habb - b * hab
  have ha : a ∈ M := inSpan s
  have hb : b ∈ M := inSpan t
  have haa : a ^ 2 ∈ M := inSpan (t * s)
  have hbb : b ^ 2 ∈ M := square ▸ (show a * y ∈ M from inSpan (s * t))
  have htop : schubert longest = a ^ 2 * b := by
    rw [asMon]
    change a ^ 2 * b ^ 1 = _
    rw [pow_one]
  have ht : a ^ 2 * b ∈ M := htop ▸ inSpan longest
  have hst : schubert (s * t) = b ^ 2 := square
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    rcases casesW w with rfl | rfl | rfl | rfl | rfl | rfl
    · change 1 * a ∈ M ∧ 1 * b ∈ M
      simpa only [one_mul] using And.intro ha hb
    · change a * a ∈ M ∧ a * b ∈ M
      rw [← sq, hab]
      exact ⟨haa, M.add_mem haa hbb⟩
    · change b * a ∈ M ∧ b * b ∈ M
      rw [mul_comm b a, hab, ← sq]
      exact ⟨M.add_mem haa hbb, hbb⟩
    · change a ^ 2 * a ∈ M ∧ a ^ 2 * b ∈ M
      rw [← pow_succ, cube]
      exact ⟨M.zero_mem, ht⟩
    · rw [hst, mul_comm _ a, habb, ← pow_succ, hb3]
      exact ⟨ht, M.zero_mem⟩
    · rw [htop, show a ^ 2 * b * a = 0 by linear_combination b * cube,
        show a ^ 2 * b * b = 0 by linear_combination a * habb + b * cube]
      exact ⟨M.zero_mem, M.zero_mem⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul, add_mul]
    exact ⟨M.add_mem hx.1 hy.1, M.add_mem hx.2 hy.2⟩
  | smul n x _ hx =>
    rw [smul_mul_assoc, smul_mul_assoc]
    exact ⟨M.smul_mem n hx.1, M.smul_mem n hx.2⟩

private lemma spanning : ⊤ ≤ M := by
  intro r hr
  clear hr
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  change q p ∈ M
  induction p using MvPolynomial.induction_on with
  | C n =>
    have h1 : (1 : Flag) ∈ M := inSpan 1
    rw [MvPolynomial.hom_C]
    simpa only [zsmul_eq_mul, mul_one] using M.smul_mem n h1
  | add p r hp hr =>
    rw [map_add]
    exact M.add_mem hp hr
  | mul_X p i hp =>
    obtain ⟨ha, hb⟩ := stable (q p) hp
    rw [map_mul]
    fin_cases i
    · exact ha
    · change q p * y ∈ M
      rw [show y = b - a by unfold b; ring, mul_sub]
      exact M.sub_mem hb ha
    · change q p * z ∈ M
      have hz : q p * z = -(q p * b) := by
        unfold b
        linear_combination q p * elementary.1
      rw [hz]
      exact M.neg_mem hb

end
end OMA.S_mo_233461

open OMA.S_mo_233461 in
theorem OMA.solution : type_of% @OMA.S_mo_233461.main := by
  let basis : Module.Basis W ℤ Flag := Module.Basis.mk independent spanning
  have hb (w : W) : basis w = schubert w := Module.Basis.mk_apply _ _ w
  refine ⟨basis, hb, ?_⟩
  intro u v w
  have h := extract (fun i => basis.repr (schubert u * schubert v) i) w
  simp only [← hb, basis.sum_repr] at h ⊢
  rw [← h]
  simp only [hb, asMon, ← mon_add, onMon]
  rfl
