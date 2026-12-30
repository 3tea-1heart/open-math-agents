import OMAStatements.S_mo_383807
import Mathlib

section

open Matrix OMA.S_mo_383807

namespace Aux383807

variable {F : Type} [Field F]

/-- evaluated determinant identity -/
lemma ev {a b : F} (M : DetRep F a b) (x y z : F) :
    (x • M.A + y • M.B + z • M.C).det = M.c * (a * x ^ 2 + b * y ^ 2 - z ^ 2) := by
  have h := congrArg (MvPolynomial.eval ![x, y, z]) M.det_eq
  rw [RingHom.map_det] at h
  simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, cons_val_zero,
    cons_val_one, cons_val] at h
  rw [← h]
  congr 1
  ext i j
  simp

/-- constructor from anticommuting matrices -/
def mk' {a b : F} (p r : F) (h : p ^ 2 - a * r ^ 2 = b) : DetRep F a b where
  A := !![0, a; 1, 0]
  B := !![p, -(a * r); r, -p]
  C := 1
  c := -1
  det_eq := by
    subst h
    simp [det_fin_two]
    ring

lemma isotropic {a b : F} (M : DetRep F a b) :
    ∃ x y z : F, (x, y, z) ≠ (0, 0, 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  -- a nonzero vector killing the first row
  obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.2
    (by simp [det_fin_three] : det !![M.A 0 0, M.A 0 1, 0; M.B 0 0, M.B 0 1, 0; M.C 0 0, M.C 0 1, 0] = 0)
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [vecMul, dotProduct, Fin.sum_univ_three] at h0 h1
  exact ⟨v 0, v 1, v 2, fun h => hv0 (by simp at h; ext i; fin_cases i <;> simp [h]),
    by simpa [det_fin_two, h0, h1, sub_eq_zero] using ev M (v 0) (v 1) (v 2)⟩

lemma of_isotropic {a b : F} (h2 : (2 : F) ≠ 0) (ha : a ≠ 0) :
    (∃ x y z : F, (x, y, z) ≠ (0, 0, 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2) → Nonempty (DetRep F a b) := by
  rintro ⟨x, y, z, h0, h⟩
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by rintro rfl; exact h0 (by simpa using h.symm)
    -- a = (z/x)^2
    have hz : z ≠ 0 := by
      rintro rfl
      apply mul_ne_zero ha (pow_ne_zero 2 hx); linear_combination h
    refine ⟨mk' ((b + 1) / 2) ((b - 1) / 2 * (x / z)) ?_⟩
    field_simp
    linear_combination (-(b - 1) ^ 2) * h
  · refine ⟨mk' (z / y) (x / y) ?_⟩
    field_simp
    linear_combination -h

lemma rt {a : ℂ} (ha : a ≠ 0) : ∃ α : ℂ, α ^ 2 = a ∧ α ≠ 0 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
  exact ⟨α, hα, fun h => ha (by simp [← hα, h])⟩

/-- normal form over the complex numbers -/
lemma normal {α β : ℂ} (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (M : DetRep ℂ (α ^ 2) (β ^ 2)) :
    ∃ P Q : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, P.1 * M.A * Q.1 = !![α, 0; 0, -α] ∧ P.1 * M.B * Q.1 = !![0, β; β, 0] ∧ P.1 * M.C * Q.1 = 1 := by
  have hC : M.C.det = -M.c := by simpa using ev M 0 0 1
  have hCu : IsUnit M.C.det := hC ▸ M.c.isUnit.neg
  -- X = C⁻¹ A, Y = C⁻¹ B
  obtain ⟨X, hCX⟩ : ∃ X, M.C * X = M.A := ⟨_, mul_nonsing_inv_cancel_left _ _ hCu⟩
  obtain ⟨Y, hCY⟩ : ∃ Y, M.C * Y = M.B := ⟨_, mul_nonsing_inv_cancel_left _ _ hCu⟩
  have hdet : ∀ x y z : ℂ, (x • X + y • Y + z • 1).det = z ^ 2 - α ^ 2 * x ^ 2 - β ^ 2 * y ^ 2 := by
    intro x y z
    have h := ev M x y z
    rw [← hCX, ← hCY, show x • (M.C * X) + y • (M.C * Y) + z • M.C = M.C * (x • X + y • Y + z • 1) by
      simp [mul_add], det_mul, hC] at h
    apply mul_left_cancel₀ (neg_ne_zero.2 M.c.ne_zero)
    linear_combination h
  have d1 := hdet 1 0 0
  have d2 := hdet 0 1 0
  have d3 := hdet 1 0 1
  have d4 := hdet 0 1 1
  have d5 := hdet 1 1 0
  simp [det_fin_two] at d1 d2 d3 d4 d5
  have tX : X 1 1 = -X 0 0 := by linear_combination d3 - d1
  have tY : Y 1 1 = -Y 0 0 := by linear_combination d4 - d2
  rw [tX] at d1 d5
  rw [tY] at d2 d5
  have x2 : X 0 0 ^ 2 + X 0 1 * X 1 0 = α ^ 2 := by linear_combination -d1
  have y2 : Y 0 0 ^ 2 + Y 0 1 * Y 1 0 = β ^ 2 := by linear_combination -d2
  have xy : 2 * X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + X 1 0 * Y 0 1 = 0 := by linear_combination d1 + d2 - d5
  -- eigenvector of X for α
  obtain ⟨u, hu0, hu⟩ := exists_mulVec_eq_zero_iff.2
    (by simp [det_fin_two, tX]; linear_combination -x2 : (X - α • 1).det = 0)
  have u0 := congrFun hu 0
  have u1 := congrFun hu 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, tX] at u0 u1
  -- second basis vector w = β⁻¹ Y u
  obtain ⟨w0, hw0⟩ : ∃ w, β * w = Y 0 0 * u 0 + Y 0 1 * u 1 := ⟨_, mul_inv_cancel_left₀ hβ0 _⟩
  obtain ⟨w1, hw1⟩ : ∃ w, β * w = Y 1 0 * u 0 - Y 0 0 * u 1 := ⟨_, mul_inv_cancel_left₀ hβ0 _⟩
  have xw0 : X 0 0 * w0 + X 0 1 * w1 = -α * w0 := by
    apply mul_left_cancel₀ hβ0
    linear_combination (X 0 0 + α) * hw0 + X 0 1 * hw1 + u 0 * xy - (Y 0 0) * u0 - (Y 0 1) * u1
  have xw1 : X 1 0 * w0 - X 0 0 * w1 = -α * w1 := by
    apply mul_left_cancel₀ hβ0
    linear_combination X 1 0 * hw0 + (-X 0 0 + α) * hw1 + u 1 * xy - (Y 1 0) * u0 + (Y 0 0) * u1
  have yw0 : Y 0 0 * w0 + Y 0 1 * w1 = β * u 0 := by
    apply mul_left_cancel₀ hβ0
    linear_combination Y 0 0 * hw0 + Y 0 1 * hw1 + u 0 * y2
  have yw1 : Y 1 0 * w0 - Y 0 0 * w1 = β * u 1 := by
    apply mul_left_cancel₀ hβ0
    linear_combination Y 1 0 * hw0 - Y 0 0 * hw1 + u 1 * y2
  have hD : u 0 * w1 - w0 * u 1 ≠ 0 := by
    intro hD
    have e0 : 2 * α * (w0 * u 0) = 0 := by linear_combination u 0 * xw0 - w0 * u0 - X 0 1 * hD
    have e1 : 2 * α * (w1 * u 1) = 0 := by linear_combination u 1 * xw1 - w1 * u1 + X 1 0 * hD
    have hw : w0 = 0 ∧ w1 = 0 := by
      by_cases h0 : u 0 = 0
      · have h1 : u 1 ≠ 0 := fun h1 => hu0 (by ext i; fin_cases i <;> assumption)
        simp [h0, h1, hα0] at e1 hD
        exact ⟨hD, e1⟩
      · simp [h0, hα0] at e0
        simp [e0, h0] at hD
        exact ⟨e0, hD⟩
    simp [hw, hβ0] at yw0 yw1
    exact hu0 (by ext i; fin_cases i <;> assumption)
  let Q := !![u 0, w0; u 1, w1]
  have hQX : X * Q = Q * !![α, 0; 0, -α] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, mul_apply, Fin.sum_univ_two, tX]
    · linear_combination u0
    · linear_combination xw0
    · linear_combination u1
    · linear_combination xw1
  have hQY : Y * Q = Q * !![0, β; β, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, mul_apply, Fin.sum_univ_two, tY]
    · linear_combination -hw0
    · linear_combination yw0
    · linear_combination -hw1
    · linear_combination yw1
  obtain ⟨U, hU⟩ := (isUnit_iff_isUnit_det Q).2 (by rw [isUnit_iff_ne_zero, det_fin_two]; simpa [Q] using hD)
  obtain ⟨V, hV⟩ := (isUnit_iff_isUnit_det _).2 hCu
  rw [← hU] at hQX hQY
  refine ⟨U⁻¹ * V⁻¹, U, ?_, ?_, ?_⟩ <;> simp [← hCX, ← hCY, ← hV, mul_assoc, hQX, hQY]

lemma uniq {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (M N : DetRep ℂ a b) : Equivalent M N := by
  obtain ⟨α, rfl, hα0⟩ := rt ha
  obtain ⟨β, rfl, hβ0⟩ := rt hb
  obtain ⟨P, Q, h1, h2, h3⟩ := normal hα0 hβ0 M
  obtain ⟨P', Q', h1', h2', h3'⟩ := normal hα0 hβ0 N
  have key : ∀ U V, P.1 * U * Q.1 = P'.1 * V * Q'.1 → V = (P'⁻¹ * P).1 * U * (Q * Q'⁻¹).1 := fun U V h => by
    rw [show V = P'⁻¹.1 * (P'.1 * V * Q'.1) * Q'⁻¹.1 by simp [mul_assoc], ← h]
    simp [mul_assoc]
  exact ⟨P'⁻¹ * P, Q * Q'⁻¹, key _ _ (h1.trans h1'.symm), key _ _ (h2.trans h2'.symm), key _ _ (h3.trans h3'.symm)⟩

/-- eigenbasis of the quasi-universal family -/
noncomputable def Q4 (α β : ℂ) :=
  fromBlocks !![-α, 0; 1, 0] !![0, β * α; 0, β] !![0, α / β; 0, 1 / β] !![-α, 0; 1, 0]

noncomputable def R4 (α β : ℂ) :=
  fromBlocks !![-1 / (2 * α), 1 / 2; 0, 0] !![0, 0; β / (2 * α), β / 2] !![0, 0; 1 / (2 * α * β), 1 / (2 * β)] !![-1 / (2 * α), 1 / 2; 0, 0]

lemma QR {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) : Q4 α β * R4 α β = 1 := by
  rw [Q4, R4, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> norm_num

noncomputable def U4 {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) :=
  Units.mk (Q4 α β) (R4 α β) (QR hα hβ) (mul_eq_one_comm.1 (QR hα hβ))

def dbl (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :=
  Units.mk (fromBlocks P.1 0 0 P.1) (fromBlocks P⁻¹.1 0 0 P⁻¹.1) (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])

lemma four {α β : ℂ} (x y z : ℂ) (hα0 : α ≠ 0) (hβ0 : β ≠ 0) :
    (x • A4 (α ^ 2) + y • B4 (β ^ 2) - z • 1).submatrix finSumFinEquiv finSumFinEquiv * Q4 α β =
      -(Q4 α β * fromBlocks (x • !![α, 0; 0, -α] + y • !![0, β; β, 0] + z • 1) 0 0 (x • !![α, 0; 0, -α] + y • !![0, β; β, 0] + z • 1)) := by
  have eA : (x • A4 (α ^ 2) + y • B4 (β ^ 2) - z • 1).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks !![-z, x * α ^ 2; x, -z] !![y * β ^ 2, 0; 0, -(y * β ^ 2)] !![y, 0; 0, -y] !![-z, x * α ^ 2; x, -z] := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [A4, B4, finSumFinEquiv, one_apply, Fin.ext_iff]
  have eN : x • !![α, 0; 0, -α] + y • !![0, β; β, 0] + z • 1 = !![x * α + z, y * β; y * β, -(x * α) + z] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [eA, eN, Q4, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

lemma quasi (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (M : DetRep ℂ a b) : ∃ P Q : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ,
      ∀ x y z : ℂ, (x • A4 a + y • B4 b - z • 1).submatrix finSumFinEquiv finSumFinEquiv =
        P.1 * fromBlocks (x • M.A + y • M.B + z • M.C) 0 0 (x • M.A + y • M.B + z • M.C) * Q.1 := by
  obtain ⟨α, rfl, hα0⟩ := rt ha
  obtain ⟨β, rfl, hβ0⟩ := rt hb
  obtain ⟨P, Q, h1, h2, h3⟩ := normal hα0 hβ0 M
  refine ⟨-(U4 hα0 hβ0 * dbl P), dbl Q * (U4 hα0 hβ0)⁻¹, fun x y z => ?_⟩
  rw [Units.val_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
  show _ * Q4 α β = _
  rw [four x y z hα0 hβ0, ← h1, ← h2, ← h3]
  have e : ∀ W : Matrix (Fin 2) (Fin 2) ℂ, (dbl P).1 * (fromBlocks W 0 0 W * (dbl Q).1) =
      fromBlocks (P.1 * (W * Q.1)) 0 0 (P.1 * (W * Q.1)) := by
    intro W; simp [dbl, fromBlocks_multiply]
  simp only [Units.val_neg, Units.val_mul, neg_mul, mul_assoc, e]
  congr 3 <;> simp [mul_add, add_mul]

open RatFunc in
lemma nsqX (u w : RatFunc ℂ) (huw : (X : RatFunc ℂ) * u ^ 2 = w ^ 2) : u = 0 := by
  by_contra hu
  have hw : w ≠ 0 := by rintro rfl; simp [hu, X_ne_zero] at huw
  have := congrArg intDegree huw
  rw [intDegree_mul X_ne_zero (pow_ne_zero 2 hu), pow_two, pow_two, intDegree_mul hu hu,
    intDegree_mul hw hw, intDegree_X] at this
  omega

open Polynomial in
/-- s is not a square in k and t has odd degree in k(t) -/
lemma generic {s : F} (nsq : ∀ u w : F, s * u ^ 2 = w ^ 2 → u = 0)
    (M : DetRep (RatFunc F) (RatFunc.C s) RatFunc.X) : False := by
  obtain ⟨x, y, z, h0, h⟩ := isotropic M
  -- polynomial version
  have poly : ∀ f g k : F[X], C s * f ^ 2 + X * g ^ 2 = k ^ 2 → f = 0 ∧ g = 0 := by
    intro f g k e
    -- N = max of degrees of f and k
    have key : ∀ N : ℕ, f.natDegree ≤ N → k.natDegree ≤ N → f.coeff N = 0 ∧ k.coeff N = 0 := by
      intro N hf hk
      have hXg : (X * g ^ 2).coeff (N + N) = 0 := by
        by_contra hc
        have hg0 : g ≠ 0 := by rintro rfl; simp at hc
        have hdeg : (X * g ^ 2).natDegree = 2 * g.natDegree + 1 := by
          rw [natDegree_X_mul (pow_ne_zero 2 hg0), natDegree_pow]
        have h1 : (X * g ^ 2).natDegree ≤ 2 * N := by
          rw [show X * g ^ 2 = k ^ 2 - C s * f ^ 2 by linear_combination e]
          refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · rw [natDegree_pow]; omega
          · refine (natDegree_C_mul_le _ _).trans ?_
            rw [natDegree_pow]; omega
        have h2 := le_natDegree_of_ne_zero hc
        omega
      have := congrArg (fun q => coeff q (N + N)) e
      simp only [coeff_add, hXg, add_zero, coeff_C_mul] at this
      simp only [pow_two, coeff_mul_add_eq_of_natDegree_le hf hf, coeff_mul_add_eq_of_natDegree_le hk hk] at this
      have hf0 := nsq (f.coeff N) (k.coeff N) (by linear_combination this)
      exact ⟨hf0, by simpa [hf0] using this.symm⟩
    have fk : f = 0 ∧ k = 0 := by
      have h1 := key (max f.natDegree k.natDegree) (le_max_left _ _) (le_max_right _ _)
      rcases le_total f.natDegree k.natDegree with hle | hle
      · rw [max_eq_right hle] at h1
        obtain rfl : k = 0 := leadingCoeff_eq_zero.1 h1.2
        simp at hle h1
        exact ⟨by rw [eq_C_of_natDegree_eq_zero hle, h1, C_0], rfl⟩
      · rw [max_eq_left hle] at h1
        obtain rfl : f = 0 := leadingCoeff_eq_zero.1 h1.1
        simp at hle h1
        exact ⟨rfl, by rw [eq_C_of_natDegree_eq_zero hle, h1, C_0]⟩
    exact ⟨fk.1, by simpa [fk.1, fk.2, X_ne_zero] using e⟩
  -- clear denominators
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors F[X]) ![x, y, z]
  obtain ⟨f, hf⟩ := hd 0
  obtain ⟨g, hg⟩ := hd 1
  obtain ⟨k, hk⟩ := hd 2
  have hd0 : algebraMap F[X] (RatFunc F) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero d.2)
  simp only [Algebra.smul_def, cons_val] at hf hg hk
  obtain ⟨rfl, rfl⟩ := poly f g k (IsFractionRing.injective F[X] (RatFunc F) (by
    simp only [map_add, map_mul, map_pow, hf, hg, hk, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    linear_combination (algebraMap F[X] (RatFunc F) d) ^ 2 * h))
  rw [map_zero] at hf hg
  obtain rfl := (mul_eq_zero.1 hf.symm).resolve_left hd0
  obtain rfl := (mul_eq_zero.1 hg.symm).resolve_left hd0
  exact h0 (by simpa using h.symm)

end Aux383807

theorem OMA.solution : type_of% @OMA.S_mo_383807.main := by
  refine ⟨fun a b ha hb => ⟨(let ⟨β, hβ, _⟩ := Aux383807.rt hb; ⟨Aux383807.mk' β 0 (by simp [hβ])⟩),
    Aux383807.uniq ha hb⟩, ⟨Aux383807.generic Aux383807.nsqX⟩, ?_, Aux383807.quasi, ?_⟩
  · intro R _ a b x y z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A4, B4, mul_apply, Fin.sum_univ_four] <;> ring
  · intro F _ a b h2 ha hb
    exact ⟨fun ⟨M⟩ => Aux383807.isotropic M, Aux383807.of_isotropic h2 ha⟩

end
