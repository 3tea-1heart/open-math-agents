import OMAStatements.S_mo_83926

/-!
# Disproof of MO 83926

We disprove `OMA.S_mo_83926.main` using the simply-laced simple Lie algebra `𝔤 = 𝔰𝔬₁₀(ℂ)`
(type `D₅`) and the special nilpotent orbit `O = O_{[3,3,2,2]}` (transpose `[4,4,2]`, a
`C`-partition).
-/

namespace OMA.P_mo_83926

noncomputable section

open scoped BigOperators Matrix
open OMA.S_mo_83926

/-! ### Section 1: The simple Lie algebra `so10 = 𝔰𝔬₁₀(ℂ)` -/

/-- `so10Sub` is the subspace of `10 × 10` skew-symmetric complex matrices. -/
def so10Sub : Submodule ℂ (Matrix (Fin 10) (Fin 10) ℂ) where
  carrier := { A | Aᵀ = -A }
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- The complex Lie algebra `𝔰𝔬₁₀(ℂ)`. -/
abbrev so10 : Type := so10Sub

lemma so10_ext {A B : so10} (h : ∀ i j, A.1 i j = B.1 i j) : A = B :=
  Subtype.ext (Matrix.ext h)

lemma so10_skew (A : so10) (r s : Fin 10) : A.1 s r = -A.1 r s := by
  have := congr_fun (congr_fun A.2 r) s
  simpa [Matrix.transpose_apply] using this

instance instBracket_so10 : Bracket so10 so10 where
  bracket A B := ⟨A.1 * B.1 - B.1 * A.1, by
    change (A.1 * B.1 - B.1 * A.1)ᵀ = -(A.1 * B.1 - B.1 * A.1)
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, A.2, B.2]
    simp⟩

@[simp] lemma so10_bracket_val (A B : so10) : (⁅A, B⁆ : so10).1 = A.1 * B.1 - B.1 * A.1 := rfl

instance instLieRing_so10 : LieRing so10 where
  add_lie x y z := by
    apply Subtype.ext; simp [add_mul, mul_add]; abel
  lie_add x y z := by
    apply Subtype.ext; simp [add_mul, mul_add]; abel
  lie_self x := by
    apply Subtype.ext; simp
  leibniz_lie x y z := by
    apply Subtype.ext
    simp only [so10_bracket_val, Submodule.coe_add, mul_sub, sub_mul, Matrix.mul_assoc]
    abel

instance instLieAlgebra_so10 : LieAlgebra ℂ so10 where
  lie_smul c x y := by
    apply Subtype.ext
    simp [smul_sub]

/-- Standard basis element `E i j = e_{ij} - e_{ji}` of `𝔰𝔬₁₀(ℂ)`. -/
def E (i j : Fin 10) : so10 :=
  ⟨Matrix.of (fun r s => (if r = i ∧ s = j then (1 : ℂ) else 0) -
    (if r = j ∧ s = i then 1 else 0)), by
    ext r s
    change ((if s = i ∧ r = j then (1 : ℂ) else 0) - (if s = j ∧ r = i then 1 else 0)) =
      -((if r = i ∧ s = j then (1 : ℂ) else 0) - (if r = j ∧ s = i then 1 else 0))
    have h1 : (s = i ∧ r = j) ↔ (r = j ∧ s = i) := and_comm
    have h2 : (s = j ∧ r = i) ↔ (r = i ∧ s = j) := and_comm
    simp only [h1, h2]; ring⟩

lemma E_apply (i j r s : Fin 10) :
    (E i j).1 r s = (if r = i ∧ s = j then 1 else 0) - (if r = j ∧ s = i then 1 else 0) := rfl

lemma E_symm (i j : Fin 10) : E j i = -E i j := by
  apply so10_ext; intro r s
  change (E j i).1 r s = -(E i j).1 r s
  simp only [E_apply]; ring

lemma E_self (i : Fin 10) : E i i = 0 := by
  apply so10_ext; intro r s
  change (E i i).1 r s = 0
  simp only [E_apply]; ring

lemma ite_and_one (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : ℂ) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma lie_E_apply (a b : Fin 10) (A : so10) (r s : Fin 10) :
    (⁅E a b, A⁆).1 r s =
      (if r = a then A.1 b s else 0) - (if r = b then A.1 a s else 0) -
      (if s = b then A.1 r a else 0) + (if s = a then A.1 r b else 0) := by
  simp only [so10_bracket_val, Matrix.sub_apply, Matrix.mul_apply, E_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  have h1 : ∑ k : Fin 10, (if r = a ∧ k = b then A.1 k s else 0) =
      if r = a then A.1 b s else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases h : r = a <;> simp [h]
    · intro k _ hkb; simp [hkb]
    · simp
  have h2 : ∑ k : Fin 10, (if r = b ∧ k = a then A.1 k s else 0) =
      if r = b then A.1 a s else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : r = b <;> simp [h]
    · intro k _ hka; simp [hka]
    · simp
  have h3 : ∑ k : Fin 10, (if k = a ∧ s = b then A.1 r k else 0) =
      if s = b then A.1 r a else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases h : s = b <;> simp [h]
    · intro k _ hka; simp [hka]
    · simp
  have h4 : ∑ k : Fin 10, (if k = b ∧ s = a then A.1 r k else 0) =
      if s = a then A.1 r b else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases h : s = a <;> simp [h]
    · intro k _ hkb; simp [hkb]
    · simp
  rw [h1, h2, h3, h4]; ring

lemma lie_E_E (a b c d : Fin 10) :
    ⁅E a b, E c d⁆ =
      (if b = c then E a d else 0) - (if b = d then E a c else 0) -
      (if a = c then E b d else 0) + (if a = d then E b c else 0) := by
  apply so10_ext; intro r s
  rw [lie_E_apply]
  have hite : ∀ (p : Prop) [Decidable p] (x : ℂ), (if p then x else 0) = (if p then 1 else 0) * x :=
    fun p _ x => by by_cases hp : p <;> simp [hp]
  have hite_so : ∀ (p : Prop) [Decidable p] (M : so10),
      (if p then M else 0).1 r s = (if p then 1 else 0) * M.1 r s :=
    fun p _ M => by by_cases hp : p <;> simp [hp]
  simp only [Submodule.coe_add, Submodule.coe_sub, Matrix.add_apply, Matrix.sub_apply, hite_so,
    E_apply, ite_and_one]
  rw [hite (r = a), hite (r = b), hite (s = b), hite (s = a)]
  ring

lemma so10_eq_sum_E (A : so10) :
    A = ((2 : ℂ)⁻¹) • ∑ i : Fin 10, ∑ j : Fin 10, A.1 i j • E i j := by
  apply so10_ext; intro r s
  simp only [Submodule.coe_smul, Submodule.coe_sum, Matrix.smul_apply, Matrix.sum_apply,
    E_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin 10, ∑ j : Fin 10, A.1 i j * (if r = i ∧ s = j then (1 : ℂ) else 0) =
      A.1 r s := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro j _ hjs; simp [hjs.symm]
      · simp
    · intro i _ hir; apply Finset.sum_eq_zero; intro j _; simp [hir.symm]
    · simp
  have h2 : ∑ i : Fin 10, ∑ j : Fin 10, A.1 i j * (if r = j ∧ s = i then (1 : ℂ) else 0) =
      A.1 s r := by
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; simp [hjr.symm]
      · simp
    · intro i _ his; apply Finset.sum_eq_zero; intro j _; simp [his.symm]
    · simp
  rw [h1, h2, so10_skew A r s]; ring

lemma four_bracket_isolate (a b c d e f : Fin 10)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (A : so10) :
    ⁅E d f, ⁅E c e, ⁅E b d, ⁅E c a, A⁆⁆⁆⁆ = -(A.1 a b) • E e f := by
  set B1 := ⁅E c a, A⁆
  set B2 := ⁅E b d, B1⁆
  set B3 := ⁅E c e, B2⁆
  have hB1_e : ∀ s, s ≠ c → s ≠ a → B1.1 e s = 0 := by
    intro s hsc hsa
    rw [lie_E_apply]
    simp [hce.symm, hae.symm, hsc, hsa]
  have hB2_e : ∀ s, B2.1 e s = 0 := by
    intro s
    rw [lie_E_apply]
    simp only [hbe.symm, hde.symm, ↓reduceIte, sub_zero, zero_sub]
    have h1 : B1.1 e b = 0 := hB1_e b hbc hab.symm
    have h2 : B1.1 e d = 0 := hB1_e d hcd.symm had.symm
    by_cases hsd : s = d <;> by_cases hsb : s = b <;> simp [hsd, hsb, h1, h2]
  have hB2_c : ∀ s, s ≠ b → s ≠ d → B2.1 c s = 0 := by
    intro s hsb hsd
    rw [lie_E_apply]
    simp [hbc.symm, hcd, hsb, hsd]
  have hB2_cd : B2.1 c d = -A.1 a b := by
    rw [lie_E_apply]
    simp only [hbc.symm, hcd, hbd.symm, ↓reduceIte, sub_zero, zero_sub, add_zero]
    rw [lie_E_apply]
    simp [hac.symm, hbc, hab.symm]
  have hB3_eq : B3 = -(B2.1 c b) • E e b - (B2.1 c d) • E e d := by
    apply so10_ext; intro r s
    rw [lie_E_apply]
    simp only [Submodule.coe_sub, Submodule.coe_smul, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, E_apply]
    have he1 : B2.1 e s = 0 := hB2_e s
    have he2 : B2.1 r e = 0 := by rw [so10_skew B2 e r, hB2_e r, neg_zero]
    simp only [he1, he2, ite_self, zero_sub, add_zero]
    by_cases hre : r = e
    · rcases hre with rfl
      by_cases hse : s = r
      · rcases hse with rfl; simp [so10_skew B2 c s]
      · by_cases hsb : s = b
        · rcases hsb with rfl; simp [hse, hbe.symm, hbd]
        · by_cases hsd : s = d
          · rcases hsd with rfl; simp [hse, hde.symm, hbd.symm]
          · simp [hse, hsb, hsd, hB2_c s hsb hsd]
    · by_cases hse : s = e
      · rcases hse with rfl
        rw [so10_skew B2 c r]
        by_cases hrb : r = b
        · rcases hrb with rfl; simp [hre, hbd]
        · by_cases hrd : r = d
          · rcases hrd with rfl; simp [hre, hbd.symm]
          · simp [hre, hrb, hrd, hB2_c r hrb hrd]
      · simp [hre, hse]
  change ⁅E d f, B3⁆ = -(A.1 a b) • E e f
  rw [hB3_eq, lie_sub, lie_smul, lie_smul, lie_E_E, lie_E_E]
  simp only [hbd.symm, hbf.symm, hde, hdf.symm, hef.symm,
    ↓reduceIte, sub_zero, add_zero, smul_zero, hB2_cd]
  rw [zero_sub, zero_add, E_symm f e, smul_neg]

lemma exists_four_other (a b : Fin 10) (hab : a ≠ b) :
    ∃ c d e f : Fin 10,
      a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
      d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  have hcard : 4 ≤ (Finset.univ.erase a |>.erase b).card := by
    have h1 : (Finset.univ.erase a : Finset (Fin 10)).card = 9 := by simp
    have hb : b ∈ (Finset.univ.erase a : Finset (Fin 10)) := by simp [hab.symm]
    rw [Finset.card_erase_of_mem hb, h1]; omega
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq hcard
  rw [Finset.card_eq_four] at hscard
  rcases hscard with ⟨c, d, e, f, hcd, hce, hcf, hde, hdf, hef, rfl⟩
  have hmem : ∀ x ∈ ({c, d, e, f} : Finset (Fin 10)), x ≠ a ∧ x ≠ b := by
    intro x hx
    have := hs hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
    exact ⟨this.2, this.1⟩
  have hc := hmem c (by simp); have hd := hmem d (by simp)
  have he := hmem e (by simp); have hf := hmem f (by simp)
  exact ⟨c, d, e, f, hc.1.symm, hd.1.symm, he.1.symm, hf.1.symm,
    hc.2.symm, hd.2.symm, he.2.symm, hf.2.symm, hcd, hce, hcf, hde, hdf, hef⟩

lemma ideal_eq_top_of_E_mem (I : LieIdeal ℂ so10) {e f : Fin 10} (hef : e ≠ f)
    (hEf : E e f ∈ I) : I = ⊤ := by
  have h1 : ∀ x : Fin 10, E x f ∈ I := by
    intro x
    by_cases hxf : x = f
    · subst hxf; rw [E_self]; exact I.zero_mem
    · by_cases hxe : x = e
      · subst hxe; exact hEf
      · have := I.lie_mem (x := E x e) hEf
        rw [lie_E_E] at this
        simp [hxe, hxf, hef] at this
        exact this
  have h2 : ∀ x y : Fin 10, E x y ∈ I := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [E_self]; exact I.zero_mem
    · by_cases hyf : y = f
      · subst hyf; exact h1 x
      · by_cases hxf : x = f
        · subst hxf; rw [E_symm]; exact I.neg_mem (h1 y)
        · have := I.lie_mem (x := E y f) (h1 x)
          rw [lie_E_E] at this
          simp only [hyf, Ne.symm hxf, Ne.symm hxy, ↓reduceIte, sub_zero, zero_sub,
            add_zero] at this
          rw [E_symm x y, neg_neg] at this
          exact this
  rw [eq_top_iff]
  intro A _
  rw [so10_eq_sum_E A]
  apply I.smul_mem
  apply I.sum_mem; intro i _
  apply I.sum_mem; intro j _
  exact I.smul_mem (A.1 i j) (h2 i j)

instance instIsSimple_so10 : LieAlgebra.IsSimple ℂ so10 where
  eq_bot_or_eq_top := by
    intro I
    by_cases h : I = ⊥
    · exact Or.inl h
    · right
      obtain ⟨A, hAI, hA0⟩ : ∃ A ∈ I, A ≠ 0 := by
        by_contra hall
        push Not at hall
        apply h
        rw [eq_bot_iff]
        intro A hA
        exact hall A hA
      obtain ⟨a, b, hab0⟩ : ∃ a b : Fin 10, A.1 a b ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hA0 (so10_ext hall)
      have hab : a ≠ b := by
        intro heq; subst heq
        have hskew := so10_skew A a a
        have : A.1 a a = 0 := by
          have : (2 : ℂ) * A.1 a a = 0 := by linear_combination hskew
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        exact hab0 this
      obtain ⟨c, d, e, f, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ :=
        exists_four_other a b hab
      have hmem : ⁅E d f, ⁅E c e, ⁅E b d, ⁅E c a, A⁆⁆⁆⁆ ∈ I :=
        I.lie_mem (I.lie_mem (I.lie_mem (I.lie_mem hAI)))
      rw [four_bracket_isolate a b c d e f hab hac had hae haf hbc hbd hbe hbf hcd hce hcf
        hde hdf hef A] at hmem
      have hEf : E e f ∈ I := by
        have := I.smul_mem (-(A.1 a b)⁻¹) hmem
        simpa [hab0] using this
      exact ideal_eq_top_of_E_mem I hef hEf
  non_abelian := by
    intro hab
    have h0 : ⁅E 0 1, E 1 2⁆ = 0 := hab.trivial (E 0 1) (E 1 2)
    rw [lie_E_E] at h0
    have hval := congr_fun (congr_fun (congr_arg Subtype.val h0) 0) 2
    simp [E_apply] at hval

/-! ### Section 2: The nilpotent element `n0 ∈ so10` of partition `[3,3,2,2]` and `adjGroup` -/

/-- Exact Gaussian integer arithmetic for instant `10 × 10` matrix verification via `decide`. -/
def zAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
def zMul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
def toC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

lemma toC_zAdd (p q : ℤ × ℤ) : toC (zAdd p q) = toC p + toC q := by
  simp only [toC, zAdd, Int.cast_add]; ring

lemma toC_zMul (p q : ℤ × ℤ) : toC (zMul p q) = toC p * toC q := by
  simp only [toC, zMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(p.2 * q.2 : ℂ) * Complex.I_sq

def sum10 (f : Fin 10 → ℤ × ℤ) : ℤ × ℤ :=
  zAdd (f 0) (zAdd (f 1) (zAdd (f 2) (zAdd (f 3) (zAdd (f 4)
    (zAdd (f 5) (zAdd (f 6) (zAdd (f 7) (zAdd (f 8) (f 9)))))))))

lemma toC_sum10 (f : Fin 10 → ℤ × ℤ) : toC (sum10 f) = ∑ k : Fin 10, toC (f k) := by
  simp only [sum10, toC_zAdd, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def zMatMul (A B : Fin 10 → Fin 10 → ℤ × ℤ) (i j : Fin 10) : ℤ × ℤ :=
  sum10 (fun k => zMul (A i k) (B k j))

def toCMat (A : Fin 10 → Fin 10 → ℤ × ℤ) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.of (fun i j => toC (A i j))

lemma toCMat_mul (A B : Fin 10 → Fin 10 → ℤ × ℤ) :
    toCMat A * toCMat B = toCMat (zMatMul A B) := by
  ext i j
  simp only [Matrix.mul_apply, toCMat, Matrix.of_apply, zMatMul, toC_sum10, toC_zMul]

lemma toCMat_transpose (A : Fin 10 → Fin 10 → ℤ × ℤ) :
    (toCMat A)ᵀ = toCMat (fun i j => A j i) := rfl

lemma toCMat_add (A B : Fin 10 → Fin 10 → ℤ × ℤ) :
    toCMat A + toCMat B = toCMat (fun i j => zAdd (A i j) (B i j)) := by
  ext i j; simp only [Matrix.add_apply, toCMat, Matrix.of_apply, toC_zAdd]

lemma toCMat_smul_int (k : ℤ) (A : Fin 10 → Fin 10 → ℤ × ℤ) :
    (k : ℂ) • toCMat A = toCMat (fun i j => zMul (k, 0) (A i j)) := by
  ext i j
  simp only [Matrix.smul_apply, toCMat, Matrix.of_apply, toC, zMul, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_zero, smul_eq_mul]
  ring

def GmatZ (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with
  | 0, 2 | 2, 0 | 3, 5 | 5, 3 | 6, 9 | 9, 6 => (1, 0)
  | 1, 1 | 4, 4 | 7, 8 | 8, 7 => (-1, 0)
  | _, _ => (0, 0)

def ULZ (i j : Fin 10) : ℤ × ℤ :=
  if i = j then (1, 0)
  else match i.1, j.1 with
    | 2, 0 | 5, 3 | 8, 7 | 9, 6 => (0, 1)
    | _, _ => (0, 0)

/-- `2 * UR` with Gaussian integer entries. -/
def UR2Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with
  | 0, 0 | 3, 3 | 6, 6 | 8, 8 => (2, 0)
  | 1, 1 | 4, 4 | 7, 7 => (0, 2)
  | 2, 2 | 5, 5 | 9, 9 => (0, -2)
  | 0, 2 | 3, 5 | 6, 9 => (1, 0)
  | 7, 8 => (0, 1)
  | _, _ => (0, 0)

/-- `2 * Umat` with Gaussian integer entries. -/
def U2Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with
  | 0, 0 | 3, 3 | 6, 6 => (2, 0)
  | 8, 7 => (-2, 0)
  | 0, 2 | 3, 5 | 6, 9 | 8, 8 => (1, 0)
  | 1, 1 | 2, 0 | 4, 4 | 5, 3 | 7, 7 | 9, 6 => (0, 2)
  | 7, 8 => (0, 1)
  | 2, 2 | 5, 5 | 9, 9 => (0, -1)
  | _, _ => (0, 0)

def n0GZ (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with
  | 0, 1 | 1, 2 | 3, 4 | 4, 5 | 6, 7 | 8, 9 => (1, 0)
  | _, _ => (0, 0)

def f0GZ (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with
  | 1, 0 | 2, 1 | 4, 3 | 5, 4 => (2, 0)
  | 7, 6 | 9, 8 => (1, 0)
  | _, _ => (0, 0)

def oneZ (i j : Fin 10) : ℤ × ℤ := if i = j then (1, 0) else (0, 0)
def zeroZ (_ _ : Fin 10) : ℤ × ℤ := (0, 0)

lemma toCMat_oneZ : toCMat oneZ = (1 : Matrix (Fin 10) (Fin 10) ℂ) := by
  ext i j; by_cases h : i = j <;> simp [toCMat, oneZ, toC, Matrix.one_apply, h]

lemma toCMat_zeroZ : toCMat zeroZ = (0 : Matrix (Fin 10) (Fin 10) ℂ) := by
  ext i j; simp [toCMat, zeroZ, toC]

def Gmat : Matrix (Fin 10) (Fin 10) ℂ := toCMat GmatZ
def UL : Matrix (Fin 10) (Fin 10) ℂ := toCMat ULZ
def UR : Matrix (Fin 10) (Fin 10) ℂ := ((2 : ℂ)⁻¹) • toCMat UR2Z
def Umat : Matrix (Fin 10) (Fin 10) ℂ := ((2 : ℂ)⁻¹) • toCMat U2Z
def n0G : Matrix (Fin 10) (Fin 10) ℂ := toCMat n0GZ
def f0G : Matrix (Fin 10) (Fin 10) ℂ := toCMat f0GZ

lemma Gmat_symm : Gmatᵀ = Gmat := by
  rw [Gmat, toCMat_transpose]; congr 1
  funext i j; revert i j; decide

lemma Gmat_sq : Gmat * Gmat = 1 := by
  rw [Gmat, toCMat_mul, ← toCMat_oneZ]; congr 1
  funext i j; revert i j; decide

lemma Umat_eq_UL_mul_UR : Umat = UL * UR := by
  rw [Umat, UL, UR, Matrix.mul_smul, toCMat_mul]; congr 2
  funext i j; revert i j; decide

lemma Umat_transpose_mul : Umatᵀ * Umat = Gmat := by
  have h4 : (toCMat U2Z)ᵀ * toCMat U2Z = (4 : ℂ) • Gmat := by
    rw [toCMat_transpose, toCMat_mul, Gmat]
    have hcast : (4 : ℂ) = ((4 : ℤ) : ℂ) := by norm_num
    rw [hcast, toCMat_smul_int]; congr 1
    funext i j; revert i j; decide
  rw [Umat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h4, smul_smul, smul_smul]
  norm_num

lemma Umat_mul_inv : Umat * (Gmat * Umatᵀ) = 1 := by
  have h1 : (Gmat * Umatᵀ) * Umat = 1 := by
    rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
  exact mul_eq_one_comm.mp h1

lemma Umat_det : Umat.det = 1 := by
  rw [Umat_eq_UL_mul_UR, Matrix.det_mul]
  have hL : UL.IsLowerTriangular := by
    intro i j hij
    have : ULZ i j = (0, 0) := by revert i j hij; decide
    simp [UL, toCMat, this, toC]
  have hR : UR.IsUpperTriangular := by
    intro i j hij
    have : UR2Z i j = (0, 0) := by revert i j hij; decide
    simp [UR, toCMat, this, toC]
  rw [Matrix.det_of_isLowerTriangular UL hL, Matrix.det_of_isUpperTriangular hR]
  simp [UL, UR, toCMat, ULZ, UR2Z, toC, Fin.prod_univ_succ]

lemma n0G_skew_G : n0Gᵀ * Gmat + Gmat * n0G = 0 := by
  rw [n0G, Gmat, toCMat_transpose, toCMat_mul, toCMat_mul, toCMat_add, ← toCMat_zeroZ]
  congr 1; funext i j; revert i j; decide

lemma f0G_skew_G : f0Gᵀ * Gmat + Gmat * f0G = 0 := by
  rw [f0G, Gmat, toCMat_transpose, toCMat_mul, toCMat_mul, toCMat_add, ← toCMat_zeroZ]
  congr 1; funext i j; revert i j; decide

lemma n0G_cube : n0G * n0G * n0G = 0 := by
  rw [n0G, toCMat_mul, toCMat_mul, ← toCMat_zeroZ]
  congr 1; funext i j; revert i j; decide

lemma f0G_cube : f0G * f0G * f0G = 0 := by
  rw [f0G, toCMat_mul, toCMat_mul, ← toCMat_zeroZ]
  congr 1; funext i j; revert i j; decide

/-- The `[3,3,2,2]` nilpotent element `n0 ∈ so10`. -/
def n0 : so10 :=
  ⟨Umat * n0G * (Gmat * Umatᵀ), by
    change (Umat * n0G * (Gmat * Umatᵀ))ᵀ = -(Umat * n0G * (Gmat * Umatᵀ))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Gmat_symm]
    have h2 : n0Gᵀ * Gmat = -(Gmat * n0G) := eq_neg_of_add_eq_zero_left n0G_skew_G
    have h3 : Gmat * n0Gᵀ = -(n0G * Gmat) := by
      have := congr_arg (fun M => Gmat * M * Gmat) h2
      simp only [Matrix.mul_assoc, Gmat_sq, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul] at this
      rwa [← Matrix.mul_assoc Gmat Gmat, Gmat_sq, Matrix.one_mul] at this
    calc Umat * Gmat * (n0Gᵀ * Umatᵀ)
        = Umat * (Gmat * n0Gᵀ) * Umatᵀ := by simp [Matrix.mul_assoc]
      _ = Umat * (-(n0G * Gmat)) * Umatᵀ := by rw [h3]
      _ = -(Umat * n0G * (Gmat * Umatᵀ)) := by simp [Matrix.mul_assoc]⟩

/-- The `sl₂` partner `f0 ∈ so10`. -/
def f0 : so10 :=
  ⟨Umat * f0G * (Gmat * Umatᵀ), by
    change (Umat * f0G * (Gmat * Umatᵀ))ᵀ = -(Umat * f0G * (Gmat * Umatᵀ))
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Gmat_symm]
    have h2 : f0Gᵀ * Gmat = -(Gmat * f0G) := eq_neg_of_add_eq_zero_left f0G_skew_G
    have h3 : Gmat * f0Gᵀ = -(f0G * Gmat) := by
      have := congr_arg (fun M => Gmat * M * Gmat) h2
      simp only [Matrix.mul_assoc, Gmat_sq, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul] at this
      rwa [← Matrix.mul_assoc Gmat Gmat, Gmat_sq, Matrix.one_mul] at this
    calc Umat * Gmat * (f0Gᵀ * Umatᵀ)
        = Umat * (Gmat * f0Gᵀ) * Umatᵀ := by simp [Matrix.mul_assoc]
      _ = Umat * (-(f0G * Gmat)) * Umatᵀ := by rw [h3]
      _ = -(Umat * f0G * (Gmat * Umatᵀ)) := by simp [Matrix.mul_assoc]⟩

lemma n0_cube : n0.1 * n0.1 * n0.1 = 0 := by
  change (Umat * n0G * (Gmat * Umatᵀ)) * (Umat * n0G * (Gmat * Umatᵀ)) *
    (Umat * n0G * (Gmat * Umatᵀ)) = 0
  have h1 : Gmat * Umatᵀ * Umat = 1 := by
    rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
  calc (Umat * n0G * (Gmat * Umatᵀ)) * (Umat * n0G * (Gmat * Umatᵀ)) *
        (Umat * n0G * (Gmat * Umatᵀ))
      = Umat * n0G * (Gmat * Umatᵀ * Umat) * n0G * (Gmat * Umatᵀ * Umat) * n0G *
        (Gmat * Umatᵀ) := by simp [Matrix.mul_assoc]
    _ = Umat * (n0G * n0G * n0G) * (Gmat * Umatᵀ) := by rw [h1]; simp [Matrix.mul_assoc]
    _ = 0 := by rw [n0G_cube]; simp

lemma f0_cube : f0.1 * f0.1 * f0.1 = 0 := by
  change (Umat * f0G * (Gmat * Umatᵀ)) * (Umat * f0G * (Gmat * Umatᵀ)) *
    (Umat * f0G * (Gmat * Umatᵀ)) = 0
  have h1 : Gmat * Umatᵀ * Umat = 1 := by
    rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
  calc (Umat * f0G * (Gmat * Umatᵀ)) * (Umat * f0G * (Gmat * Umatᵀ)) *
        (Umat * f0G * (Gmat * Umatᵀ))
      = Umat * f0G * (Gmat * Umatᵀ * Umat) * f0G * (Gmat * Umatᵀ * Umat) * f0G *
        (Gmat * Umatᵀ) := by simp [Matrix.mul_assoc]
    _ = Umat * (f0G * f0G * f0G) * (Gmat * Umatᵀ) := by rw [h1]; simp [Matrix.mul_assoc]
    _ = 0 := by rw [f0G_cube]; simp

lemma ad_pow_five_eq_zero_of_cube_zero {y : so10} (hy : y.1 * y.1 * y.1 = 0) :
    (LieAlgebra.ad ℂ so10 y) ^ 5 = 0 := by
  apply LinearMap.ext; intro X
  apply Subtype.ext
  have h1 : ∀ A : so10, ((LieAlgebra.ad ℂ so10 y) A).1 = y.1 * A.1 - A.1 * y.1 := fun _ => rfl
  change (((LieAlgebra.ad ℂ so10 y) ^ 5) X).1 = 0
  simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, h1]
  have hy3 : y.1 * (y.1 * y.1) = 0 := by rw [← Matrix.mul_assoc, hy]
  have hl : ∀ M : Matrix (Fin 10) (Fin 10) ℂ, y.1 * (y.1 * (y.1 * M)) = 0 := by
    intro M; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hy, Matrix.zero_mul]
  simp only [mul_sub, sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hy3, hl,
    Matrix.mul_zero, sub_zero, zero_sub, neg_zero]

lemma n0_isNilpotent : IsNilpotent (LieAlgebra.ad ℂ so10 n0) :=
  ⟨5, ad_pow_five_eq_zero_of_cube_zero n0_cube⟩

/-! ### Section 3: Matrix exponentials, `adjGroup`, and invariance -/

/-- Truncated exponential `1 + A + (1/2) A^2` for matrices with `A^3 = 0`. -/
def exp3 (A : Matrix (Fin 10) (Fin 10) ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  1 + A + ((2 : ℂ)⁻¹) • (A * A)

lemma exp3_transpose_of_skew {A : Matrix (Fin 10) (Fin 10) ℂ} (hA : Aᵀ = -A) :
    (exp3 A)ᵀ = exp3 (-A) := by
  simp only [exp3, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    Matrix.transpose_mul, hA, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

lemma exp3_mul_exp3_neg {A : Matrix (Fin 10) (Fin 10) ℂ} (hA : A * A * A = 0) :
    exp3 A * exp3 (-A) = 1 := by
  have hA3 : A * (A * A) = 0 := by rw [← Matrix.mul_assoc, hA]
  have hA4 : A * A * (A * A) = 0 := by rw [← Matrix.mul_assoc, hA, Matrix.zero_mul]
  simp only [exp3, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, hA, hA3, hA4,
    smul_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

lemma finrank_so10_ge_five : 5 ≤ Module.finrank ℂ so10 := by
  let v : Fin 5 → so10 := fun k => E 0 ⟨k.1 + 1, by omega⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congr_fun (congr_fun (congr_arg Subtype.val hc) 0) ⟨k.1 + 1, by omega⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
      Submodule.coe_zero, Matrix.zero_apply, smul_eq_mul, v, E_apply] at h0
    rw [Finset.sum_eq_single k] at h0
    · have hne0 : (0 : Fin 10) ≠ ⟨k.1 + 1, by omega⟩ := by
        intro h; exact Nat.succ_ne_zero k.1 (congr_arg Fin.val h).symm
      simp [hne0] at h0
      exact h0
    · intro j _ hjk
      have hne : j.1 + 1 ≠ k.1 + 1 := by omega
      have hne' : (⟨k.1 + 1, by omega⟩ : Fin 10) ≠ ⟨j.1 + 1, by omega⟩ := by
        intro heq; exact hne (congr_arg Fin.val heq).symm
      simp [hne', Nat.succ_ne_zero]
    · simp
  simpa using hli.fintype_card_le_finrank

/-- Conjugation by an orthogonal matrix `g` (`gᵀ * g = 1`, `g * gᵀ = 1`) as a linear equiv on `so10`. -/
def conjEquiv (g : Matrix (Fin 10) (Fin 10) ℂ) (hgt : gᵀ * g = 1) (hg : g * gᵀ = 1) :
    so10 ≃ₗ[ℂ] so10 where
  toFun X := ⟨g * X.1 * gᵀ, by
    change (g * X.1 * gᵀ)ᵀ = -(g * X.1 * gᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, X.2]
    simp [Matrix.mul_assoc]⟩
  invFun X := ⟨gᵀ * X.1 * g, by
    change (gᵀ * X.1 * g)ᵀ = -(gᵀ * X.1 * g)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, X.2]
    simp [Matrix.mul_assoc]⟩
  map_add' X Y := by apply Subtype.ext; simp [mul_add, add_mul]
  map_smul' c X := by apply Subtype.ext; simp [Matrix.mul_smul, Matrix.smul_mul]
  left_inv X := by
    apply Subtype.ext
    change gᵀ * (g * X.1 * gᵀ) * g = X.1
    calc gᵀ * (g * X.1 * gᵀ) * g = (gᵀ * g) * X.1 * (gᵀ * g) := by simp [Matrix.mul_assoc]
      _ = X.1 := by rw [hgt, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    apply Subtype.ext
    change g * (gᵀ * X.1 * g) * gᵀ = X.1
    calc g * (gᵀ * X.1 * g) * gᵀ = (g * gᵀ) * X.1 * (g * gᵀ) := by simp [Matrix.mul_assoc]
      _ = X.1 := by rw [hg, Matrix.one_mul, Matrix.mul_one]

lemma conjEquiv_mul (g₁ g₂ : Matrix (Fin 10) (Fin 10) ℂ)
    (h1t : g₁ᵀ * g₁ = 1) (h1 : g₁ * g₁ᵀ = 1)
    (h2t : g₂ᵀ * g₂ = 1) (h2 : g₂ * g₂ᵀ = 1) :
    conjEquiv g₁ h1t h1 * conjEquiv g₂ h2t h2 =
      conjEquiv (g₁ * g₂)
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g₁ᵀ, h1t, Matrix.one_mul, h2t])
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g₂, h2, Matrix.one_mul, h1]) := by
  ext X i j
  change (g₁ * (g₂ * X.1 * g₂ᵀ) * g₁ᵀ) i j = ((g₁ * g₂) * X.1 * (g₁ * g₂)ᵀ) i j
  rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]

lemma expAdMap_eq_conjEquiv {y : so10} (hy : y.1 * y.1 * y.1 = 0) :
    (conjEquiv (exp3 y.1)
      (by rw [exp3_transpose_of_skew y.2]; exact mul_eq_one_comm.mp (exp3_mul_exp3_neg hy))
      (by rw [exp3_transpose_of_skew y.2]; exact exp3_mul_exp3_neg hy) : Module.End ℂ so10) =
    expAdMap y := by
  have h5 : (LieAlgebra.ad ℂ so10 y) ^ 5 = 0 := ad_pow_five_eq_zero_of_cube_zero hy
  have hge : 5 ≤ Module.finrank ℂ so10 + 1 := by have := finrank_so10_ge_five; omega
  ext X i j
  change (exp3 y.1 * X.1 * (exp3 y.1)ᵀ) i j = (expAdMap y X).1 i j
  rw [exp3_transpose_of_skew y.2]
  have hsum : expAdMap y = ∑ k ∈ Finset.range 5, ((k.factorial : ℂ)⁻¹) • (LieAlgebra.ad ℂ so10 y) ^ k := by
    rw [expAdMap]
    symm
    apply Finset.sum_subset (Finset.range_mono hge)
    intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, h5, zero_mul, smul_zero]
  rw [hsum]
  suffices hmat : exp3 y.1 * X.1 * exp3 (-y.1) =
      (((0 : ℕ).factorial : ℂ)⁻¹ • (((LieAlgebra.ad ℂ so10 y) ^ 0) X).1 +
       ((1 : ℕ).factorial : ℂ)⁻¹ • (((LieAlgebra.ad ℂ so10 y) ^ 1) X).1 +
       ((2 : ℕ).factorial : ℂ)⁻¹ • (((LieAlgebra.ad ℂ so10 y) ^ 2) X).1 +
       ((3 : ℕ).factorial : ℂ)⁻¹ • (((LieAlgebra.ad ℂ so10 y) ^ 3) X).1 +
       ((4 : ℕ).factorial : ℂ)⁻¹ • (((LieAlgebra.ad ℂ so10 y) ^ 4) X).1) by
    simpa [Finset.sum_range_succ, Matrix.add_apply, Matrix.smul_apply] using
      congr_fun (congr_fun hmat i) j
  have h1 : ∀ A : so10, ((LieAlgebra.ad ℂ so10 y) A).1 = y.1 * A.1 - A.1 * y.1 := fun _ => rfl
  have hy3 : y.1 * (y.1 * y.1) = 0 := by rw [← Matrix.mul_assoc, hy]
  have hl : ∀ M : Matrix (Fin 10) (Fin 10) ℂ, y.1 * (y.1 * (y.1 * M)) = 0 := by
    intro M; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hy, Matrix.zero_mul]
  simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, h1, exp3,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, inv_one, one_smul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
    Matrix.mul_assoc, hy3, hl, Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_sub, neg_zero]
  ext r s
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma conjEquiv_exp3_mem_adjGroup {y : so10} (hy : y.1 * y.1 * y.1 = 0) :
    conjEquiv (exp3 y.1)
      (by rw [exp3_transpose_of_skew y.2]; exact mul_eq_one_comm.mp (exp3_mul_exp3_neg hy))
      (by rw [exp3_transpose_of_skew y.2]; exact exp3_mul_exp3_neg hy) ∈ adjGroup so10 := by
  apply Subgroup.subset_closure
  exact ⟨y, ⟨5, ad_pow_five_eq_zero_of_cube_zero hy⟩, expAdMap_eq_conjEquiv hy⟩

lemma sum_fin10 (f : Fin 10 → ℂ) :
    ∑ k : Fin 10, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Integer-matrix decomposition of `W_G(s) = exp3(s•n0G) * exp3(-s⁻¹•f0G) * exp3(s•n0G)`. -/
def Wp2Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 0, 2 | 3, 5 => (1, 0) | _, _ => (0, 0)
def Wp1Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 6, 7 | 8, 9 => (1, 0) | _, _ => (0, 0)
def W0Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 1, 1 | 4, 4 => (-1, 0) | _, _ => (0, 0)
def Wm1Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 7, 6 | 9, 8 => (-1, 0) | _, _ => (0, 0)
def Wm2Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 2, 0 | 5, 3 => (2, 0) | _, _ => (0, 0)

def zMatSub (A B : Fin 10 → Fin 10 → ℤ × ℤ) (i j : Fin 10) : ℤ × ℤ :=
  zAdd (A i j) (zMul (-1, 0) (B i j))

lemma zMat_decide_eq (A B : Fin 10 → Fin 10 → ℤ × ℤ) (h : ∀ i j, A i j = B i j) :
    toCMat A = toCMat B := by
  congr 1; funext i j; exact h i j

/-- Instant algebraic identity for `exp3(s•n0G) * exp3(-s⁻¹•f0G) * exp3(s•n0G)` via integer matrices. -/
def N2Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 0, 2 | 3, 5 => (1, 0) | _, _ => (0, 0)
def F2Z (i j : Fin 10) : ℤ × ℤ :=
  match i.1, j.1 with | 2, 0 | 5, 3 => (4, 0) | _, _ => (0, 0)
def NFZ (i j : Fin 10) : ℤ × ℤ := zMatMul n0GZ f0GZ i j
def N2FZ (i j : Fin 10) : ℤ × ℤ := zMatMul N2Z f0GZ i j
def NF2Z (i j : Fin 10) : ℤ × ℤ := zMatMul n0GZ F2Z i j
def N2F2Z (i j : Fin 10) : ℤ × ℤ := zMatMul N2Z F2Z i j

lemma W_G_eq (s : ℂ) (hs : s ≠ 0) :
    exp3 (s • n0G) * exp3 ((-s⁻¹) • f0G) * exp3 (s • n0G) =
      (s ^ 2 / 2) • toCMat Wp2Z + s • toCMat Wp1Z + toCMat W0Z +
      s⁻¹ • toCMat Wm1Z + (s ^ 2)⁻¹ • toCMat Wm2Z := by
  have hN2 : n0G * n0G = toCMat N2Z := by
    rw [n0G, toCMat_mul]; apply zMat_decide_eq; decide
  have hF2 : f0G * f0G = toCMat F2Z := by
    rw [f0G, toCMat_mul]; apply zMat_decide_eq; decide
  have h1 : exp3 (s • n0G) =
      toCMat oneZ + s • toCMat n0GZ + (s ^ 2 / 2) • toCMat N2Z := by
    rw [exp3, toCMat_oneZ, Matrix.smul_mul, Matrix.mul_smul, hN2, n0G, smul_smul, smul_smul]
    congr 1; congr 1; ring
  have h2 : exp3 ((-s⁻¹) • f0G) =
      toCMat oneZ + (-s⁻¹) • toCMat f0GZ + ((s ^ 2)⁻¹ / 2) • toCMat F2Z := by
    rw [exp3, toCMat_oneZ, Matrix.smul_mul, Matrix.mul_smul, hF2, f0G, smul_smul, smul_smul]
    congr 1; congr 1; field_simp [hs]
  rw [h1, h2]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, toCMat_mul]
  have h_oneL : ∀ A, zMatMul oneZ A = A := fun A => by
    funext i j; simp only [zMatMul, oneZ, sum10]
    fin_cases i <;> simp [zAdd, zMul]
  have h_oneR : ∀ A, zMatMul A oneZ = A := fun A => by
    funext i j; simp only [zMatMul, oneZ, sum10]
    fin_cases j <;> simp [zAdd, zMul]
  simp only [h_oneL, h_oneR]
  -- Simplify intermediate products to compact definitions
  have eN2 : toCMat (zMatMul n0GZ n0GZ) = toCMat N2Z := by apply zMat_decide_eq; decide
  have eN2N : toCMat (zMatMul N2Z n0GZ) = 0 := by rw [← toCMat_zeroZ]; apply zMat_decide_eq; decide
  have eNN2 : toCMat (zMatMul n0GZ N2Z) = 0 := by rw [← toCMat_zeroZ]; apply zMat_decide_eq; decide
  have eN2N2 : toCMat (zMatMul N2Z N2Z) = 0 := by rw [← toCMat_zeroZ]; apply zMat_decide_eq; decide
  have eN2FN2 : toCMat (zMatMul (zMatMul N2Z f0GZ) N2Z) = 0 := by
    rw [← toCMat_zeroZ]; apply zMat_decide_eq; decide
  rw [eN2, eN2N, eNN2, eN2N2, eN2FN2]
  simp only [smul_zero, add_zero, zero_add]
  -- Define compact explicit matrices for the remaining products
  have h_p2 : toCMat (fun i j =>
      zAdd (zMul (16, 0) (N2Z i j))
      (zAdd (zMul (-4, 0) (zMatMul (zMatMul n0GZ f0GZ) N2Z i j))
      (zAdd (zMul (-4, 0) (zMatMul (zMatMul N2Z f0GZ) n0GZ i j))
            (zMatMul (zMatMul N2Z F2Z) N2Z i j)))) = (4 : ℂ) • toCMat Wp2Z := by
    rw [show (4 : ℂ) = ((4 : ℤ) : ℂ) by norm_num, toCMat_smul_int]
    apply zMat_decide_eq; decide
  have h_p1 : toCMat (fun i j =>
      zAdd (zMul (16, 0) (n0GZ i j))
      (zAdd (zMul (-4, 0) (zMatMul f0GZ N2Z i j))
      (zAdd (zMul (-8, 0) (zMatMul (zMatMul n0GZ f0GZ) n0GZ i j))
      (zAdd (zMul (-4, 0) (zMatMul N2Z f0GZ i j))
      (zAdd (zMul (2, 0) (zMatMul (zMatMul n0GZ F2Z) N2Z i j))
            (zMul (2, 0) (zMatMul (zMatMul N2Z F2Z) n0GZ i j))))))) = (8 : ℂ) • toCMat Wp1Z := by
    rw [show (8 : ℂ) = ((8 : ℤ) : ℂ) by norm_num, toCMat_smul_int]
    apply zMat_decide_eq; decide
  have h_p0 : toCMat (fun i j =>
      zAdd (zMul (8, 0) (oneZ i j))
      (zAdd (zMul (-8, 0) (zMatMul f0GZ n0GZ i j))
      (zAdd (zMul (-8, 0) (zMatMul n0GZ f0GZ i j))
      (zAdd (zMul (2, 0) (zMatMul F2Z N2Z i j))
      (zAdd (zMul (4, 0) (zMatMul (zMatMul n0GZ F2Z) n0GZ i j))
            (zMul (2, 0) (zMatMul N2Z F2Z i j))))))) = (8 : ℂ) • toCMat W0Z := by
    rw [show (8 : ℂ) = ((8 : ℤ) : ℂ) by norm_num, toCMat_smul_int]
    apply zMat_decide_eq; decide
  have h_m1 : toCMat (fun i j =>
      zAdd (zMul (-8, 0) (f0GZ i j))
      (zAdd (zMul (4, 0) (zMatMul F2Z n0GZ i j))
            (zMul (4, 0) (zMatMul n0GZ F2Z i j)))) = (8 : ℂ) • toCMat Wm1Z := by
    rw [show (8 : ℂ) = ((8 : ℤ) : ℂ) by norm_num, toCMat_smul_int]
    apply zMat_decide_eq; decide
  have h_m2 : toCMat F2Z = (2 : ℂ) • toCMat Wm2Z := by
    rw [show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num, toCMat_smul_int]
    apply zMat_decide_eq; decide
  ext i j
  have ep2 := congr_fun (congr_fun h_p2 i) j
  have ep1 := congr_fun (congr_fun h_p1 i) j
  have ep0 := congr_fun (congr_fun h_p0 i) j
  have em1 := congr_fun (congr_fun h_m1 i) j
  have em2 := congr_fun (congr_fun h_m2 i) j
  have htoC_int : ∀ n : ℤ, toC (n, 0) = (n : ℂ) := fun n => by simp [toC]
  simp only [toCMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, toC_zAdd, toC_zMul,
    htoC_int, Int.cast_ofNat, Int.cast_neg, Int.cast_one] at ep2 ep1 ep0 em1 em2
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, toCMat, Matrix.of_apply]
  field_simp [hs]
  linear_combination (s ^ 4 : ℂ) * ep2 + (s ^ 3 : ℂ) * ep1 + (s ^ 2 : ℂ) * ep0 +
    (s : ℂ) * em1 + (4 : ℂ) * em2

/-- Diagonal scaling matrix `D(t)` from `W_G(t) * W_G(-1)`. -/
def scaleDiag (t : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal fun i =>
    match i.1 with
    | 0 | 3 => t ^ 2
    | 1 | 4 => 1
    | 2 | 5 => (t ^ 2)⁻¹
    | 6 | 8 => t
    | _ => t⁻¹

lemma W_G_mul_eq (t : ℂ) (ht0 : t ≠ 0) :
    (exp3 (t • n0G) * exp3 ((-t⁻¹) • f0G) * exp3 (t • n0G)) *
      (exp3 ((-1 : ℂ) • n0G) * exp3 ((-(-1 : ℂ)⁻¹) • f0G) * exp3 ((-1 : ℂ) • n0G)) = scaleDiag t := by
  rw [W_G_eq t ht0, W_G_eq (-1) (by norm_num)]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, toCMat_mul]
  have hz : ∀ A B : Fin 10 → Fin 10 → ℤ × ℤ, (∀ i j, zMatMul A B i j = (0, 0)) →
      toCMat (zMatMul A B) = 0 := fun A B h => by rw [← toCMat_zeroZ]; exact zMat_decide_eq _ _ h
  have hz1 : toCMat (zMatMul Wp2Z Wp2Z) = 0 := hz _ _ (by decide)
  have hz2 : toCMat (zMatMul Wp2Z Wp1Z) = 0 := hz _ _ (by decide)
  have hz3 : toCMat (zMatMul Wp2Z W0Z) = 0 := hz _ _ (by decide)
  have hz4 : toCMat (zMatMul Wp2Z Wm1Z) = 0 := hz _ _ (by decide)
  have hz5 : toCMat (zMatMul Wp1Z Wp2Z) = 0 := hz _ _ (by decide)
  have hz6 : toCMat (zMatMul Wp1Z Wp1Z) = 0 := hz _ _ (by decide)
  have hz7 : toCMat (zMatMul Wp1Z W0Z) = 0 := hz _ _ (by decide)
  have hz8 : toCMat (zMatMul Wp1Z Wm2Z) = 0 := hz _ _ (by decide)
  have hz9 : toCMat (zMatMul W0Z Wp2Z) = 0 := hz _ _ (by decide)
  have hz10 : toCMat (zMatMul W0Z Wp1Z) = 0 := hz _ _ (by decide)
  have hz11 : toCMat (zMatMul W0Z Wm1Z) = 0 := hz _ _ (by decide)
  have hz12 : toCMat (zMatMul W0Z Wm2Z) = 0 := hz _ _ (by decide)
  have hz13 : toCMat (zMatMul Wm1Z Wp2Z) = 0 := hz _ _ (by decide)
  have hz14 : toCMat (zMatMul Wm1Z W0Z) = 0 := hz _ _ (by decide)
  have hz15 : toCMat (zMatMul Wm1Z Wm1Z) = 0 := hz _ _ (by decide)
  have hz16 : toCMat (zMatMul Wm1Z Wm2Z) = 0 := hz _ _ (by decide)
  have hz17 : toCMat (zMatMul Wm2Z Wp1Z) = 0 := hz _ _ (by decide)
  have hz18 : toCMat (zMatMul Wm2Z W0Z) = 0 := hz _ _ (by decide)
  have hz19 : toCMat (zMatMul Wm2Z Wm1Z) = 0 := hz _ _ (by decide)
  have hz20 : toCMat (zMatMul Wm2Z Wm2Z) = 0 := hz _ _ (by decide)
  rw [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13, hz14, hz15, hz16,
    hz17, hz18, hz19, hz20]
  simp only [smul_zero, add_zero, zero_add]
  have hdiag : ∀ (M : Fin 10 → Fin 10 → ℤ × ℤ) (v : Fin 10 → ℤ × ℤ),
      (∀ i j, M i j = if i = j then v i else (0, 0)) →
      ∀ i j, toCMat M i j = if i = j then toC (v i) else 0 := by
    intro M v h i j; simp only [toCMat, Matrix.of_apply, h]; split_ifs <;> simp [toC]
  have hA := hdiag (zMatMul Wp2Z Wm2Z) (fun i => match i.1 with | 0 | 3 => (2, 0) | _ => (0, 0)) (by decide)
  have hB := hdiag (zMatMul Wp1Z Wm1Z) (fun i => match i.1 with | 6 | 8 => (-1, 0) | _ => (0, 0)) (by decide)
  have hC := hdiag (zMatMul W0Z W0Z) (fun i => match i.1 with | 1 | 4 => (1, 0) | _ => (0, 0)) (by decide)
  have hE := hdiag (zMatMul Wm1Z Wp1Z) (fun i => match i.1 with | 7 | 9 => (-1, 0) | _ => (0, 0)) (by decide)
  have hF := hdiag (zMatMul Wm2Z Wp2Z) (fun i => match i.1 with | 2 | 5 => (2, 0) | _ => (0, 0)) (by decide)
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA, hB, hC, hE, hF,
    scaleDiag, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> (simp only [toC, ↓reduceIte]; field_simp [ht0]; ring)
  · simp [hij]

/-- Every nonzero scalar multiple of `n0` lies in `nilpotentOrbit n0`. -/
lemma scale_mem_nilpotentOrbit (c : ℂˣ) : (c : ℂ) • n0 ∈ nilpotentOrbit n0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) (by norm_num : 0 < 2)
  have ht2 : t * t = (c : ℂ) := by simpa [sq] using ht
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ht2; exact c.ne_zero ht2.symm
  have hmem : ∀ s : ℂ, s ≠ 0 →
      ∃ φ ∈ adjGroup so10, ∀ X : so10, (φ X).1 =
        (exp3 (s • n0.1) * exp3 ((-s⁻¹) • f0.1) * exp3 (s • n0.1)) * X.1 *
        (exp3 (s • n0.1) * exp3 ((-s⁻¹) • f0.1) * exp3 (s • n0.1))ᵀ := by
    intro s _
    have hn : (s • n0).1 * (s • n0).1 * (s • n0).1 = 0 := by
      simp [Matrix.smul_mul, n0_cube]
    have hf : ((-s⁻¹) • f0).1 * ((-s⁻¹) • f0).1 * ((-s⁻¹) • f0).1 = 0 := by
      simp [Matrix.smul_mul, f0_cube]
    have h1 := conjEquiv_exp3_mem_adjGroup hn
    have h2 := conjEquiv_exp3_mem_adjGroup hf
    refine ⟨_ * _ * _, Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h1, ?_⟩
    intro X
    rw [conjEquiv_mul, conjEquiv_mul]
    rfl
  obtain ⟨φt, hφt_mem, hφt⟩ := hmem t ht0
  obtain ⟨φ1, hφ1_mem, hφ1⟩ := hmem (-1) (by norm_num)
  refine ⟨φt * φ1, Subgroup.mul_mem _ hφt_mem hφ1_mem, ?_⟩
  apply Subtype.ext
  change (φt (φ1 n0)).1 = (c : ℂ) • n0.1
  rw [hφt, hφ1]
  set Wt := exp3 (t • n0.1) * exp3 ((-t⁻¹) • f0.1) * exp3 (t • n0.1)
  set W1 := exp3 ((-1 : ℂ) • n0.1) * exp3 ((-(-1 : ℂ)⁻¹) • f0.1) * exp3 ((-1 : ℂ) • n0.1)
  have hexp_conj : ∀ (M : Matrix (Fin 10) (Fin 10) ℂ),
      exp3 (Umat * M * (Gmat * Umatᵀ)) = Umat * exp3 M * (Gmat * Umatᵀ) := by
    intro M
    have h1 : Gmat * Umatᵀ * Umat = 1 := by rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
    simp only [exp3, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Umat_mul_inv]
    congr 2
    calc Umat * M * (Gmat * Umatᵀ) * (Umat * M * (Gmat * Umatᵀ))
        = Umat * M * (Gmat * Umatᵀ * Umat) * M * (Gmat * Umatᵀ) := by simp [Matrix.mul_assoc]
      _ = Umat * (M * M) * (Gmat * Umatᵀ) := by rw [h1]; simp [Matrix.mul_assoc]
  have hWG : ∀ s : ℂ,
      exp3 (s • n0.1) * exp3 ((-s⁻¹) • f0.1) * exp3 (s • n0.1) =
      Umat * (exp3 (s • n0G) * exp3 ((-s⁻¹) • f0G) * exp3 (s • n0G)) * (Gmat * Umatᵀ) := by
    intro s
    have h1 : Gmat * Umatᵀ * Umat = 1 := by rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
    have hsn : s • n0.1 = Umat * (s • n0G) * (Gmat * Umatᵀ) := by
      change s • (Umat * n0G * (Gmat * Umatᵀ)) = _; simp [Matrix.mul_smul]
    have hsf : (-s⁻¹) • f0.1 = Umat * ((-s⁻¹) • f0G) * (Gmat * Umatᵀ) := by
      change (-s⁻¹) • (Umat * f0G * (Gmat * Umatᵀ)) = _; simp [Matrix.mul_smul]
    rw [hsn, hsf, hexp_conj, hexp_conj]
    calc Umat * exp3 (s • n0G) * (Gmat * Umatᵀ) * (Umat * exp3 ((-s⁻¹) • f0G) * (Gmat * Umatᵀ)) *
          (Umat * exp3 (s • n0G) * (Gmat * Umatᵀ))
        = Umat * exp3 (s • n0G) * (Gmat * Umatᵀ * Umat) * exp3 ((-s⁻¹) • f0G) *
          (Gmat * Umatᵀ * Umat) * exp3 (s • n0G) * (Gmat * Umatᵀ) := by simp [Matrix.mul_assoc]
      _ = Umat * (exp3 (s • n0G) * exp3 ((-s⁻¹) • f0G) * exp3 (s • n0G)) * (Gmat * Umatᵀ) := by
          rw [h1]; simp [Matrix.mul_assoc]
  let D : Matrix (Fin 10) (Fin 10) ℂ := scaleDiag t
  let Dinv : Matrix (Fin 10) (Fin 10) ℂ := scaleDiag t⁻¹
  have hW_eq : (exp3 (t • n0G) * exp3 ((-t⁻¹) • f0G) * exp3 (t • n0G)) *
      (exp3 ((-1 : ℂ) • n0G) * exp3 ((-(-1 : ℂ)⁻¹) • f0G) * exp3 ((-1 : ℂ) • n0G)) = D :=
    W_G_mul_eq t ht0
  have hD_n0G : D * n0G * Dinv = (t * t) • n0G := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, D, Dinv, scaleDiag, n0G, toCMat, Matrix.of_apply]
    by_cases h0 : n0GZ i j = (0, 0)
    · simp [h0, toC]
    · fin_cases i <;> fin_cases j <;>
        (dsimp only [n0GZ] at h0 ⊢;
         first
         | exact absurd rfl h0
         | (simp only [toC, Int.cast_one, Int.cast_zero, zero_mul, add_zero, mul_one];
            field_simp [ht0]; try ring))
  have hD_inv : D * Dinv = 1 := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, D, Dinv, scaleDiag, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> (simp only [↓reduceIte]; field_simp [ht0])
    · simp [hij]
  have hWtW1 : Wt * W1 = Umat * D * (Gmat * Umatᵀ) := by
    have h1 : Gmat * Umatᵀ * Umat = 1 := by rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
    change (exp3 (t • n0.1) * exp3 ((-t⁻¹) • f0.1) * exp3 (t • n0.1)) *
      (exp3 ((-1 : ℂ) • n0.1) * exp3 ((-(-1 : ℂ)⁻¹) • f0.1) * exp3 ((-1 : ℂ) • n0.1)) = _
    rw [hWG t, hWG (-1)]
    have hassoc : ∀ A B : Matrix (Fin 10) (Fin 10) ℂ,
        (Umat * A * (Gmat * Umatᵀ)) * (Umat * B * (Gmat * Umatᵀ)) =
          Umat * (A * B) * (Gmat * Umatᵀ) := by
      intro A B
      calc (Umat * A * (Gmat * Umatᵀ)) * (Umat * B * (Gmat * Umatᵀ))
          = Umat * A * (Gmat * Umatᵀ * Umat) * B * (Gmat * Umatᵀ) := by simp [Matrix.mul_assoc]
        _ = Umat * (A * B) * (Gmat * Umatᵀ) := by rw [h1]; simp [Matrix.mul_assoc]
    rw [hassoc, hW_eq]
  have hWtW1_t : (Wt * W1)ᵀ = Umat * Dinv * (Gmat * Umatᵀ) := by
    have h1 : Gmat * Umatᵀ * Umat = 1 := by rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
    have hexp_orth : ∀ (A : Matrix (Fin 10) (Fin 10) ℂ), Aᵀ = -A → A * A * A = 0 →
        exp3 A * (exp3 A)ᵀ = 1 := fun A hsk hc => by
      rw [exp3_transpose_of_skew hsk]; exact exp3_mul_exp3_neg hc
    have hW_orth : ∀ (s : ℂ),
        let Ws := exp3 (s • n0.1) * exp3 ((-s⁻¹) • f0.1) * exp3 (s • n0.1)
        Ws * Wsᵀ = 1 := by
      intro s
      have hn : (s • n0.1) * (s • n0.1) * (s • n0.1) = 0 := by
        simp [Matrix.smul_mul, n0_cube]
      have hf : ((-s⁻¹) • f0.1) * ((-s⁻¹) • f0.1) * ((-s⁻¹) • f0.1) = 0 := by
        simp [Matrix.smul_mul, f0_cube]
      have h1' := hexp_orth (s • n0.1) (s • n0).2 hn
      have h2' := hexp_orth ((-s⁻¹) • f0.1) ((-s⁻¹) • f0).2 hf
      dsimp only
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc exp3 (s • n0.1) * exp3 ((-s⁻¹) • f0.1) * exp3 (s • n0.1) *
            ((exp3 (s • n0.1))ᵀ * ((exp3 ((-s⁻¹) • f0.1))ᵀ * (exp3 (s • n0.1))ᵀ))
          = exp3 (s • n0.1) * exp3 ((-s⁻¹) • f0.1) * (exp3 (s • n0.1) * (exp3 (s • n0.1))ᵀ) *
            (exp3 ((-s⁻¹) • f0.1))ᵀ * (exp3 (s • n0.1))ᵀ := by simp [Matrix.mul_assoc]
        _ = exp3 (s • n0.1) * (exp3 ((-s⁻¹) • f0.1) * (exp3 ((-s⁻¹) • f0.1))ᵀ) *
            (exp3 (s • n0.1))ᵀ := by rw [h1']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [h2', Matrix.mul_one]; exact h1'
    have horth : (Wt * W1) * (Wt * W1)ᵀ = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W1, hW_orth (-1),
        Matrix.one_mul, hW_orth t]
    have hprod : (Wt * W1) * (Umat * Dinv * (Gmat * Umatᵀ)) = 1 := by
      rw [hWtW1]
      calc Umat * D * (Gmat * Umatᵀ) * (Umat * Dinv * (Gmat * Umatᵀ))
          = Umat * D * (Gmat * Umatᵀ * Umat) * Dinv * (Gmat * Umatᵀ) := by simp [Matrix.mul_assoc]
        _ = Umat * (D * Dinv) * (Gmat * Umatᵀ) := by rw [h1]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hD_inv, Matrix.mul_one, Umat_mul_inv]
    have hleft : (Wt * W1)ᵀ * (Wt * W1) = 1 := mul_eq_one_comm.mp horth
    calc (Wt * W1)ᵀ = (Wt * W1)ᵀ * ((Wt * W1) * (Umat * Dinv * (Gmat * Umatᵀ))) := by rw [hprod, Matrix.mul_one]
      _ = ((Wt * W1)ᵀ * (Wt * W1)) * (Umat * Dinv * (Gmat * Umatᵀ)) := by simp [Matrix.mul_assoc]
      _ = Umat * Dinv * (Gmat * Umatᵀ) := by rw [hleft, Matrix.one_mul]
  have h1 : Gmat * Umatᵀ * Umat = 1 := by rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
  change Wt * (W1 * n0.1 * W1ᵀ) * Wtᵀ = (c : ℂ) • n0.1
  calc Wt * (W1 * n0.1 * W1ᵀ) * Wtᵀ
      = (Wt * W1) * n0.1 * (Wt * W1)ᵀ := by
        conv_rhs => rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = (Umat * D * (Gmat * Umatᵀ)) * (Umat * n0G * (Gmat * Umatᵀ)) * (Umat * Dinv * (Gmat * Umatᵀ)) := by
        rw [hWtW1_t, hWtW1]; rfl
    _ = Umat * D * (Gmat * Umatᵀ * Umat) * n0G * (Gmat * Umatᵀ * Umat) * Dinv * (Gmat * Umatᵀ) := by
        simp [Matrix.mul_assoc]
    _ = Umat * (D * n0G * Dinv) * (Gmat * Umatᵀ) := by rw [h1]; simp [Matrix.mul_assoc]
    _ = Umat * ((t * t) • n0G) * (Gmat * Umatᵀ) := by rw [hD_n0G]
    _ = (c : ℂ) • n0.1 := by
        rw [← ht2]; change _ = (t * t) • (Umat * n0G * (Gmat * Umatᵀ)); simp [Matrix.mul_smul]

/-! ### Section 3b: Signed permutation matrices in `adjGroup` and `adjGroup`-invariance -/

/-- Diagonal matrix with `-1` at `i, j` and `+1` elsewhere. -/
def diagFlipMat (i j : Fin 10) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal fun r => if r = i ∨ r = j then (-1 : ℂ) else 1

/-- 90-degree rotation in the `(i, j)`-plane (`e_i ↦ -e_j`, `e_j ↦ e_i`, fixing others). -/
def rot90Mat (i j : Fin 10) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.of fun r s =>
    if r = i ∧ s = j then 1
    else if r = j ∧ s = i then -1
    else if r = s ∧ r ≠ i ∧ r ≠ j then 1
    else 0

lemma diagFlipMat_orth (i j : Fin 10) :
    (diagFlipMat i j)ᵀ * diagFlipMat i j = 1 ∧ diagFlipMat i j * (diagFlipMat i j)ᵀ = 1 := by
  have hsym : (diagFlipMat i j)ᵀ = diagFlipMat i j := Matrix.diagonal_transpose _
  have hsq : diagFlipMat i j * diagFlipMat i j = 1 := by
    rw [diagFlipMat, Matrix.diagonal_mul_diagonal]
    ext r s; by_cases hrs : r = s
    · subst hrs; by_cases h : r = i ∨ r = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hrs]
  rw [hsym]; exact ⟨hsq, hsq⟩

lemma rot90Mat_orth {i j : Fin 10} (hij : i ≠ j) :
    (rot90Mat i j)ᵀ * rot90Mat i j = 1 ∧ rot90Mat i j * (rot90Mat i j)ᵀ = 1 := by
  have h1 : rot90Mat i j * (rot90Mat i j)ᵀ = 1 := by
    ext r s
    rw [Matrix.mul_apply]
    by_cases hri : r = i
    · subst hri
      rw [Finset.sum_eq_single j]
      · simp only [rot90Mat, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
          hij, hij.symm, ↓reduceIte, and_true, true_and, and_false, false_and, one_mul]
        by_cases hsr : s = r
        · subst hsr; simp [hij]
        · have hrs : r ≠ s := Ne.symm hsr
          by_cases hsj : s = j <;> simp [hsr, hrs, hsj, hij, hij.symm]
      · intro k _ hkj; simp [rot90Mat, hij, hij.symm, hkj]
      · simp
    · by_cases hrj : r = j
      · subst hrj
        rw [Finset.sum_eq_single i]
        · simp only [rot90Mat, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
            hij, hij.symm, ↓reduceIte, and_true, true_and, and_false, false_and]
          by_cases hsr : s = r
          · subst hsr; simp [hij]
          · have hrs : r ≠ s := Ne.symm hsr
            by_cases hsi : s = i <;> simp [hsr, hrs, hsi, hij, hij.symm]
        · intro k _ hki; simp [rot90Mat, hij, hij.symm, hki]
        · simp
      · rw [Finset.sum_eq_single r]
        · simp only [rot90Mat, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
            hri, hrj, ↓reduceIte, and_true, true_and, and_false, false_and, one_mul, not_false_eq_true]
          by_cases hsr : s = r
          · subst hsr; simp [hri, hrj]
          · have hsr' : r ≠ s := Ne.symm hsr
            by_cases hsi : s = i <;> by_cases hsj : s = j <;> simp [hsr, hsr', hsi, hsj, hri, hrj]
        · intro k _ hkr; simp [rot90Mat, hri, hrj, Ne.symm hkr]
        · simp
  exact ⟨mul_eq_one_comm.mp h1, h1⟩

lemma so3_factor_mem_adjGroup {i j : Fin 10} (hij : i ≠ j) (t : ℂ) (ht : t ≠ 0) :
    let k : Fin 10 := if (0 : Fin 10) ≠ i ∧ (0 : Fin 10) ≠ j then 0
      else if (1 : Fin 10) ≠ i ∧ (1 : Fin 10) ≠ j then 1 else 2
    let e3 : so10 := E i k + Complex.I • E j k
    let f3 : so10 := -(E i k - Complex.I • E j k)
    let W (s : ℂ) := exp3 (s • e3.1) * exp3 ((-s⁻¹) • f3.1) * exp3 (s • e3.1)
    ∃ (hgt : (W t * W (-1))ᵀ * (W t * W (-1)) = 1)
      (hg : (W t * W (-1)) * (W t * W (-1))ᵀ = 1),
      conjEquiv (W t * W (-1)) hgt hg ∈ adjGroup so10 ∧
      W t * W (-1) = Matrix.of fun r s =>
        if r = i ∧ s = i then (t ^ 4 + 1) / (2 * t ^ 2)
        else if r = i ∧ s = j then Complex.I * (1 - t ^ 4) / (2 * t ^ 2)
        else if r = j ∧ s = i then Complex.I * (t ^ 4 - 1) / (2 * t ^ 2)
        else if r = j ∧ s = j then (t ^ 4 + 1) / (2 * t ^ 2)
        else if r = s then 1 else 0 := by
  intro k e3 f3 W
  have hk : k ≠ i ∧ k ≠ j := by
    dsimp only [k]
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · push Not at h0 h1
      have : (0 : Fin 10) ≠ 1 ∧ (0 : Fin 10) ≠ 2 ∧ (1 : Fin 10) ≠ 2 := by decide
      constructor <;> intro heq <;> subst heq <;> omega
  have hki : k ≠ i := hk.1
  have hkj : k ≠ j := hk.2
  have hsplit : ∀ x : Fin 10, x = i ∨ x = j ∨ x = k ∨ (x ≠ i ∧ x ≠ j ∧ x ≠ k) := fun x => by
    by_cases h1 : x = i
    · exact Or.inl h1
    · by_cases h2 : x = j
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : x = k
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  have he3_val : ∀ u v, e3.1 u v =
      (if u = i ∧ v = k then (1 : ℂ) else 0) - (if u = k ∧ v = i then 1 else 0) +
      Complex.I * ((if u = j ∧ v = k then 1 else 0) - (if u = k ∧ v = j then 1 else 0)) := by
    intro u v; simp [e3, E_apply]
  have hf3_val : ∀ u v, f3.1 u v =
      -((if u = i ∧ v = k then (1 : ℂ) else 0) - (if u = k ∧ v = i then 1 else 0)) +
      Complex.I * ((if u = j ∧ v = k then 1 else 0) - (if u = k ∧ v = j then 1 else 0)) := by
    intro u v; simp [f3, E_apply]; ring
  have he3_sq : ∀ r s, (e3.1 * e3.1) r s =
      -(if r = i ∧ s = i then (1 : ℂ) else 0) -
      Complex.I * (if r = i ∧ s = j then 1 else 0) -
      Complex.I * (if r = j ∧ s = i then 1 else 0) +
      (if r = j ∧ s = j then 1 else 0) := by
    intro r s
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin 10)))
      (fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [he3_val, hm.1, hm.2.1, hm.2.2])]
    rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_insert (by simp [hkj.symm]),
      Finset.sum_singleton]
    rcases hsplit r with rfl | rfl | rfl | ⟨hri, hrj, hrk⟩ <;>
    rcases hsplit s with rfl | rfl | rfl | ⟨hsi, hsj, hsk⟩ <;>
      (simp [he3_val, hij, hij.symm, hki, hki.symm, hkj, hkj.symm, *];
       try (ring_nf; simp [Complex.I_sq]; ring))
  have hf3_sq : ∀ r s, (f3.1 * f3.1) r s =
      -(if r = i ∧ s = i then (1 : ℂ) else 0) +
      Complex.I * (if r = i ∧ s = j then 1 else 0) +
      Complex.I * (if r = j ∧ s = i then 1 else 0) +
      (if r = j ∧ s = j then 1 else 0) := by
    intro r s
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin 10)))
      (fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hf3_val, hm.1, hm.2.1, hm.2.2])]
    rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_insert (by simp [hkj.symm]),
      Finset.sum_singleton]
    rcases hsplit r with rfl | rfl | rfl | ⟨hri, hrj, hrk⟩ <;>
    rcases hsplit s with rfl | rfl | rfl | ⟨hsi, hsj, hsk⟩ <;>
      (simp [hf3_val, hij, hij.symm, hki, hki.symm, hkj, hkj.symm, *];
       try (ring_nf; simp [Complex.I_sq]; ring))
  have he3_cube : e3.1 * e3.1 * e3.1 = 0 := by
    ext r s
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 10)))
      (fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [he3_sq, hm.1, hm.2])]
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    rcases hsplit r with rfl | rfl | rfl | ⟨hri, hrj, hrk⟩ <;>
    rcases hsplit s with rfl | rfl | rfl | ⟨hsi, hsj, hsk⟩ <;>
      (simp [he3_sq, he3_val, hij, hij.symm, hki, hki.symm, hkj, hkj.symm, *];
       try (ring_nf; simp [Complex.I_sq]; ring))
  have hf3_cube : f3.1 * f3.1 * f3.1 = 0 := by
    ext r s
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 10)))
      (fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hf3_sq, hm.1, hm.2])]
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    rcases hsplit r with rfl | rfl | rfl | ⟨hri, hrj, hrk⟩ <;>
    rcases hsplit s with rfl | rfl | rfl | ⟨hsi, hsj, hsk⟩ <;>
      (simp [hf3_sq, hf3_val, hij, hij.symm, hki, hki.symm, hkj, hkj.symm, *];
       try (ring_nf; simp [Complex.I_sq]; ring))
  -- Membership in adjGroup for W t * W (-1)
  have hmemW : ∀ s : ℂ,
      ∃ (ht' : (W s)ᵀ * W s = 1) (hg' : W s * (W s)ᵀ = 1),
        conjEquiv (W s) ht' hg' ∈ adjGroup so10 := by
    intro s
    have h1 : (s • e3).1 * (s • e3).1 * (s • e3).1 = 0 := by
      simp [Matrix.smul_mul, Matrix.mul_smul, he3_cube]
    have h2 : ((-s⁻¹) • f3).1 * ((-s⁻¹) • f3).1 * ((-s⁻¹) • f3).1 = 0 := by
      simp [Matrix.smul_mul, Matrix.mul_smul, hf3_cube]
    have hm1 := conjEquiv_exp3_mem_adjGroup h1
    have hm2 := conjEquiv_exp3_mem_adjGroup h2
    have hm := Subgroup.mul_mem _ (Subgroup.mul_mem _ hm1 hm2) hm1
    rw [conjEquiv_mul, conjEquiv_mul] at hm
    exact ⟨_, _, hm⟩
  obtain ⟨ht1, hg1, hm1⟩ := hmemW t
  obtain ⟨ht2, hg2, hm2⟩ := hmemW (-1)
  have hm := Subgroup.mul_mem _ hm1 hm2
  rw [conjEquiv_mul] at hm
  refine ⟨_, _, hm, ?_⟩
  -- Compute W s explicitly on {i, j, k}
  have hW_entry : ∀ s : ℂ, s ≠ 0 → ∀ r u : Fin 10,
      W s r u =
        if r = i ∧ u = i then (-s ^ 4 - 1) / (2 * s ^ 2)
        else if r = i ∧ u = j then Complex.I * (1 - s ^ 4) / (2 * s ^ 2)
        else if r = j ∧ u = i then Complex.I * (1 - s ^ 4) / (2 * s ^ 2)
        else if r = j ∧ u = j then (s ^ 4 + 1) / (2 * s ^ 2)
        else if r = k ∧ u = k then -1
        else if r = u then 1 else 0 := by
    intro s hs r u
    -- Compute exp3 (s • e3.1) and exp3 (-s⁻¹ • f3.1) on {i, j, k}
    have hE1 : ∀ a b, exp3 (s • e3.1) a b =
        (if a = b then 1 else 0) +
        s * ((if a = i ∧ b = k then 1 else 0) - (if a = k ∧ b = i then 1 else 0) +
          Complex.I * ((if a = j ∧ b = k then 1 else 0) - (if a = k ∧ b = j then 1 else 0))) +
        (2 : ℂ)⁻¹ * s ^ 2 * (-(if a = i ∧ b = i then 1 else 0) -
          Complex.I * (if a = i ∧ b = j then 1 else 0) -
          Complex.I * (if a = j ∧ b = i then 1 else 0) +
          (if a = j ∧ b = j then 1 else 0)) := by
      intro a b
      simp only [exp3, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.smul_mul, Matrix.mul_smul, he3_sq]
      have hv : e3.1 a b =
          (if a = i ∧ b = k then (1 : ℂ) else 0) - (if a = k ∧ b = i then 1 else 0) +
          Complex.I * ((if a = j ∧ b = k then 1 else 0) - (if a = k ∧ b = j then 1 else 0)) := by
        simp [e3, E_apply]
      rw [hv]; ring
    have hE2 : ∀ a b, exp3 ((-s⁻¹) • f3.1) a b =
        (if a = b then 1 else 0) +
        (-s⁻¹) * (-((if a = i ∧ b = k then 1 else 0) - (if a = k ∧ b = i then 1 else 0)) +
          Complex.I * ((if a = j ∧ b = k then 1 else 0) - (if a = k ∧ b = j then 1 else 0))) +
        (2 : ℂ)⁻¹ * s⁻¹ ^ 2 * (-(if a = i ∧ b = i then 1 else 0) +
          Complex.I * (if a = i ∧ b = j then 1 else 0) +
          Complex.I * (if a = j ∧ b = i then 1 else 0) +
          (if a = j ∧ b = j then 1 else 0)) := by
      intro a b
      simp only [exp3, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.smul_mul, Matrix.mul_smul, hf3_sq]
      have hv : f3.1 a b =
          -((if a = i ∧ b = k then (1 : ℂ) else 0) - (if a = k ∧ b = i then 1 else 0)) +
          Complex.I * ((if a = j ∧ b = k then 1 else 0) - (if a = k ∧ b = j then 1 else 0)) := by
        simp [f3, E_apply]; ring
      rw [hv]; ring
    -- Notice exp3(s e3) and exp3(-s⁻¹ f3) are identity outside {i, j, k}
    have hE1_out : ∀ a b, a ∉ ({i, j, k} : Finset (Fin 10)) → exp3 (s • e3.1) a b = if a = b then 1 else 0 := by
      intro a b ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hE1]; simp [ha.1, ha.2.1, ha.2.2]
    have hE2_out : ∀ a b, a ∉ ({i, j, k} : Finset (Fin 10)) → exp3 ((-s⁻¹) • f3.1) a b = if a = b then 1 else 0 := by
      intro a b ha; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hE2]; simp [ha.1, ha.2.1, ha.2.2]
    have hE1_out' : ∀ a b, b ∉ ({i, j, k} : Finset (Fin 10)) → exp3 (s • e3.1) a b = if a = b then 1 else 0 := by
      intro a b hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      rw [hE1]; simp [hb.1, hb.2.1, hb.2.2]
    have hE2_out' : ∀ a b, b ∉ ({i, j, k} : Finset (Fin 10)) → exp3 ((-s⁻¹) • f3.1) a b = if a = b then 1 else 0 := by
      intro a b hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      rw [hE2]; simp [hb.1, hb.2.1, hb.2.2]
    change (exp3 (s • e3.1) * exp3 ((-s⁻¹) • f3.1) * exp3 (s • e3.1)) r u = _
    by_cases hr : r ∉ ({i, j, k} : Finset (Fin 10))
    · rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · rw [hE1_out r r hr, hE2_out r r hr, hE1_out r u hr]
          simp only [↓reduceIte, one_mul]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [hr.1, hr.2.1, hr.2.2]
        · intro m _ hmr; rw [hE1_out r m hr]; simp [Ne.symm hmr]
        · simp
      · intro m _ hmr
        have : (exp3 (s • e3.1) * exp3 ((-s⁻¹) • f3.1)) r m = 0 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r]
          · rw [hE1_out r r hr, hE2_out r m hr]; simp [Ne.symm hmr]
          · intro l _ hlr; rw [hE1_out r l hr]; simp [Ne.symm hlr]
          · simp
        rw [this, zero_mul]
      · simp
    · push Not at hr
      by_cases hu : u ∉ ({i, j, k} : Finset (Fin 10))
      · have hne : r ≠ u := fun h => hu (h ▸ hr)
        rw [Matrix.mul_apply, Finset.sum_eq_single u]
        · rw [Matrix.mul_apply, Finset.sum_eq_single u]
          · rw [hE1_out' r u hu, hE2_out' u u hu, hE1_out' u u hu]
            simp only [hne, ↓reduceIte, zero_mul]
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [hu.1, hu.2.1, hu.2.2, hne]
          · intro l _ hlu; rw [hE2_out' l u hu]; simp [hlu]
          · simp
        · intro m _ hmu; rw [hE1_out' m u hu]; simp [hmu]
        · simp
      · push Not at hu
        -- Both r, u ∈ {i, j, k}: restrict both matrix multiplications to {i, j, k}!
        have hmul_sub : ∀ (A B : Matrix (Fin 10) (Fin 10) ℂ),
            (∀ a b, a ∈ ({i, j, k} : Finset (Fin 10)) → b ∉ ({i, j, k} : Finset (Fin 10)) → A a b = 0) →
            ∀ a c, a ∈ ({i, j, k} : Finset (Fin 10)) →
              (A * B) a c = A a i * B i c + A a j * B j c + A a k * B k c := by
          intro A B hA a c ha
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin 10)))
            (fun m _ hm => by simp [hA a m ha hm])]
          rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_insert (by simp [hkj.symm]),
            Finset.sum_singleton]
          ring
        have h1_zero : ∀ a b, a ∈ ({i, j, k} : Finset (Fin 10)) → b ∉ ({i, j, k} : Finset (Fin 10)) →
            exp3 (s • e3.1) a b = 0 := by
          intro a b ha hb; rw [hE1_out' a b hb]; simp [show a ≠ b from fun h => hb (h ▸ ha)]
        have h12_zero : ∀ a b, a ∈ ({i, j, k} : Finset (Fin 10)) → b ∉ ({i, j, k} : Finset (Fin 10)) →
            (exp3 (s • e3.1) * exp3 ((-s⁻¹) • f3.1)) a b = 0 := by
          intro a b ha hb
          rw [hmul_sub _ _ h1_zero a b ha]
          have : ∀ x ∈ ({i, j, k} : Finset (Fin 10)), exp3 ((-s⁻¹) • f3.1) x b = 0 := by
            intro x hx; rw [hE2_out' x b hb]; simp [show x ≠ b from fun h => hb (h ▸ hx)]
          rw [this i (by simp), this j (by simp), this k (by simp)]; ring
        rw [hmul_sub _ _ h12_zero r u hr,
          hmul_sub _ _ h1_zero r i hr, hmul_sub _ _ h1_zero r j hr, hmul_sub _ _ h1_zero r k hr]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr hu
        have hI3 : Complex.I ^ 3 = -Complex.I := by calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
        have hI4 : Complex.I ^ 4 = 1 := by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = 1 := by rw [Complex.I_sq]; norm_num
        rcases hr with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
          (simp only [hE1, hE2, hij, hij.symm, hki, hki.symm, hkj, hkj.symm,
            ↓reduceIte, and_true, true_and, and_false, false_and, sub_zero, zero_sub, add_zero,
            zero_add, mul_zero, zero_mul, mul_one, one_mul, inv_pow];
           try (field_simp [hs]; ring_nf; simp [Complex.I_sq, hI3]; try ring))
  -- Finally multiply W t * W (-1) using hW_entry!
  ext r u
  rw [Matrix.mul_apply]
  by_cases hr : r ∉ ({i, j, k} : Finset (Fin 10))
  · rw [Finset.sum_eq_single r]
    · simp only [hW_entry t ht, hW_entry (-1) (by norm_num), Matrix.of_apply]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      by_cases hru : r = u
      · subst hru; simp [hr.1, hr.2.1, hr.2.2]
      · simp [hr.1, hr.2.1, hr.2.2, hru]
    · intro m _ hmr
      simp only [hW_entry t ht]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [hr.1, hr.2.1, hr.2.2, Ne.symm hmr]
    · simp
  · push Not at hr
    rw [← Finset.sum_subset (Finset.subset_univ ({i, j, k} : Finset (Fin 10)))
      (fun m _ hm => by
        simp only [hW_entry t ht]
        have hne : r ≠ m := fun h => hm (h ▸ hr)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [hm.1, hm.2.1, hm.2.2, hne])]
    rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_insert (by simp [hkj.symm]),
      Finset.sum_singleton]
    by_cases hu : u ∉ ({i, j, k} : Finset (Fin 10))
    · have hne : r ≠ u := fun h => hu (h ▸ hr)
      simp only [hW_entry t ht, hW_entry (-1) (by norm_num)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [hu.1, hu.2.1, hu.2.2, Ne.symm hu.1, Ne.symm hu.2.1, Ne.symm hu.2.2, hne]
    · push Not at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hu
      have h1 : ((-1 : ℂ) ^ 4) = 1 := by norm_num
      have h2 : ((-1 : ℂ) ^ 2) = 1 := by norm_num
      rcases hr with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
        (simp only [hW_entry t ht, hW_entry (-1) (by norm_num), hij, hij.symm, hki, hki.symm,
          hkj, hkj.symm, ↓reduceIte, and_true, true_and, and_false, false_and, mul_zero, zero_mul,
          add_zero, zero_add, Matrix.of_apply, h1, h2];
         try norm_num;
         try (field_simp [ht]; ring_nf; try simp [Complex.I_sq]; try ring))

lemma diagFlipMat_mem_adjGroup {i j : Fin 10} (hij : i ≠ j) :
    conjEquiv (diagFlipMat i j) (diagFlipMat_orth i j).1 (diagFlipMat_orth i j).2 ∈ adjGroup so10 := by
  obtain ⟨hgt, hg, hmem, heq⟩ := so3_factor_mem_adjGroup hij Complex.I Complex.I_ne_zero
  have hmat : _ = diagFlipMat i j := heq.trans (by
    ext r s
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; norm_num
    simp only [Matrix.of_apply, hI4, hI2, diagFlipMat, Matrix.diagonal_apply]
    by_cases hri : r = i
    · subst hri; by_cases hsr : s = r
      · subst hsr; simp [hij]; norm_num
      · by_cases hsj : s = j <;> simp [hsr, Ne.symm hsr, hsj, hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj; by_cases hsr : s = r
        · subst hsr; simp [hij, hij.symm]; norm_num
        · by_cases hsi : s = i <;> simp [hsr, Ne.symm hsr, hsi, hij, hij.symm]
      · by_cases hrs : r = s
        · subst hrs; simp [hri, hrj]
        · simp [hri, hrj, hrs])
  have hequiv : conjEquiv _ hgt hg = conjEquiv (diagFlipMat i j) (diagFlipMat_orth i j).1 (diagFlipMat_orth i j).2 := by
    ext X r s; simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; rw [hmat]
  rwa [← hequiv]

lemma rot90Mat_mem_adjGroup {i j : Fin 10} (hij : i ≠ j) :
    conjEquiv (rot90Mat i j) (rot90Mat_orth hij).1 (rot90Mat_orth hij).2 ∈ adjGroup so10 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq Complex.I (by norm_num : 0 < 2)
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hζ; exact Complex.I_ne_zero hζ.symm
  have hζ4 : ζ ^ 4 = -1 := by
    calc ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hζ]
      _ = -1 := Complex.I_sq
  obtain ⟨hgt, hg, hmem, heq⟩ := so3_factor_mem_adjGroup hij ζ hζ0
  have hmat : _ = rot90Mat i j := heq.trans (by
    ext r s
    simp only [Matrix.of_apply, hζ4, hζ, rot90Mat]
    have h1 : ((-1 : ℂ) + 1) / (2 * Complex.I) = 0 := by norm_num
    have h2 : Complex.I * (1 - (-1 : ℂ)) / (2 * Complex.I) = 1 := by
      field_simp [Complex.I_ne_zero]; ring
    have h3 : Complex.I * ((-1 : ℂ) - 1) / (2 * Complex.I) = -1 := by
      field_simp [Complex.I_ne_zero]; ring
    rw [h1, h2, h3]
    by_cases hri : r = i
    · subst hri; by_cases hsj : s = j
      · subst hsj; simp [hij, hij.symm]
      · by_cases hsr : s = r
        · subst hsr; simp [hij]
        · simp [hsj, hsr, Ne.symm hsr, hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj; by_cases hsi : s = i
        · subst hsi; simp [hij, hij.symm]
        · by_cases hsr : s = r
          · subst hsr; simp [hij, hij.symm]
          · simp [hsi, hsr, Ne.symm hsr, hij, hij.symm]
      · by_cases hrs : r = s
        · subst hrs; simp [hri, hrj]
        · simp [hri, hrj, hrs])
  have hequiv : conjEquiv _ hgt hg = conjEquiv (rot90Mat i j) (rot90Mat_orth hij).1 (rot90Mat_orth hij).2 := by
    ext X r s; simp only [conjEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; rw [hmat]
  rwa [← hequiv]

/-! ### Section 4: `ad`-nilpotency implies matrix nilpotency and `adjGroup`-invariance -/

/-- Skew-symmetric rank-2 matrix `u vᵀ - v uᵀ ∈ so10`. -/
def skewProd (u v : Fin 10 → ℂ) : so10 :=
  ⟨Matrix.of fun i j => u i * v j - v i * u j, by
    ext i j; simp [Matrix.transpose_apply]; ring⟩

lemma skewProd_self (u : Fin 10 → ℂ) : skewProd u u = 0 := by
  apply so10_ext; intro i j; simp [skewProd]

lemma skewProd_add_right (u v w : Fin 10 → ℂ) :
    skewProd u (v + w) = skewProd u v + skewProd u w := by
  apply so10_ext; intro i j; simp [skewProd]; ring

lemma skewProd_smul_right (c : ℂ) (u v : Fin 10 → ℂ) :
    skewProd u (c • v) = c • skewProd u v := by
  apply so10_ext; intro i j; simp [skewProd]; ring

lemma skewProd_symm (u v : Fin 10 → ℂ) : skewProd v u = -skewProd u v := by
  apply so10_ext; intro i j; simp [skewProd]

lemma skewProd_smul_left (c : ℂ) (u v : Fin 10 → ℂ) :
    skewProd (c • u) v = c • skewProd u v := by
  rw [skewProd_symm, skewProd_smul_right, skewProd_symm, smul_neg, neg_neg]

lemma skewProd_ne_zero {u v : Fin 10 → ℂ} (hu : u ≠ 0) (hnot : ∀ c : ℂ, v ≠ c • u) :
    skewProd u v ≠ 0 := by
  intro h0
  obtain ⟨i, hui⟩ : ∃ i, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  apply hnot (v i / u i)
  ext j
  have hij := congr_fun (congr_fun (congr_arg Subtype.val h0) i) j
  simp only [skewProd, Matrix.of_apply, Submodule.coe_zero, Matrix.zero_apply] at hij
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hui]
  linear_combination hij

lemma ad_skewProd (y : so10) (u v : Fin 10 → ℂ) :
    LieAlgebra.ad ℂ so10 y (skewProd u v) =
      skewProd (y.1.mulVec u) v + skewProd u (y.1.mulVec v) := by
  apply so10_ext; intro i j
  change (y.1 * (skewProd u v).1 - (skewProd u v).1 * y.1) i j =
    (skewProd (y.1.mulVec u) v).1 i j + (skewProd u (y.1.mulVec v)).1 i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, skewProd, Matrix.of_apply, Matrix.mulVec,
    dotProduct, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin 10, u i * v k * y.1 k j = -(u i * ∑ k : Fin 10, y.1 j k * v k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [so10_skew y j k]; ring
  have h2 : ∑ k : Fin 10, v i * u k * y.1 k j = -(v i * ∑ k : Fin 10, y.1 j k * u k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [so10_skew y j k]; ring
  have h3 : ∑ k : Fin 10, y.1 i k * (u k * v j) = (∑ k : Fin 10, y.1 i k * u k) * v j := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  have h4 : ∑ k : Fin 10, y.1 i k * (v k * u j) = (∑ k : Fin 10, y.1 i k * v k) * u j := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
  rw [h1, h2, h3, h4]; ring

lemma ad_eigenvector_eq_zero {y : so10} (hy : IsNilpotent (LieAlgebra.ad ℂ so10 y))
    {A : so10} (hA : A ≠ 0) {μ : ℂ} (heig : LieAlgebra.ad ℂ so10 y A = μ • A) : μ = 0 := by
  obtain ⟨N, hN⟩ := hy
  have hpow : ∀ k : ℕ, ((LieAlgebra.ad ℂ so10 y) ^ k) A = (μ ^ k) • A := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, heig, smul_smul, ← pow_succ]
  have h0 : (μ ^ N) • A = 0 := by
    rw [← hpow N, hN, LinearMap.zero_apply]
  rcases smul_eq_zero.mp h0 with hμ | hA0
  · exact eq_zero_of_pow_eq_zero hμ
  · exact absurd hA0 hA

/-- Every `ad`-nilpotent element of `so10` is nilpotent as a `10 × 10` matrix (`y.1 ^ 10 = 0`). -/
lemma nilpotent_mat_of_ad_nilpotent (y : so10) (hy : IsNilpotent (LieAlgebra.ad ℂ so10 y)) :
    y.1 ^ 10 = 0 := by
  set T : Module.End ℂ (Fin 10 → ℂ) := Matrix.toLin' y.1
  have hT_apply : ∀ v, T v = y.1.mulVec v := fun _ => rfl
  -- First show T has no nonzero eigenvalue
  have hno_eig : ∀ (lam : ℂ) (v : Fin 10 → ℂ), v ≠ 0 → T v = lam • v → lam = 0 := by
    intro lam v hv hTv
    by_contra hlam
    -- Step 1: Quotient by span {v} (dim 9 > 0) gives w ∉ span {v} with T w = μ w + c₁ v
    let S1 : Submodule ℂ (Fin 10 → ℂ) := Submodule.span ℂ {v}
    have hS1_inv : ∀ x ∈ S1, T x ∈ S1 := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx ⊢
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a * lam, by rw [map_smul, hTv, smul_smul, mul_comm]⟩
    let T1 : Module.End ℂ ((Fin 10 → ℂ) ⧸ S1) := Submodule.mapQ S1 S1 T hS1_inv
    have hS1_le : Module.finrank ℂ S1 ≤ 1 := by
      simpa using finrank_span_le_card ({v} : Set (Fin 10 → ℂ))
    have hnt1 : Nontrivial ((Fin 10 → ℂ) ⧸ S1) := by
      have hfin := Submodule.finrank_quotient_add_finrank S1
      rw [Module.finrank_fin_fun] at hfin
      have hpos : 0 < Module.finrank ℂ ((Fin 10 → ℂ) ⧸ S1) := by omega
      exact Module.nontrivial_of_finrank_pos hpos
    obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue T1
    obtain ⟨wbar, hwbar_mem, hwbar_ne⟩ := hμ_eig.exists_hasEigenvector
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective S1 wbar
    have hw_not : w ∉ S1 := by
      intro hmem; apply hwbar_ne; exact (Submodule.Quotient.mk_eq_zero S1).mpr hmem
    have hTw_sub : T w - μ • w ∈ S1 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have heq : T1 (Submodule.Quotient.mk w) = μ • Submodule.Quotient.mk w :=
        (Module.End.mem_eigenspace_iff.mp hwbar_mem)
      simpa [T1, Submodule.mapQ_apply] using sub_eq_zero.mpr heq
    obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp hTw_sub
    have hTw : T w = μ • w + c1 • v := by
      have : T w - μ • w = c1 • v := hc1.symm
      ext i; have := congr_fun this i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    have hμ_eq : μ = -lam := by
      have hne : skewProd v w ≠ 0 := skewProd_ne_zero hv (fun c hc => hw_not (by
        rw [Submodule.mem_span_singleton]; exact ⟨c, hc.symm⟩))
      have heig : LieAlgebra.ad ℂ so10 y (skewProd v w) = (lam + μ) • skewProd v w := by
        rw [ad_skewProd, ← hT_apply, ← hT_apply, hTv, hTw, skewProd_add_right,
          skewProd_smul_right, skewProd_smul_right, skewProd_self, smul_zero, add_zero,
          skewProd_smul_left, add_smul]
      have h0 := ad_eigenvector_eq_zero hy hne heig
      linear_combination h0
    -- Step 2: Adjust w to w' = w - (c1 / (2 * lam)) • v with T w' = (-lam) • w'
    set w' : Fin 10 → ℂ := w - (c1 / (2 * lam)) • v
    have hTw' : T w' = (-lam) • w' := by
      simp only [w', map_sub, map_smul, hTw, hTv, hμ_eq]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hlam]; ring
    have hw'_not : w' ∉ S1 := by
      intro hmem; apply hw_not
      have : w = w' + (c1 / (2 * lam)) • v := by simp [w']
      rw [this]; exact S1.add_mem hmem (S1.smul_mem _ (Submodule.subset_span rfl))
    have hw'_ne : w' ≠ 0 := fun h0 => hw'_not (h0 ▸ S1.zero_mem)
    -- Step 3: Quotient by span {v, w'} (dim ≤ 2 < 10) gives u ∉ span {v, w'}
    let S2 : Submodule ℂ (Fin 10 → ℂ) := Submodule.span ℂ {v, w'}
    have hS2_inv : ∀ x ∈ S2, T x ∈ S2 := by
      intro x hx
      rw [Submodule.mem_span_pair] at hx ⊢
      obtain ⟨a, b, rfl⟩ := hx
      exact ⟨a * lam, b * (-lam), by rw [map_add, map_smul, map_smul, hTv, hTw', smul_smul, smul_smul, mul_comm a, mul_comm b]⟩
    let T2 : Module.End ℂ ((Fin 10 → ℂ) ⧸ S2) := Submodule.mapQ S2 S2 T hS2_inv
    have hS2_le : Module.finrank ℂ S2 ≤ 2 := by
      have hset : ({v, w'} : Set (Fin 10 → ℂ)) = ↑({v, w'} : Finset (Fin 10 → ℂ)) := by
        ext x; simp
      have h1 : Module.finrank ℂ S2 ≤ ({v, w'} : Finset (Fin 10 → ℂ)).card := by
        rw [show S2 = Submodule.span ℂ (↑({v, w'} : Finset (Fin 10 → ℂ)) : Set (Fin 10 → ℂ)) by
          rw [← hset]]
        exact finrank_span_finset_le_card _
      have h2 : ({v, w'} : Finset (Fin 10 → ℂ)).card ≤ 2 := by
        simpa using Finset.card_insert_le v {w'}
      exact h1.trans h2
    have hnt2 : Nontrivial ((Fin 10 → ℂ) ⧸ S2) := by
      have hfin := Submodule.finrank_quotient_add_finrank S2
      rw [Module.finrank_fin_fun] at hfin
      have hpos : 0 < Module.finrank ℂ ((Fin 10 → ℂ) ⧸ S2) := by omega
      exact Module.nontrivial_of_finrank_pos hpos
    obtain ⟨ν, hν_eig⟩ := Module.End.exists_eigenvalue T2
    obtain ⟨ubar, hubar_mem, hubar_ne⟩ := hν_eig.exists_hasEigenvector
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S2 ubar
    have hu_not : u ∉ S2 := fun hmem => hubar_ne ((Submodule.Quotient.mk_eq_zero S2).mpr hmem)
    have hTu_sub : T u - ν • u ∈ S2 := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have heq : T2 (Submodule.Quotient.mk u) = ν • Submodule.Quotient.mk u :=
        (Module.End.mem_eigenspace_iff.mp hubar_mem)
      simpa [T2, Submodule.mapQ_apply] using sub_eq_zero.mpr heq
    obtain ⟨d1, d2, hd⟩ := Submodule.mem_span_pair.mp hTu_sub
    have hTu : T u = ν • u + d1 • v + d2 • w' := by linear_combination -hd
    have had_vw' : LieAlgebra.ad ℂ so10 y (skewProd v w') = 0 := by
      rw [ad_skewProd, ← hT_apply, ← hT_apply, hTv, hTw', skewProd_smul_right]
      rw [show skewProd (lam • v) w' = lam • skewProd v w' by
        rw [skewProd_symm, skewProd_smul_right, skewProd_symm, smul_neg, neg_neg]]
      simp
    have hν_eq : ν = -lam := by
      by_contra hne_ν
      have hsum_ne : lam + ν ≠ 0 := fun h0 => hne_ν (by linear_combination h0)
      set u1 := u + (d2 / (lam + ν)) • w'
      have hA_ne : skewProd v u1 ≠ 0 := skewProd_ne_zero hv (fun c hc => hu_not (by
        rw [Submodule.mem_span_pair]
        refine ⟨c, -(d2 / (lam + ν)), ?_⟩
        have : u = u1 - (d2 / (lam + ν)) • w' := by simp [u1]
        rw [this, hc]; simp [sub_eq_add_neg]))
      have heig : LieAlgebra.ad ℂ so10 y (skewProd v u1) = (lam + ν) • skewProd v u1 := by
        rw [show skewProd v u1 = skewProd v u + (d2 / (lam + ν)) • skewProd v w' by
          simp [u1, skewProd_add_right, skewProd_smul_right]]
        rw [map_add, map_smul, had_vw', smul_zero, add_zero, ad_skewProd, ← hT_apply, ← hT_apply,
          hTv, hTu, skewProd_add_right, skewProd_add_right, skewProd_smul_right, skewProd_smul_right,
          skewProd_smul_right, skewProd_self, smul_zero, add_zero]
        rw [show skewProd (lam • v) u = lam • skewProd v u by
          rw [skewProd_symm, skewProd_smul_right, skewProd_symm, smul_neg, neg_neg]]
        rw [smul_add, smul_smul, add_smul, add_assoc]
        congr 1; congr 1; congr 1
        field_simp [hsum_ne]
      exact hsum_ne (ad_eigenvector_eq_zero hy hA_ne heig)
    -- Step 4: Now T u = (-lam) u + d1 v + d2 w', giving eigenvalue -2*lam on skewProd w' (u - (d1/(2*lam)) v)
    have h2lam : (-2 : ℂ) * lam ≠ 0 := mul_ne_zero (by norm_num) hlam
    set u2 := u + (d1 / (-2 * lam)) • v
    have hA2_ne : skewProd w' u2 ≠ 0 := skewProd_ne_zero hw'_ne (fun c hc => hu_not (by
      rw [Submodule.mem_span_pair]
      refine ⟨-(d1 / (-2 * lam)), c, ?_⟩
      have : u = u2 - (d1 / (-2 * lam)) • v := by simp [u2]
      rw [this, hc]; simp [sub_eq_add_neg, add_comm]))
    have had_w'v : LieAlgebra.ad ℂ so10 y (skewProd w' v) = 0 := by
      rw [skewProd_symm, map_neg, had_vw', neg_zero]
    have heig2 : LieAlgebra.ad ℂ so10 y (skewProd w' u2) = (-2 * lam) • skewProd w' u2 := by
      rw [show skewProd w' u2 = skewProd w' u + (d1 / (-2 * lam)) • skewProd w' v by
        simp [u2, skewProd_add_right, skewProd_smul_right]]
      rw [map_add, map_smul, had_w'v, smul_zero, add_zero, ad_skewProd, ← hT_apply, ← hT_apply,
        hTw', hTu, hν_eq, skewProd_add_right, skewProd_add_right, skewProd_smul_right,
        skewProd_smul_right, skewProd_smul_right, skewProd_self, smul_zero, add_zero]
      rw [show skewProd ((-lam) • w') u = (-lam) • skewProd w' u by
        rw [skewProd_symm, skewProd_smul_right, skewProd_symm, smul_neg, neg_neg]]
      rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
      have hcoef : -lam + -lam = -2 * lam := by ring
      rw [hcoef]
      congr 1; congr 1; field_simp [h2lam]
    exact h2lam (ad_eigenvector_eq_zero hy hA2_ne heig2)
  -- Since T has no nonzero eigenvalues, charpoly y.1 = X ^ 10
  have hchar : y.1.charpoly = Polynomial.X ^ 10 := by
    have hsplit : y.1.charpoly.Splits := IsAlgClosed.splits y.1.charpoly
    have hmon : y.1.charpoly.Monic := Matrix.charpoly_monic y.1
    have hdeg : y.1.charpoly.natDegree = 10 := by simp [Matrix.charpoly_natDegree_eq_dim]
    rw [hsplit.eq_prod_roots_of_monic hmon]
    have hall0 : ∀ r ∈ y.1.charpoly.roots, r = 0 := by
      intro r hr
      have hroot : Polynomial.IsRoot y.1.charpoly r := (Polynomial.mem_roots hmon.ne_zero).mp hr
      have hdet : (r • (1 : Matrix (Fin 10) (Fin 10) ℂ) - y.1).det = 0 := by
        have hmap := RingHom.map_det (Polynomial.evalRingHom r) y.1.charmatrix
        have heq : (Polynomial.evalRingHom r).mapMatrix y.1.charmatrix =
            r • (1 : Matrix (Fin 10) (Fin 10) ℂ) - y.1 := by
          ext a b
          by_cases h : a = b <;> simp [Matrix.charmatrix, Matrix.diagonal_apply, Matrix.one_apply, h]
        rw [heq] at hmap
        simpa [Matrix.charpoly, Polynomial.IsRoot] using hmap.symm.trans hroot
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hTv : T v = r • v := by
        rw [hT_apply]
        have : (r • (1 : Matrix (Fin 10) (Fin 10) ℂ)).mulVec v - y.1.mulVec v = 0 := by
          simpa [Matrix.sub_mulVec] using hv_ker
        simpa [Matrix.smul_mulVec] using (sub_eq_zero.mp this).symm
      exact hno_eig r v hv_ne hTv
    have hcard : y.1.charpoly.roots.card = 10 := by
      rw [← hsplit.natDegree_eq_card_roots, hdeg]
    calc (y.1.charpoly.roots.map fun a => Polynomial.X - Polynomial.C a).prod
        = (Multiset.replicate y.1.charpoly.roots.card Polynomial.X).prod := by
          have hrep : y.1.charpoly.roots.map (fun a => Polynomial.X - Polynomial.C a) =
              Multiset.replicate y.1.charpoly.roots.card Polynomial.X := by
            rw [Multiset.eq_replicate]
            refine ⟨Multiset.card_map _ _, fun p hp => ?_⟩
            obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
            have hr0 : r = 0 := hall0 r hr
            rw [hr0, map_zero, sub_zero]
          exact congrArg Multiset.prod hrep
      _ = Polynomial.X ^ 10 := by rw [Multiset.prod_replicate, hcard]
  have hch := Matrix.aeval_self_charpoly y.1
  rw [hchar, map_pow, Polynomial.aeval_X] at hch
  exact hch

/-- Truncated matrix exponential `∑_{k=0}^9 (k!)⁻¹ A^k` for `10 × 10` nilpotent matrices. -/
def exp10 (A : Matrix (Fin 10) (Fin 10) ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  ∑ k ∈ Finset.range 10, ((k.factorial : ℂ)⁻¹) • A ^ k

lemma exp10_transpose_of_skew {A : Matrix (Fin 10) (Fin 10) ℂ} (hA : Aᵀ = -A) :
    (exp10 A)ᵀ = exp10 (-A) := by
  simp only [exp10, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_pow, hA]

lemma exp10_mul_exp10_neg {A : Matrix (Fin 10) (Fin 10) ℂ} (hA : A ^ 10 = 0) :
    exp10 A * exp10 (-A) = 1 := by
  have hpow0 : ∀ n, 10 ≤ n → A ^ n = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, hA, Matrix.zero_mul]
  have hrew : ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      ((i.factorial : ℂ)⁻¹ • A ^ i) * ((j.factorial : ℂ)⁻¹ • (-A) ^ j) =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      (((-1 : ℂ) ^ j * (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) • A ^ (i + j)) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show (-A) ^ j = ((-1 : ℂ) ^ j) • A ^ j by
      calc (-A) ^ j = ((-1 : ℂ) • A) ^ j := by rw [neg_one_smul]
        _ = ((-1 : ℂ) ^ j) • A ^ j := smul_pow _ _ _]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul, ← pow_add]
    congr 1; ring
  simp only [exp10, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, hrew]
  -- Expand 10 × 10 double sum and group by i + j < 10
  have hterm0 : ∀ i j : ℕ, 10 ≤ i + j →
      (((-1 : ℂ) ^ j * (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) • A ^ (i + j)) = 0 :=
    fun i j hij => by rw [hpow0 _ hij, smul_zero]
  have hgroup : ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      (((-1 : ℂ) ^ j * (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) • A ^ (i + j)) =
      ∑ n ∈ Finset.range 10,
        (∑ j ∈ Finset.range (n + 1), ((-1 : ℂ) ^ j * ((n - j).factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹)) • A ^ n := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < 10) _)
      (fun p hp_mem hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp_mem
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and, not_lt] at hp
        exact hterm0 p.1 p.2 (hp hp_mem))]
    symm
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p _ => (p.1 - p.2, p.2))
      (fun q _ => ⟨q.1 + q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro ⟨n, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨i, j⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · intro ⟨n, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
    · intro ⟨i, j⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact Prod.ext (by dsimp; omega) rfl
    · intro ⟨n, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      dsimp only
      rw [Nat.sub_add_cancel (by omega)]
  rw [hgroup]
  rw [Finset.sum_eq_single 0]
  · simp [Finset.sum_range_one, Nat.factorial, one_smul, pow_zero]
  · intro n hn hn0
    simp only [Finset.mem_range] at hn
    have hpos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hcoeff : ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ j * ((n - j).factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) = 0 := by
      interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [hcoeff, zero_smul]
  · simp

lemma finrank_so10_ge_nineteen : 19 ≤ Module.finrank ℂ so10 := by
  let pairs : Fin 19 → Fin 10 × Fin 10 := ![
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4)]
  have hlt : ∀ k : Fin 19, (pairs k).1 < (pairs k).2 := by decide
  have hinj : Function.Injective pairs := by decide
  let v : Fin 19 → so10 := fun k => E (pairs k).1 (pairs k).2
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congr_fun (congr_fun (congr_arg Subtype.val hc) (pairs k).1) (pairs k).2
    simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply,
      Submodule.coe_zero, Matrix.zero_apply, smul_eq_mul, v, E_apply] at h0
    rw [Finset.sum_eq_single k] at h0
    · have hne : (pairs k).1 ≠ (pairs k).2 := ne_of_lt (hlt k)
      simp [hne, hne.symm] at h0
      exact h0
    · intro j _ hjk
      have hne1 : ¬((pairs k).1 = (pairs j).1 ∧ (pairs k).2 = (pairs j).2) := by
        intro ⟨h1, h2⟩; exact hjk (hinj (Prod.ext h1.symm h2.symm))
      have hne2 : ¬((pairs k).1 = (pairs j).2 ∧ (pairs k).2 = (pairs j).1) := by
        intro ⟨h1, h2⟩; have := hlt k; have := hlt j; omega
      simp [hne1, hne2]
    · simp
  simpa using hli.fintype_card_le_finrank

lemma ad_pow_eq_sum_choose (y X : so10) (k : ℕ) :
    (((LieAlgebra.ad ℂ so10 y) ^ k) X).1 =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (((LieAlgebra.ad ℂ so10 y) ^ (k + 1)) X).1 =
        y.1 * (((LieAlgebra.ad ℂ so10 y) ^ k) X).1 - (((LieAlgebra.ad ℂ so10 y) ^ k) X).1 * y.1 := by
      rw [pow_succ', Module.End.mul_apply]; rfl
    rw [hstep, ih, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
    have hL : ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 * y.1 ^ (k - j) * X.1 * y.1 ^ j) =
        (1 : ℂ) • (y.1 ^ (k + 1) * X.1 * 1) +
        ∑ j ∈ Finset.range k,
          ((-1 : ℂ) ^ (j + 1) * (k.choose (j + 1) : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      rw [← pow_succ', add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro j hj
      simp only [Finset.mem_range] at hj
      have hsub : k - (j + 1) + 1 = k - j := by omega
      rw [← pow_succ', hsub]
    have hR : ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ j * y.1) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) +
        ((-1 : ℂ) ^ k : ℂ) • (1 * X.1 * y.1 ^ (k + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        rw [Matrix.mul_assoc _ _ y.1, ← pow_succ]
      · rw [Matrix.mul_assoc _ _ y.1, ← pow_succ]
    rw [hL, hR]
    rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.sub_self, Nat.choose_self]
    have hmid : ∑ j ∈ Finset.range k,
        ((-1 : ℂ) ^ (j + 1) * (k.choose (j + 1) : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) -
      ∑ j ∈ Finset.range k,
        ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) =
      ∑ j ∈ Finset.range k,
        ((-1 : ℂ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℂ)) • (y.1 ^ (k + 1 - (j + 1)) * X.1 * y.1 ^ (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [← sub_smul, Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
      congr 1; ring
    have hlast : -((-1 : ℂ) ^ k • (1 * X.1 * y.1 ^ (k + 1))) =
        ((-1 : ℂ) ^ (k + 1)) • (1 * X.1 * y.1 ^ (k + 1)) := by
      rw [← neg_smul]; congr 1; ring
    simp only [Matrix.mul_one, Matrix.one_mul, one_smul, mul_one] at hL hR hlast ⊢
    rw [← hmid]
    calc y.1 ^ (k + 1) * X.1 +
          ∑ j ∈ Finset.range k,
            ((-1 : ℂ) ^ (j + 1) * (k.choose (j + 1) : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) -
          (∑ j ∈ Finset.range k,
            ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) +
          (-1 : ℂ) ^ k • (X.1 * y.1 ^ (k + 1)))
        = (∑ j ∈ Finset.range k,
            ((-1 : ℂ) ^ (j + 1) * (k.choose (j + 1) : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1)) -
          ∑ j ∈ Finset.range k,
            ((-1 : ℂ) ^ j * (k.choose j : ℂ)) • (y.1 ^ (k - j) * X.1 * y.1 ^ (j + 1))) +
          -((-1 : ℂ) ^ k • (X.1 * y.1 ^ (k + 1))) + y.1 ^ (k + 1) * X.1 := by abel
      _ = _ := by rw [hlast]

lemma expAdMap_eq_conjEquiv_exp10 {y : so10} (hy : y.1 ^ 10 = 0) :
    (conjEquiv (exp10 y.1)
      (by rw [exp10_transpose_of_skew y.2]; exact mul_eq_one_comm.mp (exp10_mul_exp10_neg hy))
      (by rw [exp10_transpose_of_skew y.2]; exact exp10_mul_exp10_neg hy) : Module.End ℂ so10) =
    expAdMap y := by
  have hpow0 : ∀ n, 10 ≤ n → y.1 ^ n = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, hy, Matrix.zero_mul]
  have h19 : (LieAlgebra.ad ℂ so10 y) ^ 19 = 0 := by
    apply LinearMap.ext; intro X; apply Subtype.ext
    change (((LieAlgebra.ad ℂ so10 y) ^ 19) X).1 = 0
    rw [ad_pow_eq_sum_choose]
    apply Finset.sum_eq_zero; intro j hj
    simp only [Finset.mem_range] at hj
    by_cases h10 : 10 ≤ j
    · rw [hpow0 j h10, Matrix.mul_zero, smul_zero]
    · rw [hpow0 (19 - j) (by omega), Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  have hge : 19 ≤ Module.finrank ℂ so10 + 1 := by have := finrank_so10_ge_nineteen; omega
  ext X r s
  change (exp10 y.1 * X.1 * (exp10 y.1)ᵀ) r s = (expAdMap y X).1 r s
  rw [exp10_transpose_of_skew y.2]
  have hsum : expAdMap y = ∑ k ∈ Finset.range 19, ((k.factorial : ℂ)⁻¹) • (LieAlgebra.ad ℂ so10 y) ^ k := by
    rw [expAdMap]; symm
    apply Finset.sum_subset (Finset.range_mono hge)
    intro k _ hk; simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, h19, zero_mul, smul_zero]
  rw [hsum]
  suffices hmat : exp10 y.1 * X.1 * exp10 (-y.1) =
      ∑ k ∈ Finset.range 19, ((k.factorial : ℂ)⁻¹) • (((LieAlgebra.ad ℂ so10 y) ^ k) X).1 by
    have := congr_fun (congr_fun hmat r) s
    simpa [LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply,
      Matrix.smul_apply] using this
  simp_rw [ad_pow_eq_sum_choose, Finset.smul_sum, smul_smul]
  simp only [exp10, Finset.sum_mul, Finset.mul_sum]
  have hrew : ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      ((i.factorial : ℂ)⁻¹ • y.1 ^ i) * X.1 * ((j.factorial : ℂ)⁻¹ • (-y.1) ^ j) =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      ((-1 : ℂ) ^ j * (i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹) • (y.1 ^ i * X.1 * y.1 ^ j) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show (-y.1) ^ j = ((-1 : ℂ) ^ j) • y.1 ^ j by
      calc (-y.1) ^ j = ((-1 : ℂ) • y.1) ^ j := by rw [neg_one_smul]
        _ = ((-1 : ℂ) ^ j) • y.1 ^ j := smul_pow _ _ _]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [Finset.sum_comm, hrew]
  rw [← Finset.sum_product']
  symm
  rw [Finset.sum_sigma']
  have hcard_sig : ∀ p ∈ (Finset.range 19).sigma (fun k => Finset.range (k + 1)),
      ¬(p.1 - p.2 < 10 ∧ p.2 < 10) →
      ((p.1.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ p.2 * (p.1.choose p.2 : ℂ))) •
        (y.1 ^ (p.1 - p.2) * X.1 * y.1 ^ p.2) = 0 := by
    intro ⟨k, j⟩ _ hp
    dsimp only at hp
    by_cases h1 : 10 ≤ k - j
    · rw [hpow0 _ h1, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    · have h2 : 10 ≤ j := by omega
      rw [hpow0 _ h2, Matrix.mul_zero, smul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset (fun p : Σ _ : ℕ, ℕ => p.1 - p.2 < 10 ∧ p.2 < 10) _)
    (fun p hp hnot => hcard_sig p hp (fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)))]
  refine Finset.sum_bij'
    (fun p _ => (p.1 - p.2, p.2))
    (fun q _ => ⟨q.1 + q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_product, Finset.mem_range]; exact hp.2
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    exact Prod.ext (by dsimp; omega) rfl
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    have hkj : j ≤ k := by omega
    have hfac : ((k.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ j * (k.choose j : ℂ))) =
        (-1 : ℂ) ^ j * ((k - j).factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ := by
      have hc := Nat.choose_mul_factorial_mul_factorial hkj
      have hc' : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) = (k.factorial : ℂ) := by
        exact_mod_cast hc
      have hf1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hf2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hf3 : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
      field_simp [hf1, hf2, hf3]
      rw [← hc']; ring
    rw [hfac]

/-- Action of `adjGroup so10` on `spaceXO n0` by componentwise conjugation. -/
def actXO (φ : so10 ≃ₗ[ℂ] so10) (hφ : φ ∈ adjGroup so10) (y : spaceXO n0) : spaceXO n0 :=
  ⟨fun i => φ (y.1 i), by
    refine ⟨fun i hi => by dsimp only; rw [y.2.1 i hi, map_zero], ?_⟩
    intro f hf hvan
    have hf' : (fun x : so10 => f (φ x)) ∈ polyFunctions so10 := by
      clear hvan
      rw [polyFunctions] at hf ⊢
      induction hf using Algebra.adjoin_induction with
      | mem g hg =>
        obtain ⟨a, rfl⟩ := hg
        exact Algebra.subset_adjoin ⟨a.comp φ.toLinearMap, rfl⟩
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        exact Subalgebra.add_mem _ ih₁ ih₂
      | mul g₁ g₂ _ _ ih₁ ih₂ =>
        exact Subalgebra.mul_mem _ ih₁ ih₂
    apply y.2.2 _ hf'
    intro s hs
    obtain ⟨ψ, hψ, rfl⟩ := hs
    exact hvan (φ (ψ n0)) ⟨φ * ψ, Subgroup.mul_mem _ hφ hψ, rfl⟩⟩

lemma sum_pderiv_eq_of_subset {ι R : Type*} [DecidableEq ι] [CommRing R]
    (P : MvPolynomial ι ℂ) (s : Finset ι) (hs : P.vars ⊆ s)
    (F : MvPolynomial ι ℂ → ι → R) (h0 : ∀ v, F 0 v = 0) :
    ∑ v ∈ P.vars, F (MvPolynomial.pderiv v P) v = ∑ v ∈ s, F (MvPolynomial.pderiv v P) v := by
  apply Finset.sum_subset hs
  intro v _ hv
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hv, h0]

lemma pderiv_aeval_polynomial {ι : Type*} (g : ι → Polynomial ℂ)
    (P : MvPolynomial ι ℂ) :
    (MvPolynomial.aeval g P).derivative =
      ∑ v ∈ P.vars, MvPolynomial.aeval g (MvPolynomial.pderiv v P) * (g v).derivative := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq =>
    rw [map_add, Polynomial.derivative_add, ihp, ihq]
    set S := p.vars ∪ q.vars
    rw [sum_pderiv_eq_of_subset (p + q) S (MvPolynomial.vars_add_subset p q)
      (fun Q v => MvPolynomial.aeval g Q * (g v).derivative) (fun _ => by simp)]
    rw [sum_pderiv_eq_of_subset p S Finset.subset_union_left
      (fun Q v => MvPolynomial.aeval g Q * (g v).derivative) (fun _ => by simp)]
    rw [sum_pderiv_eq_of_subset q S Finset.subset_union_right
      (fun Q v => MvPolynomial.aeval g Q * (g v).derivative) (fun _ => by simp)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    simp [map_add, add_mul]
  | mul_X p u ih =>
    rw [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, ih]
    set S := insert u p.vars
    have hsub : (p * MvPolynomial.X u).vars ⊆ S :=
      (MvPolynomial.vars_mul p (MvPolynomial.X u)).trans (by simp [S])
    rw [sum_pderiv_eq_of_subset (p * MvPolynomial.X u) S hsub
      (fun (Q : MvPolynomial ι ℂ) (v : ι) => MvPolynomial.aeval g Q * (g v).derivative)
      (fun _ => by simp only [map_zero, zero_mul])]
    rw [sum_pderiv_eq_of_subset p S (Finset.subset_insert u p.vars)
      (fun (Q : MvPolynomial ι ℂ) (v : ι) => MvPolynomial.aeval g Q * (g v).derivative)
      (fun _ => by simp only [map_zero, zero_mul])]
    rw [Finset.sum_mul]
    have hX : ∑ v ∈ S, MvPolynomial.aeval g p * MvPolynomial.aeval g (MvPolynomial.pderiv v (MvPolynomial.X (R := ℂ) u)) *
        (g v).derivative = MvPolynomial.aeval g p * (g u).derivative := by
      rw [Finset.sum_eq_single u]
      · rw [MvPolynomial.pderiv_X (R := ℂ)]; simp
      · intro v _ hvu
        rw [MvPolynomial.pderiv_X (R := ℂ), Pi.single_eq_of_ne hvu.symm, map_zero, mul_zero, zero_mul]
      · intro hu; exact absurd (Finset.mem_insert_self u p.vars) hu
    rw [← hX, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    rw [Derivation.leibniz (MvPolynomial.pderiv v) p (MvPolynomial.X u)]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X]
    ring

/-- Polynomial matrix `exp10 (t • w)` for `w^10 = 0`. -/
def exp10Poly (w : Matrix (Fin 10) (Fin 10) ℂ) : Matrix (Fin 10) (Fin 10) (Polynomial ℂ) :=
  Matrix.of fun i j =>
    ∑ k ∈ Finset.range 10, Polynomial.C (((k.factorial : ℂ)⁻¹) * (w ^ k) i j) * Polynomial.X ^ k

lemma exp10Poly_eval (w : Matrix (Fin 10) (Fin 10) ℂ) (t : ℂ) (i j : Fin 10) :
    (exp10Poly w i j).eval t = exp10 (t • w) i j := by
  simp only [exp10Poly, Matrix.of_apply, exp10, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, smul_pow]
  apply Finset.sum_congr rfl; intro k _; ring

lemma exp10Poly_deriv (w : Matrix (Fin 10) (Fin 10) ℂ) (hw : w ^ 10 = 0) (i j : Fin 10) :
    (exp10Poly w i j).derivative =
      ∑ m : Fin 10, Polynomial.C (w i m) * exp10Poly w m j := by
  simp only [exp10Poly, Matrix.of_apply, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow]
  rw [Finset.sum_range_succ']
  have h0 : Polynomial.C ((((0 : ℕ).factorial : ℂ)⁻¹) * (w ^ 0) i j) *
      (Polynomial.C ((0 : ℕ) : ℂ) * Polynomial.X ^ (0 - 1)) = 0 := by simp
  rw [h0, add_zero]
  have hL : ∑ k ∈ Finset.range 9,
      Polynomial.C ((((k + 1).factorial : ℂ)⁻¹) * (w ^ (k + 1)) i j) *
        (Polynomial.C ((k + 1 : ℕ) : ℂ) * Polynomial.X ^ (k + 1 - 1)) =
      ∑ k ∈ Finset.range 10,
      Polynomial.C (((k.factorial : ℂ)⁻¹) * (w * w ^ k) i j) * Polynomial.X ^ k := by
    symm
    rw [Finset.sum_range_succ]
    have h9 : (w * w ^ 9) i j = 0 := by rw [← pow_succ', hw]; rfl
    rw [h9, mul_zero, map_zero, zero_mul, add_zero]
    symm
    apply Finset.sum_congr rfl; intro k _
    rw [Nat.add_sub_cancel, pow_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [← mul_assoc, ← Polynomial.C_mul]
    congr 2; field_simp [hk1]
  rw [hL]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.mul_apply, Finset.mul_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro m _
  conv_rhs => rw [← mul_assoc, ← Polynomial.C_mul]
  congr 2; ring

lemma exp10Poly_deriv_right (w : Matrix (Fin 10) (Fin 10) ℂ) (hw : w ^ 10 = 0) (i j : Fin 10) :
    (exp10Poly w i j).derivative =
      ∑ m : Fin 10, exp10Poly w i m * Polynomial.C (w m j) := by
  rw [exp10Poly_deriv w hw i j]
  simp only [exp10Poly, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  symm; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  have hcomm : (w * w ^ k) i j = (w ^ k * w) i j := by rw [← pow_succ', ← pow_succ]
  have h1 : ∑ m : Fin 10, Polynomial.C (w i m) * (Polynomial.C ((k.factorial : ℂ)⁻¹ * (w ^ k) m j) * Polynomial.X ^ k) =
      Polynomial.C ((k.factorial : ℂ)⁻¹ * (w * w ^ k) i j) * Polynomial.X ^ k := by
    rw [Matrix.mul_apply, Finset.mul_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _
    rw [← mul_assoc, ← Polynomial.C_mul]; congr 2; ring
  have h2 : ∑ m : Fin 10, Polynomial.C ((k.factorial : ℂ)⁻¹ * (w ^ k) i m) * Polynomial.X ^ k * Polynomial.C (w m j) =
      Polynomial.C ((k.factorial : ℂ)⁻¹ * (w ^ k * w) i j) * Polynomial.X ^ k := by
    rw [Matrix.mul_apply, Finset.mul_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro m _
    rw [mul_right_comm, ← Polynomial.C_mul]; congr 2; ring
  rw [h1, h2, hcomm]

lemma matrix_mul_deriv (A B : Matrix (Fin 10) (Fin 10) (Polynomial ℂ)) :
    (A * B).map Polynomial.derivative =
      A.map Polynomial.derivative * B + A * B.map Polynomial.derivative := by
  ext r s
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Polynomial.derivative_mul,
    Finset.sum_add_distrib]

/-- Every loop-invariant function `f : spaceXO n0 → ℂ` is invariant under `adjGroup so10`. -/
lemma isLoopInvariant_adjGroup_inv {f : spaceXO n0 → ℂ} (hf : IsLoopInvariant n0 f)
    {φ : so10 ≃ₗ[ℂ] so10} (hφ : φ ∈ adjGroup so10) (y : spaceXO n0) :
    f (actXO φ hφ y) = f y := by
  obtain ⟨P, hPeval, hPderiv⟩ := hf
  revert y
  induction hφ using Subgroup.closure_induction with
  | mem ψ hψ =>
    intro y
    obtain ⟨w, hw_nilp, hψ_eq⟩ := hψ
    have hw10 : w.1 ^ 10 = 0 := nilpotent_mat_of_ad_nilpotent w hw_nilp
    have hψ_mem : ψ ∈ adjGroup so10 := Subgroup.subset_closure ⟨w, hw_nilp, hψ_eq⟩
    have hψ_conj : ∀ X : so10, (ψ X).1 = exp10 w.1 * X.1 * exp10 (-w.1) := by
      intro X
      have h1 : ψ X = expAdMap w X := by
        have := congr_arg (fun L : Module.End ℂ so10 => L X) hψ_eq; exact this
      rw [h1, ← expAdMap_eq_conjEquiv_exp10 hw10]
      change (exp10 w.1 * X.1 * (exp10 w.1)ᵀ) = _
      rw [exp10_transpose_of_skew w.2]
    have htw10 : ∀ t : ℂ, (t • w).1 ^ 10 = 0 := fun t => by
      rw [Submodule.coe_smul, smul_pow, hw10, smul_zero]
    have hgt_orth : ∀ t : ℂ,
        (exp10 (t • w.1))ᵀ * exp10 (t • w.1) = 1 ∧ exp10 (t • w.1) * (exp10 (t • w.1))ᵀ = 1 := fun t => by
      have h1 : (exp10 (t • w.1))ᵀ = exp10 (-(t • w.1)) := exp10_transpose_of_skew (t • w).2
      rw [h1]
      have h2 := exp10_mul_exp10_neg (htw10 t)
      exact ⟨mul_eq_one_comm.mp h2, h2⟩
    have hφt_mem : ∀ t : ℂ,
        conjEquiv (exp10 (t • w.1)) (hgt_orth t).1 (hgt_orth t).2 ∈ adjGroup so10 := by
      intro t
      have htw_nilp : IsNilpotent (LieAlgebra.ad ℂ so10 (t • w)) := by
        have h19 : (LieAlgebra.ad ℂ so10 (t • w)) ^ 19 = 0 := by
          apply LinearMap.ext; intro X; apply Subtype.ext
          change (((LieAlgebra.ad ℂ so10 (t • w)) ^ 19) X).1 = 0
          rw [ad_pow_eq_sum_choose]
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_range] at hj
          have hpow0 : ∀ n, 10 ≤ n → (t • w).1 ^ n = 0 := fun n hn => by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [pow_add, htw10 t, Matrix.zero_mul]
          by_cases h10 : 10 ≤ j
          · rw [hpow0 j h10, Matrix.mul_zero, smul_zero]
          · rw [hpow0 (19 - j) (by omega), Matrix.zero_mul, Matrix.zero_mul, smul_zero]
        exact ⟨19, h19⟩
      apply Subgroup.subset_closure
      exact ⟨t • w, htw_nilp, expAdMap_eq_conjEquiv_exp10 (htw10 t)⟩
    let yPoly (i : ℤ) : Matrix (Fin 10) (Fin 10) (Polynomial ℂ) :=
      exp10Poly w.1 * (y.1 i).1.map Polynomial.C * exp10Poly (-w.1)
    let g : Module.Dual ℂ so10 × ℤ → Polynomial ℂ := fun v =>
      ∑ r : Fin 10, ∑ s : Fin 10, Polynomial.C (((2 : ℂ)⁻¹) * v.1 (E r s)) * yPoly v.2 r s
    have hyPoly_eval : ∀ (t : ℂ) (i : ℤ) (r s : Fin 10),
        (yPoly i r s).eval t = ((actXO _ (hφt_mem t) y).1 i).1 r s := by
      intro t i r s
      change ((exp10Poly w.1 * (y.1 i).1.map Polynomial.C * exp10Poly (-w.1)) r s).eval t =
        (exp10 (t • w.1) * (y.1 i).1 * (exp10 (t • w.1))ᵀ) r s
      have htr : (exp10 (t • w.1))ᵀ = exp10 (t • (-w.1)) := by
        rw [exp10_transpose_of_skew (show (t • w.1)ᵀ = -(t • w.1) from (t • w).2), smul_neg]
      rw [htr]
      simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, exp10Poly_eval]
    have hg_eval : ∀ (t : ℂ) (v : Module.Dual ℂ so10 × ℤ),
        (g v).eval t = v.1 ((actXO _ (hφt_mem t) y).1 v.2) := by
      intro t v
      have hX := so10_eq_sum_E ((actXO _ (hφt_mem t) y).1 v.2)
      conv_rhs => rw [hX]
      simp only [map_smul, map_sum, smul_eq_mul, Finset.mul_sum, g, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, hyPoly_eval]
      apply Finset.sum_congr rfl; intro r _
      apply Finset.sum_congr rfl; intro s _; ring
    have hderiv_yPoly : ∀ (i : ℤ) (r s : Fin 10),
        (yPoly i r s).derivative =
          (w.1.map Polynomial.C * yPoly i - yPoly i * w.1.map Polynomial.C) r s := by
      intro i r s
      have hnw10 : (-w.1) ^ 10 = 0 := by
        rw [show -w.1 = (-1 : ℂ) • w.1 from (neg_one_smul ℂ w.1).symm, smul_pow, hw10, smul_zero]
      have hd1 : (exp10Poly w.1).map Polynomial.derivative = w.1.map Polynomial.C * exp10Poly w.1 :=
        Matrix.ext fun a b => exp10Poly_deriv w.1 hw10 a b
      have hd2 : (exp10Poly (-w.1)).map Polynomial.derivative = exp10Poly (-w.1) * (-w.1).map Polynomial.C :=
        Matrix.ext fun a b => exp10Poly_deriv_right (-w.1) hnw10 a b
      have hdC : ((y.1 i).1.map Polynomial.C).map Polynomial.derivative = 0 :=
        Matrix.ext fun a b => by simp
      have hmat : (yPoly i).map Polynomial.derivative =
          w.1.map Polynomial.C * yPoly i - yPoly i * w.1.map Polynomial.C := by
        simp only [yPoly, matrix_mul_deriv, hd1, hd2, hdC, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
        have hneg : (-w.1).map Polynomial.C = -(w.1.map Polynomial.C) :=
          Matrix.ext fun a b => by simp
        rw [hneg, Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg, sub_eq_add_neg]
      exact congr_fun (congr_fun hmat r) s
    have hFderiv : ∀ t : ℂ, (MvPolynomial.aeval g P).derivative.eval t = 0 := by
      intro t
      rw [pderiv_aeval_polynomial, Polynomial.eval_finsetSum]
      set yt := actXO _ (hφt_mem t) y
      have heval_hom : ∀ Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ,
          (MvPolynomial.aeval g Q).eval t = evalCoord n0 Q yt := by
        intro Q
        have : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval g).toRingHom =
            MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun u => u.1 (yt.1 u.2)) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro u; simp [hg_eval t u, yt]
        exact congr_arg (fun h : MvPolynomial _ ℂ →+* ℂ => h Q) this
      have hterm : ∀ v ∈ P.vars,
          (MvPolynomial.aeval g (MvPolynomial.pderiv v P) * (g v).derivative).eval t =
          evalCoord n0 (MvPolynomial.pderiv v P) yt *
            v.1 (loopBracket (fun k => if k = 0 then w else 0) yt.1 v.2) := by
        intro v _
        rw [Polynomial.eval_mul, heval_hom]
        congr 1
        have hlb : loopBracket (fun k => if k = 0 then w else 0) yt.1 v.2 = ⁅w, yt.1 v.2⁆ := by
          unfold loopBracket
          by_cases hlt : v.2 < -1
          · rw [if_pos hlt, yt.2.1 v.2 hlt, lie_zero]
          · rw [if_neg hlt, Finset.sum_eq_single 0]
            · simp
            · intro k _ hk0; simp [hk0]
            · simp
        rw [hlb]
        have hX := so10_eq_sum_E ⁅w, yt.1 v.2⁆
        conv_rhs => rw [hX]
        simp only [g, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
          zero_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          hderiv_yPoly, map_smul, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        have hbr : ((w.1.map Polynomial.C * yPoly v.2 - yPoly v.2 * w.1.map Polynomial.C) r s).eval t =
            (⁅w, yt.1 v.2⁆).1 r s := by
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Polynomial.eval_sub,
            Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, so10_bracket_val,
            hyPoly_eval]
          rfl
        rw [hbr]; ring
      rw [Finset.sum_congr rfl hterm]
      exact hPderiv (fun k => if k = 0 then w else 0) yt
    have hderiv0 : (MvPolynomial.aeval g P).derivative = 0 :=
      Polynomial.funext fun t => by rw [hFderiv t, Polynomial.eval_zero]
    have hconst := Polynomial.eq_C_of_derivative_eq_zero hderiv0
    have heq01 : (MvPolynomial.aeval g P).eval 1 = (MvPolynomial.aeval g P).eval 0 := by
      rw [hconst, Polynomial.eval_C, Polynomial.eval_C]
    have heval_at : ∀ t : ℂ, (MvPolynomial.aeval g P).eval t = f (actXO _ (hφt_mem t) y) := by
      intro t
      rw [← hPeval]
      have : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval g).toRingHom =
          MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun u => u.1 ((actXO _ (hφt_mem t) y).1 u.2)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro u; simp [hg_eval t u]
      exact congr_arg (fun h : MvPolynomial _ ℂ →+* ℂ => h P) this
    rw [heval_at 1, heval_at 0] at heq01
    have h1eq : actXO _ (hφt_mem 1) y = actXO ψ hψ_mem y := by
      apply Subtype.ext; funext i; apply Subtype.ext
      change exp10 ((1 : ℂ) • w.1) * (y.1 i).1 * (exp10 ((1 : ℂ) • w.1))ᵀ = (ψ (y.1 i)).1
      rw [one_smul, exp10_transpose_of_skew w.2, hψ_conj]
    have h0eq : actXO _ (hφt_mem 0) y = y := by
      apply Subtype.ext; funext i; apply Subtype.ext
      change exp10 ((0 : ℂ) • w.1) * (y.1 i).1 * (exp10 ((0 : ℂ) • w.1))ᵀ = (y.1 i).1
      have he0 : exp10 (0 : Matrix (Fin 10) (Fin 10) ℂ) = 1 := by
        simp [exp10, Finset.sum_range_succ']
      rw [zero_smul, he0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [h1eq, h0eq] at heq01
  | one =>
    intro y
    have : actXO 1 (Subgroup.one_mem _) y = y := by
      apply Subtype.ext; funext i; rfl
    rw [this]
  | mul ψ₁ ψ₂ h₁ h₂ ih₁ ih₂ =>
    intro y
    have : actXO (ψ₁ * ψ₂) (Subgroup.mul_mem _ h₁ h₂) y = actXO ψ₁ h₁ (actXO ψ₂ h₂ y) := by
      apply Subtype.ext; funext i; rfl
    rw [this, ih₁, ih₂]
  | inv ψ hψ ih =>
    intro y
    have : actXO ψ hψ (actXO ψ⁻¹ (Subgroup.inv_mem _ hψ) y) = y := by
      apply Subtype.ext; funext i; simp [actXO]
    rw [← ih (actXO ψ⁻¹ (Subgroup.inv_mem _ hψ) y), this]

/-! ### Section 5: Trace and Pfaffian invariants in `invariantSubringNeg n0` -/

/-- Matrix entry functional `(r, s)` on `so10`. -/
def coordDual (r s : Fin 10) : Module.Dual ℂ so10 where
  toFun X := X.1 r s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate variable `a_i` for the `(r, s)` entry at Laurent index `i`. -/
def Xvar (r s : Fin 10) (i : ℤ) : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ :=
  MvPolynomial.X (coordDual r s, i)

lemma evalCoord_Xvar (r s : Fin 10) (i : ℤ) (y : spaceXO n0) :
    evalCoord n0 (Xvar r s i) y = (y.1 i).1 r s := by
  simp only [evalCoord, Xvar, MvPolynomial.eval_X]; rfl

lemma lieDerivAt_C (z : ℕ → so10) (c : ℂ) (y : spaceXO n0) :
    lieDerivAt n0 z (MvPolynomial.C c) y = 0 := by
  simp [lieDerivAt]

lemma lieDerivAt_X (z : ℕ → so10) (v : Module.Dual ℂ so10 × ℤ) (y : spaceXO n0) :
    lieDerivAt n0 z (MvPolynomial.X v) y = v.1 (loopBracket z y.1 v.2) := by
  classical
  simp [lieDerivAt, evalCoord]

lemma lieDerivAt_add (z : ℕ → so10) (P Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) (y : spaceXO n0) :
    lieDerivAt n0 z (P + Q) y = lieDerivAt n0 z P y + lieDerivAt n0 z Q y := by
  classical
  unfold lieDerivAt
  set S := P.vars ∪ Q.vars
  rw [sum_pderiv_eq_of_subset (P + Q) S (MvPolynomial.vars_add_subset P Q)
    (fun R v => evalCoord n0 R y * v.1 (loopBracket z y.1 v.2)) (fun _ => by simp [evalCoord])]
  rw [sum_pderiv_eq_of_subset P S Finset.subset_union_left
    (fun R v => evalCoord n0 R y * v.1 (loopBracket z y.1 v.2)) (fun _ => by simp [evalCoord])]
  rw [sum_pderiv_eq_of_subset Q S Finset.subset_union_right
    (fun R v => evalCoord n0 R y * v.1 (loopBracket z y.1 v.2)) (fun _ => by simp [evalCoord])]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _
  simp [evalCoord, map_add, add_mul]

lemma lieDerivAt_mul (z : ℕ → so10) (P Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) (y : spaceXO n0) :
    lieDerivAt n0 z (P * Q) y =
      evalCoord n0 P y * lieDerivAt n0 z Q y + lieDerivAt n0 z P y * evalCoord n0 Q y := by
  classical
  unfold lieDerivAt
  set S := P.vars ∪ Q.vars
  rw [sum_pderiv_eq_of_subset (P * Q) S (MvPolynomial.vars_mul P Q)
    (fun R v => evalCoord n0 R y * v.1 (loopBracket z y.1 v.2)) (fun _ => by simp [evalCoord])]
  rw [sum_pderiv_eq_of_subset P S Finset.subset_union_left
    (fun R v => evalCoord n0 R y * v.1 (loopBracket z y.1 v.2)) (fun _ => by simp [evalCoord])]
  rw [sum_pderiv_eq_of_subset Q S Finset.subset_union_right
    (fun R v => evalCoord n0 R y * v.1 (loopBracket z y.1 v.2)) (fun _ => by simp [evalCoord])]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro v _
  rw [Derivation.leibniz (MvPolynomial.pderiv v) P Q]
  simp only [evalCoord, smul_eq_mul, map_add, map_mul]
  ring

lemma lieDerivAt_smul (z : ℕ → so10) (c : ℂ) (P : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) (y : spaceXO n0) :
    lieDerivAt n0 z (c • P) y = c * lieDerivAt n0 z P y := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, lieDerivAt_mul, lieDerivAt_C, zero_mul, add_zero]
  simp [evalCoord]

lemma lieDerivAt_sum {α : Type*} (s : Finset α) (z : ℕ → so10)
    (f : α → MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) (y : spaceXO n0) :
    lieDerivAt n0 z (∑ a ∈ s, f a) y = ∑ a ∈ s, lieDerivAt n0 z (f a) y := by
  classical
  induction s using Finset.induction with
  | empty => simpa using lieDerivAt_C z 0 y
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lieDerivAt_add, ih]

lemma lieDerivAt_prod {α : Type*} [DecidableEq α] (s : Finset α) (z : ℕ → so10)
    (f : α → MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) (y : spaceXO n0) :
    lieDerivAt n0 z (∏ a ∈ s, f a) y =
      ∑ a ∈ s, lieDerivAt n0 z (f a) y * ∏ b ∈ s.erase a, evalCoord n0 (f b) y := by
  induction s using Finset.induction with
  | empty => simpa using lieDerivAt_C z 1 y
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, lieDerivAt_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    rw [Finset.mul_sum, add_comm]
    congr 1
    · simp only [evalCoord, map_prod]
    · apply Finset.sum_congr rfl; intro b hb
      have hab : a ≠ b := fun h => ha (h ▸ hb)
      rw [Finset.erase_insert_of_ne hab, Finset.prod_insert (by simp [ha])]
      ring

/-- Degree-`i` matrix of coordinate polynomials. -/
def mat1Poly (i : ℤ) : Matrix (Fin 10) (Fin 10) (MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) :=
  Matrix.of fun r s => if i < -1 then 0 else Xvar r s i

/-- Degree-`d` coefficient of `Y(t)^m` as a `10 × 10` matrix of coordinate polynomials. -/
def matPowPoly : ℕ → ℤ → Matrix (Fin 10) (Fin 10) (MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ)
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d =>
    if d < -((m + 1 : ℕ) : ℤ) then 0
    else ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m), matPowPoly m (d - j) * mat1Poly j

def evalMat (M : Matrix (Fin 10) (Fin 10) (MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ))
    (y : spaceXO n0) : Matrix (Fin 10) (Fin 10) ℂ :=
  M.map (fun P => evalCoord n0 P y)

def lieDerivMat (z : ℕ → so10)
    (M : Matrix (Fin 10) (Fin 10) (MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ))
    (y : spaceXO n0) : Matrix (Fin 10) (Fin 10) ℂ :=
  M.map (fun P => lieDerivAt n0 z P y)

lemma evalMat_mul (A B : Matrix (Fin 10) (Fin 10) (MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ))
    (y : spaceXO n0) :
    evalMat (A * B) y = evalMat A y * evalMat B y := by
  ext r s; simp [evalMat, Matrix.mul_apply, evalCoord, map_sum, map_mul]

lemma lieDerivMat_mul (z : ℕ → so10)
    (A B : Matrix (Fin 10) (Fin 10) (MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ)) (y : spaceXO n0) :
    lieDerivMat z (A * B) y = evalMat A y * lieDerivMat z B y + lieDerivMat z A y * evalMat B y := by
  ext r s
  simp only [lieDerivMat, evalMat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    lieDerivAt_sum, lieDerivAt_mul, Finset.sum_add_distrib]

lemma evalMat_mat1Poly (i : ℤ) (y : spaceXO n0) : evalMat (mat1Poly i) y = (y.1 i).1 := by
  ext r s
  simp only [evalMat, mat1Poly, Matrix.map_apply, Matrix.of_apply]
  split_ifs with hi
  · rw [y.2.1 i hi]; simp [evalCoord]
  · exact evalCoord_Xvar r s i y

lemma matPowPoly_eq_zero_of_lt (m : ℕ) (d : ℤ) (hd : d < -(m : ℤ)) : matPowPoly m d = 0 := by
  cases m with
  | zero => simp [matPowPoly, show d ≠ 0 by omega]
  | succ m => unfold matPowPoly; exact if_pos hd

lemma evalMat_matPowPoly_succ (m : ℕ) (d : ℤ) (y : spaceXO n0) :
    evalMat (matPowPoly (m + 1) d) y =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m), evalMat (matPowPoly m (d - j)) y * (y.1 j).1 := by
  have hdef : matPowPoly (m + 1) d =
      if d < -((m + 1 : ℕ) : ℤ) then 0
      else ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m), matPowPoly m (d - j) * mat1Poly j := rfl
  rw [hdef]
  split_ifs with hd
  · have hemp : Finset.Icc (-1 : ℤ) (d + m) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    ext r s; simp [evalMat, evalCoord]
  · ext r s
    simp only [evalMat, Matrix.map_apply, Matrix.sum_apply]
    have hsum : evalCoord n0 (∑ x ∈ Finset.Icc (-1) (d + ↑m), (matPowPoly m (d - x) * mat1Poly x) r s) y =
        ∑ x ∈ Finset.Icc (-1) (d + ↑m), evalCoord n0 ((matPowPoly m (d - x) * mat1Poly x) r s) y :=
      map_sum _ _ _
    rw [hsum]
    apply Finset.sum_congr rfl; intro j _
    have hmul := congr_fun (congr_fun (evalMat_mul (matPowPoly m (d - j)) (mat1Poly j) y) r) s
    rw [evalMat_mat1Poly] at hmul
    exact hmul

lemma lieDerivMat_mat1Poly (z : ℕ → so10) (i : ℤ) (y : spaceXO n0) :
    lieDerivMat z (mat1Poly i) y =
      if i < -1 then 0
      else ∑ k ∈ Finset.range ((i + 1).toNat + 1), ((z k).1 * (y.1 (i - k)).1 - (y.1 (i - k)).1 * (z k).1) := by
  ext r s
  simp only [lieDerivMat, mat1Poly, Matrix.map_apply, Matrix.of_apply]
  split_ifs with hi
  · simpa using lieDerivAt_C z 0 y
  · rw [Xvar, lieDerivAt_X]
    change (loopBracket z y.1 i).1 r s = _
    simp only [loopBracket, if_neg hi, Submodule.coe_sum, Matrix.sum_apply, so10_bracket_val]

lemma lieDerivMat_matPowPoly (z : ℕ → so10) (m : ℕ) (d : ℤ) (y : spaceXO n0) :
    lieDerivMat z (matPowPoly m d) y =
      if d < -(m : ℤ) then 0
      else ∑ k ∈ Finset.range ((d + m).toNat + 1),
        ((z k).1 * evalMat (matPowPoly m (d - k)) y - evalMat (matPowPoly m (d - k)) y * (z k).1) := by
  induction m generalizing d with
  | zero =>
    split_ifs with hd
    · rw [matPowPoly_eq_zero_of_lt 0 d hd]; ext r s; simpa [lieDerivMat] using lieDerivAt_C z 0 y
    · by_cases h0 : d = 0
      · subst h0
        have hL : lieDerivMat z (matPowPoly 0 0) y = 0 := by
          ext r s; simp only [lieDerivMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> [simpa using lieDerivAt_C z 1 y; simpa using lieDerivAt_C z 0 y]
        rw [hL]; symm
        rw [Finset.sum_eq_single 0]
        · have h1 : evalMat (matPowPoly 0 0) y = 1 := by
            ext r s; simp only [evalMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
            split_ifs <;> simp [evalCoord]
          simp [h1]
        · intro k hk hk0
          simp only [Finset.mem_range] at hk
          omega
        · simp
      · have hL : lieDerivMat z (matPowPoly 0 d) y = 0 := by
          ext r s; simp only [lieDerivMat, matPowPoly, h0, ↓reduceIte, Matrix.map_apply, Matrix.zero_apply]
          simpa using lieDerivAt_C z 0 y
        rw [hL]; symm
        apply Finset.sum_eq_zero; intro k hk
        by_cases hdk : d - k = 0
        · have h1 : evalMat (matPowPoly 0 (d - k)) y = 1 := by
            rw [hdk]; ext r s
            simp only [evalMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
            split_ifs <;> simp [evalCoord]
          simp [h1]
        · have h0' : evalMat (matPowPoly 0 (d - k)) y = 0 := by
            ext r s; simp [evalMat, matPowPoly, hdk, evalCoord]
          simp [h0']
  | succ m ih =>
    split_ifs with hd
    · rw [matPowPoly_eq_zero_of_lt (m + 1) d hd]; ext r s; simpa [lieDerivMat] using lieDerivAt_C z 0 y
    · have hdef : matPowPoly (m + 1) d =
          ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m), matPowPoly m (d - j) * mat1Poly j := by
        have hd' : ¬ (d + (m : ℤ) < -1) := by omega
        simp [matPowPoly, hd']
      rw [hdef]
      have hsum_deriv : lieDerivMat z (∑ j ∈ Finset.Icc (-1 : ℤ) (d + m), matPowPoly m (d - j) * mat1Poly j) y =
          ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m), lieDerivMat z (matPowPoly m (d - j) * mat1Poly j) y := by
        ext r s; simp only [lieDerivMat, Matrix.map_apply, Matrix.sum_apply, lieDerivAt_sum]
      rw [hsum_deriv]
      simp_rw [lieDerivMat_mul, evalMat_mat1Poly, lieDerivMat_mat1Poly, ih]
      -- For j ∈ Icc (-1) (d + m), we have ¬(j < -1) and ¬(d - j < -m)
      have hclean : ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m),
          (evalMat (matPowPoly m (d - j)) y *
            (if j < -1 then 0 else ∑ k ∈ Finset.range ((j + 1).toNat + 1),
              ((z k).1 * (y.1 (j - k)).1 - (y.1 (j - k)).1 * (z k).1)) +
          (if d - j < -(m : ℤ) then 0 else ∑ k ∈ Finset.range ((d - j + m).toNat + 1),
            ((z k).1 * evalMat (matPowPoly m (d - j - k)) y - evalMat (matPowPoly m (d - j - k)) y * (z k).1)) *
            (y.1 j).1) =
          ∑ k ∈ Finset.range ((d + (m + 1 : ℕ)).toNat + 1),
            ((z k).1 * (∑ j ∈ Finset.Icc (-1 : ℤ) (d - k + m), evalMat (matPowPoly m (d - k - j)) y * (y.1 j).1) -
             (∑ j ∈ Finset.Icc (-1 : ℤ) (d - k + m), evalMat (matPowPoly m (d - k - j)) y * (y.1 j).1) * (z k).1) := by
        -- Extend both inner k-sums to range ((d + (m+1)).toNat + 1) since extra terms vanish!
        set K := (d + (m + 1 : ℕ)).toNat + 1
        have hterm1 : ∀ j ∈ Finset.Icc (-1 : ℤ) (d + m),
            evalMat (matPowPoly m (d - j)) y *
              (if j < -1 then 0 else ∑ k ∈ Finset.range ((j + 1).toNat + 1),
                ((z k).1 * (y.1 (j - k)).1 - (y.1 (j - k)).1 * (z k).1)) =
            ∑ k ∈ Finset.range K,
              (evalMat (matPowPoly m (d - j)) y * (z k).1 * (y.1 (j - k)).1 -
               evalMat (matPowPoly m (d - j)) y * (y.1 (j - k)).1 * (z k).1) := by
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [if_neg (by omega), Matrix.mul_sum]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : (j + 1).toNat + 1 ≤ K))]
          · apply Finset.sum_congr rfl; intro k _; simp [mul_sub, Matrix.mul_assoc]
          · intro k _ hk
            simp only [Finset.mem_range, not_lt] at hk
            have hlt : j - (k : ℤ) < -1 := by omega
            rw [y.2.1 _ hlt]; simp
        have hterm2 : ∀ j ∈ Finset.Icc (-1 : ℤ) (d + m),
            (if d - j < -(m : ℤ) then 0 else ∑ k ∈ Finset.range ((d - j + m).toNat + 1),
              ((z k).1 * evalMat (matPowPoly m (d - j - k)) y - evalMat (matPowPoly m (d - j - k)) y * (z k).1)) *
              (y.1 j).1 =
            ∑ k ∈ Finset.range K,
              ((z k).1 * evalMat (matPowPoly m (d - j - k)) y * (y.1 j).1 -
               evalMat (matPowPoly m (d - j - k)) y * (z k).1 * (y.1 j).1) := by
          intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [if_neg (by omega), Matrix.sum_mul]
          rw [← Finset.sum_subset (Finset.range_mono (by omega : (d - j + m).toNat + 1 ≤ K))]
          · apply Finset.sum_congr rfl; intro k _; simp [sub_mul, Matrix.mul_assoc]
          · intro k _ hk
            simp only [Finset.mem_range, not_lt] at hk
            have hlt : d - j - (k : ℤ) < -(m : ℤ) := by omega
            have h0 : evalMat (matPowPoly m (d - j - k)) y = 0 := by
              rw [matPowPoly_eq_zero_of_lt m _ hlt]; ext r s; simp [evalMat, evalCoord]
            rw [h0]; simp
        rw [Finset.sum_congr rfl (fun j hj => by rw [hterm1 j hj, hterm2 j hj])]
        rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.Icc (-1 : ℤ) (d + m))]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k hk
        simp only [Finset.mem_range] at hk
        -- Reindex j' = j - k in the first sum!
        have hshift : ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m),
            (evalMat (matPowPoly m (d - j)) y * (z k).1 * (y.1 (j - k)).1 -
             evalMat (matPowPoly m (d - j)) y * (y.1 (j - k)).1 * (z k).1) =
            ∑ j' ∈ Finset.Icc (-1 : ℤ) (d - k + m),
            (evalMat (matPowPoly m (d - k - j')) y * (z k).1 * (y.1 j').1 -
             evalMat (matPowPoly m (d - k - j')) y * (y.1 j').1 * (z k).1) := by
          -- Terms with j - k < -1 vanish!
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega : (-1 : ℤ) ≤ -1 + k))]
          · refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j1 _ j2 _ h; omega
            · intro j' hj'; refine ⟨j' + k, ?_, by ring⟩
              simp only [Finset.mem_Icc] at hj' ⊢; omega
            · intro j _; congr 2 <;> congr 1 <;> congr 1 <;> ring
          · intro j hj hnot
            simp only [Finset.mem_Icc] at hj hnot
            have hlt : j - (k : ℤ) < -1 := by omega
            rw [y.2.1 _ hlt]; simp
        have htrunc : ∑ j ∈ Finset.Icc (-1 : ℤ) (d + m),
            ((z k).1 * evalMat (matPowPoly m (d - j - k)) y * (y.1 j).1 -
             evalMat (matPowPoly m (d - j - k)) y * (z k).1 * (y.1 j).1) =
            ∑ j ∈ Finset.Icc (-1 : ℤ) (d - k + m),
            ((z k).1 * evalMat (matPowPoly m (d - k - j)) y * (y.1 j).1 -
             evalMat (matPowPoly m (d - k - j)) y * (z k).1 * (y.1 j).1) := by
          rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : d - k + m ≤ d + m))]
          · apply Finset.sum_congr rfl; intro j _; congr 2 <;> congr 1 <;> congr 1 <;> ring
          · intro j hj hnot
            simp only [Finset.mem_Icc] at hj hnot
            have hlt : d - j - (k : ℤ) < -(m : ℤ) := by omega
            have h0 : evalMat (matPowPoly m (d - j - k)) y = 0 := by
              rw [matPowPoly_eq_zero_of_lt m _ hlt]; ext r s; simp [evalMat, evalCoord]
            rw [h0]; simp
        rw [hshift, htrunc, ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_mul,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        simp only [Matrix.mul_assoc]; abel
      rw [hclean]
      apply Finset.sum_congr rfl; intro k _
      rw [evalMat_matPowPoly_succ]

lemma lieDerivAt_trace_matPowPoly (z : ℕ → so10) (m : ℕ) (d : ℤ) (y : spaceXO n0) :
    lieDerivAt n0 z (matPowPoly m d).trace y = 0 := by
  have htr : lieDerivAt n0 z (matPowPoly m d).trace y = (lieDerivMat z (matPowPoly m d) y).trace := by
    simp [Matrix.trace, Matrix.diag, lieDerivMat, lieDerivAt_sum]
  rw [htr, lieDerivMat_matPowPoly]
  split_ifs
  · simp
  · rw [Matrix.trace_sum]
    apply Finset.sum_eq_zero; intro k _
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

lemma evalMat_matPowPoly_scale (m : ℕ) (d : ℤ) (μ : ℂˣ) (y y' : spaceXO n0)
    (hy' : ∀ i : ℤ, y'.1 i = ((μ : ℂ) ^ i) • y.1 i) :
    evalMat (matPowPoly m d) y' = ((μ : ℂ) ^ d) • evalMat (matPowPoly m d) y := by
  induction m generalizing d with
  | zero =>
    by_cases h0 : d = 0
    · subst h0; ext r s; simp only [matPowPoly, ↓reduceIte, evalMat, Matrix.map_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, zpow_zero, one_mul]
      split_ifs <;> simp [evalCoord]
    · ext r s; simp [matPowPoly, h0, evalMat, evalCoord]
  | succ m ih =>
    rw [evalMat_matPowPoly_succ, evalMat_matPowPoly_succ, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [ih (d - j), hy' j, Submodule.coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← zpow_add₀ μ.ne_zero, sub_add_cancel]

/-- Trace invariant `tr^m(d)` as an element of `invariantSubringNeg n0` for `d < 0`. -/
def trInv (m : ℕ) (d : ℤ) (hd : d < 0) : invariantSubringNeg n0 :=
  ⟨fun y => evalCoord n0 (matPowPoly m d).trace y,
    Algebra.subset_adjoin ⟨⟨(matPowPoly m d).trace, fun _ => rfl,
      fun z y => lieDerivAt_trace_matPowPoly z m d y⟩,
      ⟨d, hd, fun μ y y' hy' => by
        dsimp only
        have htr : ∀ x : spaceXO n0, evalCoord n0 (matPowPoly m d).trace x = (evalMat (matPowPoly m d) x).trace :=
          fun x => by simp [Matrix.trace, Matrix.diag, evalMat, evalCoord, map_sum]
        rw [htr y', htr y, evalMat_matPowPoly_scale m d μ y y' hy', Matrix.trace_smul, smul_eq_mul]⟩⟩⟩

def invA : invariantSubringNeg n0 := trInv 2 (-1) (by omega)
def invB : invariantSubringNeg n0 := trInv 6 (-4) (by omega)
def invC : invariantSubringNeg n0 := trInv 8 (-5) (by omega)

/-- The finite set of 5-tuples `d : Fin 5 → ℤ` with `d k ∈ {-1, 0, 1}` and `∑ k, d k = -3`. -/
def degTuplesNeg3 : Finset (Fin 5 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 5 => ({-1, 0, 1} : Finset ℤ)).filter (fun d => ∑ k : Fin 5, d k = -3)

/-- Helper pairing index `2k` and `2k+1` in `Fin 10`. -/
def pairL (k : Fin 5) : Fin 10 := ⟨2 * k.1, by omega⟩
def pairR (k : Fin 5) : Fin 10 := ⟨2 * k.1 + 1, by omega⟩

/-- Coordinate polynomial for the normalized Pfaffian coefficient `Pf(-3)`. -/
def P_pf3 : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ :=
  ((3840 : ℂ)⁻¹) • ∑ d ∈ degTuplesNeg3, ∑ σ : Equiv.Perm (Fin 10),
    (Equiv.Perm.sign σ : ℂ) • ∏ k : Fin 5, Xvar (σ (pairL k)) (σ (pairR k)) (d k)

/-- General Pfaffian derivative cancellation: for any skew-symmetric `Z` and any family of
skew-symmetric matrices `A : ℤ → Matrix (Fin 10) (Fin 10) ℂ`, the `Z`-commutator derivative
of the degree-`s` Pfaffian sum vanishes. -/
lemma pfaffian_deriv_cancel (Z : Matrix (Fin 10) (Fin 10) ℂ) (hZ : Zᵀ = -Z)
    (A : ℤ → Matrix (Fin 10) (Fin 10) ℂ) (hA : ∀ i, (A i)ᵀ = -A i)
    (D : Finset (Fin 5 → ℤ))
    (hD_perm : ∀ d ∈ D, ∀ k j : Fin 5, d ∘ Equiv.swap k j ∈ D) :
    ∑ d ∈ D, ∑ k₀ : Fin 5, ∑ σ : Equiv.Perm (Fin 10),
      (Equiv.Perm.sign σ : ℂ) *
      ((Z * A (d k₀) - A (d k₀) * Z) (σ (pairL k₀)) (σ (pairR k₀)) *
        ∏ k ∈ Finset.univ.erase k₀, A (d k) (σ (pairL k)) (σ (pairR k))) = 0 := by
  have hZ_skew : ∀ a b, Z b a = -Z a b := fun a b => by
    have := congr_fun (congr_fun hZ a) b; simpa [Matrix.transpose_apply] using this
  have hA_skew : ∀ i a b, A i b a = -A i a b := fun i a b => by
    have := congr_fun (congr_fun (hA i) a) b; simpa [Matrix.transpose_apply] using this
  have hZ_diag : ∀ a, Z a a = 0 := fun a => by
    have := hZ_skew a a; linear_combination this / 2
  have hA_diag : ∀ i a, A i a a = 0 := fun i a => by
    have := hA_skew i a a; linear_combination this / 2
  -- Split into left term (Z * A) and right term (-A * Z)
  have hsplit : ∀ (d : Fin 5 → ℤ) (k₀ : Fin 5) (σ : Equiv.Perm (Fin 10)),
      (Z * A (d k₀) - A (d k₀) * Z) (σ (pairL k₀)) (σ (pairR k₀)) =
      ∑ m : Fin 10, Z (σ (pairL k₀)) (σ m) * A (d k₀) (σ m) (σ (pairR k₀)) +
      ∑ m : Fin 10, Z (σ (pairR k₀)) (σ m) * A (d k₀) (σ (pairL k₀)) (σ m) := by
    intro d k₀ σ
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∑ r : Fin 10, Z (σ (pairL k₀)) r * A (d k₀) r (σ (pairR k₀)) =
        ∑ m : Fin 10, Z (σ (pairL k₀)) (σ m) * A (d k₀) (σ m) (σ (pairR k₀)) :=
      (Equiv.sum_comp σ (fun r => Z (σ (pairL k₀)) r * A (d k₀) r (σ (pairR k₀)))).symm
    have h2 : -(∑ r : Fin 10, A (d k₀) (σ (pairL k₀)) r * Z r (σ (pairR k₀))) =
        ∑ m : Fin 10, Z (σ (pairR k₀)) (σ m) * A (d k₀) (σ (pairL k₀)) (σ m) := by
      rw [← Equiv.sum_comp σ (fun r => A (d k₀) (σ (pairL k₀)) r * Z r (σ (pairR k₀)))]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro m _
      rw [hZ_skew (σ (pairR k₀)) (σ m)]; ring
    rw [h1, sub_eq_add_neg, h2]
  simp_rw [hsplit, add_mul, mul_add, Finset.sum_add_distrib]
  -- Both sums vanish by the exact same involution! Prove a single helper for any (u, v) in pair k₀.
  have hvanish : ∀ (k₀ : Fin 5) (u v : Fin 10),
      (u = pairL k₀ ∧ v = pairR k₀) ∨ (u = pairR k₀ ∧ v = pairL k₀) →
      ∑ d ∈ D, ∑ σ : Equiv.Perm (Fin 10),
        (Equiv.Perm.sign σ : ℂ) *
        ((∑ m : Fin 10, Z (σ u) (σ m) * A (d k₀) (σ m) (σ v)) *
          ∏ k ∈ Finset.univ.erase k₀, A (d k) (σ (pairL k)) (σ (pairR k))) = 0 := by
    intro k₀ u v huv
    have huv_ne : u ≠ v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pairL, pairR, Fin.ext_iff] <;> omega
    -- Pull ∑ m : Fin 10 to the outside
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro m _
    by_cases hmu : m = u
    · subst hmu; apply Finset.sum_eq_zero; intro d _; apply Finset.sum_eq_zero; intro σ _
      simp [hZ_diag]
    · by_cases hmv : m = v
      · subst hmv; apply Finset.sum_eq_zero; intro d _; apply Finset.sum_eq_zero; intro σ _
        simp [hA_diag]
      · -- m lies in some pair j ≠ k₀ with partner m'
        let j : Fin 5 := ⟨m.1 / 2, by omega⟩
        have hjk : j ≠ k₀ := by
          intro heq
          have : m = pairL k₀ ∨ m = pairR k₀ := by
            have hm : m.1 = 2 * k₀.1 ∨ m.1 = 2 * k₀.1 + 1 := by
              have : m.1 / 2 = k₀.1 := congr_arg Fin.val heq
              omega
            rcases hm with h1 | h1
            · left; exact Fin.ext h1
            · right; exact Fin.ext h1
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases this with rfl | rfl <;> contradiction
        let m' : Fin 10 := if m = pairL j then pairR j else pairL j
        have hm_or : (m = pairL j ∧ m' = pairR j) ∨ (m = pairR j ∧ m' = pairL j) := by
          have hm : m.1 = 2 * j.1 ∨ m.1 = 2 * j.1 + 1 := by dsimp [j]; omega
          rcases hm with h1 | h1
          · left; have hml : m = pairL j := Fin.ext h1; exact ⟨hml, by simp [m', hml]⟩
          · right; have hmr : m = pairR j := Fin.ext h1
            have hne : m ≠ pairL j := by intro heq; have := congr_arg Fin.val heq; simp [pairL] at this; omega
            exact ⟨hmr, by simp [m', hne]⟩
        have hvm' : v ≠ m' := by
          intro heq
          have h1 : v.1 / 2 = k₀.1 := by rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hv] <;> simp [pairL, pairR] <;> omega
          have h2 : m'.1 / 2 = j.1 := by rcases hm_or with ⟨_, hm'⟩ | ⟨_, hm'⟩ <;> rw [hm'] <;> simp [pairL, pairR] <;> omega
          rw [heq] at h1; exact hjk (Fin.ext (h2.symm.trans h1))
        have hum' : u ≠ m' := by
          intro heq
          have h1 : u.1 / 2 = k₀.1 := by rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu] <;> simp [pairL, pairR] <;> omega
          have h2 : m'.1 / 2 = j.1 := by rcases hm_or with ⟨_, hm'⟩ | ⟨_, hm'⟩ <;> rw [hm'] <;> simp [pairL, pairR] <;> omega
          rw [heq] at h1; exact hjk (Fin.ext (h2.symm.trans h1))
        have hmm' : m ≠ m' := by
          rcases hm_or with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> rw [hm1, hm2] <;>
            simp [pairL, pairR, Fin.ext_iff] <;> omega
        rw [Finset.sum_comm]
        set S := ∑ d ∈ D, ∑ σ : Equiv.Perm (Fin 10),
          (Equiv.Perm.sign σ : ℂ) * (Z (σ u) (σ m) * A (d k₀) (σ m) (σ v) *
            ∏ k ∈ Finset.univ.erase k₀, A (d k) (σ (pairL k)) (σ (pairR k)))
        suffices hneg : S = -S by
          have h2 : (2 : ℂ) * S = 0 := by rw [two_mul]; nth_rw 2 [hneg]; exact add_neg_cancel S
          exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        dsimp only [S]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun d _ => d ∘ Equiv.swap k₀ j) ?_ ?_ ?_ ?_
        · intro d hd; exact hD_perm d hd k₀ j
        · intro d1 _ d2 _ h
          funext k; have := congr_fun h (Equiv.swap k₀ j k); simpa using this
        · intro d hd; refine ⟨d ∘ Equiv.swap k₀ j, hD_perm d hd k₀ j, ?_⟩
          funext k; simp
        · intro d _
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun σ _ => σ * Equiv.swap v m') ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro σ1 _ σ2 _ h; exact mul_right_cancel h
          · intro σ _; refine ⟨σ * Equiv.swap v m', Finset.mem_univ _, by simp [mul_assoc]⟩
          · intro σ _
            have hsgn : (Equiv.Perm.sign (σ * Equiv.swap v m') : ℂ) = -(Equiv.Perm.sign σ : ℂ) := by
              rw [map_mul, Equiv.Perm.sign_swap hvm']; simp
            have hsu : (σ * Equiv.swap v m') u = σ u := by
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne huv_ne hum']
            have hsm : (σ * Equiv.swap v m') m = σ m := by
              simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmv hmm']
            have hsv : (σ * Equiv.swap v m') v = σ m' := by simp [Equiv.Perm.mul_apply]
            have hsm' : (σ * Equiv.swap v m') m' = σ v := by simp [Equiv.Perm.mul_apply]
            have hj_mem : j ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem]
            have hrest : ∏ k ∈ (Finset.univ.erase k₀).erase j,
                A ((d ∘ Equiv.swap k₀ j) k) ((σ * Equiv.swap v m') (pairL k)) ((σ * Equiv.swap v m') (pairR k)) =
                ∏ k ∈ (Finset.univ.erase k₀).erase j, A (d k) (σ (pairL k)) (σ (pairR k)) := by
              apply Finset.prod_congr rfl; intro k hk
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
              have hkl_v : pairL k ≠ v := by
                intro heq; have h1 : (pairL k).1 / 2 = k.1 := by simp [pairL]
                have h2 : v.1 / 2 = k₀.1 := by rcases huv with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rw [hv] <;> simp [pairL, pairR] <;> omega
                rw [heq] at h1; exact hk.2 (Fin.ext (h1.symm.trans h2))
              have hkl_m' : pairL k ≠ m' := by
                intro heq; have h1 : (pairL k).1 / 2 = k.1 := by simp [pairL]
                have h2 : m'.1 / 2 = j.1 := by rcases hm_or with ⟨_, hm'⟩ | ⟨_, hm'⟩ <;> rw [hm'] <;> simp [pairL, pairR] <;> omega
                rw [heq] at h1; exact hk.1 (Fin.ext (h1.symm.trans h2))
              have hkr_v : pairR k ≠ v := by
                intro heq; have h1 : (pairR k).1 / 2 = k.1 := by simp [pairR]; omega
                have h2 : v.1 / 2 = k₀.1 := by rcases huv with ⟨_, hv⟩ | ⟨_, hv⟩ <;> rw [hv] <;> simp [pairL, pairR] <;> omega
                rw [heq] at h1; exact hk.2 (Fin.ext (h1.symm.trans h2))
              have hkr_m' : pairR k ≠ m' := by
                intro heq; have h1 : (pairR k).1 / 2 = k.1 := by simp [pairR]; omega
                have h2 : m'.1 / 2 = j.1 := by rcases hm_or with ⟨_, hm'⟩ | ⟨_, hm'⟩ <;> rw [hm'] <;> simp [pairL, pairR] <;> omega
                rw [heq] at h1; exact hk.1 (Fin.ext (h1.symm.trans h2))
              simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hk.2 hk.1,
                Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkl_v hkl_m',
                Equiv.swap_apply_of_ne_of_ne hkr_v hkr_m']
            rw [hsgn, hsu, hsm, hsv, hrest]
            simp only [Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right]
            rcases hm_or with ⟨hml, hmr⟩ | ⟨hmr, hml⟩
            · rw [← hml, ← hmr, hsm, hsm']; ring
            · rw [← hml, ← hmr, hsm, hsm', hA_skew (d k₀) (σ m) (σ v), hA_skew (d j) (σ m) (σ m')]; ring
  have hL : ∑ d ∈ D, ∑ k₀ : Fin 5, ∑ σ : Equiv.Perm (Fin 10),
      (Equiv.Perm.sign σ : ℂ) *
      ((∑ m : Fin 10, Z (σ (pairL k₀)) (σ m) * A (d k₀) (σ m) (σ (pairR k₀))) *
        ∏ k ∈ Finset.univ.erase k₀, A (d k) (σ (pairL k)) (σ (pairR k))) = 0 := by
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro k₀ _
    exact hvanish k₀ (pairL k₀) (pairR k₀) (Or.inl ⟨rfl, rfl⟩)
  have hR : ∑ d ∈ D, ∑ k₀ : Fin 5, ∑ σ : Equiv.Perm (Fin 10),
      (Equiv.Perm.sign σ : ℂ) *
      ((∑ m : Fin 10, Z (σ (pairR k₀)) (σ m) * A (d k₀) (σ (pairL k₀)) (σ m)) *
        ∏ k ∈ Finset.univ.erase k₀, A (d k) (σ (pairL k)) (σ (pairR k))) = 0 := by
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro k₀ _
    have hskew_term : ∀ (d : Fin 5 → ℤ) (σ : Equiv.Perm (Fin 10)),
        (∑ m : Fin 10, Z (σ (pairR k₀)) (σ m) * A (d k₀) (σ (pairL k₀)) (σ m)) =
        -(∑ m : Fin 10, Z (σ (pairR k₀)) (σ m) * A (d k₀) (σ m) (σ (pairL k₀))) := by
      intro d σ; rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro m _; rw [hA_skew (d k₀) (σ m) (σ (pairL k₀))]; ring
    simp_rw [hskew_term, neg_mul, mul_neg, Finset.sum_neg_distrib]
    rw [hvanish k₀ (pairR k₀) (pairL k₀) (Or.inr ⟨rfl, rfl⟩), neg_zero]
  rw [hL, hR, add_zero]

lemma lieDerivAt_P_pf3 (z : ℕ → so10) (y : spaceXO n0) :
    lieDerivAt n0 z P_pf3 y = 0 := by
  unfold P_pf3
  rw [lieDerivAt_smul]
  suffices h0 : lieDerivAt n0 z (∑ d ∈ degTuplesNeg3, ∑ σ : Equiv.Perm (Fin 10),
      (Equiv.Perm.sign σ : ℂ) • ∏ k : Fin 5, Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y = 0 by
    rw [h0, mul_zero]
  simp only [lieDerivAt_sum, lieDerivAt_smul, lieDerivAt_prod]
  -- Expand lieDerivAt (Xvar ... (d k₀)) into ∑ r ∈ range 3, [z r, y (d k₀ - r)]
  have hX : ∀ (d : Fin 5 → ℤ), d ∈ degTuplesNeg3 → ∀ (σ : Equiv.Perm (Fin 10)) (k₀ : Fin 5),
      lieDerivAt n0 z (Xvar (σ (pairL k₀)) (σ (pairR k₀)) (d k₀)) y =
      ∑ r ∈ Finset.range 3,
        ((z r).1 * (y.1 (d k₀ - r)).1 - (y.1 (d k₀ - r)).1 * (z r).1) (σ (pairL k₀)) (σ (pairR k₀)) := by
    intro d hd σ k₀
    have hd_mem : d k₀ ∈ ({-1, 0, 1} : Finset ℤ) := by
      simp only [degTuplesNeg3, Finset.mem_filter, Fintype.mem_piFinset] at hd; exact hd.1 k₀
    have hge : -1 ≤ d k₀ ∧ d k₀ ≤ 1 := by simp at hd_mem; omega
    rw [Xvar, lieDerivAt_X]
    change (loopBracket z y.1 (d k₀)).1 (σ (pairL k₀)) (σ (pairR k₀)) = _
    simp only [loopBracket, if_neg (by omega : ¬ d k₀ < -1), Submodule.coe_sum, Matrix.sum_apply, so10_bracket_val]
    exact Finset.sum_subset (Finset.range_mono (by omega : (d k₀ + 1).toNat + 1 ≤ 3)) (fun r _ hr => by
      simp only [Finset.mem_range, not_lt] at hr
      have hlt : d k₀ - (r : ℤ) < -1 := by omega
      rw [y.2.1 _ hlt]; simp)
  have heval_prod : ∀ (d : Fin 5 → ℤ) (σ : Equiv.Perm (Fin 10)) (k₀ : Fin 5),
      ∏ k ∈ Finset.univ.erase k₀, evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y =
      ∏ k ∈ Finset.univ.erase k₀, (y.1 (d k)).1 (σ (pairL k)) (σ (pairR k)) := by
    intro d σ k₀; apply Finset.prod_congr rfl; intro k _; exact evalCoord_Xvar _ _ _ _
  -- Rewrite and pull ∑ r ∈ range 3 to the outside
  have hrew : ∑ d ∈ degTuplesNeg3, ∑ σ : Equiv.Perm (Fin 10),
      (Equiv.Perm.sign σ : ℂ) * ∑ k₀ : Fin 5,
        lieDerivAt n0 z (Xvar (σ (pairL k₀)) (σ (pairR k₀)) (d k₀)) y *
          ∏ k ∈ Finset.univ.erase k₀, evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y =
      ∑ r ∈ Finset.range 3,
        ∑ d ∈ degTuplesNeg3, ∑ k₀ : Fin 5, ∑ σ : Equiv.Perm (Fin 10),
          (Equiv.Perm.sign σ : ℂ) *
          (((z r).1 * (y.1 (d k₀ - r)).1 - (y.1 (d k₀ - r)).1 * (z r).1) (σ (pairL k₀)) (σ (pairR k₀)) *
            ∏ k ∈ Finset.univ.erase k₀, (y.1 (d k)).1 (σ (pairL k)) (σ (pairR k))) := by
    rw [Finset.sum_comm (s := Finset.range 3)]
    apply Finset.sum_congr rfl; intro d hd
    simp_rw [hX d hd, heval_prod, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k₀; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hrew]
  apply Finset.sum_eq_zero; intro r hr
  simp only [Finset.mem_range] at hr
  let Dr : Finset (Fin 5 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 5 => ({-1, 0, 1} : Finset ℤ)).filter (fun d' => ∑ k : Fin 5, d' k = -3 - r)
  have hDr_perm : ∀ d' ∈ Dr, ∀ k j : Fin 5, d' ∘ Equiv.swap k j ∈ Dr := by
    intro d' hd' k j
    simp only [Dr, Finset.mem_filter, Fintype.mem_piFinset] at hd' ⊢
    refine ⟨fun i => hd'.1 (Equiv.swap k j i), ?_⟩
    rw [Fintype.sum_equiv (Equiv.swap k j) (d' ∘ Equiv.swap k j) d' (fun _ => rfl)]
    exact hd'.2
  -- Show the r-th sum equals the pfaffian_deriv_cancel sum over Dr (terms with d k₀ - r < -1 vanish!)
  have hbij : ∑ d ∈ degTuplesNeg3, ∑ k₀ : Fin 5, ∑ σ : Equiv.Perm (Fin 10),
        (Equiv.Perm.sign σ : ℂ) *
        (((z r).1 * (y.1 (d k₀ - r)).1 - (y.1 (d k₀ - r)).1 * (z r).1) (σ (pairL k₀)) (σ (pairR k₀)) *
          ∏ k ∈ Finset.univ.erase k₀, (y.1 (d k)).1 (σ (pairL k)) (σ (pairR k))) =
      ∑ d' ∈ Dr, ∑ k₀ : Fin 5, ∑ σ : Equiv.Perm (Fin 10),
        (Equiv.Perm.sign σ : ℂ) *
        (((z r).1 * (y.1 (d' k₀)).1 - (y.1 (d' k₀)).1 * (z r).1) (σ (pairL k₀)) (σ (pairR k₀)) *
          ∏ k ∈ Finset.univ.erase k₀, (y.1 (d' k)).1 (σ (pairL k)) (σ (pairR k))) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Dr)]
    apply Finset.sum_congr rfl; intro k₀ _
    -- Filter degTuplesNeg3 to d with d k₀ - r ≥ -1 (others vanish since y.1 (d k₀ - r) = 0)
    rw [← Finset.sum_subset (Finset.filter_subset (fun d : Fin 5 → ℤ => -1 ≤ d k₀ - r) degTuplesNeg3)
      (fun d _ hnot => by
        have hlt : d k₀ - (r : ℤ) < -1 := by
          simp only [Finset.mem_filter, not_and, not_le] at hnot
          by_contra hge; push Not at hge; exact absurd hge (not_le.mpr (hnot (by assumption)))
        apply Finset.sum_eq_zero; intro σ _; rw [y.2.1 _ hlt]; simp)]
    refine Finset.sum_bij (fun d _ => Function.update d k₀ (d k₀ - r)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, degTuplesNeg3, Fintype.mem_piFinset] at hd
      simp only [Dr, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self]
          have hmem := hd.1.1 k; simp at hmem ⊢; omega
        · simp only [Function.update_of_ne hk]; exact hd.1.1 k
      · rw [Finset.sum_update_of_mem (Finset.mem_univ k₀), Finset.sdiff_singleton_eq_erase]
        have hsum_eq := Finset.add_sum_erase Finset.univ d (Finset.mem_univ k₀)
        have hd_sum : ∑ k : Fin 5, d k = -3 := hd.1.2
        omega
    · intro d1 _ d2 _ h
      funext k
      by_cases hk : k = k₀
      · subst hk; have := congr_fun h k; simp only [Function.update_self] at this; omega
      · have := congr_fun h k; simpa [Function.update_of_ne hk] using this
    · intro d' hd'
      simp only [Dr, Finset.mem_filter, Fintype.mem_piFinset] at hd'
      refine ⟨Function.update d' k₀ (d' k₀ + r), ?_, ?_⟩
      · have hsum_rest : -4 ≤ ∑ k ∈ Finset.univ.erase k₀, d' k := by
          have : ∑ k ∈ Finset.univ.erase k₀, (-1 : ℤ) ≤ ∑ k ∈ Finset.univ.erase k₀, d' k :=
            Finset.sum_le_sum fun k _ => by have := hd'.1 k; simp at this; omega
          simpa using this
        have hsum_eq := Finset.add_sum_erase Finset.univ d' (Finset.mem_univ k₀)
        have hdk0_le : d' k₀ + r ≤ 1 := by omega
        have hdk0_ge : -1 ≤ d' k₀ := by have := hd'.1 k₀; simp at this; omega
        simp only [Finset.mem_filter, degTuplesNeg3, Fintype.mem_piFinset, Function.update_self]
        refine ⟨⟨fun k => ?_, ?_⟩, by omega⟩
        · by_cases hk : k = k₀
          · subst hk; simp only [Function.update_self]; simp; omega
          · simp only [Function.update_of_ne hk]; exact hd'.1 k
        · rw [Finset.sum_update_of_mem (Finset.mem_univ k₀), Finset.sdiff_singleton_eq_erase]
          have hd'_sum : ∑ k : Fin 5, d' k = -3 - r := hd'.2
          omega
      · funext k; by_cases hk : k = k₀
        · subst hk; simp
        · simp [Function.update_of_ne hk]
    · intro d _
      apply Finset.sum_congr rfl; intro σ _
      congr 2
      · simp
      · apply Finset.prod_congr rfl; intro k hk
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hbij]
  exact pfaffian_deriv_cancel (z r).1 (z r).2 (fun i => (y.1 i).1) (fun i => (y.1 i).2) Dr hDr_perm

/-- The Pfaffian invariant `p = Pf(-3)` as an element of `invariantSubringNeg n0`. -/
def invP : invariantSubringNeg n0 :=
  ⟨fun y => evalCoord n0 P_pf3 y,
    Algebra.subset_adjoin ⟨⟨P_pf3, fun _ => rfl, lieDerivAt_P_pf3⟩,
      ⟨-3, by omega, fun μ y y' hy' => by
        have heval_smul : ∀ (c : ℂ) (Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ) (x : spaceXO n0),
            evalCoord n0 (c • Q) x = c * evalCoord n0 Q x := fun c Q x => by
          rw [evalCoord, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
          rfl
        have heval_sum : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ)
            (x : spaceXO n0), evalCoord n0 (∑ a ∈ s, f a) x = ∑ a ∈ s, evalCoord n0 (f a) x :=
          fun s f x => by simp [evalCoord, map_sum]
        have heval_prod : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ)
            (x : spaceXO n0), evalCoord n0 (∏ a ∈ s, f a) x = ∏ a ∈ s, evalCoord n0 (f a) x :=
          fun s f x => by simp [evalCoord, map_prod]
        dsimp only
        unfold P_pf3
        rw [heval_smul, heval_smul]
        rw [← mul_assoc, mul_comm ((μ : ℂ) ^ (-3 : ℤ)), mul_assoc]
        congr 1
        rw [evalCoord, evalCoord, map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d hd
        rw [map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro σ _
        change evalCoord n0 ((Equiv.Perm.sign σ : ℂ) • ∏ k : Fin 5, Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y' =
          (μ : ℂ) ^ (-3 : ℤ) * evalCoord n0 ((Equiv.Perm.sign σ : ℂ) • ∏ k : Fin 5, Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y
        rw [heval_smul, heval_smul, evalCoord, evalCoord, map_prod, map_prod]
        change (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 5, evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y' =
          (μ : ℂ) ^ (-3 : ℤ) * ((Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 5, evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y)
        have hprod : ∏ k : Fin 5, evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y' =
            ((μ : ℂ) ^ (-3 : ℤ)) * ∏ k : Fin 5, evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y := by
          have hterm : ∀ k : Fin 5,
              evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y' =
              ((μ : ℂ) ^ (d k)) * evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y := by
            intro k
            rw [evalCoord_Xvar, evalCoord_Xvar, hy' (d k)]
            simp [Matrix.smul_apply, smul_eq_mul]
          simp_rw [hterm, Finset.prod_mul_distrib]
          congr 1
          have hsum : ∑ k : Fin 5, d k = -3 := (Finset.mem_filter.mp hd).2
          rw [← hsum]
          clear hsum hd
          induction (Finset.univ : Finset (Fin 5)) using Finset.induction with
          | empty => simp
          | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, zpow_add₀ μ.ne_zero, ih]
        rw [hprod]; ring⟩⟩⟩

/-! ### Section 6: Exact formulas at `n0` and the algebraic relation on `spaceXO n0` -/

lemma Gmat_det : Gmat.det = 1 := by
  -- Gmat is a signed permutation matrix: compute det via block structure or explicit Fin 10!
  -- Actually Gmat = Umatᵀ * Umat and Umat.det = 1!
  rw [← Umat_transpose_mul, Matrix.det_mul, Matrix.det_transpose, Umat_det, mul_one]

lemma n0_eq_UG : n0.1 = (Umat * Gmat) * (Gmat * n0G) * (Gmat * Umatᵀ) := by
  change Umat * n0G * (Gmat * Umatᵀ) = _
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Gmat Gmat, Gmat_sq, Matrix.one_mul]

/-- The skew-symmetric matrix `A(x) = Umatᵀ * x * Umat` in the `G`-basis. -/
def toA (x : so10) : Matrix (Fin 10) (Fin 10) ℂ := Umatᵀ * x.1 * Umat

lemma toA_skew (x : so10) : (toA x)ᵀ = -toA x := by
  simp only [toA, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [x.2, Matrix.neg_mul, Matrix.mul_neg]

lemma toA_entry_skew (x : so10) (r s : Fin 10) : toA x s r = -toA x r s := by
  have := congr_fun (congr_fun (toA_skew x) r) s
  simpa [Matrix.transpose_apply] using this

lemma toA_diag (x : so10) (r : Fin 10) : toA x r r = 0 := by
  have := toA_entry_skew x r r; linear_combination this / 2

lemma x_eq_UG_toA (x : so10) : x.1 = (Umat * Gmat) * toA x * (Gmat * Umatᵀ) := by
  simp only [toA, Matrix.mul_assoc]
  have h1 : Umat * Gmat * Umatᵀ = 1 := by simpa [Matrix.mul_assoc] using Umat_mul_inv
  calc x.1 = 1 * x.1 * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (Umat * Gmat * Umatᵀ) * x.1 * (Umat * (Gmat * Umatᵀ)) := by rw [h1, Umat_mul_inv]
    _ = Umat * (Gmat * (Umatᵀ * (x.1 * (Umat * (Gmat * Umatᵀ))))) := by simp only [Matrix.mul_assoc]

lemma x_eq_U_G_toA (x : so10) : x.1 = Umat * (Gmat * toA x) * (Gmat * Umatᵀ) := by
  simpa only [Matrix.mul_assoc] using x_eq_UG_toA x

lemma trace_conj_U (M : Matrix (Fin 10) (Fin 10) ℂ) :
    (Umat * M * (Gmat * Umatᵀ)).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc Gmat, Umat_transpose_mul, Gmat_sq, Matrix.one_mul]

lemma conj_U_mul (M₁ M₂ : Matrix (Fin 10) (Fin 10) ℂ) :
    (Umat * M₁ * (Gmat * Umatᵀ)) * (Umat * M₂ * (Gmat * Umatᵀ)) =
      Umat * (M₁ * M₂) * (Gmat * Umatᵀ) := by
  have h1 : Gmat * Umatᵀ * Umat = 1 := by rw [Matrix.mul_assoc, Umat_transpose_mul, Gmat_sq]
  calc (Umat * M₁ * (Gmat * Umatᵀ)) * (Umat * M₂ * (Gmat * Umatᵀ))
      = Umat * M₁ * (Gmat * Umatᵀ * Umat) * M₂ * (Gmat * Umatᵀ) := by simp only [Matrix.mul_assoc]
    _ = Umat * (M₁ * M₂) * (Gmat * Umatᵀ) := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Exact formula for `invA` at any `y : spaceXO n0` with `y.1 (-1) = n0`. -/
lemma invA_at_n0 (y : spaceXO n0) (hy : y.1 (-1) = n0) :
    invA.1 y = 4 * (toA (y.1 0) 0 1 + toA (y.1 0) 3 4 + toA (y.1 0) 6 8) := by
  have htr : invA.1 y = (evalMat (matPowPoly 2 (-1)) y).trace := by
    simp [invA, trInv, Matrix.trace, Matrix.diag, evalMat, evalCoord, map_sum]
  rw [htr, evalMat_matPowPoly_succ]
  have hIcc : Finset.Icc (-1 : ℤ) (-1 + (1 : ℕ)) = {-1, 0} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h10 : evalMat (matPowPoly 1 0) y = (y.1 0).1 := by
    rw [evalMat_matPowPoly_succ]
    have hI : Finset.Icc (-1 : ℤ) (0 + (0 : ℕ)) = {-1, 0} := by decide
    rw [hI, Finset.sum_pair (by decide)]
    have hm00 : evalMat (matPowPoly 0 0) y = 1 := by
      ext r s; simp only [evalMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp [evalCoord]
    have hm01 : evalMat (matPowPoly 0 1) y = 0 := by
      ext r s; simp [evalMat, matPowPoly, evalCoord]
    simp [hm00, hm01]
  have h1m1 : evalMat (matPowPoly 1 (-1)) y = n0.1 := by
    rw [evalMat_matPowPoly_succ]
    have hI : Finset.Icc (-1 : ℤ) (-1 + (0 : ℕ)) = {-1} := by decide
    rw [hI, Finset.sum_singleton]
    have hm00 : evalMat (matPowPoly 0 0) y = 1 := by
      ext r s; simp only [evalMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp [evalCoord]
    simp [hm00, hy]
  rw [show (-1 : ℤ) - -1 = 0 by omega, show (-1 : ℤ) - 0 = -1 by omega, h10, h1m1, hy]
  rw [Matrix.trace_add, Matrix.trace_mul_comm (y.1 0).1 n0.1, ← two_mul]
  set A := toA (y.1 0)
  have hn0 : n0.1 = Umat * n0G * (Gmat * Umatᵀ) := rfl
  rw [hn0, x_eq_U_G_toA (y.1 0), conj_U_mul, trace_conj_U]
  have hNG : n0G * Gmat = toCMat (zMatMul n0GZ GmatZ) := toCMat_mul n0GZ GmatZ
  rw [← Matrix.mul_assoc, hNG]
  have hNG_eq : toCMat (zMatMul n0GZ GmatZ) = Matrix.of fun i j =>
      match i.1, j.1 with
      | 0, 1 | 3, 4 | 6, 8 => (-1 : ℂ)
      | 1, 0 | 4, 3 | 8, 6 => (1 : ℂ)
      | _, _ => 0 := by
    have hdec : ∀ i j : Fin 10, zMatMul n0GZ GmatZ i j =
        match i.1, j.1 with
        | 0, 1 | 3, 4 | 6, 8 => (-1, 0)
        | 1, 0 | 4, 3 | 8, 6 => (1, 0)
        | _, _ => (0, 0) := by decide
    ext i j; simp only [toCMat, Matrix.of_apply, hdec i j]
    fin_cases i <;> fin_cases j <;> simp [toC]
  rw [hNG_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, sum_fin10]
  have h10' := toA_entry_skew (y.1 0) 0 1
  have h43' := toA_entry_skew (y.1 0) 3 4
  have h86' := toA_entry_skew (y.1 0) 6 8
  dsimp only [A] at h10' h43' h86' ⊢
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [h10', h43', h86']; ring

lemma n0G_mul_Gmat_eq : n0G * Gmat = Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 6 ∧ j = 8) then (-1 : ℂ)
    else if (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 3) ∨ (i = 8 ∧ j = 6) then (1 : ℂ)
    else 0 := by
  rw [n0G, Gmat, toCMat_mul]
  have hdec : ∀ i j : Fin 10, zMatMul n0GZ GmatZ i j =
      if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 6 ∧ j = 8) then (-1, 0)
      else if (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 3) ∨ (i = 8 ∧ j = 6) then (1, 0)
      else (0, 0) := by decide
  ext i j; simp only [toCMat, Matrix.of_apply, hdec i j]
  split_ifs <;> simp [toC]

lemma n0G_sq_mul_Gmat_eq : n0G * n0G * Gmat = Matrix.of fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (1 : ℂ) else 0 := by
  have hN2 : n0G * n0G = toCMat N2Z := by rw [n0G, toCMat_mul]; apply zMat_decide_eq; decide
  rw [hN2, Gmat, toCMat_mul]
  have hdec : ∀ i j : Fin 10, zMatMul N2Z GmatZ i j =
      if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (1, 0) else (0, 0) := by decide
  ext i j; simp only [toCMat, Matrix.of_apply, hdec i j]
  split_ifs <;> simp [toC]

/-- Helper: trace of `n0^2 * x * n0^2 * x` in terms of `toA x`. -/
lemma trace_n2_x_n2_x (x : so10) :
    (n0.1 * n0.1 * x.1 * (n0.1 * n0.1) * x.1).trace = -2 * (toA x 0 3) ^ 2 := by
  set A := toA x
  have hn0 : n0.1 = Umat * n0G * (Gmat * Umatᵀ) := rfl
  rw [hn0, x_eq_U_G_toA x, conj_U_mul, conj_U_mul, conj_U_mul, conj_U_mul, trace_conj_U]
  have hrw : n0G * n0G * (Gmat * A) * (n0G * n0G) * (Gmat * A) =
      (n0G * n0G * Gmat) * A * ((n0G * n0G * Gmat) * A) := by simp only [Matrix.mul_assoc]
  rw [hrw, n0G_sq_mul_Gmat_eq]
  have hM : ∀ r s : Fin 10,
      ((Matrix.of fun i j : Fin 10 => if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (1 : ℂ) else 0) * A) r s =
      if r = 0 then A 0 s else if r = 3 then A 3 s else 0 := by
    intro r s; rw [Matrix.mul_apply, sum_fin10]
    fin_cases r <;> simp [Matrix.of_apply]
  simp only [Matrix.trace, Matrix.diag_apply, sum_fin10]
  simp only [Matrix.mul_apply, sum_fin10, hM, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
  have h00 := toA_diag x 0
  have h33 := toA_diag x 3
  have h30 := toA_entry_skew x 0 3
  dsimp only [A] at h00 h33 h30 ⊢
  rw [h00, h33, h30]; ring

/-- Helper: trace of `n0^2 * x * n0^2 * x * n0 * x` in terms of `toA x`. -/
lemma trace_n2_x_n2_x_n_x (x : so10) :
    (n0.1 * n0.1 * x.1 * (n0.1 * n0.1) * x.1 * n0.1 * x.1).trace =
      -2 * toA x 0 3 * (toA x 0 1 * toA x 0 3 + toA x 0 3 * toA x 3 4 +
        toA x 0 6 * toA x 3 8 - toA x 0 8 * toA x 3 6) := by
  set A := toA x
  have hn0 : n0.1 = Umat * n0G * (Gmat * Umatᵀ) := rfl
  rw [hn0, x_eq_U_G_toA x, conj_U_mul, conj_U_mul, conj_U_mul, conj_U_mul, conj_U_mul,
    conj_U_mul, trace_conj_U]
  have hrw : n0G * n0G * (Gmat * A) * (n0G * n0G) * (Gmat * A) * n0G * (Gmat * A) =
      ((n0G * n0G * Gmat) * A) * ((n0G * n0G * Gmat) * A) * ((n0G * Gmat) * A) := by
    simp only [Matrix.mul_assoc]
  rw [hrw, n0G_sq_mul_Gmat_eq, n0G_mul_Gmat_eq]
  set P1 : Matrix (Fin 10) (Fin 10) ℂ :=
    (Matrix.of fun i j : Fin 10 => if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (1 : ℂ) else 0) * A
  set P2 : Matrix (Fin 10) (Fin 10) ℂ :=
    (Matrix.of fun i j : Fin 10 =>
      if (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4) ∨ (i = 6 ∧ j = 8) then (-1 : ℂ)
      else if (i = 1 ∧ j = 0) ∨ (i = 4 ∧ j = 3) ∨ (i = 8 ∧ j = 6) then (1 : ℂ) else 0) * A
  have hP1 : ∀ r s : Fin 10, P1 r s = if r = 0 then A 0 s else if r = 3 then A 3 s else 0 := by
    intro r s; dsimp only [P1]; rw [Matrix.mul_apply, sum_fin10]
    fin_cases r <;> simp [Matrix.of_apply]
  have hP2 : ∀ r s : Fin 10, P2 r s =
      if r = 0 then -A 1 s else if r = 1 then A 0 s else if r = 3 then -A 4 s
      else if r = 4 then A 3 s else if r = 6 then -A 8 s else if r = 8 then A 6 s else 0 := by
    intro r s; dsimp only [P2]; rw [Matrix.mul_apply, sum_fin10]
    fin_cases r <;> simp [Matrix.of_apply]
  have hP1P1 : ∀ r s : Fin 10, (P1 * P1) r s =
      if r = 0 then A 0 3 * A 3 s else if r = 3 then A 3 0 * A 0 s else 0 := by
    intro r s; rw [Matrix.mul_apply, sum_fin10]
    have h00 : A 0 0 = 0 := toA_diag x 0
    have h33 : A 3 3 = 0 := toA_diag x 3
    fin_cases r <;> simp [hP1, h00, h33]
  simp only [Matrix.trace, Matrix.diag_apply, sum_fin10]
  simp only [Matrix.mul_apply, sum_fin10, hP1P1, hP2, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero,
    add_zero, zero_add]
  have h00 := toA_diag x 0; have h33 := toA_diag x 3
  have h10 := toA_entry_skew x 0 1; have h30 := toA_entry_skew x 0 3
  have h43 := toA_entry_skew x 3 4; have h60 := toA_entry_skew x 0 6
  have h80 := toA_entry_skew x 0 8; have h63 := toA_entry_skew x 3 6
  have h83 := toA_entry_skew x 3 8
  dsimp only [A] at h00 h33 h10 h30 h43 h60 h80 h63 h83 ⊢
  rw [h00, h33, h10, h30, h43, h60, h80, h63, h83]; ring

/-- Reduction of `invB` at `y.1 (-1) = n0` using `n0^3 = 0`. -/
lemma invB_at_n0 (y : spaceXO n0) (hy : y.1 (-1) = n0) :
    invB.1 y = -6 * (toA (y.1 0) 0 3) ^ 2 := by
  set n := n0.1
  set x := (y.1 0).1
  have hn3 : n * n * n = 0 := n0_cube
  have hn3' : n * (n * n) = 0 := by rw [← Matrix.mul_assoc, hn3]
  have htr : invB.1 y = (evalMat (matPowPoly 6 (-4)) y).trace := by
    simp [invB, trInv, Matrix.trace, Matrix.diag, evalMat, evalCoord, map_sum]
  have hm00 : evalMat (matPowPoly 0 0) y = 1 := by
    ext r s; simp only [evalMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp [evalCoord]
  have hm_lt : ∀ (m : ℕ) (d : ℤ), d < -(m : ℤ) → evalMat (matPowPoly m d) y = 0 := fun m d hd => by
    rw [matPowPoly_eq_zero_of_lt m d hd]; ext r s; simp [evalMat, evalCoord]
  have hm1m1 : evalMat (matPowPoly 1 (-1)) y = n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-1 + (0 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-1 : ℤ) - -1 = 0 by omega, hm00, Matrix.one_mul, hy]
  have hm2m2 : evalMat (matPowPoly 2 (-2)) y = n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-2 + (1 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-2 : ℤ) - -1 = -1 by omega, hm1m1, hy]
  have hm3m3 : evalMat (matPowPoly 3 (-3)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (2 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-3 : ℤ) - -1 = -2 by omega, hm2m2, hy, hn3]
  have hm4m4 : evalMat (matPowPoly 4 (-4)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (3 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-4 : ℤ) - -1 = -3 by omega, hm3m3, Matrix.zero_mul]
  have hm5m5 : evalMat (matPowPoly 5 (-5)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-5 + (4 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-5 : ℤ) - -1 = -4 by omega, hm4m4, Matrix.zero_mul]
  have hm10 : evalMat (matPowPoly 1 0) y = x := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (0 + (0 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide)]
    have hm01 : evalMat (matPowPoly 0 1) y = 0 := by ext r s; simp [evalMat, matPowPoly, evalCoord]
    simp [hm00, hm01, x]
  have hm2m1 : evalMat (matPowPoly 2 (-1)) y = n * x + x * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-1 + (1 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-1 : ℤ) - -1 = 0 by omega, show (-1 : ℤ) - 0 = -1 by omega,
      hm10, hm1m1, hy, add_comm]
  have hm3m2 : evalMat (matPowPoly 3 (-2)) y = n * n * x + n * x * n + x * n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-2 + (2 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-2 : ℤ) - -1 = -1 by omega, show (-2 : ℤ) - 0 = -2 by omega,
      hm2m1, hm2m2, hy, add_mul]; abel
  have hm4m3 : evalMat (matPowPoly 4 (-3)) y = n * n * x * n + n * x * n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (3 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-3 : ℤ) - -1 = -2 by omega, show (-3 : ℤ) - 0 = -3 by omega,
      hm3m2, hm3m3, hy, Matrix.zero_mul, add_zero, add_mul, add_mul]
    have h0 : x * n * n * n = 0 := by rw [Matrix.mul_assoc x, Matrix.mul_assoc x, hn3, Matrix.mul_zero]
    rw [h0, add_zero]
  have hm5m4 : evalMat (matPowPoly 5 (-4)) y = n * n * x * n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (4 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-4 : ℤ) - -1 = -3 by omega, show (-4 : ℤ) - 0 = -4 by omega,
      hm4m3, hm4m4, hy, Matrix.zero_mul, add_zero, add_mul]
    have h0 : n * x * n * n * n = 0 := by
      calc n * x * n * n * n = n * x * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    rw [h0, add_zero]
  have hm4m2_n2 : evalMat (matPowPoly 4 (-2)) y * (n * n) = (n * n * x + n * x * n + x * n * n) * x * (n * n) := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-2 + (3 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-2 : ℤ) - -1 = -1 by omega, show (-2 : ℤ) - 0 = -2 by omega, show (-2 : ℤ) - 1 = -3 by omega]
    rw [hm3m3, hm3m2, hy, Matrix.zero_mul, add_zero, add_mul]
    have h0 : evalMat (matPowPoly 3 (-1)) y * n * (n * n) = 0 := by
      rw [Matrix.mul_assoc, hn3', Matrix.mul_zero]
    rw [h0, zero_add]
  have hm5m3_n : evalMat (matPowPoly 5 (-3)) y * n =
      (n * n * x + n * x * n + x * n * n) * x * (n * n) + (n * n * x * n + n * x * n * n) * x * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (4 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-3 : ℤ) - -1 = -2 by omega, show (-3 : ℤ) - 0 = -3 by omega, show (-3 : ℤ) - 1 = -4 by omega]
    rw [hm4m4, hm4m3, hy, Matrix.zero_mul, add_zero, add_mul, Matrix.mul_assoc _ n n, hm4m2_n2]
  rw [htr, evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (5 : ℕ)) = {-1, 0, 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [show (-4 : ℤ) - -1 = -3 by omega, show (-4 : ℤ) - 0 = -4 by omega, show (-4 : ℤ) - 1 = -5 by omega]
  rw [hm5m5, hm5m4, hy, Matrix.zero_mul, add_zero, hm5m3_n]
  simp only [add_mul, mul_add, Matrix.trace_add]
  have hkill : ∀ M : Matrix (Fin 10) (Fin 10) ℂ, (n * n * n * M).trace = 0 := fun M => by
    rw [hn3, Matrix.zero_mul, Matrix.trace_zero]
  have ht1 : (n * n * x * x * (n * n)).trace = 0 := by
    calc (n * n * x * x * (n * n)).trace = (n * n * (n * n * x * x)).trace := by rw [Matrix.trace_mul_comm]
      _ = (n * n * n * (n * x * x)).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := hkill _
  have ht2 : (n * x * n * x * (n * n)).trace = 0 := by
    calc (n * x * n * x * (n * n)).trace = (n * n * (n * x * n * x)).trace := by rw [Matrix.trace_mul_comm]
      _ = (n * n * n * (x * n * x)).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := hkill _
  have ht3 : (x * n * n * x * (n * n)).trace = (n * n * x * (n * n) * x).trace := by
    calc (x * n * n * x * (n * n)).trace = (n * n * (x * n * n * x)).trace := by rw [Matrix.trace_mul_comm]
      _ = (n * n * x * (n * n) * x).trace := by simp only [Matrix.mul_assoc]
  have ht4 : (n * n * x * n * x * n).trace = 0 := by
    calc (n * n * x * n * x * n).trace = (n * (n * n * x * n * x)).trace := by rw [Matrix.trace_mul_comm]
      _ = (n * n * n * (x * n * x)).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := hkill _
  have ht5 : (n * x * n * n * x * n).trace = (n * n * x * (n * n) * x).trace := by
    calc (n * x * n * n * x * n).trace = (n * (n * x * n * n * x)).trace := by rw [Matrix.trace_mul_comm]
      _ = (n * n * x * (n * n) * x).trace := by simp only [Matrix.mul_assoc]
  have ht6 : (n * n * x * n * n * x).trace = (n * n * x * (n * n) * x).trace := by
    simp only [Matrix.mul_assoc]
  rw [ht1, ht2, ht3, ht4, ht5, ht6, trace_n2_x_n2_x (y.1 0)]
  ring

/-- Reduction of `invC` at `y.1 (-1) = n0` using `n0^3 = 0`. -/
lemma invC_at_n0 (y : spaceXO n0) (hy : y.1 (-1) = n0) :
    invC.1 y = -16 * toA (y.1 0) 0 3 *
      (toA (y.1 0) 0 1 * toA (y.1 0) 0 3 + toA (y.1 0) 0 3 * toA (y.1 0) 3 4 +
       toA (y.1 0) 0 6 * toA (y.1 0) 3 8 - toA (y.1 0) 0 8 * toA (y.1 0) 3 6) := by
  set n := n0.1
  set x := (y.1 0).1
  have hn3 : n * n * n = 0 := n0_cube
  have hn3' : n * (n * n) = 0 := by rw [← Matrix.mul_assoc, hn3]
  have htr : invC.1 y = (evalMat (matPowPoly 8 (-5)) y).trace := by
    simp [invC, trInv, Matrix.trace, Matrix.diag, evalMat, evalCoord, map_sum]
  have hm00 : evalMat (matPowPoly 0 0) y = 1 := by
    ext r s; simp only [evalMat, matPowPoly, ↓reduceIte, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp [evalCoord]
  have hm1m1 : evalMat (matPowPoly 1 (-1)) y = n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-1 + (0 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-1 : ℤ) - -1 = 0 by omega, hm00, Matrix.one_mul, hy]
  have hm2m2 : evalMat (matPowPoly 2 (-2)) y = n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-2 + (1 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-2 : ℤ) - -1 = -1 by omega, hm1m1, hy]
  have hm3m3 : evalMat (matPowPoly 3 (-3)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (2 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-3 : ℤ) - -1 = -2 by omega, hm2m2, hy, hn3]
  have hm4m4 : evalMat (matPowPoly 4 (-4)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (3 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-4 : ℤ) - -1 = -3 by omega, hm3m3, Matrix.zero_mul]
  have hm5m5 : evalMat (matPowPoly 5 (-5)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-5 + (4 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-5 : ℤ) - -1 = -4 by omega, hm4m4, Matrix.zero_mul]
  have hm6m6 : evalMat (matPowPoly 6 (-6)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-6 + (5 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-6 : ℤ) - -1 = -5 by omega, hm5m5, Matrix.zero_mul]
  have hm7m7 : evalMat (matPowPoly 7 (-7)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-7 + (6 : ℕ)) = {-1} by decide,
      Finset.sum_singleton, show (-7 : ℤ) - -1 = -6 by omega, hm6m6, Matrix.zero_mul]
  have hm10 : evalMat (matPowPoly 1 0) y = x := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (0 + (0 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide)]
    have hm01 : evalMat (matPowPoly 0 1) y = 0 := by ext r s; simp [evalMat, matPowPoly, evalCoord]
    simp [hm00, hm01, x]
  have hm2m1 : evalMat (matPowPoly 2 (-1)) y = n * x + x * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-1 + (1 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-1 : ℤ) - -1 = 0 by omega, show (-1 : ℤ) - 0 = -1 by omega,
      hm10, hm1m1, hy, add_comm]
  have hm3m2 : evalMat (matPowPoly 3 (-2)) y = n * n * x + n * x * n + x * n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-2 + (2 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-2 : ℤ) - -1 = -1 by omega, show (-2 : ℤ) - 0 = -2 by omega,
      hm2m1, hm2m2, hy, add_mul]; abel
  have hm4m3 : evalMat (matPowPoly 4 (-3)) y = n * n * x * n + n * x * n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (3 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-3 : ℤ) - -1 = -2 by omega, show (-3 : ℤ) - 0 = -3 by omega,
      hm3m2, hm3m3, hy, Matrix.zero_mul, add_zero, add_mul, add_mul]
    have h0 : x * n * n * n = 0 := by rw [Matrix.mul_assoc x, Matrix.mul_assoc x, hn3, Matrix.mul_zero]
    rw [h0, add_zero]
  have hm5m4 : evalMat (matPowPoly 5 (-4)) y = n * n * x * n * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (4 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-4 : ℤ) - -1 = -3 by omega, show (-4 : ℤ) - 0 = -4 by omega,
      hm4m3, hm4m4, hy, Matrix.zero_mul, add_zero, add_mul]
    have h0 : n * x * n * n * n = 0 := by
      calc n * x * n * n * n = n * x * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    rw [h0, add_zero]
  have hm6m5 : evalMat (matPowPoly 6 (-5)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-5 + (5 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-5 : ℤ) - -1 = -4 by omega, show (-5 : ℤ) - 0 = -5 by omega,
      hm5m4, hm5m5, hy, Matrix.zero_mul, add_zero]
    calc n * n * x * n * n * n = n * n * x * (n * n * n) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hn3, Matrix.mul_zero]
  have hm7m6 : evalMat (matPowPoly 7 (-6)) y = 0 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-6 + (6 : ℕ)) = {-1, 0} by decide,
      Finset.sum_pair (by decide), show (-6 : ℤ) - -1 = -5 by omega, show (-6 : ℤ) - 0 = -6 by omega,
      hm6m5, hm6m6, hy, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hm3m1 : evalMat (matPowPoly 3 (-1)) y =
      evalMat (matPowPoly 2 0) y * n + (n * x + x * n) * x + n * n * (y.1 1).1 := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-1 + (2 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-1 : ℤ) - -1 = 0 by omega, show (-1 : ℤ) - 0 = -1 by omega, show (-1 : ℤ) - 1 = -2 by omega]
    rw [hm2m1, hm2m2, hy]; abel
  have hm4m2 : evalMat (matPowPoly 4 (-2)) y =
      evalMat (matPowPoly 3 (-1)) y * n + (n * n * x + n * x * n + x * n * n) * x := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-2 + (3 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-2 : ℤ) - -1 = -1 by omega, show (-2 : ℤ) - 0 = -2 by omega, show (-2 : ℤ) - 1 = -3 by omega]
    rw [hm3m3, hm3m2, hy, Matrix.zero_mul, add_zero]
  have hm5m3 : evalMat (matPowPoly 5 (-3)) y =
      evalMat (matPowPoly 4 (-2)) y * n + (n * n * x * n + n * x * n * n) * x := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (4 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-3 : ℤ) - -1 = -2 by omega, show (-3 : ℤ) - 0 = -3 by omega, show (-3 : ℤ) - 1 = -4 by omega]
    rw [hm4m4, hm4m3, hy, Matrix.zero_mul, add_zero]
  have hm6m4 : evalMat (matPowPoly 6 (-4)) y =
      evalMat (matPowPoly 5 (-3)) y * n + n * n * x * n * n * x := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (5 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-4 : ℤ) - -1 = -3 by omega, show (-4 : ℤ) - 0 = -4 by omega, show (-4 : ℤ) - 1 = -5 by omega]
    rw [hm5m5, hm5m4, hy, Matrix.zero_mul, add_zero]
  have hm6m3_n2 : evalMat (matPowPoly 6 (-3)) y * (n * n) =
      evalMat (matPowPoly 5 (-3)) y * x * (n * n) + n * n * x * n * n * (y.1 1).1 * (n * n) := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-3 + (5 : ℕ)) = {-1, 0, 1, 2} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-3 : ℤ) - -1 = -2 by omega, show (-3 : ℤ) - 0 = -3 by omega,
        show (-3 : ℤ) - 1 = -4 by omega, show (-3 : ℤ) - 2 = -5 by omega]
    rw [hm5m5, hm5m4, hy, Matrix.zero_mul, add_zero, add_mul, add_mul]
    have h0 : evalMat (matPowPoly 5 (-2)) y * n * (n * n) = 0 := by
      rw [Matrix.mul_assoc, hn3', Matrix.mul_zero]
    rw [h0, zero_add]
  have hm7m5 : evalMat (matPowPoly 7 (-5)) y = evalMat (matPowPoly 6 (-4)) y * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-5 + (6 : ℕ)) = {-1, 0, 1} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-5 : ℤ) - -1 = -4 by omega, show (-5 : ℤ) - 0 = -5 by omega, show (-5 : ℤ) - 1 = -6 by omega]
    rw [hm6m5, hm6m6, hy, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
  have hm7m4_n : evalMat (matPowPoly 7 (-4)) y * n =
      evalMat (matPowPoly 6 (-3)) y * (n * n) + evalMat (matPowPoly 6 (-4)) y * x * n := by
    rw [evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-4 + (6 : ℕ)) = {-1, 0, 1, 2} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [show (-4 : ℤ) - -1 = -3 by omega, show (-4 : ℤ) - 0 = -4 by omega,
        show (-4 : ℤ) - 1 = -5 by omega, show (-4 : ℤ) - 2 = -6 by omega]
    rw [hm6m5, hm6m6, hy, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero, add_mul, Matrix.mul_assoc _ n n]
  rw [htr, evalMat_matPowPoly_succ, show Finset.Icc (-1 : ℤ) (-5 + (7 : ℕ)) = {-1, 0, 1, 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [show (-5 : ℤ) - -1 = -4 by omega, show (-5 : ℤ) - 0 = -5 by omega,
      show (-5 : ℤ) - 1 = -6 by omega, show (-5 : ℤ) - 2 = -7 by omega]
  rw [hm7m6, hm7m7, hy, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero]
  rw [hm7m4_n, hm6m3_n2, hm7m5, hm6m4, hm5m3, hm4m2, hm3m1]
  -- Expand into a sum of traces of monomials and kill every term with n^3!
  set T := (n * n * x * (n * n) * x * n * x).trace
  have hkillL : ∀ M : Matrix (Fin 10) (Fin 10) ℂ, (n * n * n * M).trace = 0 := fun M => by
    rw [hn3, Matrix.zero_mul, Matrix.trace_zero]
  have hkillM : ∀ A B : Matrix (Fin 10) (Fin 10) ℂ, (A * n * n * n * B).trace = 0 := fun A B => by
    have : A * n * n * n * B = A * (n * n * n) * B := by simp only [Matrix.mul_assoc]
    rw [this, hn3, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hkillR : ∀ A : Matrix (Fin 10) (Fin 10) ℂ, (A * n * n * n).trace = 0 := fun A => by
    have : A * n * n * n = A * (n * n * n) := by simp only [Matrix.mul_assoc]
    rw [this, hn3, Matrix.mul_zero, Matrix.trace_zero]
  -- Simplify products with n^3 = 0 before taking trace
  have hM4n2 : (evalMat (matPowPoly 2 0) y * n + (n * x + x * n) * x + n * n * (y.1 1).1) * n * n =
      (n * x + x * n) * x * n * n + n * n * (y.1 1).1 * n * n := by
    simp only [add_mul]
    have h0 : evalMat (matPowPoly 2 0) y * n * n * n = 0 := by
      calc _ = evalMat (matPowPoly 2 0) y * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    rw [h0, zero_add]
  have hM5n' : (((evalMat (matPowPoly 2 0) y * n + (n * x + x * n) * x + n * n * (y.1 1).1) * n +
      (n * n * x + n * x * n + x * n * n) * x) * n + (n * n * x * n + n * x * n * n) * x) * n =
      (n * n * x + n * x * n + x * n * n) * x * n * n +
      (n * n * x * n + n * x * n * n) * x * n := by
    simp only [add_mul]
    have h0 : evalMat (matPowPoly 2 0) y * n * n * n = 0 := by
      calc _ = evalMat (matPowPoly 2 0) y * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    have h1a : n * x * x * n * n * n = 0 := by
      calc _ = n * x * x * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    have h1b : x * n * x * n * n * n = 0 := by
      calc _ = x * n * x * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    have h2 : n * n * (y.1 1).1 * n * n * n = 0 := by
      calc _ = n * n * (y.1 1).1 * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    rw [h0, Matrix.zero_mul, zero_add, h1a, zero_add, h1b, zero_add, h2, zero_add]
  rw [hM5n']
  -- Now simplify the remaining (evalMat 2 0 * n + ...) * n * n in the first big term
  have hM4_first : (((evalMat (matPowPoly 2 0) y * n + (n * x + x * n) * x + n * n * (y.1 1).1) * n +
      (n * n * x + n * x * n + x * n * n) * x) * n + (n * n * x * n + n * x * n * n) * x) * x * (n * n) =
      (n * x + x * n) * x * n * n * x * (n * n) + n * n * (y.1 1).1 * n * n * x * (n * n) +
      (n * n * x + n * x * n + x * n * n) * x * n * x * (n * n) +
      (n * n * x * n + n * x * n * n) * x * x * (n * n) := by
    have h0 : evalMat (matPowPoly 2 0) y * n * n * n = 0 := by
      calc _ = evalMat (matPowPoly 2 0) y * (n * n * n) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hn3, Matrix.mul_zero]
    simp only [add_mul]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul, zero_add]
  rw [hM4_first]
  -- Expand all add_mul / mul_add and trace_add!
  simp only [add_mul, mul_add, Matrix.trace_add]
  -- Each trace term is either 0 (by n^3 = 0 cyclically) or equals T!
  have hT_eq : ∀ A B : Matrix (Fin 10) (Fin 10) ℂ, (A * B).trace = (B * A).trace := Matrix.trace_mul_comm
  have z1 : (n * x * x * n * n * x * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (x * x * n * n * x)
  have z2 : (n * n * (y.1 1).1 * n * n * x * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (n * (y.1 1).1 * n * n * x)
  have z3 : (n * n * x * x * n * x * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (n * x * x * n * x)
  have z4 : (n * x * n * x * n * x * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (x * n * x * n * x)
  have z5 : (n * n * x * n * x * x * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (n * x * n * x * x)
  have z6 : (n * x * n * n * x * x * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (x * n * n * x * x)
  have z7 : (n * n * x * n * n * (y.1 1).1 * (n * n)).trace = 0 := by
    rw [hT_eq _ (n * n)]; simpa [Matrix.mul_assoc] using hkillL (n * x * n * n * (y.1 1).1)
  have z8 : (n * n * x * x * n * n * x * n).trace = 0 := by
    rw [hT_eq _ n]; simpa [Matrix.mul_assoc] using hkillL (x * x * n * n * x)
  have z9 : (n * n * x * n * x * n * x * n).trace = 0 := by
    rw [hT_eq _ n]; simpa [Matrix.mul_assoc] using hkillL (x * n * x * n * x)
  have z10 : (n * n * x * n * n * x * x * n).trace = 0 := by
    rw [hT_eq _ n]; simpa [Matrix.mul_assoc] using hkillL (x * n * n * x * x)
  have z11 : (n * n * x * x * n * n * n * x).trace = 0 := hkillM (n * n * x * x) x
  have z12 : (n * x * n * x * n * n * n * x).trace = 0 := hkillM (n * x * n * x) x
  have z13 : (x * n * n * x * n * n * n * x).trace = 0 := hkillM (x * n * n * x) x
  have t1 : (x * n * x * n * n * x * (n * n)).trace = T := by
    calc (x * n * x * n * n * x * (n * n)).trace = (n * n * (x * n * x * n * n * x)).trace := hT_eq _ _
      _ = (n * n * x * n * x * n * n * x).trace := by simp only [Matrix.mul_assoc]
      _ = (n * n * x * (n * n) * x * n * x).trace := by
        -- Cyclic shift by 3: (n*n*x*n*x) * (n*n*x) -> (n*n*x) * (n*n*x*n*x)
        calc (n * n * x * n * x * n * n * x).trace
            = ((n * n * x * n * x) * (n * n * x)).trace := by simp only [Matrix.mul_assoc]
          _ = ((n * n * x) * (n * n * x * n * x)).trace := hT_eq _ _
          _ = T := by simp only [T, Matrix.mul_assoc]
  have t2 : (x * n * n * x * n * x * (n * n)).trace = T := by
    calc (x * n * n * x * n * x * (n * n)).trace = (n * n * (x * n * n * x * n * x)).trace := hT_eq _ _
      _ = T := by simp only [T, Matrix.mul_assoc]
  have t3 : (n * x * n * x * n * n * x * n).trace = T := by
    calc (n * x * n * x * n * n * x * n).trace = (n * (n * x * n * x * n * n * x)).trace := hT_eq _ _
      _ = ((n * n * x * n * x) * (n * n * x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((n * n * x) * (n * n * x * n * x)).trace := hT_eq _ _
      _ = T := by simp only [T, Matrix.mul_assoc]
  have t4 : (x * n * n * x * n * n * x * n).trace = T := by
    calc (x * n * n * x * n * n * x * n).trace = ((x * n * n * x) * (n * n * x * n)).trace := by simp only [Matrix.mul_assoc]
      _ = ((n * n * x * n) * (x * n * n * x)).trace := hT_eq _ _
      _ = ((n * n * x * n * x) * (n * n * x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((n * n * x) * (n * n * x * n * x)).trace := hT_eq _ _
      _ = T := by simp only [T, Matrix.mul_assoc]
  have t5 : (n * x * n * n * x * n * x * n).trace = T := by
    calc (n * x * n * n * x * n * x * n).trace = (n * (n * x * n * n * x * n * x)).trace := hT_eq _ _
      _ = T := by simp only [T, Matrix.mul_assoc]
  have t6 : (n * n * x * n * x * n * n * x).trace = T := by
    calc (n * n * x * n * x * n * n * x).trace = ((n * n * x * n * x) * (n * n * x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((n * n * x) * (n * n * x * n * x)).trace := hT_eq _ _
      _ = T := by simp only [T, Matrix.mul_assoc]
  have t7 : (n * x * n * n * x * n * n * x).trace = T := by
    calc (n * x * n * n * x * n * n * x).trace = ((n * x) * (n * n * x * n * n * x)).trace := by simp only [Matrix.mul_assoc]
      _ = ((n * n * x * n * n * x) * (n * x)).trace := hT_eq _ _
      _ = T := by simp only [T, Matrix.mul_assoc]
  have t8 : (n * n * x * n * n * x * n * x).trace = T := by simp only [T, Matrix.mul_assoc]
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, t1, t2, t3, t4, t5, t6, t7, t8]
  have hval := trace_n2_x_n2_x_n_x (y.1 0)
  dsimp only [T] at hval ⊢
  linear_combination 8 * hval

/-- Pfaffian congruence formula: replacing `M k` by `U * M k * Uᵀ` multiplies the Pfaffian sum by `U.det`. -/
lemma pfaffian_congr (U : Matrix (Fin 10) (Fin 10) ℂ) (M : Fin 5 → Matrix (Fin 10) (Fin 10) ℂ) :
    ∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) *
      ∏ k : Fin 5, (U * M k * Uᵀ) (σ (pairL k)) (σ (pairR k)) =
    U.det * ∑ τ : Equiv.Perm (Fin 10), (Equiv.Perm.sign τ : ℂ) *
      ∏ k : Fin 5, (M k) (τ (pairL k)) (τ (pairR k)) := by
  -- Expand each (U * M k * Uᵀ) (σ (pairL k)) (σ (pairR k)) = ∑ (p, q), U (σ (pairL k)) p * M k p q * U (σ (pairR k)) q
  have hexp : ∀ (σ : Equiv.Perm (Fin 10)) (k : Fin 5),
      (U * M k * Uᵀ) (σ (pairL k)) (σ (pairR k)) =
      ∑ pq : Fin 10 × Fin 10, U (σ (pairL k)) pq.1 * U (σ (pairR k)) pq.2 * M k pq.1 pq.2 := by
    intro σ k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _; ring
  -- Equivalence between (Fin 5 → Fin 10 × Fin 10) and (Fin 10 → Fin 10)
  let e10 : (Fin 5 → Fin 10 × Fin 10) ≃ (Fin 10 → Fin 10) :=
    { toFun := fun g r => if r.1 % 2 = 0 then (g ⟨r.1 / 2, by omega⟩).1 else (g ⟨r.1 / 2, by omega⟩).2
      invFun := fun f k => (f (pairL k), f (pairR k))
      left_inv := fun g => by
        funext k; ext
        · simp [pairL]
        · have hk : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin 5) = k := Fin.ext (by dsimp; omega)
          simp [pairR, hk]
      right_inv := fun f => by
        funext r; dsimp only
        split_ifs with h
        · exact congrArg f (Fin.ext (by dsimp [pairL]; omega))
        · exact congrArg f (Fin.ext (by dsimp [pairR]; omega)) }
  have hprod_U : ∀ (σ : Equiv.Perm (Fin 10)) (f : Fin 10 → Fin 10),
      ∏ k : Fin 5, (U (σ (pairL k)) (f (pairL k)) * U (σ (pairR k)) (f (pairR k))) =
      ∏ r : Fin 10, U (σ r) (f r) := by
    intro σ f
    have hL : ∀ k : Fin 5, pairL k = ![0, 2, 4, 6, 8] k := by decide
    have hR : ∀ k : Fin 5, pairR k = ![1, 3, 5, 7, 9] k := by decide
    have h10 : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
    rw [Fin.prod_univ_five, h10]
    simp only [hL, hR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Finset.prod_insert, Finset.prod_singleton,
      Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true]
    ring
  have hlhs : ∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) *
        ∏ k : Fin 5, (U * M k * Uᵀ) (σ (pairL k)) (σ (pairR k)) =
      ∑ f : Fin 10 → Fin 10,
        (U.submatrix id f).det * ∏ k : Fin 5, M k (f (pairL k)) (f (pairR k)) := by
    simp_rw [hexp, Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp e10.symm]
    apply Finset.sum_congr rfl; intro f _
    rw [Matrix.det_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro σ _
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, id_eq, e10, Equiv.coe_fn_symm_mk]
    rw [Finset.prod_mul_distrib, hprod_U σ f]; ring
  rw [hlhs, Finset.mul_sum]
  -- Non-injective f has det = 0; injective f is a permutation τ!
  rw [← Finset.sum_subset (Finset.filter_subset (fun f : Fin 10 → Fin 10 => Function.Injective f) Finset.univ)
    (fun f _ hnot => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [Function.Injective] at hnot; push Not at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      have hdet0 : (U.submatrix id f).det = 0 :=
        Matrix.det_zero_of_column_eq hne (fun r => by simp [hab])
      rw [hdet0, zero_mul])]
  symm
  refine Finset.sum_bij (fun τ _ => (τ : Fin 10 → Fin 10)) ?_ ?_ ?_ ?_
  · intro τ _; simp [τ.injective]
  · intro τ1 _ τ2 _ h; exact Equiv.ext (congr_fun h)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf), Finset.mem_univ _, rfl⟩
  · intro τ _
    have hdet : (U.submatrix id τ).det = (Equiv.Perm.sign τ : ℂ) * U.det := by
      simpa [Units.smul_def, zsmul_eq_mul] using Matrix.det_permute' τ U
    rw [hdet]; ring

/-- Swapping or permuting the 5 pairs in `Fin 10` is an even permutation. -/
def liftPerm5 (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 10) where
  toFun r := if r.1 % 2 = 0 then pairL (π ⟨r.1 / 2, by omega⟩) else pairR (π ⟨r.1 / 2, by omega⟩)
  invFun r := if r.1 % 2 = 0 then pairL (π.symm ⟨r.1 / 2, by omega⟩) else pairR (π.symm ⟨r.1 / 2, by omega⟩)
  left_inv r := by
    dsimp only; split_ifs with h1 h2 h3
    · apply Fin.ext; dsimp [pairL]
      have hk : (⟨2 * (π ⟨r.1 / 2, by omega⟩).1 / 2, by omega⟩ : Fin 5) = π ⟨r.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, Equiv.symm_apply_apply]; dsimp; omega
    · simp [pairL] at h2
    · exfalso; dsimp [pairR] at h3; omega
    · apply Fin.ext; dsimp [pairR]
      have hk : (⟨(2 * (π ⟨r.1 / 2, by omega⟩).1 + 1) / 2, by omega⟩ : Fin 5) = π ⟨r.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, Equiv.symm_apply_apply]; dsimp; omega
  right_inv r := by
    dsimp only; split_ifs with h1 h2 h3
    · apply Fin.ext; dsimp [pairL]
      have hk : (⟨2 * (π.symm ⟨r.1 / 2, by omega⟩).1 / 2, by omega⟩ : Fin 5) = π.symm ⟨r.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, Equiv.apply_symm_apply]; dsimp; omega
    · simp [pairL] at h2
    · exfalso; dsimp [pairR] at h3; omega
    · apply Fin.ext; dsimp [pairR]
      have hk : (⟨(2 * (π.symm ⟨r.1 / 2, by omega⟩).1 + 1) / 2, by omega⟩ : Fin 5) = π.symm ⟨r.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk, Equiv.apply_symm_apply]; dsimp; omega

lemma liftPerm5_pairL (π : Equiv.Perm (Fin 5)) (k : Fin 5) : liftPerm5 π (pairL k) = pairL (π k) := by
  simp [liftPerm5, pairL]

lemma liftPerm5_pairR (π : Equiv.Perm (Fin 5)) (k : Fin 5) : liftPerm5 π (pairR k) = pairR (π k) := by
  apply Fin.ext
  change (if (2 * k.1 + 1) % 2 = 0 then pairL (π ⟨(2 * k.1 + 1) / 2, by omega⟩)
    else pairR (π ⟨(2 * k.1 + 1) / 2, by omega⟩)).1 = (pairR (π k)).1
  rw [if_neg (by omega)]
  have hk : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin 5) = k := Fin.ext (by dsimp; omega)
  rw [hk]

lemma liftPerm5_mul (π₁ π₂ : Equiv.Perm (Fin 5)) : liftPerm5 (π₁ * π₂) = liftPerm5 π₁ * liftPerm5 π₂ := by
  ext r; simp only [Equiv.Perm.mul_apply, liftPerm5, Equiv.coe_fn_mk]
  by_cases h : r.1 % 2 = 0
  · simp [h, pairL]
  · rw [if_neg h, if_neg h]
    have hmod : ¬((pairR (π₂ ⟨r.1 / 2, by omega⟩)).1 % 2 = 0) := by dsimp [pairR]; omega
    rw [if_neg hmod]
    have hk : (⟨(pairR (π₂ ⟨r.1 / 2, by omega⟩)).1 / 2, by omega⟩ : Fin 5) = π₂ ⟨r.1 / 2, by omega⟩ :=
      Fin.ext (by dsimp [pairR]; omega)
    rw [hk]

lemma sign_liftPerm5 (π : Equiv.Perm (Fin 5)) : Equiv.Perm.sign (liftPerm5 π) = 1 := by
  -- Every perm of Fin 5 is a product of swaps; liftPerm5 (swap i j) = swap (pairL i) (pairL j) * swap (pairR i) (pairR j)
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    have : liftPerm5 1 = 1 := by
      ext r; simp only [liftPerm5, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
      split_ifs with h <;> simp [pairL, pairR] <;> omega
    rw [this, map_one]
  | swap_mul f x y hxy ih =>
    rw [liftPerm5_mul, map_mul, ih, mul_one]
    have hsw : liftPerm5 (Equiv.swap x y) =
        Equiv.swap (pairL x) (pairL y) * Equiv.swap (pairR x) (pairR y) := by
      ext r
      by_cases h : r.1 % 2 = 0
      · let k : Fin 5 := ⟨r.1 / 2, by omega⟩
        have hr : r = pairL k := Fin.ext (by simp [pairL, k]; omega)
        rw [hr, liftPerm5_pairL, Equiv.Perm.mul_apply]
        have hne1 : pairL k ≠ pairR x := by simp [pairL, pairR, Fin.ext_iff]; omega
        have hne2 : pairL k ≠ pairR y := by simp [pairL, pairR, Fin.ext_iff]; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        by_cases hkx : k = x
        · subst hkx; simp
        · by_cases hky : k = y
          · subst hky; simp
          · have h1 : pairL k ≠ pairL x := fun heq => hkx (Fin.ext (by have := congr_arg Fin.val heq; simp [pairL] at this; omega))
            have h2 : pairL k ≠ pairL y := fun heq => hky (Fin.ext (by have := congr_arg Fin.val heq; simp [pairL] at this; omega))
            rw [Equiv.swap_apply_of_ne_of_ne hkx hky, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · let k : Fin 5 := ⟨r.1 / 2, by omega⟩
        have hr : r = pairR k := Fin.ext (by simp [pairR, k]; omega)
        rw [hr, liftPerm5_pairR, Equiv.Perm.mul_apply]
        by_cases hkx : k = x
        · subst hkx
          have hne1 : pairR y ≠ pairL k := fun h => by have := congr_arg Fin.val h; dsimp [pairL, pairR] at this; omega
          have hne2 : pairR y ≠ pairL y := fun h => by have := congr_arg Fin.val h; dsimp [pairL, pairR] at this; omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hky : k = y
          · subst hky
            have hne1 : pairR x ≠ pairL x := fun h => by have := congr_arg Fin.val h; dsimp [pairL, pairR] at this; omega
            have hne2 : pairR x ≠ pairL k := fun h => by have := congr_arg Fin.val h; dsimp [pairL, pairR] at this; omega
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · have h1 : pairR k ≠ pairR x := fun heq => hkx (Fin.ext (by have := congr_arg Fin.val heq; simp [pairR] at this; omega))
            have h2 : pairR k ≠ pairR y := fun heq => hky (Fin.ext (by have := congr_arg Fin.val heq; simp [pairR] at this; omega))
            have h3 : pairR k ≠ pairL x := by simp [pairL, pairR, Fin.ext_iff]; omega
            have h4 : pairR k ≠ pairL y := by simp [pairL, pairR, Fin.ext_iff]; omega
            rw [Equiv.swap_apply_of_ne_of_ne hkx hky, Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne h3 h4]
    have hLne : pairL x ≠ pairL y := fun heq => hxy (Fin.ext (by have := congr_arg Fin.val heq; simp [pairL] at this; omega))
    have hRne : pairR x ≠ pairR y := fun heq => hxy (Fin.ext (by have := congr_arg Fin.val heq; simp [pairR] at this; omega))
    rw [hsw, map_mul, Equiv.Perm.sign_swap hLne, Equiv.Perm.sign_swap hRne]; simp

private lemma hpair_step_aux : ∀ (j : Fin 3) (b m : Bool),
    ((![1, 2, 4, 5, 7, 9, 0, 3, 6, 8] : Fin 10 → Fin 10)
      ⟨2 * j.1 + (if (m != b) then 1 else 0), by have := j.2; split_ifs <;> omega⟩).1 =
    (if m then (if b then (![(1, 2), (4, 5), (7, 9)] : Fin 3 → Fin 10 × Fin 10) j |>.1
                     else (![(1, 2), (4, 5), (7, 9)] : Fin 3 → Fin 10 × Fin 10) j |>.2)
          else (if b then (![(1, 2), (4, 5), (7, 9)] : Fin 3 → Fin 10 × Fin 10) j |>.2
                     else (![(1, 2), (4, 5), (7, 9)] : Fin 3 → Fin 10 × Fin 10) j |>.1)).1 := by
  decide

private lemma pfaffian4_eval (A : Matrix (Fin 10) (Fin 10) ℂ) (hA_sk : ∀ a b : Fin 10, A b a = -A a b) :
    ∑ π₄ : Equiv.Perm (Fin 4), (Equiv.Perm.sign π₄ : ℂ) *
      (A ((![0, 3, 6, 8] : Fin 4 → Fin 10) (π₄ 0)) ((![0, 3, 6, 8] : Fin 4 → Fin 10) (π₄ 1)) *
       A ((![0, 3, 6, 8] : Fin 4 → Fin 10) (π₄ 2)) ((![0, 3, 6, 8] : Fin 4 → Fin 10) (π₄ 3))) =
    8 * (A 0 3 * A 6 8 - A 0 6 * A 3 8 + A 0 8 * A 3 6) := by
  let rem4 : Fin 4 → Fin 10 := ![0, 3, 6, 8]
  let c3 : Fin 3 → Equiv.Perm (Fin 4) :=
    ![1, Equiv.swap 1 2, Equiv.swap 1 3]
  let h8 : Fin 8 → Equiv.Perm (Fin 4) :=
    ![1,
      Equiv.swap 0 1,
      Equiv.swap 2 3,
      Equiv.swap 0 1 * Equiv.swap 2 3,
      Equiv.swap 0 2 * Equiv.swap 1 3,
      Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 0 1,
      Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3,
      Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 0 1 * Equiv.swap 2 3]
  let mulCH (p : Fin 3 × Fin 8) : Equiv.Perm (Fin 4) := c3 p.1 * h8 p.2
  have hbij : Function.Bijective mulCH := by
    have hinj : Function.Injective mulCH := by decide
    exact (Fintype.bijective_iff_injective_and_card mulCH).mpr ⟨hinj, by decide⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective mulCH hbij), Fintype.sum_prod_type]
  have hterm_ch : ∀ (i : Fin 3) (j : Fin 8),
      (Equiv.Perm.sign (mulCH (i, j)) : ℂ) *
        (A (rem4 ((mulCH (i, j)) 0)) (rem4 ((mulCH (i, j)) 1)) *
         A (rem4 ((mulCH (i, j)) 2)) (rem4 ((mulCH (i, j)) 3))) =
      (Equiv.Perm.sign (c3 i) : ℂ) *
        (A (rem4 ((c3 i) 0)) (rem4 ((c3 i) 1)) * A (rem4 ((c3 i) 2)) (rem4 ((c3 i) 3))) := by
    intro i j
    have hsign_h : ∀ k : Fin 8, Equiv.Perm.sign (h8 k) = if k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 then -1 else 1 := by decide
    change (Equiv.Perm.sign (c3 i * h8 j) : ℂ) * _ = _
    rw [map_mul, Units.val_mul, Int.cast_mul, hsign_h j]
    fin_cases j <;> simp [mulCH, h8, Equiv.swap_apply_def]
    all_goals
      try (rw [hA_sk (rem4 ((c3 i) 0)) (rem4 ((c3 i) 1))])
      try (rw [hA_sk (rem4 ((c3 i) 2)) (rem4 ((c3 i) 3))])
      ring
  change ∑ i : Fin 3, ∑ j : Fin 8, (Equiv.Perm.sign (mulCH (i, j)) : ℂ) *
      (A (rem4 ((mulCH (i, j)) 0)) (rem4 ((mulCH (i, j)) 1)) *
       A (rem4 ((mulCH (i, j)) 2)) (rem4 ((mulCH (i, j)) 3))) = _
  simp_rw [hterm_ch]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_three]
  have hsc : (Equiv.Perm.sign (c3 0) : ℂ) = 1 ∧ (Equiv.Perm.sign (c3 1) : ℂ) = -1 ∧ (Equiv.Perm.sign (c3 2) : ℂ) = -1 := by
    refine ⟨by rw [show c3 0 = 1 from rfl, map_one]; simp,
            by rw [show c3 1 = Equiv.swap 1 2 from rfl, Equiv.Perm.sign_swap (by decide)]; simp,
            by rw [show c3 2 = Equiv.swap 1 3 from rfl, Equiv.Perm.sign_swap (by decide)]; simp⟩
  have hc0 : (c3 0) 0 = 0 ∧ (c3 0) 1 = 1 ∧ (c3 0) 2 = 2 ∧ (c3 0) 3 = 3 := by decide
  have hc1 : (c3 1) 0 = 0 ∧ (c3 1) 1 = 2 ∧ (c3 1) 2 = 1 ∧ (c3 1) 3 = 3 := by decide
  have hc2 : (c3 2) 0 = 0 ∧ (c3 2) 1 = 3 ∧ (c3 2) 2 = 2 ∧ (c3 2) 3 = 1 := by decide
  rw [hsc.1, hsc.2.1, hsc.2.2, hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2,
      hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2]
  simp only [rem4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  rw [hA_sk 3 6]; ring

set_option maxHeartbeats 800000 in
private lemma pfaffian_d0_sq (A : Matrix (Fin 10) (Fin 10) ℂ) (hA_sk : ∀ a b : Fin 10, A b a = -A a b)
    (hGn0 : ∀ a b : Fin 10, (Gmat * n0G) a b =
      if (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 5) ∨ (a = 7 ∧ b = 9) then (-1 : ℂ)
      else if (a = 2 ∧ b = 1) ∨ (a = 5 ∧ b = 4) ∨ (a = 9 ∧ b = 7) then (1 : ℂ)
      else 0) :
    ((3840 : ℂ)⁻¹ * ((10 : ℂ) * ∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) *
      ∏ k : Fin 5, (if (![-1, -1, -1, 0, 0] : Fin 5 → ℤ) k = -1 then Gmat * n0G else A)
        (σ (pairL k)) (σ (pairR k)))) ^ 2 =
    (A 0 3 * A 6 8 - A 0 6 * A 3 8 + A 0 8 * A 3 6) ^ 2 := by
  let S6 : Finset (Fin 10) := {1, 2, 4, 5, 7, 9}
  let d0 : Fin 5 → ℤ := ![-1, -1, -1, 0, 0]
  let edge3 : Fin 3 → Fin 10 × Fin 10 := ![(1, 2), (4, 5), (7, 9)]
  let rem4 : Fin 4 → Fin 10 := ![0, 3, 6, 8]
  let σ₀_fun : Fin 10 → Fin 10 := ![1, 2, 4, 5, 7, 9, 0, 3, 6, 8]
  have hσ₀_bij : Function.Bijective σ₀_fun :=
    (Finite.injective_iff_bijective).mp (by decide)
  let σ₀ : Equiv.Perm (Fin 10) := Equiv.ofBijective σ₀_fun hσ₀_bij
  let mkPerm (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool) × Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 10) :=
    σ₀ *
    ({ toFun := fun r =>
        if h : r.1 < 6 then
          let k : Fin 3 := ⟨r.1 / 2, by omega⟩
          let b : Bool := (r.1 % 2 = 1) != p.2.1 k
          ⟨2 * (p.1 k).1 + (if b then 1 else 0), by have := (p.1 k).2; split_ifs <;> omega⟩
        else
          ⟨6 + (p.2.2 ⟨r.1 - 6, by omega⟩).1, by have := (p.2.2 ⟨r.1 - 6, by omega⟩).2; omega⟩
       invFun := fun r =>
        if h : r.1 < 6 then
          let k : Fin 3 := p.1.symm ⟨r.1 / 2, by omega⟩
          let b : Bool := (r.1 % 2 = 1) != p.2.1 k
          ⟨2 * k.1 + (if b then 1 else 0), by have := k.2; split_ifs <;> omega⟩
        else
          ⟨6 + (p.2.2.symm ⟨r.1 - 6, by omega⟩).1, by have := (p.2.2.symm ⟨r.1 - 6, by omega⟩).2; omega⟩
       left_inv := fun r => by
        dsimp only
        by_cases h : r.1 < 6
        · rw [dif_pos h]
          have hlt : 2 * (p.1 ⟨r.1 / 2, by omega⟩).1 + (if (decide (r.1 % 2 = 1) != p.2.1 ⟨r.1 / 2, by omega⟩) then 1 else 0) < 6 := by
            have := (p.1 ⟨r.1 / 2, by omega⟩).2; split_ifs <;> omega
          rw [dif_pos hlt]
          apply Fin.ext; dsimp only
          have hdiv : (2 * (p.1 ⟨r.1 / 2, by omega⟩).1 + (if (decide (r.1 % 2 = 1) != p.2.1 ⟨r.1 / 2, by omega⟩) then 1 else 0)) / 2 =
              (p.1 ⟨r.1 / 2, by omega⟩).1 := by split_ifs <;> omega
          have hfin : (⟨(2 * (p.1 ⟨r.1 / 2, by omega⟩).1 + (if (decide (r.1 % 2 = 1) != p.2.1 ⟨r.1 / 2, by omega⟩) then 1 else 0)) / 2, by omega⟩ : Fin 3) =
              p.1 ⟨r.1 / 2, by omega⟩ := Fin.ext hdiv
          rw [hfin, Equiv.symm_apply_apply]
          cases hbool : p.2.1 ⟨r.1 / 2, by omega⟩ <;> by_cases hmod : r.1 % 2 = 1 <;> simp [hbool, hmod] <;> omega
        · rw [dif_neg h]
          have hge : ¬(6 + (p.2.2 ⟨r.1 - 6, by omega⟩).1 < 6) := by omega
          rw [dif_neg hge]
          apply Fin.ext; dsimp only
          have hfin : (⟨6 + (p.2.2 ⟨r.1 - 6, by omega⟩).1 - 6, by omega⟩ : Fin 4) =
              p.2.2 ⟨r.1 - 6, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin, Equiv.symm_apply_apply]; dsimp; omega
       right_inv := fun r => by
        dsimp only
        by_cases h : r.1 < 6
        · rw [dif_pos h]
          have hlt : 2 * (p.1.symm ⟨r.1 / 2, by omega⟩).1 + (if (decide (r.1 % 2 = 1) != p.2.1 (p.1.symm ⟨r.1 / 2, by omega⟩)) then 1 else 0) < 6 := by
            have := (p.1.symm ⟨r.1 / 2, by omega⟩).2; split_ifs <;> omega
          rw [dif_pos hlt]
          apply Fin.ext; dsimp only
          have hdiv : (2 * (p.1.symm ⟨r.1 / 2, by omega⟩).1 + (if (decide (r.1 % 2 = 1) != p.2.1 (p.1.symm ⟨r.1 / 2, by omega⟩)) then 1 else 0)) / 2 =
              (p.1.symm ⟨r.1 / 2, by omega⟩).1 := by split_ifs <;> omega
          have hfin : (⟨(2 * (p.1.symm ⟨r.1 / 2, by omega⟩).1 + (if (decide (r.1 % 2 = 1) != p.2.1 (p.1.symm ⟨r.1 / 2, by omega⟩)) then 1 else 0)) / 2, by omega⟩ : Fin 3) =
              p.1.symm ⟨r.1 / 2, by omega⟩ := Fin.ext hdiv
          rw [hfin, Equiv.apply_symm_apply]
          cases hbool : p.2.1 (p.1.symm ⟨r.1 / 2, by omega⟩) <;> by_cases hmod : r.1 % 2 = 1 <;> simp [hbool, hmod] <;> omega
        · rw [dif_neg h]
          have hge : ¬(6 + (p.2.2.symm ⟨r.1 - 6, by omega⟩).1 < 6) := by omega
          rw [dif_neg hge]
          apply Fin.ext; dsimp only
          have hfin : (⟨6 + (p.2.2.symm ⟨r.1 - 6, by omega⟩).1 - 6, by omega⟩ : Fin 4) =
              p.2.2.symm ⟨r.1 - 6, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin, Equiv.apply_symm_apply]; dsimp; omega })
  have hmk_inj : Function.Injective mkPerm := by
    intro p1 p2 heq
    have h1 := mul_left_cancel heq
    have hp1 : p1.1 = p2.1 := by
      ext k
      have hr := congr_arg Fin.val (congr_arg (fun f : Equiv.Perm (Fin 10) => f ⟨2 * k.1, by omega⟩) h1)
      dsimp only [Equiv.coe_fn_mk] at hr
      have hlt : 2 * k.1 < 6 := by omega
      simp only [dif_pos hlt] at hr
      have hk : (⟨2 * k.1 / 2, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
      rw [hk] at hr
      cases hb1 : p1.2.1 k <;> cases hb2 : p2.2.1 k <;> simp [hb1, hb2] at hr <;> omega
    have hp2 : p1.2.1 = p2.2.1 := by
      funext k
      have hr := congr_arg Fin.val (congr_arg (fun f : Equiv.Perm (Fin 10) => f ⟨2 * k.1, by omega⟩) h1)
      dsimp only [Equiv.coe_fn_mk] at hr
      have hlt : 2 * k.1 < 6 := by omega
      simp only [dif_pos hlt] at hr
      have hk : (⟨2 * k.1 / 2, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
      rw [hk, hp1] at hr
      cases hb1 : p1.2.1 k <;> cases hb2 : p2.2.1 k <;> simp [hb1, hb2] at hr <;> rfl
    have hp3 : p1.2.2 = p2.2.2 := by
      ext k
      have hr := congr_arg Fin.val (congr_arg (fun f : Equiv.Perm (Fin 10) => f ⟨6 + k.1, by omega⟩) h1)
      dsimp only [Equiv.coe_fn_mk] at hr
      rw [dif_neg (by omega), dif_neg (by omega)] at hr
      dsimp only at hr
      have hk : (⟨6 + k.1 - 6, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp; omega)
      rw [hk] at hr; omega
    exact Prod.ext hp1 (Prod.ext hp2 hp3)
  have hmk_surj : ∀ σ : Equiv.Perm (Fin 10),
      (∏ k : Fin 5, (if d0 k = -1 then Gmat * n0G else A) (σ (pairL k)) (σ (pairR k))) ≠ 0 →
      ∃ p, mkPerm p = σ := by
    intro σ hne
    rw [Finset.prod_ne_zero_iff] at hne
    have hpair : ∀ k : Fin 3,
        ∃ (j : Fin 3) (b : Bool),
          σ ⟨2 * k.1, by omega⟩ = (if b then (edge3 j).2 else (edge3 j).1) ∧
          σ ⟨2 * k.1 + 1, by omega⟩ = (if b then (edge3 j).1 else (edge3 j).2) := by
      intro k
      have hk := hne ⟨k.1, by omega⟩ (Finset.mem_univ _)
      have hd0k : d0 ⟨k.1, by omega⟩ = -1 := by fin_cases k <;> rfl
      rw [if_pos hd0k, hGn0] at hk
      split_ifs at hk with h1 h2
      · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨0, false, ha, hb⟩
        · exact ⟨1, false, ha, hb⟩
        · exact ⟨2, false, ha, hb⟩
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨0, true, ha, hb⟩
        · exact ⟨1, true, ha, hb⟩
        · exact ⟨2, true, ha, hb⟩
      · exact absurd rfl hk
    choose jfun bfun hjb using hpair
    have hj_inj : Function.Injective jfun := by
      intro k1 k2 heq
      by_contra hne_k
      have h1 := (hjb k1).1
      have h2 := (hjb k2).1
      have h2' := (hjb k2).2
      rw [heq] at h1
      cases hb1 : bfun k1 <;> cases hb2 : bfun k2 <;> simp [hb1, hb2] at h1 h2 h2'
      · have := σ.injective (h1.trans h2.symm); simp [Fin.ext_iff] at this; exact hne_k (Fin.ext (by omega))
      · have := σ.injective (h1.trans h2'.symm); simp [Fin.ext_iff] at this; omega
      · have := σ.injective (h1.trans h2'.symm); simp [Fin.ext_iff] at this; omega
      · have := σ.injective (h1.trans h2.symm); simp [Fin.ext_iff] at this; exact hne_k (Fin.ext (by omega))
    let π₃ : Equiv.Perm (Fin 3) := Equiv.ofBijective jfun (Finite.injective_iff_bijective.mp hj_inj)
    have hrem : ∀ m : Fin 4, ∃ q : Fin 4, σ ⟨6 + m.1, by omega⟩ = rem4 q := by
      intro m
      have hnotS6 : σ ⟨6 + m.1, by omega⟩ ∉ S6 := by
        intro hmem
        have hex : ∃ r : Fin 10, r.1 < 6 ∧ σ r = σ ⟨6 + m.1, by omega⟩ := by
          have hall : ∀ j : Fin 3, (∃ r : Fin 10, r.1 < 6 ∧ σ r = (edge3 j).1) ∧
              (∃ r : Fin 10, r.1 < 6 ∧ σ r = (edge3 j).2) := by
            intro j
            let k := π₃.symm j
            have hjk : jfun k = j := Equiv.apply_symm_apply π₃ j
            have ⟨ha, hb⟩ := hjb k; rw [hjk] at ha hb
            cases hb' : bfun k <;> simp [hb'] at ha hb
            · exact ⟨⟨⟨2 * k.1, by omega⟩, by dsimp; omega, ha⟩, ⟨⟨2 * k.1 + 1, by omega⟩, by dsimp; omega, hb⟩⟩
            · exact ⟨⟨⟨2 * k.1 + 1, by omega⟩, by dsimp; omega, hb⟩, ⟨⟨2 * k.1, by omega⟩, by dsimp; omega, ha⟩⟩
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h | h | h | h
          · simpa [h, edge3] using (hall 0).1
          · simpa [h, edge3] using (hall 0).2
          · simpa [h, edge3] using (hall 1).1
          · simpa [h, edge3] using (hall 1).2
          · simpa [h, edge3] using (hall 2).1
          · simpa [h, edge3] using (hall 2).2
        obtain ⟨r, hr, heq⟩ := hex
        have := congr_arg Fin.val (σ.injective heq); dsimp at this; omega
      generalize hx : σ ⟨6 + m.1, by omega⟩ = x at hnotS6 ⊢
      fin_cases x <;> simp [S6] at hnotS6
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    choose qfun hqfun using hrem
    have hq_inj : Function.Injective qfun := by
      intro m1 m2 heq
      have h1 := hqfun m1; have h2 := hqfun m2; rw [heq] at h1
      have := congr_arg Fin.val (σ.injective (h1.trans h2.symm))
      exact Fin.ext (by dsimp at this; omega)
    let π₄ : Equiv.Perm (Fin 4) := Equiv.ofBijective qfun (Finite.injective_iff_bijective.mp hq_inj)
    refine ⟨(π₃, bfun, π₄), ?_⟩
    ext r
    simp only [mkPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    by_cases hr : r.1 < 6
    · rw [dif_pos hr]
      let k : Fin 3 := ⟨r.1 / 2, by omega⟩
      have ⟨ha, hb⟩ := hjb k
      simp only [σ₀, π₃, Equiv.ofBijective_apply]
      have hval := hpair_step_aux (jfun k) (bfun k) (decide (r.1 % 2 = 1))
      have hlhs : (σ₀_fun ⟨2 * (jfun ⟨r.1 / 2, by omega⟩).1 +
            (if (decide (r.1 % 2 = 1) != bfun ⟨r.1 / 2, by omega⟩) then 1 else 0),
            by have := (jfun ⟨r.1 / 2, by omega⟩).2; split_ifs <;> omega⟩).1 =
          (if decide (r.1 % 2 = 1) then (if bfun k then (edge3 (jfun k)).1 else (edge3 (jfun k)).2)
           else (if bfun k then (edge3 (jfun k)).2 else (edge3 (jfun k)).1)).1 := hval
      rw [hlhs]
      by_cases hmod : r.1 % 2 = 1
      · have hr_eq : r = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        simp only [hmod, decide_true, ↓reduceIte]
        rw [hr_eq, hb]
      · have hr_eq : r = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hr_eq, ha]
    · rw [dif_neg hr]
      let m : Fin 4 := ⟨r.1 - 6, by omega⟩
      have hr_eq : r = ⟨6 + m.1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
      have hσr : σ r = rem4 (qfun m) := by rw [hr_eq]; exact hqfun m
      rw [hσr]
      have hgoal : ∀ q : Fin 4, (σ₀ ⟨6 + q.1, by omega⟩).1 = (rem4 q).1 := by
        intro q; fin_cases q <;> rfl
      exact hgoal (qfun m)
  have hsum_mk : ∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) *
        ∏ k : Fin 5, (if d0 k = -1 then Gmat * n0G else A) (σ (pairL k)) (σ (pairR k)) =
      ∑ p : Equiv.Perm (Fin 3) × (Fin 3 → Bool) × Equiv.Perm (Fin 4),
        (Equiv.Perm.sign (mkPerm p) : ℂ) *
        ∏ k : Fin 5, (if d0 k = -1 then Gmat * n0G else A) ((mkPerm p) (pairL k)) ((mkPerm p) (pairR k)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkPerm))
      (fun σ _ hnot => by
        by_cases h0 : ∏ k : Fin 5, (if d0 k = -1 then Gmat * n0G else A) (σ (pairL k)) (σ (pairR k)) = 0
        · rw [h0, mul_zero]
        · obtain ⟨p, hp⟩ := hmk_surj σ h0
          exact absurd (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩) hnot)]
    rw [Finset.sum_image (fun _ _ _ _ h => hmk_inj h)]
  rw [hsum_mk]
  let lift3 (π₃ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 10) :=
    liftPerm5
      { toFun := fun k => if h : k.1 < 3 then ⟨(π₃ ⟨k.1, h⟩).1, by omega⟩ else k
        invFun := fun k => if h : k.1 < 3 then ⟨(π₃.symm ⟨k.1, h⟩).1, by omega⟩ else k
        left_inv := fun k => by
          dsimp only; split_ifs with h1 h2
          · apply Fin.ext; dsimp
            have h1' : (⟨(π₃ ⟨k.1, h1⟩).1, h2⟩ : Fin 3) = π₃ ⟨k.1, h1⟩ := Fin.ext rfl
            have hEq : π₃.symm ⟨(π₃ ⟨k.1, h1⟩).1, h2⟩ = ⟨k.1, h1⟩ := by rw [h1', Equiv.symm_apply_apply]
            exact congr_arg Fin.val hEq
          · exfalso; dsimp at h2; exact h2 (π₃ ⟨k.1, h1⟩).2
          · rfl
        right_inv := fun k => by
          dsimp only; split_ifs with h1 h2
          · apply Fin.ext; dsimp
            have h1' : (⟨(π₃.symm ⟨k.1, h1⟩).1, h2⟩ : Fin 3) = π₃.symm ⟨k.1, h1⟩ := Fin.ext rfl
            have hEq : π₃ ⟨(π₃.symm ⟨k.1, h1⟩).1, h2⟩ = ⟨k.1, h1⟩ := by rw [h1', Equiv.apply_symm_apply]
            exact congr_arg Fin.val hEq
          · exfalso; dsimp at h2; exact h2 (π₃.symm ⟨k.1, h1⟩).2
          · rfl }
  let flip3 (ε : Fin 3 → Bool) : Equiv.Perm (Fin 10) :=
    (if ε 0 then Equiv.swap (0 : Fin 10) 1 else 1) *
    (if ε 1 then Equiv.swap (2 : Fin 10) 3 else 1) *
    (if ε 2 then Equiv.swap (4 : Fin 10) 5 else 1)
  let lift4 (π₄ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 10) :=
    { toFun := fun r => if h : r.1 < 6 then r else ⟨6 + (π₄ ⟨r.1 - 6, by omega⟩).1, by omega⟩
      invFun := fun r => if h : r.1 < 6 then r else ⟨6 + (π₄.symm ⟨r.1 - 6, by omega⟩).1, by omega⟩
      left_inv := fun r => by
        dsimp only; by_cases h : r.1 < 6
        · simp [h]
        · rw [dif_neg h, dif_neg (by dsimp; omega)]; apply Fin.ext; dsimp only
          have : (⟨6 + (π₄ ⟨r.1 - 6, by omega⟩).1 - 6, by omega⟩ : Fin 4) = π₄ ⟨r.1 - 6, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun r => by
        dsimp only; by_cases h : r.1 < 6
        · simp [h]
        · rw [dif_neg h, dif_neg (by dsimp; omega)]; apply Fin.ext; dsimp only
          have : (⟨6 + (π₄.symm ⟨r.1 - 6, by omega⟩).1 - 6, by omega⟩ : Fin 4) = π₄.symm ⟨r.1 - 6, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, Equiv.apply_symm_apply]; dsimp; omega }
  have hmk_factor : ∀ (π₃ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (π₄ : Equiv.Perm (Fin 4)),
      mkPerm (π₃, ε, π₄) = σ₀ * lift3 π₃ * flip3 ε * lift4 π₄ := by
    intro π₃ ε π₄
    ext r
    simp only [mkPerm, Equiv.Perm.mul_apply]
    apply congr_arg Fin.val
    apply congr_arg σ₀
    change (if h : r.1 < 6 then
        let k : Fin 3 := ⟨r.1 / 2, by omega⟩
        let b : Bool := (r.1 % 2 = 1) != ε k
        ⟨2 * (π₃ k).1 + (if b then 1 else 0), by have := (π₃ k).2; split_ifs <;> omega⟩
      else ⟨6 + (π₄ ⟨r.1 - 6, by omega⟩).1, by have := (π₄ ⟨r.1 - 6, by omega⟩).2; omega⟩) =
      lift3 π₃ (flip3 ε (lift4 π₄ r))
    by_cases h : r.1 < 6
    · rw [dif_pos h]
      have hl4 : lift4 π₄ r = r := dif_pos h
      rw [hl4]
      have hflip : ∀ (r' : Fin 10) (hr' : r'.1 < 6),
          flip3 ε r' =
          if (r'.1 % 2 = 1) != ε ⟨r'.1 / 2, by omega⟩ then pairR ⟨r'.1 / 2, by omega⟩ else pairL ⟨r'.1 / 2, by omega⟩ := by
        intro r' hr'
        have h : ∀ (b0 b1 b2 : Bool) (x : Fin 10), x.1 < 6 →
            ((if b0 then Equiv.swap (0 : Fin 10) 1 else 1) *
             (if b1 then Equiv.swap (2 : Fin 10) 3 else 1) *
             (if b2 then Equiv.swap (4 : Fin 10) 5 else 1)) x =
            if (x.1 % 2 = 1) != (match x.1 / 2 with | 0 => b0 | 1 => b1 | _ => b2)
            then pairR ⟨x.1 / 2, Nat.div_lt_of_lt_mul x.2⟩ else pairL ⟨x.1 / 2, Nat.div_lt_of_lt_mul x.2⟩ := by
          intro b0 b1 b2 x hlt
          fin_cases x <;> (try (dsimp at hlt; omega)) <;> cases b0 <;> cases b1 <;> cases b2 <;> decide
        have hr'' := h (ε 0) (ε 1) (ε 2) r' hr'
        have hε_eq : (match r'.1 / 2 with | 0 => ε 0 | 1 => ε 1 | _ => ε 2) = ε ⟨r'.1 / 2, by omega⟩ := by
          fin_cases r' <;> first | (dsimp at hr'; omega) | rfl
        rw [hε_eq] at hr''
        exact hr''
      rw [hflip r h]
      have hr3 : r.1 / 2 < 3 := by omega
      cases hbool : (decide (r.1 % 2 = 1) != ε ⟨r.1 / 2, by omega⟩)
      · rw [if_neg (by simp)]
        dsimp only [lift3]
        rw [liftPerm5_pairL]
        dsimp only [pairL, Equiv.coe_fn_mk]
        simp only [dif_pos hr3]
        apply Fin.ext; dsimp only
        simp only [hbool, Bool.false_eq_true, ↓reduceIte, add_zero]
      · rw [if_pos rfl]
        dsimp only [lift3]
        rw [liftPerm5_pairR]
        dsimp only [pairR, Equiv.coe_fn_mk]
        simp only [dif_pos hr3]
        apply Fin.ext; dsimp only
        simp only [hbool, ↓reduceIte]
    · rw [dif_neg h]
      have hl4 : lift4 π₄ r = ⟨6 + (π₄ ⟨r.1 - 6, by omega⟩).1, by omega⟩ := dif_neg h
      rw [hl4]
      have hfix_flip : ∀ b : Bool, ∀ a c : Fin 10, a.1 < 6 → c.1 < 6 →
          (if b then Equiv.swap a c else 1) ⟨6 + (π₄ ⟨r.1 - 6, by omega⟩).1, by omega⟩ =
          ⟨6 + (π₄ ⟨r.1 - 6, by omega⟩).1, by omega⟩ := by
        intro b a c ha hc; cases b
        · simp
        · simp only [↓reduceIte]; apply Equiv.swap_apply_of_ne_of_ne <;> (intro heq; have := congr_arg Fin.val heq; dsimp at this; omega)
      simp only [flip3, Equiv.Perm.mul_apply]
      rw [hfix_flip (ε 2) 4 5 (by decide) (by decide),
          hfix_flip (ε 1) 2 3 (by decide) (by decide),
          hfix_flip (ε 0) 0 1 (by decide) (by decide)]
      simp only [lift3, liftPerm5, Equiv.coe_fn_mk, pairL, pairR]
      split_ifs <;> (apply Fin.ext; dsimp only; omega)
  have hsign_lift3 : ∀ π₃, Equiv.Perm.sign (lift3 π₃) = 1 := fun π₃ => sign_liftPerm5 _
  have hsign_flip3 : ∀ ε, (Equiv.Perm.sign (flip3 ε) : ℂ) =
      (if ε 0 then -1 else 1) * (if ε 1 then -1 else 1) * (if ε 2 then -1 else 1) := by
    intro ε; simp only [flip3, map_mul]
    have hsw : ∀ (b : Bool) (a c : Fin 10), a ≠ c →
        (Equiv.Perm.sign (if b then Equiv.swap a c else 1) : ℂ) = if b then -1 else 1 := by
      intro b a c hne; cases b <;> simp [Equiv.Perm.sign_swap hne]
    simp only [Units.val_mul, Int.cast_mul, hsw (ε 0) 0 1 (by decide), hsw (ε 1) 2 3 (by decide),
      hsw (ε 2) 4 5 (by decide)]
  have hsign_lift4 : ∀ π₄ : Equiv.Perm (Fin 4), Equiv.Perm.sign (lift4 π₄) = Equiv.Perm.sign π₄ := by
    intro π₄
    induction π₄ using Equiv.Perm.swap_induction_on with
    | one =>
      have : lift4 1 = 1 := by
        apply Equiv.ext; intro r
        simp only [lift4, Equiv.Perm.coe_one, id_eq, Equiv.coe_fn_mk]
        split_ifs <;> [rfl; (apply Fin.ext; dsimp; omega)]
      rw [this, map_one, map_one]
    | swap_mul f x y hxy ih =>
      have hmul : lift4 (Equiv.swap x y * f) = lift4 (Equiv.swap x y) * lift4 f := by
        apply Equiv.ext; intro r; simp only [lift4, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        by_cases h : r.1 < 6
        · simp [h]
        · simp only [dif_neg h]
          rw [dif_neg (by omega)]; apply Fin.ext; dsimp only
          have : (⟨6 + (f ⟨r.1 - 6, by omega⟩).1 - 6, by omega⟩ : Fin 4) = f ⟨r.1 - 6, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [this]
      have hsw : lift4 (Equiv.swap x y) = Equiv.swap ⟨6 + x.1, by omega⟩ ⟨6 + y.1, by omega⟩ := by
        apply Equiv.ext; intro r; simp only [lift4, Equiv.coe_fn_mk]
        by_cases h : r.1 < 6
        · rw [dif_pos h]; symm; apply Equiv.swap_apply_of_ne_of_ne <;> (intro heq; have := congr_arg Fin.val heq; dsimp at this; omega)
        · rw [dif_neg h]
          let m : Fin 4 := ⟨r.1 - 6, by omega⟩
          have hr : r = ⟨6 + m.1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
          conv_rhs => rw [hr]
          change (⟨6 + ((Equiv.swap x y) m).1, by omega⟩ : Fin 10) = _
          by_cases hmx : m = x
          · subst hmx; simp
          · by_cases hmy : m = y
            · subst hmy; simp
            · have h1 : (⟨6 + m.1, by omega⟩ : Fin 10) ≠ ⟨6 + x.1, by omega⟩ := fun heq => hmx (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
              have h2 : (⟨6 + m.1, by omega⟩ : Fin 10) ≠ ⟨6 + y.1, by omega⟩ := fun heq => hmy (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
              simp [Equiv.swap_apply_of_ne_of_ne hmx hmy, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hne : (⟨6 + x.1, by omega⟩ : Fin 10) ≠ ⟨6 + y.1, by omega⟩ :=
        fun heq => hxy (Fin.ext (by have := congr_arg Fin.val heq; dsimp at this; omega))
      rw [hmul, map_mul, map_mul, ih, hsw, Equiv.Perm.sign_swap hne, Equiv.Perm.sign_swap hxy]
  have hterm_p : ∀ (π₃ : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (π₄ : Equiv.Perm (Fin 4)),
      (Equiv.Perm.sign (mkPerm (π₃, ε, π₄)) : ℂ) *
        ∏ k : Fin 5, (if d0 k = -1 then Gmat * n0G else A)
          ((mkPerm (π₃, ε, π₄)) (pairL k)) ((mkPerm (π₃, ε, π₄)) (pairR k)) =
      -(Equiv.Perm.sign σ₀ : ℂ) * (Equiv.Perm.sign π₄ : ℂ) *
        (A (rem4 (π₄ 0)) (rem4 (π₄ 1)) * A (rem4 (π₄ 2)) (rem4 (π₄ 3))) := by
    intro π₃ ε π₄
    rw [hmk_factor, map_mul, map_mul, map_mul, hsign_lift3, mul_one, hsign_lift4]
    simp only [Units.val_mul, Int.cast_mul, hsign_flip3, Fin.prod_univ_five, d0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      show (0 : ℤ) ≠ -1 by decide]
    have hG_pair : ∀ k : Fin 3,
        (Gmat * n0G) ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairL ⟨k.1, by omega⟩))
                     ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairR ⟨k.1, by omega⟩)) =
        if ε k then 1 else -1 := by
      intro k
      rw [← hmk_factor]
      have hargL : (mkPerm (π₃, ε, π₄)) (pairL ⟨k.1, by omega⟩) =
          σ₀ ⟨2 * (π₃ k).1 + (if ε k then 1 else 0), by have := (π₃ k).2; split_ifs <;> omega⟩ := by
        simp only [mkPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, pairL]
        apply congr_arg σ₀
        rw [dif_pos (show 2 * k.1 < 6 by omega)]
        apply Fin.ext; dsimp only
        have hk : (⟨2 * k.1 / 2, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
        have hm : ¬(2 * k.1 % 2 = 1) := by omega
        rw [hk]; simp [hm]
      have hargR : (mkPerm (π₃, ε, π₄)) (pairR ⟨k.1, by omega⟩) =
          σ₀ ⟨2 * (π₃ k).1 + (if !ε k then 1 else 0), by have := (π₃ k).2; split_ifs <;> omega⟩ := by
        simp only [mkPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, pairR]
        apply congr_arg σ₀
        rw [dif_pos (show 2 * k.1 + 1 < 6 by omega)]
        apply Fin.ext; dsimp only
        have hk : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin 3) = k := Fin.ext (by dsimp; omega)
        have hm : (2 * k.1 + 1) % 2 = 1 := by omega
        rw [hk]; simp [hm]
      rw [hargL, hargR]
      have hG_val : ∀ j : Fin 3, (Gmat * n0G) (σ₀ ⟨2 * j.1, by omega⟩) (σ₀ ⟨2 * j.1 + 1, by omega⟩) = -1 := by
        intro j; fin_cases j <;> simp [σ₀, σ₀_fun, hGn0]
      have hG_val' : ∀ j : Fin 3, (Gmat * n0G) (σ₀ ⟨2 * j.1 + 1, by omega⟩) (σ₀ ⟨2 * j.1, by omega⟩) = 1 := by
        intro j; fin_cases j <;> simp [σ₀, σ₀_fun, hGn0]
      cases hbk : ε k <;> simp only [hbk, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
      · exact hG_val (π₃ k)
      · exact hG_val' (π₃ k)
    have hA_idx : ∀ m : Fin 4, (σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) ⟨6 + m.1, by omega⟩ = rem4 (π₄ m) := by
      intro m; rw [← hmk_factor]
      simp only [mkPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, dif_neg (show ¬(6 + m.1 < 6) by omega)]
      have harg : (⟨6 + (π₄ ⟨6 + m.1 - 6, by omega⟩).1, by omega⟩ : Fin 10) = ⟨6 + (π₄ m).1, by omega⟩ := by
        apply Fin.ext; dsimp only
        have hm : (⟨6 + m.1 - 6, by omega⟩ : Fin 4) = m := Fin.ext (by dsimp; omega)
        rw [hm]
      rw [harg]
      have hA_val : ∀ q : Fin 4, σ₀ ⟨6 + q.1, by omega⟩ = rem4 q := by
        intro q; fin_cases q <;> rfl
      exact hA_val (π₄ m)
    have hg0 : (Gmat * n0G) ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairL 0))
        ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairR 0)) = if ε 0 then 1 else -1 := hG_pair 0
    have hg1 : (Gmat * n0G) ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairL 1))
        ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairR 1)) = if ε 1 then 1 else -1 := hG_pair 1
    have hg2 : (Gmat * n0G) ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairL 2))
        ((σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairR 2)) = if ε 2 then 1 else -1 := hG_pair 2
    have ha0 : (σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairL 3) = rem4 (π₄ 0) := hA_idx 0
    have ha1 : (σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairR 3) = rem4 (π₄ 1) := hA_idx 1
    have ha2 : (σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairL 4) = rem4 (π₄ 2) := hA_idx 2
    have ha3 : (σ₀ * lift3 π₃ * flip3 ε * lift4 π₄) (pairR 4) = rem4 (π₄ 3) := hA_idx 3
    rw [hg0, hg1, hg2, ha0, ha1, ha2, ha3]
    cases ε 0 <;> cases ε 1 <;> cases ε 2 <;> simp <;> ring
  simp_rw [Fintype.sum_prod_type]
  simp_rw [hterm_p]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Nat.factorial, nsmul_eq_mul]
  have hfactor : -(Equiv.Perm.sign σ₀ : ℂ) * ∑ x : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign x : ℂ) * (A (rem4 (x 0)) (rem4 (x 1)) * A (rem4 (x 2)) (rem4 (x 3))) =
      -(Equiv.Perm.sign σ₀ : ℂ) * (8 * (A 0 3 * A 6 8 - A 0 6 * A 3 8 + A 0 8 * A 3 6)) := by
    rw [pfaffian4_eval A hA_sk]
  have hmul_sum : ∑ x : Equiv.Perm (Fin 4), -(Equiv.Perm.sign σ₀ : ℂ) * (Equiv.Perm.sign x : ℂ) *
      (A (rem4 (x 0)) (rem4 (x 1)) * A (rem4 (x 2)) (rem4 (x 3))) =
      -(Equiv.Perm.sign σ₀ : ℂ) * ∑ x : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign x : ℂ) * (A (rem4 (x 0)) (rem4 (x 1)) * A (rem4 (x 2)) (rem4 (x 3))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hmul_sum, hfactor]
  have hsgn_sq : ((Equiv.Perm.sign σ₀ : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
  linear_combination (A 0 3 * A 6 8 - A 0 6 * A 3 8 + A 0 8 * A 3 6) ^ 2 * hsgn_sq

/-- Exact formula for `invP` at any `y : spaceXO n0` with `y.1 (-1) = n0` (up to sign `±1`). -/
lemma invP_at_n0_sq (y : spaceXO n0) (hy : y.1 (-1) = n0) :
    (invP.1 y) ^ 2 = (toA (y.1 0) 0 3 * toA (y.1 0) 6 8 - toA (y.1 0) 0 6 * toA (y.1 0) 3 8 +
      toA (y.1 0) 0 8 * toA (y.1 0) 3 6) ^ 2 := by
  set A := toA (y.1 0)
  have hUdet : (Umat * Gmat).det = 1 := by rw [Matrix.det_mul, Umat_det, Gmat_det, mul_one]
  have hUT : (Umat * Gmat)ᵀ = Gmat * Umatᵀ := by rw [Matrix.transpose_mul, Gmat_symm]
  have heval_pf : invP.1 y = (3840 : ℂ)⁻¹ * ∑ d ∈ degTuplesNeg3, ∑ σ : Equiv.Perm (Fin 10),
      (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 5,
        (if d k = -1 then Gmat * n0G else toA (y.1 (d k))) (σ (pairL k)) (σ (pairR k)) := by
    have heval_smul : ∀ (c : ℂ) (Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ),
        evalCoord n0 (c • Q) y = c * evalCoord n0 Q y := fun c Q => by
      rw [evalCoord, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]; rfl
    have heval_sum : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ),
        evalCoord n0 (∑ a ∈ s, f a) y = ∑ a ∈ s, evalCoord n0 (f a) y :=
      fun s f => by simp [evalCoord, map_sum]
    have heval_prod : ∀ {α : Type} (s : Finset α) (f : α → MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ),
        evalCoord n0 (∏ a ∈ s, f a) y = ∏ a ∈ s, evalCoord n0 (f a) y :=
      fun s f => by simp [evalCoord, map_prod]
    change evalCoord n0 P_pf3 y = _
    unfold P_pf3
    rw [heval_smul]
    congr 1
    rw [evalCoord, map_sum]
    apply Finset.sum_congr rfl; intro d _
    rw [map_sum]
    have hM : ∀ k : Fin 5, (y.1 (d k)).1 =
        (Umat * Gmat) * (if d k = -1 then Gmat * n0G else toA (y.1 (d k))) * (Umat * Gmat)ᵀ := by
      intro k; rw [hUT]; split_ifs with hk
      · rw [hk, hy]; exact n0_eq_UG
      · exact x_eq_UG_toA (y.1 (d k))
    have hcongr := pfaffian_congr (Umat * Gmat) (fun k => if d k = -1 then Gmat * n0G else toA (y.1 (d k)))
    rw [hUdet, one_mul] at hcongr
    rw [← hcongr]
    apply Finset.sum_congr rfl; intro σ _
    change evalCoord n0 ((Equiv.Perm.sign σ : ℂ) • ∏ k : Fin 5, Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y = _
    rw [heval_smul, evalCoord, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro k _
    change evalCoord n0 (Xvar (σ (pairL k)) (σ (pairR k)) (d k)) y = _
    rw [evalCoord_Xvar, hM k]
  -- Explicit formula for Gn0 = Gmat * n0G
  have hGn0 : ∀ a b : Fin 10, (Gmat * n0G) a b =
      if (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 5) ∨ (a = 7 ∧ b = 9) then (-1 : ℂ)
      else if (a = 2 ∧ b = 1) ∨ (a = 5 ∧ b = 4) ∨ (a = 9 ∧ b = 7) then (1 : ℂ)
      else 0 := by
    have hdec : ∀ a b : Fin 10, zMatMul GmatZ n0GZ a b =
        if (a = 1 ∧ b = 2) ∨ (a = 4 ∧ b = 5) ∨ (a = 7 ∧ b = 9) then (-1, 0)
        else if (a = 2 ∧ b = 1) ∨ (a = 5 ∧ b = 4) ∨ (a = 9 ∧ b = 7) then (1, 0)
        else (0, 0) := by decide
    intro a b
    rw [Gmat, n0G, toCMat_mul, toCMat, Matrix.of_apply, hdec a b]
    split_ifs <;> simp [toC]
  -- Support of Gn0 is S6 = {1, 2, 4, 5, 7, 9} (card 6!)
  let S6 : Finset (Fin 10) := {1, 2, 4, 5, 7, 9}
  have hGn0_supp : ∀ a b : Fin 10, (Gmat * n0G) a b ≠ 0 → a ∈ S6 ∧ b ∈ S6 := by
    intro a b hne
    rw [hGn0 a b] at hne
    split_ifs at hne with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S6]
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S6]
    · exact absurd rfl hne
  -- Any d ∈ degTuplesNeg3 with ≥ 4 entries equal to -1 gives 0!
  let D32 : Finset (Fin 5 → ℤ) := degTuplesNeg3.filter (fun d => (Finset.univ.filter (fun k : Fin 5 => d k = -1)).card = 3)
  have hD32_eq : ∀ d ∈ degTuplesNeg3, d ∉ D32 →
      ∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 5,
        (if d k = -1 then Gmat * n0G else toA (y.1 (d k))) (σ (pairL k)) (σ (pairR k)) = 0 := by
    intro d hd hnot
    have hcard4 : 4 ≤ (Finset.univ.filter (fun k : Fin 5 => d k = -1)).card := by
      have hd' := hd
      simp only [degTuplesNeg3, Finset.mem_filter, Fintype.mem_piFinset] at hd'
      have hne3 : (Finset.univ.filter (fun k : Fin 5 => d k = -1)).card ≠ 3 :=
        fun h3 => hnot (Finset.mem_filter.mpr ⟨hd, h3⟩)
      -- Since d k ∈ {-1, 0, 1} and ∑ d k = -3, at least 3 entries are -1!
      have hge3 : 3 ≤ (Finset.univ.filter (fun k : Fin 5 => d k = -1)).card := by
        by_contra hlt; push Not at hlt
        have hsum_ge : -2 ≤ ∑ k : Fin 5, d k := by
          have h1 : ∑ k : Fin 5, d k = ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => d k = -1), d k +
              ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => d k ≠ -1), d k :=
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 5 => d k = -1) d).symm
          have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => d k = -1), d k =
              -((Finset.univ.filter (fun k : Fin 5 => d k = -1)).card : ℤ) := by
            have hcon : ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => d k = -1), d k =
                ∑ _k ∈ Finset.univ.filter (fun k : Fin 5 => d k = -1), (-1 : ℤ) :=
              Finset.sum_congr rfl (fun k hk => (Finset.mem_filter.mp hk).2)
            rw [hcon]; simp
          have h3 : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => d k ≠ -1), d k :=
            Finset.sum_nonneg fun k hk => by
              have hm := hd'.1 k; have hne := (Finset.mem_filter.mp hk).2; simp at hm; omega
          omega
        omega
      omega
    apply Finset.sum_eq_zero; intro σ _
    suffices h0 : ∏ k : Fin 5, (if d k = -1 then Gmat * n0G else toA (y.1 (d k))) (σ (pairL k)) (σ (pairR k)) = 0 by
      rw [h0, mul_zero]
    by_contra hne0
    have hne0' : ∏ k : Fin 5, (if d k = -1 then Gmat * n0G else toA (y.1 (d k))) (σ (pairL k)) (σ (pairR k)) ≠ 0 := hne0
    rw [Finset.prod_ne_zero_iff] at hne0'
    -- Image of the ≥ 4 pairs under σ gives ≥ 8 elements in S6 (which has card 6!), contradiction!
    let K := Finset.univ.filter (fun k : Fin 5 => d k = -1)
    let img := K.biUnion (fun k => ({σ (pairL k), σ (pairR k)} : Finset (Fin 10)))
    have himg_sub : img ⊆ S6 := by
      intro x hx
      simp only [img, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hx
      obtain ⟨k, hk, hxk⟩ := hx
      have hdk : d k = -1 := (Finset.mem_filter.mp hk).2
      have hne := hne0' k (Finset.mem_univ k)
      rw [if_pos hdk] at hne
      have hs := hGn0_supp _ _ hne
      rcases hxk with rfl | rfl <;> [exact hs.1; exact hs.2]
    have himg_card : img.card = 2 * K.card := by
      rw [Finset.card_biUnion]
      · have h2 : ∀ k ∈ K, ({σ (pairL k), σ (pairR k)} : Finset (Fin 10)).card = 2 := fun k _ => by
          rw [Finset.card_pair]; intro h; have := σ.injective h
          simp [pairL, pairR, Fin.ext_iff] at this
        rw [Finset.sum_congr rfl h2]
        simp only [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
          (have := σ.injective h; simp [pairL, pairR, Fin.ext_iff] at this;
           exact hne (Fin.ext (by omega)))
    have hle : img.card ≤ S6.card := Finset.card_le_card himg_sub
    have hS6 : S6.card = 6 := by decide
    dsimp only [K] at himg_card
    omega
  -- Every d ∈ D32 has 3 entries = -1 and 2 entries = 0, and gives the SAME sum as d0 = ![-1,-1,-1,0,0]!
  let d0 : Fin 5 → ℤ := ![-1, -1, -1, 0, 0]
  have hD32_same : ∀ d ∈ D32,
      (∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 5,
        (if d k = -1 then Gmat * n0G else toA (y.1 (d k))) (σ (pairL k)) (σ (pairR k))) =
      (∑ σ : Equiv.Perm (Fin 10), (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin 5,
        (if d0 k = -1 then Gmat * n0G else toA (y.1 (d0 k))) (σ (pairL k)) (σ (pairR k))) := by
    intro d hd
    have hdk : ∀ k : Fin 5, d k = -1 ∨ d k = 0 := by
      simp only [D32, degTuplesNeg3, Finset.mem_filter, Fintype.mem_piFinset] at hd
      intro k
      have hm := hd.1.1 k; simp at hm
      rcases hm with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hsum_ge : -2 ≤ ∑ i : Fin 5, d i := by
          have h1 : ∑ i : Fin 5, d i = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => d i = -1), d i +
              ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => d i ≠ -1), d i :=
            (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => d i = -1) d).symm
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => d i = -1), d i = -3 := by
            have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => d i = -1), d i =
                ∑ _i ∈ Finset.univ.filter (fun i : Fin 5 => d i = -1), (-1 : ℤ) :=
              Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
            rw [hcon]; simp [hd.2]
          have hk_mem : k ∈ Finset.univ.filter (fun i : Fin 5 => d i ≠ -1) := by simp [h]
          have h3 : 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => d i ≠ -1), d i := by
            rw [← Finset.add_sum_erase _ _ hk_mem, h]
            have hnn : 0 ≤ ∑ i ∈ (Finset.univ.filter (fun i : Fin 5 => d i ≠ -1)).erase k, d i :=
              Finset.sum_nonneg fun i hi => by
                have hm' := hd.1.1 i; have hne' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
                simp at hm'; omega
            omega
          rw [h1, h2]; omega
        have := hd.1.2; omega
    -- There exists a permutation π : Equiv.Perm (Fin 5) with d ∘ π = d0!
    have hex_perm : ∃ π : Equiv.Perm (Fin 5), ∀ k, d (π k) = d0 k := by
      let S := Finset.univ.filter (fun k : Fin 5 => d k = -1)
      have hSc : S.card = 3 := (Finset.mem_filter.mp hd).2
      let T := Finset.univ.filter (fun k : Fin 5 => d0 k = -1)
      have hTc : T.card = 3 := by decide
      have eS : T ≃ S := Fintype.equivOfCardEq (by simp [hSc, hTc])
      have eSc : (Tᶜ : Finset (Fin 5)) ≃ (Sᶜ : Finset (Fin 5)) :=
        Fintype.equivOfCardEq (by simp [Finset.card_compl, hSc, hTc])
      let π : Equiv.Perm (Fin 5) :=
        { toFun := fun k => if hk : k ∈ T then (eS ⟨k, hk⟩).1 else (eSc ⟨k, Finset.mem_compl.mpr hk⟩).1
          invFun := fun k => if hk : k ∈ S then (eS.symm ⟨k, hk⟩).1 else (eSc.symm ⟨k, Finset.mem_compl.mpr hk⟩).1
          left_inv := fun k => by
            dsimp only; split_ifs with h1 h2 h3
            · simp
            · exact absurd (eS ⟨k, h1⟩).2 h2
            · exact absurd h3 (Finset.mem_compl.mp (eSc ⟨k, Finset.mem_compl.mpr h1⟩).2)
            · simp
          right_inv := fun k => by
            dsimp only; split_ifs with h1 h2 h3
            · simp
            · exact absurd (eS.symm ⟨k, h1⟩).2 h2
            · exact absurd h3 (Finset.mem_compl.mp (eSc.symm ⟨k, Finset.mem_compl.mpr h1⟩).2)
            · simp }
      refine ⟨π, fun k => ?_⟩
      dsimp only [π, Equiv.coe_fn_mk]
      split_ifs with hk
      · have h1 : d (eS ⟨k, hk⟩).1 = -1 := (Finset.mem_filter.mp (eS ⟨k, hk⟩).2).2
        have h2 : d0 k = -1 := (Finset.mem_filter.mp hk).2
        rw [h1, h2]
      · have h1' : d (eSc ⟨k, Finset.mem_compl.mpr hk⟩).1 = 0 := by
          have hmem := (eSc ⟨k, Finset.mem_compl.mpr hk⟩).2
          simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact (hdk _).resolve_left hmem
        have h2 : d0 k = 0 := by fin_cases k <;> simp [d0, T] at hk ⊢
        rw [h1', h2]
    obtain ⟨π, hπ⟩ := hex_perm
    refine Finset.sum_bij (fun σ _ => σ * liftPerm5 π) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun σ _ => ⟨σ * (liftPerm5 π)⁻¹, Finset.mem_univ _, by simp⟩) ?_
    intro σ _
    rw [map_mul, sign_liftPerm5, mul_one]
    congr 1
    rw [← Equiv.prod_comp π]
    apply Finset.prod_congr rfl; intro k _
    simp only [Equiv.Perm.mul_apply, liftPerm5_pairL, liftPerm5_pairR, hπ k]
  have hD32_card : D32.card = 10 := by decide
  rw [heval_pf, ← Finset.sum_subset (Finset.filter_subset _ degTuplesNeg3) hD32_eq]
  rw [Finset.sum_congr rfl (fun d hd => hD32_same d hd), Finset.sum_const, hD32_card, nsmul_eq_mul]
  have hA_eq : ∀ k : Fin 5, (if d0 k = -1 then Gmat * n0G else toA (y.1 (d0 k))) =
      (if d0 k = -1 then Gmat * n0G else A) := by
    intro k; fin_cases k <;> rfl
  simp_rw [hA_eq]
  exact pfaffian_d0_sq A (toA_entry_skew (y.1 0)) hGn0

/-- The fundamental algebraic relation `(3 c - 2 a b)^2 + 384 b p^2 = 0` holds in `invariantSubringNeg n0`! -/
lemma main_relation :
    ((3 : ℂ) • invC - (2 : ℂ) • (invA * invB)) ^ 2 + (384 : ℂ) • (invB * invP ^ 2) = 0 := by
  apply Subtype.ext; funext y
  change ((3 : ℂ) * invC.1 y - (2 : ℂ) * (invA.1 y * invB.1 y)) ^ 2 +
    (384 : ℂ) * (invB.1 y * (invP.1 y) ^ 2) = 0
  -- First prove at any y' with y'.1 (-1) = n0
  have hat_n0 : ∀ y' : spaceXO n0, y'.1 (-1) = n0 →
      ((3 : ℂ) * invC.1 y' - (2 : ℂ) * (invA.1 y' * invB.1 y')) ^ 2 +
      (384 : ℂ) * (invB.1 y' * (invP.1 y') ^ 2) = 0 := by
    intro y' hy'
    rw [invA_at_n0 y' hy', invB_at_n0 y' hy', invC_at_n0 y' hy', invP_at_n0_sq y' hy']
    ring
  -- Second, prove at any y' with y'.1 (-1) ∈ nilpotentOrbit n0 using adjGroup-invariance!
  have hat_orbit : ∀ y' : spaceXO n0, y'.1 (-1) ∈ nilpotentOrbit n0 →
      ((3 : ℂ) * invC.1 y' - (2 : ℂ) * (invA.1 y' * invB.1 y')) ^ 2 +
      (384 : ℂ) * (invB.1 y' * (invP.1 y') ^ 2) = 0 := by
    intro y' ⟨φ, hφ, hφn0⟩
    have hinv_A : invA.1 (actXO φ⁻¹ (Subgroup.inv_mem _ hφ) y') = invA.1 y' :=
      isLoopInvariant_adjGroup_inv ⟨(matPowPoly 2 (-1)).trace, fun _ => rfl,
        fun z x => lieDerivAt_trace_matPowPoly z 2 (-1) x⟩ (Subgroup.inv_mem _ hφ) y'
    have hinv_B : invB.1 (actXO φ⁻¹ (Subgroup.inv_mem _ hφ) y') = invB.1 y' :=
      isLoopInvariant_adjGroup_inv ⟨(matPowPoly 6 (-4)).trace, fun _ => rfl,
        fun z x => lieDerivAt_trace_matPowPoly z 6 (-4) x⟩ (Subgroup.inv_mem _ hφ) y'
    have hinv_C : invC.1 (actXO φ⁻¹ (Subgroup.inv_mem _ hφ) y') = invC.1 y' :=
      isLoopInvariant_adjGroup_inv ⟨(matPowPoly 8 (-5)).trace, fun _ => rfl,
        fun z x => lieDerivAt_trace_matPowPoly z 8 (-5) x⟩ (Subgroup.inv_mem _ hφ) y'
    have hinv_P : invP.1 (actXO φ⁻¹ (Subgroup.inv_mem _ hφ) y') = invP.1 y' :=
      isLoopInvariant_adjGroup_inv ⟨P_pf3, fun _ => rfl, lieDerivAt_P_pf3⟩ (Subgroup.inv_mem _ hφ) y'
    rw [← hinv_A, ← hinv_B, ← hinv_C, ← hinv_P]
    apply hat_n0
    change φ⁻¹ (y'.1 (-1)) = n0
    rw [← hφn0]; simp
  -- Third, extend to zariskiClosure (nilpotentOrbit n0)!
  have heval_rel : ∀ (fA fB fC fP : spaceXO n0 → ℂ) (PA PB PC PP : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ),
      (∀ x, evalCoord n0 PA x = fA x) → (∀ x, evalCoord n0 PB x = fB x) →
      (∀ x, evalCoord n0 PC x = fC x) → (∀ x, evalCoord n0 PP x = fP x) →
      ∃ P_rel : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ,
        ∀ x : spaceXO n0, evalCoord n0 P_rel x =
          ((3 : ℂ) * fC x - (2 : ℂ) * (fA x * fB x)) ^ 2 +
          (384 : ℂ) * (fB x * (fP x) ^ 2) := by
    intro fA fB fC fP PA PB PC PP hA hB hC hP
    refine ⟨((3 : ℂ) • PC - (2 : ℂ) • (PA * PB)) ^ 2 + (384 : ℂ) • (PB * PP ^ 2), fun x => ?_⟩
    have hsmul : ∀ (c : ℂ) (Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ),
        evalCoord n0 (c • Q) x = c * evalCoord n0 Q x := fun c Q => by
      rw [evalCoord, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]; rfl
    have hadd : ∀ P Q, evalCoord n0 (P + Q) x = evalCoord n0 P x + evalCoord n0 Q x := fun P Q => map_add _ P Q
    have hsub : ∀ P Q, evalCoord n0 (P - Q) x = evalCoord n0 P x - evalCoord n0 Q x := fun P Q => map_sub _ P Q
    have hmul : ∀ P Q, evalCoord n0 (P * Q) x = evalCoord n0 P x * evalCoord n0 Q x := fun P Q => map_mul _ P Q
    have hpow : ∀ P (k : ℕ), evalCoord n0 (P ^ k) x = (evalCoord n0 P x) ^ k := fun P k => map_pow _ P k
    rw [hadd, hpow, hsub, hsmul, hsmul, hmul, hsmul, hmul, hpow, hA, hB, hC, hP]
  obtain ⟨P_rel, hPrel_eval⟩ := heval_rel invA.1 invB.1 invC.1 invP.1
    (matPowPoly 2 (-1)).trace (matPowPoly 6 (-4)).trace (matPowPoly 8 (-5)).trace P_pf3
    (fun _ => by unfold invA trInv; rfl)
    (fun _ => by unfold invB trInv; rfl)
    (fun _ => by unfold invC trInv; rfl)
    (fun _ => by unfold invP; rfl)
  rw [← hPrel_eval y]
  -- Fix y.1 i for i ≠ -1, and view n ↦ evalCoord n0 P_rel (update y (-1) n) as a polynomial function on so10!
  have hpoly_all : ∀ Q : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ,
      (fun n : so10 => MvPolynomial.eval (fun v => v.1 (if v.2 = -1 then n else y.1 v.2)) Q) ∈ polyFunctions so10 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      convert Subalgebra.algebraMap_mem (polyFunctions so10) c using 1
      funext n; simp
    | add p q ihp ihq =>
      have : (fun n => MvPolynomial.eval (fun v => v.1 (if v.2 = -1 then n else y.1 v.2)) (p + q)) =
          (fun n => MvPolynomial.eval (fun v => v.1 (if v.2 = -1 then n else y.1 v.2)) p) +
          (fun n => MvPolynomial.eval (fun v => v.1 (if v.2 = -1 then n else y.1 v.2)) q) := by
        funext n; simp
      rw [this]; exact Subalgebra.add_mem _ ihp ihq
    | mul_X p v ih =>
      have : (fun n => MvPolynomial.eval (fun v' => v'.1 (if v'.2 = -1 then n else y.1 v'.2)) (p * MvPolynomial.X v)) =
          (fun n => MvPolynomial.eval (fun v' => v'.1 (if v'.2 = -1 then n else y.1 v'.2)) p) *
          (fun n => v.1 (if v.2 = -1 then n else y.1 v.2)) := by
        funext n; simp
      rw [this]; apply Subalgebra.mul_mem _ ih
      by_cases hv : v.2 = -1
      · simp only [hv, ↓reduceIte]; exact Algebra.subset_adjoin ⟨v.1, rfl⟩
      · simp only [hv, ↓reduceIte]; exact Subalgebra.algebraMap_mem _ (v.1 (y.1 v.2))
  let f : so10 → ℂ := fun n => MvPolynomial.eval (fun v => v.1 (if v.2 = -1 then n else y.1 v.2)) P_rel
  have hf_poly : f ∈ polyFunctions so10 := hpoly_all P_rel
  have hf_van : ∀ s ∈ nilpotentOrbit n0, f s = 0 := by
    intro s hs
    let y' : spaceXO n0 := ⟨fun i => if i = -1 then s else y.1 i,
      ⟨fun i hi => by dsimp only; rw [if_neg (by omega)]; exact y.2.1 i hi,
       by simp only [↓reduceIte]; intro g _ hg; exact hg s hs⟩⟩
    have h1 : f s = evalCoord n0 P_rel y' := rfl
    rw [h1, hPrel_eval y']
    exact hat_orbit y' (by simpa [y'] using hs)
  have hy_eq : evalCoord n0 P_rel y = f (y.1 (-1)) := by
    have hfun : (fun v : Module.Dual ℂ so10 × ℤ => v.1 (y.1 v.2)) =
        (fun v : Module.Dual ℂ so10 × ℤ => v.1 (if v.2 = -1 then y.1 (-1) else y.1 v.2)) := by
      funext v; split_ifs with hv
      · rw [hv]
      · rfl
    exact congr_fun (congr_arg (fun g => (MvPolynomial.eval g : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ → ℂ)) hfun) P_rel
  rw [hy_eq]
  exact y.2.2 f hf_poly hf_van

/-! ### Section 7: UFD contradiction, 8-element `W(D₅)` witness, and `OMA.disproof` -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/800dd51acb15e5045ddd1a1ebfecebc90bb879f1/proofs/mo-261719.lean#L19-L27 (via LTS Wiki)
lemma ufm_mvPolynomial (n : ℕ) : UniqueFactorizationMonoid (MvPolynomial (Fin n) ℂ) := by
  induction n with
  | zero =>
    exact MulEquiv.uniqueFactorizationMonoid
      (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm.toRingEquiv.toMulEquiv inferInstance
  | succ n ih =>
    have : UniqueFactorizationMonoid (MvPolynomial (Fin n) ℂ) := ih
    exact MulEquiv.uniqueFactorizationMonoid
      (MvPolynomial.finSuccEquiv ℂ n).symm.toRingEquiv.toMulEquiv inferInstance

/-- In a UFD integral domain, `p^2 ∣ f^2` implies `p ∣ f`. -/
lemma dvd_of_sq_dvd_sq {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {p f : R} (hdvd : p ^ 2 ∣ f ^ 2) : p ∣ f := by
  by_cases hp : p = 0
  · subst hp; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_dvd_iff] at hdvd
    exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hdvd ▸ dvd_refl (0 : R)
  · obtain ⟨s, hs_prime, hs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
    suffices h : ∀ (n : ℕ) (s : Multiset R), s.card = n →
        (∀ q ∈ s, Prime q) → ∀ (f : R), s.prod ^ 2 ∣ f ^ 2 → s.prod ∣ f by
      have h1 : s.prod ^ 2 ∣ f ^ 2 := dvd_trans (pow_dvd_pow_of_dvd hs_assoc.dvd 2) hdvd
      exact dvd_trans hs_assoc.symm.dvd (h s.card s rfl hs_prime f h1)
    intro n
    induction n with
    | zero =>
      intro s hcard _ f _
      rw [Multiset.card_eq_zero.mp hcard, Multiset.prod_zero]
      exact one_dvd f
    | succ n ih =>
      intro s hcard hpr f hsq
      classical
      obtain ⟨q, hq_mem⟩ := Multiset.exists_mem_of_ne_zero (s := s) (by intro h0; rw [h0, Multiset.card_zero] at hcard; exact Nat.zero_ne_add_one n hcard)
      let t := s.erase q
      have hs_eq : s = q ::ₘ t := (Multiset.cons_erase hq_mem).symm
      rw [hs_eq] at hcard hpr hsq ⊢
      have hq_prime : Prime q := hpr q (Multiset.mem_cons_self q t)
      rw [Multiset.prod_cons, mul_pow] at hsq
      have hq_dvd_f2 : q ∣ f ^ 2 := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self q (by norm_num)) _) hsq
      have hq_dvd_f : q ∣ f := hq_prime.dvd_of_dvd_pow hq_dvd_f2
      obtain ⟨f', rfl⟩ := hq_dvd_f
      rw [mul_pow] at hsq
      have ht_sq : t.prod ^ 2 ∣ f' ^ 2 :=
        (mul_dvd_mul_iff_left (pow_ne_zero 2 hq_prime.ne_zero)).mp hsq
      have ht_card : t.card = n := by rw [Multiset.card_cons] at hcard; omega
      have ht_dvd : t.prod ∣ f' := ih t ht_card (fun r hr => hpr r (Multiset.mem_cons_of_mem hr)) f' ht_sq
      rw [Multiset.prod_cons]
      exact mul_dvd_mul_left q ht_dvd

/-- Helper point `y(n, x) = n/t + x ∈ spaceXO n0` for `n ∈ nilpotentOrbit n0`. -/
def ptXO (n : so10) (hn : n ∈ nilpotentOrbit n0) (x : so10) : spaceXO n0 :=
  ⟨fun i => if i = -1 then n else if i = 0 then x else 0,
    ⟨fun i hi => by dsimp only; rw [if_neg (by omega), if_neg (by omega)],
     by simp only [↓reduceIte]; intro f _ hf; exact hf n hn⟩⟩

lemma n0_mem_orbit : n0 ∈ nilpotentOrbit n0 := ⟨1, Subgroup.one_mem _, rfl⟩

/-- Test element `x_test ∈ so10` with `toA x_test = E 0 3 + E 6 8`. -/
def xTest : so10 :=
  ⟨Umat * (Gmat * (E 0 3 + E 6 8).1) * (Gmat * Umatᵀ), by
    change (Umat * (Gmat * (E 0 3 + E 6 8).1) * (Gmat * Umatᵀ))ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Gmat_symm, (E 0 3 + E 6 8).2]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]⟩

lemma toA_xTest : toA xTest = (E 0 3 + E 6 8).1 := by
  have h1 : Umatᵀ * Umat = Gmat := Umat_transpose_mul
  simp only [toA, xTest]
  calc Umatᵀ * (Umat * (Gmat * (E 0 3 + E 6 8).1) * (Gmat * Umatᵀ)) * Umat
      = (Umatᵀ * Umat) * Gmat * (E 0 3 + E 6 8).1 * Gmat * (Umatᵀ * Umat) := by simp only [Matrix.mul_assoc]
    _ = (Gmat * Gmat) * (E 0 3 + E 6 8).1 * (Gmat * Gmat) := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = (E 0 3 + E 6 8).1 := by rw [Gmat_sq, Matrix.one_mul, Matrix.mul_one]

lemma invP_ne_zero : invP ≠ 0 := by
  intro h0
  have hev : invP.1 (ptXO n0 n0_mem_orbit xTest) = 0 := congr_fun (congr_arg Subtype.val h0) _
  have hsq := invP_at_n0_sq (ptXO n0 n0_mem_orbit xTest) (by simp [ptXO])
  have hx0 : (ptXO n0 n0_mem_orbit xTest).1 0 = xTest := by simp [ptXO]
  rw [hev, hx0, toA_xTest] at hsq
  simp [E_apply] at hsq

/-- Every element of `invariantSubringNeg n0` is loop-invariant. -/
lemma mem_invariantSubringNeg_isLoopInvariant (q : invariantSubringNeg n0) :
    IsLoopInvariant n0 q.1 := by
  rcases q with ⟨f, hf⟩
  induction hf using Algebra.adjoin_induction with
  | mem g hg => exact hg.1
  | algebraMap c =>
    refine ⟨MvPolynomial.C c, fun _ => by simp [evalCoord], fun z y => lieDerivAt_C z c y⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hE₁, hD₁⟩ := ih₁
    obtain ⟨P₂, hE₂, hD₂⟩ := ih₂
    exact ⟨P₁ + P₂, fun y => by
      change evalCoord n0 (P₁ + P₂) y = g₁ y + g₂ y
      rw [evalCoord, map_add]; exact congrArg₂ (· + ·) (hE₁ y) (hE₂ y),
      fun z y => by rw [lieDerivAt_add, hD₁, hD₂, add_zero]⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨P₁, hE₁, hD₁⟩ := ih₁
    obtain ⟨P₂, hE₂, hD₂⟩ := ih₂
    exact ⟨P₁ * P₂, fun y => by
      change evalCoord n0 (P₁ * P₂) y = g₁ y * g₂ y
      rw [evalCoord, map_mul]; exact congrArg₂ (· * ·) (hE₁ y) (hE₂ y),
      fun z y => by rw [lieDerivAt_mul, hD₁, hD₂, mul_zero, zero_mul, add_zero]⟩

/-- The `W(D₅)` element `gSwap = diagFlip(3,4) * diagFlip(5,6) * rot90(0,3) * rot90(1,4) * rot90(2,5)`
swaps blocks `{0,1,2} ↔ {3,4,5}` and negates index `6`. -/
def gSwapMat : Matrix (Fin 10) (Fin 10) ℂ :=
  diagFlipMat 3 4 * diagFlipMat 5 6 * rot90Mat 0 3 * rot90Mat 1 4 * rot90Mat 2 5

lemma gSwapMat_eq : gSwapMat = Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 | 7, 7 | 8, 8 | 9, 9 => (1 : ℂ)
    | 6, 6 => (-1 : ℂ)
    | _, _ => 0 := by
  have h1 : diagFlipMat 3 4 = toCMat (fun i j => if i = j then (if i = 3 ∨ i = 4 then (-1, 0) else (1, 0)) else (0, 0)) := by
    ext i j; simp only [diagFlipMat, Matrix.diagonal_apply, toCMat, Matrix.of_apply]
    by_cases h : i = j <;> [ (subst h; by_cases h2 : i = 3 ∨ i = 4 <;> simp [h2, toC]); simp [h, toC] ]
  have h2 : diagFlipMat 5 6 = toCMat (fun i j => if i = j then (if i = 5 ∨ i = 6 then (-1, 0) else (1, 0)) else (0, 0)) := by
    ext i j; simp only [diagFlipMat, Matrix.diagonal_apply, toCMat, Matrix.of_apply]
    by_cases h : i = j <;> [ (subst h; by_cases h2 : i = 5 ∨ i = 6 <;> simp [h2, toC]); simp [h, toC] ]
  have hrot : ∀ a b : Fin 10, rot90Mat a b = toCMat (fun i j =>
      if i = a ∧ j = b then (1, 0) else if i = b ∧ j = a then (-1, 0)
      else if i = j ∧ i ≠ a ∧ i ≠ b then (1, 0) else (0, 0)) := fun a b => by
    ext i j; simp only [rot90Mat, toCMat, Matrix.of_apply]
    split_ifs <;> simp [toC]
  rw [gSwapMat, h1, h2, hrot 0 3, hrot 1 4, hrot 2 5, toCMat_mul, toCMat_mul, toCMat_mul, toCMat_mul]
  have hdec : ∀ i j : Fin 10,
      zMatMul (zMatMul (zMatMul (zMatMul
        (fun i j => if i = j then (if i = 3 ∨ i = 4 then (-1, 0) else (1, 0)) else (0, 0))
        (fun i j => if i = j then (if i = 5 ∨ i = 6 then (-1, 0) else (1, 0)) else (0, 0)))
        (fun i j => if i = 0 ∧ j = 3 then (1, 0) else if i = 3 ∧ j = 0 then (-1, 0) else if i = j ∧ i ≠ 0 ∧ i ≠ 3 then (1, 0) else (0, 0)))
        (fun i j => if i = 1 ∧ j = 4 then (1, 0) else if i = 4 ∧ j = 1 then (-1, 0) else if i = j ∧ i ≠ 1 ∧ i ≠ 4 then (1, 0) else (0, 0)))
        (fun i j => if i = 2 ∧ j = 5 then (1, 0) else if i = 5 ∧ j = 2 then (-1, 0) else if i = j ∧ i ≠ 2 ∧ i ≠ 5 then (1, 0) else (0, 0)) i j =
      match i.1, j.1 with
      | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 | 7, 7 | 8, 8 | 9, 9 => (1, 0)
      | 6, 6 => (-1, 0)
      | _, _ => (0, 0) := by decide
  ext i j; simp only [toCMat, Matrix.of_apply, hdec i j]
  fin_cases i <;> fin_cases j <;> simp [toC]

lemma gSwapMat_apply (a b : Fin 10) :
    gSwapMat a b = if b = (![3, 4, 5, 0, 1, 2, 6, 7, 8, 9] : Fin 10 → Fin 10) a then (if a = 6 then (-1 : ℂ) else 1) else 0 := by
  have h1 : diagFlipMat 3 4 = toCMat (fun i j => if i = j then (if i = 3 ∨ i = 4 then (-1, 0) else (1, 0)) else (0, 0)) := by
    ext i j; simp only [diagFlipMat, Matrix.diagonal_apply, toCMat, Matrix.of_apply]
    by_cases h : i = j <;> [ (subst h; by_cases h2 : i = 3 ∨ i = 4 <;> simp [h2, toC]); simp [h, toC] ]
  have h2 : diagFlipMat 5 6 = toCMat (fun i j => if i = j then (if i = 5 ∨ i = 6 then (-1, 0) else (1, 0)) else (0, 0)) := by
    ext i j; simp only [diagFlipMat, Matrix.diagonal_apply, toCMat, Matrix.of_apply]
    by_cases h : i = j <;> [ (subst h; by_cases h2 : i = 5 ∨ i = 6 <;> simp [h2, toC]); simp [h, toC] ]
  have hrot : ∀ x y : Fin 10, rot90Mat x y = toCMat (fun i j =>
      if i = x ∧ j = y then (1, 0) else if i = y ∧ j = x then (-1, 0)
      else if i = j ∧ i ≠ x ∧ i ≠ y then (1, 0) else (0, 0)) := fun x y => by
    ext i j; simp only [rot90Mat, toCMat, Matrix.of_apply]; split_ifs <;> simp [toC]
  rw [gSwapMat, h1, h2, hrot 0 3, hrot 1 4, hrot 2 5, toCMat_mul, toCMat_mul, toCMat_mul, toCMat_mul]
  have hdec : ∀ i j : Fin 10,
      zMatMul (zMatMul (zMatMul (zMatMul
        (fun i j => if i = j then (if i = 3 ∨ i = 4 then (-1, 0) else (1, 0)) else (0, 0))
        (fun i j => if i = j then (if i = 5 ∨ i = 6 then (-1, 0) else (1, 0)) else (0, 0)))
        (fun i j => if i = 0 ∧ j = 3 then (1, 0) else if i = 3 ∧ j = 0 then (-1, 0) else if i = j ∧ i ≠ 0 ∧ i ≠ 3 then (1, 0) else (0, 0)))
        (fun i j => if i = 1 ∧ j = 4 then (1, 0) else if i = 4 ∧ j = 1 then (-1, 0) else if i = j ∧ i ≠ 1 ∧ i ≠ 4 then (1, 0) else (0, 0)))
        (fun i j => if i = 2 ∧ j = 5 then (1, 0) else if i = 5 ∧ j = 2 then (-1, 0) else if i = j ∧ i ≠ 2 ∧ i ≠ 5 then (1, 0) else (0, 0)) i j =
      if j = (![3, 4, 5, 0, 1, 2, 6, 7, 8, 9] : Fin 10 → Fin 10) i then (if i = 6 then (-1, 0) else (1, 0)) else (0, 0) := by decide
  simp only [toCMat, Matrix.of_apply, hdec a b]
  split_ifs <;> simp [toC]

lemma gSwapMat_orth : gSwapMatᵀ * gSwapMat = 1 ∧ gSwapMat * gSwapMatᵀ = 1 := by
  let gZ : Fin 10 → Fin 10 → ℤ × ℤ := fun i j =>
    match i.1, j.1 with
    | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 | 7, 7 | 8, 8 | 9, 9 => (1, 0)
    | 6, 6 => (-1, 0)
    | _, _ => (0, 0)
  have hgZ : gSwapMat = toCMat gZ := by
    rw [gSwapMat_eq]; ext i j; simp only [toCMat, Matrix.of_apply, gZ]
    fin_cases i <;> fin_cases j <;> simp [toC]
  have h1 : gSwapMatᵀ = gSwapMat := by
    rw [hgZ, toCMat_transpose]; apply zMat_decide_eq; decide
  have h2 : gSwapMat * gSwapMat = 1 := by
    rw [hgZ, toCMat_mul]; ext i j
    have hdec : ∀ a b : Fin 10, zMatMul gZ gZ a b = if a = b then (1, 0) else (0, 0) := by decide
    simp only [toCMat, Matrix.of_apply, hdec i j, Matrix.one_apply]
    split_ifs <;> simp [toC]
  rw [h1]; exact ⟨h2, h2⟩

lemma gSwapMat_mem_adjGroup :
    conjEquiv gSwapMat gSwapMat_orth.1 gSwapMat_orth.2 ∈ adjGroup so10 := by
  have h1 := diagFlipMat_mem_adjGroup (show (3 : Fin 10) ≠ 4 by decide)
  have h2 := diagFlipMat_mem_adjGroup (show (5 : Fin 10) ≠ 6 by decide)
  have h3 := rot90Mat_mem_adjGroup (show (0 : Fin 10) ≠ 3 by decide)
  have h4 := rot90Mat_mem_adjGroup (show (1 : Fin 10) ≠ 4 by decide)
  have h5 := rot90Mat_mem_adjGroup (show (2 : Fin 10) ≠ 5 by decide)
  have hprod := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h3) h4) h5
  rw [conjEquiv_mul, conjEquiv_mul, conjEquiv_mul, conjEquiv_mul] at hprod
  exact hprod

set_option maxHeartbeats 800000 in
private lemma wd5_witness (Q : so10 → ℂ) (ε : ℂ) (hε_ne : ε ≠ 0)
    (hQ_conj : ∀ (φ : so10 ≃ₗ[ℂ] so10) (_ : φ ∈ adjGroup so10),
      Q (φ n0) = 48 * ε * toA (φ⁻¹ xTest) 0 3)
    (hQ_alt : ∀ B1 B2 B3 B3' : so10,
      (Q (B1 + B2 + B3) - Q (-B1 + B2 + B3) - Q (B1 - B2 + B3) + Q (-B1 - B2 + B3)) -
      (Q (B1 + B2 + B3') - Q (B1 - B2 + B3') - Q (-B1 + B2 + B3') + Q (-B1 - B2 + B3')) = 0) :
    False := by
  -- Step D: Build the 8-element W(D₅) witness!
  let d1 : Matrix (Fin 10) (Fin 10) ℂ := diagFlipMat 0 2
  let d2 : Matrix (Fin 10) (Fin 10) ℂ := diagFlipMat 3 5
  let d3 : Matrix (Fin 10) (Fin 10) ℂ := d1 * d2
  let φd1 := conjEquiv d1 (diagFlipMat_orth 0 2).1 (diagFlipMat_orth 0 2).2
  let φd2 := conjEquiv d2 (diagFlipMat_orth 3 5).1 (diagFlipMat_orth 3 5).2
  let φd3 := φd1 * φd2
  let φg := conjEquiv gSwapMat gSwapMat_orth.1 gSwapMat_orth.2
  have hφd1 : φd1 ∈ adjGroup so10 := diagFlipMat_mem_adjGroup (by decide)
  have hφd2 : φd2 ∈ adjGroup so10 := diagFlipMat_mem_adjGroup (by decide)
  have hφd3 : φd3 ∈ adjGroup so10 := Subgroup.mul_mem _ hφd1 hφd2
  have hφg : φg ∈ adjGroup so10 := gSwapMat_mem_adjGroup
  -- Decompose n0 = B1 + B2 + B3 (supported on {0,1,2}, {3,4,5}, {6,7,8,9})!
  let B1 : so10 := ⟨Matrix.of fun r s => if r.1 < 3 ∧ s.1 < 3 then n0.1 r s else 0, by
    ext r s; simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h : r.1 < 3 ∧ s.1 < 3
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, so10_skew n0 r s]
    · have h' : ¬(s.1 < 3 ∧ r.1 < 3) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h, neg_zero]⟩
  let B2 : so10 := ⟨Matrix.of fun r s => if (3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6) then n0.1 r s else 0, by
    ext r s; simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h : (3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6)
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, so10_skew n0 r s]
    · have h' : ¬((3 ≤ s.1 ∧ s.1 < 6) ∧ (3 ≤ r.1 ∧ r.1 < 6)) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h, neg_zero]⟩
  let B3 : so10 := ⟨Matrix.of fun r s => if 6 ≤ r.1 ∧ 6 ≤ s.1 then n0.1 r s else 0, by
    ext r s; simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h : 6 ≤ r.1 ∧ 6 ≤ s.1
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, so10_skew n0 r s]
    · have h' : ¬(6 ≤ s.1 ∧ 6 ≤ r.1) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h, neg_zero]⟩
  -- Explicit Gaussian integer representation of 4 * n0.1 for instant decide!
  have h4n0 : (4 : ℂ) • n0.1 = toCMat (zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i))) := by
    change (4 : ℂ) • (Umat * n0G * (Gmat * Umatᵀ)) = _
    simp only [Umat, n0G, Gmat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      toCMat_transpose, toCMat_mul]
    norm_num
  have hn0_entry : ∀ r s : Fin 10, n0.1 r s =
      (4 : ℂ)⁻¹ * toC (zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) r s) := by
    intro r s
    have h := congr_fun (congr_fun h4n0 r) s
    simp only [Matrix.smul_apply, smul_eq_mul, toCMat, Matrix.of_apply] at h
    linear_combination (4 : ℂ)⁻¹ * h
  -- Check n0 = B1 + B2 + B3, and how φd1, φd2, φg act on B1, B2, B3!
  have hn0_block : ∀ r s : Fin 10,
      ¬((r.1 < 3 ∧ s.1 < 3) ∨ ((3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6)) ∨ (6 ≤ r.1 ∧ 6 ≤ s.1)) →
      n0.1 r s = 0 := by
    have hdec : ∀ r s : Fin 10,
        ¬((r.1 < 3 ∧ s.1 < 3) ∨ ((3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6)) ∨ (6 ≤ r.1 ∧ 6 ≤ s.1)) →
        zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) r s = (0, 0) := by decide
    intro r s h; rw [hn0_entry r s, hdec r s h]; simp [toC]
  have hn0_decomp : n0 = B1 + B2 + B3 := by
    apply so10_ext; intro r s
    change n0.1 r s = B1.1 r s + B2.1 r s + B3.1 r s
    simp only [B1, B2, B3, Matrix.of_apply]
    by_cases h1 : r.1 < 3 ∧ s.1 < 3
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; ring
    · by_cases h2 : (3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6)
      · rw [if_neg h1, if_pos h2, if_neg (by omega)]; ring
      · by_cases h3 : 6 ≤ r.1 ∧ 6 ≤ s.1
        · rw [if_neg h1, if_neg h2, if_pos h3]; ring
        · rw [if_neg h1, if_neg h2, if_neg h3, hn0_block r s (by tauto)]; ring
  have hd1_act : φd1 B1 = -B1 ∧ φd1 B2 = B2 ∧ φd1 B3 = B3 := by
    have hdiag_conj : ∀ (X : so10) (i j r s : Fin 10),
        (conjEquiv (diagFlipMat i j) (diagFlipMat_orth i j).1 (diagFlipMat_orth i j).2 X).1 r s =
        (if r = i ∨ r = j then (-1 : ℂ) else 1) * X.1 r s * (if s = i ∨ s = j then (-1 : ℂ) else 1) := by
      intro X i j r s
      change (diagFlipMat i j * X.1 * (diagFlipMat i j)ᵀ) r s = _
      simp only [diagFlipMat, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h02_zero : n0.1 0 2 = 0 ∧ n0.1 2 0 = 0 ∧ n0.1 0 0 = 0 ∧ n0.1 1 1 = 0 ∧ n0.1 2 2 = 0 := by
      simp only [hn0_entry]
      have h1 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 0 2 = (0, 0) := by decide
      have h2 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 2 0 = (0, 0) := by decide
      have h3 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 0 0 = (0, 0) := by decide
      have h4 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 1 1 = (0, 0) := by decide
      have h5 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 2 2 = (0, 0) := by decide
      simp [h1, h2, h3, h4, h5, toC]
    refine ⟨?_, ?_, ?_⟩
    · apply so10_ext; intro r s; rw [hdiag_conj]
      change _ = -B1.1 r s; simp only [B1, Matrix.of_apply]
      by_cases h : r.1 < 3 ∧ s.1 < 3
      · rw [if_pos h]
        fin_cases r <;> fin_cases s <;> dsimp only at h <;> (try omega) <;> simp [h02_zero]
      · rw [if_neg h]; ring
    · apply so10_ext; intro r s; rw [hdiag_conj]
      simp only [B2, Matrix.of_apply]
      by_cases h : (3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6)
      · rw [if_pos h]
        have hr : ¬(r = 0 ∨ r = 2) := by rintro (rfl | rfl) <;> omega
        have hs : ¬(s = 0 ∨ s = 2) := by rintro (rfl | rfl) <;> omega
        simp [hr, hs]
      · rw [if_neg h]; ring
    · apply so10_ext; intro r s; rw [hdiag_conj]
      simp only [B3, Matrix.of_apply]
      by_cases h : 6 ≤ r.1 ∧ 6 ≤ s.1
      · rw [if_pos h]
        have hr : ¬(r = 0 ∨ r = 2) := by rintro (rfl | rfl) <;> omega
        have hs : ¬(s = 0 ∨ s = 2) := by rintro (rfl | rfl) <;> omega
        simp [hr, hs]
      · rw [if_neg h]; ring
  have hd2_act : φd2 B1 = B1 ∧ φd2 B2 = -B2 ∧ φd2 B3 = B3 := by
    have hdiag_conj : ∀ (X : so10) (i j r s : Fin 10),
        (conjEquiv (diagFlipMat i j) (diagFlipMat_orth i j).1 (diagFlipMat_orth i j).2 X).1 r s =
        (if r = i ∨ r = j then (-1 : ℂ) else 1) * X.1 r s * (if s = i ∨ s = j then (-1 : ℂ) else 1) := by
      intro X i j r s
      change (diagFlipMat i j * X.1 * (diagFlipMat i j)ᵀ) r s = _
      simp only [diagFlipMat, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have h35_zero : n0.1 3 5 = 0 ∧ n0.1 5 3 = 0 ∧ n0.1 3 3 = 0 ∧ n0.1 4 4 = 0 ∧ n0.1 5 5 = 0 := by
      simp only [hn0_entry]
      have h1 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 3 5 = (0, 0) := by decide
      have h2 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 5 3 = (0, 0) := by decide
      have h3 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 3 3 = (0, 0) := by decide
      have h4 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 4 4 = (0, 0) := by decide
      have h5 : zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) 5 5 = (0, 0) := by decide
      simp [h1, h2, h3, h4, h5, toC]
    refine ⟨?_, ?_, ?_⟩
    · apply so10_ext; intro r s; rw [hdiag_conj]
      simp only [B1, Matrix.of_apply]
      by_cases h : r.1 < 3 ∧ s.1 < 3
      · rw [if_pos h]
        have hr : ¬(r = 3 ∨ r = 5) := by rintro (rfl | rfl) <;> omega
        have hs : ¬(s = 3 ∨ s = 5) := by rintro (rfl | rfl) <;> omega
        simp [hr, hs]
      · rw [if_neg h]; ring
    · apply so10_ext; intro r s; rw [hdiag_conj]
      change _ = -B2.1 r s; simp only [B2, Matrix.of_apply]
      by_cases h : (3 ≤ r.1 ∧ r.1 < 6) ∧ (3 ≤ s.1 ∧ s.1 < 6)
      · rw [if_pos h]
        fin_cases r <;> fin_cases s <;> dsimp only at h <;> (try omega) <;> simp [h35_zero]
      · rw [if_neg h]; ring
    · apply so10_ext; intro r s; rw [hdiag_conj]
      simp only [B3, Matrix.of_apply]
      by_cases h : 6 ≤ r.1 ∧ 6 ≤ s.1
      · rw [if_pos h]
        have hr : ¬(r = 3 ∨ r = 5) := by rintro (rfl | rfl) <;> omega
        have hs : ¬(s = 3 ∨ s = 5) := by rintro (rfl | rfl) <;> omega
        simp [hr, hs]
      · rw [if_neg h]; ring
  have hg_act : φg B1 = B2 ∧ φg B2 = B1 := by
    have hsym_n0 : ∀ r s : Fin 3,
        n0.1 ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ = n0.1 ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ := by
      have hdec : ∀ r s : Fin 3,
          zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ =
          zMatMul (zMatMul U2Z n0GZ) (zMatMul GmatZ (fun i j => U2Z j i)) ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ := by decide
      intro r s; rw [hn0_entry, hn0_entry, hdec r s]
    have hg_conj : ∀ (X : so10) (r s : Fin 10), (φg X).1 r s =
        (gSwapMat * X.1 * gSwapMat) r s := fun X r s => by
      have hT : gSwapMatᵀ = gSwapMat := by
        rw [gSwapMat_eq]; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]
        fin_cases a <;> fin_cases b <;> rfl
      change (gSwapMat * X.1 * gSwapMatᵀ) r s = _; rw [hT]
    let swapIdx : Fin 10 → Fin 10 := ![3, 4, 5, 0, 1, 2, 6, 7, 8, 9]
    have hg_mul : ∀ (X : Matrix (Fin 10) (Fin 10) ℂ) (r s : Fin 10),
        (gSwapMat * X * gSwapMat) r s =
        (if r = 6 then (-1 : ℂ) else 1) * (if s = 6 then (-1 : ℂ) else 1) * X (swapIdx r) (swapIdx s) := by
      intro X r s
      have hg_entry : ∀ a b : Fin 10, gSwapMat a b = if b = swapIdx a then (if a = 6 then -1 else 1) else 0 :=
        gSwapMat_apply
      have hcol : ∀ a b : Fin 10, gSwapMat a b = if a = swapIdx b then (if b = 6 then -1 else 1) else 0 := by
        intro a b; rw [hg_entry]
        have hdec : ∀ a b : Fin 10,
            (if b = swapIdx a then (if a = 6 then (-1 : ℤ) else 1) else 0) =
            (if a = swapIdx b then (if b = 6 then (-1 : ℤ) else 1) else 0) := by decide
        have h1 := congr_arg (Int.cast (R := ℂ)) (hdec a b)
        simpa only [apply_ite (Int.cast (R := ℂ)), Int.cast_one, Int.cast_neg, Int.cast_zero] using h1
      rw [Matrix.mul_apply]
      have h1 : ∀ k : Fin 10, (gSwapMat * X) r k = (if r = 6 then (-1 : ℂ) else 1) * X (swapIdx r) k := by
        intro k; rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (swapIdx r)]
        · rw [hg_entry r (swapIdx r), if_pos rfl]
        · intro x _ hx; rw [hg_entry r x, if_neg hx, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single (swapIdx s)]
      · rw [h1 (swapIdx s), hcol (swapIdx s) s, if_pos rfl]; ring
      · intro k _ hk; rw [hcol k s, if_neg hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsw1 : ∀ x : Fin 10, 3 ≤ x.1 ∧ x.1 < 6 → (swapIdx x).1 < 3 := by decide
    have hsw2 : ∀ x : Fin 10, x.1 < 3 → 3 ≤ (swapIdx x).1 ∧ (swapIdx x).1 < 6 := by decide
    have hsw1_iff : ∀ x : Fin 10, (swapIdx x).1 < 3 → 3 ≤ x.1 ∧ x.1 < 6 := by decide
    have hsw2_iff : ∀ x : Fin 10, 3 ≤ (swapIdx x).1 ∧ (swapIdx x).1 < 6 → x.1 < 3 := by decide
    have hsw1_eq : ∀ x : Fin 10, 3 ≤ x.1 ∧ x.1 < 6 → x.1 = (swapIdx x).1 + 3 := by decide
    have hsw2_eq : ∀ x : Fin 10, x.1 < 3 → (swapIdx x).1 = x.1 + 3 := by decide
    constructor
    · apply so10_ext; intro r s; rw [hg_conj, hg_mul]
      simp only [B1, B2, Matrix.of_apply]
      by_cases hr : 3 ≤ r.1 ∧ r.1 < 6
      · by_cases hs : 3 ≤ s.1 ∧ s.1 < 6
        · have hr6 : r ≠ 6 := by intro h; subst h; omega
          have hs6 : s ≠ 6 := by intro h; subst h; omega
          have hsr := hsw1 r hr
          have hss := hsw1 s hs
          rw [if_neg hr6, if_neg hs6, if_pos ⟨hsr, hss⟩, if_pos ⟨hr, hs⟩, one_mul, one_mul]
          have hreq : r = ⟨(swapIdx r).1 + 3, by omega⟩ := Fin.ext (hsw1_eq r hr)
          have hseq : s = ⟨(swapIdx s).1 + 3, by omega⟩ := Fin.ext (hsw1_eq s hs)
          have hsym := hsym_n0 ⟨(swapIdx r).1, hsr⟩ ⟨(swapIdx s).1, hss⟩
          rwa [← hreq, ← hseq] at hsym
        · have hns : ¬((swapIdx r).1 < 3 ∧ (swapIdx s).1 < 3) := fun ⟨_, h⟩ => hs (hsw1_iff s h)
          rw [if_neg hns, mul_zero]; symm; exact if_neg (by tauto)
      · have hnr : ¬((swapIdx r).1 < 3 ∧ (swapIdx s).1 < 3) := fun ⟨h, _⟩ => hr (hsw1_iff r h)
        rw [if_neg hnr, mul_zero]; symm; exact if_neg (by tauto)
    · apply so10_ext; intro r s; rw [hg_conj, hg_mul]
      simp only [B1, B2, Matrix.of_apply]
      by_cases hr : r.1 < 3
      · by_cases hs : s.1 < 3
        · have hr6 : r ≠ 6 := by intro h; subst h; omega
          have hs6 : s ≠ 6 := by intro h; subst h; omega
          have hsr := hsw2 r hr
          have hss := hsw2 s hs
          rw [if_neg hr6, if_neg hs6, if_pos ⟨hsr, hss⟩, if_pos ⟨hr, hs⟩, one_mul, one_mul]
          have hreq : swapIdx r = ⟨r.1 + 3, by omega⟩ := Fin.ext (hsw2_eq r hr)
          have hseq : swapIdx s = ⟨s.1 + 3, by omega⟩ := Fin.ext (hsw2_eq s hs)
          have hsym := (hsym_n0 ⟨r.1, hr⟩ ⟨s.1, hs⟩).symm
          rwa [← hreq, ← hseq] at hsym
        · have hns : ¬((3 ≤ (swapIdx r).1 ∧ (swapIdx r).1 < 6) ∧ (3 ≤ (swapIdx s).1 ∧ (swapIdx s).1 < 6)) :=
            fun ⟨_, h⟩ => hs (hsw2_iff s h)
          rw [if_neg hns, mul_zero]; symm; exact if_neg (by tauto)
      · have hnr : ¬((3 ≤ (swapIdx r).1 ∧ (swapIdx r).1 < 6) ∧ (3 ≤ (swapIdx s).1 ∧ (swapIdx s).1 < 6)) :=
          fun ⟨h, _⟩ => hr (hsw2_iff r h)
        rw [if_neg hnr, mul_zero]; symm; exact if_neg (by tauto)
  -- Compute how φd1⁻¹, φd2⁻¹, φg⁻¹ act on toA xTest 0 3!
  -- Notice φd1, φd2, φg are involutions (d1^2 = 1, d2^2 = 1, gSwapMat^2 = 1)!
  have htoA_conj : ∀ (M : Matrix (Fin 10) (Fin 10) ℂ) (hMt : Mᵀ * M = 1) (hM : M * Mᵀ = 1),
      toA ((conjEquiv M hMt hM)⁻¹ xTest) 0 3 = (Umatᵀ * Mᵀ * xTest.1 * M * Umat) 0 3 := fun M hMt hM => by
    change (Umatᵀ * (Mᵀ * xTest.1 * M) * Umat) 0 3 = _
    simp only [Matrix.mul_assoc]
  have hU_xTest : xTest.1 = (4 : ℂ)⁻¹ • toCMat (zMatMul (zMatMul U2Z (zMatMul GmatZ
      (fun i j => match i.1, j.1 with | 0, 3 | 6, 8 => (1, 0) | 3, 0 | 8, 6 => (-1, 0) | _, _ => (0, 0))))
      (zMatMul GmatZ (fun i j => U2Z j i))) := by
    let fE : Fin 10 → Fin 10 → ℤ × ℤ := fun i j =>
      match i.1, j.1 with | 0, 3 | 6, 8 => (1, 0) | 3, 0 | 8, 6 => (-1, 0) | _, _ => (0, 0)
    have hE : (E 0 3 + E 6 8).1 = toCMat fE := by
      ext i j
      simp only [Submodule.coe_add, Matrix.add_apply, E_apply, toCMat, Matrix.of_apply]
      have hfin : ∀ a b : Fin 10,
          ((if a = 0 ∧ b = 3 then (1 : ℤ) else 0) - (if a = 3 ∧ b = 0 then 1 else 0)) +
          ((if a = 6 ∧ b = 8 then 1 else 0) - (if a = 8 ∧ b = 6 then 1 else 0)) = (fE a b).1 := by decide
      have h0 := congr_arg (Int.cast (R := ℂ)) (hfin i j)
      have h2 : (fE i j).2 = 0 := (by decide : ∀ a b : Fin 10, (fE a b).2 = 0) i j
      dsimp only [toC]
      rw [h2, ← h0]
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_add, Int.cast_sub,
        apply_ite (Int.cast (R := ℂ)), Int.cast_one]
    change Umat * (Gmat * (E 0 3 + E 6 8).1) * (Gmat * Umatᵀ) = _
    rw [hE]
    simp only [Umat, Gmat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      toCMat_transpose, toCMat_mul]
    congr 1; norm_num
  -- Compute toA (φ⁻¹ xTest) 0 3 for all 8 elements using integer matrices!
  let xTestZ : Fin 10 → Fin 10 → ℤ × ℤ :=
    zMatMul (zMatMul U2Z (zMatMul GmatZ
      (fun i j => match i.1, j.1 with | 0, 3 | 6, 8 => (1, 0) | 3, 0 | 8, 6 => (-1, 0) | _, _ => (0, 0))))
      (zMatMul GmatZ (fun i j => U2Z j i))
  let d1Z : Fin 10 → Fin 10 → ℤ × ℤ := fun i j => if i = j then (if i = 0 ∨ i = 2 then (-1, 0) else (1, 0)) else (0, 0)
  let d2Z : Fin 10 → Fin 10 → ℤ × ℤ := fun i j => if i = j then (if i = 3 ∨ i = 5 then (-1, 0) else (1, 0)) else (0, 0)
  let gZ : Fin 10 → Fin 10 → ℤ × ℤ := fun i j =>
    match i.1, j.1 with
    | 0, 3 | 3, 0 | 1, 4 | 4, 1 | 2, 5 | 5, 2 | 7, 7 | 8, 8 | 9, 9 => (1, 0)
    | 6, 6 => (-1, 0) | _, _ => (0, 0)
  have hd1Z : d1 = toCMat d1Z := by
    ext i j; simp only [d1, diagFlipMat, Matrix.diagonal_apply, toCMat, Matrix.of_apply, d1Z]
    by_cases h : i = j <;> [ (subst h; by_cases h2 : i = 0 ∨ i = 2 <;> simp [h2, toC]); simp [h, toC] ]
  have hd2Z : d2 = toCMat d2Z := by
    ext i j; simp only [d2, diagFlipMat, Matrix.diagonal_apply, toCMat, Matrix.of_apply, d2Z]
    by_cases h : i = j <;> [ (subst h; by_cases h2 : i = 3 ∨ i = 5 <;> simp [h2, toC]); simp [h, toC] ]
  have hd1T : d1ᵀ = d1 := Matrix.diagonal_transpose _
  have hd2T : d2ᵀ = d2 := Matrix.diagonal_transpose _
  have hgZ : gSwapMat = toCMat gZ := by
    rw [gSwapMat_eq]; ext i j; simp only [toCMat, Matrix.of_apply, gZ]
    split <;> simp [toC]
  have hgT : gSwapMatᵀ = gSwapMat := by
    rw [hgZ, toCMat_transpose]; congr 1; funext a b
    exact (by decide : ∀ a b : Fin 10, gZ b a = gZ a b) a b
  -- Compute toA (conjEquiv M hMt hM ⁻¹ xTest) 0 3 directly!
  have htoA_Z : ∀ (M : Matrix (Fin 10) (Fin 10) ℂ) (MZ : Fin 10 → Fin 10 → ℤ × ℤ)
      (hMt : Mᵀ * M = 1) (hM : M * Mᵀ = 1) (hMZ : M = toCMat MZ) (hMT : Mᵀ = M) (v : ℤ),
      zMatMul (zMatMul (fun i j => U2Z j i) MZ) (zMatMul xTestZ (zMatMul MZ U2Z)) 0 3 = (16 * v, 0) →
      toA ((conjEquiv M hMt hM)⁻¹ xTest) 0 3 = (v : ℂ) := by
    intro M MZ hMt hM hMZ hMT v hdec
    rw [htoA_conj M hMt hM, hMT, hMZ, hU_xTest]
    simp only [Umat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      toCMat_transpose]
    have hm_eq : (toCMat (fun i j => U2Z j i) * toCMat MZ * toCMat xTestZ * toCMat MZ * toCMat U2Z) 0 3 =
        toC (16 * v, 0) := by
      rw [← hdec]
      have : toCMat (fun i j => U2Z j i) * toCMat MZ * toCMat xTestZ * toCMat MZ * toCMat U2Z =
          toCMat (zMatMul (zMatMul (fun i j => U2Z j i) MZ) (zMatMul xTestZ (zMatMul MZ U2Z))) := by
        simp only [← toCMat_mul, Matrix.mul_assoc]
      exact congr_fun (congr_fun this 0) 3
    have hstep : (((2 : ℂ)⁻¹ * (4 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
        (toCMat (fun i j => U2Z j i) * toCMat MZ * toCMat xTestZ * toCMat MZ * toCMat U2Z)) 0 3 = (v : ℂ) := by
      rw [Matrix.smul_apply, smul_eq_mul, hm_eq]
      simp only [toC, Int.cast_mul, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
      ring
    simpa only [Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hstep
  have hv0 : Q n0 = 48 * ε := by
    have := hQ_conj 1 (Subgroup.one_mem _)
    simp only [inv_one, LinearEquiv.coe_one, id_eq, toA_xTest] at this
    have h03 : (E 0 3 + E 6 8).1 0 3 = 1 := by simp [E_apply]
    rw [h03, mul_one] at this; exact this
  have hv1 : Q (φd1 n0) = -(48 * ε) := by
    rw [hQ_conj φd1 hφd1, htoA_Z d1 d1Z _ _ hd1Z hd1T (-1) (by decide)]
    push_cast; ring
  have hv2 : Q (φd2 n0) = -(48 * ε) := by
    rw [hQ_conj φd2 hφd2, htoA_Z d2 d2Z _ _ hd2Z hd2T (-1) (by decide)]
    push_cast; ring
  have hv3 : Q (φd3 n0) = 48 * ε := by
    have h3eq : φd3 = conjEquiv (d1 * d2)
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc d1ᵀ, (diagFlipMat_orth 0 2).1, Matrix.one_mul, (diagFlipMat_orth 3 5).1])
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc d2, (diagFlipMat_orth 3 5).2, Matrix.one_mul, (diagFlipMat_orth 0 2).2]) :=
      conjEquiv_mul d1 d2 _ _ _ _
    have h3T : (d1 * d2)ᵀ = d1 * d2 := by
      rw [Matrix.transpose_mul, hd1T, hd2T]
      simp only [d1, d2, diagFlipMat, Matrix.diagonal_mul_diagonal]
      congr 1; funext r; ring
    rw [hQ_conj φd3 hφd3, h3eq, htoA_Z (d1 * d2) (zMatMul d1Z d2Z) _ _ (by rw [hd1Z, hd2Z, toCMat_mul]) h3T 1 (by decide)]
    push_cast; ring
  have hv4 : Q (φg n0) = -(48 * ε) := by
    rw [hQ_conj φg hφg, htoA_Z gSwapMat gZ _ _ hgZ hgT (-1) (by decide)]
    push_cast; ring
  have hgd1_mem : φg * φd1 ∈ adjGroup so10 := Subgroup.mul_mem _ hφg hφd1
  have hgd2_mem : φg * φd2 ∈ adjGroup so10 := Subgroup.mul_mem _ hφg hφd2
  have hgd3_mem : φg * φd3 ∈ adjGroup so10 := Subgroup.mul_mem _ hφg hφd3
  have hv5 : Q ((φg * φd1) n0) = 48 * ε := by
    rw [hQ_conj (φg * φd1) hgd1_mem]
    -- (φg * φd1)⁻¹ xTest = φd1⁻¹ (φg⁻¹ xTest)
    have hM : (φg * φd1)⁻¹ = conjEquiv (d1 * gSwapMat)
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc d1ᵀ, (diagFlipMat_orth 0 2).1, Matrix.one_mul, gSwapMat_orth.1])
        (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc gSwapMat, gSwapMat_orth.2, Matrix.one_mul, (diagFlipMat_orth 0 2).2]) := by
      ext X r s
      change (d1ᵀ * (gSwapMatᵀ * X.1 * gSwapMat) * d1) r s = ((d1 * gSwapMat) * X.1 * (d1 * gSwapMat)ᵀ) r s
      rw [hd1T, hgT, Matrix.transpose_mul, hgT, hd1T]
      simp only [Matrix.mul_assoc]
    have hval : toA ((φg * φd1)⁻¹ xTest) 0 3 = 1 := by
      rw [hM]; change (Umatᵀ * ((d1 * gSwapMat) * xTest.1 * (d1 * gSwapMat)ᵀ) * Umat) 0 3 = 1
      rw [Matrix.transpose_mul, hgT, hd1T, hd1Z, hgZ, hU_xTest]
      simp only [Umat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        toCMat_transpose]
      have hdec : zMatMul (zMatMul (fun i j => U2Z j i) (zMatMul d1Z gZ))
          (zMatMul xTestZ (zMatMul (zMatMul gZ d1Z) U2Z)) 0 3 = (16, 0) := by decide
      have hm : (toCMat (fun i j => U2Z j i) * (toCMat d1Z * toCMat gZ) * toCMat xTestZ *
          (toCMat gZ * toCMat d1Z) * toCMat U2Z) 0 3 = toC (16, 0) := by
        rw [← hdec]
        have : toCMat (fun i j => U2Z j i) * (toCMat d1Z * toCMat gZ) * toCMat xTestZ *
            (toCMat gZ * toCMat d1Z) * toCMat U2Z =
            toCMat (zMatMul (zMatMul (fun i j => U2Z j i) (zMatMul d1Z gZ))
              (zMatMul xTestZ (zMatMul (zMatMul gZ d1Z) U2Z))) := by
          simp only [← toCMat_mul, Matrix.mul_assoc]
        exact congr_fun (congr_fun this 0) 3
      have hstep : (((2 : ℂ)⁻¹ * (4 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
          (toCMat (fun i j => U2Z j i) * (toCMat d1Z * toCMat gZ) * toCMat xTestZ *
            (toCMat gZ * toCMat d1Z) * toCMat U2Z)) 0 3 = 1 := by
        rw [Matrix.smul_apply, smul_eq_mul, hm]; simp [toC]; norm_num
      simpa only [Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hstep
    rw [hval, mul_one]
  have hv6 : Q ((φg * φd2) n0) = 48 * ε := by
    rw [hQ_conj (φg * φd2) hgd2_mem]
    have hval : toA ((φg * φd2)⁻¹ xTest) 0 3 = 1 := by
      change (Umatᵀ * (d2ᵀ * (gSwapMatᵀ * xTest.1 * gSwapMat) * d2) * Umat) 0 3 = 1
      rw [hd2T, hgT, hd2Z, hgZ, hU_xTest]
      have hdec : zMatMul (zMatMul (fun i j => U2Z j i) (zMatMul d2Z gZ))
          (zMatMul xTestZ (zMatMul (zMatMul gZ d2Z) U2Z)) 0 3 = (16, 0) := by decide
      have hm : (toCMat (fun i j => U2Z j i) * (toCMat d2Z * toCMat gZ) * toCMat xTestZ *
          (toCMat gZ * toCMat d2Z) * toCMat U2Z) 0 3 = toC (16, 0) := by
        rw [← hdec]
        have : toCMat (fun i j => U2Z j i) * (toCMat d2Z * toCMat gZ) * toCMat xTestZ *
            (toCMat gZ * toCMat d2Z) * toCMat U2Z =
            toCMat (zMatMul (zMatMul (fun i j => U2Z j i) (zMatMul d2Z gZ))
              (zMatMul xTestZ (zMatMul (zMatMul gZ d2Z) U2Z))) := by
          simp only [← toCMat_mul, Matrix.mul_assoc]
        exact congr_fun (congr_fun this 0) 3
      simp only [Umat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        toCMat_transpose]
      have hstep : (((2 : ℂ)⁻¹ * (4 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
          (toCMat (fun i j => U2Z j i) * (toCMat d2Z * toCMat gZ) * toCMat xTestZ *
            (toCMat gZ * toCMat d2Z) * toCMat U2Z)) 0 3 = 1 := by
        rw [Matrix.smul_apply, smul_eq_mul, hm]; simp [toC]; norm_num
      simpa only [Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hstep
    rw [hval, mul_one]
  have hv7 : Q ((φg * φd3) n0) = -(48 * ε) := by
    rw [hQ_conj (φg * φd3) hgd3_mem]
    have hval : toA ((φg * φd3)⁻¹ xTest) 0 3 = -1 := by
      change (Umatᵀ * (d2ᵀ * (d1ᵀ * (gSwapMatᵀ * xTest.1 * gSwapMat) * d1) * d2) * Umat) 0 3 = -1
      rw [hd2T, hd1T, hgT, hd1Z, hd2Z, hgZ, hU_xTest]
      have hdec : zMatMul (zMatMul (fun i j => U2Z j i) (zMatMul (zMatMul d2Z d1Z) gZ))
          (zMatMul xTestZ (zMatMul (zMatMul gZ (zMatMul d1Z d2Z)) U2Z)) 0 3 = (-16, 0) := by decide
      have hm : (toCMat (fun i j => U2Z j i) * (toCMat d2Z * toCMat d1Z * toCMat gZ) * toCMat xTestZ *
          (toCMat gZ * (toCMat d1Z * toCMat d2Z)) * toCMat U2Z) 0 3 = toC (-16, 0) := by
        rw [← hdec]
        have : toCMat (fun i j => U2Z j i) * (toCMat d2Z * toCMat d1Z * toCMat gZ) * toCMat xTestZ *
            (toCMat gZ * (toCMat d1Z * toCMat d2Z)) * toCMat U2Z =
            toCMat (zMatMul (zMatMul (fun i j => U2Z j i) (zMatMul (zMatMul d2Z d1Z) gZ))
              (zMatMul xTestZ (zMatMul (zMatMul gZ (zMatMul d1Z d2Z)) U2Z))) := by
          simp only [← toCMat_mul, Matrix.mul_assoc]
        exact congr_fun (congr_fun this 0) 3
      simp only [Umat, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        toCMat_transpose]
      have hstep : (((2 : ℂ)⁻¹ * (4 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
          (toCMat (fun i j => U2Z j i) * (toCMat d2Z * toCMat d1Z * toCMat gZ) * toCMat xTestZ *
            (toCMat gZ * (toCMat d1Z * toCMat d2Z)) * toCMat U2Z)) 0 3 = -1 := by
        rw [Matrix.smul_apply, smul_eq_mul, hm]; simp [toC]; norm_num
      simpa only [Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hstep
    rw [hval]; ring
  -- Now compare hQ_alt B1 B2 B3 (φg B3) with hv0..hv7!
  have h0 : n0 = B1 + B2 + B3 := hn0_decomp
  have h1 : φd1 n0 = -B1 + B2 + B3 := by rw [hn0_decomp, map_add, map_add, hd1_act.1, hd1_act.2.1, hd1_act.2.2]
  have h2 : φd2 n0 = B1 - B2 + B3 := by rw [hn0_decomp, map_add, map_add, hd2_act.1, hd2_act.2.1, hd2_act.2.2, sub_eq_add_neg]
  have h3 : φd3 n0 = -B1 - B2 + B3 := by
    change φd1 (φd2 n0) = _; rw [h2, map_add, map_sub, hd1_act.1, hd1_act.2.1, hd1_act.2.2]
  have h4 : φg n0 = B1 + B2 + φg B3 := by
    rw [hn0_decomp, map_add, map_add, hg_act.1, hg_act.2, add_comm B2 B1]
  have h5 : (φg * φd1) n0 = B1 - B2 + φg B3 := by
    change φg (φd1 n0) = _; rw [h1, map_add, map_add, map_neg, hg_act.1, hg_act.2, add_comm (-B2) B1, sub_eq_add_neg]
  have h6 : (φg * φd2) n0 = -B1 + B2 + φg B3 := by
    change φg (φd2 n0) = _; rw [h2, map_add, map_sub, hg_act.1, hg_act.2, sub_eq_add_neg, add_comm B2 (-B1)]
  have h7 : (φg * φd3) n0 = -B1 - B2 + φg B3 := by
    change φg (φd3 n0) = _; rw [h3, map_add, map_sub, map_neg, hg_act.1, hg_act.2, sub_eq_add_neg, sub_eq_add_neg, add_comm (-B2) (-B1)]
  have hzero := hQ_alt B1 B2 B3 (φg B3)
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] at hzero
  have h384 : (384 : ℂ) * ε = 0 := by linear_combination hzero
  exact hε_ne ((mul_eq_zero.mp h384).resolve_left (by norm_num))


/-- Core contradiction: `invariantSubringNeg n0` cannot be isomorphic to `MvPolynomial (Fin d) ℂ`. -/
lemma not_iso_mvPolynomial (d : ℕ) :
    ¬ Nonempty (invariantSubringNeg n0 ≃ₐ[ℂ] MvPolynomial (Fin d) ℂ) := by
  rintro ⟨e⟩
  haveI : IsDomain (invariantSubringNeg n0) := e.toRingEquiv.toMulEquiv.isDomain (MvPolynomial (Fin d) ℂ)
  haveI : UniqueFactorizationMonoid (invariantSubringNeg n0) :=
    MulEquiv.uniqueFactorizationMonoid e.symm.toRingEquiv.toMulEquiv (ufm_mvPolynomial d)
  -- From main_relation: (3 c - 2 a b)^2 = (-384) * b * p^2, so p^2 ∣ (3 c - 2 a b)^2
  set F : invariantSubringNeg n0 := (3 : ℂ) • invC - (2 : ℂ) • (invA * invB)
  have hrel : F ^ 2 = (-384 : ℂ) • invB * invP ^ 2 := by
    have h := main_relation
    have h1 : F ^ 2 + (384 : ℂ) • (invB * invP ^ 2) = 0 := h
    have h2 : F ^ 2 = -((384 : ℂ) • (invB * invP ^ 2)) := eq_neg_of_add_eq_zero_left h1
    rw [h2, ← neg_smul, smul_mul_assoc]
  have hdvd : invP ∣ F := dvd_of_sq_dvd_sq ⟨(-384 : ℂ) • invB, by rw [hrel, mul_comm]⟩
  obtain ⟨q, hq⟩ := hdvd
  have hq_sq : q ^ 2 = (-384 : ℂ) • invB := by
    have h1 : invP ^ 2 * q ^ 2 = invP ^ 2 * ((-384 : ℂ) • invB) := by
      calc invP ^ 2 * q ^ 2 = (invP * q) ^ 2 := (mul_pow invP q 2).symm
        _ = F ^ 2 := by rw [hq]
        _ = (-384 : ℂ) • invB * invP ^ 2 := hrel
        _ = invP ^ 2 * ((-384 : ℂ) • invB) := mul_comm _ _
    exact mul_left_cancel₀ (pow_ne_zero 2 invP_ne_zero) h1
  -- Extract P representing q.1 on spaceXO n0, and adjGroup-invariance of q.1!
  have hq_inv : IsLoopInvariant n0 q.1 := mem_invariantSubringNeg_isLoopInvariant q
  obtain ⟨Pq, hPq_eval, _⟩ := hq_inv
  -- Step A: For all x : so10, q.1 (ptXO n0 x) ^ 2 = (48 * toA x 0 3) ^ 2
  have hq_at_n0_sq : ∀ x : so10, (q.1 (ptXO n0 n0_mem_orbit x)) ^ 2 = (48 * toA x 0 3) ^ 2 := by
    intro x
    have h1 : (q.1 (ptXO n0 n0_mem_orbit x)) ^ 2 = (-384 : ℂ) * invB.1 (ptXO n0 n0_mem_orbit x) := by
      have := congr_fun (congr_arg Subtype.val hq_sq) (ptXO n0 n0_mem_orbit x)
      simpa using this
    rw [h1, invB_at_n0 (ptXO n0 n0_mem_orbit x) (by simp [ptXO])]
    have hx0 : (ptXO n0 n0_mem_orbit x).1 0 = x := by simp [ptXO]
    rw [hx0]; ring
  -- Fix sign ε = q.1 (ptXO n0 xTest) / 48 (so ε^2 = 1), and show ∀ x, q.1 (ptXO n0 x) = 48 * ε * toA x 0 3!
  set ε : ℂ := q.1 (ptXO n0 n0_mem_orbit xTest) / 48
  have hε_sq : ε ^ 2 = 1 := by
    have h := hq_at_n0_sq xTest
    rw [toA_xTest] at h
    have h03 : (E 0 3 + E 6 8).1 0 3 = 1 := by simp [E_apply]
    rw [h03, mul_one] at h
    dsimp only [ε]; field_simp; exact h
  have hε_ne : ε ≠ 0 := by intro h0; rw [h0, zero_pow (by norm_num)] at hε_sq; norm_num at hε_sq
  have hq_at_n0 : ∀ x : so10, q.1 (ptXO n0 n0_mem_orbit x) = 48 * ε * toA x 0 3 := by
    intro x
    -- Consider the 1-variable polynomial p(t) = q.1 (ptXO n0 (t • x + (1 - t) • xTest))
    let gx : Module.Dual ℂ so10 × ℤ → Polynomial ℂ := fun v =>
      if v.2 = -1 then Polynomial.C (v.1 n0)
      else if v.2 = 0 then Polynomial.C (v.1 x) * Polynomial.X + Polynomial.C (v.1 xTest) * (1 - Polynomial.X)
      else 0
    let p : Polynomial ℂ := MvPolynomial.aeval gx Pq
    have hp_eval : ∀ t : ℂ, p.eval t = q.1 (ptXO n0 n0_mem_orbit (t • x + (1 - t) • xTest)) := by
      intro t
      rw [← hPq_eval]
      have : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval gx).toRingHom =
          MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun u => u.1 ((ptXO n0 n0_mem_orbit (t • x + (1 - t) • xTest)).1 u.2)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro u; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', ptXO, gx]
          split_ifs with h1 h2 <;> simp [map_add, map_smul] <;> ring
      exact congr_arg (fun h : MvPolynomial _ ℂ →+* ℂ => h Pq) this
    let L : Polynomial ℂ := Polynomial.C (48 * toA x 0 3) * Polynomial.X + Polynomial.C 48 * (1 - Polynomial.X)
    have hL_eval : ∀ t : ℂ, L.eval t = 48 * toA (t • x + (1 - t) • xTest) 0 3 := by
      intro t
      have hlin : toA (t • x + (1 - t) • xTest) 0 3 = t * toA x 0 3 + (1 - t) := by
        have h1 : toA (t • x + (1 - t) • xTest) = t • toA x + (1 - t) • toA xTest := by
          simp [toA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [h1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, toA_xTest]
        have h03 : (E 0 3 + E 6 8).1 0 3 = 1 := by simp [E_apply]
        rw [h03, mul_one]
      rw [hlin]; simp [L]; ring
    have hprod0 : (p - L) * (p + L) = 0 := by
      apply Polynomial.funext; intro t
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_zero,
        hp_eval t, hL_eval t]
      have := hq_at_n0_sq (t • x + (1 - t) • xTest)
      linear_combination this
    rcases mul_eq_zero.mp hprod0 with hpos | hneg
    · have hp_eq : p = L := sub_eq_zero.mp hpos
      have h0 := hp_eval 0; rw [hp_eq] at h0
      simp only [zero_smul, sub_zero, one_smul, zero_add] at h0
      have hε1 : ε = 1 := by dsimp only [ε]; rw [← h0]; simp [L]
      have h1 := hp_eval 1; rw [hp_eq] at h1
      simp only [one_smul, sub_self, zero_smul, add_zero] at h1
      rw [hε1, mul_one, ← h1]; simp [L]
    · have hp_eq : p = -L := eq_neg_of_add_eq_zero_left hneg
      have h0 := hp_eval 0; rw [hp_eq] at h0
      simp only [zero_smul, sub_zero, one_smul, zero_add] at h0
      have hε1 : ε = -1 := by dsimp only [ε]; rw [← h0]; simp [L]
      have h1 := hp_eval 1; rw [hp_eq] at h1
      simp only [one_smul, sub_self, zero_smul, add_zero] at h1
      rw [hε1, ← h1]; simp [L]
  -- Step B: For any n ∈ so10, let Q(n) be the s^2-coefficient of Pq(s • n / t + xTest).
  let gn (n : so10) : Module.Dual ℂ so10 × ℤ → Polynomial ℂ := fun v =>
    if v.2 = -1 then Polynomial.C (v.1 n) * Polynomial.X
    else if v.2 = 0 then Polynomial.C (v.1 xTest)
    else 0
  let Q (n : so10) : ℂ := (MvPolynomial.aeval (gn n) Pq).coeff 2
  -- Show Q(n) = q.1 (ptXO n hn xTest) for every n ∈ nilpotentOrbit n0!
  have hQ_eq : ∀ (n : so10) (hn : n ∈ nilpotentOrbit n0), Q n = q.1 (ptXO n hn xTest) := by
    intro n hn
    obtain ⟨φ, hφ, rfl⟩ := hn
    have hscale : ∀ s : ℂˣ, (s : ℂ) • (φ n0) ∈ nilpotentOrbit n0 := by
      intro s
      obtain ⟨ψ, hψ, hψn0⟩ := scale_mem_nilpotentOrbit s
      refine ⟨φ * ψ, Subgroup.mul_mem _ hφ hψ, ?_⟩
      change φ (ψ n0) = (s : ℂ) • φ n0
      rw [hψn0, map_smul]
    set P := MvPolynomial.aeval (gn (φ n0)) Pq
    have hP_eval : ∀ s : ℂˣ, P.eval (s : ℂ) = q.1 (ptXO ((s : ℂ) • φ n0) (hscale s) xTest) := by
      intro s
      rw [← hPq_eval]
      have : (Polynomial.evalRingHom (s : ℂ)).comp (MvPolynomial.aeval (gn (φ n0))).toRingHom =
          MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun u => u.1 ((ptXO ((s : ℂ) • φ n0) (hscale s) xTest).1 u.2)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro u; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', ptXO, gn]
          split_ifs with h1 h2 <;> simp [map_smul] <;> ring
      exact congr_arg (fun h : MvPolynomial _ ℂ →+* ℂ => h Pq) this
    set val := q.1 (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest)
    have hP_sq : ∀ s : ℂˣ, (P.eval (s : ℂ)) ^ 2 = ((s : ℂ) ^ 2 * val) ^ 2 := by
      intro s
      rw [hP_eval s]
      have h1 : (q.1 (ptXO ((s : ℂ) • φ n0) (hscale s) xTest)) ^ 2 =
          (-384 : ℂ) * invB.1 (ptXO ((s : ℂ) • φ n0) (hscale s) xTest) := by
        have := congr_fun (congr_arg Subtype.val hq_sq) (ptXO ((s : ℂ) • φ n0) (hscale s) xTest)
        simpa using this
      have h2 : val ^ 2 = (-384 : ℂ) * invB.1 (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest) := by
        have := congr_fun (congr_arg Subtype.val hq_sq) (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest)
        simpa using this
      -- Use HasSecondDeg n0 (-4) invB.1 with μ = s⁻¹!
      have hdeg : invB.1 (ptXO ((s : ℂ) • φ n0) (hscale s) xTest) =
          (s : ℂ) ^ 4 * invB.1 (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest) := by
        have htr : ∀ x : spaceXO n0, invB.1 x = (evalMat (matPowPoly 6 (-4)) x).trace :=
          fun x => by simp [invB, trInv, Matrix.trace, Matrix.diag, evalMat, evalCoord, map_sum]
        have hsc := evalMat_matPowPoly_scale 6 (-4) s⁻¹
          (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest) (ptXO ((s : ℂ) • φ n0) (hscale s) xTest) (by
            intro i; simp only [ptXO]
            split_ifs with h1 h2
            · subst h1; simp
            · subst h2; simp
            · simp)
        rw [htr, htr, hsc, Matrix.trace_smul, smul_eq_mul]
        congr 1; simp [zpow_neg]
      rw [h1, hdeg, mul_pow, h2]; ring
    let R := Polynomial.C val * Polynomial.X ^ 2
    have hprod0 : (P - R) * (P + R) = 0 := by
      -- Polynomial vanishes at all nonzero s ∈ ℂ, hence identically 0!
      by_contra hne0
      have hinf : Set.Infinite { s : ℂ | s ≠ 0 } := by
        have heq : ({ s : ℂ | s ≠ 0 } : Set ℂ) = Set.univ \ {0} := by ext s; simp
        rw [heq]; exact Set.infinite_univ.diff (Set.finite_singleton 0)
      have hsub : { s : ℂ | s ≠ 0 } ⊆ ↑(((P - R) * (P + R)).roots.toFinset) := by
        intro s hs
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, R,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have := hP_sq (Units.mk0 s hs)
        simp only [Units.val_mk0] at this
        linear_combination this
      exact hinf ((Finset.finite_toSet _).subset hsub)
    rcases mul_eq_zero.mp hprod0 with hpos | hneg
    · have hPe : P = R := sub_eq_zero.mp hpos
      change P.coeff 2 = val
      rw [hPe]; simp [R]
    · have hPe : P = -R := eq_neg_of_add_eq_zero_left hneg
      have h1 := hP_eval 1
      rw [hPe] at h1
      have hval0 : val = 0 := by
        simp only [Units.val_one, one_smul, Polynomial.eval_neg, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, R] at h1
        have h1' : -val = val := h1
        linear_combination -h1' / 2
      change P.coeff 2 = val
      rw [hPe]; simp [R, hval0]
  -- Step C: Q satisfies the 8-term quadratic identity for ANY B1, B2, B3, B3' : so10!
  have hQ_alt : ∀ B1 B2 B3 B3' : so10,
      (Q (B1 + B2 + B3) - Q (-B1 + B2 + B3) - Q (B1 - B2 + B3) + Q (-B1 - B2 + B3)) -
      (Q (B1 + B2 + B3') - Q (B1 - B2 + B3') - Q (-B1 + B2 + B3') + Q (-B1 - B2 + B3')) = 0 := by
    classical
    intro B1 B2 B3 B3'
    -- Prove for ANY MvPolynomial P by decomposing into monomials (Finsupp.sum)!
    suffices hgen : ∀ P : MvPolynomial (Module.Dual ℂ so10 × ℤ) ℂ,
        let F (n : so10) := (MvPolynomial.aeval (gn n) P).coeff 2
        (F (B1 + B2 + B3) - F (-B1 + B2 + B3) - F (B1 - B2 + B3) + F (-B1 - B2 + B3)) -
        (F (B1 + B2 + B3') - F (B1 - B2 + B3') - F (-B1 + B2 + B3') + F (-B1 - B2 + B3')) = 0 from
      hgen Pq
    intro P
    induction P using MvPolynomial.induction_on' with
    | add p q ihp ihq =>
      dsimp only at ihp ihq ⊢
      simp only [map_add, Polynomial.coeff_add]
      linear_combination ihp + ihq
    | monomial m c =>
      dsimp only
      have haeval : ∀ n : so10, MvPolynomial.aeval (gn n) (MvPolynomial.monomial m c) =
          Polynomial.C (c * ∏ v ∈ m.support, (if v.2 = -1 then v.1 n else if v.2 = 0 then v.1 xTest else 0) ^ (m v)) *
          Polynomial.X ^ (∑ v ∈ m.support.filter (fun v => v.2 = -1), m v) := by
        intro n
        rw [MvPolynomial.aeval_monomial, Polynomial.C_mul, mul_assoc]
        congr 1
        rw [Finsupp.prod]
        have hterm : ∀ v ∈ m.support,
            (gn n v) ^ (m v) =
            Polynomial.C ((if v.2 = -1 then v.1 n else if v.2 = 0 then v.1 xTest else 0) ^ (m v)) *
            Polynomial.X ^ (if v.2 = -1 then m v else 0) := by
          intro v _
          dsimp only [gn]
          split_ifs with h1 h2
          · rw [mul_pow, ← Polynomial.C_pow]
          · simp [Polynomial.C_pow]
          · simp [Polynomial.C_pow]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum, Finset.sum_filter]
      simp_rw [haeval, Polynomial.coeff_C_mul_X_pow]
      set k := ∑ v ∈ m.support.filter (fun v => v.2 = -1), m v
      by_cases hk : 2 = k
      · simp only [hk, ↓reduceIte]
        -- Partition m.support into S_neg = {v | v.2 = -1} and S_other = {v | v.2 ≠ -1}
        let S_neg := m.support.filter (fun v => v.2 = -1)
        let S_oth := m.support.filter (fun v => v.2 ≠ -1)
        have hpart : ∀ n : so10,
            c * ∏ v ∈ m.support, (if v.2 = -1 then v.1 n else if v.2 = 0 then v.1 xTest else 0) ^ (m v) =
            (c * ∏ v ∈ S_oth, (if v.2 = 0 then v.1 xTest else 0) ^ (m v)) *
            ∏ v ∈ S_neg, (v.1 n) ^ (m v) := by
          intro n
          rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun v => v.2 = -1)]
          have h1 : ∏ v ∈ S_neg, (if v.2 = -1 then v.1 n else if v.2 = 0 then v.1 xTest else 0) ^ (m v) =
              ∏ v ∈ S_neg, (v.1 n) ^ (m v) :=
            Finset.prod_congr rfl fun v hv => by rw [if_pos (Finset.mem_filter.mp hv).2]
          have h2 : ∏ v ∈ S_oth, (if v.2 = -1 then v.1 n else if v.2 = 0 then v.1 xTest else 0) ^ (m v) =
              ∏ v ∈ S_oth, (if v.2 = 0 then v.1 xTest else 0) ^ (m v) :=
            Finset.prod_congr rfl fun v hv => by rw [if_neg (Finset.mem_filter.mp hv).2]
          rw [h1, h2]; ring
        simp_rw [hpart]
        -- Since ∑ v ∈ S_neg, m v = 2 and ∀ v ∈ S_neg, 1 ≤ m v, either S_neg = {v} with m v = 2, or S_neg = {v1, v2} with m v1 = m v2 = 1!
        have hge1 : ∀ v ∈ S_neg, 1 ≤ m v := fun v hv =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hv).1)
        have hcard_le : S_neg.card ≤ 2 := by
          have hsum_eq : ∑ v ∈ S_neg, m v = 2 := hk.symm
          have : S_neg.card ≤ ∑ v ∈ S_neg, m v := by
            calc S_neg.card = ∑ _v ∈ S_neg, 1 := by simp
              _ ≤ ∑ v ∈ S_neg, m v := Finset.sum_le_sum hge1
          omega
        have hcard_pos : 1 ≤ S_neg.card := by
          by_contra h0; push Not at h0
          have hemp : S_neg = ∅ := Finset.card_eq_zero.mp (by omega)
          have hsum0 : k = 0 := by change ∑ v ∈ S_neg, m v = 0; rw [hemp]; simp
          omega
        have hquad : ∃ a₁ a₂ : Module.Dual ℂ so10, ∀ n : so10, ∏ v ∈ S_neg, (v.1 n) ^ (m v) = a₁ n * a₂ n := by
          interval_cases hcard : S_neg.card
          · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
            have hmv : m v = 2 := by
              have : k = ∑ u ∈ S_neg, m u := rfl
              rw [hv, Finset.sum_singleton] at this; omega
            refine ⟨v.1, v.1, fun n => ?_⟩
            rw [hv, Finset.prod_singleton, hmv, sq]
          · obtain ⟨v₁, v₂, hne, hv⟩ := Finset.card_eq_two.mp hcard
            have hsum : m v₁ + m v₂ = 2 := by
              have : k = ∑ u ∈ S_neg, m u := rfl
              rw [hv, Finset.sum_pair hne] at this; omega
            have h1 : 1 ≤ m v₁ := hge1 v₁ (by rw [hv]; simp)
            have h2 : 1 ≤ m v₂ := hge1 v₂ (by rw [hv]; simp)
            have hm1 : m v₁ = 1 := by omega
            have hm2 : m v₂ = 1 := by omega
            refine ⟨v₁.1, v₂.1, fun n => ?_⟩
            rw [hv, Finset.prod_pair hne, hm1, hm2, pow_one, pow_one]
        obtain ⟨a₁, a₂, hprod_eq⟩ := hquad
        simp_rw [hprod_eq, map_add, map_sub, map_neg]
        ring
      · simp only [hk, ↓reduceIte]; ring
  -- Evaluate Q on all 8 orbit elements using adjGroup-invariance of q.1!
  have hQ_conj : ∀ (φ : so10 ≃ₗ[ℂ] so10) (hφ : φ ∈ adjGroup so10),
      Q (φ n0) = 48 * ε * toA (φ⁻¹ xTest) 0 3 := by
    intro φ hφ
    rw [hQ_eq (φ n0) ⟨φ, hφ, rfl⟩]
    have hinv := isLoopInvariant_adjGroup_inv (mem_invariantSubringNeg_isLoopInvariant q)
      (Subgroup.inv_mem _ hφ) (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest)
    rw [← hinv]
    have hpt : actXO φ⁻¹ (Subgroup.inv_mem _ hφ) (ptXO (φ n0) ⟨φ, hφ, rfl⟩ xTest) =
        ptXO n0 n0_mem_orbit (φ⁻¹ xTest) := by
      apply Subtype.ext; funext i
      simp only [actXO, ptXO]
      split_ifs <;> simp
    rw [hpt, hq_at_n0]
  exact wd5_witness Q ε hε_ne hQ_conj hQ_alt

end

end OMA.P_mo_83926

/-- Disproof of MO 83926: `𝔰𝔬₁₀(ℂ)` with nilpotent orbit `O_{[3,3,2,2]}` is a counterexample. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83926.main) := fun hmain =>
  OMA.P_mo_83926.not_iso_mvPolynomial (OMA.S_mo_83926.orbitDim OMA.P_mo_83926.n0 / 2)
    (hmain OMA.P_mo_83926.so10 OMA.P_mo_83926.n0 OMA.P_mo_83926.n0_isNilpotent)
