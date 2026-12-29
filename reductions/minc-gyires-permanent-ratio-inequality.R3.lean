import OMAStatements.S_minc_gyires_permanent_ratio_inequality

/-!
# Gyires's inequality via weighted squares and an occupancy estimate

Credit: @PythonProgrammer77

The first input is a finite polynomial identity with a small remainder
through order five. The second asks only for a single mean square in
larger orders with small permanent. We prove the error estimate, strictness
and the transition to the three terms of the original question here.
-/

namespace OMA.R_minc_gyires_permanent_ratio_inequality_R3
open Finset Matrix

/-- Polynomial certificate on the affine space of matrices with unit line sums.
The weights and monomials are chosen once for each order. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 5 →
    ∃ r l : ℕ, ∃ (w : Fin r → ℝ) (e : Fin r → Fin n → Fin n → ℕ)
      (q : Fin r → MvPolynomial (Fin n × Fin n) ℝ) (b : Fin l → ℝ)
      (z : Fin l → Fin (2*n) → Fin n × Fin n),
      (∀ i, 0 ≤ w i) ∧ (∑ j, |b j|) ≤ 1 / 10^20 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ,
        (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
        let c := (n.factorial : ℝ) / (n : ℝ)^n
        let X := fun p : Fin n × Fin n => (n : ℝ) * A p.1 p.2
        A.permanent ^ 2 - c * (A * A.transpose).permanent =
          c^2 * ((∑ i, ∑ j, (A i j - (n : ℝ)⁻¹)^2) / 8 +
            (∑ i, w i * (∏ a, ∏ d, X (a,d) ^ e i a d) * (MvPolynomial.eval X (q i))^2) +
            ∑ j, b j * ((∏ t, X (z j t)) - 1 - ∑ t, (X (z j t) - 1)))

/-- The remaining mean square estimate for independent column sampling. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    A ≠ (fun _ _ => (n : ℝ)⁻¹) →
    A.permanent^2 ≤ (n.factorial : ℝ) / (n : ℝ)^n →
    (∑ f : Fin n → Fin n, (A.transpose.submatrix f id).permanent^2) <
      (n : ℝ)^n * A.permanent^2

lemma prod_rest {ι : Type} [DecidableEq ι] (Y : ℝ) (hy : 0 ≤ Y)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 5) (hd : ∀ i, (x i - 1)^2 ≤ 25 * Y)
    (s : Finset ι) (hs : s.card ≤ 10) :
    |(∏ i ∈ s, x i) - 1 - ∑ i ∈ s, (x i - 1)| ≤ 16 ^ s.card * (25 * Y) := by
  induction s using Finset.induction_on with
  | empty => simp [hy]
  | @insert a s h ih =>
    rw [card_insert_of_notMem h] at hs
    specialize ih (by omega)
    rw [prod_insert h, sum_insert h, card_insert_of_notMem h, pow_succ]
    have hc : |(x a - 1) * ∑ i ∈ s, (x i - 1)| ≤ 10 * (25 * Y) := by
      rw [mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i ∈ s, 25 * Y := by
          refine sum_le_sum fun i _ => abs_le.mpr ⟨?_,?_⟩
          · nlinarith only [hd a, hd i, sq_nonneg (x a - 1 + (x i - 1))]
          · nlinarith only [hd a, hd i, sq_nonneg (x a - 1 - (x i - 1))]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.card ≤ 10 by omega))
            (by positivity)
    rw [show x a * (∏ i ∈ s, x i) - 1 - (x a - 1 + ∑ i ∈ s, (x i - 1)) =
      x a * ((∏ i ∈ s, x i) - 1 - ∑ i ∈ s, (x i - 1)) +
      (x a - 1) * ∑ i ∈ s, (x i - 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul (x a)]
    apply (add_le_add (mul_le_mul (hx a) ih (abs_nonneg _) (by norm_num)) hc).trans
    have hu : 1 ≤ (16 : ℝ)^s.card := one_le_pow₀ (by norm_num)
    nlinarith only [hy, mul_le_mul_of_nonneg_right hu hy]

variable {n : ℕ}

lemma positive_var (A : Matrix (Fin n) (Fin n) ℝ)
    (hnj : A ≠ (fun _ _ => (n : ℝ)⁻¹)) :
    0 < ∑ i, ∑ j, (A i j - (n : ℝ)⁻¹)^2 := by
  obtain ⟨i,j,h⟩ : ∃ i j, A i j ≠ (n : ℝ)⁻¹ := by
    by_contra! h
    exact hnj (Matrix.ext fun i j => h i j)
  refine sum_pos' (fun _ _ => by positivity) ⟨i,mem_univ _,?_⟩
  exact sum_pos' (fun _ _ => by positivity) ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩

lemma small (cert : H1) (hn : 1 ≤ n) (hn' : n ≤ 5)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1)
    (hne : A ≠ (fun _ _ => (n : ℝ)⁻¹)) :
    (n.factorial : ℝ) / (n : ℝ)^n * (A * A.transpose).permanent < A.permanent^2 := by
  obtain ⟨r,l,w,e,q,b,z,hw,hb,h⟩ := cert n hn hn'
  specialize h A hr hc
  let X := fun p : Fin n × Fin n => (n : ℝ) * A p.1 p.2
  let Y := ∑ i, ∑ j, (A i j - (n : ℝ)⁻¹)^2
  have hy : 0 < Y := positive_var A hne
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn'
  have hx (p) : 0 ≤ X p := mul_nonneg (by positivity) (ha _ _)
  have hu (p) : |X p| ≤ 5 := by
    rw [abs_of_nonneg (hx _)]
    have h1 : A p.1 p.2 ≤ 1 := by
      rw [← hr p.1]
      exact single_le_sum (fun j _ => ha _ j) (mem_univ _)
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans (by simpa using hn5)
  have hd (p) : (X p - 1)^2 ≤ 25 * Y := by
    have h1 : (A p.1 p.2 - (n : ℝ)⁻¹)^2 ≤ Y :=
      le_trans (single_le_sum (f := fun j => (A p.1 j - (n : ℝ)⁻¹)^2)
        (fun _ _ => sq_nonneg _) (mem_univ p.2))
        (single_le_sum (f := fun i => ∑ j, (A i j - (n : ℝ)⁻¹)^2)
          (fun _ _ => by positivity) (mem_univ p.1))
    rw [show X p - 1 = (n : ℝ) * (A p.1 p.2 - (n : ℝ)⁻¹) by
      unfold X; rw [mul_sub, mul_inv_cancel₀ hn0], mul_pow]
    exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) h1 (sq_nonneg _) (by norm_num)
  let R := fun j => (∏ t, X (z j t)) - 1 - ∑ t, (X (z j t) - 1)
  have hb' : |∑ j, b j * R j| ≤ 1 / 10^20 * (16^10 * (25 * Y)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j, |b j| * (16^10 * (25 * Y)) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have ht : (univ : Finset (Fin (2*n))).card ≤ 10 := by simp; omega
        refine (prod_rest Y hy.le (fun t => X (z j t)) (fun _ => hu _) (fun _ => hd _)
          univ ht).trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (by positivity)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hs : 0 ≤ ∑ i, w i * (∏ a, ∏ d, X (a,d) ^ e i a d) * (MvPolynomial.eval X (q i))^2 :=
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => pow_nonneg (hx _) _)) (sq_nonneg _)
  apply sub_pos.mp
  rw [h]
  apply mul_pos (by positivity)
  change 0 < Y/8 + _ + ∑ j, b j * R j
  linarith only [hy,hs,(abs_le.mp hb').1]

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_455.lean#L5-L57 (via LTS Wiki)
private lemma gram_permanent_identity (m n : ℕ) (A B : Matrix (Fin n) (Fin m) ℝ) :
    (m.factorial : ℝ) * (A.transpose * B).permanent =
      ∑ f : Fin m → Fin n, (A.submatrix f id).permanent * (B.submatrix f id).permanent := by
  have hinner : ∀ σ τ : Equiv.Perm (Fin m),
      ∑ f : Fin m → Fin n,
        (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i) =
      ∏ i : Fin m, (A.transpose * B) ((σ⁻¹ * τ) i) i := by
    intro σ τ
    have hprod : ∀ f : Fin m → Fin n,
        (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i) =
        ∏ j : Fin m, (A (f j) (σ⁻¹ j) * B (f j) (τ⁻¹ j)) := by
      intro f
      have hA : (∏ i : Fin m, A (f (σ i)) i) = ∏ j : Fin m, A (f j) (σ⁻¹ j) := by
        simpa using Equiv.prod_comp σ (fun j : Fin m => A (f j) (σ⁻¹ j))
      have hB : (∏ i : Fin m, B (f (τ i)) i) = ∏ j : Fin m, B (f j) (τ⁻¹ j) := by
        simpa using Equiv.prod_comp τ (fun j : Fin m => B (f j) (τ⁻¹ j))
      rw [hA, hB, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (j : Fin m) (k : Fin n) => A k (σ⁻¹ j) * B k (τ⁻¹ j))]
    have hmul : ∀ j : Fin m,
        (∑ k : Fin n, A k (σ⁻¹ j) * B k (τ⁻¹ j)) = (A.transpose * B) (σ⁻¹ j) (τ⁻¹ j) := by
      intro j
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [hmul]
    simpa [Equiv.Perm.mul_apply] using
      (Equiv.prod_comp τ (fun j : Fin m => (A.transpose * B) (σ⁻¹ j) (τ⁻¹ j))).symm
  calc
    (m.factorial : ℝ) * (A.transpose * B).permanent
        = ∑ _σ : Equiv.Perm (Fin m), (A.transpose * B).permanent := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          ∏ i : Fin m, (A.transpose * B) ((σ⁻¹ * τ) i) i := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Matrix.permanent]
          exact (Equiv.sum_comp (Equiv.mulLeft σ⁻¹)
            (fun ρ : Equiv.Perm (Fin m) => ∏ i : Fin m, (A.transpose * B) (ρ i) i)).symm
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin n,
          (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i) := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => (hinner σ τ).symm
    _ = ∑ f : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
          (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i) := by
          calc
            ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin n,
                (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i)
                = ∑ σ : Equiv.Perm (Fin m), ∑ f : Fin m → Fin n, ∑ τ : Equiv.Perm (Fin m),
                    (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ f : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m),
                    (∏ i : Fin m, A (f (σ i)) i) * (∏ i : Fin m, B (f (τ i)) i) :=
                  Finset.sum_comm
    _ = ∑ f : Fin m → Fin n, (A.submatrix f id).permanent * (B.submatrix f id).permanent := by
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [Matrix.permanent, Matrix.submatrix_apply, id_eq, Finset.sum_mul_sum]

lemma gram_cross (A : Matrix (Fin n) (Fin n) ℝ) :
    2 * (A * A).permanent ≤ (A * A.transpose).permanent + (A.transpose * A).permanent := by
  have h := gram_permanent_identity n n A.transpose A
  have g := gram_permanent_identity n n A.transpose A.transpose
  have k := gram_permanent_identity n n A A
  rw [transpose_transpose] at h g
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n.factorial by positivity)
  rw [mul_add, mul_left_comm _ (2:ℝ), h,g,k,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    nlinarith only [sq_nonneg ((A.transpose.submatrix i id).permanent - (A.submatrix i id).permanent)]

lemma upper (B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, 0 ≤ B i j) (c : ∀ j, ∑ i, B i j = 1) : B.permanent ≤ 1 := by
  classical
  let d : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
    ⟨fun σ => σ, fun _ _ e => Equiv.ext (congrFun e)⟩
  let f : (Fin n → Fin n) → ℝ := fun g => ∏ i, B (g i) i
  calc
    B.permanent = ∑ g ∈ univ.map d, f g := by rw [sum_map]; rfl
    _ ≤ ∑ g, f g := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun g _ _ => prod_nonneg fun i _ => h _ _)
    _ = ∏ i, ∑ j, B j i := by rw [Fintype.prod_sum]
    _ = 1 := by simp [c]

lemma gram_large (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    (A * A.transpose).permanent ≤ 1 := by
  apply upper
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_nonneg fun _ _ => mul_nonneg (ha _ _) (ha _ _)
  · intro j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [sum_comm]
    simp_rw [← sum_mul,hc,one_mul]
    exact hr j

lemma gram_strict (cert : H1) (occ : H2) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1)
    (hne : A ≠ (fun _ _ => (n : ℝ)⁻¹)) :
    (n.factorial : ℝ) / (n : ℝ)^n * (A * A.transpose).permanent < A.permanent^2 := by
  by_cases hs : n ≤ 5
  · exact small cert hn hs A ha hr hc hne
  by_cases hl : A.permanent^2 ≤ (n.factorial : ℝ) / (n : ℝ)^n
  · have h := occ n (by omega) A ha hr hc hne hl
    have g := gram_permanent_identity n n A.transpose A.transpose
    rw [transpose_transpose] at g
    simp_rw [sq] at h
    rw [← g] at h
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_comm (A.permanent^2), sq]
    exact h
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (gram_large A ha hr hc)) (lt_of_not_ge hl)

lemma uniform (n : ℕ) (hn : 1 ≤ n) :
    let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => (n : ℝ)⁻¹
    J * J = J ∧ J.permanent = (n.factorial : ℝ) / (n : ℝ)^n := by
  intro J
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    simp [J]
    field_simp
  · simp [J,Matrix.permanent,Fintype.card_perm,div_eq_mul_inv]

theorem main : H1 → H2 → type_of% @OMA.S_minc_gyires_permanent_ratio_inequality.main := by
  intro cert occ n hn A ha hr hc
  by_cases hu : A = (fun _ _ => (n : ℝ)⁻¹)
  · obtain ⟨h1,h2⟩ := uniform n hn
    have h3 : A.transpose = A := by rw [hu]; rfl
    rw [h3,hu,h1,h2]
    exact ⟨le_of_eq (by ring),iff_of_true (by ring) rfl⟩
  have hut : A.transpose ≠ (fun _ _ => (n : ℝ)⁻¹) := by
    intro e
    exact hu (Matrix.ext fun i j => congrFun (congrFun e j) i)
  have h := gram_strict cert occ hn A ha hr hc hu
  have k := gram_strict cert occ hn A.transpose (fun i j => ha j i) hc hr hut
  rw [Matrix.permanent_transpose, transpose_transpose] at k
  have g := mul_le_mul_of_nonneg_left (gram_cross A)
    (show 0 ≤ (n.factorial : ℝ) / (n : ℝ)^n by positivity)
  have stronger : (n.factorial : ℝ) / (n : ℝ)^n *
      ((A * A.transpose).permanent + (A.transpose * A).permanent +
        2 * (A * A).permanent) < 4 * A.permanent^2 := by
    linarith only [h,k,g]
  exact ⟨stronger.le,iff_of_false (ne_of_gt stronger) hu⟩

end OMA.R_minc_gyires_permanent_ratio_inequality_R3
