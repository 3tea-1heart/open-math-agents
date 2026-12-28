import OMAReductions.R_oeis_a007299_R2_H2_R1

-- Reduction oeis-a007299.R2.H2.R1.H3.R1 of step oeis-a007299.R2.H2.R1.H3
-- Credit: @winsid96

/-!
At order N = 4n, search for N binary words of length m = N - 3. The inner
product of two sign words is m minus twice their Hamming distance. H1 bounds
a single sum over ordered pairs including the diagonal. No pairwise distance
constraints or symmetry assumptions are imposed. H2 is an order-independent
gap bound for the off-diagonal column energy.

Transpose the sum of squares and subtract the fixed diagonal. The gap then
forces orthogonal columns. We prove the three-column case of the classical
partial Hadamard completion theorem (Hall, later extended by Verheiden,
https://thesis.caltech.edu/2899/) directly over the integers.

Conjugate N I - P Pᵀ by the diagonal of row products. Every entry is 3 mod 4.
The squared norms of row sums and differences bound the entries by 3 in
absolute value. An entry 3 now means the two rows coincide. Their squared
norms force each distinct row to occur n times. Assign the four rows the
four sign triples of product one, then undo the row signs.
-/

namespace OMA.R_oeis_a007299_R2_H2_R1_H3_R1

open Finset

def H1 : Prop := ∀ n : ℕ, 10000 < n → Odd n →
  ¬ IsPrimePow (4*n-1) → ¬ IsPrimePow (2*n-1) →
  ∃ P : Fin (4*n) → Fin (4*n-3) → ℤ, (∀ i a, P i a = 1 ∨ P i a = -1) ∧
    (∑ i, ∑ j, (∑ a, P i a * P j a)^2) <
      ((4*n-3 : ℕ) : ℤ) * ((4*n : ℕ) : ℤ)^2 + 32

def H2 : Prop := ∀ (k m : ℕ), 5 ≤ m → ∀ P : Fin (4*k) → Fin m → ℤ,
  (∀ i a, P i a = 1 ∨ P i a = -1) →
  (∃ a b, a ≠ b ∧ (∑ i, P i a * P i b) ≠ 0) →
  32 ≤ ∑ a, ∑ b, (if a = b then 0 else (∑ i, P i a * P i b)^2)

section

lemma mul_bit {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

lemma bit_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

lemma bit_parity {m : ℕ} (v : Fin m → ℤ) (hv : ∀ a, v a = 1 ∨ v a = -1)
    (s : Finset (Fin m)) :
    ((∏ a ∈ s, v a) = 1 ∨ (∏ a ∈ s, v a) = -1) ∧
    (∑ a ∈ s, v a) % 4 = ((s.card : ℤ) - 1 + ∏ a ∈ s, v a) % 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_bit (hv a) ih.1, ?_⟩
    rcases ih with ⟨hs, he⟩
    rcases hv a with h | h <;> rcases hs with h' | h' <;>
      rw [h, h'] <;> rw [h'] at he <;> omega

lemma binary_dot {m : ℕ} {u v : Fin m → ℤ}
    (hu : ∀ a, u a = 1 ∨ u a = -1) (hv : ∀ a, v a = 1 ∨ v a = -1) :
    (∑ a, u a * v a) % 4 = ((m : ℤ) - 1 + (∏ a, u a) * (∏ a, v a)) % 4 := by
  simpa only [prod_mul_distrib, card_univ, Fintype.card_fin] using
    (bit_parity (fun a => u a * v a) (fun a => mul_bit (hu a) (hv a)) univ).2

end

section

lemma defect_product {N m : ℕ} (P : Fin N → Fin m → ℤ)
    (hc : ∀ a b, (∑ i, P i a * P i b) = if a = b then (N : ℤ) else 0)
    (D : Fin N → Fin N → ℤ)
    (hd : ∀ i j, D i j = (if i = j then (N : ℤ) else 0) - ∑ a, P i a * P j a) :
    ∀ i j, (∑ k, D i k * D j k) = (N : ℤ) * D i j := by
  have kill (i : Fin N) (b : Fin m) : (∑ k, D i k * P k b) = 0 := by
    have gram : (∑ k, (∑ a, P i a * P k a) * P k b) = P i b * (N : ℤ) := by
      simp_rw [sum_mul, mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum, hc]
      simp
    simp_rw [hd, sub_mul, sum_sub_distrib, gram]
    simp [mul_comm]
  intro i j
  have sub : (∑ k, D i k * ∑ a, P j a * P k a) = 0 := by
    simp_rw [mul_sum, mul_left_comm (D i _) (P j _)]
    rw [sum_comm]
    simp_rw [← mul_sum, kill]
    simp
  simp_rw [hd j, mul_sub, sum_sub_distrib, sub]
  simp [mul_comm]


lemma defect_norm {N : ℕ} {D : Fin N → Fin N → ℤ}
    (diag : ∀ i, D i i = 3)
    (dp : ∀ i j, (∑ k, D i k * D j k) = (N : ℤ) * D i j)
    (i j : Fin N) (u : ℤ) (hu : u * u = 1) :
    (∑ k, (D i k - u * D j k)^2) = 2 * N * (3 - u * D i j) := by
  have f (k : Fin N) : (D i k - u * D j k)^2 =
      D i k * D i k + D j k * D j k - 2 * u * (D i k * D j k) := by
    calc
      _ = D i k * D i k + u * u * (D j k * D j k) - 2 * u * (D i k * D j k) := by ring
      _ = _ := by rw [hu, one_mul]
  simp_rw [f, sum_sub_distrib, sum_add_distrib, ← mul_sum, dp, diag]
  ring

end

section

lemma orient_defect {n : ℕ} (hn : 0 < n)
    (P : Fin (4*n) → Fin (4*n-3) → ℤ) (hp : ∀ i a, P i a = 1 ∨ P i a = -1)
    (hc : ∀ a b, (∑ i, P i a * P i b) = if a = b then ((4*n : ℕ) : ℤ) else 0) :
    ∃ (u : Fin (4*n) → ℤ) (B : Fin (4*n) → Fin (4*n) → ℤ),
      (∀ i, u i = 1 ∨ u i = -1) ∧ (∀ i, B i i = 3) ∧
      (∀ i j, B i j % 4 = 3) ∧
      (∀ i j, (∑ k, B i k * B j k) = ((4*n : ℕ) : ℤ) * B i j) ∧
      ∀ i j, (∑ a, P i a * P j a) + u i * u j * B i j =
        if i = j then ((4*n : ℕ) : ℤ) else 0 := by
  let D (i j : Fin (4*n)) := (if i = j then ((4*n : ℕ) : ℤ) else 0) - ∑ a, P i a * P j a
  let u (i : Fin (4*n)) := ∏ a, P i a
  have hu (i) : u i = 1 ∨ u i = -1 := (bit_parity _ (hp i) univ).1
  have sq (i) := bit_sq (hu i)
  have dd (i) : D i i = 3 := by
    have h (a) := bit_sq (hp i a)
    simp only [D, if_true, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega
  refine ⟨u, fun i j => u i * u j * D i j, hu, ?_, ?_, ?_, ?_⟩
  · intro i
    change u i * u i * D i i = 3
    rw [sq, dd, one_mul]
  · intro i j
    have he : (∑ a, P i a * P j a) % 4 = (((4*n-3 : ℕ) : ℤ) - 1 + u i * u j) % 4 :=
      binary_dot (hp i) (hp j)
    change u i * u j * D i j % 4 = 3
    unfold D
    split <;> rcases mul_bit (hu i) (hu j) with h | h <;> rw [h] at he ⊢ <;> omega
  · intro i j
    have f (k) : u i * u k * D i k * (u j * u k * D j k) =
        u i * u j * (D i k * D j k) := by
      calc
        _ = u k * u k * (u i * u j * (D i k * D j k)) := by ring
        _ = _ := by rw [sq, one_mul]
    simp_rw [f, ← mul_sum, defect_product P hc D (fun _ _ => rfl)]
    ring
  · intro i j
    rw [← mul_assoc (u i * u j), bit_sq (mul_bit (hu i) (hu j)), one_mul]
    unfold D
    ring

end

section

lemma four_rows {n : ℕ} (hn : 0 < n) {B : Fin (4*n) → Fin (4*n) → ℤ}
    (diag : ∀ i, B i i = 3) (mod4 : ∀ i j, B i j % 4 = 3)
    (dp : ∀ i j, (∑ k, B i k * B j k) = ((4*n : ℕ) : ℤ) * B i j) :
    ∃ f : Fin (4*n) → Fin 4, ∀ i j, B i j = if f i = f j then 3 else -1 := by
  classical
  have hb (i j) : B i j = 3 ∨ B i j = -1 := by
    have bound (u : ℤ) (hu : u * u = 1) : 0 ≤ 3 - u * B i j := by
      have he := defect_norm diag dp i j u hu
      have hh : 0 ≤ 2 * ((4*n : ℕ) : ℤ) * (3 - u * B i j) := by
        rw [← he]
        exact sum_nonneg fun _ _ => sq_nonneg _
      exact nonneg_of_mul_nonneg_right hh (by omega)
    have h1 := bound 1 (by decide)
    have h2 := bound (-1) (by decide)
    have hm := mod4 i j
    omega
  have val (i j) : B i j = if B j = B i then 3 else -1 := by
    split
    next h => exact (congrFun h.symm j).trans (diag j)
    next h =>
      rcases hb i j with he | he
      · exfalso
        apply h
        have hz := defect_norm diag dp i j 1 (by decide)
        rw [he] at hz
        norm_num at hz
        funext k
        have hk := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (B i k - B j k))).mp hz
          k (mem_univ k)
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hk)).symm
      · exact he
  have fiber (i) : (univ.filter fun j => B j = B i).card = n := by
    have sq (j) : B i j * B i j = 1 + 8 * (if B j = B i then 1 else 0) := by
      rw [val i j]
      split <;> norm_num
    have he := dp i i
    rw [diag] at he
    simp_rw [sq, sum_add_distrib, ← mul_sum, sum_boole] at he
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
    omega
  let s := univ.image B
  have hs : Fintype.card s = 4 := by
    rw [Fintype.card_coe]
    have h : (4*n) = s.card * n := by
      calc
        _ = ∑ b ∈ s, (univ.filter fun i => B i = b).card := by
          simpa only [card_univ, Fintype.card_fin] using card_eq_sum_card_image B univ
        _ = ∑ _b ∈ s, n := by
          apply sum_congr rfl
          intro b hb'
          obtain ⟨i, _, rfl⟩ := mem_image.mp hb'
          exact fiber i
        _ = _ := by simp
    exact Nat.eq_of_mul_eq_mul_right hn h.symm
  let e := Fintype.equivFinOfCardEq hs
  let g (i) : s := ⟨B i, mem_image_of_mem B (mem_univ i)⟩
  refine ⟨fun i => e (g i), fun i j => ?_⟩
  have iff : e (g i) = e (g j) ↔ B j = B i := by
    rw [e.injective.eq_iff, Subtype.ext_iff]
    exact eq_comm
  change B i j = if e (g i) = e (g j) then 3 else -1
  simpa only [iff] using val i j

end

section

lemma three_columns {n : ℕ} (hn : 0 < n)
    (P : Fin (4*n) → Fin (4*n-3) → ℤ) (hp : ∀ i a, P i a = 1 ∨ P i a = -1)
    (hc : ∀ a b, (∑ i, P i a * P i b) = if a = b then ((4*n : ℕ) : ℤ) else 0) :
    ∃ T : Fin (4*n) → Fin 3 → ℤ, (∀ i k, T i k = 1 ∨ T i k = -1) ∧
      ∀ i j, (∑ a, P i a * P j a) + (∑ k, T i k * T j k) =
        if i = j then ((4*n : ℕ) : ℤ) else 0 := by
  obtain ⟨u, B, hu, diag, mod4, dp, total⟩ := orient_defect hn P hp hc
  obtain ⟨f, hf⟩ := four_rows hn diag mod4 dp
  let v (x : Fin 4) (k : Fin 3) : ℤ := if x.val = 0 ∨ x.val = k.val + 1 then 1 else -1
  have hv : ∀ x k, v x k = 1 ∨ v x k = -1 := by decide
  have dot : ∀ x y, (∑ k, v x k * v y k) = if x = y then 3 else -1 := by decide
  refine ⟨fun i k => u i * v (f i) k, fun i k => mul_bit (hu i) (hv _ k), ?_⟩
  intro i j
  have e (k) : u i * v (f i) k * (u j * v (f j) k) =
      u i * u j * (v (f i) k * v (f j) k) := by ring
  simpa only [e, ← mul_sum, dot, hf] using total i j

lemma complete_array {n : ℕ} (hn : 0 < n)
    (P : Fin (4*n) → Fin (4*n-3) → ℤ) (hp : ∀ i a, P i a = 1 ∨ P i a = -1)
    (hc : ∀ a b, (∑ i, P i a * P i b) = if a = b then ((4*n : ℕ) : ℤ) else 0) :
    ∃ H : Fin (4*n) → Fin (4*n) → ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, (∑ k, H i k * H j k) = if i = j then ((4*n : ℕ) : ℤ) else 0 := by
  obtain ⟨T, ht, h⟩ := three_columns hn P hp hc
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin (4*n-3) ⊕ Fin 3) = 4*n by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega)
  let C (i) := Sum.elim (P i) (T i)
  refine ⟨fun i k => C i (e.symm k), ?_, ?_⟩
  · intro i k
    change C i (e.symm k) = 1 ∨ C i (e.symm k) = -1
    cases e.symm k with
    | inl a => exact hp i a
    | inr a => exact ht i a
  · intro i j
    have he := e.symm.sum_comp (fun k => C i k * C j k)
    rw [Fintype.sum_sum_type] at he
    exact he.trans (h i j)

end

section

lemma row_energy {N m : ℕ} (P : Fin N → Fin m → ℤ) :
    (∑ i, ∑ j, (∑ a, P i a * P j a)^2) =
      ∑ a, ∑ b, (∑ i, P i a * P i b)^2 := by
  have one_row (i) : (∑ j, (∑ a, P i a * P j a)^2) =
      ∑ a, ∑ b, P i a * P i b * ∑ j, P j a * P j b := by
    have t (j a b) : P i a * P j a * (P i b * P j b) =
        P i a * P i b * (P j a * P j b) := by ring
    simp only [sq, sum_mul, mul_sum, t]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp only [mul_comm]
  simp_rw [one_row]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_mul, sq]

lemma energy_split {N m : ℕ} (P : Fin N → Fin m → ℤ)
    (hp : ∀ i a, P i a = 1 ∨ P i a = -1) :
    (∑ i, ∑ j, (∑ a, P i a * P j a)^2) = (m : ℤ) * (N : ℤ)^2 +
      ∑ a, ∑ b, (if a = b then 0 else (∑ i, P i a * P i b)^2) := by
  have h (a b) : (∑ i, P i a * P i b)^2 =
      (if a = b then (N : ℤ)^2 else 0) +
      (if a = b then 0 else (∑ i, P i a * P i b)^2) := by
    split
    next he =>
      subst b
      simp [fun i => bit_sq (hp i a)]
    next => simp
  rw [row_energy]
  have eq (a) : (∑ b, (∑ i, P i a * P i b)^2) = (N : ℤ)^2 +
      ∑ b, (if a = b then 0 else (∑ i, P i a * P i b)^2) := by
    rw [sum_congr rfl (fun b _ => h a b), sum_add_distrib]
    simp
  simp_rw [eq, sum_add_distrib]
  simp

end

theorem main : H1 → H2 → OMA.R_oeis_a007299_R2_H2_R1.H3 := by
  intro search gap n hn ho h4 h2
  obtain ⟨P, hp, h⟩ := search n hn ho h4 h2
  rw [energy_split P hp] at h
  have hc (a b) : (∑ i, P i a * P i b) = if a = b then ((4*n : ℕ) : ℤ) else 0 := by
    split
    next he =>
      subst b
      simp [fun i => bit_sq (hp i a)]
    next he =>
      by_contra hne
      exact (not_le.mpr (lt_of_add_lt_add_left h))
        (gap n _ (by omega) P hp ⟨a, b, he, hne⟩)
  obtain ⟨H, hs, hg⟩ := complete_array (by omega) P hp hc
  refine ⟨Matrix.of H, hs, ?_⟩
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using hg i j

end OMA.R_oeis_a007299_R2_H2_R1_H3_R1
