import OMAReductions.R_oeis_a374140_R1_H2_R2

-- Step oeis-a374140.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a374140.R1.H2.R2
-- Credit: @flash631
-- H1 := ∀ n : ℕ, 5 < n → ∀ y : Fin n → ℝ,     (∀ i, 0 < y i) →     (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) →     (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤       Real.exp 12 * ((n.factorial : ℝ) / (n : ℝ)^n)

/-!
The matrix is symmetric with row sums one. The proof has two parts.

First, a polynomial inner product turns a permanent into a pairing of products
of linear forms. Replacing two distinct factors by an average of repeated factors
bounds this pairing by a sum over all words. Orthogonal columns make the squared
coefficients of that sum explicit.

Second, each cut of the line contributes a nonpositive square to the distance
quadratic form on vectors of sum zero. This controls the sum of the absolute
nonconstant eigenvalues. Overlap of any two rows keeps each one away from
modulus one. The resulting geometric products are bounded by exp 12.
-/

namespace Spz
open Finset MvPolynomial
variable {n : ℕ}

/-- Coefficients in the polynomial inner product receive factorial weights. -/
noncomputable def wt (a : Fin n →₀ ℕ) : ℝ := ∏ i, ((a i).factorial : ℝ)

noncomputable def pair (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ a ∈ p.support, wt a * coeff a p * coeff a q

noncomputable def lin (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, v i • (X i : MvPolynomial (Fin n) ℝ)

/-- Sum over ordered sequences of row indices, allowing repetitions. -/
noncomputable def words (u : Fin n → Fin n → ℝ) (m : ℕ) (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ f : Fin m → Fin n,
    pair ((∏ i, lin (u (f i))) * p) ((∏ i, lin (u (f i))) * p)

end Spz

namespace Spz
open Finset MvPolynomial
variable {n : ℕ}

lemma wick_over (p q : MvPolynomial (Fin n) ℝ) {s : Finset (Fin n →₀ ℕ)}
    (h : p.support ⊆ s) :
    pair p q = ∑ a ∈ s, wt a * coeff a p * coeff a q := by
  exact sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, mul_zero, zero_mul]

lemma wick_symm (p q : MvPolynomial (Fin n) ℝ) : pair p q = pair q p := by
  rw [wick_over p q (subset_union_left (s₂ := q.support)),
      wick_over q p (subset_union_right (s₁ := p.support))]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem pair_le (p q : MvPolynomial (Fin n) ℝ) : 2 * pair p q ≤ pair p p + pair q q := by
  have hp : p.support ⊆ p.support ∪ q.support := subset_union_left
  have hq : q.support ⊆ p.support ∪ q.support := subset_union_right
  rw [wick_over p q hp, wick_over p p hp, wick_over q q hq, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have hw : 0 ≤ wt a := prod_nonneg fun _ _ => Nat.cast_nonneg _
  linarith only [mul_nonneg hw (sq_nonneg (coeff a p - coeff a q))]

lemma wick_add (p q r : MvPolynomial (Fin n) ℝ) :
    pair p (q + r) = pair p q + pair p r := by
  simp only [pair, coeff_add, mul_add, sum_add_distrib]

lemma wick_scale (p q : MvPolynomial (Fin n) ℝ) (c : ℝ) :
    pair p (c • q) = c * pair p q := by
  simp only [pair, coeff_smul, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma wick_biscale (p q : MvPolynomial (Fin n) ℝ) (a b : ℝ) :
    pair (a • p) (b • q) = a * b * pair p q := by
  rw [wick_symm, wick_scale, wick_symm, wick_scale, mul_assoc]

lemma wick_sum (p : MvPolynomial (Fin n) ℝ) (s : Finset (Fin n))
    (q : Fin n → MvPolynomial (Fin n) ℝ) :
    pair p (∑ i ∈ s, q i) = ∑ i ∈ s, pair p (q i) := by
  simp only [pair, coeff_sum, mul_sum]
  exact sum_comm

lemma wick_monomial (a : Fin n →₀ ℕ) (c : ℝ) (q : MvPolynomial (Fin n) ℝ) :
    pair (monomial a c) q = wt a * c * coeff a q := by
  rw [wick_over _ q support_monomial_subset, sum_singleton, coeff_monomial, if_pos rfl]

lemma wick_step (a : Fin n →₀ ℕ) (i : Fin n) :
    wt (a + Finsupp.single i 1) = wt a * (a i + 1 : ℝ) := by
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => ((a j).factorial : ℝ))
    (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, (((a + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : ℝ)) =
      ∏ j ∈ univ.erase i, ((a j).factorial : ℝ) := by
    apply prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (ne_of_mem_erase hj)]
  rw [h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  ring

lemma wick_X (p q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    pair (p * X i) q = pair p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have h : monomial (a + Finsupp.single i 1) c = monomial a c * X i := by
      rw [monomial_add_single, pow_one]
    rw [← h, wick_monomial, wick_monomial, coeff_pderiv, wick_step]
    ring
  | add p r hp hr =>
    have addLeft (x y z : MvPolynomial (Fin n) ℝ) :
        pair (x + y) z = pair x z + pair y z := by
      rw [wick_symm, wick_add, wick_symm z x, wick_symm z y]
    rw [add_mul, addLeft, addLeft, hp, hr]

noncomputable def wickD (u : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :=
  ∑ i, u i • pderiv i p

lemma wick_adjoint (u : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    pair (lin u * p) q = pair p (wickD u q) := by
  rw [wick_symm, lin, sum_mul, wick_sum, wickD, wick_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc, wick_scale, wick_scale, mul_comm (X i), wick_symm q, wick_X]

lemma wick_derivative (v : Fin n → ℝ) (i : Fin n) :
    pderiv i (lin v) = v i • (1 : MvPolynomial (Fin n) ℝ) := by
  rw [lin, map_sum, sum_eq_single i]
  · rw [Derivation.map_smul, pderiv_X_self]
  · intro j _ hj
    rw [Derivation.map_smul, pderiv_X_of_ne hj, smul_zero]
  · exact fun h => (h (mem_univ i)).elim

lemma wick_commute (u v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    wickD u (lin v * p) = (∑ i, u i * v i) • p + lin v * wickD u p := by
  simp only [wickD, pderiv_mul, wick_derivative, smul_mul_assoc, one_mul, smul_add,
    smul_smul, ← mul_smul_comm, sum_add_distrib, sum_smul, mul_sum]

lemma wick_cross (u v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    pair (lin u * lin v * p) (lin u * lin v * p) =
      pair (wickD u (lin u * p)) (wickD v (lin v * p)) +
      (∑ i, u i * v i) * pair (lin u * p) (lin v * p) := by
  have h : lin u * lin v * p = lin v * (lin u * p) := by rw [mul_comm (lin u), mul_assoc]
  calc
    _ = pair (lin u * (lin v * p)) (lin v * (lin u * p)) := congrArg₂ pair (mul_assoc _ _ _) h
    _ = _ := by
      rw [wick_adjoint, wick_commute, wick_add, wick_scale, add_comm,
        wick_symm (lin v * p) (lin v * _), wick_adjoint, wick_symm (lin v * p) (lin u * p)]

theorem smooth (u v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    2 * pair (lin u * lin v * p) (lin u * lin v * p) ≤
      pair (lin u * lin u * p) (lin u * lin u * p) +
      pair (lin v * lin v * p) (lin v * lin v * p) := by
  have h : 2 * ((∑ i, u i * v i) * pair (lin u * p) (lin v * p)) ≤
      (∑ i, u i * u i) * pair (lin u * p) (lin u * p) +
      (∑ i, v i * v i) * pair (lin v * p) (lin v * p) := by
    rw [sum_mul, sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simpa only [wick_biscale] using pair_le (u i • (lin u * p)) (v i • (lin v * p))
  rw [wick_cross, wick_cross u u, wick_cross v v]
  linarith only [h, pair_le (wickD u (lin u * p)) (wickD v (lin v * p))]

lemma wick_expand (u : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (s : Finset (Fin n)) :
    wickD v (∏ i ∈ s, lin (u i)) =
      ∑ j ∈ s, (∑ r, u j r * v r) • (∏ i ∈ s.erase j, lin (u i)) := by
  induction s using Finset.induction_on with
  | empty => simp [wickD]
  | @insert k s hk ih =>
    have hd : ∑ r, v r * u k r = ∑ r, u k r * v r :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [prod_insert hk, wick_commute, hd, ih, mul_sum, sum_insert hk, erase_insert hk]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hk).symm,
      prod_insert (show k ∉ s.erase j from fun h => hk (mem_of_mem_erase h)), mul_smul_comm]

noncomputable def wickPerm (s : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ i, i ∉ s → σ i = i

lemma wick_mem {s : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ wickPerm s ↔ ∀ i, i ∉ s → σ i = i := by
  simp only [wickPerm, mem_filter, mem_univ, true_and]

lemma wick_maps {s : Finset (Fin n)} {k : Fin n} (hk : k ∈ s)
    (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ wickPerm s) : σ k ∈ s := by
  by_contra h
  have he : σ k = k := σ.injective ((wick_mem.mp hσ) (σ k) h)
  exact h (he.symm ▸ hk)

lemma wick_swap (f : Fin n → MvPolynomial (Fin n) ℝ) {s : Finset (Fin n)}
    {k j : Fin n} (hk : k ∉ s) (hj : j ∈ insert k s) :
    (∏ i ∈ (insert k s).erase j, f i) = ∏ i ∈ s, f (Equiv.swap k j i) := by
  symm
  apply prod_equiv (Equiv.swap k j) _ (fun _ _ => rfl)
  intro i
  by_cases hik : i = k
  · simp [hik, hk]
  by_cases hij : i = j
  · subst i
    have hs := (mem_insert.mp hj).resolve_left hik
    simp [hs, Ne.symm hik]
  simp [Equiv.swap_apply_of_ne_of_ne hik hij, hik, hij]

lemma wick_fiber (f : Fin n → Fin n → ℝ) {s : Finset (Fin n)} {k j : Fin n}
    (hk : k ∉ s) (hj : j ∈ insert k s) :
    f j k * (∑ σ ∈ wickPerm s, ∏ i ∈ s, f (Equiv.swap k j (σ i)) i) =
      ∑ τ ∈ wickPerm (insert k s) with τ k = j, ∏ i ∈ insert k s, f (τ i) i := by
  have fix (i : Fin n) (hi : i ∉ insert k s) : Equiv.swap k j i = i :=
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (mem_insert_self _ _) hi).symm
      (ne_of_mem_of_not_mem hj hi).symm
  rw [mul_sum]
  refine sum_bij' (fun σ _ => σ.trans (Equiv.swap k j)) (fun τ _ => τ.trans (Equiv.swap k j))
    ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    refine mem_filter.mpr ⟨wick_mem.mpr ?_, ?_⟩
    · intro i hi
      have his : i ∉ s := fun h => hi (mem_insert_of_mem h)
      rw [Equiv.trans_apply, wick_mem.mp hσ i his, fix i hi]
    · rw [Equiv.trans_apply, wick_mem.mp hσ k hk, Equiv.swap_apply_left]
  · intro τ hτ
    obtain ⟨ht, he⟩ := mem_filter.mp hτ
    apply wick_mem.mpr
    intro i hi
    by_cases h : i = k
    · rw [h, Equiv.trans_apply, he, Equiv.swap_apply_right]
    have hn : i ∉ insert k s := by simp [h, hi]
    rw [Equiv.trans_apply, wick_mem.mp ht i hn, fix i hn]
  · intro σ _
    ext i
    simp only [Equiv.trans_apply, Equiv.swap_apply_self]
  · intro τ _
    ext i
    simp only [Equiv.trans_apply, Equiv.swap_apply_self]
  · intro σ hσ
    rw [prod_insert hk, Equiv.trans_apply, wick_mem.mp hσ k hk, Equiv.swap_apply_left]
    rfl

lemma wick_partial (s : Finset (Fin n)) (u v : Fin n → Fin n → ℝ) :
    pair (∏ i ∈ s, lin (u i)) (∏ i ∈ s, lin (v i)) =
      ∑ σ ∈ wickPerm s, ∏ i ∈ s, ∑ r, u (σ i) r * v i r := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have h : wickPerm (∅ : Finset (Fin n)) = {Equiv.refl _} := by
      ext σ
      rw [wick_mem, mem_singleton]
      exact ⟨fun a => Equiv.ext fun i => a i (notMem_empty i), fun a i _ => by rw [a]; rfl⟩
    simp [h, pair, wt]
  | @insert k s hk ih =>
    have hmap : ∀ σ ∈ wickPerm (insert k s), σ k ∈ insert k s :=
      wick_maps (mem_insert_self _ _)
    rw [← sum_fiberwise_of_maps_to (g := fun σ => σ k) hmap,
      prod_insert hk (f := fun i => lin (v i)), wick_symm, wick_adjoint, wick_expand, wick_sum]
    apply sum_congr rfl
    intro j hj
    rw [wick_scale, wick_symm, wick_swap (fun i => lin (u i)) hk hj,
      ih (fun i => u (Equiv.swap k j i))]
    exact wick_fiber (fun a b => ∑ r, u a r * v b r) hk hj

theorem wick (u v : Fin n → Fin n → ℝ) :
    pair (∏ i, lin (u i)) (∏ i, lin (v i)) =
      (Matrix.of fun i j => ∑ r, u i r * v j r).permanent := by
  have h : wickPerm (univ : Finset (Fin n)) = univ := by
    ext σ
    simp [wick_mem]
  rw [wick_partial, h, Matrix.permanent]
  rfl

end Spz

namespace Spz
open Finset MvPolynomial
variable {n : ℕ}

noncomputable def wordSq (u : Fin n → Fin n → ℝ) (m : ℕ) (a : Fin n →₀ ℕ) : ℝ :=
  ∑ f : Fin m → Fin n, (coeff a (∏ i, lin (u (f i)))) ^ 2

lemma word_gram (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (horth : ∀ j k, ∑ i, u i j * u i k = if j = k then d j else 0) (x : Fin n → ℝ) :
    ∑ i, (∑ j, u i j * x j) ^ 2 = ∑ j, d j * (x j) ^ 2 := by
  have col (k : Fin n) : (∑ i, (∑ j, u i j * x j) * u i k) = d k * x k := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, u i j * u i k) * x j := by
        simp only [Finset.sum_mul, mul_right_comm (u _ _) (x _) (u _ _)]
      _ = _ := by simp [horth, ite_mul]
  have expand (i : Fin n) : (∑ j, u i j * x j) ^ 2 =
      ∑ k, ((∑ j, u i j * x j) * u i k) * x k := by
    rw [pow_two, Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, col, pow_two, mul_assoc]

lemma word_coeff_lin (v : Fin n → ℝ) (a : Fin n →₀ ℕ) (p : MvPolynomial (Fin n) ℝ) :
    coeff a (lin v * p) =
      ∑ j, v j * (if j ∈ a.support then coeff (a - Finsupp.single j 1) p else 0) := by
  simp only [lin, Finset.sum_mul, smul_mul_assoc, MvPolynomial.coeff_sum, coeff_smul,
    smul_eq_mul, coeff_X_mul']

lemma wordSq_step (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (horth : ∀ j k, ∑ i, u i j * u i k = if j = k then d j else 0)
    (m : ℕ) (a : Fin n →₀ ℕ) :
    wordSq u (m + 1) a =
      ∑ j, if j ∈ a.support then d j * wordSq u m (a - Finsupp.single j 1) else 0 := by
  unfold wordSq
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin n)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_comm]
  simp_rw [word_coeff_lin, word_gram u d horth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ a.support <;> simp [hj, Finset.mul_sum]

lemma word_prod_step (a : Fin n →₀ ℕ) (j : Fin n) (F : Fin n → ℕ → ℝ) (r : ℝ)
    (h : F j (a j + 1) = r * F j (a j)) :
    (∏ i, F i ((a + Finsupp.single j 1 : Fin n →₀ ℕ) i)) = r * ∏ i, F i (a i) := by
  calc
    _ = ∏ i, ((if i = j then r else 1) * F i (a i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · subst i
        simpa using h
      · simp [hi]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma word_mass (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (horth : ∀ j k, ∑ i, u i j * u i k = if j = k then d j else 0)
    (m : ℕ) (a : Fin n →₀ ℕ) :
    wt a * wordSq u m a =
      if ∑ i, a i = m then (m.factorial : ℝ) * ∏ i, d i ^ a i else 0 := by
  induction m generalizing a with
  | zero =>
    by_cases ha : a = 0
    · subst a
      simp [wt, wordSq, MvPolynomial.coeff_one]
    · have hs : ∑ i, a i ≠ 0 := by
        intro h
        apply ha
        exact Finsupp.ext fun i => Nat.eq_zero_of_le_zero
          ((Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
            h.le)
      simp [wordSq, MvPolynomial.coeff_one, hs, Ne.symm ha]
  | succ m ih =>
    rw [wordSq_step u d horth, Finset.mul_sum]
    have term (j : Fin n) :
        wt a * (if j ∈ a.support then d j * wordSq u m (a - Finsupp.single j 1) else 0) =
        (a j : ℝ) * (if ∑ i, a i = m + 1 then
          (m.factorial : ℝ) * ∏ i, d i ^ a i else 0) := by
      by_cases hj : j ∈ a.support
      · let t := a - Finsupp.single j 1
        have ht : t + Finsupp.single j 1 = a :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)))
        have hw : wt a = (a j : ℝ) * wt t := by
          rw [← ht]
          apply word_prod_step t j (fun _ k => (k.factorial : ℝ))
          simp [Nat.factorial_succ]
        have hp : (∏ i, d i ^ a i) = d j * ∏ i, d i ^ t i := by
          rw [← ht]
          apply word_prod_step t j (fun i k => d i ^ k)
          rw [pow_succ, mul_comm]
        have hs : (∑ i, a i) = (∑ i, t i) + 1 := by
          rw [← ht]
          simp [Finsupp.single_apply, Finset.sum_add_distrib]
        rw [if_pos hj, hw, hp, hs]
        simp only [Nat.add_right_cancel_iff]
        change (a j : ℝ) * wt t * (d j * wordSq u m t) = _
        rw [mul_assoc, mul_left_comm (wt t), ih t]
        by_cases he : (∑ i, t i) = m
        · rw [if_pos he, if_pos he]
          ring
        · rw [if_neg he, if_neg he, mul_zero, mul_zero]
      · have hz : a j = 0 := by simpa [Finsupp.mem_support_iff] using hj
        simp [hj, hz]
    simp_rw [term]
    rw [← Finset.sum_mul, ← Nat.cast_sum]
    by_cases ha : (∑ i, a i) = m + 1
    · rw [ha, if_pos rfl, if_pos rfl, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    · rw [if_neg ha, if_neg ha, mul_zero]

lemma word_geom (x : ℝ) (hx : 0 ≤ x) (hlt : x < 1) (m : ℕ) :
    (∑ k ∈ range m, x ^ k) ≤ (1 - x)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hlt), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx m)

lemma word_prod_bound (d : Fin n → ℝ) (b : Fin n)
    (hd : ∀ i, 0 ≤ d i) (hb : d b = 1) (hlt : ∀ i, i ≠ b → d i < 1)
    (s : Finset (Fin n →₀ ℕ)) (hs : ∀ a ∈ s, ∑ i, a i = n) :
    (∑ a ∈ s, ∏ i, d i ^ a i) ≤ ∏ j ∈ univ.erase b, (1 - d j)⁻¹ := by
  classical
  let r := univ.erase b
  let pr : (Fin n →₀ ℕ) → ∀ i ∈ r, ℕ := fun a i _ => a i
  let val : (∀ i ∈ r, ℕ) → ℝ := fun f => ∏ i ∈ r.attach, d i.val ^ f i.val i.property
  have hinj : Set.InjOn pr ↑s := by
    intro a ha c hc he
    have hrest (i : Fin n) (hi : i ∈ r) : a i = c i := congrFun (congrFun he i) hi
    have hr : (∑ i ∈ r, a i) = ∑ i ∈ r, c i := Finset.sum_congr rfl hrest
    apply Finsupp.ext
    intro i
    by_cases hi : i = b
    · subst i
      have heq : (∑ i, a i) = ∑ i, c i := (hs a ha).trans (hs c hc).symm
      rw [← Finset.add_sum_erase univ (fun i => a i) (mem_univ b),
        ← Finset.add_sum_erase univ (fun i => c i) (mem_univ b), hr] at heq
      exact Nat.add_right_cancel heq
    · exact hrest i (mem_erase.mpr ⟨hi, mem_univ _⟩)
  have hbox : s.image pr ⊆ r.pi (fun _ => range (n + 1)) := by
    intro f hf
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
    refine mem_pi.mpr fun i _ => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (hs a ha).le
  calc
    _ = ∑ f ∈ s.image pr, val f := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = ∏ i ∈ r.attach, d i.val ^ a i.val
      rw [Finset.prod_attach r (fun i => d i ^ a i),
        ← Finset.mul_prod_erase univ (fun i => d i ^ a i) (mem_univ b), hb, one_pow, one_mul]
    _ ≤ ∑ f ∈ r.pi (fun _ => range (n + 1)), val f :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox fun f _ _ =>
        Finset.prod_nonneg fun i _ => pow_nonneg (hd i.val) _
    _ = ∏ i ∈ r, ∑ k ∈ range (n + 1), d i ^ k :=
      (Finset.prod_sum r (fun _ => range (n + 1)) (fun i k => d i ^ k)).symm
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun k _ => pow_nonneg (hd i) k) ?_
      exact fun i hi => word_geom (d i) (hd i) (hlt i (mem_erase.mp hi).1) _

lemma word_pair (p : MvPolynomial (Fin n) ℝ) (s : Finset (Fin n →₀ ℕ))
    (h : p.support ⊆ s) :
    pair p p = ∑ a ∈ s, wt a * (coeff a p) ^ 2 := by
  simp only [pair, pow_two, ← mul_assoc]
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [MvPolynomial.notMem_support_iff.mp ha, mul_zero]

theorem words_le {n : ℕ} (u : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (b : Fin n)
    (hd : ∀ i, 0 ≤ d i) (hb : d b = 1) (hlt : ∀ i, i ≠ b → d i < 1)
    (horth : ∀ j k, ∑ i, u i j * u i k = if j = k then d j else 0) :
    words u n 1 ≤ (n.factorial : ℝ) * ∏ j ∈ univ.erase b, (1 - d j)⁻¹ := by
  classical
  let P : (Fin n → Fin n) → MvPolynomial (Fin n) ℝ := fun f => ∏ i, lin (u (f i))
  let s := univ.biUnion fun f => (P f).support
  have hs (f : Fin n → Fin n) : (P f).support ⊆ s :=
    fun _ ha => mem_biUnion.mpr ⟨f, mem_univ _, ha⟩
  calc
    words u n 1 = ∑ f : Fin n → Fin n, ∑ a ∈ s, wt a * (coeff a (P f)) ^ 2 := by
      unfold words
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [mul_one]
      exact word_pair (P f) s (hs f)
    _ = ∑ a ∈ s, wt a * wordSq u n a := by
      rw [Finset.sum_comm]
      simp only [wordSq, Finset.mul_sum, P]
    _ = (n.factorial : ℝ) * ∑ a ∈ s.filter (fun a => ∑ i, a i = n), ∏ i, d i ^ a i := by
      simp_rw [word_mass u d horth]
      rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (word_prod_bound d b hd hb hlt _ (fun _ ha => (mem_filter.mp ha).2)) (Nat.cast_nonneg _)

end Spz

namespace Spz
open Finset MvPolynomial
variable {n : ℕ}

noncomputable def rowSum (u : Fin n → Fin n → ℝ) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    pair ((∏ i ∈ s, lin (u (σ i))) * p) ((∏ i ∈ s, lin (u (σ i))) * p)

/-- Insert a factor from a specified slot of the permutation. -/
noncomputable def insertValue (u : Fin n → Fin n → ℝ) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (j : Fin n) (σ : Equiv.Perm (Fin n)) : ℝ :=
  pair ((∏ i ∈ s, lin (u (σ i))) * (lin (u (σ j)) * p))
    ((∏ i ∈ s, lin (u (σ i))) * (lin (u (σ j)) * p))

lemma insert_fresh (u : Fin n → Fin n → ℝ) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (k : Fin n) (hk : k ∉ s) :
    rowSum u (insert k s) p = ∑ σ, insertValue u s p k σ := by
  unfold rowSum insertValue
  apply sum_congr rfl
  intro σ _
  rw [prod_insert hk, mul_comm (lin (u (σ k))), mul_assoc]

lemma prod_fixed (u : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n))
    (k j : Fin n) (hk : k ∉ s) (hj : j ∉ s) :
    ∏ i ∈ s, lin (u ((σ * Equiv.swap k j) i)) = ∏ i ∈ s, lin (u (σ i)) := by
  apply prod_congr rfl
  intro i hi
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
    (show i ≠ k from fun h => hk (h ▸ hi)) (show i ≠ j from fun h => hj (h ▸ hi))]

lemma average_slot (u : Fin n → Fin n → ℝ) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (k j : Fin n) (hk : k ∉ s) :
    rowSum u (insert k s) p ≤ ∑ σ, insertValue u s p j σ := by
  rw [insert_fresh u s p k hk]
  have he : ∑ σ, insertValue u s p j (σ * Equiv.swap k j) = ∑ σ, insertValue u s p j σ :=
    Equiv.sum_comp (Equiv.mulRight (Equiv.swap k j)) (insertValue u s p j)
  by_cases hj : j ∈ s
  · have h (σ : Equiv.Perm (Fin n)) :
        2 * insertValue u s p k σ ≤
          insertValue u s p j σ + insertValue u s p j (σ * Equiv.swap k j) := by
      have hjk : k ∉ s.erase j := fun e => hk (mem_of_mem_erase e)
      have a := prod_fixed u σ (s.erase j) k j hjk (notMem_erase _ _)
      have b (τ : Equiv.Perm (Fin n)) : (∏ i ∈ s, lin (u (τ i))) =
          lin (u (τ j)) * ∏ i ∈ s.erase j, lin (u (τ i)) :=
        (mul_prod_erase _ (fun i => lin (u (τ i))) hj).symm
      unfold insertValue
      rw [b σ, b (σ * Equiv.swap k j), a, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using
        smooth (u (σ j)) (u (σ k)) ((∏ i ∈ s.erase j, lin (u (σ i))) * p)
    have hsum := sum_le_sum (s := univ) fun σ _ => h σ
    rw [sum_add_distrib, he, ← mul_sum] at hsum
    linarith only [hsum]
  · rw [← he]
    refine le_of_eq (sum_congr rfl fun σ _ => ?_)
    unfold insertValue
    rw [prod_fixed u σ s k j hk hj, Equiv.Perm.mul_apply, Equiv.swap_apply_right]

lemma average_step (u : Fin n → Fin n → ℝ) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) (k : Fin n) (hk : k ∉ s) :
    n * rowSum u (insert k s) p ≤ ∑ j, rowSum u s (lin (u j) * p) := by
  calc
    (n : ℝ) * rowSum u (insert k s) p =
        ∑ _j : Fin n, rowSum u (insert k s) p := by simp
    _ ≤ ∑ j, ∑ σ, insertValue u s p j σ :=
      sum_le_sum fun j _ => average_slot u s p k j hk
    _ = _ := by
      unfold rowSum insertValue
      rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Equiv.Perm (Fin n))))]
      apply sum_congr rfl
      intro σ _
      exact Equiv.sum_comp σ (fun j => pair ((∏ i ∈ s, lin (u (σ i))) * (lin (u j) * p))
        ((∏ i ∈ s, lin (u (σ i))) * (lin (u j) * p)))

lemma words_succ (u : Fin n → Fin n → ℝ) (m : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    words u (m+1) p = ∑ j, words u m (lin (u j) * p) := by
  unfold words
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc, mul_comm]

lemma average_induction (u : Fin n → Fin n → ℝ) (s : Finset (Fin n))
    (p : MvPolynomial (Fin n) ℝ) :
    (n : ℝ)^s.card * rowSum u s p ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * words u s.card p := by
  induction s using Finset.induction_on generalizing p with
  | empty => rw [card_empty]; simp [rowSum, words]
  | @insert k s hk ih =>
    rw [card_insert_of_notMem hk, pow_succ, mul_assoc, words_succ]
    refine (mul_le_mul_of_nonneg_left (average_step u s p k hk) (by positivity : 0 ≤ (n : ℝ)^s.card)).trans ?_
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun j _ => ih (lin (u j) * p)

theorem average (u : Fin n → Fin n → ℝ) :
    (n : ℝ)^n * pair (∏ i, lin (u i)) (∏ i, lin (u i)) ≤ words u n 1 := by
  have e (σ : Equiv.Perm (Fin n)) : (∏ i, lin (u (σ i))) = ∏ i, lin (u i) :=
    Equiv.prod_comp σ fun i => lin (u i)
  have h := average_induction u univ 1
  unfold rowSum at h
  simp only [card_univ, Fintype.card_fin, e, mul_one, sum_const, nsmul_eq_mul] at h
  rw [mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ))).mp h

end Spz

namespace Spz
open Finset
variable {n : ℕ}

theorem spectBasis (A : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, A i j = A j i) :
    ∃ (Q : Fin n → Fin n → ℝ) (l : Fin n → ℝ),
      (∀ j k, ∑ i, Q i j * Q i k = if j = k then 1 else 0) ∧
      (∀ i j, ∑ k, Q i k * Q j k = if i = j then 1 else 0) ∧
      (∀ k i, ∑ j, A i j * Q j k = l k * Q i k) ∧
      (∀ i j, ∑ k, Q i k * l k * Q j k = A i j) := by
  have hA : A.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact hsym j i
  let U := hA.eigenvectorUnitary
  refine ⟨(U : Matrix (Fin n) (Fin n) ℝ), hA.eigenvalues, ?_, ?_, ?_, ?_⟩
  · intro j k
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k)
      (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
      (Unitary.coe_mul_star_self U)
    simpa only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro k i
    exact congrFun (hA.mulVec_eigenvectorBasis k) i
  · intro i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hA.spectral_theorem.symm
    simp only [Unitary.conjStarAlgAut_apply] at h
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_apply, id_eq] using h

theorem spectProject (Q : Fin n → Fin n → ℝ)
    (hor : ∀ i j, ∑ k, Q i k * Q j k = if i = j then 1 else 0)
    (y : Fin n → ℝ) (i : Fin n) :
    ∑ k, Q i k * (∑ j, y j * Q j k) = y i := by
  simp_rw [mul_sum, mul_left_comm (Q i _) (y _)]
  rw [sum_comm]
  simp_rw [← mul_sum, hor]
  simp

theorem spectPrincipal (hn : 5 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, A i j = A j i) (hrow : ∀ i, ∑ j, A i j = 1)
    (Q : Fin n → Fin n → ℝ) (l : Fin n → ℝ)
    (hoc : ∀ j k, ∑ i, Q i j * Q i k = if j = k then 1 else 0)
    (hor : ∀ i j, ∑ k, Q i k * Q j k = if i = j then 1 else 0)
    (heig : ∀ k i, ∑ j, A i j * Q j k = l k * Q i k)
    (hgap : ∀ (v : Fin n → ℝ) (l : ℝ), (∀ i, ∑ j, A i j * v j = l * v i) →
      (∃ i j, v i ≠ v j) → |l| ≤ 47/48) :
    ∃ b, l b = 1 ∧ (∀ k, k ≠ b → |l k| ≤ 47/48) ∧
      (∀ k, k ≠ b → ∑ i, Q i k = 0) := by
  let t : Fin n := ⟨0, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, ∑ i, Q i b ≠ 0 := by
    by_contra! hz
    have h := spectProject Q hor (fun _ => 1) t
    simp [hz] at h
  have hb1 : l b = 1 := by
    apply mul_right_cancel₀ hb
    rw [one_mul, mul_sum]
    simp_rw [← heig]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul]
    simp_rw [hsym _ j, hrow, one_mul]
  have hc : ∀ i, Q i b = Q t b := by
    intro i
    by_contra h
    have hle := hgap (fun j => Q j b) (l b) (heig b) ⟨i, t, h⟩
    norm_num [hb1] at hle
  have ht : Q t b ≠ 0 := by
    intro h
    apply hb
    exact sum_eq_zero fun i _ => (hc i).trans h
  have hz (k : Fin n) (hk : k ≠ b) : ∑ i, Q i k = 0 := by
    have h := hoc k b
    rw [if_neg hk] at h
    simp_rw [hc, ← sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right ht
  refine ⟨b, hb1, ?_, hz⟩
  intro k hk
  apply hgap (fun i => Q i k) (l k) (heig k)
  by_contra! he
  have h := hoc k k
  rw [if_pos rfl] at h
  have hzero : ∑ i, Q i k * Q i k = 0 := by
    calc
      _ = ∑ i, Q i k * Q t k := sum_congr rfl fun i _ => congrArg (Q i k * ·) (he i t)
      _ = 0 := by rw [← sum_mul, hz k hk, zero_mul]
  exact zero_ne_one (hzero.symm.trans h)

theorem spectCentered (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (hrow : ∀ i, ∑ j, A i j = 1)
    (hneg : ∀ z : Fin n → ℝ, (∑ i, y i * z i) = 0 →
      (∑ i, ∑ j, z i * A i j * z j) ≤ ∑ i, y i ^ 2 * z i ^ 2)
    (v : Fin n → ℝ) (l : ℝ) (heig : ∀ i, ∑ j, A i j * v j = l * v i)
    (hz : ∑ i, v i = 0) (hunit : ∑ i, v i * v i = 1)
    (S a : ℝ) (hS : ∑ i, y i = S) (ha : ∑ i, y i * v i = a) :
    S ^ 2 * (|l| + l) ≤ 2 * ∑ i, y i ^ 2 * (S * v i - a) ^ 2 := by
  rcases le_total l 0 with hl | hl
  · rw [abs_of_nonpos hl, neg_add_cancel, mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hzero : ∑ i, y i * (S * v i - a) = 0 := by
    simp_rw [mul_sub, mul_left_comm (y _) S, sum_sub_distrib, ← mul_sum, ← sum_mul, hS, ha]
    ring
  have hbound := hneg (fun i => S * v i - a) hzero
  have hinner (i : Fin n) :
      ∑ j, (S * v i - a) * A i j * (S * v j - a) =
        S ^ 2 * l * (v i * v i) - (S * a + a * S * l) * v i + a ^ 2 := by
    calc
      _ = (S * v i - a) * (S * (∑ j, A i j * v j) - (∑ j, A i j) * a) := by
        rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [heig, hrow]; ring
  simp_rw [hinner, sum_add_distrib, sum_sub_distrib, ← mul_sum, hunit, hz] at hbound
  rw [abs_of_nonneg hl]
  linarith [show 0 ≤ ∑ _i : Fin n, a ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

theorem spectMoment (Q : Fin n → Fin n → ℝ)
    (hor : ∀ i j, ∑ k, Q i k * Q j k = if i = j then 1 else 0)
    (y : Fin n → ℝ) (S : ℝ) (a : Fin n → ℝ) (ha : ∀ k, ∑ i, y i * Q i k = a k)
    (i : Fin n) :
    ∑ k, (S * Q i k - a k) ^ 2 = S ^ 2 - 2 * S * y i + ∑ j, y j ^ 2 := by
  have hproj (j : Fin n) : ∑ k, Q j k * a k = y j := by
    simpa only [ha] using spectProject Q hor y j
  have hnorm : ∑ k, a k ^ 2 = ∑ j, y j ^ 2 := by
    calc
      _ = ∑ k, (∑ j, y j * Q j k) * a k := by simp_rw [ha, sq]
      _ = ∑ j, y j ^ 2 := by
        simp_rw [sum_mul, mul_assoc]
        rw [sum_comm]
        simp_rw [← mul_sum, hproj, sq]
  calc
    _ = ∑ k, (S ^ 2 * (Q i k * Q i k) - 2 * S * (Q i k * a k) + a k ^ 2) :=
      sum_congr rfl fun k _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hor, if_pos rfl,
        mul_one, hproj, hnorm]

theorem spectVariance (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (S t : ℝ) (hS : ∑ i, y i = S) (hSpos : 0 < S) (ht : ∑ i, y i ^ 2 = t) :
    ∑ i, y i ^ 2 * (S ^ 2 - 2 * S * y i + t) ≤ S ^ 2 * t := by
  have hvar : 0 ≤ ∑ i, (S ^ 2 * y i ^ 3 - 2 * S * t * y i ^ 2 + t ^ 2 * y i) := by
    apply sum_nonneg
    intro i _
    have h := mul_nonneg (hy i).le (sq_nonneg (S * y i - t))
    linarith
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ht, hS] at hvar
  calc
    _ = ∑ i, (S ^ 2 * y i ^ 2 - 2 * S * y i ^ 3 + t * y i ^ 2) :=
      sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ht]
      apply le_of_mul_le_mul_left _ hSpos
      linarith [mul_nonneg hSpos.le (sq_nonneg t)]

theorem spectrum {n : ℕ} (hn : 5 < n) (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i) (hsym : ∀ i j, A i j = A j i)
    (hrow : ∀ i, ∑ j, A i j = 1) (hdiag : ∀ i, A i i = y i ^ 2)
    (htr : ∑ i, y i ^ 2 ≤ 2)
    (hneg : ∀ z : Fin n → ℝ, (∑ i, y i * z i) = 0 →
      (∑ i, ∑ j, z i * A i j * z j) ≤ ∑ i, y i ^ 2 * z i ^ 2)
    (hgap : ∀ (v : Fin n → ℝ) (l : ℝ), (∀ i, ∑ j, A i j * v j = l * v i) →
      (∃ i j, v i ≠ v j) → |l| ≤ 47/48) :
    ∃ (Q : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (b : Fin n),
      (∀ j k, ∑ i, Q i j * Q i k = if j = k then 1 else 0) ∧
      (∀ i j, ∑ k, Q i k * l k * Q j k = A i j) ∧
      l b = 1 ∧ (∀ i, i ≠ b → |l i| ≤ 47/48) ∧ (∑ i ∈ univ.erase b, |l i|) ≤ 3 := by
  obtain ⟨Q, l, hoc, hor, heig, hrec⟩ := spectBasis A hsym
  obtain ⟨b, hb, hsmall, hz⟩ := spectPrincipal hn A hsym hrow Q l hoc hor heig hgap
  refine ⟨Q, l, b, hoc, hrec, hb, hsmall, ?_⟩
  have hunit (k : Fin n) : ∑ i, Q i k * Q i k = 1 := by rw [hoc, if_pos rfl]
  have htrace : ∑ k, l k = ∑ i, y i ^ 2 := by
    calc
      _ = ∑ k, ∑ i, Q i k * l k * Q i k := by
        apply sum_congr rfl
        intro k _
        simp_rw [mul_comm (Q _ k) (l k), mul_assoc, ← mul_sum, hunit, mul_one]
      _ = _ := by rw [sum_comm]; simp_rw [hrec, hdiag]
  let S := ∑ i, y i
  let a := fun k => ∑ i, y i * Q i k
  have hS : 0 < S := sum_pos (fun i _ => hy i) ⟨b, mem_univ b⟩
  have hp : S ^ 2 * (∑ k ∈ univ.erase b, (|l k| + l k)) ≤ S ^ 2 * (2 * ∑ i, y i ^ 2) := by
    calc
      _ ≤ ∑ k ∈ univ.erase b, 2 * ∑ i, y i ^ 2 * (S * Q i k - a k) ^ 2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro k hk
        exact spectCentered A y hrow hneg (fun i => Q i k) (l k) (heig k)
          (hz k (mem_erase.mp hk).1) (hunit k) S (a k) rfl rfl
      _ ≤ ∑ k, 2 * ∑ i, y i ^ 2 * (S * Q i k - a k) ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg (erase_subset b univ)
        intro k _ _
        exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = 2 * ∑ i, y i ^ 2 * (S ^ 2 - 2 * S * y i + ∑ j, y j ^ 2) := by
        rw [← mul_sum, sum_comm]
        simp_rw [← mul_sum, spectMoment Q hor y S a (fun _ => rfl)]
      _ ≤ 2 * (S ^ 2 * ∑ i, y i ^ 2) :=
        mul_le_mul_of_nonneg_left (spectVariance y hy S _ rfl hS rfl) (by norm_num)
      _ = _ := by ring
  have h := le_of_mul_le_mul_left hp (pow_pos hS 2)
  rw [sum_add_distrib] at h
  have he := sum_erase_add _ l (mem_univ b)
  rw [hb, htrace] at he
  linarith

end Spz

namespace Spz
open Finset OMA.S_oeis_a374140
variable {n : ℕ}

noncomputable def band (i j : Fin n) : ℝ := (toep n id i j : ℝ)

noncomputable def scaled (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => y i * y j * band i j

lemma band_le (i j : Fin n) : 1 ≤ band i j ∧ band i j ≤ (n : ℝ) ∧
    (Nat.dist i.val j.val : ℝ) ≤ band i j := by
  change 1 ≤ ((if i = j then 1 else Nat.dist i.val j.val : ℕ) : ℝ) ∧ _
  simp only [band, toep, Matrix.of_apply, id_eq]
  by_cases h : i = j
  · subst j
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
    simp [hn]
  · have hd := Nat.dist_pos_of_ne (show i.val ≠ j.val from fun he => h (Fin.ext he))
    have hu : Nat.dist i.val j.val ≤ n := by unfold Nat.dist; omega
    rw [if_neg h]
    exact ⟨by exact_mod_cast (show 1 ≤ Nat.dist i.val j.val from hd),
      by exact_mod_cast hu, le_rfl⟩

lemma band_symm (i j : Fin n) : band i j = band j i := by
  simp [band, toep, eq_comm, Nat.dist_comm]

lemma band_tri (i j k : Fin n) : band j k ≤ band i j + band i k := by
  rcases band_le i j with ⟨hij, _, dij⟩
  rcases band_le i k with ⟨hik, _, dik⟩
  by_cases h : j = k
  · subst k
    have h1 : band j j = 1 := by simp [band, toep]
    linarith
  · have ht : (Nat.dist j.val k.val : ℝ) ≤ Nat.dist i.val j.val + (Nat.dist i.val k.val : ℝ) := by
      exact_mod_cast (show Nat.dist j.val k.val ≤ Nat.dist i.val j.val + Nat.dist i.val k.val by
        unfold Nat.dist; omega)
    have h2 : band j k = (Nat.dist j.val k.val : ℝ) := by simp [band, toep, h]
    linarith

lemma scaled_symm (y : Fin n → ℝ) (i j : Fin n) : scaled y i j = scaled y j i := by
  change y i * y j * band i j = y j * y i * band j i
  rw [band_symm i j, mul_comm (y i)]

lemma scaled_ge (y : Fin n → ℝ) (hy : ∀ i, 0 < y i) (i j : Fin n) :
    y i * y j ≤ scaled y i j :=
  le_mul_of_one_le_right (mul_pos (hy i) (hy j)).le (band_le i j).1

lemma scale_bounds (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hr : ∀ i, ∑ j, scaled y i j = 1) :
    (∀ i, 1 ≤ n * (∑ k, y k) * y i) ∧
    (∀ i, n * y i ≤ 2 * ∑ k, y k) ∧ (∑ i, y i ^ 2) ≤ 2 := by
  have total : ∑ j, ∑ k, scaled y j k = (n : ℝ) := by simp [hr]
  have floor (i : Fin n) : 1 ≤ n * (∑ k, y k) * y i := by
    calc
      1 = ∑ k, scaled y i k := (hr i).symm
      _ ≤ ∑ k, y i * y k * (n : ℝ) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (band_le i k).2.1 (mul_pos (hy i) (hy k)).le
      _ = _ := by rw [← sum_mul, ← mul_sum]; ac_rfl
  have cap (i : Fin n) : n * y i ≤ 2 * ∑ k, y k := by
    calc
      (n : ℝ) * y i = ∑ j, ∑ k, scaled y j k * y i := by
        simp_rw [← sum_mul]
        rw [total]
      _ ≤ ∑ j, ∑ k, (scaled y i j * y k + scaled y i k * y j) := by
        refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
        have h := mul_le_mul_of_nonneg_left (band_tri i j k)
          (mul_pos (mul_pos (hy j) (hy k)) (hy i)).le
        simp only [scaled, Matrix.of_apply]
        linarith only [h]
      _ = _ := by
        simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul, hr]
        simp [two_mul]
  refine ⟨floor, cap, ?_⟩
  by_cases hn : n = 0
  · subst n
    simp
  have upper : (∑ i, y i) * (∑ i, y i) ≤ (n : ℝ) := by
    rw [sum_mul_sum, ← total]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => scaled_ge y hy i j
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n by positivity)).mp
  calc
    (n : ℝ) * ∑ i, y i ^ 2 = ∑ i, (n : ℝ) * y i * y i := by
      simp only [mul_sum, sq, mul_assoc]
    _ ≤ ∑ i, (2 * ∑ k, y k) * y i := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (cap i) (hy i).le
    _ ≤ _ := by rw [← mul_sum]; linarith only [upper]

end Spz

namespace Spz
open Finset
variable {n : ℕ}

def closeTo (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => 24 ≤ n ∧ 24 * Nat.dist i.val j.val < n

lemma close_card (i : Fin n) : 8 * (closeTo i).card ≤ n := by
  let f := fun j : Fin n => j.val + n / 24 - i.val
  have near (j : Fin n) (h : j ∈ closeTo i) :
      24 * Nat.dist i.val j.val < n := (mem_filter.mp h).2.2
  have c1 : (closeTo i).card ≤ 2 * (n / 24) + 1 := by
    rw [← card_range (2 * (n / 24) + 1)]
    refine card_le_card_of_injOn f ?_ ?_
    · intro j hj
      apply mem_range.mpr
      have h := near j hj
      unfold Nat.dist at h
      dsimp [f]
      omega
    · intro j hj k hk e
      have h := near j hj
      have g := near k hk
      unfold Nat.dist at h g
      dsimp [f] at e
      exact Fin.ext (by omega)
  by_cases hn : 24 ≤ n
  · omega
  · have h : closeTo i = ∅ := by simp [closeTo, hn]
    simp [h]

lemma far_band (i j : Fin n) (h : j ∉ closeTo i) : (n : ℝ) ≤ 24 * band i j := by
  by_cases hn : 24 ≤ n
  swap
  · have small : (n : ℝ) ≤ 24 := by exact_mod_cast (show n ≤ 24 by omega)
    linarith only [small, (band_le i j).1]
  have hd : n ≤ 24 * Nat.dist i.val j.val := le_of_not_gt fun hlt =>
    h (mem_filter.mpr ⟨mem_univ j, hn, hlt⟩)
  calc
    (n : ℝ) ≤ 24 * (Nat.dist i.val j.val : ℝ) := by exact_mod_cast hd
    _ ≤ _ := by linarith only [(band_le i j).2.2]

theorem overlap (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hr : ∀ i, ∑ j, scaled y i j = 1) (i k : Fin n) :
    1/48 ≤ ∑ j, min (scaled y i j) (scaled y k j) := by
  obtain ⟨floor, cap, _⟩ := scale_bounds y hy hr
  let S := ∑ j, y j
  let bad := closeTo i ∪ closeTo k
  have hS : 0 < S := sum_pos (fun j _ => hy j) ⟨i, mem_univ i⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hc : (4 : ℝ) * bad.card ≤ n := by
    have hu : bad.card ≤ (closeTo i).card + (closeTo k).card := card_union_le _ _
    have ha := close_card i
    have hb := close_card k
    exact_mod_cast (show 4 * bad.card ≤ n by omega)
  have light : 2 * ∑ j ∈ bad, y j ≤ S := by
    apply (mul_le_mul_iff_right₀ hn).mp
    calc
      (n : ℝ) * (2 * ∑ j ∈ bad, y j) = 2 * ∑ j ∈ bad, (n : ℝ) * y j := by
        rw [← mul_sum]; ring
      _ ≤ 2 * ∑ _j ∈ bad, 2 * S :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => cap j)) (by norm_num)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right hc hS.le]
  have row (a j : Fin n) (ha : j ∉ closeTo a) :
      y j ≤ 24 * S * scaled y a j := by
    apply (mul_le_mul_iff_right₀ hn).mp
    calc
      (n : ℝ) * y j ≤ 24 * band a j * y j :=
        mul_le_mul_of_nonneg_right (far_band a j ha) (hy j).le
      _ ≤ 24 * band a j * y j * (n * S * y a) :=
        le_mul_of_one_le_right (by have hb := (band_le a j).1; have h := hy j; positivity)
          (floor a)
      _ = _ := by simp only [scaled, Matrix.of_apply]; ring
  let w := fun j => min (scaled y i j) (scaled y k j)
  have far : ∑ j ∈ badᶜ, y j ≤ 24 * S * ∑ j, w j := by
    calc
      _ ≤ ∑ j ∈ badᶜ, 24 * S * w j := by
        refine sum_le_sum fun j hj => ?_
        have h := mem_compl.mp hj
        have u : j ∉ closeTo i := fun e => h (mem_union_left _ e)
        have v : j ∉ closeTo k := fun e => h (mem_union_right _ e)
        dsimp [w]
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 24 * S)]
        exact le_min (row i j u) (row k j v)
      _ = 24 * S * ∑ j ∈ badᶜ, w j := (mul_sum _ _ _).symm
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
          (by positivity)
        intro j _ _
        exact le_min ((mul_pos (hy i) (hy j)).le.trans (scaled_ge y hy i j))
          ((mul_pos (hy k) (hy j)).le.trans (scaled_ge y hy k j))
  have hs : (∑ j ∈ bad, y j) + ∑ j ∈ badᶜ, y j = S := sum_add_sum_compl bad y
  change 1/48 ≤ ∑ j, w j
  apply (mul_le_mul_iff_right₀ hS).mp
  linarith only [light, far, hs]

end Spz

namespace Spz
open Finset
variable {n : ℕ}

/-- Cancel the weights shared by two rows before bounding the difference. -/
lemma row_diff (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hr : ∀ i, ∑ j, scaled y i j = 1)
    (v : Fin n → ℝ) (b a : Fin n) (hb : ∀ j, v j ≤ v b) (ha : ∀ j, v a ≤ v j)
    (i k : Fin n) :
    ∑ j, scaled y i j * v j - ∑ j, scaled y k j * v j ≤
      47/48 * (v b - v a) := by
  let w := fun j => min (scaled y i j) (scaled y k j)
  have term (j : Fin n) : scaled y i j * v j - scaled y k j * v j ≤
      (scaled y i j - w j) * v b - (scaled y k j - w j) * v a := by
    have x : 0 ≤ scaled y i j - w j := sub_nonneg.mpr (min_le_left _ _)
    have z : 0 ≤ scaled y k j - w j := sub_nonneg.mpr (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left (hb j) x, mul_le_mul_of_nonneg_left (ha j) z]
  have h := sum_le_sum (s := univ) (fun j _ => term j)
  simp_rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, hr] at h
  have hw : 1/48 ≤ ∑ j, w j := overlap y hy hr i k
  linarith only [h, mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (ha b))]

theorem eigen_gap (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hr : ∀ i, ∑ j, scaled y i j = 1) (v : Fin n → ℝ) (l : ℝ)
    (hv : ∀ i, ∑ j, scaled y i j * v j = l * v i)
    (hne : ∃ i j, v i ≠ v j) : |l| ≤ 47/48 := by
  obtain ⟨i,j,hij⟩ := hne
  obtain ⟨b, _, hb⟩ := exists_max_image univ v ⟨i,mem_univ i⟩
  obtain ⟨a, _, ha⟩ := exists_min_image univ v ⟨i,mem_univ i⟩
  have hm : 0 < v b - v a := by
    have := hb i (mem_univ i)
    rcases lt_or_gt_of_ne hij with h | h <;>
      linarith [hb j (mem_univ j), ha i (mem_univ i), ha j (mem_univ j)]
  have bound := row_diff y hy hr v b a (fun j => hb j (mem_univ _)) (fun j => ha j (mem_univ _))
  have h₁ := bound b a
  have h₂ := bound a b
  rw [hv, hv] at h₁ h₂
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_left₀ hm).mp
    linarith only [h₂]
  · apply (mul_le_mul_iff_left₀ hm).mp
    linarith only [h₁]

end Spz

namespace Spz
open Finset
variable {n : ℕ}

noncomputable def cut (k : ℕ) (i : Fin n) : ℝ :=
  if k < i.val then 1 else 0

lemma prefix_cut {a : ℕ} (h : a ≤ n) :
    (∑ k ∈ range n, if k < a then (1 : ℝ) else 0) = a := by
  have he : (range n).filter (fun k => k < a) = range a := by
    ext k
    simp
    omega
  rw [← sum_filter, he]
  simp

lemma cut_dist (i j : Fin n) :
    (Nat.dist i.val j.val : ℝ) = ∑ k ∈ range n, (cut k i - cut k j)^2 := by
  have term (k : ℕ) : (cut k i - cut k j)^2 = cut k i + cut k j -
      2 * (if k < min i.val j.val then (1 : ℝ) else 0) := by
    simp only [cut, lt_min_iff]
    by_cases a : k < i.val <;> by_cases b : k < j.val <;> norm_num [a,b]
  simp_rw [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  unfold cut
  rw [prefix_cut i.isLt.le, prefix_cut j.isLt.le, prefix_cut (min_le_of_left_le i.isLt.le)]
  have h : Nat.dist i.val j.val + 2 * min i.val j.val = i.val + j.val := by
    unfold Nat.dist
    omega
  have hr : (Nat.dist i.val j.val : ℝ) + 2 * (min i.val j.val : ℕ) =
      (i.val : ℝ) + j.val := by exact_mod_cast h
  linarith

lemma cut_sq (u v : Fin n → ℝ) (hu : ∑ i, u i = 0) :
    (∑ i, ∑ j, u i * u j * (v i - v j)^2) ≤ 0 := by
  have term (i j : Fin n) :
      u i * u j * (v i - v j)^2 =
        (u i * v i ^ 2) * u j + u i * (u j * v j ^ 2) -
          2 * ((u i * v i) * (u j * v j)) := by ring
  simp_rw [term, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hu]
  nlinarith only [sq_nonneg (∑ i, u i * v i)]

lemma dist_nonpos (u : Fin n → ℝ) (hu : ∑ i, u i = 0) :
    (∑ i, ∑ j, u i * u j * (Nat.dist i.val j.val : ℝ)) ≤ 0 := by
  simp_rw [cut_dist, mul_sum]
  calc
    _ = ∑ k ∈ range n, ∑ i, ∑ j, u i * u j * (cut k i - cut k j)^2 := by
      rw [sum_comm (s := range n)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ 0 := sum_nonpos fun k _ => cut_sq u (cut k) hu

theorem scaled_nonpos (y : Fin n → ℝ) (z : Fin n → ℝ) (hz : ∑ i, y i * z i = 0) :
    (∑ i, ∑ j, z i * scaled y i j * z j) ≤ ∑ i, y i ^ 2 * z i ^ 2 := by
  let u := fun i => y i * z i
  have bij (i j : Fin n) :
      z i * scaled y i j * z j =
        (if i = j then y i ^ 2 * z i ^ 2 else 0) +
        u i * u j * (Nat.dist i.val j.val : ℝ) := by
    by_cases h : i = j
    · subst j
      simp [scaled, band, OMA.S_oeis_a374140.toep]
      ring
    · simp only [scaled, Matrix.of_apply, band, OMA.S_oeis_a374140.toep, if_neg h,
        id_eq, zero_add, u]
      ring
  simp_rw [bij, sum_add_distrib]
  simpa using add_le_add_right (dist_nonpos u hz) (∑ i, y i ^ 2 * z i ^ 2)

end Spz

namespace Spz
open Finset

lemma exp_endpoint : Real.exp (-(47/12)) ≤ 1/48 := by
  have he : 27/10 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hg : 11/12 ≤ Real.exp (-1/12) := by
    linarith only [Real.add_one_le_exp (-1/12)]
  have h : (48 : ℝ) ≤ Real.exp (47/12) := by
    calc
      (48 : ℝ) ≤ (27/10)^4 * (11/12) := by norm_num
      _ ≤ (Real.exp 1)^4 * Real.exp (-1/12) := by gcongr
      _ = Real.exp (47/12) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
  rw [Real.exp_neg, one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h

lemma exp_line {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 47/48) :
    (1 - x)⁻¹ ≤ Real.exp (4 * x) := by
  have h : Real.exp (-(4 * x)) ≤ 1 - x := by
    calc
      _ = Real.exp ((1-48*x/47) * 0 + 48*x/47 * (-(47/12))) := by congr 1; ring
      _ ≤ (1-48*x/47) * Real.exp 0 + 48*x/47 * Real.exp (-(47/12)) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by ring)
      _ ≤ 1 - x := by
        rw [Real.exp_zero]
        linarith only [mul_le_mul_of_nonneg_left exp_endpoint (by positivity : (0 : ℝ) ≤ 48*x/47)]
  rw [Real.exp_neg] at h
  simpa only [inv_inv, one_div] using one_div_le_one_div_of_le (by positivity) h

theorem spectral_product {n : ℕ} (l : Fin n → ℝ) (b : Fin n)
    (hgap : ∀ i, i ≠ b → |l i| ≤ 47/48)
    (hmass : ∑ i ∈ univ.erase b, |l i| ≤ 3) :
    ∏ i ∈ univ.erase b, (1 - |l i|)⁻¹ ≤ Real.exp 12 := by
  calc
    _ ≤ ∏ i ∈ univ.erase b, Real.exp (4 * |l i|) := by
      refine prod_le_prod ?_ (fun i hi => exp_line (abs_nonneg _) (hgap i (mem_erase.mp hi).1))
      intro i hi
      have h := hgap i (mem_erase.mp hi).1
      exact inv_nonneg.mpr (by linarith only [h])
    _ ≤ _ := by
      rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]
      linarith only [hmass]

end Spz

namespace Spz
open Finset
variable {n : ℕ}

/-- A column factorization gives a bound on the permanent of its Gram matrix. -/
lemma gram_bound (Q : Fin n → Fin n → ℝ) (l : Fin n → ℝ) (b : Fin n)
    (hQ : ∀ j k, ∑ i, Q i j * Q i k = if j = k then 1 else 0)
    (hb : l b = 1) (hgap : ∀ i, i ≠ b → |l i| ≤ 47/48)
    (hmass : ∑ i ∈ univ.erase b, |l i| ≤ 3)
    (a : Fin n → ℝ) (ha : ∀ i, a i * a i = |l i|) :
    (n : ℝ)^n * pair (∏ i, lin (fun j => Q i j * a j)) (∏ i, lin (fun j => Q i j * a j)) ≤
      (n.factorial : ℝ) * Real.exp 12 := by
  let u := fun i j => Q i j * a j
  have horth (j k : Fin n) : ∑ i, u i j * u i k = if j = k then |l j| else 0 := by
    calc
      _ = (∑ i, Q i j * Q i k) * (a j * a k) := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by dsimp [u]; ring
      _ = _ := by rw [hQ]; by_cases e : j = k <;> simp [e, ha]
  have h := words_le u (fun i => |l i|) b (fun i => abs_nonneg _) (by simp [hb])
    (fun i hi => (hgap i hi).trans_lt (by norm_num)) horth
  exact (average u).trans (h.trans (mul_le_mul_of_nonneg_left
    (spectral_product l b hgap hmass) (Nat.cast_nonneg _)))

theorem upper (hn : 5 < n) (y : Fin n → ℝ) (hy : ∀ i, 0 < y i)
    (hr : ∀ i, ∑ j, scaled y i j = 1) :
    (scaled y).permanent ≤ Real.exp 12 * ((n.factorial : ℝ) / (n : ℝ)^n) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : ∀ i, scaled y i i = y i ^ 2 := fun i => by
    simp [scaled, band, OMA.S_oeis_a374140.toep, sq]
  obtain ⟨Q,l,b,hQ,recov,hb,hgap,hmass⟩ :=
    spectrum hn (scaled y) y hy (scaled_symm y) hr hd (scale_bounds y hy hr).2.2
      (scaled_nonpos y) (eigen_gap y hy hr)
  let r := fun j => Real.sqrt |l j|
  let s := fun j => if l j < 0 then -(r j) else r j
  have rr (j : Fin n) : r j * r j = |l j| := Real.mul_self_sqrt (abs_nonneg _)
  have ss (j : Fin n) : s j * s j = |l j| := by
    unfold s
    split <;> simp [rr]
  have rs (j : Fin n) : r j * s j = l j := by
    unfold s
    split
    · rename_i h
      rw [mul_neg, rr, abs_of_neg h, neg_neg]
    · rename_i h
      rw [rr, abs_of_nonneg (le_of_not_gt h)]
  let u := fun i j => Q i j * r j
  let v := fun i j => Q i j * s j
  have cross : (Matrix.of fun i j => ∑ k, u i k * v j k) = scaled y := by
    ext i j
    rw [Matrix.of_apply, ← recov]
    refine sum_congr rfl fun k _ => ?_
    dsimp [u, v]
    linear_combination Q i k * Q j k * rs k
  have hu := gram_bound Q l b hQ hb hgap hmass r rr
  have hv := gram_bound Q l b hQ hb hgap hmass s ss
  have h := pair_le (∏ i, lin (u i)) (∏ i, lin (v i))
  rw [wick, cross] at h
  have hh := mul_le_mul_of_nonneg_left h (pow_pos hnpos n).le
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hnpos n)]
  dsimp [u, v] at hh
  linarith only [hu,hv,hh]

end Spz

theorem OMA.solution : OMA.R_oeis_a374140_R1_H2_R2.H1 := by
  intro n hn y hy hr
  exact Spz.upper hn y hy hr
