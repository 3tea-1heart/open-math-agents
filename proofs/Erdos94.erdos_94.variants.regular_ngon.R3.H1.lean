import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R3

/-!
# Proof of Erdos94.erdos_94.variants.regular_ngon.R3.H1 (cyclic convex n-gon case)

Credit: @bigdegenenergy

Strategy:
1. Circle-circle intersection in ℝ² (`eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`)
   shows that on a circle each point has at most 2 points at any fixed distance d,
   yielding `distanceMultiplicity P d ≤ P.card`.
2. Discrete convexity (`q3`) shows that whenever `f i ≤ n` for all `i ∈ s`,
   `∑ i ∈ s, f i ^ 2 ≤ ((∑ i ∈ s, f i) / n) * n ^ 2 + ((∑ i ∈ s, f i) % n) ^ 2`.
   Applied to `f = distanceMultiplicity P` with `∑ f = n.choose 2`, this upper-bounds
   the cyclic sum of squares.
3. Direct chord-length counting on `Erdos94.regularNGon n` using the distinct lengths
   `2 * sin (π * m / n)` for `1 ≤ m ≤ n / 2` shows that `regularNGon n` achieves at
   least that exact bound for every `n : ℕ`.
-/

namespace OMA.Erdos94_R3_H1

open EuclideanGeometry

/- ### Step 1: Circle-circle intersection bound on distance multiplicities -/

private lemma q0 {P : Finset ℝ²} {c p : ℝ²} {r d : ℝ}
    (hcr : ∀ q ∈ P, dist q c = r) (hp : p ∈ P) :
    (P.filter fun q => dist p q = d).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ := Finset.two_lt_card.mp h
  simp only [Finset.mem_filter, dist_comm p] at ha hb he
  have hpc : c ≠ p := by
    rintro rfl
    have h0 : r = 0 := by rw [← hcr _ hp, dist_self]
    exact hab ((dist_eq_zero.1 ((hcr a ha.1).trans h0)).trans
      (dist_eq_zero.1 ((hcr b hb.1).trans h0)).symm)
  exact (eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hpc hab
    (hcr a ha.1) (hcr b hb.1) (hcr e he.1) ha.2 hb.2 he.2).elim (hae ·.symm) (hbe ·.symm)

private lemma q1 {P : Finset ℝ²} (hcosp : Cospherical (P : Set ℝ²)) (d : ℝ) :
    distanceMultiplicity P d ≤ P.card := by
  obtain ⟨c, r, hcr⟩ := hcosp
  refine Nat.div_le_of_le_mul ?_
  calc
    _ ≤ ((P ×ˢ P).filter fun x => dist x.1 x.2 = d).card :=
      Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.product_sdiff_diag P ▸ Finset.sdiff_subset))
    _ = ∑ p ∈ P, (P.filter fun q => dist p q = d).card := by
      simp only [Finset.card_filter, Finset.sum_product]
    _ ≤ P.card • 2 := Finset.sum_le_card_nsmul _ _ _ fun p hp => q0 hcr hp
    _ = 2 * P.card := mul_comm ..

/- ### Step 2: Discrete convexity upper bound -/

private lemma q2 {n S x : ℕ} (hx : x ≤ n) :
    S / n * n ^ 2 + (S % n) ^ 2 + x ^ 2 ≤ (S + x) / n * n ^ 2 + ((S + x) % n) ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [Nat.le_zero.1 hx]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < n ∧ S = n * q + r :=
    ⟨_, _, Nat.mod_lt S hn, (Nat.div_add_mod S n).symm⟩
  simp only [add_assoc (n * q), Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr]
  rcases lt_or_ge (r + x) n with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    nlinarith
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
    have htn : t < n := by omega
    rw [ht, Nat.add_div_left _ hn, Nat.add_mod_left, Nat.div_eq_of_lt htn, Nat.mod_eq_of_lt htn]
    nlinarith [mul_add_mul_le_mul_add_mul hx hr.le, congrArg (· ^ 2) ht, congrArg (n * ·) ht]

private lemma q3 {n : ℕ} (s : Finset ℝ) (f : ℝ → ℕ) (hf : ∀ i ∈ s, f i ≤ n) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) / n * n ^ 2 + ((∑ i ∈ s, f i) % n) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at hf
    rw [Finset.sum_cons, Finset.sum_cons, add_comm, add_comm (f a)]
    exact (Nat.add_le_add_right (ih hf.2) _).trans (q2 hf.1)

/- ### Step 3: Exact chord-multiplicity lower bound for `Erdos94.regularNGon n` -/

private noncomputable def q4 (n k : ℕ) : ℝ² :=
  !₂[Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]

private noncomputable def q5 (n m : ℕ) : ℝ :=
  2 * Real.sin (Real.pi * m / n)

private lemma q6 (n k : ℕ) : q4 n (k % n) = q4 n k := by
  refine Function.Periodic.map_mod_nat (fun a => ?_) k
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  unfold q4
  rw [Nat.cast_add, mul_add, add_div, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hn.ne'),
    Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma q8 (n j k : ℕ) : dist (q4 n j) (q4 n (j + k)) = |q5 n k| := by
  have h1 : 2 * Real.pi * j / n = Real.pi * (2 * j + k) / n - Real.pi * k / n := by ring
  have h2 : 2 * Real.pi * (j + k : ℕ) / n = Real.pi * (2 * j + k) / n + Real.pi * k / n := by
    push_cast; ring
  rw [q5, ← Real.sqrt_sq_eq_abs, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [q4, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, h1, h2,
    Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  linear_combination
    4 * Real.sin (Real.pi * k / n) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * (2 * j + k) / n)

private lemma q11 {n k : ℕ} (h0 : 0 < k) (hk : k < n) : 0 < q5 n k := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  refine mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  rw [div_lt_iff₀ this]
  gcongr

private lemma q7 {n a b : ℕ} (ha : a < n) (hb : b < n) (h : q4 n a = q4 n b) : a = b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  by_contra hk
  have h1 := q8 n a k
  rw [← h, dist_self] at h1
  exact (abs_pos.2 (q11 (n := n) (k := k) (by omega) (by omega)).ne').ne h1

private lemma q9 (n : ℕ) : StrictMonoOn (q5 n) (Finset.Icc 1 (n / 2)) := by
  intro a _ b hb h
  rw [Finset.coe_Icc] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have h2 : (b : ℝ) * 2 ≤ n := mod_cast (show b * 2 ≤ n by omega)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  refine mul_lt_mul_of_pos_left
    (Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ (by gcongr)) two_pos
  · exact (neg_nonpos.2 (by positivity)).trans (by positivity)
  · rw [div_le_div_iff₀ hn two_pos, mul_assoc]
    gcongr

private lemma q10 {n k : ℕ} (j : ℕ) (h0 : 0 < k) (hk : k < n) :
    (q4 n j, q4 n (j + k)) ∈ (Erdos94.regularNGon n).offDiag ∧
      dist (q4 n j) (q4 n (j + k)) = q5 n k := by
  have hm : ∀ i, q4 n i ∈ Erdos94.regularNGon n := fun i =>
    Finset.mem_image.2 ⟨i % n, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), q6 n i⟩
  have hp := q11 h0 hk
  have hd : dist (q4 n j) (q4 n (j + k)) = q5 n k := by rw [q8, abs_of_pos hp]
  exact ⟨Finset.mem_offDiag.2 ⟨hm _, hm _, dist_pos.1 (hd ▸ hp)⟩, hd⟩

private lemma q12 {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) :
    n * ({m, n - m} : Finset ℕ).card / 2 ≤
      distanceMultiplicity (Erdos94.regularNGon n) (q5 n m) := by
  refine Nat.div_le_div_right ?_
  have hs : q5 n (n - m) = q5 n m := by
    unfold q5
    rw [Nat.cast_sub (by omega), mul_sub, sub_div,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 (by omega)), Real.sin_pi_sub]
  have hS : ∀ k ∈ ({m, n - m} : Finset ℕ), 0 < k ∧ k < n ∧ q5 n k = q5 n m := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hm1, by omega, trivial⟩, by omega, by omega, hs⟩
  nth_rw 1 [← Finset.card_range n]
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun x => (q4 n x.1, q4 n (x.1 + x.2)))
    (fun x hx => ?_) fun x hx y hy h => ?_
  · obtain ⟨h0, hk, hq⟩ := hS _ (Finset.mem_product.1 hx).2
    exact Finset.mem_filter.2 ⟨(q10 x.1 h0 hk).1, (q10 x.1 h0 hk).2.trans hq⟩
  · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have e := q7 hx.1 hy.1 h1
    have hn : 0 < n := by omega
    have : (x.1 + x.2) % n = (y.1 + y.2) % n :=
      q7 (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by rw [q6, q6]; exact h2)
    rw [← e] at this
    exact Prod.ext e
      ((Nat.ModEq.add_left_cancel' _ this).eq_of_lt_of_lt (hS _ hx.2).2.1 (hS _ hy.2).2.1)

private lemma q14 (n : ℕ) :
    n.choose 2 / n * n ^ 2 + (n.choose 2 % n) ^ 2 ≤
      ∑ u ∈ distanceSet (Erdos94.regularNGon n),
        distanceMultiplicity (Erdos94.regularNGon n) u ^ 2 := by
  refine le_trans ?_ (Finset.sum_le_sum_of_subset
    (s := (Finset.Icc 1 (n / 2)).image (q5 n)) (Finset.image_subset_iff.2 fun m hm => ?_))
  swap
  · rw [Finset.mem_Icc] at hm
    have h := q10 (n := n) (k := m) 0 (by omega) (by omega)
    exact Finset.mem_image.2 ⟨_, h⟩
  rw [Finset.sum_image (q9 n).injOn]
  have big : ∀ m ∈ Finset.Icc 1 ((n - 1) / 2),
      n ^ 2 ≤ distanceMultiplicity (Erdos94.regularNGon n) (q5 n m) ^ 2 := fun m hm => by
    rw [Finset.mem_Icc] at hm
    have := q12 (n := n) (m := m) hm.1 (by omega)
    rw [Finset.card_pair (by omega), Nat.mul_div_cancel _ two_pos] at this
    exact Nat.pow_le_pow_left this 2
  have hsum := Finset.card_nsmul_le_sum _ _ _ big
  rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at hsum
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp
    have hc : (2 * (k + 1)).choose 2 = 2 * (k + 1) * k + (k + 1) := by
      rw [Nat.choose_two_right, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, mul_assoc,
        Nat.mul_div_cancel_left _ two_pos]
      ring
    have hlast := q12 (n := 2 * (k + 1)) (m := k + 1) (by omega) (by omega)
    rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega, Finset.pair_eq_singleton,
      Finset.card_singleton, mul_one, Nat.mul_div_cancel_left _ two_pos] at hlast
    rw [show (2 * (k + 1) - 1) / 2 = k by omega] at hsum
    rw [hc, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), add_zero, Nat.mul_div_cancel_left _ two_pos,
      Finset.sum_Icc_succ_top (by omega)]
    exact Nat.add_le_add hsum (Nat.pow_le_pow_left hlast 2)
  · have hc : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_left_comm,
        Nat.mul_div_cancel_left _ two_pos]
    rw [show (2 * k + 1 - 1) / 2 = k by omega] at hsum
    rw [hc, Nat.mul_div_cancel_left _ (by omega), Nat.mul_mod_right,
      show (2 * k + 1) / 2 = k by omega]
    exact hsum

end OMA.Erdos94_R3_H1

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H1 := by
  intro n P hcard _ hcosp
  have h := OMA.Erdos94_R3_H1.q3 (distanceSet P) (distanceMultiplicity P)
    fun u _ => hcard ▸ OMA.Erdos94_R3_H1.q1 hcosp u
  rw [sum_distanceMultiplicity, hcard] at h
  exact_mod_cast h.trans (OMA.Erdos94_R3_H1.q14 n)
