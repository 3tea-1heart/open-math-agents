import OMAReductions.R_oeis_a374140_R1_H2_R2_H2_R1

-- Reduction oeis-a374140.R1.H2.R2.H2.R1.H2.R1 of step oeis-a374140.R1.H2.R2.H2.R1.H2
-- Credit: @flash631

/-!
H1 concerns only the ordinary distance matrix. It and the van der Waerden
bound dispose of every cost at least 1/5. A lower bound from the extreme
rows then restricts the squared displacement D to 160 D < 81 n^2.

In H2 each test uses only natural numbers. The vector v/L gives an upper
bound for the product of the unknown identity scaling by removing the row
excess from the diagonal. The vector u/L gives a lower bound for the other
product. Use either the universal cost estimate or the maximum ratio
argument of coordinate_bound. Values of t outside 1,...,n-1 do not matter.

H3 is an additive error estimate for larger orders, in the normalization
used for centered permanent expansions. It requires no exponential.
-/

namespace OMA.R_oeis_a374140_R1_H2_R2_H2_R1_H2_R1
open Finset OMA.S_oeis_a374140 OMA.R_oeis_a374140_R1_H2_R2 OMA.R_oeis_a374140_R1_H2_R2_H2_R1
/-- An upper bound involving just the ordinary distance matrix. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n < 2^56 → ∀ y : Fin n → ℝ,
    (∀ i, 0 < y i) → (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) →
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
      Real.exp (1/5) * ((n.factorial : ℝ)/(n:ℝ)^n)

/-- Bounded integer tests at small orders. The two final options use
a universal or a coordinate-dependent estimate for the cost. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → n < 500 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    let D := ∑ d ∈ Icc 1 (n-1), (Nat.dist (t d) d)^2
    0 < D → 160*D < 81*n^2 →
    ∃ (L : ℕ) (u v : Fin n → ℕ), 0 < L ∧ L ≤ 10^20 ∧
    (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧
    (∑ i, ∑ j, u i * u j * toep n t i j) ≤ n*L^2 ∧
    (∀ i, let s := ∑ j, v i * v j * toep n id i j
          L^2 ≤ s ∧ s ≤ L^2 + v i^2) ∧
    let P := n^n * ((∏ i, v i)^2 * (toep n id).permanent)
    let Q := max (n.factorial * (L^n)^2) (n^n * ((∏ i, u i)^2 * (toep n t).permanent))
    (81*n^2*P ≤ (81*n^2+32*D)*Q ∨
      ((∀ i, let s := ∑ j, u i * u j * toep n t i j
             s ≤ L^2 ∧ 256*L^2 ≤ 256*s + u i^2) ∧
       ∀ i, 257*L^2*P ≤ (257*L^2 + 256*u i^2*D)*Q))

/-- An additive bound in units of the van der Waerden minimum.
Only small nonzero displacements enter. -/
def H3 : Prop := ∀ n : ℕ, 500 ≤ n → n < 2^56 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    ∀ (x y : Fin n → ℝ) (m : ℝ),
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    (∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1) →
    (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) →
    (∀ i, m ≤ x i) → (∃ i, x i = m) →
    let D := ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2
    0 < D → 160*D < 81*(n:ℝ)^2 → m^2*D < 1/5 →
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent -
      (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent ≤
      (m^2*D) * ((n.factorial:ℝ)/(n:ℝ)^n)

namespace Fg
open OMA.R_oeis_a374140_R1_H2_R2_H2_R1.Spz
variable {n : ℕ}

/-- Two rows control the smallest scaling coordinate. The last inequality is
an explicit sum of squares after clearing positive denominators. -/
theorem scale_certificate (w d z : ℝ) (hw : 0 < w) (hd : 0 < d)
    (ha : w * (1+d) * (d + z^2) ≤ 4*d) (hb : 4*d ≤ w * (3*d + 4*d*z - z^2)) :
    32/81 < w := by
  let F := (d+2)*(d+z^2) - 4*d*(1+z)
  let G := 3*d + 4*d*z - z^2
  have hf : F ≤ 0 := by
    apply (mul_le_mul_iff_right₀ hw).mp
    rw [mul_zero]
    dsimp [F]
    linarith only [ha,hb]
  have hq : 8*G - 9*F < 81*d := by
    dsimp [F,G]
    have hp := mul_nonneg hd.le (sq_nonneg (3*z - 749/120))
    linarith only [hp, sq_nonneg (3*d - 611/120*z), sq_nonneg z, hd]
  have hg : 8*(3*d + 4*d*z - z^2) < 81*d := by
    unfold G at hq
    linarith only [hf,hq]
  apply (mul_lt_mul_iff_left₀ hd).mp
  linarith only [hb, mul_lt_mul_of_pos_left hg hw]

lemma row_floor (a : Fin n → ℕ) (hp : ∀ j, 1 ≤ a j)
    (hc : ∀ k : ℕ, (univ.filter (fun j => a j ≤ k)).card ≤ 2*k+1)
    (d : ℝ) (hd : 0 < d) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hu : ∀ i, v i ≤ d)
    (z : ℝ) (hz : ∑ j, v j = (n : ℝ)*z) :
    (n : ℝ)^2 * (d+z^2) ≤ 4*d*∑ j, (a j : ℝ)*(1+v j) := by
  have h := weighted_row a hp hc d hd v hv hu
  rw [hz] at h
  have base := weighted_row a hp hc 1 (by norm_num) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => le_rfl)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at base
  simp only [mul_add, mul_one, sum_add_distrib]
  linarith only [h, mul_le_mul_of_nonneg_left base hd.le]

lemma uniform_floor (m : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (hn : 5 < n) (hc : ∀ j, x j = m)
    (hr : ∀ k, ∑ j, x k * x j * (toep n t k j : ℝ) = 1) :
    32/81 < m^2 * (n : ℝ)^2 := by
  have h : (1 : ℝ) ≤ ∑ _j : Fin n, m^2 * (n : ℝ) := by
    rw [← hr i]
    refine sum_le_sum fun j _ => ?_
    rw [hc, hc, ← sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (row_counts hn t ht i).2.2 j) (sq_nonneg _)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- Use the extremal rows and the complement of the row at the minimum. -/
theorem minimum_scaling (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (x : Fin n → ℝ) (m : ℝ) (hx : ∀ i, 0 < x i)
    (hr : ∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1)
    (hm : ∀ i, m ≤ x i) (he : ∃ i, x i = m) :
    32/81 < m^2 * (n : ℝ)^2 := by
  obtain ⟨i,hi⟩ := he
  have mp : 0 < m := hi ▸ hx i
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let v := fun j => x j / m - 1
  have hv (j : Fin n) : 0 ≤ v j := sub_nonneg.mpr ((one_le_div mp).mpr (hm j))
  have xv (j : Fin n) : m * (1+v j) = x j := by
    unfold v
    field_simp
    ring
  have vi : v i = 0 := by simp [v, hi, mp.ne']
  obtain ⟨k,_,hk⟩ := exists_max_image univ v ⟨i,mem_univ _⟩
  let d := v k
  have hu : ∀ j, v j ≤ d := fun j => hk j (mem_univ j)
  by_cases hd : 0 < d
  swap
  · have hc (j : Fin n) : x j = m := by
      have hz : v j = 0 := le_antisymm ((hu j).trans (le_of_not_gt hd)) (hv j)
      simpa [hz] using (xv j).symm
    exact uniform_floor m x i t ht hn hc hr
  let z := (∑ j, v j) / n
  have hz : ∑ j, v j = n * z := by unfold z; field_simp
  have rows (a : Fin n) : m^2 * (1+v a) *
      (∑ j, (toep n t a j : ℝ) * (1+v j)) = 1 := by
    refine Eq.trans ?_ (hr a)
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← xv a, ← xv j]
    ring
  apply scale_certificate _ d z (by positivity) hd
  · obtain ⟨⟨hp,hc⟩,_⟩ := row_counts hn t ht k
    have h := row_floor (fun j => toep n t k j) hp hc d hd v hv hu z hz
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ m^2 * (1+d) by positivity)
    have hk' : m^2 * (1+d) * (∑ j, (toep n t k j : ℝ) * (1+v j)) = 1 := rows k
    have h₂ := congrArg (fun c : ℝ => 4*d*c) hk'
    linarith only [h₁, h₂]
  · obtain ⟨_,⟨hp,hc⟩,hmax⟩ := row_counts hn t ht i
    have h := row_floor (fun j => n - toep n t i j) hp hc d hd v hv hu z hz
    have e : (∑ j, ((n - toep n t i j : ℕ) : ℝ) * (1+v j)) =
        (n : ℝ)^2 * (1+z) - ∑ j, (toep n t i j : ℝ) * (1+v j) := by
      simp_rw [Nat.cast_sub (hmax _), sub_mul, sum_sub_distrib, ← mul_sum]
      rw [sum_add_distrib, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e] at h
    have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg m)
    have h₂ := rows i
    rw [vi, add_zero, mul_one] at h₂
    linarith only [h₁, congrArg (fun c : ℝ => 4*d*c) h₂]

/-- A logarithm bound for the energy of a positive vector in a symmetric
stochastic matrix. No irreducibility or strict positivity of W is needed. -/
lemma stochastic_prod (W : Fin n → Fin n → ℝ) (z : Fin n → ℝ)
    (hp : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (hr : ∀ i, ∑ j, W i j = 1) (hz : ∀ i, 0 < z i)
    (hb : (∑ i, ∑ j, z i * z j * W i j) ≤ (n : ℝ)) :
    (∏ i, z i) ≤ 1 := by
  have hc (j : Fin n) : ∑ i, W i j = 1 := by
    simp_rw [fun i => hs i j]
    exact hr j
  have hl := sum_le_sum (s := univ) fun (i : Fin n) _ =>
    sum_le_sum (s := univ) fun (j : Fin n) _ =>
      mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (mul_pos (hz i) (hz j))) (hp i j)
  have hcol : (∑ i, ∑ j, Real.log (z j) * W i j) = ∑ j, Real.log (z j) := by
    rw [sum_comm]
    simp_rw [← mul_sum, hc, mul_one]
  simp only [Real.log_mul (hz _).ne' (hz _).ne', add_mul, sub_mul, one_mul,
    sum_add_distrib, sum_sub_distrib] at hl
  rw [hcol] at hl
  simp only [← mul_sum, hr, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  apply (Real.log_le_log_iff (prod_pos fun i _ => hz i) one_pos).mp
  rw [Real.log_prod (fun i _ => (hz i).ne'), Real.log_one]
  linarith only [hl, hb]

/-- Any positive test vector whose rescaling has row excess at most
the diagonal bounds the scaling product from above. A second test
vector of total energy at most n gives a lower bound. -/
lemma product_sandwich (A : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 < A i j)
    (hs : ∀ i j, A i j = A j i) (v u : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    (hl : ∀ i, 1 ≤ ∑ j, v i * v j * A i j)
    (hh : ∀ i, (∑ j, v i * v j * A i j) ≤ 1 + v i * v i * A i i)
    (hb : (∑ i, ∑ j, u i * u j * A i j) ≤ (n : ℝ)) :
    (∏ i, u i) ≤ ∏ i, v i := by
  let S := fun i j => v i * v j * A i j
  let W := fun i j => S i j - if j = i then (∑ k, S i k) - 1 else 0
  have hpos (i j) : 0 ≤ W i j := by
    by_cases hij : j = i
    · subst j
      simp only [W, S, if_true]
      linarith only [hh i]
    · simp only [W, if_neg hij, sub_zero]
      exact (mul_pos (mul_pos (hv i) (hv j)) (ha i j)).le
  have hw (i j) : W i j ≤ S i j := by
    apply sub_le_self
    split
    · exact sub_nonneg.mpr (hl i)
    · exact le_rfl
  have hsym (i j) : W i j = W j i := by
    by_cases hij : i = j
    · rw [hij]
    simp only [W, if_neg hij, if_neg (Ne.symm hij), sub_zero, S, hs i j, mul_comm (v i) (v j)]
  have hrow (i) : ∑ j, W i j = 1 := by
    simp only [W, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    ring
  let z := fun i => u i / v i
  have hz (i) : 0 < z i := div_pos (hu i) (hv i)
  have he : (∑ i, ∑ j, z i * z j * W i j) ≤ (n : ℝ) := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hb
    refine le_trans (mul_le_mul_of_nonneg_left (hw i j) (mul_pos (hz i) (hz j)).le) ?_
    exact le_of_eq (by dsimp [z,S]; have a := hv i; have b := hv j; field_simp)
  have h := stochastic_prod W z hpos hsym hrow hz he
  unfold z at h
  rw [prod_div_distrib, div_le_one (prod_pos (fun i _ => hv i))] at h
  exact h

lemma nat_shift (a b : ℕ) : ((Nat.dist a b : ℕ) : ℝ)^2 = ((a : ℝ) - b)^2 := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h]

/-- A one-sided row residual gives a certified lower bound for every
coordinate of an unknown scaling. The factor 256 can be replaced by
any positive number, with a corresponding change of 257. -/
lemma coordinate_bound (A : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 < A i j)
    (x u : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hu : ∀ i, 0 < u i)
    (hr : ∀ i, ∑ j, x i * x j * A i j = 1)
    (hb : ∀ i, (∑ j, u i * u j * A i j) ≤ 1)
    (hd : ∀ i, 1 ≤ (∑ j, u i * u j * A i j) + u i * u i * A i i / 256)
    (i : Fin n) : 256 * u i ^ 2 ≤ 257 * x i ^ 2 := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun j => x j / u j) ⟨i, mem_univ _⟩
  have hpair (l : Fin n) : u l * u k ≤ x l * x k := by
    calc
      u l * u k = (u l * u k) * (∑ j, x l * x j * A l j) := by rw [hr, mul_one]
      _ ≤ (x l * x k) * (∑ j, u l * u j * A l j) := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun j _ => ?_
        have hj := (div_le_div_iff₀ (hu j) (hu k)).mp (hk j (mem_univ j))
        have q := mul_le_mul_of_nonneg_left hj (mul_pos (mul_pos (hu l) (hx l)) (ha l j)).le
        linarith only [q]
      _ ≤ x l * x k := mul_le_of_le_one_right (mul_pos (hx l) (hx k)).le (hb l)
  have hsub : (∑ j ∈ univ.erase k, u k * u j * A k j) ≤
      ∑ j ∈ univ.erase k, x k * x j * A k j := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (ha k j).le
    simpa only [mul_comm (u j), mul_comm (x j)] using hpair j
  have hkk : 256*x k^2 ≤ 257*u k^2 := by
    have he := hr k
    have he' := hd k
    rw [← sum_erase_add _ _ (mem_univ k)] at he he'
    apply (mul_le_mul_iff_left₀ (ha k k)).mp
    linarith only [he, he', hsub]
  have hs := pow_le_pow_left₀ (mul_pos (hu i) (hu k)).le (hpair i) 2
  rw [mul_pow, mul_pow] at hs
  apply (mul_le_mul_iff_left₀ (pow_pos (hu k) 2)).mp
  linarith only [hs, mul_le_mul_of_nonneg_left hkk (sq_nonneg (x i))]

/-- Transfer three tests on integer vectors to the unique positive
scaling. L is the denominator of the candidate vector. -/
lemma integral_tests (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hr : ∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1)
    (L : ℕ) (hL : 0 < L) (u : Fin n → ℕ) (hu : ∀ i, 0 < u i) :
    let S := fun i => ∑ j, u i * u j * toep n t i j
    (((∑ i, S i) ≤ n * L^2) → ((∏ i, u i : ℕ) : ℝ) ≤ (L:ℝ)^n * ∏ i, x i) ∧
    ((∀ i, L^2 ≤ S i ∧ S i ≤ L^2 + u i^2) →
      (L:ℝ)^n * ∏ i, x i ≤ ((∏ i, u i : ℕ) : ℝ)) ∧
    ((∀ i, S i ≤ L^2 ∧ 256*L^2 ≤ 256*S i + u i^2) →
      ∀ i, 256*(u i:ℝ)^2 ≤ 257*(L:ℝ)^2*x i^2) := by
  intro S
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hq := pow_pos hl 2
  let A := fun i j => (toep n t i j : ℝ) / (L:ℝ)^2
  let w := fun i => (L:ℝ) * x i
  let z := fun i => (u i : ℝ)
  have ha (i j) : 0 < A i j := div_pos (PTCost.positive ht i j) hq
  have hs (i j) : A i j = A j i := by dsimp [A]; rw [PTCost.symmetric t i j]
  have hw (i) : 0 < w i := mul_pos hl (hx i)
  have hz (i) : 0 < z i := by dsimp [z]; exact_mod_cast hu i
  have hd (i) : z i * z i * A i i = (u i:ℝ)^2 / (L:ℝ)^2 := by
    simp [z, A, toep, sq, div_eq_mul_inv]
  have he (i) : (∑ j, w i * w j * A i j) = 1 := by
    refine Eq.trans ?_ (hr i)
    refine sum_congr rfl fun j _ => ?_
    dsimp [w,A]
    field_simp
  have hf (i) : (∑ j, z i * z j * A i j) = (S i:ℝ) / (L:ℝ)^2 := by
    dsimp [S,z,A]
    simp only [← mul_div_assoc, ← sum_div, Nat.cast_sum, Nat.cast_mul]
  have ew : (∏ i, w i) = (L:ℝ)^n * ∏ i, x i := by simp [w,prod_mul_distrib]
  have ez : (∏ i, z i) = ((∏ i, u i : ℕ) : ℝ) := by simp [z]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [← ew, ← ez]
    apply product_sandwich A ha hs w z hw hz (fun i => (he i).ge)
    · intro i
      rw [he]
      exact le_add_of_nonneg_right (mul_pos (mul_pos (hw i) (hw i)) (ha i i)).le
    · simp_rw [hf, ← sum_div]
      apply (div_le_iff₀ hq).mpr
      exact_mod_cast h
  · intro h
    rw [← ew, ← ez]
    apply product_sandwich A ha hs z w hz hw
    · intro i
      rw [hf, one_le_div hq]
      exact_mod_cast (h i).1
    · intro i
      rw [hf, hd, ← div_self hq.ne', ← add_div, div_le_div_iff_of_pos_right hq]
      exact_mod_cast (h i).2
    · simp [he]
  · intro h i
    have hb (k) : (∑ j, z k * z j * A k j) ≤ 1 := by
      rw [hf, div_le_one hq]
      exact_mod_cast (h k).1
    have hv (k) : 1 ≤ (∑ j, z k * z j * A k j) + z k * z k * A k k / 256 := by
      rw [hf, hd]
      have q : 256*(L:ℝ)^2 ≤ 256*(S k:ℝ) + (u k:ℝ)^2 := by exact_mod_cast (h k).2
      field_simp
      linarith only [q]
    have r := coordinate_bound A ha w z hw hz he hb hv i
    dsimp [w,z] at r
    rw [mul_pow, ← mul_assoc] at r
    exact r

lemma zero_order (t : ℕ → ℕ)
    (hz : (∑ d ∈ Icc 1 (n-1), (Nat.dist (t d) d)^2) = 0) :
    toep n t = toep n id := by
  ext i j
  by_cases he : i = j
  · simp [toep, he]
  have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
  have hd : Nat.dist i.val j.val ∈ Icc 1 (n-1) := by
    rw [mem_Icc]
    unfold Nat.dist
    omega
  have h := single_le_sum (f := fun d => (Nat.dist (t d) d)^2)
    (fun d _ => Nat.zero_le _) hd
  rw [hz] at h
  have hh : t (Nat.dist i.val j.val) = Nat.dist i.val j.val := by
    have h' : Nat.dist (t (Nat.dist i.val j.val)) (Nat.dist i.val j.val) = 0 :=
      by simpa using (Nat.eq_zero_of_le_zero h)
    exact Nat.eq_of_dist_eq_zero h'
  simp [toep, he, hh]

lemma displacement (t : ℕ → ℕ) :
    ((∑ d ∈ Icc 1 (n-1), (Nat.dist (t d) d)^2 : ℕ) : ℝ) =
      ∑ d ∈ Icc 1 (n-1), ((t d:ℝ) - d)^2 := by
  simp only [Nat.cast_sum, Nat.cast_pow, nat_shift]

/-- Clear the denominator in a certified lower bound for the cost. -/
lemma compare_num (a b P Q : ℕ) (c : ℝ) (ha : 0 < a)
    (hb : (b:ℝ) ≤ (a:ℝ)*c) (h : a*P ≤ (a+b)*Q) :
    (P:ℝ) ≤ Real.exp c * (Q:ℝ) := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast ha
  have ub : (a:ℝ) + b ≤ a * Real.exp c := by
    linarith only [hb, mul_le_mul_of_nonneg_left (Real.add_one_le_exp c) ap.le]
  apply (mul_le_mul_iff_right₀ ap).mp
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ub (Nat.cast_nonneg Q))
  exact_mod_cast h

/-- The second integer is a lower bound obtained in two ways. Use the
larger of the trial product and the van der Waerden estimate. -/
lemma transfer (hn : 0 < n) (t : ℕ → ℕ) (x y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i) (c : ℝ) (L : ℕ) (hL : 0 < L) (u v : Fin n → ℕ)
    (hu : ((∏ i, u i : ℕ) : ℝ) ≤ (L:ℝ)^n * ∏ i, x i)
    (hv : (L:ℝ)^n * ∏ i, y i ≤ ((∏ i, v i : ℕ) : ℝ))
    (hvd : (n.factorial:ℝ)/(n:ℝ)^n ≤
      (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent)
    (h : ((n^n * ((∏ i, v i)^2 * (toep n id).permanent) : ℕ) : ℝ) ≤ Real.exp c *
      ((max (n.factorial * (L^n)^2) (n^n * ((∏ i, u i)^2 * (toep n t).permanent)) : ℕ) : ℝ)) :
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
      Real.exp c * (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have lp : 0 < (L:ℝ) := by exact_mod_cast hL
  have nn := pow_pos np n
  have ll := pow_pos (pow_pos lp n) 2
  rw [PTCost.expanded] at hvd
  rw [PTCost.expanded, PTCost.expanded]
  simp only [Nat.cast_mul, Nat.cast_max, Nat.cast_pow] at h
  apply (mul_le_mul_iff_right₀ (mul_pos nn ll)).mp
  refine le_trans ?_ (le_trans h ?_)
  · have hh := pow_le_pow_left₀
      (mul_pos (pow_pos lp n) (prod_pos fun i _ => hy i)).le hv 2
    rw [mul_pow] at hh
    rw [mul_assoc, ← mul_assoc (((L:ℝ)^n)^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) nn.le
  · rw [mul_left_comm ((n:ℝ)^n * ((L:ℝ)^n)^2)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine max_le ?_ ?_
    · have hi := (div_le_iff₀ nn).mp hvd
      refine le_trans (mul_le_mul_of_nonneg_right hi ll.le) ?_
      exact le_of_eq (by ring)
    · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
      rw [mul_pow] at hh
      rw [mul_assoc ((n:ℝ)^n) (((L:ℝ)^n)^2), ← mul_assoc (((L:ℝ)^n)^2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) nn.le

end Fg

open Fg

theorem main : H1 → H2 → H3 → OMA.R_oeis_a374140_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 n hn hn' t ht x y m hx hy rx ry hm he
  dsimp only
  intro _hc
  have np : 0 < n := by omega
  have hid : Set.BijOn id (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) := Set.bijOn_id _
  let D := ∑ d ∈ Icc 1 (n-1), (Nat.dist (t d) d)^2
  let c := m^2 * (D:ℝ)
  have ed : (D:ℝ) = ∑ d ∈ Icc 1 (n-1), ((t d:ℝ) - d)^2 := displacement t
  rw [← ed]
  have vd := PTCost.lower hn t ht x hx rx
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos D with hd | hd
  · have ee : toep n t = toep n id := zero_order t hd
    rw [ee] at rx ⊢
    have exy := HsEnv.unique_scale (fun i j => (toep n id i j : ℝ))
      (PTCost.positive hid) x y hx hy rx ry
    simp [hd, exy]
  have floor := minimum_scaling hn t ht x m hx rx hm he
  have nd : 0 < (D:ℝ) := by exact_mod_cast hd
  by_cases hlarge : 1/5 ≤ c
  · refine le_trans (h1 n hn hn' y hy ry) ?_
    exact mul_le_mul (Real.exp_le_exp.mpr hlarge) vd (by positivity) (Real.exp_pos c).le
  have hsmall : c < 1/5 := lt_of_not_ge hlarge
  have hD : 160 * (D:ℝ) < 81 * (n:ℝ)^2 := by
    have ku := mul_lt_mul_of_pos_right floor nd
    have kv := mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg (n:ℝ))
    dsimp [c] at kv
    linarith only [ku, kv]
  by_cases hn0 : n < 500
  swap
  · have h := h3 n (by omega) hn' t ht x y m hx hy rx ry hm he
    dsimp only at h
    rw [← ed] at h
    have h' := h nd hD hsmall
    have lo : 0 ≤ (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent :=
      le_trans (by positivity) vd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp c) lo)
    change _ - _ ≤ c * _ at h'
    linarith only [h', mul_le_mul_of_nonneg_left vd hc]
  have hd' : 160*D < 81*n^2 := by exact_mod_cast hD
  obtain ⟨L,u,v,hL,_,hu,hv,ho,hl,htest⟩ := h2 n hn hn0 t ht hd hd'
  have ut := integral_tests t ht x hx rx L hL u hu
  have vt := integral_tests id hid y hy ry L hL v hv
  refine transfer np t x y hy c L hL u v (ut.1 ho) (vt.2.1 hl) vd ?_
  rcases htest with h | ⟨hres,h⟩
  · refine compare_num (81*n^2) (32*D) _ _ c (by positivity) ?_ h
    dsimp [c]
    push_cast
    linarith only [mul_lt_mul_of_pos_right floor nd]
  · obtain ⟨i,hi⟩ := he
    have lb := ut.2.2 hres i
    rw [hi] at lb
    refine compare_num (257*L^2) (256*u i^2*D) _ _ c (by positivity) ?_ (h i)
    dsimp [c]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right lb nd.le]

end OMA.R_oeis_a374140_R1_H2_R2_H2_R1_H2_R1
