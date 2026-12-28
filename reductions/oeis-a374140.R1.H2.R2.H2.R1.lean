import OMAReductions.R_oeis_a374140_R1_H2_R2

-- Reduction oeis-a374140.R1.H2.R2.H2.R1 of step oeis-a374140.R1.H2.R2.H2
-- Credit: @flash631

/-!
Write D for the sum of squared displacements of the distance labels.
The proof of compare_large gives a log loss of at most 2^54 * D / n^3
for all t at orders at least 2^56, assuming H1. H1 is a separate
cofactor bound, with no Toeplitz ordering or scaling in its statement.
The estimate does not use the restriction on the penalty.

Interpolate the unscaled entries and maximize a penalized permanent over
both the interpolation parameter and a scaling vector. At the maximum
we can use a stochastic scaling. This lets us differentiate the entries
while holding the scaling fixed. The derivative involves complementary
permanents minus the full permanent. Bound their variation, sum along
each diagonal, and use rearrangement to recover a bound proportional
to D even when very few labels move.
-/

namespace OMA.R_oeis_a374140_R1_H2_R2_H2_R1

open Finset OMA.S_oeis_a374140

/-- A uniform cofactor estimate for dense, symmetric stochastic matrices.
G is the complementary permanent minus the full permanent. -/
def H1 : Prop := ∀ n : ℕ, 2^56 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, X i j = X j i) → (∀ i, ∑ j, X i j = 1) →
    (∀ i j, 1/(4*(n:ℝ)^2) ≤ X i j) → (∀ i j, X i j ≤ 64/(n:ℝ)) →
    (∀ i k, 1/128 ≤ ∑ j, min (X i j) (X k j)) →
    let G := fun i j => (∑ σ : Equiv.Perm (Fin n) with σ i = j,
        ∏ k ∈ univ.erase i, X k (σ k)) - X.permanent
    (∀ i j, G i j = G j i) ∧ (∀ i j, |G i j| ≤ (2^30/(n:ℝ))*X.permanent) ∧
    (∀ i j k, |G i k - G i j| ≤ (4 * |X i k - X i j| +
        (2^30/(n:ℝ)) * ∑ l, |X l k - X l j|) * X.permanent)

/-- The remaining finite range for the scaled comparison. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → n < 2^56 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) →
    ∀ (x y : Fin n → ℝ) (m : ℝ),
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    (∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1) →
    (∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) →
    (∀ i, m ≤ x i) → (∃ i, x i = m) →
    let cost := m^2 * ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2
    cost < 12 →
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
      Real.exp cost * (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent

namespace Spz
open Finset OMA.S_oeis_a374140

private lemma row_card_bound {n : ℕ} (i : Fin n) (f : Fin n → ℕ)
    (pos : ∀ j, 1 ≤ f j)
    (eq_dist : ∀ j l, i ≠ j → i ≠ l → f j = f l →
      Nat.dist i.val j.val = Nat.dist i.val l.val) (k : ℕ) :
    (univ.filter (fun j => f j ≤ k)).card ≤ 2*k+1 := by
  let s := univ.filter fun j => f j ≤ k
  have side (p : Fin n → Prop) [DecidablePred p]
      (hp : ∀ j l, p j → p l → (j < i ∧ l < i) ∨ (i < j ∧ i < l)) :
      (s.filter p).card ≤ k := by
    calc
      _ ≤ (Icc 1 k).card := by
        refine card_le_card_of_injOn f ?_ ?_
        · intro j hj
          exact mem_Icc.mpr ⟨pos j, (mem_filter.mp (mem_filter.mp hj).1).2⟩
        · intro j hj l hl he
          have h := hp j l (mem_filter.mp hj).2 (mem_filter.mp hl).2
          have hd := eq_dist j l (by omega) (by omega) he
          unfold Nat.dist at hd
          exact Fin.ext (by omega)
      _ = k := by rw [Nat.card_Icc]; omega
  let a := s.filter fun j => j < i
  let b := s.filter fun j => i < j
  have ha : a.card ≤ k := side (fun j => j < i) fun _ _ hj hl => Or.inl ⟨hj, hl⟩
  have hb : b.card ≤ k := side (fun j => i < j) fun _ _ hj hl => Or.inr ⟨hj, hl⟩
  have cover : s ⊆ a ∪ b ∪ {i} := by
    intro j hj
    simp only [mem_union, mem_singleton, a, b, mem_filter, hj, true_and]
    omega
  have h := card_le_card cover
  have hu := card_union_le (a ∪ b) ({i} : Finset (Fin n))
  rw [card_singleton] at hu
  have hab := card_union_le a b
  change s.card ≤ 2*k+1
  omega

theorem row_counts {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) (i : Fin n) :
    ((∀ j, 1 ≤ toep n t i j) ∧ (∀ k : ℕ, (univ.filter (fun j => toep n t i j ≤ k)).card ≤ 2*k+1)) ∧
    ((∀ j, 1 ≤ n - toep n t i j) ∧ (∀ k : ℕ, (univ.filter (fun j => n - toep n t i j ≤ k)).card ≤ 2*k+1)) ∧
    (∀ j, toep n t i j ≤ n) := by
  have dist_mem (j : Fin n) (hj : i ≠ j) :
      Nat.dist i.val j.val ∈ Set.Icc 1 (n-1) := by
    rw [Set.mem_Icc]
    unfold Nat.dist
    omega
  have bounds (j : Fin n) : 1 ≤ toep n t i j ∧ toep n t i j ≤ n-1 := by
    by_cases hj : i = j
    · simp only [toep, Matrix.of_apply, if_pos hj]
      omega
    · simp only [toep, Matrix.of_apply, if_neg hj]
      exact ht.mapsTo (dist_mem j hj)
  have eq_dist (j l : Fin n) (hj : i ≠ j) (hl : i ≠ l)
      (he : toep n t i j = toep n t i l) : Nat.dist i.val j.val = Nat.dist i.val l.val := by
    simp only [toep, Matrix.of_apply, if_neg hj, if_neg hl] at he
    exact ht.injOn (dist_mem j hj) (dist_mem l hl) he
  have pos (j : Fin n) := (bounds j).1
  have cpos (j : Fin n) : 1 ≤ n - toep n t i j := by
    have h := bounds j
    omega
  refine ⟨⟨pos, row_card_bound i (toep n t i) pos eq_dist⟩,
    ⟨cpos, row_card_bound i (fun j => n - toep n t i j) cpos ?_⟩,
    fun j => (bounds j).2.trans (Nat.sub_le n 1)⟩
  intro j l hj hl he
  apply eq_dist j l hj hl
  have h := bounds j
  have h' := bounds l
  omega

end Spz

namespace Spz
open Finset

theorem weighted_row {n : ℕ} (a : Fin n → ℕ) (hp : ∀ j, 1 ≤ a j)
    (hc : ∀ k : ℕ, (univ.filter (fun j => a j ≤ k)).card ≤ 2*k+1)
    (d : ℝ) (hd : 0 < d) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hu : ∀ i, v i ≤ d) : (∑ j, v j)^2 ≤ 4*d*∑ j, (a j : ℝ)*v j := by
  let s := ∑ j, v j
  have hs : 0 ≤ s := sum_nonneg fun j _ => hv j
  have small (k : ℕ) : ∑ j ∈ univ.filter (fun j => a j ≤ k), v j ≤ (2*(k : ℝ)+1)*d := by
    calc
      _ ≤ ∑ _j ∈ univ.filter (fun j => a j ≤ k), d := sum_le_sum fun j _ => hu j
      _ = ((univ.filter (fun j => a j ≤ k)).card : ℝ)*d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc k) hd.le
  have trunc (m : ℕ) : ((m : ℝ)+1)*s - d*m*(m+2) ≤
      ∑ j, (min (a j) (m+1) : ℕ) * v j := by
    induction m with
    | zero =>
      have h1 (j : Fin n) : min (a j) 1 = 1 := min_eq_right (hp j)
      simp [h1, s]
    | succ m ih =>
      have step (j : Fin n) : (min (a j) (m.succ+1) : ℕ) * v j =
          (min (a j) (m+1) : ℕ) * v j + v j - (if a j ≤ m+1 then v j else 0) := by
        by_cases hj : a j ≤ m+1
        · simp [hj, min_eq_left (Nat.le_succ_of_le hj)]
        · have hj' : m.succ+1 ≤ a j := Nat.lt_of_not_le hj
          simp [hj, min_eq_right hj', min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hj))]
          ring
      simp_rw [step]
      rw [sum_sub_distrib, sum_add_distrib, ← sum_filter]
      have hm := small (m+1)
      push_cast at ih hm ⊢
      change _ ≤ _ + s - _
      linarith only [ih, hm]
  let h := ⌊s / (2*d)⌋₊
  have h2 : 0 < 2*d := by positivity
  have lo : (h : ℝ)*(2*d) ≤ s := (le_div_iff₀ h2).mp (Nat.floor_le (div_nonneg hs h2.le))
  have hi : s < ((h : ℝ)+1)*(2*d) := (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one _)
  have hb : ((h : ℝ)+1)*s - d*h*(h+2) ≤ ∑ j, (a j : ℝ)*v j :=
    (trunc h).trans (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (hv j))
  change s^2 ≤ _
  have rem := mul_nonneg (sub_nonneg.mpr lo)
    (show 0 ≤ ((h : ℝ)+2)*(2*d) - s by linarith only [hi, hd])
  linarith only [rem, mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*d by positivity)]

end Spz

namespace HsBounds

lemma entry {N a b P g : ℝ} (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (ha8 : a ≤ 8/N) (hb8 : b ≤ 8/N) (_hp : 0 ≤ P)
    (hg : |g| ≤ (2^30/N)*P) : |a*b*g| ≤ 2^36*P/N^3 := by
  rw [abs_mul, abs_of_pos (mul_pos ha hb)]
  refine (mul_le_mul (mul_le_mul ha8 hb8 hb.le (by positivity)) hg
    (abs_nonneg g) (by positivity)).trans_eq ?_
  field_simp
  ring

lemma smooth_entry {N a b c P g h w d r : ℝ} (hN : 0 < N)
    (ha : 0 < a) (hc : 0 < c) (ha8 : a ≤ 8/N) (hc8 : c ≤ 8/N)
    (hp : 0 ≤ P) (hw : 0 ≤ w)
    (hg : |g| ≤ (2^30/N)*P)
    (hgh : |h-g| ≤ (4*d + (2^30/N)*r) * P)
    (hcb : |c-b| ≤ 1024*w/N^2)
    (hd : d ≤ 16384*w/N^2)
    (hr : r ≤ 16384*w/N) :
    |a*c*h-a*b*g| ≤ (2^51*P/N^4)*w := by
  have hdiff : |h-g| ≤ (4*(16384*w/N^2)+(2^30/N)*(16384*w/N))*P := by
    refine hgh.trans (mul_le_mul_of_nonneg_right ?_ hp)
    exact add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
      (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [show a*c*h-a*b*g = a*c*(h-g)+a*(c-b)*g by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (mul_pos ha hc), abs_mul (a*(c-b)), abs_mul a, abs_of_pos ha]
  have h₁ := mul_le_mul (mul_le_mul ha8 hc8 hc.le (by positivity)) hdiff
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_mul ha8 hcb (abs_nonneg _) (by positivity)) hg
    (abs_nonneg _) (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  field_simp
  linarith only [mul_nonneg hp hw]

lemma absorb {N P D : ℝ} (hN : 0 < N) (hP : 0 ≤ P) (hD : 0 ≤ D) :
    -(2^54*D/N^3*P) ≤ -(6*(N*(2^51*P/N^4) + 2^36*P/N^3))*D := by
  field_simp
  linarith only [mul_nonneg hP hD]

lemma finish {N m D : ℝ} (hN : 2^56 ≤ N) (hD : 0 ≤ D) (hm : 1/(2*N) ≤ m) :
    2^54*D/N^3 ≤ m^2 * D := by
  have hn : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have h : 2^54/N^3 ≤ (1/(2*N))^2 := by
    field_simp
    linarith only [hN]
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (h.trans (pow_le_pow_left₀ (by positivity) hm 2)) hD

end HsBounds

namespace HsScale
open Finset OMA.S_oeis_a374140 OMA.R_oeis_a374140_R1_H2_R2

lemma mix {s a b c d : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) (hcd : c ≤ d) :
    (1-s)*a + s*c ≤ (1-s)*b + s*d :=
  add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left hcd hs.1)

lemma blend {s a b c : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) (hac : a ≤ c) :
    a ≤ (1-s)*b + s*c := by
  linarith only [mix hs hab hac]

lemma weighted {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (i : Fin n) (d : ℝ) (hd : 0 < d) (v : Fin n → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hu : ∀ j, v j ≤ d) :
    (∑ j, v j)^2 ≤ 4*d*∑ j, A i j * v j := by
  obtain ⟨hp,hc⟩ := (Spz.row_counts hn id (Set.bijOn_id _) i).1
  obtain ⟨hp',hc'⟩ := (Spz.row_counts hn t ht i).1
  have h := blend hs (Spz.weighted_row _ hp hc d hd v hv hu)
    (Spz.weighted_row _ hp' hc' d hd v hv hu)
  refine h.trans_eq ?_
  simp only [ha, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

lemma common_row {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) (i k : Fin n) :
    (n : ℝ)^2 ≤ 12 * ∑ j, min (toep n t i j : ℝ) (toep n t k j : ℝ) := by
  obtain ⟨hp,hc⟩ := (Spz.row_counts hn t ht i).1
  obtain ⟨hp',hc'⟩ := (Spz.row_counts hn t ht k).1
  let a (j : Fin n) := 3 * min (toep n t i j) (toep n t k j)
  have hpos (j : Fin n) : 1 ≤ a j := by
    have := hp j
    have := hp' j
    dsimp only [a]
    omega
  have hcount (r : ℕ) : (univ.filter fun j => a j ≤ r).card ≤ 2*r+1 := by
    let U := univ.filter fun j => toep n t i j ≤ r/3
    let V := univ.filter fun j => toep n t k j ≤ r/3
    have hsub : (univ.filter fun j => a j ≤ r) ⊆ U ∪ V := by
      intro j hj
      have hj' := (mem_filter.mp hj).2
      dsimp only [a] at hj'
      simp only [U, V, mem_union, mem_filter, mem_univ, true_and]
      omega
    have hu : U.card ≤ 2*(r/3)+1 := hc _
    have hv : V.card ≤ 2*(r/3)+1 := hc' _
    by_cases hr : r = 0
    · have he : (univ.filter fun j => a j ≤ r) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have := (mem_filter.mp hj).2
        have := hpos j
        omega
      rw [he, card_empty]
      omega
    exact (card_le_card hsub).trans ((card_union_le U V).trans (by omega))
  have h := Spz.weighted_row a hpos hcount 1 (by norm_num) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, a,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min, ← mul_sum] at h
  linarith only [h]

lemma common_mix {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (i k : Fin n) : (n : ℝ)^2 ≤ 12 * ∑ j, min (A i j) (A k j) := by
  let w (f : ℕ → ℕ) (j : Fin n) := min (toep n f i j : ℝ) (toep n f k j : ℝ)
  have h := blend hs (common_row hn id (Set.bijOn_id _) i k) (common_row hn t ht i k)
  refine h.trans ?_
  calc
    _ = 12 * ∑ j, ((1-s)*w id j + s*w t j) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      dsimp only [w]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j _ => ?_
      rw [ha i j, ha k j]
      exact le_min (mix hs (min_le_left _ _) (min_le_left _ _))
        (mix hs (min_le_right _ _) (min_le_right _ _))

set_option maxHeartbeats 800000 in
theorem scale {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (hr : ∀ i, ∑ j, z i * z j * A i j = 1) :
    (∑ i, z i) ≤ 2 ∧ (∀ i, 1/(2*(n:ℝ)) ≤ z i) ∧ (∀ i, z i ≤ 8/(n:ℝ)) ∧
    (∀ i j, 1/(4*(n:ℝ)^2) ≤ z i * z j * A i j) ∧
    (∀ i j, z i * z j * A i j ≤ 64/(n:ℝ)) ∧
    (∀ i k, 1/128 ≤ ∑ j, min (z i*z j*A i j) (z k*z j*A k j)) := by
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have aa (i j : Fin n) : 1 ≤ A i j ∧ A i j ≤ n := by
    have h₀ := Spz.row_counts hn id (Set.bijOn_id _) i
    have h₁ := Spz.row_counts hn t ht i
    rw [ha]
    constructor
    · exact blend hs (by exact_mod_cast h₀.1.1 j) (by exact_mod_cast h₁.1.1 j)
    · have hi : (toep n id i j : ℝ) ≤ n := by exact_mod_cast h₀.2.2 j
      have ht' : (toep n t i j : ℝ) ≤ n := by exact_mod_cast h₁.2.2 j
      linarith only [mix hs hi ht']
  have ap (i j : Fin n) : 0 ≤ A i j := zero_le_one.trans (aa i j).1
  have total : (∑ i, z i) ≤ 2 := by
    obtain ⟨i,_,hi⟩ := exists_max_image univ z ⟨⟨0, by omega⟩, mem_univ _⟩
    have h := weighted hn t ht s hs A ha i (z i) (hz i) z
      (fun j => (hz j).le) (fun j => hi j (mem_univ j))
    have er : z i * (∑ j, A i j * z j) = 1 := by
      refine Eq.trans ?_ (hr i)
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    nlinarith only [h, er]
  have lower (i : Fin n) : 1 ≤ z i * (2*n) := by
    calc
      (1 : ℝ) = ∑ j, z i * z j * A i j := (hr i).symm
      _ ≤ ∑ j, z i * z j * n := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (aa i j).2 (mul_nonneg (hz i).le (hz j).le)
      _ = z i * ((∑ j, z j) * n) := by rw [← sum_mul, ← mul_sum, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right total np.le) (hz i).le
  have upper (i : Fin n) : z i * n ≤ 8 := by
    have base := weighted hn t ht s hs A ha i 1 zero_lt_one (fun _ => 1)
      (fun _ => zero_le_one) (fun _ => le_rfl)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at base
    have hb : z i * (∑ j, A i j) ≤ (2*n : ℝ) * 1 := by
      rw [← hr i, mul_sum, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have he := mul_le_mul_of_nonneg_left (lower j) (mul_nonneg (hz i).le (ap i j))
      linarith only [he]
    apply le_of_mul_le_mul_right _ np
    linarith only [hb, mul_le_mul_of_nonneg_left base (hz i).le]
  have factor (i j : Fin n) : A i j ≤ 4*(n:ℝ)^2 * (z i*z j*A i j) := by
    have hw := mul_le_mul (lower i) (lower j) zero_le_one
      (zero_le_one.trans (lower i))
    linarith only [mul_le_mul_of_nonneg_right hw (ap i j)]
  refine ⟨total, fun i => (div_le_iff₀ (by positivity)).mpr (lower i),
    fun i => (le_div_iff₀ np).mpr (upper i), ?_, ?_, ?_⟩
  · intro i j
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact (aa i j).1.trans (factor i j)
  · intro i j
    apply (le_div_iff₀ np).mpr
    have he := mul_le_mul (upper i) (upper j) (mul_nonneg (hz j).le np.le)
      (by norm_num : (0 : ℝ) ≤ 8)
    have he' := mul_le_mul_of_nonneg_left (aa i j).2
      (mul_nonneg (hz i).le (hz j).le)
    linarith only [he, mul_le_mul_of_nonneg_right he' np.le]
  · intro i k
    have hb : (∑ j, min (A i j) (A k j)) ≤
        4*(n:ℝ)^2 * (∑ j, min (z i*z j*A i j) (z k*z j*A k j)) := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 4*(n:ℝ)^2)]
      exact le_min ((min_le_left _ _).trans (factor i j)) ((min_le_right _ _).trans (factor k j))
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
    linarith only [hb, common_mix hn t ht s hs A ha i k, sq_nonneg (n:ℝ)]

end HsScale

namespace HsSmooth
open Finset OMA.S_oeis_a374140

lemma budget {n : ℕ} (t : ℕ → ℕ) (j : Fin n) :
    (∑ l, |(toep n t l j : ℝ) - (toep n id l j : ℝ)|) ≤
      2 * ∑ d ∈ Icc 1 (n-1), |(t d : ℝ) - d| := by
  let D (l : Fin n) := Nat.dist l.val j.val
  let F (d : ℕ) := |(t d : ℝ) - d|
  have side (p : Fin n → Prop) [DecidablePred p]
      (hp : ∀ a b, p a → p b → (a < j ∧ b < j) ∨ (j < a ∧ j < b)) :
      (∑ l ∈ univ.filter p, F (D l)) ≤ ∑ d ∈ Icc 1 (n-1), F d := by
    have inj : Set.InjOn D ↑(univ.filter p) := by
      intro a ha b hb he
      have h := hp a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
      unfold D Nat.dist at he
      exact Fin.ext (by omega)
    rw [← sum_image inj]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro d hd
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hd
    have h := hp l l (mem_filter.mp hl).2 (mem_filter.mp hl).2
    rw [mem_Icc]
    unfold D Nat.dist
    omega
  rw [two_mul]
  refine le_trans ?_ (add_le_add (side (fun l => l < j) fun _ _ ha hb => Or.inl ⟨ha,hb⟩)
    (side (fun l => j < l) fun _ _ ha hb => Or.inr ⟨ha,hb⟩))
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun l _ => ?_
  rcases lt_trichotomy l j with h | rfl | h
  · simp [toep, ne_of_lt h, h, not_lt_of_ge h.le, D, F]
  · simp [toep]
  · simp [toep, ne_of_gt h, h, not_lt_of_ge h.le, D, F]

lemma distance {n : ℕ} (l j k : Fin n) (d e : ℕ) (h : j.val + e = k.val + d)
    (hde : d ≤ e) :
    |(toep n id l k : ℝ) - (toep n id l j : ℝ)| ≤ (e : ℝ) - d := by
  have h₁ : toep n id l k + d ≤ toep n id l j + e ∧
      toep n id l j + d ≤ toep n id l k + e := by
    simp only [toep, Matrix.of_apply, id_eq, Nat.dist]
    split_ifs <;> omega
  have h₂ : (toep n id l k : ℝ) + d ≤ (toep n id l j : ℝ) + e := by exact_mod_cast h₁.1
  have h₃ : (toep n id l j : ℝ) + d ≤ (toep n id l k : ℝ) + e := by exact_mod_cast h₁.2
  exact abs_le.mpr ⟨by linarith only [h₃], by linarith only [h₂]⟩

lemma perturb {s a b : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |(1-s)*a + s*b - a| ≤ |b-a| := by
  rw [show (1-s)*a + s*b - a = s*(b-a) by ring, abs_mul, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

lemma entries {n : ℕ} (t : ℕ → ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (l j k : Fin n) (d e : ℕ) (h : j.val + e = k.val + d) (hde : d ≤ e) :
    |A l k - A l j| ≤ ((e : ℝ) - d) + |(toep n t l j : ℝ) - (toep n id l j : ℝ)| +
      |(toep n t l k : ℝ) - (toep n id l k : ℝ)| := by
  have hp (b : Fin n) : |A l b - (toep n id l b : ℝ)| ≤
      |(toep n t l b : ℝ) - (toep n id l b : ℝ)| := by
    rw [ha]
    exact perturb hs
  have h₁ := abs_sub_le (A l k) (toep n id l k : ℝ) (A l j)
  have h₂ := abs_sub_le (toep n id l k : ℝ) (toep n id l j : ℝ) (A l j)
  rw [abs_sub_comm (toep n id l j : ℝ) (A l j)] at h₂
  linarith only [h₁, h₂, hp k, hp j, distance l j k d e h hde]

lemma rangeA {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (i j : Fin n) : |A i j| ≤ n := by
  have top (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
      (toep n f i j : ℝ) ≤ n := by
    exact_mod_cast (show toep n f i j ≤ n from by
      by_cases h : i = j
      · simp only [toep, Matrix.of_apply, if_pos h]
        omega
      · simp only [toep, Matrix.of_apply, if_neg h]
        have hd : Nat.dist i.val j.val ∈ Set.Icc 1 (n-1) := by
          rw [Set.mem_Icc]
          unfold Nat.dist
          omega
        exact (hf.mapsTo hd).2.trans (Nat.sub_le n 1))
  have hp := sub_nonneg.mpr hs.2
  have hq := hs.1
  rw [ha, abs_of_nonneg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (top id (Set.bijOn_id _)) hp,
    mul_le_mul_of_nonneg_left (top t ht) hq]



lemma scale_change {n : ℕ} (np : 0 < (n : ℝ)) (A : Fin n → Fin n → ℝ)
    (sym : ∀ i j, A i j = A j i) (z : Fin n → ℝ) (hz : ∀ i, 0 < z i)
    (hr : ∀ i, ∑ j, z i * z j * A i j = 1) (h8 : ∀ i, (n : ℝ)*z i ≤ 8)
    (j k : Fin n) (w : ℝ) (hA : (∑ l, |A l k - A l j|) ≤ 2*n*w) :
    (n : ℝ)^2 * |z k - z j| ≤ 1024*w := by
  have hrow (a : Fin n) : z a * (∑ l, z l * A l a) = 1 := by
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl fun l _ => ?_) (hr a)
    rw [sym l a, mul_assoc]
  have he : z k - z j = z k * z j * (∑ l, z l * (A l j - A l k)) := by
    simp_rw [mul_sub, sum_sub_distrib]
    calc
      _ = z k * (z j * (∑ l, z l * A l j)) - z j * (z k * (∑ l, z l * A l k)) := by
        rw [hrow, hrow, mul_one, mul_one]
      _ = _ := by ring
  have hb : |∑ l, z l * (A l j - A l k)| ≤ 16*w := by
    apply le_of_mul_le_mul_left _ np
    calc
      _ ≤ (n : ℝ) * ∑ l, |z l * (A l j - A l k)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) np.le
      _ ≤ 8 * ∑ l, |A l k - A l j| := by
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_of_pos (hz l), abs_sub_comm (A l j) (A l k), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h8 l) (abs_nonneg _)
      _ ≤ _ := by linarith only [hA]
  rw [he, abs_mul, abs_of_pos (mul_pos (hz k) (hz j)), ← mul_assoc,
    show (n : ℝ)^2 * (z k * z j) = (n * z k) * (n * z j) by ring]
  have hc := mul_le_mul (h8 k) (h8 j) (mul_nonneg np.le (hz j).le) (by norm_num)
  exact (mul_le_mul hc hb (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma product_change {n : ℕ} (np : 0 < (n : ℝ)) (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, |A i j| ≤ n) (z : Fin n → ℝ) (hz : ∀ i, 0 < z i)
    (h8 : ∀ i, (n : ℝ)*z i ≤ 8) (j k : Fin n) (w : ℝ)
    (hb : (n : ℝ)^2 * |z k - z j| ≤ 1024*w) (l : Fin n) :
    (n : ℝ)^2 * |z l * z k * A l k - z l * z j * A l j| ≤
      64 * |A l k - A l j| + 8192*w := by
  have hc : (n : ℝ)^2 * (z l * z k) ≤ 64 := by
    have h := mul_le_mul (h8 l) (h8 k) (mul_nonneg np.le (hz k).le) (by norm_num)
    linarith only [h]
  have hd : z l * |A l j| ≤ 8 :=
    (mul_le_mul_of_nonneg_left (hA l j) (hz l).le).trans (by rw [mul_comm]; exact h8 l)
  rw [show z l * z k * A l k - z l * z j * A l j =
    z l * z k * (A l k - A l j) + (z l * A l j) * (z k - z j) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg (n : ℝ))).trans ?_
  rw [abs_mul, abs_of_pos (mul_pos (hz l) (hz k)), abs_mul (z l * A l j),
    abs_mul (z l), abs_of_pos (hz l)]
  linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg (A l k - A l j)),
    mul_le_mul hd hb (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (by norm_num)]

set_option maxHeartbeats 500000 in
theorem smooth {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (hr : ∀ i, ∑ j, z i * z j * A i j = 1)
    (hz8 : ∀ i, z i ≤ 8/(n:ℝ)) (u : ℝ)
    (hu : u = (∑ d ∈ Icc 1 (n-1), |(t d : ℝ) - d|) / n)
    (i j k : Fin n) (d e : ℕ) (hd : 1 ≤ d) (hde : d ≤ e)
    (hj : j.val = i.val + d) (hk : k.val = i.val + e) :
    let w := ((e : ℝ)-d) + |(t d : ℝ) - d| + |(t e : ℝ)-e| + 2*u
    let X := fun a b => z a * z b * A a b
    |z k - z j| ≤ 1024*w/(n:ℝ)^2 ∧ |X i k - X i j| ≤ 16384*w/(n:ℝ)^2 ∧
      (∑ l, |X l k - X l j|) ≤ 16384*w/(n:ℝ) := by
  intro w X
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h8 (l : Fin n) : (n : ℝ)*z l ≤ 8 := by
    rw [mul_comm]
    exact (le_div_iff₀ np).mp (hz8 l)
  have hp : 0 ≤ u := by
    rw [hu]
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) np.le
  have hgap : 0 ≤ (e : ℝ) - d := sub_nonneg.mpr (Nat.cast_le.mpr hde)
  have hw : 0 ≤ w := by unfold w; positivity
  have sym (a b : Fin n) : A a b = A b a := by
    rw [ha, ha]
    simp only [toep, Matrix.of_apply, eq_comm (a := a) (b := b), Nat.dist_comm a.val b.val]
  have hdiff (l : Fin n) := entries t s hs A ha l j k d e (by omega) hde
  have hpoint : |A i k - A i j| ≤ w := by
    have h := hdiff i
    simp only [toep, Matrix.of_apply, if_neg (show i ≠ j by omega),
      if_neg (show i ≠ k by omega), id_eq, show Nat.dist i.val j.val = d by unfold Nat.dist; omega,
      show Nat.dist i.val k.val = e by unfold Nat.dist; omega] at h
    exact le_add_of_le_of_nonneg h (by positivity)
  have htotal : (∑ l, |A l k - A l j|) ≤ 2*n*w := by
    have h := sum_le_sum (s := univ) fun l _ => hdiff l
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have he := (eq_div_iff np.ne').mp hu
    unfold w
    linarith only [h, budget t j, budget t k, he, mul_nonneg np.le hgap,
      mul_nonneg np.le (abs_nonneg ((t d : ℝ) - d)), mul_nonneg np.le (abs_nonneg ((t e : ℝ) - e))]
  have hz' := scale_change np A sym z hz hr h8 j k w htotal
  have hx (l : Fin n) : (n : ℝ)^2 * |X l k - X l j| ≤ 64 * |A l k - A l j| + 8192*w :=
    product_change np A (rangeA t ht s hs A ha) z hz h8 j k w hz' l
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hz'), ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hx i, hpoint, hw]
  · apply (le_div_iff₀ np).mpr
    apply le_of_mul_le_mul_left _ np
    have h := sum_le_sum (s := univ) fun l _ => hx l
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith only [h, htotal, mul_nonneg np.le hw]

end HsSmooth

namespace HsDisp
open Finset OMA.R_oeis_a374140_R1_H2_R2

lemma primitive {m : ℕ} (A B : ℕ → ℝ)
    (h : ∀ d ∈ Icc 1 m, ∀ e ∈ Icc 1 m, d ≤ e → A e ≤ B d) :
    ∃ P : ℕ → ℝ, ∀ d ∈ Icc 1 m, ∀ e ∈ Icc 1 m,
      (d ≤ e → P e - P d ≤ ((e : ℝ) - d) * B d) ∧
      (e ≤ d → ((d : ℝ) - e) * A d ≤ P d - P e) := by
  choose j hj hmax using fun k : ℕ =>
    exists_max_image (Icc k (max k m)) A ⟨k, mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  let F (k : ℕ) := A (j k)
  refine ⟨fun i => ∑ k ∈ range i, F k, ?_⟩
  intro d hd e he
  have hd' := mem_Icc.mp hd
  have he' := mem_Icc.mp he
  constructor
  · intro hde
    have hb := sum_le_card_nsmul (Ico d e) F (B d) (by
      intro k hk
      obtain ⟨hdk, hke⟩ := mem_Ico.mp hk
      have hk' := mem_Icc.mp (hj k)
      rw [max_eq_right (hke.le.trans he'.2)] at hk'
      exact h d hd (j k) (mem_Icc.mpr ⟨hd'.1.trans (hdk.trans hk'.1), hk'.2⟩)
        (hdk.trans hk'.1))
    rw [sum_Ico_eq_sub F hde, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hde] at hb
    exact hb
  · intro hed
    have ha := card_nsmul_le_sum (Ico e d) F (A d) (by
      intro k hk
      exact hmax k d (mem_Icc.mpr ⟨(mem_Ico.mp hk).2.le, hd'.2.trans (le_max_right _ _)⟩))
    rw [sum_Ico_eq_sub F hed, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hed] at ha
    exact ha

lemma mean_bound {n : ℕ} (hn : 5 < n) (f : ℕ → ℝ) (u : ℝ)
    (hu : u = (∑ d ∈ Icc 1 (n-1), |f d|) / n) :
    (∑ d ∈ Icc 1 (n-1), |f d|) * u ≤ ∑ d ∈ Icc 1 (n-1), (f d)^2 := by
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 (n-1)) (fun d => |f d|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul] at hc
  have hcard : ((Icc 1 (n-1)).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (Icc 1 (n-1)).card ≤ n by rw [Nat.card_Icc]; omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [hu, ← mul_div_assoc, ← sq, div_le_iff₀ hp]
  exact hc.trans (mul_le_mul_of_nonneg_left hcard (sum_nonneg fun _ _ => sq_nonneg _))

set_option maxHeartbeats 600000 in
theorem cancel {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) (L : ℕ → ℝ) (K u : ℝ)
    (hK : 0 ≤ K) (hu : u = (∑ d ∈ Icc 1 (n-1), |(t d : ℝ) - d|) / n)
    (hL : ∀ d ∈ Icc 1 (n-1), ∀ e ∈ Icc 1 (n-1), d ≤ e →
      L e - L d ≤ K * (((e : ℝ) - d) + |(t d : ℝ) - d| + |(t e : ℝ) - e| + 2*u)) :
    -(3*K) * (∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2) ≤
      ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d) * L d := by
  let A (d : ℕ) := L d - K * (d + |(t d : ℝ) - d| + u)
  let B (d : ℕ) := L d - K * (d : ℝ) + K * (|(t d : ℝ) - d| + u)
  obtain ⟨P, hP⟩ := primitive (m := n-1) A B (by
    intro d hd e he hde
    dsimp only [A, B]
    linarith only [hL d hd e he hde])
  let Q (d : ℕ) := P d + K * (d : ℝ)^2 / 2
  have hpt (d : ℕ) (hd : d ∈ Icc 1 (n-1)) :
      Q (t d) - Q d - K * (2 * ((t d : ℝ) - d)^2 + |(t d : ℝ) - d| * u) ≤
        ((t d : ℝ) - d) * L d := by
    obtain ⟨hpos, hneg⟩ := hP d hd (t d) (mem_Icc.mpr (ht.mapsTo (mem_Icc.mp hd)))
    have hs := mul_nonneg hK (sq_nonneg ((t d : ℝ) - d))
    dsimp only [Q]
    rcases le_total d (t d) with h | h
    · have hb := hpos h
      dsimp only [B] at hb
      have ha := abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h : (d : ℝ) ≤ t d))
      rw [ha] at hb ⊢
      linarith only [hb, hs]
    · have hb := hneg h
      dsimp only [A] at hb
      have ha := abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h : (t d : ℝ) ≤ d))
      rw [ha] at hb ⊢
      linarith only [hb, hs]
  have hsum := sum_le_sum hpt
  simp only [sum_sub_distrib, PTTotal.relabel_sum ht Q, sub_self, ← mul_sum,
    sum_add_distrib, ← sum_mul] at hsum
  have hm := mean_bound hn (fun d => (t d : ℝ) - d) u hu
  have hs := sum_nonneg (s := Icc 1 (n-1)) fun d _ => sq_nonneg ((t d : ℝ) - d)
  linarith only [hsum, mul_le_mul_of_nonneg_left hm hK, mul_nonneg hK hs]

end HsDisp

namespace HsDiag
open Finset OMA.S_oeis_a374140

lemma upper {n : ℕ} (v : ℕ → ℝ) (Z : Fin n → Fin n → ℝ)
    (g : ℕ → Fin n) (hg : ∀ i : Fin n, g i.val = i) :
    (∑ i : Fin n, ∑ j : Fin n, if i < j then v (j.val-i.val) * Z i j else 0) =
    ∑ d ∈ Icc 1 (n-1), v d * ∑ i ∈ range (n-d), Z (g i) (g (i+d)) := by
  let U := ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n))).filter (fun p => p.1 < p.2)
  let V := (Icc 1 (n-1)).sigma (fun d => range (n-d))
  let f (p : Fin n × Fin n) : (Σ _ : ℕ, ℕ) := ⟨p.2.val - p.1.val, p.1.val⟩
  calc
    _ = ∑ p ∈ U, v (p.2.val-p.1.val) * Z p.1 p.2 := by
      unfold U
      rw [sum_filter, sum_product]
    _ = ∑ q ∈ V, v q.1 * Z (g q.2) (g (q.2+q.1)) := by
      refine sum_bij (fun p _ => f p) ?_ ?_ ?_ ?_
      · intro p hp
        have h := (mem_filter.mp hp).2
        exact mem_sigma.mpr ⟨mem_Icc.mpr (by dsimp [f]; omega), mem_range.mpr (by dsimp [f]; omega)⟩
      · intro p hp q hq he
        have hp' := (mem_filter.mp hp).2
        have hq' := (mem_filter.mp hq).2
        have h1 : p.2.val - p.1.val = q.2.val - q.1.val := congrArg Sigma.fst he
        have h2 : p.1.val = q.1.val := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
        exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
      · rintro ⟨d,i⟩ hi
        have hd : 1 ≤ d := (mem_Icc.mp (mem_sigma.mp hi).1).1
        have hi' : i < n-d := mem_range.mp (mem_sigma.mp hi).2
        let p : Fin n × Fin n := (⟨i, by omega⟩, ⟨i+d, by omega⟩)
        refine ⟨p, mem_filter.mpr ⟨mem_univ _, show i < i+d by omega⟩, ?_⟩
        dsimp only [p,f]
        rw [show i+d-i = d by omega]
      · intro p hp
        have h := (mem_filter.mp hp).2
        dsimp only [f]
        rw [show p.1.val + (p.2.val - p.1.val) = p.2.val by omega, hg, hg]
    _ = _ := by
      unfold V
      rw [sum_sigma]
      simp only [mul_sum]

lemma decompose {n : ℕ} (t : ℕ → ℕ) (Z : Fin n → Fin n → ℝ)
    (hs : ∀ i j, Z i j = Z j i) (g : ℕ → Fin n) (hg : ∀ i : Fin n, g i.val = i) :
    (∑ i, ∑ j, ((toep n t i j : ℝ) - (toep n id i j : ℝ)) * Z i j) =
      2 * ∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d) * ∑ i ∈ range (n-d), Z (g i) (g (i+d)) := by
  let v (d : ℕ) := (t d : ℝ) - d
  let f (i j : Fin n) := if i < j then v (j.val-i.val) * Z i j else 0
  have entry (i j : Fin n) : ((toep n t i j : ℝ) - (toep n id i j : ℝ)) * Z i j =
      f i j + f j i := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [f, v, toep, if_neg (ne_of_lt h), h, not_lt_of_ge h.le,
        Nat.dist_eq_sub_of_le (show i.val ≤ j.val from h.le)]
    · simp [f, toep]
    · simp [f, v, toep, if_neg (ne_of_gt h), h, not_lt_of_ge h.le, hs i j,
        Nat.dist_eq_sub_of_le_right (show j.val ≤ i.val from h.le)]
  have swap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  simp_rw [entry, sum_add_distrib]
  rw [swap, ← two_mul]
  exact congrArg (fun x : ℝ => 2*x) (upper v Z g hg)

lemma shorter {n d e : ℕ} (hde : d ≤ e) (hen : e ≤ n) (a b : ℕ → ℝ)
    (B C X : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : (e : ℝ) - d ≤ X)
    (ha : ∀ i, -C ≤ a i) (hb : ∀ i, i < n-e → b i - a i ≤ B * X) :
    (∑ i ∈ range (n-e), b i) - (∑ i ∈ range (n-d), a i) ≤ ((n : ℝ)*B + C)*X := by
  have hp : 0 ≤ X := (sub_nonneg.mpr (Nat.cast_le.mpr hde)).trans hx
  have hmain := sum_le_card_nsmul (range (n-e)) (fun i => b i - a i) (B * X)
    (fun i hi => hb i (mem_range.mp hi))
  rw [sum_sub_distrib, card_range, nsmul_eq_mul] at hmain
  have hm := hmain.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n e)) (mul_nonneg hB hp))
  have ht := card_nsmul_le_sum (Ico (n-e) (n-d)) a (-C) (fun i _ => ha i)
  rw [sum_Ico_eq_sub a (by omega : n-e ≤ n-d), Nat.card_Ico,
    show n-d-(n-e) = e-d by omega, nsmul_eq_mul, Nat.cast_sub hde] at ht
  linarith only [hm, ht, mul_le_mul_of_nonneg_right hx hC]

set_option maxHeartbeats 500000 in
theorem bands {n : ℕ} (hn : 5 < n) (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (Z : Fin n → Fin n → ℝ) (hs : ∀ i j, Z i j = Z j i)
    (B C u : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : u = (∑ d ∈ Icc 1 (n-1), |(t d : ℝ) - d|) / n)
    (h0 : ∀ i j, |Z i j| ≤ C)
    (hL : ∀ (i j k : Fin n) (d e : ℕ), 1 ≤ d → d ≤ e → j.val = i.val + d →
      k.val = i.val + e → |Z i k - Z i j| ≤
        B * (((e : ℝ) - d) + |(t d : ℝ) - d| + |(t e : ℝ) - e| + 2*u)) :
    -(6*((n:ℝ)*B+C)) * (∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2) ≤
      ∑ i, ∑ j, ((toep n t i j : ℝ) - (toep n id i j : ℝ)) * Z i j := by
  let g (i : ℕ) : Fin n := ⟨i % n, Nat.mod_lt _ (by omega)⟩
  have hg (i : ℕ) (hi : i < n) : (g i).val = i := Nat.mod_eq_of_lt hi
  rw [decompose t Z hs g (fun i => Fin.ext (hg i.val i.isLt))]
  have hp : 0 ≤ u := by
    rw [hu]
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  let a (d i : ℕ) := Z (g i) (g (i+d))
  let L (d : ℕ) := ∑ i ∈ range (n-d), a d i
  have hl (d : ℕ) (hd : d ∈ Icc 1 (n-1)) (e : ℕ) (he : e ∈ Icc 1 (n-1)) (hde : d ≤ e) :
      L e - L d ≤ ((n : ℝ)*B+C) *
        (((e : ℝ) - d) + |(t d : ℝ) - d| + |(t e : ℝ) - e| + 2*u) := by
    have hen := (mem_Icc.mp he).2
    refine shorter hde (by omega : e ≤ n) (a d) (a e) B C _ hB hC ?_ ?_ ?_
    · linarith only [abs_nonneg ((t d : ℝ)-d), abs_nonneg ((t e : ℝ)-e), hp]
    · intro i
      exact (abs_le.mp (h0 _ _)).1
    · intro i hi
      apply (le_abs_self _).trans
      apply hL (g i) (g (i+d)) (g (i+e)) d e (mem_Icc.mp hd).1 hde
      · rw [hg (i+d) (by omega), hg i (by omega)]
      · rw [hg (i+e) (by omega), hg i (by omega)]
  have h := HsDisp.cancel hn t ht L ((n : ℝ)*B+C) u (by positivity) hu hl
  dsimp only [L, a] at h
  linarith only [h]

end HsDiag

namespace HsEnv
open Finset Filter
open scoped Topology
variable {n : ℕ}

lemma right_max {f : ℝ → ℝ} {s a : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hlt : s < 1) (hm : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ f s)
    (hf : HasDerivAt f a s) : a ≤ 0 := by
  apply le_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1-s by linarith))] with h hp hb
  change 0 < h at hp
  change h < 1-s at hb
  simp only [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le)
    (sub_nonpos.mpr (hm (s+h) ⟨by linarith [hs.1], by linarith⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f623c861b3ab7d5e952fbefec9ec415b22ac43d1/proofs/minc-brualdi-cohesiveness-almost-all-ones-matrix.R1.H4.lean#L764-L811 (via LTS Wiki)
-- Adapted to entrywise differentiation at an arbitrary parameter.
lemma slope_per (Y : ℝ → Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → ℝ)
    (s : ℝ) (hd : ∀ i j, HasDerivAt (fun t => Y t i j) (V i j) s)
    (hs : ∀ i j, Y s i j = Y s j i) (hv : ∀ i j, V i j = V j i) :
    HasDerivAt (fun t => (Y t).permanent)
      (∑ i, ∑ j, V i j * (∑ σ : Equiv.Perm (Fin n) with σ i = j,
          ∏ k ∈ univ.erase i, Y s k (σ k))) s := by
  have hprod (σ : Equiv.Perm (Fin n)) := HasDerivAt.fun_finsetProd
    (u := (univ : Finset (Fin n))) (f := fun i t => Y t (σ i) i)
    (f' := fun i => V (σ i) i) (x := s) (fun i _ => hd (σ i) i)
  unfold Matrix.permanent
  refine (HasDerivAt.fun_sum (u := (univ : Finset (Equiv.Perm (Fin n))))
    (fun σ _ => hprod σ)).congr_deriv ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_filter, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, smul_eq_mul]
  rw [hv (σ i) i, mul_comm]
  congr 1
  exact prod_congr rfl fun k _ => hs (σ k) k

lemma slope_penalized (Y : ℝ → Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → ℝ)
    (s c : ℝ) (hd : ∀ i j, HasDerivAt (fun t => Y t i j) (V i j) s)
    (hs : ∀ i j, Y s i j = Y s j i) (hv : ∀ i j, V i j = V j i) :
    HasDerivAt (fun t => (Y t).permanent * Real.exp (c*t + n - ∑ i, ∑ j, Y t i j))
      ((c*(Y s).permanent +
        ∑ i, ∑ j, V i j * ((∑ σ : Equiv.Perm (Fin n) with σ i = j,
          ∏ k ∈ univ.erase i, Y s k (σ k)) - (Y s).permanent)) *
        Real.exp (c*s + n - ∑ i, ∑ j, Y s i j)) s := by
  have hq : HasDerivAt (fun t => ∑ i, ∑ j, Y t i j) (∑ i, ∑ j, V i j) s :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hd i j))
  have hc : HasDerivAt (fun t => c*t + n) c s := by
    simpa using (((hasDerivAt_id' s).const_mul c).add_const (n : ℝ))
  refine ((slope_per Y V s hd hs hv).mul ((hc.sub hq).exp)).congr_deriv ?_
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

end HsEnv

namespace HsEnv
open Finset OMA.R_oeis_a374140_R1_H2_R2
variable {n : ℕ}

lemma unique_scale (A : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 < A i j)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (rx : ∀ i, ∑ j, x i * x j * A i j = 1)
    (ry : ∀ i, ∑ j, y i * y j * A i j = 1) : x = y := by
  funext l
  let r := fun i => x i / y i
  obtain ⟨a,_,hu⟩ := exists_max_image univ r ⟨l, mem_univ _⟩
  obtain ⟨b,_,hv⟩ := exists_min_image univ r ⟨l, mem_univ _⟩
  have hr (i) : 0 < r i := div_pos (hx i) (hy i)
  have e (i j) : r i * r j * (y i * y j * A i j) = x i * x j * A i j := by
    unfold r
    have hi := hy i
    have hj := hy j
    field_simp
  have h (i j) : 0 < y i * y j * A i j := mul_pos (mul_pos (hy i) (hy j)) (ha i j)
  have h1 : 1 ≤ r b * r a := by
    calc
      1 = ∑ j, x b * x j * A b j := (rx b).symm
      _ ≤ ∑ j, r b * r a * (y b * y j * A b j) := by
        refine sum_le_sum fun j hj => ?_
        rw [← e b j]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hu j hj) (hr b).le) (h b j).le
      _ = _ := by rw [← mul_sum, ry, mul_one]
  have he : r b = r a := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hv a (mem_univ _)) hne
    have hf : (∑ j, y a * y j * A a j) < ∑ j, x a * x j * A a j := by
      refine sum_lt_sum (fun j hj => ?_) ⟨a, mem_univ _, ?_⟩
      · rw [← e a j]
        exact le_mul_of_one_le_left (h a j).le (h1.trans (by
          rw [mul_comm (r b)]
          exact mul_le_mul_of_nonneg_left (hv j hj) (hr a).le))
      · rw [← e a a]
        exact lt_mul_of_one_lt_left (h a a) (h1.trans_lt
          (mul_lt_mul_of_pos_right hlt (hr a)))
    rw [rx, ry] at hf
    exact (lt_irrefl _ hf)
  have all (i) : r i = r a := le_antisymm (hu i (mem_univ _)) (he ▸ hv i (mem_univ _))
  have h2 : r a * r a = 1 := by
    calc
      _ = ∑ j, r a * r a * (y a * y j * A a j) := by rw [← mul_sum, ry, mul_one]
      _ = ∑ j, x a * x j * A a j :=
        sum_congr rfl fun j _ => by simpa only [all j] using e a j
      _ = _ := rx a
  have h3 : r a = 1 := by nlinarith [hr a]
  exact (div_eq_one_iff_eq (hy l).ne').mp ((all l).trans h3)

lemma per_prod (A : Fin n → Fin n → ℝ) (r : Fin n → ℝ) :
    (Matrix.of fun i j => r i * r j * A i j).permanent =
      (Matrix.of A).permanent * (∏ i, r i)^2 := by
  simp only [Matrix.permanent, Matrix.of_apply, prod_mul_distrib, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.prod_comp σ r]
  ring

lemma pos_per (A : Fin n → Fin n → ℝ) (ha : ∀ i j, 0 < A i j) :
    0 < (Matrix.of A).permanent := by
  unfold Matrix.permanent
  exact sum_pos (fun σ _ => prod_pos fun j _ => ha (σ j) j) univ_nonempty

end HsEnv

namespace HsEnv
open Finset OMA.R_oeis_a374140_R1_H2_R2
open Filter
open scoped Topology

variable {n : ℕ}

lemma at_balance (A : Fin n → Fin n → ℝ) (r : Fin n → ℝ) (c : ℝ)
    (hr : ∀ i, ∑ j, r i * r j * A i j = 1) :
    (Matrix.of fun i j => r i * r j * A i j).permanent *
      Real.exp (c + n - ∑ i, ∑ j, r i * r j * A i j) =
      Real.exp c * (Matrix.of fun i j => r i * r j * A i j).permanent := by
  simp only [hr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, add_sub_cancel_right]
  exact mul_comm _ _

set_option maxHeartbeats 800000 in
lemma exists_peak (A : ℝ → Fin n → Fin n → ℝ)
    (hc : ∀ i j, Continuous (fun s => A s i j))
    (ha : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i j, 0 < A s i j)
    (hs : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i j, A s i j = A s j i)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i, A s i i = 1) (c : ℝ) :
    ∃ (s : ℝ) (z : Fin n → ℝ), s ∈ Set.Icc (0:ℝ) 1 ∧
      (∀ i, 0 < z i ∧ z i ≤ 2) ∧ (∀ i, ∑ j, z i * z j * A s i j = 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 2) →
        (Matrix.of fun i j => r i * r j * A t i j).permanent *
        Real.exp (c*t + n - ∑ i, ∑ j, r i * r j * A t i j) ≤
        (Matrix.of fun i j => z i * z j * A s i j).permanent *
        Real.exp (c*s + n - ∑ i, ∑ j, z i * z j * A s i j) := by
  let I := Set.Icc (0:ℝ) 1
  let B := Set.Icc (0 : Fin n → ℝ) (fun _ => 2)
  let F (p : ℝ × (Fin n → ℝ)) :=
    (Matrix.of fun i j => p.2 i * p.2 j * A p.1 i j).permanent *
    Real.exp (c*p.1 + n - ∑ i, ∑ j, p.2 i * p.2 j * A p.1 i j)
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have h1 : (fun _ => (1 : ℝ)) ∈ B :=
    ⟨fun _ => zero_le_one, fun _ => by change (1:ℝ) ≤ 2; norm_num⟩
  have hc' (i j) : Continuous (fun p : ℝ × (Fin n → ℝ) => p.2 i * p.2 j * A p.1 i j) :=
    (((continuous_apply i).comp continuous_snd).mul
      ((continuous_apply j).comp continuous_snd)).mul ((hc i j).comp continuous_fst)
  have hF : Continuous F := by
    unfold F Matrix.permanent
    refine Continuous.mul ?_ (Continuous.rexp (Continuous.sub ?_ ?_))
    · exact continuous_finsetSum _ fun σ _ =>
        continuous_finsetProd _ fun i _ => hc' (σ i) i
    · exact (continuous_const.mul continuous_fst).add continuous_const
    · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc' i j
  obtain ⟨⟨s,r⟩, ⟨hi,hr⟩, hpeak⟩ := ((show IsCompact I from isCompact_Icc).prod
    (show IsCompact B from isCompact_Icc)).exists_isMaxOn ⟨(0,fun _ => 1), h0, h1⟩ hF.continuousOn
  have hm := isMaxOn_iff.mp hpeak
  have hp : 0 < F (s,r) := by
    refine lt_of_lt_of_le ?_ (hm (0,fun _ => 1) ⟨h0,h1⟩)
    refine mul_pos (pos_per _ ?_) (Real.exp_pos _)
    intro i j
    simpa using ha 0 h0 i j
  have hpos (i) : 0 < r i := by
    refine lt_of_le_of_ne (show 0 ≤ r i from hr.1 i) fun he => ?_
    have hprod := prod_eq_zero (mem_univ i) (show r i = 0 from he.symm)
    unfold F at hp
    dsimp only at hp
    rw [per_prod, hprod] at hp
    simp at hp
  obtain ⟨z,hz,rz,hmax⟩ := PTMax.extremum (A s) (ha s hi) (hs s hi) (hd s hi)
  refine ⟨s,z,hi,hz,rz,?_⟩
  intro t ht v hv
  refine (hm (t,v) ⟨ht,(fun i => (hv i).1),(fun i => (hv i).2)⟩).trans ?_
  change (Matrix.of fun i j => r i * r j * A s i j).permanent *
    Real.exp (c*s + n - ∑ i, ∑ j, r i * r j * A s i j) ≤ _
  rw [per_prod, per_prod, sub_eq_add_neg (c*s + n), sub_eq_add_neg (c*s + n),
    Real.exp_add (c*s + n), Real.exp_add (c*s + n)]
  have hbound := hmax r (fun i => ⟨hpos i,hr.2 i⟩)
  have hmul := mul_le_mul_of_nonneg_left hbound
    (mul_pos (pos_per (A s) (ha s hi)) (Real.exp_pos (c*s + n))).le
  linarith only [hmul]

end HsEnv

namespace HsEnv
open Finset Filter OMA.R_oeis_a374140_R1_H2_R2
open scoped Topology
variable {n : ℕ}

/- Compare the endpoint permanents using only the cofactors at a single
balanced point. The varying maximizing scale need not be differentiated. -/
set_option maxHeartbeats 1300000 in
theorem bridge (A : ℝ → Fin n → Fin n → ℝ) (V : Fin n → Fin n → ℝ)
    (hdv : ∀ s i j, HasDerivAt (fun t => A t i j) (V i j) s)
    (hv : ∀ i j, V i j = V j i)
    (ha : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i j, 0 < A s i j)
    (hs : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i j, A s i j = A s j i)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ i, A s i i = 1)
    (x y : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (rx : ∀ i, ∑ j, x i * x j * A 1 i j = 1)
    (ry : ∀ i, ∑ j, y i * y j * A 0 i j = 1)
    (c : ℝ)
    (hg : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ z : Fin n → ℝ, (∀ i, 0 < z i) →
      (∀ i, ∑ j, z i * z j * A s i j = 1) →
      let Y := Matrix.of fun i j => z i * z j * A s i j;
      -(c * Y.permanent) ≤ ∑ i, ∑ j, z i * z j * V i j *
          ((∑ σ : Equiv.Perm (Fin n) with σ i = j, ∏ k ∈ univ.erase i, Y k (σ k)) -
            Y.permanent)) :
    (Matrix.of fun i j => y i * y j * A 0 i j).permanent ≤
      Real.exp c * (Matrix.of fun i j => x i * x j * A 1 i j).permanent := by
  let p := (Matrix.of fun i j => x i * x j * A 1 i j).permanent
  have hlim : Tendsto (fun b : ℝ => Real.exp b * p) (𝓝[>] c) (𝓝 (Real.exp c * p)) :=
    (Real.continuous_exp.mul continuous_const).continuousWithinAt
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with b hb
  change c < b at hb
  have hc (i j) : Continuous (fun s => A s i j) :=
    continuous_iff_continuousAt.mpr fun s => (hdv s i j).continuousAt
  obtain ⟨s,z,hi,hz,rz,hm⟩ := exists_peak A hc ha hs hd b
  have zp (i) := (hz i).1
  have he : s = 1 := by
    by_contra hn
    have hlt := lt_of_le_of_ne hi.2 hn
    let Y := fun t => Matrix.of fun i j => z i * z j * A t i j
    let T := fun i j => z i * z j * V i j
    have dt (i j) : HasDerivAt (fun t => Y t i j) (T i j) s :=
      (hdv s i j).const_mul (z i * z j)
    have sy (i j) : Y s i j = Y s j i := by
      simp only [Y, Matrix.of_apply, hs s hi i j, mul_comm (z i) (z j)]
    have st (i j) : T i j = T j i := by
      unfold T
      rw [hv i j, mul_comm (z i) (z j)]
    have heq := slope_penalized Y T s b dt sy st
    have hnon := right_max hi hlt
      (fun t ht => hm t ht z (fun i => ⟨(zp i).le, (hz i).2⟩)) heq
    have hq := nonpos_of_mul_nonpos_left hnon (Real.exp_pos _)
    have hp : 0 < (Y s).permanent :=
      pos_per _ (fun i j => mul_pos (mul_pos (zp i) (zp j)) (ha s hi i j))
    have hsum := hg s hi z zp rz
    change -(c * (Y s).permanent) ≤ ∑ i, ∑ j, T i j *
      ((∑ σ : Equiv.Perm (Fin n) with σ i = j,
          ∏ k ∈ univ.erase i, Y s k (σ k)) - (Y s).permanent) at hsum
    linarith only [hsum, hq, mul_lt_mul_of_pos_right hb hp]
  subst s
  have hz' := unique_scale (A 1) (ha 1 hi) z x zp hx rz rx
  subst z
  have h0 : (0 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨v,vp,rv,_⟩ := PTMax.extremum (A 0) (ha 0 h0) (hs 0 h0) (hd 0 h0)
  have eq := unique_scale (A 0) (ha 0 h0) v y (fun i => (vp i).1) hy rv ry
  subst v
  have h := hm 0 h0 y (fun i => ⟨(hy i).le, (vp i).2⟩)
  rw [at_balance _ _ (b*0) ry, at_balance _ _ (b*1) rx,
    mul_zero, Real.exp_zero, one_mul, mul_one] at h
  exact h

end HsEnv

open Finset OMA.S_oeis_a374140

set_option maxHeartbeats 1200000 in
theorem slope_bound (hreg : H1) {n : ℕ} (hn : 5 < n) (hn' : 2^56 ≤ n)
    (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A i j = (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ))
    (hsy : ∀ i j, A i j = A j i)
    (z : Fin n → ℝ) (hz : ∀ i, 0 < z i) (hr : ∀ i, ∑ j, z i * z j * A i j = 1) :
    let X := Matrix.of fun i j => z i * z j * A i j;
    -(2^54*(∑ d ∈ Icc 1 (n-1), ((t d : ℝ)-d)^2)/(n:ℝ)^3*X.permanent) ≤
      ∑ i, ∑ j, z i * z j * ((toep n t i j : ℝ)-(toep n id i j : ℝ)) *
        ((∑ σ : Equiv.Perm (Fin n) with σ i = j, ∏ k ∈ univ.erase i, X k (σ k)) -
          X.permanent) := by
  intro X
  have hN : (2:ℝ)^56 ≤ n := by exact_mod_cast hn'
  have np : 0 < (n:ℝ) := lt_of_lt_of_le (by norm_num) hN
  have hx (i j) : X i j = X j i := by
    simp only [X, Matrix.of_apply, hsy i j, mul_comm (z i) (z j)]
  obtain ⟨_,_,h8,hl,hu,ho⟩ := HsScale.scale hn t ht s hs A ha z hz hr
  have hp : 0 ≤ X.permanent := by
    unfold Matrix.permanent
    exact sum_nonneg fun σ _ => prod_nonneg fun i _ =>
      le_trans (show 0 ≤ 1/(4*(n:ℝ)^2) by positivity) (hl (σ i) i)
  let G := fun i j => (∑ σ : Equiv.Perm (Fin n) with σ i = j,
    ∏ k ∈ univ.erase i, X k (σ k)) - X.permanent
  obtain ⟨hgs,hg,hg'⟩ := hreg n hn' X hx hr hl hu ho
  let Z := fun i j => z i * z j * G i j
  let B := 2^51*X.permanent/(n:ℝ)^4
  let C := 2^36*X.permanent/(n:ℝ)^3
  let u := (∑ d ∈ Icc 1 (n-1), |(t d : ℝ) - d|) / n
  have up : 0 ≤ u := div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) np.le
  have hzs (i j) : Z i j = Z j i := by
    unfold Z
    rw [show G i j = G j i from hgs i j, mul_comm (z i) (z j)]
  have h0 (i j) : |Z i j| ≤ C :=
    HsBounds.entry np (hz i) (hz j) (h8 i) (h8 j) hp (hg i j)
  have hL (i j k : Fin n) (d e : ℕ) (hd : 1 ≤ d) (hde : d ≤ e)
      (hj : j.val = i.val + d) (hk : k.val = i.val + e) :
      |Z i k - Z i j| ≤ B * (((e : ℝ) - d) + |(t d : ℝ) - d| + |(t e : ℝ) - e| + 2*u) := by
    have hnn : 0 ≤ (e:ℝ)-d := sub_nonneg.mpr (Nat.cast_le.mpr hde)
    obtain ⟨hdz,hdx,hds⟩ := HsSmooth.smooth hn t ht s hs A ha z hz hr h8 u
      rfl i j k d e hd hde hj hk
    exact HsBounds.smooth_entry np (hz i) (hz k) (h8 i) (h8 k) hp
      (by positivity) (hg i j) (hg' i j k) hdz hdx hds
  have hD : 0 ≤ ∑ d ∈ Icc 1 (n-1), ((t d : ℝ)-d)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hmain := HsDiag.bands hn t ht Z hzs B C u (by unfold B; positivity)
    (by unfold C; positivity) rfl h0 hL
  refine ((HsBounds.absorb np hp hD).trans hmain).trans_eq ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change _ * (z i * z j * G i j) = z i * z j * _ * G i j
  ring

open Finset OMA.S_oeis_a374140 OMA.R_oeis_a374140_R1_H2_R2

set_option maxHeartbeats 900000 in
theorem compare_large (hreg : H1) {n : ℕ} (hn : 5 < n) (hn' : 2^56 ≤ n)
    (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (x y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (rx : ∀ i, ∑ j, x i * x j * (toep n t i j : ℝ) = 1)
    (ry : ∀ i, ∑ j, y i * y j * (toep n id i j : ℝ) = 1) :
    (Matrix.of fun i j => y i * y j * (toep n id i j : ℝ)).permanent ≤
      Real.exp (2^54 * (∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2) / (n:ℝ)^3) *
        (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent := by
  let A := fun (s : ℝ) (i j : Fin n) =>
    (1-s)*(toep n id i j : ℝ) + s*(toep n t i j : ℝ)
  let V := fun (i j : Fin n) => (toep n t i j : ℝ) - (toep n id i j : ℝ)
  have h0 (i j) : A 0 i j = (toep n id i j : ℝ) := by simp [A]
  have h1 (i j) : A 1 i j = (toep n t i j : ℝ) := by simp [A]
  have rx' (i) : ∑ j, x i * x j * A 1 i j = 1 := by simp_rw [h1]; exact rx i
  have ry' (i) : ∑ j, y i * y j * A 0 i j = 1 := by simp_rw [h0]; exact ry i
  have hv (i j) : V i j = V j i := by
    unfold V
    rw [PTCost.symmetric t i j, PTCost.symmetric id i j]
  have ha (s) (hs : s ∈ Set.Icc (0:ℝ) 1) (i j) : 0 < A s i j := by
    have h := PTCost.positive ht i j
    have h' := PTCost.positive (Set.bijOn_id (Set.Icc 1 (n-1))) i j
    unfold A
    by_cases h0s : s = 0
    · simpa [h0s] using h'
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) h'.le)
      (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h0s)) h)
  have hsym (s) (_hs : s ∈ Set.Icc (0:ℝ) 1) (i j) : A s i j = A s j i := by
    unfold A
    rw [PTCost.symmetric t i j, PTCost.symmetric id i j]
  have hd (s) (_hs : s ∈ Set.Icc (0:ℝ) 1) (i) : A s i i = 1 := by
    simp [A, toep]
  have hdv (s i j) : HasDerivAt (fun r => A r i j) (V i j) s := by
    refine ((((hasDerivAt_id' s).const_sub (1:ℝ)).mul_const
      (toep n id i j : ℝ)).add ((hasDerivAt_id' s).mul_const
      (toep n t i j : ℝ))).congr_deriv ?_
    unfold V
    ring
  have h := HsEnv.bridge A V hdv hv ha hsym hd x y hx hy rx' ry'
    (2^54 * (∑ d ∈ Icc 1 (n-1), ((t d : ℝ) - d)^2) / (n:ℝ)^3)
    (fun s hs z hz hr => slope_bound hreg hn hn' t ht s hs (A s)
      (fun _ _ => rfl) (hsym s hs) z hz hr)
  simp only [h0, h1] at h
  exact h

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1_H2_R2.H2 := by
  intro hreg hsmall n hn t ht x y m hx hy rx ry hm he cost hc
  by_cases hb : n < 2^56
  · exact hsmall n hn hb t ht x y m hx hy rx ry hm he hc
  have hN := le_of_not_gt hb
  refine (compare_large hreg hn hN t ht x y hx hy rx ry).trans ?_
  have hm' : 1/(2*(n:ℝ)) ≤ m := by
    obtain ⟨i,hi⟩ := he
    rw [← hi]
    exact (HsScale.scale hn t ht 1 ⟨zero_le_one,le_rfl⟩
      (fun i j => (toep n t i j : ℝ)) (by intros; simp) x hx rx).2.1 i
  have hp : 0 < (Matrix.of fun i j => x i * x j * (toep n t i j : ℝ)).permanent :=
    HsEnv.pos_per _ (fun i j => mul_pos (mul_pos (hx i) (hx j)) (PTCost.positive ht i j))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (HsBounds.finish (by exact_mod_cast hN) (sum_nonneg fun _ _ => sq_nonneg _) hm')) hp.le

end OMA.R_oeis_a374140_R1_H2_R2_H2_R1
