import OMAReductions.R_oeis_a379151_R2

-- Reduction oeis-a379151.R2.H2.R2 of step oeis-a379151.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a379151_R2_H2_R2

open Finset Filter

/- The two open inputs count adjacent bit changes on dyadic prefixes.
The first asks only for a positive fraction of changes. Even the sine
estimate at error 1/2 implies this condition, by change_density_required.
The second concerns one fixed distance at a time. Its cutoff may vary
with the distance.

For the forward implication choose a window of length L² and sample
the change indicator at stride L. A nonzero amplitude below 2^(-L²)
forces all L samples to vanish. The diagonal of the second moment has
L terms, and every distinct pair has separation at least L. After
normalization both contributions are small. The exact zeros are counted
separately by dyadic_zero_formula. -/

/- Write x for an integer row. The phase at position j differs from
π (x mod 2^j) / 2^j by a multiple of π. Thus a small absolute sine
forces the remainder to be close to one of the two endpoints. -/
private theorem abs_sine_residue (x j : ℕ) :
    |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1))| =
      Real.sin (Real.pi * ((x % 2^j : ℕ) : ℝ) / (2 : ℝ)^j) := by
  let r := x % 2^j
  let q := x / 2^j
  have decomposition : (x : ℝ) = (2 : ℝ)^j * q + r := by
    exact_mod_cast (Nat.div_add_mod x (2^j)).symm
  have phase : 2 * Real.pi * x / (2 : ℝ)^(j+1) =
      Real.pi * r / (2 : ℝ)^j + q * Real.pi := by
    rw [decomposition, pow_succ]
    field_simp
    ring
  have hr : (r : ℝ) < (2 : ℝ)^j := by
    exact_mod_cast (Nat.mod_lt x (by positivity : 0 < 2^j))
  have upper : Real.pi * r / (2 : ℝ)^j ≤ Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hr.le Real.pi_pos.le
  rw [phase, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) upper)]

private theorem chord_lower (r p : ℝ) (hp : 0 < p) (hr : 0 ≤ r) (hrp : r ≤ p) :
    2 * min r (p-r) / p ≤ Real.sin (Real.pi * r / p) := by
  have aux (t : ℝ) (ht : 0 ≤ t) (hle : 2*t ≤ p) :
      2*t/p ≤ Real.sin (Real.pi * t / p) := by
    have up : Real.pi*t/p ≤ Real.pi/2 := by
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
    refine le_trans ?_ (Real.mul_le_sin (by positivity) up)
    field_simp
    exact le_rfl
  rcases le_total r (p-r) with h|h
  · rw [min_eq_left h]
    exact aux r hr (by linarith)
  · rw [min_eq_right h]
    have e : Real.pi * (p-r) / p = Real.pi - Real.pi * r / p := by
      field_simp
    simpa only [e, Real.sin_pi_sub] using aux (p-r) (by linarith) (by linarith)

-- The two middle quarters are precisely the 01 and 10 bit pairs.
private theorem active_pair (x t : ℕ) (h : x / 2^t % 4 = 1 ∨ x / 2^t % 4 = 2) :
    (1:ℝ)/2 ≤ |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ ((t+2)+1))| := by
  let q := 2^t
  let r := x % (q*4)
  have hq : 0 < q := by unfold q; positivity
  have rangeQ : 1 ≤ r / q ∧ r / q < 3 := by
    dsimp only [r, q]
    rw [Nat.mod_mul_right_div_self]
    omega
  have hlo : (q : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (show q ≤ r by simpa using (Nat.le_div_iff_mul_le hq).mp rangeQ.1)
  have hhi : (r : ℝ) < 3 * q := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp rangeQ.2
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [abs_sine_residue]
  have he : (2 : ℕ)^(t+2) = q*4 := by rw [pow_add]; rfl
  have he' : (2 : ℝ)^(t+2) = (q : ℝ)*4 := by exact_mod_cast he
  rw [he, he']
  apply le_trans _ (chord_lower r ((q : ℝ)*4) (by positivity) (by positivity) (by linarith))
  rw [le_div_iff₀ (by positivity)]
  linarith [show (q : ℝ) ≤ min (r : ℝ) (q*4-r) from le_min hlo (by linarith)]

private theorem backward_double (x j : ℕ) :
    |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1))| ≤
      2 * |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ ((j+1)+1))| := by
  let z := 2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ ((j+1)+1)
  have e : 2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1) = 2*z := by
    unfold z
    rw [pow_succ _ (j+1)]
    ring
  rw [e, Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one z)

-- A change a distance d below the position gives a lower bound 2^(-d-1).
private theorem backward_iterate (x j d : ℕ) :
    |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1))| ≤
      (2 : ℝ)^d * |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+d+1))| := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ (2 : ℝ) d, mul_assoc ((2 : ℝ)^d) 2, ← Nat.add_assoc j d 1]
    exact ih.trans (mul_le_mul_of_nonneg_left (backward_double x (j+d)) (by positivity))

private theorem window_blank (x a L i : ℕ) (hi : i < L)
    (h : |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (a+L+1+1))| < 1 / (2 : ℝ)^L) :
    ¬(x / 2^(a+i) % 4 = 1 ∨ x / 2^(a+i) % 4 = 2) := by
  intro hact
  let d := L-1-i
  have hd : d+1 ≤ L := by unfold d; omega
  have eq : a+i+2+d = a+L+1 := by unfold d; omega
  have b := (active_pair x (a+i) hact).trans (backward_iterate x (a+i+2) d)
  rw [eq] at b
  have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  rw [pow_succ] at p
  have bs := b.trans_lt (mul_lt_mul_of_pos_left h (by positivity))
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at bs
  linarith

-- Exact zeros can be bounded independently of the window length.
private theorem exact_zero (x j : ℕ) :
    |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1))| = 0 ↔ 2^j ∣ x := by
  rw [abs_sine_residue, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    by_contra hne
    have hp : 0 < ((x % 2^j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
    have hr : ((x % 2^j : ℕ) : ℝ) < (2 : ℝ)^j := by
      exact_mod_cast (Nat.mod_lt x (by positivity : 0 < 2^j))
    have hi : Real.pi * ((x % 2^j : ℕ) : ℝ) / (2 : ℝ)^j < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left hr Real.pi_pos
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) hi).ne' h
  · intro h
    simp [h]

private theorem zero_cutoff (k j : ℕ)
    (hz : |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k+1) : ℕ) : ℝ) /
      (2 : ℝ) ^ (j+1))| = 0) : j ≤ Nat.log 2 (2*k) := by
  have h := (exact_zero _ j).mp hz
  have hd := (Nat.dvd_div_iff_mul_dvd (Nat.succ_dvd_centralBinom k)).mp h
  have hc : 2^j ∣ Nat.centralBinom k := dvd_trans (dvd_mul_left _ _) hd
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos k).ne').mp hc
  exact hv.trans (Nat.factorization_choose_le_log (n := 2*k) (k := k))

private theorem prefix_zero (x L j : ℕ) (hj : j ≤ L)
    (h : |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1))| < 1 / (2 : ℝ)^L) :
    |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ) ^ (j+1))| = 0 := by
  rw [exact_zero, Nat.dvd_iff_mod_eq_zero]
  by_contra ne
  let r := x % 2^j
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  have hu : (r:ℝ)+1 ≤ (2:ℝ)^j := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt x (by positivity : 0 < 2^j))
  have hm : 1 ≤ min (r:ℝ) ((2:ℝ)^j-r) := le_min hr (by linarith)
  rw [abs_sine_residue] at h
  have hl := (chord_lower r ((2 : ℝ)^j) (by positivity) (by positivity) (by linarith)).trans_lt h
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  have ht : 1 ≤ 2 * min (r:ℝ) ((2:ℝ)^j-r) := by linarith
  exact (not_lt.mpr (div_le_div₀ (zero_le_one.trans ht) ht (by positivity) hp)) hl

private theorem delay_sum (m L : ℕ) (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∑ j ∈ range m, if j ≤ L then (0:ℝ) else F (j-(L+1))) ≤
      ∑ a ∈ range (m-1), F a := by
  let H := fun j => if j ≤ L then (0:ℝ) else F (j-(L+1))
  have ht (j : ℕ) : H (L+1+j) = F j := by
    unfold H
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hp : (∑ j ∈ range (L+1), H j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    exact if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  apply le_trans (b := ∑ j ∈ range (L+1+(m-1)), H j)
  · refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega : m ≤ L+1+(m-1))) ?_
    intro j _ _
    split
    · exact le_rfl
    · exact hF _
  · rw [sum_range_add, hp, zero_add]
    exact le_of_eq (sum_congr rfl fun j _ => ht j)

/- Center the change indicator at μ. A nonzero small value at position j
leaves L² successive pairs unchanged. At the L offsets 0,L,...,(L−1)L
the centered sum is then −Lμ. Charge its square to the unique start
a = j − (L²+1). A short prefix can only contribute exact zeros. -/
private theorem row_charge (x m L : ℕ) (μ : ℝ) (g : ℕ → ℝ)
    (hg : ∀ t, ¬(x / 2^t % 4 = 1 ∨ x / 2^t % 4 = 2) → g t = -μ) :
    ((L:ℝ)*μ)^2 * ((∑ j ∈ range m,
      if |Real.sin (2 * Real.pi * (x:ℝ) / (2:ℝ)^(j+1))| < 1/(2:ℝ)^(L*L)
      then (1:ℕ) else 0 : ℕ) : ℝ) ≤
    ((L:ℝ)*μ)^2 * ((∑ j ∈ range m,
      if |Real.sin (2 * Real.pi * (x:ℝ) / (2:ℝ)^(j+1))| = 0
      then (1:ℕ) else 0 : ℕ) : ℝ) +
    ∑ a ∈ range (m-1), (∑ i ∈ range L, g (a+i*L))^2 := by
  let F := fun a => (∑ i ∈ range L, g (a+i*L))^2
  apply le_trans _ (add_le_add le_rfl (delay_sum m (L*L) F (fun _ => sq_nonneg _)))
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have ht : 0 ≤ if j ≤ L*L then (0:ℝ) else F (j-(L*L+1)) := by
    split
    · exact le_rfl
    · exact sq_nonneg _
  by_cases small : |Real.sin (2 * Real.pi * (x:ℝ) / (2:ℝ)^(j+1))| < 1/(2:ℝ)^(L*L)
  · rw [if_pos small, Nat.cast_one, mul_one]
    by_cases zero : |Real.sin (2 * Real.pi * (x:ℝ) / (2:ℝ)^(j+1))| = 0
    · rw [if_pos zero, Nat.cast_one, mul_one]
      exact le_add_of_nonneg_right ht
    have late : ¬j ≤ L*L := fun early => zero (prefix_zero x (L*L) j early small)
    rw [if_neg zero, Nat.cast_zero, mul_zero, zero_add, if_neg late]
    let a := j-(L*L+1)
    have ea : j = a+L*L+1 := by unfold a; omega
    have ew : (∑ i ∈ range L, g (a+i*L)) = -(L:ℝ)*μ := by
      have hw := window_blank x a (L*L)
      rw [ea] at small
      calc
        _ = ∑ _i ∈ range L, -μ := sum_congr rfl fun i hi =>
          hg _ (hw (i*L) (Nat.mul_lt_mul_of_pos_right (mem_range.mp hi)
            ((Nat.zero_le i).trans_lt (mem_range.mp hi))) small)
        _ = _ := by simp
    change ((L:ℝ)*μ)^2 ≤ (∑ i ∈ range L, g (a+i*L))^2
    rw [ew, neg_mul, neg_sq]
  · rw [if_neg small, Nat.cast_zero, mul_zero]
    exact add_nonneg (by positivity) ht

-- Use the 2k−1 internal adjacent pairs of each length-2k row.
private theorem odd_grid (n : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ _a ∈ range (2*k-1), (1:ℝ)) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [show 2*(n+1)-1=2*n+1 by omega]
    push_cast
    ring

-- Moving a bounded sum by i changes at most i terms at either end.
private theorem offset_bound (f : ℕ → ℝ) (hf : ∀ a, |f a| ≤ 1) (m i : ℕ) :
    (∑ a ∈ range m, f (a+i)) ≤ (∑ a ∈ range m, f a) + 2*i := by
  have hhi : (∑ a ∈ range i, f (m+a)) ≤ (i:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ range i, (1:ℝ) := sum_le_sum fun a _ => (le_abs_self _).trans (hf _)
      _ = _ := by simp
  have hlo : -(i:ℝ) ≤ ∑ a ∈ range i, f a := by
    calc
      _ = ∑ _a ∈ range i, (-1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun a _ => (abs_le.mp (hf a)).1
  have eq : (∑ a ∈ range (i+m), f a) = ∑ a ∈ range (m+i), f a := by rw [add_comm i m]
  rw [sum_range_add, sum_range_add] at eq
  simp_rw [Nat.add_comm i] at eq
  linarith

private theorem offset_product (g : ℕ → ℕ → ℝ) (hg : ∀ k a, |g k a| ≤ 1)
    (n i j : ℕ) (hij : i ≤ j) :
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), g k (a+i)*g k (a+j)) ≤
      (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), g k a * g k (a+(j-i))) + 2*i*n := by
  have hrow (k : ℕ) :
      (∑ a ∈ range (2*k-1), g k (a+i)*g k (a+j)) ≤
      (∑ a ∈ range (2*k-1), g k a * g k (a+(j-i))) + 2*i := by
    have absprod (a : ℕ) : |g k a * g k (a+(j-i))| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hg _ _) (abs_nonneg _) (hg _ _)
    have h := offset_bound _ absprod (2*k-1) i
    simpa only [Nat.add_assoc, Nat.add_sub_of_le hij] using h
  have h := sum_le_sum (s := Icc 1 n) fun k _ => hrow k
  rw [sum_add_distrib] at h
  simpa [Nat.card_Icc, mul_comm, mul_left_comm, mul_assoc] using h

-- All distinct sample offsets are separated by a distance between L and L².
private theorem off_diagonal (g : ℕ → ℕ → ℝ) (hg : ∀ k a, |g k a| ≤ 1)
    (n L : ℕ) (b : ℝ)
    (hcov : ∀ d ∈ Icc L (L*L), (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1),
      g k a * g k (a+d)) ≤ b)
    (i j : ℕ) (hi : i < L) (hj : j < L) (hne : i ≠ j) :
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), g k (a+i*L)*g k (a+j*L)) ≤ b + 2*L*L*n := by
  have aux (u v : ℕ) (huv : u < v) (hv : v < L) :
      (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), g k (a+u*L)*g k (a+v*L)) ≤ b + 2*L*L*n := by
    have hu : (u:ℝ) ≤ L := by exact_mod_cast (huv.trans hv).le
    have hd : v*L-u*L ∈ Icc L (L*L) := by
      rw [← Nat.sub_mul, mem_Icc]
      exact ⟨by simpa using Nat.mul_le_mul_right L (show 1 ≤ v-u by omega),
        Nat.mul_le_mul_right L (show v-u ≤ L by omega)⟩
    refine (offset_product g hg n (u*L) (v*L) (Nat.mul_le_mul_right L huv.le)).trans
      (add_le_add (hcov _ hd) ?_)
    rw [Nat.cast_mul, ← mul_assoc (2 : ℝ)]
    gcongr
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux i j h hj
  · simpa only [mul_comm (g _ (_+j*L)) (g _ (_+i*L))] using aux j i h hi

private theorem energy_expansion (g : ℕ → ℕ → ℝ) (n L : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (∑ i ∈ range L, g k (a+i*L))^2) =
      ∑ i ∈ range L, ∑ j ∈ range L,
        ∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), g k (a+i*L)*g k (a+j*L) := by
  calc
    _ = ∑ k ∈ Icc 1 n, ∑ i ∈ range L, ∑ j ∈ range L, ∑ a ∈ range (2*k-1),
        g k (a+i*L)*g k (a+j*L) := by
      refine sum_congr rfl fun k _ => ?_
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]

/- Each diagonal term costs at most n². Each ordered pair of distinct
offsets costs the fixed-distance covariance bound plus 2L²n for the
row boundaries. No independence assumption enters this estimate. -/
private theorem energy_bound (g : ℕ → ℕ → ℝ) (hg : ∀ k a, |g k a| ≤ 1)
    (n L : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hcov : ∀ d ∈ Icc L (L*L), (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1),
      g k a * g k (a+d)) ≤ b) :
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (∑ i ∈ range L, g k (a+i*L))^2) ≤
      L * (n:ℝ)^2 + (L:ℝ)^2 * (b + 2*L*L*n) := by
  rw [energy_expansion]
  calc
    _ ≤ ∑ i ∈ range L, ∑ j ∈ range L,
        ((if i=j then (n:ℝ)^2 else 0) + (b + 2*L*L*n)) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      by_cases h : i = j
      · subst j
        rw [if_pos rfl]
        apply le_add_of_le_of_nonneg _ (by positivity)
        rw [← odd_grid]
        refine sum_le_sum fun k _ => sum_le_sum fun a _ => ?_
        exact (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_one₀ (hg _ _) (abs_nonneg _) (hg _ _))
      · rw [if_neg h, zero_add]
        exact off_diagonal g hg n L b hcov i j (mem_range.mp hi) (mem_range.mp hj) h
    _ = _ := by
      have e (i : ℕ) (hi : i ∈ range L) :
          (∑ j ∈ range L, if i=j then (n:ℝ)^2 else 0) = (n:ℝ)^2 := by
        rw [sum_ite_eq, if_pos hi]
      rw [show (∑ i ∈ range L, ∑ j ∈ range L,
          ((if i=j then (n:ℝ)^2 else 0) + (b + 2*L*L*n))) =
          ∑ _i ∈ range L, ((n:ℝ)^2 + L*(b + 2*L*L*n)) by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_add_distrib, e i hi]
        simp only [sum_const, card_range, nsmul_eq_mul]]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring

private theorem combine_bounds (L n ρ μ ε η B Z : ℝ)
    (hl : 0 < L) (hn : 0 ≤ n) (hr : 0 < ρ) (hm : ρ ≤ μ)
    (he : 0 < ε) (hη : 3*η ≤ ε/2*ρ^2)
    (hL : 1 ≤ η*L) (hN : 2*L*L ≤ η*n) (hZ : Z ≤ ε/2*n^2)
    (h : (L*μ)^2*B ≤ (L*μ)^2*Z + (L*n^2 + L^2*(η*n^2 + 2*L*L*n))) :
    B ≤ ε*n^2 := by
  have hm' := hr.trans_le hm
  have hL' := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L*n^2)
  have hN' := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ L^2*n)
  have hη' : 3*η ≤ ε/2*μ^2 := hη.trans (by gcongr)
  have hcost : L*n^2 + L^2*(η*n^2 + 2*L*L*n) ≤ (L*μ)^2 * (ε/2*n^2) := by
    nlinarith only [hL', hN', mul_le_mul_of_nonneg_right hη' (by positivity : 0 ≤ L^2*n^2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L*μ)^2)
  nlinarith only [h, hcost, mul_le_mul_of_nonneg_left hZ (sq_nonneg (L*μ))]

-- The finite comparison applies to any triangle of integer rows.
private theorem finite_estimate (X : ℕ → ℕ) (g : ℕ → ℕ → ℝ) (n L : ℕ) (μ b : ℝ)
    (hb : 0 ≤ b) (hg : ∀ k a, |g k a| ≤ 1)
    (hblank : ∀ k t, ¬(X k / 2^t % 4 = 1 ∨ X k / 2^t % 4 = 2) → g k t = -μ)
    (hcov : ∀ d ∈ Icc L (L*L), (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1),
      g k a * g k (a+d)) ≤ b) :
    ((L:ℝ)*μ)^2 * ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k),
      if |Real.sin (2 * Real.pi * (X k : ℝ) / (2:ℝ)^(j+1))| < 1/(2:ℝ)^(L*L)
      then (1:ℕ) else 0 : ℕ) : ℝ) ≤
    ((L:ℝ)*μ)^2 * ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k),
      if |Real.sin (2 * Real.pi * (X k : ℝ) / (2:ℝ)^(j+1))| = 0
      then (1:ℕ) else 0 : ℕ) : ℝ) +
      (L * (n:ℝ)^2 + (L:ℝ)^2 * (b + 2*L*L*n)) := by
  apply le_trans _ (add_le_add le_rfl (energy_bound g hg n L b hb hcov))
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun k _ => row_charge (X k) (2*k) L μ (g k) (hblank k)

/- Count exact zeros via the Catalan recurrence. Set A(0) = 0 and
A(k+1) = v₂(C_k)+1. The recurrence gives A(2t) = A(t) and
A(2t+1) = A(t)+1. Summing in pairs gives a closed formula. -/
private theorem cat_step (k : ℕ) :
    (4*k+2)*(Nat.centralBinom k / (k+1)) =
    (k+2)*(Nat.centralBinom (k+1)/(k+2)) := by
  rw [Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (k+1))]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k+1)
  rw [Nat.succ_mul_centralBinom_succ]
  calc
    _ = (4*k+2)*((k+1)*(Nat.centralBinom k/(k+1))) := by ring
    _ = _ := by
      rw [Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom k)]
      ring

private theorem cat_ne_zero (k : ℕ) : catalan k ≠ 0 := by
  intro he
  have h := succ_mul_catalan_eq_centralBinom k
  rw [he, mul_zero] at h
  exact (Nat.centralBinom_pos k).ne h

private theorem cat_div (k : ℕ) : Nat.centralBinom k / (k+1) = catalan k :=
  (Nat.eq_div_of_mul_eq_right (by positivity) (succ_mul_catalan_eq_centralBinom k)).symm

private theorem vstep (k : ℕ) :
    (catalan (k+1)).factorization 2 + (k+2).factorization 2 =
    (catalan k).factorization 2 + 1 := by
  have h : 2 * (2*k+1) * catalan k = (k+2)*catalan (k+1) := by
    simpa only [cat_div, show 2*(2*k+1)=4*k+2 by ring] using cat_step k
  have ha := congrArg (fun x : ℕ => x.factorization 2) h
  have ho : (2*k+1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hh : (2:ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  rw [Nat.factorization_mul (by positivity) (cat_ne_zero k),
    Nat.factorization_mul (by positivity) (cat_ne_zero (k+1)),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.add_apply, ho, hh] at ha
  omega

private theorem A_recur (A : ℕ → ℕ) (h0 : A 0 = 0)
    (hA : ∀ k, A (k+1) = (catalan k).factorization 2 + 1) (k : ℕ) :
    A (k+1) + (k+1).factorization 2 = A k + 1 := by
  cases k with
  | zero => simp [hA, h0]
  | succ k =>
    rw [hA, hA]
    rw [show k+1+1 = k+2 by omega]
    have h := vstep k
    omega

private theorem binary_recur (A : ℕ → ℕ)
    (h : ∀ k : ℕ, A (k+1) + (k+1).factorization 2 = A k + 1) (k : ℕ) :
    A (2*k) = A k ∧ A (2*k+1) = A k + 1 := by
  have odd (t : ℕ) : A (2*t+1) = A (2*t)+1 := by
    have ht := h (2*t)
    rwa [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*t+1), add_zero] at ht
  have even : A (2*k) = A k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ht := h (2*k+1)
      rw [show 2*k+1+1 = 2*(k+1) by ring,
        Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
        Nat.prime_two.factorization_self, odd, ih] at ht
      have hk := h k
      omega
  exact ⟨even, (odd k).trans (by rw [even])⟩

private theorem binary_sum (A : ℕ → ℕ) (h0 : A 0 = 0)
    (h : ∀ t, A (2*t) = A t ∧ A (2*t+1) = A t + 1) (m : ℕ) :
    2*(∑ t ∈ range (2^m), A t) = m*2^m := by
  have split (n : ℕ) : (∑ t ∈ range (2*n), A t) = 2*(∑ t ∈ range n, A t) + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ,
        ih, (h n).1, (h n).2, sum_range_succ]
      ring
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [pow_succ', split, ih]
    ring

-- The shifted range adds A(n)+A(n+1) and removes A(0)+A(1).
private theorem binary_shift (A : ℕ → ℕ) (h0 : A 0 = 0)
    (h : ∀ t, A (2*t) = A t ∧ A (2*t+1) = A t + 1) (m : ℕ) :
    (∑ k ∈ Icc 1 (2^(m+1)), A (k+1)) = (m+1)*2^m + 2 := by
  have h1 : A 1 = 1 := by simpa [h0] using (h 0).2
  have hpow (d : ℕ) : A (2^d) = 1 := by
    induction d with
    | zero => simpa using h1
    | succ d ih => rw [pow_succ', (h _).1, ih]
  let n := 2^(m+1)
  have hn : A (n+1) = 2 := by
    unfold n
    rw [pow_succ', (h _).2, hpow]
  have hi : Icc 1 n = Ico 1 (n+1) := by ext; simp
  change (∑ k ∈ Icc 1 n, A (k+1)) = _
  rw [hi, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have eq := sum_range_add A 2 n
  rw [show 2+n=n+1+1 by omega, sum_range_succ, sum_range_succ, hpow (m+1), hn,
    sum_range_succ _ 1, sum_range_one, h0, h1] at eq
  simp_rw [show ∀ k : ℕ, 1+k+1 = 2+k by intro k; omega]
  have hs := binary_sum A h0 h (m+1)
  have hp : (m+1)*2^(m+1) = 2*((m+1)*2^m) := by rw [pow_succ]; ring
  rw [hp] at hs
  unfold n at eq ⊢
  omega

private theorem zero_row (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ range (2*k), if |Real.sin (2 * Real.pi *
       ((Nat.centralBinom k/(k+1) : ℕ):ℝ) / (2:ℝ)^(j+1))| = 0 then (1:ℕ) else 0) =
       (catalan k).factorization 2 + 1 := by
  let v := (catalan k).factorization 2
  have hz (j : ℕ) :
      |Real.sin (2 * Real.pi * ((Nat.centralBinom k/(k+1) : ℕ):ℝ) / (2:ℝ)^(j+1))| = 0
        ↔ j ≤ v := by
    rw [exact_zero, cat_div]
    exact Nat.prime_two.pow_dvd_iff_le_factorization (cat_ne_zero k)
  have hv : v < 2*k := (zero_cutoff k v ((hz v).mpr le_rfl)).trans_lt
    (Nat.log_lt_self _ (by omega))
  have hf : {j ∈ range (2*k) | j ≤ v} = range (v+1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  simp_rw [hz]
  rw [← sum_filter, hf, sum_const, card_range, smul_eq_mul, mul_one]

/-- Exact number of zero amplitudes at n = 2^(m+1), including j = 0. -/
theorem dyadic_zero_formula (m : ℕ) :
    (∑ k ∈ Icc 1 (2^(m+1)), ∑ j ∈ range (2*k),
      if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k+1) : ℕ) : ℝ) /
         (2 : ℝ) ^ (j+1))| = 0 then (1 : ℕ) else 0) = (m+1)*2^m + 2 := by
  let A : ℕ → ℕ := fun t => match t with
    | 0 => 0
    | k+1 => (catalan k).factorization 2 + 1
  have h := A_recur A rfl (fun _ => rfl)
  exact (sum_congr rfl (fun k hk => zero_row k (mem_Icc.mp hk).1)).trans
    (binary_shift A rfl (binary_recur A h) m)

-- Monotonicity of the count permits interpolation between consecutive powers of two.
private theorem from_dyadic (b : ℕ → ℕ) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ᶠ n : ℕ in Filter.map (fun m : ℕ => (2:ℕ)^m) atTop,
      ((∑ k ∈ Icc 1 n, b k : ℕ) : ℝ) ≤ ε/4 * (n:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, ((∑ k ∈ Icc 1 n, b k : ℕ) : ℝ) ≤ ε*(n:ℝ)^2 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_map.mp h)
  filter_upwards [eventually_ge_atTop (2^M : ℕ)] with n hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2^M) hn).ne'
  let m := Nat.log 2 n + 1
  have hl : n ≤ 2^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hu : 2^m ≤ 2*n := by
    unfold m
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hn0)
  have hm : M ≤ m := (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  have hsub : Icc 1 n ⊆ Icc 1 (2^m) := Icc_subset_Icc le_rfl hl
  calc
    _ ≤ ((∑ k ∈ Icc 1 (2^m), b k : ℕ) : ℝ) := by
      exact_mod_cast sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ε/4 * ((2^m:ℕ):ℝ)^2 := hM m hm
    _ ≤ ε/4 * (2*(n:ℝ))^2 := by
      have hu' : ((2^m:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hu
      gcongr
    _ = _ := by ring

private theorem small_exact_term (m : ℕ) (hm : 4 ≤ m) (ε : ℝ)
    (he : 0 < ε) (he' : 1 ≤ ε*m) :
    (((m+1)*2^m + 2 : ℕ) : ℝ) ≤ ε * ((2^(m+1):ℕ):ℝ)^2 := by
  have big (a : ℕ) (ha : 4 ≤ a) : a^2 ≤ 2^a := by
    induction a, ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ (2 : ℕ) a]; nlinarith
  have h : (m:ℝ)^2 ≤ (2:ℝ)^m := by exact_mod_cast big m hm
  have hge : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hone : (1:ℝ) ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have hm' : (m:ℝ) ≤ ε*(2:ℝ)^m := by
    nlinarith only [mul_le_mul_of_nonneg_right he' (by positivity : (0:ℝ) ≤ m),
      mul_le_mul_of_nonneg_left h he.le]
  push_cast
  rw [pow_succ (2:ℝ) m]
  nlinarith only [hone, mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ (2:ℝ)^m),
    mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ (2:ℝ)^m)]

/-- The exact zero count has density zero on arbitrary prefixes. -/
theorem exact_zero_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k),
         if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k+1) : ℕ) : ℝ) /
         (2 : ℝ) ^ (j+1))| = 0 then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ ε * (n : ℝ)^2 := by
  apply from_dyadic _ ε hε.le
  rw [eventually_map]
  obtain ⟨N, hN⟩ := exists_nat_gt (1/(ε/4))
  filter_upwards [eventually_ge_atTop (N+5)] with m hm
  cases m with
  | zero => omega
  | succ m =>
    rw [dyadic_zero_formula]
    apply small_exact_term m (by omega) (ε/4) (by positivity)
    rw [mul_comm]
    apply (div_le_iff₀ (by positivity)).mp
    exact hN.le.trans (by exact_mod_cast (show N ≤ m by omega))

private theorem mean_control (f : ℕ → ℕ → ℝ) (hf : ∀ k t, 0 ≤ f k t ∧ f k t ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    let μ := (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a)/(n:ℝ)^2
    ∀ k t, |f k t - μ| ≤ 1 := by
  intro μ
  have hμ : 0 ≤ μ := div_nonneg
    (sum_nonneg fun k _ => sum_nonneg fun t _ => (hf k t).1) (sq_nonneg _)
  have hu : μ ≤ 1 := by
    unfold μ
    rw [div_le_iff₀ (by positivity), one_mul, ← odd_grid]
    exact sum_le_sum fun k _ => sum_le_sum fun t _ => (hf k t).2
  intro k t
  rw [abs_le]
  constructor <;> linarith [(hf k t).1, (hf k t).2]

/- On a grid of size N = n², let T and U count changes in the first
and second columns at distance d. If P counts their intersection,
the centered product sums to P − TU/N. This identity includes the
boundary contribution to U. -/
private theorem center_grid (f : ℕ → ℕ → ℕ) (n d : ℕ) (μ : ℝ)
    (hm : (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k a:ℝ)) = μ*(n:ℝ)^2) :
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1),
      ((f k a:ℝ)-μ)*((f k (a+d):ℝ)-μ)) =
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k a:ℝ)*(f k (a+d):ℝ)) -
      μ*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k (a+d):ℝ)) := by
  have hz : (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), ((f k a:ℝ)-μ)) = 0 := by
    simp only [sum_sub_distrib]
    rw [hm]
    have hc : (∑ k ∈ Icc 1 n, ∑ _a ∈ range (2*k-1), μ) = μ*(n:ℝ)^2 := by
      rw [← odd_grid, mul_sum]
      simp only [mul_sum, mul_one]
    rw [hc, sub_self]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [hz, zero_mul, sub_zero]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]

private theorem covariance_arithmetic (N d η T U P μ : ℝ)
    (hn : 0 < N) (hd : 0 < d) (hη : 1 ≤ η*d) (hm : T = μ*N)
    (hc : d*N*P ≤ N^2 + d*T*U) : P-μ*U ≤ η*N := by
  apply le_of_mul_le_mul_left _ (mul_pos hd hn)
  rw [hm] at hc
  nlinarith only [hc, mul_le_mul_of_nonneg_right hη (sq_nonneg N)]

-- For distances through four the product bound follows from P ≤ T,U.
private theorem short_lag_arithmetic (N d P T U : ℕ) (hd : d ≤ 4) (h1 : P ≤ T)
    (h2 : P ≤ U) : d*N*P ≤ N^2 + d*T*U := by
  have hs : 4*N*P ≤ N^2 + 4*P*P := by
    zify
    nlinarith only [sq_nonneg ((N:ℤ)-2*P)]
  have hpu : P*P ≤ T*U := Nat.mul_le_mul h1 h2
  nlinarith only [Nat.mul_le_mul_left d hs, Nat.mul_le_mul_right (N^2) hd,
    Nat.mul_le_mul_left (4*d) hpu]

private theorem include_short_lags (F : Filter ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ k t, f k t ≤ 1)
    (h : ∀ d : ℕ, 5 ≤ d → ∀ᶠ n : ℕ in F,
      d*n^2*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a * f k (a+d)) ≤
        (n^2)^2 + d*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a) *
          (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k (a+d))) :
    ∀ d : ℕ, ∀ᶠ n : ℕ in F,
      d*n^2*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a * f k (a+d)) ≤
        (n^2)^2 + d*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a) *
          (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k (a+d)) := by
  intro d
  by_cases hd : 5 ≤ d
  · exact h d hd
  refine Eventually.of_forall fun n => ?_
  apply short_lag_arithmetic _ _ _ _ _ (by omega)
  · exact sum_le_sum fun k _ => sum_le_sum fun a _ =>
      mul_le_of_le_one_right (Nat.zero_le _) (hf k (a+d))
  · exact sum_le_sum fun k _ => sum_le_sum fun a _ =>
      mul_le_of_le_one_left (Nat.zero_le _) (hf k a)

-- Only finitely many fixed distances are needed after L is chosen.
private theorem fixed_lags (F : Filter ℕ) (hF : F ≤ atTop) (f : ℕ → ℕ → ℕ)
    (h : ∀ d : ℕ, ∀ᶠ n : ℕ in F,
      d*n^2*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a * f k (a+d)) ≤
        (n^2)^2 + d*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a) *
          (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k (a+d)))
    (L : ℕ) (η : ℝ) (hl : 0 < (L:ℝ)) (hη : 0 < η) (hL : 1 ≤ η*(L:ℝ)) :
    let μ := fun n : ℕ =>
      (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k a:ℝ))/(n:ℝ)^2
    ∀ᶠ n : ℕ in F, ∀ d ∈ Icc L (L*L),
      (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1),
        ((f k a : ℝ)-μ n)*((f k (a+d):ℝ)-μ n)) ≤ η*(n:ℝ)^2 := by
  intro μ
  rw [eventually_all_finset]
  intro d hd
  filter_upwards [h d, (eventually_ge_atTop (1:ℕ)).filter_mono hF] with n hdn hn
  have hn' : 0 < n := hn
  have hd' : (L:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have hηd : 1 ≤ η*d := hL.trans (mul_le_mul_of_nonneg_left hd' hη.le)
  have hm : (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k a:ℝ)) = μ n * (n:ℝ)^2 :=
    (div_mul_cancel₀ _ (by positivity : (n:ℝ)^2 ≠ 0)).symm
  rw [center_grid f n d (μ n) hm]
  apply covariance_arithmetic _ _ _ _ _ _ _ (by positivity) (hl.trans_le hd') hηd hm
  exact_mod_cast hdn

private theorem frequency (F : Filter ℕ) (hF : F ≤ atTop) (f : ℕ → ℕ → ℕ) (B : ℕ) (hB : 0 < B)
    (h : ∀ᶠ n : ℕ in F, n^2 ≤ B * (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a)) :
    ∀ᶠ n : ℕ in F, 1/(B:ℝ) ≤
      (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k a:ℝ))/(n:ℝ)^2 := by
  filter_upwards [h, (eventually_ge_atTop (1:ℕ)).filter_mono hF] with n hn hn'
  have hnpos : 0 < n := hn'
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (B:ℝ)]
  exact_mod_cast hn

/- Necessity of a positive density of changes. When the pair agrees,
the phase reduced modulo π is in the first or last quarter. Doubling
then at least doubles the squared sine. Summing in the reverse direction
bounds the total squared sine by twice the number of changes plus two. -/
private theorem small_square (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ Real.pi/4) :
    (Real.sin u)^2 ≤ (1:ℝ)/2 := by
  have h : 0 ≤ Real.cos (2*u) := by
    apply Real.cos_nonneg_of_mem_Icc
    exact Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.cos_two_mul'] at h
  nlinarith [Real.sin_sq_add_cos_sq u]

private theorem inactive_pair (x t : ℕ) (h : ¬ (x / 2^t % 4 = 1 ∨ x / 2^t % 4 = 2)) :
    |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ)^((t+2)+1))|^2 ≤ (1:ℝ)/2 := by
  let q := 2^t
  let r := x % (q*4)
  have hq : 0 < q := by unfold q; positivity
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [abs_sine_residue]
  have he : (2 : ℕ)^(t+2) = q*4 := by rw [pow_add]; rfl
  have he' : (2 : ℝ)^(t+2) = (q : ℝ)*4 := by exact_mod_cast he
  rw [he, he']
  have rangeQ : r / q < 1 ∨ 3 ≤ r / q := by
    dsimp only [r, q]
    rw [Nat.mod_mul_right_div_self]
    omega
  have hu : (r:ℝ) < (q:ℝ)*4 := by
    exact_mod_cast Nat.mod_lt x (by positivity : 0 < q*4)
  rcases rangeQ with lo|hi
  · have hlo : (r:ℝ) < (q:ℝ) := by
      exact_mod_cast (show r < q by simpa using (Nat.div_lt_iff_lt_mul hq).mp lo)
    apply small_square _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlo.le Real.pi_pos.le]
  · have hhi : 3*(q:ℝ) ≤ (r:ℝ) := by exact_mod_cast (Nat.le_div_iff_mul_le hq).mp hi
    rw [← Real.sin_pi_sub]
    apply small_square
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hu.le Real.pi_pos.le
    · rw [sub_le_comm, le_div_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]

private theorem shrink (x t : ℕ) :
    2*|Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ)^((t+2)+1))|^2 ≤
      |Real.sin (2 * Real.pi * (x : ℝ) / (2 : ℝ)^((t+1)+1))|^2 +
      2*(if x / 2^t % 4 = 1 ∨ x / 2^t % 4 = 2 then (1:ℝ) else 0) := by
  let u := 2 * Real.pi * (x : ℝ) / (2 : ℝ)^((t+2)+1)
  have e : 2 * Real.pi * (x : ℝ) / (2 : ℝ)^((t+1)+1) = 2*u := by
    unfold u
    rw [pow_succ _ (t+2)]
    ring
  rw [e, sq_abs, sq_abs]
  split
  · nlinarith [Real.sin_sq_le_one u, sq_nonneg (Real.sin (2*u))]
  · rename_i h
    have hs := inactive_pair x t h
    rw [sq_abs] at hs
    have hc : (1:ℝ)/2 ≤ (Real.cos u)^2 := by linarith [Real.sin_sq_add_cos_sq u]
    rw [Real.sin_two_mul]
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (Real.sin u))]

private theorem telescope (s c : ℕ → ℝ) (hs : ∀ j, 0 ≤ s j)
    (h0 : s 0 = 0) (h1 : s 1 ≤ 1)
    (hstep : ∀ t, 2*s (t+2) ≤ s (t+1) + 2*c t) (m : ℕ) :
    (∑ j ∈ range m, s j) ≤ 2 + 2*(∑ a ∈ range (m-1), c a) := by
  have aux (u : ℕ) :
      (∑ j ∈ range (u+2), s j) + s (u+1) ≤ 2 + 2*(∑ t ∈ range u, c t) := by
    induction u with
    | zero =>
      simp only [zero_add, sum_range_succ, sum_range_zero, h0]
      linarith
    | succ u ih =>
      rw [sum_range_succ _ (u+2), sum_range_succ _ u]
      change (∑ j ∈ range (u+2), s j) + s (u+2) + s (u+2) ≤
        2 + 2*((∑ t ∈ range u, c t) + c u)
      linarith [hstep u]
  apply le_trans _ (aux (m-1))
  apply le_add_of_le_of_nonneg _ (hs _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => hs _)

private theorem row_reverse (x m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (m:ℝ)*δ^2 ≤
     ((∑ j ∈ range m,
        if |Real.sin (2 * Real.pi * (x:ℝ) / (2:ℝ)^(j+1))| < δ
        then (1:ℕ) else 0 : ℕ) : ℝ)*δ^2 +
      (2 + 2*(∑ t ∈ range (m-1),
        if x / 2^t % 4 = 1 ∨ x / 2^t % 4 = 2 then (1:ℝ) else 0)) := by
  let s := fun j : ℕ => |Real.sin (2 * Real.pi * (x:ℝ) / (2:ℝ)^(j+1))|^2
  have h0 : s 0 = 0 := by simp [s, abs_sine_residue, Nat.mod_one]
  have h1 : s 1 ≤ 1 := by unfold s; rw [sq_abs]; exact Real.sin_sq_le_one _
  have hsum := telescope s _ (fun _ => sq_nonneg _) h0 h1 (shrink x) m
  apply le_trans _ (add_le_add le_rfl hsum)
  rw [Nat.cast_sum, sum_mul, ← sum_add_distrib]
  conv_lhs => rw [← card_range m, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  split
  · rw [Nat.cast_one, one_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rename_i h
    rw [Nat.cast_zero, zero_mul, zero_add]
    unfold s
    exact pow_le_pow_left₀ hδ.le (le_of_not_gt h) _

private theorem grid_reverse (X : ℕ → ℕ) (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (n:ℝ)^2*δ^2 ≤
     ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k),
        if |Real.sin (2 * Real.pi * (X k:ℝ) / (2:ℝ)^(j+1))| < δ
        then (1:ℕ) else 0 : ℕ) : ℝ)*δ^2 +
      (2*n + 2*(∑ k ∈ Icc 1 n, ∑ t ∈ range (2*k-1),
        if X k / 2^t % 4 = 1 ∨ X k / 2^t % 4 = 2 then (1:ℝ) else 0)) := by
  have ht : (n:ℝ)^2 ≤ ∑ k ∈ Icc 1 n, ((2*k:ℕ) : ℝ) := by
    rw [← odd_grid]
    refine sum_le_sum fun k hk => ?_
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_le _ _
  have h := sum_le_sum (s := Icc 1 n) fun k _ => row_reverse (X k) (2*k) δ hδ
  rw [← sum_mul, sum_add_distrib, ← sum_mul, sum_add_distrib, ← mul_sum] at h
  rw [Nat.cast_sum]
  apply (mul_le_mul_of_nonneg_right ht (sq_nonneg δ)).trans
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm (n:ℝ) 2] at h
  exact h

private theorem necessary_changes (X : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop,
      ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k),
        if |Real.sin (2 * Real.pi * (X k:ℝ) / (2:ℝ)^(j+1))| < δ
        then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ (1/2 : ℝ) * (n:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop,
      δ^2/8 ≤ (∑ k ∈ Icc 1 n, ∑ t ∈ range (2*k-1),
        if X k / 2^t % 4 = 1 ∨ X k / 2^t % 4 = 2 then (1:ℝ) else 0)/(n:ℝ)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / δ^2)
  filter_upwards [eventually_ge_atTop N, h] with n hn hsmall
  have hbig : 8 / δ^2 < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hpos : 0 < (n:ℝ) := lt_trans (by positivity) hbig
  have hn8 := (div_lt_iff₀ (by positivity)).mp hbig
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [grid_reverse X n δ hδ, mul_le_mul_of_nonneg_right hn8.le hpos.le,
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg δ)]

-- At least one change occurs at the leading bit of each positive row.
private theorem top_change (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ ∑ t ∈ range (2*k-1),
      if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
         (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then (1:ℕ) else 0 := by
  let x := Nat.centralBinom k / (k+1)
  have hx : 0 < x := Nat.div_pos
    (Nat.le_of_dvd (Nat.centralBinom_pos k) (Nat.succ_dvd_centralBinom k)) (by positivity)
  have he : 4^k = 2^(2*k-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), pow_mul]
    rfl
  have hu : x < 2^(2*k-1) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < k+1)).mpr
    apply (Nat.centralBinom_lt_four_pow (by omega : k ≠ 0)).trans_le
    rw [he]
    exact Nat.mul_le_mul_left _ (by omega)
  let t := Nat.log 2 x
  have ht : t ∈ range (2*k-1) := mem_range.mpr (Nat.log_lt_of_lt_pow hx.ne' hu)
  have hq : x / 2^t = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using Nat.pow_log_le_self 2 hx.ne'
    · simpa only [pow_succ, Nat.reduceAdd, mul_comm] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)
  refine le_trans ?_ (single_le_sum (f := fun a =>
    if x / 2^a % 4 = 1 ∨ x / 2^a % 4 = 2 then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) ht)
  rw [hq]
  decide

private theorem linear_changes (n : ℕ) :
    n ≤ ∑ k ∈ Icc 1 n, ∑ t ∈ range (2*k-1),
      if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
         (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then (1:ℕ) else 0 := by
  calc
    _ = ∑ _k ∈ Icc 1 n, (1:ℕ) := by simp [Nat.card_Icc]
    _ ≤ _ := sum_le_sum fun k hk => top_change k (mem_Icc.mp hk).1

private theorem absorb_prefix (T : ℕ → ℕ) (hmin : ∀ n, n ≤ T n)
    (a : ℝ) (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, a ≤ (T n:ℝ)/(n:ℝ)^2) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, n^2 ≤ B*T n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨C, hC⟩ := exists_nat_gt (1/a)
  refine ⟨N+C+1, by omega, fun n => ?_⟩
  by_cases hn : n ≤ N
  · rw [pow_two]
    exact Nat.mul_le_mul (by omega) (hmin n)
  · have hp : 0 < n := by omega
    have hm := (le_div_iff₀ (by positivity)).mp (hN n (by omega))
    have hc := (div_lt_iff₀ ha).mp hC
    have hreal : (n:ℝ)^2 ≤ (C:ℝ) * T n := by
      nlinarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (C:ℝ)),
        mul_le_mul_of_nonneg_right hc.le (sq_nonneg (n:ℝ))]
    exact (show n^2 ≤ C*T n by exact_mod_cast hreal).trans
      (Nat.mul_le_mul_right _ (by omega))

/-- A single small-value estimate at error 1/2 already forces the positive
change-density condition below. This direction needs no decorrelation. -/
theorem change_density_required (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop,
      ((∑ k ∈ Icc 1 n, ∑ j ∈ range (2*k),
        if |Real.sin (2 * Real.pi * ((Nat.centralBinom k / (k+1) : ℕ) : ℝ) /
          (2:ℝ)^(j+1))| < δ then (1 : ℕ) else 0 : ℕ) : ℝ) ≤ (1/2 : ℝ) * (n:ℝ)^2) :
  let f : ℕ → ℕ → ℕ := fun k t =>
    if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
       (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then 1 else 0
  ∃ B : ℕ, 0 < B ∧ ∀ m : ℕ,
    let n := 2^m
    n^2 ≤ B*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a) := by
  let f : ℕ → ℕ → ℕ := fun k t =>
    if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
       (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then 1 else 0
  let T := fun n => ∑ k ∈ Icc 1 n, ∑ t ∈ range (2*k-1), f k t
  have hg : ∀ᶠ n : ℕ in atTop, δ^2/8 ≤ (T n:ℝ)/(n:ℝ)^2 := by
    have hr := necessary_changes (fun k => Nat.centralBinom k/(k+1)) δ hδ h
    filter_upwards [hr] with n hn
    simpa only [T, f, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hn
  obtain ⟨B, hB, hT⟩ := absorb_prefix T linear_changes (δ^2/8) (by positivity) hg
  exact ⟨B, hB, fun m => hT (2^m)⟩

/-- A positive density of adjacent bit changes on dyadic prefixes. There
are n² internal adjacent pairs when rows 1 through n have widths 2k. -/
def H1 : Prop :=
  let f : ℕ → ℕ → ℕ := fun k t =>
    if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
       (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then 1 else 0
  ∃ B : ℕ, 0 < B ∧ ∀ m : ℕ,
    let n := 2^m
    n^2 ≤ B*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a)

/-- At each fixed distance d ≥ 5 the covariance of two changes need only
be at most 1/d for sufficiently large dyadic prefixes. The two marginal
counts use the same starting positions as the joint count. -/
def H2 : Prop :=
  let f : ℕ → ℕ → ℕ := fun k t =>
    if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
       (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then 1 else 0
  ∀ d : ℕ, 5 ≤ d → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    let n := 2^m
    d*n^2*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a * f k (a+d)) ≤
      (n^2)^2 + d*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a) *
        (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k (a+d))

theorem main : H1 → H2 → OMA.R_oeis_a379151_R2.H2 := by
  intro h1 h2 ε₀ he₀
  let ε := ε₀/4
  have he : 0 < ε := by unfold ε; positivity
  let F := Filter.map (fun m : ℕ => (2:ℕ)^m) atTop
  have hF : F ≤ atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  let f : ℕ → ℕ → ℕ := fun k t =>
    if (Nat.centralBinom k / (k+1)) / 2^t % 4 = 1 ∨
       (Nat.centralBinom k / (k+1)) / 2^t % 4 = 2 then 1 else 0
  let μ : ℕ → ℝ := fun n =>
    (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), (f k a:ℝ))/(n:ℝ)^2
  let g := fun n k a => (f k a:ℝ) - μ n
  obtain ⟨B, hB, hcount⟩ := h1
  let ρ := 1/(B:ℝ)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hf (k t : ℕ) : f k t ≤ 1 := by unfold f; split <;> decide
  have hρ : ∀ᶠ n : ℕ in F, ρ ≤ μ n := frequency F hF f B hB
    (eventually_map.mpr (Eventually.of_forall hcount))
  have hpair : ∀ d : ℕ, ∀ᶠ n : ℕ in F,
    d*n^2*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a * f k (a+d)) ≤
      (n^2)^2 + d*(∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k a) *
        (∑ k ∈ Icc 1 n, ∑ a ∈ range (2*k-1), f k (a+d)) := by
    apply include_short_lags F f hf
    intro d hd
    obtain ⟨M, hM⟩ := h2 d hd
    exact eventually_map.mpr (eventually_atTop.2 ⟨M, hM⟩)
  let η := ε*ρ^2/8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (1/η)
  have hl : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have hL' : 1 ≤ η*(L:ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hL.le
  obtain ⟨N, hN⟩ := exists_nat_gt (2*(L:ℝ)*L/η)
  have hc := fixed_lags F hF f hpair L η hl hη hL'
  refine ⟨1 / (2:ℝ)^(L*L), by positivity, ?_⟩
  apply from_dyadic _ ε₀ he₀.le
  filter_upwards [hρ, hc, (exact_zero_density (ε/2) (by positivity)).filter_mono hF,
    (eventually_ge_atTop N).filter_mono hF, (eventually_ge_atTop (1:ℕ)).filter_mono hF]
    with n hm hcov hZ hn hn'
  have hf' (k t : ℕ) : 0 ≤ (f k t:ℝ) ∧ (f k t:ℝ) ≤ 1 :=
    ⟨by positivity, by exact_mod_cast hf k t⟩
  have hg : ∀ k t, |g n k t| ≤ 1 :=
    mean_control (fun k t => (f k t:ℝ)) hf' n hn'
  let X := fun k => Nat.centralBinom k / (k+1)
  have hblank (k t : ℕ) (h : ¬(X k / 2^t % 4 = 1 ∨ X k / 2^t % 4 = 2)) :
      g n k t = -μ n := by
    unfold g f
    rw [if_neg h, Nat.cast_zero, zero_sub]
  have hfin := finite_estimate X (g n) n L (μ n) (η*(n:ℝ)^2) (by positivity) hg hblank hcov
  have hN' : 2*(L:ℝ)*L ≤ η*n := by
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp (hN.le.trans (by exact_mod_cast hn))
  have hη' : 3*η ≤ ε/2*ρ^2 := by unfold η; nlinarith [show 0 ≤ ε*ρ^2 by positivity]
  exact combine_bounds L n ρ (μ n) ε η _ _ hl (by positivity) hr hm he hη' hL' hN' hZ hfin

end OMA.R_oeis_a379151_R2_H2_R2
