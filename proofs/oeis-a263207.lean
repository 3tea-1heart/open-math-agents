import OMAStatements.S_oeis_a263207
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp cut bound for OEIS A263207

Write each cut count as `dᵢ + 1`. Balance means the product of `(dᵢ + 2) / dᵢ`
equals two. The construction of Janecke has partial product `2 - 1 / D k`
after its first `k` coordinates, before adjusting its final coordinate.

If another sorted prefix were the first to exceed that ratio while remaining
below two, a logarithmic tangent inequality, summed with increasing weights,
would bound its denominator product by `D k`. Its integral numerator would
then force a gap of at least `1 / D k` below two. 

Janecke gives the construction at https://oeis.org/A263207. Haddley states
the equivalent piece-count formula in Theorem 3.2 of *Doubling Hypercuboids*.
The prefix bound below compares all choices of the earlier cuts.
-/

namespace OMA.Hyper

open OMA.S_oeis_a263207 Finset Real

noncomputable def logFactor (d : ℕ) : ℝ := log (((d : ℝ) + 2) / d)

lemma tangent_real (d g : ℝ) (hd : 0 < d) (hg : 0 < g) :
    (d + 2) * (log ((d + 2) / d) - log ((g + 2) / g)) ≤
      2 * (log g - log d) := by
  have hd' : 0 < d + 2 := by linarith
  have hg' : 0 < g + 2 := by linarith
  have h₁ := log_le_sub_one_of_pos
    (div_pos (mul_pos hg hd') (mul_pos hd hg'))
  have h₂ := log_le_sub_one_of_pos (div_pos hd' hg')
  have zero_sum :
      d * (g * (d + 2) / (d * (g + 2)) - 1) +
      2 * ((d + 2) / (g + 2) - 1) = 0 := by
    field_simp
    ring
  rw [log_div (mul_pos hg hd').ne' (mul_pos hd hg').ne',
    log_mul hg.ne' hd'.ne', log_mul hd.ne' hg'.ne'] at h₁
  rw [log_div hd'.ne' hg'.ne'] at h₂
  rw [log_div hd'.ne' hd.ne', log_div hg'.ne' hg.ne']
  linarith [mul_le_mul_of_nonneg_left h₁ hd.le]

/-- Nonpositive proper partial sums and a nonnegative total remain nonnegative
when the terms receive increasing, nonnegative weights. -/
lemma weighted_nonneg {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (k : ℕ) (w x : ℕ → R) (hw : ∀ i < k, 0 ≤ w i)
    (hm : ∀ i, i + 1 < k → w i ≤ w (i + 1))
    (hpre : ∀ j < k, (∑ i ∈ range j, x i) ≤ 0)
    (hfull : 0 ≤ ∑ i ∈ range k, x i) :
    0 ≤ ∑ i ∈ range k, w i * x i := by
  have bound (j : ℕ) (hj : j + 1 ≤ k) :
      w j * (∑ i ∈ range (j + 1), x i) ≤
        ∑ i ∈ range (j + 1), w i * x i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, sum_range_succ (f := fun i => w i * x i), mul_add]
      apply add_le_add_left
      exact (mul_le_mul_of_nonpos_right (hm j (by omega)) (hpre _ (by omega))).trans
        (ih (by omega))
  cases k with
  | zero => simp
  | succ k => exact (mul_nonneg (hw k (by omega)) hfull).trans (bound k le_rfl)

def D : ℕ → ℕ
  | 0 => 1
  | k + 1 => D k * (4 * D k - 1)

def g (i : ℕ) : ℕ := 4 * D i - 1

def den (d : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ range k, d i

def num (d : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ range k, (d i + 2)

lemma den_pos' (d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    0 < den d k := prod_pos (fun i hi => hd i (mem_range.mp hi))

lemma num_pos' (d : ℕ → ℕ) (k : ℕ) : 0 < num d k :=
  prod_pos (fun _ _ => Nat.add_pos_right _ (by decide : 0 < 2))

lemma log_den (d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    log (den d k) = ∑ i ∈ range k, log (d i) := by
  simp only [den, Nat.cast_prod]
  exact log_prod fun i hi => by exact_mod_cast (hd i (mem_range.mp hi)).ne'

lemma log_ratio (d : ℕ → ℕ) {k : ℕ} (hd : ∀ i < k, 0 < d i) :
    log (num d k) - log (den d k) =
      ∑ i ∈ range k, logFactor (d i) := by
  rw [log_den d hd]
  simp only [num, Nat.cast_prod, Nat.cast_add, Nat.cast_ofNat]
  rw [log_prod (fun i (_ : i ∈ range k) =>
    (by positivity : ((d i : ℝ) + 2) ≠ 0)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  unfold logFactor
  rw [log_div (by positivity) (by exact_mod_cast (hd i (mem_range.mp hi)).ne')]

lemma log_order (d g : ℕ → ℕ) (k : ℕ)
    (hd : ∀ i < k, 0 < d i) (hg : ∀ i < k, 0 < g i)
    (h : num d k * den g k ≤ num g k * den d k) :
    (∑ i ∈ range k, logFactor (d i)) ≤
      ∑ i ∈ range k, logFactor (g i) := by
  rw [← log_ratio d hd, ← log_ratio g hg]
  have a : (0:ℝ) < den d k := by exact_mod_cast den_pos' _ hd
  have b : (0:ℝ) < den g k := by exact_mod_cast den_pos' _ hg
  have u : (0:ℝ) < num d k := by exact_mod_cast num_pos' d k
  have v : (0:ℝ) < num g k := by exact_mod_cast num_pos' g k
  rw [← log_div u.ne' a.ne',← log_div v.ne' b.ne',log_le_log_iff (div_pos u a) (div_pos v b),
    div_le_div_iff₀ a b]
  exact_mod_cast h

-- At the first crossing, increasing weights bound the product of denominators.
lemma product_comparison (k : ℕ) (d g : ℕ → ℕ)
    (hd : ∀ i < k, 0 < d i) (hg : ∀ i < k, 0 < g i)
    (hs : ∀ i, i+1 < k → d i ≤ d (i+1))
    (hpre : ∀ j < k, num d j * den g j ≤ num g j * den d j)
    (hfull : num g k * den d k ≤ num d k * den g k) :
    den d k ≤ den g k := by
  let x (i : ℕ) := logFactor (d i) - logFactor (g i)
  have hparts (j : ℕ) (hj : j < k) : (∑ i ∈ range j, x i) ≤ 0 := by
    simp only [x, sum_sub_distrib, sub_nonpos]
    exact log_order d g j (fun i hi => hd i (hi.trans hj)) (fun i hi => hg i (hi.trans hj)) (hpre j hj)
  have hall : 0 ≤ ∑ i ∈ range k, x i := by
    simp only [x, sum_sub_distrib, sub_nonneg]
    exact log_order g d k hg hd hfull
  have hw := weighted_nonneg k (fun i => (d i : ℝ) + 2) x (fun i _ => by positivity)
    (fun i hi => by exact_mod_cast Nat.add_le_add_right (hs i hi) 2) hparts hall

  have ht := sum_le_sum (s := range k) (fun i hi =>
    tangent_real (d i) (g i) (by exact_mod_cast hd i (mem_range.mp hi)) (by exact_mod_cast hg i (mem_range.mp hi)))
  unfold x logFactor at hw
  have hsum := hw.trans ht
  rw [← mul_sum, sum_sub_distrib, ← log_den g hg, ← log_den d hd] at hsum
  have hl : log (den d k) ≤ log (den g k) := by linarith
  have h := (log_le_log_iff (by exact_mod_cast den_pos' d hd)
    (by exact_mod_cast den_pos' g hg)).mp hl
  exact_mod_cast h

lemma den_succ (d : ℕ → ℕ) (k : ℕ) : den d (k + 1) = den d k * d k :=
  prod_range_succ _ _

lemma num_succ (d : ℕ → ℕ) (k : ℕ) : num d (k + 1) = num d k * (d k + 2) :=
  prod_range_succ _ _

lemma D_pos (k : ℕ) : 0 < D k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 < D k * (4 * D k - 1)
    exact Nat.mul_pos ih (by omega)

lemma g_pos (k : ℕ) : 0 < g k := by
  have := D_pos k
  unfold g
  omega

lemma den_g (k : ℕ) : den g k = D k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [den_succ, ih]; rfl

lemma num_g (k : ℕ) : num g k = 2 * D k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [num_succ, ih]
    change (2 * D k - 1) * ((4 * D k - 1) + 2) = 2 * (D k * (4 * D k - 1)) - 1
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (D_pos k))
    rw [ha]
    rw [show 2 * (a + 1) - 1 = 2*a + 1 by omega,
        show 4 * (a + 1) - 1 = 4*a + 3 by omega]
    apply Nat.eq_sub_of_add_eq
    simp only [Nat.succ_eq_add_one]
    ring

lemma earlier_below (d : ℕ → ℕ) (k j : ℕ) (hj : j ≤ k)
    (h : num d k < 2 * den d k) : num d j < 2 * den d j := by
  induction k with
  | zero => simpa [Nat.eq_zero_of_le_zero hj] using h
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact h
    · apply ih (by omega)
      rw [num_succ, den_succ, ← Nat.mul_assoc] at h
      by_contra! h'
      have h₁ := Nat.mul_le_mul_right (d k) h'
      have h₂ := Nat.mul_le_mul_left (num d k) (Nat.le_add_right (d k) 2)
      omega

/-- Each proper prefix of a solution lies at or below the greedy prefix ratio. -/
lemma prefix_bound (d : ℕ → ℕ) (k : ℕ)
    (hd : ∀ i < k, 0 < d i) (hs : ∀ i, i + 1 < k → d i ≤ d (i + 1))
    (hbelow : num d k < 2 * den d k) :
    num d k * D k ≤ (2 * D k - 1) * den d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra! hbad
    have hpre (j : ℕ) (hj : j < k) : num d j * den g j ≤ num g j * den d j := by
      rw [den_g, num_g]
      exact ih j hj (fun i hi => hd i (hi.trans hj)) (fun i hi => hs i (hi.trans hj))
        (earlier_below d k j hj.le hbelow)
    have hfull : num g k * den d k ≤ num d k * den g k := by
      rw [num_g, den_g]
      exact hbad.le
    have hden := product_comparison k d g hd (fun i _ => g_pos i) hs hpre hfull
    rw [den_g] at hden
    have hgap := Nat.mul_le_mul_right (D k) (Nat.succ_le_of_lt hbelow)
    have hD : 2 * D k - 1 + 1 = 2 * D k := by have := D_pos k; omega
    have hsplit := congrArg (· * den d k) hD
    simp only [Nat.add_mul, Nat.one_mul] at hsplit
    rw [Nat.succ_mul] at hgap
    nlinarith only [hbad, hden, hgap, hsplit]

lemma cutSeq_eq (k : ℕ) : cutSeq k = 4 * D k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cutSeq, D, ih, Nat.mul_assoc]

lemma cutSeq_ge_four (k : ℕ) : 4 ≤ cutSeq k := by
  rw [cutSeq_eq]
  have := D_pos k
  omega

lemma canonical (k : ℕ) : Balanced (k + 1) (greedyCuts k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := cutSeq_ge_four i
    unfold greedyCuts
    split <;> omega
  · intro i hi
    have h₁ : i ≠ k := by omega
    have h₂ : 2 ≤ cutSeq i - 1 := by have := cutSeq_ge_four i; omega
    have h₃ := Nat.mul_le_mul_left (cutSeq i) h₂
    have h₄ := cutSeq_ge_four i
    rw [greedyCuts, if_neg h₁, greedyCuts]
    simp only [cutSeq]
    split <;> omega
  · have numerator : (∏ i ∈ range k, (greedyCuts k i + 1)) = num g k := by
      apply prod_congr rfl
      intro i hi
      have hik : i ≠ k := Nat.ne_of_lt (mem_range.mp hi)
      simp only [greedyCuts, if_neg hik, cutSeq_eq, g]
      have := D_pos i
      omega
    have denominator : (∏ i ∈ range k, (greedyCuts k i - 1)) = den g k := by
      apply prod_congr rfl
      intro i hi
      have hik : i ≠ k := Nat.ne_of_lt (mem_range.mp hi)
      simp only [greedyCuts, if_neg hik, cutSeq_eq, g]
    rw [prod_range_succ, prod_range_succ, numerator, denominator, num_g, den_g]
    simp only [greedyCuts, ↓reduceIte, cutSeq_eq]
    have hD := D_pos k
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hD)
    rw [ha]
    simp only [Nat.succ_eq_add_one]
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega,
        show 4 * (a + 1) - 1 = 4 * a + 3 by omega,
        show 4 * a + 3 - 1 = 4 * a + 2 by omega]
    ring

lemma upper (k : ℕ) (c : ℕ → ℕ) (h : Balanced (k + 1) c) :
    c k ≤ cutSeq k - 1 := by
  obtain ⟨hc, hmono, hbal⟩ := h
  let d := fun i => c i - 1
  have hd (i) (hi : i < k + 1) : 0 < d i := by
    dsimp [d]
    have := hc i hi
    omega
  have offset (i) (hi : i < k + 1) : d i + 2 = c i + 1 := by
    have := hd i hi
    unfold d at *
    omega
  have balance : num d (k + 1) = 2 * den d (k + 1) := by
    unfold num den
    rw [prod_congr rfl (fun i hi => offset i (mem_range.mp hi))]
    exact hbal
  rw [num_succ, den_succ, ← Nat.mul_assoc] at balance
  have pn := num_pos' d k
  have pd : 0 < den d k := den_pos' d fun i hi => hd i (by omega)
  have below : num d k < 2 * den d k := by
    by_contra! hge
    have hm := Nat.mul_le_mul_right (d k) hge
    nlinarith only [hm, balance, pn]
  have ratio := prefix_bound d k (fun i hi => hd i (by omega))
    (fun i hi => Nat.sub_le_sub_right (hmono i (by omega)) 1) below
  have hD := D_pos k
  have shifted : 2 * D k - 1 + 1 = 2 * D k := by omega
  have mulbound := Nat.mul_le_mul_right (d k + 2) ratio
  have cancel : den d k * (2 * D k * d k) ≤ den d k * ((2 * D k - 1) * (d k + 2)) := by
    nlinarith only [congrArg (· * D k) balance, mulbound]
  have bound := Nat.le_of_mul_le_mul_left cancel pd
  rw [← shifted] at bound
  simp only [Nat.add_sub_cancel] at bound
  have he := offset k (Nat.lt_succ_self k)
  rw [cutSeq_eq]
  nlinarith only [bound, shifted, he, Nat.sub_add_cancel (by omega : 1 ≤ 4 * D k)]

end OMA.Hyper

theorem OMA.solution : type_of% @OMA.S_oeis_a263207.main :=
  fun k => ⟨OMA.Hyper.canonical k, OMA.Hyper.upper k⟩
