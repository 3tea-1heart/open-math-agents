import OMAReductions.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1
import Mathlib

-- Reduction ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.R1.H2.R1 of step ChebyshevBias.rubinstein_sarnak_unconditional_chebyshev_bias.R1.H2
-- Credit: @MonMothma1ABY

/-
A second moment criterion for the centered prime-power race modulo four.

The argument uses the oscillatory viewpoint of Rubinstein and Sarnak,
Chebyshev’s bias (1994), and Akbary, Ng and Shahabi, Limiting distributions
of the classical error terms of prime number theory (2014). The parity and
single-frequency conditions are inspired by L. Devin, Chebyshev’s bias for
analytic L-functions, arXiv 1706.06394, Section 5. The parent reduction by
@Cameron-Lyons supplies the harmonic estimates and logarithmic density
conversion. Mathlib supplies the twisted von Mangoldt series for L′/L.

All three inputs below are open here. H1 asks only for an upper estimate
on a scalar second moment. The proof recovers the correlations by taking
residues from the right, keeping the order of each zero. H2 controls sign
reversal, while H3 allows one frequency to rotate. No hypothesis about
arbitrary phase changes or simplicity of the zeros is needed.
-/

open Filter Finset
open scoped Topology Classical

namespace OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1_H2_R1

/-- Scalar upper bound for the logarithmic second moment of the twisted
von Mangoldt sum, allowing arbitrarily small slack. -/
def H1 : Prop :=
  let Y := fun n : ℕ => -(∑ k ∈ Icc 2 n,
    (ZMod.χ₄ (k : ZMod 4) : ℝ) * ArithmeticFunction.vonMangoldt k) / Real.sqrt n
  let L := DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
  let m := fun u : ℝ => analyticOrderNatAt L (1/2 + (u:ℂ) * Complex.I)
  let Z := fun u : ℝ => 0 < u ∧ 0 < m u
  let c := fun u : ℝ => 2 * (m u : ℝ) / Real.sqrt (1/4 + u^2)
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℝ, (∀ u ∈ s, Z u) ∧ ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * (Y n)^2) / Real.log N ≤
      (∑ u ∈ s, (c u)^2/2) + ε

/-- Every zero sum of signed positive ordinates has even length. -/
def H2 : Prop :=
  let L := DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
  let m := fun u : ℝ => analyticOrderNatAt L (1/2 + (u:ℂ) * Complex.I)
  let Z := fun u : ℝ => 0 < u ∧ 0 < m u
  ∀ l : List ℝ, (∀ r ∈ l, Z |r|) → l.sum = 0 → Even l.length

/-- One positive ordinate has zero net coefficient in all integer relations. -/
def H3 : Prop :=
  let L := DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
  let m := fun u : ℝ => analyticOrderNatAt L (1/2 + (u:ℂ) * Complex.I)
  let Z := fun u : ℝ => 0 < u ∧ 0 < m u
  ∃ γ : ℝ, Z γ ∧ ∀ l : List ℝ, (∀ r ∈ l, Z |r|) → l.sum = 0 →
    l.count γ = l.count (-γ)

/- Reindex prime powers, then control the extra logarithmic weight by a telescoping potential. -/
lemma primes_to_mangoldt (n : ℕ) :
    (∑ j ∈ range (Nat.log 2 n),
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
        (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) =
    ∑ k ∈ Icc 2 n, (ZMod.χ₄ (k : ZMod 4) : ℝ) *
      ArithmeticFunction.vonMangoldt k / Real.log k := by
  rw [← sum_filter_of_ne (p:=IsPrimePow) (s:=Icc 2 n)
      (f:=fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℝ) *
        ArithmeticFunction.vonMangoldt k / Real.log k) (by
      intro k _ hk
      by_contra h
      simp [ArithmeticFunction.vonMangoldt_apply,h] at hk)]
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun a _ => a.2^(a.1+1)) ?_ ?_ ?_ ?_
  · rintro ⟨j,p⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_primesLE] at h
    have hp := h.2.1.2
    have le : p ≤ p^(j+1) := Nat.le_self_pow (by omega) _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le.trans le,h.2.2⟩,
      (isPrimePow_nat_iff _).mpr ⟨p,j+1,hp,by omega,rfl⟩⟩
  · rintro ⟨j,p⟩ h ⟨k,q⟩ h' e
    simp only [mem_sigma,mem_filter,Nat.mem_primesLE] at h h'
    obtain ⟨rfl,rfl⟩ := h.2.1.2.pow_inj h'.2.1.2 e
    rfl
  · intro k hk
    obtain ⟨h,pp⟩ := mem_filter.mp hk
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff k).mp pp
    cases j with
    | zero => omega
    | succ j =>
      have hn := (mem_Icc.mp h).2
      have hx : 2 ^ (j+1) ≤ n := (Nat.pow_le_pow_left hp.two_le (j+1)).trans hn
      have le : p ≤ p^(j+1) := Nat.le_self_pow (by omega) _
      refine ⟨⟨j,p⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.le_log_of_pow_le (by decide) hx),
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le.trans hn,hp⟩,hn⟩⟩,rfl⟩
  · rintro ⟨j,p⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_primesLE] at h
    have hp := h.2.1.2
    have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    simp only [Nat.cast_pow, map_pow, Int.cast_pow, ArithmeticFunction.vonMangoldt_apply_pow
      (Nat.succ_ne_zero _), ArithmeticFunction.vonMangoldt_apply_prime hp,Real.log_pow]
    field_simp

lemma sin_step (x d : ℝ) :
    |Real.sin (x+d) - Real.sin x - d*Real.cos x| ≤ |d| * |d| := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t => Real.sin (x + t*d))
    (fun t => d*Real.cos (x + t*d)) zero_lt_one (by fun_prop) (by
      intro t _
      simpa [mul_comm] using (((hasDerivAt_id' t).mul_const d).const_add x).sin)
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one] at he
  rw [← he, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans ?_) (abs_nonneg _)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le

lemma log_increment {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ x⁻¹ ∧
    x⁻¹ - (Real.log (x+1) - Real.log x) ≤ 1/x^2 := by
  have hp : 0 < (x+1)/x := by positivity
  rw [← Real.log_div (by positivity) hx.ne']
  refine ⟨Real.log_nonneg ((one_le_div hx).mpr (by linarith)),?_,?_⟩
  · refine (Real.log_le_sub_one_of_pos hp).trans ?_
    field_simp
    linarith
  · refine (sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hp) _).trans ?_
    field_simp
    nlinarith

lemma partial_sum {w A : ℕ → ℝ} (hA : ∀ n, A n = ∑ k ∈ Icc 2 n, w k)
    (b : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Icc 2 n, w k * b k) =
      A n * b n + ∑ k ∈ Ico 2 n, A k * (b k - b (k+1)) := by
  induction n with
  | zero => simp [hA]
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have sk : Icc 2 (n+1) = insert (n+1) (Icc 2 n) := by
        ext i
        simp only [mem_insert,mem_Icc]
        omega
      have step : A (n+1) = w (n+1) + A n := by
        rw [hA,hA,sk,sum_insert (by simp)]
      rw [sk,sum_insert (by simp),ih,step,sum_Ico_succ_top hn]
      ring
    · interval_cases n <;> norm_num [hA]

lemma log_weight {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ (Real.log x)⁻¹ - (Real.log (x+1))⁻¹ ∧
    ((Real.log x)⁻¹ - (Real.log (x+1))⁻¹) * (2*Real.log x + 8) ≤
      (2+8/Real.log 2) / (x*Real.log x) := by
  have xp : 0 < x := by linarith
  have l : 0 < Real.log x := Real.log_pos (by linarith)
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx
  have u := log_increment xp
  have hl : Real.log x ≤ Real.log (x+1) := sub_nonneg.mp u.1
  have lh := lt_of_lt_of_le l hl
  refine ⟨sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le l hl),?_⟩
  have h : (Real.log x)⁻¹ - (Real.log (x+1))⁻¹ ≤ x⁻¹ / (Real.log x * Real.log x) := by
    rw [show (Real.log x)⁻¹ - (Real.log (x+1))⁻¹ =
      (Real.log (x+1) - Real.log x) / (Real.log x * Real.log (x+1)) by field_simp]
    exact (div_le_div_of_nonneg_right u.2.1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hl l.le))
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  have h' := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) p l2
  calc
    _ = (2+8/Real.log x) / (x*Real.log x) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma sqrt_decrement {x : ℝ} (hx : 0 < x) :
    1 / ((x+1)*Real.sqrt (x+1)) ≤
      2 * ((Real.sqrt x)⁻¹ - (Real.sqrt (x+1))⁻¹) := by
  let u := Real.sqrt x
  let v := Real.sqrt (x+1)
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  have hvu : u ≤ v := Real.sqrt_le_sqrt (by linarith)
  have su : u^2 = x := Real.sq_sqrt hx.le
  have sv : v^2 = x+1 := Real.sq_sqrt (by positivity)
  have diff : v-u = (v+u)⁻¹ := by
    rw [← one_div, eq_div_iff (by positivity : v+u ≠ 0)]
    nlinarith
  have e : u⁻¹ - v⁻¹ = 1 / ((v+u)*u*v) := by
    rw [show u⁻¹ - v⁻¹ = (v-u)/(u*v) by field_simp, diff]
    field_simp
  change 1 / ((x+1)*v) ≤ 2 * (u⁻¹-v⁻¹)
  rw [e]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hvu hu.le, mul_le_mul_of_nonneg_left hvu hv.le]

lemma potential_step {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x+1) / ((x+1)*Real.sqrt (x+1)) ≤
    (2*Real.log x+8)/Real.sqrt x - (2*Real.log (x+1)+8)/Real.sqrt (x+1) := by
  have xp : 0 < x := by linarith
  have l : 0 < Real.log x := Real.log_pos (by linarith)
  have b : (1+2*(x+1)) * (Real.log (x+1)-Real.log x) ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left (log_increment xp).2.1 (by positivity)).trans ?_
    field_simp
    linarith
  have c := mul_le_mul_of_nonneg_left (sqrt_decrement xp) (show 0 ≤ Real.log x + 4 by positivity)
  calc
    _ ≤ (Real.log x + 4)*(1/((x+1)*Real.sqrt (x+1))) -
        2*(Real.log (x+1)-Real.log x)/Real.sqrt (x+1) := by
      field_simp
      linarith
    _ ≤ _ := by
      refine (sub_le_sub c le_rfl).trans ?_
      exact le_of_eq (by ring)

lemma potential_tail {k N : ℕ} (hk : 2 ≤ k) (hle : k ≤ N) :
    (∑ n ∈ Icc (k+1) N, Real.log n / ((n:ℝ)*Real.sqrt n)) ≤
      (2*Real.log k+8)/Real.sqrt k := by
  let P := fun n : ℕ => (2*Real.log n+8)/Real.sqrt n
  have h : (∑ n ∈ Icc (k+1) N, Real.log n / ((n:ℝ)*Real.sqrt n)) ≤ P k - P N := by
    induction N, hle using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have e : Icc (k+1) (n+1) = insert (n+1) (Icc (k+1) n) := by
        ext i
        simp only [mem_insert,mem_Icc]
        omega
      have step : Real.log (n+1 : ℕ) / (((n+1:ℕ):ℝ) * Real.sqrt (n+1:ℕ)) ≤
          P n - P (n+1) := by
        simpa [P] using potential_step (show (2:ℝ) ≤ n by exact_mod_cast hk.trans hn)
      rw [e, sum_insert (by simp)]
      linarith
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  exact h.trans (sub_le_self _ (by unfold P; positivity))

lemma triangle_swap (a b : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, a n * ∑ k ∈ Ico 2 n, b k) =
      ∑ k ∈ Icc 2 N, b k * ∑ n ∈ Icc (k+1) N, a n := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 2 N, if k < n then a n * b k else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_filter,mul_sum]
      have e : (Icc 2 N).filter (fun k => k < n) = Ico 2 n := by
        ext k
        simp only [mem_filter,mem_Icc,mem_Ico] at hn ⊢
        omega
      rw [e]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter,← sum_mul,mul_comm]
      have e : (Icc 1 N).filter (fun n => k < n) = Icc (k+1) N := by
        ext i
        simp only [mem_filter,mem_Icc] at hk ⊢
        omega
      rw [e]

lemma point_error {w A X Y : ℕ → ℝ} (hA : ∀ n, A n = ∑ k ∈ Icc 2 n, w k)
    (hX : ∀ n, X n = -(Real.log n / Real.sqrt n) * ∑ k ∈ Icc 2 n, w k / Real.log k)
    (hY : ∀ n, Y n = -A n / Real.sqrt n) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * |X n - Y n| ≤
      Real.log n / ((n : ℝ)*Real.sqrt n) * ∑ k ∈ Ico 2 n, |A k| *
        ((Real.log k)⁻¹ - (Real.log (k+1 : ℕ))⁻¹) := by
  by_cases hn' : n=1
  · simp [hn',hX,hY,hA]
  have hn2 : 2 ≤ n := by omega
  have l : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let b : ℕ → ℝ := fun k => (Real.log k)⁻¹
  have e : X n - Y n = -(Real.log n / Real.sqrt n) *
      ∑ k ∈ Ico 2 n, A k * (b k - b (k+1)) := by
    rw [hX,hY]
    have hs : (∑ k ∈ Icc 2 n, w k / Real.log k) = ∑ k ∈ Icc 2 n, w k * b k := by
      simp only [b, div_eq_mul_inv]
    rw [hs,partial_sum hA b n,mul_add]
    have eq : -(Real.log n / Real.sqrt n) * (A n * b n) = -A n / Real.sqrt n := by
      unfold b
      field_simp
    rw [eq]
    ring
  rw [e,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < Real.log n / Real.sqrt n),← mul_assoc,
    show (n:ℝ)⁻¹ * (Real.log n / Real.sqrt n) = Real.log n / ((n:ℝ)*Real.sqrt n) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
  have hp : 0 ≤ b k - b (k+1) := by simpa [b] using (log_weight hk').1
  rw [abs_mul,abs_of_nonneg hp]

lemma abel_bound {w A X Y : ℕ → ℝ} (hA : ∀ n, A n = ∑ k ∈ Icc 2 n, w k)
    (hX : ∀ n, X n = -(Real.log n / Real.sqrt n) * ∑ k ∈ Icc 2 n, w k / Real.log k)
    (hY : ∀ n, Y n = -A n / Real.sqrt n) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * |X n - Y n|) ≤
      (2+8/Real.log 2) * ∑ k ∈ Icc 2 N, (k : ℝ)⁻¹ * |Y k| / Real.log k := by
  refine (sum_le_sum fun n hn => point_error hA hX hY (mem_Icc.mp hn).1).trans ?_
  rw [triangle_swap, mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h,hN⟩ := mem_Icc.mp hk
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast h
  have hp : 0 < (k:ℝ) := by linarith
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hp
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hd : 0 ≤ (Real.log k)⁻¹ - (Real.log (k+1:ℕ))⁻¹ := by simpa using (log_weight h2).1
  refine (mul_le_mul_of_nonneg_left (potential_tail h hN)
    (mul_nonneg (abs_nonneg (A k)) hd)).trans ?_
  rw [hY,abs_div,abs_neg,abs_of_pos hs,Nat.cast_add,Nat.cast_one]
  have hw := mul_le_mul_of_nonneg_left (log_weight h2).2
    (show 0 ≤ |A k| / Real.sqrt k by positivity)
  convert hw using 1 <;> ring

lemma head_tail (Y : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ E : ℝ, ∀ N : ℕ, (∑ k ∈ Icc 2 N, (k : ℝ)⁻¹ * |Y k| / Real.log k) ≤
      E + δ * ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ * |Y k| := by
  have top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := eventually_atTop.mp (top.eventually (eventually_ge_atTop (1/δ)))
  let v := fun k : ℕ => (k : ℝ)⁻¹ * |Y k|
  let s := fun k : ℕ => v k / Real.log k
  have pos (k : ℕ) : 0 ≤ v k := by unfold v; positivity
  have hn (k : ℕ) (hk : 2 ≤ k) : 0 ≤ s k :=
    div_nonneg (pos k) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
  refine ⟨∑ k ∈ Icc 2 K, s k,fun N => ?_⟩
  change (∑ k ∈ Icc 2 N, s k) ≤ _ + δ * ∑ k ∈ Icc 1 N, v k
  rw [← sum_filter_add_sum_filter_not (Icc 2 N) (fun k => k ≤ K), mul_sum]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun k hk =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,(mem_filter.mp hk).2⟩)
      (fun k hk _ => hn k (mem_Icc.mp hk).1)
  · calc
      _ ≤ ∑ k ∈ (Icc 2 N).filter (fun k => ¬ k ≤ K), δ * v k := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨h,h'⟩ := mem_filter.mp hk
        have h2 := (mem_Icc.mp h).1
        have hp := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
        have ht := (div_le_iff₀ hd).mp (hK k (by omega))
        unfold s
        rw [div_le_iff₀ hp]
        nlinarith [mul_le_mul_of_nonneg_right ht (pos k)]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => by
        have e := mem_Icc.mp (mem_filter.mp hk).1
        exact mem_Icc.mpr ⟨by omega,e.2⟩) (fun k _ _ => mul_nonneg hd.le (pos k))

/- A cosine takes each value at most twice in a period. Compactness makes the separation of
any three distinct translates uniform. This will control ties at every threshold. -/
lemma rotated_ne {a b : ℝ} (h : Real.cos a ≠ Real.cos b)
    (t : ℝ) (eq : Real.cos (t+a) = Real.cos (t+b)) :
    Real.sin (t+a) = -Real.sin (t+b) := by
  have hs := Real.sin_sq_add_cos_sq (t+a)
  rw [eq] at hs
  have same : Real.sin (t+a)^2 = Real.sin (t+b)^2 := by
    linarith [Real.sin_sq_add_cos_sq (t+b)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with hn|hn
  · exfalso
    apply h
    have hh : Real.cos (t+a-t) = Real.cos (t+b-t) := by
      rw [Real.cos_sub,Real.cos_sub,eq,hn]
    simpa using hh
  · exact hn

lemma triple_spread {a b c : ℝ}
    (hab : Real.cos a ≠ Real.cos b) (hac : Real.cos a ≠ Real.cos c)
    (hbc : Real.cos b ≠ Real.cos c) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, η ≤
      |Real.cos (t+a) - Real.cos (t+b)| + |Real.cos (t+a) - Real.cos (t+c)| := by
  let F := fun t : ℝ =>
    |Real.cos (t+a) - Real.cos (t+b)| + |Real.cos (t+a) - Real.cos (t+c)|
  have hf : ∀ t, 0 < F t := by
    intro t
    by_cases h : Real.cos (t+a) = Real.cos (t+b)
    · have h' : Real.cos (t+a) ≠ Real.cos (t+c) := by
        intro h'
        have e : Real.sin (t+b) = Real.sin (t+c) := by
          linarith [rotated_ne hab t h,rotated_ne hac t h']
        have hh : Real.cos (t+b-t) = Real.cos (t+c-t) := by
          rw [Real.cos_sub,Real.cos_sub,← h,h',e]
        apply hbc
        simpa using hh
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (sub_ne_zero.mpr h'))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h)) (abs_nonneg _)
  obtain ⟨x,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr Real.two_pi_pos.le) (f:=F) (by unfold F; fun_prop)
  refine ⟨F x,hf x,fun t => ?_⟩
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos t 0
  rw [zero_add,zsmul_eq_mul] at hk
  have h := hmin (Set.Ico_subset_Icc_self hk)
  change F x ≤ F (t - k*(2*Real.pi)) at h
  unfold F at h
  simpa only [sub_add_eq_add_sub,Real.cos_sub_int_mul_two_pi] using h

lemma phase_grid (m : ℕ) :
    ∃ p : Fin m → ℝ, ∃ d : ℝ, 0 < d ∧ ∀ t y : ℝ,
      Finset.card {i : Fin m | |Real.cos (t+p i) - y| ≤ d} ≤ 2 := by
  let p := fun i : Fin m => (i.val : ℝ) / (m : ℝ)
  have hp (i : Fin m) : p i ∈ Set.Icc 0 Real.pi := by
    have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    have hm : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hi
    refine ⟨by unfold p; positivity, ?_⟩
    exact ((div_lt_one hm).mpr hi).le.trans (by linarith [Real.pi_gt_three])
  have inj (i j : Fin m) (h : i ≠ j) : Real.cos (p i) ≠ Real.cos (p j) := by
    intro he
    apply h
    have h0 : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
    have ht := Real.strictAntiOn_cos.injOn (hp i) (hp j) he
    unfold p at ht
    exact Fin.ext (by exact_mod_cast (div_left_inj' h0.ne').mp ht)
  have h : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      ∀ t, 4*d < |Real.cos (t+p i) - Real.cos (t+p j)| +
        |Real.cos (t+p i) - Real.cos (t+p k)| := by
    simp only [eventually_all]
    intro i j k hij hik hjk
    obtain ⟨η,hη,he⟩ := triple_spread (inj i j hij) (inj i k hik) (inj j k hjk)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < η/4 by positivity))]
      with d hd
    change d < η/4 at hd
    exact fun t => lt_of_lt_of_le (by linarith) (he t)
  have pos : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, he⟩ := (pos.and h).exists
  refine ⟨p,d,hd,fun t y => ?_⟩
  by_contra! big
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp big
  simp only [mem_filter, mem_univ, true_and] at hi hj hk
  have close (j : Fin m) (hj : |Real.cos (t+p j) - y| ≤ d) :
      |Real.cos (t+p i) - Real.cos (t+p j)| ≤ d+d := by
    refine (abs_sub_le _ y _).trans (add_le_add hi ?_)
    rwa [abs_sub_comm]
  linarith [close j hj, close k hk, he i j k hij hik hjk t]

lemma smooth_tests {d : ℝ} (hd : 0 < d) :
    ∃ R T : ℝ → ℝ → ℝ, (∀ t, Continuous (R t)) ∧ (∀ t, Continuous (T t)) ∧
      (∀ t x, R t x + R (-t) (-x) = 1) ∧
      (∀ t x, T t x ≤ 1) ∧ (∀ t x, 3*d < |x-t| → T t x = 0) ∧
      ∀ t u x y, |u-t| ≤ d →
        |(if u < x then (1:ℝ) else 0) - R t y| ≤ T t y + d⁻¹ * |x-y| := by
  let R := fun t x : ℝ => max 0 (min 1 ((x-t)/(2*d) + 1/2))
  let T := fun t x : ℝ => max 0 (min 1 (3 - |x-t|/d))
  refine ⟨R,T,fun t => by unfold R; fun_prop,fun t => by unfold T; fun_prop,?_,?_,?_,?_⟩
  · intro t x
    have hh : (-x - -t)/(2*d) + 1/2 = 1 - ((x-t)/(2*d) + 1/2) := by ring
    unfold R
    rw [hh]
    generalize (x-t)/(2*d) + 1/2 = z
    rcases le_total z 0 with h|h
    · rw [min_eq_right (by linarith : z ≤ 1),max_eq_left h,
        min_eq_left (by linarith : 1 ≤ 1-z)]
      norm_num
    rcases le_total 1 z with h'|h'
    · rw [min_eq_left h',min_eq_right (by linarith : 1-z ≤ 1),
        max_eq_left (by linarith : 1-z ≤ 0)]
      norm_num
    rw [min_eq_right h',max_eq_right h,min_eq_right (by linarith : 1-z ≤ 1),
        max_eq_right (by linarith : 0 ≤ 1-z)]
    ring
  · exact fun t x => max_le zero_le_one (min_le_left _ _)
  · intro t x h
    have l := (lt_div_iff₀ hd).mpr h
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · intro t u x y hu
    have hr : 0 ≤ R t y ∧ R t y ≤ 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    have ht : 0 ≤ T t y := le_max_left _ _
    have small : |(if u < x then (1:ℝ) else 0) - R t y| ≤ 1 := by
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hn : 0 ≤ d⁻¹ * |x-y| := by positivity
    by_cases h : d ≤ |x-y|
    · have h1 : 1 ≤ d⁻¹ * |x-y| := by rwa [← div_eq_inv_mul,one_le_div hd]
      linarith
    by_cases hy : |y-t| ≤ 2*d
    · have h1 : 1 ≤ T t y := by
        apply le_max_of_le_right
        exact le_min le_rfl (by linarith [(div_le_iff₀ hd).mpr hy])
      linarith
    have hxy := abs_lt.mp (lt_of_not_ge h)
    have ht' := abs_le.mp hu
    have he : (if u < x then (1:ℝ) else 0) = R t y := by
      rw [not_le,lt_abs] at hy
      unfold R
      rcases hy with h|h
      · have hb : (1:ℝ) ≤ (y-t)/(2*d)+1/2 := by
          have : (1:ℝ) ≤ (y-t)/(2*d) := (one_le_div (by positivity)).mpr (by linarith)
          linarith
        rw [if_pos (by linarith : u < x),min_eq_left hb,max_eq_right zero_le_one]
      · have hb : (y-t)/(2*d)+1/2 ≤ (0:ℝ) := by
          have : (y-t)/(2*d) ≤ (-1:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
          linarith
        rw [if_neg (by linarith : ¬ u < x),max_eq_left ((min_le_right _ _).trans hb)]
    rw [he,sub_self,abs_zero]
    exact add_nonneg ht hn

lemma rotated_strip {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ p : Fin m → ℝ, ∃ d : ℝ, 0 < d ∧
      ∀ T : ℝ → ℝ → ℝ, (∀ t x, T t x ≤ 1) → (∀ t x, 3*d < |x-t| → T t x = 0) →
      ∀ t z b A : ℝ, a ≤ A → (∑ i, T t (b + A * Real.cos (z + p i))) ≤ 2 := by
  obtain ⟨p,η,hη,hp⟩ := phase_grid m
  refine ⟨p, a*η/3, by positivity,?_⟩
  intro T ht hs t z b A hA
  have pa := ha.trans_le hA
  let S := univ.filter (fun i => |Real.cos (z+p i) - (t-b)/A| ≤ η)
  have zero : ∀ i ∈ (univ : Finset (Fin m)), i ∉ S → T t (b + A * Real.cos (z+p i)) = 0 := by
    intro i hi hi'
    have h : η < |Real.cos (z+p i) - (t-b)/A| := by
      simpa [S] using hi'
    apply hs
    rw [show b + A * Real.cos (z+p i) - t = A * (Real.cos (z+p i) - (t-b)/A) by
      field_simp; ring, abs_mul, abs_of_pos pa]
    have eq : 3*(a*η/3) = a*η := by ring
    rw [eq]
    exact (mul_le_mul_of_nonneg_right hA hη.le).trans_lt (mul_lt_mul_of_pos_left h pa)
  rw [← sum_subset (subset_univ S) zero]
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun _ _ => ht _ _)).trans ?_
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast hp z ((t-b)/A)

lemma sign_identity (l : List ℝ) (t : ℝ) :
    Real.cos (t + (l.map (fun x => if 0 < x then Real.pi else -Real.pi)).sum) =
      (-1:ℝ)^l.length * Real.cos t := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, pow_succ]
    rw [add_comm (if (0:ℝ) < x then Real.pi else -Real.pi), ← add_assoc]
    split
    · rw [Real.cos_add_pi,ih]
      ring
    · rw [← sub_eq_add_neg,Real.cos_sub,Real.cos_pi,Real.sin_pi,ih]
      ring

lemma phase_sum (l : List ℝ) {γ : ℝ} (hg : γ ≠ 0) (δ : ℝ) :
    (l.map (fun x => if x=γ then δ else if x= -γ then -δ else 0)).sum =
      ((l.count γ : ℝ) - (l.count (-γ) : ℝ))*δ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases hx : x = γ
    · subst x
      have hne : γ ≠ -γ := by intro h; apply hg; linarith
      simp [hne]; ring
    by_cases hx' : x = -γ
    · subst x
      simp [hx]; ring
    simp [hx,hx']

lemma shifted_term {γ : ℝ} {s : Finset ℝ} (hγ : γ ∈ s)
    (hs : ∀ u ∈ s, 0 < u) (b c : ℝ → ℝ) (n : ℕ) (δ : ℝ) :
    (∑ u ∈ s, c u * Real.cos (u * Real.log n +
      (b u + if u=γ then δ else if u= -γ then -δ else 0))) =
    (∑ u ∈ s.erase γ, c u * Real.cos (u * Real.log n + b u)) +
      c γ * Real.cos ((γ * Real.log n + b γ) + δ) := by
  rw [← sum_erase_add _ _ hγ]
  simp only [if_true,add_assoc]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hne,h⟩ := mem_erase.mp hu
  have hn : u ≠ -γ := by linarith [hs u h,hs γ hγ]
  simp [hne,hn]

/- Telescope sine increments to bound harmonic sums of each nonconstant wave. -/
lemma wave_error {x : ℝ} (hx : 0 < x) (w a : ℝ) :
    |w * (x⁻¹ * Real.cos (w * Real.log x + a)) -
      (Real.sin (w * Real.log (x+1) + a) - Real.sin (w * Real.log x + a))| ≤
      (|w| + |w| * |w|) * (1/x^2) := by
  let u := Real.log (x+1) - Real.log x
  let v := w * Real.log x + a
  obtain ⟨hu, hb, hc⟩ := log_increment hx
  have hw : |w*u| ≤ |w| * x⁻¹ := by
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg w)
  have e : w * Real.log (x+1) + a = v + w*u := by unfold v u; ring
  rw [e, add_mul (|w|)]
  change |w * (x⁻¹ * Real.cos v) - (Real.sin (v + w*u) - Real.sin v)| ≤ _
  have h₁ : |w * (x⁻¹ * Real.cos v) - w*u*Real.cos v| ≤ |w| * (1/x^2) := by
    rw [← mul_assoc, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hb)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one v)).trans
      (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  refine (abs_sub_le _ (w*u*Real.cos v) _).trans (add_le_add h₁ ?_)
  rw [abs_sub_comm]
  refine (sin_step v (w*u)).trans
    ((mul_self_le_mul_self (abs_nonneg _) hw).trans ?_)
  exact le_of_eq (by ring)

lemma wave_bound (w a : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    |w * (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * Real.cos (w * Real.log n + a))| ≤
      (|w| + |w| * |w|) * (∑' n : ℕ, (1:ℝ) / (n : ℝ)^2) + 2 := by
  let g : ℕ → ℝ := fun n => Real.sin (w * Real.log n + a)
  let C := |w| + |w| * |w|
  have est : ∀ n ∈ Icc 1 N,
      |w * ((n : ℝ)⁻¹ * Real.cos (w * Real.log n + a)) -
        (g (n+1) - g n)| ≤ C * (1 / (n : ℝ)^2) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
    simpa [g,C] using wave_error hn' w a
  have hg : |g (N+1) - g 1| ≤ 2 := by
    exact (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans
      (by norm_num))
  have tri (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  refine (tri _ (g (N+1) - g 1)).trans ?_
  refine add_le_add ?_ hg
  rw [← sum_Icc_sub hN g, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum est).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))) (by positivity)

/- Compare ordinary means to finite sums with weights r n^(-1-r). Keep all truncations in the
upper bounds so each can be paired with a sufficiently long lower estimate. -/
lemma by_parts_one {K : Type*} [CommRing K] {w A : ℕ → K}
    (hA : ∀ n, A n = ∑ k ∈ Icc 1 n, w k) (b : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, w k * b k) =
      A n * b n + ∑ k ∈ Ico 1 n, A k * (b k - b (k+1)) := by
  induction n, hn using Nat.le_induction with
  | base => simp [hA]
  | succ n hn ih =>
    have sk : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    have step : A (n+1) = w (n+1) + A n := by
      rw [hA,hA,sk,sum_insert (by simp)]
    rw [sk,sum_insert (by simp),ih,step,sum_Ico_succ_top hn]
    ring

lemma damp_step {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    r * ((x+1)⁻¹ * Real.exp (-r * Real.log (x+1))) ≤
      Real.exp (-r * Real.log x) - Real.exp (-r * Real.log (x+1)) := by
  have h : (x+1)⁻¹ ≤ Real.log (x+1) - Real.log x := by
    rw [← Real.log_div (by positivity) hx.ne']
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    linarith
  have e : Real.exp (-r * Real.log x) =
      Real.exp (r*(Real.log (x+1)-Real.log x)) * Real.exp (-r * Real.log (x+1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, ← mul_assoc, ← sub_one_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h hr.le).trans ?_
  linarith [Real.add_one_le_exp (r * (Real.log (x+1)-Real.log x))]

lemma damp_mass {r : ℝ} (hr : 0 < r) (N : ℕ) :
    r * (∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ * Real.exp (-r * Real.log n)) ≤ 1+r := by
  by_cases hn : 1 ≤ N
  · suffices r * (∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ * Real.exp (-r * Real.log n)) ≤
        1+r-Real.exp (-r*Real.log N) from this.trans (sub_le_self _ (Real.exp_pos _).le)
    induction N, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have sk : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
        ext i
        simp only [mem_insert,mem_Icc]
        omega
      rw [sk,sum_insert (by simp),mul_add,Nat.cast_add,Nat.cast_one]
      linarith [damp_step hr (show (0:ℝ) < n by exact_mod_cast hn)]
  · have : N = 0 := by omega
    simp [this]
    positivity

lemma damp_prefix {f : ℕ → ℝ} {E r : ℝ} (hr : 0 < r)
    (h : ∀ n, (∑ k ∈ Icc 1 n, f k) ≤ E) (N : ℕ) :
    (∑ k ∈ Icc 1 N, f k * Real.exp (-r * Real.log k)) ≤ E := by
  by_cases hn : 1 ≤ N
  · let b := fun k : ℕ => Real.exp (-r * Real.log k)
    let A := fun n : ℕ => ∑ k ∈ Icc 1 n, f k
    have mono (k : ℕ) (hk : 1 ≤ k) : b (k+1) ≤ b k := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (by linarith)
      exact Real.log_le_log (by exact_mod_cast hk) (by push_cast; linarith)
    rw [by_parts_one (A:=A) (w:=f) (fun _ => rfl) b hn]
    calc
      _ ≤ E*b N + ∑ k ∈ Ico 1 N, E*(b k - b (k+1)) :=
        add_le_add (mul_le_mul_of_nonneg_right (h N) (Real.exp_pos _).le)
          (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h k)
            (sub_nonneg.mpr (mono k (mem_Ico.mp hk).1)))
      _ = E := by
        have eq : ∑ k ∈ Ico 1 N, (b k - b (k+1)) = b 1 - b N := by
          rw [← neg_sub (b N), ← sum_Ico_sub b hn, ← sum_neg_distrib]
          simp only [neg_sub]
        rw [← mul_sum,eq,show b 1 = 1 by simp [b]]
        ring
  · have he := h 0
    have : N = 0 := by omega
    simpa [this] using he

lemma damp_upper {f : ℕ → ℝ} {C E : ℝ} (hc : 0 ≤ C)
    (hh : ∀ n : ℕ, (∑ k ∈ Icc 1 n, ((k:ℝ)⁻¹ * f k - C*(k:ℝ)⁻¹)) ≤ E)
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    r * (∑ k ∈ Icc 1 N, ((k:ℝ)⁻¹ * Real.exp (-r*Real.log k)) * f k) ≤
      r*E + C*(1+r) := by
  let d := fun k : ℕ => Real.exp (-r*Real.log k)
  have h := damp_prefix (f:=fun k => (k:ℝ)⁻¹ * f k - C*(k:ℝ)⁻¹) hr hh N
  calc
    _ = r*(∑ k ∈ Icc 1 N, ((k:ℝ)⁻¹ * f k - C*(k:ℝ)⁻¹) * d k) +
        C*(r*∑ k ∈ Icc 1 N, (k:ℝ)⁻¹ * d k) := by
      rw [mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      unfold d
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h hr.le)
      (mul_le_mul_of_nonneg_left (damp_mass hr N) hc)

lemma all_prefix {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hlog : ∀ n : ℕ, Real.log ((n:ℝ)+1) ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹)
    (h : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ * f k) / Real.log n ≤ C) :
    ∃ E : ℝ, ∀ n : ℕ, (∑ k ∈ Icc 1 n, ((k:ℝ)⁻¹ * f k - C * (k:ℝ)⁻¹)) ≤ E := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 2))
  let v := fun k : ℕ => (k:ℝ)⁻¹ * f k - C * (k:ℝ)⁻¹
  refine ⟨∑ k ∈ Icc 1 K, |v k|,fun n => ?_⟩
  rcases le_total n K with hn|hn
  · exact (sum_le_sum (s:=Icc 1 n) (fun k _ => le_abs_self (v k))).trans
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hn) (fun _ _ _ => abs_nonneg _))
  obtain ⟨h₁,h₂⟩ := hK n hn
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have cmp : Real.log (n:ℝ) ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ :=
    (Real.log_le_log (by linarith) (le_add_of_nonneg_right zero_le_one)).trans (hlog n)
  rw [sum_sub_distrib, ← mul_sum]
  exact (sub_nonpos.mpr (((div_le_iff₀ (Real.log_pos hp)).mp h₁).trans
    (mul_le_mul_of_nonneg_left cmp hc))).trans (sum_nonneg fun _ _ => abs_nonneg _)

lemma damp_eventual {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hlog : ∀ n : ℕ, Real.log ((n:ℝ)+1) ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹)
    (h : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ * f k) / Real.log n ≤ C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ N : ℕ,
      r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) * f n) ≤ C + ε := by
  obtain ⟨E,hu⟩ := all_prefix hc hlog h
  have e : Tendsto (fun r : ℝ => r*E + C*(1+r)) (𝓝[>] 0) (𝓝 C) := by
    have h' : Continuous (fun r : ℝ => r*E + C*(1+r)) := by fun_prop
    simpa using h'.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have pos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [pos,e.eventually (ge_mem_nhds (lt_add_of_pos_right C he))] with r hr hE
  exact fun N => (damp_upper hc hu hr N).trans hE

lemma positive_part_sum {K : Type*} [AddCommMonoid K] {f : ℕ → K}
    (hz : f 0 = 0) (N : ℕ) : ∑ n ∈ Icc 1 N, f n = ∑ n ∈ range (N+1), f n := by
  apply sum_subset
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hn).2)
  · intro n hn hn'
    simp only [mem_range,mem_Icc] at hn hn'
    have : n = 0 := by omega
    exact this.symm ▸ hz

lemma damp_summable {Y : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hlog : ∀ n : ℕ, Real.log ((n:ℝ)+1) ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹)
    (h : ∀ᶠ n : ℕ in atTop, (∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ * |Y k|) / Real.log n ≤ C)
    {r : ℝ} (hr : 0 < r) :
    Summable (fun k : ℕ => (k:ℝ)⁻¹ * Real.exp (-r*Real.log k) * |Y k|) := by
  obtain ⟨E,hu⟩ := all_prefix (f:=fun k => |Y k|) hc hlog h
  refine summable_of_sum_le (c:=(r*E+C*(1+r))/r) (fun _ => by dsimp; positivity) ?_
  intro s
  let N := s.sup id
  have sub : s ⊆ range (N+1) :=
    fun k hk => mem_range.mpr (Nat.lt_succ_iff.mpr (le_sup (f:=id) hk))
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  rw [← positive_part_sum (by simp),le_div_iff₀ hr,mul_comm]
  exact damp_upper (f:=fun k => |Y k|) hc hu hr N

lemma complex_prefix_limit {f : ℕ → ℂ} (h : Summable f) (hz : f 0 = 0) :
    Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, f k) atTop (𝓝 (∑' k, f k)) := by
  simp_rw [positive_part_sum hz]
  exact h.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/- For the discrete Mellin transform, subtract z/n from 1 − (n/(n+1))^z. The quadratic error
gives a correction analytic across the critical line. -/
lemma scaled_exp_bound {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1 - z‖ ≤ 3 * ‖z‖^2 := by
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith [sq_nonneg ‖z‖])
  have he : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz
  refine (norm_sub_le _ _).trans ?_
  have ht := norm_sub_le (Complex.exp z) 1
  rw [norm_one] at ht
  nlinarith [sq_nonneg (‖z‖ - 1)]

lemma kernel_error {z : ℂ} (hz : 0 ≤ z.re) {R : ℝ} (hb : ‖z‖ ≤ R)
    {x : ℝ} (hx : 0 < x) :
    ‖1 - Complex.exp (-z * ↑(Real.log (x+1) - Real.log x)) - z/(x:ℂ)‖ ≤
      (3*R^2+R) / x^2 := by
  let d := Real.log (x+1) - Real.log x
  obtain ⟨h₁,h₂,h₃⟩ := log_increment hx
  have hr := (norm_nonneg z).trans hb
  have re : (-z * (d:ℂ)).re ≤ 0 := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) h₁
  have nb : ‖-z * (d:ℂ)‖ ≤ R*x⁻¹ := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₁]
    exact mul_le_mul hb h₂ h₁ hr
  have second : ‖z * ↑(x⁻¹-d)‖ ≤ R*(1/x^2) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₂)]
    exact mul_le_mul hb h₃ (sub_nonneg.mpr h₂) hr
  have e : (1 : ℂ) - Complex.exp (-z * (d:ℂ)) - z/(x:ℂ) =
      -(Complex.exp (-z * (d:ℂ)) - 1 - (-z * (d:ℂ))) - z * ↑(x⁻¹-d) := by
    push_cast
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have hq := (scaled_exp_bound re).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nb 2) (by norm_num))
  exact (add_le_add hq second).trans (le_of_eq (by ring))

lemma right_half_series {a : ℝ} (F : ℕ → ℂ → ℂ)
    (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ r R : ℝ, 0 < r → 0 < R → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n (z : ℂ), a+r < z.re → ‖z‖ < R → ‖F n z‖ ≤ u n) :
    ∀ z : ℂ, a < z.re → (Summable (fun n => F n z)) ∧
      AnalyticAt ℂ (fun w => ∑' n, F n w) z := by
  intro z hz
  let r := (z.re-a)/2
  let R := ‖z‖+1
  have hp : 0 < r := by unfold r; linarith
  obtain ⟨u,hu,he⟩ := hb r R hp (by unfold R; positivity)
  let U := {w : ℂ | a+r < w.re} ∩ {w : ℂ | ‖w‖ < R}
  have ho : IsOpen U := (Complex.isOpen_re_gt _).inter (isOpen_lt continuous_norm continuous_const)
  have h : z ∈ U := ⟨by change a+r < z.re; unfold r; linarith,
    by change ‖z‖ < R; unfold R; linarith⟩
  have hF := Complex.differentiableOn_tsum_of_summable_norm (F:=F) hu
    (fun n => (hd n).differentiableOn) ho (fun n w hw => he n w hw.1 hw.2)
  exact ⟨Summable.of_norm_bounded hu (fun n => he n z h.1 h.2),
    hF.analyticOnNhd ho z h⟩

lemma main_transform {Y : ℕ → ℝ}
    (hs : ∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|))
    {F : ℕ → ℂ → ℂ} (hf : ∀ n z, F n z = (n:ℂ)⁻¹ *
      Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (Y n:ℂ)) :
    ∀ z : ℂ, 1/2 < z.re → (Summable (fun n => F n z)) ∧
      AnalyticAt ℂ (fun w => ∑' n, F n w) z := by
  apply right_half_series
  · intro n
    rw [funext (hf n)]
    fun_prop
  intro r R hr _
  refine ⟨_,hs r hr,?_⟩
  intro n z h _
  rw [hf,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_exp,
    Complex.norm_real,Real.norm_eq_abs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.neg_re,Complex.sub_re]
  have hl : 0 ≤ Real.log (n:ℝ) := by
    by_cases hn : n=0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ hl
  norm_num
  linarith

lemma correction_transform {Y : ℕ → ℝ}
    (hs : ∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|))
    {T : ℕ → ℂ → ℂ} (ht : ∀ n z, T n z = (Y n:ℂ) *
      Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (1 -
        Complex.exp (-z * ↑(Real.log (n+1 : ℕ) - Real.log n)) - z/(n:ℂ))) :
    ∀ z : ℂ, 0 < z.re → (Summable (fun n => T n z)) ∧
      AnalyticAt ℂ (fun w => ∑' n, T n w) z := by
  apply right_half_series
  · intro n
    rw [funext (ht n)]
    fun_prop
  intro r R hr hr'
  refine ⟨_,(hs (1/2) (by norm_num)).mul_left (3*R^2+R),?_⟩
  intro n z h hR
  have h0 : 0 ≤ z.re := by linarith
  by_cases hn : n = 0
  · simp [hn,ht]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  rw [ht,norm_mul, norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,
    Complex.sub_re,Nat.cast_add,Nat.cast_one]
  have ke := kernel_error h0 hR.le hn'
  rw [Complex.ofReal_natCast] at ke
  have le : Real.exp (-(z.re - (1/2 : ℂ).re) * Real.log n) ≤
      Real.exp (-(1/2 : ℝ) * Real.log n) * n := by
    conv_rhs => rhs; rw [← Real.exp_log hn']
    rw [← Real.exp_add,Real.exp_le_exp]
    norm_num
    nlinarith
  refine (mul_le_mul (mul_le_mul_of_nonneg_left le (abs_nonneg _)) ke
    (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma by_parts_end {w A b : ℕ → ℂ}
    (hA : ∀ n, A n = ∑ k ∈ Icc 1 n, w k) {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Icc 1 N, w k * b k) = A N * b (N+1) +
      ∑ k ∈ Icc 1 N, A k * (b k - b (k+1)) := by
  rw [by_parts_one hA b hN]
  have e : Icc 1 N = Ico 1 (N+1) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [e,sum_Ico_succ_top hN]
  ring

lemma twisted_prefix (χ : DirichletCharacter ℂ 4) {w : ℕ → ℝ}
    (hw : ∀ n : ℕ, (w n:ℂ) = χ n * (ArithmeticFunction.vonMangoldt n:ℂ))
    {z : ℂ} (hz : 1 < z.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (w n:ℂ) *
      Complex.exp (-z * (Real.log n:ℂ))) atTop
      (𝓝 (-(deriv (DirichletCharacter.LFunction χ) z /
        DirichletCharacter.LFunction χ z))) := by
  let f : ℕ → ℂ := (fun n : ℕ => χ n) * fun n => (ArithmeticFunction.vonMangoldt n:ℂ)
  have h : Summable (LSeries.term f z) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz
  have eq : DirichletCharacter.LFunction χ =ᶠ[𝓝 z] LSeries (fun n : ℕ => χ n) :=
    eventually_of_mem ((Complex.isOpen_re_gt 1).mem_nhds hz)
      (fun _ hx => DirichletCharacter.LFunction_eq_LSeries χ hx)
  have H : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, LSeries.term f z k) atTop
      (𝓝 (LSeries f z)) := complex_prefix_limit h (by simp [LSeries.term])
  rw [eq.deriv_eq, eq.eq_of_nhds, ← neg_div, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz]
  refine H.congr fun N => sum_congr rfl (fun n hn => ?_)
  have h0 : n ≠ 0 := (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
  rw [LSeries.term_of_ne_zero h0,hw,Complex.ofReal_log (by positivity),
    Complex.ofReal_natCast,Complex.cpow_def_of_ne_zero (by exact_mod_cast h0),
    neg_mul,mul_comm z, Complex.exp_neg,div_eq_mul_inv]
  rfl

lemma weighted_exponential {Y A : ℕ → ℝ}
    (hy : ∀ n, Y n = -A n / Real.sqrt n) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (Y n:ℂ) * Complex.exp (-(z-1/2) * (Real.log n:ℂ)) =
      -(A n:ℂ) * Complex.exp (-z * (Real.log n:ℂ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have e : Complex.exp ((Real.log n:ℂ) / 2) = (Real.sqrt n:ℂ) := by
    rw [show (Real.log n:ℂ) / 2 = ↑(Real.log n / 2 : ℝ) by push_cast; rfl,
      ← Real.log_sqrt hp.le, ← Complex.ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr hp)]
  rw [hy,show -(z-1/2) * (Real.log n:ℂ) =
    -z*(Real.log n:ℂ) + (Real.log n:ℂ)/2 by ring, Complex.exp_add,e]
  push_cast
  have hc : (Real.sqrt n:ℂ) ≠ 0 := by exact_mod_cast hs
  field_simp

lemma endpoint_zero {Y A : ℕ → ℝ}
    (hy : ∀ n, Y n = -A n / Real.sqrt n)
    (hs : ∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|))
    {z : ℂ} (hz : 2 < z.re) :
    Tendsto (fun n : ℕ => (A n:ℂ) * Complex.exp (-z * (Real.log (n+1:ℕ):ℂ)))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (hs (1/2) (by norm_num)).tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have he : Real.log n ≤ Real.log (n+1:ℕ) := Real.log_le_log hp (by push_cast; linarith)
  have e : ‖(A n:ℂ) * Complex.exp (-z * (Real.log (n+1:ℕ):ℂ))‖ ≤
      ‖-(A n:ℂ) * Complex.exp (-z * (Real.log n:ℂ))‖ := by
    simp only [norm_mul,norm_neg,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left he (by linarith))) (norm_nonneg _)
  refine e.trans ?_
  rw [← weighted_exponential hy hn z,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,
    Complex.sub_re,mul_comm |Y n|]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [show (n:ℝ)⁻¹ = Real.exp (-Real.log n) by rw [Real.exp_neg,Real.exp_log hp],
    ← Real.exp_add,Real.exp_le_exp]
  norm_num
  nlinarith

lemma transform_finite {Y A w : ℕ → ℝ}
    (ha : ∀ n, A n = ∑ k ∈ Icc 1 n, w k)
    (hy : ∀ n, Y n = -A n / Real.sqrt n)
    {F T : ℕ → ℂ → ℂ} (hf : ∀ n z, F n z = (n:ℂ)⁻¹ *
      Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (Y n:ℂ))
    (ht : ∀ n z, T n z = (Y n:ℂ) * Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (1 -
      Complex.exp (-z * ↑(Real.log (n+1 : ℕ) - Real.log n)) - z/(n:ℂ)))
    {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    (∑ n ∈ Icc 1 N, (w n:ℂ) * Complex.exp (-z * (Real.log n:ℂ))) =
      (A N:ℂ) * Complex.exp (-z * (Real.log (N+1:ℕ):ℂ)) -
        (z * (∑ n ∈ Icc 1 N, F n z) + ∑ n ∈ Icc 1 N, T n z) := by
  have ah (n : ℕ) : (A n:ℂ) = ∑ k ∈ Icc 1 n, (w k:ℂ) := by rw [ha,Complex.ofReal_sum]
  rw [by_parts_end (b:=fun k => Complex.exp (-z * (Real.log k:ℂ))) ah hN,
    sub_eq_add_neg,mul_sum,← sum_add_distrib,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  have h := weighted_exponential hy (mem_Icc.mp hn).1 z
  have e : Complex.exp (-z * (Real.log (n+1:ℕ):ℂ)) = Complex.exp (-z * (Real.log n:ℂ)) *
      Complex.exp (-z * ↑(Real.log (n+1 : ℕ) - Real.log n)) := by
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [hf,ht,e]
  linear_combination (1 - Complex.exp (-z * ↑(Real.log (n+1 : ℕ) - Real.log n))) * h

/- Continue the product identity. Multiplication by L avoids assuming that L is nonzero on the
open half plane. -/
lemma transform_continuation (χ : DirichletCharacter ℂ 4) (hne : χ ≠ 1)
    {Y A w : ℕ → ℝ} (ha : ∀ n, A n = ∑ k ∈ Icc 1 n, w k)
    (hy : ∀ n, Y n = -A n / Real.sqrt n)
    (hw : ∀ n : ℕ, (w n:ℂ) = χ n * (ArithmeticFunction.vonMangoldt n:ℂ))
    (hs : ∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|))
    {F T : ℕ → ℂ → ℂ} (hf : ∀ n z, F n z = (n:ℂ)⁻¹ *
      Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (Y n:ℂ))
    (ht : ∀ n z, T n z = (Y n:ℂ) * Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (1 -
      Complex.exp (-z * ↑(Real.log (n+1 : ℕ) - Real.log n)) - z/(n:ℂ))) :
    ∀ z : ℂ, 1/2 < z.re → (z * (∑' n, F n z) + ∑' n, T n z) *
      DirichletCharacter.LFunction χ z = deriv (DirichletCharacter.LFunction χ) z := by
  let L := DirichletCharacter.LFunction χ
  have dl : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hne
  let H := fun z : ℂ => (z * (∑' n, F n z) + ∑' n, T n z) * L z
  let U := {z : ℂ | 1/2 < z.re}
  have an : AnalyticOnNhd ℂ H U := by
    intro z hz
    change 1/2 < z.re at hz
    exact (((analyticAt_id).mul (main_transform hs hf z hz).2).add
      (correction_transform hs ht z (by linarith)).2).mul (dl.analyticAt z)
  have an' : AnalyticOnNhd ℂ (deriv L) U := fun z _ => dl.deriv.analyticAt z
  have co : IsPreconnected U :=
    (convex_halfSpace_gt (Complex.reLm.isLinear) (1/2)).isPreconnected
  have eq : H =ᶠ[𝓝 (3:ℂ)] deriv L := by
    filter_upwards [(Complex.isOpen_re_gt 2).mem_nhds (by
      show (2:ℝ) < (3:ℂ).re
      norm_num)] with z hz
    change 2 < z.re at hz
    have f0 : F 0 z = 0 := by simp [hf]
    have t0 : T 0 z = 0 := by simp [ht]
    have h0 := complex_prefix_limit (main_transform hs hf z (by linarith)).1 f0
    have h1 := complex_prefix_limit (correction_transform hs ht z (by linarith)).1 t0
    have h2 := (endpoint_zero hy hs hz).sub ((h0.const_mul z).add h1)
    have h3 := twisted_prefix χ hw (show 1 < z.re by linarith)
    have he := tendsto_nhds_unique (h3.congr' ((eventually_ge_atTop 1).mono
      fun N hn => transform_finite ha hy hf ht hn z)) h2
    rw [zero_sub,neg_inj] at he
    have nz := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl hne) (show (1:ℝ) ≤ z.re by linarith)
    exact (div_eq_iff nz).mp he |>.symm
  exact fun z hz => an.eqOn_of_preconnected_of_eventuallyEq an' co
    (show (3:ℂ) ∈ U by change (1:ℝ)/2 < (3:ℂ).re; norm_num) eq hz

/- Factor L locally and extract the order from the right-hand limit. The correction has zero
contribution after multiplication by r. -/
lemma pole_limit {L H : ℂ → ℂ} {ρ : ℂ} (hl : AnalyticAt ℂ L ρ)
    (hm : 0 < analyticOrderNatAt L ρ)
    (he : ∀ z : ℂ, ρ.re < z.re → H z * L z = deriv L z) :
    Tendsto (fun r : ℝ => (r:ℂ) * H (ρ+r)) (𝓝[>] 0)
      (𝓝 (↑(analyticOrderNatAt L ρ) : ℂ)) := by
  have hfin : analyticOrderAt L ρ ≠ ⊤ := by
    intro h
    simp [analyticOrderNatAt,h] at hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨g,hg,hg0,hfact⟩ := (hl.analyticOrderNatAt_eq_iff hfin).mp hk
  have hf : L =ᶠ[𝓝 ρ] (fun z : ℂ => (z-ρ)^(k+1)*g z) := by simpa [EventuallyEq] using hfact
  have tr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have tp : Tendsto (fun r : ℝ => ρ + (r:ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    simpa using tr.const_add ρ
  have limit : Tendsto (fun r : ℝ => ((k+1:ℕ):ℂ) + (r:ℂ) * deriv g (ρ+r) / g (ρ+r))
      (𝓝[>] 0) (𝓝 ((k+1:ℕ):ℂ)) := by
    simpa [Function.comp_def] using
      ((tr.mul (hg.deriv.continuousAt.tendsto.comp tp)).div
        (hg.continuousAt.tendsto.comp tp) hg0).const_add ((k+1:ℕ):ℂ)
  rw [hk]
  refine limit.congr' ?_
  have pos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [pos,tp.eventually hf,tp.eventually hf.deriv,
    tp.eventually hg.eventually_analyticAt,(hg.continuousAt.tendsto.comp tp).eventually_ne hg0]
    with r hr hf1 hf2 ha hn
  let z := ρ+(r:ℂ)
  change g z ≠ 0 at hn
  have hd : HasDerivAt (fun w : ℂ => (w-ρ)^(k+1)*g w)
      ((((k+1:ℕ):ℂ) * (z-ρ)^k)*g z + (z-ρ)^(k+1)*deriv g z) z := by
    simpa [Pi.pow_def,Pi.mul_def] using
      ((((hasDerivAt_id' z).sub_const ρ).pow (k+1)).mul ha.differentiableAt.hasDerivAt)
  have h := he z (by simp [z,hr])
  change L z = (z-ρ)^(k+1)*g z at hf1
  change deriv L z = deriv (fun w : ℂ => (w-ρ)^(k+1)*g w) z at hf2
  have e : z-ρ = (r:ℂ) := by unfold z; ring
  rw [hf1,hf2,hd.deriv,e,pow_succ] at h
  have rn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h0 : (r:ℂ)^k ≠ 0 := pow_ne_zero _ rn
  change ((k+1:ℕ):ℂ) + (r:ℂ) * deriv g z / g z = r * H z
  field_simp
  apply mul_left_cancel₀ h0
  linear_combination -h

lemma main_residue {L V W : ℂ → ℂ} {ρ : ℂ} (hρ : ρ.re = 1/2)
    (hl : AnalyticAt ℂ L ρ) (hm : 0 < analyticOrderNatAt L ρ)
    (hw : ContinuousAt W ρ)
    (he : ∀ z : ℂ, 1/2 < z.re → (z * V z + W z) * L z = deriv L z) :
    Tendsto (fun r : ℝ => (r:ℂ) * V (ρ+r)) (𝓝[>] 0)
      (𝓝 ((analyticOrderNatAt L ρ : ℂ) / ρ)) := by
  have hp := pole_limit (H:=fun z => z*V z + W z) hl hm (fun z hz => he z (by rwa [← hρ]))
  have tr : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt (x:=0) (s:=Set.Ioi 0) |>.tendsto
  have tp : Tendsto (fun r : ℝ => ρ + (r:ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
    simpa using tr.const_add ρ
  have nz : ρ ≠ 0 := by intro h; rw [h,Complex.zero_re] at hρ; norm_num at hρ
  have H := (hp.sub (tr.mul (hw.tendsto.comp tp))).div tp nz
  rw [zero_mul,sub_zero] at H
  refine H.congr' ?_
  filter_upwards [tp.eventually_ne nz] with r hr
  change ρ + (r:ℂ) ≠ 0 at hr
  simp only [Pi.div_apply,Function.comp_apply]
  rw [div_eq_iff hr]
  ring

lemma rotate_order {ρ : ℂ} (hn : ρ ≠ 0) (m : ℕ) :
    (Complex.exp (↑ρ.arg * Complex.I) * ((m:ℂ) / ρ)).re = (m:ℝ) / ‖ρ‖ := by
  have hnorm : (‖ρ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have e : Complex.exp (↑ρ.arg * Complex.I) = ρ / ↑‖ρ‖ := by
    rw [eq_div_iff hnorm,mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I ρ
  rw [e,show ρ / ↑‖ρ‖ * ((m:ℂ) / ρ) = ↑((m:ℝ)/‖ρ‖) by push_cast; field_simp,
    Complex.ofReal_re]

lemma rotated_re {ρ : ℂ} {u : ℝ} (hr : ρ.re = 1/2) (hi : ρ.im = u)
    (r y x : ℝ) :
    (Complex.exp (↑ρ.arg * Complex.I) *
      (↑y * Complex.exp (-(ρ+(r:ℂ)-1/2) * (x:ℂ)))).re =
      y * (Real.exp (-r*x) * Real.cos (u*x + -ρ.arg)) := by
  rw [mul_left_comm,Complex.re_ofReal_mul, ← Complex.exp_add,Complex.exp_re]
  have a : (↑ρ.arg * Complex.I + -(ρ+(r:ℂ)-1/2) * (x:ℂ)).re = -r*x := by
    norm_num [Complex.mul_re,hr]
  have b : (↑ρ.arg * Complex.I + -(ρ+(r:ℂ)-1/2) * (x:ℂ)).im = -(u*x + -ρ.arg) := by
    norm_num [Complex.mul_im,hi]
  rw [a,b,Real.cos_neg]

lemma projected_prefix {Y : ℕ → ℝ} {ρ : ℂ} {u : ℝ}
    (hr : ρ.re = 1/2) (hi : ρ.im = u)
    {F : ℕ → ℂ → ℂ} (hf : ∀ n z, F n z = (n:ℂ)⁻¹ *
      Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (Y n:ℂ))
    (r c : ℝ) (N : ℕ) :
    c * (Complex.exp (↑ρ.arg * Complex.I) * ((r:ℂ) *
      (∑ n ∈ Icc 1 N, F n (ρ+r)))).re =
      r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) *
        (Y n * (c * Real.cos (u*Real.log n + -ρ.arg)))) := by
  rw [mul_left_comm,Complex.re_ofReal_mul, mul_sum,Complex.re_sum,
    mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have e : F n (ρ+r) = ↑((n:ℝ)⁻¹ * Y n) *
      Complex.exp (-(ρ+(r:ℂ)-1/2) * (Real.log n:ℂ)) := by
    rw [hf]
    push_cast
    ring
  rw [e,rotated_re hr hi]
  ring

lemma damped_projection {Y : ℕ → ℝ} {ρ : ℂ} {u : ℝ}
    (hr : ρ.re = 1/2) (hi : ρ.im = u)
    {F : ℕ → ℂ → ℂ} (hf : ∀ n z, F n z = (n:ℂ)⁻¹ *
      Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (Y n:ℂ))
    (hs : ∀ z : ℂ, 1/2 < z.re → Summable (fun n => F n z))
    {m : ℕ} (lim : Tendsto (fun r : ℝ => (r:ℂ) * ∑' n, F n (ρ+r))
      (𝓝[>] 0) (𝓝 ((m:ℂ) / ρ)))
    {c : ℝ} (hc : c = 2 * (m:ℝ) / ‖ρ‖)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, c^2/2 - δ ≤
      r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) *
        (Y n * (c * Real.cos (u*Real.log n + -ρ.arg)))) := by
  let G := fun z : ℂ => c * (Complex.exp (↑ρ.arg * Complex.I) * z).re
  have cont : Continuous G := by unfold G; fun_prop
  have h0 : ρ ≠ 0 := by intro h; rw [h] at hr; norm_num at hr
  have g0 : G ((m:ℂ)/ρ) = c^2/2 := by
    unfold G
    rw [rotate_order h0,hc]
    ring
  have pos : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have H := cont.continuousAt.tendsto.comp lim
  rw [g0] at H
  filter_upwards [pos,H.eventually (lt_mem_nhds (show c^2/2-δ < c^2/2 by linarith))] with r hp hl
  have hz : 1/2 < (ρ + (r:ℂ)).re := by simp [hr,hp]
  have hN := complex_prefix_limit (hs _ hz) (by simp [hf])
  have t := cont.continuousAt.tendsto.comp (hN.const_mul (r:ℂ))
  have hh : c^2/2-δ < G ((r:ℂ) * ∑' n, F n (ρ+r)) := hl
  filter_upwards [t.eventually (le_mem_nhds hh)] with N h
  rw [← projected_prefix hr hi hf r c N]
  exact h

lemma pole_projection (χ : DirichletCharacter ℂ 4) (hne : χ ≠ 1)
    {Y A w : ℕ → ℝ} (ha : ∀ n, A n = ∑ k ∈ Icc 1 n, w k)
    (hy : ∀ n, Y n = -A n / Real.sqrt n)
    (hw : ∀ n : ℕ, (w n:ℂ) = χ n * (ArithmeticFunction.vonMangoldt n:ℂ))
    (hs : ∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|))
    {ρ : ℂ} (hr : ρ.re = 1/2)
    (hm : 0 < analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ)
    {c : ℝ} (hc : c = 2 * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, c^2/2 - δ ≤
      r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) *
        (Y n * (c * Real.cos (ρ.im*Real.log n + -ρ.arg)))) := by
  let F := fun (n : ℕ) (z : ℂ) => (n:ℂ)⁻¹ *
    Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (Y n:ℂ)
  let T := fun (n : ℕ) (z : ℂ) => (Y n:ℂ) *
    Complex.exp (-(z-1/2) * (Real.log n : ℂ)) * (1 -
      Complex.exp (-z * ↑(Real.log (n+1 : ℕ) - Real.log n)) - z/(n:ℂ))
  have e := transform_continuation χ hne ha hy hw hs (F:=F) (T:=T) (fun _ _ => rfl) (fun _ _ => rfl)
  have ct := (correction_transform (T:=T) hs (fun _ _ => rfl) ρ (by linarith)).2.continuousAt
  have h := main_residue (V:=fun z => ∑' n, F n z) hr
    ((DirichletCharacter.differentiable_LFunction hne).analyticAt ρ) hm ct e
  exact damped_projection hr rfl (F:=F) (Y:=Y) (fun _ _ => rfl)
    (fun z hz => (main_transform hs (F:=F) (fun _ _ => rfl) z hz).1) h hc δ hd

lemma chi_four_ne : (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) ≠ 1 := by
  intro h
  have he := DFunLike.congr_fun h (3 : ZMod 4)
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.ringHomComp_apply,show ZMod.χ₄ 3 = -1 by decide,MulChar.one_apply hu] at he
  norm_num at he

/- For a nonnegative error, choose r = 1/log N and extend the prefix beyond N. The damping
factor up to N costs at most exp 1. -/
lemma remove_damping {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {D : ℝ}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ K : ℕ in atTop,
      r * (∑ n ∈ Icc 1 K, ((n:ℝ)⁻¹ * Real.exp (-r * Real.log n)) * g n) ≤ D) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ * g n) / Real.log N ≤ Real.exp 1 * D := by
  have top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N:ℝ) := top.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp top,hl.mono fun _ hN => inv_pos.mpr hN⟩
  filter_upwards [hl,ht.eventually h] with N hp hN
  obtain ⟨K,hK,le⟩ := (hN.and (eventually_ge_atTop N)).exists
  let r := (Real.log N)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  let w := fun n : ℕ => ((n:ℝ)⁻¹ * Real.exp (-r * Real.log n)) * g n
  have lw : (∑ n ∈ Icc 1 N, w n) ≤ ∑ n ∈ Icc 1 K, w n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl le)
      (fun n _ _ => mul_nonneg (by positivity) (hg n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left lw hr.le).trans hK) (Real.exp_pos 1).le)
  rw [div_eq_inv_mul, mul_left_comm (Real.exp 1)]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hb : r * Real.log n ≤ 1 := by
    rw [show r = (Real.log N)⁻¹ by rfl,inv_mul_le_iff₀ hp,mul_one]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hn2)
  have hw : 1 ≤ Real.exp 1 * Real.exp (-r * Real.log n) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith
  calc
    _ ≤ ((n:ℝ)⁻¹ * g n) * (Real.exp 1 * Real.exp (-r * Real.log n)) :=
      le_mul_of_one_le_right (mul_nonneg (by positivity) (hg n)) hw
    _ = Real.exp 1 * w n := by unfold w; ring

lemma sum_lower {s : Finset ℝ} (p : ℝ → ℝ → ℕ → ℝ) (q : ℝ → ℝ)
    (h : ∀ u ∈ s, ∀ δ : ℝ, 0 < δ → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N in atTop, q u - δ ≤ p u r N)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N in atTop, (∑ u ∈ s, q u) - ε ≤ ∑ u ∈ s, p u r N := by
  let δ := ε / (s.card+1 : ℝ)
  have dp : 0 < δ := by unfold δ; positivity
  have a : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u ∈ (↑s : Set ℝ), ∀ᶠ N in atTop, q u - δ ≤ p u r N :=
    (eventually_all_finite (finite_toSet s)).mpr fun u hu => h u hu δ dp
  filter_upwards [a] with r hr
  filter_upwards [(eventually_all_finite (finite_toSet s)).mpr hr] with N hN
  refine le_trans ?_ (sum_le_sum fun u hu => hN u hu)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  apply sub_le_sub_left
  have step : (s.card+1:ℝ)*δ = ε := by unfold δ; field_simp
  linarith

lemma weighted_residual (s : Finset ℝ) (t : Finset ℕ) (Y w : ℕ → ℝ) (g : ℝ → ℕ → ℝ) (r : ℝ) :
    r * (∑ n ∈ t, w n * (Y n - ∑ u ∈ s, g u n)^2) =
      r * (∑ n ∈ t, w n * (Y n)^2) -
        2 * (∑ u ∈ s, r * ∑ n ∈ t, w n * (Y n * g u n)) +
      r * (∑ n ∈ t, w n * (∑ u ∈ s, g u n)^2) := by
  rw [← mul_sum, sum_comm (s:=s) (t:=t)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  simp only [← mul_sum]
  ring

section

variable {M : (ℕ → ℝ) → ℕ → ℝ}
    (hm : ∀ f N, M f N = (∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * f n) / Real.log N)
    (mass : Tendsto (M fun _ => 1) atTop (𝓝 1))

include hm

lemma avg_add (f g : ℕ → ℝ) :
    M (fun n => f n + g n) = fun N => M f N + M g N := by
  ext N
  simp only [hm, mul_add, sum_add_distrib, add_div]

lemma avg_sub (f g : ℕ → ℝ) :
    M (fun n => f n - g n) = fun N => M f N - M g N := by
  ext N
  simp only [hm, mul_sub, sum_sub_distrib, sub_div]

lemma avg_const_mul (a : ℝ) (f : ℕ → ℝ) :
    M (fun n => a * f n) = fun N => a * M f N := by
  ext N
  simp only [hm, ← mul_div_assoc, mul_sum, mul_left_comm a]

lemma avg_const (a : ℝ) : M (fun _ => a) = fun N => a * M (fun _ => 1) N := by
  simpa using avg_const_mul hm a (fun _ => 1)

lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    M (fun n => ∑ i ∈ s, f i n) = fun N => ∑ i ∈ s, M (f i) N := by
  ext N
  simp only [hm, mul_sum, ← sum_div]
  rw [sum_comm]

lemma avg_mono {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) (N : ℕ) : M f N ≤ M g N := by
  by_cases hN : N = 0
  · simp [hm,hN]
  have hh : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
  rw [hm,hm]
  exact div_le_div_of_nonneg_right (sum_le_sum fun n _ =>
    mul_le_mul_of_nonneg_left (h n) (by positivity)) hh

lemma avg_abs_sub (f g : ℕ → ℝ) (N : ℕ) :
    |M f N - M g N| ≤ M (fun n => |f n - g n|) N := by
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub]
    change M g N - M f N ≤ _
    have h := avg_mono hm (f:=fun n => g n - f n) (g:=fun n => |f n - g n|)
      (fun n => by rw [abs_sub_comm]; exact le_abs_self _) N
    rwa [avg_sub hm] at h
  · have h := avg_mono hm (f:=fun n => f n - g n) (g:=fun n => |f n - g n|)
      (fun _ => le_abs_self _) N
    rwa [avg_sub hm] at h

lemma mean_wave {w : ℝ} (hw : w ≠ 0) (a : ℝ) :
    Tendsto (M fun n => Real.cos (w * Real.log n + a)) atTop (𝓝 0) := by
  let C := (|w| + |w| * |w|) * (∑' n : ℕ, (1:ℝ) / (n : ℝ)^2) + 2
  have top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => C / |w| / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
    (fun n : ℕ => -(C / |w| / Real.log n)) atTop (𝓝 0) by simpa using b.neg) b
  all_goals
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have H : |M (fun n => Real.cos (w * Real.log n + a)) N| ≤ C / |w| / Real.log N := by
      rw [hm, abs_div, abs_of_nonneg hl]
      apply div_le_div_of_nonneg_right _ hl
      rw [le_div_iff₀ (abs_pos.mpr hw), mul_comm, ← abs_mul]
      exact wave_bound w a N hN
    first | exact (abs_le.mp H).1 | exact (abs_le.mp H).2

include mass in
lemma mean_const (a : ℝ) : Tendsto (M fun _ => a) atTop (𝓝 a) := by
  rw [avg_const hm]
  simpa using mass.const_mul a

lemma abel_small {w A X Y : ℕ → ℝ} (hA : ∀ n, A n = ∑ k ∈ Icc 2 n, w k)
    (hX : ∀ n, X n = -(Real.log n / Real.sqrt n) * ∑ k ∈ Icc 2 n, w k / Real.log k)
    (hY : ∀ n, Y n = -A n / Real.sqrt n)
    {C : ℝ} (cp : 0 < C) (hC : ∀ᶠ N in atTop, M (fun n => |Y n|) N ≤ C)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, M (fun n => |X n - Y n|) N ≤ ε := by
  let B := 2+8/Real.log 2
  have bp : 0 < B := by unfold B; positivity
  let δ := ε / (2*B*C)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨E,hE⟩ := head_tail Y dp
  have top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have z : Tendsto (fun n : ℕ => B*E / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  filter_upwards [z.eventually (ge_mem_nhds (show 0 < ε/2 by positivity)),hC,
    eventually_ge_atTop 2] with N hz hc hn
  have hp : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [hm]
  refine (div_le_div_of_nonneg_right ((abel_bound hA hX hY N).trans
    (mul_le_mul_of_nonneg_left (hE N) bp.le)) hp.le).trans ?_
  calc
    _ = B*E / Real.log N + (B*δ) * M (fun n => |Y n|) N := by rw [hm]; ring
    _ ≤ ε/2 + (B*δ)*C := add_le_add hz (mul_le_mul_of_nonneg_left hc (by positivity))
    _ = ε := by unfold δ; field_simp; ring

include mass in
lemma wave_inner {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (c b : ℝ → ℝ) :
    Tendsto (M fun n => (c u * Real.cos (u*Real.log n + b u)) *
      (c v * Real.cos (v*Real.log n + b v))) atTop
      (𝓝 (if u=v then (c u)^2/2 else 0)) := by
  have e : (fun n : ℕ => (c u * Real.cos (u*Real.log n + b u)) *
        (c v * Real.cos (v*Real.log n + b v))) = fun n : ℕ =>
      c u * c v / 2 * (Real.cos ((u+v)*Real.log n + (b u+b v)) +
        Real.cos ((u-v)*Real.log n + (b u-b v))) := by
    funext n
    rw [show (u+v)*Real.log n + (b u+b v) = (u*Real.log n+b u) + (v*Real.log n+b v) by ring,
        show (u-v)*Real.log n + (b u-b v) = (u*Real.log n+b u) - (v*Real.log n+b v) by ring,
        Real.cos_add (u*Real.log n+b u) (v*Real.log n+b v), Real.cos_sub]
    ring
  rw [e,avg_const_mul hm,avg_add hm]
  have hp := mean_wave hm (show u+v ≠ 0 by linarith) (b u+b v)
  by_cases he : u=v
  · subst v
    simpa [sq] using (hp.add mass).const_mul (c u * c u / 2)
  · have hn := mean_wave hm (sub_ne_zero.mpr he) (b u-b v)
    simpa [he] using (hp.add hn).const_mul (c u*c v/2)

include mass in
lemma wave_energy {s : Finset ℝ} (hs : ∀ u ∈ s, 0 < u) (c b : ℝ → ℝ) :
    Tendsto (M fun n => (∑ u ∈ s, c u * Real.cos (u*Real.log n + b u))^2) atTop
      (𝓝 (∑ u ∈ s, (c u)^2/2)) := by
  let v := fun (u : ℝ) (n : ℕ) => c u * Real.cos (u*Real.log n + b u)
  have row (u : ℝ) (hu : u ∈ s) : Tendsto
      (M fun n => ∑ w ∈ s, v u n * v w n) atTop (𝓝 ((c u)^2/2)) := by
    rw [avg_sum hm]
    have h := tendsto_finsetSum s (fun w hw => wave_inner hm mass (hs u hu) (hs w hw) c b)
    simpa [v,hu] using h
  have e : (fun n => (∑ u ∈ s, v u n)^2) = fun n =>
      ∑ u ∈ s, ∑ w ∈ s, v u n * v w n := by
    ext n
    rw [sq,sum_mul]
    simp only [mul_sum]
  change Tendsto (M fun n => (∑ u ∈ s, v u n)^2) _ _
  rw [e,avg_sum hm]
  exact tendsto_finsetSum s row

/- The diagonal energy of a finite sum matches the sum of the lower projections. Their
difference controls the mean square residual. -/
include mass in
lemma fit_damped {Y : ℕ → ℝ} {s : Finset ℝ} {c b : ℝ → ℝ}
    (hlog : ∀ n : ℕ, Real.log ((n:ℝ)+1) ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹)
    (hs : ∀ u ∈ s, 0 < u)
    (proj : ∀ u ∈ s, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, (c u)^2/2 - δ ≤
        r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) *
          (Y n * (c u * Real.cos (u*Real.log n + b u)))))
    {ε : ℝ} (he : 0 < ε)
    (en : ∀ᶠ N in atTop, M (fun n => (Y n)^2) N ≤ (∑ u ∈ s, (c u)^2/2) + ε) :
    ∀ᶠ N in atTop, M (fun n => (Y n -
      ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u))^2) N ≤ Real.exp 1 * (6*ε) := by
  let v := fun (u : ℝ) (n : ℕ) => c u * Real.cos (u * Real.log n + b u)
  let f := fun n : ℕ => ∑ u ∈ s, v u n
  let w := fun (r : ℝ) (n : ℕ) => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n)
  let q := fun u => (c u)^2/2
  let p := fun u r (N : ℕ) => r * ∑ n ∈ Icc 1 N, w r n * (Y n * v u n)
  have hx := sum_lower (s:=s) p q proj he
  have hy : ∀ᶠ N in atTop, M (fun n => (f n)^2) N ≤ (∑ u ∈ s, q u) + ε :=
    (wave_energy hm mass hs c b).eventually (ge_mem_nhds (lt_add_of_pos_right _ he))
  have hc : 0 ≤ (∑ u ∈ s, q u) + ε := by unfold q; positivity
  simp only [hm] at en hy ⊢
  have damp1 := damp_eventual (f:=fun n => (Y n)^2) hc hlog en he
  have damp2 := damp_eventual (f:=fun n => (f n)^2) hc hlog hy he
  apply remove_damping (fun _ => sq_nonneg _)
  filter_upwards [damp1,damp2,hx] with r h₁ h₂ h₃
  filter_upwards [h₃] with N hN
  rw [weighted_residual s (Icc 1 N) Y (w r) v r]
  change r * (∑ n ∈ Icc 1 N, w r n * (Y n)^2) - 2 * (∑ u ∈ s, p u r N) +
    r * (∑ n ∈ Icc 1 N, w r n * (f n)^2) ≤ 6*ε
  linarith only [h₁ N,h₂ N,hN]

include mass in
lemma small_first {u : ℕ → ℝ} {ε : ℝ} (he : 0 < ε)
    (en : ∀ᶠ N in atTop, M (fun n => (u n)^2) N ≤ ε^2/4) :
    ∀ᶠ N in atTop, M (fun n => |u n|) N ≤ ε := by
  have point (n : ℕ) : |u n| ≤ ε/4 + ε⁻¹ * (u n)^2 := by
    rw [← div_eq_inv_mul]
    field_simp
    nlinarith [sq_nonneg (ε - 2 * |u n|),sq_abs (u n)]
  filter_upwards [en,mass.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))] with N hn hn'
  refine (avg_mono hm point N).trans ?_
  rw [avg_add hm,avg_const_mul hm,avg_const hm]
  calc
    _ ≤ ε/4 * 2 + ε⁻¹ * (ε^2/4) := add_le_add
      (mul_le_mul_of_nonneg_left hn' (by positivity)) (mul_le_mul_of_nonneg_left hn (by positivity))
    _ ≤ ε := by field_simp; linarith

/- Retain the residual frequency in each cosine expansion. Only terms with zero total
frequency can affect the limiting moments. -/
omit hm in
lemma wave_expand {f : ℕ → ℝ} {s : Finset ℝ} {c b : ℝ → ℝ}
    (hf : ∀ n, f n = ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u))
    (d : ℕ) (w a : ℝ) :
    (fun n => f n ^ (d+1) * Real.cos (w * Real.log n + a)) =
    fun n => ∑ u ∈ s, c u / 2 *
      (f n ^ d * Real.cos ((w+u) * Real.log n + (a+b u)) +
       f n ^ d * Real.cos ((w-u) * Real.log n + (a-b u))) := by
  funext n
  rw [pow_succ, hf n, mul_sum, sum_mul]
  apply sum_congr rfl
  intro u _
  rw [show (w+u) * Real.log n + (a+b u) =
         (w * Real.log n + a) + (u * Real.log n + b u) by ring,
      show (w-u) * Real.log n + (a-b u) =
         (w * Real.log n + a) - (u * Real.log n + b u) by ring,
      Real.cos_add (w * Real.log n + a) (u * Real.log n + b u), Real.cos_sub]
  ring

lemma avg_pair {f g f' g' : ℕ → ℝ} {u v : ℝ} (c : ℝ)
    (a : Tendsto (M f) atTop (𝓝 u) ∧ Tendsto (M f') atTop (𝓝 u))
    (b : Tendsto (M g) atTop (𝓝 v) ∧ Tendsto (M g') atTop (𝓝 v)) :
    Tendsto (M fun n => c * (f n + g n)) atTop (𝓝 (c * (u+v))) ∧
    Tendsto (M fun n => c * (f' n + g' n)) atTop (𝓝 (c * (u+v))) := by
  rw [avg_const_mul hm, avg_const_mul hm, avg_add hm, avg_add hm]
  exact ⟨(a.1.add b.1).const_mul c, (a.2.add b.2).const_mul c⟩

lemma avg_equal_sum {s : Finset ℝ} (f g : ℝ → ℕ → ℝ)
    (h : ∀ i ∈ s, ∃ L, Tendsto (M (f i)) atTop (𝓝 L) ∧ Tendsto (M (g i)) atTop (𝓝 L)) :
    ∃ L, Tendsto (M fun n => ∑ i ∈ s, f i n) atTop (𝓝 L) ∧
         Tendsto (M fun n => ∑ i ∈ s, g i n) atTop (𝓝 L) := by
  choose! l hl hl' using h
  rw [avg_sum hm,avg_sum hm]
  exact ⟨∑ i ∈ s, l i, tendsto_finsetSum _ hl, tendsto_finsetSum _ hl'⟩

include mass in
lemma paired_moments {s : Finset ℝ} {f g : ℕ → ℝ} {c b D : ℝ → ℝ}
    (hf : ∀ n, f n = ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u))
    (hg : ∀ n, g n = ∑ u ∈ s, c u * Real.cos (u * Real.log n + (b u + D u)))
    (ho : ∀ u ∈ s, D (-u) = -D u)
    (d : ℕ) (w a z : ℝ)
    (hz : ∀ l : List ℝ, (∀ r ∈ l, r ∈ s ∨ -r ∈ s) → w + l.sum = 0 →
      ∀ t, Real.cos (t + (z + (l.map D).sum)) = Real.cos t) :
    ∃ L, Tendsto (M fun n => f n ^ d * Real.cos (w * Real.log n + a)) atTop (𝓝 L) ∧
         Tendsto (M fun n => g n ^ d * Real.cos (w * Real.log n + (a+z))) atTop (𝓝 L) := by
  induction d generalizing w a z with
  | zero =>
    simp only [pow_zero,one_mul]
    by_cases hw : w = 0
    · subst w
      have ht : Real.cos (a+z) = Real.cos a := by
        simpa using hz [] (by simp) (by simp) a
      simp only [zero_mul, zero_add, ht]
      exact ⟨_,mean_const hm mass _,mean_const hm mass _⟩
    · exact ⟨0,mean_wave hm hw _,mean_wave hm hw _⟩
  | succ d ih =>
    rw [wave_expand hf, wave_expand hg]
    apply avg_equal_sum hm
    intro u hu
    have step (r : ℝ) (hr : r ∈ s ∨ -r ∈ s) (θ : ℝ) :=
      ih (w+r) θ (z+D r) (by
        intro l hl he t
        have p := hz (r::l) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl|h
          · exact hr
          · exact hl x h) (by simpa [add_assoc] using he) t
        simpa [add_assoc] using p)
    obtain ⟨x,hx⟩ := step u (Or.inl hu) (a + b u)
    obtain ⟨y,hy⟩ := step (-u) (Or.inr (by simpa)) (a - b u)
    rw [ho u hu,← sub_eq_add_neg w u] at hy
    rw [show a+z + (b u + D u) = a+b u + (z+D u) by ring,
        show a+z - (b u + D u) = a-b u + (z + -D u) by ring]
    exact ⟨_, avg_pair hm (c u/2) hx hy⟩

omit hm in
lemma common_limit {u v : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ᶠ N in atTop,
      |u N - a| ≤ ε ∧ |v N - a| ≤ ε) :
    ∃ L, Tendsto u atTop (𝓝 L) ∧ Tendsto v atTop (𝓝 L) := by
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨a, ha⟩ := h (ε/3) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ha
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    refine (abs_sub_le _ a _).trans_lt ?_
    rw [abs_sub_comm a]
    linarith [(hN i hi).1,(hN j hj).1]
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨L,hL,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨a, ha⟩ := h (ε/4) (by positivity)
  filter_upwards [ha,Metric.tendsto_nhds.mp hL (ε/4) (by positivity)] with N hN le
  rw [Real.dist_eq] at le ⊢
  refine (abs_sub_le _ (u N) _).trans_lt ?_
  have d := abs_sub_le (v N) a (u N)
  rw [abs_sub_comm a] at d
  linarith [hN.1,hN.2]

lemma avg_polynomial {f g : ℕ → ℝ}
    (h : ∀ d : ℕ, ∃ L, Tendsto (M fun n => f n ^ d) atTop (𝓝 L) ∧
      Tendsto (M fun n => g n ^ d) atTop (𝓝 L)) (p : Polynomial ℝ) :
    ∃ L, Tendsto (M fun n => p.eval (f n)) atTop (𝓝 L) ∧
      Tendsto (M fun n => p.eval (g n)) atTop (𝓝 L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,hb⟩ := hp
    obtain ⟨b,hc,hd⟩ := hq
    simp only [Polynomial.eval_add,avg_add hm]
    exact ⟨a+b,ha.add hc,hb.add hd⟩
  | monomial n a =>
    obtain ⟨L,hl,hr⟩ := h n
    simp only [Polynomial.eval_monomial,avg_const_mul hm]
    exact ⟨a*L,hl.const_mul a,hr.const_mul a⟩

lemma avg_uniform {f g : ℕ → ℝ} {ε : ℝ}
    (h : ∀ n, |f n - g n| ≤ ε) (N : ℕ) :
    |M f N - M g N| ≤ ε * M (fun _ => 1) N := by
  refine (avg_abs_sub hm f g N).trans ?_
  rw [← congrFun (avg_const hm ε) N]
  exact avg_mono hm h N

include mass in
lemma avg_continuous {f g : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, |f n| ≤ B) (hg : ∀ n, |g n| ≤ B)
    (h : ∀ d : ℕ, ∃ L, Tendsto (M fun n => f n ^ d) atTop (𝓝 L) ∧
      Tendsto (M fun n => g n ^ d) atTop (𝓝 L))
    {F : ℝ → ℝ} (hc : Continuous F) :
    ∃ L, Tendsto (M fun n => F (f n)) atTop (𝓝 L) ∧
      Tendsto (M fun n => F (g n)) atTop (𝓝 L) := by
  apply common_limit
  intro ε he
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-B) B F
    hc.continuousOn (ε/4) (by positivity)
  obtain ⟨L,hl,hr⟩ := avg_polynomial hm h p
  refine ⟨L, ?_⟩
  filter_upwards [mass.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    Metric.tendsto_nhds.mp hl (ε/4) (by positivity),
    Metric.tendsto_nhds.mp hr (ε/4) (by positivity)] with N hN h1 h2
  have go (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ B)
      (hw : dist (M (fun n => p.eval (u n)) N) L < ε/4) :
      |M (fun n => F (u n)) N - L| ≤ ε := by
    rw [Real.dist_eq] at hw
    refine (abs_sub_le _ (M (fun n => p.eval (u n)) N) _).trans ?_
    have b := avg_uniform hm (f:=fun n => F (u n)) (g:=fun n => p.eval (u n))
      (ε:=ε/4) (fun n => by rw [abs_sub_comm]; exact (hp _ (abs_le.mp (hu n))).le) N
    linarith [mul_le_mul_of_nonneg_left hN.le (show 0 ≤ ε/4 by positivity)]
  exact ⟨go f hf h1,go g hg h2⟩

omit hm in
lemma finite_bound (s : Finset ℝ) (c b : ℝ → ℝ) (n : ℕ) :
    |∑ u ∈ s, c u * Real.cos (u * Real.log n + b u)| ≤ ∑ u ∈ s, |c u| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

include mass in
lemma phase_test {s : Finset ℝ} (c b D : ℝ → ℝ)
    (ho : ∀ u ∈ s, D (-u) = -D u)
    (hz : ∀ l : List ℝ, (∀ r ∈ l, r ∈ s ∨ -r ∈ s) → l.sum = 0 →
      ∀ t, Real.cos (t + (l.map D).sum) = Real.cos t)
    {F : ℝ → ℝ} (hc : Continuous F) :
    ∃ L, Tendsto (M fun n => F (∑ u ∈ s, c u * Real.cos (u * Real.log n + b u)))
      atTop (𝓝 L) ∧
      Tendsto (M fun n => F (∑ u ∈ s, c u * Real.cos (u * Real.log n + (b u + D u))))
      atTop (𝓝 L) := by
  refine avg_continuous hm mass (finite_bound s c b) (finite_bound s c (fun u => b u + D u)) ?_ hc
  intro d
  have h := paired_moments hm mass (s:=s) (c:=c) (b:=b) (D:=D)
    (f:=fun n => ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u))
    (g:=fun n => ∑ u ∈ s, c u * Real.cos (u * Real.log n + (b u+D u)))
    (fun n => rfl) (fun n => rfl) ho d 0 0 0 (by simpa using hz)
  simpa using h

include mass in
lemma few_hits {m : ℕ} (hp : 0 < m) {ε : ℝ} (he : 2 < (m:ℝ)*ε)
    {f : ℕ → ℝ} {g : Fin m → ℕ → ℝ}
    (h : ∀ i, ∃ L, Tendsto (M f) atTop (𝓝 L) ∧ Tendsto (M (g i)) atTop (𝓝 L))
    (hg : ∀ n, (∑ i, g i n) ≤ 2) :
    ∀ᶠ N in atTop, M f N ≤ ε := by
  obtain ⟨L,hL,_⟩ := h ⟨0,hp⟩
  have lim (i : Fin m) : Tendsto (M (g i)) atTop (𝓝 L) := by
    obtain ⟨k,hk,hki⟩ := h i
    rwa [tendsto_nhds_unique hL hk]
  have sub : (m:ℝ)*L ≤ 2 := by
    have sum : Tendsto (M fun n => ∑ i, g i n) atTop (𝓝 ((m:ℝ)*L)) := by
      rw [avg_sum hm]
      simpa using (tendsto_finsetSum univ (fun i _ => lim i))
    exact le_of_tendsto_of_tendsto sum (mean_const hm mass 2)
      (Eventually.of_forall (avg_mono hm hg))
  have hlt := (mul_lt_mul_iff_right₀ (show (0:ℝ) < m by exact_mod_cast hp)).mp
    (sub.trans_lt he)
  exact hL.eventually (ge_mem_nhds hlt)

include mass in
lemma reverse_limits {s : Finset ℝ} {c b : ℝ → ℝ} {f : ℕ → ℝ}
    (hs : ∀ u ∈ s, 0 < u)
    (he : ∀ l : List ℝ, (∀ r ∈ l, r ∈ s ∨ -r ∈ s) → l.sum = 0 → Even l.length)
    (hf : ∀ n, f n = ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u))
    {R : ℝ → ℝ → ℝ} (hc : ∀ t, Continuous (R t))
    (hr : ∀ t x, R t x + R (-t) (-x) = 1) (t : ℝ) :
    ∃ L, Tendsto (M fun n => R t (f n)) atTop (𝓝 L) ∧
      Tendsto (M fun n => R (-t) (f n)) atTop (𝓝 (1-L)) := by
  let D := fun u : ℝ => if 0 < u then Real.pi else -Real.pi
  have ho : ∀ u ∈ s, D (-u) = -D u := by
    intro u hu
    simp [D, hs u hu, not_lt.mpr (hs u hu).le]
  obtain ⟨L,hL,hD⟩ := phase_test hm mass c b D ho (by
    intro l hl e x
    unfold D
    rw [sign_identity, (he l hl e).neg_one_pow, one_mul]) (hc t)
  have h (n : ℕ) : (∑ u ∈ s, c u * Real.cos (u * Real.log n + (b u + D u))) = -f n := by
    rw [hf, ← sum_neg_distrib]
    apply sum_congr rfl
    intro u hu
    simp [D,hs u hu,← add_assoc,Real.cos_add_pi]
  refine ⟨L,by simpa only [hf] using hL,?_⟩
  have eq : (fun n => R (-t) (f n)) = fun n => 1 - R t (-f n) := by
    funext n
    have r := hr t (-f n)
    rw [neg_neg] at r
    linarith
  rw [eq,avg_sub hm]
  simp only [h] at hD
  exact mass.sub hD

include mass in
lemma rotate_limits {s : Finset ℝ} {c b : ℝ → ℝ} {f : ℕ → ℝ} {γ : ℝ}
    (hs : ∀ u ∈ s, 0 < u) (hγ : γ ∈ s)
    (hi : ∀ l : List ℝ, (∀ r ∈ l, r ∈ s ∨ -r ∈ s) → l.sum = 0 →
      l.count γ = l.count (-γ))
    (hf : ∀ n, f n = ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u))
    {T : ℝ → ℝ} (hc : Continuous T) (δ : ℝ) :
    ∃ L, Tendsto (M fun n => T (f n)) atTop (𝓝 L) ∧
      Tendsto (M fun n => T ((∑ u ∈ s.erase γ, c u * Real.cos (u * Real.log n + b u)) +
        c γ * Real.cos ((γ * Real.log n + b γ) + δ))) atTop (𝓝 L) := by
  let D := fun x : ℝ => if x=γ then δ else if x= -γ then -δ else 0
  have hp := hs γ hγ
  have ho : ∀ u ∈ s, D (-u) = -D u := by
    intro u hu
    have e : -u ≠ γ := by linarith [hs u hu]
    have e' : u ≠ -γ := by linarith [hs u hu]
    by_cases w : u = γ <;> simp [D,e,e',w,show -γ ≠ γ by linarith]
  have H := phase_test hm mass c b D ho (by
    intro l hl e x
    unfold D
    rw [phase_sum l hp.ne' δ,hi l hl e,sub_self,zero_mul,add_zero]) hc
  unfold D at H
  simpa only [hf,shifted_term hγ hs b c] using H

/- Use continuous ramps for strict tails. The strip bound is uniform in the threshold, so the
same approximation gives continuity and symmetry. -/
lemma compare_tail {X f : ℕ → ℝ} {R T : ℝ → ℝ → ℝ} {d ε : ℝ} (hd : 0 < d)
    (hb : ∀ t u x y, |u-t| ≤ d →
      |(if u < x then (1:ℝ) else 0) - R t y| ≤ T t y + d⁻¹ * |x-y|)
    (hX : ∀ᶠ N in atTop, M (fun n => |X n - f n|) N ≤ d*ε)
    {t L : ℝ} (he : 0 < ε)
    (small : ∀ᶠ N in atTop, M (fun n => T t (f n)) N ≤ ε)
    (lim : Tendsto (M fun n => R t (f n)) atTop (𝓝 L)) :
    ∀ᶠ N in atTop, ∀ u, |u-t| ≤ d →
      |M (fun n => if u < X n then 1 else 0) N - L| ≤ 3*ε := by
  filter_upwards [hX,small,Metric.tendsto_nhds.mp lim ε he] with N hx hs hl
  intro u hu
  rw [Real.dist_eq] at hl
  have cmp := avg_mono hm (f:=fun n =>
      |(if u < X n then (1:ℝ) else 0) - R t (f n)|)
    (g:=fun n => T t (f n) + d⁻¹ * |X n - f n|) (fun n => hb t u _ _ hu) N
  rw [avg_add hm, avg_const_mul hm] at cmp
  have dc := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hd.le)
  rw [inv_mul_cancel_left₀ hd.ne'] at dc
  have q := (avg_abs_sub hm (fun n => if u < X n then 1 else 0)
    (fun n => R t (f n)) N).trans cmp
  refine (abs_sub_le _ (M (fun n => R t (f n)) N) _).trans ?_
  linarith

omit hm in
lemma profile {u : ℝ → ℕ → ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, ∃ L : ℝ, ∀ᶠ N in atTop,
      (∀ v, |v-t| ≤ d → |u v N - L| ≤ ε) ∧ |u (-t) N - (1-L)| ≤ ε) :
    ∃ G : ℝ → ℝ, UniformContinuous G ∧ (∀ t, G t + G (-t) = 1) ∧
      ∀ t, Tendsto (u t) atTop (𝓝 (G t)) := by
  have ex (t : ℝ) : ∃ L, Tendsto (u t) atTop (𝓝 L) := by
    have e := common_limit (u:=u t) (v:=u t) (by
      intro ε he
      obtain ⟨d,hd,h⟩ := approx ε he
      obtain ⟨a,ha⟩ := h t
      refine ⟨a,ha.mono fun N hN => ?_⟩
      have e := hN.1 t (by simpa using hd.le)
      exact ⟨e,e⟩)
    exact e.imp fun _ k => k.1
  choose G hg using ex
  have fix (ε : ℝ) (he : 0 < ε) :
      ∃ d : ℝ, 0 < d ∧ ∀ t, ∃ L, (∀ v, |v-t| ≤ d → |G v - L| ≤ ε) ∧
        |G (-t) - (1-L)| ≤ ε := by
    obtain ⟨d,hd,h⟩ := approx ε he
    refine ⟨d,hd,fun t => ?_⟩
    obtain ⟨L,hL⟩ := h t
    exact ⟨L,fun v hv => le_of_tendsto ((hg v).sub_const L).abs
      (hL.mono fun _ hN => hN.1 _ hv),
      le_of_tendsto ((hg (-t)).sub_const (1-L)).abs (hL.mono fun _ hN => hN.2)⟩
  refine ⟨G,Metric.uniformContinuous_iff.mpr ?_,?_,hg⟩
  · intro ε he
    obtain ⟨d,hd,h⟩ := fix (ε/3) (by positivity)
    refine ⟨d,hd,?_⟩
    intro v t ht
    rw [Real.dist_eq] at ht ⊢
    obtain ⟨L,hL,_⟩ := h t
    refine (abs_sub_le _ L _).trans_lt ?_
    rw [abs_sub_comm L]
    linarith [hL v ht.le,hL t (by simpa using hd.le)]
  · intro t
    by_contra ne
    have he := abs_pos.mpr (sub_ne_zero.mpr ne)
    obtain ⟨d,hd,h⟩ := fix (|G t + G (-t) - 1|/3) (by positivity)
    obtain ⟨L,hL,k⟩ := h t
    have lt := abs_le.mp (hL t (by simpa using hd.le))
    have ln := abs_le.mp k
    rcases le_total 0 (G t + G (-t) - 1) with hz|hz
    · rw [abs_of_nonneg hz] at *
      linarith
    · rw [abs_of_nonpos hz] at *
      linarith

include mass in
lemma wave_profile {X : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (approx : ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset ℝ) (c b : ℝ → ℝ) (γ : ℝ),
        (∀ u ∈ s, 0 < u) ∧ γ ∈ s ∧ a ≤ c γ ∧
        (∀ l : List ℝ, (∀ r ∈ l, r ∈ s ∨ -r ∈ s) → l.sum = 0 →
          Even l.length ∧ l.count γ = l.count (-γ)) ∧
        ∀ᶠ N in atTop, M (fun n => |X n -
          ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u)|) N ≤ ε) :
    ∃ G : ℝ → ℝ, UniformContinuous G ∧ (∀ t, G t + G (-t) = 1) ∧
      ∀ t, Tendsto (M fun n => if t < X n then 1 else 0) atTop (𝓝 (G t)) := by
  apply profile
  intro ε he
  have ep : 0 < ε/3 := by positivity
  obtain ⟨m,hm'⟩ := exists_nat_gt (2 / (ε/3))
  have hmε : 2 < (m:ℝ)*(ε/3) := (div_lt_iff₀ ep).mp hm'
  have hm0 : 0 < m := by
    exact_mod_cast (show (0:ℝ) < m from lt_trans (by positivity) hm')
  obtain ⟨p,d,hd,strip⟩ := rotated_strip ha m
  obtain ⟨R,T,hr,ht,hr',ht1,ht2,hb⟩ := smooth_tests hd
  obtain ⟨s,c,b,γ,hs,hγ,hc,rel,hf⟩ := approx (d*(ε/3)) (by positivity)
  let f : ℕ → ℝ := fun n => ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u)
  have defn (n : ℕ) : f n = ∑ u ∈ s, c u * Real.cos (u * Real.log n + b u) := rfl
  have tiny (t : ℝ) : ∀ᶠ N in atTop, M (fun n => T t (f n)) N ≤ ε/3 := by
    let g := fun (i : Fin m) (n : ℕ) =>
      T t ((∑ u ∈ s.erase γ, c u * Real.cos (u * Real.log n + b u)) +
        c γ * Real.cos ((γ * Real.log n + b γ) + p i))
    apply few_hits hm mass (g:=g) hm0 hmε
    · exact fun i => rotate_limits hm mass hs hγ (fun l hl e => (rel l hl e).2) defn (ht t) (p i)
    · exact fun n => strip T ht1 ht2 t _ _ _ hc
  refine ⟨d,hd,fun t => ?_⟩
  obtain ⟨L,hL,hL'⟩ := reverse_limits hm mass hs (fun l hl e => (rel l hl e).1) defn hr hr' t
  refine ⟨L,?_⟩
  filter_upwards [compare_tail hm hd hb hf ep (tiny t) hL,
    compare_tail hm hd hb hf ep (tiny (-t)) hL'] with N h1 h2
  have e : 3 * (ε/3) = ε := by ring
  rw [e] at h1 h2
  exact ⟨h1,h2 (-t) (by simpa using hd.le)⟩

/- First bound the absolute moment to justify the transform. Include the independently
rotatable ordinate in every approximating set. -/
include mass in
lemma first_control {Y : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ N in atTop, M (fun n => (Y n)^2) N ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, M (fun n => |Y n|) N ≤ B := by
  refine ⟨2+C,by positivity,?_⟩
  filter_upwards [h, mass.eventually (ge_mem_nhds (by norm_num : (1:ℝ)<2))] with N hN hN'
  have p (n : ℕ) : |Y n| ≤ 1 + (Y n)^2 := by
    nlinarith [sq_nonneg (|Y n| - 1),sq_abs (Y n),abs_nonneg (Y n)]
  refine (avg_mono hm p N).trans ?_
  rw [avg_add hm]
  exact add_le_add hN' hN

include mass in
lemma arithmetic_profile {w A X Y : ℕ → ℝ} (hA : ∀ n, A n = ∑ k ∈ Icc 2 n, w k)
    (hX : ∀ n, X n = -(Real.log n / Real.sqrt n) * ∑ k ∈ Icc 2 n, w k / Real.log k)
    (hY : ∀ n, Y n = -A n / Real.sqrt n)
    {Z : ℝ → Prop} {c : ℝ → ℝ} (hz : ∀ u, Z u → 0 < u ∧ 0 < c u)
    (total : ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℝ, (∀ u ∈ s, Z u) ∧ ∀ᶠ N in atTop,
      M (fun n => (Y n)^2) N ≤ (∑ u ∈ s, (c u)^2/2) + ε)
    (hlog : ∀ n : ℕ, Real.log ((n:ℝ)+1) ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹)
    (projection : (∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|)) →
      ∀ u : ℝ, Z u → ∃ b : ℝ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, (c u)^2/2 - δ ≤
        r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) *
          (Y n * (c u * Real.cos (u*Real.log n + b)))))
    (parity : ∀ l : List ℝ, (∀ r ∈ l, Z |r|) → l.sum = 0 → Even l.length)
    (free : ∃ γ : ℝ, Z γ ∧ ∀ l : List ℝ, (∀ r ∈ l, Z |r|) → l.sum = 0 →
      l.count γ = l.count (-γ)) :
    ∃ G : ℝ → ℝ, UniformContinuous G ∧ (∀ t, G t + G (-t) = 1) ∧
      ∀ t, Tendsto (M fun n => if t < X n then 1 else 0) atTop (𝓝 (G t)) := by
  obtain ⟨γ,hγ,ind⟩ := free
  obtain ⟨s₀,_,h₀⟩ := total 1 one_pos
  obtain ⟨B,hB,hC⟩ := first_control hm mass (by positivity) h₀
  have summ (r : ℝ) (hr : 0 < r) := damp_summable (Y:=Y) hB.le hlog (by
    simpa only [hm] using hC) hr
  choose! b hb using projection summ
  apply wave_profile hm mass (hz γ hγ).2
  intro ε he
  have hp : 0 < ε/2 := by positivity
  let δ := (ε/2)^2 / (24 * Real.exp 1)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hs,hE⟩ := total δ dp
  let S := insert γ s
  have hS : ∀ u ∈ S, Z u := by
    intro u hu
    rcases mem_insert.mp hu with rfl|h
    · exact hγ
    · exact hs u h
  have pos : ∀ u ∈ S, 0 < u := fun u hu => (hz u (hS u hu)).1
  refine ⟨S,c,b,γ,pos,mem_insert_self _ _,le_rfl,?_,?_⟩
  · intro l hl e
    have hz' : ∀ r ∈ l, Z |r| := by
      intro r hr
      rcases hl r hr with h|h
      · rw [abs_of_pos (pos r h)]
        exact hS _ h
      · rw [abs_of_neg (by linarith [pos _ h] : r < 0)]
        exact hS _ h
    exact ⟨parity l hz' e,ind l hz' e⟩
  · have le : (∑ u ∈ s, (c u)^2/2) ≤ ∑ u ∈ S, (c u)^2/2 :=
      sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => by positivity)
    let f := fun n : ℕ => ∑ u ∈ S, c u * Real.cos (u*Real.log n + b u)
    have hfit : ∀ᶠ N in atTop, M (fun n => (Y n - f n)^2) N ≤ Real.exp 1 * (6*δ) :=
      fit_damped hm mass (c:=c) (b:=b) hlog pos (fun u hu => hb u (hS u hu)) dp
        (hE.mono fun _ h => h.trans (add_le_add_left le _))
    have hd : Real.exp 1 * (6*δ) = (ε/2)^2 / 4 := by unfold δ; field_simp; ring
    rw [hd] at hfit
    filter_upwards [small_first hm mass hp hfit, abel_small hm hA hX hY hB hC hp] with N hf hxy
    refine (avg_mono hm (fun n => abs_sub_le (X n) (Y n) (f n)) N).trans ?_
    rw [avg_add hm]
    exact (add_le_add hxy hf).trans (by linarith)

end

theorem main : H1 → H2 → H3 → OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.H2 := by
  intro total parity free
  unfold OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.H2
  intro P4 X
  let w := fun k : ℕ => (ZMod.χ₄ (k : ZMod 4) : ℝ) * ArithmeticFunction.vonMangoldt k
  let A := fun n : ℕ => ∑ k ∈ Icc 2 n, w k
  let Y := fun n : ℕ => -(∑ k ∈ Icc 2 n,
    (ZMod.χ₄ (k : ZMod 4) : ℝ) * ArithmeticFunction.vonMangoldt k) / Real.sqrt n
  let L := DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))
  let m := fun u : ℝ => analyticOrderNatAt L (1/2 + (u:ℂ) * Complex.I)
  let Z := fun u : ℝ => 0 < u ∧ 0 < m u
  let c := fun u : ℝ => 2 * (m u : ℝ) / Real.sqrt (1/4 + u^2)
  let M := fun (f : ℕ → ℝ) (N : ℕ) => (∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ * f n) / Real.log N
  have hM : Tendsto (M fun _ => 1) atTop (𝓝 1) := by
    simpa [M] using OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.harmonic_div_log_tendsto_one
  have hp : ∀ u, Z u → 0 < u ∧ 0 < c u := by
    intro u hu
    have h : 0 < m u := hu.2
    exact ⟨hu.1,by unfold c; positivity⟩
  have hx (n : ℕ) : X n = -(Real.log n / Real.sqrt n) * ∑ k ∈ Icc 2 n, w k / Real.log k :=
    congrArg (fun v : ℝ => -(Real.log n / Real.sqrt n) * v) (primes_to_mangoldt n)
  have ha (n : ℕ) : A n = ∑ k ∈ Icc 1 n, w k := by
    apply sum_subset (Icc_subset_Icc (by decide : 1 ≤ (2:ℕ)) le_rfl)
    intro k hk hk'
    simp only [mem_Icc] at hk hk'
    have : k = 1 := by omega
    simp [this,w]
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hw (n : ℕ) : (w n:ℂ) = χ n * (ArithmeticFunction.vonMangoldt n:ℂ) := by
    simp [w,χ,MulChar.ringHomComp_apply]
  have proj : (∀ r : ℝ, 0 < r → Summable
      (fun n : ℕ => (n:ℝ)⁻¹ * Real.exp (-r*Real.log n) * |Y n|)) →
      ∀ u : ℝ, Z u → ∃ b : ℝ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop, (c u)^2/2 - δ ≤
        r * (∑ n ∈ Icc 1 N, ((n:ℝ)⁻¹ * Real.exp (-r*Real.log n)) *
          (Y n * (c u * Real.cos (u*Real.log n + b)))) := by
    intro summ u hu
    let ρ := 1/2 + (u:ℂ) * Complex.I
    have hr : ρ.re = 1/2 := by norm_num [ρ]
    have hi : ρ.im = u := by norm_num [ρ]
    have he : ‖ρ‖ = Real.sqrt (1/4 + u^2) := by
      rw [Complex.norm_def,Complex.normSq_apply,hr,hi]
      congr 1
      ring
    have hc : c u = 2 * (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / ‖ρ‖ := by
      rw [he]
    refine ⟨-ρ.arg,fun δ hd => ?_⟩
    have hpole := pole_projection χ chi_four_ne ha (Y:=Y) (fun _ => rfl) hw summ hr hu.2 hc δ hd
    rw [hi] at hpole
    exact hpole
  obtain ⟨G,hg,sym,lim⟩ :=
    arithmetic_profile (M:=M) (fun _ _ => rfl) hM (Y:=Y) (A:=A) (fun _ => rfl)
      hx (fun _ => rfl) hp total
      OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.log_add_one_le_sum_inv_Icc_one proj parity free
  refine ⟨G,hg.continuous,sym,fun t => ?_⟩
  rw [OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1.hasLogDensity_iff_Icc_one]
  refine (lim t).congr fun n => ?_
  simp only [M,sum_filter,Set.mem_ofPred_eq,mul_ite,mul_one,mul_zero]

end OMA.R_ChebyshevBias_rubinstein_sarnak_unconditional_chebyshev_bias_R1_H2_R1
