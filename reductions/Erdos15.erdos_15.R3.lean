import FormalConjectures.ErdosProblems.«15»

-- Reduction Erdos15.erdos_15.R3 of Erdős Problem 15: Convergence of Series with Primes
-- Credit: @everysinglething
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Said's parity-series reduction of Erdős Problem 15

Following Said's observation and Section 2 of Tao's paper (Comm. Amer. Math. Soc. 4 (2024), 80-96,
arXiv:2308.07205), convergence of `∑ (-1)^n n / p_n` is related to convergence of
`∑_{m ≥ 2} (-1)^(π(m)) / (m log m)` up to an absolutely convergent discrepancy.

* The first hypothesis is absolute summability of Tao's interval discrepancy (equation (2.3)):
  `∑_{p_k ≤ m < p_{k+1}} 1/(m log m) - (k+1) * (1/p_k - 1/p_{k+1})`. This is a true unconditional
  analytic statement (proved by Tao in Section 2 from the prime number theorem and mean-value bounds,
  with no Hardy-Littlewood input).
* The second hypothesis is convergence of the partial sums of `∑_{m ≥ 2} (-1)^(π(m)) / (m log m)`
  (Question 1.2 in Tao's paper), stated via `Nat.primeCounting` with no prime enumeration in the summand.

We prove the bridge theorem unconditionally from these two hypotheses.
-/

namespace OMA.R_Erdos15_erdos_15_R3

open Filter Topology Finset


/-- Absolute summability of the prime-interval discrepancy in Tao's equation (2.3). -/
def H1 : Prop :=
  Summable (fun k : ℕ =>
    (∑ m ∈ Finset.Ico (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)),
      (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) -
      ((k : ℝ) + 1) * ((Nat.nth Nat.Prime k : ℝ)⁻¹ - (Nat.nth Nat.Prime (k + 1) : ℝ)⁻¹))

/-- Convergence of the partial sums of Said's parity series over `m ≥ 2`. -/
def H2 : Prop :=
  ∃ l : ℝ, Tendsto (fun N : ℕ =>
    ∑ m ∈ Finset.Ico 2 N, (-1 : ℝ) ^ (Nat.primeCounting m) / ((m : ℝ) * Real.log (m : ℝ))) atTop (𝓝 l)

lemma pi_on_interval {k m : ℕ} (h1 : Nat.nth Nat.Prime k ≤ m)
    (h2 : m < Nat.nth Nat.Prime (k + 1)) : Nat.primeCounting m = k + 1 := by
  have hpi : ∀ n : ℕ, Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
    intro n
    have hstep : Nat.primeCounting' (Nat.nth Nat.Prime n + 1) =
        Nat.primeCounting' (Nat.nth Nat.Prime n) + 1 := by
      simp [Nat.primeCounting', Nat.count_succ, Nat.prime_nth_prime]
    have h0 := Nat.primeCounting'_nth_eq n
    rw [h0] at hstep
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact hstep
  have hlo : k + 1 ≤ Nat.primeCounting m := by
    rw [← hpi k]
    exact Nat.monotone_primeCounting h1
  have hhi : Nat.primeCounting m ≤ k + 1 := by
    have h1' := Nat.primeCounting'_nth_eq (k + 1)
    have hle : m + 1 ≤ Nat.nth Nat.Prime (k + 1) := h2
    have hmono := Nat.monotone_primeCounting' hle
    have hdef : Nat.primeCounting m = Nat.primeCounting' (m + 1) := rfl
    omega
  omega

lemma sum_Ico_split_at_primes (K : ℕ) :
    (∑ m ∈ Finset.Ico 2 (Nat.nth Nat.Prime K),
      (-1 : ℝ) ^ (Nat.primeCounting m) / ((m : ℝ) * Real.log (m : ℝ))) =
      ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) *
        (∑ m ∈ Finset.Ico (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)),
          (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))) := by
  induction K with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ K ih =>
    have h2le : (2 : ℕ) ≤ Nat.nth Nat.Prime K := by
      have := Nat.add_two_le_nth_prime K
      omega
    have hle : Nat.nth Nat.Prime K ≤ Nat.nth Nat.Prime (K + 1) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ K)
    have hU : Finset.Ico 2 (Nat.nth Nat.Prime (K + 1)) =
        Finset.Ico 2 (Nat.nth Nat.Prime K) ∪
          Finset.Ico (Nat.nth Nat.Prime K) (Nat.nth Nat.Prime (K + 1)) :=
      (Finset.Ico_union_Ico_eq_Ico h2le hle).symm
    have hdisj : Disjoint (Finset.Ico 2 (Nat.nth Nat.Prime K))
        (Finset.Ico (Nat.nth Nat.Prime K) (Nat.nth Nat.Prime (K + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hU, Finset.sum_union hdisj, Finset.sum_range_succ, ← ih]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [pi_on_interval hm.1 hm.2]
    ring

lemma abel_identity (r : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * (r k - r (k + 1))) =
      2 * (∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * r k) +
        (∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * r k) +
          (-1 : ℝ) ^ (K + 1) * ((K : ℝ) * r K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [Finset.sum_range_succ, ih, Nat.cast_succ]
    have hp1 : (-1 : ℝ) ^ (K + 1) = -((-1 : ℝ) ^ K) := by ring
    have hp2 : (-1 : ℝ) ^ (K + 1 + 1) = (-1 : ℝ) ^ K := by ring
    rw [hp1, hp2]
    ring

lemma finite_bridge (r S : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) *
      (S k - ((k : ℝ) + 1) * (r k - r (k + 1)))) +
      (∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * (r k - r (k + 1))) =
    ∑ k ∈ Finset.range K, (-1 : ℝ) ^ (k + 1) * S k := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

-- Source: proofs/Erdos15.erdos_15.R1.H2.R1.lean (merged on main)
lemma r_anti : Antitone (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)⁻¹) := by
  intro a b hab
  have hp : (0 : ℝ) < (Nat.nth Nat.Prime a : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime a).pos
  exact inv_anti₀ hp (by exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime hab)

-- Source: reductions/Erdos15.erdos_15.R2.H2.R1.lean (merged on main)
lemma r_tendsto_zero : Tendsto (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.comp
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).inv_tendsto_atTop

-- Source: proofs/Erdos15.erdos_15.R2.H2.R1.H1.lean (merged on main)
lemma n_mul_r_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) * (Nat.nth Nat.Prime n : ℝ)⁻¹) atTop (𝓝 0) := by
  have hp : Tendsto (fun n => (Nat.nth Nat.Prime n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hu : Tendsto (fun n => (Real.log 4 + 1) / Real.log (Nat.nth Nat.Prime n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hp.eventually (Chebyshev.eventually_primeCounting_le zero_lt_one)] with n hn
  rw [Nat.floor_natCast] at hn
  have h : n ≤ Nat.primeCounting (Nat.nth Nat.Prime n) :=
    (Nat.primeCounting'_nth_eq n).symm.le.trans
      (Nat.monotone_primeCounting' (Nat.le_succ _))
  have hpos : (0 : ℝ) < Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  rw [← div_eq_mul_inv, div_le_iff₀ hpos, div_mul_eq_mul_div]
  exact (Nat.cast_le.mpr h).trans hn

theorem main : H1 → H2 → type_of% @Erdos15.erdos_15 := by
  intro h1 h2
  obtain ⟨l, hl⟩ := h2
  let r : ℕ → ℝ := fun k => (Nat.nth Nat.Prime k : ℝ)⁻¹
  let S : ℕ → ℝ := fun k =>
    ∑ m ∈ Finset.Ico (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1)),
      (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
  have h1u : Summable (fun k => S k - ((k : ℝ) + 1) * (r k - r (k + 1))) := h1
  have hw : Summable (fun k => (-1 : ℝ) ^ (k + 1) *
      (S k - ((k : ℝ) + 1) * (r k - r (k + 1)))) := by
    apply Summable.of_norm
    have hnorm : Summable (fun k => ‖S k - ((k : ℝ) + 1) * (r k - r (k + 1))‖) :=
      summable_norm_iff.mpr h1u
    refine hnorm.congr (fun k => ?_)
    simp [norm_mul, norm_pow]
  have hp_top : Tendsto (fun K : ℕ => Nat.nth Nat.Prime K) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hl' : Tendsto (fun K => ∑ m ∈ Finset.Ico 2 (Nat.nth Nat.Prime K),
      (-1 : ℝ) ^ (Nat.primeCounting m) / ((m : ℝ) * Real.log (m : ℝ))) atTop (𝓝 l) :=
    hl.comp hp_top
  have hw_sum := hw.hasSum.tendsto_sum_nat
  have hc : ∃ c : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * r i) atTop (𝓝 c) := by
    have hanti : Antitone r := r_anti
    have hz : Tendsto r atTop (𝓝 0) := r_tendsto_zero
    exact hanti.tendsto_alternating_series_of_tendsto_zero hz
  obtain ⟨c, hc⟩ := hc
  have hd : Tendsto (fun K : ℕ => (-1 : ℝ) ^ (K + 1) * ((K : ℝ) * r K)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnn := tendsto_zero_iff_norm_tendsto_zero.mp n_mul_r_tendsto_zero
    refine hnn.congr (fun K => ?_)
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rfl
  let A : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * r k
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Tendsto A atTop (𝓝 L) := by
    have hT := (((hl'.sub hw_sum).sub hc).sub hd).div_const 2
    refine ⟨_, hT.congr' ?_⟩
    apply Eventually.of_forall
    intro K
    have e1 := finite_bridge r S K
    have e2 := abel_identity r K
    have e3 := sum_Ico_split_at_primes K
    dsimp only [A, S] at *
    linarith
  refine ⟨L, ?_⟩
  apply hL.congr'
  apply Eventually.of_forall
  intro N
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [r]
  rw [div_eq_mul_inv]

end OMA.R_Erdos15_erdos_15_R3
