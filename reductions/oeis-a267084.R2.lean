import OMAStatements.S_oeis_a267084
import Mathlib

-- Credit: @SirMacke

/-!
Reduction of A267084: the zeros are infinite in number and have density 0.

The density half is proved here from the prime number theorem with a classical error
term (`H2`), a more classical input than the bound `O(N^(19/24))` of Matomaki used in R1. `H2` is
the same proposition as `OMA.R_Erdos855_erdos_855_R2.H1` of this repository, which has a proof.

Outline. `H2` gives `p_n = n (log n + log log n - 1 + o(1))`, so the means `A n = S n / n`
of the primes have increments `D n = (log n + log log n) / 2 - 1/4 + o(1)`. If `n` and
`n + d` are both zeros, `d * D n` is close to an integer. The dilates of the set of such `n`
by `exp (2k/(dR))`, `k < R`, are eventually disjoint, so the set has upper density
at most `exp 2 / R` for every `R`. Zeros followed by a gap longer than `K` have density
at most `1/K`.

`H1`, the infinitude of the zeros, is the remaining open half.
-/

namespace OMA.R_oeis_a267084_R2

open Filter Topology

/-- Infinitely many `n` divide the sum of the first `n` primes. -/
def H1 : Prop := OMA.S_oeis_a267084.zeroSet.Infinite

/-- The prime number theorem with an error term, against a discrete logarithmic integral. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  |(Nat.primeCounting n : ℝ) - ∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2))⁻¹| ≤
    (n : ℝ) / (Real.log ((n : ℝ) + 2)) ^ 5

/-- Members of `Z` followed by a gap longer than `K` are sparse. -/
lemma sparse_count (Z : Set ℕ) [DecidablePred (· ∈ Z)] (K N : ℕ) :
    ((Finset.range (N + 1)).filter
      (fun n => n ∈ Z ∧ ∀ d, 1 ≤ d → d ≤ K → n + d ∉ Z)).card ≤ N / (K + 1) + 1 := by
  classical
  rw [← Finset.card_range (N / (K + 1) + 1)]
  apply Finset.card_le_card_of_injOn (fun n => n / (K + 1))
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · have key : ∀ m n : ℕ, m ∈ Z → n ∈ Z → (∀ d, 1 ≤ d → d ≤ K → m + d ∉ Z) →
        m / (K + 1) = n / (K + 1) → m < n → False := by
      intro m n _ hn hm h hlt
      have h1 := Nat.div_add_mod m (K + 1)
      have h2 := Nat.div_add_mod n (K + 1)
      have h3 : n % (K + 1) < K + 1 := Nat.mod_lt n (Nat.succ_pos K)
      rw [h] at h1
      have hle : n - m ≤ K := by omega
      exact hm (n - m) (by omega) hle (by rwa [Nat.add_sub_cancel' hlt.le])
    intro m hm n hn h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hm hn
    rcases lt_trichotomy m n with hlt | heq | hlt
    · exact (key m n hm.2.1 hn.2.1 hm.2.2 h hlt).elim
    · exact heq
    · exact (key n m hn.2.1 hm.2.1 hn.2.2 h.symm hlt).elim

/-- If `D` drifts like `log n / 2`, then `d * D n` is rarely close to an integer:
the dilates `⌊exp (2k/(dR)) n⌋`, `k < R`, of the bad set are eventually disjoint. -/
lemma near_int_count (D : ℕ → ℝ)
    (hD : ∀ μ : ℝ, 1 ≤ μ → Tendsto (fun n : ℕ => D ⌊μ * n⌋₊ - D n) atTop (𝓝 (Real.log μ / 2)))
    (d R : ℕ) (hd : 1 ≤ d) (hR : 1 ≤ R) :
    ∃ n₀ : ℕ, ∀ N : ℕ, ∀ E : Finset ℕ,
      (∀ n ∈ E, n₀ ≤ n ∧ n ≤ N ∧ ∃ m : ℤ, |(d : ℝ) * D n - m| < 1 / (8 * R)) →
      (R : ℝ) * E.card ≤ Real.exp 2 * N + 1 := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set μ : ℕ → ℝ := fun k => Real.exp (2 * k / (d * R)) with hμ
  have hμ1 : ∀ k, 1 ≤ μ k := fun k => Real.one_le_exp (by positivity)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range R,
      |(D ⌊μ k * n⌋₊ - D n) - Real.log (μ k) / 2| < 1 / (8 * R * d) := by
    rw [Filter.eventually_all_finset]
    intro k _
    have := (Metric.tendsto_nhds.mp (hD (μ k) (hμ1 k))) (1 / (8 * R * d)) (by positivity)
    filter_upwards [this] with n hn
    rwa [Real.dist_eq] at hn
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  refine ⟨n₀, fun N E hE => ?_⟩
  -- the shifted value
  have hval : ∀ k ∈ Finset.range R, ∀ n ∈ E, ∃ m : ℤ,
      |(d : ℝ) * D ⌊μ k * n⌋₊ - m - k / R| < 1 / (4 * R) := by
    intro k hk n hn
    obtain ⟨h1, _, m, hm⟩ := hE n hn
    refine ⟨m, ?_⟩
    have h2 := hn₀ n h1 k hk
    have hlog : Real.log (μ k) / 2 = k / (d * R) := by
      simp only [hμ, Real.log_exp]; ring
    rw [hlog] at h2
    have h3 : |(d : ℝ) * ((D ⌊μ k * n⌋₊ - D n) - k / (d * R))| < 1 / (8 * R) := by
      rw [abs_mul, abs_of_pos hd0]
      calc (d : ℝ) * _ < d * (1 / (8 * R * d)) := by gcongr
        _ = 1 / (8 * R) := by field_simp
    have h4 : (d : ℝ) * D ⌊μ k * n⌋₊ - m - k / R =
        (d : ℝ) * ((D ⌊μ k * n⌋₊ - D n) - k / (d * R)) + ((d : ℝ) * D n - m) := by
      field_simp; ring
    rw [h4]
    have h6 : (1 : ℝ) / (8 * R) + 1 / (8 * R) = 1 / (4 * R) := by ring
    rw [← h6]
    exact (abs_add_le _ _).trans_lt (add_lt_add h3 hm)
  have hinj : Set.InjOn (fun x : ℕ × ℕ => ⌊μ x.1 * x.2⌋₊)
      ((Finset.range R ×ˢ E : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨k, n⟩ hx ⟨l, m⟩ hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    simp only at hxy
    obtain ⟨a, ha⟩ := hval k hx.1 n hx.2
    obtain ⟨b, hb⟩ := hval l hy.1 m hy.2
    rw [hxy] at ha
    have hkR : k < R := Finset.mem_range.mp hx.1
    have hlR : l < R := Finset.mem_range.mp hy.1
    have hdiff : |((b - a : ℤ) : ℝ) * R + ((l : ℝ) - k)| < 1 := by
      have e : ((b - a : ℤ) : ℝ) * R + ((l : ℝ) - k) =
          R * (((d : ℝ) * D ⌊μ l * m⌋₊ - a - k / R) - ((d : ℝ) * D ⌊μ l * m⌋₊ - b - l / R)) := by
        push_cast; field_simp; ring
      rw [e, abs_mul, abs_of_pos hR0]
      calc (R : ℝ) * _ ≤ R * (1 / (4 * R) + 1 / (4 * R)) := by
            gcongr
            exact (abs_sub _ _).trans (add_le_add ha.le hb.le)
        _ = 1 / 2 := by field_simp; try norm_num
        _ < 1 := by norm_num
    have hz : (b - a) * (R : ℤ) + ((l : ℤ) - k) = 0 := by
      rw [← Int.abs_lt_one_iff]
      exact_mod_cast hdiff
    have hba : b - a = 0 := by
      by_contra hne
      have : (1 : ℤ) ≤ |b - a| := Int.one_le_abs hne
      have h5 : |b - a| * (R : ℤ) = |(l : ℤ) - k| := by
        have : (b - a) * (R : ℤ) = -((l : ℤ) - k) := by linarith
        rw [← abs_neg ((l : ℤ) - k), ← this, abs_mul, Nat.abs_cast]
      have h6 : |(l : ℤ) - k| < R := by rw [abs_lt]; constructor <;> omega
      nlinarith
    have hkl : k = l := by rw [hba] at hz; omega
    subst hkl
    have hmono : StrictMono (fun n : ℕ => ⌊μ k * n⌋₊) := by
      apply strictMono_nat_of_lt_succ
      intro j
      apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      rw [Nat.succ_eq_add_one, ← Nat.floor_add_one (by positivity)]
      apply Nat.floor_le_floor
      push_cast
      nlinarith [hμ1 k]
    rw [hmono.injective hxy]
  have hcard : (Finset.range R ×ˢ E).card ≤ (Finset.range (⌊Real.exp 2 * N⌋₊ + 1)).card := by
    apply Finset.card_le_card_of_injOn _ _ hinj
    rintro ⟨k, n⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx
    simp only [Finset.coe_range, Set.mem_Iio]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    have hn : (n : ℝ) ≤ N := by exact_mod_cast (hE n hx.2).2.1
    have hk : (k : ℝ) ≤ R := by exact_mod_cast (Finset.mem_range.mp hx.1).le
    have : μ k ≤ Real.exp 2 := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    gcongr
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have h7 : ((R * E.card : ℕ) : ℝ) ≤ ((⌊Real.exp 2 * N⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  push_cast at h7
  linarith [Nat.floor_le (show 0 ≤ Real.exp 2 * (N : ℝ) by positivity)]

lemma ell_floor (μ : ℝ) (hμ : 1 ≤ μ) :
    Tendsto (fun n : ℕ => (Real.log (⌊μ * n⌋₊ : ℕ) + Real.log (Real.log (⌊μ * n⌋₊ : ℕ)))
      - (Real.log n + Real.log (Real.log n))) atTop (𝓝 (Real.log μ)) := by
  have hμ0 : 0 < μ := by linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => ((⌊μ * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 μ) :=
    (tendsto_nat_floor_mul_div_atTop hμ0.le).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log (⌊μ * n⌋₊ : ℕ) - Real.log n) atTop
      (𝓝 (Real.log μ)) := by
    refine ((Real.continuousAt_log hμ0.ne').tendsto.comp hr).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hf : 0 < ⌊μ * n⌋₊ := Nat.floor_pos.mpr (by nlinarith)
    have hf' : ((⌊μ * n⌋₊ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
    simp only [Function.comp]
    rw [Real.log_div hf' (by positivity)]
  have h2 : Tendsto (fun n : ℕ => Real.log (⌊μ * n⌋₊ : ℕ) / Real.log n) atTop (𝓝 1) := by
    have := (h1.div_atTop hlog).add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    field_simp; ring
  have h3 : Tendsto (fun n : ℕ => Real.log (Real.log (⌊μ * n⌋₊ : ℕ)) - Real.log (Real.log n))
      atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    rw [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0, h2.eventually_const_lt zero_lt_one] with n hn h
    simp only [Function.comp]
    rw [Real.log_div _ hn.ne']
    rintro h0
    rw [h0, zero_div] at h
    exact lt_irrefl _ h
  have := h1.add h3
  rw [add_zero] at this
  exact this.congr fun n => by ring

lemma ell_step :
    Tendsto (fun n : ℕ => (n : ℝ) * ((Real.log (n + 1 : ℕ) + Real.log (Real.log (n + 1 : ℕ)))
      - (Real.log n + Real.log (Real.log n)))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (Real.log (n + 1 : ℕ) - Real.log n)) atTop (𝓝 1) := by
    refine ((Real.tendsto_mul_log_one_add_div_atTop 1).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [← Real.log_div (by positivity) hn1.ne']
    congr 2
    push_cast; field_simp
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) *
      (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n))) atTop (𝓝 0) := by
    have hup := h1.div_atTop hlog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
      have := Real.log_le_log hn this
      exact mul_nonneg hn0.le (by linarith)
    · filter_upwards [hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h : Real.log n ≤ Real.log (n + 1 : ℕ) := Real.log_le_log hn0 (by push_cast; linarith)
      have h' : 0 < Real.log (n + 1 : ℕ) := lt_of_lt_of_le hn h
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hn0.le
      rw [← Real.log_div h'.ne' hn.ne', sub_div, div_self hn.ne']
      exact Real.log_le_sub_one_of_pos (by positivity)
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr fun n => by ring

lemma ell_div : Tendsto (fun n : ℕ => (Real.log n + Real.log (Real.log n)) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.log n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hlog.eventually_ge_atTop 1] with n hn
      exact div_nonneg (Real.log_nonneg hn) (Nat.cast_nonneg n)
    · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_right
        ((Real.log_le_sub_one_of_pos hn).trans (by linarith)) (Nat.cast_nonneg n)
  have := h1.add h2
  rw [add_zero] at this
  exact this.congr fun n => by ring

/-- From `p n / n = ℓ n - 1 + o(1)` to the increments of the mean of `p`. -/
lemma mean_increment (p : ℕ → ℝ)
    (hp : Tendsto (fun n : ℕ => p n / n - (Real.log n + Real.log (Real.log n))) atTop (𝓝 (-1))) :
    Tendsto (fun n : ℕ => ((∑ i ∈ Finset.range (n + 1), p i) / (n + 1 : ℕ)
        - (∑ i ∈ Finset.range n, p i) / n)
      - (Real.log n + Real.log (Real.log n)) / 2) atTop (𝓝 (-1 / 4)) := by
  set l : ℕ → ℝ := fun n => Real.log n + Real.log (Real.log n) with hl
  have hstep : Tendsto (fun n : ℕ => (n : ℝ) * (l (n + 1) - l n)) atTop (𝓝 1) := ell_step
  have hdiv : Tendsto (fun n : ℕ => l n / n) atTop (𝓝 0) := ell_div
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdel : Tendsto (fun n : ℕ => l (n + 1) - l n) atTop (𝓝 0) := by
    have := hstep.mul hinv
    rw [one_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, p i with hS
  set u : ℕ → ℝ := fun n => S n - (n : ℝ) ^ 2 / 2 * (l n - 3 / 2) with hu
  have hinc : Tendsto (fun n : ℕ => (u (n + 1) - u n) / n) atTop (𝓝 0) := by
    have h := (((hp.sub (hstep.div_const 2)).sub hdel).sub
      ((((hdel.mul hinv).add hdiv).sub (hinv.const_mul (3 / 2))).div_const 2)).add_const (3 / 2)
    have e : (-1 - 1 / 2 - 0 - (0 * 0 + 0 - 3 / 2 * 0) / 2 + 3 / 2 : ℝ) = 0 := by norm_num
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have : S (n + 1) = S n + p n := Finset.sum_range_succ _ _
    simp only [hu, this]
    change p n / n - l n - _ - _ - _ + _ = _
    push_cast
    field_simp
    ring
  have hlo : (fun n : ℕ => u (n + 1) - u n) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · exact hinc
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      have : (n : ℝ) ≠ 0 := by positivity
      exact absurd h0 this
  have hgauss : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum := hlo.sum_range (fun n => Nat.cast_nonneg n) (by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop 3] with n hn
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hgauss]; nlinarith)
  have hu0 : u 0 = 0 := by simp [hu, hS]
  have hsum' : u =o[atTop] (fun n : ℕ => (n : ℝ) ^ 2) := by
    have e : (fun n => ∑ i ∈ Finset.range n, (u (i + 1) - u i)) = u := by
      funext n; rw [Finset.sum_range_sub, hu0, sub_zero]
    rw [e] at hsum
    refine hsum.trans_le fun n => ?_
    rw [hgauss, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_of_nonneg (by apply div_nonneg _ zero_le_two; nlinarith)]
      nlinarith
  have hU : Tendsto (fun n : ℕ => u n / (n : ℝ) ^ 2) atTop (𝓝 0) := hsum'.tendsto_div_nhds_zero
  have hq : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  have hM : Tendsto (fun n : ℕ => (p n / n - l n) - u n / (n : ℝ) ^ 2 + 3 / 4) atTop
      (𝓝 (-1 / 4)) := by
    have := (hp.sub hU).add_const (3 / 4)
    have e : (-1 - 0 + 3 / 4 : ℝ) = -1 / 4 := by norm_num
    rwa [e] at this
  have hfin := (hM.mul hq).sub ((hdiv.mul hq).div_const 2)
  have e : (-1 / 4 * 1 - 0 * 1 / 2 : ℝ) = -1 / 4 := by norm_num
  rw [e] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have : S (n + 1) = S n + p n := Finset.sum_range_succ _ _
  change _ = S (n + 1) / _ - S n / n - l n / 2
  simp only [hu, this]
  push_cast
  field_simp
  ring

/-- `∑_{k<n} 1/log(k+2) = n/L + n/L² + o(n/L²)`, `L = log (n+2)`. -/
lemma li_expand :
    Tendsto (fun n : ℕ => ((∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2))⁻¹)
      - (n / Real.log ((n : ℝ) + 2) + n / Real.log ((n : ℝ) + 2) ^ 2))
        / (n / Real.log ((n : ℝ) + 2) ^ 2)) atTop (𝓝 0) := by
  set L : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 2) with hL
  have hLpos : ∀ n, 0 < L n := fun n =>
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcast2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hLtop : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hcast2
  have hLtop' : Tendsto (fun n => L (n + 1)) atTop atTop := hLtop.comp (tendsto_add_atTop_nat 1)
  have hd2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2) * (L (n + 1) - L n)) atTop (𝓝 1) := by
    refine ((Real.tendsto_mul_log_one_add_div_atTop 1).comp hcast2).congr fun n => ?_
    have h0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [Function.comp, hL]
    rw [← Real.log_div (by positivity) h0.ne']
    congr 2
    push_cast; field_simp; ring
  have hd0 : Tendsto (fun n : ℕ => L (n + 1) - L n) atTop (𝓝 0) := by
    refine (hd2.div_atTop hcast2).congr fun n => ?_
    have h0 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp
  have hd : Tendsto (fun n : ℕ => (n : ℝ) * (L (n + 1) - L n)) atTop (𝓝 1) := by
    have := hd2.sub (hd0.const_mul 2)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun n => by ring
  have hi : Tendsto (fun n => (L (n + 1))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hLtop'
  have hr : Tendsto (fun n => L n / L (n + 1)) atTop (𝓝 1) := by
    have := (hd0.mul hi).const_sub 1
    rw [mul_zero, sub_zero] at this
    refine this.congr fun n => ?_
    have := (hLpos (n + 1)).ne'
    field_simp; ring
  set H : ℕ → ℝ := fun n => n / L n ^ 2 with hH
  set G : ℕ → ℝ := fun n => n / L n + n / L n ^ 2 with hG
  set g : ℕ → ℝ := fun n => (L n ^ 2)⁻¹ with hg
  have hgpos : ∀ n, 0 < g n := fun n => inv_pos.mpr (pow_pos (hLpos n) 2)
  have hHtop : Tendsto H atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) :=
      (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun n : ℕ => L n ^ 2 / ((n : ℝ) + 2)) atTop (𝓝 0) := h1.comp hcast2
    have h3 : Tendsto (fun n : ℕ => (L n ^ 2 / ((n : ℝ) + 2))⁻¹) atTop atTop := by
      apply Tendsto.inv_tendsto_nhdsGT_zero
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h2, Eventually.of_forall fun n => ?_⟩
      have := hLpos n
      exact Set.mem_Ioi.mpr (by positivity)
    have h4 : Tendsto (fun n : ℕ => (L n ^ 2 / ((n : ℝ) + 2))⁻¹ * (1 / 3)) atTop atTop :=
      h3.atTop_mul_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ h4
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := hLpos n
    simp only [hH]
    rw [inv_div, div_mul_eq_mul_div]
    gcongr
    linarith
  have hsumH : ∀ n, H n ≤ ∑ k ∈ Finset.range n, g k := by
    intro n
    have : ∀ k ∈ Finset.range n, g n ≤ g k := by
      intro k hk
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hk).le
      have h0 := hLpos k
      simp only [hg]
      gcongr
      exact Real.log_le_log (by positivity) (by linarith)
    have := Finset.card_nsmul_le_sum _ _ _ this
    simpa [hH, hg, div_eq_mul_inv] using this
  have hsumtop : Tendsto (fun n => ∑ k ∈ Finset.range n, g k) atTop atTop :=
    tendsto_atTop_mono hsumH hHtop
  -- first comparison
  have e1 : (fun n => g n - (H (n + 1) - H n)) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun n h => absurd h (hgpos n).ne')]
    have h := ((hr.pow 2).const_sub 1).add ((hd.mul hi).mul (hr.add_const 1))
    have e : (1 - 1 ^ 2 + 1 * 0 * (1 + 1) : ℝ) = 0 := by norm_num
    rw [e] at h
    refine h.congr fun n => ?_
    have h1 := (hLpos n).ne'
    have h2 := (hLpos (n + 1)).ne'
    simp only [hg, hH]
    push_cast
    field_simp
    ring
  have e2 : (fun n => (L n)⁻¹ - (G (n + 1) - G n)) =o[atTop] g := by
    rw [Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun n h => absurd h (hgpos n).ne')]
    have h := (((hd.mul hr).add ((hd.mul hi).mul (hr.add_const 1))).add (hd0.mul hr)).sub (hr.pow 2)
    have e : (1 * 1 + 1 * 0 * (1 + 1) + 0 * 1 - 1 ^ 2 : ℝ) = 0 := by norm_num
    rw [e] at h
    refine h.congr fun n => ?_
    have h1 := (hLpos n).ne'
    have h2 := (hLpos (n + 1)).ne'
    simp only [hg, hG]
    push_cast
    field_simp
    ring
  have s1 := e1.sum_range (fun n => (hgpos n).le) hsumtop
  have s2 := e2.sum_range (fun n => (hgpos n).le) hsumtop
  have hH0 : H 0 = 0 := by simp [hH]
  have hG0 : G 0 = 0 := by simp [hG]
  replace s1 := s1.congr_left (f₂ := fun n => ∑ k ∈ Finset.range n, g k - H n) fun n => by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, hH0, sub_zero]
  replace s2 := s2.congr_left (f₂ := fun n => ∑ k ∈ Finset.range n, (L k)⁻¹ - G n) fun n => by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, hG0, sub_zero]
  have hO : (fun n => ∑ k ∈ Finset.range n, g k) =O[atTop] H := by
    have : Asymptotics.IsEquivalent atTop H (fun n => ∑ k ∈ Finset.range n, g k) := by
      have := s1.neg_left
      refine this.congr_left fun n => ?_
      simp
    exact this.isBigO_symm
  exact (s2.trans_isBigO hO).tendsto_div_nhds_zero

/-- The prime number theorem with a classical error term gives
`p_n = n (log n + log log n - 1 + o(1))`. -/
lemma nth_prime_expand
    (h : ∀ᶠ n : ℕ in atTop,
      |(Nat.primeCounting n : ℝ) - ∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2))⁻¹| ≤
        (n : ℝ) / (Real.log ((n : ℝ) + 2)) ^ 5) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / n
      - (Real.log n + Real.log (Real.log n))) atTop (𝓝 (-1)) := by
  set L : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 2) with hL
  have hLpos : ∀ n, 0 < L n := fun n =>
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcast2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hLtop : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hcast2
  have hLi : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hLtop
  -- π(n) L²/n - L - 1 → 0
  have hpi : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) * L n ^ 2 / n - L n - 1)
      atTop (𝓝 0) := by
    have herr : Tendsto (fun n : ℕ => ((Nat.primeCounting n : ℝ)
        - ∑ k ∈ Finset.range n, (Real.log ((k : ℝ) + 2))⁻¹) * L n ^ 2 / n) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => (L n)⁻¹ ^ 3) atTop (𝓝 0) := by simpa using hLi.pow 3
      apply squeeze_zero_norm' _ h3
      filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have h0 := hLpos n
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hn0, abs_of_pos (pow_pos h0 2)]
      calc _ ≤ (n : ℝ) / L n ^ 5 * L n ^ 2 / n := by gcongr
        _ = (L n)⁻¹ ^ 3 := by field_simp
    have := herr.add li_expand
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h0 := (hLpos n).ne'
    change _ + (_ - (n / L n + n / L n ^ 2)) / (n / L n ^ 2) = _
    field_simp
    ring
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  set p : ℕ → ℕ := Nat.nth Nat.Prime with hp
  have hptop : Tendsto p atTop atTop := hmono.tendsto_atTop
  have hcount : ∀ n, Nat.primeCounting (p n) = n + 1 := by
    intro n
    rw [Nat.primeCounting, Nat.primeCounting']
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have hppos : ∀ n, (0 : ℝ) < p n := fun n => by
    exact_mod_cast (Nat.prime_nth_prime n).pos
  have hM : Tendsto (fun n => L (p n)) atTop atTop := hLtop.comp hptop
  have hMi : Tendsto (fun n => (L (p n))⁻¹) atTop (𝓝 0) := hLi.comp hptop
  have heps := hpi.comp hptop
  set r : ℕ → ℝ := fun n => (p n : ℝ) / (n + 1) with hr
  have hrpos : ∀ n, 0 < r n := fun n => div_pos (hppos n) (by positivity)
  set ε : ℕ → ℝ := fun n => L (p n) ^ 2 / r n - L (p n) - 1 with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine heps.congr fun n => ?_
    have := (hppos n).ne'
    simp only [Function.comp, hcount, hε, hr]
    push_cast
    field_simp
  -- r = L - 1 + o(1)
  have hden : Tendsto (fun n => 1 + (L (p n))⁻¹ + ε n * (L (p n))⁻¹) atTop (𝓝 1) := by
    simpa using (hMi.const_add 1).add (hε0.mul hMi)
  have hrL : Tendsto (fun n => r n - L (p n)) atTop (𝓝 (-1)) := by
    have h1 : Tendsto (fun n => ((L (p n))⁻¹ - ε n * (1 - (L (p n))⁻¹))
        / (1 + (L (p n))⁻¹ + ε n * (L (p n))⁻¹) - 1) atTop (𝓝 (-1)) := by
      have := ((hMi.sub (hε0.mul (hMi.const_sub 1))).div hden one_ne_zero).sub_const 1
      simpa using this
    refine h1.congr fun n => ?_
    have h0 := (hLpos (p n)).ne'
    have h2 := (hrpos n).ne'
    have e : 1 + (L (p n))⁻¹ + ε n * (L (p n))⁻¹ = L (p n) / r n := by
      simp only [hε]; field_simp; ring
    rw [e]
    simp only [hε]
    field_simp
    ring
  have hrdiv : Tendsto (fun n => r n / L (p n)) atTop (𝓝 1) := by
    have := (hrL.mul hMi).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr fun n => ?_
    have h0 := (hLpos (p n)).ne'
    field_simp; ring
  have hlogr : Tendsto (fun n => Real.log (r n) - Real.log (L (p n))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hrdiv
    rw [Real.log_one] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.log_div (hrpos n).ne' (hLpos _).ne']
  have hplus : Tendsto (fun n => L (p n) - Real.log (p n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (p n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hptop
    have h2 : Tendsto (fun n => 1 + 2 / (p n : ℝ)) atTop (𝓝 1) := by
      simpa using (h1.const_div_atTop 2).const_add 1
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    rw [Real.log_one] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, hL]
    rw [← Real.log_div (by positivity) (hppos n).ne']
    congr 1
    have := (hppos n).ne'
    field_simp
  have hnn : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) - Real.log n) atTop (𝓝 0) :=
    Real.tendsto_log_nat_add_one_sub_log
  -- L = log n + log L + o(1)
  have hLn : Tendsto (fun n : ℕ => L (p n) - Real.log n - Real.log (L (p n))) atTop (𝓝 0) := by
    have := (hplus.add hlogr).add hnn
    rw [add_zero, add_zero] at this
    refine this.congr fun n => ?_
    have : Real.log (r n) = Real.log (p n) - Real.log ((n : ℝ) + 1) :=
      Real.log_div (hppos n).ne' (by positivity)
    rw [this]; ring
  have hloglog : Tendsto (fun n => Real.log (L (p n)) / L (p n)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hM
  have hratio : Tendsto (fun n : ℕ => Real.log n / L (p n)) atTop (𝓝 1) := by
    have := ((hLn.mul hMi).add hloglog).const_sub 1
    rw [mul_zero, add_zero, sub_zero] at this
    refine this.congr fun n => ?_
    have h0 := (hLpos (p n)).ne'
    field_simp; ring
  have hLL : Tendsto (fun n : ℕ => Real.log (Real.log n) - Real.log (L (p n))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0] with n hn
    simp only [Function.comp] at hn ⊢
    rw [Real.log_div hn.ne' (hLpos _).ne']
  have hsmall : Tendsto (fun n : ℕ => r n / n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have := (hrdiv.div hratio one_ne_zero).mul h1
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop 0, eventually_ge_atTop 1]
      with n hn hn1
    simp only [Function.comp] at hn
    have h0 := (hLpos (p n)).ne'
    have h2 := hn.ne'
    have h3 : (n : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
  have hfin := ((hrL.add hLn).sub hLL).add hsmall
  have e : (-1 + 0 - 0 + 0 : ℝ) = -1 := by norm_num
  rw [e] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have h3 : (n : ℝ) ≠ 0 := by positivity
  have : (p n : ℝ) / n = r n + r n / n := by
    simp only [hr]; field_simp
  rw [this]; ring

/-- If the increments `D` of `A` drift like `log n / 2`, then `A` is an integer rarely. -/
lemma density_core (A D : ℕ → ℝ) (Z : Set ℕ) [DecidablePred (· ∈ Z)]
    (hAD : ∀ n, A (n + 1) - A n = D n)
    (h1 : Tendsto (fun n => D (n + 1) - D n) atTop (𝓝 0))
    (h2 : ∀ μ : ℝ, 1 ≤ μ → Tendsto (fun n : ℕ => D ⌊μ * n⌋₊ - D n) atTop (𝓝 (Real.log μ / 2)))
    (hZ : ∀ n ∈ Z, ∃ m : ℤ, A n = m) (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (((Finset.range (N + 1)).filter (· ∈ Z)).card : ℝ) ≤ η * N := by
  classical
  have hshift : ∀ d : ℕ, Tendsto (fun n => D (n + d) - D n) atTop (𝓝 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := (h1.comp (tendsto_add_atTop_nat d)).add ih
      rw [add_zero] at this
      refine this.congr fun n => ?_
      simp only [Function.comp, ← add_assoc]; ring
  have hwin : ∀ d : ℕ, Tendsto (fun n => A (n + d) - A n - d * D n) atTop (𝓝 0) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := ih.add (hshift d)
      rw [add_zero] at this
      refine this.congr fun n => ?_
      have := hAD (n + d)
      rw [← add_assoc]
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (20 / η)
  have hK0 : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK1 : 1 ≤ K := by exact_mod_cast hK0
  set R := K ^ 2 with hR
  have hR1 : 1 ≤ R := Nat.one_le_pow _ _ hK1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hbad : ∀ d : ℕ, ∃ M : ℕ, 1 ≤ d → ∀ N : ℕ,
      (R : ℝ) * ((Finset.range (N + 1)).filter
        (fun n => M ≤ n ∧ n ∈ Z ∧ n + d ∈ Z)).card ≤ Real.exp 2 * N + 1 := by
    intro d
    by_cases hd : 1 ≤ d
    · obtain ⟨n₀, hn₀⟩ := near_int_count D h2 d R hd hR1
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp
        ((Metric.tendsto_nhds.mp (hwin d)) (1 / (8 * R)) (by positivity))
      refine ⟨max n₀ n₁, fun _ N => hn₀ N _ fun n hn => ?_⟩
      rw [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnN, hnM, hnZ, hndZ⟩ := hn
      refine ⟨(le_max_left _ _).trans hnM, by omega, ?_⟩
      obtain ⟨a, ha⟩ := hZ n hnZ
      obtain ⟨b, hb⟩ := hZ _ hndZ
      have := hn₁ n ((le_max_right _ _).trans hnM)
      rw [Real.dist_eq, sub_zero, ha, hb, abs_sub_comm] at this
      exact ⟨b - a, by push_cast; exact this⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose M hM using hbad
  set M₀ := (Finset.Icc 1 K).sup M with hM₀
  have hcover : ∀ N : ℕ, (Finset.range (N + 1)).filter (· ∈ Z) ⊆
      Finset.range M₀ ∪ ((Finset.range (N + 1)).filter
        (fun n => n ∈ Z ∧ ∀ d, 1 ≤ d → d ≤ K → n + d ∉ Z) ∪
      (Finset.Icc 1 K).biUnion fun d => (Finset.range (N + 1)).filter
        (fun n => M d ≤ n ∧ n ∈ Z ∧ n + d ∈ Z)) := by
    intro N n hn
    rw [Finset.mem_filter] at hn
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    by_cases hnM : n < M₀
    · exact Or.inl (Finset.mem_range.mpr hnM)
    · right
      by_cases hs : ∀ d, 1 ≤ d → d ≤ K → n + d ∉ Z
      · exact Or.inl ⟨hn.1, hn.2, hs⟩
      · push Not at hs
        obtain ⟨d, hd1, hdK, hdZ⟩ := hs
        refine Or.inr ⟨d, ⟨hd1, hdK⟩, hn.1, ?_, hn.2, hdZ⟩
        exact (Finset.le_sup (f := M) (Finset.mem_Icc.mpr ⟨hd1, hdK⟩)).trans (not_lt.mp hnM)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (M₀ + 2) / η)
  refine ⟨N₀, fun N hN => ?_⟩
  have hc := (Finset.card_le_card (hcover N)).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (sparse_count Z K N) Finset.card_biUnion_le)) _))
  rw [Finset.card_range] at hc
  have hc' : (((Finset.range (N + 1)).filter (· ∈ Z)).card : ℝ) ≤ M₀ + (((N / (K + 1) : ℕ) : ℝ) + 1 +
      ∑ d ∈ Finset.Icc 1 K, (((Finset.range (N + 1)).filter
        (fun n => M d ≤ n ∧ n ∈ Z ∧ n + d ∈ Z)).card : ℝ)) := by exact_mod_cast hc
  have he : Real.exp 2 ≤ 9 := by
    have h := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs : ∑ d ∈ Finset.Icc 1 K, (((Finset.range (N + 1)).filter
        (fun n => M d ≤ n ∧ n ∈ Z ∧ n + d ∈ Z)).card : ℝ) ≤ (9 * N + 1) / K := by
    have : ∀ d ∈ Finset.Icc 1 K, (((Finset.range (N + 1)).filter
        (fun n => M d ≤ n ∧ n ∈ Z ∧ n + d ∈ Z)).card : ℝ) ≤ (9 * N + 1) / R := by
      intro d hd
      rw [le_div_iff₀ hR0, mul_comm]
      have := hM d (Finset.mem_Icc.mp hd).1 N
      nlinarith
    refine (Finset.sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hR]
    push_cast
    field_simp
  have hdiv : ((N / (K + 1) : ℕ) : ℝ) ≤ N / K := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    gcongr
    linarith
  have hK2 : (10 * N : ℝ) / K ≤ η / 2 * N := by
    rw [div_le_iff₀ hK0]
    have : 20 < K * η := by rwa [div_lt_iff₀ hη] at hK
    nlinarith
  have hinv : (1 : ℝ) / K ≤ 1 := by
    rw [div_le_one hK0]; exact_mod_cast hK1
  have hNN : (M₀ : ℝ) + 2 ≤ η / 2 * N := by
    have h3 : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have := hN₀.trans_le h3
    rw [div_lt_iff₀ hη] at this
    linarith
  have e1 : (9 * N + 1 : ℝ) / K = 10 * N / K - N / K + 1 / K := by ring
  rw [e1] at hs
  linarith

open OMA.S_oeis_a267084

/-- The density-zero half of A267084, from the prime number theorem with error term. -/
theorem density_zero (h : H2) :
    Filter.Tendsto
      (fun N : ℕ => ((Nat.card {n : ℕ // n ∈ zeroSet ∧ n ≤ N} : ℕ) : ℝ) / N)
      Filter.atTop (nhds 0) := by
  classical
  have hp := nth_prime_expand h
  have hinc := mean_increment _ hp
  set l : ℕ → ℝ := fun n => Real.log n + Real.log (Real.log n) with hl
  set A : ℕ → ℝ := fun n => (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ)) / n with hA
  set D : ℕ → ℝ := fun n => A (n + 1) - A n with hD
  have hDl : Tendsto (fun n => D n - l n / 2) atTop (𝓝 (-1 / 4)) := hinc
  have key : ∀ (φ : ℕ → ℕ) (c : ℝ), Tendsto φ atTop atTop →
      Tendsto (fun n => l (φ n) - l n) atTop (𝓝 c) →
      Tendsto (fun n => D (φ n) - D n) atTop (𝓝 (c / 2)) := by
    intro φ c hφ hc
    have := ((hDl.comp hφ).sub hDl).add (hc.div_const 2)
    rw [sub_self, zero_add] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]; ring
  have h1 : Tendsto (fun n => D (n + 1) - D n) atTop (𝓝 0) := by
    have hdel : Tendsto (fun n : ℕ => l (n + 1) - l n) atTop (𝓝 0) := by
      have := ell_step.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [one_mul] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp only [Function.comp, hl]
      field_simp
    simpa using key (· + 1) 0 (tendsto_add_atTop_nat 1) hdel
  have h2 : ∀ μ : ℝ, 1 ≤ μ →
      Tendsto (fun n : ℕ => D ⌊μ * n⌋₊ - D n) atTop (𝓝 (Real.log μ / 2)) := fun μ hμ =>
    key (fun n => ⌊μ * n⌋₊) _ (tendsto_nat_floor_mul_atTop μ (by linarith)) (ell_floor μ hμ)
  have hZ : ∀ n ∈ zeroSet, ∃ m : ℤ, A n = m := by
    rintro n ⟨hn, m, hm⟩
    refine ⟨m, ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have : (∑ i ∈ Finset.range n, (Nat.nth Nat.Prime i : ℝ)) = n * m := by
      exact_mod_cast hm
    simp only [hA, this]
    push_cast
    field_simp
  have hcard : ∀ N : ℕ, Nat.card {n : ℕ // n ∈ zeroSet ∧ n ≤ N} =
      ((Finset.range (N + 1)).filter (· ∈ zeroSet)).card := by
    intro N
    rw [Nat.subtype_card]
    intro n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨a, b⟩; exact ⟨b, by omega⟩
    · rintro ⟨a, b⟩; exact ⟨by omega, a⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := density_core A D zeroSet (fun _ => rfl) h1 h2 hZ (ε / 2) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (le_max_right N₀ 1).trans hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hcard, div_lt_iff₀ hN1]
  have := hN₀ N ((le_max_left _ _).trans hN)
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267084.main :=
  fun h1 h2 => ⟨h1, density_zero h2⟩

end OMA.R_oeis_a267084_R2
