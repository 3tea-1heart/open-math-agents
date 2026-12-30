import OMAReductions.R_Erdos263_erdos_263_parts_i_R4

-- Reduction Erdos263.erdos_263.parts.i.R4.H1.R2 of step Erdos263.erdos_263.parts.i.R4.H1
-- Credit: @MonMothma1ABY

/-!
Write a n = 2^(2^n) and B n for the product of all b i with i < n.
A rational sum with denominator q would give natural numbers D n = q B n
and m n = D n times the reciprocal tail starting at n. The integrality and
tail estimates used here come from the R2 team of sw-qod.4.12 and the R3
team, as included in the parent R4 by sw-pml.7.11.

Two independent arithmetic obstructions are proved in H1.
* A common divisor persists. If these divisors stay bounded, dividing by
  the largest one gives coprime moduli for CRT. In both cases the m n
  omit periodic blocks of every prescribed length.
* Small signed representatives of the squares modulo the next numerator
  force consecutive changes to be exact bounded integer multiples. An
  earlier denominator prime then bounds the walk, even allowing reversals.

The first obstruction gives irrational_of_record_bound below. Each
strict record for B n / a n can use an arbitrary preceding value. Only
the size of the increase on those steps needs a uniform bound.

The two open questions have no series or freely chosen multipliers.
From a starting pair the rounded recursion fixes every future pair.
Normalization leaves either primitive pairs with pairwise coprime
multipliers or a common divisor tending to infinity. Both must track
a shifted dyadic sequence, have large signed square residues and make
large first crossings of entire arithmetic progressions of levels.
-/

open Filter
open scoped Topology

namespace Tail263

variable {b m D : ℕ → ℕ}

lemma common_later (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n) {g i n : ℕ} (hi : g ∣ D i ∧ g ∣ m i)
    (hin : i ≤ n) : g ∣ D n ∧ g ∣ m n := by
  induction n, hin using Nat.le_induction with
  | base => exact hi
  | succ k _ ih =>
    constructor
    · rw [hD]
      exact dvd_mul_of_dvd_left ih.1 _
    · rw [Nat.dvd_add_iff_left ih.1, hm]
      exact dvd_mul_of_dvd_right ih.2 _

lemma stable_factor (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hpos : ∀ n, 0 < D n) {K : ℕ} (hbd : ∀ ⦃g i : ℕ⦄, g ∣ D i ∧ g ∣ m i → g ≤ K) :
    ∃ g i : ℕ, 0 < g ∧ ∀ n ≥ i, g ∣ D n ∧ Nat.Coprime (D n / g) (b n) := by
  classical
  let P : ℕ → Prop := fun g => ∃ i, g ∣ D i ∧ g ∣ m i
  have hone : P 1 := ⟨0, one_dvd _, one_dvd _⟩
  have hK : ∀ g, P g → g ≤ K := by
    rintro g ⟨i, hi⟩
    exact hbd hi
  let g := Nat.findGreatest P K
  have hg : 0 < g := Nat.le_findGreatest (hK 1 hone) hone
  have hmax : ∀ d, P d → d ≤ g := fun d hd => Nat.le_findGreatest (hK d hd) hd
  obtain ⟨i, hi⟩ : P g := Nat.findGreatest_spec (hK 1 hone) hone
  refine ⟨g, i, hg, fun n hn => ?_⟩
  obtain ⟨hd, ht⟩ := common_later hm hD hi hn
  refine ⟨hd, ?_⟩
  let c := Nat.gcd (D n / g) (b n)
  have hd' : g * c ∣ D n := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.gcd_dvd_left _ _)
  have hc : P (g * c) := by
    refine ⟨n+1, ?_, ?_⟩
    · rw [hD]
      exact dvd_mul_of_dvd_left hd' _
    · rw [Nat.dvd_add_iff_left hd', hm, mul_comm (b n)]
      exact mul_dvd_mul ht (Nat.gcd_dvd_right _ _)
  have he := Nat.le_of_mul_le_mul_left (show g * c ≤ g * 1 by simpa using hmax _ hc) hg
  have hp : 0 < c := by
    by_contra! hz
    have : g * c = 0 := by simp [show c = 0 by omega]
    rw [this] at hd'
    have := eq_zero_of_zero_dvd hd'
    exact (hpos n).ne' this
  show c = 1
  omega

lemma crt_block (hD : ∀ n, D (n+1) = D n * b n)
    {K N g : ℕ} (hgd : ∀ n ≥ N, g ∣ D n ∧ Nat.Coprime (D n / g) (b n))
    (hb : ∀ n ≥ N, K < b n) (k : ℕ) (hk : k ≤ K) :
    ∃ x : ℕ, ∀ j < k, ∃ d > K, d ∣ D (N + k) / g ∧ d ∣ x + j := by
  induction k with
  | zero => exact ⟨0, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih (by omega)
    have hnk := Nat.le_add_right N k
    obtain ⟨hd, hc⟩ := hgd _ hnk
    have hbk := hb _ hnk
    obtain ⟨y, hy, hz⟩ := Nat.chineseRemainder hc x (b (N+k) - k)
    have hquot : D (N + (k+1)) / g = D (N+k) / g * b (N+k) := by
      rw [← Nat.add_assoc, hD, mul_comm (D _), Nat.mul_div_assoc _ hd, mul_comm]
    refine ⟨y, fun j hj => ?_⟩
    rw [hquot]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | heq
    · obtain ⟨d, hdk, hdiv, hdx⟩ := hx j hj'
      refine ⟨d, hdk, dvd_mul_of_dvd_left hdiv _, ?_⟩
      exact Nat.modEq_zero_iff_dvd.mp
        (((hy.of_dvd hdiv).add_right j).trans (Nat.modEq_zero_iff_dvd.mpr hdx))
    · subst j
      refine ⟨b (N+k), hbk, dvd_mul_left _ _, Nat.modEq_zero_iff_dvd.mp ?_⟩
      apply (hz.add_right k).trans
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl

lemma avoid_block (hD : ∀ n, D (n+1) = D n * b n) {K L x : ℕ}
    (hbd : ∀ ⦃g i : ℕ⦄, g ∣ D i ∧ g ∣ m i → g ≤ K)
    (hx : ∀ j < K, ∃ d > K, d ∣ D L ∧ d ∣ x + j) (n : ℕ) (hn : L ≤ n) (t : ℕ) :
    m n < x + t * D L ∨ x + t * D L + K ≤ m n := by
  by_contra! h
  obtain ⟨d, hdk, hd, hr⟩ := hx (m n - (x + t * D L)) (by omega)
  have hd' : d ∣ D n := by
    apply dvd_trans hd
    exact (show ∀ r ≥ L, D L ∣ D r by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => exact dvd_rfl
      | succ j _ hj => rw [hD]; exact dvd_mul_of_dvd_left hj _) _ hn
  have ht := dvd_add hr (dvd_mul_of_dvd_right hd t)
  rw [show x + (m n - (x + t * D L)) + t * D L = m n by omega] at ht
  exact hdk.not_ge (hbd ⟨hd', ht⟩)

/-- A positive integer denominator orbit excludes periodic blocks of every length
from the range of the corresponding tail numerators. -/
lemma gaps (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hpos : ∀ n, 0 < D n) (hb : Tendsto b atTop atTop) (K : ℕ) :
    ∃ L x p : ℕ, 0 < p ∧ ∀ n ≥ L, ∀ t : ℕ,
      m n < x + t * p ∨ x + t * p + K ≤ m n := by
  by_cases hbd : ∀ ⦃g i : ℕ⦄, g ∣ D i ∧ g ∣ m i → g ≤ K
  · obtain ⟨g, i, _, hi⟩ := stable_factor hm hD hpos hbd
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hb.eventually (eventually_gt_atTop K))
    let N := M + i
    have hgd : ∀ n ≥ N, g ∣ D n ∧ Nat.Coprime (D n / g) (b n) :=
      fun n hn => hi n (by unfold N at hn; omega)
    obtain ⟨x, hx⟩ := crt_block hD hgd (K := K)
      (fun n hn => hM n (by unfold N at hn; omega)) K le_rfl
    refine ⟨N+K, x, D (N+K), hpos _, avoid_block hD hbd ?_⟩
    intro j hj
    obtain ⟨d, hdk, hd, hdx⟩ := hx j hj
    exact ⟨d, hdk, hd.trans (Nat.div_dvd_of_dvd (hgd (N+K) (by omega)).1), hdx⟩
  · push Not at hbd
    obtain ⟨g, i, hi, hg⟩ := hbd
    refine ⟨i, 1, g, by omega, fun n hn t => ?_⟩
    have hd := (common_later hm hD hi hn).2
    by_contra! h
    have := Nat.le_of_dvd (show 0 < m n - t*g by omega)
      (Nat.dvd_sub hd (dvd_mul_left _ _))
    omega

/-- Transfer the exclusions through a bounded one-sided error. Multiplying the shift
index by q preserves an integer period even though the base point is rescaled. -/
lemma transfer {Y : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (he : ∃ C : ℝ, ∀ᶠ n in atTop, q * Y n ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ q * Y n + C)
    (hg : ∀ K : ℕ, ∃ L x p : ℕ, 0 < p ∧ ∀ n ≥ L, ∀ t : ℕ,
      m n < x + t * p ∨ x + t * p + K ≤ m n)
    (W : ℝ) : ∃ L p : ℕ, 0 < p ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ n ≥ L, ∀ t : ℕ,
        Y n < x + t * p ∨ x + t * p + W < Y n := by
  obtain ⟨C, he⟩ := he
  obtain ⟨A, hA⟩ := eventually_atTop.1 he
  obtain ⟨K, hK⟩ := exists_nat_gt ((q : ℝ) * W + C)
  obtain ⟨L, x, p, hp, hx⟩ := hg K
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨max A L, p, hp, x / (q : ℝ), by positivity, fun n hn t => ?_⟩
  obtain ⟨he₁, he₂⟩ := hA n ((le_max_left A L).trans hn)
  have hbase : (q : ℝ) * ((x : ℝ) / q + t * p) = x + (q : ℝ) * t * p := by
    rw [mul_add, mul_div_cancel₀ _ hqr.ne', mul_assoc]
  rcases hx n ((le_max_right A L).trans hn) (q*t) with h | h
  · left
    have hh : (m n : ℝ) < x + (q : ℝ) * t * p := by exact_mod_cast h
    exact lt_of_mul_lt_mul_left (by rw [hbase]; exact he₁.trans_lt hh) hqr.le
  · right
    have hh : (x : ℝ) + (q : ℝ) * t * p + K ≤ m n := by exact_mod_cast h
    apply lt_of_mul_lt_mul_left _ hqr.le
    rw [mul_add, hbase]
    linarith

lemma to_nat {T : ℕ → ℝ} (hpos : ∀ n, 0 < D n) (ht : ∀ n, 0 < T n)
    (hint : ∀ n, ∃ z : ℤ, (D n : ℝ) * T n = z) :
    ∃ m : ℕ → ℕ, (∀ n, 0 < m n) ∧ ∀ n, (m n : ℝ) = D n * T n := by
  choose z hz using hint
  have hzpos (n : ℕ) : 0 < z n := by
    have hp : 0 < (z n : ℝ) := by
      rw [← hz]
      exact mul_pos (by exact_mod_cast hpos n) (ht n)
    exact_mod_cast hp
  refine ⟨fun n => (z n).toNat, fun n => by change 0 < (z n).toNat; have := hzpos n; omega, fun n => ?_⟩
  rw [hz]
  exact_mod_cast Int.toNat_of_nonneg (hzpos n).le

lemma recurrence {T : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (ht : ∀ n, T n = 1 / b n + T (n+1))
    (hm : ∀ n, (m n : ℝ) = D n * T n) (n : ℕ) :
    m (n+1) + D n = b n * m n := by
  have hbn : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
  have e : (m (n+1) : ℝ) + D n = b n * (m n : ℝ) := by
    rw [hm, hm, hD, Nat.cast_mul, ht n]
    field_simp
    ring
  exact_mod_cast e

lemma jump_congruence (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n) (n : ℕ) :
    (m (n+2) : ℤ) - m (n+1) - (b n : ℤ)^2 * ((m (n+1) : ℤ) - m n) =
      ((b (n+1) : ℤ) + b n - (b n : ℤ)^2 - 1) * m (n+1) := by
  have e (i : ℕ) : (m (i+1) : ℤ) + D i = b i * (m i : ℤ) := by exact_mod_cast hm i
  have e' := e (n+1)
  rw [hD, Nat.cast_mul] at e'
  linear_combination e' - (b n : ℤ) * e n

lemma error_bound {T : ℕ → ℝ} {a : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (ha' : ∀ n, a (n+1) = a n * a n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hr : Tendsto (fun n => (b n : ℝ) / (a n : ℝ)) atTop (𝓝 1))
    (ht : ∀ n, 0 < T n) (hs : ∀ n, T n = 1 / b n + T (n+1))
    (hlim : Tendsto (fun n => (a n : ℝ) * T n) atTop (𝓝 1))
    (hm : ∀ n, (m n : ℝ) = D n * T n) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (D n : ℝ) / b n ≤ m n ∧ (m n : ℝ) ≤ (D n : ℝ) / b n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hr.eventually (eventually_le_nhds (show (1 : ℝ) < 2 by norm_num))).and
      (hlim.eventually (eventually_le_nhds (show (1 : ℝ) < 2 by norm_num))))
  have hle (n : ℕ) (hn : N ≤ n) : D n ≤ D N * a (n+1) := by
    induction n, hn using Nat.le_induction with
    | base => exact Nat.le_mul_of_pos_right _ (by have := ha (N+1); omega)
    | succ n hn ih =>
      have hp : (0 : ℝ) < a n := by exact_mod_cast (show 0 < a n by have := ha n; omega)
      have hb' : b n ≤ 2 * a n := by exact_mod_cast (div_le_iff₀ hp).mp (hN n hn).1
      have hba : b n ≤ a (n+1) := by
        rw [ha']
        exact hb'.trans (Nat.mul_le_mul_right _ (ha n))
      rw [hD, ha' (n+1), ← mul_assoc]
      exact Nat.mul_le_mul ih hba
  refine ⟨(D N : ℝ) * 2, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  have herr : (D n : ℝ) * T (n+1) ≤ D N * (2 : ℝ) :=
    calc
      _ ≤ ((D N : ℝ) * a (n+1)) * T (n+1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle n hn) (ht _).le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hN _ (Nat.le_succ_of_le hn)).2 (by positivity)
  rw [hm n, hs n, mul_add, mul_one_div]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (ht _).le),
    add_le_add_right herr _⟩

lemma shift_ratio {m : ℕ → ℕ} (hp : ∀ n, 0 < m n)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n => (m (n+k) : ℝ) / m n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    have he : (fun n => (m (n+0) : ℝ) / m n) = fun _ => 1 := by
      funext n
      exact div_self (by exact_mod_cast (hp n).ne')
    rw [he]
    exact tendsto_const_nhds
  | succ k ih =>
    have hh := (hr.comp (tendsto_add_atTop_nat k)).mul ih
    rw [one_mul] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    dsimp
    rw [← Nat.add_assoc]
    have hn : (m (n+k) : ℝ) ≠ 0 := by exact_mod_cast (hp _).ne'
    field_simp

lemma scaled_ratio {a : ℕ → ℕ} {T : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ha' : ∀ n, a (n+1) = a n * a n)
    (hD : ∀ n, D (n+1) = D n * b n) (hd : ∀ n, 0 < D n)
    (hr : Tendsto (fun n => (b n : ℝ) / (a n : ℝ)) atTop (𝓝 1))
    (ht : ∀ n, 0 < T n)
    (hlim : Tendsto (fun n => (a n : ℝ) * T n) atTop (𝓝 1))
    (hm : ∀ n, (m n : ℝ) = D n * T n) :
    Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1) := by
  have hh := (hr.mul (hlim.comp (tendsto_add_atTop_nat 1))).div hlim (by norm_num)
  rw [one_mul, div_one] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.div_apply, Function.comp_apply, hm, hD, ha', Nat.cast_mul]
  have ha₀ : (a n : ℝ) ≠ 0 := by exact_mod_cast (ha n).ne'
  have hd₀ : (D n : ℝ) ≠ 0 := by exact_mod_cast (hd n).ne'
  have ht₀ := (ht n).ne'
  field_simp

/-- A divisor or a positive change that stays below m cannot double on every
window of fixed length. Use the least integer quotient, on two windows at once. -/
lemma slow_window (hp : ∀ n, 0 < m n)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1))
    {v : ℕ → ℕ} {N : ℕ} (hv : ∀ n ≥ N, 0 < v n ∧ v n ≤ m n) (k : ℕ) :
    ∃ n ≥ N, v (n+k) < 2 * v n := by
  classical
  by_contra! hfast
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((shift_ratio hp hr (k+k)).eventually (eventually_lt_nhds (show (1:ℝ) < 2 by norm_num)))
  have hex : ∃ r : ℕ, ∃ n ≥ N+M, m n / v n = r := ⟨_, N+M, le_rfl, rfl⟩
  let r := Nat.find hex
  obtain ⟨n, hn, he⟩ : ∃ n ≥ N+M, m n / v n = r := Nat.find_spec hex
  let j := n + (k+k)
  have hnj : N+M ≤ j := hn.trans (Nat.le_add_right _ _)
  have hnj' : N ≤ n := by omega
  have hvn := hv n hnj'
  have hvj := hv j (by omega)
  have hj : r ≤ m j / v j := Nat.find_min' hex ⟨j, hnj, rfl⟩
  have hr1 : 1 ≤ r := by rw [← he, Nat.le_div_iff_mul_le hvn.1, one_mul]; exact hvn.2
  have hu : m n < (r+1) * v n := (Nat.div_lt_iff_lt_mul hvn.1).mp (by omega)
  have hl := (Nat.le_div_iff_mul_le hvj.1).mp hj
  have hd : 4 * v n ≤ v j := by
    have h1 := hfast n hnj'
    have h2 := hfast (n+k) (by omega)
    unfold j
    rw [← Nat.add_assoc]
    omega
  have hsmall : m j < 2 * m n := by
    have hpos : 0 < (m n : ℝ) := by exact_mod_cast hp n
    exact_mod_cast (div_lt_iff₀ hpos).mp (hM n (by omega))
  have hc : 2 * m n < r * v j :=
    calc
      _ < 2 * ((r+1) * v n) := Nat.mul_lt_mul_of_pos_left hu (by decide)
      _ = (2 * (r+1)) * v n := by ring
      _ ≤ (r * 4) * v n := Nat.mul_le_mul_right _ (by omega)
      _ = r * (4 * v n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  omega

lemma repeated_factor (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n) {n i j l p g : ℕ}
    (hni : n ≤ i) (hij : i < j) (hjl : j < l) (hg : g ∣ D n ∧ g ∣ m n)
    (hi : p ∣ b i) (hj : p ∣ b j) : g*p ∣ D l ∧ g*p ∣ m l := by
  have hgi := common_later hm hD hg hni
  have hd : g*p ∣ D (i+1) := by rw [hD]; exact mul_dvd_mul hgi.1 hi
  have hdj : g*p ∣ D j := by
    exact (show ∀ k ≥ i+1, g*p ∣ D k by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hd
      | succ r _ hr => rw [hD]; exact dvd_mul_of_dvd_left hr _) j hij
  apply common_later hm hD (i := j+1) _ hjl
  constructor
  · rw [hD]
    exact dvd_mul_of_dvd_left hdj _
  · rw [Nat.dvd_add_iff_left hdj, hm, mul_comm (b j)]
    exact mul_dvd_mul (common_later hm hD hg (by omega : n ≤ j)).2 hj

/-- There are arbitrarily large prime divisors of arbitrarily late b n. -/
lemma rough_terms (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hp : ∀ n, 0 < m n) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1)) (B U : ℕ) :
    ∃ n ≥ U, ∃ p : ℕ, Nat.Prime p ∧ B < p ∧ p ∣ b n := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hb.eventually (eventually_gt_atTop 1))
  let g := fun i => Nat.gcd (D i) (m i)
  have hg (i : ℕ) : 0 < g i ∧ g i ≤ m i :=
    ⟨Nat.gcd_pos_of_pos_right _ (hp i), Nat.le_of_dvd (hp i) (Nat.gcd_dvd_right _ _)⟩
  obtain ⟨n, hn, hw⟩ := slow_window hp hr (N := M+U) (v := g) (fun i _ => hg i) (B+2)
  let f := fun i => (b i).minFac
  have hf (i : ℕ) (hi : n ≤ i) : Nat.Prime (f i) :=
    Nat.minFac_prime (hM i (by omega)).ne'
  by_contra! hf'
  have hmaps : Set.MapsTo f (↑(Finset.Ico n (n+(B+2)))) (↑(Finset.range (B+1))) := by
    intro i hi
    have hu := (Finset.mem_Ico.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_of_not_gt fun he => hf' i (by omega) (f i) (hf i hu) he (Nat.minFac_dvd _)))
  obtain ⟨i, hi, j, hj, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Nat.card_Ico, Finset.card_range]; omega) hmaps
  rw [Finset.mem_Ico] at hi hj
  have hgi : g n ∣ D n ∧ g n ∣ m n := ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
  have hi' : f i ∣ b i := Nat.minFac_dvd _
  have hj' : f i ∣ b j := he.symm ▸ (show f j ∣ b j from Nat.minFac_dvd _)
  have hu : g n * f i ∣ D (n+(B+2)) ∧ g n * f i ∣ m (n+(B+2)) := by
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact repeated_factor hm hD hi.1 hij hj.2 hgi hi' hj'
    · exact repeated_factor hm hD hj.1 hji hi.2 hgi hj' hi'
  apply hw.not_ge
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (hf i hi.1).two_le).trans
    (Nat.le_of_dvd (hg _).1 (Nat.dvd_gcd hu.1 hu.2))

lemma changes_small (hp : ∀ n, 0 < m n)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ n in atTop, |(m (n+2) : ℤ) - m (n+1)| +
      K * |(m (n+1) : ℤ) - m n| < (m (n+1) : ℤ) := by
  have h₁ : Tendsto (fun n => (m (n+2) : ℝ) / m (n+1)) atTop (𝓝 1) :=
    hr.comp (tendsto_add_atTop_nat 1)
  have h₂ : Tendsto (fun n => (m n : ℝ) / m (n+1)) atTop (𝓝 1) := by
    simpa [inv_div] using hr.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have h₃ : Tendsto (fun n => |(m (n+2) : ℝ) / m (n+1) - 1| +
      (K : ℝ) * |(m n : ℝ) / m (n+1) - 1|) atTop (𝓝 0) := by
    simpa using (h₁.sub (tendsto_const_nhds (x := (1:ℝ)))).abs.add
      (((h₂.sub (tendsto_const_nhds (x := (1:ℝ)))).abs).const_mul (K:ℝ))
  filter_upwards [h₃.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  have hpos : (0:ℝ) < m (n+1) := by exact_mod_cast hp _
  rw [div_sub_one hpos.ne', div_sub_one hpos.ne', abs_div, abs_div, abs_of_pos hpos,
    abs_sub_comm (m n : ℝ), ← mul_div_assoc, ← add_div, div_lt_one hpos] at hn
  exact_mod_cast hn

lemma next_multiple {p v : ℕ} (hp : Nat.Prime p) (h : ¬ p ∣ v) (y : ℕ) (hy : ¬ p ∣ y) :
    ∃ t : ℕ, 0 < t ∧ t ≤ p ∧ p ∣ y + t*v := by
  have : Fact p.Prime := ⟨hp⟩
  have hv : (v : ZMod p) ≠ 0 := fun he => h ((ZMod.natCast_eq_zero_iff _ _).mp he)
  let z : ZMod p := -(y : ZMod p) / v
  have hd : p ∣ y + z.val*v := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, show z = -(y : ZMod p) / v from rfl,
      div_mul_cancel₀ _ hv, add_neg_cancel]
  exact ⟨z.val, Nat.pos_of_ne_zero (fun he => hy (by simpa [he] using hd)), z.val_lt.le, hd⟩

/-- While the step size stays fixed, a forbidden multiple of p remains above the walk,
even if it changes direction. When the step size grows, it at least doubles. -/
lemma barrier {v : ℕ → ℕ} {p N : ℕ} (hp : Nat.Prime p)
    (havoid : ∀ n ≥ N, (¬ p ∣ m n) ∧ ¬ p ∣ v n)
    (hstep : ∀ n ≥ N, m (n+1) = m n + v n ∨ m n = m (n+1) + v n)
    (hdiv : ∀ n ≥ N, v n ∣ v (n+1)) (n : ℕ) (hn : N ≤ n) :
    ∃ t : ℕ, 0 < t ∧ p ∣ m n + t * v n ∧ m n + t * v n ≤ m N + 2*p*v n := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨t, ht, hle, hd⟩ := next_multiple hp (havoid _ le_rfl).2 _ (havoid _ le_rfl).1
    exact ⟨t, ht, hd, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _⟩
  | succ n hn ih =>
    obtain ⟨t, ht, hd, hu⟩ := ih
    have hv := havoid (n+1) (by omega)
    by_cases he : v (n+1) = v n
    · rw [he]
      rcases hstep n hn with hs | hs
      · have heq : m (n+1) + (t-1) * v n = m n + t * v n := by
          rw [hs, Nat.sub_mul, one_mul]
          have := Nat.le_mul_of_pos_left (v n) ht
          omega
        have ht' : 0 < t-1 := by
          by_contra! h
          rw [← heq, show t-1 = 0 by omega, zero_mul, add_zero] at hd
          exact hv.1 hd
        exact ⟨t-1, ht', heq.symm ▸ hd, heq.symm ▸ hu⟩
      · refine ⟨t+1, by omega, ?_⟩
        rw [Nat.succ_mul, add_comm (t * v n), ← add_assoc, ← hs]
        exact ⟨hd, hu⟩
    · obtain ⟨u, hu', hle, hd'⟩ := next_multiple hp hv.2 _ hv.1
      have hvp : 0 < v (n+1) := Nat.pos_of_ne_zero (fun h => hv.2 (by simp [h]))
      have hle' := Nat.le_of_dvd hvp (hdiv n hn)
      have hdiff := Nat.le_of_dvd (show 0 < v (n+1) - v n by omega) (Nat.dvd_sub (hdiv n hn) dvd_rfl)
      have hdouble : 2 * v n ≤ v (n+1) := by omega
      have hmul := Nat.mul_le_mul_left p hdouble
      have hs := hstep n hn
      have ht' := Nat.le_mul_of_pos_left (v n) ht
      have hh := Nat.mul_le_mul_right (v (n+1)) hle
      refine ⟨u, hu', hd', ?_⟩
      rw [show p * (2 * v n) = 2*p*v n by ring] at hmul
      rw [mul_assoc 2 p]
      omega

lemma prime_absorption (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hp : ∀ n, 0 < m n)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1))
    (hu : ∀ A L : ℕ, ∃ n ≥ L, A < m n) {N p : ℕ}
    (hprime : Nat.Prime p) (hd : p ∣ D N)
    {v : ℕ → ℕ} (hv : ∀ n, v n = ((m (n+1) : ℤ) - m n).natAbs)
    (hdiv : ∀ n ≥ N, v n ∣ v (n+1)) : ∃ n ≥ N, p ∣ v n := by
  by_contra! h
  have hstep (n : ℕ) (_ : N ≤ n) : m (n+1) = m n + v n ∨ m n = m (n+1) + v n := by
    rw [hv]
    omega
  have havoid (n : ℕ) (hn : N ≤ n) : (¬ p ∣ m n) ∧ ¬ p ∣ v n := by
    have hd' : p ∣ D n := by
      induction n, hn using Nat.le_induction with
      | base => exact hd
      | succ i _ ih => rw [hD]; exact dvd_mul_of_dvd_left ih _
    refine ⟨fun hmn => h n hn ?_, h n hn⟩
    have hmn' := (common_later hm hD ⟨hd', hmn⟩ (Nat.le_succ n)).2
    rcases hstep n hn with he | he
    · exact (Nat.dvd_add_iff_right hmn).mpr (he ▸ hmn')
    · exact (Nat.dvd_add_iff_right hmn').mpr (he ▸ hmn)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (changes_small hp hr (4*p+1))
  obtain ⟨n, hn, hbig⟩ := hu (2 * m N) (N+M)
  obtain ⟨t, _, _, ht⟩ := barrier hprime havoid hstep hdiv n (by omega)
  have hsmall : (4*p+1) * v n < m (n+1) := by
    have hi := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) (hM n (by omega))
    rw [hv, ← Int.ofNat_lt, Nat.cast_mul, Int.natCast_natAbs]
    exact_mod_cast hi
  have hs := hstep n (by omega)
  rw [add_mul, one_mul, show 4*p*v n = 2 * (2*p*v n) by ring] at hsmall
  omega

lemma signed_escape (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hp : ∀ n, 0 < m n) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1))
    (hu : ∀ A L : ℕ, ∃ n ≥ L, A < m n)
    {N K : ℕ} (hrec : ∀ n ≥ N, ∃ r : ℤ, |r| ≤ K ∧
      (m (n+2) : ℤ) - m (n+1) = r * ((m (n+1) : ℤ) - m n)) : False := by
  let v := fun n => ((m (n+1) : ℤ) - m n).natAbs
  have hmul (n : ℕ) (hn : N ≤ n) : ∃ r ≤ K, v (n+1) = r * v n := by
    obtain ⟨r, hle, he⟩ := hrec n hn
    refine ⟨r.natAbs, ?_, ?_⟩
    · rw [← Int.ofNat_le, Int.natCast_natAbs]
      exact hle
    · exact (congrArg Int.natAbs he).trans (Int.natAbs_mul _ _)
  have hd (n : ℕ) (hn : N ≤ n) : v n ∣ v (n+1) := by
    obtain ⟨r, _, he⟩ := hmul n hn
    rw [he]
    exact dvd_mul_left _ _
  have hpv (n : ℕ) (hn : N ≤ n) : 0 < v n := by
    by_contra! h
    obtain ⟨k, hk, hbig⟩ := hu (m n) n
    have hz : v k = 0 ∧ m k = m n := by
      clear hbig
      induction k, hk using Nat.le_induction with
      | base => exact ⟨by omega, rfl⟩
      | succ k hk ih =>
        have h0 := hd k (hn.trans hk)
        rw [ih.1] at h0
        have hh := ih.1
        unfold v at hh
        exact ⟨eq_zero_of_zero_dvd h0, by omega⟩
    exact hbig.ne hz.2.symm
  obtain ⟨i, hi, p, hprime, hbig, hpb⟩ := rough_terms hm hD hp hb hr (K + v N) N
  have hpd : p ∣ D (i+1) := by rw [hD]; exact dvd_mul_of_dvd_right hpb _
  obtain ⟨n, hn, hpn⟩ := prime_absorption hm hD hp hr hu hprime hpd (v := v)
    (fun _ => rfl) (fun j hj => hd j (by omega))
  have havoid (k : ℕ) (hk : N ≤ k) : ¬ p ∣ v k := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro h
      have := Nat.le_of_dvd (hpv N le_rfl) h
      omega
    | succ k hk ih =>
      obtain ⟨r, hr, he⟩ := hmul k hk
      have hpos := hpv (k+1) (by omega)
      rw [he, hprime.dvd_mul]
      rintro (h | h)
      · have hrp : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
        have := Nat.le_of_dvd hrp h
        omega
      · exact ih h
  exact havoid n (by omega) hpn

/-- Even allowing signed representatives, square residues modulo the next
numerator must be arbitrarily far from zero. -/
lemma signed_residues (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hp : ∀ n, 0 < m n) (hb : Tendsto b atTop atTop)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1))
    (hu : ∀ A L : ℕ, ∃ n ≥ L, A < m n) (K U : ℕ) :
    ∃ n ≥ U, ∀ r : ℤ, (m (n+1) : ℤ) ∣ (b n : ℤ)^2 - r → (K : ℤ) < |r| := by
  by_contra! h
  obtain ⟨M, hM⟩ := eventually_atTop.1 (changes_small hp hr K)
  apply signed_escape hm hD hp hb hr hu (N := M+U) (K := K)
  intro n hn
  obtain ⟨r, hdv, hl⟩ := h n (by omega)
  refine ⟨r, hl, ?_⟩
  let d : ℤ := (m (n+1) : ℤ) - m n
  let e : ℤ := (m (n+2) : ℤ) - m (n+1)
  have he : (m (n+1) : ℤ) ∣ e - (b n : ℤ)^2 * d := by
    unfold e d
    rw [jump_congruence hm hD]
    exact dvd_mul_left _ _
  have hd : (m (n+1) : ℤ) ∣ e - r * d := by
    rw [show e - r * d = (e - (b n : ℤ)^2 * d) + ((b n : ℤ)^2 - r) * d by ring]
    exact dvd_add he (dvd_mul_of_dvd_left hdv _)
  have hs : |e - r * d| < (m (n+1) : ℤ) := by
    apply lt_of_le_of_lt (abs_sub _ _) _
    rw [abs_mul]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (abs_nonneg d)))
      (hM n (by omega))
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
    exact hs)

lemma crossing {y u v w x : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hy : y*v = u*u)
    (hlo : u ≤ x) (hhi : x < v) (hsmall : v ≤ u + w) :
    x - 2*w ≤ y ∧ y ≤ x := by
  have h₁ : y ≤ u := by
    apply le_of_mul_le_mul_right _ hv
    rw [hy]
    exact mul_le_mul_of_nonneg_left (hlo.trans hhi.le) hu
  have h₂ : 2*u - v ≤ y := by
    apply le_of_mul_le_mul_right _ hv
    rw [hy]
    nlinarith [sq_nonneg (u-v)]
  constructor <;> linarith

lemma cross_record {P Y : ℕ → ℝ} (hpos : ∀ n, 0 < P n)
    (hy : ∀ n, Y n * P (n+1) = P n * P n)
    (hu : ∀ A : ℝ, ∃ n, A < P n)
    (hg : ∀ W : ℝ, ∃ L p : ℕ, 0 < p ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ n ≥ L, ∀ t : ℕ,
        Y n < x + t * p ∨ x + t * p + W < Y n)
    (W : ℝ) (hw : 0 ≤ W) :
    ∃ p : ℕ, 0 < p ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ t : ℕ, ∃ n : ℕ,
      (∀ i ≤ n, P i ≤ x + t * p) ∧ x + t * p < P (n+1) ∧ P n + W < P (n+1) := by
  classical
  obtain ⟨L, p, hp, x, hx, hgap⟩ := hg (2*W)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (L+1)) P ⟨0, by simp⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (P j)
  let X := x + k * (p : ℝ) + 2*W
  have hx' : 0 ≤ X := by unfold X; positivity
  refine ⟨p, hp, X, hx', fun t => ?_⟩
  have hc : P j ≤ X + t * (p : ℝ) := by
    have hpk := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ p by exact_mod_cast hp)
      (Nat.cast_nonneg (α := ℝ) k)
    unfold X
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) p)]
  have hex := hu (X + t*(p : ℝ))
  have he := Nat.find_spec hex
  have hl : L < Nat.find hex := by
    by_contra! h
    exact he.not_ge ((hj _ (Finset.mem_range.mpr (by omega))).trans hc)
  generalize hfn : Nat.find hex = f at he hl
  cases f with
  | zero => omega
  | succ n =>
    have hprev (i : ℕ) (hi : i ≤ n) : P i ≤ X + t * (p : ℝ) := by
      exact le_of_not_gt (Nat.find_min hex (by omega : i < Nat.find hex))
    refine ⟨n, hprev, he, ?_⟩
    by_contra! hs
    obtain ⟨h₁, h₂⟩ := crossing (hpos n).le (hpos (n+1)) (hy n) (hprev _ le_rfl) he hs
    have hf := hgap n (by omega) (k+t)
    rw [Nat.cast_add, add_mul] at hf
    unfold X at h₁ h₂
    rcases hf with hf | hf <;> linarith

lemma large_numerators {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    (hprod : ∀ n, a n = 2 * ∏ j ∈ Finset.range n, a j)
    (hr : Tendsto (fun n => (b n : ℝ) / a n) atTop (𝓝 1))
    (hno : ¬ ∃ C : ℕ, 1 ≤ C ∧ ∀ n, (∏ j ∈ Finset.range n, b j) ≤
        C * ∏ j ∈ Finset.range n, a j)
    (hle : ∀ n, (∏ j ∈ Finset.range n, b j) ≤ D n)
    (hm : ∀ n, m (n+1) + D n = b n * m n) (A L : ℕ) :
    ∃ n ≥ L, A < m n := by
  by_contra! h
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (hr.eventually (eventually_le_nhds (show (1:ℝ) < 2 by norm_num)))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range (M+L+1))
    (fun i => ∏ k ∈ Finset.range i, b k) ⟨0, by simp⟩
  let C := (∏ k ∈ Finset.range j, b k) + 4*A + 1
  apply hno
  refine ⟨C, by unfold C; omega, fun n => ?_⟩
  by_cases hn : M+L ≤ n
  · have hp : 0 < (a n : ℝ) := by exact_mod_cast ha n
    have hb : b n ≤ 2 * a n := by exact_mod_cast (div_le_iff₀ hp).mp (hM n (by omega))
    calc
      _ ≤ D n := hle n
      _ ≤ b n * m n := (hm n) ▸ Nat.le_add_left _ _
      _ ≤ (2 * a n) * A := Nat.mul_le_mul hb (h n (by omega))
      _ = 4*A * (∏ k ∈ Finset.range n, a k) := by rw [hprod]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C; omega)
  · have hp : 0 < (∏ k ∈ Finset.range n, a k) := Finset.prod_pos fun k _ => ha k
    exact (hj n (Finset.mem_range.mpr (by omega))).trans
      (le_trans (show (∏ k ∈ Finset.range j, b k) ≤ C by unfold C; omega)
        (Nat.le_mul_of_pos_right _ hp))

lemma rounded (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hb : ∀ n, 0 < b n) (hp : ∀ n, 0 < m n)
    (hr : Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, b n = 1 + (2*D n + m n) / (2*m n) := by
  filter_upwards [hr.eventually (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    hr.eventually (eventually_lt_nhds (show (1:ℝ) < 3/2 by norm_num))] with n h₁ h₂
  have hp' : 0 < (m n : ℝ) := by exact_mod_cast hp n
  have hlo : m n < 2*m (n+1) := by
    have h := (lt_div_iff₀ hp').mp h₁
    exact_mod_cast (show (m n : ℝ) < 2*m (n+1) by linarith)
  have hhi : 2*m (n+1) < 3*m n := by
    have h := (div_lt_iff₀ hp').mp h₂
    exact_mod_cast (show 2 * (m (n+1) : ℝ) < 3*m n by linarith)
  obtain ⟨k, hbk⟩ := Nat.exists_eq_succ_of_ne_zero (hb n).ne'
  have h := hm n
  rw [hbk, Nat.succ_mul] at h
  have he : (2*D n + m n) / (2*m n) = k := by
    apply Nat.div_eq_of_lt_le
    · rw [show k * (2*m n) = 2*(k*m n) by ring]
      omega
    · rw [show (k+1) * (2*m n) = 2*(k*m n)+2*m n by ring]
      omega
  rw [he, hbk]
  omega

lemma normalize (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hp : ∀ n, 0 < m n) (U : ℕ) :
    ∃ s ≥ U, ∃ g : ℕ, 0 < g ∧ (∀ n, g ∣ D (s+n) ∧ g ∣ m (s+n)) ∧
       ((∀ n, Nat.Coprime (D (s+n)/g) (m (s+n)/g)) ∨
        Tendsto (fun n => Nat.gcd (D (s+n)/g) (m (s+n)/g)) atTop atTop) := by
  classical
  let f := fun n => Nat.gcd (D n) (m n)
  have hpos (n : ℕ) : 0 < f n := Nat.gcd_pos_of_pos_right _ (hp n)
  have hmono : Monotone f := by
    intro i j hij
    have h := common_later hm hD
      (show f i ∣ D i ∧ f i ∣ m i from ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩) hij
    exact Nat.le_of_dvd (hpos j) (Nat.dvd_gcd h.1 h.2)
  by_cases h : ∃ K : ℕ, ∀ i, f i ≤ K
  · obtain ⟨K, hK⟩ := h
    let P := fun r => ∃ i, f i = r
    let g := Nat.findGreatest P K
    obtain ⟨i, hi⟩ : P g := Nat.findGreatest_spec (hK 0) (show P (f 0) from ⟨0, rfl⟩)
    have he (n : ℕ) : f (U+i+n) = g :=
      le_antisymm (Nat.le_findGreatest (hK _) (show P (f _) from ⟨_, rfl⟩))
        (hi ▸ hmono (by omega : i ≤ U+i+n))
    refine ⟨U+i, by omega, g, hi ▸ hpos i, fun n => ?_, Or.inl fun n => ?_⟩
    · rw [← he n]
      exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
    · rw [← he n]
      exact Nat.coprime_div_gcd_div_gcd (hpos _)
  · push Not at h
    refine ⟨U, le_rfl, 1, by decide, fun _ => ⟨one_dvd _, one_dvd _⟩, Or.inr ?_⟩
    simp only [Nat.div_one]
    apply tendsto_atTop.2
    intro B
    obtain ⟨i, hi⟩ := h B
    exact eventually_atTop.2 ⟨i, fun j hj => hi.le.trans (hmono (by omega : i ≤ U+j))⟩

lemma rounded_div {g y z : ℕ} (hg : 0 < g) (hy : g ∣ y) (hz : g ∣ z) :
    (2*(y/g) + z/g)/(2*(z/g)) = (2*y+z)/(2*z) := by
  rw [← Nat.mul_div_mul_left _ _ hg, mul_add, mul_left_comm g 2,
    Nat.mul_div_cancel' hy, Nat.mul_div_cancel' hz, mul_left_comm g 2, Nat.mul_div_cancel' hz]

lemma records {a : ℕ → ℕ} {T : ℕ → ℝ}
    (ha : ∀ n, 2 ≤ a n) (ha' : ∀ n, a (n+1) = a n * a n)
    (hb : ∀ n, 0 < b n)
    (hD : ∀ n, D (n+1) = D n * b n) (hd : ∀ n, 0 < D n)
    (hr : Tendsto (fun n => (b n : ℝ) / (a n : ℝ)) atTop (𝓝 1))
    (ht : ∀ n, 0 < T n) (hs : ∀ n, T n = 1 / b n + T (n+1))
    (hlim : Tendsto (fun n => (a n : ℝ) * T n) atTop (𝓝 1))
    (hm : ∀ n, (m n : ℝ) = D n * T n)
    (hu : ∀ A L : ℕ, ∃ n ≥ L, A < m n)
    (hg : ∀ K : ℕ, ∃ L x p : ℕ, 0 < p ∧ ∀ n ≥ L, ∀ t : ℕ,
      m n < x + t * p ∨ x + t * p + K ≤ m n) :
    let P := fun n => (D n : ℝ) / a n
    (∀ W : ℝ, 0 ≤ W → ∃ p : ℕ, 0 < p ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ t : ℕ, ∃ n : ℕ,
      (∀ i ≤ n, P i ≤ x + t * p) ∧ x + t * p < P (n+1) ∧ P n + W < P (n+1)) := by
  let P := fun n => (D n : ℝ) / a n
  let Y := fun n => (D n : ℝ) / b n
  have hap (n : ℕ) : (0:ℝ) < a n := by exact_mod_cast (show 0 < a n by have := ha n; omega)
  have hpos (n : ℕ) : 0 < P n := div_pos (by exact_mod_cast hd n) (hap n)
  have hy (n : ℕ) : Y n * P (n+1) = P n * P n := by
    unfold Y P
    rw [hD, ha', Nat.cast_mul, Nat.cast_mul]
    have hbn : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
    have han := (hap n).ne'
    field_simp
  have hu' (A : ℝ) : ∃ n, A < P n := by
    obtain ⟨L, hL⟩ := eventually_atTop.1
      (hlim.eventually (eventually_le_nhds (show (1:ℝ) < 2 by norm_num)))
    obtain ⟨B, hB⟩ := exists_nat_gt (2*A)
    obtain ⟨n, hn, hbig⟩ := hu B L
    refine ⟨n, ?_⟩
    have he : (m n : ℝ) = P n * ((a n : ℝ) * T n) := by
      unfold P
      rw [hm, ← mul_assoc, div_mul_cancel₀ _ (hap n).ne']
    have hmle : (m n : ℝ) ≤ P n * 2 :=
      he.le.trans (mul_le_mul_of_nonneg_left (hL n hn) (hpos n).le)
    have hbc : (B : ℝ) < m n := by exact_mod_cast hbig
    linarith
  apply cross_record hpos hy hu'
  apply transfer (q := 1) (m := m) (by decide) _ hg
  simpa only [Y, Nat.cast_one, one_mul] using error_bound ha ha' hD hr ht hs hlim hm

lemma coprime_terms (hm : ∀ n, m (n+1) + D n = b n * m n)
    (hD : ∀ n, D (n+1) = D n * b n)
    (hco : ∀ n, Nat.Coprime (D n) (m n)) (i j : ℕ) (hij : i < j) :
    Nat.Coprime (b i) (b j) := by
  have hh := repeated_factor hm hD (le_refl i) hij (Nat.lt_succ_self j)
    ⟨one_dvd _, one_dvd _⟩ (Nat.gcd_dvd_left (b i) (b j)) (Nat.gcd_dvd_right _ _)
  have h := Nat.dvd_gcd hh.1 hh.2
  rw [(hco (j+1)).gcd_eq_one, one_mul] at h
  exact Nat.dvd_one.mp h

end Tail263

namespace OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R2

open Tail263

/-- Periodic excluded blocks and unbounded absolute square residues. Proved below. -/
def H1 : Prop :=
  ∀ b D m : ℕ → ℕ,
    (∀ n, m (n+1) + D n = b n * m n) →
    (∀ n, D (n+1) = D n * b n) →
    (∀ n, 0 < D n) → (∀ n, 0 < m n) →
    Tendsto b atTop atTop →
    Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1) →
    (∀ A L : ℕ, ∃ n ≥ L, A < m n) →
    (∀ K : ℕ, ∃ L x p : ℕ, 0 < p ∧ ∀ n ≥ L, ∀ t : ℕ,
      m n < x + t * p ∨ x + t * p + K ≤ m n) ∧
    (∀ K U : ℕ, ∃ n ≥ U, ∀ r : ℤ,
      (m (n+1) : ℤ) ∣ (b n : ℤ)^2 - r → (K : ℤ) < |r|)

/-- Exclude a primitive rounded orbit tracking a shifted sequence of powers of two.
The multipliers are pairwise coprime. -/
def H2 : Prop :=
  ∀ (s : ℕ) (D m : ℕ → ℕ),
    let a := fun n : ℕ => (2 : ℕ) ^ 2 ^ (s+n)
    let b := fun n => 1 + (2 * D n + m n) / (2 * m n)
    let P := fun n => (D n : ℝ) / a n
    (∀ n, 0 < D n ∧ 0 < m n ∧ D (n+1) = D n * b n ∧ m (n+1) + D n = b n * m n) →
    (∀ n, Nat.Coprime (D n) (m n)) →
    (∀ i j, i < j → Nat.Coprime (b i) (b j)) →
    Tendsto (fun n => (b n : ℝ) / a n) atTop (𝓝 1) →
    Tendsto (fun n => (a n : ℝ) * ((m n : ℝ) / D n)) atTop (𝓝 1) →
    Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1) →
    (∀ K U : ℕ, ∃ n ≥ U, ∀ r : ℤ,
      (m (n+1) : ℤ) ∣ (b n : ℤ)^2 - r → (K : ℤ) < |r|) →
    (∀ W : ℝ, 0 ≤ W → ∃ p : ℕ, 0 < p ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ t : ℕ, ∃ n : ℕ,
      (∀ i ≤ n, P i ≤ x + t * p) ∧ x + t * p < P (n+1) ∧ P n + W < P (n+1)) →
    False

/-- Exclude a rounded orbit for which the common divisor grows without bound. -/
def H3 : Prop :=
  ∀ (s : ℕ) (D m : ℕ → ℕ),
    let a := fun n : ℕ => (2 : ℕ) ^ 2 ^ (s+n)
    let b := fun n => 1 + (2 * D n + m n) / (2 * m n)
    let P := fun n => (D n : ℝ) / a n
    (∀ n, 0 < D n ∧ 0 < m n ∧ D (n+1) = D n * b n ∧ m (n+1) + D n = b n * m n) →
    Tendsto (fun n => Nat.gcd (D n) (m n)) atTop atTop →
    Tendsto (fun n => (b n : ℝ) / a n) atTop (𝓝 1) →
    Tendsto (fun n => (a n : ℝ) * ((m n : ℝ) / D n)) atTop (𝓝 1) →
    Tendsto (fun n => (m (n+1) : ℝ) / m n) atTop (𝓝 1) →
    (∀ K U : ℕ, ∃ n ≥ U, ∀ r : ℤ,
      (m (n+1) : ℤ) ∣ (b n : ℤ)^2 - r → (K : ℤ) < |r|) →
    (∀ W : ℝ, 0 ≤ W → ∃ p : ℕ, 0 < p ∧ ∃ x : ℝ, 0 ≤ x ∧ ∀ t : ℕ, ∃ n : ℕ,
      (∀ i ≤ n, P i ≤ x + t * p) ∧ x + t * p < P (n+1) ∧ P n + W < P (n+1)) →
    False

lemma obstruction : H1 := by
  intro b D m hm hD hd hp hb hr hu
  exact ⟨gaps hm hD hd hb, signed_residues hm hD hp hb hr hu⟩

lemma orbit (h₁ : H1) (h₂ : H2) (h₃ : H3) (s : ℕ)
    (b D m : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hb' : Tendsto b atTop atTop)
    (hd : ∀ n, 0 < D n) (hp : ∀ n, 0 < m n)
    (hm : ∀ n, m (n+1) + D n = b n * m n) (hD : ∀ n, D (n+1) = D n * b n)
    (hr : Tendsto (fun n => (b n : ℝ) / ((2 ^ 2 ^ (s+n) : ℕ) : ℝ)) atTop (𝓝 1))
    (ht : ∀ n, 0 < T n) (hs : ∀ n, T n = 1 / b n + T (n+1))
    (hlim : Tendsto (fun n => ((2 ^ 2 ^ (s+n) : ℕ) : ℝ) * T n) atTop (𝓝 1))
    (he : ∀ n, (m n : ℝ) = D n * T n)
    (hu : ∀ A L : ℕ, ∃ n ≥ L, A < m n)
    (hround : ∀ n, b n = 1 + (2*D n + m n) / (2*m n))
    (hc : (∀ n, Nat.Coprime (D n) (m n)) ∨ Tendsto (fun n => Nat.gcd (D n) (m n)) atTop atTop) :
    False := by
  let a := fun n : ℕ => (2 : ℕ) ^ 2 ^ (s+n)
  have ha (n : ℕ) : 2 ≤ a n := Nat.le_self_pow (by positivity) 2
  have ha' (n : ℕ) : a (n+1) = a n * a n := by
    unfold a
    rw [← Nat.add_assoc, pow_succ (2 : ℕ) (s+n), mul_two, pow_add]
  have hmr := scaled_ratio (a := a) (fun i => by have := ha i; omega) ha' hD hd hr ht hlim he
  obtain ⟨hgap, hres⟩ := h₁ b D m hm hD hd hp hb' hmr hu
  have hrec := records ha ha' hb hD hd hr ht hs hlim he hu hgap
  have htrack : Tendsto (fun n => (a n : ℝ) * ((m n : ℝ) / D n)) atTop (𝓝 1) := by
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change (a n : ℝ) * T n = (a n : ℝ) * ((m n : ℝ) / D n)
    rw [he, mul_div_cancel_left₀ _ (show (D n : ℝ) ≠ 0 by exact_mod_cast (hd n).ne')]
  have h := fun n => And.intro (hd n) (And.intro (hp n) (And.intro (hD n) (hm n)))
  rcases hc with hco | hco
  · have h₂' := h₂ s D m
    simp only [← hround] at h₂'
    exact h₂' h hco (coprime_terms hm hD hco) hr htrack hmr hres hrec
  · have h₃' := h₃ s D m
    simp only [← hround] at h₃'
    exact h₃' h hco hr htrack hmr hres hrec

lemma to_orbit (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (b D m : ℕ → ℕ) (T : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hb' : Tendsto b atTop atTop)
    (hd : ∀ n, 0 < D n) (hp : ∀ n, 0 < m n)
    (hm : ∀ n, m (n+1) + D n = b n * m n) (hD : ∀ n, D (n+1) = D n * b n)
    (hr : Tendsto (fun n => (b n : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1))
    (ht : ∀ n, 0 < T n) (hs : ∀ n, T n = 1 / b n + T (n+1))
    (hlim : Tendsto (fun n => ((2 ^ 2 ^ n : ℕ) : ℝ) * T n) atTop (𝓝 1))
    (he : ∀ n, (m n : ℝ) = D n * T n)
    (hu : ∀ A L : ℕ, ∃ n ≥ L, A < m n) : False := by
  have ha' (n : ℕ) : (2 ^ 2 ^ (n+1) : ℕ) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by
    rw [pow_succ (2 : ℕ) n, mul_two, pow_add]
  have hmr := scaled_ratio (fun i => by positivity) ha' hD hd hr ht hlim he
  obtain ⟨U, hU⟩ := eventually_atTop.1 (rounded hm hb hp hmr)
  obtain ⟨s, hsU, g, hg, hgd, hc⟩ := normalize hm hD hp U
  let d := fun n => D (s+n) / g
  let v := fun n => m (s+n) / g
  have hdg (n : ℕ) : g * d n = D (s+n) := Nat.mul_div_cancel' (hgd n).1
  have hvg (n : ℕ) : g * v n = m (s+n) := Nat.mul_div_cancel' (hgd n).2
  have hsh : Tendsto (fun n : ℕ => s+n) atTop atTop := by
    simpa only [add_comm s] using tendsto_add_atTop_nat s
  refine orbit h₁ h₂ h₃ s (fun n => b (s+n)) d v (fun n => T (s+n))
    (fun _ => hb _) (hb'.comp hsh) ?_ ?_ ?_ ?_ (hr.comp hsh) (fun _ => ht _)
    (fun n => hs (s+n)) (hlim.comp hsh) ?_ ?_ ?_ hc
  · intro n
    exact Nat.div_pos (Nat.le_of_dvd (hd _) (hgd n).1) hg
  · intro n
    exact Nat.div_pos (Nat.le_of_dvd (hp _) (hgd n).2) hg
  · intro n
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add, hvg, hdg, mul_left_comm g, hvg]
    exact hm (s+n)
  · intro n
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [hdg, ← mul_assoc, hdg]
    exact hD (s+n)
  · intro n
    apply mul_left_cancel₀ (show (g : ℝ) ≠ 0 by exact_mod_cast hg.ne')
    have hvr : (g : ℝ) * v n = m (s+n) := by exact_mod_cast hvg n
    have hdr : (g : ℝ) * d n = D (s+n) := by exact_mod_cast hdg n
    rw [hvr, ← mul_assoc, hdr, he]
  · intro A L
    obtain ⟨j, hj, hbig⟩ := hu (g*A) (s+L)
    refine ⟨j-s, by omega, ?_⟩
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [hvg, Nat.add_sub_of_le (by omega)]
    exact hbig
  · intro n
    unfold v d
    rw [rounded_div hg (hgd n).1 (hgd n).2]
    exact hU (s+n) (by omega)

lemma b_large {b : ℕ → ℕ} (hb : ∀ n, 0 < b n)
    (hr : Tendsto (fun n => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1)) :
    Tendsto b atTop atTop := by
  apply tendsto_atTop.2
  intro A
  filter_upwards [eventually_ge_atTop (2*A),
      hr.eventually (eventually_le_nhds (show (1:ℝ) < 2 by norm_num))] with n hn h
  have hp : 0 < (b n : ℝ) := by exact_mod_cast hb n
  have h' : 2 ^ 2 ^ n ≤ 2 * b n := by exact_mod_cast (div_le_iff₀ hp).mp h
  have h₁ : n < 2 ^ n := Nat.lt_two_pow_self
  have h₂ : (2 : ℕ) ^ n < 2 ^ 2 ^ n := Nat.lt_two_pow_self
  omega

lemma scale_product (n : ℕ) :
    (2 ^ 2 ^ n : ℕ) = 2 * ∏ i ∈ Finset.range n, (2 ^ 2 ^ i : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, pow_succ (2:ℕ) n, mul_two, pow_add]

lemma rational_data (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hno : ¬ ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
        (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n))
    (hrat : Tendsto (fun n => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (r : ℚ) (hratSum : (r : ℝ) = ∑' n, (1 : ℝ) / (b n : ℝ)) :
    ∃ (D m : ℕ → ℕ) (T : ℕ → ℝ),
      (∀ n, D n = r.den * ∏ i ∈ Finset.range n, b i) ∧
      (∀ n, 0 < D n) ∧ (∀ n, 0 < m n) ∧
      (∀ n, m (n+1) + D n = b n * m n) ∧ (∀ n, D (n+1) = D n * b n) ∧
      Tendsto (fun n => (b n : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) ∧
      (∀ n, 0 < T n) ∧ (∀ n, T n = 1 / b n + T (n+1)) ∧
      Tendsto (fun n => ((2 ^ 2 ^ n : ℕ) : ℝ) * T n) atTop (𝓝 1) ∧
      (∀ n, (m n : ℝ) = D n * T n) ∧ (∀ A L : ℕ, ∃ n ≥ L, A < m n) := by
  have hr : Tendsto (fun n => (b n : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hsum := Erdos263P1Lcm.summable_inv_b hb hr
  let D := fun n => r.den * ∏ i ∈ Finset.range n, b i
  let T := fun n => ∑' k : ℕ, (1 : ℝ) / (b (n+k) : ℝ)
  have hq : 0 < r.den := r.pos
  have hD (n : ℕ) : D (n+1) = D n * b n := by
    unfold D
    rw [Finset.prod_range_succ, mul_assoc]
  have hd (n : ℕ) : 0 < D n := Nat.mul_pos hq (Finset.prod_pos (fun i _ => hb i))
  have ht : ∀ n, 0 < T n := OMA.R_Erdos263_erdos_263_parts_i_R2.OMA263G.T_pos b hb hsum
  have hs : ∀ n, T n = 1 / b n + T (n+1) := OMA.R_Erdos263_erdos_263_parts_i_R2.OMA263.tail_split b hsum
  have hs0 : (∑' n, (1 : ℝ) / (b n : ℝ)) = (r.num : ℝ) / r.den := by
    rw [← hratSum, Rat.cast_def]
  have hint (n : ℕ) : ∃ z : ℤ, (D n : ℝ) * T n = z := by
    unfold D T
    rw [Nat.cast_mul, Nat.cast_prod, mul_assoc]
    exact OMA.R_Erdos263_erdos_263_parts_i_R2.OMA263.q_BM_TM_int b hb hsum r.num r.den hq hs0 n
  obtain ⟨m, hp, he⟩ := Tail263.to_nat hd ht hint
  have hm := recurrence hb hD hs he
  have hle (n : ℕ) : (∏ i ∈ Finset.range n, b i) ≤ D n := Nat.le_mul_of_pos_left _ hq
  have hu := large_numerators (fun _ => by positivity) scale_product hr hno hle hm
  exact ⟨D, m, T, fun _ => rfl, hd, hp, hm, hD, hr, ht, hs,
    OMA.R_Erdos263_erdos_263_parts_i_R2.OMA263B.a_mul_T_tendsto_one b hb hrat hsum, he, hu⟩

/-- A concrete subfamily. It suffices to bound upward jumps *only when setting a
strict new record* for B n / a n. No global bound on the product ratio is needed. -/
lemma irrational_of_record_bound (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)
    (hrat : Tendsto (fun n => ((2 ^ 2 ^ n : ℕ) : ℝ) / (b n : ℝ)) atTop (𝓝 1))
    (hbound :
      let P := fun n => (((∏ i ∈ Finset.range n, b i) : ℕ) : ℝ) / ((2 ^ 2 ^ n : ℕ) : ℝ)
      ∃ W : ℝ, 0 ≤ W ∧ ∀ n, (∀ i ≤ n, P i < P (n+1)) → P (n+1) ≤ P n + W) :
    Irrational (∑' n : ℕ, (1 : ℝ) / b n) := by
  by_cases h : ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ,
      (∏ n ∈ Finset.range M, b n) ≤ C * (∏ n ∈ Finset.range M, 2 ^ 2 ^ n)
  · exact OMA.R_Erdos263_erdos_263_parts_i_R4.union_branch b hb (Or.inl h) hrat
  rw [Irrational]
  rintro ⟨r, hsum⟩
  obtain ⟨D, m, T, hdef, hd, hp, hm, hD, hr, ht, hs, hlim, he, hu⟩ :=
    rational_data b hb h hrat r hsum
  obtain ⟨W, hw, hW⟩ := hbound
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have ha (n : ℕ) : 2 ≤ (2 ^ 2 ^ n : ℕ) := Nat.le_self_pow (by positivity) 2
  have ha' (n : ℕ) : (2 ^ 2 ^ (n+1) : ℕ) = 2 ^ 2 ^ n * 2 ^ 2 ^ n := by
    rw [pow_succ (2 : ℕ) n, mul_two, pow_add]
  obtain ⟨p, _, x, _, hcross⟩ := records ha ha' hb hD hd hr ht hs hlim he hu
    (gaps hm hD hd (b_large hb hrat)) (r.den * W) (by positivity)
  obtain ⟨n, hn, hx, hj⟩ := hcross 0
  let P := fun i => (((∏ j ∈ Finset.range i, b j) : ℕ) : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ)
  have hscale (i : ℕ) : (D i : ℝ) / ((2 ^ 2 ^ i : ℕ) : ℝ) = r.den * P i := by
    rw [hdef, Nat.cast_mul, mul_div_assoc]
  have hrecord (i : ℕ) (hi : i ≤ n) : P i < P (n+1) := by
    apply lt_of_mul_lt_mul_left _ hq.le
    rw [← hscale, ← hscale]
    exact (hn i hi).trans_lt hx
  apply hj.not_ge
  simp only [hscale, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hW n hrecord) hq.le

theorem main : H1 → H2 → H3 → OMA.R_Erdos263_erdos_263_parts_i_R4.H1 := by
  intro h₁ h₂ h₃ b hb hno _ hrat
  rw [Irrational]
  rintro ⟨r, hratSum⟩
  obtain ⟨D, m, T, _, hd, hp, hm, hD, hr, ht, hs, hlim, he, hu⟩ :=
    rational_data b hb hno hrat r hratSum
  exact to_orbit h₁ h₂ h₃ b D m T hb (b_large hb hrat) hd hp hm hD hr ht hs hlim he hu

end OMA.R_Erdos263_erdos_263_parts_i_R4_H1_R2
