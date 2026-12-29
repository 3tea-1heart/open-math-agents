import FormalConjectures.ErdosProblems.«5»
import Mathlib

/- Pintz 定理。把有理平移逼近的连续素数对转成素数间距的聚点，
再用聚点集的闭性排除任意靠近零的空隙。
Adapted from lefttosolve2/open-math-agents, 1dfabc238a07b4de63c02df1671fd074931494eb,
Erdos5.erdos_5.variants.pintz, reductions R1 and R1.H1.R3,
proofs R1.H2, R1.H1.R3.H1 and R1.H1.R3.H2 (Apache 2.0).
Combined and shortened here, with unused estimates removed. -/

/- A finite pattern theorem only for rapidly separated shifts in the unit
interval suffices. If a closed set misses points arbitrarily close to zero
from the right, inductively choose smaller such points so that every positive
difference also stays in the open complement. -/

namespace PintzLimits

open Erdos5 Filter Real Set
open scoped Topology

/-- A weak finite-shift sieve restricted to positive, lacunary shifts below one. -/
def H1 : Prop := ∃ m : ℕ, ∀ β : Fin (m+2) → ℝ, (∀ i, 0 < β i ∧ β i < 1) →
    (∀ i j, i< j → 2*β i < β j) → ∃ i j, i< j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
    Tendsto (fun k => (primeGap (n k):ℝ) / log (Nat.nth Nat.Prime (n k))) atTop (𝓝 (β j-β i))

/-- Prime and index logarithms are asymptotically equivalent. -/
def H2 : Prop := Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n) / log n) atTop (𝓝 1)

lemma avoid {S : Set ℝ} (closed : IsClosed S) (miss : ∃ᶠ x in 𝓝[>] (0:ℝ), x ∉ S)
    (m : ℕ) : ∃ β : Fin m → ℝ, (∀ i, 0 < β i ∧ β i < 1 ∧ β i ∉ S) ∧
      ∀ i j, i< j → 2*β i < β j ∧ β j-β i ∉ S := by
  induction m with
  | zero => exact ⟨Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i)⟩
  | succ m ih =>
    obtain ⟨β,hβ,old⟩ := ih
    have nb (i : Fin m) : ∀ᶠ y in 𝓝[>] (0:ℝ), 2*y < β i ∧ β i-y ∉ S := by
      have h₁ : ∀ᶠ y in 𝓝[>] (0:ℝ), y < β i/2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [(hβ i).1]))
      have h₂ : Tendsto (fun y : ℝ => β i-y) (𝓝[>] 0) (𝓝 (β i)) := by
        have idh : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [sub_zero] using (tendsto_const_nhds (x := β i)).sub idh
      filter_upwards [h₁,h₂ (closed.isOpen_compl.mem_nhds (hβ i).2.2)] with y hy h
      exact ⟨by linarith,h⟩
    have near : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨y,hy,hy01,hyβ⟩ := (miss.and_eventually (near.and
      (eventually_all.mpr nb))).exists
    refine ⟨Fin.cons y β,?_,?_⟩
    · intro i
      exact Fin.cases ⟨hy01.1,hy01.2,hy⟩ hβ i
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · intro h; exact (lt_irrefl _ h).elim
      · intro _; exact hyβ b
      · intro h; exact (Fin.not_lt_zero _ h).elim
      · intro h; exact old a b (Fin.succ_lt_succ_iff.mp h)

theorem main : H1 → H2 → type_of% @Erdos5.erdos_5.variants.pintz := by
  rintro ⟨m,sieve⟩ scale
  by_contra fail
  have miss : ∃ᶠ x in 𝓝[>] (0:ℝ), x ∉ limitPointSet := by
    by_contra! h
    obtain ⟨c,hc,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    apply fail
    exact ⟨c,hc,by rw [← closure_Ioo hc.ne]; exact isClosed_limitPointSet.closure_subset_iff.mpr hs⟩
  obtain ⟨β,hβ,avoid⟩ := avoid isClosed_limitPointSet miss (m+2)
  obtain ⟨i,j,hij,n,hn,hl⟩ := sieve β (fun i => ⟨(hβ i).1,(hβ i).2.1⟩)
    (fun i j h => (avoid i j h).1)
  apply (avoid i j hij).2
  apply (mem_limitPointSet_iff _).2
  refine ⟨n,hn,?_⟩
  have hh := hl.mul (scale.comp hn.tendsto_atTop)
  rw [mul_one] at hh
  apply hh.congr
  intro k
  have hp : 0 < log (Nat.nth Nat.Prime (n k)) :=
    Real.log_pos (by exact_mod_cast (Nat.prime_nth_prime (n k)).one_lt)
  simp [normalizedGap,div_mul_div_cancel₀,hp.ne']

end PintzLimits

section
-- Reduction Erdos5.erdos_5.variants.pintz.R1.H1.R3 of step Erdos5.erdos_5.variants.pintz.R1.H1
-- Credit: @ordinarybob

/- Split step Erdos5.erdos_5.variants.pintz.R1.H1 into Bombieri-Vinogradov (H1) and a
finite-scale rational-shift consecutive-prime theorem (H2) obtained via the Maynard-Tao sieve
and an elementary upper bound on intervening primes. All glue is proved here: lacunary
compression below c0, rational approximation of real tuples, shift-to-gap log conversion,
and infinite-fiber subsequence extraction. -/

open Erdos5 Filter Set
open scoped Topology

namespace PintzShifts

/-- Bombieri-Vinogradov theorem in theta form for arbitrary coprime residues. -/
def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, (a q).Coprime q) →
    (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
        Real.log p - x / (q.totient : ℝ)|) ≤ C * x / Real.log x ^ A

/-- From Bombieri-Vinogradov, there exist a fixed tuple size k >= 2 and c0 in (0, 1] such that
any strictly increasing rational tuple in [0, c0) is realized arbitrarily far out by shifts
containing a pair of consecutive primes. -/
def H2 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ B C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, (a q).Coprime q) →
    (∑ q ∈ Finset.Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
      |∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a q % q),
        Real.log p - x / (q.totient : ℝ)|) ≤ C * x / Real.log x ^ A) →
  ∃ (k : ℕ) (c₀ : ℝ), 2 ≤ k ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
    ∀ (Q : ℕ) (a : Fin k → ℕ), 0 < Q → StrictMono a →
      (∀ i, (a i : ℝ) < c₀ * (Q : ℝ)) →
      ∀ ε > (0 : ℝ), ∀ X : ℕ,
        ∃ (n : ℕ) (h : Fin k → ℕ), X ≤ n ∧ StrictMono h ∧
          (∀ i, |(h i : ℝ) / Real.log (n : ℝ) - (a i : ℝ) / (Q : ℝ)| < ε) ∧
          ∃ i j : Fin k, i < j ∧ ∃ r : ℕ,
            Nat.nth Nat.Prime r = n + h i ∧ Nat.nth Nat.Prime (r + 1) = n + h j

lemma log_le_sqrt_r3 {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have h : 0 < Real.sqrt x / 2 := by positivity
  have heq : Real.log (Real.sqrt x / 2) = Real.log x / 2 - Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hx.le]
  linarith only [Real.log_le_sub_one_of_pos h, heq, Real.log_two_lt_d9]

lemma lacunary_pow_le {N : ℕ} {β : Fin N → ℝ}
    (hlac : ∀ i j : Fin N, i < j → 2 * β i < β j) :
    ∀ (d i : ℕ) (hi : i + d < N), (2 : ℝ) ^ d * β ⟨i, by omega⟩ ≤ β ⟨i + d, hi⟩ := by
  intro d
  induction d with
  | zero =>
    intro i hi
    simp
  | succ d ih =>
    intro i hi
    have hprev := ih i (by omega)
    have hstep := hlac ⟨i + d, by omega⟩ ⟨i + (d + 1), hi⟩ (by simp [Fin.lt_def])
    rw [pow_succ']
    linarith

lemma approx_tuple_by_rationals {k : ℕ} {c₀ : ℝ} (β : Fin k → ℝ)
    (hβ : ∀ i, 0 < β i ∧ β i < c₀) (hmono : StrictMono β)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q : ℕ) (a : Fin k → ℕ), 0 < Q ∧ StrictMono a ∧
      (∀ i, (a i : ℝ) < c₀ * (Q : ℝ)) ∧
      (∀ i, |(a i : ℝ) / (Q : ℝ) - β i| < δ) := by
  have hclose : ∀ᶠ Q : ℕ in atTop, ∀ i : Fin k,
      |(⌊(Q : ℝ) * β i⌋₊ : ℝ) / (Q : ℝ) - β i| < δ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_gt_atTop ⌈1 / δ⌉₊] with Q hQ
    have hQpos : (0 : ℝ) < (Q : ℝ) := by
      have : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hQ
      exact_mod_cast this
    have h1 : 1 / δ < (Q : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hQ)
    have hinv : 1 / (Q : ℝ) < δ := by
      rw [div_lt_iff₀ hQpos]
      have := (div_lt_iff₀ hδ).mp h1
      linarith
    have hnn : 0 ≤ (Q : ℝ) * β i := mul_nonneg hQpos.le (hβ i).1.le
    have hfl_le : (⌊(Q : ℝ) * β i⌋₊ : ℝ) ≤ (Q : ℝ) * β i := Nat.floor_le hnn
    have hfl_gt : (Q : ℝ) * β i - 1 < (⌊(Q : ℝ) * β i⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((Q : ℝ) * β i)]
    have hdiv_le : (⌊(Q : ℝ) * β i⌋₊ : ℝ) / (Q : ℝ) ≤ β i := by
      rw [div_le_iff₀ hQpos]; linarith
    have hdiv_gt : β i - 1 / (Q : ℝ) < (⌊(Q : ℝ) * β i⌋₊ : ℝ) / (Q : ℝ) := by
      rw [lt_div_iff₀ hQpos]
      have : (β i - 1 / (Q : ℝ)) * (Q : ℝ) = (Q : ℝ) * β i - 1 := by field_simp
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have hstrict : ∀ᶠ Q : ℕ in atTop, ∀ p : Fin k × Fin k,
      p.1 < p.2 → ⌊(Q : ℝ) * β p.1⌋₊ < ⌊(Q : ℝ) * β p.2⌋₊ := by
    apply eventually_all.mpr
    intro p
    by_cases hp : p.1 < p.2
    · have hgap : 0 < β p.2 - β p.1 := sub_pos.mpr (hmono hp)
      filter_upwards [eventually_gt_atTop ⌈1 / (β p.2 - β p.1)⌉₊] with Q hQ _
      have hQpos : (0 : ℝ) < (Q : ℝ) := by
        have : 0 < Q := lt_of_le_of_lt (Nat.zero_le _) hQ
        exact_mod_cast this
      have h1 : 1 / (β p.2 - β p.1) < (Q : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hQ)
      have hdiff : 1 < (Q : ℝ) * (β p.2 - β p.1) := by
        have := (div_lt_iff₀ hgap).mp h1
        linarith
      have hnn1 : 0 ≤ (Q : ℝ) * β p.1 := mul_nonneg hQpos.le (hβ p.1).1.le
      have hfl1 : (⌊(Q : ℝ) * β p.1⌋₊ : ℝ) ≤ (Q : ℝ) * β p.1 := Nat.floor_le hnn1
      have hlt_real : ((⌊(Q : ℝ) * β p.1⌋₊ + 1 : ℕ) : ℝ) < (Q : ℝ) * β p.2 := by
        push_cast; linarith
      exact Nat.lt_of_succ_le (Nat.le_floor hlt_real.le)
    · filter_upwards with Q hlt
      exact (hp hlt).elim
  obtain ⟨Q, hQ0, hQc, hQs⟩ :=
    ((eventually_gt_atTop 0).and (hclose.and hstrict)).exists
  refine ⟨Q, fun i => ⌊(Q : ℝ) * β i⌋₊, hQ0, fun i j hij => hQs (i, j) hij, ?_, hQc⟩
  intro i
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ0
  have hfl : (⌊(Q : ℝ) * β i⌋₊ : ℝ) ≤ (Q : ℝ) * β i :=
    Nat.floor_le (mul_nonneg hQpos.le (hβ i).1.le)
  have hlt : (Q : ℝ) * β i < c₀ * (Q : ℝ) := by
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (hβ i).2 hQpos
  linarith

lemma approx_gap_of_shifts_r3 {k : ℕ} {β : Fin k → ℝ} (hβ : ∀ r, 0 < β r ∧ β r < 1)
    {h : Fin k → ℕ} (hh : StrictMono h) {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hn16 : 16 ≤ n) (hnlog : 4 / ε < Real.log n)
    (happrox : ∀ r, |(h r : ℝ) / Real.log n - β r| < ε / 4)
    {i j : Fin k} (hij : i < j) :
    |((h j - h i : ℕ) : ℝ) / Real.log ((n + h i : ℕ) : ℝ) - (β j - β i)| < ε := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hbound (r : Fin k) : (h r : ℝ) / Real.log n < 2 := by
    have := (abs_lt.mp (happrox r)).2
    linarith [(hβ r).2]
  have hhi_le : (h i : ℝ) ≤ 2 * Real.log n := by
    have := (div_lt_iff₀ hlogn).mp (hbound i)
    linarith
  have h2log_le_n : 2 * Real.log n ≤ (n : ℝ) := by
    have hs := log_le_sqrt_r3 hn0
    have hsq : 2 * Real.sqrt n ≤ n := by
      have : (2 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn0.le]; norm_num; linarith
      nlinarith [Real.mul_self_sqrt hn0.le]
    linarith
  have hnhi_ge : (n : ℝ) ≤ ((n + h i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n (h i)
  have hnhi_le : ((n + h i : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    linarith
  have hlog_ge : Real.log n ≤ Real.log ((n + h i : ℕ) : ℝ) := Real.log_le_log hn0 hnhi_ge
  have hlog_le : Real.log ((n + h i : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    have h1 := Real.log_le_log (by linarith) hnhi_le
    rw [Real.log_mul (by norm_num) hn0.ne'] at h1
    linarith
  have hlogp0 : 0 < Real.log ((n + h i : ℕ) : ℝ) := lt_of_lt_of_le hlogn hlog_ge
  set A : ℝ := ((h j - h i : ℕ) : ℝ)
  have hcast : A = (h j : ℝ) - (h i : ℝ) := Nat.cast_sub (hh.monotone hij.le)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have hAdiv : A / Real.log n ≤ 2 := by
    rw [hcast, sub_div]
    have h1 := hbound j
    have h2 : 0 ≤ (h i : ℝ) / Real.log n := by positivity
    linarith
  have hdiff1 : |A / Real.log n - (β j - β i)| < ε / 2 := by
    have heq : A / Real.log n - (β j - β i) =
        ((h j : ℝ) / Real.log n - β j) - ((h i : ℝ) / Real.log n - β i) := by
      rw [hcast, sub_div]; ring
    rw [heq]
    calc
      |((h j : ℝ) / Real.log n - β j) - ((h i : ℝ) / Real.log n - β i)|
          ≤ |(h j : ℝ) / Real.log n - β j| + |(h i : ℝ) / Real.log n - β i| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add (happrox j) (happrox i)
      _ = ε / 2 := by ring
  have hdiff2 : |A / Real.log ((n + h i : ℕ) : ℝ) - A / Real.log n| < ε / 2 := by
    have hnonpos : A / Real.log ((n + h i : ℕ) : ℝ) ≤ A / Real.log n :=
      div_le_div_of_nonneg_left hA0 hlogn hlog_ge
    rw [abs_of_nonpos (sub_nonpos.mpr hnonpos), neg_sub]
    have heq : A / Real.log n - A / Real.log ((n + h i : ℕ) : ℝ) =
        (A / Real.log n) * ((Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
          Real.log ((n + h i : ℕ) : ℝ)) := by
      field_simp
    rw [heq]
    have hnum : Real.log ((n + h i : ℕ) : ℝ) - Real.log n ≤ 1 := by
      linarith [Real.log_two_lt_d9]
    have hfrac : (Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
        Real.log ((n + h i : ℕ) : ℝ) ≤ 1 / Real.log n := by
      calc
        (Real.log ((n + h i : ℕ) : ℝ) - Real.log n) / Real.log ((n + h i : ℕ) : ℝ)
            ≤ 1 / Real.log ((n + h i : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogp0.le
        _ ≤ 1 / Real.log n := one_div_le_one_div_of_le hlogn hlog_ge
    have hprod : (A / Real.log n) * ((Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
        Real.log ((n + h i : ℕ) : ℝ)) ≤ 2 / Real.log n := by
      calc
        (A / Real.log n) * ((Real.log ((n + h i : ℕ) : ℝ) - Real.log n) /
            Real.log ((n + h i : ℕ) : ℝ))
            ≤ 2 * (1 / Real.log n) :=
          mul_le_mul hAdiv hfrac (by positivity) (by norm_num)
        _ = 2 / Real.log n := by ring
    have hlt : 2 / Real.log n < ε / 2 := by
      rw [div_lt_iff₀ hlogn]
      have h4 := (div_lt_iff₀ hε0).mp hnlog
      linarith
    linarith
  calc
    |A / Real.log ((n + h i : ℕ) : ℝ) - (β j - β i)|
        = |(A / Real.log ((n + h i : ℕ) : ℝ) - A / Real.log n) +
            (A / Real.log n - (β j - β i))| := by ring_nf
    _ ≤ |A / Real.log ((n + h i : ℕ) : ℝ) - A / Real.log n| +
          |A / Real.log n - (β j - β i)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff2 hdiff1
    _ = ε := by ring

theorem main : H1 → H2 → PintzLimits.H1 := by
  intro h1 h2
  obtain ⟨k, c₀, hk2, hc₀_pos, hc₀_le, hcore⟩ := h2 h1
  let s : ℕ := ⌈1 / c₀⌉₊ + 1
  have hs_pow : 1 / c₀ < (2 : ℝ) ^ s := by
    have h1 : 1 / c₀ ≤ (⌈1 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (⌈1 / c₀⌉₊ : ℝ) < (s : ℝ) := by dsimp [s]; push_cast; linarith
    linarith
  refine ⟨k + s, fun β hβ hlac => ?_⟩
  let β' : Fin k → ℝ := fun i => β ⟨i.val, by omega⟩
  have hβ'_c₀ : ∀ i : Fin k, 0 < β' i ∧ β' i < c₀ := by
    intro i
    refine ⟨(hβ ⟨i.val, by omega⟩).1, ?_⟩
    have hpow := lacunary_pow_le hlac s i.val (by omega)
    have hlt1 : β ⟨i.val + s, by omega⟩ < 1 := (hβ ⟨i.val + s, by omega⟩).2
    have hprod : (2 : ℝ) ^ s * β' i < 1 := lt_of_le_of_lt hpow hlt1
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hdiv : β' i < 1 / (2 : ℝ) ^ s := by
      rw [lt_div_iff₀ h2pos]; linarith
    have hinv : 1 / (2 : ℝ) ^ s < c₀ := by
      rw [div_lt_iff₀ h2pos]
      have := (div_lt_iff₀ hc₀_pos).mp hs_pow
      linarith
    linarith
  have hβ'_one : ∀ i : Fin k, 0 < β' i ∧ β' i < 1 := fun i =>
    ⟨(hβ'_c₀ i).1, lt_of_lt_of_le (hβ'_c₀ i).2 hc₀_le⟩
  have hβ'_mono : StrictMono β' := by
    intro i j hij
    have hlt : (⟨i.val, by omega⟩ : Fin (k + s + 2)) < ⟨j.val, by omega⟩ :=
      Fin.mk_lt_mk.mpr hij
    have h2 := hlac ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt
    linarith [(hβ'_c₀ i).1]
  have hex : ∀ u : ℕ, ∃ p : Fin k × Fin k, p.1 < p.2 ∧ ∃ r : ℕ, u ≤ r ∧
      |(primeGap r : ℝ) / Real.log (Nat.nth Nat.Prime r : ℝ) - (β' p.2 - β' p.1)| <
        1 / ((u : ℝ) + 1) := by
    intro u
    set ε : ℝ := 1 / ((u : ℝ) + 1) with hεdef
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) u]
    obtain ⟨Q, a, hQ, ha_mono, ha_lt, ha_approx⟩ :=
      approx_tuple_by_rationals β' hβ'_c₀ hβ'_mono (show 0 < ε / 8 by positivity)
    set X : ℕ := max 16 (max (⌈Real.exp (4 / ε)⌉₊ + 1) (Nat.nth Nat.Prime u + 1)) with hXdef
    obtain ⟨n, h, hnX, hh_mono, hh_approx, i, j, hij, r, hr, hr1⟩ :=
      hcore Q a hQ ha_mono ha_lt (ε / 8) (by positivity) X
    have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hnX
    have hnexp : Real.exp (4 / ε) < (n : ℝ) := by
      have h1 : ⌈Real.exp (4 / ε)⌉₊ + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnX
      have h2 : Real.exp (4 / ε) ≤ (⌈Real.exp (4 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈Real.exp (4 / ε)⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast h1
      linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnlog : 4 / ε < Real.log n := (Real.lt_log_iff_exp_lt hn0).mpr hnexp
    have happrox : ∀ t : Fin k, |(h t : ℝ) / Real.log n - β' t| < ε / 4 := by
      intro t
      have htri := abs_add_le ((h t : ℝ) / Real.log n - (a t : ℝ) / (Q : ℝ))
        ((a t : ℝ) / (Q : ℝ) - β' t)
      have heq : (h t : ℝ) / Real.log n - β' t =
          ((h t : ℝ) / Real.log n - (a t : ℝ) / (Q : ℝ)) +
          ((a t : ℝ) / (Q : ℝ) - β' t) := by ring
      rw [heq]
      linarith [htri, hh_approx t, ha_approx t]
    have hgap : primeGap r = h j - h i := by
      unfold primeGap
      rw [hr, hr1]
      omega
    have hur : u ≤ r := by
      have h1 : Nat.nth Nat.Prime u + 1 ≤ n :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnX
      have hlt : Nat.nth Nat.Prime u < Nat.nth Nat.Prime r := by rw [hr]; omega
      exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp hlt).le
    refine ⟨(i, j), hij, r, hur, ?_⟩
    rw [hgap, hr]
    exact approx_gap_of_shifts_r3 hβ'_one hh_mono hε0 hε1 hn16 hnlog happrox hij
  choose p hp_lt r hur hdist using hex
  obtain ⟨⟨i, j⟩, hinf0⟩ := Finite.exists_infinite_fiber p
  have hinf : (p ⁻¹' {(i, j)}).Infinite := Set.infinite_coe_iff.mp hinf0
  obtain ⟨u₀, hu₀⟩ := hinf.nonempty
  have hij : i < j := by
    have h := hp_lt u₀
    have heq : p u₀ = (i, j) := hu₀
    simpa [heq] using h
  have hcl : MapClusterPt (β' j - β' i) atTop
      (fun t : ℕ => (primeGap t : ℝ) / Real.log (Nat.nth Nat.Prime t : ℝ)) := by
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
    intro δ hδ
    rw [frequently_atTop]
    intro K
    obtain ⟨u, hu_mem, hu_gt⟩ := hinf.exists_gt (max K ⌈1 / δ⌉₊)
    have hpu : p u = (i, j) := hu_mem
    have hku : K ≤ r u := le_trans (le_trans (le_max_left _ _) hu_gt.le) (hur u)
    refine ⟨r u, hku, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 := hdist u
    rw [hpu] at h1
    have h2 : 1 / ((u : ℝ) + 1) ≤ δ := by
      have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hgt : (⌈1 / δ⌉₊ : ℝ) < (u : ℝ) := by
        exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hu_gt
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ hδ).mp hceil
      nlinarith
    linarith
  obtain ⟨seq, hseq_mono, hseq_lim⟩ := hcl.tendsto_subseq
  refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, Fin.mk_lt_mk.mpr hij,
    seq, hseq_mono, hseq_lim⟩

end PintzShifts
end

open Filter Real Topology in
theorem primeIndexLog : PintzLimits.H2 := by
  show Tendsto _ _ _
  have hp (n : ℕ) : (n : ℝ) ≤ Nat.nth Nat.Prime n := by exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)
  have T := tendsto_log_atTop.comp (tendsto_atTop_mono hp tendsto_natCast_atTop_atTop)
  have E := ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := log 8)).div_atTop T).add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp T))).congr' (f₂ := fun n : ℕ => (log (Nat.nth Nat.Prime n) - log 8 - log (log (Nat.nth Nat.Prime n))) / log (Nat.nth Nat.Prime n)) (Eventually.of_forall fun n => by
    have : 0 < log (Nat.nth Nat.Prime n : ℝ) := log_pos (by exact_mod_cast (Nat.prime_nth_prime n).one_lt)
    simp only [Function.comp, id]
    field_simp
    ring)
  have := tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun n : ℕ => log (n : ℝ) / log (Nat.nth Nat.Prime n)) (by simpa using E) tendsto_const_nhds (eventually_atTop.2 ⟨2, fun n hn => ?_⟩) (eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
  · simpa using this.inv₀ one_ne_zero
  all_goals
    set p := Nat.nth Nat.Prime n
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
    have hl := log_pos (by linarith : (1 : ℝ) < p)
  · have c := Chebyshev.pi_ge p
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime n), div_le_iff₀ hl] at c
    have : log (p + 1 : ℝ) ≤ log 2 + log p := by rw [← log_mul two_ne_zero (by positivity)]; exact log_le_log (by positivity) (by linarith)
    have : log 2 ≤ log (p : ℝ) := log_le_log two_pos h2
    have := log_two_gt_d9
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : log (p : ℝ) ≤ log (8 * n * log p) := log_le_log (by positivity) (by push_cast at c; nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) + 3 ≤ 4 * n by linarith) hl.le])
    rw [log_mul (by positivity) hl.ne', log_mul (by norm_num) (by positivity)] at this
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  · rw [div_le_one hl]
    exact log_le_log (by positivity) (hp n)

/- Bombieri-Vinogradov theorem in theta form (reused from merged proofs/Erdos5.erdos_5.variants.goldston_pintz_yildirim.lean under Apache 2.0). -/
-- Step Erdos5.erdos_5.variants.pintz.R1.H1.R3.H1: hypothesis H1 of reduction Erdos5.erdos_5.variants.pintz.R1.H1.R3
-- Credit: @ordinarybob
-- Reuses Bombieri-Vinogradov from merged proofs/Erdos5.erdos_5.variants.goldston_pintz_yildirim.lean
-- (preserving original Apache 2.0 attribution to OpenAI OAI.NumberTheory.PrimeGaps, @Kay0k1, @apullin, @mucoucah).
-- Problem: Erdos5.erdos_5.variants.goldston_pintz_yildirim (known)
-- Credit: @apullin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28348e95085fb6f74284d8fc2461edd5719d911c/proofs/Erdos5.erdos_5.variants.merikoski.R1.H1.lean (via LTS Wiki)
/- The analytic and consecutive-prime proof below is reused from @Kay0k1,
commit d8b929f90dcc9eda95faa88441bdcd96d7156a4c,
proofs/Erdos997.erdos_997.variants.irrational.lean. Original credits and
Apache 2.0 attribution are preserved. Its unused final Baire-category
argument is omitted. The final interval-surplus adapter follows @caa1982,
proofs/Erdos997.erdos_997.variants.irrational.R1.H1.R1.H2.lean. -/
/- The Bombieri–Vinogradov analysis uses the merged proof of
Erdos5.erdos_5.variants.hildebrand_maier.R2.H1, adapted there from
OpenAI's OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
under Apache 2.0. The discrete sieve is from the merged proof of
Erdos6.erdos_6.variants.decreasing.R1.H2 by mucoucah. The bounded-range estimate is
from the merged reduction Erdos427.erdos_427.variants.shiu.R2.H1.R1.
The residue-class construction uses the CRT argument in the merged
Erdos427.erdos_427.variants.shiu.R2 by mucoucah. The Baire argument adapts
the merged reduction Erdos997.erdos_997.variants.irrational.R1. -/

noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → AI, mem_range → AE, mem_erase → CM, mem_image → D2, card_le_card → BY, mem_Ico → D1, mem_insert → En, disjoint_left → Ey, Ico → EY, mem_union → ET, mem_insert_self → Fv, nonempty_iff_ne_empty → D3, mem_product → Fw, mem_insert_of_mem → GF, mem_singleton → GG, Icc → Ai, Ioc → Ah, range → Ag, univ → Af, mem_Icc → Av, mem_Ioc → Ax
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → AL, log_nonneg → Db, log_pos → Dq, log_pow → D0, log → Aa, sqrt → Ac
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → Aq, zeta → BA
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → E0
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → Ar, pos_of_ne_zero → CO, zero_le → De, le_of_dvd → CK, add_le_add_right → EZ, div_le_self → Ez, le_succ → ES, mul_pos → HH, cast_sub → Ev, mod_lt → Eo, div_mul_cancel → FH, one_le_iff_ne_zero → GH, sub_le → GR, le_div_iff_mul_le → GD, add_sub_cancel → FD, div_add_mod → FG
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → Er, sum_equiv → EW
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → Ae
open _root_ renaming mul_le_mul_of_nonneg_right → Ak
open _root_ renaming div_le_div_of_nonneg_right → B0
open _root_ renaming div_le_div_of_nonneg_left → CQ
open Finset renaming mem_filter → Abw, sum_le_sum_of_subset_of_nonneg → Abx, sum_le_sum → Aby, sum_congr → Abz, sum_nonneg → AbA, mem_sigma → AbB, sum_comm → AbC, sum_mul → AbD, mul_sum → AbE, sum_add_distrib → AbF, prod_congr → AbG, sum_const → AbH, sum_filter → AbI, prod_nonneg → AbJ, sum_sub_distrib → AbK, prod_pos → AbL, mem_powerset → AbM, prod_mul_distrib → AbN, prod_const → AbO, sum_div → AbP, prod_le_prod → AbQ, filter_subset → AbR, sum_eq_zero → AbS, card_univ → AbT, sum_range_succ → AbU
open Real renaming rpow_le_rpow_of_exponent_le → AbV, rpow_pos_of_pos → AbW, rpow_nonneg → AbX, rpow_natCast → AbY, rpow_mul_natCast → AbZ, log_le_log → Ab0, sqrt_nonneg → Ab1, rpow_zero → Ab2, rpow_one → Ab3, rpow_neg → Ab4, rpow_add → Ab5, rpow_mul → Ab6, log_rpow → Ab7
open Nat renaming cast_nonneg → Ab8, prime_of_mem_primeFactors → Ab9, mem_primeFactors → Aca, totient_pos → Acb, pos_of_dvd_of_pos → Acc, cast_le → Acd, le_floor → Ace, cast_mul → Acf, cast_one → Acg, floor_le → Ach
open _root_ renaming mul_nonneg → Aci, mul_le_mul → Acj, add_le_add → Ack, abs_of_nonneg → Acl, abs_nonneg → Acm, norm_nonneg → Acn, zero_lt_one → Aco, sq_nonneg → Acp, div_le_iff₀ → Acq, div_eq_mul_inv → Acr, le_max_right → Acs, le_max_left → Act, mul_pos → Acu, le_div_iff₀ → Acv, div_nonneg → Acw, div_pos → Acx, add_nonneg → Acy, le_trans → Acz, lt_of_lt_of_le → AcA, sub_nonneg → AcB, ne_of_gt → AcC, not_lt_of_ge → AcD, mul_comm → AcE, mul_assoc → AcF, one_mul → AcG, mul_one → AcH, mul_zero → AcI, zero_mul → AcJ, zero_add → AcK, add_zero → AcL, add_comm → AcM, sub_zero → AcN, sub_self → AcO, lt_of_not_ge → AcP, div_le_one → AcQ
section
abbrev DCh (q: ℕ):=DirichletCharacter ℂ q
namespace OAI.PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def DN (k n:ℕ):ℕ:=(BA^k) n
lemma KP (k n:ℕ):
   DN (k+1) n=∑d∈n.divisors,DN k d:=by
 simp only [DN,pow_succ,ArithmeticFunction.mul_zeta_apply]
lemma XL (f:ℕ→ℝ) (hf:∀n,0≤ f n) (Q:ℕ):
   (∑q∈Ai 1 Q,(∑d∈q.divisors,f d)/(q:ℝ))≤
     (∑d∈Ai 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):=by
 classical
 let s:=(Ai 1 Q).sigma fun q=>q.divisors
 let t:=(Ai 1 Q)×ˢ (Ai 1 Q)
 let e:(a:ℕ)×ℕ→ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 have IM:∀x∈s,e x∈t:=by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:=AbB.mp hx
   obtain ⟨CU,CV⟩:=Av.mp hq
   obtain ⟨B2,Ei⟩:=mem_divisors.mp hd
   have Dh:0< d:=Acc B2 CU
   have E9:d≤ q:=CK CU B2
   have II:0< q/d:=Nat.div_pos E9 Dh
   exact Fw.mpr ⟨Av.mpr ⟨Dh,E9.trans CV⟩,
     Av.mpr ⟨II,(Ez q d).trans CV⟩⟩
 have IL:Set.InjOn e s:=by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:=AbB.mp hx
   obtain ⟨Go,Eb⟩:=AbB.mp hy
   have IN:d=d':=congrArg Prod.fst he
   have Al:q/d=q'/d':=congrArg Prod.snd he
   have B2:d∣q:=(mem_divisors.mp hd).1
   have IJ:d'∣q':=(mem_divisors.mp Eb).1
   have Uu:q=q':=by rw [← FH B2,← FH IJ,Al,IN]
   subst d'
   subst q'
   rfl
 have A5:(∑q∈Ai 1 Q,(∑d∈q.divisors,f d)/(q:ℝ))=
     ∑x∈s,f (e x).1/(e x).1/(e x).2:=by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply Abz rfl
   intro q hq
   rw [AbP]
   apply Abz rfl
   intro d hd
   have B2:=(mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div,← Acf,Nat.mul_div_cancel' B2]
 rw [A5]
 calc
   _=∑x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):=by rw [sum_image IL]
   _≤∑x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ):=
     Abx (Finset.image_subset_iff.mpr IM)
       (fun x _ _=>Acw (Acw (hf _) (Ab8 _)) (Ab8 _))
   _=_:=by
     simp only [t,Finset.sum_product,Acr,AbD,AbE,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [AbC]
lemma YK (k Q:ℕ):
   (∑q∈Ai 1 Q,(DN k q:ℝ)/(q:ℝ))≤
     (harmonic Q:ℝ)^k:=by
 induction k with
 | zero=>
   by_cases hQ:Q=0
   · subst Q;simp
   · have Il:1≤ Q:=GH.mpr hQ
     simp [DN,ArithmeticFunction.one_apply,ite_div,Il]
 | succ k ih=>
   have h:=XL (fun n=>(DN k n:ℝ))
     (fun n=>Ab8 _) Q
   simp only [KP,Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact Ak ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact AbA fun _ _=>inv_nonneg.mpr (Ab8 _))
def M0 (f:ℕ→ℝ) (L U q c:ℕ):ℝ:=
 ∑n∈(Ah L U).filter (fun n=>n % q=c),f n
def CY (f:ℕ→ℝ) (Y q c:ℕ):ℝ:=
 M0 f 0 Y q c
def Ba (x:ℝ) (q:ℕ):NNReal:=
 (Ag q).sup fun c=>if Nat.Coprime c q then
   NNReal.mk (|CY Aq ⌊x⌋₊ q c-x/q.totient|)
     (Acm _) else 0
lemma OI (X:ℕ) {q c:ℕ} (hc:c< q) (AF:Nat.Coprime c q):
   |CY Aq X q c-(X:ℝ)/q.totient|≤
     (Ba X q:ℝ):=by
 have h:=Finset.le_sup (f:=fun c=>if Nat.Coprime c q then
   NNReal.mk (|CY Aq ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (Acm _) else 0) (AE.mpr hc)
 have hr:=NNReal.coe_le_coe.mpr h
 simpa only [if_pos AF,NNReal.coe_mk,floor_natCast,Ba] using hr
def HV:Prop:=
 ∀A:ℝ,0< A→∃b:ℝ,0< b∧∃M:ℝ,0< M∧∃x₀:ℝ,1< x₀∧
   ∀x:ℝ,x₀≤ x→
     (∑q∈Ai 1 ⌊x^(1/2:ℝ)*(Aa x)^(-b)⌋₊,
       (Ba x q:ℝ))≤ M*x*(Aa x)^(-A)
lemma Lq {Q X:ℕ} (DP:Q≤ X) (hL:1≤ Aa (X:ℝ)):
   (harmonic Q:ℝ)≤2*Aa (X:ℝ):=by
 have Fj:(harmonic Q:ℝ)≤(harmonic X:ℝ):=by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact Abx (Finset.range_mono DP) (by intros;positivity)
 have hh:=harmonic_le_one_add_log X
 linarith
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def Dr (x:ℝ) {q:ℕ} (χ:DCh q):ℂ:=
 ∑n∈Ah 0 ⌊x⌋₊,χ (n:ZMod q)*(Aq n:ℂ)
def A2 (x:ℝ) {q:ℕ} (χ:DCh q):ℂ:=
 Dr x χ-if χ=1 then (x:ℂ) else 0
lemma Oo (x:ℝ) {q c:ℕ} (hq:0< q)
   (hc:c< q) (AF:Nat.Coprime c q):
   ∑χ:DCh q,χ (c:ZMod q)⁻¹*Dr x χ=
     (q.totient:ℂ)*(CY Aq ⌊x⌋₊ q c:ℂ):=by
 classical
 have:NeZero q:=⟨AcC hq⟩
 have hu:IsUnit (c:ZMod q):=(ZMod.isUnit_iff_coprime c q).mpr AF
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q)↔n%q=c:=by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold Dr
 simp_rw [AbE,←AcF]
 rw [AbC]
 simp_rw [←AbD,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [CY,M0,Complex.ofReal_sum,AbI,AbE]
 apply Abz rfl
 intro n _
 split_ifs<;> simp
lemma Om (x:ℝ) {q c:ℕ} (hq:0< q)
   (hc:c< q) (AF:Nat.Coprime c q):
   ∑χ:DCh q,χ (c:ZMod q)⁻¹*A2 x χ=
     (q.totient:ℂ)*((CY Aq ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
 classical
 have:NeZero q:=⟨AcC hq⟩
 have hu:IsUnit (c:ZMod q):=(ZMod.isUnit_iff_coprime c q).mpr AF
 have Vo:IsUnit (c:ZMod q)⁻¹:=by
   obtain ⟨u,hu⟩:=hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:=by exact_mod_cast AcC (Acb.mpr hq)
 simp only [A2,mul_sub,AbK]
 rw [Oo x hq hc AF]
 simp only [mul_ite,AcI,Finset.sum_ite_eq',AI,↓reduceIte,MulChar.one_apply Vo,AcG]
 push_cast
 field_simp
lemma OJ (x:ℝ) {q c:ℕ} (hq:0< q)
   (hc:c< q) (AF:Nat.Coprime c q):
   |CY Aq ⌊x⌋₊ q c-x/q.totient|≤
     (∑χ:DCh q,‖A2 x χ‖)/(q.totient:ℝ):=by
 have EM:(0:ℝ)< q.totient:=by exact_mod_cast Acb.mpr hq
 apply (Acv EM).mpr
 have hh:=Om x hq hc AF
 calc
   _=‖(q.totient:ℂ)*((CY Aq ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
     rw [norm_mul,Complex.norm_natCast,norm_real,AL,AcE]
   _=‖∑χ:DCh q,χ (c:ZMod q)⁻¹*A2 x χ‖:=congrArg norm hh.symm
   _≤∑χ:DCh q,‖χ (c:ZMod q)⁻¹*A2 x χ‖:=norm_sum_le _ _
   _≤_:=by
     apply Aby
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (Acn _) (χ.norm_le_one _)
def E1 (x:ℝ) (q:ℕ):ℝ:=
 (∑χ:DCh q,‖A2 x χ‖)/(q.totient:ℝ)
lemma Oj (x:ℝ) (q:ℕ):0≤ E1 x q:=by
 unfold E1
 positivity
lemma OK (x:ℝ) {q:ℕ} (hq:0< q):
   (Ba x q:ℝ)≤ E1 x q:=by
 change (Ba x q:ℝ)≤(⟨E1 x q,Oj x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with AF
 · exact NNReal.coe_le_coe.mp (OJ x hq (AE.mp hc) AF)
 · exact bot_le
lemma Wi (X:ℕ) {q:ℕ} (hq:0< q):
   (∑n∈(Ah 0 X).filter (fun n=>¬Nat.Coprime n q),
     Aq n)≤(Nat.log 2 X:ℝ)*Aa q:=by
 classical
 let S:=(Ah 0 X).filter (fun n=>¬Nat.Coprime n q∧Aq n≠0)
 have he:(∑n∈(Ah 0 X).filter (fun n=>¬Nat.Coprime n q),
     Aq n)=∑n∈S,Aq n:=by
   simp only [S,AbI]
   apply Abz rfl
   intro n _
   by_cases AF:Nat.Coprime n q<;> by_cases hn:Aq n=0<;> simp [AF,hn]
 rw [he]
 have AB:S⊆(q^(Nat.log 2 X)).divisors:=by
   intro n hn
   obtain ⟨Gc,TV,TY⟩:=Abw.mp hn
   obtain ⟨p,k,hp,_hk,Jl⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp TY
   have Ao:p.Prime:=Nat.prime_iff.mpr hp
   have RB:p∣q:=by
     by_contra hd
     have hc:=(Ao.coprime_iff_not_dvd).mpr hd
     exact TV (Jl ▸ hc.pow_left k)
   have SB:k≤ Nat.log 2 X:=by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤ p^k:=Nat.pow_le_pow_left Ao.two_le k
       _=n:=Jl
       _≤ X:=(Ax.mp Gc).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (AcC hq)⟩
   rw [←Jl]
   exact (pow_dvd_pow_of_dvd RB k).trans (pow_dvd_pow q SB)
 calc
   _≤∑n∈(q^(Nat.log 2 X)).divisors,Aq n:=
     Abx AB (fun _ _ _=>vonMangoldt_nonneg)
   _=Aa ((q^(Nat.log 2 X):ℕ):ℝ):=ArithmeticFunction.vonMangoldt_sum
   _=_:=by rw [cast_pow,D0]
lemma WY {q:ℕ} (hq:0< q) (χ:DCh q):
   χ.primitiveCharacter=1↔χ=1:=by
 have:NeZero q:=⟨AcC hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma Xe (x:ℝ) {q:ℕ} (hq:0< q)
   (χ:DCh q):
   ‖Dr x χ-Dr x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q:=by
 have UG (n:ℕ) (hn:Nat.Coprime n q):
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have Bd (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0:=
   χ.map_nonunit (fun h=>hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _=‖∑n∈Ah 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (Aq n:ℂ)‖:=by
     congr 1
     simp only [Dr,sub_mul,AbK]
   _≤∑n∈Ah 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (Aq n:ℂ)‖:=norm_sum_le _ _
   _≤∑n∈(Ah 0 ⌊x⌋₊).filter (fun n=>¬Nat.Coprime n q),Aq n:=by
     rw [AbI]
     apply Aby
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,UG n hn]
     · simp only [if_pos hn,Bd n hn,zero_sub,norm_mul,norm_neg,norm_real,AL,
         Acl vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:=Wi _ hq
lemma Xc (x:ℝ) {q:ℕ} (hq:0< q)
   (χ:DCh q):
   ‖A2 x χ-A2 x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q:=by
 have he:A2 x χ-A2 x χ.primitiveCharacter=
     Dr x χ-Dr x χ.primitiveCharacter:=by
   simp only [A2,WY hq χ]
   ring
 rw [he]
 exact Xe x hq χ
lemma Xa (x:ℝ) {q:ℕ} (hq:0< q)
   (χ:DCh q):
   ‖A2 x χ‖≤‖A2 x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q:=by
 have hn:=norm_add_le (A2 x χ.primitiveCharacter)
   (A2 x χ-A2 x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (Xc x hq χ) _)
lemma Oi (x:ℝ) {q:ℕ} (hq:0< q):
   E1 x q≤
     (∑χ:DCh q,‖A2 x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q:=by
 have:NeZero q:=⟨AcC hq⟩
 have EM:(0:ℝ)< q.totient:=by exact_mod_cast Acb.mpr hq
 have B6:Fintype.card (DCh q)=q.totient:=by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold E1
 calc
   _≤(∑χ:DCh q,(‖A2 x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q))/(q.totient:ℝ):=
     B0 (Aby (fun χ _=>Xa x hq χ)) EM.le
   _=_:=by
     rw [AbF,AbH,AbT,B6,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ EM.ne'
def BM (x:ℝ) (d:ℕ):ℝ:=
 ∑χ∈(Af:Finset (DCh d)).filter DirichletCharacter.IsPrimitive,
   ‖A2 x χ‖
lemma MO (x:ℝ) (d:ℕ):0≤ BM x d:=by
 unfold BM
 positivity
lemma VY (x:ℝ) {q:ℕ} (hq:0< q):
   (∑χ:DCh q,‖A2 x χ.primitiveCharacter‖)≤
     ∑d∈q.divisors,BM x d:=by
 classical
 let i:DCh q→ Sigma (DCh):=
   fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (DCh)→ DCh q:=
   fun p=>if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have F8 (χ:DCh q):lift (i χ)=χ:=by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:=by
   intro χ ψ h
   simpa only [F8] using congrArg lift h
 let S:=q.divisors.sigma (fun d=>
   (Af:Finset (DCh d)).filter DirichletCharacter.IsPrimitive)
 have AB:Af.image i⊆S:=by
   intro p hp
   obtain ⟨χ,_,rfl⟩:=D2.mp hp
   exact AbB.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,AcC hq⟩,
     Abw.mpr ⟨AI _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑p∈Af.image i,‖A2 x p.2‖:=by rw [sum_image (fun _ _ _ _ h=>hi h)]
   _≤∑p∈S,‖A2 x p.2‖:=
     Abx AB (fun _ _ _=>Acn _)
   _=_:=by rw [Finset.sum_sigma];rfl
lemma OM (x:ℝ) {q:ℕ} (hq:0< q):
   (Ba x q:ℝ)≤(∑d∈q.divisors,BM x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q:=by
 apply (OK x hq).trans
 apply (Oi x hq).trans
 exact add_le_add_left (B0 (VY x hq) (Ab8 _)) _
lemma Wv (q:ℕ):q≤ q.divisors.card*q.totient:=by
 calc
   q=∑d∈q.divisors,d.totient:=(Nat.sum_totient q).symm
   _≤∑_d∈q.divisors,q.totient:=by
     apply Aby
     intro d hd
     exact CK (Acb.mpr (CO (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:=by simp
lemma OH (q:ℕ):DN 2 q=q.divisors.card:=by
 rw [show 2=1+1 from rfl,KP]
 calc
   _=∑_d∈q.divisors,1:=by
     apply Abz rfl
     intro d hd
     simp [DN,ArithmeticFunction.zeta_apply_ne
       (Acc (mem_divisors.mp hd).1 (CO (mem_divisors.mp hd).2)).ne']
   _=_:=by simp
lemma Nj (Q:ℕ):
   (∑q∈Ai 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
 apply Acz (Aby (g:=fun q=>(DN 2 q:ℝ)/(q:ℝ)) ?_)
   (YK 2 Q)
 intro q hq
 have Ei:(0:ℝ)< q:=by exact_mod_cast (Av.mp hq).1
 have hp:(0:ℝ)< q.totient:=by exact_mod_cast Acb.mpr (Av.mp hq).1
 rw [OH,div_le_div_iff₀ hp Ei,AcG]
 exact_mod_cast Wv q
lemma XN (f:ℕ→ℝ) (hf:∀n,0≤ f n) (Q:ℕ):
   (∑q∈Ai 1 Q,(∑d∈q.divisors,f d)/(q.totient:ℝ))≤
     (∑d∈Ai 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:=by
 classical
 let s:=(Ai 1 Q).sigma fun q=>q.divisors
 let t:=(Ai 1 Q)×ˢ (Ai 1 Q)
 let e:(a:ℕ)×ℕ→ℕ×ℕ:=fun x=>(x.2,x.1/x.2)
 have IM:∀x∈s,e x∈t:=by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:=AbB.mp hx
   obtain ⟨CU,CV⟩:=Av.mp hq
   obtain ⟨B2,Ei⟩:=mem_divisors.mp hd
   have Dh:0< d:=Acc B2 CU
   have E9:d≤ q:=CK CU B2
   have II:0< q/d:=Nat.div_pos E9 Dh
   exact Fw.mpr ⟨Av.mpr ⟨Dh,E9.trans CV⟩,
     Av.mpr ⟨II,(Ez q d).trans CV⟩⟩
 have IL:Set.InjOn e s:=by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:=AbB.mp hx
   obtain ⟨Go,Eb⟩:=AbB.mp hy
   have IN:d=d':=congrArg Prod.fst he
   have Al:q/d=q'/d':=congrArg Prod.snd he
   have B2:d∣q:=(mem_divisors.mp hd).1
   have IJ:d'∣q':=(mem_divisors.mp Eb).1
   have Uu:q=q':=by rw [← FH B2,← FH IJ,Al,IN]
   subst d'
   subst q'
   rfl
 have A5:(∑q∈Ai 1 Q,(∑d∈q.divisors,f d)/(q.totient:ℝ))≤
     ∑x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply Aby
   intro q hq
   rw [AbP]
   apply Aby
   intro d hd
   have B2:=(mem_divisors.mp hd).1
   have Ei:0< q:=(Av.mp hq).1
   have Dh:0< d:=Acc B2 Ei
   have Sz:0< q/d:=Nat.div_pos (CK Ei B2) Dh
   have ht:(d.totient:ℝ)*(q/d).totient≤ q.totient:=by
     have hh:=Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' B2] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact CQ (hf d) (Acu
     (by exact_mod_cast Acb.mpr Dh) (by exact_mod_cast Acb.mpr Sz)) ht
 apply A5.trans
 calc
   _=∑x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=by rw [sum_image IL]
   _≤∑x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=
     Abx (Finset.image_subset_iff.mpr IM)
       (fun x _ _=>Acw (Acw (hf _) (Ab8 _)) (Ab8 _))
   _=(∑d∈Ai 1 Q,f d/(d.totient:ℝ))*(∑k∈Ai 1 Q,(1:ℝ)/k.totient):=by
     simp only [t,Finset.sum_product,Acr,AcG,AbD,AbE]
     rw [AbC]
   _≤_:=Ae (Nj Q)
     (AbA (fun _ _=>Acw (hf _) (Ab8 _)))
lemma ON (x:ℝ) (Q:ℕ):
   (∑q∈Ai 1 Q,(Ba x q:ℝ))≤
     (∑d∈Ai 1 Q,BM x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*Aa Q:=by
 calc
   _≤∑q∈Ai 1 Q,((∑d∈q.divisors,BM x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*Aa q):=
     Aby (fun q hq=>OM x (Av.mp hq).1)
   _=(∑q∈Ai 1 Q,(∑d∈q.divisors,BM x d)/(q.totient:ℝ))+
       ∑q∈Ai 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*Aa q:=AbF
   _≤_:=by
     apply Ack (XN _ (MO x) Q)
     calc
       _≤∑_q∈Ai 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*Aa Q:=by
         apply Aby
         intro q hq
         exact Ae (Ab0
           (by exact_mod_cast (Av.mp hq).1) (by exact_mod_cast (Av.mp hq).2))
           (Ab8 _)
       _=_:=by simp [AcF]
def AD (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
 ⟨fun n=>if n≤ T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ):
   AD T f n=if n≤ T then f n else 0:=rfl
lemma Zn (U V:ℕ):
   Aq=
     AD U Aq+
     AD V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     AD V (moebius:ArithmeticFunction ℝ)*
       AD U Aq*(BA:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-AD V moebius)*
       (Aq-AD U Aq)*
       (BA:ArithmeticFunction ℝ):=by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have Tu:(moebius:ArithmeticFunction ℝ)*BA=1:=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (AD U Aq-Aq)*Tu
def Bz (U:ℕ):ArithmeticFunction ℝ:=
 (Aq-AD U Aq)*
   (BA:ArithmeticFunction ℝ)
lemma Km (U n:ℕ):
   Bz U n=
     ∑d∈n.divisors,if U< d then Aq d else 0:=by
 rw [Bz,ArithmeticFunction.coe_mul_zeta_apply]
 apply Abz rfl
 intro d _
 change Aq d-(if d≤ U then Aq d else 0)=_
 by_cases hd:d≤ U
 · simp [hd,AcD hd]
 · simp [hd,AcP hd]
lemma Y9 (U n:ℕ):
   0≤ Bz U n:=by
 rw [Km]
 exact AbA (fun _ _=>by split_ifs<;> positivity)
lemma Y8 (U n:ℕ):
   Bz U n≤ Aa n:=by
 rw [Km,←ArithmeticFunction.vonMangoldt_sum]
 apply Aby
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma Za {U n:ℕ} (hn:n≤ U):
   Bz U n=0:=by
 rw [Km]
 apply AbS
 intro d hd
 have E9:=CK (CO (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma YX {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀i∈s,∀j∈s,0≤ w i j)
   (hs:∀i∈s,∀j∈s,w i j=w j i):
   (∑i∈s,∑j∈s,a i*a j*w i j)≤∑i∈s,a i^2*(∑j∈s,w i j):=by
 have hh:(∑i∈s,∑j∈s,a i*a j*w i j)≤
     ∑i∈s,∑j∈s,(a i^2*w i j+a j^2*w i j)/2:=by
   apply Aby
   intro i hi
   apply Aby
   intro j hj
   have h:=Aci (Acp (a i-a j)) (hw i hi j hj)
   nlinarith
 have JC:(∑i∈s,∑j∈s,a j^2*w i j)=(∑i∈s,∑j∈s,a i^2*w i j):=by
   rw [AbC]
   apply Abz rfl
   intro i hi
   apply Abz rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:=hh
   _=_:=by
     simp_rw [←AbP,AbF]
     rw [JC]
     simp only [AbE]
     ring
lemma MF {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→ E) (c:ι→ℂ):
   ‖∑i∈s,c i • v i‖^2≤∑i∈s,‖c i‖^2*(∑j∈s,‖inner ℂ (v i) (v j)‖):=by
 calc
   _=∑i∈s,∑j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,AbE,map_sum]
     rw [AbC]
     apply Abz rfl
     intro i _
     apply Abz rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑i∈s,∑j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
     apply Aby
     intro i _
     apply Aby
     intro j _
     simpa only [norm_mul,Complex.norm_conj,AcF] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:=YX s (fun i=>‖c i‖)
     (fun i j=>‖inner ℂ (v i) (v j)‖) (fun _ _ _ _=>Acn _)
     (fun i _ j _=>by rw [←inner_conj_symm,Complex.norm_conj])
lemma Pc {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→ E) {B:ℝ} (hB:0≤ B)
   (UC:∀i∈s,(∑j∈s,‖inner ℂ (v i) (v j)‖)≤ B) (x:E):
   (∑i∈s,‖inner ℂ (v i) x‖^2)≤ B*‖x‖^2:=by
 let c:ι→ℂ:=fun i=>inner ℂ (v i) x
 let y:E:=∑i∈s,c i • v i
 let A:ℝ:=∑i∈s,‖c i‖^2
 have hA:0≤ A:=AbA (fun _ _=>Acp _)
 have hy:‖y‖^2≤ B*A:=by
   apply (MF s v c).trans
   calc
     _≤∑i∈s,‖c i‖^2*B:=Aby
       (fun i hi=>Ae (UC i hi) (Acp _))
     _=B*A:=by rw [←AbD,AcE]
 have B9:inner ℂ x y=(A:ℂ):=by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply Abz rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
 rw [B9,norm_real,AL,Acl hA] at hn
 have Jc:A^2≤‖x‖^2*‖y‖^2:=by nlinarith [Acn x,Acn y]
 have Bu:=Ae hy (Acp ‖x‖)
 change A≤ B*‖x‖^2
 by_cases G3:A=0
 · rw [G3]
   exact Aci hB (Acp _)
 · apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm G3))
   calc
     A*A=A^2:=by ring
     _≤_:=Jc.trans Bu
     _=(B*‖x‖^2)*A:=by ring
def As (x:ℝ):ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:As 0=1:=by simp [As]
@[simp] lemma norm_bvExp (x:ℝ):‖As x‖=1:=by simp [As,Complex.norm_exp]
lemma KE (x y:ℝ):As (x+y)=As x*As y:=by
 unfold As
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma KK (x:ℝ):conj (As x)=As (-x):=by
 unfold As
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma KF (n:ℕ) (x:ℝ):As ((n:ℝ)*x)=As x^n:=by
 unfold As
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma Oa {x:ℝ} (hx:|x|≤1/2):
   4*|x|≤‖As x-1‖:=by
 rw [As,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤ Real.pi/2:=by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:=Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have Ue:Real.pi≠0:=AcC pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:=by field_simp
 rw [he] at h
 have F1:2*Real.pi*x/2=Real.pi*x:=by ring
 rw [F1,AL,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma O5 (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (A6:x≠0):
   ‖∑n∈Ag N,As ((n:ℝ)*x)‖≤1/(2*|x|):=by
 have ha:0< |x|:=abs_pos.mpr A6
 have Bi:=Oa hx
 have hn:0<‖As x-1‖:=AcA (by positivity:0<4*|x|) Bi
 have he:=geom_sum_mul (As x) N
 have A3:=congrArg norm he
 rw [norm_mul] at A3
 have hu:‖As x^N-1‖≤2:=by
   calc
     _≤‖As x^N‖+‖(1:ℂ)‖:=norm_sub_le _ _
     _=2:=by simp [norm_pow];norm_num
 have Abk:‖∑n∈Ag N,As x^n‖*(4*|x|)≤2:=by exact (Ae Bi (Acn _)).trans (A3.trans_le hu)
 simp_rw [KF]
 apply (Acv (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma XP {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀i∈s,1≤ t i∧t i≤ D)
   (AP:∀i∈s,∀j∈s,i≠j→1≤|t i-t j|):
   (∑i∈s,1/t i)≤(harmonic D:ℝ):=by
 classical
 let r:ι→ℕ:=fun i=>⌊t i⌋₊
 have hr:∀i∈s,r i∈Ai 1 D:=by
   intro i hi
   exact Av.mpr ⟨Ace (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have Ci:Set.InjOn r s:=by
   intro i hi j hj he
   by_contra AC
   have h:=AP i hi j hj AC
   have hil:=Ach (Acz (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have AaH:=Ach (Acz (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have Su:=lt_floor_add_one (t i)
   have AaK:=lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil Su
   rcases le_abs.mp h with h|h<;> linarith
 calc
   _≤∑i∈s,1/(r i:ℝ):=by
     apply Aby
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (Av.mp (hr i hi)).1
     · exact Ach (Acz (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑k∈s.image r,1/(k:ℝ):=(sum_image (f:=fun k:ℕ=>(1:ℝ)/k) Ci).symm
   _≤∑k∈Ai 1 D,1/(k:ℝ):=
     Abx (Finset.image_subset_iff.mpr hr)
       (fun _ _ _=>by positivity)
   _=_:=by simp [harmonic_eq_sum_Icc]
lemma XQ {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0< D) (ht:∀i∈s,1/(D:ℝ)≤ t i∧t i≤1)
   (AP:∀i∈s,∀j∈s,i≠j→1/(D:ℝ)≤|t i-t j|):
   (∑i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
 have DO:0<(D:ℝ):=by exact_mod_cast hD
 have hh:=XP s (fun i=>(D:ℝ)*t i) D
   (fun i hi=>⟨by
                    have h:=Ae (ht i hi).1 DO.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (fun i hi j hj AC=>by
     rw [←mul_sub,abs_mul,abs_of_pos DO]
     have h:=(Acq DO).mp (AP i hi j hj AC)
     nlinarith)
 have hm:=Ae hh DO.le
 rw [AbE] at hm
 calc
   _=∑i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
     apply Abz rfl
     intro i _
     field_simp
   _≤_:=hm
@[simp] lemma bvExp_int (m:ℤ):As m=1:=by
 unfold As
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma N9 (x:ℝ) (m:ℤ):As (x-m)=As x:=by
 rw [sub_eq_add_neg,KE]
 have h:As (-(m:ℝ))=1:=by simpa using bvExp_int (-m)
 rw [h,AcH]
def D7 (x:ℝ):ℝ:=x-(⌊x+1/2⌋:ℤ)
lemma Kt (x:ℝ):|D7 x|≤1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [D7]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma N8 (x:ℝ):As (D7 x)=As x:=N9 _ _
lemma O6 (N:ℕ) (x:ℝ):
   (∑n∈Ag N,As ((n:ℝ)*D7 x))=
     ∑n∈Ag N,As ((n:ℝ)*x):=by
 simp_rw [KF,N8]
lemma Og {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (AP:∀i∈s,∀j∈s,i≠j→∀m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (AC:i≠j):
   1/(D:ℝ)≤|D7 (θ i-a)-D7 (θ j-a)|:=by
 have h:=AP i hi j hj AC (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [D7]
 convert h using 2
 push_cast
 ring
lemma KX {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0< D)
   (AP:∀i∈s,∀j∈s,i≠j→∀m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s):
   (∑j∈s,‖∑n∈Ag N,As ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
 classical
 let t:=s.erase i
 let r:=fun j=>D7 (θ j-θ i)
 have DO:0<(D:ℝ):=by exact_mod_cast hD
 have hr:∀j∈t,1/(D:ℝ)≤|r j|:=by
   intro j hj
   rcases CM.mp hj with ⟨Ff,Sy⟩
   exact AP j Sy i hi Ff ⌊θ j-θ i+1/2⌋
 have hn:∀j∈t,r j≠0:=by
   intro j hj hj0
   have h:=hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr DO)) h
 have Fk:∀j∈t,∀k∈t,j≠k→1/(D:ℝ)≤|r j-r k|:=by
   intro j hj k hk Fg
   exact Og s θ AP (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) Fg
 have Ee:∀b:Bool,
     (∑j∈t.filter (fun j=>decide (0≤ r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
   intro b
   apply XQ _ _ hD
   · intro j hj
     exact ⟨hr j ((Abw.mp hj).1),(Kt _).trans (by norm_num)⟩
   · intro j hj k hk Fg
     have h:=Fk j ((Abw.mp hj).1) k ((Abw.mp hk).1) Fg
     have I1:=(Abw.mp hj).2
     have I2:=(Abw.mp hk).2
     cases b<;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at I1 I2
     · simpa only [abs_of_neg I1,abs_of_neg I2,neg_sub_neg,abs_sub_comm] using h
     · simpa only [Acl I1,Acl I2] using h
 have Aa9:(∑j∈t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
   have hp:=Ee true
   have hm:=Ee false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:=Finset.sum_filter_add_sum_filter_not t (fun j=>0≤ r j) (fun j=>1/|r j|)
   linarith
 have Aa3:(∑j∈t,‖∑n∈Ag N,As ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
   calc
     _≤∑j∈t,1/(2*|r j|):=by
       apply Aby
       intro j hj
       rw [←O6]
       exact O5 N (Kt _) (hn j hj)
     _=(∑j∈t,1/|r j|)/2:=by
       rw [AbP]
       apply Abz rfl
       intro j _
       ring
     _≤_:=by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑n∈Ag N,As ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd]
 linarith
def D8 (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N):=
 WithLp.toLp 2 (fun n=>As (-((n:ℕ):ℝ)*θ))
lemma VZ (N:ℕ) (θ η:ℝ):
   inner ℂ (D8 N θ) (D8 N η)=
     ∑n∈Ag N,As ((n:ℝ)*(θ-η)):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,D8]
 simp_rw [AcE (As _)]
 simp_rw [KK,←KE]
 have he:∀n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>As ((n:ℝ)*(θ-η))) N
lemma V0 (N:ℕ) (θ:ℝ) (a:Fin N→ℂ):
   inner ℂ (D8 N θ) (WithLp.toLp 2 a)=
     ∑n:Fin N,a n*As (((n:ℕ):ℝ)*θ):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,D8]
 apply Abz rfl
 intro n _
 rw [KK]
 congr 2
 ring
lemma NH {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0< D)
   (AP:∀i∈s,∀j∈s,i≠j→∀m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ):
   (∑i∈s,‖∑n:Fin N,a n*As (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑n:Fin N,‖a n‖^2):=by
 have hH:0≤(harmonic D:ℝ):=by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact AbA (fun _ _=>by simp only [Rat.cast_inv,Rat.cast_natCast];positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by positivity
 have hr:∀i∈s,(∑j∈s,‖inner ℂ (D8 N (θ i))
     (D8 N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
   intro i hi
   simp_rw [VZ]
   have hh:=KX s (fun i=>-θ i) hD
     (fun j hj k hk Fg m=>by
       have h:=AP j hj k hk Fg (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply Abz rfl
   intro j _
   congr 1
   apply Abz rfl
   intro n _
   congr 1
   ring
 have h:=Pc s (fun i=>D8 N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [V0,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma XI (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:=by
 have hn:r.num≠0:=fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)< r.den)]
 exact B0 ha (Ab8 _)
lemma XK {r t:ℚ} {Q:ℕ}
   (hr:0≤ r∧r<1) (ht:0≤ t∧t<1) (Jv:r≠t)
   (Uy:r.den≤ Q) (Vf:t.den≤ Q) (m:ℤ):
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
 have Vm:r-t-(m:ℚ)≠0:=by
   intro he
   have Gb:m=0:=by
     have Bt:(-1:ℚ)<(m:ℚ):=by linarith [hr.1,ht.2]
     have Gw:(m:ℚ)<1:=by linarith [ht.1,hr.2]
     have h1:(-1:ℤ)< m:=by exact_mod_cast Bt
     have h2:m<1:=by exact_mod_cast Gw
     omega
   simp only [Gb,Int.cast_zero,AcN,sub_eq_zero] at he
   exact Jv he
 have hd:(r-t-(m:ℚ)).den≤ Q^2:=by
   rw [Rat.sub_intCast_den]
   calc
     _≤ r.den*t.den:=CK (HH r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _≤ Q*Q:=Nat.mul_le_mul Uy Vf
     _=_:=by ring
 have hl:=XI (r-t-(m:ℚ)) Vm
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma XJ (s:Finset ℚ) {Q:ℕ} (hQ:0< Q)
   (hs:∀r∈s,0≤ r∧r<1∧r.den≤ Q) (N:ℕ) (a:Fin N→ℂ):
   (∑r∈s,‖∑n:Fin N,a n*As (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑n:Fin N,‖a n‖^2):=by
 have h:=NH s (fun r=>(r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht Jv m=>XK
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ Jv
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
lemma Oz {q:ℕ} [NeZero q] (a:ZMod q):
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):=by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma Oy {q:ℕ} [NeZero q] (χ:DCh q):
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DCh q) 1:=by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,AcH]
 apply Abz rfl
 intro a _
 rw [Oz]
 have h:conj (χ a)=(χ⁻¹) a:=MulChar.star_apply' χ a
 rw [h,AcE]
lemma W2 {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ.IsPrimitive):
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):=by
 have hf:ZMod.dft χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):=by
   funext k
   exact Ad.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:DCh q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,AcH] at hh
 rw [Oy,AcE]
 exact hh
lemma MQ {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
 have h:=W2 Ad
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def Ew {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):
   EuclideanSpace ℂ (DCh q):=WithLp.toLp 2 (fun χ=>χ u)
lemma Ox {q:ℕ} [NeZero q] (χ:DCh q) (u:(ZMod q)ˣ):
   conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma V1 {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ):
   inner ℂ (Ew u) (Ew v)=if u=v then (q.totient:ℂ) else 0:=by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,Ew]
 simp_rw [Ox]
 have he:(∑χ:DCh q,χ v*χ (u.val⁻¹))=
     ∑χ:DCh q,χ (u.val⁻¹)*χ v:=by
   apply Abz rfl
   intro χ _
   rw [AcE]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma Oq {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ):
   (∑χ:DCh q,‖∑u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀u:(ZMod q)ˣ,(∑v:(ZMod q)ˣ,
     ‖inner ℂ (Ew u) (Ew v)‖)=(q.totient:ℝ):=by
   intro u
   simp only [V1]
   simp_rw [apply_ite norm]
   simp
 have h:=MF Af (fun u:(ZMod q)ˣ=>Ew u) f
 simp_rw [hv] at h
 rw [←AbD,AcE] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,Ew,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def BX {q N:ℕ} (a:Fin N→ℂ) (χ:DCh q):ℂ:=
 ∑n:Fin N,a n*χ ((n:ℕ):ZMod q)
def Cu {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ:=
 ∑n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma J6 {q:ℕ} {χ:DCh q} (Ad:χ.IsPrimitive):
   (χ⁻¹).IsPrimitive:=by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact Ad
lemma Wu {q:ℕ} [NeZero q] (χ:DCh q) (f:ZMod q→ℂ):
   (∑x:ZMod q,χ x*f x)=∑u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:=by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,AcJ]
 · intro u
   rfl
lemma MP {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:DCh q} (Ad:χ.IsPrimitive):
   gaussSum (χ⁻¹) ZMod.stdAddChar*BX a χ=
     ∑u:(ZMod q)ˣ,Cu (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (J6 Ad) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold BX
 rw [AbE]
 calc
   _=∑n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
     apply Abz rfl
     intro n _
     rw [hg]
     ring
   _=∑x:ZMod q,(χ⁻¹) x*Cu a x:=by
     simp only [gaussSum,AddChar.mulShift_apply,AbE,Cu]
     rw [AbC]
     apply Abz rfl
     intro x _
     apply Abz rfl
     intro n _
     ring
   _=∑u:(ZMod q)ˣ,(χ⁻¹) u*Cu (q:=q) a (u:ZMod q):=Wu _ _
   _=_:=by
     apply Abz rfl
     intro u _
     rw [AcE]
lemma W1 {q N:ℕ} [NeZero q] (a:Fin N→ℂ):
   (q:ℝ)/(q.totient:ℝ)*
       (∑χ∈(Af:Finset (DCh q)).filter (fun χ=>χ.IsPrimitive),
         ‖BX a χ‖^2)≤
     ∑u:(ZMod q)ˣ,‖Cu (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have El:(0:ℝ)< q.totient:=by exact_mod_cast Acb.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑χ∈(Af:Finset (DCh q)).filter (fun χ=>χ.IsPrimitive),
         ‖BX a χ‖^2)≤
     (q.totient:ℝ)*(∑u:(ZMod q)ˣ,‖Cu (q:=q) a (u:ZMod q)‖^2):=by
   rw [AbE]
   calc
     _=∑χ∈(Af:Finset (DCh q)).filter (fun χ=>χ.IsPrimitive),
         ‖∑u:(ZMod q)ˣ,Cu (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
       apply Abz rfl
       intro χ Ad
       have hp:=(Abw.mp Ad).2
       have h:=congrArg (fun z:ℂ=>‖z‖^2) (MP a hp)
       rwa [norm_mul,mul_pow,MQ (J6 hp)] at h
     _≤∑χ:DCh q,‖∑u:(ZMod q)ˣ,Cu (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
       Abx (AbR _ _) (fun _ _ _=>Acp _)
     _=∑χ:DCh q,‖∑u:(ZMod q)ˣ,Cu (q:=q) a (u:ZMod q)*χ u‖^2:=by
       exact Fintype.sum_bijective (fun χ:DCh q=>χ⁻¹)
         inv_involutive.bijective _ _ (fun _=>rfl)
     _≤_:=Oq _
 rw [div_mul_eq_mul_div]
 exact (Acq El).mpr (by simpa only [AcE] using hs)
def Et {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:=(u.val.val:ℚ)/q
lemma Nq {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(Et u).den=q:=by
 have hc:Nat.Coprime u.val.val q:=(ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:Et u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
   rw [Rat.divInt_eq_div]
   simp only [Et,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma Np {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):
   0≤ Et u∧Et u<1:=by
 have hq:(0:ℚ)< q:=by exact_mod_cast NeZero.pos q
 exact ⟨Acw (Ab8 _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def G2 {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=Et x.2
lemma O7 (Q:ℕ):
   Injective (G2 (Q:=Q)):=by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:=congrArg Rat.den he
 simp only [G2,Nq] at hd
 have Hx:q=r:=Fin.ext (by omega)
 subst r
 have hv:u=v:=by
   apply Units.val_injective
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
   have CI:=(div_left_inj' hq).mp he
   exact_mod_cast CI
 subst v
 rfl
lemma Wq {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ):
   Cu (q:=q) a (u:ZMod q)=
     ∑n:Fin N,a n*As (((n:ℕ):ℝ)*(Et u:ℝ)):=by
 unfold Cu
 apply Abz rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold As Et
 push_cast
 congr 1
 ring
lemma JX (Q N:ℕ) (a:Fin N→ℂ):
   (∑q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑χ∈(Af:Finset (DCh (q.val+1))).filter (fun χ=>χ.IsPrimitive),
       ‖BX a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     AcJ,AcL]
   positivity
 have Cp:0< Q:=CO hQ
 let s:Finset ℚ:=Af.image (G2 (Q:=Q))
 have hs:∀r∈s,0≤ r∧r<1∧r.den≤ Q:=by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:=D2.mp hr
   exact ⟨(Np u).1,(Np u).2,by
     rw [G2,Nq]
     omega⟩
 calc
   _≤∑q:Fin Q,∑u:(ZMod (q.val+1))ˣ,‖Cu (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
     Aby (fun _ _=>W1 a)
   _=∑r∈s,‖∑n:Fin N,a n*As (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
     dsimp only [s]
     rw [sum_image (O7 Q).injOn,Fintype.sum_sigma]
     apply Abz rfl
     intro q _
     apply Abz rfl
     intro u _
     rw [Wq]
     rfl
   _≤_:=XJ s Cp hs N a
lemma ZH {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀i∈s,0≤ w i):
   (∑i∈s,w i*(f i*g i))^2≤(∑i∈s,w i*f i^2)*(∑i∈s,w i*g i^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact Aci (hw i hi) (Acp _)
 · intro i hi
   exact Aci (hw i hi) (Acp _)
 · intro i _
   exact le_of_eq (by ring)
def Be (Q:ℕ)
   (f:(q:Fin Q)→ DCh (q.val+1)→ℝ):ℝ:=
 ∑q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑χ∈(Af:Finset (DCh (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma J5 {Q:ℕ}
   (f:(q:Fin Q)→ DCh (q.val+1)→ℝ)
   (hf:∀q χ,0≤ f q χ):0≤ Be Q f:=by
 apply AbA
 intro q _
 exact Aci (by positivity) (AbA (fun χ _=>hf q χ))
lemma WU {Q:ℕ}
   (f g:(q:Fin Q)→ DCh (q.val+1)→ℝ):
   (Be Q (fun q χ=>f q χ*g q χ))^2≤
     Be Q (fun q χ=>f q χ^2)*
     Be Q (fun q χ=>g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,DCh (q.val+1))→ℝ:=fun x=>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DCh (q.val+1)):0≤ w x:=by
   dsimp [w]
   split<;> positivity
 have A5 (a:(q:Fin Q)→ DCh (q.val+1)→ℝ):
     (∑x:Σ q:Fin Q,DCh (q.val+1),w x*a x.1 x.2)=
       Be Q a:=by
   rw [Fintype.sum_sigma]
   unfold Be
   apply Abz rfl
   intro q _
   rw [AbE,AbI]
   apply Abz rfl
   intro χ _
   dsimp [w]
   split<;> simp_all
 have h:=ZH Af w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _=>hw x)
 rw [←A5 (fun q χ=>f q χ*g q χ),←A5 (fun q χ=>f q χ^2),
   ←A5 (fun q χ=>g q χ^2)]
 exact h
lemma NW (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ):
   (Be Q (fun _ χ=>‖BX a χ*BX b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑n:Fin N,‖b n‖^2)):=by
 have h:=WU (Q:=Q)
   (fun _ χ=>‖BX a χ‖) (fun _ χ=>‖BX b χ‖)
 simp only [norm_mul]
 exact h.trans (Acj (JX Q M a) (JX Q N b)
   (J5 _ (fun _ _=>Acp _))
   ((J5 _ (fun _ _=>Acp _)).trans (JX Q M a)))
lemma O4 {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0< D)
   (AP:∀i∈s,∀j∈s,i≠j→∀m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s):
   (∑j∈s.erase i,‖∑n∈Ag N,As ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
 have h:=KX s θ hD AP N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑n∈Ag N,As ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd] at h
 linarith
lemma XY {q:ℕ} [NeZero q] {a b:ZMod q}
   (Bb:a≠b) (m:ℤ):
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
   intro he
   have h:=congrArg (fun t:ℤ=>(t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,AcI,
     AcN,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact Bb (sub_eq_zero.mp h)
 have Gh:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)< q:=by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   B0 Gh hq.le
lemma Wr {q N:ℕ} [NeZero q] (u:ZMod q):
   Cu (q:=q) (fun _:Fin N=>1) u=
     ∑n∈Ag N,As ((n:ℝ)*((u.val:ℝ)/q)):=by
 unfold Cu
 rw [←Fin.sum_univ_eq_sum_range]
 apply Abz rfl
 intro n _
 rw [AcG]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold As
 push_cast
 congr 1
 ring
lemma MR {q:ℕ} (hq:1< q) {χ:DCh q}
   (Ad:χ.IsPrimitive) (N:ℕ):
   ‖∑n:Fin N,χ ((n:ℕ):ZMod q)‖≤ Ac q*(harmonic q:ℝ):=by
 classical
 let:NeZero q:=⟨by omega⟩
 let:Fact (1< q):=⟨hq⟩
 let θ:ZMod q→ℝ:=fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:=fun u=>‖∑n∈Ag N,As ((n:ℝ)*θ u)‖
 have hr:(∑u∈(Af:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
   have h:=O4 Af θ (by omega:0< q)
     (fun _ _ _ _ AG m=>XY AG m) N (AI (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,AcN,f] using h
 have hu:Af.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(Af:Finset (ZMod q)).erase 0:=by
   intro x hx
   obtain ⟨u,_,rfl⟩:=D2.mp hx
   exact CM.mpr ⟨Units.ne_zero u,AI _⟩
 have hg:=MP (fun _:Fin N=>1) Ad
 have A3:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
   calc
     _=‖∑u:(ZMod q)ˣ,Cu (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=by
       simpa only [norm_mul,BX,AcG] using congrArg norm hg
     _≤∑u:(ZMod q)ˣ,‖Cu (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=norm_sum_le _ _
     _≤∑u:(ZMod q)ˣ,f (u:ZMod q):=by
       apply Aby
       intro u _
       rw [norm_mul,Wr]
       exact mul_le_of_le_one_right (Acn _) ((χ⁻¹).norm_le_one _)
     _=∑x∈Af.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:=by rw [sum_image Units.val_injective.injOn]
     _≤∑x∈(Af:Finset (ZMod q)).erase 0,f x:=
       Abx hu (fun _ _ _=>Acn _)
     _≤_:=hr
 have Sb:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=Ac q:=by
   have hs:=MQ (J6 Ad)
   rw [←hs,Real.sqrt_sq (Acn _)]
 rw [Sb] at A3
 have Cs:(Ac (q:ℝ))^2=(q:ℝ):=sq_sqrt (Ab8 _)
 have Cq:0< Ac (q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0< q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=Ac q*(Ac q*(harmonic q:ℝ)):=by
   calc
     _=(Ac (q:ℝ))^2*(harmonic q:ℝ):=by rw [Cs]
     _=_:=by ring
 rw [he] at A3
 exact (mul_le_mul_iff_right₀ Cq).mp A3
lemma Wt (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (EQ:0≤ w 0) {B:ℝ} (hB:0≤ B) (N:ℕ)
   (hg:∀n≤ N,‖∑i∈Ag n,g i‖≤ B):
   ‖∑i∈Ag N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
 have Mm (n:ℕ):0≤ w n:=EQ.trans (hw (De n))
 have hd (n:ℕ):0≤ w (n+1)-w n:=AcB.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _≤‖(w (N-1):ℂ)*(∑i∈Ag N,g i)‖+
       ‖∑i∈Ag (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑j∈Ag (i+1),g j)‖:=norm_sub_le _ _
   _≤ w (N-1)*B+(∑i∈Ag (N-1),(w (i+1)-w i)*B):=by
     apply Ack
     · rw [norm_mul,norm_real,AL,Acl (Mm _)]
       exact Ae (hg N le_rfl) (Mm _)
     · refine (norm_sum_le _ _).trans (Aby ?_)
       intro i hi
       rw [norm_mul,norm_real,AL,Acl (hd _)]
       exact Ae (hg (i+1) (by have h:=AE.mp hi;omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:=by rw [←AbD,Finset.sum_range_sub]
   _≤_:=by nlinarith
lemma Cb:Monotone (fun n:ℕ=>Aa n):=by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact Db (by exact_mod_cast GH.mpr hm)
 · exact Ab0 (by exact_mod_cast CO hn) (by exact_mod_cast hnm)
lemma W4 {q:ℕ} (hq:1< q) {χ:DCh q}
   (Ad:χ.IsPrimitive) (N:ℕ):
   ‖∑n∈Ag N,(Aa n:ℂ)*χ (n:ZMod q)‖≤
     2*Aa N*(Ac q*(harmonic q:ℝ)):=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ Ac q*(harmonic q:ℝ):=Aci (Ab1 _) hH
 have h:=Wt (fun n=>χ (n:ZMod q)) (fun n:ℕ=>Aa n)
   Cb (by simp) hB N (fun n _=>by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact MR hq Ad n)
 exact h.trans (Ak
   (Ae (Cb (GR N 1)) (by norm_num)) hB)
lemma W7 {q:ℕ} (hq:1< q) {χ:DCh q}
   (Ad:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ):
   ‖∑d∈Ai 1 D,a d*χ (d:ZMod q)*
     (∑n∈Ag (X/d+1),(Aa n:ℂ)*χ (n:ZMod q))‖≤
     (∑d∈Ai 1 D,‖a d‖)*
       (2*Aa (X+1:ℕ)*(Ac q*(harmonic q:ℝ))):=by
 calc
   _≤∑d∈Ai 1 D,‖a d*χ (d:ZMod q)*
     (∑n∈Ag (X/d+1),(Aa n:ℂ)*χ (n:ZMod q))‖:=norm_sum_le _ _
   _≤∑d∈Ai 1 D,‖a d‖*(2*Aa (X+1:ℕ)*(Ac q*(harmonic q:ℝ))):=by
     apply Aby
     intro d _
     rw [norm_mul,norm_mul]
     apply Acj
     · exact mul_le_of_le_one_right (Acn _) (χ.norm_le_one _)
     · exact (W4 hq Ad _).trans
         (Ak
           (Ae (Cb (EZ (Ez X d) 1)) (by norm_num))
           (Aci (Ab1 _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact Acn _
     · exact Acn _
   _=_:=by rw [AbD]
lemma W6 {q:ℕ} (hq:1< q) {χ:DCh q}
   (Ad:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ):
   ‖∑d∈Ai 1 D,a d*χ (d:ZMod q)*
     (∑n∈Ag (X/d+1),χ (n:ZMod q))‖≤
     (∑d∈Ai 1 D,‖a d‖)*(Ac q*(harmonic q:ℝ)):=by
 calc
   _≤∑d∈Ai 1 D,‖a d*χ (d:ZMod q)*
     (∑n∈Ag (X/d+1),χ (n:ZMod q))‖:=norm_sum_le _ _
   _≤∑d∈Ai 1 D,‖a d‖*(Ac q*(harmonic q:ℝ)):=by
     apply Aby
     intro d _
     rw [norm_mul,norm_mul]
     apply Acj
     · exact mul_le_of_le_one_right (Acn _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact MR hq Ad (X/d+1)
     · exact Acn _
     · exact Acn _
   _=_:=by rw [AbD]
def AJ {N:ℕ} (a:Fin N→ℂ):ℝ:=
 Ac (∑n:Fin N,‖a n‖^2)
lemma C0 {N:ℕ} (a:Fin N→ℂ):0≤ AJ a:=Ab1 _
lemma Fy {N:ℕ} (a:Fin N→ℂ):
   AJ a^2=∑n:Fin N,‖a n‖^2:=sq_sqrt (AbA (fun _ _=>Acp _))
def AN {N:ℕ} (p:Fin N→ Prop) (a:Fin N→ℂ):Fin N→ℂ:=
 fun n=>if p n then a n else 0
lemma GO {N:ℕ} (p:Fin N→ Prop) (a:Fin N→ℂ):
   AJ (AN p a)≤ AJ a:=by
 apply sqrt_le_sqrt
 apply Aby
 intro n _
 dsimp [AN]
 split<;> simp
lemma M5 {N:ℕ} (p:Fin N→ Prop) (a:Fin N→ℂ):
   AJ (AN p a)^2+AJ (AN (fun n=>¬p n) a)^2=
     AJ a^2:=by
 rw [Fy,Fy,Fy,←AbF]
 apply Abz rfl
 intro n _
 by_cases h:p n<;> simp [AN,h]
lemma Yb {M N:ℕ} (p:Fin M→ Prop) (r:Fin N→ Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ):
   AJ (AN p a)*AJ (AN r b)+
     AJ (AN (fun m=>¬p m) a)*AJ (AN (fun n=>¬r n) b)≤
     AJ a*AJ b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (Af:Finset Bool)
   (fun z=>if z then AJ (AN p a) else AJ (AN (fun m=>¬p m) a))
   (fun z=>if z then AJ (AN r b) else AJ (AN (fun n=>¬r n) b))
 simp at h
 rw [M5,M5,←mul_pow] at h
 exact (sq_le_sq₀ (Acy (Aci (C0 _) (C0 _))
   (Aci (C0 _) (C0 _))) (Aci (C0 a) (C0 b))).mp h
def CE (Q M N:ℕ):ℝ:=
 Ac ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   Ac ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma HM (Q M N:ℕ):0≤ CE Q M N:=by
 unfold CE
 positivity
lemma Kx (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ):
   Be Q (fun _ χ=>‖BX a χ*BX b χ‖)≤
     CE Q M N*AJ a*AJ b:=by
 have h:=NW Q M N a b
 have hH:0≤(harmonic (Q^2):ℝ):=by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0≤(M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have hN:0≤(N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have he:(CE Q M N*AJ a*AJ b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑n:Fin N,‖b n‖^2)):=by
   rw [mul_pow,mul_pow,Fy,Fy]
   unfold CE
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (J5 _ (fun _ _=>Acn _))
   (Aci (Aci (HM _ _ _) (C0 _))
     (C0 _))).mp h
lemma MN {Q:ℕ}
   {f g:(q:Fin Q)→ DCh (q.val+1)→ℝ}
   (h:∀q χ,f q χ≤ g q χ):Be Q f≤ Be Q g:=by
 apply Aby
 intro q _
 exact Ae (Aby (fun χ _=>h q χ)) (by positivity)
lemma HJ {Q:ℕ}
   (f g:(q:Fin Q)→ DCh (q.val+1)→ℝ):
   Be Q (fun q χ=>f q χ+g q χ)=
     Be Q f+Be Q g:=by
 simp only [Be,AbF,mul_add]
def BO {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DCh q):ℂ:=
 ∑m:Fin M,∑n:Fin N,if n.val< t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma Y1 {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DCh q) (H:ℕ):
   BO a b t χ=
     BO (AN (fun m=>t m≤ H) a) (AN (fun n=>n.val< H) b) t χ+
     BX (AN (fun m=>¬t m≤ H) a) χ*
       BX (AN (fun n=>n.val< H) b) χ+
     BO (AN (fun m=>¬t m≤ H) a) (AN (fun n=>¬n.val< H) b) t χ:=by
 unfold BO BX
 rw [AbD]
 simp only [AbE,←AbF]
 apply Abz rfl
 intro m _
 apply Abz rfl
 intro n _
 by_cases hm:t m≤ H<;> by_cases hn:n.val< H<;> by_cases ht:n.val< t m<;>
   simp [AN,hm,hn,ht]<;> (try omega) ;ring
lemma Y0 {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DCh q) (hb:∀n,b n≠0→ n.val=L):
   BO a b t χ=
     BX (AN (fun m=>L< t m) a) χ*BX b χ:=by
 unfold BO BX
 rw [AbD]
 simp only [AbE]
 apply Abz rfl
 intro m _
 apply Abz rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,AN]
 · have he:=hb n hn
   by_cases ht:L< t m<;> simp [AN,he,ht] ;ring
lemma Y2 (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀n,b n≠0→ L≤ n.val∧n.val< L+2^k):
   Be Q (fun _ χ=>‖BO a b t χ‖)≤
     ((k:ℝ)+1)*CE Q M N*AJ a*AJ b:=by
 induction k generalizing L a b with
 | zero=>
   have he (q:Fin Q) (χ:DCh (q.val+1)):=
     Y0 a b t χ (fun n hn=>by have h:=hb n hn;simpa using (by omega:n.val=L))
   simp only [he,cast_zero,AcK,AcG]
   exact (Kx Q M N _ _).trans
     (Ak
       (Ae (GO _ _) (HM _ _ _))
       (C0 _))
 | succ k ih=>
   let H:=L+2^k
   let p:Fin M→ Prop:=fun m=>t m≤ H
   let r:Fin N→ Prop:=fun n=>n.val< H
   let a₀:=AN p a
   let a₁:=AN (fun m=>¬p m) a
   let b₀:=AN r b
   let b₁:=AN (fun n=>¬r n) b
   have C5:∀n,b₀ n≠0→ L≤ n.val∧n.val< L+2^k:=by
     intro n hn
     have Bq:b n≠0∧n.val< H:=by
       dsimp [b₀,AN,r] at hn
       split at hn<;> simp_all
     exact ⟨(hb n Bq.1).1,Bq.2⟩
   have BJ:∀n,b₁ n≠0→ H≤ n.val∧n.val< H+2^k:=by
     intro n hn
     have Bq:b n≠0∧¬n.val< H:=by
       dsimp [b₁,AN,r] at hn
       split at hn<;> simp_all
     have h:=hb n Bq.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have CW:=MN (Q:=Q)
     (f:=fun _ χ=>‖BO a b t χ‖)
     (g:=fun _ χ=>‖BO a₀ b₀ t χ‖+
       ‖BX a₁ χ*BX b₀ χ‖+
       ‖BO a₁ b₁ t χ‖) (fun _ χ=>by
         rw [Y1 a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [HJ,HJ] at CW
   have h0:=ih L a₀ b₀ C5
   have h1:=ih H a₁ b₁ BJ
   have hR:=Kx Q M N a₁ b₀
   have Fk:=Yb p r a b
   have IB:AJ a₁*AJ b₀≤ AJ a*AJ b:=
     Acj (GO _ _) (GO _ _)
       (C0 _) (C0 _)
   have hC:=HM Q M N
   have hk:0≤(k:ℝ)+1:=by positivity
   have hp:=Ae Fk (Aci hk hC)
   have hc:=Ae IB hC
   change AJ a₀*AJ b₀+AJ a₁*AJ b₁≤_ at Fk
   change ((k:ℝ)+1)*CE Q M N*
     (AJ a₀*AJ b₀+AJ a₁*AJ b₁)≤_ at hp
   push_cast
   nlinarith only [CW,h0,h1,hR,hp,hc]
lemma Y3 (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ):
   Be Q (fun _ χ=>‖BO a b t χ‖)≤
     ((k:ℝ)+1)*CE Q M N*AJ a*AJ b:=by
 apply Y2 Q M N k 0 a b t
 intro n _
 exact ⟨De _,by simpa only [AcK] using n.isLt.trans_le hk⟩
lemma YL (X:ℕ) (F:ℕ→ℕ→ℂ):
   (∑n∈Ai 1 X,∑p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑d∈Ai 1 X,∑m∈Ai 1 (X/d),F d m:=by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _=>(⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,FY⟩:=AbB.mp hx
   obtain ⟨Ef,EH⟩:=Av.mp hn
   obtain ⟨FY,AU⟩:=mem_divisorsAntidiagonal.mp FY
   dsimp only at Ef EH FY AU
   have hd:0< d:=by
     by_contra hh
     have he:d=0:=by omega
     simp only [he,AcJ] at FY
     omega
   have hm:0< m:=by
     by_contra hh
     have he:m=0:=by omega
     simp only [he,AcI] at FY
     omega
   exact AbB.mpr ⟨Av.mpr ⟨hd,by nlinarith⟩,
     Av.mpr ⟨hm,(GD hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m=n:=(mem_divisorsAntidiagonal.mp (AbB.mp hx).2).1
   have Bq: d'*m' =n':=(mem_divisorsAntidiagonal.mp (AbB.mp hy).2).1
   subst d';subst m'
   have C8:n=n':=hn.symm.trans Bq
   cases C8;rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=AbB.mp hy
   obtain ⟨CH,Aap⟩:=Av.mp hd
   obtain ⟨Hr,I7⟩:=Av.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact AbB.mpr ⟨Av.mpr ⟨by nlinarith,
     by have h: m*d≤ X:=(GD CH).mp I7;nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _;rfl
def AT {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:DCh q):ℂ:=
 ∑n∈Ai 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma GY {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q):
   AT X (f*g) χ=
     ∑d∈Ai 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑m∈Ai 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
 unfold AT
 calc
   _=∑n∈Ai 1 X,∑p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
     apply Abz rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [AbD]
     apply Abz rfl
     intro p hp
     have he: p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
     rw [←he,Acf,map_mul]
     ring
   _=_:=by
     rw [YL X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [AbE,AcF]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q):
   AT X (f+g) χ=AT X f χ+AT X g χ:=by
 simp [AT,ArithmeticFunction.add_apply,add_mul,AbF]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q):
   AT X (f-g) χ=AT X f χ-AT X g χ:=by
 unfold AT
 rw [←AbK]
 apply Abz rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma Zj {q:ℕ} (X U V:ℕ) (χ:DCh q):
   AT X Aq χ=
     AT X (AD U Aq) χ+
     AT X (AD V moebius*ArithmeticFunction.log) χ-
     AT X (AD V moebius*
       AD U Aq*BA) χ+
     AT X ((moebius-AD V moebius)*
       Bz U) χ:=by
 have h:=congrArg (fun f=>AT X f χ) (Zn U V)
 simpa only [arithCharSum_add,arithCharSum_sub,Bz,AcF] using h
lemma M6 {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0≤ A) (ha:∀n,‖a n‖≤ A):AJ a≤ Ac N*A:=by
 have hh:AJ a^2≤(N:ℝ)*A^2:=by
   rw [Fy]
   calc
     _≤∑_n:Fin N,A^2:=Aby (fun n _=>pow_le_pow_left₀ (Acn _) (ha n) 2)
     _=_:=by simp
 have hs:(Ac (N:ℝ))^2=(N:ℝ):=sq_sqrt (Ab8 _)
 apply (sq_le_sq₀ (C0 _) (Aci (Ab1 _) hA)).mp
 simpa only [mul_pow,hs] using hh
def Du (V M:ℕ):Fin M→ℂ:=
 fun m=>if V< m.val then (moebius m.val:ℂ) else 0
def DK (U N:ℕ):Fin N→ℂ:=
 fun n=>(Bz U n.val:ℂ)
lemma Y6 (V M:ℕ) (m:Fin M):
   ‖Du V M m‖≤1:=by
 unfold Du
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma Y7 (V M:ℕ):
   AJ (Du V M)≤ Ac M:=by
 simpa only [AcH] using M6 (Du V M)
   zero_le_one (Y6 V M)
lemma Zb (U N:ℕ) (n:Fin N):
   ‖DK U N n‖≤ Aa N:=by
 rw [DK,norm_real,AL,
   Acl (Y9 _ _)]
 exact (Y8 _ _).trans (Cb n.isLt.le)
lemma Zc (U N:ℕ):
   AJ (DK U N)≤ Ac N*Aa N:=by
 apply M6 _ _ (Zb U N)
 simpa using Cb (De N)
lemma Zq (Q X U V M N k:ℕ) (hk:N≤2^k)
   (p:Fin M→ Prop) (r:Fin N→ Prop):
   Be Q (fun _ χ=>‖BO
     (AN p (Du V M))
     (AN r (DK U N)) (fun m=>X/m.val+1) χ‖)≤
     ((k:ℝ)+1)*CE Q M N*Ac M*(Ac N*Aa N):=by
 have h:=Y3 Q M N k hk
   (AN p (Du V M))
   (AN r (DK U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0≤((k:ℝ)+1)*CE Q M N:=
   Aci (by positivity) (HM _ _ _)
 apply Acj
 · exact Ae
     ((GO _ _).trans (Y7 _ _)) hC
 · exact (GO _ _).trans (Zc _ _)
 · exact C0 _
 · exact Aci hC (Ab1 _)
lemma GS {E:Type*} [AddCommMonoid E]
   (F:ℕ→ E) (hF:F 0=0) (N:ℕ):
   (∑n∈Ai 1 N,F n)=∑n∈Ag (N+1),F n:=by
 apply sum_subset
 · intro n hn
   have h:=Av.mp hn
   exact AE.mpr (by omega)
 · intro n hn Bq
   have h:=AE.mp hn
   have hh:¬(1≤ n∧n≤ N):=by simpa using Bq
   have he:n=0:=by omega
   simpa [he] using hF
lemma Nk {E:Type*} [AddCommMonoid E]
   (F:ℕ→ E) {N K:ℕ} (hK:K≤ N):
   (∑n∈Ag (N+1),if n< K+1 then F n else 0)=
     ∑n∈Ag (K+1),F n:=by
 rw [←AbI]
 congr 1
 ext n
 simp only [Abw,AE]
 omega
lemma NQ {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DCh q):
   AT X (f*g) χ=
     BO (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:=by
 rw [GY]
 rw [GS (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑m∈Ai 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:BO (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑m∈Ag (X+1),∑n∈Ag (X+1),
       if n< X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold BO
   trans ∑m:Fin (X+1),∑n∈Ag (X+1),
     if n< X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply Abz rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n< X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑n∈Ag (X+1),
       if n< X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply Abz rfl
 intro m _
 rw [GS (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←Nk (fun n=>(g n:ℂ)*χ (n:ZMod q)) (Ez X m)]
 rw [AbE]
 apply Abz rfl
 intro n _
 split_ifs<;> ring
lemma Nt {q:ℕ} (X U V:ℕ) (χ:DCh q):
   AT X
     ((moebius-AD V moebius)*
       Bz U) χ=
     BO (Du V (X+1))
       (DK U (X+1)) (fun m=>X/m.val+1) χ:=by
 rw [NQ]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val≤ V
 · simp [Du,hm,AcD hm]
 · simp [Du,hm,AcP hm]
def C3 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ:=
 ∑n∈Ai 1 X,|f n|
lemma NR {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:DCh q):
   ‖AT X f χ‖≤ C3 X f:=by
 apply (norm_sum_le _ _).trans
 apply Aby
 intro n _
 rw [norm_mul,norm_real,AL]
 exact mul_le_of_le_one_right (Acm _) (χ.norm_le_one _)
lemma HX (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤ A) (hf:∀n∈Ai 1 D,|f n|≤ A):
   C3 X (AD D f)≤(D:ℝ)*A:=by
 have he:C3 X (AD D f)=
     ∑n∈(Ai 1 X).filter (fun n=>n≤ D),|f n|:=by
   simp only [C3,arithCutoff_apply,AbI]
   apply Abz rfl
   intro n _
   split_ifs<;> simp
 rw [he]
 have hs:(Ai 1 X).filter (fun n=>n≤ D)⊆Ai 1 D:=by
   intro n hn
   obtain ⟨hn,Ty⟩:=Abw.mp hn
   exact Av.mpr ⟨(Av.mp hn).1,Ty⟩
 calc
   _≤∑_n∈(Ai 1 X).filter (fun n=>n≤ D),A:=
     Aby (fun n hn=>hf n (hs hn))
   _=(((Ai 1 X).filter (fun n=>n≤ D)).card:ℝ)*A:=by simp
   _≤(D:ℝ)*A:=by
     apply Ak _ hA
     exact_mod_cast (by simpa using BY hs)
lemma NS {q:ℕ} (hq:1< q)
   {χ:DCh q} (Ad:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ):
   ‖AT X (f*ArithmeticFunction.log) χ‖≤
     C3 X f*(2*Aa (X+1:ℕ)*(Ac q*(harmonic q:ℝ))):=by
 rw [GY]
 have he (d:ℕ):(∑n∈Ai 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑n∈Ag (X/d+1),(Aa n:ℂ)*χ (n:ZMod q):=by
   exact GS _ (by simp) _
 simp only [he]
 have h:=W7 hq Ad X X (fun d=>(f d:ℂ))
 simpa only [C3,norm_real,AL] using h
lemma NT {q:ℕ} (hq:1< q)
   {χ:DCh q} (Ad:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ):
   ‖AT X (f*(BA:ArithmeticFunction ℝ)) χ‖≤
     C3 X f*(Ac q*(harmonic q:ℝ)):=by
 rw [GY]
 have he (d:ℕ):(∑n∈Ai 1 (X/d),
     ((BA:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑n∈Ag (X/d+1),χ (n:ZMod q):=by
   trans ∑n∈Ai 1 (X/d),χ (n:ZMod q)
   · apply Abz rfl
     intro n hn
     have AU:n≠0:=by have h:=(Av.mp hn).1;omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne AU]
   · exact GS _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=W6 hq Ad X X (fun d=>(f d:ℂ))
 simpa only [C3,norm_real,AL] using h
lemma NV (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V< n):(AD U f*AD V g) n=0:=by
 rw [mul_apply]
 apply AbS
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤ U
 · by_cases h2:p.2≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma Zf (U V n:ℕ):
   |(AD V (moebius:ArithmeticFunction ℝ)*
     AD U Aq) n|≤ Aa n:=by
 rw [mul_apply]
 calc
   _≤∑p∈n.divisorsAntidiagonal,
       |AD V (moebius:ArithmeticFunction ℝ) p.1*
         AD U Aq p.2|:=abs_sum_le_sum_abs _ _
   _≤∑p∈n.divisorsAntidiagonal,Aq p.2:=by
     apply Aby
     intro p _
     rw [abs_mul]
     have hm: |AD V (moebius:ArithmeticFunction ℝ) p.1|≤1:=by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |AD U Aq p.2|≤
         Aq p.2:=by
       rw [arithCutoff_apply]
       split_ifs
       · exact (Acl vonMangoldt_nonneg).le
       · simp
     exact (Acj hm hl (Acm _) zero_le_one).trans_eq (AcG _)
   _=_:=by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>Aq d),
       ArithmeticFunction.vonMangoldt_sum]
lemma NU (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀n,D< n→ f n=0):AD D f=f:=by
 ext n
 by_cases hn:n≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (AcP hn)]
lemma Wh (X U:ℕ):
   C3 X (AD U Aq)≤(U:ℝ)*Aa U:=by
 apply HX
 · simpa using Cb (De U)
 · intro n hn
   rw [Acl vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (Cb (Av.mp hn).2)
lemma Ws (X V:ℕ):
   C3 X (AD V (moebius:ArithmeticFunction ℝ))≤ V:=by
 have h:=HX X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [AcH] using h
lemma Zg (X U V:ℕ):
   C3 X (AD V (moebius:ArithmeticFunction ℝ)*
     AD U Aq)≤(V*U:ℕ)*Aa (V*U:ℕ):=by
 let f:=AD V (moebius:ArithmeticFunction ℝ)*
   AD U Aq
 have he:AD (V*U) f=f:=
   NU _ _ (fun n hn=>NV V U n _ _ hn)
 change C3 X f≤_
 rw [←he]
 apply HX
 · simpa using Cb (De (V*U))
 · intro n hn
   exact (Zf U V n).trans (Cb (Av.mp hn).2)
lemma W8 {q:ℕ} (hq:1< q)
   {χ:DCh q} (Ad:χ.IsPrimitive) (X U V:ℕ):
   ‖AT X Aq χ‖≤
     (U:ℝ)*Aa U+
     (V:ℝ)*(2*Aa (X+1:ℕ)*(Ac q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*Aa (V*U:ℕ))*(Ac q*(harmonic q:ℝ))+
     ‖BO (Du V (X+1))
       (DK U (X+1)) (fun m=>X/m.val+1) χ‖:=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0≤ Ac q*(harmonic q:ℝ):=Aci (Ab1 _) hH
 have hL:0≤(2:ℝ)*Aa (X+1:ℕ)*(Ac q*(harmonic q:ℝ)):=
   Aci (Aci (by norm_num) (Db (by exact_mod_cast (show 1≤ X+1 by omega)))) hK
 have h0:=(NR X (AD U Aq) χ).trans
   (Wh X U)
 have h1:=(NS hq Ad X
   (AD V (moebius:ArithmeticFunction ℝ))).trans
     (Ak (Ws X V) hL)
 have h2:=(NT hq Ad X
   (AD V (moebius:ArithmeticFunction ℝ)*
     AD U Aq)).trans
     (Ak (Zg X U V) hK)
 rw [Zj,Nt]
 apply Acz (norm_add_le _ _)
 apply Ack _ le_rfl
 apply Acz (norm_sub_le _ _)
 apply Ack _ h2
 exact (norm_add_le _ _).trans (Ack h0 h1)
def CA {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:DCh q):ℂ:=
 ∑m∈EY D E,a m*χ (m:ZMod q)*
   (∑n∈Ag (X/m+1),b n*χ (n:ZMod q))
lemma VE {q:ℕ} (X D E:ℕ) (hD:0< D)
   (a b:ℕ→ℂ) (χ:DCh q):
   CA X D E a b χ=
     BO (AN (fun m:Fin E=>D≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:=by
 classical
 have hf:(Ag E).filter (fun m=>D≤ m)=EY D E:=by
   ext m
   simp only [Abw,AE,D1]
   omega
 have he:BO
     (AN (fun m:Fin E=>D≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑m∈Ag E,∑n∈Ag (X/D+1),
       if n< X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold BO AN
   trans ∑m:Fin E,∑n∈Ag (X/D+1),
     if n< X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply Abz rfl
     intro m _
     by_cases hm:D≤ m.val<;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n< X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑n∈Ag (X/D+1),
       if n< X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold CA
 rw [←hf,AbI]
 apply Abz rfl
 intro m _
 by_cases hm:D≤ m
 · simp only [hm,ite_true]
   rw [←Nk (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [AbE]
   apply Abz rfl
   intro n _
   split_ifs<;> ring
 · simp [hm]
lemma YE {A:Type*} [AddCommMonoid A] (F:ℕ→ A) (k:ℕ):
   (∑m∈EY 1 (2^k),F m)=
     ∑j∈Ag k,∑m∈EY (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rw [AbU,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (ES k)
lemma Zk (Q X U V D E k:ℕ) (hD:0< D)
   (hk:X/D+1≤2^k):
   Be Q (fun _ χ=>‖CA X D E
     (fun m=>if V< m then (moebius m:ℂ) else 0)
     (fun n=>(Bz U n:ℂ)) χ‖)≤
     ((k:ℝ)+1)*CE Q E (X/D+1)*Ac E*
       (Ac ((X/D+1:ℕ):ℝ)*Aa ((X/D+1:ℕ):ℝ)):=by
 have h:=Zq Q X U V E (X/D+1) k hk
   (fun m=>D≤ m.val) (fun _=>True)
 have hr:AN (fun _:Fin (X/D+1)=>True)
     (DK U (X/D+1))=DK U (X/D+1):=by
   funext n
   simp [AN]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:DCh (_q.val+1))=>‖CA X D E
     (fun m=>if V< m then (moebius m:ℂ) else 0)
     (fun n=>(Bz U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:DCh (_q.val+1))=>‖BO
       (AN (fun m:Fin E=>D≤ m.val) (Du V E))
       (DK U (X/D+1)) (fun m=>X/m.val+1) χ‖):=by
   funext q χ
   rw [VE X D E hD]
   rfl
 rw [he]
 exact h
lemma VF {q:ℕ} (X E:ℕ) (hE:X+1≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:DCh q):
   CA X 1 (X+1) a b χ=CA X 1 E a b χ:=by
 unfold CA
 apply sum_subset
 · intro m hm
   exact D1.mpr ⟨(D1.mp hm).1,
     ((D1.mp hm).2).trans_le hE⟩
 · intro m hm Fh
   have hx:X< m:=by
     have h:=D1.mp hm
     have hh:¬(1≤ m∧m< X+1):=by simpa only [D1] using Fh
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma NO {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:DCh q):
   AT X (f*g) χ=
     ∑j∈Ag k,CA X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
 rw [GY]
 have he:(∑m∈Ai 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑n∈Ai 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     CA X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
   unfold CA
   rw [show EY 1 (X+1)=Ai 1 X by ext m;simp]
   apply Abz rfl
   intro m _
   rw [GS (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,VF X (2^k) hk _ _ (by simp)]
 exact YE _ k
lemma Zr {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:DCh q):
   AT X
     ((moebius-AD V moebius)*
       Bz U) χ=
     ∑j∈Ag k,CA X (2^j) (2^(j+1))
       (fun m=>if V< m then (moebius m:ℂ) else 0)
       (fun n=>(Bz U n:ℂ)) χ:=by
 rw [NO X k hk]
 have hf:(fun m=>(((moebius-
       AD V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V< m then (moebius m:ℂ) else 0):=by
   funext m
   change (((moebius m:ℝ)-
     (if m≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m≤ V
   · simp [hm,AcD hm]
   · simp [hm,AcP hm]
 rw [hf]
lemma WX {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→ DCh (q.val+1)→ℝ):
   Be Q (fun q χ=>∑i∈s,f i q χ)=
     ∑i∈s,Be Q (f i):=by
 induction s using Finset.cons_induction with
 | empty=>simp [Be]
 | cons a s ha ih=>
   simp only [Finset.sum_cons,HJ,ih]
lemma Zl {q:ℕ} (X U V D E:ℕ)
   (hE:E≤ V+1) (χ:DCh q):
   CA X D E
     (fun m=>if V< m then (moebius m:ℂ) else 0)
     (fun n=>(Bz U n:ℂ)) χ=0:=by
 apply AbS
 intro m hm
 have h:=D1.mp hm
 have hn:¬V< m:=by omega
 simp [hn]
lemma Zm {q:ℕ} (X U V D E:ℕ)
   (hD:0< D) (hU:X/D≤ U) (χ:DCh q):
   CA X D E
     (fun m=>if V< m then (moebius m:ℂ) else 0)
     (fun n=>(Bz U n:ℂ)) χ=0:=by
 apply AbS
 intro m hm
 have Tf: D≤ m:=(D1.mp hm).1
 have AaY:X/m≤ U:=(Nat.div_le_div_left Tf hD).trans hU
 have hz:(∑n∈Ag (X/m+1),(Bz U n:ℂ)*χ (n:ZMod q))=0:=by
   apply AbS
   intro n hn
   have TO:n≤ U:=by have h:=AE.mp hn;omega
   simp [Za TO]
 rw [hz,AcI]
lemma Zo {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:DCh q):
   AT X
     ((moebius-AD V moebius)*
       Bz U) χ=
     ∑j∈(Ag k).filter (fun j=>V+1<2^(j+1)∧U< X/2^j),
       CA X (2^j) (2^(j+1))
         (fun m=>if V< m then (moebius m:ℂ) else 0)
         (fun n=>(Bz U n:ℂ)) χ:=by
 rw [Zr X U V k hk]
 symm
 apply sum_subset (AbR _ _)
 intro j hj Fe
 have Eh:¬(V+1<2^(j+1)∧U< X/2^j):=by simpa only [Abw,hj,true_and] using Fe
 by_cases hl:V+1<2^(j+1)
 · exact Zm X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact Zl X U V (2^j) (2^(j+1)) (by omega) χ
lemma Zp (Q X U V k:ℕ) (hk:X+1≤2^k):
   Be Q (fun _ χ=>‖AT X
     ((moebius-AD V moebius)*
       Bz U) χ‖)≤
     ∑j∈(Ag k).filter (fun j=>V+1<2^(j+1)∧U< X/2^j),
       ((k:ℝ)+1)*CE Q (2^(j+1)) (X/2^j+1)*
         Ac ((2^(j+1):ℕ):ℝ)*
           (Ac ((X/2^j+1:ℕ):ℝ)*Aa ((X/2^j+1:ℕ):ℝ)):=by
 have h:=MN (Q:=Q)
   (f:=fun _ χ=>‖AT X
     ((moebius-AD V moebius)*
       Bz U) χ‖)
   (g:=fun _ χ=>∑j∈(Ag k).filter (fun j=>V+1<2^(j+1)∧U< X/2^j),
     ‖CA X (2^j) (2^(j+1))
       (fun m=>if V< m then (moebius m:ℂ) else 0)
       (fun n=>(Bz U n:ℂ)) χ‖) (fun _ χ=>by
         rw [Zo X U V k hk]
         exact norm_sum_le _ _)
 rw [WX] at h
 apply h.trans
 apply Aby
 intro j _
 exact Zk Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((EZ (Ez _ _) 1).trans hk)
lemma Nf {a b:ℝ} (ha:0≤ a) (hb:0≤ b):
   Ac (a+b)≤ Ac a+Ac b:=by
 apply (sq_le_sq₀ (Ab1 _) (Acy (Ab1 _) (Ab1 _))).mp
 rw [sq_sqrt (Acy ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,Ab1 a,Ab1 b]
lemma Yy {m n z:ℝ} (hm:0≤ m) (hn:0≤ n) (hz:0≤ z):
   (Ac (m+z)*Ac (n+z))*Ac m*Ac n≤
     m*n+Ac z*(m*Ac n+n*Ac m)+z*Ac m*Ac n:=by
 have h:=Acj (Nf hm hz) (Nf hn hz)
   (Ab1 _) (by positivity:0≤ Ac m+Ac z)
 calc
   _≤((Ac m+Ac z)*(Ac n+Ac z))*Ac m*Ac n:=
     Ak (Ak h (Ab1 _)) (Ab1 _)
   _=(Ac m)^2*(Ac n)^2+
       Ac z*((Ac m)^2*Ac n+(Ac n)^2*Ac m)+
       (Ac z)^2*Ac m*Ac n:=by ring
   _=_:=by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma Kh {a b x:ℝ} (ha:0≤ a) (hb:0≤ b)
   (hx:0≤ x) (Bb:a*b≤4*x):
   Ac a*Ac b≤2*Ac x:=by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact Bb
lemma Yz {m n x t z:ℝ}
   (hm:0≤ m) (hn:0≤ n) (hx:0≤ x) (ht:0< t) (hz:0≤ z)
   (Hs:m*n≤4*x) (Ja:m*t≤4*x) (Gg:n*t≤4*x):
   (Ac (m+z)*Ac (n+z))*Ac m*Ac n≤
     4*x+Ac z*(8*x/Ac t)+z*(2*Ac x):=by
 have LZ:=Kh hm hn hx Hs
 have AaV:=Kh hm ht.le hx Ja
 have Aa2:=Kh hn ht.le hx Gg
 have IB:(m*Ac n+n*Ac m)*Ac t≤8*x:=by
   calc
     _=(Ac m*Ac n)*
         (Ac m*Ac t+Ac n*Ac t):=by
       calc
         _=((Ac m)^2*Ac n+(Ac n)^2*Ac m)*Ac t:=by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:=by ring
     _≤(2*Ac x)*(4*Ac x):=
       Acj LZ (by linarith) (by positivity) (by positivity)
     _=_:=by nlinarith [sq_sqrt hx]
 have hc:m*Ac n+n*Ac m≤8*x/Ac t:=
   (Acv (Real.sqrt_pos.mpr ht)).mpr IB
 apply (Yy hm hn hz).trans
 simpa only [AcF] using
   (Ack (Ack Hs (Ae hc (Ab1 _)))
     (Ae LZ hz))
lemma Zi (X T j:ℕ)
   (F8:T+1<2^(j+1)) (Hy:T< X/2^j):
   (2^(j+1))*(X/2^j+1)≤4*X∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:=by
 have hD:0<2^j:=pow_pos (by omega) _
 have Bu:(T+1)*2^j≤ X:=(GD hD).mp (by omega)
 have hX:2^j≤ X:=by nlinarith
 have B1:=Nat.div_mul_le_self X (2^j)
 have AO:2^(j+1)=2*2^j:=by rw [pow_succ];omega
 have Lp:(2^(j+1))*(X/2^j+1)≤4*X:=by rw [AO];nlinarith
 refine ⟨Lp,?_,?_⟩
 · rw [AO]
   nlinarith
 · exact (Nat.mul_le_mul_left (X/2^j+1) F8.le).trans (by simpa only [Nat.mul_comm] using Lp)
def DL (Q X T:ℕ):ℝ:=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+Ac z*(8*(X:ℝ)/Ac (T+1:ℕ))+z*(2*Ac X)
lemma FR (n:ℕ):0≤(harmonic n:ℝ):=by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma Nr (Q X T:ℕ):0≤ DL Q X T:=by
 have hh:=FR (Q^2)
 unfold DL
 positivity
lemma Zh (Q X T j:ℕ)
   (F8:T+1<2^(j+1)) (Hy:T< X/2^j):
   CE Q (2^(j+1)) (X/2^j+1)*
     Ac ((2^(j+1):ℕ):ℝ)*Ac ((X/2^j+1:ℕ):ℝ)≤
       DL Q X T:=by
 obtain ⟨Hs,Ja,Gg⟩:=Zi X T j F8 Hy
 apply Yz (Ab8 _) (Ab8 _)
   (Ab8 _) (by positivity) (Aci (Acp _) (FR _))
 · exact_mod_cast Hs
 · exact_mod_cast Ja
 · exact_mod_cast Gg
lemma Zs (Q X T k:ℕ) (hk:X+1≤2^k):
   Be Q (fun _ χ=>‖AT X
     ((moebius-AD T moebius)*
       Bz T) χ‖)≤
     (k:ℝ)*((k:ℝ)+1)*DL Q X T*Aa (X+1:ℕ):=by
 apply (Zp Q X T T k hk).trans
 let K:=((k:ℝ)+1)*DL Q X T*Aa (X+1:ℕ)
 have hK:0≤ K:=Aci
   (Aci (by positivity) (Nr _ _ _))
     (Db (by exact_mod_cast (show 1≤ X+1 by omega)))
 apply Acz (b:=∑_j∈(Ag k).filter (fun j=>T+1<2^(j+1)∧T< X/2^j),K)
 · apply Aby
   intro j hj
   obtain ⟨hl,hr⟩:=(Abw.mp hj).2
   have hb:=Zh Q X T j hl hr
   have Bk:Aa ((X/2^j+1:ℕ):ℝ)≤ Aa (X+1:ℕ):=
     Cb (EZ (Ez _ _) 1)
   have SV:0≤ Aa ((X/2^j+1:ℕ):ℝ):=
     Db (by exact_mod_cast (show 1≤ X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(CE Q (2^(j+1)) (X/2^j+1)*
         Ac ((2^(j+1):ℕ):ℝ)*Ac ((X/2^j+1:ℕ):ℝ))*
           Aa ((X/2^j+1:ℕ):ℝ):=by ring
     _≤ K:=Acj (Ae hb (by positivity)) Bk SV
       (Aci (by positivity) (Nr _ _ _))
 · rw [AbH,nsmul_eq_mul]
   have hc:(((Ag k).filter (fun j=>T+1<2^(j+1)∧T< X/2^j)).card:ℝ)≤ k:=by
     exact_mod_cast (Finset.card_filter_le (Ag k) _).trans_eq (card_range k)
   exact (Ak hc hK).trans_eq (by dsimp [K];ring)
lemma WW {Q:ℕ}
   {f g:(q:Fin Q)→ DCh (q.val+1)→ℝ}
   (h:∀q χ,χ.IsPrimitive→ f q χ≤ g q χ):
   Be Q f≤ Be Q g:=by
 apply Aby
 intro q _
 apply Ae _ (by positivity)
 apply Aby
 intro χ Ad
 exact h q χ (Abw.mp Ad).2
lemma WV (Q:ℕ) {A:ℝ} (hA:0≤ A):
   Be Q (fun _ _=>A)≤(Q:ℝ)^2*A:=by
 classical
 calc
   _≤∑_q:Fin Q,(Q:ℝ)*A:=by
     apply Aby
     intro q _
     let d:=q.val+1
     have hd:0< d:=by dsimp [d];omega
     let:NeZero d:=⟨by omega⟩
     have EM:0<(d.totient:ℝ):=by exact_mod_cast Acb.mpr hd
     have B6:Fintype.card (DCh d)=d.totient:=by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have Gh:(((Af:Finset (DCh d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤ d.totient:=by
       exact_mod_cast (Finset.card_filter_le (Af:Finset (DCh d)) _).trans_eq
         (by rw [AbT,B6])
     change (d:ℝ)/d.totient*(∑_χ∈(Af:Finset (DCh d)).filter
       DirichletCharacter.IsPrimitive,A)≤_
     rw [AbH,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A):=
         Ae (Ak Gh hA) (by positivity)
       _=(d:ℝ)*A:=by field_simp
       _≤(Q:ℝ)*A:=Ak (by exact_mod_cast (show d≤ Q by dsimp [d];omega)) hA
   _=_:=by simp;ring
def Cd (Q X T:ℕ):ℝ:=
 let K:=Ac Q*(1+Aa Q)
 (T:ℝ)*Aa T+(T:ℝ)*(2*Aa (X+1:ℕ)*K)+
   ((T*T:ℕ)*Aa (T*T:ℕ))*K
lemma CB (n:ℕ):0≤ Aa (n:ℝ):=by simpa using Cb (De n)
lemma GV (Q X T:ℕ):0≤ Cd Q X T:=by
 have hQ:=CB Q
 have hT:=CB T
 have hX:=CB (X+1)
 have Aag:=CB (T*T)
 unfold Cd
 positivity
lemma MM {q Q:ℕ} (CV:q≤ Q):
   Ac q*(harmonic q:ℝ)≤ Ac Q*(1+Aa Q):=by
 apply Acj (sqrt_le_sqrt (by exact_mod_cast CV))
   ((harmonic_le_one_add_log q).trans (Ack le_rfl (Cb CV)))
   (FR _) (Ab1 _)
lemma W9 {q Q:ℕ} (hq:1< q) (CV:q≤ Q)
   {χ:DCh q} (Ad:χ.IsPrimitive) (X T:ℕ):
   ‖AT X Aq χ‖≤
     Cd Q X T+
     ‖AT X
       ((moebius-AD T moebius)*
         Bz T) χ‖:=by
 rw [Nt]
 apply (W8 hq Ad X T T).trans
 apply add_le_add_left
 unfold Cd
 apply Ack
 · apply add_le_add_right
   exact Ae (Ae (MM CV)
     (Aci (by norm_num) (CB _))) (Ab8 _)
 · exact Ae (MM CV)
     (Aci (Ab8 _) (CB _))
lemma O9 (Q X T k:ℕ) (hk:X+1≤2^k):
   Be Q (fun q χ=>if 1< q.val+1 then
     ‖AT X Aq χ‖ else 0)≤
     (Q:ℝ)^2*Cd Q X T+
       (k:ℝ)*((k:ℝ)+1)*DL Q X T*Aa (X+1:ℕ):=by
 have h:=WW (Q:=Q)
   (f:=fun q χ=>if 1< q.val+1 then ‖AT X Aq χ‖ else 0)
   (g:=fun _ χ=>Cd Q X T+
     ‖AT X
       ((moebius-AD T moebius)*
         Bz T) χ‖) (fun q χ Ad=>by
     by_cases hq:1< q.val+1
     · rw [if_pos hq]
       exact W9 hq (by omega) Ad X T
     · rw [if_neg hq]
       exact Acy (GV _ _ _) (Acn _))
 rw [HJ] at h
 exact h.trans (Ack (WV _ (GV _ _ _))
   (Zs Q X T k hk))
lemma W5 {q:ℕ} (hq:1< q) {χ:DCh q}
   (Ad:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=Ad
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma Xd {q:ℕ} (X:ℕ) (χ:DCh q):
   Dr (X:ℝ) χ=AT X Aq χ:=by
 have he:Ah 0 X=Ai 1 X:=by ext n;simp;omega
 simp only [Dr,AT,floor_natCast,he,AcE]
lemma W0 (X:ℕ) {q:ℕ} (hq:1< q):
   BM (X:ℝ) q=
     ∑χ∈(Af:Finset (DCh q)).filter DirichletCharacter.IsPrimitive,
       ‖AT X Aq χ‖:=by
 apply Abz rfl
 intro χ Ad
 rw [A2,if_neg (W5 hq (Abw.mp Ad).2),
   AcN,Xd]
lemma YD {A:Type*} [AddCommMonoid A] (F:ℕ→ A) (Q:ℕ):
   (∑d∈Ai 1 Q,F d)=∑q:Fin Q,F (q.val+1):=by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=Av.mp hd;omega⟩:Fin Q))
 · intro d hd
   exact AI _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=Av.mp ha
   have h2:=Av.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,Av.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=Av.mp hd
   simp only [show d-1+1=d by omega]
lemma Ow (Q X T k R:ℕ) (hR:1≤ R)
   (hk:X+1≤2^k):
   (R:ℝ)*(∑d∈Ah R Q,BM (X:ℝ) d/(d.totient:ℝ))≤
     (Q:ℝ)^2*Cd Q X T+
       (k:ℝ)*((k:ℝ)+1)*DL Q X T*Aa (X+1:ℕ):=by
 have hf:(Ai 1 Q).filter (fun d=>R< d)=Ah R Q:=by
   ext d
   simp only [Abw,Av,Ax]
   omega
 have he:(∑d∈Ah R Q,BM (X:ℝ) d/(d.totient:ℝ))=
     ∑q:Fin Q,if R< q.val+1 then BM (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
   rw [←hf,AbI,YD]
 rw [he,AbE]
 apply Acz (b:=Be Q (fun q χ=>if 1< q.val+1 then
   ‖AT X Aq χ‖ else 0))
 · apply Aby
   intro q _
   by_cases hq:R< q.val+1
   · have CU:1< q.val+1:=by omega
     simp only [if_pos hq,if_pos CU]
     rw [←W0 X CU]
     have Abc:(R:ℝ)≤ q.val+1:=by exact_mod_cast hq.le
     calc
       _≤((q.val+1:ℕ):ℝ)*(BM (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)):=
         Ak (by exact_mod_cast hq.le)
           (Acw (MO _ _) (Ab8 _))
       _=_:=by ring
   · simp only [if_neg hq,AcI]
     apply Aci (by positivity)
     apply AbA
     intro χ _
     split_ifs<;> positivity
 · exact O9 Q X T k hk
lemma Zd {Q P:ℕ} (G9:Q≤ P) (X T:ℕ):
   Cd Q X T≤ Cd P X T:=by
 have hK:Ac Q*(1+Aa Q)≤ Ac P*(1+Aa P):=
   Acj (sqrt_le_sqrt (by exact_mod_cast G9))
     (Ack le_rfl (Cb G9))
     (by have h:=CB Q;positivity) (Ab1 _)
 unfold Cd
 exact Ack (Ack le_rfl
   (Ae (Ae hK
     (Aci (by norm_num) (CB _))) (Ab8 _)))
   (Ae hK (Aci (Ab8 _) (CB _)))
def Cv (Q:ℕ):ℝ:=1+Aa (Q^2:ℕ)
lemma H5 (Q:ℕ):0< Cv Q:=by
 unfold Cv
 have h:=CB (Q^2)
 linarith
lemma Ov {q Q:ℕ} (CV:q≤ Q):
   (harmonic (q^2):ℝ)≤ Cv Q:=by
 exact (harmonic_le_one_add_log _).trans
   (Ack le_rfl (Cb (Nat.pow_le_pow_left CV 2)))
def Cy (Q X T R k:ℕ):ℝ:=
 2*(Q:ℝ)*Cd Q X T+
   ((k:ℝ)*((k:ℝ)+1)*Aa (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*Ac (Cv Q)*(X:ℝ)/Ac (T+1:ℕ)+
       4*(Q:ℝ)*Cv Q*Ac X)
lemma So (Q X T R k:ℕ):
   0≤ Cy Q X T R k:=by
 have hs:=GV Q X T
 have hh:=(H5 Q).le
 have hl:=CB (X+1)
 unfold Cy
 positivity
lemma Y5 (Q X T D:ℕ) (hD:1≤ D) (hQ:2*D≤ Q):
   DL (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*Ac (Cv Q)*(X:ℝ)/Ac (T+1:ℕ)+
       4*(Q:ℝ)*Cv Q*Ac X):=by
 let H:=Cv Q
 have hH:0≤ H:=(H5 Q).le
 have DO:0<(D:ℝ):=by exact_mod_cast (show 0< D by omega)
 have P2:2*(D:ℝ)≤ Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H:=
   Ae (Ov hQ) (Acp _)
 have hs:Ac (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ))≤
     ((2*D:ℕ):ℝ)*Ac H:=by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (Acp _),Real.sqrt_sq (Ab8 _)]
 have Ct:(((2*D:ℕ):ℝ)^2*H)*(2*Ac X)≤
     (D:ℝ)*(4*(Q:ℝ)*H*Ac X):=by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*Ac X):=by push_cast;ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*Ac X):=
       Ak P2 (by positivity)
     _=_:=by ring
 unfold DL
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*Ac H)*(8*(X:ℝ)/Ac (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*Ac X)):=
     Ack (Ack le_rfl (Ak hs (by positivity)))
       (Ak hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*Ac H)*(8*(X:ℝ)/Ac (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*Ac X):=Ack le_rfl Ct
   _=_:=by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*Ac H*(X:ℝ)/Ac (T+1:ℕ)+
       4*(Q:ℝ)*H*Ac X)
     push_cast
     field_simp
     ring
lemma Ou (Q X T k D:ℕ) (hD:1≤ D)
   (hQ:2*D≤ Q) (hk:X+1≤2^k):
   (∑d∈Ah D (2*D),BM (X:ℝ) d/(d.totient:ℝ))≤
     Cy Q X T D k:=by
 have DO:0<(D:ℝ):=by exact_mod_cast (show 0< D by omega)
 have B2:((2*D:ℕ):ℝ)≤ Q:=by exact_mod_cast hQ
 have Cs:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from Ab8 _]
 have Mc:(((2*D:ℕ):ℝ)^2)*Cd (2*D) X T≤
     (D:ℝ)*(2*(Q:ℝ)*Cd Q X T):=by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*Cd Q X T:=
       Ae (Zd hQ X T) (Acp _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*Cd Q X T:=
       Ak Cs (GV _ _ _)
     _=_:=by push_cast;ring
 have QY:=Y5 Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*Aa (X+1:ℕ):=by
   have h:=CB (X+1)
   positivity
 have h:=(Ow (2*D) X T k D hD hk).trans
   (Ack Mc (by
     convert Ae QY hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ DO).mp
 convert h using 1
 unfold Cy
 ring
lemma Sl (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤ R) (P7:R≤ D):
   Cy Q X T D k≤ Cy Q X T R k:=by
 have B1:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ):=
   CQ (by positivity) (by exact_mod_cast (show 0< R by omega))
     (by exact_mod_cast P7)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*Aa (X+1:ℕ):=by
   have h:=CB (X+1)
   positivity
 unfold Cy
 exact Ack le_rfl (Ae
   (Ack (Ack B1 le_rfl) le_rfl) hC)
lemma YF {A:Type*} [AddCommMonoid A] (F:ℕ→ A) (r n:ℕ):
   (∑d∈Ah (2^r) (2^(r+n)),F d)=
     ∑j∈Ag n,∑d∈Ah (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [AbU,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma Sp (X T k r n:ℕ) (hk:X+1≤2^k):
   (∑d∈Ah (2^r) (2^(r+n)),BM (X:ℝ) d/(d.totient:ℝ))≤
     (n:ℝ)*Cy (2^(r+n)) X T (2^r) k:=by
 rw [YF]
 calc
   _≤∑_j∈Ag n,Cy (2^(r+n)) X T (2^r) k:=by
     apply Aby
     intro j hj
     have AaJ:=AE.mp hj
     have hD:1≤2^(r+j):=one_le_pow₀ (by omega)
     have AO:2^(r+j+1)=2*2^(r+j):=by rw [pow_succ];omega
     rw [AO]
     apply (Ou (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact Sl _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←AO]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:=by simp
lemma OP (X T k r n:ℕ) (hk:X+1≤2^k):
   (∑q∈Ai 1 (2^(r+n)),(Ba (X:ℝ) q:ℝ))≤
     ((∑d∈Ai 1 (2^r),BM (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Cy (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*Aa (2^(r+n):ℕ):=by
 have hR:2^r≤2^(r+n):=pow_le_pow_right₀ (by omega) (by omega)
 have P9:1≤2^r:=one_le_pow₀ (by omega)
 have he:Ai 1 (2^(r+n))=Ai 1 (2^r)∪Ah (2^r) (2^(r+n)):=by
   ext d
   simp only [Av,ET,Ax]
   omega
 have hd:Disjoint (Ai 1 (2^r)) (Ah (2^r) (2^(r+n))):=by
   apply Ey.mpr
   intro d h1 h2
   have KY:=Av.mp h1
   have ZP:=Ax.mp h2
   omega
 have h:=ON (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact Ack (Ak
   (Ack le_rfl (Sp X T k r n hk)) (Acp _)) le_rfl
lemma OQ (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)):
   (∑q∈Ai 1 Q,(Ba (X:ℝ) q:ℝ))≤
     ((∑d∈Ai 1 (2^r),BM (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Cy (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*Aa (2^(r+n):ℕ):=by
 apply Acz ?_ (OP X T k r n hk)
 apply Abx
 · intro q hq
   have h:=Av.mp hq
   exact Av.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma OL (x:ℝ) (q:ℕ):
   (Ba x q:ℝ)≤(Ba (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
 have hb:0≤(Ba (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by positivity
 change (Ba x q:ℝ)≤
   ((⟨(Ba (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with AF
 · apply NNReal.coe_le_coe.mp
   change |CY Aq ⌊x⌋₊ q c-x/q.totient|≤_
   calc
     _≤|CY Aq ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=abs_sub_le _ _ _
     _≤(Ba (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
       apply Ack (OI ⌊x⌋₊ (AE.mp hc) AF)
       rw [←sub_div,abs_div,Acl (show (0:ℝ)≤ q.totient from Ab8 _),abs_sub_comm]
 · exact bot_le
lemma YM (x:ℝ) (Q:ℕ):
   (∑q∈Ai 1 Q,(Ba x q:ℝ))≤
     (∑q∈Ai 1 Q,(Ba (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
 apply (Aby (fun q _=>OL x q)).trans
 rw [AbF]
 apply Ack le_rfl
 calc
   _=|x-(⌊x⌋₊:ℝ)| *(∑q∈Ai 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
     rw [AbE]
     apply Abz rfl
     intro q _
     ring
   _≤_:=Ae (Nj Q) (Acm _)
lemma YN {x:ℝ} (hx:0≤ x) (Q:ℕ):
   (∑q∈Ai 1 Q,(Ba x q:ℝ))≤
     (∑q∈Ai 1 Q,(Ba (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
 apply (YM x Q).trans
 apply Ack le_rfl
 have h1:0≤ x-(⌊x⌋₊:ℝ):=AcB.mpr (Ach hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:=by
   rw [Acl h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [AcG] using Ak h2 (Acp (harmonic Q:ℝ))
open Filter Topology
def Ks:Prop:=
 ∀A B:ℝ,0< A→0< B→∃M:ℝ,0< M∧∃x₀:ℝ,1< x₀∧
   ∀x:ℝ,x₀≤ x→∀d:ℕ,0< d→(d:ℝ)≤(Aa x)^B→
     ∀χ:DCh d,χ.IsPrimitive→
       ‖A2 x χ‖≤ M*x*(Aa x)^(-A)
lemma WZ {x M:ℝ} (hM:0≤ M) {d:ℕ} (hd:0< d)
   (h:∀χ:DCh d,χ.IsPrimitive→‖A2 x χ‖≤ M):
   BM x d/(d.totient:ℝ)≤ M:=by
 classical
 let:NeZero d:=⟨by omega⟩
 have EM:0<(d.totient:ℝ):=by exact_mod_cast Acb.mpr hd
 have B6:Fintype.card (DCh d)=d.totient:=by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (Acq EM).mpr
 calc
   _≤∑_χ∈(Af:Finset (DCh d)).filter
       DirichletCharacter.IsPrimitive,M:=by
     exact Aby (fun χ Ad=>h χ (Abw.mp Ad).2)
   _≤∑_χ:DCh d,M:=
     Abx (AbR _ _) (fun _ _ _=>hM)
   _=_:=by simp [B6,AcE]
lemma Yv {x M:ℝ} (hM:0≤ M) (R:ℕ)
   (h:∀d:ℕ,0< d→ d≤ R→∀χ:DCh d,
     χ.IsPrimitive→‖A2 x χ‖≤ M):
   (∑d∈Ai 1 R,BM x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
 calc
   _≤∑_d∈Ai 1 R,M:=by
     apply Aby
     intro d hd
     obtain ⟨Dh,IF⟩:=Av.mp hd
     exact WZ hM (by omega) (h d (by omega) IF)
   _=_:=by simp
def CR (x:ℝ):ℕ:=Nat.log 2 ⌊x⌋₊+1
lemma KQ:Monotone CR:=by
 intro x y B9
 exact EZ (Nat.log_mono_right (floor_mono B9)) 1
lemma H7 {x:ℝ} (hx:1≤ x):
   x<((2^(CR x):ℕ):ℝ)∧((2^(CR x):ℕ):ℝ)≤2*x:=by
 have hf:0< ⌊x⌋₊:=Nat.floor_pos.mpr hx
 have Bt:=Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have Gw:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast Bt
 · unfold CR
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤ x:=
     (by exact_mod_cast Gw:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
       (Ach (by linarith))
   push_cast at hh
   nlinarith
lemma HG {X:ℕ} (hX:2≤ X):
   Aa (X+1:ℕ)≤2*Aa (X:ℝ):=by
 have hx:(2:ℝ)≤ X:=by exact_mod_cast hX
 calc
   _≤ Aa ((X:ℝ)^2):=Ab0 (by positivity) (by push_cast;nlinarith)
   _=_:=by rw [D0];ring
lemma Ns {X:ℕ} (hX:2≤ X) (hL:1≤ Aa (X:ℝ)):
   X+1≤2^(CR (X+1:ℕ))∧
     (CR (X+1:ℕ):ℝ)≤6*Aa (X:ℝ):=by
 constructor
 · exact_mod_cast (H7 (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤ X+1))).1.le
 · rw [CR,floor_natCast]
   push_cast
   have hn:=Real.natLog_le_logb (X+1) 2
   have AaL:(1:ℝ)/2≤ Aa 2:=by linarith [Real.log_two_gt_d9]
   have hd:Aa (X+1:ℕ)/Aa 2≤4*Aa (X:ℝ):=by
     apply (Acq (Dq (by norm_num:(1:ℝ)<2))).mpr
     have h:=HG hX
     nlinarith
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith
lemma Ze {Q X T:ℕ} (hX:2≤ X)
   (hL:1≤ Aa (X:ℝ)) (DP:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)):
   Cd Q X T≤32*(X:ℝ)^(3/8:ℝ)*(Aa (X:ℝ))^2:=by
 let x:ℝ:=X
 let L:ℝ:=Aa x
 have BT:1≤ x:=by dsimp [x];exact_mod_cast (by omega:1≤ X)
 have hx:0< x:=AcA Aco BT
 have A0:0≤ L:=by dsimp [L,x];linarith
 have DY:(T:ℝ)≤ x:=hT.trans (by
   simpa only [Ab3] using AbV BT
     (by norm_num:(1/16:ℝ)≤1))
 have Ve:Aa (T:ℝ)≤ L:=Cb (by change (T:ℝ)≤(X:ℝ) at DY;exact_mod_cast DY)
 have Aa7:Aa (Q:ℝ)≤ L:=Cb DP
 have Abs:Aa (X+1:ℕ)≤2*L:=HG hX
 have Uv:Ac Q≤2*x^(1/4:ℝ):=by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←Ab6 hx.le]
   norm_num
 have hK:Ac Q*(1+Aa Q)≤4*x^(1/4:ℝ)*L:=by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):=Acj Uv (by dsimp [L,x] at *;linarith)
       (by have hh:=CB Q;linarith) (by positivity)
     _=_:=by ring
 have Abj:((T*T:ℕ):ℝ)≤ x^(1/8:ℝ):=by
   calc
     _=(T:ℝ)^2:=by push_cast;ring
     _≤(x^(1/16:ℝ))^2:=pow_le_pow_left₀ (Ab8 T) hT 2
     _=_:=by rw [←AbY,←Ab6 hx.le];norm_num
 have Abl:Aa (T*T:ℕ)≤2*L:=by
   calc
     _=2*Aa (T:ℝ):=by rw [Acf,←pow_two,D0];norm_num
     _≤_:=by linarith
 have RH:x^(1/16:ℝ)≤ x^(3/8:ℝ):=
   AbV BT (by norm_num)
 have Aav:x^(5/16:ℝ)≤ x^(3/8:ℝ):=
   AbV BT (by norm_num)
 have h1:(T:ℝ)*Aa T≤ x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(3/8:ℝ)*L:=Acj (hT.trans RH) Ve (CB _) (by positivity)
     _≤_:=Ae (by dsimp [L,x] at *;nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*Aa (X+1:ℕ)*(Ac Q*(1+Aa Q)))≤
     16*x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):=by gcongr
     _=16*x^(5/16:ℝ)*L^2:=by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,Ab5 hx];ring
     _≤_:=by gcongr
 have h3:(((T*T:ℕ):ℝ)*Aa (T*T:ℕ))*(Ac Q*(1+Aa Q))≤
     8*x^(3/8:ℝ)*L^2:=by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):=by gcongr
     _=_:=by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,Ab5 hx];ring
 unfold Cd
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 nlinarith [Aci (AbX hx.le (3/8:ℝ)) (Acp L)]
lemma KJ {Q X:ℕ} (hQ:Q≤ X)
   (hL:1≤ Aa (X:ℝ)):
   Cv Q≤3*Aa (X:ℝ):=by
 unfold Cv
 rw [cast_pow,D0]
 have h:=Cb hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma YA {Q X:ℕ} (hQ:Q≤ X)
   (hL:1≤ Aa (X:ℝ)):
   Ac (Cv Q)≤2*Aa (X:ℝ):=by
 apply (sqrt_le_sqrt (KJ hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma X6 {x L a b c:ℝ} (hx:0< x) (hL:0< L)
   (h:L^a≤ x^b):x^(1-b)*L^c≤ x*L^(c-a):=by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:=by rw [AcF,←Ab5 hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b:=
     Ae h (by positivity)
   _=_:=by rw [mul_right_comm,←Ab5 hx,sub_add_cancel,Ab3]
lemma Kc {x L a b a' b' c:ℝ}
   (hx:1≤ x) (hL:1≤ L) (h:L^a≤ x^b) (ha:a'≤ a) (hb:b≤ b'):
   x^(1-b')*L^c≤ x*L^(c-a'):=
 X6 (AcA Aco hx) (AcA Aco hL)
   ((AbV hL ha).trans
     (h.trans (AbV hx hb)))
lemma KT (a:ℝ) {s:ℝ} (hs:0< s):
   ∀ᶠ x:ℝ in atTop,(Aa x)^a≤ x^s:=by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [AL,Acl (AbX (Db hx) _),
   Acl (AbX (by linarith:0≤ x) _),AcG] using h
lemma Sn {Q X T R k:ℕ} {A:ℝ}
   (hA:0< A) (hX:2≤ X) (hL:1≤ Aa (X:ℝ)) (DP:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(Aa (X:ℝ))^(-A-10))
   (hR:(Aa (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*Aa (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (Iq:(X:ℝ)^(1/32:ℝ)≤ Ac (T+1:ℕ))
   (Cr:(Aa (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)):
   Cy Q X T R k≤
     8000*(X:ℝ)*(Aa (X:ℝ))^(-A-3):=by
 let x:ℝ:=X
 let L:ℝ:=Aa x
 have BT:1≤ x:=by dsimp [x];exact_mod_cast (by omega:1≤ X)
 have hx:0< x:=AcA Aco BT
 have AA:1≤ L:=hL
 have A0:0< L:=AcA Aco AA
 have Eh:L^(-A-10)≤1:=by
   simpa only [Ab2] using AbV AA
     (show -A-10≤0 by linarith)
 have P4:(Q:ℝ)≤4*x^(1/2:ℝ):=by
   apply hQ.trans
   exact (Ae Eh (by positivity)).trans_eq (AcH _)
 have Abi:=GV Q X T
 have Z2:=(H5 Q).le
 have Mc:=Ze hX hL DP P4 hT
 have US:x^(7/8:ℝ)*L^2≤ x*L^(-A-3):=by
   convert Kc (c:=2) BT AA Cr
     (show A+5≤ A+10 by linarith) (show (1/32:ℝ)≤1/8 by norm_num) using 1<;> norm_num
   all_goals ring_nf
   all_goals simp
 have Abg:2*(Q:ℝ)*Cd Q X T≤256*x*L^(-A-3):=by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):=by gcongr
     _=256*(x^(7/8:ℝ)*L^2):=by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,Ab5 hx];ring
     _≤_:=by nlinarith [US]
 have Cw:(k:ℝ)*((k:ℝ)+1)*Aa (X+1:ℕ)≤84*L^3:=by
   calc
     _≤(6*L)*(7*L)*(2*L):=by
       gcongr
       · dsimp [L,x] at *;linarith
       · exact HG hX
     _=_:=by ring
 have P9:0<(R:ℝ):=(AbW A0 _).trans_le hR
 have QU:4*x/(R:ℝ)≤4*x*L^(-A-6):=by
   calc
     _≤4*x/L^(A+10):=CQ (by positivity)
       (AbW A0 _) hR
     _=4*x*L^(-A-10):=by rw [show -A-10=-(A+10) by ring,Ab4 A0.le,Acr]
     _≤_:=Ae
       (AbV AA (by linarith)) (by positivity)
 have QI:x^(31/32:ℝ)*L≤ x*L^(-A-6):=by
   convert Kc (c:=1) BT AA Cr
     (show A+7≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1<;> norm_num
   all_goals ring_nf
   all_goals simp
 have QV:16*Ac (Cv Q)*x/Ac (T+1:ℕ)≤
     32*x*L^(-A-6):=by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):=by
       apply div_le_div₀ (by positivity) ?_ (AbW hx _) Iq
       gcongr
       exact YA DP hL
     _=32*(x^(31/32:ℝ)*L):=by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,Ab3]
       ring
     _≤_:=by nlinarith [QI]
 have QW:4*(Q:ℝ)*Cv Q*Ac X≤48*x*L^(-A-6):=by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
       rw [sqrt_eq_rpow]
       gcongr
       exact KJ DP hL
     _=48*x*L^(-A-9):=by
       rw [show -A-9=(-A-10)+1 by ring,Ab5 A0,Ab3]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by rw [←Ab5 hx];norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):=by ring
         _=_:=by rw [hh]
     _≤_:=Ae
       (AbV AA (by linarith)) (by positivity)
 have Q2:=Ack (Ack QU QV) QW
 have LO:((k:ℝ)*((k:ℝ)+1)*Aa (X+1:ℕ))*
     (4*x/(R:ℝ)+16*Ac (Cv Q)*x/Ac (T+1:ℕ)+
       4*(Q:ℝ)*Cv Q*Ac X)≤7056*x*L^(-A-3):=by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):=by
       apply Acj Cw (by linarith [Q2]) (by positivity) (by positivity)
     _=_:=by
       rw [show -A-3=(-A-6)+3 by ring,Ab5 A0]
       norm_num
       ring
 unfold Cy
 change _≤8000*x*L^(-A-3)
 nlinarith [Acu hx (AbW A0 (-A-3))]
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
lemma O1 {A:ℝ} (hA:0< A) {X:ℕ}
   (hX:16≤ X) (hL:2≤ Aa (X:ℝ))
   (Cr:(Aa (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)):
   ∃T k r n:ℕ,
     X+1≤2^k∧
     2*(X:ℝ)^(1/2:ℝ)*(Aa (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ)∧
     2^(r+n)≤ X∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(Aa (X:ℝ))^(-A-10)∧
     (Aa (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ)∧
     ((2^r:ℕ):ℝ)≤2*(Aa (X:ℝ))^(A+10)∧
     (n:ℝ)≤6*Aa (X:ℝ)∧
     (k:ℝ)≤6*Aa (X:ℝ)∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ)∧
     (X:ℝ)^(1/32:ℝ)≤ Ac (T+1:ℕ):=by
 let x:ℝ:=X
 let L:ℝ:=Aa x
 let B:ℝ:=A+10
 let y:ℝ:=2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:=⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:=CR (X+1:ℕ)
 let r:ℕ:=CR (L^B)
 let m:ℕ:=CR y
 have Abq:(16:ℝ)≤ x:=by dsimp [x];exact_mod_cast hX
 have BT:1≤ x:=by linarith
 have hx:0< x:=by linarith
 have AA:1≤ L:=by dsimp [L,x];linarith
 have A0:0< L:=by linarith
 have hB:0< B:=by dsimp [B];linarith
 have Ih:1≤ L^B:=one_le_rpow AA hB.le
 have Eh:L^(-B)≤1:=by simpa only [Ab2] using AbV AA (neg_nonpos.mpr hB.le)
 have PG:L^B*L^B≤ x^(1/2:ℝ):=by
   calc
     _≤ x^(1/32:ℝ)*x^(1/32:ℝ):=Acj Cr Cr (by positivity) (by positivity)
     _=x^(1/16:ℝ):=by rw [←Ab5 hx];norm_num
     _≤_:=AbV BT (by norm_num)
 have RI:-B=-A-10:=by dsimp [B];ring
 have Mq:y=2*(X:ℝ)^(1/2:ℝ)*(Aa (X:ℝ))^(-A-10):=by simp only [y,RI,L,x]
 have FM:L^B≤ y:=by
   have he:L^B*L^(-B)=1:=by rw [←Ab5 A0];simp
   calc
     _=(L^B*L^B)*L^(-B):=by rw [AcF,he,AcH]
     _≤ x^(1/2:ℝ)*L^(-B):=Ak PG (by positivity)
     _≤ y:=by dsimp [y];nlinarith [Aci (AbX hx.le (1/2:ℝ)) (AbX A0.le (-B))]
 have Mp:1≤ y:=Ih.trans FM
 have UE:r≤ m:=KQ FM
 have L8:=H7 Ih
 have I8:=H7 Mp
 have U0:4*x^(1/2:ℝ)≤ x:=by
   rw [←sqrt_eq_rpow]
   have hs:Ac x≤ x/4:=by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith
   linarith
 have VC:2*y≤ x:=by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):=by dsimp [y];ring
     _≤4*x^(1/2:ℝ):=(Ae Eh (by positivity)).trans_eq (AcH _)
     _≤_:=U0
 have I7:2^m≤ X:=by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):=I8.2.trans VC
   exact_mod_cast hh
 have VD:y≤(X+1:ℕ):=by
   have Abt:0≤ y:=by positivity
   have Mr:y≤ x:=by linarith
   push_cast
   change y≤ x+1
   linarith
 have Tp:m≤ k:=KQ VD
 have I3:=Ns (show 2≤ X by omega) (show 1≤ Aa (X:ℝ) by linarith)
 have Ju:r+(m-r)=m:=Nat.add_sub_of_le UE
 refine ⟨T,k,r,m-r,I3.1,?_,?_,?_,?_,?_,?_,I3.2,?_,?_⟩
 · rw [Ju,←Mq]
   exact I8.1.le
 · simpa only [Ju] using I7
 · rw [Ju]
   calc
     _≤2*y:=I8.2
     _=_:=by rw [Mq];ring
 · exact L8.1.le
 · exact L8.2
 · exact (by exact_mod_cast (GR m r).trans Tp:((m-r:ℕ):ℝ)≤ k).trans I3.2
 · exact Ach (AbX hx.le _)
 · have ht:=(lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:=sqrt_le_sqrt ht
   change Ac (x^(1/16:ℝ))≤ Ac ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←Ab6 hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,Acg] using hh
lemma OR {A M:ℝ} (hA:0< A) (hM:0≤ M)
   {X Q:ℕ} (hX:16≤ X) (hL:2≤ Aa (X:ℝ))
   (Cr:(Aa (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(Aa (X:ℝ))^(-A-10))
   (Cj:∀d:ℕ,0< d→(d:ℝ)≤(Aa (X:ℝ))^(A+11)→
     ∀χ:DCh d,χ.IsPrimitive→
       ‖A2 (X:ℝ) χ‖≤ M*(X:ℝ)*(Aa (X:ℝ))^(-2*A-14)):
   (∑q∈Ai 1 Q,(Ba (X:ℝ) q:ℝ))≤
     (8*M+192024)*(X:ℝ)*(Aa (X:ℝ))^(-A):=by
 obtain ⟨T,k,r,n,hk,Rm,Ik,hP,P8,Lf,hn,SA,hT,Iq⟩:=
   O1 hA hX hL Cr
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:ℝ:=X
 let L:ℝ:=Aa x
 have BT:1≤ x:=by dsimp [x];exact_mod_cast (by omega:1≤ X)
 have hx:0< x:=AcA Aco BT
 have AA:1≤ L:=by dsimp [L,x];linarith
 have A0:0< L:=AcA Aco AA
 have G9:Q≤ P:=by
   change Q≤2^(r+n)
   exact_mod_cast hQ.trans Rm
 have hH:(harmonic P:ℝ)≤2*L:=Lq Ik AA
 have G6:(harmonic P:ℝ)^2≤4*L^2:=by nlinarith [FR P]
 have UX:(∑d∈Ai 1 R,BM x d/(d.totient:ℝ))≤
     (R:ℝ)*(M*x*L^(-2*A-14)):=by
   apply Yv (by positivity)
   intro d hd IF χ Ad
   apply Cj d hd ?_ χ Ad
   calc
     (d:ℝ)≤ R:=by exact_mod_cast IF
     _≤2*L^(A+10):=Lf
     _≤ L*L^(A+10):=Ak hL (by positivity)
     _=L^(A+11):=by rw [show A+11=1+(A+10) by ring,Ab5 A0 1 (A+10),Ab3]
 have UY:(∑d∈Ai 1 R,BM x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
   calc
     _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
       apply Acj (UX.trans (Ak Lf (by positivity))) G6
         (Acp _) (by positivity)
     _=8*M*x*L^(-A-2):=by
       conv_rhs=>rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         Ab5 A0,Ab5 A0,Real.rpow_two]
       ring
     _≤_:=Ae
       (AbV AA (by linarith)) (by positivity)
 have B3:=Sn hA (show 2≤ X by omega) AA Ik
   hP P8 SA hT Iq Cr
 have Sg:((n:ℝ)*Cy P X T R k)*(harmonic P:ℝ)^2≤
     192000*x*L^(-A):=by
   calc
     _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
       apply Acj (Acj hn B3 (So _ _ _ _ _) (by positivity))
         G6 (Acp _) (by positivity)
     _=_:=by
       conv_rhs=>rw [show -A=(-A-3)+1+2 by ring,Ab5 A0,Ab5 A0,
         Ab3,Real.rpow_two]
       ring
 have AaM:(Nat.log 2 X:ℝ)≤6*L:=by
   have Fj:Nat.log 2 X≤ CR (X+1:ℕ):=by
     unfold CR
     rw [floor_natCast]
     exact (Nat.log_mono_right (ES X)).trans (ES _)
   exact (by exact_mod_cast Fj:(Nat.log 2 X:ℝ)≤(CR (X+1:ℕ):ℝ)).trans
     (Ns (show 2≤ X by omega) AA).2
 have AaN:Aa (P:ℝ)≤ L:=Cb Ik
 have Rk:(P:ℝ)*(Nat.log 2 X:ℝ)*Aa P≤24*x*L^(-A):=by
   calc
     _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by gcongr
     _=24*x^(1/2:ℝ)*L^(-A-8):=by
       rw [show -A-8=(-A-10)+1+1 by ring,Ab5 A0,Ab5 A0,Ab3]
       ring
     _≤_:=by
       have Vc:x^(1/2:ℝ)≤ x:=by
         simpa only [Ab3] using (AbV BT
           (by norm_num:(1/2:ℝ)≤1))
       apply Acj (Ae Vc (by norm_num:(0:ℝ)≤24))
         (AbV AA (by linarith)) (by positivity) (by positivity)
 have R6:=OQ X T k r n Q hk G9
 apply R6.trans
 change ((∑d∈Ai 1 R,BM x d/(d.totient:ℝ))+
   (n:ℝ)*Cy P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*Aa P≤(8*M+192024)*x*L^(-A)
 rw [add_mul]
 nlinarith [UY,Sg,Rk]
lemma OS {A M x:ℝ} (hA:0< A) (hM:0≤ M)
   (hx:0≤ x) (hX:16≤⌊x⌋₊) (hL:2≤ Aa (⌊x⌋₊:ℝ))
   (Cr:(Aa (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
   (Cj:∀d:ℕ,0< d→(d:ℝ)≤(Aa (⌊x⌋₊:ℝ))^(A+11)→
     ∀χ:DCh d,χ.IsPrimitive→
       ‖A2 (⌊x⌋₊:ℝ) χ‖≤ M*(⌊x⌋₊:ℝ)*(Aa (⌊x⌋₊:ℝ))^(-2*A-14)):
   (∑q∈Ai 1 ⌊x^(1/2:ℝ)*(Aa x)^(-(A+10))⌋₊,(Ba x q:ℝ))≤
     ((8*M+192028)*(2:ℝ)^A)*x*(Aa x)^(-A):=by
 let X:ℕ:=⌊x⌋₊
 let Q:ℕ:=⌊x^(1/2:ℝ)*(Aa x)^(-(A+10))⌋₊
 let L:ℝ:=Aa (X:ℝ)
 have Ln:(16:ℝ)≤ X:=by
   change (16:ℝ)≤(⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have Qw:(1:ℝ)≤ X:=by linarith
 have BD:(0:ℝ)< X:=by linarith
 have DT:(X:ℝ)≤ x:=Ach hx
 have Iz:x<(X:ℝ)+1:=lt_floor_add_one x
 have AA:1≤ L:=by dsimp [L,X];linarith
 have A0:0< L:=by linarith
 have LU:L≤ Aa x:=Ab0 BD DT
 have AaS:0< Aa x:=A0.trans_le LU
 have AaQ:Aa x≤2*L:=
   calc
     _≤ Aa (X+1:ℕ):=Ab0 (BD.trans_le DT) (by push_cast;linarith)
     _≤_:=HG (by omega)
 have Ej:x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _≤ Ac (4*(X:ℝ)):=sqrt_le_sqrt (by linarith)
     _=_:=by rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4)];norm_num
 have hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
   calc
     _≤ x^(1/2:ℝ)*(Aa x)^(-(A+10)):=Ach (by positivity)
     _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=Acj Ej
       (rpow_le_rpow_of_nonpos A0 LU (by linarith)) (by positivity) (by positivity)
     _=_:=by congr 1;congr 1;ring
 have Eh:L^(-A-10)≤1:=by
   simpa only [Ab2] using AbV AA
     (show -A-10≤0 by linarith)
 have DP:Q≤ X:=by
   have UB:2*(X:ℝ)^(1/2:ℝ)≤ X:=by
     rw [←sqrt_eq_rpow]
     have hs:Ac (X:ℝ)≤(X:ℝ)/2:=by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith
     linarith
   have Sh:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
     simpa only [AcH] using Ae Eh
       (by positivity:0≤2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ)≤ X:=hQ.trans (Sh.trans UB)
   exact_mod_cast hh
 have TD:=OR hA hM hX hL Cr hQ Cj
 have hH:(harmonic Q:ℝ)≤2*L:=Lq DP AA
 have Hh:L^2≤(X:ℝ)*L^(-A):=by
   convert Kc (c:=2) Qw AA Cr
     (show A+2≤ A+10 by linarith) (show (1/32:ℝ)≤1 by norm_num) using 1<;> norm_num
 have JF:(∑q∈Ai 1 Q,(Ba x q:ℝ))≤
     (8*M+192028)*(X:ℝ)*L^(-A):=by
   have hh:=YN hx Q
   have G6:(harmonic Q:ℝ)^2≤4*L^2:=by nlinarith [FR Q]
   nlinarith [TD,hh,Hh,G6]
 have AaR:L^(-A)≤(2:ℝ)^A*(Aa x)^(-A):=by
   calc
     _≤(Aa x/2)^(-A):=rpow_le_rpow_of_nonpos (by linarith)
       (by linarith) (by linarith)
     _=_:=by
       rw [Real.div_rpow (by linarith:0≤ Aa x) (by norm_num:(0:ℝ)≤2),
         Ab4 (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
       ring
 apply JF.trans
 calc
   _≤(8*M+192028)*x*((2:ℝ)^A*(Aa x)^(-A)):=by gcongr
   _=_:=by ring
lemma N2 (hs:Ks):HV:=by
 intro A hA
 obtain ⟨M,hM,x₀,Mn,Qj⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)) atTop atTop:=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑q∈Ai 1 ⌊x^(1/2:ℝ)*(Aa x)^(-(A+10))⌋₊,(Ba x q:ℝ))≤
       ((8*M+192028)*(2:ℝ)^A)*x*(Aa x)^(-A):=by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (KT (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply OS hA hM.le hx hX hL hp
   intro d hd hdL χ Ad
   convert Qj (⌊x⌋₊:ℝ) hxsw d hd hdL χ Ad using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:=eventually_atTop.mp he
 refine ⟨max z 2,by linarith [Acs z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((Act z (2:ℝ)).trans hx)
open Complex Filter Topology
def AQ {q:ℕ} [NeZero q] (χ:DCh q):ℂ→ℂ:=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction
def Fx {q:ℕ} [NeZero q]
   (χ:DCh q) (s:ℂ):ℂ:=
 -deriv (AQ χ) s/AQ χ s
lemma J3 {q:ℕ} [NeZero q]
   (χ:DCh q):Differentiable ℂ (AQ χ):=by
 unfold AQ
 split_ifs with Ad
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction Ad
lemma J4 {q:ℕ} [NeZero q]
   (χ:DCh q) {s:ℂ} (hs:1≤ s.re):
   AQ χ s≠0:=by
 unfold AQ
 split_ifs with Ad
 · rcases eq_or_ne s 1 with rfl | Bj
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne Bj]
     refine mul_ne_zero (sub_ne_zero.mpr Bj) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr Bj) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl Ad) hs
lemma Xh {q:ℕ} [NeZero q]
   (χ:DCh q) {s:ℂ} (hs:AQ χ s≠0):
   AnalyticAt ℂ (Fx χ) s:=by
 have h:=(J3 χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma Xi {q:ℕ} [NeZero q]
   (χ:DCh q) {s:ℂ} (hs:1< s.re):
   Fx χ s=
     LSeries (fun n:ℕ=>χ (n:ZMod q)*(Aq n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):=by
 have Bj:s≠1:=by intro h;simp [h] at hs
 have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(Aq n:ℂ)) s=
   -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s /
     LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases Ad:χ=1
 · subst χ
   have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:DCh q) (.inr Bj) hs.le
   simp only [Fx,AQ,↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q Bj,
     LFunctionTrivChar₁,update_of_ne Bj]
   change -((s-1)*deriv (E0 (1:DCh q)) s +
     E0 (1:DCh q) s) /
     ((s-1)*E0 (1:DCh q) s)=_
   field_simp
   ring
 · simp [Fx,AQ,Ad]
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def Co (A:ℝ→ℂ) (u:ℝ) (s:ℂ):ℂ:=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma H6 {A:ℝ→ℂ} {u D:ℝ} (hu:0< u) (hD:0≤ D)
   (hA:Measurable A) (Bh:∀t,u< t→‖A t‖≤ D) {s:ℂ} (hs:0< s.re):
   IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re< -1:=by simp only [neg_re,add_re,one_re];linarith
 have hi:=(integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:=(integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,AL,Acl (Aci hD (Acn _))]
 exact Ak (Bh t ht) (Acn _)
lemma KN {A:ℝ→ℂ} {u D:ℝ} (hu:0< u) (_hD:0≤ D)
   (_hA:Measurable A) (Bh:∀t,u< t→‖A t‖≤ D) {s:ℂ} (hs:0< s.re):
   ‖Co A u s‖≤ D*u^(-s.re)/s.re:=by
 have hi:=(integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu).const_mul D
 calc
   _≤∫ t in Ioi u,D*t^(-s.re-1):=by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re=-s.re-1:=by ring
     rw [he]
     exact Ak (Bh t ht) (AbX (hu.trans ht).le _)
   _=_:=by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1< -1) hu]
     ring_nf
lemma OG {A:ℝ→ℂ} {u:ℝ} (hu:0≤ u) (s:ℂ):
   Co A u s=mellin ((Ioi u).indicator A) (-s):=by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw [he]
 unfold Co
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [AcE]
 congr 2
 ring
lemma OF {A:ℝ→ℂ} {u D:ℝ} (hu:0< u) (hD:0≤ D)
   (hA:Measurable A) (Bh:∀t,u< t→‖A t‖≤ D) {s:ℂ} (hs:0< s.re):
   DifferentiableAt ℂ (Co A u) s:=by
 let B:=(Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀t,‖B t‖≤ D:=by
   intro t
   by_cases ht:u< t
   · simpa [B,ht] using Bh t ht
   · simpa [B,ht] using hD
 have SS:LocallyIntegrableOn B (Ioi 0):=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have Vk:B=O[atTop] (fun t:ℝ=>t^(-(0:ℝ))):=by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have Q0:B=O[𝓝[>] 0] (fun t:ℝ=>t^(-(-s.re-1))):=by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow SS Vk
   (by simpa using hs:(-s).re<0) Q0 (by simp:-s.re-1<(-s).re)
 have he:Co A u=fun z=>mellin B (-z):=funext (OG hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma WI {f:ℕ→ℂ} {q:ℕ} (hq:0< q)
   (hp:∀n,f (q+n)=f n) (hz:∑n∈range q,f n=0)
   (hb:∀n,‖f n‖≤1) (N:ℕ):‖∑n∈range N,f n‖≤ q:=by
 induction N using Nat.strong_induction_on with
 | h N ih=>
   by_cases hN:N< q
   · calc
       _≤∑n∈range N,‖f n‖:=norm_sum_le _ _
       _≤∑_n∈range N,(1:ℝ):=Aby (fun n _=>hb n)
       _=N:=by simp
       _≤ q:=by exact_mod_cast hN.le
   · have he:q+(N-q)=N:=Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,AcK]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (AcA hq (not_lt.mp hN)) hq)
lemma KI {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1):∑n∈range q,χ (n:ZMod q)=0:=by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:=(ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q=>
   have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one Ad)
   change (∑i:Fin (q+1),χ i)=0 at hz
   calc
     _=∑i:Fin (q+1),χ (i:Fin (q+1)):=by
       apply Abz rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:=hz
lemma Op {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) (N:ℕ):‖∑n∈Icc 1 N,χ (n:ZMod q)‖≤ q+1:=by
 have hr:=WI (NeZero.pos q)
   (f:=fun n=>χ (n:ZMod q)) (by intro n;simp)
   (KI Ad) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑n∈range (N+1),χ (n:ZMod q)=
     χ (0:ZMod q)+∑n∈Icc 1 N,χ (n:ZMod q):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (De N)]
   simp
 rw [he] at hr
 calc
   _=‖(χ (0:ZMod q)+∑n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:=by congr 1;ring
   _≤‖χ (0:ZMod q)+∑n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:=norm_sub_le _ _
   _≤ q+1:=Ack hr (χ.norm_le_one _)
def AH (f:ℕ→ℂ) (c:ℂ) (t:ℝ):ℂ:=
 (∑n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma Fu (f:ℕ→ℂ) (c:ℂ):
   Measurable (AH f c):=by
 exact ((measurable_of_countable (fun N:ℕ=>∑n∈Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def BW (f:ℕ→ℂ) (c:ℂ) (s:ℂ):ℂ:=
 c+s*Co (AH f c) 1 s
lemma J7 {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀t,1< t→‖AH f c t‖≤ D) {s:ℂ} (hs:0< s.re):
   DifferentiableAt ℂ (BW f c) s:=by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (OF Aco hD (Fu f c) hb hs))
lemma J8 {f:ℕ→ℂ} {c:ℂ} {D:ℝ}
   (hf:∀n,‖f n‖≤1) (hD:0≤ D)
   (hb:∀t,1< t→‖AH f c t‖≤ D) {s:ℂ} (hs:1< s.re):
   BW f c s=LSeries f s-c/(s-1):=by
 have hO:(fun n=>∑k∈Icc 1 n,‖f k‖)=O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):=by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
   simp only [Ab3,AcG,AL]
   rw [Acl (AbA (fun _ _=>Acn _))]
   calc
     _≤∑_k∈Icc 1 n,(1:ℝ):=Aby (fun n _=>hf n)
     _≤|(n:ℝ)|:=by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have IY:=H6 Aco hD (Fu f c) hb
   (Aco.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) Aco
 have he (t:ℝ) (ht:1< t):
     (∑k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1))=
     AH f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
   have DX:(t:ℂ)≠0:=by exact_mod_cast (Aco.trans ht).ne'
   have HB:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ DX]
     congr 1
     ring
   dsimp [AH]
   rw [sub_mul,AcF c,HB]
   ring
 have Dl:s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re< -1) Aco]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=-(s-1):=by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add IY (hi.const_mul c),integral_const_mul,hv]
 dsimp [BW,Co]
 field_simp [Dl]
 ring
lemma Ng {f:ℕ→ℂ} (hf:f 0=0) (N:ℕ):
   ∑k∈Icc 0 N,f k=∑k∈Icc 1 N,f k:=by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (De N)]
 simp [hf]
lemma ZG {f:ℕ→ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤ N)
   {s:ℂ} (hs:0< s.re):
   ∑n∈Icc 1 N,f n*(n:ℂ)^(-s)=
     (∑n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
 have CF:(1:ℝ)≤ N:=by exact_mod_cast hN
 have Dl:s≠0:=Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)):
     HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
   rw [show -(s+1)=-s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((Aco.trans_le ht.1).ne') (neg_ne_zero.mpr Dl)
 have Rd:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (Aco.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
   Rd.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (Ah 1 N):Finset ℕ)=Ai 1 N:=by
   ext k
   simp only [En,Ax,Av]
   omega
 have IZ:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑k∈Icc 0 ⌊t⌋₊,f k)=
     (-s)*∫ t in (1:ℝ)..N,(∑k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
   rw [intervalIntegral.integral_of_le CF,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Ng hf]
   ring
 simp only [Acg,ofReal_natCast,ofReal_one] at ha
 rw [IZ] at ha
 simp only [one_cpow,AcG,Ng hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs=>rw [←he,sum_insert (by simp)]
 simp only [Acg,one_cpow,AcH]
 simp_rw [AcE (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma OD {N:ℝ} (hN:1≤ N) (s:ℂ):
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ)∉Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN];simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=1-s:=by ring
   rw [he]
   field_simp
lemma XR {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤ D) (hb:∀t,1< t→‖AH f c t‖≤ D)
   {N:ℕ} (hN:1≤ N) {s:ℂ} (hs:0< s.re):
   BW f c s=(∑n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
     AH f c N*(N:ℂ)^(-s) +
     s*Co (AH f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 have CF:(1:ℝ)≤ N:=by exact_mod_cast hN
 have AU:(N:ℂ)≠0:=by exact_mod_cast (AcA Nat.zero_lt_one hN).ne'
 have hi:=H6 Aco hD (Fu f c) hb hs
 have Ct:=intervalIntegral.integral_Ioi_sub_Ioi hi CF
 have hp:∀t∈Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
   intro t ht
   have DX:(t:ℂ)≠0:=by exact_mod_cast (Aco.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ DX]
   congr 1
   ring
 have Di:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N:=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le CF];simp))
 have IY:IntervalIntegrable (fun t:ℝ=>AH f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le CF).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have IZ:(∫ t in (1:ℝ)..N,(∑n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)))=
     (∫ t in (1:ℝ)..N,AH f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add IY (Di.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le CF] at ht
   dsimp [AH]
   rw [sub_mul,AcF c,hp t ht]
   ring
 have Bb:=ZG hf hN hs
 rw [IZ,←Ct] at Bb
 have AO:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ AU]
   congr 1
 have hc:=OD CF s
 simp only [ofReal_natCast] at hc
 dsimp [BW,Co]
 rw [Bb]
 simp only [AH,floor_natCast,ofReal_natCast]
 rw [sub_mul,AcF c,AO,sub_eq_iff_eq_add.mp hc]
 ring
lemma YJ {f:ℕ→ℂ} (hf:∀n,‖f n‖≤1) {ε:ℝ} (Au:0< ε)
   {s:ℂ} (hs:1-ε≤ s.re) {N:ℕ} (_hN:1≤ N):
   ‖∑n∈Icc 1 N,f n*(n:ℂ)^(-s)‖≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
 have Va:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)):=
   Real.summable_nat_rpow.mpr (by linarith)
 calc
   _≤∑n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=norm_sum_le _ _
   _≤∑n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
     apply Aby
     intro n hn
     have Ef:(1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
     have Tz:(n:ℝ)≤ N:=by exact_mod_cast (mem_Icc.mp hn).2
     have AU:=Aco.trans_le Ef
     rw [norm_mul]
     have Tx:(n:ℂ)=((n:ℝ):ℂ):=by simp
     rw [Tx,norm_cpow_eq_rpow_re_of_pos AU,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):=by simpa using Ak (hf n) (AbX AU.le (-s.re))
       _≤(n:ℝ)^(-1+ε):=AbV Ef (by linarith)
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←Ab5 AU];congr 1;ring
       _≤_:=Ae (rpow_le_rpow AU.le Tz (by positivity))
         (AbX AU.le _)
   _=(∑n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [AbD]
   _≤_:=Ak (Va.sum_le_tsum _ (fun n _=>AbX n.cast_nonneg _))
     (AbX N.cast_nonneg _)
lemma WB {ε N:ℝ} (Au:0< ε) (hN:1≤ N)
   {s:ℂ} (hs:1-ε≤ s.re):
   ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤ N^ε/ε:=by
 have hn:(0:ℝ)∉Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN];simp
 calc
   _≤∫ t in (1:ℝ)..N,t^(-1+ε):=by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht=>?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (Aco.trans ht.1),neg_re]
     exact AbV ht.1.le (by linarith)
   _=(N^ε-1)/ε:=by
     rw [integral_rpow (.inl (by linarith:-1< -1+ε))]
     have he:-1+ε+1=ε:=by ring
     simp [he]
   _≤_:=B0 (by linarith) Au.le
lemma XT {f:ℕ→ℂ} {c:ℂ} {D ε:ℝ}
   (FZ:f 0=0) (hf:∀n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤ D)
   (hb:∀t,1≤ t→‖AH f c t‖≤ D)
   (Au:0< ε) (AV:ε≤1/2) {N:ℕ} (hN:1≤ N) {s:ℂ}
   (hs:1-ε≤ s.re) (Aac:D*(1+‖s‖)≤ N):
   ‖BW f c s‖≤((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
 have CF:(1:ℝ)≤ N:=by exact_mod_cast hN
 have E3:=Aco.trans_le CF
 have Dl:0< s.re:=by linarith
 have Ee:1/2≤ s.re:=by linarith
 have Ct:=KN E3 hD (Fu f c)
   (fun t ht=>hb t (CF.trans ht.le)) Dl
 have Q1:‖AH f c N*(N:ℂ)^(-s)‖≤ D*(N:ℝ)^(-s.re):=by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos E3,neg_re]
   exact Ak (hb _ CF) (AbX E3.le _)
 have Cj:‖AH f c N*(N:ℂ)^(-s)‖ +
     ‖s*Co (AH f c) N s‖≤2*(N:ℝ)^ε:=by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
     apply (Acq Dl).mpr
     have hn:=AbX E3.le (-s.re)
     nlinarith [Aci hD hn,Aci (Aci hD hn) (AcB.mpr Ee)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
     nth_rw 1 [←Ab3 (N:ℝ)]
     rw [←Ab5 E3]
     apply AbV CF
     linarith
   calc
     _≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
       nth_rw 2 [norm_mul]
       exact Ack Q1 (Ae (Ct.trans ht) (Acn s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
       have FU:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
       nlinarith [Aci (AcB.mpr FU) (AbX E3.le (-s.re))]
     _≤_:=by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
   rw [norm_mul]
   exact (Ak hc (Acn _)).trans (by simpa using WB Au CF hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=AbV CF (by linarith)
 rw [XR FZ hD (fun t ht=>hb t ht.le) hN Dl]
 calc
   _≤‖∑n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖AH f c N*(N:ℂ)^(-s)‖ +
       ‖s*Co (AH f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
     calc
       _≤‖(∑n∈Icc 1 N,f n*(n:ℂ)^(-s))-AH f c N*(N:ℂ)^(-s) +
            s*Co (AH f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
       _≤(‖(∑n∈Icc 1 N,f n*(n:ℂ)^(-s))-AH f c N*(N:ℂ)^(-s)‖ +
            ‖s*Co (AH f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=Ack (norm_add_le _ _) le_rfl
       _≤_:=by
         have BE:=norm_sub_le (∑n∈Icc 1 N,f n*(n:ℂ)^(-s)) (AH f c N*(N:ℂ)^(-s))
         linarith
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=Ack (Ack (YJ hf Au hs hN) Cj) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by linarith [B0 hp Au.le]
   _=_:=by ring
lemma HK {ε:ℝ} (Au:0< ε) (AV:ε≤1/2):
   ∃K:ℝ,0< K∧∀(f:ℕ→ℂ) (c:ℂ) (D:ℝ),
     f 0=0→(∀n,‖f n‖≤1)→‖c‖≤1→0≤ D→
     (∀t,1≤ t→‖AH f c t‖≤ D)→
     ∀s:ℂ,1-ε≤ s.re→
     ‖BW f c s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 let K₀:=(∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
 have D9:0< K₀:=by
   have ht:0≤∑' n:ℕ,(n:ℝ)^(-1-ε):=tsum_nonneg (fun n=>AbX n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε),by positivity,?_⟩
 intro f c D FZ hf hc hD hb s hs
 let B:=(D+1)*(‖s‖+2)
 have hB:1≤ B:=by dsimp [B];nlinarith [Acn s]
 let N:=⌈B⌉₊
 have K4:B≤(N:ℝ):=le_ceil B
 have hN:1≤ N:=by exact_mod_cast (hB.trans K4)
 have PR:(N:ℝ)≤2*B:=by
   have:=Nat.ceil_lt_add_one (Aco.trans_le hB).le
   change (N:ℝ)< B+1 at this
   linarith
 have Ro:=XT FZ hf hc hD hb Au AV hN hs
   (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at K4;nlinarith [Acn s]))
 calc
   _≤ K₀*(N:ℝ)^(2*ε):=Ro
   _≤ K₀*(2*B)^(2*ε):=Ae
     (rpow_le_rpow N.cast_nonneg PR (by positivity)) D9.le
   _=_:=by rw [mul_rpow (by norm_num) (by linarith:0≤ B)];ring
def B4 (f:ℕ→ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma GM (f:ℕ→ℂ):B4 f 0=0:=by simp [B4]
lemma Ep {f:ℕ→ℂ} (hf:∀n,‖f n‖≤1) (n:ℕ):
   ‖B4 f n‖≤1:=by
 by_cases hn:n=0<;> simp [B4,hn,hf]
lemma Ki (f:ℕ→ℂ) (N:ℕ):
   ∑n∈Icc 1 N,B4 f n=∑n∈Icc 1 N,f n:=by
 apply Abz rfl
 intro n hn
 simp [B4,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma HW (f:ℕ→ℂ) (s:ℂ):
   LSeries (B4 f) s=LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp [B4,hn]
lemma E2 {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) (t:ℝ):
   ‖AH (B4 (fun n=>χ (n:ZMod q))) 0 t‖≤ q+1:=by
 simpa [AH,Ki] using Op Ad ⌊t⌋₊
lemma FF {t:ℝ} (ht:1≤ t):
   ‖AH (B4 (fun _=>1)) 1 t‖≤1:=by
 simp only [AH,Ki,AbH,nsmul_eq_mul,
   AcH,Nat.card_Icc,FD,AcG]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,AL]
 have DX:=(show (0:ℝ)≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (Ach DX))]
 have:=lt_floor_add_one t
 linarith
lemma GN {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) {s:ℂ} (hs:0< s.re):
   BW (B4 (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:=by
 let f:=B4 (fun n=>χ (n:ZMod q))
 have C6:AnalyticOnNhd ℂ (BW f 0) {s:ℂ | 0< s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (J7 (by positivity:(0:ℝ)≤ q+1)
     (fun t _=>E2 Ad t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0< s.re}:=
   fun s _=>(differentiable_LFunction Ad).analyticAt s
 have he:BW f 0=ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   rw [J8 (Ep (fun n=>χ.norm_le_one _))
     (by positivity:(0:ℝ)≤ q+1) (fun t _=>E2 Ad t) hz]
   simp only [zero_div,AcN]
   rw [HW,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact C6.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0< s.re} by norm_num) he hs
lemma NB {ε:ℝ} (Au:0< ε) (AV:ε≤1/2):
   ∃K:ℝ,0< K∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ≠1→
     ∀s:ℂ,1-ε≤ s.re→
     ‖χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=HK Au AV
 refine ⟨K,hK,fun q _ χ Ad s hs=>?_⟩
 have he:=h _ 0 (q+1) (GM _) (Ep (fun n=>χ.norm_le_one _))
   (by simp) (by positivity) (fun t _=>E2 Ad t) s hs
 rw [GN Ad (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma MX {ε:ℝ} (Au:0< ε) (AV:ε≤1/2):
   ∃K:ℝ,0< K∧∀(f:ℕ→ℂ) (c:ℂ) (D:ℝ),
     f 0=0→(∀n,‖f n‖≤1)→‖c‖≤1→0≤ D→
     (∀t,1≤ t→‖AH f c t‖≤ D)→
     ∀s:ℂ,1-ε/2≤ s.re→
     ‖deriv (BW f c) s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=HK Au AV
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D FZ hf hc hD hb s hs
 have Mt:0< ε/2:=by positivity
 have Dj (z:ℂ) (hz:dist z s≤ε/2):1-ε≤ z.re:=by
   have hd:=re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (BW f c) (ball s (ε/2)):=by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ Mt.ne']
   intro z hz
   exact (J7 hD (fun t ht=>hb t ht.le) (by
     have:=Dj z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have QZ (z:ℂ) (hz:z∈Metric.sphere s (ε/2)):
     ‖BW f c z‖≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
   have Ec:=Metric.mem_sphere.mp hz
   have VH:=Dj z Ec.le
   have A3:‖z‖+2≤2*(‖s‖+2):=by
     have:‖z‖≤ dist z s+‖s‖:=by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [Ec] at this
     nlinarith [Acn s]
   calc
     _≤ K*((D+1)*(‖z‖+2))^(2*ε):=h f c D FZ hf hc hD hb z VH
     _≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):=Ae
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _=_:=by rw [mul_rpow (by positivity) (by positivity)];ring
 have FW:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le Mt hd QZ
 convert FW using 1
 ring
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma WR {a:ℕ→ℝ} {M r z:ℝ} (_hM:0≤ M)
   (hr:0< r) (hz:0≤ z) (GB:z< r)
   (hb:∀n,|a n|≤ M/r^n) (N:ℕ):
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤ M*(z/r)^N/(1-z/r):=by
 have DZ:0≤ z/r:=Acw hz hr.le
 have Fs:z/r<1:=(div_lt_one hr).mpr GB
 have hg:=(summable_geometric_of_lt_one DZ Fs).mul_left (M*(z/r)^N)
 have Bh (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
   rw [AL,abs_mul,Acl (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):=Ak (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):=by rw [div_pow];ring
     _=_:=by rw [pow_add];ring
 have hn:=hg.of_nonneg_of_le (fun n=>Acn _) Bh
 calc
   _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:=(AL _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum Bh hg
   _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one DZ Fs];rfl
lemma XZ {a:ℕ→ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0≤ M) (hr:0< r) (hz:1< z) (GB:z< r)
   (hb:∀n,|a n|≤ M/r^n) (EB:1-R≤ a 0)
   (ha:∀n,-R≤ a n) (hN:1≤ N)
   (Mk:(∑' n:ℕ,a n*z^n)≤ R/(z-1))
   (Ct:M*(z/r)^N/(1-z/r)≤1/2):
   (z-1)/2≤ R*z^N:=by
 have RL:∀n,(if n=0 then 1 else (0:ℝ))-R*z^n≤ a n*z^n:=by
   intro n
   by_cases hn:n=0
   · simpa [hn] using EB
   · simp only [hn,↓reduceIte,zero_sub]
     nlinarith [Ak (ha n) (pow_nonneg (Aco.trans hz).le n)]
 have A5:=Aby (s:=range N) (fun n _=>RL n)
 have Bd:(∑n∈range N,if n=0 then 1 else (0:ℝ))=1:=by simp [show 0< N by omega]
 rw [AbK,Bd,←AbE] at A5
 have JD:=WR hM hr (Aco.trans hz).le GB hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):=by
   have:=(abs_le.mp (JD.trans Ct)).1
   linarith
 have hs:Summable (fun n:ℕ=>a n*z^n):=by
   have DZ:0≤ z/r:=by positivity
   have Fs:z/r<1:=(div_lt_one hr).mpr GB
   apply ((summable_geometric_of_lt_one DZ Fs).mul_left M).of_norm_bounded
   intro n
   rw [AL,abs_mul,Acl (pow_nonneg (Aco.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:=Ak (hb _) (pow_nonneg (Aco.trans hz).le _)
     _=M*(z/r)^n:=by rw [div_mul_eq_mul_div,div_pow];ring
 have Lx:=hs.sum_add_tsum_nat_add N
 have hm:1/2≤ R/(z-1)+R*(∑n∈range N,z^n):=by linarith
 have B7:=geom_sum_mul z N
 have hv:=(Acv (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑n∈range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have F1:R+R*(∑n∈range N,z^n)*(z-1)=R*z^N:=by
   rw [AcF R,B7]
   ring
 rw [F1] at hv
 linarith
def Cn (H:ℂ→ℂ) (n:ℕ):ℝ:=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma Yq {H:ℂ→ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r):
   HasSum (fun n=>Cn H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
 have DA:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:=by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):=by push_cast;ring
   simpa [he,norm_real,AL] using hz
 have hs:=(Complex.hasSum_taylorSeries_on_ball hf DA).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n=>((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Cn]
 have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):=by push_cast;ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow];congr 1;ring]
 have B8:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2)=
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
 rw [B8]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   AcI,AcN]
lemma Yr {H:ℂ→ℂ} {r M:ℝ} (hr:0< r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀s∈Metric.sphere 2 r,‖H s‖≤ M) (n:ℕ):
   |Cn H n|≤ M/r^n:=by
 have FW:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have Aax:(n.factorial:ℝ)≠0:=by positivity
 calc
   _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [norm_pow]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
   _=_:=by field_simp
lemma Ys (R:ℝ) (n:ℕ):
   Cn (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:=by
 unfold Cn
 simp only [Acr,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
   rw [iteratedDeriv_eq_iterate]
   simpa only [AcG,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,AcH] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow];simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
     _=_:=by rw [hp,inv_mul_cancel₀ hf];ring
 rw [he,ofReal_re]
lemma Yu {F G:ℂ→ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ):
   Cn (fun s=>F s-G s) n=Cn F n-Cn G n:=by
 unfold Cn
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma Yp {a:ℕ→ℂ} (ha:∀n,0≤ a n)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ):
   0≤ Cn (LSeries a) n:=by
 have h:=LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
 have hr:=(Complex.nonneg_iff.mp h).1
 unfold Cn
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2=
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw [he]
 simpa using Aci hf hr
open scoped ComplexOrder in
lemma NF {a:ℕ→ℂ} (ha:∀n,0≤ a n)
   (FQ:1≤ a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)):
   1≤(LSeries a 2).re:=by
 have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
 have Dn:LSeries.term a 2 1=a 1:=by simp
 rw [Dn] at hl
 exact (Complex.le_def.mp (FQ.trans hl)).1
open scoped ComplexOrder in
lemma Yt {H:ℂ→ℂ} {a:ℕ→ℂ} {R:ℝ}
   (ha:∀n,0≤ a n) (FQ:1≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
   (he:H=ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)):
   1-R≤(H 2).re∧∀n,-R≤ Cn H n:=by
 have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2:=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:=NF ha FQ hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith
 · intro n
   unfold Cn
   rw [he.iteratedDeriv_eq]
   change -R≤ Cn (fun s=>LSeries a s-(R:ℂ)/(s-1)) n
   rw [Yu hL hP,Ys]
   linarith [Yp ha hc n]
lemma X0 {a:ℕ→ℝ} {R A Q z ε:ℝ}
   (hA:0≤ A) (hQ:2≤ Q) (Ld:12*A≤ Q)
   (hz:1< z) (Ek:z≤5/4) (Abv:60*(z-1)≤ε)
   (hb:∀n,|a n|≤(A*Q^4)/(3/2)^n)
   (EB:1-R≤ a 0) (ha:∀n,-R≤ a n)
   (hv:(∑' n:ℕ,a n*z^n)≤ R/(z-1)):
   ((z-1)/(2*z))*Q^(-ε)≤ R:=by
 have CG:0< Q:=by linarith
 have Il:1≤ Q:=by linarith
 have SW:0< Aa Q:=Dq (by linarith)
 have Fp:0< z:=by linarith
 have S5:0< Aa z:=Dq hz
 let N:ℕ:=⌈60*Aa Q⌉₊
 have PT:60*Aa Q≤(N:ℝ):=le_ceil _
 have PS:(N:ℝ)<60*Aa Q+1:=Nat.ceil_lt_add_one (by positivity)
 have hN:1≤ N:=by
   have:0<(N:ℝ):=AcA (by positivity) PT
   exact_mod_cast (show 1≤ N from GH.mpr (by exact_mod_cast this.ne'))
 have DZ:0≤ z/(3/2):=by positivity
 have Fs:z/(3/2)≤5/6:=by linarith
 have S7:Aa (5/6:ℝ)≤-(1/6:ℝ):=by
   have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5/6)
   linarith
 have Ru:(z/(3/2))^N≤ Q^(-10:ℝ):=by
   calc
     _≤(5/6:ℝ)^N:=pow_le_pow_left₀ DZ Fs N
     _=Real.exp (Aa (5/6:ℝ)*(N:ℝ)):=by rw [←AbY,rpow_def_of_pos (by norm_num:(0:ℝ)<5/6)]
     _≤ Real.exp (Aa Q*(-10)):=by
       apply exp_le_exp.mpr
       have PQ:(0:ℝ)≤ N:=Ab8 N
       nlinarith [Ak S7 PQ]
     _=_:=(rpow_def_of_pos CG _).symm
 have Ct:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
   have Bi:0<1-z/(3/2):=by linarith
   have AO:Q^4*Q^(-10:ℝ)≤ Q⁻¹:=by
     calc
       _=Q^(-6:ℝ):=by
         rw [←AbY,←Ab5 CG]
         norm_num
       _≤ Q^(-1:ℝ):=AbV Il (by norm_num)
       _=Q⁻¹:=Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤ A/Q:=by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):=Ae Ru (by positivity)
       _≤ A*Q⁻¹:=by rw [AcF];exact Ae AO hA
       _=_:=by rw [Acr]
   have ZT:A/Q≤1/12:=(Acq CG).mpr (by linarith)
   apply (Acq Bi).mpr
   nlinarith
 have UA:=XZ (by positivity:(0:ℝ)≤ A*Q^4)
   (by norm_num:(0:ℝ)<3/2) hz (by linarith:z<3/2) hb EB ha hN hv Ct
 have VM:z^N≤ z*Q^ε:=by
   have S6:60*Aa z≤ε:=by
     have:=Real.log_le_sub_one_of_pos Fp
     linarith
   calc
     _=Real.exp (Aa z*(N:ℝ)):=by rw [←AbY,rpow_def_of_pos Fp]
     _≤ Real.exp (Aa z+(Aa Q)*ε):=by
       apply exp_le_exp.mpr
       have h1:=Ae PS.le S5.le
       have h2:=Ae S6 SW.le
       nlinarith
     _=_:=by rw [Real.exp_add,Real.exp_log Fp,rpow_def_of_pos CG]
 have hR:0≤ R:=by
   by_contra! h
   have:=mul_neg_of_neg_of_pos h (pow_pos Fp N)
   linarith
 have Aba:(z-1)/2≤ R*(z*Q^ε):=UA.trans (Ae VM hR)
 rw [Ab4 CG.le,←Acr]
 apply (Acq (AbW CG ε)).mpr
 apply (Acq (by positivity:(0:ℝ)<2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def Bx:ℂ→ℂ:=
 BW (B4 (fun _=>1)) 1
lemma HU {s:ℂ} (hs:0< s.re):
   DifferentiableAt ℂ Bx s:=
 J7 zero_le_one (fun _ ht=>FF ht.le) hs
lemma ZI {s:ℂ} (hs:1< s.re):
   Bx s=riemannZeta s-1/(s-1):=by
 rw [Bx,J8 (Ep (by simp))
   zero_le_one (fun _ ht=>FF ht.le) hs,HW]
 rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma MK {s:ℂ} (hs:0< s.re):
   LFunctionTrivChar₁ 1 s=(s-1)*Bx s+1:=by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0< s.re}:=
   fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*Bx s+1) {s:ℂ | 0< s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (HU hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1=ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ=>(s-1)*Bx s+1:=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   have Ek:z≠1:=by intro h;simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne Ek,
     LFunctionTrivChar,LFunction_modOne_eq,
     ZI hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0< s.re} by norm_num) he hs
lemma Kn {s:ℂ} (hs:0< s.re) (Bj:s≠1):
   Bx s=riemannZeta s-1/(s-1):=by
 have h:=MK hs
 rw [LFunctionTrivChar₁,update_of_ne Bj,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1≠0:=sub_ne_zero.mpr Bj
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma MY {f:ℕ→ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀t,1< t→‖AH f c t‖≤ D) {s:ℂ} (hs:0< s.re):
   ‖BW f c s‖≤‖c‖+‖s‖*D/s.re:=by
 have h:=KN Aco hD (Fu f c) hb hs
 simp only [Real.one_rpow,AcH] at h
 calc
   _≤‖c‖+‖s*Co (AH f c) 1 s‖:=norm_add_le _ _
   _≤‖c‖+‖s‖*(D/s.re):=by rw [norm_mul];gcongr
   _=_:=by ring
lemma H4 {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)):
   (1/4:ℝ)≤ s.re∧‖s‖≤4:=by
 have hd:=mem_closedBall.mp hs
 have hr:=re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖≤ dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor<;> linarith
lemma Ny {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)):
   ‖Bx s‖≤17:=by
 obtain ⟨Dj,A3⟩:=H4 hs
 have hp:0< s.re:=by linarith
 have h:=MY zero_le_one (fun _ ht=>FF ht.le) hp
 change ‖Bx s‖≤_ at h
 norm_num at h
 have hq:‖s‖/s.re≤16:=(Acq hp).mpr (by linarith)
 linarith
lemma GW {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)):
   ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
 obtain ⟨Dj,A3⟩:=H4 hs
 have hp:0< s.re:=by linarith
 have hb:=MY (by positivity:(0:ℝ)≤ q+1)
   (fun t _=>E2 Ad t) hp
 rw [GN Ad hp] at hb
 simp only [norm_zero,AcK] at hb
 apply hb.trans
 apply (Acq hp).mpr
 nlinarith [Ab8 (α:=ℝ) q]
def Es (P:ℂ→ℂ) (s:ℂ):ℂ:=
 Bx s*P s+dslope P 1 s
lemma XV {P:ℂ→ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re}):
   DifferentiableOn ℂ (Es P) {s:ℂ | 0< s.re}:=by
 have hs:{s:ℂ | 0< s.re}∈𝓝 (1:ℂ):=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:=(Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ Bx {s:ℂ | 0< s.re}:=
   fun s hs=>(HU hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma MZ {P:ℂ→ℂ} {s:ℂ} (hs:0< s.re) (Bj:s≠1):
   Es P s=riemannZeta s*P s-P 1/(s-1):=by
 rw [Es,Kn hs Bj,dslope_of_ne P Bj,slope_def_field]
 ring
lemma XU {P:ℂ→ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re}) (_hB:0≤ B)
   (hb:∀s∈closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B):
   DiffContOnCl ℂ (Es P) (ball 2 (3/2:ℝ))∧
     ∀s∈closedBall (2:ℂ) (3/2:ℝ),‖Es P s‖≤21*B:=by
 have HA (s:ℂ) (hs:s∈closedBall 2 (7/4:ℝ)):0< s.re:=by
   have:=(H4 hs).1
   linarith
 have FW (s:ℂ) (hs:s∈closedBall 2 (3/2:ℝ)):‖deriv P s‖≤4*B:=by
   have AB:closedBall s (1/4:ℝ)⊆closedBall (2:ℂ) (7/4:ℝ):=by
     intro z hz
     have Ec:=dist_triangle z s (2:ℂ)
     have Abu:=mem_closedBall.mp hz
     have Gr:=mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have BR:DiffContOnCl ℂ P (ball s (1/4:ℝ)):=by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ)≠0)]
     exact hP.mono (fun z hz=>HA z (AB hz))
   have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ)<1/4)
     BR (fun z hz=>hb z (AB (Metric.sphere_subset_closedBall hz)))
   convert h using 1;ring
 have DB:(1:ℂ)∈closedBall (2:ℂ) (3/2:ℝ):=by norm_num [mem_closedBall,dist_eq_norm]
 have RC (s:ℂ) (hs:s∈closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖≤4*B:=by
   by_cases Bj:s=1
   · subst s
     simpa only [dslope_same] using FW 1 DB
   · rw [dslope_of_ne P Bj,slope_def_field,norm_div]
     have hd:=(convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz=>(hP z (HA z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (HA z (closedBall_subset_closedBall (by norm_num) hz)))) FW DB hs
     exact (Acq (norm_pos_iff.mpr (sub_ne_zero.mpr Bj))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ)≠0)]
   exact (XV hP).mono
     (fun z hz=>HA z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have Gr:=closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
   calc
     _≤‖Bx s*P s‖+‖dslope P 1 s‖:=norm_add_le _ _
     _≤17*B+4*B:=by rw [norm_mul];gcongr;exact Ny Gr;exact hb s Gr;exact RC s hs
     _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def BH (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
 ∀k:ℕ,f (p^k)=g (p^k)
lemma BH.refl (p:ℕ) (f:ArithmeticFunction ℂ):BH p f f:=fun _=>rfl
lemma BH.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:BH p f f') (hg:BH p g g'):BH p (f*g) (f'*g'):=by
 intro k
 simp only [mul_apply]
 apply Abz rfl
 intro x hx
 obtain ⟨i,hi,Vz⟩:=(Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,VA⟩:=(Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [Vz,VA,hf,hg]
lemma MT {p:ℕ} (hp:p.Prime) (k:ℕ):
   (BA:ArithmeticFunction ℂ) (p^k)=1:=by
 simp [hp.ne_zero]
lemma MS {p:ℕ} (hp:p.Prime) (k:ℕ):
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
 cases k with
 | zero=>simp
 | succ k=>
   have hn:p^(k+1)≠1:=by
     have h:1< p^(k+1):=one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma D4 {q p:ℕ} (χ:DCh q) (hp:p.Prime) (k:ℕ):
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
 simp [toArithmeticFunction,hp.ne_zero]
lemma HY {f g:ArithmeticFunction ℂ}
   (hf:∀n,0≤ f n) (hg:∀n,0≤ g n) (n:ℕ):0≤(f*g) n:=by
 rw [mul_apply]
 exact AbA (fun x _=>Aci (hf x.1) (hg x.2))
def Cf {q r:ℕ}
   (χ:DCh q) (ψ:DCh r):ArithmeticFunction ℂ:=
 BA*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma Kz {q r:ℕ}
   (χ:DCh q) (ψ:DCh r):
   (Cf χ ψ).IsMultiplicative:=by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma Ky {q r:ℕ}
   (χ:DCh q) (ψ:DCh r):
   Cf χ ψ=Cf ψ χ:=by
 unfold Cf
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma KB {q r p:ℕ}
   (χ:DCh q) (ψ:DCh r) (hp:p.Prime)
   (Ad:χ (p:ZMod q)=0):
   BH p (Cf χ ψ) ψ.zetaMul:=by
 have hf:BH p (toArithmeticFunction (χ ·)) 1:=by
   intro k
   rw [D4 χ hp,Ad,MS hp]
 have hh:BH p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
   intro k
   rw [pmul_apply,D4 χ hp,D4 ψ hp,
     Ad,←mul_pow,AcJ,MS hp]
 have h:=((BH.refl p (BA:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (BH.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [AcH,Cf,zetaMul] using h
lemma KA {q r p:ℕ}
   (χ:DCh q) (ψ:DCh r) (hp:p.Prime)
   (Ad:χ (p:ZMod q)=1):
   BH p (Cf χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:BH p (toArithmeticFunction (χ ·)) BA:=by
   intro k
   rw [D4 χ hp,Ad,one_pow,MT hp]
 have hh:BH p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):=by
   intro k
   rw [pmul_apply,D4 χ hp,Ad,one_pow,AcG]
 have h:=((BH.refl p (BA:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (BH.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(BA:ArithmeticFunction ℂ)*BA*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,Cf] using h
lemma N0 {q r p:ℕ}
   (χ:DCh q) (ψ:DCh r) (hp:p.Prime)
   (Ad:χ (p:ZMod q)=-1) (Bv:ψ (p:ZMod r)=-1):
   BH p (Cf χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:BH p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
   intro k
   rw [D4 ψ hp,D4 χ hp,Ad,Bv]
 have hh:BH p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     BA:=by
   intro k
   rw [pmul_apply,D4 χ hp,D4 ψ hp,
     Ad,Bv,←mul_pow,neg_mul_neg,AcG,one_pow,MT hp]
 have h:=((BH.refl p (BA:ArithmeticFunction ℂ)).mul hp
   (BH.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(BA:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*BA=χ.zetaMul*χ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,Cf] using h
lemma NX {q r:ℕ} {χ:DCh q}
   {ψ:DCh r} (Ad:χ^2=1) (Bv:ψ^2=1) (n:ℕ):
   0≤ Cf χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤ Cf χ ψ (p^k):=by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr Ad (p:ZMod q) with h0|h1|hm
   · rw [KB χ ψ hp h0 k]
     exact zetaMul_nonneg Bv _
   · rw [KA χ ψ hp h1 k]
     exact HY (zetaMul_nonneg Bv)
       (zetaMul_nonneg Bv) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr Bv (p:ZMod r) with h0|h1|Fh
     · rw [Ky χ ψ,KB ψ χ hp h0 k]
       exact zetaMul_nonneg Ad _
     · rw [Ky χ ψ,KA ψ χ hp h1 k]
       exact HY (zetaMul_nonneg Ad)
         (zetaMul_nonneg Ad) _
     · rw [N0 χ ψ hp hm Fh k]
       exact HY (zetaMul_nonneg Ad)
         (zetaMul_nonneg Ad) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(Kz χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     AbJ (fun p Ao=>hp p (Ab9 Ao) _)
end OAI.PrimeGaps
namespace OAI.PrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma XD {q:ℕ} {χ:DCh q} (Ad:χ^2=1)
   (a:ZMod q):(χ a).im=0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr Ad a with h|h|h<;> simp [h]
lemma XS {f:ℕ→ℂ} {c:ℂ} {D:ℝ}
   (hf:∀n,(f n).im=0) (hc:c.im=0) (hD:0≤ D)
   (hb:∀t,1< t→‖AH f c t‖≤ D) {x:ℝ} (hx:0< x):
   (BW f c x).im=0:=by
 have hi:=H6 Aco hD (Fu f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(Co (AH f c) 1 x).im=0:=by
   unfold Co
   change RCLike.im (∫ t in Ioi (1:ℝ),AH f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
     rw [show -((x:ℂ)+1)=(-(x+1):ℝ) by push_cast;rfl,
       ←Complex.ofReal_cpow (by exact (Aco.trans ht).le:0≤ t)]
     rfl
   change (AH f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,AcI,AcK]
   have hz:(AH f c t).im=0:=by simp [AH,mul_im,hc,hf]
   rw [hz,AcJ]
 simp [BW,mul_im,hc,he]
lemma EU {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) (A7:χ^2=1) {x:ℝ} (hx:0< x):(χ.LFunction x).im=0:=by
 rw [←GN Ad hx]
 apply XS _ (by simp) (by positivity:(0:ℝ)≤ q+1)
   (fun t _=>E2 Ad t) hx
 intro n
 simp only [B4]
 split_ifs<;> simp [XD A7]
lemma Eu {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1< s.re):
   LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:=by
 apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma GX {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1< s.re):
   LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:=by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma Kq {s:ℂ} (hs:1< s.re):
   LSeries (BA:ArithmeticFunction ℂ) s=riemannZeta s:=by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma Kp {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1< s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
 have hz:LSeriesSummable (BA:ArithmeticFunction ℂ) s:=by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (Eu χ hs),GX χ hs,Kq hs]
open scoped ComplexOrder in
lemma XB {q:ℕ} [NeZero q]
   {χ:DCh q} (A7:χ^2=1) {x:ℝ} (hx:1< x):
   0<(χ.LFunction x).re:=by
 have hp:=LSeries.positive (zetaMul_nonneg A7)
   (χ.isMultiplicative_zetaMul.map_one ▸ Aco)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)< x by exact_mod_cast hx))
 rw [Kp χ hx] at hp
 have hr:=(Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,AcJ,AcN] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma XC {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) (A7:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re):=
   Complex.continuous_re.comp ((differentiable_LFunction Ad).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:=by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds:
     Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (XB A7 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero Ad
 apply Complex.ext
 · simpa using he.symm
 · simpa using EU Ad A7 (x:=1) Aco
lemma XA {q:ℕ} [NeZero q]
   {χ:DCh q} (Ad:χ≠1) (A7:χ^2=1)
   {β:ℝ} (Br:0<β) (Do:β≤1)
   (hz:∀x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re):=
   Complex.continuous_re.comp ((differentiable_LFunction Ad).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,Vy⟩:=intermediate_value_Icc Do hc.continuousOn
   (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(XC Ad A7).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using Vy
 · simpa using EU Ad A7 (Br.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def BV {q r:ℕ} (χ:DCh q)
   (ψ:DCh r):DCh (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma Oh {q m:ℕ} (χ:DCh q) (Jr:q∣m)
   {n:ℕ} (hn:n.Coprime m):
   χ.changeLevel Jr (n:ZMod m)=χ (n:ZMod q):=by
 have h:=χ.changeLevel_eq_cast_of_dvd Jr (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast Jr] at h
 exact h
lemma Xx {q r n:ℕ} (χ:DCh q)
   (ψ:DCh r):BV χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 · simp only [BV,MulChar.mul_apply,Oh _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:=fun hr=>hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),AcI]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),AcJ]
lemma Xz {q r:ℕ} {χ:DCh q}
   {ψ:DCh r} (Ad:χ^2=1) (Bv:ψ^2=1):
   (BV χ ψ)^2=1:=by
 simp [BV,mul_pow,←map_pow,Ad,Bv]
lemma Xy {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DCh q} {ψ:DCh r}
   (Ad:χ.IsPrimitive) (Bv:ψ.IsPrimitive) (ER:ψ^2=1) (Hx:q≠r):
   BV χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [←map_pow,ER,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):=by rw [AcF,←pow_two,h2,AcH]
     _=_:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,AcG]
 have hc:=congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   Ad,Bv] at hc
 exact Hx hc
lemma MV {q r:ℕ} (χ:DCh q)
   (ψ:DCh r):
   toArithmeticFunction (BV χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,Xx]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma NA {P:ℂ→ℂ} {a:ℕ→ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0< s.re})
   (hB:0≤ B) (hb:∀s∈closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B)
   (hA:0≤ A) (hQ:2≤ Q) (Ld:12*A≤ Q) (Pp:21*B≤ A*Q^4)
   (Br:3/4≤β) (Do:β<1) (Fr:60*(1-β)≤ε)
   (ha:∀n,0≤ a n) (FQ:1≤ a 1) (QE:LSeries.abscissaOfAbsConv a≤1)
   (QF:∀s:ℂ,1< s.re→ LSeries a s=riemannZeta s*P s)
   (Mk:(riemannZeta β*P β).re≤0) (Jt:(P 1).im=0):
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
 let H:=Es P
 have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext<;> simp [Jt]
 obtain ⟨hf,Bh⟩:=XU hP hB hb
 have he:H=ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-((P 1).re:ℂ)/(s-1):=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have Bj:s≠1:=by intro h;simp [h] at hs
   rw [show H s=Es P s from rfl,MZ (by linarith) Bj,
     ←QF s hs,hR]
   simp only [ofReal_re]
 have QJ:LSeries.abscissaOfAbsConv a<(2:ℝ):=QE.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨EB,Lo⟩:=Yt ha FQ QJ he
 have hz:1<2-β:=by linarith
 have Fp:0<2-β:=by linarith
 have GB:2-β<(3/2:ℝ):=by linarith
 have hv:(∑' n:ℕ,Cn H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
   rw [(Yq hf.differentiableOn (by rwa [abs_of_pos Fp])).tsum_eq]
   have JO:0<β:=by linarith
   have JP:(β:ℂ)≠1:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   change (Es P β).re≤_
   rw [MZ JO JP,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have F1:(P 1).re/(β-1)=-(P 1).re/((2-β)-1):=by rw [show β-1=-((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [F1,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left Mk
 have hn (n:ℕ):|Cn H n|≤(A*Q^4)/(3/2)^n:=by
   apply (Yr (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs=>(Bh s (Metric.sphere_subset_closedBall hs)).trans Pp) n)
 have hr:=X0 (ε:=ε) hA hQ Ld hz (by linarith) (by linarith) hn
   (by simpa [Cn] using EB) Lo hv
 convert hr using 1
 congr 2
 ring
lemma ZO {β:ℝ} (Br:99/100≤β) (Do:β<1):
   (riemannZeta β).re<0:=by
 have JO:0<β:=by linarith
 have JP:(β:ℂ)≠1:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have DA:(β:ℂ)∈closedBall 2 (7/4:ℝ):=by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,AL,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:=(re_le_norm (Bx β)).trans (Ny DA)
 rw [Kn JO JP,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:=(div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma Kr {s:ℂ} (hs:1< s.re):
   LSeriesSummable (BA:ArithmeticFunction ℂ) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma NY {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DCh q) (ψ:DCh r) {s:ℂ} (hs:1< s.re):
   LSeriesSummable (Cf χ ψ) s:=by
 rw [Cf,←MV]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (Kr hs) (Eu χ hs))
     (Eu ψ hs)) (Eu (BV χ ψ) hs)
lemma NE {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DCh q) (ψ:DCh r) {s:ℂ} (hs:1< s.re):
   LSeries (Cf χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(BV χ ψ).LFunction s):=by
 have hz:=Kr hs
 have Ad:=Eu χ hs
 have Bv:=Eu ψ hs
 have hp:=Eu (BV χ ψ) hs
 rw [Cf,←MV,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz Ad) Bv) hp,
   LSeries_mul' (LSeriesSummable_mul hz Ad) Bv,
   LSeries_mul' hz Ad,Kq hs,
   GX χ hs,GX ψ hs,
   GX (BV χ ψ) hs]
 ring
lemma XE {q:ℕ} [NeZero q]
   {χ:DCh q} (Ad:χ≠1) (A7:χ^2=1)
   {β ε:ℝ} (Br:99/100≤β) (Do:β<1) (Fr:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤ q+1) (hz:∀x∈Set.Icc β 1,χ.LFunction x≠0):
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 have hQ:(2:ℝ)≤ q+1:=by linarith
 have AO:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:=by
   rw [mul_re,EU Ad A7 (by linarith),AcI,AcN]
   exact mul_nonpos_of_nonpos_of_nonneg (ZO Br Do).le
     (XA Ad A7 (by linarith) Do.le hz).le
 apply Acz _ (re_le_norm _)
 apply NA (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction Ad).differentiableOn (by positivity)
   (fun s hs=>GW Ad hs) (by norm_num) hQ
   (by norm_num;exact hq) (by nlinarith) (by linarith) Do Fr
   (zetaMul_nonneg A7)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
   (fun s hs=>Kp χ hs) hv
   (by simpa using EU Ad A7 (x:=1) Aco)
lemma NZ {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DCh q} {ψ:DCh r}
   (Ad:χ≠1) (Bv:ψ≠1) (hp:BV χ ψ≠1)
   {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)):
   ‖χ.LFunction s*ψ.LFunction s*(BV χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
 have Ei:(0:ℝ)≤ q:=Ab8 q
 have Ux:(0:ℝ)≤ r:=Ab8 r
 have Ao:=GW hp hs
 simp only [Acf] at Ao
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
     simp only [norm_mul]
     gcongr
     · exact GW Ad hs
     · exact GW Bv hs
   _≤_:=by nlinarith [Aci Ei Ux]
lemma N1 {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DCh q} {ψ:DCh r}
   (Ad:χ≠1) (A7:χ^2=1) (Bv:ψ≠1) (ER:ψ^2=1)
   (hp:BV ψ χ≠1) {β ε:ℝ}
   (Br:3/4≤β) (Do:β<1) (Fr:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤ q+1) (CU:(2:ℝ)≤ q+1)
   (hz:ψ.LFunction β=0):
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(BV ψ χ).LFunction 1‖:=by
 let P:=fun s=>ψ.LFunction s*χ.LFunction s*(BV ψ χ).LFunction s
 have hd:Differentiable ℂ P:=
   ((differentiable_LFunction Bv).mul
     (differentiable_LFunction Ad)).mul
     (differentiable_LFunction hp)
 have AO:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀s∈closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs=>NZ Bv Ad hp hs
 have Sw:(ψ.LFunction 1).im=0:=by simpa using EU Bv ER (x:=1) Aco
 have Sv:(χ.LFunction 1).im=0:=by simpa using EU Ad A7 (x:=1) Aco
 have Di:((BV ψ χ).LFunction 1).im=0:=by
   simpa using EU hp (Xz ER A7) (x:=1) Aco
 have Jt:(P 1).im=0:=by simp [P,mul_im,Sw,Sv,Di]
 have hR:=NA (P:=P) (a:=Cf ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) CU hq
   (by nlinarith [Ae AO (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   Br Do Fr (NX ER A7)
   (by simp only [(Kz ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>NY ψ χ hs))
   (fun s hs=>NE ψ χ hs) (by simp [P,hz]) Jt
 have:=hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma XG {ε:ℝ} (Au:0<ε) (AV:ε≤1):
   ∃c Q₀:ℝ,0< c∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive→χ≠1→χ^2=1→ Q₀≤(q:ℝ)+1→ c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 classical
 let β₀:ℝ:=1-ε/240
 have Ms:99/100≤β₀:=by dsimp [β₀];linarith
 have VQ:β₀<1:=by dsimp [β₀];linarith
 by_cases CJ:∃r:ℕ,∃ψ:DCh (r+1),
     ψ.IsPrimitive∧ψ≠1∧ψ^2=1∧∃β∈Set.Icc β₀ 1,ψ.LFunction β=0
 · obtain ⟨r,ψ,VW,Bv,ER,β,HF,Bd⟩:=CJ
   have Do:β<1:=lt_of_le_of_ne HF.2 (by
     intro he
     apply LFunction_apply_one_ne_zero Bv
     simpa [he] using Bd)
   have Br:99/100≤β:=Ms.trans HF.1
   have Fr:60*(1-β)≤ε/2:=by dsimp [β₀] at HF;linarith [HF.1]
   obtain ⟨K,hK,Hm⟩:=NB (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:=3*((r:ℝ)+3)
   let U:ℝ:=‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0< D:=by dsimp [D];positivity
   have hU:0< U:=by
     exact Acu (Acu (norm_pos_iff.mpr (LFunction_apply_one_ne_zero Bv)) hK)
       (AbW hD _)
   let c:ℝ:=(1-β)/(2*(2-β))/U
   have hc:0< c:=Acx (Acx (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ JT Ad A7 hq
   have CU:(2:ℝ)≤ q+1:=by have:=(Acs _ _).trans hq;have:(0:ℝ)≤ r:=Ab8 r;linarith
   have Hx:r+1≠q:=by
     have hr:=(Acs _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:BV ψ χ≠1:=
     Xy VW JT A7 Hx
   have hl:=N1 Ad A7 Bv ER hp
     (by linarith) Do Fr ((Act _ _).trans hq) CU Bd
   have hb:=Hm ((r+1)*q) (BV ψ χ) hp 1 (by simp;linarith)
   have CG:0<(q:ℝ)+1:=by positivity
   have he:2*(ε/4)=ε/2:=by ring
   rw [he] at hb
   have Aak:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast;nlinarith [Ab8 (α:=ℝ) q,Ab8 (α:=ℝ) r]
   have Ea:‖(BV ψ χ).LFunction 1‖≤ K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤ K*(D*((q:ℝ)+1))^(ε/2):=by
         apply Ae _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _=_:=by rw [mul_rpow hD.le CG.le];ring
   have Gx:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(BV ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
     calc
       _≤‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
       _=_:=by dsimp [U];ring
   have C7:=hl.trans Gx
   have P1:0<((q:ℝ)+1)^(ε/2):=AbW CG _
   have Cx:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by rw [←Ab5 CG];congr 1;ring
   have R5:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2))=
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
         rw [AcF c,Cx]
         dsimp [c]
         field_simp
       _≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [AcF,mul_left_comm,AcE] using C7
   exact (mul_le_mul_iff_left₀ P1).mp ((mul_le_mul_iff_right₀ hU).mp R5)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,Acx (by linarith) (by linarith),?_⟩
   intro q hq χ JT Ad A7 hqbig
   apply XE Ad A7 Ms VQ
     (by dsimp [β₀];linarith) hqbig
   intro x hx hz
   apply CJ
   cases q with
   | zero=>exact (NeZero.ne 0 rfl).elim
   | succ q=>exact ⟨q,χ,JT,Ad,A7,x,hx,hz⟩
lemma O8 {ι:Type*} (S:Finset ι) (f:ι→ℝ)
   (hf:∀i∈S,0< f i):∃c:ℝ,0< c∧∀i∈S,c≤ f i:=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,Aco,by simp⟩
 | @insert a S ha ih=>
   obtain ⟨c,hc,FT⟩:=ih (fun i hi=>hf i (GF hi))
   refine ⟨min c (f a),lt_min hc (hf a (Fv _ _)),?_⟩
   intro i hi
   rcases En.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (FT i hi)
lemma NC (N:ℕ):
   ∃c:ℝ,0< c∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     q≤ N→χ≠1→ c≤‖χ.LFunction 1‖:=by
 classical
 induction N with
 | zero=>exact ⟨1,Aco,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih=>
   obtain ⟨c,hc,FT⟩:=ih
   obtain ⟨d,hd,FV⟩:=O8
     ((Af:Finset (DCh (N+1))).filter (·≠1))
     (fun χ=>‖χ.LFunction 1‖) (fun χ Ad=>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (Abw.mp Ad).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq Ad
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (FV χ (by simp [Ad]))
   · exact (min_le_left _ _).trans (FT q χ hq Ad)
lemma XF {ε:ℝ} (Au:0<ε) (AV:ε≤1):
   ∃c:ℝ,0< c∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive→χ≠1→χ^2=1→ c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 obtain ⟨c,Q₀,hc,FT⟩:=XG Au AV
 obtain ⟨d,hd,FV⟩:=NC ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp Ad A7
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (Ak (min_le_left _ _) (AbX (by positivity) _)).trans
     (FT q χ hχp Ad A7 hq)
 · have Ut:q≤⌈Q₀⌉₊:=by
     have:=le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=Ab8 (α:=ℝ) q;linarith) (by linarith)
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (FV q χ Ut Ad))
end OAI.PrimeGaps
namespace OAI.PrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma WJ {f:ℕ→ℂ} {q:ℕ} {D:ℝ} (hq:0< q) (hD:0≤ D)
   (hp:∀n,f (q+n)=f n) (hz:∑n∈range q,f n=0)
   (hb:∀n,‖f n‖≤ D) (N:ℕ):‖∑n∈range N,f n‖≤ q*D:=by
 induction N using Nat.strong_induction_on with
 | h N ih=>
   by_cases hN:N< q
   · calc
       _≤∑n∈range N,‖f n‖:=norm_sum_le _ _
       _≤∑_n∈range N,D:=Aby (fun n _=>hb n)
       _=N*D:=by simp
       _≤ q*D:=Ak (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:=Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,AcK]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (AcA hq (not_lt.mp hN)) hq)
def Df {q:ℕ} (χ:DCh q):ℂ:=
 (∑n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma H0 {q:ℕ} [NeZero q] (χ:DCh q):
   ‖Df χ‖≤1:=by
 rw [Df,norm_div,Complex.norm_natCast]
 apply (AcQ (by exact_mod_cast NeZero.pos q:(0:ℝ)< q)).mpr
 calc
   _≤∑n∈range q,‖χ (n:ZMod q)‖:=norm_sum_le _ _
   _≤∑_n∈range q,(1:ℝ):=Aby (fun n _=>χ.norm_le_one _)
   _=q:=by simp
lemma Ok {q:ℕ} [NeZero q] {χ:DCh q} (Ad:χ≠1):
   Df χ=0:=by simp [Df,KI Ad]
lemma KO {q:ℕ} [NeZero q] (χ:DCh q)
   {t:ℝ} (ht:1≤ t):
   ‖AH (B4 (fun n=>χ (n:ZMod q))) (Df χ) t‖≤2*q+3:=by
 let c:=Df χ
 have hc:‖c‖≤1:=H0 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:=(norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑n∈range q,(χ (n:ZMod q)-c)=0:=by
   rw [AbK,AbH,card_range,nsmul_eq_mul]
   dsimp [c,Df]
   have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:=WJ (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n=>χ (n:ZMod q)-c) (by intro n;simp) hz hb (⌊t⌋₊+1)
 have he:∑n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)=
     χ (0:ZMod q)-c+ ∑n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (De ⌊t⌋₊)]
   simp
   ring
 have DX:0≤ t:=by linarith
 have DT:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,AL,
     abs_of_nonpos (sub_nonpos.mpr (Ach DX))]
   have:=lt_floor_add_one t
   linarith
 have Al:AH (B4 (fun n=>χ (n:ZMod q))) c t=
     (∑n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
   rw [he]
   simp only [AH,Ki,AbK,AbH,Nat.card_Icc,
     FD,nsmul_eq_mul]
   ring
 rw [Al]
 calc
   _≤‖∑n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
     (norm_add_le _ _).trans (Ack (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:=by
     gcongr
     · simpa using hb 0
     · rw [norm_mul];exact (Acj hc DT (Acn _) zero_le_one).trans_eq (by ring)
   _=_:=by ring
lemma ND {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1< s.re):
   χ.LFunction s=BW (B4 (fun n=>χ (n:ZMod q))) (Df χ) s+
     Df χ/(s-1):=by
 rw [J8 (Ep (fun n=>χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht=>KO χ ht.le) hs,
   sub_add_cancel,HW,←χ.LFunction_eq_LSeries hs]
lemma Ko {ε:ℝ} (Au:0<ε) (AV:ε≤1/2):
   ∃K:ℝ,0< K∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ≠1→
     ∀s:ℂ,1-ε/2≤ s.re→‖deriv χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=MX Au AV
 refine ⟨K,hK,?_⟩
 intro q _ χ Ad s hs
 have he:BW (B4 (fun n=>χ (n:ZMod q))) 0=ᶠ[𝓝 s] χ.LFunction:=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0< s.re))] with z hz
   exact GN Ad hz
 rw [←he.deriv_eq]
 have hb:=h _ 0 (q+1) (GM _) (Ep (fun n=>χ.norm_le_one _))
   (by simp) (by positivity) (fun t _=>E2 Ad t) s hs
 convert hb using 1
 congr 3
 ring
def C4 {q:ℕ} (χ:DCh q):ℂ→ℂ:=
 BW (B4 (fun n=>χ (n:ZMod q))) (Df χ)
lemma H3 {ε:ℝ} (Au:0<ε) (AV:ε≤1/2):
   ∃K:ℝ,1≤ K∧∀(q:ℕ) [NeZero q] (χ:DCh q) (t:ℝ),
     (∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
       ‖C4 χ s‖≤ K*((q+2)*(|t|+2))^(2*ε))∧
     (χ≠1→∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
       ‖deriv χ.LFunction s‖≤ K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain ⟨K₀,D9,BU⟩:=HK Au AV
 obtain ⟨K₁,Ig,AM⟩:=Ko Au AV
 let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have DD:0≤ K₀*8^(2*ε):=by positivity
 have Aa6:0≤ K₁*4^(2*ε):=by positivity
 have hK:1≤ K:=by dsimp [K];linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤ q:=Ab8 q
 have ht:0≤|t|:=Acm t
 have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
 have he:0≤2*ε:=by positivity
 constructor
 · intro s hs hn
   have hb:=BU _ (Df χ) (2*q+3) (GM _)
     (Ep (fun n=>χ.norm_le_one _)) (H0 χ)
     (by positivity) (fun t ht=>KO χ ht) s (by linarith)
   change ‖C4 χ s‖≤_ at hb
   have Ea:(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [Aci (show (0:ℝ)≤2*q+4 by positivity) (AcB.mpr hn)]
   calc
     _≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
     _≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       Ae (rpow_le_rpow (by positivity) Ea he) D9.le
     _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp];ring
     _≤_:=by gcongr;dsimp [K];linarith
 · intro Ad s hs hn
   have hb:=AM q χ Ad s (by linarith)
   have Ea:(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [Aci (show (0:ℝ)≤ q+2 by positivity) (AcB.mpr hn)]
   calc
     _≤ K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
     _≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       Ae (rpow_le_rpow (by positivity) Ea he) Ig.le
     _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp];ring
     _≤_:=by gcongr;dsimp [K];linarith
lemma JW {f:ℂ→ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re)
   (VL:‖z‖+2≤4*(|t|+2)) (Vv:‖w‖+2≤4*(|t|+2)):
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:={s:ℂ | 1≤ s.re}∩closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:=(convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _=>hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right];linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right];linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2;simp only [mem_closedBall,dist_zero_right] at this;linarith)
end
lemma Nm {a D E:ℝ} (ha:0≤ a) (hD:1≤ D) (hE:1≤ E)
   (h:∀δ:ℝ,0<δ→δ≤1→1≤(2*D/δ)^3*(a+D*δ)^4*E):
   1/(256*D^6*E)≤ a:=by
 have K7:0< D:=by linarith
 have ZZ:0< E:=by linarith
 let δ:=1/(256*D^7*E)
 have Aw:0<δ:=by dsimp [δ];positivity
 have BL:δ≤1:=by
   have hp:(1:ℝ)≤ D^7:=one_le_pow₀ hD
   have Ao:(1:ℝ)≤ D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (AcQ (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ];field_simp
 rw [he]
 by_contra! Lo
 have hb:a+D*δ≤2*D*δ:=by linarith
 have hh:=h δ Aw BL
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ];field_simp;norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma CZ {δ t u:ℝ} (Aw:0≤δ) (BL:δ≤1) (hu:|u|≤2*|t|):
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
 have h:=Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,AcI,AcJ,AcO,AcL,add_im,
   Complex.one_im,mul_im,AcG,AcK] at h
 rw [Acl (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [Acm t]
lemma FA {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1< s.re):
   ‖χ.LFunction s‖≤‖C4 χ s‖+1/‖s-1‖:=by
 rw [ND χ hs]
 apply (norm_add_le _ _).trans
 dsimp [C4]
 apply Ack le_rfl
 rw [norm_div]
 exact B0 (H0 χ) (Acn _)
lemma Ol {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) {s:ℂ} (hs:0< s.re):C4 χ s=χ.LFunction s:=by
 rw [C4,Ok Ad,GN Ad hs]
lemma Wx {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) {t c K P:ℝ} (hc:0< c) (_hc1:c≤1) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ψ:DCh q,∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
     ‖C4 ψ s‖≤ K*P)
   (hd:∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→‖deriv χ.LFunction s‖≤ K*P)
   (Jx:χ^2=1→ c/P≤‖χ.LFunction 1‖):
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
 have CS:0< K:=by linarith
 have E4:0< P:=by linarith
 have AaD:0< K+K/c:=by positivity
 have G7:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have AU:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using CZ (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [Acm t])
 have Ef:‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num;linarith [Acm t]
 by_cases Cj:χ^2=1∧|t|≤ c/(2*K*P^2)
 · have BR:=JW (differentiable_LFunction Ad) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) Ef AU
   have A3:‖(1:ℂ)-(1+I*t)‖=|t|:=by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,AcG,
       norm_real,AL]
   rw [A3] at BR
   have Ly:‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤ c/(2*P):=by
     calc
       _≤ K*P*|t|:=BR
       _≤ K*P*(c/(2*K*P^2)):=Ae Cj.2 (by positivity)
       _=_:=by field_simp
   have Fo:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
     have BE:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at BE
     have he:c/P=2*(c/(2*P)):=by ring
     have UT:=Jx Cj.1
     rw [he] at UT
     linarith
   have Ij:P≤ P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _≤(c/2)/P^8:=B0 (min_le_left _ _) (by positivity)
     _≤(c/2)/P:=CQ (by positivity) E4 Ij
     _=c/(2*P):=by ring
     _≤_:=Fo
 · have PL:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:=by
     apply Nm (Acn _) G7
       (one_le_mul_of_one_le_of_one_le (by linarith [Acx CS hc]) (one_le_pow₀ hP))
     intro δ Aw BL
     have Abf:((1:ℂ)+δ+I*t).re=1+δ:=by simp
     have Hz:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
     have EJ:=CZ Aw.le BL (t:=t) (u:=t) (by linarith [Acm t])
     have L2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast;ring] using
         CZ Aw.le BL (t:=t) (u:=2*t) (by rw [abs_mul];norm_num)
     have A0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:=by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using CZ Aw.le BL (t:=t) (u:=0) (by simp)
       have Dk:=hr (1:DCh q) (1+δ) (by simp;linarith) hn
       have hp:=FA (1:DCh q)
         (s:=1+δ) (by simp;linarith)
       have Bi:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,AL,abs_of_pos Aw]
       rw [Bi] at hp
       change ‖E0 (1:DCh q) (1+δ)‖≤_
       apply (hp.trans (Ack Dk le_rfl)).trans
       apply (Acv Aw).mpr
       have hd:(K*P)*δ≤ K*P:=mul_le_of_le_one_right (by positivity) BL
       field_simp
       nlinarith
     have Aab:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
       have hl:=JW (differentiable_LFunction Ad) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp;linarith) (by simp) EJ AU
       have Bi:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,AL,abs_of_pos Aw]
       rw [Bi] at hl
       have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have PF:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
       by_cases A7:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:=AcP (fun ht=>Cj ⟨A7,ht⟩)
         have DX:0< |t|:=(by positivity:0< c/(2*K*P^2)).trans ht
         have hp:=FA (χ^2) (s:=1+δ+2*I*t) (by rw [Hz];linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
           have h:=abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have C6:1/‖(1:ℂ)+δ+2*I*t-1‖≤ K*P^2/c:=by
           apply (CQ zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (Acq (by positivity:0<2*|t|)).mpr
           have EN:=(div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (Acv hc).mpr
           nlinarith
         have Dk:=hr (χ^2) (1+δ+2*I*t) (by rw [Hz];linarith) L2
         have Ii:P≤ P^2:=by nlinarith
         have h:=hp.trans (Ack Dk C6)
         apply h.trans
         calc
           K*P+K*P^2/c≤ K*P^2+K*P^2/c:=Ack (Ae Ii CS.le) le_rfl
           _=_:=by ring
       · have Dk:=hr (χ^2) (1+δ+2*I*t) (by rw [Hz];linarith) L2
         rw [Ol A7 (by rw [Hz];linarith)] at Dk
         have Ii:P≤ P^2:=by nlinarith
         exact Dk.trans (by nlinarith [Ae Ii CS.le,Acx CS hc])
     have Bu:=χ.norm_LFunction_product_ge_one Aw t
     simp only [norm_mul,norm_pow] at Bu
     exact Bu.trans (by gcongr)
   calc
     _≤(1/(256*K^6*(K+K/c)))/P^8:=B0 (min_le_right _ _) (by positivity)
     _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
     _≤_:=PL
lemma Ww {ε:ℝ} (Au:0<ε) (AV:ε≤1):
   ∃c:ℝ,0< c∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive→χ≠1→∀t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
 obtain ⟨K,hK,Hm⟩:=H3 (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,IC,UU⟩:=XF (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:=min c₀ 1
 have hc:0< c:=lt_min IC Aco
 have Q4:c≤1:=min_le_right _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have CS:0< K:=by linarith
 have hd:0< d:=by dsimp [d];positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp Ad t
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/8)
 have hX:1≤ X:=by dsimp [X];nlinarith [Ab8 (α:=ℝ) q,Acm t]
 have BD:0< X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have Jx:χ^2=1→ c/P≤‖χ.LFunction 1‖:=by
   intro A7
   have hq:(q:ℝ)+1≤ X:=by dsimp [X];nlinarith [Ab8 (α:=ℝ) q,Acm t]
   calc
     c/P=c*X^(-(ε/8)):=by rw [Ab4 BD.le];rfl
     _≤ c₀*((q:ℝ)+1)^(-(ε/8)):=by
       apply Acj (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
         (AbX BD.le _) IC.le
     _≤_:=UU q χ hχp Ad A7
 have hh:=Wx Ad hc Q4 hK hP
   (fun ψ s hs hn=>by simpa only [he] using (Hm q ψ t).1 s hs hn)
   (fun s hs hn=>by simpa only [he] using (Hm q χ t).2 Ad s hs hn) Jx
 have Ij:P^8=X^ε:=by
   dsimp [P]
   rw [←AbZ BD.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [Ij] at hh
 change d*X^(-ε)≤_
 simpa only [Ab4 BD.le,Acr] using hh
lemma KH {q:ℕ} [NeZero q] (χ:DCh q)
   {t K P δ:ℝ} (hK:1≤ K) (hP:1≤ P) (Aw:0<δ) (BL:δ≤1)
   (hr:∀ψ:DCh q,∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
     ‖C4 ψ s‖≤ K*P):
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
 have G7:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have PB:0< K*P:=by linarith
 have hb (ψ:DCh q) (u:ℝ) (hu:|u|≤2*|t|):
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
   have hp:=FA ψ (s:=1+δ+I*u) (by simp;linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have Dk:=hr ψ (1+δ+I*u) (by simp;linarith) (CZ Aw.le BL hu)
   have C6:=CQ zero_le_one Aw hn
   apply (hp.trans (Ack Dk C6)).trans
   apply (Acv Aw).mpr
   have hd:=mul_le_of_le_one_right PB.le BL
   have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:=by simpa using hb (1:DCh q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast;ring] using hb (χ^2) (2*t) (by rw [abs_mul];norm_num)
 have hh:=χ.norm_LFunction_product_ge_one Aw t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1<;> ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (Acq (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw [he] at hv
 simpa only [AcG] using (Acv Aw).mp hv
lemma WA {q:ℕ} [NeZero q] {χ:DCh q}
   (Ad:χ≠1) {t c K P δ:ℝ} (hc:0< c) (hK:1≤ K) (hP:1≤ P)
   (Aw:0≤δ) (BL:δ≤1)
   (hr:∀ψ:DCh q,∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
     ‖C4 ψ s‖≤ K*P)
   (hd:∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→‖deriv χ.LFunction s‖≤ K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖):
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
 have CS:0< K:=by linarith
 have E4:0< P:=by linarith
 by_cases EI:δ≤ c/(2*K*P^2)
 · have AU:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using CZ (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [Acm t])
   have EJ:=CZ Aw BL (t:=t) (u:=t) (by linarith [Acm t])
   have FX:=JW (differentiable_LFunction Ad) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) AU EJ
   have A3:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,AL,Acl Aw]
   rw [A3] at FX
   have FV:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤ c/(2*P):=by
     apply FX.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=Ae EI (by positivity)
       _=_:=by field_simp
   have BE:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at BE
   have JK:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply Acz ?_ JK
   rw [div_div]
   apply CQ hc.le (by positivity)
   have EA:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have PA:1≤ K^2:=one_le_pow₀ hK
   nlinarith [Ae EA (show (0:ℝ)≤4*K^2 by positivity)]
 · have JQ:0<δ:=(by positivity:0< c/(2*K*P^2)).trans (AcP EI)
   apply Acz ?_ (KH χ hK hP JQ BL hr)
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
     _≤δ/(2*K*P):=B0 (le_of_not_ge EI) (by positivity)
lemma Wz {ε:ℝ} (Au:0<ε) (AV:ε≤1):
   ∃c:ℝ,0< c∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive→χ≠1→∀σ t:ℝ,1≤σ→σ≤2→
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=H3 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=Ww (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have CS:0< K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp Ad σ t Ap A8
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X];nlinarith [Ab8 (α:=ℝ) q,Acm t]
 have BD:0< X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have F6:c/P≤‖χ.LFunction (1+I*t)‖:=by
   have hh:=hl q χ hχp Ad t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Ab4 BD.le,Acr] using hh
 have hb:=WA Ad hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn=>by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn=>by simpa only [he] using (hg q χ t).2 Ad s hs hn) F6
 have EA:P^3=X^ε:=by dsimp [P];rw [←AbZ BD.le];congr 1;norm_num
 rw [EA] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast;ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Ab4 BD.le,Acr] using hb
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Complex Filter Topology
lemma Nx {ε:ℝ} (Au:0< ε) (AV:ε≤1/2):
   ∃K:ℝ,1≤ K∧∀s:ℂ,1-ε/2≤ s.re→
     ‖Bx s‖≤ K*(‖s‖+2)^(2*ε)∧
     ‖deriv Bx s‖≤ K*(‖s‖+2)^(2*ε):=by
 obtain ⟨K₀,D9,BU⟩:=HK Au AV
 obtain ⟨K₁,Ig,AM⟩:=MX Au AV
 let K:=1+(K₀+K₁)*2^(2*ε)
 have hK:1≤ K:=by dsimp [K];linarith [show 0<(K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have C5:=BU _ 1 1 (GM _) (Ep (by simp))
   (by simp) zero_le_one (fun t ht=>FF ht) s (by linarith)
 have BJ:=AM _ 1 1 (GM _) (Ep (by simp))
   (by simp) zero_le_one (fun t ht=>FF ht) s hs
 change ‖Bx s‖≤_ at C5
 change ‖deriv Bx s‖≤_ at BJ
 norm_num only [one_add_one_eq_two] at C5 BJ
 rw [mul_rpow (by norm_num) (by positivity)] at C5 BJ
 constructor
 · apply C5.trans
   have hc:K₀*2^(2*ε)≤ K:=by dsimp [K];nlinarith [AbW (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=Ak hc (by positivity)
 · apply BJ.trans
   have hc:K₁*2^(2*ε)≤ K:=by dsimp [K];nlinarith [AbW (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=Ak hc (by positivity)
lemma ZJ {s:ℂ} (hs:0< s.re) (Bj:s≠1):
   deriv riemannZeta s=deriv Bx s-1/(s-1)^2:=by
 have he:riemannZeta=ᶠ[𝓝 s] fun z=>Bx z+1/(z-1):=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds Bj] with z hz Ek
   rw [Kn hz Ek,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:=(hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr Bj)
 have hh:=(HU hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,AcJ,AcG,zero_sub,neg_div,sub_eq_add_neg,AcK] using hh.deriv
lemma L3 {f:ℂ→ℂ} {t D:ℝ}
   (hf:∀s:ℂ,1≤ s.re→ s.im=t→ DifferentiableAt ℂ f s)
   (hb:∀s:ℂ,1≤ s.re→ s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re) (VN:z.im=t) (Vw:w.im=t)
   (VL:‖z‖+2≤4*(|t|+2)) (Vv:‖w‖+2≤4*(|t|+2)):
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:=({s:ℂ | 1≤ s.re}∩{s:ℂ | s.im=t})∩closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:=((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,Vw⟩,by simp [mem_closedBall,dist_zero_right];linarith⟩
   ⟨⟨hz,VN⟩,by simp [mem_closedBall,dist_zero_right];linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2;simp only [mem_closedBall,dist_zero_right] at this;linarith)
lemma Nz {ε:ℝ} (Au:0< ε) (AV:ε≤1/2):
   ∃K:ℝ,1≤ K∧∀t:ℝ,1≤|t|→
     (∀ψ:DCh 1,∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
       ‖C4 ψ s‖≤ K*(|t|+2)^(2*ε))∧
     (∀s:ℂ,1≤ s.re→ s.im=t→‖s‖+2≤4*(|t|+2)→
       ‖deriv riemannZeta s‖≤ K*(|t|+2)^(2*ε)):=by
 obtain ⟨K₀,D9,BU⟩:=H3 Au AV
 obtain ⟨K₁,Ig,AM⟩:=Nx Au AV
 let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have Z3:0< K₀:=by linarith
 have Z4:0< K₁:=by linarith
 have hK:1≤ K:=by dsimp [K];linarith [show 0< K₀*3^(2*ε) by positivity,show 0< K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1≤(|t|+2)^(2*ε):=one_le_rpow (by linarith [Acm t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:=(BU 1 ψ t).1 s hs hn
   norm_num only [Acg,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε)≤ K:=by dsimp [K];linarith [show 0< K₁*4^(2*ε) by positivity]
   convert Ak hc (by positivity:0≤(|t|+2)^(2*ε)) using 1
   ring
 · intro s hs Cz hn
   have Bj:s≠1:=by intro h;simp [h] at Cz;rw [←Cz] at ht;norm_num at ht
   have hd:=(AM s (by linarith)).2
   have Bi:1≤‖s-1‖:=by
     have h:=abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,AcN,Cz] at h
     exact ht.trans h
   have C6:‖(1:ℂ)/(s-1)^2‖≤1:=by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ Bi) (by positivity)
   rw [ZJ (by linarith) Bj]
   apply (norm_sub_le _ _).trans
   have A3:=rpow_le_rpow (by positivity:0≤‖s‖+2) hn (by positivity:0≤2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at A3
   have hc:K₁*4^(2*ε)+1≤ K:=by dsimp [K];linarith [show 0< K₀*3^(2*ε) by positivity]
   calc
     _≤ K₁*(‖s‖+2)^(2*ε)+1:=Ack hd C6
     _≤(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
     _=(K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
     _≤_:=Ak hc (by positivity)
lemma ZL {t K P:ℝ} (ht:1≤|t|) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ψ:DCh 1,∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
     ‖C4 ψ s‖≤ K*P)
   (hd:∀s:ℂ,1≤ s.re→ s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv riemannZeta s‖≤ K*P):
   (1/(512*K^7))/P^7≤‖riemannZeta (1+I*t)‖:=by
 have CS:0< K:=by linarith
 have E4:0< P:=by linarith
 have G7:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P))≤‖riemannZeta (1+I*t)‖:=by
   apply Nm (Acn _) G7 (by linarith)
   intro δ Aw BL
   have AU:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using CZ (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [Acm t])
   have EJ:=CZ Aw.le BL (t:=t) (u:=t) (by linarith [Acm t])
   have A0:‖LFunctionTrivChar 1 (1+δ)‖≤2*(K*P)/δ:=by
     have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using CZ Aw.le BL (t:=t) (u:=0) (by simp)
     have Dk:=hr 1 (1+δ) (by simp;linarith) hn
     have hp:=FA (1:DCh 1)
       (s:=1+δ) (by simp;linarith)
     have Bi:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,AL,abs_of_pos Aw]
     rw [Bi] at hp
     change ‖E0 (1:DCh 1) (1+δ)‖≤_
     apply (hp.trans (Ack Dk le_rfl)).trans
     apply (Acv Aw).mpr
     have hd:=mul_le_of_le_one_right (by positivity:0≤ K*P) BL
     field_simp
     nlinarith
   have AA:‖riemannZeta (1+δ+I*t)‖≤‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
     have hf (s:ℂ) (_hs:1≤ s.re) (Cz:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at Cz
       rw [←Cz] at ht
       norm_num at ht
     have hl:=L3 hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp;linarith) (by simp) (by simp) (by simp) EJ AU
     have Bi:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,AL,abs_of_pos Aw]
     rw [Bi] at hl
     have hh:=norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have PF:‖riemannZeta (1+δ+2*I*t)‖≤2*K*P:=by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast;ring] using
         CZ Aw.le BL (t:=t) (u:=2*t) (by rw [abs_mul];norm_num)
     have hp:=FA (1:DCh 1)
       (s:=1+δ+2*I*t) (by simp;linarith)
     rw [LFunction_modOne_eq] at hp
     have Dk:=hr 1 (1+δ+2*I*t) (by simp;linarith) hn
     have Bi:1≤‖(1:ℂ)+δ+2*I*t-1‖:=by
       have hb:=abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have C6:1/‖(1:ℂ)+δ+2*I*t-1‖≤1:=div_le_one_of_le₀ Bi (Acn _)
     linarith
   have Bu:=(1:DCh 1).norm_LFunction_product_ge_one Aw t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at Bu
   have Z5:‖riemannZeta (1+δ)‖≤2*(K*P)/δ:=by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using A0
   exact Bu.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma ZK {ε:ℝ} (Au:0< ε) (AV:ε≤1):
   ∃c:ℝ,0< c∧∀t:ℝ,1≤|t|→
     c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=Nz (by linarith:0< ε/14) (by linarith:ε/14≤1/2)
 have CS:0< K:=by linarith
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:=(|t|+2)^(ε/7)
 have hP:1≤ P:=one_le_rpow (by linarith [Acm t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=ZL ht hK hP
   (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs Cz hn=>by simpa only [he] using (hg t ht).2 s hs Cz hn)
 have PU:P^7=(|t|+2)^ε:=by
   dsimp [P]
   rw [←AbZ (by positivity:0≤|t|+2)]
   congr 1
   norm_num
 rw [PU] at hh
 simpa only [Ab4 (by positivity:0≤|t|+2),Acr] using hh
lemma ZN {t c K P δ:ℝ} (ht:1≤|t|) (hc:0< c) (hK:1≤ K) (hP:1≤ P)
   (Aw:0≤δ) (BL:δ≤1)
   (hr:∀ψ:DCh 1,∀s:ℂ,1≤ s.re→‖s‖+2≤4*(|t|+2)→
     ‖C4 ψ s‖≤ K*P)
   (hd:∀s:ℂ,1≤ s.re→ s.im=t→‖s‖+2≤4*(|t|+2)→‖deriv riemannZeta s‖≤ K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖):
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:=by
 have CS:0< K:=by linarith
 have E4:0< P:=by linarith
 by_cases EI:δ≤ c/(2*K*P^2)
 · have AU:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using CZ (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [Acm t])
   have EJ:=CZ Aw BL (t:=t) (u:=t) (by linarith [Acm t])
   have hf (s:ℂ) (_hs:1≤ s.re) (Cz:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at Cz
     rw [←Cz] at ht
     norm_num at ht
   have FX:=L3 hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp;linarith) (by simp) (by simp) AU EJ
   have A3:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,AL,Acl Aw]
   rw [A3] at FX
   have FV:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤ c/(2*P):=by
     apply FX.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=Ae EI (by positivity)
       _=_:=by field_simp
   have BE:=norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at BE
   have JK:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply Acz ?_ JK
   rw [div_div]
   apply CQ hc.le (by positivity)
   have EA:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have PA:1≤ K^2:=one_le_pow₀ hK
   nlinarith [Ae EA (show (0:ℝ)≤4*K^2 by positivity)]
 · have JQ:0<δ:=(by positivity:0< c/(2*K*P^2)).trans (AcP EI)
   have La:=KH (1:DCh 1) hK hP JQ BL hr
   rw [LFunction_modOne_eq] at La
   apply Acz ?_ La
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp;norm_num
     _≤δ/(2*K*P):=B0 (le_of_not_ge EI) (by positivity)
lemma ZM {ε:ℝ} (Au:0<ε) (AV:ε≤1):
   ∃c:ℝ,0< c∧∀σ t:ℝ,1≤σ→σ≤2→1≤|t|→
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=Nz (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=ZK (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have CS:0< K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t Ap A8 ht
 let X:ℝ:=(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X];linarith [Acm t]
 have BD:0< X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have F6:c/P≤‖riemannZeta (1+I*t)‖:=by
   have hh:=hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [Ab4 BD.le,Acr] using hh
 have hb:=ZN ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs Cz hn=>by simpa only [he] using (hg t ht).2 s hs Cz hn) F6
 have EA:P^3=X^ε:=by dsimp [P];rw [←AbZ BD.le];congr 1;norm_num
 rw [EA] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast;ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [Ab4 BD.le,Acr] using hb
lemma Xo {s:ℂ} (hs:0< s.re):
   deriv (AQ (1:DCh 1)) s=Bx s+(s-1)*deriv Bx s:=by
 have he:AQ (1:DCh 1)=ᶠ[𝓝 s] (fun z=>(z-1)*Bx z+1):=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [AQ,ite_true] using MK hz
 have hh:=(((hasDerivAt_id s).sub_const 1).mul (HU hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,AcG,Pi.mul_apply] using hh.deriv
lemma Xq {ε:ℝ} (Au:0< ε) (AV:ε≤1):
   ∃K:ℝ,0< K∧∀s:ℂ,1-ε/4≤ s.re→
     ‖deriv (AQ (1:DCh 1)) s‖≤ K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain ⟨K,hK,hb⟩:=Nx (by linarith:0< ε/2) (by linarith:ε/2≤1/2)
 have CS:0< K:=by linarith
 refine ⟨K,CS,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:=hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [Xo (by linarith)]
 have hn:‖s-1‖≤‖s‖+1:=by simpa using norm_sub_le s 1
 calc
   _≤‖Bx s‖+‖s-1‖*‖deriv Bx s‖:=by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
   _=_:=by ring
lemma Xs {ε:ℝ} (Au:0< ε) (AV:ε≤1):
   ∃c:ℝ,0< c∧∀σ t:ℝ,1≤σ→σ≤2→
     c*(|t|+2)/((|t|+2)^ε)≤‖AQ (1:DCh 1) (σ+I*t)‖:=by
 obtain ⟨c₀,IC,hl⟩:=ZM Au AV
 let F:=AQ (1:DCh 1)
 let S:Set ℂ:=(fun p:ℝ×ℝ=>(p.1:ℂ)+I*p.2) '' (Set.Icc 1 2×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have DA (z:ℂ):z∈S↔1≤ z.re∧z.re≤2∧|z.im|≤1:=by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [abs_le,and_assoc] using And.intro hu hv
   · rintro ⟨AM,Ca,JU⟩
     refine ⟨(z.re,z.im),⟨⟨AM,Ca⟩,abs_le.mp JU⟩,?_⟩
     simpa only [AcE] using Complex.re_add_im z
 have hc:ContinuousOn (fun z=>(F z)⁻¹) S:=by
   intro z hz
   exact (((J3 1).continuous.continuousAt).inv₀
     (J4 1 ((DA z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0< D:=AcA Aco (Acs _ _)
 let c:=min (c₀/3) (1/(3*D))
 have hc:0< c:=by dsimp [c];positivity
 refine ⟨c,hc,?_⟩
 intro σ t Ap A8
 let z:ℂ:=(σ:ℂ)+I*t
 have hz:1≤ z.re:=by simpa [z] using Ap
 have hT:1≤|t|+2:=by linarith [Acm t]
 have hP:1≤(|t|+2)^ε:=one_le_rpow hT Au.le
 by_cases ht:1≤|t|
 · have Ek:z≠1:=by intro hh;have hi:=congrArg Complex.im hh;simp [z] at hi;simp [hi] at ht;norm_num at ht
   have he:F z=(z-1)*riemannZeta z:=by
     simp only [F,AQ,ite_true,LFunctionTrivChar₁,update_of_ne Ek,
       LFunctionTrivChar,LFunction_modOne_eq]
   have A3:(|t|+2)/3≤‖z-1‖:=by
     have hi:=abs_im_le_norm (z-1)
     simp [z] at hi
     linarith
   have C7:=hl σ t Ap A8 ht
   rw [Ab4 (by positivity:0≤|t|+2),←Acr] at C7
   change c*(|t|+2)/( |t|+2)^ε≤‖F z‖
   rw [he,norm_mul]
   calc
     _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=B0
       (Ak (min_le_left _ _) (by positivity)) (by positivity)
     _=((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
     _≤_:=Acj A3 C7 (by positivity) (Acn _)
 · have HB:|t|≤1:=le_of_not_ge ht
   have VI:z∈S:=(DA z).mpr ⟨hz,by simpa [z] using A8,by simpa [z] using HB⟩
   have hb:=(hM z VI).trans (Act M 1)
   have hn:0< ‖F z‖:=norm_pos_iff.mpr (J4 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have C7:1/D≤‖F z‖:=by
     apply (Acq hD).mpr
     have hh:=(Acq hn).mp hb
     nlinarith
   change c*(|t|+2)/(|t|+2)^ε≤‖F z‖
   apply Acz ?_ C7
   calc
     _≤ c*(|t|+2):=div_le_self (by positivity) hP
     _≤(1/(3*D))*3:=Acj (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _=1/D:=by ring
def Bl (f:ℂ→ℂ) (s:ℂ):ℂ:=(-deriv f s/f s)/(s*(s+1))
lemma MD {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
   (hw:w∈closedBall z r):
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
 have hd:‖w-z‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have Dj:=re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at Dj
 have JM:3/4≤ w.re:=by linarith
 have EQ:w≠0:=by intro h;simp [h] at JM;norm_num at JM
 have Gy:w+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have Jd:3/4≤‖w‖:=JM.trans (re_le_norm w)
 have AaZ:3/4≤‖w+1‖:=by
   have h:=re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith
 have ha:|z.im|≤‖w‖+r:=by
   have ht:=norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith [abs_im_le_norm z]
 have hb:|z.im|≤‖w+1‖+r:=by
   have ht:=norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:=abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,AcL] at hi
   linarith
 have Iu:|z.im|+2≤4*‖w‖:=by linarith
 have Ea:|z.im|+2≤4*‖w+1‖:=by linarith
 refine ⟨EQ,Gy,?_⟩
 have hp:=Acj Iu Ea (by positivity:0≤|z.im|+2) (by positivity:0≤4*‖w‖)
 nlinarith
lemma Wd {f:ℂ→ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0< r) (DF:r≤1/4) (hm:0< m) (hM:0≤ M) (hz:1≤ z.re)
   (hf:∀w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀w∈closedBall z r,‖deriv f w‖≤ M)
   (hl:m≤‖f z‖) (G8:M*r≤ m/2):
   (∀w∈closedBall z r,f w≠0)∧
     DiffContOnCl ℂ (Bl f) (ball z r)∧
     ∀w∈closedBall z r,‖Bl f w‖≤(32*M/m)/(|z.im|+2)^2:=by
 have DA:z∈closedBall z r:=Metric.mem_closedBall_self hr.le
 have Bt (w:ℂ) (hw:w∈closedBall z r):m/2≤‖f w‖:=by
   have hd:=Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw=>(hf w hw).differentiableAt) hb (convex_closedBall z r) hw DA
   have Ec:‖z-w‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have Eb:=hd.trans (Ae Ec hM)
   have ht:=norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have AG (w:ℂ) (hw:w∈closedBall z r):f w≠0:=by exact norm_pos_iff.mp ((by positivity:0< m/2).trans_le (Bt w hw))
 refine ⟨AG,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨EQ,Gy,_⟩:=MD hz DF hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (AG w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero EQ Gy)).differentiableWithinAt
 · intro w hw
   obtain ⟨EQ,Gy,Bi⟩:=MD hz DF hw
   have A3:0< ‖w‖*‖w+1‖:=Acu (norm_pos_iff.mpr EQ) (norm_pos_iff.mpr Gy)
   have C5:‖deriv f w‖/‖f w‖≤2*M/m:=by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0< m/2) (Bt w hw)).trans_eq
     ring
   have BJ:1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
     apply (div_le_div_iff₀ A3 (by positivity)).mpr
     nlinarith
   simp only [Bl,norm_div,norm_neg,norm_mul]
   calc
     _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
     _≤(2*M/m)*(16/(|z.im|+2)^2):=Acj C5 BJ (by positivity) (by positivity)
     _=_:=by ring
lemma Wc {f:ℂ→ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0< r) (DF:r≤1/4) (hm:0< m) (hM:0≤ M) (hz:1≤ z.re)
   (hf:∀w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀w∈closedBall z r,‖deriv f w‖≤ M)
   (hl:m≤‖f z‖) (G8:M*r≤ m/2):
   ‖iteratedDeriv n (Bl f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=Wd hr DF hm hM hz hf hb hl G8
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma MB {f:ℂ→ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1≤ P) (hW:0< W) (hc:0< c) (hK:0< K) (hd:0< d)
   (CH:d≤1/4) (FL:K*d≤ c/2) (hz:1≤ z.re)
   (hf:∀w∈closedBall z (d/P^2),AnalyticAt ℂ f w)
   (hb:∀w∈closedBall z (d/P^2),‖deriv f w‖≤ K*W*P)
   (hl:c*W/P≤‖f z‖):
   ‖iteratedDeriv n (Bl f) z‖≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have E4:0< P:=by linarith
 have DF:d/P^2≤1/4:=by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans CH
 have G8:(K*W*P)*(d/P^2)≤(c*W/P)/2:=by
   calc
     _=(K*d)*W/P:=by field_simp
     _≤(c/2)*W/P:=B0 (Ak FL hW.le) E4.le
     _=_:=by ring
 have hh:=Wc n (by positivity:0< d/P^2) DF
   (by positivity:0< c*W/P) (by positivity:0≤ K*W*P) hz hf hb hl G8
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma ME {σ t d P η:ℝ} (Ap:1≤σ) (A8:σ≤2)
   (hP:1≤ P) (hd:0≤ d) (CH:d≤1/4) (Aau:d≤η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)):
   1-η/4≤ w.re∧‖w‖+2≤3*(|t|+2):=by
 have hr:d/P^2≤ d:=div_le_self hd (one_le_pow₀ hP)
 have Ec:‖w-((σ:ℂ)+I*t)‖≤ d/P^2:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have Dj:=re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,AcI,AcJ,AcO,AcL,norm_sub_rev] at Dj
 have A3:=norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at A3
 have T1:=Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,AcJ,AcI,
   AcG,AcO,AcK,AcL,Acl (by linarith:0≤σ)] at T1
 constructor<;> linarith [Acm t]
lemma Wy (n:ℕ):
   ∃D:ℝ,0< D∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive→χ≠1→∀σ t:ℝ,1≤σ→σ≤2→
       ‖iteratedDeriv n (Bl χ.LFunction) (σ+I*t)‖≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have Au:0< ε:=by dsimp [ε];positivity
 have AV:ε≤1:=by
   dsimp [ε]
   apply (AcQ (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=Wz Au AV
 obtain ⟨K₀,D9,hb⟩:=Ko (by linarith:0< ε/2) (by linarith:ε/2≤1/2)
 let K:=K₀*3^ε
 have hK:0< K:=by dsimp [K];positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0< d:=by dsimp [d];positivity
 have CH:d≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
 have IK:d≤ε/4:=(min_le_left _ _).trans (min_le_right _ _)
 have FL:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=Ae h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:=(n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0< D:=by dsimp [D];positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp Ad σ t Ap A8
 let X:ℝ:=((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X];nlinarith [Ab8 (α:=ℝ) q,Acm t]
 have BD:0< X:=by linarith
 have hP:1≤ P:=one_le_rpow hX Au.le
 have C7:c*1/P≤‖χ.LFunction (σ+I*t)‖:=by
   have h:=hl q χ hχp Ad σ t Ap A8
   change c*X^(-ε)≤_ at h
   simpa only [AcH,Ab4 BD.le,Acr] using h
 have Bh:∀w∈closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤ K*1*P:=by
   intro w hw
   obtain ⟨Dj,A3⟩:=ME Ap A8 hP hd.le CH IK hw
   have h:=hb q χ Ad w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
     dsimp [X]
     nlinarith [Aci (show (0:ℝ)≤ q+2 by positivity) (AcB.mpr A3)]
   calc
     _≤ K₀*((q+2)*(‖w‖+2))^ε:=h
     _≤ K₀*(3*X)^ε:=Ae (rpow_le_rpow (by positivity) hn Au.le) D9.le
     _=K*1*P:=by rw [mul_rpow (by norm_num) BD.le];dsimp [K,P];ring
 have hh:=MB n hP Aco hc hK hd CH FL (by simpa using Ap)
   (fun w _=>(differentiable_LFunction Ad).analyticAt w) Bh C7
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have AO:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←AbZ BD.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   AcJ,AcG,AcK] at hh
 change ‖iteratedDeriv n (Bl χ.LFunction) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [AO] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),Ab4 (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←Ab5 (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def BC:ℝ→ℂ:=(Ioc 0 1).indicator (fun t=>1-(t:ℂ))
lemma Hj {s:ℂ} (hs:0< s.re):
   HasMellin BC s (1/(s*(s+1))):=by
 have BU:=hasMellin_one_Ioc hs
 have AM:=hasMellin_cpow_Ioc 1 (by simp;linarith:0< s.re+(1:ℂ).re)
 have hh:=hasMellin_sub BU.1 AM.1
 rw [BU.2,AM.2] at hh
 have he:(fun t:ℝ=>(Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=BC:=by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1<;> simp [BC,ht]
 rw [he] at hh
 have Dl:s≠0:=by intro h;simp [h] at hs
 have Bj:s+1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have RU:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp;ring
 rwa [RU] at hh
lemma M1 {x:ℝ} (hx:0< x):BC x=(max (1-x) 0:ℝ):=by
 by_cases BT:x≤1
 · simp [BC,Set.mem_Ioc,hx,BT]
 · simp [BC,Set.mem_Ioc,hx,BT,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma Kb {x:ℝ} (hx:0< x):ContinuousAt BC x:=by
 have he:BC=ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):=by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact M1 hy
 exact (show ContinuousAt (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma X1 {s:ℂ} (hs:1≤ s.re):
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
 have ha:1≤‖s‖:=hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:=by have h:=re_le_norm (s+1);simp at h;linarith
 have QK:|s.im|≤‖s‖:=abs_im_le_norm s
 have Iw:|s.im|≤‖s+1‖:=by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:=one_le_mul_of_one_le_of_one_le ha hb
 have Ue:s.im^2≤‖s‖*‖s+1‖:=by simpa only [←sq,sq_abs] using Acj QK Iw (Acm _) (Acn _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma Ka {σ:ℝ} (Ap:1≤σ):
   VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:=by
 have AG (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have TG (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (AG t) (TG t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:=X1 (s:=(σ:ℂ)+t*I) (by simpa using Ap)
 simpa only [add_im,ofReal_im,mul_im,I_re,AcI,
   ofReal_re,I_im,AcH,AcL,AcK,Acr] using hb
lemma X2 {σ x:ℝ} (Ap:1≤σ) (hx:0< x):
   mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=BC x:=by
 have Mu:(0:ℝ)<σ:=by linarith
 have hm (t:ℝ):mellin BC (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
   (Hj (by simpa using Mu)).2
 have hF:VerticalIntegrable (mellin BC) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact Ka Ap
 rw [←mellinInv_mellin_eq σ BC hx (Hj (by simpa using Mu)).1 hF
   (Kb hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma Xr (n:ℕ):
   ∃D:ℝ,0< D∧∀σ t:ℝ,1≤σ→σ≤2→
       ‖iteratedDeriv n (Bl (AQ (1:DCh 1))) (σ+I*t)‖≤
         D*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have Au:0< ε:=by dsimp [ε];positivity
 have AV:ε≤1:=by
   dsimp [ε]
   apply (AcQ (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=Xs Au AV
 obtain ⟨K₀,D9,hb⟩:=Xq Au AV
 let K:=3*K₀*3^ε
 have hK:0< K:=by dsimp [K];positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0< d:=by dsimp [d];positivity
 have CH:d≤1/4:=(min_le_left _ _).trans (min_le_left _ _)
 have IK:d≤ε/4:=(min_le_left _ _).trans (min_le_right _ _)
 have FL:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=Ae h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:=(n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0< D:=by dsimp [D];positivity
 refine ⟨D,hD,?_⟩
 intro σ t Ap A8
 let X:ℝ:=(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X];linarith [Acm t]
 have BD:0< X:=by linarith
 have hP:1≤ P:=one_le_rpow hX Au.le
 have C7:c*(|t|+2)/P≤‖AQ (1:DCh 1) (σ+I*t)‖:=hl σ t Ap A8
 have Bh:∀w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (AQ (1:DCh 1)) w‖≤ K*(|t|+2)*P:=by
   intro w hw
   obtain ⟨Dj,A3⟩:=ME Ap A8 hP hd.le CH IK hw
   have h:=hb w Dj
   calc
     _≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
     _≤ K₀*(3*X)*(3*X)^ε:=by gcongr
     _=K*(|t|+2)*P:=by rw [mul_rpow (by norm_num) BD.le];dsimp [K,P,X];ring
 have hh:=MB n hP (by positivity:0< |t|+2) hc hK hd CH FL (by simpa using Ap)
   (fun w _=>(J3 (1:DCh 1)).analyticAt w) Bh C7
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have AO:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←AbZ BD.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   AcJ,AcG,AcK] at hh
 change ‖iteratedDeriv n (Bl (AQ (1:DCh 1))) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [AO] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [Ab4 (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←Ab5 (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma W3 (n:ℕ):
   ∃D:ℝ,0< D∧∀(q:ℕ) [NeZero q] (χ:DCh q),
     χ.IsPrimitive→∀σ t:ℝ,1≤σ→σ≤2→
       ‖iteratedDeriv n (Bl (AQ χ)) (σ+I*t)‖≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 obtain ⟨D₀,G5,BU⟩:=Wy n
 obtain ⟨D₁,ZY,AM⟩:=Xr n
 refine ⟨max D₀ D₁,AcA G5 (Act _ _),?_⟩
 intro q _ χ hχp σ t Ap A8
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):=one_le_rpow (by linarith [Ab8 (α:=ℝ) q]) (by norm_num)
 by_cases Ad:χ=1
 · subst χ
   have CU:q=1:=by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have Go:1≤((1:ℝ)+2)^(1/2:ℝ):=by simpa only [Acg] using hq
   have hb:=AM σ t Ap A8
   apply hb.trans
   have hc:D₁≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
     calc
       D₁≤ max D₀ D₁:=Acs _ _
       _≤_:=le_mul_of_one_le_right (Acz G5.le (Act _ _)) Go
   simpa only [Acg] using Ak hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:=BU q χ hχp Ad σ t Ap A8
   simp only [AQ,Ad,ite_false]
   apply hb.trans
   exact Ak (Ak (Act _ _) (by positivity)) (by positivity)
lemma MA {q:ℕ} [NeZero q] (χ:DCh q)
   {s:ℂ} (hs:1≤ s.re):AnalyticAt ℂ (Bl (AQ χ)) s:=by
 have BU:s≠0:=by intro h;simp [h] at hs;norm_num at hs
 have AM:s+1≠0:=by
   intro h
   have hh:=congrArg Complex.re h
   simp at hh
   linarith
 exact (Xh χ (J4 χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero BU AM)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma NI {f:ℂ→ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ):
   AnalyticAt ℂ (iteratedDeriv n f) z:=by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ];exact ih.deriv
lemma Zt {f:ℂ→ℂ} {z a:ℂ}
   (hf:∀t:ℝ,AnalyticAt ℂ f (z+a*t)):
   ContDiff ℝ ⊤ (fun t:ℝ=>f (z+a*t)):=by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma Zu {f:ℂ→ℂ} {z a:ℂ}
   (hf:∀t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ):
   iteratedDeriv n (fun t:ℝ=>f (z+a*t))=
     fun t:ℝ=>a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero=>ext t;simp
 | succ n ih=>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ=>z+a*t) a t:=by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1<;> simp
   have hd:=((NI (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,AcF,AcE,mul_left_comm] using hd.deriv
def DM (t:ℝ):ℝ:=(1+|t|)^(-(3/2:ℝ))
lemma KM:Integrable DM:=by
 change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
 simpa only [AL] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))
lemma Mv {g:ℝ→ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀t,‖g t‖≤ M*DM t):Integrable g:=by
 exact (KM.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma V2 {g:ℝ→ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀t,‖g t‖≤ M*DM t):
   ∫ t,‖g t‖≤ M*(∫ t,DM t):=by
 rw [←integral_const_mul]
 exact integral_mono (Mv hg hb).norm
   (KM.const_mul M) hb
lemma Pa {g:ℝ→ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤ M) (hu:0< |u|):
   ‖𝓕⁻ g u‖≤ M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have Bq:=hn.trans hb
 rw [he,norm_smul,norm_pow] at Bq
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by simp [norm_real,AL,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at Bq
 rw [hc] at Bq
 rw [Real.fourierInv_eq_fourier_neg]
 apply (Acv (pow_pos hu n)).mpr
 have JS:(1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
 have AO:|u|^n≤(2*Real.pi*|u|)^n:=by
   gcongr
   exact le_mul_of_one_le_left hu.le JS
 nlinarith [Ak AO (Acn (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma Wm (σ:ℝ) (f:ℂ→ℂ) (a:ℂ) (x:ℝ):
   mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:=by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,AcF]
lemma Wn {σ y:ℝ} (Ap:1≤σ) (hy:0< y)
   (a:ℕ→ℂ) (n:ℕ):
   mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*BC ((n:ℝ)*y):=by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:=X2 Ap (Acu (Ar.mpr (CO hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (Ab8 n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma M2 {σ y:ℝ} (hy:0< y) (a:ℕ→ℂ) (n:ℕ) (t:ℝ):
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,AcI,AcJ,AcO,AcL,LSeries.norm_term_eq]
 ring
lemma X5 {σ y:ℝ} (Ap:1≤σ) (hy:0< y)
   (a:ℕ→ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   (∀n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))))∧
   Summable (fun n:ℕ=>∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
     intro hh;have:=congrArg Complex.re hh;simp at this;linarith
   have Ek (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
     intro hh;have:=congrArg Complex.re hh;simp at this;linarith
   have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
   have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):=by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (Ek t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t;exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have A3 (n:ℕ):Integrable (fun t:ℝ=>‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
   simp_rw [M2 hy]
   exact (Ka Ap).norm.const_mul _
 refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (A3 n),?_⟩
 simp_rw [M2 hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma Wk {σ y:ℝ} (Ap:1≤σ) (hy:0< y)
   (a:ℕ→ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*BC ((n:ℝ)*y):=by
 obtain ⟨hi,hs⟩:=X5 Ap hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact Wn Ap hy a n
def D5 (a:ℕ→ℂ) (x:ℝ):ℂ:=
 ∑n∈Ah 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma X3 {x:ℝ} (hx:0< x) (a:ℕ→ℂ):
   (∑' n:ℕ,if n=0 then 0 else a n*BC ((n:ℝ)*(1/x)))=D5 a x:=by
 classical
 rw [tsum_eq_sum (s:=Ah 0 ⌊x⌋₊)]
 · apply Abz rfl
   intro n hn
   obtain ⟨AU,Gi⟩:=Ax.mp hn
   have Tw:(0:ℝ)< n:=by exact_mod_cast AU
   have TZ:(n:ℝ)≤ x:=(le_floor_iff hx.le).mp Gi
   have Gb:0<(n:ℝ)*(1/x):=Acu Tw (one_div_pos.mpr hx)
   have Hr:(n:ℝ)*(1/x)≤1:=by rw [mul_one_div];exact (AcQ hx).mpr TZ
   rw [if_neg (by omega:n≠0),BC,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨Gb,Hr⟩)]
   push_cast
   ring
 · intro n hn
   by_cases AU:n=0
   · simp [AU]
   have Gi:x<(n:ℝ):=by
     have Gf:¬n≤⌊x⌋₊:=by intro h;exact hn (Ax.mpr ⟨CO AU,h⟩)
     exact AcP (fun h=>Gf ((le_floor_iff hx.le).mpr h))
   have Hr:¬(n:ℝ)*(1/x)≤1:=by rw [mul_one_div];exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using Gi))
   rw [if_neg AU,BC,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>Hr h.2),AcI]
lemma X4 {σ x:ℝ} (Ap:1≤σ) (hx:0< x)
   (a:ℕ→ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=D5 a x:=by
 rw [Wk Ap (one_div_pos.mpr hx) a ha,X3 hx]
open Complex Real Set MeasureTheory Filter Topology
def DG (y:ℝ):ℂ:=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*BC y-BC y)
lemma Lr {s:ℂ} (hs:1< s.re):
   HasMellin DG s (1/((s-1)*s*(s+1))):=by
 have BU:=Hj (s:=s) (by linarith)
 have AM:=Hj (s:=s+(-1)) (by simp;linarith)
 have UQ:MellinConvergent (fun t:ℝ=>(t:ℂ)^(-1:ℂ) • BC t) s:=
   MellinConvergent.cpow_smul.mpr AM.1
 have hm:=mellin_cpow_smul BC s (-1)
 have hh:=hasMellin_sub UQ BU.1
 rw [hm,AM.2,BU.2] at hh
 have Ee:=hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at Ee
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):=by
   have Dl:s≠0:=by intro h;simp [h] at hs;norm_num at hs
   have Bj:s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
   have L9:s+1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [Dl,Bj,L9]
   ring
 rw [he] at Ee
 change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*BC t-BC t)) s _
 simpa only [smul_eq_mul] using Ee
lemma WO {y:ℝ} (hy:0< y):
   ContinuousAt DG y:=by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Kb hy)
 apply ContinuousAt.mul _ (Kb hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:=continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma ML {σ:ℝ} (Ap:1<σ):
   VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:=by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h;have:=congrArg Complex.re h;simp at this;linarith
     · intro h;have:=congrArg Complex.re h;simp at this;linarith
   · intro h;have:=congrArg Complex.re h;simp at this;linarith
 have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
   continuous_const.div (by fun_prop) hn
 apply ((Ka Ap.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:=by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have AU:0<‖(σ:ℂ)+t*I-1‖:=AcA (by linarith) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):=one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,Acr,mul_inv_rev,norm_inv,AcF,AcE,mul_left_comm,AcG,AcH]
   using Ak hh (Acn (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma WQ {σ y:ℝ} (Ap:1<σ) (hy:0< y):
   mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=DG y:=by
 have hm (t:ℝ):mellin DG (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
   (Lr (by simpa using Ap)).2
 have hf:VerticalIntegrable (mellin DG) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact ML Ap
 rw [←mellinInv_mellin_eq σ DG hy
   (Lr (by simpa using Ap)).1 hf (WO hy)]
 simp only [mellinInv,hm]
lemma WP {x:ℝ} (hx:1≤ x):
   DG (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
 have A6:0< x:=by linarith
 have hy:0<1/x:=one_div_pos.mpr A6
 have Mp:1/x≤1:=(AcQ A6).mpr hx
 rw [DG,M1 hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:=ofReal_ne_zero.mpr A6.ne'
 field_simp
 ring
lemma MC {σ y:ℝ} (hy:0< y) {f:ℂ→ℂ}
   (hf:VerticalIntegrable f σ):
   Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
 have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   AcI,AcJ,AcO,AcL,le_refl]
lemma Wl {σ y:ℝ} (hy:0< y) {f g:ℂ→ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ):
   mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (MC hy hf) (MC hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def Dp {q:ℕ} [NeZero q] (χ:DCh q)
   (σ t:ℝ):ℂ:=Bl (AQ χ) (σ+2*π*t*I)
lemma My {q:ℕ} [NeZero q] (χ:DCh q)
   {σ:ℝ} (Ap:1≤σ):ContDiff ℝ ⊤ (Dp χ σ):=by
 have h:∀t:ℝ,AnalyticAt ℂ (Bl (AQ χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply MA
   simpa using Ap
 convert Zt h using 1
 ext t
 dsimp [Dp]
 congr 1
 ring
lemma Wb {q:ℕ} [NeZero q] (χ:DCh q)
   {σ:ℝ} (Ap:1≤σ) (n:ℕ) (t:ℝ):
   iteratedDeriv n (Dp χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (Bl (AQ χ)) (σ+2*π*t*I):=by
 have h:∀t:ℝ,AnalyticAt ℂ (Bl (AQ χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply MA
   simpa using Ap
 have he:Dp χ σ=(fun t:ℝ=>Bl (AQ χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
   ext t
   dsimp [Dp]
   congr 1
   ring
 simpa only [he,AcF,AcE,mul_left_comm] using congrFun (Zu h n) t
lemma Mx (n:ℕ):
   ∃D:ℝ,0< D∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ.IsPrimitive→
     ∀σ t:ℝ,1≤σ→σ≤2→
       ‖iteratedDeriv n (Dp χ σ) t‖≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*DM t:=by
 obtain ⟨D,hD,hb⟩:=W3 n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t Ap A8
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast;ring
 rw [Wb χ Ap,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:=by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ DM t:=by
   dsimp [DM]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [Acm t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
     Ae (hb q χ hp σ (2*π*t) Ap A8) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*DM t):=by gcongr
   _=_:=by ring
lemma Mz {q:ℕ} [NeZero q] (χ:DCh q)
   (hp:χ.IsPrimitive) {σ:ℝ} (Ap:1≤σ) (A8:σ≤2) (n:ℕ):
   Integrable (iteratedDeriv n (Dp χ σ)):=by
 obtain ⟨D,hD,hb⟩:=Mx n
 exact Mv
   ((My χ Ap).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · Ap A8)
lemma We (n:ℕ):
   ∃D:ℝ,0< D∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ.IsPrimitive→
     ∀σ x:ℝ,1≤σ→σ≤2→1< x→
       ‖mellinInv σ (Bl (AQ χ)) (1/x)‖≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Aa x)^n:=by
 obtain ⟨D,hD,hb⟩:=Mx n
 let J:ℝ:=∫ t,DM t
 refine ⟨D*(|J|+1),by dsimp [J];positivity,?_⟩
 intro q _ χ hp σ x Ap A8 hx
 have A6:0< x:=by linarith
 have Bk:0< Aa x:=Dq hx
 have hi:=Mz χ hp Ap A8
 have hg:=My χ Ap
 have Ea:(∫ t,‖iteratedDeriv n (Dp χ σ) t‖)≤ D*((q:ℝ)+2)^(1/2:ℝ)*J:=
   V2 (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · Ap A8)
 have hf:=Pa hg hi n Ea (u:=Aa x) (by rwa [abs_of_pos Bk])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr A6),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr A6)]
 have he:-(Aa (1/x))=Aa x:=by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (Dp χ σ) (Aa x)‖≤_
 rw [one_div,Real.inv_rpow A6.le,←Ab4 A6.le,neg_neg]
 have hJ:J≤|J|+1:=by linarith [le_abs_self J]
 have Fb:0≤ D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
 calc
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|Aa x|^n):=Ae hf (by positivity)
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(Aa x)^n):=by
     rw [abs_of_pos Bk]
     gcongr
   _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
def Ck {q:ℕ} (χ:DCh q) (n:ℕ):ℂ:=
 χ (n:ZMod q)*(Aq n:ℂ)
def BI {q:ℕ} (χ:DCh q):ℂ:=by
 classical
 exact if χ=1 then 1 else 0
lemma KG {q:ℕ} (χ:DCh q):‖BI χ‖≤1:=by
 unfold BI
 split_ifs<;> norm_num
lemma Xg {q:ℕ} (χ:DCh q) {s:ℂ} (hs:1< s.re):
   LSeriesSummable (Ck χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma Xf {q:ℕ} [NeZero q] (χ:DCh q) (n:ℕ):
   ‖Ck χ n‖≤ Aa n:=by
 rw [Ck,norm_mul,norm_real,AL,
   Acl vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma Xl {q:ℕ} [NeZero q] (χ:DCh q) {s:ℂ} (hs:1< s.re):
   LSeries (Ck χ) s/(s*(s+1))=
     Bl (AQ χ) s+BI χ*(1/((s-1)*s*(s+1))):=by
 have he:=Xi χ hs
 change Fx χ s=LSeries (Ck χ) s-_ at he
 have Bk:Bl (AQ χ) s=Fx χ s/(s*(s+1)):=rfl
 have Dl:s≠0:=by intro h;simp [h] at hs;norm_num at hs
 have Bj:s-1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 have L9:s+1≠0:=by intro h;have:=congrArg Complex.re h;simp at this;linarith
 rw [Bk,he,BI]
 split_ifs<;> field_simp<;> ring
lemma Wf {q:ℕ} [NeZero q] (χ:DCh q)
   (hp:χ.IsPrimitive) {σ:ℝ} (Ap:1≤σ) (A8:σ≤2):
   VerticalIntegrable (Bl (AQ χ)) σ:=by
 have JS:(2*π:ℝ)≠0:=by positivity
 have hi:=(Mz χ hp Ap A8 0).comp_mul_left' (inv_ne_zero JS)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ=>Dp χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ=>Bl (AQ χ) (σ+t*I)):=by
   ext t
   dsimp [Dp]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma Xm {q:ℕ} [NeZero q] (χ:DCh q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (Ap:1<σ) (A8:σ≤2) (hx:0< x):
   mellinInv σ (Bl (AQ χ)) (1/x)=
     D5 (Ck χ) x-BI χ*DG (1/x):=by
 have he:D5 (Ck χ) x=
     mellinInv σ (Bl (AQ χ)) (1/x)+BI χ*DG (1/x):=by
   rw [←X4 Ap.le hx _ (Xg χ (by simpa using Ap))]
   calc
     _=mellinInv σ (fun s=>Bl (AQ χ) s+
         BI χ*(1/((s-1)*s*(s+1)))) (1/x):=by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [Xl χ (by simpa using Ap)]
     _=mellinInv σ (Bl (AQ χ)) (1/x)+
         mellinInv σ (fun s=>BI χ*(1/((s-1)*s*(s+1)))) (1/x):=
       Wl (one_div_pos.mpr hx)
         (Wf χ hp Ap.le A8) ((ML Ap).const_mul _)
     _=_:=by rw [Wm,WQ Ap (one_div_pos.mpr hx)]
 linear_combination -he
lemma Xk (n:ℕ):
   ∃D:ℝ,0< D∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ.IsPrimitive→
     ∀σ x:ℝ,1<σ→σ≤2→1< x→
       ‖D5 (Ck χ) x-BI χ*(x:ℂ)/2‖≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(Aa x)^n+1:=by
 obtain ⟨D,hD,hb⟩:=We n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x Ap A8 hx
 have he:=Xm χ hp Ap A8 (by linarith:0< x)
 rw [WP hx.le] at he
 have CI:D5 (Ck χ) x-BI χ*(x:ℂ)/2=
     mellinInv σ (Bl (AQ χ)) (1/x)+BI χ*((-1+1/(2*x):ℝ):ℂ):=by
   push_cast at he ⊢
   linear_combination -he
 rw [CI]
 apply (norm_add_le _ _).trans
 apply Ack (hb q χ hp σ x Ap.le A8 hx)
 rw [norm_mul,norm_real,AL]
 have ht:|-1+1/(2*x)|≤1:=by
   rw [abs_le]
   have A6:0< x:=by linarith
   have DX:0≤1/(2*x):=by positivity
   have HB:1/(2*x)≤1:=(AcQ (by positivity)).mpr (by linarith)
   constructor<;> linarith
 exact (Acj (KG χ) ht (Acm _) (by norm_num)).trans_eq (AcG _)
open Complex Real Set MeasureTheory Filter Topology
def C2 (a:ℕ→ℂ) (x:ℝ):ℂ:=
 ∑n∈Ah 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma ZA {x h:ℝ} (hh:0≤ h) (a:ℕ→ℂ):
   C2 a (x+h)-C2 a x=
     (h:ℂ)*(∑n∈Ah 0 ⌊x⌋₊,a n)+
     ∑n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
 classical
 have DT:⌊x⌋₊≤⌊x+h⌋₊:=floor_mono (by linarith)
 have he:Ah 0 ⌊x+h⌋₊=Ah 0 ⌊x⌋₊∪Ah ⌊x⌋₊ ⌊x+h⌋₊:=by
   ext n
   simp only [Ax,ET]
   omega
 have hd:Disjoint (Ah 0 ⌊x⌋₊) (Ah ⌊x⌋₊ ⌊x+h⌋₊):=by
   rw [Ey]
   intro n AM Ca
   simp only [Ax] at AM Ca
   omega
 unfold C2
 rw [he,sum_union hd]
 have hs:(∑n∈Ah 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑n∈Ah 0 ⌊x⌋₊,a n)+
     ∑n∈Ah 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
   rw [AbE,←AbF]
   apply Abz rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma ZC {x h L:ℝ} (hx:0≤ x) (hh:0≤ h) (hL:0≤ L)
   (a:ℕ→ℂ) (ha:∀n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L):
   ‖∑n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
 have DT:⌊x⌋₊≤⌊x+h⌋₊:=floor_mono (by linarith)
 have hn (n:ℕ) (hn:n∈Ah ⌊x⌋₊ ⌊x+h⌋₊):
     0≤ x+h-(n:ℝ)∧x+h-(n:ℝ)≤ h:=by
   obtain ⟨AM,Ca⟩:=Ax.mp hn
   have Bt:x<(n:ℝ):=by
     have Bq:(⌊x⌋₊:ℝ)+1≤ n:=by exact_mod_cast AM
     linarith [lt_floor_add_one x]
   have Gw:(n:ℝ)≤ x+h:=(le_floor_iff (by linarith)).mp Ca
   constructor<;> linarith
 have hc:((Ah ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤ h+1:=by
   rw [Nat.card_Ioc,Ev DT]
   have Bt:=lt_floor_add_one x
   have Gw:=Ach (by linarith:0≤ x+h)
   linarith
 calc
   _≤∑n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=norm_sum_le _ _
   _≤∑_n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
     apply Aby
     intro n Bq
     rw [norm_mul,norm_real,AL,Acl (hn n Bq).1]
     exact Acj (hn n Bq).2 (ha n Bq) (Acn _) hh
   _=((Ah ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
   _≤_:=Ak hc (Aci hh hL)
lemma WT {x h L:ℝ} (hx:0≤ x) (hh:0< h) (hL:0≤ L)
   (a:ℕ→ℂ) (δ:ℂ) (ha:∀n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L):
   ‖(∑n∈Ah 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖≤
     (‖C2 a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖C2 a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:=∑n∈Ah ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):=C2 a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑n∈Ah 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
   have hd:=ZA (x:=x) hh.le a
   change C2 a (x+h)-C2 a x=_+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑n∈Ah 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
   calc
     _=‖(h:ℂ)*((∑n∈Ah 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by rw [norm_mul,norm_real,AL,abs_of_pos hh]
     _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=congrArg norm he
     _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖:=
       (norm_add_le _ _).trans (Ack (norm_sub_le _ _) le_rfl)
     _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
       have hT:‖T‖≤(h+1)*(h*L):=ZC hx hh.le hL a ha
       have Aw:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by simp [norm_pow,norm_real,AL,abs_of_pos hh]
       rw [Aw]
       exact Ack (Ack (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [AcE _ h,AcE _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma ZB (a:ℕ→ℂ) {x:ℝ} (hx:0< x):
   C2 a x=(x:ℂ)*D5 a x:=by
 unfold C2 D5
 rw [AbE]
 apply Abz rfl
 intro n hn
 have A6:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma X7 {x:ℝ} (hx:1< x):
   x^(1+1/Aa x)=Real.exp 1*x:=by
 have A6:0< x:=by linarith
 have Bk:Aa x≠0:=(Dq hx).ne'
 rw [Ab5 A6,Ab3,rpow_def_of_pos A6]
 rw [mul_one_div_cancel Bk]
 ring
lemma Xn (a:ℝ):
   ∃D:ℝ,0< D∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ.IsPrimitive→
     ∀x:ℝ,1< x→1≤ Aa x→
       ‖C2 (Ck χ) x-BI χ*(x:ℂ)^2/2‖≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Aa x)^(-a)+x:=by
 obtain ⟨D,hD,hb⟩:=Xk ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have A6:0< x:=by linarith
 have Bk:0< Aa x:=Dq hx
 have Ap:1<1+1/Aa x:=by linarith [one_div_pos.mpr Bk]
 have A8:1+1/Aa x≤2:=by
   have:1/Aa x≤1:=(AcQ Bk).mpr hL
   linarith
 have he:C2 (Ck χ) x-BI χ*(x:ℂ)^2/2=
     (x:ℂ)*(D5 (Ck χ) x-BI χ*(x:ℂ)/2):=by
   rw [ZB _ A6]
   ring
 rw [he,norm_mul,norm_real,AL,abs_of_pos A6]
 calc
   _≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/Aa x)/(Aa x)^⌈a⌉₊+1):=
     Ae (hb q χ hp _ x Ap A8 hx) A6.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(Aa x)^(-(⌈a⌉₊:ℝ))+x:=by
     rw [X7 hx,Ab4 Bk.le,AbY]
     ring
   _≤_:=by
     have hn:a≤(⌈a⌉₊:ℝ):=le_ceil a
     gcongr
end OAI.PrimeGaps
namespace OAI.PrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
lemma Xb (A B:ℝ) (hA:0< A) (hB:0< B):
   ∃M:ℝ,0< M∧∀(q:ℕ) [NeZero q] (χ:DCh q),χ.IsPrimitive→
     ∀x:ℝ,2≤ x→1≤ Aa x→(Aa x)^(2*A+2)≤ x→
       (q:ℝ)≤(Aa x)^B→
       ‖A2 x χ‖≤ M*x*(Aa x)^(-A):=by
 obtain ⟨D,hD,hb⟩:=Xn (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL Cr hq
 let L:=Aa x
 let K:=A+2
 let a:=B+2*A+2
 let Q:=((q:ℝ)+2)^(1/2:ℝ)
 let h:=x/L^K
 have A6:0< x:=by linarith
 have BT:1< x:=by linarith
 have A0:0< L:=AcA Aco hL
 have hK:0< K:=by dsimp [K];linarith
 have ha:0< a:=by dsimp [a];linarith
 have Hw:0< L^K:=AbW A0 _
 have IW:0< h:=Acx A6 Hw
 have Ie:1≤ L^K:=one_le_rpow hL hK.le
 have AaF:h≤ x:=(div_le_self A6.le Ie)
 have PD:L^K≤ x:=by
   apply (AbV hL (show K≤2*A+2 by dsimp [K];linarith)).trans
   exact Cr
 have AaC:1≤ h:=(Acv Hw).mpr (by simpa using PD)
 have Mr:x≤ x+h:=by linarith
 have hy:1< x+h:=by linarith
 have VB:x+h≤2*x:=by linarith
 have FM:L≤ Aa (x+h):=Ab0 A6 Mr
 have PN:1≤ Aa (x+h):=hL.trans FM
 have PO:Aa (x+h)≤2*L:=by
   calc
     _≤ Aa (x^2):=Ab0 (by linarith) (by nlinarith)
     _=_:=by rw [D0];rfl
 have CG:0≤ Q:=by dsimp [Q];positivity
 have hQ:Q≤3*L^B:=by
   have Us:1≤(q:ℝ)+2:=by have:=Ab8 (α:=ℝ) q;linarith
   have Aa8:Q≤(q:ℝ)+2:=by
     simpa only [Ab3] using
       AbV Us (show (1/2:ℝ)≤1 by norm_num)
   have Ih:1≤ L^B:=one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):=‖C2 (Ck χ) y-BI χ*(y:ℂ)^2/2‖
 have Z0:E x≤ D*Q*x^2*L^(-a)+x:=hb q χ hp x BT hL
 have Z1:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
   calc
     _≤ D*Q*(x+h)^2*(Aa (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy PN
     _≤ D*Q*(2*x)^2*L^(-a)+2*x:=by
       apply Ack _ VB
       apply Acj _ (rpow_le_rpow_of_nonpos A0 FM (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:=by ring
 have FU (n:ℕ) (hn:n∈Ah ⌊x⌋₊ ⌊x+h⌋₊):
     ‖Ck χ n‖≤2*L:=by
   have AU:0<(n:ℝ):=by exact_mod_cast (show 0< n by have:=(Ax.mp hn).1;omega)
   have Gi:(n:ℝ)≤ x+h:=(le_floor_iff (by linarith:0≤ x+h)).mp (Ax.mp hn).2
   exact (Xf χ n).trans ((Ab0 AU Gi).trans PO)
 have Al:A2 x χ=
     (∑n∈Ah 0 ⌊x⌋₊,Ck χ n)-BI χ*(x:ℂ):=by
   classical
   simp only [A2,Dr,Ck,BI]
   split_ifs<;> simp
 rw [Al]
 have hu:=WT A6.le IW (show 0≤2*L by positivity)
   (Ck χ) (BI χ) FU
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖BI χ‖*h/2 at hu
 have Aw:‖BI χ‖*h/2≤ h:=by
   have:=Ak (KG χ) IW.le
   linarith
 have Ct:(h+1)*(2*L)≤4*h*L:=by nlinarith
 have Fa:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
       apply B0 _ IW.le
       linarith
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
     _=15*D*x*L^(-A)+3*L^K:=by
       dsimp [h]
       rw [Acr,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):=by
         rw [←Ab5 A0,←Ab5 A0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:=by
       have ht:L^K≤ x*L^(-A):=by
         calc
           _=L^(2*A+2)*L^(-A):=by rw [←Ab5 A0];congr 1;dsimp [K];ring
           _≤_:=Ak Cr (by positivity)
       nlinarith [ht]
 have Cj:h≤ x*L^(-A):=by
   dsimp [h]
   rw [Acr,←Ab4 A0.le]
   exact Ae
     (AbV hL (show -K≤-A by dsimp [K];linarith)) A6.le
 have JD:4*h*L≤4*x*L^(-A):=by
   calc
     _=4*x*L^(1-K):=by
       dsimp [h]
       rw [Acr,Real.rpow_sub A0,Ab3]
       ring
     _≤_:=Ae
       (AbV hL (show 1-K≤-A by dsimp [K];linarith)) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖BI χ‖*h/2:=hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
     Ack (Ack Fa (Ct.trans JD)) (Aw.trans Cj)
   _=_:=by ring
lemma Yd:Ks:=by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:=Xb A B hA hB
 have RV:∀ᶠ x:ℝ in atTop,2≤ x∧1≤ Aa x∧(Aa x)^(2*A+2)≤ x:=by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     KT (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx CJ hp
   refine ⟨hx,?_,by simpa only [Ab3] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact Ab0 (Real.exp_pos _) CJ
 obtain ⟨x₀,Mn⟩:=eventually_atTop.mp RV
 refine ⟨M,hM,max x₀ 2,by have:=Acs x₀ (2:ℝ);linarith,?_⟩
 intro x hx d hd hdlog χ Ad
 let:NeZero d:=⟨AcC hd⟩
 obtain ⟨Vx,Bk,Cr⟩:=Mn x ((Act _ _).trans hx)
 exact hb d χ Ad x Vx Bk Cr hdlog
lemma bombieriVinogradov:HV:=
 N2 Yd
end OAI.PrimeGaps
open Finset Real Filter
open OAI.PrimeGaps
open scoped ArithmeticFunction
namespace Clusters
lemma Os {x:ℝ} (hx:2≤ x) {q c:ℕ} (hc:c< q)
   (AF:c.Coprime q):
   |(∑p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p % q=c),Aa p) -
       x/q.totient|≤(Ba x q:ℝ)+2*√x*Aa x:=by
 classical
 let s:=(Ioc 0 ⌊x⌋₊).filter (fun n=>n % q=c)
 let P:=(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p % q=c)
 have hP:s.filter Nat.Prime=P:=by
   ext n
   simp only [s,P,Abw,mem_Ioc,mem_range]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have A5:∑n∈s.filter Nat.Prime,Aq n=
     ∑p∈P,Aa p:=by
   apply Abz hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (Abw.mp hp).2.1
 let D:=∑n∈s.filter (fun n=>¬ n.Prime),Aq n
 have hD:D≤2*√x*Aa x:=by
   refine Acz ?_ (Chebyshev.psi_sub_theta_le (x:=x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact Abx
     (fun n hn=>Abw.mpr ⟨(Abw.mp (Abw.mp hn).1).1,(Abw.mp hn).2⟩)
     (fun n _ _=>vonMangoldt_nonneg)
 have K7:0≤ D:=AbA fun n _=>vonMangoldt_nonneg
 have CW:(∑p∈P,Aa p)+D=
     CY Aq ⌊x⌋₊ q c:=by
   rw [← A5]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have JB:|CY Aq ⌊x⌋₊ q c-x/q.totient|≤
     (Ba x q:ℝ):=by
   have h:=Finset.le_sup (f:=fun r=>if Nat.Coprime r q then
     NNReal.mk |CY Aq ⌊x⌋₊ q r-x/q.totient|
       (Acm _) else 0) (mem_range.mpr hc)
   simpa only [if_pos AF,NNReal.coe_mk,Ba] using NNReal.coe_le_coe.mpr h
 change |(∑p∈P,Aa p)-x/q.totient|≤_
 rw [abs_le] at JB ⊢
 constructor<;> linarith only [JB.1,JB.2,CW,hD,K7]
end Clusters
namespace Clusters
open Finset Real Filter
lemma N3 {X A B:ℝ} (hX:3≤ X) (hA:0< A) (hB:0≤ B):
   ∃C:ℝ,0≤ C∧∀x:ℝ,2≤ x→ x≤ X→∀a:ℕ→ℕ,
     (∑q∈Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/(totient q:ℝ)|)≤ C*x/(log x)^A:=by
 let K:=⌊sqrt X/(log 2)^B⌋₊
 let T:=((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0< X:=by linarith
 have l2:0< log 2:=log_pos (by norm_num)
 have lX:0< log X:=log_pos (by linarith)
 have T0:0≤ T:=by dsimp [T];positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0< x:=by linarith
 have lx:0< log x:=log_pos (by linarith)
 have lp:=AbW lx A
 let Q:=⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤ K:=floor_mono (div_le_div₀ (Ab1 _)
   (sqrt_le_sqrt hxX) (AbW l2 B)
   (rpow_le_rpow l2.le (Ab0 (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)).card≤⌊X⌋₊+1:=
   (card_filter_le _ _).trans (by simpa using EZ (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q):
     |∑p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
       log p-x/(totient q:ℝ)|≤ T:=by
   let S:=(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)
   have su:(∑p∈S,log p)≤((⌊X⌋₊:ℝ)+1)*X:=by
     calc _≤∑p∈S,X:=by
            apply Aby;intro p hp
            have pp:=(Abw.mp hp).2.1
            have pn:=mem_range.mp (Abw.mp hp).1
            have le:(p:ℝ)≤ x:=(show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (Ach xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _≤_:=by
            rw [AbH,nsmul_eq_mul]
            exact Ak (by exact_mod_cast count q) Xp.le
   have sl:0≤∑p∈S,log p:=AbA (fun p hp=>
     log_nonneg (by exact_mod_cast (Abw.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):=by exact_mod_cast Acb.mpr (mem_Icc.mp hq).1
   have dv:=div_le_self xp.le tq
   change |(∑p∈S,log p)-x/(totient q:ℝ)|≤ T
   dsimp only [T]
   rw [abs_le]
   constructor<;> nlinarith [Acw xp.le (by positivity:(0:ℝ)≤ totient q),
     Aci (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑q∈Icc 1 Q,|∑p∈(range (⌊x⌋₊+1)).filter
     (fun p=>p.Prime∧p%q=a q%q),log p-x/(totient q:ℝ)|)≤ K*T:=by
   calc _≤∑_q∈Icc 1 Q,T:=Aby each
        _≤_:=by simp only [AbH,nsmul_eq_mul,Nat.card_Icc,FD];gcongr
 apply (Acv lp).mpr
 calc _≤ K*T*(log X)^A:=Acj est (rpow_le_rpow lx.le (Ab0 xp hxX) hA.le) lp.le (by positivity)
      _≤_:=le_mul_of_one_le_right (by positivity) (by linarith)
end Clusters
namespace Clusters
open OAI.PrimeGaps Finset Real Filter
lemma primeBV (Ch:HV):
   ∀A:ℝ,0< A→∃B C:ℝ,∀x:ℝ,2≤ x→∀a:ℕ→ℕ,
     (∀q,(a q).Coprime q)→
     (∑q∈Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p % q=a q % q),
         log p-x/q.totient|)≤ C*x/(log x)^A:=by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:=Ch A hA
 let B:=max b (A+1)
 let T:=max (max X (exp 1)) 3
 have hT:3≤ T:=Acs _ _
 obtain ⟨D,hD,small⟩:=N3 hT hA (Acz hb.le (Act _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have A6:0< x:=by linarith
 have hl:0< log x:=log_pos (by linarith)
 by_cases JN:x≤ T
 · exact (small x hx JN a).trans (by gcongr;exact Act _ _)
 have Qx:X≤ T:=(Act _ _).trans (Act _ _)
 have RJ:exp 1≤ T:=(Acs _ _).trans (Act _ _)
 have LM:1≤ log x:=(le_log_iff_exp_le A6).mpr (RJ.trans (le_of_not_ge JN))
 let Q:=⌊√x/log x^B⌋₊
 have PX:(Q:ℝ)≤√x/log x^B:=Ach (by positivity)
 have hB:log x^b≤ log x^B:=AbV LM (Act _ _)
 have K3:log x^(A+1)≤ log x^B:=AbV LM (Acs _ _)
 have hQ:Q≤⌊x^(1/2:ℝ)*log x^(-b)⌋₊:=by
   rw [← sqrt_eq_rpow,Ab4 hl.le,← Acr]
   exact floor_mono (CQ (Ab1 _) (AbW hl _) hB)
 have Fa:=h x (Qx.trans (le_of_not_ge JN))
 conv_rhs at Fa=>rw [Ab4 hl.le,← Acr]
 have Fi:(∑q∈Icc 1 Q,(Ba x q:ℝ))≤ M*x/log x^A:=by
   refine Acz ?_ Fa
   exact Abx (Icc_subset_Icc_right hQ) (fun _ _ _=>NNReal.coe_nonneg _)
 have PW:(Q:ℝ)*(log x^A*log x)≤√x:=by
   have hq:=(Acv (AbW hl B)).mp PX
   rw [Ab5 hl,Ab3] at K3
   exact (Ae K3 (Ab8 _)).trans hq
 have Ul:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:=by
   apply (Acv (AbW hl A)).mpr
   nlinarith only [Ak PW (Ab1 x),sq_sqrt A6.le]
 calc
   _≤∑q∈Icc 1 Q,((Ba x q:ℝ)+2*√x*log x):=by
     apply Aby
     intro q hq
     exact Os hx (Eo _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _=(∑q∈Icc 1 Q,(Ba x q:ℝ))+Q*(2*√x*log x):=by simp [AbF]
   _≤ M*x/log x^A+2*x/log x^A:=Ack Fi Ul
   _≤_:=by rw [← add_div,← add_mul];gcongr;exact Acs _ _
end Clusters
end

theorem primeDistribution : PintzShifts.H1 :=
  Clusters.primeBV OAI.PrimeGaps.bombieriVinogradov

-- Step Erdos5.erdos_5.variants.pintz.R1.H1.R3.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.pintz.R1.H1.R3
-- Credit: @ordinarybob
-- Reuses the discrete Maynard-Tao sieve machinery (namespace MaynardH2) from merged
-- proofs/Erdos5.erdos_5.variants.goldston_pintz_yildirim.lean (preserving Apache 2.0
-- attribution to @apullin, @Kay0k1, @mucoucah, and OpenAI OAI.NumberTheory.PrimeGaps),
-- extended with an elementary intervening-prime upper bound and pigeonhole extraction
-- for Pintz rational shifts.
/- From Bombieri-Vinogradov, construct fixed tuple size k >= 2 and c0 in (0, 1] such that
any strictly increasing rational tuple in [0, c0) is realized by shifts containing a pair
of consecutive primes. -/
noncomputable section
namespace MaynardH2
open scoped BigOperators
lemma QQ (n:ℕ):
   1+(n:ℝ)/2≤∑j∈Ag (2^n),(1:ℝ)/((j+1:ℕ):ℝ):=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have AO:2^(n+1)=2^n+2^n:=by ring
   rw [AO,Finset.sum_range_add]
   have Ct:(1:ℝ)/2≤∑j∈Ag (2^n),(1:ℝ)/((2^n+j+1:ℕ):ℝ):=by
     have Dn:∀j∈Ag (2^n),
         (1:ℝ)/(2*(2^n:ℝ))≤(1:ℝ)/((2^n+j+1:ℕ):ℝ):=by
       intro j hj
       have AaI:j<2^n:=AE.mp hj
       have Cq:(0:ℝ)<((2^n+j+1:ℕ):ℝ):=by positivity
       rw [one_div_le_one_div (by positivity) Cq]
       have A1:2^n+j+1≤2*2^n:=by omega
       exact_mod_cast A1
     calc (1:ℝ)/2
         =(2^n:ℝ)*((1:ℝ)/(2*(2^n:ℝ))):=by
             have AG:(2^n:ℝ)≠0:=by positivity
             field_simp
       _=∑_j∈Ag (2^n),(1:ℝ)/(2*(2^n:ℝ)):=by simp [AbH,nsmul_eq_mul]
       _≤∑j∈Ag (2^n),(1:ℝ)/((2^n+j+1:ℕ):ℝ):=
             Aby Dn
   have Dx:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast;ring
   rw [Dx]
   linarith
lemma YO (B:ℕ) (hB:1≤ B):
   1≤∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)^2∧
   ∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)^2≤2-1/(B:ℝ):=by
 induction B with
 | zero=>omega
 | succ n ih=>
   cases n with
   | zero=>
     norm_num
   | succ m=>
     have hm:1≤ m+1:=by omega
     obtain ⟨Bt,B3⟩:=ih hm
     rw [AbU]
     constructor
     · have C8:(0:ℝ)≤(1:ℝ)/((m+1+1:ℕ):ℝ)^2:=by positivity
       linarith
     · have Fn:(1:ℝ)/((m+1+1:ℕ):ℝ)^2≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):=by
         have h1:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
         have h2:(0:ℝ)<((m+1+1:ℕ):ℝ):=by positivity
         have BR:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ)=
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):=by
           field_simp
           push_cast
           ring
         rw [BR,one_div_le_one_div (by positivity) (by positivity)]
         have A1:((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ):=by exact_mod_cast ES (m+1)
         nlinarith
       linarith
lemma J2 {k L:ℕ} (hL:1≤ L) (m:Fin k)
   (w:Fin k→ Fin L→ℝ):
   ∑a∈(Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,hL⟩),
     ∏i∈Af.erase m,w i (a i)=
   ∏i∈Af.erase m,∑b:Fin L,w i b:=by
 let S:Finset (Fin k):=Af.erase m
 have Bu:∏i∈S,∑b:Fin L,w i b=
     ∑f∈(Af:Finset (Fin k→ Fin L)).filter (fun f=>f m=⟨0,hL⟩),
       ∏i∈S,w i (f i):=by
   rw [Finset.prod_sum]
   symm
   refine sum_nbij'
     (fun f=>fun i _=>f i)
     (fun g=>fun i=>if hi:i∈S then g i hi else ⟨0,hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (fun i _=>AI (f i))
   · intro g _
     rw [Abw]
     exact ⟨AI _,by simp [S]⟩
   · intro f hf
     rw [Abw] at hf
     funext i
     by_cases hi:i∈S
     · simp [hi]
     · have Cz:i=m:=by
         by_contra AG
         exact hi (CM.mpr ⟨AG,AI i⟩)
       subst Cz
       simp [hi,hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (fun i=>w i (f i))).symm
 exact Bu.symm
lemma Wj (M_target:ℝ) (B k L:ℕ)
   (Ib:4≤ B) (LJ:k=4*B)
   (Lh:8*max M_target 0+16< ∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ))
   (PI:L=ceil (2*(k:ℝ) *
     ((∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B):
   ∃(_:1≤ k) (hL:1≤ L) (c:(Fin k→ Fin L)→ℝ),
     (∀a,0≤ c a)∧
     (∀a,L< ∑i:Fin k,((a i).val+1)→ c a=0)∧
     0< ∑a:Fin k→ Fin L,(c a)^2∧
     M_target*(∑a:Fin k→ Fin L,(c a)^2)<
       (1/(L:ℝ))*∑m:Fin k,
         ∑a∈(Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,hL⟩),
           (∑b:Fin L,c (update a m b))^2:=by
 have K2:1≤ B:=by omega
 set S0:ℝ:=∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:=∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have Lg:=YO B K2
 have Qb:1≤ S0:=Lg.1
 have Aae:S0<2:=by
   have Cq:(0:ℝ)<1/(B:ℝ):=by positivity
   linarith [Lg.2]
 have Aaf:16< S1:=by
   have:0≤ max M_target 0:=Acs _ _
   linarith
 set mu:ℝ:=S1/S0 with hmu_def
 have AaW:8< mu:=by
   rw [hmu_def,lt_div_iff₀ (by linarith)]
   linarith
 have L1:1≤ mu:=by linarith
 have F4:1≤ k:=by omega
 have PJ:L=ceil (2*(k:ℝ)*mu)+B:=PI
 have Z8:2*(k:ℝ)*mu≤((L-B:ℕ):ℝ):=by
   have AB:L-B=ceil (2*(k:ℝ)*mu):=by omega
   rw [AB]
   exact le_ceil _
 have Z9:k< L:=by
   have h1:(k:ℝ)<2*(k:ℝ)*mu:=by
     have DU:(0:ℝ)<(k:ℝ):=by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu≤(L:ℝ):=by
     calc 2*(k:ℝ)*mu≤(ceil (2*(k:ℝ)*mu):ℝ):=le_ceil _
       _≤(L:ℝ):=by
         have A1:ceil (2*(k:ℝ)*mu)≤ L:=by omega
         exact_mod_cast A1
   exact_mod_cast AcA h1 h2
 have AA:1≤ L:=by omega
 have ZU:B≤ L:=by omega
 have PK:(L:ℝ)≤4*(k:ℝ)*mu:=by
   have Iz:(ceil (2*(k:ℝ)*mu):ℝ)<2*(k:ℝ)*mu+1:=
     Nat.ceil_lt_add_one (by positivity)
   have Aaa:(L:ℝ)=(ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):=by rw [PJ];push_cast;ring
   have LK:(k:ℝ)=4*(B:ℝ):=by rw [LJ];push_cast;ring
   have Pr:(4:ℝ)≤(B:ℝ):=by exact_mod_cast Ib
   nlinarith
 let g:Fin L→ℝ:=fun a=>if a.val< B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have R9:∀a,0≤ g a:=by
   intro a;dsimp [g];split_ifs<;> positivity
 have F0:∑b:Fin L,(g b)^2=S0:=by
   calc ∑b:Fin L,(g b)^2
       =∑j∈Ag L,if j< B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:=by
           rw [Fin.sum_univ_eq_sum_range (fun j=>(if j< B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine Abz rfl (fun j _=>?_)
           split_ifs<;> ring
     _=∑j∈(Ag L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ)^2:=by rw [AbI]
     _=S0:=by rw [hS0_def];congr 1;ext j;simp only [Abw,AE];omega
 have LC:∑b:Fin L,g b=S1:=by
   calc ∑b:Fin L,g b
       =∑j∈Ag L,if j< B then (1:ℝ)/((j+1:ℕ):ℝ) else 0:=
           Fin.sum_univ_eq_sum_range (fun j=>if j< B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _=∑j∈(Ag L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ):=by rw [AbI]
     _=S1:=by rw [hS1_def];congr 1;ext j;simp only [Abw,AE];omega
 have LB:∑b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2=S1:=by
   have h1:∀b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2=g b:=by
     intro b;dsimp [g];split_ifs
     · have AG:((b.val+1:ℕ):ℝ)≠0:=by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact LC
 have Qc:S0≠0:=by linarith
 have Ip:S1=mu*S0:=by rw [hmu_def,div_mul_cancel₀ _ Qc]
 have R8:∑b:Fin L,(((b.val+1:ℕ):ℝ)-mu)*(g b)^2=0:=by
   have h1:∑b:Fin L,(((b.val+1:ℕ):ℝ)-mu)*(g b)^2=
       (∑b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2) -
       mu*(∑b:Fin L,(g b)^2):=by
     rw [AbE,← AbK]
     refine Abz rfl (fun b _=>by ring)
   rw [h1,LB,F0,Ip]
   ring
 have Sa:∑b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2≤(B:ℝ):=by
   have h1:∑b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2=
       (∑b:Fin L,((b.val+1:ℕ):ℝ)^2*(g b)^2) -
       2*mu*(∑b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2) +
       mu^2*(∑b:Fin L,(g b)^2):=by
     simp_rw [AbE,← AbK,← AbF]
     refine Abz rfl (fun b _=>by ring)
   have Cs:∑b:Fin L,((b.val+1:ℕ):ℝ)^2*(g b)^2=(B:ℝ):=by
     have Dn:∀b:Fin L,((b.val+1:ℕ):ℝ)^2*(g b)^2=
         if b.val< B then (1:ℝ) else 0:=by
       intro b;dsimp [g];split_ifs
       · have AG:((b.val+1:ℕ):ℝ)≠0:=by positivity
         field_simp
       · ring
     simp_rw [Dn]
     rw [Fin.sum_univ_eq_sum_range (fun j=>if j< B then (1:ℝ) else 0) L]
     rw [← AbI]
     have Al:(Ag L).filter (· < B)=Ag B:=by
       ext j;simp only [Abw,AE];omega
     rw [Al]
     rw [AbH,card_range,nsmul_eq_mul,AcH]
   rw [h1,Cs,LB,F0,Ip]
   have C8:0≤ mu^2*S0:=Aci (Acp _) (by linarith)
   linarith
 let c:(Fin k→ Fin L)→ℝ:=fun a=>
   if ∑i:Fin k,((a i).val+1)≤ L then ∏i:Fin k,g (a i) else 0
 refine ⟨F4,AA,c,?_,?_,?_,?_⟩
 · intro a;dsimp [c];split_ifs
   · exact AbJ (fun i _=>R9 (a i))
   · linarith
 · intro a Dy
   dsimp [c]
   rw [if_neg (not_le.mpr Dy)]
 · let a0:Fin k→ Fin L:=fun _=>⟨0,AA⟩
   have EB:c a0=1:=by
     dsimp [c,a0]
     have A5:∑_i:Fin k,(0+1)=k:=by simp
     rw [A5,if_pos (by omega)]
     refine Finset.prod_eq_one (fun i _=>?_)
     dsimp [g];rw [if_pos (by omega)];norm_num
   have Fc:(c a0)^2≤∑a:Fin k→ Fin L,(c a)^2:=
     Finset.single_le_sum (f:=fun a=>(c a)^2) (fun a _=>Acp _) (AI a0)
   rw [EB] at Fc
   linarith
 · have Pv:∑a:Fin k→ Fin L,(c a)^2≤ S0^k:=by
     calc ∑a:Fin k→ Fin L,(c a)^2
         ≤∑a:Fin k→ Fin L,∏i:Fin k,(g (a i))^2:=by
             refine Aby (fun a _=>?_)
             dsimp [c];split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2≠0)]
               exact AbJ (fun i _=>Acp _)
       _=∏_i:Fin k,∑b:Fin L,(g b)^2:=by rw [Er]
       _=S0^k:=by simp [F0]
   have Py:∀m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1)≤
       ∑a∈(Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,AA⟩),
         (∑b:Fin L,c (update a m b))^2:=by
     intro m
     let Um:Finset (Fin k→ Fin L):=
       (Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,AA⟩)
     let Sm:Finset (Fin k):=Af.erase m
     have Ha:Sm.card=k-1:=by simp [Sm]
     let W:(Fin k→ Fin L)→ℝ:=fun a=>∏i∈Sm,(g (a i))^2
     have Lm:∀a,0≤ W a:=fun a=>AbJ (fun i _=>Acp _)
     have Qt:∑a∈Um,W a=S0^(k-1):=by
       calc ∑a∈Um,W a
           =∏_i∈Sm,∑b:Fin L,(g b)^2:=J2 AA m (fun _ b=>(g b)^2)
         _=S0^(k-1):=by simp [F0,Ha]
     let Y:(Fin k→ Fin L)→ℕ:=fun a=>∑i∈Sm,((a i).val+1)
     have Hl:∀a∈Um,Y a≤ L-B→
         (∑b:Fin L,c (update a m b))^2=S1^2*W a:=by
       intro a _ hYa
       have Dn:∀b:Fin L,c (update a m b)=
           g b*∏i∈Sm,g (a i):=by
         intro b
         by_cases hb:b.val< B
         · have U7:∑i:Fin k,((update a m b i).val+1)≤ L:=by
             rw [← Finset.add_sum_erase _ _ (AI m)]
             have Al:∑i∈Sm,((update a m b i).val+1)=Y a:=by
               refine Abz rfl (fun i hi=>?_)
               have AG:i≠m:=(CM.mp hi).1
               simp [update_of_ne AG]
             simp only [Function.update_self]
             rw [Al]
             omega
           dsimp [c]
           rw [if_pos U7,← mul_prod_erase _ _ (AI m)]
           simp only [Function.update_self]
           congr 1
           refine AbG rfl (fun i hi=>?_)
           have AG:i≠m:=(CM.mp hi).1
           simp [update_of_ne AG]
         · have LD:g b=0:=by dsimp [g];rw [if_neg hb]
           rw [LD,AcJ]
           dsimp [c]
           split_ifs with A1
           · rw [← mul_prod_erase _ _ (AI m)]
             simp [Function.update_self,LD]
           · rfl
       simp_rw [Dn]
       rw [← AbD,LC,mul_pow,← prod_pow]
     have Pz:S1^2*∑a∈Um.filter (fun a=>Y a≤ L-B),W a≤
         ∑a∈Um,(∑b:Fin L,c (update a m b))^2:=by
       rw [AbE]
       calc ∑a∈Um.filter (fun a=>Y a≤ L-B),S1^2*W a
           =∑a∈Um.filter (fun a=>Y a≤ L-B),
               (∑b:Fin L,c (update a m b))^2:=by
             refine Abz rfl (fun a ha=>?_)
             rw [Abw] at ha
             exact (Hl a ha.1 ha.2).symm
         _≤∑a∈Um,(∑b:Fin L,c (update a m b))^2:=
             Abx (AbR _ _)
               (fun _ _ _=>Acp _)
     have Vt:∑a∈Um,((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a≤
         (k:ℝ)*(B:ℝ)*S0^(k-1):=by
       have QD:∀a,(Y a:ℝ)-((k-1:ℕ):ℝ)*mu=
           ∑i∈Sm,((((a i).val+1:ℕ):ℝ)-mu):=by
         intro a
         dsimp [Y]
         rw [Nat.cast_sum,AbK,AbH,nsmul_eq_mul,Ha]
       simp_rw [QD,sq,Finset.sum_mul_sum,AbD]
       rw [AbC]
       have F3:∀i∈Sm,
           ∑a∈Um,∑j∈Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a≤
           (B:ℝ)*S0^(k-2):=by
         intro i hi
         rw [AbC]
         have Fk:∀j∈Sm,
             ∑a∈Um,
               ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a=
             if j=i then
               (∑b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2)*S0^(k-2)
             else 0:=by
           intro j hj
           by_cases Ff:j=i
           · subst j
             rw [if_pos rfl]
             let w:Fin k→ Fin L→ℝ:=fun r b=>
               if r=i then (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 else (g b)^2
             have DW:∀a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a i).val+1:ℕ):ℝ)-mu)*W a=
                 ∏r∈Sm,w r (a r):=by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r=>(g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r=>w r (a r)) hi]
               have h1:w i (a i)=((((a i).val+1:ℕ):ℝ)-mu)^2*(g (a i))^2:=by simp [w]
               have h2:∏r∈Sm.erase i,w r (a r)=∏r∈Sm.erase i,(g (a r))^2:=by
                 refine AbG rfl (fun r hr=>?_)
                 have AG:r≠i:=(CM.mp hr).1
                 simp [w,AG]
               rw [h1,h2];ring
             simp_rw [DW]
             rw [J2 AA m w]
             rw [← mul_prod_erase Sm _ hi]
             have h1:∑b:Fin L,w i b=
                 ∑b:Fin L,(((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2:=by
               simp only [w,↓reduceIte]
             have h2:∏r∈Sm.erase i,∑b:Fin L,w r b=S0^(k-2):=by
               have Al:∀r∈Sm.erase i,∑b:Fin L,w r b=S0:=by
                 intro r hr
                 have AG:r≠i:=(CM.mp hr).1
                 simp only [w,AG,↓reduceIte,F0]
               rw [AbG rfl Al,AbO]
               have Q8:(Sm.erase i).card=k-2:=by rw [Finset.card_erase_of_mem hi,Ha];omega
               rw [Q8]
             rw [h1,h2]
           · rw [if_neg Ff]
             let w:Fin k→ Fin L→ℝ:=fun r b=>
               if r=i∨r=j then (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 else (g b)^2
             have DW:∀a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a=
                 ∏r∈Sm,w r (a r):=by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r=>(g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r=>w r (a r)) hi]
               have Fe:j∈Sm.erase i:=CM.mpr ⟨Ff,hj⟩
               rw [← mul_prod_erase (Sm.erase i) (fun r=>(g (a r))^2) Fe]
               rw [← mul_prod_erase (Sm.erase i) (fun r=>w r (a r)) Fe]
               have h1:w i (a i)=((((a i).val+1:ℕ):ℝ)-mu)*(g (a i))^2:=by simp [w]
               have h2:w j (a j)=((((a j).val+1:ℕ):ℝ)-mu)*(g (a j))^2:=by simp [w]
               have h3:∏r∈(Sm.erase i).erase j,w r (a r)=
                   ∏r∈(Sm.erase i).erase j,(g (a r))^2:=by
                 refine AbG rfl (fun r hr=>?_)
                 have TI:r≠j:=(CM.mp hr).1
                 have TH:r≠i:=(CM.mp (CM.mp hr).2).1
                 simp [w,TH,TI]
               rw [h1,h2,h3];ring
             simp_rw [DW]
             rw [J2 AA m w]
             refine prod_eq_zero hi ?_
             simp only [w,true_or,↓reduceIte]
             exact R8
         rw [Abz rfl Fk]
         simp only [Finset.sum_ite_eq',hi,↓reduceIte]
         exact Ak Sa (pow_nonneg (by linarith) _)
       calc ∑i∈Sm,∑a∈Um,∑j∈Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a
           ≤∑_i∈Sm,(B:ℝ)*S0^(k-2):=Aby F3
         _=((k-1:ℕ):ℝ)*((B:ℝ)*S0^(k-2)):=by rw [AbH,Ha,nsmul_eq_mul]
         _≤(k:ℝ)*((B:ℝ)*S0^(k-1)):=by
             have SC:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast GR k 1
             have Uj:S0^(k-2)≤ S0^(k-1):=
               pow_le_pow_right₀ Qb (by omega)
             have K5:(0:ℝ)≤(B:ℝ):=Ab8 B
             have Ug:0≤ S0^(k-2):=pow_nonneg (by linarith) (k-2)
             exact Acj SC (Ae Uj K5)
               (Aci K5 Ug) (Ab8 k)
         _=(k:ℝ)*(B:ℝ)*S0^(k-1):=by ring
     have Lu:∑a∈Um.filter (fun a=>¬ Y a≤ L-B),W a≤(1/2:ℝ)*S0^(k-1):=by
       have DU:(0:ℝ)<(k:ℝ):=Ar.mpr F4
       have Pr:(0:ℝ)<(B:ℝ):=Ar.mpr K2
       have LL:0<(k:ℝ)*mu:=Acu DU (by linarith)
       have Tn:((k:ℝ)*mu)^2*∑a∈Um.filter (fun a=>¬ Y a≤ L-B),W a≤
           ∑a∈Um,((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:=by
         rw [AbE]
         calc ∑a∈Um.filter (fun a=>¬ Y a≤ L-B),((k:ℝ)*mu)^2*W a
             ≤∑a∈Um.filter (fun a=>¬ Y a≤ L-B),
                 ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:=by
               refine Aby (fun a ha=>?_)
               rw [Abw] at ha
               have Aai:((L-B:ℕ):ℝ)<(Y a:ℝ):=by exact_mod_cast not_le.mp ha.2
               have BR:(k:ℝ)*mu≤(Y a:ℝ)-((k-1:ℕ):ℝ)*mu:=by
                 have SE:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast GR k 1
                 have B8:((k-1:ℕ):ℝ)*mu≤(k:ℝ)*mu:=
                   Ak SE (by linarith)
                 linarith
               have Cs:((k:ℝ)*mu)^2≤((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2:=by
                 rw [sq,sq]
                 exact mul_self_le_mul_self (le_of_lt LL) BR
               exact Ak Cs (Lm a)
           _≤∑a∈Um,((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:=
               Abx (AbR _ _)
                 (fun a _ _=>Aci (Acp _) (Lm a))
       have Rb:((k:ℝ)*mu)^2*∑a∈Um.filter (fun a=>¬ Y a≤ L-B),W a≤
           (k:ℝ)*(B:ℝ)*S0^(k-1):=Tn.trans Vt
       have LK:(k:ℝ)=4*(B:ℝ):=by rw [LJ];push_cast;ring
       have Bi:(0:ℝ)<((k:ℝ)*mu)^2:=sq_pos_of_pos LL
       have F7:(k:ℝ)*(B:ℝ)≤(1/2:ℝ)*((k:ℝ)*mu)^2:=by
         have Tv:1≤ mu^2:=by rw [sq];exact one_le_mul_of_one_le_of_one_le L1 L1
         have F5:(k:ℝ)*(B:ℝ)=(1/4:ℝ)*(k:ℝ)^2:=by rw [LK];ring
         have h1:(1/4:ℝ)*(k:ℝ)^2≤(1/2:ℝ)*(k:ℝ)^2:=by
           have:=Acp (k:ℝ);linarith
         have h2:(1/2:ℝ)*(k:ℝ)^2≤(1/2:ℝ)*((k:ℝ)*mu)^2:=by
           rw [mul_pow]
           have h3:(k:ℝ)^2*1≤(k:ℝ)^2*mu^2:=
             Ae Tv (Acp _)
           linarith
         linarith
       have Rc:((k:ℝ)*mu)^2*∑a∈Um.filter (fun a=>¬ Y a≤ L-B),W a≤
           ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):=by
         calc ((k:ℝ)*mu)^2*∑a∈Um.filter (fun a=>¬ Y a≤ L-B),W a
             ≤(k:ℝ)*(B:ℝ)*S0^(k-1):=Rb
           _≤(1/2:ℝ)*((k:ℝ)*mu)^2*S0^(k-1):=
               Ak F7 (pow_nonneg (by linarith) _)
           _=((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):=by ring
       exact le_of_mul_le_mul_left Rc Bi
     have CW:∑a∈Um.filter (fun a=>Y a≤ L-B),W a +
         ∑a∈Um.filter (fun a=>¬ Y a≤ L-B),W a=S0^(k-1):=by
       rw [Finset.sum_filter_add_sum_filter_not,Qt]
     have Sc:(1/2:ℝ)*S0^(k-1)≤
         ∑a∈Um.filter (fun a=>Y a≤ L-B),W a:=by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         =S1^2*((1/2:ℝ)*S0^(k-1)):=by ring
       _≤ S1^2*∑a∈Um.filter (fun a=>Y a≤ L-B),W a:=
           Ae Sc (Acp S1)
       _≤∑a∈Um,(∑b:Fin L,c (update a m b))^2:=Pz
   have U6:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))≤
       ∑m:Fin k,
         ∑a∈(Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,AA⟩),
           (∑b:Fin L,c (update a m b))^2:=by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         =∑_m:Fin k,((1/2:ℝ)*S1^2*S0^(k-1)):=by rw [AbH,AbT,Fintype.card_fin,nsmul_eq_mul]
       _≤_:=Aby (fun m _=>Py m)
   have Qd:S0^k=S0*S0^(k-1):=by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ,AcE]
   have Z6:M_target*(∑a:Fin k→ Fin L,(c a)^2)≤(max M_target 0)*S0^k:=by
     have Pw:0≤∑a:Fin k→ Fin L,(c a)^2:=
       AbA (fun a _=>Acp _)
     calc M_target*(∑a:Fin k→ Fin L,(c a)^2)
         ≤(max M_target 0)*(∑a:Fin k→ Fin L,(c a)^2):=
           Ak (Act _ _) Pw
       _≤(max M_target 0)*S0^k:=
           Ae Pv (Acs _ _)
   have LY:(max M_target 0)*S0^k<
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):=by
     have PM:(0:ℝ)<(L:ℝ):=Ar.mpr AA
     rw [one_div_mul_eq_div,lt_div_iff₀' PM]
     have Qe:0< S0^(k-1):=pow_pos (by linarith) (k-1)
     have DU:(0:ℝ)<(k:ℝ):=Ar.mpr F4
     have Fb:0<(k:ℝ)*mu*S0*S0^(k-1):=
       Acu (Acu (Acu DU (by linarith)) (by linarith)) Qe
     have SD:(L:ℝ)*((max M_target 0)*S0^k)<
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤(4*(k:ℝ)*mu)*((max M_target 0)*S0^k):=
             Ak PK
               (Aci (Acs _ _) (pow_nonneg (by linarith) k))
         _=((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):=by rw [Qd];ring
         _<((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1):=
             mul_lt_mul_of_pos_left (by linarith) Fb
         _=(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by rw [Ip];ring
     exact SD
   have Aad:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)))≤
       (1/(L:ℝ))*∑m:Fin k,
         ∑a∈(Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,AA⟩),
           (∑b:Fin L,c (update a m b))^2:=
     Ae U6 (one_div_nonneg.mpr (Ab8 L))
   linarith
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
def BN:ArithmeticFunction ℝ:=
 ⟨fun n=>(n:ℝ)⁻¹,by simp⟩
lemma MW (a b:ℕ):
   BN (a*b)=BN a*BN b:=by
 change ((↑(a*b):ℝ))⁻¹=(a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [Acf,mul_inv]
lemma XM:BN.IsMultiplicative:=
 ⟨by simp [BN],fun {_ _} _=>MW _ _⟩
lemma XO (f g:ArithmeticFunction ℝ):
   (f*g).pmul BN=f.pmul BN*g.pmul BN:=by
 ext n
 simp only [pmul_apply,mul_apply,AbD]
 refine Abz rfl (fun x hx=>?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1,MW]
 ring
def Bo (W:ℕ):ArithmeticFunction ℝ:=by
 classical
 exact ⟨fun n=>if Squarefree n∧n.Coprime W then ((n.totient:ℝ))⁻¹ else 0,by simp⟩
lemma Ke (W:ℕ):(Bo W).IsMultiplicative:=by
 classical
 refine ⟨by simp [Bo],?_⟩
 intro a b Bb
 change (if Squarefree (a*b)∧(a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0)=
   (if Squarefree a∧a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b∧b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b)∧(a*b).Coprime W)↔
     (Squarefree a∧a.Coprime W)∧(Squarefree b∧b.Coprime W):=by
   rw [Nat.squarefree_mul Bb,Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul Bb,Acf,mul_inv]
 by_cases ha:Squarefree a∧a.Coprime W
 · by_cases hb:Squarefree b∧b.Coprime W
   · rw [if_pos (hc.mpr ⟨ha,hb⟩),if_pos ha,if_pos hb]
   · rw [if_neg (fun h=>hb (hc.mp h).2),if_pos ha,if_neg hb,AcI]
 · rw [if_neg (fun h=>ha (hc.mp h).1),if_neg ha,AcJ]
def Cc (W:ℕ):ArithmeticFunction ℝ:=
 ((μ:ArithmeticFunction ℝ).pmul BN)*Bo W
lemma HI (W:ℕ):(Cc W).IsMultiplicative:=
 (isMultiplicative_moebius.intCast.pmul XM).mul (Ke W)
lemma WK (W:ℕ):
   Cc W*BN=Bo W:=by
 have VJ:(ζ:ArithmeticFunction ℝ).pmul BN=BN:=zeta_pmul _
 have DB:(1:ArithmeticFunction ℝ).pmul BN=1:=by
   ext n
   rw [pmul_apply]
   by_cases hn:n=1<;> simp [hn,one_apply,BN]
 have I0:(μ:ArithmeticFunction ℝ).pmul BN*BN=1:=by
   calc
     _=(μ:ArithmeticFunction ℝ).pmul BN*(ζ:ArithmeticFunction ℝ).pmul BN:=by rw [VJ]
     _=1:=by rw [← XO,coe_moebius_mul_coe_zeta,DB]
 rw [Cc,mul_right_comm,I0,AcG]
lemma OA (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (IT:f 1=1) (hf:∀j:ℕ,2≤ j→ f (p^j)=0):
   (f*g) (p^(k+1))=g (p^(k+1))+f p*g (p^k):=by
 rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b=>f a*g b),Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ',Finset.sum_range_succ']
 simp only [pow_zero,IT,AcG,Nat.div_one,AcK]
 have Bd:∑j∈Ag k,f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1))=0:=by
   exact AbS (fun j _=>by rw [hf _ (by omega),AcJ])
 rw [Bd,AcK,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma JZ (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ):
   Cc W (p^(k+1))=
     Bo W (p^(k+1))-BN p*Bo W (p^k):=by
 unfold Cc
 rw [OA _ _ hp k]
 · rw [pmul_apply,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
   ring
 · rw [pmul_apply]
   simp [BN]
 · intro j hj
   rw [pmul_apply,intCoe_apply,moebius_apply_prime_pow hp (by omega),if_neg (by omega),
     Int.cast_zero,AcJ]
lemma Yx (W:ℕ):Bo W 1=1:=
 (Ke W).1
lemma Kf (W:ℕ) {p:ℕ} (hp:p.Prime):
   Bo W p=if p∣W then 0 else ((p:ℝ)-1)⁻¹:=by
 classical
 unfold Bo
 change (if Squarefree p∧p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0)=_
 rw [Nat.totient_prime hp,Ev hp.one_le,Acg]
 by_cases h:p∣W
 · simp only [if_pos h,if_neg (fun hc:Squarefree p∧p.Coprime W=>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h,if_pos ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]
lemma Kg (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2≤ k):
   Bo W (p^k)=0:=by
 have UP:¬ Squarefree (p^k):=by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h=>by omega
 simp [Bo,UP]
lemma JY (W:ℕ) {p:ℕ} (hp:p.Prime):
   Cc W p=
     if p∣W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 have h:=JZ W hp 0
 simp only [pow_zero,AcK,pow_one] at h
 rw [h,Yx,AcH,Kf W hp]
 change (if p∣W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹=_
 by_cases hd:p∣W
 · simp [hd]
 · rw [if_neg hd,if_neg hd]
   have Ao:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
   have ha:(p:ℝ)≠0:=by linarith
   have hb:(p:ℝ)-1≠0:=by linarith
   field_simp
   ring
lemma J0 (W:ℕ) {p:ℕ} (hp:p.Prime):
   Cc W (p^2)=
     if p∣W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 rw [show (2:ℕ)=1+1 by rfl,JZ W hp,
   Kg W hp (by decide),pow_one,Kf W hp]
 change 0-(p:ℝ)⁻¹*(if p∣W then 0 else ((p:ℝ)-1)⁻¹)=_
 by_cases hd:p∣W<;> simp [hd,AcE]
lemma MJ (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3≤ k):Cc W (p^k)=0:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 rw [JZ W hp,Kg W hp (by omega),
   Kg W hp (by omega),AcI,AcN]
lemma Kl {f:ℕ→ℝ} {p:ℕ}
   (hf:∀k,3≤ k→ f (p^k)=0):
   Summable (fun k:ℕ=>f (p^k))∧
   (∑' k:ℕ,f (p^k))=f 1+f p+f (p^2):=by
 have Bd:∀k∉Ag 3,f (p^k)=0:=
   fun k hk=>hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero Bd,?_⟩
 rw [tsum_eq_sum Bd]
 simp [AbU]
lemma MG (W:ℕ) {p:ℕ} (hp:p.Prime):
   (∑' k:ℕ,Cc W (p^k))=
     if p∣W then 1-(p:ℝ)⁻¹ else 1:=by
 rw [(Kl (fun _ hk=>MJ W hp hk)).2,
   (HI W).1,JY W hp,J0 W hp]
 by_cases hd:p∣W<;> simp [hd,sub_eq_add_neg]
lemma YW {f:ℕ→ℝ} (R7:f 0=0) (IT:f 1=1)
   (hf:∀n,0≤ f n) (B8:∀{m n},m.Coprime n→ f (m*n)=f m*f n)
   {b:ℕ→ℝ} (hb:∀n,0≤ b n) (Q3:Summable b)
   (hs:∀p:ℕ,p.Prime→ Summable (fun k:ℕ=>f (p^k)))
   (A1:∀p:ℕ,p.Prime→(∑' k:ℕ,f (p^k))≤1+b p):
   Summable f:=by
 classical
 refine summable_of_sum_range_le hf (c:=Real.exp (∑' p,b p)) fun N=>?_
 obtain ⟨UW,A5⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   IT (fun {m n} h=>B8 h) (fun {p} hp=>by simpa only [AL,Acl (hf _)] using hs p hp) N
 have AB:Summable (fun n:N.smoothNumbers=>f n):=UW.of_norm
 let S:=(Ag N).erase 0
 let e:{n // n∈S} ↪ N.smoothNumbers:=
   ⟨fun n=>⟨n,Nat.mem_smoothNumbers_of_lt
     (CO (CM.mp n.2).1)
     (AE.mp (Finset.mem_of_mem_erase n.2))⟩,
     fun _ _ h=>Subtype.ext (congrArg (fun z:N.smoothNumbers=>(z:ℕ)) h)⟩
 have hS:∑n∈S,f n=∑n∈S.attach.map e,f n:=by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑n∈Ag N,f n=∑n∈S,f n:=by
   change _=∑n∈(Ag N).erase 0,f n
   by_cases hN:0∈Ag N
   · rw [← Finset.sum_erase_add _ f hN,R7,AcL]
   · rw [erase_eq_of_notMem hN]
 rw [he,hS]
 calc
   ∑n∈S.attach.map e,f n≤∑' n:N.smoothNumbers,f n:=
     AB.sum_le_tsum _ (fun n _=>hf n)
   _=∏p∈N.primesBelow,∑' k:ℕ,f (p^k):=A5.tsum_eq
   _≤∏p∈N.primesBelow,Real.exp (b p):=by
     refine AbQ (fun p _=>tsum_nonneg (fun _=>hf _)) (fun p hp=>?_)
     exact (A1 p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [AcM] using Real.add_one_le_exp (b p))
   _=Real.exp (∑p∈N.primesBelow,b p):=by rw [Real.exp_sum]
   _≤ Real.exp (∑' p,b p):=exp_le_exp.mpr (Q3.sum_le_tsum _ fun p _=>hb p)
def BP (W n:ℕ):ℝ:=
 |Cc W n| *(n:ℝ)^(1/4:ℝ)
lemma Zy (W n:ℕ):0≤ BP W n:=
 Aci (Acm _) (AbX (Ab8 n) _)
lemma Nu (W:ℕ):BP W 1=1:=by simp [BP,(HI W).1]
lemma Zx (W:ℕ) {a b:ℕ} (h:a.Coprime b):
   BP W (a*b)=BP W a*BP W b:=by
 rw [BP,BP,BP,
   (HI W).2 h,abs_mul,Acf,
   mul_rpow (Ab8 a) (Ab8 b)]
 ring
lemma Nv (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3≤ k):
   BP W (p^k)=0:=by
 simp [BP,MJ W hp hk]
lemma Zw {W:ℕ} (hW:0< W) {p:ℕ} (hp:p.Prime):
   (∑' k:ℕ,BP W (p^k))≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
 rw [(Kl (fun _ hk=>Nv W hp hk)).2,
   Nu]
 have Gk:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have BS:(0:ℝ)< p:=by linarith
 have EK:(1:ℝ)≤ p:=by linarith
 have ha:(0:ℝ)< p-1:=by linarith
 have AO:(p:ℝ)^(1/4:ℝ)≤(p:ℝ)^(1/2:ℝ):=
   AbV EK (by norm_num)
 have Cs:(((p^2:ℕ):ℝ))^(1/4:ℝ)=(p:ℝ)^(1/2:ℝ):=by
   rw [cast_pow,← AbY,← Ab6 BS.le]
   norm_num
 have C8:0≤(p:ℝ)^(-3/2:ℝ):=AbX BS.le _
 by_cases hd:p∣W
 · simp only [BP,JY W hp,J0 W hp,
     if_pos hd,abs_neg,abs_of_pos (inv_pos.mpr BS),abs_zero,AcJ,AcL]
   have Gl:(p:ℝ)≤ W:=by exact_mod_cast CK hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
     conv_lhs=>rw [← Real.rpow_neg_one,← Ab5 BS]
     rw [show (-1:ℝ)+1/2=1+-3/2 by norm_num,Ab5 BS,Ab3]
   have h:=(Ae AO (inv_nonneg.mpr BS.le)).trans
     (he.trans_le (Ak (Gl.trans (Acs (4:ℝ) _)) C8))
   linarith
 · rw [show BP W p=
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [BP,JY W hp,if_neg hd,
       abs_of_pos (inv_pos.mpr (Acu BS ha))]]
   rw [show BP W (p^2)=
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [BP,J0 W hp,if_neg hd,abs_neg,
       abs_of_pos (inv_pos.mpr (Acu BS ha)),Cs]]
   have Bi:((p:ℝ)*((p:ℝ)-1))⁻¹≤2*((p:ℝ)^2)⁻¹:=by
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (Acu BS ha) (sq_pos_of_pos BS)]
     nlinarith [Aci BS.le (show 0≤(p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)^(-3/2:ℝ):=by
     rw [← AbY,← Ab4 BS.le,← Ab5 BS]
     norm_num
   have key:=Ak Bi (AbX BS.le (1/2:ℝ))
   rw [AcF,he] at key
   have Cj:=Ae AO (inv_nonneg.mpr (Aci BS.le ha.le))
   have AaU:=Ak (Act (4:ℝ) (W:ℝ)) C8
   linarith
lemma Zz {W:ℕ} (hW:0< W):
   Summable (BP W):=by
 apply YW (by simp [BP]) (Nu W)
   (Zy W) (fun h=>Zx W h)
   (b:=fun p:ℕ=>max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n=>Aci (Acz (by norm_num) (Act _ _))
     (AbX (Ab8 n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp=>(Kl
     (fun _ hk=>Nv W hp hk)).1
 · exact fun _ hp=>Zw hW hp
lemma MH {W:ℕ} (hW:0< W):
   Summable (fun n:ℕ=>|Cc W n| *(1+Aa n)):=by
 refine ((Zz hW).mul_left 5).of_nonneg_of_le
   (fun n=>Aci (Acm _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n=0
 · subst n
   simp [BP]
 have Ef:(1:ℝ)≤ n:=by exact_mod_cast GH.mpr hn
 have hr:=AbV Ef (show (0:ℝ)≤1/4 by norm_num)
 rw [Ab2] at hr
 have hl:=Real.log_natCast_le_rpow_div n (show (0:ℝ)<1/4 by norm_num)
 unfold BP
 rw [mul_left_comm]
 exact Ae (by linarith) (Acm _)
lemma MI {W:ℕ} (hW:0< W):
   Summable (fun n:ℕ=>‖Cc W n‖):=by
 refine (MH hW).of_nonneg_of_le (fun n=>Acn _) (fun n=>?_)
 rw [AL]
 conv_lhs=>rw [← AcH |Cc W n|]
 exact Ae (by linarith [log_natCast_nonneg n]) (Acm _)
lemma WN {W:ℕ} (hW:0< W):
   ∏p∈W.primeFactors,(1-(p:ℝ)⁻¹)=(W.totient:ℝ)/W:=by
 have Bu:(0:ℝ)< ∏p∈W.primeFactors,(p:ℝ):=
   AbL (fun p hp=>Ar.mpr (Nat.pos_of_mem_primeFactors hp))
 have Dx:(W.totient:ℝ)*(∏p∈W.primeFactors,(p:ℝ))=
     W*∏p∈W.primeFactors,((p-1:ℕ):ℝ):=by
   rw [← cast_prod,← cast_prod,← Acf,← Acf,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏p∈W.primeFactors,(1-(p:ℝ)⁻¹)=
       ∏p∈W.primeFactors,((p-1:ℕ):ℝ)/(p:ℝ):=by
     refine AbG rfl (fun p hp=>?_)
     rw [Ev (Ab9 hp).one_le,Acg]
     have BS:(p:ℝ)≠0:=cast_ne_zero.mpr (Ab9 hp).ne_zero
     field_simp
   _=(W.totient:ℝ)/W:=by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff Bu.ne' (cast_ne_zero.mpr hW.ne')).mpr (by linarith only [Dx])
open Filter
open scoped Topology
lemma WL {W:ℕ} (hW:0< W):
   (∑' n:ℕ,Cc W n)=(W.totient:ℝ)/W:=by
 have ht:=(HI W).eulerProduct (MI hW)
 have he:(fun N:ℕ=>∏p∈N.primesBelow,∑' k:ℕ,Cc W (p^k))
     =ᶠ[atTop] (fun _=>(W.totient:ℝ)/W):=by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← WN hW]
   have AB:W.primeFactors⊆N.primesBelow:=by
     intro p hp
     obtain ⟨AK,hd,_⟩:=Aca.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(CK hW hd).trans_lt hN,AK⟩
   calc
     ∏p∈N.primesBelow,∑' k:ℕ,Cc W (p^k)=
         ∏p∈W.primeFactors,∑' k:ℕ,Cc W (p^k):=by
       symm
       refine Finset.prod_subset AB (fun p hp Gl=>?_)
       have AK:=Nat.prime_of_mem_primesBelow hp
       rw [MG W AK,
         if_neg (fun hd=>Gl (Aca.mpr ⟨AK,hd,hW.ne'⟩))]
     _=_:=AbG rfl (fun p hp=>by
       obtain ⟨AK,hd,_⟩:=Aca.mp hp
       rw [MG W AK,if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
lemma QR (N:ℕ):
   ∑n∈Ah 0 N,BN n=(harmonic N:ℝ):=by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 rfl
lemma QP {x:ℝ} (hx:1≤ x) {n:ℕ} (hn:0< n):
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-Aa x|≤1+Aa n:=by
 have Bq:(0:ℝ)< n:=Ar.mpr hn
 by_cases h:1≤ x/(n:ℝ)
 · have Bt:=log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have B3:=harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x≠0 by positivity) Bq.ne'] at Bt B3
   rw [abs_le]
   constructor<;> linarith [log_natCast_nonneg n]
 · have B1:x/(n:ℝ)<1:=AcP h
   have DT:⌊x/(n:ℝ)⌋₊ =0:=Nat.floor_eq_zero.mpr B1
   have A1:x≤(n:ℝ):=by
     have:=(div_lt_iff₀ Bq).mp B1
     linarith
   simp only [DT,harmonic_zero,Rat.cast_zero,zero_sub,abs_neg]
   rw [Acl (Db hx)]
   linarith [Ab0 (by positivity:0< x) A1]
lemma Nh {W:ℕ} (hW:0< W):
   ∃C:ℝ,∀x:ℝ,1≤ x→
     |(∑d∈Ah 0 ⌊x⌋₊,Bo W d) -
       (W.totient:ℝ)/W*Aa x|≤ C:=by
 let g:=Cc W
 have hg:=MH hW
 refine ⟨∑' n:ℕ,|g n| *(1+Aa n),fun x hx=>?_⟩
 let F:ℕ→ℝ:=fun n=>g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀n∉Ah 0 ⌊x⌋₊,F n=0:=by
   intro n hn
   by_cases Gj:n=0
   · simp [F,g,Gj]
   · have Dy:⌊x⌋₊ < n:=by
       have:=CO Gj
       simp only [Ax] at hn
       omega
     have BK:=(Nat.floor_lt (by positivity:0≤ x)).mp Dy
     have B1:x/(n:ℝ)<1:=by
       rw [div_lt_iff₀ (Ar.mpr (CO Gj)),AcG]
       exact BK
     simp [F,Nat.floor_eq_zero.mpr B1]
 have he:(∑d∈Ah 0 ⌊x⌋₊,Bo W d)=∑' n,F n:=by
   rw [tsum_eq_sum hz,← WK W,sum_Ioc_mul_eq_sum_sum]
   refine Abz rfl (fun n _=>?_)
   change _=g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [QR,Nat.floor_div_natCast]
 have A5:=(MI hW).of_norm.mul_right (Aa x)
 rw [he,← WL hW,← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub A5]
 have C9:∀n:ℕ,
     ‖F n-g n*Aa x‖≤|g n| *(1+Aa n):=by
   intro n
   rw [AL]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*Aa x|≤_
   rw [← mul_sub,abs_mul]
   by_cases hn:n=0
   · simp [g,hn]
   exact Ae (QP hx (CO hn)) (Acm _)
 have hn:=hg.of_nonneg_of_le (fun n=>Acn _) C9
 rw [← AL]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum C9 hg)
lemma Oe {N d:ℕ} (hd:0< d) (Rt:d≤ N):
   (N:ℝ)/(d:ℝ)≤2*((N/d:ℕ):ℝ):=by
 have Eb:(0:ℝ)< d:=Ar.mpr hd
 rw [Acq Eb]
 have hq:1≤ N/d:=(GD hd).mpr (by simpa using Rt)
 have B2:d≤ N/d*d:=by simpa using Nat.mul_le_mul_right d hq
 have DV:=Eo N hd
 have Lx:=FG N d
 have A1:N≤2*(N/d*d):=by
   rw [AcE d (N/d)] at Lx
   omega
 exact_mod_cast (show N≤2*(N/d)*d by rwa [AcF])
lemma YQ (N:ℕ) (hN:0< N):
   ∑p∈(Ah 0 N).filter Nat.Prime,Aa p/(p:ℝ)≤2*Aa N:=by
 classical
 have he:∑d∈Ah 0 N,vonMangoldt d*((N/d:ℕ):ℝ)=
     ∑n∈Ah 0 N,Aa n:=by
   rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
   rfl
 have PP:(0:ℝ)< N:=Ar.mpr hN
 apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ PP
 rw [AbE]
 calc
   ∑p∈(Ah 0 N).filter Nat.Prime,(N:ℝ)*(Aa p/(p:ℝ))≤
       ∑d∈Ah 0 N,2*(vonMangoldt d*((N/d:ℕ):ℝ)):=by
     refine (Aby (fun p hp=>?_)).trans
       (Abx (AbR _ _) (fun d _ _=>
         Aci (by norm_num) (Aci vonMangoldt_nonneg (Ab8 _))))
     obtain ⟨Fl,A4⟩:=Abw.mp hp
     rw [← mul_div_assoc,AcE (N:ℝ),mul_div_assoc,← vonMangoldt_apply_prime A4]
     have h:=Ae
       (Oe A4.pos (Ax.mp Fl).2) (vonMangoldt_nonneg (n:=p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _=2*∑n∈Ah 0 N,Aa n:=by rw [← AbE,he]
   _≤(N:ℝ)*(2*Aa N):=by
     have h:=Aby (s:=Ah 0 N) (g:=fun _=>Aa N)
       (fun n hn=>Ab0 (Ar.mpr (Ax.mp hn).1)
         (Acd.mpr (Ax.mp hn).2))
     simp only [AbH,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at h
     linarith
lemma WS {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι→ℝ) (hw:∀i∈S,0≤ w i):
   ∑t∈S.powerset,(∏i∈t,w i)*(∑i∈t,L i)=
     (∏i∈S,(1+w i))*∑i∈S,w i*L i/(1+w i):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | insert a S ha ih=>
   rw [Finset.sum_powerset_insert ha,prod_insert ha,sum_insert ha]
   have Sr:∀t∈S.powerset,
       (∏i∈insert a t,w i)*(∑i∈insert a t,L i)=
         w a*((∏i∈t,w i)*(∑i∈t,L i))+w a*L a*(∏i∈t,w i):=by
     intro t ht
     have Ls:a∉t:=fun h=>ha (AbM.mp ht h)
     rw [prod_insert Ls,sum_insert Ls]
     ring
   rw [Abz rfl Sr,AbF,← AbE,← AbE,
     ih (fun i hi=>hw i (GF hi)),← prod_one_add]
   have hn:1+w a≠0:=by linarith [hw a (Fv a S)]
   have Q7:(1+w a)*(w a*L a/(1+w a))=w a*L a:=by field_simp
   conv_rhs=>
     rw [AcE (1+w a) (∏i∈S,(1+w i)),AcF,mul_add,Q7]
   ring
lemma Nd {W:ℕ} {s:Finset ℕ}
   (A4:∀p∈s,p.Prime) (hW:∀p∈s,¬ p∣W):
   Bo W (∏p∈s,p)=∏p∈s,((p:ℝ)-1)⁻¹:=by
 rw [(Ke W).map_prod_of_prime s A4]
 exact AbG rfl (fun p hp=>by rw [Kf W (A4 p hp),if_neg (hW p hp)])
lemma YT {W:ℕ} {T:Finset ℕ}
   (hp:∀p∈T,p.Prime) (hc:∀p∈T,¬ p∣W) {x:ℝ}:
   ∑s∈T.powerset.filter (fun s:Finset ℕ=>(∏p∈s,(p:ℝ))≤ x),
       ∏p∈s,((p:ℝ)-1)⁻¹≤
     ∑d∈Ah 0 ⌊x⌋₊,Bo W d:=by
 classical
 let S:=T.powerset.filter (fun s:Finset ℕ=>(∏p∈s,(p:ℝ))≤ x)
 let g:Finset ℕ→ℕ:=fun s=>∏p∈s,p
 have A4:∀s∈S,∀p∈s,p.Prime:=
   fun s hs p hps=>hp p (AbM.mp (Abw.mp hs).1 hps)
 have hg:Set.InjOn g S:=by
   intro s hs t ht he
   simpa only [g,primeFactors_prod (A4 s hs),primeFactors_prod (A4 t ht)]
     using congrArg Nat.primeFactors he
 have AB:S.image g⊆Ah 0 ⌊x⌋₊:=by
   intro a ha
   rcases D2.mp ha with ⟨s,hs,rfl⟩
   refine Ax.mpr ⟨AbL (fun p hp=>(A4 s hs p hp).pos),Ace ?_⟩
   rw [show g s=∏p∈s,p from rfl,cast_prod]
   exact (Abw.mp hs).2
 calc
   _=∑s∈S,Bo W (g s):=by
     refine Abz rfl (fun s hs=>?_)
     exact (Nd (A4 s hs) (fun p hp=>
       hc p (AbM.mp (Abw.mp hs).1 hp))).symm
   _=∑a∈S.image g,Bo W a:=(sum_image hg).symm
   _≤_:=Abx AB (fun n _ _=>by
     change 0≤ if Squarefree n∧n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split<;> positivity)
lemma Nc {W:ℕ} (hW:0< W):
   ∃C:ℝ,∀R:ℝ,2≤ R→
     ∏p∈((Ah 0 ⌊R⌋₊).filter fun p=>p.Prime∧¬ p∣W),
         (1+((p:ℝ)-1)⁻¹)≤
       8*((W.totient:ℝ)/W)*Aa R+C:=by
 classical
 obtain ⟨C,hC⟩:=Nh hW
 refine ⟨2*C,fun R hR=>?_⟩
 let T:=(Ah 0 ⌊R⌋₊).filter fun p=>p.Prime∧¬ p∣W
 let w:ℕ→ℝ:=fun p=>((p:ℝ)-1)⁻¹
 let A:=∏p∈T,(1+w p)
 let weight:Finset ℕ→ℝ:=fun s=>∏p∈s,w p
 let value:Finset ℕ→ℝ:=fun s=>∏p∈s,(p:ℝ)
 have hp:∀p∈T,p.Prime:=fun p hp=>(Abw.mp hp).2.1
 have hc:∀p∈T,¬ p∣W:=fun p hp=>(Abw.mp hp).2.2
 have hw:∀p∈T,0≤ w p:=by
   intro p h
   have h':(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
   exact inv_nonneg.mpr (by linarith)
 have hA:0≤ A:=AbJ (fun p h=>by linarith [hw p h])
 have Pn:∑s∈T.powerset,weight s=A:=(prod_one_add T).symm
 have hm:∑s∈T.powerset,weight s*Aa (value s)=
     A*∑p∈T,Aa p/(p:ℝ):=by
   calc
     _=∑s∈T.powerset,weight s*(∑p∈s,Aa p):=by
       refine Abz rfl (fun s hs=>?_)
       rw [Real.log_prod (fun p h=>cast_ne_zero.mpr
         (hp p (AbM.mp hs h)).ne_zero)]
     _=A*∑p∈T,w p*Aa p/(1+w p):=
       WS T w (fun p=>Aa p) hw
     _=_:=by
       congr 1
       refine Abz rfl (fun p h=>?_)
       have h2:(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*Aa p/(1+((p:ℝ)-1)⁻¹)=_
       have he:1+((p:ℝ)-1)⁻¹=p/((p:ℝ)-1):=by
         field_simp [show (p:ℝ)-1≠0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
 have Bk:0< Aa R:=Dq (by linarith)
 have Uk:∑p∈T,Aa p/(p:ℝ)≤2*Aa R:=by
   have Lc:1≤⌊R⌋₊:=Ace (by norm_num;linarith)
   have hs:T⊆(Ah 0 ⌊R⌋₊).filter Nat.Prime:=
     fun p h=>Abw.mpr ⟨mem_of_mem_filter p h,hp p h⟩
   exact (Abx hs (fun p _ _=>
     Acw (log_natCast_nonneg p) (Ab8 _))).trans
     ((YQ ⌊R⌋₊ Lc).trans (Ae
       (Ab0 (Ar.mpr Lc) (Ach (by linarith))) (by norm_num)))
 let bad:=T.powerset.filter (fun s=>¬ value s≤ R^4)
 have Lu:∑s∈bad,weight s≤ A/2:=by
   have hh:(4*Aa R)*∑s∈bad,weight s≤ A*(2*Aa R):=by
     rw [AbE]
     calc
       _≤∑s∈bad,weight s*Aa (value s):=by
         refine Aby (fun s hs=>?_)
         obtain ⟨hS,BK⟩:=Abw.mp hs
         have S9:=AcP BK
         have AO:0< R^(4:ℕ):=by positivity
         have A1:=Ab0 AO S9.le
         rw [D0] at A1
         rw [AcE (4*Aa R)]
         exact Ae A1
           (AbJ (fun p hp=>hw p (AbM.mp hS hp)))
       _≤∑s∈T.powerset,weight s*Aa (value s):=by
         refine Abx (AbR _ _) (fun s hs _=>?_)
         have Ma:=AbM.mp hs
         refine Aci (AbJ (fun p hp=>hw p (Ma hp))) (Db ?_)
         exact Finset.one_le_prod (fun p h=>by exact_mod_cast (hp p (Ma h)).one_le)
       _≤_:=hm.trans_le (Ae Uk hA)
   apply le_of_mul_le_mul_left (a:=4*Aa R) _ (by positivity)
   calc _≤_:=hh
        _=_:=by ring
 have CW:(∑s∈T.powerset.filter (fun s=>value s≤ R^4),weight s) +
     (∑s∈bad,weight s)=A:=by
   rw [show bad=T.powerset.filter (fun s=>¬ value s≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not,Pn]
 have AO:(1:ℝ)≤ R^(4:ℕ):=one_le_pow₀ (by linarith)
 have Cj:=YT (W:=W) (x:=R^4) hp hc
 change (∑s∈T.powerset.filter (fun s=>value s≤ R^4),weight s)≤_ at Cj
 have Fi:=(abs_le.mp (hC (R^(4:ℕ)) AO)).2
 rw [D0] at Fi
 change A≤_
 linarith only [Lu,CW,Cj,Fi]
lemma NG {ι:Type*} (s:Finset ι) (f g:ι→ℝ):
   |(∏i∈s,f i)-∏i∈s,g i|≤
     (∏i∈s,(|g i|+|f i-g i|))-∏i∈s,|g i|:=by
 classical
 induction s using Finset.induction with
 | empty=>simp
 | insert a s ha ih=>
   rw [prod_insert ha,prod_insert ha,prod_insert ha,prod_insert ha]
   let D:=(∏i∈s,(|g i|+|f i-g i|))-∏i∈s,|g i|
   have hD:0≤ D:=(Acm _).trans ih
   have Iu:|f a|≤|g a|+|f a-g a|:=by
     have h:=abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a)=f a by ring] at h
   have Q6:f a*(∏i∈s,f i)-g a*(∏i∈s,g i)=
       f a*((∏i∈s,f i)-∏i∈s,g i)+(f a-g a)*(∏i∈s,g i):=by ring
   rw [Q6]
   calc
     _≤|f a*((∏i∈s,f i)-∏i∈s,g i)| +
         |(f a-g a)*(∏i∈s,g i)|:=abs_add_le _ _
     _≤(|g a|+|f a-g a|)*D+|f a-g a| *(∏i∈s,|g i|):=by
       rw [abs_mul,abs_mul,Finset.abs_prod]
       exact Ack (Acj Iu ih (Acm _) (Acy (Acm _) (Acm _))) le_rfl
     _=_:=by unfold D;ring
lemma Xt {ι:Type*} (s:Finset ι) (b δ:ι→ℝ)
   (hb:∀i∈s,1≤ b i) (Aw:∀i∈s,0≤δ i):
   (∏i∈s,(b i+δ i))-∏i∈s,b i≤
     (∏i∈s,b i)*(Real.exp (∑i∈s,δ i)-1):=by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub,AcH,sub_add_cancel,Real.exp_sum,← AbN]
 refine AbQ (fun i hi=>by linarith [hb i hi,Aw i hi]) (fun i hi=>?_)
 calc
   b i+δ i≤ b i*(1+δ i):=by nlinarith [Aci (AcB.mpr (hb i hi)) (Aw i hi)]
   _≤ b i*Real.exp (δ i):=Ae
     (by simpa [AcM] using Real.add_one_le_exp (δ i)) (by linarith [hb i hi])
lemma Ku {ι:Type*} [Fintype ι] [DecidableEq ι]
   {α:ι→ Type*} [∀i,Fintype (α i)] (f g:∀i,α i→ℝ)
   (w:(∀i,α i)→ℝ) (C:ℝ) (Ic:0≤ C) (hC:∀a,|w a|≤ C)
   (b δ:ι→ℝ) (hb:∀i,b i=∑a:α i,|g i a|)
   (Aw:∀i,δ i=∑a:α i,|f i a-g i a|) (BJ:∀i,1≤ b i):
   |(∑a:∀i,α i,w a*∏i,f i (a i)) -
     ∑a:∀i,α i,w a*∏i,g i (a i)|≤
     C*(∏i,b i)*(Real.exp (∑i,δ i)-1):=by
 classical
 let u:(∀i,α i)→ℝ:=fun a=>
   (∏i,(|g i (a i)|+|f i (a i)-g i (a i)|))-∏i,|g i (a i)|
 have hu:∀a,|(∏i,f i (a i))-∏i,g i (a i)|≤ u a:=
   fun a=>NG Af (fun i=>f i (a i)) (fun i=>g i (a i))
 have Ct:∑a:∀i,α i,u a≤(∏i,b i)*(Real.exp (∑i,δ i)-1):=by
   simp only [u,AbK]
   rw [← Er (fun i (a:α i)=>|g i a|+|f i a-g i a|),
     ← Er (fun i (a:α i)=>|g i a|)]
   simp only [AbF,← hb,← Aw]
   exact Xt _ _ _ (fun i _=>BJ i)
     (fun i _=>Aw i ▸ AbA (fun _ _=>Acm _))
 rw [← AbK]
 calc
   _≤∑a:∀i,α i,|w a*(∏i,f i (a i))-w a*(∏i,g i (a i))|:=
     abs_sum_le_sum_abs _ _
   _≤∑a:∀i,α i,C*u a:=by
     refine Aby (fun a _=>?_)
     rw [← mul_sub,abs_mul]
     exact Acj (hC a) (hu a) (Acm _) Ic
   _≤_:=by rw [← AbE,AcF];exact Ae Ct Ic
lemma V3 (D n:ℕ) (hD:0< D):
   ∑j∈Ag n,((D+j+1:ℕ):ℝ)⁻¹^2≤(D:ℝ)⁻¹:=by
 have U5:∑j∈Ag n,((D+j+1:ℕ):ℝ)⁻¹^2≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:=by
   induction n with
   | zero=>simp
   | succ n ih=>
     rw [AbU]
     have ha:(0:ℝ)<((D+n:ℕ):ℝ):=by positivity
     have hb:(0:ℝ)<((D+n+1:ℕ):ℝ):=by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹=
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:=by
       field_simp
       push_cast
       ring
     have Fj:((D+n+1:ℕ):ℝ)⁻¹≤((D+n:ℕ):ℝ)⁻¹:=
       inv_anti₀ ha (Acd.mpr (ES _))
     have Fn:=Ak Fj (inv_nonneg.mpr hb.le)
     rw [← he,← sq] at Fn
     rw [show D+(n+1)=D+n+1 by omega]
     exact (Ack ih Fn).trans_eq (by ring)
 exact U5.trans (sub_le_self _ (inv_nonneg.mpr (Ab8 _)))
def Ay {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι:=
 m.elim a (fun i=>a.erase i)
lemma GQ {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):
   Ay m a⊆a:=by
 cases m with
 | none=>exact Finset.Subset.rfl
 | some i=>exact Finset.erase_subset _ _
def Cm {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ:=
 if ab.1.card≤1∧ab.2.card≤1 then
   let a:=Ay m ab.1
   let b:=Ay m ab.2
   let q:=m.elim p (fun _=>p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a∩b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def A9 {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ:=
 if Ay m ab.1=Ay m ab.2 then
   w^(ab.1.card+ab.2.card-(Ay m ab.1).card)
 else 0
lemma Yj {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3≤ p) (m:Option ι) (ab:Finset ι×Finset ι):
   |Cm p m ab-A9 ((p-1)⁻¹) m ab|≤
     2*(((p-1)⁻¹)^(2:ℕ)):=by
 obtain ⟨a,b⟩:=ab
 let w:=(p-1)⁻¹
 let a':=Ay m a
 let b':=Ay m b
 let q:=m.elim p (fun _=>p-1)
 have hq:0< q:=by cases m<;> dsimp [q]<;> linarith
 have Da:0< w:=inv_pos.mpr (by linarith)
 have Gz:w≤1:=inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card≤ a.card:=BY (GQ _ _)
 have hb:b'.card≤ b.card:=BY (GQ _ _)
 have Sj:(a'∩b').card≤ a'.card:=BY Finset.inter_subset_left
 have Sk:(a'∩b').card≤ b'.card:=BY Finset.inter_subset_right
 have Dm:0≤ w^2:=Acp w
 change |(if a.card≤1∧b.card≤1 then
     w^(a.card+b.card) *
       (1+(p^2*(a'∩b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' =b' then w^(a.card+b.card-a'.card) else 0)|≤2*w^2
 by_cases EP:a.card≤1∧b.card≤1
 · rw [if_pos EP]
   obtain Bd | DB | EO:a'.card+b'.card=0∨a'.card+b'.card=1∨
       a'.card+b'.card=2:=by omega
   · have FS:a'.card=0:=by omega
     have C5:b'.card=0:=by omega
     have he:a' =b':=(Finset.card_eq_zero.mp FS).trans (Finset.card_eq_zero.mp C5).symm
     have hi:(a'∩b').card=0:=by omega
     rw [Bd,hi,if_pos he,FS]
     simp only [cast_zero,AcI,AcO,zero_div,AcL,AcH,Nat.sub_zero,abs_zero]
     linarith only [Dm]
   · have hi:(a'∩b').card=0:=by omega
     have he:a'≠b':=by intro he;rw [he] at DB;omega
     simp only [DB,hi,Acg,cast_zero,AcI,AcH,zero_sub,
       if_neg he,AcN,abs_mul,abs_of_pos (pow_pos Da _)]
     have Cw:|1+-p/q|≤ w:=by
       cases m with
       | none=>dsimp [q];rw [neg_div,div_self (by linarith),add_neg_cancel,abs_zero];exact Da.le
       | some i=>
         change |1+-p/(p-1)|≤(p-1)⁻¹
         have Al:1+-p/(p-1)=-(p-1)⁻¹:=by
           field_simp [show p-1≠0 by linarith]
           ring
         rw [Al,abs_neg,abs_of_pos Da]
     have Cx:2≤ a.card+b.card+1:=by omega
     calc
       _≤ w^(a.card+b.card)*w:=Ae Cw (by positivity)
       _=w^(a.card+b.card+1):=(pow_succ _ _).symm
       _≤ w^2:=pow_le_pow_of_le_one Da.le Gz Cx
       _≤_:=by linarith
   · have Iv:a'.card=1:=by omega
     have BJ:b'.card=1:=by omega
     have Bb:a.card+b.card=2:=by omega
     rw [EO,Bb,Iv]
     norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
     by_cases he:a' =b'
     · have hi:(a'∩b').card=1:=by rw [he,Finset.inter_self,BJ]
       rw [if_pos he,hi,Acg,AcH]
       have JL:w^2*(p-1)=w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
       have Al:w^2*(1+(p^2-p*2)/q)-w=
           w^2*(1+(p^2-p*2)/q-(p-1)):=by
         rw [mul_sub,JL]
       rw [Al,abs_mul,Acl Dm]
       have Cw:|1+(p^2-p*2)/q-(p-1)|≤1:=by
         cases m with
         | none=>
           have Al:1+(p^2-p*2)/p-(p-1)=0:=by
             field_simp [show p≠0 by linarith]
             ring
           rw [show q=p by rfl,Al,abs_zero];norm_num
         | some i=>
           have Al:1+(p^2-p*2)/(p-1)-(p-1)=(p-2)/(p-1):=by
             field_simp [show p-1≠0 by linarith]
             ring
           rw [show q=p-1 by rfl,Al,Acl (Acw (by linarith) (by linarith))]
           exact (div_le_one₀ (by linarith)).mpr (by linarith)
       exact (Ae Cw Dm).trans (by linarith)
     · have hi:(a'∩b').card=0:=by
         by_contra h
         have Sx:(a'∩b').card=1:=by omega
         exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega:
           a'.card≤(a'∩b').card)).symm.trans
           (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega:
             b'.card≤(a'∩b').card)))
       rw [if_neg he,hi,cast_zero,AcI,zero_sub,AcN,abs_mul,Acl Dm]
       have Gp:1≤ p/q∧p/q≤3/2:=by
         have Bt:q≤ p:=by cases m<;> dsimp [q]<;> linarith
         have B3:p≤3/2*q:=by cases m<;> dsimp [q]<;> linarith
         exact ⟨(Acv hq).mpr (by simpa using Bt),(Acq hq).mpr B3⟩
       have Cw:|1+-(p*2)/q|≤2:=by
         rw [neg_div,AcE p (2:ℝ),mul_div_assoc,abs_le]
         constructor<;> linarith [Gp.1,Gp.2]
       simpa only [AcE (w^2)] using Ae Cw Dm
 · rw [if_neg EP]
   by_cases he:a' =b'
   · have Cx:2≤ a.card+b.card-a'.card:=by
       rw [← he] at hb
       omega
     rw [if_pos he,zero_sub,abs_neg,abs_of_pos (pow_pos Da _)]
     exact (pow_le_pow_of_le_one Da.le Gz Cx).trans (by linarith)
   · rw [if_neg he,AcN,abs_zero]
     positivity
lemma Yg {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0≤ w)
   (m:Option ι) (ab:Finset ι×Finset ι):0≤ A9 w m ab:=by
 unfold A9
 split
 · exact pow_nonneg hw _
 · exact le_rfl
lemma Kj {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ):
   (∑a:Finset ι,w^a.card)=(1+w)^Fintype.card ι:=by
 calc
   _=∑a∈(Af:Finset ι).powerset,∏_i∈a,w:=by simp only [Finset.powerset_univ,AbO]
   _=∏_i:ι,(1+w):=(prod_one_add _).symm
   _=_:=by rw [AbO,AbT]
lemma OT {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι):
   b.erase i=a.erase i↔b=a.erase i∨b=insert i (a.erase i):=by
 constructor
 · intro h
   by_cases hi:i∈b
   · right
     rw [← h,Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h,Finset.erase_idem]
   · rw [h,Finset.erase_insert (Finset.notMem_erase _ _)]
lemma Yf {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι):
   (∑b:Finset ι,A9 w m (a,b))=
     w^a.card*m.elim 1 (fun _=>1+w):=by
 classical
 cases m with
 | none=>
   simp only [Option.elim_none,AcH]
   rw [sum_eq_single a]
   · simp [A9,Ay]
   · intro b _ hb
     exact if_neg (Ne.symm hb)
   · simp
 | some i=>
   let a₀:=a.erase i
   let a₁:=insert i a₀
   have BU:i∉a₀:=Finset.notMem_erase _ _
   have AM:i∈a₁:=Fv _ _
   have AG:a₀≠a₁:=fun he=>BU (he.symm ▸ AM)
   have RZ:a₀.erase i=a₀:=erase_eq_of_notMem BU
   have DS:a₁.erase i=a₀:=Finset.erase_insert BU
   have B6:a₁.card=a₀.card+1:=Finset.card_insert_of_notMem BU
   rw [← sum_subset (s₁:={a₀,a₁}) (s₂:=Af) (subset_univ _)]
   · rw [sum_insert (by simpa using AG),Finset.sum_singleton]
     change (if a₀=a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀=a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0)=
       w^a.card*(1+w)
     rw [if_pos RZ.symm,if_pos DS.symm,B6,
       show a.card+(a₀.card+1)-a₀.card=a.card+1 by omega,
       FD,pow_succ,mul_add,AcH]
   · intro b _ hb
     apply if_neg
     intro h
     have he:b.erase i=a.erase i:=h.symm
     exact hb (by simpa [a₀,a₁] using (OT i a b).mp he)
lemma M8 {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0≤ w)
   (m:Option ι):
   (∑ab:Finset ι×Finset ι,|A9 w m ab|)=
     (1+w)^(Fintype.card ι+m.elim 0 (fun _=>1)):=by
 simp only [Acl (Yg hw _ _),sum_prod_type,
   Yf,← AbD,Kj]
 cases m<;> simp [pow_succ]
lemma Yi {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3≤ p)
   (m:Option ι):
   (∑ab:Finset ι×Finset ι,|Cm p m ab-A9 ((p-1)⁻¹) m ab|)≤
     2*((Fintype.card (Finset ι×Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):=by
 calc
   _≤∑_ab:Finset ι×Finset ι,2*((p-1)⁻¹)^(2:ℕ):=
     Aby (fun ab _=>Yj hp m ab)
   _=_:=by rw [AbH,AbT,nsmul_eq_mul];ring
lemma Ni (D N:ℕ) (hD:0< D):
   (∑j∈Ah D N,((j:ℝ)⁻¹)^2)≤(D:ℝ)⁻¹:=by
 have he:(∑j∈Ah D N,((j:ℝ)⁻¹)^2)=
     ∑j∈Ag (N-D),(((D+j+1:ℕ):ℝ)⁻¹)^2:=by
   symm
   refine sum_nbij' (fun j=>D+j+1) (fun j=>j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have Fe:=AE.mp hj
     exact Ax.mpr ⟨by omega,by omega⟩
   · intro j hj
     obtain ⟨hl,hu⟩:=Ax.mp hj
     exact AE.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl,_⟩:=Ax.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact V3 D (N-D) hD
def An (W:ℕ) (R:ℝ):Finset ℕ:=
 (Ah 0 ⌊R⌋₊).filter (fun p=>p.Prime∧¬ p∣W)
lemma By {W:ℕ} {R:ℝ} {p:ℕ} (hp:p∈An W R):
   p.Prime:=(Abw.mp hp).2.1
lemma DI {W:ℕ} {R:ℝ} {p:ℕ} (hp:p∈An W R):
   ¬ p∣W:=(Abw.mp hp).2.2
def Aj (p:ℕ):ℝ:=((p:ℝ)-1)⁻¹
lemma CL {p:ℕ} (hp:p.Prime):0≤ Aj p:=by
 have Ur:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith)
lemma Nb {D W:ℕ} (hD:0< D)
   (hW:∀p≤ D,p.Prime→ p∣W) (R:ℝ):
   ∑p∈An W R,(Aj p)^2≤4/(D:ℝ):=by
 have AB:An W R⊆Ah D ⌊R⌋₊:=by
   intro p hp
   have Bh:D< p:=AcP (fun h=>DI hp (hW p h (By hp)))
   exact Ax.mpr ⟨Bh,(Ax.mp (mem_of_mem_filter p hp)).2⟩
 have C9:∀p∈An W R,(Aj p)^2≤4*((p:ℝ)⁻¹)^2:=by
   intro p hp
   have Ur:(2:ℝ)≤ p:=by exact_mod_cast (By hp).two_le
   have DD:(0:ℝ)< p:=by linarith
   have A1:Aj p≤2*(p:ℝ)⁻¹:=by
     unfold Aj
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by linarith) DD,AcG]
     linarith
   have hs:=pow_le_pow_left₀ (CL (By hp)) A1 2
   exact hs.trans_eq (by ring)
 calc
   _≤∑p∈An W R,4*((p:ℝ)⁻¹)^2:=Aby C9
   _≤∑p∈Ah D ⌊R⌋₊,4*((p:ℝ)⁻¹)^2:=
     Abx AB (fun _ _ _=>by positivity)
   _≤_:=by
     rw [← AbE,Acr]
     exact Ae (Ni D ⌊R⌋₊ hD) (by norm_num)
lemma Pb {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2≤ D) (hW:∀p≤ D,p.Prime→ p∣W) (R:ℝ) (m:Option ι)
   (v:(An W R→ Finset ι×Finset ι)→ℝ) {C:ℝ} (hC:0≤ C)
   (hv:∀a,|v a|≤ C):
   |(∑a:An W R→ Finset ι×Finset ι,v a*∏p:An W R,Cm p m (a p)) -
     ∑a:An W R→ Finset ι×Finset ι,
       v a*∏p:An W R,A9 (Aj p) m (a p)|≤
   C*(∏p∈An W R,(1+Aj p))^(Fintype.card ι+m.elim 0 (fun _=>1)) *
     (Real.exp (8*(Fintype.card (Finset ι×Finset ι):ℝ)/D)-1):=by
 classical
 let T:=An W R
 let K:ℝ:=Fintype.card (Finset ι×Finset ι)
 let n:=Fintype.card ι+m.elim 0 (fun _=>1)
 let b:T→ℝ:=fun p=>(1+Aj p)^n
 let δ:T→ℝ:=fun p=>∑ab:Finset ι×Finset ι,
   |Cm (p:ℕ) m ab-A9 (Aj p) m ab|
 have hb:∀p:T,1≤ b p:=fun p=>one_le_pow₀
   (by linarith [CL (By p.2)])
 have h:=Ku (ι:=T) (α:=fun _=>Finset ι×Finset ι)
   (fun p=>Cm (p:ℕ) m) (fun p=>A9 (Aj p) m)
   v C hC hv b δ (fun p=>(M8
     (CL (By p.2)) m).symm) (fun _=>rfl) hb
 have Aw:∑p:T,δ p≤8*K/(D:ℝ):=by
   calc
     _≤∑p:T,(2*K)*(Aj p)^2:=by
       refine Aby (fun p _=>?_)
       have A4:=By p.2
       have DR:=DI p.2
       have Dy:D<(p:ℕ):=AcP (fun he=>DR (hW p he A4))
       have Jj:3≤(p:ℕ):=by omega
       exact Yi (by exact_mod_cast Jj) m
     _=2*K*∑p∈T,(Aj p)^2:=by
       rw [← AbE]
       exact congrArg (fun x:ℝ=>2*K*x)
         (Finset.sum_subtype T (fun _=>Iff.rfl) (fun p=>(Aj p)^2)).symm
     _≤2*K*(4/(D:ℝ)):=Ae
       (Nb (by omega) hW R) (Aci (by norm_num) (Ab8 _))
     _=_:=by ring
 have he:(∏p:T,b p)=(∏p∈T,(1+Aj p))^n:=by
   rw [← prod_pow]
   exact (Finset.prod_subtype T (fun _=>Iff.rfl) (fun p=>(1+Aj p)^n)).symm
 rw [he] at h
 exact h.trans (Ae
   (sub_le_sub_right (exp_le_exp.mpr Aw) 1)
   (Aci hC (pow_nonneg (AbJ (fun p hp=>
     by linarith [CL (By hp)])) _)))
def Bn (n:ℕ):ℝ:=if n.Prime then Aa n else 0
lemma Xj {ι:Type*} [Fintype ι] (n:ι→ℕ) {L:ℝ}
   (hL:∀i,(n i).Prime→ Aa (n i)≤ L):
   ∑i:ι,Bn (n i)≤
     (((Af:Finset ι).filter fun i=>(n i).Prime).card:ℝ)*L:=by
 unfold Bn
 rw [← AbI]
 calc
   _≤∑_i∈(Af:Finset ι).filter (fun i=>(n i).Prime),L:=
     Aby (fun i hi=>hL i (Abw.mp hi).2)
   _=_:=by rw [AbH,nsmul_eq_mul]
def BB {L:ℕ} (R:ℝ) (j:Fin L):ℝ:=
 R^(((j.val+1:ℕ):ℝ)/L)
def Cg {L:ℕ} (R:ℝ) (j:Fin L):ℝ:=
 R^((j.val:ℝ)/L)
def Bc {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ:=
 Ah (if j.val=0 then 0 else ⌊Cg R j⌋₊) ⌊BB R j⌋₊
lemma KC {L:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L):
   Cg R j≤ BB R j:=by
 unfold Cg BB
 exact AbV hR (B0
   (by exact_mod_cast ES j.val) (Ab8 L))
lemma N7 {L:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L):
   BB R j≤ R:=by
 unfold BB
 conv_rhs=>rw [← Ab3 R]
 exact AbV hR ((div_le_one₀ (Ar.mpr
   (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
lemma Wa {L:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L):
   Bc R j⊆Ah 0 ⌊R⌋₊:=by
 intro n hn
 obtain ⟨Bt,B3⟩:=Ax.mp hn
 exact Ax.mpr ⟨(De _).trans_lt Bt,
   B3.trans (floor_mono (N7 hR j))⟩
lemma Mw {L:ℕ} {R:ℝ} (hR:1≤ R) {i j:Fin L} (AC:i≠j):
   Disjoint (Bc R i) (Bc R j):=by
 suffices H:∀a b:Fin L,a< b→ Disjoint (Bc R a) (Bc R b) by
   obtain h | h:=lt_or_gt_of_ne AC
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have Bb:a.val< b.val:=h
 have hb:b.val≠0:=by omega
 unfold Bc
 rw [if_neg hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply floor_mono
 exact AbV hR (B0
   (by exact_mod_cast Nat.succ_le_of_lt Bb) (Ab8 L))
lemma V9 {ι:Type*} [Fintype ι] {L:ℕ} (hL:0< L)
   {R:ℝ} (hR:1≤ R) {a:ι→ Fin L} {n:ι→ℕ}
   (ha:∑i,((a i).val+1)≤ L) (hn:∀i,n i∈Bc R (a i)):
   (∏i,(n i:ℝ))≤ R:=by
 have E5:0< R:=by linarith
 have Cx:(∑i,(((a i).val+1:ℕ):ℝ)/(L:ℝ))≤1:=by
   rw [← AbP,div_le_one₀ (Ar.mpr hL),← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _≤∏i,BB R (a i):=by
     refine AbQ (fun i _=>Ab8 _) (fun i _=>?_)
     exact (Acd.mpr (Ax.mp (hn i)).2).trans
       (Ach (AbX E5.le _))
   _=R^(∑i,(((a i).val+1:ℕ):ℝ)/(L:ℝ)):=(Real.rpow_sum_of_pos E5 _ _).symm
   _≤ R:=(AbV hR Cx).trans_eq (Ab3 _)
lemma V8 {W:ℕ} (hW:0< W):
   ∃C:ℝ,0≤ C∧∀{L:ℕ} (R:ℝ),1≤ R→∀j:Fin L,
     |(∑d∈Bc R j,Bo W d) -
       (W.totient:ℝ)/(W:ℝ)*Aa R/(L:ℝ)|≤ C:=by
 obtain ⟨C,hC⟩:=Nh hW
 have Ic:0≤ C:=(Acm _).trans (hC 1 le_rfl)
 refine ⟨2*C,by linarith,fun {L} R hR j=>?_⟩
 have E5:0< R:=by linarith
 have hL:(0:ℝ)< L:=Ar.mpr (Nat.zero_lt_of_lt j.isLt)
 have Bt:1≤ Cg R j:=
   one_le_rpow hR (Acw (Ab8 _) hL.le)
 have B3:1≤ BB R j:=Bt.trans (KC hR j)
 let f:ℝ→ℝ:=fun x=>∑d∈Ah 0 ⌊x⌋₊,Bo W d
 let ρ:ℝ:=(W.totient:ℝ)/W
 have hh:|f (BB R j)-ρ*Aa (BB R j)|≤ C:=hC _ B3
 have hl:|f (Cg R j)-ρ*Aa (Cg R j)|≤ C:=hC _ Bt
 have Bk:Aa (BB R j)-Aa (Cg R j)=Aa R/(L:ℝ):=by
   unfold BB Cg
   rw [Ab7 E5,Ab7 E5,Nat.cast_add,Acg]
   field_simp
   ring
 by_cases hj:j.val=0
 · have he:Aa (BB R j)=Aa R/(L:ℝ):=by
     unfold BB
     rw [Ab7 E5,hj]
     push_cast
     ring
   rw [Bc,if_pos hj]
   change |f (BB R j)-ρ*Aa R/(L:ℝ)|≤_
   rw [mul_div_assoc,← he]
   exact hh.trans (by linarith)
 · rw [Bc,if_neg hj]
   have he:∑d∈Ah ⌊Cg R j⌋₊ ⌊BB R j⌋₊,Bo W d=
       f (BB R j)-f (Cg R j):=by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (De _)
       (floor_mono (KC hR j)),sum_union
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
   rw [he]
   change |f (BB R j)-f (Cg R j)-ρ*Aa R/(L:ℝ)|≤_
   rw [mul_div_assoc,← Bk,mul_sub]
   have CI:f (BB R j)-f (Cg R j) -
       (ρ*Aa (BB R j)-ρ*Aa (Cg R j))=
       (f (BB R j)-ρ*Aa (BB R j)) -
       (f (Cg R j)-ρ*Aa (Cg R j)):=by ring
   rw [CI]
   have BE:=abs_sub_le (f (BB R j)-ρ*Aa (BB R j)) 0
     (f (Cg R j)-ρ*Aa (Cg R j))
   simp only [AcN,zero_sub,abs_neg] at BE
   exact BE.trans (by linarith only [hh,hl])
def Am {T:Finset ℕ} (s:Finset T):ℕ:=
 ∏p∈s,(p:ℕ)
def CD {T:Finset ℕ} (s:Finset T):ℝ:=
 ∏p∈s,Aj p
lemma YS (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A⊆Ah 0 ⌊R⌋₊):
   (∑s∈(Af:Finset (Finset (An W R))).filter
     (fun s=>Am s∈A),CD s)=
       ∑n∈A,Bo W n:=by
 classical
 let T:=An W R
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 let S:=(Af:Finset (Finset T)).filter (fun s=>Am s∈A)
 have A4:∀s:Finset T,∀p∈s.map e,p.Prime:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=mem_map.mp hp
   exact By p.2
 have Eg:∀s:Finset T,∀p∈s.map e,¬ p∣W:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=mem_map.mp hp
   exact DI p.2
 have Fo (s:Finset T):(∏p∈s.map e,p)=Am s:=by rw [prod_map];rfl
 have Ci:Injective (Am (T:=T)):=by
   intro s t Jz
   apply Finset.map_injective e
   rw [← primeFactors_prod (A4 s),← primeFactors_prod (A4 t),Fo,Fo,Jz]
 have Vu (s:Finset T):Bo W (Am s)=CD s:=by
   rw [← Fo s,Nd (A4 s) (Eg s),prod_map]
   rfl
 change (∑s∈S,CD s)=_
 calc
   _=∑s∈S,Bo W (Am s):=
     Abz rfl (fun s _=>(Vu s).symm)
   _=∑n∈S.image Am,Bo W n:=(sum_image Ci.injOn).symm
   _=_:=by
     refine sum_subset (fun n hn=>?_) (fun n hn Hu=>?_)
     · obtain ⟨s,hs,rfl⟩:=D2.mp hn
       exact (Abw.mp hs).2
     · by_contra AG
       have Hl:Squarefree n∧n.Coprime W:=by
         by_contra h
         exact AG (by simp [Bo,h])
       have AB:n.primeFactors⊆T:=by
         intro p hp
         obtain ⟨Ao,Fl,Gj⟩:=Aca.mp hp
         exact Abw.mpr ⟨Ax.mpr ⟨Ao.pos,
           (CK (CO Gj) Fl).trans (Ax.mp (hA hn)).2⟩,
           Ao,Ao.coprime_iff_not_dvd.mp (Hl.2.coprime_dvd_left Fl)⟩
       let s:Finset T:=T.attach.filter (fun p=>(p:ℕ)∈n.primeFactors)
       have hs:s.map e=n.primeFactors:=by
         ext p
         constructor
         · intro hx
           obtain ⟨p,hp,rfl⟩:=mem_map.mp hx
           exact (Abw.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p,AB hp⟩,Abw.mpr
             ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
       have Md:Am s=n:=by rw [← Fo s,hs,Nat.prod_primeFactors_of_squarefree Hl.1]
       exact Hu (D2.mpr ⟨s,Abw.mpr
         ⟨AI _,Md.symm ▸ hn⟩,Md⟩)
def HT {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι]:
   (β→ Finset ι×Finset ι) ≃ (ι→ Finset β×Finset β) where
 toFun a i:=(Af.filter (fun p=>i∈(a p).1),
   Af.filter (fun p=>i∈(a p).2))
 invFun b p:=(Af.filter (fun i=>p∈(b i).1),
   Af.filter (fun i=>p∈(b i).2))
 left_inv a:=by
   funext p
   apply Prod.ext<;> ext i<;> simp
 right_inv a:=by
   funext i
   apply Prod.ext<;> ext p<;> simp
def D6 {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ:=
 if some i=m then
   (if i∈a then w else 1)*(if i∈b then w else 1)
 else if (i∈a↔i∈b) then (if i∈a then w else 1) else 0
lemma HO {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι):
   i∈Ay m a↔some i≠m∧i∈a:=by
 cases m<;> simp [Ay]
lemma Ye {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι):
   A9 w m (a,b)=∏i:ι,D6 w m i a b:=by
 classical
 have he:Ay m a=Ay m b↔
     ∀i,some i≠m→(i∈a↔i∈b):=by
   rw [Finset.ext_iff]
   simp only [HO]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i=m
     · simp [hi]
     · simp [hi,h i hi]
 by_cases h:Ay m a=Ay m b
 · unfold A9
   rw [if_pos h]
   have C9:∀i:ι,D6 w m i a b=
       (if i∈a then w else 1)*(if some i=m∧i∈b then w else 1):=by
     intro i
     by_cases hi:some i=m
     · simp [D6,hi]
     · simp [D6,hi,(he.mp h) i hi]
   simp only [C9,AbN]
   rw [← prod_filter,← prod_filter]
   simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,AbO]
   have B6:(Af.filter (fun i:ι=>some i=m∧i∈b)).card=
       b.card-(Ay m b).card:=by
     have Al:Af.filter (fun i:ι=>some i=m∧i∈b)=
         b.filter (fun i=>some i=m):=by ext i;simp [and_comm]
     rw [Al]
     have RP:b.filter (fun i=>some i≠m)=Ay m b:=by
       ext i
       simp [HO,and_comm]
     have CW:=Finset.card_filter_add_card_filter_not
       (s:=b) (p:=fun i=>some i=m)
     rw [RP] at CW
     omega
   rw [B6,← pow_add,← h]
   have A1:(Ay m a).card≤ b.card:=h ▸ BY (GQ m b)
   congr 1
   omega
 · unfold A9
   rw [if_neg h]
   obtain ⟨i,hn⟩:=not_forall.mp (he.not.mp h)
   have hi:some i≠m:=fun hi=>hn (fun hh=>(hh hi).elim)
   have Bb:¬ (i∈a↔i∈b):=fun hh=>hn (fun _=>hh)
   symm
   exact prod_eq_zero (AI i) (by simp [D6,hi,Bb])
def Dw {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β→ℝ) (m:Option ι) (i:ι) (st:Finset β×Finset β):ℝ:=
 if some i=m then (∏p∈st.1,w p)*(∏p∈st.2,w p)
 else if st.1=st.2 then ∏p∈st.1,w p else 0
lemma Xv {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β→ℝ) (m:Option ι)
   (a:β→ Finset ι×Finset ι):
   (∏p:β,A9 (w p) m (a p))=
     ∏i:ι,Dw w m i (HT a i):=by
 classical
 have hc:(∏p:β,A9 (w p) m (a p))=
     ∏p:β,∏i:ι,D6 (w p) m i (a p).1 (a p).2:=by
   exact AbG rfl (fun p _=>Ye _ _ _ _)
 rw [hc,Finset.prod_comm]
 refine AbG rfl (fun i _=>?_)
 let s:Finset β:=Af.filter (fun p=>i∈(a p).1)
 let t:Finset β:=Af.filter (fun p=>i∈(a p).2)
 change (∏p:β,D6 (w p) m i (a p).1 (a p).2)=
   Dw w m i (s,t)
 by_cases hi:some i=m
 · simp only [D6,Dw,if_pos hi,AbN]
   rw [← prod_filter,← prod_filter]
 · simp only [D6,Dw,if_neg hi]
   have he:s=t↔∀p:β,i∈(a p).1↔i∈(a p).2:=by
     rw [Finset.ext_iff]
     simp [s,t]
   by_cases h:s=t
   · rw [if_pos h]
     simp only [if_pos (he.mp h _)]
     rw [← prod_filter]
   · rw [if_neg h]
     obtain ⟨p,hp⟩:=not_forall.mp (he.not.mp h)
     exact prod_eq_zero (AI p) (if_neg hp)
lemma YR {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β→ℝ) (m:Option ι)
   (v:(ι→ Finset β×Finset β)→ℝ):
   (∑a:β→ Finset ι×Finset ι,v (HT a)*∏p:β,A9 (w p) m (a p))=
     ∑b:ι→ Finset β×Finset β,v b*∏i:ι,Dw w m i (b i):=by
 apply EW HT
 intro a
 rw [Xv]
def B5 (N q a:ℕ):Finset ℕ:=
 (Ag (N+1)).filter (fun n=>n≡a [MOD q])
lemma XX {N q a:ℕ} (hq:0< q):
   N/q≤(B5 N q a).card∧(B5 N q a).card≤ N/q+1:=by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (fun j=>q*j+a % q) (fun j hj=>?_) ?_
   · change q*j+a % q∈B5 N q a
     have Fe:=AE.mp hj
     have hm:=Eo a hq
     have B8:q*(j+1)≤ q*(N/q):=Nat.mul_le_mul_left q (by omega)
     have A1:=FG N q
     refine Abw.mpr ⟨AE.mpr ?_,?_⟩
     · rw [Nat.mul_succ] at B8
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q=q*j+a % q at h
     have B8:q*i=q*j:=by omega
     exact Nat.eq_of_mul_eq_mul_left hq B8
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (fun n=>n/q) (fun n hn=>?_) ?_
   · have Bq:=AE.mp (Abw.mp hn).1
     exact AE.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q=n/q at h
     have he:m % q=n % q:=
       (Abw.mp hm).2.trans (Abw.mp hn).2.symm
     rw [← FG m q,← FG n q,h,he]
lemma J9 {x:ℝ} (hx:0≤ x) {q a:ℕ} (hq:0< q):
   |((B5 ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)|≤1:=by
 obtain ⟨hl,hu⟩:=XX (N:=⌊x⌋₊) (a:=a) hq
 have C8:0≤ x/(q:ℝ):=Acw hx (Ab8 q)
 have hf:(⌊x⌋₊/q:ℕ)=⌊x/(q:ℝ)⌋₊:=(Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have Abb:(↑⌊x/(q:ℝ)⌋₊:ℝ)≤(B5 ⌊x⌋₊ q a).card:=by exact_mod_cast hl
 have Abe:((B5 ⌊x⌋₊ q a).card:ℝ)≤↑⌊x/(q:ℝ)⌋₊+1:=by exact_mod_cast hu
 rw [abs_le]
 constructor
 · linarith [lt_floor_add_one (x/(q:ℝ))]
 · linarith [Ach C8]
lemma XW {x y:ℝ} (hx:0≤ x) (B9:x≤ y) {q a:ℕ} (hq:0< q):
   |(((Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)|≤2:=by
 have he:B5 ⌊x⌋₊ q a∪
     ((Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q]))=B5 ⌊y⌋₊ q a:=by
   ext n
   simp only [B5,ET,Abw,AE,Ax]
   have hh:=floor_mono B9
   constructor
   · rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
     · exact ⟨by omega,hr⟩
     · exact ⟨by omega,hr⟩
   · rintro ⟨hn,hr⟩
     by_cases Bq:n≤⌊x⌋₊
     · exact Or.inl ⟨by omega,hr⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hr⟩
 have RA:Disjoint (B5 ⌊x⌋₊ q a)
     ((Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q])):=by
   refine Ey.mpr (fun n hn Bq=>?_)
   have hl:=AE.mp (Abw.mp hn).1
   have hh:=(Ax.mp (Abw.mp Bq).1).1
   omega
 have Al:=Finset.card_union_of_disjoint RA
 rw [he] at Al
 have Dx:=congrArg (fun n:ℕ=>(n:ℝ)) Al
 push_cast at Dx
 have BR:(((Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)=
   (((B5 ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((B5 ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):=by
   rw [sub_div]
   linarith only [Dx]
 rw [BR]
 have BE:=abs_sub_le (((B5 ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((B5 ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [AcN,zero_sub,abs_neg] at BE
 exact BE.trans (by
   have h:=Ack (J9 (hx.trans B9) (a:=a) hq)
     (J9 hx (a:=a) hq)
   norm_num at h ⊢
   exact h)
def CP (x:ℝ) (q a:ℕ):ℝ:=
 ∑p∈(Ag (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p≡a [MOD q]),Aa p
def Dv (x:ℝ) (q a:ℕ):ℝ:=
 |CP x q a-x/(q.totient:ℝ)|
def G0 (q:ℕ):Finset ℕ:=
 (Ag (q+2)).filter (fun a=>a.Coprime q)
lemma KL (q:ℕ):(G0 q).Nonempty:=
 ⟨1,Abw.mpr ⟨AE.mpr (by omega),Nat.coprime_one_left _⟩⟩
def AY (x:ℝ) (q:ℕ):ℝ:=
 ((G0 q).image (Dv x q)).max'
   ((KL q).image _)
lemma H8 (x:ℝ) (q:ℕ):
   ∃a:ℕ,a.Coprime q∧AY x q=Dv x q a:=by
 have h:=Finset.max'_mem ((G0 q).image (Dv x q))
   ((KL q).image _)
 obtain ⟨a,ha,he⟩:=D2.mp h
 exact ⟨a,(Abw.mp ha).2,he.symm⟩
lemma Dd (x:ℝ) (q:ℕ):0≤ AY x q:=by
 obtain ⟨a,-,ha⟩:=H8 x q
 exact ha ▸ Acm _
lemma Kv {x:ℝ} {q a:ℕ} (hq:0< q) (ha:a.Coprime q):
   Dv x q a≤ AY x q:=by
 have AF:(a % q).Coprime q:=by
   change Nat.gcd (a % q) q=1
   rw [← Nat.gcd_rec,Nat.gcd_comm]
   exact ha
 have QO:a % q∈G0 q:=
   Abw.mpr ⟨AE.mpr ((Eo _ hq).trans (by omega)),AF⟩
 have he:Dv x q (a % q)=Dv x q a:=by
   unfold Dv CP
   have UO:((Ag (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p≡a % q [MOD q]))=
       (Ag (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p≡a [MOD q]):=by
     ext p
     simp only [Abw]
     change (_∧_∧p % q=(a % q) % q)↔(_∧_∧p % q=a % q)
     rw [Nat.mod_mod]
   rw [UO]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ QO)
lemma NJ {x:ℝ} (hx:2≤ x) {q a:ℕ} (hq:0< q)
   (Js:(q:ℝ)≤ x):
   Dv x q a≤(2*Aa x+1)*(x/(q.totient:ℝ)):=by
 have Go:(0:ℝ)< q:=Ar.mpr hq
 have El:(0:ℝ)< q.totient:=Ar.mpr (Acb.mpr hq)
 have Bk:0≤ Aa x:=Db (by linarith)
 have Cq:0≤ CP x q a:=AbA (fun p _=>log_natCast_nonneg p)
 have Abh:=(abs_le.mp (J9 (by linarith:0≤ x) (a:=a) hq)).2
 have Vd:((B5 ⌊x⌋₊ q a).card:ℝ)≤2*(x/(q.totient:ℝ)):=by
   have AM:1≤ x/(q:ℝ):=(Acv Go).mpr (by simpa using Js)
   have Ca:x/(q:ℝ)≤ x/(q.totient:ℝ):=
     CQ (by linarith) El (Acd.mpr (Nat.totient_le q))
   linarith
 have ht:CP x q a≤(2*(x/(q.totient:ℝ)))*Aa x:=by
   have AB:(Ag (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p≡a [MOD q])⊆
       B5 ⌊x⌋₊ q a:=fun p hp=>
     Abw.mpr ⟨(Abw.mp hp).1,(Abw.mp hp).2.2⟩
   apply (Abx AB (fun p _ _=>log_natCast_nonneg p)).trans
   have Dn:∀p∈B5 ⌊x⌋₊ q a,Aa p≤ Aa x:=by
     intro p hp
     by_cases DD:p=0
     · simpa [DD] using Bk
     · have Ao:=AE.mp (Abw.mp hp).1
       exact Ab0 (Ar.mpr (CO DD))
         ((Acd.mpr (Nat.le_of_lt_succ Ao)).trans (Ach (by linarith)))
   calc
     _≤∑_p∈B5 ⌊x⌋₊ q a,Aa x:=Aby Dn
     _=((B5 ⌊x⌋₊ q a).card:ℝ)*Aa x:=by simp [nsmul_eq_mul]
     _≤_:=Ak Vd Bk
 unfold Dv
 rw [abs_le]
 constructor<;> nlinarith only [Cq,ht,Acw (show 0≤ x by linarith) El.le,
   Aci (Acw (show 0≤ x by linarith) El.le) Bk]
lemma Zv {x:ℝ} (hx:2≤ x) {q:ℕ} (hq:0< q)
   (Js:(q:ℝ)≤ x):
   AY x q≤(2*Aa x+1)*(x/(q.totient:ℝ)):=by
 obtain ⟨a,-,ha⟩:=H8 x q
 rw [ha]
 exact NJ hx hq Js
def EX:Prop:=
 ∀A:ℝ,0< A→∃B C:ℝ,∀x:ℝ,2≤ x→
   ∀a:ℕ→ℕ,(∀q,(a q).Coprime q)→
     ∑q∈Ai 1 ⌊Ac x/Aa x^B⌋₊,Dv x q (a q)
       ≤ C*x/Aa x^A
lemma YV {Ch:EX} {A:ℝ} (hA:0< A):
   ∃B C:ℝ,∀x:ℝ,2≤ x→∀Q:ℕ,Q≤⌊Ac x/Aa x^B⌋₊→
     ∑q∈Ai 1 Q,AY x q≤ C*x/Aa x^A:=by
 obtain ⟨B,C,h⟩:=Ch A hA
 refine ⟨B,C,fun x hx Q hQ=>?_⟩
 choose a ha he using (H8 x)
 have A5:=h x hx a ha
 calc
   _≤∑q∈Ai 1 ⌊Ac x/Aa x^B⌋₊,AY x q:=
     Abx
       (fun q hq=>Av.mpr ⟨(Av.mp hq).1,(Av.mp hq).2.trans hQ⟩)
       (fun q _ _=>Dd x q)
   _≤_:=by simp_rw [he];exact A5
def DJ {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι→ Fin L)→ℝ) (n:ι→ℕ):ℝ:=
 ∑a:ι→ Fin L,c a*∏i:ι,(if n i∈Bc R (a i) then 1 else 0)
lemma Nn {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι→ Fin L)→ℝ) (n:ι→ℕ):
   DJ R c n=∑a∈Af.filter (fun a=>∀i,n i∈Bc R (a i)),c a:=by
 classical
 unfold DJ
 rw [AbI]
 refine Abz rfl (fun a _=>?_)
 by_cases ha:∀i,n i∈Bc R (a i)
 · simp [ha]
 · obtain ⟨i,hi⟩:=not_forall.mp ha
   have he:(∏j:ι,(if n j∈Bc R (a j) then (1:ℝ) else 0))=0:=
     prod_eq_zero (AI i) (if_neg hi)
   rw [he,AcI]
   exact (if_neg ha).symm
lemma FC {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1≤ R) (c:(ι→ Fin L)→ℝ) {C:ℝ} (hC:0≤ C)
   (hc:∀a,|c a|≤ C) (n:ι→ℕ):
   |DJ R c n|≤ C:=by
 classical
 rw [Nn]
 let S:Finset (ι→ Fin L):=Af.filter (fun a=>∀i,n i∈Bc R (a i))
 have AB:S.card≤1:=by
   apply card_le_one.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact Ey.mp (Mw hR hn) ((Abw.mp ha).2 i)
     ((Abw.mp hb).2 i)
 change |∑a∈S,c a|≤ C
 calc
   _≤∑a∈S,|c a|:=abs_sum_le_sum_abs _ _
   _≤∑_a∈S,C:=Aby (fun a _=>hc a)
   _≤ C:=by
     rw [AbH,nsmul_eq_mul]
     exact (Ak (by exact_mod_cast AB) hC).trans_eq (AcG _)
lemma Y4 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0< L) {R:ℝ} (hR:1≤ R) (c:(ι→ Fin L)→ℝ)
   (hc:∀a,L< ∑i,((a i).val+1)→ c a=0) (n:ι→ℕ)
   (hn:R< ∏i,(n i:ℝ)):DJ R c n=0:=by
 classical
 rw [Nn]
 refine AbS (fun a ha=>?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (V9 hL hR h (Abw.mp ha).2)
lemma JV {ι:Type*} [Fintype ι] [DecidableEq ι]
   {σ δ:Type*} [Fintype σ] [Fintype δ]
   (a b:(ι→σ)→ℝ) (f g:ι→σ→δ→ℝ) (K:ι→δ→ℝ):
   ∑z:ι→δ,
     (∑x:ι→σ,a x*∏i,f i (x i) (z i)) *
       (∑y:ι→σ,b y*∏i,g i (y i) (z i))*∏i,K i (z i)=
     ∑x:ι→σ,∑y:ι→σ,a x*b y *
       ∏i,∑t:δ,f i (x i) t*g i (y i) t*K i t:=by
 calc
   _=∑z:ι→δ,∑x:ι→σ,∑y:ι→σ,
       a x*b y*∏i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):=by
     refine Abz rfl (fun z _=>?_)
     rw [AbD,AbD]
     simp only [AbE,AbD]
     refine Abz rfl (fun x _=>Abz rfl (fun y _=>?_))
     simp only [AbN]
     ring
   _=_:=by
     rw [AbC]
     refine Abz rfl (fun x _=>?_)
     rw [AbC]
     refine Abz rfl (fun y _=>?_)
     rw [← AbE,← Er (fun i t=>f i (x i) t*g i (y i) t*K i t)]
def BQ {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ:=
 ∑n∈Bc R j,Bo W n
lemma Kd {L W:ℕ} {R:ℝ} (hR:1≤ R) (j:Fin L):
   (∑s:Finset (An W R),
     (if Am s∈Bc R j then 1 else 0)*CD s)=
     BQ W R j:=by
 simp only [ite_mul,AcG,AcJ]
 rw [← AbI]
 exact YS W R (Bc R j) (Wa hR j)
lemma OB {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1≤ R) (m:Option ι) (i:ι) (a b:Fin L):
   (∑s:Finset (An W R)×Finset (An W R),
     (if Am s.1∈Bc R a then 1 else 0) *
       (if Am s.2∈Bc R b then 1 else 0) *
       Dw (fun p:An W R=>Aj p) m i s)=
     if some i=m then BQ W R a*BQ W R b
     else if a=b then BQ W R a else 0:=by
 classical
 let T:=An W R
 let f:Finset T→ℝ:=fun s=>if Am s∈Bc R a then 1 else 0
 let g:Finset T→ℝ:=fun s=>if Am s∈Bc R b then 1 else 0
 change (∑s:Finset T×Finset T,f s.1*g s.2 *
   Dw (fun p:T=>Aj p) m i s)=_
 rw [sum_prod_type]
 by_cases hi:some i=m
 · simp only [Dw,if_pos hi]
   have hp:∀s t:Finset T,
       f s*g t*(CD s*CD t)=
       (f s*CD s)*(g t*CD t):=fun _ _=>by ring
   change (∑s:Finset T,∑t:Finset T,
     f s*g t*(CD s*CD t))=_
   simp_rw [hp]
   rw [← Finset.sum_mul_sum,Kd hR a,Kd hR b]
 · simp only [Dw,if_neg hi]
   have hs:∀s:Finset T,
        (∑t:Finset T,f s*g t*(if s=t then CD s else 0))=
          f s*g s*CD s:=by
     intro s
     rw [sum_eq_single s]
     · rw [if_pos rfl]
     · intro t _ ht
       rw [if_neg ht.symm,AcI]
     · simp
   change (∑s:Finset T,∑t:Finset T,
     f s*g t*(if s=t then CD s else 0))=_
   simp_rw [hs]
   by_cases Bb:a=b
   · subst b
     rw [if_pos rfl,← Kd hR a]
     refine Abz rfl (fun s _=>?_)
     change (if Am s∈Bc R a then (1:ℝ) else 0) *
         (if Am s∈Bc R a then (1:ℝ) else 0)*CD s=
       (if Am s∈Bc R a then (1:ℝ) else 0)*CD s
     split<;> simp
   · rw [if_neg Bb]
     refine AbS (fun s _=>?_)
     by_cases ha:Am s∈Bc R a
     · have hb:Am s∉Bc R b:=fun hb=>
         Ey.mp (Mw hR Bb) ha hb
       simp [f,g,ha,hb]
     · simp [f,g,ha]
def Bs {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι→ Fin L)→ℝ) (m:Option ι) (x:Fin L→ℝ):ℝ:=
 ∑a:ι→ Fin L,∑b:ι→ Fin L,c a*c b *
   ∏i:ι,(if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0)
lemma OE {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1≤ R) (c:(ι→ Fin L)→ℝ) (m:Option ι):
   (∑z:An W R→ Finset ι×Finset ι,
     (let z':=HT z
      DJ R c (fun i=>Am (z' i).1) *
      DJ R c (fun i=>Am (z' i).2)) *
        ∏p:An W R,A9 (Aj p) m (z p))=
     Bs c m (BQ W R):=by
 rw [YR (v:=fun z=>
   DJ R c (fun i=>Am (z i).1) *
   DJ R c (fun i=>Am (z i).2))]
 unfold DJ Bs
 let T:=An W R
 rw [JV c c
   (fun _ j (s:Finset T×Finset T)=>if Am s.1∈Bc R j then 1 else 0)
   (fun _ j (s:Finset T×Finset T)=>if Am s.2∈Bc R j then 1 else 0)
   (fun i=>Dw (fun p:T=>Aj p) m i)]
 refine Abz rfl (fun a _=>Abz rfl (fun b _=>?_))
 congr 1
 exact AbG rfl (fun i _=>OB hR m i (a i) (b i))
lemma Wo {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι→ℕ)
   (AF:Set.Pairwise (S:Set ι) (fun i j=>(q i).Coprime (q j))) (a b:ℕ):
   a≡b [MOD ∏i∈S,q i]↔∀i∈S,a≡b [MOD q i]:=by
 induction S using Finset.induction with
 | empty=>simp [ModEq,Nat.mod_one]
 | insert i S hi ih=>
   have AB:Set.Pairwise (S:Set ι) (fun i j=>(q i).Coprime (q j)):=
     AF.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have Rf:(q i).Coprime (∏j∈S,q j):=
     Nat.Coprime.prod_right (fun j hj=>AF (Fv i S)
       (GF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul Rf,ih AB]
   simp
lemma KV {W ν:ℕ} (hW:0< W) (S:Finset ℕ)
   (hp:∀p∈S,p.Prime) (Eg:∀p∈S,¬ p∣W) (a:ℕ→ℕ):
   ∃z:ℕ,(∀n,n≡z [MOD W*(∏p∈S,p)]↔
     n≡ν [MOD W]∧∀p∈S,p∣n+a p):=by
 classical
 let L:=insert 0 S
 let q:ℕ→ℕ:=fun p=>if p=0 then W else p
 let r:ℕ→ℕ:=fun p=>if p=0 then ν else p*(a p+1)-a p
 have Bd:0∉S:=fun h=>(hp 0 h).ne_zero rfl
 have hq:∀p∈L,q p≠0:=by
   intro p h
   rcases En.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have DD:=(hp p h).ne_zero
     simpa [q,DD] using DD
 have AF:Set.Pairwise (L:Set ℕ) (fun p s=>(q p).Coprime (q s)):=by
   intro p Gm s hsl AG
   rcases En.mp Gm with (rfl | hps)<;>
     rcases En.mp hsl with (rfl | hss)
   · exact (AG rfl).elim
   · simpa [q,(hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (Eg s hss)).symm
   · simpa [q,(hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (Eg p hps)
   · simpa [q,(hp p hps).ne_zero,(hp s hss).ne_zero] using
       (Nat.coprime_primes (hp p hps) (hp s hss)).mpr AG
 let z:=Nat.chineseRemainderOfFinset r q L hq AF
 refine ⟨z,fun n=>?_⟩
 have Bu:∏p∈L,q p=W*(∏p∈S,p):=by
   rw [show L=insert 0 S from rfl,prod_insert Bd]
   simp only [q,if_pos rfl]
   congr 1
   exact AbG rfl (fun p h=>if_neg (hp p h).ne_zero)
 rw [← Bu,Wo L q AF]
 have C9:(∀p∈L,n≡(z:ℕ) [MOD q p])↔∀p∈L,n≡r p [MOD q p]:=
   ⟨fun h p hp=>(h p hp).trans (z.2 p hp),fun h p hp=>(h p hp).trans (z.2 p hp).symm⟩
 rw [C9]
 have Ej:∀p∈S,(n≡r p [MOD q p])↔p∣n+a p:=by
   intro p hps
   have pp:=hp p hps
   have A1:a p≤ p*(a p+1):=by
     have:=Nat.mul_le_mul_right (a p+1) pp.one_le
     omega
   have B1:p∣r p+a p:=by
     rw [show r p=p*(a p+1)-a p from if_neg pp.ne_zero,Nat.sub_add_cancel A1]
     exact dvd_mul_right _ _
   have hz:=modEq_zero_iff_dvd.mpr B1
   change (n≡r p [MOD if p=0 then W else p])↔_
   rw [if_neg pp.ne_zero,← modEq_zero_iff_dvd]
   exact ⟨fun h=>(h.add_right _).trans hz,
     fun h=>ModEq.add_right_cancel' _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_,fun p hp=>(Ej p hp).mp (h p (GF hp))⟩
   simpa [q,r] using h 0 (Fv _ _)
 · rintro ⟨hn,hs⟩ p hp
   rcases En.mp hp with (rfl | hp)
   · simpa [q,r] using hn
   · exact (Ej p hp).mpr (hs p hp)
lemma Na {W ν:ℕ} (S:Finset ℕ)
   (hp:∀p∈S,p.Prime) (hn:∀p∈S,¬ p∣W) (a:ℕ→ℕ)
   {z c:ℕ} (hz:z≡ν [MOD W]∧∀p∈S,p∣z+a p)
   (hc:(ν+c).Coprime W)
   (AP:∀p∈S,a p % p≠c % p):
   (z+c).Coprime (W*∏p∈S,p):=by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p,AK,IG,Lw⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
   have DV:=((hz.1.of_dvd Lw).add_right c).symm.trans (modEq_zero_iff_dvd.mpr IG)
   exact AK.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp DV) Lw |>.trans (by rw [hc.gcd_eq_one]))
 · apply Nat.Coprime.prod_right
   intro p hpS
   rw [Nat.coprime_comm,(hp p hpS).coprime_iff_not_dvd]
   intro IG
   have AM:=modEq_zero_iff_dvd.mpr (hz.2 p hpS)
   have Ca:=modEq_zero_iff_dvd.mpr IG
   exact AP p hpS (ModEq.add_left_cancel' z (AM.trans Ca.symm))
lemma YZ {x y:ℝ} (hx:0≤ x) (B9:x≤ y)
   (q a c:ℕ):
   (∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q]),Bn (n+c))=
     CP (y+c) q (a+c)-CP (x+c) q (a+c):=by
 classical
 let P:ℕ→ Prop:=fun p=>p.Prime∧p≡a+c [MOD q]
 let I:=(Ah (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:=((Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q])).filter
   (fun n=>(n+c).Prime)
 have he:(∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q]),Bn (n+c))=
     ∑n∈S,Aa ((n+c:ℕ):ℝ):=by simp only [S,AbI,Bn]
 rw [he]
 have Ix:(∑n∈S,Aa ((n+c:ℕ):ℝ))=∑p∈I,Aa p:=by
   refine sum_nbij' (fun n=>n+c) (fun p=>p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases Abw.mp hn with ⟨hn,A4⟩
     rcases Abw.mp hn with ⟨hn,ha⟩
     rcases Ax.mp hn with ⟨hl,hu⟩
     exact Abw.mpr ⟨Ax.mpr ⟨by omega,by omega⟩,
       A4,ha.add_right c⟩
   · intro p hp
     obtain ⟨hi,A4,ha⟩:=Abw.mp hp
     obtain ⟨hl,hu⟩:=Ax.mp hi
     have L5:p-c+c=p:=by omega
     have DV:p-c≡a [MOD q]:=ModEq.add_right_cancel' c (L5.symm ▸ ha)
     exact Abw.mpr ⟨Abw.mpr
       ⟨Ax.mpr ⟨by omega,by omega⟩,DV⟩,L5.symm ▸ A4⟩
   · intro n _
     omega
   · intro p hp
     have hl:=(Ax.mp (Abw.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [Ix,CP,CP,Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans B9)]
 let B:=(Ag (⌊x⌋₊+c+1)).filter P
 let A:=(Ag (⌊y⌋₊+c+1)).filter P
 change _=(∑p∈A,Aa p)-∑p∈B,Aa p
 have Abn:=floor_mono B9
 have hu:B∪I=A:=by
   ext n
   simp only [B,I,A,ET,Abw,AE,Ax]
   constructor
   · rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
     · exact ⟨by omega,hp⟩
     · exact ⟨by omega,hp⟩
   · rintro ⟨hh,hp⟩
     by_cases h:n≤⌊x⌋₊+c
     · exact Or.inl ⟨by omega,hp⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
 have hd:Disjoint B I:=by
   apply Ey.mpr
   intro p hp Ao
   have hl:=AE.mp (Abw.mp hp).1
   have hr:=(Ax.mp (Abw.mp Ao).1).1
   omega
 rw [← hu,sum_union hd,add_sub_cancel_left]
lemma MU {x y:ℝ} (hx:0≤ x) (B9:x≤ y)
   {q a c:ℕ} (hq:0< q) (ha:(a+c).Coprime q):
   |(∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡a [MOD q]),Bn (n+c)) -
     (y-x)/(q.totient:ℝ)|≤
     AY (y+c) q+AY (x+c) q:=by
 rw [YZ hx B9]
 have he:CP (y+c) q (a+c)-CP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ)=
   (CP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (CP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):=by
   rw [sub_div,add_div,add_div]
   ring
 rw [he]
 have BE:=abs_sub_le
   (CP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (CP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [AcN,zero_sub,abs_neg] at BE
 exact BE.trans (Ack (Kv hq ha) (Kv hq ha))
lemma FE {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card≤1):
   s=∅ ∨∃i,s={i}:=by
 rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i,Finset.Subset.antisymm (fun j hj=>GG.mpr
     (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def AX {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ:=
 if r.card≤1∧d⊆r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def Bm {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ:=
 if d∪e=∅ then 1
 else if (d∪e).card=1∧Ay m (d∪e)=d∪e
   then (m.elim p (fun _=>p-1))⁻¹ else 0
lemma Ft {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι→ℝ):
   (∑d:Finset ι,AX p ∅ d*f d)=f ∅:=by
 rw [sum_eq_single ∅]
 · simp [AX]
 · intro d _ hd
   have hn:¬d⊆∅:=fun h=>hd (Finset.subset_empty.mp h)
   simp [AX,hn]
 · simp
lemma Em {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι→ℝ):
   (∑d:Finset ι,AX p {i} d*f d)=(p-1)⁻¹*(f ∅-p*f {i}):=by
 classical
 rw [← sum_subset (s₁:=(Af.filter (fun d:Finset ι=>d⊆{i})))
   (AbR _ _)]
 · have he:(Af.filter (fun d:Finset ι=>d⊆{i}))={∅,{i}}:=by
     ext d
     simp only [Abw,AI,true_and,En,GG]
     constructor
     · intro hd
       by_cases hi:i∈d
       · exact Or.inr (Finset.Subset.antisymm hd (Finset.singleton_subset_iff.mpr hi))
       · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
           (fun j hj=>hi ((GG.mp (hd hj)) ▸ hj)))
     · rintro (rfl | rfl)<;> simp
   rw [he,sum_insert (by simp),Finset.sum_singleton]
   simp [AX]
   ring
 · intro d _ hd
   have hn:¬ d⊆{i}:=fun h=>hd (Abw.mpr ⟨AI _,h⟩)
   simp [AX,hn]
lemma C1 {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι):
   Ay m {i}=if some i=m then ∅ else {i}:=by
 by_cases h:some i=m
 · subst m
   simp [Ay]
 · cases m with
   | none=>simp [Ay]
   | some j=>
     rw [if_neg h]
     ext a
     have AC:i≠j:=fun he=>h (congrArg some he)
     simp [Ay,CM,GG,and_iff_right_of_imp
       (fun ha:a=i=>ha ▸ AC)]
lemma GK {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι):
   Bm p m (∅:Finset ι) ∅ =1:=by simp [Bm]
lemma pairMean_union_singleton {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d∪e={i}):
   Bm p m d e=if some i=m then 0 else (m.elim p (fun _=>p-1))⁻¹:=by
 unfold Bm
 rw [h,C1]
 by_cases hi:some i=m<;> simp [hi]
lemma WG {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (AC:i≠j):
   Bm p m {i} {j}=0:=by
 have EO:({i}∪{j}:Finset ι).card=2:=by
   rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using AC)]
   simp
 have he:({i}∪{j}:Finset ι)≠∅:=fun h=>by simp [h] at EO
 unfold Bm
 rw [if_neg he,if_neg (fun h=>by have:=h.1;omega)]
lemma V6 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι):
   (∑d:Finset ι,∑e:Finset ι,AX p a d*AX p b e *
     Bm p m d e)=Cm p m (a,b):=by
 classical
 by_cases ha:a.card≤1
 · by_cases hb:b.card≤1
   · let q:=m.elim p (fun _=>p-1)
     let M:=Bm p m
     let C:=AX (ι:=ι) p
     have A5:(∑d:Finset ι,∑e:Finset ι,C a d*C b e*M d e)=
         ∑d:Finset ι,C a d*(∑e:Finset ι,C b e*M d e):=by
       refine Abz rfl (fun d _=>?_)
       simp only [AbE,AcF]
     change (∑d:Finset ι,∑e:Finset ι,C a d*C b e*M d e)=_
     rw [A5]
     rcases FE ha with (rfl | ⟨i,rfl⟩)<;>
       rcases FE hb with (rfl | ⟨j,rfl⟩)
     · cases m<;> simp [C,M,Ft,GK,Cm,Ay]
     · dsimp only [C,M]
       rw [Ft,Em,GK,
         pairMean_union_singleton p m (by simp:(∅:Finset ι)∪{j}={j})]
       by_cases h:some j=m<;>
         simp [Cm,C1,h,show Ay m (∅:Finset ι)=∅ by cases m<;> simp [Ay],
           Acr]<;> ring_nf<;> simp
     · dsimp only [C,M]
       rw [Em]
       simp_rw [Ft]
       rw [GK,pairMean_union_singleton p m (by simp:({i}:Finset ι)∪∅ ={i})]
       by_cases h:some i=m<;>
         simp [Cm,C1,h,show Ay m (∅:Finset ι)=∅ by cases m<;> simp [Ay],
           Acr]<;> ring_nf<;> simp
     · dsimp only [C,M]
       rw [Em]
       simp_rw [Em]
       rw [GK,
         pairMean_union_singleton p m (by simp:(∅:Finset ι)∪{j}={j}),
         pairMean_union_singleton p m (by simp:({i}:Finset ι)∪∅ ={i})]
       by_cases AC:i=j
       · subst j
         rw [pairMean_union_singleton p m (by simp:({i}:Finset ι)∪{i}={i})]
         by_cases hi:some i=m<;>
           simp [Cm,C1,hi,Acr,pow_succ]<;> ring
       · rw [WG p m AC]
         by_cases hi:some i=m<;> by_cases hj:some j=m
         · exact (AC (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [Cm,C1,hi,hj,Ne.symm AC,Finset.inter_singleton,
           Acr,pow_succ]<;> ring
   · simp [AX,Cm,hb]
 · simp [AX,Cm,ha]
def AZ {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β→ℝ) (y:(β→ Finset ι)→ℝ)
   (d:β→ Finset ι):ℝ:=
 ∑r:β→ Finset ι,y r*∏j:β,AX (p j) (r j) (d j)
def HQ (β ι:Type*):
   ((β→ Finset ι)×(β→ Finset ι)) ≃ (β→ Finset ι×Finset ι) where
 toFun d j:=(d.1 j,d.2 j)
 invFun z:=(fun j=>(z j).1,fun j=>(z j).2)
 left_inv d:=Prod.ext rfl rfl
 right_inv z:=funext (fun _=>Prod.eta _)
lemma O2 {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β→ℝ) (y:(β→ Finset ι)→ℝ) (m:Option ι):
   (∑d:β→ Finset ι,∑e:β→ Finset ι,
     AZ p y d*AZ p y e *
       ∏j:β,Bm (p j) m (d j) (e j))=
     ∑a:β→ Finset ι×Finset ι,y (fun j=>(a j).1)*y (fun j=>(a j).2) *
       ∏j:β,Cm (p j) m (a j):=by
 classical
 rw [← Fintype.sum_prod_type' (fun (d e:β→ Finset ι)=>
   AZ p y d*AZ p y e *
     ∏j:β,Bm (p j) m (d j) (e j))]
 calc
   (∑d:(β→ Finset ι)×(β→ Finset ι),AZ p y d.1 *
     AZ p y d.2*∏j:β,Bm (p j) m (d.1 j) (d.2 j))=
       ∑z:β→ Finset ι×Finset ι,
         AZ p y (fun j=>(z j).1)*AZ p y (fun j=>(z j).2) *
           ∏j:β,Bm (p j) m (z j).1 (z j).2:=by
     exact EW (HQ β ι) _ _ (fun _=>rfl)
   _=∑r:β→ Finset ι,∑s:β→ Finset ι,y r*y s *
       ∏j:β,Cm (p j) m (r j,s j):=by
     unfold AZ
     rw [JV y y
       (fun j r (z:Finset ι×Finset ι)=>AX (p j) r z.1)
       (fun j s (z:Finset ι×Finset ι)=>AX (p j) s z.2)
       (fun j z=>Bm (p j) m z.1 z.2)]
     refine Abz rfl (fun r _=>Abz rfl (fun s _=>?_))
     congr 1
     refine AbG rfl (fun j _=>?_)
     rw [sum_prod_type]
     exact V6 (p j) m (r j) (s j)
   _=_:=by
     rw [← Fintype.sum_prod_type' (fun (r s:β→ Finset ι)=>
       y r*y s*∏j:β,Cm (p j) m (r j,s j))]
     exact EW (HQ β ι) _ _ (fun _=>rfl)
def Kk {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β→ Finset ι) (i:ι):Finset β:=
 Af.filter (fun p=>i∈a p)
def Bf {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T→ Finset ι):Finset T:=
 Af.filter (fun p=>a p≠∅)
lemma YC {T:Finset ℕ}
   (hT:∀p∈T,0< p) {s t:Finset T} (Jz:s⊆t):
   Am s≤ Am t:=
 Finset.prod_le_prod_of_subset_of_one_le' Jz (fun p _ _=>hT p p.2)
lemma X8 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀p∈T,0< p) (a:T→ Finset ι):
   Am (Bf a)≤
     ∏i:ι,Am (Kk a i):=by
 classical
 unfold Am Bf Kk
 simp only [prod_filter]
 rw [Finset.prod_comm]
 refine Finset.prod_le_prod' (fun p _=>?_)
 rw [← prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,AbO]
 by_cases h:a p=∅
 · simp [h]
 · rw [if_pos h]
   have hc:1≤(a p).card:=Finset.card_pos.mpr (D3.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (Nat.pow_le_pow_right (hT p p.2) hc)
def AW {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι→ Fin L)→ℝ) (a:T→ Finset ι):ℝ:=
 DJ R c (fun i=>Am (Kk a i))
lemma HZ {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀p∈T,0< p) {L:ℕ} (hL:0< L) {R:ℝ} (hR:1≤ R)
   (c:(ι→ Fin L)→ℝ) (hc:∀a,L< ∑i,((a i).val+1)→ c a=0)
   {r:T→ Finset ι} (hr:AW R c r≠0):
   (Am (Bf r):ℝ)≤ R:=by
 by_contra! h
 apply hr
 unfold AW
 apply Y4 hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast X8 hT r
lemma H9 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀p∈T,0< p) (y:(T→ Finset ι)→ℝ) (R:ℝ)
   (hy:∀r,y r≠0→(Am (Bf r):ℝ)≤ R)
   {d:T→ Finset ι} (hd:AZ (fun p:T=>(p:ℕ)) y d≠0):
   (∀p,(d p).card≤1)∧(Am (Bf d):ℝ)≤ R:=by
 classical
 obtain ⟨r,hr⟩:∃r:T→ Finset ι,y r*∏p:T,
     AX (p:ℕ) (r p) (d p)≠0:=by
   by_contra! hh
   exact hd (AbS (fun r _=>hh r))
 have Gq:∀p:T,(r p).card≤1∧d p⊆r p:=by
   intro p
   by_contra h
   have Bd:AX (p:ℕ) (r p) (d p)=0:=if_neg h
   exact hr (by rw [prod_eq_zero (AI p) Bd,AcI])
 have Jw:y r≠0:=fun h=>hr (by rw [h,AcJ])
 have AB:Bf d⊆Bf r:=by
   intro p hp
   have Eb:=(Abw.mp hp).2
   apply Abw.mpr
   refine ⟨AI _,fun he=>?_⟩
   exact Eb (Finset.subset_empty.mp (he ▸ (Gq p).2))
 exact ⟨fun p=>(BY (Gq p).2).trans (Gq p).1,
   (Acd.mpr (YC hT AB)).trans (hy r Jw)⟩
def AR (W L:ℕ) (R:ℝ):ℝ:=
 ((W.totient:ℝ)/(W:ℝ))*Aa R/(L:ℝ)
lemma KD {W L:ℕ} (hW:0< W) (hL:0< L) {R:ℝ} (hR:1< R):
   0< AR W L R:=
 Acx (Acu (Acx (Ar.mpr (Acb.mpr hW)) (Ar.mpr hW))
   (Dq hR)) (Ar.mpr hL)
lemma HS {W L:ℕ} (hW:0< W) (hL:0< L):
   Tendsto (AR W L) atTop atTop:=by
 have DZ:(0:ℝ)< W.totient/(W:ℝ):=
   Acx (Ar.mpr (Acb.mpr hW)) (Ar.mpr hW)
 have ht:=tendsto_log_atTop.const_mul_atTop DZ
 exact ht.atTop_div_const (Ar.mpr hL)
lemma Nl {W L:ℕ} (hW:0< W) (j:Fin L):
   Tendsto (fun R:ℝ=>BQ W R j/AR W L R) atTop (𝓝 1):=by
 obtain ⟨C,_,hC⟩:=V8 hW
 have hL:0< L:=Nat.zero_lt_of_lt j.isLt
 have Hh:∀ᶠ R:ℝ in atTop,|BQ W R j-AR W L R|≤ C:=by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (fun R:ℝ=>
     (BQ W R j-AR W L R)/AR W L R) atTop (𝓝 0):=
   tendsto_bdd_div_atTop_nhds_zero
     (Hh.mono (fun t h=>(abs_le.mp h).1))
     (Hh.mono (fun t h=>(abs_le.mp h).2))
     (HS hW hL)
 have EN:=ht.add (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop:Filter ℝ)))
 have he:(fun R:ℝ=>(BQ W R j-AR W L R)/AR W L R+1)
     =ᶠ[atTop] (fun R:ℝ=>BQ W R j/AR W L R):=by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div,div_self (KD hW hL hR).ne',sub_add_cancel]
 simpa only [AcK] using EN.congr' he
def Cl {ι:Type*} [Fintype ι] (m:Option ι):ℕ:=
 Fintype.card ι+m.elim 0 (fun _=>1)
lemma N6 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι→ Fin L)→ℝ) (m:Option ι) (u:ℝ) (x:Fin L→ℝ):
   Bs c m (fun j=>u*x j)=
     u^Cl m*Bs c m x:=by
 classical
 have Bu:(∏i:ι,u*(if some i=m then u else 1))=u^Cl m:=by
   rw [AbN,AbO,AbT]
   cases m with
   | none=>simp [Cl]
   | some j=>
     rw [show (∏i:ι,if some i=some j then u else 1)=u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [Cl,pow_succ]
 unfold Bs
 simp only [AbE]
 refine Abz rfl (fun a _=>Abz rfl (fun b _=>?_))
 have C9:∀i:ι,
     (if some i=m then (u*x (a i))*(u*x (b i))
       else if a i=b i then u*x (a i) else 0)=
     (u*(if some i=m then u else 1)) *
       (if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0):=by
   intro i
   by_cases hi:some i=m
   · simp only [hi,if_true]
     ring
   · by_cases Bb:a i=b i<;> simp [hi,Bb]
 simp only [C9,AbN,Bu]
 ring
lemma YY {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0< W) (c:(ι→ Fin L)→ℝ) (m:Option ι):
   Tendsto (fun R:ℝ=>Bs c m (fun j=>BQ W R j/AR W L R))
     atTop (𝓝 (Bs c m (fun _=>1))):=by
 unfold Bs
 apply tendsto_finsetSum _ (fun a _=>?_)
 apply tendsto_finsetSum _ (fun b _=>?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _=>?_)
 have AM:=Nl hW (a i)
 have Ca:=Nl hW (b i)
 by_cases hi:some i=m
 · simpa only [hi,if_true] using AM.mul Ca
 · by_cases Bb:a i=b i
   · simpa only [hi,if_false,Bb,if_true] using AM
   · simpa only [hi,if_false,Bb] using
       (tendsto_const_nhds (x:=(0:ℝ)) (f:=(atTop:Filter ℝ)))
lemma N4 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι→ Fin L)→ℝ):
   Bs c (none:Option ι) (fun _=>1)=∑a:ι→ Fin L,(c a)^2:=by
 classical
 unfold Bs
 simp only [Option.some_ne_none,if_false]
 refine Abz rfl (fun a _=>?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have AG:¬ ∀i,a i=b i:=fun h=>hb (funext h).symm
   obtain ⟨i,hi⟩:=not_forall.mp AG
   rw [prod_eq_zero (AI i) (if_neg hi),AcI]
 · simp
lemma YH {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
   (a:ι→σ) (m:ι) (c:(ι→σ)→ℝ):
   (∑b∈(Af:Finset (ι→σ)).filter (fun b=>∀i,i≠m→ a i=b i),c b)=
     ∑j:σ,c (update a m j):=by
 classical
 refine sum_nbij' (fun b:ι→σ=>b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact Abw.mpr ⟨AI _,fun i hi=>(update_of_ne hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact (Abw.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact ((Abw.mp hb).2 i hi).symm
lemma N5 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι→ Fin L)→ℝ) (m:ι) (j₀:Fin L):
   Bs c (some m) (fun _=>1)=
     ∑a∈(Af:Finset (ι→ Fin L)).filter (fun a=>a m=j₀),
       (∑j:Fin L,c (update a m j))^2:=by
 classical
 unfold Bs
 have Bu (a b:ι→ Fin L):
     (∏i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=
       if ∀i,i≠m→ a i=b i then 1 else 0:=by
   by_cases h:∀i,i≠m→ a i=b i
   · rw [if_pos h]
     apply Finset.prod_eq_one
     intro i _
     by_cases hi:i=m
     · simp [hi]
     · simp [hi,h i hi]
   · rw [if_neg h]
     obtain ⟨i,hh⟩:=not_forall.mp h
     have hi:i≠m:=fun he=>hh (fun hn=>(hn he).elim)
     have Bb:a i≠b i:=fun he=>hh (fun _=>he)
     exact prod_eq_zero (AI i) (by simp [hi,Bb])
 change (∑a:ι→ Fin L,∑b:ι→ Fin L,c a*c b *
   ∏i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=_
 simp_rw [Bu,AcF,← AbE]
 have F3 (a:ι→ Fin L):
     (∑b:ι→ Fin L,c b*(if ∀i,i≠m→ a i=b i then 1 else 0))=
       ∑j:Fin L,c (update a m j):=by
   simp only [mul_ite,AcH,AcI]
   rw [← AbI]
   exact YH a m c
 simp_rw [F3]
 let U:=(Af:Finset (ι→ Fin L)).filter (fun a=>a m=j₀)
 let e:(ι→ Fin L) ≃ U×Fin L:=
   { toFun:=fun a=>(⟨update a m j₀,by simp [U]⟩,a m)
     invFun:=fun af=>update af.1 m af.2
     left_inv:=fun a=>by
       funext i
       by_cases hi:i=m<;> simp [hi,update_of_ne]
     right_inv:=fun af=>by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:(af.1:ι→ Fin L) m=j₀:=(Abw.mp af.1.2).2
         by_cases hi:i=m<;> simp [hi,ha,update_of_ne]
       · simp }
 have Al:(∑a:ι→ Fin L,c a*∑j:Fin L,c (update a m j))=
     ∑af:U×Fin L,c (update af.1 m af.2) *
       ∑j:Fin L,c (update af.1 m j):=by
   apply EW e
   intro a
   change c a*(∑j:Fin L,c (update a m j))=
     c (update (update a m j₀) m (a m)) *
       ∑j:Fin L,c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [Al,sum_prod_type]
 change _=∑a∈U,_
 rw [Finset.sum_subtype U (fun _=>Iff.rfl)]
 refine Abz rfl (fun a _=>?_)
 change (∑y:Fin L,c (update (a:ι→ Fin L) m y) *
   ∑j:Fin L,c (update (a:ι→ Fin L) m j))=_
 rw [← AbD,pow_two]
lemma V5 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2≤ p) (d:Finset ι):
   (∑r:Finset ι,|AX p r d|)≤(1+(p-1)⁻¹)^Fintype.card ι:=by
 classical
 let w:=(p-1)⁻¹
 have hw:0≤ w:=inv_nonneg.mpr (by linarith)
 by_cases hd:d.card≤1
 · rcases FE hd with (rfl | ⟨i,rfl⟩)
   · rw [← Kj w]
     refine Aby (fun r _=>?_)
     unfold AX
     split
     · rw [Finset.card_empty,pow_zero,AcH,Acl (pow_nonneg hw _)]
     · rw [abs_zero]
       exact pow_nonneg hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p=1+w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
         ring
       simp only [AX,Finset.card_singleton,le_refl,Finset.Subset.rfl,and_self,
         if_true,pow_one,abs_mul,abs_neg,Acl (show 0≤(p-1)⁻¹ from hw),Acl (show 0≤ p by linarith)]
       change w*p≤(1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card≤1∧({i}:Finset ι)⊆r):=by
         rintro ⟨hc,AB⟩
         exact hr (Finset.eq_of_subset_of_card_le AB (by simpa using hc)).symm
       rw [AX,if_neg h,abs_zero]
     · simp
 · have hz:∀r:Finset ι,AX p r d=0:=by
     intro r
     unfold AX
     rw [if_neg (fun h=>hd ((BY h.2).trans h.1))]
   simp only [hz,abs_zero,Finset.sum_const_zero]
   exact pow_nonneg (by linarith) _
lemma KW {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀p∈T,2≤ p) (y:(T→ Finset ι)→ℝ) {C:ℝ} (hC:0≤ C)
   (hy:∀r,|y r|≤ C) (d:T→ Finset ι):
   |AZ (fun p:T=>(p:ℕ)) y d|≤
     C*(∏p:T,(1+Aj p))^Fintype.card ι:=by
 classical
 unfold AZ
 calc
     _≤∑r:T→ Finset ι,|y r*∏p:T,AX (p:ℕ) (r p) (d p)|:=
       abs_sum_le_sum_abs _ _
     _≤∑r:T→ Finset ι,C*∏p:T,|AX (p:ℕ) (r p) (d p)|:=by
       refine Aby (fun r _=>?_)
       rw [abs_mul,Finset.abs_prod]
       exact Ak (hy r) (AbJ (fun _ _=>Acm _))
     _=C*∏p:T,(∑a:Finset ι,|AX (p:ℕ) a (d p)|):=by
       rw [← AbE,← Er (fun (p:T) (r:Finset ι)=>
         |AX (p:ℕ) r (d p)|)]
     _≤_:=by
       rw [← prod_pow]
       apply Ae _ hC
       refine AbQ (fun p _=>AbA (fun _ _=>Acm _)) (fun p _=>?_)
       exact V5 (by exact_mod_cast hT p p.2) (d p)
lemma Ya {T:Finset ℕ} (hT:∀p∈T,0< p)
   (s t:Finset T):
   Am (s∪t)≤ Am s*Am t:=by
 classical
 have he:=Finset.prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p:T=>(p:ℕ))
 change Am (s∪t)*Am (s∩t)=
   Am s*Am t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (AbL (fun p _=>hT p p.2))
lemma OC {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀p∈T,2≤ p) {R:ℝ} (hR:0≤ R) (S:Finset (T→ Finset ι))
   (hS:∀d∈S,(∀p,(d p).card≤1)∧(Am (Bf d):ℝ)≤ R):
   (S.card:ℝ)≤ R*(∏p:T,(1+Aj p))^Fintype.card ι:=by
 classical
 let g:T→ Finset ι→ℝ:=fun p d=>(Aj p)^d.card
 have SU:∀p:T,0≤ Aj p:=by
   intro p
   have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
   exact inv_nonneg.mpr (by linarith)
 calc
   _=∑_d∈S,(1:ℝ):=by simp
   _≤∑d∈S,R*∏p:T,g p (d p):=by
     refine Aby (fun d hd=>?_)
     obtain ⟨EP,P5⟩:=hS d hd
     have Cq:(0:ℝ)< Am (Bf d):=by exact Ar.mpr (AbL (fun p _=>by have:=hT p p.2;omega))
     have Bu:((Am (Bf d):ℕ):ℝ)⁻¹≤∏p:T,g p (d p):=by
       rw [Am,cast_prod,← prod_inv_distrib,Bf,prod_filter]
       refine AbQ (fun p _=>by split<;> positivity) (fun p _=>?_)
       by_cases hp:d p=∅
       · simp [hp,g]
       · have hc:(d p).card=1:=le_antisymm (EP p)
           (Finset.card_pos.mpr (D3.mpr hp))
         simp only [if_pos hp,g,hc,pow_one]
         have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1=(Am (Bf d):ℝ) *
           (Am (Bf d):ℝ)⁻¹:=(mul_inv_cancel₀ Cq.ne').symm
       _≤ R*(∏p:T,g p (d p)):=Acj P5 Bu (inv_nonneg.mpr Cq.le) hR
   _≤∑d:T→ Finset ι,R*∏p:T,g p (d p):=
     Abx (subset_univ _) (fun d _ _=>
       Aci hR (AbJ (fun p _=>pow_nonneg (SU p) _)))
   _=_:=by
     rw [← AbE,← Er g,← prod_pow]
     simp only [g,Kj]
def BG {ι:Type*} {T:Finset ℕ}
   (h:ι→ℕ) (n:ℕ) (d:T→ Finset ι):ℝ:=by
 classical
 exact if ∀p:T,∀i∈d p,(p:ℕ)∣n+h i then 1 else 0
lemma M4 {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι→ℕ) (n:ℕ) (d e:T→ Finset ι):
   BG h n d*BG h n e=
     BG h n (fun p=>d p∪e p):=by
 classical
 have he:(∀p:T,∀i∈d p∪e p,(p:ℕ)∣n+h i)↔
     (∀p:T,∀i∈d p,(p:ℕ)∣n+h i)∧(∀p:T,∀i∈e p,(p:ℕ)∣n+h i):=by
   constructor
   · exact fun hh=>⟨fun p i hi=>hh p i (Finset.mem_union_left _ hi),
       fun p i hi=>hh p i (Finset.mem_union_right _ hi)⟩
   · rintro ⟨hd,he⟩ p i hi
     exact (ET.mp hi).elim (hd p i) (he p i)
 unfold BG
 by_cases hd:∀p:T,∀i∈d p,(p:ℕ)∣n+h i
 · by_cases CI:∀p:T,∀i∈e p,(p:ℕ)∣n+h i
   · rw [if_pos hd,if_pos CI,if_pos (he.mpr ⟨hd,CI⟩),AcG]
   · rw [if_pos hd,if_neg CI,if_neg (fun h=>CI (he.mp h).2),AcI]
 · rw [if_neg hd,if_neg (fun h=>hd (he.mp h).1),AcJ]
def CC {ι:Type*} (h:ι→ℕ) (m:Option ι) (n:ℕ):ℝ:=
 m.elim 1 (fun i=>Bn (n+h i))
def Fz {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι→ℕ) (coeff:(T→ Finset ι)→ℝ) (n:ℕ):ℝ:=
 ∑d:T→ Finset ι,coeff d*BG h n d
lemma YP {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι→ℕ) (coeff:(T→ Finset ι)→ℝ) (S:Finset ℕ) (m:Option ι):
   (∑n∈S,Fz h coeff n^2*CC h m n)=
     ∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e *
       ∑n∈S,BG h n (fun p=>d p∪e p)*CC h m n:=by
 classical
 calc
   _=∑n∈S,∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e *
         (BG h n (fun p=>d p∪e p)*CC h m n):=by
     refine Abz rfl (fun n _=>?_)
     rw [pow_two,Fz,Finset.sum_mul_sum,AbD]
     simp only [AbD]
     refine Abz rfl (fun d _=>Abz rfl (fun e _=>?_))
     rw [← M4]
     ring
   _=_:=by
     rw [AbC]
     refine Abz rfl (fun d _=>?_)
     rw [AbC]
     refine Abz rfl (fun e _=>?_)
     rw [AbE]
def BF {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T→ Finset ι):ℕ:=
 W*Am (Bf d)
lemma J1 {W:ℕ} {T:Finset ℕ}
   (hp:∀p∈T,p.Prime) (Eg:∀p∈T,¬ p∣W) (s:Finset T):
   (W*Am s).totient=W.totient*∏p∈s,((p:ℕ)-1):=by
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have Dz:Am s=∏p∈s.map e,p:=by rw [prod_map];rfl
 have A4:∀p∈s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=mem_map.mp pp
   exact hp p p.2
 have AF:W.Coprime (Am s):=
   Nat.Coprime.prod_right (fun p _=>((hp p p.2).coprime_iff_not_dvd.mpr (Eg p p.2)).symm)
 rw [Nat.totient_mul AF,Dz,Nat.totient_eq_div_primeFactors_mul (∏p∈s.map e,p),
   primeFactors_prod A4,Nat.div_self (AbL (fun p hp=>(A4 p hp).pos)),
   AcG,prod_map]
 rfl
lemma M3 {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0< W) (hp:∀p∈T,p.Prime) (d:T→ Finset ι):
   0< BF W d:=
 HH hW (AbL (fun p _=>(hp p p.2).pos))
def Dt {ι:Type*} (h:ι→ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ:=
 m.elim 2 (fun i=>AY (y+h i) q+AY (x+h i) q)
lemma Yl {ι:Type*} (h:ι→ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0≤ Dt h m x y q:=by
 cases m with
 | none=>norm_num [Dt]
 | some i=>exact Acy (Dd _ _) (Dd _ _)
lemma Yn {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0< W) (h:ι→ℕ) (AF:∀i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤ x) (B9:x≤ y) (FN:R≤ x)
   (AP:∀p∈An W R,Injective (fun i=>h i % p))
   (m:Option ι) (d:An W R→ Finset ι):
   |(∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡ν [MOD W]),
     BG h n d*CC h m n) -
     ((y-x)/(m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))) *
     (∏p:An W R,Bm (p:ℕ) m (d p) ∅)|≤
     Dt h m x y (BF W d):=by
 classical
 let T:=An W R
 let P:=Bf d
 let Q:=BF W d
 let I:=(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡ν [MOD W])
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have hp:∀p∈T,p.Prime:=fun p hp=>By hp
 have hn:∀p∈T,¬ p∣W:=fun p hp=>DI hp
 by_cases hg:∀p:T,(d p).card≤1∧Ay m (d p)=d p
 · let iₚ:(p:T)→ p∈P→ι:=fun p hp=>
     (D3.mpr (Abw.mp hp).2).choose
   have Di (p:T) (hp:p∈P):iₚ p hp∈d p:=
     (D3.mpr (Abw.mp hp).2).choose_spec
   let a:ℕ→ℕ:=fun p=>
     if hp:p∈T then if hs:(⟨p,hp⟩:T)∈P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p∈P):a p=h (iₚ p hs):=by
     unfold a
     rw [dif_pos p.2,dif_pos hs]
   have hQ:Q=W*∏p∈P.map e,p:=by
     rw [prod_map]
     rfl
   obtain ⟨z,hz⟩:=KV (ν:=ν) hW (P.map e)
     (fun p Ao=>by obtain ⟨p,_,rfl⟩:=mem_map.mp Ao;exact hp p p.2)
     (fun p Ao=>by obtain ⟨p,_,rfl⟩:=mem_map.mp Ao;exact hn p p.2) a
   rw [← hQ] at hz
   have Ej:∀n:ℕ,
       (∀p:T,∀j∈d p,(p:ℕ)∣n+h j)↔
         ∀p∈P.map e,p∣n+a p:=by
     intro n
     constructor
     · intro hh p Ao
       obtain ⟨p,hs,rfl⟩:=mem_map.mp Ao
       change (p:ℕ)∣n+a p
       rw [ha p hs]
       exact hh p _ (Di p hs)
     · intro hh p j hj
       have hs:p∈P:=Abw.mpr ⟨AI _,
         fun h=>by simpa [h] using hj⟩
       have B1:=hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at B1
       rwa [card_le_one.mp (hg p).1 _ (Di p hs) _ hj] at B1
   have A5:(∑n∈I,BG h n d*CC h m n)=
       ∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡z [MOD Q]),CC h m n:=by
     have Al:I.filter (fun n=>∀p:T,∀j∈d p,(p:ℕ)∣n+h j)=
         (Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡z [MOD Q]):=by
       ext n
       simp only [I,Abw,Ej,hz,and_assoc]
     simp only [BG,ite_mul,AcG,AcJ]
     rw [← AbI,Al]
   have I9:(∏p:T,Bm (p:ℕ) m (d p) ∅)=
       ∏p∈P,(m.elim (p:ℝ) (fun _=>(p:ℝ)-1))⁻¹:=by
     rw [show P=Af.filter (fun p=>d p≠∅) from rfl,prod_filter]
     refine AbG rfl (fun p _=>?_)
     by_cases hu:d p=∅
     · simp [hu,GK]
     · have hc:(d p).card=1:=le_antisymm (hg p).1
         (Finset.card_pos.mpr (D3.mpr hu))
       simp [Bm,hu,hc,(hg p).2]
   rw [A5,I9]
   have Cp:=M3 hW hp d
   cases m with
   | none=>
     simp only [CC,Dt,Option.elim_none,AbH,nsmul_eq_mul,AcH]
     have Gs:(y-x)/(W:ℝ)*∏p∈P,(↑(p:ℕ):ℝ)⁻¹=(y-x)/(Q:ℝ):=by
       rw [prod_inv_distrib,Acr,AcF,← mul_inv]
       congr 1
       simp only [Q,BF,Am,P,Acf,cast_prod]
     rw [Gs]
     exact XW hx B9 Cp
   | some j=>
     simp only [CC,Dt,Option.elim_some]
     have Gs:(y-x)/(W.totient:ℝ)*∏p∈P,((↑(p:ℕ):ℝ)-1)⁻¹=
         (y-x)/(Q.totient:ℝ):=by
       rw [prod_inv_distrib,Acr,AcF,← mul_inv]
       congr 1
       rw [show Q=W*Am P from rfl,J1 hp hn,
         Acf,cast_prod]
       congr 1
       apply congrArg (fun x:ℝ=>(W.totient:ℝ)*x)
       exact AbG rfl (fun p _=>by rw [Ev (hp p p.2).one_le,Acg])
     rw [Gs]
     apply MU hx B9 Cp
     change (z+h j).Coprime Q
     rw [hQ]
     have GA:=(hz z).mp (ModEq.refl _)
     apply Na _ (fun p Ao=>by
       obtain ⟨p,_,rfl⟩:=mem_map.mp Ao
       exact hp p p.2) (fun p Ao=>by
       obtain ⟨p,_,rfl⟩:=mem_map.mp Ao
       exact hn p p.2) a GA (AF j)
     intro p hs
     obtain ⟨p,Ao,rfl⟩:=mem_map.mp hs
     change a p % (p:ℕ)≠h j % (p:ℕ)
     rw [ha p Ao]
     intro he
     have hj:iₚ p Ao=j:=AP p p.2 he
     have hi:=Di p Ao
     rw [hj,← (hg p).2,HO] at hi
     exact hi.1 rfl
 · obtain ⟨p,EL⟩:=not_forall.mp hg
   have AG:d p≠∅:=by
     intro h
     apply EL
     rw [h]
     cases m<;> simp [Ay]
   have Jp:Bm (p:ℕ) m (d p) ∅ =0:=by
     simp only [Bm,Finset.union_empty,if_neg AG]
     rw [if_neg (fun hh=>EL ⟨hh.1.le,hh.2⟩)]
   have Bd:∑n∈I,BG h n d*CC h m n=0:=by
     refine AbS (fun n Gc=>?_)
     by_cases hs:∀q:T,∀i∈d q,(q:ℕ)∣n+h i
     · rw [BG,if_pos hs,AcG]
       have hc:(d p).card≤1:=card_le_one.mpr (fun i hi j hj=>by
         apply AP p p.2
         exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have EG:Ay m (d p)≠d p:=fun he=>EL ⟨hc,he⟩
       cases m with
       | none=>exact (EG rfl).elim
       | some j=>
         have hj:j∈d p:=by
           by_contra h
           exact EG (erase_eq_of_notMem h)
         have DR:=hs p j hj
         have Je:x<(n:ℝ):=
           (Nat.floor_lt hx).mp (Ax.mp (Abw.mp Gc).1).1
         have Jk:((p:ℕ):ℝ)≤ R:=
           (Acd.mpr (Ax.mp (mem_of_mem_filter _ p.2)).2).trans
             (Ach (by
               by_contra! Eh
               have h0:=Nat.floor_eq_zero.mpr (show R<1 by linarith)
               have DA:=(Ax.mp (mem_of_mem_filter _ p.2)).2
               have Cq:=(hp p p.2).pos
               omega))
         have BK:(p:ℕ)< n+h j:=by
           have Uf:(p:ℕ)< n:=by exact_mod_cast Jk.trans_lt (FN.trans_lt Je)
           omega
         have Jg:¬ (n+h j).Prime:=by
           intro A4
           rcases (Nat.dvd_prime A4).mp DR with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact if_neg Jg
     · rw [BG,if_neg hs,AcJ]
   rw [Bd,prod_eq_zero (AI p) Jp,AcI,AcN,abs_zero]
   exact Yl _ _ _ _ _
lemma Nw {α:Type*} [Fintype α] (coeff:α→ℝ)
   (obs pred err:α×α→ℝ) {B:ℝ} (hB:0≤ B) (hc:∀d,|coeff d|≤ B)
   (he:∀d,|obs d-pred d|≤ err d):
   |(∑d:α×α,coeff d.1*coeff d.2*obs d) -
     ∑d:α×α,coeff d.1*coeff d.2*pred d|≤
     B^2*∑d∈(Af.filter (fun d=>coeff d≠0))×ˢ
       (Af.filter (fun d=>coeff d≠0)),err d:=by
 classical
 let S:=(Af:Finset α).filter (fun d=>coeff d≠0)
 let f:α×α→ℝ:=fun d=>coeff d.1*coeff d.2*(obs d-pred d)
 have BR:(∑d:α×α,coeff d.1*coeff d.2*obs d) -
     (∑d:α×α,coeff d.1*coeff d.2*pred d)=∑d:α×α,f d:=by
   rw [← AbK]
   exact Abz rfl (fun _ _=>(mul_sub ..).symm)
 rw [BR,← sum_subset (s₁:=S×ˢ S) (s₂:=Af) (subset_univ _)]
 · calc
     _≤∑d∈S×ˢ S,|f d|:=abs_sum_le_sum_abs _ _
     _≤∑d∈S×ˢ S,B^2*err d:=by
       refine Aby (fun d _=>?_)
       simp only [f,abs_mul,pow_two]
       exact Acj (Acj (hc _) (hc _) (Acm _) hB) (he d) (Acm _)
         (Aci hB hB)
     _=_:=(AbE ..).symm
 · intro d _ hd
   have Bd:coeff d.1=0∨coeff d.2=0:=by
     by_contra! hn
     exact hd (Fw.mpr ⟨Abw.mpr ⟨AI _,hn.1⟩,
       Abw.mpr ⟨AI _,hn.2⟩⟩)
   rcases Bd with h | h<;> simp [f,h]
lemma WH {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):
   Bm p m d e=Bm p m (d∪e) ∅:=by
 simp only [Bm,Finset.union_empty]
def CX {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(An W R→ Finset ι)→ℝ) (m:Option ι):ℝ:=
 ∑a:An W R→ Finset ι×Finset ι,y (fun p=>(a p).1)*y (fun p=>(a p).2) *
   ∏p:An W R,Cm (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma Ym {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0< W) (h:ι→ℕ) (AF:∀i,(ν+h i).Coprime W)
   {R x y:ℝ} (hx:0≤ x) (B9:x≤ y) (FN:R≤ x)
   (AP:∀p∈An W R,Injective (fun i=>h i % p))
   (a:(An W R→ Finset ι)→ℝ)
   (m:Option ι) {B:ℝ} (hB:0≤ B)
   (FU:∀d,|AZ (fun p:An W R=>(p:ℕ)) a d|≤ B):
   let T:=An W R;
   let coeff:=AZ (fun p:T=>(p:ℕ)) a;
   let S:Finset (T→ Finset ι):=Af.filter (fun d=>coeff d≠0);
   let I:=(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡ν [MOD W]);
   |(∑n∈I,Fz h coeff n^2*CC h m n) -
     ((y-x)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ)))*CX W R a m|≤
     B^2*(∑de∈S×ˢ S,Dt h m x y (BF W (fun p=>de.1 p∪de.2 p))):=by
 classical
 dsimp only
 let T:=An W R
 let coeff:=AZ (fun p:T=>(p:ℕ)) a
 let I:=(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡ν [MOD W])
 let F:=(y-x)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))
 let obs:(T→ Finset ι)×(T→ Finset ι)→ℝ:=fun de=>
   ∑n∈I,BG h n (fun p=>de.1 p∪de.2 p)*CC h m n
 let pred:(T→ Finset ι)×(T→ Finset ι)→ℝ:=fun de=>
   F*∏p:T,Bm (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T→ Finset ι)×(T→ Finset ι)→ℝ:=fun de=>
   Dt h m x y (BF W (fun p=>de.1 p∪de.2 p))
 have he:∀de,|obs de-pred de|≤ err de:=by
   intro de
   unfold obs pred err
   have CI:(∏p:T,Bm (p:ℕ) m (de.1 p) (de.2 p))=
       ∏p:T,Bm (p:ℕ) m (de.1 p∪de.2 p) ∅ :=
     AbG rfl (fun p _=>WH _ _ _ _)
   rw [CI]
   exact Yn hW h AF hx B9 FN AP m _
 change |(∑n∈I,Fz h coeff n^2*CC h m n) -
   F*CX W R a m|≤_
 rw [YP,CX,← O2]
 have Ji:(∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e*obs (d,e))=
     ∑de:(T→ Finset ι)×(T→ Finset ι),coeff de.1*coeff de.2*obs de:=
   (Fintype.sum_prod_type' (fun (d e:T→ Finset ι)=>coeff d*coeff e*obs (d,e))).symm
 have Jn:F*(∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e *
     ∏p:T,Bm (p:ℕ) m (d p) (e p))=
     ∑de:(T→ Finset ι)×(T→ Finset ι),coeff de.1*coeff de.2*pred de:=by
   rw [sum_prod_type]
   simp only [AbE]
   exact Abz rfl (fun d _=>Abz rfl (fun e _=>by unfold pred;ring))
 change |(∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e*obs (d,e)) -
   F*(∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e *
     ∏p:T,Bm (p:ℕ) m (d p) (e p))|≤_
 rw [Ji,Jn]
 exact Nw coeff obs pred err hB FU he
lemma X9 {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T→ Finset ι):
   Bf (fun p=>d p∪e p)=Bf d∪Bf e:=by
 classical
 ext p
 simp [Bf,Finset.union_eq_empty]
 tauto
lemma HL {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀p∈T,0< p) (S:Finset (T→ Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀d∈S,(Am (Bf d):ℝ)≤ R)
   (E:ℕ→ℝ) (hE:∀q,0≤ E q):
   (∑de∈S×ˢ S,E (BF W (fun p=>de.1 p∪de.2 p)))≤
     ∑s∈(Af:Finset (Finset T)).filter (fun s=>(Am s:ℝ)≤ R^2),
       ((Fintype.card (Finset ι×Finset ι):ℝ)^s.card)*E (W*Am s):=by
 classical
 let P:((T→ Finset ι)×(T→ Finset ι))→ Finset T:=
   fun de=>Bf de.1∪Bf de.2
 let Z:=(Af:Finset (Finset T)).filter (fun s=>(Am s:ℝ)≤ R^2)
 have Dz:∀de∈S×ˢ S,P de∈Z:=by
   intro de hde
   obtain ⟨hd,he⟩:=Fw.mp hde
   have Jd:=Ab8 (α:=ℝ) (Am (Bf de.2))
   have hR:0≤ R:=Jd.trans (hS _ he)
   refine Abw.mpr ⟨AI _,?_⟩
   have hu:=(Acd.mpr (Ya hT _ _):
     ((Am (P de):ℕ):ℝ)≤
       ↑(Am (Bf de.1)*Am (Bf de.2)))
   rw [Acf] at hu
   exact hu.trans ((Acj (hS _ hd) (hS _ he) Jd hR).trans_eq ((pow_two R).symm))
 simp only [BF,X9]
 change (∑de∈S×ˢ S,E (W*Am (P de)))≤_
 rw [← Finset.sum_fiberwise_of_maps_to' Dz (fun s=>E (W*Am s))]
 refine Aby (fun s _=>?_)
 let F:=(S×ˢ S).filter (fun de=>P de=s)
 change (∑_de∈F,E (W*Am s))≤_
 rw [AbH,nsmul_eq_mul]
 apply Ak _ (hE _)
 have Ci:Injective (fun de:F=>
     fun p:s=>((de.val.1 p,de.val.2 p):Finset ι×Finset ι)):=by
   intro de de' h
   apply Subtype.ext
   have hs:P de.val=s:=(Abw.mp de.2).2
   have Gr:P de'.val=s:=(Abw.mp de'.2).2
   have Bd (de:(T→ Finset ι)×(T→ Finset ι)) (he:P de=s) {p:T}
       (hp:p∉s):de.1 p=∅ ∧de.2 p=∅:=by
     have hh:p∉P de:=he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Finset.mem_union_left _ (Abw.mpr ⟨AI _,hd⟩))
     · by_contra hd
       exact hh (Finset.mem_union_right _ (Abw.mpr ⟨AI _,hd⟩))
   have DC (p:T):(de.val.1 p,de.val.2 p)=(de'.val.1 p,de'.val.2 p):=by
     by_cases hp:p∈s
     · exact congrFun h ⟨p,hp⟩
     · obtain ⟨AM,Ca⟩:=Bd _ hs hp
       obtain ⟨JU,VX⟩:=Bd _ Gr hp
       rw [AM,Ca,JU,VX]
   exact Prod.ext (funext (fun p=>congrArg Prod.fst (DC p)))
     (funext (fun p=>congrArg Prod.snd (DC p)))
 have B6:=Fintype.card_le_of_injective _ Ci
 rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at B6
 exact_mod_cast B6
lemma YB {T:Finset ℕ} (hp:∀p∈T,p.Prime):
   Injective (Am (T:=T)):=by
 let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
 have A4 (s:Finset T):∀p∈s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(Am s).primeFactors=s.map e:=by
   rw [show Am s=∏p∈s.map e,p by rw [prod_map];rfl,
     primeFactors_prod (A4 s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he,← he,h]
lemma WM {W:ℕ} {T:Finset ℕ}
   (hW:0< W) (hp:∀p∈T,p.Prime) (Eg:∀p∈T,¬ p∣W)
   (K:ℕ) (Z:Finset (Finset T)):
   (∑s∈Z,((K:ℝ)^s.card)^2/((W*Am s).totient:ℝ))≤
     (1/(W.totient:ℝ))*(∏p:T,(1+Aj p))^(K^2):=by
 let w:T→ℝ:=fun p=>Aj p
 let z:T→ℝ:=fun p=>(K:ℝ)^2*w p
 have El:(0:ℝ)< W.totient:=Ar.mpr (Acb.mpr hW)
 have hw:∀p:T,0≤ w p:=fun p=>CL (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*Am s).totient:ℝ)=
     (1/(W.totient:ℝ))*∏p∈s,z p:=by
   rw [J1 hp Eg,Acf,cast_prod]
   have Bu:(∏p∈s,(((p:ℕ)-1:ℕ):ℝ))=(∏p∈s,(((p:ℕ):ℝ)-1)):=by
     refine AbG (rfl:s=s) (fun (p:T) _=>?_)
     rw [Ev (hp p p.2).one_le,Acg]
   rw [Bu]
   unfold z w Aj
   rw [AbN,AbO,prod_inv_distrib,
     ← pow_mul,AcE s.card 2,pow_mul,Acr,mul_inv,one_div]
   ring
 simp_rw [he,← AbE]
 apply Ae _ (one_div_nonneg.mpr El.le)
 calc
   _≤∑s:Finset T,∏p∈s,z p:=
     Abx (subset_univ _)
       (fun s _ _=>AbJ (fun p _=>Aci (Acp _) (hw p)))
   _=∏p:T,(1+z p):=by simpa only [Finset.powerset_univ] using (prod_one_add (f:=z) Af).symm
   _≤_:=by
     rw [← prod_pow]
     refine AbQ (fun p _=>Acy zero_le_one (Aci (Acp _) (hw p))) (fun p _=>?_)
     have h:=one_add_mul_le_pow (a:=w p) (show -2≤ w p by linarith [hw p]) (K^2)
     simpa [z,cast_pow] using h
lemma ZE {α:Type*} (S:Finset α)
   (q:α→ℕ) (hq:Set.InjOn q S) (w:α→ℝ) {x:ℝ} (hx:2≤ x) {Q:ℕ}
   (hQ:(Q:ℝ)≤ x) (Dz:∀s∈S,q s∈Ai 1 Q):
   (∑s∈S,w s*AY x (q s))^2≤
     (∑q∈Ai 1 Q,AY x q)*((2*Aa x+1)*x) *
     ∑s∈S,(w s)^2/((q s).totient:ℝ):=by
 classical
 let E:=AY x
 have hE:∀j,0≤ E j:=Dd x
 have hs:∑s∈S,E (q s)≤∑j∈Ai 1 Q,E j:=by
   rw [← sum_image hq]
   exact Abx
     (fun j hj=>by obtain ⟨s,hs,rfl⟩:=D2.mp hj;exact Dz s hs)
     (fun j _ _=>hE j)
 have hg:∑s∈S,(w s)^2*E (q s)≤
     ((2*Aa x+1)*x)*∑s∈S,(w s)^2/((q s).totient:ℝ):=by
   rw [AbE]
   refine Aby (fun s hs=>?_)
   obtain ⟨hl,hu⟩:=Av.mp (Dz s hs)
   have h:=Zv hx hl ((Acd.mpr hu).trans hQ)
   exact (Ae h (Acp _)).trans_eq (by ring)
 have Bk:0≤ Aa x:=Db (by linarith)
 calc
   _≤(∑s∈S,E (q s))*∑s∈S,(w s)^2*E (q s):=by
     exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _=>hE (q s))
       (fun s _=>Aci (Acp _) (hE (q s))) (fun s _=>by ring_nf;exact le_rfl)
   _≤_:=by
     rw [AcF]
     exact Acj hs hg (AbA (fun s _=>Aci (Acp _) (hE (q s))))
       (AbA (fun j _=>hE j))
lemma ZF {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0≤ x) (hl:1≤ l) (hC:0≤ C) (hD:0≤ D)
   (hA:0≤ A) (hB:0≤ B)
   (ha:A≤ C*x/l^(d+2*j+1)) (hb:B≤ D*l^d)
   (hz:z^2≤ A*((2*l+1)*x)*B):
   z≤ Ac (3*C*D)*(x/l^j):=by
 have Hq:0< l:=by linarith
 have Hk:0≤ C*x/l^(d+2*j+1):=Acw (Aci hC hx) (by positivity)
 have Aat:0≤ D*l^d:=Aci hD (pow_nonneg Hq.le _)
 have hm:(2*l+1)*x≤3*l*x:=Ak (by linarith) hx
 have Bh:z^2≤(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):=by
   apply hz.trans
   exact Acj (Acj ha hm (by positivity) Hk) hb hB
     (Aci Hk (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d)=
     (3*C*D)*(x/l^j)^2:=by
   have S8:l^(2*j)=(l^j)^2:=by rw [← pow_mul,Nat.mul_comm]
   rw [pow_add,pow_add,S8,pow_one,div_pow]
   field_simp
 rw [he] at Bh
 have C8:0≤3*C*D:=by positivity
 have Hy:0≤ Ac (3*C*D)*(x/l^j):=by positivity
 apply le_of_abs_le
 rw [← Acl Hy,← sq_le_sq]
 rw [mul_pow,sq_sqrt C8]
 exact Bh
lemma ZD (Ch:EX) (d j:ℕ):
   ∃B C:ℝ,0≤ C∧∀{α:Type} (S:Finset α) (q:α→ℕ) (w:α→ℝ)
     {t D:ℝ} {Q:ℕ},2≤ t→1≤ Aa t→(Q:ℝ)≤ t→
     Q≤⌊Ac t/Aa t^B⌋₊→
     Set.InjOn q S→(∀s∈S,q s∈Ai 1 Q)→0≤ D→
     (∑s∈S,(w s)^2/((q s).totient:ℝ))≤ D*(Aa t)^d→
     ∑s∈S,w s*AY t (q s)≤
       Ac (3*C*D)*(t/(Aa t)^j):=by
 have hA:(0:ℝ)<((d+2*j+1:ℕ):ℝ):=by positivity
 obtain ⟨B,C,h⟩:=YV (Ch:=Ch) hA
 refine ⟨B,max C 0,Acs _ _,?_⟩
 intro α S q w t D Q ht Bk hQt hQ Ci Dz hD HC
 have ha:=h t ht Q hQ
 rw [AbY] at ha
 have QN:∑q∈Ai 1 Q,AY _ q≤
     max C 0*t/(Aa t)^(d+2*j+1):=ha.trans
   (B0 (Ak (Act _ _) (by linarith)) (by positivity))
 exact ZF (show 0≤ t by linarith) Bk (Acs _ _) hD
   (AbA (fun _ _=>Dd _ _))
   (AbA (fun s _=>Acw (Acp _) (Ab8 _)))
   QN HC (ZE S q Ci w ht hQt Dz)
def BZ {α:Type*} [Fintype α] (c:α→ℝ):ℝ:=
 1+∑a:α,|c a|
lemma Ex {α:Type*} [Fintype α] (c:α→ℝ):
   0< BZ c:=by
 unfold BZ
 linarith [AbA (s:=(Af:Finset α)) (fun a _=>Acm (c a))]
lemma FB {α:Type*} [Fintype α] (c:α→ℝ) (a:α):
   |c a|≤ BZ c:=
 (Finset.single_le_sum (fun a _=>Acm (c a)) (AI a)).trans
   (by unfold BZ;linarith)
def Bp (W:ℕ) (R:ℝ):ℝ:=
 ∏p∈An W R,(1+Aj p)
lemma EV (W:ℕ) (R:ℝ):1≤ Bp W R:=
 Finset.one_le_prod (fun p hp=>by linarith [CL (By hp)])
lemma GP (W:ℕ) (R:ℝ):
   (∏p:An W R,(1+Aj p))=Bp W R:=
 (Finset.prod_subtype (An W R) (fun _=>Iff.rfl) (fun p=>1+Aj p)).symm
lemma KU {W:ℕ} (hW:0< W):
   ∃A:ℝ,0< A∧∀R:ℝ,2≤ R→ Bp W R≤ A*Aa R:=by
 obtain ⟨C,hC⟩:=Nc hW
 let ρ:=(W.totient:ℝ)/W
 have DZ:0≤ρ:=by positivity
 let A:=8*ρ+max C 0/Aa 2+1
 have LX:0< Aa 2:=Dq (by norm_num)
 refine ⟨A,by dsimp [A];positivity,fun R hR=>?_⟩
 have hl:0≤ Aa R:=Db (by linarith)
 have hc:max C 0≤ max C 0/Aa 2*Aa R:=by
   calc
     _=max C 0/Aa 2*Aa 2:=(div_mul_cancel₀ _ LX.ne').symm
     _≤_:=Ae (Ab0 (by norm_num) hR)
       (Acw (Acs _ _) LX.le)
 have hh:Bp W R≤8*ρ*Aa R+C:=hC R hR
 dsimp [A]
 linarith [Act C 0]
lemma KR {W L:ℕ} (hW:0< W) (hL:0< L):
   ∀ᶠ R:ℝ in atTop,Bp W R≤(9*(L:ℝ))*AR W L R:=by
 obtain ⟨C,hC⟩:=Nc hW
 have hg:=(HS (L:=1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ),hg] with R hR hc
 have Fi:Bp W R≤8*((W.totient:ℝ)/W)*Aa R+C:=hC R hR
 simp only [AR,Acg,div_one] at hc
 have hl:(L:ℝ)≠0:=cast_ne_zero.mpr hL.ne'
 have he:9*(L:ℝ)*AR W L R=9*((W.totient:ℝ)/W)*Aa R:=by
   unfold AR
   calc
     _=9*((((W.totient:ℝ)/W)*Aa R/L)*L):=by ring
     _=_:=by rw [div_mul_cancel₀ _ hl];ring
 rw [he]
 linarith only [hc,Fi]
lemma WC {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0< U) (hA:0≤ A) (hK:0≤ K) (hC:0≤ C) (Au:0≤ε)
   (h:|a-b|≤ C*A^n*ε) (Pk:A≤ K*U):
   |a/U^n-b/U^n|≤ C*K^n*ε:=by
 rw [← sub_div,abs_div,abs_of_pos (pow_pos hU _),Acq (pow_pos hU _)]
 calc
   _≤ C*A^n*ε:=h
   _≤ C*(K*U)^n*ε:=
     Ak (Ae (pow_le_pow_left₀ hA Pk _) hC) Au
   _=_:=by rw [mul_pow];ring
lemma O0 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0< L) (c:(ι→ Fin L)→ℝ) {ε:ℝ} (Au:0< ε):
   ∃D:ℕ,2≤ D∧∀W:ℕ,0< W→(∀p≤ D,p.Prime→ p∣W)→
     ∀ᶠ R:ℝ in atTop,∀m:Option ι,
       |CX W R (AW R c) m/AR W L R^Cl m -
         Bs c m (fun _=>1)|≤ε:=by
 classical
 let C:=BZ c
 let K:ℝ:=8*Fintype.card (Finset ι×Finset ι)
 let B:ℝ:=C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0≤ B:=by dsimp [B];positivity
 have ht:Tendsto (fun D:ℕ=>K/(D:ℝ)) atTop (𝓝 0):=
   (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop K
 have EN:Tendsto (fun D:ℕ=>B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):=by
   have he:=Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Function.comp_def,AcO,AcI] using (he.sub (tendsto_const_nhds (x:=(1:ℝ)))).const_mul B
 obtain ⟨D,hD,Cj⟩:=((eventually_ge_atTop (2:ℕ)).and
   (EN.eventually (eventually_lt_nhds (show (0:ℝ)< ε/2 by linarith)))).exists
 refine ⟨D,hD,fun W hW Hd=>?_⟩
 apply eventually_all.mpr
 intro m
 let n:=Cl m
 let U:=AR W L
 let Tail:=Real.exp (K/(D:ℝ))-1
 have Hb:0≤ Tail:=AcB.mpr (Real.one_le_exp_iff.mpr (by dsimp [K];positivity))
 have hK:(1:ℝ)≤9*(L:ℝ):=by
   have hh:(1:ℝ)≤ L:=by exact_mod_cast hL
   linarith
 have hn:n≤ Fintype.card ι+1:=by cases m<;> simp [n,Cl]
 have SN:=YY hW c m
 have Fa:∀ᶠ R:ℝ in atTop,
     |Bs c m (fun j=>BQ W R j/U R) -
       Bs c m (fun _=>1)| < ε/2:=by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp SN _ (show (0:ℝ)< ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ),KR hW hL,Fa]
   with R hR hA SO
 have hU:0< U R:=KD hW hL hR
 have Qp:0< U R^n:=pow_pos hU _
 have hC:0≤ C:=(Ex c).le
 let T:=An W R
 let v:(T→ Finset ι×Finset ι)→ℝ:=fun z=>
   AW R c (fun p=>(z p).1)*AW R c (fun p=>(z p).2)
 have hv:∀z,|v z|≤ C^2:=by
   intro z
   dsimp only [v]
   rw [abs_mul,pow_two]
   exact Acj
     (FC hR.le c hC (FB c) _)
     (FC hR.le c hC (FB c) _) (Acm _) hC
 have h:=Pb hD Hd R m v (Acp C) hv
 have hd:(∑z:T→ Finset ι×Finset ι,v z *
     ∏p:T,A9 (Aj p) m (z p))=Bs c m (BQ W R):=
   OE hR.le c m
 rw [hd] at h
 have I4:|CX W R (AW R c) m -
     Bs c m (BQ W R)|≤ C^2*Bp W R^n*Tail:=h
 have Uh:Bs c m (fun j=>BQ W R j/U R)=
     Bs c m (BQ W R)/U R^n:=by
   have he:BQ W R=fun j:Fin L=>U R*(BQ W R j/U R):=by
     funext j
     rw [mul_div_left_comm,div_self hU.ne',AcH]
   have hm:=N6 c m (U R) (fun j=>BQ W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff Qp.ne').mpr (by rw [AcE];exact hm.symm)
 have A3:=WC hU (Acz zero_le_one (EV W R))
   (zero_le_one.trans hK) (Acp C) Hb I4 hA
 rw [← Uh] at A3
 have TT:_≤ B*Tail:=A3.trans
   (Ak (Ae (pow_le_pow_right₀ hK hn) (Acp C)) Hb)
 have BE:=abs_sub_le
   (CX W R (AW R c) m/U R^n)
   (Bs c m (fun j=>BQ W R j/U R))
   (Bs c m (fun _=>1))
 exact BE.trans (by linarith only [TT,SO,Cj])
def Az (X:ℝ):ℝ:=X^(1/8:ℝ)
lemma GU:Tendsto Az atTop atTop:=
 tendsto_rpow_atTop (by norm_num)
lemma M9 {X:ℝ} (hX:0≤ X):
   Az X^(2:ℕ)=X^(1/4:ℝ):=by
 unfold Az
 rw [← AbY,← Ab6 hX]
 norm_num
lemma FI:
   ∀ᶠ X:ℝ in atTop,2≤ Az X∧Az X≤ X/2:=by
 have LO:=(tendsto_rpow_atTop (y:=7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [GU.eventually_ge_atTop 2,LO,eventually_ge_atTop (0:ℝ)]
   with X hX AO E6
 refine ⟨hX,(Acv (by norm_num:(0:ℝ)<2)).mpr ?_⟩
 calc
   Az X*2≤ X^(1/8:ℝ)*X^(7/8:ℝ):=
     Ae AO (by exact zero_le_two.trans hX)
   _=X:=by rw [← Real.rpow_add_of_nonneg E6 (by norm_num) (by norm_num)];norm_num
lemma KS (a:ℝ) {b c:ℝ} (hb:0< b) (hc:0< c):
   ∀ᶠ t:ℝ in atTop,Aa t^a≤ c*t^b:=by
 have ht:=(isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:0≤ Aa t:=Db ht₁
 simpa only [Real.norm_of_nonneg (AbX hn _),
   Real.norm_of_nonneg (AbX (zero_le_one.trans ht₁) _)] using h
lemma OX {A B:ℝ} (hA:0< A):
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ)≤ t∧A*t^(1/4:ℝ)≤ Ac t/Aa t^B:=by
 have AM:=(tendsto_rpow_atTop (y:=3/4) (by norm_num)).eventually_ge_atTop A
 have Ca:=KS B (b:=1/4) (by norm_num) (inv_pos.mpr hA)
 filter_upwards [AM,Ca,eventually_gt_atTop (1:ℝ)] with t ht₁ JI ht
 have Gv:0< t:=by linarith
 have AO:0≤ t^(1/4:ℝ):=AbX Gv.le _
 constructor
 · calc
     A*t^(1/4:ℝ)≤ t^(3/4:ℝ)*t^(1/4:ℝ):=
       Ak ht₁ AO
     _=t:=by rw [← Ab5 Gv];norm_num
 · rw [Acv (AbW (Dq ht) _),sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*Aa t^B≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)):=
       Ae JI (Aci hA.le AO)
     _=t^(1/4:ℝ)*t^(1/4:ℝ):=by rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',AcG]
     _=t^(1/2:ℝ):=by rw [← Ab5 Gv];norm_num
lemma XH {X t:ℝ} (hX:0≤ X) (ht:X/2≤ t):
   Az X^(2:ℕ)≤2*t^(1/4:ℝ):=by
 have EN:0≤ t:=by linarith
 rw [M9 hX]
 calc
   X^(1/4:ℝ)≤(2*t)^(1/4:ℝ):=
     rpow_le_rpow hX (by linarith) (by norm_num)
   _=(2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):=mul_rpow (by norm_num) EN
   _≤_:=by
     refine Ak ?_ (AbX EN _)
     conv_rhs=>rw [← Ab3 (2:ℝ)]
     exact AbV (by norm_num) (by norm_num)
def HR {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι→ Fin L)→ℝ) (h:ι→ℕ):ℕ→ℝ:=
 Fz h (AZ (fun p:An W R=>(p:ℕ)) (AW R c))
def HN (W ν:ℕ) (X:ℝ):Finset ℕ:=
 (Ah ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n=>n≡ν [MOD W])
def CN {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι→ Fin L)→ℝ) (h:ι→ℕ) (m:Option ι):ℝ:=
 ∑n∈HN W ν X,HR W (Az X) c h n^2*CC h m n
lemma Kw {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0< W) (h:ι→ℕ) (AF:∀i,(ν+h i).Coprime W) {X:ℝ}
   (hX:0≤ X) (hR:1≤ Az X) (Io:Az X≤ X/2)
   (AP:∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))
   (c:(ι→ Fin L)→ℝ) (m:Option ι):
   let R:=Az X;
   let T:=An W R;
   let coeff:=AZ (fun p:T=>(p:ℕ)) (AW R c);
   let S:Finset (T→ Finset ι):=Af.filter (fun d=>coeff d≠0);
   |CN W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))) *
       CX W R (AW R c) m|≤
     (BZ c*Bp W R^Fintype.card ι)^2 *
       (∑de∈S×ˢ S,Dt h m (X/2) X (BF W (fun p=>de.1 p∪de.2 p))):=by
 classical
 dsimp only
 let R:=Az X
 let T:=An W R
 let C:=BZ c
 let A:=Bp W R
 have hC:=(Ex c).le
 have hA:=(EV W R).trans' zero_le_one
 have ha:∀d,|AZ (fun p:T=>(p:ℕ)) (AW R c) d|≤ C*A^Fintype.card ι:=by
   intro d
   change _≤ C*Bp W R^Fintype.card ι
   rw [← GP W R]
   exact KW (fun p hp=>(By hp).two_le)
     (AW R c) hC (fun a=>FC hR c hC (FB c) _) d
 have he:=Ym hW h AF (show 0≤ X/2 by linarith)
   (show X/2≤ X by linarith) Io
   (fun p hp=>AP p (By hp) (DI hp))
   (AW R c) m (Aci hC (pow_nonneg hA _)) ha
 dsimp only at he
 rw [show X-X/2=X/2 by ring] at he
 exact he
lemma Ob {C A D t l:ℝ} (hl:0< l) (k:ℕ):
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2)))=
     ((C*A^k)^2*D)*(t/l^2):=by
 have he:l^(2*k)=(l^k)^2:=by rw [← pow_mul,Nat.mul_comm]
 rw [mul_pow,pow_add,he]
 field_simp
 ring
lemma OO {X t l K:ℝ} (hX:0≤ X) (ht:0≤ t) (DY:t≤2*X)
   (hl:1≤ l) (hK:0≤ K) (PE:4*K≤ l):K*(t/l^2)≤ X/2:=by
 have Hq:0< l:=by linarith
 have F6:l≤ l^2:=by nlinarith [Aci Hq.le (AcB.mpr hl)]
 rw [← mul_div_assoc,Acq (sq_pos_of_pos Hq)]
 have AM:=Ae DY hK
 have Ca:=Ak (PE.trans F6) (show 0≤ X/2 by linarith)
 nlinarith only [AM,Ca]
def Ds {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ:=
 (X/2/m.elim (W:ℝ) (fun _=>(W.totient:ℝ))) *
   AR W L (Az X)^Cl m
lemma Yk {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0< W) (hL:0< L) {X:ℝ} (hX:0< X) (m:ι):
   Ds W L X (some m)=
   Ds W L X (none:Option ι)*(Aa X/(8*(L:ℝ))):=by
 have Hc:(W:ℝ)≠0:=cast_ne_zero.mpr hW.ne'
 have El:(W.totient:ℝ)≠0:=cast_ne_zero.mpr (Acb.mpr hW).ne'
 have Lb:(L:ℝ)≠0:=cast_ne_zero.mpr hL.ne'
 simp only [Ds,Cl,Option.elim_some,Option.elim_none,Nat.add_zero,pow_succ]
 have he:AR W L (Az X)=
     ((W.totient:ℝ)/W)*(Aa X/(8*(L:ℝ))):=by
   unfold AR Az
   rw [Ab7 hX]
   field_simp
 rw [he]
 field_simp
lemma Ot {e X α U a b c:ℝ} {d:ℕ}
   (GC:0≤α) (hU:0< U) (hX:X≤ e*(α*U^d))
   (Bb:|a-α*b|≤ X) (QX:|b/U^d-c|≤ e):
   (c-2*e)*(α*U^d)≤ a∧a≤(c+2*e)*(α*U^d):=by
 have Li:0< U^d:=pow_pos hU _
 obtain ⟨hl,hu⟩:=abs_le.mp QX
 have Bt:(c-e)*U^d≤ b:=(Acv Li).mp (by linarith)
 have B3:b≤(c+e)*U^d:=(Acq Li).mp (by linarith)
 have SR:=Ae Bt GC
 have Sf:=Ae B3 GC
 obtain ⟨QL,QS⟩:=abs_le.mp Bb
 constructor<;> nlinarith only [SR,Sf,QL,QS,hX]
lemma Yw {k:ℕ} {I:ℝ} (hI:0< I):
   ∃ε:ℝ,0< ε∧2*ε≤ I∧(k:ℝ)*(2*ε)≤ I/2:=by
 have hk:(0:ℝ)≤ k:=Ab8 k
 let ε:=I/(4*((k:ℝ)+1))
 have Bi:(0:ℝ)<4*((k:ℝ)+1):=by linarith
 refine ⟨ε,Acx hI Bi,?_,?_⟩
 · change 2*(I/(4*((k:ℝ)+1)))≤ I
   rw [← mul_div_assoc,Acq Bi]
   nlinarith [Aci hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1))))≤ I/2
   rw [← mul_div_assoc,← mul_div_assoc,Acq Bi]
   ring_nf
   linarith
-- Pintz rational-shift consecutive-prime extension of MaynardH2 (Credit: @ordinarybob)
lemma OZ (M_target:ℝ):
    ∃(k L:ℕ) (_:2≤ k) (hL:1≤ L) (c:(Fin k→ Fin L)→ℝ),
      (∀a,0≤ c a)∧
      (∀a,L< ∑i:Fin k,((a i).val+1)→ c a=0)∧
      0< ∑a:Fin k→ Fin L,(c a)^2∧
      M_target*(∑a:Fin k→ Fin L,(c a)^2)<
        (1/(L:ℝ))*∑m:Fin k,
          ∑a∈(Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,hL⟩),
            (∑b:Fin L,c (update a m b))^2:=by
  let n:ℕ:=max 2 (ceil (16*max M_target 0+32))
  let B:ℕ:=2^n
  have Jc:2≤ n:=Act _ _
  have Ib:4≤ B:=by
    calc 4=2^2:=by norm_num
      _≤2^n:=Nat.pow_le_pow_right (by norm_num) Jc
  have Lh:8*max M_target 0+16< ∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ):=by
    have h1:=QQ n
    have h2:16*max M_target 0+32≤(n:ℝ):=by
      calc 16*max M_target 0+32
          ≤(ceil (16*max M_target 0+32):ℝ):=le_ceil _
        _≤(n:ℝ):=by exact_mod_cast Acs 2 _
    linarith
  let k:ℕ:=4*B
  let L:ℕ:=ceil (2*(k:ℝ) *
    ((∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)) /
     (∑j∈Ag B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
  obtain ⟨_,AA,c,hc⟩:=Wj M_target B k L Ib rfl Lh rfl
  exact ⟨k,L,by omega,AA,c,hc⟩
-- ### Block 1: Prime-weighted local kernel & model moment upper bound for general shifts
def Bw {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ:=
  if d∪e=∅ then 1
  else if (d∪e).card=1∧Ay m (d∪e)=d∪e then (p-1)⁻¹ else 0
def Ce {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (ab:Finset ι×Finset ι):ℝ:=
  if ab.1.card≤1∧ab.2.card≤1 then
    let a:=Ay m ab.1
    let b:=Ay m ab.2
    ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
      (1+(p^2*(a∩b).card-p*(a.card+b.card:ℕ))/(p-1))
  else 0
lemma GI {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι):
    Bw p m (∅:Finset ι) ∅ =1:=by simp [Bw]
lemma WF {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):
    Bw p m d e=Bw p m (d∪e) ∅ :=by
  simp only [Bw,Finset.union_empty]
lemma GJ {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
    {d e:Finset ι} {i:ι} (h:d∪e={i}):
    Bw p m d e=if some i=m then 0 else (p-1)⁻¹:=by
  unfold Bw
  rw [h,C1]
  by_cases hi:some i=m<;> simp [hi]
lemma WE {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) {i j:ι} (AC:i≠j):
    Bw p m {i} {j}=0:=by
  have EO:({i}∪{j}:Finset ι).card=2:=by
    rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using AC)]
    simp
  have he:({i}∪{j}:Finset ι)≠∅ :=fun h=>by simp [h] at EO
  unfold Bw
  rw [if_neg he,if_neg (fun h=>by have:=h.1;omega)]
lemma V7 {ι:Type*} [Fintype ι] [DecidableEq ι]
    (p:ℝ) (m:Option ι) (a b:Finset ι):
    (∑d:Finset ι,∑e:Finset ι,AX p a d*AX p b e *
      Bw p m d e)=Ce p m (a,b):=by
  classical
  by_cases ha:a.card≤1
  · by_cases hb:b.card≤1
    · let M:=Bw p m
      let C:=AX (ι:=ι) p
      have A5:(∑d:Finset ι,∑e:Finset ι,C a d*C b e*M d e)=
          ∑d:Finset ι,C a d*(∑e:Finset ι,C b e*M d e):=by
        refine Abz rfl (fun d _=>?_)
        simp only [AbE,AcF]
      change (∑d:Finset ι,∑e:Finset ι,C a d*C b e*M d e)=_
      rw [A5]
      rcases FE ha with (rfl | ⟨i,rfl⟩)<;>
        rcases FE hb with (rfl | ⟨j,rfl⟩)
      · cases m<;> simp [C,M,Ft,GI,Ce,Ay]
      · dsimp only [C,M]
        rw [Ft,Em,GI,
          GJ p m (by simp:(∅:Finset ι)∪{j}={j})]
        by_cases h:some j=m
        · simp [Ce,C1,h,
            show Ay m (∅:Finset ι)=∅ by cases m<;> simp [Ay],
            Acr]
        · simp [Ce,C1,h,
            show Ay m (∅:Finset ι)=∅ by cases m<;> simp [Ay],
            Acr];ring_nf;simp
      · dsimp only [C,M]
        rw [Em]
        simp_rw [Ft]
        rw [GI,
          GJ p m (by simp:({i}:Finset ι)∪∅ ={i})]
        by_cases h:some i=m
        · simp [Ce,C1,h,
            show Ay m (∅:Finset ι)=∅ by cases m<;> simp [Ay],
            Acr]
        · simp [Ce,C1,h,
            show Ay m (∅:Finset ι)=∅ by cases m<;> simp [Ay],
            Acr];ring_nf;simp
      · dsimp only [C,M]
        rw [Em]
        simp_rw [Em]
        rw [GI,
          GJ p m (by simp:(∅:Finset ι)∪{j}={j}),
          GJ p m (by simp:({i}:Finset ι)∪∅ ={i})]
        by_cases AC:i=j
        · subst j
          rw [GJ p m (by simp:({i}:Finset ι)∪{i}={i})]
          by_cases hi:some i=m
          · simp [Ce,C1,hi,Acr,pow_succ]
          · simp [Ce,C1,hi,Acr,pow_succ];ring
        · rw [WE p m AC]
          by_cases hi:some i=m<;> by_cases hj:some j=m
          · exact (AC (Option.some.inj (hi.trans hj.symm))).elim
          all_goals (simp [Ce,C1,hi,hj,Ne.symm AC,
            Acr,pow_succ];ring)
    · simp [AX,Ce,hb]
  · simp [AX,Ce,ha]
lemma O3 {β ι:Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (p:β→ℝ) (y:(β→ Finset ι)→ℝ) (m:β→ Option ι):
    (∑d:β→ Finset ι,∑e:β→ Finset ι,
      AZ p y d*AZ p y e *
        ∏j:β,Bw (p j) (m j) (d j) (e j))=
      ∑a:β→ Finset ι×Finset ι,y (fun j=>(a j).1)*y (fun j=>(a j).2) *
        ∏j:β,Ce (p j) (m j) (a j):=by
  classical
  rw [← Fintype.sum_prod_type' (fun (d e:β→ Finset ι)=>
    AZ p y d*AZ p y e *
      ∏j:β,Bw (p j) (m j) (d j) (e j))]
  calc
    (∑d:(β→ Finset ι)×(β→ Finset ι),AZ p y d.1 *
      AZ p y d.2*∏j:β,Bw (p j) (m j) (d.1 j) (d.2 j))=
        ∑z:β→ Finset ι×Finset ι,
          AZ p y (fun j=>(z j).1)*AZ p y (fun j=>(z j).2) *
            ∏j:β,Bw (p j) (m j) (z j).1 (z j).2:=
      EW (HQ β ι) _ _ (fun _=>rfl)
    _=∑r:β→ Finset ι,∑s:β→ Finset ι,y r*y s *
        ∏j:β,Ce (p j) (m j) (r j,s j):=by
      unfold AZ
      rw [JV y y
        (fun j r (z:Finset ι×Finset ι)=>AX (p j) r z.1)
        (fun j s (z:Finset ι×Finset ι)=>AX (p j) s z.2)
        (fun j z=>Bw (p j) (m j) z.1 z.2)]
      refine Abz rfl (fun r _=>Abz rfl (fun s _=>?_))
      congr 1
      refine AbG rfl (fun j _=>?_)
      rw [sum_prod_type]
      exact V7 (p j) (m j) (r j) (s j)
    _=_:=by
      rw [← Fintype.sum_prod_type' (fun (r s:β→ Finset ι)=>
        y r*y s*∏j:β,Ce (p j) (m j) (r j,s j))]
      exact EW (HQ β ι) _ _ (fun _=>rfl)
lemma Yh {ι:Type*} [DecidableEq ι]
    {p:ℝ} (hp:3≤ p) (m:Option ι) (ab:Finset ι×Finset ι):
    |Ce p m ab-A9 ((p-1)⁻¹) m ab|≤
      2*(((p-1)⁻¹)^(2:ℕ)):=by
  obtain ⟨a,b⟩:=ab
  let w:=(p-1)⁻¹
  let a':=Ay m a
  let b':=Ay m b
  have hq:0< p-1:=by linarith
  have Da:0< w:=inv_pos.mpr hq
  have Gz:w≤1:=inv_le_one_of_one_le₀ (by linarith)
  have ha:a'.card≤ a.card:=BY (GQ _ _)
  have hb:b'.card≤ b.card:=BY (GQ _ _)
  have Sj:(a'∩b').card≤ a'.card:=BY Finset.inter_subset_left
  have Sk:(a'∩b').card≤ b'.card:=BY Finset.inter_subset_right
  have Dm:0≤ w^2:=Acp w
  change |(if a.card≤1∧b.card≤1 then
      w^(a.card+b.card) *
        (1+(p^2*(a'∩b').card-p*(a'.card+b'.card:ℕ))/(p-1))
      else 0) -
    (if a' =b' then w^(a.card+b.card-a'.card) else 0)|≤2*w^2
  by_cases EP:a.card≤1∧b.card≤1
  · rw [if_pos EP]
    obtain Bd | DB | EO:a'.card+b'.card=0∨a'.card+b'.card=1∨
        a'.card+b'.card=2:=by omega
    · have FS:a'.card=0:=by omega
      have C5:b'.card=0:=by omega
      have he:a' =b':=(Finset.card_eq_zero.mp FS).trans (Finset.card_eq_zero.mp C5).symm
      have hi:(a'∩b').card=0:=by omega
      rw [Bd,hi,if_pos he,FS]
      simp only [cast_zero,AcI,AcO,zero_div,AcL,AcH,Nat.sub_zero,abs_zero]
      linarith only [Dm]
    · have hi:(a'∩b').card=0:=by omega
      have he:a'≠b':=by intro he;rw [he] at DB;omega
      simp only [DB,hi,Acg,cast_zero,AcI,AcH,zero_sub,
        if_neg he,AcN,abs_mul,abs_of_pos (pow_pos Da _)]
      have Cw:|1+-p/(p-1)|≤ w:=by
        have Al:1+-p/(p-1)=-(p-1)⁻¹:=by
          field_simp [hq.ne']
          ring
        rw [Al,abs_neg,abs_of_pos Da]
      have Cx:2≤ a.card+b.card+1:=by omega
      calc
        _≤ w^(a.card+b.card)*w:=Ae Cw (by positivity)
        _=w^(a.card+b.card+1):=(pow_succ _ _).symm
        _≤ w^2:=pow_le_pow_of_le_one Da.le Gz Cx
        _≤_:=by linarith
    · have Iv:a'.card=1:=by omega
      have BJ:b'.card=1:=by omega
      have Bb:a.card+b.card=2:=by omega
      rw [EO,Bb,Iv]
      norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
      by_cases he:a' =b'
      · have hi:(a'∩b').card=1:=by rw [he,Finset.inter_self,BJ]
        rw [if_pos he,hi,Acg,AcH]
        have JL:w^2*(p-1)=w:=by
          unfold w
          field_simp [hq.ne']
        have Al:w^2*(1+(p^2-p*2)/(p-1))-w=
            w^2*(1+(p^2-p*2)/(p-1)-(p-1)):=by
          rw [mul_sub,JL]
        rw [Al,abs_mul,Acl Dm]
        have Cw:|1+(p^2-p*2)/(p-1)-(p-1)|≤1:=by
          have RM:1+(p^2-p*2)/(p-1)-(p-1)=(p-2)/(p-1):=by
            field_simp [hq.ne']
            ring
          rw [RM,Acl (Acw (by linarith) hq.le)]
          exact (div_le_one₀ hq).mpr (by linarith)
        exact (Ae Cw Dm).trans (by linarith)
      · have hi:(a'∩b').card=0:=by
          by_contra h
          have Sx:(a'∩b').card=1:=by omega
          exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega:
            a'.card≤(a'∩b').card)).symm.trans
            (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega:
              b'.card≤(a'∩b').card)))
        rw [if_neg he,hi,cast_zero,AcI,zero_sub,AcN,abs_mul,Acl Dm]
        have Gp:1≤ p/(p-1)∧p/(p-1)≤3/2:=by
          exact ⟨(Acv hq).mpr (by linarith),(Acq hq).mpr (by linarith)⟩
        have Cw:|1+-(p*2)/(p-1)|≤2:=by
          rw [neg_div,AcE p (2:ℝ),mul_div_assoc,abs_le]
          constructor<;> linarith [Gp.1,Gp.2]
        simpa only [AcE (w^2)] using Ae Cw Dm
  · rw [if_neg EP]
    by_cases he:a' =b'
    · have Cx:2≤ a.card+b.card-a'.card:=by
        rw [← he] at hb
        omega
      rw [if_pos he,zero_sub,abs_neg,abs_of_pos (pow_pos Da _)]
      exact (pow_le_pow_of_le_one Da.le Gz Cx).trans (by linarith)
    · rw [if_neg he,AcN,abs_zero]
      positivity
def Dc {ι:Type*} [Fintype ι] [DecidableEq ι]
    (W:ℕ) (R:ℝ) (y:(An W R→ Finset ι)→ℝ) (m:An W R→ Option ι):ℝ:=
  ∑a:An W R→ Finset ι×Finset ι,y (fun p=>(a p).1)*y (fun p=>(a p).2) *
    ∏p:An W R,Ce (p:ℕ) (m p) (a p)
lemma Wp {ι:Type*} [Fintype ι] [DecidableEq ι]
    {D W:ℕ} (hD:2≤ D) (Hd:∀p≤ D,p.Prime→ p∣W) (R:ℝ)
    (y:(An W R→ Finset ι)→ℝ) {C:ℝ} (hC:0≤ C) (hy:∀a,|y a|≤ C)
    (m:An W R→ Option ι):
    |Dc W R y m|≤
      C^2*Real.exp (8*(Fintype.card (Finset ι×Finset ι):ℝ)/(D:ℝ)) *
        (∏p∈(Af:Finset (An W R)).filter (fun p=>(m p).isSome),(1+Aj p)) *
        Bp W R ^ Fintype.card ι:=by
  classical
  let T:=An W R
  let K:ℝ:=Fintype.card (Finset ι×Finset ι)
  let v:(T→ Finset ι×Finset ι)→ℝ:=fun a=>y (fun p=>(a p).1)*y (fun p=>(a p).2)
  have hv:∀a,|v a|≤ C^2:=by
    intro a
    dsimp only [v]
    rw [abs_mul,pow_two]
    exact Acj (hy _) (hy _) (Acm _) hC
  let b:T→ℝ:=fun p=>(1+Aj p)^(Fintype.card ι+(m p).elim 0 (fun _=>1))
  let δ:T→ℝ:=fun p=>∑ab:Finset ι×Finset ι,
    |Ce (p:ℕ) (m p) ab-A9 (Aj p) (m p) ab|
  have BJ:∀p:T,1≤ b p:=fun p=>
    one_le_pow₀ (by linarith [CL (By p.2)])
  have Lt:∀p:T,b p=∑ab:Finset ι×Finset ι,|A9 (Aj p) (m p) ab|:=
    fun p=>(M8 (CL (By p.2)) (m p)).symm
  have BR:=Ku (ι:=T) (α:=fun _=>Finset ι×Finset ι)
    (fun p=>Ce (p:ℕ) (m p)) (fun p=>A9 (Aj p) (m p))
    v (C^2) (Acp C) hv b δ Lt (fun _=>rfl) BJ
  have Aw:∑p:T,δ p≤8*K/(D:ℝ):=by
    calc
      _≤∑p:T,(2*K)*(Aj p)^2:=by
        refine Aby (fun p _=>?_)
        have A4:=By p.2
        have DR:=DI p.2
        have Dy:D<(p:ℕ):=AcP (fun he=>DR (Hd p he A4))
        have Jj:3≤(p:ℕ):=by omega
        calc
          _≤∑_ab:Finset ι×Finset ι,2*(Aj p)^(2:ℕ):=
            Aby (fun ab _=>Yh (by exact_mod_cast Jj) (m p) ab)
          _=_:=by rw [AbH,AbT,nsmul_eq_mul];ring
      _=2*K*∑p∈T,(Aj p)^2:=by
        rw [← AbE]
        exact congrArg (fun x:ℝ=>2*K*x)
          (Finset.sum_subtype T (fun _=>Iff.rfl) (fun p=>(Aj p)^2)).symm
      _≤2*K*(4/(D:ℝ)):=Ae (Nb (by omega) Hd R) (by positivity)
      _=_:=by ring
  have Rw:|∑a:T→ Finset ι×Finset ι,v a*∏p:T,A9 (Aj p) (m p) (a p)|≤
      C^2*∏p:T,b p:=by
    calc
      _≤∑a:T→ Finset ι×Finset ι,|v a*∏p:T,A9 (Aj p) (m p) (a p)|:=
        abs_sum_le_sum_abs _ _
      _≤∑a:T→ Finset ι×Finset ι,C^2*∏p:T,|A9 (Aj p) (m p) (a p)|:=by
        refine Aby (fun a _=>?_)
        rw [abs_mul,Finset.abs_prod]
        exact Ak (hv a) (AbJ (fun _ _=>Acm _))
      _=C^2*∏p:T,∑ab:Finset ι×Finset ι,|A9 (Aj p) (m p) ab|:=by
        rw [← AbE,← Er (fun (p:T) (ab:Finset ι×Finset ι)=>|A9 (Aj p) (m p) ab|)]
      _=C^2*∏p:T,b p:=by
        congr 1
        exact AbG rfl (fun p _=>(Lt p).symm)
  have Un:(∏p:T,b p)=
      (∏p∈(Af:Finset T).filter (fun p=>(m p).isSome),(1+Aj p)) *
        Bp W R ^ Fintype.card ι:=by
    have DC:∀p:T,b p=
        (if (m p).isSome then (1+Aj p) else 1)*(1+Aj p)^Fintype.card ι:=by
      intro p
      dsimp only [b]
      cases hm:m p with
      | none=>simp
      | some i=>simp [pow_succ,AcE]
    simp_rw [DC]
    rw [AbN,← prod_filter,prod_pow,GP]
  have Jo:0≤∏p:T,b p:=AbJ (fun p _=>zero_le_one.trans (BJ p))
  have Ly:|Dc W R y m -
      ∑a:T→ Finset ι×Finset ι,v a*∏p:T,A9 (Aj p) (m p) (a p)|≤
      C^2*(∏p:T,b p)*(Real.exp (8*K/(D:ℝ))-1):=
    BR.trans (Ae (sub_le_sub_right (exp_le_exp.mpr Aw) 1) (Aci (Acp C) Jo))
  have BE:=abs_add_le
    (Dc W R y m -
      ∑a:T→ Finset ι×Finset ι,v a*∏p:T,A9 (Aj p) (m p) (a p))
    (∑a:T→ Finset ι×Finset ι,v a*∏p:T,A9 (Aj p) (m p) (a p))
  rw [sub_add_cancel] at BE
  calc
    |Dc W R y m|
        ≤ C^2*(∏p:T,b p)*(Real.exp (8*K/(D:ℝ))-1)+C^2*(∏p:T,b p):=by
          linarith only [BE,Ly,Rw]
    _=C^2*Real.exp (8*K/(D:ℝ))*(∏p:T,b p):=by ring
    _=_:=by rw [Un];ring
-- ### Block 2: Observed shift moment & uniform Bombieri-Vinogradov error bounds
def Bg {ι:Type*} [Fintype ι] [DecidableEq ι] (h:ι→ℕ) (t p:ℕ):Option ι:=
  if CJ:∃i:ι,t % p=h i % p then some CJ.choose else none
lemma M7 {ι:Type*} [Fintype ι] [DecidableEq ι]
    {h:ι→ℕ} {t p:ℕ} {i:ι} (hm:Bg h t p=some i):
    t % p=h i % p:=by
  unfold Bg at hm
  split_ifs at hm with CJ
  have hi:CJ.choose=i:=Option.some.inj hm
  rw [← hi]
  exact CJ.choose_spec
lemma Yc {ι:Type*} [Fintype ι] [DecidableEq ι]
    {h:ι→ℕ} {t p:ℕ} (AP:Injective (fun i=>h i % p)) {i:ι}
    (AG:some i≠Bg h t p):
    h i % p≠t % p:=by
  intro Al
  apply AG
  have CJ:∃j:ι,t % p=h j % p:=⟨i,Al.symm⟩
  unfold Bg
  rw [dif_pos CJ]
  congr 1
  exact AP (Al.trans CJ.choose_spec)
def DH {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
    (W ν:ℕ) (X:ℝ) (c:(ι→ Fin L)→ℝ) (h:ι→ℕ) (t:ℕ):ℝ:=
  ∑n∈HN W ν X,HR W (Az X) c h n^2*Bn (n+t)
lemma Yo {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
    (hW:0< W) (h:ι→ℕ) {t:ℕ} (DQ:(ν+t).Coprime W)
    {R x y:ℝ} (hx:0≤ x) (B9:x≤ y) (FN:R≤ x)
    (AP:∀p∈An W R,Injective (fun i=>h i % p))
    (d:An W R→ Finset ι):
    |(∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡ν [MOD W]),
      BG h n d*Bn (n+t)) -
      ((y-x)/(W.totient:ℝ)) *
      (∏p:An W R,Bw (p:ℕ) (Bg h t p) (d p) ∅)|≤
      AY (y+t) (BF W d)+AY (x+t) (BF W d):=by
  classical
  let T:=An W R
  let P:=Bf d
  let Q:=BF W d
  let I:=(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡ν [MOD W])
  let e:T ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
  have hp:∀p∈T,p.Prime:=fun p hp=>By hp
  have hn:∀p∈T,¬ p∣W:=fun p hp=>DI hp
  by_cases hg:∀p:T,(d p).card≤1∧Ay (Bg h t p) (d p)=d p
  · let iₚ:(p:T)→ p∈P→ι:=fun p hp=>
      (D3.mpr (Abw.mp hp).2).choose
    have Di (p:T) (hp:p∈P):iₚ p hp∈d p:=
      (D3.mpr (Abw.mp hp).2).choose_spec
    let a:ℕ→ℕ:=fun p=>
      if hp:p∈T then if hs:(⟨p,hp⟩:T)∈P then h (iₚ _ hs) else 0 else 0
    have ha (p:T) (hs:p∈P):a p=h (iₚ p hs):=by
      unfold a
      rw [dif_pos p.2,dif_pos hs]
    have hQ:Q=W*∏p∈P.map e,p:=by
      rw [prod_map]
      rfl
    obtain ⟨z,hz⟩:=KV (ν:=ν) hW (P.map e)
      (fun p Ao=>by obtain ⟨p,_,rfl⟩:=mem_map.mp Ao;exact hp p p.2)
      (fun p Ao=>by obtain ⟨p,_,rfl⟩:=mem_map.mp Ao;exact hn p p.2) a
    rw [← hQ] at hz
    have Ej:∀n:ℕ,
        (∀p:T,∀j∈d p,(p:ℕ)∣n+h j)↔
          ∀p∈P.map e,p∣n+a p:=by
      intro n
      constructor
      · intro hh p Ao
        obtain ⟨p,hs,rfl⟩:=mem_map.mp Ao
        change (p:ℕ)∣n+a p
        rw [ha p hs]
        exact hh p _ (Di p hs)
      · intro hh p j hj
        have hs:p∈P:=Abw.mpr ⟨AI _,fun h=>by simp [h] at hj⟩
        have B1:=hh p (Finset.mem_map_of_mem _ hs)
        rw [ha p hs] at B1
        rwa [card_le_one.mp (hg p).1 _ (Di p hs) _ hj] at B1
    have A5:(∑n∈I,BG h n d*Bn (n+t))=
        ∑n∈(Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡z [MOD Q]),Bn (n+t):=by
      have Al:I.filter (fun n=>∀p:T,∀j∈d p,(p:ℕ)∣n+h j)=
          (Ah ⌊x⌋₊ ⌊y⌋₊).filter (fun n=>n≡z [MOD Q]):=by
        ext n
        simp only [I,Abw,Ej,hz,and_assoc]
      simp only [BG,ite_mul,AcG,AcJ]
      rw [← AbI,Al]
    have I9:(∏p:T,Bw (p:ℕ) (Bg h t p) (d p) ∅)=
        ∏p∈P,((p:ℝ)-1)⁻¹:=by
      rw [show P=Af.filter (fun p=>d p≠∅) from rfl,prod_filter]
      refine AbG rfl (fun p _=>?_)
      by_cases hu:d p=∅
      · simp [hu,GI]
      · have hc:(d p).card=1:=le_antisymm (hg p).1
          (Finset.card_pos.mpr (D3.mpr hu))
        simp [Bw,hu,hc,(hg p).2]
    rw [A5,I9]
    have Cp:=M3 hW hp d
    have Gs:(y-x)/(W.totient:ℝ)*∏p∈P,((↑(p:ℕ):ℝ)-1)⁻¹=(y-x)/(Q.totient:ℝ):=by
      rw [prod_inv_distrib,Acr,AcF,← mul_inv]
      congr 1
      rw [show Q=W*Am P from rfl,J1 hp hn,Acf,cast_prod]
      congr 1
      apply congrArg (fun u:ℝ=>(W.totient:ℝ)*u)
      exact AbG rfl (fun p _=>by rw [Ev (hp p p.2).one_le,Acg])
    rw [Gs]
    apply MU hx B9 Cp
    change (z+t).Coprime Q
    rw [hQ]
    have GA:=(hz z).mp (ModEq.refl _)
    apply Na _
      (fun p Ao=>by obtain ⟨p,_,rfl⟩:=mem_map.mp Ao;exact hp p p.2)
      (fun p Ao=>by obtain ⟨p,_,rfl⟩:=mem_map.mp Ao;exact hn p p.2) a GA DQ
    intro p hs
    obtain ⟨p,Ao,rfl⟩:=mem_map.mp hs
    change a p % (p:ℕ)≠t % (p:ℕ)
    rw [ha p Ao]
    have hi:=Di p Ao
    rw [← (hg p).2,HO] at hi
    exact Yc (AP p p.2) hi.1
  · obtain ⟨p,EL⟩:=not_forall.mp hg
    have AG:d p≠∅ :=by
      intro h0
      apply EL
      rw [h0]
      cases Bg h t p<;> simp [Ay]
    have Jp:Bw (p:ℕ) (Bg h t p) (d p) ∅ =0:=by
      simp only [Bw,Finset.union_empty,if_neg AG]
      rw [if_neg (fun hh=>EL ⟨hh.1.le,hh.2⟩)]
    have Bd:∑n∈I,BG h n d*Bn (n+t)=0:=by
      refine AbS (fun n Gc=>?_)
      by_cases hs:∀q:T,∀i∈d q,(q:ℕ)∣n+h i
      · rw [BG,if_pos hs,AcG]
        have hc:(d p).card≤1:=card_le_one.mpr (fun i hi j hj=>by
          apply AP p p.2
          exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
            (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
        have EG:Ay (Bg h t p) (d p)≠d p:=fun he=>EL ⟨hc,he⟩
        cases hm:Bg h t p with
        | none=>
          rw [hm] at EG
          exact (EG rfl).elim
        | some j=>
          rw [hm] at EG
          have hj:j∈d p:=by
            by_contra Gf
            exact EG (erase_eq_of_notMem Gf)
          have RE:=hs p j hj
          have Ht:t % (p:ℕ)=h j % (p:ℕ):=M7 hm
          have RG:(p:ℕ)∣n+t:=by
            rw [← modEq_zero_iff_dvd]
            have h1:n+t≡n+h j [MOD (p:ℕ)]:=ModEq.add_left n Ht
            exact h1.trans (modEq_zero_iff_dvd.mpr RE)
          have Je:x<(n:ℝ):=
            (Nat.floor_lt hx).mp (Ax.mp (Abw.mp Gc).1).1
          have Jk:((p:ℕ):ℝ)≤ R:=
            (Acd.mpr (Ax.mp (mem_of_mem_filter _ p.2)).2).trans
              (Ach (by
                by_contra! Eh
                have h0:=Nat.floor_eq_zero.mpr (show R<1 by linarith)
                have DA:=(Ax.mp (mem_of_mem_filter _ p.2)).2
                have Cq:=(hp p p.2).pos
                omega))
          have BK:(p:ℕ)< n+t:=by
            have Uf:(p:ℕ)< n:=by exact_mod_cast Jk.trans_lt (FN.trans_lt Je)
            omega
          have Jg:¬ (n+t).Prime:=by
            intro A4
            rcases (Nat.dvd_prime A4).mp RG with h1 | he
            · exact (hp p p.2).ne_one h1
            · omega
          exact if_neg Jg
      · rw [BG,if_neg hs,AcJ]
    rw [Bd,prod_eq_zero (AI p) Jp,AcI,AcN,abs_zero]
    exact Acy (Dd _ _) (Dd _ _)
set_option maxHeartbeats 1500000 in
lemma NK {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
    (hW:0< W) (h:ι→ℕ) {t:ℕ} (DQ:(ν+t).Coprime W) {X:ℝ}
    (_hX:0≤ X) (hR:1≤ Az X) (Io:Az X≤ X/2)
    (AP:∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))
    (c:(ι→ Fin L)→ℝ):
    let R:=Az X;
    let T:=An W R;
    let coeff:=AZ (fun p:T=>(p:ℕ)) (AW R c);
    let S:Finset (T→ Finset ι):=Af.filter (fun d=>coeff d≠0);
    |DH W ν X c h t -
        ((X/2)/(W.totient:ℝ)) *
        Dc W R (AW R c) (fun p=>Bg h t p)|≤
      (BZ c*Bp W R^Fintype.card ι)^2 *
        (∑de∈S×ˢ S,
          (AY (X+t) (BF W (fun p=>de.1 p∪de.2 p)) +
           AY (X/2+t) (BF W (fun p=>de.1 p∪de.2 p)))):=by
  classical
  dsimp only
  let R:=Az X
  let T:=An W R
  let C:=BZ c
  let A:=Bp W R
  let a:=AW (T:=T) R c
  let coeff:=AZ (fun p:T=>(p:ℕ)) a
  let I:=HN W ν X
  let F:=(X/2)/(W.totient:ℝ)
  have hC:=(Ex c).le
  have hA:=(EV W R).trans' zero_le_one
  have ha:∀d,|coeff d|≤ C*A^Fintype.card ι:=by
    intro d
    change _≤ C*Bp W R^Fintype.card ι
    rw [← GP W R]
    exact KW (fun p hp=>(By hp).two_le)
      a hC (fun r=>FC hR c hC (FB c) _) d
  let obs:(T→ Finset ι)×(T→ Finset ι)→ℝ:=fun de=>
    ∑n∈I,BG h n (fun p=>de.1 p∪de.2 p)*Bn (n+t)
  let pred:(T→ Finset ι)×(T→ Finset ι)→ℝ:=fun de=>
    F*∏p:T,Bw (p:ℕ) (Bg h t p) (de.1 p) (de.2 p)
  let err:(T→ Finset ι)×(T→ Finset ι)→ℝ:=fun de=>
    AY (X+t) (BF W (fun p=>de.1 p∪de.2 p)) +
    AY (X/2+t) (BF W (fun p=>de.1 p∪de.2 p))
  have he:∀de,|obs de-pred de|≤ err de:=by
    intro de
    unfold obs pred err
    have CI:(∏p:T,Bw (p:ℕ) (Bg h t p) (de.1 p) (de.2 p))=
        ∏p:T,Bw (p:ℕ) (Bg h t p) (de.1 p∪de.2 p) ∅ :=
      AbG rfl (fun p _=>WF _ _ _ _)
    rw [CI]
    have h1:=Yo hW h DQ (show 0≤ X/2 by linarith)
      (show X/2≤ X by linarith) Io
      (fun p hp=>AP p (By hp) (DI hp)) (fun p=>de.1 p∪de.2 p)
    rw [show X-X/2=X/2 by ring] at h1
    exact h1
  have Cx:DH W ν X c h t=
      ∑de:(T→ Finset ι)×(T→ Finset ι),coeff de.1*coeff de.2*obs de:=by
    have h1:DH W ν X c h t=
        ∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e*obs (d,e):=by
      unfold DH HR
      calc
        _=∑n∈I,∑d:T→ Finset ι,∑e:T→ Finset ι,coeff d*coeff e *
              (BG h n (fun p=>d p∪e p)*Bn (n+t)):=by
          refine Abz rfl (fun n _=>?_)
          rw [pow_two,Fz,Finset.sum_mul_sum,AbD]
          simp only [AbD]
          refine Abz rfl (fun d _=>Abz rfl (fun e _=>?_))
          rw [← M4];ring
        _=_:=by
          rw [AbC]
          refine Abz rfl (fun d _=>?_)
          rw [AbC]
          refine Abz rfl (fun e _=>?_)
          rw [AbE]
    rw [h1,← Fintype.sum_prod_type' (fun d e=>coeff d*coeff e*obs (d,e))]
  have Jn:F*Dc W R a (fun p=>Bg h t p)=
      ∑de:(T→ Finset ι)×(T→ Finset ι),coeff de.1*coeff de.2*pred de:=by
    rw [Dc,← O3]
    rw [sum_prod_type]
    simp only [AbE]
    exact Abz rfl (fun d _=>Abz rfl (fun e _=>by unfold pred;ring))
  rw [Cx,Jn]
  exact Nw coeff obs pred err (Aci hC (pow_nonneg hA _)) ha he
lemma G1 {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
    (hW:0< W) (Ch:EX) (c:(ι→ Fin L)→ℝ)
    {η:ℝ} (VU:(1/2:ℝ)≤η) (VV:η≤1):
    ∀ᶠ X:ℝ in atTop,∀v:ℕ,(v:ℝ)≤ X→
      let R:=Az X;
      let t:=η*X+(v:ℝ);
      (BZ c*Bp W R^Fintype.card ι)^2 *
        (∑s∈(Af:Finset (Finset (An W R))).filter
          (fun s=>(Am s:ℝ)≤ R^2),
          (Fintype.card (Finset ι×Finset ι):ℝ)^s.card *
          AY t (W*Am s))≤ X/2:=by
  classical
  let k:=Fintype.card ι
  let K:=Fintype.card (Finset ι×Finset ι)
  let j:=2*k+2
  let d:=K^2
  let C:=BZ c
  have hC:0≤ C:=(Ex c).le
  obtain ⟨A₀,Ia,Pt⟩:=KU hW
  obtain ⟨B,Cbv,ZV,Bh⟩:=ZD Ch d j
  let D:=(1/(W.totient:ℝ))*A₀^d
  have hD:0≤ D:=by dsimp [D];positivity
  let N:=Ac (3*Cbv*D)
  let Tail:=(C*A₀^k)^2*N
  have Hb:0≤ Tail:=by dsimp [Tail,N];positivity
  have Hc:(0:ℝ)< W:=Ar.mpr hW
  obtain ⟨T₀,Ql⟩:=eventually_atTop.mp
    (OX (B:=B) (show 0<2*(W:ℝ) by positivity))
  let X₀:ℝ:=max (2*T₀) (max 4 (max (2*Real.exp 1) (2*Real.exp (4*Tail))))
  filter_upwards [FI,eventually_ge_atTop X₀]
    with X B7 hXX₀
  intro v hvX
  dsimp only
  let R:=Az X
  let T:=An W R
  let A:=Bp W R
  let t:ℝ:=η*X+(v:ℝ)
  let Z:=(Af:Finset (Finset T)).filter (fun s=>(Am s:ℝ)≤ R^2)
  let Q:=⌊(W:ℝ)*R^(2:ℕ)⌋₊
  let q:Finset T→ℕ:=fun s=>W*Am s
  let w:Finset T→ℝ:=fun s=>(K:ℝ)^s.card
  have Aah:4≤ X:=(Act _ _).trans ((Acs _ _).trans hXX₀)
  have E6:0≤ X:=by linarith
  have Mf:X/2≤ t:=by
    dsimp only [t]
    nlinarith [Aci (AcB.mpr VU) E6,Ab8 (α:=ℝ) v]
  have JI:2≤ t:=by linarith
  have Gv:0≤ t:=by linarith
  have DY:t≤2*X:=by
    dsimp only [t]
    have B8:=Ak VV E6
    linarith only [B8,hvX]
  have Vg:T₀≤ t:=by
    have: 2*T₀≤ X:=(Act _ _).trans hXX₀
    linarith
  have Le:=Ql t Vg
  have LW:1≤ Aa t:=by
    have h1:2*Real.exp 1≤ X:=
      (Act _ _).trans ((Acs _ _).trans ((Acs _ _).trans hXX₀))
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have SY:4*Tail≤ Aa t:=by
    have h1:2*Real.exp (4*Tail)≤ X:=
      (Acs _ _).trans ((Acs _ _).trans ((Acs _ _).trans hXX₀))
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have Lv:(W:ℝ)*R^(2:ℕ)≤(2*(W:ℝ))*t^(1/4:ℝ):=by
    have B8:=Ae (XH E6 Mf) Hc.le
    simpa only [← AcF,AcE (W:ℝ) 2] using B8
  have LA:(Q:ℝ)≤(W:ℝ)*R^(2:ℕ):=Ach (by positivity)
  have Rp:(Q:ℝ)≤ t:=LA.trans (Lv.trans Le.1)
  have Rq:Q≤⌊Ac t/Aa t^B⌋₊:=Ace (LA.trans (Lv.trans Le.2))
  have Qa:R≤ t:=B7.2.trans Mf
  have hA:0≤ A:=zero_le_one.trans (EV W R)
  have K1:A≤ A₀*Aa t:=(Pt R B7.1).trans
    (Ae (Ab0 (by linarith only [B7.1]) Qa) Ia.le)
  have hp:∀p∈T,p.Prime:=fun p hp=>By hp
  have Gf:∀p∈T,¬ p∣W:=fun p hp=>DI hp
  have Ci:Injective q:=fun s t' he=>
    YB hp (Nat.eq_of_mul_eq_mul_left hW he)
  have Dz:∀s∈Z,q s∈Ai 1 Q:=by
    intro s hs
    have DD:0< Am s:=AbL (fun p _=>(hp p p.2).pos)
    refine Av.mpr ⟨HH hW DD,Ace ?_⟩
    change (↑(W*Am s):ℝ)≤_
    rw [Acf]
    exact Ae (Abw.mp hs).2 (Ab8 W)
  have HC:=WM hW hp Gf K Z
  rw [GP] at HC
  have JF:∑s∈Z,(w s)^2/((q s).totient:ℝ)≤ D*Aa t^d:=
    HC.trans (by
      calc
        _≤(1/(W.totient:ℝ))*(A₀*Aa t)^d:=
          Ae (pow_le_pow_left₀ hA K1 _) (by positivity)
        _=_:=by dsimp [D];rw [mul_pow];ring)
  have Pq:∑s∈Z,w s*AY t (q s)≤ N*(t/(Aa t)^j):=
    Bh Z q w JI LW Rp Rq Ci.injOn Dz hD JF
  have hE:0≤∑s∈Z,w s*AY t (q s):=
    AbA (fun s _=>Aci (pow_nonneg (Ab8 K) _) (Dd _ _))
  have Cw:(C*A^k)^2≤(C*(A₀*Aa t)^k)^2:=
    pow_le_pow_left₀ (Aci hC (pow_nonneg hA _))
      (Ae (pow_le_pow_left₀ hA K1 _) hC) 2
  change (C*A^k)^2*(∑s∈Z,w s*AY t (q s))≤ X/2
  calc
    _≤(C*(A₀*Aa t)^k)^2*(N*(t/(Aa t)^j)):=
      Acj Cw Pq hE (Acp _)
    _=Tail*(t/Aa t^2):=Ob (by linarith) k
    _≤_:=OO E6 Gv DY LW Hb SY
lemma OU {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
    (hW:0< W) (hL:0< L)
    (c:(ι→ Fin L)→ℝ) (hc:∀a,L< ∑i,((a i).val+1)→ c a=0):
    ∀ᶠ X:ℝ in atTop,∀(h:ι→ℕ),
      (∀i,(ν+h i).Coprime W)→
      (∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))→
      |CN W ν X c h none -
        (X/2/(W:ℝ)) *
        CX W (Az X) (AW (Az X) c) none|≤ X:=by
  classical
  obtain ⟨A₀,Ia,hA⟩:=KU hW
  let k:=Fintype.card ι
  let C:=BZ c
  let K:=2*C^2*A₀^(4*k)
  have hK:0< K:=by
    have hC:0< C:=Ex c
    dsimp [K]
    positivity
  have Bk:=KS (↑(4*k:ℕ)) (b:=1/2) (by norm_num) (inv_pos.mpr hK)
  filter_upwards [FI,eventually_ge_atTop (1:ℝ),Bk]
    with X B7 hX hlogX
  intro h AF AP
  let R:=Az X
  let A:=Bp W R
  let T:=An W R
  let coeff:=AZ (fun p:T=>(p:ℕ)) (AW R c)
  let S:Finset (T→ Finset ι):=Af.filter (fun d=>coeff d≠0)
  have Dg:1≤ R:=one_le_two.trans B7.1
  have P6:0≤ R:=zero_le_one.trans Dg
  have Pj:0≤ A:=zero_le_one.trans (EV W R)
  have hp:∀p∈T,Nat.Prime p:=fun p hp=>By hp
  have E7:=OC (T:=T) (fun p Ao=>(hp p Ao).two_le) P6 S
    (fun d hd=>H9 (fun p Ao=>(hp p Ao).pos)
      (AW R c) R (fun _ hr=>HZ (fun p Ao=>(hp p Ao).pos)
        hL Dg c hc hr) (Abw.mp hd).2)
  rw [GP] at E7
  have Ed:=Kw hW h AF (zero_le_one.trans hX) Dg B7.2 AP c none
  dsimp only at Ed
  have A5:(∑de∈S×ˢ S,Dt h none (X/2) X
      (BF W (fun p=>de.1 p∪de.2 p)))=2*(S.card:ℝ)^2:=by
    simp only [Dt,Option.elim_none,AbH,nsmul_eq_mul,
      Finset.card_product,Acf]
    ring
  have AM:=Ed.trans (show (C*A^k)^2 *
      (∑de∈S×ˢ S,Dt h none (X/2) X
        (BF W (fun p=>de.1 p∪de.2 p)))≤
      2*C^2*R^2*A^(4*k) by
      rw [A5]
      calc
        _≤(C*A^k)^2*(2*(R*A^k)^2):=
          Ae (Ae
            (pow_le_pow_left₀ (Ab8 _) E7 2) (by norm_num)) (Acp _)
        _=_:=by rw [pow_mul];ring)
  have SX:Aa R≤ Aa X:=Ab0 (by linarith) (by linarith only [B7.2,hX])
  have Po:A≤ A₀*Aa X:=(hA R B7.1).trans (Ae SX Ia.le)
  rw [AbY] at hlogX
  apply AM.trans
  calc
    _≤2*C^2*R^2*(A₀*Aa X)^(4*k):=
      Ae (pow_le_pow_left₀ Pj Po _) (by positivity)
    _=K*(R^2*Aa X^(4*k)):=by unfold K;rw [mul_pow];ring
    _≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):=Ae (Ae hlogX (Acp _)) hK.le
    _=X^(3/4:ℝ):=by
      rw [show R^2=X^(1/4:ℝ) from M9 (by linarith)]
      calc
        _=(K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):=by ring
        _=_:=by rw [mul_inv_cancel₀ hK.ne',AcG,← Ab5 (by linarith)];norm_num
    _≤ X:=(AbV hX (by norm_num:(3/4:ℝ)≤1)).trans_eq (Ab3 _)
lemma OW {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
    (hW:0< W) (hL:0< L) (Ch:EX)
    (c:(ι→ Fin L)→ℝ) (hc:∀a,L< ∑i,((a i).val+1)→ c a=0):
    ∀ᶠ X:ℝ in atTop,∀(h:ι→ℕ),
      (∀i,(ν+h i).Coprime W)→
      (∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))→
      (∀i,(h i:ℝ)≤ X)→
      ∀m:ι,
      |CN W ν X c h (some m) -
        (X/2/(W.totient:ℝ)) *
        CX W (Az X) (AW (Az X) c) (some m)|≤ X:=by
  classical
  have DS:=G1 hW Ch c (η:=1) (by norm_num) le_rfl
  have EE:=G1 hW Ch c (η:=1/2) le_rfl (by norm_num)
  filter_upwards [FI,eventually_ge_atTop (0:ℝ),DS,EE]
    with X B7 hX DS EE
  intro h AF AP Bh m
  have IP:=DS (h m) (Bh m)
  have IR:=EE (h m) (Bh m)
  dsimp only at IP IR
  let R:=Az X
  let T:=An W R
  let coeff:=AZ (fun p:T=>(p:ℕ)) (AW R c)
  let S:Finset (T→ Finset ι):=Af.filter (fun d=>coeff d≠0)
  let F:=(BZ c*Bp W R^Fintype.card ι)^2
  have Dg:1≤ R:=one_le_two.trans B7.1
  have hp:∀p∈T,Nat.Prime p:=fun p hp=>By hp
  have hs:∀d∈S,(Am (Bf d):ℝ)≤ R:=fun d hd=>
    (H9 (fun p Ao=>(hp p Ao).pos)
      (AW R c) R (fun _ hr=>HZ (fun p Ao=>(hp p Ao).pos)
        hL Dg c hc hr) (Abw.mp hd).2).2
  have Gt:=HL (fun p Ao=>(hp p Ao).pos) S W hs
    (AY (X+h m)) (Dd _)
  have Gu:=HL (fun p Ao=>(hp p Ao).pos) S W hs
    (AY (X/2+h m)) (Dd _)
  have Ed:=Kw hW h AF hX Dg B7.2 AP c (some m)
  dsimp only at Ed
  refine Ed.trans ?_
  change F*(∑de∈S×ˢ S,
    (AY (X+h m) (BF W (fun p=>de.1 p∪de.2 p)) +
    AY (X/2+h m) (BF W (fun p=>de.1 p∪de.2 p))))≤ X
  rw [AbF,mul_add]
  rw [AcG] at IP
  rw [show (1/2:ℝ)*X=X/2 by ring] at IR
  have hF:0≤ F:=Acp _
  have BJ:=(Ae Gt hF).trans IP
  have Iy:=(Ae Gu hF).trans IR
  linarith only [BJ,Iy]
lemma OV {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
    (hW:0< W) (hL:0< L) (Ch:EX)
    (c:(ι→ Fin L)→ℝ) (hc:∀a,L< ∑i,((a i).val+1)→ c a=0):
    ∀ᶠ X:ℝ in atTop,∀(h:ι→ℕ),
      (∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))→
      ∀t:ℕ,(t:ℝ)≤ X→(ν+t).Coprime W→
      |DH W ν X c h t -
        (X/2/(W.totient:ℝ)) *
        Dc W (Az X) (AW (Az X) c) (fun p=>Bg h t p)|≤ X:=by
  classical
  have DS:=G1 hW Ch c (η:=1) (by norm_num) le_rfl
  have EE:=G1 hW Ch c (η:=1/2) le_rfl (by norm_num)
  filter_upwards [FI,eventually_ge_atTop (0:ℝ),DS,EE]
    with X B7 hX DS EE
  intro h AP t DY DQ
  have IQ:=DS t DY
  have IS:=EE t DY
  dsimp only at IQ IS
  let R:=Az X
  let T:=An W R
  let coeff:=AZ (fun p:T=>(p:ℕ)) (AW R c)
  let S:Finset (T→ Finset ι):=Af.filter (fun d=>coeff d≠0)
  let F:=(BZ c*Bp W R^Fintype.card ι)^2
  have Dg:1≤ R:=one_le_two.trans B7.1
  have hp:∀p∈T,Nat.Prime p:=fun p hp=>By hp
  have hs:∀d∈S,(Am (Bf d):ℝ)≤ R:=fun d hd=>
    (H9 (fun p Ao=>(hp p Ao).pos)
      (AW R c) R (fun _ hr=>HZ (fun p Ao=>(hp p Ao).pos)
        hL Dg c hc hr) (Abw.mp hd).2).2
  have Gt:=HL (fun p Ao=>(hp p Ao).pos) S W hs
    (AY (X+t)) (Dd _)
  have Gu:=HL (fun p Ao=>(hp p Ao).pos) S W hs
    (AY (X/2+t)) (Dd _)
  have Ed:=NK hW h DQ hX Dg B7.2 AP c
  dsimp only at Ed
  refine Ed.trans ?_
  change F*(∑de∈S×ˢ S,
    (AY (X+t) (BF W (fun p=>de.1 p∪de.2 p)) +
    AY (X/2+t) (BF W (fun p=>de.1 p∪de.2 p))))≤ X
  rw [AbF,mul_add]
  rw [AcG] at IQ
  rw [show (1/2:ℝ)*X=X/2 by ring] at IS
  have hF:0≤ F:=Acp _
  have BJ:=(Ae Gt hF).trans IQ
  have Iy:=(Ae Gu hF).trans IS
  linarith only [BJ,Iy]
-- ### Block 3: Elementary averaging bound on collision Euler products
lemma WD {k p:ℕ} (hp:2*k< p):
    (1+2/(p:ℝ))^k≤1+(6*(k:ℝ))/(p:ℝ):=by
  have BS:(0:ℝ)< p:=by exact_mod_cast (by omega: 0< p)
  have Fn:(1+2/(p:ℝ))^k≤ Real.exp (2*(k:ℝ)/(p:ℝ)):=by
    calc
      (1+2/(p:ℝ))^k≤(Real.exp (2/(p:ℝ)))^k:=
        pow_le_pow_left₀ (by positivity) (by simpa [AcM] using Real.add_one_le_exp (2/(p:ℝ))) k
      _=Real.exp ((k:ℝ)*(2/(p:ℝ))):=(Real.exp_nat_mul _ _).symm
      _=Real.exp (2*(k:ℝ)/(p:ℝ)):=by ring_nf
  let x:ℝ:=2*(k:ℝ)/(p:ℝ)
  have A6:0≤ x:=by dsimp [x];positivity
  have BT:x≤1:=by
    dsimp [x]
    rw [AcQ BS]
    exact_mod_cast (show 2*k≤ p by omega)
  have Cx:Real.exp x≤1+3*x:=by
    have hb:=Real.exp_bound (show |x|≤1 by rw [Acl A6];exact BT)
      (show 0<2 by norm_num)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.factorial_zero,Nat.factorial_one,
      Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,pow_zero,pow_one,div_one,AcK] at hb
    rw [Acl A6] at hb
    have Abr:x^2≤ x:=by nlinarith
    have Gx:=(abs_le.mp hb).2
    norm_num at Gx
    linarith
  calc
    (1+2/(p:ℝ))^k≤ Real.exp x:=Fn
    _≤1+3*x:=Cx
    _=1+(6*(k:ℝ))/(p:ℝ):=by dsimp [x];ring
lemma Xw {K A m:ℕ} (hK:1≤ K) (Gb:0< m) (Td:m≤ A^2)
    (hA:((1+(K:ℝ))^(max 256 (K^2)))^4≤(A:ℝ))
    (S:Finset ℕ) (hS:∀p∈S,p.Prime∧p∣m):
    (∑s∈S.powerset.filter (fun s=>A< ∏p∈s,p),
      (K:ℝ)^s.card/(∏p∈s,(p:ℝ)))≤1:=by
  classical
  have G4:(0:ℝ)<(A:ℝ):=AcA (by positivity) hA
  have ZS:1≤ A:=by
    have: (1:ℝ)≤((1+(K:ℝ))^(max 256 (K^2)))^4:=by
      have h1:(1:ℝ)≤1+(K:ℝ):=by linarith [Ab8 (α:=ℝ) K]
      exact one_le_pow₀ (one_le_pow₀ h1)
    exact_mod_cast this.trans hA
  have JA:(∑s∈S.powerset.filter (fun s=>A< ∏p∈s,p),
      (K:ℝ)^s.card/(∏p∈s,(p:ℝ)))≤
      (1/Ac (A:ℝ))*∏p∈S,(1+(K:ℝ)/Ac (p:ℝ)):=by
    calc
      _≤∑s∈S.powerset.filter (fun s=>A< ∏p∈s,p),
            (1/Ac (A:ℝ))*∏p∈s,((K:ℝ)/Ac (p:ℝ)):=by
        refine Aby (fun s hs=>?_)
        have AB:=AbM.mp (Abw.mp hs).1
        have Dy:A< ∏p∈s,p:=(Abw.mp hs).2
        have L7:(0:ℝ)< ∏p∈s,(p:ℝ):=
          AbL (fun p hp=>Ar.mpr (hS p (AB hp)).1.pos)
        have U1:Ac (A:ℝ)≤ Ac (∏p∈s,(p:ℝ)):=by
          apply sqrt_le_sqrt
          have: (A:ℝ)≤((∏p∈s,p: ℕ):ℝ):=by exact_mod_cast Dy.le
          simpa [cast_prod] using this
        have U2:∀s':Finset ℕ,∏p∈s',Ac (p:ℝ)=Ac (∏p∈s',(p:ℝ)):=by
          intro s'
          induction s' using Finset.induction with
          | empty=>simp
          | insert p t hp ih=>
            rw [prod_insert hp,prod_insert hp,Real.sqrt_mul (Ab8 p),ih]
        have Gn:∏p∈s,((K:ℝ)/Ac (p:ℝ))=
            (K:ℝ)^s.card/Ac (∏p∈s,(p:ℝ)):=by
          rw [Finset.prod_div_distrib,AbO,U2 s]
        rw [Gn,one_div,inv_mul_eq_div,div_div,AcE (Ac (∏p∈s,(p:ℝ)))]
        have Cs:Ac (A:ℝ)*Ac (∏p∈s,(p:ℝ))≤∏p∈s,(p:ℝ):=by
          calc
            Ac (A:ℝ)*Ac (∏p∈s,(p:ℝ))
                ≤ Ac (∏p∈s,(p:ℝ))*Ac (∏p∈s,(p:ℝ)):=
              Ak U1 (Ab1 _)
            _=∏p∈s,(p:ℝ):=Real.mul_self_sqrt L7.le
        exact CQ (pow_nonneg (Ab8 K) _)
          (Acu (Real.sqrt_pos.mpr G4) (Real.sqrt_pos.mpr L7)) Cs
      _≤∑s∈S.powerset,(1/Ac (A:ℝ))*∏p∈s,((K:ℝ)/Ac (p:ℝ)):=
        Abx (AbR _ _)
          (fun s _ _=>Aci (by positivity) (AbJ (fun _ _=>by positivity)))
      _=(1/Ac (A:ℝ))*∏p∈S,(1+(K:ℝ)/Ac (p:ℝ)):=by
        rw [← AbE,← prod_one_add]
  let P₀:ℕ:=max 256 (K^2)
  let S_lo:=S.filter (fun p=>p< P₀)
  let S_hi:=S.filter (fun p=>¬ p< P₀)
  have CW:∏p∈S,(1+(K:ℝ)/Ac (p:ℝ))=
      (∏p∈S_lo,(1+(K:ℝ)/Ac (p:ℝ))) * (∏p∈S_hi,(1+(K:ℝ)/Ac (p:ℝ))):=
    (Finset.prod_filter_mul_prod_filter_not S (fun p=>p< P₀) _).symm
  have Bt:∏p∈S_lo,(1+(K:ℝ)/Ac (p:ℝ))≤(1+(K:ℝ))^P₀:=by
    have B6:S_lo.card≤ P₀:=by
      have AB:S_lo⊆Ag P₀:=fun p hp=>AE.mpr (Abw.mp hp).2
      exact (BY AB).trans (by rw [card_range])
    calc
      ∏p∈S_lo,(1+(K:ℝ)/Ac (p:ℝ))≤∏_p∈S_lo,(1+(K:ℝ)):=by
        refine AbQ (fun _ _=>by positivity) (fun p hp=>?_)
        have EK:(1:ℝ)≤ Ac (p:ℝ):=by
          rw [Real.le_sqrt (by norm_num) (Ab8 p)]
          have: 1≤ p:=(hS p (Abw.mp hp).1).1.one_le
          norm_num;exact_mod_cast this
        have B1:(K:ℝ)/Ac (p:ℝ)≤(K:ℝ):=
          (div_le_self (Ab8 K) EK)
        linarith
      _=(1+(K:ℝ))^S_lo.card:=by rw [AbO]
      _≤(1+(K:ℝ))^P₀:=pow_le_pow_right₀ (by linarith [Ab8 (α:=ℝ) K]) B6
  have B3:∏p∈S_hi,(1+(K:ℝ)/Ac (p:ℝ))≤((m:ℝ))^(1/8:ℝ):=by
    have DC:∀p∈S_hi,1+(K:ℝ)/Ac (p:ℝ)≤(p:ℝ)^(1/8:ℝ):=by
      intro p hp
      have Fc:P₀≤ p:=Nat.le_of_not_lt (Abw.mp hp).2
      have Hw:K^2≤ p:=Acz (Acs _ _) Fc
      have T7:256≤ p:=Acz (Act _ _) Fc
      have PC:((K:ℝ))≤ Ac (p:ℝ):=by
        rw [Real.le_sqrt (Ab8 K) (Ab8 p)]
        exact_mod_cast Hw
      have B1:(K:ℝ)/Ac (p:ℝ)≤1:=
        (AcQ (Real.sqrt_pos.mpr (Ar.mpr (by omega)))).mpr PC
      have ZQ:(2:ℝ)≤(p:ℝ)^(1/8:ℝ):=by
        have Pe:(2:ℝ)^((8:ℕ):ℝ)≤(p:ℝ):=by
          calc
            (2:ℝ)^((8:ℕ):ℝ)=(256:ℝ):=by rw [AbY];norm_num
            _≤(p:ℝ):=by exact_mod_cast T7
        have hr:=rpow_le_rpow (by positivity) Pe (show (0:ℝ)≤1/8 by norm_num)
        rw [← Ab6 (by norm_num)] at hr
        norm_num at hr
        exact hr
      linarith
    have DR:(∏p∈S_hi,p)∣m:=
      Finset.prod_primes_dvd m (fun p hp=>(hS p (Abw.mp hp).1).1.prime)
        (fun p hp=>(hS p (Abw.mp hp).1).2)
    have SK:(∏p∈S_hi,p)≤ m:=CK Gb DR
    have UD:∀t:Finset ℕ,∏p∈t,(p:ℝ)^(1/8:ℝ)=(∏p∈t,(p:ℝ))^(1/8:ℝ):=by
      intro t
      induction t using Finset.induction with
      | empty=>simp
      | insert p t' hp ih=>
        rw [prod_insert hp,prod_insert hp,ih,
          ← mul_rpow (Ab8 p) (AbJ (fun q _=>Ab8 q))]
    calc
      ∏p∈S_hi,(1+(K:ℝ)/Ac (p:ℝ))≤∏p∈S_hi,(p:ℝ)^(1/8:ℝ):=
        AbQ (fun _ _=>by positivity) DC
      _=(∏p∈S_hi,(p:ℝ))^(1/8:ℝ):=UD S_hi
      _≤(m:ℝ)^(1/8:ℝ):=by
        apply rpow_le_rpow (AbJ (fun p _=>Ab8 p)) _ (by norm_num)
        rw [← cast_prod]
        exact_mod_cast SK
  have Tj:(m:ℝ)^(1/8:ℝ)≤(A:ℝ)^(1/4:ℝ):=by
    have Te:(m:ℝ)≤(A:ℝ)^((2:ℕ):ℝ):=by
      rw [AbY]
      exact_mod_cast Td
    calc
      (m:ℝ)^(1/8:ℝ)≤((A:ℝ)^((2:ℕ):ℝ))^(1/8:ℝ):=
        rpow_le_rpow (Ab8 m) Te (by norm_num)
      _=(A:ℝ)^(1/4:ℝ):=by rw [← Ab6 G4.le];norm_num
  have Ps:(1+(K:ℝ))^P₀≤(A:ℝ)^(1/4:ℝ):=by
    have h4:((1+(K:ℝ))^P₀)^((4:ℕ):ℝ)≤(A:ℝ):=by
      rw [AbY];exact hA
    have hr:=rpow_le_rpow (by positivity) h4 (show (0:ℝ)≤1/4 by norm_num)
    rw [← Ab6 (by positivity)] at hr
    norm_num at hr
    exact hr
  calc
    _≤(1/Ac (A:ℝ))*∏p∈S,(1+(K:ℝ)/Ac (p:ℝ)):=JA
    _≤(1/Ac (A:ℝ))*((1+(K:ℝ))^P₀*(m:ℝ)^(1/8:ℝ)):=by
      rw [CW]
      exact Ae (Acj Bt B3 (AbJ (fun _ _=>by positivity)) (by positivity))
        (by positivity)
    _≤(1/Ac (A:ℝ))*((A:ℝ)^(1/4:ℝ)*(A:ℝ)^(1/4:ℝ)):=
      Ae (Acj Ps Tj (AbX (Ab8 m) _) (by positivity))
        (by positivity)
    _=1:=by
      rw [← Ab5 G4,sqrt_eq_rpow]
      norm_num
      field_simp [(AbW G4 (1/2:ℝ)).ne']
lemma Od {W d A:ℕ} (_hd:0< d) (AF:d.Coprime W) (c r:ℕ):
    (((Ag A).filter (fun q:ℕ=>
      d∣((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs)).card: ℝ)≤(A:ℝ)/(d:ℝ)+1:=by
  classical
  let F:=(Ag A).filter (fun q:ℕ=>d∣((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs)
  by_cases AG:F.Nonempty
  · obtain ⟨q₀,Uw⟩:=AG
    have DV:∀q∈F,q % d=q₀ % d:=by
      intro q hq
      have CH:(d:ℤ)∣(W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ):=
        Int.natCast_dvd.mpr (Abw.mp hq).2
      have Dh:(d:ℤ)∣(W:ℤ)*((q₀:ℤ)-(c:ℤ))+(r:ℤ):=
        Int.natCast_dvd.mpr (Abw.mp Uw).2
      have AB:(d:ℤ)∣(W:ℤ)*((q₀:ℤ)-(q:ℤ)):=by
        have Al:(W:ℤ)*((q₀:ℤ)-(q:ℤ))=
            ((W:ℤ)*((q₀:ℤ)-(c:ℤ))+(r:ℤ))-((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)):=by ring
        rw [Al]
        exact dvd_sub Dh CH
      have Rg:IsCoprime (d:ℤ) (W:ℤ):=Nat.isCoprime_iff_coprime.mpr AF
      have B2:(d:ℤ)∣((q₀:ℤ)-(q:ℤ)):=Rg.dvd_of_dvd_mul_left AB
      have GA:(q:ℤ) % (d:ℤ)=(q₀:ℤ) % (d:ℤ):=Int.modEq_iff_dvd.mpr B2
      have VK:((q % d: ℕ): ℤ)=((q₀ % d: ℕ): ℤ):=by
        simpa only [Int.natCast_emod] using GA
      exact_mod_cast VK
    have Ci:Set.InjOn (fun q:ℕ=>q / d) (F:Set ℕ):=by
      intro q₁ hq₁ q₂ hq₂ Al
      dsimp only at Al
      have h1:=Nat.div_add_mod q₁ d
      have h2:=Nat.div_add_mod q₂ d
      have hm:=(DV q₁ hq₁).trans (DV q₂ hq₂).symm
      rw [Al] at h1
      omega
    have EF:∀q∈F,q / d∈Ag (A / d + 1):=by
      intro q hq
      have Jq:q< A:=AE.mp (Abw.mp hq).1
      exact AE.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right Jq.le))
    have B6:F.card≤ A / d + 1:=by
      calc
        F.card=(F.image (fun q=>q / d)).card:=(Finset.card_image_of_injOn Ci).symm
        _≤(Ag (A / d + 1)).card:=BY (Finset.image_subset_iff.mpr EF)
        _=A / d + 1:=card_range _
    have B1:((A / d: ℕ):ℝ)≤(A:ℝ)/(d:ℝ):=Nat.cast_div_le
    have Dx:(F.card:ℝ)≤((A / d: ℕ):ℝ)+1:=by exact_mod_cast B6
    linarith
  · change (F.card: ℝ)≤(A:ℝ)/(d:ℝ)+1
    rw [Finset.not_nonempty_iff_eq_empty.mp AG]
    simp only [Finset.card_empty,cast_zero]
    positivity
lemma YU (K A:ℕ):
    (∑d∈(Ai 1 A).filter Squarefree,(K:ℝ)^d.primeFactors.card/((d:ℝ)^2))≤
      Real.exp (K:ℝ):=by
  classical
  let P:=(Ai 2 A).filter Nat.Prime
  let F:=(Ai 1 A).filter Squarefree
  have Ci:Set.InjOn Nat.primeFactors (F:Set ℕ):=by
    intro d₁ hd₁ d₂ hd₂ Al
    have h1:=(Abw.mp hd₁).2
    have h2:=(Abw.mp hd₂).2
    rw [← Nat.prod_primeFactors_of_squarefree h1,← Nat.prod_primeFactors_of_squarefree h2,Al]
  have EF:∀d∈F,d.primeFactors∈P.powerset:=by
    intro d hd
    rw [AbM]
    intro p hp
    have E8:=Av.mp (Abw.mp hd).1
    have AK:=Nat.prime_of_mem_primeFactors hp
    have Fl:=Nat.dvd_of_mem_primeFactors hp
    exact Abw.mpr ⟨Av.mpr ⟨AK.two_le,(CK E8.1 Fl).trans E8.2⟩,AK⟩
  have Dn:∀d∈F,(K:ℝ)^d.primeFactors.card/((d:ℝ)^2)=
      ∏p∈d.primeFactors,((K:ℝ)/((p:ℝ)^2)):=by
    intro d hd
    have Cs:=(Abw.mp hd).2
    rw [Finset.prod_div_distrib,AbO,prod_pow,← cast_prod,
      Nat.prod_primeFactors_of_squarefree Cs]
  calc
    (∑d∈F,(K:ℝ)^d.primeFactors.card/((d:ℝ)^2))
        =∑d∈F,∏p∈d.primeFactors,((K:ℝ)/((p:ℝ)^2)):=Abz rfl Dn
    _=∑s∈F.image Nat.primeFactors,∏p∈s,((K:ℝ)/((p:ℝ)^2)):=by
        rw [sum_image Ci]
    _≤∑s∈P.powerset,∏p∈s,((K:ℝ)/((p:ℝ)^2)):=
        Abx (Finset.image_subset_iff.mpr EF)
          (fun s _ _=>AbJ (fun _ _=>by positivity))
    _=∏p∈P,(1+(K:ℝ)/((p:ℝ)^2)):=(prod_one_add _).symm
    _≤∏p∈P,Real.exp ((K:ℝ)/((p:ℝ)^2)):=
        AbQ (fun _ _=>by positivity)
          (fun p _=>by simpa [AcM] using Real.add_one_le_exp ((K:ℝ)/((p:ℝ)^2)))
    _=Real.exp (∑p∈P,(K:ℝ)/((p:ℝ)^2)):=(Real.exp_sum _ _).symm
    _≤ Real.exp (K:ℝ):=by
      apply exp_le_exp.mpr
      have AB:P⊆Ah 1 A:=fun p hp=>by
        have h1:=Av.mp (Abw.mp hp).1
        exact Ax.mpr ⟨by omega,h1.2⟩
      calc
        ∑p∈P,(K:ℝ)/((p:ℝ)^2)
            =(K:ℝ)*∑p∈P,((p:ℝ)⁻¹)^2:=by
              rw [AbE]
              refine Abz rfl (fun p _=>?_)
              rw [inv_pow,Acr]
        _≤(K:ℝ)*∑j∈Ah 1 A,((j:ℝ)⁻¹)^2:=
            Ae (Abx AB (fun _ _ _=>by positivity))
              (Ab8 K)
        _≤(K:ℝ)*((1:ℕ):ℝ)⁻¹:=
            Ae (Ni 1 A Nat.one_pos) (Ab8 K)
        _=(K:ℝ):=by simp
lemma YG {k W A:ℕ} (hk:1≤ k) (_hW:0< W)
    (FP:∀p≤2*k,p.Prime→ p∣W) (FO:W≤ A)
    (FJ:((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4≤(A:ℝ))
    (c r:ℕ) (hc:c≤ A) (hr:r< W):
    (∑q∈(Ag A).filter (fun q=>W*q+r≠W*c),
      ∏p∈(Nat.dist (W*q+r) (W*c)).primeFactors.filter (fun p=>¬ p∣W),
        (1+2/(p:ℝ))^k)≤(2*Real.exp (6*(k:ℝ))+1)*(A:ℝ):=by
  classical
  let K:ℕ:=6*k
  have Ie:1≤ K:=by omega
  let Qset:=(Ag A).filter (fun q=>W*q+r≠W*c)
  let m:ℕ→ℕ:=fun q=>Nat.dist (W*q+r) (W*c)
  let S:ℕ→ Finset ℕ:=fun q=>(m q).primeFactors.filter (fun p=>¬ p∣W)
  have Tg:∀q,m q=((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs:=by
    intro q
    unfold m Nat.dist
    have BR:((W*q+r:ℕ):ℤ)-((W*c:ℕ):ℤ)=(W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ):=by
      push_cast;ring
    rw [← BR]
    omega
  have Ti:∀q∈Qset,0< m q:=fun q hq=>
    Nat.dist_pos_of_ne (Abw.mp hq).2
  have Th:∀q∈Qset,m q≤ A^2:=by
    intro q hq
    have Jq:q< A:=AE.mp (Abw.mp hq).1
    have h1:W*q+r≤ W*A:=by
      have: W*q+W≤ W*A:=by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left W Jq
      omega
    have h2:W*c≤ W*A:=Nat.mul_le_mul_left W hc
    have h3:m q≤ W*A:=by
      unfold m Nat.dist
      omega
    exact h3.trans (by rw [sq];exact Nat.mul_le_mul_right A FO)
  have JA:∀q∈Qset,
      (∏p∈S q,(1+2/(p:ℝ))^k)≤
      (∑s∈(S q).powerset.filter (fun s=>∏p∈s,p≤ A),
        (K:ℝ)^s.card/(∏p∈s,(p:ℝ))) + 1:=by
    intro q hq
    have DC:∀p∈S q,(1+2/(p:ℝ))^k≤1+(K:ℝ)/(p:ℝ):=by
      intro p hp
      have AK:=Nat.prime_of_mem_primeFactors (Abw.mp hp).1
      have Ge:=(Abw.mp hp).2
      have Dy:2*k< p:=AcP (fun A1=>Ge (FP p A1 AK))
      simpa [K,Nat.cast_mul,Nat.cast_ofNat] using WD Dy
    have RY:∏p∈S q,(1+(K:ℝ)/(p:ℝ))=
        ∑s∈(S q).powerset,(K:ℝ)^s.card/(∏p∈s,(p:ℝ)):=by
      rw [prod_one_add]
      refine Abz rfl (fun s _=>?_)
      rw [Finset.prod_div_distrib,AbO]
    have CW:(∑s∈(S q).powerset,(K:ℝ)^s.card/(∏p∈s,(p:ℝ)))=
        (∑s∈(S q).powerset.filter (fun s=>∏p∈s,p≤ A),
          (K:ℝ)^s.card/(∏p∈s,(p:ℝ))) +
        (∑s∈(S q).powerset.filter (fun s=>A< ∏p∈s,p),
          (K:ℝ)^s.card/(∏p∈s,(p:ℝ))):=by
      have:=(Finset.sum_filter_add_sum_filter_not (S q).powerset (fun s=>∏p∈s,p≤ A)
        (fun s=>(K:ℝ)^s.card/(∏p∈s,(p:ℝ)))).symm
      simpa [not_le] using this
    have Ct:=Xw Ie (Ti q hq) (Th q hq)
      (by simpa [K,Nat.cast_mul,Nat.cast_ofNat] using FJ) (S q)
      (fun p hp=>⟨Nat.prime_of_mem_primeFactors (Abw.mp hp).1,
        Nat.dvd_of_mem_primeFactors (Abw.mp hp).1⟩)
    calc
      ∏p∈S q,(1+2/(p:ℝ))^k≤∏p∈S q,(1+(K:ℝ)/(p:ℝ)):=
        AbQ (fun _ _=>by positivity) DC
      _=_:=RY
      _=_:=CW
      _≤_:=Ack le_rfl Ct
  have PZ:(Qset.card:ℝ)≤(A:ℝ):=by
    have: Qset.card≤ A:=(BY (AbR _ _)).trans (by rw [card_range])
    exact_mod_cast this
  let Dset:=((Ai 1 A).filter Squarefree).filter (fun d=>d.Coprime W)
  have C7:(∑q∈Qset,∑s∈(S q).powerset.filter (fun s=>∏p∈s,p≤ A),
      (K:ℝ)^s.card/(∏p∈s,(p:ℝ)))≤
      ∑d∈Dset,((K:ℝ)^d.primeFactors.card/(d:ℝ)) *
        (((Ag A).filter (fun q=>d∣m q)).card: ℝ):=by
    have F3:∀q∈Qset,
        (∑s∈(S q).powerset.filter (fun s=>∏p∈s,p≤ A),
          (K:ℝ)^s.card/(∏p∈s,(p:ℝ)))≤
        ∑d∈Dset,if d∣m q then (K:ℝ)^d.primeFactors.card/(d:ℝ) else 0:=by
      intro q hq
      let Fq:=(S q).powerset.filter (fun s=>∏p∈s,p≤ A)
      have Ci:Set.InjOn (fun s:Finset ℕ=>∏p∈s,p) (Fq:Set (Finset ℕ)):=by
        intro s₁ Gt s₂ Gu Al
        dsimp only at Al
        have EK:∀p∈s₁,p.Prime:=fun p hp=>
          Nat.prime_of_mem_primeFactors (Abw.mp (AbM.mp (Abw.mp Gt).1 hp)).1
        have Gk:∀p∈s₂,p.Prime:=fun p hp=>
          Nat.prime_of_mem_primeFactors (Abw.mp (AbM.mp (Abw.mp Gu).1 hp)).1
        have Uc:(∏p∈s₁,p).primeFactors=s₁:=primeFactors_prod EK
        have Ud:(∏p∈s₂,p).primeFactors=s₂:=primeFactors_prod Gk
        rw [← Uc,← Ud,Al]
      have EF:∀s∈Fq,(∏p∈s,p)∈Dset.filter (fun d=>d∣m q):=by
        intro s hs
        have AB:=AbM.mp (Abw.mp hs).1
        have SH:=(Abw.mp hs).2
        have AK:∀p∈s,p.Prime:=fun p hp=>
          Nat.prime_of_mem_primeFactors (Abw.mp (AB hp)).1
        have Cq:1≤∏p∈s,p:=AbL (fun p hp=>(AK p hp).pos)
        have Cs:Squarefree (∏p∈s,p):=by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p Ao Jy
          have T9:p∈s:=by
            have:=Nat.mem_primeFactors.mpr ⟨Ao,dvd_trans (dvd_mul_left p p) Jy,
              Nat.ne_of_gt Cq⟩
            rwa [primeFactors_prod AK] at this
          have Gn:∏r∈s,r=p * ∏r∈s.erase p,r:=(Finset.mul_prod_erase s id T9).symm
          rw [Gn] at Jy
          have RD:p∣∏r∈s.erase p,r:=(mul_dvd_mul_iff_left Ao.ne_zero).mp Jy
          have Rh:p.Coprime (∏r∈s.erase p,r):=
            Nat.Coprime.prod_right (fun r hr=>
              (Nat.coprime_primes Ao (AK r (Finset.mem_of_mem_erase hr))).mpr
                (Ne.symm (Finset.ne_of_mem_erase hr)))
          exact Ao.not_dvd_one (Nat.dvd_gcd dvd_rfl RD |>.trans (by rw [Rh.gcd_eq_one]))
        have IA:(∏p∈s,p).Coprime W:=
          Nat.Coprime.prod_left (fun p hp=>
            (AK p hp).coprime_iff_not_dvd.mpr (Abw.mp (AB hp)).2)
        have RF:(∏p∈s,p)∣m q:=
          Finset.prod_primes_dvd (m q) (fun p hp=>(AK p hp).prime)
            (fun p hp=>Nat.dvd_of_mem_primeFactors (Abw.mp (AB hp)).1)
        exact Abw.mpr ⟨Abw.mpr ⟨Abw.mpr ⟨Av.mpr ⟨Cq,SH⟩,Cs⟩,
          IA⟩,RF⟩
      rw [← AbI]
      calc
        (∑s∈Fq,(K:ℝ)^s.card/(∏p∈s,(p:ℝ)))
            =∑s∈Fq,(K:ℝ)^(∏p∈s,p).primeFactors.card/(((∏p∈s,p: ℕ):ℝ)):=by
              refine Abz rfl (fun s hs=>?_)
              have AK:∀p∈s,p.Prime:=fun p hp=>
                Nat.prime_of_mem_primeFactors (Abw.mp (AbM.mp (Abw.mp hs).1 hp)).1
              rw [primeFactors_prod AK,cast_prod]
        _=∑d∈Fq.image (fun s=>∏p∈s,p),(K:ℝ)^d.primeFactors.card/(d:ℝ):=by
            rw [sum_image Ci]
        _≤∑d∈Dset.filter (fun d=>d∣m q),(K:ℝ)^d.primeFactors.card/(d:ℝ):=
            Abx (Finset.image_subset_iff.mpr EF)
              (fun _ _ _=>by positivity)
    calc
      _≤∑q∈Qset,∑d∈Dset,if d∣m q then (K:ℝ)^d.primeFactors.card/(d:ℝ) else 0:=
        Aby F3
      _=∑d∈Dset,∑q∈Qset,if d∣m q then (K:ℝ)^d.primeFactors.card/(d:ℝ) else 0:=
        AbC
      _≤∑d∈Dset,((K:ℝ)^d.primeFactors.card/(d:ℝ)) *
            (((Ag A).filter (fun q=>d∣m q)).card: ℝ):=by
        refine Aby (fun d _=>?_)
        rw [← AbI,AbH,nsmul_eq_mul,AcE]
        apply Ae _ (by positivity)
        have AB:Qset.filter (fun q=>d∣m q)⊆(Ag A).filter (fun q=>d∣m q):=
          fun q hq=>Abw.mpr ⟨(Abw.mp (Abw.mp hq).1).1,(Abw.mp hq).2⟩
        exact_mod_cast BY AB
  have Tk:(∑d∈Dset,((K:ℝ)^d.primeFactors.card/(d:ℝ)) *
      (((Ag A).filter (fun q=>d∣m q)).card: ℝ))≤2*Real.exp (K:ℝ)*(A:ℝ):=by
    calc
      _≤∑d∈Dset,((K:ℝ)^d.primeFactors.card/(d:ℝ))*(2*(A:ℝ)/(d:ℝ)):=by
        refine Aby (fun d hd=>?_)
        have E8:=Av.mp (Abw.mp (Abw.mp hd).1).1
        have IA:=(Abw.mp hd).2
        have B6:=Od (A:=A) E8.1 IA c r
        have R4:(Ag A).filter (fun q=>d∣m q)=
            (Ag A).filter (fun q:ℕ=>d∣((W:ℤ)*((q:ℤ)-(c:ℤ))+(r:ℤ)).natAbs):=by
          ext q;simp only [Abw,Tg]
        have Aal:(((Ag A).filter (fun q=>d∣m q)).card: ℝ)≤(A:ℝ)/(d:ℝ)+1:=by
          rw [R4];exact B6
        have Aaq:(1:ℝ)≤(A:ℝ)/(d:ℝ):=
          (one_le_div (Ar.mpr E8.1)).mpr (by exact_mod_cast E8.2)
        have h2:(((Ag A).filter (fun q=>d∣m q)).card: ℝ)≤2*(A:ℝ)/(d:ℝ):=by
          linarith [show 2*(A:ℝ)/(d:ℝ)=(A:ℝ)/(d:ℝ)+(A:ℝ)/(d:ℝ) by ring]
        exact Ae h2 (by positivity)
      _=2*(A:ℝ)*∑d∈Dset,(K:ℝ)^d.primeFactors.card/((d:ℝ)^2):=by
        rw [AbE]
        refine Abz rfl (fun d _=>?_)
        ring
      _≤2*(A:ℝ)*∑d∈(Ai 1 A).filter Squarefree,(K:ℝ)^d.primeFactors.card/((d:ℝ)^2):=
        Ae (Abx (AbR _ _) (fun _ _ _=>by positivity))
          (by positivity)
      _≤2*(A:ℝ)*Real.exp (K:ℝ):=Ae (YU K A) (by positivity)
      _=_:=by ring
  calc
    (∑q∈Qset,∏p∈S q,(1+2/(p:ℝ))^k)
        ≤∑q∈Qset,((∑s∈(S q).powerset.filter (fun s=>∏p∈s,p≤ A),
            (K:ℝ)^s.card/(∏p∈s,(p:ℝ))) + 1):=Aby JA
    _=(∑q∈Qset,∑s∈(S q).powerset.filter (fun s=>∏p∈s,p≤ A),
            (K:ℝ)^s.card/(∏p∈s,(p:ℝ))) + (Qset.card:ℝ):=by
      rw [AbF,AbH,nsmul_eq_mul,AcH]
    _≤2*Real.exp (K:ℝ)*(A:ℝ)+(A:ℝ):=Ack (C7.trans Tk) PZ
    _=(2*Real.exp (6*(k:ℝ))+1)*(A:ℝ):=by
      simp only [K,Nat.cast_mul,Nat.cast_ofNat];ring
lemma Xu {k:ℕ} (hk:1≤ k) (f:Fin k→ℝ) (hf:∀i,0≤ f i):
    (∏i:Fin k,f i)≤(1/(k:ℝ))*∑i:Fin k,(f i)^k:=by
  have DU:(0:ℝ)<(k:ℝ):=Ar.mpr hk
  have Vb:(∑_i:Fin k,(1/(k:ℝ)))=1:=by
    rw [AbH,AbT,Fintype.card_fin,nsmul_eq_mul,mul_one_div_cancel DU.ne']
  have LF:=Real.geom_mean_le_arith_mean_weighted (Af:Finset (Fin k))
    (fun _=>1/(k:ℝ)) (fun i=>(f i)^k)
    (fun _ _=>by positivity) Vb (fun i _=>pow_nonneg (hf i) k)
  have I4:(∏i:Fin k,((f i)^k)^(1/(k:ℝ)))=∏i:Fin k,f i:=by
    refine AbG rfl (fun i _=>?_)
    rw [← AbY,← Ab6 (hf i),mul_one_div_cancel DU.ne',Ab3]
  rw [I4,← AbE] at LF
  exact LF
lemma Oc {W:ℕ} (hW:0< W):
    ((Ag W).filter (fun r=>(1+r).Coprime W)).card=W.totient:=by
  classical
  have Ix:((Ag W).filter (fun r=>(1+r).Coprime W)).card=
      ((Ag W).filter (fun s=>W.Coprime s)).card:=by
    refine Finset.card_bij (fun r _=>(1+r) % W) ?_ ?_ ?_
    · intro r hr
      have hc:=(Abw.mp hr).2
      refine Abw.mpr ⟨AE.mpr (Eo _ hW),?_⟩
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
      exact hc.symm.gcd_eq_one
    · intro r₁ Gq r₂ Jw Al
      have h1:r₁< W:=AE.mp (Abw.mp Gq).1
      have h2:r₂< W:=AE.mp (Abw.mp Jw).1
      have hm:1+r₁≡1+r₂ [MOD W]:=Al
      have Fh:r₁≡r₂ [MOD W]:=ModEq.add_left_cancel' 1 hm
      rw [Nat.ModEq,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] at Fh
      exact Fh
    · intro s hs
      have Mb:s< W:=AE.mp (Abw.mp hs).1
      have UH:W.Coprime s:=(Abw.mp hs).2
      refine ⟨(s+W-1) % W,Abw.mpr ⟨AE.mpr (Eo _ hW),?_⟩,?_⟩
      · have Al:(1+(s+W-1) % W) % W=s:=by
          have h1:1+(s+W-1)=s+W:=by omega
          calc
            (1+(s+W-1) % W) % W=(1+(s+W-1)) % W:=by
              rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
            _=(s+W) % W:=by rw [h1]
            _=s % W:=Nat.add_mod_right s W
            _=s:=Nat.mod_eq_of_lt Mb
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,Al,Nat.gcd_comm]
        exact UH.gcd_eq_one
      · have h1:1+(s+W-1)=s+W:=by omega
        calc
          (1+(s+W-1) % W) % W=(1+(s+W-1)) % W:=by
            rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
          _=(s+W) % W:=by rw [h1]
          _=s % W:=Nat.add_mod_right s W
          _=s:=Nat.mod_eq_of_lt Mb
  rw [Ix,Nat.totient_eq_card_coprime]
lemma YI {k W A:ℕ} (hk:1≤ k) (hW:0< W)
    (FP:∀p≤2*k,p.Prime→ p∣W) (FO:W≤ A)
    (FJ:((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4≤(A:ℝ))
    (h:Fin k→ℕ) (Se:∀i,∃c,c≤ A∧h i=W*c):
    (∑t∈(Ag (W*A)).filter (fun t=>(1+t).Coprime W∧∀i,t≠h i),
      ∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
        (fun p=>¬ p∣W),(1+Aj p))≤
      (2*Real.exp (6*(k:ℝ))+1)*((W.totient:ℝ)/(W:ℝ))*((W*A:ℕ):ℝ):=by
  classical
  let Tcop:=(Ag (W*A)).filter (fun t=>(1+t).Coprime W∧∀i,t≠h i)
  let Rcop:=(Ag W).filter (fun r=>(1+r).Coprime W)
  have C9:∀t∈Tcop,
      (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
          (fun p=>¬ p∣W),(1+Aj p))≤
      (1/(k:ℝ))*∑i:Fin k,
        ∏p∈(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k:=by
    intro t _
    let U:=((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
      (fun p=>¬ p∣W)
    let Si:Fin k→ Finset ℕ:=fun i=>(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W)
    have Qn:U=(Af:Finset (Fin k)).biUnion Si:=by
      ext p
      simp only [U,Si,Abw,Finset.mem_biUnion,AI,true_and]
      tauto
    have h1:∏p∈U,(1+Aj p)≤∏i:Fin k,∏p∈Si i,(1+2/(p:ℝ)):=by
      have Iw:∏p∈(Af:Finset (Fin k)).biUnion Si,(1+Aj p)≤
          ∏i:Fin k,∏p∈Si i,(1+Aj p):=by
        have IV:∀p∈(Af:Finset (Fin k)).biUnion Si,1≤1+Aj p:=by
          intro p hp
          obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hp
          have AK:=Nat.prime_of_mem_primeFactors (Abw.mp hi).1
          linarith [CL AK]
        have QT:∀(s:Finset (Fin k)),
            (∏p∈s.biUnion Si,(1+Aj p))≤∏i∈s,∏p∈Si i,(1+Aj p):=by
          intro s
          induction s using Finset.induction with
          | empty=>simp
          | insert a s ha ih=>
            rw [Finset.biUnion_insert,prod_insert ha]
            have Vp:(∏p∈Si a∪s.biUnion Si,(1+Aj p)) *
                (∏p∈Si a∩s.biUnion Si,(1+Aj p))=
                (∏p∈Si a,(1+Aj p)) * (∏p∈s.biUnion Si,(1+Aj p)):=
              Finset.prod_union_inter
            have Ss:1≤∏p∈Si a∩s.biUnion Si,(1+Aj p):=
              Finset.one_le_prod (fun p hp=>
                IV p (Finset.mem_biUnion.mpr ⟨a,AI a,(Finset.mem_inter.mp hp).1⟩))
            have F7:∏p∈Si a∪s.biUnion Si,(1+Aj p)≤
                (∏p∈Si a,(1+Aj p)) * (∏p∈s.biUnion Si,(1+Aj p)):=by
              nlinarith [Vp,Ss,
                AbJ (s:=Si a∪s.biUnion Si) (f:=fun p=>1+Aj p)
                  (fun p hp=>zero_le_one.trans (IV p (by
                    rcases ET.mp hp with h1 | h2
                    · exact Finset.mem_biUnion.mpr ⟨a,AI a,h1⟩
                    · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp h2
                      exact Finset.mem_biUnion.mpr ⟨j,AI j,hj⟩)))]
            exact F7.trans (Ae ih (AbJ (fun p hp=>
              zero_le_one.trans (IV p (Finset.mem_biUnion.mpr ⟨a,AI a,hp⟩)))))
        exact QT Af
      rw [Qn]
      refine Iw.trans (AbQ (fun i _=>AbJ (fun p hp=>
        by linarith [CL (Nat.prime_of_mem_primeFactors (Abw.mp hp).1)]))
        (fun i _=>AbQ (fun p hp=>
          by linarith [CL (Nat.prime_of_mem_primeFactors (Abw.mp hp).1)])
          (fun p hp=>?_)))
      have AK:=Nat.prime_of_mem_primeFactors (Abw.mp hp).1
      have Gk:(2:ℝ)≤ p:=by exact_mod_cast AK.two_le
      have BS:(0:ℝ)< p:=by linarith
      have A1:Aj p≤2/(p:ℝ):=by
        unfold Aj
        rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) BS]
        linarith
      linarith
    have h2:=Xu hk (fun i=>∏p∈Si i,(1+2/(p:ℝ)))
      (fun i=>AbJ (fun _ _=>by positivity))
    have h3:∀i:Fin k,(∏p∈Si i,(1+2/(p:ℝ)))^k=∏p∈Si i,(1+2/(p:ℝ))^k:=
      fun i=>(prod_pow _ _ _).symm
    simp_rw [h3] at h2
    exact h1.trans h2
  have UV:∀i:Fin k,
      (∑t∈Tcop,∏p∈(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k)≤
      (2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ):=by
    intro i
    obtain ⟨c,Q5,B3⟩:=Se i
    have Tm:(∑t∈Tcop,
        ∏p∈(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k)≤
      ∑r∈Rcop,∑q∈(Ag A).filter (fun q=>W*q+r≠W*c),
        ∏p∈(Nat.dist (W*q+r) (W*c)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k:=by
      let f:ℕ→ℝ:=fun t=>
        ∏p∈(Nat.dist t (W*c)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k
      have DW:∀t,∏p∈(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k=f t:=by
        intro t;rw [B3]
      simp_rw [DW]
      let Pset:=(Rcop×ˢ Ag A).filter (fun rq=>W*rq.2+rq.1≠W*c)
      have Gn:(∑r∈Rcop,∑q∈(Ag A).filter (fun q=>W*q+r≠W*c),f (W*q+r))=
          ∑rq∈Pset,f (W*rq.2+rq.1):=by
        dsimp only [Pset]
        simp only [AbI]
        rw [Finset.sum_product]
      rw [Gn]
      have Ci:Set.InjOn (fun t=>(t % W,t / W)) (Tcop:Set ℕ):=by
        intro t₁ _ t₂ _ Al
        dsimp only at Al
        have h1:=Prod.mk.inj Al
        have CH:=Nat.div_add_mod t₁ W
        have Aao:=Nat.div_add_mod t₂ W
        rw [h1.1,h1.2] at CH
        omega
      have EF:∀t∈Tcop,(t % W,t / W)∈Pset:=by
        intro t ht
        obtain ⟨JH,AF,AG⟩:=Abw.mp ht
        have Me:t< W*A:=AE.mp JH
        have Tr:t % W< W:=Eo t hW
        have IH:t / W< A:=(Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm])
        have Ri:(1+t % W).Coprime W:=by
          have hm:(1+t % W) % W=(1+t) % W:=by
            rw [Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
          rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,hm,
            ← Nat.gcd_rec,Nat.gcd_comm]
          exact AF.gcd_eq_one
        have RO:W*(t/W)+t%W=t:=Nat.div_add_mod t W
        refine Abw.mpr ⟨Fw.mpr ⟨Abw.mpr ⟨AE.mpr Tr,Ri⟩,
          AE.mpr IH⟩,?_⟩
        rw [RO,← B3]
        exact AG i
      calc
        ∑t∈Tcop,f t
            =∑t∈Tcop,f (W*(t/W)+t%W):=
              Abz rfl (fun t _=>by rw [Nat.div_add_mod])
        _=∑rq∈Tcop.image (fun t=>(t % W,t / W)),f (W*rq.2+rq.1):=by
            rw [sum_image Ci]
        _≤∑rq∈Pset,f (W*rq.2+rq.1):=
            Abx (Finset.image_subset_iff.mpr EF)
              (fun _ _ _=>AbJ (fun _ _=>by positivity))
    calc
      _≤∑r∈Rcop,(2*Real.exp (6*(k:ℝ))+1)*(A:ℝ):=
        Tm.trans (Aby (fun r hr=>
          YG hk hW FP FO FJ c r Q5
            (AE.mp (Abw.mp hr).1)))
      _=(Rcop.card:ℝ)*((2*Real.exp (6*(k:ℝ))+1)*(A:ℝ)):=by rw [AbH,nsmul_eq_mul]
      _=(2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ):=by
        rw [show Rcop.card=W.totient from Oc hW];ring
  have DU:(0:ℝ)<(k:ℝ):=Ar.mpr hk
  have Qv:(0:ℝ)<(W:ℝ):=Ar.mpr hW
  calc
    _≤∑t∈Tcop,(1/(k:ℝ))*∑i:Fin k,
          ∏p∈(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k:=
      Aby C9
    _=(1/(k:ℝ))*∑i:Fin k,∑t∈Tcop,
          ∏p∈(Nat.dist t (h i)).primeFactors.filter (fun p=>¬ p∣W),(1+2/(p:ℝ))^k:=by
      rw [← AbE,AbC]
    _≤(1/(k:ℝ))*∑_i:Fin k,(2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ):=
      Ae (Aby (fun i _=>UV i)) (by positivity)
    _=(2*Real.exp (6*(k:ℝ))+1)*(W.totient:ℝ)*(A:ℝ):=by
      rw [AbH,AbT,Fintype.card_fin,nsmul_eq_mul]
      field_simp [DU.ne']
    _=(2*Real.exp (6*(k:ℝ))+1)*((W.totient:ℝ)/(W:ℝ))*((W*A:ℕ):ℝ):=by
      rw [Acf]
      field_simp [Qv.ne']
-- ### Block 4: Pigeonhole extraction & Pintz rational-shift consecutive-prime theorem
lemma OY {k n:ℕ} (F5:2≤ k) {h:Fin k→ℕ}
    (hh:StrictMono h)
    (E7:((Finset.Ioo (h ⟨0,by omega⟩) (h ⟨k-1,by omega⟩)).filter
      (fun t=>(∀i:Fin k,t≠h i)∧(n+t).Prime)).card + 1<
      ((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card):
    ∃i j:Fin k,i< j∧∃r:ℕ,
      Nat.nth Nat.Prime r=n+h i∧Nat.nth Nat.Prime (r+1)=n+h j:=by
  classical
  let PH:=(Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)
  let Pout:=(Finset.Ioo (h ⟨0,by omega⟩) (h ⟨k-1,by omega⟩)).filter
    (fun t=>(∀i:Fin k,t≠h i)∧(n+t).Prime)
  let m:=PH.card
  have Aan:Pout.card + 1< m:=E7
  have AaT:2≤ m:=by omega
  let e:Fin m ≃o PH:=PH.orderIsoOfFin rfl
  let idx:Fin m→ Fin k:=fun u=>(e u).val
  have F2:StrictMono idx:=fun u v huv=>by
    change (e u: Fin k)<(e v: Fin k)
    exact e.strictMono huv
  have LH:∀u:Fin m,(n+h (idx u)).Prime:=fun u=>
    (Abw.mp (e u).2).2
  have TQ:∀(u:Fin (m-1)) (l:Fin k),
      idx ⟨u.val,by omega⟩< l→ l< idx ⟨u.val+1,by omega⟩ →¬ (n+h l).Prime:=by
    intro u l Bt B3 Gm
    have LN:l∈PH:=Abw.mpr ⟨AI _,Gm⟩
    let v:Fin m:=e.symm ⟨l,LN⟩
    have hv:idx v=l:=by
      change (e (e.symm ⟨l,LN⟩)).val=l
      simp
    have Vr:⟨u.val,by omega⟩< v:=F2.lt_iff_lt.mp (hv.symm ▸ Bt)
    have Vs:v< ⟨u.val+1,by omega⟩:=F2.lt_iff_lt.mp (hv.symm ▸ B3)
    have Abo:u.val< v.val:=Vr
    have Abp:v.val< u.val+1:=Vs
    omega
  by_contra Hv
  push Not at Hv
  have Jh:=Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have LY:∀u:Fin (m-1),∃t∈Pout,
      h (idx ⟨u.val,by omega⟩)< t∧t< h (idx ⟨u.val+1,by omega⟩):=by
    intro u
    let i:=idx ⟨u.val,by omega⟩
    let j:=idx ⟨u.val+1,by omega⟩
    have AC:i< j:=F2 (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨r,hr⟩: ∃r:ℕ,Nat.nth Nat.Prime r=n+h i:=
      Nat.subset_range_nth (LH ⟨u.val,by omega⟩)
    obtain ⟨s,hs⟩: ∃s:ℕ,Nat.nth Nat.Prime s=n+h j:=
      Nat.subset_range_nth (LH ⟨u.val+1,by omega⟩)
    have Abd:r< s:=Jh.lt_iff_lt.mp (by rw [hr,hs];have:=hh AC;omega)
    have Aa0:n+h i< Nat.nth Nat.Prime (r+1):=by
      rw [← hr];exact Jh (Nat.lt_succ_self r)
    have TK:Nat.nth Nat.Prime (r+1)≤ n+h j:=by
      rw [← hs];exact Jh.monotone (by omega)
    have TL:Nat.nth Nat.Prime (r+1)≠n+h j:=Hv i j AC r hr
    have Aa1:Nat.nth Nat.Prime (r+1)< n+h j:=lt_of_le_of_ne TK TL
    let t:ℕ:=Nat.nth Nat.Prime (r+1) - n
    have Gg:n+t=Nat.nth Nat.Prime (r+1):=by omega
    have Mh:h i< t:=by omega
    have Mi:t< h j:=by omega
    have Mg:(n+t).Prime:=Gg ▸ Nat.prime_nth_prime (r+1)
    have Vi:∀l:Fin k,t≠h l:=by
      intro l htl
      have hil:i< l:=hh.lt_iff_lt.mp (htl ▸ Mh)
      have SP:l< j:=hh.lt_iff_lt.mp (htl ▸ Mi)
      exact TQ u l hil SP (htl ▸ Mg)
    have AaG:h ⟨0,by omega⟩ ≤ h i:=hh.monotone (show (⟨0,by omega⟩: Fin k)≤ i by
      change 0≤ i.val;omega)
    have Fg:h j≤ h ⟨k-1,by omega⟩:=hh.monotone (show j≤⟨k-1,by omega⟩ by
      change j.val≤ k-1;omega)
    refine ⟨t,Abw.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,by omega⟩,Vi,Mg⟩,
      Mh,Mi⟩
  choose f hf_mem hf_lo hf_hi using LY
  have R0:Injective f:=by
    intro u v Al
    by_contra AG
    rcases lt_or_gt_of_ne AG with huv | hvu
    · have A1:h (idx ⟨u.val+1,by omega⟩)≤ h (idx ⟨v.val,by omega⟩):=
        hh.monotone (F2.monotone (show (⟨u.val+1,by omega⟩: Fin m)≤⟨v.val,by omega⟩ by
          change u.val+1≤ v.val;exact huv))
      have BK:f u< f v:=AcA (hf_hi u) (Acz A1 (hf_lo v).le)
      omega
    · have A1:h (idx ⟨v.val+1,by omega⟩)≤ h (idx ⟨u.val,by omega⟩):=
        hh.monotone (F2.monotone (show (⟨v.val+1,by omega⟩: Fin m)≤⟨u.val,by omega⟩ by
          change v.val+1≤ u.val;exact hvu))
      have BK:f v< f u:=AcA (hf_hi v) (Acz A1 (hf_lo u).le)
      omega
  have Aam:m-1≤ Pout.card:=by
    calc
      m-1=(Af:Finset (Fin (m-1))).card:=by simp
      _=((Af:Finset (Fin (m-1))).image f).card:=(Finset.card_image_of_injective _ R0).symm
      _≤ Pout.card:=BY (Finset.image_subset_iff.mpr (fun u _=>hf_mem u))
  omega
set_option maxHeartbeats 800000 in
lemma pintz_rational_core (Ch:EX):
    ∃(k:ℕ) (c₀:ℝ),2≤ k∧0< c₀∧c₀≤1∧
      ∀(Q:ℕ) (a:Fin k→ℕ),0< Q→ StrictMono a→
        (∀i,(a i:ℝ)< c₀*(Q:ℝ))→
        ∀ε > (0:ℝ),∀X:ℕ,
          ∃(n:ℕ) (h:Fin k→ℕ),X≤ n∧StrictMono h∧
            (∀i,|(h i:ℝ)/Real.log (n:ℝ)-(a i:ℝ)/(Q:ℝ)| < ε)∧
            ∃i j:Fin k,i< j∧∃r:ℕ,
              Nat.nth Nat.Prime r=n+h i∧Nat.nth Nat.Prime (r+1)=n+h j:=by
  classical
  obtain ⟨k,L,F5,AA,c,_,hc,hI,Ml⟩:=OZ (128*3)
  have F4:1≤ k:=by omega
  have: Nonempty (Fin k):=⟨⟨0,by omega⟩⟩
  let I:=∑a:Fin k→ Fin L,(c a)^2
  let Jm:Fin k→ℝ:=fun m=>∑a∈
    (Af:Finset (Fin k→ Fin L)).filter (fun a=>a m=⟨0,AA⟩),
    (∑j:Fin L,c (update a m j))^2
  let J:=∑m:Fin k,Jm m
  have FK:0< I:=hI
  have Lb:(0:ℝ)< L:=Ar.mpr AA
  have K9:384*I< J/(L:ℝ):=by
    change 128*3*I<(1/(L:ℝ))*J at Ml
    rw [one_div_mul_eq_div] at Ml
    linarith
  have Pu:I≤ J:=by
    have h1:=(lt_div_iff₀ Lb).mp K9
    have Z7:(1:ℝ)≤ L:=by exact_mod_cast AA
    nlinarith
  obtain ⟨ε,Au,VR,VS⟩:=Yw (k:=k) FK
  obtain ⟨D₀,G5,Tt⟩:=O0 AA c Au
  let K_card:=Fintype.card (Finset (Fin k)×Finset (Fin k))
  let D:=max D₀ (max (8*K_card) (2*k+1))
  have K8:2≤ D:=Acz G5 (Act _ _)
  let C_mod:ℝ:=(BZ c)^2*3*(9*(L:ℝ))^k
  let C_coll:ℝ:=2*Real.exp (6*(k:ℝ))+1
  have ZX:0< C_mod:=by
    have:=Ex c
    dsimp [C_mod];positivity
  have ZW:0< C_coll:=by dsimp [C_coll];positivity
  let c₀:ℝ:=min 1 (I/(4*C_mod*C_coll+1))
  have IE:0< c₀:=lt_min Aco (Acx FK (by positivity))
  have ID:c₀≤1:=min_le_left _ _
  have Rr:2*C_mod*C_coll*c₀≤ I/2:=by
    have h1:c₀≤ I/(4*C_mod*C_coll+1):=min_le_right _ _
    have Bi:0<4*C_mod*C_coll+1:=by positivity
    calc
      2*C_mod*C_coll*c₀≤2*C_mod*C_coll*(I/(4*C_mod*C_coll+1)):=
        Ae h1 (by positivity)
      _≤ I/2:=by
        rw [← mul_div_assoc,Acq Bi]
        nlinarith
  refine ⟨k,c₀,F5,IE,ID,?_⟩
  intro Q a hQ EC Hg ε_acc hε_acc X_min
  let k_last:Fin k:=⟨k-1,by omega⟩
  have QH:0< a k_last:=by
    have BK:(⟨0,by omega⟩: Fin k)< k_last:=Fin.mk_lt_mk.mpr (by omega)
    have:=EC BK
    omega
  let M_max:=max D (a k_last)
  let W:=M_max.factorial
  have hW:0< W:=Nat.factorial_pos M_max
  have He:∀p≤ D,p.Prime→ p∣W:=fun p hp AK=>
    Nat.dvd_factorial AK.pos (hp.trans (Act _ _))
  have Qr:∀p≤ D₀,p.Prime→ p∣W:=fun p hp AK=>
    He p (hp.trans (Act _ _)) AK
  have FP:∀p≤2*k,p.Prime→ p∣W:=fun p hp AK=>
    He p (Acz (by omega) ((Acs _ _).trans (Acs _ _))) AK
  have Qs:∀p≤ a k_last,p.Prime→ p∣W:=fun p hp AK=>
    Nat.dvd_factorial AK.pos (hp.trans (Acs _ _))
  have Pf:2∣W:=He 2 K8 Nat.prime_two
  let A_fn:ℕ→ℕ:=fun e=>2^e * a k_last
  let It:ℕ→ Fin k→ℕ:=fun e i=>W*(2^e * a i)
  let X_fn:ℕ→ℝ:=fun e=>Real.exp ((Q:ℝ)*(W:ℝ)*(2:ℝ)^e)
  have Qz:Tendsto X_fn atTop atTop:=by
    have h2:Tendsto (fun e:ℕ=>(2:ℝ)^e) atTop atTop:=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have B8:Tendsto (fun e:ℕ=>((Q:ℝ)*(W:ℝ))*(2:ℝ)^e) atTop atTop:=
      h2.const_mul_atTop (by positivity)
    exact Real.tendsto_exp_atTop.comp (by simpa [AcF] using B8)
  have Pl:Tendsto (fun e:ℕ=>(A_fn e:ℝ)) atTop atTop:=by
    have h2:Tendsto (fun e:ℕ=>(2:ℝ)^e) atTop atTop:=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have B8:Tendsto (fun e:ℕ=>(a k_last:ℝ)*(2:ℝ)^e) atTop atTop:=
      h2.const_mul_atTop (Ar.mpr QH)
    refine B8.congr (fun e=>?_)
    dsimp [A_fn];push_cast;ring
  have UJ:Tendsto (fun X:ℝ=>Ds W L X (none:Option (Fin k))/X) atTop atTop:=by
    have hU:=(HS hW AA).comp GU
    have Qo:Tendsto (fun X:ℝ=>AR W L (Az X)^k) atTop atTop:=
      (tendsto_pow_atTop (by omega: k≠0)).comp hU
    have Rn:(0:ℝ)<1/(2*(W:ℝ)):=by positivity
    refine (Qo.const_mul_atTop Rn).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    unfold Ds Cl
    simp only [Option.elim_none,Nat.add_zero,Fintype.card_fin]
    field_simp [hX.ne',(Ar.mpr hW).ne']
  have RT:∀ᶠ X:ℝ in atTop,
      (∀m:Option (Fin k),
        |CX W (Az X) (AW (Az X) c) m /
            AR W L (Az X)^Cl m -
          Bs c m (fun _=>1)|≤ε)∧
      Bp W (Az X)≤(9*(L:ℝ))*AR W L (Az X)∧
      (∀(h:Fin k→ℕ),(∀i,(1+h i).Coprime W)→
        (∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))→
        |CN W 1 X c h none -
          (X/2/(W:ℝ))*CX W (Az X) (AW (Az X) c) none|≤ X)∧
      (∀(h:Fin k→ℕ),(∀i,(1+h i).Coprime W)→
        (∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))→
        (∀i,(h i:ℝ)≤ X)→∀m:Fin k,
        |CN W 1 X c h (some m) -
          (X/2/(W.totient:ℝ))*CX W (Az X) (AW (Az X) c) (some m)|≤ X)∧
      (∀(h:Fin k→ℕ),
        (∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p))→
        ∀t:ℕ,(t:ℝ)≤ X→(1+t).Coprime W→
        |DH W 1 X c h t -
          (X/2/(W.totient:ℝ))*Dc W (Az X) (AW (Az X) c)
            (fun p=>Bg h t p)|≤ X)∧
      (2≤ Az X∧Az X≤ X/2)∧
      1≤ AR W L (Az X)∧
      2*(W:ℝ)/ε≤ AR W L (Az X)∧
      max 16 (max (2*(X_min:ℝ)+4) (max (4*(W:ℝ)+4) (Real.exp (max 2 (2/ε_acc+2)))))≤ X∧
      4/I≤ Ds W L X (none:Option (Fin k))/X:=by
    have hU:=(HS hW AA).comp GU
    filter_upwards [
      GU.eventually (Tt W hW Qr),
      GU.eventually (KR hW AA),
      OU (ν:=1) hW AA c hc,
      OW (ν:=1) hW AA Ch c hc,
      OV (ν:=1) hW AA Ch c hc,
      FI,
      hU.eventually_ge_atTop (1:ℝ),
      hU.eventually_ge_atTop (2*(W:ℝ)/ε),
      eventually_ge_atTop (max 16 (max (2*(X_min:ℝ)+4) (max (4*(W:ℝ)+4) (Real.exp (max 2 (2/ε_acc+2)))))),
      UJ.eventually_ge_atTop (4/I)]
      with X h1 h2 h3 h4 h5 h6 h7 h8 h9 Pd
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,Pd⟩
  let A_thresh:ℝ:=max (W:ℝ) (((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4)
  obtain ⟨e,RK,Lz⟩:=((Qz.eventually RT).and
    (Pl.eventually_ge_atTop A_thresh)).exists
  obtain ⟨DV,RS,T4,T6,T5,B7,Lj,Qm,Hf,UI⟩:=RK
  let X:=X_fn e
  let h:=It e
  let A:=A_fn e
  let R:=Az X
  have Ln:16≤ X:=(Act _ _).trans Hf
  have CT:0< X:=by linarith
  have QB:2*(X_min:ℝ)+4≤ X:=(Act _ _).trans ((Acs _ _).trans Hf)
  have Qy:4*(W:ℝ)+4≤ X:=
    (Act _ _).trans ((Acs _ _).trans ((Acs _ _).trans Hf))
  have QA:Real.exp (max 2 (2/ε_acc+2))≤ X:=
    (Acs _ _).trans ((Acs _ _).trans ((Acs _ _).trans Hf))
  have SZ:Aa X=(Q:ℝ)*(W:ℝ)*(2:ℝ)^e:=Real.log_exp _
  have LR:max 2 (2/ε_acc+2)≤ Aa X:=(Real.le_log_iff_exp_le CT).mpr QA
  have AaO:2≤ Aa X:=(Act _ _).trans LR
  have Ho:0< Aa X:=by linarith
  have S2:Aa X / 2≤ Aa (X/2):=by
    rw [Real.log_div CT.ne' (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have I5:2/ε_acc≤ Aa (X/2):=by
    rw [Real.log_div CT.ne' (by norm_num)]
    have: 2/ε_acc+2≤ Aa X:=(Acs _ _).trans LR
    linarith [Real.log_two_lt_d9]
  have Fd:StrictMono h:=fun i j AC=>
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (EC AC) (by positivity)) hW
  have AF:∀i:Fin k,(1+h i).Coprime W:=by
    intro i
    change (1+W*(2^e*a i)).Coprime W
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1:=Nat.gcd_dvd_left (1+W*(2^e*a i)) W
    have h2:=Nat.gcd_dvd_right (1+W*(2^e*a i)) W
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left h2 _)).mp h1)
  have AP:∀p,p.Prime→¬ p∣W→ Injective (fun i=>h i % p):=by
    intro p AK Ge
    have LQ:∀i j:Fin k,i≤ j→ h i % p=h j % p→ i=j:=by
      intro i j AC Al
      by_contra AG
      have BK:i< j:=lt_of_le_of_ne AC AG
      have BR:p∣h j - h i:=by
        have h1:h i≡h j [MOD p]:=Al
        exact (Nat.modEq_iff_dvd' (Fd.monotone AC)).mp h1
      have Fb:h j - h i=W*(2^e*(a j - a i)):=by
        dsimp [h,It]
        rw [← Nat.mul_sub_left_distrib,← Nat.mul_sub_left_distrib]
      rw [Fb] at BR
      rcases AK.dvd_mul.mp BR with Hc | hrest
      · exact Ge Hc
      · rcases AK.dvd_mul.mp hrest with AO | hadiff
        · have Gk:p∣2:=AK.dvd_of_dvd_pow AO
          exact Ge (dvd_trans Gk Pf)
        · have Cq:0< a j - a i:=Nat.sub_pos_of_lt (EC BK)
          have SJ:a j - a i≤ a k_last:=by
            have: a j≤ a k_last:=EC.monotone (show j≤ k_last by change j.val≤ k-1;omega)
            omega
          exact Ge (Qs p ((CK Cq hadiff).trans SJ) AK)
    intro i j Al
    rcases le_total i j with AC | Ff
    · exact LQ i j AC Al
    · exact (LQ j i Ff Al.symm).symm
  have IX:∀i:Fin k,(h i:ℝ)/Aa X=(a i:ℝ)/(Q:ℝ):=by
    intro i
    dsimp [h,It]
    rw [SZ]
    push_cast
    have P0:(Q:ℝ)≠0:=(Ar.mpr hQ).ne'
    have Qu:(W:ℝ)≠0:=(Ar.mpr hW).ne'
    have Ph:(2:ℝ)^e≠0:=by positivity
    field_simp [P0,Qu,Ph]
  have Lk:W*A=h k_last:=rfl
  have Ir:((W*A:ℕ):ℝ)/Aa X< c₀:=by
    rw [Lk,IX k_last]
    exact (div_lt_iff₀ (Ar.mpr hQ)).mpr (Hg k_last)
  have Ll:((W*A:ℕ):ℝ)≤ X:=by
    have h1:((W*A:ℕ):ℝ)< c₀*Aa X:=(div_lt_iff₀ Ho).mp Ir
    have h2:c₀*Aa X≤ Aa X:=by nlinarith
    have h3:Aa X≤ X:=by linarith [Real.log_le_sub_one_of_pos CT]
    linarith
  have LG:∀i:Fin k,(h i:ℝ)≤ X:=fun i=>
    (Acd.mpr (Fd.monotone (show i≤ k_last by change i.val≤ k-1;omega))).trans Ll
  let s:=Ds W L X (none:Option (Fin k))
  have Fm:0< s:=by
    unfold s Ds
    simp only [Option.elim_none]
    exact Acu (Acx (Acx CT (by norm_num)) (Ar.mpr hW))
      (pow_pos (by linarith: 0< AR W L R) _)
  have Pg:2*X≤(I/2)*s:=by
    have h1:(4/I)*X≤ s:=(Acv CT).mp UI
    have h2:=Ae h1 FK.le
    have Al:I*((4/I)*X)=4*X:=by field_simp [FK.ne']
    rw [Al] at h2
    linarith only [h2]
  have L0:∀m:Option (Fin k),
      (Bs c m (fun _=>1)-2*ε)*Ds W L X m≤ CN W 1 X c h m∧
      CN W 1 X c h m≤(Bs c m (fun _=>1)+2*ε)*Ds W L X m:=by
    intro m
    let P:=m.elim (W:ℝ) (fun _=>(W.totient:ℝ))
    have hP:0< P:=by
      cases m
      · exact Ar.mpr hW
      · exact Ar.mpr (Acb.mpr hW)
    have PV:P≤(W:ℝ):=by
      cases m
      · exact le_rfl
      · exact Acd.mpr (Nat.totient_le W)
    have Rv:1≤ Cl m:=by unfold Cl;simp;omega
    have Qq:0< AR W L R:=AcA Aco Lj
    have AO:AR W L R≤ AR W L R ^ Cl m:=
      (pow_one _).symm.trans_le (pow_le_pow_right₀ Lj Rv)
    have VT:2*P≤ε*AR W L R ^ Cl m:=by
      have h1:2*(W:ℝ)≤ AR W L R * ε:=(Acq Au).mp Qm
      have h2:=Ak AO Au.le
      have h3:=Ae PV (by norm_num:(0:ℝ)≤2)
      linarith only [h1,h2,h3]
    have GC:0≤ X/2/P:=Acw (Acw CT.le (by norm_num)) hP.le
    have QC:X≤ε*(X/2/P*AR W L R ^ Cl m):=by
      have hh:=Ae VT GC
      have he:X/2/P*(2*P)=X:=by field_simp [hP.ne']
      rw [he] at hh
      exact hh.trans_eq (by ring)
    have T3:|CN W 1 X c h m -
        (X/2/P)*CX W R (AW R c) m|≤ X:=by
      cases m with
      | none=>exact T4 h AF AP
      | some j=>exact T6 h AF AP LG j
    exact Ot GC Qq QC T3 (DV m)
  let S:=HN W 1 X
  let u:=HR W R c h
  have Qf:∑n∈S,u n^2≤2*I*s:=by
    have Hv:CN W 1 X c h none=∑n∈S,u n^2:=by
      simp only [CN,CC,Option.elim_none,AcH,S,u,R]
    rw [← Hv]
    have hh:=(L0 none).2
    rw [N4] at hh
    exact hh.trans (Ak (by linarith only [VR]) Fm.le)
  have Qh:(J/2)*(s*(Aa X/(8*(L:ℝ))))≤
      ∑n∈S,u n^2 * ∑i:Fin k,Bn (n+h i):=by
    let v:=s*(Aa X/(8*(L:ℝ)))
    have hv:0≤ v:=Aci Fm.le (by positivity)
    have DC (m:Fin k):(Jm m-2*ε)*v≤ CN W 1 X c h (some m):=by
      have hh:=(L0 (some m)).1
      rw [N5 c m ⟨0,AA⟩,Yk hW AA CT] at hh
      exact hh
    have U8:(J/2)*v≤∑m:Fin k,CN W 1 X c h (some m):=by
      have hh:=Aby (fun m (_:m∈(Af:Finset (Fin k)))=>DC m)
      rw [← AbD,AbK,AbH,AbT,Fintype.card_fin,nsmul_eq_mul] at hh
      exact (Ak (show J/2≤ J-(k:ℝ)*(2*ε) by linarith only [Pu,VS]) hv).trans hh
    have DW:(∑m:Fin k,CN W 1 X c h (some m))=
        ∑n∈S,u n^2 * ∑i:Fin k,Bn (n+h i):=by
      simp only [CN,CC,Option.elim_some,S,u,R]
      rw [AbC]
      exact Abz rfl (fun n _=>(AbE ..).symm)
    rw [← DW]
    exact U8
  have Qg:12*I*s<
      ∑n∈S,u n^2 * (((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ):=by
    have Gx:∑n∈S,u n^2 * ∑i:Fin k,Bn (n+h i)≤
        (2*Aa X) *
        ∑n∈S,u n^2 * (((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ):=by
      rw [AbE]
      refine Aby (fun n hn=>?_)
      have S3:∀i:Fin k,(n+h i).Prime→ Aa ((n+h i:ℕ):ℝ)≤2*Aa X:=by
        intro i hp
        have EH:(n:ℝ)≤ X:=(Acd.mpr (Ax.mp (Abw.mp hn).1).2).trans
          (Ach CT.le)
        have A5:((n+h i:ℕ):ℝ)≤ X^(2:ℕ):=by
          rw [Nat.cast_add];nlinarith only [EH,LG i,Ln]
        have hl:=Ab0 (Ar.mpr hp.pos) A5
        rwa [D0] at hl
      have Gm:=Xj (fun i=>n+h i) S3
      calc
        u n^2 * ∑i:Fin k,Bn (n+h i)
            ≤ u n^2 * ((((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ) *
                (2*Aa X)):=Ae Gm (Acp _)
        _=_:=by ring
    have IH:12*I*s*(2*Aa X)<(J/2)*(s*(Aa X/(8*(L:ℝ)))):=by
      have Px:12*I< J/(32*(L:ℝ)):=by
        have h1:12*I=(384*I)/32:=by ring
        have h2:J/(32*(L:ℝ))=(J/(L:ℝ))/32:=by ring
        linarith only [K9,h1,h2]
      have Fb:0< s*(2*Aa X):=Acu Fm (by positivity)
      have Al:(J/(32*(L:ℝ)))*(s*(2*Aa X))=(J/2)*(s*(Aa X/(8*(L:ℝ)))):=by ring
      calc
        12*I*s*(2*Aa X)=(12*I)*(s*(2*Aa X)):=by ring
        _<(J/(32*(L:ℝ)))*(s*(2*Aa X)):=mul_lt_mul_of_pos_right Px Fb
        _=(J/2)*(s*(Aa X/(8*(L:ℝ)))):=Al
    have BK:12*I*s*(2*Aa X)<(2*Aa X) *
        ∑n∈S,u n^2 * (((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ):=
      AcA IH (Qh.trans Gx)
    nlinarith only [BK,Ho]
  let Tout:=(Finset.Ioo (h ⟨0,by omega⟩) (h k_last)).filter (fun t=>∀i:Fin k,t≠h i)
  let Tcop:=(Ag (W*A)).filter (fun t=>(1+t).Coprime W∧∀i:Fin k,t≠h i)
  have Qi:∑n∈S,u n^2 * ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ)≤ I*s:=by
    have U3:∀n∈S,
        ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ)≤
        (2/Aa X) * ∑t∈Tcop,Bn (n+t):=by
      intro n hn
      have Gd:X/2<(n:ℝ):=(Nat.floor_lt (by positivity)).mp (Ax.mp (Abw.mp hn).1).1
      have TC:n≡1 [MOD W]:=(Abw.mp hn).2
      have AB:Tout.filter (fun t=>(n+t).Prime)⊆Tcop:=by
        intro t ht
        obtain ⟨Vl,JG⟩:=Abw.mp ht
        obtain ⟨Vj,JE⟩:=Abw.mp Vl
        have Me:t< W*A:=by
          rw [Lk];exact (Finset.mem_Ioo.mp Vj).2
        have DQ:(1+t).Coprime W:=by
          by_contra TE
          obtain ⟨p,AK,Ua,L6⟩:=Nat.Prime.not_coprime_iff_dvd.mp TE
          have TU:n≡1 [MOD p]:=TC.of_dvd L6
          have TX:n+t≡1+t [MOD p]:=TU.add_right t
          have Ub:p∣n+t:=modEq_zero_iff_dvd.mp (TX.trans (modEq_zero_iff_dvd.mpr Ua))
          have Gl:p≤ W:=CK hW L6
          have Aa4:p< n+t:=by
            have: (p:ℝ)<(n:ℝ):=by
              have T8: (p:ℝ)≤(W:ℝ):=by exact_mod_cast Gl
              linarith only [T8,Qy,Gd]
            have: p< n:=by exact_mod_cast this
            omega
          rcases (Nat.dvd_prime JG).mp Ub with h1 | he
          · exact AK.ne_one h1
          · omega
        exact Abw.mpr ⟨AE.mpr Me,DQ,JE⟩
      calc
        ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ)
            =∑_t∈Tout.filter (fun t=>(n+t).Prime),(1:ℝ):=by simp
        _≤∑t∈Tout.filter (fun t=>(n+t).Prime),(2/Aa X)*Bn (n+t):=by
          refine Aby (fun t ht=>?_)
          have JG:=(Abw.mp ht).2
          rw [Bn,if_pos JG]
          have TW:X/2≤((n+t:ℕ):ℝ):=by
            push_cast;linarith [Ab8 (α:=ℝ) t]
          have F9:Aa X / 2≤ Aa ((n+t:ℕ):ℝ):=
            S2.trans (Ab0 (by positivity) TW)
          have B8:=Ae F9 (show 0≤2/Aa X by positivity)
          have Al:(2/Aa X)*(Aa X / 2)=1:=by field_simp [Ho.ne']
          linarith only [B8,Al]
        _≤∑t∈Tcop,(2/Aa X)*Bn (n+t):=
          Abx AB (fun t _ _=>Aci (by positivity) (by
            unfold Bn;split_ifs with hp
            · exact log_natCast_nonneg _
            · exact le_rfl))
        _=(2/Aa X)*∑t∈Tcop,Bn (n+t):=(AbE ..).symm
    have JC:∑n∈S,u n^2 * ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ)≤
        (2/Aa X) * ∑t∈Tcop,DH W 1 X c h t:=by
      calc
        _≤∑n∈S,u n^2 * ((2/Aa X)*∑t∈Tcop,Bn (n+t)):=
          Aby (fun n hn=>Ae (U3 n hn) (Acp _))
        _=(2/Aa X) * ∑n∈S,∑t∈Tcop,u n^2 * Bn (n+t):=by
          rw [AbE]
          refine Abz rfl (fun n _=>?_)
          rw [← AcF,AcE (u n^2),AcF,AbE]
        _=(2/Aa X) * ∑t∈Tcop,DH W 1 X c h t:=by
          rw [AbC];rfl
    have UR:∀t∈Tcop,
        DH W 1 X c h t≤
        ((W:ℝ)/(W.totient:ℝ))*s*C_mod *
          (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
            (fun p=>¬ p∣W),(1+Aj p)) + X:=by
      intro t ht
      obtain ⟨JH,DQ,JE⟩:=Abw.mp ht
      have Vh:(t:ℝ)≤ X:=
        (Acd.mpr (AE.mp JH).le).trans Ll
      have Ji:=T5 h AP t Vh DQ
      have Dg:1≤ R:=one_le_two.trans B7.1
      have K6:0≤ BZ c:=(Ex c).le
      have Ts:=Wp K8 He R (AW R c) K6
        (fun r=>FC Dg c K6 (FB c) _)
        (fun p=>Bg h t p)
      have RX:Real.exp (8*(K_card:ℝ)/(D:ℝ))≤3:=by
        have F7:8*(K_card:ℝ)/(D:ℝ)≤1:=by
          rw [AcQ (Ar.mpr (by omega))]
          have: 8*K_card≤ D:=(Act _ _).trans (Acs _ _)
          exact_mod_cast this
        calc
          Real.exp (8*(K_card:ℝ)/(D:ℝ))≤ Real.exp 1:=exp_le_exp.mpr F7
          _≤3:=by linarith [Real.exp_one_lt_d9]
      have Up:∏p∈(Af:Finset ↥(An W R)).filter (fun p:↥(An W R)=>(Bg h t (p:ℕ)).isSome),
          (1+Aj (p:ℕ))≤
          ∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
            (fun p=>¬ p∣W),(1+Aj p):=by
        let eT:↥(An W R) ↪ ℕ:=⟨Subtype.val,Subtype.val_injective⟩
        let S1:Finset ↥(An W R):=(Af:Finset ↥(An W R)).filter (fun p:↥(An W R)=>(Bg h t (p:ℕ)).isSome)
        have RN:(∏p∈S1,(1+Aj (p:ℕ)))=∏p∈S1.map eT,(1+Aj p):=by
          rw [prod_map];rfl
        rw [RN]
        have AB:S1.map eT⊆
            ((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
              (fun p=>¬ p∣W):=by
          intro p hp
          obtain ⟨⟨p,L4⟩,EK,rfl⟩:=mem_map.mp hp
          have UZ:(Bg h t p).isSome:=(Abw.mp EK).2
          obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp UZ
          have Ht:=M7 hi
          have DR:p∣Nat.dist t (h i):=by
            rcases le_total t (h i) with A1 | A1
            · rw [Nat.dist_eq_sub_of_le A1]
              exact (Nat.modEq_iff_dvd' A1).mp Ht
            · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le A1]
              exact (Nat.modEq_iff_dvd' A1).mp Ht.symm
          have TF:Nat.dist t (h i)≠0:=(Nat.dist_pos_of_ne (JE i)).ne'
          refine Abw.mpr ⟨Finset.mem_biUnion.mpr ⟨i,AI i,
            Nat.mem_primeFactors.mpr ⟨By L4,DR,TF⟩⟩,DI L4⟩
        let Pbig:=((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
            (fun p=>¬ p∣W)
        have KZ:∀p∈Pbig,1≤1+Aj p:=fun p hp=>by
          obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (Abw.mp hp).1
          linarith [CL (Nat.prime_of_mem_primeFactors hi)]
        change ∏p∈S1.map eT,(1+Aj p)≤∏p∈Pbig,(1+Aj p)
        rw [← Finset.prod_sdiff AB]
        exact le_mul_of_one_le_left
          (AbJ (fun p hp=>zero_le_one.trans (KZ p (AB hp))))
          (Finset.one_le_prod (fun p hp=>KZ p (Finset.mem_sdiff.mp hp).1))
      have RR:Bp W R ^ k≤(9*(L:ℝ))^k * AR W L R ^ k:=by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (zero_le_one.trans (EV W R)) RS k
      have Tq:Dc W R (AW R c) (fun p=>Bg h t p)≤
          C_mod *
          (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
            (fun p=>¬ p∣W),(1+Aj p)) *
          AR W L R ^ k:=by
        have h1:=(le_abs_self _).trans Ts
        have Jo:0≤∏p∈(Af:Finset ↥(An W R)).filter (fun p:↥(An W R)=>(Bg h t (p:ℕ)).isSome),
            (1+Aj (p:ℕ)):=AbJ (fun p _=>by linarith [CL (By p.2)])
        have Uo:0≤∏p∈((Af:Finset (Fin k)).biUnion
            (fun i=>(Nat.dist t (h i)).primeFactors)).filter (fun p=>¬ p∣W),(1+Aj p):=
          AbJ (fun p hp=>by
            obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp (Abw.mp hp).1
            linarith [CL (Nat.prime_of_mem_primeFactors hi)])
        have RQ:0≤ Bp W R ^ k:=
          pow_nonneg (zero_le_one.trans (EV W R)) k
        have h2:
            (BZ c)^2 * Real.exp (8*(K_card:ℝ)/(D:ℝ)) *
              (∏p∈(Af:Finset ↥(An W R)).filter (fun p:↥(An W R)=>(Bg h t (p:ℕ)).isSome),
                (1+Aj (p:ℕ))) * Bp W R ^ k≤
            (BZ c)^2 * 3 *
              (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
                (fun p=>¬ p∣W),(1+Aj p)) * ((9*(L:ℝ))^k * AR W L R ^ k):=by
          apply Acj _ RR RQ (Aci (by positivity) Uo)
          apply Acj _ Up Jo (by positivity)
          exact Ae RX (Acp _)
        have KY:Dc W R (AW R c) (fun p=>Bg h t p)≤
            (BZ c)^2 * Real.exp (8*(K_card:ℝ)/(D:ℝ)) *
              (∏p∈(Af:Finset ↥(An W R)).filter (fun p:↥(An W R)=>(Bg h t (p:ℕ)).isSome),
                (1+Aj (p:ℕ))) * Bp W R ^ k:=by
          simpa only [Fintype.card_fin,K_card] using h1
        exact (KY.trans h2).trans_eq (by dsimp only [C_mod];ring)
      have UK:(X/2/(W.totient:ℝ)) * AR W L R ^ k=((W:ℝ)/(W.totient:ℝ))*s:=by
        unfold s Ds Cl
        simp only [Option.elim_none,Nat.add_zero,Fintype.card_fin]
        field_simp [(Ar.mpr hW).ne',(Ar.mpr (Acb.mpr hW)).ne']
        ring
      have T2:=(abs_le.mp Ji).2
      have Tl:(X/2/(W.totient:ℝ)) *
          Dc W R (AW R c) (fun p=>Bg h t p)≤
          ((W:ℝ)/(W.totient:ℝ))*s*C_mod *
          (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
            (fun p=>¬ p∣W),(1+Aj p)):=by
        have hm:=Ae Tq (show 0≤ X/2/(W.totient:ℝ) by positivity)
        calc
          _≤(X/2/(W.totient:ℝ)) * (C_mod *
              (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
                (fun p=>¬ p∣W),(1+Aj p)) * AR W L R ^ k):=hm
          _=((X/2/(W.totient:ℝ)) * AR W L R ^ k) * C_mod *
              (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
                (fun p=>¬ p∣W),(1+Aj p)):=by ring
          _=_:=by rw [UK]
      linarith only [T2,Tl]
    have FO:W≤ A:=by exact_mod_cast (Act _ _).trans Lz
    have FJ:((1+6*(k:ℝ))^(max 256 ((6*k)^2)))^4≤(A:ℝ):=(Acs _ _).trans Lz
    have Ra:=YI F4 hW FP FO FJ h (fun i=>
      ⟨2^e * a i,Nat.mul_le_mul_left (2^e)
        (EC.monotone (show i≤ k_last by change i.val≤ k-1;omega)),rfl⟩)
    have Qk:(Tcop.card:ℝ)≤((W*A:ℕ):ℝ):=by
      have: Tcop.card≤ W*A:=(BY (AbR _ _)).trans (by rw [card_range])
      exact_mod_cast this
    have U9:∑t∈Tcop,DH W 1 X c h t≤
        s*C_mod*C_coll*((W*A:ℕ):ℝ) + ((W*A:ℕ):ℝ)*X:=by
      calc
        _≤∑t∈Tcop,(((W:ℝ)/(W.totient:ℝ))*s*C_mod *
              (∏p∈((Af:Finset (Fin k)).biUnion (fun i=>(Nat.dist t (h i)).primeFactors)).filter
                (fun p=>¬ p∣W),(1+Aj p)) + X):=Aby UR
        _=((W:ℝ)/(W.totient:ℝ))*s*C_mod *
              (∑t∈Tcop,∏p∈((Af:Finset (Fin k)).biUnion
                (fun i=>(Nat.dist t (h i)).primeFactors)).filter
                (fun p=>¬ p∣W),(1+Aj p)) + (Tcop.card:ℝ)*X:=by
          rw [AbF,← AbE,AbH,nsmul_eq_mul]
        _≤((W:ℝ)/(W.totient:ℝ))*s*C_mod * (C_coll*((W.totient:ℝ)/(W:ℝ))*((W*A:ℕ):ℝ)) +
            ((W*A:ℕ):ℝ)*X:=by
          exact Ack (Ae Ra (by positivity)) (Ak Qk CT.le)
        _=s*C_mod*C_coll*((W*A:ℕ):ℝ) + ((W*A:ℕ):ℝ)*X:=by
          field_simp [(Ar.mpr hW).ne',(Ar.mpr (Acb.mpr hW)).ne']
    calc
      _≤(2/Aa X)*(s*C_mod*C_coll*((W*A:ℕ):ℝ) + ((W*A:ℕ):ℝ)*X):=
        JC.trans (Ae U9 (by positivity))
      _=2*C_mod*C_coll*(((W*A:ℕ):ℝ)/Aa X)*s + (((W*A:ℕ):ℝ)/Aa X)*(2*X):=by ring
      _≤2*C_mod*C_coll*c₀*s + 1*(2*X):=by
        apply Ack
        · exact Ak (Ae Ir.le (by positivity)) Fm.le
        · exact Ak (Ir.le.trans ID) (by positivity)
      _≤(I/2)*s + (I/2)*s:=Ack (Ak Rr Fm.le) (by linarith only [Pg])
      _=I*s:=by ring
  have Ui:0< ∑n∈S,u n^2 *
      ((((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ) -
        1 - ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ)):=by
    have DW:∑n∈S,u n^2 *
        ((((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ) -
          1 - ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ))=
        (∑n∈S,u n^2 * (((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ)) -
        (∑n∈S,u n^2) -
        (∑n∈S,u n^2 * ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ)):=by
      simp only [mul_sub,AcH,AbK]
    rw [DW]
    nlinarith only [Qf,Qg,Qi,FK,Fm]
  have RW:∃n∈S,
      (Tout.filter (fun t=>(n+t).Prime)).card + 1<
      ((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card:=by
    by_contra! QM
    have SG:∑n∈S,u n^2 *
        ((((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ) -
          1 - ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ))≤0:=by
      refine Finset.sum_nonpos (fun n hn=>?_)
      have SL:(((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card: ℝ)≤
          ((Tout.filter (fun t=>(n+t).Prime)).card: ℝ) + 1:=by exact_mod_cast QM n hn
      exact mul_nonpos_of_nonneg_of_nonpos (Acp _) (by linarith only [SL])
    linarith only [Ui,SG]
  obtain ⟨n,Hu,E7⟩:=RW
  have Rl:((Finset.Ioo (h ⟨0,by omega⟩) (h ⟨k-1,by omega⟩)).filter
      (fun t=>(∀i:Fin k,t≠h i)∧(n+t).Prime)).card + 1<
      ((Af:Finset (Fin k)).filter (fun i=>(n+h i).Prime)).card:=by
    simpa only [Tout,Finset.filter_filter] using E7
  obtain ⟨i,j,AC,r,hr,DF⟩:=OY F5 Fd Rl
  have Gd:X/2<(n:ℝ):=(Nat.floor_lt (by positivity)).mp (Ax.mp (Abw.mp Hu).1).1
  have TB:(n:ℝ)≤ X:=(Acd.mpr (Ax.mp (Abw.mp Hu).1).2).trans (Ach CT.le)
  have TA:X_min≤ n:=by
    have: (X_min:ℝ)<(n:ℝ):=by linarith only [QB,Gd]
    exact_mod_cast this.le
  have ED:∀t:Fin k,|(h t:ℝ)/Real.log (n:ℝ)-(a t:ℝ)/(Q:ℝ)| < ε_acc:=by
    intro t
    have I6:Aa (X/2)≤ Aa (n:ℝ):=Ab0 (by positivity) Gd.le
    have LV:Aa (n:ℝ)≤ Aa X:=Ab0 (by linarith only [CT,Gd]) TB
    have Hp:0< Aa (n:ℝ):=AcA (by positivity) (I5.trans I6)
    have TR:0≤(h t:ℝ)/Aa (n:ℝ) - (h t:ℝ)/Aa X:=by
      have Fc:(h t:ℝ)/Aa X≤(h t:ℝ)/Aa (n:ℝ):=
        CQ (Ab8 _) Hp LV
      linarith only [Fc]
    rw [← IX t,Acl TR]
    have Al:(h t:ℝ)/Aa (n:ℝ) - (h t:ℝ)/Aa X=
        ((h t:ℝ)/Aa X) * ((Aa X - Aa (n:ℝ))/Aa (n:ℝ)):=by
      field_simp [Hp.ne',Ho.ne']
    rw [Al]
    have Uz:(h t:ℝ)/Aa X≤1:=by
      rw [IX t]
      have Tb:=(div_lt_iff₀ (Ar.mpr hQ)).mpr (Hg t)
      linarith only [Tb,ID]
    have Rz:Aa X - Aa (n:ℝ)≤1:=by
      have h1:Aa X - Aa (X/2)=Aa 2:=by
        rw [Real.log_div CT.ne' (by norm_num)];ring
      linarith only [h1,I6,Real.log_two_lt_d9]
    have LS:0< Aa (X/2):=AcA (by positivity) I5
    have C6:(Aa X - Aa (n:ℝ))/Aa (n:ℝ)≤1/Aa (X/2):=by
      calc
        _≤1/Aa (n:ℝ):=B0 Rz Hp.le
        _≤1/Aa (X/2):=one_div_le_one_div_of_le LS I6
    have St:1/Aa (X/2)< ε_acc:=by
      rw [div_lt_iff₀ LS]
      have h2:=(Acq hε_acc).mp I5
      linarith only [h2]
    calc
      ((h t:ℝ)/Aa X) * ((Aa X - Aa (n:ℝ))/Aa (n:ℝ))
          ≤1 * (1/Aa (X/2)):=
        Acj Uz C6 (Acw (by linarith only [LV]) Hp.le) zero_le_one
      _< ε_acc:=by linarith only [St]
  exact ⟨n,h,TA,Fd,ED,i,j,AC,r,hr,DF⟩
end MaynardH2
end

theorem consecutiveShifts : PintzShifts.H2 :=
  MaynardH2.pintz_rational_core

end

theorem OMA.solution : type_of% @Erdos5.erdos_5.variants.pintz :=
  PintzLimits.main (PintzShifts.main primeDistribution consecutiveShifts) primeIndexLog
