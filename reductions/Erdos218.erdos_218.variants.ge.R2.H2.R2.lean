import OMAReductions.R_Erdos218_erdos_218_variants_ge_R2
import Mathlib

-- Reduction Erdos218.erdos_218.variants.ge.R2.H2.R2 of step Erdos218.erdos_218.variants.ge.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2

open Filter Finset
open scoped Topology
open scoped Classical

/-!
Recovering prime gap comparisons from raw interval counts

The only cancellation hypothesis concerns two sites in the same interval.
Each term counts subsets of arbitrary other primes. For fixed order, no
conditions on the intervening integers and no unsigned asymptotics enter.

* The marked interval becomes a count about a prime after a translation
  costing at most a fixed power of the width. One-sided terms cancel by
  shifting the rank of the center among primes.
* For a count n, expand z^n about successively smaller values of z.
  A geometric upper bound on binomial moments lets us move from z = 1
  to the void test z = 0 in finitely many steps. The threshold in N may
  depend on every fixed order used in the approximation.
* This gives reflection of joint hit probabilities at fixed grid points.
  Summing adjacent layers telescopes the off-diagonal contribution.
  All ties remain in the diagonal cells.
* A three-interval cover enlarges one logarithmic radius. Each cluster
  about a prime occurs at many ordinary integer positions. The loss for
  the diagonal cells is bounded by disjoint sums of divisor weights.

For the two upper bounds, compare V. Kuperberg, Sums of singular series
with large sets and the tail of the distribution of primes, arXiv
2210.09775, Theorems 1.1 and 4.1. At fixed order the factorial cost in an
upper sieve is offset by counting subsets instead of ordered tuples.
For triples, the exceptional primes divide a pairwise difference.
-/

-- A signed correlation with a single unmarked prime count. The two
-- tested sites are removed from the set whose r-subsets are counted.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ a b : ℕ, m ≤ b → b ≤ a → ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      let P := (N+1).nth Nat.Prime
      let T := P/N+1
      let x := a*T/m
      let y := b*T/m
      let S := fun n : ℕ =>
        (((Icc n (n+x+y)).filter Nat.Prime).erase (n+x)).erase (n+y)
      (∑ n ∈ range P, (((if Nat.Prime (n+x) then (1:ℝ) else 0) -
        (if Nat.Prime (n+y) then (1:ℝ) else 0)) * ((S n).card.choose r : ℝ))) / N)
        atTop (𝓝 0)

-- A single upper sieve estimate for counts in ordinary intervals
-- of radius floor(log X). Only fixed binomial orders are needed.
def H2 : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℕ, 2 ≤ r → ∀ᶠ X : ℕ in atTop,
    let W := ⌊Real.log X⌋₊
    (∑ x ∈ range X, (((Icc (x-W) (x+W)).filter Nat.Prime).card.choose r : ℝ)) ≤
      X * B^r

-- Three-shift upper sieve. Only primes dividing a pairwise difference
-- occur in the loss factor. The shifted primes need not be consecutive.
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d e : ℕ,
    0 < d → 0 < e → d ≤ X → e ≤ X →
    (∑ p ∈ range X, if Nat.Prime p ∧ Nat.Prime (p-d) ∧ Nat.Prime (p+e)
      then (1:ℝ) else 0) ≤
      (C * X / (Real.log X)^3) *
        ∏ q ∈ (d*e*(d+e)).primeFactors, (1 + 3/(q:ℝ))

lemma no_left (i x : ℕ) :
    ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card = 0 ↔
      x < primeGap i := by
  have hm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hi := hm (Nat.lt_succ_self i)
  unfold primeGap
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    by_contra! hx
    have he := @h ((i+1).nth Nat.Prime - i.nth Nat.Prime) (mem_Icc.mpr ⟨Nat.sub_pos_of_lt hi,hx⟩)
    rw [Nat.sub_sub_self hi.le] at he
    exact he (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)
  · intro hx d hd hp
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have hlt : Nat.count Nat.Prime ((i+1).nth Nat.Prime - d) < i + 1 := by
      apply hm.lt_iff_lt.mp
      rw [Nat.nth_count hp]
      omega
    have hle := hm.monotone (Nat.le_of_lt_succ hlt)
    rw [Nat.nth_count hp] at hle
    omega

lemma no_right (i y : ℕ) :
    ((Icc 1 y).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card = 0 ↔
      y < primeGap (i+1) := by
  have hm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hi := hm (Nat.lt_succ_self (i+1))
  unfold primeGap
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · intro h
    by_contra! hy
    have he := @h ((i+1+1).nth Nat.Prime - (i+1).nth Nat.Prime) (mem_Icc.mpr ⟨Nat.sub_pos_of_lt hi,hy⟩)
    rw [Nat.add_sub_of_le hi.le] at he
    exact he (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i+1+1))
  · intro hy d hd hp
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have hlt : i + 1 < Nat.count Nat.Prime ((i+1).nth Nat.Prime + d) := by
      apply hm.lt_iff_lt.mp
      rw [Nat.nth_count hp]
      omega
    have hle := hm.monotone (show i + 1 + 1 ≤ _ from hlt)
    rw [Nat.nth_count hp] at hle
    omega

-- Moving a binomial expansion in short steps permits exponentially growing
-- moment bounds. In particular no factorial decay of the moments is needed.
lemma shift_rec (z u : ℝ) (n k : ℕ) :
    (∑ j ∈ range (k+1), u^j * ((n+1).choose j : ℝ) * z^(n+1-j)) =
      z * (∑ j ∈ range (k+1), u^j * (n.choose j : ℝ) * z^(n-j)) +
      u * (∑ j ∈ range k, u^j * (n.choose j : ℝ) * z^(n-j)) := by
  rw [sum_range_succ', sum_range_succ', mul_add, mul_sum, mul_sum, add_right_comm,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl ?_
    intro j _
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
    by_cases h : j < n
    · rw [show n - j = n - (j+1) + 1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show n < j+1 by omega)]
      push_cast
      ring
  · simp [pow_succ, mul_comm]

lemma shift_error (z q : ℝ) (hz : |z| ≤ 1) (hq : |q| ≤ 1) (n k : ℕ) :
    |q^n - ∑ j ∈ range k, (q-z)^j * (n.choose j : ℝ) * z^(n-j)| ≤
      |q-z|^k * (n.choose k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [sum_range_succ']
      simp [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ _)]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [range_zero, sum_empty, sub_zero, abs_pow, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, one_mul]
      exact pow_le_one₀ (abs_nonneg q) hq
    | succ k =>
      rw [shift_rec, pow_succ, Nat.choose_succ_succ, Nat.cast_add, pow_succ |q-z|]
      set A := ∑ j ∈ range (k+1), (q-z)^j * (n.choose j : ℝ) * z^(n-j)
      set B := ∑ j ∈ range k, (q-z)^j * (n.choose j : ℝ) * z^(n-j)
      rw [show q^n * q - (z*A + (q-z)*B) =
        z*(q^n-A) + (q-z)*(q^n-B) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc
        _ ≤ 1 * (|q-z|^(k+1) * (n.choose (k+1) : ℝ)) +
              |q-z| * (|q-z|^k * (n.choose k : ℝ)) :=
          add_le_add (mul_le_mul hz (ih (k+1)) (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _))
        _ = _ := by rw [pow_succ]; ring

lemma shift_coeff_error (z q : ℝ) (hz : |z| ≤ 1) (hq : |q| ≤ 1) (r k n : ℕ) :
    |(n.choose r : ℝ) * q^(n-r) - ∑ j ∈ range k,
      ((q-z)^j * ((r+j).choose r : ℝ)) *
      ((n.choose (r+j) : ℝ) * z^(n-(r+j)))| ≤
      (|q-z|^k * ((r+k).choose r : ℝ)) * (n.choose (r+k) : ℝ) := by
  have hc (j : ℕ) : (n.choose (r+j) : ℝ) * ((r+j).choose r : ℝ) =
      (n.choose r : ℝ) * ((n-r).choose j : ℝ) := by
    exact_mod_cast (by
      rw [Nat.choose_mul (Nat.le_add_right r j), Nat.add_sub_cancel_left] :
      n.choose (r+j) * (r+j).choose r = n.choose r * (n-r).choose j)
  have he := mul_le_mul_of_nonneg_left (shift_error z q hz hq (n-r) k)
    (Nat.cast_nonneg (α := ℝ) (n.choose r))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose r)), ← abs_mul, mul_sub, mul_sum] at he
  simp only [Nat.abs_cast] at he
  refine le_trans (le_of_eq ?_) (le_trans he (le_of_eq ?_))
  · congr 2
    refine sum_congr rfl ?_
    intro j _
    rw [Nat.sub_sub]
    linear_combination (q-z)^j * z^(n-(r+j)) * hc j
  · linear_combination -(|q-z|^k) * hc k

lemma zero_via_approx (f : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, |f N - g N| ≤ ε) : Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨g,hg,he⟩ := h (ε/2) (half_pos hε)
  filter_upwards [he, Metric.tendsto_nhds.mp hg (ε/2) (half_pos hε)] with N hN hgN
  rw [Real.dist_eq, sub_zero] at hgN ⊢
  exact lt_of_le_of_lt (by simpa using abs_add_le (f N - g N) (g N)) (by linarith)

lemma move_once (F : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ) (B : ℝ) (hB : 0 < B)
    (bound : ∀ r : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ f : ℕ → ℝ,
      (∀ n : ℕ, |f n| ≤ A * (n.choose r : ℝ)) →
      ∀ᶠ N in atTop, |F N f| ≤ 6 * A * B^r)
    (z q : ℝ) (hz : |z| ≤ 1) (hq : |q| ≤ 1) (hd : |q-z| * (2*B) < 1)
    (prev : ∀ r : ℕ, Tendsto (fun N => F N (fun n => (n.choose r : ℝ) * z^(n-r)))
      atTop (𝓝 0)) (r : ℕ) :
    Tendsto (fun N => F N (fun n => (n.choose r : ℝ) * q^(n-r))) atTop (𝓝 0) := by
  apply zero_via_approx
  intro ε hε
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hd).const_mul (6*(2*B)^r)
  rw [mul_zero] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let d := fun j : ℕ => (q-z)^j * ((r+j).choose r : ℝ)
  let P := ∑ j ∈ range k, d j • (fun n : ℕ => (n.choose (r+j) : ℝ) * z^(n-(r+j)))
  refine ⟨fun N => F N P, ?_, ?_⟩
  · simp only [P, map_sum, map_smul, smul_eq_mul]
    have ht := tendsto_finsetSum (range k) (fun j _ => (prev (r+j)).const_mul (d j))
    simpa using ht
  · let A := |q-z|^k * ((r+k).choose r : ℝ)
    have ha : 0 ≤ A := by unfold A; positivity
    have he := bound (r+k) A ha
      ((fun n : ℕ => (n.choose r : ℝ) * q^(n-r)) - P) (fun n => by
        simpa only [Pi.sub_apply, P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, d, A] using
          shift_coeff_error z q hz hq r k n)
    filter_upwards [he] with N hN
    rw [map_sub] at hN
    have hc : ((r+k).choose r : ℝ) ≤ 2^(r+k) := by exact_mod_cast Nat.choose_le_two_pow _ _
    refine hN.trans (le_trans ?_ (le_of_lt hk))
    dsimp [A]
    calc
      _ ≤ 6 * (|q-z|^k * 2^(r+k)) * B^(r+k) := by gcongr
      _ = _ := by rw [pow_add, pow_add]; ring

lemma moments_to_void (F : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ) (B : ℝ) (hB : 0 < B)
    (bound : ∀ r : ℕ, ∀ A : ℝ, 0 ≤ A → ∀ f : ℕ → ℝ,
      (∀ n : ℕ, |f n| ≤ A * (n.choose r : ℝ)) →
      ∀ᶠ N in atTop, |F N f| ≤ 6 * A * B^r)
    (h : ∀ r : ℕ, Tendsto (fun N => F N (fun n => (n.choose r : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun N => F N (fun n => if n = 0 then 1 else 0)) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*B)
  have hm₀ : (0:ℝ) < m := lt_trans (by positivity) hm
  let z := fun i : ℕ => 1 - (i : ℝ) / m
  have hz (i : ℕ) (hi : i ≤ m) : |z i| ≤ 1 := by
    have hi' : (i : ℝ) / m ≤ 1 := (div_le_one hm₀).mpr (by exact_mod_cast hi)
    have hi₀ : 0 ≤ (i : ℝ) / m := by positivity
    unfold z
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht (i : ℕ) (hi : i ≤ m) (r : ℕ) :
      Tendsto (fun N => F N (fun n => (n.choose r : ℝ) * z i ^ (n-r)))
        atTop (𝓝 0) := by
    induction i generalizing r with
    | zero => simpa [z] using h r
    | succ i ih =>
      apply move_once F B hB bound (z i) (z (i+1)) (hz i (by omega)) (hz _ hi)
      · have hd : z (i+1) - z i = - (1 / (m:ℝ)) := by
          simp only [z, Nat.cast_add, Nat.cast_one, add_div]
          ring
        rw [hd, abs_neg, abs_of_pos (by positivity : 0 < (1:ℝ) / m), div_mul_eq_mul_div,
          one_mul, div_lt_one hm₀]
        exact hm
      · exact ih (by omega)
  have he : (fun n : ℕ => (n.choose 0 : ℝ) * z m ^ (n-0)) =
      (fun n => if n = 0 then (1 : ℝ) else 0) := by
    funext n
    cases n <;> simp [z, div_self hm₀.ne']
  rw [← he]
  exact ht m le_rfl 0

lemma six_terms (a b c d u r : ℕ) (hab : a + b ≤ u) (hcd : c + d ≤ u)
    (A : ℝ) (ha : 0 ≤ A) (f : ℕ → ℝ)
    (hf : ∀ n, |f n| ≤ A * (n.choose r : ℝ)) :
    |(f (a+b) - f a - f b) - (f (c+d) - f c - f d)| ≤ 6*A*(u.choose r : ℝ) := by
  have h (n : ℕ) (hn : n ≤ u) : |f n| ≤ A * (u.choose r : ℝ) :=
    (hf n).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_choose r hn) ha)
  refine (abs_sub _ _).trans ?_
  have aux (x y : ℕ) (he : x+y ≤ u) :
      |f (x+y) - f x - f y| ≤ 3*A*(u.choose r : ℝ) := by
    refine (abs_sub _ _).trans ?_
    linarith [abs_sub (f (x+y)) (f x), h (x+y) he, h x (by omega), h y (by omega)]
  linarith [aux a b hab, aux c d hcd]

lemma hit_value (a b : ℕ) :
    ((if a+b = 0 then (1:ℝ) else 0) - (if a = 0 then 1 else 0) -
      (if b = 0 then 1 else 0)) = (if 0 < a ∧ 0 < b then 1 else 0) - 1 := by
  cases a <;> cases b <;> norm_num

lemma rectangle_balance (a b c d u : ℕ → ℕ → ℕ)
    (hab : ∀ N i, a N i + b N i ≤ u N i) (hcd : ∀ N i, c N i + d N i ≤ u N i)
    (B : ℝ) (hB : 0 < B)
    (size : ∀ r : ℕ, ∀ᶠ N : ℕ in atTop,
        (∑ i ∈ range N, ((u N i).choose r : ℝ)) / N ≤ B^r)
    (mix : ∀ r : ℕ, 2 ≤ r → Tendsto (fun N : ℕ =>
      let J := fun l v : ℕ => ((l+v).choose r : ℝ) - (l.choose r : ℝ) - (v.choose r : ℝ)
      (∑ i ∈ range N, (J (a N i) (b N i) - J (c N i) (d N i))) / N)
        atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N,
      ((if 0 < a N i ∧ 0 < b N i then (1:ℝ) else 0) -
      (if 0 < c N i ∧ 0 < d N i then (1:ℝ) else 0))) / N) atTop (𝓝 0) := by
  let D := fun (f : ℕ → ℝ) (x y : ℕ) => f (x+y) - f x - f y
  let S := fun (N : ℕ) (f : ℕ → ℝ) (i : ℕ) =>
    D f (a N i) (b N i) - D f (c N i) (d N i)
  let F : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun N =>
    { toFun := fun f => (∑ i ∈ range N, S N f i) / N
      map_add' := by
        intro f g
        rw [← add_div, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl ?_
        intro i _
        simp only [S, D, Pi.add_apply]
        ring
      map_smul' := by
        intro t f
        rw [RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, mul_sum]
        congr 1
        refine sum_congr rfl ?_
        intro i _
        simp only [S, D, Pi.smul_apply, smul_eq_mul]
        ring }
  have hb (r : ℕ) (A : ℝ) (hA : 0 ≤ A) (f : ℕ → ℝ)
      (hf : ∀ n, |f n| ≤ A * (n.choose r : ℝ)) :
      ∀ᶠ N in atTop, |F N f| ≤ 6 * A * B^r := by
    filter_upwards [size r] with N hN
    change |(∑ i ∈ range N, S N f i) / (N:ℝ)| ≤ _
    rw [abs_div, Nat.abs_cast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ 6*A))
    rw [← mul_div_assoc, mul_sum]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    exact sum_le_sum fun i _ => six_terms _ _ _ _ _ r (hab N i) (hcd N i) A hA f hf
  have hh (r : ℕ) : Tendsto (fun N => F N (fun n => (n.choose r : ℝ))) atTop (𝓝 0) := by
    by_cases hr : 2 ≤ r
    · exact mix r hr
    · have hr' : r = 0 ∨ r = 1 := by omega
      rcases hr' with rfl | rfl <;> simp [F, S, D, sum_add_distrib]
  have ht := moments_to_void F B hB hb hh
  simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, S, D, hit_value, sub_sub_sub_cancel_right]
    using ht

-- A layer separates pairs in different bins. The signed within-bin term
-- remains, including every pair with exactly equal gaps.
lemma layer (a b s t U : ℕ) (hst : s ≤ t) (htu : t ≤ U) :
    let H := fun x y : ℕ => if x < min a b ∧ max a b ≤ y then
      (if b ≤ a then (1:ℝ) else -1) else 0
    let Q := fun x y : ℕ => (if a ≤ x ∧ b ≤ y then (1:ℝ) else 0) -
      (if b ≤ x ∧ a ≤ y then (1:ℝ) else 0)
    H s U - H t U = H s t + Q t s - Q U s + Q U t := by
  simp only [lt_min_iff, max_le_iff]
  grind

lemma strip_sum (a b m n : ℕ) (hm : m ≤ n) (t : ℕ → ℕ) (ht : Monotone t) :
    let H := fun x y : ℕ => if x < min a b ∧ max a b ≤ y then
      (if b ≤ a then (1:ℝ) else -1) else 0
    let Q := fun x y : ℕ => (if a ≤ x ∧ b ≤ y then (1:ℝ) else 0) -
      (if b ≤ x ∧ a ≤ y then (1:ℝ) else 0)
    H (t m) (t n) = (∑ j ∈ Ico m n, Q (t (j+1)) (t j)) - Q (t n) (t m) +
      ∑ j ∈ Ico m n, H (t j) (t (j+1)) := by
  intro H Q
  let f := fun j : ℕ => -H (t j) (t n) - Q (t n) (t j)
  have he : (∑ j ∈ Ico m n, (Q (t (j+1)) (t j) + H (t j) (t (j+1)))) =
      f n - f m := by
    rw [← sum_Ico_sub f hm]
    refine sum_congr rfl ?_
    intro j hj
    have h := layer a b (t j) (t (j+1)) (t n) (ht (Nat.le_succ _))
      (ht (mem_Ico.mp hj).2)
    unfold f H Q
    dsimp only at h
    linarith only [h]
  have h0 : H (t n) (t n) = 0 := if_neg (by omega)
  have h1 : Q (t n) (t n) = 0 := by simp [Q, and_comm]
  rw [sum_add_distrib] at he
  unfold f at he
  rw [h0,h1] at he
  linarith only [he]

lemma cell_control (i x y : ℕ) :
    |if x < min (primeGap i) (primeGap (i+1)) ∧
        max (primeGap i) (primeGap (i+1)) ≤ y then
      (if primeGap (i+1) ≤ primeGap i then (1:ℝ) else -1) else 0| ≤
      (((Ioc x y).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card : ℝ) *
      (((Ioc x y).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card : ℝ) := by
  split
  next h =>
    rw [lt_min_iff, max_le_iff] at h
    have hm := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).monotone
    have hl : 1 ≤ ((Ioc x y).filter fun d =>
        Nat.Prime ((i+1).nth Nat.Prime - d)).card := by
      apply card_pos.mpr
      refine ⟨primeGap i, mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1.1,h.2.1⟩, ?_⟩⟩
      unfold primeGap
      rw [Nat.sub_sub_self (hm (Nat.le_succ i))]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hr : 1 ≤ ((Ioc x y).filter fun d =>
        Nat.Prime ((i+1).nth Nat.Prime + d)).card := by
      apply card_pos.mpr
      refine ⟨primeGap (i+1), mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.1.2,h.2.2⟩, ?_⟩⟩
      unfold primeGap
      rw [Nat.add_sub_of_le (hm (Nat.le_succ (i+1)))]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hp := Nat.mul_le_mul hl hr
    split <;> simp only [abs_neg, abs_one] <;> exact_mod_cast hp
  next => rw [abs_zero]; positivity

lemma average_strip (N m n : ℕ) (hm : m ≤ n) (t : ℕ → ℕ) (ht : Monotone t) :
    let H := fun x y : ℕ =>
      (∑ i ∈ range N, if t x < min (primeGap i) (primeGap (i+1)) ∧
        max (primeGap i) (primeGap (i+1)) ≤ t y then
        (if primeGap (i+1) ≤ primeGap i then (1:ℝ) else -1) else 0) / N
    let Q := fun x y : ℕ => (∑ i ∈ range N,
      ((if primeGap i ≤ t x ∧ primeGap (i+1) ≤ t y then (1:ℝ) else 0) -
        (if primeGap (i+1) ≤ t x ∧ primeGap i ≤ t y then (1:ℝ) else 0))) / N
    H m n = (∑ j ∈ Ico m n, Q (j+1) j) - Q n m + ∑ j ∈ Ico m n, H j (j+1) := by
  intro H Q
  unfold H Q
  rw [← sum_div, ← sum_div, ← sub_div, ← add_div, sum_comm (s := Ico m n),
    sum_comm (s := Ico m n), ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => strip_sum (primeGap i) (primeGap (i+1)) m n hm t ht

lemma band_estimate (K : ℕ) (C : ℝ) (hC : 0 < C)
    (X : ℕ → ℝ) (H Q : ℕ → ℕ → ℕ → ℕ → ℝ)
    (he : ∀ m : ℕ, 0 < m → ∀ N : ℕ,
      X N = (∑ j ∈ Ico m (K*m), Q m (j+1) j N) - Q m (K*m) m N +
        ∑ j ∈ Ico m (K*m), H m j (j+1) N)
    (hq : ∀ m : ℕ, 0 < m → ∀ a b : ℕ, m ≤ b → b ≤ a → a ≤ K*m →
      Tendsto (Q m a b) atTop (𝓝 0))
    (hk : 1 < K)
    (hd : ∀ m : ℕ, 0 < m → ∀ᶠ N in atTop,
      (∑ j ∈ Ico m (K*m), |H m j (j+1) N|) ≤ C / m) : Tendsto X atTop (𝓝 0) := by
  apply zero_via_approx
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε)
  have hm₀ : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hm' : 0 < m := by exact_mod_cast hm₀
  have hkm : m ≤ K*m := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨fun N => (∑ j ∈ Ico m (K*m), Q m (j+1) j N) - Q m (K*m) m N, ?_, ?_⟩
  · have hh := tendsto_finsetSum (Ico m (K*m)) (f := fun j => Q m (j+1) j)
      (a := fun _ => (0:ℝ)) fun j hj =>
        hq m hm' _ _ (mem_Ico.mp hj).1 (Nat.le_succ _) (mem_Ico.mp hj).2
    simpa using hh.sub (hq m hm' _ _ le_rfl hkm le_rfl)
  · filter_upwards [hd m hm'] with N hN
    rw [he m hm' N, add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans (hN.trans ?_)
    exact (div_le_iff₀ hm₀).mpr (by linarith [(div_lt_iff₀ hε).mp hm])

lemma scale_ineq (N : ℕ) (hN : 0 < N) :
    let P := (N+1).nth Nat.Prime
    let T := P/N + 1
    let X := P+T
    X ≤ 2*N*T ∧ (∀ K : ℕ, 2*K ≤ N → K*T ≤ X) ∧
      (T:ℝ) ≤ 10 * Real.log X := by
  intro P T X
  have hp : N+1+2 ≤ P := Nat.add_two_le_nth_prime _
  have hn : 1 ≤ P/N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
  have hT : 1 < T := by unfold T; omega
  have h₁ : P ≤ N*T := by
    unfold T
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm N]
    exact (Nat.lt_div_mul_add hN).le
  have h₂ : (P/N)*N ≤ P := Nat.div_mul_le_self _ _
  constructor
  · have h₃ : T ≤ N*T := Nat.le_mul_of_pos_left _ hN
    unfold X
    rw [mul_assoc, two_mul]
    omega
  constructor
  · intro K hK
    refine le_trans ?_ (Nat.le_add_right P T)
    calc
      _ ≤ K*(2*(P/N)) := Nat.mul_le_mul_left K (by unfold T; omega)
      _ = (P/N)*(2*K) := by ring
      _ ≤ (P/N)*N := Nat.mul_le_mul_left _ hK
      _ ≤ P := h₂
  have hp' : (P-1).primeCounting = N+1 := by
    rw [Nat.primeCounting_sub_one]
    exact Nat.primeCounting'_nth_eq _
  have hc := (Chebyshev.psi_ge (P-1)).trans (Chebyshev.psi_le_primeCounting_mul_log (P-1))
  rw [hp', Nat.cast_sub (show 1 ≤ P by omega), Nat.cast_one, sub_add_cancel, Nat.cast_add,
    Nat.cast_one] at hc
  have hp₀ : (2:ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
  have hx : (P:ℝ) ≤ X := by exact_mod_cast (Nat.le_add_right P T)
  have hlog := Real.log_le_log (by linarith : (0:ℝ) < P) hx
  have hlog' := Real.log_le_log (by linarith : 0 < (P:ℝ)-1) (show (P:ℝ)-1 ≤ X by linarith)
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hX : 1/2 ≤ Real.log X := hl.trans
    (Real.log_le_log (by norm_num) (hp₀.trans hx))
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : ((T:ℝ)-1)*N ≤ P := by
    dsimp [T]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact_mod_cast h₂
  have hh : ((P:ℝ)-1)/2 ≤ (N+2 : ℝ) * Real.log X := by
    linarith only [hc,hlog, mul_le_mul_of_nonneg_left hlog' (by positivity : (0:ℝ) ≤ N+1),
      mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (P:ℝ)-1)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < N)
  linarith only [hh, hdiv, hN', hX,
    mul_le_mul_of_nonneg_right hN' (by linarith : 0 ≤ Real.log X),
    mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg N)]

-- The preceding reduction R1 also uses Chebyshev for growth of T.
-- Here we evaluate the prime-counting function exactly just before P.
lemma scale_large (m : ℕ) : ∀ᶠ N : ℕ in atTop,
    m ≤ (N+1).nth Nat.Prime / N + 1 := by
  let P := fun N : ℕ => (N+1).nth Nat.Prime
  let q := fun N : ℕ => P N - 1
  have hq : Tendsto (fun N => (q N : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono _ tendsto_id
    intro N
    change N ≤ (N+1).nth Nat.Prime - 1
    have h := Nat.add_two_le_nth_prime (N+1)
    omega
  have hl := Real.tendsto_log_atTop.comp hq
  let c := Real.log 4 + 1
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop 0, hq.eventually (eventually_gt_atTop 1),
    hq.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
    hl.eventually (eventually_ge_atTop ((m:ℝ)*c))] with N hN hqN hpc hlg
  have he : (q N).primeCounting = N+1 := by
    rw [show q N = P N - 1 by rfl, Nat.primeCounting_sub_one]
    exact Nat.primeCounting'_nth_eq _
  rw [Nat.floor_natCast, he] at hpc
  have h := (le_div_iff₀ (Real.log_pos hqN)).mp hpc
  change (m:ℝ)*c ≤ Real.log (q N) at hlg
  have hi : (N:ℝ) ≤ ↑(N+1 : ℕ) := by exact_mod_cast Nat.le_succ N
  have hh : m*N ≤ q N := by
    have h₁ := mul_le_mul_of_nonneg_right hi (Real.log_pos hqN).le
    have h₂ := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg N)
    have h₃ : (m:ℝ)*N*c ≤ (q N:ℝ)*c := by
      change _ ≤ c * q N at h
      linarith only [h₁,h₂,h]
    exact_mod_cast le_of_mul_le_mul_right h₃ hc
  exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hN).mpr (le_trans hh (Nat.sub_le _ _)))

lemma sample_tends :
    Tendsto (fun N : ℕ => (N+1).nth Nat.Prime + ((N+1).nth Nat.Prime/N+1))
      atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro N
  dsimp only [id]
  have h := Nat.add_two_le_nth_prime (N+1)
  exact le_trans (show N ≤ (N+1).nth Nat.Prime by omega) (Nat.le_add_right _ _)

-- Enlarge a single logarithmic radius. A three-window cover needs a
-- moment comparison even in the case of strong dependence.
lemma choose_cover (n u r : ℕ) (hn : n ≤ 3*u) (hu : 2*r ≤ u) :
    n.choose r ≤ 6^r*u.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
    rw [Nat.choose_succ_right_eq, mul_assoc, Nat.choose_succ_right_eq]
    calc
      _ ≤ (6^r*u.choose r)*(6*(u-r)) :=
        Nat.mul_le_mul (ih (by omega)) (by omega)
      _ = _ := by ring

lemma three_choose (n a b c r : ℕ) (hn : n ≤ a+b+c) :
    n.choose r ≤ 64^r * (1 + a.choose r + b.choose r + c.choose r) := by
  let u := max (max a b) c
  have hu : n ≤ 3*u := by unfold u; omega
  by_cases h : 2*r ≤ u
  · have hm : u.choose r ≤ 1 + a.choose r + b.choose r + c.choose r := by
      unfold u
      rw [max_def,max_def]
      split_ifs <;> omega
    exact (choose_cover n u r hu h).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) r) hm)
  · calc
      _ ≤ 2^n := Nat.choose_le_two_pow _ _
      _ ≤ 2^(6*r) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 64^r := by rw [pow_mul]; rfl
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

lemma triple_cover (n W : ℕ) :
    let d := W/2
    let A := fun u w : ℕ => (Icc (u-w) (u+w)).filter Nat.Prime
    (A n W).card ≤ (A n d).card + (A (n+(d+1)) d).card +
      (if d+1 ≤ n then (A (n-(d+1)) d).card else 0) := by
  intro d A
  let B := if d+1 ≤ n then A (n-(d+1)) d else ∅
  have hw : W ≤ 2*d+1 := by unfold d; omega
  have hb : A n W ⊆ (A n d ∪ A (n+(d+1)) d) ∪ B := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rw [mem_Icc] at hp
    by_cases h : p < n-d
    · refine mem_union.mpr (Or.inr ?_)
      unfold B
      rw [if_pos (show d+1 ≤ n by omega)]
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp'⟩
    · refine mem_union.mpr (Or.inl (mem_union.mpr ?_))
      by_cases he : p ≤ n+d
      · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp'⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp'⟩)
  apply (card_le_card hb).trans
  refine (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ?_)
  unfold B
  split <;> simp

lemma shifted_sums (X h : ℕ) (hh : h ≤ X) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ range X, f n) ≤ (∑ i ∈ range (2*X), f i) ∧
    (∑ n ∈ range X, f (n+h)) ≤ (∑ i ∈ range (2*X), f i) ∧
    (∑ n ∈ range X, if h ≤ n then f (n-h) else 0) ≤ (∑ i ∈ range (2*X), f i) := by
  have aux (s : Finset ℕ) (g : ℕ → ℕ) (hi : Set.InjOn g ↑s)
      (hg : ∀ n ∈ s, g n < 2*X) :
      (∑ n ∈ s, f (g n)) ≤ ∑ i ∈ range (2*X), f i := by
    rw [← sum_image hi]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (hg j hj)
  constructor
  · exact aux _ id (Function.injective_id.injOn) fun n hn => by
      rw [mem_range] at hn
      exact lt_of_lt_of_le hn (by omega)
  constructor
  · exact aux _ (· + h) (fun _ _ _ _ e => Nat.add_right_cancel e) fun n hn => by
      rw [mem_range] at hn
      omega
  · rw [← sum_filter]
    refine aux _ (· - h) ?_ ?_
    · intro a ha b hb he
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      dsimp only at he
      omega
    · intro n hn
      have hn' := mem_range.mp (mem_filter.mp hn).1
      omega

lemma larger_moment (X W r : ℕ) (hw : W/2+1 ≤ X) (hr : 0 < r) :
    let M := fun w n : ℕ => (((Icc (n-w) (n+w)).filter Nat.Prime).card.choose r : ℝ)
    (∑ n ∈ range X, M W n) ≤
      64^r * (X + 3 * ∑ n ∈ range (2*X), M (W/2) n) := by
  intro M
  let d := W/2
  let F := M d
  have hp (n : ℕ) : M W n ≤ (64:ℝ)^r *
      (1 + F n + F (n+(d+1)) + if d+1 ≤ n then F (n-(d+1)) else 0) := by
    have ha := three_choose _ _ _ _ r (triple_cover n W)
    unfold F M d
    dsimp only at ha
    by_cases hh : W/2+1 ≤ n
    · rw [if_pos hh] at ha ⊢
      exact_mod_cast ha
    · rw [if_neg hh] at ha ⊢
      rw [Nat.choose_eq_zero_of_lt hr] at ha
      exact_mod_cast ha
  refine (sum_le_sum (s := range X) fun n _ => hp n).trans ?_
  rw [← mul_sum]
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  obtain ⟨h₁,h₂,h₃⟩ := shifted_sums X (d+1) hw F (fun n => Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change _ ≤ (X:ℝ) + 3 * ∑ n ∈ range (2*X), F n
  linarith only [h₁,h₂,h₃]

lemma log_small (L : ℕ) :
    ∀ᶠ X : ℕ in atTop, (L:ℝ) * Real.log X < X := by
  have ht : Tendsto (fun X : ℕ => (L:ℝ) * (Real.log X / X)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (L:ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with X hx hX
  rw [← mul_div_assoc, div_lt_one (by positivity : (0:ℝ) < X)] at hx
  exact hx

lemma radius_half (X L W : ℕ) (hx : 0 < X) (hl : 0 < L)
    (hw : (W:ℝ) ≤ (↑(L+1:ℕ):ℝ)*Real.log X) :
    ((W/2:ℕ):ℝ) ≤ (L:ℝ)*Real.log (2*X:ℕ) := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hl' : ((L+1:ℕ):ℝ) ≤ 2*(L:ℝ) := by
    exact_mod_cast (show L+1 ≤ 2*L by omega)
  have hq : ((W/2:ℕ):ℝ)*2 ≤ W := by exact_mod_cast Nat.div_mul_le_self W 2
  have hp : (X:ℝ) ≤ ↑(2*X:ℕ) := by exact_mod_cast (show X ≤ 2*X by omega)
  have ht := mul_le_mul hl' (Real.log_le_log (by positivity) hp)
    (Real.log_nonneg hx') (by positivity)
  linarith only [ht,hw,hq]

lemma enlarge_constant (B : ℝ) (hB : 1 ≤ B) (r : ℕ) (hr : 0 < r) (X a : ℝ)
    (hX : 0 ≤ X) (ha : a ≤ (2*X)*B^r) :
    64^r*(X+3*a) ≤ X * (448*B)^r := by
  have hb := one_le_pow₀ (n := r) hB
  have h7 : (7:ℝ) ≤ 7^r := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7)
      (show 1 ≤ r from hr)
  calc
    _ ≤ 64^r*(X * (7*B^r)) := mul_le_mul_of_nonneg_left (by
      linarith only [ha, mul_le_mul_of_nonneg_left hb hX]) (by positivity)
    _ ≤ 64^r*(X * (7^r*B^r)) := by gcongr
    _ = _ := by rw [show (448:ℝ) = 64*7 by norm_num, mul_pow, mul_pow]; ring

lemma all_radii (h₂ : H2) :
  ∀ L : ℕ, 0 < L → ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℕ, 2 ≤ r → ∀ᶠ X : ℕ in atTop,
    ∀ W : ℕ, (W:ℝ) ≤ L * Real.log X →
      (∑ x ∈ range X, (((Icc (x-W) (x+W)).filter Nat.Prime).card.choose r : ℝ)) ≤
        X * B^r := by
  intro L hL
  change 1 ≤ L at hL
  induction L, hL using Nat.le_induction with
  | base =>
    obtain ⟨B,hB,h⟩ := h₂
    refine ⟨B,hB,?_⟩
    intro r hr
    filter_upwards [h r hr] with X hX
    intro W hw
    rw [Nat.cast_one, one_mul] at hw
    have he := Nat.le_floor hw
    refine le_trans ?_ hX
    refine sum_le_sum ?_
    intro n _
    apply Nat.cast_le.mpr
    exact Nat.choose_le_choose _ (card_le_card (filter_subset_filter _ (Icc_subset_Icc
      (Nat.sub_le_sub_left he n) (Nat.add_le_add_left he n))))
  | succ L hL ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨448*B,by linarith,?_⟩
    intro r hr
    have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
      tendsto_atTop_mono (fun X => by dsimp; omega) tendsto_id
    filter_upwards [ht.eventually (h r hr), log_small (L+1), eventually_gt_atTop 0]
      with X hX hg hx
    intro W hw
    have hw' : W < X := by exact_mod_cast (lt_of_le_of_lt hw hg)
    have hs := hX (W/2) (radius_half X L W hx hL hw)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hs
    exact (larger_moment X W r (by omega) (by omega)).trans
      (enlarge_constant B hB r (by omega) X _ (by positivity) hs)

lemma ordinary_bound (h₂ : H2) :
  ∀ K : ℕ, 1 < K → ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℕ, 2 ≤ r → ∀ᶠ N : ℕ in atTop,
    let P := (N+1).nth Nat.Prime
    let T := P / N + 1
    let W := (K+1)*T
    (∑ x ∈ range (P+T),
      (((Icc (x-W) (x+W)).filter Nat.Prime).card.choose r : ℝ)) ≤
      (N:ℝ) * T * B^r := by
  intro K _
  obtain ⟨B,hB,h⟩ := all_radii h₂ (10*(K+1)) (by omega)
  refine ⟨2*B, by linarith, ?_⟩
  intro r hr
  filter_upwards [eventually_gt_atTop 0, sample_tends.eventually (h r hr)] with N hN hs
  let P := (N+1).nth Nat.Prime
  let T := P/N+1
  let X := P+T
  obtain ⟨hx,_,ht⟩ := scale_ineq N hN
  have hw : (((K+1)*T:ℕ):ℝ) ≤ ((10*(K+1):ℕ):ℝ) * Real.log X := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (10:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  refine (hs _ hw).trans ?_
  have hu : (X:ℝ) ≤ 2*N*T := by exact_mod_cast hx
  have hh : (2:ℝ) ≤ 2^r := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ r by omega))
  change (X:ℝ) * B^r ≤ (N:ℝ)*T*(2*B)^r
  rw [mul_pow]
  have hp : 0 ≤ B := by linarith
  calc
    _ ≤ (2*(N:ℝ)*T)*B^r := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = N*(T:ℝ)*(2*B^r) := by ring
    _ ≤ _ := by gcongr

-- From ordinary sample positions to prime centers. Each cluster containing
-- the center fits in T different, slightly larger, ordinary windows.
lemma cover_neighbours (p x U T : ℕ) (hp : Nat.Prime p) (hx : p ≤ x) (hx' : x < p + T) :
    ((Icc 1 U).filter fun d => Nat.Prime (p - d)).card +
    ((Icc 1 U).filter fun d => Nat.Prime (p + d)).card + 1 ≤
      ((Icc (x-(U+T)) (x+(U+T))).filter Nat.Prime).card := by
  let S := (Icc (x-(U+T)) (x+(U+T))).filter Nat.Prime
  let A := S.filter (· < p)
  let B := S.filter (p < ·)
  have hl : ((Icc 1 U).filter fun d => Nat.Prime (p-d)).card ≤ A.card := by
    apply card_le_card_of_injOn (fun d => p-d)
    · intro d hd
      obtain ⟨hd,hdp⟩ := mem_filter.mp hd
      obtain ⟨ha,hb⟩ := mem_Icc.mp hd
      have hp' := hp.pos
      change p-d ∈ A
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), hdp⟩, by omega⟩
    · intro d hd e he h
      have hd' := (mem_filter.mp hd).2.pos
      have he' := (mem_filter.mp he).2.pos
      dsimp at h
      omega
  have hr : ((Icc 1 U).filter fun d => Nat.Prime (p+d)).card ≤ B.card := by
    apply card_le_card_of_injOn (fun d => p+d)
    · intro d hd
      obtain ⟨hd,hdp⟩ := mem_filter.mp hd
      obtain ⟨ha,hb⟩ := mem_Icc.mp hd
      change p+d ∈ B
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), hdp⟩, by omega⟩
    · intro d _ e _ h
      exact Nat.add_left_cancel h
  have hdis : Disjoint A B := disjoint_left.mpr fun n h₁ h₂ =>
    (lt_asymm (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
  have hnot : p ∉ A ∪ B := by simp [A,B]
  have hsub : insert p (A ∪ B) ⊆ S :=
    insert_subset (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hp⟩)
      (union_subset (filter_subset _ _) (filter_subset _ _))
  have hh := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis] at hh
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add hl hr) 1) hh

lemma charged_sum (p U : ℕ → ℕ) (S : ℕ → Finset ℕ) (N T P r : ℕ)
    (hp : Function.Injective p) (ht : ∀ i < N, p i ≤ P)
    (hc : ∀ i x, x ∈ Ico (p i) (p i + T) → p i ∈ S x ∧ U i < (S x).card) :
    T * (∑ i ∈ range N, (U i).choose r) ≤
      (r+1) * (∑ x ∈ range (P+T), (S x).card.choose (r+1)) := by
  let W := fun i : ℕ => Ico (p i) (p i + T)
  have hi (i : ℕ) (hi : i ∈ range N) :
      T * (U i).choose r = ∑ x ∈ range (P+T), if x ∈ W i then (U i).choose r else 0 := by
    have hw : W i ⊆ range (P+T) := by
      intro x hx
      exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hx).2 (Nat.add_le_add_right
        (ht i (mem_range.mp hi)) T))
    rw [← sum_filter, show (range (P+T)).filter (· ∈ W i) = W i from
      by ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => hw h)]
    simp [W]
  rw [mul_sum, sum_congr rfl hi, sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro x _
  let A := (range N).filter fun i => x ∈ W i
  have hA : A.card ≤ (S x).card := by
    exact card_le_card_of_injOn p (fun i h => (hc i x (mem_filter.mp h).2).1) hp.injOn
  rw [← sum_filter]
  calc
    _ ≤ ∑ _ ∈ A, ((S x).card-1).choose r := sum_le_sum fun i h =>
      Nat.choose_le_choose _ (Nat.le_sub_one_of_lt (hc i x (mem_filter.mp h).2).2)
    _ ≤ (S x).card * ((S x).card-1).choose r := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hA
    _ = _ := by
      have h := Nat.choose_mul (n := (S x).card) (show 1 ≤ r+1 by omega)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
      exact h.symm.trans (Nat.mul_comm _ _)

lemma charge_primes (N K T r : ℕ) :
    let P := (N+1).nth Nat.Prime
    let W := (K+1)*T
    let U := fun i : ℕ =>
      ((Icc 1 (K*T)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card +
      ((Icc 1 (K*T)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
    (T:ℝ) * (∑ i ∈ range N, ((U i).choose r : ℝ)) ≤
      ((r:ℝ)+1) * (∑ x ∈ range (P+T),
        (((Icc (x-W) (x+W)).filter Nat.Prime).card.choose (r+1) : ℝ)) := by
  intro P W U
  let p := fun i : ℕ => (i+1).nth Nat.Prime
  let S := fun x : ℕ => (Icc (x-W) (x+W)).filter Nat.Prime
  have hmono := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hpi : Function.Injective p := fun i j h => Nat.succ.inj (hmono.injective h)
  have ht : ∀ i < N, p i ≤ P := fun i hi => hmono.monotone (Nat.succ_le_succ hi.le)
  have hc (i x : ℕ) (hx : x ∈ Ico (p i) (p i + T)) :
      p i ∈ S x ∧ U i < (S x).card := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    have hpp : Nat.Prime (p i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hw : W = K*T + T := Nat.succ_mul _ _
    unfold S
    rw [hw]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),hpp⟩, cover_neighbours _ x _ T hpp h₁ h₂⟩
  exact_mod_cast charged_sum p U S N T P r hpi ht hc

lemma prime_size (h₂ : H2) :
  ∀ K : ℕ, 1 < K → ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, ∀ᶠ N : ℕ in atTop,
    let T := (N+1).nth Nat.Prime / N + 1
    let U := fun i : ℕ =>
      ((Icc 1 (K*T)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card +
      ((Icc 1 (K*T)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
    (∑ i ∈ range N, ((U i).choose r : ℝ)) / N ≤ B^r := by
  intro K hK
  obtain ⟨B,hB,h⟩ := ordinary_bound h₂ K hK
  have hB₀ : 0 < B := lt_of_lt_of_le zero_lt_one hB
  refine ⟨2*B^2, by positivity, ?_⟩
  intro r
  by_cases hr : r = 0
  · subst r
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp [div_self (by positivity : (N:ℝ) ≠ 0)]
  have hp : (r:ℝ) + 1 ≤ 2^r := by
    exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  have he : ((r:ℝ)+1) * B^(r+1) ≤ (2*B^2)^r := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul hp (pow_le_pow_right₀ hB (by omega)) (by positivity) (by positivity)
  filter_upwards [h (r+1) (by omega), eventually_gt_atTop 0] with N hs hN
  let T := (N+1).nth Nat.Prime / N + 1
  have hT : (0:ℝ) < T := by unfold T; positivity
  refine (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr ?_
  apply le_of_mul_le_mul_left _ hT
  refine (charge_primes N K T r).trans ?_
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (r:ℝ)+1)).trans ?_
  change ((r:ℝ)+1) * (N * (T:ℝ) * B^(r+1)) ≤ _
  calc
    _ = T * ((((r:ℝ)+1)*B^(r+1))*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (by positivity)) hT.le

-- The divisor weight has bounded mean. For this the summable sequence
-- a d = d^(-3/2) will suffice.
lemma divisor_average (a : ℕ → ℝ) (ha : ∀ d, 0 ≤ a d) (hs : Summable a) (n : ℕ) :
    (∑ x ∈ Ioc 0 n, ∑ d ∈ x.divisors, (d:ℝ) * a d) ≤ (n:ℝ) * ∑' d, a d := by
  have he (x : ℕ) (hx : x ∈ Ioc 0 n) : x.divisors =
      (range (n+1)).filter fun d => d ∣ x := by
    obtain ⟨hx₀,hxn⟩ := mem_Ioc.mp hx
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_range]
    exact ⟨fun hd => ⟨by have := Nat.le_of_dvd hx₀ hd.1; omega, hd.1⟩,
      fun hd => ⟨hd.2,hx₀.ne'⟩⟩
  have ht (d : ℕ) : ((Ioc 0 n).filter (fun x => d ∣ x)).card = n/d := by
    rw [← Nat.card_multiples' n d]
    congr 1
    ext x
    simp only [mem_filter, mem_Ioc, mem_range]
    omega
  calc
    _ = ∑ x ∈ Ioc 0 n, ∑ d ∈ range (n+1), if d ∣ x then (d:ℝ) * a d else 0 := by
      refine sum_congr rfl ?_
      intro x hx
      rw [he x hx, sum_filter]
    _ ≤ (n:ℝ) * ∑ d ∈ range (n+1), a d := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum ?_
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, ht d, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self n d) (ha d)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun d _ => ha d)) (by positivity)

lemma diagonal_weight (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (s t : ℕ) :
    (∑ d ∈ Ioc s t, ∑ e ∈ Ioc s t, (f d + f e + f (d+e))) ≤
    ((t-s : ℕ):ℝ) * (2 * (∑ d ∈ Ioc s t, f d) + ∑ v ∈ Ioc (2*s) (2*t), f v) := by
  have hi (d : ℕ) (hd : d ∈ Ioc s t) :
      (∑ e ∈ Ioc s t, f (d+e)) ≤ ∑ v ∈ Ioc (2*s) (2*t), f v := by
    have hsub : (Ioc s t).image (d+·) ⊆ Ioc (2*s) (2*t) := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      rw [mem_Ioc] at hd he ⊢
      omega
    rw [← sum_image (show Set.InjOn (d+·) ↑(Ioc s t) from
      fun _ _ _ _ h => Nat.add_left_cancel h)]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)
  simp only [sum_add_distrib]
  refine le_trans (add_le_add_right (sum_le_sum hi) _) ?_
  simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, ← mul_sum]
  exact le_of_eq (by ring)

lemma block_difference (f : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    (∑ x ∈ Ioc s t, f x) = (∑ x ∈ Ioc 0 t, f x) - ∑ x ∈ Ioc 0 s, f x := by
  have h : Ioc 0 t = Ioc 0 s ∪ Ioc s t := by
    ext x
    simp only [mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Ioc 0 s) (Ioc s t) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt_of_ge (mem_Ioc.mp hx).2) (mem_Ioc.mp hy).1
  rw [h, sum_union hd, add_sub_cancel_left]

lemma strip_weight (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (A : ℝ)
    (hav : ∀ n : ℕ, (∑ v ∈ Ioc 0 n, f v) ≤ n * A)
    (K m T : ℕ) (hK : 1 < K) (hm : 0 < m) (hT : m ≤ T) :
    let t := fun j : ℕ => j*T/m
    (∑ j ∈ Ico m (K*m), ∑ d ∈ Ioc (t j) (t (j+1)),
      ∑ e ∈ Ioc (t j) (t (j+1)), (f d + f e + f (d+e))) ≤
      (2 * (T:ℝ) / m) * (4*K*T*A) := by
  intro t
  have ht : Monotone t := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  have hm' : m ≤ K*m := Nat.le_mul_of_pos_left _ (by omega)
  have hu : t (K*m) = K*T := by
    dsimp only [t]
    rw [mul_right_comm, Nat.mul_div_cancel _ hm]
  have hw (j : ℕ) : ((t (j+1)-t j : ℕ):ℝ) ≤ 2*(T:ℝ)/m := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr
    suffices (t (j+1)-t j)*m ≤ 2*T by exact_mod_cast this
    rw [Nat.sub_mul]
    unfold t
    have h₁ := Nat.div_mul_le_self ((j+1)*T) m
    rw [Nat.succ_mul] at h₁ ⊢
    have h₂ : j*T < j*T/m*m + m := Nat.lt_div_mul_add hm
    omega
  let F := fun u : ℕ => 2 * (∑ d ∈ Ioc 0 u, f d) + ∑ v ∈ Ioc 0 (2*u), f v
  calc
    _ ≤ ∑ j ∈ Ico m (K*m), (2*(T:ℝ)/m) * (F (t (j+1)) - F (t j)) := by
      refine sum_le_sum ?_
      intro j _
      refine (diagonal_weight f hf _ _).trans ?_
      have hs := ht (Nat.le_succ j)
      apply le_trans (mul_le_mul_of_nonneg_right (hw j) (by
        exact add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hf _))
          (sum_nonneg fun _ _ => hf _)))
      unfold F
      rw [block_difference f hs, block_difference f (Nat.mul_le_mul_left 2 hs)]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, sum_Ico_sub (fun j => F (t j)) hm', hu]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h0 : 0 ≤ F (t m) :=
        add_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hf _))
          (sum_nonneg fun _ _ => hf _)
      apply le_trans (sub_le_self _ h0)
      unfold F
      have h₁ := hav (K*T)
      have h₂ := hav (2*(K*T))
      push_cast at h₁ h₂
      linarith only [h₁,h₂]

lemma count_both (D : Finset ℕ) (p : ℕ) :
    ((D.filter fun d => Nat.Prime (p-d)).card : ℝ) *
      ((D.filter fun e => Nat.Prime (p+e)).card : ℝ) =
      ∑ d ∈ D, ∑ e ∈ D, if Nat.Prime (p-d) ∧ Nat.Prime (p+e) then (1:ℝ) else 0 := by
  rw [← sum_boole, ← sum_boole, sum_mul]
  refine sum_congr rfl ?_
  intro d _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro e _
  by_cases h : Nat.Prime (p-d) <;> simp [h]

lemma cell_from_triples (N U s t : ℕ) (htu : t ≤ U) (f : ℕ → ℝ) (C : ℝ)
    (hb : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ U → e ≤ U →
      (∑ i ∈ range N, if Nat.Prime ((i+1).nth Nat.Prime-d) ∧
        Nat.Prime ((i+1).nth Nat.Prime+e) then (1:ℝ) else 0) ≤ C * (f d + f e + f (d+e))) :
    |(∑ i ∈ range N, if s < min (primeGap i) (primeGap (i+1)) ∧
      max (primeGap i) (primeGap (i+1)) ≤ t then
      (if primeGap (i+1) ≤ primeGap i then (1:ℝ) else -1) else 0) / N| ≤
      (C * ∑ d ∈ Ioc s t, ∑ e ∈ Ioc s t, (f d + f e + f (d+e))) / N := by
  rw [abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine (sum_le_sum (s := range N) (fun i _ => cell_control i s t)).trans ?_
  simp only [count_both]
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro d hd
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro e he
  rw [mem_Ioc] at hd he
  exact hb d e (by omega) (by omega) (by omega) (by omega)

lemma diagonal_bound (N K m T : ℕ) (hN : 0 < N) (hK : 1 < K)
    (hm : 0 < m) (ht : m ≤ T) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (A C : ℝ) (hc : 0 ≤ C)
    (hav : ∀ n : ℕ, (∑ v ∈ Ioc 0 n, f v) ≤ n * A)
    (hb : ∀ d e : ℕ, 0 < d → 0 < e → d ≤ K*T → e ≤ K*T →
      (∑ i ∈ range N, if Nat.Prime ((i+1).nth Nat.Prime-d) ∧
        Nat.Prime ((i+1).nth Nat.Prime+e) then (1:ℝ) else 0) ≤
        (C*N/(T:ℝ)^2) * (f d + f e + f (d+e))) :
    let t := fun j : ℕ => j*T/m
    (∑ j ∈ Ico m (K*m),
      |(∑ i ∈ range N, if t j < min (primeGap i) (primeGap (i+1)) ∧
        max (primeGap i) (primeGap (i+1)) ≤ t (j+1) then
        (if primeGap (i+1) ≤ primeGap i then (1:ℝ) else -1) else 0) / N|) ≤
      8*C*K*A/m := by
  intro t
  have htop (j : ℕ) (hj : j ∈ Ico m (K*m)) : t (j+1) ≤ K*T := by
    have hh := Nat.div_le_div_right (c := m) (Nat.mul_le_mul_right T
      (show j+1 ≤ K*m from (mem_Ico.mp hj).2))
    rw [mul_right_comm K m T, Nat.mul_div_cancel _ hm] at hh
    exact hh
  have ht₀ : 0 < T := lt_of_lt_of_le hm ht
  refine (sum_le_sum (s := Ico m (K*m)) (fun j hj =>
    cell_from_triples N _ (t j) (t (j+1)) (htop j hj) f _ hb)).trans ?_
  rw [← sum_div, ← mul_sum]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strip_weight f hf A hav K m T hK hm ht) (by positivity))
    (by positivity : (0:ℝ) ≤ N)).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma prime_sample_le (N X d e : ℕ) (hx : (N+1).nth Nat.Prime < X) :
    (∑ i ∈ range N, if Nat.Prime ((i+1).nth Nat.Prime-d) ∧
        Nat.Prime ((i+1).nth Nat.Prime+e) then (1:ℝ) else 0) ≤
    ∑ p ∈ range X, if Nat.Prime p ∧ Nat.Prime (p-d) ∧ Nat.Prime (p+e)
        then (1:ℝ) else 0 := by
  let p := fun i : ℕ => (i+1).nth Nat.Prime
  have hm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hpi : Function.Injective p := fun i j h => Nat.succ.inj (hm.injective h)
  have hi : (range N).image p ⊆ range X := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (lt_trans (hm (Nat.succ_lt_succ (mem_range.mp hi))) hx)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi (by
    intro a _ _
    split <;> norm_num))
  rw [sum_image hpi.injOn]
  refine sum_le_sum ?_
  intro i _
  have hp : Nat.Prime (p i) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  simp only [hp, true_and]
  exact le_rfl

lemma renormalize (N T X C : ℝ) (hN : 0 < N) (hT : 0 < T) (hC : 0 < C)
    (hx : X ≤ 2*N*T) (ht : T ≤ 10 * Real.log X) :
    C*X/(Real.log X)^3 ≤ 2000*C*N/T^2 := by
  have hl : 0 < Real.log X := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C*(2*N*T)*T^2 := by gcongr
    _ = 2*C*N*T^3 := by ring
    _ ≤ 2*C*N*(10*Real.log X)^3 := by gcongr
    _ = _ := by ring

-- Expanding an Euler product and keeping only squarefree divisors.
lemma squarefree_weight (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (1 + (p:ℝ)*(p:ℝ)^(-3/2:ℝ))) ≤
      ∑ v ∈ n.divisors, (v:ℝ)*(v:ℝ)^(-3/2:ℝ) := by
  let g := fun s : Finset ℕ => ∏ p ∈ s, p
  have hin (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) :
      (g s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  have hsub : n.primeFactors.powerset.image g ⊆ n.divisors := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    exact Nat.mem_divisors.mpr ⟨dvd_trans
      (prod_dvd_prod_of_subset s n.primeFactors (fun p => p) (mem_powerset.mp hs))
      (Nat.prod_primeFactors_dvd n), hn.ne'⟩
  have hgi : Set.InjOn g ↑n.primeFactors.powerset := by
    intro s hs t ht h
    rw [← hin s hs, h, hin t ht]
  rw [prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (by intro i _ _; positivity))
  rw [sum_image hgi]
  apply le_of_eq
  refine sum_congr rfl ?_
  intro s _
  unfold g
  rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p),
    Nat.cast_prod]

lemma tail_factor (y : ℝ) (hy : 3969 ≤ y) :
    (1+3/y)^3 ≤ 1 + y*y^(-3/2:ℝ) := by
  have h₀ : 0 < y := by linarith
  have hs := Real.sqrt_pos_of_pos h₀
  have h₁ : 63 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) h₀.le).mpr (by linarith)
  have h₂ : 63/y ≤ (Real.sqrt y)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ h₀ hs, one_mul]
    nlinarith only [Real.sq_sqrt h₀.le, mul_le_mul_of_nonneg_right h₁ hs.le]
  have h₃ : y*y^(-3/2:ℝ) = (Real.sqrt y)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h₀.le, show -(1/2:ℝ)=1+(-3/2:ℝ) by norm_num,
      Real.rpow_add h₀, Real.rpow_one]
  rw [h₃]
  refine le_trans ?_ (add_le_add_right h₂ 1)
  have hu : 0 ≤ 1/y := by positivity
  have hv : 1/y ≤ 1 := (div_le_one h₀).mpr (by linarith)
  have hw := mul_le_mul_of_nonneg_left hv hu
  have ht := mul_le_mul_of_nonneg_left hw hu
  rw [show 3/y = 3*(1/y) by ring, show 63/y = 63*(1/y) by ring]
  linarith only [hw,ht]

lemma cube_weight :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n →
      (∏ p ∈ n.primeFactors, (1 + 3/(p:ℝ)))^3 ≤
        A * ∑ v ∈ n.divisors, (v:ℝ)*(v:ℝ)^(-3/2:ℝ) := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 3969 ≤ k := ⟨3969,le_rfl⟩
  let b := fun p : ℕ => (1 + 3/(p:ℝ))^3
  let c := fun p : ℕ => 1 + (p:ℝ)*(p:ℝ)^(-3/2:ℝ)
  have hb (p : ℕ) : 1 ≤ b p := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hc (p : ℕ) : 1 ≤ c p := le_add_of_nonneg_right (by positivity)
  have hA : 0 < ∏ p ∈ range k, b p :=
    lt_of_lt_of_le zero_lt_one (one_le_prod (fun p _ => hb p))
  refine ⟨_,hA,?_⟩
  intro n hn
  rw [← prod_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squarefree_weight n hn) hA.le)
  let s := n.primeFactors
  have hsub : s.filter (· < k) ⊆ range k := by
    intro p hp
    exact mem_range.mpr (mem_filter.mp hp).2
  calc
    _ ≤ ∏ p ∈ s, ((if p < k then b p else 1) * c p) := by
      refine prod_le_prod (fun p _ => zero_le_one.trans (hb p)) ?_
      intro p _
      by_cases h : p < k
      · rw [if_pos h]
        exact le_mul_of_one_le_right (zero_le_one.trans (hb p)) (hc p)
      · rw [if_neg h, one_mul]
        exact tail_factor p (by exact_mod_cast hk.trans (le_of_not_gt h))
    _ = (∏ p ∈ s.filter (· < k), b p) * ∏ p ∈ s, c p := by
      rw [prod_mul_distrib, prod_filter]
    _ ≤ _ := mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => zero_le_one.trans (hb p)) (fun p _ _ => hb p))
        (zero_le_one.trans (one_le_prod fun p _ => hc p))

lemma union_majorant (s t : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ v, 1 ≤ g v) :
    (∏ v ∈ s ∪ t, g v) ≤ (∏ v ∈ s, g v) * (∏ v ∈ t, g v) := by
  rw [← prod_union_inter]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_prod fun v _ => hg v))
    (one_le_prod fun v _ => hg v)

lemma three_cubes (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u*v*w ≤ u^3 + v^3 + w^3 := by
  let x := max (max u v) w
  have hs : u*v*w ≤ x*x*x := by
    have hu' : u ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
    have hv' : v ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
    have hw' : w ≤ x := le_max_right _ _
    gcongr
  rw [show x*x*x=x^3 by ring] at hs
  apply hs.trans
  unfold x
  rw [max_def, max_def]
  split_ifs <;> linarith [pow_nonneg hu 3,pow_nonneg hv 3,pow_nonneg hw 3]

lemma separate_factors :
    ∃ A : ℝ, 0 < A ∧ ∀ d e : ℕ, 0 < d → 0 < e →
      let f := fun n : ℕ => ∑ v ∈ n.divisors, (v:ℝ) * (v:ℝ)^(-3/2:ℝ)
      (∏ q ∈ (d*e*(d+e)).primeFactors, (1 + 3/(q:ℝ))) ≤
        A * (f d + f e + f (d+e)) := by
  obtain ⟨A,hA,h⟩ := cube_weight
  refine ⟨A,hA,?_⟩
  intro d e hd he f
  let g := fun p : ℕ => 1 + 3/(p:ℝ)
  let G := fun n : ℕ => ∏ p ∈ n.primeFactors, g p
  have hg (p : ℕ) : 1 ≤ g p := le_add_of_nonneg_right (by positivity)
  have hG (n : ℕ) : 0 ≤ G n := zero_le_one.trans (one_le_prod fun p _ => hg p)
  have sub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : G (a*b) ≤ G a * G b := by
    unfold G
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    exact union_majorant _ _ g hg
  calc
    _ ≤ G (d*e) * G (d+e) := sub _ _ (by positivity) (by positivity)
    _ ≤ G d * G e * G (d+e) := mul_le_mul_of_nonneg_right (sub d e hd he) (hG _)
    _ ≤ G d ^ 3 + G e ^ 3 + G (d+e) ^ 3 := three_cubes _ _ _ (hG d) (hG e) (hG _)
    _ ≤ A*f d + A*f e + A*f (d+e) :=
      add_le_add (add_le_add (h d hd) (h e he)) (h (d+e) (by positivity))
    _ = _ := by ring

lemma weighted_triples (h₃ : H3) :
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ d e : ℕ,
    0 < d → 0 < e → d ≤ X → e ≤ X →
    let f := fun n : ℕ => ∑ v ∈ n.divisors, (v:ℝ) * (v:ℝ)^(-3/2:ℝ)
    (∑ p ∈ range X, if Nat.Prime p ∧ Nat.Prime (p-d) ∧ Nat.Prime (p+e)
      then (1:ℝ) else 0) ≤
      (C * X / (Real.log X)^3) * (f d + f e + f (d+e)) := by
  obtain ⟨C,hC,h⟩ := h₃
  obtain ⟨A,hA,ha⟩ := separate_factors
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X hX hx
  intro d e hd he hu hv f
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  refine (hX d e hd he hu hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (ha d e hd he)
    (by positivity : 0 ≤ C * X / (Real.log X)^3)).trans ?_
  dsimp only [f]
  exact le_of_eq (by ring)

lemma small_diagonal (h₃ : H3) (K : ℕ) (hK : 1 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 0 < m → ∀ᶠ N : ℕ in atTop,
      let T := (N+1).nth Nat.Prime/N+1
      let t := fun j : ℕ => j*T/m
      (∑ j ∈ Ico m (K*m),
        |(∑ i ∈ range N, if t j < min (primeGap i) (primeGap (i+1)) ∧
          max (primeGap i) (primeGap (i+1)) ≤ t (j+1) then
          (if primeGap (i+1) ≤ primeGap i then (1:ℝ) else -1) else 0) / N|) ≤ D/m := by
  obtain ⟨C,hC,h⟩ := weighted_triples h₃
  let a := fun v : ℕ => (v:ℝ)^(-3/2:ℝ)
  have ha (v : ℕ) : 0 ≤ a v := by unfold a; positivity
  have hs : Summable a := Real.summable_nat_rpow.mpr (by norm_num)
  let A := 1 + ∑' v, a v
  have hA : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg ha)
  let f := fun n : ℕ => ∑ v ∈ n.divisors, (v:ℝ)*a v
  have hf (n : ℕ) : 0 ≤ f n := sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (ha v)
  have hav (n : ℕ) : (∑ v ∈ Ioc 0 n, f v) ≤ (n:ℝ)*A :=
    (divisor_average a ha hs n).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg n))
  have hK' : 0 < K := by omega
  refine ⟨8*(2000*C)*K*A, by positivity, ?_⟩
  intro m hm
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2*K), scale_large m,
    sample_tends.eventually h] with N hN hn hT hX
  let P := (N+1).nth Nat.Prime
  let T := P/N+1
  let X := P+T
  obtain ⟨hx,hu,ht⟩ := scale_ineq N hN
  have hx' : (X:ℝ) ≤ 2*N*T := by exact_mod_cast hx
  have ht₀ : 0 < T := lt_of_lt_of_le hm hT
  have hP : P < X := Nat.lt_add_of_pos_right ht₀
  refine diagonal_bound N K m T hN hK hm hT f hf A (2000*C) (by positivity) hav ?_
  intro d e hd he hu₁ hu₂
  refine (prime_sample_le _ X d e hP).trans ((hX d e hd he
    (hu₁.trans (hu K hn)) (hu₂.trans (hu K hn))).trans ?_)
  exact mul_le_mul_of_nonneg_right
    (renormalize N T X C (by positivity) (by positivity) hC hx' ht)
    (add_nonneg (add_nonneg (hf d) (hf e)) (hf (d+e)))

-- For the kth prime on each side, equality of the two tests is exact
-- after translating the center by k places.
lemma rank_shift (u k x : ℕ) :
    k ≤ ((Icc 1 x).filter fun d => Nat.Prime (u.nth Nat.Prime + d)).card ↔
    k ≤ ((Icc 1 x).filter fun d => Nat.Prime ((u+k).nth Nat.Prime - d)).card := by
  let p := Nat.nth Nat.Prime
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp (v : ℕ) : Nat.Prime (p v) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  let R := (Icc 1 x).filter fun d => Nat.Prime (p u + d)
  let L := (Icc 1 x).filter fun d => Nat.Prime (p (u+k) - d)
  change k ≤ R.card ↔ k ≤ L.card
  by_cases h : p (u+k) ≤ p u + x
  · have hr : k ≤ R.card := by
      suffices (Ioc u (u+k)).card ≤ R.card by simpa using this
      apply card_le_card_of_injOn (fun j => p j - p u)
      · intro j hj
        obtain ⟨ha,hb⟩ := mem_Ioc.mp hj
        have h₁ := hm ha
        have h₂ := hm.monotone hb
        change p j - p u ∈ R
        refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
        rw [Nat.add_sub_of_le h₁.le]
        exact hp _
      · intro j hj l hl he
        have h₁ := hm (mem_Ioc.mp hj).1
        have h₂ := hm (mem_Ioc.mp hl).1
        apply hm.injective
        dsimp only at he
        omega
    have hl : k ≤ L.card := by
      suffices (Ico u (u+k)).card ≤ L.card by simpa using this
      apply card_le_card_of_injOn (fun j => p (u+k) - p j)
      · intro j hj
        obtain ⟨ha,hb⟩ := mem_Ico.mp hj
        have h₁ := hm.monotone ha
        have h₂ := hm hb
        change p (u+k) - p j ∈ L
        refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
        rw [Nat.sub_sub_self h₂.le]
        exact hp _
      · intro j hj l hl he
        have h₁ := hm (mem_Ico.mp hj).2
        have h₂ := hm (mem_Ico.mp hl).2
        apply hm.injective
        dsimp only at he
        omega
    exact iff_of_true hr hl
  · have hsize : (Ioo u (u+k)).card < k := by
      have hk : k ≠ 0 := by rintro rfl; simp at h
      rw [Nat.card_Ioo]
      omega
    have hr : R.card < k := by
      apply lt_of_le_of_lt _ hsize
      apply card_le_card_of_injOn (fun d => Nat.count Nat.Prime (p u + d))
      · intro d hd
        obtain ⟨hd,hdp⟩ := mem_filter.mp hd
        obtain ⟨ha,hb⟩ := mem_Icc.mp hd
        have he : p (Nat.count Nat.Prime (p u + d)) = p u + d := Nat.nth_count hdp
        apply mem_Ioo.mpr
        constructor <;> apply hm.lt_iff_lt.mp <;> dsimp only <;> omega
      · intro d hd e he heq
        have hh := congrArg p heq
        unfold p at hh
        dsimp only at hh
        rw [Nat.nth_count (mem_filter.mp hd).2, Nat.nth_count (mem_filter.mp he).2] at hh
        exact Nat.add_left_cancel hh
    have hl : L.card < k := by
      apply lt_of_le_of_lt _ hsize
      apply card_le_card_of_injOn (fun d => Nat.count Nat.Prime (p (u+k) - d))
      · intro d hd
        obtain ⟨hd,hdp⟩ := mem_filter.mp hd
        obtain ⟨ha,hb⟩ := mem_Icc.mp hd
        have he : p (Nat.count Nat.Prime (p (u+k) - d)) = p (u+k) - d := Nat.nth_count hdp
        apply mem_Ioo.mpr
        constructor <;> apply hm.lt_iff_lt.mp <;> dsimp only <;> omega
      · intro d hd e he heq
        have hh := congrArg (Nat.nth Nat.Prime) heq
        dsimp only at hh
        have hd' := (mem_filter.mp hd).2
        have he' := (mem_filter.mp he).2
        rw [Nat.nth_count hd', Nat.nth_count he'] at hh
        have h₁ := hd'.pos
        have h₂ := he'.pos
        omega
    exact iff_of_false (not_le.mpr hr) (not_le.mpr hl)

lemma shifted_prefix (L R : ℕ → ℕ) (N k : ℕ)
    (hs : ∀ i, k ≤ R i ↔ k ≤ L (k+i)) :
    |(∑ i ∈ range N, if k ≤ L i then (1:ℝ) else 0) -
      (∑ i ∈ range N, if k ≤ R i then (1:ℝ) else 0)| ≤ k := by
  let f := fun i => if k ≤ L i then (1:ℝ) else 0
  have hc (j : ℕ) : 0 ≤ (∑ i ∈ range k, f (j+i)) ∧
      (∑ i ∈ range k, f (j+i)) ≤ k := by
    constructor
    · exact sum_nonneg fun i _ => by unfold f; split <;> norm_num
    · calc
        _ ≤ ∑ _ ∈ range k, (1:ℝ) := sum_le_sum fun i _ => by unfold f; split <;> norm_num
        _ = _ := by simp
  have he := sum_range_add f k N
  rw [Nat.add_comm k N, sum_range_add] at he
  simp only [hs]
  change |(∑ i ∈ range N, f i) - (∑ i ∈ range N, f (k+i))| ≤ _
  have hg := hc 0
  simp only [zero_add] at hg
  exact abs_sub_le_iff.mpr ⟨by linarith [hc N], by linarith [hc N]⟩

lemma choose_layers (x n r : ℕ) (hn : n ≤ x) :
    (n.choose (r+1) : ℝ) = ∑ k ∈ range x,
      ((if k+1 ≤ n then (1:ℝ) else 0) * (k.choose r : ℝ)) := by
  have he : (range x).filter (fun k => k+1 ≤ n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, he]
  clear hn he
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ _)]
  | succ n ih =>
    rw [sum_range_succ, Nat.choose_succ_succ, Nat.cast_add, ih, add_comm]

lemma choose_boundary (L R : ℕ → ℕ) (N x r : ℕ)
    (hL : ∀ i, L i ≤ x) (hR : ∀ i, R i ≤ x)
    (hs : ∀ k i, k ≤ R i ↔ k ≤ L (k+i)) :
    |(∑ i ∈ range N, ((L i).choose r : ℝ)) -
      (∑ i ∈ range N, ((R i).choose r : ℝ))| ≤ (x:ℝ)^(r+1) := by
  cases r with
  | zero => simp
  | succ r =>
    have he (Z : ℕ → ℕ) (hz : ∀ i, Z i ≤ x) :
        (∑ i ∈ range N, ((Z i).choose (r+1) : ℝ)) =
          ∑ k ∈ range x, ((∑ i ∈ range N, if k+1 ≤ Z i then (1:ℝ) else 0) *
            (k.choose r : ℝ)) := by
      simp only [sum_mul]
      rw [sum_comm (s := range x)]
      exact sum_congr rfl fun i _ => choose_layers x (Z i) r (hz i)
    rw [he L hL, he R hR, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ range x, ((x:ℝ) * (k.choose r : ℝ)) := by
        refine sum_le_sum ?_
        intro k hk
        rw [← sub_mul, abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right
          ((shifted_prefix L R N (k+1) (hs _)).trans
            (by exact_mod_cast (show k+1 ≤ x from mem_range.mp hk))) (by positivity)
      _ = (x:ℝ) * (x.choose (r+1) : ℝ) := by
        rw [choose_layers x x r le_rfl, mul_sum]
        refine sum_congr rfl ?_
        intro k hk
        rw [if_pos (show k+1 ≤ x from mem_range.mp hk), one_mul]
      _ ≤ _ := by
        rw [pow_succ, mul_comm (x:ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow x (r+1))
          (by positivity)

lemma width_error (m j r : ℕ) :
    Tendsto (fun N : ℕ =>
      let T := (N+1).nth Nat.Prime/N+1
      (((j*T/m:ℕ):ℝ)^r / N)) atTop (𝓝 0) := by
  let X := fun N : ℕ => (N+1).nth Nat.Prime + ((N+1).nth Nat.Prime/N+1)
  have hx : Tendsto (fun N => (X N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sample_tends
  have ht : Tendsto (fun N =>
      (2*(j:ℝ)^r*10^(r+1)) * ((Real.log (X N))^(r+1) / X N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (r+1) one_ne_zero).comp hx).const_mul
        (2*(j:ℝ)^r*10^(r+1))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [eventually_gt_atTop 0,hx.eventually (eventually_gt_atTop 0)] with N hn hX
  let T := (N+1).nth Nat.Prime/N+1
  have hw : (((j*T/m:ℕ):ℝ)) ≤ (j:ℝ)*T := by exact_mod_cast Nat.div_le_self (j*T) m
  obtain ⟨hs,_,hl⟩ := scale_ineq N hn
  have hu : (X N:ℝ) ≤ 2*N*T := by exact_mod_cast hs
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hX]
  calc
    _ ≤ ((j:ℝ)*T)^r * (2*N*T) := by gcongr
    _ = 2*(j:ℝ)^r * T^(r+1) * N := by ring
    _ ≤ 2*(j:ℝ)^r * (10*Real.log (X N))^(r+1) * N := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity))
        (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma one_sided (m j r : ℕ) :
    Tendsto (fun N : ℕ =>
      let T := (N+1).nth Nat.Prime/N+1
      let x := j*T/m
      let L := fun i : ℕ =>
        ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card
      let R := fun i : ℕ =>
        ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
      ((∑ i ∈ range N, ((L i).choose r : ℝ)) -
        ∑ i ∈ range N, ((R i).choose r : ℝ)) / N) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (width_error m j (r+1))
  refine Eventually.of_forall ?_
  intro N
  let x := j*((N+1).nth Nat.Prime/N+1)/m
  let L := fun i : ℕ =>
    ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card
  let R := fun i : ℕ =>
    ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
  have hw (p : ℕ → Prop) [DecidablePred p] :
      ((Icc 1 x).filter p).card ≤ x := by
    exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hs (k i : ℕ) : k ≤ R i ↔ k ≤ L (k+i) := by
    have h := rank_shift (i+1) k x
    rw [show i+1+k=k+i+1 by omega] at h
    exact h
  dsimp only
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (choose_boundary L R N x r (fun _ => hw _) (fun _ => hw _) hs) (by positivity)

-- Anchor an ordinary interval at n. If n+x is prime, the centered
-- count is obtained from the unmarked interval by omitting one prime.
lemma marked_count (n x y : ℕ) (hp : Nat.Prime (n+x)) :
    ((Icc 1 x).filter fun d => Nat.Prime (n+x-d)).card +
    ((Icc 1 y).filter fun d => Nat.Prime (n+x+d)).card =
    ((Icc n (n+x+y)).filter Nat.Prime).card - 1 := by
  let L := (Icc 1 x).filter fun d => Nat.Prime (n+x-d)
  let R := (Icc 1 y).filter fun d => Nat.Prime (n+x+d)
  let A := L.image (fun d => n+x-d)
  let B := R.image (fun d => n+x+d)
  have ha (z : ℕ) : z ∈ A ↔ Nat.Prime z ∧ n ≤ z ∧ z < n+x := by
    constructor
    · intro hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      obtain ⟨hd,hp'⟩ := mem_filter.mp hd
      rw [mem_Icc] at hd
      exact ⟨hp', by omega⟩
    · rintro ⟨hz,hs,ht⟩
      have he := Nat.sub_sub_self ht.le
      refine mem_image.mpr ⟨n+x-z, mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩, he⟩
      rwa [he]
  have hb (z : ℕ) : z ∈ B ↔ Nat.Prime z ∧ n+x < z ∧ z ≤ n+x+y := by
    constructor
    · intro hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
      obtain ⟨hd,hp'⟩ := mem_filter.mp hd
      rw [mem_Icc] at hd
      exact ⟨hp', by omega⟩
    · rintro ⟨hz,hs,ht⟩
      have he := Nat.add_sub_of_le hs.le
      refine mem_image.mpr ⟨z-(n+x), mem_filter.mpr ⟨mem_Icc.mpr (by omega), ?_⟩, he⟩
      rwa [he]
  have hL : A.card = L.card := by
    apply card_image_of_injOn
    intro d hd e he h
    have hd' := (mem_Icc.mp (mem_filter.mp hd).1).2
    have he' := (mem_Icc.mp (mem_filter.mp he).1).2
    dsimp only at h
    omega
  have hR : B.card = R.card := card_image_of_injOn fun _ _ _ _ h => Nat.add_left_cancel h
  have hd : Disjoint A B := by
    exact disjoint_left.mpr (fun z hz hz' => lt_asymm ((ha z).mp hz).2.2 ((hb z).mp hz').2.1)
  have hn : n+x ∉ A ∪ B := by simp [ha,hb]
  have he : (Icc n (n+x+y)).filter Nat.Prime = insert (n+x) (A ∪ B) := by
    ext z
    rw [mem_filter, mem_Icc, mem_insert, mem_union, ha, hb]
    by_cases h : z = n+x
    · subst z
      simp [hp]
    · grind
  rw [he, card_insert_of_notMem hn, card_union_of_disjoint hd, hL, hR, Nat.add_sub_cancel]

lemma prefix_prime (N : ℕ) (g : ℕ → ℝ) :
    (∑ p ∈ range ((N+1).nth Nat.Prime), if Nat.Prime p then g p else 0) =
      (∑ i ∈ range N, g ((i+1).nth Nat.Prime)) + g ((0:ℕ).nth Nat.Prime) := by
  have hm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have he : (range ((N+1).nth Nat.Prime)).filter Nat.Prime =
      (range (N+1)).image (Nat.nth Nat.Prime) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hn,hp⟩ := mem_filter.mp hp
      refine mem_image.mpr ⟨Nat.count Nat.Prime p, mem_range.mpr ?_, Nat.nth_count hp⟩
      apply hm.lt_iff_lt.mp
      rw [Nat.nth_count hp]
      exact mem_range.mp hn
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (hm (mem_range.mp hi)),
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
  rw [← sum_filter, he, sum_image hm.injective.injOn, sum_range_succ']

lemma prefix_move (P x : ℕ) (B : ℝ) (g : ℕ → ℝ) (h : ∀ i, 0 ≤ g i ∧ g i ≤ B) :
    |(∑ i ∈ range P, g i) - (∑ i ∈ range P, g (i+x))| ≤ x*B := by
  have hb (j : ℕ) : 0 ≤ (∑ i ∈ range x, g (j+i)) ∧
      (∑ i ∈ range x, g (j+i)) ≤ x*B :=
    ⟨sum_nonneg fun i _ => (h _).1, (sum_le_sum (s := range x)
      (fun i _ => (h (j+i)).2)).trans (by simp)⟩
  have hh := sum_range_add g P x
  rw [Nat.add_comm P x, sum_range_add] at hh
  have hzero := hb 0
  simp only [zero_add] at hzero
  simp_rw [Nat.add_comm _ x]
  exact abs_sub_le_iff.mpr ⟨by linarith [hb P],by linarith [hb P]⟩

lemma marked_error (N x y r : ℕ) :
    let P := (N+1).nth Nat.Prime
    let V := fun p : ℕ =>
      ((Icc 1 x).filter fun d => Nat.Prime (p-d)).card +
        ((Icc 1 y).filter fun d => Nat.Prime (p+d)).card
    let G := fun n : ℕ => (((Icc n (n+x+y)).filter Nat.Prime).card-1).choose r
    |(∑ i ∈ range N, ((V ((i+1).nth Nat.Prime)).choose r : ℝ)) -
      (∑ n ∈ range P, if Nat.Prime (n+x) then (G n : ℝ) else 0)| ≤
        (x+1:ℝ)*(x+y:ℝ)^r := by
  intro P V G
  let g := fun p : ℕ => ((V p).choose r : ℝ)
  let F := fun p : ℕ => if Nat.Prime p then g p else 0
  have hV (p : ℕ) : V p ≤ x+y := Nat.add_le_add
    ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))
    ((card_filter_le _ _).trans (by simp [Nat.card_Icc]))
  have hg (p : ℕ) : g p ≤ (x+y:ℝ)^r := by
    unfold g
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hV p) r)
  have hF (p : ℕ) : 0 ≤ F p ∧ F p ≤ (x+y:ℝ)^r := by
    unfold F
    split
    · exact ⟨Nat.cast_nonneg _, hg _⟩
    · exact ⟨le_rfl, by positivity⟩
  have he (n : ℕ) : (if Nat.Prime (n+x) then (G n:ℝ) else 0) = F (n+x) := by
    unfold F
    split
    next hp => simp only [g, V, G, marked_count n x y hp]
    next => rfl
  have h := prefix_move P x ((x+y:ℝ)^r) F hF
  have hi : (∑ p ∈ range P, F p) =
      (∑ i ∈ range N, g ((i+1).nth Nat.Prime)) + g ((0:ℕ).nth Nat.Prime) :=
    prefix_prime N g
  rw [hi] at h
  simp_rw [he]
  change |(∑ i ∈ range N, g ((i+1).nth Nat.Prime)) - _| ≤ _
  have hn : 0 ≤ g ((0:ℕ).nth Nat.Prime) := Nat.cast_nonneg _
  have hb := hg ((0:ℕ).nth Nat.Prime)
  rw [abs_le] at h ⊢
  constructor <;> linarith

lemma marked_limit (m a b r : ℕ) :
    Tendsto (fun N : ℕ =>
      let T := (N+1).nth Nat.Prime/N+1
      let x := a*T/m
      let y := b*T/m
      let P := (N+1).nth Nat.Prime
      let V := fun p : ℕ =>
        ((Icc 1 x).filter fun d => Nat.Prime (p-d)).card +
          ((Icc 1 y).filter fun d => Nat.Prime (p+d)).card
      let G := fun n : ℕ => (((Icc n (n+x+y)).filter Nat.Prime).card-1).choose r
      ((∑ i ∈ range N, ((V ((i+1).nth Nat.Prime)).choose r : ℝ)) -
        (∑ n ∈ range P, if Nat.Prime (n+x) then (G n : ℝ) else 0)) / N)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (width_error 1 (a+b+1) (r+1))
  refine Eventually.of_forall ?_
  intro N
  let T := (N+1).nth Nat.Prime/N+1
  let x := a*T/m
  let y := b*T/m
  let B := (a+b+1)*T
  have hT : 1 ≤ T := Nat.succ_pos _
  have hx : x ≤ a*T := Nat.div_le_self _ _
  have hy : y ≤ b*T := Nat.div_le_self _ _
  have hb : x+y+1 ≤ B := by
    unfold B
    rw [Nat.succ_mul, Nat.add_mul]
    omega
  have h₁ : (x:ℝ)+1 ≤ B := by exact_mod_cast ((Nat.succ_le_succ (Nat.le_add_right x y)).trans hb)
  have h₂ : (x:ℝ)+y ≤ B := by exact_mod_cast ((Nat.le_succ (x+y)).trans hb)
  dsimp only
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, Nat.div_one]
  refine div_le_div_of_nonneg_right ((marked_error N x y r).trans ?_) (by positivity)
  change ((x:ℝ)+1)*((x:ℝ)+y)^r ≤ (B:ℝ)^(r+1)
  rw [pow_succ']
  gcongr

lemma erase_both (n x y r : ℕ) :
    let S := (Icc n (n+x+y)).filter Nat.Prime
    let w := (if Nat.Prime (n+x) then (1:ℝ) else 0) -
      (if Nat.Prime (n+y) then (1:ℝ) else 0)
    w * ((((S.erase (n+x)).erase (n+y)).card).choose r : ℝ) =
      w * ((S.card-1).choose r : ℝ) := by
  intro S w
  have hx : n+x ∈ S ↔ Nat.Prime (n+x) :=
    (mem_filter).trans (and_iff_right (mem_Icc.mpr (by omega)))
  have hy : n+y ∈ S ↔ Nat.Prime (n+y) :=
    (mem_filter).trans (and_iff_right (mem_Icc.mpr (by omega)))
  by_cases a : Nat.Prime (n+x) <;> by_cases b : Nat.Prime (n+y)
  · simp [w,a,b]
  · have hn : n+y ∉ S.erase (n+x) := fun h => b (hy.mp (mem_of_mem_erase h))
    rw [erase_eq_of_notMem hn, card_erase_of_mem (hx.mpr a)]
  · rw [erase_eq_of_notMem (mt hx.mp a), card_erase_of_mem (hy.mpr b)]
  · simp [w,a,b]

lemma recover_marked (h : H1) :
  ∀ m : ℕ, 0 < m → ∀ a b : ℕ, m ≤ b → b ≤ a → ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      let P := (N+1).nth Nat.Prime
      let T := P/N+1
      let x := a*T/m
      let y := b*T/m
      let G := fun n : ℕ => (((Icc n (n+x+y)).filter Nat.Prime).card-1).choose r
      (∑ n ∈ range P, (((if Nat.Prime (n+x) then (1:ℝ) else 0) -
        (if Nat.Prime (n+y) then (1:ℝ) else 0)) * (G n : ℝ))) / N)
        atTop (𝓝 0) := by
  intro m hm a b hb ha r hr
  refine (h m hm a b hb ha r hr).congr' (Eventually.of_forall ?_)
  intro N
  dsimp only
  congr 1
  exact sum_congr rfl fun n _ => erase_both n _ _ r

lemma reflect_center (h₁ : H1) :
  ∀ m : ℕ, 0 < m → ∀ a b : ℕ, m ≤ b → b ≤ a → ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      let T := (N+1).nth Nat.Prime / N + 1
      let Y := fun i j k : ℕ =>
        ((Icc 1 (j*T/m)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card +
        ((Icc 1 (k*T/m)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
      (∑ i ∈ range N, (((Y i a b).choose r : ℝ) - ((Y i b a).choose r : ℝ))) / N)
        atTop (𝓝 0) := by
  intro m hm a b hb ha r hr
  have hh := ((recover_marked h₁ m hm a b hb ha r hr).add (marked_limit m a b r)).sub
    (marked_limit m b a r)
  rw [add_zero, sub_zero] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro N
  let x := a*((N+1).nth Nat.Prime/N+1)/m
  let y := b*((N+1).nth Nat.Prime/N+1)/m
  have he (n : ℕ) : n+y+x=n+x+y := Nat.add_right_comm _ _ _
  dsimp only [x,y] at he
  dsimp only
  simp only [he, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib]
  ring

lemma mixed_only (h₁ : H1) :
  ∀ m : ℕ, 0 < m → ∀ a b : ℕ, m ≤ b → b ≤ a → ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      let T := (N+1).nth Nat.Prime / N + 1
      let L := fun i j : ℕ =>
        ((Icc 1 (j*T/m)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card
      let R := fun i j : ℕ =>
        ((Icc 1 (j*T/m)).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
      let J := fun l v : ℕ => ((l+v).choose r : ℝ) - (l.choose r : ℝ) - (v.choose r : ℝ)
      (∑ i ∈ range N, (J (L i a) (R i b) - J (L i b) (R i a))) / N) atTop (𝓝 0) := by
  intro m hm a b hb ha r hr
  have hh := ((reflect_center h₁ m hm a b hb ha r hr).sub (one_sided m a r)).add (one_sided m b r)
  rw [sub_zero, zero_add] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro N
  dsimp only
  simp only [sum_sub_distrib]
  ring

lemma grid_reflection (h₁ : H1) (h₂ : H2) (m a b : ℕ)
    (hm : 0 < m) (hb : m ≤ b) (ha : b ≤ a) :
    Tendsto (fun N : ℕ =>
      let T := (N+1).nth Nat.Prime / N + 1
      let t := fun j : ℕ => j*T/m
      (∑ i ∈ range N,
        ((if primeGap i ≤ t a ∧ primeGap (i+1) ≤ t b then (1:ℝ) else 0) -
          (if primeGap (i+1) ≤ t a ∧ primeGap i ≤ t b then (1:ℝ) else 0))) / N)
      atTop (𝓝 0) := by
  let T := fun N : ℕ => (N+1).nth Nat.Prime / N + 1
  let t := fun N j : ℕ => j*T N/m
  let L := fun x i : ℕ =>
    ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime - d)).card
  let R := fun x i : ℕ =>
    ((Icc 1 x).filter fun d => Nat.Prime ((i+1).nth Nat.Prime + d)).card
  let K := a + 1
  obtain ⟨B,hB,hsize⟩ := prime_size h₂ K (by unfold K; omega)
  let U := fun N i => L (K*T N) i + R (K*T N) i
  have ht (N j : ℕ) (hj : j ≤ a) : t N j ≤ K*T N :=
    le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_right _ (by unfold K; omega))
  have hu (j k : ℕ) (hj : j ≤ a) (hk : k ≤ a) (N i : ℕ) :
      L (t N j) i + R (t N k) i ≤ U N i := by
    apply Nat.add_le_add
    · exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl (ht N j hj)))
    · exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl (ht N k hk)))
  have h := rectangle_balance (fun N => L (t N a)) (fun N => R (t N b))
    (fun N => L (t N b)) (fun N => R (t N a)) U
    (hu a b le_rfl ha) (hu b a ha le_rfl) B hB hsize (mixed_only h₁ m hm a b hb ha)
  simpa only [L, R, t, T, Nat.pos_iff_ne_zero, ne_eq, no_left, no_right,
    not_lt, and_comm] using h

theorem main : H1 → H2 → H3 → OMA.R_Erdos218_erdos_218_variants_ge_R2.H2 := by
  intro h₁ h₂ h₃ K hK
  obtain ⟨C,hC,hdiag⟩ := small_diagonal h₃ K hK
  let T := fun N : ℕ => (N+1).nth Nat.Prime / N + 1
  let t := fun m N j : ℕ => j*T N/m
  let H := fun m x y N : ℕ =>
    (∑ i ∈ range N, if t m N x < min (primeGap i) (primeGap (i+1)) ∧
      max (primeGap i) (primeGap (i+1)) ≤ t m N y then
      (if primeGap (i+1) ≤ primeGap i then (1:ℝ) else -1) else 0) / N
  let Q := fun m x y N : ℕ => (∑ i ∈ range N,
    ((if primeGap i ≤ t m N x ∧ primeGap (i+1) ≤ t m N y then (1:ℝ) else 0) -
      (if primeGap (i+1) ≤ t m N x ∧ primeGap i ≤ t m N y then (1:ℝ) else 0))) / N
  refine band_estimate K C hC _ H Q ?_ ?_ hK ?_
  · intro m hm N
    have hmn : m ≤ K*m := Nat.le_mul_of_pos_left _ (by omega)
    have ht : Monotone (t m N) := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
    have h₀ : t m N m = T N := Nat.mul_div_cancel_left _ hm
    have h₁' : t m N (K*m) = K*T N := by
      dsimp only [t]
      rw [mul_right_comm, Nat.mul_div_cancel _ hm]
    have hs := average_strip N m (K*m) hmn (t m N) ht
    have hs' : H m m (K*m) N =
        (∑ j ∈ Ico m (K*m), Q m (j+1) j N) - Q m (K*m) m N +
          ∑ j ∈ Ico m (K*m), H m j (j+1) N := hs
    rw [← hs']
    unfold H
    rw [h₀,h₁']
  · intro m hm a b hb ha _
    exact grid_reflection h₁ h₂ m a b hm hb ha
  · exact hdiag

end OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2
