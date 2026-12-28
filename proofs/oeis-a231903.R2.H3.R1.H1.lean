import OMAReductions.R_oeis_a231903_R2_H3_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A231903 and the divisor cutoff in R2.
-- Reuse the short-sum estimates of @PythonProgrammer77 in PR 388450.
-- Multiply a prime table by a prime-power table to bound the full
-- weighted count in the identity of @OreKouNeko.
-- Pack prime weights in radix 2^80. Reduction modulo B^d - 1
-- sums the weights for each residue. Two fields hold the count
-- and the binary logarithm weights, making all rounding explicit.

namespace OMA.LongDivisors
open Finset ArithmeticFunction
def climb (t : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a => climb t k (if 2^(a+2^k) ≤ t then a+2^k else a)
def W (p : ℕ) := climb (p^4096) 16 0

-- Above 256 the gcd with 256 factorial detects all possible
-- least prime divisors of composite numbers below 2^16.
def screened (p : ℕ) : Bool :=
  if 256 < p ∧ p < 65536 then decide (p.gcd (Nat.factorial 256) = 1)
  else decide (2 ≤ p ∧ p.minFac = p)

lemma screened_iff {p : ℕ} : screened p = true ↔ p.Prime := by
  unfold screened
  split_ifs with h
  · rw [decide_eq_true_eq, ← Nat.coprime_iff_gcd_eq_one]
    refine ⟨fun hc => Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩,
      fun hp => hp.coprime_factorial_of_lt h.1⟩
    intro m hm he hd
    have ht : p.sqrt < 256 := by rw [Nat.sqrt_lt]; omega
    have hh := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (le_trans he ht.le))
    rw [hc.gcd_eq_one] at hh
    have := Nat.dvd_one.mp hh
    omega
  · rw [decide_eq_true_eq, Nat.prime_def_minFac]

def w (p : ℕ) := if screened p then W p * 65536 + 1 else 0
def B := (2:ℕ)^80
def pk (f : ℕ → ℕ) (base a : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => f (a+m) * base^m + pk f base a m


def resid (code n d : ℕ) : ℕ :=
  ((code % B^(n-1)) % (B^d-1) / B^(n%d)) % B

def exceptions (n d : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, if p < n-1 ∧ p % d = n % d then w p else 0

def counted (code n d : ℕ) := resid code n d - exceptions n d

def term (code n d : ℕ) (lower : Bool) : ℤ :=
  let v := counted code n d
  let m := -moebius d
  if n.gcd d = 1 ∧ m ≠ 0 then
    if (decide (m > 0)) == lower then
      m * ((W d * (v / 65536) : ℕ) : ℤ)
    else m * (((W d + 1) * (v / 65536 + v % 65536) : ℕ) : ℤ)
  else 0

def total (code n : ℕ) (lower : Bool) : ℕ → ℤ
  | 0 => 0
  | d+1 => total code n lower d + term code n (d+1) lower

/- Integer arithmetic for the packed sums. -/
lemma pk_sum (f : ℕ → ℕ) (b a n : ℕ) :
    pk f b a n = ∑ i ∈ range n, f (a+i)*b^i := by
  induction n with
  | zero => simp [pk]
  | succ i ih => rw [pk, sum_range_succ, ih, add_comm]

lemma pk_append (f : ℕ → ℕ) (b n k : ℕ) :
    pk f b 0 (n+k) = pk f b 0 n + b^n * pk f b n k := by
  simp only [pk_sum, Nat.zero_add, sum_range_add, mul_sum, pow_add]
  congr 1
  exact sum_congr rfl (by intros; ring)

lemma pk_blocks (f g : ℕ → ℕ) (b t m : ℕ)
    (hg : ∀ i < m, g i = pk f b (t*i) t) :
    pk g (b^t) 0 m = pk f b 0 (t*m) := by
  induction m with
  | zero => simp [pk]
  | succ m ih =>
    rw [pk, Nat.zero_add, hg m (by omega), ih (fun i hi => hg i (by omega)),
      Nat.mul_succ, pk_append, pow_mul, mul_comm, add_comm]

lemma pk_small {b n : ℕ} {f : ℕ → ℕ} (_hb : 1 < b)
    (hf : ∀ i < n, f i + 1 < b) : pk f b 0 n < b^n := by
  induction n with
  | zero => simp [pk]
  | succ m ih =>
    have hh := ih (fun i hi => hf i (by omega))
    have hm := Nat.mul_le_mul_right (b^m) (le_of_lt (hf m (by omega)))
    rw [Nat.add_mul, one_mul] at hm
    rw [pk, Nat.zero_add, pow_succ']
    omega

lemma pk_smaller {b n : ℕ} {f : ℕ → ℕ} (hb : 1 < b) (hn : 0 < n)
    (hf : ∀ i < n, f i + 1 < b) : pk f b 0 n < b^n-1 := by
  cases n with
  | zero => omega
  | succ m =>
    have hh := pk_small (f:=f) (n:=m) hb (fun i hi => hf i (by omega))
    have hm := Nat.mul_lt_mul_of_pos_right (hf m (by omega)) (by positivity : 0 < b^m)
    rw [Nat.add_mul, one_mul] at hm
    rw [pk, Nat.zero_add, pow_succ']
    omega

lemma pk_mod {b n m : ℕ} {f : ℕ → ℕ} (hb : 1 < b)
    (hf : ∀ i < m, f i + 1 < b) (hm : m ≤ n) :
    pk f b 0 n % b^m = pk f b 0 m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pk_append, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pk_small hb hf)]

lemma pk_field {f : ℕ → ℕ} {b a n j : ℕ} (hb : 1 < b)
    (hf : ∀ i < n, f (a+i) < b) (hj : j < n) :
    (pk f b a n / b^j) % b = f (a+j) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    have he : pk f b a (n+1) = f a + b * pk f b (a+1) n := by
      rw [pk_sum, sum_range_succ', pk_sum, mul_sum, pow_zero, mul_one, Nat.add_zero, add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show a+(i+1)=a+1+i by omega, pow_succ]
      ring
    have h0 : f a < b := hf 0 (by omega)
    rw [he]
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.add_zero]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h0, Nat.zero_add, show a+j.succ = a+1+j by omega]
      apply ih _ (by omega)
      intro i hi
      rw [show a+1+i=a+(i+1) by omega]
      exact hf _ (by omega)

def column (f : ℕ → ℕ) (m d r : ℕ) : ℕ :=
  ∑ i ∈ (range m).filter (fun i => i % d = r), f i

lemma fold_columns (f : ℕ → ℕ) (m : ℕ) {b d : ℕ} (hb : 1 < b) (hd : 0 < d) :
    pk f b 0 m ≡ pk (column f m d) b 0 d [MOD b^d-1] := by
  simp only [pk_sum, Nat.zero_add]
  have hu : b^d ≡ 1 [MOD b^d-1] := Nat.modEq_sub (show (1:ℕ) ≤ b^d from pow_pos (show 0 < b by omega) d)
  have hv (i : ℕ) : b^i ≡ b^(i%d) [MOD b^d-1] := by
    conv_lhs => rw [← Nat.mod_add_div i d, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hu.pow (i/d)).mul_left (b^(i%d))
  refine (Nat.ModEq.sum (s:=range m) (fun i _ => (hv i).mul_left (f i))).trans ?_
  have hh := sum_fiberwise_of_maps_to (s:=range m) (t:=range d) (g:=fun i => i%d)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hd)) (fun i => f i * b^(i%d))
  rw [← hh]
  apply Nat.ModEq.sum
  intro r _
  unfold column
  rw [sum_mul]
  apply Nat.ModEq.sum
  intro i hi
  rw [(mem_filter.mp hi).2]

lemma climb_spec {t k a : ℕ} (hlo : 2^a ≤ t) (hhi : t < 2^(a+2^k)) :
    let u := climb t k a
    a ≤ u ∧ u < a+2^k ∧ 2^u ≤ t ∧ t < 2^(u+1) := by
  induction k generalizing a with
  | zero => simpa only [climb, pow_zero] using
      (show a ≤ a ∧ a < a+1 ∧ 2^a ≤ t ∧ t < 2^(a+1) by exact ⟨le_rfl, by omega, hlo, by simpa using hhi⟩)
  | succ k ih =>
    rw [pow_succ] at hhi
    dsimp only [climb]
    split_ifs with h
    · have hh := ih h (by rwa [show a+2^k+2^k = a+2^k*2 by omega])
      rw [pow_succ]
      exact ⟨by omega, by omega, hh.2.2⟩
    · have hh := ih hlo (lt_of_not_ge h)
      rw [pow_succ]
      exact ⟨hh.1, by omega, hh.2.2⟩

lemma W_spec {x : ℕ} (hl : 0 < x) (hu : x < 65536) :
    W x < 65536 ∧ 2^(W x) ≤ x^4096 ∧ x^4096 < 2^(W x+1) := by
  have ht : x^4096 < 2^(0+2^16) := by
    convert Nat.pow_lt_pow_left hu (by decide : 4096 ≠ 0) using 1
    decide +kernel
  exact (climb_spec (a:=0) (k:=16) (t:=x^4096) (by rw [pow_zero]; exact pow_pos hl _) ht).2

lemma log_bounds {x : ℕ} (hl : 0 < x) (hu : x < 65536) :
    (W x : ℝ) * Real.log 2 ≤ 4096 * Real.log (x:ℝ) ∧
    4096 * Real.log (x:ℝ) ≤ (W x + 1 : ℝ) * Real.log 2 := by
  obtain ⟨_,h₁,h₂⟩ := W_spec hl hu
  have h₃ : (2:ℝ)^W x ≤ (x:ℝ)^4096 := by exact_mod_cast h₁
  have h₄ : (x:ℝ)^4096 ≤ (2:ℝ)^(W x+1) := by exact_mod_cast h₂.le
  have l := Real.log_le_log (by positivity) h₃
  have u := Real.log_le_log (by positivity) h₄
  rw [Real.log_pow, Real.log_pow] at l u
  push_cast at l u
  exact ⟨l,u⟩

lemma w_small (i : ℕ) (hi : i < 65536) : w i < 4294967296 := by
  unfold w
  split_ifs with h
  · have hp := (screened_iff.mp h).pos
    have hh := (W_spec (x:=i) (by omega) hi).1
    omega
  · decide

lemma col_small (m d r : ℕ) (hm : m ≤ 50300) :
    column w m d r + 1 < B := by
  have h : column w m d r ≤ ∑ _i ∈ range m, (4294967296:ℕ) := by
    refine (sum_le_sum (s:=(range m).filter (fun i => i%d=r))
      (fun i hi => (w_small i ((mem_range.mp (mem_filter.mp hi).1).trans_le
        (show m ≤ 65536 by omega))).le)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  rw [sum_const, card_range, smul_eq_mul] at h
  unfold B
  omega

lemma resid_eq {code n d : ℕ} (hc : code = pk w B 0 (256*197))
    (hn : n ≤ 50300) (hd : 0 < d) :
    resid code n d = column w (n-1) d (n%d) := by
  have hb : 1 < B := by decide
  have hf : ∀ i < n-1, w i + 1 < B := by
    intro i hi
    have := w_small i (by omega)
    unfold B
    omega
  have hs : ∀ r < d, column w (n-1) d r + 1 < B :=
    fun r _ => col_small _ _ _ (by omega)
  have he := fold_columns w (n-1) hb hd
  unfold Nat.ModEq at he
  rw [resid, hc, pk_mod hb hf (by omega), he,
    Nat.mod_eq_of_lt (pk_smaller hb hd hs)]
  simpa only [Nat.zero_add] using pk_field (a:=0) hb (fun i _ => Nat.lt_trans (Nat.lt_succ_self _) (col_small (n-1) d (0+i) (by omega))) (Nat.mod_lt n hd)

def primes (n d : ℕ) := (Icc 1 (n-2)).filter fun p =>
  p.Prime ∧ p.Coprime n ∧ d ∣ n-p

lemma counted_eq {code n d : ℕ} (hc : code = pk w B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) (hd : 0 < d) :
    counted code n d =
      (∑ p ∈ primes n d, W p) * 65536 + (primes n d).card := by
  let s := ((range (n-1)).filter (fun p => p%d = n%d)).filter Nat.Prime
  let e := n.primeFactors.filter (fun p => p < n-1 ∧ p%d = n%d)
  have es : e ⊆ s := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h₂,h₃⟩, (Nat.mem_primeFactors.mp h₁).1⟩
  have hdiff : s \ e = primes n d := by
    ext p
    simp only [s, e, primes, mem_sdiff, mem_filter, mem_range, Nat.mem_primeFactors, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hx,he⟩,h⟩,hne⟩
      refine ⟨⟨h.pos, by omega⟩, h, h.coprime_iff_not_dvd.mpr ?_,
        (Nat.modEq_iff_dvd' (show p ≤ n by omega)).mp he⟩
      exact fun dvd => hne ⟨⟨h,dvd,by omega⟩,hx,he⟩
    · rintro ⟨⟨_,hx⟩,h,hc',hd'⟩
      exact ⟨⟨⟨by omega, (Nat.modEq_iff_dvd' (by omega : p ≤ n)).mpr hd'⟩,h⟩,
        fun hh => h.coprime_iff_not_dvd.mp hc' hh.1.2.1⟩
  have hs : column w (n-1) d (n%d) = ∑ p ∈ s, w p := by
    unfold column
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hnp
    have h : ¬p.Prime := fun h => hnp (mem_filter.mpr ⟨hp,h⟩)
    rw [w, if_neg (mt screened_iff.symm.mpr h)]
  have hc' : exceptions n d = ∑ p ∈ e, w p := by
    unfold exceptions e
    rw [sum_filter]
  rw [counted, resid_eq hc hu hd, hc', hs, ← sum_sdiff es,
    Nat.add_sub_cancel, hdiff, sum_mul]
  calc
    _ = ∑ p ∈ primes n d, (W p * 65536 + 1) := by
      refine sum_congr rfl fun p hp => ?_
      exact if_pos (screened_iff.symm.mp (mem_filter.mp hp).2.1)
    _ = _ := by simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]

noncomputable def theta (n d : ℕ) := ∑ p ∈ primes n d, Real.log (p:ℝ)

lemma theta_bounds {code n d : ℕ} (hc : code = pk w B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) (hd : 0 < d) :
    let v := counted code n d
    ((v / 65536 : ℕ) : ℝ) * Real.log 2 ≤ 4096 * theta n d ∧
    4096 * theta n d ≤ ((v / 65536 + v % 65536 : ℕ) : ℝ) * Real.log 2 := by
  have hs : (primes n d).card < 65536 :=
    lt_of_le_of_lt (card_filter_le _ _) (by rw [Nat.card_Icc]; omega)
  have ht : counted code n d / 65536 = ∑ p ∈ primes n d, W p := by
    rw [counted_eq hc hn hu hd, add_comm, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt hs, Nat.zero_add]
  have hr : counted code n d % 65536 = (primes n d).card := by
    rw [counted_eq hc hn hu hd, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hlog (p : ℕ) (hp : p ∈ primes n d) :=
    log_bounds (mem_filter.mp hp).2.1.pos
      (show p < 65536 by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)
  dsimp only
  rw [ht,hr,theta, mul_sum]
  push_cast
  constructor
  · rw [sum_mul]
    exact sum_le_sum fun p hp => (hlog p hp).1
  · refine (sum_le_sum (fun p hp => (hlog p hp).2)).trans_eq ?_
    rw [← sum_mul, sum_add_distrib]
    rw [sum_const, nsmul_eq_mul, mul_one]

noncomputable def summand (n d : ℕ) : ℝ :=
  if d.Coprime n then -((moebius d : ℝ) * Real.log (d:ℝ) * theta n d) else 0

noncomputable def S (n : ℕ) := ∑ d ∈ Icc 1 59, summand n d

lemma product_bounds {code n d : ℕ} (hc : code = pk w B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) (hd : 0 < d) (ht : d ≤ 59) :
    let v := counted code n d
    ((W d * (v/65536) : ℕ) : ℝ) * Real.log 2 ^ 2 ≤
      4096^2 * (Real.log (d:ℝ) * theta n d) ∧
    4096^2 * (Real.log (d:ℝ) * theta n d) ≤
      (((W d + 1) * (v/65536 + v%65536) : ℕ) : ℝ) * Real.log 2 ^ 2 := by
  obtain ⟨hl,hh⟩ := theta_bounds hc hn hu hd
  obtain ⟨dl,dh⟩ := log_bounds hd (show d < 65536 by omega)
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 := mul_le_mul dl hl (mul_nonneg (Nat.cast_nonneg _) hp.le)
    (le_trans (mul_nonneg (Nat.cast_nonneg _) hp.le) dl)
  have h2 := mul_le_mul dh hh (le_trans (mul_nonneg (Nat.cast_nonneg _) hp.le) hl)
    (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hp.le)
  dsimp only
  push_cast at h1 h2 ⊢
  constructor
  · linarith only [h1]
  · linarith only [h2]

lemma term_bounds {code n d : ℕ} (hc : code = pk w B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) (hd : 0 < d) (ht : d ≤ 59) :
    (term code n d true : ℝ) * Real.log 2 ^ 2 ≤ 4096^2 * summand n d ∧
    4096^2 * summand n d ≤ (term code n d false : ℝ) * Real.log 2 ^ 2 := by
  have hg : d.Coprime n ↔ n.gcd d = 1 := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  by_cases h : d.Coprime n
  · have h1 := hg.mp h
    by_cases hz : -moebius d = 0
    · have hz' : moebius d = 0 := by omega
      simp only [term, summand, if_pos h, hz', neg_zero, ne_eq, not_true_eq_false,
        and_false, ite_false, Int.cast_zero, zero_mul, mul_zero, le_refl, and_self]
    obtain ⟨hl,hu'⟩ := product_bounds hc hn hu hd ht
    by_cases hp : 0 < -moebius d
    · have hm : 0 ≤ ((-moebius d : ℤ) : ℝ) := by exact_mod_cast hp.le
      have a := mul_le_mul_of_nonneg_left hl hm
      have b := mul_le_mul_of_nonneg_left hu' hm
      simp only [term, if_pos (And.intro h1 hz), gt_iff_lt, decide_eq_true hp, beq_self_eq_true,
        show (true == false) = false by rfl, Bool.false_eq_true, ite_false, ite_true, summand, if_pos h]
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg] at a b ⊢
      constructor <;> linarith only [a,b]
    · have hm : ((-moebius d : ℤ) : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
      have a := mul_le_mul_of_nonpos_left hl hm
      have b := mul_le_mul_of_nonpos_left hu' hm
      simp only [term, if_pos (And.intro h1 hz), gt_iff_lt, decide_eq_false hp, beq_self_eq_true,
        show (false == true) = false by rfl, Bool.false_eq_true, ite_false, ite_true, summand, if_pos h]
      simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg] at a b ⊢
      constructor <;> linarith only [a,b]
  · have h1 := mt hg.mpr h
    simp only [term, summand, if_neg h, h1, false_and, ite_false,
      Int.cast_zero, zero_mul, mul_zero, le_refl, and_self]

lemma total_eq (code n : ℕ) (lo : Bool) (k : ℕ) :
    total code n lo k = ∑ d ∈ Icc 1 k, term code n d lo := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, sum_Icc_succ_top (by omega : 1 ≤ k+1), ih]

lemma S_bounds {code n : ℕ} (hc : code = pk w B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) :
    (total code n true 59 : ℝ) * Real.log 2 ^ 2 ≤ 4096^2 * S n ∧
    4096^2 * S n ≤ (total code n false 59 : ℝ) * Real.log 2 ^ 2 := by
  have h (d : ℕ) (hd : d ∈ Icc 1 59) :=
    term_bounds hc hn hu (show 0 < d from (mem_Icc.mp hd).1) (mem_Icc.mp hd).2
  simp only [total_eq, S, Int.cast_sum, mul_sum, sum_mul]
  exact ⟨sum_le_sum (fun d hd => (h d hd).1), sum_le_sum (fun d hd => (h d hd).2)⟩

def v (m : ℕ) :=
  if 2 ≤ m ∧ m ∣ m.minFac^16 then W m.minFac * 65536 + 1 else 0

lemma pp_test {m : ℕ} (hm : m < 65536) :
    2 ≤ m ∧ m ∣ m.minFac^16 ↔ IsPrimePow m := by
  constructor
  · rintro ⟨hl,h⟩
    have hp := Nat.minFac_prime (show m ≠ 1 by omega)
    refine isPrimePow_iff_unique_prime_dvd.mpr
      ⟨m.minFac, ⟨hp, Nat.minFac_dvd m⟩, ?_⟩
    rintro p ⟨h₁,h₂⟩
    exact (Nat.prime_dvd_prime_iff_eq h₁ hp).mp (h₁.dvd_of_dvd_pow (h₂.trans h))
  · intro h
    refine ⟨h.two_le, ?_⟩
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
    rw [hp.pow_minFac hk.ne']
    apply Nat.pow_dvd_pow
    by_contra! he
    have ha := Nat.pow_le_pow_left hp.two_le k
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
    omega

lemma v_small (m : ℕ) (hm : m < 65536) : v m < 4294967296 := by
  unfold v
  split_ifs with h
  · have hu := (Nat.minFac_le (show 0 < m by omega)).trans_lt hm
    have hh := (W_spec (Nat.minFac_pos m) hu).1
    omega
  · decide

def conv (t : ℕ) := ∑ x ∈ range (t+1), w x * v (t-x)

lemma conv_small (t : ℕ) (ht : t < 256*197) : conv t + 1 < B := by
  have h : conv t ≤ ∑ _i ∈ range (t+1), (4294967296:ℕ)^2 := by
    refine sum_le_sum fun x hx => ?_
    have hi := mem_range.mp hx
    rw [sq]
    exact Nat.mul_le_mul (w_small _ (by omega)).le (v_small _ (by omega)).le
  rw [sum_const, card_range, smul_eq_mul] at h
  unfold B
  omega

lemma conv_eval (m : ℕ) :
    pk w B 0 m * pk v B 0 m ≡ pk conv B 0 m [MOD B^m] := by
  simp only [pk_sum, Nat.zero_add, sum_mul, mul_sum]
  let P := (range m) ×ˢ (range m)
  let f (p : ℕ × ℕ) := w p.1 * v p.2 * B^(p.1+p.2)
  let Q := P.filter fun p => p.1+p.2 < m
  have he : (∑ x ∈ range m, ∑ y ∈ range m, w x * B^x * (v y * B^y)) = ∑ p ∈ P, f p := by
    rw [sum_product]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [f,pow_add]
    ring
  rw [sum_comm, he]
  have ha : ∑ p ∈ P, f p ≡ ∑ p ∈ Q, f p [MOD B^m] := by
    unfold Q
    rw [sum_filter]
    refine Nat.ModEq.sum (fun p _ => ?_)
    split_ifs with h
    · exact Nat.ModEq.refl _
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B (by omega)) _
  have hh := sum_fiberwise_of_maps_to (s:=Q) (t:=range m) (g:=fun p => p.1+p.2)
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2) f
  refine ha.trans ?_
  rw [← hh]
  apply Nat.ModEq.sum
  intro t ht
  have ht' := mem_range.mp ht
  unfold conv
  rw [sum_mul]
  unfold Nat.ModEq
  congr 1
  apply sum_nbij' Prod.fst (fun x => (x,t-x))
  · rintro ⟨x,y⟩ h
    simp only [mem_filter, Q, P, mem_product, mem_range] at h ⊢
    omega
  · intro x hx
    simp only [mem_filter, Q, P, mem_product, mem_range] at hx ⊢
    omega
  · rintro ⟨x,y⟩ h
    simp only [mem_filter] at h
    exact Prod.ext rfl (by dsimp; omega)
  · exact fun _ _ => rfl
  · rintro ⟨x,y⟩ h
    have he : x+y = t := (mem_filter.mp h).2
    simp only [f,he,show t-x=y by omega]

def digit (z n : ℕ) := (z / B^n) % B

lemma conv_digit {z n : ℕ} (hz : z = pk w B 0 (256*197) * pk v B 0 (256*197))
    (hn : n ≤ 50300) : digit z n = conv n := by
  let m := 256*197
  have hb : 1 < B := by decide
  have h : z % B^m = pk conv B 0 m := by
    rw [hz]
    exact Eq.trans (conv_eval m) (Nat.mod_eq_of_lt (pk_small (f:=conv) hb conv_small))
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ m by unfold m; omega)
  have hd : (z % B^m / B^n) % B = (z / B^n) % B := by
    conv_rhs => rw [← Nat.mod_add_div z (B^m)]
    rw [show B^m = B^n * (B * B^k) by rw [hk,pow_add,pow_succ]; ring,
      mul_assoc (B^n), Nat.add_mul_div_left _ _ (by exact pow_pos (by omega : 0 < B) n),
      mul_assoc B, Nat.add_mul_mod_self_left]
  rw [digit, ← hd,h]
  simpa only [Nat.zero_add] using pk_field (f:=conv) (a:=0) (n:=m)
    hb (fun i hi => by rw [Nat.zero_add]; exact (Nat.lt_succ_self _).trans (conv_small i hi))
    (by unfold m; omega : n < m)

def valid (n : ℕ) := (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n)

def raw (n x : ℕ) := w x * v (n-x)

def pairs (z n : ℕ) :=
  digit z n - ∑ p ∈ n.primeFactors, raw n p

lemma pairs_eq {z n : ℕ} (hz : z = pk w B 0 (256*197) * pk v B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) :
    pairs z n = ∑ p ∈ valid n, raw n p := by
  let s := (range (n+1)).filter Nat.Prime
  have he : n.primeFactors ⊆ s := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)),hp⟩
  have hs : conv n = ∑ p ∈ s, raw n p := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro p hp he
    have h : ¬ p.Prime := fun h => he (mem_filter.mpr ⟨hp,h⟩)
    rw [raw, w, if_neg (mt screened_iff.mp h), zero_mul]
  have hi : valid n ⊆ s \ n.primeFactors := by
    intro p hp
    simp only [valid, s, mem_sdiff, mem_filter, mem_range, Nat.mem_primeFactors, mem_Icc] at hp ⊢
    exact ⟨⟨by omega,hp.2.1⟩,fun h => hp.2.1.coprime_iff_not_dvd.mp hp.2.2 h.2.1⟩
  rw [pairs, conv_digit hz hu, hs, ← sum_sdiff he, Nat.add_sub_cancel]
  symm
  apply sum_subset hi
  intro p hp h
  simp only [valid, s, mem_sdiff, mem_filter, mem_range, Nat.mem_primeFactors, mem_Icc] at hp h
  have h₂ := hp.1.2
  have h₃ : p.Coprime n := h₂.coprime_iff_not_dvd.mpr fun hd =>
    hp.2 ⟨h₂,hd,by omega⟩
  have hl : ¬ 2 ≤ n-p := fun ht => h ⟨⟨h₂.pos,by omega⟩,h₂,h₃⟩
  rw [raw,v,if_neg (fun a => hl a.1),mul_zero]

def low (n : ℕ) := if n = 50190 then (-25894:ℤ) else if n = 50044 then 2951 else -24450
def high (n : ℕ) := if n = 50190 then (-25886:ℤ) else if n = 50044 then 2958 else 2841

def lower (code z n : ℕ) : ℤ :=
  total code n true 59 * 65536^2 - pairs z n - 2^49 * ((pairs z n % 65536 : ℕ) : ℤ)
def upper (code z n : ℕ) : ℤ :=
  total code n false 59 * 65536^2 - pairs z n + 2^49 * ((pairs z n % 65536 : ℕ) : ℤ)

def pass (code z n : ℕ) : Bool :=
  let a := low n * n * (1000000 * 4096 * 65536)^2
  let b := high n * n * (1000000 * 4096 * 65536)^2
  let l := 10000 * lower code z n
  let r := 10000 * upper code z n
  decide (a < l * 693147^2 ∧ a < l * 693148^2 ∧ r * 693147^2 < b ∧ r * 693148^2 < b)

def runCheck (code z : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => pass code z (50002+2*k) && runCheck code z k

lemma raw_small {n p : ℕ} (hp : p ∈ valid n) :
    raw n p % 65536 ≤ 1 := by
  have h := screened_iff.mpr (mem_filter.mp hp).2.1
  rw [raw, w, if_pos h, v]
  split_ifs
  · rw [Nat.mul_mod, add_comm _ 1, Nat.add_mul_mod_self_right, add_comm _ 1,
      Nat.add_mul_mod_self_right]
  · simp

lemma pairs_residue {z n : ℕ} (hz : z = pk w B 0 (256*197) * pk v B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) :
    pairs z n % 65536 = ∑ p ∈ valid n, raw n p % 65536 := by
  rw [pairs_eq hz hn hu]
  have hs : ∑ p ∈ valid n, raw n p % 65536 < 65536 := by
    refine lt_of_le_of_lt (sum_le_sum (fun _ hp => raw_small hp)) ?_
    rw [sum_const, smul_eq_mul, mul_one]
    exact (card_filter_le _ _).trans_lt (by rw [Nat.card_Icc]; omega)
  refine Eq.trans (Nat.ModEq.sum (s:=valid n) (fun p _ =>
    (show raw n p ≡ raw n p % 65536 [MOD 65536] from (Nat.mod_mod _ _).symm))) ?_
  exact Nat.mod_eq_of_lt hs

lemma rounding (x y : ℕ) (hx : x < 65536) (hy : y < 65536) :
    let r := (((x * 65536 + 1) * (y * 65536 + 1) : ℕ) : ℝ)
    r - 2^49 ≤ 65536^2 * (x:ℝ) * y ∧
    65536^2 * ((x:ℝ)+1) * ((y:ℝ)+1) ≤ r + 2^49 := by
  have hx' : (x:ℝ) ≤ 65535 := by exact_mod_cast (show x ≤ 65535 by omega)
  have hy' : (y:ℝ) ≤ 65535 := by exact_mod_cast (show y ≤ 65535 by omega)
  dsimp only
  push_cast
  constructor <;> linarith only [hx',hy']

lemma raw_bounds {n p : ℕ} (hu : n ≤ 50300) (hp : p ∈ valid n) :
    let r := (raw n p : ℝ)
    let e := 2^49 * ((raw n p % 65536 : ℕ) : ℝ)
    let x := (4096 * 65536 : ℝ)^2 * (Real.log p * vonMangoldt (n-p))
    (r-e) * Real.log 2 ^ 2 ≤ x ∧ x ≤ (r+e) * Real.log 2 ^ 2 := by
  obtain ⟨⟨hl,hr⟩,h,_⟩ := show (1 ≤ p ∧ p ≤ n-2) ∧ p.Prime ∧ p.Coprime n from
    ⟨mem_Icc.mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have hlim : n-p < 65536 := by omega
  dsimp only
  rw [vonMangoldt_apply,raw,v]
  by_cases hv : IsPrimePow (n-p)
  · rw [if_pos hv, if_pos ((pp_test hlim).mpr hv), w, if_pos (screened_iff.mpr h)]
    have hs : ((W p * 65536 + 1) * (W (n-p).minFac * 65536 + 1)) % 65536 = 1 := by
      rw [Nat.mul_mod, add_comm _ 1, Nat.add_mul_mod_self_right, add_comm _ 1,
        Nat.add_mul_mod_self_right]
    rw [hs,Nat.cast_one,mul_one]
    have ha : p < 65536 := by omega
    have hb := (Nat.minFac_le (show 0 < n-p by have := hv.two_le; omega)).trans_lt hlim
    obtain ⟨la,ua⟩ := log_bounds h.pos ha
    obtain ⟨lb,ub⟩ := log_bounds (Nat.minFac_pos _) hb
    have h2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl' := mul_le_mul la lb (mul_nonneg (Nat.cast_nonneg _) h2.le)
      (le_trans (mul_nonneg (Nat.cast_nonneg _) h2.le) la)
    have hu' := mul_le_mul ua ub (le_trans (mul_nonneg (Nat.cast_nonneg _) h2.le) lb)
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) h2.le)
    obtain ⟨ra,rb⟩ := rounding _ _ (W_spec h.pos ha).1 (W_spec (Nat.minFac_pos _) hb).1
    have h₁ := mul_le_mul_of_nonneg_right ra (sq_nonneg (Real.log 2))
    have h₂ := mul_le_mul_of_nonneg_right rb (sq_nonneg (Real.log 2))
    constructor
    · linarith only [h₁,hl']
    · linarith only [h₂,hu']
  · rw [if_neg hv,if_neg (mt (pp_test hlim).mp hv)]
    simp

noncomputable def R (n : ℕ) :=
  ∑ p ∈ valid n, Real.log p * vonMangoldt (n-p)

lemma R_bounds {z n : ℕ} (hz : z = pk w B 0 (256*197) * pk v B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) :
    let r := (pairs z n : ℝ)
    let e := 2^49 * ((pairs z n % 65536 : ℕ) : ℝ)
    (r-e) * Real.log 2 ^ 2 ≤ (4096 * 65536 : ℝ)^2 * R n ∧
      (4096 * 65536 : ℝ)^2 * R n ≤ (r+e) * Real.log 2 ^ 2 := by
  dsimp only
  rw [pairs_residue hz hn hu, pairs_eq hz hn hu, R, Nat.cast_sum,Nat.cast_sum,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_mul, sum_mul]
  exact ⟨sum_le_sum (fun p hp => (raw_bounds hu hp).1),
    sum_le_sum (fun p hp => (raw_bounds hu hp).2)⟩

noncomputable def T (n : ℕ) := S n - R n

lemma tail_bounds {code z n : ℕ} (hc : code = pk w B 0 (256*197))
    (hz : z = pk w B 0 (256*197) * pk v B 0 (256*197))
    (hn : 50000 < n) (hu : n ≤ 50300) :
    (lower code z n : ℝ) * Real.log 2 ^ 2 ≤ (4096 * 65536 : ℝ)^2 * T n ∧
    (4096 * 65536 : ℝ)^2 * T n ≤ (upper code z n : ℝ) * Real.log 2 ^ 2 := by
  obtain ⟨sa,sb⟩ := S_bounds hc hn hu
  obtain ⟨ra,rb⟩ := R_bounds hz hn hu
  simp only [T,lower,upper,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,Int.cast_ofNat]
  constructor
  · linarith only [sa,rb]
  · linarith only [sb,ra]

lemma run_point {code z k : ℕ} (h : runCheck code z k = true) {i : ℕ} (hi : i < k) :
    pass code z (50002+2*i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [runCheck, Bool.and_eq_true] at h
    by_cases he : i = k
    · rw [he, h.1]
    · exact ih h.2 (by omega)

lemma scaling {x : ℝ} {n : ℕ} {l r u v : ℤ} (hn : 0 < n)
    (a₁ : l * n * (1000000 * 4096 * 65536)^2 < 10000 * u * 693147^2)
    (a₂ : l * n * (1000000 * 4096 * 65536)^2 < 10000 * u * 693148^2)
    (b₁ : 10000 * v * 693147^2 < r * n * (1000000 * 4096 * 65536)^2)
    (b₂ : 10000 * v * 693148^2 < r * n * (1000000 * 4096 * 65536)^2)
    (hl : (u:ℝ) * Real.log 2 ^ 2 ≤ (4096*65536)^2 * x)
    (hu : (4096*65536)^2 * x ≤ (v:ℝ) * Real.log 2 ^ 2) :
    (l:ℝ)/10000 < x/n ∧ x/n < (r:ℝ)/10000 := by
  have loglo : (693147/1000000 : ℝ)^2 ≤ Real.log 2 ^ 2 := by
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.log_two_gt_d9]) _
  have loghi : Real.log 2 ^ 2 ≤ (693148/1000000 : ℝ)^2 := by
    exact pow_le_pow_left₀ (by linarith [Real.log_two_gt_d9]) (by linarith [Real.log_two_lt_d9]) _
  rw [div_lt_div_iff₀ (by norm_num) (by positivity),
    div_lt_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · rcases le_total (0:ℝ) (u:ℝ) with h|h
    · have a : (l:ℝ)*n*(1000000*4096*65536)^2 < 10000*u*693147^2 := by exact_mod_cast a₁
      linarith only [a,hl,mul_le_mul_of_nonneg_left loglo h]
    · have a : (l:ℝ)*n*(1000000*4096*65536)^2 < 10000*u*693148^2 := by exact_mod_cast a₂
      linarith only [a,hl,mul_le_mul_of_nonpos_left loghi h]
  · rcases le_total (0:ℝ) (v:ℝ) with h|h
    · have b : (10000:ℝ)*v*693148^2 < (r:ℝ)*n*(1000000*4096*65536)^2 := by exact_mod_cast b₂
      linarith only [b,hu,mul_le_mul_of_nonneg_left loghi h]
    · have b : (10000:ℝ)*v*693147^2 < (r:ℝ)*n*(1000000*4096*65536)^2 := by exact_mod_cast b₁
      linarith only [b,hu,mul_le_mul_of_nonpos_left loglo h]

def sample (n : ℕ) := 50000 < n ∧ n ≤ 50300 ∧ Even n

lemma of_checked {code z n : ℕ} (hc : code = pk w B 0 (256*197))
    (hz : z = pk w B 0 (256*197) * pk v B 0 (256*197))
    (ha : runCheck code z 150 = true) (hs : sample n) :
    (low n : ℝ) / 10000 < T n / n ∧ T n / n < (high n : ℝ) / 10000 := by
  rcases hs with ⟨hn,hu,v,hv⟩
  have h := run_point ha (i:=v-25001) (by omega)
  rw [show 50002+2*(v-25001) = n by omega, pass, decide_eq_true_eq] at h
  obtain ⟨hl,hh⟩ := tail_bounds hc hz hn hu
  exact scaling (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2 hl hh

lemma cutoff {n : ℕ} (hn : 50000 < n) (hu : n ≤ 50300) :
    Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) = 59 := by
  have l := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hn.le)
  have r := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hu)
  have c : n.sqrt.sqrt = 14 :=
    le_antisymm (r.trans (by norm_num)) (le_trans (by norm_num) l)
  rw [c]
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    omega
  · rw [Nat.le_sqrt]
    omega

lemma S_eq {n : ℕ} (hn : 50000 < n) (hu : n ≤ 50300) :
    S n =
      -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (moebius d : ℝ) * Real.log (d : ℝ) *
          ∑ x ∈ (Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) := by
  rw [cutoff hn hu, ← sum_neg_distrib, sum_filter]
  rfl

lemma T_eq {n : ℕ} (hn : 50000 < n) (hu : n ≤ 50300) :
    T n =
      ∑ k ∈ (Icc 1 ((n-1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
          (fun k => Nat.Coprime k n),
        ∑ x ∈ (Icc 1 (n-2)).filter
            (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ k ∣ (n-x) ∧
              x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
          Real.log (x:ℝ) * (moebius ((n-x)/k) : ℝ) * Real.log (((n-x)/k : ℕ) : ℝ) := by
  rw [T, S_eq hn hu, R, valid, OMA.R_oeis_a231903_R2.divisor_cutoff_identity n
    (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) (by omega), sub_sub_cancel]

lemma specialize {a b n : ℕ} (ha : a = pk w B 0 (256*197))
    (hb : b = pk v B 0 (256*197)) (ht : runCheck a (a*b) 150 = true)
    (hs : sample n) :
    (low n : ℝ) / 10000 < T n / n ∧ T n / n < (high n : ℝ) / 10000 :=
  of_checked (code:=a) (z:=a*b) ha
    (congrArg₂ (fun x y : ℕ => x*y) ha hb) ht hs
/- Store binary log weights on odd indices, 16 bits per entry.
The even prime is inserted by the decoder. Each of the 50432
decoded positions is checked by the kernel against w. -/
private def words : Array ℕ := #[
0x7f8b00000000000000007e9b7e69000000007dd300007d6d7d3900007cd0000000000000000000007b89000000000000000000007a2f79f30000797a793d000000000000000077ff77bd0000000076f4000000007623000075940000000074b60000000073d07381000000000000000071e7719100000000708800006fd10000000000000000000000006d1f00006c4a6bdd00006afb6a8800006999000000000000679c000000006600000064dc00000000630962650000610e000000005ee45e1f000000005ba50000000058df000056d155b800005359000000004f444dba000000004860000043f7416600003b35375900002cea2526195c0000,
0x8fdd000000008f9700008f680000000000008f0800008ed80000000000008e76000000000000000000008de000008dad8d9300008d600000000000008cf8000000008ca800008c73000000008c218c0600000000000000008b7b8b5f00000000000000008ad00000000000008a5b00008a2000000000000089a800000000894c0000890e0000000088b000000000885000000000000087ce00000000876a000087278705000000000000000086580000000085ee00000000000000000000000084ee000084a3847e00008431000000000000000000000000831d000000000000000082508226000081d1000000008150812400000000809f000000008017,
0x9925000099060000000098d700000000000098980000987800000000984800000000981700000000000097d6000000000000000097830000000000009740000000000000000096eb00000000000096a60000000096720000964f0000000000000000000095e595d300000000959d00000000956600009542952f000000000000000094d2000000000000000000009461944e000094270000000093ed0000000093b3939f000000009363000000009327000000000000000092c2000000009284926f0000000092310000000091f10000000000000000918600000000914500000000000000000000000000000000907d90660000000000000000,
0x9fee9fe3000000009fc000009fa8000000000000000000009f62000000009f3e0000000000009f0e000000009eea000000009ec500009ead0000000000000000000000009e57000000009e32000000009e0c00009df30000000000009dc000000000000000009d800000000000009d4d00009d330000000000000000000000000000000000009caf00009c949c8700009c6c0000000000000000000000009c0d00009bf19be300009bc80000000000000000000000009b6600000000000000009b1f9b1100009af49ae600000000000000009a9d9a8f000000000000000000009a37000000000000000099ec000000000000000000000000998200009963,
0xa521a51800000000000000000000000000000000a4c40000000000000000a49500000000000000000000a45c00000000a43fa43600000000a41900000000a3fc0000a3e800000000000000000000a3ae000000000000a38600000000a36800000000a34a0000000000000000a318000000000000a2f00000000000000000a2bda2b20000000000000000000000000000000000000000a24000000000a22100000000a201000000000000a1d700000000a1b700000000a1960000a181a1760000a16000000000000000000000000000000000a0fe00000000a0dca0d10000000000000000a099a08e0000000000000000a05500000000a033a028000000000000,
0xa948000000000000a92900000000000000000000a8fb00000000000000000000a8cb00000000a8b40000a8a4a89c0000a88ca8840000000000000000a85c00000000000000000000a82c00000000a813a80b0000a7fb000000000000a7da00000000a7c10000a7b1a7a90000a798000000000000000000000000a75e0000000000000000a73300000000000000000000000000000000a6e7000000000000a6c500000000a6ab00000000a6910000000000000000000000000000000000000000000000000000000000000000a5fb00000000a5e0a5d700000000000000000000a5a10000a58fa5860000a57400000000a559a55000000000a5340000,
0xace1acda0000accd00000000acb900000000000000000000000000000000ac7d00000000ac6800000000ac5400000000ac40000000000000ac250000000000000000ac02abfc00000000000000000000abd20000000000000000abb0aba90000ab9b00000000000000000000000000000000000000000000ab46ab3f0000ab3100000000ab1c000000000000000000000000000000000000aad40000000000000000aab000000000aa9aaa9200000000aa7d0000aa6eaa6700000000aa500000aa42000000000000000000000000aa0e0000a9ff000000000000a9e10000a9d2000000000000a9b300000000a99d0000a98d00000000a976000000000000,
0xafe50000000000000000afc8afc30000000000000000afa500000000af94000000000000af7c0000af70af6a0000af5f00000000af4d000000000000af3500000000af230000000000000000000000000000000000000000aee1aedb0000000000000000000000000000aeaaaea400000000000000000000000000000000ae6d00000000ae5a00000000ae4700000000000000000000ae220000000000000000ae03adfc0000adf0ade90000addd00000000adca000000000000000000000000ad9d0000000000000000000000000000ad6a000000000000ad5000000000000000000000ad290000000000000000ad080000000000000000,
0xb2a60000b29b00000000b28c00000000b27c000000000000b2670000b25db2580000000000000000000000000000b22e000000000000b2190000b20eb2090000000000000000000000000000b1df000000000000b1c900000000b1b90000b1af00000000000000000000000000000000000000000000b16e00000000000000000000000000000000b13d000000000000b1270000000000000000b10bb1060000b0fb00000000b0eab0e50000000000000000000000000000b0b8b0b300000000000000000000b0910000000000000000b075b06f0000b064b05e00000000000000000000b03c00000000b02b0000000000000000b00e00000000,
0xb51f00000000b511b50d00000000b4ff0000b4f5000000000000b4e30000000000000000b4cb00000000000000000000000000000000b4a1000000000000000000000000000000000000000000000000b4630000b45a00000000b44b000000000000b43800000000000000000000b41b00000000b40d0000b403000000000000000000000000b3e100000000b3d200000000b3c400000000000000000000b3a600000000b3970000b38e00000000b37fb37a0000b37000000000b361000000000000000000000000b33e00000000b32f0000b32500000000b316b31100000000b3010000000000000000000000000000000000000000b2c9b2c400000000,
0xb73eb73a0000b73100000000b725b72000000000000000000000b7070000000000000000b6f2000000000000000000000000b6d40000b6cb000000000000b6ba0000000000000000b6a4b6a00000000000000000b68a00000000b67db6790000b670000000000000b65f00000000b6510000b649b6440000b63b00000000b62e00000000b621000000000000b60f0000b606b6020000000000000000b5ec000000000000000000000000b5cc00000000000000000000b5b10000b5a8000000000000b5960000000000000000000000000000b572b56d00000000000000000000b552000000000000000000000000000000000000,
0xb95200000000b94600000000000000000000b92f000000000000b9200000b918000000000000000000000000b8fc0000b8f5000000000000b8e50000000000000000b8d1b8cd0000000000000000000000000000000000000000000000000000b896b89200000000b88600000000b87a0000b872000000000000000000000000b85600000000000000000000b83e0000000000000000b82a000000000000b81900000000b80d00000000b8010000000000000000b7ec000000000000b7dc00000000000000000000000000000000b7b70000b7af00000000b7a2000000000000b79200000000b7850000b77d000000000000000000000000b7600000,
0xbb2c0000bb2400000000bb1a00000000bb0f00000000bb04bb010000000000000000000000000000000000000000000000000000bace00000000000000000000bab9bab50000baaebaaa0000000000000000000000000000000000000000ba82000000000000ba730000ba6c000000000000ba5d00000000ba5200000000000000000000ba3c0000ba3500000000ba2a00000000000000000000ba13ba0f0000ba08000000000000000000000000000000000000000000000000b9d70000000000000000000000000000b9b9b9b50000000000000000b9a2000000000000000000000000000000000000b97c00000000b9710000b969000000000000,
0xbce9bce50000000000000000bcd500000000000000000000bcc1bcbe0000000000000000bcad00000000bca3bca000000000bc960000bc8fbc8c0000000000000000bc7b00000000bc7100000000000000000000bc5d000000000000bc4f0000000000000000000000000000000000000000bc2abc260000bc1fbc1c0000bc15000000000000bc080000000000000000000000000000bbec000000000000000000000000000000000000bbca00000000bbbf0000000000000000000000000000bba3bba00000000000000000000000000000bb84bb800000000000000000bb6fbb6b00000000000000000000bb560000bb4f00000000000000000000bb3abb36,
0xbe770000000000000000be68be6500000000000000000000000000000000be4900000000be400000be39000000000000000000000000be230000000000000000be14be1100000000be070000000000000000000000000000000000000000bde500000000bddb00000000bdd2000000000000bdc50000000000000000bdb5000000000000bda80000bda200000000bd98000000000000000000000000bd820000bd7bbd7800000000000000000000bd650000000000000000000000000000bd4b00000000bd4100000000bd37000000000000bd2a00000000bd210000bd1a00000000bd10000000000000000000000000bcf90000000000000000,
0xbffbbff800000000000000000000bfe700000000bfde0000000000000000000000000000bfc700000000bfbebfbb0000000000000000000000000000000000000000bf9b00000000bf92bf8f00000000bf8700000000bf7e0000bf78bf7500000000000000000000bf630000000000000000000000000000000000000000bf42000000000000000000000000000000000000bf250000bf1f00000000000000000000bf0dbf0a00000000bf000000befabef700000000beee0000bee800000000000000000000000000000000becd000000000000bec10000bebb000000000000000000000000bea50000000000000000be96be930000be8d000000000000,
0xc1620000000000000000c154c1510000000000000000c14400000000000000000000000000000000000000000000000000000000c11b000000000000c11000000000c1070000000000000000c0f9c0f70000000000000000c0e9c0e600000000c0de0000000000000000c0d0c0cd0000000000000000c0bfc0bc0000000000000000c0aec0ac00000000c0a30000000000000000c09500000000000000000000000000000000000000000000c07300000000000000000000000000000000c05ac0570000c051000000000000000000000000c03d00000000c0350000c02fc02c0000000000000000000000000000c01500000000000000000000c0040000,
0xc2b100000000c2a900000000c2a2000000000000c2970000000000000000000000000000c28300000000c27b00000000000000000000c26bc26900000000000000000000000000000000000000000000c2490000c244c2420000c23c00000000c235000000000000000000000000c2220000000000000000c215c21200000000000000000000000000000000c1fb00000000c1f300000000c1eb0000c1e500000000c1dd00000000000000000000000000000000c1c5c1c300000000000000000000c1b300000000000000000000c1a300000000c19a00000000000000000000000000000000c1820000000000000000c17500000000c16d00000000,
0xc3f300000000000000000000000000000000000000000000000000000000c3cf000000000000000000000000c3be0000c3b900000000000000000000c3aac3a800000000c3a00000c39bc3990000c39400000000000000000000000000000000000000000000c376000000000000c36c00000000000000000000000000000000c3560000c35100000000c349c34700000000000000000000000000000000c33000000000000000000000c32100000000000000000000c31200000000c30a0000000000000000c2fe00000000c2f600000000c2eec2ec00000000c2e40000c2dfc2dd0000000000000000000000000000c2c8000000000000000000000000,
0xc52500000000c51e00000000c51700000000c510c50e00000000000000000000c50000000000c4f90000c4f400000000000000000000000000000000c4df000000000000c4d600000000000000000000c4c80000000000000000000000000000c4b5c4b30000000000000000c4a7c4a500000000c49e0000c49900000000c49200000000c48b000000000000000000000000c47a0000c475c4730000000000000000c46700000000c460000000000000c45600000000c44f0000c44ac44800000000000000000000c4390000000000000000c42d00000000c426000000000000000000000000c41500000000000000000000c40700000000c400000000000000,
0xc62b0000c626000000000000000000000000c6170000000000000000c60c000000000000000000000000c5fc00000000c5f600000000c5ef0000000000000000000000000000c5ddc5db00000000c5d400000000000000000000c5c700000000000000000000000000000000000000000000c5ac0000c5a7c5a50000c5a000000000000000000000000000000000c58c00000000000000000000c57e000000000000c5750000000000000000c56a000000000000c5610000c55c000000000000000000000000c54c00000000c5450000000000000000000000000000000000000000000000000000,
0xc750000000000000000000000000000000000000000000000000000000000000c72e0000000000000000c724000000000000c71b0000c71700000000c71000000000c70a000000000000000000000000000000000000000000000000c6ee0000c6ea00000000c6e4c6e200000000000000000000c6d50000c6d0c6ce00000000000000000000000000000000c6bb0000c6b7c6b400000000c6ae0000000000000000000000000000000000000000c69600000000c690c68d0000c68900000000c68300000000000000000000c676c6730000c66f00000000c668000000000000c66000000000c65900000000c65300000000c64c00000000,
0xc859c8570000000000000000c84dc84b00000000c8450000c84100000000c83bc83900000000c8330000c82f00000000000000000000c82200000000c81c000000000000c81400000000c80e00000000c8080000000000000000c7fe000000000000c7f60000c7f200000000000000000000000000000000000000000000000000000000c7d300000000c7cdc7cb0000c7c6000000000000000000000000000000000000c7b200000000c7ac0000000000000000c7a1000000000000c7990000c79500000000c78f000000000000000000000000c7800000000000000000c776c7740000c76fc76d0000c76900000000c763c761000000000000,
0xc95b0000000000000000c951c94f0000000000000000c945000000000000c93e00000000000000000000c9320000000000000000c928c9260000000000000000c91d00000000c91700000000c911000000000000000000000000c90300000000c8fd0000c8fa00000000c8f4000000000000c8ec00000000000000000000000000000000c8da0000c8d6000000000000000000000000000000000000c8c300000000c8bd0000000000000000000000000000000000000000000000000000c8a1000000000000000000000000c89300000000000000000000c8870000c883000000000000000000000000000000000000c86f00000000c8690000000000000000,
0xca4a000000000000ca430000000000000000ca3900000000ca3400000000ca2e00000000ca29ca2700000000ca210000000000000000ca1800000000ca12000000000000ca0b00000000ca0500000000ca0000000000c9fa0000000000000000c9f1c9ef00000000000000000000c9e30000000000000000c9da00000000c9d4c9d300000000c9cd00000000c9c70000000000000000c9be00000000000000000000000000000000c9ad000000000000c9a50000c9a100000000c99c000000000000c9940000c990c98e00000000000000000000000000000000000000000000c9770000000000000000c96e00000000000000000000c962000000000000,
0xcb320000000000000000000000000000cb2400000000000000000000000000000000cb1400000000000000000000cb09000000000000cb0200000000000000000000000000000000caf20000caee00000000cae9cae700000000cae10000000000000000cad8cad70000cad300000000000000000000000000000000cac3000000000000cabb00000000000000000000000000000000000000000000000000000000caa00000000000000000ca97000000000000ca900000ca8c00000000000000000000000000000000ca7cca7a0000000000000000000000000000000000000000ca6600000000ca600000000000000000000000000000000000000000,
0xcc130000cc0f000000000000cc080000000000000000000000000000cbfb00000000000000000000cbf0cbef00000000cbe900000000cbe40000000000000000000000000000cbd7000000000000cbd00000cbcccbca0000cbc7000000000000000000000000000000000000cbb60000000000000000cbadcbab0000000000000000cba2cba10000000000000000000000000000cb93cb9100000000000000000000000000000000000000000000cb7c0000cb78000000000000000000000000cb6c0000000000000000cb6300000000cb5ecb5c0000000000000000cb53cb520000000000000000cb4900000000cb4400000000000000000000cb39cb370000,
0xcce3000000000000ccdc0000000000000000000000000000000000000000cccaccc900000000ccc400000000000000000000ccba00000000ccb500000000000000000000000000000000000000000000cca10000000000000000cc9800000000000000000000cc8e000000000000000000000000cc820000cc7f00000000000000000000cc75000000000000cc6e00000000cc6900000000000000000000cc5f0000cc5c00000000cc57000000000000cc5000000000cc4b00000000cc460000cc4200000000cc3dcc3c0000000000000000cc33cc3100000000000000000000000000000000000000000000000000000000cc1800000000,
0xcdb400000000cdaf00000000000000000000000000000000cda100000000000000000000000000000000000000000000cd8e00000000000000000000000000000000cd7fcd7e0000000000000000000000000000cd71cd6f0000000000000000cd6700000000000000000000cd5ecd5c0000000000000000cd54000000000000000000000000cd4800000000000000000000000000000000000000000000000000000000cd3000000000cd2b0000cd2800000000cd23000000000000cd1d0000000000000000cd1400000000cd0fcd0e0000cd0a000000000000000000000000ccff00000000ccfa0000000000000000ccf20000000000000000,
0xce7d0000ce7a000000000000000000000000000000000000ce6a00000000ce660000ce6200000000000000000000000000000000ce55000000000000000000000000ce4a0000ce4700000000000000000000ce3dce3c00000000ce3700000000ce320000ce2f00000000000000000000ce26ce240000000000000000ce1cce1b00000000ce160000ce13000000000000ce0d00000000ce0800000000ce030000000000000000cdfb000000000000cdf50000000000000000cdedcdec00000000cde70000cde400000000000000000000000000000000cdd6cdd400000000cdcf00000000000000000000000000000000cdc10000000000000000,
0xcf4200000000cf3d000000000000cf3700000000000000000000cf2e00000000cf2a00000000000000000000000000000000cf1c0000cf19cf180000cf1500000000cf10000000000000000000000000cf0600000000000000000000cefd00000000000000000000cef400000000ceef00000000ceeb00000000000000000000000000000000000000000000ced80000ced500000000000000000000000000000000000000000000000000000000cebfcebd0000ceba00000000000000000000ceb1000000000000000000000000cea60000cea300000000ce9f000000000000000000000000ce940000ce91000000000000ce8b0000ce8800000000ce83,
0xcfff00000000000000000000cff6000000000000cff00000cfed00000000cfe9000000000000000000000000cfdf00000000000000000000000000000000000000000000cfce00000000cfc900000000cfc50000000000000000cfbd000000000000cfb80000cfb5cfb300000000cfaf00000000000000000000cfa60000000000000000cf9f00000000cf9a000000000000000000000000cf900000000000000000000000000000000000000000cf8000000000cf7bcf7a0000000000000000000000000000cf6e00000000000000000000000000000000000000000000000000000000cf5800000000000000000000cf4fcf4e00000000000000000000cf45,
0xd0b50000d0b200000000000000000000d0a9d0a800000000d0a40000d0a100000000000000000000000000000000000000000000000000000000d08cd08b0000000000000000d083000000000000d07e00000000d07a0000000000000000d07300000000000000000000000000000000000000000000d06200000000000000000000d05900000000d055000000000000000000000000d04b0000d048d0460000d044000000000000000000000000d03a0000d03700000000d032000000000000000000000000000000000000d02400000000d0200000d01dd01c0000000000000000d014d0130000000000000000d00c00000000000000000000000000000000,
0xd16200000000d15e0000d15c000000000000d1560000d153000000000000d14e00000000d14a0000000000000000000000000000d13f00000000d13b00000000000000000000d133d1310000d12e000000000000000000000000d1250000000000000000d11ed11d0000000000000000000000000000d112000000000000d10c0000000000000000d105000000000000000000000000000000000000d0f70000d0f5d0f30000000000000000d0ec00000000d0e8000000000000d0e300000000000000000000d0da0000000000000000000000000000000000000000000000000000000000000000d0c300000000d0be000000000000000000000000,
0xd20b0000000000000000d204000000000000d1ff0000d1fd00000000d1f900000000000000000000000000000000000000000000000000000000d1e500000000d1e1000000000000000000000000000000000000d1d30000d1d1d1cf00000000000000000000d1c70000000000000000d1c1d1bf00000000d1bb0000000000000000d1b5d1b300000000000000000000d1ab0000d1a9000000000000000000000000000000000000d19b0000d19800000000000000000000000000000000d18c000000000000d18700000000d18300000000d17f0000d17c00000000d17800000000000000000000d17000000000d16c00000000d1680000,
0xd2b300000000d2af0000d2ad00000000000000000000d2a500000000d2a1000000000000d29c00000000000000000000d2940000d29200000000d28e000000000000000000000000d2850000d28200000000d27e00000000000000000000000000000000d27300000000d26f00000000000000000000d26700000000000000000000000000000000000000000000d257000000000000d2520000000000000000d24b00000000d248d24600000000000000000000d23e0000000000000000000000000000d234d2330000d23000000000d22cd22b0000000000000000000000000000000000000000000000000000d218d21700000000d2130000,
0xd3560000d354d3530000000000000000000000000000000000000000d345d3440000d341d3400000000000000000d33ad33800000000d3340000000000000000d32e00000000d32a00000000d327000000000000000000000000d31e00000000d31a0000000000000000000000000000000000000000d30c00000000d308d3070000d305000000000000000000000000d2fc0000d2f9000000000000d2f400000000000000000000000000000000d2e90000000000000000d2e2d2e10000d2de000000000000000000000000000000000000d2d20000000000000000000000000000d2c8d2c600000000000000000000d2bf00000000d2bb00000000,
0xd3f3d3f20000000000000000000000000000000000000000d3e4000000000000d3df0000000000000000d3d9d3d80000000000000000000000000000d3ce00000000000000000000d3c700000000d3c300000000000000000000d3bcd3bb00000000d3b70000d3b400000000d3b100000000000000000000d3a9000000000000000000000000d3a100000000000000000000000000000000000000000000000000000000000000000000d38b0000d388000000000000d38300000000d37f00000000000000000000d3780000000000000000d372000000000000000000000000d36900000000d36500000000000000000000d35e00000000d35a,
0xd48a00000000d48600000000000000000000000000000000d47c000000000000d4770000000000000000d471d47000000000d46c0000000000000000000000000000d46300000000d45f000000000000000000000000d4570000d45400000000000000000000d44d00000000000000000000d446d44500000000d44100000000000000000000d43a00000000d4360000d43400000000000000000000d42d00000000d429000000000000d42400000000000000000000d41d0000d41b00000000d41700000000000000000000d410d40f00000000000000000000000000000000d40400000000d4000000d3fe00000000d3fa00000000,
0xd51c00000000000000000000d51500000000000000000000000000000000d50b00000000000000000000d5040000d502000000000000d4fd00000000d4fa0000d4f7000000000000d4f30000000000000000d4edd4ec00000000d4e80000000000000000000000000000000000000000d4db000000000000d4d70000d4d400000000d4d1d4d000000000000000000000d4c80000000000000000d4c3d4c100000000d4be0000000000000000000000000000000000000000d4b1d4b00000000000000000000000000000000000000000000000000000d49fd49e00000000000000000000000000000000000000000000,
0xd5b30000000000000000d5ad000000000000000000000000d5a50000d5a3d5a20000d5a0000000000000000000000000000000000000d5940000d592d5910000000000000000000000000000000000000000000000000000d581000000000000d57d0000000000000000000000000000000000000000d57000000000000000000000d569000000000000000000000000d56100000000d55e0000d55cd55a0000000000000000d555000000000000d5500000000000000000d54ad54900000000000000000000d5420000000000000000000000000000d539d5380000d536000000000000d53100000000d52e00000000d52a0000d5280000,
0xd63f00000000d63c0000d63a00000000d63600000000000000000000d630d62f00000000000000000000000000000000d6250000d623000000000000000000000000000000000000d6180000d61500000000d61200000000d60f00000000000000000000d608000000000000d6040000d601000000000000000000000000d5fa00000000d5f600000000d5f30000d5f1000000000000d5ec0000000000000000000000000000000000000000d5e0000000000000d5db0000000000000000000000000000000000000000000000000000d5ccd5cb0000000000000000000000000000d5c200000000000000000000d5bbd5ba0000,
0xd6cf0000000000000000d6c900000000d6c6000000000000d6c200000000d6bf0000000000000000000000000000d6b6000000000000d6b20000000000000000d6acd6ab0000000000000000000000000000000000000000000000000000d69c00000000d69900000000000000000000d692d69100000000d68e0000000000000000000000000000d68500000000d682d68100000000d67e00000000d67a0000000000000000d67500000000d672000000000000000000000000000000000000000000000000000000000000d6600000000000000000d65b000000000000d6560000000000000000d65100000000000000000000000000000000d647,
0xd7580000d75600000000d753000000000000d74e0000d74c000000000000000000000000000000000000000000000000d73f0000000000000000000000000000d736000000000000000000000000000000000000d72c0000d729d7280000000000000000d723d7220000000000000000d71d00000000000000000000000000000000d71300000000000000000000d70dd70c0000d70a000000000000000000000000000000000000d6ff00000000d6fc0000d6fa00000000000000000000d6f3d6f20000000000000000d6edd6ec0000000000000000d6e6000000000000000000000000000000000000d6dc000000000000000000000000000000000000,
0xd7de0000000000000000000000000000d7d500000000d7d200000000d7cfd7ce00000000d7cb00000000000000000000d7c50000d7c3000000000000000000000000000000000000d7b90000d7b600000000d7b3000000000000000000000000d7ac00000000000000000000d7a600000000000000000000d7a000000000d79d0000000000000000d797000000000000000000000000d7900000000000000000000000000000d788d7870000000000000000000000000000000000000000d77b000000000000d7770000d77500000000d77200000000000000000000d76c00000000000000000000d765000000000000d76100000000d75e0000000000000000,
0xd84f00000000000000000000d84900000000000000000000d843d8420000000000000000000000000000d83ad8390000000000000000d834000000000000d8300000d82e000000000000000000000000000000000000d82400000000000000000000000000000000000000000000d81800000000000000000000d8120000d810000000000000000000000000000000000000d8050000d80300000000d800000000000000d7fc0000000000000000000000000000000000000000000000000000d7eed7ed0000000000000000000000000000000000000000d7e2000000000000,
0xd8d50000d8d3000000000000000000000000000000000000d8c900000000d8c60000000000000000d8c1d8c00000000000000000d8bb00000000d8b800000000000000000000d8b2d8b100000000d8ae00000000d8ab0000d8a9000000000000000000000000d8a200000000d89f00000000d89c0000000000000000d897000000000000000000000000000000000000d88d0000d88c00000000000000000000000000000000000000000000d88000000000d87dd87c0000d87a00000000d877000000000000d87300000000d87000000000d86d00000000000000000000d86700000000d8640000d862d861,
0xd9580000d956000000000000d95200000000d94f0000000000000000d94bd94a0000000000000000d945d94400000000000000000000d93e0000000000000000000000000000d936000000000000d93200000000d9300000000000000000000000000000000000000000000000000000000000000000d91fd91e0000d91c000000000000d91800000000d91500000000000000000000000000000000000000000000d90a00000000d9070000d905d90400000000d9010000d8ff00000000000000000000000000000000000000000000d8f3d8f20000000000000000000000000000000000000000d8e700000000d8e4d8e40000d8e200000000,
0xd9d4d9d300000000000000000000d9cd0000000000000000d9c900000000d9c6000000000000d9c200000000d9bf00000000d9bc0000d9ba000000000000d9b700000000d9b40000000000000000000000000000d9ac00000000d9a9000000000000000000000000d9a30000d9a100000000000000000000d99b000000000000d9970000d995000000000000d9920000000000000000d98d00000000000000000000d987d9860000d984000000000000000000000000000000000000000000000000d9780000d976000000000000000000000000d96f00000000d96c0000000000000000000000000000000000000000d96200000000000000000000d95c,
0xda4c000000000000da490000000000000000da4400000000000000000000000000000000da3c00000000da39000000000000000000000000da320000da3100000000000000000000000000000000da28000000000000da240000000000000000da2000000000da1d000000000000da1900000000000000000000000000000000da1100000000000000000000da0b00000000da0800000000da0600000000da030000da0100000000000000000000000000000000d9f900000000d9f6d9f50000000000000000d9f000000000000000000000d9eb00000000d9e800000000d9e5000000000000d9e10000000000000000000000000000d9da00000000d9d70000,
0xdabf00000000dabc00000000dab90000dab700000000000000000000000000000000000000000000daacdaac0000daaadaa900000000000000000000000000000000daa10000da9f00000000da9c00000000da99000000000000da9600000000da9300000000000000000000da8d00000000000000000000000000000000da850000da83da8300000000da800000da7e000000000000da7a00000000da780000da7600000000000000000000000000000000000000000000000000000000000000000000da6500000000000000000000da6000000000000000000000da5a00000000da57da5600000000000000000000da510000000000000000,
0xdb3300000000000000000000db2e00000000db2b00000000000000000000000000000000000000000000db20000000000000db1d0000000000000000db18000000000000db1500000000000000000000db100000000000000000db0bdb0a00000000000000000000000000000000000000000000000000000000dafd0000dafb00000000daf800000000daf6000000000000daf20000daf0000000000000daed0000daeb000000000000000000000000000000000000dae200000000dadf00000000000000000000dada00000000dad70000dad500000000dad200000000000000000000000000000000000000000000000000000000dac5000000000000,
0xdba5000000000000000000000000db9f0000000000000000000000000000db98000000000000000000000000db910000000000000000db8d000000000000000000000000db8700000000000000000000db820000000000000000db7d000000000000db7a00000000db7700000000db7500000000db720000000000000000db6d000000000000000000000000000000000000db650000db6300000000db6000000000000000000000db5bdb5a0000000000000000000000000000db53000000000000000000000000db4d0000000000000000000000000000000000000000000000000000db40db4000000000db3d0000db3b000000000000000000000000db35,
0xdc0c000000000000dc090000000000000000dc05000000000000dc0100000000000000000000000000000000dbf90000dbf8dbf700000000dbf40000000000000000000000000000000000000000dbeb00000000dbe8dbe70000000000000000dbe3dbe200000000000000000000dbdd0000dbdbdbda0000dbd900000000dbd6dbd50000000000000000dbd1000000000000000000000000000000000000dbc80000000000000000000000000000dbc100000000dbbf000000000000dbbb00000000dbb90000000000000000000000000000dbb200000000dbaf000000000000000000000000dba90000000000000000,
0xdc7c000000000000000000000000dc7600000000dc7400000000000000000000000000000000dc6c0000dc6b00000000000000000000000000000000dc63dc620000000000000000dc5edc5d00000000000000000000000000000000000000000000000000000000dc500000dc4f00000000000000000000000000000000000000000000000000000000dc42dc410000000000000000dc3d000000000000dc3900000000dc370000dc35dc3400000000000000000000000000000000dc2d0000dc2bdc2a0000dc28000000000000000000000000dc2200000000000000000000000000000000dc1b0000000000000000dc17dc1600000000,
0xdce70000dce5dce400000000000000000000000000000000dcdd0000000000000000dcd900000000000000000000dcd400000000000000000000000000000000000000000000000000000000dcc7dcc600000000dcc40000000000000000000000000000000000000000dcbb000000000000000000000000dcb50000000000000000dcb1000000000000000000000000000000000000dca90000dca7000000000000000000000000dca100000000dc9f0000dc9d00000000dc9a00000000000000000000000000000000000000000000000000000000000000000000dc8b000000000000000000000000000000000000dc830000dc81dc80,
0xdd530000000000000000000000000000000000000000000000000000dd47dd460000dd4500000000dd42dd4200000000dd3f00000000dd3d0000dd3b000000000000000000000000dd350000000000000000000000000000dd2f000000000000000000000000dd290000000000000000dd2500000000000000000000000000000000dd1e00000000000000000000dd19dd180000000000000000dd1400000000dd11000000000000dd0e0000dd0d000000000000dd090000dd0800000000dd0500000000000000000000dd00dcff00000000000000000000000000000000dcf80000000000000000000000000000000000000000dcef00000000dcec00000000,
0xddb800000000000000000000ddb30000ddb100000000ddaf000000000000ddac0000000000000000000000000000dda5000000000000000000000000dda00000dd9e000000000000dd9b0000dd99000000000000dd9600000000dd9400000000dd9100000000dd8f0000dd8d00000000dd8b000000000000dd8800000000dd850000dd84000000000000000000000000dd7e0000000000000000000000000000dd78000000000000000000000000dd7200000000000000000000dd6d0000dd6c000000000000000000000000dd6600000000dd640000dd62dd6100000000dd5f0000000000000000000000000000000000000000000000000000dd53,
0xde1e0000000000000000de1a000000000000de1700000000de140000de1300000000000000000000de0e000000000000de0b0000000000000000000000000000000000000000de02000000000000000000000000ddfd0000ddfb00000000000000000000000000000000000000000000000000000000ddef000000000000000000000000ddea00000000000000000000dde500000000dde30000dde1000000000000ddde0000000000000000ddda00000000ddd8000000000000000000000000000000000000000000000000ddcd00000000ddcb0000ddc9000000000000ddc60000000000000000ddc2ddc10000000000000000000000000000ddbb0000,
0xde820000000000000000de7e00000000000000000000000000000000de77de760000000000000000de7200000000de7000000000de6e000000000000de6b0000000000000000de67de660000000000000000de6200000000de60de5f00000000de5d0000de5b00000000000000000000000000000000de54000000000000de5100000000de4f0000000000000000de4b00000000000000000000000000000000de4400000000de4200000000de3f000000000000000000000000de3a00000000000000000000de3500000000000000000000de300000000000000000de2cde2c00000000de290000000000000000de25000000000000000000000000de200000,
0xdee000000000dede00000000000000000000000000000000ded7ded700000000000000000000ded20000000000000000dece000000000000decb0000000000000000dec7000000000000000000000000dec20000000000000000000000000000debc000000000000000000000000deb70000deb5000000000000000000000000000000000000dead00000000deab00000000dea90000000000000000dea5000000000000dea20000dea000000000000000000000de9c000000000000000000000000de9600000000000000000000de920000000000000000de8e000000000000de8b00000000de890000de8700000000000000000000de83,
0xdf3f00000000000000000000000000000000000000000000000000000000000000000000df3200000000df2f000000000000df2c00000000df2a00000000df2800000000df260000df24000000000000000000000000df1f00000000df1d00000000df1a00000000000000000000df160000000000000000df12df110000df10df0f0000df0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000defd0000defc000000000000def90000def700000000def500000000000000000000def0def00000deeedeed00000000000000000000dee90000000000000000dee50000,
0xdfa20000000000000000000000000000df9c000000000000df9900000000df9700000000df950000df93000000000000000000000000df8e0000df8ddf8c0000df8bdf8a0000df8800000000000000000000000000000000000000000000df80000000000000000000000000000000000000000000000000df7600000000df740000000000000000df7000000000000000000000000000000000df69df6900000000000000000000df640000000000000000000000000000000000000000df5c000000000000000000000000df570000df5500000000df5300000000df5100000000df4f00000000000000000000df4adf4900000000df470000df4600000000,
0xdffe00000000000000000000dffa00000000dff8dff700000000000000000000dff30000000000000000dfef00000000dfed000000000000000000000000dfe800000000000000000000000000000000dfe10000000000000000000000000000000000000000000000000000dfd700000000dfd5000000000000000000000000dfd00000dfcf00000000000000000000000000000000dfc8dfc700000000dfc500000000dfc300000000000000000000000000000000000000000000dfba0000dfb9dfb80000dfb700000000000000000000000000000000000000000000000000000000000000000000000000000000dfa7dfa600000000000000000000,
0xe059e05800000000000000000000e05400000000000000000000e04f0000e04e00000000000000000000000000000000000000000000000000000000e04300000000e04100000000e03f000000000000e03c00000000e03a00000000000000000000000000000000e0340000000000000000e030000000000000000000000000000000000000000000000000e02700000000e02500000000e0220000e02100000000000000000000000000000000000000000000e018e0180000e016000000000000000000000000e01100000000e00f00000000e00d0000e00b00000000e0090000000000000000000000000000000000000000000000000000,
0xe0b300000000e0b10000e0af000000000000e0ad0000000000000000000000000000000000000000000000000000e0a300000000000000000000e09fe09e00000000e09c00000000000000000000e09800000000000000000000000000000000000000000000e08f00000000000000000000000000000000000000000000e0870000e08500000000000000000000e08100000000e07f00000000000000000000e07b000000000000000000000000000000000000000000000000e0710000e07000000000e06ee06d00000000000000000000000000000000e06700000000000000000000e0630000e06100000000e05fe05e0000000000000000,
0xe109000000000000000000000000e10400000000e1020000000000000000e0ff000000000000e0fc00000000e0fa0000000000000000000000000000e0f400000000000000000000000000000000000000000000e0ec00000000e0ea00000000e0e8000000000000e0e50000e0e4e0e300000000e0e10000000000000000e0dd00000000000000000000000000000000e0d700000000e0d500000000e0d3e0d20000000000000000000000000000e0cd000000000000000000000000000000000000e0c600000000e0c400000000e0c20000e0c000000000e0be00000000000000000000000000000000e0b8e0b700000000,
0xe163000000000000e1610000e15fe15f0000e15d00000000e15b00000000000000000000000000000000e155000000000000e1520000000000000000e14f000000000000e14c00000000e14a00000000e1480000e14700000000000000000000000000000000e14100000000e13fe13e0000000000000000000000000000000000000000000000000000000000000000e13200000000000000000000000000000000e12c000000000000e1290000000000000000000000000000000000000000e122e1210000e12000000000000000000000e11ce11b00000000e1190000000000000000000000000000e113000000000000e111000000000000,
0xe1bae1ba00000000000000000000000000000000000000000000000000000000e1b00000e1ae000000000000000000000000e1aa0000000000000000e1a6e1a60000000000000000000000000000e1a0e1a000000000e19d0000e19c00000000000000000000000000000000e19600000000000000000000e192000000000000000000000000000000000000e18b0000000000000000e18800000000000000000000e18400000000e182e18100000000e17f00000000e17d00000000e17b0000e17a00000000000000000000000000000000e17400000000e17200000000000000000000e16e00000000000000000000e169e1690000000000000000,
0xe20ee20d00000000e20b00000000000000000000e2070000000000000000e20400000000000000000000000000000000e1fe00000000000000000000e1fa00000000000000000000e1f6e1f60000000000000000e1f2000000000000000000000000000000000000e1ec0000000000000000000000000000e1e6e1e600000000e1e40000000000000000000000000000000000000000e1dc00000000000000000000e1d8e1d80000000000000000e1d4000000000000e1d20000000000000000000000000000e1cc00000000e1ca00000000000000000000000000000000000000000000e1c2e1c200000000000000000000e1be00000000,
0xe263000000000000000000000000000000000000e25c00000000e25a0000000000000000e257e2560000e25500000000e253e2520000000000000000000000000000000000000000e24b000000000000e24900000000000000000000e2450000000000000000000000000000e23fe23f0000000000000000e23be23b0000e239e2390000000000000000000000000000000000000000000000000000e23000000000000000000000000000000000000000000000e228e22700000000e2250000e22400000000e22200000000000000000000e21ee21d00000000000000000000000000000000e2170000000000000000e21400000000e212e211,
0xe2b6000000000000000000000000e2b100000000000000000000e2ae0000e2ac00000000000000000000000000000000e2a6000000000000e2a40000e2a3000000000000000000000000e29e00000000000000000000e29a00000000000000000000e2960000000000000000000000000000e291e2910000e28f00000000e28d00000000000000000000e289e28900000000000000000000000000000000e28300000000000000000000e27f0000e27ee27d00000000000000000000000000000000e2770000e27600000000e27400000000e27200000000e27000000000000000000000e26c000000000000e26a0000000000000000e26600000000,
0xe306000000000000e3040000000000000000e30000000000000000000000000000000000000000000000e2f9000000000000000000000000000000000000e2f300000000000000000000000000000000000000000000e2eb00000000e2e90000e2e800000000000000000000000000000000000000000000000000000000e2de00000000000000000000e2dae2da0000000000000000000000000000e2d5e2d40000e2d3000000000000000000000000e2ce0000000000000000e2cb00000000000000000000e2c7000000000000000000000000000000000000e2c10000e2c000000000e2be000000000000e2bb0000e2ba00000000e2b8,
0xe352e3510000e350e34f00000000000000000000e34b00000000000000000000000000000000000000000000000000000000e3420000000000000000e33f000000000000000000000000000000000000e33900000000000000000000000000000000000000000000000000000000000000000000e32d00000000e32b0000e32a00000000e328000000000000000000000000e3240000000000000000000000000000e31f000000000000e31c00000000e31a00000000000000000000e31700000000000000000000e31300000000e31100000000000000000000e30d0000000000000000e30a0000,
0xe3a4e3a300000000000000000000000000000000e39d00000000e39b0000000000000000000000000000e397e39600000000000000000000000000000000e3900000000000000000000000000000000000000000000000000000000000000000e38600000000e384e38300000000e3820000e38000000000000000000000000000000000e37b000000000000000000000000e37600000000e37400000000000000000000000000000000e36f0000e36e000000000000e36b0000000000000000000000000000000000000000e36400000000e362000000000000000000000000e35e00000000000000000000e35a0000,
0xe3f400000000e3f2000000000000e3f00000e3efe3ee0000e3ede3ec0000e3eb000000000000000000000000e3e700000000000000000000e3e30000e3e200000000e3e0e3e000000000e3de0000000000000000000000000000000000000000000000000000000000000000000000000000e3d2000000000000000000000000e3cd0000000000000000e3ca000000000000e3c800000000000000000000e3c40000000000000000000000000000e3bf00000000e3bd000000000000e3bb0000000000000000e3b800000000000000000000e3b400000000e3b200000000000000000000e3af00000000e3ade3ac0000e3ab000000000000,
0xe4430000000000000000e440e4400000000000000000e43d00000000e43b000000000000000000000000000000000000e4350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e42500000000e42300000000e422000000000000000000000000e41d00000000e41c00000000e41a00000000000000000000e41600000000e4140000000000000000e411e4110000000000000000e40e00000000000000000000000000000000000000000000e40600000000e40500000000000000000000e40100000000e3ff00000000e3fd00000000e3fce3fb00000000e3f900000000e3f7,
0xe48fe48e00000000000000000000e48b00000000000000000000e4870000000000000000e484000000000000e48200000000e4800000000000000000000000000000000000000000e47ae4790000000000000000000000000000000000000000e47300000000e471000000000000e46e0000000000000000e46be46b0000000000000000000000000000000000000000e46400000000e46200000000000000000000e45f000000000000e45c0000000000000000000000000000e458000000000000000000000000e4540000e45200000000e451e45000000000000000000000e44c00000000000000000000e4490000000000000000e44600000000,
0xe4da00000000000000000000000000000000e4d500000000000000000000000000000000e4d000000000e4ce0000e4cd00000000000000000000e4c900000000000000000000e4c6e4c50000e4c4000000000000000000000000e4c000000000e4be00000000e4bc0000e4bb00000000e4ba00000000e4b800000000000000000000e4b400000000000000000000000000000000e4af000000000000e4ad00000000000000000000e4a90000e4a800000000000000000000000000000000e4a300000000e4a1e4a00000000000000000e49d000000000000000000000000e4990000e498e49700000000000000000000e49400000000e49200000000,
0xe526e5250000000000000000000000000000000000000000000000000000000000000000e51be51b0000000000000000e518000000000000000000000000000000000000e5120000e511000000000000e50f00000000e50d0000e50c000000000000000000000000000000000000e5060000000000000000e503e5030000e50100000000e50000000000e4fe000000000000e4fc00000000e4fa0000e4f9000000000000000000000000000000000000000000000000e4f10000000000000000e4ee00000000000000000000000000000000e4e9000000000000e4e700000000000000000000e4e30000000000000000000000000000e4dee4de000000000000,
0xe56e00000000000000000000e56be56a0000000000000000e567000000000000000000000000e56300000000000000000000e56000000000000000000000000000000000e55b0000000000000000000000000000000000000000e554e55400000000000000000000e5500000000000000000000000000000e54c00000000000000000000e54800000000e54700000000000000000000000000000000000000000000000000000000e53e00000000000000000000e53be53a00000000e5380000000000000000e53500000000000000000000e53200000000000000000000e52ee52e00000000000000000000000000000000000000000000e5270000,
0xe5b5e5b500000000000000000000000000000000e5b00000e5af00000000000000000000e5ab000000000000e5a90000000000000000e5a6000000000000e5a400000000000000000000000000000000e59f0000e59ee59d0000000000000000e59a000000000000e59800000000e5960000000000000000000000000000e592000000000000e5900000000000000000000000000000000000000000000000000000000000000000000000000000e584e58400000000000000000000000000000000e57f0000000000000000000000000000e57ae57900000000000000000000e57600000000e5740000e573e5730000e572000000000000,
0xe5ff000000000000000000000000000000000000e5fa00000000e5f80000000000000000e5f500000000000000000000000000000000e5f0e5f00000e5ef000000000000e5ec0000000000000000e5ea00000000e5e800000000e5e6000000000000e5e400000000e5e20000e5e100000000000000000000000000000000e5dc000000000000000000000000e5d800000000e5d700000000000000000000e5d30000000000000000000000000000000000000000e5cd00000000e5cbe5cb0000000000000000000000000000000000000000000000000000e5c3000000000000e5c10000e5c0e5bf0000e5bee5bd0000000000000000e5bb0000000000000000,
0xe6460000e64500000000e643e6430000e64200000000e640000000000000000000000000e63c0000000000000000000000000000000000000000000000000000000000000000e633000000000000000000000000e62f00000000000000000000e62c00000000e62a0000e62900000000e627000000000000e6250000e624e62300000000000000000000000000000000000000000000000000000000e61b00000000e61900000000000000000000000000000000e6140000e613e6130000e61200000000000000000000000000000000000000000000000000000000e60900000000e608000000000000e6050000000000000000000000000000000000000000,
0xe68c00000000e68a00000000000000000000e687e6860000000000000000e683000000000000000000000000e68000000000000000000000e67c00000000000000000000000000000000e6770000000000000000e67500000000000000000000e67100000000000000000000e66ee66e00000000000000000000000000000000000000000000000000000000e6650000e664e6640000000000000000e661e6600000000000000000e65ee65d0000000000000000e65a000000000000e65800000000e6570000e656e6550000000000000000000000000000000000000000000000000000e64d00000000e64ce64b0000e64a000000000000000000000000,
0xe6d10000000000000000e6ce00000000e6cc00000000e6cb000000000000000000000000e6c70000000000000000000000000000e6c300000000000000000000000000000000e6be00000000e6bc000000000000e6ba00000000000000000000000000000000e6b500000000000000000000000000000000e6b000000000000000000000e6ad0000000000000000e6aa000000000000e6a80000e6a7000000000000e6a50000000000000000e6a2e6a200000000000000000000000000000000e69d0000e69c000000000000000000000000e6980000e69700000000000000000000e694000000000000000000000000e69000000000e68e000000000000,
0xe71600000000000000000000e71200000000000000000000e70f00000000000000000000000000000000e70a00000000000000000000000000000000000000000000000000000000000000000000e7010000e70000000000000000000000000000000000e6fb00000000000000000000e6f8e6f70000e6f600000000e6f5000000000000000000000000e6f10000e6f000000000e6ee00000000000000000000e6ebe6ea0000000000000000000000000000e6e6e6e600000000000000000000e6e200000000e6e100000000e6df0000e6de00000000000000000000e6db00000000000000000000e6d8e6d700000000e6d60000e6d400000000000000000000,
0xe7550000000000000000e75200000000000000000000000000000000e74ee74d00000000000000000000e74a0000000000000000000000000000e74600000000e74400000000e742000000000000e74000000000000000000000000000000000000000000000e73a00000000000000000000e73700000000e7350000000000000000e73300000000000000000000e72fe72f00000000000000000000000000000000e72a00000000e72900000000000000000000000000000000000000000000000000000000000000000000e71f0000e71e00000000000000000000e71b000000000000e7190000e718e7170000e716,
0xe79c00000000e79a000000000000e79800000000000000000000000000000000e7940000000000000000e791e79000000000000000000000e78d00000000e78c0000e78b000000000000e7890000000000000000e786e78500000000e78400000000000000000000e7810000000000000000e77e00000000000000000000000000000000e77a000000000000e7770000e776e7760000000000000000000000000000e772e77100000000e7700000000000000000000000000000000000000000000000000000000000000000000000000000e765e7650000e76400000000000000000000000000000000e75f00000000e75de75d0000000000000000e75a0000,
0xe7de0000000000000000e7dbe7db00000000e7d90000e7d800000000e7d7000000000000e7d50000000000000000e7d2000000000000000000000000000000000000e7cd0000000000000000e7cae7ca00000000000000000000000000000000e7c500000000e7c40000000000000000000000000000e7c0000000000000000000000000e7bc00000000e7ba00000000000000000000000000000000000000000000e7b400000000e7b30000000000000000e7b0e7b000000000e7ae00000000000000000000000000000000000000000000000000000000000000000000e7a500000000e7a30000e7a2000000000000000000000000000000000000e79d0000,
0xe81fe81e00000000000000000000e81b0000000000000000e81900000000000000000000000000000000e81400000000000000000000000000000000000000000000e80e00000000000000000000000000000000e80900000000e808e8070000e806000000000000e8040000000000000000000000000000e80000000000e7ff000000000000e7fd0000000000000000000000000000e7f800000000000000000000e7f5000000000000000000000000e7f200000000000000000000000000000000e7ed00000000000000000000e7ea00000000e7e90000000000000000e7e6000000000000e7e40000e7e3e7e20000e7e100000000000000000000e7de,
0xe85f0000000000000000e85de85c00000000e85b0000000000000000000000000000000000000000e85500000000000000000000e85200000000000000000000000000000000000000000000e84c000000000000000000000000e84900000000000000000000e8460000000000000000000000000000e842000000000000000000000000e83e00000000000000000000000000000000e8390000000000000000000000000000000000000000000000000000e832e83200000000000000000000e82f00000000000000000000000000000000e82a00000000e82900000000e82700000000e8260000000000000000e823000000000000000000000000e820,
0xe89e00000000000000000000e89b0000000000000000000000000000e89700000000e89600000000e894000000000000e89200000000e8910000e890e88f0000000000000000000000000000000000000000e88a00000000000000000000000000000000000000000000000000000000e882e8820000000000000000e87f00000000e87ee87d00000000e87c00000000000000000000000000000000000000000000000000000000e8740000e873e8730000e872000000000000000000000000e86e00000000e86d0000e86c00000000e86a00000000000000000000e867000000000000000000000000e8640000e863e8620000e86100000000,
0xe8de00000000000000000000e8db00000000e8da000000000000000000000000e8d600000000e8d50000e8d400000000000000000000e8d100000000e8d0000000000000e8ce00000000000000000000e8cb0000e8ca00000000e8c8000000000000000000000000e8c50000000000000000000000000000000000000000000000000000e8be00000000000000000000e8bb00000000e8b9e8b90000000000000000e8b600000000e8b500000000e8b3000000000000e8b100000000e8b00000e8af00000000000000000000e8ac00000000000000000000000000000000000000000000e8a6e8a60000e8a5000000000000e8a300000000e8a100000000,
0xe91d00000000000000000000000000000000000000000000000000000000000000000000e91400000000000000000000000000000000000000000000000000000000e90d0000e90c000000000000e90a0000000000000000e90700000000e906000000000000000000000000000000000000e90100000000e9000000000000000000000000000000e8fce8fb0000000000000000e8f900000000000000000000000000000000e8f4000000000000000000000000e8f10000e8f000000000000000000000e8ed000000000000e8eb0000e8eae8ea0000e8e900000000e8e700000000e8e6000000000000e8e400000000e8e200000000e8e1000000000000,
0xe95a000000000000000000000000000000000000e9550000e955000000000000000000000000e95100000000e9500000000000000000e94d000000000000e94b0000000000000000e94900000000000000000000000000000000e945000000000000e9430000e942000000000000000000000000000000000000000000000000e93b0000e93a00000000000000000000000000000000e936e93600000000e93400000000e9330000000000000000000000000000e92f00000000000000000000e92c00000000e92ae92a00000000000000000000e9270000000000000000000000000000000000000000e922000000000000e9200000000000000000,
0xe99600000000000000000000e9930000000000000000e99100000000e98f00000000000000000000e98d000000000000000000000000e9890000e988000000000000000000000000e9850000000000000000000000000000e98100000000000000000000000000000000000000000000e97b00000000000000000000e97900000000e977000000000000e97500000000e97400000000e97200000000000000000000e96f0000000000000000000000000000000000000000000000000000e969000000000000e96700000000000000000000e96400000000000000000000000000000000e96000000000000000000000000000000000,
0xe9d5000000000000000000000000e9d20000000000000000000000000000e9ce000000000000000000000000000000000000e9c90000e9c8e9c800000000000000000000000000000000e9c400000000000000000000000000000000000000000000e9be0000000000000000e9bce9bb00000000e9ba0000e9b9000000000000000000000000e9b50000000000000000e9b3000000000000000000000000000000000000e9ae0000e9ade9ad0000000000000000e9ab00000000000000000000000000000000e9a600000000000000000000e9a300000000000000000000000000000000e99f000000000000e99d0000e99c00000000e99b0000000000000000,
0xea110000ea1000000000000000000000000000000000ea0c00000000000000000000ea09ea090000ea08ea070000000000000000000000000000000000000000000000000000000000000000000000000000e9fe000000000000e9fc00000000e9fb0000e9fa00000000e9f8000000000000e9f60000000000000000e9f400000000000000000000000000000000000000000000000000000000e9ed00000000e9ec00000000000000000000e9e9e9e800000000e9e70000000000000000e9e500000000e9e3000000000000000000000000000000000000e9df00000000e9dd0000e9dc00000000e9db000000000000000000000000e9d70000000000000000,
0xea4a00000000ea490000ea48ea470000000000000000000000000000ea44000000000000000000000000000000000000ea3f0000ea3e000000000000000000000000ea3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea2fea2e00000000ea2d00000000ea2c0000ea2b00000000ea29000000000000ea270000000000000000000000000000ea2400000000000000000000ea21ea2000000000000000000000000000000000ea1c00000000000000000000000000000000ea1800000000ea170000000000000000ea14000000000000ea1300000000,
0xea86ea8500000000ea840000000000000000000000000000000000000000ea7f00000000000000000000000000000000ea7bea7a00000000ea790000000000000000000000000000000000000000ea74000000000000ea720000ea7100000000000000000000ea6f00000000ea6d000000000000ea6b0000000000000000000000000000ea68000000000000000000000000ea640000000000000000ea62000000000000000000000000ea5f00000000ea5e00000000ea5c0000000000000000ea5a000000000000000000000000ea570000ea5600000000ea5400000000000000000000ea5200000000000000000000ea4f00000000ea4dea4d,
0xeac20000eac1000000000000eabf0000000000000000000000000000eabb00000000000000000000000000000000000000000000000000000000eab400000000000000000000eab200000000000000000000eaaf000000000000eaad0000eaac000000000000000000000000eaa90000eaa8eaa80000000000000000000000000000eaa400000000000000000000eaa100000000000000000000000000000000ea9d000000000000ea9b0000ea9a00000000ea99ea9900000000000000000000ea9600000000ea950000000000000000ea92000000000000000000000000ea8f0000000000000000000000000000ea8b00000000ea8a00000000000000000000,
0xeaf90000000000000000eaf7000000000000eaf500000000000000000000000000000000eaf10000eaf0000000000000eaee00000000000000000000eaeb0000eaeb000000000000000000000000000000000000000000000000eae50000eae4eae30000000000000000eae1eae100000000000000000000eade0000000000000000eadc00000000000000000000000000000000ead800000000ead6000000000000000000000000ead300000000ead200000000ead000000000eacf0000000000000000eacd000000000000eacb00000000000000000000eac80000000000000000000000000000000000000000eac300000000eac2,
0xeb2f00000000eb2d00000000000000000000000000000000eb2900000000000000000000eb270000eb2600000000000000000000000000000000eb22000000000000000000000000000000000000000000000000eb1c00000000000000000000eb190000eb18000000000000eb160000000000000000eb14000000000000000000000000000000000000eb100000000000000000eb0e00000000000000000000eb0b00000000eb0a000000000000eb0800000000eb060000000000000000eb04000000000000eb0200000000eb0100000000eb000000000000000000000000000000eafc0000,
0xeb6d0000000000000000000000000000eb69eb6900000000000000000000eb660000000000000000eb6400000000eb6300000000000000000000eb60000000000000eb5e00000000000000000000eb5c00000000000000000000000000000000eb5800000000eb5600000000000000000000000000000000eb520000000000000000000000000000000000000000eb4e00000000eb4ceb4c00000000eb4a00000000eb490000eb48eb480000000000000000eb46eb4500000000eb4400000000eb420000eb42eb4100000000000000000000eb3e0000000000000000000000000000000000000000eb3a00000000eb38000000000000eb3600000000eb350000,
0xeba300000000000000000000000000000000eb9feb9f0000eb9e00000000000000000000eb9b000000000000000000000000eb980000eb9700000000eb9600000000eb95eb940000000000000000000000000000eb9100000000000000000000eb8e000000000000000000000000eb8b00000000eb8a00000000000000000000000000000000eb8600000000eb8500000000eb830000000000000000000000000000000000000000eb7e00000000eb7deb7d0000eb7c000000000000000000000000000000000000eb7700000000eb7600000000000000000000000000000000eb720000000000000000eb70eb6f0000000000000000eb6d,
0xebd700000000ebd600000000000000000000000000000000000000000000ebd1000000000000ebcf00000000000000000000000000000000000000000000000000000000ebc80000000000000000000000000000ebc5ebc50000ebc400000000ebc200000000000000000000ebc000000000ebbe00000000000000000000ebbcebbb0000000000000000000000000000000000000000000000000000ebb5000000000000000000000000ebb200000000ebb100000000000000000000ebae00000000000000000000000000000000000000000000000000000000000000000000eba7000000000000,
0xec130000000000000000000000000000ec10000000000000000000000000ec0d00000000ec0c0000000000000000000000000000000000000000000000000000ec06ec0500000000000000000000000000000000000000000000000000000000ebff0000000000000000ebfdebfc0000000000000000ebfaebfa00000000000000000000000000000000ebf60000000000000000000000000000000000000000ebf100000000ebf0ebef0000000000000000000000000000000000000000ebeb000000000000ebe900000000000000000000ebe600000000ebe50000ebe400000000000000000000000000000000ebe0ebe00000000000000000ebde00000000,
0xec49000000000000ec480000000000000000ec46000000000000000000000000000000000000000000000000000000000000ec3f0000ec3e000000000000000000000000000000000000ec3a0000ec3900000000ec38000000000000ec3600000000ec350000ec3400000000ec32ec3200000000000000000000ec2f00000000ec2e00000000ec2d0000ec2c00000000000000000000ec29ec2900000000ec280000ec27ec270000ec26000000000000000000000000000000000000000000000000000000000000ec1f0000ec1e00000000ec1dec1c0000000000000000000000000000ec19000000000000000000000000000000000000ec1500000000,
0xec7e0000000000000000000000000000000000000000000000000000ec7800000000000000000000ec76ec750000000000000000ec73ec730000000000000000ec7100000000ec6f00000000000000000000ec6d00000000000000000000ec6a00000000ec69000000000000000000000000000000000000ec650000ec64000000000000ec6200000000000000000000000000000000ec5e0000ec5e000000000000000000000000ec5b0000000000000000000000000000ec5700000000ec56000000000000ec5400000000ec530000ec52ec520000000000000000000000000000000000000000ec4dec4d000000000000000000000000,
0xecb4ecb400000000ecb30000000000000000ecb100000000ecaf00000000000000000000000000000000000000000000000000000000000000000000eca8eca700000000000000000000000000000000000000000000000000000000eca10000000000000000ec9fec9f0000000000000000ec9d000000000000ec9b00000000ec9a0000ec99ec9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ec8e0000000000000000ec8c000000000000ec8b0000000000000000ec8900000000000000000000000000000000ec85ec8400000000000000000000000000000000ec810000,
0xecea00000000ece9ece80000ece7000000000000ece600000000ece400000000000000000000ece20000ece100000000ece0ecdf00000000000000000000ecdd0000ecdc00000000ecdb00000000ecda00000000000000000000ecd700000000ecd6ecd600000000000000000000ecd30000000000000000ecd1ecd100000000eccf0000eccf000000000000000000000000000000000000ecca0000ecca000000000000000000000000ecc700000000ecc50000000000000000000000000000ecc2000000000000000000000000ecbf0000000000000000000000000000ecbc000000000000ecba00000000ecb90000ecb8000000000000000000000000,
0xed1f00000000ed1e00000000000000000000ed1b000000000000ed190000000000000000000000000000000000000000ed15000000000000ed130000ed12000000000000ed110000000000000000000000000000ed0e00000000ed0c000000000000000000000000000000000000ed080000ed0700000000ed06000000000000000000000000ed030000ed0200000000000000000000000000000000ecff00000000000000000000ecfc00000000ecfbecfb0000000000000000000000000000000000000000ecf600000000ecf500000000000000000000ecf2000000000000ecf100000000ecf00000000000000000ecee0000000000000000000000000000,
0xed5200000000ed5100000000ed50000000000000000000000000ed4d00000000ed4c0000000000000000ed4900000000ed48ed4800000000ed470000000000000000000000000000000000000000ed4200000000000000000000000000000000000000000000ed3d000000000000000000000000ed3a0000ed3a000000000000000000000000000000000000000000000000ed3400000000ed330000ed32ed320000ed31000000000000ed2f00000000000000000000000000000000000000000000000000000000ed2900000000000000000000000000000000ed2600000000000000000000ed230000000000000000000000000000ed2000000000,
0xed86000000000000ed8400000000ed8300000000000000000000ed810000000000000000ed7fed7e0000000000000000ed7ced7c0000ed7b000000000000000000000000000000000000ed770000000000000000000000000000ed74000000000000ed7200000000ed7100000000ed700000000000000000000000000000ed6d000000000000ed6b00000000ed6a0000000000000000ed6800000000000000000000000000000000ed6400000000000000000000000000000000ed61000000000000ed5f00000000000000000000ed5d0000000000000000ed5b00000000000000000000ed58ed5800000000ed560000000000000000ed54000000000000,
0xedb700000000000000000000edb5edb400000000edb30000000000000000000000000000000000000000edaf000000000000edad0000edac00000000000000000000000000000000eda900000000000000000000eda600000000000000000000eda400000000eda3000000000000eda10000eda0eda000000000000000000000000000000000000000000000000000000000ed9a00000000ed990000ed98000000000000000000000000000000000000000000000000ed9300000000000000000000000000000000ed8f0000000000000000ed8d000000000000000000000000000000000000ed890000000000000000ed870000,
0xedec000000000000000000000000000000000000ede800000000ede60000ede600000000000000000000000000000000000000000000000000000000000000000000eddeedde00000000eddd00000000eddc0000eddb00000000000000000000edd9000000000000000000000000edd60000edd5000000000000000000000000edd20000000000000000000000000000edcf000000000000000000000000edcc0000000000000000000000000000000000000000000000000000edc7edc600000000edc500000000000000000000edc300000000000000000000000000000000edbf00000000edbe0000000000000000000000000000000000000000,
0xee1e00000000ee1d0000000000000000ee1b00000000ee1a00000000000000000000ee17000000000000ee160000000000000000000000000000000000000000ee11ee110000ee10000000000000000000000000ee0d00000000ee0c0000ee0b00000000ee0a00000000ee0900000000ee08ee0700000000000000000000000000000000ee0400000000000000000000ee0200000000000000000000edff00000000000000000000000000000000edfc0000000000000000000000000000edf9edf80000000000000000000000000000000000000000edf400000000edf300000000000000000000000000000000000000000000edee000000000000,
0xee4e00000000000000000000000000000000ee4a0000ee4900000000000000000000000000000000000000000000ee4500000000000000000000ee42ee420000000000000000000000000000000000000000ee3e000000000000000000000000000000000000ee3a00000000ee3900000000000000000000000000000000ee350000ee3400000000ee3300000000ee32000000000000000000000000ee2f0000000000000000000000000000000000000000ee2bee2b0000000000000000ee2900000000ee2800000000000000000000ee2500000000000000000000000000000000ee2200000000000000000000ee1f0000,
0xee8100000000ee800000ee7f00000000ee7e000000000000ee7c00000000000000000000ee7a00000000ee790000000000000000ee7700000000000000000000ee7400000000ee7300000000ee7200000000ee71000000000000000000000000000000000000000000000000000000000000000000000000ee6a0000000000000000000000000000ee6700000000000000000000000000000000ee63ee630000ee62000000000000000000000000ee5f0000000000000000ee5d00000000000000000000ee5b000000000000ee5900000000000000000000ee570000ee56ee560000000000000000000000000000000000000000ee52ee510000,
0xeeb20000000000000000000000000000000000000000eeae000000000000eeac0000eeac00000000eeab000000000000000000000000000000000000eea700000000000000000000000000000000eea300000000000000000000eea10000000000000000ee9fee9f0000000000000000ee9d00000000ee9cee9b0000000000000000ee99ee990000000000000000ee9700000000000000000000ee95000000000000ee9300000000ee920000000000000000000000000000000000000000ee8e000000000000ee8c0000000000000000ee8a00000000ee8900000000000000000000000000000000000000000000000000000000ee83000000000000,
0xeee4000000000000eee20000eee1000000000000000000000000000000000000000000000000eedc0000eedc00000000eedbeeda0000eed900000000000000000000000000000000eed600000000eed5eed40000eed4000000000000eed20000000000000000000000000000eecfeecf00000000000000000000000000000000000000000000000000000000eec90000000000000000eec7eec70000000000000000eec500000000eec400000000000000000000eec100000000000000000000eebf00000000eebe000000000000000000000000eebb00000000eeba00000000000000000000000000000000000000000000000000000000eeb400000000eeb3,
0xef130000ef12000000000000ef1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef030000ef02ef020000ef01000000000000ef000000000000000000000000000000000000000000eefb000000000000000000000000000000000000eef80000eef700000000eef600000000eef5eef400000000000000000000eef200000000000000000000000000000000000000000000000000000000eeec00000000eeeb0000eeea000000000000eee900000000eee80000eee7eee70000000000000000eee500000000,
0xef4300000000000000000000ef41ef410000ef40ef400000000000000000000000000000000000000000ef3c00000000000000000000ef39000000000000000000000000000000000000ef360000ef3500000000ef34000000000000ef3200000000ef310000000000000000000000000000ef2e000000000000000000000000000000000000ef2a00000000ef2900000000000000000000000000000000ef260000000000000000ef2400000000ef23000000000000000000000000000000000000ef1f0000ef1eef1e0000000000000000ef1c000000000000000000000000ef190000ef19ef180000000000000000000000000000000000000000ef14,
0xef720000000000000000ef70000000000000ef6e0000000000000000ef6d00000000ef6b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ef620000000000000000000000000000ef5f000000000000ef5e0000000000000000ef5c000000000000000000000000ef590000000000000000ef57ef5700000000000000000000000000000000000000000000000000000000ef5100000000000000000000000000000000ef4e00000000ef4d0000000000000000000000000000000000000000ef49ef4900000000000000000000000000000000ef45000000000000,
0xefa2000000000000000000000000ef9f0000ef9e000000000000000000000000000000000000ef9b0000000000000000ef9900000000000000000000ef97ef9600000000ef950000000000000000ef93000000000000000000000000ef910000000000000000000000000000ef8eef8d0000000000000000000000000000000000000000ef89ef8900000000000000000000000000000000ef860000000000000000ef8400000000ef8300000000ef82000000000000ef8000000000ef7f0000ef7eef7e00000000ef7d0000000000000000000000000000000000000000ef79ef7800000000000000000000000000000000ef7500000000ef740000,
0xefd00000efd000000000efce00000000efcd00000000000000000000efcb00000000000000000000efc900000000000000000000000000000000000000000000efc5efc400000000000000000000efc200000000efc10000000000000000efbfefbf0000000000000000efbd000000000000000000000000000000000000efb90000efb900000000efb7efb700000000efb60000efb500000000efb400000000000000000000efb2000000000000000000000000efaf0000efafefae00000000000000000000efac00000000efab0000efaaefaa00000000000000000000000000000000000000000000000000000000000000000000efa30000efa3,
0xeffc00000000000000000000000000000000000000000000000000000000eff7eff60000eff600000000eff4000000000000000000000000eff200000000eff10000000000000000000000000000000000000000000000000000000000000000efeb00000000efea000000000000000000000000efe700000000000000000000efe50000000000000000efe3efe300000000efe20000000000000000000000000000efdf000000000000efdd00000000efdc0000efdc00000000efdaefda00000000000000000000000000000000000000000000efd60000efd5efd5000000000000000000000000000000000000,
0xf02d0000000000000000f02c000000000000000000000000f02900000000f02800000000f0270000f02600000000000000000000f024f02400000000000000000000f0210000000000000000000000000000f01ff01e00000000f01d0000000000000000000000000000f01a00000000f019f0190000000000000000000000000000000000000000f01500000000000000000000000000000000f012000000000000000000000000000000000000000000000000f00d0000f00c00000000f00bf00b0000000000000000000000000000000000000000000000000000f006f0050000f005000000000000f00300000000f0020000f001000000000000f0000000,
0xf05500000000000000000000000000000000000000000000f05100000000000000000000f04f000000000000f04d0000f04d000000000000f04b0000000000000000f04af04900000000000000000000000000000000f0460000000000000000f044f04400000000000000000000000000000000000000000000000000000000f03e00000000f03d00000000f03c0000000000000000000000000000f039000000000000f0380000000000000000f036f03600000000000000000000000000000000f0330000f03200000000000000000000f030000000000000f02e00000000,
0xf0880000f087000000000000f08600000000000000000000000000000000f0830000000000000000f08100000000f080000000000000f07e0000000000000000f07d000000000000f07b0000f07a00000000000000000000000000000000000000000000000000000000f075000000000000000000000000f0730000f07200000000f07100000000000000000000f06f000000000000000000000000f06c00000000000000000000000000000000f06900000000f0680000f067f0670000f06600000000000000000000f064f06400000000000000000000f06200000000f0610000000000000000f05f00000000000000000000f05df05c000000000000,
0xf0b500000000000000000000000000000000f0b20000f0b1f0b10000000000000000f0af00000000f0aef0ae0000000000000000f0ac00000000000000000000000000000000f0a9000000000000f0a80000000000000000f0a600000000000000000000000000000000000000000000f0a2000000000000000000000000000000000000000000000000000000000000f09c00000000f09b0000f09a000000000000f09900000000f0980000f097f0970000f09600000000000000000000f094f0930000000000000000f092f09100000000f0900000f090000000000000f08e00000000f08d0000000000000000000000000000f08a00000000000000000000,
0xf0e000000000f0dff0df00000000000000000000f0dd0000000000000000000000000000000000000000f0d900000000000000000000000000000000000000000000000000000000f0d400000000f0d3000000000000000000000000000000000000f0cf0000f0cf00000000f0ce000000000000f0cc00000000000000000000f0ca00000000000000000000000000000000f0c70000f0c600000000000000000000000000000000f0c3000000000000f0c200000000f0c100000000f0c00000000000000000000000000000000000000000f0bcf0bb0000000000000000000000000000f0b9f0b800000000000000000000f0b600000000,
0xf10ef10e0000f10d000000000000000000000000f10b0000000000000000f10900000000f10800000000f107f10600000000f1050000000000000000000000000000000000000000f102000000000000000000000000f0ff0000f0fff0fe0000000000000000000000000000000000000000000000000000f0f900000000000000000000f0f700000000000000000000f0f5f0f50000000000000000f0f300000000f0f200000000000000000000f0f0f0f00000f0ef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0e40000f0e30000000000000000,
0xf13800000000f13700000000f13600000000000000000000000000000000f13300000000f132f1320000000000000000f130f13000000000000000000000f12e0000f12d00000000000000000000f12bf12b00000000000000000000f12800000000000000000000000000000000f1250000000000000000f124000000000000f12200000000000000000000000000000000f11f0000000000000000000000000000000000000000f11b00000000000000000000f119f11900000000f1180000000000000000f116000000000000000000000000f1140000000000000000f112000000000000f11100000000f1100000000000000000,
0xf164000000000000000000000000000000000000000000000000f16000000000000000000000000000000000f15d0000f15cf15c0000000000000000f15a000000000000f1590000000000000000f157000000000000f15600000000000000000000000000000000f1530000000000000000f15100000000f150000000000000f14e00000000f14d00000000f14c0000000000000000000000000000f14af14900000000000000000000000000000000f14600000000000000000000000000000000f14300000000f1420000f14100000000000000000000f13ff13f00000000f13e00000000000000000000000000000000000000000000,
0xf1910000000000000000f18f00000000f18ef18e00000000000000000000000000000000000000000000f1890000f18900000000000000000000000000000000000000000000000000000000000000000000000000000000f18200000000000000000000000000000000f17ff17e00000000000000000000f17c0000000000000000f17b000000000000000000000000000000000000f17700000000f1760000000000000000000000000000f173000000000000000000000000f17100000000f17000000000f16f0000000000000000000000000000000000000000f16bf16b0000f16af16a0000000000000000000000000000000000000000f1660000,
0xf1bc0000f1bb00000000f1ba00000000f1b9000000000000000000000000000000000000f1b60000000000000000f1b4f1b400000000000000000000f1b20000000000000000f1b000000000f1af00000000000000000000000000000000000000000000f1ab00000000f1aa000000000000000000000000000000000000f1a700000000000000000000000000000000000000000000000000000000f1a200000000000000000000f1a000000000f19f0000f19e000000000000f19d00000000000000000000f19b00000000000000000000f19900000000f1980000f197000000000000f1960000000000000000f19400000000f193f1930000000000000000,
0xf1e50000f1e4000000000000000000000000000000000000000000000000f1e000000000f1df0000f1def1de0000f1dd00000000f1dc00000000000000000000f1daf1da0000000000000000000000000000f1d700000000000000000000000000000000000000000000000000000000f1d200000000000000000000f1d0f1d00000000000000000f1ce000000000000000000000000f1cc0000f1cb00000000000000000000f1c900000000f1c8000000000000f1c700000000000000000000f1c500000000000000000000000000000000f1c20000000000000000f1c0000000000000000000000000f1be00000000000000000000,
0xf211f21100000000f2100000000000000000000000000000000000000000f20c00000000f20bf20b0000f20a000000000000000000000000000000000000000000000000f20600000000000000000000f20400000000f20300000000f2020000000000000000000000000000f1fff1ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1f600000000f1f500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1ec000000000000000000000000f1ea00000000f1e90000f1e8f1e8000000000000,
0xf2390000000000000000f23700000000f23600000000f23500000000000000000000000000000000000000000000f231000000000000000000000000000000000000f22e0000f22df22d0000f22d000000000000f22b00000000f22a0000000000000000f22900000000f228000000000000f22600000000f22500000000000000000000f22300000000000000000000000000000000f2200000000000000000f21f00000000000000000000f21d00000000000000000000f21bf21a00000000000000000000000000000000f2170000000000000000f21600000000f21500000000000000000000f21300000000000000000000,
0xf263f2630000000000000000000000000000000000000000f25f00000000f25f00000000f25e000000000000f25c00000000f25b0000000000000000000000000000f259000000000000f25700000000f25600000000000000000000f2540000000000000000f25300000000000000000000f25100000000000000000000f24f000000000000f24e00000000000000000000000000000000f24b0000f24a000000000000000000000000000000000000000000000000f2460000000000000000f244000000000000000000000000f24200000000f2410000000000000000000000000000000000000000f23df23d0000000000000000f23b,
0xf28e000000000000f28d00000000000000000000f28b0000f28a00000000000000000000f288000000000000f2870000f286000000000000f2850000000000000000f28400000000000000000000f282f2810000f281000000000000000000000000000000000000000000000000f27c0000f27c000000000000000000000000f27900000000f2790000f278f2780000000000000000f27600000000f27500000000000000000000000000000000f272000000000000000000000000000000000000000000000000000000000000000000000000000000000000f26b00000000f26a0000000000000000f268000000000000000000000000000000000000f265,
0xf2b60000000000000000f2b5000000000000000000000000f2b300000000000000000000f2b100000000000000000000f2af0000000000000000000000000000f2acf2ac0000f2ab00000000f2aaf2aa00000000000000000000f2a800000000f2a700000000000000000000f2a50000000000000000f2a300000000000000000000000000000000f2a1000000000000f29f0000f29f00000000000000000000f29d00000000f29c000000000000f29a00000000f29900000000f29800000000000000000000000000000000f2960000000000000000f29400000000f293000000000000f2920000000000000000000000000000000000000000,
0xf2e0000000000000000000000000000000000000f2dd0000000000000000f2db000000000000000000000000000000000000000000000000f2d70000f2d6000000000000f2d50000000000000000f2d300000000000000000000000000000000f2d1f2d000000000f2cf0000000000000000f2ce00000000f2cd00000000000000000000000000000000f2ca00000000f2c9000000000000000000000000000000000000000000000000f2c50000f2c400000000000000000000f2c2f2c200000000f2c10000f2c000000000f2bf00000000000000000000f2bdf2bd00000000000000000000f2bb0000000000000000f2ba00000000f2b9000000000000,
0xf30800000000f307f3070000f30600000000000000000000000000000000f303f3030000000000000000000000000000f300000000000000f2ff0000f2fef2fe00000000000000000000000000000000000000000000000000000000f2f90000f2f9000000000000000000000000000000000000f2f60000000000000000f2f4000000000000000000000000000000000000f2f100000000f2f00000000000000000000000000000f2edf2ed0000000000000000f2eb000000000000f2ea0000000000000000f2e900000000000000000000f2e7000000000000000000000000000000000000f2e30000000000000000000000000000f2e10000,
0xf32f00000000000000000000f32d0000000000000000000000000000f32bf32b0000000000000000f32900000000f328f3280000f32700000000f32600000000000000000000f324f3240000000000000000f322000000000000f32100000000000000000000f31f00000000f31e0000f31e00000000f31d000000000000f31b0000f31b00000000f31a000000000000000000000000000000000000f3170000000000000000000000000000f31400000000f31300000000000000000000000000000000f310000000000000000000000000f30e00000000000000000000f30c00000000000000000000000000000000f3090000,
0xf358000000000000f3570000000000000000f355000000000000f35400000000f3530000000000000000000000000000f35100000000000000000000000000000000f34ef34d00000000000000000000f34c0000000000000000000000000000f349f3490000000000000000000000000000000000000000000000000000000000000000f34300000000000000000000000000000000000000000000000000000000f33f00000000000000000000000000000000f33c00000000f33bf33b0000000000000000000000000000000000000000000000000000f33600000000f335000000000000f33400000000f3330000000000000000f332,
0xf37d00000000f37c00000000000000000000000000000000000000000000000000000000f378000000000000000000000000f3760000000000000000000000000000f37300000000f372000000000000f3710000000000000000000000000000000000000000000000000000f36d000000000000000000000000f36a0000f36af3690000f369000000000000000000000000000000000000f3660000f36500000000f36400000000f363000000000000000000000000000000000000000000000000000000000000000000000000000000000000f35c0000000000000000f35b000000000000f35a,
0xf3a80000000000000000000000000000f3a500000000f3a4000000000000000000000000000000000000f3a100000000000000000000000000000000f39e0000f39ef39d00000000f39d0000f39c000000000000000000000000f39a0000f39900000000000000000000f39700000000f396000000000000f39500000000000000000000f3930000000000000000000000000000000000000000f390f39000000000f38f00000000000000000000f38d00000000000000000000000000000000f38a0000f389000000000000f38800000000f38700000000f3860000000000000000f385000000000000000000000000f3830000f38200000000,
0xf3d0f3cf00000000000000000000f3cd0000000000000000f3cc00000000000000000000000000000000f3c9f3c900000000f3c80000000000000000f3c600000000000000000000000000000000000000000000f3c3f3c200000000f3c10000f3c1000000000000000000000000f3bf00000000000000000000000000000000000000000000000000000000000000000000000000000000f3b80000000000000000000000000000000000000000000000000000000000000000000000000000f3b2f3b200000000f3b10000f3b0f3b00000000000000000000000000000f3ae000000000000000000000000000000000000000000000000000000000000,
0xf3f600000000000000000000f3f400000000000000000000000000000000f3f100000000f3f000000000f3ef0000000000000000f3ee00000000000000000000f3ec00000000f3eb00000000000000000000f3e900000000000000000000000000000000f3e600000000000000000000f3e5000000000000f3e30000000000000000000000000000f3e100000000000000000000000000000000f3def3de0000000000000000f3dc000000000000f3db00000000f3da0000000000000000f3d9f3d80000f3d8000000000000f3d700000000f3d60000000000000000000000000000f3d300000000f3d2f3d2000000000000000000000000,
0xf41df41d0000f41c00000000000000000000000000000000f41900000000f418000000000000000000000000f41600000000f41500000000f4150000f41400000000f413000000000000f4120000000000000000f410000000000000000000000000000000000000000000000000000000000000f40b0000f40bf40b00000000000000000000000000000000f4080000f407000000000000000000000000000000000000000000000000f4030000000000000000000000000000f40100000000f40000000000000000000000f3fe00000000f3fd000000000000000000000000000000000000f3fa0000000000000000f3f9f3f80000f3f800000000,
0xf4440000000000000000f44200000000000000000000f440000000000000000000000000f43e0000000000000000f43df43c0000f43c000000000000f43b0000000000000000000000000000f438f43800000000000000000000000000000000f43500000000f4340000f43400000000000000000000f432000000000000f43100000000000000000000000000000000000000000000000000000000000000000000000000000000f42a0000000000000000f429f42800000000f4280000f427f4270000000000000000f425000000000000f4240000000000000000f422000000000000f4210000000000000000f420000000000000000000000000,
0xf46a000000000000f4690000f469000000000000f4670000000000000000000000000000000000000000000000000000f463000000000000f4620000f46100000000000000000000f460000000000000000000000000000000000000000000000000f45c00000000000000000000f45a00000000f45900000000000000000000f4570000000000000000f456000000000000000000000000000000000000f4530000000000000000f451f45100000000f4500000f44f000000000000000000000000000000000000000000000000000000000000000000000000f44a0000000000000000f448000000000000f4470000f4470000000000000000000000000000,
0xf48f0000000000000000000000000000000000000000000000000000f48b000000000000000000000000f4890000f48900000000f488000000000000f48700000000f48600000000f4850000000000000000f48300000000f482f4820000000000000000f481f48000000000f47f0000000000000000000000000000000000000000f47c000000000000f47b00000000000000000000f4790000000000000000f478000000000000f47700000000000000000000f4750000000000000000000000000000f47200000000f472000000000000f4700000000000000000f46f00000000f46e00000000000000000000000000000000000000000000,
0xf4b600000000000000000000f4b4000000000000f4b300000000f4b20000000000000000f4b1f4b00000000000000000000000000000000000000000f4adf4ad0000f4ac00000000000000000000f4aa00000000000000000000f4a900000000f4a800000000f4a700000000000000000000000000000000000000000000f4a300000000000000000000000000000000000000000000f4a0f49f00000000f49f00000000000000000000000000000000f49c0000f49b000000000000000000000000000000000000f49800000000f4970000f497000000000000f49600000000000000000000000000000000f4930000000000000000000000000000f491,
0xf4da0000f4d9f4d90000f4d800000000000000000000000000000000000000000000000000000000000000000000f4d3000000000000000000000000000000000000000000000000f4cf0000f4ce00000000f4ce000000000000f4cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4c500000000f4c400000000f4c300000000000000000000000000000000000000000000f4bf00000000000000000000f4bd0000f4bd00000000f4bc00000000000000000000000000000000f4b9000000000000000000000000000000000000f4b6,
0xf500f5000000f4ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f4f8f4f70000000000000000f4f600000000000000000000000000000000f4f300000000000000000000f4f200000000f4f1000000000000f4ef00000000f4ef00000000000000000000000000000000f4ec0000000000000000000000000000f4ea00000000000000000000f4e8f4e80000000000000000f4e600000000000000000000f4e4000000000000f4e300000000f4e200000000f4e10000f4e100000000000000000000f4df00000000000000000000f4dd00000000000000000000,
0xf5250000000000000000f52300000000f52200000000f52100000000000000000000000000000000000000000000f51e00000000f51d000000000000000000000000f51b0000f51a00000000000000000000f519000000000000000000000000f5170000f516f51600000000f51500000000000000000000f51300000000f5120000f51200000000f51100000000000000000000f50f000000000000000000000000f50d0000000000000000000000000000f50b000000000000f50a0000f509000000000000f50800000000000000000000f50600000000000000000000000000000000000000000000000000000000f50200000000,
0xf54b0000000000000000f549f54900000000000000000000f54700000000f5460000f546f5450000000000000000000000000000f54300000000000000000000f54100000000f540f5400000000000000000f53f000000000000000000000000f53d0000f53c000000000000000000000000000000000000000000000000000000000000f5380000f537000000000000000000000000000000000000f53400000000f5330000f533000000000000f5320000000000000000000000000000f52f00000000f52e00000000f52d00000000000000000000000000000000f52b000000000000000000000000000000000000f52800000000000000000000f526,
0xf56f000000000000000000000000f56d0000000000000000f56b00000000000000000000000000000000000000000000000000000000f567f56700000000000000000000f5650000000000000000f564f56300000000f56300000000000000000000000000000000000000000000f55f00000000f55e0000000000000000f55d000000000000f55c0000000000000000000000000000000000000000000000000000000000000000f55700000000000000000000000000000000f55400000000000000000000f55300000000f55200000000f551000000000000000000000000f54f0000000000000000f54df54d0000f54d00000000f54c00000000,
0xf593000000000000000000000000000000000000000000000000000000000000f58e00000000f58d00000000000000000000f58c0000000000000000f58a000000000000f5890000f58800000000f588000000000000000000000000f58600000000f5850000f58400000000f583f58300000000f58200000000f5810000f581000000000000000000000000f57f00000000000000000000000000000000000000000000000000000000f57a00000000f57a0000f57900000000000000000000000000000000f577f57600000000f57500000000f5750000000000000000000000000000f57200000000000000000000f571000000000000,
0xf5b8f5b800000000000000000000f5b60000000000000000f5b5f5b40000f5b400000000f5b300000000f5b2000000000000000000000000f5b00000000000000000000000000000f5ae000000000000f5ad00000000f5ac0000f5ab00000000f5aa000000000000f5a90000000000000000000000000000f5a700000000000000000000f5a5f5a500000000f5a400000000000000000000000000000000000000000000000000000000f5a00000f59f000000000000f59e00000000000000000000000000000000000000000000f59b00000000f59a0000000000000000f599f5980000000000000000000000000000000000000000f595000000000000f594,
0xf5dc00000000000000000000f5da0000f5daf5d900000000000000000000f5d800000000000000000000f5d60000f5d500000000f5d500000000f5d4f5d30000000000000000f5d200000000000000000000f5d000000000000000000000000000000000f5ce000000000000f5cd00000000000000000000000000000000000000000000000000000000f5c800000000000000000000f5c700000000f5c60000000000000000f5c5f5c40000000000000000f5c300000000000000000000000000000000f5c0000000000000000000000000000000000000f5be0000f5bdf5bd0000f5bc000000000000000000000000f5ba0000000000000000000000000000,
0xf5ff0000f5fe000000000000000000000000f5fc00000000f5fc0000f5fbf5fb0000f5fa00000000f5f9000000000000f5f800000000f5f70000f5f700000000000000000000000000000000000000000000f5f4f5f30000f5f300000000f5f200000000f5f100000000000000000000f5ef00000000f5ef000000000000000000000000f5ed0000000000000000f5eb00000000000000000000f5ea00000000f5e9000000000000f5e80000000000000000000000000000f5e5000000000000f5e400000000f5e30000000000000000f5e2f5e200000000000000000000000000000000000000000000f5de00000000000000000000000000000000,
0xf623000000000000f62200000000f6210000000000000000f620000000000000f61f0000000000000000f61d00000000f61cf61c0000f61c000000000000f61a00000000f61a00000000f6190000000000000000f61700000000000000000000000000000000f61500000000f614f61400000000000000000000000000000000000000000000000000000000f6100000000000000000000000000000000000000000f60d00000000000000000000f60b00000000f60af60a00000000000000000000f60800000000000000000000000000000000000000000000f60500000000000000000000000000000000000000000000f6010000000000000000f6000000,
0xf646000000000000000000000000f6440000000000000000f64200000000000000000000f64100000000f640000000000000f63f0000000000000000f63d00000000f63d000000000000f63c00000000f63b0000000000000000000000000000000000000000f638f63700000000000000000000000000000000000000000000000000000000000000000000f6320000f63200000000f63100000000000000000000f62ff62f0000000000000000f62e000000000000f62d00000000000000000000000000000000000000000000f6290000f62900000000f628000000000000000000000000f62600000000f6250000000000000000000000000000,
0xf66900000000000000000000000000000000000000000000f666000000000000000000000000f6640000000000000000000000000000f66200000000f66100000000000000000000f65f00000000000000000000f65e00000000000000000000000000000000f65b000000000000f65a00000000000000000000000000000000f6580000000000000000000000000000f655000000000000000000000000f6530000000000000000f652000000000000000000000000000000000000000000000000f64f0000f64e00000000000000000000f64cf64c00000000000000000000f64a00000000000000000000000000000000f64800000000f64700000000,
0xf68c00000000000000000000000000000000f68a00000000000000000000f68800000000f68700000000000000000000000000000000000000000000f68400000000f6830000000000000000f682000000000000000000000000f6800000000000000000000000000000f67e000000000000f67c0000f67cf67c00000000f67b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6730000000000000000f671f67100000000f6700000000000000000000000000000000000000000f66d000000000000f66c00000000000000000000f66a000000000000,
0xf6ad00000000f6ac000000000000000000000000000000000000000000000000000000000000f6a80000f6a700000000f6a6000000000000000000000000000000000000f6a40000000000000000000000000000000000000000f6a1000000000000f69f0000000000000000f69ef69e0000000000000000000000000000f69c00000000f69b000000000000000000000000f6990000f698f6980000000000000000f69700000000f69600000000000000000000f694f6940000f69400000000000000000000000000000000000000000000000000000000f68ff68f0000000000000000000000000000000000000000,
0xf6d1f6d100000000f6d00000f6cf000000000000000000000000000000000000f6cd00000000f6cc0000f6cb000000000000000000000000f6ca0000f6c900000000f6c8f6c80000000000000000f6c7000000000000f6c60000000000000000f6c4000000000000000000000000000000000000f6c10000000000000000000000000000000000000000f6bff6be0000000000000000000000000000000000000000f6bb000000000000000000000000f6b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6b2000000000000f6b10000f6b1f6b10000f6b0f6b00000f6af,
0xf6f3f6f300000000f6f20000f6f1f6f10000f6f000000000f6f0000000000000f6ef0000000000000000000000000000000000000000000000000000f6eb000000000000000000000000f6e90000f6e8f6e800000000000000000000f6e70000000000000000f6e5000000000000f6e400000000000000000000f6e20000000000000000000000000000000000000000000000000000f6dff6de00000000f6de0000f6dd000000000000f6dc0000000000000000f6db00000000000000000000f6d9f6d90000000000000000000000000000f6d700000000000000000000f6d500000000f6d400000000000000000000f6d30000000000000000,
0xf71600000000f7150000f714f71400000000000000000000f71200000000000000000000f71100000000f7100000f71000000000f70f000000000000f70e00000000000000000000000000000000000000000000000000000000f70a0000f709000000000000000000000000000000000000000000000000000000000000f7050000000000000000000000000000000000000000000000000000f70100000000f700f7000000000000000000f6ff000000000000000000000000f6fd00000000f6fc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6f400000000,
0xf737000000000000f73600000000000000000000f7350000f734f73400000000000000000000000000000000f73100000000000000000000f73000000000000000000000f72e00000000000000000000000000000000f72c0000000000000000f72bf72a00000000000000000000f7290000f728000000000000000000000000000000000000000000000000f72500000000f7240000f72300000000f723000000000000f7220000000000000000f720f7200000f71f00000000000000000000000000000000000000000000000000000000f71b000000000000f71a0000000000000000000000000000f718000000000000000000000000f71600000000,
0xf7590000000000000000000000000000000000000000000000000000000000000000000000000000f75400000000f753000000000000000000000000000000000000f7500000f75000000000000000000000f74e000000000000f74d0000f74d00000000f74c000000000000000000000000f74a00000000000000000000f7480000000000000000f747000000000000f7460000000000000000000000000000f74400000000f743000000000000f74200000000000000000000f7400000000000000000000000000000f73e000000000000f73d0000f73d000000000000000000000000000000000000f73a0000000000000000f7390000000000000000,
0xf77a000000000000000000000000f7780000f778000000000000f77700000000000000000000000000000000f7740000f77400000000000000000000f772000000000000000000000000f77100000000000000000000000000000000000000000000000000000000000000000000f76c00000000f76b0000000000000000f76af76900000000000000000000000000000000f7670000000000000000000000000000000000000000f764f76400000000f7630000f76300000000f762f76200000000000000000000000000000000000000000000000000000000000000000000f75d00000000f75c0000000000000000000000000000f75a00000000,
0xf79b0000f79a00000000000000000000f799000000000000f7980000000000000000f796000000000000000000000000000000000000f79400000000f79300000000f7920000000000000000f79100000000000000000000000000000000000000000000000000000000000000000000000000000000f78b00000000f78b00000000f78a000000000000000000000000f7880000000000000000f787000000000000000000000000f78500000000000000000000f7830000000000000000000000000000f78100000000000000000000000000000000f77ff77f0000f77e000000000000f77d0000000000000000f77cf77b00000000,
0xf7bdf7bd0000f7bc000000000000000000000000000000000000000000000000000000000000000000000000f7b700000000000000000000f7b60000f7b500000000f7b500000000f7b4000000000000000000000000f7b200000000000000000000000000000000000000000000000000000000f7ae0000000000000000f7ad00000000f7ac000000000000000000000000f7aa0000f7aa00000000f7a9000000000000f7a800000000000000000000000000000000f7a60000000000000000f7a400000000000000000000000000000000f7a2000000000000000000000000f7a00000000000000000f79ff79f00000000000000000000000000000000f79c,
0xf7dd00000000000000000000f7dc0000000000000000f7daf7da0000000000000000000000000000000000000000f7d700000000f7d7000000000000000000000000000000000000000000000000000000000000f7d20000000000000000f7d1000000000000f7d000000000000000000000f7cf00000000f7ce0000f7cd00000000f7cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f7c600000000f7c500000000000000000000000000000000f7c300000000f7c20000000000000000f7c100000000000000000000f7bf000000000000f7be00000000f7be0000,
0xf7fe00000000000000000000000000000000f7fbf7fb00000000f7fa0000000000000000000000000000000000000000f7f800000000f7f7f7f70000000000000000f7f500000000000000000000000000000000000000000000f7f2000000000000f7f10000000000000000f7f0000000000000000000000000000000000000f7ed00000000000000000000f7ec0000f7ebf7eb0000000000000000f7ea00000000000000000000000000000000f7e700000000f7e700000000f7e6000000000000f7e500000000000000000000000000000000000000000000000000000000f7e10000f7e100000000f7e0f7e000000000000000000000,
0xf81ff81f0000000000000000000000000000f81d00000000f81c000000000000f81b0000000000000000f81a000000000000000000000000000000000000000000000000f81700000000000000000000f8150000f815000000000000f8140000000000000000f81200000000000000000000f81100000000f810000000000000000000000000f80e00000000f80e0000f80d00000000f80cf80c0000000000000000000000000000000000000000000000000000f80800000000000000000000f80700000000000000000000000000000000f80500000000000000000000000000000000000000000000000000000000f801f80100000000000000000000f7ff,
0xf83ef83d0000000000000000f83cf83c00000000f83b0000f83b00000000000000000000000000000000000000000000000000000000000000000000f836f83600000000000000000000f83400000000f8340000f833000000000000000000000000000000000000f8310000f830000000000000000000000000000000000000f82d00000000000000000000f82c0000f82b00000000f82bf82a0000000000000000000000000000f828000000000000000000000000f82700000000f8260000f82500000000f825000000000000000000000000f82300000000000000000000000000000000f8210000000000000000,
0xf85f00000000f85e0000000000000000000000000000000000000000000000000000f85af85a00000000f8590000000000000000f85800000000000000000000000000000000000000000000f855000000000000000000000000000000000000f8530000f85200000000000000000000000000000000000000000000000000000000000000000000f84e00000000000000000000000000000000000000000000f84b000000000000000000000000f84900000000000000000000000000000000f84600000000000000000000f84500000000000000000000f8430000000000000000f84200000000f841000000000000f84000000000,
0xf87ff87f00000000000000000000f87d0000000000000000000000000000000000000000f87b000000000000f87a00000000f87900000000f8780000f87800000000f877000000000000f8760000000000000000f87500000000000000000000000000000000f872000000000000000000000000f8710000000000000000000000000000f86f000000000000000000000000f86d00000000000000000000000000000000f86b0000000000000000000000000000000000000000000000000000f86700000000000000000000f866f8650000f86500000000f864000000000000f86300000000f8620000f862000000000000f861000000000000,
0xf89f0000000000000000f89e000000000000f89d0000000000000000f89c00000000000000000000f89a00000000f899000000000000000000000000000000000000f8970000000000000000f89600000000f89500000000f894000000000000f89300000000f89200000000f8920000f89100000000f890000000000000000000000000000000000000000000000000000000000000f88c00000000000000000000000000000000f88a0000000000000000f88900000000000000000000f887f8870000000000000000f88600000000000000000000000000000000f884f88300000000f88300000000000000000000000000000000f8800000,
0xf8bf00000000000000000000f8be000000000000000000000000f8bc00000000f8bb00000000000000000000000000000000f8b90000000000000000f8b8f8b80000000000000000f8b600000000f8b600000000000000000000f8b4f8b40000000000000000000000000000000000000000000000000000000000000000f8b0f8af0000f8af000000000000000000000000000000000000f8ac0000f8acf8ac0000000000000000f8aaf8aa00000000000000000000000000000000f8a80000000000000000000000000000000000000000f8a5f8a50000f8a4000000000000000000000000f8a30000000000000000f8a200000000f8a1000000000000,
0xf8def8de0000000000000000f8dd00000000000000000000000000000000f8db00000000000000000000f8d900000000f8d800000000000000000000000000000000000000000000f8d5000000000000000000000000000000000000f8d300000000f8d200000000f8d100000000000000000000000000000000000000000000000000000000000000000000f8cd0000f8cd000000000000f8cc00000000f8cb00000000000000000000f8c90000f8c9000000000000f8c800000000f8c70000000000000000000000000000f8c500000000f8c4000000000000f8c30000000000000000000000000000000000000000f8c10000000000000000,
0xf8fe00000000000000000000f8fd00000000000000000000000000000000f8fb00000000000000000000f8f90000f8f900000000000000000000000000000000000000000000f8f6f8f600000000000000000000f8f400000000000000000000000000000000f8f20000000000000000f8f100000000000000000000f8ef00000000000000000000f8ee000000000000f8ed00000000000000000000000000000000f8eb00000000000000000000000000000000000000000000f8e80000f8e700000000f8e6000000000000f8e50000000000000000000000000000f8e300000000f8e3000000000000000000000000000000000000000000000000f8df0000,
0xf91c0000f91b000000000000f91a00000000000000000000000000000000f9180000f91700000000000000000000000000000000f915000000000000f9140000000000000000000000000000000000000000f912f91100000000f91100000000f9100000f90f000000000000000000000000000000000000000000000000f90c00000000f90b0000f90b00000000f90af90a00000000f9090000000000000000f908000000000000000000000000f90600000000000000000000f90500000000000000000000000000000000000000000000f9020000f901f9010000000000000000f900000000000000000000000000,
0xf93c00000000f93b00000000000000000000f93af9390000000000000000f938f9380000000000000000f93700000000000000000000000000000000000000000000f934f9340000f933000000000000f9320000000000000000f93100000000000000000000f92f00000000f92ff92e00000000000000000000f92d00000000f92c0000f92c00000000f92b00000000000000000000000000000000f929f9290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f922f9220000f92200000000000000000000f92000000000000000000000f91ff91e000000000000,
0xf95a0000000000000000000000000000f958f9580000f957000000000000f95600000000f9560000000000000000000000000000000000000000f95300000000000000000000f95200000000000000000000f950000000000000000000000000f94e00000000f94e0000f94df94d00000000000000000000f94b0000000000000000f94a00000000f94a00000000000000000000f948f9480000000000000000000000000000f946000000000000000000000000000000000000f94400000000f9430000000000000000000000000000000000000000000000000000000000000000000000000000f93e00000000000000000000,
0xf978f9780000000000000000000000000000000000000000f976f9750000f97500000000000000000000000000000000000000000000f97200000000f971f97100000000000000000000000000000000000000000000f96e0000000000000000f96d00000000000000000000000000000000f96bf96b0000000000000000000000000000f969000000000000f96800000000000000000000000000000000000000000000000000000000f96400000000000000000000f9630000f96200000000f961f96100000000f9600000000000000000000000000000f95f00000000f95ef95e00000000000000000000f95c00000000,
0xf99900000000000000000000000000000000000000000000f99600000000f99500000000f994000000000000000000000000f9930000000000000000f99100000000f991000000000000000000000000000000000000000000000000000000000000000000000000f98c0000000000000000f98bf98b0000000000000000f98a00000000f989f98900000000f98800000000000000000000000000000000000000000000f98500000000000000000000000000000000f9830000f982000000000000000000000000f9810000f980000000000000f97f00000000000000000000000000000000f97d0000f97d00000000000000000000f97b00000000f97bf97a,
0xf9b70000000000000000000000000000000000000000000000000000f9b4000000000000000000000000f9b200000000f9b100000000000000000000000000000000f9af0000000000000000f9ae00000000000000000000f9ad000000000000f9ac00000000000000000000f9aa0000f9aa00000000f9a900000000000000000000f9a8f9a70000f9a7000000000000000000000000000000000000000000000000f9a40000000000000000f9a300000000f9a2f9a200000000000000000000f9a00000000000000000000000000000f99e000000000000000000000000f99d0000000000000000000000000000f99b00000000000000000000f999f9990000,
0xf9d300000000f9d300000000f9d20000000000000000000000000000f9d0f9d000000000f9cf0000f9cf000000000000f9ce0000000000000000f9cd000000000000f9cc00000000f9cb0000000000000000f9ca000000000000f9c90000000000000000000000000000f9c7f9c70000f9c6000000000000000000000000f9c40000000000000000f9c3f9c30000000000000000000000000000000000000000f9c000000000f9c0f9c00000000000000000000000000000000000000000000000000000000000000000f9bc000000000000000000000000f9ba0000f9b9f9b90000000000000000f9b800000000f9b7,
0xf9f200000000f9f200000000f9f100000000000000000000000000000000000000000000f9ee0000f9ee00000000f9ed000000000000000000000000f9eb0000f9eb00000000000000000000000000000000f9e9000000000000f9e80000f9e7000000000000f9e60000000000000000f9e5000000000000000000000000000000000000f9e30000f9e2000000000000000000000000f9e10000000000000000f9e0f9df00000000000000000000000000000000000000000000000000000000f9dc0000f9db00000000f9db000000000000000000000000f9d900000000000000000000000000000000000000000000000000000000f9d5
]
private def readWeight (u k : ℕ) : ℕ := (u / 65536^k) % 65536
private def decode (u k : ℕ) : ℕ :=
  let x := readWeight u k
  if x = 0 then 0 else x * 65536 + 1
private def block (i : ℕ) :=
  B * pk (decode (words[i]?.getD 0)) (B^2) 0 128 +
    (if i = 0 then w 2 * B^2 else 0)
private def powers : Array ℕ := #[
0x195c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b35000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000025260000000000003759000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000195c00000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000002cea000000000000000000000000000000000000000000000000000000000000000010000000000000000000195c00002526000000000000000000000000000000001000000000000000000000000000195c100000000000000010000000000000000000,
0x43f7000000000000000000000000000000000000000000000000000000000000000000002cea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004166000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000,
0x195c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000252600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000486000000000000000000000000000000000000000000000000000000000000000001000,
0x4f44000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000,
0x535900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003759000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x55b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x56d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x58df000000000000000000000000000000000000000000003b35000000000000000000000000000000000000195c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000,
0x2cea0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x5ba5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x252600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x5e1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x5ee400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x1000,
0x610e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x6265000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x630900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x64dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x195c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x66000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x679c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x1000,
0x0,
0x0,
0x0,
0x69990000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x6a880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x6afb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x6bdd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x6c4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x6d1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x37590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x2526000000000000000000000000000000000000,
0x0,
0x6fd10000,
0x1000,
0x2cea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x7088000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x7191000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x71e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x195c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x738100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x73d000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x4dba000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x74b60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x7594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x76230000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x3b350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x76f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x77bd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x77ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x793d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x797a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x79f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x7a2f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x7b8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x0,
0x7cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x0,
0x0
]
private def vblock (i : ℕ) := block i + pk (decode (powers[i]?.getD 0)) B 0 256
private def tableV := pk vblock (B^256) 0 197
private def table := pk block (B^256) 0 197

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check0 (i : ℕ) (hl : 0 ≤ i) (hu : i < 10) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check10 (i : ℕ) (hl : 10 ≤ i) (hu : i < 20) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check20 (i : ℕ) (hl : 20 ≤ i) (hu : i < 30) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check30 (i : ℕ) (hl : 30 ≤ i) (hu : i < 40) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check40 (i : ℕ) (hl : 40 ≤ i) (hu : i < 50) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check50 (i : ℕ) (hl : 50 ≤ i) (hu : i < 60) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check60 (i : ℕ) (hl : 60 ≤ i) (hu : i < 70) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check70 (i : ℕ) (hl : 70 ≤ i) (hu : i < 80) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check80 (i : ℕ) (hl : 80 ≤ i) (hu : i < 90) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check90 (i : ℕ) (hl : 90 ≤ i) (hu : i < 100) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check100 (i : ℕ) (hl : 100 ≤ i) (hu : i < 110) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check110 (i : ℕ) (hl : 110 ≤ i) (hu : i < 120) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check120 (i : ℕ) (hl : 120 ≤ i) (hu : i < 130) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check130 (i : ℕ) (hl : 130 ≤ i) (hu : i < 140) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check140 (i : ℕ) (hl : 140 ≤ i) (hu : i < 150) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check150 (i : ℕ) (hl : 150 ≤ i) (hu : i < 160) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check160 (i : ℕ) (hl : 160 ≤ i) (hu : i < 170) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check170 (i : ℕ) (hl : 170 ≤ i) (hu : i < 180) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check180 (i : ℕ) (hl : 180 ≤ i) (hu : i < 190) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem check190 (i : ℕ) (hl : 190 ≤ i) (hu : i < 197) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 6000000 in
private theorem checkBlocks (i : ℕ) (hi : i < 197) :
    block i = pk w B (256*i) 256 ∧ vblock i = pk v B (256*i) 256 := by
  by_cases h0 : i < 10
  · exact check0 i (by omega) h0
  by_cases h10 : i < 20
  · exact check10 i (by omega) h10
  by_cases h20 : i < 30
  · exact check20 i (by omega) h20
  by_cases h30 : i < 40
  · exact check30 i (by omega) h30
  by_cases h40 : i < 50
  · exact check40 i (by omega) h40
  by_cases h50 : i < 60
  · exact check50 i (by omega) h50
  by_cases h60 : i < 70
  · exact check60 i (by omega) h60
  by_cases h70 : i < 80
  · exact check70 i (by omega) h70
  by_cases h80 : i < 90
  · exact check80 i (by omega) h80
  by_cases h90 : i < 100
  · exact check90 i (by omega) h90
  by_cases h100 : i < 110
  · exact check100 i (by omega) h100
  by_cases h110 : i < 120
  · exact check110 i (by omega) h110
  by_cases h120 : i < 130
  · exact check120 i (by omega) h120
  by_cases h130 : i < 140
  · exact check130 i (by omega) h130
  by_cases h140 : i < 150
  · exact check140 i (by omega) h140
  by_cases h150 : i < 160
  · exact check150 i (by omega) h150
  by_cases h160 : i < 170
  · exact check160 i (by omega) h160
  by_cases h170 : i < 180
  · exact check170 i (by omega) h170
  by_cases h180 : i < 190
  · exact check180 i (by omega) h180
  exact check190 i (by omega) hi
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
private theorem arithmetic : runCheck table (table * tableV) 150 = true := by decide +kernel

private theorem code_ok : table = pk w B 0 (256*197) :=
  pk_blocks w block B 256 197 fun i h => (checkBlocks i h).1

private theorem codeV_ok : tableV = pk v B 0 (256*197) :=
  pk_blocks v vblock B 256 197 fun i h => (checkBlocks i h).2

theorem bounds {n : ℕ} (hs : sample n) :
    (low n : ℝ) / 10000 < T n / n ∧ T n / n < (high n : ℝ) / 10000 :=
  specialize (a:=table) (b:=tableV) code_ok codeV_ok arithmetic hs

/-- The normalized sum has a unique minimum at 50190 and a unique
maximum at 50044. The other ratios lie strictly between -2.4450 and 0.2841. -/
theorem extrema {n : ℕ} (hs : sample n) :
    (-2.5894 < T 50190 / 50190 ∧ T 50190 / 50190 < -2.5886) ∧
    (0.2951 < T 50044 / 50044 ∧ T 50044 / 50044 < 0.2958) ∧
    (n ≠ 50190 → T 50190 / 50190 < T n / n) ∧
    (n ≠ 50044 → T n / n < T 50044 / 50044) ∧
    (n ≠ 50190 → n ≠ 50044 → -2.4450 < T n / n ∧ T n / n < 0.2841) := by
  have a := bounds (n:=50190) ⟨by decide, by decide,25095,rfl⟩
  have b := bounds (n:=50044) ⟨by decide, by decide,25022,rfl⟩
  have h := bounds hs
  norm_num [low, high] at a b
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro hn
    by_cases h' : n = 50044
    · subst n
      norm_num
      linarith
    · norm_num [low, high, hn,h'] at h
      linarith
  · intro hn
    by_cases h' : n = 50190
    · subst n
      norm_num
      linarith
    · norm_num [low, high, hn,h'] at h
      linarith
  · intro hn hn'
    norm_num [low, high, hn,hn'] at h
    constructor <;> linarith

lemma main_bound {n : ℕ} (hs : sample n) : T n ≤ 1 / 2 * (n : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_trans (by decide : 0 < 50000) hs.1
  apply (div_le_iff₀ hn).mp
  have h := extrema hs
  by_cases he : n = 50044
  · subst n
    norm_num
    linarith [h.2.1.2]
  · linarith only [h.2.1.2, h.2.2.2.1 he]

end OMA.LongDivisors

theorem OMA.solution : OMA.R_oeis_a231903_R2_H3_R1.H1 := by
  intro n hn hu he
  rw [← OMA.LongDivisors.T_eq hn hu]
  exact OMA.LongDivisors.main_bound ⟨hn,hu,he⟩
