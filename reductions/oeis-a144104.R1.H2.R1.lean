import OMAReductions.R_oeis_a144104_R1

-- Reduction oeis-a144104.R1.H2.R1 of step oeis-a144104.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a144104_R1_H2_R1

open OMA.S_oeis_a144104
open Filter Real Finset
open scoped Topology Classical

/-
OEIS A144104, integer and logarithmic inequalities.

For successive primes p and q put L = log p and g = q − p. The power
inequality implies the log-ratio inequality. The elementary estimates here
give both whenever g ≤ 44 or 8g ≤ 5L², and even for 10g ≤ 9L² if L ≥ 530.
The lemma moment_test interpolates using an explicit bound for π(p).
The possible exceptions have density zero and the reciprocals of the
starting primes of gaps above the half-square threshold are summable.

For the remaining cases use a refinement of the maximal gap method
discussed by Kourbatov, arXiv:1506.03042v4, section 4, and Visser,
arXiv:1904.00499. The quantity to control is p (log q − log p).
When transporting a gap from x to y ≥ x its cost rises by at most
2 log(y/x) once it satisfies the bound at x. This leaves room for the gap
itself to rise by the increase of log²−3 log. Consequently only strict
records after that subtraction require an estimate. The two independent
inputs below are hypotheses. All other bounds are proved here.
-/

/-- The prime-counting estimate of Axler, restricted to prime arguments.
See Axler, New bounds for the prime counting function, Corollary 3.4
in Integers 16 (2016), A22, or Corollary 3.5 of arXiv:1409.1780.
We need the term with coefficient 3.83 and only at primes from 2521 on. -/
def H1 : Prop :=
  ∀ p : ℕ, 2521 ≤ p → p.Prime →
    (p.primeCounting : ℝ) *
      (log p - 1 - 1 / log p - (383/100) / (log p)^2) < p

/-- Among gaps over 44, a check at strict new highs of the gap
after subtracting log²−3 log. Only highs above the five-eighths threshold
need checking. The conclusion uses just the two endpoints. -/
def H2 : Prop :=
  let L := fun i : ℕ => log (prime i : ℝ)
  let D := fun i : ℕ => prime (i+1) - prime i
  let R := fun i : ℕ => (D i : ℝ) - ((L i)^2 - 3 * L i)
  ∀ n : ℕ, 1 ≤ n → 44 < D n → 5 * (L n)^2 < 8 * (D n : ℝ) →
    (∀ i : ℕ, 1 ≤ i → i < n → 44 < D i → R i < R n) →
    (prime n : ℝ) * (L (n+1) - L n) ≤ (L n)^2 - L n - 1 - (383/100) / L n

/- Logarithms, counting and the half-square test -/

variable {n p q m k : ℕ}

lemma log_form (hp : 0 < p) (hq : 0 < q) :
    q^n < p^(n+1) ↔ (n:ℝ) * log q < ((n:ℝ)+1) * log p := by
  have h : q^n < p^(n+1) ↔ (q:ℝ)^n < (p:ℝ)^(n+1) := by norm_cast
  rw [h,← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  rfl

lemma log_ratio (hn : 0 < n) (hp : 1 < p) (hq : 1 < q)
    (h : q^n < p^(n+1)) :
    (log q / log p)^n < exp 1 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have lp : 0 < log (p:ℝ) := log_pos (by exact_mod_cast hp)
  have lq : 0 < log (q:ℝ) := log_pos (by exact_mod_cast hq)
  have aux := (log_form (by omega : 0 < p) (by omega : 0 < q)).mp h
  have lt : log q / log p < 1 / (n:ℝ) + 1 := by
    rw [div_lt_iff₀ lp]
    field_simp
    linarith
  calc
    _ < exp (1 / (n:ℝ)) ^ n :=
      pow_lt_pow_left₀ (lt.trans (add_one_lt_exp (by positivity))) (by positivity) hn.ne'
    _ = _ := by rw [← exp_nat_mul,mul_one_div_cancel np.ne']

lemma gap_test (hn : 0 < n) (hp : 0 < p) (pq : p < q)
    (h : (n:ℝ) * ((q:ℝ)-p) ≤ p * log (p:ℝ)) :
    q^n < p^(n+1) := by
  have pl : 0 < (p : ℝ) := by positivity
  have ql : 0 < (q : ℝ) := by exact_mod_cast lt_trans hp pq
  have inc : (p:ℝ) < q := by exact_mod_cast pq
  have e : log (q:ℝ) - log p < (q:ℝ)/p - 1 := by
    rw [← log_div ql.ne' pl.ne']
    exact Real.log_lt_sub_one_of_pos (by positivity) (ne_of_gt ((one_lt_div pl).mpr inc))
  have u := mul_lt_mul_of_pos_left e (by positivity : 0 < (n:ℝ))
  apply (log_form hp (lt_trans hp pq)).mpr
  field_simp at u
  apply lt_of_mul_lt_mul_left _ pl.le
  nlinarith [mul_lt_mul_of_pos_left u (show 0 < (n:ℝ) by positivity)]

lemma count_primes (p : ℕ) : p.primesLE.card = p.primeCounting := by
  change ((range (p+1)).filter Nat.Prime).card = Nat.count Nat.Prime (p+1)
  rw [Nat.count_eq_card_filter_range]

lemma theta_primes (p : ℕ) :
    (∑ q ∈ p.primesLE, log q) = Chebyshev.theta p := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]
  congr 1
  ext q
  simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

lemma log_increment (hp : 0 < p) :
    (p:ℝ)*(log ((p:ℝ)+1) - log p) ≤ 1 := by
  have pp : 0 < (p:ℝ) := by positivity
  rw [← log_div (by positivity) pp.ne']
  apply le_trans (mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by positivity)) pp.le)
  exact le_of_eq (by field_simp; ring)

/-- The total logarithmic deficit below p is at most p−1. -/
lemma total_defect (hp : 0 < p) :
    (∑ q ∈ Icc 1 p, (log p - log q)) ≤ (p:ℝ)-1 := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [Finset.sum_Icc_succ_top (by omega),sub_self,add_zero]
    have e (q : ℕ) : log ((p+1:ℕ):ℝ) - log q =
        (log p - log q) + (log ((p:ℝ)+1) - log p) := by push_cast; ring
    simp_rw [e]
    rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_succ]
    linarith [log_increment hp]

lemma log_half_le (hp : 0 < p) : log (p:ℝ) - log 2 ≤ (p:ℝ)/5 := by
  have u : log ((p:ℝ)/5) ≤ (p:ℝ)/5 - 1 := log_le_sub_one_of_pos (by positivity)
  have v : log ((5:ℝ)/2) ≤ 1 := by
    rw [log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  rw [log_div (by positivity) (by norm_num)] at u
  rw [log_div (by norm_num) (by norm_num)] at v
  linarith

/-- Both a prime and its predecessor contribute at least the
prime's logarithmic deficit. The only possible overlap is at 2. -/
lemma double_defect (hp : 2 ≤ p) (r : ℕ) :
    2 * (∑ q ∈ p.primesLE, (log p - log q)^r) ≤
      (∑ q ∈ Icc 1 p, (log p - log q)^r) + (log p - log 2)^r := by
  let A := p.primesLE
  let B := A.image (fun q => q-1)
  let f := fun q : ℕ => (log p - log q)^r
  have primeA {q : ℕ} (hq : q ∈ A) : q ≤ p ∧ q.Prime := Nat.mem_primesLE.mp hq
  have inc : A ∪ B ⊆ Icc 1 p := by
    intro q hq
    rw [mem_Icc]
    rcases mem_union.mp hq with h|h
    · exact ⟨(primeA h).2.pos,(primeA h).1⟩
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨rle,hr'⟩ := primeA hr
      have := hr'.two_le
      omega
  have overlap : A ∩ B ⊆ {2} := by
    intro q hq
    obtain ⟨hq,h⟩ := mem_inter.mp hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    have h₁ := (primeA hq).2
    have h₂ := (primeA hr).2
    rw [mem_singleton]
    by_contra ne
    obtain ⟨u,hu⟩ := h₁.odd_of_ne_two ne
    obtain ⟨v,hv⟩ := h₂.odd_of_ne_two (by have := h₁.two_le; omega)
    omega
  have nn (q) (h : q ∈ Icc 1 p) : 0 ≤ f q := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp h
    exact pow_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast hi))) _
  have a : (∑ q ∈ A ∪ B, f q) ≤ ∑ q ∈ Icc 1 p, f q :=
    sum_le_sum_of_subset_of_nonneg inc (fun q h _ => nn q h)
  have b : (∑ q ∈ A ∩ B, f q) ≤ (log p - log 2)^r := by
    have b' := sum_le_sum_of_subset_of_nonneg (f := f) overlap
      (fun q h _ => nn q (by rw [mem_singleton] at h; subst q; exact mem_Icc.mpr ⟨by decide,hp⟩))
    simpa [f] using b'
  have c : (∑ q ∈ A, f q) ≤ ∑ q ∈ B, f q := by
    unfold B
    have inj : Set.InjOn (fun q : ℕ => q-1) (↑A : Set ℕ) := by
      intro q hq r hr eq
      have := (primeA hq).2.two_le
      have := (primeA hr).2.two_le
      dsimp at eq
      omega
    rw [sum_image inj]
    refine sum_le_sum fun q h => pow_le_pow_left₀ ?_ (sub_le_sub_left ?_ _) _
    · exact sub_nonneg.mpr (log_le_log (by exact_mod_cast (primeA h).2.pos)
        (by exact_mod_cast (primeA h).1))
    have := (primeA h).2.two_le
    exact log_le_log (by exact_mod_cast (show 0 < q-1 by omega))
      (by exact_mod_cast (Nat.sub_le q 1))
  change 2 * (∑ q ∈ A, f q) ≤ _
  have e := add_le_add a b
  rw [sum_union_inter] at e
  linarith

lemma pi_log_le (hp : 2 ≤ p) :
    (p.primeCounting:ℝ) * log p ≤ 2 * p := by
  have dbl := double_defect hp 1
  simp only [pow_one] at dbl
  have a := total_defect (show 0 < p by omega)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,count_primes,theta_primes] at dbl
  have four : log 4 ≤ 7 / 5 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have up := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg p)).trans
    (mul_le_mul_of_nonneg_right four (Nat.cast_nonneg p))
  linarith [log_half_le (by omega : 0 < p)]

lemma index_eq (hn : 1 ≤ n) : (prime n).primeCounting = n := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1) + 1) = n
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime,Nat.sub_add_cancel hn]

lemma isprime (n : ℕ) : (prime n).Prime := Nat.prime_nth_prime _

lemma two_le (n : ℕ) : 2 ≤ prime n := (isprime n).two_le

lemma prime_mono (h : m ≤ n) : prime m ≤ prime n :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h 1)

lemma prime_lt (hm : 1 ≤ m) (h : m < n) : prime m < prime n :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (show m-1 < n-1 by omega)

lemma index_le (hn : 1 ≤ n) : n + 1 ≤ prime n := by
  unfold prime
  have h := Nat.add_two_le_nth_prime (n-1)
  omega

lemma test_at_prime (hn : 1 ≤ n)
    (h : (n:ℝ) * (↑(prime (n+1) - prime n) : ℝ) ≤ (prime n:ℝ) * log (prime n)) :
    prime (n+1)^n < prime n^(n+1) := by
  have lt := prime_lt hn (Nat.lt_succ_self _)
  rw [Nat.cast_sub lt.le] at h
  exact gap_test hn (isprime n).pos lt h

lemma square_test (hn : 1 ≤ n)
    (h : 2 * (↑(prime (n+1) - prime n) : ℝ) ≤ (log (prime n))^2) :
    prime (n+1)^n < prime n^(n+1) := by
  have pp := two_le n
  have lp : 0 < log (prime n : ℝ) := log_pos (by exact_mod_cast pp)
  have cnt := pi_log_le pp
  rw [index_eq hn] at cnt
  apply test_at_prime hn
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ) by norm_num)
  have v := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have u := mul_le_mul_of_nonneg_right cnt lp.le
  nlinarith

lemma prime_log_pos (n : ℕ) : 0 < log (prime n : ℝ) :=
  log_pos (by exact_mod_cast two_le n)

/- Unconditional sparsity and convergence -/

lemma pi_log_lower (hp : 16 ≤ p) :
    (p:ℝ) ≤ 3 * (p.primeCounting:ℝ) * log p := by
  have pl : (16:ℝ) ≤ p := by exact_mod_cast hp
  have small := log_le_sub_one_of_pos
    (show 0 < ((p:ℝ)+1)/4 by positivity)
  rw [log_div (by positivity) (by norm_num),show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at small
  have cheb := (Chebyshev.psi_ge p).trans (Chebyshev.psi_le_primeCounting_mul_log p)
  have l := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg p)
  linarith [Real.log_two_lt_d9]

lemma sqrt_times_log_sq {x : ℝ} (h : 1 ≤ x) :
    √x * (log x)^2 ≤ 16*x := by
  have hx : 0 < x := by linarith
  have ln : log x ≤ 4 * √(√x) := by
    have le := log_le_sub_one_of_pos (show 0 < √(√x) by positivity)
    rw [log_sqrt (by positivity),log_sqrt hx.le] at le
    linarith
  have s := pow_le_pow_left₀ (Real.log_nonneg h) ln 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at s
  have m := mul_le_mul_of_nonneg_left s (Real.sqrt_nonneg x)
  rw [← mul_assoc,mul_comm (√x) ((4:ℝ)^2),mul_assoc,Real.mul_self_sqrt hx.le] at m
  norm_num at m
  exact m

lemma gap_mass (n : ℕ) :
    (∑ i ∈ Ico 1 (n+1), (↑(prime (i+1) - prime i) : ℝ)) ≤ prime (n+1) := by
  have h (i : ℕ) : (↑(prime (i+1) - prime i) : ℝ) =
      (prime (i+1):ℝ) - prime i := Nat.cast_sub (prime_mono (Nat.le_succ _))
  simp_rw [h]
  rw [sum_Ico_sub (fun i => (prime i:ℝ)) (by omega)]
  exact sub_le_self _ (by positivity)

lemma sparse_count {s : Finset ℕ} (sub : s ⊆ Ico 1 (n+1))
    (large : ∀ i ∈ s, (log (prime i : ℝ))^2 < 2 * (↑(prime (i+1) - prime i) : ℝ)) :
    (s.card:ℝ) * (log (prime (n+1) : ℝ))^2 ≤ 24 * prime (n+1) := by
  let x := (prime (n+1):ℝ)
  have xl : 1 ≤ x := by unfold x; exact_mod_cast (isprime (n+1)).one_lt.le
  let B := s.filter fun i : ℕ => (i:ℝ) ≤ √x
  have bs : B ⊆ Icc 1 ⌊√x⌋₊ := by
    intro i hi
    obtain ⟨mem,le⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨(mem_Ico.mp (sub mem)).1,Nat.le_floor le⟩
  have cnt : (B.card:ℝ) ≤ √x := by
    have h := card_le_card bs
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity))
  have bound (i) (hi : i ∈ s) :
      (log x)^2 ≤ (if (i:ℝ) ≤ √x then (log x)^2 else 0) +
        8 * (↑(prime (i+1) - prime i) : ℝ) := by
    split_ifs with h
    · exact le_add_of_nonneg_right (by positivity)
    have pm := index_le (mem_Ico.mp (sub hi)).1
    have a : √x ≤ prime i :=
      (not_le.mp h).le.trans (by exact_mod_cast (show i ≤ prime i by omega))
    have b := log_le_log (by positivity) a
    rw [log_sqrt (by positivity)] at b
    have c := pow_le_pow_left₀ (Real.log_nonneg xl) (show log x ≤ 2*log (prime i) by linarith) 2
    nlinarith [large i hi]
  have mass := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i =>
    (↑(prime (i+1) - prime i) : ℝ)) sub (by intros; positivity)).trans (gap_mass n)
  have h := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  have bnd := (mul_le_mul_of_nonneg_right cnt (sq_nonneg (log x))).trans (sqrt_times_log_sq xl)
  change (s.card:ℝ) * (log x)^2 ≤ 24*x
  exact h.trans ((add_le_add bnd (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 8))).trans
    (by unfold x; linarith))

/-- Any subfamily of the gaps left out by the square test has density zero. -/
lemma sparse_density (s : ℕ → Finset ℕ) (sub : ∀ n, s n ⊆ Ico 1 (n+1))
    (large : ∀ n, ∀ i ∈ s n, (log (prime i : ℝ))^2 < 2 * (↑(prime (i+1) - prime i) : ℝ)) :
    Tendsto (fun n => ((s n).card : ℝ) / n) atTop (𝓝 0) := by
  have go : Tendsto (fun n : ℕ => (prime (n+1):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    have h := index_le (n := n+1) (Nat.succ_pos n)
    exact_mod_cast (show n ≤ prime (n+1) by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.tendsto_log_atTop.comp go).const_div_atTop 144)
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have h := sparse_count (sub n) (large n)
  have a := index_le (n := n+1) (Nat.succ_pos n)
  have l := pi_log_lower (show 16 ≤ prime (n+1) by omega)
  rw [index_eq (n := n+1) (Nat.succ_pos n),Nat.cast_succ] at l
  have lp := prime_log_pos (n+1)
  have np : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  change ((s n).card : ℝ) / n ≤ 144 / log (prime (n+1) : ℝ)
  rw [div_le_div_iff₀ (by positivity) lp]
  apply le_of_mul_le_mul_right _ lp
  nlinarith [mul_le_mul_of_nonneg_right np lp.le]

lemma both_of_power (hn : 1 ≤ n) (h : prime (n+1)^n < prime n^(n+1)) :
    prime (n+1)^n < prime n^(n+1) ∧
    (log (prime (n+1) : ℝ) / log (prime n : ℝ))^n < exp 1 :=
  ⟨h, log_ratio hn (two_le n) (two_le (n+1)) h⟩

/-- The possible failures of the two inequalities have natural density zero. -/
lemma exceptional_density :
    Tendsto (fun n : ℕ =>
      (({i ∈ Ico 1 (n+1) | ¬(prime (i+1)^i < prime i^(i+1) ∧
        (log (prime (i+1) : ℝ) / log (prime i : ℝ))^i < exp 1)}.card : ℕ) : ℝ) / n)
      atTop (𝓝 0) := by
  apply sparse_density _ (fun n => filter_subset _ _)
  intro n i hi
  obtain ⟨mem,bad⟩ := mem_filter.mp hi
  have hu := (mem_Ico.mp mem).1
  exact lt_of_not_ge fun e => bad (both_of_power hu (square_test hu e))

lemma next_le (hn : 1 ≤ n) (hq : q.Prime) (lt : prime n < q) :
    prime (n+1) ≤ q := by
  have e : n ≤ Nat.count Nat.Prime q := by
    rw [← index_eq hn]
    exact Nat.count_monotone Nat.Prime lt
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone e
  rw [Nat.nth_count hq] at h
  simpa [prime] using h

lemma next_double (hn : 1 ≤ n) : prime (n+1) ≤ 2 * prime n := by
  obtain ⟨q,hq,lt,le⟩ := Nat.exists_prime_lt_and_le_two_mul (prime n) (isprime n).ne_zero
  exact (next_le hn hq lt).trans le

lemma inverse_log_jump (hp : 2 ≤ p) (lt : p < q) (up : q ≤ 2*p)
    (gap : (log (p : ℝ))^2 < 2 * (↑(q-p) : ℝ)) :
    1 / (p:ℝ) ≤ 8 * (1 / log p - 1 / log q) := by
  have pr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have qr : (p:ℝ) < q := by exact_mod_cast lt
  have pp : 0 < (p:ℝ) := by linarith
  have qp := pp.trans qr
  have u : (q:ℝ) ≤ 2*p := by exact_mod_cast up
  have lp : 0 < log p := log_pos (by linarith)
  have lq : 0 < log q := log_pos (by linarith)
  have a : log q ≤ 2*log p := by
    have h := log_le_log qp (show (q:ℝ) ≤ (p:ℝ)^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have b := log_le_sub_one_of_pos (show 0 < (p:ℝ)/q by positivity)
  rw [log_div pp.ne' qp.ne'] at b
  have c := mul_le_mul_of_nonneg_right b qp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ qp.ne'] at c
  have d := mul_le_mul_of_nonneg_right u (sub_nonneg.mpr (log_le_log pp qr.le))
  rw [Nat.cast_sub lt.le] at gap
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right a lp.le]

/-- The starting primes of all gaps that escape the square test even have
summable reciprocals. The bound is obtained by telescoping inverse logarithms. -/
lemma reciprocal_long_gaps :
    Summable (fun n : ℕ =>
      if (log (prime n : ℝ))^2 < 2 * (↑(prime (n+1) - prime n) : ℝ)
      then 1 / (prime n:ℝ) else 0) := by
  let f := fun n : ℕ => -(1 / log (prime n : ℝ))
  apply summable_of_sum_range_le (c := 8 * (-f 0))
  · intro n
    split <;> positivity
  intro N
  have nf (n : ℕ) : f n ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) (prime_log_pos n).le)
  calc
    _ ≤ ∑ n ∈ range N, 8 * (f (n+1) - f n) := by
      apply Finset.sum_le_sum
      intro n _
      dsimp [f]
      rw [neg_sub_neg]
      split_ifs with h
      · have hn : 1 ≤ n := by
          by_contra! h0
          have e : prime (n+1) = prime n := by
            rw [show n = 0 by omega]
            rfl
          rw [e,Nat.sub_self,Nat.cast_zero,mul_zero] at h
          exact (sq_nonneg _).not_gt h
        exact inverse_log_jump (two_le n) (prime_lt hn (by omega)) (next_double hn) h
      · have a := prime_mono (Nat.le_succ n)
        have l := log_le_log (show (0:ℝ) < prime n by exact_mod_cast (isprime n).pos)
          (show (prime n:ℝ) ≤ prime (n+1) by exact_mod_cast a)
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr
          (one_div_le_one_div_of_le (prime_log_pos n) l))
    _ = 8 * (f N - f 0) := by rw [← Finset.mul_sum,Finset.sum_range_sub]
    _ ≤ 8 * (-f 0) := by linarith [nf N]

/- A finite certificate followed by a uniform bound on gaps up to 44 -/

lemma short_sieve {p : ℕ} (hp : p < 2522) :
    (decide (2 ≤ p) &&
      (List.range' 2 49).all (fun d => decide (p < d*d) || decide (p % d ≠ 0))) = true ↔
    p.Prime := by
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Nat.prime_def_le_sqrt]
  have hs : Nat.sqrt p < 51 := Nat.sqrt_lt.mpr (by omega)
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h m hm hi hd
    have e := h m (List.mem_range'.mpr ⟨m-2,by omega,by omega⟩)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at e
    exact e.elim (not_lt.mpr (Nat.le_sqrt.mp hi)) fun a => a (Nat.mod_eq_zero_of_dvd hd)
  · intro h m hm
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    by_cases t : p < m*m
    · exact Or.inl t
    exact Or.inr fun hd => h m (by obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hm; omega)
      (Nat.le_sqrt.mpr (le_of_not_gt t)) (Nat.dvd_of_mod_eq_zero hd)

lemma table_lookup (h : n < Nat.count Nat.Prime k) :
    ((List.range k).filter (fun p => decide (Nat.Prime p)))[n]! = prime (n+1) := by
  let u := Nat.nth Nat.Prime n
  have v : prime (n+1) = u := by simp [u,prime]
  have uk : u < k := Nat.nth_lt_of_lt_count h
  have len : ((List.range u).filter (fun p => decide (Nat.Prime p))).length = n := by
    rw [← List.countP_eq_length_filter]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
  rw [v]
  apply List.getElem!_of_getElem?
  obtain ⟨m,rfl⟩ : ∃ m, k = u+(m+1) := ⟨k-u-1,by omega⟩
  rw [List.range_add, List.filter_append,List.getElem?_append_right len.le,len, Nat.sub_self]
  have e : Nat.Prime u := Nat.prime_nth_prime _
  simp [List.range_succ_eq_map,e]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma first_window :
    prime 369 = 2521 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ 368 →
      prime (n+1)^n < prime n^(n+1) ∧ prime (n+1) - prime n ≤ 34 := by
  let a := (List.range 2522).filter (fun p : ℕ => decide (2 ≤ p) &&
    (List.range' 2 49).all (fun d => decide (p < d*d) || decide (p % d ≠ 0)))
  have ok : a.length = 369 ∧ a[368]! = 2521 ∧ ∀ i ∈ List.range 368,
      a[i+1]!^(i+1) < a[i]!^(i+2) ∧ a[i+1]! - a[i]! ≤ 34 := by
    unfold a
    decide +kernel
  have eq : a = (List.range 2522).filter (fun p => decide (Nat.Prime p)) := by
    unfold a
    apply List.filter_congr
    intro p hp
    exact Bool.eq_iff_iff.mpr ((short_sieve (List.mem_range.mp hp)).trans (iff_of_eq decide_eq_true_eq.symm))
  have cnt : Nat.count Nat.Prime 2522 = 369 := by
    have c := ok.1
    rw [eq,← List.countP_eq_length_filter] at c
    exact c
  have look (i : ℕ) (hi : i < 369) : a[i]! = prime (i+1) :=
    by rw [eq]; exact table_lookup (by omega)
  refine ⟨(look 368 (by decide)).symm.trans ok.2.1, ?_⟩
  rintro (_|i) hn hi
  · omega
  have h := ok.2.2 i (List.mem_range.mpr (by omega))
  rw [look i (by omega),look (i+1) (by omega)] at h
  exact h
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
lemma wheel_counts :
    Nat.count (Nat.Coprime 210) 1 = 0 ∧
    Nat.count (Nat.Coprime 210) 210 = 48 ∧
    ∀ i ∈ List.range 210, 35 * Nat.count (Nat.Coprime 210) (i+1) ≤ 8*i + 53 :=
  by decide +kernel

lemma wheel_period (a b : ℕ) :
    Nat.count (Nat.Coprime 210) (210*a+b) =
      48*a + Nat.count (Nat.Coprime 210) b := by
  have shift (c : ℕ) :
      Nat.count (Nat.Coprime 210) (210+c) = 48 + Nat.count (Nat.Coprime 210) c := by
    rw [Nat.count_add,wheel_counts.2.1]
    have move (k : ℕ) : Nat.Coprime 210 (210+k) ↔ Nat.Coprime 210 k := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_rec 210 (210+k),Nat.gcd_rec 210 k]
      simp
    congr 1
    exact le_antisymm (Nat.count_mono_left (fun k _ => (move k).mp))
      (Nat.count_mono_left (fun k _ => (move k).mpr))
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 210 * (a+1) + b = 210 + (210*a+b) by omega,shift,ih]
    omega

lemma wheel_upper (p : ℕ) :
    35 * Nat.count (Nat.Coprime 210) (p+1) ≤ 8*p + 53 := by
  have h := wheel_counts.2.2 (p%210) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have u := wheel_period (p/210) (p%210+1)
  rw [show 210 * (p/210) + (p%210+1) = p+1 by omega] at u
  omega

lemma wheel_diff (c : (2520:ℕ).primeCounting = 368) (hp : 2520 ≤ p) :
    p.primeCounting + 208 ≤ Nat.count (Nat.Coprime 210) (p+1) := by
  induction p, hp using Nat.le_induction with
  | base =>
    have b := wheel_period 12 1
    rw [wheel_counts.1] at b
    rw [c]
    exact le_of_eq b.symm
  | succ p hp ih =>
    change Nat.count Nat.Prime (p+1) + 208 ≤ _ at ih
    change Nat.count Nat.Prime (p+1+1) + 208 ≤ Nat.count (Nat.Coprime 210) (p+1+1)
    rw [Nat.count_succ Nat.Prime (p+1),Nat.count_succ (Nat.Coprime 210) (p+1)]
    have imp (prime : Nat.Prime (p+1)) : Nat.Coprime 210 (p+1) :=
      Nat.coprime_comm.mpr (prime.coprime_iff_not_dvd.mpr fun h =>
        (show 210 < p+1 by omega).not_ge (Nat.le_of_dvd (by decide) h))
    split_ifs with h h'
    · omega
    · exact (h' (imp h)).elim
    · omega
    · omega

lemma tangent_lower (hp : 0 < p) :
    (352:ℝ) * p ≤ 35 * (p * log (p:ℝ) + 9000) := by
  have l₀ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2^13/9000 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow] at l₀
  have l : (352:ℝ) ≤ 35 * (log 9000 + 1) := by
    norm_num at l₀
    linarith [Real.log_two_gt_d9]
  have pp : 0 < (p:ℝ) := by positivity
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 9000/p by positivity)
  rw [log_div (by norm_num) pp.ne'] at a
  have b := mul_le_mul_of_nonneg_right a pp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ pp.ne'] at b
  linarith [mul_le_mul_of_nonneg_right l pp.le]

lemma small_gap_cap (c : (2520:ℕ).primeCounting = 368) (hp : 2520 ≤ p) :
    44 * (p.primeCounting : ℝ) ≤ p * log (p:ℝ) := by
  have d := wheel_diff c hp
  have e := wheel_upper p
  have u : 35 * ((p.primeCounting:ℝ)+206) ≤ 8*p := by
    exact_mod_cast (show 35 * (p.primeCounting+206) ≤ 8*p by omega)
  linarith [tangent_lower (show 0 < p by omega)]

lemma anchor_count : (2520:ℕ).primeCounting = 368 := by
  change Nat.count Nat.Prime 2521 = 368
  rw [← first_window.1]
  exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime 368

/-- The wheel estimate extends the finite certificate to gaps of bounded length
at arbitrary indices. -/
lemma gap_44 (hn : 1 ≤ n) (h : prime (n+1) - prime n ≤ 44) :
    prime (n+1)^n < prime n^(n+1) := by
  by_cases hi : n ≤ 368
  · exact (first_window.2 n hn hi).1
  have hp := prime_mono (show 369 ≤ n by omega)
  rw [first_window.1] at hp
  have a := small_gap_cap anchor_count (show 2520 ≤ prime n by omega)
  rw [index_eq hn, mul_comm] at a
  exact test_at_prime hn
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg n)).trans a)

lemma later_start (hn : 1 ≤ n) (h : 44 < prime (n+1) - prime n) : 2521 ≤ prime n := by
  rw [← first_window.1]
  apply prime_mono
  by_contra! hi
  have a := (first_window.2 n hn (by omega)).2
  omega

/- Elementary logarithm estimates -/

variable {x y d : ℝ}

lemma log_ge_seven (hx : 2048 ≤ x) : 7 ≤ log x := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2^11)
    (show (2:ℝ)^11 ≤ x by norm_num; exact hx)
  rw [log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

lemma fourth_log (hx : 2048 ≤ x) : (log x)^4 ≤ 2*x := by
  let t := √(√(x/2048))
  have h : 1 ≤ x/2048 := by linarith
  have k : 1 ≤ t := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h)
  have xp : 0 < x := by linarith
  have u := Real.log_le_sub_one_of_pos (show 0 < t by linarith)
  have a : log t = (log x - 11 * log 2) / 4 := by
    unfold t
    rw [log_sqrt (by positivity),log_sqrt (by positivity),log_div xp.ne' (by norm_num),
      show (2048:ℝ) = 2^11 by norm_num,log_pow]
    norm_num
    ring
  have b : log x ≤ 8*t := by linarith [Real.log_two_lt_d9]
  have c := pow_le_pow_left₀ (show 0 ≤ log x by linarith [log_ge_seven hx]) b 4
  have t4 : t^4 = x/2048 := by
    unfold t
    rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  rw [mul_pow,t4] at c
  linarith

lemma log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (log a - log b) ≤ a-b := by
  have h := log_le_sub_one_of_pos (show 0 < a/b by positivity)
  rw [log_div ha.ne' hb.ne'] at h
  have k := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub b (a/b),mul_div_cancel₀ _ hb.ne',mul_one] at k
  exact k

/- Chebyshev's factorial combination at 30k, 15k, 10k, 6k and k -/

open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)

/-- Expand a log factorial by counting the multiples of each divisor. -/
lemma factorial_weights (h : m ≤ n) :
    (∑ i ∈ range m, log ((i+1:ℕ):ℝ)) =
      ∑ d ∈ Ioc 0 n, (↑(m / d) : ℝ) * vonMangoldt d := by
  have e (i : ℕ) (hi : i ∈ range m) :
      log ((i+1:ℕ):ℝ) =
        ∑ d ∈ Ioc 0 n, if d ∣ i+1 then vonMangoldt d else 0 := by
    have eq : (Ioc 0 n).filter (fun d => d ∣ i+1) = (i+1).divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      refine ⟨fun a => ⟨a.2,by omega⟩,fun a => ⟨⟨Nat.pos_of_dvd_of_pos a.1 (by omega),?_⟩,a.1⟩⟩
      exact (Nat.le_of_dvd (by omega) a.1).trans ((mem_range.mp hi).trans_le h)
    rw [← sum_filter,eq,vonMangoldt_sum]
  rw [sum_congr rfl e,sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]

lemma weight_bound {d : ℕ} (h : d ∈ Ioc 0 (30*k)) :
    (if 5*k < d then 1 else 0 : ℝ) ≤
      (↑(30*k/d) : ℝ) - ↑(15*k/d) - ↑(10*k/d) - ↑(6*k/d) + ↑(k/d) := by
  obtain ⟨hd,du⟩ := mem_Ioc.mp h
  have e (a : ℕ) : 30*k/d/a = (30*k/a)/d := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm d a]
  have h₂ := e 2
  have h₃ := e 3
  have h₅ := e 5
  have h₀ := e 30
  rw [show 30*k/2 = 15*k by omega] at h₂
  rw [show 30*k/3 = 10*k by omega] at h₃
  rw [show 30*k/5 = 6*k by omega] at h₅
  rw [show 30*k/30 = k by omega] at h₀
  split_ifs with big
  · have lo := Nat.div_pos du hd
    have hi : 30*k/d < 6 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have a : (1:ℝ) + ↑(15*k/d) + ↑(10*k/d) + ↑(6*k/d) ≤ (↑(30*k/d) : ℝ) + ↑(k/d) :=
      by exact_mod_cast (show 1 + 15*k/d + 10*k/d + 6*k/d ≤ 30*k/d + k/d by omega)
    linarith
  · have a : (↑(15*k/d) : ℝ) + ↑(10*k/d) + ↑(6*k/d) ≤ (↑(30*k/d) : ℝ) + ↑(k/d) :=
      by exact_mod_cast (show 15*k/d + 10*k/d + 6*k/d ≤ 30*k/d + k/d by omega)
    linarith

lemma psi_difference (k : ℕ) :
    Chebyshev.psi (↑(30*k) : ℝ) - Chebyshev.psi (↑(5*k) : ℝ) ≤
      (∑ i ∈ range (30*k), log ((i+1:ℕ):ℝ)) -
      (∑ i ∈ range (15*k), log ((i+1:ℕ):ℝ)) -
      (∑ i ∈ range (10*k), log ((i+1:ℕ):ℝ)) -
      (∑ i ∈ range (6*k), log ((i+1:ℕ):ℝ)) +
      (∑ i ∈ range k, log ((i+1:ℕ):ℝ)) := by
  have a := sum_le_sum (s := Ioc 0 (30*k)) fun d hd =>
    mul_le_mul_of_nonneg_right (weight_bound hd) (vonMangoldt_nonneg (n := d))
  have e : (Ioc 0 (30*k)).filter (fun d => 5*k < d) = Ioc (5*k) (30*k) := by
    ext
    simp only [mem_filter, mem_Ioc]
    omega
  simp only [ite_mul,one_mul,zero_mul,sub_mul,add_mul] at a
  rw [← sum_filter,e] at a
  simp only [sum_add_distrib,sum_sub_distrib] at a
  unfold Chebyshev.psi
  rw [Nat.floor_natCast,Nat.floor_natCast,
    ← Finset.sum_Ioc_consecutive vonMangoldt (show 0 ≤ 5*k by omega) (by omega)]
  simp only [add_sub_cancel_left]
  rw [factorial_weights (le_refl (30*k)),factorial_weights (m := 15*k) (n := 30*k) (by omega),
    factorial_weights (m := 10*k) (n := 30*k) (by omega),
    factorial_weights (m := 6*k) (n := 30*k) (by omega),
    factorial_weights (m := k) (n := 30*k) (by omega)]
  exact a

lemma sum_log_bounds (hp : 0 < p) :
    (p:ℝ)*log p - p + 1 ≤ (∑ i ∈ range p, log ((i+1:ℕ):ℝ)) ∧
    (∑ i ∈ range p, log ((i+1:ℕ):ℝ)) ≤ (p:ℝ)*log p - p + 1 + log p := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h := log_increment hp
    have k := log_tangent (show 0 < (p:ℝ) by positivity) (show 0 < (p:ℝ)+1 by positivity)
    constructor <;> linarith [ih.1,ih.2]

lemma entropy_30 : 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ≤ 553/20 := by
  rw [show (30:ℝ) = 2*15 by norm_num,log_mul (by norm_num) (by norm_num),
    show (15:ℝ) = 3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num),
    show (6:ℝ) = 2*3 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

lemma psi_rec (hk : 0 < k) :
    Chebyshev.psi (30*k : ℝ) ≤ Chebyshev.psi (5*k : ℝ) + (553/20) * k + 2 * log (30*k) := by
  have kp : 0 < (k:ℝ) := by positivity
  have a := (sum_log_bounds (show 0 < 30*k by omega)).2
  have b := (sum_log_bounds (show 0 < 15*k by omega)).1
  have c := (sum_log_bounds (show 0 < 10*k by omega)).1
  have d := (sum_log_bounds (show 0 < 6*k by omega)).1
  have e := (sum_log_bounds hk).2
  have h := psi_difference k
  push_cast at a b c d e h
  rw [log_mul (by norm_num) kp.ne'] at a b c d
  have l := log_le_log kp (show (k:ℝ) ≤ 30*k by linarith)
  rw [log_mul (by norm_num) kp.ne'] at l ⊢
  linarith [mul_le_mul_of_nonneg_right entropy_30 kp.le]

lemma psi_small (hn : 1 ≤ n) (hi : n < 60) :
    Chebyshev.psi n ≤ 553/500*n + 8*(log n)^2 + 100 := by
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have u : (n:ℝ) < 60 := by exact_mod_cast hi
  have b : log 4 ≤ 3/2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  nlinarith [Chebyshev.psi_le hx,Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg n),sq_nonneg (√(n:ℝ)-log n)]

/-- An elementary explicit bound with leading coefficient 1.106. -/
lemma psi_bound (hn : 1 ≤ n) :
    Chebyshev.psi n ≤ 553/500*n + 8*(log n)^2 + 100 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : n < 60
    · exact psi_small hn hi
    let k := (n+29)/30
    have hk : 0 < k := by unfold k; omega
    have low : (n:ℝ) ≤ 30*k := by
      exact_mod_cast (show n ≤ 30*k by unfold k; omega)
    have high : (30:ℝ)*k ≤ n+29 := by
      exact_mod_cast (show 30*k ≤ n+29 by unfold k; omega)
    have np : (60:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hi
    have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
    have sl := log_le_log (show 0 < 4*(5*(k:ℝ)) by positivity)
      (show 4*(5*(k:ℝ)) ≤ n by linarith)
    have gl := log_le_log (show 0 < 30*(k:ℝ) by positivity)
      (show 30*(k:ℝ) ≤ 2*n by linarith)
    have nl := log_le_log (show (0:ℝ) < 2^5 by norm_num)
      (show (2:ℝ)^5 ≤ n by norm_num; linarith)
    rw [log_mul (by norm_num) (by positivity),show (4:ℝ) = 2*2 by norm_num,
      log_mul (by norm_num) (by norm_num)] at sl
    rw [log_mul (show (2:ℝ) ≠ 0 by norm_num) (by positivity)] at gl
    rw [log_pow] at nl
    norm_num at nl
    have v := pow_le_pow_left₀ (log_nonneg (show 1 ≤ 5*(k:ℝ) by linarith))
      (show log (5*(k:ℝ)) ≤ log n - 1 by linarith [Real.log_two_gt_d9]) 2
    have b := ih (5*k) (by unfold k; omega) (by omega)
    push_cast at b
    exact (Chebyshev.psi_mono low).trans ((psi_rec hk).trans (by
      linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]))

/- An explicit prime count bound from the first two moments -/

/-- A discrete second moment of the logarithmic deficits. -/
lemma second_defect (hp : 1 ≤ p) :
    (∑ q ∈ Icc 1 p, (log p - log q)^2) ≤ 2*(p:ℝ) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    let u := log ((p+1:ℕ):ℝ) - log p
    have nonneg : 0 ≤ u := sub_nonneg.mpr
      (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ p))
    have inc : (p:ℝ)*u ≤ 1 := by unfold u; rw [Nat.cast_succ]; exact log_increment hp
    have t := total_defect (p := p+1) (by omega)
    rw [sum_Icc_succ_top (by omega),sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    rw [sum_Icc_succ_top (by omega),sub_self,add_zero] at t
    have sm := sum_le_sum (s := Icc 1 p)
      (f := fun q : ℕ => (log ((p+1:ℕ):ℝ) - log q)^2)
      (g := fun q : ℕ => (log p - log q)^2 + 2*u*(log ((p+1:ℕ):ℝ) - log q))
      (fun q _ => by unfold u; nlinarith [sq_nonneg (log ((p+1:ℕ):ℝ) - log p)])
    rw [sum_add_distrib,← Finset.mul_sum] at sm
    have le := mul_le_mul_of_nonneg_left t nonneg
    have hcast : ((p+1 : ℕ) : ℝ) - 1 = p := by push_cast; ring
    rw [hcast] at le
    linarith

lemma second_over_primes (hp : 2 ≤ p) :
    (∑ q ∈ p.primesLE, (log p - log q)^2) ≤ 5/4*(p:ℝ) := by
  have t : 1 ≤ (p:ℝ)/2 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have z : 0 < (p:ℝ)/2 := by linarith
  have a := log_le_sub_one_of_pos (show (0:ℝ) < √((p:ℝ)/2)/2 by positivity)
  rw [log_div (by positivity) (by norm_num),log_sqrt z.le] at a
  have b := pow_le_pow_left₀ (log_nonneg t)
    (show log ((p:ℝ)/2) ≤ √((p:ℝ)/2) by linarith [Real.log_two_lt_d9]) 2
  rw [Real.sq_sqrt z.le,log_div (by positivity) (by norm_num)] at b
  linarith [double_defect hp 2,second_defect (show 1 ≤ p by omega)]

lemma weighted_defect (hp : 1 ≤ p) :
    (∑ q ∈ p.primesLE, log q * (log p - log q)) ≤ 7/5*(p:ℝ) := by
  induction p, hp using Nat.le_induction with
  | base =>
    have he : (1:ℕ).primesLE = ∅ := by decide +kernel
    norm_num [he]
  | succ p hp ih =>
    have eq : (∑ q ∈ (p+1).primesLE, log q * (log ((p+1:ℕ):ℝ) - log q)) =
        ∑ q ∈ p.primesLE, log q * (log ((p+1:ℕ):ℝ) - log q) := by
      symm
      apply sum_subset
      · intro q hq
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hq
        exact Nat.mem_primesLE.mpr ⟨by omega,pr⟩
      · intro q hq hq'
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hq
        have lt : p < q := not_le.mp fun h => hq' (Nat.mem_primesLE.mpr ⟨h,pr⟩)
        simp [show q = p+1 by omega]
    have de (q : ℕ) : log q * (log ((p+1:ℕ):ℝ) - log q) =
        log q * (log p - log q) + log q * (log ((p:ℝ)+1) - log p) := by push_cast; ring
    rw [eq]
    simp_rw [de]
    rw [sum_add_distrib,← Finset.sum_mul,theta_primes,Nat.cast_succ]
    have four : log 4 ≤ 7/5 := by
      rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have up := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg p)).trans
      (mul_le_mul_of_nonneg_right four (Nat.cast_nonneg p))
    have v := mul_le_mul_of_nonneg_right up
      (sub_nonneg.mpr (log_le_log (show (0:ℝ) < p by positivity) (by linarith : (p:ℝ) ≤ p+1)))
    linarith [log_increment hp]

lemma pi_theta_sq (hp : 2 ≤ p) :
    (p.primeCounting:ℝ) * (log p)^2 ≤
      Chebyshev.theta p * log p + 53/20*(p:ℝ) := by
  have sq := second_over_primes hp
  have h := add_le_add sq (weighted_defect (show 1 ≤ p by omega))
  have id (q : ℕ) : (log p - log q)^2 + log q * (log p - log q) =
      (log p)^2 - log q * log p := by ring
  rw [← sum_add_distrib] at h
  simp_rw [id] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,count_primes,← Finset.sum_mul,theta_primes] at h
  linarith

lemma pi_explicit (hp : 2 ≤ p) :
    (p.primeCounting:ℝ) * (log p)^2 ≤
      (553/500*p + 8*(log p)^2 + 100) * log p + 53/20*p := by
  have v := (Chebyshev.theta_le_psi _).trans (psi_bound (show 1 ≤ p by omega))
  exact (pi_theta_sq hp).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right v (log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))) _)

lemma moment_test (hn : 1 ≤ n)
    (h : let x := (prime n:ℝ)
         ((553/500*x + 8*(log x)^2 + 100) * log x + 53/20*x) * (↑(prime (n+1) - prime n) : ℝ)
           ≤ x * (log x)^3) :
    prime (n+1)^n < prime n^(n+1) := by
  dsimp only at h
  have b := pi_explicit (two_le n)
  rw [index_eq hn] at b
  have v := (mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (prime (n+1) - prime n))).trans h
  apply test_at_prime hn
  apply le_of_mul_le_mul_right _ (pow_pos (prime_log_pos n) 2)
  linarith

lemma moment_large {x : ℝ} (hx : 0 < x) (l : 530 ≤ log x) :
    (553/500*x + 8*(log x)^2 + 100) * log x + 53/20*x ≤ 10/9 * x * log x := by
  have e : (2:ℝ)^40 ≤ x := by
    by_contra! h
    have w := log_lt_log hx h
    rw [log_pow] at w
    norm_num at w
    linarith [log_two_lt_d9]
  have base : 2048 ≤ x := le_trans (by norm_num) e
  have b : 280900 ≤ (log x)^2 := by nlinarith
  have u : 8*(log x)^2 + 100 ≤ x/10000 := by
    nlinarith [fourth_log base,mul_le_mul_of_nonneg_right b (sq_nonneg (log x))]
  have lp : 0 ≤ log x := by linarith
  linarith [mul_le_mul_of_nonneg_right u lp, mul_le_mul_of_nonneg_left l hx.le]

/-- Nine tenths of a log square suffices once the log reaches 530. -/
lemma nine_tenths (hn : 1 ≤ n) (hl : 530 ≤ log (prime n : ℝ))
    (h : 10 * (↑(prime (n+1) - prime n) : ℝ) ≤ 9 * (log (prime n))^2) :
    prime (n+1)^n < prime n^(n+1) := by
  have px : 0 < (prime n:ℝ) := by exact_mod_cast (isprime n).pos
  have u := moment_large px hl
  have v := prime_log_pos n
  apply moment_test hn
  dsimp only
  linarith [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (prime (n+1) - prime n)),
    mul_le_mul_of_nonneg_left h (show 0 ≤ (prime n:ℝ)*log (prime n) by positivity)]

lemma moment_medium (hx : 5000 ≤ x) (l : 17/2 ≤ log x) :
    (553/500*x + 8*(log x)^2 + 100) * log x + 53/20*x ≤ 8/5 * x * log x := by
  have x0 : 0 ≤ x := by linarith
  have b := fourth_log (show 2048 ≤ x by linarith)
  have s : (log x)^2 ≤ x/50 := by
    nlinarith [mul_le_mul_of_nonneg_right hx x0]
  have u : 8*(log x)^2 + 100 ≤ 9*x/50 := by linarith
  have lp : 0 ≤ log x := by linarith
  linarith [mul_le_mul_of_nonneg_right u lp, mul_le_mul_of_nonneg_left l x0]

lemma medium_start (hx : 0 < x) (l : 0 < log x) (h : 8 * 46 ≤ 5 * (log x)^2) :
    5000 ≤ x ∧ 17/2 ≤ log x := by
  have lo : 8.52 ≤ log x := by nlinarith
  refine ⟨?_, by linarith⟩
  by_contra! hi
  have u := log_lt_log hx hi
  rw [show (5000:ℝ) = 2^3*5^4 by norm_num,log_mul (by norm_num) (by norm_num),
    log_pow,log_pow] at u
  norm_num at u
  linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]

/-- A uniform five-eighths log-square criterion including the small primes. -/
lemma five_eighths (hn : 1 ≤ n)
    (h : 8 * (↑(prime (n+1) - prime n) : ℝ) ≤ 5 * (log (prime n))^2) :
    prime (n+1)^n < prime n^(n+1) := by
  by_cases b : prime (n+1) - prime n ≤ 44
  · exact gap_44 hn b
  have lt := prime_lt hn (Nat.lt_succ_self n)
  have big := later_start hn (lt_of_not_ge b)
  have lo : (46:ℝ) ≤ (↑(prime (n+1) - prime n) : ℝ) := by
    obtain ⟨a,ha⟩ := (isprime n).odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := (isprime (n+1)).odd_of_ne_two (by omega)
    exact_mod_cast (show 46 ≤ prime (n+1) - prime n by omega)
  have px : 0 < (prime n:ℝ) := by exact_mod_cast (isprime n).pos
  have v := prime_log_pos n
  obtain ⟨u,l⟩ := medium_start px v (by linarith)
  apply moment_test hn
  dsimp only
  linarith [mul_le_mul_of_nonneg_right (moment_medium u l)
    (Nat.cast_nonneg (prime (n+1) - prime n)),
    mul_le_mul_of_nonneg_left h (show 0 ≤ (prime n:ℝ)*log (prime n) by positivity)]

/- Transfer between gaps and the number of records -/

/-- The change in the scaled log cost of a fixed gap. -/
lemma cost_change (hx : 0 < x) (h : x ≤ y) (hd : 0 ≤ d) :
    y * (log (y+d) - log y) - x * (log (x+d) - log x)
      ≤ (y-x)/y * (d^2/(x+d)) := by
  have hy := hx.trans_le h
  have h₁ := log_tangent (show 0 < (y+d)*x by positivity)
    (show 0 < y*(x+d) by positivity)
  rw [log_mul (by positivity) hx.ne',log_mul hy.ne' (by positivity)] at h₁
  have h₂ := log_tangent (show 0 < y+d by positivity) hy
  have u := mul_le_mul_of_nonneg_left h₁ hx.le
  have v := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+d by positivity))
  field_simp
  linarith only [u,v]

lemma cost_bound (hx : 2048 ≤ x) (hd : 0 ≤ d)
    (good : x * (log (x+d) - log x) ≤ (log x)^2 - log x - 1 - (383/100) / log x) :
    d^2/(x+d) ≤ 2 := by
  let b := (log x)^2 - log x
  have hp : 0 < x := by linarith
  have l := log_ge_seven hx
  have lp : 0 < log x := by linarith
  have bp : 0 < b := by unfold b; nlinarith
  have s : b^2 ≤ 2 * (x-b) := by
    unfold b
    nlinarith [fourth_log hx,mul_nonneg (show 0 ≤ 2*log x-3 by linarith) (sq_nonneg (log x))]
  have z : 0 < x-b := by nlinarith [sq_pos_of_pos bp]
  have v : x * (log (x+d) - log x) ≤ b := by
    unfold b
    linarith [show 0 < (383/100) / log x by positivity]
  have q := log_tangent hp (show 0 < x+d by positivity)
  have h : d*x ≤ (x+d)*b := by
    linarith [mul_le_mul_of_nonneg_left v (show 0 ≤ x+d by positivity),
      mul_le_mul_of_nonneg_left q hp.le]
  have a : d*b ≤ 2*x := by
    apply le_of_mul_le_mul_right _ z
    linarith [mul_le_mul_of_nonneg_right h bp.le,mul_le_mul_of_nonneg_left s hp.le]
  apply (div_le_iff₀ (show 0 < x+d by positivity)).mpr
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right h hd,
    mul_le_mul_of_nonneg_left a (show 0 ≤ x+d by positivity)]

lemma cost_extension {g : ℝ} (hy : 0 < y) (hd : 0 ≤ d) (hg : 0 ≤ g)
    {t : ℝ} (ht : 0 ≤ t) (h : g-d ≤ t) :
    y * (log (y+g) - log y) ≤ y * (log (y+d) - log y) + t := by
  have yp : 0 < y+d := by positivity
  rcases le_total g d with he | he
  · have u := log_le_log (show 0 < y+g by positivity) (add_le_add_right he y)
    linarith [mul_le_mul_of_nonneg_left u hy.le]
  · have u := log_le_log yp (add_le_add_right he y)
    linarith [log_tangent (show 0 < y+g by positivity) yp,
      mul_nonneg hd (sub_nonneg.mpr u)]

/-- A previous gap at least as large after subtracting log²−3 log
covers the current gap, even when the latter sets an ordinary record. -/
lemma transfer {g : ℝ} (hx : 2048 ≤ x) (h : x ≤ y) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (good : x * (log (x+d) - log x) ≤ (log x)^2 - log x - 1 - (383/100) / log x)
    (earlier : g - ((log y)^2 - 3 * log y) ≤ d - ((log x)^2 - 3 * log x)) :
    y * (log (y+g) - log y) ≤ (log y)^2 - log y - 1 - (383/100) / log y := by
  have xp : 0 < x := by linarith
  have yp := xp.trans_le h
  have l := log_ge_seven hx
  have lp : 0 < log x := by linarith
  have u := log_le_log xp h
  have step : (y-x)/y ≤ log y - log x := by
    rw [div_le_iff₀ yp]
    linarith [log_tangent xp yp]
  have cv := (cost_change xp h hd).trans
    (mul_le_mul_of_nonneg_left (cost_bound hx hd good) (div_nonneg (sub_nonneg.mpr h) yp.le))
  have diff := mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ log y + log x - 3 by linarith)
  have v := cost_extension yp hd hg (t := ((log y)^2 - 3 * log y) - ((log x)^2 - 3 * log x))
    (by linarith) (by linarith)
  have den := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (383/100:ℝ)) lp u
  linarith

lemma distinct_sum (s : Finset ℕ) :
    s.card * (s.card + 45) ≤ ∑ i ∈ s, 2 * (i+23) := by
  let r := range s.card
  have h : (r \ s).card = (s \ r).card := by
    rw [card_sdiff,card_sdiff,inter_comm]
    simp [r]
  have a : (∑ i ∈ r \ s, i) ≤ ∑ i ∈ r \ s, s.card := by
    exact sum_le_sum fun i hi => (mem_range.mp (mem_sdiff.mp hi).1).le
  have b : (∑ i ∈ s \ r, s.card) ≤ ∑ i ∈ s \ r, i := by
    exact sum_le_sum fun i hi => le_of_not_gt fun lt => (mem_sdiff.mp hi).2 (mem_range.mpr lt)
  rw [sum_const,h] at a
  rw [sum_const] at b
  have c : (∑ i ∈ range s.card, i) ≤ ∑ i ∈ s, i := by
    change (∑ i ∈ r, i) ≤ _
    rw [← sum_inter_add_sum_sdiff r s,← sum_inter_add_sum_sdiff s r,inter_comm r s]
    exact Nat.add_le_add_left (a.trans b) _
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,smul_eq_mul]
  by_cases z : s.card = 0
  · simp [z]
  have q := Finset.sum_range_id_mul_two s.card
  nlinarith [congrArg (fun k => s.card*k) (Nat.sub_add_cancel (show 1 ≤ s.card by omega))]

/-- Even without either hypothesis, if s consists of indices tested by H2,
then its cardinal r satisfies r(r+45) ≤ the final prime. -/
lemma record_count {s : Finset ℕ} (sub : s ⊆ Ico 1 (n+1))
    (large : ∀ i ∈ s, 44 < prime (i+1) - prime i)
    (rising : ∀ i ∈ s, ∀ j ∈ s, i < j →
      (↑(prime (i+1) - prime i) : ℝ) - ((log (prime i))^2 - 3 * log (prime i)) <
        (↑(prime (j+1) - prime j) : ℝ) - ((log (prime j))^2 - 3 * log (prime j))) :
    s.card * (s.card + 45) ≤ prime (n+1) := by
  let f := fun i : ℕ => (prime (i+1) - prime i)/2 - 23
  have idx (i) (hi : i ∈ s) := (mem_Ico.mp (sub hi)).1
  have eq (i) (hi : i ∈ s) : 2*(f i+23) = prime (i+1) - prime i := by
    have a := large i hi
    have h := later_start (idx i hi) a
    have u := prime_lt (idx i hi) (Nat.lt_succ_self i)
    obtain ⟨r,hr⟩ := (isprime i).odd_of_ne_two (by omega)
    obtain ⟨t,ht⟩ := (isprime (i+1)).odd_of_ne_two (by omega)
    unfold f
    omega
  have strict (i) (hi : i ∈ s) (j) (hj : j ∈ s) (lt : i < j) : f i < f j := by
    have a := rising i hi j hj lt
    have b := log_ge_seven (show (2048:ℝ) ≤ prime i by
      exact_mod_cast (show 2048 ≤ prime i by have := later_start (idx i hi) (large i hi); omega))
    have c := log_le_log (by exact_mod_cast (isprime i).pos : (0:ℝ) < prime i)
      (show (prime i:ℝ) ≤ prime j by exact_mod_cast prime_mono lt.le)
    have inc : (↑(prime (i+1)-prime i) : ℝ) < ↑(prime (j+1)-prime j) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr c)
        (show 0 ≤ log (prime j) + log (prime i) - 3 by linarith)]
    have v : prime (i+1)-prime i < prime (j+1)-prime j := by exact_mod_cast inc
    rw [← eq i hi,← eq j hj] at v
    omega
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt|e|gt
    · exact ((strict i hi j hj lt).ne he).elim
    · exact e
    · exact ((strict j hj i hi gt).ne he.symm).elim
  have t := distinct_sum (s.image f)
  rw [card_image_of_injOn inj,sum_image inj,sum_congr rfl eq] at t
  have mass := (sum_le_sum_of_subset_of_nonneg (f := fun i =>
    (↑(prime (i+1) - prime i) : ℝ)) sub (by intros; positivity)).trans (gap_mass n)
  exact t.trans (by exact_mod_cast mass)

/- Induction on the earlier gaps and conclusion -/

lemma below_record_threshold (hx : 2048 ≤ x) (hd : 0 ≤ d) (h : 8*d ≤ 5*(log x)^2) :
    x * (log (x+d) - log x) ≤ (log x)^2 - log x - 1 - (383/100) / log x := by
  have xp : 0 < x := by linarith
  have l := log_ge_seven hx
  have lp : 0 < log x := by linarith
  have u := log_tangent (show 0 < x+d by positivity) xp
  have t : (383/100) / log x ≤ 1 := (div_le_iff₀ lp).mpr (by linarith)
  nlinarith

lemma add_gap (i : ℕ) :
    (prime i : ℝ) + (↑(prime (i+1)-prime i) : ℝ) = prime (i+1) := by
  rw [Nat.cast_sub (prime_mono (Nat.le_succ _))]
  ring

lemma record_bound (records : H2) (hn : 1 ≤ n) (big : 44 < prime (n+1) - prime n) :
    (prime n : ℝ) * (log (prime (n+1)) - log (prime n)) ≤
      (log (prime n))^2 - log (prime n) - 1 - (383/100) / log (prime n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have p : (2048:ℝ) ≤ prime n := by
      exact_mod_cast (show 2048 ≤ prime n by have := later_start hn big; omega)
    by_cases h : 8 * (↑(prime (n+1) - prime n) : ℝ) ≤ 5*(log (prime n))^2
    · have v := below_record_threshold p (by positivity) h
      rw [add_gap] at v
      exact v
    by_cases r : ∀ i : ℕ, 1 ≤ i → i < n → 44 < prime (i+1) - prime i →
        (↑(prime (i+1) - prime i) : ℝ) - ((log (prime i))^2 - 3 * log (prime i)) <
          (↑(prime (n+1) - prime n) : ℝ) - ((log (prime n))^2 - 3 * log (prime n))
    · exact records n hn big (lt_of_not_ge h) r
    push Not at r
    obtain ⟨i,hi,lt,b,e⟩ := r
    have a : (2048:ℝ) ≤ prime i := by
      exact_mod_cast (show 2048 ≤ prime i by have := later_start hi b; omega)
    have u := ih i lt hi b
    rw [← add_gap i] at u
    have v := transfer a (show (prime i:ℝ) ≤ prime n by exact_mod_cast prime_mono lt.le)
      (by positivity) (by positivity) u e
    rw [add_gap] at v
    exact v

lemma count_cap (cnt : H1) (hn : 1 ≤ n) (hp : 2521 ≤ prime n) :
    (n:ℝ) * ((log (prime n))^2 - log (prime n) - 1 - (383/100) / log (prime n)) < (prime n:ℝ) * log (prime n) := by
  have l := prime_log_pos n
  have v := cnt (prime n) hp (isprime n)
  rw [index_eq hn] at v
  have e (t : ℝ) (ht : 0 < t) :
      (t - 1 - 1/t - (383/100)/t^2)*t = t^2 - t - 1 - (383/100)/t := by
    field_simp
  rw [← e _ l,← mul_assoc]
  exact mul_lt_mul_of_pos_right v l

lemma power_of_caps (cnt : H1) (records : H2) (hn : 1 ≤ n)
    (h : 44 < prime (n+1) - prime n) :
    prime (n+1)^n < prime n^(n+1) := by
  have cap := count_cap cnt hn (later_start hn h)
  have u := mul_le_mul_of_nonneg_left (record_bound records hn h) (Nat.cast_nonneg (α := ℝ) n)
  apply (log_form (isprime n).pos (isprime (n+1)).pos).mpr
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) (prime n))
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a144104_R1.H2 := by
  intro cnt records n hn
  apply both_of_power hn
  by_cases h : prime (n+1) - prime n ≤ 44
  · exact gap_44 hn h
  by_cases b : 8 * (↑(prime (n+1) - prime n) : ℝ) ≤ 5 * (log (prime n))^2
  · exact five_eighths hn b
  exact power_of_caps cnt records hn (lt_of_not_ge h)

end OMA.R_oeis_a144104_R1_H2_R1
