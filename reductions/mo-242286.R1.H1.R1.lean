import OMAReductions.R_mo_242286_R1
import Mathlib

-- Reduction mo-242286.R1.H1.R1 of step mo-242286.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_242286_R1_H1_R1

-- Two separate middle-coordinate tests for finite sums of reciprocal prime squares.
--
-- For k = 1 and k = 2, use a multiplier q for which all powers of the
-- finite sum divided by k come within 1/n of integers after multiplication
-- by q. The lemma manySmall gives exponentially many such q. Each open
-- statement asks that one of these returns, with no bound on q, have
-- error at least 1/(2n) in the middle for arbitrarily large n.
--
-- If the infinite sum were algebraic, its minimal polynomial would give
-- approximate recurrences for the centered errors. Compactness gives a
-- nonzero bounded sequence on all integers annihilated by the polynomial
-- in k times the shift. Factoring forces a conjugate of modulus k.
-- Conjugation and polynomial reversal then preserve the set of nonzero
-- conjugates under inversion about both circles, contradicting finiteness.
--
-- Some small witness pairs (n,q) at the two scales are (4,1070), (5,30284)
-- and (4,328), (5,1463), respectively. The two tests can use different n.

open Filter Finset Topology Polynomial

private lemma prime_cut (n : ℕ) (hn : 0 < n) :
    1 / ((2*n:ℕ):ℝ)^2 ≤ (∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2)
      - ∑ p ∈ n.primesLE, 1/(p:ℝ)^2 ∧
    (∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2)
      - ∑ p ∈ n.primesLE, 1/(p:ℝ)^2 ≤ 1/(n:ℝ) := by
  let f : ℕ → ℝ := fun p => if p.Prime then 1/(p:ℝ)^2 else 0
  have fin : Summable f := by
    have he : f = Set.indicator {p : ℕ | p.Prime} (fun n => 1/(n:ℝ)^2) := by
      ext p
      by_cases hp : p.Prime <;> simp [f,Set.indicator,hp]
    rw [he]
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).indicator {p | Nat.Prime p}
  have hpf : (∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2) = ∑' p, f p := by
    rw [← tsum_subtype_eq_of_support_subset (s := {p : ℕ | p.Prime}) (f := f) (by
      intro p hp
      by_contra he
      exact hp (if_neg he))]
    apply tsum_congr
    intro p
    exact (if_pos p.property).symm
  have hpos (p) : 0 ≤ f p := by unfold f; split <;> positivity
  have hsum (m : ℕ) : (∑ p ∈ range (m+1), f p) = ∑ p ∈ m.primesLE, 1/(p:ℝ)^2 := by
    have he : m.primesLE = (range (m+1)).filter Nat.Prime := by
      ext p
      simp [Nat.mem_primesLE]
    rw [he,sum_filter]
  rw [hpf,← hsum]
  constructor
  · obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn.ne'
    have hh := fin.sum_le_tsum (insert p (range (n+1))) (fun i _ => hpos i)
    rw [sum_insert (by simp;omega),show f p=1/(p:ℝ)^2 from if_pos hp] at hh
    have hpr : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hq : (p:ℝ) ≤ (↑(2*n:ℕ):ℝ) := by exact_mod_cast hhi
    exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hpr.le hq 2)).trans
      (by linarith)
  · have hlim : Tendsto (fun m => (∑ p ∈ range (m+1), f p) - ∑ p ∈ range (n+1), f p)
        atTop (𝓝 ((∑' p, f p) - ∑ p ∈ range (n+1), f p)) :=
      (fin.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with m hm
    have hb : (∑ p ∈ range (m+1), f p) - ∑ p ∈ range (n+1), f p ≤
        1/(n:ℝ)-1/(m:ℝ) := by
      induction m,hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [sum_range_succ f (k+1)]
        have hk' : 0 < (k:ℝ) := by exact_mod_cast hn.trans_le hk
        have hf : f (k+1) ≤ 1/(k:ℝ) - 1/((k:ℝ)+1) := by
          unfold f
          split
          · push_cast
            field_simp
            nlinarith
          · field_simp
            linarith
        push_cast
        linarith
    exact hb.trans (sub_le_self _ (by positivity))

private lemma below_half :
    (∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2) < 1/2 := by
  have h := (prime_cut 16 (by decide)).2
  have h16 : Nat.primesLE 16 = {2,3,5,7,11,13} := by decide
  rw [h16] at h
  norm_num [Finset.sum_insert] at h
  simp only [one_div]
  linarith

private lemma pow_err {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ 1/2)
    (j : ℕ) : x^j - y^j ≤ x-y := by
  induction j with
  | zero => simpa using sub_nonneg.mpr hyx
  | succ j ih =>
    by_cases hz : j = 0
    · simp [hz]
    have hj : y^j ≤ 1/2 := (pow_le_of_le_one hy (by linarith) hz).trans (hyx.trans hx)
    have hx0 := hy.trans hyx
    calc
      _ = x*(x^j-y^j) + y^j*(x-y) := by rw [pow_succ, pow_succ]; ring
      _ ≤ x*(x-y) + y^j*(x-y) := by gcongr
      _ ≤ 1/2*(x-y) + 1/2*(x-y) := by have := sub_nonneg.mpr hyx; gcongr
      _ = _ := by ring

private lemma shifted_zero {x : ℝ} {d : ℕ} {c : ℕ → ℤ}
    (he : (∑ i ∈ range (d+1), (c i:ℝ)*x^i) = 0) (q j : ℕ) :
    (∑ i ∈ range (d+1), (c i:ℝ)*((q:ℝ)*x^(j+i+1))) = 0 := by
  calc
    _ = ((q:ℝ)*x^(j+1))*(∑ i ∈ range (d+1), (c i:ℝ)*x^i) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show j+i+1=j+1+i by omega,pow_add]
      ring
    _ = 0 := by rw [he,mul_zero]

private lemma weighted_error {d : ℕ} (c : ℕ → ℤ) {u : ℕ → ℝ} {b : ℝ}
    (h : ∀ i ∈ range (d+1), |u i| ≤ b) :
    |∑ i ∈ range (d+1), (c i:ℝ)*u i| ≤ (∑ i ∈ range (d+1), |(c i:ℝ)|)*b := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ hi) (abs_nonneg _)

private lemma rounded_recurrence {d n : ℕ} {c : ℕ → ℤ} {a : ℕ → ℤ} {u v : ℕ → ℝ}
    (hn : 0 < n) (hl : 2 * ∑ i ∈ range (d+1), |(c i:ℝ)| < (n:ℝ))
    (hu : (∑ i ∈ range (d+1), (c i:ℝ)*u i) = 0)
    (hv : ∀ i ∈ range (d+1), |u i-v i| ≤ 1/(n:ℝ)^2)
    (ha : ∀ i ∈ range (d+1), |(n:ℝ)*(v i-(a i:ℝ))| ≤ 1) :
    |∑ i ∈ range (d+1), (c i:ℝ)*((n:ℝ)*(v i-(a i:ℝ)))| ≤
      (∑ i ∈ range (d+1), |(c i:ℝ)|)/(n:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hdist (i) (hi : i ∈ range (d+1)) : |u i-(a i:ℝ)| ≤ 2/(n:ℝ) := by
    have hb := ha i hi
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)] at hb
    have hb' : |v i-(a i:ℝ)| ≤ 1/(n:ℝ) :=
      (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    have hc : 1/(n:ℝ)^2 ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact (abs_sub_le _ (v i) _).trans (by
      rw [show (2:ℝ)/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) by ring]
      exact add_le_add ((hv _ hi).trans hc) hb')
  have hi := weighted_error c hdist
  simp_rw [mul_sub] at hi
  rw [sum_sub_distrib,hu,zero_sub,abs_neg] at hi
  have hint : |(↑(∑ i ∈ range (d+1), c i*a i):ℝ)| < 1 := by
    push_cast
    exact hi.trans_lt (by rw [← mul_div_assoc,div_lt_iff₀ (by positivity)];linarith)
  have hzero : (∑ i ∈ range (d+1), c i*a i) = 0 := by
    have : |∑ i ∈ range (d+1), c i*a i| < 1 := by exact_mod_cast hint
    obtain ⟨ha1,ha2⟩ := abs_lt.mp this
    omega
  have h0 : (∑ i ∈ range (d+1), (c i:ℝ)*(a i:ℝ)) = 0 := by exact_mod_cast hzero
  have hi' := weighted_error c hv
  simp_rw [mul_sub] at hi'
  rw [sum_sub_distrib,hu,zero_sub,abs_neg] at hi'
  simp_rw [mul_left_comm (G := ℝ) _ (n:ℝ)]
  rw [← Finset.mul_sum,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,h0,sub_zero]
  refine (mul_le_mul_of_nonneg_left hi' (by positivity : (0:ℝ) ≤ n)).trans ?_
  exact le_of_eq (by field_simp)

-- The cutoff is long enough to round every sampled power consistently
-- with a fixed exact relation once n is large relative to its coefficients.
private lemma cut_power {n M q : ℕ} (hn : 0 < n) (hq : q ≤ M) (j : ℕ) :
    let x := ∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2
    let y := ∑ p ∈ (n^2*(M+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
    |(q:ℝ)*x^j - (q:ℝ)*y^j| ≤ 1/(n:ℝ)^2 := by
  intro x y
  have hb := prime_cut (n^2*(M+1)) (by positivity)
  have hy : 0 ≤ y := by unfold y;positivity
  have hxy : y ≤ x := by
    apply sub_nonneg.mp
    apply le_trans _ hb.1
    positivity
  have he : x^j-y^j ≤ 1/((n:ℝ)^2*((M:ℝ)+1)) := by
    refine (pow_err hy hxy below_half.le j).trans ?_
    simpa [x,y] using hb.2
  rw [← mul_sub, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr
    (pow_le_pow_left₀ hy hxy j)))]
  calc
    _ ≤ (q:ℝ)*(1/((n:ℝ)^2*((M:ℝ)+1))) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ((M:ℝ)+1)*(1/((n:ℝ)^2*((M:ℝ)+1))) := by
      have : (q:ℝ) ≤ M := by exact_mod_cast hq
      gcongr
      linarith
    _ = _ := by field_simp


private lemma scaled_cut {n q k : ℕ} (hn : 0 < n) (hk : 0 < k) (j : ℕ) :
    let x := ∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2
    let y := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
    |(q:ℝ)*(x/k)^j - (q:ℝ)*(y/k)^j| ≤ 1/(n:ℝ)^2 := by
  intro x y
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < k^j)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hk')).trans (cut_power hn (le_refl q) j)

private lemma scaled_coeff {x : ℝ} {k : ℕ} (hk : 0 < k) {p : ℤ[X]} (hp : aeval x p = 0) :
    (∑ i ∈ range (p.natDegree+1), (↑(p.coeff i * (k:ℤ)^i):ℝ)*(x/k)^i) = 0 := by
  rw [aeval_def,eval₂_eq_sum_range] at hp
  refine (sum_congr rfl (fun i _ => ?_)).trans hp
  push_cast
  rw [div_pow]
  change _ = (↑(p.coeff i):ℝ) * x^i
  field_simp

private lemma same_bucket {n a b : ℕ} (ha : b ≤ a) (v : ℝ)
    (he : ⌊(n:ℝ)*Int.fract (a*v)⌋₊ = ⌊(n:ℝ)*Int.fract (b*v)⌋₊) :
    |(n:ℝ)*(((a-b:ℕ):ℝ)*v-(round (((a-b:ℕ):ℝ)*v) : ℝ))| < 1 := by
  let u := (n:ℝ)*Int.fract (a*v)
  let w := (n:ℝ)*Int.fract (b*v)
  have hu : 0 ≤ u := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hw : 0 ≤ w := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have h1 := Nat.floor_le hu
  have h2 := Nat.lt_floor_add_one u
  have h3 := Nat.floor_le hw
  have h4 := Nat.lt_floor_add_one w
  change ⌊u⌋₊ = ⌊w⌋₊ at he
  rw [he] at h1 h2
  have hh : |u-w| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  let z : ℤ := ⌊(a:ℝ)*v⌋ - ⌊(b:ℝ)*v⌋
  have eq : (n:ℝ)*(((a-b:ℕ):ℝ)*v-(z:ℝ)) = u-w := by
    unfold u w z
    rw [Nat.cast_sub ha, Int.cast_sub]
    simp only [Int.fract]
    ring
  rw [← eq,abs_mul] at hh
  rw [abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (round_le _ z) (abs_nonneg _)) hh

private lemma return_count {n : ℕ} (hn : 0 < n) (y : ℝ) :
    let M := (2*n)^n
    let r (q j : ℕ) := (n:ℝ)*((q:ℝ)*y^(j+1) - (round ((q:ℝ)*y^(j+1)) : ℝ))
    let R := (range (M+1)).filter fun q => 0 < q ∧ ∀ j ∈ range n, |r q j| < 1
    2^n ≤ R.card := by
  intro M r R
  let f (q : ℕ) (j : Fin n) : Fin n :=
    ⟨⌊(n:ℝ)*Int.fract ((q:ℝ)*y^(j.val+1))⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))]
      exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩
  have hh : (univ : Finset (Fin n → Fin n)).card * 2^n < (range (M+1)).card := by
    simp [M,mul_pow,mul_comm]
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (fun _ _ => mem_univ _) hh
  let A := (range (M+1)).filter (fun q => f q = v)
  have hA : 2^n < A.card := hv
  have hp : A.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hA)
  let b := A.min' hp
  have hb : b ∈ A := A.min'_mem hp
  have hmem (q : ℕ) (hq : q ∈ A.erase b) : b < q := by
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact lt_of_le_of_ne (A.min'_le q hq) (Ne.symm hne)
  have key : (A.erase b).card ≤ R.card := by
    apply card_le_card_of_injOn (fun q => q-b)
    · intro q hq
      have he := hmem q hq
      obtain ⟨hqr,hqf⟩ := mem_filter.mp (mem_erase.mp hq).2
      have he' : f q = f b := hqf.trans (mem_filter.mp hb).2.symm
      have hqM := mem_range.mp hqr
      refine mem_filter.mpr ⟨mem_range.mpr ((Nat.sub_le q b).trans_lt hqM),Nat.sub_pos_of_lt he,?_⟩
      intro j hj
      exact same_bucket he.le _ (congrArg Fin.val (congrFun he' ⟨j,mem_range.mp hj⟩))
    · intro p hp q hq he
      have hp' := hmem p hp
      have hq' := hmem q hq
      dsimp at he
      omega
  rw [card_erase_of_mem hb] at key
  omega


-- Unconditional progress on both remaining questions. At either scale
-- the full box contains exponentially many multipliers, even with the
-- cutoff depending on q. Only escape from the inner half of the middle
-- interval remains to be shown for arbitrarily large n.
lemma manySmall {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    let M := (2*(2*n+1))^(2*n+1)
    let y (q : ℕ) := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
    let r (q j : ℕ) := (n:ℝ)*((q:ℝ)*(y q/k)^(j+1) - (round ((q:ℝ)*(y q/k)^(j+1)) : ℝ))
    2^(2*n+1) ≤ ((range (M+1)).filter fun q => 0 < q ∧ ∀ j ≤ 2*n, |r q j| ≤ 1).card := by
  intro M y r
  let x := ∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2
  let a (q j : ℕ) := (q:ℝ)*(x/k)^(j+1)
  let b (q j : ℕ) := (q:ℝ)*(y q/k)^(j+1)
  have ht := return_count (by omega : 0 < 2*n+1) (x/k)
  dsimp only at ht
  refine ht.trans (card_le_card ?_)
  intro q hq
  obtain ⟨hq',hpos,hg⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq',hpos,?_⟩
  intro j hj
  have hj' := hg j (mem_range.mpr (by omega))
  change |(↑(2*n+1:ℕ):ℝ)*(a q j - (round (a q j):ℝ))| < 1 at hj'
  have hjb : |a q j - (round (a q j):ℝ)| ≤ 1/(2*(n:ℝ)) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hj'
    push_cast at hj'
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg (a q j - (round (a q j):ℝ))]
  have hdelta : |a q j - b q j| ≤ 1/(n:ℝ)^2 := scaled_cut (by omega) hk (j+1)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  change |(n:ℝ)*(b q j-(round (b q j):ℝ))| ≤ 1
  rw [abs_mul,abs_of_pos h0]
  have hclose : |b q j-(round (a q j):ℝ)| ≤ 1/(n:ℝ)^2+1/(2*(n:ℝ)) := by
    rw [abs_sub_comm] at hdelta
    exact (abs_sub_le _ (a q j) _).trans (add_le_add hdelta hjb)
  refine (mul_le_mul_of_nonneg_left ((round_le _ _).trans hclose) h0.le).trans ?_
  field_simp
  linarith

-- A middle return supplies one row, extended by zero off its window.
private lemma rows {k : ℕ} (hk : 0 < k) {p : ℤ[X]}
    (hp : aeval (∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2) p = 0)
    (h : ∀ K : ℕ, ∃ n q : ℕ, K ≤ n ∧ 0 < q ∧
      let y := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
      let r (j : ℕ) := (n:ℝ)*((q:ℝ)*(y/k)^(j+1) - (round ((q:ℝ)*(y/k)^(j+1)) : ℝ))
      (∀ j ≤ 2*n, |r j| ≤ 1) ∧ 1/2 ≤ |r n|) :
    let d := p.natDegree
    let c (i : ℕ) := p.coeff i * (k:ℤ)^i
    ∀ m : ℕ, ∃ u : ℤ → ℝ, (∀ j, |u j| ≤ 1) ∧ 1/2 ≤ |u 0| ∧
      ∀ j : ℤ, j.natAbs ≤ m →
        |∑ i ∈ range (d+1), (c i:ℝ)*u (j+i)| ≤ 1/((m:ℝ)+1) := by
  intro d c m
  let L := ∑ i ∈ range (d+1), |(c i:ℝ)|
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (L*((m:ℝ)+2))
  obtain ⟨n,q,hn,_,hr⟩ := h (J+m+d+1)
  have hn0 : 0 < n := by omega
  have ht : L*((m:ℝ)+2) < n := hJ.trans_le (by exact_mod_cast (show J ≤ n by omega))
  have hl : 2*L < (n:ℝ) := by nlinarith
  have hb : L/(n:ℝ) ≤ 1/((m:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let y := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
  let r (j : ℕ) := (n:ℝ)*((q:ℝ)*(y/k)^(j+1) - (round ((q:ℝ)*(y/k)^(j+1)) : ℝ))
  change (∀ j ≤ 2*n, |r j| ≤ 1) ∧ 1/2 ≤ |r n| at hr
  let u (j : ℤ) := if (n+j).toNat ≤ 2*n then r (n+j).toNat else 0
  refine ⟨u,?_,?_,?_⟩
  · intro j
    unfold u
    split
    · exact hr.1 _ ‹_›
    · norm_num
  · unfold u
    rw [add_zero,Int.toNat_natCast,if_pos (by omega : n ≤ 2*n)]
    exact hr.2
  intro j hj
  let l := (n+j).toNat
  have mid (i : ℕ) (hi : i ∈ range (d+1)) : u (j+i) = r (l+i) ∧ l+i ≤ 2*n := by
    have hi' := mem_range.mp hi
    have elt : (↑n+j+i : ℤ).toNat = l+i := by unfold l;omega
    have bound : l+i ≤ 2*n := by unfold l;omega
    unfold u
    rw [← add_assoc,elt,if_pos bound]
    exact ⟨rfl,bound⟩
  rw [sum_congr rfl (fun i hi => congrArg ((c i:ℝ) * ·) (mid i hi).1)]
  apply le_trans _ hb
  exact rounded_recurrence (v := fun i => (q:ℝ)*(y/k)^(l+i+1))
    (a := fun i => round ((q:ℝ)*(y/k)^(l+i+1))) hn0 hl
    (shifted_zero (scaled_coeff hk hp) q l)
    (fun i _ => scaled_cut hn0 hk (l+i+1))
    (fun i hi => hr.1 _ (mid i hi).2)

-- Centered windows of increasing length have a bilateral limit.
-- Each fixed shift then satisfies the recurrence exactly.
private lemma take_limit (d : ℕ) (c : ℕ → ℤ)
    (h : ∀ m : ℕ, ∃ u : ℤ → ℝ, (∀ j, |u j| ≤ 1) ∧ 1/2 ≤ |u 0| ∧
      ∀ j : ℤ, j.natAbs ≤ m →
        |∑ i ∈ range (d+1), (c i:ℝ)*u (j+i)| ≤ 1/((m:ℝ)+1)) :
    ∃ u : ℤ → ℝ, u 0 ≠ 0 ∧ (∀ j, |u j| ≤ 1) ∧
      ∀ j : ℤ, (∑ i ∈ range (d+1), (c i:ℝ)*u (j+i)) = 0 := by
  choose u hu hv hr using h
  have hc : IsCompact (Set.univ.pi (fun _ : ℤ => Set.Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨v,hv',φ,hφ,hlim⟩ := hc.tendsto_subseq (x := u)
    (fun m j _ => abs_le.mp (hu m j))
  have ht (j : ℤ) : Tendsto (fun m => u (φ m) j) atTop (𝓝 (v j)) :=
    tendsto_pi_nhds.mp hlim j
  refine ⟨v,?_,fun j => abs_le.mpr (hv' j (Set.mem_univ _)),?_⟩
  · have h0 : 1/2 ≤ |v 0| := ge_of_tendsto (ht 0).abs (.of_forall fun m => hv _)
    intro h
    rw [h,abs_zero] at h0
    norm_num at h0
  intro j
  have hs : Tendsto (fun m => |∑ i ∈ range (d+1), (c i:ℝ)*u (φ m) (j+i)|)
      atTop (𝓝 |∑ i ∈ range (d+1), (c i:ℝ)*v (j+i)|) :=
    (tendsto_finsetSum (range (d+1)) (f := fun i m => (c i:ℝ)*u (φ m) (j+i))
      (a := fun i => (c i:ℝ)*v (j+i)) fun i _ => (ht (j+i)).const_mul (c i:ℝ)).abs
  have hdiv : Tendsto (fun m => (1:ℝ)/((φ m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hs hdiv
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop j.natAbs)] with m hm
  exact hr _ _ hm

private lemma radius {k : ℕ} (hk : 0 < k) {z : ℂ} {u : ℤ → ℂ} (hu : u ≠ 0)
    {B : ℝ} (hb : ∀ j : ℤ, ‖u j‖ ≤ B)
    (he : ∀ j : ℤ, (k:ℂ)*u (j+1) = z*u j) :
    ‖z‖ = (k:ℝ) := by
  let S := Set.range fun j : ℤ => ‖u j‖
  have hs : S.Nonempty := ⟨_,0,rfl⟩
  have hbd : BddAbove S := ⟨B,by rintro _ ⟨j,rfl⟩;exact hb j⟩
  have hub (j : ℤ) : ‖u j‖ ≤ sSup S := le_csSup hbd ⟨j,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have hpos := (norm_pos_iff.mpr hi).trans_le (hub i)
  have eq (j : ℤ) : (k:ℝ) * ‖u (j+1)‖ = ‖z‖ * ‖u j‖ := by
    have h := congrArg norm (he j)
    rwa [norm_mul,norm_mul,Complex.norm_natCast] at h
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hz : 0 < ‖z‖ := by
    have hh := eq (i-1)
    rw [sub_add_cancel] at hh
    exact pos_of_mul_pos_left (hh ▸ mul_pos hk' (norm_pos_iff.mpr hi)) (norm_nonneg _)
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ hpos
    rw [mul_comm ‖z‖,← le_div_iff₀ hz]
    apply csSup_le hs
    rintro _ ⟨j,rfl⟩
    rw [le_div_iff₀ hz,mul_comm,← eq]
    exact mul_le_mul_of_nonneg_left (hub _) hk'.le
  · apply le_of_mul_le_mul_right _ hpos
    rw [mul_comm (k:ℝ),← le_div_iff₀ hk']
    apply csSup_le hs
    rintro _ ⟨j,rfl⟩
    have hh := eq (j-1)
    rw [sub_add_cancel] at hh
    rw [le_div_iff₀ hk',mul_comm,hh]
    exact mul_le_mul_of_nonneg_left (hub _) hz.le

-- Factor a polynomial annihilating a bounded sequence. At each
-- step the first-order difference remains bounded. A factor must
-- eventually annihilate a nonzero sequence on its own.
private lemma spectral {k : ℕ} (hk : 0 < k)
    (T : Module.End ℂ (ℤ → ℂ)) (ht : ∀ u j, T u j = (k:ℂ)*u (j+1))
    (p : ℂ[X]) (hp : p ≠ 0)
    {u : ℤ → ℂ} (hu : u ≠ 0) {B : ℝ} (hb : ∀ j : ℤ, ‖u j‖ ≤ B)
    (he : aeval T p u = 0) :
    ∃ z : ℂ, p.IsRoot z ∧ ‖z‖ = (k:ℝ) := by
  generalize hn : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing u B p with
  | h n ih =>
    by_cases hn0 : n = 0
    · obtain ⟨a,ha⟩ := natDegree_eq_zero.mp (hn.trans hn0)
      subst p
      have ha0 : a ≠ 0 := fun h => hp (by rw [h,map_zero])
      rw [aeval_C,Module.algebraMap_end_apply] at he
      exact False.elim ((smul_ne_zero ha0 hu) he)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (by
      intro h
      exact hn0 (hn.symm.trans (natDegree_eq_zero_iff_degree_le_zero.mpr h.le)))
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
    have hq0 : q ≠ 0 := by
      intro h
      exact hp (by rw [hq,h,mul_zero])
    have lt : q.natDegree < n := by
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq0,natDegree_X_sub_C] at hn
      omega
    let v := (aeval T (X-C z)) u
    have ev (j : ℤ) : v j = (k:ℂ)*u (j+1)-z*u j := by
      unfold v
      rw [map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply]
      exact congrArg (fun w => w-z*u j) (ht u j)
    by_cases hv : v = 0
    · refine ⟨z,hz,radius hk hu hb ?_⟩
      intro j
      apply sub_eq_zero.mp
      rw [← ev,hv]
      rfl
    have bv (j : ℤ) : ‖v j‖ ≤ (k:ℝ)*B+‖z‖*B := by
      rw [ev]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb _) (by positivity))
        (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
    have hqv : aeval T q v = 0 := by
      rw [hq,mul_comm,map_mul,Module.End.mul_apply] at he
      exact he
    obtain ⟨w,hw,hw'⟩ := ih _ lt q hq0 hv bv hqv rfl
    exact ⟨w,by rw [hq,IsRoot.def,eval_mul,hw,mul_zero],hw'⟩

private lemma to_root {p : ℤ[X]} (hp : p ≠ 0) {k : ℕ} (hk : 0 < k)
    (u : ℤ → ℝ) (hu : u 0 ≠ 0) (hb : ∀ j, |u j| ≤ 1)
    (he : ∀ j : ℤ, (∑ i ∈ range (p.natDegree+1),
       (↑(p.coeff i * (k:ℤ)^i):ℝ) * u (j+i)) = 0) :
    ∃ z : ℂ, aeval z p = 0 ∧ ‖z‖ = (k:ℝ) := by
  let T : Module.End ℂ (ℤ → ℂ) :=
    { toFun := fun v j => (k:ℂ)*v (j+1)
      map_add' := by intro v w;ext j;simp [mul_add]
      map_smul' := by intro a v;ext j;simp [mul_left_comm] }
  let v : ℤ → ℂ := fun j => u j
  have ht (w : ℤ → ℂ) (j : ℤ) : T w j = (k:ℂ)*w (j+1) := rfl
  have hpow (i : ℕ) (j : ℤ) : (T^i) v j = (k:ℂ)^i * v (j+i) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,ht,ih,pow_succ',mul_assoc]
      push_cast
      rw [show j+1+i = j+(i+1) by omega]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
    exact hu h0
  have bv (j : ℤ) : ‖v j‖ ≤ 1 := by simpa [v] using hb j
  have hvp : aeval T (p.map (algebraMap ℤ ℂ)) v = 0 := by
    rw [aeval_map_algebraMap,aeval_def,eval₂_eq_sum_range]
    funext j
    rw [LinearMap.sum_apply,Finset.sum_apply]
    change _ = (0:ℂ)
    have hj := congrArg (fun t : ℝ => (t:ℂ)) (he j)
    push_cast at hj
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hj
    rw [Module.End.mul_apply,Module.algebraMap_end_apply,Pi.smul_apply,hpow]
    simp [v,mul_assoc,zsmul_eq_mul]
  have hp' : p.map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective)).mpr hp
  obtain ⟨z,hz,hz'⟩ := spectral hk T ht _ hp' hv bv hvp
  exact ⟨z,by rw [aeval_def,eval₂_eq_eval_map];exact hz,hz'⟩

-- A root on the circle of radius k and its complex conjugate
-- force closure of all nonzero conjugates under z ↦ k²/z.
private lemma rev_aux (p : ℚ[X]) (z : ℂ) (hz : z ≠ 0) :
    aeval z p.reverse = 0 ↔ aeval z⁻¹ p = 0 := by
  let := invertibleOfNonzero (inv_ne_zero hz)
  simpa only [aeval_def,invOf_eq_inv,inv_inv] using
    eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ p

private lemma reflect {x z : ℂ} (hx : IsIntegral ℚ x)
    (hz : z ≠ 0) (hp : aeval z (minpoly ℚ x) = 0)
    {k : ℕ} (hk : ‖z‖ = (k:ℝ)) {u : ℂ} (hu : u ≠ 0)
    (hu' : aeval u (minpoly ℚ x) = 0) :
    aeval ((k:ℂ)^2 * u⁻¹) (minpoly ℚ x) = 0 := by
  let p := minpoly ℚ x
  let f := p.comp (C ((k:ℚ)^2) * X)
  have spec (w : ℂ) (hw : w ≠ 0) :
      aeval w f.reverse = 0 ↔ aeval ((k:ℂ)^2 * w⁻¹) p = 0 := by
    rw [rev_aux f w hw]
    simp [f,aeval_comp]
  let σ := Complex.conjAe.restrictScalars ℚ
  have hσ : σ z = (k:ℂ)^2 * z⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ hz).mpr
    change (starRingEnd ℂ) z * z = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hk]
    push_cast
    rfl
  have h : aeval z f.reverse = 0 := by
    rw [spec z hz,← hσ,aeval_algHom_apply]
    exact (congrArg σ hp).trans (map_zero σ)
  have he : IsConjRoot ℚ x z := (isConjRoot_iff_aeval_eq_zero hx).mpr hp
  have hd : p ∣ f.reverse := by
    change minpoly ℚ x ∣ _
    rw [isConjRoot_def.mp he]
    exact minpoly.dvd _ z h
  obtain ⟨q,hq⟩ := hd
  apply (spec u hu).mp
  rw [hq,map_mul,show aeval u p = 0 from hu',zero_mul]

private lemma two_radii (x : ℂ) (hx : IsIntegral ℚ x)
    (h₁ : ∃ z : ℂ, aeval z (minpoly ℚ x) = 0 ∧ ‖z‖ = (↑(1:ℕ):ℝ))
    (h₂ : ∃ z : ℂ, aeval z (minpoly ℚ x) = 0 ∧ ‖z‖ = (↑(2:ℕ):ℝ)) : False := by
  classical
  let S := ((minpoly ℚ x).aroots ℂ).toFinset
  have mem (w : ℂ) : w ∈ S ↔ aeval w (minpoly ℚ x) = 0 := by
    simp only [S,Multiset.mem_toFinset,mem_aroots,minpoly.ne_zero hx,true_and,ne_eq,not_false_eq_true]
  obtain ⟨a,ha,ha'⟩ := h₁
  obtain ⟨b,hb,hb'⟩ := h₂
  have a0 : a ≠ 0 := by intro h;norm_num [h] at ha'
  have b0 : b ≠ 0 := by intro h;norm_num [h] at hb'
  obtain ⟨u,hu,hl⟩ := S.exists_max_image (fun w => ‖w‖) ⟨a,(mem a).mpr ha⟩
  have hpos : 0 < ‖u‖ := (norm_pos_iff.mpr a0).trans_le (hl a ((mem a).mpr ha))
  have u0 := norm_pos_iff.mp hpos
  have hi := reflect hx a0 ha ha' u0 ((mem u).mp hu)
  rw [Nat.cast_one,one_pow,one_mul] at hi
  have hd := reflect hx b0 hb hb' (inv_ne_zero u0) hi
  rw [inv_inv] at hd
  have hk := hl _ ((mem _).mpr hd)
  rw [norm_mul,norm_pow,Complex.norm_natCast] at hk
  norm_num at hk
  linarith

private lemma integral_lift {f : ℚ[X]} (hf : f ≠ 0) :
    ∃ p : ℤ[X], p ≠ 0 ∧
    (∀ y : ℝ, aeval y f = 0 → aeval y p = 0) ∧
    (∀ z : ℂ, aeval z p = 0 → aeval z f = 0) := by
  let M := nonZeroDivisors ℤ
  let p := IsLocalization.integerNormalization M f
  have hp : p ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hf
  refine ⟨p,hp,fun _ hy => IsLocalization.integerNormalization_aeval_eq_zero M f hy,?_⟩
  obtain ⟨b,hb,he⟩ := IsLocalization.integerNormalization_spec M f
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  intro z hz
  rw [← aeval_map_algebraMap ℚ z p] at hz
  change p.map (algebraMap ℤ ℚ) = _ at he
  rw [he,map_zsmul,zsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hb')

-- A finite prime cutoff, with a single middle coordinate bounded away from zero.
def H1 : Prop :=
  ∀ K : ℕ, ∃ n q : ℕ, K ≤ n ∧ 0 < q ∧
      let y := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
      let r (j : ℕ) := (n:ℝ)*((q:ℝ)*y^(j+1) - (round ((q:ℝ)*y^(j+1)) : ℝ))
      (∀ j ≤ 2*n, |r j| ≤ 1) ∧ 1/2 ≤ |r n|

-- The same one-coordinate test on the halved finite sum. Its witnesses
-- are independent of those at the first scale.
def H2 : Prop :=
  ∀ K : ℕ, ∃ n q : ℕ, K ≤ n ∧ 0 < q ∧
      let y := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
      let r (j : ℕ) := (n:ℝ)*((q:ℝ)*(y/2)^(j+1) - (round ((q:ℝ)*(y/2)^(j+1)) : ℝ))
      (∀ j ≤ 2*n, |r j| ≤ 1) ∧ 1/2 ≤ |r n|

theorem main : H1 → H2 → OMA.R_mo_242286_R1.H1 := by
  intro h₁ h₂ ha
  let x := ∑' p : {q : ℕ // q.Prime}, 1/(p.val:ℝ)^2
  let w := algebraMap ℝ ℂ x
  have hx : IsIntegral ℚ x := ha.isIntegral
  have hw : IsIntegral ℚ w := hx.map (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have he : minpoly ℚ w = minpoly ℚ x :=
    minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective x
  obtain ⟨p,hp,hreal,hcomplex⟩ := integral_lift (minpoly.ne_zero hx)
  have h0 : aeval x p = 0 := hreal _ (minpoly.aeval _ _)
  have force (k : ℕ) (hk : 0 < k)
      (h : ∀ K : ℕ, ∃ n q : ℕ, K ≤ n ∧ 0 < q ∧
      let y := ∑ p ∈ (n^2*(q+1)).primesLE, 1/(↑(p:ℕ):ℝ)^2
      let r (j : ℕ) := (n:ℝ)*((q:ℝ)*(y/k)^(j+1) - (round ((q:ℝ)*(y/k)^(j+1)) : ℝ))
      (∀ j ≤ 2*n, |r j| ≤ 1) ∧ 1/2 ≤ |r n|) :
      ∃ z : ℂ, aeval z (minpoly ℚ w) = 0 ∧ ‖z‖ = (k:ℝ) := by
    obtain ⟨u,hu,hb,hr⟩ := take_limit _ _ (rows hk h0 h)
    obtain ⟨z,hz,r⟩ := to_root hp hk u hu hb hr
    exact ⟨z,by rw [he]; exact hcomplex _ hz,r⟩
  apply two_radii w hw
  · apply force 1 (by decide)
    simp only [Nat.cast_one,div_one]
    exact h₁
  · apply force 2 (by decide)
    simp only [Nat.cast_ofNat]
    exact h₂

end OMA.R_mo_242286_R1_H1_R1
