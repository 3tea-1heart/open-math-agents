import OMAStatements.S_oeis_a007917

-- Reduction oeis-a007917.R3 of A007917: Version 1 of the "previous prime" function: largest prime <= n.
-- Credit: @lee-pedri
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007917_R3


-- Shunia's conjecture (OEIS A007917). The prime-square obstruction is due to
-- @joe-salamy-2. See also @wzwzwz9394's desk note on separating prime squares.
-- The prefix and tail estimates build on the geometric-series approach of
-- @landvaluetaxfan and the earlier Oppermann reduction oeis-a007917.R1.
-- H1 needs the lower Oppermann interval only at prime arguments.
def H1 : Prop := ∀ q : ℕ, q.Prime → ∃ r : ℕ, r.Prime ∧ q * (q - 1) < r ∧ r < q ^ 2

-- A bound on the backward gap with leading constant 2, away from small inputs.
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → ∃ r : ℕ, r.Prime ∧ r ≤ n ∧ (n - r + 4)^2 ≤ 4*r

open OMA.S_oeis_a007917 Finset Real

-- For two coprime factors x,y the totient loses at least x+y-1.
-- For a prime power of exponent ≥ 3 it loses the preceding power.
private lemma loss (k : ℕ) (hk : 11 < k) (hc : ¬ k.Prime)
    (hs : ¬ ∃ q : ℕ, q.Prime ∧ k = q^2) :
    k = 27 ∨ 4*k ≤ (k + 1 - k.totient)^2 := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero | one => omega
  | coprime x y hx hy h _ _ =>
    right
    rw [Nat.totient_mul h]
    have hmul := Nat.mul_le_mul (show x.totient ≤ x-1 by have := Nat.totient_lt x hx; omega)
      (show y.totient ≤ y-1 by have := Nat.totient_lt y hy; omega)
    have hxy : (x-1)*(y-1) + (x+y) = x*y+1 := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y ≠ 0 by omega)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
    have hle : x+y ≤ x*y+1-x.totient*y.totient := by omega
    exact le_trans (by nlinarith [sq_nonneg ((x : ℤ) - y)] : 4*(x*y) ≤ (x+y)^2)
      (Nat.pow_le_pow_left hle 2)
  | prime_pow q e hq he =>
    have h2 := hq.two_le
    obtain _ | _ | _ | e := e
    · omega
    · exact (hc (by simpa using hq)).elim
    · exact (hs ⟨q, hq, rfl⟩).elim
    by_cases h : 4 ≤ q^(e+1)
    · right
      rw [Nat.totient_prime_pow_succ hq, pow_succ q (e+2)]
      have hpow : 4*q ≤ q^(e+2) := by rw [pow_succ]; exact Nat.mul_le_mul_right q h
      have hd : q^(e+2) * (q-1) + q^(e+2) = q^(e+2)*q := by
        rw [← Nat.mul_succ, show (q-1).succ = q by omega]
      have hh : q^(e+2) ≤ q^(e+2)*q+1-q^(e+2)*(q-1) := by omega
      apply le_trans _ (Nat.pow_le_pow_left hh 2)
      nlinarith [Nat.mul_le_mul_left (q^(e+2)) hpow]
    · have he0 : e = 0 := by
        by_contra hn
        have := Nat.pow_le_pow_right (show 0 < q by omega) (show 2 ≤ e+1 by omega)
        nlinarith
      subst e
      simp at h
      interval_cases q <;> norm_num at *

private lemma geom (b : ℝ) (m : ℕ) :
    ∑ k ∈ range m, exp (b + k) ≤ (8/5) * exp (b + m - 1) := by
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ, Nat.cast_succ, show b + (↑m + 1) - 1 = b + m by ring]
    have ht := mul_le_mul_of_nonneg_right (show (8:ℝ)/3 ≤ exp 1 by linarith [exp_one_gt_d9])
      (exp_pos (b + m - 1)).le
    rw [← exp_add, show 1 + (b + m - 1) = b + m by ring] at ht
    linarith

private lemma small (n p : ℕ) (hn : 2 ≤ n) (ht : n < 11)
    (hp : p.Prime) (hle : p ≤ n) (hmax : ∀ q : ℕ, q.Prime → q ≤ n → q ≤ p) :
    ∑ k ∈ Icc 2 n, exp ((k.totient : ℝ) + 1) < exp ((p : ℝ) + 1) := by
  have ht₁ : 2 ≤ p := hp.two_le
  have ht₂ := hmax 3 Nat.prime_three
  have ht₃ := hmax 5 (by norm_num)
  have ht₄ := hmax 7 (by norm_num)
  have ht₅ : (∑ k ∈ Icc 2 n, (272/100 : ℚ)^(k.totient + 1)) < (271/100 : ℚ)^(p + 1) := by
    have table : ∀ i : Fin 11, 2 ≤ i.val →
        (∑ k ∈ Icc 2 i.val, (272/100 : ℚ)^(k.totient + 1)) <
          (271/100 : ℚ)^((if 7 ≤ i.val then 7 else if 5 ≤ i.val then 5 else if 3 ≤ i.val then 3 else 2 : ℕ) + 1) := by
      decide +kernel
    refine lt_of_lt_of_le (table ⟨n, ht⟩ hn) (pow_le_pow_right₀ (by norm_num) ?_)
    change (if 7 ≤ n then 7 else if 5 ≤ n then 5 else if 3 ≤ n then 3 else 2 : ℕ) + 1 ≤ p + 1
    split_ifs <;> omega
  calc
    _ ≤ ∑ k ∈ Icc 2 n, (272/100 : ℝ)^(k.totient + 1) := by
      refine sum_le_sum fun k _ => ?_
      rw [show (k.totient : ℝ) + 1 = ↑(k.totient + 1) * (1 : ℝ) by simp, exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ < (271/100 : ℝ)^(p+1) := by have h := Rat.cast_lt (K := ℝ) |>.mpr ht₅; push_cast at h; exact h
    _ ≤ _ := by
      rw [show (p : ℝ) + 1 = ↑(p + 1) * (1 : ℝ) by simp, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

private lemma uniqueSq {n p : ℕ} (hg : (n - p + 4)^2 ≤ 4*p) :
    ∃ z : ℕ, ∀ q : ℕ, p < q^2 → q^2 ≤ n → q^2 = z := by
  by_cases hs : ∃ q : ℕ, p < q^2 ∧ q^2 ≤ n
  · obtain ⟨q, hq, hqn⟩ := hs
    have aux : ∀ a b : ℕ, p < a^2 → b^2 ≤ n → b ≤ a := by
      intro a b ha hb
      by_contra! h
      have hl := Nat.pow_le_pow_left h 2
      have hd : 2*a ≤ n - p + 4 := by
        rw [show a.succ^2 = a^2 + 2*a + 1 by rw [Nat.succ_eq_add_one]; ring] at hl
        omega
      nlinarith [Nat.pow_le_pow_left hd 2]
    refine ⟨q^2, fun b hb hbn => ?_⟩
    rw [le_antisymm (aux q b hq hbn) (aux b q hb hqn)]
  · exact ⟨0, fun q h h' => (hs ⟨q, h, h'⟩).elim⟩

private lemma tail (hl : H1) (n p k z : ℕ) (hp : p.Prime) (hp' : 11 ≤ p)
    (hg : (n-p+4)^2 ≤ 4*p) (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p)
    (hz : ∀ q : ℕ, p < q^2 → q^2 ≤ n → q^2 = z) (hpk : p < k) (hkn : k ≤ n) :
    exp ((k.totient : ℝ) + 1) ≤ exp ((p:ℝ) - 3 - n + k) +
      (if k = z then exp (p:ℝ) else 0) := by
  by_cases hs : ∃ q : ℕ, q.Prime ∧ k = q^2
  · obtain ⟨q,hq,rfl⟩ := hs
    obtain ⟨r,hr,hlo,hhi⟩ := hl q hq
    have ht := hmax r hr (hhi.le.trans hkn)
    rw [if_pos (hz q hpk hkn), Nat.totient_prime_pow_succ hq 1, pow_one]
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by exact_mod_cast (show q * (q - 1) + 1 ≤ p by omega)))
  · have hcomp : ¬ k.Prime := fun h => hpk.not_ge (hmax k h hkn)
    have hlt : 4*p < (k + 1 - k.totient)^2 := by
      rcases loss k (by omega) hcomp hs with h | h
      · subst k
        have ht : Nat.totient 27 = 18 := by decide
        rw [ht]
        by_cases h : p < 25
        · omega
        interval_cases p <;> norm_num at hp
      · exact lt_of_lt_of_le (by omega) h
    have hgap : n-p+4 < k+1-k.totient :=
      lt_of_not_ge fun h => (hg.trans_lt hlt).not_ge (Nat.pow_le_pow_left h 2)
    have ht : k.totient + 1 + 3 + n ≤ p + k := by omega
    have hc : (k.totient:ℝ) + 1 + 3 + n ≤ (p:ℝ) + k := by exact_mod_cast ht
    apply le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith))
    split <;> positivity

-- Charge the prefix and the ordinary composite tail to two geometric series.
-- Reserve a single exp p for the possible exceptional prime square.
private lemma upper (hl : H1) (hgaps : H2) (n p : ℕ) (hn : 2 ≤ n)
    (hp : p.Prime) (hle : p ≤ n) (hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ p) :
    ∑ k ∈ Icc 2 n, exp ((k.totient : ℝ) + 1) < exp ((p : ℝ) + 1) := by
  by_cases h : n < 11
  · exact small n p hn h hp hle hmax
  have hp' := hmax 11 (by norm_num) (by omega)
  obtain ⟨r,hr,hrn,hg⟩ := hgaps n (by omega)
  have hrp := hmax r hr hrn
  have hd : (n-p+4)^2 ≤ 4*p :=
    (Nat.pow_le_pow_left (show n-p+4 ≤ n-r+4 by omega) 2).trans (by omega)
  obtain ⟨z,hz⟩ := uniqueSq hd
  have hu : Icc 2 n = Icc 2 p ∪ Ioc p n := by
    ext i
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hdj : Disjoint (Icc 2 p) (Ioc p n) := by
    simp only [Finset.disjoint_left, mem_Icc, mem_Ioc]
    omega
  have hfirst : ∑ k ∈ Icc 2 p, exp ((k.totient : ℝ) + 1) ≤ (8/5)*exp (p:ℝ) := by
    calc
      _ ≤ ∑ k ∈ Icc 2 p, exp (0 + (k:ℝ)) := by
        refine sum_le_sum fun k hk => exp_le_exp.mpr ?_
        have ht : k.totient + 1 ≤ k := Nat.totient_lt k (mem_Icc.mp hk).1
        rw [zero_add]
        exact_mod_cast ht
      _ ≤ ∑ k ∈ range (p+1), exp (0 + (k:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
          (fun _ _ _ => (exp_pos _).le)
      _ ≤ _ := by simpa using geom 0 (p+1)
  have hlast : ∑ k ∈ Ioc p n, exp ((k.totient : ℝ) + 1) ≤
      (8/5)*exp ((p:ℝ)-3) + exp (p:ℝ) := by
    refine le_trans (sum_le_sum fun k hk =>
      tail hl n p k z hp hp' hd hmax hz (mem_Ioc.mp hk).1 (mem_Ioc.mp hk).2) ?_
    rw [sum_add_distrib]
    apply add_le_add
    · refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range (n+1))
        (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hk).2))
        (fun _ _ _ => (exp_pos _).le)) ?_
      have hh := geom ((p:ℝ)-3-n) (n+1)
      rw [show (p:ℝ)-3-n + ↑(n+1) - 1 = p-3 by push_cast; ring] at hh
      exact hh
    · rw [sum_ite_eq']
      split <;> first | exact le_rfl | exact (exp_pos _).le
  have he : (27:ℝ)/10 < exp 1 := by linarith [exp_one_gt_d9]
  have hc : 16 ≤ exp (3:ℝ) := by
    rw [show (3:ℝ) = ↑(3:ℕ)*1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (16:ℝ) ≤ (27/10:ℝ)^3) (pow_le_pow_left₀ (by norm_num) he.le _)
  have ht := mul_le_mul_of_nonneg_left hc (exp_pos ((p:ℝ)-3)).le
  rw [← exp_add, sub_add_cancel] at ht
  rw [hu, sum_union hdj, exp_add]
  linarith [mul_lt_mul_of_pos_left he (exp_pos (p:ℝ))]

-- Conversely, even the formula restricted to squares of primes forces H1.
-- Thus under H2 it is enough to settle precisely those arguments.
theorem lower_interval_necessary
    (h : ∀ q : ℕ, q.Prime → (a (q^2) : ℤ) =
      ⌊Real.log (∑ k ∈ Icc 2 (q^2), exp ((k.totient : ℝ) + 1))⌋) : H1 := by
  intro q hq
  have hq2 : 2 ≤ q^2 := by nlinarith [hq.two_le]
  have hb : BddAbove {r : ℕ | r.Prime ∧ r ≤ q^2} := ⟨q^2, fun _ h => h.2⟩
  have hm : (a (q^2)).Prime ∧ a (q^2) ≤ q^2 :=
    Nat.sSup_mem (s := {r : ℕ | r.Prime ∧ r ≤ q^2}) ⟨2, Nat.prime_two, hq2⟩ hb
  refine ⟨a (q^2), hm.1, ?_, lt_of_le_of_ne hm.2 ?_⟩
  · have hc := single_le_sum (f := fun k : ℕ => exp ((k.totient : ℝ) + 1))
      (fun k _ => (exp_pos _).le) (mem_Icc.mpr ⟨hq2,le_rfl⟩)
    have hfloor := (Int.floor_eq_iff.mp (h q hq).symm).2
    rw [Int.cast_natCast] at hfloor
    have ht := exp_lt_exp.mp (hc.trans_lt ((log_lt_iff_lt_exp
      ((exp_pos _).trans_le hc)).mp hfloor))
    rw [Nat.totient_prime_pow_succ hq 1, pow_one, add_lt_add_iff_right] at ht
    exact_mod_cast ht
  · intro he
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ (2 : ℕ)) (he ▸ hm.1 : (q^2).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007917.main := by
  intro hl hg n hn
  have hb : BddAbove {r : ℕ | r.Prime ∧ r ≤ n} := ⟨n, fun _ h => h.2⟩
  have hmem : (a n).Prime ∧ a n ≤ n :=
    Nat.sSup_mem (s := {r : ℕ | r.Prime ∧ r ≤ n}) ⟨2, Nat.prime_two, hn⟩ hb
  have hmax : ∀ r : ℕ, r.Prime → r ≤ n → r ≤ a n :=
    fun r hr hrn => le_csSup hb ⟨hr,hrn⟩
  have low : exp (a n : ℝ) ≤ ∑ k ∈ Icc 2 n, exp ((k.totient : ℝ) + 1) := by
    have ht : (a n).totient + 1 = a n := by
      rw [Nat.totient_prime hmem.1, Nat.sub_one_add_one hmem.1.ne_zero]
    have hc : ((a n).totient : ℝ) + 1 = a n := by exact_mod_cast ht
    simpa only [hc] using single_le_sum
      (f := fun k : ℕ => exp ((k.totient : ℝ) + 1))
      (fun k _ => (exp_pos _).le) (mem_Icc.mpr ⟨hmem.1.two_le,hmem.2⟩)
  have pos := (exp_pos _).trans_le low
  symm
  apply Int.floor_eq_iff.mpr
  rw [Int.cast_natCast]
  exact ⟨(le_log_iff_exp_le pos).mpr low,
    (log_lt_iff_lt_exp pos).mpr (upper hl hg n (a n) hn hmem.1 hmem.2 hmax)⟩

end OMA.R_oeis_a007917_R3
