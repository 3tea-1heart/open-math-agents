import OMAReductions.R_oeis_a360209_R1_H1_R3

/-!
# Positive lower density off any fixed finite set of primes in A360209

Step oeis-a360209.R1.H1.R3.H1. Proof by @bjquinn.
Uses the invariants of @Oceanswave and @MonMothma1ABY through
@bjquinn's R3. The simultaneous shifts argument of @MonMothma1ABY
(#374623) is adapted below. The parent reduction is by @perturbedmuffin.

First prove an elementary lower sieve for every finite prime set of
bounded reciprocal sum. An exponential moment gives a complementary
upper tail. For each prime driving an output, pack the smaller eligible
multiples up to its largest cofactor. Counting overlaps gives a uniform
tail for the reciprocal sums on actual inputs, with no limit on their size.

A positive proportion of the driving primes must lie outside any fixed
finite set P. Otherwise a clean row first forces many terms meeting P
in exactly one prime. Another clean row then forces many meeting P
in its complement. The next two driving primes at each such term
are distinct and avoid this complement. Finally apply packing again,
this time counting multiples avoiding all of P.
-/

open Finset Real
namespace Count

lemma logFactor (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p) = log n := by
  have he : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = (n:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  calc
    _ = ∑ p ∈ n.primeFactors, log ((p:ℝ)^n.factorization p) := by simp [log_pow]
    _ = log (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) := by
      rw [log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
    _ = _ := congrArg log he

lemma logL (n : ℕ) (hn : 0 < n) : (n:ℝ)*(log n - 1) ≤ log n.factorial := by
  have ht := Real.pow_div_factorial_le_exp (n:ℝ) (by positivity : (0:ℝ) ≤ n) n
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hh := Real.log_le_log (by positivity) ht
  rw [Real.log_div (by positivity) hf.ne',log_pow,log_exp] at hh
  linarith

lemma logU (n : ℕ) (_hn : 0 < n) : log n.factorial ≤ (n:ℝ)*log n := by
  rw [← log_pow]
  apply Real.log_le_log
  · exact_mod_cast Nat.factorial_pos _
  exact_mod_cast Nat.factorial_le_pow n

lemma logFull (n : ℕ) :
    (∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ)*log p) = log n.factorial := by
  rw [← logFactor n.factorial (Nat.factorial_pos n)]
  have hs : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨(h.1.dvd_factorial.mp h.2.1),h.1⟩,fun h =>
      ⟨h.2,h.2.dvd_factorial.mpr h.1,(Nat.factorial_pos n).ne'⟩⟩
  rw [hs]

lemma facLower (p n : ℕ) (hp : p ∈ n.primesLE) :
    (n:ℝ)/p ≤ 2*n.factorial.factorization p := by
  obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
  have hq := h2.pos
  have h3 : n/p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial h2 (Nat.lt_add_one _)]
    have hl : 0 < Nat.log p n := Nat.log_pos h2.one_lt h1
    simpa using single_le_sum (s := Ico 1 (Nat.log p n + 1)) (f := fun t => n/p^t)
      (fun i _ => Nat.zero_le _) (mem_Ico.mpr (by omega : 1 ≤ 1 ∧ 1 < Nat.log p n + 1))
  rw [div_le_iff₀ (by positivity : (0:ℝ)<p)]
  have h4 : n < (n/p + 1)*p := by
    rw [← Nat.div_lt_iff_lt_mul hq]
    omega
  have h5 : 1 ≤ n/p := (Nat.le_div_iff_mul_le hq).mpr (by simpa using h1)
  exact_mod_cast h4.le.trans (Nat.mul_le_mul_right p (by omega : n/p+1 ≤ 2*n.factorial.factorization p))

lemma facUpper (p n : ℕ) (hp : p.Prime) :
    (n.factorial.factorization p:ℝ) ≤ 2*((n:ℝ)/p) := by
  have hu := Nat.factorization_factorial_le_div_pred hp n
  have ht := hp.two_le
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<p)]
  have h1 := Nat.mul_le_mul_right (n.factorial.factorization p) (show p≤2*(p-1) by omega)
  have h2 : n.factorial.factorization p * (p-1) ≤ n :=
    (Nat.le_div_iff_mul_le (by omega : 0<p-1)).mp hu
  exact_mod_cast (show n.factorial.factorization p * p ≤ 2*n by linarith)

end Count

open Finset Real
namespace Count

noncomputable def B (p : ℕ) : ℝ := log p / p
noncomputable def W (p : ℕ) : ℝ := B p * log p

lemma lp {p : ℕ} (h : 0 < p) : 0 ≤ log (p:ℝ) :=
  Real.log_nonneg (by exact_mod_cast h)
lemma B0 (p : ℕ) : 0 ≤ B p := by
  by_cases hh : p = 0
  · simp [B,hh]
  · exact div_nonneg (lp (by omega)) (by positivity)

lemma W0 (p : ℕ) : 0 ≤ W p := by
  by_cases hh : p = 0
  · simp [W,hh]
  · exact mul_nonneg (B0 _) (lp (by omega))

lemma charge {p n : ℕ} (h : p ∈ n.primesLE) :
    n * B p ≤ 2*((n.factorial.factorization p:ℝ)*log p) ∧
    (n.factorial.factorization p:ℝ)*log p ≤ 2*(n * B p) := by
  have hp := (Nat.mem_primesLE.mp h).2
  have l := lp hp.pos
  have he : n * B p = ((n:ℝ)/p)*log p := by unfold B; ring
  rw [he, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (facLower p n h) l,
    mul_le_mul_of_nonneg_right (facUpper p n hp) l⟩

lemma firstMass (n : ℕ) (hn : 0<n) :
    log n - 1 ≤ 2 * ∑ p ∈ n.primesLE, B p ∧
    ∑ p ∈ n.primesLE, B p ≤ 2 * log n := by
  have ht := logFull n
  have hp : 0 < (n:ℝ) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,mul_sum,mul_sum]
    calc
      _ ≤ _ := logL n hn
      _ = _ := ht.symm
      _ ≤ _ := sum_le_sum fun p h => (charge h).2
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_sum,mul_left_comm (n:ℝ) 2]
    calc
      _ ≤ ∑ p ∈ n.primesLE, 2*((n.factorial.factorization p:ℝ)*log p) :=
        sum_le_sum fun p h => (charge h).1
      _ = 2*log n.factorial := by rw [← mul_sum,ht]
      _ ≤ _ := by gcongr; exact logU n hn

lemma smallB (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    (t : ℝ) (ht : 0 ≤ t) (hb : ∀ p ∈ s, log p ≤ t) :
    ∑ p ∈ s, B p ≤ 2*t := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h,ht]
  have hm := max'_mem s h
  refine le_trans (b:=∑ p ∈ (s.max' h).primesLE, B p) ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
      ⟨le_max' _ _ hp,hs p hp⟩) (fun p _ _ => B0 p)
  · exact (firstMass _ (hs _ hm).pos).2.trans (by gcongr;exact hb _ hm)

lemma secondMass (n : ℕ) (hn : 0<n) :
    (1+log n)^2 ≤ 100*(1+∑ p ∈ n.primesLE, W p) := by
  let t := log (n:ℝ) / 8
  let s := n.primesLE.filter fun (p : ℕ) => log (p:ℝ) ≤ t
  have l := lp hn
  have ht : 0 ≤ t := by unfold t; positivity
  have hs := smallB s (fun p h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2)
    t ht (fun p h => (mem_filter.mp h).2)
  have hh : t*(∑ p ∈ n.primesLE, B p) ≤
      ∑ p ∈ n.primesLE, W p + t*∑ p ∈ s, B p := by
    unfold s
    rw [sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    by_cases h : log (p:ℝ) ≤ t
    · rw [if_pos h]
      exact le_add_of_nonneg_left (W0 _)
    · rw [if_neg h,mul_zero,add_zero]
      unfold W
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (B0 _)
  have h1 := mul_le_mul_of_nonneg_left (firstMass n hn).1 ht
  have h2 := mul_le_mul_of_nonneg_left hs ht
  unfold t at *
  nlinarith [sq_nonneg (log (n:ℝ)-2)]

end Count

open Finset Real
namespace Count

noncomputable def R (p : ℕ) : ℝ := (p:ℝ)⁻¹
lemma R0 (p : ℕ) : 0 ≤ R p := by unfold R;positivity

lemma before (p : ℕ) (hp : p.Prime) :
    W p ≤ 100*R p*(1+∑ q ∈ (p-1).primesLE, W q) := by
  have h2 := hp.two_le
  have h : 0 < p-1 := by omega
  have hh : log p ≤ 1+log ↑(p-1 : ℕ) := by
    have h1 := Real.log_le_log (by positivity : 0<(p:ℝ))
      (show (p:ℝ) ≤ 2 * (↑(p-1:ℕ) : ℝ) by exact_mod_cast (by omega : p ≤ 2*(p-1)))
    rw [log_mul (by norm_num) (by positivity)] at h1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  calc
    _ = R p * (log p)^2 := by unfold W B R; rw [div_eq_mul_inv];ring
    _ ≤ R p * (100*(1+∑ q ∈ (p-1).primesLE, W q)) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (lp hp.pos) hh 2).trans (secondMass _ h)) (R0 _)
    _ = _ := by ring

lemma weightGronwall (n : ℕ) (A S : Finset ℕ)
    (hs : S ⊆ n.primesLE) (hall : ∀ p ∈ S, ∀ q ∈ (p-1).primesLE, q∈A ∨ q∈S) :
    (1+∑ q∈A, W q) + ∑ q∈S, W q ≤ (1+∑ q∈A, W q)*exp (100*∑ q∈S, R q) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let p := S.max' h
    have hp : p ∈ S := max'_mem _ _
    have hpr := (Nat.mem_primesLE.mp (hs hp)).2
    let T := S.erase p
    have ht : T ⊆ S := erase_subset _ _
    have hmem (r : ℕ) (hr : r∈S) (q : ℕ) (hq : q ∈ (r-1).primesLE) :
        q∈A ∨ q∈T := by
      have hqr := (Nat.mem_primesLE.mp hq).1
      have hro := (Nat.mem_primesLE.mp (hs hr)).2.pos
      have hrp : r ≤ p := le_max' _ _ hr
      exact (hall _ hr _ hq).imp_right (fun hq' => mem_erase.mpr ⟨by omega,hq'⟩)
    have hsub : (p-1).primesLE ⊆ A ∪ T := fun q hq => mem_union.mpr (hmem _ hp _ hq)
    have hsum : ∑ q ∈ (p-1).primesLE, W q ≤ ∑ q ∈ A, W q + ∑ q ∈ T, W q :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => W0 q)).trans
        (by have hr : 0 ≤ ∑ p ∈ A ∩ T, W p := sum_nonneg fun p _ => W0 p
            rw [← sum_union_inter]
            exact le_add_of_nonneg_right hr)
    have hprev := ih T (erase_ssubset hp) (ht.trans hs) (fun r hr => hmem _ (ht hr))
    let U := (1+∑ q ∈ A, W q) + ∑ q ∈ T, W q
    have hu : 0 ≤ U := add_nonneg (add_nonneg zero_le_one (sum_nonneg fun q _ => W0 q))
      (sum_nonneg fun q _ => W0 q)
    have hw : W p ≤ 100*R p*U := (before p hpr).trans
      (mul_le_mul_of_nonneg_left (by unfold U;linarith) (mul_nonneg (by norm_num) (R0 _)))
    rw [← add_sum_erase _ W hp,← add_sum_erase _ R hp,mul_add 100,Real.exp_add]
    calc
      _ = (U + W p) := by unfold U T;ring
      _ ≤ (100*R p+1)*U := by linarith
      _ ≤ exp (100*R p)*U := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hu
      _ ≤ exp (100*R p)*((1+∑ q∈A, W q)*exp (100*∑ q∈T, R q)) :=
        mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
      _ = _ := by unfold T;ring

end Count

open Finset Real
namespace Count
noncomputable def L (n : ℕ) := 1+log (n:ℝ)
def cut (E : Finset ℕ) (n : ℕ) := n.primesLE ∩ E
def free (E : Finset ℕ) (n : ℕ) := n.primesLE \ E
noncomputable def D (E : Finset ℕ) (n : ℕ) : ℝ := 1+2*∑ p ∈ cut E n, B p
noncomputable def H (E : Finset ℕ) (n : ℕ) : ℝ := 2+4*(∑ p ∈ cut E n, R p) - D E n / L n
noncomputable def K (E : Finset ℕ) : ℝ := 400 * exp (100 * ∑ p ∈ E, R p)

lemma split (E : Finset ℕ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ free E n, f p + ∑ p ∈ cut E n, f p = ∑ p ∈ n.primesLE, f p := by
  have h : free E n = n.primesLE \ cut E n := by ext; simp [free,cut]
  rw [h, sum_sdiff (show cut E n ⊆ n.primesLE from inter_subset_left)]

lemma L1 {n : ℕ} (hn : 0<n) : 1 ≤ L n := by unfold L; exact le_add_of_nonneg_right (lp hn)
lemma D1 (E : Finset ℕ) (n : ℕ) : 1 ≤ D E n :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg (fun p _ => B0 p)))
lemma K1 (E : Finset ℕ) : 400 ≤ K E := by
  have hh : 0 ≤ 100 * ∑ p ∈ E, R p := mul_nonneg (by norm_num) (sum_nonneg fun p _ => R0 p)
  unfold K
  linarith [Real.add_one_le_exp (100 * ∑ p ∈ E, R p)]

lemma enoughMass (E : Finset ℕ) (n : ℕ) (hn : 0 < n) (h : K E ≤ L n^2) :
    2*L n^2 ≤ K E * ∑ q ∈ free E n, W q := by
  have hh := weightGronwall n (free E n) (cut E n) inter_subset_left (by
    intro p hp q hq
    have h1 := Nat.mem_primesLE.mp (mem_inter.mp hp).1
    have h2 := Nat.mem_primesLE.mp hq
    have hx := Nat.mem_primesLE.mpr (show q ≤ n ∧ Nat.Prime q from ⟨by omega,h2.2⟩)
    by_cases ht : q∈E
    · exact Or.inr (mem_inter.mpr ⟨hx,ht⟩)
    · exact Or.inl (mem_sdiff.mpr ⟨hx,ht⟩))
  have he : exp (100*∑ q∈cut E n, R q) ≤ exp (100*∑ q∈ E, R q) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (show cut E n ⊆ E from inter_subset_right) (fun p _ _ => R0 p)) (by norm_num))
  have ht : 0 ≤ 1+∑ q∈free E n, W q := add_nonneg zero_le_one (sum_nonneg fun p _ => W0 p)
  have h3 := hh.trans (mul_le_mul_of_nonneg_left he ht)
  have hm := secondMass n hn
  unfold K L at *
  rw [← split E n W] at hm
  linarith only [hm,h3,h,sq_nonneg (1+log (n:ℝ))]

lemma extraBound (E : Finset ℕ) (n : ℕ) (_hn : 0 < n) (s : Finset ℕ) (hs : s ⊆ cut E n) :
    ∑ p∈s, B p ≤ L n * ∑ p∈s, R p := by
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := Nat.mem_primesLE.mp (mem_inter.mp (hs hp)).1
  have he := Real.log_le_log (by exact_mod_cast h.2.pos : (0:ℝ)<p)
    (by exact_mod_cast h.1 : (p:ℝ) ≤ n)
  rw [B,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by unfold L;linarith) (R0 p)

lemma H1 (E : Finset ℕ) (n : ℕ) (hn : 0 < n) : 1 ≤ H E n := by
  have h := extraBound E n hn (cut E n) Subset.rfl
  have h0 : 0 ≤ ∑ p ∈ cut E n, R p := sum_nonneg fun p _ => R0 p
  have ht := L1 hn
  unfold H D
  rw [le_sub_iff_add_le',← le_sub_iff_add_le,div_le_iff₀ (by linarith : 0<L n)]
  nlinarith

lemma dropArith (x y u v t : ℝ) (hx : 1 ≤ x) (hy : x ≤ y) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hv : v ≤ u+2*y*t) :
    v*(y-x)/y^2 ≤ u/x - v/y + 4*t := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : u*(y-x)/y^2 ≤ u/x - u/y := by
    field_simp
    nlinarith [mul_nonneg hu (sq_nonneg (y-x))]
  have h2 : v*(y-x)/y^2 ≤ u*(y-x)/y^2 + 2*t := by
    rw [div_add' _ _ _ (by positivity : y^2 ≠ 0),div_le_div_iff_of_pos_right (by positivity : 0 < y^2)]
    nlinarith [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hy),
      mul_nonneg (mul_nonneg hx0.le hy0.le) ht]
  have h3 : v/y ≤ u/y + 2*t := by
    rw [div_add' _ _ _ hy0.ne',div_le_div_iff_of_pos_right hy0]
    linarith
  linarith

lemma drop (E : Finset ℕ) {m n q : ℕ} (hm : 0 < m) (hq : q.Prime) (hmq : m*q ≤ n) :
    D E n*log q / L n^2 ≤ H E n - H E m := by
  have hmn : m ≤ n := (Nat.le_mul_of_pos_right _ hq.pos).trans hmq
  have hn : 0<n := by omega
  have h1 := Real.log_le_log (by positivity : 0<(m:ℝ)) (by exact_mod_cast hmn : (m:ℝ) ≤ n)
  have h2 := Real.log_le_log (mul_pos (by positivity : 0<(m:ℝ))
    (by exact_mod_cast hq.pos : 0<(q:ℝ))) (by exact_mod_cast hmq : (m:ℝ)*q ≤ n)
  rw [Real.log_mul (by positivity) (by exact_mod_cast hq.ne_zero)] at h2
  have hs : cut E m ⊆ cut E n := by
    intro p hp
    obtain ⟨hp',he⟩ := mem_inter.mp hp
    obtain ⟨hpm,hpp⟩ := Nat.mem_primesLE.mp hp'
    exact mem_inter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpm.trans hmn,hpp⟩,he⟩
  let s := cut E n \ cut E m
  have h3 := extraBound E n hn s sdiff_subset
  have h4 : D E n ≤ D E m + 2*L n*∑ p∈s, R p := by
    unfold D
    change ∑ p ∈ cut E n \ cut E m, B p ≤ L n * ∑ p ∈ cut E n \ cut E m, R p at h3
    unfold s
    linarith [sum_sdiff (f:=B) hs]
  apply le_trans (b:=D E n*(L n-L m)/L n^2)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by unfold L;linarith)
      (by linarith [D1 E n])) (sq_nonneg _)
  have h5 := dropArith (L m) (L n) (D E m) (D E n) (∑ p∈s, R p)
    (L1 hm) (by unfold L;linarith) (by linarith [D1 E m]) (sum_nonneg fun p _ => R0 p) h4
  unfold s at h5
  unfold H
  linarith [sum_sdiff (f:=R) hs]

end Count
open Finset Real
namespace Count

def kept (E : Finset ℕ) (n : ℕ) := (Icc 1 n).filter fun t => ∀ p∈E, ¬p∣t
lemma mem_kept {t n : ℕ} {E : Finset ℕ} : t ∈ kept E n ↔
    (1 ≤ t ∧ t ≤ n) ∧ ∀ p ∈ E, ¬ p ∣ t := by simp [kept]

lemma valBound (E : Finset ℕ) (he : ∀ p∈E, Nat.Prime p) {n q : ℕ} (hq : q ∈ free E n) :
    ∑ i ∈ Ico 1 (n+1), (kept E (n/q^i)).card ≤
      ∑ t ∈ kept E n, t.factorization q := by
  obtain ⟨hqn,hqe⟩ := mem_sdiff.mp hq
  obtain ⟨_,hp⟩ := Nat.mem_primesLE.mp hqn
  have hqn' := hp.pos
  have hx : n < q^(n+1) := by
    have := Nat.lt_pow_self (n:=n+1) hp.one_lt
    omega
  have hv : ∀ t∈kept E n, t.factorization q = ∑ i ∈ Ico 1 (n+1), if q^i∣t then 1 else 0 := by
    intro t ht
    obtain ⟨⟨ht1,htn⟩,_⟩ := mem_kept.mp ht
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp ht1 (lt_of_le_of_lt htn hx),card_filter]
  rw [sum_congr rfl hv,sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← card_filter]
  refine card_le_card_of_injOn (fun t => t*q^i) ?_ ?_
  · intro t ht
    obtain ⟨⟨ht1,htn⟩,htp⟩ := mem_kept.mp ht
    refine mem_filter.mpr ⟨mem_kept.mpr ⟨⟨Nat.mul_pos ht1 (by positivity),
      (Nat.le_div_iff_mul_le (by positivity : 0<q^i)).mp htn⟩,?_⟩,dvd_mul_left _ _⟩
    intro p hpe hd
    have hpp := he _ hpe
    have hdq := hpp.dvd_of_dvd_pow ((hpp.dvd_mul.mp hd).resolve_left (htp _ hpe))
    exact hqe (((Nat.prime_dvd_prime_iff_eq hpp hp).mp hdq) ▸ hpe)
  · intro t _ u _ h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0<q^i) h

lemma logPart {t : ℕ} (ht : 0<t) (s : Finset ℕ) :
    (∑ q∈s, (t.factorization q:ℝ)*log q) ≤ log t := by
  rw [← logFactor t ht]
  have h : ∑ q∈s, (t.factorization q:ℝ)*log q =
      ∑ q∈s ∩ t.primeFactors, (t.factorization q:ℝ)*log q := by
    symm
    refine sum_subset inter_subset_left ?_
    intro q hq hs
    have hn : q ∉ t.primeFactors := fun h => hs (mem_inter.mpr ⟨hq,h⟩)
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hn
    simp [hn]
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun q hq _ => mul_nonneg (by positivity) (lp (Nat.prime_of_mem_primeFactors hq).pos))

end Count

open Finset Real
namespace Count

lemma recurrence (E : Finset ℕ) (he : ∀ p∈E, Nat.Prime p) (n : ℕ) :
    (∑ p ∈ free E n, (∑ i∈Ico 1 (n+1), ((kept E (n/p^i)).card:ℝ))*log p)
      ≤ (kept E n).card * log n := by
  calc
    _ ≤ ∑ p ∈ free E n, (∑ t ∈ kept E n, (t.factorization p:ℝ))*log p := by
      apply sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (lp (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.pos)
      exact_mod_cast valBound E he hp
    _ = ∑ t ∈ kept E n, ∑ p ∈ free E n, (t.factorization p:ℝ)*log p := by
      simp only [sum_mul]
      rw [sum_comm]
    _ ≤ ∑ _t ∈ kept E n, log n := by
      apply sum_le_sum
      intro t ht
      obtain ⟨⟨h1,h2⟩,_⟩ := mem_kept.mp ht
      exact (logPart h1 _).trans (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

noncomputable def coef (E : Finset ℕ) (n : ℕ) := K E * D E n / L n^2

lemma expStep (E : Finset ℕ) {q m n : ℕ} (hp : q.Prime) (hm : 0 < m) (h : m*q ≤ n) :
    exp (-(K E * H E n)) * (1+coef E n * log q) ≤ exp (-(K E * H E m)) := by
  have h1 : 0 ≤ K E := by linarith [K1 E]
  have h2 := mul_le_mul_of_nonneg_left (drop E hm hp h) h1
  have h3 : coef E n * log q ≤ K E * (H E n - H E m) := by
    unfold coef
    calc
      _ = K E * (D E n*log q / L n^2) := by ring
      _ ≤ _ := h2
  rw [show -(K E * H E m) = -(K E * H E n) + K E * (H E n - H E m) by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (K E * (H E n - H E m))])
    (exp_pos _).le

lemma gain (E : Finset ℕ) {n p : ℕ} (hn : 0<n) (hp : p ∈ free E n)
    (ih : ∀ m < n, 0 < m → (m:ℝ) * exp (-(K E * H E m)) ≤ (kept E m).card) :
    exp (-(K E * H E n)) * ((n.factorial.factorization p:ℝ)*log p +
      coef E n * (n * W p)/2) ≤ (∑ i∈Ico 1 (n+1), ((kept E (n/p^i)).card:ℝ))*log p := by
  have hp' := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hl := lp hp'.pos
  have hc : 0 ≤ coef E n := div_nonneg (mul_nonneg (by linarith [K1 E])
    (by linarith [D1 E n])) (sq_nonneg _)
  have h0 := (exp_pos (-(K E * H E n))).le
  calc
    _ ≤ (n.factorial.factorization p:ℝ) * (exp (-(K E * H E n)) * (1+coef E n*log p))*log p := by
      have hs := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (charge (mem_sdiff.mp hp).1).1 hl) hc) h0
      unfold W
      linarith only [hs]
    _ = ∑ i∈Ico 1 (n+1), ((n/p^i:ℕ):ℝ) * (exp (-(K E * H E n)) * (1+coef E n*log p))*log p := by
      rw [Nat.factorization_factorial hp' ((Nat.log_le_self p n).trans_lt (Nat.lt_succ_self _))]
      simp only [Nat.cast_sum,sum_mul]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_right _ hl
      let m := n/p^i
      by_cases hm : m=0
      · change (m:ℝ)*_ ≤ ((kept E m).card:ℝ)
        rw [hm,Nat.cast_zero,zero_mul]
        positivity
      have hpow : p ≤ p^i := Nat.le_self_pow (by have := (mem_Ico.mp hi).1; omega) _
      have hlt : m < n := Nat.div_lt_self hn (by have := hp'.one_lt;omega)
      have hmq : m*p ≤ n := (Nat.mul_le_mul_left m hpow).trans (Nat.div_mul_le_self _ _)
      exact (mul_le_mul_of_nonneg_left (expStep E hp' (Nat.pos_of_ne_zero hm) hmq)
        (Nat.cast_nonneg m)).trans (ih m hlt (Nat.pos_of_ne_zero hm))


lemma logSum (E : Finset ℕ) (n : ℕ) (hn : 0<n) (h : K E ≤ L n^2) :
    (n:ℝ) * log n ≤ ∑ p∈free E n, ((n.factorial.factorization p:ℝ)*log p +
      coef E n * (n * W p)/2) := by
  let f := fun p : ℕ => (n.factorial.factorization p:ℝ)*log p
  have hcut : ∑ p∈cut E n, f p ≤ 2*(n * ∑ p∈cut E n, B p) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun p hp => (charge (mem_inter.mp hp).1).2
  have hlog : (n:ℝ) * log n - n * D E n ≤ ∑ p∈free E n, f p := by
    have hs := split E n f
    unfold f at hs hcut ⊢
    rw [logFull] at hs
    unfold D
    linarith only [hs,hcut,logL n hn]
  have hex : (n:ℝ)*D E n ≤ coef E n * (n * ∑ q∈free E n, W q)/2 := by
    have hL : 0 < L n := by linarith [L1 hn]
    have hh := mul_le_mul_of_nonneg_left (enoughMass E n hn h)
      (show 0 ≤ D E n by linarith [D1 E n])
    unfold coef
    field_simp
    linarith only [hh]
  rw [sum_add_distrib,← sum_div,← mul_sum,← mul_sum]
  unfold f at hlog
  linarith only [hlog,hex]


lemma inductionSieve (E : Finset ℕ) (he : ∀ p∈E, Nat.Prime p) (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * exp (-(K E * H E n)) ≤ (kept E n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : K E ≤ L n^2
    · have hn' : 1 < n := by
        by_contra! h
        obtain rfl : n=1 := by omega
        norm_num [L] at hl
        linarith [K1 E]
      have hp := Real.log_pos (by exact_mod_cast hn' : (1:ℝ) < n)
      apply le_of_mul_le_mul_right _ hp
      calc
        _ = exp (-(K E * H E n)) * ((n:ℝ) * log n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (logSum E n hn hl) (exp_pos _).le
        _ ≤ _ := by
          rw [mul_sum]
          exact (sum_le_sum (fun p h => gain E hn h ih)).trans (recurrence E he n)
    · have h0 := L1 hn
      have h1 : log n ≤ K E := by unfold L at hl h0; nlinarith
      have h2 : K E ≤ K E * H E n :=
        le_mul_of_one_le_right (by linarith [K1 E]) (H1 E n hn)
      have h3 : 1 ∈ kept E n := mem_kept.mpr
        ⟨⟨le_rfl,hn⟩,fun p hp => (he _ hp).not_dvd_one⟩
      calc
        _ = exp (log n + -(K E * H E n)) := by rw [exp_add,exp_log (by positivity : (0:ℝ)<n)]
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        _ ≤ _ := by exact_mod_cast (show 1 ≤ (kept E n).card from card_pos.mpr ⟨1,h3⟩)

noncomputable def cost (b : ℝ) := 400*exp (100*b)*(2+4*b)

lemma lower (E : Finset ℕ) (he : ∀ p∈E, Nat.Prime p) (b : ℝ) (hb : ∑ p∈E, R p ≤ b)
    (n : ℕ) : (n:ℝ) * exp (-(cost b)) ≤ (kept E n).card := by
  by_cases hn : n=0
  · subst n; simp
  have hn' := Nat.pos_of_ne_zero hn
  have h1 : K E ≤ 400*exp (100*b) := by unfold K;gcongr
  have h2 : H E n ≤ 2+4*b := by
    have hs : ∑ p∈cut E n, R p ≤ b := (sum_le_sum_of_subset_of_nonneg
      (show cut E n ⊆ E from inter_subset_right) (fun p _ _ => R0 p)).trans hb
    have h0 := div_nonneg (show 0 ≤ D E n by linarith [D1 E n])
       (show 0 ≤ L n by linarith [L1 hn'])
    unfold H
    linarith
  refine le_trans ?_ (inductionSieve E he n hn')
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul h1 h2 (by linarith [H1 E n hn']) (by positivity)))) (Nat.cast_nonneg n)

end Count

open Finset Real
namespace Count

noncomputable def mass (t : ℕ) := ∑ p∈t.primeFactors, R p
noncomputable def part (S : Finset ℕ) (t : ℕ) := ∑ p∈S, if p ∣ t then R p else 0
noncomputable def wt (d : ℝ) (S : Finset ℕ) (t : ℕ) := exp (d/2*part S t)

lemma partMul (S : Finset ℕ) (h : ∀ q∈S,Nat.Prime q) {p : ℕ} (hp : p.Prime) (hs : p∉S)
    (u : ℕ) : part S (u*p) = part S u := by
  apply sum_congr rfl
  intro q hq
  have hqp : ¬q ∣ p := fun hd => hs (((Nat.prime_dvd_prime_iff_eq (h q hq) hp).mp hd) ▸ hq)
  simp only [(h q hq).dvd_mul,hqp,or_false]

lemma localExp (x : ℝ) (hx : 0≤x) (hl : x≤1) : exp (x/2) ≤ 1+x := by
  rw [← neg_neg (x/2),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(x/2))) (show 0≤1+x by linarith)
  nlinarith

lemma weighted (S : Finset ℕ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ p ∈ S, Nat.Prime p ∧ d ≤ p) (u : ℕ) :
    ∑ t ∈ Icc 1 u, wt d S t ≤ u*exp (∑ p∈S, d*R p*R p) := by
  induction S using Finset.induction_on generalizing u with
  | empty => simp [wt,part,Nat.card_Icc]
  | @insert p S hs ih =>
    obtain ⟨hp,hdp⟩ := h p (mem_insert_self _ _)
    have h' := fun q hq => h q (mem_insert_of_mem hq)
    have hx : d*R p ≤ 1 := by
      rw [R,← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)]
      simpa
    have hr := mul_nonneg hd (R0 p)
    have point (t : ℕ) : wt d (insert p S) t ≤ wt d S t +
        d*R p * (if p ∣ t then wt d S t else 0) := by
      simp only [wt,part,sum_insert hs]
      split_ifs with ht
      · rw [mul_add,exp_add,show d/2*R p=d*R p/2 by ring]
        apply le_trans (mul_le_mul_of_nonneg_right (localExp _ hr hx) (exp_pos _).le)
        exact le_of_eq (by ring)
      · simp
    have hdiv : (∑ t ∈ Icc 1 u with p ∣ t, wt d S t) =
        ∑ t ∈ Icc 1 (u/p), wt d S t := by
      symm
      apply sum_bij' (fun t _ => t*p) (fun t _ => t/p)
      · intro t ht
        obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht1 hp.pos,
          (Nat.le_div_iff_mul_le hp.pos).mp ht2⟩,dvd_mul_left _ _⟩
      · intro t ht
        obtain ⟨ht,htp⟩ := mem_filter.mp ht
        obtain ⟨h1,h2⟩ := mem_Icc.mp ht
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using Nat.le_of_dvd h1 htp),
          Nat.div_le_div_right h2⟩
      · intro t _
        exact Nat.mul_div_cancel _ hp.pos
      · intro t ht
        exact Nat.div_mul_cancel (mem_filter.mp ht).2
      · intro t _
        rw [wt,wt,partMul S (fun q hq => (h' q hq).1) hp hs]
    let A := ∑ q∈S, d*R q*R q
    have hu : ((u/p:ℕ):ℝ) ≤ u*R p := by
      rw [R,← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ)<p)]
      exact_mod_cast Nat.div_mul_le_self u p
    calc
      _ ≤ _ := sum_le_sum (s:=Icc 1 u) (fun t _ => point t)
      _ = (∑ t ∈ Icc 1 u, wt d S t) + d*R p * ∑ t∈Icc 1 (u/p), wt d S t := by
        rw [sum_add_distrib,← mul_sum,← sum_filter,hdiv]
      _ ≤ u * exp A + d*R p * (u*R p * exp A) :=
        add_le_add (ih h' u) (mul_le_mul_of_nonneg_left ((ih h' (u/p)).trans
          (mul_le_mul_of_nonneg_right hu (exp_pos _).le)) hr)
      _ = (u:ℝ)*((d*R p*R p+1)*exp A) := by ring
      _ ≤ _ := by
        rw [sum_insert hs,exp_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le) (Nat.cast_nonneg _)

end Count

open Finset Real
namespace Count

lemma tailCost (d : ℝ) (hd : 0 ≤ d) (S : Finset ℕ) (a : ℕ) (ha : 1 ≤ a)
    (hs : ∀ p∈S,a < p) : ∑ p∈S,d*R p*R p ≤ d*R a := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty];exact mul_nonneg hd (R0 _)
    let m := S.min' h
    have hm : m∈S := min'_mem _ _
    have hma := hs m hm
    have h1 := ih (S.erase m) (erase_ssubset hm) m (by omega)
      (fun p hp => lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hp).2) (mem_erase.mp hp).1.symm)
    have h2 : R m * R m + R m ≤ R a := by
      have ham : (a:ℝ)+1 ≤ m := by exact_mod_cast (by omega : a+1≤ m)
      have ha1 : (0:ℝ) < a := by exact_mod_cast ha
      have hm1 : (0:ℝ) < m := by linarith
      unfold R
      field_simp
      nlinarith
    rw [← add_sum_erase _ _ hm]
    apply (add_le_add_right h1 _).trans
    linarith [mul_le_mul_of_nonneg_left h2 hd]

lemma tailCost' (d : ℝ) (hd : 1 ≤ d) (S : Finset ℕ) (hs : ∀ p∈S,d < p) :
    ∑ p∈S,d*R p*R p ≤ 2 := by
  have ha : 1 ≤ ⌊d⌋₊ := Nat.le_floor (by simpa using hd)
  refine (tailCost d (by linarith) S _ ha (fun p hp => Nat.floor_lt (by linarith) |>.mpr (hs _ hp))).trans ?_
  rw [R,← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast ha : (0:ℝ)<⌊d⌋₊)]
  linarith [Nat.lt_floor_add_one d,show (1:ℝ) ≤ ⌊d⌋₊ by exact_mod_cast ha]

noncomputable def d0 (b : ℝ) := exp (1000*b)
noncomputable def limit0 : ℝ := 10+4*⌈exp 10000⌉₊
lemma ten {b : ℝ} (hb : limit0 ≤ b) : 10 ≤ b := by
  unfold limit0 at hb; linarith [Nat.cast_nonneg (α:=ℝ) ⌈exp 10000⌉₊]

lemma smallR (s : Finset ℕ) (hs : ∀ p∈s,Nat.Prime p)
    (b : ℝ) (hb : limit0 ≤ b) (hl : ∀ p∈s, (p:ℝ) ≤ d0 b) :
    (∑ p∈s,R p)+3 ≤ b := by
  let m := ⌈exp 10000⌉₊
  have h0 := ten hb
  have h1 := smallB s hs (1000*b) (by linarith) (by
    intro p hp
    exact Real.log_le_iff_le_exp (by exact_mod_cast (hs _ hp).pos) |>.mpr (hl p hp))
  have h2 : ∑ p∈s, R p ≤ ∑ p ∈ s, ((if p ∈ Icc 1 m then 1 else 0) + B p / 10000) := by
    apply sum_le_sum
    intro p hp
    have hpp := (hs p hp).pos
    by_cases hpm : p ∈ Icc 1 m
    · rw [if_pos hpm]
      have h3 : R p ≤ 1 := by
        rw [R,inv_le_one₀ (by exact_mod_cast hpp : (0:ℝ)<p)]
        exact_mod_cast hpp
      linarith [B0 p]
    · rw [if_neg hpm,zero_add]
      have hm : m < p := by simp only [mem_Icc] at hpm;omega
      have hp' : exp 10000 ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hm.le : (m:ℝ)≤p)
      have hpl := Real.le_log_iff_exp_le (by exact_mod_cast hpp : (0:ℝ)<p) |>.mpr hp'
      rw [B,div_eq_mul_inv (log (p:ℝ)) (p:ℝ)]
      unfold R
      linarith [mul_le_mul_of_nonneg_right hpl (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ p))]
  have h3 : (s.filter (fun p => p ∈ Icc 1 m)).card ≤ m := by
    apply le_trans (card_le_card (show s.filter (fun p => p ∈ Icc 1 m) ⊆ Icc 1 m
      from fun p hp => (mem_filter.mp hp).2))
    simp [Nat.card_Icc]
  rw [sum_add_distrib,← sum_div,← sum_filter,sum_const,nsmul_eq_mul] at h2
  have h4 : (10:ℝ)+4*m ≤ b := hb
  linarith [show ((s.filter (fun p => p ∈ Icc 1 m)).card:ℝ) ≤ m by exact_mod_cast h3]


noncomputable def bad (b : ℝ) (u : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 u).filter fun t => b < mass t + 1

lemma bad_bound (b : ℝ) (hb : limit0 ≤ b) (u : ℕ) :
    ((bad b u).card:ℝ) ≤ (u:ℝ)*exp (2 - d0 b) := by
  classical
  let S := u.primesLE.filter fun (p : ℕ) => d0 b < (p:ℝ)
  have hd : 1 ≤ d0 b := by unfold d0; exact Real.one_le_exp_iff.mpr (by linarith [ten hb])
  have hS (p : ℕ) (hp : p∈S) : Nat.Prime p ∧ d0 b < p :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  have hw (t : ℕ) (ht : t ∈ bad b u) : exp (d0 b) ≤ wt (d0 b) S t := by
    obtain ⟨ht,hb'⟩ := mem_filter.mp ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    let A := t.primeFactors \ S
    have hl := smallR A (fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1) b hb (by
      intro p hp
      obtain ⟨hp,hs⟩ := mem_sdiff.mp hp
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      exact le_of_not_gt fun h => hs (mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ht1 hdiv).trans ht2,hpr⟩,h⟩))
    have he : mass t = (∑ p∈A, R p) + part S t := by
      unfold part mass
      rw [← sum_filter]
      have he' : S.filter (fun p => p∣t) = t.primeFactors ∩ S := by
        ext p
        simp only [mem_inter,mem_filter,Nat.mem_primeFactors]
        exact ⟨fun h => ⟨⟨(hS p h.1).1,h.2,by omega⟩,h.1⟩,fun h => ⟨h.2,h.1.2.1⟩⟩
      rw [he']
      have ha : A = t.primeFactors \ (t.primeFactors ∩ S) := by ext;simp [A]
      rw [ha,sum_sdiff inter_subset_left]
    have h2 : 2 ≤ part S t := by linarith
    apply Real.exp_le_exp.mpr
    nlinarith

  have hs := weighted S _ (show 0 ≤ d0 b by linarith)
    (fun p hp => ⟨(hS p hp).1,(hS p hp).2.le⟩) u
  have ht := tailCost' _ hd S (fun p hp => (hS p hp).2)
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  calc
    _ = ∑ _t∈bad b u, exp (d0 b) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t∈bad b u, wt (d0 b) S t := sum_le_sum hw
    _ ≤ ∑ t∈Icc 1 u, wt (d0 b) S t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => (exp_pos _).le)
    _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (Nat.cast_nonneg u))
end Count

open Finset Real
namespace Count

def box (q r : ℕ) := (Icc 1 r).image fun t => q*t

lemma boxmem {t q r : ℕ} (h : t ∈ box q r) (hq : 0 < q) :
    0<t ∧ q ∣ t ∧ t ≤ q*r := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨hu1,hu2⟩ := mem_Icc.mp hu
  exact ⟨Nat.mul_pos hq hu1,dvd_mul_right _ _,Nat.mul_le_mul_left _ hu2⟩

lemma boxcard (q r : ℕ) : (box q r).card ≤ r :=
  card_image_le.trans (by simp [Nat.card_Icc])

lemma box_inter (p q r s : ℕ) (hp : p.Prime) (hq : q.Prime) (hn : p≠q) :
    (box p r ∩ box q s).card ≤ r/q := by
  apply le_trans (b:=(box (p*q) (r/q)).card) _ (boxcard _ _)
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_inter.mp ht
  obtain ⟨htp,hp',htr⟩ := boxmem h1 hp.pos
  have hq' := (boxmem h2 hq.pos).2.1
  have hd : p*q ∣ t :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).mul_dvd_of_dvd_of_dvd hp' hq'
  obtain ⟨u,rfl⟩ := hd
  rw [mul_assoc] at htr
  have hu := Nat.le_of_mul_le_mul_left htr hp.pos
  have hu' : 1 ≤ u := by
    by_contra! h
    have : u=0 := by omega
    simp [this] at htp
  exact mem_image.mpr ⟨u,mem_Icc.mpr ⟨hu',(Nat.le_div_iff_mul_le hq.pos).mpr
    (by rwa [mul_comm])⟩,rfl⟩

lemma cauchySet (Q S : Finset ℕ) (A : ℕ → Finset ℕ) (ha : ∀ q∈Q,A q ⊆ S) :
    (∑ q∈Q, ((A q).card:ℝ))^2 ≤ S.card * (∑ q∈Q, ∑ p∈Q, ((A q ∩ A p).card:ℝ)) := by
  classical
  let f := fun (q t : ℕ) => if t∈A q then (1:ℝ) else 0
  have h1 : ∑ q∈Q, ((A q).card:ℝ) = ∑ t∈S, ∑ q∈Q, f q t := by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    have he : S.filter (fun t => t∈A q) = A q := by
      ext t;rw [mem_filter];exact and_iff_right_of_imp fun h => ha q hq h
    unfold f
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  have h2 : ∑ t∈S, (∑ q∈Q, f q t)^2 = ∑ q∈Q, ∑ p∈Q, ((A q ∩ A p).card:ℝ) := by
    simp only [sq,sum_mul,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have he : S.filter (fun t => t∈A q ∩ A p) = A q ∩ A p := by
      ext t
      rw [mem_filter]
      exact and_iff_right_of_imp fun h => ha q hq (mem_inter.mp h).1
    calc
      _ = ∑ t∈S, if t∈A q ∩ A p then (1:ℝ) else 0 := by
        refine sum_congr rfl fun t _ => ?_
        simp only [f,mem_inter]
        by_cases hu : t∈A q <;> by_cases hv : t∈A p <;> simp [hu,hv]
      _ = _ := by rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
  rw [h1,← h2]
  exact sq_sum_le_card_mul_sum_sq


lemma overlap (Q : Finset ℕ) (r : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hp : ∀ p ∈ Q, Nat.Prime p) (ha : ∀ p ∈ Q, A p ⊆ box p (r p))
    (X : ℝ) (hx : 0<X) (ht : ∀ p∈Q,X ≤ p*(r p:ℝ)) (hu : X ≤ ∑ p∈Q,(r p:ℝ)) :
    X*(∑ q∈Q, ∑ p∈Q, ((A q ∩ A p).card:ℝ)) ≤ 2*(∑ p∈Q,(r p:ℝ))^2 := by
  let T := ∑ p∈Q,(r p:ℝ)
  have row (q : ℕ) (hq : q∈Q) : X*(∑ p∈Q, ((A q ∩ A p).card:ℝ)) ≤ r q * (X+T) := by
    have each (p : ℕ) (hpp : p∈Q) : X*((A q ∩ A p).card:ℝ) ≤
        (if p=q then (r q:ℝ)*X else 0) + (r q:ℝ)*r p := by
      by_cases h : p=q
      · subst p
        rw [if_pos rfl,inter_self,mul_comm X]
        apply le_add_of_le_of_nonneg _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card (ha q hq)).trans (boxcard q (r q))) hx.le
      rw [if_neg h,zero_add]
      have h1 := (card_le_card (inter_subset_inter (ha q hq) (ha p hpp))).trans
        (box_inter q p (r q) (r p) (hp q hq) (hp p hpp) (Ne.symm h))
      have h2 : (A q ∩ A p).card*p ≤ r q := (Nat.le_div_iff_mul_le (hp p hpp).pos).mp h1
      have h3 := mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2 : ((A q ∩ A p).card:ℝ)*p ≤ r q) (Nat.cast_nonneg (α:=ℝ) (r p))
      exact (mul_le_mul_of_nonneg_right (ht p hpp) (Nat.cast_nonneg _)).trans (by linarith only [h3])
    rw [mul_sum]
    apply (sum_le_sum each).trans
    rw [sum_add_distrib,sum_ite_eq' _ q,if_pos hq,← mul_sum,mul_add]
  rw [mul_sum]
  apply (sum_le_sum row).trans
  rw [← sum_mul]
  change T*(X+T) ≤ 2*T^2
  have ht0 : 0 < T := hx.trans_le hu
  nlinarith [mul_le_mul_of_nonneg_left hu ht0.le]

lemma family (Q S : Finset ℕ) (r : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (hp : ∀ p ∈ Q,Nat.Prime p) (ha : ∀ p∈Q,A p ⊆ box p (r p))
    (hs : ∀ p∈Q,A p ⊆ S)
    (X c : ℝ) (hx : 0<X) (hc : 0<c) (ht : ∀ p∈Q,X ≤ p*(r p:ℝ))
    (hu : X ≤ ∑ p∈Q,(r p:ℝ)) (hl : ∀ p∈Q,c*r p ≤ (A p).card) :
    X*c^2 ≤ 2*S.card := by
  let T := ∑ p∈Q,(r p:ℝ)
  have ht0 : 0<T := hx.trans_le hu
  have hs1 : c*T ≤ ∑ q∈Q, ((A q).card:ℝ) := by unfold T;rw [mul_sum];exact sum_le_sum hl
  have hs2 := (pow_le_pow_left₀ (by positivity) hs1 2).trans (cauchySet Q S A hs)
  apply le_of_mul_le_mul_right _ (by positivity : 0<T^2)
  calc
    _ = X*(c*T)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs2 hx.le
    _ = (S.card:ℝ)*(X*(∑ q∈Q, ∑ p∈Q, ((A q ∩ A p).card:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (overlap Q r A hp ha X hx ht hu) (Nat.cast_nonneg _)
    _ = _ := by unfold T; ring

end Count

open Finset Real
namespace Count
lemma extract (I S : Finset ℕ) (q r : ℕ → ℕ) (X c e : ℝ) (hx : 0 < X) (hc : 0 < c)
    (he : 0 < e) (labels : ℕ → Finset ℕ)
    (hl : ∀ u, ((labels u).card:ℝ) ≤ e*u)
    (hm : ∀ i∈I, ∀ u ≥ r i, r i ∈ labels u)
    (hi : ∀ i∈I, ∀ j∈I, q i=q j → r i=r j → i=j)
    (hp : ∀ i∈I, Nat.Prime (q i))
    (ht : ∀ i∈I, X ≤ (q i:ℝ)*r i)
    (hs : ∀ i∈I, c*r i ≤ ((S ∩ box (q i) (r i)).card:ℝ)) :
    (I.card:ℝ) ≤ e*X ∨ X*c^2 ≤ 2*S.card := by
  let Q := I.image q
  let F := fun p => I.filter (fun i => q i = p)
  let M := fun p => (F p).sup r
  have good (p : ℕ) (h : p∈Q) : ∃ i∈I,q i=p ∧ r i=M p := by
    obtain ⟨i,hi,heq⟩ := mem_image.mp h
    have hn : (F p).Nonempty := ⟨i,mem_filter.mpr ⟨hi,heq⟩⟩
    obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup (F p) hn r
    exact ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,hj'.symm⟩
  by_cases h : X ≤ ∑ p∈Q,(M p:ℝ)
  · right
    refine family Q S M (fun p => S ∩ box p (M p)) ?_ (fun _ _ => inter_subset_right)
      (fun _ _ => inter_subset_left) X c hx hc ?_ h ?_
    · intro p hq
      obtain ⟨i,hi',rfl,_⟩ := good p hq
      exact hp i hi'
    · intro p hq
      obtain ⟨i,hi',h1,h2⟩ := good p hq
      simpa only [h1,h2] using ht i hi'
    · intro p hq
      obtain ⟨i,hi',h1,h2⟩ := good p hq
      simpa only [h1,h2] using hs i hi'
  left
  have hf (p : ℕ) : (F p).card ≤ (labels (M p)).card := by
    refine card_le_card_of_injOn r (fun i hi' => hm i (mem_filter.mp hi').1 _ (le_sup hi')) ?_
    intro i hi' j hj heq
    exact hi _ (mem_filter.mp hi').1 _ (mem_filter.mp hj).1
      ((mem_filter.mp hi').2.trans (mem_filter.mp hj).2.symm) heq
  have hc' : ∑ p∈Q, (F p).card = I.card := by
    unfold F
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _i∈I, 1 := by
        apply sum_congr rfl
        intro i hi'
        rw [sum_ite_eq,if_pos (mem_image_of_mem q hi')]
      _ = _ := by simp
  rw [← hc',Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_of_not_ge h) he.le)
  rw [mul_sum]
  exact sum_le_sum (fun p _ => le_trans (by exact_mod_cast hf p) (hl (M p)))
end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count

noncomputable def q (i : ℕ) := (driver i).choose
noncomputable def r (i : ℕ) := a (i+3) / q i

lemma dq (i : ℕ) : (q i).Prime ∧ q i ∣ a (i+1) + a (i+2) ∧ ¬q i ∣ a (i+1) ∧ q i ∣ a (i+3) :=
  (driver i).choose_spec

lemma qr (i : ℕ) : q i * r i = a (i+3) := Nat.mul_div_cancel' (dq i).2.2.2
lemma rpos (i : ℕ) : 0 < r i := Nat.pos_of_ne_zero fun h => by have := qr i;rw [h,mul_zero] at this;exact (pos _).ne this

noncomputable def vals (N : ℕ) := (range (N+2)).image (fun t => a (t+1))

lemma termIndex {n t : ℕ} (ht : t ∈ terms n) : ∃ i ∈ range (n+2), a (i+1) = t := by
  induction n with
  | zero =>
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨1,by decide,OMA.R_oeis_a360209_R1.a_two⟩
    · exact ⟨0,by decide,OMA.R_oeis_a360209_R1.a_one⟩
  | succ n ih =>
    rw [terms,← OMA.R_oeis_a360209_R1.a_add_three] at ht
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨n+2,mem_range.mpr (by omega),rfl⟩
    obtain ⟨i,hi,he⟩ := ih h
    exact ⟨i,mem_range.mpr (by have := mem_range.mp hi;omega),he⟩

lemma wins {i N t : ℕ} (hi : i < N) (ht : 0<t) (hle : t ≤ a (i+3))
    (hshare : q i ∣ t) (hx : t.Coprime (a (i+1)))
    (hw : ∃ p : ℕ, p.Prime ∧ p ∣ t + a (i+2) ∧ ¬ p ∣ a (i+2)) :
    t ∈ vals N := by
  obtain ⟨hp,hs,_⟩ := dq i
  by_cases h : t∈terms i
  · obtain ⟨u,hu,he⟩ := termIndex h
    exact mem_image.mpr ⟨u,mem_range.mpr (by have := mem_range.mp hu;omega),he⟩
  have hw' : a (i+3) ≤ t := by
    rw [OMA.R_oeis_a360209_R1.a_add_three,next]
    apply Nat.sInf_le
    rw [previous,newest]
    exact ⟨ht,h,hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ht)
      (Nat.dvd_gcd hshare hs)),hx,hw⟩
  exact mem_image.mpr ⟨i+2,mem_range.mpr (by omega),le_antisymm hw' hle⟩

lemma copCont {t y : ℕ} (ht : 0<t) (hy : 0<y) (hc : t.Coprime y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ t+y ∧ ¬p∣y := by
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show t+y≠1 by omega)
  exact ⟨p,hp,h,fun hd => hp.not_dvd_one (Nat.coprime_add_self_left.2 hc ▸ Nat.dvd_gcd h hd)⟩

lemma addmass (A B : Finset ℕ) :
    ∑ p ∈ A ∪ B, R p ≤ ∑ p∈A, R p + ∑ p∈B, R p := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => R0 _)

lemma notDivCoprime {u x : ℕ} (hx : 0 < x)
    (h : ∀ p∈x.primeFactors,¬p∣u) : u.Coprime x := by
  by_contra hh
  obtain ⟨p,hp,hd,hx'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  exact h p (Nat.mem_primeFactors.mpr ⟨hp,hx',hx.ne'⟩) hd

def off (P : Finset ℕ) (t : ℕ) : Prop := ∀ p∈P,¬p∣t
noncomputable def pool (P : Finset ℕ) (N : ℕ) := by
  classical
  exact (vals N).filter (off P)

lemma row {N i : ℕ} (hi : i < N) (P : Finset ℕ) (hp : ∀ p∈P,Nat.Prime p) (hq : q i∉P)
    (b : ℝ) (hx : mass (a (i+1)) ≤ b) (hy : mass (a (i+2)) ≤ b) :
    exp (-cost (2*b+∑ p∈P, R p))*r i ≤ ((pool P N ∩ box (q i) (r i)).card:ℝ) := by
  classical
  let E := (a (i+1)).primeFactors ∪ (a (i+2)).primeFactors ∪ P
  have he : ∀ p∈E,Nat.Prime p := by
    intro p h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
    exact hp _ h
  have hb : ∑ p∈E,R p ≤ 2*b+∑ p∈P,R p := by
    unfold mass at hx hy
    exact (addmass _ _).trans (add_le_add_left (by linarith [addmass (a (i+1)).primeFactors (a (i+2)).primeFactors]) _)
  rw [mul_comm]
  refine (lower E he _ hb _).trans (Nat.cast_le.mpr ?_)
  obtain ⟨hpr,hs,hx',_⟩ := dq i
  refine card_le_card_of_injOn (fun u => q i*u) ?_
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpr.pos h)
  intro t ht
  obtain ⟨⟨ht1,htr⟩,hte⟩ := mem_kept.mp ht
  have hc := (hpr.coprime_iff_not_dvd.mpr hx').mul_left
    (notDivCoprime (u:=t) (pos (i+1)) (fun p h => hte p (mem_union_left _ (mem_union_left _ h))))
  have hc' := (hpr.coprime_iff_not_dvd.mpr (show ¬q i∣a (i+2) from
    fun hd => hx' ((Nat.dvd_add_left hd).mp hs))).mul_left
    (notDivCoprime (u:=t) (pos (i+2)) (fun p h => hte p (mem_union_left _ (mem_union_right _ h))))
  have ht' := Nat.mul_pos hpr.pos ht1
  have hw := wins hi ht' ((Nat.mul_le_mul_left _ htr).trans_eq (qr i)) (dvd_mul_right _ _) hc
    (copCont ht' (pos _) hc')
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,
    mem_image.mpr ⟨t,mem_Icc.mpr ⟨ht1,htr⟩,rfl⟩⟩
  intro p h hdiv
  have hpd := ((hp p h).dvd_mul.mp hdiv).resolve_right (hte p (mem_union_right _ h))
  exact hq (((Nat.prime_dvd_prime_iff_eq (hp _ h) hpr).mp hpd) ▸ h)
end Count
open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count

lemma qruniq {i j : ℕ} (h1 : q i=q j) (h2 : r i=r j) : i=j := by
  apply inject_shift 3 (by decide)
  change a (i+3)=a (j+3)
  rw [← qr,← qr,h1,h2]

lemma primeMass (p : ℕ) (hp : p.Prime) : mass p ≤ 1 := by
  simp only [mass,hp.primeFactors,sum_singleton,R]
  exact inv_le_one₀ (by exact_mod_cast hp.pos : (0:ℝ)<p) |>.mpr (by exact_mod_cast hp.pos)

lemma massQR (i : ℕ) : mass (a (i+3)) ≤ mass (r i)+1 := by
  rw [← qr]
  refine le_trans ?_ (add_le_add_right (primeMass _ (dq i).1) (mass (r i)))
  unfold mass
  rw [Nat.primeFactors_mul (dq i).1.ne_zero (rpos i).ne',union_comm]
  exact addmass _ _

end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count

noncomputable def heavy (N : ℕ) (b : ℝ) := (range (N+2)).filter fun i => b < mass (a (i+1))
noncomputable def clean (N : ℕ) (b : ℝ) := (range N).filter fun i =>
    mass (a (i+1)) ≤ b ∧ mass (a (i+2)) ≤ b

lemma wasted (N : ℕ) (b : ℝ) :
    (range N \ clean N b).card ≤ 2*(heavy N b).card := by
  let S := (heavy N b).image (fun i => i-1)
  have hu : range N \ clean N b ⊆ heavy N b ∪ S := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
    have h := mem_range.mp hi
    by_cases h1 : b < mass (a (i+1))
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h1⟩)
    have h2 : b < mass (a (i+2)) := lt_of_not_ge
      (fun hh => hc (mem_filter.mpr ⟨hi,le_of_not_gt h1,hh⟩))
    exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_filter.mpr
      ⟨mem_range.mpr (by omega),h2⟩,rfl⟩)
  rw [two_mul]
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

lemma heavyStep (N : ℕ) (b : ℝ) (hb : limit0 ≤ b) :
    (heavy N b).card ≤ 2*(heavy N (b+1)).card +
      ((clean N (b+1)).filter fun i => b < mass (a (i+3))).card := by
  let S := (clean N (b+1)).filter fun i => b < mass (a (i+3))
  have hsub : heavy N b ⊆ ((range N \ clean N (b+1)) ∪ S).image (fun i => i+2) := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_filter.mp hi
    have h := mem_range.mp hi
    have hb' := ten hb
    have h2 : 2 ≤ i := by
      by_contra! h0
      interval_cases i
      · norm_num [OMA.R_oeis_a360209_R1.a_one,mass] at hf
        linarith
      · change b < mass (a 2) at hf
        rw [OMA.R_oeis_a360209_R1.a_two] at hf
        linarith [primeMass 2 Nat.prime_two]
    obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
    refine mem_image.mpr ⟨j,?_,rfl⟩
    by_cases hc : j∈clean N (b+1)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,hf⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hc⟩)
  apply (card_le_card hsub).trans
  exact card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add_right (wasted _ _) _))

lemma cleanTail (N : ℕ) (b : ℝ) (hb : limit0 ≤ b) :
    (((clean N (b+1)).filter fun i => b < mass (a (i+3))).card:ℝ) ≤
      2*(exp (2-d0 b) * (4*(N+2:ℝ) / exp (-cost (2*(b+1)))^2)) := by
  classical
  let I := (clean N (b+1)).filter fun i => b < mass (a (i+3))
  let c := exp (-cost (2*(b+1)))
  let X := 4*(N+2:ℝ) / c^2
  have hc : 0<c := exp_pos _
  have hx : 0<X := by unfold X;positivity
  let J := I.filter fun i => X ≤ (a (i+3):ℝ)
  have hcount : ((I \ J).card:ℝ) ≤ exp (2-d0 b)*X := by
    have hs : (I \ J).card ≤ (bad b ⌊X⌋₊).card := by
      refine card_le_card_of_injOn (fun i => a (i+3)) ?_
        (fun _ _ _ _ he => inject_shift 3 (by decide) he)
      intro i h
      obtain ⟨hi,hj⟩ := mem_sdiff.mp h
      have hlt : (a (i+3):ℝ) < X := lt_of_not_ge (fun h' => hj (mem_filter.mpr ⟨hi,h'⟩))
      have hv := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos _,Nat.le_floor hlt.le⟩,by linarith⟩
    refine (Nat.cast_le.mpr hs).trans ((bad_bound b hb _).trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (exp_pos _).le
  have hj (i : ℕ) (hi : i∈J) : i∈clean N (b+1) := (mem_filter.mp (mem_filter.mp hi).1).1
  have hu : (J.card:ℝ) ≤ exp (2-d0 b)*X := by
    have hh := extract J (pool ∅ N) q r X c (exp (2-d0 b)) hx hc (exp_pos _)
      (bad b) (fun u => by rw [mul_comm];exact bad_bound b hb u)
      (by
        intro i hi u h
        have hv := (mem_filter.mp (mem_filter.mp hi).1).2
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨rpos _,h⟩,hv.trans_le (massQR i)⟩)
      (fun _ _ _ _ h1 h2 => qruniq h1 h2) (fun i _ => (dq i).1)
      (by intro i hi;rw [← Nat.cast_mul,qr];exact (mem_filter.mp hi).2)
      (by
        intro i hi
        obtain ⟨hi',h1,h2⟩ := mem_filter.mp (hj _ hi)
        simpa only [sum_empty,add_zero] using row (mem_range.mp hi') ∅ (by simp) (by simp) (b+1) h1 h2)
    rcases hh with h|h
    · exact h
    have hsize : (pool ∅ N).card ≤ N+2 :=
      (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
    have hsize' : ((pool ∅ N).card:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast hsize
    unfold X at h
    rw [div_mul_cancel₀ _ (by positivity : c^2 ≠ 0)] at h
    linarith
  have hji : J ⊆ I := filter_subset _ _
  have hc' : (I.card:ℝ) = ((I \ J).card:ℝ)+J.card := by
    exact_mod_cast (card_sdiff_add_card_eq_card hji).symm
  change (I.card:ℝ) ≤ 2*(exp (2-d0 b)*X)
  linarith
end Count
open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count

lemma room {b : ℝ} (hb : limit0 ≤ b) : 2*cost (2*(b+1)) + 2*b+20 ≤ d0 b := by
  have h := ten hb
  have h1 := Real.add_one_le_exp (400*b-100)
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 400*b-100 + 1) h1 2
  have h3 : 800*(2+4*(2*(b+1))) + 2*b + 20 ≤ exp (400*b-100)^2 := by
    nlinarith [sq_nonneg (b-10)]
  have he : 1 ≤ exp (100*(2*(b+1))) := Real.one_le_exp_iff.mpr (by linarith)
  unfold d0 cost
  rw [show 1000*b=100*(2*(b+1))+((400*b-100)+(400*b-100)) by ring,exp_add,exp_add]
  rw [sq] at h3
  nlinarith only [mul_le_mul_of_nonneg_left h3 (exp_pos (100*(2*(b+1)))).le,
    mul_le_mul_of_nonneg_right he (show 0≤2*b+20 by linarith)]

lemma costDecay {b : ℝ} (hb : limit0 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    2*(x * exp (-2*(b+1))) + 2*(exp (2-d0 b) * (4*x / exp (-cost (2*(b+1)))^2)) ≤
      x * exp (-2*b) := by
  have h1 : 4 * exp (-2*(b+1)) ≤ exp (-2*b) := by
    have he : 4 ≤ exp (1+1) := by
      rw [exp_add]
      nlinarith [Real.add_one_le_exp 1]
    calc
      _ ≤ exp (1+1)*exp (-2*(b+1)) := mul_le_mul_of_nonneg_right he (exp_pos _).le
      _ = _ := by rw [← exp_add];congr 1;ring
  have h2 : 16 * exp (2-d0 b) / exp (-cost (2*(b+1)))^2 ≤ exp (-2*b) := by
    rw [sq,← exp_add,mul_div_assoc,← exp_sub]
    have he : 16 ≤ exp 18 := by linarith [Real.add_one_le_exp 18]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact Real.exp_le_exp.mpr (by linarith [room hb])
  have hs : exp (2-d0 b)*(4*x / exp (-cost (2*(b+1)))^2) =
      x*(16 * exp (2-d0 b) / exp (-cost (2*(b+1)))^2)/4 := by ring
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left h1 hx,mul_le_mul_of_nonneg_left h2 hx]

lemma uniformAux (N k : ℕ) (b : ℝ) (hb : limit0 ≤ b)
    (hc : ∀ i∈range (N+2),mass (a (i+1)) ≤ b+k) :
    ((heavy N b).card:ℝ) ≤ (N+2:ℝ) * exp (-2*b) := by
  induction k generalizing b with
  | zero =>
    have he : heavy N b = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hl,ht⟩ := mem_filter.mp hi
      have hz := hc i hl
      simp only [Nat.cast_zero,add_zero] at hz
      exact ht.not_ge hz
    rw [he,card_empty,Nat.cast_zero]
    positivity
  | succ k ih =>
    have ih' := ih (b+1) (by linarith) (fun i hi => by
      have := hc i hi
      push_cast at this
      linarith)
    have hs := (Nat.cast_le (α:=ℝ)).mpr (heavyStep N b hb)
    push_cast at hs
    exact hs.trans ((add_le_add (mul_le_mul_of_nonneg_left ih' (by norm_num))
      (cleanTail N b hb)).trans (costDecay hb _ (by positivity)))

lemma uniform (N : ℕ) (b : ℝ) (hb : limit0 ≤ b) :
    ((heavy N b).card:ℝ) ≤ (N+2:ℝ) * exp (-2*b) := by
  let f := fun i => ⌈mass (a (i+1))⌉₊
  apply uniformAux N ((range (N+2)).sup f) b hb
  intro i hi
  have hh := Nat.le_ceil (mass (a (i+1)))
  have hh' : (f i:ℝ) ≤ (↑((range (N+2)).sup f):ℝ) := by exact_mod_cast (le_sup (f:=f) hi)
  exact hh.trans (hh'.trans (le_add_of_nonneg_left (by linarith [ten hb])))
end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count

/- Generalizes @MonMothma1ABY's simultaneous lemma to shifts scaled by a coprime multiplier. -/
lemma simultaneousScale (M P : Finset ℕ) (B y t : ℕ) (_ht : 0 < t) (hc : t.Coprime y)
    (hM : ∀ m ∈ M, 0 < m ∧ m ≤ B ∧ (y+m*t).primeFactors ⊆ P)
    (hy : B^P.card < y) : M.card ≤ P.card := by
  have witness : ∀ m ∈ M, ∃ p k : ℕ, p ∈ P ∧ B < p^k ∧ p^k ∣ y+m*t := by
    intro m hm
    obtain ⟨hpos, hb, hsub⟩ := hM m hm
    have hn : y+m*t ≠ 0 := by omega
    by_contra! h
    have small : ∀ p ∈ (y+m*t).primeFactors, p ^ (y+m*t).factorization p ≤ B := by
      intro p hp
      have hd := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).2
        (le_refl ((y+m*t).factorization p))
      by_contra! hbig
      exact h p _ (hsub hp) hbig hd
    have bound : y+m*t ≤ B^P.card := calc
      _ = ∏ p ∈ (y+m*t).primeFactors, p ^ (y+m*t).factorization p :=
        Nat.prod_primeFactors_pow_factorization hn
      _ ≤ B ^ (y+m*t).primeFactors.card := Finset.prod_le_pow_card _ _ _ small
      _ ≤ B ^ P.card :=
        Nat.pow_le_pow_right (hpos.trans_le hb) (Finset.card_le_card hsub)
    omega
  choose! p k hp hlarge hd using witness
  refine Finset.card_le_card_of_injOn p (fun m hm => hp m hm) ?_
  intro i hi j hj he
  have hi' := (hM i hi).2.1
  have hj' := (hM j hj).2.1
  let d := p i ^ min (k i) (k j)
  have hdi : d ∣ y+i*t := dvd_trans (pow_dvd_pow _ (min_le_left _ _)) (hd i hi)
  have hdj : d ∣ y+j*t := by
    unfold d
    rw [he]
    exact dvd_trans (pow_dvd_pow _ (min_le_right _ _)) (hd j hj)
  have hbig : B < d := by
    unfold d
    rcases le_total (k i) (k j) with h | h
    · rw [min_eq_left h]
      exact hlarge i hi
    · rw [min_eq_right h, he]
      exact hlarge j hj
  have hct : d.Coprime t := by
    apply Nat.coprime_of_dvd
    intro u hu hud hut
    have hd := hud.trans hdi
    exact hu.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hut ((Nat.dvd_add_left (hut.trans (dvd_mul_left _ _))).mp hd))
  have he1 : d ∣ j-i := by
    have h := Nat.dvd_sub hdj hdi
    rw [Nat.add_sub_add_left,← Nat.sub_mul] at h
    exact hct.dvd_of_dvd_mul_right h
  have he2 : d ∣ i-j := by
    have h := Nat.dvd_sub hdi hdj
    rw [Nat.add_sub_add_left,← Nat.sub_mul] at h
    exact hct.dvd_of_dvd_mul_right h
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.le_of_dvd (show 0 < j-i by omega) he1
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < i-j by omega) he2
    omega

def big (P : Finset ℕ) := (∏ p∈P,p)^(P.card+1)
def shape (P Q : Finset ℕ) (t : ℕ) := ∀ p∈P, p∣t ↔ p∈Q

lemma bigPos {P : Finset ℕ} (hp : ∀ p∈P,Nat.Prime p) : 0 < big P :=
  Nat.pow_pos (Finset.prod_pos (fun p h => (hp p h).pos))

lemma shaped {P Q : Finset ℕ} (hP : ∀ p∈P,Nat.Prime p) (hQ : Q ⊆ P) (t : ℕ) (ht : off P t)
    (e : ℕ) (he : 0<e) : shape P Q ((∏ p∈Q,p)^e*t) := by
  intro p hp
  have hpr := hP p hp
  have hs : (∏ p∈Q,p).primeFactors = Q := Nat.primeFactors_prod (fun p h => hP p (hQ h))
  rw [hpr.dvd_mul,or_iff_left (ht p hp)]
  constructor
  · intro hd
    rw [← hs]
    exact Nat.mem_primeFactors.mpr ⟨hpr,hpr.dvd_of_dvd_pow hd,
      (Finset.prod_pos (fun p h => (hP p (hQ h)).pos)).ne'⟩
  · intro h
    rw [← hs] at h
    exact (Nat.mem_primeFactors.mp h).2.1.trans (dvd_pow_self _ he.ne')

lemma forcedShape {P Q : Finset ℕ} (hp : ∀ p∈P,Nat.Prime p) (hQ : Q ⊆ P)
    {i N t : ℕ} (hi : i<N) (hqi : q i∈Q) (hx : off Q (a (i+1)))
    (hy : big P ^ P.card < a (i+2)) (ht : 0 < t) (hcut : big P * t ≤ a (i+3))
    (htx : t.Coprime (a (i+1))) (hty : t.Coprime (a (i+2))) :
    ∃ e : ℕ, 0<e ∧ (∏ p∈Q,p)^e * t ∈ vals N := by
  let d := ∏ p∈Q,p
  have hd : 0<d := Finset.prod_pos fun p h => (hp p (hQ h)).pos
  have hqs : q i∣d := dvd_prod_of_mem id hqi
  have hd2 := (dq i).1.one_lt.trans_le (Nat.le_of_dvd hd hqs)
  have hs : d.primeFactors = Q := Nat.primeFactors_prod (fun p h => hp p (hQ h))
  have hdc := notDivCoprime (u:=a (i+1)) hd (by rw [hs];exact hx)
  have hle : d ≤ ∏ p∈P,p :=
    prod_le_prod_of_subset_of_one_le (f:=fun p => p) hQ (fun _ _ => Nat.zero_le _) (fun p h _ => (hp p h).pos)
  let f := fun j : ℕ => d^(j+1)
  let M := (range (P.card+1)).image f
  by_contra! bad
  have hm : ∀ m∈M, 0 < m ∧ m ≤ big P ∧ (a (i+2)+m*t).primeFactors ⊆ P := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have he := mem_range.mp hj
    have h1 : 0 < f j := Nat.pow_pos hd
    have h2 : f j ≤ big P :=
      (Nat.pow_le_pow_right hd (by omega : j+1≤P.card+1)).trans (Nat.pow_le_pow_left hle _)
    refine ⟨h1,h2,?_⟩
    intro p h
    obtain ⟨hpr,hdv,_⟩ := Nat.mem_primeFactors.mp h
    by_cases hny : p ∣ a (i+2)
    · have hpt := (Nat.dvd_add_right hny).mp hdv
      have hnt : ¬ p∣t := fun h => hpr.not_dvd_one (hty.gcd_eq_one ▸ Nat.dvd_gcd h hny)
      have hpd := hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hpt).resolve_right hnt)
      exact hQ (hs ▸ (Nat.mem_primeFactors.mpr ⟨hpr,hpd,hd.ne'⟩))
    exfalso
    refine bad (j+1) (by omega) (wins hi (Nat.mul_pos h1 ht)
      ((Nat.mul_le_mul_right _ h2).trans hcut) ?_ ?_ ?_)
    · exact dvd_mul_of_dvd_left (hqs.trans (dvd_pow_self _ (by omega))) _
    · exact (hdc.symm.pow_left _).mul_left htx
    · exact ⟨p,hpr,by rwa [add_comm],hny⟩
  have hc := simultaneousScale M P _ _ t ht hty hm hy
  have hf : Function.Injective f := by
    intro u v he
    have : u+1 = v+1 := (pow_right_strictMono₀ hd2).injective he
    omega
  rw [show M = (range (P.card+1)).image f from rfl,card_image_of_injective _ hf,card_range] at hc
  omega

end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count
noncomputable def hit (P Q : Finset ℕ) (N : ℕ) := by
  classical
  exact (range (N+2)).filter fun j => shape P Q (a (j+1))

lemma strip {p d t u i j : ℕ} (hd : 0 < d) (hp : p∣d) (ht : ¬p∣t) (hu : ¬p∣u)
    (he : d^i*t = d^j*u) : t=u := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [show j=i+(j-i) by omega,pow_add,mul_assoc] at he
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd) he
    exact (ht (by rw [h1];exact dvd_mul_of_dvd_left (hp.trans (dvd_pow_self _ (by omega))) _)).elim
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd) he
  · rw [show i=j+(i-j) by omega,pow_add,mul_assoc] at he
    have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd) he.symm
    exact (hu (by rw [h1];exact dvd_mul_of_dvd_left (hp.trans (dvd_pow_self _ (by omega))) _)).elim

noncomputable def rate (P : Finset ℕ) (b : ℝ) := exp (-cost (2*b+∑ p∈P,R p))
lemma openPos (P : Finset ℕ) (b : ℝ) : 0 < rate P b := exp_pos _

lemma supply {P Q : Finset ℕ} (hp : ∀ p∈P,Nat.Prime p) (hQ : Q ⊆ P)
    {N i : ℕ} {b : ℝ} (hi : i∈clean N b) (hqi : q i ∈ Q)
    (hx : off Q (a (i+1))) (hy : big P ^ P.card < a (i+2)) :
    rate P b * ↑(a (i+3) / big P : ℕ) ≤ ((hit P Q N).card:ℝ) := by
  classical
  let E := (a (i+1)).primeFactors ∪ (a (i+2)).primeFactors ∪ P
  have he : ∀ p∈E, Nat.Prime p := by
    intro p h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h <;> exact Nat.prime_of_mem_primeFactors h
    exact hp _ h
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
  have hb : ∑ p∈E,R p ≤ 2*b + ∑ p∈P,R p := by
    unfold mass at h1 h2
    exact (addmass _ _).trans (add_le_add_left (by linarith [addmass (a (i+1)).primeFactors (a (i+2)).primeFactors]) _)
  rw [mul_comm]
  refine (lower E he _ hb _).trans (Nat.cast_le.mpr ?_)
  let A := kept E (a (i+3)/big P)
  let d := ∏ p∈Q,p
  have hd : 0<d := Finset.prod_pos fun p h => (hp p (hQ h)).pos
  have hqs : q i∣d := dvd_prod_of_mem id hqi
  have hv (t : ℕ) (ht : t∈A) : ∃ e j : ℕ, a (j+1) = d^e*t ∧ j∈hit P Q N ∧ ¬q i∣t := by
    obtain ⟨⟨ht1,ht2⟩,hte⟩ := mem_kept.mp ht
    have h3 : off P t := fun p h => hte p (mem_union_right _ h)
    have hc := notDivCoprime (u:=t) (pos (i+1))
      (fun p h => hte p (mem_union_left _ (mem_union_left _ h)))
    have hc' := notDivCoprime (u:=t) (pos (i+2))
      (fun p h => hte p (mem_union_left _ (mem_union_right _ h)))
    have hcut := (Nat.le_div_iff_mul_le (bigPos hp)).mp ht2
    rw [mul_comm] at hcut
    obtain ⟨e,he',hmem⟩ := forcedShape hp hQ (mem_range.mp hi) hqi hx hy ht1 hcut hc hc'
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hmem
    refine ⟨e,j,hj',mem_filter.mpr ⟨hj,?_⟩,h3 _ (hQ hqi)⟩
    rw [hj']
    exact shaped hp hQ _ h3 e he'
  choose! e j hval hj hf using hv
  refine card_le_card_of_injOn j (fun t ht => hj t ht) ?_
  intro t ht u hu eq
  exact strip hd hqs (hf t ht) (hf u hu) ((hval t ht).symm.trans
    (by rw [eq]; exact hval u hu))
end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3
namespace Count
open Filter

lemma smallCount (I : Finset ℕ) (d : ℕ) (hd : 0<d) (X : ℝ) (hx : 0 ≤ X) :
    ((I.filter fun i => (a (i+d):ℝ) ≤ X).card:ℝ) ≤ X := by
  have hh : (I.filter fun i => (a (i+d):ℝ) ≤ X).card ≤ ⌊X⌋₊ := by
    apply le_trans (b:=(Icc 1 ⌊X⌋₊).card) _ (by simp [Nat.card_Icc])
    exact card_le_card_of_injOn (fun i => a (i+d))
      (fun i h => mem_Icc.mpr ⟨pos _,Nat.le_floor (mem_filter.mp h).2⟩)
      (fun i _ j _ h => inject_shift _ hd h)
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hx)

lemma lowWaste (d : ℝ) (hd : 0 < d) :
    ∃ b : ℝ, limit0 ≤ b ∧ ∀ N : ℕ, 2≤N → ((range N \ clean N b).card:ℝ) ≤ d*N := by
  let b := max limit0 (2/d)
  have hb : limit0 ≤ b := le_max_left _ _
  have h2 : 2 ≤ b*d := (div_le_iff₀ hd).mp (le_max_right _ _)
  have h3 : 4 ≤ d * exp (2*b) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (2*b)) hd.le]
  refine ⟨b,hb,?_⟩
  intro N hn
  have hn' : (2:ℝ)≤N := by exact_mod_cast hn
  have hw := (Nat.cast_le (α:=ℝ)).mpr (wasted N b)
  push_cast at hw
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left (uniform N b hb) (by norm_num : (0:ℝ)≤2)).trans
  rw [neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) N)]

lemma beyond (d T : ℝ) (hd : 0<d) : ∀ᶠ N : ℕ in atTop, T ≤ d*N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  filter_upwards [eventually_ge_atTop n] with N h
  rw [mul_comm,← div_le_iff₀ hd]
  exact hn.le.trans (Nat.cast_le.mpr h)

lemma selection (Y : ℕ) (d : ℝ) (hd : 0 < d) :
    ∃ b : ℝ, ∀ᶠ N : ℕ in atTop, ∀ I ⊆ range (N+2), d*N ≤ I.card →
      ∃ J ⊆ I, d/2*N ≤ J.card ∧ ∀ i∈J, i∈clean N b ∧
        Y < a (i+2) ∧ d/8*N ≤ a (i+3) := by
  obtain ⟨b,_,hw⟩ := lowWaste (d/8) (by positivity)
  refine ⟨b,?_⟩
  filter_upwards [beyond (d/8) ((Y:ℝ)+2) (by positivity),eventually_ge_atTop 2] with N hN hn
  intro I hi hsize
  let S := range (N+2)
  let A := S \ clean N b
  let B := S.filter fun i => (a (i+2):ℝ) ≤ Y
  let C := S.filter fun i => (a (i+3):ℝ) ≤ d/8*N
  let U := A ∪ B ∪ C
  have ha : (A.card:ℝ) ≤ d/8*N+2 := by
    have h1 : clean N b ⊆ range N := filter_subset _ _
    have h2 : clean N b ⊆ S := h1.trans (range_mono (by omega))
    have he : A.card = (range N \ clean N b).card + 2 := by
      unfold A S
      rw [card_sdiff_of_subset h2,card_sdiff_of_subset h1,card_range,card_range]
      have hx := card_le_card h1
      rw [card_range] at hx
      omega
    rw [he]
    push_cast
    exact add_le_add_left (hw N hn) _
  have hb : (B.card:ℝ) ≤ Y := smallCount S 2 (by decide) _ (by positivity)
  have hc : (C.card:ℝ) ≤ d/8*N := smallCount S 3 (by decide) _ (by positivity)
  refine ⟨I \ U,sdiff_subset,?_,?_⟩
  · have hu : I.card ≤ (I \ U).card + (A.card+B.card+C.card) := calc
      _ ≤ (I \ U).card + U.card := by
        rw [card_sdiff]
        have : (U ∩ I).card ≤ U.card := card_le_card inter_subset_left
        omega
      _ ≤ _ := Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _)) _
    have hu' := (Nat.cast_le (α:=ℝ)).mpr hu
    push_cast at hu'
    linarith
  · intro i h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    have hm := hi h1
    have hx : i∈clean N b := by
      by_contra h
      exact h2 (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hm,h⟩)))
    have hy : (Y:ℝ) < a (i+2) := lt_of_not_ge
      (fun h => h2 (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))))
    exact ⟨hx,by exact_mod_cast hy,le_of_not_gt
      (fun h => h2 (mem_union_right _ (mem_filter.mpr ⟨hm,h.le⟩)))⟩
end Count
open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3 Filter
namespace Count
noncomputable def out (P : Finset ℕ) (N : ℕ) := (range N).filter fun i => q i ∉ P

lemma chooseInside (P : Finset ℕ) (hp : ∀ p∈P,Nat.Prime p) (d : ℝ) (hd : 0 < d) :
    ∃ e : ℝ, 0<e ∧ ∀ᶠ N : ℕ in atTop, ∀ I ⊆ range (N+2), d*N ≤ I.card →
      e*N ≤ (out P N).card ∨
      ∃ i∈I, q i ∈ P ∧ ∀ Q ⊆ P, q i∈Q → off Q (a (i+1)) → e*N ≤ (hit P Q N).card := by
  obtain ⟨b,hb⟩ := selection (big P ^ P.card) d hd
  have hp' : (0:ℝ) < big P := by exact_mod_cast bigPos hp
  have hr := openPos P b
  let e := min (d/2) (rate P b*(d/16/(big P:ℝ)))
  refine ⟨e,by unfold e; positivity,?_⟩
  filter_upwards [hb,beyond (d/16) (big P) (by positivity)] with N h1 h2
  intro I hs hI
  obtain ⟨J,hji,hj,h3⟩ := h1 I hs hI
  by_cases hh : J ⊆ out P N
  · left
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)).trans
      (hj.trans (Nat.cast_le.mpr (card_le_card hh)))
  obtain ⟨i,hi,hno⟩ := Set.not_subset.mp hh
  obtain ⟨hc,hy,hz⟩ := h3 i hi
  have hq : q i ∈ P := by
    by_contra h
    exact hno (mem_filter.mpr ⟨(mem_filter.mp hc).1,h⟩)
  right
  refine ⟨i,hji hi,hq,?_⟩
  intro Q hQ hq' hx
  apply le_trans _ (supply hp hQ hc hq' hx hy)
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [div_mul_eq_mul_div,div_le_iff₀ hp']
  have ht : a (i+3) < (a (i+3)/big P +1)*big P := by
    rw [← Nat.div_lt_iff_lt_mul (bigPos hp)];omega
  have ht' := (Nat.cast_lt (α:=ℝ)).mpr ht
  push_cast at ht'
  linarith

end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3 Filter
namespace Count

lemma flank (P : Finset ℕ) (N p : ℕ) :
    (hit P (P.erase p) N).card ≤ 2*(out P N).card + 3 := by
  classical
  let V := out P N
  let S := V ∪ V.image (fun i => i+1)
  have h : hit P (P.erase p) N ⊆ S ∪ ({0,N,N+1} : Finset ℕ) := by
    intro j hj
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    have hl := mem_range.mp hj
    by_cases he : j∈({0,N,N+1} : Finset ℕ)
    · exact mem_union_right _ he
    simp only [mem_insert,mem_singleton] at he
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    apply mem_union_left
    by_cases hq : q (i+1)∈P
    · by_cases hq' : q i ∈ P
      · have h1 : q (i+1)=p := by
          by_contra hne
          exact (dq (i+1)).2.2.1 ((hx _ hq).mpr (mem_erase.mpr ⟨hne,hq⟩))
        have h2 : q i=p := by
          by_contra hne
          have hd : q i ∣ a (i+2) := (hx _ hq').mpr (mem_erase.mpr ⟨hne,hq'⟩)
          exact (dq i).2.2.1 ((Nat.dvd_add_left hd).mp (dq i).2.1)
        have h3 := (dq i).2.2.2
        rw [h2,← h1] at h3
        exact ((dq (i+1)).2.2.1 ((Nat.dvd_add_left h3).mp (dq (i+1)).2.1)).elim
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr
          ⟨mem_range.mpr (by omega),hq'⟩,rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hq⟩)
  have hS : S.card ≤ 2*V.card :=
    (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  have h3 : ({0,N,N+1} : Finset ℕ).card ≤ 3 := by
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    simp
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add hS h3))

lemma outside (P : Finset ℕ) (hp : ∀ p∈P,Nat.Prime p) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, d*N ≤ (out P N).card := by
  classical
  obtain ⟨u,hu,h1⟩ := chooseInside P hp 1 (by norm_num)
  obtain ⟨v,hv,h2⟩ := chooseInside P hp u hu
  refine ⟨min u (v/4),by positivity,?_⟩
  filter_upwards [h1,h2,beyond (v/2) 3 (by positivity)] with N f g hN
  have hle : min u (v/4)*N ≤ u*N := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)
  have hle' : min u (v/4)*N ≤ v/4*N := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)
  rcases f _ Subset.rfl (by rw [card_range];push_cast;linarith) with hh | ⟨i,_,hi,h⟩
  · exact hle.trans hh
  have hs := singleton_subset_iff.mpr hi
  have hfree : off {q i} (a (i+1)) := by simpa [off] using (dq i).2.2.1
  have hit1 := h {q i} hs (mem_singleton_self _) hfree
  rcases g (hit P {q i} N) (filter_subset _ _) hit1 with hh | ⟨j,hj,hq,hh⟩
  · linarith [mul_nonneg hv.le (Nat.cast_nonneg (α:=ℝ) N)]
  have hshape := (mem_filter.mp hj).2
  have hx : q j ≠ q i := fun hji => (dq j).2.2.1 ((hshape _ hq).mpr (mem_singleton.mpr hji))
  have hfree' : off (P.erase (q i)) (a (j+1)) :=
    fun p h hp' => (mem_erase.mp h).1 (mem_singleton.mp ((hshape _ (mem_erase.mp h).2).mp hp'))
  have hfinal := hh _ (erase_subset _ _) (mem_erase.mpr ⟨hx,hq⟩) hfree'
  have bound := (Nat.cast_le (α:=ℝ)).mpr (flank P N (q i))
  push_cast at bound
  linarith

end Count

open Finset Real OMA.S_oeis_a360209 OMA.R_oeis_a360209_R1_H1_R3 Filter
namespace Count

lemma manyOff (P : Finset ℕ) (hp : ∀ p∈P,Nat.Prime p) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop, e*N ≤ (pool P N).card := by
  obtain ⟨d,hd,hh⟩ := outside P hp
  obtain ⟨b,hb⟩ := selection 0 d hd
  let c := rate P b
  have hc : 0<c := openPos _ _
  refine ⟨d/8*c^2/2,by positivity,?_⟩
  filter_upwards [hh,hb,eventually_ge_atTop 1] with N hN h hn
  have hn' : (0:ℝ)<N := by exact_mod_cast hn
  have hs : out P N ⊆ range (N+2) := (filter_subset _ _).trans (range_mono (by omega))
  obtain ⟨J,hj,hl,hq⟩ := h _ hs hN
  have ht := extract J (pool P N) q r (d/8*N) c 1 (by positivity) hc
    zero_lt_one (fun u => Icc 1 u) (fun u => by simp [Nat.card_Icc])
    (fun i _ u h => mem_Icc.mpr ⟨rpos _,h⟩)
    (fun _ _ _ _ h1 h2 => qruniq h1 h2) (fun i _ => (dq i).1)
    (by intro i hi;rw [← Nat.cast_mul,qr];exact (hq i hi).2.2)
    (by
      intro i hi
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp (hq i hi).1
      exact row (mem_range.mp h1) P hp (mem_filter.mp (hj hi)).2 b h2 h3)
  rcases ht with h1 | h1
  · exfalso; linarith [mul_pos hd hn']
  · linarith

lemma prefixLoss (P : Finset ℕ) (N U : ℕ) :
    (pool P N).card ≤ ((range N).filter fun i => U ≤ i ∧ ∀ p∈P,¬p∣a (i+1)).card + U+2 := by
  classical
  let S := (range N).filter fun i => U ≤ i ∧ ∀ p∈P,¬p∣a (i+1)
  let T := (S ∪ range U) ∪ ({N,N+1} : Finset ℕ)
  have hsub : pool P N ⊆ T.image (fun i => a (i+1)) := by
    intro t ht
    obtain ⟨ht,ho⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hl := mem_range.mp hi
    refine mem_image.mpr ⟨i,?_,rfl⟩
    by_cases h : i<N
    · apply mem_union_left
      rcases le_or_gt U i with h'|h'
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h,h',ho⟩)
      · exact mem_union_right _ (mem_range.mpr h')
    · exact mem_union_right _ (by simp;omega)
  have hh : ({N,N+1} : Finset ℕ).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  exact (card_le_card hsub).trans (card_image_le.trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (by rw [card_range])) hh)))

lemma positiveOff : OMA.R_oeis_a360209_R1_H1_R3.H1 := by
  intro P _ hp
  obtain ⟨e,he,hh⟩ := manyOff P hp
  obtain ⟨c,hc⟩ := exists_nat_gt (2/e)
  have hc' : 2 < c*e := (div_lt_iff₀ he).mp hc
  have hcp : 0<(c:ℝ) := (by positivity : (0:ℝ) < 2/e).trans hc
  refine ⟨c,by exact_mod_cast hcp,?_⟩
  intro U
  obtain ⟨V,hV⟩ := eventually_atTop.1 (hh.and (beyond (e/2) (U+2) (by positivity)))
  refine ⟨V,?_⟩
  intro L hL
  let N := 2^L
  have hn : V ≤ N := hL.trans (Nat.lt_two_pow_self.le)
  obtain ⟨h1,h2⟩ := hV N hn
  have h3 := (Nat.cast_le (α:=ℝ)).mpr (prefixLoss P N U)
  push_cast at h3
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_mul]
  change (N:ℝ) ≤ (c:ℝ) * (((range N).filter fun i => U ≤ i ∧ ∀ p∈P,¬p∣a (i+1)).card:ℝ)
  have h4 := mul_le_mul_of_nonneg_right hc'.le (Nat.cast_nonneg (α:=ℝ) N)
  have h5 := mul_le_mul_of_nonneg_left (show e*N/2 ≤
      (((range N).filter fun i => U ≤ i ∧ ∀ p∈P,¬p∣a (i+1)).card:ℝ) by linarith) hcp.le
  linarith only [h4,h5]

end Count

theorem OMA.solution : OMA.R_oeis_a360209_R1_H1_R3.H1 := by
  exact Count.positiveOff
