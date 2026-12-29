import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# An elementary enclosure for the inverse Euler product for χ₅ at one

Credit: @mjkang-estrella

The question comes from Cino Hilliard's OEIS A115366
https://oeis.org/A115366
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/115366.lean
The decomposition of the Bateman–Horn factor and this particular numerical
target are due to @winsid96
https://github.com/lefttosolve2/open-math-agents/pull/285510
https://lefttosolve.com/p/OeisA115366.conjecture.R1.H2.R1.H2.R1.H2

We give an elementary Mertens argument. For S(n) = ∑_{i ≤ n} χ₅(i)/i,
integer arithmetic at n = 250 and a rational telescoping bound on complete
blocks give a narrow enclosure. The incomplete tail is controlled by
summation by parts.

The divisor identity log = Λ * 1 gives
  ∑_{d ≤ n} χ₅(d) Λ(d) S(⌊n/d⌋)/d = ∑_{j ≤ n} χ₅(j) log(j)/j.
On replacing S(⌊n/d⌋) by S(n), the error is bounded by 2 ψ(n)/n.
The right hand side is bounded by summation by parts. Removing higher prime
powers by the Chebyshev estimate for ψ − θ now gives bounded partial sums of
χ₅(p) log(p)/p over primes. One further summation by parts, with weight
p^(1-s)/log(p), bounds the log product tails uniformly for real s ≥ 1.

This permits use of Mathlib's absolutely convergent Euler product at s > 1
and passage back to s = 1 by continuity of each finite product. The argument
does not assume the conjectural distribution of primes of quadratic form.
-/

noncomputable section
open Finset Filter Real
open scoped Topology
open ArithmeticFunction hiding log id
namespace FifthEuler

def val (a : ℕ) : ℝ :=
  if a = 1 ∨ a = 4 then 1 else if a = 2 ∨ a = 3 then -1 else 0

def χ (n : ℕ) : ℝ := val (n % 5)

theorem χ_mul (m n : ℕ) : χ (m*n) = χ m * χ n := by
  unfold χ
  rw [Nat.mul_mod]
  have : m%5 < 5 := Nat.mod_lt _ (by decide)
  have : n%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases m%5 <;> interval_cases n%5 <;> norm_num [val]

theorem χ_le (n : ℕ) : |χ n| ≤ 1 := by
  unfold χ val
  split_ifs <;> norm_num

theorem χ_prefix (n : ℕ) :
    ∑ i ∈ Ioc 0 n, χ i = if n%5 = 1 then 1 else if n%5 = 3 then -1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (by omega : 0 ≤ n), ih, χ, Nat.add_mod]
    have : n%5 < 5 := Nat.mod_lt _ (by decide)
    interval_cases n%5 <;> norm_num [val]

theorem χ_interval (a b : ℕ) : |∑ i ∈ Ioc a b, χ i| ≤ 2 := by
  rcases le_total a b with h|h
  · rw [eq_sub_of_add_eq' (sum_Ioc_consecutive (f := χ) (Nat.zero_le a) h),
        χ_prefix, χ_prefix]
    split_ifs <;> norm_num
  · simp [Ioc_eq_empty_of_le h]

theorem abel {f w : ℕ → ℝ} {C : ℝ} {a b : ℕ}
    (h : a ≤ b) (_hc : 0 ≤ C)
    (hf : ∀ k, a ≤ k → |∑ i ∈ Ioc a k, f i| ≤ C)
    (hw : ∀ k, a < k → 0 ≤ w k) (hd : ∀ k, a < k → w (k+1) ≤ w k) :
    |∑ i ∈ Ioc a b, f i * w i| ≤ C * w (a+1) := by
  let S (n : ℕ) := ∑ i ∈ Ioc a n, f i
  have aux : |(∑ i ∈ Ioc a b, f i * w i) - S b * w (b+1)| ≤
      C * (w (a+1) - w (b+1)) := by
    induction b, h using Nat.le_induction with
    | base => simp [S]
    | succ k hk ih =>
      have e : S (k+1) = S k + f (k+1) := sum_Ioc_succ_top hk f
      rw [sum_Ioc_succ_top hk, show (∑ i ∈ Ioc a k, f i * w i) + f (k+1)*w (k+1) -
        S (k+1) * w (k+1+1) = ((∑ i ∈ Ioc a k, f i*w i) - S k*w (k+1)) +
        S (k+1) * (w (k+1) - w (k+1+1)) by rw [e]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hd (k+1) (by omega)))]
      linarith [mul_le_mul_of_nonneg_right (show |S (k+1)| ≤ C from hf _ (by omega))
        (sub_nonneg.mpr (hd (k+1) (by omega)))]
  rw [← sub_add_cancel (∑ i ∈ Ioc a b, f i * w i) (S b*w (b+1))]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (hw (b+1) (by omega))]
  linarith [mul_le_mul_of_nonneg_right (show |S b| ≤ C from hf _ h) (hw (b+1) (by omega))]
def S (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, χ i / (i : ℝ)

theorem S_tail {m n : ℕ} (h : m ≤ n) :
    |S n - S m| ≤ 2 / (m + 1 : ℝ) := by
  unfold S
  rw [← sum_Ioc_consecutive _ (Nat.zero_le m) h, add_sub_cancel_left]
  simpa [div_eq_mul_inv] using abel (w := fun k => (k:ℝ)⁻¹)
    h (by norm_num : (0:ℝ) ≤ 2) (fun k _ => χ_interval m k)
    (fun k _ => by positivity)
    (fun k hk => by
      have : 0 < k := by omega
      gcongr; norm_num)

def digit (n : ℕ) : ℤ :=
  if n%5 = 1 ∨ n%5 = 4 then 1 else if n%5 = 2 ∨ n%5 = 3 then -1 else 0

def calcS : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | n+1 =>
    let u := calcS n
    (u.1 * (n+1:ℤ) + digit (n+1)*u.2, u.2 * (n+1:ℤ))

theorem calcS_eq (n : ℕ) : 0 < (calcS n).2 ∧ S n = (calcS n).1 / ((calcS n).2:ℝ) := by
  induction n with
  | zero => simp [calcS, S]
  | succ n ih =>
    have e : χ (n+1) = (digit (n+1):ℝ) := by simp [χ,val,digit]
    have : 0 < ((calcS n).2:ℝ) := by exact_mod_cast ih.1
    have h : S (n+1) = S n + χ (n+1)/(n+1 : ℝ) := by
      simp [S,sum_Ioc_succ_top (Nat.zero_le n)]
    rw [h,e,ih.2,calcS]
    dsimp
    constructor
    · exact mul_pos ih.1 (by omega)
    · push_cast
      field_simp

set_option maxRecDepth 4096 in
theorem sample : 0.43040 ≤ S 250 ∧ S 250 ≤ 0.43041 := by
  have h : 43040 * (calcS 250).2 ≤ 100000 * (calcS 250).1 ∧
      100000 * (calcS 250).1 ≤ 43041 * (calcS 250).2 := by decide +kernel
  have p : 0 < ((calcS 250).2:ℝ) := by exact_mod_cast (calcS_eq 250).1
  rw [(calcS_eq 250).2, le_div_iff₀ p, div_le_iff₀ p]
  have a : (43040 : ℝ) * (calcS 250).2 ≤ 100000 * ((calcS 250).1:ℝ) := by exact_mod_cast h.1
  have b : (100000 : ℝ) * (calcS 250).1 ≤ 43041 * ((calcS 250).2:ℝ) := by exact_mod_cast h.2
  constructor <;> linarith

theorem block (k : ℕ) (hk : 50 ≤ k) :
    S (5*k) ≤ S (5*(k+1)) ∧
    S (5*(k+1)) + 1/(5*(k+1):ℝ)^2 ≤ S (5*k) + 1/(5*k:ℝ)^2 := by
  have e : S (5*(k+1)) = S (5*k) +
      (1/(5*k+1:ℝ) - 1/(5*k+2:ℝ) - 1/(5*k+3:ℝ) + 1/(5*k+4:ℝ)) := by
    rw [Nat.mul_add, Nat.mul_one]
    unfold S
    repeat rw [sum_Ioc_succ_top (Nat.zero_le _)]
    norm_num [χ, val, Nat.add_mod, Nat.mul_mod]
    ring
  have h : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < k := by linarith
  rw [e]
  constructor
  · apply le_add_of_nonneg_right
    field_simp
    ring_nf
    positivity
  · rw [add_assoc,add_le_add_iff_left]
    field_simp
    ring_nf
    linarith [show (0:ℝ) ≤ (k:ℝ)^2 by positivity,
      show (0:ℝ) ≤ (k:ℝ)^3 by positivity,
      show (0:ℝ) ≤ (k:ℝ)^4 by positivity,
      show (0:ℝ) ≤ (k:ℝ)^5 by positivity]

theorem S_block (k : ℕ) (hk : 50 ≤ k) :
    0.43040 ≤ S (5*k) ∧ S (5*k) + 1/(5*k:ℝ)^2 ≤ 0.43043 := by
  induction k,hk using Nat.le_induction with
  | base =>
    change _ ≤ S 250 ∧ S 250 + 1/(5*(↑(50:ℕ)):ℝ)^2 ≤ _
    norm_num
    constructor <;> linarith [sample.1,sample.2]
  | succ k hk ih =>
    obtain ⟨a,b⟩ := block k hk
    push_cast
    exact ⟨ih.1.trans a,b.trans ih.2⟩

theorem S_est (n : ℕ) (hn : 500000 ≤ n) :
    0.43039 ≤ S n ∧ S n ≤ 0.430435 := by
  have h := S_block (n/5) (by omega)
  have b : S (5*(n/5)) ≤ 0.43043 := le_trans
    (le_add_of_nonneg_right (by positivity)) h.2
  have e := S_tail (show 5*(n/5) ≤ n by omega)
  have d : 2 / ((5*(n/5) : ℕ) + 1 : ℝ) ≤ 0.000005 := by
    have hs : (400000:ℝ) ≤ (↑(5*(n/5) : ℕ) : ℝ) := by exact_mod_cast (show 400000 ≤ 5*(n/5) by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor <;> linarith [(abs_le.mp (e.trans d)).1, (abs_le.mp (e.trans d)).2, h.1]

def F (n : ℕ) := χ n * Λ n / n

theorem conv (N : ℕ) : (∑ d ∈ Ioc 0 N, F d * S (N/d)) =
    ∑ i ∈ Ioc 0 N, χ i * Real.log i / i := by
  calc
    _ = ∑ d ∈ Ioc 0 N, ∑ j ∈ Ioc 0 (N/d), F d * (χ j / (j:ℝ)) := by
      simp [S, Finset.mul_sum]
    _ = ∑ i ∈ Ioc 0 N, ∑ d ∈ i.divisors, χ i * Λ d / i := by
      rw [sum_sigma', sum_sigma']
      refine sum_bij' (fun t _ => ⟨t.2*t.1,t.1⟩) (fun t _ => ⟨t.2,t.1/t.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨d,j⟩ h
        simp only [mem_sigma,mem_Ioc] at h
        have hj := Nat.mul_pos h.2.1 h.1.1
        exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hj,(Nat.le_div_iff_mul_le h.1.1).mp h.2.2⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_left d j,hj.ne'⟩⟩
      · rintro ⟨i,d⟩ h
        simp only [mem_sigma,mem_Ioc,Nat.mem_divisors] at h
        have hd := Nat.pos_of_dvd_of_pos h.2.1 h.1.1
        have le := Nat.le_of_dvd h.1.1 h.2.1
        exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,le.trans h.1.2⟩,
          mem_Ioc.mpr ⟨Nat.div_pos le hd,Nat.div_le_div_right h.1.2⟩⟩
      · rintro ⟨d,j⟩ h
        simp only [mem_sigma,mem_Ioc] at h
        simp [Nat.mul_div_cancel _ h.1.1]
      · rintro ⟨i,d⟩ h
        simp only [mem_sigma,mem_Ioc,Nat.mem_divisors] at h
        simp [Nat.div_mul_cancel h.2.1]
      · rintro ⟨d,j⟩ h
        dsimp [F]
        rw [χ_mul, Nat.cast_mul]
        ring
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_div, ← Finset.mul_sum, vonMangoldt_sum]

theorem logS_bound (n : ℕ) : |∑ i ∈ Ioc 0 n, χ i * Real.log i / i| ≤ 4 := by
  let w (i : ℕ) := (1 + Real.log i) / i
  have d (k : ℕ) (hk : 0 < k) : w (k+1) ≤ w k := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have p : 0 < (k:ℝ) := by positivity
    have h := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1)/k by positivity)
    rw [Real.log_div (by positivity) p.ne',div_sub_one p.ne', le_div_iff₀ p] at h
    unfold w
    push_cast
    rw [div_le_div_iff₀ (by positivity) p]
    nlinarith [Real.log_nonneg hk']
  have b := abel (w := w) (Nat.zero_le n) (by norm_num : (0:ℝ) ≤ 2)
    (fun k _ => χ_interval 0 k) (by
      intro k hk
      have := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
      unfold w
      positivity) d
  have t := S_tail (Nat.zero_le n)
  simp [S] at t
  have w1 : w 1 = 1 := by simp [w]
  rw [w1, mul_one] at b
  have eq : (∑ i ∈ Ioc 0 n, χ i * Real.log i / i) =
      (∑ i ∈ Ioc 0 n, χ i * w i) - ∑ i ∈ Ioc 0 n, χ i / (i:ℝ) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold w
    ring
  rw [eq]
  exact (abs_sub _ _).trans ((add_le_add b t).trans (by norm_num))

theorem F_le (d : ℕ) : |F d| ≤ Λ d / d := by
  rw [F, abs_div, abs_mul, abs_of_nonneg vonMangoldt_nonneg, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left vonMangoldt_nonneg (χ_le d))
    (by positivity)

theorem F_sum (n : ℕ) (hn : 500000 ≤ n) : |∑ i ∈ Ioc 0 n, F i| ≤ 100 := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : |(∑ i ∈ Ioc 0 n, F i) * S n - ∑ i ∈ Ioc 0 n, χ i*Real.log i/i|
      ≤ 2*(Real.log 4 + 4) := by
    rw [← conv, sum_mul, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Ioc 0 n, |F i * S n - F i * S (n/i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ioc 0 n, Λ i * 2 / n := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨pi,hin⟩ := mem_Ioc.mp hi
        have ip : (0:ℝ) < i := by exact_mod_cast pi
        have le : (n:ℝ) ≤ ((↑(n/i):ℝ) + 1) * i := by
          exact_mod_cast (Nat.lt_mul_div_succ n pi |>.le.trans_eq (Nat.mul_comm _ _))
        rw [← mul_sub, abs_mul]
        have rd : 2 / ((↑(n/i):ℝ)+1) ≤ 2 * i / (n:ℝ) := by
          rw [div_le_div_iff₀ (by positivity) pn]
          nlinarith
        apply le_trans (mul_le_mul (F_le i) ((S_tail (Nat.div_le_self n i)).trans rd)
          (abs_nonneg _) (by positivity))
        field_simp
        exact le_rfl
      _ ≤ _ := by
        rw [← sum_div, ← sum_mul, div_le_iff₀ pn]
        have b := Chebyshev.psi_le_const_mul_self (x := n) pn.le
        rw [Chebyshev.psi, Nat.floor_natCast] at b
        linarith
  have sl := (S_est n hn).1
  have bound := (abs_add_le _ _).trans (add_le_add e (logS_bound n))
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (show 0 ≤ S n by linarith)] at bound
  nlinarith [abs_nonneg (∑ i ∈ Ioc 0 n, F i), Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

def B (n : ℕ) := if n.Prime then (0:ℝ) else Λ n

theorem B_nonneg (n : ℕ) : 0 ≤ B n := by unfold B; split <;> positivity

theorem inv_sqrt (x : ℝ) (hx : 1 ≤ x) :
    √x * (1/x - 1/(x+1)) ≤ 2*(1/√x - 1/√(x+1)) := by
  have h : 0 < x := by linarith
  have n : 0 < √x := by positivity
  have m : 0 < √(x+1) := by positivity
  have a := Real.sq_sqrt h.le
  have b := Real.sq_sqrt (by linarith : 0 ≤ x+1)
  field_simp
  rw [a, add_sub_cancel_left, mul_one, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.le
  nlinarith [mul_nonneg m.le (sq_nonneg (√(x+1) - √x)),
    congrArg (fun z => z * √(x+1)) a, congrArg (fun z => z * √(x+1)) b,
    congrArg (fun z => z * √x) b]

theorem B_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ∑ i ∈ Ioc 0 n, B i / i ≤ C := by
  obtain ⟨D,hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A (n : ℕ) := ∑ i ∈ Ioc 0 n, B i
  have hA (k : ℕ) : A k ≤ D * √k := by
    have h := hD k
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter] at h
    simpa [A, B, ite_not] using h
  have dp : 0 ≤ D := by
    have h := hA 1
    norm_num [A,B] at h
    exact h
  have e (n : ℕ) : (∑ i ∈ Ioc 0 n, B i / i) - A n / (n+1:ℝ) ≤
      D * (2 - 2/√(n+1:ℝ)) := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _),
        show A (n+1) = A n + B (n+1) from sum_Ioc_succ_top (Nat.zero_le n) B]
      have h := calc
        A (n+1) * (1/(n+1:ℝ) - 1/(n+1+1:ℝ))
            ≤ D * √(n+1:ℝ) * (1/(n+1:ℝ) - 1/(n+1+1:ℝ)) := by
              apply mul_le_mul_of_nonneg_right (by simpa using hA (n+1))
              exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
        _ ≤ D * (2*(1/√(n+1:ℝ) - 1/√(n+1+1:ℝ))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (inv_sqrt _ (by simp)) dp
      rw [show A (n+1) = A n + B (n+1) from sum_Ioc_succ_top (Nat.zero_le n) B] at h
      push_cast
      simp only [div_eq_mul_inv] at h ih ⊢
      linarith
  refine ⟨3*D, by positivity, fun n => ?_⟩
  have b : A n / (n+1:ℝ) ≤ D := by
    rw [div_le_iff₀ (by positivity)]
    exact (hA n).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sq_nonneg (√(n:ℝ)-1)]) dp)
  linarith [e n, show 0 ≤ D * (2 / √(n+1:ℝ)) by positivity]

def A (k : ℕ) := if k.Prime then F k else 0

theorem A_sum : ∃ C : ℝ, 0 ≤ C ∧ ∀ N M : ℕ, 500000 ≤ N → N ≤ M →
    |∑ i ∈ Ioc N M, A i| ≤ C := by
  obtain ⟨D,hD,hw⟩ := B_bound
  have h (n : ℕ) (hn : 500000 ≤ n) : |∑ i ∈ Ioc 0 n, A i| ≤ D + 100 := by
    have e : |(∑ i ∈ Ioc 0 n, A i) - ∑ i ∈ Ioc 0 n, F i| ≤ D := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (hw n))
      intro i _
      by_cases hp : i.Prime
      · simp [A,B,hp]
      · simpa [A,B,hp] using F_le i
    linarith [abs_sub_abs_le_abs_sub (∑ i ∈ Ioc 0 n, A i) (∑ i ∈ Ioc 0 n, F i), F_sum n hn]
  refine ⟨2*(D+100), by positivity, fun N M hn hm => ?_⟩
  rw [eq_sub_of_add_eq' (sum_Ioc_consecutive A (Nat.zero_le N) hm)]
  exact (abs_sub _ _).trans ((add_le_add (h M (hn.trans hm)) (h N hn)).trans (by ring_nf; exact le_rfl))

def f (s : ℝ) (k : ℕ) := χ k * (k:ℝ)^(-s)

theorem fbound {s : ℝ} (hs : 1 ≤ s) (k : ℕ) (hk : 1 ≤ k) : |f s k| ≤ 1/k := by
  rw [f, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^(-s))]
  apply le_trans (mul_le_of_le_one_left (by positivity) (χ_le k))
  simpa [one_div,Real.rpow_neg (Nat.cast_nonneg (α:=ℝ) k)] using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ k by exact_mod_cast hk) (neg_le_neg hs)

theorem weighted_tail {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ N M : ℕ, 500000 ≤ N → N ≤ M → |∑ i ∈ Ioc N M, A i| ≤ C)
    {N M : ℕ} (hn : 500000 ≤ N) (hm : N ≤ M) {s : ℝ} (hs : 1 ≤ s) :
    |∑ i ∈ Ioc N M, if i.Prime then f s i else 0| ≤ C / Real.log (N+1:ℝ) := by
  let w (i : ℕ) := (i:ℝ)^(1-s) / Real.log i
  have hl (i : ℕ) (hi : N < i) : 0 < Real.log i :=
    Real.log_pos (by exact_mod_cast (show 1 < i by omega))
  have e (i : ℕ) (hi : i ∈ Ioc N M) : (if i.Prime then f s i else 0) = A i * w i := by
    simp only [A]
    split_ifs with hp
    · have h := hl i (mem_Ioc.mp hi).1
      have hi' : 0 < (i:ℝ) := by exact_mod_cast hp.pos
      rw [F, vonMangoldt_apply_prime hp, f]
      unfold w
      rw [sub_eq_add_neg, Real.rpow_add hi', Real.rpow_one]
      field_simp
    · simp
  rw [sum_congr rfl e]
  refine (abel hm hc (fun k hk => hC N k hn hk) ?_ ?_).trans ?_
  · intro i hi
    have := hl i hi
    unfold w
    positivity
  · intro i hi
    have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    unfold w
    refine div_le_div₀ (by positivity) ?_ (hl i hi) ?_
    · exact Real.rpow_le_rpow_of_nonpos hp (by push_cast; linarith) (by linarith)
    · exact Real.log_le_log hp (by push_cast; linarith)
  · simp only [w,Nat.cast_add,Nat.cast_one]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by exact (Real.log_nonneg (by simp)))
    exact mul_le_of_le_one_right hc (Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith))

def factor (s : ℝ) (k : ℕ) : ℝ := if k.Prime then (1 - f s k)⁻¹ else 1
def E (s : ℝ) (n : ℕ) := ∏ i ∈ Ioc 0 n, factor s i

theorem f_lt {s : ℝ} (hs : 1 ≤ s) {k : ℕ} (hk : k.Prime) :
    0 < 1 - f s k := by
  have h := fbound hs k hk.pos
  have : (1:ℝ) < k := by exact_mod_cast hk.one_lt
  have b := (div_lt_one (by linarith : (0:ℝ)<k)).mpr this
  linarith [le_abs_self (f s k)]

theorem factor_pos {s : ℝ} (hs : 1 ≤ s) (k : ℕ) : 0 < factor s k := by
  unfold factor
  split_ifs with hp
  · exact inv_pos.mpr (f_lt hs hp)
  · exact zero_lt_one

theorem E_pos {s : ℝ} (hs : 1 ≤ s) (k : ℕ) : 0 < E s k :=
  prod_pos (fun i _ => factor_pos hs i)

theorem log_factor {s : ℝ} (hs : 1 ≤ s) (k : ℕ) (hk : 2 ≤ k) :
    |Real.log (factor s k) - (if k.Prime then f s k else 0)| ≤ 1/((k:ℝ)-1) - 1/k := by
  have kp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have kp' : 0 < (k:ℝ) := by linarith
  unfold factor
  split_ifs with hp
  · rw [Real.log_inv]
    have hx := f_lt hs hp
    have h₁ := Real.log_le_sub_one_of_pos hx
    rw [abs_of_nonneg (by linarith : 0 ≤ -Real.log (1 - f s k) - f s k)]
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h₂
    calc
      _ ≤ f s k ^ 2 / (1 - f s k) := by
        apply le_trans (sub_le_sub h₂ (le_refl (f s k)))
        field_simp
        linarith
      _ ≤ (1/(k:ℝ))^2 / (1-1/k) := by
        have e := fbound hs k hp.pos
        have hl : 0 < 1-1/(k:ℝ) := sub_pos.mpr ((div_lt_one kp').mpr kp)
        exact div_le_div₀ (sq_nonneg _) (sq_le_sq.mpr (e.trans (le_abs_self _))) hl
          (sub_le_sub_left ((le_abs_self _).trans e) _)
      _ = _ := by
        have h : 0 < (k:ℝ)-1 := by linarith
        field_simp
        ring
  · simp only [Real.log_one, sub_zero, abs_zero]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem err_sum {s : ℝ} (hs : 1 ≤ s) {N M : ℕ} (hn : 1 ≤ N) (hm : N ≤ M) :
    |(∑ i ∈ Ioc N M, Real.log (factor s i)) -
      ∑ i ∈ Ioc N M, if i.Prime then f s i else 0| ≤ 1/N := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi =>
    log_factor hs i (by have := (mem_Ioc.mp hi).1; omega))).trans ?_)
  have e : (∑ i ∈ Ioc N M, (1/((i:ℝ)-1) - 1/i)) = 1/N - (1:ℝ)/M := by
    induction M, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ioc_succ_top hk, ih, Nat.cast_succ, add_sub_cancel_right]
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

theorem uniform_log : ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → ∀ s : ℝ, 1 ≤ s →
    |Real.log (E s M) - Real.log (E s N)| ≤ 0.000001 := by
  obtain ⟨C,hc,hC⟩ := A_sum
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by simp) tendsto_natCast_atTop_atTop
  have t := ((tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_log_atTop.comp h)).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 500000,t.eventually
    (gt_mem_nhds (show (0:ℝ)+0 < 0.000001 by norm_num))] with n hn he m hm s hs
  have e : Real.log (E s m) - Real.log (E s n) = ∑ i ∈ Ioc n m, Real.log (factor s i) := by
    rw [E,E,Real.log_prod (fun i _ => (factor_pos hs i).ne'),
      Real.log_prod (fun i _ => (factor_pos hs i).ne'),
      ← sum_Ioc_consecutive _ (Nat.zero_le n) hm,add_sub_cancel_left]
  rw [e]
  have a := weighted_tail hc hC hn hm hs
  have b := err_sum hs (show 1 ≤ n by omega) hm
  have ht := (abs_add_le _ _).trans (add_le_add b a)
  rw [sub_add_cancel, add_comm] at ht
  exact ht.trans (le_of_lt he)

def fHom (s : ℝ) : ℕ →*₀ ℝ where
  toFun := f s
  map_zero' := by simp [f,χ,val]
  map_one' := by norm_num [f,χ,val]
  map_mul' := by
    intro a b
    simp only [f, χ_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

theorem f_summable {s : ℝ} (hs : 1 < s) : Summable fun k => ‖f s k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
  intro k
  rw [f, Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^(-s))]
  exact mul_le_of_le_one_left (by positivity) (χ_le k)

theorem euler {s : ℝ} (hs : 1 < s) : Tendsto (E s) atTop (𝓝 (∑' k, f s k)) := by
  have t := EulerProduct.eulerProduct_completely_multiplicative (f := fHom s) (f_summable hs)
  refine (t.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
  change (∏ p ∈ Nat.primesBelow (n+1), (1 - f s p)⁻¹) = _
  have e : Nat.primesBelow (n+1) = (Ioc 0 n).filter Nat.Prime := by
    ext i
    simp only [Nat.primesBelow,mem_filter,mem_Ioc,mem_range]
    exact ⟨fun h => ⟨⟨h.2.pos, by omega⟩,h.2⟩, fun h => ⟨by omega,h.2⟩⟩
  rw [e, prod_filter]
  rfl

def T (s : ℝ) (m : ℕ) := ∑ k ∈ Ioc 0 m, f s k

theorem approx {M : ℕ} {s : ℝ} (hs : 1 < s) :
    |(∑' k, f s k) - T s M| ≤ 2/((M:ℝ)+1) := by
  have ht : Tendsto (T s) atTop (𝓝 (∑' k, f s k)) := by
    have t := (f_summable hs).of_norm.hasSum.tendsto_sum_nat
    refine (t.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun n => ?_)
    change (∑ k ∈ range (n+1), f s k) = _
    rw [show range (n+1) = Icc 0 n by ext; simp,
      ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp [T, show f s 0 = 0 by simp [f,χ,val]]
  apply le_of_tendsto ((ht.sub_const (T s M)).abs)
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [T,T, ← sum_Ioc_consecutive _ (Nat.zero_le M) hn,add_sub_cancel_left]
  refine (abel (w := fun i => (i:ℝ)^(-s)) hn (by norm_num : (0:ℝ) ≤ 2)
    (fun k _ => χ_interval M k) (fun _ _ => by positivity) ?_).trans ?_
  · intro k hk
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < k by omega))
      (by push_cast; linarith) (by linarith)
  · push_cast
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [Real.rpow_neg (by positivity : 0 ≤ (M:ℝ)+1)] using
      Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ (M:ℝ)+1 by simp) (neg_le_neg hs.le)

theorem f_cont (k : ℕ) (hk : 0 < k) : Continuous (fun s : ℝ => f s k) := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold f
  fun_prop (disch := assumption)

theorem near_one : ∀ᶠ s : ℝ in 𝓝[>] 1,
    0.430388 < ∑' k, f s k ∧ (∑' k, f s k) < 0.430437 := by
  obtain ⟨M,hM⟩ : ∃ M : ℕ, 5000000 ≤ M := ⟨5000000,le_rfl⟩
  have c : Continuous (fun s => T s M) := by
    exact continuous_finsetSum _ fun k hk => f_cont k (mem_Ioc.mp hk).1
  have e : T 1 M = S M := by
    unfold T S
    refine sum_congr rfl fun k _ => ?_
    rw [f,Real.rpow_neg (by positivity),Real.rpow_one,div_eq_mul_inv]
  have h := S_est M (by omega)
  have t := (c.continuousAt (x := 1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 1))
  filter_upwards [self_mem_nhdsWithin,t.eventually (Metric.ball_mem_nhds _ (by
    norm_num : (0:ℝ) < 0.000001))] with s hs ht
  have hv := approx (M := M) (show 1 < s from hs)
  have he : 2 / ((M:ℝ)+1) ≤ 0.000001 := by
    have h' : (5000000:ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_iff₀ (by positivity)]
    linarith
  change T s M ∈ Metric.ball (T 1 M) _ at ht
  rw [Metric.mem_ball,Real.dist_eq,e] at ht
  constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2,
    (abs_le.mp (hv.trans he)).1,(abs_le.mp (hv.trans he)).2,h.1,h.2]

theorem compare {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hl : 0.430388 < y)
    (hu : y < 0.430437) (he : |Real.log y - Real.log x| ≤ 0.000001) :
    0.43038 ≤ x ∧ x ≤ 0.43044 := by
  have lo := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have up := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at lo
  rw [Real.log_div hy.ne' hx.ne'] at up
  have a := (le_div_iff₀ hy).mp (show (0.999999:ℝ) ≤ x/y by linarith [(abs_le.mp he).2])
  have b := (le_div_iff₀ hx).mp (show (0.999999:ℝ) ≤ y/x by linarith [(abs_le.mp he).1])
  constructor <;> linarith

theorem E_bound : ∀ᶠ N : ℕ in atTop, 0.43038 ≤ E 1 N ∧ E 1 N ≤ 0.43044 := by
  filter_upwards [uniform_log] with N hN
  have c : ContinuousAt (fun s => E s N) 1 := by
    unfold E
    rw [ContinuousAt]
    refine tendsto_finsetProd _ fun i hi => ?_
    change ContinuousAt (fun s => factor s i) 1
    unfold factor
    by_cases hp : i.Prime
    · simp only [hp,if_true]
      exact (continuousAt_const.sub (f_cont i hp.pos).continuousAt).inv₀ (f_lt le_rfl hp).ne'
    · simp only [hp,if_false]
      exact continuousAt_const
  have he : ∀ᶠ s : ℝ in 𝓝[>] 1, 0.43038 ≤ E s N ∧ E s N ≤ 0.43044 := by
    filter_upwards [near_one,self_mem_nhdsWithin] with s h hs
    have sl : 1 < s := hs
    obtain ⟨M,hM,l,u⟩ := ((eventually_ge_atTop N).and
      (((euler sl).eventually (lt_mem_nhds h.1)).and ((euler sl).eventually
        (gt_mem_nhds h.2)))).exists
    exact compare (E_pos sl.le N) (E_pos sl.le M) l u (hN M hM s sl.le)
  have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  exact ⟨ge_of_tendsto t (he.mono fun _ h => h.1),le_of_tendsto t (he.mono fun _ h => h.2)⟩

def D (p : ℕ) : ℝ :=
  if p.Prime then
    if p % 5 = 1 ∨ p % 5 = 4 then ((p:ℝ)-1)/p
    else if p % 5 = 2 ∨ p % 5 = 3 then ((p:ℝ)+1)/p else 1
    else 1

theorem D_factor (p : ℕ) : D p = (factor 1 p)⁻¹ := by
  unfold D factor
  by_cases hp : p.Prime
  · have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [if_pos hp,inv_inv,f,χ,val,Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
    split_ifs <;> field_simp <;> ring
  · simp [hp]

theorem result : ∀ᶠ n : ℕ in atTop, 2.3232 ≤ ∏ p ∈ range n, D p ∧
    (∏ p ∈ range n, D p) ≤ 2.3236 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp E_bound
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain _ | m := n
  · omega
  obtain ⟨a,b⟩ := hN m (by omega)
  have e : ∏ p ∈ range (m+1), D p = (E 1 m)⁻¹ := by
    rw [show range (m+1) = Icc 0 m by ext; simp,
      ← mul_prod_Ioc_eq_prod_Icc (Nat.zero_le m),show D 0 = 1 by simp [D], one_mul,
      E, ← prod_inv_distrib]
    exact prod_congr rfl fun p _ => D_factor p
  rw [e, ← one_div, le_div_iff₀ (E_pos le_rfl m), div_le_iff₀ (E_pos le_rfl m)]
  constructor <;> linarith

end FifthEuler

theorem OMA.solution : OMA.R_OeisA115366_conjecture_R1_H2_R1_H2_R1.H2 := by
  exact FifthEuler.result
