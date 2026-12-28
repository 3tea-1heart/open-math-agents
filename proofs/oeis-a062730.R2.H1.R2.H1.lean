import OMAReductions.R_oeis_a062730_R2_H1_R2

-- Credit: @PythonProgrammer77
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/392423

/-!
An elementary bound on the log of the lcm up to n, used at n = 3d.

The parent reduction points to a sufficient Chebyshev estimate. We prove it
here by simultaneous strong induction, with no prime number theorem input.
For n ≤ 65536 a grid of exact lcm and power comparisons suffices. Above the
grid, group von Mangoldt weights by k = floor(n / t). The coefficient of
each weight is floor(k / j) in log((n / j)!) and [k ≥ j] in ψ(n / j).
Two integer tables combine these rows to bound ψ(n) on both sides.

For a factorial row the price uses an elementary integral comparison and
a comparison of j^8192 with a power of two. Small ψ rows use induction.
The leading n(log n − 1) terms cancel. The kernel checks the coefficient
bounds for an initial interval, and the remainder formula for k mod j
proves the bound for all larger k. The search for the tables is external
to the proof. Every property of the tables used below is proved in Lean.
-/

namespace PascalPsi.Grid

noncomputable section

/-- M is the positive least common multiple of the integers in (a,b]. -/
structure Segment (a b M : Nat) : Prop where
  pos : 0 < M
  multiple : ∀ z : Nat, a < z → z ≤ b → z ∣ M
  least : ∀ v : Nat, (∀ z : Nat, a < z → z ≤ b → z ∣ v) → M ∣ v

private theorem empty : Segment 0 0 1 :=
  ⟨Nat.zero_lt_one, fun z hl hu => by omega, fun v _ => Nat.one_dvd v⟩

private theorem single (a : Nat) : Segment a (a+1) (a+1) := by
  refine ⟨Nat.succ_pos _, ?_, fun v h => h (a+1) (Nat.lt_succ_self _) (Nat.le_refl _)⟩
  intro z hl hu
  exact (show z = a+1 by omega) ▸ Nat.dvd_refl _

private theorem Segment.join {a b c M N : Nat}
    (s : Segment a b M) (t : Segment b c N) (hab : a ≤ b) (hbc : b ≤ c) :
    Segment a c (Nat.lcm M N) := by
  refine ⟨Nat.lcm_pos s.pos t.pos, ?_, ?_⟩
  · intro z hl hu
    by_cases h : z ≤ b
    · exact Nat.dvd_trans (s.multiple z hl h) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_trans (t.multiple z (by omega) hu) (Nat.dvd_lcm_right _ _)
  · intro v hv
    exact Nat.lcm_dvd (s.least v fun z hl hu => hv z hl (Nat.le_trans hu hbc))
      (t.least v fun z hl hu => hv z (Nat.lt_of_le_of_lt hab hl) hu)

private theorem Segment.le {a b c M N : Nat}
    (s : Segment a b M) (t : Segment a c N) (h : b ≤ c) : M ≤ N :=
  Nat.le_of_dvd t.pos (s.least N fun z hl hu => t.multiple z hl (Nat.le_trans hu h))

/-- Start with consecutive pairs, whose lcm is just their product.
The balanced tree keeps the intermediate operands of most gcds small. -/
private def paired (h a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun t => Nat.mul (t+1) (t+2))
    (fun j sub t => Nat.lcm (sub t) (sub (t+2^(j+1)))) h a

private theorem paired_ok (h a : Nat) : Segment a (a+2^(h+1)) (paired h a) := by
  induction h generalizing a with
  | zero =>
    have s := (single a).join (single (a+1)) (Nat.le_succ a) (Nat.le_succ (a+1))
    rw [Nat.lcm_eq_mul_div, Nat.gcd_self_add_right, Nat.gcd_one_right, Nat.div_one] at s
    exact s
  | succ h ih =>
    rw [Nat.pow_succ _ (h+1), show a+2^(h+1)*2 = a+2^(h+1)+2^(h+1) by omega]
    exact (ih a).join (ih (a+2^(h+1))) (Nat.le_add_right _ _) (Nat.le_add_right _ _)

private def tree (h a : Nat) := Nat.casesOn (motive := fun _ => Nat) h (a+1) (fun j => paired j a)

private theorem tree_ok (h a : Nat) : Segment a (a+2^h) (tree h a) := by
  cases h with
  | zero => exact single a
  | succ h => exact paired_ok h a

def upper (n : Nat) := 3006*n/1000

def lower (n : Nat) := (1380*n+999)/1000-5

private def depth (a : Nat) := if a < 256 then 0 else a.log2 - 5

private def good (a b M N : Nat) : Bool :=
  Nat.ble (N^2) (1 <<< upper (a+1)) &&
  Nat.ble (1 <<< lower b) (Nat.lcm M (a+1))

/-- Check a single pair of inequalities for the whole interval (a,b]. -/
private theorem window {a b n M N L : Nat}
    (s : Segment 0 a M) (t : Segment 0 b N) (r : Segment 0 n L)
    (g : good a b M N = true) (hl : a < n) (hu : n ≤ b) :
    L^2 ≤ 2^upper n ∧ 2^lower n ≤ L := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp g
  have h₁ := Nat.le_of_ble_eq_true x
  have h₂ := Nat.le_of_ble_eq_true y
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h₁ h₂
  have q := s.join (single a) (Nat.zero_le _) (Nat.le_succ _)
  constructor
  · exact Nat.le_trans (Nat.pow_le_pow_left (r.le t hu) _) (Nat.le_trans h₁
      (Nat.pow_le_pow_right (by decide) (by unfold upper; omega)))
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold lower; omega))
      (Nat.le_trans h₂ (q.le r hl))

/-- Take singletons through 256, then 32 blocks per doubling of the argument. -/
def runGrid (target fuel a M : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun t _ => Nat.ble target t)
    (fun _ next t m =>
      let h := depth t
      let u := t+2^h
      let w := Nat.lcm m (tree h t)
      good t u m w && next u w) fuel a M

private theorem grid_ok {target fuel a M n L : Nat}
    (ok : runGrid target fuel a M = true) (s : Segment 0 a M)
    (hl : a < n) (hu : n ≤ target) (r : Segment 0 n L) :
    L^2 ≤ 2^upper n ∧ 2^lower n ≤ L := by
  induction fuel generalizing a M with
  | zero =>
    change Nat.ble target a = true at ok
    have := Nat.le_of_ble_eq_true ok
    omega
  | succ fuel ih =>
    let h := depth a
    let b := a+2^h
    let N := Nat.lcm M (tree h a)
    change (good a b M N && runGrid target fuel b N) = true at ok
    obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp ok
    have t : Segment 0 b N := s.join (tree_ok h a) (Nat.zero_le _) (Nat.le_add_right _ _)
    by_cases hnb : n ≤ b
    · exact window s t r hg hl hnb
    · exact ih hr t (by omega)

private theorem checked : runGrid 65536 512 0 1 = true := by decide +kernel

theorem bounds {n L : Nat} (hn : n ≤ 65536) (r : Segment 0 n L) :
    L^2 ≤ 2^upper n ∧ 2^lower n ≤ L := by
  by_cases h : n = 0
  · subst n
    rw [Nat.le_antisymm (r.le empty (Nat.le_refl _)) (empty.le r (Nat.le_refl _))]
    decide
  exact grid_ok checked empty (by omega) hn r

end
end PascalPsi.Grid

namespace PascalPsi

open Real

theorem logarithmic_bounds {n M : ℕ}
    (hp : 0 < M) (h₁ : M^2 ≤ 2^Grid.upper n) (h₂ : 2^Grid.lower n ≤ M) :
    log (M:ℝ) ≤ 1042/1000 * n ∧ 956/1000 * n - 4 ≤ log (M:ℝ) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hp
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hu : (M:ℝ)^2 ≤ 2^Grid.upper n := by exact_mod_cast h₁
  have hl : (2:ℝ)^Grid.lower n ≤ (M:ℝ) := by exact_mod_cast h₂
  have hu' := Real.log_le_log (by positivity) hu
  have hl' := Real.log_le_log (by positivity) hl
  rw [Real.log_pow, Real.log_pow] at hu'
  rw [Real.log_pow] at hl'
  norm_num only [Nat.cast_ofNat] at hu'
  constructor
  · have h : (1000:ℝ)*Grid.upper n ≤ 3006*(n:ℝ) := by
      exact_mod_cast (show 1000*Grid.upper n ≤ 3006*n by unfold Grid.upper; omega)
    have g := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Grid.upper n))
    linarith only [hn, h, g, hu']
  · have h : (1380:ℝ)*n ≤ 1000*Grid.lower n+5000 := by
      exact_mod_cast (show 1380*n ≤ 1000*Grid.lower n+5000 by unfold Grid.lower; omega)
    have g := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (Grid.lower n))
    linarith only [hn, h, g, hl']

/-- The expression in this statement is definitionally Nat.lcmUpto n. -/
theorem base {n : ℕ} (hn : n ≤ 65536) :
    log (((Finset.Icc 1 n).lcm id : ℕ):ℝ) ≤ 1042/1000 * n ∧
    956/1000 * n - 4 ≤ log (((Finset.Icc 1 n).lcm id : ℕ):ℝ) := by
  have hs : Grid.Segment 0 n ((Finset.Icc 1 n).lcm id) := by
    refine ⟨Nat.pos_of_ne_zero (by simp), ?_, ?_⟩
    · intro z hl hu
      exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hl,hu⟩)
    · intro v hv
      apply Finset.lcm_dvd
      intro z hz
      exact hv z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2
  obtain ⟨hu,hl⟩ := Grid.bounds hn hs
  exact logarithmic_bounds hs.pos hu hl

end PascalPsi

namespace PascalPsi

open Real

/-- A discrete logarithmic bound for a factorial ratio. -/
theorem log_factorial_lower {a n : ℕ} (ha : 1 ≤ a) (hn : a ≤ n) :
    (n:ℝ)*log n - n - ((a:ℝ)*log a - a) ≤ log (n.factorial:ℝ) - log (a.factorial:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div (by positivity) hn'.ne'] at h
    have hh := mul_le_mul_of_nonneg_right h hn'.le
    rw [show (((n:ℝ)+1)/n-1)*n=1 by field_simp; ring] at hh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity) hfn.ne']
    linarith only [hh,ih]

private theorem log_constant :
    2 + 3*(1042806109/1000000000 : ℝ) + log 4 ≤ log 25 + 3*log 3 := by
  rw [show (25:ℝ) = 5^2 by norm_num,Real.log_pow,Real.log_four_eq]
  norm_num
  linarith only [Real.log_two_lt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9]

/-- An abstract logarithmic bound on L suffices. In the application L is lcmUpto (3*d). -/
theorem of_log {d L : ℕ} (hd : 4 ≤ d) (hl : 0 < L)
    (hψ : log (L:ℝ) ≤ (1042806109/1000000000 : ℝ)*(3*(d:ℝ))) :
    L * (2*d).choose d * d.factorial * (d^2)^d ≤ 25^d * (3*d).factorial := by
  have hc : (2*d).choose d ≤ 4^d := by
    apply (Nat.choose_le_two_pow _ _).trans
    rw [pow_mul]
    exact le_rfl
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left L hc))).trans
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL : (0:ℝ) < L := by exact_mod_cast hl
  have h₁ : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have h₃ : (0:ℝ) < (3*d).factorial := by exact_mod_cast Nat.factorial_pos (3*d)
  have h := log_factorial_lower (a:=d) (n:=3*d) (by omega) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) hd'.ne'] at h
  suffices (L:ℝ)*4^d*d.factorial*((d:ℝ)^2)^d ≤ 25^d*((3*d).factorial:ℝ) by
    exact_mod_cast this
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) h₁.ne',
    Real.log_mul hL.ne' (by positivity), Real.log_mul (by positivity) h₃.ne',
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  linarith only [hψ,h,mul_le_mul_of_nonneg_right log_constant hd'.le]

theorem of_constant {d L : ℕ} {c : ℝ} (hd : 4 ≤ d) (hl : 0 < L)
    (hc : c ≤ 1042806109/1000000000) (hψ : log (L:ℝ) ≤ c*(3*(d:ℝ))) :
    L * (2*d).choose d * d.factorial * (d^2)^d ≤ 25^d * (3*d).factorial :=
  of_log hd hl (hψ.trans (mul_le_mul_of_nonneg_right hc (by positivity)))

end PascalPsi

namespace PsiLP
open Real

noncomputable def mainTerm (x : ℝ) := x * (log x - 1)

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mainTerm x + (y - x)*log x ≤ mainTerm y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have s := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul (x/y),div_mul_cancel₀ _ hy.ne'] at s
  unfold mainTerm
  linarith only [s]

lemma fac_integral (m : ℕ) (hm : 0 < m) :
    mainTerm m + 1 ≤ log (m.factorial : ℝ) ∧
    log (m.factorial : ℝ) ≤ mainTerm m + 1 + log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [mainTerm]
  | succ m hm ih =>
    have h : (0:ℝ) < m := by exact_mod_cast hm
    have g : 0 < (m:ℝ)+1 := by linarith
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul g.ne' (by positivity)]
    exact ⟨by linarith only [ih.1,tangent g h], by linarith only [ih.2,tangent h g]⟩

lemma log_loss {x : ℝ} (hx : 65536 ≤ x) : 1 + log x ≤ 13/65536*x := by
  have a : 0 < x := by linarith
  have h := log_le_sub_one_of_pos (div_pos a (show (0:ℝ)<65536 by norm_num))
  rw [log_div a.ne' (by norm_num),show (65536:ℝ) = 2^16 by norm_num, log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

lemma fac_error (n j : ℕ) (hn : 65536 ≤ n) (hj : 1 ≤ j) (hj' : j ≤ n) :
    |log ((n/j).factorial : ℝ) - mainTerm ((n:ℝ)/j)| ≤ 13/65536*n := by
  have hr : (65536:ℝ) ≤ n := by exact_mod_cast hn
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjp : (0:ℝ) < j := by linarith
  have hnp : (0:ℝ) < n := by linarith
  let m := n/j
  let x := (n:ℝ)/j
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hj).mpr (by simpa using hj')
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := by linarith
  have mx : (m:ℝ) ≤ x := by
    apply (le_div_iff₀ hjp).mpr
    exact_mod_cast Nat.div_mul_le_self n j
  have xm : x ≤ (m:ℝ)+1 := by
    apply (div_le_iff₀ hjp).mpr
    have h : n < (m+1)*j := (Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _)
    exact_mod_cast h.le
  have xp : 0 < x := hmp.trans_le mx
  have xn : x ≤ n := div_le_self hnp.le hjr
  have ml := log_nonneg hm'
  have xl := log_nonneg (hm'.trans mx)
  have le := log_le_log xp xn
  have lo := tangent hmp xp
  have hi := tangent xp hmp
  obtain ⟨a,b⟩ := fac_integral m hm
  change |log (m.factorial : ℝ) - mainTerm x| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [a,hi,le,log_loss hr,mul_nonneg (sub_nonneg.mpr xm) xl]
  · linarith only [b,lo,log_le_log hmp mx,le,log_loss hr,mul_nonneg (sub_nonneg.mpr mx) ml]

end PsiLP

namespace PsiLP
open Real Finset

/- Each row is a signed factorial term or a recursively bounded ψ term. -/
inductive Row where
  | fp (j u q : ℕ)
  | fm (j u q : ℕ)
  | sp (j u : ℕ) (p : ℤ)
  | sm (j u : ℕ) (p : ℤ)

def Row.good (M : ℕ) : Row → Bool
  | .fp j _ q => decide (0 < j ∧ j ≤ 65536 ∧ 2^q ≤ j^8192)
  | .fm j _ q => decide (0 < j ∧ j ≤ 65536 ∧ j^8192 ≤ 2^q)
  | .sp j u p => decide (2 ≤ j ∧ j ≤ M ∧ (68288512000000 : ℤ)*u ≤ p*j)
  | .sm j u p => decide (2 ≤ j ∧ j ≤ M ∧
      ((5000000000:ℤ)*j-62652416000000)*u ≤ p*j)

def Row.cost : Row → ℤ
  | .fp j u q => (u:ℤ) * ((13000000000:ℤ)*j - 5545177440*q)
  | .fm j u q => (u:ℤ) * ((13000000000:ℤ)*j + 5545177448*q)
  | .sp _ _ p | .sm _ _ p => p

def Row.leading : Row → ℤ
  | .fp _ u _ => u
  | .fm _ u _ => -(u : ℤ)
  | _ => 0

def Row.bottom : Row → ℤ
  | .fp j u _ => -(u:ℤ)*(j-1:ℕ)
  | .fm _ _ _ => 0
  | .sp _ u _ => u
  | .sm _ u _ => -(u:ℤ)

def Row.value (k : ℕ) : Row → ℤ
  | .fp j u _ => (u:ℤ)*j*(k/j:ℕ)
  | .fm j u _ => -(u:ℤ)*j*(k/j:ℕ)
  | .sp j u _ => if j ≤ k then (u:ℤ) else 0
  | .sm j u _ => if j ≤ k then -(u:ℤ) else 0

lemma row_bottom {M k : ℕ} (r : Row) (hr : r.good M) (hk : M ≤ k) :
    r.leading*k + r.bottom ≤ r.value k := by
  cases r with
  | fp j u q =>
    simp only [Row.good,decide_eq_true_eq] at hr
    have h : k ≤ j * (k/j) + (j-1) := by
      have := Nat.mod_add_div k j
      have := Nat.mod_lt k hr.1
      omega
    have t : (k:ℤ) ≤ j*(k/j:ℕ) + ((j-1:ℕ):ℤ) := by exact_mod_cast h
    simp only [Row.value,Row.leading,Row.bottom]
    linarith only [mul_le_mul_of_nonneg_left t (Int.natCast_nonneg u)]
  | fm j u q =>
    have h : (j:ℤ)*(k/j:ℕ) ≤ k := by exact_mod_cast Nat.mul_div_le k j
    simp only [Row.value,Row.leading,Row.bottom]
    linarith only [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg u)]
  | sp j u p =>
    simp only [Row.good,decide_eq_true_eq] at hr
    simp [Row.value,Row.leading,Row.bottom,hr.2.1.trans hk]
  | sm j u p =>
    simp only [Row.good,decide_eq_true_eq] at hr
    simp [Row.value,Row.leading,Row.bottom,hr.2.1.trans hk]

def tab (f : Row → ℤ) : List Row → ℤ
  | [] => 0
  | r :: rs => f r + tab f rs

def prefixOK (rs : List Row) (t : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (t ≤ tab (Row.value (k+1)) rs) && prefixOK rs t k

lemma tab_bottom {M k : ℕ} {rs : List Row} (hr : rs.all (Row.good M))
    (hk : M ≤ k) : tab Row.leading rs*k + tab Row.bottom rs ≤ tab (Row.value k) rs := by
  induction rs with
  | nil => simp [tab]
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hr
    simp only [tab]
    linarith only [row_bottom r hr.1 hk,ih hr.2]

lemma tab_bound {M : ℕ} {rs : List Row} {t : ℤ} (hr : rs.all (Row.good M))
    (h0 : tab Row.leading rs = 0) (hb : t ≤ tab Row.bottom rs)
    (hp : prefixOK rs t M) (k : ℕ) (hk : 1 ≤ k) : t ≤ tab (Row.value k) rs := by
  by_cases h : M ≤ k
  · have e := tab_bottom hr h
    rw [h0, zero_mul,zero_add] at e
    exact hb.trans e
  · have check (m : ℕ) (hm : prefixOK rs t m) (e : k ≤ m) :
        t ≤ tab (Row.value k) rs := by
      induction m with
      | zero => omega
      | succ i ih =>
        simp only [prefixOK,Bool.and_eq_true,decide_eq_true_eq] at hm
        by_cases r : k = i+1
        · subst k; exact hm.1
        exact ih hm.2 (by omega)
    exact check M hp (by omega)

end PsiLP

namespace PsiLP

open Finset

/-- Weight all prime powers with the same quotient by their von Mangoldt mass. -/
noncomputable def wt (n k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 n, if n/t = k then ArithmeticFunction.vonMangoldt t else 0

lemma wt_nn (n k : ℕ) : 0 ≤ wt n k := by
  unfold wt
  apply Finset.sum_nonneg
  intro t _
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private lemma wt_eval (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Icc 1 n, wt n k * f k =
      ∑ t ∈ Icc 1 n, ArithmeticFunction.vonMangoldt t * f (n/t) := by
  simp only [wt, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨pos, le⟩ := Finset.mem_Icc.mp ht
  have hq : n/t ∈ Icc 1 n :=
    Finset.mem_Icc.mpr ⟨Nat.div_pos le pos, Nat.div_le_self _ _⟩
  rw [Finset.sum_eq_single_of_mem (n/t) hq]
  · simp
  · intro k _ ne
    simp [Ne.symm ne]

/-- In the divisor sum for the LCM only prime powers contribute. Such a
power divides the LCM exactly when it occurs among the original integers. -/
private lemma log_lcm_expand (m : ℕ) :
    Real.log (m.lcmUpto : ℝ) = ∑ t ∈ Icc 1 m, ArithmeticFunction.vonMangoldt t := by
  have nonzero : m.lcmUpto ≠ 0 := by simp [Nat.lcmUpto]
  rw [← ArithmeticFunction.vonMangoldt_sum]
  symm
  apply Finset.sum_subset
  · intro t ht
    exact Nat.mem_divisors.mpr ⟨Finset.dvd_lcm (f := id) ht, nonzero⟩
  · intro t ht outside
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro hp
    obtain ⟨p, k, prime, pos, rfl⟩ := (isPrimePow_nat_iff _).mp hp
    have big := (prime.pow_dvd_iff_le_factorization nonzero).mp
      (Nat.dvd_of_mem_divisors ht)
    have nz (i) (hi : i ∈ Icc 1 m) : id i ≠ 0 :=
      Nat.ne_of_gt (Finset.mem_Icc.mp hi).1
    rw [Nat.lcmUpto, Finset.factorization_lcm nz] at big
    have small : (Icc 1 m).sup (fun i => (id i).factorization p) ≤ k - 1 := by
      apply Finset.sup_le
      intro i hi
      have h : ¬k ≤ (id i).factorization p := by
        intro e
        have d := (prime.pow_dvd_iff_le_factorization (nz i hi)).mpr e
        have le := Nat.le_of_dvd (Finset.mem_Icc.mp hi).1 d
        exact outside (Finset.mem_Icc.mpr
          ⟨Nat.pow_pos prime.pos, le.trans (Finset.mem_Icc.mp hi).2⟩)
      omega
    exact (Nat.not_lt_of_ge (big.trans small)) (by omega)

lemma psi_exp (n j : ℕ) (hj : 0 < j) :
    Real.log ((n/j).lcmUpto : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, wt n k * (if j ≤ k then (1:ℝ) else 0) := by
  have cut : ((Icc 1 n).filter fun t => j ≤ n/t) = Icc 1 (n/j) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨lo, _⟩, h⟩
      refine ⟨lo, (Nat.le_div_iff_mul_le hj).mpr ?_⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le lo).mp h
    · rintro ⟨lo, h⟩
      refine ⟨⟨lo, h.trans (Nat.div_le_self _ _)⟩, (Nat.le_div_iff_mul_le lo).mpr ?_⟩
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hj).mp h
  rw [log_lcm_expand, wt_eval n (fun k => if j ≤ k then (1:ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, cut]

/-- On increasing m by one, the quotient by t rises exactly when t divides
the new integer. The added mass is the logarithm of that integer. -/
private lemma log_factorial_expand (n m : ℕ) (hm : m ≤ n) :
    Real.log (m.factorial : ℝ) =
      ∑ t ∈ Icc 1 n, ArithmeticFunction.vonMangoldt t * ((m/t : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have divs : ((Icc 1 n).filter fun t => t ∣ m+1) = (m+1).divisors := by
      ext t
      constructor
      · intro ht
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ht).2, Nat.succ_ne_zero m⟩
      · intro ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_mem_divisors ht, (Nat.divisor_le ht).trans hm⟩,
          Nat.dvd_of_mem_divisors ht⟩
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
      add_comm, ih (Nat.le_of_succ_le hm), ← ArithmeticFunction.vonMangoldt_sum,
      ← divs, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ∣ m+1
    · rw [Nat.succ_div_of_dvd ht, Nat.cast_add, Nat.cast_one, mul_add, mul_one, if_pos ht]
    · rw [Nat.succ_div_of_not_dvd ht, if_neg ht, add_zero]

lemma fac_exp (n j : ℕ) (hj : 0 < j) :
    Real.log ((n/j).factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, wt n k * ((k/j : ℕ) : ℝ) := by
  have le : n/j ≤ n := (Nat.le_mul_of_pos_right (n/j) hj).trans (Nat.div_mul_le_self n j)
  rw [log_factorial_expand n _ le, wt_eval n (fun k => ((k/j : ℕ) : ℝ))]
  apply Finset.sum_congr rfl
  intro t _
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm j t]

end PsiLP

namespace PsiLP
open Real Finset

lemma fac_center {n j : ℕ} (hn : 65536 ≤ n) (hj : 0 < j) (hl : j ≤ 65536) :
    |(j:ℝ)*log ((n/j).factorial : ℝ) - (mainTerm n - n*log j)| ≤
      (j:ℝ)*(13/65536*n) := by
  have er := fac_error n j hn hj (hl.trans hn)
  have g : (0:ℝ) < j := by exact_mod_cast hj
  have x : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : mainTerm n - n*log j = (j:ℝ) * mainTerm ((n:ℝ)/j) := by
    unfold mainTerm
    rw [log_div x.ne' g.ne']
    field_simp
    ring
  rw [h,← mul_sub,abs_mul,abs_of_pos g]
  exact mul_le_mul_of_nonneg_left er g.le

lemma log_lower {j q : ℕ} (h : 2^q ≤ j^8192) :
    5545177440*(q:ℝ) ≤ 65536000000000 * log j := by
  have hn : (2:ℝ)^q ≤ (j:ℝ)^8192 := by exact_mod_cast h
  have a := log_le_log (by positivity) hn
  rw [log_pow,log_pow] at a
  push_cast at a
  have lo : (0.693147180:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [a,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α:=ℝ) q)]

lemma log_upper {j q : ℕ} (hj : 0 < j) (h : j^8192 ≤ 2^q) :
    65536000000000 * log j ≤ 5545177448*(q:ℝ) := by
  have hn : (j:ℝ)^8192 ≤ (2:ℝ)^q := by exact_mod_cast h
  have a := log_le_log (by positivity) hn
  rw [log_pow,log_pow] at a
  push_cast at a
  have hi : log 2 ≤ (0.693147181:ℝ) := by linarith [log_two_lt_d9]
  linarith only [a,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) q)]

lemma fac_plus {n j q : ℕ} (hn : 65536 ≤ n) (hj : 0 < j) (hl : j ≤ 65536)
    (hq : 2^q ≤ j^8192) :
    (j:ℝ) * log ((n/j).factorial : ℝ) ≤ mainTerm n +
      (13000000000*(j:ℝ) - 5545177440*q)*n/65536000000000 := by
  have top := (abs_le.mp (fac_center hn hj hl)).2
  have t := mul_le_mul_of_nonneg_right (log_lower hq) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [top,t]

lemma fac_minus {n j q : ℕ} (hn : 65536 ≤ n) (hj : 0 < j) (hl : j ≤ 65536)
    (hq : j^8192 ≤ 2^q) :
    -(j:ℝ) * log ((n/j).factorial : ℝ) ≤ -mainTerm n +
      (13000000000*(j:ℝ) + 5545177448*q)*n/65536000000000 := by
  have bot := (abs_le.mp (fac_center hn hj hl)).1
  have t := mul_le_mul_of_nonneg_right (log_upper hj hq) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [bot,t]

end PsiLP

namespace PsiLP
open Real Finset

noncomputable def pfun (n : ℕ) := log (n.lcmUpto : ℝ)

def bounds (n : ℕ) := pfun n ≤ 1042/1000*n ∧ 956/1000*n - 4 ≤ pfun n

lemma child_est {n j : ℕ} (hn : 65536 ≤ n) (hj : 2 ≤ j)
    (ih : ∀ z, z < n → bounds z) :
    pfun (n/j)*j ≤ 1042/1000*n ∧ 956/1000*n - 5*j ≤ pfun (n/j)*j := by
  obtain ⟨a,b⟩ := ih _ (Nat.div_lt_self (by omega : 0 < n) hj)
  have hj' := Nat.cast_nonneg (α:=ℝ) j
  have h : ((n/j : ℕ) : ℝ)*j ≤ n := by exact_mod_cast Nat.div_mul_le_self n j
  have h' : (n:ℝ) < (((n/j : ℕ) : ℝ)+1)*j := by
    have e : n < (n/j+1)*j := (Nat.div_lt_iff_lt_mul (by omega : 0 < j)).mp (by omega)
    exact_mod_cast e
  exact ⟨by linarith only [h,mul_le_mul_of_nonneg_right a hj'],
    by linarith only [h',hj',mul_le_mul_of_nonneg_right b hj']⟩

lemma child_plus {n j u : ℕ} {p : ℤ} (hn : 65536 ≤ n) (hj : 2 ≤ j)
    (ih : ∀ z, z < n → bounds z) (hp : (68288512000000:ℤ)*u ≤ p*j) :
    (u:ℝ)*pfun (n/j) ≤ p*n/65536000000000 := by
  have t : 68288512000000*(u:ℝ) ≤ (p:ℝ)*j := by exact_mod_cast hp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j by positivity)
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right (child_est hn hj ih).1 (Nat.cast_nonneg (α:=ℝ) u)]

lemma child_minus {n j u : ℕ} {p : ℤ} (hn : 65536 ≤ n) (hj : 2 ≤ j)
    (ih : ∀ z, z < n → bounds z)
    (hp : ((5000000000:ℤ)*j-62652416000000)*u ≤ p*j) :
    -(u:ℝ)*pfun (n/j) ≤ p*n/65536000000000 := by
  have t : (5000000000*(j:ℝ)-62652416000000)*u ≤ (p:ℝ)*j := by exact_mod_cast hp
  have g : 65536 ≤ (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j by positivity)
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right (child_est hn hj ih).2 (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_right g (show 0 ≤ (u:ℝ)*j by positivity)]

end PsiLP

namespace PsiLP
open Real Finset

noncomputable def weighted (n : ℕ) (f : ℕ → ℤ) :=
  ∑ k ∈ Icc 1 n, wt n k * (f k : ℝ)

lemma row_fac (n j : ℕ) (v : ℤ) (hj : 0 < j) :
    weighted n (fun k => v*j*(k/j:ℕ)) =
      (v:ℝ)*j*log ((n/j).factorial : ℝ) := by
  rw [fac_exp n j hj,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Int.cast_mul,Int.cast_natCast]
  ring

lemma row_psi (n j : ℕ) (v : ℤ) (hj : 0 < j) :
    weighted n (fun k => if j ≤ k then v else 0) =
      (v:ℝ)*pfun (n/j) := by
  unfold pfun
  rw [psi_exp n j hj,mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : j ≤ k <;> simp [h,mul_comm]

lemma row_price {n M : ℕ} (hn : 65536 ≤ n) (ih : ∀ z, z < n → bounds z)
    (r : Row) (hr : r.good M = true) :
    weighted n (fun k => Row.value k r) ≤
    (r.leading:ℝ)*mainTerm n + (r.cost:ℝ)*n/65536000000000 := by
  cases r with
  | fp j u q =>
    simp only [Row.good,decide_eq_true_eq] at hr
    have h := mul_le_mul_of_nonneg_left (fac_plus hn hr.1 hr.2.1 hr.2.2)
      (Nat.cast_nonneg (α:=ℝ) u)
    simp only [Row.value,Row.leading,Row.cost]
    rw [row_fac _ _ _ hr.1]
    push_cast
    linarith only [h]
  | fm j u q =>
    simp only [Row.good,decide_eq_true_eq] at hr
    have h := mul_le_mul_of_nonneg_left (fac_minus hn hr.1 hr.2.1 hr.2.2)
      (Nat.cast_nonneg (α:=ℝ) u)
    simp only [Row.value,Row.leading,Row.cost]
    rw [row_fac _ _ _ hr.1]
    push_cast
    linarith only [h]
  | sp j u p =>
    simp only [Row.good,decide_eq_true_eq] at hr
    simp only [Row.value,Row.leading,Row.cost]
    rw [row_psi _ _ _ (by omega)]
    simpa using child_plus hn hr.1 ih hr.2.2
  | sm j u p =>
    simp only [Row.good,decide_eq_true_eq] at hr
    simp only [Row.value,Row.leading,Row.cost]
    rw [row_psi _ _ _ (by omega)]
    simpa using child_minus hn hr.1 ih hr.2.2

lemma tab_price {n M : ℕ} (hn : 65536 ≤ n) (ih : ∀ z, z < n → bounds z)
    (rs : List Row) (hr : rs.all (Row.good M)) :
    weighted n (fun k => tab (Row.value k) rs) ≤
    (tab Row.leading rs:ℝ)*mainTerm n + (tab Row.cost rs:ℝ)*n/65536000000000 := by
  induction rs with
  | nil => simp [weighted,tab]
  | cons r rs hs =>
    rw [List.all_cons,Bool.and_eq_true] at hr
    have a := row_price hn ih r hr.1
    have b := hs hr.2
    unfold weighted at a b ⊢
    simp only [tab,Int.cast_add,mul_add,sum_add_distrib]
    linarith only [a,b]

lemma compare_psi {n M : ℕ} (hn : 65536 ≤ n) (ih : ∀ z, z < n → bounds z)
    {rs : List Row} {t : ℤ} (hr : rs.all (Row.good M))
    (h0 : tab Row.leading rs = 0) (hb : t ≤ tab Row.bottom rs)
    (hp : prefixOK rs t M) :
    (t:ℝ) * pfun n ≤ (tab Row.cost rs:ℝ)*n/65536000000000 := by
  have a := tab_price hn ih rs hr
  rw [h0,Int.cast_zero,zero_mul,zero_add] at a
  apply le_trans _ a
  have e := row_psi n 1 t (by decide)
  rw [Nat.div_one] at e
  rw [← e]
  apply sum_le_sum
  intro k hk
  have h := (mem_Icc.mp hk).1
  simp only [if_pos h]
  exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (tab_bound hr h0 hb hp k h)) (wt_nn n k)

end PsiLP

namespace PsiLP
open Real Finset

def within (rs : List Row) (t : ℤ) (m : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => decide (t ≤ tab (Row.value (m+i+1)) rs) && within rs t m i

theorem extend {rs : List Row} {t : ℤ} {m i : ℕ}
    (h : prefixOK rs t m) (g : within rs t m i) : prefixOK rs t (m+i) := by
  induction i with
  | zero => exact h
  | succ k ih =>
    rw [within,Bool.and_eq_true] at g
    rw [Nat.add_succ,prefixOK,Bool.and_eq_true]
    exact ⟨g.1,ih g.2⟩

def hiTab : List Row := [
  .fp 1 99999999 0,
  .fm 2 50000000 8193,
  .fm 3 33333333 12985,
  .fm 5 20000000 19022,
  .fp 6 16666667 21176,
  .fm 7 14285714 22998,
  .fp 10 10000000 27213,
  .fm 11 9090909 28340,
  .fm 13 4623201 30315,
  .fp 14 6019371 31189,
  .fp 15 6666667 32005,
  .fm 17 4957129 33485,
  .fm 19 3755578 34800,
  .fp 21 748991 35981,
  .fp 22 3830509 36531,
  .fm 23 2857774 37058,
  .fm 24 1427967 37561,
  .fp 26 2311601 38506,
  .fp 28 561743 39381,
  .fm 29 542373 39797,
  .fm 30 3427120 40198,
  .fm 31 507381 40585,
  .fp 33 476630 41323,
  .fp 34 1470588 41676,
  .fp 35 449394 42019,
  .fm 37 76043 42676,
  .fp 38 901874 42991,
  .fm 41 1219512 43890,
  .sp 2 30 1024327680000000,
  .sm 13 24169578 (-116362417910034461538),
  .sm 17 15728803 (-57888856499002823529),
  .sm 19 28644014 (-94310289458306526315),
  .sp 21 84271197 274035935599469714286,
  .sp 22 15728803 48822570564142545455,
  .sm 29 81457606 (-175576016020899862068),
  .sp 34 34271197 68833207282025411765,
  .sp 35 84271197 164421561359681828572,
  .sm 41 50000000 (-76155385365853658536),
  .sm 43 18542394 (-26924166693346604651),
  .sp 51 18542394 24828088140739764706,
  .sp 57 71355986 85487615898821614036,
  .sp 58 15728803 18518906076054068966,
  .sm 59 97186408 (-102716835139012338983),
  .sp 65 60101619 63142309696937353847,
  .sm 71 25830422 (-22664345701261295774),
  .sm 79 50000000 (-39403427848101265822),
  .sp 92 28644014 21261490149643130435,
  .sp 93 15728803 11549425294743397850,
  .sp 95 71355986 51292569539292968422,
  .sp 96 34271197 24378427579050666667,
  .sm 101 65728803 (-40444309536861861386),
  .sm 103 31457606 (-18977615052292194174),
  .sm 107 100000000 (-58053659813084112149),
  .sp 119 81457606 46744694998506487395,
  .sp 120 37084789 21103875488699733334,
  .sp 123 50000000 27759557723577235773,
  .sp 124 15728803 8662068971057548388,
  .sm 127 94372816 (-46084710149318551181),
  .sp 147 44372816 20613289645508789116,
  .sp 148 2813592 1298216290912864865,
  .sm 149 28644014 (-11901187185287409395),
  .sp 189 71355986 25781979398057312170,
  .sp 190 37084789 13328763466547200000,
  .sm 191 65728803 (-21231923046455748691),
  .sm 193 2813592 (-899291296156849740),
  .sm 223 12915211 (-3563985255761327354),
  .sp 255 18542394 4965617628147952942,
  .sp 276 52813592 13067252213967768116,
  .sm 277 41559225 (-9192152804016606498),
  .sm 331 25830422 (-4760087601781123867),
  .sm 347 12915211 (-2267323576987827089),
  .sp 418 37084789 6058528848430545455,
  .sp 456 24169578 3619527450192842106,
  .sp 460 50000000 7422664347826086957,
  .sm 461 97186408 (-12722231221522186550),
  .sp 539 5627184 712935105955858999,
  .sp 540 2813592 355807427879822223,
  .sm 541 7288027 (-807575575578987060),
  .sp 627 21355986 2325946580913607656,
  .sp 665 5627184 577852664827380452,
  .sp 666 2813592 288492509091747748,
  .sm 700 14576055 (-1231726955712685714),
  .sp 819 2813592 234598304096586081,
  .sp 820 50000000 4163933658536585366,
  .sp 875 24169578 1886290876900498286,
  .sm 877 20203238 (-1342292443663635119),
  .sm 937 11762463 (-727683656249314834),
  .sm 1091 21864082 (-1146259389195336388),
  .sp 1312 8440775 439335339082926830,
  .sp 1370 591690176 29493169112451176643]

set_option maxHeartbeats 5000000 in
theorem hiTo40 : prefixOK hiTab (99999999) 40 = true :=
  extend (m := 0) (i := 40) (by rfl) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo80 : prefixOK hiTab (99999999) 80 = true :=
  extend (m := 40) (i := 40) hiTo40 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo120 : prefixOK hiTab (99999999) 120 = true :=
  extend (m := 80) (i := 40) hiTo80 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo160 : prefixOK hiTab (99999999) 160 = true :=
  extend (m := 120) (i := 40) hiTo120 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo200 : prefixOK hiTab (99999999) 200 = true :=
  extend (m := 160) (i := 40) hiTo160 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo240 : prefixOK hiTab (99999999) 240 = true :=
  extend (m := 200) (i := 40) hiTo200 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo280 : prefixOK hiTab (99999999) 280 = true :=
  extend (m := 240) (i := 40) hiTo240 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo320 : prefixOK hiTab (99999999) 320 = true :=
  extend (m := 280) (i := 40) hiTo280 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo360 : prefixOK hiTab (99999999) 360 = true :=
  extend (m := 320) (i := 40) hiTo320 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo400 : prefixOK hiTab (99999999) 400 = true :=
  extend (m := 360) (i := 40) hiTo360 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo440 : prefixOK hiTab (99999999) 440 = true :=
  extend (m := 400) (i := 40) hiTo400 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo480 : prefixOK hiTab (99999999) 480 = true :=
  extend (m := 440) (i := 40) hiTo440 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo520 : prefixOK hiTab (99999999) 520 = true :=
  extend (m := 480) (i := 40) hiTo480 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo560 : prefixOK hiTab (99999999) 560 = true :=
  extend (m := 520) (i := 40) hiTo520 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo600 : prefixOK hiTab (99999999) 600 = true :=
  extend (m := 560) (i := 40) hiTo560 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo640 : prefixOK hiTab (99999999) 640 = true :=
  extend (m := 600) (i := 40) hiTo600 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo680 : prefixOK hiTab (99999999) 680 = true :=
  extend (m := 640) (i := 40) hiTo640 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo720 : prefixOK hiTab (99999999) 720 = true :=
  extend (m := 680) (i := 40) hiTo680 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo760 : prefixOK hiTab (99999999) 760 = true :=
  extend (m := 720) (i := 40) hiTo720 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo800 : prefixOK hiTab (99999999) 800 = true :=
  extend (m := 760) (i := 40) hiTo760 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo840 : prefixOK hiTab (99999999) 840 = true :=
  extend (m := 800) (i := 40) hiTo800 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo880 : prefixOK hiTab (99999999) 880 = true :=
  extend (m := 840) (i := 40) hiTo840 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo920 : prefixOK hiTab (99999999) 920 = true :=
  extend (m := 880) (i := 40) hiTo880 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo960 : prefixOK hiTab (99999999) 960 = true :=
  extend (m := 920) (i := 40) hiTo920 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1000 : prefixOK hiTab (99999999) 1000 = true :=
  extend (m := 960) (i := 40) hiTo960 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1040 : prefixOK hiTab (99999999) 1040 = true :=
  extend (m := 1000) (i := 40) hiTo1000 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1080 : prefixOK hiTab (99999999) 1080 = true :=
  extend (m := 1040) (i := 40) hiTo1040 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1120 : prefixOK hiTab (99999999) 1120 = true :=
  extend (m := 1080) (i := 40) hiTo1080 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1160 : prefixOK hiTab (99999999) 1160 = true :=
  extend (m := 1120) (i := 40) hiTo1120 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1200 : prefixOK hiTab (99999999) 1200 = true :=
  extend (m := 1160) (i := 40) hiTo1160 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1240 : prefixOK hiTab (99999999) 1240 = true :=
  extend (m := 1200) (i := 40) hiTo1200 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1280 : prefixOK hiTab (99999999) 1280 = true :=
  extend (m := 1240) (i := 40) hiTo1240 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1320 : prefixOK hiTab (99999999) 1320 = true :=
  extend (m := 1280) (i := 40) hiTo1280 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1360 : prefixOK hiTab (99999999) 1360 = true :=
  extend (m := 1320) (i := 40) hiTo1320 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem hiTo1370 : prefixOK hiTab (99999999) 1370 = true :=
  extend (m := 1360) (i := 10) hiTo1360 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem hiVerify :
    hiTab.all (Row.good 1370) = true ∧ tab Row.leading hiTab = 0 ∧
    (99999999 : ℤ) ≤ tab Row.bottom hiTab ∧ prefixOK hiTab (99999999) 1370 = true ∧
    tab Row.cost hiTab ≤ 68288512000000 * (99999999) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, hiTo1370, by decide +kernel⟩

def loTab : List Row := [
  .fm 1 99999997 1,
  .fp 2 50000000 8192,
  .fp 3 33333333 12984,
  .fp 5 20000000 19021,
  .fm 6 16666667 21177,
  .fp 7 14285714 22997,
  .fm 10 10000000 27214,
  .fp 11 8118709 28339,
  .fp 13 6869677 30314,
  .fm 14 5802791 31190,
  .fm 15 6666667 32006,
  .fp 17 3774424 33484,
  .fp 19 4137452 34799,
  .fm 21 1349068 35982,
  .fm 22 2771608 36532,
  .fp 23 3116069 37057,
  .fm 26 2056577 38507,
  .fp 28 341767 39381,
  .fp 29 1235682 39796,
  .fp 30 3545989 40197,
  .fp 31 326834 40584,
  .fm 33 534431 41324,
  .fm 34 1385040 41677,
  .fm 35 214411 42020,
  .fp 36 104227 42352,
  .fp 37 101410 42675,
  .fm 38 2068726 42992,
  .fm 39 740840 43299,
  .fp 41 965536 43889,
  .sp 2 8 273154048000000,
  .sp 11 10694202 66390103782493090910,
  .sp 13 10694202 56176241662109538462,
  .sm 14 18760931 (-83864599170664000000),
  .sp 17 35834791 143947326777705411765,
  .sp 19 21388403 76872748154017684211,
  .sm 21 71669582 (-213464150471433904761),
  .sm 26 35834791 (-86172219622117538461),
  .sp 29 35834791 84382915697275586207,
  .sp 31 83488497 183913071911176258065,
  .sm 33 71669582 (-135710514696367030303),
  .sm 34 17073860 (-31376941860169411764),
  .sp 42 9569488 15559192764806095239,
  .sp 43 100000000 158810493023255813954,
  .sm 55 89305798 (-101284816601053963636),
  .sp 61 50843535 56918513933933114755,
  .sm 62 10131845 (-10187801545766451612),
  .sm 63 71669582 (-70915818217144634920),
  .sp 73 96247814 90035890428942027398,
  .sp 83 60413023 49705005374599710844,
  .sm 85 28330418 (-20740337721645741176),
  .sm 90 6379659 (-4409224478401600000),
  .sm 91 89305798 (-61039449114483164835),
  .sm 92 50843535 (-34370459561201739130),
  .sp 103 82926140 54979637927220194175,
  .sp 109 96247814 60299266067089614679,
  .sp 113 39586977 23923325255824991151,
  .sm 115 71669582 (-38687499620522713043),
  .sm 116 35834791 (-19175448743319448275),
  .sm 117 60413023 (-32048548977423658119),
  .sp 131 64165209 33448447670068763359,
  .sp 139 21950760 10784062860928920864,
  .sm 140 20826046 (-9215884753050971428),
  .sp 173 3752186 1481105194723884394,
  .sp 181 33207318 12528609578623292818,
  .sp 199 35272434 12104030313960844222,
  .sm 203 35834791 (-10880610444039684729),
  .sm 204 17073860 (-5158349226694901960),
  .sm 205 32082605 (-9644722169261853658),
  .sp 229 100000000 29820310917030567686,
  .sm 242 28330418 (-7192931108305322314),
  .sp 271 49718822 12528503220564073801,
  .sm 272 17073860 (-3847419595021176470),
  .sm 273 24015876 (-5391468802257934065),
  .sp 317 25702946 5536958789767671925,
  .sm 319 25140589 (-4811973044069040752),
  .sm 322 46528992 (-8820627595418236024),
  .sp 383 53471008 9533826557337065275,
  .sm 385 62478139 (-9854898540152789610),
  .sp 503 36397148 4941365960166552684,
  .sp 571 6001614 717760577335145360,
  .sp 593 6942015 799426432768431704,
  .sp 661 43901520 4535506014127443268,
  .sm 663 51783937 (-4634577695153532428),
  .sp 887 13505986 1039801225516157836,
  .sp 944 614111539 44424537288495728814]

set_option maxHeartbeats 5000000 in
theorem loTo40 : prefixOK loTab (-99999997) 40 = true :=
  extend (m := 0) (i := 40) (by rfl) (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo80 : prefixOK loTab (-99999997) 80 = true :=
  extend (m := 40) (i := 40) loTo40 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo120 : prefixOK loTab (-99999997) 120 = true :=
  extend (m := 80) (i := 40) loTo80 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo160 : prefixOK loTab (-99999997) 160 = true :=
  extend (m := 120) (i := 40) loTo120 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo200 : prefixOK loTab (-99999997) 200 = true :=
  extend (m := 160) (i := 40) loTo160 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo240 : prefixOK loTab (-99999997) 240 = true :=
  extend (m := 200) (i := 40) loTo200 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo280 : prefixOK loTab (-99999997) 280 = true :=
  extend (m := 240) (i := 40) loTo240 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo320 : prefixOK loTab (-99999997) 320 = true :=
  extend (m := 280) (i := 40) loTo280 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo360 : prefixOK loTab (-99999997) 360 = true :=
  extend (m := 320) (i := 40) loTo320 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo400 : prefixOK loTab (-99999997) 400 = true :=
  extend (m := 360) (i := 40) loTo360 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo440 : prefixOK loTab (-99999997) 440 = true :=
  extend (m := 400) (i := 40) loTo400 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo480 : prefixOK loTab (-99999997) 480 = true :=
  extend (m := 440) (i := 40) loTo440 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo520 : prefixOK loTab (-99999997) 520 = true :=
  extend (m := 480) (i := 40) loTo480 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo560 : prefixOK loTab (-99999997) 560 = true :=
  extend (m := 520) (i := 40) loTo520 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo600 : prefixOK loTab (-99999997) 600 = true :=
  extend (m := 560) (i := 40) loTo560 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo640 : prefixOK loTab (-99999997) 640 = true :=
  extend (m := 600) (i := 40) loTo600 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo680 : prefixOK loTab (-99999997) 680 = true :=
  extend (m := 640) (i := 40) loTo640 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo720 : prefixOK loTab (-99999997) 720 = true :=
  extend (m := 680) (i := 40) loTo680 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo760 : prefixOK loTab (-99999997) 760 = true :=
  extend (m := 720) (i := 40) loTo720 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo800 : prefixOK loTab (-99999997) 800 = true :=
  extend (m := 760) (i := 40) loTo760 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo840 : prefixOK loTab (-99999997) 840 = true :=
  extend (m := 800) (i := 40) loTo800 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo880 : prefixOK loTab (-99999997) 880 = true :=
  extend (m := 840) (i := 40) loTo840 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo920 : prefixOK loTab (-99999997) 920 = true :=
  extend (m := 880) (i := 40) loTo880 (by decide +kernel)

set_option maxHeartbeats 5000000 in
theorem loTo944 : prefixOK loTab (-99999997) 944 = true :=
  extend (m := 920) (i := 24) loTo920 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem loVerify :
    loTab.all (Row.good 944) = true ∧ tab Row.leading loTab = 0 ∧
    (-99999997 : ℤ) ≤ tab Row.bottom loTab ∧ prefixOK loTab (-99999997) 944 = true ∧
    tab Row.cost loTab ≤ 62652416000000 * (-99999997) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, loTo944, by decide +kernel⟩


end PsiLP

namespace PsiLP
open Real Finset

theorem all_bounds (n : ℕ) : bounds n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : n ≤ 65536
    · exact PascalPsi.base hf
    have hn : 65536 ≤ n := by omega
    obtain ⟨a,b,c,d,e⟩ := hiVerify
    have ub := compare_psi hn ih a b c d
    have l : (tab Row.cost hiTab:ℝ) ≤ 68288512000000 * 99999999 := by exact_mod_cast e
    obtain ⟨a',b',c',d',e'⟩ := loVerify
    have lb := compare_psi hn ih a' b' c' d'
    have l' : (tab Row.cost loTab:ℝ) ≤ 62652416000000 * (-99999997) := by exact_mod_cast e'
    have nz := Nat.cast_nonneg (α:=ℝ) n
    norm_num only [Int.cast_neg,Int.cast_ofNat] at ub lb
    exact ⟨by linarith only [ub,mul_le_mul_of_nonneg_right l nz],
      by linarith only [lb,mul_le_mul_of_nonneg_right l' nz]⟩

end PsiLP

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R2.H1 := by
  intro d hd
  apply PascalPsi.of_constant hd (Nat.lcmUpto_pos _)
    (by norm_num : (1042/1000:ℝ) ≤ 1042806109/1000000000)
  simpa only [PsiLP.pfun, Nat.cast_mul, Nat.cast_ofNat] using (PsiLP.all_bounds (3*d)).1
