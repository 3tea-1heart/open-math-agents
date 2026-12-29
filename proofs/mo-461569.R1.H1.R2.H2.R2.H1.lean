import OMAReductions.R_mo_461569_R1_H1_R2_H2_R2
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Ring.Nat

/-
# A pair of consecutive integer lower bounds

Credit: @retiredrats
Source: https://mathoverflow.net/questions/461569
The recurrence b' = b + x²c, c' = b and its residue invariant
w = kb - x²c are due to @PythonProgrammer77, PR #403629.
Source: https://github.com/lefttosolve2/open-math-agents/pull/403629

For x = 10^r put n = floor(a/(2r)). The positive residues at
n-1 and n have product at least x^(2n) 10^a. Since k² < 10^a,
this forces b_(n-1) b_n > x^(2n). A tighter weight x-49/100
gives b_i ≤ 3^r x^i throughout i ≤ 2rx, contradicting the product
bound when n ≤ 2rx. All size estimates use integer arithmetic.
-/
namespace AdjacentGaps

theorem bern (Y n : ℕ) :
    (Y+51)^n * Y ≤ Y^(n+1) + 51*n*(Y+51)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((Y+51)^n * Y)*Y + 51*((Y+51)^n*Y) := by ring
      _ ≤ (Y^(n+1) + 51*n*(Y+51)^n)*Y + 51*((Y+51)^n*Y) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = Y^(n+1+1) + 51*(n+1)*((Y+51)^n*Y) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by
        rw [pow_succ (Y+51) n]
        exact Nat.mul_le_mul_left _ (by omega))) _

theorem block (x : ℕ) (pos : 0 < x) (div : 5 ∣ x) :
    (100*x+51)^(2*x) ≤ 3*(100*x)^(2*x) := by
  obtain ⟨m, rfl⟩ := div
  let Y := 100*(5*m)
  have aux : 449*(Y+51)^m ≤ 500*Y^m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    have c := bern Y m
    rw [pow_succ Y] at c
    have id : Y = 500*m := by unfold Y; ring
    rw [show (Y+51)^m*Y = 500*((Y+51)^m*m) by
        rw [id]; ring,
      show Y^m*Y = 500*(Y^m*m) by rw [id]; ring] at c
    nlinarith only [c]
  rw [show 2*(5*m) = m*10 by ring, pow_mul, pow_mul]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 449^10 by positivity)
  calc
    _ = (449*(Y+51)^m)^10 := (mul_pow _ _ _).symm
    _ ≤ (500*Y^m)^10 := Nat.pow_le_pow_left aux _
    _ = 500^10*(Y^m)^10 := mul_pow _ _ _
    _ ≤ (449^10*3)*(Y^m)^10 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold Y; ring

theorem inflate (r x n : ℕ) (pos : 0 < x) (div : 5 ∣ x) (size : n ≤ 2*x*r) :
    (100*x+51)^n ≤ 100^n*(x^n*3^r) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le size
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (100*x)^t by positivity)
  calc
    _ ≤ (100*x+51)^n*(100*x+51)^t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((100*x+51)^(2*x))^r := by rw [← pow_add, ← ht, pow_mul]
    _ ≤ (3*(100*x)^(2*x))^r := Nat.pow_le_pow_left (block x pos div) _
    _ = _ := by rw [mul_pow, ← pow_mul, ht, pow_add, mul_pow];ring

/-- The weight x-49/100 makes the growth factor at most x+51/100. -/
theorem transition (x b c : ℕ) (hx : 100 ≤ x) :
    100*(100*(b+x^2*c)+(100*x-49)*b) ≤
      (100*x+51)*(100*b+(100*x-49)*c) := by
  have t : (100*x-49)+49 = 100*x := by omega
  have w : 10000*x^2 ≤ (100*x+51)*(100*x-49) := by
    nlinarith [congrArg (fun z => (100*x+51)*z) t]
  have e : 100+(100*x-49) = 100*x+51 := by omega
  calc
    _ = (100+(100*x-49))*(100*b) + (10000*x^2)*c := by ring
    _ ≤ (100*x+51)*(100*b) + ((100*x+51)*(100*x-49))*c := by
      rw [e]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ w) _
    _ = _ := by ring

/-- The recurrence in #403629 with a sharper weighted size estimate. -/
theorem residue (k r a : ℕ) (big : 10^(2*r) < k) (hr : 1 < r)
    (dv : 10^(2*r) ∣ k) (eq : k*(k+1) = 10^a + 10^(2*r)) (n : ℕ) :
    ∃ b c w : ℕ, 0 < b ∧ 0 < w ∧ k*b = 10^(2*r)*c+w ∧
      (100*b+(100*10^r-49)*c)*100^n ≤ 100*(100*10^r+51)^n ∧
      ∀ t : ℕ, t ≤ a → t ≤ 2*r*(n+1) → 10^t ∣ w := by
  induction n with
  | zero =>
    refine ⟨1,0,k,by decide,by omega,by simp,by simp,?_⟩
    exact fun t _ h => (pow_dvd_pow _ (by simpa using h : t ≤ 2*r)).trans dv
  | succ n ih =>
    obtain ⟨b,c,w,hb,hw,e,size,div⟩ := ih
    let b' := b+10^(2*r)*c
    have less : 10^(2*r)*b < k*b' :=
      (Nat.mul_lt_mul_of_pos_right big hb).trans_le (Nat.mul_le_mul_left k (by unfold b';omega))
    let z := k*b'-10^(2*r)*b
    have ez : k*b' = 10^(2*r)*b+z := by unfold z;omega
    have rel : z+k*w = 10^a*b := by
      have total : b'+w = (k+1)*b := by unfold b'; rw [add_mul,one_mul,e];omega
      have tmp : k*b'+k*w = (10^a+10^(2*r))*b := by
        rw [← mul_add,total,← mul_assoc,eq]
      rw [add_mul,ez] at tmp
      omega
    refine ⟨b',b,z,by unfold b';omega,by unfold z;omega,ez,?_,?_⟩
    · have hx : 100 ≤ 10^r := Nat.pow_le_pow_right (n:=10) (by decide) (show 2 ≤ r by omega)
      have tb := transition (10^r) b c hx
      rw [← pow_mul, Nat.mul_comm r 2] at tb
      let u := 100*b'+(100*10^r-49)*b
      let v := 100*b+(100*10^r-49)*c
      let s := 100*10^r+51
      calc
        _ = (100*u)*100^n := by unfold u;ring
        _ ≤ (s*v)*100^n := Nat.mul_le_mul_right _ tb
        _ = s*(v*100^n) := by ring
        _ ≤ s*(100*s^n) := Nat.mul_le_mul_left _ size
        _ = _ := by unfold s;ring
    · intro t ta tt
      have d := div (t-2*r) (by omega) (by rw [mul_add (2*r) (n+1) 1,mul_one] at tt;omega)
      have dk : 10^t ∣ k*w :=
        (show 10^t ∣ 10^(2*r)*10^(t-2*r) by rw [← pow_add];exact pow_dvd_pow _ (by omega)).trans
          (Nat.mul_dvd_mul dv d)
      exact (Nat.dvd_add_left dk).mp (by rw [rel]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ ta) _)

theorem bound (k r a n t : ℕ) (big : 10^(2*r) < k) (hr : 1 < r)
    (dv : 10^(2*r) ∣ k) (eq : k*(k+1) = 10^a + 10^(2*r))
    (hn : n ≤ 2*10^r*r) (ta : t ≤ a) (tn : t ≤ 2*r*(n+1)) :
    10^t ≤ k*((10^r)^n*3^r) := by
  obtain ⟨b,c,w,_,hw,e,size,div⟩ := residue k r a big hr dv eq n
  have inf := inflate r (10^r) n (by positivity) (dvd_pow (by decide : 5 ∣ 10) (by omega)) hn
  have up : b ≤ (10^r)^n*3^r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100^n by positivity)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100 by decide)
    calc
      _ = (100*b)*100^n := by ring
      _ ≤ (100*b+(100*10^r-49)*c)*100^n := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := size.trans (Nat.mul_le_mul_left _ inf)
  exact (Nat.le_of_dvd hw (div t ta tn)).trans
    ((show w ≤ k*b by omega).trans (Nat.mul_le_mul_left _ up))

theorem adjacent (k r a : ℕ) (hr : 1 < r) (ha : 4*r < a)
    (dv : 10^(2*r) ∣ k) (eq : k*(k+1) = 10^a + 10^(2*r)) :
    4*r^2*10^r+2*r ≤ a := by
  have big : 10^(2*r) < k := by
    by_contra! le
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 10) (show 2*r*2 < a by omega)
    rw [pow_mul] at lt
    nlinarith only [eq,lt,Nat.mul_le_mul le (Nat.succ_le_succ le)]
  have kk : k*k < 10^a := by rw [mul_add,mul_one] at eq;omega
  let n := a/(2*r)
  have pos : 0 < 2*r := by omega
  have np : 0 < n := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have lo : 2*r*n ≤ a := Nat.mul_div_le _ _
  have hi : a ≤ 2*r*(n+1) := by
    have v : 2*r*n+a%(2*r)=a := Nat.div_add_mod _ _
    have rem := Nat.mod_lt a pos
    rw [mul_add,mul_one]
    omega
  suffices many : 2*10^r*r < n by
    calc
      _ = 2*r*(2*10^r*r+1) := by ring
      _ ≤ 2*r*n := Nat.mul_le_mul_left _ many
      _ ≤ _ := lo
  by_contra! hn
  have next := bound k r a n a big hr dv eq hn le_rfl hi
  have prev := bound k r a (n-1) (2*r*n) big hr dv eq (by omega) lo
    (by rw [Nat.sub_add_cancel np])
  have powers : ((10^r)^(n-1)*3^r)*((10^r)^n*3^r) ≤ 10^(2*r*n) := by
    calc
      _ = ((10^r)^(n-1)*9^r)*(10^r)^n := by
        rw [show (9:ℕ)=3*3 by decide,mul_pow]
        ring
      _ ≤ ((10^r)^(n-1)*10^r)*(10^r)^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r))
      _ = (10^r)^n*(10^r)^n := by rw [← pow_succ, Nat.sub_add_cancel np]
      _ = _ := by rw [← sq, ← pow_mul, ← pow_mul];ring_nf
  have bad : 10^(2*r*n)*10^a < 10^(2*r*n)*10^a := calc
    _ ≤ _ := Nat.mul_le_mul prev next
    _ = (k*k)*(((10^r)^(n-1)*3^r)*((10^r)^n*3^r)) := by ring
    _ ≤ (k*k)*10^(2*r*n) := Nat.mul_le_mul_left _ powers
    _ < 10^a*10^(2*r*n) := Nat.mul_lt_mul_of_pos_right kk (by positivity)
    _ = _ := Nat.mul_comm _ _
  exact (lt_irrefl _ bad)

end AdjacentGaps

theorem OMA.solution : OMA.R_mo_461569_R1_H1_R2_H2_R2.H1 := AdjacentGaps.adjacent
