import OMAStatements.S_oeis_a026765
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

-- Credit: @VirtualMe64
-- Start with the original odd-row walk. Summing its tails gives a
-- conserved quadratic form and eliminates the two auxiliary roots.
open OMA.S_oeis_a026765 Finset PowerSeries
noncomputable section

def P (m : ℕ) (j : ℤ) : ℕ := triangle (2*m+1) ((m:ℤ)+j)
def L (m k : ℕ) : ℕ := P m (-(k:ℤ))
def R (m k : ℕ) : ℕ := P m ((k:ℤ)+1)

lemma evenRow (m : ℕ) (k : ℤ) :
    triangle (2*m+2) k = triangle (2*m+1) (k-1) + triangle (2*m+1) k := by
  rw [triangle]
  simp

lemma PStep (m : ℕ) (j : ℤ) :
    P (m+1) j = P m (j-1) + (if j ≤ 0 then 3 else 2) * P m j +
      P m (j+1) := by
  have e : 2*(m+1)+1 = (2*m+1)+2 := by omega
  have cut : (2:ℤ) * ((m:ℤ)+1+j) ≤ ((2*m+1+1 : ℕ):ℤ) ↔ j ≤ 0 := by omega
  have odd : (2*m+1)%2=1 := by omega
  unfold P
  rw [e, triangle]
  rw [show ((m+1 : ℕ):ℤ) = (m:ℤ)+1 by omega]
  simp only [odd, true_and]
  simp only [cut]
  rw [evenRow, evenRow]
  have e₀ : (m:ℤ)+1+j-1 = m+j := by omega
  have e₁ : (m:ℤ)+1+j-1-1 = m+(j-1) := by omega
  have e₂ : (m:ℤ)+1+j = m+(j+1) := by omega
  rw [e₁, e₀, e₂]
  split <;> omega

lemma LZero (k : ℕ) : L 0 k = (if k = 0 then 1 else 0) := by
  simp [L, P, triangle, show -((k:ℕ):ℤ) ≠ 1 by omega]

lemma RZero (k : ℕ) : R 0 k = (if k = 0 then 1 else 0) := by
  simp [R, P, triangle, show (k:ℤ)+1 ≠ 0 by omega, show ((k:ℤ)+1 = 1) ↔ k=0 by omega]

lemma LInterface (m : ℕ) : L (m+1) 0 =
    L m 1 + 3*L m 0 + R m 0 := by
  simp [L, R, PStep]

lemma RInterface (m : ℕ) : R (m+1) 0 =
    L m 0 + 2*R m 0 + R m 1 := by
  simp [L, R, PStep]

lemma LInterior (m k : ℕ) : L (m+1) (k+1) =
    L m (k+2) + 3*L m (k+1) + L m k := by
  simp only [L, PStep]
  rw [show ((k+1:ℕ):ℤ) = (k:ℤ)+1 by omega, show ((k+2:ℕ):ℤ)=(k:ℤ)+2 by omega]
  have e₁ : -((k:ℤ)+1)-1 = -(k+2) := by omega
  have e₂ : -((k:ℤ)+1)+1 = -k := by omega
  rw [e₁, e₂, if_pos (by omega)]

lemma RInterior (m k : ℕ) : R (m+1) (k+1) =
    R m k + 2*R m (k+1) + R m (k+2) := by
  simp only [R, PStep]
  rw [show ((k+1:ℕ):ℤ) = (k:ℤ)+1 by omega, show ((k+2:ℕ):ℤ)=(k:ℤ)+2 by omega]
  have e₁ : (k:ℤ)+1+1-1 = k+1 := by omega
  have e₂ : (k:ℤ)+1+1+1 = k+2+1 := by omega
  rw [e₁, e₂, if_neg (by omega)]


lemma outside : ∀ (n : ℕ) (k : ℤ), (k < 0 ∨ (n:ℤ) < k) → triangle n k = 0
  | 0, k, h => by simp [triangle, show k ≠ 0 by omega]
  | 1, k, h => by simp [triangle, show ¬(k = 0 ∨ k = 1) by omega]
  | n+2, k, h => by
    rw [triangle, outside (n+1) (k-1) (by omega),
      outside (n+1) k (by omega), outside n (k-1) (by omega)]
    simp

abbrev S := PowerSeries ℚ
abbrev Row := ℕ → ℕ → ℕ
def A (f : Row) (k : ℕ) : S := mk fun n => (f n k : ℚ)
def T (f : Row) (k : ℕ) : S := mk fun n => ↑(∑ i ∈ range (n+1), f n (k+i))

-- The form is constant along the tail, and has order at least k
-- at the kth position. Hence it vanishes identically.
lemma invariant (v : ℕ → S) (c : S)
    (h : ∀ k, v (k+1) = X*(v k+c*v (k+1)+v (k+2)))
    (d : ∀ k, X^k ∣ v k) :
    v 0*v 1 = X*((v 0)^2+c*v 0*v 1+(v 1)^2) := by
  let W (a b : S) := a*b-X*(a^2+c*a*b+b^2)
  have w (k : ℕ) : W (v 0) (v 1) = W (v k) (v (k+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih]
      unfold W
      linear_combination (v k-v (k+2))*h k
  apply sub_eq_zero.mp
  change W (v 0) (v 1) = 0
  ext n
  rw [w (n+1),map_zero]
  apply X_pow_dvd_iff.mp _ n (Nat.lt_succ_self n)
  have t := dvd_trans (pow_dvd_pow (X : S) (Nat.le_succ (n+1))) (d (n+2))
  obtain ⟨u,hu⟩ := d (n+1)
  obtain ⟨r,hr⟩ := t
  unfold W
  rw [hu,hr]
  exact ⟨X^(n+1)*(u*r-X*(u^2+c*u*r+r^2)),by simp only [Nat.succ_eq_add_one];ring⟩

lemma half (f g : Row) (c : ℕ)
    (z : ∀ k, f 0 k=if k=0 then 1 else 0)
    (out : ∀ m k, m<k → f m k=0)
    (b : ∀ m, f (m+1) 0=f m 1+c*f m 0+g m 0)
    (step : ∀ m k, f (m+1) (k+1)=f m k+c*f m (k+1)+f m (k+2)) :
    let u := A f 0
    let v := A g 0
    let t := T f 0
    u ≠ 0 ∧ X*u*t = (1+X*v)*(t-u) ∧
      (1-(c+2:S)*X)*(2*t-u)^2 = (1-((c:S)-2)*X)*u^2 := by
  have splitT (k) : T f k=A f k+T f (k+1) := by
    ext n
    simp only [T,A,map_add,coeff_mk,← Nat.cast_add]
    rw [sum_range_succ',sum_range_succ (fun i => f n (k+1+i)),out n (k+1+n) (by omega)]
    simp [add_assoc,add_comm,add_left_comm]
  have recurrence (k) : T f (k+1)=X*(T f k+C (c:ℚ)*T f (k+1)+T f (k+2)) := by
    ext (_|n)
    · simp [T,z]
    simp only [T,coeff_mk,coeff_succ_X_mul,map_add,coeff_C_mul]
    rw [sum_range_succ,out _ _ (by omega),add_zero]
    simp only [← Nat.cast_mul,← Nat.cast_add,Finset.mul_sum,← sum_add_distrib]
    apply congrArg Nat.cast
    refine sum_congr rfl fun i _ => ?_
    rw [show k+1+i=k+i+1 by omega,show k+2+i=k+i+2 by omega,step]
  have support (k) : X^k ∣ T f k := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    simp only [T,coeff_mk]
    rw [sum_eq_zero (fun i _ => out n (k+i) (by omega)),Nat.cast_zero]
  have w := invariant (T f) _ recurrence support
  have h : A f 0=1+X*(A f 1+C (c:ℚ)*A f 0+A g 0) := by
    ext (_|n)
    · simp [A,z]
    simp only [A,coeff_succ_X_mul,map_add,coeff_C_mul,coeff_one,coeff_mk,b,Nat.cast_add,
      Nat.cast_mul,Nat.succ_ne_zero,if_false,zero_add]
  have r := recurrence 0
  rw [show C (c:ℚ) = (c:S) by simp] at w h r
  have q : T f 1 = T f 0 - A f 0 := by rw [splitT 0]; ring
  rw [q] at w
  have e : T f 0=1+X*(((c:S)+2)*T f 0 + A g 0 - A f 0) := by
    linear_combination h + r + (1-X*(1+c))*splitT 0 - X*splitT 1
  refine ⟨fun he => ?_,?_,?_⟩
  · simpa [A,z] using congrArg (coeff 0) he
  · linear_combination (T f 0-A f 0)*e - w
  · linear_combination 4*w

lemma prefixRange (f : ℕ → ℕ) (n : ℕ) : prefixSum f n=∑ k ∈ range n, f k := by
  induction n <;> simp_all [prefixSum,sum_range_succ]

lemma odd (m : ℕ) : (rowSum (2*m+1):ℚ)=coeff m (T L 0+T R 0) := by
  simp only [rowSum,prefixRange,T,map_add,coeff_mk,zero_add,← Nat.cast_add]
  rw [show 2*m+1+1=(m+1)+(m+1) by omega,sum_range_add,
    ← sum_range_reflect (fun i => triangle (2*m+1) i) (m+1)]
  apply congrArg Nat.cast
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> rw [mem_range] at hi <;>
    simp only [L,R,P] <;> congr 1 <;> omega

lemma twice (m : ℕ) : rowSum (2*m+2)=2*rowSum (2*m+1) := by
  simp only [rowSum,prefixRange,evenRow,sum_add_distrib]
  rw [sum_range_succ',sum_range_succ (fun i => triangle (2*m+1) i) (2*m+2),
    outside _ _ (Or.inl (by omega)),outside _ _ (Or.inr (by omega))]
  simp [two_mul]

lemma combine {K : Type*} [CommRing K] [IsDomain K] (x u v t s : K)
    (a : u ≠ 0 ∧ x*u*t=(1+x*v)*(t-u) ∧ (1-5*x)*(2*t-u)^2=(1-x)*u^2)
    (b : v ≠ 0 ∧ x*v*s=(1+x*u)*(s-v) ∧ (1-4*x)*(2*s-v)^2=v^2) :
    (1-4*x)*(1-5*x)*(1+2*x*(t+s))^2=1-x := by
  have e : u*v*(1+2*x*(t+s))=(2*t-u)*(2*s-v) := by
    linear_combination 2*s*a.2.1 + 2*t*b.2.1
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero a.1 b.1))
  calc
    _ = (1-4*x)*(1-5*x)*(u*v*(1+2*x*(t+s)))^2 := by ring
    _ = ((1-5*x)*(2*t-u)^2)*((1-4*x)*(2*s-v)^2) := by rw [e]; ring
    _ = _ := by rw [a.2.2,b.2.2]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a026765.main := by
  have a := half L R 3 LZero (by
    intro m k h; unfold L P; exact outside _ _ (Or.inl (by omega))) LInterface
    (fun m k => by rw [LInterior]; omega)
  have b := half R L 2 RZero (by
    intro m k h; unfold R P; exact outside _ _ (Or.inr (by omega)))
    (fun m => by rw [RInterface]; omega) RInterior
  let E : S := mk fun m => ↑(rowSum (2*m))
  have d : E=1+2*X*(T L 0+T R 0) := by
    rw [mul_assoc,two_mul]
    ext (_|m)
    · simp [E,show rowSum 0=1 by decide]
    simp [E,coeff_one,coeff_succ_X_mul,← odd,show 2*(m+1)=2*m+2 by omega,twice];ring
  have p : (1-4*X)*(1-5*X)*E^2=1-X := by
    rw [d]
    apply combine X (A L 0) (A R 0)
    · norm_num at a; exact a
    · norm_num at b; exact b
  let D := expand 2 (by decide) E
  have Dcoeff (i : ℕ) : coeff i D = if 2 ∣ i then (rowSum (2*(i/2)) : ℚ) else 0 := by
    simp only [D, coeff_expand, E, coeff_mk]
  have Y : 1+2*X*rowGF = (1+2*X)*D := by
    rw [show 1+2*X*rowGF = 1+(X*rowGF+X*rowGF) by ring,
      show (1+2*X)*D = D+(X*D+X*D) by ring]
    apply PowerSeries.ext
    intro n
    cases n with
    | zero =>
      have zeroX (F : PowerSeries ℚ) : coeff 0 (X*F) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      simp only [map_add, zeroX, Dcoeff]
      simp [coeff_one, show rowSum 0=1 by decide]
    | succ m =>
      simp only [map_add, coeff_succ_X_mul, rowGF, coeff_mk, Dcoeff]
      have z : coeff (m+1) (1 : PowerSeries ℚ) = 0 := by simp [coeff_one]
      rw [z, zero_add]
      by_cases even : 2 ∣ m
      · have odd : ¬ 2 ∣ m+1 := by omega
        have half : 2*(m/2) = m := by omega
        simp [even, odd, half]
      · have next : 2 ∣ m+1 := by omega
        have half : 2*((m+1)/2) = 2*(m/2)+2 := by omega
        have old : 2*(m/2)+1 = m := by omega
        simp only [if_pos next, if_neg even, add_zero, half, twice, old, Nat.cast_mul, Nat.cast_ofNat]
        ring
  have scaled : (1-4*X^2)*(1-5*X^2)*D^2 = 1-X^2 := by
    have h := congrArg (expand 2 (by decide) (R := ℚ)) p
    simpa only [map_mul,map_sub,map_one,map_pow,expand_X,map_ofNat,D] using h
  calc
    _ = (1+2*X)*((1-4*X^2)*(1-5*X^2)*D^2) := by rw [Y]; ring
    _ = _ := by rw [scaled]

