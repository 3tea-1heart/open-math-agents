import OMAReductions.R_oeis_a397705_R1
import Mathlib

-- Credit: @kumagi
/-!
A two-moment test for the composite-centre case of OEIS A397705.
Source: https://oeis.org/A397705 (John W. Nicholson).

The ordinary Lemoine assumption supplies a nonempty set of pairs.
The moment estimates below are separate open hypotheses on the
unrestricted convolution. They imply a lower bound on the proportion
of representations satisfying the order constraint.
-/

namespace OMA.R_oeis_a397705_R1_H2_R1

open OMA.S_oeis_a397705 Finset

/-- A polynomial majorant of the unordered range, with contact at
both ends. Here x = 4q-m and y = m. -/
lemma quartic (x y : ℤ) :
    21*x^4+20*y*x^3-y^4 = (x+y)*(3*x-y)*(7*x^2+2*x*y+y^2) := by
  ring

lemma minor (x y : ℤ) (lo : -y < x) (hi : 3*x < y) :
    21*x^4+20*y*x^3 < y^4 := by
  have pos : 0 < 7*x^2+2*x*y+y^2 := by
    nlinarith [sq_nonneg x, sq_pos_of_pos (show 0 < x+y by omega)]
  rw [← sub_neg, quartic]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by omega) (by omega)) pos

lemma major (x y : ℤ) (lo : -y < x) (hi : x < y) :
    21*x^4+20*y*x^3 < y^4 + (if y ≤ 3*x then (1:ℤ) else 0)*(40*y^4) := by
  split
  · next h =>
      have xp : 0 ≤ x := by omega
      have yp : 0 < y := by omega
      have a : x^4 < y^4 := by gcongr
      have b : y*x^3 ≤ y*y^3 := by gcongr
      nlinarith
  · next h => simpa using minor x y lo (by omega)

/-- A distribution-free bound. The finite sample may have repeated
values. No primality conditions enter here. -/
theorem proportion (s : Finset ℕ) (x : ℕ → ℤ) (y : ℤ) (hy : 0 < y)
    (hs : s.Nonempty) (box : ∀ i ∈ s, -y < x i ∧ x i < y)
    (spread : 4*(s.card : ℤ)*y^4 ≤ 21*∑ i ∈ s, (x i)^4)
    (skew : -((s.card : ℤ)*y^3) ≤ 20*∑ i ∈ s, (x i)^3) :
    s.card < 20*(s.filter (fun i => y ≤ 3*x i)).card := by
  have h := Finset.sum_lt_sum_of_nonempty
    (f := fun i => 21*(x i)^4 + 20*y*(x i)^3)
    (g := fun i => y^4 + (if y ≤ 3*x i then (1:ℤ) else 0)*(40*y^4))
    hs (fun i hi => major _ _ (box i hi).1 (box i hi).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← sum_mul, sum_boole] at h
  have bound : (s.card : ℤ)*y^4 <
      (20*((s.filter (fun i => y ≤ 3*x i)).card : ℤ))*y^4 := by
    linarith only [spread,h,mul_le_mul_of_nonneg_left skew hy.le]
  exact_mod_cast (lt_of_mul_lt_mul_right bound (by positivity : 0 ≤ y^4))

/-- Sharpness among lower bounds for the upper tail obtained from
a constant and the third and fourth moments alone. The extremal
weights at -1, 1/3 and 1 in the closed relaxation are 73, 459, 28
out of 560. This does not assert sharpness for primes. -/
theorem optimal (A B C : ℝ)
    (low : ∀ x : ℝ, -1 < x → x < 1/3 → A*x^4+B*x^3+C ≤ 0)
    (high : ∀ x : ℝ, 1/3 < x → x < 1 → A*x^4+B*x^3+C ≤ 1) :
    A*(4/21) - B/20 + C ≤ 1/20 := by
  have extend (a b c : ℝ) (h : a < b)
      (bound : ∀ x : ℝ, a < x → x < b → A*x^4+B*x^3+C ≤ c) :
      Set.Icc a b ⊆ {x : ℝ | A*x^4+B*x^3+C ≤ c} := by
    rw [← closure_Ioo h.ne]
    exact closure_minimal (fun x hx => bound x hx.1 hx.2)
      (isClosed_le (by fun_prop) continuous_const)
  have h := extend _ _ _ (by norm_num : (-1:ℝ) < 1/3) low
  have g := extend _ _ _ (by norm_num : (1:ℝ)/3 < 1) high
  have h₁ := h (Set.left_mem_Icc.mpr (by norm_num))
  have h₂ := h (Set.right_mem_Icc.mpr (by norm_num))
  have h₃ := g (Set.right_mem_Icc.mpr (by norm_num))
  simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

/-- For any prescribed prime p ≥ 5 there are arbitrarily large odd
multiples of three with composite centre whose least undoubled prime
is exactly p, even if one drops the order restriction in the minimum.
We force all smaller odd primes into m and use Dirichlet's theorem
to keep the complementary q prime. -/
theorem prescribed (p : ℕ) (hp : p.Prime) (big : 5 ≤ p) (B : ℕ) :
    ∃ m q : ℕ, B < m ∧ 167 < m ∧ m % 6 = 3 ∧ ¬ (m/3).Prime ∧
      q.Prime ∧ p ≤ q ∧ p+2*q = m ∧
      ∀ r s : ℕ, r.Prime → s.Prime → r+2*s = m → p ≤ r := by
  let S := (Ico 3 p).filter (fun r => r%2 = 1)
  let M := 3 * ∏ r ∈ S, r
  have three : 3 ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,rfl⟩
  have odd : Odd M := by
    apply Nat.coprime_two_left.mp
    apply Nat.Coprime.mul_right (by decide : Nat.Coprime 2 3)
    exact Nat.coprime_prod_right_iff.mpr fun i hi =>
      Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (mem_filter.mp hi).2)
  have cop : p.Coprime M := by
    apply Nat.Coprime.mul_right
    · exact hp.coprime_iff_not_dvd.mpr fun d => by
        have := Nat.le_of_dvd (by decide : 0 < 3) d
        omega
    · apply Nat.coprime_prod_right_iff.mpr
      intro i hi
      obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp hi).1
      exact hp.coprime_iff_not_dvd.mpr fun d =>
        (not_le.mpr u) (Nat.le_of_dvd (by omega) d)
  obtain ⟨t,ht⟩ := odd
  have tc : t.Coprime M := by
    rw [show M = t+(t+1) by omega, Nat.coprime_self_add_right, Nat.coprime_self_add_right]
    simp
  obtain ⟨q,hq,prime,con⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (B+p+167) (by omega : M ≠ 0) (cop.mul_left tc)
  have dm : M ∣ p+2*q := by
    apply (((con.mul_left 2).add_left p).dvd_iff (dvd_refl M)).mpr
    exact ⟨p, by rw [ht]; ring⟩
  have nine : 9 ∣ p+2*q :=
    dvd_trans (Nat.mul_dvd_mul_left 3 (dvd_prod_of_mem (fun i => i) three)) dm
  have op := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  refine ⟨p+2*q,q,by omega,by omega,by omega,?_,prime,by omega,rfl,?_⟩
  · intro h
    rcases (Nat.dvd_prime h).mp (by omega : 3 ∣ (p+2*q)/3) with h|h <;> omega
  · intro r s hr hs e
    by_contra! lt
    have two := hr.two_le
    have mem : r ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,lt⟩,by omega⟩
    have dr : r ∣ M :=
      dvd_trans (dvd_prod_of_mem (fun i => i) mem) (dvd_mul_left _ _)
    have ds : r ∣ 2*s := (Nat.dvd_add_iff_right (dvd_refl r)).mpr (e.symm ▸ dr.trans dm)
    rcases hr.dvd_mul.mp ds with d|d
    · have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
    · have := (Nat.prime_dvd_prime_iff_eq hr hs).mp d; omega

/- Each small row only needs a trial p up to 111. Testing q against
70! suffices because its square root is below 71. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem rows : ∀ j : ℕ, j < 41 →
    (List.range 40).all (fun i =>
      let m := 171 + 6*(40*j+i)
      (List.range 55).any (fun t =>
        let p := 2*t+3
        let q := (m-p)/2
        decide (p.Prime ∧ Nat.gcd q (Nat.factorial 70) = 1 ∧ p ≤ q ∧ p+2*q = m))) = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | j+41, h => by omega

theorem initial (m : ℕ) (lo : 167 < m) (hi : m < 10011) (res : m%6 = 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p+2*q = m := by
  let k := (m-171)/6
  have hk : k < 1640 := by dsimp [k]; omega
  have r := rows (k/40) (by omega)
  rw [List.all_eq_true] at r
  have h := r (k%40) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [show 171+6*(40*(k/40)+k%40) = m by dsimp [k]; omega] at h
  obtain ⟨t,_,pair⟩ := List.any_eq_true.mp h
  let p := 2*t+3
  let q := (m-p)/2
  have cert : p.Prime ∧ Nat.gcd q (Nat.factorial 70) = 1 ∧ p ≤ q ∧ p+2*q = m :=
    of_decide_eq_true pair
  obtain ⟨hp,g,b,e⟩ := cert
  refine ⟨p,q,hp,Nat.prime_def_le_sqrt.mpr ⟨hp.two_le.trans b,?_⟩,b,e⟩
  intro d hd hq dv
  have h : q.sqrt < 71 := Nat.sqrt_lt.mpr (by omega)
  have h1 := Nat.dvd_gcd dv (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 70))
  rw [g] at h1
  have := Nat.eq_one_of_dvd_one h1
  omega

/-- Lemoine is used only to make the unrestricted sample nonempty. -/
theorem count (h : Lemoine) (m : ℕ) (big : 5 < m) (odd : m%2 = 1) :
    let S := (Icc 2 m).filter (fun q => q.Prime ∧ (m-2*q).Prime)
    let z := fun q : ℕ => 4*(q : ℤ) - m
    4*(S.card : ℤ)*(m:ℤ)^4 ≤ 21*∑ q ∈ S, (z q)^4 →
    -((S.card : ℤ)*(m:ℤ)^3) ≤ 20*∑ q ∈ S, (z q)^3 →
    S.card < 20*(S.filter (fun q => m-2*q ≤ q)).card := by
  intro S z spread skew
  obtain ⟨q,hq,hpair⟩ := h m big odd
  have ne : S.Nonempty := ⟨q,mem_filter.mpr ⟨hq,hpair⟩⟩
  have box (i : ℕ) (hi : i ∈ S) : -(m : ℤ) < z i ∧ z i < m := by
    obtain ⟨_,prime,other⟩ := mem_filter.mp hi
    have := prime.pos
    have := other.pos
    dsimp [z]
    omega
  have eq : S.filter (fun i => (m:ℤ) ≤ 3*z i) = S.filter (fun i => m-2*i ≤ i) := by
    ext i
    simp only [mem_filter,z]
    apply and_congr_right
    intro _
    rw [Nat.sub_le_iff_le_add]
    omega
  rw [← eq]
  exact proportion S z m (by omega) ne box spread skew

/-- Fourth moment of the signed imbalance on all representations. -/
def H1 : Prop :=
  ∀ m : ℕ, 10011 ≤ m → m%6 = 3 → ¬ (m/3).Prime →
    let S := (Icc 2 m).filter (fun q => q.Prime ∧ (m-2*q).Prime)
    4*(S.card : ℤ)*(m:ℤ)^4 ≤ 21*∑ q ∈ S, (4*(q:ℤ)-m)^4

/-- One-sided third moment on the same unrestricted convolution. -/
def H2 : Prop :=
  ∀ m : ℕ, 10011 ≤ m → m%6 = 3 → ¬ (m/3).Prime →
    let S := (Icc 2 m).filter (fun q => q.Prime ∧ (m-2*q).Prime)
    (-((S.card : ℤ)*(m:ℤ)^3)) ≤ 20*∑ q ∈ S, (4*(q:ℤ)-m)^3

theorem main : H1 → H2 → OMA.R_oeis_a397705_R1.H2 := by
  intro spread skew h m lo res composite
  by_cases hi : m < 10011
  · exact initial m lo hi res
  have size := count h m (by omega) (by omega)
    (spread m (by omega) res composite) (skew m (by omega) res composite)
  let S := (Icc 2 m).filter (fun q => q.Prime ∧ (m-2*q).Prime)
  have pos : 0 < (S.filter (fun q => m-2*q ≤ q)).card := by
    change S.card < 20*(S.filter (fun q => m-2*q ≤ q)).card at size
    omega
  obtain ⟨q,hq,le⟩ := filter_nonempty_iff.mp (card_pos.mp pos)
  obtain ⟨_,prime,other⟩ := mem_filter.mp hq
  have := other.pos
  exact ⟨m-2*q,q,other,prime,le,by omega⟩

end OMA.R_oeis_a397705_R1_H2_R1
