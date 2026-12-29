import OMAReductions.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H3_R1
import Mathlib

/-!
# A shifted power on its own twist

For A odd and greater than two, solve (A-2)w²+2=A^(2m+1), m>0.
The Pell orbit must have a term A^m. A prime divisor p≥5 of A
would force a term divisible by p² and congruent to ±p modulo p².
When only 3 divides A, examine the first nine terms at A=3.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386024
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378933
namespace OMA.SeedPell

section Pell

/-- Odd powers of (√(t+2)+√t)/√2, written with integral coefficients. -/
def orbit (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | j+1 => let z := orbit t j
           ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)

def U (t j : ℕ) : ℕ := (orbit t j).1
def V (t j : ℕ) : ℕ := (orbit t j).2

lemma U0 (t : ℕ) : U t 0=1 := rfl
lemma V0 (t : ℕ) : V t 0=1 := rfl
lemma U_step (t j : ℕ) : U t (j+1)=(t+1)*U t j+t*V t j := by
  simp only [U,V,orbit]
lemma V_step (t j : ℕ) : V t (j+1)=(t+2)*U t j+(t+1)*V t j := by
  simp only [U,V,orbit]

lemma norm_orbit (t j : ℕ) : (t+2)*U t j^2=t*V t j^2+2 := by
  induction j with
  | zero => rw [U0,V0];ring
  | succ j ih =>
    rw [U_step,V_step]
    zify at ih ⊢
    linear_combination ih

lemma U_recur (t j : ℕ) : U t (j+2)+U t j=2*(t+1)*U t (j+1) := by
  rw [U_step t (j+1),V_step t j,U_step t j];ring

lemma U_growth {t : ℕ} (ht : 1 ≤ t) (j : ℕ) :
    2*j+1 ≤ U t j ∧ 1 ≤ V t j := by
  induction j with
  | zero => rw [U0,V0];decide
  | succ j ih =>
    rw [U_step,V_step]
    have hx := Nat.mul_le_mul ht ih.1
    have hy := Nat.mul_le_mul ht ih.2
    constructor <;> nlinarith

lemma U_strict {t j : ℕ} (ht : 2 ≤ t) (hj : 1 ≤ j) : 2*j+1 < U t j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨h,g⟩ := U_growth (by omega : 1 ≤ t) k
  rw [U_step]
  have hp := Nat.mul_le_mul ht h
  have hq := Nat.mul_le_mul ht g
  nlinarith

/-- A shift by the odd index gives minus the old value modulo its coefficient. -/
lemma U_add (t j r : ℕ) :
    U t (r+2*j+1)+U t r=(t+2)*U t j^2*U t r+t*U t j*V t j*V t r := by
  induction j generalizing r with
  | zero =>
    rw [U0,V0, mul_zero,add_zero,U_step]
    ring
  | succ j ih =>
    have h := ih (r+2)
    rw [show r+2*(j+1)+1=r+2+2*j+1 by omega,U_step t j,V_step t j]
    rw [U_step t (r+1),V_step t (r+1),U_step t r,V_step t r] at h
    have hn := norm_orbit t j
    zify at hn h ⊢
    linear_combination h+(((t:ℤ)+2)*t*(U t r:ℤ)+t*((t:ℤ)+1)*(V t r:ℤ))*hn

lemma U_factor {j m : ℕ} (t : ℕ) (h : 2*j+1 ∣ 2*m+1) : U t j ∣ U t m := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨l,hl⟩ := Odd.of_dvd_nat (odd_two_mul_add_one m)
    (show w ∣ 2*m+1 from ⟨2*j+1,by rw [hw,mul_comm]⟩)
  have he : m=j+(2*j+1)*l := by rw [hl] at hw;nlinarith
  rw [he]
  clear hw hl he
  induction l with
  | zero => simp
  | succ l ih =>
    let r := j+(2*j+1)*l
    have h₁ : U t j ∣ U t (r+2*j+1)+U t r := by
      rw [U_add]
      exact ⟨(t+2)*U t j*U t r+t*V t j*V t r,by ring⟩
    have h₂ : U t j ∣ U t (r+2*j+1) := by
      change U t j ∣ U t r at ih
      simpa using Nat.dvd_sub h₁ ih
    rw [show j+(2*j+1)*(l+1)=r+2*j+1 by unfold r;ring]
    exact h₂

lemma index_mod (t j : ℕ) :
    ((t:ℤ)+2) ∣ (U t j:ℤ)-(-1:ℤ)^j*(2*j+1) := by
  induction j using Nat.twoStepInduction with
  | zero => rw [U0];norm_num
  | one =>
    rw [U_step,U0,V0]
    refine ⟨2,?_⟩
    push_cast
    ring
  | more j ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    have h := U_recur t j
    zify at h
    refine ⟨2*((t:ℤ)+1)*b-a-2*(-1:ℤ)^j*(2*j+3),?_⟩
    push_cast at hb ⊢
    rw [pow_succ (-1:ℤ)] at hb
    rw [pow_add (-1:ℤ) j 2]
    linear_combination h+2*((t:ℤ)+1)*hb-ha

/-- A second-order expansion retaining a factor three, so no division in residues. -/
lemma index_square (t j : ℕ) :
    ((t:ℤ)+2)^2 ∣ 3*(U t j:ℤ)-(-1:ℤ)^j*(2*j+1)*(3-j*(j+1)*((t:ℤ)+2)) := by
  induction j using Nat.twoStepInduction with
  | zero => rw [U0];norm_num
  | one =>
    rw [U_step,U0,V0]
    refine ⟨0,?_⟩
    push_cast
    ring
  | more j ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    have h := U_recur t j
    zify at h
    refine ⟨2*((t:ℤ)+1)*b-a+2*(-1:ℤ)^j*(2*j+3)*(j+1)*(j+2),?_⟩
    push_cast at hb ⊢
    rw [pow_succ (-1:ℤ)] at hb
    rw [pow_add (-1:ℤ) j 2]
    linear_combination 3*h+2*((t:ℤ)+1)*hb-ha



lemma seed_prime {p t j : ℕ} (h : p ∣ t+2) :
    p ∣ U t j ↔ p ∣ 2*j+1 := by
  have hh : (p:ℤ) ∣ (U t j:ℤ)-(-1:ℤ)^j*(2*j+1) :=
    dvd_trans (by exact_mod_cast h : (p:ℤ) ∣ (t:ℤ)+2) (index_mod t j)
  have he := (Int.modEq_iff_dvd.mpr hh).dvd_iff.symm
  have hr : (p:ℤ) ∣ (U t j:ℤ) ↔ (p:ℤ) ∣ 2*(j:ℤ)+1 := by
    rcases Nat.even_or_odd j with h|h <;> simpa only [h.neg_one_pow,one_mul,neg_one_mul,dvd_neg] using he
  exact_mod_cast hr

lemma low_multiplicity {p t j : ℕ} (hp : p.Prime) (hl : 5 ≤ p)
    (h : p ∣ t+2) (he : 2*j+1=p) : ¬ p^2 ∣ U t j := by
  intro h₂
  have hpz : (p:ℤ) ∣ (t:ℤ)+2 := by exact_mod_cast h
  have hez : 2*(j:ℤ)+1=p := by exact_mod_cast he
  have hq : (p:ℤ)^2 ∣ 3*(U t j:ℤ)-(-1:ℤ)^j*(p:ℤ)*(3-j*(j+1)*((t:ℤ)+2)) := by
    have htmp := (pow_dvd_pow_of_dvd hpz 2).trans (index_square t j)
    rw [hez] at htmp
    exact htmp
  have hr : (p:ℤ)^2 ∣ 3*(U t j:ℤ) :=
    dvd_mul_of_dvd_right (by exact_mod_cast h₂ : (p:ℤ)^2 ∣ (U t j:ℤ)) _
  have hs := dvd_sub hr hq
  rw [sub_sub_cancel] at hs
  have hn : (p:ℤ)^2 ∣ (p:ℤ)*(3-j*(j+1)*((t:ℤ)+2)) := by
    rcases Nat.even_or_odd j with ho|ho <;>
      simpa only [ho.neg_one_pow,one_mul,neg_one_mul,neg_mul,dvd_neg] using hs
  rw [sq] at hn
  have hm := (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)).mp hn
  have hf : (p:ℤ) ∣ 3 := by
    simpa using dvd_add hm (dvd_mul_of_dvd_right hpz ((j:ℤ)*(j+1)))
  have := Nat.le_of_dvd (by decide : 0 < 3) (by exact_mod_cast hf : p ∣ 3)
  omega

lemma double_divisor {p z : ℕ} (hp : p.Prime) (hz : p < z)
    (h : ∀ r : ℕ, r.Prime → r ∣ z → r=p) : p^2 ∣ z := by
  have hl : 1 < z := lt_trans hp.one_lt hz
  obtain ⟨r,hr,hrz⟩ := Nat.exists_prime_and_dvd hl.ne'
  have he := h r hr hrz
  subst r
  obtain ⟨v,hv⟩ := hrz
  have hv' : 1 < v := by
    by_contra! hn
    interval_cases v <;> simp_all
  obtain ⟨s,hs,hsv⟩ := Nat.exists_prime_and_dvd hv'.ne'
  have hsz := h s hs (hsv.trans (show v ∣ z from ⟨p,by rw [hv,mul_comm]⟩))
  rw [hsz] at hsv
  rw [hv,sq]
  exact Nat.mul_dvd_mul_left p hsv

lemma no_big_divisor {t j r : ℕ} (h : U t j=(t+2)^r) (hr : 0 < r)
    {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (hs : p ∣ t+2) : False := by
  have hU : p ∣ U t j := by rw [h];exact hs.trans (dvd_pow_self _ hr.ne')
  have hj := (seed_prime hs).mp hU
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  have hdiv : U t m ∣ U t j := U_factor t (by rw [← hm];exact hj)
  have ht := Nat.le_of_dvd (by omega : 0 < t+2) hs
  have hlt : p < U t m := by
    rw [hm]
    exact U_strict (by omega) (by omega)
  apply low_multiplicity hp hl hs hm.symm
  apply double_divisor hp hlt
  intro q hq hqm
  have hqq := hqm.trans hdiv
  rw [h] at hqq
  have hqt := hq.dvd_of_dvd_pow hqq
  have hqp := (seed_prime hqt).mp hqm
  rw [← hm] at hqp
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp


lemma nine_forces_four (j : ℕ) (h : 9 ∣ U 1 j) : 17 ∣ U 1 j := by
  by_cases hl : j < 9
  · interval_cases j <;> revert h <;> decide
  let k := j-9
  have he : j=k+2*4+1 := by unfold k;omega
  have hs : 153 ∣ U 1 j+U 1 k := by
    rw [he,U_add 1 4 k,show U 1 4=153 by decide]
    exact ⟨(1+2)*153*U 1 k+1*V 1 4*V 1 k,by ring⟩
  have hk : 9 ∣ U 1 k := by
    have hr := Nat.dvd_sub ((show 9 ∣ 153 by decide).trans hs) h
    simpa using hr
  have hr := nine_forces_four k hk
  simpa using Nat.dvd_sub ((show 17 ∣ 153 by decide).trans hs) hr
termination_by j
decreasing_by omega

/-- The only orbit coefficient above one supported on the seed, with
an odd seed, is the first jump from seed three. -/
theorem orbit_power {t j r : ℕ} (ht : 1 ≤ t) (ho : Odd (t+2))
    (hr : 0 < r) (h : U t j=(t+2)^r) : t=1 ∧ r=1 := by
  have hpr (p : ℕ) (hp : p.Prime) (hd : p ∣ t+2) : p=3 := by
    have hl : p < 5 := by by_contra! hn;exact no_big_divisor h hr hp hn hd
    have h2 := hp.two_le
    have hodd := Nat.odd_iff.mp (Odd.of_dvd_nat ho hd)
    omega
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (by omega : t+2 ≠ 1)
  have he := hpr p hp hp'
  subst p
  have hx : 3 ∣ U t j := by rw [h];exact hp'.trans (dvd_pow_self _ hr.ne')
  have hj := (seed_prime hp').mp hx
  have h₁ : U t 1 ∣ U t j := U_factor t hj
  have h₂ : U t 1=2*t+1 := by rw [U_step t 0,U0,V0];ring
  have ht' : t=1 := by
    by_contra hne
    have h9 := double_divisor Nat.prime_three (by omega : 3 < t+2) hpr
    have h9' := double_divisor Nat.prime_three (by omega : 3 < U t 1) (by
      intro q hq hd
      apply hpr q hq
      have hv := hd.trans h₁
      rw [h] at hv
      exact hq.dvd_of_dvd_pow hv)
    norm_num at h9 h9'
    omega
  subst t
  refine ⟨rfl,?_⟩
  by_contra hne
  have h9 : 9 ∣ U 1 j := by rw [h];exact pow_dvd_pow 3 (by omega : 2 ≤ r)
  have h17 := nine_forces_four j h9
  rw [h] at h17
  exact (by decide : ¬17 ∣ 1+2) ((by decide : Nat.Prime 17).dvd_of_dvd_pow h17)



lemma reduce_pair {t u v : ℤ} (ht : 0 < t) (hu : 1 < u) (hv : 0 < v)
    (h : (t+2)*u^2-t*v^2=2) :
    0 < (t+1)*u-t*v ∧ (t+1)*u-t*v < u ∧ 0 < (t+1)*v-(t+2)*u := by
  have he : t*(v^2-u^2)=2*(u^2-1) := by linear_combination -h
  have hg : u < v := by
    by_contra! h₁
    have h₂ : v^2-u^2 ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ hv.le h₁ 2)
    nlinarith only [he,hu,mul_nonpos_of_nonneg_of_nonpos ht.le h₂]
  have hl : t < u := by
    by_contra! h₁
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by omega : 0 ≤ u+1) (by omega : u+1 ≤ v) 2) ht.le
    nlinarith only [he,h₂,ht,mul_le_mul_of_nonneg_right h₁ (by omega : 0 ≤ u)]
  have h₁ : ((t+1)*u-t*v)*((t+1)*u+t*v)=u^2+2*t := by
    linear_combination t*h
  have h₂ : ((t+1)*v-(t+2)*u)*((t+1)*v+(t+2)*u)=v^2-2*(t+2) := by
    linear_combination -(t+2)*h
  refine ⟨pos_of_mul_pos_left (h₁.symm ▸ (by positivity : 0 < u^2+2*t)) (by positivity),?_,?_⟩
  · nlinarith only [mul_lt_mul_of_pos_left hg ht]
  apply pos_of_mul_pos_left _ (by positivity : 0 ≤ (t+1)*v+(t+2)*u)
  rw [h₂]
  nlinarith only [ht,pow_le_pow_left₀ (by omega : 0 ≤ t+2) (by omega : t+2 ≤ v) 2]

lemma all_pairs {t : ℕ} {u v : ℤ} (ht : 1 ≤ t) (hu : 0 < u) (hv : 0 < v)
    (h : ((t:ℤ)+2)*u^2-t*v^2=2) :
    ∃ m : ℕ, (U t m:ℤ)=u ∧ (V t m:ℤ)=v := by
  by_cases hh : u=1
  · have he : (t:ℤ)*(v^2-1)=0 := by rw [hh] at h;linear_combination -h
    have hv' : v=1 := by
      have := (mul_eq_zero.mp he).resolve_left (by omega)
      nlinarith
    exact ⟨0,by rw [U0,hh];norm_num,by rw [V0,hv'];norm_num⟩
  have hl := reduce_pair (by omega : 0 < (t:ℤ)) (by omega : 1 < u) hv h
  have hf : ((t:ℤ)+2)*(((t:ℤ)+1)*u-t*v)^2-t*(((t:ℤ)+1)*v-((t:ℤ)+2)*u)^2=2 := by
    linear_combination h
  obtain ⟨m,hm,hn⟩ := all_pairs ht hl.1 hl.2.2 hf
  refine ⟨m+1,?_⟩
  rw [U_step,V_step]
  push_cast
  rw [hm,hn]
  constructor <;> ring
termination_by u.toNat
decreasing_by omega

/-- A shifted power lying on its own twist. -/
theorem own_twist {A m : ℕ} {w : ℤ} (ha : 2 < A) (ho : Odd A) (hm : 0 < m)
    (h : (A:ℤ)^(2*m+1)=2+((A:ℤ)-2)*w^2) : A=3 ∧ m=1 := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, A=t+2 := ⟨A-2,by omega⟩
  have hl : 2 < (A:ℤ)^(2*m+1) := by
    have hx := Nat.pow_le_pow_right (by omega : 0 < A) (by omega : 1 ≤ 2*m+1)
    rw [pow_one] at hx
    exact_mod_cast ha.trans_le hx
  have hw : w ≠ 0 := by intro h0;rw [h0] at h;norm_num at h;omega
  have he : ((t:ℤ)+2)*((A:ℤ)^m)^2-t*|w|^2=2 := by
    rw [sq_abs]
    rw [ht,pow_succ,show 2*m=m*2 by ring,pow_mul] at h
    rw [ht]
    push_cast at h ⊢
    linear_combination h
  obtain ⟨j,hj,_⟩ := all_pairs (by omega : 1 ≤ t) (by positivity) (abs_pos.mpr hw) he
  have hj' : U t j=A^m := by exact_mod_cast hj
  rw [ht] at ho hj'
  obtain ⟨hx,hy⟩ := orbit_power (by omega) ho hm hj'
  exact ⟨by omega,hy⟩

end Pell

end OMA.SeedPell

theorem OMA.solution : OMA.R_arxiv_1801_04770_R2_H3_R1_H1_R2_H3_R1.H1 := by
  intro A m w ha ho hm he
  exact OMA.SeedPell.own_twist ha ho hm he
