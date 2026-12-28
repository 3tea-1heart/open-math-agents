import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1
import Mathlib

-- Reduction Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1.R1 of step Mathoverflow75792.complexity_two_pow.R3.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1

open Mathoverflow75792 OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1

/-- A product where the low ternary digits of the first factor are exceptionally
small, and keeping them separate achieves its minimum cost. The low part of
the whole product plus one must be a first occurrence modulo 3^t*z. -/
def H1 : Prop :=
  ∀ n z t : ℕ, 140 < n → n ≠ 145 → n%2=1 → 730 ≤ z → z ∣ 2^n-1 → 18 ≤ t →
    let d := (2^n-1)/z
    let x := d%3^t
    let q := d/3^t
    3^t ≤ d → 0 < x → x^17 < d-x → x^10 < 2^t → 2^n ≤ 2^(15*t)*z^2 →
    2^n%(3^t*z)=x*z+1 → (∀ j : ℕ, j < n → 2^j%(3^t*z) ≠ x*z+1) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x*z+1) →
    485*(complexity x + Nat.sqrt n + 2) ≤ 52*n →
    complexity d = complexity x + (3*t + (if q=1 then 0 else complexity q)) →
    2^(complexity d+2) < d^2 → complexity (d*z) = complexity d + complexity z →
    (∀ i j : ℕ, 0 < i → 0 < j → i+j=d*z → complexity (d*z) < complexity i + complexity j) →
    2*n ≤ complexity d + complexity z + Nat.sqrt n

/-- Otherwise a second efficient addition is compulsory inside the first factor.
The outer and inner offsets have different quantitative bounds. -/
def H2 : Prop :=
  ∀ n x r s w z : ℕ, 142 < n → n ≠ 145 → n ≠ 147 → n ≠ 149 → n%2=1 → 730 ≤ z → 0 < x → 0 < r →
    (n ≤ 157 → x=1 ∧ r=1) → 730 ≤ r+s → 2 ≤ w → r^14 < s → 14*complexity r < complexity s →
    (∃ i j : ℕ, 2 ≤ i ∧ i ≤ j ∧ i*j=s ∧ complexity i + complexity j = complexity s) →
    2^(127*(complexity r + complexity s)) < (r+s)^256 →
    let y := (r+s)*w
    let d := x+y
    d*z+1=2^n → x^17 < y → 2^(complexity d+2) < d^2 →
    485*(complexity x + complexity r + Nat.sqrt n + 2) ≤ 52*n →
    complexity d = complexity x + (complexity r + complexity s + complexity w) →
    (∀ t : ℕ, 18 ≤ t → 3^t ∣ y → x^10 < 2^t → 2^n ≤ 2^(15*t)*z^2 →
      complexity d ≠ complexity x + (3*t + (if d/3^t=1 then 0 else complexity (d/3^t)))) →
    complexity (d*z) = complexity d + complexity z →
    (∀ i j : ℕ, 0 < i → 0 < j → i+j=d*z → complexity (d*z) < complexity i + complexity j) →
    2*n ≤ complexity d + complexity z + Nat.sqrt n

-- Each optimal split of the root is visible to the two comparison hypotheses.
-- This also prevents hidden savings in any of its subexpressions.
theorem optimal_factors {D z a : ℕ} (hd : 2 ≤ D) (hz : 2 ≤ z) (hr : Reachable D a)
    (hm : ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i*j = D*z → a + complexity z ≤ complexity i + complexity j)
    (hs : ∀ i j : ℕ, 0 < i → 0 < j → i+j = D*z → a + complexity z < complexity i + complexity j) :
    complexity D = a ∧ complexity (D*z) = a + complexity z := by
  have hc := hm D z hd hz rfl
  have ha := hr.complexity_le
  refine ⟨by omega, le_antisymm (hr.mul (Reachable.complexity (by omega : 0 < z))).complexity_le ?_⟩
  have h := Reachable.complexity (show 0 < D*z from Nat.mul_pos (by omega) (by omega))
  obtain ⟨i,hi,j,hj,b,_,c,_,he,hb,hc',hsplit⟩ :=
    (reachable_iff_of_two_le _ _ (show 2 ≤ D*z by nlinarith)).mp h
  have h1 := hb.complexity_le
  have h2 := hc'.complexity_le
  obtain ⟨_,_,hi1,_⟩ := hb.dec
  obtain ⟨_,_,hj1,_⟩ := hc'.dec
  rcases hsplit with hadd | hmul
  · have := hs i j (by omega) (by omega) hadd
    omega
  · have hi2 : 2 ≤ i := by
      by_contra! hlt
      rw [show i=1 by omega, one_mul] at hmul
      omega
    have hj2 : 2 ≤ j := by
      by_contra! hlt
      rw [show j=1 by omega, mul_one] at hmul
      omega
    have := hm i j hi2 hj2 hmul
    omega

-- A prime divisor sees 2 as a square because n is odd. Thus every factor
-- lies in one of two residue classes, closed under multiplication.
theorem prime_residue {p n : ℕ} (hp : p.Prime) (ho : n%2=1) (hd : p ∣ 2^n-1) :
    p%8=1 ∨ p%8=7 := by
  have hm : 1 ≡ 2^n [MOD p] := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hx := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : n ≠ 0))
    unfold Nat.ModEq at hm
    omega
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  have h : (1 : ZMod p) = 2^n := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  refine ⟨2^(n/2+1), ?_⟩
  rw [← pow_add, show n/2+1+(n/2+1)=n+1 by omega, pow_succ, ← h, one_mul]

theorem factor_residue {d n : ℕ} (ho : n%2=1) (hd : d ∣ 2^n-1) : d%8=1 ∨ d%8=7 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hp : 1 < 2^n := Nat.one_lt_pow (by omega) (by decide)
    have hd0 := Nat.pos_of_dvd_of_pos hd (by omega)
    by_cases h1 : d=1
    · simp [h1]
    obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd h1
    have hp8 := prime_residue hpr ho (hpd.trans hd)
    obtain ⟨k,rfl⟩ := hpd
    have hk := ih k (by nlinarith [hpr.two_le]) (dvd_trans (dvd_mul_left k p) hd)
    rw [Nat.mul_mod]
    rcases hp8 with h|h <;> rcases hk with k|k <;> simp [h,k]

theorem factor_three {d n : ℕ} (ho : n%2=1) (hd : d ∣ 2^n-1) : ¬ 3 ∣ d := by
  intro h
  have hx : 1 ≡ 2^n [MOD 3] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr (h.trans hd)
  have hr : 2^n ≡ 2 [MOD 3] := by
    rw [show n=n/2*2+1 by omega, pow_succ, Nat.mul_comm (n/2) 2, pow_mul]
    simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow (n/2)).mul_right 2
  exact (by decide : ¬ 1 ≡ 2 [MOD 3]) (hx.trans hr)

-- No product of two large factors of the form 1 + 2^r * 3^t can occur.
-- The binary residues force r = 1 and 3 respectively. Modulo 9 we then
-- know n modulo 6, and a small residue table modulo 91 is contradictory.
lemma period {a m d : ℕ} (h : a^d ≡ 1 [MOD m]) (n : ℕ) :
    a^n % m = a^(n%d) % m := by
  change a^n ≡ a^(n%d) [MOD m]
  have hh := (h.pow (n/d)).mul_left (a^(n%d))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hh
  exact hh

set_option maxRecDepth 4000 in
lemma pure_obstruction {t u n : ℕ} (ht : 2 ≤ t) (hu : 2 ≤ u) (ht' : t%2=1)
    (he : (1+2*3^t)*(1+8*3^u)+1 = 2^n) : False := by
  have h9 : 2^n % 9 = 2 := by
    have h1 : 3^t % 9 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 ht)
    have h2 : 3^u % 9 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 hu)
    rw [← he, Nat.add_mod, Nat.mul_mod, Nat.add_mod 1 (2*3^t), Nat.mul_mod 2, h1,
      Nat.add_mod 1 (8*3^u), Nat.mul_mod 8, h2]
  rw [period (by decide : 2^6 ≡ 1 [MOD 9])] at h9
  have hn : n%6=1 := by
    have hl := Nat.mod_lt n (by decide : 0 < 6)
    interval_cases n%6 <;> first | rfl | contradiction
  have h91 : (1+2*3^(t%6))*(1+8*3^(u%6))+1 ≡ 2^(n%12) [MOD 91] := by
    have h := (show (1+2*3^t)*(1+8*3^u)+1 ≡ 2^n [MOD 91] from he ▸ Nat.ModEq.refl _)
    have hp (j : ℕ) : 3^(j%6) ≡ 3^j [MOD 91] :=
      (period (by decide : 3^6 ≡ 1 [MOD 91]) j).symm
    have h2 : 2^n ≡ 2^(n%12) [MOD 91] := period (by decide) n
    exact ((((hp t).mul_left 2).add_left 1).mul
      (((hp u).mul_left 8).add_left 1) |>.add_right 1).trans (h.trans h2)
  have ht6 := Nat.mod_lt t (by decide : 0 < 6)
  have hu6 := Nat.mod_lt u (by decide : 0 < 6)
  have cert : ∀ i j : Fin 6, ∀ k : Fin 12, (i:ℕ)%2=1 → (k:ℕ)%6=1 →
      ¬ ((1+2*3^(i:ℕ))*(1+8*3^(j:ℕ))+1 ≡ 2^(k:ℕ) [MOD 91]) := by decide +kernel
  exact cert ⟨_,ht6⟩ ⟨_,hu6⟩ ⟨_, Nat.mod_lt n (by decide : 0 < 12)⟩
    (by change (t%6)%2=1; omega) (by change (n%12)%6=1; omega) h91

lemma pair_aux {D z n : ℕ} (hn : 4 ≤ n) (hd : 730 ≤ D) (hz : 730 ≤ z)
    (he : D*z+1=2^n) (hD : D%8=7) (hZ : z%8=1) (h1 : (∃ r t : ℕ, D = 1+2^r*3^t)) (h2 : (∃ r t : ℕ, z = 1+2^r*3^t)) :
    False := by
  obtain ⟨r,t,rfl⟩ := h1
  obtain ⟨s,u,rfl⟩ := h2
  have hr : r=1 := by
    by_cases hr2 : 2 ≤ r
    · have hh : 4 ∣ 2^r*3^t := dvd_mul_of_dvd_left (pow_dvd_pow 2 hr2) _
      omega
    have h3 : ¬ 2 ∣ 3^t := fun h => (by decide : ¬ 2∣(3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
    interval_cases r
    · simp only [pow_zero,one_mul] at hD
      omega
    rfl
  subst r
  simp only [pow_one] at hD he hd
  have ht : t%2=1 := by
    have hp := period (by decide : 3^2 ≡ 1 [MOD 8]) t
    by_contra! ho
    rw [show t%2=0 by omega, pow_zero] at hp
    omega
  have ht8 := period (by decide : 3^2 ≡ 1 [MOD 8]) t
  rw [ht,pow_one] at ht8
  have hg : 8 ∣ 2^s*3^u := by omega
  have hs3 : 3 ≤ s := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    exact ((by decide : Nat.Coprime 8 3).pow_right u).dvd_of_dvd_mul_right hg
  have hs : s=3 := by
    by_contra! h
    have hh : 16 ∣ (1+2*3^t)*(2^s*3^u) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 4 ≤ s)) _) _
    have hn16 : 16 ∣ 2^n := pow_dvd_pow 2 hn
    rw [mul_add,mul_one] at he
    omega
  subst s
  have ht2 : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> contradiction
  have hu2 : 2 ≤ u := by
    by_contra! h
    interval_cases u <;> contradiction
  exact pure_obstruction ht2 hu2 ht he

-- Track the loss for a value not accounted for by powers of two and
-- three. Each of the first three factors of two raises the coefficient.
lemma penalty_two {d a : ℕ} (h : (∀ k : ℕ, k ≤ 3 → 2^k ∣ d → (37+4*k)*d^3 ≤ 20*3^a)) : (∀ k : ℕ, k ≤ 3 → 2^k ∣ (2*d) → (37+4*k)*(2*d)^3 ≤ 20*3^(2+a)) := by
  intro k hk hd
  rw [mul_pow,pow_add]
  cases k with
  | zero => have := h 0 (by decide) (one_dvd _); omega
  | succ j =>
    rw [pow_succ'] at hd
    have h' := h j (by omega) (Nat.dvd_of_mul_dvd_mul_left (by decide) hd)
    have hj : j ≤ 2 := by omega
    interval_cases j <;> norm_num at h' ⊢ <;> omega

lemma penalty_three {d a : ℕ} (h : (∀ k : ℕ, k ≤ 3 → 2^k ∣ d → (37+4*k)*d^3 ≤ 20*3^a)) : (∀ k : ℕ, k ≤ 3 → 2^k ∣ (3*d) → (37+4*k)*(3*d)^3 ≤ 20*3^(3+a)) := by
  intro k hk hd
  have h' := h k hk (((by decide : Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left hd)
  rw [mul_pow,pow_add]
  linarith

lemma penalty_pure {d a : ℕ} (r t : ℕ) (h : (∀ k : ℕ, k ≤ 3 → 2^k ∣ d → (37+4*k)*d^3 ≤ 20*3^a)) :
    (∀ k : ℕ, k ≤ 3 → 2^k ∣ (2^r*3^t*d) → (37+4*k)*(2^r*3^t*d)^3 ≤ 20*3^(2*r+3*t+a)) := by
  induction r with
  | zero =>
    induction t with
    | zero => simpa using h
    | succ t ih =>
      rw [show 2^0*3^(t+1)*d=3*(2^0*3^t*d) by ring,show 2*0+3*(t+1)+a=3+(2*0+3*t+a) by omega]
      exact penalty_three ih
  | succ r ih =>
    rw [show 2^(r+1)*3^t*d=2*(2^r*3^t*d) by ring,show 2*(r+1)+3*t+a=2+(2*r+3*t+a) by omega]
    exact penalty_two ih

lemma profile_mul {u v i j : ℕ} (hu : ((∃ r t : ℕ, u = 2^r*3^t ∧ 2*r+3*t ≤ i) ∨
      (∀ k : ℕ, k ≤ 3 → 2^k ∣ u → (37+4*k)*u^3 ≤ 20*3^i))) (hv : ((∃ r t : ℕ, v = 2^r*3^t ∧ 2*r+3*t ≤ j) ∨
      (∀ k : ℕ, k ≤ 3 → 2^k ∣ v → (37+4*k)*v^3 ≤ 20*3^j))) :
    ((∃ r t : ℕ, (u*v) = 2^r*3^t ∧ 2*r+3*t ≤ (i+j)) ∨
      (∀ k : ℕ, k ≤ 3 → 2^k ∣ (u*v) → (37+4*k)*(u*v)^3 ≤ 20*3^(i+j))) := by
  have aux {x y a b : ℕ} (h : ∃ r t : ℕ, x = 2^r*3^t ∧ 2*r+3*t ≤ a)
      (hg : (∀ k : ℕ, k ≤ 3 → 2^k ∣ y → (37+4*k)*y^3 ≤ 20*3^b)) : (∀ k : ℕ, k ≤ 3 → 2^k ∣ (x*y) → (37+4*k)*(x*y)^3 ≤ 20*3^(a+b)) := by
    obtain ⟨r,t,rfl,hc⟩ := h
    intro k hk hd
    exact (penalty_pure r t hg k hk hd).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · obtain ⟨r,t,rfl,hc⟩ := hu
    obtain ⟨s,q,rfl,he⟩ := hv
    exact .inl ⟨r+s,t+q,by rw [pow_add,pow_add]; ring,by omega⟩
  · exact .inr (aux hu hv)
  · rw [mul_comm,add_comm]
    exact .inr (aux hv hu)
  · right
    intro k hk hd
    have hh := Nat.mul_le_mul (hu 0 (by decide) (one_dvd _)) (hv 0 (by decide) (one_dvd _))
    rw [mul_pow,pow_add]
    have h1 := Nat.mul_le_mul_right (u^3*v^3) (show 37+4*k ≤ 49 by omega)
    rw [show (37+4*0)*u^3*((37+4*0)*v^3)=1369*(u^3*v^3) by ring,
      show 20*3^i*(20*3^j)=400*(3^i*3^j) by ring] at hh
    exact h1.trans (by omega)

lemma cost_step {a d m : ℕ} (h : d^3 ≤ 3^a) (ht : 3^m < d^3) :
    m+1 ≤ a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (ht.trans_le h)

lemma profile_add {d a : ℕ} (hd : 2 ≤ d) (h : d^3 ≤ 3^a)
    (hs : 3*(d-1)^3 ≤ 3^a) : ((∃ r t : ℕ, d = 2^r*3^t ∧ 2*r+3*t ≤ a) ∨
      (∀ k : ℕ, k ≤ 3 → 2^k ∣ d → (37+4*k)*d^3 ≤ 20*3^a)) := by
  by_cases h8 : d ≤ 8
  · interval_cases d
    · exact .inl ⟨1,0,rfl,cost_step (m:=1) h (by decide)⟩
    · exact .inl ⟨0,1,rfl,cost_step (m:=2) h (by decide)⟩
    · exact .inl ⟨2,0,rfl,cost_step (m:=3) h (by decide)⟩
    · right
      intro k hk hdv
      have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (cost_step (m:=4) h (by decide))
      interval_cases k <;> first | contradiction | omega
    · exact .inl ⟨1,1,rfl,cost_step (m:=4) h (by decide)⟩
    · right
      intro k hk hdv
      have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (cost_step (m:=5) h (by decide))
      interval_cases k <;> first | contradiction | omega
    · exact .inl ⟨3,0,rfl,cost_step (m:=5) h (by decide)⟩
  right
  intro k hk hdv
  interval_cases k
  · have hh := Nat.pow_le_pow_left (show 8*d ≤ 9*(d-1) by omega) 3
    rw [mul_pow,mul_pow 9] at hh
    omega
  · have hh := Nat.pow_le_pow_left (show 9*d ≤ 10*(d-1) by omega) 3
    rw [mul_pow,mul_pow 10] at hh
    omega
  · have hh := Nat.pow_le_pow_left (show 11*d ≤ 12*(d-1) by omega) 3
    rw [mul_pow,mul_pow 12] at hh
    omega
  · have hh := Nat.pow_le_pow_left (show 15*d ≤ 16*(d-1) by omega) 3
    rw [mul_pow,mul_pow 16] at hh
    omega

theorem profile {d a : ℕ} (h : Reachable d a) : ((∃ r t : ℕ, d = 2^r*3^t ∧ 2*r+3*t ≤ a) ∨
      (∀ k : ℕ, k ≤ 3 → 2^k ∣ d → (37+4*k)*d^3 ≤ 20*3^a)) := by
  induction h with
  | one => exact .inl ⟨0,0,rfl,by decide⟩
  | mul _ _ h1 h2 => exact profile_mul h1 h2
  | add h1 h2 _ _ =>
    obtain ⟨_,_,hx,_⟩ := h1.dec
    obtain ⟨_,_,hy,_⟩ := h2.dec
    exact profile_add (by omega) (cube_bound (h1.add h2)) (sum_cube h1 h2)

lemma even_gap {y c : ℕ} (hy : Reachable y c) (he : 2 ∣ y) :
    9*y^3 ≤ 8*3^c ∧ (8 ∣ y → 729*y^3 ≤ 512*3^c) := by
  have ht : ¬ 2 ∣ 3^c := fun h =>
    (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
  rcases spectrum hy with h|h|h|h
  · exact False.elim (ht (h ▸ dvd_pow he (by decide : 3 ≠ 0)))
  · refine ⟨h.le,fun h8 => False.elim (ht ?_)⟩
    have hu : 8*2 ∣ 8*3^c := by
      rw [← h]
      exact dvd_mul_of_dvd_right (dvd_trans (by decide : 8*2 ∣ (8:ℕ)^3)
        (pow_dvd_pow_of_dvd h8 3)) _
    exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) hu)
  · refine ⟨by omega,fun h8 => False.elim (ht ?_)⟩
    have hu : 64*2 ∣ 64*3^c := by
      rw [← h]
      exact dvd_mul_of_dvd_right (dvd_trans (by decide : 64*2 ∣ (8:ℕ)^3)
        (pow_dvd_pow_of_dvd h8 3)) _
    exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 64) hu)
  · exact ⟨by omega,fun _ => h⟩

lemma loss_mono {d a b : ℕ} (h : (2*d^3 ≤ 3^a ∧ (17 ≤ d → 11*d^3 ≤ 4*3^a) ∧
    (730 ≤ d → (10*d^3 ≤ 3*3^a ∧ (d%8=1 → 4*d^3 ≤ 3^a) ∧
      ((∃ r t : ℕ, d = 1+2^r*3^t) ∨
        (11*d^3 ≤ 2*3^a ∧ (¬ 7 ∣ d → 61*d^3 ≤ 10*3^a ∧ (d%8=1 → 73*d^3 ≤ 10*3^a)))))))) (h' : a ≤ b) : (2*d^3 ≤ 3^b ∧ (17 ≤ d → 11*d^3 ≤ 4*3^b) ∧
    (730 ≤ d → (10*d^3 ≤ 3*3^b ∧ (d%8=1 → 4*d^3 ≤ 3^b) ∧
      ((∃ r t : ℕ, d = 1+2^r*3^t) ∨
        (11*d^3 ≤ 2*3^b ∧ (¬ 7 ∣ d → 61*d^3 ≤ 10*3^b ∧ (d%8=1 → 73*d^3 ≤ 10*3^b))))))) := by
  have hb := Nat.pow_le_pow_right (by decide : 0 < 3) h'
  refine ⟨h.1.trans hb,fun hm => ?_,fun hl => ?_⟩
  · have := h.2.1 hm
    omega
  obtain ⟨h1,h2,h3⟩ := h.2.2 hl
  refine ⟨by omega,fun h8 => (h2 h8).trans hb,?_⟩
  rcases h3 with h3|⟨h3,h4⟩
  · exact .inl h3
  right
  refine ⟨by omega,fun h7 => ⟨?_,fun h8 => ?_⟩⟩
  · have := (h4 h7).1
    omega
  · have := (h4 h7).2 h8
    omega

lemma very_strong {d a : ℕ} (h : 73*d^3 ≤ 10*3^a) : (10*d^3 ≤ 3*3^a ∧ (d%8=1 → 4*d^3 ≤ 3^a) ∧
      ((∃ r t : ℕ, d = 1+2^r*3^t) ∨
        (11*d^3 ≤ 2*3^a ∧ (¬ 7 ∣ d → 61*d^3 ≤ 10*3^a ∧ (d%8=1 → 73*d^3 ≤ 10*3^a))))) :=
  ⟨by omega,fun _ => by omega,.inr ⟨by omega,fun _ => ⟨by omega,fun _ => h⟩⟩⟩

lemma one_loss {y a c : ℕ} (hx : Reachable 1 a) (hy : Reachable y c)
    (hd : 7 ≤ 1+y) (ho : (1+y)%8=1 ∨ (1+y)%8=7) : (2*(1+y)^3 ≤ 3^(a+c) ∧ (17 ≤ (1+y) → 11*(1+y)^3 ≤ 4*3^(a+c)) ∧
    (730 ≤ (1+y) → (10*(1+y)^3 ≤ 3*3^(a+c) ∧ ((1+y)%8=1 → 4*(1+y)^3 ≤ 3^(a+c)) ∧
      ((∃ r t : ℕ, (1+y) = 1+2^r*3^t) ∨
        (11*(1+y)^3 ≤ 2*3^(a+c) ∧ (¬ 7 ∣ (1+y) → 61*(1+y)^3 ≤ 10*3^(a+c) ∧ ((1+y)%8=1 → 73*(1+y)^3 ≤ 10*3^(a+c)))))))) := by
  obtain ⟨_,_,_,ha⟩ := hx.dec
  have h : 3*3^c ≤ 3^(a+c) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a by omega))
  obtain ⟨h1,h8⟩ := even_gap hy (by omega)
  constructor
  · have hh := Nat.pow_le_pow_left (show 6*(1+y) ≤ 7*y by omega) 3
    rw [mul_pow, mul_pow] at hh
    omega
  constructor
  · intro hd'
    have hh := Nat.pow_le_pow_left (show 16*(1+y) ≤ 17*y by omega) 3
    rw [mul_pow, mul_pow] at hh
    omega
  intro hd'
  have hh := Nat.pow_le_pow_left (show 729*(1+y) ≤ 730*y by omega) 3
  rw [mul_pow, mul_pow] at hh
  refine ⟨by omega,fun hq => ?_,?_⟩
  · have := h8 (by omega)
    omega
  rcases profile hy with ⟨r,t,hval,_⟩|hp
  · exact .inl ⟨r,t,by rw [hval]⟩
  right
  have h2 := hp 1 (by decide) (by omega)
  refine ⟨by omega,fun _ => ⟨by omega,fun hd8 => ?_⟩⟩
  have h3 := hp 3 (by decide) (by omega)
  omega

lemma add_loss {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c)
    (hd : 7 ≤ x+y) (ho : (x+y)%8=1 ∨ (x+y)%8=7) : (2*(x+y)^3 ≤ 3^(a+c) ∧ (17 ≤ (x+y) → 11*(x+y)^3 ≤ 4*3^(a+c)) ∧
    (730 ≤ (x+y) → (10*(x+y)^3 ≤ 3*3^(a+c) ∧ ((x+y)%8=1 → 4*(x+y)^3 ≤ 3^(a+c)) ∧
      ((∃ r t : ℕ, (x+y) = 1+2^r*3^t) ∨
        (11*(x+y)^3 ≤ 2*3^(a+c) ∧ (¬ 7 ∣ (x+y) → 61*(x+y)^3 ≤ 10*3^(a+c) ∧ ((x+y)%8=1 → 73*(x+y)^3 ≤ 10*3^(a+c)))))))) := by
  by_cases he : x=1
  · subst x
    exact one_loss hx hy hd ho
  by_cases hf : y=1
  · subst y
    rw [Nat.add_comm x] at hd ho ⊢
    rw [Nat.add_comm a]
    exact one_loss hy hx hd ho
  obtain ⟨_,_,hx1,_⟩ := hx.dec
  obtain ⟨_,_,hy1,_⟩ := hy.dec
  have hx2 : 2 ≤ x := by omega
  have hy2 : 2 ≤ y := by omega
  have hprod : 2*(x+y-2) ≤ x*y := by
    have hp : 0 ≤ (x-2)*(y-2) := Nat.zero_le _
    zify [hx2,hy2,show 2 ≤ x+y by omega] at hp ⊢
    nlinarith
  have hc := cube_bound (hx.mul hy)
  constructor
  · have hh := Nat.pow_le_pow_left (show 10*(x+y) ≤ 7*(x*y) by omega) 3
    rw [mul_pow, mul_pow 7] at hh
    omega
  constructor
  · intro hd'
    have hh := Nat.pow_le_pow_left (show 5*(x+y) ≤ 3*(x*y) by omega) 3
    rw [mul_pow, mul_pow 3] at hh
    omega
  intro hd'
  have hh := Nat.pow_le_pow_left (show 1456*(x+y) ≤ 730*(x*y) by omega) 3
  rw [mul_pow, mul_pow 730] at hh
  exact very_strong (by omega)

lemma product_loss {x y a c : ℕ} (hx : (2*x^3 ≤ 3^a ∧ (17 ≤ x → 11*x^3 ≤ 4*3^a) ∧
    (730 ≤ x → (10*x^3 ≤ 3*3^a ∧ (x%8=1 → 4*x^3 ≤ 3^a) ∧
      ((∃ r t : ℕ, x = 1+2^r*3^t) ∨
        (11*x^3 ≤ 2*3^a ∧ (¬ 7 ∣ x → 61*x^3 ≤ 10*3^a ∧ (x%8=1 → 73*x^3 ≤ 10*3^a)))))))) (hy : (2*y^3 ≤ 3^c ∧ (17 ≤ y → 11*y^3 ≤ 4*3^c) ∧
    (730 ≤ y → (10*y^3 ≤ 3*3^c ∧ (y%8=1 → 4*y^3 ≤ 3^c) ∧
      ((∃ r t : ℕ, y = 1+2^r*3^t) ∨
        (11*y^3 ≤ 2*3^c ∧ (¬ 7 ∣ y → 61*y^3 ≤ 10*3^c ∧ (y%8=1 → 73*y^3 ≤ 10*3^c))))))))
    (h1 : 17 ≤ x ∨ x=7) (h2 : 17 ≤ y ∨ y=7) : (2*(x*y)^3 ≤ 3^(a+c) ∧ (17 ≤ (x*y) → 11*(x*y)^3 ≤ 4*3^(a+c)) ∧
    (730 ≤ (x*y) → (10*(x*y)^3 ≤ 3*3^(a+c) ∧ ((x*y)%8=1 → 4*(x*y)^3 ≤ 3^(a+c)) ∧
      ((∃ r t : ℕ, (x*y) = 1+2^r*3^t) ∨
        (11*(x*y)^3 ≤ 2*3^(a+c) ∧ (¬ 7 ∣ (x*y) → 61*(x*y)^3 ≤ 10*3^(a+c) ∧ ((x*y)%8=1 → 73*(x*y)^3 ≤ 10*3^(a+c)))))))) := by
  have h : 4*(x*y)^3 ≤ 3^(a+c) := by
    rw [pow_add, mul_pow]
    convert Nat.mul_le_mul hx.1 hy.1 using 1
    ring
  refine ⟨by omega,fun _ => by omega,fun hd => ?_⟩
  have h11 : 11*(x*y)^3 ≤ 2*3^(a+c) := by
    rw [mul_pow,pow_add]
    rcases h1 with h1|h1
    · have hh := Nat.mul_le_mul (hx.2.1 h1) hy.1
      rw [show 11*x^3*(2*y^3)=22*(x^3*y^3) by ring, mul_assoc 4] at hh
      omega
    · have hh := Nat.mul_le_mul hx.1 (hy.2.1 (by rcases h2 with h2|h2; exact h2; subst x y; contradiction))
      rw [show 2*x^3*(11*y^3)=22*(x^3*y^3) by ring,
        show 3^a*(4*3^c)=4*(3^a*3^c) by ring] at hh
      omega
  refine ⟨by omega,fun _ => h,.inr ⟨h11,fun h7 => ?_⟩⟩
  have h17x : 17 ≤ x := h1.resolve_right fun he => h7 (he.symm ▸ dvd_mul_right _ _)
  have h17y : 17 ≤ y := h2.resolve_right fun he => h7 (he.symm ▸ dvd_mul_left _ _)
  have hh := Nat.mul_le_mul (hx.2.1 h17x) (hy.2.1 h17y)
  rw [show 11*x^3*(11*y^3)=121*(x^3*y^3) by ring,
    show 4*3^a*(4*3^c)=16*(3^a*3^c) by ring] at hh
  rw [mul_pow,pow_add]
  exact ⟨by omega,fun _ => by omega⟩

lemma first_factor {d n : ℕ} (hn : n%2=1) (hd : d ∣ 2^n-1) (h : 1 < d) :
    17 ≤ d ∨ d=7 := by
  have h8 := factor_residue hn hd
  have h3 := factor_three hn hd
  omega

theorem factor_loss {d a n : ℕ} (h : Reachable d a) (hn : n%2=1)
    (hd : d ∣ 2^n-1) (hd1 : 1 < d) : (2*d^3 ≤ 3^a ∧ (17 ≤ d → 11*d^3 ≤ 4*3^a) ∧
    (730 ≤ d → (10*d^3 ≤ 3*3^a ∧ (d%8=1 → 4*d^3 ≤ 3^a) ∧
      ((∃ r t : ℕ, d = 1+2^r*3^t) ∨
        (11*d^3 ≤ 2*3^a ∧ (¬ 7 ∣ d → 61*d^3 ≤ 10*3^a ∧ (d%8=1 → 73*d^3 ≤ 10*3^a))))))) := by
  induction h with
  | one => omega
  | @add x y b c hx hy _ _ =>
    have ho := factor_residue hn hd
    exact add_loss hx hy (by omega) ho
  | @mul x y b c hx hy ihx ihy =>
    by_cases hx1 : x=1
    · subst x
      rw [one_mul] at hd hd1 ⊢
      exact loss_mono (ihy hd hd1) (by omega)
    by_cases hy1 : y=1
    · subst y
      rw [mul_one] at hd hd1 ⊢
      exact loss_mono (ihx hd hd1) (by omega)
    obtain ⟨_,_,hx0,_⟩ := hx.dec
    obtain ⟨_,_,hy0,_⟩ := hy.dec
    have hd' := (dvd_mul_right _ _).trans hd
    have he' := (dvd_mul_left _ _).trans hd
    exact product_loss (ihx hd' (by omega)) (ihy he' (by omega))
      (first_factor hn hd' (by omega)) (first_factor hn he' (by omega))

-- At least one factor incurs the stronger charge. Allow the exceptional
-- divisor 7 only when the exponent permits it.
lemma ordered_pair {D z a b n : ℕ} (hd : 730 ≤ D) (hz : 730 ≤ z) (hn : 4 ≤ n)
    (he : D*z + 1 = 2^n) (hd7 : D%8=7) (hz1 : z%8=1)
    (hD : (10*D^3 ≤ 3*3^a ∧ (D%8=1 → 4*D^3 ≤ 3^a) ∧
      ((∃ r t : ℕ, D = 1+2^r*3^t) ∨
        (11*D^3 ≤ 2*3^a ∧ (¬ 7 ∣ D → 61*D^3 ≤ 10*3^a ∧ (D%8=1 → 73*D^3 ≤ 10*3^a)))))) (hZ : (10*z^3 ≤ 3*3^b ∧ (z%8=1 → 4*z^3 ≤ 3^b) ∧
      ((∃ r t : ℕ, z = 1+2^r*3^t) ∨
        (11*z^3 ≤ 2*3^b ∧ (¬ 7 ∣ z → 61*z^3 ≤ 10*3^b ∧ (z%8=1 → 73*z^3 ≤ 10*3^b)))))) : (if 7 ∣ (D*z) then 55 else 73)*(D*z)^3 ≤ 3*3^(a+b) := by
  have h : (11*D^3 ≤ 2*3^a ∧ (¬ 7 ∣ D → 61*D^3 ≤ 10*3^a ∧ (D%8=1 → 73*D^3 ≤ 10*3^a))) ∨ (11*z^3 ≤ 2*3^b ∧ (¬ 7 ∣ z → 61*z^3 ≤ 10*3^b ∧ (z%8=1 → 73*z^3 ≤ 10*3^b))) := by
    rcases hD.2.2 with h|h
    · rcases hZ.2.2 with g|g
      · exact (pair_aux hn hd hz he hd7 hz1 h g).elim
      exact .inr g
    exact .inl h
  have hz4 := hZ.2.1 hz1
  rw [mul_pow,pow_add]
  by_cases h7 : 7 ∣ D*z
  · rw [if_pos h7]
    rcases h with h|h
    · have hh := Nat.mul_le_mul h.1 hz4
      rw [show 11*D^3*(4*z^3)=44*(D^3*z^3) by ring,mul_assoc 2] at hh
      omega
    · have hh := Nat.mul_le_mul hD.1 h.1
      rw [show 10*D^3*(11*z^3)=110*(D^3*z^3) by ring,
        show 3*3^a*(2*3^b)=6*(3^a*3^b) by ring] at hh
      omega
  rw [if_neg h7]
  rcases h with h|h
  · have hh := Nat.mul_le_mul (h.2 (fun hh => h7 (dvd_mul_of_dvd_left hh _))).1 hz4
    rw [show 61*D^3*(4*z^3)=244*(D^3*z^3) by ring, mul_assoc 10] at hh
    omega
  · have hh := Nat.mul_le_mul hD.1 ((h.2 (fun hh => h7 (dvd_mul_of_dvd_right hh _))).2 hz1)
    rw [show 10*D^3*(73*z^3)=730*(D^3*z^3) by ring,
      show 3*3^a*(10*3^b)=30*(3^a*3^b) by ring] at hh
    omega

theorem joint {D z n a b : ℕ} (hd : 730 ≤ D) (hz : 730 ≤ z) (hn : 4 ≤ n)
    (ho : n%2=1) (he : D*z + 1 = 2^n) (hr : Reachable D a) (hs : Reachable z b) :
    (if 7 ∣ (2^n-1) then 55 else 73)*(2^n-1)^3 ≤ 3*3^(a+b) := by
  have hm : D*z = 2^n-1 := by omega
  have h1 : D ∣ 2^n-1 := ⟨z,hm.symm⟩
  have h2 : z ∣ 2^n-1 := ⟨D,by rw [mul_comm, hm]⟩
  have hD := (factor_loss hr ho h1 (by omega)).2.2 hd
  have hZ := (factor_loss hs ho h2 (by omega)).2.2 hz
  have hdiv : 8 ∣ 2^n := pow_dvd_pow 2 (by omega : 3 ≤ n)
  have hres : (D*z)%8 = 7 := by omega
  rw [Nat.mul_mod] at hres
  rw [← hm]
  rcases factor_residue ho h1 with h|h <;> rcases factor_residue ho h2 with g|g
  · norm_num [h,g] at hres
  · rw [mul_comm D, add_comm a]
    exact ordered_pair hz hd hn (by rwa [mul_comm]) g h hZ hD
  · exact ordered_pair hd hz hn he h g hD hZ
  · norm_num [h,g] at hres

lemma finite_range {n c : ℕ} (hlo : 130 < n) (ho : n%2=1) (hhi : n ≤ 140 ∨ n = 145)
    (h : (if 7 ∣ (2^n-1) then 55 else 73)*(2^n-1)^3 ≤ 3*3^c) : 2*n ≤ c + n.sqrt := by
  by_contra! hnot
  have h1 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show c ≤ 2*n-n.sqrt-1 by omega))
  apply (not_lt.mpr (h.trans h1))
  rcases (show n=131 ∨ n=133 ∨ n=135 ∨ n=137 ∨ n=139 ∨ n=145 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

-- To remove both small summands, compare the main term with the whole
-- value before taking logarithms. All base conversions use integer powers.
lemma compare_powers {X Y p : ℕ} (h : 4095*X ≤ 4096*Y) (hy : 0 < Y)
    (hp' : 4096^p < 2*4095^p) : X^p < 2*Y^p := by
  have hp := Nat.pow_le_pow_left h p
  rw [mul_pow 4095,mul_pow 4096] at hp
  have hh := Nat.mul_lt_mul_of_pos_right hp' (Nat.pow_pos (n:=p) hy)
  apply Nat.lt_of_mul_lt_mul_left (a:=4095^p)
  rw [← mul_assoc, mul_comm (4095^p) 2]
  exact hp.trans_lt hh

lemma base_change {X n c l h : ℕ} (hc : X^3 ≤ 3^c)
    (hp : 3^l ≤ 2^h) (he : (2^n)^(3*l) < 2*(X^3)^l) : n*(3*l) < h*c+1 := by
  have hv := Nat.pow_le_pow_left hc l
  rw [← pow_mul 3, mul_comm c l, pow_mul 3] at hv
  have hl := he.trans_le (Nat.mul_le_mul_left 2
    (hv.trans (Nat.pow_le_pow_left hp c)))
  rw [← pow_mul 2, ← pow_mul 2, ← pow_succ'] at hl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hl

-- Extract the linear budget for all offsets at once. Using 306 and 485
-- leaves very little rounding error in the conversion between bases.
lemma slope {n a c : ℕ} (hn : 130 < n) (hc : a+c+Nat.sqrt n < 2*n)
    (hb : 3*(2^n-1)^3 ≤ 3^c) : 485*(a+Nat.sqrt n+2) ≤ 52*n := by
  have ht : 4096 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ n by omega)
  have hr : (2^n-1)^3 ≤ 3^(c-1) := by
    have hp := Nat.le_self_pow (by decide : 3 ≠ 0) (2^n-1)
    have hc1 : 1 ≤ c := by
      by_contra! h0
      rw [show c=0 by omega, pow_zero] at hb
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
    rwa [← pow_succ',Nat.sub_add_cancel hc1]
  have he : (2^n)^(3*306) < 2*((2^n-1)^3)^306 := by
    rw [← pow_mul (2^n-1) 3 306]
    exact compare_powers (by omega) (by omega) (by decide +kernel)
  have := base_change (l:=306) (h:=485) hr (by decide +kernel) he
  have : 1 ≤ c := by omega
  omega

lemma offset_limit {n a y b z c D : ℕ} (hn : 130 < n) (he : D*z+1=2^n)
    (hd : 100*D ≤ 103*y) (hy : Reachable y b) (hz : 10*z^3 ≤ 3*3^c)
    (hshort : a+(b+c)+Nat.sqrt n < 2*n) : 485*(a+Nat.sqrt n+2) ≤ 52*n := by
  have h : 9*D^3 ≤ 10*3^b := by
    have hpow := Nat.pow_le_pow_left hd 3
    rw [mul_pow, mul_pow 103] at hpow
    have hh := cube_bound hy
    omega
  apply slope hn hshort
  rw [show 2^n-1=D*z by omega,mul_pow,pow_add]
  have hh := Nat.mul_le_mul h hz
  rw [show 9*D^3*(10*z^3)=90*(D^3*z^3) by ring,
    show 10*3^b*(3*3^c)=30*(3^b*3^c) by ring] at hh
  omega

lemma hundred {x y j : ℕ} (hx : 0 < x) (hd : 730 ≤ x+y) (hj : 14 ≤ j)
    (hs : x^j < y) : 100*x ≤ y := by
  by_cases h1 : x=1
  · omega
  have h13 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 13)
  rw [← pow_succ, show (13:ℕ)+1=14 by decide] at h13
  have hg := (Nat.pow_le_pow_right hx hj).trans_lt hs
  omega

lemma offset_pair {x a b w : ℕ} (hx : 0 < x) (ha : 0 < a) (hw : 2 ≤ w)
    (hd : 730 ≤ a+b) (hx' : x^17 < (a+b)*w) (ha' : a^14 < b) :
    100*(x+(a+b)*w) ≤ 103*(b*w) := by
  have h := hundred hx (show 730 ≤ x+(a+b)*w by nlinarith) (by decide) hx'
  have hi := Nat.mul_le_mul_right w (hundred ha hd (by decide) ha')
  rw [mul_assoc] at hi
  rw [add_mul] at h ⊢
  omega

-- Near the cutoff the offset budget is exactly two ones. When both offsets
-- are one, the two residual terms cannot both attain equality in the cubic
-- bound if the complementary factor is 7 modulo 8.
lemma cost_one_of_pair {n x r : ℕ} (hn : 140 < n) (hx : 0 < x) (hr : 0 < r)
    (h : 485*(complexity x + complexity r + n.sqrt + 2) ≤ 52*n) :
    n ≠ 147 ∧ n ≠ 149 ∧ (n ≤ 157 → x=1 ∧ r=1) := by
  obtain ⟨_,_,_,ha⟩ := (Reachable.complexity hx).dec
  obtain ⟨_,_,_,hb⟩ := (Reachable.complexity hr).dec
  have h11 := Nat.le_sqrt.mpr (show 11*11 ≤ n by omega)
  have h12 (hl : 144 ≤ n) := Nat.le_sqrt.mpr (show 12*12 ≤ n by omega)
  refine ⟨fun h' => ?_,fun h' => ?_,fun hl => ?_⟩
  · have := h12 (by omega)
    omega
  · have := h12 (by omega)
    omega
  have hp : complexity x + complexity r ≤ 2 := by
    by_cases ht : 144 ≤ n
    · have := h12 ht
      omega
    omega
  have small (m : ℕ) (hm : 0 < m) (hc : complexity m = 1) : m = 1 := by
    have hu := cube_bound (Reachable.complexity hm)
    rw [hc] at hu
    by_contra! hnot
    have := Nat.pow_le_pow_left (show 2 ≤ m by omega) 3
    omega
  exact ⟨small _ hx (by omega),small _ hr (by omega)⟩

lemma cube_residue {x b : ℕ} (h : Reachable x b) :
    x%8=1 ∨ x%8=3 ∨ 9*x^3 ≤ 8*3^b := by
  rcases spectrum h with he|he|he|he
  · have hp := period (by decide : 3^2 ≡ 1 [MOD 8]) b
    rw [← he, Nat.pow_mod] at hp
    have hb := Nat.mod_lt b (by decide : 0 < 2)
    have hx := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases b%2 <;> interval_cases x%8 <;> first | contradiction | left; rfl | right; left; rfl
  all_goals right; right; omega

lemma paired_residue {s w z a b c : ℕ}
    (hs : Reachable s a) (hw : Reachable w b)
    (he : ((1+(1+s)*w)*z)%8=7) (hz : z%8=1 ∨ z%8=7)
    (h1 : 10*z^3 ≤ 3*3^c) (h2 : z%8=1 → 4*z^3 ≤ 3^c) :
    30*((s*w)*z)^3 ≤ 8*3^(a+b+c) := by
  rw [mul_pow,pow_add]
  rcases hz with hz|hz
  · have hh := Nat.mul_le_mul (cube_bound (hs.mul hw)) (h2 hz)
    rw [show (s*w)^3*(4*z^3)=4*((s*w)^3*z^3) by ring] at hh
    omega
  have hu : 9*(s*w)^3 ≤ 8*3^(a+b) := by
    rw [mul_pow,pow_add]
    have aux : ¬ ((s%8=1 ∨ s%8=3) ∧ (w%8=1 ∨ w%8=3)) := by
      rw [Nat.mul_mod, hz, Nat.add_mod 1 ((1+s)*w), Nat.mul_mod (1+s) w,
        Nat.add_mod 1 s] at he
      rintro ⟨h|h,j|j⟩ <;> rw [h,j] at he <;> contradiction
    rcases cube_residue hs with h|h|h
    · have hh : 9*w^3 ≤ 8*3^b := by
        rcases cube_residue hw with h'|h'|h'
        · exact (aux ⟨.inl h,.inl h'⟩).elim
        · exact (aux ⟨.inl h,.inr h'⟩).elim
        exact h'
      convert Nat.mul_le_mul (cube_bound hs) hh using 1 <;> ring
    · have hh : 9*w^3 ≤ 8*3^b := by
        rcases cube_residue hw with h'|h'|h'
        · exact (aux ⟨.inr h,.inl h'⟩).elim
        · exact (aux ⟨.inr h,.inr h'⟩).elim
        exact h'
      convert Nat.mul_le_mul (cube_bound hs) hh using 1 <;> ring
    convert Nat.mul_le_mul h (cube_bound hw) using 1 <;> ring
  have hh := Nat.mul_le_mul hu h1
  rw [show 9*(s*w)^3*(10*z^3)=90*((s*w)^3*z^3) by ring,
      show 8*3^(a+b)*(3*3^c)=24*(3^(a+b)*3^c) by ring] at hh
  omega

lemma stop141 {s w z a b c : ℕ} (hs : Reachable s a) (hw : Reachable w b)
    (he : (1+(1+s)*w)*z+1=2^141) (hi : 100*(1+(1+s)*w) ≤ 103*(s*w))
    (hz : z%8=1 ∨ z%8=7) (h1 : 10*z^3 ≤ 3*3^c) (h2 : z%8=1 → 4*z^3 ≤ 3^c)
    (hc : a+b+c ≤ 268) : False := by
  have hm : ((1+(1+s)*w)*z)%8=7 := by omega
  have hh := paired_residue hs hw hm hz h1 h2
  have hpow := Nat.pow_le_pow_left (Nat.mul_le_mul_right z hi) 3
  rw [mul_assoc 100,mul_assoc 103,mul_pow,mul_pow 103] at hpow
  have hb := Nat.pow_le_pow_right (by decide : 0 < 3) hc
  have ht : 5*3^270 < 154*((1+(1+s)*w)*z)^3 := by
    rw [show (1+(1+s)*w)*z=2^141-1 by omega]
    decide +kernel
  omega

-- A second efficient sum has a very small left child. Bootstrap from a
-- fourth power separation to a fourteenth power separation.
lemma scale_three (a : ℕ) : ((3:ℕ)^a)^256 ≤ 2^(406*a) := by
  rw [← pow_mul, Nat.mul_comm a, pow_mul, pow_mul 2]
  exact Nat.pow_le_pow_left (by decide +kernel) _

lemma scale_offset {x y a c b j : ℕ} (hx : Reachable x a)
    (hs : 2^(127*(a+c)) < (x+y)^256) (h : (x+y)^256 ≤ 2^b*y^256)
    (hj : 3*b+406*j*a ≤ 381*(a+c)) : x^j < y := by
  have hle : ((x^j)^3)^256 ≤ 2^(406*j*a) := by
    rw [show ((x^j)^3)^256 = ((x^3)^256)^j by simp only [← pow_mul]; ring_nf]
    have hh := Nat.pow_le_pow_left (cube_bound hx) 256
    rw [show 406*j*a = 406*a*j by ring, pow_mul]
    exact Nat.pow_le_pow_left (hh.trans (scale_three a)) _
  by_contra! hy
  have ht := Nat.pow_lt_pow_left (hs.trans_le h) (by decide : 3 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 256, pow_mul y,
    show 127*(a+c)*3=381*(a+c) by ring, Nat.mul_comm b 3] at ht
  have hh := Nat.mul_le_mul_left (2^(3*b))
    ((Nat.pow_le_pow_left (Nat.pow_le_pow_left hy 3) 256).trans hle)
  rw [← pow_add] at hh
  exact (not_le.mpr (ht.trans_le hh)) (Nat.pow_le_pow_right (by decide) hj)

lemma ratio64 {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c)
    (hxy : x ≤ y) (hd : 730 ≤ x+y) (hs : 2^(127*(a+c)) < (x+y)^256) :
    (x+y)^256 ≤ 2^6*y^256 := by
  have hc : 17 ≤ c := by
    have h : 3^16 < (3:ℕ)^c := lt_of_lt_of_le (by decide : (3:ℕ)^16 < 365^3)
      ((Nat.pow_le_pow_left (show 365 ≤ y by omega) _).trans (cube_bound hy))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h
  have ha := near_ratio hy hxy hs
  have h4 : x^4 < y := by
    have h := Nat.pow_le_pow_left (show x+y ≤ 2*y by omega) 256
    rw [mul_pow] at h
    exact scale_offset hx hs h (by omega)
  have hh : 64*x ≤ y := by
    by_cases h : x<4
    · omega
    have hx3 := Nat.mul_le_mul_left x (Nat.pow_le_pow_left (show 4 ≤ x by omega) 3)
    rw [← pow_succ', show (3:ℕ)+1=4 by decide] at hx3
    omega
  have hpow := Nat.pow_le_pow_left (show 64*(x+y) ≤ 65*y by omega) 256
  rw [mul_pow, mul_pow 65] at hpow
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^256 by positivity)
  rw [← mul_assoc]
  exact hpow.trans (Nat.mul_le_mul_right _ (by decide +kernel))

theorem inner_small {x y a c : ℕ} (hx : Reachable x a) (hy : Reachable y c)
    (hxy : x ≤ y) (hd : 730 ≤ x+y) (hs : 2^(127*(a+c)) < (x+y)^256) :
    14*a < c ∧ x^14 < y := by
  have h := ratio64 hx hy hxy hd hs
  have ht := Nat.pow_lt_pow_left (hs.trans_le h) (by decide : 3 ≠ 0)
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 256, pow_mul y,
    show 127*(a+c)*3=381*(a+c) by ring] at ht
  have hh := Nat.mul_le_mul_left (2^(6*3))
    ((Nat.pow_le_pow_left (cube_bound hy) 256).trans (scale_three c))
  rw [← pow_add] at hh
  have hx1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.trans_le hh)
  obtain ⟨_,_,_,ha⟩ := hx.dec
  exact ⟨by omega, scale_offset hx hs h (by omega)⟩

-- The original offset has a still smaller relative size. In the branch
-- where both multiplicands split off twos and threes, the gain of two
-- forces at least eighteen threes after paying for the offset.
lemma small_outer {x y : ℕ} (hx : 0 < x) (hd : 730 ≤ x+y) (hs : x^17 < y) :
    (x+y)^256 ≤ 2*y^256 := by
  have h : 729*x ≤ y := by
    by_cases h1 : x=1
    · omega
    have h16 := Nat.mul_le_mul_right x (Nat.pow_le_pow_left (show 2 ≤ x by omega) 16)
    rw [← pow_succ, show (16:ℕ)+1=17 by decide] at h16
    omega
  have hp := Nat.pow_le_pow_left (show 729*(x+y) ≤ 730*y by omega) 256
  rw [mul_pow, mul_pow 730] at hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 729^256 by positivity)
  rw [← mul_assoc]
  exact hp.trans (Nat.mul_le_mul_right _ (by decide +kernel))

theorem sharp_charge {x y r t w a c e : ℕ} (hx : Reachable x a)
    (hd : 730 ≤ x+y) (hs : x^17 < y) (hg : 2^(a+c+2) < (x+y)^2)
    (he : 2^r*3^t*w = y) (hc : 2*r+3*t+e ≤ c) (hw : w^256 ≤ 2^(127*e)) :
    18 ≤ t ∧ x^10 < 2^t ∧ 128*(a+2)+e ≤ 22*t := by
  obtain ⟨_,_,hx1,ha⟩ := hx.dec
  have hb : 2^((a+c+2)*128) < (2:ℕ)^(1+(r*256+406*t+127*e)) := by
    calc
      2^((a+c+2)*128) = (2^(a+c+2))^128 := pow_mul _ _ _
      _ < ((x+y)^2)^128 := Nat.pow_lt_pow_left hg (by decide)
      _ = (x+y)^256 := by rw [← pow_mul]
      _ ≤ 2*y^256 := small_outer (by omega) hd hs
      _ = 2*((2^r)^256*(3^t)^256*w^256) := by rw [← he, mul_pow, mul_pow]
      _ ≤ 2*((2^r)^256*2^(406*t)*2^(127*e)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (scale_three _)) hw)
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, pow_add 2 1, pow_one]
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hb
  refine ⟨by omega,?_,by omega⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    (x^10)^3 = (x^3)^10 := by rw [← pow_mul, ← pow_mul]
    _ ≤ (3^a)^10 := Nat.pow_le_pow_left (cube_bound hx) _
    _ = (3^10)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a]
    _ ≤ (2^16)^a := Nat.pow_le_pow_left (by decide) _
    _ < (2^t)^3 := by
      rw [← pow_mul, ← pow_mul]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)

-- Control repetitions of the remainder modulo 3^t times the cofactor.
-- Lifting the exponent gives a long even gap. The cofactor then divides
-- the Mersenne numbers at half the gap and at the complementary exponent.
lemma three_growth {t : ℕ} (ht : 6 ≤ t) : 15*t < 3^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1-1 = j-1+1 by omega, pow_succ]
    omega

lemma long_gap {g t : ℕ} (hg : 0 < g) (ht : 6 ≤ t) (hd : 3^t ∣ 2^g-1) :
    ∃ k : ℕ, g = 2*k ∧ 15*t < k := by
  have hu : g%2 ≠ 1 := fun hn => factor_three hn hd (dvd_pow_self 3 (by omega))
  let k := g/2
  have hgk : g=2*k := by unfold k; omega
  have hk : k ≠ 0 := by omega
  refine ⟨k,hgk,?_⟩
  rw [hgk,pow_mul,show (2:ℕ)^2=4 by decide] at hd
  have hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h4 : 1 < 4^k := Nat.one_lt_pow hk (by decide)
  have h := (padicValNat_dvd_iff_le (by omega : 4^k-1 ≠ 0)).mp hd
  have hval := padicValNat.pow_sub_pow (p:=3) (by decide) (by decide : 1 < 4)
    (by decide) (by decide) hk
  rw [one_pow, show (4:ℕ)-1=3 by decide, padicValNat.self (by decide)] at hval
  have hh : 3^(t-1) ∣ k := (padicValNat_dvd_iff_le hk).mpr (by omega)
  exact (three_growth ht).trans_le (Nat.le_of_dvd (by omega) hh)

lemma half_gap {k z n : ℕ} (ho : n%2=1) (hn : z ∣ 2^n-1)
    (hk : z ∣ 2^(2*k)-1) : z ∣ 2^k-1 := by
  have hd := Nat.dvd_gcd hn hk
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hd
  apply hd.trans
  apply Nat.pow_sub_one_dvd_pow_sub_one
  have hc : Nat.Coprime (n.gcd (2*k)) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ n by omega)).symm.of_dvd_left
      (Nat.gcd_dvd_left _ _)
  exact hc.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)

theorem no_period {n t z : ℕ} (ho : n%2=1) (ht : 6 ≤ t)
    (hn : z ∣ 2^n-1) (hb : 2^n ≤ 2^(15*t)*z^2) :
    ∀ g : ℕ, 0 < g → g < n → ¬ (3^t*z ∣ 2^g-1) := by
  intro g hg hgn hd
  obtain ⟨k,rfl,hk⟩ := long_gap hg ht ((dvd_mul_right _ _).trans hd)
  have hd' := (dvd_mul_left _ _).trans hd
  have hdz := half_gap ho hn hd'
  have hj : z ∣ 2^(n-2*k)-1 := by
    have h := Nat.dvd_gcd hn hd'
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at h
    exact h.trans (Nat.pow_sub_one_dvd_pow_sub_one 2
      (Nat.dvd_sub (Nat.gcd_dvd_left n (2*k)) (Nat.gcd_dvd_right n (2*k))))
  have hk1 : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
  have hj1 : 1 < 2^(n-2*k) := Nat.one_lt_pow (by omega) (by decide)
  have hz1 := Nat.le_of_dvd (by omega) hdz
  have hz2 := Nat.le_of_dvd (by omega) hj
  have hz : z^2 ≤ 2^(k+(n-2*k)) := by
    rw [pow_two,pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h := hb.trans (Nat.mul_le_mul_left _ hz)
  rw [← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

theorem first_residue {n t z q : ℕ} (ho : n%2=1) (ht : 6 ≤ t)
    (hn : z ∣ 2^n-1) (hb : 2^n ≤ 2^(15*t)*z^2)
    (he : 2^n % (3^t*z) = q) (hq : 1 < q) :
    ∀ j : ℕ, j < n → 2^j % (3^t*z) ≠ q := by
  intro j hj hjq
  have hjp : j ≠ 0 := by
    rintro rfl
    have h := Nat.mod_le (2^0) (3^t*z)
    omega
  have h2 : ¬ 2 ∣ z := by
    have := factor_residue ho hn
    omega
  have hc : Nat.Coprime (3^t*z) 2 := Nat.coprime_mul_iff_left.mpr
    ⟨(by decide : Nat.Coprime 3 2).pow_left _,(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm⟩
  apply no_period ho ht hn hb (n-j) (by omega) (by omega)
  apply (hc.pow_right j).dvd_of_dvd_mul_left
  rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le hj.le]
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by decide : 0 < 2) hj.le)).mp
    (show 2^j % (3^t*z) = 2^n % (3^t*z) by omega)

-- The binary part divides x*z+1. Together with the residual size bound,
-- this is the upper estimate needed in the preceding period argument.
lemma height {x y n z r t w e : ℕ} (hz : 0 < z) (ht : 18 ≤ t) (hy : 0 < y)
    (he : (x+y)*z+1=2^n) (hx : x^10 < 2^t)
    (hv : 2^r*3^t*w = y) (hc : e ≤ 22*t) (hw : w^256 ≤ 2^(127*e)) :
    2^n ≤ 2^(15*t)*z^2 := by
  have hw' : w ≤ 2^(11*t) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
    rw [← pow_mul]
    exact hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : 3^t ≤ 2^(2*t) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h2 : 2^r ∣ y := by
    rw [← hv]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have hn : 2^r ≤ 2^n := (Nat.le_of_dvd hy h2).trans (by nlinarith)
  have hdiv : 2^r ∣ x*z+1 := by
    have hr := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hn
    rw [Nat.add_mul] at he
    rw [show x*z+1 = 2^n-y*z by omega]
    exact Nat.dvd_sub (pow_dvd_pow 2 hr) (dvd_mul_of_dvd_left h2 _)
  have hq : x*z+1 ≤ 2^t*z :=
    Nat.mul_lt_mul_of_pos_right ((Nat.le_self_pow (by decide : 10 ≠ 0) x).trans_lt hx) hz
  have hr := (Nat.le_of_dvd (by omega) hdiv).trans hq
  have huw : y*z ≤ 2^(14*t)*z^2 := by
    rw [← hv]
    refine (Nat.mul_le_mul_right z (Nat.mul_le_mul (Nat.mul_le_mul hr h3) hw')).trans ?_
    rw [show 14*t=t+2*t+11*t by omega,pow_add,pow_add]
    exact le_of_eq (by ring)
  have hq' : x*z+1 ≤ 2^(14*t)*z^2 :=
    hq.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hhb : 2^(14*t)+2^(14*t) ≤ 2^(15*t) := by
    rw [← Nat.mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh := Nat.mul_le_mul_right (z^2) hhb
  rw [add_mul] at hh
  rw [add_mul] at he
  omega

lemma low_digits {n t x y z : ℕ} (ho : n%2=1) (ht : 18 ≤ t) (hz : 730 ≤ z)
    (hx : 0 < x) (hy : 0 < y) (hy3 : 3^t ∣ y)
    (he : (x+y)*z+1=2^n) (hx10 : x^10 < 2^t) (hb : 2^n ≤ 2^(15*t)*z^2) :
    (x+y)%3^t = x ∧ 2^n%(3^t*z)=x*z+1 ∧
    (∀ j : ℕ, j < n → 2^j%(3^t*z) ≠ x*z+1) ∧
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ x*z+1) := by
  have h3 : x < 3^t :=
    ((Nat.le_self_pow (by decide : 10 ≠ 0) x).trans_lt hx10).trans_le
      (Nat.pow_le_pow_left (by decide) t)
  have hz0 : 0 < z := by omega
  have hzl : 1 < x*z+1 := by have := Nat.mul_pos hx hz0; omega
  have hzlt : x*z+1 < 3^t*z := by
    have h := Nat.mul_le_mul_right z h3
    rw [Nat.succ_mul] at h
    omega
  have hn : z ∣ 2^n-1 := ⟨x+y, by rw [← he,Nat.add_sub_cancel,mul_comm]⟩
  have hm : 2^n%(3^t*z)=x*z+1 := by
    obtain ⟨w,hw⟩ := hy3
    rw [← he,hw,show (x+3^t*w)*z+1=x*z+1+(3^t*z)*w by ring]
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt hzlt)
  have hf := first_residue ho (by omega : 6 ≤ t) hn hb hm hzl
  refine ⟨?_,hm,hf,?_⟩
  · obtain ⟨w,hw⟩ := hy3
    rw [hw,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h3]
  by_contra! hp
  have hq : ¬ 3 ∣ x*z+1 := by
    intro h
    have hd := Nat.dvd_add h ((dvd_pow_self 3 (by omega : t ≠ 0)).trans
      (hy3.trans (dvd_mul_right _ z)))
    rw [show x*z+1+y*z=2^n by rw [← he]; ring] at hd
    exact (by decide : ¬ 3 ∣ (2:ℕ)) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  have hu : x*z+1=2^(x*z+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hpr hpd
    have h2 := hpr.two_le
    have h5 : p < 5 := by
      by_contra! h
      exact hp p hpr h hpd
    interval_cases p
    · rfl
    · exact (hq hpd).elim
    · exact (by decide : ¬ Nat.Prime 4) hpr |>.elim
  have hg : x*z+1 < 2^n := by rw [Nat.add_mul] at he; have := Nat.mul_pos hy hz0; omega
  have hj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hu.symm.trans_lt hg)
  exact hf _ hj ((congrArg (· % (3^t*z)) hu.symm).trans (Nat.mod_eq_of_lt hzlt))

-- Keep a witness for the cost of the residual product, including the empty product.
lemma split_with_cost {x y a b : ℕ} (hx : Reachable x a) (hy : Reachable y b)
    (hx2 : 2 ≤ x) (hy2 : 2 ≤ y) :
    (∃ r t w e : ℕ, 2^r*3^t*w = x*y ∧ 2*r+3*t+e ≤ a+b ∧
      (Reachable w e ∨ w=1 ∧ e=0) ∧ w^256 ≤ 2^(127*e)) ∨
    (∃ s v w j l e : ℕ, s ≤ v ∧ 730 ≤ s+v ∧ 2 ≤ w ∧ (s+v)*w = x*y ∧ j+l+e ≤ a+b ∧
      Reachable s j ∧ Reachable v l ∧ Reachable w e ∧ 2^(127*(j+l)) < (s+v)^256) := by
  rcases smooth_or_sum hx hy with ⟨r,t,w,e,he,hc,hw,hp⟩ | ⟨s,v,z,j,l,g,h1,h2,h3,rest⟩
  · rcases smooth_or_sum hy hx with ⟨r',t',w',e',he',hc',hw',hp'⟩ | ⟨s,v,z,j,l,g,h1,h2,h3,rest⟩
    · left
      refine ⟨r+r',t+t',w*w',e+e',?_,by omega,pack hw hw',?_⟩
      · rw [pow_add,pow_add,← he,← he']
        ring
      · rw [mul_pow,Nat.mul_add,pow_add]
        exact Nat.mul_le_mul hp hp'
    · rw [Nat.mul_comm y x,Nat.add_comm b a] at rest
      exact .inr ⟨s,v,z,j,l,g,h1,h2,hx2.trans h3,rest⟩
  · exact .inr ⟨s,v,z,j,l,g,h1,h2,hy2.trans h3,rest⟩

lemma shift_cost {x y a c r t w e : ℕ} (hx : Reachable x a) (ht : 18 ≤ t)
    (hy : 0 < y) (hx10 : x^10 < 2^t) (hopt : complexity (x+y)=a+c)
    (he : 2^r*3^t*w=y) (hc : 2*r+3*t+e ≤ c) (hw : Reachable w e ∨ w=1 ∧ e=0) :
    let q := (x+y)/3^t
    c = 3*t + (if q=1 then 0 else complexity q) := by
  have h3 : x < 3^t :=
    ((Nat.le_self_pow (by decide : 10 ≠ 0) x).trans_lt hx10).trans_le
      (Nat.pow_le_pow_left (by decide) t)
  have h3p : 0 < 3^t := by positivity
  have hval : y = 3^t*(2^r*w) := by rw [← he]; ring
  have hq : (x+y)/3^t = 2^r*w := by
    rw [hval, Nat.add_mul_div_left _ _ h3p, Nat.div_eq_of_lt h3, zero_add]
  dsimp only
  rw [hq]
  have hr : Reachable (2^r) (2*r) ∨ 2^r=1 ∧ 2*r=0 := by
    by_cases hr : r=0
    · exact .inr (by simp [hr])
    exact .inl (Reachable.pow _ _ (by decide) (by omega))
  have hk : (if 2^r*w=1 then 0 else complexity (2^r*w)) ≤ 2*r+e := by
    rcases pack hr hw with ha | ⟨hv,hg⟩
    · split
      · omega
      · exact ha.complexity_le
    simp [hv]
  have htp := Reachable.pow 3 t (by decide) (by omega)
  have hcost : Reachable y (3*t+(if 2^r*w=1 then 0 else complexity (2^r*w))) := by
    rw [hval]
    split
    next h => simpa [h]
    next h =>
      have hp : 0 < 2^r*w := Nat.pos_of_ne_zero (by
        intro h0
        rw [h0,mul_zero] at hval
        omega)
      exact htp.mul (Reachable.complexity hp)
  have hh := (hx.add hcost).complexity_le
  omega

-- Apply the hypotheses to the concrete witnesses, retaining optimality.
lemma use_digits (hA : H1) {n x y z t : ℕ}
    (hn : 140 < n) (hne : n ≠ 145) (ho : n%2=1) (hz : 730 ≤ z)
    (hx : 0 < x) (hy : 0 < y) (he : (x+y)*z+1=2^n) (hs : x^17 < y)
    (hg : 2^(complexity (x+y)+2) < (x+y)^2)
    (hc : complexity ((x+y)*z) = complexity (x+y) + complexity z)
    (hm : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+y)*z →
      complexity ((x+y)*z) < complexity i + complexity j)
    (hbound : 485*(complexity x + Nat.sqrt n + 2) ≤ 52*n)
    (ht : 18 ≤ t) (hdiv : 3^t ∣ y) (hx10 : x^10 < 2^t)
    (hb : 2^n ≤ 2^(15*t)*z^2)
    (hk : complexity (x+y) = complexity x +
      (3*t + (if (x+y)/3^t=1 then 0 else complexity ((x+y)/3^t)))) :
    2*n ≤ complexity (x+y) + complexity z + Nat.sqrt n := by
  obtain ⟨hr,hm0,hf,hp⟩ := low_digits ho ht hz hx hy hdiv he hx10 hb
  have hd : z ∣ 2^n-1 := ⟨x+y,by rw [← he,Nat.add_sub_cancel,mul_comm]⟩
  have hq : (2^n-1)/z=x+y := by
    rw [← he, Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < z)]
  have hA' := hA n z t hn hne ho hz hd ht
  dsimp only at hA'
  rw [hq,hr,Nat.add_sub_cancel_left] at hA'
  exact hA' ((Nat.le_of_dvd hy hdiv).trans (by omega)) hx hs hx10 hb hm0 hf hp hbound hk hg hc hm

lemma use_nested (hB : H2) {n x y z r s w j l e c : ℕ}
    (hn : 140 < n) (hne : n ≠ 145) (ho : n%2=1) (hz : 730 ≤ z)
    (hx : 0 < x) (he : (x+y)*z+1=2^n) (hs : x^17 < y)
    (hg : 2^(complexity (x+y)+2) < (x+y)^2)
    (hd : complexity (x+y) = complexity x + c)
    (hc : complexity ((x+y)*z) = complexity (x+y) + complexity z)
    (hm : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+y)*z →
      complexity ((x+y)*z) < complexity i + complexity j)
    (hz3 : 10*z^3 ≤ 3*3^(complexity z))
    (hnc : ∀ t : ℕ, 18 ≤ t → 3^t ∣ y → x^10 < 2^t → 2^n ≤ 2^(15*t)*z^2 →
      complexity (x+y) ≠ complexity x +
        (3*t + (if (x+y)/3^t=1 then 0 else complexity ((x+y)/3^t))))
    (hrs : r ≤ s) (hl : 730 ≤ r+s) (hw2 : 2 ≤ w)
    (hval : (r+s)*w = y) (hj : j+l+e ≤ c)
    (hr : Reachable r j) (hR : Reachable s l) (hw : Reachable w e)
    (hf : 2^(127*(j+l)) < (r+s)^256) :
    2*n ≤ complexity (x+y) + complexity z + Nat.sqrt n := by
  obtain ⟨a,u,v,b,i,k,hu2,huv,hauv,hq,hcost,ha,hu,hv⟩ :=
    end_product hR hr hrs hl hf
  rw [← hcost, ← hq] at hf
  have hl' : 730 ≤ a+u*v := by omega
  obtain ⟨h14,hsm⟩ := inner_small ha (hu.mul hv) hauv hl' hf
  obtain ⟨_,_,ha1,_⟩ := ha.dec
  have ha0 : 0 < a := by omega
  have huv0 : 0 < u*v := Nat.mul_pos (by omega) (by omega)
  have ha' := ha.complexity_le
  have huv' := (hu.mul hv).complexity_le
  have hw' := hw.complexity_le
  have hy' : (a+u*v)*w=y := by rw [hq,hval]
  have hopt := ((Reachable.complexity hx).add
    (((Reachable.complexity ha0).add (Reachable.complexity huv0)).mul
      (Reachable.complexity (show 0 < w by omega)))).complexity_le
  rw [hy'] at hopt
  have hmul : complexity u + complexity v = complexity (u*v) := by
    have h1 := hu.complexity_le
    have h2 := hv.complexity_le
    have h3 := ((Reachable.complexity (show 0 < u by omega)).mul
      (Reachable.complexity (show 0 < v by omega))).complexity_le
    omega
  by_contra! hshort
  have hinner : 100*(x+y) ≤ 103*((u*v)*w) := by
    rw [← hy']
    exact offset_pair hx ha0 hw2 hl' (by rwa [hy']) hsm
  have hbound := offset_limit (by omega : 130 < n) he hinner ((hu.mul hv).mul hw)
    hz3 (a:=complexity x + complexity a) (by omega)
  obtain ⟨h147,h149,hoff⟩ := cost_one_of_pair hn hx ha0 hbound
  have hn' : 142 < n := by
    by_contra! hn'
    have hn141 : n=141 := by omega
    obtain ⟨hx1,ha1'⟩ := hoff (by omega)
    have hdivz : z ∣ 2^n-1 := ⟨x+y,by rw [← he,Nat.add_sub_cancel,mul_comm]⟩
    have hz4 := ((factor_loss (Reachable.complexity (by omega : 0 < z)) ho hdivz
      (by omega)).2.2 hz).2.1
    have hzres := factor_residue ho hdivz
    have ha2 : 1 ≤ b := by obtain ⟨_,_,_,hlb⟩ := ha.dec; omega
    have hx2 : 1 ≤ complexity x := by
      obtain ⟨_,_,_,hlx⟩ := (Reachable.complexity hx).dec
      omega
    have h11 := Nat.le_sqrt.mpr (show 11*11 ≤ n by omega)
    have hcc : i+k+e+complexity z ≤ 268 := by omega
    rw [← hy',hx1,ha1'] at he hinner
    rw [hn141] at he
    exact stop141 (hu.mul hv) hw he hinner hzres hz3 hz4 hcc
  have hh := hB n x a (u*v) w z hn' hne h147 h149 ho hz hx ha0 hoff hl' hw2 hsm (by omega)
    ⟨u,v,hu2,huv,rfl,hmul⟩ (by rwa [show complexity a+complexity (u*v)=b+(i+k) by omega])
  dsimp only at hh
  rw [hy'] at hh
  exact (not_le.mpr hshort) (hh he hs hg hbound (by omega) hnc hc hm)

-- First discharge the boundary range. If there were no optimal ternary
-- shift, decomposition of the two multiplicands must expose an inner sum.
theorem main : H1 → H2 → OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1.H1 := by
  intro hA hB n x u v z hn ho hx hu huv hd hz he hs hg
  dsimp only
  intro ha hm
  have hu' := Reachable.complexity (show 0 < u by omega)
  have hv' := Reachable.complexity (show 0 < v by omega)
  have hx' := Reachable.complexity hx
  have hy : 0 < u*v := Nat.mul_pos (by omega) (by omega)
  have hr := hx'.add (hu'.mul hv')
  rw [Nat.add_assoc (complexity x) (complexity u) (complexity v)] at ha hm hg ⊢
  obtain ⟨hD,hN⟩ := optimal_factors (by omega) (by omega) hr hm ha
  have hmin : ∀ i j : ℕ, 0 < i → 0 < j → i+j=(x+u*v)*z →
      complexity ((x+u*v)*z) < complexity i + complexity j := by
    rw [hN]
    exact ha
  by_cases hbase : n ≤ 140 ∨ n=145
  · exact finite_range hn ho hbase
      (joint hd hz (by omega) ho he hr (Reachable.complexity (by omega : 0 < z)))
  have hn' : 140 < n := by omega
  have hne : n ≠ 145 := by omega
  rw [← hD] at hg hN ⊢
  by_contra! hshort
  have hdivz : z ∣ 2^n-1 := ⟨x+u*v,by rw [← he,Nat.add_sub_cancel,mul_comm]⟩
  have hz3 := ((factor_loss (Reachable.complexity (by omega : 0 < z)) ho hdivz
    (by omega)).2.2 hz).1
  have h100 := hundred hx hd (by decide) hs
  have hbound := offset_limit hn he (by omega : 100*(x+u*v) ≤ 103*(u*v))
    (hu'.mul hv') hz3 (a:=complexity x) (by omega)
  have hnone (t : ℕ) (ht : 18 ≤ t) (hdiv : 3^t ∣ u*v)
      (hx10 : x^10 < 2^t) (hb : 2^n ≤ 2^(15*t)*z^2) :
      complexity (x+u*v) ≠ complexity x +
        (3*t + (if (x+u*v)/3^t=1 then 0 else complexity ((x+u*v)/3^t))) := by
    intro hcut
    exact (not_le.mpr hshort)
      (use_digits hA hn' hne ho hz hx hy he hs hg hN hmin hbound ht hdiv hx10 hb hcut)
  rcases split_with_cost hu' hv' hu (hu.trans huv) with
    ⟨r,t,w,e,heq,hc,hw,hpow⟩ | ⟨s,f,w,j,l,e,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  · obtain ⟨ht,hx10,hch⟩ :=
      sharp_charge hx' hd hs (by rwa [← hD]) heq hc hpow
    have hdiv : 3^t ∣ u*v := by
      rw [← heq]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    have hb := height (by omega : 0 < z) ht hy he hx10 heq (by omega : e ≤ 22*t) hpow
    apply hnone t ht hdiv hx10 hb
    have hq := shift_cost hx' ht hy hx10 hD heq hc hw
    dsimp only at hq
    exact hD.trans (congrArg (complexity x + ·) hq)
  · exact (not_le.mpr hshort)
      (use_nested hB hn' hne ho hz hx he hs hg hD hN hmin hz3 hnone h1 h2 h3 h4 h5 h6 h7 h8 h9)

end OMA.R_Mathoverflow75792_complexity_two_pow_R3_H2_R1_H1_R1
