import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1_H2_R2

-- Reduction mo-181683.R1.H2.R1.H3.R1.H2.R2.H1.R1 of step mo-181683.R1.H2.R1.H3.R1.H2.R2.H1
-- Credit: @minimumnz

/-!
For the positive sign in the square test for MO 181683, a solution
forces 3 ∣ x. The two neighbours of t split x as coprime factors m,n
with m² ∣ t-1 and n² ∣ t+1. Neither factor can be a unit.

The size constraint is quantitative. Each fourth power divides a
positive error 2x⁴-(t±1)² bounded above by (2u+3)x², so both fourth
powers must be at least x²/(2u+3). This removes unbalanced splits.

The two cases locate the factor 3 on opposite sides. For fixed
m,n, solve n²q-m²p=2. Coprimality fixes p modulo n². Hence t
is fixed modulo x², and its window has width only x²/6. The
remaining square and divisibility tests are still open.
-/

namespace OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2_H1_R1



/-- Split a square across coprime factors, keeping the two parts coprime. -/
theorem split_square {x a b : ℤ} (h : IsCoprime a b) (d : x^2 ∣ a*b) :
    ∃ m n : ℤ, x = m*n ∧ IsCoprime m n ∧ m^2 ∣ a ∧ n^2 ∣ b := by
  obtain ⟨m,n,ma,nb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (dvd_trans (dvd_pow_self x (by decide : 2 ≠ 0)) d)
  have mb := h.of_isCoprime_of_dvd_left ma
  have na := h.symm.of_isCoprime_of_dvd_left nb
  rw [mul_pow] at d
  exact ⟨m,n,rfl,mb.of_isCoprime_of_dvd_right nb,
    mb.pow_left.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) d),
    na.pow_left.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left _ _) d)⟩

/-- Halve the neighbour divisible by two but not four. -/
theorem neighbours {x t : ℤ} (hd : 2*x^2 ∣ t^2-1) :
    ∃ m n : ℤ, x = m*n ∧ IsCoprime m n ∧ m^2 ∣ t-1 ∧ n^2 ∣ t+1 := by
  obtain ⟨a,ha⟩ := hd
  have ht : 2 ∣ t^2-1 := ⟨x^2*a,by rw [ha]; ring⟩
  have odd : t%2 = 1 := by
    rw [sq] at ht
    have h0 := Int.emod_eq_zero_of_dvd ht
    rw [Int.sub_emod,Int.mul_emod] at h0
    by_contra h
    rw [show t%2 = 0 by omega] at h0
    norm_num at h0
  rcases (show (∃ k, t = 4*k+1) ∨ (∃ k, t = 4*k-1) by
    by_cases b : t%4 = 1
    · exact Or.inl ⟨t/4,by omega⟩
    · exact Or.inr ⟨t/4+1,by omega⟩) with ⟨k,rfl⟩|⟨k,rfl⟩
  · have h : IsCoprime (4*k) (2*k+1) := ⟨k,1-2*k,by ring⟩
    have d : x^2 ∣ 4*k*(2*k+1) := by
      refine ⟨a,?_⟩
      apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      linear_combination ha
    obtain ⟨m,n,e,c,f,g⟩ := split_square h d
    exact ⟨m,n,e,c,by simpa using f, dvd_trans g ⟨2,by ring⟩⟩
  · have h : IsCoprime (2*k-1) (4*k) := ⟨-(2*k+1),k,by ring⟩
    have d : x^2 ∣ (2*k-1)*(4*k) := by
      refine ⟨a,?_⟩
      apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      linear_combination ha
    obtain ⟨m,n,e,c,f,g⟩ := split_square h d
    exact ⟨m,n,e,c,dvd_trans f ⟨2,by ring⟩,by simpa using g⟩


/-- A fourth-power divisibility bound for each factor of x from the split. -/
theorem gap {x t u m z : ℤ} (lo : 4*x^2 < 3*t) (ht : 2*t < 3*x^2)
    (hu : 3 ≤ u) (hs : 16*u < x^2) (et : t^2-1 = 2*x^2*(x^2-u))
    (hm : m ∣ x) (hz : m^2 ∣ z) (hn : z = t-1 ∨ z = t+1) :
    m^4 ≤ 2*x^4-z^2 ∧ 2*x^4-z^2 ≤ (2*u+3)*x^2 := by
  have dx : m^4 ∣ 2*x^4-z^2 := by
    apply dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hm 4) _)
    simpa [← pow_mul] using pow_dvd_pow_of_dvd hz 2
  have up : 3*x^2 ≤ u*x^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg x)
  have big : 48 ≤ x^2 := by omega
  have pos : 0 < 2*x^4-z^2 ∧ 2*x^4-z^2 ≤ (2*u+3)*x^2 := by
    rcases hn with rfl|rfl <;> constructor <;> linarith only [up,big,ht,et,lo]
  exact ⟨Int.le_of_dvd pos.1 dx,pos.2⟩



/-- Each factor is nontrivial, and neither factor can be too small
compared to x. -/
theorem balance {x m n u : ℤ} (hx : 0 < x) (e : x = m*n)
    (hu : 3 ≤ u) (hs : 16*u < x^2)
    (hg : m^4 ≤ (2*u+3)*x^2) :
    4 ≤ n^2 ∧ x^2 ≤ (2*u+3)*n^4 := by
  have mp : 0 < m^2 := sq_pos_of_ne_zero (by intro f; rw [f,zero_mul] at e; omega)
  have w : m^2 ≤ (2*u+3)*n^2 := by
    apply le_of_mul_le_mul_left _ mp
    rw [e] at hg
    linarith only [hg]
  have fin : x^2 ≤ (2*u+3)*n^4 := by
    rw [e]
    linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg n)]
  refine ⟨?_,fin⟩
  by_contra! bad
  have l : -1 ≤ n := by
    by_contra! h
    have h2 : n ≤ -2 := by omega
    nlinarith only [h2,bad]
  have r : n ≤ 1 := by
    by_contra! h
    have h2 : 2 ≤ n := by omega
    nlinarith only [h2,bad]
  interval_cases n <;> norm_num at fin <;> omega

/-- The small cofactor u forces a balanced coprime factorization of x. -/
theorem obstruction {x t u : ℤ} (hx : 0 < x) (lo : 4*x^2 < 3*t) (ht : 2*t < 3*x^2)
    (hu : 3 ≤ u) (hs : 16*u < x^2) (et : t^2-1 = 2*x^2*(x^2-u)) :
    ∃ m n : ℤ, x = m*n ∧ IsCoprime m n ∧ m^2 ∣ t-1 ∧ n^2 ∣ t+1 ∧
      4 ≤ m^2 ∧ 4 ≤ n^2 ∧ x^2 ≤ (2*u+3)*m^4 ∧ x^2 ≤ (2*u+3)*n^4 := by
  obtain ⟨m,n,e,co,f,g⟩ := neighbours (show 2*x^2 ∣ t^2-1 from ⟨_,et⟩)
  have r := gap lo ht hu hs et (show m ∣ x from ⟨n,e⟩) f (Or.inl rfl)
  have s := gap lo ht hu hs et (show n ∣ x from ⟨m,e.trans (mul_comm _ _)⟩) g (Or.inr rfl)
  have b := balance hx e hu hs (r.1.trans r.2)
  have a := balance hx (e.trans (mul_comm _ _)) hu hs (s.1.trans s.2)
  exact ⟨m,n,e,co,f,g,a.1,b.1,a.2,b.2⟩


/- The recovered coordinates c=y-hx and u=hk force x to vanish mod 3. -/
set_option maxHeartbeats 1500000 in
theorem force_three (x y h k : ℤ)
    (eq : h*k*(x^2+y^2) = x^4+1)
    (hc : (y-h*x)^2-x^2 = h^2*(h*k)) : (3:ℤ) ∣ x := by
  have table : ∀ X Y H K : ZMod 3, H*K*(X^2+Y^2) = X^4+1 →
      (Y-H*X)^2-X^2 = H^2*(H*K) → X = 0 := by decide
  have p := congrArg (fun z : ℤ => (z : ZMod 3)) eq
  have q := congrArg (fun z : ℤ => (z : ZMod 3)) hc
  push_cast at p q
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp (table x y h k p q)

/-- Recover just the equations needed for the residue test. -/
theorem recover_three (x t y a u : ℤ) (ap : 0 < a)
    (hu : u=x^2-a) (et : t^2-1 = 2*x^2*a)
    (he : u*(x^2+y^2) = x^4+1)
    (da : a ∣ x*y-t) (db : x*y-t ∣ u*a) : (3:ℤ) ∣ x := by
  obtain ⟨h,hb⟩ := da
  obtain ⟨k,hk⟩ := db
  have uk : u = h*k := by
    apply mul_left_cancel₀ ap.ne'
    rw [hb] at hk
    linarith only [hk]
  apply force_three x y h k
  · rw [← uk]; exact he
  · rw [← uk]
    apply mul_left_cancel₀ ap.ne'
    rw [hu] at he ⊢
    rw [show t = x*y-a*h by omega] at et
    linear_combination et - he


def H1 : Prop := ∀ m n p q a : ℤ, 3 ∣ m → IsCoprime m n →
    4 ≤ m^2 → 4 ≤ n^2 → n^2*q-m^2*p = 2 → p*q = 2*a →
    let x := m*n
    let t := m^2*p+1
    let u := x^2-a
    0 < x → 4*x^2 < 3*t → 2*t < 3*x^2 → 3 ≤ u → 16*u < x^2 →
    x^2 ≤ (2*u+3)*m^4 → x^2 ≤ (2*u+3)*n^4 →
    ¬ ∃ y : ℤ, 4*x < y ∧ u*(x^2+y^2) = x^4+1 ∧
      a ∣ x*y-t ∧ x*y-t ∣ u*a ∧ 3*a ≤ x*y-t ∧
      (x*y-t)^2 < 17*u*a^2 ∧ (x*y-t)^2*u < x^2*a^2

def H2 : Prop := ∀ m n p q a : ℤ, 3 ∣ n → IsCoprime m n →
    4 ≤ m^2 → 4 ≤ n^2 → n^2*q-m^2*p = 2 → p*q = 2*a →
    let x := m*n
    let t := m^2*p+1
    let u := x^2-a
    0 < x → 4*x^2 < 3*t → 2*t < 3*x^2 → 3 ≤ u → 16*u < x^2 →
    x^2 ≤ (2*u+3)*m^4 → x^2 ≤ (2*u+3)*n^4 →
    ¬ ∃ y : ℤ, 4*x < y ∧ u*(x^2+y^2) = x^4+1 ∧
      a ∣ x*y-t ∧ x*y-t ∣ u*a ∧ 3*a ≤ x*y-t ∧
      (x*y-t)^2 < 17*u*a^2 ∧ (x*y-t)^2*u < x^2*a^2

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2.H1 := by
  intro left right x t hx lo hi hd a u hu hs
  rintro ⟨y,hy,he,da,db,lb,ub,last⟩
  have ua : u = x^2-a := rfl
  have ap : 0 < a := by omega
  have et : t^2-1 = 2*x^2*a := (Int.mul_ediv_cancel' hd).symm
  have h3 := recover_three x t y a u ap ua et he da db
  have hu3 : 3 ≤ u := by
    apply le_of_mul_le_mul_right _ ap
    exact le_trans lb (Int.le_of_dvd (by positivity) db)
  have ea : t^2-1 = 2*x^2*(x^2-u) := by rw [ua,sub_sub_cancel,et]
  obtain ⟨m,n,e,c,⟨p,fp⟩,⟨q,fq⟩,bm,bn,gm,gn⟩ := obstruction hx lo hi hu3 hs ea
  have rel : n^2*q-m^2*p = 2 := by omega
  have prod : p*q = 2*a := by
    apply mul_left_cancel₀ (show x^2 ≠ 0 by positivity)
    calc
      x^2 * (p*q) = (t-1)*(t+1) := by rw [fp,fq,e]; ring
      _ = x^2 * (2*a) := by linear_combination et
  have tf : m^2*p+1=t := by omega
  rw [e] at h3
  have tri : Prime (3:ℤ) := by rw [Int.prime_iff_natAbs_prime]; norm_num
  rcases tri.dvd_or_dvd h3 with l|r
  · have test := left m n p q a l c bm bn rel prod
    dsimp only at test
    rw [← e,tf] at test
    exact test hx lo hi hu3 hs gm gn ⟨y,hy,he,da,db,lb,ub,last⟩
  · have test := right m n p q a r c bm bn rel prod
    dsimp only at test
    rw [← e,tf] at test
    exact test hx lo hi hu3 hs gm gn ⟨y,hy,he,da,db,lb,ub,last⟩

end OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2_H1_R1

