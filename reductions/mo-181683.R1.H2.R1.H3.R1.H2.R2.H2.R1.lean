import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1_H2_R2

-- Reduction mo-181683.R1.H2.R1.H3.R1.H2.R2.H2.R1 of step mo-181683.R1.H2.R1.H3.R1.H2.R2.H2
-- Credit: @minimumnz

/-!
# A short Pell orbit for the negative square test of MO 181683

Fix u. A counterexample gives t²−2uy² = 1 with 24 ∣ u. The point is
to limit the exponent in this new Pell equation, with radicand 2u.
The height bound excludes powers from the fourth on. For the cube
of (p,q) the congruence y ∣ h²−1+hut gives a small integer j via

  j(4p²−1) = 8q²(h²−1)+6ph.

Then h ∣ 8q²+3j, j ≤ 21 and the height forces q ≤ 6. Checking a
discriminant over the resulting finite list rules out the cube.

Only the fundamental solution and its square remain. For each of
these two possibilities, h is unique by the disjoint fourth-power
windows and x is unique by the norm equation and x² > u. In the
square case one can instead enumerate by q. It determines h, then
u divides the positive product in doubled_divisors.

The proof builds on the nonminimal branch and the square test in
the parent reductions. It does not settle the two residual cases.
-/

namespace OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2_H2_R1

/- A finite divisor and square test for the cubic Pell power. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem cube_table :
    (List.range 7).all (fun q => (List.range 22).all (fun j =>
      (List.range (8*q^2+3*j+1)).all (fun h => decide (
        0 < q → 0 < j → 3 ≤ h → 8*q^3 < 5*(h+6) → (8*q^2+3*j)%h = 0 →
        let D := 9*h^2+4*j*(8*q^2*(h^2-1)+j)
        D.sqrt^2 = D → (D.sqrt+3*h)%(4*j) ≠ 0)))) = true := by
  decide +kernel

theorem from_table (q j h v : ℕ)
    (hq : 0 < q) (q6 : q ≤ 6) (hj : 0 < j) (j21 : j ≤ 21) (hh : 3 ≤ h)
    (small : 8*q^3 < 5*(h+6)) (hd : h ∣ 8*q^2+3*j)
    (root : v^2 = 9*h^2+4*j*(8*q^2*(h^2-1)+j))
    (rem : 4*j ∣ v+3*h) : False := by
  have hb := Nat.le_of_dvd (show 0 < 8*q^2+3*j by positivity) hd
  have a := List.all_eq_true.mp cube_table q (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a j (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b h (List.mem_range.mpr (by omega))
  have d := of_decide_eq_true c hq hj hh small (Nat.mod_eq_zero_of_dvd hd)
  dsimp only at d
  rw [← root, Nat.sqrt_eq'] at d
  exact d rfl (Nat.mod_eq_zero_of_dvd rem)

theorem cube_end (q j h p : ℤ) (hq : 0 < q) (q6 : q ≤ 6)
    (hj : 0 < j) (j21 : j ≤ 21) (hh : 3 ≤ h) (hp : 0 < p)
    (small : 8*q^3 < 5*(h+6)) (hd : h ∣ 8*q^2+3*j)
    (eq : j*(4*p^2-1) = 8*q^2*(h^2-1)+6*p*h) : False := by
  have h0 : 0 < h := by omega
  let v := 4*j*p-3*h
  have h1 : 0 < h^2-1 := by nlinarith
  have vp : 0 < v := by
    apply pos_of_mul_pos_left _ hp.le
    unfold v
    linarith only [eq, hj, show 0 < h by omega, show 0 < p*h by positivity,
      show 0 < 8*q^2*(h^2-1) by positivity]
  have root : v^2 = 9*h^2+4*j*(8*q^2*(h^2-1)+j) := by
    unfold v
    linear_combination 4*j*eq
  have rem : 4*j ∣ v+3*h := ⟨p, by unfold v; ring⟩
  clear_value v
  lift q to ℕ using hq.le
  lift j to ℕ using hj.le
  lift h to ℕ using (by omega)
  lift v to ℕ using vp.le
  apply from_table q j h v
  · exact_mod_cast hq
  · exact_mod_cast q6
  · exact_mod_cast hj
  · exact_mod_cast j21
  · exact_mod_cast hh
  · exact_mod_cast small
  · exact_mod_cast hd
  · have h2 : 1 ≤ h^2 := by
      have : 3 ≤ h := by exact_mod_cast hh
      nlinarith
    rw [show (h:ℤ)^2-1 = ((h^2-1:ℕ) : ℤ) by rw [Nat.cast_sub h2]; push_cast; ring] at root
    exact_mod_cast root
  · exact_mod_cast rem

/-- The factor of the third Pell power bounds the second coordinate of the base. -/
theorem cube_small (h u q : ℤ) (hh : 3 ≤ h) (hu : 0 < u) (hs : h^2 < 17*u)
    (hq : 0 < q) (roof : (q*(8*u*q^2+3))^2 < (h+2)^4*u) :
    8*q^3 < 5*(h+6) := by
  have h0 : 0 < h := by omega
  have big : (8*q^3)^2*u < (h+2)^4 := by
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [roof, show 0 < u*q^4 by positivity, show 0 < q^2 by positivity]
  have bound : ((8*q^3)*h)^2 < (5*(h+2)^2)^2 := by
    linarith only [mul_lt_mul_of_pos_left hs (show 0 < (8*q^3)^2 by positivity),
      big, show 0 < (h+2)^4 by positivity]
  have free : 8*q^3*h < 5*(h+2)^2 := by
    by_contra! hbad
    linarith only [bound, pow_le_pow_left₀ (show 0 ≤ 5*(h+2)^2 by positivity) hbad 2]
  apply lt_of_mul_lt_mul_right _ h0.le
  linarith only [hh,free]

theorem cube_q_six (h q j : ℤ) (hq : 0 < q) (hj : 0 < j)
    (j21 : j ≤ 21) (hd : h ∣ 8*q^2+3*j) (small : 8*q^3 < 5*(h+6)) :
    q ≤ 6 := by
  have hb := Int.le_of_dvd (show 0 < 8*q^2+3*j by positivity) hd
  by_contra! hbad
  have a : 7 ≤ q := by omega
  have b : 49 ≤ q^2 := by nlinarith
  linarith only [j21,hb,small,b,mul_le_mul_of_nonneg_right a (sq_nonneg q)]

/- For a cubic Pell power, 4p²−1 divides the second coordinate.
The congruence modulo that coordinate bounds a new integral quotient j. -/
set_option maxHeartbeats 800000 in
theorem cube_quotient (h u p q : ℤ) (hh : 3 ≤ h) (hu : 0 < u) (hd : h ∣ u)
    (hs : h^2 < 17*u) (hp : 1 < p) (hq : 0 < q) (pell : p^2 = 2*u*q^2+1)
    (div : q*(4*p^2-1) ∣ h^2-1+h*u*(p*(4*p^2-3))) :
    ∃ j : ℤ, 0 < j ∧ j ≤ 21 ∧ h ∣ 8*q^2+3*j ∧
      j*(4*p^2-1) = 8*q^2*(h^2-1)+6*p*h := by
  have hp2 : 4 ≤ p^2 := by nlinarith
  have fact : 4*p^2-1 = 8*u*q^2+3 := by linarith
  have cut := dvd_trans (dvd_mul_left (4*p^2-1) q) div
  have cut' : 4*p^2-1 ∣ h^2-1-2*p*h*u := by
    obtain ⟨a,ha⟩ := cut
    exact ⟨a-h*u*p, by linarith only [ha]⟩
  obtain ⟨b,hb⟩ := cut'
  let j := 8*q^2*b+2*p*h
  have eq : j*(4*p^2-1) = 8*q^2*(h^2-1)+6*p*h := by
    unfold j
    linear_combination -8*q^2*hb + 2*p*h*fact
  have h0 : 0 < h := by omega
  have p0 : 0 < p := by omega
  have jp : 0 < j := by
    apply pos_of_mul_pos_left _ (show 0 ≤ 4*p^2-1 by omega)
    rw [eq]
    have : 0 < h^2-1 := by nlinarith
    positivity
  have ub : h < 3*p := by
    have q1 : 1 ≤ q^2 := by nlinarith
    have pu : 2*u ≤ p^2 := by linarith only [pell, mul_le_mul_of_nonneg_left q1 hu.le]
    nlinarith only [pu, hs, hu, h0, p0]
  have js : j < 22 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 4*p^2-1 by omega)
    linarith only [eq, fact, hp2, mul_lt_mul_of_pos_right ub p0,
      mul_lt_mul_of_pos_left hs (show 0 < q^2 by positivity),sq_nonneg q]
  obtain ⟨k,hk⟩ := hd
  refine ⟨j, jp, by omega, ⟨8*q^2*h+6*p-8*k*q^2*j, ?_⟩, eq⟩
  rw [fact,hk] at eq
  linarith only [eq]

open Pell

/-- The fourth Pell power already has second coordinate squared at least 64D³. -/
theorem pell_fourth {D : ℤ} (hD : 0 < D) (a : Solution₁ D)
    (hp : 0 < a.x) (hq : 0 < a.y) : 64*D^3 ≤ (a^4).y^2 := by
  have base := a.prop
  have four : (a^4).y = 4*a.x*a.y*(2*D*a.y^2+1) := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, pow_two]
    simp only [Solution₁.y_mul, Solution₁.x_mul]
    linear_combination 4*a.x*a.y*base
  have q1 : 1 ≤ a.y := by omega
  have q2 : 1 ≤ a.y^2 := by nlinarith
  have dp : D ≤ a.x^2 := by linarith only [base, mul_le_mul_of_nonneg_left q2 hD.le]
  have lo : 8*D*a.x ≤ (a^4).y := by
    rw [four]
    have qbig : 2*D ≤ 2*D*a.y^2+1 := by linarith only [mul_le_mul_of_nonneg_left q2 hD.le]
    have prod := mul_le_mul q1 qbig (by positivity) hq.le
    linarith only [mul_le_mul_of_nonneg_left prod hp.le]
  linarith only [pow_le_pow_left₀ (show 0 ≤ 8*D*a.x by positivity) lo 2,
    mul_le_mul_of_nonneg_left dp (sq_nonneg D)]

/-- Any positive solution below the fourth-power threshold is one of three
explicit expressions in the fundamental unit. -/
theorem short_pell_orbit {D x y : ℤ} (hD : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (eq : x^2-D*y^2 = 1) (bound : y^2 < 64*D^3) :
    ∃ a : Solution₁ D, IsFundamental a ∧
      ((x = a.x ∧ y = a.y) ∨
       (x = 2*a.x^2-1 ∧ y = 2*a.x*a.y) ∨
       (x = a.x*(4*a.x^2-3) ∧ y = a.y*(4*a.x^2-1))) := by
  have ns := (Pell.exists_iff_not_isSquare hD).mp ⟨x,y,eq,hy.ne'⟩
  obtain ⟨a,f⟩ := IsFundamental.exists_of_not_isSquare hD ns
  let b := Solution₁.mk x y eq
  obtain ⟨n,hn⟩ := f.eq_pow_of_nonneg (a:=b) hx hy.le
  have hnx : x = (a^n).x := congrArg Solution₁.x hn
  have hny : y = (a^n).y := congrArg Solution₁.y hn
  have nlt : n < 4 := by
    by_contra! hn4
    have le : (a^4).y ≤ y := by
      rw [hny]
      have m := f.y_strictMono.monotone (show ((4 : ℕ) : ℤ) ≤ (n:ℤ) by omega)
      simpa only [zpow_natCast] using m
    have pos : 0 < (a^4).y := Solution₁.y_pow_succ_pos f.x_pos f.2.1 3
    exact (not_le.mpr bound) ((pell_fourth hD a f.x_pos f.2.1).trans
      (pow_le_pow_left₀ pos.le le 2))
  have base := a.prop
  refine ⟨a,f,?_⟩
  interval_cases n
  · simp only [pow_zero,Solution₁.y_one] at hny
    omega
  · left
    simpa only [pow_one] using And.intro hnx hny
  · right; left
    rw [hnx,hny,pow_two]
    simp only [Solution₁.y_mul,Solution₁.x_mul]
    constructor
    · linarith only [base]
    · ring
  · right; right
    rw [hnx,hny,show (3:ℕ) = 2+1 by decide,pow_succ,pow_two]
    simp only [Solution₁.y_mul,Solution₁.x_mul]
    constructor
    · linear_combination -3*a.x*base
    · linear_combination -a.y*base

/-- The cubic power cannot obey the cofactor bounds and congruence,
even if the base is not fundamental. -/
theorem no_cube {u h p q : ℤ} (hu : 0 < u) (hh : 3 ≤ h) (hd : h ∣ u)
    (hs : h^2 < 17*u) (hp : 1 < p) (hq : 0 < q) (pell : p^2 = 2*u*q^2+1)
    (roof : (q*(4*p^2-1))^2 < (h+2)^4*u)
    (div : q*(4*p^2-1) ∣ h^2-1+h*u*(p*(4*p^2-3))) : False := by
  obtain ⟨j,jp,js,rem,eq⟩ := cube_quotient h u p q hh hu hd hs hp hq pell div
  rw [show 4*p^2-1 = 8*u*q^2+3 by linarith only [pell]] at roof
  have sm := cube_small h u q hh hu hs hq roof
  have q6 := cube_q_six h q j hq jp js rem sm
  exact cube_end q j h p hq q6 jp js hh (by omega) sm rem eq

/-- A positive Pell solution satisfying the cofactor restrictions
is the fundamental unit or its square. -/
theorem only_two {t u y h : ℤ} (ht : 0 < t) (hy : 0 < y)
    (hu : 0 < u) (hh : 3 ≤ h) (hd : h ∣ u) (hs : h^2 < 17*u)
    (pell : t^2-2*u*y^2 = 1)
    (roof : y^2 < (h+2)^4*u ∧ y^2 < 64*(2*u)^3)
    (div : y ∣ h^2-1+h*u*t) :
    ∃ a : Pell.Solution₁ (2*u), Pell.IsFundamental a ∧
      ((t = a.x ∧ y = a.y) ∨ (t = 2*a.x^2-1 ∧ y = 2*a.x*a.y)) := by
  obtain ⟨a,f,one|two|⟨et,ey⟩⟩ :=
    short_pell_orbit (by positivity) ht hy pell roof.2
  · exact ⟨a,f,Or.inl one⟩
  · exact ⟨a,f,Or.inr two⟩
  · rw [et,ey] at div
    rw [ey] at roof
    exact (no_cube hu hh hd hs f.1 f.2.1 (by linarith only [a.prop]) roof.1 div).elim

/-- A second Pell equation and a congruence in its second coordinate. -/
theorem pell_transfer {x t u y h : ℤ} (ha : 0 < x^2-u)
    (ht : t^2+1 = 2*x^2*(x^2-u)) (hy : u*(x^2+y^2) = x^4-1)
    (hs : x*y-t = h*(x^2-u)) :
    t^2-2*u*y^2 = 1 ∧ y ∣ h^2-1+h*u*t := by
  have norm : t^2-2*u*y^2 = 1 := by linarith only [ht,hy]
  have rel : x^2+h*t = y*(y-h*x) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination -ht + hy - (x*y+t)*hs
  refine ⟨norm, u*y - 2*h^2*u*y - (y-h*x)*(x^2-h*t-u), ?_⟩
  linear_combination -hy - h^2*norm - (x^2-h*t-u)*rel

/-- The search window in the cofactor forces a strict upper bound
on the height of the new Pell solution. -/
theorem pell_roof {x t u y h : ℤ} (hx : 0 < x) (hy : 0 < y)
    (ht : 2*t < 3*x^2) (hu : 0 < u) (hh : 3 ≤ h) (hd : h ∣ u)
    (hs : h^2 < 17*u) (eq : u*(x^2+y^2) = x^4-1)
    (he : x*y-t = h*(x^2-u)) :
    y^2 < (h+2)^4*u ∧ y^2 < 64*(2*u)^3 := by
  have h0 : 0 < h := by omega
  have lim : 2*y < (2*h+3)*x := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [he, ht, mul_pos h0 hu]
  have yb := pow_le_pow_left₀ (show 0 ≤ 2*y by positivity) lim.le 2
  have xb : x^2 < (h+2)^2*u := by
    have big : 1 ≤ u*x^2 := by
      have : 0 < u*x^2 := by positivity
      omega
    apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
    linarith only [eq,big, mul_le_mul_of_nonneg_left yb hu.le,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ u*x^2 by positivity)]
  have small : y^2 < (h+2)^4*u := by
    have yx : y < (h+2)*x := by linarith only [lim,hx]
    linarith only [pow_le_pow_left₀ hy.le yx.le 2,
      mul_lt_mul_of_pos_left xb (show 0 < (h+2)^2 by positivity)]
  have le := Int.le_of_dvd hu hd
  have lim2 : (h+2)^2 ≤ 22*u := by rw [add_sq]; norm_num; omega
  refine ⟨small, ?_⟩
  linarith only [small,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) lim2 2) hu.le,
    show 0 < u^3 by positivity]

/-- In particular at most one h fits a given y and u. -/
theorem pell_floor {x t u y h : ℤ} (hx : 0 < x) (hu : 0 < u) (hh : 3 ≤ h)
    (ht : 4*x^2 < 3*t) (hs : h^2*u < x^2)
    (eq : u*(x^2+y^2) = x^4-1) (he : x*y-t = h*(x^2-u)) :
    ((h+1)^4+(h+1)^2)*u < y^2 := by
  have h0 : 0 < h := by omega
  have lim : (h+1)*x < y := by
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [he, ht, hs, mul_le_mul_of_nonneg_right hh (show 0 ≤ h*u by positivity)]
  have yb := pow_le_pow_left₀ (show 0 ≤ (h+1)*x by positivity) lim.le 2
  have xb : ((h+1)^2+1)*u < x^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
    linarith only [eq, mul_le_mul_of_nonneg_left yb hu.le]
  linarith only [yb,mul_lt_mul_of_pos_left xb (show 0 < (h+1)^2 by positivity)]

/-- In the doubled case the fundamental y-coordinate q determines h
without knowing the cofactor. -/
theorem doubled_window {q u h y : ℤ} (hu : 4 ≤ u) (hh : 3 ≤ h)
    (lo : ((h+1)^4+(h+1)^2)*u < y^2) (hi : y^2 < (h+2)^4*u)
    (ey : y^2 = 8*u*q^4+4*q^2) :
    (h+1)^4 < 8*q^4 ∧ 8*q^4 < (h+2)^4 := by
  have up : 0 < u := by omega
  have ub : 8*q^4 < (h+2)^4 := by
    apply lt_of_mul_lt_mul_right _ up.le
    linarith only [ey,hi,sq_nonneg q]
  have gap : 2*q^2 < (h+2)^2 := by
    by_contra! c
    linarith only [pow_le_pow_left₀ (sq_nonneg _) c 2,ub,sq_nonneg (q^2)]
  refine ⟨?_,ub⟩
  apply lt_of_mul_lt_mul_right _ up.le
  have hf : (h+2)^2 ≤ 2*(h+1)^2 := by nlinarith only [hh]
  linarith only [hf,lo,ey,gap,mul_le_mul_of_nonneg_right hu (sq_nonneg (h+1))]

/- Only the two norm equations are needed for the cofactor test. -/
set_option maxHeartbeats 2000000 in
theorem cofactor_mod {x t u y : ℤ} (ht : t^2+1 = 2*x^2*(x^2-u))
    (he : u*(x^2+y^2) = x^4-1) : 24 ∣ u := by
  have three : (3:ℤ) ∣ u := by
    have law : ∀ X T U Y : ZMod 3, T^2+1 = 2*X^2*(X^2-U) →
        U*(X^2+Y^2) = X^4-1 → U = 0 := by decide
    have a := congrArg (fun z : ℤ => (z : ZMod 3)) ht
    have b := congrArg (fun z : ℤ => (z : ZMod 3)) he
    push_cast at a b
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp (law x t u y a b)
  have odd : ¬ (2:ℤ) ∣ x := by
    rintro ⟨r,hr⟩
    rw [hr] at ht
    have law : ∀ T R U : ZMod 4, T^2+1 ≠ 2*(2*R)^2*((2*R)^2-U) := by decide
    have a := congrArg (fun z : ℤ => (z : ZMod 4)) ht
    push_cast at a
    exact law t r u a
  have eight : (8:ℤ) ∣ u := by
    have law : ∀ X Y U : ZMod 16, 8*X ≠ 0 → U*(X^2+Y^2) = X^4-1 → 2*U = 0 := by
      decide +kernel
    have ne : (8:ZMod 16)*(x:ZMod 16) ≠ 0 := by
      intro hz
      have l : (16:ℤ) ∣ 8*x := (ZMod.intCast_zmod_eq_zero_iff_dvd (8*x) 16).mp
        (by push_cast; exact hz)
      omega
    have a := congrArg (fun z : ℤ => (z : ZMod 16)) he
    push_cast at a
    have l : (16:ℤ) ∣ 2*u := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*u) 16).mp
      (by push_cast; exact law x y u ne a)
    omega
  omega

/-- In the doubled case only divisors of an explicit positive product
in q and h can occur as cofactors u. -/
theorem doubled_divisors {x t u y h q : ℤ} (ha : 0 < x^2-u) (hd : h ∣ u)
    (ht : t^2+1 = 2*x^2*(x^2-u)) (hy : u*(x^2+y^2) = x^4-1)
    (hs : x*y-t = h*(x^2-u))
    (et : t = 4*u*q^2+1) (ey : y^2 = 8*u*q^4+4*q^2) :
    h ∣ 16*q^4-1 ∧ u ∣ (4*q^2-(h+1)^2)*(4*q^2+(h-1)^2) := by
  let A := 8*q^4-8*h*q^2+h^2
  let B := 4*q^2-2*h
  let D := h^2+1
  have rel : x^2+h*t = y*(y-h*x) := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination -ht + hy - (x*y+t)*hs
  have base : D*x^2 = B+A*u := by
    unfold D B A
    linear_combination rel - h*hs + ey - 2*h*et
  have res : u ∣ B^2-D^2 := by
    refine ⟨D^2*(x^2+y^2)-A*(D*x^2+B),?_⟩
    linear_combination -D^2*hy - (D*x^2+B)*base
  constructor
  · obtain ⟨k,hk⟩ := dvd_trans hd res
    exact ⟨k + 16*q^2 - 2*h + h^3, by unfold B D at hk; linarith only [hk]⟩
  · convert res using 1
    unfold B D
    ring

def H1 : Prop := ∀ u : ℤ, 24 ≤ u → 24 ∣ u →
    ∀ a : Pell.Solution₁ (2*u), Pell.IsFundamental a →
    let t := a.x
    let y := a.y
    ∀ h : ℤ, 3 ≤ h → h ∣ u → h^2 < 17*u →
    ((h+1)^4+(h+1)^2)*u < y^2 → y^2 < (h+2)^4*u →
    y ∣ h^2-1+h*u*t →
    ¬ ∃ x : ℤ, 0 < x ∧ 4*x < y ∧ 4*x^2 < 3*t ∧ 2*t < 3*x^2 ∧
      16*u < x^2 ∧ h^2*u < x^2 ∧ x*y-t = h*(x^2-u) ∧
      u*(x^2+y^2) = x^4-1 ∧ t^2+1 = 2*x^2*(x^2-u)

def H2 : Prop := ∀ h u : ℤ, 3 ≤ h → 24 ≤ u → 24 ∣ u → h ∣ u → h^2 < 17*u →
    ∀ a : Pell.Solution₁ (2*u), Pell.IsFundamental a →
    let q := a.y
    let t := 2*a.x^2-1
    let y := 2*a.x*q
    (h+1)^4 < 8*q^4 → 8*q^4 < (h+2)^4 → h ∣ 16*q^4-1 →
    u ∣ (4*q^2-(h+1)^2)*(4*q^2+(h-1)^2) →
    ((h+1)^4+(h+1)^2)*u < y^2 → y^2 < (h+2)^4*u →
    y ∣ h^2-1+h*u*t →
    ¬ ∃ x : ℤ, 0 < x ∧ 4*x < y ∧ 4*x^2 < 3*t ∧ 2*t < 3*x^2 ∧
      16*u < x^2 ∧ h^2*u < x^2 ∧ x*y-t = h*(x^2-u) ∧
      u*(x^2+y^2) = x^4-1 ∧ t^2+1 = 2*x^2*(x^2-u)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2.H2 := by
  intro first second x t hx lo hi dv a u hu us
  rintro ⟨y,hy,he,da,db,lb,ub,last⟩
  have tp : 0 < t := by linarith only [lo,sq_nonneg x]
  have yp : 0 < y := by omega
  have ha : x^2-u = a := by unfold u; ring
  have ap : 0 < a := by omega
  have norm : t^2+1 = 2*x^2*(x^2-u) := by
    rw [ha]
    have val : 2*x^2*a = t^2-(-1) := Int.mul_ediv_cancel' dv
    linarith only [val]
  have eq : u*(x^2+y^2) = x^4-1 := by linarith only [he]
  obtain ⟨h,hb⟩ := da
  obtain ⟨k,hk⟩ := db
  have hd : h ∣ u := by
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ ap.ne'
    rw [hb] at hk
    linarith only [hk]
  have hh : 3 ≤ h := by
    apply le_of_mul_le_mul_left _ ap
    linarith only [hb,lb]
  have hs : h^2 < 17*u := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg a)
    rw [hb] at ub
    linarith only [ub]
  have last' : h^2*u < x^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg a)
    rw [hb] at last
    linarith only [last]
  have div : x*y-t = h*(x^2-u) := by rw [ha,hb,mul_comm a h]
  have pos : 0 < x^2-u := by omega
  have ud := cofactor_mod norm eq
  have u24 := Int.le_of_dvd hu ud
  obtain ⟨pell,yr⟩ := pell_transfer pos norm eq div
  have base := pell_floor hx hu hh lo last' eq div
  have upper := pell_roof hx yp hi hu hh hd hs eq div
  obtain ⟨z,f,⟨et,ey⟩|⟨et,ey⟩⟩ := only_two tp yp hu hh hd hs pell upper yr
  · have test := first u u24 ud z f h hh hd hs
    rw [← et, ← ey] at test
    exact test base upper.1 yr ⟨x,hx,hy,lo,hi,us,last',div,eq,norm⟩
  · have ty : t = 4*u*z.y^2+1 := by linarith only [et,z.prop]
    have yy : y^2 = 8*u*z.y^4+4*z.y^2 := by
      rw [ey]
      linear_combination 4*z.y^2*z.prop
    have win := doubled_window (by omega : 4 ≤ u) hh base upper.1 yy
    have sieve := doubled_divisors pos hd norm eq div ty yy
    have test := second h u hh u24 ud hd hs z f
    dsimp only at test
    rw [← et, ← ey] at test
    exact test win.1 win.2 sieve.1 sieve.2 base upper.1 yr
      ⟨x,hx,hy,lo,hi,us,last',div,eq,norm⟩

end OMA.R_mo_181683_R1_H2_R1_H3_R1_H2_R2_H2_R1
