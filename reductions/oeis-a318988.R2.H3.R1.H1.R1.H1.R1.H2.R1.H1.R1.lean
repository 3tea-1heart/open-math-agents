import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

lemma traceCutBelow (n A t z d q : ℤ)
    (pa : 0 < A) (small : A ≤ n) (nt : n ≤ t) (dt : t^2 < d)
    (norm : A*q = z^2-d) (bound : -n ≤ q)
    (left : A-t ≤ z) (right : z ≤ t-A) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ t-A-z by omega) (show 0 ≤ t-A+z by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t-A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

lemma traceCutAbove (n A t z d q : ℤ)
    (pa : 0 < A) (pn : 0 < n) (nt : n ≤ t) (dt : d < t^2)
    (norm : A*q = z^2-d) (bound : q ≤ n)
    (right : t+A ≤ z) : False := by
  have ab := mul_le_mul_of_nonneg_left bound pa.le
  have sq := mul_nonneg (show 0 ≤ z-t-A by omega) (show 0 ≤ z+t+A by omega)
  have size := mul_nonneg pa.le (show 0 ≤ 2*t+A-n by omega)
  nlinarith only [ab,sq,size,dt,norm]

lemma traceBracket (D n A p C b u v : ℤ)
    (pn : 0 < n) (lower : n^2 < D) (upper : D < (n+1)^2)
    (pa : 0 < A) (pp : p ≤ n) (dis : p^2+A*C = D)
    (lo : A*b ≤ n+p) (hi : n+p < A*(b+1))
    (vp : 0 < v) (uv : v ≤ u)
    (sm : -n ≤ (A*u^2-2*p*u*v-C*v^2)) (bg : (A*u^2-2*p*u*v-C*v^2) ≤ n) :
    0 ≤ u-b*v ∧ u-b*v ≤ v := by
  have id : A*(A*u^2-2*p*u*v-C*v^2) = (A*u-p*v)^2-D*v^2 := by
    rw [← dis]
    ring
  have nn := mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) pn.le
  rw [mul_one] at nn
  have vv : 0 < v^2 := pow_pos vp _
  constructor
  · by_contra! h
    have big : 2 ≤ b := by
      by_contra! e
      have := mul_le_mul_of_nonneg_right (show b ≤ 1 by omega) vp.le
      linarith only [this,h,uv]
    have an : A ≤ n := by
      have := mul_le_mul_of_nonneg_left big pa.le
      linarith only [this,lo,pp]
    have dt : (n*v)^2 < D*v^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right lower vv
    apply traceCutBelow n A (n*v) (A*u-p*v) (D*v^2) _ pa an nn dt id sm
    · linarith only [mul_le_mul_of_nonneg_right pp vp.le,
        mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) pa.le]
    · linarith only [mul_le_mul_of_nonneg_right lo vp.le,
        mul_le_mul_of_nonneg_left (show u+1 ≤ b*v by omega) pa.le]
  · by_contra! h
    have dt : D*v^2 < ((n+1)*v)^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right upper vv
    apply traceCutAbove n A ((n+1)*v) (A*u-p*v) (D*v^2) _ pa pn (by linarith only [nn,vp]) dt id bg
    linarith only [mul_le_mul_of_nonneg_right (show n+p+1 ≤ A*(b+1) by omega) vp.le,
      mul_le_mul_of_nonneg_left (show b*v+v+1 ≤ u by omega) pa.le]

lemma shortCover (D n W : ℤ) (m : ℕ) (A p C r t e b : ℕ → ℤ)
    (pn : 2 ≤ n) (lo : n^2 < D) (hi : D < (n+1)^2)
    (init : A 0 = 1 ∧ p 0 = 0 ∧ C 0 = D ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1)
    (run : ∀ i < m, 0 < A i ∧ p i ≤ n ∧ (p i)^2 + A i*C i = D ∧ 0 < b i ∧
      A i*b i ≤ n+p i ∧ n+p i < A i*(b i+1) ∧
      A (i+1) = C i+2*p i*b i-A i*(b i)^2 ∧ p (i+1) = A i*b i-p i ∧
      C (i+1) = A i ∧ r (i+1) = r i*b i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i)
    (last : W < r m) (x y : ℤ) (yn : 0 ≤ y) (yw : y ≤ W)
    (bez : ∃ a b : ℤ, a*x+b*y=1) (sm : -n ≤ x^2-D*y^2) (bg : x^2-D*y^2 ≤ n) :
    ∃ j < m, x^2-D*y^2 = e j*A j := by
  have descend : ∀ (k i : ℕ), i+k = m → 0 ≤ r i → 0 ≤ t i →
      ∀ u v : ℤ, 0 < u → 0 ≤ v → v ≤ u → (∃ c d : ℤ, c*u+d*v = 1) →
      r i*u+t i*v ≤ W →
      -n ≤ A i*u^2-2*p i*u*v-C i*v^2 → A i*u^2-2*p i*u*v-C i*v^2 ≤ n →
      ∃ j < m, e i*(A i*u^2-2*p i*u*v-C i*v^2) = e j*A j := by
    intro k
    induction k with
    | zero =>
      intro i rem rn tn u v up vp _ _ lim _ _
      have low := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) rn
      rw [mul_one] at low
      have pos := mul_nonneg tn vp
      rw [show i = m by omega] at low lim pos
      omega
    | succ k ih =>
      intro i rem rn tn u v up vp uv prim lim small large
      have im : i < m := by omega
      obtain ⟨pa,pp,dis,bp,bl,bh,anext,pnext,cnext,rnext,tnext,enext⟩ := run i im
      obtain ⟨c,d,cd⟩ := prim
      by_cases zero : v = 0
      · subst v
        rw [mul_zero,add_zero] at cd
        have cp : 0 < c := by
          by_contra! h
          have := mul_nonpos_of_nonpos_of_nonneg h up.le
          omega
        have ue : u = 1 := by
          have := mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) up.le
          rw [one_mul] at this
          omega
        exact ⟨i,im,by simp [ue]⟩
      have step := traceBracket D n (A i) (p i) (C i) (b i) u v
        (by omega) lo hi pa pp dis bl bh (by omega) uv small large
      have nd : ∃ c' d' : ℤ, c'*v+d'*(u-b i*v) = 1 :=
        ⟨d+c*b i,c,by linarith only [cd]⟩
      have flip :
          A (i+1)*v^2-2*p (i+1)*v*(u-b i*v)-C (i+1)*(u-b i*v)^2 =
            -(A i*u^2-2*p i*u*v-C i*v^2) := by
        rw [anext,pnext,cnext]
        ring
      obtain ⟨j,hj,h⟩ := ih (i+1) (by omega)
        (by rw [rnext]; exact add_nonneg (mul_nonneg rn bp.le) tn)
        (by rw [tnext]; exact rn) v (u-b i*v) (by omega) step.1 step.2 nd
        (by rw [rnext,tnext]; linarith only [lim])
        (by rw [flip]; omega) (by rw [flip]; omega)
      rw [enext,flip,neg_mul_neg] at h
      exact ⟨j,hj,h⟩
  have orient : ∃ z : ℤ, 0 ≤ z ∧ z^2 = x^2 ∧ ∃ c d : ℤ, c*z+d*y = 1 := by
    by_cases nn : 0 ≤ x
    · exact ⟨x,nn,rfl,bez⟩
    obtain ⟨c,d,cd⟩ := bez
    exact ⟨-x,by omega,neg_sq x,-c,d,by rw [neg_mul_neg]; exact cd⟩
  obtain ⟨z,zn,zsq,prim⟩ := orient
  rw [← zsq] at sm bg ⊢
  have yz : y ≤ z := by
    by_contra! h
    have big : n+1 ≤ D := by nlinarith only [pn,lo]
    have yy : 1 ≤ y^2 := by nlinarith only [zn,h]
    have l := mul_le_mul_of_nonneg_left big (sq_nonneg y)
    have k := mul_le_mul_of_nonneg_left yy (by omega : 0 ≤ n)
    nlinarith only [l,k,sm,h,zn]
  have zp : 0 < z := by
    by_contra! h
    obtain ⟨c,d,cd⟩ := prim
    rw [show z = 0 by omega,show y = 0 by omega] at cd
    simp at cd
  obtain ⟨a0,p0,c0,r0,t0,e0⟩ := init
  have val : A 0*z^2-2*p 0*z*y-C 0*y^2 = z^2-D*y^2 := by simp [a0,p0,c0]
  obtain ⟨j,hj,h⟩ := descend m 0 (by omega) (by simp [r0]) (by simp [t0])
    z y zp yn yz prim (by simpa only [r0,t0,zero_mul,one_mul,zero_add] using yw)
    (by rwa [val]) (by rwa [val])
  rw [e0,one_mul,val] at h
  exact ⟨j,hj,h⟩

lemma signedFar (A P C D n W s : ℤ) (bag : ℤ → Prop)
    (pa : 0 < A) (pc : 0 < C) (eq : P^2+A*C = D)
    (sign : s = 1 ∨ s = -1)
    (covers : ∀ x y : ℤ, 0 ≤ y → y ≤ W → (∃ h k : ℤ, h*x+k*y=1) →
      -n ≤ x^2-D*y^2 → x^2-D*y^2 ≤ n → bag (x^2-D*y^2))
    (skip : (A ≤ n ∧ ¬ bag (s*A)) ∨ (C ≤ n ∧ ¬ bag ((-s)*C)))
    (x y : ℤ) (hit : A*x^2+2*P*x*y-C*y^2 = s) :
    ¬ (-W ≤ x ∧ x ≤ W ∧ -W ≤ y ∧ y ≤ W) := by
  rintro ⟨xl,xu,yl,yu⟩
  have witness (a p c t u v : ℤ) (ap : 0 < a) (small : a ≤ n)
      (dis : p^2+a*c = D) (unit : t = 1 ∨ t = -1)
      (val : a*u^2+2*p*u*v-c*v^2 = t) (vl : -W ≤ v) (vu : v ≤ W) :
      bag (t*a) := by
    let X := a*u+p*v
    have rel : X^2-D*v^2 = t*a := by
      rw [← dis,← val]
      unfold X
      ring
    have bez : ∃ h k : ℤ, h*X+k*v = 1 := by
      refine ⟨t*u,t*(p*u-c*v),?_⟩
      calc
        _ = t*(a*u^2+2*p*u*v-c*v^2) := by unfold X; ring
        _ = 1 := by rw [val]; rcases unit with rfl | rfl <;> decide
    have bounds : -n ≤ t*a ∧ t*a ≤ n := by
      rcases unit with rfl | rfl <;> omega
    rw [← rel] at bounds ⊢
    by_cases pos : 0 ≤ v
    · exact covers X v pos vu bez bounds.1 bounds.2
    · obtain ⟨h,k,hk⟩ := bez
      rw [← neg_sq v] at bounds ⊢
      exact covers X (-v) (by omega) (by omega)
        ⟨h,-k,by rw [neg_mul_neg,hk]⟩ bounds.1 bounds.2
  rcases skip with ⟨small,miss⟩ | ⟨small,miss⟩
  · exact miss (witness A P C s x y pa small eq sign hit yl yu)
  · exact miss (witness C (-P) A (-s) y x pc small
      (by rw [neg_sq,mul_comm C A,eq]) (by omega)
      (by rw [← hit]; ring) xl xu)

lemma frameId (A P C : ℤ) (x y a c : ℤ) (hit : (A*x^2+2*P*x*y-C*y^2) = 1) :
    a = (a*(A*x+P*y)-c*(C*y-P*x)) * x + (c*x-a*y)*(C*y-P*x) ∧
    c = (a*(A*x+P*y)-c*(C*y-P*x)) * y + (c*x-a*y)*(A*x+P*y) ∧
    (a*(A*x+P*y)-c*(C*y-P*x)) ^ 2 - (P^2+A*C) * (c*x-a*y)^2 = (A*a^2+2*P*a*c-C*c^2) ∧
    (a*(A*x+P*y)-c*(C*y-P*x)) * c = y * (A*a^2+2*P*a*c-C*c^2) + (c*x-a*y)*(A*a+P*c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      a = a * (A*x^2+2*P*x*y-C*y^2) := by rw [hit, mul_one]
      _ = (a*(A*x+P*y)-c*(C*y-P*x)) * x + (c*x-a*y)*(C*y-P*x) := by ring
  · calc
      c = c * (A*x^2+2*P*x*y-C*y^2) := by rw [hit, mul_one]
      _ = (a*(A*x+P*y)-c*(C*y-P*x)) * y + (c*x-a*y)*(A*x+P*y) := by ring
  · calc
      (a*(A*x+P*y)-c*(C*y-P*x)) ^ 2 - (P^2+A*C) * (c*x-a*y)^2 =
          (A*a^2+2*P*a*c-C*c^2) * (A*x^2+2*P*x*y-C*y^2) := by ring
      _ = (A*a^2+2*P*a*c-C*c^2) := by rw [hit, mul_one]
  · ring

lemma frameDet (A P C : ℤ) (x y a b c d : ℤ) (hit : (A*x^2+2*P*x*y-C*y^2) = 1)
    (dt : a*d-b*c=1) :
    (a*(A*x+P*y)-c*(C*y-P*x)) * (d*x-b*y) - (b*(A*x+P*y)-d*(C*y-P*x)) * (c*x-a*y) = 1 := by
  calc
    (a*(A*x+P*y)-c*(C*y-P*x)) * (d*x-b*y) - (b*(A*x+P*y)-d*(C*y-P*x)) * (c*x-a*y) =
        (a*d-b*c) * (A*x^2+2*P*x*y-C*y^2) := by ring
    _ = 1 := by rw [dt, hit, mul_one]

lemma frameForce (A P C : ℤ) (x y a c : ℤ)
    (pa : 0 < A) (pc : 0 < C) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (ap : 0 < a) (cp : 0 < c) (sg : 0 < (A*a^2+2*P*a*c-C*c^2))
    (hit : (A*x^2+2*P*x*y-C*y^2) ≤ 1) (out : a*y < c*x) (long : ¬ (x ≤ 1 ∧ y ≤ 1)) :
    0 < x ∧ 0 < y ∧ (A*x^2+2*P*x*y-C*y^2) = 1 := by
  have xp : 0 < x := by
    by_contra! h
    have hx : x = 0 := by omega
    rw [hx, mul_zero] at out
    exact (not_lt_of_ge (mul_nonneg ap.le yn)) out
  have yp : 0 < y := by
    by_contra! h
    have hy : y = 0 := by omega
    have hx : x ≤ x^2 := by
      rw [pow_two]
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) xn
    have ha : x^2 ≤ A*x^2 := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ A by omega) (sq_nonneg x)
    have hb : A*x^2 ≤ 1 := by simpa [hy] using hit
    exact long ⟨hx.trans (ha.trans hb), by omega⟩
  have id : a*c*(A*x^2+2*P*x*y-C*y^2) = x*y*(A*a^2+2*P*a*c-C*c^2) + (c*x-a*y)*(A*a*x+C*c*y) := by ring
  have hpos : 0 < a*c*(A*x^2+2*P*x*y-C*y^2) := by
    rw [id]
    exact add_pos (mul_pos (mul_pos xp yp) sg)
      (mul_pos (sub_pos.mpr out)
        (add_pos (mul_pos (mul_pos pa ap) xp) (mul_pos (mul_pos pc cp) yp)))
  have hv : 0 < (A*x^2+2*P*x*y-C*y^2) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_pos ap cp).le h)) hpos
  exact ⟨xp, yp, by omega⟩

lemma posGradient (A P C : ℤ) (x y : ℤ) (pa : 0 < A) (pc : 0 < C)
    (xp : 0 < x) (yp : 0 < y) (hit : 0 < (A*x^2+2*P*x*y-C*y^2)) :
    0 < A*x + P*y := by
  have hp : 0 < (2*x)*(A*x + P*y) := by
    calc
      0 < (A*x^2+2*P*x*y-C*y^2) + (A*x^2 + C*y^2) :=
        add_pos hit (add_pos (mul_pos pa (pow_pos xp 2)) (mul_pos pc (pow_pos yp 2)))
      _ = (2*x)*(A*x + P*y) := by ring
  by_contra! h
  have hx : 0 < 2*x := mul_pos (by decide) xp
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hx.le h)) hp

lemma unitLower (n D x y r t : ℤ) (np : 0 < n) (nd : n^2 ≤ D)
    (xp : 0 < x) (yp : 0 < y) (rp : 0 < r) (norm : D*y^2 < r^2)
    (unit : x*r-y*t=1) : n*y < r ∧ n*x ≤ t := by
  have hr : n*y < r := by
    apply lt_of_not_ge
    intro h
    apply not_le_of_gt norm
    calc
      r^2 = r*r := pow_two _
      _ ≤ (n*y)*(n*y) := mul_le_mul h h rp.le (mul_pos np yp).le
      _ = n^2*y^2 := by ring
      _ ≤ D*y^2 := mul_le_mul_of_nonneg_right nd (sq_nonneg y)
  refine ⟨hr, le_of_not_gt ?_⟩
  intro bad
  have hx : (1 : ℤ) ≤ x := by omega
  have step : n*y+1 ≤ r := by omega
  have bound : y*(n*x)+x ≤ x*r := by
    calc
      y*(n*x)+x = x*(n*y+1) := by ring
      _ ≤ x*r := mul_le_mul_of_nonneg_left step xp.le
  linarith only [unit, hx, bound, mul_lt_mul_of_pos_left bad yp]

lemma gradientBound (A P C : ℤ) (x y n : ℤ)
    (pa : 0 < A) (pc : 0 < C) (xp : 0 < x) (yp : 0 < y)
    (hit : (A*x^2+2*P*x*y-C*y^2) = 1) (np : 0 < n) (nd : n^2 ≤ (P^2+A*C)) :
    n*y < (A*x+P*y) ∧ n*x ≤ (C*y-P*x) := by
  have rp : 0 < (A*x+P*y) :=
    posGradient A P C x y pa pc xp yp (by rw [hit]; decide)
  refine unitLower n ((P^2+A*C)) x y ((A*x+P*y)) ((C*y-P*x))
    np nd xp yp rp ?_ ?_
  · have sq : ((A*x+P*y))^2 = (P^2+A*C)*y^2 + A*(A*x^2+2*P*x*y-C*y^2) := by ring
    rw [sq, hit, mul_one]
    exact lt_add_of_pos_right _ pa
  · calc
      x*(A*x+P*y) - y*(C*y-P*x) = (A*x^2+2*P*x*y-C*y^2) := by ring
      _ = 1 := hit

lemma projectBound (A P C : ℤ) (x y a b c d n : ℤ)
    (pa : 0 < A) (pc : 0 < C) (xp : 0 < x) (yp : 0 < y)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (sg : 0 < (A*a^2+2*P*a*c-C*c^2))
    (hit : (A*x^2+2*P*x*y-C*y^2) = 1) (out : a*y < c*x) (det : a*d-b*c=1)
    (np : 0 < n) (nd : n^2 ≤ (P^2+A*C)) :
    0 < d*x-b*y ∧ n*(c*x-a*y) < (a*(A*x+P*y)-c*(C*y-P*x)) ∧
      n*(d*x-b*y) ≤ (b*(A*x+P*y)-d*(C*y-P*x)) := by
  have dp : 0 < c*x-a*y := sub_pos.mpr out
  obtain ⟨_, _, norm, kc⟩ := frameId A P C x y a c hit
  have kp : 0 < (a*(A*x+P*y)-c*(C*y-P*x)) := by
    have pos : 0 < (a*(A*x+P*y)-c*(C*y-P*x)) * c := by
      rw [kc]
      exact add_pos (mul_pos yp sg) (mul_pos dp (posGradient A P C a c pa pc ap cp sg))
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h cp.le)) pos
  have up : 0 < d*x-b*y := by
    have pos : 0 < a*(d*x-b*y) := by
      calc
        0 < x + b*(c*x-a*y) := add_pos xp (mul_pos bp dp)
        _ = (a*d-b*c)*x + b*(c*x-a*y) := by rw [det, one_mul]
        _ = a*(d*x-b*y) := by ring
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ap.le h)) pos
  refine ⟨up, unitLower n ((P^2+A*C)) (d*x-b*y) (c*x-a*y)
    ((a*(A*x+P*y)-c*(C*y-P*x))) ((b*(A*x+P*y)-d*(C*y-P*x))) np nd up dp kp ?_ ?_⟩
  · exact sub_pos.mp (norm.symm ▸ sg)
  · rw [mul_comm (d*x-b*y), mul_comm (c*x-a*y)]
    exact frameDet A P C x y a b c d hit det

lemma crossCap (n W x u t h a : ℤ)
    (np : 0 < n) (wp : 0 < W) (xp : 0 < x) (up : 0 < u)
    (tx : n*x ≤ t) (hu : n*u ≤ h) (eq : a = h*x + u*t)
    (cap : a < 2*n*(W+1)^2) (big : W < x) : u ≤ W := by
  by_contra! large
  have lower : (W+1)^2 ≤ x*u := by
    rw [sq]
    exact mul_le_mul (by omega) (by omega) (by omega) xp.le
  apply not_le_of_gt cap
  calc
    2*n*(W+1)^2 ≤ 2*n*(x*u) :=
      mul_le_mul_of_nonneg_left lower (by omega)
    _ = n*u*x + u*(n*x) := by ring
    _ ≤ h*x + u*t := add_le_add (mul_le_mul_of_nonneg_right hu xp.le)
      (mul_le_mul_of_nonneg_left tx up.le)
    _ = a := eq.symm

lemma wideCorner (A P C : ℤ) (x y a b c d W n : ℤ)
    (pa : 0 < A) (pc : 0 < C) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (aw : a ≤ (2*n*(W+1)^2-1)) (bw : b ≤ (2*n*(W+1)^2-1)) (cw : c ≤ (2*n*(W+1)^2-1)) (dw : d ≤ (2*n*(W+1)^2-1))
    (wp : 0 < W) (np : 0 < n) (nd : n^2 ≤ (P^2+A*C))
    (sg : 0 < (A*a^2+2*P*a*c-C*c^2)) (hit : (A*x^2+2*P*x*y-C*y^2) ≤ 1) (out : a*y < c*x)
    (det : a*d-b*c=1) (long : ¬ (x ≤ W ∧ y ≤ W)) :
    0 < d*x-b*y ∧ d*x-b*y ≤ W ∧ c*x-a*y ≤ W := by
  obtain ⟨xp,yp,unit⟩ := frameForce A P C x y a c pa pc xn yn ap cp sg hit out (by omega)
  obtain ⟨ey,ex⟩ := gradientBound A P C x y n pa pc xp yp unit np nd
  obtain ⟨up,ea,eb⟩ := projectBound A P C x y a b c d n pa pc xp yp ap bp cp sg unit out det np nd
  obtain ⟨aa,cc,_,_⟩ := frameId A P C x y a c unit
  obtain ⟨bb,dd,_,_⟩ := frameId A P C x y b d unit
  have v : 0 < c*x-a*y := sub_pos.mpr out

  refine ⟨up,?_⟩
  by_cases tx : W < x
  · exact ⟨crossCap n W _ _ _ _ _ np wp xp up ex eb bb (by omega) tx,
      crossCap n W _ _ _ _ _ np wp xp v ex ea.le aa (by omega) tx⟩
  · have ty : W < y := by omega
    exact ⟨crossCap n W _ _ _ _ _ np wp yp up ey.le eb dd (by omega) ty,
      crossCap n W _ _ _ _ _ np wp yp v ey.le ea.le cc (by omega) ty⟩

-- Invert a positive basis change. A point outside either ray would be
-- a small signed solution at the other end of the same step.
lemma pass (A P C a b c d X Y Z s W G x y n : ℤ)
    (pa : 0 < A) (pc : 0 < C) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (sign : s = 1 ∨ s = -1) (hit : A*x^2+2*P*x*y-C*y^2 = s)
    (ap : 0 < a) (bp : 0 < b) (cp : 0 < c) (dp : 0 < d)
    (aw : a < 2*n*(W+1)^2) (bw : b < 2*n*(W+1)^2)
    (cw : c < 2*n*(W+1)^2) (dw : d < 2*n*(W+1)^2)
    (lg : G ≤ a+c) (rg : G ≤ b+d) (dt : a*d-b*c=1)
    (fx : X = A*a^2+2*P*a*c-C*c^2)
    (fy : Y = A*a*b+P*(a*d+b*c)-C*c*d)
    (fz : Z = -(A*b^2+2*P*b*d-C*d^2))
    (xp : 0 < X) (zp : 0 < Z)
    (long : ¬ (x ≤ W ∧ y ≤ W)) (wp : 0 < W) (np : 0 < n) (nd : n^2 ≤ P^2+A*C)
    (far : ∀ u v : ℤ, X*u^2+2*Y*u*v-Z*v^2 = s →
      ¬ (-W ≤ u ∧ u ≤ W ∧ -W ≤ v ∧ v ≤ W)) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ X*u^2+2*Y*u*v-Z*v^2 = s ∧ G*(u+v) ≤ x+y := by
  let u := d*x-b*y
  let v := a*y-c*x
  have ex : a*u+b*v = x := by
    calc
      _ = (a*d-b*c)*x := by unfold u v; ring
      _ = x := by rw [dt,one_mul]
  have ey : c*u+d*v = y := by
    calc
      _ = (a*d-b*c)*y := by unfold u v; ring
      _ = y := by rw [dt,one_mul]
  have down : X*u^2+2*Y*u*v-Z*v^2 = s := by
    calc
      _ = A*(a*u+b*v)^2+2*P*(a*u+b*v)*(c*u+d*v)-C*(c*u+d*v)^2 := by rw [fx,fy,fz]; ring
      _ = s := by rw [ex,ey,hit]
  have no := far u v down
  have vl : 0 ≤ v := by
    unfold u v at no
    unfold v
    by_contra! h
    obtain ⟨up,uw,vw⟩ := wideCorner A P C x y a b c d W n
      pa pc xn yn ap bp cp (by omega) (by omega) (by omega) (by omega)
      wp np nd (by omega) (by omega) (by omega) dt long
    exact no ⟨by omega,uw,by omega,by omega⟩
  have ul : 0 ≤ u := by
    unfold u v at no
    unfold u
    by_contra! h
    have nd' : n^2 ≤ (-P)^2+C*A := by rw [neg_sq,mul_comm C]; exact nd
    have pos : 0 < C*d^2+2*(-P)*d*b-A*b^2 := by linarith only [fz,zp]
    have low : C*y^2+2*(-P)*y*x-A*x^2 ≤ 1 := by
      have neg : -1 ≤ s := by omega
      linarith only [hit,neg]
    obtain ⟨vp,vw,uw⟩ := wideCorner C (-P) A y x d c b a W n
      pc pa yn xn dp cp bp (by omega) (by omega) (by omega) (by omega)
      wp np nd' pos low (by omega)
      (by rw [mul_comm d a, mul_comm c b]; exact dt)
      (fun small => long ⟨small.2,small.1⟩)
    exact no ⟨by omega,by omega,by omega,vw⟩
  exact ⟨u,v,ul,vl,down,by
    linarith only [mul_le_mul_of_nonneg_right lg ul, mul_le_mul_of_nonneg_right rg vl,ex,ey]⟩

lemma residue (a x : ℤ) (odd : a%2 = 1) : (a*x^2)%2 = x%2 := by
  rw [Int.mul_emod,odd,one_mul,Int.emod_emod,sq,Int.mul_emod]
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with e|e <;> rw [e] <;> decide

lemma openForm (a b c s u v : ℤ) (ap : 0 < a) (cp : 0 < c) (gap : b=a+2*c)
    (odd : a%2=1) (sign : s=1 ∨ s= -1) (up : 0 < u) (vp : 0 < v)
    (hit : a*u^2-b*v^2 = 2*s) :
    ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ (2*a)*x^2+2*a*x*y-c*y^2 = s ∧ x+y ≤ u := by
  have vu : v ≤ u := by
    have vv : 1 ≤ v^2 := by nlinarith
    have ge := mul_le_mul_of_nonneg_left vv cp.le
    have le : a*v^2 ≤ a*u^2 := by
      rw [gap] at hit
      have := (show -1 ≤ s by omega)
      nlinarith only [ge,cp,hit,this]
    have lt := le_of_mul_le_mul_left le ap
    nlinarith only [lt,up,vp]
  have ru := residue a u odd
  have rv := residue b v (by omega)
  let k := (u-v)/2
  have eq : u = v+2*k := by unfold k; omega
  refine ⟨k,v,by omega,vp.le,?_,by omega⟩
  rw [eq,gap] at hit
  linarith only [hit]

lemma naturalCap (a u K : ℕ) (ap : 0 < a) (h : a*u^2 ≤ K)
    (N : ℕ) (G : ℤ) (gp : 0 < G) (cut : (K:ℤ) < (G^N)^2) :
    (u:ℤ) < G^N := by
  have le := Nat.mul_le_mul_right (u^2) (show 1 ≤ a from ap)
  rw [one_mul] at le
  have bound : (u:ℤ)^2 ≤ (K:ℤ) := by exact_mod_cast le.trans h
  have pos := pow_pos gp N
  nlinarith only [bound,cut,pos]

-- A single set of short norms suffices for the entire sequence.
lemma growth (D n W G s : ℤ) (N : ℕ) (bag : ℤ → Bool)
    (F P C a b c d : ℕ → ℤ)
    (pn : 2 ≤ n) (lo : n^2 < D) (wp : 0 < W) (gp : 0 < G)
    (sign : s = 1 ∨ s = -1)
    (cover : ∀ x y : ℤ, 0 ≤ y → y ≤ W → (∃ h k : ℤ, h*x+k*y=1) →
      -n ≤ x^2-D*y^2 → x^2-D*y^2 ≤ n → bag (x^2-D*y^2) = true)
    (ok : ∀ i ≤ N, 0 < F i ∧ 0 < C i ∧ (P i)^2+F i*C i = D ∧
      ((F i ≤ n ∧ bag (s*F i) = false) ∨ (C i ≤ n ∧ bag ((-s)*C i) = false)))
    (path : ∀ i < N, 0 < a i ∧ 0 < b i ∧ 0 < c i ∧ 0 < d i ∧
      a i < 2*n*(W+1)^2 ∧ b i < 2*n*(W+1)^2 ∧ c i < 2*n*(W+1)^2 ∧ d i < 2*n*(W+1)^2 ∧
      G ≤ a i+c i ∧ G ≤ b i+d i ∧ a i*d i-b i*c i=1 ∧
      F (i+1) = F i*(a i)^2+2*P i*a i*c i-C i*(c i)^2 ∧
      P (i+1) = F i*a i*b i+P i*(a i*d i+b i*c i)-C i*c i*d i ∧
      C (i+1) = -(F i*(b i)^2+2*P i*b i*d i-C i*(d i)^2))
    (x y : ℤ) (xn : 0 ≤ x) (yn : 0 ≤ y)
    (hit : F 0*x^2+2*P 0*x*y-C 0*y^2 = s) : G^N ≤ x+y := by
  have far (i : ℕ) (h : i ≤ N) (u v : ℤ)
      (z : F i*u^2+2*P i*u*v-C i*v^2 = s) :
      ¬ (-W ≤ u ∧ u ≤ W ∧ -W ≤ v ∧ v ≤ W) := by
    obtain ⟨fp,cp,eq,skip⟩ := ok i h
    refine signedFar (F i) (P i) (C i) D n W s (fun t => bag t = true)
      fp cp eq sign cover ?_ u v z
    simpa using skip
  have walk (k i : ℕ) (size : i+k=N) (u v : ℤ) (un : 0 ≤ u) (vn : 0 ≤ v)
      (z : F i*u^2+2*P i*u*v-C i*v^2 = s) : G^k ≤ u+v := by
    induction k generalizing i u v with
    | zero =>
      have := far i (by omega) u v z
      rw [pow_zero]
      omega
    | succ k ih =>
      have lt : i < N := by omega
      obtain ⟨fp,cp,eq,_⟩ := ok i lt.le
      obtain ⟨aa,bb,cc,dd,aw,bw,cw,dw,lg,rg,dt,f1,p1,c1⟩ := path i lt
      obtain ⟨fp',cp',_,_⟩ := ok (i+1) lt
      have big := far i lt.le u v z
      obtain ⟨j,l,jp,lp,down,le⟩ :=
        pass (F i) (P i) (C i) (a i) (b i) (c i) (d i)
          (F (i+1)) (P (i+1)) (C (i+1)) s W G u v n
          fp cp un vn sign z aa bb cc dd aw bw cw dw lg rg dt f1 p1 c1 fp' cp'
          (by omega) wp (by omega) (by rw [eq]; exact lo.le) (far (i+1) lt)
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (ih (i+1) (by omega) j l jp lp down) gp.le).trans le
  exact walk N 0 (by omega) x y xn yn hit

lemma byCertificate (L R s : ℤ) (u v K A B T V : ℕ)
    (ap : 0 < L) (odd : L%2 = 1) (sign : s = 1 ∨ s = -1)
    (up : 0 < u) (vp : 0 < v) (le : u^2 ≤ K)
    (bound : K ≤ (2^108)^(2^17))
    (lt : ∀ i : ℕ, i ≤ 17 → ¬ 2^(i+2) ∣ T → K ≤ (18*A)^(2^i))
    (rt : ∀ i : ℕ, i ≤ 17 → ¬ 2^(i+3) ∣ V → K ≤ (18*B)^(2^i))
    (hit : L*(u:ℤ)^2-R*(v:ℤ)^2 = 2*s)
    (cert :
      let D := L*R
      ∃ (Z m N : ℕ) (n W G c : ℤ) (bag : ℤ → Bool)
        (U p H r t e q F J C α β γ δ : ℕ → ℤ),
        (Z = (2^108)^(2^17) ∨
          (∃ h : ℕ, h ≤ 17 ∧ ¬ 2^(h+2) ∣ T ∧ Z = (18*A)^(2^h)) ∨
          (∃ h : ℕ, h ≤ 17 ∧ ¬ 2^(h+3) ∣ V ∧ Z = (18*B)^(2^h))) ∧
        (Z:ℤ) < (G^N)^2 ∧ 2 ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
        0 < W ∧ 0 < G ∧ 0 < c ∧ R = L+2*c ∧
        (U 0 = 1 ∧ p 0 = 0 ∧ H 0 = D ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1) ∧
        (∀ i < m, 0 < U i ∧ p i ≤ n ∧ (p i)^2 + U i*H i = D ∧ 0 < q i ∧
            U i*q i ≤ n+p i ∧ n+p i < U i*(q i+1) ∧
            U (i+1) = H i+2*p i*q i-U i*(q i)^2 ∧ p (i+1) = U i*q i-p i ∧
            H (i+1) = U i ∧ r (i+1) = r i*q i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i) ∧
        W < r m ∧
        (∀ j < m, -n ≤ e j*U j → e j*U j ≤ n → bag (e j*U j) = true) ∧
        (F 0 = 2*L ∧ J 0 = L ∧ C 0 = c) ∧
        (∀ i ≤ N, 0 < F i ∧ 0 < C i ∧ (J i)^2+F i*C i = D ∧
            ((F i ≤ n ∧ bag (s*F i) = false) ∨ (C i ≤ n ∧ bag ((-s)*C i) = false))) ∧
        (∀ i < N, 0 < α i ∧ 0 < β i ∧ 0 < γ i ∧ 0 < δ i ∧
            α i < 2*n*(W+1)^2 ∧ β i < 2*n*(W+1)^2 ∧ γ i < 2*n*(W+1)^2 ∧ δ i < 2*n*(W+1)^2 ∧
            G ≤ α i+γ i ∧ G ≤ β i+δ i ∧ α i*δ i-β i*γ i=1 ∧
            F (i+1) = F i*(α i)^2+2*J i*α i*γ i-C i*(γ i)^2 ∧
            J (i+1) = F i*α i*β i+J i*(α i*δ i+β i*γ i)-C i*γ i*δ i ∧
            C (i+1) = -(F i*(β i)^2+2*J i*β i*δ i-C i*(δ i)^2))) : False := by
  obtain ⟨Z,m,N,n,W,G,c,bag,U,p,H,r,t,e,q,F,J,C,a,b,d,h,
    opt,cut,pn,lo,hi,wp,gp,cp,gap,init,run,last,tag,first,ok,path⟩ := cert
  have KZ : K ≤ Z := by
    rcases opt with eq | ⟨k,hk,miss,eq⟩ | ⟨k,hk,miss,eq⟩
    · exact eq.symm ▸ bound
    · exact eq.symm ▸ lt k hk miss
    · exact eq.symm ▸ rt k hk miss
  have small := naturalCap 1 u Z (by decide) (by rw [one_mul]; exact le.trans KZ) N G gp cut
  have cover : ∀ x y : ℤ, 0 ≤ y → y ≤ W → (∃ h k : ℤ, h*x+k*y=1) →
      -n ≤ x^2-L*R*y^2 → x^2-L*R*y^2 ≤ n → bag (x^2-L*R*y^2) = true := by
    intro x y yn yw bez sm bg
    obtain ⟨j,hj,eq⟩ := shortCover (L*R) n W m U p H r t e q pn lo hi
      init run last x y yn yw bez sm bg
    rw [eq] at sm bg ⊢
    exact tag j hj sm bg
  obtain ⟨x,y,xn,yn,z,xy⟩ := openForm L R c s u v ap cp gap odd sign
    (by omega) (by omega) hit
  obtain ⟨f0,p0,c0⟩ := first
  have huge := growth (L*R) n W G s N bag F J C a b d h pn lo wp gp sign cover
    ok path x y xn yn (by rw [f0,p0,c0]; exact z)
  exact (not_lt_of_ge (huge.trans xy)) small

-- For either ordering, one continued fraction trace covers all primitive
-- small norms. A second trace moves the form by positive integral matrices
-- of determinant one. Each visited form must avoid a covered norm in at
-- least one direction, including the last form. No solution coordinates
-- occur in either certificate.
def H1 : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q → 3 ∈ P → (P ∪ Q).card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q) →
    (∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113) →
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    2*T < A → 2*V < B →
    ∀ f g : ℕ, f ∣ A → g ∣ B → (A*f)%8 = 3 → (B*g)%8 = 3 →
    let a := 3*A*f
    let b := B*g
    (∀ p ∈ P, ∃ w : ℕ, w < p ∧ b*w^2%p = 2%p) →
    (∀ p ∈ Q, ∃ w : ℕ, w < p ∧ (a*w^2+2)%p = 0) →
    a < b →
    let L : ℤ := a
    let R : ℤ := b
    let s : ℤ := -1
    let D := L*R
    ∃ (Z m N : ℕ) (n W G c : ℤ) (bag : ℤ → Bool)
      (U p H r t e q F J C α β γ δ : ℕ → ℤ),
      (Z = (2^108)^(2^17) ∨
        (∃ h : ℕ, h ≤ 17 ∧ ¬ 2^(h+2) ∣ T ∧ Z = (18*A)^(2^h)) ∨
        (∃ h : ℕ, h ≤ 17 ∧ ¬ 2^(h+3) ∣ V ∧ Z = (18*B)^(2^h))) ∧
      (Z:ℤ) < (G^N)^2 ∧ 2 ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
      0 < W ∧ 0 < G ∧ 0 < c ∧ R = L+2*c ∧
      (U 0 = 1 ∧ p 0 = 0 ∧ H 0 = D ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1) ∧
      (∀ i < m, 0 < U i ∧ p i ≤ n ∧ (p i)^2 + U i*H i = D ∧ 0 < q i ∧
          U i*q i ≤ n+p i ∧ n+p i < U i*(q i+1) ∧
          U (i+1) = H i+2*p i*q i-U i*(q i)^2 ∧ p (i+1) = U i*q i-p i ∧
          H (i+1) = U i ∧ r (i+1) = r i*q i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i) ∧
      W < r m ∧
      (∀ j < m, -n ≤ e j*U j → e j*U j ≤ n → bag (e j*U j) = true) ∧
      (F 0 = 2*L ∧ J 0 = L ∧ C 0 = c) ∧
      (∀ i ≤ N, 0 < F i ∧ 0 < C i ∧ (J i)^2+F i*C i = D ∧
          ((F i ≤ n ∧ bag (s*F i) = false) ∨ (C i ≤ n ∧ bag ((-s)*C i) = false))) ∧
      (∀ i < N, 0 < α i ∧ 0 < β i ∧ 0 < γ i ∧ 0 < δ i ∧
          α i < 2*n*(W+1)^2 ∧ β i < 2*n*(W+1)^2 ∧ γ i < 2*n*(W+1)^2 ∧ δ i < 2*n*(W+1)^2 ∧
          G ≤ α i+γ i ∧ G ≤ β i+δ i ∧ α i*δ i-β i*γ i=1 ∧
          F (i+1) = F i*(α i)^2+2*J i*α i*γ i-C i*(γ i)^2 ∧
          J (i+1) = F i*α i*β i+J i*(α i*δ i+β i*γ i)-C i*γ i*δ i ∧
          C (i+1) = -(F i*(β i)^2+2*J i*β i*δ i-C i*(δ i)^2))

def H2 : Prop :=
  ∀ P Q : Finset ℕ, Disjoint P Q → 3 ∈ P → (P ∪ Q).card = 21 →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ 61 → p ∈ P ∪ Q) →
    (∀ p ∈ P ∪ Q, p.Prime ∧ 2 < p ∧ p ≤ 113) →
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ Q, p
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ p ∈ Q, (p-1)
    2*T < A → 2*V < B →
    ∀ f g : ℕ, f ∣ A → g ∣ B → (A*f)%8 = 3 → (B*g)%8 = 3 →
    let a := 3*A*f
    let b := B*g
    (∀ p ∈ P, ∃ w : ℕ, w < p ∧ b*w^2%p = 2%p) →
    (∀ p ∈ Q, ∃ w : ℕ, w < p ∧ (a*w^2+2)%p = 0) →
    b < a →
    let L : ℤ := b
    let R : ℤ := a
    let s : ℤ := 1
    let D := L*R
    ∃ (Z m N : ℕ) (n W G c : ℤ) (bag : ℤ → Bool)
      (U p H r t e q F J C α β γ δ : ℕ → ℤ),
      (Z = (2^108)^(2^17) ∨
        (∃ h : ℕ, h ≤ 17 ∧ ¬ 2^(h+2) ∣ T ∧ Z = (18*A)^(2^h)) ∨
        (∃ h : ℕ, h ≤ 17 ∧ ¬ 2^(h+3) ∣ V ∧ Z = (18*B)^(2^h))) ∧
      (Z:ℤ) < (G^N)^2 ∧ 2 ≤ n ∧ n^2 < D ∧ D < (n+1)^2 ∧
      0 < W ∧ 0 < G ∧ 0 < c ∧ R = L+2*c ∧
      (U 0 = 1 ∧ p 0 = 0 ∧ H 0 = D ∧ r 0 = 0 ∧ t 0 = 1 ∧ e 0 = 1) ∧
      (∀ i < m, 0 < U i ∧ p i ≤ n ∧ (p i)^2 + U i*H i = D ∧ 0 < q i ∧
          U i*q i ≤ n+p i ∧ n+p i < U i*(q i+1) ∧
          U (i+1) = H i+2*p i*q i-U i*(q i)^2 ∧ p (i+1) = U i*q i-p i ∧
          H (i+1) = U i ∧ r (i+1) = r i*q i+t i ∧ t (i+1) = r i ∧ e (i+1) = -e i) ∧
      W < r m ∧
      (∀ j < m, -n ≤ e j*U j → e j*U j ≤ n → bag (e j*U j) = true) ∧
      (F 0 = 2*L ∧ J 0 = L ∧ C 0 = c) ∧
      (∀ i ≤ N, 0 < F i ∧ 0 < C i ∧ (J i)^2+F i*C i = D ∧
          ((F i ≤ n ∧ bag (s*F i) = false) ∨ (C i ≤ n ∧ bag ((-s)*C i) = false))) ∧
      (∀ i < N, 0 < α i ∧ 0 < β i ∧ 0 < γ i ∧ 0 < δ i ∧
          α i < 2*n*(W+1)^2 ∧ β i < 2*n*(W+1)^2 ∧ γ i < 2*n*(W+1)^2 ∧ δ i < 2*n*(W+1)^2 ∧
          G ≤ α i+γ i ∧ G ≤ β i+δ i ∧ α i*δ i-β i*γ i=1 ∧
          F (i+1) = F i*(α i)^2+2*J i*α i*γ i-C i*(γ i)^2 ∧
          J (i+1) = F i*α i*β i+J i*(α i*δ i+β i*γ i)-C i*γ i*δ i ∧
          C (i+1) = -(F i*(β i)^2+2*J i*β i*δ i-C i*(δ i)^2))

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro left right P Q dis three card req all A B T V ra rb f g fd gd af bg a b rp rq
  have ar : a = 3*(A*f) := Nat.mul_assoc 3 A f
  have br : b%8 = 3 := bg
  have am : a%8 = 1 := by omega
  have ap : 0 < a := by omega
  have bp : 0 < b := by omega
  have diff : a ≠ b := by omega
  intro u v up vp K maxK ta tb hit
  have hit' : (a:ℤ)*(u:ℤ)^2+2 = (b:ℤ)*(v:ℤ)^2 := by exact_mod_cast hit
  by_cases order : a < b
  · have le : u^2 ≤ K := by
      have aux : u^2 ≤ a*u^2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right (u^2) (show 1 ≤ a from ap)
      change u^2 ≤ b*v^2+1
      rw [← hit]
      exact aux.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    exact byCertificate a b (-1) u v K A B T V (by omega) (by omega)
      (Or.inr rfl) up vp le maxK ta tb (by linarith only [hit'])
      (left P Q dis three card req all ra rb f g fd gd af bg rp rq order)
  · have order' : b < a := lt_of_le_of_ne (le_of_not_gt order) (Ne.symm diff)
    have le : v^2 ≤ K := by
      have aux : v^2 ≤ b*v^2 := by
        simpa only [one_mul] using Nat.mul_le_mul_right (v^2) (show 1 ≤ b from bp)
      exact aux.trans (Nat.le_add_right _ 1)
    exact byCertificate b a 1 v u K A B T V (by omega) (by omega)
      (Or.inl rfl) vp up le maxK ta tb (by linarith only [hit'])
      (right P Q dis three card req all ra rb f g fd gd af bg rp rq order')

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
