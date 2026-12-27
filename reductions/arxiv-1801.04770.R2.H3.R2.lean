import OMAReductions.R_arxiv_1801_04770_R2

-- Reduction arxiv-1801.04770.R2.H3.R2 of step arxiv-1801.04770.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_arxiv_1801_04770_R2_H3_R2

/-!
## Two power tests from a binary quadratic form

Order the original bases and write them as GA < GB. Take G to be their
gcd if it is odd, half their gcd otherwise. In particular gcd(A,B) is 1
or 2. No squarefreeness assumption on d is needed for this argument.

Both u and v are odd. Put x = (v − u)/2 and y = (v + u)/2. We show that
Gᵖ divides xy and that no prime in G divides both x and y. Consequently

    G = rs,    gcd(r,s) = 1,    x = rᵖ m,    y = sᵖ n.

With P = Aᵖ, Q = Bᵖ, M = (P+Q)/2, K = (Q−P)/4, R = rᵖ and S = sᵖ,
the coefficients F = dm² and J = dn² satisfy FJ = K². The equation is

    F R² + J S² + 2 = M R S,    F R² + 2 < J S².

For fixed A, B, p we need only try divisors F of K². Completing the square
at both ends gives X = MS − 2FR and Y = 2JS − MR, positive and satisfying

    X² + 8F = PQ S²,    Y² + 8J = PQ R²,    XR − YS = 4.

In H1, AB = w². Splitting the difference of squares at the first end
recovers S from a divisor of 2F. The second end gives a simultaneous
spacing bound, in particular 2(GA)ᵖ < Bᵖ. For each reduced pair and p,
this leaves only finite divisor tests, with both candidate powers explicit.

In H2, AB is nonsquare. The remaining Pell equation has second coordinate
(AB)^((p−1)/2) sᵖ. Each such solution determines the only candidate R.
The tests use the integer p-th root, so an exact power must pass by equality.
The two exclusions of perfect powers remain open.
-/

open Finset
/-- A parameter divisible by two would give a base power equal to two modulo four. -/
lemma odd_parameter (d p a u : ℕ) (lp : 7 ≤ p) (h : d*u^2+2=a^p) : Odd u := by
  by_contra he
  have ev : 2 ∣ u := by rw [Nat.odd_iff] at he; omega
  have div : 4 ∣ d*u^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ev 2) _
  have ea : 2 ∣ a := (show Nat.Prime 2 by decide).dvd_of_dvd_pow (show 2 ∣ a^p by omega)
  have da : 4 ∣ a^p :=
    dvd_trans (pow_dvd_pow_of_dvd ea 2) (pow_dvd_pow a (by omega : 2 ≤ p))
  omega

/-- A prime of G can occur on only one side, so its entire power stays on that side. -/
lemma split_power (G x y p : ℕ) (pg : 0 < G) (pp : 0 < p)
    (dv : G^p ∣ x*y) (apart : ∀ q, Nat.Prime q → q ∣ G → q ∣ x → ¬q ∣ y) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ G=r*s ∧
      r^p ∣ x ∧ s^p ∣ y ∧ Nat.Coprime r y ∧ Nat.Coprime s x := by
  obtain ⟨r,s,hx,hy,e⟩ := Nat.dvd_mul.mp (dvd_trans (dvd_pow_self G pp.ne') dv)
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by simp [h] at e; omega
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at e; omega
  have cr : Nat.Coprime r y := by
    apply Nat.coprime_of_dvd
    intro q prime h
    exact apart q prime (e ▸ dvd_mul_of_dvd_left h s) (dvd_trans h hx)
  have cs : Nat.Coprime s x := by
    apply Nat.coprime_of_dvd
    intro q prime h qx
    exact apart q prime (e ▸ dvd_mul_of_dvd_right h r) qx (dvd_trans h hy)
  refine ⟨r,s,hr,hs,cr.of_dvd_right hy,e.symm,?_,?_,cr,cs⟩
  · apply (cr.pow_left p).dvd_of_dvd_mul_right
    exact dvd_trans (pow_dvd_pow_of_dvd (e ▸ dvd_mul_right r s) p) dv
  · apply (cs.pow_left p).dvd_of_dvd_mul_left
    exact dvd_trans (pow_dvd_pow_of_dvd (e ▸ dvd_mul_left s r) p) dv

/-- Keep a factor of two in each normalized base when the original gcd is even. -/
lemma extract_bases (a b : ℕ) (ha : 2 < a) (lt : a < b) :
    ∃ G A B, 0 < G ∧ 0 < A ∧ A < B ∧ a = G*A ∧ b = G*B ∧
      ((Odd G ∧ Nat.Coprime A B) ∨ (Even A ∧ Even B ∧ Nat.gcd A B = 2)) := by
  let g := Nat.gcd a b
  have pg : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  let A := a / g
  let B := b / g
  have ca : a=g*A := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have cb : b=g*B := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hA : 0 < A := Nat.pos_of_ne_zero fun h => by simp [h] at ca; omega
  have ab : A < B := (Nat.mul_lt_mul_left pg).mp (by rw [←ca,←cb];exact lt)
  have cop : Nat.Coprime A B := Nat.coprime_div_gcd_div_gcd pg
  rcases Nat.even_or_odd g with hg|hg
  · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hg
    refine ⟨k,2*A,2*B,by omega,by omega,by omega,?_,?_,Or.inr ⟨by simp,by simp,?_⟩⟩
    · rw [←mul_assoc,mul_comm k,←hk]; exact ca
    · rw [←mul_assoc,mul_comm k,←hk]; exact cb
    · rw [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  · exact ⟨g,A,B,pg,hA,ab,ca,cb,Or.inl ⟨hg,cop⟩⟩

/-- The half-difference and half-sum absorb the p-th power of the common scale. -/
lemma scaled_sides (d p G A B u v : ℕ) (lp : 7 ≤ p) (hg : 0 < G) (lt : A < B)
    (par : Odd G ∨ (Even A ∧ Even B))
    (e : d*u^2+2=(G*A)^p) (f : d*v^2+2=(G*B)^p) :
    ∃ x y : ℕ, 0 < x ∧ x < y ∧ v = x+y ∧ y = x+u ∧
      G^p ∣ x*y ∧ (∀ q, Nat.Prime q → q ∣ G → q ∣ x → ¬q ∣ y) ∧
      4*d*(x*y) + G^p*A^p = G^p*B^p := by
  have hu := odd_parameter d p (G*A) u lp e
  have hv := odd_parameter d p (G*B) v lp f
  have uv : u < v := by
    by_contra! h
    have l := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h 2)
    have q := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_left lt hg) (show p ≠ 0 by omega)
    omega
  obtain ⟨i,ei⟩ := hu
  obtain ⟨j,ej⟩ := hv
  let x := j-i
  let y := x+u
  have px : 0 < x := by unfold x; omega
  have xy : x < y := by unfold y; omega
  have vy : v=x+y := by unfold y x;omega
  have yu : y=x+u := rfl
  have dis (q : ℕ) (pr : Nat.Prime q) (dq : q ∣ G) (dx : q ∣ x) (dy : q ∣ y) : False := by
    have du : q ∣ u := (Nat.dvd_add_iff_right dx).mpr (by rw [←yu];exact dy)
    have da : q ∣ (G*A)^p := dvd_trans (dvd_mul_of_dvd_left dq A)
      (dvd_pow_self _ (by omega))
    rw [←e] at da
    have d2 := (Nat.dvd_add_iff_right
      (dvd_mul_of_dvd_right (dvd_trans du (dvd_pow_self u (show 2 ≠ 0 by decide))) d)).mpr da
    have eq : q = 2 := ((Nat.dvd_prime (show Nat.Prime 2 by decide)).mp d2).resolve_left pr.ne_one
    rw [eq] at du
    omega
  rw [mul_pow] at e f
  have ab : 4*d*(x*y) + G^p*A^p = G^p*B^p := by
    rw [←e,←f,vy,yu]
    ring
  have dvs : G^p ∣ 4*d*(x*y) := (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr
    (by rw [ab];exact dvd_mul_right _ _)
  have small : G^p ∣ 8*(x*y) := by
    have div := dvd_mul_of_dvd_right dvs (u^2)
    have total : G^p ∣ 4*(x*y)*(G^p*A^p) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [←e,show 4*(x*y)*(d*u^2+2) = u^2*(4*d*(x*y))+8*(x*y) by ring] at total
    exact (Nat.dvd_add_iff_right div).mpr total
  refine ⟨x,y,px,xy,vy,yu,?_,dis,ab⟩
  rcases par with odd|⟨ea,eb⟩
  · have co : Nat.Coprime (G^p) 8 := ((Nat.coprime_two_left.mpr odd).symm.pow_left p).pow_right 3
    exact co.dvd_of_dvd_mul_left small
  · have dv8 (z : ℕ) (hz : Even z) : 8*G^p ∣ G^p*z^p := by
      rw [mul_comm 8]
      exact Nat.mul_dvd_mul_left _ (dvd_trans (show 8 ∣ 2^p from pow_dvd_pow 2 (by omega : 3 ≤ p))
        (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hz) _))
    have dv := (Nat.dvd_add_iff_left (dv8 A ea)).mpr (show 8*G^p ∣ 4*d*(x*y)+G^p*A^p by rw [ab]; exact dv8 B eb)
    have div := dvd_mul_of_dvd_right dv (u^2)
    have total := dvd_mul_of_dvd_right (dv8 A ea) (4*(x*y))
    rw [←e,show 4*(x*y)*(d*u^2+2) = u^2*(4*d*(x*y))+8*(x*y) by ring] at total
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) ((Nat.dvd_add_iff_right div).mpr total)

/-- Remove d, u and v in favor of a divisor pair of K². -/
lemma binary_form (d p G A B u v : ℕ) (lp : 7 ≤ p) (hg : 0 < G) (lt : A < B)
    (par : Odd G ∨ (Even A ∧ Even B)) (ha : 2 < G*A)
    (e : d*u^2+2=(G*A)^p) (f : d*v^2+2=(G*B)^p) :
    ∃ r s F J K : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ G=r*s ∧
      0 < F ∧ 0 < J ∧ 0 < K ∧ A^p + 4*K = B^p ∧ F*J = K^2 ∧
      F*(r^p)^2 + J*(s^p)^2 + 2 = (A^p+2*K)*(r^p*s^p) ∧
      F*(r^p)^2 + 2 < J*(s^p)^2 := by
  obtain ⟨x,y,hx,xy,vy,yu,dv,apart,ab⟩ := scaled_sides d p G A B u v lp hg lt par e f
  obtain ⟨r,s,hr,hs,co,rs,h1,h2,_,_⟩ := split_power G x y p hg (by omega) dv apart
  obtain ⟨m,xm⟩ := h1
  obtain ⟨n,yn⟩ := h2
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at xm;omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at yn;omega
  have size : 3^2 ≤ (G*A)^p :=
    (Nat.pow_le_pow_left (show 3 ≤ G*A by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at e;omega
  have fx : d*m^2*(r^p)^2=d*x^2 := by rw [xm]; ring
  have jy : d*n^2*(s^p)^2=d*y^2 := by rw [yn]; ring
  have cross : d*m*n*G^p=d*(x*y) := by rw [xm,yn,rs,mul_pow];ring
  refine ⟨r,s,d*m^2,d*n^2,d*m*n,hr,hs,co,rs,by positivity,by positivity,by positivity,
    ?_,by ring,?_,?_⟩
  · apply Nat.mul_left_cancel (pow_pos hg p)
    linarith only [ab,cross]
  · rw [fx,jy,←mul_pow,←rs]
    rw [mul_pow] at e
    have h : d*y^2+d*x^2=d*u^2+2*d*(x*y) := by rw [yu];ring
    linarith only [h,e,cross]
  · rw [fx,jy,yu]
    have h : 2 < d*u^2 := by omega
    nlinarith only [h,Nat.zero_le (d*x*u)]

/-- Complete the square twice, keeping the signs prescribed by the ordering of u and v. -/
lemma norm_pair (P Q R S F J K : ℕ) (hR : 0 < R) (hS : 0 < S)
    (diff : P+4*K=Q) (coeff : F*J=K^2)
    (form : F*R^2+J*S^2+2=(P+2*K)*(R*S)) (orient : F*R^2+2 < J*S^2) :
    let M := P+2*K
    ∃ X Y : ℕ, 0 < X ∧ 0 < Y ∧ X+2*F*R = M*S ∧ Y+M*R = 2*J*S ∧
      X^2+8*F = P*Q*S^2 ∧ Y^2+8*J = P*Q*R^2 := by
  intro M
  have disc : M^2 = P*Q+4*(F*J) := by unfold M; rw [coeff,←diff];ring
  change F*R^2+J*S^2+2=M*(R*S) at form
  have lt : 2*F*R < M*S := by
    apply (Nat.mul_lt_mul_right hR).mp
    linarith only [form,orient]
  have gt : M*R < 2*J*S := by
    apply (Nat.mul_lt_mul_right hS).mp
    linarith only [form,orient]
  let X := M*S-2*F*R
  let Y := 2*J*S-M*R
  have ex : X+2*F*R = M*S := Nat.sub_add_cancel lt.le
  have ey : Y+M*R = 2*J*S := Nat.sub_add_cancel gt.le
  refine ⟨X,Y,Nat.sub_pos_of_lt lt,Nat.sub_pos_of_lt gt,ex,ey,?_,?_⟩
  · have sq : X^2 + 4*F*R*(M*S) = M^2*S^2+4*F^2*R^2 := by
      rw [←mul_pow,←ex]; ring
    linarith only [sq,congrArg (fun z => z*S^2) disc,congrArg (fun z => 4*F*z) form]
  · have sq : Y^2 + 4*J*S*(M*R) = M^2*R^2+4*J^2*S^2 := by
      rw [←mul_pow]
      have h : (Y+M*R)^2 = (2*J*S)^2 := by rw [ey]
      linarith only [h,congrArg (fun z => 2*z*(M*R)) ey]
    linarith only [sq,congrArg (fun z => z*R^2) disc,congrArg (fun z => 4*J*z) form]

/-- A positive difference of squares divisible by eight gives a gap of at least two. -/
lemma even_gap (X F W : ℕ) (pos : 0 < F) (eq : X^2+8*F=W^2) :
    W ≤ 2*F+1 := by
  have lt : X < W := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have gap : X+2 ≤ W := by
    by_contra! h
    rw [show W=X+1 by omega] at eq
    have : 8*F = 2*X+1 := by linarith only [eq]
    omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 2 ≤ W by omega)
  rw [ht] at eq
  have := Nat.pow_le_pow_left (show X ≤ t by omega) 2
  nlinarith only [eq,this,ht]

/-- For a square discriminant, the two gaps together bound the entire common scale. -/
lemma square_spacing (P Q R S F J K X Y Z : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hF : 0 < F) (hJ : 0 < J) (diff : P+4*K=Q) (coeff : F*J=K^2)
    (ex : X^2+8*F=P*Q*S^2) (ey : Y^2+8*J=P*Q*R^2) (sq : P*Q=Z^2) :
    Z*S ≤ 2*F+1 ∧ Z*R ≤ 2*J+1 ∧ 2*P*(R*S)<Q := by
  rw [sq,←mul_pow] at ex ey
  have hs := even_gap X F (Z*S) hF ex
  have hr := even_gap Y J (Z*R) hJ ey
  refine ⟨hs,hr,?_⟩
  have prod : P*Q*(R*S) ≤ (2*F+1)*(2*J+1) := by
    rw [sq,show Z^2*(R*S)=(Z*S)*(Z*R) by ring]
    exact Nat.mul_le_mul hs hr
  have bound : (2*F+1)*(2*J+1) ≤ 6*K^2+3 := by
    nlinarith only [coeff,Nat.mul_le_mul_left F hJ,Nat.mul_le_mul_left J hF,
      show 0 ≤ (F-1)*(J-1) from Nat.zero_le _,
      show (F-1)*(J-1)+F+J=F*J+1 by
        obtain ⟨f,h⟩ := Nat.exists_eq_add_of_le hF
        obtain ⟨j,k⟩ := Nat.exists_eq_add_of_le hJ
        rw [h,k,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left];ring]
  have k : 0 < K := by
    by_contra! h
    have := Nat.mul_pos hF hJ
    rw [show K=0 by omega] at coeff
    omega
  have le : 2*(6*K^2+3)<Q^2 := by
    have l := Nat.pow_le_pow_left (show 1+4*K ≤ Q by omega) 2
    nlinarith only [l,k,Nat.zero_le (K^2)]
  apply (Nat.mul_lt_mul_right hQ).mp
  linarith only [prod,bound,le]

/-- Recover a square gap by its smaller half-factor. -/
lemma split_gap (X F W : ℕ) (hx : 0 < X) (hf : 0 < F) (eq : X^2+8*F=W^2) :
    ∃ h ∈ (2*F).divisors, h < (2*F)/h ∧ h+2*F/h=W ∧ X+2*h=W := by
  have lt : X < W := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have modsq (n : ℕ) : n^2 % 2 = n % 2 := by
    rw [sq,Nat.mul_mod]
    have hx := Nat.mod_lt n (by decide : 0<2)
    interval_cases n%2 <;> decide
  have w := modsq W
  have x := modsq X
  let h := (W-X)/2
  have add : X+2*h=W := by unfold h; omega
  have ph : 0 < h := by omega
  have t : 2*F=h*(X+h) := by rw [←add] at eq; linarith only [eq]
  have div := Nat.div_eq_of_eq_mul_right ph t
  exact ⟨h,Nat.mem_divisors.mpr ⟨⟨X+h,t⟩,by positivity⟩,by omega,by omega,add⟩

/-- The opposite signs in the two square completions give determinant four. -/
lemma cross_gap (M F J R S X Y : ℕ) (ys : 0 < Y) (hs : 0 < S)
    (form : F*R^2+J*S^2+2=M*(R*S)) (ex : X+2*F*R=M*S) (ey : Y+M*R=2*J*S) :
    4 < X*R ∧ S ∣ X*R-4 ∧ Nat.gcd X S ∣ 4 := by
  have id : X*R=Y*S+4 := by
    linarith only [form,congrArg (fun t => t*R) ex,congrArg (fun t => t*S) ey]
  have d : Nat.gcd X S ∣ Y*S := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have gap := Nat.mul_pos ys hs
  refine ⟨by omega,?_,?_⟩
  · rw [id,Nat.add_sub_cancel]; exact dvd_mul_left _ _
  · rw [Nat.dvd_add_iff_right d,←id]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _

lemma pell_power (A B p S : ℕ) (odd : Odd p) :
    (A*B)*((A*B)^((p-1)/2)*S)^2 = A^p*B^p*S^2 := by
  obtain ⟨k,hk⟩ := odd
  rw [mul_pow _ S,←pow_mul,←mul_assoc,←pow_succ',show (p-1)/2*2+1=p by omega,mul_pow]

/-- The positive root on the first side is strictly larger than the elementary lower bound. -/
lemma lower_root (P F J K R S X : ℕ) (hF : 0 < F)
    (coeff : F*J=K^2) (orient : F*R^2+2 < J*S^2)
    (ex : X+2*F*R=(P+2*K)*S) :
    P*S < X := by
  have bound : (F*R)^2 < (K*S)^2 := by
    have e := Nat.mul_lt_mul_of_pos_left (show F*R^2<J*S^2 by omega) hF
    linarith only [e,congrArg (fun z => z*S^2) coeff]
  have lt : F*R < K*S := (Nat.pow_lt_pow_iff_left (show 2≠0 by decide)).mp bound
  linarith only [lt,ex]

/-- The difference of the normalized base powers is divisible by eight. -/
lemma even_K (d p G A B u v K : ℕ) (lp : 7 ≤ p)
    (par : Odd G ∨ (Even A ∧ Even B))
    (e : d*u^2+2=(G*A)^p) (f : d*v^2+2=(G*B)^p)
    (diff : A^p+4*K=B^p) : Even K := by
  rcases par with og|⟨ea,eb⟩
  · have mod8 (n : ℕ) (odd : Odd n) : n^2%8=1 := by
      rw [sq,Nat.mul_mod]
      rw [Nat.odd_iff] at odd
      have := Nat.mod_lt n (by decide : 0<8)
      have h : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
      rcases h with h|h|h|h <;> rw [h]
    have eq : (d*u^2)%8=(d*v^2)%8 := by
      rw [Nat.mul_mod,Nat.mul_mod d (v^2),mod8 u (odd_parameter d p _ u lp e),
        mod8 v (odd_parameter d p _ v lp f)]
    rw [mul_pow] at e f
    rw [←diff,mul_add,←e] at f
    have dv : 8 ∣ G^p*(4*K) := by omega
    have co : Nat.Coprime 8 (G^p) := ((Nat.coprime_two_left.mpr og).pow_left 3).pow_right p
    have := co.dvd_of_dvd_mul_left dv
    rw [Nat.even_iff]
    omega
  · have dv (z : ℕ) (hz : Even z) : 8 ∣ z^p :=
      dvd_trans (show 8 ∣ 2^p from pow_dvd_pow 2 (by omega : 3 ≤ p))
        (pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hz) _)
    have := dv A ea
    have := dv B eb
    rw [Nat.even_iff]
    omega

/-- Square product. Only the divisors F and h need to be enumerated for each p, A, B. -/
def H1 : Prop :=
  ∀ p A B w : ℕ, Nat.Prime p → 7 ≤ p → 0 < A → A < B → A*B=w^2 →
    let K := (B^p-A^p)/4
    let M := A^p+2*K
    A^p+4*K=B^p → Even K →
    ∀ F ∈ (K^2).divisors, ∀ h ∈ (2*F).divisors, h < 2*F/h →
    let S := (h+2*F/h)/w^p
    let R := (M*S-(w^p*S-2*h))/(2*F)
    let s := Nat.nthRoot p S
    let r := Nat.nthRoot p R
    w^p*S = h+2*F/h → w^p*S-2*h+2*F*R = M*S →
    0 < r → 0 < s → Nat.Coprime r s → 2 < r*s*A →
    ((Odd (r*s) ∧ Nat.Coprime A B) ∨ Nat.gcd A B=2) →
    2*A^p*(R*S)<B^p → w^p*R ≤ 2*(K^2/F)+1 →
    s^p = S → r^p ≠ R

/-- Nonsquare product. Exclude a second exact p-th power at the prescribed Pell coordinates. -/
def H2 : Prop :=
  ∀ p A B : ℕ, Nat.Prime p → 7 ≤ p → 0 < A → A < B → ¬(∃ w : ℕ, A*B=w^2) →
    let K := (B^p-A^p)/4
    let M := A^p+2*K
    A^p+4*K=B^p → Even K →
    ∀ F ∈ (K^2).divisors, ∀ s X : ℕ, 0 < s → 0 < X →
    let S := s^p
    X^2+8*F = (A*B)*((A*B)^((p-1)/2)*S)^2 →
    let R := (M*S-X)/(2*F)
    let r := Nat.nthRoot p R
    A^p*S < X → X+2*F*R = M*S → Nat.gcd X S ∣ 4 → 4 < X*R → S ∣ X*R-4 →
    0 < r → Nat.Coprime r s → 2 < r*s*A →
    ((Odd (r*s) ∧ Nat.Coprime A B) ∨ Nat.gcd A B=2) →
    r^p ≠ R

/-- Use exact integer roots to recover r and s under the corresponding test. -/
lemma no_pair (h1 : H1) (h2 : H2) (p A B r s F J K : ℕ)
    (pr : Nat.Prime p) (lp : 7 ≤ p) (hA : 0 < A) (lt : A < B)
    (hr : 0 < r) (hs : 0 < s) (co : Nat.Coprime r s) (big : 2 < r*s*A)
    (red : (Odd (r*s) ∧ Nat.Coprime A B) ∨ Nat.gcd A B=2)
    (hF : 0 < F) (hJ : 0 < J) (hK : 0 < K)
    (diff : A^p+4*K=B^p) (even : Even K) (coeff : F*J=K^2)
    (form : F*(r^p)^2+J*(s^p)^2+2=(A^p+2*K)*(r^p*s^p))
    (orient : F*(r^p)^2+2 < J*(s^p)^2) : False := by
  have ep : p ≠ 0 := by omega
  have k : (B^p-A^p)/4=K := by omega
  have mem : F ∈ (K^2).divisors := Nat.mem_divisors.mpr ⟨⟨J,coeff.symm⟩,by positivity⟩
  obtain ⟨X,Y,hX,hY,lx,ly,ex,ey⟩ := norm_pair (A^p) (B^p) (r^p) (s^p) F J K
    (pow_pos hr p) (pow_pos hs p) diff coeff form orient
  have divR : ((A^p+2*K)*s^p-X)/(2*F) = r^p :=
    Nat.div_eq_of_eq_mul_right (by positivity) (by omega)
  by_cases sq : ∃ w : ℕ, A*B=w^2
  · obtain ⟨w,hw⟩ := sq
    have wp : 0 < w := by
      have := Nat.mul_pos hA (hA.trans lt)
      by_contra! h
      rw [show w=0 by omega] at hw
      omega
    have square : A^p*B^p=(w^p)^2 := by
      rw [←mul_pow,hw,←pow_mul,←pow_mul,mul_comm 2 p]
    obtain ⟨_,bound,space⟩ := square_spacing (A^p) (B^p) (r^p) (s^p) F J K X Y (w^p)
      (pow_pos hA _) (pow_pos (hA.trans lt) _) hF hJ diff coeff ex ey square
    rw [square,←mul_pow] at ex
    obtain ⟨h,hh,hlt,sm,xx⟩ := split_gap X F (w^p*s^p) hX hF ex
    have divS : (h+2*F/h)/w^p = s^p := Nat.div_eq_of_eq_mul_right (pow_pos wp p) sm
    have de : w^p*s^p-2*h=X := by omega
    have he := h1 p A B w pr lp hA lt hw
    dsimp only at he
    rw [k] at he
    specialize he diff even F mem h hh hlt
    rw [divS,de,divR,Nat.nthRoot_pow ep,Nat.nthRoot_pow ep,
      Nat.div_eq_of_eq_mul_right hF coeff.symm] at he
    exact he sm.symm lx hr hs co big red space bound rfl rfl
  · obtain ⟨x4,d4,g4⟩ := cross_gap (A^p+2*K) F J (r^p) (s^p) X Y hY (pow_pos hs _) form lx ly
    have he := h2 p A B pr lp hA lt sq
    dsimp only at he
    rw [k] at he
    specialize he diff even F mem s X hs hX
    rw [pell_power A B p _ (pr.odd_of_ne_two (by omega)),divR,Nat.nthRoot_pow ep] at he
    have low := lower_root _ _ _ _ _ _ _ hF coeff orient lx
    exact he ex low lx g4 x4 d4 hr co big red rfl

lemma ordered (h1 : H1) (h2 : H2) (d p a b u v : ℕ) (hp : Nat.Prime p) (lp : 7 ≤ p)
    (ha : 2 < a) (ab : a < b) (e : d*u^2+2=a^p) (f : d*v^2+2=b^p) : False := by
  obtain ⟨G,A,B,hg,hA,lt,rfl,rfl,par⟩ := extract_bases a b ha ab
  have parity : Odd G ∨ (Even A ∧ Even B) :=
    par.imp (fun h => h.1) (fun h => ⟨h.1,h.2.1⟩)
  obtain ⟨r,s,F,J,K,hr,hs,co,rfl,hF,hJ,hK,diff,coeff,form,orient⟩ :=
    binary_form d p G A B u v lp hg lt parity ha e f
  exact no_pair h1 h2 p A B r s F J K hp lp hA lt hr hs co ha
    (par.imp id (fun h => h.2.2)) hF hJ hK diff
    (even_K d p _ A B u v K lp parity e f diff) coeff form orient

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2.H3 := by
  intro h1 h2 d p a b u v _ hp lp ha hb e f
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (ordered h1 h2 d p a b u v hp lp ha lt e f).elim
  · exact eq
  · exact (ordered h1 h2 d p b a v u hp lp hb gt f e).elim
end OMA.R_arxiv_1801_04770_R2_H3_R2
