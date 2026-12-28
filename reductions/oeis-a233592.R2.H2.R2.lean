import OMAReductions.R_oeis_a233592_R2

-- Credit: @czm111111
-- Source: https://oeis.org/A233592
/-!
# Recovering the last transient digit of a Blazys expansion

The terminal matrix argument through `word` is adapted from @StarrySky123123,
reductions/oeis-a233592.R2.H2.R1.H2.R1.lean, omitting the separation hypothesis.
See also @seionwon's board note 3152257 on the trace identity and the short words.
The orbit results in R2 are due to @lania980 and @Mapika (#124488).

Write (a,b;c,d) for the matrix BEFORE the last digit x, u=a+b, v=c+d.
Eliminating the radicand from the two adjacent rational approximations gives

    |k v² - m² u²| (v x + 2c) = 2m² u |ad - bc|.

The first factor is strictly between 0 and v². Its residue and sign are
known from the prefix and m. Thus there is at most one x, with no search
over digits, terminal periods or radicands. H1 and H2 are the open integer
tests in the two orientations of the prefix determinant.
-/

namespace OMA.R_oeis_a233592_R2_H2_R2

open OMA.S_oeis_a233592

private theorem separate {x : ℝ} (hx : Irrational x) {a b c d : ℕ}
    (h : (a:ℝ)*x+b = c*x+d) : a=c ∧ b=d := by
  have e : a = c := by
    by_contra bad
    apply hx.ne_rat (((d:ℚ)-b)/(a-c))
    push_cast
    have hne : (a:ℝ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast bad)
    exact (eq_div_iff hne).mpr (by linarith)
  subst c
  exact ⟨rfl,by exact_mod_cast add_left_cancel h⟩

/-- Compare coefficients after squaring the fractional linear relation. -/
private theorem coefficients {k m q A B C D : ℕ} {x t s : ℝ}
    (irr : Irrational x) (root : s^2 = k) (link : x = q*t)
    (rel : q*t^2=q*t+1)
    (eq : s*(C*t+D)=m*(A*t+B)) :
    k*(C*(C+2*D)) = m^2*(A*(A+2*B)) ∧
    k*(C^2+q*D^2) = m^2*(A^2+q*B^2) := by
  have sqe : (k:ℝ)*(C*t+D)^2=(m:ℝ)^2*(A*t+B)^2 := by
    rw [←root,←mul_pow,←mul_pow,eq]
  apply separate irr
  push_cast
  rw [link]
  linear_combination (q:ℝ)*sqe -
    ((k:ℝ)*C^2-(m:ℝ)^2*A^2)*rel

private theorem ratio {k m q A B C D : ℕ}
    (mk : 0 < m) (det : A*D ≠ B*C)
    (first : k*(C*(C+2*D)) = m^2*(A*(A+2*B)))
    (second : k*(C^2+q*D^2) = m^2*(A^2+q*B^2)) :
    q*(A*D+B*C+2*B*D)=2*A*C := by
  have elim : A*(A+2*B)*(C^2+q*D^2) = C*(C+2*D)*(A^2+q*B^2) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < m^2 by positivity)
    rw [← mul_assoc, ←first, mul_left_comm (m^2), ←second]
    ring
  have eq : (A*D)*(q*(A*D+B*C+2*B*D))+(B*C)*(2*A*C) =
      (A*D)*(2*A*C)+(B*C)*(q*(A*D+B*C+2*B*D)) := by
    linear_combination elim
  have ex := congrArg (fun n : ℕ => (n:ℤ)) eq
  push_cast at ex
  have zero : ((A:ℤ)*D-B*C)*(q*(A*D+B*C+2*B*D)-2*A*C) = 0 := by
    linear_combination ex
  have hne : (A:ℤ)*D - B*C ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast det)
  have ans := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hne)
  exact_mod_cast ans

/-- Two digits after m would give a nonzero multiple of the second
digit strictly smaller than that digit. -/
private theorem no_two {a d q : ℕ} (ap : 0 < a) (dq : d < q)
    (eq : q*((a+1)*d*a + a*(a*d) + 2*a*a) = 2*((a+1)*d)*(a*d)) : False := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le dq.le
  have sp : 0 < s := by omega
  have E : d*(2*a+s*(2*a+1))+2*a*s = d*d := by
    apply Nat.eq_of_mul_eq_mul_left ap
    linear_combination eq
  have hp : 0<2*a*s := by positivity
  have le : 2*a+s*(2*a+1)<d := Nat.lt_of_mul_lt_mul_left (by omega : d*(2*a+s*(2*a+1))<d*d)
  have dv : d ∣ 2*a*s := (Nat.dvd_add_right (dvd_mul_right d _)).mp
    (E.symm ▸ dvd_mul_right d d)
  have := Nat.le_of_dvd hp dv
  nlinarith

private theorem walk_step {s m a b c d u v t : ℝ}
    (rel : s*(c*t+d)=m*(a*t+b)) (recn : t*(u*v)=u*v+1) :
    s*((c+d)*u*v+c) = m*((a+b)*u*v+a) := by
  linear_combination (u*v)*rel - (s*c-m*a)*recn

private theorem digit_step {k : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k) (i : ℕ) :
    r k i = (b k i:ℝ)*(1+1/r k (i+1)) := by
  have hd : (0:ℝ) < b k i := by exact_mod_cast Sykora.digit_pos hk hs i
  change r k i = (b k i:ℝ)*(1+1/((b k i:ℝ)/(r k i-b k i)))
  rw [one_div,inv_div,mul_add,mul_one,mul_div_cancel₀ _ hd.ne']
  ring

private theorem walk {k m : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (start : b k 0 = m)
    (d A B C D : ℕ → ℕ) (ed : ∀ i, (d i : ℝ) = b k (i+1))
    (init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (up : ∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) (n : ℕ) :
    let t := 1 + 1/r k (n+1)
    r k 0 * (C n*t + D n) = m*(A n*t+B n) := by
  induction n with
  | zero =>
    obtain ⟨ha,hb,hc,hd⟩ := init
    simpa [ha,hb,hc,hd,start] using digit_step hk hs 0
  | succ i ih =>
    dsimp only at ih ⊢
    obtain ⟨ha,hb,hc,hd⟩ := up i
    rw [ha,hb,hc,hd]
    push_cast
    apply walk_step ih
    rw [ed,←digit_step hk hs (i+1)]
    have p : 0 < r k (i+1) := lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs (i+1)).2
    field_simp

private theorem det {d A B C D : ℕ → ℕ} (pos : ∀ i, 0 < d i)
    (init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (up : ∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) (n : ℕ) :
    A n * D n ≠ B n * C n := by
  induction n with
  | zero => simp [init.1,init.2.1,init.2.2.1,init.2.2.2]
  | succ i ih =>
    obtain ⟨ha,hb,hc,hd⟩ := up i
    rw [ha,hb,hc,hd]
    intro e
    apply ih
    apply Nat.eq_of_mul_eq_mul_left (pos i)
    symm
    linear_combination e

private theorem first_hit {k q : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k) (hq : 0 < q)
    (n : ℕ) (hit : r k (n+1)^2 = (q:ℝ)*(r k (n+1)+1))
    (before : r k n ^ 2 ≠ (q:ℝ)*(r k n+1)) :
    (b k n:ℝ) < q ∧ r k (n+1) = (q:ℝ)*(1+1/r k (n+1)) ∧
    (q:ℝ)*(1+1/r k (n+1))^2 = q*(1+1/r k (n+1))+1 := by
  let x := r k (n+1)
  have xp : 0 < x := lt_of_lt_of_le zero_lt_one (Sykora.orbit hk hs _).2
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  change x^2=(q:ℝ)*(x+1) at hit
  have link : x=q*(1+1/x) := by field_simp; nlinarith only [hit]
  have lo : (q:ℝ)<x := by nlinarith
  have hi : x < (q:ℝ)+1 := by nlinarith
  have digit : b k (n+1) = q := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨lo.le,hi⟩
  refine ⟨?_,link,?_⟩
  · have le := (Sykora.digit_mono hk hs (Nat.le_succ n)).trans_eq digit
    have ne : b k n ≠ (q:ℤ) := by
      intro eq
      have e : r k n = x := by rw [digit_step hk hs n,eq,Int.cast_natCast]; exact link.symm
      exact before (by rw [e]; exact hit)
    exact_mod_cast lt_of_le_of_ne le ne
  · change (q:ℝ)*(1+1/x)^2=q*(1+1/x)+1
    rw [sq,←mul_assoc,←link]
    field_simp

private theorem word {k q m : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k) (mp : 0 < m)
    (digit : b k 0 = m) (hq : 0 < q)
    (hit : ∃ i, r k i ^ 2 = (q:ℝ)*(r k i + 1)) :
    ∃ (n : ℕ) (d A B C D : ℕ → ℕ),
      Monotone d ∧ m ≤ d 0 ∧ 0 < n ∧ d (n-1) < q ∧
      (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) ∧
      (∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
        C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) ∧
      q*(A n*D n+B n*C n+2*B n*D n)=2*A n*C n ∧
      k*(C n*(C n+2*D n))=m^2*(A n*(A n+2*B n)) := by
  classical
  let i := Nat.find hit
  have eq : r k i ^ 2 = (q:ℝ)*(r k i+1) := Nat.find_spec hit
  have sq0 : r k 0 ^ 2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have nz : i ≠ 0 := by
    intro hi
    rw [hi,sq0] at eq
    have e : (q:ℝ)*r k 0+q=(0:ℕ)*r k 0+k := by push_cast; linarith
    have := (separate (Sykora.orbit hk hs 0).1 e).1
    omega
  obtain ⟨n,ei⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [ei] at eq
  have prev : r k n ^ 2 ≠ (q:ℝ)*(r k n+1) := by
    exact Nat.find_min hit (show n < i by omega)
  obtain ⟨small,link,rel⟩ := first_hit hk hs hq n eq prev
  let d := fun l : ℕ => (b k (l+1)).toNat
  have cast (l : ℕ) : (d l:ℤ) = b k (l+1) :=
    Int.toNat_of_nonneg (Sykora.digit_pos hk hs _).le
  have castR (l : ℕ) : (d l : ℝ) = b k (l+1) := by exact_mod_cast cast l
  have pos (l : ℕ) : 0 < d l := by
    have := cast l
    have := Sykora.digit_pos hk hs (l+1)
    omega
  have mono : Monotone d := by
    intro x y h
    exact Int.toNat_le_toNat (Sykora.digit_mono hk hs (Nat.succ_le_succ h))
  have first : m ≤ d 0 := by
    have := Sykora.digit_mono hk hs (show 0 ≤ 0+1 by omega)
    have := cast 0
    omega
  let M := Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (1,0,0,1)
    (fun l v => ((v.1+v.2.1)*d l,v.1,(v.2.2.1+v.2.2.2)*d l,v.2.2.1))
  let A := fun l => (M l).1
  let B := fun l => (M l).2.1
  let C := fun l => (M l).2.2.1
  let D := fun l => (M l).2.2.2
  have init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1 := ⟨rfl,rfl,rfl,rfl⟩
  have up (l : ℕ) : A (l+1)=(A l+B l)*d l ∧ B (l+1)=A l ∧
      C (l+1)=(C l+D l)*d l ∧ D (l+1)=C l := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨eq₁,eq₂⟩ := coefficients (Sykora.orbit hk hs (n+1)).1 sq0 link rel
    (walk hk hs digit d A B C D castR init up n)
  have qeq := ratio mp (det pos init up n) eq₁ eq₂
  have np : 0 < n := by
    by_contra! hn
    have : n=0 := by omega
    rw [this,init.1,init.2.1,init.2.2.1] at eq₁
    simp at eq₁
    exact (show 0 < m^2 by positivity).ne eq₁
  have lt : d (n-1) < q := by
    have h : (d (n-1):ℝ) < q := by rw [castR,Nat.sub_add_cancel np];exact small
    exact_mod_cast h
  exact ⟨n,d,A,B,C,D,mono,first,np,lt,init,up,qeq,eq₁⟩

private theorem bounds {d A B C D : ℕ → ℕ} (mono : Monotone d) (p : 0 < d 0)
    (init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
    (up : ∀ i, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) (j : ℕ) (hj : 1 ≤ j) :
    0 < A j ∧ B j ≤ A j ∧ D j ≤ C j ∧ d 0 ≤ C j ∧
    A j ≤ 2*C j ∧ A j+B j ≤ 2*(C j+D j) ∧
    A j*D j ≤ B j*C j+C j ∧ B j*C j ≤ A j*D j+C j := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨a,b,c,e⟩ := up 0
    obtain ⟨a0,b0,c0,e0⟩ := init
    simp only [a0,b0,c0,e0,one_mul,add_zero,zero_add] at a b c e
    simp only [a,b,c,e,mul_zero,one_mul]
    omega
  | succ j _ ih =>
    obtain ⟨a,b,c,e⟩ := up j
    obtain ⟨ap,_,_,cp,ac,uv,l,r⟩ := ih
    have jp : 1 ≤ d j := p.trans_le (mono (Nat.zero_le _))
    have au : A j ≤ (A j+B j)*d j :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ jp)
    have cv : C j ≤ (C j+D j)*d j :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ jp)
    rw [a,b,c,e]
    refine ⟨ap.trans_le au,au,cv,cp.trans cv,Nat.mul_le_mul_right _ uv |>.trans_eq
      (mul_assoc ..),?_,?_,?_⟩
    · nlinarith only [Nat.mul_le_mul_right (d j) uv,ac]
    · nlinarith only [Nat.mul_le_mul_right (d j) r, Nat.zero_le (D j * d j)]
    · nlinarith only [Nat.mul_le_mul_right (d j) l, Nat.zero_le (D j * d j)]

private theorem big_last {a b c d x q : ℕ} (ap : 0 < a) (cp : 0 < c)
    (ba : b ≤ a) (dc : d ≤ c) (small : x < q)
    (trace : q*(((a+b)*c+a*(c+d))*x+2*a*c)=2*((a+b)*(c+d))*x^2) :
    2 ≤ x := by
  by_contra! hx
  interval_cases x
  · simp at trace
    have qp : 0 < q := by omega
    exact (by positivity : 0 < q * (2*a*c)).ne' (by simpa using trace)
  · have q2 : 2 ≤ q := by omega
    have pos : 0 < a*c := by positivity
    nlinarith only [trace,Nat.mul_le_mul ba dc,pos,
      Nat.mul_le_mul_right (((a+b)*c+a*(c+d))*1+2*a*c) q2]

private theorem rem_top {M L k e : ℕ} (eq : k*M = L + e)
    (ep : 0 < e) (em : e < M) : M - L % M = e := by
  cases k with
  | zero => simp at eq; omega
  | succ k =>
    rw [Nat.succ_mul] at eq
    have h : L = (M-e) + k*M := by omega
    rw [h,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : M-e < M)]
    omega

/-- A signed discrepancy uniquely determines the last digit once its residue
modulo v² is known. R and S are the two numerator products in decreasing order,
and P and Q are the diagonal products of the prefix in the same order. -/
private theorem error_bound {m u v c x P Q R S : ℕ}
    (mp : 0 < m) (up : 0 < u) (uv : u ≤ 2*v)
    (mc : m^2 ≤ c) (cv : c < v) (x2 : 2 ≤ x)
    (pq : Q < P) (gap : P ≤ Q+c)
    (eq : R*(v*x+2*c) + 2*m^2*u*Q = S*(v*x+2*c) + 2*m^2*u*P) :
    ∃ e : ℕ, 0 < e ∧ e < v^2 ∧ R = S+e ∧
      2*m^2*u*(P-Q) = e*(v*x+2*c) := by
  have vp : 0 < v := by omega
  have hp : 0 < 2*m^2*u := by positivity
  have sr : S < R := Nat.lt_of_mul_lt_mul_right
    (show S*(v*x+2*c) < R*(v*x+2*c) by
      have := Nat.mul_lt_mul_of_pos_left pq hp
      omega)
  obtain ⟨e,re⟩ := Nat.exists_eq_add_of_le sr.le
  have ep : 0 < e := by omega
  have ee : 2*m^2*u*(P-Q) = e*(v*x+2*c) := by
    rw [re,add_mul] at eq
    rw [Nat.mul_sub]
    omega
  refine ⟨e,ep,?_,re,ee⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=v*x+2*c)
  rw [←ee]
  calc
    _ ≤ 2*v*(2*v)*c :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mc.trans cv.le)) uv) (by omega)
    _ = v^2*(4*c) := by ring
    _ < v^2*(v*x+2*c) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      nlinarith only [cv,Nat.mul_le_mul_left v x2]

private theorem recover {e v W c x : ℕ} (ep : 0 < e) (vp : 0 < v)
    (eq : W = e*(v*x+2*c)) : (W/e-2*c)/v = x := by
  rw [eq,Nat.mul_div_cancel_left _ ep,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ vp]

private theorem balance {k m a b c d x : ℕ} (xp : 0 < x)
    (eq : k*((c+d)*x*((c+d)*x+2*c)) = m^2*((a+b)*x*((a+b)*x+2*a))) :
    k*(c+d)^2*((c+d)*x+2*c) + 2*m^2*(a+b)*(b*c) =
    m^2*(a+b)^2*((c+d)*x+2*c) + 2*m^2*(a+b)*(a*d) := by
  apply Nat.eq_of_mul_eq_mul_left xp
  linear_combination (c+d) * eq

/-- The positive determinant case. The prefix and m fix the entire test. -/
def H1 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ f A B C D : ℕ → ℕ, Monotone f →
    (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) →
    (∀ i < j, A (i+1)=(A i+B i)*f i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*f i ∧ D (i+1)=C i) →
    ∀ m : ℕ, 0 < m → m ≤ f 0 →
    let a := A j
    let b := B j
    let c := C j
    let d := D j
    let u := a+b
    let v := c+d
    let e := v^2 - m^2*u^2 % v^2
    let W := 2*m^2*u*(a*d-b*c)
    let x := (W/e-2*c)/v
    let T := (u*c+a*v)*x+2*a*c
    b*c < a*d → 0 < e → e < v^2 → W = e*(v*x+2*c) →
    f (j-1) ≤ x → 2 ≤ x → x*T < 2*(u*v)*x^2 → ¬ T ∣ u*v*x^2

/-- The negative determinant case. The prefix and m fix the entire test. -/
def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ f A B C D : ℕ → ℕ, Monotone f →
    (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) →
    (∀ i < j, A (i+1)=(A i+B i)*f i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*f i ∧ D (i+1)=C i) →
    ∀ m : ℕ, 0 < m → m ≤ f 0 →
    let a := A j
    let b := B j
    let c := C j
    let d := D j
    let u := a+b
    let v := c+d
    let e := m^2*u^2 % v^2
    let W := 2*m^2*u*(b*c-a*d)
    let x := (W/e-2*c)/v
    let T := (u*c+a*v)*x+2*a*c
    a*d < b*c → 0 < e → e < v^2 → W = e*(v*x+2*c) →
    f (j-1) ≤ x → 2 ≤ x → x*T < 2*(u*v)*x^2 → ¬ T ∣ u*v*x^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a233592_R2.H2 := by
  intro plus minus
  have long_word
      {k m q j : ℕ} {f A B C D : ℕ → ℕ} (hj : 2 ≤ j)
      (mono : Monotone f) (mp : 0 < m) (ma : m ≤ f 0) (ev : Even q) (small : f j < q)
      (init : A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1)
      (up : ∀ i, A (i+1)=(A i+B i)*f i ∧ B (i+1)=A i ∧
        C (i+1)=(C i+D i)*f i ∧ D (i+1)=C i)
      (terminal : q*(A (j+1)*D (j+1)+B (j+1)*C (j+1)+2*B (j+1)*D (j+1)) =
        2*A (j+1)*C (j+1))
      (eq : k*(C (j+1)*(C (j+1)+2*D (j+1))) = m^2*(A (j+1)*(A (j+1)+2*B (j+1)))) :
      False := by
    let a := A j
    let b := B j
    let c := C j
    let d := D j
    let u := a+b
    let v := c+d
    let x := f j
    let T := (u*c+a*v)*x+2*a*c
    have fp : 0 < f 0 := mp.trans_le ma
    have pos (i : ℕ) : 0 < f i := fp.trans_le (mono (Nat.zero_le i))
    obtain ⟨ap,ba,dc,cp,_,uv,l,r⟩ := bounds mono fp init up j (by omega)
    have lower : m^2 ≤ c ∧ c < v := by
      have i : j = j-1+1 := by omega
      have h := (bounds mono fp init up (j-1) (by omega)).2.2.2.1
      have z := (up (j-1)).2.2
      rw [←i] at z
      unfold v c d
      constructor
      · rw [z.1,sq]
        exact Nat.mul_le_mul (ma.trans (h.trans (Nat.le_add_right _ _)))
          (ma.trans (mono (Nat.zero_le _)))
      · rw [z.2]
        omega
    have vp : 0 < v := Nat.zero_lt_of_lt lower.2
    have cp' : 0 < c := fp.trans_le cp
    have up' : 0 < u := ap.trans_le (Nat.le_add_right _ _)
    obtain ⟨ax,bx,cx,dx⟩ := up j
    rw [ax,bx,cx,dx] at terminal
    rw [ax,bx,cx,dx] at eq
    have trace : q*T = 2*(u*v)*x^2 := by
      unfold T u v a b c d x
      linear_combination terminal
    have x2 : 2 ≤ x := big_last ap cp' ba dc small trace
    have xp : 0 < x := by omega
    have tp : 0 < T := by unfold T; positivity
    have grow : x*T < 2*(u*v)*x^2 := (Nat.mul_lt_mul_of_pos_right small tp).trans_eq trace
    have dvd : T ∣ u*v*x^2 := by
      obtain ⟨h,he⟩ := ev
      refine ⟨h,?_⟩
      rw [he,add_mul] at trace
      rw [mul_comm T]
      rw [mul_assoc 2] at trace
      omega
    have eq' : k*v^2*(v*x+2*c) + 2*m^2*u*(b*c) =
        m^2*u^2*(v*x+2*c) + 2*m^2*u*(a*d) :=
      balance (a:=a) (b:=b) (c:=c) (d:=d) xp eq
    have last : f (j-1) ≤ x := mono (Nat.sub_le _ _)
    rcases lt_or_gt_of_ne (det pos init up j) with neg | posdet
    · obtain ⟨e,ep,em,es,ee⟩ := error_bound mp up' uv lower.1 lower.2 x2 neg r eq'.symm
      have rem : m^2*u^2 % v^2 = e := by
        rw [es,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt em]
      have test := minus j hj f A B C D mono init (fun i _ => up i) m mp ma
      dsimp only at test
      rw [rem] at test
      have no := test neg ep em
      rw [recover ep vp ee] at no
      exact no ee last x2 grow dvd
    · obtain ⟨e,ep,em,es,ee⟩ := error_bound mp up' uv lower.1 lower.2 x2 posdet l eq'
      have rem : v^2 - m^2*u^2 % v^2 = e := rem_top es ep em
      have test := plus j hj f A B C D mono init (fun i _ => up i) m mp ma
      dsimp only at test
      rw [rem] at test
      have no := test posdet ep em
      rw [recover ep vp ee] at no
      exact no ee last x2 grow dvd
  intro k q hk hs ev _ tail
  obtain ⟨N,hN⟩ := tail
  have digit := hN N le_rfl
  have period : ∃ p > 0, ∀ i ≥ N, b k (i+p) = b k i :=
    ⟨1, by decide, fun i hi => (hN _ (by omega)).trans (hN _ hi).symm⟩
  have qp : 0 < q := by
    have h := Sykora.digit_pos hk hs N
    rw [digit] at h
    exact_mod_cast h
  have hit : r k N ^ 2 = (q:ℝ)*(r k N + 1) := by
    have h := Sykora.fixed_quad hk hs period
    dsimp only at h
    rw [digit] at h
    push_cast at h
    linarith
  let m := (b k 0).toNat
  have h0 := Sykora.digit_pos hk hs 0
  have init_digit : b k 0 = (m : ℤ) := (Int.toNat_of_nonneg h0.le).symm
  have mp : 0 < m := by omega
  obtain ⟨n,f,A,B,C,D,mono,ma,np,small,init,up,trace,eq⟩ :=
    word hk hs mp init_digit qp ⟨N,hit⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt np)
  change f j < q at small
  simp only [Nat.succ_eq_add_one] at eq trace
  by_cases hj : 2 ≤ j
  · exact (long_word hj mono mp ma ev small init up trace eq).elim
  have ap : 0 < f 0 := mp.trans_le ma
  obtain ⟨a0,b0,c0,d0⟩ := init
  obtain ⟨a1,b1,c1,d1⟩ := up 0
  simp only [a0,b0,c0,d0,zero_add,add_zero,one_mul] at a1 b1 c1 d1
  interval_cases j
  · simp only [a1,b1,c1,d1,mul_zero,one_mul,zero_add,add_zero] at trace eq
    have qeq : q = 2*f 0 := Nat.eq_of_mul_eq_mul_right ap trace
    refine ⟨m,?_⟩
    rw [qeq]
    apply Nat.eq_of_mul_eq_mul_left ap
    linear_combination 2 * eq
  · obtain ⟨a2,b2,c2,d2⟩ := up 1
    simp only [a1,b1,c1,d1,add_zero] at a2 b2 c2 d2
    rw [a2,b2,c2,d2] at trace
    exact (no_two ap small trace).elim

end OMA.R_oeis_a233592_R2_H2_R2
