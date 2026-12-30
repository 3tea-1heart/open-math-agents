import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1

/-!
An arbitrary balanced R2 prefix, one arbitrary inverse exponent, and a
contracting R1 suffix construct smaller positive unit seeds. Retain the
inherited mixed-ladder exclusion and remove the stronger new family,
splitting the remaining inputs by exact ternary-depth groups.
-/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1
open Function CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2

private theorem pow3Odd (k : ℕ) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem r1 (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (x y : ℕ) (hy : y%2=1) (he : 3*y+1=2*x) :
    f^[2] y=x := by
  change f (f y)=x
  rw [fo y hy,he,fe (2*x) (by omega)]
  omega

private theorem r2 (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (x y : ℕ) (hy : y%2=1) (he : 3*y+1=4*x) :
    f^[3] y=x := by
  change f (f (f y))=x
  rw [fo y hy,he,fe (4*x) (by omega),show 4*x/2=2*x by omega,fe (2*x) (by omega)]
  omega

private theorem r2Ladder (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (k u : ℕ) (hu : u%2=0) :
    f^[3*k] (4^k*u+1)=3^k*u+1 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hy : (4^(k+1)*u+1)%2=1 := by
      rw [Nat.add_mod,Nat.mul_mod,hu]
      simp
    have hs := r2 f fe fo (4^k*(3*u)+1) (4^(k+1)*u+1) hy (by rw [pow_succ]; ring)
    have hu' : (3*u)%2=0 := by simp [Nat.mul_mod,hu]
    rw [show 3*(k+1)=3*k+3 by omega,Function.iterate_add_apply,hs,ih (3*u) hu',pow_succ]
    ring

private theorem r1Ladder (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (l v : ℕ) (hv : v%2=0) (hvp : 0 < v) :
    f^[2*l] (2^l*v-1)=3^l*v-1 := by
  induction l generalizing v with
  | zero => simp
  | succ l ih =>
    have ha : 0 < 2^l*v:=by positivity
    have hpos : 0 < 2^(l+1)*v:=by positivity
    have hmod : 2^(l+1)*v%2=0 := by simp [Nat.mul_mod,hv]
    have hy : (2^(l+1)*v-1)%2=1 := by omega
    have hEq : 3*(2^(l+1)*v-1)+1=2*(2^l*(3*v)-1) := by
      rw [show 2^(l+1)*v=2*(2^l*v) by rw [pow_succ];ring,
          show 2^l*(3*v)=3*(2^l*v) by ring]
      omega
    have hs := r1 f fe fo (2^l*(3*v)-1) _ hy hEq
    have hv' : (3*v)%2=0 := by simp [Nat.mul_mod,hv]
    rw [show 2*(l+1)=2*l+2 by omega,Function.iterate_add_apply,hs,ih (3*v) hv' (by omega),pow_succ]
    congr 1
    ring

/-- A valid affine inverse prefix of arbitrary finite length followed by
    a positive contracting R1 suffix gives a strictly smaller unit seed. -/
private theorem suffixTransport (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (q E l n a v C p : ℕ) (ha : a%2=1) (hl : 0 < l)
    (hprefix : f^[p] a=n)
    (hp : 3^q*a+C=2^E*n)
    (hv : a+1=3^l*v)
    (hu : (2^l*v)%3≠1)
    (hs : 2^(E+l)≤3^(q+l)) :
    ∃ m : ℕ, (0 < m) ∧ (m < n) ∧ (m % 3 ≠ 0) ∧ f^[p+2*l] m=n := by
  have hvp : 0 < v:=by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at hv
    omega
  have hve : v%2=0 := by
    have h : (a+1)%2=0 := by omega
    rw [hv,Nat.mul_mod,pow3Odd,one_mul,Nat.mod_mod] at h
    exact h
  let m:=2^l*v-1
  have hm : m+1=2^l*v:=by
    dsimp [m]
    have hh : 0 < 2^l*v:=by positivity
    omega
  have hm0 : 0 < m := by
    have h1 := Nat.mul_le_mul_right v (Nat.succ_le_of_lt (by positivity : 0 < 2^l))
    simp only [Nat.one_mul] at h1
    omega
  have hm3 : m%3≠0:=by
    intro h
    have hh : (m+1)%3=1:=by rw [Nat.add_mod,h]
    exact hu (hm ▸ hh)
  have ha' : 3^l*v-1=a:=by omega
  have hprod : 3^(q+l)*(m+1)+2^l*C=2^(E+l)*n+2^l*3^q:=by
    rw [hm,pow_add,pow_add]
    have hh : 3^q*3^l*(2^l*v)+2^l*C=2^l*(3^q*(3^l*v)+C):=by ring
    rw [hh,←hv]
    calc
      _=2^l*((3^q*a+C)+3^q):=by ring
      _=_:=by rw [hp];ring
  have hpow : 2^l < 3^l:=Nat.pow_lt_pow_left (by decide) hl.ne'
  have hlt : 3^(q+l)*(m+1) < 3^(q+l)*(n+1) := calc
    _≤3^(q+l)*(m+1)+2^l*C:=Nat.le_add_right _ _
    _=2^(E+l)*n+2^l*3^q:=hprod
    _≤3^(q+l)*n+2^l*3^q:=Nat.add_le_add_right (Nat.mul_le_mul_right n hs) _
    _ < 3^(q+l)*n+3^l*3^q:=Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hpow (by positivity)) _
    _=_:=by rw [pow_add];ring
  have hmn := (Nat.mul_lt_mul_left (by positivity : 0 < 3^(q+l))).mp hlt
  refine ⟨m,hm0,by omega,hm3,?_⟩
  rw [Function.iterate_add_apply]
  change f^[p] (f^[2*l] (2^l*v-1))=n
  rw [r1Ladder f fe fo l v hve hvp,ha',hprefix]

private theorem evenHalves (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (e x : ℕ) : f^[e] (2^e*x)=x := by
  induction e with
  | zero => simp
  | succ e ih =>
    have he : 2^(e+1)*x=2*(2^e*x) := by rw [pow_succ];ring
    rw [he,Function.iterate_succ_apply,fe _ (by omega),show 2*(2^e*x)/2=2^e*x by omega,ih]

private theorem inverseExponent (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (e x y : ℕ) (hy : y%2=1) (he : 3*y+1=2^e*x) :
    f^[e+1] y=x := by
  rw [Function.iterate_succ_apply,fo y hy,he,evenHalves f fe]



/-- Balanced R2 ladder, then arbitrary inverse exponent, then R1 suffix.
This keeps arbitrary initial ternary depth and arbitrary exponent independently. -/
private theorem mixedArbitrary (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (n k e l u v : ℕ) (hnodd : n%2=1) (he : 0 < e) (hl : 0 < l)
    (hn : n=3^k*u+1)
    (hlink : 2^e*(4^k*u+1)+2=3^(l+1)*v)
    (hunit : (2^l*v)%3≠1)
    (hs : 4^k*2^(e+l)≤3^(k+l+1)) :
    ∃ m : ℕ, (0 < m) ∧ (m < n) ∧ (m % 3 ≠ 0) ∧
      f^[3*k+e+1+2*l] m=n := by
  have hu : u%2=0 := by
    rw [hn,Nat.add_mod,Nat.mul_mod,pow3Odd] at hnodd
    omega
  let a:=4^k*u+1
  let b:=3^l*v-1
  have hvp : 0 < v:=by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at hlink
    omega
  have heven : 2^e%2=0:=by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [pow_succ,Nat.mul_mod]
    simp
  have hve : v%2=0 := by
    have h : (2^e*(4^k*u+1)+2)%2=0:=by rw [Nat.add_mod,Nat.mul_mod,heven];simp
    rwa [hlink,Nat.mul_mod,pow3Odd,one_mul,Nat.mod_mod] at h
  have hb : b+1=3^l*v := by
    dsimp [b]
    have h : 0 < 3^l*v := by positivity
    omega
  have hbodd : b%2=1:=by
    have h : (3^l*v)%2=0:=by rw [Nat.mul_mod,hve];simp
    omega
  have hbEq : 3*b+1=2^e*a := by
    rw [pow_succ] at hlink
    have hm : 3*(b+1)=(3^l*3)*v:=by rw [hb];ring
    change 3*b+1=2^e*(4^k*u+1)
    omega
  have hpre1 := r2Ladder f fe fo k u hu
  have hpre2 := inverseExponent f fe fo e a b hbodd hbEq
  have hpath : f^[3*k+e+1] b=n:=by
    rw [show 3*k+e+1=3*k+(e+1) by omega,Function.iterate_add_apply,hpre2]
    exact hpre1.trans hn.symm
  have hle : 3^k≤4^k := Nat.pow_le_pow_left (by decide) _
  have haff0 : 3^k*a+(4^k-3^k)=4^k*n := by
    calc
      _=4^k*(3^k*u)+(3^k+(4^k-3^k)):=by dsimp [a];ring
      _=4^k*(3^k*u)+4^k:=by rw [Nat.add_sub_of_le hle]
      _=_:=by rw [hn];ring
  have haff : 3^(k+1)*b+(2^e*(4^k-3^k)+3^k)=2^(2*k+e)*n := calc
    _=3^k*(3*b+1)+2^e*(4^k-3^k):=by rw [pow_succ];ring
    _=2^e*(3^k*a+(4^k-3^k)):=by rw [hbEq];ring
    _=2^e*4^k*n:=by rw [haff0];ring
    _=_:=by rw [show (4:ℕ)=2^2 by decide,←pow_mul,pow_add];ring
  have hsl : 2^((2*k+e)+l)≤3^((k+1)+l):=by
    rw [show 2*k+e+l=2*k+(e+l) by omega,pow_add,pow_mul,
      show k+1+l=k+l+1 by omega]
    exact hs
  exact suffixTransport f fe fo (k+1) (2*k+e) l n b v _ (3*k+e+1)
    hbodd hl hpath haff hb hunit hsl

private theorem oddResidue (n : ℕ) (hr : n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ)) : n%2=1 := by
  have hfinite : (([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ)).all (fun r => r%2=1) = true := by decide
  have h := List.all_eq_true.mp hfinite (n%4608) hr
  change decide ((n%4608)%2=1)=true at h
  have h : (n%4608)%2=1 := of_decide_eq_true h
  change (n%4608)%2=1 at h
  rwa [Nat.mod_mod_of_dvd n (by decide : 2∣4608)] at h

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) → n%9=1 → n%27=1 →
    (∀ k l u v : ℕ, n=3^k*u+1 → 0 < l → 4^k*2^l≤3^(k+l) →
      4^k*u+2=3^l*v → (2^l*v)%3≠1 → False) →
    (∀ k e l u v : ℕ, 3≤e → 0 < l → n=3^k*u+1 →
      4^k*2^(e+l)≤3^(k+l+1) → 2^e*(4^k*u+1)+2=3^(l+1)*v →
      (2^l*v)%3≠1 → False) →
    (∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ collatzStep^[i] n = collatzStep^[j] m)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) → n%9=1 → n%27≠1 →
    (∀ k l u v : ℕ, n=3^k*u+1 → 0 < l → 4^k*2^l≤3^(k+l) →
      4^k*u+2=3^l*v → (2^l*v)%3≠1 → False) →
    (∀ k e l u v : ℕ, 3≤e → 0 < l → n=3^k*u+1 →
      4^k*2^(e+l)≤3^(k+l+1) → 2^e*(4^k*u+1)+2=3^(l+1)*v →
      (2^l*v)%3≠1 → False) →
    (∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ collatzStep^[i] n = collatzStep^[j] m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn hr h9 hprev
  have hodd := oddResidue n hr
  classical
  by_cases hc : ∃ k e l u v : ℕ, (3 ≤ e) ∧ (0 < l) ∧ n=3^k*u+1 ∧
    4^k*2^(e+l)≤3^(k+l+1) ∧ 2^e*(4^k*u+1)+2=3^(l+1)*v ∧ (2^l*v)%3≠1
  · obtain ⟨k,e,l,u,v,he,hl,hnu,hs,hlink,hunit⟩ := hc
    obtain ⟨m,hm,hmn,hm3,hmeet⟩ := mixedArbitrary collatzStep
      (fun _ h => collatzStep_even h) (fun _ h => collatzStep_odd h)
      n k e l u v hodd (by omega) hl hnu hlink hunit hs
    exact Or.inr ⟨m,0,3*k+e+1+2*l,hm,hmn,hm3,by simpa using hmeet.symm⟩
  · have hno : ∀ k e l u v : ℕ, 3≤e → 0 < l → n=3^k*u+1 →
        4^k*2^(e+l)≤3^(k+l+1) → 2^e*(4^k*u+1)+2=3^(l+1)*v →
        (2^l*v)%3≠1 → False := by
      intro k e l u v he hl hnu hs hlink hunit
      exact hc ⟨k,e,l,u,v,he,hl,hnu,hs,hlink,hunit⟩
    by_cases h27 : n%27=1
    · exact h1 n hn hr h9 h27 hprev hno
    · exact h2 n hn hr h9 h27 hprev hno

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H1_R1
