import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1

/-!
A mixed inverse affine ladder proves a smaller positive unit seed for
unbounded ternary depths. Split the residual classes after deleting this
family: among n mod 9 = 1, retain only inputs failing every arithmetic
ladder certificate; among the other classes, delete the two legal one-step
mixed-ladder ternary cylinders n mod 27 = 13 or 22.
-/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1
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
    (l v : ℕ) (hv : v%2=0) (hvp : 0<v) :
    f^[2*l] (2^l*v-1)=3^l*v-1 := by
  induction l generalizing v with
  | zero => simp
  | succ l ih =>
    have ha : 0<2^l*v:=by positivity
    have hpos : 0<2^(l+1)*v:=by positivity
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

/-- All-depth mixed inverse affine certificate. The final mod-three check exactly selects the two legal terminal digits. -/
private theorem mixed (f : ℕ→ℕ)
    (fe : ∀ x, x%2=0 → f x=x/2)
    (fo : ∀ x, x%2=1 → f x=3*x+1)
    (n k l u v : ℕ) (hodd : n%2=1)
    (hn : n=3^k*u+1) (hl : 0<l)
    (hlink : 4^k*u+2=3^l*v)
    (hunit : (2^l*v)%3≠1)
    (hslope : 4^k*2^l≤3^(k+l)) :
    ∃ m : ℕ, (0 < m) ∧ (m < n) ∧ (m % 3 ≠ 0) ∧ f^[3*k+2*l] m=n := by
  have hu : u%2=0 := by
    rw [hn,Nat.add_mod,Nat.mul_mod,pow3Odd] at hodd
    omega
  have hvp : 0<v := by
    by_contra! h
    rw [show v=0 by omega,mul_zero] at hlink
    omega
  have hleft : (4^k*u+2)%2=0 := by
    rw [Nat.add_mod,Nat.mul_mod,hu]
    simp
  have hv : v%2=0 := by
    rw [hlink,Nat.mul_mod,pow3Odd] at hleft
    omega
  let m:=2^l*v-1
  have hmadd : m+1=2^l*v := by
    dsimp [m]
    have h : 0<2^l*v:=by positivity
    omega
  have hmpos : 0 < m := by
    have hp : 0<2^l:=by positivity
    have hle := Nat.mul_le_mul_right v (show 1≤2^l by omega)
    simp only [Nat.one_mul] at hle
    omega
  have hm3 : m % 3 ≠ 0 := by
    intro hz
    have hh : (m+1)%3=1 := by rw [Nat.add_mod,hz]
    exact hunit (hmadd ▸ hh)
  have hprod : 3^l*(m+1)=2^l*(4^k*u+2) := by
    rw [hmadd,hlink]
    ring
  have hpow : 2^l<3^l := Nat.pow_lt_pow_left (by decide) hl.ne'
  have hlt : 3^l*(m+1)<3^l*(n+1) := calc
    _=2^l*(4^k*u+2):=hprod
    _=(4^k*2^l)*u+2*2^l:=by ring
    _≤3^(k+l)*u+2*2^l:=Nat.add_le_add_right (Nat.mul_le_mul_right _ hslope) _
    _<3^(k+l)*u+2*3^l:=Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hpow (by decide)) _
    _=3^l*(n+1):=by rw [hn,pow_add];ring
  have hmn : m < n := by
    have h := (Nat.mul_lt_mul_left (by positivity : 0<3^l)).mp hlt
    omega
  have hVl : 3^l*v-1=4^k*u+1 := by omega
  refine ⟨m,hmpos,hmn,hm3,?_⟩
  rw [Function.iterate_add_apply]
  change f^[3*k] (f^[2*l] (2^l*v-1))=n
  rw [r1Ladder f fe fo l v hv hvp,hVl,r2Ladder f fe fo k u hu,←hn]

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
  ∀ n : ℕ, 300<n → n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) → n%9=1 →
    (∀ k l u v : ℕ, n=3^k*u+1 → 0<l → 4^k*2^l≤3^(k+l) →
      4^k*u+2=3^l*v → (2^l*v)%3≠1 → False) →
    (∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ collatzStep^[i] n = collatzStep^[j] m)

def H2 : Prop :=
  ∀ n : ℕ, 300<n → n%4608 ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ) → n%9≠1 → n%27≠13 → n%27≠22 →
    (∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B) ∨
    (∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ collatzStep^[i] n = collatzStep^[j] m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn hr
  have hodd := oddResidue n hr
  classical
  by_cases hc : ∃ k l u v : ℕ, n=3^k*u+1 ∧ 0<l ∧ 4^k*2^l≤3^(k+l) ∧
    4^k*u+2=3^l*v ∧ (2^l*v)%3≠1
  · obtain ⟨k,l,u,v,he,hl,hs,hh,hunit⟩ := hc
    obtain ⟨m,hm,hmn,hm3,hmeet⟩ := mixed collatzStep
      (fun _ h => collatzStep_even h) (fun _ h => collatzStep_odd h)
      n k l u v hodd he hl hh hunit hs
    exact Or.inr ⟨m,0,3*k+2*l,hm,hmn,hm3,by simpa using hmeet.symm⟩
  · by_cases h9 : n%9=1
    · exact h1 n hn hr h9 (fun k l u v he hl hs hh hunit => hc ⟨k,l,u,v,he,hl,hs,hh,hunit⟩)
    · have ha : n%27≠13 := by
        intro h
        let q := n/27
        have hdiv : n=27*q+13 := by dsimp [q]; omega
        apply hc
        refine ⟨1,1,9*q+4,12*q+6,?_,by decide,by decide,?_,?_⟩
        · norm_num
          omega
        · norm_num
          omega
        · norm_num
          omega
      have hb : n%27≠22 := by
        intro h
        let q := n/27
        have hdiv : n=27*q+22 := by dsimp [q]; omega
        apply hc
        refine ⟨1,1,9*q+7,12*q+10,?_,by decide,by decide,?_,?_⟩
        · norm_num
          omega
        · norm_num
          omega
        · norm_num
          omega
      exact h2 n hn hr h9 ha hb

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1
