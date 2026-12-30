import OMAReductions.R_oeis_a383131_R1_H1_R1

-- Credit: @kumagi
/-!
Signed Collatz cycles for Ya-Ping Lu's https://oeis.org/A383131.

An odd step is always paired with its following halving. Each such
pair or bare halving changes sign. We keep the signed affine constant
as well as upper and lower magnitude estimates throughout a traversal.
-/

namespace OMA.R_oeis_a383131_R1_H1_R1_H1_R2

open OMA.S_oeis_a383131 (f)
open OMA.R_oeis_a383131_R1 (f_even f_odd)

/-- One comparison with a lower rational approximation. -/
private theorem lower {B h k u v : ℕ} (hk : 0 < k)
    (hl : (3*B-1)^k ≤ 2^h*B^k)
    (test : 2^u*B^v < (3*B-1)^v) : u*k < v*h := by
  have a := Nat.pow_lt_pow_left test hk.ne'
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at a
  have b := Nat.pow_le_pow_left hl v
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at b
  rw [Nat.mul_comm k v, Nat.mul_comm h v] at b
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (a.trans_le b))

private theorem upper {B h k u v : ℕ} (hk : 0 < k)
    (hu : 2^h*B^k ≤ (3*B+1)^k)
    (test : (3*B+1)^v < 2^u*B^v) : v*h < u*k := by
  have a := Nat.pow_lt_pow_left test hk.ne'
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at a
  have b := Nat.pow_le_pow_left hu v
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at b
  rw [Nat.mul_comm k v, Nat.mul_comm h v] at b
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_mul_lt_mul_right (b.trans_lt a))

/-- Both slopes have even numerator. Their determinant is two, so
the two positive cross differences must each be at least two. -/
lemma gap {h k : ℕ} (he : Even h) (hk : 0 < k)
    (hl : (3*10000-1)^k ≤ 2^h*10000^k) (hu : 2^h*10000^k ≤ (3*10000+1)^k) :
    1034 ≤ h+k := by
  have l := lower (u := 84) (v := 53) hk hl (by decide +kernel)
  have r := upper (u := 550) (v := 347) hk hu (by decide +kernel)
  obtain ⟨t,ht⟩ := he
  omega

lemma long_gap {h k : ℕ} (he : Even h) (hk : 0 < k)
    (hl : (3*5100000-1)^k ≤ 2^h*5100000^k)
    (hu : 2^h*5100000^k ≤ (3*5100000+1)^k) :
    42838 ≤ h+k := by
  have l := lower (u := 1054) (v := 665) hk hl (by decide +kernel)
  have r := upper (u := 25212) (v := 15907) hk hu (by decide +kernel)
  obtain ⟨t,ht⟩ := he
  omega

private lemma first {p : ℕ} {x y : ℤ} (hp : 0 < p) (ret : f^[p] x = y)
    (odd : y%2 = 1) (hx : 0 < x.natAbs) :
    ∃ (b : Bool) (n : ℕ) (z : ℤ), p = n+(1+b.toNat) ∧ z = f^[1+b.toNat] x ∧
      f^[n] z = y ∧ -2*z = 3^b.toNat*x+b.toNat ∧ x*z < 0 := by
  by_cases even : x%2 = 0
  · refine ⟨false,p-1,f x,by simp; omega,rfl,?_,?_,?_⟩
    · rw [← Function.iterate_succ_apply, show (p-1).succ = p by omega, ret]
    · rw [f_even even]; simp; omega
    · rw [f_even even]
      rcases lt_or_gt_of_ne (Int.natAbs_pos.mp hx) with neg|pos
      · exact mul_neg_of_neg_of_pos neg (by omega)
      · exact mul_neg_of_pos_of_neg pos (by omega)
  · have one : f x = 3*x+1 := f_odd (by omega)
    have e : f x % 2 = 0 := by omega
    have two : f (f x) = -(f x / 2) := f_even e
    have room : 2 ≤ p := by
      by_contra! h
      rw [show p = 1 by omega, Function.iterate_one] at ret
      omega
    refine ⟨true,p-2,f (f x),by simp; omega,rfl,?_,?_,?_⟩
    · rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
        show (p-2).succ.succ = p by omega, ret]
    · simp; omega
    · rcases lt_or_gt_of_ne (Int.natAbs_pos.mp hx) with neg|pos
      · exact mul_neg_of_neg_of_pos neg (by omega)
      · exact mul_neg_of_pos_of_neg pos (by omega)

private lemma bounds (B : ℕ) (pos : 0 < B) (x z : ℤ) (b : Bool)
    (size : B ≤ x.natAbs) (eq : -2*z = 3^b.toNat*x+b.toNat) :
    (3*B-1)^b.toNat * x.natAbs ≤ 2*B^b.toNat*z.natAbs ∧
    2*B^b.toNat*z.natAbs ≤ (3*B+1)^b.toNat * x.natAbs := by
  cases b
  · simp at eq ⊢
    omega
  · simp at eq ⊢
    have l : 3*x.natAbs ≤ 2*z.natAbs+1 := by omega
    have u : 2*z.natAbs ≤ 3*x.natAbs+1 := by omega
    constructor
    · have e := Nat.sub_add_cancel (show 1 ≤ 3*B by omega)
      nlinarith [Nat.mul_le_mul_left B l,congrArg (fun t => t*x.natAbs) e]
    · nlinarith [Nat.mul_le_mul_left B u]

/-- The fold is read from right to left. A bare halving contributes
−2 times the later constant. An odd step followed by a halving adds
one more power of three to the same recurrence. -/
lemma trace {B : ℕ} (pos : 0 < B) {p : ℕ} {x y : ℤ} (ret : f^[p] x = y)
    (odd : y%2 = 1) (large : ∀ i : ℕ, B ≤ (f^[i] x).natAbs) :
    ∃ (w : List Bool) (k : ℕ) (c : ℤ),
      w.foldr (fun (b : Bool) (r : ℕ × ℤ) =>
        (r.1+b.toNat, (if b then (3:ℤ)^r.1 else 0) - 2*r.2)) (0,0) = (k,c) ∧
      w.length+k = p ∧ (-2:ℤ)^w.length*y = 3^k*x+c ∧
      0 < (-1:ℤ)^w.length*x*y ∧
      (3*B-1)^k*x.natAbs ≤ 2^w.length*B^k*y.natAbs ∧
      2^w.length*B^k*y.natAbs ≤ (3*B+1)^k*x.natAbs := by
  induction p using Nat.strong_induction_on generalizing x with
  | h p ih =>
    have size : B ≤ x.natAbs := large 0
    by_cases zero : p = 0
    · subst p
      change x = y at ret
      subst y
      refine ⟨[],0,0,rfl,rfl,by simp,?_,by simp,by simp⟩
      simp only [List.length_nil,pow_zero,one_mul]
      exact mul_self_pos.mpr (Int.natAbs_pos.mp (pos.trans_le size))
    obtain ⟨b,n,z,clock,jump,rest,eq,sign⟩ :=
      first (by omega) ret odd (pos.trans_le size)
    have tail (i : ℕ) : B ≤ (f^[i] z).natAbs := by
      rw [jump, ← Function.iterate_add_apply]
      exact large _
    obtain ⟨w,k,c,code,time,identity,sg,lo,hi⟩ := ih n (by omega) rest tail
    obtain ⟨left,right⟩ := bounds B pos x z b size eq
    refine ⟨b::w,k+b.toNat,(if b then 3^k else 0)-2*c,?_,?_,?_,?_,?_,?_⟩
    · rw [List.foldr_cons,code]
    · rw [List.length_cons]; omega
    · rw [List.length_cons,pow_succ,pow_add]
      cases b <;> simp at eq ⊢ <;> linear_combination -2*identity + (3:ℤ)^k*eq
    · rw [List.length_cons,pow_succ]
      have good := mul_pos (neg_pos.mpr sign) sg
      apply pos_of_mul_pos_left _ (sq_nonneg z)
      convert good using 1
      ring
    · rw [List.length_cons,pow_succ,pow_add,pow_add]
      calc
        _ = (3*B-1)^k * ((3*B-1)^b.toNat*x.natAbs) := by ring
        _ ≤ (3*B-1)^k * (2*B^b.toNat*z.natAbs) := Nat.mul_le_mul_left _ left
        _ = 2*B^b.toNat * ((3*B-1)^k*z.natAbs) := by ring
        _ ≤ 2*B^b.toNat * (2^w.length*B^k*y.natAbs) := Nat.mul_le_mul_left _ lo
        _ = _ := by ring
    · rw [List.length_cons,pow_succ,pow_add,pow_add]
      calc
        _ = 2*B^b.toNat * (2^w.length*B^k*y.natAbs) := by ring
        _ ≤ 2*B^b.toNat * ((3*B+1)^k*z.natAbs) := Nat.mul_le_mul_left _ hi
        _ = (3*B+1)^k * (2*B^b.toNat*z.natAbs) := by ring
        _ ≤ (3*B+1)^k * ((3*B+1)^b.toNat*x.natAbs) := Nat.mul_le_mul_left _ right
        _ = _ := by ring

private lemma known (x : ℤ) (hx : x = 0 ∨ x = 1 ∨ x = 4 ∨ x = -2) (p : ℕ) :
    f^[p] x = 0 ∨ f^[p] x = 1 ∨ f^[p] x = 4 ∨ f^[p] x = -2 := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h | h <;> rw [h] <;> decide

/-- Rotate a hypothetical exceptional cycle to a point of least
absolute value. This point must be odd. -/
private lemma rotate {x : ℤ} {p : ℕ} (hp : 0 < p) (ret : f^[p] x = x)
    (nz : x ≠ 0) (bad : ¬(x = 1 ∨ x = 4 ∨ x = -2)) :
    ∃ y : ℤ, f^[p] y = y ∧ y%2 = 1 ∧
      (∀ j : ℕ, y.natAbs ≤ (f^[j] y).natAbs) ∧ (∀ j : ℕ, f^[j] y ≠ 1) := by
  classical
  have per : Function.IsPeriodicPt f p x := ret
  have ex : ∃ m : ℕ, ∃ i : ℕ, (f^[i] x).natAbs = m := ⟨_,0,rfl⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  let y := f^[i] x
  have away (j : ℕ) : ¬(f^[j] y = 0 ∨ f^[j] y = 1 ∨ f^[j] y = 4 ∨ f^[j] y = -2) := by
    intro h
    have hle : j+i ≤ p*(j+i) := Nat.le_mul_of_pos_left _ hp
    have t := known _ h (p*(j+i)-(j+i))
    have eq : f^[p*(j+i)-(j+i)] (f^[j] y) = x := by
      dsimp [y]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hle]
      exact per.mul_const _
    rw [eq] at t
    exact t.elim nz bad
  have least (j : ℕ) : y.natAbs ≤ (f^[j] y).natAbs := by
    dsimp [y]
    rw [hi, ← Function.iterate_add_apply]
    exact Nat.find_min' ex ⟨j+i,rfl⟩
  refine ⟨y,per.apply_iterate i,?_,least,fun j h => away j (Or.inr (Or.inl h))⟩
  have yn : y ≠ 0 := fun e => away 0 (Or.inl e)
  have h : y.natAbs ≤ (f y).natAbs := least 1
  by_contra! odd
  rw [f_even (show y%2 = 0 by omega)] at h
  omega

/-- The signed product yields an even number of halvings. The two
size bounds follow by cancelling the starting magnitude. -/
lemma cycle_word {x : ℤ} {p B : ℕ} (pos : 0 < B) (hp : 0 < p)
    (ret : f^[p] x = x) (odd : x%2 = 1) (large : ∀ j : ℕ, B ≤ (f^[j] x).natAbs) :
    ∃ (w : List Bool) (k : ℕ) (c : ℤ),
      w.foldr (fun (b : Bool) (r : ℕ × ℤ) =>
        (r.1+b.toNat, (if b then (3:ℤ)^r.1 else 0) - 2*r.2)) (0,0) = (k,c) ∧
      w.length+k = p ∧ Even w.length ∧ 0 < k ∧
      (3*B-1)^k ≤ 2^w.length*B^k ∧ 2^w.length*B^k ≤ (3*B+1)^k ∧
      c = ((2:ℤ)^w.length-3^k)*x := by
  obtain ⟨w,k,c,code,time,identity,sg,lo,hi⟩ := trace pos ret odd large
  have mag : 0 < x.natAbs := pos.trans_le (large 0)
  have l := Nat.le_of_mul_le_mul_right lo mag
  have u := Nat.le_of_mul_le_mul_right hi mag
  have even : Even w.length := by
    rcases Nat.even_or_odd w.length with h|h
    · exact h
    · rw [h.neg_pow,one_pow] at sg
      nlinarith [sq_nonneg x]
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero,pow_zero,mul_one] at u
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < w.length by omega)
    omega
  rw [even.neg_pow] at identity
  exact ⟨w,k,c,code,time,even,kp,l,u,by linear_combination -identity⟩

/-- Conversely, an integral endpoint for a word forces the correct
parity at each letter. No extra admissibility test is needed. -/
lemma realize (w : List Bool) (k : ℕ) (c x y : ℤ)
    (code : w.foldr (fun (b : Bool) (r : ℕ × ℤ) =>
        (r.1+b.toNat, (if b then (3:ℤ)^r.1 else 0) - 2*r.2)) (0,0) = (k,c))
    (idn : (-2:ℤ)^w.length*y = 3^k*x+c) :
    f^[w.length+k] x = y := by
  induction w generalizing k c x with
  | nil =>
    simp at code
    obtain ⟨rfl,rfl⟩ := code
    simp at idn
    exact idn.symm
  | cons b w ih =>
    obtain ⟨j,d,h⟩ : ∃ (j : ℕ) (d : ℤ),
      w.foldr (fun (b : Bool) (r : ℕ × ℤ) =>
        (r.1+b.toNat, (if b then (3:ℤ)^r.1 else 0) - 2*r.2)) (0,0) = (j,d) := ⟨_,_,rfl⟩
    have oj : Odd ((3:ℤ)^j) := (show Odd (3:ℤ) by decide).pow
    obtain ⟨u,hu⟩ := oj
    rw [List.foldr_cons,h] at code
    simp only [Prod.mk.injEq] at code
    obtain ⟨rfl,rfl⟩ := code
    rw [List.length_cons,pow_succ] at idn
    have rel : -2*((-2:ℤ)^w.length*y-d) =
        3^j*(3^b.toNat*x+b.toNat) := by
      cases b <;> simp [pow_succ] at idn ⊢ <;> linear_combination idn
    have even : (3^b.toNat*x+(b.toNat:ℤ)) % 2 = 0 := by
      rw [hu, add_mul, one_mul, mul_assoc] at rel
      omega
    let z := -((3^b.toNat*x+(b.toNat:ℤ))/2)
    have ez : -2*z = 3^b.toNat*x+(b.toNat:ℤ) := by dsimp [z]; omega
    have jump : f^[1+b.toNat] x = z := by
      cases b
      · simp at even
        exact (f_even (Int.emod_eq_zero_of_dvd even)).trans (by simp [z])
      · simp at even
        change f (f x) = z
        rw [f_odd (by omega : x%2 = 1), f_even (Int.emod_eq_zero_of_dvd even)]
        simp [z]
    have rest : (-2:ℤ)^w.length*y = 3^j*z+d := by
      rw [← ez] at rel
      linarith only [rel]
    rw [List.length_cons, show w.length+1+(j+b.toNat) = w.length+j+(1+b.toNat) by omega,
      Function.iterate_add_apply, jump]
    exact ih j d z h rest

private lemma sound (x : ℤ) (t : ℕ) (y : ℤ)
    (pass : Nat.rec (motive := fun _ => ℤ → Bool) (fun _ => false)
      (fun _ prev z => if z.natAbs < x.natAbs ∨ z = 1 then true
        else prev (if z%2 = 0 then -(z/2) else 3*z+1)) t y = true) :
    ∃ i : ℕ, (f^[i] y).natAbs < x.natAbs ∨ f^[i] y = 1 := by
  induction t generalizing y with
  | zero => contradiction
  | succ t ih =>
    change (if y.natAbs < x.natAbs ∨ y = 1 then true else
      Nat.rec (motive := fun _ => ℤ → Bool) (fun _ => false)
        (fun _ prev z => if z.natAbs < x.natAbs ∨ z = 1 then true
          else prev (if z%2 = 0 then -(z/2) else 3*z+1)) t
        (if y%2 = 0 then -(y/2) else 3*y+1)) = true at pass
    split at pass
    · next h => exact ⟨0,h⟩
    · have e : (if y%2 = 0 then -(y/2) else 3*y+1) = f y := by
        split
        · next h => exact (f_even h).symm
        · exact (f_odd (by omega)).symm
      rw [e] at pass
      obtain ⟨i,h⟩ := ih (f y) pass
      exact ⟨i+1,by rw [Function.iterate_succ_apply]; exact h⟩

-- Forty blocks cover every odd integer in the open interval
-- (-10000,10000), including the two signs separately.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem blocks : ∀ j : ℕ, j < 40 →
    let test := (fun x : ℤ => Nat.rec (motive := fun _ => ℤ → Bool) (fun _ => false)
        (fun _ prev y => if y.natAbs < x.natAbs ∨ y = 1 then true
          else prev (if y%2 = 0 then -(y/2) else 3*y+1)) 200 x)
    (List.range 250).all (fun i => test (2*((250*j+i : ℕ) : ℤ)-9999)) = true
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
  | j+40, h => by omega

lemma small (x : ℤ) (odd : x%2 = 1) (bound : x.natAbs < 10000) :
    ∃ i : ℕ, (f^[i] x).natAbs < x.natAbs ∨ f^[i] x = 1 := by
  let k := (x+9999).toNat / 2
  have hk : k < 10000 := by dsimp [k]; omega
  have idn : 2*((250*(k/250)+k%250 : ℕ) : ℤ)-9999 = x := by
    rw [Nat.add_comm, Nat.mod_add_div]
    dsimp [k]
    omega
  have test := blocks (k/250) (by omega)
  rw [List.all_eq_true] at test
  have t := test (k%250) (List.mem_range.mpr (by omega))
  rw [idn] at t
  exact sound x 200 x t

private lemma min_bound {x : ℤ} (odd : x%2 = 1)
    (least : ∀ j : ℕ, x.natAbs ≤ (f^[j] x).natAbs)
    (away : ∀ j : ℕ, f^[j] x ≠ 1) : 10000 ≤ x.natAbs := by
  by_contra! h
  obtain ⟨i,lt|one⟩ := small x odd h
  · exact (not_lt_of_ge (least i)) lt
  · exact away i one

/-- Unconditional exclusion of all shorter nontrivial periods,
counted in steps of the original map. -/
theorem period_bound {x : ℤ} {p : ℕ} (nz : x ≠ 0) (hp : 0 < p) (ret : f^[p] x = x)
    (bad : ¬(x = 1 ∨ x = 4 ∨ x = -2)) : 1034 ≤ p := by
  obtain ⟨y,loop,odd,least,away⟩ := rotate hp ret nz bad
  obtain ⟨w,k,c,_,time,he,hk,lo,hi,_⟩ :=
    cycle_word (B := 10000) (by decide) hp loop odd
      (fun j => (min_bound odd least away).trans (least j))
  rw [← time]
  exact gap he hk lo hi

private lemma distinct (h k : ℕ) (pos : 0 < k) :
    ((2:ℤ)^h-3^k).natAbs ≠ 0 := by
  rw [Ne, Int.natAbs_eq_zero, sub_eq_zero]
  intro eq
  have e : (2:ℕ)^h = 3^k := by exact_mod_cast eq
  have dv : 3 ∣ (2:ℕ)^h := by rw [e]; exact dvd_pow_self _ pos.ne'
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dv)

/-- Finite descent only, in the window between the two power
comparisons. The inner interval has already been checked above. -/
def H1 : Prop :=
  ∀ x : ℤ, x%2 = 1 → 10000 ≤ x.natAbs → x.natAbs < 5100000 →
    ∃ j : ℕ, (f^[j] x).natAbs < x.natAbs

/-- Arithmetic obstruction for long words. The fold counts paired
odd steps in its first coordinate and computes the signed numerator
in its second. There are no iterates or parity-admissibility tests. -/
def H2 : Prop :=
  ∀ (w : List Bool) (k : ℕ) (c : ℤ),
    w.foldr (fun (b : Bool) (r : ℕ × ℤ) =>
        (r.1+b.toNat, (if b then (3:ℤ)^r.1 else 0) - 2*r.2)) (0,0) = (k,c) →
    Even w.length → 0 < k → 42838 ≤ w.length+k →
    (3*5100000-1)^k ≤ 2^w.length*5100000^k →
    2^w.length*5100000^k ≤ (3*5100000+1)^k →
    let D := (2:ℤ)^w.length-3^k
    D ∣ c → c.natAbs < 5100000*D.natAbs

/-- Effect of checking the remaining finite window, independent of
the divisibility question. -/
theorem window_bound (window : H1) {x : ℤ} {p : ℕ} (nz : x ≠ 0)
    (hp : 0 < p) (ret : f^[p] x = x) (bad : ¬(x = 1 ∨ x = 4 ∨ x = -2)) : 42838 ≤ p := by
  obtain ⟨y,loop,odd,least,away⟩ := rotate hp ret nz bad
  have huge : 5100000 ≤ y.natAbs := by
    by_contra! h
    obtain ⟨i,lt⟩ := window y odd (min_bound odd least away) h
    exact (not_lt_of_ge (least i)) lt
  obtain ⟨w,k,c,_,time,he,hk,lo,hi,_⟩ :=
    cycle_word (B := 5100000) (by decide) hp loop odd (fun j => huge.trans (least j))
  rw [← time]
  exact long_gap he hk lo hi

/-- In particular the arithmetic condition loses no genuine divisibility
obstructions through spurious binary strings. -/
theorem necessary (cycles : OMA.R_oeis_a383131_R1_H1_R1.H1) : H2 := by
  intro w k c code he hk len _ _ D dv
  obtain ⟨x,rfl⟩ := dv
  have ret : f^[w.length+k] x = x := by
    apply realize w k _ x x code
    dsimp [D]
    rw [he.neg_pow]
    ring
  have smallx : x.natAbs < 5100000 := by
    by_cases h : x = 0
    · simp [h]
    · rcases cycles x _ h (by omega) ret with e|e|e <;> omega
  rw [Int.natAbs_mul, Nat.mul_comm 5100000]
  exact Nat.mul_lt_mul_of_pos_left smallx (Nat.pos_of_ne_zero (distinct _ _ hk))

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1_H1_R1.H1 := by
  intro window words x p nz hp ret
  by_contra bad
  obtain ⟨y,loop,odd,least,away⟩ := rotate hp ret nz bad
  have huge : 5100000 ≤ y.natAbs := by
    by_contra! h
    obtain ⟨i,lt⟩ := window y odd (min_bound odd least away) h
    exact (not_lt_of_ge (least i)) lt
  obtain ⟨w,k,c,code,time,he,hk,lo,hi,idn⟩ :=
    cycle_word (B := 5100000) (by decide) hp loop odd (fun j => huge.trans (least j))
  have fail := words w k c code he hk (long_gap he hk lo hi) lo hi ⟨y,idn⟩
  rw [idn, Int.natAbs_mul, Nat.mul_comm 5100000] at fail
  exact (not_lt_of_ge huge) (Nat.lt_of_mul_lt_mul_left fail)

end OMA.R_oeis_a383131_R1_H1_R1_H1_R2
