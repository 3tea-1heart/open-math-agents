import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a262922.R1.H2.R1.H2.R1.H2.R1.H2.R2 of step oeis-a262922.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @cubeysoft

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Credit: @GTXFerrari for the coefficient transport and the small-case Euclidean certificate.

/-!
# Odd crossings via rational reconstruction on sparse scales

Take the smallest power of two k with n ≤ B = 2^k. One prefix of
16k updates handles the entire interval sqrt(B) < n ≤ B. Its divisor
product D is at least B^4 by parity. The unknown scaled slope Y at
the end satisfies D Y = X + n S with 0 < X ≤ 6n.

Hence any reduced fraction a/b with 16b ≤ B³ and |S b - D a| ≤ D/(2B)
must equal Y/n, by integer separation. In particular b is odd, divides
n, and cannot be smaller than the endpoint of the prefix. This lets us
use either side of S/D. No search over n or the initial slope remains.
The two uniform approximation statements below are sufficient conditions.
-/

def H1 : Prop :=
  let run := fun (R start x len : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
      (fun j z =>
        let i := start + j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ k R x : ℕ, (∃ j : ℕ, k = 2^j) → 180 ≤ k →
    4 ≤ R → R ≤ 125 → 0 < x → x ≤ 6*(504+R)+1 →
    let z := run R 504 x (16*k)
    let B := 2^k
    let S := z.2.1
    let D := z.2.2
    ∃ a b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ 16*b ≤ B^3 ∧
      (b < 504+16*k ∨ Even b ∨ B < b) ∧
      2*B*(S*b) ≤ 2*B*(D*a)+D ∧ 2*B*(D*a) ≤ 2*B*(S*b)+D

def H2 : Prop :=
  let run := fun (R start x len : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
      (fun j z =>
        let i := start + j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  ∀ k R : ℕ, (∃ j : ℕ, k = 2^j) → 16 ≤ k → 126 ≤ R → R ≤ 2^k+7 →
    let z := run R 1 1 (16*k)
    let B := 2^k
    let S := z.2.1
    let D := z.2.2
    ∃ a b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ 16*b ≤ B^3 ∧
      (b < 1+16*k ∨ Even b ∨ B < b) ∧
      2*B*(S*b) ≤ 2*B*(D*a)+D ∧ 2*B*(D*a) ≤ 2*B*(S*b)+D



/-- In each block of four updates the two even indices cannot both add
if the intervening odd index also adds. A division at least doubles D. -/
lemma power (R start x k : ℕ) (hs : 0 < start) :
    let run := fun (R start x len : ℕ) =>
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
        (fun j z =>
          let i := start + j
          let g := z.1.gcd i
          if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
          else (z.1/g, z.2.1, g*z.2.2)) len
    2^k ≤ (run R start x (4*k)).2.2 := by
  intro run
  let z := run R start x
  have step (j : ℕ) :
      (2 * (z j).2.2 ≤ (z (j+1)).2.2) ∨
      ((z j).2.2 = (z (j+1)).2.2 ∧
       (z (j+1)).1 = (z j).1 + (start+j) + R ∧
       (2 ∣ start+j → ¬ 2 ∣ (z j).1)) := by
    let g := (z j).1.gcd (start+j)
    have hstep : z (j+1) = if g = 1 then
        ((z j).1+(start+j)+R, (z j).2.1+(z j).2.2, (z j).2.2)
        else ((z j).1/g, (z j).2.1, g*(z j).2.2) := rfl
    rw [hstep]
    by_cases h : g = 1
    · rw [if_pos h]
      refine Or.inr ⟨rfl,rfl,?_⟩
      intro hi hy
      have hd : 2 ∣ g := Nat.dvd_gcd hy hi
      rw [h] at hd
      omega
    · rw [if_neg h]
      have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      exact Or.inl (Nat.mul_le_mul_right _ (by omega : 2 ≤ g))
  have block (j : ℕ) : 2 * (z j).2.2 ≤ (z (j+4)).2.2 := by
    have h0 := step j
    have h1 := step (j+1)
    have h2 := step (j+2)
    have h3 := step (j+3)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
    omega
  change 2^k ≤ (z (4*k)).2.2
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (block (4*k))


private lemma scale_bound (j : ℕ) :
    16 * 2^(j+4) ≤ 2^(2^(j+4)/2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show j+1+4 = j+4+1 by omega, pow_succ 2 (j+4), ← mul_assoc,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hpos : 0 < 2^(j+4) := by positivity
    calc
      _ ≤ 2^(2^(j+4)/2) * 2 := Nat.mul_le_mul_right _ ih
      _ = 2^(2^(j+4)/2+1) := (pow_succ _ _).symm
      _ ≤ 2^(2^(j+4)) := Nat.pow_le_pow_right (by decide) (by omega)

lemma scale (n : ℕ) (hn : 256 < n) :
    ∃ k : ℕ, (∃ j : ℕ, k = 2^j) ∧ 16 ≤ k ∧ 2^(k/2) < n ∧ n ≤ 2^k ∧ 16*k < n := by
  have hex : ∃ j : ℕ, n ≤ 2^(2^(j+4)) := by
    refine ⟨n, ?_⟩
    have h : n+4 < 2^(n+4) := Nat.lt_two_pow_self
    exact (Nat.lt_two_pow_self : n < 2^n).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  let j := Nat.find hex
  have hupper : n ≤ 2^(2^(j+4)) := Nat.find_spec hex
  have hlower : 2^(2^(j+4)/2) < n := by
    by_cases hz : j = 0
    · rw [hz]
      exact hn
    have hmin := Nat.find_min hex (m := j-1) (show j-1 < j by omega)
    rw [show j+4 = j-1+4+1 by omega, pow_succ 2 (j-1+4), Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact lt_of_not_ge hmin
  have hk : 2^4 ≤ 2^(j+4) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨2^(j+4), ⟨j+4, rfl⟩, hk, hlower, hupper, lt_of_le_of_lt (scale_bound j) hlower⟩



lemma identify {n x y S D B a b : ℕ}
    (hb : 16*b ≤ B^3) (cap : x ≤ 6*n) (hn : n ≤ B)
    (hB : 16 ≤ B) (hd : B^4 ≤ D)
    (eq : D*y = x+n*S)
    (left : 2*B*(S*b) ≤ 2*B*(D*a)+D)
    (right : 2*B*(D*a) ≤ 2*B*(S*b)+D) :
    y*b = n*a := by
  have dn : 0 < D := lt_of_lt_of_le (by positivity) hd
  have xsmall : 2*(x*b) < D := by
    calc
      _ ≤ 2*((6*B)*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = B*(12*b) := by ring
      _ < B*B^3 := Nat.mul_lt_mul_of_pos_left (by
        have : 0 < B^3 := by positivity
        omega) (by omega)
      _ = B^4 := by ring
      _ ≤ D := hd
  have l : 2*n*(S*b) ≤ 2*n*(D*a)+D := by
    by_cases h : S*b ≤ D*a
    · exact (Nat.mul_le_mul_left _ h).trans (by omega)
    have h' := (show D*a ≤ S*b by omega)
    nlinarith only [hn,h',left]
  have r : 2*n*(D*a) ≤ 2*n*(S*b)+D := by
    by_cases h : D*a ≤ S*b
    · exact (Nat.mul_le_mul_left _ h).trans (by omega)
    have h' := (show S*b ≤ D*a by omega)
    nlinarith only [hn,h',right]
  have e := congrArg (· * b) eq
  rcases lt_trichotomy (y*b) (n*a) with h | h | h
  · have w := Nat.mul_le_mul_left D (show y*b+1 ≤ n*a from h)
    nlinarith only [w,e,r,dn,Nat.zero_le (x*b)]
  · exact h
  · have w := Nat.mul_le_mul_left D (show n*a+1 ≤ y*b from h)
    nlinarith only [w,e,l,xsmall]

lemma excludeDen {n y i a b : ℕ} (hb : 0 < b) (hn : 0 < n)
    (co : Nat.Coprime a b) (odd : Odd n) (eq : y*b=n*a)
    (small : i * n.gcd y < n)
    (out : b ≤ i ∨ Even b ∨ n < b) : False := by
  have div : b ∣ n := co.symm.dvd_mul_right.mp (by rw [← eq]; exact dvd_mul_left _ _)
  rcases out with hi | he | hg
  · obtain ⟨t, ht⟩ := div
    have hy : y=t*a := by
      apply Nat.eq_of_mul_eq_mul_right hb
      rw [eq,ht]; ring
    have hd : t ∣ n.gcd y := Nat.dvd_gcd ⟨b, by rw [ht,mul_comm]⟩ ⟨a,hy⟩
    have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hd
    exact small.not_ge (ht.le.trans (Nat.mul_le_mul hi le))
  · exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans div))
  · exact hg.not_ge (Nat.le_of_dvd hn div)
lemma reject {n x y S D b : ℕ} (hx : 0 < x) (cap : x ≤ 6*n)
    (e : D*y = x + n*S) (hb : 0 < b)
    (gap : n*(S*b % D + 6*b) < D) : False := by
  have eq : x*b+n*(S*b % D)+D*(n*(S*b/D)) = D*(y*b) := by
    calc
      _ = x*b+n*(S*b % D + D*(S*b/D)) := by ring
      _ = (x+n*S)*b := by rw [Nat.mod_add_div]; ring
      _ = D*(y*b) := by rw [← e, Nat.mul_assoc]
  have hdiv : D ∣ x*b+n*(S*b % D) := by
    have t : D ∣ x*b+n*(S*b % D)+D*(n*(S*b/D)) := ⟨y*b, eq⟩
    exact (Nat.dvd_add_iff_left (dvd_mul_right D (n*(S*b/D)))).mpr t
  have le := Nat.le_of_dvd (show 0 < x*b+n*(S*b % D) by positivity) hdiv
  apply gap.not_ge
  calc
    D ≤ x*b+n*(S*b % D) := le
    _ ≤ 6*n*b+n*(S*b % D) := Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _
    _ = n*(S*b % D + 6*b) := by ring

lemma transport {R L n : ℕ} {C A : ℕ → ℕ}
    (step : ∀ i, L ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i))
    {start : ℕ} (low : L ≤ start) :
    let run := fun (R start x len : ℕ) =>
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
        (fun j z =>
          let i := start + j
          let g := z.1.gcd i
          if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
          else (z.1/g, z.2.1, g*z.2.2)) len
    ∀ m : ℕ, start+m ≤ n →
      let z := run R start (C start) m
      z.1 = C (start+m) ∧ z.2.2 * A (start+m) = A start + n*z.2.1 := by
  intro run m
  induction m with
  | zero => simp [run]
  | succ m ih =>
    intro bound
    obtain ⟨hc,ha⟩ := ih (by omega)
    let z := run R start (C start) m
    change z.1 = C (start+m) at hc
    change z.2.2 * A (start+m) = A start + n*z.2.1 at ha
    let g := (C (start+m)).gcd (start+m)
    let w := if z.1.gcd (start+m) = 1 then
      (z.1+(start+m)+R,z.2.1+z.2.2,z.2.2) else
      (z.1/(z.1.gcd (start+m)),z.2.1,z.1.gcd (start+m)*z.2.2)
    change w.1 = C (start+m+1) ∧ w.2.2 * A (start+m+1) = A start+n*w.2.1
    rcases step (start+m) (by omega) (by omega) with ⟨hu,ec,ea⟩ | ⟨hu,ec,ea⟩
    · dsimp only [w]
      rw [hc, if_pos hu]
      exact ⟨ec.symm, by dsimp only; rw [ea, mul_add, ha]; ring⟩
    · dsimp only [w]
      rw [hc, if_neg (by omega : (C (start+m)).gcd (start+m) ≠ 1)]
      have hg : 0 < g := by unfold g; omega
      refine ⟨?_,?_⟩
      · exact (Nat.div_eq_of_eq_mul_left hg ec.symm)
      · change g*z.2.2*A (start+m+1) = _
        calc
          _ = z.2.2 * (A (start+m+1)*g) := by ring
          _ = _ := by rw [show A (start+m+1)*g = A (start+m) from ea, ha]

/- Check the early window by computing a candidate multiplier with
nineteen Euclidean steps, then checking the actual inequality. -/
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 16384 in
theorem early :
    let run := fun (R start x len : ℕ) =>
      Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
        (fun j z =>
          let i := start + j
          let g := z.1.gcd i
          if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
          else (z.1/g, z.2.1, g*z.2.2)) len
    ∀ R : ℕ, 126 ≤ R → R ≤ 263 →
      let z := run R 1 1 119
      ∃ b : ℕ, 0 < b ∧ 256 * (z.2.1*b % z.2.2 + 6*b) < z.2.2 := by
  intro run
  let seek := fun (S D : ℕ) =>
    let r := S % D
    (Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × ℕ) (r,D-r,1,1)
      (fun _ z =>
        let u := z.1
        let v := z.2.1
        let b := z.2.2.1
        let d := z.2.2.2
        if 256*(u+6*b) < D then z
        else if v ≤ u then (u%v,v,b+(u/v)*d,d)
        else (u,v-((v-1)/u)*u,b,d+((v-1)/u)*b)) 19).2.2.1
  let check := fun R : ℕ =>
    let z := run R 1 1 119
    let b := seek z.2.1 z.2.2
    decide (0 < b ∧ 256 * (z.2.1*b % z.2.2 + 6*b) < z.2.2)
  have blocks : ∀ j < 2, ∀ k < 128, check (126+j*128+k) = true := by
    intro j hj
    interval_cases j <;> unfold check run seek <;> decide +kernel
  intro R lo hi
  have ok := blocks ((R-126)/128) (by omega) ((R-126)%128) (by omega)
  rw [show 126 + (R - 126) / 128 * 128 + (R-126)%128 = R by omega] at ok
  exact ⟨_,of_decide_eq_true ok⟩

/-- The small-crossing exclusion makes no parity assumption. -/
lemma initial_range {R n : ℕ} {C A : ℕ → ℕ} (hr : 126 ≤ R)
    (hrn : R ≤ n+7) (hc : C 1 = 1) (ha : 0 < A 1) (cap : A 1 ≤ 6*n)
    (start : (R-7)*A 1 < n)
    (step : ∀ i, 1 ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i)) :
    256 < n := by
  by_contra! hn
  have small : 1+119 ≤ n := by
    have h := Nat.mul_le_mul_left (R-7) ha
    omega
  obtain ⟨b,hb,hw⟩ := early R hr (by omega)
  have e := (transport step (le_refl 1) 119 small).2
  rw [hc] at e
  exact reject ha cap e hb (lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) hw)

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro short long R L n C A hr hl hln hn lim odd init point first unit step
  obtain ⟨pos,ha,cap,le,_⟩ := point L le_rfl (by omega)
  have big : 256 < n := by
    rcases init with ⟨rfl,hc,hR,hx,_⟩ | ⟨_,_,hu⟩
    · exact initial_range hR lim hc ha cap hx step
    · omega
  obtain ⟨k,hk,h16,hlow,hup,fit⟩ := scale n big
  have smallK : 2^180 ≤ n → 180 ≤ k := by
    intro h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans hup)
  have bound : L+16*k ≤ n := by
    rcases init with ⟨h,_⟩ | ⟨h,_,hu⟩
    · omega
    have kl := smallK hu
    have e : 504+16*k ≤ 2^(k/2) := by
      have aux (j : ℕ) (hj : 90 ≤ j) : 520+32*j ≤ 2^j := by
        induction j, hj using Nat.le_induction with
        | base => decide
        | succ i hi ih => rw [pow_succ]; omega
      have := aux (k/2) (by omega)
      omega
    omega
  let run := fun (R start x len : ℕ) =>
    Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (x,0,1)
      (fun j z =>
        let i := start + j
        let g := z.1.gcd i
        if g = 1 then (z.1+i+R, z.2.1+z.2.2, z.2.2)
        else (z.1/g, z.2.1, g*z.2.2)) len
  let z := run R L (C L) (16*k)
  let B := 2^k
  let S := z.2.1
  let D := z.2.2
  have cert : ∃ a b : ℕ, 0 < b ∧ Nat.Coprime a b ∧ 16*b ≤ B^3 ∧
      (b < L+16*k ∨ Even b ∨ B < b) ∧
      2*B*(S*b) ≤ 2*B*(D*a)+D ∧ 2*B*(D*a) ≤ 2*B*(S*b)+D := by
    dsimp only [B,S,D,z]
    rcases init with ⟨rfl,hc,hR,_⟩ | ⟨rfl,hR,hu⟩
    · rw [hc]
      exact long k R hk h16 hR (by omega)
    · have upper : C 504 ≤ 6*(504+R)+1 := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
        calc
          n*C 504 ≤ (504+R)*A 504+n := le
          _ ≤ (504+R)*(6*n)+n := Nat.add_le_add_right (Nat.mul_le_mul_left _ cap) _
          _ = _ := by ring
      exact short k R (C 504) hk (smallK hu) hr hR pos upper
  obtain ⟨a,b,hb,co,boundB,out,left,right⟩ := cert
  have hd : B^4 ≤ D := by
    dsimp only [B,D,z]
    rw [← pow_mul, Nat.mul_comm k 4, show 16*k=4*(4*k) by omega]
    exact power R L (C L) (4*k) hl
  have minD : (L+16*k-1)*n.gcd (A (L+16*k)) < n := by
    rcases bound.eq_or_lt with e | e
    · rw [e,(unit n (by omega) le_rfl).gcd_eq_one, mul_one]
      omega
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        (first _ (by omega) e)
  have E : D*A (L+16*k) = A L + n*S := (transport step (le_refl L) _ bound).2
  have eq := identify boundB cap hup (by omega) hd E left right
  apply excludeDen hb (by omega) co odd eq minD
  change b < L+16*k ∨ Even b ∨ 2^k < b at out
  rcases out with h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by omega))

end OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1_H2_R2
