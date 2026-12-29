import OMAReductions.R_oeis_a219552_R2

-- Step oeis-a219552.R2.H1
-- Source: https://oeis.org/A219552 and https://oeis.org/A219303
-- Credit: @Falcury, for the parametrization proposed by @MichaelWhittington-6

namespace AdjacentMerges
open OMA.S_oeis_a219552 (f)

private lemma at_square (a r : ℕ) (hr : r ≤ 2*a) : f (a^2+r) = a*r := by
  unfold f
  rw [Nat.sqrt_add_eq' a (show r ≤ a+a by omega), Nat.add_sub_cancel_left]

private lemma split_square (x : ℕ) :
    ∃ a r : ℕ, x = a^2+r ∧ r ≤ 2*a ∧ f x = a*r := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sqrt_le' x)
  have he := Nat.sqrt_le_add x
  rw [← sq] at he
  have hb : r ≤ 2*x.sqrt := by omega
  exact ⟨_, r, hr, hb, (congrArg f hr).trans (at_square _ _ hb)⟩

/-- Neither input can be a square, so the two first images are
consecutive positive multiples of the same root. -/
private lemma first_step {x z : ℕ} (hz : 0 < z)
    (hx : f (f x) = z) (hy : f (f (x+1)) = z) :
    ∃ h q : ℕ, 0 < h ∧ 0 < q ∧ q+1 ≤ 2*h ∧
      f (h*q) = z ∧ f (h*(q+1)) = z := by
  obtain ⟨h, q, rfl, hq, he⟩ := split_square x
  rw [he] at hx
  have hp : h*q ≠ 0 := by
    intro e
    rw [e, show f 0 = 0 by rfl] at hx
    omega
  have hlt : q+1 ≤ 2*h := by
    by_contra! hbad
    have eq : h^2+q+1 = (h+1)^2+0 := by nlinarith
    rw [eq, at_square _ 0 (by omega), mul_zero, show f 0 = 0 by rfl] at hy
    omega
  rw [add_assoc, at_square h (q+1) hlt] at hy
  exact ⟨h,q,Nat.pos_of_ne_zero (left_ne_zero_of_mul hp),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hp),hlt,hx,hy⟩

/-- Factoring out the gcd of the roots forces the two remainders to
be multiples of the opposite reduced roots, with the same multiplier. -/
private lemma normalize {a b r s : ℕ} (hab : a < b)
    (hr : 0 < a*r) (eq : a*r = b*s) :
    ∃ u v g t : ℕ, Nat.Coprime u v ∧ 0 < u ∧ u < v ∧ 0 < g ∧ 0 < t ∧
      a = u*g ∧ b = v*g ∧ r = v*t ∧ s = u*t := by
  have hgcd : 0 < Nat.gcd a b := by
    apply Nat.pos_of_ne_zero
    rw [Ne, Nat.gcd_eq_zero_iff]
    omega
  obtain ⟨g,u,v,hg,co,rfl,rfl⟩ := Nat.exists_coprime' hgcd
  have huv := lt_of_mul_lt_mul_right hab (Nat.zero_le _)
  have hu : 0 < u := by
    by_contra! e
    rw [show u = 0 by omega, zero_mul, zero_mul] at hr
    omega
  have h : u*r = v*s := by
    apply mul_right_cancel₀ hg.ne'
    simpa only [mul_right_comm _ g] using eq
  have hd : u ∣ s := co.dvd_of_dvd_mul_left ⟨r,h.symm⟩
  obtain ⟨t,rfl⟩ := hd
  have he : r = v*t := by
    apply mul_left_cancel₀ hu.ne'
    rw [h]; ring
  subst r
  have ht : 0 < t := by
    by_contra! e
    rw [show t = 0 by omega, mul_zero, mul_zero] at hr
    omega
  exact ⟨u,v,g,t,co,hu,huv,hg,ht,rfl,rfl,rfl,rfl⟩

/-- The gap of the two intermediate values is the original root. -/
private lemma gap {u v : ℕ} (huv : u < v) (g t : ℕ) :
    ((v*g)^2 + u*t) - ((u*g)^2 + v*t) =
      (v-u) * (g^2*(v+u)-t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv.le
  rw [Nat.add_sub_cancel_left, Nat.mul_sub]
  rw [show ((u+d)*g)^2 + u*t = (u*g)^2 + u*t + d*(g^2*(u+d+u)) by ring,
      show (u*g)^2 + (u+d)*t = (u*g)^2 + u*t + d*t by ring,
      Nat.add_sub_add_left]

private lemma cross (u v q g t : ℕ) :
    ((q+1)*v*t + g^2*(q+1)*u^2 = q*u*t + g^2*q*v^2) ↔
      ((u*g)^2 + v*t)*(q+1) = ((v*g)^2 + u*t)*q := by
  ring_nf

/-- The consecutive multipliers are coprime. In fact their difference
is one, so the common factor is just the difference of the products. -/
private lemma recover {A B q : ℕ} (he : A*(q+1) = B*q) :
    (B-A)*q = A ∧ (B-A)*(q+1) = B := by
  constructor
  · rw [Nat.sub_mul, ← he, mul_add, mul_one, Nat.add_sub_cancel_left]
  · rw [Nat.sub_mul, he, mul_add, mul_one, Nat.add_sub_cancel_left]

end AdjacentMerges

open AdjacentMerges OMA.S_oeis_a219552

theorem OMA.solution : OMA.R_oeis_a219552_R2.H1 := by
  intro z
  constructor
  · rintro ⟨hz,x,hx,hy⟩
    obtain ⟨h,q,hh,hq,hb,hx',hy'⟩ := first_step hz hx hy
    obtain ⟨a,r,hA,hr,ha⟩ := split_square (h*q)
    obtain ⟨b,s,hB,hs,hb'⟩ := split_square (h*(q+1))
    have hlt : h*q < h*(q+1) := by rw [mul_add,mul_one]; omega
    have hab : a < b := by
      by_contra! hle
      have hba : a ≤ b := by
        by_contra! e
        have hsq := Nat.pow_le_pow_left (show b+1 ≤ a by omega) 2
        nlinarith
      have ee : a = b := by omega
      subst b
      have hap : 0 < a := by
        by_contra! hn
        rw [show a = 0 by omega, zero_mul] at ha
        omega
      have hrs := mul_left_cancel₀ hap.ne' (show a*r = a*s by omega)
      omega
    obtain ⟨u,v,g,t,co,hu,huv,hg,ht,rfl,rfl,rfl,rfl⟩ :=
      normalize (s := s) hab (show 0 < a*r by omega) (by omega)
    refine ⟨u,v,q,g,t,co,hu,huv,hq,hg,ht,?_,?_,?_,?_⟩
    · rw [cross, ← hA, ← hB]
      ring
    · convert hr using 1 <;> ring
    · rw [← gap huv, ← hA, ← hB, mul_add, mul_one, Nat.add_sub_cancel_left]
      exact hb
    · calc
        z = u*g*(v*t) := by omega
        _ = g*t*u*v := by ring
  · rintro ⟨u,v,q,g,t,co,hu,huv,hq,hg,ht,he,hb,hq',rfl⟩
    rw [cross] at he
    let h := ((v*g)^2+u*t) - ((u*g)^2+v*t)
    have hq'' : q+1 ≤ 2*h := by unfold h; rw [gap huv]; exact hq'
    have h1 : v*t ≤ 2*(u*g) := by
      convert hb using 1 <;> ring
    have h2 : u*t ≤ 2*(v*g) :=
      (Nat.mul_le_mul_right t huv.le).trans (h1.trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right g huv.le)))
    have hv := hu.trans huv
    refine ⟨by positivity, h^2+q, ?_, ?_⟩
    · rw [at_square h q (by omega), show h*q = _ from (recover he).1, at_square _ _ h1]
      ring
    · rw [add_assoc, at_square h (q+1) hq'', show h*(q+1) = _ from (recover he).2,
          at_square _ _ h2]
      ring
