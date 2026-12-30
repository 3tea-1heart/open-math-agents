import OMAReductions.R_oeis_a062730_R2_H1_R1_H1_R2

/-!
# A062730. An upper bound on the offset for equal spacings

Credit: @mjkang-estrella

Colin Barker's conjecture, https://oeis.org/A062730 .
Statement by @Dugongue, https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a062730.lean
Branch by @kumagi, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a062730.R2.H1.R1.H1.R2.lean
See also the equal-spacing bounds by @yuka30240
(20 December, https://lefttosolve.com/p/oeis-a062730 ).
The recurrence and comparison are shared with my companion proof of H1.

We prove strict exclusion throughout the upper band, by a discrete
comparison argument. With r = row + 2, the symmetric sum S(t) of the
binomial coefficients at j ± t solves a three-term recurrence L S = 0.
The negated quartic F has L F positive for t > 0, so F/S increases strictly
after the first step. Yet F(d) ≤ F(0), contradicting S(d) = S(0).
-/

namespace PascalUpper

def A (r m t : ℤ) : ℤ := (r + 2*t)^2 - r - 2*m

def L (r m : ℤ) (f : ℤ → ℤ) (t : ℤ) : ℤ :=
  A r m t * (f (t+1)-f t) + A r m (-t) * (f (t-1)-f t) +
    (16*t^2 - 8*m) * f t

def S (n j : ℕ) (t : ℤ) : ℤ :=
  n.choose ((j:ℤ)+t).toNat + (n.choose ((j:ℤ)-t).toNat : ℤ)

lemma up (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k+1) : ℤ) * (k+1) = n.choose k * ((n:ℤ)-k) := by
  rw [← Nat.cast_sub hk]
  exact_mod_cast Nat.choose_succ_right_eq n k

lemma down (n k : ℕ) (hk : k ≤ n) (hp : 0 < k) :
    (n.choose (k-1) : ℤ) * ((n:ℤ)-k+1) = n.choose k * (k:ℤ) := by
  have h := up n (k-1) (by omega)
  rw [Nat.sub_add_cancel hp, Nat.cast_sub hp, Nat.cast_one, sub_add_cancel, sub_sub_eq_add_sub] at h
  linear_combination -h

set_option maxHeartbeats 1600000 in
lemma recurrence (n j : ℕ) (m r u t : ℤ) (hr : r = (n:ℤ)+2) (hu : u^2 = r+2*m)
    (hj : (n:ℤ) = 2*j + u) (ht : 0 ≤ t) (htj : t < j) (htn : j+t ≤ n) :
    L r m (S n j) t = 0 := by
  let k := ((j:ℤ)+t).toNat
  let l := ((j:ℤ)-t).toNat
  have ek : (k:ℤ) = (j:ℤ)+t := by unfold k; omega
  have el : (l:ℤ) = (j:ℤ)-t := by unfold l; omega
  have kp := up n k (by omega)
  have km := down n k (by omega) (by omega)
  have lp := up n l (by omega)
  have lm := down n l (by omega) (by omega)
  rw [ek] at kp km
  rw [el] at lp lm
  have e : (n:ℤ) = 2*j + u := hj
  unfold L A S
  rw [show ((j:ℤ)+(t+1)).toNat = k+1 by omega,
    show ((j:ℤ)-(t+1)).toNat = l-1 by omega,
    show ((j:ℤ)+(t-1)).toNat = k-1 by omega,
    show ((j:ℤ)-(t-1)).toNat = l+1 by omega]
  change ((r+2*t)^2-r-2*m) * ((n.choose (k+1) : ℤ) + n.choose (l-1) -
      (n.choose k + n.choose l : ℤ)) + ((r+2*(-t))^2-r-2*m) *
      ((n.choose (k-1) : ℤ) + n.choose (l+1) - (n.choose k + n.choose l : ℤ)) +
      (16*t^2-8*m) * (n.choose k + n.choose l : ℤ) = 0
  rw [hr, e] at hu ⊢
  rw [e] at kp km lp lm
  linear_combination
    4*(j+u+t+1)*kp + 4*(j-t+1)*km + 4*(j+u-t+1)*lp + 4*(j+t+1)*lm +
    ((n.choose (k+1) : ℤ) + n.choose (l-1) + n.choose (k-1) + n.choose (l+1) +
      2*((n.choose k : ℤ)+n.choose l))*hu

-- Compare adjacent quotients f(t)/g(t) by cross multiplication.
lemma compare (d : ℕ) (r m : ℤ) (f g : ℤ → ℤ)
    (hd : 2 ≤ d) (hf : f (-1) = f 1) (hg : g (-1) = g 1)
    (hp : ∀ t : ℕ, t ≤ d → 0 < g t)
    (ha : ∀ t : ℕ, t < d → 0 < A r m t ∧ 0 < A r m (-(t:ℤ)))
    (he : ∀ t : ℕ, t < d → L r m g t = 0)
    (hb : 0 ≤ L r m f 0)
    (hs : ∀ t : ℕ, 0 < t → t < d → 0 < L r m f t) :
    f 0 * g d < f d * g 0 := by
  have gp : 0 < g 0 := hp 0 (by omega)
  have base : f 0 * g 1 ≤ f 1 * g 0 := by
    have h := he 0 (by omega)
    norm_num [L, hg] at h
    norm_num [L, hf] at hb
    have ha0 : 0 < A r m 0 := (ha 0 (by omega)).1
    apply le_of_mul_le_mul_left _ ha0
    linarith only [mul_le_mul_of_nonneg_right hb gp.le, congrArg (fun y => y * f 0) h]
  have seq (k : ℕ) (hk : k+1 ≤ d) :
      f k * g (k+1 : ℤ) ≤ f (k+1 : ℤ) * g k ∧
      f 0 * g (k+1 : ℤ) ≤ f (k+1 : ℤ) * g 0 ∧
      (0 < k → f 0 * g (k+1 : ℤ) < f (k+1 : ℤ) * g 0) := by
    induction k with
    | zero => simpa using And.intro base base
    | succ k ih =>
      obtain ⟨hw, hm, -⟩ := ih (by omega)
      have p := hp (k+1) (by omega)
      have a := ha (k+1) (by omega)
      have z := he (k+1) (by omega)
      have w := hs (k+1) (by omega) (by omega)
      simp only [Nat.cast_add, Nat.cast_one, L, add_sub_cancel_right] at p a z w ⊢
      have lt : f (k+1 : ℤ) * g (k+1+1 : ℤ) < f (k+1+1 : ℤ) * g (k+1 : ℤ) := by
        apply lt_of_mul_lt_mul_left _ a.1.le
        have eq := congrArg (fun y => y * f (k+1 : ℤ)) z
        linarith only [mul_pos w p, eq, mul_le_mul_of_nonneg_left hw a.2.le]
      have pn := hp (k+1+1) hk
      push_cast at pn
      have lt' : f 0 * g (k+1+1 : ℤ) < f (k+1+1 : ℤ) * g 0 := by
        apply lt_of_mul_lt_mul_left _ p.le
        linarith only [mul_lt_mul_of_pos_left lt gp, mul_le_mul_of_nonneg_right hm pn.le]
      exact ⟨lt.le, lt'.le, fun _ => lt'⟩
  have h := (seq (d-1) (by omega)).2.2 (by omega)
  rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel] at h

lemma obstruction (d u m n j : ℕ) (hd : 8 ≤ d) (hu : 2*d ≤ u)
    (hn : u^2 = n+2+2*m) (hj : j = (n-u)/2) (hdj : d ≤ j)
    (hap : 2*n.choose j = n.choose (j-d) + n.choose (j+d))
    (f : ℤ → ℤ) (hf : f (-1) = f 1) (hend : f d ≤ f 0)
    (hb : 0 ≤ L (n+2) m f 0)
    (hs : ∀ t : ℕ, 0 < t → t < d → 0 < L (n+2) m f t) : False := by
  have hpar : u^2 % 2 = u % 2 := by
    rw [sq, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one u with h|h <;> simp [h]
  have e : n = 2*j + u := by omega
  have hz : (n:ℤ) = 2*j+u := by exact_mod_cast e
  have hu' : (u:ℤ)^2 = (n:ℤ)+2+2*m := by exact_mod_cast hn
  have hp (t : ℕ) (ht : t ≤ d) : 0 < S n j t := by
    have h := Nat.choose_pos (show ((j:ℤ)+t).toNat ≤ n by omega)
    unfold S
    omega
  have ha (t : ℕ) (ht : t < d) :
      0 < A (n+2) m t ∧ 0 < A (n+2) m (-(t:ℤ)) := by
    have p : (u:ℤ) < n+2-2*(t:ℤ) := by omega
    have q : (u:ℤ) < n+2+2*(t:ℤ) := by omega
    unfold A
    constructor
    · nlinarith only [hu', sq_lt_sq' (by omega : -(n+2+2*(t:ℤ)) < (u:ℤ)) q]
    · nlinarith only [hu', sq_lt_sq' (by omega : -(n+2-2*(t:ℤ)) < (u:ℤ)) p]
  have he (t : ℕ) (ht : t < d) : L (n+2) m (S n j) t = 0 :=
    recurrence n j m _ u _ rfl hu' hz (by omega) (by omega) (by omega)
  have hg : S n j (-1) = S n j 1 := by simp [S, add_comm, sub_eq_add_neg]
  have h := compare d (n+2) m f (S n j) (by omega) hf hg hp ha he hb hs
  have eq : S n j d = S n j 0 := by
    unfold S
    rw [show ((j:ℤ)+d).toNat = j+d by omega, show ((j:ℤ)-d).toNat = j-d by omega]
    simp only [add_zero, sub_zero, Int.toNat_natCast]
    omega
  rw [eq] at h
  exact h.not_ge (mul_le_mul_of_nonneg_right hend (hp 0 (by omega)).le)

-- Negate the lower comparison polynomial so that L F is positive.
def F (r m n t : ℤ) : ℤ :=
  -(45*(r^2-r-2*m) + 64*t^2*(n-t^2))

set_option maxHeartbeats 2200000 in
lemma strict (r m n t : ℤ) (hn : 64 ≤ n) (hm : n ≤ 2*m) (hm' : m ≤ 2*n)
    (hr : 2*n ≤ r) (ht : 1 ≤ t) (ht' : t^2 ≤ n) :
    0 < L r m (F r m n) t := by
  let h := t^2
  let k := n-h
  let a := 2*m-n
  let b := r-2*n
  have ha : 0 ≤ a := by unfold a; omega
  have ha' : a ≤ 3*n := by unfold a; omega
  have hb : 0 ≤ b := by unfold b; omega
  have hh : 1 ≤ h := by unfold h; nlinarith
  have hh' : 0 < h := by omega
  have hk : 0 ≤ k := by unfold k h; omega
  have e : L r m (F r m n) t =
      a*(180*b^2 + (720*n-180)*b + 256*h*k + n*(720*n-1308) +
        128*(n-1) + 48*k + 180*(3*n-a)) +
      b^2*(100*h+52*k+128) +
      b*(1216*h^2 + 208*(h-k)^2 + (2460*h-128) + 460*k) +
      16*(3*h-k)^2*(17*h+13*k) + 6868*h^2 + 3768*h*k + 384*(h-1)*k +
      128*h + 356*k^2 := by
    unfold L A F a b k h
    ring
  rw [e]
  have h1 : 0 ≤ 720*n-180 := by omega
  have h2 : 0 ≤ 720*n-1308 := by omega
  have h3 : 0 ≤ n-1 := by omega
  have h4 : 0 ≤ 3*n-a := by omega
  have h5 : 0 ≤ 2460*h-128 := by omega
  have h6 : 0 ≤ h-1 := by omega
  have hn' : 0 < n := by omega
  positivity

lemma main (d u m n j : ℕ) (hd : 8 ≤ d) (hu : 2*d ≤ u)
    (hm : m < 2*(d-1)^2) (hm' : d^2 ≤ 2*m)
    (hn : u^2 = n+2+2*m) (hj : j = (n-u)/2) (hdj : d ≤ j)
    (hgap : d*(u-d) < j+d)
    (hap : 2*n.choose j = n.choose (j-d) + n.choose (j+d)) : False := by
  have ds : 64 ≤ d^2 := by nlinarith
  have hs : d^2 ≤ d*(u-d) := by
    rw [sq]
    exact Nat.mul_le_mul_left d (by omega)
  have hr : 2*(d:ℤ)^2 ≤ (n:ℤ)+2 := by
    have hr' : 2*d^2 ≤ n+2 := by omega
    exact_mod_cast hr'
  have hn' : 64 ≤ (d:ℤ)^2 := by exact_mod_cast ds
  have h1 : (d:ℤ)^2 ≤ 2*m := by exact_mod_cast hm'
  have h2 : (m:ℤ) ≤ 2*(d:ℤ)^2 := by
    exact_mod_cast (show m ≤ 2*d^2 from hm.le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  apply obstruction d u m n j hd hu hn hj hdj hap (F (n+2) m ((d:ℤ)^2))
  · unfold F
    ring
  · apply le_of_eq
    unfold F
    ring
  · have ep : 0 ≤ ((n:ℤ)+2)^2-((n:ℤ)+2)-2*m := by
      nlinarith [mul_nonneg (show 0 ≤ (n:ℤ)+2 by omega) (show 0 ≤ (n:ℤ)+2-3 by omega)]
    have eq : L (n+2) m (F (n+2) m ((d:ℤ)^2)) 0 =
        (((n:ℤ)+2)^2-((n:ℤ)+2)-2*m)*(360*m-128*(d:ℤ)^2+128) := by
      unfold L A F
      ring
    rw [eq]
    exact mul_nonneg ep (by omega)
  · intro t ht htd
    exact strict _ _ _ _ hn' h1 h2 hr (by omega)
      (by exact_mod_cast Nat.pow_le_pow_left htd.le 2)

end PascalUpper

theorem OMA.solution : OMA.R_oeis_a062730_R2_H1_R1_H1_R2.H3 := by
  intro d m u hd _ _ hm hm' hu n j hdj hgap _ hap
  have hn : u^2 = n+2+2*m := by
    have hs : 4*d^2 ≤ u^2 := by nlinarith
    have hsm : (d-1)^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) _
    unfold n
    omega
  exact (PascalUpper.main d u m n j hd hu hm hm' hn rfl hdj hgap hap).elim

