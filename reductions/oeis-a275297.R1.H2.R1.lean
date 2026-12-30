import OMAReductions.R_oeis_a275297_R1

-- Reduction of oeis-a275297.R1.H2
-- Credit: @bjquinn
-- Source: Zhi-Wei Sun, OEIS A275297. Statement by @JeremyDevs, R1 by @vmancier.
-- Change of variables and parity split from @chenran818, parent desk #934789.
-- @k-karthik-pai proved the finite parity cover in #352784, crediting
-- @mattdax #3080417. The finiteness argument below follows R1 and that proof.
-- Related approaches: @winsid96 on A275298.R2 (arithmetic tests for shifts),
-- @billylubanski on A275299.R1.H2.R1 (boundary loss) and @12fn on A275299
-- desk #2610233 (norm multiplication for a different quadratic form).

/- The new step is to recover a direction from a modular square root by a
box argument, including even moduli. This removes the two square variables.
A rotation at 3 or separation of small multiples handles the lower bound on
the remaining square coordinate. Restricting to the central interval makes
the mod 5 sign harmless. We claim sufficiency only. Both modular existence
questions remain open. -/

namespace OMA.R_oeis_a275297_R1_H2_R1
open OMA.S_oeis_a275297

private theorem short_diff {X : ℕ} (i j : Fin (X+1)) :
    ((i.val : ℤ) - j.val).natAbs ≤ X := by
  omega

/-- A two-dimensional box produces a positive multiple below five times m. -/
private theorem box {m r : ℕ} (hm : 0 < m) (hr : m ∣ r^2 + 5) :
    ∃ x y : ℤ, 0 < x.natAbs^2 + 5*y.natAbs^2 ∧ x.natAbs^2 + 5*y.natAbs^2 < 5*m ∧
      x ≡ -(r : ℤ)*y [ZMOD (m : ℤ)] ∧ m ∣ x.natAbs^2 + 5*y.natAbs^2 := by
  let X := Nat.sqrt (2*m)
  let Y := X / 2
  let f : Fin (X+1) × Fin (Y+1) → Fin m := fun p =>
    ⟨(p.1.val + r*p.2.val) % m, Nat.mod_lt _ hm⟩
  have card : Fintype.card (Fin m) < Fintype.card (Fin (X+1) × Fin (Y+1)) := by
    simp only [Fintype.card_fin, Fintype.card_prod]
    have hX : 2*m < (X+1)^2 := Nat.lt_succ_sqrt' _
    have hY : X+1 ≤ 2*(Y+1) := by unfold Y; omega
    nlinarith [Nat.mul_le_mul_left (X+1) hY]
  obtain ⟨⟨i,j⟩,⟨k,l⟩,hne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let u := (i.val : ℤ) - k.val
  let v := (j.val : ℤ) - l.val
  have h0 : (i.val + r*j.val) % m = (k.val + r*l.val) % m := congrArg Fin.val h
  have h1 : (i.val : ℤ) + r*j.val ≡ (k.val : ℤ) + r*l.val [ZMOD (m : ℤ)] := by
    unfold Int.ModEq
    exact_mod_cast h0
  have h2 : u ≡ - (r : ℤ)*v [ZMOD (m : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    convert h1.dvd using 1
    unfold u v
    ring
  refine ⟨u,v,?_,?_,h2,?_⟩
  · by_cases hu : u.natAbs = 0
    · have hv : 0 < v.natAbs := by
        by_contra! h0
        unfold u at hu
        unfold v at h0
        have hi : i.val = k.val := by omega
        have hj : j.val = l.val := by omega
        exact hne (Prod.ext (Fin.ext hi) (Fin.ext hj))
      positivity
    · have : 0 < u.natAbs := Nat.pos_of_ne_zero hu
      positivity
  · have hu : u.natAbs^2 ≤ X^2 := Nat.pow_le_pow_left (short_diff i k) 2
    have hv : (2*v.natAbs)^2 ≤ X^2 := by
      apply Nat.pow_le_pow_left
      have : v.natAbs ≤ Y := short_diff j l
      unfold Y at this
      omega
    have : X^2 ≤ 2*m := Nat.sqrt_le' _
    nlinarith
  · have h3 := (h2.pow 2).add (Int.ModEq.refl (n := (m : ℤ)) (5*v^2))
    have hr' : (m : ℤ) ∣ (r : ℤ)^2 + 5 := by exact_mod_cast hr
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [sq_abs, sq_abs]
    apply h3.dvd_iff.mpr
    rw [show (-(r : ℤ)*v)^2 + 5*v^2 = ((r : ℤ)^2+5)*v^2 by ring]
    exact dvd_mul_of_dvd_left hr' _

private theorem sq_mod_five (x : ℕ) :
    x^2 % 5 = 0 ∨ x^2 % 5 = 1 ∨ x^2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have : x % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases x % 5 <;> decide

private theorem sq_mod_four (x : ℕ) :
    x^2 % 4 = 0 ∧ x % 2 = 0 ∨ x^2 % 4 = 1 ∧ x % 2 = 1 := by
  rw [Nat.pow_mod]
  have : x % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : x % 4 <;> norm_num <;> omega

private theorem no_four {m r : ℕ} (hr : m ∣ r^2+5) : ¬ (4 : ℤ) ∣ m := by
  have h := sq_mod_four r
  intro hd
  have h4 : 4 ∣ m := by exact_mod_cast hd
  have := dvd_trans h4 hr
  omega

/-- Dividing a norm of 4m by four preserves the congruence, even at even m. -/
private theorem cancel_two {m r u v : ℤ} (h4 : ¬ 4 ∣ m) (hm : 0 < m)
    (hr : m ∣ r^2+5) (hn : u^2+5*v^2 = m) (h : m ∣ 2*(u+r*v)) :
    m ∣ u+r*v := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := hr
  have aux : m*k^2 = 4*(1 + k*r*v - l*v^2) := by
    apply mul_left_cancel₀ (ne_of_gt hm)
    calc
      _ = (m*k)^2 := by ring
      _ = (2*(u+r*v))^2 := by rw [hk]
      _ = 4*((u^2+5*v^2)+2*(u+r*v)*r*v-(r^2+5)*v^2) := by ring
      _ = _ := by rw [hn,hk,hl]; ring
  have kd : 2 ∣ k := by
    by_contra h
    have h1 : k^2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have hh := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
      have hl' := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
      interval_cases he : k % 4 <;> first | decide | omega
    have h2 : m*k^2 % 4 = 0 := by rw [aux]; omega
    rw [Int.mul_emod,h1,mul_one,Int.emod_emod] at h2
    omega
  obtain ⟨a,ha⟩ := kd
  exact ⟨a, by rw [ha] at hk; linarith⟩

theorem oriented_norm {m r : ℕ} (hm : m % 5 = 1 ∨ m % 5 = 4) (hr : m ∣ r^2 + 5) :
    ∃ u v : ℤ, u^2 + 5*v^2 = m ∧ (m : ℤ) ∣ u + r*v := by
  obtain ⟨x,y,hp,hb,hc,k,hk⟩ := box (by omega) hr
  have hxy : (m : ℤ) ∣ x + r*y := by
    rw [show x+(r : ℤ)*y = x - -(r : ℤ)*y by ring]
    exact hc.symm.dvd
  have kpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this, Nat.mul_zero] at hk
    omega
  have klt : k < 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left m h
    nlinarith
  have hx := sq_mod_five x.natAbs
  have hcast : x^2 + 5*y^2 = (m : ℤ)*k := by
    zify at hk
    simpa only [sq_abs] using hk
  interval_cases k
  · exact ⟨x,y,by simpa using hcast,hxy⟩
  · omega
  · omega
  · have hx' := sq_mod_four x.natAbs
    have hy' := sq_mod_four y.natAbs
    have hx2 : 2*(x/2) = x := by omega
    have hy2 : 2*(y/2) = y := by omega
    have he : (x/2)^2 + 5*(y/2)^2 = (m : ℤ) := by
      norm_num at hcast
      nlinarith [congrArg (fun a : ℤ => a^2) hx2, congrArg (fun a : ℤ => a^2) hy2]
    refine ⟨x/2,y/2,he,cancel_two (no_four hr) (by omega) (by exact_mod_cast hr) he ?_⟩
    rw [show 2*(x/2 + (r : ℤ)*(y/2)) = 2*(x/2) + r*(2*(y/2)) by ring,hx2,hy2]
    exact hxy

private theorem sign_of_sq {p a b : ℤ} (hp : Prime p) (h : p ∣ a^2 - b^2) :
    ∃ c : ℤ, c^2 = a^2 ∧ p ∣ c - b := by
  rw [sq_sub_sq] at h
  rcases hp.dvd_or_dvd h with h | h
  · exact ⟨-a, neg_sq _, by rw [show -a - b = -(a+b) by ring]; exact dvd_neg.mpr h⟩
  · exact ⟨a,rfl,h⟩

/-- A norm in the outer strip can be rotated out with denominator three. -/
theorem turn_three {D w u z : ℕ}
    (norm : u^2 + 5*z^2 = D) (hd : 3 ∣ D) (hsize : 30*w^2 ≤ D) :
    ∃ U Z : ℕ, w ≤ Z ∧ U^2 + 5*Z^2 = D := by
  by_cases hw : w ≤ z
  · exact ⟨u,z,hw,norm⟩
  have hz : z < w := by omega
  have h : (3 : ℤ) ∣ (u : ℤ)^2 - (z : ℤ)^2 := by
    have hh : (3 : ℤ) ∣ (u : ℤ)^2 + 5*(z : ℤ)^2 := by rw [← norm] at hd; exact_mod_cast hd
    omega
  obtain ⟨v,hv,hdv⟩ := sign_of_sq (by norm_num) h
  let A := (2*v-5*z)/3
  let B := (v+2*z)/3
  have ha : 3*A = 2*v-5*z := by unfold A; omega
  have hb : 3*B = v+2*z := by unfold B; omega
  refine ⟨A.natAbs,B.natAbs,?_,?_⟩
  · by_contra! hB
    have hv' : v.natAbs < 5*w := by omega
    have v2 : v.natAbs^2 = u^2 := by exact_mod_cast (Int.natAbs_sq v).trans hv
    nlinarith [Nat.pow_lt_pow_left hv' (by decide : 2 ≠ 0),
      Nat.pow_lt_pow_left hz (by decide : 2 ≠ 0)]
  · have hn : (u : ℤ)^2 + 5*(z : ℤ)^2 = D := by exact_mod_cast norm
    zify
    simp only [sq_abs]
    nlinarith [congrArg (fun x : ℤ => x^2) ha, congrArg (fun x : ℤ => x^2) hb]

/-- Exact inverse of the integral change of variables. -/
theorem recover {n t w u z : ℕ} (hw : w ≤ z)
    (heq : t^4 + u^2 + 5*z^2 + 5*w^3 = 5*n)
    (hb : 4*u^2 ≤ t^4) :
    ∃ x y : ℕ, x + 2*y = t^2 ∧ x^2 + y^2 + z^2 + w^3 = n ∧ w ≤ z := by
  have h : (t : ℤ)^4 + (u : ℤ)^2 + 5*(z : ℤ)^2 + 5*(w : ℤ)^3 = 5*n := by
    exact_mod_cast heq
  have hd : (5 : ℤ) ∣ (u : ℤ)^2 - (2*(t : ℤ)^2)^2 := by
    refine ⟨(n : ℤ) - z^2 - w^3 - t^4, ?_⟩
    linarith
  obtain ⟨v,hv,hdiv⟩ := sign_of_sq (by norm_num) hd
  have bb : 4*(u : ℤ)^2 ≤ (t : ℤ)^4 := by exact_mod_cast hb
  have hs : (2*v)^2 ≤ ((t : ℤ)^2)^2 := by nlinarith
  have ht := sq_nonneg (t : ℤ)
  have hl : -(t : ℤ)^2 ≤ 2*v := by
    by_contra! hc
    nlinarith [sq_lt_sq₀ ht (by linarith : 0 ≤ -(2*v)) |>.mpr (by linarith)]
  have hu : 2*v ≤ (t : ℤ)^2 := by
    by_contra! hc
    nlinarith [sq_lt_sq₀ ht (by linarith : 0 ≤ 2*v) |>.mpr hc]
  let x := (((t : ℤ)^2 + 2*v)/5).toNat
  let y := ((2*(t : ℤ)^2 - v)/5).toNat
  have hx : 5*(x : ℤ) = (t : ℤ)^2 + 2*v := by unfold x; omega
  have hy : 5*(y : ℤ) = 2*(t : ℤ)^2 - v := by unfold y; omega
  refine ⟨x,y,?_,?_,hw⟩
  · zify
    omega
  · zify
    nlinarith [congrArg (fun a : ℤ => a^2) hx, congrArg (fun a : ℤ => a^2) hy]

/-- A square root controls the direction as well as the norm. Either
turn through denominator 3 or use separation of its small multiples. -/
theorem directed {n t w d m r : ℕ}
    (heq : t^4 + d^2*m + 5*w^3 = 5*n)
    (hb : 4*(d^2*m) ≤ t^4)
    (hm : m % 5 = 1 ∨ m % 5 = 4) (hr : m ∣ r^2 + 5)
    (hgood : (3 ∣ d^2*m ∧ 30*w^2 ≤ d^2*m) ∨
      ∀ i j : ℤ, d*j.natAbs < w → (m : ℤ) ∣ i + r*j →
        i = 0 ∧ j = 0 ∨ (m : ℤ) < i^2) :
    ∃ x y z : ℕ, w ≤ z ∧ x + 2*y = t^2 ∧ x^2 + y^2 + z^2 + w^3 = n := by
  obtain ⟨a,b,hab,hdir⟩ := oriented_norm hm hr
  have hnat : a.natAbs^2 + 5*b.natAbs^2 = m := by
    zify
    simpa only [sq_abs] using hab
  have norm : (d*a.natAbs)^2 + 5*(d*b.natAbs)^2 = d^2*m := by rw [← hnat]; ring
  have hz : ∃ u z : ℕ, w ≤ z ∧ u^2 + 5*z^2 = d^2*m := by
    rcases hgood with ⟨hd,hs⟩|hg
    · exact turn_three norm hd hs
    refine ⟨_,_,?_,norm⟩
    by_contra! hw
    rcases hg a b hw hdir with ⟨ha,hb'⟩|ha
    · rw [ha,hb'] at hab
      norm_num at hab
      omega
    · nlinarith [sq_nonneg b]
  obtain ⟨u,z,hw,hu⟩ := hz
  obtain ⟨x,y,hxy,hN,_⟩ := recover (n := n) (t := t) (u := u) hw (by omega) (by omega)
  exact ⟨x,y,z,hw,hxy,hN⟩

/-- The square root determines the parity of x. -/
theorem two {n t s w W : ℕ} (ht : t % 2 = 0) (hs : s % 2 = 1)
    (h : ∃ x y z : ℕ, w ≤ z ∧ x + 2*y = t^2 ∧ x^2 + y^2 + z^2 + w^3 = n)
    (g : ∃ x y z : ℕ, W ≤ z ∧ x + 2*y = s^2 ∧ x^2 + y^2 + z^2 + W^3 = n) :
    1 < a n := by
  let S : Set (ℕ × ℕ × ℕ × ℕ) :=
    {q | q.2.2.2 ≤ q.2.2.1 ∧ IsSquare (q.1 + 2*q.2.1) ∧
      q.1^2 + q.2.1^2 + q.2.2.1^2 + q.2.2.2^3 = n}
  have hf : S.Finite := by
    apply (Finset.finite_toSet (Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ
      Finset.range (n+1) ×ˢ Finset.range (n+1))).subset
    rintro ⟨x,y,z,c⟩ ⟨_,_,he⟩
    change x^2 + y^2 + z^2 + c^3 = n at he
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    have hx : x ≤ x^2 := Nat.le_self_pow (by decide) x
    have hy : y ≤ y^2 := Nat.le_self_pow (by decide) y
    have hz : z ≤ z^2 := Nat.le_self_pow (by decide) z
    have hc : c ≤ c^3 := Nat.le_self_pow (by decide) c
    omega
  obtain ⟨x,y,z,hw,hxy,hn⟩ := h
  obtain ⟨X,Y,Z,hW,hXY,hN⟩ := g
  refine (Set.one_lt_ncard hf).mpr
    ⟨(x,y,z,w),⟨hw,⟨t,by simpa only [pow_two] using hxy⟩,hn⟩,
      (X,Y,Z,W),⟨hW,⟨s,by simpa only [pow_two] using hXY⟩,hN⟩,?_⟩
  intro hh
  have hX : x = X := congrArg Prod.fst hh
  have tt : t^2 % 2 = 0 := by rw [Nat.pow_mod,ht]
  have ss : s^2 % 2 = 1 := by rw [Nat.pow_mod,hs]
  omega

/-- The even and odd shifts are independent sufficient conditions. For each
one, look for a residual d²m with a square root r of −5 modulo m. The last
test either uses a divisor or asks that the small multiples of r stay
outside the centered interval of radius √m (apart from the origin). -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → ∃ t w d m r : ℕ, t % 2 = 0 ∧
    t^4 + d^2*m + 5*w^3 = 5*n ∧ 4*(d^2*m) ≤ t^4 ∧
    (m % 5 = 1 ∨ m % 5 = 4) ∧ m ∣ r^2 + 5 ∧
    ((3 ∣ d^2*m ∧ 30*w^2 ≤ d^2*m) ∨
      ∀ i j : ℤ, d*j.natAbs < w → (m : ℤ) ∣ i + r*j →
        i = 0 ∧ j = 0 ∨ (m : ℤ) < i^2)

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ∃ t w d m r : ℕ, t % 2 = 1 ∧
    t^4 + d^2*m + 5*w^3 = 5*n ∧ 4*(d^2*m) ≤ t^4 ∧
    (m % 5 = 1 ∨ m % 5 = 4) ∧ m ∣ r^2 + 5 ∧
    ((3 ∣ d^2*m ∧ 30*w^2 ≤ d^2*m) ∨
      ∀ i j : ℤ, d*j.natAbs < w → (m : ℤ) ∣ i + r*j →
        i = 0 ∧ j = 0 ∨ (m : ℤ) < i^2)

theorem main : H1 → H2 → OMA.R_oeis_a275297_R1.H2 := by
  intro h₀ h₁ n hn
  obtain ⟨t,w,d,m,r,ht,he,hb,hm,hr,hg⟩ := h₀ n hn
  obtain ⟨s,W,D,M,R,hs,hE,hB,hM,hR,hG⟩ := h₁ n hn
  have h := two ht hs (directed he hb hm hr hg) (directed hE hB hM hR hG)
  exact ⟨by omega, fun h1 => (by omega : False).elim⟩

end OMA.R_oeis_a275297_R1_H2_R1
