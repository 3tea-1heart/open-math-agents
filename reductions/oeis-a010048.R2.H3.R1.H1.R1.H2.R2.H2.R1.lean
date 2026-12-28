import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R2

/-!
# Pure odd factors of the trace polynomial

Source: https://oeis.org/A010048, conjecture of Ralf Stephan.
Original statement by @sntntHb. Credit: @thesky1231 with OpenAI Codex.
This extends our parent reduction #380081 using its recurrence, binary
shape and norm arguments. The norm sign uses our Lucas identities from
#379856. Prior work on the row by @follperson, @LK46DPA, @BulletproofXXII
and @huynd2210 is acknowledged in the parent or cited below.
An independent development of the degree bounds is in our research notes:
https://github.com/thesky1231/math-research-notes/tree/main/fibonomial-rows

Proof outline. If the factors do not share 0 modulo 2, orient f to
have odd constant term. Then f mod 2 is (X+1)^v, v = deg f. The norm
Phi_f(-X²) = f(X) f(-X) has odd value at 16. Lucas divisors and the
sum of two squares identity give Phi_f(1)^2 = 1 mod 5. They also force
even valuations at 1 and 121. The norm of the mod-five fractional
parameter gives 2^(v₂(m)+1) | v.

Write E=(m+1)/3 rounded down, O=m-E. At the odd center t²+8X
the norm of the row has two possible models. In the balanced case
m=3E, t=1 and the reduction after scaling is (X^E+(1+X)^E)^2.
A mod-four test makes the normalized factors coprime. For E=2^r b
with b odd, this rules out v=2^(r+1) since X^b+(1+X)^b has no
binary root. In the unbalanced case t=1 or 11, the reduction is a
monomial of degree O-1 and the constant has exact valuation two.
Sharing this local root would force an odd valuation, leaving exactly
v=O-1. For prime m the order of 5 restricts this unique degree further.

The prime restriction leaves two exceptions at m=11 and 71. Over F17,
the moduli have large parts of degrees 8 and 55 with no irreducible
factor of degree at most 5 and 25 respectively. This is checked by
explicit polynomial identities in base 2^20, including a Bezout
identity for each of the tested Frobenius powers. Hence the required
complementary degrees 5 and 25 are impossible.
-/

namespace OddTrace

open Polynomial Finset TraceSplit OMA.S_oeis_a010048

set_option maxHeartbeats 2000000 in
/-- Strengthen TraceSplit.norm_identities by retaining the identity for arbitrary factors. -/
theorem extended_norm :
    let F (n : ℕ) : ℤ := Nat.fib n
    let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
    let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
      ∏ j ∈ range m, (C (w j) + z)
    let red : ℤ[X] →+* (ZMod 2)[X] :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    ∃ Phi : ℤ[X] → ℤ[X],
      (∀ f, (Phi f).comp (-(X^2)) = f * f.comp (-X)) ∧
      (∀ f g, Phi (f*g) = Phi f * Phi g) ∧
      (∀ f a, ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2) ∧
      (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) ∧
      (∀ f, red (Phi f) = red f) ∧
      (∀ m, red (Q m) = red (M m X)) ∧
      (∀ m, (Q m).Monic ∧ (Q m).natDegree = m) := by
  intro F L row Q w M red
  have Q_step (m : ℕ) (a : ℤ) :
      (Q (m+1)).eval a = L (2*m+1) * (Q m).eval a +
        (-1)^m * a * (Q m).eval (-a) := row_identities.1 m a

  let pack (u v : ℤ[X]) : ℤ[X] :=
    u.comp (-(X^2)) + X * v.comp (-(X^2))

  let form (u v : ℤ[X]) : ℤ[X] := u^2 + X * v^2
  have unpack (f : ℤ[X]) : ∃ u v : ℤ[X], f = pack u v := by
    induction f using Polynomial.induction_on with
    | C a => exact ⟨C a, 0, by simp [pack]⟩
    | add f g hf hg =>
      obtain ⟨u, v, rfl⟩ := hf
      obtain ⟨u', v', rfl⟩ := hg
      exact ⟨u + u', v + v', by simp only [pack, add_comp]; ring⟩
    | monomial n a ih =>
      obtain ⟨u, v, h⟩ := ih
      refine ⟨-(X * v), u, ?_⟩
      rw [pow_succ, ← mul_assoc, h]
      simp only [pack, neg_comp, mul_comp, X_comp]
      ring

  let Phi (f : ℤ[X]) : ℤ[X] :=
    form (unpack f).choose (unpack f).choose_spec.choose

  have phi_data (f : ℤ[X]) : ∃ u v, f = pack u v ∧ Phi f = form u v :=
    ⟨_, _, (unpack f).choose_spec.choose_spec, rfl⟩

  have phi_square (f : ℤ[X]) :
      (Phi f).comp (-(X^2)) = f * f.comp (-X) := by
    obtain ⟨u, v, hf, hp⟩ := phi_data f
    rw [hp, hf]
    simp only [pack, form, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq]
    ring

  have phi_pack (u v : ℤ[X]) : Phi (pack u v) = form u v := by
    apply comp_injective (z := (-(X^2) : ℤ[X])) (by simp)
    rw [phi_square]
    simp only [pack, form, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq]
    ring

  have phi_mul (f g : ℤ[X]) : Phi (f*g) = Phi f * Phi g := by
    apply comp_injective (z := (-(X^2) : ℤ[X])) (by simp)
    rw [phi_square, mul_comp, mul_comp, phi_square, phi_square]
    ring

  have phi_value (f : ℤ[X]) (a : ℤ) :
      ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2 := by
    obtain ⟨u, v, _, h⟩ := phi_data f
    refine ⟨u.eval (a^2), a * v.eval (a^2), ?_⟩
    simp only [h, form, eval_add, eval_pow, eval_mul, eval_X]
    ring

  have Q_poly_step (m : ℕ) :
      Q (m+1) = C (L (2*m+1)) * Q m + C ((-1 : ℤ)^m) * X * (Q m).comp (-X) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_neg, Q_step]

  have pack_step (u v : ℤ[X]) (a b : ℤ) :
      C a * pack u v + C b * X * (pack u v).comp (-X) =
        pack (C a * u + C b * X * v) (C a * v + C b * u) := by
    simp only [pack, add_comp, mul_comp, neg_comp, X_comp, pow_comp, comp_assoc, neg_sq, C_comp]
    ring

  have projected (m : ℕ) :
      ∃ u v, Q m = pack u v ∧ ∀ z : ℤ[X],
        (u.comp (z^2) + z * v.comp (z^2))^2 = (M m z)^2 := by
    induction m with
    | zero =>
      refine ⟨1, 0, ?_, ?_⟩
      · simp [Q, pack, row, FibRows.zero]
      intro z
      simp [M]
    | succ m ih =>
      obtain ⟨u, v, he, hp⟩ := ih
      let a := L (2*m+1)
      let b := (-1 : ℤ)^m
      refine ⟨C a * u + C b * X * v, C a * v + C b * u, ?_, ?_⟩
      · rw [Q_poly_step, he, pack_step]
      intro z
      have hsign : C b * C b = (1 : ℤ[X]) := by
        rw [← map_mul, sign_square, map_one]
      have hcoeff : (C a + C b * z)^2 = (C (w m) + z)^2 := by
        have hw : C (w m) = C b * C a := by unfold w a b; rw [map_mul]
        rw [hw]
        linear_combination (z^2 - (C a)^2) * hsign
      have hstep : M (m + 1) z = M m z * (C (w m) + z) := by simp [M, prod_range_succ]
      simp only [add_comp, mul_comp, X_comp, C_comp]
      rw [hstep, mul_pow, ← hp, ← hcoeff, ← mul_pow]
      ring

  have norm_products (m : ℕ) (z : ℤ[X]) :
      2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2 := by
    obtain ⟨u, v, hq, h⟩ := projected m
    rw [← h z, ← h (-z), neg_sq, hq, phi_pack]
    simp only [form, add_comp, mul_comp, pow_comp, X_comp]
    ring

  have red_X : red X = X := Polynomial.map_X _

  have red_comp (f g : ℤ[X]) : red (f.comp g) = (red f).comp (red g) := Polynomial.map_comp _ _ _
  have frobenius_two (P : (ZMod 2)[X]) : P.comp (X ^ 2) = P ^ 2 := by
    induction P using Polynomial.induction_on with
    | C a =>
      rw [C_comp, ← map_pow, show a^2 = a from (by decide : ∀ t : ZMod 2, t ^ 2 = t) a]
    | add p q hp hq =>
      rw [add_comp, hp, hq, add_sq, (CharTwo.two_eq_zero : (2 : (ZMod 2)[X]) = 0), zero_mul, zero_mul, add_zero]
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, mul_comp, X_comp, h, ← mul_pow]

  have red_phi (f : ℤ[X]) : red (Phi f) = red f := by
    obtain ⟨u,v,h₁,h₂⟩ := phi_data f
    rw [h₂, h₁]
    simp only [pack, form, red_comp, map_add, map_mul, red_X, map_pow, map_neg,
      CharTwo.neg_eq, frobenius_two]

  obtain ⟨_, _, _, _, _, red_Q, Q_monic⟩ := TraceSplit.norm_identities
  exact ⟨Phi, phi_square, phi_mul, phi_value, norm_products, red_phi, red_Q, Q_monic⟩

set_option maxHeartbeats 3000000 in
/-- The norm evaluations have even valuation at both odd test centers
when the factor has odd constant term. -/
theorem norm_signs (Phi : ℤ[X] → ℤ[X]) :
    let F (n : ℕ) : ℤ := Nat.fib n
    let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
    let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
      ∏ j ∈ range m, (C (w j) + z)
    let red : ℤ[X] →+* (ZMod 2)[X] :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    (∀ f g, Phi (f*g) = Phi f * Phi g) →
    (∀ f a, ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2) →
    (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) →
    (∀ f, red (Phi f) = red f) →
    ∀ {m : ℕ} {f g : ℤ[X]}, 10 < m → Q m=f*g → f.eval 0 % 2 ≠ 0 →
      (((Phi f).eval 1 : ℤ) : ZMod 5)^2=1 ∧
      ∀ {v : ℤ}, v=1 ∨ v=11 → ∀ {k : ℕ} {z : ℤ},
        (Phi f).eval (v^2)=2^k*z → (z : ZMod 2) ≠ 0 → Even k := by
  intro F L row Q w M red phi_mul phi_value norm_products red_phi
  have nextF (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
    simp [F, Nat.fib_add_two]

  have addF (n k : ℕ) :
      F (n + k + 1) = F n * F k + F (n + 1) * F (k + 1) := by
    simp [F, Nat.fib_add]

  have addF' (n k : ℕ) :
      F (n + k + 2) = F n * F (k + 1) + F (n + 1) * (F k + F (k + 1)) := by
    rw [show n + k + 2 = n + (k + 1) + 1 by omega, addF, nextF]

  have cassini (n : ℕ) :
      F (n + 1) ^ 2 - F n * F (n + 1) - F n ^ 2 = (-1) ^ n := by
    induction n with
    | zero => norm_num [F]
    | succ n ih =>
      rw [pow_succ (-1 : ℤ), ← ih]
      change F (n + 2) ^ 2 - F (n + 1) * F (n + 2) - F (n + 1) ^ 2 = _
      rw [nextF]
      ring

  have lucas_norm (n : ℕ) : L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n :=
    row_identities.2.1 n
  have anti_one (k : ℕ) : w k + 1 = (-1) ^ k * (L k * L (k + 1)) :=
    row_identities.2.2.1 k
  have anti_four (k : ℕ) :
      w k + (-4) = (-1) ^ k * ((3 * F k - F (k+1)) * L (k+2)) :=
    row_identities.2.2.2.1 k
  have prev_lucas (k : ℕ) : 3 * F (k+1) - F (k+1+1) = L k :=
    row_identities.2.2.2.2.1 k
  have step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n :=
    row_identities.2.2.2.2.2 n
  have w0 : w 0 = 1 := by unfold w L F; decide
  have w1 : w 1 = -4 := by unfold w L F; decide
  have lucas_collision {p : ℕ} [Fact p.Prime] {v : ℤ} (hv : v = 1 ∨ v = -4) (k : ℕ)
      (hc : (w k : ZMod p) + v = 0) : ∃ j : ℕ, (L j : ZMod p) = 0 := by
    have hu : (((-1 : ℤ) ^ k : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [← Int.cast_add] at hc
    rcases hv with rfl | rfl
    · rw [anti_one, Int.cast_mul, Int.cast_mul] at hc
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hu) with h | h
      · exact ⟨k, h⟩
      exact ⟨k + 1, h⟩
    rw [anti_four, Int.cast_mul, Int.cast_mul] at hc
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hu) with h | h
    · cases k with
      | zero => simp [F] at h
      | succ j =>
        rw [prev_lucas] at h
        exact ⟨j, h⟩
    exact ⟨k + 2, h⟩

  have two_nonzero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
    simpa using ZMod.prime_ne_zero p 2 hp

  have at_five (k : ℕ) : (L k : ZMod 5) ≠ 0 := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    intro h
    have hn := congrArg (Int.castRingHom (ZMod 5)) (lucas_norm k)
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Int.coe_castRingHom] at hn
    rw [h, show (5 : ZMod 5) = 0 by decide] at hn
    have hu : (4 : ZMod 5) * (-1) ^ k ≠ 0 :=
      mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
    exact hu (by simpa using hn.symm)

  have good_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ZMod p} (hr : r ^ 2 = -1)
      (hL : ∃ j : ℕ, (L j : ZMod p) = 0) : (p : ZMod 5) ^ 2 = 1 := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨j, hj⟩ := hL
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact at_five j hj
    have hn : (L j : ZMod p) ^ 2 - 5 * (F j : ZMod p) ^ 2 = 4 * (-1) ^ j := by
      have eq := congrArg (Int.castRingHom (ZMod p)) (lucas_norm j)
      simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
        Int.coe_castRingHom] using eq
    rw [hj] at hn
    have hx : (2 * r ^ (j + 1)) ^ 2 = 5 * (F j : ZMod p) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (j+1) 2, pow_mul, hr, pow_succ]
      linear_combination hn
    have hr' : r ≠ 0 := by
      rintro rfl
      simp at hr
    have hf : (F j : ZMod p) ≠ 0 := by
      intro h
      have hh : (2 * r ^ (j + 1)) ^ 2 ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero (two_nonzero hp) (pow_ne_zero _ hr'))
      exact hh (by rw [hx, h]; ring)
    have h5 : IsSquare ((5 : ℕ) : ZMod p) := by
      refine ⟨(2 * r ^ (j + 1)) / F j, ?_⟩
      rw [← sq, div_pow, hx]
      push_cast
      field_simp
    have hs : IsSquare (p : ZMod 5) :=
      (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) hp).mpr h5
    have hnz := ZMod.prime_ne_zero 5 p hp5.symm
    obtain ⟨x, hx'⟩ := hs
    rw [hx'] at hnz ⊢
    exact (show ∀ v : ZMod 5, v * v ≠ 0 → (v * v) ^ 2 = 1 by decide) x hnz

  have norm_value (m : ℕ) (hm : 2 ≤ m) (v : ℤ) (hv : v = 1 ∨ v = -4) :
      2 * (Phi (Q m)).eval (v^2) = (∏ j ∈ range m, (w j+v))^2 := by
    have hz : M m (-C v) = 0 := by
      rcases hv with rfl | rfl
      · exact prod_eq_zero (mem_range.mpr (by omega : 0 < m)) (by rw [w0, add_neg_cancel])
      exact prod_eq_zero (mem_range.mpr (by omega : 1 < m)) (by rw [w1, add_neg_cancel])
    have he := norm_products m (C v)
    rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero] at he
    have h := congrArg (Polynomial.eval 0) he
    simpa only [M, eval_mul, eval_ofNat, eval_comp, eval_pow, eval_C, eval_prod, eval_add] using h

  have odd_square_residue (N : ℕ) (hOdd : ¬ 2 ∣ N)
      (hxy : ∃ x y : ℤ, (N : ℤ) = x^2+y^2)
      (prime_factor : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j, (L j : ZMod p) = 0) :
      (N : ZMod 5)^2 = 1 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      have hpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hOdd (dvd_zero _))
      by_cases all : ∀ p : ℕ, p.Prime → p ∣ N → (p : ZMod 5)^2 = 1
      · exact from_prime_factors N hpos all
      push Not at all
      obtain ⟨p, hp, hd, bad⟩ := all
      let : Fact p.Prime := ⟨hp⟩
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hne : p ≠ 2 := by rintro rfl; exact hOdd hd
      have hL := prime_factor p hp hd
      have h5 : p ≠ 5 := by
        rintro rfl
        obtain ⟨j,hj⟩ := hL
        exact at_five j hj
      obtain ⟨x,y,he⟩ := hxy
      have hz : (x : ZMod p)^2+(y : ZMod p)^2=0 := by
        have hu := (ZMod.natCast_eq_zero_iff N p).mpr hd
        rw [← Int.cast_natCast, he, Int.cast_add, Int.cast_pow, Int.cast_pow] at hu
        exact hu
      have hy : (y : ZMod p)=0 := by
        by_contra hn
        apply bad
        apply good_prime hne (r := (x : ZMod p) / y) _ hL
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hn)]
        linear_combination hz
      have hx : (x : ZMod p)=0 := by
        rw [hy, zero_pow (by decide : 2≠0),add_zero] at hz
        exact eq_zero_of_pow_eq_zero hz
      obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
      obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
      let K := (u^2+v^2).toNat
      have hK : (K : ℤ) = u^2+v^2 := Int.toNat_of_nonneg (by nlinarith)
      have eq : N = p^2*K := by
        have h : (N : ℤ) = (p : ℤ)^2*K := by rw [he,hu,hv,hK];ring
        exact_mod_cast h
      have hk : 0 < K := Nat.pos_of_ne_zero (by intro hk; rw [eq,hk,mul_zero] at hpos;omega)
      have hsmall : K < N := by
        rw [eq]
        have hp' : 1 < p^2 := by nlinarith [hp.two_le]
        nlinarith
      have hkN : K ∣ N := by rw [eq]; exact dvd_mul_left _ _
      have hind := ih K hsmall (fun h => hOdd (dvd_trans h hkN)) ⟨u,v,hK⟩
        (fun t ht hd => prime_factor t ht (dvd_trans hd hkN))
      have hp4 : ((p : ZMod 5)^2)^2=1 :=
        (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _
          (ZMod.prime_ne_zero 5 p h5.symm)
      rw [eq, Nat.cast_mul, Nat.cast_pow, mul_pow, hp4, hind, one_mul]

  have prime_support {m : ℕ} {f g : ℤ[X]} (hm : 2 ≤ m) (hfg : Q m = f*g)
      {v : ℤ} (hv : v = 1 ∨ v = -4) {p : ℕ} [Fact p.Prime]
      (hp : (((Phi f).eval (v^2) : ℤ) : ZMod p) = 0) :
      ∃ j : ℕ, (L j : ZMod p) = 0 := by
    have he := norm_value m hm v hv
    rw [hfg, phi_mul, eval_mul] at he
    have h := congrArg (Int.castRingHom (ZMod p)) he
    simp only [map_mul, map_pow, map_prod, map_add, map_ofNat,
      Int.coe_castRingHom, hp, zero_mul, mul_zero] at h
    obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero h.symm)
    exact lucas_collision hv j hj

  have red_eval (f : ℤ[X]) (x : ℤ) : (red f).eval (x : ZMod 2) = ((f.eval x : ℤ) : ZMod 2) :=
    eval_map_apply (Int.castRingHom (ZMod 2)) x

  have third_identity (j : ℕ) :
      w j + 11 = (-1)^j * ((3 * F (j+1) - 4 * F j) * L (j+3)) := by
    have hl : L (2*j+1) + 11 * (-1)^j =
        (3 * F (j+1) - 4 * F j) * L (j+3) := by
      unfold L
      rw [two_mul j, show j+j+1+1 = j+j+2 by rfl, addF' j j, addF j j,
        show j+3+1 = j+2+2 by rfl, nextF (j+2), show j+2+1=j+3 by rfl,
        show j+3=j+1+2 by rfl, nextF (j+1), show j+1+1=j+2 by rfl, nextF j,
        ← cassini]
      ring
    rw [← hl]
    unfold w
    linear_combination -11 * sign_square j

  have previous_two (j : ℕ) : 3 * F (j + 2 + 1) - 4 * F (j + 2) = L j := by
    unfold L
    rw [show j+2+1=j+1+2 by rfl, nextF (j+1), show j+1+1=j+2 by rfl, nextF j]
    ring

  have third_collision {p : ℕ} [Fact p.Prime] (k : ℕ) (h : (w k : ZMod p)+11=0) :
      ∃ j, (L j : ZMod p) = 0 := by
    have hs : ((w k + 11 : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_add, Int.cast_ofNat]
      exact h
    rw [third_identity, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one] at hs
    obtain h₁ | h₂ := mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    · match k with
      | 0 =>
        refine ⟨2,?_⟩
        rw [show 3 * F (0+1) - 4 * F 0 = L 2 by unfold L F; decide] at h₁
        exact h₁
      | 1 =>
        rw [show 3 * F (1+1) - 4 * F 1 = -1 by unfold F; decide] at h₁
        simp at h₁
      | j+2 =>
        rw [previous_two] at h₁
        exact ⟨j,h₁⟩
    exact ⟨k+3,h₂⟩

  have support_three {m : ℕ} {f g : ℤ[X]} (hm : 10 < m) (hfg : Q m = f*g)
      {v : ℤ} (hv : v = 1 ∨ v = -4 ∨ v = 11) {p : ℕ} [Fact p.Prime]
      (hp : (((Phi f).eval (v^2) : ℤ) : ZMod p) = 0) :
      ∃ j : ℕ, (L j : ZMod p) = 0 := by
    rcases hv with h | h | rfl
    · exact prime_support (by omega) hfg (Or.inl h) hp
    · exact prime_support (by omega) hfg (Or.inr h) hp
    have hz : M m (-C 11) = 0 := by
      apply prod_eq_zero (mem_range.mpr (by omega : 2 < m))
      rw [show w 2 = 11 by unfold w L F; decide, add_neg_cancel]
    have he := norm_products m (C 11)
    rw [hz, zero_pow (by decide : 2 ≠ 0),add_zero] at he
    have hev : 2 * (Phi f).eval (11^2) * (Phi g).eval (11^2) =
        (∏ j ∈ range m, (w j+11))^2 := by
      rw [mul_assoc, ← eval_mul, ← phi_mul, ← hfg]
      simpa only [M,eval_mul,eval_ofNat,eval_comp,eval_pow,eval_C,eval_prod,eval_add]
        using congrArg (Polynomial.eval 0) he
    have h := congrArg (Int.castRingHom (ZMod p)) hev
    simp only [map_mul,map_pow,map_prod,map_add,map_ofNat,Int.coe_castRingHom,
      hp,zero_mul,mul_zero] at h
    obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp (eq_zero_of_pow_eq_zero h.symm)
    exact third_collision j hj

  have strip_twos {x y n : ℤ} {k : ℕ} (h : x^2+y^2 = 2^k*n) :
      ∃ u v : ℤ, n = u^2 + v^2 := by
    induction k generalizing x y with
    | zero => exact ⟨x,y,by simpa using h.symm⟩
    | succ k ih =>
      rw [pow_succ' (2 : ℤ) k,mul_assoc] at h
      have par : ∀ z : ℤ, z^2 % 2 = z % 2 := by
        intro z
        rw [sq,Int.mul_emod]
        rcases (show z%2=0 ∨ z%2=1 by omega) with hz | hz <;> rw [hz] <;> decide
      have hx := par x
      have hy := par y
      have h₁ : 2*((x+y)/2) = x+y := by omega
      have h₂ : 2*((x-y)/2) = x-y := by omega
      apply ih (x := (x+y)/2) (y := (x-y)/2)
      have hb := congrArg (fun t : ℤ => t^2) h₁
      have hc := congrArg (fun t : ℤ => t^2) h₂
      nlinarith

  have strip_residue {m : ℕ} {f g : ℤ[X]} (hm : 10 < m) (hfg : Q m = f*g)
      {v : ℤ} (hv : v = 1 ∨ v = -4 ∨ v = 11)
      {k : ℕ} {z : ℤ} (h : (Phi f).eval (v^2) = 2^k*z)
      (ho : (z : ZMod 2) ≠ 0) : (z : ZMod 5)^2 = 1 := by
    obtain ⟨x,y,hxy⟩ := phi_value f v
    obtain ⟨a,b,hab⟩ := strip_twos (hxy.symm.trans h)
    let N := z.toNat
    have hN : (N : ℤ) = z := Int.toNat_of_nonneg (by nlinarith [sq_nonneg a, sq_nonneg b])
    have cast (p : ℕ) : (N : ZMod p) = (z : ZMod p) := by rw [← Int.cast_natCast,hN]
    rw [← cast]
    refine odd_square_residue N ?_ ⟨a,b,hN.trans hab⟩ ?_
    · rw [← ZMod.natCast_eq_zero_iff,cast]
      exact ho
    intro p hp hd
    let : Fact p.Prime := ⟨hp⟩
    apply support_three hm hfg hv
    rw [h,Int.cast_mul,← cast,(ZMod.natCast_eq_zero_iff N p).mpr hd,mul_zero]

  have equal_mod_five (f : ℤ[X]) {x y : ℤ} (h : (x : ZMod 5) = (y : ZMod 5)) :
      ((f.eval x : ℤ) : ZMod 5) = ((f.eval y : ℤ) : ZMod 5) := by
    have he (t : ℤ) :
        (Polynomial.map (Int.castRingHom (ZMod 5)) f).eval (t : ZMod 5) =
        ((f.eval t : ℤ) : ZMod 5) := eval_map_apply (Int.castRingHom (ZMod 5)) t
    rw [← he, ← he, h]

  have parity_test {m : ℕ} {f g : ℤ[X]} (hm : 10 < m) (hfg : Q m = f*g)
      (hs : (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = 1)
      {v : ℤ} (hv : v = 1 ∨ v = 11)
      {k : ℕ} {z : ℤ} (h : (Phi f).eval (v^2) = 2^k*z)
      (ho : (z : ZMod 2) ≠ 0) : Even k := by
    have h5 := strip_residue hm hfg (v := v) (by tauto) h ho
    have eq : ((1 : ℤ) : ZMod 5) = ((v^2 : ℤ) : ZMod 5) := by
      rcases hv with rfl | rfl <;> decide
    rw [equal_mod_five (Phi f) eq, h, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, mul_pow, h5, mul_one, ← pow_mul, mul_comm k 2, pow_mul] at hs
    rcases Nat.even_or_odd k with hk | hk
    · exact hk
    rw [show (2 : ZMod 5)^2 = -1 by decide, hk.neg_one_pow] at hs
    exact (by decide : (-1 : ZMod 5) ≠ 1) hs |>.elim

  intro m f g hm hfg hf
  have hn : (((Phi f).eval 16 : ℤ) : ZMod 2) ≠ 0 := by
    rw [← red_eval,red_phi,show ((16 : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) by decide,
      red_eval f 0,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa only [Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero] using hf
  have hsq : (((Phi f).eval 1 : ℤ) : ZMod 5)^2=1 := by
    rw [equal_mod_five (Phi f) (show ((1 : ℤ) : ZMod 5) = ((16 : ℤ) : ZMod 5) by decide)]
    exact strip_residue hm hfg (v:= -4) (k:=0) (Or.inr (Or.inl rfl))
      (by rw [show (-4 : ℤ)^2=16 by decide,pow_zero,one_mul]) hn
  exact ⟨hsq,fun {v} hv {k} {z} he ho => parity_test hm hfg hsq hv he ho⟩

end OddTrace

namespace OddTrace

open Polynomial Finset TraceSplit OMA.S_oeis_a010048

open Module IntermediateField

set_option maxHeartbeats 4500000 in
/-- The norm sign fixes one more bit of the degree. -/
theorem constraints_five (Phi : ℤ[X] → ℤ[X]) :
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    (∀ f, (Phi f).comp (-(X^2)) = f * f.comp (-X)) →
    (∀ m : ℕ, (Q m).Monic ∧ (Q m).natDegree=m) →
    ∀ {m : ℕ} {f g : ℤ[X]}, 10 < m → Q m=f*g →
      (((Phi f).eval 1 : ℤ) : ZMod 5)^2=1 →
      (∀ {r b : ℕ}, m=2^r*b → Odd b → 2^(r+1) ∣ f.natDegree) ∧
      (m.Prime → orderOf (5 : ZMod m) ∣ f.natDegree ∨
        orderOf (5 : ZMod m) ∣ (f.natDegree-1)) := by
  intro row Q phi_square Q_monic
  let F (n : ℕ) : ℤ := Nat.fib n
  let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
  let w (k : ℕ) : ℤ := (-1)^k * L (2*k+1)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have norm_sign {c : ZMod 5} (hc : c^2 = -1) (k : ℕ) :
      ((-1)^k * (-c))^2 = -1 := by
    rw [mul_pow, neg_sq, ← pow_mul, mul_comm k 2, pow_mul, neg_sq,
      one_pow,one_pow,one_mul,hc]

  have root_norm {K : Type} [Field K] [Algebra (ZMod 5) K] {z : K}
      {c : ZMod 5} (hc : c^2 = -1) (r : ℕ)
      (hz : minpoly (ZMod 5) z = X^(2^r)-C c) (hi : IsIntegral (ZMod 5) z) :
      (Algebra.norm (ZMod 5) (AdjoinSimple.gen (ZMod 5) z))^2 = -1 := by
    rw [← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      adjoin.powerBasis_dim, adjoin.powerBasis_gen, minpoly_gen, hz, natDegree_X_pow_sub_C]
    have hcoeff : (X^(2^r)-C c).coeff 0 = -c := by
      simp [coeff_X_pow, show ¬ (0=(2:ℕ)^r) by positivity]
    rw [hcoeff]
    exact norm_sign hc _

  have binomial_power {c : ZMod 5} (hc : c^2 = -1) (r : ℕ) :
      Irreducible (X^(2^r) - C c) := by
    induction r with
    | zero => simpa using irreducible_X_sub_C c
    | succ r ih =>
      rw [pow_succ']
      apply X_pow_mul_sub_C_irreducible ih
      intro E _ _ x hx
      apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
      intro y hy
      have hint : IsIntegral (ZMod 5) x := minpoly.ne_zero_iff.mp (by rw [hx];exact ih.ne_zero)
      have h := root_norm hc r hx hint
      rw [← hy, map_pow] at h
      exact (show ∀ t : ZMod 5, (t^2)^2 ≠ -1 by decide) _ h

  have odd_preserves_square {b : ℕ} (hb : Odd b) (t : ZMod 5) :
      (t^2)^b=t^2 := by
    rcases (show ∀ z : ZMod 5, z^2 = 0 ∨ z^2 = 1 ∨ z^2 = -1 by decide) t with h | h | h
    · rw [h,zero_pow (by obtain ⟨k,hk⟩ := hb; omega : b ≠ 0)]
    · rw [h,one_pow]
    rw [h,hb.neg_one_pow]

  have extension_character {K : Type} [Field K] [Algebra (ZMod 5) K]
      [FiniteDimensional (ZMod 5) K] {c : ZMod 5} (hc : c^2 = -1)
      {r b : ℕ} (hb : Odd b) {z : K}
      (h : z ^ (2^r*b) = algebraMap (ZMod 5) K c) :
      ∃ k : ℕ, finrank (ZMod 5) K = 2^r*k ∧ (Algebra.norm (ZMod 5) z)^2=(-1)^k := by
    let y := z^b
    have hy : y^(2^r) = algebraMap (ZMod 5) K c := by
      unfold y
      rw [← pow_mul, mul_comm b, h]
    have hm : minpoly (ZMod 5) y = X^(2^r)-C c := by
      symm
      apply minpoly.eq_of_irreducible_of_monic (binomial_power hc r)
      · rw [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self]
      exact monic_X_pow_sub_C c (by positivity)
    have hi : IsIntegral (ZMod 5) y := minpoly.ne_zero_iff.mp (by
      rw [hm]
      exact (binomial_power hc r).ne_zero)
    refine ⟨finrank (ZMod 5)⟮y⟯ K, ?_, ?_⟩
    · have hx := finrank_mul_finrank (ZMod 5) (ZMod 5)⟮y⟯ K
      rw [adjoin.finrank hi,hm,natDegree_X_pow_sub_C] at hx
      exact hx.symm
    have hnorm := root_norm hc r hm hi
    calc
      _ = ((Algebra.norm (ZMod 5) z)^2)^b := (odd_preserves_square hb _).symm
      _ = (Algebra.norm (ZMod 5) y)^2 := by unfold y; rw [map_pow,← pow_mul,mul_comm, pow_mul]
      _ = _ := by
        rw [Algebra.norm_eq_norm_adjoin, ← pow_mul, mul_comm _ 2, pow_mul, hnorm]

  have norm_shift {K L : Type} [Field K] [CommRing L] [Algebra K L]
      (b : PowerBasis K L) (a : K) :
      Algebra.norm K (algebraMap K L a - b.gen) = (minpoly K b.gen).eval a := by
    classical
    rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
      ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
    rfl

  have monic_character {r b : ℕ} (hb : Odd b) {c : ZMod 5} (hc : c^2 = -1)
      {F : (ZMod 5)[X]} (hm : F.Monic) (hf : Irreducible F)
      (hd : F ∣ (X-C 2)^(2^r*b)-C c*(X-C (-2))^(2^r*b)) :
      ∃ k : ℕ, F.natDegree = 2^r*k ∧ (F.eval 2 * F.eval (-2))^2 = (-1)^k := by
    let : Fact (Irreducible F) := ⟨hf⟩
    let K := AdjoinRoot F
    let pb := AdjoinRoot.powerBasis hf.ne_zero
    let : Module.Finite (ZMod 5) K := pb.finite
    let x := (AdjoinRoot.mk F) (X-C 2)
    let y := (AdjoinRoot.mk F) (X-C (-2))
    have he := AdjoinRoot.mk_eq_zero.mpr hd
    rw [map_sub,map_pow,map_mul,map_pow,AdjoinRoot.mk_C,sub_eq_zero] at he
    have hy : y ≠ 0 := by
      intro hz
      change x^(2^r*b) = _ * y^(2^r*b) at he
      have hm' : 2^r*b ≠ 0 := by
        obtain ⟨k, hk⟩ := hb
        rw [hk]
        positivity
      rw [hz, zero_pow hm',mul_zero] at he
      have hx : x=0 := eq_zero_of_pow_eq_zero he
      have hcop : IsCoprime (X-C 2 : (ZMod 5)[X]) (X-C (-2)) :=
        isCoprime_X_sub_C_of_isUnit_sub (by decide : (2 : ZMod 5)-(-2) ≠ 0).isUnit
      have h := hcop.map (AdjoinRoot.mk F)
      change IsCoprime x y at h
      rw [hx,hz] at h
      exact not_isCoprime_zero_zero h
    have heq : (x/y)^(2^r*b) = algebraMap (ZMod 5) K c := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hy),AdjoinRoot.algebraMap_eq]
      exact he
    obtain ⟨k,hk,hNk⟩ := extension_character hc hb heq
    refine ⟨k,?_,?_⟩
    · have hdim : finrank (ZMod 5) K = F.natDegree :=
        pb.finrank.trans (AdjoinRoot.powerBasis_dim hf.ne_zero)
      exact hdim.symm.trans hk
    have hx : Algebra.norm (ZMod 5) (x*y) = F.eval 2 * F.eval (-2) := by
      have h1 := norm_shift pb 2
      have h2 := norm_shift pb (-2)
      have hmin : minpoly (ZMod 5) pb.gen = F :=
        AdjoinRoot.minpoly_powerBasis_gen_of_monic hm
      rw [hmin] at h1 h2
      have he : x*y = (algebraMap (ZMod 5) K 2 - pb.gen) *
          (algebraMap (ZMod 5) K (-2) - pb.gen) := by
        unfold x y pb K
        rw [AdjoinRoot.powerBasis_gen,AdjoinRoot.algebraMap_eq,map_sub, map_sub,
          AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
        ring
      rw [he,map_mul,h1,h2]
    have hy' : Algebra.norm (ZMod 5) y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
    have hsq := (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _ hy'
    rw [← hx,show x*y=x/y*y^2 by field_simp,map_mul,map_pow,mul_pow,hsq,mul_one]
    exact hNk

  have irreducible_character {r b : ℕ} (hb : Odd b)
      {c : ZMod 5} (hc : c^2 = -1)
      {F : (ZMod 5)[X]} (hf : Irreducible F)
      (hd : F ∣ (X-C 2)^(2^r*b)-C c*(X-C (-2))^(2^r*b)) :
      ∃ k : ℕ, F.natDegree = 2^r*k ∧ (F.eval 2 * F.eval (-2))^2 = (-1)^k := by
    let z := F.leadingCoeff⁻¹
    have hz : z ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
    have hu : IsUnit (C z) := hz.isUnit.map C
    have ha := associated_mul_unit_right F (C z) hu
    have hm : (F*C z).Monic := monic_mul_leadingCoeff_inv hf.ne_zero
    obtain ⟨k,hk,hk'⟩ :=
      monic_character hb hc hm (ha.irreducible hf) (dvd_trans ha.dvd' hd)
    refine ⟨k,?_,?_⟩
    · simpa only [natDegree_mul hf.ne_zero hu.ne_zero,natDegree_C,Nat.add_zero] using hk
    rw [eval_mul,eval_mul,eval_C,eval_C] at hk'
    have hzz := (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) z hz
    rw [← hk',show F.eval 2 * z * (F.eval (-2)*z) = (F.eval 2 * F.eval (-2)) * z^2 by ring,
      mul_pow _ (z^2), hzz, mul_one]

  have divisor_character {r b : ℕ} (hb : Odd b) {c : ZMod 5} (hc : c^2 = -1)
      {F : (ZMod 5)[X]} (hf : F ≠ 0)
      (hd : F ∣ (X-C 2)^(2^r*b)-C c*(X-C (-2))^(2^r*b)) :
      ∃ k : ℕ, F.natDegree = 2^r*k ∧ (F.eval 2 * F.eval (-2))^2 = (-1)^k := by
    induction F using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hf rfl).elim
    | unit u hu =>
      have hdeg := natDegree_eq_zero_of_isUnit hu
      refine ⟨0, by simp [hdeg], ?_⟩
      have h := eq_C_of_natDegree_eq_zero hdeg
      have h₀ : u.coeff 0 ≠ 0 := by intro h'; rw [h',C_0] at h; exact hf h
      rw [h, eval_C,eval_C,←sq,pow_zero]
      exact (show ∀ t : ZMod 5, t ≠ 0 → (t^2)^2=1 by decide) _ h₀
    | mul a i ha hi ih =>
      obtain ⟨k,hd₁,hk⟩ := irreducible_character hb hc hi (dvd_trans (dvd_mul_right _ _) hd)
      obtain ⟨j,hd₂,hj⟩ := ih ha (dvd_trans (dvd_mul_left _ _) hd)
      refine ⟨k+j,?_,?_⟩
      · rw [natDegree_mul hi.ne_zero ha, hd₁, hd₂, Nat.mul_add]
      rw [eval_mul,eval_mul,mul_mul_mul_comm,mul_pow,hk,hj,pow_add]
  have ratio_order {K : Type} [Field K] {m : ℕ} [Fact m.Prime]
      (hm : (m : K) ≠ 0) (x y : K) (hxy : ¬ (x=0 ∧ y=0))
      (hg : (∑ j ∈ range m, x^j * y^(m-1-j))=0) :
      orderOf (x/y) = m ∧ x/y ≠ 0 := by
    have hpos := (Fact.out : m.Prime).pos
    have h := geom_sum₂_mul x y m
    rw [hg,zero_mul] at h
    have he := sub_eq_zero.mp h.symm
    have hy : y ≠ 0 := by
      intro hzero
      rw [hzero,zero_pow hpos.ne'] at he
      exact hxy ⟨eq_zero_of_pow_eq_zero he,hzero⟩
    have hpow : (x/y)^m = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ hy)]
    have hne : x/y ≠ 1 := by
      intro hh
      have hx := (div_eq_one_iff_eq hy).mp hh
      rw [hx, geom_sum₂_self] at hg
      exact mul_ne_zero hm (pow_ne_zero _ hy) hg
    refine ⟨orderOf_eq_prime hpow hne, ?_⟩
    intro hz
    rw [hz, zero_pow hpos.ne'] at hpow
    exact zero_ne_one hpow

  have order_dvd {K : Type} [Field K] [Fintype K] {m d : ℕ} [Fact m.Prime]
      (hm : (m : K) ≠ 0) (x y : K) (hxy : ¬ (x=0 ∧ y=0))
      (hg : (∑ j ∈ range m, x^j * y^(m-1-j))=0) (hcard : Fintype.card K=5^d) :
      orderOf (5 : ZMod m) ∣ d := by
    obtain ⟨ho,hn⟩ := ratio_order hm x y hxy hg
    have hd := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one (x/y) hn)
    rw [ho,hcard] at hd
    have hmod : 1 ≡ 5^d [MOD m] := (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 5^d)).mpr hd
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
    apply orderOf_dvd_of_pow_eq_one
    simpa using hcast

  have irr_order {m : ℕ} [Fact m.Prime] (hm : 10 < m)
      {F A B : (ZMod 5)[X]} (hf : Irreducible F) (hc : IsCoprime A B)
      (hd : F ∣ ∑ i ∈ range m, A^i*B^(m-1-i)) :
      orderOf (5 : ZMod m) ∣ F.natDegree := by
    let : Fact (Irreducible F) := ⟨hf⟩
    let pb := AdjoinRoot.powerBasis hf.ne_zero
    let : Fintype (AdjoinRoot F) := Module.fintypeOfFintype pb.basis
    let f := AdjoinRoot.mk F
    have hcard : Fintype.card (AdjoinRoot F) = 5^F.natDegree := by
      rw [Module.card_eq_pow_finrank (K := ZMod 5), pb.finrank]
      simp [pb,AdjoinRoot.powerBasis_dim]
    have hm' : (m : AdjoinRoot F) ≠ 0 := by
      have hne := ZMod.prime_ne_zero 5 m (by omega)
      have h := (AdjoinRoot.of F).injective.ne hne
      simpa using h
    have hxy : ¬ (f A=0 ∧ f B=0) := by
      rintro ⟨ha,hb⟩
      have h := hc.map f
      rw [ha,hb] at h
      exact not_isCoprime_zero_zero h
    have he : f (∑ i ∈ range m, A^i*B^(m-1-i)) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
    simp only [map_sum,map_mul,map_pow] at he
    exact order_dvd hm' (f A) (f B) hxy he hcard

  have geom_order {m : ℕ} [Fact m.Prime] (hm : 10 < m)
      {F A B : (ZMod 5)[X]} (hc : IsCoprime A B)
      (hd : F ∣ ∑ i ∈ range m, A^i*B^(m-1-i)) :
      orderOf (5 : ZMod m) ∣ F.natDegree := by
    induction F using WfDvdMonoid.induction_on_irreducible with
    | zero => rw [natDegree_zero]; exact dvd_zero _
    | unit u hu => rw [natDegree_eq_zero_of_isUnit hu]; exact dvd_zero _
    | mul a i ha hi ih =>
      rw [natDegree_mul hi.ne_zero ha]
      exact dvd_add (irr_order hm hi hc (dvd_trans (dvd_mul_right _ _) hd))
        (ih (dvd_trans (dvd_mul_left _ _) hd))

  have base_root {m : ℕ} (hm : 10 < m) (hp : m.Prime) :
      ∃ r : ZMod 5, r ≠ 0 ∧ r^m=3*(-1)^m := by
    have ho := hp.odd_of_ne_two (by omega)
    rw [ho.neg_one_pow]
    have hfour (r : ZMod 5) (hr : r^4=1) : r^m=r^(m%4) := by
      conv_lhs => rw [← Nat.mod_add_div m 4]
      rw [pow_add,pow_mul,hr,one_pow,mul_one]
    rw [Nat.odd_iff] at ho
    rcases (show m%4=1 ∨ m%4=3 by omega) with h | h
    · refine ⟨2,by decide,?_⟩
      rw [hfour 2 (by decide),h]
      decide
    refine ⟨3,by decide,?_⟩
    rw [hfour 3 (by decide),h]
    decide

  have Q_step (m : ℕ) (a : ℤ) :
      (Q (m+1)).eval a = L (2*m+1) * (Q m).eval a +
        (-1)^m * a * (Q m).eval (-a) := row_identities.1 m a

  have Q_poly_step (m : ℕ) :
      Q (m+1) = C (L (2*m+1)) * Q m + C ((-1 : ℤ)^m) * X * (Q m).comp (-X) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_comp, eval_neg, Q_step]

  have step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n :=
    row_identities.2.2.2.2.2 n
  have w0 : w 0 = 1 := by unfold w L F; decide
  have w1 : w 1 = -4 := by unfold w L F; decide
  have w_mod_five (n : ℕ) : (w n : ZMod 5) = 1 := by
    induction n using Nat.twoStepInduction with
    | zero => rw [w0]; decide
    | one => rw [w1]; decide
    | more n ih ih' =>
      rw [step_w, Int.cast_sub, Int.cast_mul, ih', ih]
      decide

  let red5 : ℤ[X] →+* (ZMod 5)[X] :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod 5))

  have red5_C (t : ℤ) : red5 (C t) = C (t : ZMod 5) := by
    change (C t).map (Int.castRingHom (ZMod 5)) = _
    rw [map_C]
    rfl

  have red5_X : red5 X = X := Polynomial.map_X _

  have red5_comp (f g : ℤ[X]) :
      red5 (f.comp g) = (red5 f).comp (red5 g) := Polynomial.map_comp _ _ _

  have red5_eval (f : ℤ[X]) (x : ℤ) :
      (red5 f).eval (x : ZMod 5) = ((f.eval x : ℤ) : ZMod 5) :=
    eval_map_apply (Int.castRingHom (ZMod 5)) x

  have lucas_five (j : ℕ) : (L (2*j+1) : ZMod 5) = (-1)^j := by
    have h := w_mod_five j
    unfold w at h
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
    have hsq : (-1 : ZMod 5)^j * (-1)^j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have h' := congrArg (fun x : ZMod 5 => (-1)^j * x) h
    simpa only [← mul_assoc, hsq,one_mul,mul_one] using h'

  have step_five (m : ℕ) :
      red5 (Q (m+1)) = C ((-1 : ZMod 5)^m) *
        (red5 (Q m) + X * (red5 (Q m)).comp (-X)) := by
    rw [Q_poly_step, map_add, map_mul, map_mul, map_mul, red5_comp,
      red5_X, map_neg, red5_X, red5_C, red5_C, Int.cast_pow, Int.cast_neg,
      Int.cast_one, lucas_five]
    ring

  let eps (m : ℕ) : ZMod 5 := ∏ j ∈ range m, (-1)^j

  have project_five (m : ℕ) {r : ZMod 5} (hr : r ^ 2 = -1) :
      red5 (Q m) + C r * (red5 (Q m)).comp (-X) =
        C (eps m * (1+r)) * (1 - C r * X)^m := by
    induction m with
    | zero => simp [Q, row, FibRows.zero, eps]
    | succ m ih =>
      have hr' : C r ^ 2 = (-1 : (ZMod 5)[X]) := by rw [← map_pow,hr,map_neg,map_one]
      have hε : eps (m+1) = eps m * (-1)^m := by simp [eps,prod_range_succ]
      rw [step_five, mul_comp, C_comp, add_comp, mul_comp, X_comp,
        comp_assoc, neg_comp, X_comp, neg_neg, comp_X, hε, pow_succ]
      calc
        _ = C ((-1 : ZMod 5)^m) * (1-C r*X) *
            (red5 (Q m) + C r * (red5 (Q m)).comp (-X)) := by
          linear_combination (C ((-1 : ZMod 5)^m) * X * (red5 (Q m)).comp (-X)) * hr'
        _ = _ := by rw [ih]; simp only [map_mul]; ring

  have shape_five (m : ℕ) :
      red5 (Q m) ∣ (X - C 2)^m - C (3 * (-1)^m) * (X - C (-2))^m := by
    have h₁ := project_five m (by decide : (2 : ZMod 5)^2 = -1)
    have h₂ := project_five m (by decide : (-2 : ZMod 5)^2 = -1)
    have l₁ : (1 : (ZMod 5)[X]) - C 2 * X = C (-2) * (X - C (-2)) := by
      rw [mul_sub, ← map_mul, show (-2 : ZMod 5)*(-2) = -1 by decide, map_neg, map_neg, map_one]
      ring
    have l₂ : (1 : (ZMod 5)[X]) - C (-2) * X = C 2 * (X - C 2) := by
      rw [mul_sub, ← map_mul, show (2 : ZMod 5)*2 = -1 by decide, map_neg, map_neg, map_one]
      ring
    rw [l₁, show (1 : ZMod 5)+2=3 by decide, mul_pow,
      show (-2 : ZMod 5) = -1 * 2 by ring, map_mul C (-1), mul_pow] at h₁
    rw [l₂, show (1 : ZMod 5)+(-2) = -1 by decide, map_neg C 2, mul_pow] at h₂
    let b := -(eps m * (2 : ZMod 5)^m)
    have hb : b ≠ 0 := by
      unfold b eps
      exact neg_ne_zero.mpr (mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ =>
        pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
    have he : C b * ((X-C 2)^m - C (3*(-1)^m)*(X-C (-2))^m) = 2 * red5 (Q m) := by
      have h := congrArg₂ (· + ·) h₁ h₂
      unfold b
      simp only [map_mul,map_neg,map_pow,map_one] at h ⊢
      linear_combination -h
    have hu : IsUnit (C b) := hb.isUnit.map C
    rw [← hu.dvd_mul_left, he]
    exact dvd_mul_left _ _

  have factor_degree_five {m : ℕ} {f g : ℤ[X]} (hfg : Q m = f*g) :
      (red5 f).natDegree = f.natDegree ∧ f.natDegree ≤ m ∧ red5 f ≠ 0 := by
    have hm := (Q_monic m).1
    have hn : f*g ≠ 0 := hfg ▸ hm.ne_zero
    have hn' : red5 f * red5 g ≠ 0 := by
      rw [← map_mul, ← hfg]
      exact (hm.map (Int.castRingHom (ZMod 5))).ne_zero
    have he : (red5 (Q m)).natDegree = (Q m).natDegree :=
      hm.natDegree_map (Int.castRingHom (ZMod 5))
    have hs := (Q_monic m).2
    rw [hfg,map_mul,natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
      natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
    rw [hfg,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hs
    have hf : (red5 f).natDegree ≤ f.natDegree := natDegree_map_le
    have hg : (red5 g).natDegree ≤ g.natDegree := natDegree_map_le
    exact ⟨by omega,by omega,left_ne_zero_of_mul hn'⟩

  have eval_norm_five (f : ℤ[X]) :
      (((Phi f).eval 1 : ℤ) : ZMod 5) = (red5 f).eval 2 * (red5 f).eval (-2) := by
    have h := congrArg red5 (phi_square f)
    rw [red5_comp,map_neg,map_pow,red5_X,map_mul,red5_comp,map_neg,red5_X] at h
    have he := congrArg (Polynomial.eval 2) h
    rw [eval_comp,eval_neg,eval_pow,eval_X,eval_mul,eval_comp,eval_neg,eval_X,
      show -(2 : ZMod 5)^2=((1 : ℤ) : ZMod 5) by decide,red5_eval] at he
    exact he

  have degree_character {r b m : ℕ} (hm : m = 2^r*b) (hb : Odd b)
      {f g : ℤ[X]} (hfg : Q m=f*g) :
      ∃ k : ℕ, f.natDegree = 2^r*k ∧
        (((Phi f).eval 1 : ℤ) : ZMod 5)^2 = (-1)^k := by
    obtain ⟨hd,_,hn⟩ := factor_degree_five hfg
    have hdiv : red5 f ∣ red5 (Q m) := by rw [hfg,map_mul]; exact dvd_mul_right _ _
    have h := dvd_trans hdiv (shape_five m)
    have hc : (3*(-1 : ZMod 5)^m)^2 = -1 := by
      rw [mul_pow,← pow_mul,mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow]
      decide
    rw [hm] at h hc
    rw [← hd,eval_norm_five]
    exact divisor_character hb hc hn h
  have degree_restriction {m : ℕ} (hm : 10 < m) (hp : m.Prime)
      {f g : ℤ[X]} (hfg : Q m=f*g) :
      orderOf (5 : ZMod m) ∣ f.natDegree ∨ orderOf (5 : ZMod m) ∣ (f.natDegree-1) := by
    let : Fact m.Prime := ⟨hp⟩
    obtain ⟨r,hr,he⟩ := base_root hm hp
    let A := (X-C 2 : (ZMod 5)[X])
    let B := C r * (X-C (-2) : (ZMod 5)[X])
    have hc : IsCoprime A B := by
      unfold A B
      rw [isCoprime_mul_unit_left_right (hr.isUnit.map C)]
      apply isCoprime_X_sub_C_of_isUnit_sub
      exact (by decide : (2 : ZMod 5)-(-2) ≠ 0).isUnit
    have hne : A-B ≠ 0 := by
      intro hz
      have h := congrArg (Polynomial.eval (-2)) (sub_eq_zero.mp hz)
      simp [A,B] at h
      revert h
      decide
    have hlin : (A-B).natDegree ≤ 1 := by
      apply le_trans (natDegree_sub_le _ _)
      unfold A B
      apply max_le
      · simp
      exact natDegree_mul_le.trans (by simp)
    have hsub : red5 f ∣ A^m-B^m := by
      unfold A B
      rw [mul_pow, ← map_pow, he]
      apply dvd_trans _ (shape_five m)
      rw [hfg,map_mul]
      exact dvd_mul_right _ _
    rw [← geom_sum₂_mul] at hsub
    obtain ⟨u,v,hu,hv,hprod⟩ := exists_dvd_and_dvd_of_dvd_mul hsub
    obtain ⟨hd,_,hne'⟩ := factor_degree_five hfg
    rw [hprod] at hne' hd
    rw [natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at hd
    have hv' := (natDegree_le_of_dvd hv hne).trans hlin
    have hu' := geom_order hm hc hu
    rcases (show v.natDegree = 0 ∨ v.natDegree = 1 by omega) with hv₀ | hv₁
    · exact Or.inl (by rw [← hd,hv₀,Nat.add_zero]; exact hu')
    exact Or.inr (by rw [← hd,hv₁,Nat.add_sub_cancel]; exact hu')

  intro m f g hm hfg hsq
  refine ⟨?_,fun hp => degree_restriction hm hp hfg⟩
  intro r b hr hb
  obtain ⟨k,hk,h⟩ := degree_character hr hb hfg
  rw [hsq] at h
  rcases Nat.even_or_odd k with ho | ho
  · obtain ⟨z,hz⟩ := ho
    exact ⟨z,by rw [hk,hz,pow_succ];ring⟩
  rw [ho.neg_one_pow] at h
  exact (by decide : (1 : ZMod 5) ≠ -1) h |>.elim

end OddTrace

namespace OddTrace

open Polynomial Finset TraceSplit OMA.S_oeis_a010048

private lemma decompose {x k y : ℤ} (h : x % (2*k) = k*y) :
    x = k*(2*(x/(2*k))+y) := by
  have he := Int.emod_add_mul_ediv x (2*k)
  rw [h] at he
  linarith

set_option maxHeartbeats 4000000 in
/-- The balanced and unbalanced models at the odd roots. -/
theorem odd_models (Q : ℕ → ℤ[X]) (Phi : ℤ[X] → ℤ[X]) (w : ℕ → ℤ)
    (w0 : w 0 = 1) (w1 : w 1 = -4)
    (step_w : ∀ n : ℕ, w (n+2) = -3 * w (n+1) - w n) :
    let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
      ∏ j ∈ range m, (C (w j) + z)
    let red : ℤ[X] →+* (ZMod 2)[X] :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    let evenCount (m : ℕ) : ℕ := (m + 1) / 3
    let oddCount (m : ℕ) : ℕ := m - evenCount m
    let lin (b d : ℤ) : ℤ[X] := C b + C d * X
    (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) →
    (∀ E : ℕ, 0 < E → ∃ H A B : ℤ[X], (Phi (Q (3*E))).comp (lin 1 (2^3)) =
      C ((2 : ℤ)^(6*E-1)) * H ∧ H.comp (X+2*X^2)=A^2+B^2 ∧
      red A=X^E ∧ red B=(1+X)^E ∧ (red H).eval 0 ≠ 0) ∧
    (∀ {m : ℕ}, 10 < m → ¬3 ∣ m →
      ∃ (k : ℕ) (t : ℤ) (J : ℤ[X]), (t=1 ∨ t=11) ∧ oddCount m = 2*k+1 ∧
        (Phi (Q m)).comp (lin (t^2) (2^3)) = C ((2 : ℤ)^(6*k+1)) * J ∧
        red J = X^(2*k) ∧ ∃ z : ℤ, J.eval 0=4*z ∧ (z : ZMod 2) ≠ 0) := by
  intro M red evenCount oddCount lin norm_products
  have w2 : w 2 = 11 := by have h := step_w 0; norm_num at h; omega
  have red_C (z : ℤ) : red (C z) = C (z : ZMod 2) := by
    change (C z).map (Int.castRingHom (ZMod 2)) = _
    rw [map_C]
    rfl

  have red_X : red X = X := Polynomial.map_X _

  have red_comp (f g : ℤ[X]) : red (f.comp g) = (red f).comp (red g) := Polynomial.map_comp _ _ _

  have red_coeff (f : ℤ[X]) (k : ℕ) : (red f).coeff k = (f.coeff k : ZMod 2) := by
    change (f.map (Int.castRingHom (ZMod 2))).coeff k = _
    rw [coeff_map]
    rfl

  have red_eval (f : ℤ[X]) (x : ℤ) : (red f).eval (x : ZMod 2) = ((f.eval x : ℤ) : ZMod 2) :=
    eval_map_apply (Int.castRingHom (ZMod 2)) x

  let Scale (f : ℤ[X]) (k : ℕ) (g : (ZMod 2)[X]) : Prop :=
    ∃ u : ℤ[X], f = C ((2 : ℤ)^k) * u ∧ red u = g

  have scale_mul {f g : ℤ[X]} {a b : (ZMod 2)[X]} {k l : ℕ} (hf : Scale f k a) (hg : Scale g l b) :
      Scale (f * g) (k+l) (a*b) := by
    obtain ⟨u,hu,hru⟩ := hf
    obtain ⟨v,hv,hrv⟩ := hg
    refine ⟨u*v, ?_, by rw [map_mul, hru, hrv]⟩
    rw [hu, hv, pow_add, map_mul]
    ring

  have scale_linear (a b d : ℤ) (k : ℕ) (u v : ℤ)
      (ha : (a+b) % (2 * 2^k) = 2^k*u) (hd : d % (2 * 2^k) = 2^k*v) :
      Scale (C a + lin b d) k (C (u : ZMod 2) + C (v : ZMod 2) * X) := by
    let x := 2*((a+b)/(2*2^k)) + u
    let y := 2*(d/(2*2^k)) + v
    refine ⟨C x + C y*X, ?_, ?_⟩
    · unfold lin
      rw [← add_assoc, ← map_add, show a+b = 2^k*x by exact decompose ha,
        show d = 2^k*y by exact decompose hd, map_mul, map_mul]
      ring
    have hx : (x : ZMod 2) = u := by
      unfold x
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide]
      ring
    have hy : (y : ZMod 2) = v := by
      unfold y
      rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide]
      ring
    rw [map_add, map_mul, red_C, red_C, red_X, hx, hy]

  have linear_one (a b d : ℤ) (k : ℕ)
      (ha : (a+b) % (2 * 2^k) = 2^k) (hd : d % (2 * 2^k) = 0) :
      Scale (C a + lin b d) k 1 := by
    simpa using scale_linear a b d k 1 0 (by rw [ha,mul_one]) (by rw [hd,mul_zero])

  have linear_X (a b d : ℤ) (k : ℕ)
      (ha : (a+b) % (2 * 2^k) = 0) (hd : d % (2 * 2^k) = 2^k) :
      Scale (C a + lin b d) k X := by
    simpa using scale_linear a b d k 0 1 (by rw [ha,mul_zero]) (by rw [hd,mul_one])

  have linear_add (a b d : ℤ) (k : ℕ)
      (ha : (a+b) % (2 * 2^k) = 2^k) (hd : d % (2 * 2^k) = 2^k) :
      Scale (C a + lin b d) k (1+X) := by
    simpa using scale_linear a b d k 1 1 (by rw [ha,mul_one]) (by rw [hd,mul_one])

  have w_groups (e : ℕ) :
      (w (3*e+1)) % 16 = 12 ∧
      ((w (3*e)) % 8 = 1 ∧ (w (3*e+2)) % 8 = 3 ∨
       (w (3*e)) % 8 = 3 ∧ (w (3*e+2)) % 8 = 1) := by
    induction e with
    | zero =>
      have w2 := step_w 0
      norm_num at w2 ⊢
      omega
    | succ e ih =>
      have a := step_w (3*e+1)
      have b := step_w (3*e+2)
      have c := step_w (3*e+3)
      change w (3*e+3) = -3 * w (3*e+2) - w (3*e+1) at a
      change w (3*e+4) = -3 * w (3*e+3) - w (3*e+2) at b
      change w (3*e+5) = -3 * w (3*e+4) - w (3*e+3) at c
      rw [show 3 * (e+1) = 3*e+3 by omega]
      change w (3*e+4) % 16 = 12 ∧
        (w (3*e+3) % 8 = 1 ∧ w (3*e+5) % 8 = 3 ∨
         w (3*e+3) % 8 = 3 ∧ w (3*e+5) % 8 = 1)
      rcases ih with ⟨h₁,h₂|h₂⟩ <;> omega

  let Blocks (z : ℤ[X]) (k : ℕ) (R : (ZMod 2)[X]) : Prop :=
    ∀ a b c : ℤ, a%8=1 → b%16=12 → c%8=3 →
      Scale ((C a + z)*(C b + z)*(C c + z)) k R

  have block_scale {z : ℤ[X]} {k : ℕ} {R : (ZMod 2)[X]}
      (h : Blocks z k R) (e : ℕ) : Scale (M (3*e) z) (k*e) (R^e) := by
    induction e with
    | zero => exact ⟨1, by simp [M], by simp⟩
    | succ e ih =>
      obtain ⟨hb, hcases⟩ := w_groups e
      have half : Scale ((C (w (3*e)) + z) * (C (w (3*e+1)) + z) *
          (C (w (3*e+2)) + z)) k R := by
        rcases hcases with ⟨ha,hc⟩ | ⟨hc,ha⟩
        · exact h _ _ _ ha hb hc
        rw [show (C (w (3*e)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e+2)) + z) =
          (C (w (3*e+2)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e)) + z) by ring]
        exact h _ _ _ ha hb hc
      rw [Nat.mul_succ k, pow_succ, show M (3*(e+1)) z = M (3*e) z *
          ((C (w (3*e)) + z) * (C (w (3*e+1)) + z) * (C (w (3*e+2)) + z)) by
        rw [show 3*(e+1) = 3*e+1+1+1 by omega]
        simp only [M, prod_range_succ]
        ring]
      exact scale_mul ih half

  have block_one_plus : Blocks (lin 1 4) 3 (1+X) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_one a 1 4 1 (by norm_num; omega) (by decide))
      (linear_one b 1 4 0 (by norm_num; omega) (by decide)))
      (linear_add c 1 4 2 (by norm_num; omega) (by decide))
    simpa using h

  have block_one_minus : Blocks (lin (-1) (-4)) 3 (X) := by
    intro a b c ha hb hc
    have h := scale_mul (scale_mul (linear_X a (-1) (-4) 2 (by norm_num; omega) (by decide))
      (linear_one b (-1) (-4) 0 (by norm_num; omega) (by decide)))
      (linear_one c (-1) (-4) 1 (by norm_num; omega) (by decide))
    simpa using h

  have red_zero_dvd {u : ℤ[X]} (hu : red u = 0) : C (2 : ℤ) ∣ u := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hi : ((u.coeff i : ℤ) : ZMod 2) = 0 := by rw [← red_coeff, hu, coeff_zero]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi

  have extra (a : ℕ) : w (3*a) % 2 = 1 ∧ w (3*a+1) % 16 = 12 := by
    obtain ⟨h, h'⟩ := w_groups a
    omega

  have M_succ (m : ℕ) (z : ℤ[X]) :
      M (m+1) z = M m z * (C (w m) + z) := by
    simp [M,prod_range_succ]

  have red_two : red (2 : ℤ[X]) = 0 := by
    rw [map_ofNat]
    exact CharTwo.two_eq_zero

  have pullback_scaling {B F H : ℤ[X]} {k : ℕ} (hb : (red B).natDegree ≠ 0)
      (h : F.comp B = C ((2 : ℤ)^k) * H) :
      ∃ U : ℤ[X], F = C ((2 : ℤ)^k) * U ∧ U.comp B = H := by
    induction k generalizing F with
    | zero => exact ⟨F,by simp,by simpa using h⟩
    | succ k ih =>
      have hz : red F = 0 := by
        apply comp_injective hb
        rw [← red_comp,h,pow_succ',map_mul C,map_ofNat,map_mul,map_mul,red_two,zero_mul,zero_mul,
          zero_comp]
      obtain ⟨u,hu⟩ := red_zero_dvd hz
      rw [hu,mul_comp,C_comp,pow_succ',map_mul,map_ofNat,mul_assoc] at h
      obtain ⟨v,hv,hv'⟩ := ih (mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0) h)
      exact ⟨v,by rw [hu,hv,pow_succ',map_mul,mul_assoc],hv'⟩

  have block_eleven_plus : Blocks (lin 11 4) 3 (1+X) := by
    intro a b c ha hb hc
    have hh := scale_mul (scale_mul (linear_add a 11 4 2 (by norm_num; omega) (by decide))
      (linear_one b 11 4 0 (by norm_num; omega) (by decide)))
      (linear_one c 11 4 1 (by norm_num; omega) (by decide))
    simpa using hh

  have block_eleven_minus : Blocks (lin (-11) (-4)) 3 X := by
    intro a b c ha hb hc
    have hh := scale_mul (scale_mul (linear_one a (-11) (-4) 1 (by norm_num; omega) (by decide))
      (linear_one b (-11) (-4) 0 (by norm_num; omega) (by decide)))
      (linear_X c (-11) (-4) 2 (by norm_num; omega) (by decide))
    simpa using hh

  have begin_odd (k : ℕ) :
      ∃ t : ℤ, (t=1 ∨ t=11) ∧
        Scale (M (3*k+1) (lin t 4)) (3*k+2) ((1+X)^(k+1)) ∧
        Scale (M (3*k+1) (lin (-t) (-4))) (3*k+1) (X^k) := by
    obtain ⟨_,h⟩ := w_groups k
    rcases h with ⟨h,_⟩ | ⟨h,_⟩
    · refine ⟨11,Or.inr rfl,?_,?_⟩
      · rw [M_succ,pow_succ]
        exact scale_mul (block_scale block_eleven_plus k)
          (linear_add _ 11 4 2 (by norm_num; omega) (by decide))
      rw [M_succ]
      simpa using scale_mul (block_scale block_eleven_minus k)
        (linear_one (w (3*k)) (-11) (-4) 1 (by norm_num; omega) (by decide))
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · rw [M_succ,pow_succ]
      exact scale_mul (block_scale block_one_plus k)
        (linear_add _ 1 4 2 (by norm_num; omega) (by decide))
    rw [M_succ]
    simpa using scale_mul (block_scale block_one_minus k)
      (linear_one (w (3*k)) (-1) (-4) 1 (by norm_num; omega) (by decide))

  have odd_products {m : ℕ} (h3 : ¬3 ∣ m) :
      ∃ (k : ℕ) (t : ℤ), (t=1 ∨ t=11) ∧ oddCount m = 2*k+1 ∧
        Scale (M m (lin t 4)) (3*k+2) ((1+X)^(k+1)) ∧
        Scale (M m (-(lin t 4))) (3*k+1) (X^k) := by
    obtain ⟨k,hr⟩ := residual_cases m
    obtain ⟨t,ht,ha,hb⟩ := begin_odd k
    refine ⟨k,t,ht,?_,?_⟩
    · unfold oddCount evenCount
      omega
    rw [show -(lin t 4)=lin (-t) (-4) by simp [lin,add_comm]]
    rcases hr with rfl | rfl | rfl
    · exact (h3 (dvd_mul_right _ _)).elim
    · exact ⟨ha,hb⟩
    obtain ⟨_,hw⟩ := extra k
    have ht' : t%2=1 := by omega
    rw [M_succ (3*k+1),M_succ (3*k+1)]
    constructor
    · simpa using scale_mul ha (linear_one (w (3*k+1)) t 4 0 (by norm_num; omega) (by decide))
    simpa using scale_mul hb (linear_one (w (3*k+1)) (-t) (-4) 0 (by norm_num; omega) (by decide))

  have odd_model {m : ℕ} (hm : 10 < m) (h3 : ¬3 ∣ m) :
      ∃ (k : ℕ) (t : ℤ) (J : ℤ[X]), (t=1 ∨ t=11) ∧ oddCount m = 2*k+1 ∧
        (Phi (Q m)).comp (lin (t^2) (2^3)) = C ((2 : ℤ)^(6*k+1)) * J ∧
        red J = X^(2*k) ∧ ∃ z : ℤ, J.eval 0=4*z ∧ (z : ZMod 2) ≠ 0 := by
    obtain ⟨k,t,ht,hk,hp,hn⟩ := odd_products h3
    obtain ⟨B,hb,hb'⟩ := hp
    obtain ⟨A,ha,ha'⟩ := hn
    let S : ℤ[X] := C t*X+2*X^2
    have hsmod : red S=X := by
      have ht2 : (t : ZMod 2)=1 := by rcases ht with rfl | rfl <;> decide
      unfold S
      rw [map_add,map_mul,red_C,red_X,ht2,C_1,one_mul,map_mul,red_two,zero_mul,add_zero]
    have hS : (lin (t^2) (2^3)).comp S = (lin t 4)^2 := by
      simp only [lin, add_comp, mul_comp, X_comp, S, map_pow]
      norm_num
      ring
    have hc : (C ((2 : ℤ)^(3*k+1)))^2 = 2*C ((2 : ℤ)^(6*k+1)) := by
      rw [← map_pow, ← pow_mul, show (3*k+1)*2 = (6*k+1)+1 by omega,
        pow_succ', map_mul, map_ofNat]
    have hh : ((Phi (Q m)).comp (lin (t^2) (2^3))).comp S =
        C ((2 : ℤ)^(6*k+1)) * (A^2+4*B^2) := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
      rw [comp_assoc,hS,norm_products,hb,ha,pow_succ' (2 : ℤ) (3*k+1),
        map_mul C, map_ofNat, mul_pow, mul_pow, mul_pow _ A 2, hc]
      ring
    obtain ⟨J,hJ,hJs⟩ := pullback_scaling (by rw [hsmod];simp) hh
    have hred := congrArg red hJs
    rw [red_comp,hsmod,comp_X,map_add,map_pow,map_mul,ha',show (4 : ℤ[X]) = 2*2 by norm_num,
      map_mul,red_two,zero_mul,zero_mul,add_zero,← pow_mul,mul_comm k 2] at hred
    have h0 : (M m (-lin t 4)).eval 0 = 0 := by
      unfold M
      rw [eval_prod]
      rcases ht with rfl | rfl
      · apply prod_eq_zero (mem_range.mpr (by omega : 0 < m))
        simp [lin,w0]
      apply prod_eq_zero (mem_range.mpr (by omega : 2 < m))
      simp [lin,w2]
    rw [ha,eval_mul,eval_C] at h0
    have hA := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))
    refine ⟨k,t,J,ht,hk,hJ,hred,B.eval 0 ^ 2,?_,?_⟩
    · have he := congrArg (Polynomial.eval 0) hJs
      simpa [S,hA] using he
    rw [Int.cast_pow,← red_eval,Int.cast_zero,hb']
    simp
  have both_odd_products (E : ℕ) (he : 0 < E) :
      ∃ H A B : ℤ[X], (Phi (Q (3*E))).comp (lin 1 (2^3)) =
        C ((2 : ℤ)^(6*E-1)) * H ∧ H.comp (X+2*X^2)=A^2+B^2 ∧
        red A=X^E ∧ red B=(1+X)^E ∧ (red H).eval 0 ≠ 0 := by
    obtain ⟨A,ha,ha'⟩ := block_scale block_one_plus E
    obtain ⟨B,hb,hb'⟩ := block_scale block_one_minus E
    rw [show lin (-1) (-4) = -(lin 1 4) by simp [lin,add_comm]] at hb
    have hc : (C ((2 : ℤ)^(3*E)))^2 = 2*C ((2 : ℤ)^(6*E-1)) := by
      rw [← map_pow, ← pow_mul, show 3*E*2 = (6*E-1)+1 by omega, pow_succ', map_mul, map_ofNat]
    let S : ℤ[X] := X+2*X^2
    have hs : (lin 1 (2^3)).comp S = (lin 1 4)^2 := by
      simp only [lin,add_comp,mul_comp,C_comp,X_comp,S]
      norm_num
      ring
    have hh : ((Phi (Q (3*E))).comp (lin 1 (2^3))).comp S =
        C ((2 : ℤ)^(6*E-1)) * (A^2+B^2) := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
      rw [comp_assoc,hs,norm_products,ha,hb,mul_pow,mul_pow,hc]
      ring
    have hsmod : red S = X := by unfold S; rw [map_add,map_mul,red_two,zero_mul,add_zero,red_X]
    obtain ⟨H,hH,hcomp⟩ := pullback_scaling (by rw [hsmod];simp) hh
    refine ⟨H,B,A,hH,hcomp.trans (add_comm _ _),hb',ha',?_⟩
    have h := congrArg red hcomp
    rw [red_comp,hsmod,comp_X,map_add,map_pow,map_pow,ha',hb'] at h
    rw [h]
    simp [he.ne']

  exact ⟨both_odd_products,@odd_model⟩

end OddTrace

namespace OddTrace

open Polynomial Finset TraceSplit OMA.S_oeis_a010048

/-- The elementary coprime-power observation in degree one. -/
private lemma power_has_root {D U V : (ZMod 2)[X]} {n : ℕ} (hn : 0 < n)
    (hcop : IsCoprime U V) (he : U*V = D^n)
    (hd : U.natDegree = n) :
    ∃ x : ZMod 2, D.eval x = 0 := by
  obtain ⟨L,hL⟩ := exists_associated_pow_of_mul_eq_pow' hcop he
  obtain ⟨w, hw⟩ := hL
  have hnon : L^n ≠ 0 := by
    intro h
    rw [← hw,h,zero_mul,natDegree_zero] at hd
    omega
  have hdeg : L.natDegree = 1 := by
    rw [← hw, natDegree_mul hnon w.ne_zero, natDegree_pow, natDegree_eq_zero_of_isUnit w.isUnit,
      Nat.add_zero] at hd
    exact Nat.eq_of_mul_eq_mul_left hn (hd.trans (Nat.mul_one _).symm)
  obtain ⟨x,hx⟩ := exists_root_of_degree_eq_one (p:=L) (by
    rw [degree_eq_natDegree (by intro h; simp [h] at hdeg),hdeg]
    rfl)
  refine ⟨x,eq_zero_of_pow_eq_zero (n:=n) ?_⟩
  change L.eval x = 0 at hx
  rw [← eval_pow,← he,← hw,eval_mul,eval_mul,eval_pow,hx,zero_pow hn.ne',zero_mul,zero_mul]

set_option maxHeartbeats 6000000 in
/-- A factor odd at zero must be a pure power of X+1 after reduction.
Balance permits several degrees but excludes its first possible multiple.
Imbalance permits just one degree. -/
theorem odd_profile (Q : ℕ → ℤ[X]) (Phi : ℤ[X] → ℤ[X]) :
    let red : ℤ[X] →+* (ZMod 2)[X] :=
      Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    let evenCount (m : ℕ) : ℕ := (m + 1) / 3
    let oddCount (m : ℕ) : ℕ := m - evenCount m
    let lin (b d : ℤ) : ℤ[X] := C b + C d * X
    (∀ f g, Phi (f*g) = Phi f * Phi g) →
    (∀ f, red (Phi f)=red f) →
    (∀ m, (Q m).Monic ∧ (Q m).natDegree=m) →
    (∀ m, red (Phi (Q m)) = X^(evenCount m) * (X+1)^(oddCount m)) →
    ((∀ E : ℕ, 0 < E → ∃ H A B : ℤ[X], (Phi (Q (3*E))).comp (lin 1 (2^3)) =
      C ((2 : ℤ)^(6*E-1)) * H ∧ H.comp (X+2*X^2)=A^2+B^2 ∧
      red A=X^E ∧ red B=(1+X)^E ∧ (red H).eval 0 ≠ 0) ∧
    (∀ {m : ℕ}, 10 < m → ¬3 ∣ m →
      ∃ (k : ℕ) (t : ℤ) (J : ℤ[X]), (t=1 ∨ t=11) ∧ oddCount m = 2*k+1 ∧
        (Phi (Q m)).comp (lin (t^2) (2^3)) = C ((2 : ℤ)^(6*k+1)) * J ∧
        red J = X^(2*k) ∧ ∃ z : ℤ, J.eval 0=4*z ∧ (z : ZMod 2) ≠ 0)) →
    ∀ {m : ℕ} {f g : ℤ[X]}, 10 < m → Q m=f*g → 2 ≤ f.natDegree →
    f.eval 0 % 2 ≠ 0 →
    (∀ {r b : ℕ}, m=2^r*b → Odd b → 2^(r+1) ∣ f.natDegree) →
    (∀ {v : ℤ}, v=1 ∨ v=11 → ∀ {k : ℕ} {z : ℤ},
        (Phi f).eval (v^2)=2^k*z → (z : ZMod 2) ≠ 0 → Even k) →
    red f=(X+1)^f.natDegree ∧
    (¬3 ∣ m → f.natDegree=oddCount m-1) ∧
    (∀ {E r b : ℕ}, m=3*E → E=2^r*b → Odd b →
      4*2^r ≤ f.natDegree ∧ f.natDegree+2*2^r ≤ 2*E) := by
  intro red evenCount oddCount lin phi_mul red_phi Q_monic mod_two_all models
  obtain ⟨both_odd_products,odd_model⟩ := models
  have red_C (z : ℤ) : red (C z) = C (z : ZMod 2) := by
    change (C z).map (Int.castRingHom (ZMod 2)) = _
    rw [map_C]
    rfl

  have red_X : red X = X := Polynomial.map_X _

  have red_comp (f g : ℤ[X]) : red (f.comp g) = (red f).comp (red g) := Polynomial.map_comp _ _ _

  have red_coeff (f : ℤ[X]) (k : ℕ) : (red f).coeff k = (f.coeff k : ZMod 2) := by
    change (f.map (Int.castRingHom (ZMod 2))).coeff k = _
    rw [coeff_map]
    rfl

  have red_eval (f : ℤ[X]) (x : ℤ) : (red f).eval (x : ZMod 2) = ((f.eval x : ℤ) : ZMod 2) :=
    eval_map_apply (Int.castRingHom (ZMod 2)) x

  have red_zero_dvd {u : ℤ[X]} (hu : red u = 0) : C (2 : ℤ) ∣ u := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hi : ((u.coeff i : ℤ) : ZMod 2) = 0 := by rw [← red_coeff, hu, coeff_zero]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi

  have lift (p : (ZMod 2)[X]) : ∃ q : ℤ[X], red q = p :=
    Polynomial.map_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective p

  have red_two : red (2 : ℤ[X]) = 0 := by
    rw [map_ofNat]
    exact CharTwo.two_eq_zero

  have lift_dvd {d f : ℤ[X]} (h : red d ∣ red f) :
      ∃ a b : ℤ[X], f = d*a + 2*b := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨a,ha⟩ := lift p
    have hz : red (f-d*a) = 0 := by rw [map_sub,map_mul,ha,hp,sub_self]
    obtain ⟨b,hb⟩ := red_zero_dvd hz
    rw [map_ofNat] at hb
    exact ⟨a,b,by linear_combination hb⟩

  have lift_halves {d X Y Z : ℤ[X]} (h : 2*X = d*Y + 4*Z)
      (hd : red d ≠ 0) : red d ∣ red X := by
    have hz := congrArg red h
    rw [show (4 : ℤ[X]) = 2 * 2 by norm_num,
      map_add, map_mul, map_mul, map_mul, map_mul, red_two, zero_mul, zero_mul,
      zero_mul, add_zero] at hz
    have hy := (mul_eq_zero.mp hz.symm).resolve_left hd
    obtain ⟨k,hk⟩ := red_zero_dvd hy
    rw [map_ofNat] at hk
    have hx : X = d*k + 2*Z := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℤ[X]) ≠ 0)
      rw [h,hk]
      ring
    rw [hx, map_add,map_mul,map_mul,red_two,zero_mul,add_zero]
    exact dvd_mul_right _ _

  have mod_four_coprime {A B F G : ℤ[X]} (eq : F*G = A^2+B^2)
      (cop : IsCoprime (red A) (red B)) (nonzero : red A + red B ≠ 0) :
      IsCoprime (red F) (red G) := by
    have hred : red F * red G = (red A + red B)^2 := by
      rw [← map_mul,eq,map_add,map_pow,map_pow,CharTwo.add_sq]
    apply isCoprime_of_prime_dvd (by
      rintro ⟨hf,_⟩
      rw [hf,zero_mul] at hred
      exact nonzero (eq_zero_of_pow_eq_zero hred.symm))
    intro D prime hF hG
    have hsum : D ∣ red (A+B) := by
      rw [map_add]
      apply prime.dvd_of_dvd_pow (n := 2)
      rw [← hred]
      exact dvd_mul_of_dvd_left hF _
    obtain ⟨d,hd⟩ := lift D
    rw [← hd] at hF hG hsum
    obtain ⟨a,b,hf⟩ := lift_dvd hF
    obtain ⟨c,e,hg⟩ := lift_dvd hG
    obtain ⟨u,v,hs⟩ := lift_dvd hsum
    have calcH : 2*(A*B) =
        d * (d*(u^2-a*c)+4*u*v-2*(a*e+b*c)) + 4*(v^2-b*e) := by
      calc
        _ = (A+B)^2 - F*G := by rw [eq]; ring
        _ = _ := by rw [hf,hg,hs]; ring
    have hprod := lift_halves calcH (by rw [hd]; exact prime.ne_zero)
    rw [hd,map_mul] at hprod
    rw [hd,map_add] at hsum
    apply prime.not_isUnit
    rcases prime.dvd_or_dvd hprod with ha | hb
    · exact cop.isUnit_of_dvd' ha ((dvd_add_right ha).mp hsum)
    exact cop.isUnit_of_dvd' ((dvd_add_left hb).mp hsum) hb

  have coprime_before_comp {f g z : (ZMod 2)[X]} (hz : z.natDegree ≠ 0)
      (h : IsCoprime (f.comp z) (g.comp z)) : IsCoprime f g := by
    apply isCoprime_of_prime_dvd (by
      rintro ⟨rfl,rfl⟩
      rw [zero_comp] at h
      exact not_isCoprime_zero_zero h)
    intro d hd hf hg
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    rw [hu,hv,mul_comp,mul_comp] at h
    have hu' := h.isUnit_of_dvd' (dvd_mul_right _ _) (dvd_mul_right _ _)
    have he := natDegree_eq_zero_of_isUnit hu'
    rw [natDegree_comp] at he
    have hdeg := (mul_eq_zero.mp he).resolve_right hz
    apply hd.not_isUnit
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hd.ne_zero, hdeg]
    rfl

  have frobenius_sum (X Y : (ZMod 2)[X]) (r : ℕ) : (X+Y)^(2^r) = X^(2^r)+Y^(2^r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ (2 : ℕ) r, pow_mul, pow_mul X (2^r) 2, pow_mul Y (2^r) 2,
        ih, CharTwo.add_sq]
  have local_root {E r b : ℕ} {U V A B z : ℤ[X]} {D : (ZMod 2)[X]}
      (hz : (red z).natDegree ≠ 0)
      (hh : U.comp z * V.comp z = A^2+B^2)
      (ha : red A = X^E) (hb : red B = (1+X)^E)
      (hE : 0 < E) (hr : E = 2^r*b)
      (hD : D.comp (red z) = X^b+(1+X)^b)
      (hd : (red U).natDegree = 2 * 2^r) :
      ∃ x : ZMod 2, D.eval x = 0 := by
    have hc : IsCoprime (red A) (red B) := by
      rw [ha,hb]
      have hlin : IsCoprime (X : (ZMod 2)[X]) (1+X) := ⟨-1,1,by ring⟩
      exact hlin.pow_left.pow_right
    have hn : red A + red B ≠ 0 := by
      intro h
      rw [ha,hb] at h
      have hh := congrArg (Polynomial.eval 0) h
      simp [hE.ne'] at hh
    have hcop := mod_four_coprime hh hc hn
    rw [red_comp,red_comp] at hcop
    have hp : red U * red V = D^(2*2^r) := by
      apply comp_injective hz
      rw [mul_comp,← red_comp,← red_comp,← map_mul,hh,map_add,map_pow,map_pow,ha,hb,← CharTwo.add_sq,
        pow_comp,hD,hr,mul_comm (2^r) b,pow_mul X b (2^r),pow_mul (1+X : (ZMod 2)[X]) b (2^r),
        ← frobenius_sum,← pow_mul,mul_comm (2^r) 2]
    exact power_has_root (by positivity) (coprime_before_comp hz hcop) hp hd

  have split_scaling {F G H : ℤ[X]} {k : ℕ} (h : F * G = C ((2 : ℤ)^k) * H) :
      ∃ (b c : ℕ) (U V : ℤ[X]), b + c = k ∧ F = C ((2 : ℤ)^b) * U ∧
        G = C ((2 : ℤ)^c) * V ∧ U * V = H := by
    induction k generalizing F G with
    | zero => exact ⟨0,0,F,G,rfl,by simp,by simp,by simpa using h⟩
    | succ k ih =>
      have hz : red F * red G = 0 := by
        rw [← map_mul,h,pow_succ',map_mul C,map_ofNat,map_mul,map_mul,red_two,zero_mul,zero_mul]
      rcases mul_eq_zero.mp hz with hf | hg
      · obtain ⟨u,hu⟩ := red_zero_dvd hf
        have he : u * G = C ((2 : ℤ)^k) * H := by
          apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
          rw [hu,pow_succ',map_mul,map_ofNat,mul_assoc,mul_assoc] at h
          exact h
        obtain ⟨b,c,U,V,hk,hU,hV,hUV⟩ := ih he
        exact ⟨b+1,c,U,V,by omega,by rw [hu,hU,pow_succ',map_mul,mul_assoc],hV,hUV⟩
      obtain ⟨v,hv⟩ := red_zero_dvd hg
      have he : F * v = C ((2 : ℤ)^k) * H := by
        apply mul_left_cancel₀ (show (2 : ℤ[X]) ≠ 0 by norm_num)
        rw [hv,pow_succ',map_mul,map_ofNat,mul_left_comm F,mul_assoc] at h
        exact h
      obtain ⟨b,c,U,V,hk,hU,hV,hUV⟩ := ih he
      exact ⟨b,c+1,U,V,by omega,hU,by rw [hv,hV,pow_succ',map_mul,mul_assoc],hUV⟩

  have exp_le {x y : ℤ} {r s : ℕ} (hx : (x : ZMod 2) ≠ 0)
      (he : x * 2^r = y * 2^s) : s ≤ r := by
    by_contra! h
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    have hz : x = y * 2^m * 2 := by
      apply mul_right_cancel₀ (pow_ne_zero r (by decide : (2 : ℤ) ≠ 0))
      rw [he,hm,pow_add,pow_succ]
      ring
    apply hx
    rw [hz, Int.cast_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide,mul_zero]

  have scaled_degree {F A : ℤ[X]} {a : ℤ} {k d j : ℕ} (hf : F.comp (lin a (2^d)) = C ((2 : ℤ)^k) * A)
      (hn : red A ≠ 0) (hc : (red (F.comp (C a + X))).coeff j ≠ 0) :
      k ≤ d * j ∧ d * (red A).natDegree ≤ k ∧
        (k = d * j → j ≤ (red A).natDegree) := by
    let T := F.comp (C a + X)
    have he (i : ℕ) : T.coeff i * 2^(d*i) = A.coeff i * 2^k := by
      rw [show lin a (2^d) = (C a + X).comp (C (2^d) * X) by simp [lin],
        ← comp_assoc] at hf
      have h := congrArg (fun q : ℤ[X] => q.coeff i) hf
      rw [comp_C_mul_X_coeff, ← pow_mul, coeff_C_mul, mul_comm ((2 : ℤ)^k)] at h
      exact h
    have hn' : ((A.coeff (red A).natDegree : ℤ) : ZMod 2) ≠ 0 := by
      rw [← red_coeff]
      exact leadingCoeff_ne_zero.mpr hn
    rw [red_coeff] at hc
    refine ⟨exp_le hc (he j), exp_le hn' (he _).symm, ?_⟩
    intro hk
    have eq : T.coeff j = A.coeff j := by
      apply mul_right_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0))
      simpa only [hk] using he j
    apply le_natDegree_of_ne_zero
    rw [red_coeff, ← eq]
    exact hc

  have divide_prime_power {k : ℕ} {P U V W : (ZMod 2)[X]} (hp : Prime P)
      (h : U*V = P^k * W) :
      ∃ (i j : ℕ) (A B : (ZMod 2)[X]), i+j=k ∧ U=P^i*A ∧ V=P^j*B ∧ A*B=W := by
    induction k generalizing U V with
    | zero => exact ⟨0,0,U,V,rfl,by simp,by simp,by simpa using h⟩
    | succ k ih =>
      rw [pow_succ', mul_assoc] at h
      have hd : P ∣ U*V := ⟨_,h⟩
      rcases hp.dvd_or_dvd hd with ⟨u,hu⟩ | ⟨v,hv⟩
      · rw [hu, mul_assoc] at h
        obtain ⟨i,j,A,B,hij,hA,hB,hAB⟩ := ih (mul_left_cancel₀ hp.ne_zero h)
        exact ⟨i+1,j,A,B,by omega,by rw [hu,hA,pow_succ',mul_assoc],hB,hAB⟩
      rw [hv,mul_left_comm U] at h
      obtain ⟨i,j,A,B,hij,hA,hB,hAB⟩ := ih (mul_left_cancel₀ hp.ne_zero h)
      exact ⟨i,j+1,A,B,by omega,hA,by rw [hv,hB,pow_succ',mul_assoc],hAB⟩

  have unital {P Q : (ZMod 2)[X]} (h : P*Q=1) : P=1 ∧ Q=1 := by
    have hd := natDegree_mul (left_ne_zero_of_mul_eq_one h) (right_ne_zero_of_mul_eq_one h)
    rw [h,natDegree_one] at hd
    have ha := eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega)
    have h₀ : P.coeff 0 ≠ 0 := by
      intro hh
      rw [hh,C_0] at ha
      exact left_ne_zero_of_mul_eq_one h ha
    have h₁ := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h₀
    rw [h₁, C_1] at ha
    rw [ha, one_mul] at h
    exact ⟨ha,h⟩

  have split_mod_two {F G : ℤ[X]} {m : ℕ} (hfg : Phi (Q m) = F*G) :
      ∃ u v u' v' : ℕ, u+u'=evenCount m ∧ v+v'=oddCount m ∧
        red F = X^u * (X+1)^v ∧ red G = X^u' * (X+1)^v' := by
    have h := mod_two_all m
    rw [hfg,map_mul] at h
    obtain ⟨u,u',U,U',hu,hU,hU',hp⟩ := divide_prime_power prime_X h
    have prime : Prime (X+1 : (ZMod 2)[X]) := by
      simpa [CharTwo.sub_eq_add] using (prime_X_sub_C (1 : ZMod 2))
    have hh : U*U'=(X+1)^(oddCount m)*1 := by rw [hp,mul_one]
    obtain ⟨v,v',V,V',hv,hV,hV',hp'⟩ := divide_prime_power prime hh
    obtain ⟨h₁,h₂⟩ := unital hp'
    exact ⟨u,v,u',v',hu,hv,by rw [hU,hV,h₁,mul_one],by rw [hU',hV',h₂,mul_one]⟩

  have red_degree_pair {m : ℕ} {f g : ℤ[X]} (h : Q m = f * g) :
      (red (Phi f)).natDegree = f.natDegree ∧
      (red (Phi g)).natDegree = g.natDegree := by
    rw [red_phi, red_phi]
    have hm := (Q_monic m).1
    have hn : f * g ≠ 0 := h ▸ hm.ne_zero
    have hn' : red f * red g ≠ 0 := by
      rw [← map_mul, ← h]
      exact (hm.map (Int.castRingHom (ZMod 2))).ne_zero
    have he : (red (Q m)).natDegree = (Q m).natDegree :=
      hm.natDegree_map (Int.castRingHom (ZMod 2))
    rw [h,map_mul,natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
      natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
    have hf : (red f).natDegree ≤ f.natDegree := natDegree_map_le
    have hg : (red g).natDegree ≤ g.natDegree := natDegree_map_le
    omega

  have root_degree {F : ℤ[X]} {u v : ℕ} (h : red F = X^u*(X+1)^v) :
      (red F).natDegree = u+v := by
    rw [h]
    have hm := monic_X_add_C (1 : ZMod 2)
    rw [C_1] at hm
    rw [(monic_X.pow _).natDegree_mul (hm.pow _), natDegree_X_pow]
    have hh := natDegree_X_add_C (1 : ZMod 2)
    rw [C_1] at hh
    rw [natDegree_pow, hh, Nat.mul_one]

  have odd_coeff {F : ℤ[X]} {a : ℤ} {u v : ℕ} (h : red F = X^u*(X+1)^v) (ha : (a : ZMod 2) = 1) :
      (red (F.comp (C a + X))).coeff v ≠ 0 := by
    rw [red_comp,h,map_add,red_C,red_X,ha,C_1,mul_comp,pow_comp,X_comp,
      pow_comp,add_comp,X_comp,one_comp,
      show (1 : (ZMod 2)[X])+X+1=X by rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
    have h₁ := coeff_mul_X_pow (((1 : (ZMod 2)[X])+X)^u) v 0
    rw [zero_add, coeff_zero_eq_eval_zero ((1+X)^u)] at h₁
    rw [h₁]
    simp

  have constant_zero {A B : ℤ[X]} {r : ℕ}
      (he : red A * red B = X^r) (ha : 0 < (red A).natDegree) :
      (2 : ℤ) ∣ A.eval 0 := by
    have h : red A * red B = X^r * 1 := by rw [he,mul_one]
    obtain ⟨i,j,U,V,_,hi,_,huv⟩ := divide_prime_power prime_X h
    have hp : 0 < i := by
      by_contra! hn
      rw [show i=0 by omega,pow_zero,one_mul] at hi
      have hunit : IsUnit U := isUnit_iff_dvd_one.mpr ⟨V,huv.symm⟩
      rw [hi,natDegree_eq_zero_of_isUnit hunit] at ha
      omega
    have hcast : ((A.eval 0 : ℤ) : ZMod 2) = 0 := by
      rw [← red_eval,Int.cast_zero,hi,eval_mul,eval_pow,eval_X,zero_pow hp.ne',zero_mul]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast

  have remaining_valuation {A B : ℤ[X]} {r : ℕ} {z : ℤ}
      (h : red A * red B = X^r) (ha : 0 < (red A).natDegree)
      (hb : 0 < (red B).natDegree) (he : A.eval 0 * B.eval 0 = 4*z)
      (hz : (z : ZMod 2) ≠ 0) :
      ∃ u : ℤ, A.eval 0=2*u ∧ (u : ZMod 2) ≠ 0 := by
    obtain ⟨u,hu⟩ := constant_zero h ha
    obtain ⟨v,hv⟩ := constant_zero ((mul_comm _ _).trans h) hb
    refine ⟨u,hu,?_⟩
    have hh : z=u*v := by rw [hu,hv] at he; linarith
    rw [hh, Int.cast_mul] at hz
    exact left_ne_zero_of_mul hz

  intro m f g hm hfg hf hf0 strong parity_test
  obtain ⟨u,v,i,j,hE,hO,hu,hi⟩ := split_mod_two
    (show Phi (Q m) = Phi f*Phi g by rw [hfg,phi_mul])
  have hdegree : u+v=f.natDegree :=
    (root_degree hu).symm.trans (red_degree_pair hfg).1
  have hu0 : u=0 := by
    by_contra h
    apply hf0
    apply Int.dvd_iff_emod_eq_zero.mp
    have hcast : ((f.eval 0 : ℤ) : ZMod 2) = 0 := by
      rw [← red_eval,← red_phi,hu,eval_mul,eval_pow,eval_X,Int.cast_zero,zero_pow h,zero_mul]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
  have hv : v=f.natDegree := by omega
  have hve : Even v := by
    obtain ⟨r,b,hb,hr⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
    have hd := strong hr hb
    rw [pow_succ'] at hd
    rw [hv,even_iff_two_dvd]
    exact dvd_trans (dvd_mul_right _ _) hd
  refine ⟨?_,?_,?_⟩
  · have h := hu
    rw [red_phi,hu0,pow_zero,one_mul,hv] at h
    exact h
  · intro h3
    obtain ⟨k,t,J,ht,hk,hJ,hred,z,hz,hz'⟩ := odd_model hm h3
    rw [hfg,phi_mul,mul_comp] at hJ
    obtain ⟨a,b,U,V,hab,hU,hV,hUV⟩ := split_scaling hJ
    have hmul : red U * red V = X^(2*k) := by rw [← map_mul,hUV,hred]
    have hn : red U * red V ≠ 0 := by rw [hmul]; exact pow_ne_zero _ X_ne_zero
    obtain ⟨hnU,hnV⟩ := mul_ne_zero_iff.mp hn
    have hsum := natDegree_mul hnU hnV
    rw [hmul,natDegree_X_pow] at hsum
    have ht2 : ((t^2 : ℤ) : ZMod 2) = 1 := by rcases ht with rfl | rfl <;> decide
    obtain ⟨h₁,h₂,_⟩ := scaled_degree hU hnU (odd_coeff hu ht2)
    obtain ⟨h₃,h₄,_⟩ := scaled_degree hV hnV (odd_coeff hi ht2)
    have ha : a=3*v ∨ a+2=3*v := by omega
    have hdim : (red U).natDegree=v ∨ (red U).natDegree+1=v := by omega
    by_cases emptyU : (red U).natDegree=0
    · rw [Nat.even_iff] at hve
      omega
    by_cases emptyV : (red V).natDegree=0
    · rw [Nat.even_iff] at hve
      omega
    have val : U.eval 0 * V.eval 0=4*z := by rw [← eval_mul,hUV,hz]
    obtain ⟨x,hx,hodd⟩ := remaining_valuation hmul (by omega) (by omega) val hz'
    have hv : (Phi f).eval (t^2)=2^(a+1)*x := by
      have eq := congrArg (Polynomial.eval 0) hU
      rw [eval_comp,eval_mul,eval_C,hx] at eq
      rw [show (lin (t^2) (2^3)).eval 0 = t^2 by simp [lin]] at eq
      rw [eq,pow_succ,mul_assoc]
    have hb := parity_test ht hv hodd
    rw [Nat.even_iff] at hve hb
    omega

  intro E r b hme hr hb
  subst m
  have Hodd : oddCount (3*E)=2*E := by unfold oddCount evenCount;omega
  have hpos : 0<E := by omega
  have hd := strong (show 3*E=2^r*(3*b) by rw [hr];ring) (Odd.mul (by decide : Odd 3) hb)
  rw [pow_succ',← hv] at hd
  obtain ⟨H,A,B,hH,hh,ha,hb',hn⟩ := both_odd_products E hpos
  rw [hfg,phi_mul,mul_comp] at hH
  obtain ⟨k,l,U,V,hkl,hU,hV,hUV⟩ := split_scaling hH
  rw [← hUV,map_mul,eval_mul] at hn
  obtain ⟨hnU,hnV⟩ := mul_ne_zero_iff.mp hn
  have hnU' : red U ≠ 0 := by intro h; exact hnU (by rw [h,eval_zero])
  have hnV' : red V ≠ 0 := by intro h; exact hnV (by rw [h,eval_zero])
  obtain ⟨hle,hle',hge⟩ := scaled_degree hU hnU' (odd_coeff hu (by decide))
  have hle2 := (scaled_degree hV hnV' (odd_coeff hi (by decide))).1
  have hev : (Phi f).eval (1^2) = 2^k * U.eval 0 := by
    simpa [lin] using congrArg (Polynomial.eval 0) hU
  have hk := parity_test (Or.inl rfl) hev (by rw [← red_eval,Int.cast_zero];exact hnU)
  rw [Nat.even_iff] at hk hve
  have hke : k=3*v := by omega
  have hlt : v<2*E := by omega
  have hdeg : (red U).natDegree = v := by have := hge hke;omega
  have hdE : 2*2^r ∣ 2*E := by rw [hr]; exact ⟨b,by ring⟩
  have hbound := Nat.le_of_dvd (show 0<2*E-v by omega) (Nat.dvd_sub hdE hd)
  have hnfirst : v ≠ 2*2^r := by
    intro he
    rw [← hUV,mul_comp] at hh
    have hz : red (X+2*X^2) = X := by
      rw [map_add,map_mul,red_two,zero_mul,add_zero,red_X]
    obtain ⟨x,hx⟩ := local_root (D:=X^b+(1+X)^b) (by rw [hz];simp)
      hh ha hb' hpos hr (by rw [hz,comp_X]) (hdeg.trans he)
    have hbz : b ≠ 0 := by obtain ⟨k,hk⟩ := hb; omega
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) x with rfl|rfl
    · simp [hbz] at hx
    simp [CharTwo.add_self_eq_zero,hbz] at hx
  have hmin := Nat.le_of_dvd (show 0<v by omega) hd
  have hmin' := Nat.le_of_dvd (show 0<v-2*2^r by omega) (Nat.dvd_sub hd (dvd_refl _))
  omega

end OddTrace

namespace OddTrace

open Polynomial Finset TraceSplit OMA.S_oeis_a010048

/-- In the unbalanced case the extra power of two forces a single
congruence class among even half-degrees. -/
lemma allowed_parity {m : ℕ} (hm : 10 < m) (h3 : ¬3 ∣ m)
    (hd : ∀ {r b : ℕ}, m=2^r*b → Odd b → 2^(r+1) ∣ m-(m+1)/3-1) :
    Odd m ∨ m%12=2 := by
  obtain ⟨r,b,hb,hr⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  have h := hd hr hb
  rw [Nat.odd_iff] at hb ⊢
  rcases r with _ | _ | r
  · norm_num at hr
    omega
  · norm_num at hr h
    omega
  obtain ⟨a,ha⟩ := h
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at hr
  rw [pow_succ',pow_succ',pow_succ',mul_assoc,mul_assoc,mul_assoc] at ha
  omega
private lemma order_bound {m : ℕ} (hm : 11 < m) (hp : m.Prime) :
    orderOf (5 : ZMod m) ∣ m-1 := by
  let : Fact m.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h : (5 : ZMod m) ≠ 0 := by
    simpa using ZMod.prime_ne_zero m 5 (by omega)
  exact ZMod.orderOf_dvd_card_sub_one h

private lemma div_five_pow {m k : ℕ} (ho : orderOf (5 : ZMod m) ∣ k) :
    m ∣ 5^k-1 := by
  have h := orderOf_dvd_iff_pow_eq_one.mp ho
  have h' : ((1 : ℕ) : ZMod m) = ((5^k : ℕ) : ZMod m) := by simpa using h.symm
  exact (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ 5^k)).mp
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp h')

/-- For a prime half-degree the two possible orders collapse to
a cubic-residue test, with two exceptional inputs. -/
lemma allowed_prime {m : ℕ} (hm : 10 < m) (h3 : ¬3 ∣ m) (hp : m.Prime)
    (hd : orderOf (5 : ZMod m) ∣ m-(m+1)/3-1 ∨
          orderOf (5 : ZMod m) ∣ (m-(m+1)/3-1-1)) :
    (m=11 ∨ m=71) ∨ (3 ∣ m-1 ∧ 5^((m-1)/3) ≡ 1 [MOD m]) := by
  by_cases h : m=11
  · exact Or.inl (Or.inl h)
  have ho := order_bound (by omega : 11 < m) hp
  have hb := dvd_mul_of_dvd_right ho 2
  by_cases h₁ : 3 ∣ m-1
  · rcases hd with hx | hx
    · have hv : orderOf (5 : ZMod m) ∣ (m-1)/3 := by
        rw [show (m-1)/3=(m-1)-(m-(m+1)/3-1) by omega]
        exact Nat.dvd_sub ho hx
      have hz := orderOf_dvd_iff_pow_eq_one.mp hv
      have hz' : ((5^((m-1)/3) : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using hz
      exact Or.inr ⟨h₁,(ZMod.natCast_eq_natCast_iff _ _ _).mp hz'⟩
    have hv : orderOf (5 : ZMod m) ∣ 3 := by
      have ha := Nat.dvd_sub hb (dvd_mul_of_dvd_right hx 3)
      rwa [show 2*(m-1)-3*(m-(m+1)/3-1-1)=3 by omega] at ha
    have hdiv := div_five_pow hv
    rw [show 5^3-1=4*31 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h4 | h31
    · have := Nat.le_of_dvd (by decide : 0<4) h4
      omega
    have h31' : m=31 := ((Nat.dvd_prime (by decide : Nat.Prime 31)).mp h31).resolve_left hp.ne_one
    subst m
    have hv' : (5:ZMod 31)^19=1 := orderOf_dvd_iff_pow_eq_one.mp hx
    exact (by decide : (5:ZMod 31)^19≠1) hv' |>.elim
  rcases hd with hx|hx
  · have hv : orderOf (5 : ZMod m) ∣ 2 := by
      have ha := Nat.dvd_sub hb (dvd_mul_of_dvd_right hx 3)
      rwa [show 2*(m-1)-3*(m-(m+1)/3-1)=2 by omega] at ha
    have hdiv := div_five_pow hv
    rw [show 5^2-1=4*6 by decide] at hdiv
    rcases hp.dvd_mul.mp hdiv with h4 | h6
    · have := Nat.le_of_dvd (by decide : 0<4) h4
      omega
    have := Nat.le_of_dvd (by decide : 0<6) h6
    omega
  have hv : orderOf (5 : ZMod m) ∣ 5 := by
    have ha := Nat.dvd_sub hb (dvd_mul_of_dvd_right hx 3)
    rwa [show 2*(m-1)-3*(m-(m+1)/3-1-1)=5 by omega] at ha
  have hdiv := div_five_pow hv
  rw [show 5^5-1=4*11*71 by decide] at hdiv
  rcases hp.dvd_mul.mp hdiv with h44 | h71
  · rcases hp.dvd_mul.mp h44 with h4|h11
    · have := Nat.le_of_dvd (by decide : 0<4) h4
      omega
    have := Nat.le_of_dvd (by decide : 0<11) h11
    omega
  exact Or.inl (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 71)).mp h71).resolve_left hp.ne_one))

end OddTrace

namespace OddTrace

open Polynomial Finset

/-- A polynomial with coefficients smaller than B can be recovered from
its value at B. The induction takes one base-B digit at a time. -/
lemma read_digit {B : ℕ} (hb : 1 < B) (f : ℕ[X]) (hc : ∀ i, f.coeff i < B) (j : ℕ) :
    f.eval B / B^j % B = f.coeff j := by
  have h0 : 0 < B := by omega
  have step (g : ℕ[X]) :
      g.eval B = g.coeff 0 + B*(divX g).eval B := by
    have hx := congrArg (Polynomial.eval B) (divX_mul_X_add g)
    rw [eval_add,eval_mul,eval_C,eval_X] at hx
    rw [← hx]
    ring
  induction j generalizing f with
  | zero =>
    rw [pow_zero,Nat.div_one,step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hc 0)]
  | succ j ih =>
    have hh : f.eval B/B=(divX f).eval B := by
      rw [step,Nat.add_mul_div_left _ _ h0,Nat.div_eq_of_lt (hc 0),zero_add]
    rw [pow_succ',← Nat.div_div_eq_div_mul,hh,ih,coeff_divX]
    intro i
    rw [coeff_divX]
    exact hc _

lemma radix_exists {B : ℕ} (hb : 1 < B) (a : ℕ) :
    ∃ f : ℕ[X], f.eval B = a ∧ ∀ i, f.coeff i < B := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h : a = 0
    · exact ⟨0,by simp [h],fun i => by rw [coeff_zero];omega⟩
    obtain ⟨g,hg,hc⟩ := ih (a/B) (Nat.div_lt_self (by omega) hb)
    refine ⟨X*g+C (a%B),?_,?_⟩
    · rw [eval_add,eval_mul,eval_X,eval_C,hg,add_comm,Nat.mod_add_div]
    intro i
    cases i with
    | zero =>
      rw [coeff_add,mul_coeff_zero,coeff_X_zero,zero_mul,zero_add,coeff_C_zero]
      exact Nat.mod_lt _ (by omega)
    | succ i => simpa [coeff_add] using hc i

lemma radix_degree {B a : ℕ} (hb : 1 < B) (f : ℕ[X])
    (hc : ∀ i, f.coeff i < B) (he : f.eval B < B^(a+1)) :
    f.natDegree ≤ a := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hlt := lt_of_lt_of_le he (Nat.pow_le_pow_right (by omega) hi)
  rw [← read_digit hb f hc,Nat.div_eq_of_lt hlt,Nat.zero_mod]

lemma masked_coeff {M k : ℕ} (f : ℕ[X]) (hc : ∀ i, f.coeff i < 2^20)
    (hm : f.eval (2^20) &&& M = f.eval (2^20))
    (hb : ∀ i : Fin 144, M / (2^20)^i.val % (2^20) ≤ k) (j : ℕ) (hj : j<144) :
    f.coeff j ≤ k := by
  let g := fun x : ℕ => x / (2^20)^j % 2^20
  have h : g (f.eval (2^20) &&& M) ≤ g M := by
    unfold g
    rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
    exact Nat.and_le_right
  rw [hm] at h
  unfold g at h
  rw [read_digit (by decide) f hc] at h
  exact h.trans (hb ⟨j,hj⟩)

lemma coeff_product_bound {f g : ℕ[X]} (hf : ∀ i, f.coeff i ≤ 31)
    (hg : ∀ i, g.coeff i ≤ 31) (df : f.natDegree ≤ 143) (dg : g.natDegree ≤ 143)
    (i : ℕ) : (f*g).coeff i ≤ 287*31^2 := by
  by_cases hi : 286 < i
  · have hn : (f*g).natDegree ≤ 286 := natDegree_mul_le.trans (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (f*g).natDegree < i)]
    exact Nat.zero_le _
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ _j ∈ range (i+1), 31^2 := sum_le_sum fun j _ => by
      rw [sq]
      exact Nat.mul_le_mul (hf _) (hg _)
    _ = (i+1)*31^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
/-- Arithmetic verifier for the two finite exceptions. Each register
contains 144 base-2^20 digits. Input digits are at most 31 and carry
digits at most 32767. No coefficient in either side of a certified
identity can overflow the base. -/
theorem packed_17 :
    let B : ℕ := 2^20
    let M := 31*((B^144-1)/(B-1))
    let W := 32767*((B^144-1)/(B-1))
    let valid := fun a : ℕ => (a &&& M)==a
    let check := fun a b c d y : ℕ =>
      let u := a*b + c*d
      let v := (u-y)/17
      valid a && valid b && valid c && valid d && valid y &&
        ((v &&& W)==v) && (u==y+17*v)
    ∃ P : ℕ → (ZMod 17)[X],
      (∀ a : ℕ, a ≤ 16 → P a=C (a : ZMod 17)) ∧
      (∀ a : ℕ, a ≤ 16 → P (a*B)=C (a : ZMod 17)*X) ∧
      (∀ a d : ℕ, a<B^(d+1) → (P a).natDegree ≤ d) ∧
      ∀ a b c d y : ℕ, check a b c d y = true → P a*P b+P c*P d=P y := by
  intro B M W valid check
  have hb : 1 < B := by unfold B;decide
  have hm : M<B^144 := by unfold M B;decide
  have mask : ∀ i : Fin 144, M / B^i.val % B ≤ 31 := by unfold M B;decide
  have wide : ∀ i : Fin 144, W / B^i.val % B ≤ 32767 := by unfold W B;decide
  have hw : W<B^144 := by unfold W B;decide
  let raw (a : ℕ) := (radix_exists hb a).choose
  have raw_eval (a : ℕ) : (raw a).eval B = a := (radix_exists hb a).choose_spec.1
  have raw_coeff (a i : ℕ) : (raw a).coeff i < B := (radix_exists hb a).choose_spec.2 i
  have unique {f g : ℕ[X]} (hf : ∀ i, f.coeff i < B) (hg : ∀ i, g.coeff i < B)
      (h : f.eval B=g.eval B) : f=g := by
    ext i
    rw [← read_digit hb f hf, ← read_digit hb g hg,h]
  let R := Polynomial.mapRingHom (Nat.castRingHom (ZMod 17))
  let P (a : ℕ) := R (raw a)
  have raw_deg (a d : ℕ) (ha : a<B^(d+1)) : (raw a).natDegree ≤ d :=
    radix_degree hb _ (raw_coeff a) (by rw [raw_eval];exact ha)
  have bound (a q k : ℕ) (hq : q<B^144)
      (h : ∀ i : Fin 144, q/B^i.val%B ≤ k) (ha : a &&& q=a) :
      (raw a).natDegree ≤ 143 ∧ ∀ j, (raw a).coeff j ≤ k := by
    have hd := raw_deg a 143 (by
      have ht : a ≤ q := by rw [← ha];exact Nat.and_le_right
      exact ht.trans_lt hq)
    refine ⟨hd,?_⟩
    intro j
    by_cases hj : j<144
    · apply masked_coeff (raw a) (raw_coeff a) (M:=q) _ h _ hj
      change (raw a).eval B &&& q = (raw a).eval B
      rw [raw_eval,ha]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (raw a).natDegree < j)]
    exact Nat.zero_le _
  have small (a : ℕ) (ha : valid a = true) :=
    bound a M 31 hm mask (eq_of_beq ha)
  have hC (a : ℕ) (ha : a≤16) : raw a=C a := by
    apply unique (raw_coeff _)
    · intro i
      rw [coeff_C]
      unfold B
      split <;> omega
    rw [raw_eval,eval_C]
  have mapC (a : ℕ) : R (C a)=C (a : ZMod 17) := by
    change (C a).map (Nat.castRingHom (ZMod 17))=_
    rw [map_C]
    rfl
  refine ⟨P,?_,?_,?_,?_⟩
  · intro a ha
    unfold P
    rw [hC a ha,mapC]
  · intro a ha
    have hX : raw (a*B) = C a * X := by
      apply unique (raw_coeff _)
      · intro i
        rw [coeff_C_mul,coeff_X]
        unfold B
        split <;> simp
        omega
      rw [raw_eval,eval_mul,eval_C,eval_X]
    unfold P
    rw [hX,map_mul,mapC,show R X=X from Polynomial.map_X _]
  · intro a d ha
    exact natDegree_map_le.trans (raw_deg a d ha)
  intro a b c d y hv
  let v := (a*b+c*d-y)/17
  change ((((((valid a && valid b) && valid c) && valid d) && valid y) &&
    ((v &&& W)==v)) && (a*b+c*d==y+17*v)) = true at hv
  simp only [Bool.and_eq_true,beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨ha,hb'⟩,hc⟩,hd⟩,hy⟩,hw'⟩,he⟩ := hv
  obtain ⟨da,ca⟩ := small a ha
  obtain ⟨db,cb⟩ := small b hb'
  obtain ⟨dc,cc⟩ := small c hc
  obtain ⟨dd,cd⟩ := small d hd
  have cy := (small y hy).2
  have cv := (bound v W 32767 hw wide hw').2
  have eq : raw a*raw b + raw c*raw d = raw y+C 17*raw v := by
    apply unique
    · intro j
      rw [coeff_add]
      have h₁ := coeff_product_bound ca cb da db j
      have h₂ := coeff_product_bound cc cd dc dd j
      unfold B
      omega
    · intro j
      rw [coeff_add,coeff_C_mul]
      have h₁ := cy j
      have h₂ := cv j
      unfold B
      omega
    rw [eval_add,eval_add,eval_mul,eval_mul,eval_mul,eval_C,raw_eval,raw_eval,
      raw_eval,raw_eval,raw_eval,raw_eval]
    exact he
  have hh := congrArg R eq
  rw [map_add,map_mul,map_mul,map_add,map_mul,mapC,show ((17 : ℕ) : ZMod 17)=0 by decide,
    C_0,zero_mul,add_zero] at hh
  exact hh

end OddTrace

namespace OddTrace

open Polynomial Finset

/-- If all roots of the second factor avoid degrees through d, an
integral factorization reducing to this product has no degree d side
provided that the first factor has degree strictly less than d. -/
lemma forbidden_degree {A H f g : (ZMod 17)[X]} {d : ℕ}
    (he : f*g=A*H) (hn : f*g ≠ 0) (hg : g.natDegree=d)
    (hA : A.natDegree < d)
    (ht : ∀ {K : Type} [Field K] [Algebra (ZMod 17) K] (x : K),
      aeval x H=0 → ∀ j : ℕ, 0<j → j≤d → x^(17^j) ≠ x) : False := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hne := right_ne_zero_of_mul hn
  have hA' : A≠0 := left_ne_zero_of_mul (he ▸ hn)
  have hc : IsCoprime g H := by
    apply isCoprime_of_prime_dvd (by rintro ⟨h,_⟩;exact hne h)
    intro F hF h₁ h₂
    have hi := hF.irreducible
    have hpos : 0 < F.natDegree := hi.natDegree_pos
    have hle : F.natDegree ≤ d := (natDegree_le_of_dvd h₁ hne).trans_eq hg
    let : Fact (Irreducible F) := ⟨hi⟩
    let pb := AdjoinRoot.powerBasis hi.ne_zero
    let : Fintype (AdjoinRoot F) := Module.fintypeOfFintype pb.basis
    have hcard : Fintype.card (AdjoinRoot F) = 17^F.natDegree := by
      rw [Module.card_eq_pow_finrank (K := ZMod 17),pb.finrank]
      simp [pb,AdjoinRoot.powerBasis_dim]
    apply ht (AdjoinRoot.root F) _ _ hpos hle
    · rw [← hcard]
      exact FiniteField.pow_card _
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_eq_zero.mpr h₂
  have hh : g ∣ A := hc.dvd_of_dvd_mul_right (by rw [← he];exact dvd_mul_left _ _)
  have := natDegree_le_of_dvd hh hA'
  omega

end OddTrace

namespace OddTrace
open Polynomial Finset TraceSplit OMA.S_oeis_a010048

set_option maxHeartbeats 3500000 in
/-- Transfer of an explicit Frobenius certificate. The first tape evaluates
the Lucas recurrence in both directions. The second squares four times and
multiplies by the input, proving a 17th power modulo H. The final two
multiplications in each row certify that the difference from X is a unit
modulo H. -/
theorem certify_17 (m D q A H : ℕ) (rows : List (ℕ × ℕ))
    (probes : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let B : ℕ := 2^20
    let M := 31*((B^144-1)/(B-1))
    let W := 32767*((B^144-1)/(B-1))
    let valid := fun a : ℕ => (a &&& M)==a
    let check := fun a b c d y : ℕ =>
      let u := a*b + c*d
      let v := (u-y)/17
      valid a && valid b && valid c && valid d && valid y &&
        ((v &&& W)==v) && (u==y+17*v)
    let lag := fun j : ℕ => (2*Nat.fastFib (2*j+2)+17-Nat.fastFib (2*j+1)%17)%17
    let plus := fun j : ℕ => if j%2=0 then 1 else 16
    let minus := fun j : ℕ => if j%2=0 then 16 else 1
    let rowRun := fun l : List (ℕ × ℕ) =>
      l.foldr (fun z rest j a b =>
        check (lag j) a (plus j*B) b z.1 &&
        check (lag j) b (minus j*B) a z.2 &&
        rest (j+1) z.1 z.2)
        (fun j a _ => (j==m) && (a==q))
    let chain := fun l : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      l.foldr (fun (y,a,b,c,d,u,v,w,r,s,z,t,f) rest x =>
        check x x u H a && check a a v H b && check b b w H c &&
        check c c r H d && check d x s H y &&
        check y 1 (16*B) 1 z && check z t f H 1 && rest y)
        (fun _ => true)
    (rowRun rows 0 1 1 = true ∧ check A H 0 0 q = true ∧ A < B^D ∧
      0 < D ∧ D + (m-(m+1)/3-1) = m ∧ probes.length = D ∧
      chain probes B = true) →
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    ∀ f g : ℤ[X], Q m=f*g → f.natDegree=m-(m+1)/3-1 → False := by
  intro B M W valid check lag plus minus rowRun chain h row Q f g hfg hd
  obtain ⟨rowok,prodok,degok,dpos,dval,size,tests⟩ := h
  have cert :
    ∃ P : ℕ → (ZMod 17)[X],
      (∀ a : ℕ, a ≤ 16 → P a=C (a : ZMod 17)) ∧
      (∀ a : ℕ, a ≤ 16 → P (a*B)=C (a : ZMod 17)*X) ∧
      (∀ a d : ℕ, a<B^(d+1) → (P a).natDegree ≤ d) ∧
      ∀ a b c d y : ℕ, check a b c d y = true → P a*P b+P c*P d=P y := packed_17
  obtain ⟨P,num,lin,deg,mult⟩ := cert
  have p0 : P 0=0 := by rw [num 0 (by decide),Nat.cast_zero,C_0]
  have p1 : P 1=1 := by rw [num 1 (by decide),Nat.cast_one,C_1]
  have pX : P B=X := by
    have e := lin 1 (by decide)
    rwa [one_mul,Nat.cast_one,C_1,one_mul] at e
  have pmX : P (16*B) = -X := by
    rw [lin 16 (by decide),show ((16:ℕ):ZMod 17)= -1 by decide,map_neg,map_one,neg_one_mul]
  let R := Polynomial.mapRingHom (Int.castRingHom (ZMod 17))
  have RC (z : ℤ) : R (C z) = C (z : ZMod 17) := by
    change (C z).map (Int.castRingHom (ZMod 17)) = _
    rw [map_C]; rfl
  have RX : R X=X := Polynomial.map_X _
  let L (j : ℕ) : ℤ := 2*(Nat.fib (j+1) : ℤ)-Nat.fib j
  have rlag (j : ℕ) : P (lag j)=R (C (L (2*j+1))) := by
    have hlt : lag j ≤16 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<17))
    rw [num _ hlt, RC]
    congr 1
    unfold lag L
    rw [ZMod.natCast_mod,Nat.cast_sub (by have := Nat.mod_lt (Nat.fastFib (2*j+1)) (by decide : 0<17);omega),
      ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.fastFib_eq,Nat.fastFib_eq,
      ZMod.natCast_self,add_zero,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    rfl
  have rsign (j : ℕ) :
      P (plus j*B) = R (C ((-1:ℤ)^j)*X) ∧ P (minus j*B) = R (C ((-1:ℤ)^j)*(-X)) := by
    rw [map_mul,map_mul,map_neg,RC,RX]
    rcases Nat.even_or_odd j with he|ho
    · rw [he.neg_one_pow,Int.cast_one,C_1,one_mul,one_mul]
      unfold plus minus
      rw [if_pos (Nat.even_iff.mp he),if_pos (Nat.even_iff.mp he),one_mul,pX,pmX]
      exact ⟨rfl,rfl⟩
    rw [ho.neg_one_pow,Int.cast_neg,Int.cast_one,map_neg,map_one,neg_one_mul,neg_one_mul,neg_neg]
    unfold plus minus
    rw [if_neg (by have := Nat.odd_iff.mp ho; omega),if_neg (by have := Nat.odd_iff.mp ho; omega),
      one_mul,pX,pmX]
    exact ⟨rfl,rfl⟩
  have recQ (j : ℕ) :
      Q (j+1)=C (L (2*j+1))*Q j + C ((-1:ℤ)^j)*X*(Q j).comp (-X) := by
    apply Polynomial.funext
    intro x
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_comp,eval_neg]
    exact TraceSplit.row_identities.1 j x
  have rowSound (l : List (ℕ × ℕ)) (j a b : ℕ)
      (ha : P a=R (Q j)) (hb : P b=R ((Q j).comp (-X)))
      (ok : rowRun l j a b = true) : P q=R (Q m) := by
    induction l generalizing j a b with
    | nil =>
      have he : (j==m && a==q) = true := ok
      simp only [Bool.and_eq_true,beq_iff_eq] at he
      rw [← he.1,← he.2,ha]
    | cons z l ih =>
      change (check (lag j) a (plus j*B) b z.1 &&
        check (lag j) b (minus j*B) a z.2 && rowRun l (j+1) z.1 z.2) = true at ok
      simp only [Bool.and_eq_true] at ok
      apply ih (j+1) z.1 z.2 _ _ ok.2
      · rw [← mult _ _ _ _ _ ok.1.1,rlag,(rsign j).1,ha,hb,recQ,← map_mul,← map_mul,← map_add]
      rw [← mult _ _ _ _ _ ok.1.2,rlag,(rsign j).2,ha,hb,recQ,← map_mul,← map_mul,← map_add]
      conv_rhs =>
        rw [add_comp,mul_comp,mul_comp (C ((-1:ℤ)^j)*X),mul_comp (C ((-1:ℤ)^j)),
          C_comp,C_comp,X_comp,comp_assoc,neg_comp,X_comp,neg_neg,comp_X]
  have hQ0 : Q 0=1 := by simp [Q,row,FibRows.zero]
  have hq := rowSound rows 0 1 1 (by rw [hQ0,p1,map_one])
    (by rw [hQ0,p1,one_comp,map_one]) rowok

  have hlarge {K : Type} [Field K] [Algebra (ZMod 17) K] (x : K)
      (hx : aeval x (P H) = 0) : ∀ j : ℕ, 0<j → j≤D → x^(17^j)≠x := by
    let E (a : ℕ) := aeval x (P a)
    have mul (a b c r : ℕ) (hy : check a b c H r = true) : E r = E a * E b := by
      unfold E
      rw [← mult _ _ _ _ _ hy,map_add,map_mul,map_mul,hx,mul_zero,add_zero]
    have hrun (l : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
        (e : ℕ) (ok : chain l e = true) :
        ∀ j : ℕ, 0<j → j≤l.length → (E e)^(17^j)≠x := by
      induction l generalizing e with
      | nil => intro j hj hle;rw [List.length_nil] at hle;omega
      | cons z l ih =>
        obtain ⟨y,a,b,c,d,u,v,w,r,s,z,t,f⟩ := z
        change (check e e u H a && check a a v H b && check b b w H c &&
          check c c r H d && check d e s H y &&
          check y 1 (16*B) 1 z && check z t f H 1 && chain l y) = true at ok
        simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨⟨⟨⟨⟨⟨hu,hv⟩,hw⟩,hr⟩,hs⟩,hz⟩,ht⟩,htail⟩ := ok
        have hy : E y = (E e)^17 := by
          rw [mul _ _ _ _ hs,mul _ _ _ _ hr,mul _ _ _ _ hw,
            mul _ _ _ _ hv,mul _ _ _ _ hu]
          ring
        intro j hj hle
        rw [List.length_cons] at hle
        cases j with
        | zero => omega
        | succ k =>
          rw [pow_succ' 17,pow_mul,← hy]
          by_cases hk : k=0
          · rw [hk,pow_zero,pow_one]
            intro hbad
            have delta : E z = 0 := by
              unfold E
              rw [← mult _ _ _ _ _ hz,p1,pmX,mul_one,mul_one,map_add,map_neg,aeval_X]
              change E y + -x = 0
              rw [hbad,add_neg_cancel]
            have h := mul _ _ _ _ ht
            rw [delta,zero_mul] at h
            unfold E at h
            rw [p1,map_one] at h
            exact one_ne_zero h
          exact ih y htail k (by omega) (by omega)
    rw [← size]
    have hb : E B=x := by unfold E;rw [pX,aeval_X]
    simpa only [hb] using hrun probes B tests
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨_,_,_,_,_,_,Q_monic⟩ := TraceSplit.norm_identities
  have hm : (Q m).Monic ∧ (Q m).natDegree=m := Q_monic m
  have hn : f*g ≠ 0 := hfg ▸ hm.1.ne_zero
  have hn' : R f*R g ≠ 0 := by
    rw [← map_mul,← hfg]
    exact (hm.1.map (Int.castRingHom (ZMod 17))).ne_zero
  have hdeg : (R (Q m)).natDegree=(Q m).natDegree :=
    hm.1.natDegree_map (Int.castRingHom (ZMod 17))
  rw [hfg,map_mul,natDegree_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn'),
    natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hdeg
  have hm' := hm.2
  rw [hfg,natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hm'
  have df : (R f).natDegree ≤ f.natDegree := natDegree_map_le
  have dg : (R g).natDegree ≤ g.natDegree := natDegree_map_le
  have hD : (R g).natDegree = D := by omega
  have hsmall : (P A).natDegree < D := by
    have h := deg A (D-1) (by rwa [Nat.sub_add_cancel dpos])
    omega
  have hprod : R f*R g=P A*P H := by
    have h := mult _ _ _ _ _ prodok
    rw [p0,zero_mul,add_zero,hq,hfg,map_mul] at h
    exact h.symm
  exact forbidden_degree hprod hn' hD hsmall hlarge

end OddTrace

namespace OddTrace
open Polynomial Finset OMA.S_oeis_a010048

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
/-- The two tapes prove the complementary degree 5 impossible at m=11.
The first evaluates Q in the field of 17 elements. The second excludes
every degree from 1 through 5 for the large factor. -/
lemma eleven :
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    ∀ f g : ℤ[X], Q 11=f*g → f.natDegree=6 → False := by
  exact certify_17 11 5
    1685019163847924574135964220395265229712631352888320834258517098511
    18446749571280273420
    23384047104243070320056417603600363765426066292750
    [
      (1048577,
       16777217),
      (1099514773508,
       1099526307844),
      (1152930300703014922,
       18446752869817253898),
      (1208930431316040774320129,
       1208940807609582234894337),
      (1267655435945342919168201064456,
       20282414439360713491086508556296),
      (1329238137000598039186001228727320587,
       1329239404651198270874167239266795531),
      (1393800562607363116758830969893201749475330,
       22300749186220948757746968091769059139387394),
      (1461503031136782431211683418187525129578268852232,
       1461523938085406057473830408620776078457981370376),
      (1532495540877039230957625015227079329660764288405471240,
       24519928653866765902907734783476262392021980695104585736),
      (1606962564199336155406525515701533411440757596459750498762761,
       1606939576766223165679853565591765162257695235243343798599689),
      (1685019163847924574135964220395265229712631352888320834258517098511,
       26959969164290921912850231036264235461418396630033633118974956797967)]
    [
      (15950753696532229376794535304801288200,
       1099511627776,
       1208925819614629174706176,
       20906948623628797460280139835450931145605134,
       4181397700107678375078745688996789660680205,
       0,
       0,
       1,
       5316923392010781587099457005947977738,
       3,
       15950753696532229376794535304800239624,
       4181395041647883834103505538106426989215744,
       2535302409386890103641010601995),
      (6969000154516173806754362111434596907221006,
       9756580012061417400862421463182739563872272,
       15331779603955016273983801530398110515200001,
       19513170657913842156983390702480365811925007,
       2787613088248941191775159513651202842689539,
       9671422697827993500254224,
       19938435148586985475243056165322489856,
       2658468668077042960838790336594575361,
       11963051962072705339177410055483949062,
       8873562664079496040982837723145,
       6969000154516173806754362111434596906172430,
       13937967078312170549576170576855440921985035,
       21267649200220134533984388345558466560),
      (5575202250383817022457485919499873820868610,
       19938438951552084347405798184790786062,
       8362794070977219722963073784167071666405376,
       8362791412519960513411447111662676868071426,
       5575187628878398684747632546287266093334543,
       10633839178103454685763724459371397124,
       4835703278467312808624131,
       2658467400432487360554533884091432965,
       2658458526873450059670257193889824770,
       3987683987354747631393567627136729095,
       5575202250383817022457485919499873819820034,
       22300755832369801246199335620596072590606342,
       17279977889370180264829830778346012687),
      (8362798058651065876535646425071971705290762,
       4181395041645348532903054843916454176227341,
       20906959257450228444451294552264857344802820,
       13937987016747319146233030471309056994705419,
       6968989520687136921399678128234698863804422,
       21267664412028546205474341166712356878,
       11963059567982351345722351509914517508,
       5316925927311982056240391052473663501,
       19938421204432800807135496923083964426,
       3987691593269229337758186591759630348,
       8362798058651065876535646425071971704242186,
       20906956598999307461304422548492134903709712,
       6646158993698089915089269065294807042),
      (12544173161873942334500138570930882963570701,
       1393804550291350471506455445905412960813072,
       6969000154516173799500810652523430303236096,
       16725561557360297183820393925561344963117072,
       20906952611307714211417929033030129919459344,
       2658469935744568159766160982033825803,
       1329240672298171727409347764628226054,
       10633839178103454694987108590861418502,
       10633842981049210741353865699208986636,
       6646157726037818281455873139309281295,
       12544173161873942334500138570930882962522125,
       15331780933194420922764205777368626164137997,
       18609207152811741006590339621897371653)]
    (by decide +kernel)

end OddTrace

namespace OddTrace
open Polynomial Finset OMA.S_oeis_a010048

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
/-- The two tapes prove the complementary degree 25 impossible at m=71.
The first evaluates Q in the field of 17 elements. The second excludes
every degree from 1 through 25 for the large factor. -/
lemma seventy_one :
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    ∀ f g : ℤ[X], Q 71=f*g → f.natDegree=46 → False := by
  exact certify_17 71 25
    29013523194391189762323451146864434389955750419849747784332627796807746858360429245947567551241970133010251001449205621953541429898637983328236338602871998135910305569336028571115447102974533216817712023593888203317169659026104848979054214948109843336654659628648468903163011161346689193297760104772672800834207229912605615993402231549434480150260625747827812516775123205802697562852294104656337579205706622218366015515281850384
    34175802759928041691523108924036941401216339767289239091439664336712197702705718569112812345360398
    217327933046724731404682386799390326288096097536815354001895940349873552803095889965690485134512908676998743573814365719347300745216422719046341979606821510092952729345908329708551065304386908871449254330088856885117323324380467797188221811626667832812318527175390174062283272440717025085342856608750973411295459524816485519204548614
    [
      (1048577,
       16777217),
      (1099514773508,
       1099526307844),
      (1152930300703014922,
       18446752869817253898),
      (1208930431316040774320129,
       1208940807609582234894337),
      (1267655435945342919168201064456,
       20282414439360713491086508556296),
      (1329238137000598039186001228727320587,
       1329239404651198270874167239266795531),
      (1393800562607363116758830969893201749475330,
       22300749186220948757746968091769059139387394),
      (1461503031136782431211683418187525129578268852232,
       1461523938085406057473830408620776078457981370376),
      (1532495540877039230957625015227079329660764288405471240,
       24519928653866765902907734783476262392021980695104585736),
      (1606962564199336155406525515701533411440757596459750498762761,
       1606939576766223165679853565591765162257695235243343798599689),
      (1685019163847924574135964220395265229712631352888320834258517098511,
       26959969164290921912850231036264235461418396630033633118974956797967),
      (1766862229766060937162481843508581955076394615121198348494597083611791365,
       1766860544769394232585016972486513334833029294064490111209790737169252357),
      (1852696396817326245176291490524646378544852302257022340076976530547653781487624,
       29642797813785008123500220089979778854522996311935062069625258416234533958451208),
      (1942692976985590975567456291734853886875562797859767726399339401290531902465336410116,
       1942676302924740827310265297956009974531087592478346845622914629579081585423462432772),
      (2037053460354516142565966460442964957003257139907135182380923515935769731789702119516274691,
       32592593105371807436592633251620303723567875160832752295544769625958293930101876989137780739),
      (2136015554430406777434949904024967753442268075004352221357311670039028331418625226594617049219073,
       2135993147034667118467408656890045644830988337885552791438264991668464804468332827989571152117761),
      (2239778918000934488649117529362925191806082707572840011431483696494010345451827371821408566625838301197,
       35835950050641516179318431208869516507033381573349328730046730941173457901100873766892445110012484780045),
      (2348542582808009020464246240809933012842236065827520521180574014193019043221887980789951915325745522247991300,
       2348542582808009020464246240809933012842236065827520544168007127182745715171997749039134977686961928947105796),
      (2462627735853073674651337930449757128807073367197223982324086669563954256143338590345889437004089025223834370834436,
       39402008544939301765030240405636388395484753681027865785625046726737529731782754444608667946346590897159603367182340),
      (2582257265970116072725544996368907616810903923686708881793379602551762399078319730248825635335722878761803621673350463504,
       2582284354849376069292811274230722753673841219438478398116689635651823405450590742623484446176620326519859271056772562960),
      (2707705906168808212047425941220631667497538429816402161201175134390368892631398434167286265307618265196084654663397029594529798,
       43322984628673696261687652823411381460138941986045803209468597508456331866538521470085276304245898980687867578283978691008528390),
      (2839224597554276336369605146418433524781262184712347512223071373416333060901616954312096992529593951950986157257031977863076201365508,
       2839248966721509837332334620767091202904554700730428307354033306282024372084163525838801333980669454632352112399209925551703768170500),
      (2977142771599657516429029048020393707324006768344978293031979025368770330383543533509881389931093725289583487165569850825181264019131990031,
       47634113992308206445538657050727469768731588402326653192597028887496813166390528008244181516709593218128002343213952067585449896388549672975),
      (3121772367390023703285406511759636214312375565453240459275684332951418486899922270174429180161462629329306900460844320212252360529840527847194634,
       3121775344521438377475951479344168283233286237659016431722096847111313945262505990278388485735517114591206389740658634827056360250773613074972682),
      (3273399973174541274908636972722456211864886801722135536300900027221442047264857680998500479455757721918561927778170423300759821823904244836122633437192,
       52374259091601783668032884026850759822865238586981044966642361787840547129971348799157991447180714894476827144356541922971608369576399008866772664188936),
      (3432402103474643262797538925005211556797297610171441362233786326358267667888013773270356458131166909444920391203291636459173761246539194245977820407808393231,
       3432451204333761719811246196405739292497590750646251913652828673300393678438121537261743846371776075126956435562265600851141692006173915004911863529242361871),
      (3599131035657470840503706776370292532487059826921926190914552641048561311204606600810597056437869454788709184843639337810895407542820456014316711620179388660711439,
       57586096570185647606053901951183335170716542116931668898253261458286834597797078591224745178604681728717921497625837306970721310797602399532055867923772769859272719),
      (3774020010942138329699620890641207045880321961616602574756527901953547127248428196267987149851139582060546777711991912115576729609393021524775166564876449288467183042562,
       3773966023976603801522855340446032232837683732134312599490575985058542773328818543581783606298682156606525429579554437943561311353630183921266013298283677439832845451266),
      (3957339259083210532560175917827184010869127129018545065520280210513610458378033928608181046879134554730448787117756801905048399763926128669273856106145661100802670265398984713,
       63316635612610303051902585263277012213116736796530717032321198701717935869155610993720974232595633213084816528373352406332675094819179316101295818971556466297080869008999186441),
      (4149551184496544717011807222862781811781157875603373416942006926904027401611287756951379217861366522833566091701519033603449901501557124495552160878324586045468883424737653665300483,
       4149547227210121194127965718081508050479361562074818001169713012728068414568287757228074584027398774428313445340341739015660512090018180467236068254091300666516881932608935528759299),
      (4351136380873180723903373874030469006459636094031234130413939068792334460319286810871177130667158743989369084149218976841027938865134723374405681354758580484467163204326492915708619390991,
       69617372938233137388692052959399063069418220621381374580386808722404892634693988349305231556043208418833111062407317320393890599930424386234623127462444256642957617058392010261151168331791),
      (4562497181702177283994326625717434998454634702511154162482891120246094822670953248816323486058706906322113231353145859687008549344397239791016773482628826686749834758920021995722020600343953424,
       4562458021960242917090679404699061409360721878260849788502089961064109347049792002323546202661722987935430503036509319277885250153829853978562268706926253927057625887328705708556961105131339792),
      (4784106795098986913080961514488892521272315830050818764909068293013010525124027407292227499618952252836127015902769923202737189313510374426821993084309262623808635722986031333501573536954254260961292,
       76545092790990885280251878922105933972159052721719261765540541926547524566918990414165977585246892309508865963072270127625543000151777154440233687331356528730574522641735529329473178747625052611543052),
      (5016523487042506456130005316434624374072454857877027804212063157016134222235911799740800873047462179903310462414068358665875038982732734584785126682209583754790737142273027573297380045970726884578293710852,
       5016470862319442775964708101472670929722523400687165954406698083021585750147484010344336862339834064520110464907337675038755884464257702669613887314038785414769602592191599415986409858646605482550370500612),
      (5260216164919512251089700745184954373033896580541542494322740261936488543975144467405304204957286060816394626035151723664395306541515955860530939057185346752196333450036010068664769666247005950772238552901091329,
       84162254688092490136640903631749166598368551181654551866521667745215680049074683467616195261633114650102259631511018849108886746802840572870117273821979943808576841308158206013488357928278399416750318043115028481),
      (5515652263177234146380497986312314795139874085416446971721788369142607952416847456810195781264451575604127716785396400497409409578057290856924291203392067401798659147090645035617182613595257062310661255484233631137808,
       5515652263177234146380497986312314795139874085416447018510491832355843036959629078882653354519814211770018075174672245836179050275660442763880970165369072668895375009477736187523091344412946021459286523436075272110096),
      (5783586103165594649509223436993408110943383748863721701171267983426526567176811157105575578118296855815809606010788595900169361754212767597846483642591759961898263849081477133236032678855693279081327799596575865438278254608,
       92537294914613654389065646452939447190890858836972534613167181511816149373963416678866867293639477048490224581375046984390254552135435927727699425684419950114998724501128761389030683132177988250138051734515672148686531461136),
      (6064541148802437943601741405480001023170585460541350962738840980337746530854892272120893953573010153779951654096830872475344333181332703334495971676771577765295571449937652376388228448268199396159854920669131013398642065050435597,
       6064604768188899696024833167209505949758417949320047351427026845015894120608122286627962528308785253787187559551743033893667699612479248714378934687396130294067266078940783075826419797425228640026449350239502148952835831430643725),
      (6359162622259871836784105315296151260666478681550435114712648650649515578761628131450275892250002037812122214878950638372797992760159015042296042720257512969998085622970753222067656844031605395165557231187718228512410596442863605645319,
       101745874213302182521148905747530880200673099886767858451994703970117568635971306096087089092598352070616978310528123426774729799873985769709787620214593211856677688794915226818321831773841233994696560442586493499708828865052579144400903),
      (6668039869409052820255254684347434937065755383515192012846638601826031695646957489708735710118946818554609855994109515770490211373817786994756706455324681238388290465648167063893838950864974846600803660286406608330115434528341690473838018576,
       6668097101436007480343148827806918173725737391336807979159871220243584439173670700966108595037324152973283045845424557895250431505253912116843233141702564407946411124807816324315292569222220823697288420947449116775747479067636962588667936784),
      (6991946574092748796420606979333896919174166717382350341919195925876836852325937421004785132548975719131317559883311022772786574498356553064113422514355018724760385118084122670202290821675997646913981091341138903861155071938815548384992909523419145,
       111870745103645062583565672318162328703198692050525121746896382847319717485293166600324014622048104305966705028910447617116371944671894848134502128160827474016838905443481785727326468064011898973010152364754883351481413425073933574429356022177988617),
      (7331615338535481991642973863818475754091364910900692652013841026382004714942173322858492539061806708470193568052321599956594874971510083481690760057297942191539409157408826036024660772727583508219203780212047927891009019477018945361783781937198429896710,
       7331622330455383969428163267384798634508285669465538114325883876618271642141407004092625619902207790574724167674963188763442886519952633859083467707263522534785196087461210331189493000624650050218985126008365808477877426081186412494294666900085869117446),
      (7687719227444141629948405526671508394009828740912309487094761845485093388355163278534699014474107207899618664681701721582058064693527268100989495617492618402915061161611060257408918780263824615263460971667900473473498668058564829165447939669361640734899306511,
       123003177717863361402599568838179392092652251412645908156488882208286637972362620714831054844459168801518987951697866685643382743132627208246393571986392613881703751931009174520317915449486754335739653986463892531429309933558268923237665813041804306772054245391),
      (8061142501205345092690766622135972680546584574820973820756179497433723971430080832051265416651924141827792333278155551299467651662931489494568218518193022295775226391862863558953911566858091223247556922242570336732174326354944774296973625731008098927171463312048137,
       8061257816663835581829738292962672028557366568574719334218554420007074491538213061290823095253073264191043824293365672393866837221370768314139803924184121286572590710919663630432947222360895604314083807411839522178768364755103883949739964580396661401005468240838665),
      (8452712498216770125033682556076228262316431914813321620731741217903863457478605107560956695108427266940750466923928639304548021484165169013512058538055498358013166023564065227639704081257826260955158210179240921460853038902312546953640102186990031955597743912967141851145,
       135243399970814867735758690025457960246321685772064145242217593296152767356175387499859110764801644232683918743470412947862753212681111545263199902468983676474717559191770505561822935083661489649789550104083559896270301432226886714904743580923228951808725537856915468451849),
      (8863446703930118765495054478610212584346961233193065526522615259805145928787246269261857243480375608283964334598567173053497877205764836718532970640790496904689113586285424399543684580376423258715763070836159019046032315921108607700645546841936909893187751110346806200333500424,
       8863319913242646167397443753602743202614977227939208345101960823218822243920154133901474502475271788692351244953323703068209746457503335964307860491121204080660731849976739827987936302305978728576144819904510294328515034597331419406251364502711551704069370934455510828462374920),
      (9293979764431118141383738518259329368320740039263744088117432995495052961176014192889141350275042734284446683677790711339782976782226691316181334815685129356123503784272723600620589125727837930663733697650702752771962205639031936508651479507014337953772637823260420243326434661105666,
       148701814934197922141207585787987594494039272226116051608052066656203427749812932142741681580602263860783790266409213306826170042982098010550958949742613525124322761772211520600168732038311685891344676966592795469223625439942641080364475101750084696403008347907916997830955142282739714),
      (9745397656180870843322214463455754688601080757826532661212679586780837471865836383563558788129661564434230851355622744625847690797764281448867344604621389935036355156215419255691485422413473862323782901011405027573530084919280716547203519532134972487863804123797367448427714312458006953996,
       9745388362325192831819934480984020151716041103737570940287913605973731601489197666003751692180922031570946009866088617671402781493351080990513566931289948265265408851355416509368217819684537023700662926182133690798203568044717855564471409374664432916711621779277237651710685145452888719372),
      (10218829073927795211566027304818371441935107042278900105903022084631031898232579415437909491946575635536059092933419632401407595029121758310513898305983758991811873089313190132056560001103996155455136154376790570872180096675912382438620454252602921931896561837487165381838199184071767031243866121,
       163499364846296509159233273893477445716046803085382558731428510890331311759539098845886302087928295535723595884145462728567729700526570345994314808644214198982814076265311965020098485280138417328180153725091373375507768314822489757079516510767490659589074307442148360357426422350384602040845205513),
      (10715218915003421238091033166464707481210335103696998450675681928554504359892676417837906957411741329715942892918034163778227769205833799822219379893558039420796462805638908317658838351089008354757283293863595703586353715864028313413983267390519773615270205134502210475966832564500826730606556846489613,
       10715126946681957868908256362730966763721389204867398402743317972924639580627922970943596710513941857521110808241161781607778765476940853368764955798826211413720634759482065792383761730893339772251866259755468893837616269472686715278131581779783891554669737845215484493090219030167988105639161275351053),
      (11235678528817401849828512250660054382259714668487784949110404243715871062834688910881714531228623823711844796235936732695161517334520552647780882818528491369946247486477552610538179203437558876399659960621796150459953067434312530501999437753149707140483627420799772379467773014873636388114973001104359424014,
       179769409922026675068448159291766173141226179572906425966225740705632633512518155670742095924897898628188272674015874586917208525944511659467427377699096750637322106284331713928614005878999850548736913700816015460869351827783266792478336985455424457449066923599476605053225490935472041265156776114558745968654),
      (11781519026793689163576943421142702085005609707993206973051973697729201615457055027853802311923326649450774489218954487031408650143804996756256868843605079876352315528714362881268771914491969438024839536514085617317242359471081294113373366856329580367497506681467435703150882780287427490537729068583167872210042896,
       11781395435390667369139584646490837491416638426772437232266653402962794036064495654744613702678530538685991974420352429387830395490217521616955306387534595734988345084566820234617047105002865169883910787642419867060032442496451587805402590967356841154559363084564761226302885417301399395139248672987071500511084560),
      (12353841657897503607273145710668943695263689816936034639906992390015058241591545012894423160115090499915725553923178309534266975983142198534808930224907104885211785389434549083758270865614877365791123193623480251568635311211295410943672350619645804880102683452653567770427476010433447810998168186667240780519249750786052,
       197658638997253126244867298374986273572097487729245614054215695470926570026229486024723352295580773667470358188393512913700070386957427867863258479970408187033502246509976277239095028994322241042899676094239882096449370210629519278499341994737204639588584852285168888728008576004231601393260676810700352504182045022355460),
      (12953744211832818638760573619471234650073619102348510081309500244312133070801978081087208054283702814826018773596482246126499233674007739863868180498720567476072293537679366226536364917428529967225481306377144036092379222259775362781920095665662885333314145518827674009753990782717533153289436101834843113398675450240548470797,
       12953744211832818638760573619471234650073619102348510174289337724304531887304157494647370060046519022731739860470642169615047592005638715294461711102812203803951689974568049016267660939979428570034438864339759405828972891261329826151285821335978899112991455358495549227914286072475300421428643676003171834553209897782840655885),
      (13582998244411021469775646004184288815670245297483293602349403074773274438876816815421639110355317510218262886122468010334629406188704474478044447139129359934239004166456932823571417292876207767181039685187354842066352830004516699401611007648939672680493421496395448707142867629073215264343810916503388192476750734645157961692872717,
       217327777601683008676662758646631590071205529095543674034232648985333864706944959741285840048788704485872741115748731590439191144912098423924941490132085498183263517977965930947070818681450415488462371645334963074583460477355065146814594708901551333399165486544797089491528173335966673778145368432574915524524748483736048429195853837),
      (14242833132933713487534910868068781903841293653572034458256794530045891281581729395997008991362753895795207432499373902715792408037218726359493487560243219851769294392953771274753741179060540406956976859720830895540380200699348010526322434696904413071106324709031108706896510894851582894269637286933108803198700360085871634760768447053825,
       14242982545771908932331984532689684281615498696556006574867112602041562072433898428418892804493283524188560909704866353548813005731047450364251611593373937164169811077497418578349100629639222343136198109263060320443720722265078644176721055709903863546736600803233474411418827232457268205635188170858396855811878001075507145537042152161281),
      (14934764209147438328287043434973080167109323167831210102198431639159321568611456596038000648951115229949312976906181261123360277224685844444624280945863075998121901253796174178579677615431289156745491066051478875600628756962834981337159260356081977936454142961510711209958624106050040441012092168882060369687362244821001566202003337743854206987,
       238954518211272936883093185131420645663783549361217459586906355270022103833368124244158781805648735825448454592334644754919240497812265803503408664889204861413412293597092378400908042056115166038182623605701068028330747819058632961266472427357223963314589774818168477854583017228038725582238420466493722349032150971720760499221611872278055747595),
      (15660175576926587924692111447985872063503653064527669937114985550125883558383875492103735190579569748433377764503823287596904323881609019008604721761729228515717765644339351758571872860152051527299116325147342661394805538797756983289614742793192547626017703536839888355571819739817753847872601066934147100343728551232426693783860122503143858321227789,
       15660309988778989050578406136268095279108607028404269010410453496844699795924544782822873206560514166039934677944069522528771153745780261050523521767143646990122621585465956922062796759097962025654096401667940811281905769863521768225637888349944425702772654682231437807217792268731165839933475561098643653597124237933925296163795804154361429239005197),
      (16420884265721504445245904567900546570590150972212792667697168655487155845039495025404342127115498054649604514460412170536996990784552137924044330673908785399625261045085217274966059185509510333576405732250420950845054482084556846335818244235269734429654526137444488849728560105657235016152861895098871665100901298150360872663179754461383164491545891045378,
       262733208642562667274809668435966300287042472782099924488056671519233708161899557925937854042876557077976492946407368418092987077552719864386147506492321614152922545641528855529118240115969254890202329607349322874841358239770163695827081414814506812576053866699828972819577561575490512235498925063256130909230293948705480680103139033583975670192074229022722),
      (17218610823052712303015146404057365210356066003135390737732743238271991556468504956597092264788183850476387706773579535821478812207724242524096436429106114833431882315879256946549622166040863793092607218963810473499801676855050761796772387141880055669825625524830514986198648371387478057477762521695998766553304195214343850029676755408419420280140677894231818247,
       17218627243874337426754978392602807158685929149777790107303328544129580467184265134369635923327843535022548851906308608365152686517238065037477544461677003146089363813117485354729074939661054846993921268314188245978558729056024083563802927658291305739994601200612744913992997325866455330203803491550239016261349377130101215241955206403070974411261767899385167879),
      (18054935970045301626870428610892602805620659522297892162485706139509360315222442179596366452153151362207431114053138850206095012898238221537978745903866040440278184042529313573948786884927301519824763652318570874912797255531520800101262645146711322746575034395812882379358267136397823511925228578728567495678390075256063042102132300492801525070317216572571341760233481,
       288878200686916053406604629200252739040405205054185911589345911552213477980916157912870723838468729056471639970605819042441842732441897951043934594712573950217120304622817390463747295598843720039042637119332218405497686139759247434503420608534060832492748741629197073565548810125259633985229960515207881623073470376739956249222607685383838645838634964095050646789554185),
      (18931936429871500702496780681508858884960973813614136697060188678703632515710403268195591130413061303558764749520125113121708511869185566209507594932263390585278480211801289279043737897168883768195437119599841635432683898799397170912333733676345832001645750498426816040107212978084623589609951330052370715010169474491234670111082866041046136427546525780405402959205291261954,
       18932207253136217737456776666678022860181688045670896457115271234086318526708631322160966040194821992896057818540488079334914161639311783485559021431074986122558753978734982083234263681516908580539310742908199146628447242778903514557054317066814498142196516320252768044421820653267100574085307874155669781957813741817505680471652277049099440687546391983249624411686532284418),
      (19851555241988618617749332305398707052929251397078326613785800710735991618271076782574899840978462619748183096045024347412130520188043499673449832818424022504925594250713856561923212322714619703882522136739635278824385129876031995926800511014102359253454461630348390369307345250224633344913271755827428863296770710654909569432723493472387603604486951591194192493413812747371544578,
       317624883870590165750605536729317895049198313517984489819070549493152442931610250831552943631045546944145769138211860383411219374594835406522929218785813230137583619360519059080421207670723462743477160322245642091382661063137253678683255772114044971821839002498057809967032155555106987353019853214716068202931864166362995332091078949960431346297128562992299630059163223909961039874),
      (20816182014307328345890874477002483964627391911256321256036896394180080033282953739699102873803935981193887553281022886670815565089590295825243277506328783594609993156602553063254721812906084158153185109248300364567088436825933884944090640502216643248606210382584755561894008544537074844845682549350828154442681098787005360073356076353900636103100248011110733791251000344252454153486351,
       20815884240978699744343741620798060045439395642194200485703544014209285053539254059292159103803415746221770140547075068619465639425583980506761836219242285149244561869498329604575466475913700758666473653214445855592159238889565765281219998144805484963630363183650988109849093690265380278068781973001259768812628382278158161384817894469845341131606988259829890798808855845203983954083855),
      (21827307240184948501673005686787264938789450518358786978381118140496332313278243257348961613690831848857758926949910764008117569529601278634281325793076597589501033006614917142111640258053051829166934089091413089615984719841510071088582107582855312910876375240563498216062081315912385675020703650903834290750097856141115025745163519669833832798025934699092009655669357810464739554398649188360,
       349232544508737604898296421662196361192836715505110274336887833217327710080478418016672789536021771248800868252340274044777538916570893183562381621536864075052774047652548575765363820831039232728817545029789367096965855753690585284365958078174513670628444423752705478365567744766189172207231648132933619574089904878316406955405905363915627537817582331062291793571065432460036543458992793321480),
      (22887481381584267151679977623020723684831633858529118273538719411775798358275670910155569741930775526839383861061241952600156357943730524902325359111830234678682826661240443444490435144342235078693619737378808804220092341643293761006030322352550340026931320518739907929249502199968282117972462551784092572194826955392339302319724274039610441430855177728930714193926530346229212737852075158772121614,
       22887459554568449544619442793724009193667186124930513368564643016837602164801556482763022384517982275924089698911575794597002356115042481648251368414169319548354898120351822113262614414925700004416395059426918913654575692918257980674221816331984225999656565835095241120430920675160021306040648950584604672459755839253806357166391428591192799106546081198888272642954731422748084838077044959022678030),
      (23999355226184895602712404863955012422015745301457670167935732351627164565364391071307669339998368057827242182890318274827979224694653655229445434922844206553759797144638358388595225305983324411247341985412564320988468456837350469959259758043894369317068553002100438510721862080758795717542553070781615624056959461558565969785351495100839038524823227632331259621332213346583743637303199562357091925491714,
       383985220598024305114383303307243038138152720480574112189031348761134340868647939912069727377900327660023651283655194693545174473805859984159267865204283941782589863715733025338037194889121036374640367447147347783807838558904074195349859458349905152067332781976126829350323265278234134807082341408618533964885351484729253382485599879714800382728716468760171259937883306248242961017262261834276615631142914),
      (25165147905606278696249213532492704869131397768914051583033698477984187290367802989476054587072378271826098322298407996381410097020515720393236903168038242357345931858993420630031811994966957545450330738490973945388626899819537330558231884540054701764103085812998749584916456218576436821318723833862305955403273835857365470278694831831329798818138188775630386861203180693221871453164694564770188743968680837121,
       25164931914087055566411087548507541370650467410015618717706413388271064582775740203326681097564685452870831013481412523032939906754345779561533124759043045873448069889874537540300471897514317015245987178568553400749415548971892668354485962290096320252827298333326118919629257301807446887813177800814051077304318942348405217041872191497274492372737793380914097697265156214008046026757949952680811287716059676673),
      (26387469471261324466734151367284263018741640259419284988878186534176993549949325282930016248325546451684202335174360435782544825147541533331781382743602826123640292162445574516480197066308690062481113681139447567296630735304751364253013115806155875715267544969388564047584339346046750522424580551324283288897535096039110528948361813252458514359715011568974298046466008470817002631889674799206712030237710467107651589,
       422196114282028487745583239898729516942381595770047401009955225528394064069663589760947039738689781202721446222148354448297992366222609242549424420763110100953314351055977285754459876810713614731199189255500129551909331656344010948281152712720923329844404327653092410978726742714072707261180500585495382669620412614157891575379128003690270109816098237336441869923645953127957079355010677332267492361688119448292032517),
      (27669399124159944063556778591560817454460698721726725375459068972196803969913016856371702700760711591153265586014693112700026929662763749508040618775181276479149054971932165140755942569461070696194247835992931846306568070281068916578477154535775199686116678938230437516695828593269910542859126360424052206525613572578862507333899640220037984618137997879009636339193413742080126573054627889956775238631504113657168469688333,
       27669108864487082472717904884423522250985098969713528527544687354838073198966560883202098212890133236375567068596713191801265331938238272160823478828650997123644337172571603598185754553301053201510190910309374755343550094740477575709561981993516280644240927579717848288109926181102881654455434235760131029960571424473701637469245524939768525084686399242454551608618797769732235235011117050375162315992069197670189906264077),
      (29013523194391189762323451146864434389955750419849747784332627796807746858360429245947567551241970133010251001449205621953541429898637983328236338602871998135910305569336028571115447102974533216817712023593888203317169659026104848979054214948109843336654659628648468903163011161346689193297760104772672800834207229912605615993402231549434480150260625747827812516775123205802697562852294104656337579205706622218366015515281850384,
       464209730538195957922330730164179007091931586518031526035614293120924606924939550901013700031879652925099391063836098195938580771984879657153165617817716441479523833596390306454154697687282404365627972773947056732388345938389788243919350883268873348528560470506831519352776028219797512272053260980708840883688562605879682397483584287643435369720849488932903776445707065936138205355559495712634803200033893515155118854347690082320)]
    [
      (2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776,
       1099511627776,
       1208925819614629174706176,
       1461501637330902918203684832716283019655932542976,
       2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576,
       0,
       0,
       0,
       0,
       0,
       2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271623892992,
       129537528592368701199248088669888326054573950604447641240536685737544914668868569041962530592649154537956751965110637818855998375402438258901057241792669440772028424633519154206208533633058868051001817717428907829370383450065398613229560543034643670314163667709494525145956958537979133523816172604750141318729130537754603552774,
       21359872396258675857355963719135630478641610422351966494729530528014869096094684844925661489397763),
      (64768918716801674711230789946913897182712754162555890600413371644127110295254704430201421510910120510368435068450639468115679243674380184704934033184235973188188537421469730021578487072498045038219619122444269872201072544656012755388670374134349082812052620392746441656076625229068296749038206387605235388021328403507511820294,
       5016456510113118655434598811035278955030765345404790744303017523831112055108147451509157692220295382716162651878526895249385292291816524375083746691371804094271873160484737966720260389217684476157468082176,
       155445029369310490797822420662825714616886347448915023434751898355853587085395828270383537714001768389331045258991232589679984099658887245596850477711210106449561730233192500729934012927003342341685325737537533190965099916091312860096881310314433629617947694471666610977040151628588068265742225458491778038138045229561711427591,
       25907550191684008545076471324873594780003219663184865083248010138267975421597436546004176142012486714572037208183350591809978350519906584152934316072148732600249280190303653607491860440427831678542011390907317602905285845108071831078089721710230847167508355245514046872312806724034988801154176976587801436743871551347838943241,
       155444992308468836501289028641469029719021530245837538239030604425073244845696425145048055756298644569086607381269967071506144835049994135903053458909101627078693697178859134432106713813774401851866549857075132142568777432829132999975318305490257496836109619341757611854826298684084587998547729691845659579070919973085896507393,
       0,
       1852696396827436225176468382966869904147254159033575208910133446956581331664900,
       98829307717287305717236396344673098921394597718814203423083935486244686222198828051312959853036578608180645545942315744151664413958350650695951946634073574896545721777532457651213141628181164931540860835149483033935003393740441982224059861923124089932156614804858733449491098569194035811127704788950887431478296698683408,
       49414659749302046129135198882975942870082867298086343328908438159935504543254228389082594183939319653495604644662830801023483706278077172531653418777360537789450947582740373054768243774518773762438836685212984334208453457054300528729342104034947499104917153215121374005314477257863798495545212558634700395539325052256271,
       25631860727356215701333071302970031415059889746247840322097248279112862414249775058202549928591361,
       64768918716801674711230789946913897182712754162555890600413371644127110295254704430201421510910120510368435068450639468115679243674380184704934033184235973188188537421469730021578487072498045038219619122444269872201072544656012755388670374134349082812052620392746441656076625229068296749038206387605235388021328403507510771718,
       86475689905363766495747302935487382166076000053117994862604225445155350120408985268430435913845533202810839130149862862170557870926316262233743886278375483358064267685070915276982881929218321917291444513494184246617614136416765484752661387789794544088910356873042771718979794450564321401561940233916945391936136164671501,
       11781417906608428649978690558566005179146969671371539883355377316413339553556537224905715292624554110241532829946468420575797855980191815596197147796882038638874719165027904824808413477127107037873746495647432941187972275971149013193541425215041590713937856924860674728961347623605989896601451673771569122965979143),
      (129537553299592543673362465892827125149744644514342926426831718740189730615524837907032585275638878157278467929495769650317167579945854189765800751362627005453288280857489166699750656659442219483081454522688768056352893170643593237417075628257958780333623902748983639648451986976256760378838367839681606124340251210471736082438,
       90676357725654405085354055577776086060371845798310800782281361416284632937619666330496031238726972814773733167946737324530223030871157375827396762430521767582267309173055882396977711648767441990860381097829818231978498621712189743588702345287757030718781549616881844118343249739694528227208350240493803127468097845495748100098,
       12953929516630158174152588990443451813576572720511298219403184354678873407233270885073318780648583629473979972924541624090236180031298344125129806075928134522927111829148222518939973667483577561809867973668901513762302637366986834145058113601506201166090082794821307312474893092373237743311353244599275771518615030280268808202,
       142491198682058738249881071628415957438435543164346335352559596476547030318900129140585950721747894276383270846720654210698905239588585362183874226829416635677538286986682607948508789098185237437763839229569663554647506268486618576716861704168737136127025574559079606666021885797206451773043557987509379585092437752175258501131,
       155445103491229426670404131542172812147033715918170632667674307650483189709400531478053035279054298065541751493755283115698825984732866782778920515163277653081550478793141065381675126251299527280248766357673288614525069439853915418595283090805733331666187772372238513392222238693850400957046962114195186546472851877893956960265,
       98829331279999527402490674846783654339702715490666713310126229137469235918903635964042065132668466928557052229481564246872681242044970430238861468411534798554822642673881185097264391806670739712596829047181354043620453458677215585073963798428297739489538741280765814004766576538086696174804217973611287018618624887750656,
       185304868027728235024458221291230089758548935719035451835230368589860835560168127424559574448239143536413015473736763114604339860333081836672607582912038243509098296890976779787001290003079937460855810566691636500371871994149734439420780888895031610700363323132825442927596462614540437410382953677970813872759009522483201,
       12353759188309225218233736193396709164623015736997935136732896368625738255831268966006792139201265244300854258617186375329814002568560772040509546318357920316297352812500992361882476018644416805947253534887646467859512528889478733634674596252423975730551117430068987798844257840577859114927969446403224992955643853799429,
       24707471251115357991308740154857950870938139581089758220596935985783398766986430845090159285696786253552038638322397412108910472992223156834383515180114179832721245317940030102307279631349870972091694342595862083358192350614712560866920723663996458518699491829668071196075796256095909558797012172046360897803910292439044,
       111182937310639987075671527316684150493378929511957488652387342068451453867091027506076145129853304160887283101035035844932498159829431667734110635984130670615972367064454116505284487654139402431066031140568125831177651869233343366221619042130010036828762156664279952125544159295110078506555453129237496755900754342969353,
       129537553299592543673362465892827125149744644514342926426831718740189730615524837907032585275638878157278467929495769650317167579945854189765800751362627005453288280857489166699750656659442219483081454522688768056352893170643593237417075628257958780333623902748983639648451986976256760378838367839681606124340251210471752859654,
       25907673728156661475382201085404913139334297007852247145612766898126866427864729363692038689705477132088896034363789698998276449806220949277674388595706601743115054713106042310842557816160288801505275003187269034666144701299317115200342789641439882495078012842531270435784026001605097928534907485824139170872098548117260992528,
       37060994812145068336281129918068438070401112620352729729881826228171886849266510662730036623411550848490232411832778408376329411845881585109237566897507523564124303104694487929523503931442122961858028647529404537254587584953563215276215556381257102626418472643634510789522396333153083156604695780632669567425165743095812),
      (207260092691624789046619668877556528343291652489604592743791224233131499567176106589411647392446492931893357322154502346077660670563468682522430238098427658170824228011256531740279237375289019364418085115254707862202750987299643526107957416211844822153527896971866353045354858663780603286834664627856306363880547360394560143376,
       25907611959926225606826771272687284977684845573886677619945052915479545615010027571367363233305682180118248361863548605961456549192350766312361847384472077705760110368033131518744658736075312215441304257197769743275975122589397832630390048141728308404817365056917905011230694789061878540350460036267804850500301404188777119749,
       25907587252655257888038487038771140306164745818037309321840067500976412033411535426216214634318826175330131353152953766614870936943385696233625003144240214535581363072318938904060916812829451571614386504782794855235801783174320817804974703497536850241504828756701775590549983462050841771431618360513230124302930930859193139205,
       64768832241264927128585853052785442416970779925164037908798144540817461062376702336040074316239953512782508702239820656257803608695904232307843099338786507216200318149817565209404289977781984701967513800719511908583554142616383854101697728653496377268480506946149080526192377679442259327991938113268978057794235529332410810371,
       168398699459012309300068490451346233405132101876118546995055535799141306035835893023652061576466363931962664479313622019169029390657372253759503309359253846163581684640096594007767328652937683643564316325518928807570979231353835488160557992283262221533804268319697372408961692463851469786963597900053949885436322750022297845775,
       185304809120942063084566852197467961307328531665808423724703952988386084332139824791047625309096610700661853447927662667526461892412027021713383022351566440341336596086160551871492189028980475927938412023014717202193410023890455391141300524720022445357621814314519822409907013215147066530231193075912135182809324998098953,
       49414695093432174219231195656036596712669777911335085452379461538959976487925407550753310202051860573095288739380821402873372386525004016989311304045488166450599504149014809063252204464444003153076719094836295338104552980198057852181127144852846852967767119083853073127896988687663414212020487732024011523934265355010056,
       49414801125777616707617150585379793346747544081410771754843896987839918727754863491028026593839837972253731608463598746006443026387774450141395291341207732331704711003952839199884772052234150440986776257417918089638978274878553204663893079160447771019053393667339978629445209615933547501735555849937695694570407585644546,
       98829307717264834606626078411324965610024709625592781211251650907383370407056966035911956324101628694819488573629937820869121916235061020341936862585031240449699641394888660143766558931254093417381853322420560424190364423593961486363637830234175156796447945834027822675349815952450001510329470444493434283943805824532481,
       135890278966574089640329321984173730343416821815334865163845227820480564729282280423684309266833376113476005652813441935683024466006884977451378492573272541757598168746783565773946729327560010971143228895321810813832963793258369375086912365824202470287899479189045462912819894704428463216418330940780569187849241917128720,
       207260092691624789046619668877556528343291652489604592743791224233131499567176106589411647392446492931893357322154502346077660670563468682522430238098427658170824228011256531740279237375289019364418085115254707862202750987299643526107957416211844822153527896971866353045354858663780603286834664627856306363880547360394559094800,
       51815075675943891545301017637935257208841215884559418048686729556666099835632651209159451791099869130737431762058621692209064708678119388831055340151305759527767524341443465736723258429100311214526432252464640267107832509484725351583104309031666155651304521382516209026409449523314024864692220837985680555908896175133162471430,
       160597491027686475416024088291252450096419874351639058356179393380718807348802654698708392738680350125968323076900759433773372588454732331748664866341907629502657252390705190932485089751517882960337562058143441712892718829195903490499502578529273437943630459267559979852622684096546667548005349364958480236024578734817284),
      (90676209481757626554018479625960703887075328669398904422214036315898448741420849927689285095388728633571227328706797749025917639981691763098299995290302136490354609125188546885691426450338003923294528930825213507786340658116082537416217002033720576895842718513796802999746718689183322125092800505620569188139992133183261900808,
       116583858502560850609977886486530824432630338207138128215951039435911630694979144247007082002286307678038486397218247559313834613275655964895078798324417274690928755336456075214386860473990385325816976954702130666544987873716180617929890300074887371289358661298557461002417105570041734946280322597253848576442048342134290907149,
       12953830687346003677717695948966174356636002028008650355939384914304314113106246646816514055453236041765647644818539936016419744929643178577146039015974644246010329789410549565839618233192105242129126704529207581798062729822544758543870096413712723319525613078886444472235009255006326072392542673974954994529622339755226169357,
       38861269696116264373677915797241738448994371695359316114873742996103230823562567454749100478352493960818965213015894273718390520310359551768225486964643308786689953776466230486607382879023524059052882843042696952987623399614577208276937567072386148259063437087014115577401118738754848251295180844032179574100582857856440598530,
       25907525484354133995173811677149302358497025406927913949535883310091206335286296564249490056504609550131040173404703719680659950952762211738976295350086276582310479729898982005471704330149950817520965911291834018886009165876214862321043673196260741363267788680899807688925403464968221470430719451714566709411323987228390064137,
       12353653156064903182985528408482538693280742173495908656238939338480987390134614050651960675680093561322050185146943987002161006815510711559815709568270016201834311696407064552234044235650971496826285452019460394316925770680647722973660957881797053285723344337942939434823842336262941964230491434411871607922709090009090,
       160597632403982276638159535646203191323194173487215972289017991935237703510886411336987864716883148350426227323457929982048202168307726450623882125656958844768122507992391448697698058281124988288632135432978385913523421631272099328094455383793505238106422258161022154468977316230378073613054789500214843783355025105879048,
       12353770969637247169919035346438753161889124382723124115094959743784439257950766342553765976937472033977809459467659337402284715594931226003457934415263930479135436650051663237701874538282627172084957822849756708481581296972847992759821341452589895198159973831773175190873664722206189396696983311637123004157941478588425,
       111183066905596530999760536563500123663717460752830633987705903536679701664579592082157854549506798173978565571590327394678961204229155583839971167080721176439020060337636554456358830988824072533927217352421946160041469570735263388839675438654683048336182116583869414191268581219498394422802616801520778898015185202577423,
       185304809120840942781440340715194278728042523595485887737985215934412433515091020028949465800684088738230117047454827533629103769029846628111223063516977340425825293689703047629300442404348484414470804405732727181162975373867291646595066932110985861948853783142583483165056282608784860205058214563047134533895680768868352,
       90676209481757626554018479625960703887075328669398904422214036315898448741420849927689285095388728633571227328706797749025917639981691763098299995290302136490354609125188546885691426450338003923294528930825213507786340658116082537416217002033720576895842718513796802999746718689183322125092800505620569188139992133183278678024,
       168398872410203618138822911461789474806810830585576884277149465742073593943304109290790610304866009133174435290296735594531952975673700417295175989191663410137742598571992473996664393166375518077746537837390477572332691650797257083742778687837444197484598726659712343551662536314723112000449713945807596185492055896843268128772,
       74121954279935296576295332538636287131370127217077960657199062643707876182890980975578700493045116684340652837142835258399867933443260843528402629215679142735025772287325085274808334428281978635328617378536805542695916184983521979065655096743077901973519060981173600022241311928263099954883128057271008498634710114631689),
      (38861269696033794830341865844343347591917837578921322492204231298378087451350337451114480755848710000107431062452252775751789600468819443667235504861537488790735086631742983980713159039203368838021943180329098149253699475614584159730304499557921205499860979425547069836078211600097218494415904785023885173214360662448190521353,
       142491223389317924629411875659430772144072640589011324595999332635024983921444905303195036936827394652105657395462945710936922715112994588576619391552053783423604612919276043204122828250813393831049956526539281869946360992384917706651526139032516137263647524056205309785234069754436011020843681504974220388828664082621212393478,
       25907562545254694943052276341158397344979304750075759572717736241873452250540707137540742728281140084621389595137528973251502162420457844705078932691111547366260178179676447134547147417802054585235010617254721378102754556766072534168089496323368178825400827729869931220024618566235400920726372228617214783213506063803355234315,
       129537491531468140037893553525780739494802414782727143102159584045616134519906548835934371143512842595089632683772035273252223283479000261249432164747948669742742043909683824946027178229781054062562763464239645121724994087040193149096114455361957046901914898408783573609721014948713997395804612225793963148563136325597556375565,
       25907599606320195224785443367887127206746359673981669903073540419953380070103507685691556437903632991685381883939551639457668771979678726357632281167577726009045259228964677787756870597004888280057311639599694207482121467034082305776798730672141392849760719100263141520401336926889415685509695236529219201752232554798238400525,
       185304891590440456741857574072334464664882880427896200675673141727847851916411306489157844157338798528034560152596748014527601709466113081085105386043917223029148002652326654775249280514741271042770554701164919325383107666134221949627992327930654243747781590255341731555984600542100407643418092331212596726814246768214029,
       24707388781572022048506641170393806952811961932699525081045597560196918667851264636124036434615528696052437619908851861971751570150246982022528915504286656182845957861754888753222230475201991311615291220628530684516501274899863928857297472881258342319087288961133568028262464997399700966600546615994106125813317495685130,
       49414706874760196203061865430314930803129412807478054892733206819209916519302286388482729233599716755192851687439587149213515831326988745622280951575122973284322485692031138209926822410969516211204684952283460750927742705552210183702957038664504695930520140559819213521166359909152586580956527039022816495504489368780816,
       185304832683631813519914530332787219995086690866526052910821855681397067576424632722191687102211471753426617278719795044819433311163723559016168088695498347061226561132488765443766824564694504332261400338589628950065579007692950014732008762133464390251293579567700308665047347204049886523347730201791586198207089546887176,
       172951226653171123192365106357072346375570681227876742843189724871239657368833391847773145581295226320914992104311640783016583158913011905857615210831427593786163615107041419209820579041547634097242469957085725370567742854096671392384513004376397458183149220730560179229448383141513607624188255149254095508837699957030916,
       38861269696033794830341865844343347591917837578921322492204231298378087451350337451114480755848710000107431062452252775751789600468819443667235504861537488790735086631742983980713159039203368838021943180329098149253699475614584159730304499557921205499860979425547069836078211600097218494415904785023885173214360662448189472777,
       168398748873719183959144379671542578550069595858776236223838579311700565768493663377486586082644452657308302028486574615703216095250988320658388162197829463038935936989621968476236935102757019125136062764479342164465763509588027892527788780700612585487963736244209896433482734983040794260774333668985810569029939596462542290947,
       61768301123949042617971439831281008158671327812979807528037092567429020837519560741718868846650774671616111470243984341892718620280880936120420870671887589787764567877549318432084846977730170739740209816965611565939069739413547174899373860573012388774727579577955642703745666361953561390634359415701469448731018603266055),
      (155445004662015960378047776105526348324475880453594612490104307313579737650605620451394652890602785084653672692958262132750063986301863316595491737232898723408912501433548937620728663135180647046995433640337960360751033100029060065080148844960839571978762059150798970572301937589062362675138384298928464977864770809573443371014,
       155445078783970240144810706728062283669393498276818591545611057668114674922489425755176106849752996100897993506415805038644313230583255951327863360132800137750634675099905827256152088434171036772600981111165435133513897997004952779464778890998006527118732554545540786586337429435495996698533767706075206973097874118909819355151,
       77722477623778247140783400674479214064221396585713469515146858617344227800622664505217728355952583458316380062073372646614751401407305465165129943833039445224080876410522722314208495688825028068759601938872765039970360166785626689839255225081408979251736130463999747732410048881279649789760458413855747190978492555037438377992,
       181352530146240499225672778829457692661109573846219042242143145981692095680012110950324115149311618945966764394329821144703054806846564890275760046333273769617483784241763994801700080681591956020789808474148768605722415112905773280236600282924355516801704824263799117985305353171518736572317536932191047903142126997725732929539,
       35344186306257722591619461449101494529111667022380746340009020893385850293359257501269327902857346199654668046563778184842529229551039131209974199457949458298009447959719667795341764106256419183080208619641539395173616256619564984265865979509434587958405722914386991043243721057820194692397705410477156820009877509,
       111183066905506646353732486402503344687112969828829864229168826104377861380105365244742118776629150413636526167414557871595264521266944784332053829182362197768883693798175705863513765226092098980485566720619195180689279443768882234605983611284377090230883470156530431731404600610695599006865777059402960742599459717775366,
       98829237029071991554678352206627956654623126839387764469118755468288653502434017553778562463403691087602068210048016173832697247948191223159889442648635705017082073001958731719286958324604297471303877247139351621055165068360351414960950889635790407968992319434686288259843571417313703962494695251400629592923772840574988,
       24707353437486836201061554595139190873658825964891278159628462178229446006100285280700526899015222581052914220919938128569223659158801741871782693691460297208477178104263537756268398903088854045255651784369773895768119069079312892742755959028331437059418853752951647273246570449752651402592869178347543256230918652690436,
       111183019780194558675572016091479268412851382017590133532305082376274769330585237925743968022107608748589542141805258184544523134226138542442396373073737804716660309608824033500554688454974631833671675838373537828863907249882145962525328798603207507381346308965856591696660843019134363806791726414889889861222175952863237,
       101120238836168769174619611258656006601342439115514725692966918347902239476715235262711268785864443039703398158675692220458294467023030508261839288784554673892177655198342690911881233187736730866757155172700004615621395558177144636913193690107557789980769692249764511310583966703845978878836555574855611711490,
       155445004662015960378047776105526348324475880453594612490104307313579737650605620451394652890602785084653672692958262132750063986301863316595491737232898723408912501433548937620728663135180647046995433640337960360751033100029060065080148844960839571978762059150798970572301937589062362675138384298928464977864770809573442322438,
       12953880101958627566555897372399030617595585990119790745710083249577005974392186866997865765137393290503719403053340978261917821915268696145301248728113358284715773493919925610148720406260114512213822602488866341946898177547083260456766559403376976703138051502654609957164711857396447265473361675446210014165914650222097596427,
       148243896778553806933009296905259218679412547528334416700073803900288120813614663160713929111043628983505297294836694322992187650264360352152704468753570880458610984801069158531518221519676494202740559285055028718471415584438619092051891580945435842602266465359324493190644478999931349221977483442348399538968374441672713),
      (12953781272780505303207628927821587667655551031229766841077889098515161062178634410187594896540752361375495324484698547127034337577517404819938422306643931112521170672529822652527433786435241322015774405962776631176282853449769251672163455942333530571700604107279178117687634299083930512209627358204423530398629302978143584260,
       181352505439016656706616094665163795773424339099023871055689318541862718776796687321051219219457797915316186154787434369727141297997735211824308558634902496469145278237400588121125723983369301410793635821973259197091418038083855738004554222896012600009916811947678408992438580608905125684072806065365294936981284152174365900807,
       155445041723069678994691732246845745631181779041350354339582812352718619972420015022183961557699817850314460941659098712647588745744828477183919164731365444239898570024364567321464046785535812432077792599063648020630758418142194676952619206444315725399320541039511125316484351459902968391933336464842950878849809646165347532809,
       103630052522603628481811042713281061858851527656574587228260853957142113623848896586311657415139898169494154921456688431558654157584877435903435076260693146636378823525087707629806934079936712927940921895921478732417218247328650842986187615967390710993168739547894867237095084808894428480477865277088714101016499868706470363148,
       77722662928540242501104772560792908920323425992833908198331827806011286722240979793233157255211167629564738248497633212639959608285595584690226303269173774567682109973215067407565387532322295967068599521717764422962395346171915358442271812801647967164883782385154403227800468164952120836200004103099619499309593612499119243277,
       98829343061383727114629216365913540780046105872513479709780104541967015313285557463862024523378110644986250292221966391201125308640956541169588196055411284351628297964855637247001419383784568452831106249610737996699777792520507657795313049910115313994835829106100336420866221716283404053638222047952336625149674824663055,
       111182960873352208868076564350485297701447144671605235474057538074218801196848600269335035396565680678578962749803049518615884116731339914816228914029628360814848911942004987196550826025480913302039288730656335393521470710618051013980407068764415960183392676678479966889198084622574412029691119087144057481443655513276432,
       98829390186830641756474218882340651000937799594859808464930646032766281369820189731476747479139738687837206148571064923794629422698765937352088990990840458874368999753858434407954348388769096364997516776858643256862961547883804509169843702528433878217280204996574428270233927861206671069881311950504412017896436193558542,
       160597585278591540046075048342692902589745993415678098154725209162005762735745705592309781320199824645675057946439180294182620094172389024811697458614982351321842877442147235184594715279939258695937520465678560613531693207749736896764518644328095057573552790370985340724036316323975947976014696196949645059351308944801807,
       49414706874748960567393514940510083391721121909752135826380419222952337402111363820299406838755807043492747872705574205117284114090076117345241733719630300569177212148032401505302584526987893466920383540640390105799917350278873970208294844909628751221575744885225839115382486993642931764435563072321004226626092491866128,
       12953781272780505303207628927821587667655551031229766841077889098515161062178634410187594896540752361375495324484698547127034337577517404819938422306643931112521170672529822652527433786435241322015774405962776631176282853449769251672163455942333530571700604107279178117687634299083930512209627358204423530398629302978142535684,
       181352431317038814104040268638196182750285981284784141812480074370319206108631886039864482735977040850327717310670753628642526965994472490298537201423932953953404998521925812576072453584006854589047700771669529010913238374275527163312077519856085734303938995559503169181808601485498336117876518858741600146452912247343295758351,
       172951191308939874563410684083364174911998521116431927236317531533116873051746448327231900742021740963745592541927591921003706918244482466379307847080492947089660156737752905435949337744903570074110021748245298149943344083422216380107786549766197278320874551591560636659514614150022163340539221568482437616626220666978314),
      (207260030923252976949676595207345435541045120196566978167580751282283789164594857493114031147673538661002752853656061364053987824227716585193566530780465847331293132534399380589376372926028962435877809447637884537038674032232526618735504613298218593581595589545960728840203929653393608309296684365911195545150741316064684015630,
       25907500777130291464881556134960034520496266145163670281154882785796066282149153094237426824679806793246081182766964471809524696395515394902194243276626814627510511368384983127602111951834483649876449431137941438724239530229232917498219517471640112507878486339113628281293984296114794864788290043085897277168766009106694668304,
       51815063322420330616710932931794438528130144584362689453328572685752601946538956989195084626344683217449727058898961649761536060745088617896126223647290772824629432257512224807903718430568737436993274617820790788597677358140331298512334947822579251614475538558598419864668776229010740399738544623848023407866791609490069258243,
       207259932094157324353255586865645840899889396113146826912327180141489724221752657184388783195360932970617994868500888946378318582122914607288494340002359051610400452255146661853659191799726723958522262566504118020368965882731226143578898945862067379714302663367465167196701644872258687360534004810532765919316663450300294627338,
       90676246542811345339196081439770143345388972585835666277908796594487497959725041341463905384858749950675719381272549517173109769026299665486518264214506514969950791978289157615476659205624277808951958776313481541583713323383408442560420082748275001132859880469945769075782470857792717561020667885889437226026335425056170049543,
       12353676718743418079100671575453604339326211492530307599994184247113852947729011143769809839629030600091566107564471408173312620900668439249816311069051166612619601267973650101559926385713438699709171406933179502049005746089524176754756722928517451076901017947600764070100044379472593129547778021856296039677449194176512,
       49414671530764894851633552478887559270417834153635858722117334919404048640773460948452328895056305400401887903729506588891540076094180733470813176986850080276695031327335880691174889751614369110176210931963620836516999139811021242014357608188507728193240972691858542932748110319329482696453772918323904074602769342791686,
       197658556527698554666396859119331959289989192796182649928352250406716532901948655109884153573866716452732031812609990837194359092973720008689365317182359012760897653849335993774844172868561493853909087809308899298074525268200071431054434400537084306508421437940152855054014506773138143483772966006259107542042862625488899,
       12353759188253047339914526599492654423893322180756527664497630391906573355965949713508611722191363898063648030008823760356126522890753022537331042512541110407336214734335125508078154278119667990026798799086736606006220150625972633650617808371224592942564038926226251331135540041883963539715741267069752845191075364601866,
       86475725249572543735499169407252246552081546601071278595495213855359911605986143599162493245678634782999521448006480168120150603494699115832178740397568553243690584308252479172488153727120858716382389101323243632712743331197997421081039599859687139261034054069430316492739974751960733102020863752377443981060434617696265,
       207260030923252976949676595207345435541045120196566978167580751282283789164594857493114031147673538661002752853656061364053987824227716585193566530780465847331293132534399380589376372926028962435877809447637884537038674032232526618735504613298218593581595589545960728840203929653393608309296684365911195545150741316064700792846,
       181352604268206560488991349670535858775000313326381016493036363432780448945438936483793474731558454598232852349093518641636936792215775054422107650240796970867936331243935025854795108575721116079403339565864427403444333162572565282165633671656186279398077848720308133056592904839525528114867392425090510207679324431021071400973,
       37061089062971483923827029895870761391210012281103492460837587663515909575996274314382274625168603218016694099886358941262917838837530222601903614049091090271015337529243680897933697255087210446977471184705353662544741807745778778599345517876350553041829027568112680728233696606357993453832595647388785890533513641328641),
      (116583833795313445457348634578549471184791988286019743693565163203324624335685439612015804765602453433812989147273253763479371524916608108057923356185411524784372380304829196141209217466478627417021170542502126965329824363526282773338344415317430557103167521135444176109510977963456882534380563899793738797288288143291634941956,
       155444942893832650091234058973010005352353888984436231457494268530449932879874205290096817817464117856571925887503658051783164644439316241597885357847943788523044059214355334983768352257290447003682990519073347298219015521218027964571795752941884896064194555343449193161399421896016744662264381127228109841219393935515026718721,
       168398798288367151899461682261526430082648451073622052366127960697369334316199357124455501418343318695482485666676197090379652648058263811999164749577917077997051642431026189788230786636141982492929742057611294155846095552746797215601781941912396926565791049177040627202009149284445881329094037455839868315461610154764947947521,
       25907636667232537556863695176173087522066202379785098870184803988741009573678136187221808882507942878435684045810255853063162567547492555216245981462994350234868497107249578389693625670449550620849770230748333775722213233121600012397406469041081111533309195182140206942887848673525181359870955355244796700697087623234251128847,
       129537454470437984077293490040188169227809607339552073775841827881283315722413069538656757697571668997167946378327537662679412894211710813867118300960552500411424021446767482352780961303704108907807088923075307552304736955409136307973854770626194774690165166080336201070728273921433395478797900079985117403318728416710794149902,
       12353770969749603055138385209604329172473632281992476952736662048099325939925288969700366423150346557768972844415186440592503015654343687071143628980142317336475925726764344818006834182828173095711011260894035299792500654652590073561853134904867000746793222794434053839747800397971914198510805496616271885866335753732106,
       98829331280033234202344661223660202538523672144929006060084418123143737550297524297337066582617021812345855322977653900853621010129171153101666214599112224564881682493391433588103451504518967868346876432353332237522183639579768290702237923243593786531337929718902431107144318318248819714256501923934346400202424202559488,
       197658556527855852772836977692626909139915982803210506966086897903958208935151979408422812200281910892156358602958209608513073603258048021364322305723843019460156791479362755376637827941093416401322907555933243907445860771464623066336195078249815490717038083053236377654432773487966049091005359807540979819442806793961480,
       49414789344460830359454923269149807441143075791998019920200120759477246173099337189835412036661006976518743046417692177926919460670675865548183436996150388080458422716023031318935113669117990174640213109285569692447997454241829760725729572135207291400491442993611189390842903183492239619787360972191673479637679131852813,
       86475607435842901588550021568561158771885334337011079687472132218985387104517406530746601231342275921908397200896950087534221581579875215775571769051138121661494560429000735637312084605844484821844902220475099530259195510157749928670450671598200912382564367853944656653002593108442508597035279570669770074219206716424194,
       116583833795313445457348634578549471184791988286019743693565163203324624335685439612015804765602453433812989147273253763479371524916608108057923356185411524784372380304829196141209217466478627417021170542502126965329824363526282773338344415317430557103167521135444176109510977963456882534380563899793738797288288143291633893380,
       51815162151515983325487740772104227872825460849433904617579489974400095706014221640373957715715416100119045214716922649014725606218871337560408843798152195351575904040134488887169592781814353070321862322095441768765577121469297388259719220511870113961713267703911136698688749823017894372276003592124972375545329907217774673933,
       24707318093356708014529640113471345317929207115658065917680874554827420462745204935139104236542435271745941092968693276740827350519550668431823944513355276271568905155065562515269638131989955256050007424158883316103603032968511889300387076974567546421985827243818834188591215659916318716486949454042426942940982463692800),
      (103630151351817094897758790456625672484871069400924261659807072819614971150844502990993784863458173845226179790583312208481411161570552711162149871401230899990453607913501562462688000590408568544579754814217366936249804114307147381437997176538143776118643861774916322692667890733082914565509091312904717880267589558650077708296,
       38861294403399013611493122301221479255775369102357625337023050174906003659812077037075514903200063239713092269408530159845693001602216576587696920427106536522138347132742250225693135313453181445172595012131942755803666162010411289899190276618315236532566774400260794816875856363492473329721341895057235622341290437529459228678,
       86475642779939323125238940086601837469346755210896442027994206386330305427898517341116276289568592650495778978418118237391527684412378615398204331262844601205274762735972016894487027180084341493061022419640371542128908265745706529891188026350673355055660152253772718872002495102249180987974893560472140897833823530647566,
       155445091137599833317722708816668470803075640461970882528457861170255510822831567703239059772137212111086398561748081344536490171603017138091768947034281517167074122453285531386094278872636584761649373012809984254183011684246260251288500774867836205276245678064263749360718697244706458871721746922717398388390702827645116088328,
       77722564099232525225034605272027823248183557658953752804483157817890822376469582451680384035676175439866439046423300352637183696082662673559179387282723094621458182842282584408081782285528729352745828333468665488446178591069380816404654778195913025791361361611725669631394412050072577552203472382114610449917494270512194387979,
       160597608841247583778004524966533839481494904052832896074706068046062898287035197770470976905714144427074182735689276844232269119244038581648710329273324900394321914400358378422093002597224437364916842603372697789527133694852694854081587632964900032520577821753138646802957019883956127474159932597226533342250959204515844,
       111183007998675531967603694370148421124937941933487545448770454978752468580720354373889074804352569680331682387108512621451058839265867404575208222308627156315960796083823352342752234805047492713871204187161820702159858108622930574673561503114201232036050973306465832524916230639656850771901017345880787742004925952950274,
       168533806399067243826697955222852669681181604049890378876468971116686884793163599189748230980479060885992951184367154311911929951431427843797820846977105003490772885504509169039301083321783881167710572355725162718394784032136266953276531891701889390761925189944758631844119280688912811905597596949975764303886,
       98829319498604092097544004500978194078354573628030671960165510308054795364841123001004997736743304180793486072099243582716532834748835679491007466689940913381088341674063700149074983339207702942387650715122644229590658130950181227778085344352965642900312156021241117981572409766156865911680061112614140900484435802062859,
       37061041937457155800139899229263310362768236774471603879123056362445435710338007532521223181231578949969467964460111435042596535440618200773209374718404955356314286997185525891945421020779726902420727250079837498950235373753076905771565111369313700144027981189228692707487145463732790945149527150455366712746562141814795,
       103630151351817094897758790456625672484871069400924261659807072819614971150844502990993784863458173845226179790583312208481411161570552711162149871401230899990453607913501562462688000590408568544579754814217366936249804114307147381437997176538143776118643861774916322692667890733082914565509091312904717880267589558650076659720,
       207259932094039510634849139875293392263249431738250387430829552523030996155468193077951843586594474756823674463517585283635555492119313807963048033218791930858977700407221749977197781345076526404171271312714060517787924029644160633765452225960687137658154792195242430932966654746217713559963111207465474358758578697484441223179,
       111183055124189860016285242971073202733875999929365312409895545638614963406056100526229284694133595592585045726342226134803001388301520785520670461520727912758611722736175768873616931781412462985117028276538999175249333323356197906162148610095202359406684860462157335859727418786817616864846559265058746174667094442901515),
      (194306286711608660199694334909858700033667072201002801105006861060705521265272560934281889083557938181836919177517735292290474720475684090018438791003978398360281400005371757576075072055193130123305075445736891551171468473807164774805855388844404050507888852629007459340907190364161862934136838408784603412425843860305529012240,
       12953880101982190200128604412266733338592086502870535412722206868147799923052277468014799501244195266412569957890715834856965695207673481970750661933395796491359314227701865394323470923599350023861757470435494088951301543914086161051639528571881368658361763158690422605562859354324255665498828827422318980535905304664624594951,
       12953904809312064839915995808699105482891151747305361979107108759503046609975998387720375754735556395368220856288730541121962683426661609834673411584174485732254822298559839925989539238756817936927292497670469277009765703937248399341268205878305739571121864378192211672889647584622495465131829314731616564767200901341445619719,
       160597655966672027180658054062763903088993070092474957608293854301443723288127963029502072097869281425429286264374724937206850512009428174268770521926907845590170204985314092235310126116206778062915523002417236960814067190212189673719149202470818261105333911336185446472794186551048722757167814050728341323844021896871939,
       77722539391985120173525656490660139161441447698494170574093385949043258775770391609576347745832683944622542771459529480889734494226905102053550500787983600897676055044709322590339579703357972842442692707126241065133329826743697522591488934241024732383680059041992500016439783520476925994482191965690507637054524995221428633613,
       160597491027551648409479262891822939602458991693176994637269460605866862961235046572082175866363724589307964191864367025079160303456426240502681049583851225508511530621419641615835255965318335950134714083948278785788576972193885077509061687384898573671521521864073519642328702261521785362924601385613284127089617465770000,
       12353664937494045384221969996592009526176863783231205402223399407472741543495538368603004365460194233509292528888102227548362202239166258092348586748334912971203734580712884509122651567856509877191252162853452115865223993060844613713710741157822344494018475810495568159426238319252965690501381602894455715829953881702410,
       12353712062772426166092587315712487342671335707748593258514543494367118159524754536027344123870928316859072262225557205636618110894858557947541002538167025218359378275717613687657804456585070655850904335771651944998976267303216710547381444529597113785319379893141473593867620448467716459546860784712354013748415458967567,
       179769431352341880539474200873678058274189442348003840959450132324831518874623409503404266580305170189849917680495027900900383682411407351152456731157016185527524881757403081037653383041616493289051057758331209815917825668703552224255660411335376701303176272509470271245525629728646440607995230157931711299596,
       172951179527746679757566359920044311857009560727903169654651520097801808247487792761025501310153804753650669510394773621480565208121799233759422171894651397162266950984848746682520755436639164687094711359494834279547590234023926974269200772943902589704635089955827590511917223343477055636401021703457314160559655196033032,
       194306286711608660199694334909858700033667072201002801105006861060705521265272560934281889083557938181836919177517735292290474720475684090018438791003978398360281400005371757576075072055193130123305075445736891551171468473807164774805855388844404050507888852629007459340907190364161862934136838408784603412425843860305527963664,
       155444967601103617854964725153965500630104525097925724725998454924445214278622357972285862792478894591462798135984275810112477046270092114230471560721012510651843297122665045903936420105639104961157582068045789976125482550563252981889393902068026522052317068863933652957329658894976249125080457363020515798284082410142730027022,
       123536602247931791885785528190278863410963801164123665928151562635494521718078579586602820828049909615689721010230970489382489771422852359296610145971373916927651300653885911902735482827224363932343724201772147000879127934360941878030473958699541997087003457678965656967499891057236781322172416976385686960510593962868747),
      (103630015461726630122562903141936819875667163900461479597586017133253042266698382018323194635939323453848499809537386128676491364369902351895281095139220202851298527644598891438230386088973678950766156492690645798148685499411610262212028737443873271768479343225330538585538438295447505780476109971215819071733800459674806386688,
       168398748873789872151987399473877724479329740387433480354915807183630505962870146684868430773493314303141615510581877573105708318143876834053346908133656934556084396983790571264999661032349602099174526912052257348559228258584764975244748840343498147107263014700924390864891993950842636883104160148620084938500255453881493880835,
       77722613513986525454616432208119528781715851714718149762257080248546719155171499238192705750609019592056724564736913579478819470400150923038242851886844552835954795629159273939350311288765197297856918652847168331317822672633530627079105830357512305767310632773755264759471538256494265379319957709469049261723834690112671711234,
       194306299065367848419034992836018714467958041351940416570815604153230480411621789427016506240453758110414036145467981143723193282111287377384325855883670964812068739420261514358402317883659027621995892300405369596540380419522158105203084142574266981576365046711563959310570043601573849547396855658168424441435027844670931599366,
       155445066430281740095841936563788212578826740475538986035233330549167414428610329813487844859753913905218788813628654446174291739767203099364051495036387596765258029060086307100213516863508916614826610391499727985220270126609144663293870669413015411479917296469186395027762949360543123942155830820001094403707143096405651882000,
       49414754000330702151492857081239347707005610685344529905702351609554658838455888157595419851380252010283382413350779657013852321106085637480591110764200655452421424923966455612690798488502764361007212557305089421112582194711654892811515236940645809338556128332889662924477880366198690084733544158937464926380246861611014,
       197658532964997568606096039190479653464649191184143597142897007219349157493764118996707466486710474546194250578932962915905034994417623519080401601699417356135972668711819593163568007245741782998072745487420161016790111104821191866214768747942520150139423444038611903517749916526469831144811309619241871829744499238633485,
       24707306311994979370140990490746509993275989404994906395467097101417133288259217171570144031946499242494380629017013262947239200605621438276683127890814320600284303954027159427763797495595880903243053928664107337557722270243599297481656258795564152285104229894125833359679829820235159868207689709673604686726537549971462,
       49414706874895023231036934504376736293694804099583507047996035019620274222385239184603576161440243707738349818635607612495504014346257256475732654931784210887185346233964297080674028447094933472682391654051763889020299343956621393670059172235472368073702389402451079294328286608217722780455610102890516859336214445031432,
       123536614029282284969511501357076295151567190433737654932072363595135813172591468152722665360710532828816574008827373054816397028606377826534550077620859210608955909894001319210606955325414079810088676285428012482006480841144432343350380466204761122946627758447838795849670864580363907669842314305793938611831165957439502,
       103630015461726630122562903141936819875667163900461479597586017133253042266698382018323194635939323453848499809537386128676491364369902351895281095139220202851298527644598891438230386088973678950766156492690645798148685499411610262212028737443873271768479343225330538585538438295447505780476109971215819071733800459674805338112,
       197658580090478189822778312543066600440817270528855537301753520527694052239862783944197350565928425489182366740805717643910070960563035121206207446080052316984879473508454603319800286062406568495996377699105377806873105936112866465585383151228407668255669816333978433766946562459318166848537702649769012332995758623031306,
       106032401620313129734164031338671965315805757085500866115175035271537982724844318541308268606312438147901907573102085064946654261820561578649630385486745626850367829383718589821273711269785844441739123092261446474540139658469352214541477549247494317313363760364643178030955193342474834264360427040179447312877092867),
      (181352517792728719625104774389669326818271942374800469971432191950675406358518064138698927387361653256110548309403620727150166733216503590296757432961127253856603563349180321672241396386489018286298785564086590584357284317253757014355420767531267427501165425684927647709964194598394374344500322645423168363675024865587384811534,
       25907624313673632599265694919381272522576004258201162507725371059417477529350322337335779030347342983196852474265506529478838015657491444834679481242234066772127069589806894789687368528222869651255851298729600316332501063275246907526498596833564130401816363446260189327457072972744606716319372400075479941663837737090310733827,
       51815162151657359632524534285273235969774678404070308398941782144993447118944604654211967993753450439353712877687855404022767373217021069771793346974168401049551804699891123499668887712644708036970184005635377793204749899582666439742848604434795464393459324748770471850915681111420028191029813855379284349307503879335180238858,
       38861343817999856071189251069388671475786165856784468889237494437417386903649114080603990895935752405041311752735824702996924834818326403454070038123497107584556344042226773037597914764152614832113846668082229537378855557669479637976328665680258284582863301816587289509053356092178882284927741623734155314451448674787763683338,
       155444992308468836681058342127690401740840624326863897096252953793551080800662340407974207033797953464616465883846116255722942117463383834229538272570868901127444232939689402776097053684117186726080073458213170888075377345007765984555073937110300778915911484002416353557431926820302177136704237327681994670478877442743597006856,
       160597620622598076840300213583908927759037940306480057793032491563482604656006623279237455022770728415135011981617841481187756271490148781839784122771641866530417104566745786095818398550215458278960111201096319056422818537230086139200774488525291026083724362594551495489758289460256120922710373874161080697232430141014025,
       49414742218912795478773813295869584886066092214621371619693724993242982881114499012766677879454794915849950352165166499032350150832861136425438819646501417336531508052844268843468147402263508262535314083057004010077617181477214782645004683521988079152137932984379053701264592309727470601454606104106883524548313077514243,
       197658509402397702634619825370043620741761336407008145733657730181567640276828448166973011730441362177354259383557496431939654663387466035961996765313485744971006503319794005234360598680027164138332780414378019884032040097763329589741805377253798290500712017826087661209645544262127541009798459875726853522663809320222722,
       111182890185114423509187564797497909053545854922506163881900950593084085206972485306969224666129530576456610905030569112640214519406521319180790235007475316596606553932779461553796074279977620303782563911755210830925115572716581941204959536555600342808870233313942732538431473188356393251840634573368931459100523127373837,
       135890243622533846153401092396853980639251561636199211327825944839875434893662540883394836788806790588789832175868276170697057928649641384702075749441859897382245624582455208872994396555630655466577773506063744036910733812588403644858837635666485508056761305839462522750553060942816067599630595424951169783091040964575240,
       181352517792728719625104774389669326818271942374800469971432191950675406358518064138698927387361653256110548309403620727150166733216503590296757432961127253856603563349180321672241396386489018286298785564086590584357284317253757014355420767531267427501165425684927647709964194598394374344500322645423168363675024865587383762958,
       74121918935827639500373838177476857442236828028067765541365962591348156207320890224592782778913784792709082468454344147501713663038896812009745427562763371942569840391478005832724723375530314823507169840837448196614788719155920294934446503268875318611555057942580491433101082262083637020735795873939047111288273866063876,
       188501798893892310925783865999587517872954973492830182064527103155463815976938987896345684537492473717963100183254304110872373494526645948105084643681912560163941947121817803194422931766863239734644240280805949481874116037979632397405801308914336101586013122984936219591333318825986118482997056221469340219794784261),
      (51815063322314298226326287615628105099609953085953990491036033844005317659076766884953460570016099711050026886517002956026894584084764986764715294444738680138519213029507321982391724822067562007876785702090320857659549019523444189883765693286275425377056577749511336109863999564932484524691219892296760788478570972698782990338,
       168398699459153685584634162639152110827945295906790701404295244608851370057285703484224047594081322394645033906246610977961065489569901816747219909101844645169387030972454149849446474544706949449889362740931099517606152498301562293571863255975967109125177232258040003849676281170927349373973683578577583434178126618999432151045,
       51815162151622015614752072246581038726582809902779258334770439172513993041339030221857492814158094643721508833452566554784746805219738671533012201938430843406828538868128597295791433095022356756229486942822156739697060148717410169733212081532569030829298266613984092420238153763357663262549037860253683643794256923903553175555,
       103629966047055099537437504290888146501817051151684805139936277437521811635107670315778494498523525616929742761176420096123736909198521167416416047079980305641830824514710794073929585523359749829010668190167656241921217599459755488847288345613359213063243310040429277543600515932717289870666260969873351247123538178839599382539,
       155444955247379773630925365080667640866068149660922722521856970476009742575270512524764059653885517127346806404363913351890956900009931294285119988690173043592822404432754853062247468336523217105610507189668671059432891971357961772291585816287586714395760219492126706820977082118617252057840682079802797895834393606920106672137,
       111182890185091952355716708421383007383080581679765624534525131231908464719427659105924922179667249234479649498824902173257383033209917781728691694109006198439320484750021804740000616354546399034676558205050576959324561585134273983139800761108115592799856365893105640204008307912382857574998703902991572256591814473023493,
       197658509402375231577584896921199314160281484661583779581297204847697998361090464903506527343012520954056316591538643656841829035058093626780804146586158882233029522176249147376873588575195348686723732584494920888825718321109958603946588404179018325932571989589490365543343858768490699318811841668995296397286378246766594,
       197658509402319053592114939014414250948151878684380285178269261919755998181845957059777559164157872796596524005622438879796153039688459997655424479989535506059453826078534037873847013724898836379804432734587390051364018566081484008587948180437439156192274414164642109371339569038644195307998205299958512739262715126611974,
       160597667748033755857191941463671988378686565426477315619717932937411334543832722635110085728158421669861264363963620133872529876578855356133190497649565386518077009251646634566753394308210173415027909103761372852232090335498625962766400326062168762182877263894023628588754058814651162132014348332859915132295846213713924,
       185304950497305277788544468577525526204268206278748380979220662511115380110261129273612989037949522368837879909552403825198916615701880331066160650001408690124397155346385782964603872655226685004220368690625616295669927007744601113988320250871462748979575624851747515458233600154454120713271499794033707498486985542074370,
       51815063322314298226326287615628105099609953085953990491036033844005317659076766884953460570016099711050026886517002956026894584084764986764715294444738680138519213029507321982391724822067562007876785702090320857659549019523444189883765693286275425377056577749511336109863999564932484524691219892296760788478570972698781941762,
       38861417939848103728456906541542130875393314265063613223001861927409781220172823733490302717000402114286270077981270289097783353853541734265204943469270657216797213090018228626948730591845395418310159182628725815331288944596656398000723159521916039606187669034424170998927013153713743439137764587366232603494014658453923954699,
       148244026373521586171313931424185946025824522746512908045334294428966081893619692295231529564170390891326546035142351627485979443537759707114824987199860368014992688971654942498958563952623574125479873121958658041002758871589990565137065854258346083246864545631143939368487120218483404432459070396643327240816865423917061),
      (129537615067964355725363361202807950735565462494396053904896108555541165219695822197636136793493962763871920331118282063404198683592679798313538898238921205227036145965219680383685545665681823588247484091306165659177694900929204195480217568291664947850163372617299362604391836723121274848468549956509508942814120295964291891200,
       181352554853664624669404743597410255125380389264728411552287282665864380445457949180371938446013651827726539153809273373924045623988987479178198388924437108003898208888865361268151293550468834904323909114020916592258138911722047904977264691679712279512382768705489202111246675396951064303008254644945612155558279150046718984192,
       155444979954756773863689922669290753304673809338227522319984533424462157014861989532826989614530740849870748260986130533920063892184000406068936081279140118324577733291512856850970041330205440947979543957903883218707222752392106765786942118837671390580101525983653109780503700079898731620094010322863122989373531002916048994304,
       90676308310923967590465067366553572655961893391747357692042678872730309082422954540480629625783438509723409802466095557331710348415639788854745094986301357884439665402225558360155095404838909227021294572102507877992665797201154088668982824106394814748611146272800206463995133146950516587814682271523270651945779621477623005196,
       64768807533923271059656399715958885548966511653241112783804601270967345969272264281917791977859905278889749082038659788061462932963807332952807688880034059105010140532770191840958826056147482156685399570009476479493450403697140581796271634984092795392001160175349571747007613749180734349998583271238488085851963689906854690821,
       197658556527844617212174342111538280676023389625666310209323454264932381246042885225926867629583125464334024160927919730670024135779762774004044016580312386496223745482325719901392990169726247131830516352668997722208406798279508351855445704690288600950979944764905632068614792514292015216771212500566933223612453181456389,
       111182878403786401632507735304480518734206561045334616454562347778304702585657009186651755529239122270101082425809506628770097478675503030035447751240808758654043297191489746678107837114057491736844300032552625934614189133186234089244492807538940703300833510065458606744626087360342562146870716838801686200976811913904128,
       98829378405423970697993363661908699144499824155227630547867334464942619067603926253801109650637828371027464796645454800226615803956716296178707038087135556378498706940439076257805552034971734017942591235818540971400967537311257832928180657397771078614079897903375281890044588307523181160850080557814187725682839241359362,
       185304809120964534152316805406019104038592855287600334162490181364354837432307703528643951497873473200656480008995625976101406109076424863612741934737902720301230538761404255093156931413785730020259634866782504612867182773017742488390024504791112027732889253728877922105853800879286687919449716598496799773287395448848392,
       37060959467891348725297289730281935869196574580557041397656304896442315916506418427449397030460687754241528372134539161835216246111817352267783890206466208324527107797422061948338815866695300442927405523043994020603413781795866131597127334897589653595804589471871369664527644377099102009739650555735851920928324382097412,
       129537615067964355725363361202807950735565462494396053904896108555541165219695822197636136793493962763871920331118282063404198683592679798313538898238921205227036145965219680383685545665681823588247484091306165659177694900929204195480217568291664947850163372617299362604391836723121274848468549956509508942814120295964290842624,
       90676258896440938680641997078089700270127622693747223984379741747100459808996810038741271975659659676315997395083443856993533644566777678990923248858814275912386899658372877158717087777592018387417301980925912324586651023717111985938518355384303918636152578773231858300850719489235626785251633831514348912702804144121774604295,
       24707435907041407693811070245600834405242529003151811236823532472045406037256937368370612290906981917195377999620244516787752262415699274250692376736585786640930645583238830446648913357762922136796550443061249704555395752399112390279471614838190342363662924315074859272210613529033422763289824549800745465140770125119491),
      (116583784380653696189009369587996458026606852447363389680287902227202029271627287423256818320048900462278611296331374862350083344034569272114713531167447533128163023505780776321314678393289706589606189242328503456891253507641648032430740559387161467375122651984095079845923634605211831304350407094612106720047909460739475111947,
       160597667748112404835406403356661179285762662632052693947059690640610964325137699274139699450273304807936685164147145897963098257409477768852660486541261259298944945998175135302981840834046029724573604348723424526505236941592404761263121026570461541972386645113001092942911554201512687541219287293666285753007690960863238,
       103630138998234627036934391522958824048594995320386299494213901126993474511803995185351376660918773910873018962520662755381747035242102322807545771981974189019381699147207711945362106012304441231264401795833551834406343602419545270758086431204512523775935466046665905157995315201907803571666491207597015162365438176232492498949,
       64768856948630145808616742092645879469925614831208664059677249764433874865665599591339269263159824872448282046400155475922220111593071142369501986785401457817123611979620373487296927544091365857725629562910459875224216546362128361429489904929631252341008353604565014714091107193484534300235487935281246790102774807518255251456,
       181352456024404032930133767745943637332679372268893107757750182507606313181395817014041781707566043189639302218852088200408430816273918079841175792867812409323691932862468145963063743656210992431020979620396354026038623371819724912912949744215740496209683907251361798865910931881852603515010706228878910465152393747209576775689,
       185304985841334285757670539714445541237440012768938849375523134909916753723627580793798940190613604453090738505447961186386121139309763961284116161879349871964966528018874227172713205989438209090213513837665510719453707432669284693885007406565663017891182231093653266295165555063874067439980867399507261190302646989225985,
       179769345631530681326414545008217974170431459594377443514632791828601333637083754249692720861439884006831434349199775091792113703700751665528855364099708085407234107861281542886148323548035283510741634192781805062076546575099192569572744638844040763689529267126298125612079242307320204266004936804570029359113,
       160597502809025732874796827696078427673648130279681840230132082124474071417844300265960563221805085687004926336569842482501244011375342088528172182222845911985398717456118021027774720237835367018205464486295592257786888292704981442756974355053626068132392196182549976583997329875220460270131939411874759429779018298163210,
       98829343061462376189279381374642898273176954831845097564023176775180018865064381036327903349353162974475394657555842008207214730385655273441826016070262993521830455184986488289809951558233757215965798491782888906398390608900089149565552050483802104295369603987013217991139036006993414061292764897614604491111388143419402,
       49414683312115387903214226555316667969896050858056278243078989046978557791035229112349257204850455953702270163046230448008660975183791884956908584707864523951533513420363575855267217395643522771114351556342103774202944766538490137523621905271744794506478239107834138465552921033772281912045171127666866906896498557976592,
       116583784380653696189009369587996458026606852447363389680287902227202029271627287423256818320048900462278611296331374862350083344034569272114713531167447533128163023505780776321314678393289706589606189242328503456891253507641648032430740559387161467375122651984095079845923634605211831304350407094612106720047909460739474063371,
       181352456024345126076548346012385080951759161226966312582069316242798732503416265975069289951181310442308140676433083348253429504360085587374314408536336606963891572899523605776223376098140465225718155440919327501763052845126367879413428262516920083092073563866684411693627347589284699680001365379982033623783579422389093531660,
       86475713468255757398051864663812447165671274238043351202765085907656127203833965102076617184113621473248463327098959613168052190670011683446103835658251315269982653748488837742611001382101298769264363306828968735422474457420346973885600149933709783557313148641478528361535960455016587599920345622292603052731224535597071),
      (129537466824126484182440234959569105337145431730891168438939998577308911944337103937651261350946213697054838273152580830246293743009934879128388445293190828216552320007622509268044562357178466554407480961964798203028836615585216196210411507943968804241356608993415981366368459938103368105929387412415758061528605103360519962631,
       142491248096730268857477709670784770327380525000569489735546831459677527396233677059943420821124250542264525265113201528269534138226917648369109487972274277476546847883300180550303417854309607434922558351405838899176416763214284345231973960873131581696901784025811207239000131047131498369410346373130241084317423967315885555726,
       12953793626433661289461522961208082481062784277846952865081334642947194897723147504885727664299252312740991520220154013950455647036756507535060580576628546761086734460672947914168246025434595414563030230900670142913891973453313662988711384488287863478346239057525164134830969772437580177027837269182792828652276010366752784400,
       12953855394628752825648213564561685515783282180900137365692375205843178075519853292912681215470676527147467316678133241124940233239138224071559093213913314527811708735010872076811271974977633706526012804869460213142810024105453091434542420104387400990259785841579916000048290393401060801055053075449770232348975433126939459593,
       77722489977384277623944967415274422845095276531226377559456770711792552327326097257083292319875487629867648451684484392552017970096169237736501707676935507907098975458172574415033853851404330147182515936362355706947826925826827281543855097571800726145237682408474579154847822102877972475541777533785221923938500974925513228289,
       160597561715699549090194974505532846122132181334426060480825774194794486354223749903834720183275576489083469086172569191290601376282955614849841269808482039269895003766999622230516081632490878041600026201597386113329614712184379696435107205809597518361263727009823747748800175615793458651558751692821475213326061258407938,
       24707306312084863909018251463877325398630331867116842856936969295939452553190763231701605615868185477956829866904637790409508722744146793618192981652831591578736017368608055203866712201129885654378079915075427428131823343127538588006632655725573918581601932354420537875396956244927197348287040269211762302218281837133828,
       12353700281455639839360378862594113096050264783764623975151002932751653696067675260255557115363285592589162465130362712906695621738194523593019773172604871460483235843188579043066340791832918401354791064847435441991093562990552571652420302199410632485922376557652385129541574640680666306066878041109068444284185080758279,
       12353818095027983869154414024829108237291897260105868406764005539948023123609570760817000482506266531053372657057165234468227640481383198946022867055712642793584509792002550295418382985302004486730507768578939844753675942913330115476350867196383750970866705485315428762484933111334575692560176910030844318650075768160271,
       37061124407135318792347055494696263939265459181613403439012148374320367251987638124067423823355453890728020892938441122375350443247109911923207944624596979483759617251810427207527924399834484791698052518552514646500936201121974837772549193765532621612272017534909842967607039067269123717712806698175280879578371241017349,
       129537466824126484182440234959569105337145431730891168438939998577308911944337103937651261350946213697054838273152580830246293743009934879128388445293190828216552320007622509268044562357178466554407480961964798203028836615585216196210411507943968804241356608993415981366368459938103368105929387412415758061528605103360518914055,
       98829401968192370411577893264752831958879099132614524553582537099814584678652209647857295475515213811880615084827209919379319282884774268872703332040382730952884760142027348981630315525300442000869113649272576953796359664396889942005404105700065095581163666715086420373868765629285045314507471851613062179314066793693200,
       141376520512928283773712182874159925153587427700921177606388702920818289973932879495904065497037043129271312159664463988388551666774738435233114666539801265056708648006076571519477947939749900711570131397923023253880792324728548498619622478027854932087967771661088157661616335276048399268271656713716180703885918215),
      (25907673728168442724754970969811182034253728522267284735044045285206296407722412477923404232279877451811157394110712148390271491436567305567149021689107865456173411971382811999904206026356752614225016039507000703005498797579195143201191804449785163910062209660710459828069907298172103499734595666486395910141407183649032372231,
       116583883209867162470130153646839519347001624022069857257184577755266699432610208409259660408679865517730700835503411035779319172710639962769669645525331272345210219740258793547098198507299924125222548779324995159640352014681307780363537099810575990490727305108315758121741133227945865272819012219995999972277976671151555870732,
       194306175528848070086757035322608727798790535403127790286958881373706586935789571765830114010348658284916520986396346131353814291455891295070329424830731843336726368804948834873847159325363848751234947953931153468955741305326754975920981697437303735613008406073622229569675581718736102563779129121138612193751960560772393730051,
       129537466824150046860955056069058675796555927306737220719155768427227801682978624161710463687719577512998114179506362528897846250660264357462037275930405355390377196403668250964805217794675515282459956919283965199101346403811909557086429611058974867061721354764473931571917484676771631239488528307916632825194903781044709752835,
       155445103491229426726582031291523893688771189750799655948451230367054894698022115639636520909868121977663925509820584742303098122770293406579428223283440383628060640262621464283247566084681391739228805847239567108675176058863855775093425331201181775852981732100604883292850080289538527254945331834623623640874909074375836696583,
       185304962278644535290177439864300105809100440085990465767105459451669884736290900592464821865774057047317839877481850540801341235309548398295948469152227277105921738120585328552463052006495252707917153735051537609308702004988531160511481216578811554677719067786526819931416204636019565453112821023933265243561856712310792,
       160597655966672027148512826503273292646294495190157851429477589891439122150569611894109636499614531091111000265867097148923160498676341917995716782210416774607453623725432363960041072371004112454390798211076355742030318877293142538660698775590102797061062250511423927897207856331339728608884412588254611941550755469590530,
       49414777562930568026533306473642942332216466938843986302511617461084784743452320327320127057996500165753985497883266779322878043993820044193190023757869303700601236847191717393753953209379414660228994135089326926189318637279861063477444232715031643996878653778457995186775496550570305647577055831846709635491092001456144,
       185304962278520943769289708855212782703444679666547095051161181009875131510054345621125223260347864062739708921420683907007264369502578177357106848430076999895896784807905549974314244913025461410644127135058200461813651552478406377823020244684403187590563725127605205129779108870258216948461019799636459040905963568627723,
       12353735625630710300688339132964274891581190187268798096794298891608113116009046014460545171173432298344244143192372096538268645449509888113504063044673855320254088448039327815760290579923318454544337397857489977073215992504371707097517359401780282995178134676098740679063551595286514280993427352015486581974054005112842,
       25907673728168442724754970969811182034253728522267284735044045285206296407722412477923404232279877451811157394110712148390271491436567305567149021689107865456173411971382811999904206026356752614225016039507000703005498797579195143201191804449785163910062209660710459828069907298172103499734595666486395910141407183649031323655,
       90676370079295779653701459048684204310253006769143185662013950114144495757323942515697477148922300287037271842796906287979708425775875363230513502761630404755912987756757839157143849833786731724412241751885703418069786141076480917810566170961663047063091087567953374821622583818154096524973499132357335281679513178710370942984,
       172951226653070002878523539459062635584474793151895533912464837398800257514155736116317715276421202516624401397016377222177607192667654966527101344180938554324946815272339008109867981012743070183753407408249451996259858280497830049759164660463197920356667261306069285489172833614483114490666598422194574134432957985718277),
      (12953855394628752938004055923577479962287242509670829302148473587187789429075629910552196587831713312130871727106965051647429731188139955852981128616049334831851737603458109411453394983798672704139378986782348655838022704498879199369471998473034783452589016871480797740090307995485301860935426440948682659108900613879547035655,
       12953941870200844527185894193752332082754654182486931760954291439866229156639211803200737660786831234461733526340280226564029896444411706336058928976707693981207046397115891267691331319025831748934746766462515009680244703921477179905750000976279128373591973391810454703110957088334947509430704925300004640121934045064977186821,
       90676271249999843649475429416535327537582524922239794092147827222449692803389073460493996410545737634151897725818844756405959181414155402600030196140340039512071602022935814873606565845603372336818736643958128311762716208176186821200925401818885906027764343744929792370848321826079784140497041465155234314203142024575473156098,
       129537540945939387664637236232294750447806427880943947465425770915311673473478415895307459363701809679922823854596793470559136326273967892752826769620165008280080027101181245144704605879682976994850407709846608068638002696143829879625008681882355005347018146714827808017812979736191351767806807246279175927021389109952622100492,
       116583734965970384152270562454464709845564751725712119791368056829464770386043756471516739930007186937605394737475093014979467203517677142711694890655142514601190989865783001576664942083171822597686717799409301075629694516079413677922804526605040863419046961289986702485607108147528063386493201236728153054933500101508032626698,
       49414730437551066920105954435050492861269333840723000924117645279991909100835991303741714883330997645402503624860599304578456892578822270386998214449161809566098795159199139990842693447212034852996240414587614519396879567867144346824221755626235263118509332433959010460908090340056331600628700196191115121627340894896132,
       12353782750942798000278910056835985088617288767633250514006752524990470210051006668002365740113065694341237951889701319502722697897236343772925490021876617380051443952750095781620451438212485301035707651046544676036579383870417517967616182958034003231945889410462625183182013851595483042196373233144697064225624369922064,
       185304915153231327491046941730121287796723881368305515323981935066898449386809653081999890182329101022723278541526515636486450709980588723858932413091239160739137515770359093791011432412626720920924606699148521152384177785622778183017458373937746313133075022367901807934346940379634772035725331974564890698435752536047623,
       185304974059950086045531906226955210274100720088132359457321580616596337635485633726482578865360433221413876403429277328740242122949422326106435240473151169941672665833403639099449275678314833654925860745750773428027660714274345009986577344704674512196649965252615671745027805949957121355786391106346058529309620697038854,
       12353664937460338648658285458190146102064623898107421927723516794454592436628463963801384661481472627272009152167393797559495667798145094400970090908489138133954791009932039288664234875103772596295518734499168520904871895829145359239177554579617182229207786648339066392962559487365598186291929111448561408915586150301711,
       12953855394628752938004055923577479962287242509670829302148473587187789429075629910552196587831713312130871727106965051647429731188139955852981128616049334831851737603458109411453394983798672704139378986782348655838022704498879199369471998473034783452589016871480797740090307995485301860935426440948682659108900613879545987079,
       38861319110634637312509115937883888993543176807125391580081102202822518579700017160708489178224963627800280887657289380116253047729964454524298466939375926089855497416923014147010672693727594788324864604717726015896370009149857527147730585149761168497774851111009865986153552173845039680027467034334582630885889598637010321415,
       37061018374733698489932458496175957082591366977135727517744460968841866923774020855630965771740687691178965332734548494019112366148030245327949724921246664681019923078770891979156602811555502607133805547597339665355602618738375487691012073663679426191788789483454316542600564586457735517129606577574327005998294215163913),
      (142491260450324517967674953494337766190708190296559119387690458113757920138964115145421608933961015568978751003542881632766941260282043987210139977323460094951287239830301496043675460446870125732085592129440446959837925809661310491294233287630686596991883678405059618234390403518723266036086330147997508994831188532174156464129,
       116583747319800260519511858236032925426571250822911688114726106316376013992712343848274436073709866346512322258196940002293324765391149044653785070389593036671898113650912878387672021520273226486726687516930330297889166696548806206882390249768948217338421355481384397602325834940427649681119266237125953023241498530175046909953,
       155444955247391555161187837298464682879956372685034995989434071954450767051152950828907089644536187354495751368467269717346264901536872170977745907524817948722473811544083855186248901549439711487018755926667489963748218508070869109893376261685405333216411870709086782380148436602428275574127725942210184645473539198897153376264,
       207260080337889163618149963727164506795329590615824324295529073665112716184902002780062582539878321702718538288785598212099594539011953890312395161683846911603329770507024423747364502084112714387436496702127414231758393277853112301308994883984896257475295816902038234954100593130966889769295640366651773978137488105846064807952,
       129537639775199979437614819066341513402834572854172345397183422098204972005291394660360959854659702191023905355729976601421903425662375507377901999662702280091108304956031501444065101117026287586614657863748587574025402925081516402079360987553656158854149604352747148986589624420310043086214951714779913792922875813928649097221,
       12353818095027983901299518959783902412679728781942159460604812102104259577479039361335236366616286945884866692010691726639815413784998605997407492604455453739610977029993405214278651859069946975726085259849435932352252141034765265129386654420072245048282173816073941659688754828611372260929833132350527739792053007024137,
       160597526371670541035348316980832746795911832685617579898479694209430508331196963563515767428955340361849603619192542087002068444044949743646387115308701893226749647654287663212974518722466087956516612560516716891493586717010840723570345093385872421814327471025103232986162348671149824836306524781134799068124015938764804,
       98829413749610276923570727721879537617418638214903376836232603432404374756033383334441680154883547340347122841244407498014886824637628672092495206336501846513117481008968064261837669964397243842114209588157153995038114055031306302568105509597810169504669657718485566483773975063089116253592483250198628249265815391567881,
       12353676718720946989920392942514653821875896019463740652431740330940824946780714623973773942863704553330120966530286959856607259249019590583175285791683672242591722916937202010582555191983745037947300383284287818915867727207615291051375068527836820829467667048554573094781781809212973432377365120734637404895988771979276,
       123536708280153642788993174367124898147864978522204783187471898708921204994249998248482545597622892303613841567505234515747707536616536576610804306347046323058643377438814363265142890341198115419997490001748292985886034524450115331279199129432193163346713882265969284129998655297892118087599762760601501090408715774853120,
       142491260450324517967674953494337766190708190296559119387690458113757920138964115145421608933961015568978751003542881632766941260282043987210139977323460094951287239830301496043675460446870125732085592129440446959837925809661310491294233287630686596991883678405059618234390403518723266036086330147997508994831188532174155415553,
       25907500776988915214022512359886008434407319827810360233309816239344097480969756546036935007642523905533042429719246378271855329211175019039528628586917417917102162914265599654125463971231399096561007953616502470601792523947145214068256892877839165875262690876071442419520358524005864516733321811351696131873300564795049639952,
       61768301124050162899667717857712488580391734663234218860817338618957038633250098757935256651022096030604205448767846264573285795935406359539833217875183039856740429141583424721185695783610360706995843667234790719364378706651614546573820601524596097471976406324957988114850375786361986773958769504509748399343653527486470),
      (12953793626315847672175282661684437607292657052229167508608745050322038218922651679972047713297414579836955355418291956267516641073548953087334108605524539239508194963525251495853672425690922611617221703825201932156827952212974071451059922295220909359225745674421366037007334196733555207548737177586757415808502905191297712135,
       168398810641926057014357874679176486488293445825174746833930603063207715467664102800105481205815017096662240601010232282847364461323183616919596971766886367044792532755982765898306575461164542034526520921536508351367741222214102338544228051578414544080283625746525614267720165016163730538871321483192144411371472813839951593483,
       64768881655842206909767032130317796070023648426493266911208005986211479000940170768518380605715569249859177181637232779791306121559855052812309676727620182809772673541772166783970102147272166574739281154526216331491322512257388240360621349213532261710518346616344655006023039929632816440262387710251170812920924861972806107146,
       51814989200430706686113187364581514042252300106029447140636057581993696839181859089129282234813734777837979786288353469359335689661314574969728573784139245041857379472790441362617960620243378441840091954773930071209767940376784913913624623370590198165512210125048311808033563826811632160975313814437396156499642519060776747008,
       51815063322396767882018062061626155923486512149724311884854075388290185066198064164334671936318016864289812817795281398837307535803292740426525488686015989487761003134335543233232600145713677717703046053169055467612293031362664097310472087073544423158054080273297616962745223714305968240883879402659112865519693842501676826638,
       24707365218893507077385844406872104770137280995683369011510079981220526469759038352661924428550479128021544796720426647420048968582886109045215268670834474804597010269980160759869348656572696185625801263892960213519442983942026896129145406423631259410457910762831228057113783878639734801049532486939716228672641151533069,
       197658462276939552560693189478811787243423297950355244301215446426858128435239855354794571183415121210900972079048861367438665318220193686867575939938278321816810849404044136633240144742589999732145427250586117153806648303099314389082145196565253430521281496889838008778426403891296531670228530109358853445850225870635015,
       98829378405435206430097509235833648562503357175460207382174754099476134048755367796889408455513279907667977746465760458265576643173962449652984947126392848703525652415949907265501255365474040991667197008092652506470049990559840129171248388923872226352345919653015346734581825558042286751702282941572130268665141001191430,
       197658591871907332002584592206279798940535791062174373409499430052118838553074427833538912362857399709633680870071525439111997543498068065071538149654933030401538704096617091561721658435654016637312078294073105791642380712725451320606394035918504345638716020054396976240506690108387723597368732433702879175115613827760136,
       123536649373401177595380586102319945945521448432182213006605963282269065455486042073977910720865897142924414702325301842606239630288177731252958768924218077200826654807522662018303728818838970687495739063103679519559754290827339963862593124614391322177293721785645423058745804136001939922285333498854526842274625445953549,
       12953793626315847672175282661684437607292657052229167508608745050322038218922651679972047713297414579836955355418291956267516641073548953087334108605524539239508194963525251495853672425690922611617221703825201932156827952212974071451059922295220909359225745674421366037007334196733555207548737177586757415808502905191296663559,
       25907661374491724026279295246391975751001789964629064259780337423341618378360210664883824502831572413540527172453064534988575007940754005529206075031228449069233533630640343352485615666437997516805156310973148650046585848041730759762032157147610164842027171509915108574044192472787486219670294695273230917866016094906745880591,
       24707471251149064748302443556546841727059286758432323690231275268283322490580343870482074572835914661656964561452218512460889474637707667317230803230824134242192295820434303011349991583390492595382624088789514758082486209180977732085845729998907482016553509730855309374378457449743722626462041755112475876222465110704139),
      (194306224943413568427560398925592678004149604252108020746135162400236985161371863166138106367461733175759144580238229436551325630914752923987480164511261766369842977972783911539376546812747731262035138679629566227452169455435586495455877410728077777961607034722686691103870981192125425908159127426213758215178990867695848652816,
       51815125090615422141662073587506564103139733472557332859746877568395638679652844498815369918452757990574891988841685406393314595130062366342436016758427619176344998136723374942192025092801123927011972196332686153466079453533643443151998791158212230317383268392954712101576967146042358395581580015658463014677941639968312000523,
       12953929516653720886374370680292226659985084044104211431425724470825281541675823299523678131921881440107635211920812334983996174039497960136873611835230165632243926785388706216636308942220585409113162399408387729288321291447297924402537505130984966734425188885759088767931541084939947345729177048366581023806219089030123880457,
       168398798288402495962176451241737224142115054996175024473862859399011613467864704620898734025128810701325050227145603327628628319097766665182813445340638275883487634202015326150944654575332981389738791779691855832108356766000207191255524221467730157083287421410873326671677724953521774266704456585321198782886458369385011609606,
       77722638221328181467368028656031260006827926128081947744014087532468430943537978964662437186409898489549498399576300075524128139007062212066556074014171958211878528332642794695101061535384117115631881587569849319498578099334064309781768671503150793546968309556889332636720179998079874975732580246139483898242210991516561702927,
       12353700281421933093081802407645651983611953738818768927657186745060979462521377268468802465779790549173315424317366458428937396259060852897186753192989831475380250485324484079385218929794214225916977205531781104330300388372523479707348052140281754231772139287866792295425776582432122841673035734096105543571238257950725,
       197658627215936339960995434209377064131126608497040759661685525394748939149849827269426069071236496351778373139762496951318608651620356703837026975066228348154527294199316940560257921036008396597159909090974175247476767021895351597906948616066178091466538595021543101773769474225329641817965619255484098825534957157351428,
       12353759188354167632325941791191533550391842995230953757014715946671359049459800497895413390836145401394307624896670907164341660636753255497412516172272829708519243717772840325399795609077392998669538986281341080146742916564660301397465099374286105186120811191426818992580519461868955936413094282625540188656045943422989,
       197658556527777203719616913296540534031083476196473160168751471771382333193697103109332178753379603621030144887734660371335088059337238229573748347006739876107466773583769875322538408223220556256365551067528303990746956968081595518810301687568057021967789394868241735864807228010025253299132397651731258623938125692403717,
       74122083874880604886146132783129170348286666786638839751037385582994406256665920133390735043193827235706609486061307780481422348766653050103938486816135189789809502540305177764737419860463243086516472733820001779756679891198168485937397401605751590499028017940595261589284526521838809127665862303656299779752498093359109,
       194306224943413568427560398925592678004149604252108020746135162400236985161371863166138106367461733175759144580238229436551325630914752923987480164511261766369842977972783911539376546812747731262035138679629566227452169455435586495455877410728077777961607034722686691103870981192125425908159127426213758215178990867695847604240,
       194306299065344285706813157570586299801647083808994183937243849271994166565426319309491428860629084226136207725082811704107604762987376730346029917609631728645637263247601857712209351312927985935533523207061717433613236325286926715412526661534507032530986239424873044414844355404830703881891341283804800605612823602989703888900,
       49414647968063908834192862244765101200676646962457518983556815859111691843828741577124044185044067984755860613643464170722111577578409876124550723723548251015790650931731226007804039008559667577395777357142006484026562374249652651664313131017143334814983341364079471910654471323646373369510799655409649329148630231154703),
      (142491235743053550147766398279076386346391543857233133390332063584036828590675845815311226982487914775747322842977940101571148693286660698205512012764183200631184333131075138558650532308696000907570653485059968094682014316388316056625640853427391296114728052371768061604342912648897065932244840860320134692412495034758917521418,
       64768819887706022024925307018643478517577432455906670422178824037165665878281264959922758790145277096663198391781851343844041227449121433940338637339260043076737361567969267131057665947955566345691424322021933321292696201157240956737622953126890782840585765785018596548717379363264527215644677289779048343843990625625915260929,
       194306262004349473662865188706749981386464283195418894124600835921307451890729608811843760999776038714919945339874990501409493883491392272393803149443911620668645960566607426828197908338446936202690150043605287625836107507525035439618112956045989764263234176220231184786546953359138579910541220364959411869813536051102054613000,
       103630040168950472484321598732171339859456444909409536187054329621586277210874128275026069954469865148837459163076208369621860079648753813503924414609361420553750916916593917968766055668839676638572309115399326176589848453618691691536368675361874810441397417889211999819349074276564912004816375704323960242816373053865082224641,
       90676382432878247323521144559499053850932716349897484582254900746445955854364695768206575057392284663355353087555895686135315417853896112573646580143509258623555416328348560183514221815210093598766298860081722157618933474044937156351824901164271844662075989176734053068847859220173327889128187454788631846275034047133533601799,
       49414789344314767706526599995916429922494426292797956080427145015777016809252387742562873117517037084141163596369489771109715756762879275787652146168885506343601286327285158165034657945558033206589980857627654755381250638747817293274416888946582246675703566243602933471993070209516713550170659851397265211454621231349760,
       98829390186808170624433769680105946623103152956857231271922279627872768491022869525539854100972907715159456141129782599796015377929864469463045976659941153158481149001165982341383945030306888289465294295790462044458942560635223695970131026835828610521743621940164609760606338645695852501699283246265409862403638276653060,
       49414647968086380062669198499616786671551528845950435218367638802922617456923180764979868891825159098346858557306109057392049884973320682221579774425410547616146533322113622721170252279903082400108569795008524508127823867784672860062045282888176808076209296927167708112052584374870947244605138172090118677621122461073423,
       160597597059930797515562853382152199244431093292335670320433380691841231478369443169145543198708670440223430590515742057091587932732367650644568517861328000453352502042098802027589381120399823053309525212074666943494294085580361442042737170591892618831688826337059593355153683501762818653231001038483111716159489235222529,
       37061100844299505671925846964135749279786476321119304797595535926493690819473190775307988111785994983897569494772506921082959229002943730996540436811293710989541151612776908198076275919974297309682412941178644157130666843680124521533645308651247657359073364539091691847565477118561559063587585877287143779405908988133376,
       142491235743053550147766398279076386346391543857233133390332063584036828590675845815311226982487914775747322842977940101571148693286660698205512012764183200631184333131075138558650532308696000907570653485059968094682014316388316056625640853427391296114728052371768061604342912648897065932244840860320134692412495034758916472842,
       129537442116867297713024484878012367821819889144729401099052501637320124300026312447574193415562764376773215864307881732528387810232795816250410287616663357974827595531980244452980160809549423252156374324172191744184565921967506664211962478560293562464842787669559733427434081352178691595533337333310314211246547576989835853825,
       98829319498761390193269108533180984770159745174328901277880069763947169701727940906476033036411125736214096791527122177351068927811207574089171588965121141538102982055539693185154128007860029589522328215332558902251150261678689130607793367583986961914681380943534910177478600810774525551168829576033857867061801817997319),
      (25907587252737727375196487231031693769075427836506888195162000311483709576906807370604924976019984828428301003537805425581451402427900626681136655595882422877612156239917498496138544003515135487505082575556578504757671452377259897731019044459440349014933963298101818011049615279578481018659902109178976088642783462479219392517,
       25907513130795228857806519364287821696745735512142249766046503105301282419367876051241420527322258992430788518996281713998157134558673739218987617612147053936056206910684150180092974656207535539606857419403931027093851840535910917551823239604488917874358786065032684517158159899721564348635157261850324263699913117532862545925,
       194306175528836288826148736920917061880650624638669440560147514813879606798340515661600809010732744429683994938072687774331098101273075329161270336496490232989865155070947288589494809049751747597636552808920519732651019193600625949477231905672399886518675961630047902807895432887561741577029261115755803507158189956584383184908,
       25907550191707571279769320764706234265218352581465240042448183375569961041729173597552135399079868355020783929627841925525098688417074543853838912755768600617690365228698229550525225427911848946349739123017821530982353819321661083533680737218270349822934458231466254552889415933620720906565403639265118021941187427211672551433,
       181352493085387063499997282007515815842004950180698055304936315458812871389182717307644316346011324395844023599438063914961682550580427417604669957458225745681821794216931702650888723781112047211189061837290687989378249007947166474740184421371653812804807596961494044500671030383009780601225478901530606054477888569469294346246,
       24707447688436843191629289885080592212535222608489176747640749157220009696632731013025832010540794386046069464081335838309316197453030639000444085494300030687378920265831102474112920499000031940718976276288649379301532451097589472398835673080431339661238306508304027269587676238970883168667343007171516677450379502288900,
       49414718656110689147491709444273188542644806138806904257368153630577429882232344526702568293393102439368496877499782754900710257613560089706370333686698802595574141968946287310400781483256981081732745685304020244109844612220426082849163500767757390442805535087220911224797417332063770418031515933716427405015041957691404,
       49414777562975510322759565281016578611738321067475527477801237774424573501309663571649372300560350720744655738372042667504110866053369326698904863391249315491888223044578281949157031954880106291826528691200984839101638890083627620790166284230503253636794196659765292765180899521396667793348110556464220281289821890019331,
       49414659749391930700157626103548730335614022079723477434823636925436741689703769387752438040434979991353484143395519202399079114707200091787681313232702568917237390779705234686220429542419498556195674229383686740443392820776491534274207211327984664548921667223977138825651855092151648775610933496821152624139895838867469,
       12353841657830090221866679801419230407171486296408059138095857072236891935287208036864044512278872510693351426941365865683728802056847382018113734606156397154807897211308518060185310261433460383380847194018424201988182773384402307496899703375172630817625118328046339517068130636856728645663954779396351814435930401406981,
       25907587252737727375196487231031693769075427836506888195162000311483709576906807370604924976019984828428301003537805425581451402427900626681136655595882422877612156239917498496138544003515135487505082575556578504757671452377259897731019044459440349014933963298101818011049615279578481018659902109178976088642783462479218343941,
       103630077229980628489864012019483732862134074172681904107749863814149035675972400112992602347082771586385442710396660118799857751825582285449476023013165535800858382407320362816423704371844114325583172428730109196291588136865563033428132792211910869616337672063398503702274496655788952843971995323944097971799845154485714288648,
       197658485839584360764105043488441059420708448467970312435908133694819301428691775381685863585059411251857765306517748895294188653949780884687730061563412533438034428406668839031203316013903576103075424373471764645693376103080698163692488020727834710803072854952536378788042593114979788005708909689485007637703114269655042)]
    (by decide +kernel)

end OddTrace


namespace OddTrace
open Polynomial Finset OMA.S_oeis_a010048

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma remove_small :
    let row (n k : ℕ) : ℤ := fibonomial n k
    let Q (m : ℕ) : ℤ[X] :=
      C (row (2 * m) m) +
      ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
    ∀ (m : ℕ) (f g : ℤ[X]), Q m=f*g → f.natDegree=m-(m+1)/3-1 →
      (m=11 ∨ m=71) → False := by
  intro row Q m f g h hd hsmall
  rcases hsmall with rfl|rfl
  · have h6 : f.natDegree=6 := by omega
    exact eleven f g h h6
  have h46 : f.natDegree=46 := by omega
  exact seventy_one f g h h46

end OddTrace


namespace OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R2_H2_R1

open Polynomial Finset TraceSplit OddTrace OMA.S_oeis_a010048

/-- Equal odd residue classes. The whole binary factor must be the indicated
power of X+1 and its degree must skip the first available multiple. -/
def H1 : Prop :=
  ∀ m E r b : ℕ, 10 < m → m=3*E → E=2^r*b → Odd b →
  ∀ f : ℤ[X], 2*2^r ∣ f.natDegree →
    4*2^r ≤ f.natDegree → f.natDegree+2*2^r ≤ 2*E →
    f.map (Int.castRingHom (ZMod 2)) = (X+1)^f.natDegree →
    f ∣ (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)) → False

/-- Unequal odd residue classes. Only one specific degree survives, with
additional restrictions on m in the even and prime cases. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ¬3 ∣ m → (Odd m ∨ m%12=2) →
    (m.Prime → 3 ∣ m-1 ∧ 5^((m-1)/3) ≡ 1 [MOD m]) →
  ∀ f : ℤ[X], f.natDegree=m-(m+1)/3-1 →
    f.map (Int.castRingHom (ZMod 2)) = (X+1)^f.natDegree →
    f ∣ (C (fibonomial (2 * m) m : ℤ) +
      ∑ i ∈ range m, C (fibonomial (2 * m) (m + i + 1) : ℤ) *
        dickson 1 (1 : ℤ) (i + 1)) → False

theorem main : H1 → H2 → OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R2.H2 := by
  intro balanced unbalanced m hm _ _ f g hfg hf hg _ _ hz
  let F (n : ℕ) : ℤ := Nat.fib n
  let L (n : ℕ) : ℤ := 2 * F (n + 1) - F n
  let row (n k : ℕ) : ℤ := fibonomial n k
  let Q (m : ℕ) : ℤ[X] :=
    C (row (2 * m) m) +
    ∑ i ∈ range m, C (row (2 * m) (m + i + 1)) * dickson 1 (1 : ℤ) (i + 1)
  let w (k : ℕ) : ℤ := (-1) ^ k * L (2 * k + 1)
  let M (m : ℕ) (z : ℤ[X]) : ℤ[X] :=
    ∏ j ∈ range m, (C (w j) + z)
  let red : ℤ[X] →+* (ZMod 2)[X] :=
    Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
  let evenCount (k : ℕ) := (k+1)/3
  let oddCount (k : ℕ) := k-evenCount k
  have hpkg :
    ∃ Phi : ℤ[X] → ℤ[X],
      (∀ f, (Phi f).comp (-(X^2)) = f * f.comp (-X)) ∧
      (∀ f g, Phi (f*g) = Phi f * Phi g) ∧
      (∀ f a, ∃ u v : ℤ, (Phi f).eval (a^2) = u^2 + v^2) ∧
      (∀ m z, 2 * (Phi (Q m)).comp (z^2) = (M m z)^2 + (M m (-z))^2) ∧
      (∀ f, red (Phi f) = red f) ∧
      (∀ m, red (Q m) = red (M m X)) ∧
      (∀ m, (Q m).Monic ∧ (Q m).natDegree = m) := extended_norm
  obtain ⟨Phi,phi_square,phi_mul,phi_value,norm_products,red_phi,red_Q,Q_monic⟩ := hpkg
  have w0 : w 0 = 1 := by unfold w L F; decide
  have w1 : w 1 = -4 := by unfold w L F; decide
  have step_w (n : ℕ) : w (n+2) = -3 * w (n+1) - w n :=
    row_identities.2.2.2.2.2 n
  have hsep :
      (∀ m, red (Phi (Q m)) = X^(evenCount m) * (X+1)^(oddCount m)) ∧
      (∀ {m : ℕ} {f g : ℤ[X]}, ∀ r, evenCount m = 2^r → Q m = f*g →
        ¬ (f.eval 0 % 2 = 0 ∧ g.eval 0 % 2 = 0)) ∧
      (∀ {m : ℕ} {f g : ℤ[X]}, ∀ r, oddCount m = 2^r → 10 < m → Q m = f*g →
        ¬ (f.eval 1 % 2 = 0 ∧ g.eval 1 % 2 = 0)) :=
    separate Q Phi w w0 w1 step_w norm_products red_phi red_Q phi_mul

  have hmod := hsep.1
  have models := odd_models Q Phi w w0 w1 step_w norm_products
  have finish (a b : ℤ[X]) (h : Q m = a*b) (ha : 2 ≤ a.natDegree)
      (h0 : a.eval 0 % 2 ≠ 0) : False := by
    obtain ⟨hsq,hpar⟩ := norm_signs Phi phi_mul phi_value norm_products red_phi hm h h0
    obtain ⟨hdiv,hord⟩ := constraints_five Phi phi_square Q_monic hm h hsq
    obtain ⟨hred,huneq,heq⟩ := odd_profile Q Phi phi_mul red_phi Q_monic hmod
      models hm h ha h0 hdiv hpar
    by_cases h3 : 3 ∣ m
    · obtain ⟨E,hE⟩ := h3
      obtain ⟨r,v,hv,hr⟩ := Nat.exists_eq_two_pow_mul_odd (show E≠0 by omega)
      obtain ⟨hlo,hhi⟩ := heq hE hr hv
      have hpow := hdiv (show m=2^r*(3*v) by rw [hE,hr];ring)
        (Odd.mul (by decide : Odd 3) hv)
      rw [pow_succ'] at hpow
      exact balanced m E r v hm hE hr hv a hpow hlo hhi hred ⟨b,h⟩
    have hd : a.natDegree=m-(m+1)/3-1 := huneq h3
    rw [hd] at hdiv hord
    have hprime (hp : m.Prime) : 3 ∣ m-1 ∧ 5^((m-1)/3) ≡ 1 [MOD m] := by
      rcases allowed_prime hm h3 hp (hord hp) with hsmall|hpass
      · exact (OddTrace.remove_small m a b h hd hsmall).elim
      exact hpass
    exact unbalanced m hm h3 (allowed_parity hm h3 hdiv) hprime a hd hred ⟨b,h⟩
  by_cases h0 : f.eval 0 % 2 = 0
  · exact finish g f (hfg.trans (mul_comm _ _)) hg (fun h1 => hz ⟨h0,h1⟩)
  exact finish f g hfg hf h0

end OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R2_H2_R1
