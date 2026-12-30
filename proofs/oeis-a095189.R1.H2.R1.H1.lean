import OMAReductions.R_oeis_a095189_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A095189/a095189.txt (Robert G. Wilson v)
/-!
# Prime initial digits of the fractional part of the n-th root of n

The 149 odd arguments are 3 and the progression from 9 through 303.
Each witness carries an exact pair of power bounds.  These bounds pin
down the prefix, including the places occupied by leading zeros.

PARI/GP supplied candidate points for the larger primes.  Each link
is verified by the kernel, starting with a Lucas certificate or a
small prime check.  The argument needs no minimality of the lengths.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/mo-239499.R2.H1.R1.H2.R2.H4.R1.H3.lean (via LTS Wiki)
-- Projective ECPP verifier by @sashaMSU, with minor style changes and the outer namespace renamed.
-- It adapts proofs/oeis-a113890.R1.H1.R1.H4.R1.H3.lean. The point-count
-- lemmas derive from HexECPP and HexECPPTheory (Copyright (c) 2026 Lean
-- FRO, LLC. Apache 2.0). The new numerical hints are checked below.
namespace PrefixCert
namespace ECPP

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)
open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

end ECPP
namespace JacECPP

open WeierstrassCurve PrefixCert.ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  have : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  have : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega

end JacECPP


-- Terminal Lucas checker adapted from my proof in PR #388025.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388025
/-- Evaluate a power modulo n in base 64. The explicit fuel bound
is checked along with each use, so running out cannot prove a false fact. -/
private def mpow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | t+1, k =>
    if k = 0 then 1 % n else
    ((mpow n a t (k/64))^64 * a^(k%64)) % n

private theorem mpow_eq (n a t k : ℕ) (hk : k < 64^t) :
    mpow n a t k = a^k % n := by
  induction t generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, mpow]
  | succ t ih =>
    rw [mpow]
    split
    · rename_i he
      simp [he]
    · rw [pow_succ] at hk
      rw [ih (k/64) (by omega), Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      rw [← pow_mul, ← pow_add, show k/64 * 64 + k%64 = k by omega]

private theorem pow_test {n a k b : ℕ} (hk : k < 64^11) :
    (a : ZMod n)^k = (b : ZMod n) ↔ mpow n a 11 k = b % n := by
  rw [mpow_eq n a 11 k hk, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow]

/-- Above 128, a single gcd with 128! suffices up to 129² - 1. -/
private def small (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else decide (p < 129 ^ 2 ∧ Nat.gcd p (Nat.factorial 128) = 1)

private theorem small_prime {p : ℕ} (h : small p = true) : p.Prime := by
  unfold small at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    obtain ⟨hlt, hg⟩ := of_decide_eq_true h
    by_contra hn
    have hu : p.minFac ≤ 128 := by
      by_contra! hx
      exact (not_le.mpr hlt) ((Nat.pow_le_pow_left hx 2).trans
        (Nat.minFac_sq_le_self (by omega) hn))
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hu)
    rw [hg] at hd
    exact (Nat.minFac_prime (by omega : p ≠ 1)).ne_one (Nat.dvd_one.mp hd)

/-- Factors are triples (prime, multiplicity, certificate). Read up to sixteen
from the low bits: 6 bits for the prime width, the prime itself, 6 for
the exponent, then (only for primes >= 16384) 12 for the certificate
width followed by the certificate. Malformed data cannot compromise the
test: only the decoded product and the Lucas conditions matter. -/
private def unpack : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | r+1, z =>
    if z = 0 then [] else
    let u := 2^(z%64)
    let q := z / 64 % u
    let v := z / 64 / u
    let e := v % 64
    let w := v / 64
    if q < 16384 then (q,e,0) :: unpack r w else
    let b := 2^(w%4096)
    (q,e,w / 4096 % b) :: unpack r (w / 4096 / b)

private def value (r : ℕ × ℕ × ℕ) := r.1 ^ r.2.1

private theorem cover {q : ℕ} (hq : q.Prime) {L : List (ℕ × ℕ × ℕ)}
    (hp : ∀ r ∈ L, Nat.Prime r.1) (hd : q ∣ (L.map value).prod) :
    ∃ r ∈ L, r.1 = q := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · have hq' : q ∣ r.1 := hq.dvd_of_dvd_pow (show q ∣ r.1 ^ r.2.1 from h)
      exact ⟨r, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq
        (hp r List.mem_cons_self)).mp hq').symm⟩
    · obtain ⟨s, hs, he⟩ := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) h
      exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

/-- The low 7 bits of a non-leaf certificate give the Lucas base. -/
private def valid : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => small n
  | t+1, n, z =>
    if z = 0 then small n else
    let a := z % 128
    let L := unpack 16 (z/128)
    decide (n < 64^11 ∧ (L.map value).prod = n-1 ∧ mpow n a 11 (n-1) = 1 % n ∧
      ∀ r ∈ L, valid t r.1 r.2.2 = true ∧ mpow n a 11 ((n-1)/r.1) ≠ 1 % n)

private theorem valid_prime (t n z : ℕ) (ok : valid t n z) : n.Prime := by
  induction t generalizing n z with
  | zero => exact small_prime ok
  | succ t ih =>
    rw [valid] at ok
    split at ok
    · exact small_prime ok
    dsimp only at ok
    obtain ⟨hn, he, hb, hs⟩ := of_decide_eq_true ok
    apply lucas_primality n ((z%128 : ℕ) : ZMod n)
    · simpa only [Nat.cast_one] using
        (pow_test (n:=n) (a:=z%128) (k:=n-1) (b:=1) (by omega)).mpr hb
    · intro q hq hd
      rw [← he] at hd
      obtain ⟨r, hr, rfl⟩ := cover hq (fun r hr => ih _ _ (hs r hr).1) hd
      have hlt : (n-1)/r.1 < 64^11 :=
        (Nat.div_le_self _ _).trans_lt (by omega)
      simpa only [Nat.cast_one] using mt
        (pow_test (n:=n) (a:=z%128) (b:=1) hlt).mp (hs r hr).2


set_option maxRecDepth 14000 in
private theorem prefix003Link0 : Nat.Prime 91480773351844381314062784457 :=
  JacECPP.jsound _ 0
    59994279731329609210030899407
    82428381909009684959860718951
    _ (valid_prime 3 6405784423271722669 257385302434829577021094309532369090886728040982533398796997748855873248548433487896559161952578232461520955064578 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix003Link1 : Nat.Prime 49138841145267598031555060738007070553 :=
  JacECPP.jsound _ 49138841145267598031555060734615975769
    40208884778855080001257482602932201407
    3881276736643707165761052294995515038
    _ prefix003Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix003Link2 : Nat.Prime 442249570307408382321638310780109588391 :=
  JacECPP.jsound _ 442249570307408382321638310776718493607
    297254919272513147494231021260261974989
    175043553919811334545552899920461078581
    _ prefix003Link1 (by decide +kernel)

private theorem prefix003 : Nat.Prime 442249570307408382321638310780109588391 := prefix003Link2

private theorem prefix009 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix011 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix013 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix015 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix017 : Nat.Prime 181 :=
  (valid_prime 0 181 0 (by decide +kernel))

private theorem prefix019 : Nat.Prime 167 :=
  (valid_prime 0 167 0 (by decide +kernel))

private theorem prefix021 : Nat.Prime 15601 :=
  (valid_prime 0 15601 0 (by decide +kernel))

private theorem prefix023 : Nat.Prime 1460552582234841803 :=
  (valid_prime 5 1460552582234841803 759496181591973612967436575690890367537516731978029309016469696683113596381774163164140938671251813756305555869751808516351788725386837278978 (by decide +kernel))

private theorem prefix025 : Nat.Prime 13 :=
  (valid_prime 0 13 0 (by decide +kernel))

private theorem prefix027 : Nat.Prime 12983 :=
  (valid_prime 0 12983 0 (by decide +kernel))

private theorem prefix029 : Nat.Prime 1231 :=
  (valid_prime 0 1231 0 (by decide +kernel))

private theorem prefix031 : Nat.Prime 11 :=
  (valid_prime 0 11 0 (by decide +kernel))

private theorem prefix033 : Nat.Prime 11 :=
  (valid_prime 0 11 0 (by decide +kernel))

private theorem prefix035 : Nat.Prime 1069 :=
  (valid_prime 0 1069 0 (by decide +kernel))

private theorem prefix037 : Nat.Prime 1025132826456109421 :=
  (valid_prime 4 1025132826456109421 15975663989857233654934228806948699208567674063124207305824476468912470663200506049280806662797134126906636908229367717582511100434935905351605244797526747929164110550815620546818 (by decide +kernel))

private theorem prefix039 : Nat.Prime 98491 :=
  (valid_prime 1 98491 460690647227876260233479 (by decide +kernel))

set_option maxRecDepth 14000 in
private theorem prefix041Link0 : Nat.Prime 5859014171566892628031 :=
  JacECPP.jsound _ 0
    3965024082779550303423
    4578586708144086646667
    _ (valid_prime 3 12062410153228081 6929416640626607311078201355117973020470674919431434322157477750269690344282286866702 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix041Link1 : Nat.Prime 948035365072957328425048013 :=
  JacECPP.jsound _ 948035365072957325033953229
    17320366144793885935737641
    190258325629248298743908201
    _ prefix041Link0 (by decide +kernel)

private theorem prefix041 : Nat.Prime 948035365072957328425048013 := prefix041Link1

set_option maxRecDepth 14000 in
private theorem prefix043Link0 : Nat.Prime 6675763350717887318575722015880699 :=
  JacECPP.jsound _ 0
    5227331443863031089490764643026181
    601442922061751325336607948721989
    _ (valid_prime 5 581332149581786341 437819321219687195164564822916477770123292113170710747305616374895972651835713768106334665785349360306187177692861902895037083002274128844652446675828341817613 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link1 : Nat.Prime 1624251981082789995088032375350584912087163107 :=
  JacECPP.jsound _ 0
    490797615964074493633682676771896586479333814
    159591639233993760094035816944322885462248209
    _ prefix043Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link2 : Nat.Prime 46325290752462253449905782248704664500471838083629 :=
  JacECPP.jsound _ 0
    25579300872724961395455819385233721932180239738896
    14804693080598225506690816197980106098560536062939
    _ prefix043Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link3 : Nat.Prime 5881458913932607698000038109879018748338417261778755991 :=
  JacECPP.jsound _ 1168006367880684196835713061835789705749692367136158259
    5438389606515563315385835922220713114136976937866779770
    5777800582807720126261891902274072539539279767705968039
    _ prefix043Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link4 : Nat.Prime 70724543440039607568450458271767537278466220428106304772281 :=
  JacECPP.jsound _ 0
    35508253816161775047327750366524654030632135269882742494492
    14262030322236122960333923783669691255345595768507272588809
    _ prefix043Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link5 : Nat.Prime 4041186337979718608579353064007604090110852356287091793437985995383 :=
  JacECPP.jsound _ 0
    1187337633319843517267058532304673354375276965914201248797671901066
    3211962937518857303270480392123141392306129363337283528195861772182
    _ prefix043Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link6 : Nat.Prime 24377531152191255150693582686774213941444959002400894997446520095454670599 :=
  JacECPP.jsound _ 0
    912193465861119095118877864166791681642184615338092983965611573963055052
    19509032296396138708279819742926273390626137852595995232539165993632759470
    _ prefix043Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link7 : Nat.Prime 14172128043816256881663601616663217072487546626833030945465470767878597617026788743 :=
  JacECPP.jsound _ 0
    8469513477516834413592288798028763389688210828893219972729360283019416702392699838
    13807320774721005364323951587435150697819337206881740884112973993886102365198318780
    _ prefix043Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link8 : Nat.Prime 5626334833395053982020449841815297177777557515209717806155132830373284801557707050007 :=
  JacECPP.jsound _ 5626334833395053982020449841815297177777557515209717806155132830373284799204847209495
    502604877088908206594052293401611550052054119092742386269146557458859538701003878708
    2496586594206652707501802824769415338670156938348631530275484839354839913363765363675
    _ prefix043Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link9 : Nat.Prime 347369912613810632849942573233676447755986401343434448072952789675797633349095146941364981 :=
  JacECPP.jsound _ 174216413724033837600270033542984914829466024724330224563416445959761722712162545122280640
    216522282095151729788184470651231617366228652425137343700676636847302004750343177894538395
    8810953380664700885177239506810134285963050756200520627806001656482461406103068658178211
    _ prefix043Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link10 : Nat.Prime 14450938513606437047675523788634759772508372330179624592230077053807538362992383268306607892948521 :=
  JacECPP.jsound _ 4721178384928702551530948312882590615208947246836634935094797494606071907042852560689927066804771
    6011277099229141157572041904826061203742862201102982646016933345393509866196064859855570053906642
    14056279129183126346763922881225927313867813702519547143740623006880975587533468337362167313952837
    _ prefix043Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link11 : Nat.Prime 209649895457158206175947296240437340124978960530611833399081299809589709887088428225606268835701588331437817 :=
  JacECPP.jsound _ 13591124189583619326263362888587061355505438652939283055334446666123145387888242749887340043707324037214617
    57775705802885173259603747472708287939918114748536479417489178188778500710458734722358842765948136426917035
    180511872310044466623797609236495951035616852281533653565312536390830032913040763809816785159229639400257830
    _ prefix043Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link12 : Nat.Prime 103233620323501507611182913059046069514255479463378518516877248173848203322025114006459477844543349301532619034098663 :=
  JacECPP.jsound _ 0
    8129384043791395123515900292907840155520725224981445065047180603249651106330188115639479057837828160539255267428775
    67897881786748209382437751611729570407318168659162051189676013470464080974880390085464996849021231640870211568525595
    _ prefix043Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link13 : Nat.Prime 71089148561650902177243222322372540573184665289989568935166092590414480684605255822749391343459673685942253151822050187357 :=
  JacECPP.jsound _ 0
    19433978035475548298514574252367877928361230621226568121471481638207701264258090517071684663146559213099834929051404596748
    53654077029456795877997435653156702799369204049328078843330115268740417624693059772961468930949459945873762119106865535242
    _ prefix043Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix043Link14 : Nat.Prime 9140927078651319605558642499099950757062377001648018731959396852948313081427040266275306108553801458524545059651206356100630371 :=
  JacECPP.jsound _ 9140927078651319605558642499099950757062377001648018731959396852948313081427040266275306108553801458524545059651206356048962496
    5082572234454576923094896177765656237895342865668043681522272796348936492713336900302168825913325342576773155752781396858140544
    4331813216460980426524770688763025524545384251454295429478392534717385621278530301214277535820807120408448270057074928891477503
    _ prefix043Link13 (by decide +kernel)

private theorem prefix043 : Nat.Prime 9140927078651319605558642499099950757062377001648018731959396852948313081427040266275306108553801458524545059651206356100630371 := prefix043Link14

set_option maxRecDepth 14000 in
private theorem prefix045Link0 : Nat.Prime 17056703023729930122440989057 :=
  JacECPP.jsound _ 0
    1389661417049065431514910813
    15870722813230715099167534453
    _ (valid_prime 2 545228644882087 731224255275885965704883006724341835902934451034008085230084210949 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link1 : Nat.Prime 1296309429803472445485805589959 :=
  JacECPP.jsound _ 0
    469266557004010779027234680636
    26001413949217985333907181637
    _ prefix045Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link2 : Nat.Prime 857791572347697025836816647374170711697 :=
  JacECPP.jsound _ 0
    169552159353692009214710635084760238133
    525907886519553344158671266782354276065
    _ prefix045Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link3 : Nat.Prime 308957394749785542715047242256838960311234798109 :=
  JacECPP.jsound _ 0
    11613482315584352224909110771372425999948823075
    85295583910692520121921046613650704723105891426
    _ prefix045Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link4 : Nat.Prime 121111298741915932744298538997381853186792207938733 :=
  JacECPP.jsound _ 121111298741915932744298538997381853186792207938732
    49309227466887322649245483820046501277290051622400
    16946378858051205037937653350156846540569122885689
    _ prefix045Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link5 : Nat.Prime 862866690132209655925414523998782772670143656221787544550671 :=
  JacECPP.jsound _ 862866690132209655925414523998782772670143656221787492882796
    469146601813402664266415718170279646536165771696280743864621
    78250262122802184963413771174081454873283942434050827316665
    _ prefix045Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link6 : Nat.Prime 2588600070396628967776243571993327341478790029927938956234301 :=
  JacECPP.jsound _ 0
    2079066205794629032042825916823426860536554446666288894121529
    2138752062694376777154247479506857684631944994567121084599743
    _ prefix045Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link7 : Nat.Prime 77424161110918794624040525876613340758970204689885906925909998876735413 :=
  JacECPP.jsound _ 0
    9456290826705551025794585397805520604151063137190541440402194784980905
    7824547563407313728081962381255117952905676526033061581360322024608728
    _ prefix045Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link8 : Nat.Prime 1006514094441944330112526836395973428461839894478636981159808383581447577 :=
  JacECPP.jsound _ 0
    222024232227828381519697999584643695074512034989737344648610508834747536
    773401087377064293835709516216624466051967485163900513601531046347633511
    _ prefix045Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link9 : Nat.Prime 16212612814724760254918502167885095789899322543325260489308619764732371106851876011 :=
  JacECPP.jsound _ 0
    8755079839144914387012696531546592964184363814511547413202855474234238844610661109
    14093158918290755246304909469293651379692946612885098458078945357464091661188033817
    _ prefix045Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link10 : Nat.Prime 453953158812293287137718060700782682117180265367128625078837984902061512181534881721 :=
  JacECPP.jsound _ 0
    332766608122518626532519733890008898764349818887709450652203793862572838886538297359
    407389310194436122285996436428737138658754537980913259018955888110163504157852744775
    _ prefix045Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link11 : Nat.Prime 81722917415183099016967693877658402348145377203810901641719651968849302716587855884230381 :=
  JacECPP.jsound _ 0
    33359322468351826923609262235442958950791523087293485495533599525420841639348685467638542
    81363461566838910657858699064294255642774926024086579723946428304322370649307508946396516
    _ prefix045Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link12 : Nat.Prime 12176714694862281753528186387771101949873661207120796166208586840778593199069755543551073317 :=
  JacECPP.jsound _ 65001711982057095168000
    11459070644576238123890817621297630516570580557778416630026286115703408620742954098075299785
    4395653463892995378178238039694124291535845030821906496615090619190384387899978605899068039
    _ prefix045Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link13 : Nat.Prime 1157591559181777677180910567139847577966689476318234323097516894119571636229511044245747755935941 :=
  JacECPP.jsound _ 945004886593256828457759245640200341536313422733665903168209213653733810881669740123284801692306
    189960879353142708794437843982257218421658142163754321591302892588632571831904982319127288957781
    110490046966892874091939173888095391344251621537471204918394890618269309112824526482436418819191
    _ prefix045Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link14 : Nat.Prime 50625199382290348056575678547588322054598915739373280918895443833031012237904194277623796923956397263201 :=
  JacECPP.jsound _ 2787627873696738942962500296668693436700342693798254869487370663199379640332760938288492302232560667333
    4325991802250745364379919421475110200537408335819699662022209300561660724265583423243381617813924009195
    38927236948937778847293965573640216463148566247841972257252037485296182055829112463880634340555445030937
    _ prefix045Link13 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link15 : Nat.Prime 6100893402759192134645991597448416279121769934667613455485236564710106606018457560330320168153947069224623099 :=
  JacECPP.jsound _ 0
    1932832742430120147779029390500715103629458569125935712393483541861219902728892878388267257880906582957523421
    6067929600395909915405496109520083059030080290398134414425155908628461251568550281183446970833076400995179161
    _ prefix045Link14 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link16 : Nat.Prime 172526973066987471322126949394646173743308004787095736598595329080661341668823489963535320433989144982359315000420255560219087693 :=
  JacECPP.jsound _ 67584864669397748579088223043925798211645623126756123206906116330012403170295952183085399839882700628604680683387917161537126367
    31420623929580851332721258750544748058668007491300324760139003285605599169790903164408847967596320691277496711179972180694949499
    156252977712498795103036805062893157485453998092152103976879966817454443892409706611250086541287845127598508286546481529839406933
    _ prefix045Link15 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link17 : Nat.Prime 3450539461339749426442538987892923474866160095741914731971906581716813518628931314769414918520201393912301129787209009540418901801 :=
  JacECPP.jsound _ 2984115453565616711536842981431699055031281143108189100339754099405005297537387421768910088837503539860551127108181640200857555247
    843263742457821454700620548278927557085490439683141211347368465197225602220513961101960714092928638162342691860461230341312806134
    3107884289553787096277782772596239214527263178825786516071920904626938569399660987684430403078261310214669959592568208974765478962
    _ prefix045Link16 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link18 : Nat.Prime 242100319742243700103700611959798820095479038343755010190034872594553647813306276123890045112307382442354259686399069316065930979380898493368061 :=
  JacECPP.jsound _ 133771011821857124129430617152178082061170859125607017679455497876747457242820600413959773010352388834761348915203607994591095907107124773786127
    29903459480445124275875077007315378489241595393061772640419192868117832047921618681233356424410866090457067936865866969207418259844365156833480
    144209824951273350409723604774435334173127939154796788776460085296619533912284215434021575509696718499555895401204159192650178341051125593629654
    _ prefix045Link17 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link19 : Nat.Prime 25662633892677832210992264867738674930120778064438031080143696495022686659624173438751492830131512116217736264210024960329058462676911282455404477 :=
  JacECPP.jsound _ 19972766894019441016935249880275837197180434411383647062140997790981830245012801339592930125085420129474093629787936992077054172953132130066111960
    18797587811235743469147751923004809585910442354229036504773602243653183492575503214498508545926651273454555633679653073582356622813094592367517587
    4431199408109504502523532013345161270953446405595500209565354128405225768977084344621086849709568045064371441507154294048970157604702375035168294
    _ prefix045Link18 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link20 : Nat.Prime 24482152733614651929286620683822695883335222273473881650457086456251643073297881226498164081453727256668094495719554370851456732355725911310502152873 :=
  JacECPP.jsound _ 4866724344163413078532979136875827072176184550484534579791035514977420538443396600730392466602035126829016667456989872396666322532670700420750509523
    7230966096252078870462501419014360338796626946247377156915103550324137786248383788124234046227161539881054958376458123725939010340794224694875280220
    18325594716658667634514355687651086055346543234626953272345655533173851234372002045832443992496618000706390688819708566357974722597978293912438974367
    _ prefix045Link19 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link21 : Nat.Prime 3467346371154338324455130720077217138177948491025068547592197896801437584307614359581050364583712923855388671594722410705324981481379006043093096372480378155153 :=
  JacECPP.jsound _ 1045699041758230500484735514822235159900099827598262813527469397613937672030953284195046691091941968311133221460924594302141235114940626724317762452462181141277
    601769542377822847663790791964357609901245907881785276107619131326524666586814948256628685337817430850154012943197136460691925259777193474055561495429160883118
    3093838957080679820218905142580493567313240950384744611708426234404418486830200654857580262311177460878888621534289876451483698135910972379298853056829922933079
    _ prefix045Link20 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link22 : Nat.Prime 201667799639078625626959312941131103190705840135000036865057414073765212778499466365715576968042031108831916162618455636976413791058197679038011618263008473587200457 :=
  JacECPP.jsound _ 124220896681152011739945512321564696000107751688493416857406112266416800446448197653885519448494055464318825673154014402517040370559046879414510973344706871236287233
    22237509129077391244306048449292148231286036773892324192101099934799693725244778936358003452168818089118438316586238927841696130938850835821658888887619533180746242
    198293427966321165507914597385313474137222130553457354721999788905489364776435628233750988340472410532831853043716975569142704460073574964683696198630139058945171313
    _ prefix045Link21 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link23 : Nat.Prime 70937917004430585385079593747908096179618949163638949311440824952653853944706129480751411169615630713940964082327021795305053217563921928553343384078956972426403120431937454423 :=
  JacECPP.jsound _ 70937917004430585385079593747908096179618949163638949311440824952653853944706129480751411169615630713940964082327021795305053217563921928553343384078956972426403118079077613911
    13312625676747718598154481247873389622412816361454096714107645237679685548461525986043082204251501009092773451507564847376922268881113415175097401118477342242778650441826138695
    9753713805566590245820766635227079253352379373079959723067013482834211195691062305376324490797789583082831897105823554312038699653842682280783619542110004772070202580831115413
    _ prefix045Link22 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link24 : Nat.Prime 866010090790088586381051680474462038160788131389704293194069591021998248956972428701013225917639706081276559546939637931804108741899596369573614264667762753402395659393551300993929 :=
  JacECPP.jsound _ 866010090790088586381051680474462038160788131389704293194069591021998248956972428701013225917639706081276559546939637931804108741899596369573614264667762753402395659393551249326054
    284901585551400060702812448862077188040759124144940738168913472523036570967579495963948917458971465961437645462837872460083346497925128779896684632946476330776186989507053032717837
    441740566636344734441392735541355595798938890717136493977289796810869865552651893317404835837669680990766896614273156457655609209130223111059305245909252044794599535126132444919508
    _ prefix045Link23 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link25 : Nat.Prime 5617402166232814898395455919051373193315173359479521368340714612391104345803368281886840722342229259402746906199896784528574484184662675712137434728721491682389091476773700271368297745329 :=
  JacECPP.jsound _ 0
    722263519826883058830854345400700765932789686720856945826522348626237935186591328725721382985954227244577710941626143869870353449759539957748161415579965147563848908565545660920504082135
    1047249462477807067154912508888592834719908574568765989956760668029984907749915375787456560311780078298976339797972050850708689046625917024148894447892985521340037776928842275103816506338
    _ prefix045Link24 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link26 : Nat.Prime 3148857253890469322555166397247923449005593687349683621108860938834283105457461303884796114271827277863448820867711793566090736072002193245255686843580401606230573588920323783962024403320576403 :=
  JacECPP.jsound _ 1512548473367932932209025012104049937404581918971919774572129152931788972024385280655751740940830108043371619351030003463573449768348465822812253415141919477169155034629526704018989536575348601
    3063991354212249400492452593299633689425847434130733554601149982099508593943023016894127835934904744290665729974747985403708576326577050355661313706405767315315098981288231274485951649188809336
    2272592613591991284022846408161682408888945020779172866817592757901776391915238373664210331644444865591595338371906372975733404822469125728140105982388885982220742397924412592788302093735956476
    _ prefix045Link25 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link27 : Nat.Prime 15353827969969928416778991352980874737351274819517057336526805937755964422210581317742265853189429567993090265102147111914024325547763473213685822946635553443671091275870927496306781862006155663601 :=
  JacECPP.jsound _ 15353827969969928416778991352980874737351274819517057336526805937755964422210581317742265853189429567993090265102147111914024325547763473213685822946635553443671091275870927496306781862006103995726
    5194805626119528321167306472974600578446112088686945478803351757390087351856626180171187803687311737984783479345483862461328667968505875003540502297406505822428499647702989747100127271180961471265
    8985781195374840864213879766789611028607843703222424064166485120094325143286302956954440082444159179813338233139568491014665780413432060897950595223410783378369133293026690729375382964478732172531
    _ prefix045Link26 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link28 : Nat.Prime 564284468997797668030741327806424521620374071515334032880211959843032839171731328591753828842520336679998349617629475685801608960790118892690006203488480432662225418627411072567896317660443547998578627937 :=
  JacECPP.jsound _ 279644250452115253945196760239835023396578743089169639741315699058459328261474091758848924725277756066114610965147107070079476698795119172783693697454100423594832517409113701473275391738369222853814329404
    331973465797591654133553320856441225440339196013882717127397404876532655852456069677992989746354461260745550243631038337565491976648633397961738873163842868211052357425776116524463184862189585008918076985
    190618383886688966073146922210786419723180418391465840481670987723407513518755955302610266170334779443133872441187346369518302581286275442788778463434748563361536578656621684937999444297787985854638413761
    _ prefix045Link27 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link29 : Nat.Prime 14012876218622309490207399393416940145398749317940290038514303598782034495151604082919022831646307520774173025964560563725909773138220737702182713172500851556761611100196851901722403200229276539548855571442653 :=
  JacECPP.jsound _ 7191016151522462697810654258169336035048314527478373601488193503800067551027587633281688577450262129284167103493078526219727603905497572493296882559813630871817997109022622781355231809597201078268325658838388
    10181620508137238144067616128896293257291982896842446041445186368854641788260701441377118701460388991609779693436982181460536585615778280601153910877302026986379840724804003070923815728925189594208058004777187
    2976246220907031229534696562791380175375202338942728332478243857909170957250521104714998760020266419097790584582060614659875325349524887389612105499263575024913654853379688250517096159801837225305461694969458
    _ prefix045Link28 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link30 : Nat.Prime 280257524372446189804147987868338802907974986358805800770286071975640689903032081658380456632926150415482437966633712475568461310729306367372202977747500233417283286039715573007114438943356856695093943099944773 :=
  JacECPP.jsound _ 1
    126080613175279261630102995617119280062641336735072858111889211486702541889206047426937980046255646756895550607888827246388356838972381854509362241749366057350300358060109325164728578661190505155256247049792999
    246342692058192966396400665774058805982020544456518930775055131836623253369834115116744616039726992205052601999549005758944827635324400947792306383191842873627380517579289681686511575978227725561059047764830523
    _ prefix045Link29 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link31 : Nat.Prime 2216572761004515911231320924271762959266448592127691261591775921198049521696989367646769153425223467288756273053101332211671536875203484711819703715564557649096804281860539133295548253593501635029597324114235510357790031 :=
  JacECPP.jsound _ 1768163682143328272876571810021476579893230061927298798690863950614253093107079730279456623913040423819828787514650641410090957599466814414304673608998319219164654814393311182781817948777421532950137001395334349617037174
    1406564680388773566316200901039778124160694945018361055217277068938725398683923968395639687318834233345627793573886912773980519444602593739836638307798670391800377156637318582711153837413656811115106019906030388399249413
    1342697457794138017527813641386888570070517761724675712296259018647226978741441592894325317548591835203597293707406886696952535208351951144451626013704877655440911001617551671355332585296176606120069200178912868617576792
    _ prefix045Link30 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link32 : Nat.Prime 25674356149448534379812645752993873083228062262895980007730212460076336191210710025441335954593094875823206056440625365569470392403083637137623415249414957420352388538818039881385693954811066477526351462187370331769525952721867 :=
  JacECPP.jsound _ 5890783317423833736457916389864429685052146368237841283282635519736632528030490824731754346555766342973929513998186840903145157931690640535308679269399228149248728237123266601137358345066679875084458369585965151200534612588915
    20008049965221644504491234519205648274700201858239646086316232813030367875238110086550281248935282695198087962402328625092868949340995580631261807534012478417924675289339260913697901540456593702778667351226470978099143896524003
    6274044182048425881218448729842184121372721616074129178568377687758717986885488212355871516830980790606300789227705090189940780453512813236902742056277255763983440874895355540076397717146890922150547083681813164959580708219484
    _ prefix045Link31 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link33 : Nat.Prime 29683509559609520817357909637906878340666457097496238869857316056567096392813027238754102329246625013062502974978054693380885582982985121069747289778604174744360369449457954904236361663370494383901550296196928754310512818176407815631 :=
  JacECPP.jsound _ 26768687234264287270867651732019569753545080800740658309655841205990026138191859144708383642448114193478239502285712299567161832492545109160829370604401486287931304291660459503797087864915787663104991074066437982332437523311953078176
    942388262064354471235351454094894427444103006202882018778759741491804730788328701477219482308271131089815005648147871099369045512646003077540806735886762059700820041272290331246797163921514054343802275761426052326869882258475016906
    10654238793761065600014126398942302124065566617599961593373709037647557696837068890790705681268789810818364175089638996213988535751261569189569917418222123646099910643958368486832620483273712646623743114125845333933386677457278312521
    _ prefix045Link32 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link34 : Nat.Prime 3252125307350819100749732579929077591003417039601687930581567547157491080796595264277899451192260236431127825938595672309597406621446847197131422280289174195920285275630730137589261228455045890631564673319606209366248223064623731539788319 :=
  JacECPP.jsound _ 2812990766944153450039863477934130100588025532916157084117594026642141375897349363414350223777236918239252447100987504569513571880862784197346112391327378833831799178058131833133815654641992808634722073683793715642836010118805480856210462
    7089063107215879565737524399554214063948123652396290696071421195398991180118570651669314478234210985557936436623443464042439078356870529494041553574252262542869178947117585350469503620726144179813107853383198375001323791231783939359153
    1219112025519025749011898724159428607390437669574592603388185481003003008914654507489277691283642301545162721892702252059213245451752981190053049012167924780727837238244008933721337376561553247140656133328941528527607290902390526339112813
    _ prefix045Link33 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link35 : Nat.Prime 49630684315480850296541668902297653116303147441361359508605302337170471384036840328145023524645083468175441751648908555105536117656843975149104096683153321905157216100679970311073977677460826154176946369606296173185335480751579132205665905129 :=
  JacECPP.jsound _ 45232093644881176271710042964875542535732550289059380213417940441674239563213578626271676945235011377331953557456227402653385431502041333230167377281007124560945263233521524961223670121322928420309654620282942406759834845724328280754417806226
    33918773891267256753533530658085302144383577747396148214374271809002015767718186265905730919106222908850962815411254366087006206933225643285919244778486230391471396404519312751616294505847171999182775366761683316138764699954215458723413210340
    46352184082567866641004671199869401807987118667143086103617299894369174586876899367257235874029544006463262090955478484401983410558599385808197007439941648489826250827432994663206640423224560661462471833700355773857012556011368000415667371071
    _ prefix045Link34 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link36 : Nat.Prime 9529091388572323256936000429241149398330204308741381025652218048736730505735073343003844516731856025889684816316590442580438407966314796689918644961021942546719137480391866321878509530034392521254413809717035226640193371151965656920824723857521 :=
  JacECPP.jsound _ 9529091388572323256936000429241149398330204308741381025652218048736730505735073343003844516731856025889684816316590442580438407966314796689918644961021942546719137480391866321878509530034392521254413809717035226640193371151965656920824573329521
    7575004762243012737125971173642250606331948344472213038682481592895944413131313105805915150888151573975504650887694551286821186726725033323574321968513023192398354674069503724755447215718658094757098659011508791193111212179134705654724698971791
    831459188351793964635806636094658039761632408281204809062960754176780165654676172426719995028003897506621309284945948070758218043442198840909951077495829736474569808560450247274769123064548616269021451361148556970294596370761359432762459851957
    _ prefix045Link35 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link37 : Nat.Prime 903417047870361528600049344497126936816501457534624083075242494381320950903183022883790522764088921138933318830238434668205383898422769190056706824225544919048544195166744991551016709734413323999843698982574470239141914784776923538355150404950550442761793 :=
  JacECPP.jsound _ 903417047870361528600049344497126936816501457534624083075242494381320950903183022883790522764088921138933318830238434668205383898422769190056706824225544919048544195166744991551016709734413323999843698982574470239141914784776923538355150404950547051667009
    226049275981739031656852421863140420615791290719237543089491929962133450022297132891251802621467027319896688755118957809012277410189459617464928441781169825788113276976971344985672045843382018229377415979259485686706617851395348926115655654456218516412280
    419558891936245960655299677398292523541247895443779312304755667364068146118205655693609988162632637787022930871973829657380855312185132915580682222715749979938040642813220030267789801494405818301769675972582368454927367595670609399665150639767109627952803
    _ prefix045Link36 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link38 : Nat.Prime 94155059765693624334879243734562123881395386983267070274027755640402954170313919439377333005664408193133009284472438957900246702465571901738817231467168050468908930422235431241812057654771754100279615331850117776593212564943022223652018317367472040552244568231673 :=
  JacECPP.jsound _ 22961852678032702352009801488715677659400602215589927695867448187138471644037553571672801428345521676669691484752487354608139059394398647197233197173491379208125797270815339743717517335904438850329231720427310289795577451092167646032560975989929991104649555281330
    35273723206294824185183353311752084777265488631083845250378470403481787458130139174833071491925360835794453514261296368833143920548734470703630474055757274769014690795443181035896284145568798488631034353257366853432464447206589387987583881043252218801228889450956
    90662074681336340889828036999507362275714786725089344603417221486636883997605140427571130240030770083031154100283690059877692827588824186331559180793518008577196072438449759564309034776971662656727042651121248262716823338562600253393660533216761264416398922301328
    _ prefix045Link37 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link39 : Nat.Prime 183414056423571180204344766794927017320958213843404252893806067987504954723771515067907044695034267160223102086152311089989680576402907379594980657286116124800932102182094502550816683249161374267294522752385831404955648370432749425304991360615913487498622574882948467 :=
  JacECPP.jsound _ 0
    154579985806619534394489035052481777053386406180856744306832187185458540216619236991881471885721980838987339636221815939372280434542706519756323862855608195594231018443101934882462542330396179833490320736963913713866690054487392334041558260527572945508229391455466869
    100653070742509791856405209439260474904851747837623131904041996306749709403345844034259794761539220712580036058186582630217298755926900456713303348744926597899182221439520552226613676701106614916048854395844152644396001629914751687292848313728678241604734564788918076
    _ prefix045Link38 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link40 : Nat.Prime 31835941970460077911097690343578189226941040069830698232040485555840286877928302324980729926036336055745880933472763658854481407301875931908384457520978314764131358145006372394702392950811442479812225505772141222839490225675600065574637593400909530457908466932131576511318864064192333 :=
  JacECPP.jsound _ 8803687582258644500226200740511330188358592540519465685224406596335734606827108168457031187111582301426912752795160091989798789554370157095442981365308100420433175219324494698533887876587723538418132416393591803758527177945644889539866865868986885780995750878003728234305255382611869
    11199501910809491422780777431175822879685003803027032698219458500001952922798950977519758518002523919310644889284249868300052984968229737178655369447285730414182783447090245119413854592151642789848405408446285119812278367343277102515442929043811057534046784658759649787201356545784259
    4895139190655199055904744135262276030474537574633421308909976359663786881036051883797803432708584428485682327517407179244236417358626351920791188516121641773163128859504708132781737225374098818094074631571532097878547757987558163494124631170921289067912520796054546373175095934852012
    _ prefix045Link39 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link41 : Nat.Prime 79526183042209274621922030478258316688898718094437084183637132918489036621064899207801863355238767467253210571814963619818494555440086077907144166758173469215441462560274136574982835072052081133817299021528052184918416174544022150449751264637935234523045731105113779465005806593863385027 :=
  JacECPP.jsound _ 72204217975359918294680132323437949954382727300253938726301127778473432286824040421562373513689936900854150121780177861485523510541098396609282255550601490987088385545150561012687715428331337629048321224508914363727146668369598610489986519945000165844324952456365817059067953264004610678
    66257358914655901775969520991710769565136713679115361337521763885981799332719604912960470964703905891722182591696231436452952340373566158236273094895811870894047528426637882104714246852015098112230636716854393473838168813527259242334776908266652561815948078284013604714889138421707041487
    65605879151528413311978554965710449779840835108698727749557262258918501309614409438509816306568413808764521891425339594831100026568610643563584177628803120465602716866898378543946908142908473032645490679333521258066625008622297546814535200568162424411022601571569077666529930044117136464
    _ prefix045Link40 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link42 : Nat.Prime 957186484376852485445732930137962660758895716850805458724893119373697562254808541443538934556220406053902254301645617248140292580209074909085574215371850766818995270927029216364643030800436799443596118340914264638252861224331366387495587758708191548994168664859064486962381146462372731354866744861 :=
  JacECPP.jsound _ 611852611275118657218794965027672657845652806899074716893851415303421613975364771912636565011183435669478313433366992200701937796206169615632951014628862787801891616383762794822084862148703674097979085153154685768240534808626497320426968261202582717482990615161354890629842178394832765248078998437
    956629937576380785612347958389742411168265250492720579296184013155481553367374642147157670504427590980163729264038206498431421742759278779525501834703812508555226159121288739141654925997727532231415329169856080358088090905444570138834628395003007015877062711142035896112610014111681070563584402913
    432138734185162543358105169844474438037008607631529040820479262812329736698235428636545853741765205968334088721029244029673253013854298707399227528630158069005009607814226595613536463032269014447584957828920826188226294262442928242197074578371122759811189647888056813814632601257035152873289585608
    _ prefix045Link41 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link43 : Nat.Prime 7627649312089284627930587297945208292322725197697396572109626481647053844629766757843714680316464571692802847563554915157424985439149410785631866959486251773753044514233373055330911949398097304391039464481408882560586767167291821420625650140950639947421609429805197470278257704608641368623429305480968051733 :=
  JacECPP.jsound _ 6556609220891182887654151965304474691341916795934927331545050096200877620156485275441636835547029301504048797124690473226053104847543990623078240530220044556297708792133644006389059158510981680445841785125210554599099668803202384252818634308131776132335403610385280151913604251989452358412255791245013088064
    3779498940675342404152883264085465639909209269380222617936371767682756218078421661291086405514525242208618884404770575121069576545212645670476705739026108852589372387908969751240526924774079617128672882626716873521546212576868325192145349117411778260759668135653516572858452308239123456337441144449801446418
    7492707500206777758076301401200126439951082761840044388518960099611270153594420741582723246981862397767738400624737500951037982279722390302864915074480771823176067368467758181387337480134727002771399919237963648381063529781222308740966239400786789887358956132812121476348578828470224595216213634459854102880
    _ prefix045Link42 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link44 : Nat.Prime 71760924728135989779570965299068519614172198659937106950407365939335482570276845657793667712417298690485889189877924641801054263011517656671224604354846657167467822504332225041399619619214235395119999229517418175285024358942699175595643618498678414559564722705429704027712842780165063622980506015769119541339249 :=
  JacECPP.jsound _ 2681283162707065974597174642213426448450657759658779683279077367582441960621583430346204295294436386336515588957164076315180091555643957962470337896369875554909559435338147049891714659446371328899069733157274141695623096066833924286589516950414652712333513365469231319509496092346536839426261071190036956770139
    64112212163551800034610574609212940059005480989275245298136094564765375894262077601653244358438565733786889172798961639896535720317762469978197765482163150430688365613552406443684772070166693116136028621764014853873401955310380414656926137705217810407828205531807557580452510164202772027931886532221915858837184
    22809460623547947732093531983794513303925582657730047510913699425551195730054555024496284885159993071944109920585668741731179051296265805270650361863153918001064394427527647608038441894270112721277258055867241934162177152418993433017427925577011725328336274214754047450778508854471948671324743406318195601718025
    _ prefix045Link43 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link45 : Nat.Prime 13738183762663697159482279068666987359969061494952274215906862931380124561410153533357291073834136284955149020459705480150409463111853068902646305555065370691200539468214089300577893820457181323856519627668818745435538675749374471585753516531095491572608347648444776202762268365833858671920596906773946469382664691683393 :=
  JacECPP.jsound _ 1791930811575272487695618856627154976211446885983079725531091338967987469013729885623504485759173830537679832179964429921645412220436177699790770614928375752458836557974843524821266950239360631051040816075944061412800442261391955152117799032312771102215427520966706443626752169586935578129419603348107931317908200729927
    5518421475168586501561795008218532514279977761783798163274691646225544407387619321286172434754575649356714268533372460225468634165024675327263857656682181939737705755001276115560502689626396510928749272861320775630461381810830406685623395597394883691981307120438627654761851334568199369265868487673654548927283944238549
    5180722012934603297244230463411717427373757786100915458701035860582248447115748121444810038986631201997546047590347683095849086106349974972308159200994148100243467051018883661432574302997017328684074543522169130904313468899634836900373960416392330931154929765110462810274370528510845339800355597435022304139575367980024
    _ prefix045Link44 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link46 : Nat.Prime 37067213420983123925153688871635497267730284324514650298325761384963616161133717810807840762969064456618046854486658711281502178973500554855332439359010757707859246793516918666223120562607175001344937689264727939463950543975078620387134232313230813657533231328084827342068565923970000559625124038162250335861002127394728296037 :=
  JacECPP.jsound _ 15494556534520986317773424338645091251995139235053750865890247830237728433845969159240033216687840333911319897057597417223288763489435206218260702948360174740245976299165355588291867809901974275615563144840978805527263306720973389992511455349068776123660009997176667846161957793708378668068023106247740118936584728323837471133
    36284862263048716064416299689958755586634323264636053795026297957837680740232716736843385580670067695162623078733862502402786629762342286888726944411960996360265187069920889960730103057206057471337968290191836262384100310168459788208292273252312798097939986860390157343299159852629550863176610462288267467136765972438532510610
    4703707444630777329535967990304950037016075099223546767353170593710668860070876945827069652580114155450613615983729133087599374641348224761219671024931994870937439670990177531258176434718042885029029887267255892024881355958609692969067142601220517628081986110041899933428636135425381109807859700754231081160379108806001637581
    _ prefix045Link45 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link47 : Nat.Prime 1748163919360406090558098274564073322140695669312759937369639558437654065391388399393319386063147017903020325751299798141458205764748233168087188505049665355018057794683302655736861607882805360859201809597343652303794514640096437725789128911232816023156306722148623976972387959203705522618907747016202817930057870016692286006416787 :=
  JacECPP.jsound _ 1572735236897233137124931418503502162812450556468173795079127737405768043961122824352490005134792875865292861785538806714681670379223151089138487262807809415737039719436996205395913899574649691682948343512672213390822222793600679465273648151183403316102178433598552026114913144082699297334473804398546011624885157729167365896160866
    1544525449538210245093140731869696431855354496163604028453262802666344461330738757001511512504396108215895960879093764176020112820421725589090381420280242387119477592983894734525983350403354509794191742379668093520971217249868250412746599581389472964113047292984412544470989184274952657559401297080492431833371050782132865827298100
    680066117399694503269330712641035998832453067319298466045579212048500017534094759773675565225798229278003575431570775283757806096759236095932721986226278788330228666461441101396877684968328855390825589269480264400096761163534697540980739737774043107564315097825765535981304638237654625703896335870173529405284967281376749175136208
    _ prefix045Link46 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link48 : Nat.Prime 6992655677441624362232393098256293288562782677251039749478558233750616261565553597573277544252588071612081303005199192565832823058992932672348754020198661420072231183050802836960529214742043215286997074606812751468221667494156386250977295365171123368479242484568589913389660154986395028956383716712969177765909679058345148348093357 :=
  JacECPP.jsound _ 6992655677441624362232393098256293288562782677251039749478558233750616261565553597573277544252588071612081303005199192565832823058992932672348754020198661420072231183050802836960529214742043215286997074606812751468221667494156386250977295365171123368479242484568589913389660154986395028956383716712969177765844677346363091252925357
    5651000845846299954940901297705378714591377969817872679977661341430758944108032324554574098203262866664134268546474616991429799989946609010517272883649634197774173489981296405048304317515204363834037826709873984661723504601093431938492612487877011429091373449462688131191951624212157616471902516908297096457514146020560779789363692
    3716185202597218994009232275506566210583175539028417138528899916055191894169784871800459226063535146304654830837439598973255426893179214416029402389077338112624020830127355385662693940837394420733344242433976061976685517400471604662036898773148479914249095533649949650219434668697994081859396379766027377581234317456565876849600262
    _ prefix045Link47 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link49 : Nat.Prime 19230354360018722500124663000435213586055492266645858162245317924879855468384226067998089138280311052488999484823851533776226933679785683003220011670069519687246044843825115405032171838709829757952132749510107113735615348760961576374732275418532971998475434988861144380991827412199851803121366069806758494503727179091372727893400630334165802467473 :=
  JacECPP.jsound _ 9046897606416721716500990356078125066090258333230886214771388736637068882707810124228362502738728803118666004415471459117003510600633362622306291321659406598472713612784564589259388874270300687837459863959230636238114559061797341893323805150224146629457333682075536919818563589894593948651961168936255648349588391614336787038222122161256547579990
    4797073088375860835381188060645609337026164509631431780151505191565494421222501855360264813312184913966763683170232933293955850178154520139882856410899702726731750359239245472657279972497767831660885759525214054903834191110821309574017969452803193827884548838908101266863300325219536581010839740607875024740249429302426201627303247161594515627584
    4618174948992114803177637552045891021293520532413666137172623841210537626952635189635654969416132290171305421947581244072664370077672822791085495167423800186756823671748486243449196901760736698685525114688044810178839448260107814909062830118392209839980235690253646658932669747022311932001462904841498946280437858419586537363141417262390980111552
    _ prefix045Link48 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link50 : Nat.Prime 442298150280430617502867249010009912479276322132854737731642312272236675772837199563956050180447154207246988150948585276853219474635070709074060268411598952806659031407977654802288457529175885585833352925937450688476104527205494728381915130287709516505678914629727883180870257743103556666683657083392720187990348844489849431033694483351140937319279 :=
  JacECPP.jsound _ 223594622531547921999602553493062171977308262796277904971042349824389745203255673663821442778010469773613645258055834345557139556467669160667912437629534734267025090997090790313360961891235660688794234547399719025312594825990198106727484931870559548142723811452180330013816690684929250099205648929527141976800768684537078267131934168450332315535851
    169855480645866999905212492519377942937951038867072792954935338493730604008647293742935106173176773075366391393871515963884708634143313844227584760141771047999813301349753567097750565491119598402386741034678011628992864675293654920230512654826587573962385993952150182544349284669804178083195498113694365917300215869646034237467471003777251142827742
    195391666719771022943677505505134803309548207223099202351669959724110897961821292711494978064947799010377677684091787240742113710436272572196060370321062844819333945970673800849101271530125793894415505102466619968503336714197685085352036351455693124479841613313834172146543397685054827692501973079218802310604074385581625864685736062584130613295946
    _ prefix045Link49 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link51 : Nat.Prime 16307905042696289312146732701584002880008785439419290545903545205737206000971799912214077194105375093806421579675153806053485569658569120065967885031378396684641826296262548242315337328334456536735127315567919413361526658729249941358751129477700262608967555751427380310356604971900631420992790601056463794799606586440091299386015254232156232506942993816749602410409 :=
  JacECPP.jsound _ 14043411097699719865377201256518070941644859075139449150854083712072788924193485779277014669961270711355680236743972352689034263004535628926629724355073952397098202355803930693431830518951663619437719947174999904903850201917008132691173339336300968600860598090569542502463597758058977718549930462828080593438248603803476255636645828332030633300918198905353839819370
    790882753120168358899189909033954428651135431356456816965787679007256623725071829890317022557461460470768315592236602887364473428706981988596041118395311821997149899844410923005678103144563735989756906377693413290594850199830153261202344624048598074767721676264995581963989272228929522374309776973704632259256058524946097232451573934215948817864341917292346916900
    723931867230885759375888314649790047466675818265595880246716737601203260845273339231714790117931892062865758664116353604399479902512381998444022772292660314943998837736040637603345069370815297921444395967174966774071563262511771906094362562937071415185934742887029855829834505906148949080791365069131968921419405687001249486383865700123116024304985456027617945283
    _ prefix045Link50 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link52 : Nat.Prime 1761253744611199245711847131771072311040948827457283378957582882219618248104954390519120336963380510131093530604916611053776441523125464967124531583388866841941317239996355210170056428916795493196147672702228295737357587352010581250654727533747848423120681802703024447043349137694899974017572642074047399542410419111633172834725748476952542834789461583279398356099093 :=
  JacECPP.jsound _ 1373087454946770659938154978304474655628458396828282803254782382077780283567667359670755015994227573826801286179360185639663558009380787113986473488666621082131021726615159434258822337855165357643334475009179383942504384312861553911295612495463041990623016831463731235577892194433775113382182175471835217682455765268645882672478375464988784842333650285510556907593436
    1002243774197705972219393640590946562696901610052825593609118899591726601048514201572563955049079784992748243268204277717924778915765521910895085765051235309291752195781516414006237111470803514434156748574287364785384763626086188348876485683726542504738978204507245175017224601834494278864749002678812027125019017007266146495194114707303041583148366190616334444717900
    276671190669439474302219890821429748774029740353460759552436930757494034417157152046808587303975191670951748646344486036109137497481089207003385707908479398526757809991690687203394031230522415097301417666395524628390978330303438181194595784350500114941947461651432869931238805204952433207718188120005291052833910018878271295345885151470550363113211476801518514630268
    _ prefix045Link51 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link53 : Nat.Prime 25424543170034999595264470119501736289163949758964088522128940965471997183761742043151863431445733347119587836554791028436236525002718356561117533838887687851729709352796240909378541975098429275394851154319066518003794602872728736055717678411861267271060966941075814632770356607792864562905017956160321070935634591165084132264046502236658649006556387562307309951796204858922087 :=
  JacECPP.jsound _ 25424543170034999595264470119501736289163949758964088522128940965471997183761742043151863431445733347119587836554791028436236525002718356561117533838887687851729709352796240909378541975098429275394851154319066518003794602872728736055717678411861267271060966941075814632770356607792864562905017956160321070935634591165084132264046502236658649006556387562307309951796201467827303
    21309120609991772257734016545103192621327032093585109452003157041946737889702160565230837386193571823042199496621612475648273728963665579363610138000772150097273609928873899197528084538513330599222792201254003045495520717276224076938991732493748650097250820839274079866509306124948909285100885085490748189405200746557975486181303067542101108743509385595493860112019176220715947
    19306832099291836594324454569154026945398218631918975119923325943605683862174170948947010018351136702706187186919087599980778799472613099751565556802389602636985396517265767595329592509170054188233020495046877891647305206122339718338124538513547986463217191887706246978125595222827709807667345784218420386076938793319801950755642542168622052382807880471485812667761342556845308
    _ prefix045Link52 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link54 : Nat.Prime 101698172680139998381057880478006945156655799035856354088515763861887988735046968172607453725782933388478351346219164113744946100010873426244470135355550751406918837411184963637514167900393989652243831190375249833686828133690034565311314956954542329015248041346871430919734312270723760982570289324652309758685378031360840914131859833957793080612336279202064650212907985040988619 :=
  JacECPP.jsound _ 101698172680139998381057880478006945156655799035856354088515763861887988735046968172607453725782933388478351346219164113744946100010873426244470135355550751406918837411184963637514167900393989652243831190375249833686828133690034565311314956954542329015248041346871430919734312270723760982570289324652309758685378031360840914131859833957793080612336279202064647864630029481564619
    58150887858551892789775216473148731122195136410309835986184974198425733333006704600357403023878315704767389401920803884485350238400957172754200106629717614457379002734920105546411254321020477092670370241403764592718639345461976980570327129515509166803774459231961146959068650119146175815284902715682168790863981129800539597213971490419887362346284543466071792096446822713150826
    64832566926221207070143046629607875820734615413896792715604580892245979623047366384085488877012261233658025229570025890046968478157303045617791734947193913109525463279474162090666477868943092445832085925120883422371964860913466893152341740947501868355162003495869837950288093024974745679763521687209739038418054729782246361448041396976049562061189720390301011272009715368593325
    _ prefix045Link53 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix045Link55 : Nat.Prime 882735046281854050231100471804259301546890490771601323415250488554480264441322181330530319343877189055000341606923424476864512518733197550310288541234141032098180969135188642451535595216580842395397026626452867066681595943461393864732778498371295034606603014056017918097358633110561914006090362023377880185886429266900583563085539973411112701051549010035209298493579698035940268420040840891 :=
  JacECPP.jsound _ 216757552764169688172449487373545883979547582818960551905476704114062732439767987086395643833366877041379160068654606416531963851298806482917178713601213112105547674580240948457613785694446234501116108954401385083939504657193812139528084147365135686030211457553376244872631240484322363078340945374820107331050891440687276484895792267408859403129304970366087016638247757294977760925472587747
    673434792958808525062038501508204196263468446052204168983440373835580610282280318047551825574221745749759057788253070311288081516223068645938066785556171772703680279148442361485846215369947678476393608843297693227668408280499587686010872234707177247207930783213306013038273031338433761742298947039356782976821232463643425620039499586138902579273595046051034847164472049467856316977710235002
    295317111194306077480750049322152454644572460782916710794656837903965829970953544042797483578263800817469198154480580626217640557808414333582233954423693263544453256982455174725011050132179519570444087034014673052961253997049644689450460812161052295185432812240711816020349732882087203141068151654187049609848432818185000856628708910528278308014158047214144575026684850767143064293867569448
    _ prefix045Link54 (by decide +kernel)

private theorem prefix045 : Nat.Prime 882735046281854050231100471804259301546890490771601323415250488554480264441322181330530319343877189055000341606923424476864512518733197550310288541234141032098180969135188642451535595216580842395397026626452867066681595943461393864732778498371295034606603014056017918097358633110561914006090362023377880185886429266900583563085539973411112701051549010035209298493579698035940268420040840891 := prefix045Link55

private theorem prefix047 : Nat.Prime 853 :=
  (valid_prime 0 853 0 (by decide +kernel))

set_option maxRecDepth 14000 in
private theorem prefix049Link0 : Nat.Prime 82664252768481367162380121 :=
  JacECPP.jsound _ 0
    23782249799022537437515430
    2645488903471641942691246
    _ (valid_prime 2 6937285319811811 121247432330951731695216958860323788479001496462734879440995119586326274363030137382945026 (by decide +kernel)) (by decide +kernel)

private theorem prefix049 : Nat.Prime 82664252768481367162380121 := prefix049Link0

private theorem prefix051 : Nat.Prime 8014427 :=
  (valid_prime 1 8014427 34238562594893980549381 (by decide +kernel))

private theorem prefix053 : Nat.Prime 7 :=
  (valid_prime 0 7 0 (by decide +kernel))

private theorem prefix055 : Nat.Prime 7 :=
  (valid_prime 0 7 0 (by decide +kernel))

private theorem prefix057 : Nat.Prime 7 :=
  (valid_prime 0 7 0 (by decide +kernel))

private theorem prefix059 : Nat.Prime 7 :=
  (valid_prime 0 7 0 (by decide +kernel))

private theorem prefix061 : Nat.Prime 6971 :=
  (valid_prime 0 6971 0 (by decide +kernel))

private theorem prefix063 : Nat.Prime 67 :=
  (valid_prime 0 67 0 (by decide +kernel))

private theorem prefix065 : Nat.Prime 663283 :=
  (valid_prime 1 663283 494747878512576741634 (by decide +kernel))

private theorem prefix067 : Nat.Prime 647 :=
  (valid_prime 0 647 0 (by decide +kernel))

private theorem prefix069 : Nat.Prime 632857 :=
  (valid_prime 1 632857 566602405808481353989 (by decide +kernel))

private theorem prefix071 : Nat.Prime 61 :=
  (valid_prime 0 61 0 (by decide +kernel))

private theorem prefix073 : Nat.Prime 6053 :=
  (valid_prime 0 6053 0 (by decide +kernel))

private theorem prefix075 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix077 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix079 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix081 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix083 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix085 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix087 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix089 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix091 : Nat.Prime 5 :=
  (valid_prime 0 5 0 (by decide +kernel))

private theorem prefix093 : Nat.Prime 499 :=
  (valid_prime 0 499 0 (by decide +kernel))

private theorem prefix095 : Nat.Prime 491 :=
  (valid_prime 0 491 0 (by decide +kernel))

private theorem prefix097 : Nat.Prime 482917 :=
  (valid_prime 1 482917 1004569588270914158850 (by decide +kernel))

private theorem prefix099 : Nat.Prime 47 :=
  (valid_prime 0 47 0 (by decide +kernel))

private theorem prefix101 : Nat.Prime 467 :=
  (valid_prime 0 467 0 (by decide +kernel))

private theorem prefix103 : Nat.Prime 46025107622413 :=
  (valid_prime 3 46025107622413 438420299609623131346923614789359375533041607575281429044621163248979739019041383835005698306 (by decide +kernel))

set_option maxRecDepth 14000 in
private theorem prefix105Link0 : Nat.Prime 596320923503284886870262071 :=
  JacECPP.jsound _ 596320923503284883479167287
    264199053847485794764448980
    37569586372761952398959208
    _ (valid_prime 2 433355084483240041 15127796385926840644425466273876662786796088096150075988028322162568529517103895334008798240294682906 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix105Link1 : Nat.Prime 45320390186249240105926703519 :=
  JacECPP.jsound _ 45320325184537258048831535519
    42400510888740299527741277140
    20522064390709944872404010383
    _ prefix105Link0 (by decide +kernel)

private theorem prefix105 : Nat.Prime 45320390186249240105926703519 := prefix105Link1

private theorem prefix107 : Nat.Prime 4463 :=
  (valid_prime 0 4463 0 (by decide +kernel))

private theorem prefix109 : Nat.Prime 43 :=
  (valid_prime 0 43 0 (by decide +kernel))

private theorem prefix111 : Nat.Prime 43 :=
  (valid_prime 0 43 0 (by decide +kernel))

set_option maxRecDepth 14000 in
private theorem prefix113Link0 : Nat.Prime 62937121354637234563 :=
  JacECPP.jsound _ 0
    8207141666966612261
    36160265054906054923
    _ (valid_prime 3 73093229467 47276589136746064224004561056104171075986838771423881796764702326440194 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link1 : Nat.Prime 31491658600863461697480061 :=
  JacECPP.jsound _ 0
    2856185969966074127282244
    19092217420954163895396839
    _ prefix113Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link2 : Nat.Prime 309836967355512497910884576957138876713229 :=
  JacECPP.jsound _ 207575508671602325725872689173526857849094
    16101151791482074865456886217258217328378
    280477901175441177540798399089481631143502
    _ prefix113Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link3 : Nat.Prime 2306289864010204913820770356621127570348776371791021 :=
  JacECPP.jsound _ 1486880899315683678831807282401387685142833921316932
    482837709747489724966677983922240272890320168708568
    1629517385867227094490547292488841024684358198638736
    _ prefix113Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link4 : Nat.Prime 247001636565699599801745303348550357119263903046512718192922789 :=
  JacECPP.jsound _ 80963215703127385132275318391356701586114840932413661156569645
    118624861977148548351386838983536242503070546712764390564625522
    236256665574376237458142345161883550768977874304486490707482987
    _ prefix113Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link5 : Nat.Prime 966295667145805199103001799946273069118118546218136319831005267728466630173 :=
  JacECPP.jsound _ 870826158826450451075497265623761141392225296898500183278985580126844248086
    187105510983743780647374790066383605127508999583166720534523919527803414740
    150949393817800810782062348457857050294078277193195126615365807294568518443
    _ prefix113Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link6 : Nat.Prime 2149656319401702950929188741142461080936120913005540015217186101459149923939227808141253 :=
  JacECPP.jsound _ 0
    262786252792880591468751515530713564834429050604308715169161161945541578434970253217702
    1838090195240891251532108584735486760690842852698956896173022704549226894560909339477151
    _ prefix113Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link7 : Nat.Prime 22250428318324332118856195540244601628295778309058628406881404219794742865532986850553068444219 :=
  JacECPP.jsound _ 0
    123798318730071975966460556253260068694766368522878980068052995838704529247627646261276939231
    9184466502011121423611714485223964101086098694426014612926977292104813171911124021550020879631
    _ prefix113Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link8 : Nat.Prime 22628685599735845764876750864428759855976806540304249842848529465625675771801263083982124376305007 :=
  JacECPP.jsound _ 15467238724153057042699737053624954177796643030442603077267128410218356420611739840309252619127385
    15740524761393680801002035607559740503979397909925650486124268461841058324170106710200717780267009
    15042995070433917673790469697236530049682103862178921575925799572148538113846243063849635304477479
    _ prefix113Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link9 : Nat.Prime 37132541634886536107874504330984373485665140692312254854979770252815344138092038366971953853007541257611 :=
  JacECPP.jsound _ 12095013434327160974445352287100860644205513840563889269572376265215275731259445378877197269413059930002
    3470067388965627716267895787322644387503556203085886359809897142396674626729460079644194994751166638651
    4938223565964901280230190959916068701742826229329768200863809460747507535596466855418182146196111750820
    _ prefix113Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link10 : Nat.Prime 28896283972477258193395184148841722555930212830772550533113723730117220714477876102854654886966997194399183617 :=
  JacECPP.jsound _ 3624916135483904133728571438072549446982672083095161283886268770505410190238692377959401384707772166537128420
    3958004371034917786692474222215428362959897146919562115770111845712031267721823401092400952631325338724368624
    25011579933643112693169936776138220792436363967224721012839485484094343155923077432699890098090288055447593760
    _ prefix113Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link11 : Nat.Prime 9593566278862449720207201137415451888568830659816486777118200387143726246881614070884364109499025867071426794797 :=
  JacECPP.jsound _ 5851466746524391972744742595268286963476269088707040362550725211610610581779621006633115867784941952233713500408
    1275719935795304340216535062897080178128294394433031937608020943288387571552118538851530988736900164601418992805
    5408843751692367008870340891658176091419329233889413120171974874828895702490427814201220647707031140613954269644
    _ prefix113Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link12 : Nat.Prime 19187132557724899440414402274830903777137661319632973554445135308032669266461912372568605536490232316412506032421 :=
  JacECPP.jsound _ 15617398688399453143511688559525907589705623253713826541564843312390923006107020230801309246836770429498002079151
    15601240243135175394182752596189798343482838237901889935526635165553540889259352049168251062292506035801588571306
    9438208457937768444656177323662785071895073968717005305001376638931581719575703935595288252577605105626405440126
    _ prefix113Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link13 : Nat.Prime 20645354632111991797885896847718052464200123579925079544583526786647940526337133091945368968477797428171606488916577 :=
  JacECPP.jsound _ 8623187497954758517889469241727523386224477687650648855393265748093035233745096671163028477096989341087937684000706
    4385964584013201094080413785133646777461589901042385432264800452393639824067943871319520354158834127902275876785451
    18988553799827725987315787441251993600330626879680854231443956315679037219787328644144082368966328157355420814619949
    _ prefix113Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link14 : Nat.Prime 2212168906031856761753032991196928420307845173107544339916977986615000802513841813850059830390602623113326066000541519799794589136041 :=
  JacECPP.jsound _ 0
    1761779437014345725770276678166506401752784695365207781140386652033110267821663011110764492100265642797402122128755425250872218394402
    149435607211644407321746434133318351046102257108794311163176500108091678172165358641542924983913373672440678905557082611676619683108
    _ prefix113Link13 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link15 : Nat.Prime 252183379614163850053468161679462955711637467215981518968110387066934080728311839094342819701257143160223880072507742596469546276584177235335071 :=
  JacECPP.jsound _ 0
    67103196323376939195158007114748681960254643976792204923199450819189438586041546673238173427129004164720689936671298207092297940134423220929962
    176650716495026991197947028958277248251570658721103730331598540435598797513333451429828884211686817093443524848890073277323608718472259195364300
    _ prefix113Link14 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link16 : Nat.Prime 1734265101606604796817700547869666746428930862044304905943695131859305673144204019700179775294332656309243632071142839287934392770996391906821084633 :=
  JacECPP.jsound _ 0
    1099494777353275908512509863627290079413512279846299763071376478115965297311079488301491482185122018617397668669701386478728481469753510897872339042
    533645459907052161421229214790596398095231506549163505011775592606191765103280914908141967676214717709781532049216399983323071447404741690703325194
    _ prefix113Link15 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link17 : Nat.Prime 13209954509685861755318720057241331306551798530909917930635021961311682669426607620735442010841630295907327970117935487723885456057331141389581629410441417 :=
  JacECPP.jsound _ 0
    1648869945826296999301352919116041014132832114591385067050321567205238942507631318029668467972878509175848701891840823435527694082019371306200415546413910
    6017817276408286934211315104525658819109687499208800457967055454235291130262667942304357069014771298305890059156241210628905883481729386914004600054789173
    _ prefix113Link16 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link18 : Nat.Prime 118049490320174773733677231194411662053194718598817514234998532795153566253794614696705286097681935960786594722972109047941970069190552796206435580698693859088353 :=
  JacECPP.jsound _ 63294975059350037407487179617229034654913696552171717232486725310444661046797758089543821291731370885023781394782541953262904605750226563641966687439806300754027
    42071950697577353586340406997059586372089677770964037571832738362229477143931830619497131100842158507229729289795088013847088248989306218350160554287047547991636
    95038417610053485177192811416029861253983625125849386863154200207131572117402793926688261919348597141547850601884940821529904035766208370759154721949250510918640
    _ prefix113Link17 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link19 : Nat.Prime 97966248297067983764924319759642424677634466435636464951815667114278929570578126041554522610956198225851440074337274690238144658139524049923604765757623173946338628581391 :=
  JacECPP.jsound _ 5768411363652719379477534509703187204626002300916501456411028407205203687062026945490570013553037817567299965625641832407841802202083627259971832829760468196453145964198
    95174426756758298508650367531494423295562031768148741536460079179867724339827423946859378401132806491255657521078565836349910226745234050053107723820606393536627644648786
    56833066370110587592338849018088022262977121015035431374894616446728639867719922015889181443939525257044977202227274225844303660019175237368460771445308102463462252386736
    _ prefix113Link18 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link20 : Nat.Prime 254541584547159581775433366378000536432006611064379739162952538484201125531312927359930454527166921072665608197268494472662288348600208636872503793939986974260064042243323606760563 :=
  JacECPP.jsound _ 0
    136256032306760684334530987387593836474840727477689013505467108489396789460897542204901265944272838791765381565890000655579578764141685707963086426865918886508048344243450286642826
    215862801419894649523189293591888304841994272619237148542563999881140167251790323016759689774735636648984393982512146362190236641842316650188258517116909309486203087644828730478972
    _ prefix113Link19 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link21 : Nat.Prime 2228511572710382138443919122639394696462217879868644616371649474429180854026644679036191129334348924907043631056438710791799333939299311311383916818300900486967166801104746145219957937 :=
  JacECPP.jsound _ 2212976460636920673670258659176204078565362111213161709266056303108335655949692507914245407461055469978455443087325303593895000243205706058945887118058145091808965450567034148337939519
    646831650979408462203395095053184399607220736525766388591832964104318058100630153086415460736107524443605773976378690969411343865324342378274314826306116297013175570902797834874565009
    1110887843265111088609594738800744959159660936176194073076726414713106121589047029737521255714548687589045015181116789067697503130862236288923960156671559031233829513458550219648094004
    _ prefix113Link20 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link22 : Nat.Prime 249593296143562799505718941735612206003768402545288197033624741136068255650984204052053406486336605114862313434651145774051226261016893846200717447958703967482670097974289533489228386821 :=
  JacECPP.jsound _ 249593296143562799505718941735612206003768402545288197033624741136068255650984204052053406486336605114862313434651145774051226261016893846200717447958703967482670097974289531136368546309
    76137128706865672999904905579138470358706126985355962917064696995394935426686275145693032066824858170000523181465500073199055804224934590789640380413872228416729187302437325621546699137
    187057795312475405401913673884978025519584817567122860258891569582406056596562968834812389600515611863275217535837652232740097198045424072123835320037933048742034817246395680667319572707
    _ prefix113Link21 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link23 : Nat.Prime 22894693868656728473060587087524236432313668028674195737500330254929268954353479069286754870178986725878234355816884940246914486240166529658242485462087224539687227169315496965508215151650051 :=
  JacECPP.jsound _ 17956896731632557427601026595566861519081954549070472474516680727048849621577408181301536206690871580558674350902231630196106355426439657485867794285100391980259763028506308963178880596408360
    2389181350888312132681365480708805548097064116446651995201622317191230990792303767947734208771637345836783453264895781210740467914458285721420649154345594477977115892135717032467472107445373
    17539815572309574858369447636146165234819173096438102801433340866745684930159263117628302263142774722055743689153273121704684913346187599100133688938500583071290901782164131439378267405121786
    _ prefix113Link22 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link24 : Nat.Prime 970735020031045287257768892511027624730099524415785899270014002809001003664587512537758406495588995724681932881392697329530947890764678458135703034369216440818352597428351265483023775312722401041 :=
  JacECPP.jsound _ 140150345018456801597900931602876536972616384340037949447358782532161055572527628541267676769781678801976770659474091566678489898398613525282462952698568718099057936839444014571910147219860298397
    459193900521105640238143718573240093952546899017804268451096233271448751058765971376694113809664404326097233617896470452796642543537375258779068322215637104981592874808933656083646190524661606775
    344701739341668992208200639160279001617391039788344770778455936883877543706539587149231829511791636288609343384642451941745852281545595184438380851074501125935339848305397825000578477320349629075
    _ prefix113Link23 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link25 : Nat.Prime 58244101201862717235466133550661657483805971464947153956200840168540060219875250752265504389735339447643376444419540331116964002858069262727192300222904926906621008419952962709368936207739266524021 :=
  JacECPP.jsound _ 35631061112319646119656338119252161806951776782360195313495968498704584305710101597046850972461931625169327172057707282230506749249330550797231529714953123841960604290066598579972883176361378444663
    5575288451470634914343547505138472451586077474122073342910376408111152665717775332189435047276630481638428614041096403866478218152114045053586710372194791123995843197421354565940130702689344211853
    23301062474143027255463979643082256985830985415744142706476855424189211278806014024662291482073059250168105457798761939529653339129033671032242247913304370516414985096366622032544561280791213079354
    _ prefix113Link24 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link26 : Nat.Prime 94550665478441225039831524355476985658267666737711346972306985386005097821679121263226269154404492882903232979258742494226735067541918296994062915114041167381283355925735607979881258408213772940704357026680787137 :=
  JacECPP.jsound _ 73827106045253326893332978006677128073411384835571816786913665750562335638328684949700666086897909616938828073880928815527525317845999710271435092189646558515657863375039911930289094077844019565932457401851859738
    14957361837404525760575293032593180220263410472901545663961693190684028264369920837799793849174872038559737912526807780726818024476637431235714129387443286170285533385456915998195282470241590791856289554529195715
    9759910178834954037074859237151375304795587410512951240843295223187794741658912060277328141869591967560841688156316892474411304361465889978819910253433331003485501250446133554882436426010442528639755408040613544
    _ prefix113Link25 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix113Link27 : Nat.Prime 4272271819643366753424787428002227596968824521543487212943691134666640345072571094278878971741767010913982578100330907340718718854546430932200104692599259027896155237720240579408510545841806076371511432057478140702097 :=
  JacECPP.jsound _ 3313934342795373236926838971612093525296592255067444849722261543204368784458631965925001794466332196463315164616998400037976496898780173876260200225908630832132878751482321303516226237094666049413443125943152579602388
    3058565475111881813261030746748856803833762460559896207771658416645043271554811267524229108428474923528988679858890613414674613817177652714485103206987027758081938133556996913827368550698801719599013193061838789433458
    414104596240573122063399044550849651769051414295450527559823662233747526808156402359011233534493425217748319087010511924629386156429816148902558452430102755301113654790995489203465265898635635306954623558004396144227
    _ prefix113Link26 (by decide +kernel)

private theorem prefix113 : Nat.Prime 4272271819643366753424787428002227596968824521543487212943691134666640345072571094278878971741767010913982578100330907340718718854546430932200104692599259027896155237720240579408510545841806076371511432057478140702097 := prefix113Link27

private theorem prefix115 : Nat.Prime 421 :=
  (valid_prime 0 421 0 (by decide +kernel))

private theorem prefix117 : Nat.Prime 41 :=
  (valid_prime 0 41 0 (by decide +kernel))

private theorem prefix119 : Nat.Prime 409 :=
  (valid_prime 0 409 0 (by decide +kernel))

set_option maxRecDepth 14000 in
private theorem prefix121Link0 : Nat.Prime 40430565336691853983940167 :=
  JacECPP.jsound _ 0
    5306250259063413483261125
    6636911296327269805187312
    _ (valid_prime 4 46251852967327027 6042608883655590448583477754780409589536171030457765355318651445554788859620554347156241502980896652005251609152933378160277234032789948863284600946946 (by decide +kernel)) (by decide +kernel)

private theorem prefix121 : Nat.Prime 40430565336691853983940167 := prefix121Link0

private theorem prefix123 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix125 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix127 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix129 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix131 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix133 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix135 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix137 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix139 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix141 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix143 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix145 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix147 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix149 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix151 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix153 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix155 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix157 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix159 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix161 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix163 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix165 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix167 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix169 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix171 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix173 : Nat.Prime 3 :=
  (valid_prime 0 3 0 (by decide +kernel))

private theorem prefix175 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix177 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix179 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix181 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix183 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix185 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix187 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix189 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix191 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix193 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix195 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix197 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix199 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix201 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix203 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix205 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix207 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix209 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix211 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix213 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix215 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix217 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix219 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix221 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix223 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix225 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix227 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix229 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix231 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix233 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix235 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix237 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix239 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix241 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix243 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix245 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix247 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix249 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix251 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix253 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix255 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix257 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix259 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix261 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix263 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix265 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix267 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix269 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix271 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix273 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix275 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix277 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix279 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix281 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix283 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix285 : Nat.Prime 2 :=
  (valid_prime 0 2 0 (by decide +kernel))

private theorem prefix287 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix289 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix291 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix293 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix295 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix297 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix299 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix301 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

private theorem prefix303 : Nat.Prime 19 :=
  (valid_prime 0 19 0 (by decide +kernel))

def Result (n : ℕ) : Prop :=
  ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
    (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
    n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

private theorem of_bounds (n k p : ℕ) (hp : p.Prime)
    (bounds : 1 ≤ k ∧ (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n) : Result n :=
  ⟨k, p, bounds.1, hp, bounds.2⟩

private theorem row003 : Result 3 :=
  of_bounds 3 39 _ prefix003 (by decide +kernel)

private theorem row009 : Result 9 :=
  of_bounds 9 1 _ prefix009 (by decide +kernel)

private theorem row011 : Result 11 :=
  of_bounds 11 1 _ prefix011 (by decide +kernel)

private theorem row013 : Result 13 :=
  of_bounds 13 1 _ prefix013 (by decide +kernel)

private theorem row015 : Result 15 :=
  of_bounds 15 2 _ prefix015 (by decide +kernel)

private theorem row017 : Result 17 :=
  of_bounds 17 3 _ prefix017 (by decide +kernel)

private theorem row019 : Result 19 :=
  of_bounds 19 3 _ prefix019 (by decide +kernel)

private theorem row021 : Result 21 :=
  of_bounds 21 5 _ prefix021 (by decide +kernel)

private theorem row023 : Result 23 :=
  of_bounds 23 19 _ prefix023 (by decide +kernel)

private theorem row025 : Result 25 :=
  of_bounds 25 2 _ prefix025 (by decide +kernel)

private theorem row027 : Result 27 :=
  of_bounds 27 5 _ prefix027 (by decide +kernel)

private theorem row029 : Result 29 :=
  of_bounds 29 4 _ prefix029 (by decide +kernel)

private theorem row031 : Result 31 :=
  of_bounds 31 2 _ prefix031 (by decide +kernel)

private theorem row033 : Result 33 :=
  of_bounds 33 2 _ prefix033 (by decide +kernel)

private theorem row035 : Result 35 :=
  of_bounds 35 4 _ prefix035 (by decide +kernel)

private theorem row037 : Result 37 :=
  of_bounds 37 19 _ prefix037 (by decide +kernel)

private theorem row039 : Result 39 :=
  of_bounds 39 6 _ prefix039 (by decide +kernel)

private theorem row041 : Result 41 :=
  of_bounds 41 28 _ prefix041 (by decide +kernel)

private theorem row043 : Result 43 :=
  of_bounds 43 128 _ prefix043 (by decide +kernel)

private theorem row045 : Result 45 :=
  of_bounds 45 391 _ prefix045 (by decide +kernel)

private theorem row047 : Result 47 :=
  of_bounds 47 4 _ prefix047 (by decide +kernel)

private theorem row049 : Result 49 :=
  of_bounds 49 27 _ prefix049 (by decide +kernel)

private theorem row051 : Result 51 :=
  of_bounds 51 8 _ prefix051 (by decide +kernel)

private theorem row053 : Result 53 :=
  of_bounds 53 2 _ prefix053 (by decide +kernel)

private theorem row055 : Result 55 :=
  of_bounds 55 2 _ prefix055 (by decide +kernel)

private theorem row057 : Result 57 :=
  of_bounds 57 2 _ prefix057 (by decide +kernel)

private theorem row059 : Result 59 :=
  of_bounds 59 2 _ prefix059 (by decide +kernel)

private theorem row061 : Result 61 :=
  of_bounds 61 5 _ prefix061 (by decide +kernel)

private theorem row063 : Result 63 :=
  of_bounds 63 3 _ prefix063 (by decide +kernel)

private theorem row065 : Result 65 :=
  of_bounds 65 7 _ prefix065 (by decide +kernel)

private theorem row067 : Result 67 :=
  of_bounds 67 4 _ prefix067 (by decide +kernel)

private theorem row069 : Result 69 :=
  of_bounds 69 7 _ prefix069 (by decide +kernel)

private theorem row071 : Result 71 :=
  of_bounds 71 3 _ prefix071 (by decide +kernel)

private theorem row073 : Result 73 :=
  of_bounds 73 5 _ prefix073 (by decide +kernel)

private theorem row075 : Result 75 :=
  of_bounds 75 2 _ prefix075 (by decide +kernel)

private theorem row077 : Result 77 :=
  of_bounds 77 2 _ prefix077 (by decide +kernel)

private theorem row079 : Result 79 :=
  of_bounds 79 2 _ prefix079 (by decide +kernel)

private theorem row081 : Result 81 :=
  of_bounds 81 2 _ prefix081 (by decide +kernel)

private theorem row083 : Result 83 :=
  of_bounds 83 2 _ prefix083 (by decide +kernel)

private theorem row085 : Result 85 :=
  of_bounds 85 2 _ prefix085 (by decide +kernel)

private theorem row087 : Result 87 :=
  of_bounds 87 2 _ prefix087 (by decide +kernel)

private theorem row089 : Result 89 :=
  of_bounds 89 2 _ prefix089 (by decide +kernel)

private theorem row091 : Result 91 :=
  of_bounds 91 2 _ prefix091 (by decide +kernel)

private theorem row093 : Result 93 :=
  of_bounds 93 4 _ prefix093 (by decide +kernel)

private theorem row095 : Result 95 :=
  of_bounds 95 4 _ prefix095 (by decide +kernel)

private theorem row097 : Result 97 :=
  of_bounds 97 7 _ prefix097 (by decide +kernel)

private theorem row099 : Result 99 :=
  of_bounds 99 3 _ prefix099 (by decide +kernel)

private theorem row101 : Result 101 :=
  of_bounds 101 4 _ prefix101 (by decide +kernel)

private theorem row103 : Result 103 :=
  of_bounds 103 15 _ prefix103 (by decide +kernel)

private theorem row105 : Result 105 :=
  of_bounds 105 30 _ prefix105 (by decide +kernel)

private theorem row107 : Result 107 :=
  of_bounds 107 5 _ prefix107 (by decide +kernel)

private theorem row109 : Result 109 :=
  of_bounds 109 3 _ prefix109 (by decide +kernel)

private theorem row111 : Result 111 :=
  of_bounds 111 3 _ prefix111 (by decide +kernel)

private theorem row113 : Result 113 :=
  of_bounds 113 218 _ prefix113 (by decide +kernel)

private theorem row115 : Result 115 :=
  of_bounds 115 4 _ prefix115 (by decide +kernel)

private theorem row117 : Result 117 :=
  of_bounds 117 3 _ prefix117 (by decide +kernel)

private theorem row119 : Result 119 :=
  of_bounds 119 4 _ prefix119 (by decide +kernel)

private theorem row121 : Result 121 :=
  of_bounds 121 27 _ prefix121 (by decide +kernel)

private theorem row123 : Result 123 :=
  of_bounds 123 2 _ prefix123 (by decide +kernel)

private theorem row125 : Result 125 :=
  of_bounds 125 2 _ prefix125 (by decide +kernel)

private theorem row127 : Result 127 :=
  of_bounds 127 2 _ prefix127 (by decide +kernel)

private theorem row129 : Result 129 :=
  of_bounds 129 2 _ prefix129 (by decide +kernel)

private theorem row131 : Result 131 :=
  of_bounds 131 2 _ prefix131 (by decide +kernel)

private theorem row133 : Result 133 :=
  of_bounds 133 2 _ prefix133 (by decide +kernel)

private theorem row135 : Result 135 :=
  of_bounds 135 2 _ prefix135 (by decide +kernel)

private theorem row137 : Result 137 :=
  of_bounds 137 2 _ prefix137 (by decide +kernel)

private theorem row139 : Result 139 :=
  of_bounds 139 2 _ prefix139 (by decide +kernel)

private theorem row141 : Result 141 :=
  of_bounds 141 2 _ prefix141 (by decide +kernel)

private theorem row143 : Result 143 :=
  of_bounds 143 2 _ prefix143 (by decide +kernel)

private theorem row145 : Result 145 :=
  of_bounds 145 2 _ prefix145 (by decide +kernel)

private theorem row147 : Result 147 :=
  of_bounds 147 2 _ prefix147 (by decide +kernel)

private theorem row149 : Result 149 :=
  of_bounds 149 2 _ prefix149 (by decide +kernel)

private theorem row151 : Result 151 :=
  of_bounds 151 2 _ prefix151 (by decide +kernel)

private theorem row153 : Result 153 :=
  of_bounds 153 2 _ prefix153 (by decide +kernel)

private theorem row155 : Result 155 :=
  of_bounds 155 2 _ prefix155 (by decide +kernel)

private theorem row157 : Result 157 :=
  of_bounds 157 2 _ prefix157 (by decide +kernel)

private theorem row159 : Result 159 :=
  of_bounds 159 2 _ prefix159 (by decide +kernel)

private theorem row161 : Result 161 :=
  of_bounds 161 2 _ prefix161 (by decide +kernel)

private theorem row163 : Result 163 :=
  of_bounds 163 2 _ prefix163 (by decide +kernel)

private theorem row165 : Result 165 :=
  of_bounds 165 2 _ prefix165 (by decide +kernel)

private theorem row167 : Result 167 :=
  of_bounds 167 2 _ prefix167 (by decide +kernel)

private theorem row169 : Result 169 :=
  of_bounds 169 2 _ prefix169 (by decide +kernel)

private theorem row171 : Result 171 :=
  of_bounds 171 2 _ prefix171 (by decide +kernel)

private theorem row173 : Result 173 :=
  of_bounds 173 2 _ prefix173 (by decide +kernel)

private theorem row175 : Result 175 :=
  of_bounds 175 2 _ prefix175 (by decide +kernel)

private theorem row177 : Result 177 :=
  of_bounds 177 2 _ prefix177 (by decide +kernel)

private theorem row179 : Result 179 :=
  of_bounds 179 2 _ prefix179 (by decide +kernel)

private theorem row181 : Result 181 :=
  of_bounds 181 2 _ prefix181 (by decide +kernel)

private theorem row183 : Result 183 :=
  of_bounds 183 2 _ prefix183 (by decide +kernel)

private theorem row185 : Result 185 :=
  of_bounds 185 2 _ prefix185 (by decide +kernel)

private theorem row187 : Result 187 :=
  of_bounds 187 2 _ prefix187 (by decide +kernel)

private theorem row189 : Result 189 :=
  of_bounds 189 2 _ prefix189 (by decide +kernel)

private theorem row191 : Result 191 :=
  of_bounds 191 2 _ prefix191 (by decide +kernel)

private theorem row193 : Result 193 :=
  of_bounds 193 2 _ prefix193 (by decide +kernel)

private theorem row195 : Result 195 :=
  of_bounds 195 2 _ prefix195 (by decide +kernel)

private theorem row197 : Result 197 :=
  of_bounds 197 2 _ prefix197 (by decide +kernel)

private theorem row199 : Result 199 :=
  of_bounds 199 2 _ prefix199 (by decide +kernel)

private theorem row201 : Result 201 :=
  of_bounds 201 2 _ prefix201 (by decide +kernel)

private theorem row203 : Result 203 :=
  of_bounds 203 2 _ prefix203 (by decide +kernel)

private theorem row205 : Result 205 :=
  of_bounds 205 2 _ prefix205 (by decide +kernel)

private theorem row207 : Result 207 :=
  of_bounds 207 2 _ prefix207 (by decide +kernel)

private theorem row209 : Result 209 :=
  of_bounds 209 2 _ prefix209 (by decide +kernel)

private theorem row211 : Result 211 :=
  of_bounds 211 2 _ prefix211 (by decide +kernel)

private theorem row213 : Result 213 :=
  of_bounds 213 2 _ prefix213 (by decide +kernel)

private theorem row215 : Result 215 :=
  of_bounds 215 2 _ prefix215 (by decide +kernel)

private theorem row217 : Result 217 :=
  of_bounds 217 2 _ prefix217 (by decide +kernel)

private theorem row219 : Result 219 :=
  of_bounds 219 2 _ prefix219 (by decide +kernel)

private theorem row221 : Result 221 :=
  of_bounds 221 2 _ prefix221 (by decide +kernel)

private theorem row223 : Result 223 :=
  of_bounds 223 2 _ prefix223 (by decide +kernel)

private theorem row225 : Result 225 :=
  of_bounds 225 2 _ prefix225 (by decide +kernel)

private theorem row227 : Result 227 :=
  of_bounds 227 2 _ prefix227 (by decide +kernel)

private theorem row229 : Result 229 :=
  of_bounds 229 2 _ prefix229 (by decide +kernel)

private theorem row231 : Result 231 :=
  of_bounds 231 2 _ prefix231 (by decide +kernel)

private theorem row233 : Result 233 :=
  of_bounds 233 2 _ prefix233 (by decide +kernel)

private theorem row235 : Result 235 :=
  of_bounds 235 2 _ prefix235 (by decide +kernel)

private theorem row237 : Result 237 :=
  of_bounds 237 2 _ prefix237 (by decide +kernel)

private theorem row239 : Result 239 :=
  of_bounds 239 2 _ prefix239 (by decide +kernel)

private theorem row241 : Result 241 :=
  of_bounds 241 2 _ prefix241 (by decide +kernel)

private theorem row243 : Result 243 :=
  of_bounds 243 2 _ prefix243 (by decide +kernel)

private theorem row245 : Result 245 :=
  of_bounds 245 2 _ prefix245 (by decide +kernel)

private theorem row247 : Result 247 :=
  of_bounds 247 2 _ prefix247 (by decide +kernel)

private theorem row249 : Result 249 :=
  of_bounds 249 2 _ prefix249 (by decide +kernel)

private theorem row251 : Result 251 :=
  of_bounds 251 2 _ prefix251 (by decide +kernel)

private theorem row253 : Result 253 :=
  of_bounds 253 2 _ prefix253 (by decide +kernel)

private theorem row255 : Result 255 :=
  of_bounds 255 2 _ prefix255 (by decide +kernel)

private theorem row257 : Result 257 :=
  of_bounds 257 2 _ prefix257 (by decide +kernel)

private theorem row259 : Result 259 :=
  of_bounds 259 2 _ prefix259 (by decide +kernel)

private theorem row261 : Result 261 :=
  of_bounds 261 2 _ prefix261 (by decide +kernel)

private theorem row263 : Result 263 :=
  of_bounds 263 2 _ prefix263 (by decide +kernel)

private theorem row265 : Result 265 :=
  of_bounds 265 2 _ prefix265 (by decide +kernel)

private theorem row267 : Result 267 :=
  of_bounds 267 2 _ prefix267 (by decide +kernel)

private theorem row269 : Result 269 :=
  of_bounds 269 2 _ prefix269 (by decide +kernel)

private theorem row271 : Result 271 :=
  of_bounds 271 2 _ prefix271 (by decide +kernel)

private theorem row273 : Result 273 :=
  of_bounds 273 2 _ prefix273 (by decide +kernel)

private theorem row275 : Result 275 :=
  of_bounds 275 2 _ prefix275 (by decide +kernel)

private theorem row277 : Result 277 :=
  of_bounds 277 2 _ prefix277 (by decide +kernel)

private theorem row279 : Result 279 :=
  of_bounds 279 2 _ prefix279 (by decide +kernel)

private theorem row281 : Result 281 :=
  of_bounds 281 2 _ prefix281 (by decide +kernel)

private theorem row283 : Result 283 :=
  of_bounds 283 2 _ prefix283 (by decide +kernel)

private theorem row285 : Result 285 :=
  of_bounds 285 2 _ prefix285 (by decide +kernel)

private theorem row287 : Result 287 :=
  of_bounds 287 3 _ prefix287 (by decide +kernel)

private theorem row289 : Result 289 :=
  of_bounds 289 3 _ prefix289 (by decide +kernel)

private theorem row291 : Result 291 :=
  of_bounds 291 3 _ prefix291 (by decide +kernel)

private theorem row293 : Result 293 :=
  of_bounds 293 3 _ prefix293 (by decide +kernel)

private theorem row295 : Result 295 :=
  of_bounds 295 3 _ prefix295 (by decide +kernel)

private theorem row297 : Result 297 :=
  of_bounds 297 3 _ prefix297 (by decide +kernel)

private theorem row299 : Result 299 :=
  of_bounds 299 3 _ prefix299 (by decide +kernel)

private theorem row301 : Result 301 :=
  of_bounds 301 3 _ prefix301 (by decide +kernel)

private theorem row303 : Result 303 :=
  of_bounds 303 3 _ prefix303 (by decide +kernel)

/-- The first `len` odd-spaced entries starting at `a`. -/
private def All : ℕ → ℕ → Prop
  | _, 0 => True
  | a, len+1 => Result a ∧ All (a+2) len

private theorem from_all (a len : ℕ) (h : All a len) (i : ℕ) (hi : i < len) :
    Result (a + 2*i) := by
  induction len generalizing a i with
  | zero => omega
  | succ len ih =>
    rw [All] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [show a + 2 * (i+1) = (a+2) + 2*i by omega]
      exact ih (a+2) h.2 i (by omega)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private theorem chain : All 9 148 :=
  ⟨
    row009, row011, row013, row015, row017, row019, row021, row023,
    row025, row027, row029, row031, row033, row035, row037, row039,
    row041, row043, row045, row047, row049, row051, row053, row055,
    row057, row059, row061, row063, row065, row067, row069, row071,
    row073, row075, row077, row079, row081, row083, row085, row087,
    row089, row091, row093, row095, row097, row099, row101, row103,
    row105, row107, row109, row111, row113, row115, row117, row119,
    row121, row123, row125, row127, row129, row131, row133, row135,
    row137, row139, row141, row143, row145, row147, row149, row151,
    row153, row155, row157, row159, row161, row163, row165, row167,
    row169, row171, row173, row175, row177, row179, row181, row183,
    row185, row187, row189, row191, row193, row195, row197, row199,
    row201, row203, row205, row207, row209, row211, row213, row215,
    row217, row219, row221, row223, row225, row227, row229, row231,
    row233, row235, row237, row239, row241, row243, row245, row247,
    row249, row251, row253, row255, row257, row259, row261, row263,
    row265, row267, row269, row271, row273, row275, row277, row279,
    row281, row283, row285, row287, row289, row291, row293, row295,
    row297, row299, row301, row303,
    trivial⟩

theorem for_odd (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 303) (ho : Odd n)
    (h5 : n ≠ 5) (h7 : n ≠ 7) : Result n := by
  obtain ⟨j,rfl⟩ := ho
  by_cases e : 2*j+1 = 3
  · rw [e]
    exact row003
  · rw [show 2*j+1 = 9 + 2*(j-4) by omega]
    exact from_all 9 148 chain (j-4) (by omega)

end PrefixCert

theorem OMA.solution : OMA.R_oeis_a095189_R1_H2_R1.H1 := by
  intro n hl hu ho h5 h7
  exact PrefixCert.for_odd n hl hu ho h5 h7
