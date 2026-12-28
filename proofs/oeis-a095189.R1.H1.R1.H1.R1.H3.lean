import OMAReductions.R_oeis_a095189_R1_H1_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A095189/a095189.txt (Robert G. Wilson v)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373041
/-!
# The three specified prime prefixes at n = 38, 42 and 46

The reduction already checks the bounding power inequalities. For each
integer below, PARI/GP supplied a chain of candidate points. The kernel
checks their orders one link at a time, with a Lucas proof at the bottom.
No external primality assertion is assumed.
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
private theorem prefix038Link0 : Nat.Prime 1008806524134140612824740653 :=
  JacECPP.jsound _ 1008806524134140612824740652
    683684963654593510817311163
    152587574855650341997327344
    _ (valid_prime 3 892133753433817 2967686722933037057283925160102730657136620168100340049674250007960897969235695878405 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link1 : Nat.Prime 8378009055698948599632084935555717 :=
  JacECPP.jsound _ 8378009055698948599632084935555716
    3307217991623128405002255945741313
    7749471489578692552182862444357280
    _ prefix038Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link2 : Nat.Prime 190348582493616547565095815108618681919813016208303642181 :=
  JacECPP.jsound _ 121275063063192657301372075672345074418065734706938896534
    76403457382076829036650081409481441675957590754781433436
    37056127596711962115889041055329727378276222106989128816
    _ prefix038Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link3 : Nat.Prime 26513280401268413941059325803394425242852440894154454214608202691 :=
  JacECPP.jsound _ 26513280401268413941059325803394425242852440894154451861748362179
    11738929811955184672627262285106604074296216015495597799422290144
    21313706303517736896176640992918433991268188889216010807903798179
    _ prefix038Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link4 : Nat.Prime 399157436441095971882648149970103077841093425951278996253334435124329 :=
  JacECPP.jsound _ 74040891351501239902779843825927190639909458277710327824998056256547
    335158673995536696274885310473300753909792389475600723239871614144342
    223594768889879777741206579296662611186907814510570634263069715172833
    _ prefix038Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link5 : Nat.Prime 3991574364410959718826481499701030752359353196380378062554023702638617 :=
  JacECPP.jsound _ 3567476202059246184146668170772922358532296103282646314790140858506242
    3978253145525452951297757340178352914788362152428113337520571335130203
    3130126133663612256501357120634749230342277084322393488271948133076902
    _ prefix038Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link6 : Nat.Prime 437820532143159244642087476776464440454446180716043621325932875847193421398018950908165159573 :=
  JacECPP.jsound _ 437820532143159244642087476776464440454446180716043621325932875847193421398018950904774064789
    73603859812908420959699691563938575828757995677302923981902973282469487988580198671135741089
    426320913538425647386164857346562102671369055354545611805578499823810661577216979498695487374
    _ prefix038Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link7 : Nat.Prime 25078584245272618830632027418543992699024189907859527595722923742026519994599680344647843012025657619 :=
  JacECPP.jsound _ 22173247734004645584980748827416719761462199726460058543513306297899469165656575937097586821836629291
    22497526486883458990682563619221042644036574431129943846029175681216180043252170895103050952384306112
    8156892402640961823365163074804669473303396460395623203566086100276102022277025307309541690053390449
    _ prefix038Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link8 : Nat.Prime 13517356908201941549710662778595212064774038360336278598982474175677349692920674268739366611666095330859 :=
  JacECPP.jsound _ 13517356908201941549710662778595212064774038360336278598982474175677349692920674268739366609313235490347
    4990818580424854311733134741426660497117406546994605149375876426801460942894151627654966984574628367024
    9805993112241226141782540628764524718271252644346904310534496688842712978781564478854787464661264650206
    _ prefix038Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link9 : Nat.Prime 973249697390539791579167720058855268663730761944212119923263994275177582757053580967700192016968540665567 :=
  JacECPP.jsound _ 973249697390539791579167720058855268663730761944212119923263994275177582757053580967700192016968488997692
    260952860000412547070843017361627346187794879524664209647568763790546721430372406239948761148856807447042
    215689136011155542679799238842938652494749873780511572973662696549618926668830691732225446005442160904713
    _ prefix038Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link10 : Nat.Prime 17799763715575582248191398432156404008590971905197695466727176110132755547138912302194657149515386920296036167 :=
  JacECPP.jsound _ 0
    7862123331684292762362147410108511068671372655898151712063722180417539466958539717741051616374755888666272201
    15322674364729593832226699967131497388262164763329429419500114360768303251179810929642457625018204683072872999
    _ prefix038Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link11 : Nat.Prime 5693147750442902537619605377474421908818598878182855045243833931105091565105246844387675806802877013472478055364308033 :=
  JacECPP.jsound _ 0
    1504614025200175362109026347183318885766231389485994601950107687405780234269233695353339411223417470099317771264750434
    4807668103469363899505535031227670002213136268697304486696346719473285561415906818179779959898738336379607777418586397
    _ prefix038Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link12 : Nat.Prime 3484206423271056353023198491014346208196982513447907287689228127698190160871144265680312585192742625593212075154124015057 :=
  JacECPP.jsound _ 2638863291929534740344420611732428334313847718667350379184285284746960251896490763944158542061063987359648875166237103816
    821947259806297673018898552671547347083492304946921906964677417578138776457526551493068385316597399688605544886544743675
    3158994518956347871569604482251442802503988505685824007107481048576308384463532988285178684258071180575322078666952716516
    _ prefix038Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link13 : Nat.Prime 87105160581776408825579962275358655204924562836197682192230685775722722797119212763600623738366766521605745608393012608129 :=
  JacECPP.jsound _ 15580479339283060833806452071668589927934936545981701174051925048670673371329803218107140524357947066855133331187978542409
    30135796639777890926054379872922344370889863725585058166264358103760996759257699532638001930339386771618368776181192035859
    81148509628896712087294703833974244354962981335951453283805929421691238197322216786554034194721969919455663704783018620816
    _ prefix038Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link14 : Nat.Prime 255181187916518204661607243562796107680622081095416661005986403543019865561440537676224355139466441001167759274364910336615593509 :=
  JacECPP.jsound _ 255181187916518204661607243562796107680622081095416661005986403543019865561440537676224355139466441001167759274364910336615593508
    137628872598592675487995638498594660213207442471401613674204882233687278383538741796819713980324092366987716267768240381072951862
    67671220665883612224379177066325636290180101507545637527923297223238126204125687363216756688814949525347848970293388160488506563
    _ prefix038Link13 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link15 : Nat.Prime 1412702960438502269426621305728637150216322929466552077828699196953690064963208755014750318979537490356332199847685182841344367630827251 :=
  JacECPP.jsound _ 696966671545437928178962971038354023566288675636981604812325366268799674791934476487146084644863504960916386543211057643090134387154844
    557176690463911704956140945850835475707622622252148472470761584010933353429188545795226734702509448179653210481130733919472224891498373
    188442404389736090193347400804627624080487692865949236156612772451667149254964756900850529278164809384288131076937518119428848005019021
    _ prefix038Link14 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link16 : Nat.Prime 7457079719941073694372668958206126774760380052252847132505793294047778671435778018439604496140800621059524047431614747939800972969070140421731 :=
  JacECPP.jsound _ 6978642650411387699647265185231045605202802703424380348435302695665452094113117874903275745270157895011258065714894612888424628605865257477079
    2852724481136501369372584981844358287896311376596993066052756960667937211903158126441730675758399548661124253368735601911913205031298135368963
    4868941431191343476015730990206425118425084036430782186545142508080159571485853359884230160831994227364006503882382351072251724388413753163127
    _ prefix038Link15 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link17 : Nat.Prime 16742907338955305294561252214190929799283876222391577072424717881327009909045405654650434774882996922681844656058667599301499353134112204702528494633749242743429777 :=
  JacECPP.jsound _ 0
    3129580100727451555850174155852901256942693011783041592813116532117025398776162523434835726188239088199378694208709226762794676551280342383858863304737666908455626
    6704022904644359262507839792113577342027085121349663263828501489642972238515248712183011453690060211062357523455202175787040123315403245700656570786895130705691091
    _ prefix038Link16 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix038Link18 : Nat.Prime 1004574440337318317673675132851455787957032573343494624345483072879620594542724339240122315436588750116404933578781547109425854888195460912926882764086636918781939509 :=
  JacECPP.jsound _ 1004574440337318317673675132851455787957032573343494624345483072879620594542724339240122315436588750116404933578781547109425854888195460912926882764086636915390844725
    814788779605978972798896035826706553858470575035890504264571507046453654387331891062428864313603981181116004430876160434551911106270078160899882283270863719926754929
    280785315714102211680245882889658624435137760763985465933482707305712391594422445285382811309844908976357252213998686175717472106285057717545316320470627655352282237
    _ prefix038Link17 (by decide +kernel)

private theorem prefix038 : Nat.Prime 1004574440337318317673675132851455787957032573343494624345483072879620594542724339240122315436588750116404933578781547109425854888195460912926882764086636918781939509 := prefix038Link18

set_option maxRecDepth 14000 in
private theorem prefix042Link0 : Nat.Prime 39339975871890398017 :=
  JacECPP.jsound _ 0
    13096725684424402332
    8751412361191788832
    _ (valid_prime 2 5638936128937 3106548776403410353521644035690216864181287938216595999528098840847 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link1 : Nat.Prime 4977378214374716362056235559313991 :=
  JacECPP.jsound _ 0
    2943299353816937789529640639028231
    3058932132166135830227676570212630
    _ prefix042Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link2 : Nat.Prime 278429495227990471706711631346767139800583 :=
  JacECPP.jsound _ 0
    192309802531010732545569837187187424472304
    39096103751789827390930694103758179095465
    _ prefix042Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link3 : Nat.Prime 4318122160658954824556767870489806615228962716730734561321 :=
  JacECPP.jsound _ 0
    1617660193665511094557395645389066090977186493277338830027
    2925705020049481221538964605100968114398514849747948945571
    _ prefix042Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link4 : Nat.Prime 1576252841957736328719838106765691341524013839805194714736850955267 :=
  JacECPP.jsound _ 0
    1302857949070256275655243416375579504261586656060160257092259337238
    98333970405916030325735518354686192044829301512664348619932667842
    _ prefix042Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link5 : Nat.Prime 294344886555295826930663845727752080814955438480778756287726794940491929556771 :=
  JacECPP.jsound _ 0
    107233831528601306965492989912739564458389793396595360106738176347763365037910
    197618451048628231584481741179386411172096892293941344652565197772539720497085
    _ prefix042Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link6 : Nat.Prime 4710079794928280735328405238261681844009483074534931933325462846140951026937540094979 :=
  JacECPP.jsound _ 0
    3029929366134612006214962858641118469736980164296994268041719861025515146136082485196
    1799953405704328983267656977371246183312670082302062132159243528109289340815045462452
    _ prefix042Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link7 : Nat.Prime 6315471606610798296079341292409529012094811238316240064056245108271531559301873170839953461929 :=
  JacECPP.jsound _ 6315471606610798296079341292409529012094811238316240064056245108271531559301873170839802933929
    1811040603285195750841427346549220519155349265849554564360923965420075241059563618241298903478
    3217790447817447624419069967560724117162969373482584235356093969590615945627774278350171960085
    _ prefix042Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link8 : Nat.Prime 37640093162372627931736206217187904369426282738695088483998257457827783196419184104182764137584013611763 :=
  JacECPP.jsound _ 37640093162372627931736206217187904369426282738695088483998257457827783196419184104182764135231153771251
    34038950089840971005813236732075774887527599892989690267947331039585331672716848086960146170830577145830
    33749947356877314542412474515694966300433699749835353191753134678216155541117443366393775550034726531095
    _ prefix042Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link9 : Nat.Prime 677521676922707302771251711909382278649673089296511642813217317508438277801229726792466680411958529894451 :=
  JacECPP.jsound _ 319854389453621555664002302149822488093297687569041916048461727318962372573868102605347811777197853090605
    518996029791173644561554878194506228407322274257655642728666583143822920858499934760876525539725951532967
    378601658664447994193066495691244792916625498766232467736656044288926742272031406701590091090160735592345
    _ prefix042Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link10 : Nat.Prime 17029507349452248055155411778842323573859533099467820150325525032281094867724751471383681552301280630929475089 :=
  JacECPP.jsound _ 5886538469223160637188536550394546945325019904130483789646660768502887181509522775409310427923205755966079170
    1969984766388663446874994945893422346241012207652202207561386727411954345833503723662558414988418531463506967
    8271332700203588151628868016210636530837492153810956806475119986258921283864063140704495456491632929080981017
    _ prefix042Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link11 : Nat.Prime 2013671126043330523529906821200989393314594350879671861496295065989446732392063647854732731985773705793295862370819 :=
  JacECPP.jsound _ 2013671126043330523529906821200989393314594350879671861496295065989446732392063647854732731985773705793295711842819
    162234730022926584898967320439358256513169354297914146588833074002989186902861935816069143275426910568033095341490
    735219900861420201548855620658081918886104110239813153607886316312656318017112469592300153821624527858104148908137
    _ prefix042Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link12 : Nat.Prime 68464818285473237800016831920833639372696207929908843290859004951212830147761018982500707962754231990402572724594363 :=
  JacECPP.jsound _ 68464818285473237800016831920833639372696207929908843290859004951212830147761018982500707962754231990402572574066363
    3425723751320701310322987753085502555414610486412714940823471994519522091993449454810938502657468778831886339220615
    53231851587514781753079845836872608548220918529398476616243429319571985879182951385177430317108236566078844437508641
    _ prefix042Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link13 : Nat.Prime 3180327738996802842286381876386564216140484250760125588546980058544340794262734390837058509120185822809549617696537609173 :=
  JacECPP.jsound _ 0
    843450679718663641915556437931219649028447371211827996806406050956049674611862583818880788984828646067027275487864747762
    1497785660547071126638136846485793256826020246688238123658267385153088644977400115033241750503488810355772698676708398494
    _ prefix042Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link14 : Nat.Prime 289409824248709058648060750751177343668784066819171428557775192191136634703035979091859926096269782671656003110198615318969 :=
  JacECPP.jsound _ 0
    210689505727105760142955731054690502613978013858222503128646074103760163232761426737368007692326576207643114213311361377896
    202195858405308587040752882420917582258065496257758155459319816642339493580009086010615236459579657412486722534393107368669
    _ prefix042Link13 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link15 : Nat.Prime 22612258973475126016225639420705973334038005038128416456733229900213790829601749957019319802810030053867951364065539972056028139819 :=
  JacECPP.jsound _ 0
    10753143551427587690697295497983443140564117810858755984978312170132871566026746585156133863657230582510421647803500291436292114753
    5092695618985010856078935565405564329321871819385634056663584118052063647083414074308517119249293426091559603954629509216791041766
    _ prefix042Link14 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link16 : Nat.Prime 443200275880112469918022532645837077347144898747316962551971306044231238553473069053148369237454476192154269966905243653896939333499211 :=
  JacECPP.jsound _ 266454632091169289126944030027197109303824261002242853564119506251434452840648517445335190887777576769608329291414181997323612426830126
    10480795342625944204991120404709035389039043548481906191464703970130068067677772597485714300065702352141807940737756432138425635409744
    278249968191298068676625517762266218782590213030468046904978085182194985958964666992465603696967697891373544149774015317613563633382306
    _ prefix042Link15 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix042Link17 : Nat.Prime 9307205793482361868278473185562578624290042873693656213591397426929043728915604427539022042542567717448259981276435243975443781837407573 :=
  JacECPP.jsound _ 0
    2609057164780617451145487207202563790270457292877981177522111473060292287647434582856971083044800853653520517095919907972830387090260243
    5157723834259047413049330969203611644812953850203436928597454170034701824721094022451262321636114559273086462805570553657499855721630231
    _ prefix042Link16 (by decide +kernel)

private theorem prefix042 : Nat.Prime 9307205793482361868278473185562578624290042873693656213591397426929043728915604427539022042542567717448259981276435243975443781837407573 := prefix042Link17

set_option maxRecDepth 14000 in
private theorem prefix046Link0 : Nat.Prime 8786605808210749528558854733 :=
  JacECPP.jsound _ 0
    2368484485780291012035678869
    2713993174760436664517761329
    _ (valid_prime 3 5724503964448531 505495067094249947547374705310267507514121949072711309550795619697087765613572717449065888838135628035 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link1 : Nat.Prime 4934803846853786944688586163537789 :=
  JacECPP.jsound _ 0
    4137429913587006499255855283162437
    4039569203510884712762441582026747
    _ prefix046Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link2 : Nat.Prime 19739215387415147824967944978771591 :=
  JacECPP.jsound _ 0
    13089996958814939506940156751042495
    6008049368334686859175004388530283
    _ prefix046Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link3 : Nat.Prime 4012133701999840701349969922366325421789 :=
  JacECPP.jsound _ 0
    2163409149545970459344519254115494560304
    1213969075726309878561507899746854516867
    _ prefix046Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link4 : Nat.Prime 24636169977899053840020889773728770996237445777 :=
  JacECPP.jsound _ 17448636077455811739948289501339277099735295542
    10950503391597690039477416556524268650252049136
    15136619053080223958161342465768874486699271296
    _ prefix046Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link5 : Nat.Prime 22021385441124759861656432903823854208112870376730293 :=
  JacECPP.jsound _ 22021385441124759861656432903823854208112870376730292
    9774361357092976432991535360273058677809960464564742
    7786231803654450137998729957302557462573833044037147
    _ prefix046Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link6 : Nat.Prime 176171083528998078893251463726566518914304804112824683 :=
  JacECPP.jsound _ 176171083528998078893251463726566518914304804061156808
    27303345766471797871680352621524504617763469235452845
    165002304827234058312580982778163909578845595783730038
    _ prefix046Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link7 : Nat.Prime 13691676066932108097036355120612694923938768467803577681898478691263 :=
  JacECPP.jsound _ 12554254964144008704010768372618260816935096623384661160125771788288
    13664272411278297181955583036829629597335486617778582893141040836729
    1773316180498775244653074460950870124672406705044308731265275355865
    _ prefix046Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link8 : Nat.Prime 54766704267728432388145420482450779181825934965133252286242683565879 :=
  JacECPP.jsound _ 0
    39788425267638650161332232899378410466341555696082094291459865028038
    51973086975351375860470649566916936388367200274190382487203333457086
    _ prefix046Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link9 : Nat.Prime 111107047030099892743302861134734432520117305130654049567065374586521232458723 :=
  JacECPP.jsound _ 111107047030099892743302861134734432520117305130654049502063662604464137290723
    79149246914307634921504520776379951425654509416692139441082122283980649264993
    37514077767636309214293459196085840219211077302222289207005383214176476406786
    _ prefix046Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link10 : Nat.Prime 5777566445565194422651748779006190491050899081183451381236921654647378815374083 :=
  JacECPP.jsound _ 0
    5463843722612843736217067581342604814414811185904023713969221298135548620664751
    4763168708990434149620991002768853278251303339567388400068274772763707441847062
    _ prefix046Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link11 : Nat.Prime 14882017422347303619310208753929957640182647680717634980066713465009776363983605655989 :=
  JacECPP.jsound _ 0
    375539196226895371012852966777110017192374452197231874556836856919700000175279860293
    12719738882406940595859599024947064064788232996039125319573858421024602910709890917494
    _ prefix046Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link12 : Nat.Prime 245783569334777986461072854729540384209866227971047706248818319550355126815577003052400444351466359 :=
  JacECPP.jsound _ 63461821523924584080990295502879443626959984346889563303714945973301176066348776087497276143559654
    236537870776914953236913398328250428330690407291078168338232613003268762842465074795031059532372847
    70473141628821053006563728324104592869841514671729382393389759660600039811746169890128010450386654
    _ prefix046Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link13 : Nat.Prime 1320103550897092565282422302752361403591191510432498667100383006570348264791503916566875063715997635149 :=
  JacECPP.jsound _ 206777679108328028700194019213312000
    852467347318802391134106891096747583954267829854216578786240093863149437834234152241632129049200460617
    154905023101753965836119934248879525222296261161263997914741483348340254428482620485439616806633875394
    _ prefix046Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link14 : Nat.Prime 5280414203588370261129689211009445614364766041729994942319852088767128407002165171696065143950976618157 :=
  JacECPP.jsound _ 1
    3207829966214784006034583223991432551594841865279440323330038372846843484313860609059114596819402247507
    2682105417558402004432679823897079401562132629631048789567819785327171319363203143077247631447822961051
    _ prefix046Link13 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link15 : Nat.Prime 48843831383192424915449625201837371932874085886002452784739693237723723102494619204873866092631834727903021 :=
  JacECPP.jsound _ 30915675054461374938918171758036267232377426128803816728729995537495653425495835770272476919880398494622717
    8376456618466650664260726507481707428524170291707588047303806978389526198532192090672393425790581461658272
    29561516927237196787787977387305700368868347673609605768336202576890333997026726283168242329357235019690519
    _ prefix046Link14 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link16 : Nat.Prime 59494789690013306366878720085144203581379185506573516580611926983308170723224560955779782452693679538444232884454889 :=
  JacECPP.jsound _ 0
    50012266909505437098537455369084506879588375205171142988515476068381016406908119197972741540389558139639192321239622
    17541041139688061213433103561312534417179450152561125265120445273896072334955220609773950722176529066322257449083035
    _ prefix046Link15 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link17 : Nat.Prime 66753154032194929743637923935531796418307446138375485603446203826713764954292542760020249519855352199664660047970282419 :=
  JacECPP.jsound _ 66753154032194929743637923935531796418307446138375485603446203826713764954292542760020249519855352199664660047819754419
    48838322452778335764828586982099224832591980484450387184416693609970977198129411165069848537322939580693626361545636635
    16996347711739972681150368282811475927173324885103232473712212805967253145122948702691774238762870694994615007060786001
    _ prefix046Link16 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link18 : Nat.Prime 37315013103996965726693599479962274197833862391351896452326416932061701168770317871350223189349973817481939658502434009663 :=
  JacECPP.jsound _ 37315013103996965726693599479962274197833862391351896452326416932061701168770317871350223189349973817479591380546874585663
    13968922334253548738282039022092563998334471625331093486889015998210949907659480534728486333132967077757511644714579211061
    35368780348591477508641731354927049330299057983284013919386783345086576999851237593091530815432417583604224951114392628721
    _ prefix046Link17 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link19 : Nat.Prime 39691979438721572443483981766835871064235879425681012256339609679366626857022973211993443646555448262508770614940103851435096661 :=
  JacECPP.jsound _ 51667875
    1297803391006485855083351930969466599498664382854497613091498818357513067982467853588312781373571646978336495957834648005931481
    3843282275841327306953614168744605202388049861779990491568314730615964036602049639479174894178973204313948776662533562837419550
    _ prefix046Link18 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link20 : Nat.Prime 2699054601833066926156910760144839232368039800946308833431093458276911724220560233299135965486431627715281038398932427082216437613 :=
  JacECPP.jsound _ 1
    597453358977954536649491268488098805965527739329448536522127919930193234487187344874821305575961476637006032559589236787987047322
    1470992860472344450337732152070786424797778245786671100388485832545792429062305190128918394956370699203611796444671213448318046615
    _ prefix046Link19 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link21 : Nat.Prime 9918492725308225209062876583031961300011597501914868711341180989471039177842114826558140792283804051218633686424728137521393005289570211011 :=
  JacECPP.jsound _ 9918492725308225209062876583031961300011597501914868711341180989471039177842114826558140792283804051218633686424728137519044727334010787011
    4933690429447002934685767712632585939971863540326990761228078223350081861576625512327983945314058403079179861977513546170952580001788297290
    7168994317871750844152063030680770215021706565508197408098904296234976702862945074232991098660365520815919019276375569447394632966297679479
    _ prefix046Link20 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link22 : Nat.Prime 634783534419726413380024101314045523200742240122551597525835583326146482862625765200300762310828794008516507020104001975025185994287694370777 :=
  JacECPP.jsound _ 0
    291282661899725246892841335989460330343280751545606826614562225243870634661604472372348322234591425358161637972903813893277106675431740397530
    61268445161793422813189134491213957821162090551621822932806233457037750626901604512473162949576465565372933006937371690746040993815770824878
    _ prefix046Link21 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link23 : Nat.Prime 165043718949128867478806266341651836032192982431863415356717251664798085705450600206157466494576617851616540356363480789917986973969934579737493 :=
  JacECPP.jsound _ 1
    56586519455770731344110284645409580039186385130120976303337719372265654478453407388459446518825130503034753780422640153235649908812793005354593
    112509667935308831747144473988635702667088511642806659608435151530609299951793068447109607238999143799844540997434505056136336810632056948785506
    _ prefix046Link22 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link24 : Nat.Prime 786091185163217509394228293727844754437304825235247921314723229320061751953088958551457175493910170869141639284421389111354616767885963117708746340867 :=
  JacECPP.jsound _ 412272931282001918006839982724618647034290313555821973683210105263006649170932022368355844342564107573458716714730481113772915824727416354148752986091
    41063371779312783087592557366510143692278999619309814367686509743591502332418099424573374767223535936744010034500151168601481297060113609838825094291
    629546478466308984693383323907916478814661833060222932315665484353953247219399553804511219157767659805571540947126931689777749342980551139798371452941
    _ prefix046Link23 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link25 : Nat.Prime 39304559258160875469711414686392237721865241261762396065736161466003087597654522862431155514319319229788951646844554814598976689292527137968885844647656751 :=
  JacECPP.jsound _ 22191687649675755931092955609691093109678619784370536910395098558113704443699567914375554363002063999414784165057699944483090780129921870565205422680900763
    34994476568396292572984773311163311001167985168450584954472020780952727974893652329634015993649605650359493184212944901566024960446052490102758515677685099
    32400538001484249207486743509812498281932929826479576348250100832205387983848019567008303149825072322142459267150939702047493963253034074713068686664080308
    _ prefix046Link24 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link26 : Nat.Prime 12459545284836997523898518455586339357831281479978679552838363184722978768456481645508903046306326259509114535960232272629485337721199012739443352119358350997 :=
  JacECPP.jsound _ 65001711982057095168000
    10358207015154286255788207867728479994242383242853168646605789870174103596400283110510744091930611322111760449178632498865770613328780593267843745037698921676
    5333926032672103351023887021383713959010943181017319705685187268734539673684861446494314527715256708680399343000100744226749523156019561616968557654431500946
    _ prefix046Link25 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link27 : Nat.Prime 62297726424184987619492592277931696789156407399893397764191815923614893842282393395508651253557938041573716987086528478727002518592474363297033331532254115327 :=
  JacECPP.jsound _ 6161500923030307227325047145129753501721096087512468826942794173284481452578929390883113132902809858751173885299392378470969138865331644618283889047566661580
    45840447270537773329173402042629377326840703540894667678887202540253340590050254726766996195821720719305160855698447061942317256573638222213883508831564892564
    16926398835025315598469165353860282830768096267909991707732666800142096708203580121798490033363655960212852211446196648212639131124667093176348467310535006352
    _ prefix046Link26 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link28 : Nat.Prime 124595452848369975238985184555863393578312814799786795528383631847229787684564804221422479017653990785763597895662935213862688603677565946362725042280415473851 :=
  JacECPP.jsound _ 85982762799749536597128290237156124460810072728852075308625639472109429339476896023967337791036084971120573050737801543534433060526563926021422169579442269257
    86992345411842390969667075500178688111240752005313901621793644425590277724229575916986095241635460564528847562853537059087246945203812133076052195142775353269
    31536588496513852515946974771718563765347567242344545035660060547352316162970169738699164581822169744783330007240989628527601273446417682198156545685171509093
    _ prefix046Link27 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link29 : Nat.Prime 3364077226905989331452599983008311626614445999594243479266358059875204267483249603407082489893062349798477697915152345750691645439340772283210876682166064878571 :=
  JacECPP.jsound _ 3364077226905989331452599983008311626614445999594243479266358059875204267483249603407082489893062349798477697915152345750691645439340772283210876682162673783787
    844731769434188605598349316330420475755605651512672712155715006178617673434982621124759918989315954519111334770993533164447259565014178189616449183782371540712
    1787971790303830147150691899170935572839804022001962313000904035754596561451451673035772047862079620772250586246339397923166199911352233236715642506384391846110
    _ prefix046Link28 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix046Link30 : Nat.Prime 867931924541745247514770795616144399666527067895314817650720379447802701010678396763396908034017947781756789744421009430978669145913428797989831708161932188512499 :=
  JacECPP.jsound _ 867931924541745247514770795616144399666527067895314817650720379447802701010678396763396908034017947781756789744421009430978669145913428797989831708161932037984499
    186756439912046252375828579219966259648306863950603417005941529666302458836650349938766622303017965147287203182992662151398321313684746505706957797118591465013285
    587769605129406930966509603092819488807710113070122709419950534943646269408860575736835326429632785171153815159003991279622982838378808978520888129627632686952110
    _ prefix046Link29 (by decide +kernel)

private theorem prefix046 : Nat.Prime 867931924541745247514770795616144399666527067895314817650720379447802701010678396763396908034017947781756789744421009430978669145913428797989831708161932188512499 := prefix046Link30

end PrefixCert

theorem OMA.solution : OMA.R_oeis_a095189_R1_H1_R1_H1_R1.H3 := by
  exact ⟨PrefixCert.prefix038, PrefixCert.prefix042, PrefixCert.prefix046⟩
