import OMAReductions.R_oeis_a095189_R1_H1_R1_H1_R1

-- Credit: @ErwinTxp
-- Source: https://oeis.org/A095189/a095189.txt (Robert G. Wilson v)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373041
/-!
# The 265-place prefix at n = 96 (the first digit is zero)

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
private theorem prefix096Link0 : Nat.Prime 37721931406474650104282101 :=
  JacECPP.jsound _ 0
    23618979528243093767694205
    30291556163241677705607569
    _ (valid_prime 6 903264908130112009 47613303605137185307545487224740442231005522677068609454538823025660762936793031085178167356626038569524392001025932474538013354937206191533691291662517217702035719 (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link1 : Nat.Prime 1929100507366958969395934407046921701 :=
  JacECPP.jsound _ 0
    354168210760638579102743075258140566
    1709336296862927429469429132260178912
    _ prefix096Link0 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link2 : Nat.Prime 1229782282441362673402047449691785615895449 :=
  JacECPP.jsound _ 291202520749714250660162987404047178404475
    308606744961071975753802781227425830306302
    902500175235392517868734647836926729424145
    _ prefix096Link1 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link3 : Nat.Prime 585022285930067210447087766532513405921371619517167619057 :=
  JacECPP.jsound _ 1
    23653469049180495071713532195790298803077001223436315838
    130434983977632002726480438987537240445964513995831528677
    _ prefix096Link2 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link4 : Nat.Prime 49102090502682401107244970420604367861206921975817694138239123 :=
  JacECPP.jsound _ 49102090502682401107244970213826688752878893275623674924927123
    24539861188704058108047363800489124548681287026917553525920902
    27122785297727257559674736167977953939563627662465259232028340
    _ prefix096Link3 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link5 : Nat.Prime 88974755666118607372767747221070269920466460454729109231317637026963 :=
  JacECPP.jsound _ 78555809946258444292145906811324732592687889108637341711231255999572
    50154618786109711803045255701231163918422236814272815224295473275659
    26353204043642934786093181247625464176463301631245620408390649153265
    _ prefix096Link4 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link6 : Nat.Prime 266924266998355822118303241663210817401630475679724428995097028494143 :=
  JacECPP.jsound _ 0
    219243526420801290206310004446749351772767219984523094783189401463437
    90680990783567573410149290817270134408440446270341181919292130497873
    _ prefix096Link5 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link7 : Nat.Prime 65930293948593888063220900690813071472494414985535193784121563525738321 :=
  JacECPP.jsound _ 0
    40163094622069252742895393890125629759105127457171558355693950111362690
    44430131357218859410695340736245342724749178667074213356104783070450175
    _ prefix096Link6 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link8 : Nat.Prime 952692747557181682513542014982248882727600161434372766561412663838485366997 :=
  JacECPP.jsound _ 800627284907660795758990072017680301331484257361870992346377895028874961166
    911928867117392189155551803650819451074087581688361993984824488770152576279
    572042838773852004367770000312155016044976428044484712122884264613600729894
    _ prefix096Link7 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link9 : Nat.Prime 34750816980078742838943884171970742861906883166430892743249062430413435735415190939 :=
  JacECPP.jsound _ 34750816980078742838943884171970742861906883166430892743249062430413435735363523064
    32943587223308743567351846749390724637727750052082852657089604027770479198746596751
    28487748384117312575901976135132330891587424684233520550834520109332470455379097035
    _ prefix096Link8 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link10 : Nat.Prime 1251029411282834742201979830190946743028649026582174897986758888720141180166884933101 :=
  JacECPP.jsound _ 3391094784
    1068795277404521216072320254902574950141976167367253823134298889660535368948461335770
    964569343884322789656604355692335657075971636702997630738124615604334953598814414356
    _ prefix096Link9 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link11 : Nat.Prime 19764125437975495279382115931507332020922075635738096175842096832736568223045854488319070857 :=
  JacECPP.jsound _ 3179845909932665498619782824568077647453294335634909834620991482222447249191289475477864804
    13066436685872443302670979396802084400628133016603591603110898732940950938067249233576306750
    10058552851577539371175183582575947965185959978299474165251933893527646963896805860300252024
    _ prefix096Link10 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link12 : Nat.Prime 3411502609940325147198106182028717950407569384781404162748226222628465496021582181424548176009156221 :=
  JacECPP.jsound _ 3411502609940325147198106182028717950407569384781404162748226222628465496021582181424548176009156220
    621661410245978553672626463803268763163919004800528607062516163712849374246594301824975782984309678
    537565529131473195776818386553567096759405744875075271689797462842186487269363046991461907331257445
    _ prefix096Link11 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link13 : Nat.Prime 571126474935329713542729352145791729513632005845024394285387091686931453915695898613904517812988221517619 :=
  JacECPP.jsound _ 0
    297980868377541896733156145732990665508722417089037103981980529535021158393802682152652240764726185827842
    373523726420697190778450562810424414082611469960889557666364538054219442954425218109029000614706233557631
    _ prefix096Link12 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link14 : Nat.Prime 8995642297055887034277452233867372528907713434572831133724220633456016396843637274222538294687055005553738312036811 :=
  JacECPP.jsound _ 7240673164022728897005359543902642615243497879467819032879571157109792952813139322417111890164954391422016930507231
    5687308852718692273901714147115606435595038765721405490560867558066106368006063193090573858668285370689169574863237
    4489092406057133106576294385670758319673073136061088483723158167618839193430996650443359758465553796618648820224511
    _ prefix096Link13 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link15 : Nat.Prime 2509784200878592482563409173248996935565252048245819886309151631529332398110896818480051792839390656304459773742697369 :=
  JacECPP.jsound _ 2477618487582145971928430713107479522301115281421592183205437013293560596640268782381040808301136604291550976019670169
    1266639630660550367274084856250305470998901229507590359282889441646055862010514327969924784039181133641674069646953704
    255669953238195242195463829389472403853770090774529170833401150280630320066002877562913497177999532336230215327612826
    _ prefix096Link14 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link16 : Nat.Prime 102278725754204400849424050628243123118155151470113652006870567323041270267998850680078415140174101476928550430922771929801 :=
  JacECPP.jsound _ 53051514063087252537735245798497758723986182310095463195220471713124006790985272218383140061033939553668069796353882288443
    65795414609538746147454447787441066283682686503511156031338308838205489281638763058785726577485119956607587177864383873104
    70042166907257985081581990149927121055258415555230537215242179253228846702453732257993961732237288445728771232549900591479
    _ prefix096Link15 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link17 : Nat.Prime 3747901626537066064726294911221341003541677370470844664139765070639257307645929229127770302195444597307779055383569829781712617 :=
  JacECPP.jsound _ 3747901626537066064726294911221341003541677370470844664139765070639257307645929229127770301988666918199451026683375810568400617
    1264822301247917904263009626585019553211085512908383054935601465360676230117794615456171048535093077241720784369655166750333855
    1007856819857406662080913775414363391653510729610422623853156320043109782360215158418931594508978878928444104278230401783196720
    _ prefix096Link16 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link18 : Nat.Prime 1934584365782649687158289454684409356526135941734899657046335654631553387119662814577977497205479192439758326102636949821340919158423 :=
  JacECPP.jsound _ 1743903704206044784313729592958546579326681648297432343328292335525647194240565172103883888005878580190927207378378933530120776499381
    726915922265071358664431774180645466000200118947290319493409570596083071866800980149357373737683647702258700133076367118999446617980
    702803560378014007555093274998437550014506720958271616564428773814491811627014518912377461401109345467294097802894228356717710256264
    _ prefix096Link17 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link19 : Nat.Prime 6052469067166063853204999531215819789681477440281962875747855014661053794586589665485068451458593500805815426019425398577622692888023555703 :=
  JacECPP.jsound _ 6052469067166063853204999531215819789681477440281962875747855014661053794586589665485068451458593500805608648340317070548922498868810243703
    1640924271627290201419022905010630174621463307653737888166457979625821786224186038782215509629685698936097790684396949959629788170261594123
    1770242283105942478793544827953478685655354624398721221999382602348119692063090361245259475264036773045761608614966092965580838326353300032
    _ prefix096Link18 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link20 : Nat.Prime 27346298629494222521233196883043284514716083521342085528961824547347580390541181858722354546464142066180057997017347743998196417354982544718370511208239 :=
  JacECPP.jsound _ 0
    14962747911675531656709449473058002256056118427228393851288410164228209787264632610412652296815200920568065978605703388590205117788195554047425955450043
    27156748177301564517948116489114248571239378784714891158966902757918752619870745315612743525700765283311306487434086510933951249446614092772621710111435
    _ prefix096Link19 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link21 : Nat.Prime 5073272433405877782882614206015265967987092744674504015286745804787052124591214411832379655133041874144799017147712694424319325397595201723851821680646643002045049 :=
  JacECPP.jsound _ 5073272433405877782882614206015265967987092744674504015286745804787052124591214411832379655133041874144799017147712694424319325397595201723786819968664585906877049
    2652364822336758653767560486209993590762783519195610530642372094774974467223003728456132343606617527160457586397977867763389450531445255962596794326477569926525651
    1145808487119964841910660009378256360064486680026926912517490448885667696060286946781845874560114232649998229873316079963281929130338624555486416885975172006016738
    _ prefix096Link20 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link22 : Nat.Prime 856405573845849034834733807537506987295766600690874741894834743694803487723070246318996130371081079601910755982048009985335412639665815787803843957022541157894925632092853 :=
  JacECPP.jsound _ 850002780575393077062860745521851638058078149332329312239716059910864815017477419233110395221719710308432462691731560657478453581642496077120647888325486765326292227210044
    691071203040348638416371886320160532989703513360526909906621784774240289416733241655441289753882170334772971155985075048579869826921772008633849735722353406326116368183243
    629201079907377790938643745053415258245834684921803762036510054177756999311391497904502834528936423387197602589729278564078244968851121630427667497620508359138510994986201
    _ prefix096Link21 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link23 : Nat.Prime 249214021989142069136907537993414533303068080801044549891396910415187814927413441678827507749974060154051584115194181354149443948350611385494585539495031127161558995687431247 :=
  JacECPP.jsound _ 0
    242274086969471253425949764146198201724101728256987667344822681521604121597881654572406604965510119987118692235632383038480446029451397188437307290646963794687201009436733806
    136304098453791051214390125148237208268460908655948157104413996375473515683062706054689918184066904651988540754233606661722187531318913540752104129070811242712463628758085197
    _ prefix096Link22 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link24 : Nat.Prime 12742312944304833994970082417603285087785870971357407835947124029528552977238649273038450328335364660190745156353378702152805860980041892242085582608558034620838852150795746315023 :=
  JacECPP.jsound _ 9283075692732989654426641727979312722399121514062461745837875095770410818624914820914347851960404500695417521568139944045504470072510224866553909782404670922316765216120795602570
    1427375552936911262822966688923592198914544886936806596729629877988726108804332022204337723053365810267456866349251184574484938437903109785168577940168716614759473443563813675785
    9422885667072888196541683577250960427799579449750849986853783264690310993985434123700303285882762564342606333833802222608639827112918856512018689126717864259134470842119217947612
    _ prefix096Link23 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link25 : Nat.Prime 29702331473174568042275262115433257539628865234234117665592746112831056989943291455452627708943292457686584660548499200067456816217606264395435561422549104225471278272561366099463757 :=
  JacECPP.jsound _ 0
    12449199390321341513547266639577305032782465467227506984242385154657969723737551450223669492219289277891270612131589682221069597338750400683310625804399070269252174556205845604688977
    7832054891882266305786765643283730598259142606845870828242916829151775457509666743259306416054524409986860408033336281055960257130518711368022077156316850544942183417184728217381571
    _ prefix096Link24 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link26 : Nat.Prime 12958359885477296435687233432964235117523811046269822634113177496250634603491457899134430100582675744923638748479314113764927705100043112657616803656086220004899699488661200554589716689466289387 :=
  JacECPP.jsound _ 253276554357155391848625617911865186953999732778816808761089871216480894063823014500397529329944274474414808769296373660802330035462613860816394197026543777730116530086572265261345248913459345
    2073729511997061169290382527561312247841725045011074113786352569398677618270783774428045001033275960395476452820912426042435107781523396434968181748421156291627737070624512729695143921955435013
    8122832416649226046804764802019013117363608647153104353451335645023472084685066664537298883227227781770766904954446305592172791295215929002796085044896935816072153989002895325298658242676601337
    _ prefix096Link25 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link27 : Nat.Prime 46805595906343994725702287159866817244496005499126599354416797116457292187811145931673561523304625154391648441922084181709686405793942713203832871779319597321567891313427088592860476047408085141029 :=
  JacECPP.jsound _ 19971164825195211260172050569239274108390706074551007118336730949141022869992819655827647681965341383984357708203184919003585630811914034916957015350074254639249678422215680424545244978226236629940
    36388008796788051981728138360600022308354952427514262456282420044798266608198117894892311754489883869272578286765691486362265031553996037717491801014424812861941065466295179456519298875711103713335
    21576220479012430432614084922760852071457693870122311521232580364711822841542320009169800658807201717958961094647149204051935981028892429538049806593153108597191357368504649921003261626861549438608
    _ prefix096Link26 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link28 : Nat.Prime 23168769973640277389222632144134074536025522722067666680436314572646359632966517236178412954035789458615915820663298246518769740552896184537869603875842335443560326467748740490039723997046932137226077 :=
  JacECPP.jsound _ 23168769973640277389222632144134074536025522722067666680436314572646359632966517236178412954035789458615915820663298246518769740552896184537869603875842335443560326467748740490039723997046928746131293
    2771485856737523165462108882693416713706180190808455090208496717924566202903960023735569495635290004106703383149046856460703888750113978573507543043713543828416215928752878720646232011607513657561042
    9695151239655355525093981450255012343024230682176216769940311529471567239598464429919133681370346004105420308563493424053155979241095784088139938342324447049552620048471234555767432708389897811803187
    _ prefix096Link27 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link29 : Nat.Prime 296768774592358313078552695134213360731950920546964742509708753361027220538668119278209291528244427176491903997028581165017942738850195266755757221503682900622560553200072146640796770772111740495055387319 :=
  JacECPP.jsound _ 165506927340202972312904693335654820624535404199344076443112124444122563164593527138667517480874913781992435748152900512378597574103752040732229585526978209050535896814497456695092006533821313087871418352
    60488014808340814309982019287376866177069675599001922065323405492016327767827452474837302416036257788359216306145651592827515791455035685925050169819052360252883103905288672712536158473424514766567892976
    182452553174913867083620960905480630489448878622761699967955376688162780981763770857823387407919135632626603217543852811213638517939520560753599583148895159546847214257227100591173364798033464243445889991
    _ prefix096Link28 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link30 : Nat.Prime 2222501352922171406645281133860123858521580443976218956655208853920732854614085545274509384255022515124698735908773611489647914621977169527367238145200653854600889776191560450857576953284550972156287470415613 :=
  JacECPP.jsound _ 1728276303188491599188642732908297257438514424146772346132623030437988500195545275117148795672822961225411432192395303014640548446524685546143575021666408900044412571642301696517833115555682258870075806467177
    1129630466992059983502333857978775807791794193426264941327300011860918404873882167172268973454623149758455350803101908906549014720978701070524455479193989621993232594288849788227396712835484967635454025520493
    999347107681175303947800003982108649097594331632743738991924316896221236256977226663087188878150430232322100786297310952972849419027318276443976050018218846006724833071794309663194038084972418318601738703008
    _ prefix096Link29 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link31 : Nat.Prime 36984645013977854377984123348566321129657620168208259657699330538094915433632997558913110663387829674190101169434177144628398979069641457230290744823149177122180120872405517834244991731691227308182639124588554441 :=
  JacECPP.jsound _ 0
    24162339072997091966323039112422877607599880129119076077166990296329612732038118659229170077900714369310373264886071992039033592814398964593444484442103119259967462496710153012832548727468849921909813756501710121
    30609880616437598885039076505060214038595033098425767710106476005375321754105373717196799571616735907849506105910715225637869076076726855198607925095779008709127756727431814993881108164650169180107510445157080207
    _ prefix096Link30 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link32 : Nat.Prime 17156917929469228800966188932536476407800262392690634197389115541308464605254312136596879644970970471049068605702183211114889929460094734177198206151401532464860510969911540050412292840416686547115155470004987655168013 :=
  JacECPP.jsound _ 14219132277892562818774589528856709672820233675999830615717704997430399237107506542103444912512573447310756946500653999845094863190731147538483771042482730706984399863287271856724438796052845789799929346846453331628672
    10893178091170570488744672442532111222742055298063544514294577390739932602142227529641862461193211516494356208533440424297533533951701998323289914273509572753211221773967235964289303766608940158414752193569850289271712
    3918095462627014267208458356413246743830611173440110052021426993828130993519920701244466938571091952837180975038208111309348929853949821933689781460549657682665089848387735180626358967296529168845694040468458481266581
    _ prefix096Link31 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link33 : Nat.Prime 136770420307395312124899003096302600293212032525258065494157918368808174398431589214546262953482304258998817970542223304253700432223274318106033793919216891755370743698986027702414954040504500345324509465399655439892155173807 :=
  JacECPP.jsound _ 54924175637018669679286754370494337839852569277528009528006301602854401620407424168270530995666459836683502455859212776311634569974541064695623034120004329025428169619995717388038247486955503969551640133789400316374305176535
    72419901004124891674907329905752124472968980839233553664388548252042351789184925785231099875817917119092138566139772930429168383998632416021744371861348793032336623896578030140210097228971062777083272064722609811639443811560
    95344390977464467411118133085843708260992128357365965426581513225875118419713646465316728161499052115361174458580604823409074048376716961540723982073762520287674656721347884111882006477482712361372340881997545383180825846140
    _ prefix096Link32 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link34 : Nat.Prime 35423538859615385840348841801942373475941916424041838962986900857521317169193781606567482104951916803080693854370691342744167098357432215220559675854627275196170460745312111463566734014543326245177274410775997037909300371411761 :=
  JacECPP.jsound _ 0
    24024026148921269868059683140202516189148622598244819330840495777277925740437535342987254671041815872917271710322263935980111841465951834011547451197180906711029366842189931618690546004046407173900536759499177000135463379062
    5960843575817073674673912751610970430456601309785362325593528546673231882667859664119965379792802250631021728716862698066242212015436558071151747239881442879211801310936218793054388497187485879159343993547918246740828238744419
    _ prefix096Link33 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link35 : Nat.Prime 106270616578846157521046525405827120427825749272125516888960702572563951507581344819702446314855750409242081563111424588808511033213649449796521731578960985284848836457425075660801719672070756548853828886607578792280598325385003 :=
  JacECPP.jsound _ 91284255551449953416412019312153137490174742351764649775240983075430395505094633698847338905997512309225861365502046527463283081656954185122802774310144056796475393482621225728495496738964397079499407554688812162218933533495093
    45080190173392687303276279975175510350828292712647681555790631594530405373822932462140728821216817969997441819603098918556830759564847738417628365320789366352970239067280705881711778934960913483590505019519150819548610100622563
    74486661884871099433754134106105846745099521407323914684992556252257235777206200856637428998752105709953337796468486398497605965505907677671845199862031049284057271937665489317968624133259736637678293737679393332037028417511395
    _ prefix096Link34 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link36 : Nat.Prime 5114273422856971330700364035155430170589114183721040500281233811304640166302352219448180228902432988444775175224737228245512484176908571327368670304139077947445564950577025136270958880758422472894624038054221435041891791435005167701 :=
  JacECPP.jsound _ 1480061155211946058582182499655365779325715081627596782328106103225002176297114355492567839266183309869353123248847195106991891792680372467219300279723298024075880381372060045400856889483481006347435879543115474792269808928604503717
    1044705354857750871839621347574560220326306024440526250845455855954247331852862398312955640915269143578772282743864866770037215555415290313883041501720134737810213867533921251368493367890197122379026248582066968101193739202603464875
    2422438151471035036070111387501470402979070948384851800510576039836257492349571566213060449268886763867089072742788936555951162861114989908483551963617077212840820735794769077433808172482078858609428994289951984551772536343292904049
    _ prefix096Link35 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link37 : Nat.Prime 2615611919839982329032159854910063764182269169032937625683802100399939600110390598962558492148069165196349280365524701738008963008207314338151834390638542613482429901689827171005424562768093147849338907964055601244334591198622072065908303413379 :=
  JacECPP.jsound _ 2615611919839982329032159854910063764182269169032937625683802100399939600110390598962558492148069165196349280365524701738008963008207314338151834390638542613482429901689827171005424562768093147849338907964055601244334591198622072065908251745504
    1292080874652310099553137520537256532746749090588027805742668761952666504371715884190062938821688386105620272159020515836840493558774330412579465369778093546604036243455316775190686881861089016217906829334682656988606284518322114184443408910514
    1891306956326824517511444181281001769356352338768485528519529856853250416581449375371748314454229464668907623178993467184647390480996974967687274050363265153583429986459774198493839229588547688103382645453774115781357225519694449981521238776699
    _ prefix096Link36 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link38 : Nat.Prime 3806654206803353171038869366545423324633099809732071942198920754110642274880319545754457820595963216195258771720628524658393091227840135121421426178056270130830408550967576179203003690013504505702257729838424212320314641189361225803958201719921909500163 :=
  JacECPP.jsound _ 3806654206803353171038869366545423324633099809732071942198920754110642274880319545754457820595963216195258771720628524658393091227840135121421426178056270130830408550967576179203003690013504505702257729838424212320314641189361225803958201719921758972163
    3796573812516457859206284252813115309541640678098730470282691545948490633224623379301876814371127925257139493727422806500059482460423810411996848578904101171909417948563936660516441684581273275271581081267299553257431187286220454029853682882339967576753
    786151713752206091284829462065133707134862755695780362867949625042681384174420508386386919070316588865423114282910371260793996012367335522780982782812592482086629601330525114068991242375699645581694936177185933425540992775596395983972402736219904861176
    _ prefix096Link37 (by decide +kernel)

set_option maxRecDepth 14000 in
private theorem prefix096Link39 : Nat.Prime 486936992226303560672557526663294579270473325217243964423148649103235711242436501116154023330536210503882777013633765692021879519959200818382810066325797391867301877988477732009595695168300809349968135860463477987812892610656145779513280838906174476263139212569221 :=
  JacECPP.jsound _ 201006688447693051207263899239265433845715524051766407799890237313692410467322142626172897092263501707474942801752641342157314267847629943990830709393329298803091997675031758713454473729896560836070350991422738511413206742381800253861136408329089351151944329393765
    53186589677594839278380565608685842682432629992002294785941806522510287500105977767575543772588861149303838552863762468915673882436007307536862350668080212901781423593982317580083631982905231651255704521067851456793612920422404281383669625149831814454737671581179
    309979931116916848836088938547275775495268513659582241739677558756365952347849978155828842203213223485623506494316574020383540417270209060175884393941476432306215083483339731081438083216817315784000956942788907689791311746170147413157363473883014499989539493760700
    _ prefix096Link38 (by decide +kernel)

private theorem prefix096 : Nat.Prime 486936992226303560672557526663294579270473325217243964423148649103235711242436501116154023330536210503882777013633765692021879519959200818382810066325797391867301877988477732009595695168300809349968135860463477987812892610656145779513280838906174476263139212569221 := prefix096Link39

end PrefixCert

theorem OMA.solution : OMA.R_oeis_a095189_R1_H1_R1_H1_R1.H2 := by
  exact PrefixCert.prefix096
