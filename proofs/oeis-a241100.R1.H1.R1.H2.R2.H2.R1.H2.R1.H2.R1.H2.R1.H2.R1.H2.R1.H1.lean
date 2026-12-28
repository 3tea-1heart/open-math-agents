import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Pampasgras, @survexman, @Alienchisel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb3f572b7cd/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- For 669 < n <= 989 and d in {3, 7, 9}, all 957 non-prime 1dd...d are certified composite by small
-- prime factors or failing base-2 Fermat tests, and each of the 3 primes (670,3), (786,9), (820,7)
-- has a smaller near-repunit prime certified by pure-Nat CM-ECPP (MO239499.linkOKN).
namespace MO239499


open WeierstrassCurve

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev RawPoint (N : ℕ) := Option (ZMod N × ZMod N)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def shortCurve {N : ℕ} (a b : ZMod N) : WeierstrassCurve.Affine (ZMod N) :=
  ⟨0, 0, 0, a, b⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def coordinates {p : ℕ} {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → RawPoint p
  | .zero => none
  | .some x y _ => some (x, y)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def reducePoint {N p : ℕ} (f : ZMod N →+* ZMod p) (P : RawPoint N) : RawPoint p :=
  P.map fun v => (f v.1, f v.2)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def affineResult {N : ℕ} (x u y t : ZMod N) : RawPoint N :=
  let z := t ^ 2 - x - u
  some (z, -(t * (z - x) + y))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStep {N : ℕ} (x u y num den : ZMod N) : Option (RawPoint N) :=
  if den.val.Coprime N then some (affineResult x u y (num * den⁻¹)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAdd {N : ℕ} (a : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStep x u y (3 * x ^ 2 + a) (2 * y)
      else none
    else checkedStep x u y (y - v) (x - u)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem inverse_reduces {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {z : ZMod N} (hc : z.val.Coprime N) :
    f z ≠ 0 ∧ f z⁻¹ = (f z)⁻¹ := by
  have hmul : z * z⁻¹ = 1 := by
    rw [← ZMod.natCast_zmod_val z]
    exact ZMod.coe_mul_inv_eq_one z.val hc
  have hm : f z * f z⁻¹ = 1 := by
    simpa only [map_mul, map_one] using congrArg f hmul
  have hn : f z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨hn, mul_left_cancel₀ hn (hm.trans (mul_inv_cancel₀ hn).symm)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem affineResult_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b x u y v num den : ZMod N}
    (hP : (shortCurve (f a) (f b)).Nonsingular (f x) (f y))
    (hQ : (shortCurve (f a) (f b)).Nonsingular (f u) (f v))
    (hc : den.val.Coprime N)
    (hxy : ¬ (f x = f u ∧ f y = (shortCurve (f a) (f b)).negY (f u) (f v)))
    (hs : (shortCurve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
      f num / f den) :
    coordinates (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) =
      reducePoint f (affineResult x u y (num * den⁻¹)) := by
  rw [Affine.Point.add_some hxy]
  simp only [coordinates, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [hs]
  simp [reducePoint, affineResult, shortCurve, div_eq_mul_inv, (inverse_reduces f hc).2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAdd_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N}
    {U V R : RawPoint N} (P Q : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P = reducePoint f U) (hQ : coordinates Q = reducePoint f V)
    (hc : checkedAdd a U V = some R) :
    coordinates (P + Q) = reducePoint f R := by
  rcases U with _ | ⟨x, y⟩
  · have : P = 0 := by cases P <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst P
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hQ
  rcases V with _ | ⟨u, v⟩
  · have : Q = 0 := by cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst Q
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hP
  cases P with
  | zero => simp [coordinates, reducePoint] at hP
  | some x' y' hx' =>
    cases Q with
    | zero => simp [coordinates, reducePoint] at hQ
    | some u' v' hu' =>
      simp only [coordinates, reducePoint, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP hQ
      rcases hP with ⟨rfl, rfl⟩
      rcases hQ with ⟨rfl, rfl⟩
      by_cases hx : x = u
      · subst u
        by_cases hy : y = -v
        · subst y
          simp [checkedAdd] at hc
          subst R
          rw [Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortCurve])]
          rfl
        · by_cases hev : y = v
          · subst v
            by_cases hden : (2 * y).val.Coprime N
            · simp only [checkedAdd, if_true, if_neg hy, checkedStep, if_pos hden,
                Option.some.injEq] at hc
              subst R
              have hd := (inverse_reduces f hden).1
              have hyy : f y ≠ (shortCurve (f a) (f b)).negY (f x) (f y) := by
                intro he
                apply hd
                simp [shortCurve, Affine.negY] at he
                rw [map_mul, map_ofNat]
                linear_combination he
              apply affineResult_correct f hx' hu' hden (fun hh => hyy hh.2)
              rw [Affine.slope_of_Y_ne rfl hyy]
              simp [shortCurve, Affine.negY, sub_eq_add_neg, two_mul, map_ofNat]
            · simp [checkedAdd, hy, checkedStep, hden] at hc
          · simp [checkedAdd, hy, hev] at hc
      · by_cases hden : (x - u).val.Coprime N
        · simp only [checkedAdd, if_neg hx, checkedStep, if_pos hden, Option.some.injEq] at hc
          subst R
          have hd := (inverse_reduces f hden).1
          have hxx : f x ≠ f u := by
            intro he
            apply hd
            rw [map_sub, he, sub_self]
          exact affineResult_correct f hx' hu' hden (fun hh => hxx hh.1)
            (by rw [Affine.slope_of_X_ne hxx, map_sub, map_sub])
        · simp [checkedAdd, hx, checkedStep, hden] at hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMul {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAdd a Q Q
    if bit then checkedAdd a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMul_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N} {P : RawPoint N}
    (P' : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P' = reducePoint f P) (n : ℕ) :
    ∀ {R}, checkedMul a P n = some R → coordinates (n • P') = reducePoint f R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simp only [checkedMul, Nat.binaryRec_zero, Option.some.injEq] at h
    subst R
    rw [zero_nsmul]
    rfl
  | bit bit n ih =>
    intro R h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R at h
    cases hQ : checkedMul a P n with
    | none => simp [hQ] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAdd a Q Q with
      | none => simp [hQ, hT] at h
      | some T =>
        have hT' := checkedAdd_correct f (n • P') (n • P') hQ' hQ' hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simpa only [Nat.bit_false, two_mul, add_nsmul] using hT'
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          have hR := checkedAdd_correct f (n • P' + n • P') P' hT' hP h
          simpa only [Nat.bit_true, two_mul, add_nsmul, one_nsmul] using hR

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def pointTag {p : ℕ} (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pointTag_injective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hy⟩ <;> rcases Q with _ | ⟨u, v, hv⟩
  · rfl
  · simp [pointTag] at h
  · simp [pointTag] at h
  simp only [pointTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with e | e
  · subst v
    rfl
  · have hn : y = -v := by simpa [shortCurve, Affine.negY] using e
    rw [hn, neg_neg] at hb
    have hi : (-v).val ≤ v.val ↔ v.val ≤ (-v).val := by
      simpa only [decide_eq_decide] using hb
    have hvv : -v = v := ZMod.val_injective p (by omega)
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hn.trans hvv⟩

structure Triple (N : ℕ) where
  x : ZMod N
  y : ZMod N
  z : ZMod N

variable {N : ℕ}

/-- Homogeneous coordinates for the usual affine slope formula. -/
def slopeStep (P : Triple N) (u s t : ZMod N) : Triple N :=
  let t₂ := t * t
  let w := s * s * P.z - (P.x + u) * t₂
  ⟨t * w, s * (P.x * t₂ - w) - P.y * t * t₂, P.z * t * t₂⟩

def twice (a : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z)

def plusBase (v : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P (v * P.z) (P.y - v * P.z) (P.x - v * P.z)

def partialPoint (a v : ZMod N) : ℕ → ℕ → Triple N
  | 0, _ => ⟨0, 0, 0⟩
  | t+1, n =>
    if n = 1 then ⟨v,v,1⟩ else
      let U := twice a (partialPoint a v t (n / 2))
      if n % 2 = 0 then U else plusBase v U

def lastTest (N q A V : ℕ) : Bool :=
  let a : ZMod N := A
  let v : ZMod N := V
  let P := twice a (partialPoint a v (q.log2 + 1) (q / 2))
  (P.z.val.gcd N == 1) && (P.x == v * P.z) && (P.y == -(v * P.z))

variable {p : ℕ} [Fact p.Prime]

private def readPoint (f : ZMod N →+* ZMod p) (P : Triple N) : RawPoint p :=
  some (f P.x / f P.z, f P.y / f P.z)

private theorem readSlope (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (hz : f P.z ≠ 0) (ht : f t ≠ 0) :
    affineResult (f P.x / f P.z) (f u / f P.z) (f P.y / f P.z) (f s / f t) =
      readPoint f (slopeStep P u s t) := by
  simp only [affineResult, readPoint, slopeStep, map_mul, map_add, map_sub,
    Option.some.injEq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

private theorem factorNZ (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (h : f (slopeStep P u s t).z ≠ 0) : f P.z ≠ 0 ∧ f t ≠ 0 := by
  simp only [slopeStep, map_mul, mul_ne_zero_iff] at h
  exact ⟨h.1.1, h.1.2⟩

private theorem nz_coprime (d : ZMod p) (hd : d ≠ 0) : d.val.Coprime p := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [ZMod.natCast_zmod_val]
  exact isUnit_iff_ne_zero.mpr hd

private theorem readTwice (f : ZMod N →+* ZMod p) (a : ZMod N) (P : Triple N)
    (h : f (twice a P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (readPoint f P) =
      some (readPoint f (twice a P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  simp only [map_mul, map_ofNat, mul_ne_zero_iff] at hn
  have hd : 2 * (f P.y / f P.z) ≠ 0 := mul_ne_zero hn.1.1 (div_ne_zero hn.1.2 hz)
  have he : f P.y / f P.z ≠ -(f P.y / f P.z) := by
    intro he
    exact hd (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)
  have hs : (3 * (f P.x / f P.z)^2 + f a) * (2 * (f P.y / f P.z))⁻¹ =
      f (3 * P.x * P.x + a * P.z * P.z) / f (2 * P.y * P.z) := by
    simp only [map_add, map_mul, map_ofNat, ← div_eq_mul_inv]
    field_simp
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_pos rfl, if_neg he, if_pos rfl, checkedStep,
    if_pos (nz_coprime _ hd), hs, readSlope f P _ _ _ hz ht]
  rfl

private theorem readPlus (f : ZMod N →+* ZMod p) (a v : ZMod N) (P : Triple N)
    (h : f (plusBase v P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (some (f v, f v)) =
      some (readPoint f (plusBase v P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P (v * P.z) (P.y - v * P.z) (P.x - v * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  rw [map_sub, map_mul] at hn
  have he : f P.x / f P.z ≠ f v := fun e => hn (sub_eq_zero.mpr ((div_eq_iff hz).mp e))
  have hd := sub_ne_zero.mpr he
  have hs : (f P.y / f P.z - f v) * (f P.x / f P.z - f v)⁻¹ =
      f (P.y - v * P.z) / f (P.x - v * P.z) := by
    rw [← div_eq_mul_inv, div_eq_div_iff hd ht, map_sub, map_sub, map_mul]
    field_simp
  have hu : f (v * P.z) / f P.z = f v := by rw [map_mul, mul_div_cancel_right₀ _ hz]
  have hw := readSlope f P (v * P.z) (P.y - v * P.z) _ hz ht
  rw [hu] at hw
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_neg he, checkedStep, if_pos (nz_coprime _ hd), hs, hw]
  rfl

private theorem mulBit {r : ℕ} {a : ZMod r} {V Q T : RawPoint r} (n : ℕ) (b : Bool)
    (hq : checkedMul a V n = some Q) (ht : checkedAdd a Q Q = some T) :
    checkedMul a V (Nat.bit b n) = if b then checkedAdd a T V else some T := by
  rw [checkedMul, Nat.binaryRec_eq b n (Or.inl rfl)]
  change (do
    let P ← checkedMul a V n
    let S ← checkedAdd a P P
    if b then checkedAdd a S V else some S) = _
  rw [hq]
  simp [ht, Bind.bind, Option.bind]

private theorem readPartial (f : ZMod N →+* ZMod p) (a v : ZMod N) (t n : ℕ)
    (hn : 0 < n) (h : f (partialPoint a v t n).z ≠ 0) :
    checkedMul (f a) (some (f v, f v)) n = some (readPoint f (partialPoint a v t n)) := by
  induction t generalizing n with
  | zero => simp [partialPoint] at h
  | succ t ih =>
    rw [partialPoint] at h ⊢
    by_cases hn1 : n = 1
    · subst n
      have hh := mulBit (a := f a) (V := some (f v, f v)) (Q := none) (T := none)
        0 true (by simp [checkedMul]) (by rfl)
      simpa [Nat.bit_true, readPoint, checkedAdd] using hh
    rw [if_neg hn1] at h ⊢
    let P := partialPoint a v t (n / 2)
    have hpos : 0 < n / 2 := by omega
    by_cases hpar : n % 2 = 0
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_pos hpar] at h
      obtain ⟨hz, ht⟩ := readTwice f a P h
      have hm := mulBit (n / 2) false (ih (n / 2) hpos hz) ht
      rw [show Nat.bit false (n / 2) = n by change 2 * (n / 2) = n; omega] at hm
      simpa only [hpar, if_true, Bool.false_eq_true, if_false] using hm
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_neg hpar] at h
      obtain ⟨hu, ha⟩ := readPlus f a v (twice a P) h
      obtain ⟨hz, ht⟩ := readTwice f a P hu
      have hm := mulBit (n / 2) true (ih (n / 2) hpos hz) ht
      rw [show Nat.bit true (n / 2) = n by change 2 * (n / 2) + 1 = n; omega] at hm
      simpa only [hpar, if_false] using hm.trans ha

private theorem verifyTest [NeZero N] (f : ZMod N →+* ZMod p) (q A V : ℕ)
    (ho : q % 2 = 1) (hq : 2 ≤ q) (h : lastTest N q A V = true) :
    checkedMul (f A) (some (f V, f V)) q = some none := by
  let a : ZMod N := A
  let v : ZMod N := V
  let P := partialPoint a v (q.log2 + 1) (q / 2)
  let U := twice a P
  simp only [lastTest, Bool.and_eq_true, beq_iff_eq] at h
  have hz : f U.z ≠ 0 := (inverse_reduces f (z := U.z) h.1.1).1
  have hx : U.x = v * U.z := h.1.2
  have hy : U.y = -(v * U.z) := h.2
  have hu : readPoint f U = some (f v, -f v) := by
    simp [readPoint, hx, hy, mul_div_cancel_right₀ _ hz, neg_div]
  obtain ⟨hP, hd⟩ := readTwice f a P hz
  have hp := readPartial f a v (q.log2 + 1) (q / 2) (by omega) hP
  have hm := mulBit (q / 2) true hp hd
  rw [show Nat.bit true (q / 2) = q by change 2 * (q / 2) + 1 = q; omega] at hm
  change checkedMul (f a) (some (f v, f v)) q =
    if true then checkedAdd (f a) (readPoint f U) (some (f v, f v)) else some (readPoint f U) at hm
  rw [hu] at hm
  simpa [checkedAdd, a, v] using hm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A prime-order point modulo every prime divisor gives a certificate for N
when the order exceeds the elementary point-count bound at sqrt N. -/
theorem prime_of_public_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (A V : ℕ) (ho : q % 2 = 1)
    (hy : (2 * (V : ZMod N)).val.Coprime N) (h : lastTest N q A V = true) :
    N.Prime := by
  let a : ZMod N := A
  let x : ZMod N := V
  let y := x
  let b := y ^ 2 - x ^ 3 - a * x
  have heq : y ^ 2 = x ^ 3 + a * x + b := by unfold b; ring
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have on : (shortCurve (f a) (f b)).Nonsingular (f x) (f y) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    constructor
    · simpa [shortCurve] using congrArg f heq
    · apply Or.inr
      simpa [shortCurve, y, x, map_ofNat] using (inverse_reduces f (z := 2 * y) hy).1
  let P := Affine.Point.some _ _ on
  have hzero : q • P = 0 := by
    have hcheck := verifyTest f q A V ho hq.two_le h
    have hcoords := checkedMul_correct (RingHom.id (ZMod p)) (a := f a) (b := f b)
      P (P := some (f x, f y)) rfl q hcheck
    generalize HE : q • P = Q at hcoords ⊢
    cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hzero) with he | he
    · exact (Affine.Point.some_ne_zero on (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
    · exact he
  let : Fintype (shortCurve (f a) (f b)).Point :=
    Fintype.ofInjective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hcard : Fintype.card (shortCurve (f a) (f b)).Point ≤ 2 * p + 1 := by
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm, add_comm] using
      Fintype.card_le_of_injective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hdvd : q ∣ Fintype.card (shortCurve (f a) (f b)).Point := by
    rw [← horder]
    exact addOrderOf_dvd_card
  have hc : q ≤ 2 * p + 1 := (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
  have hpbound : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hhalf : q / 2 ≤ p := by omega
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left hhalf 2).trans hpbound)

end MO239499

namespace MO239499

/-- Pure-ℕ modular subtraction `a - b (mod N)` for fast kernel reduction. -/
def subN (N a b : ℕ) : ℕ := (a % N + (N - b % N)) % N

private theorem subN_cast {N : ℕ} [NeZero N] (a b : ℕ) :
    ((subN N a b : ℕ) : ZMod N) = (a : ZMod N) - (b : ZMod N) := by
  have hle : b % N ≤ N := le_of_lt (Nat.mod_lt b (NeZero.pos N))
  simp only [subN, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self]
  ring

structure TripleN where
  x : ℕ
  y : ℕ
  z : ℕ

private def toTriple (N : ℕ) (P : TripleN) : Triple N := ⟨P.x, P.y, P.z⟩

def slopeStepN (N : ℕ) (P : TripleN) (u s t : ℕ) : TripleN :=
  let t2 := t * t % N
  let w := subN N (s * s % N * P.z % N) ((P.x + u) % N * t2 % N)
  let x' := t * w % N
  let y' := subN N (s * subN N (P.x * t2 % N) w % N) (P.y * t % N * t2 % N)
  let z' := P.z * t % N * t2 % N
  ⟨x', y', z'⟩

private theorem slopeStepN_cast {N : ℕ} [NeZero N] (P : TripleN) (u s t : ℕ) :
    toTriple N (slopeStepN N P u s t) = slopeStep (toTriple N P) u s t := by
  simp only [toTriple, slopeStepN, slopeStep, Triple.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> simp [subN_cast, ZMod.natCast_mod, mul_assoc]

def twiceN (N a : ℕ) (P : TripleN) : TripleN :=
  slopeStepN N P P.x ((3 * (P.x * P.x % N) + a * (P.z * P.z % N)) % N) (2 * P.y % N * P.z % N)

private theorem twiceN_cast {N : ℕ} [NeZero N] (a : ℕ) (P : TripleN) :
    toTriple N (twiceN N a P) = twice (a : ZMod N) (toTriple N P) := by
  rw [twiceN, twice, slopeStepN_cast]
  congr 1
  · simp [toTriple, ZMod.natCast_mod]; ring
  · simp [toTriple, ZMod.natCast_mod]

def plusBaseN (N v : ℕ) (P : TripleN) : TripleN :=
  let vpz := v * P.z % N
  slopeStepN N P vpz (subN N P.y vpz) (subN N P.x vpz)

private theorem plusBaseN_cast {N : ℕ} [NeZero N] (v : ℕ) (P : TripleN) :
    toTriple N (plusBaseN N v P) = plusBase (v : ZMod N) (toTriple N P) := by
  rw [plusBaseN, plusBase, slopeStepN_cast]
  congr 1 <;> simp [toTriple, subN_cast, ZMod.natCast_mod]

def partialPointN (N a v : ℕ) : ℕ → ℕ → TripleN
  | 0, _ => ⟨0, 0, 0⟩
  | t + 1, n =>
    match n == 1 with
    | true => ⟨v % N, v % N, 1⟩
    | false =>
      let U := twiceN N a (partialPointN N a v t (n / 2))
      match n % 2 == 0 with
      | true => U
      | false => plusBaseN N v U

private theorem partialPointN_cast {N : ℕ} [NeZero N] (a v : ℕ) : ∀ t n,
    toTriple N (partialPointN N a v t n) = partialPoint (a : ZMod N) (v : ZMod N) t n
  | 0, _ => by simp [partialPointN, partialPoint, toTriple]
  | t + 1, n => by
    unfold partialPointN partialPoint
    by_cases hn1 : n = 1
    · simp [hn1, toTriple, ZMod.natCast_mod]
    · have hbeq : (n == 1) = false := beq_false_of_ne hn1
      simp only [hbeq, if_neg hn1]
      by_cases hpar : n % 2 = 0
      · simp only [hpar, beq_self_eq_true, if_true]
        rw [twiceN_cast, partialPointN_cast a v t (n / 2)]
      · have hpar_b : (n % 2 == 0) = false := beq_false_of_ne hpar
        simp only [hpar_b, if_neg hpar]
        rw [plusBaseN_cast, twiceN_cast, partialPointN_cast a v t (n / 2)]

def linkOKN (N q A V : ℕ) : Bool :=
  Nat.blt 1 N && Nat.blt N ((q / 2) ^ 2) && (q % 2 == 1) &&
    (Nat.gcd (2 * V % N) N == 1) &&
    let P := twiceN N (A % N) (partialPointN N (A % N) (V % N) (q.log2 + 1) (q / 2))
    let vz := V % N * P.z % N
    (Nat.gcd P.z N == 1) && (P.x % N == vz) && ((P.y + vz) % N == 0)

theorem linkN {N q : ℕ} (hq : q.Prime) (A V : ℕ) (h : linkOKN N q A V = true) : N.Prime := by
  simp only [linkOKN, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hN, hs⟩, ho⟩, hy⟩, ⟨⟨hz, hx⟩, hpy⟩⟩ := h
  have : NeZero N := ⟨by omega⟩
  have hhy : (2 * (V : ZMod N)).val.Coprime N := by
    have hu : IsUnit ((2 * V % N : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 hy
    rw [ZMod.natCast_mod] at hu; push_cast at hu
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
  set PN := twiceN N (A % N) (partialPointN N (A % N) (V % N) (q.log2 + 1) (q / 2))
  have hcast : toTriple N PN =
      twice (A : ZMod N) (partialPoint (A : ZMod N) (V : ZMod N) (q.log2 + 1) (q / 2)) := by
    change toTriple N (twiceN N (A % N) (partialPointN N (A % N) (V % N) (q.log2 + 1) (q / 2))) = _
    rw [twiceN_cast, partialPointN_cast]
    simp [ZMod.natCast_mod]
  have hlt : lastTest N q A V = true := by
    simp only [lastTest, ← hcast, toTriple, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hu : IsUnit ((PN.z : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).2 hz
      change ((PN.z : ℕ) : ZMod N).val.Coprime N
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
    · have := congrArg (fun m : ℕ => (m : ZMod N)) hx
      simpa [ZMod.natCast_mod] using this
    · have := congrArg (fun m : ℕ => (m : ZMod N)) hpy
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at this
      exact eq_neg_of_add_eq_zero_left this
  exact prime_of_public_certificate hN hq hs A V ho hhy hlt

end MO239499

namespace A241100P

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq (L : List ℕ) : ofD L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

theorem count_set_ge (d e : ℕ) : ∀ n j, n - 1 ≤ ((List.replicate n d).set j e).count d
  | 0, _ => by simp
  | n + 1, 0 => by
    simp only [List.replicate_succ, List.set_cons_zero, List.count_cons, List.count_replicate_self]
    omega
  | n + 1, j + 1 => by
    have := count_set_ge d e n j
    simp only [List.replicate_succ, List.set_cons_succ, List.count_cons_self]
    omega

def qv (n j e : ℕ) : ℕ := ofD ((List.replicate n 1).set j e)

theorem geom (k : ℕ) : 9 * (∑ j ∈ Finset.range k, 10 ^ j) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

end A241100P

namespace A241100C

open A241100P

def Nv (n d : ℕ) : ℕ := 10 ^ (n - 1) + d * ((10 ^ (n - 1) - 1) / 9)

/-- Composite check: `w > 0` is a proper factor, `w = 0` means base-2 Fermat failure. -/
def compOK (N w : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 3400) && (powMod N 3400 2 (N - 1) 1 != 1)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w : ℕ) (h : compOK N w = true) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hbig⟩, hf⟩ := h
    apply hf
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd with rfl
      omega
    have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    unfold Nat.ModEq at this
    rw [this, Nat.one_mod_eq_one.2 (by omega)]
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def ecppChainOK : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | q, [] => smallOK q
  | N, (q, A, V) :: rest => MO239499.linkOKN N q A V && ecppChainOK q rest

theorem ecppChain_sound : ∀ (L : List (ℕ × ℕ × ℕ)) (N : ℕ),
    ecppChainOK N L = true → N.Prime
  | [], q, h => small_sound q h
  | (q, A, V) :: rest, N, h => by
    simp only [ecppChainOK, Bool.and_eq_true] at h
    exact MO239499.linkN (ecppChain_sound rest q h.2) A V h.1

def ecppStartOK (n d j e : ℕ) : Bool :=
  Nat.blt (j + 1) n && Nat.blt e 10 && Nat.blt (qv n j e) (Nv n d)

theorem ecppStart_sound (n d j e : ℕ) (h : ecppStartOK n d j e = true) (hprime : (qv n j e).Prime) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d' : ℕ, n - 1 ≤ (Nat.digits 10 q).count d') ∧
      q < Nv n d := by
  simp only [ecppStartOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hj, he⟩, hlt⟩ := h
  have hdig : Nat.digits 10 (qv n j e) = (List.replicate n 1).set j e := by
    rw [qv, ofD_eq]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rcases List.mem_or_eq_of_mem_set hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · omega
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.length_replicate]
      rw [List.getElem_set_ne (by omega)]
      simp
  refine ⟨qv n j e, ⟨hprime, by rw [hdig]; simp, 1, by rw [hdig]; exact count_set_ge 1 e n j⟩, hlt⟩

def rowCheck (base : ℕ) (ws : List (ℕ × ℕ × ℕ)) (n : ℕ) : Bool :=
  match ws[n - base]? with
  | none => false
  | some (w3, w7, w9) => compOK (Nv n 3) w3 && compOK (Nv n 7) w7 && compOK (Nv n 9) w9

theorem chunk_sound (base len : ℕ) (ws : List (ℕ × ℕ × ℕ))
    (h : (List.range' base len).all (rowCheck base ws) = true)
    (n d : ℕ) (h1 : base ≤ n) (h2 : n < base + len) (hd : d = 3 ∨ d = 7 ∨ d = 9) :
    ¬ (Nv n d).Prime := by
  have hmem : n ∈ List.range' base len := by rw [List.mem_range'_1]; omega
  have hr : rowCheck base ws n = true := (List.all_eq_true.1 h) n hmem
  unfold rowCheck at hr
  cases hw : ws[n - base]? with
  | none => simp [hw] at hr
  | some w =>
    rcases w with ⟨w3, w7, w9⟩
    simp only [hw, Bool.and_eq_true] at hr
    rcases hd with rfl | rfl | rfl
    · exact comp_sound _ _ hr.1.1
    · exact comp_sound _ _ hr.1.2
    · exact comp_sound _ _ hr.2

def ws0 : List (ℕ × ℕ × ℕ) := [
  (5021, 887, 7), (17449, 3, 59), (251, 787, 4007), (13, 17, 61), (7, 3, 23)
]

set_option maxHeartbeats 0 in
def chk0 : PLift ((List.range' 671 5).all (rowCheck 671 ws0) = true) := ⟨by decide +kernel⟩

def ws1 : List (ℕ × ℕ × ℕ) := [
  (43, 61, 42331), (47, 29, 7), (71, 3, 0), (29, 0, 17), (13, 4481, 0)
]

set_option maxHeartbeats 0 in
def chk1 : PLift ((List.range' 676 5).all (rowCheck 676 ws1) = true) := ⟨by decide +kernel⟩

def ws2 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 2687), (0, 21179, 691), (6199, 19, 7), (293, 3, 379), (17, 116797, 31)
]

set_option maxHeartbeats 0 in
def chk2 : PLift ((List.range' 681 5).all (rowCheck 681 ws2) = true) := ⟨by decide +kernel⟩

def ws3 : List (ℕ × ℕ × ℕ) := [
  (13, 0, 19), (7, 3, 4337), (0, 0, 1021), (23, 109, 7), (523, 3, 29)
]

set_option maxHeartbeats 0 in
def chk3 : PLift ((List.range' 686 5).all (rowCheck 686 ws3) = true) := ⟨by decide +kernel⟩

def ws4 : List (ℕ × ℕ × ℕ) := [
  (2411, 5743, 0), (13, 0, 311), (7, 3, 0), (31, 23, 26431), (83, 0, 7)
]

set_option maxHeartbeats 0 in
def chk4 : PLift ((List.range' 691 5).all (rowCheck 691 ws4) = true) := ⟨by decide +kernel⟩

def ws5 : List (ℕ × ℕ × ℕ) := [
  (0, 3, 199), (43, 0, 23), (13, 373, 131), (7, 3, 9601), (641, 127103, 31)
]

set_option maxHeartbeats 0 in
def chk5 : PLift ((List.range' 696 5).all (rowCheck 696 ws5) = true) := ⟨by decide +kernel⟩

def ws6 : List (ℕ × ℕ × ℕ) := [
  (17, 19, 7), (2039, 3, 0), (127, 71147, 367391), (13, 83, 19), (7, 3, 337)
]

set_option maxHeartbeats 0 in
def chk6 : PLift ((List.range' 701 5).all (rowCheck 701 ws6) = true) := ⟨by decide +kernel⟩

def ws7 : List (ℕ × ℕ × ℕ) := [
  (443, 17, 0), (29, 419, 7), (40241, 3, 132491), (31, 24443, 127), (13, 8317, 191)
]

set_option maxHeartbeats 0 in
def chk7 : PLift ((List.range' 706 5).all (rowCheck 706 ws7) = true) := ⟨by decide +kernel⟩

def ws8 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 17), (157, 12473, 251), (71, 283, 7), (0, 3, 1039), (587, 0, 31)
]

set_option maxHeartbeats 0 in
def chk8 : PLift ((List.range' 711 5).all (rowCheck 711 ws8) = true) := ⟨by decide +kernel⟩

def ws9 : List (ℕ × ℕ × ℕ) := [
  (13, 23, 151), (7, 3, 0), (43, 199, 29), (1229, 19, 7), (14281, 3, 409)
]

set_option maxHeartbeats 0 in
def chk9 : PLift ((List.range' 716 5).all (rowCheck 716 ws9) = true) := ⟨by decide +kernel⟩

def ws10 : List (ℕ × ℕ × ℕ) := [
  (89, 5077, 863), (13, 17, 19), (7, 3, 0), (31, 1217, 6091), (317777, 0, 7)
]

set_option maxHeartbeats 0 in
def chk10 : PLift ((List.range' 721 5).all (rowCheck 721 ws10) = true) := ⟨by decide +kernel⟩

def ws11 : List (ℕ × ℕ × ℕ) := [
  (7547, 3, 188011), (569, 223, 17), (13, 14243, 365129), (7, 3, 233), (0, 0, 31)
]

set_option maxHeartbeats 0 in
def chk11 : PLift ((List.range' 726 5).all (rowCheck 726 ws11) = true) := ⟨by decide +kernel⟩

def ws12 : List (ℕ × ℕ × ℕ) := [
  (67, 0, 7), (641, 3, 0), (17, 29, 113), (13, 33623, 61), (7, 3, 78977)
]

set_option maxHeartbeats 0 in
def chk12 : PLift ((List.range' 731 5).all (rowCheck 731 ws12) = true) := ⟨by decide +kernel⟩

def ws13 : List (ℕ × ℕ × ℕ) := [
  (83, 61, 0), (263, 19, 7), (0, 3, 1531), (31, 15923, 0), (13, 0, 19)
]

set_option maxHeartbeats 0 in
def chk13 : PLift ((List.range' 736 5).all (rowCheck 736 ws13) = true) := ⟨by decide +kernel⟩

def ws14 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 23), (0, 62039, 71), (0, 1847, 7), (0, 3, 154351), (127, 83, 31)
]

set_option maxHeartbeats 0 in
def chk14 : PLift ((List.range' 741 5).all (rowCheck 741 ws14) = true) := ⟨by decide +kernel⟩

def ws15 : List (ℕ × ℕ × ℕ) := [
  (13, 0, 29), (7, 3, 4447), (71, 227, 5651), (17, 167, 7), (0, 3, 0)
]

set_option maxHeartbeats 0 in
def chk15 : PLift ((List.range' 746 5).all (rowCheck 746 ws15) = true) := ⟨by decide +kernel⟩

def ws16 : List (ℕ × ℕ × ℕ) := [
  (307, 0, 127), (13, 55229, 401), (7, 3, 47), (31, 17, 0), (23, 19, 7)
]

set_option maxHeartbeats 0 in
def chk16 : PLift ((List.range' 751 5).all (rowCheck 751 ws16) = true) := ⟨by decide +kernel⟩

def ws17 : List (ℕ × ℕ × ℕ) := [
  (151, 3, 18749), (16657, 59, 89), (13, 229, 19), (7, 3, 17), (43, 23, 31)
]

set_option maxHeartbeats 0 in
def chk17 : PLift ((List.range' 756 5).all (rowCheck 756 ws17) = true) := ⟨by decide +kernel⟩

def ws18 : List (ℕ × ℕ × ℕ) := [
  (233, 29, 7), (12889, 3, 251), (29, 0, 23), (13, 40031, 71809), (7, 3, 291983)
]

set_option maxHeartbeats 0 in
def chk18 : PLift ((List.range' 761 5).all (rowCheck 761 ws18) = true) := ⟨by decide +kernel⟩

def ws19 : List (ℕ × ℕ × ℕ) := [
  (0, 97, 0), (0, 0, 7), (1009, 3, 181), (31, 0, 1913), (13, 17, 929)
]

set_option maxHeartbeats 0 in
def chk19 : PLift ((List.range' 766 5).all (rowCheck 766 ws19) = true) := ⟨by decide +kernel⟩

def ws20 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 11743), (0, 0, 109), (227, 19, 7), (17239, 3, 29), (1319, 158143, 17)
]

set_option maxHeartbeats 0 in
def chk20 : PLift ((List.range' 771 5).all (rowCheck 771 ws20) = true) := ⟨by decide +kernel⟩

def ws21 : List (ℕ × ℕ × ℕ) := [
  (13, 461, 19), (7, 3, 71), (5849, 1423, 343589), (3061, 0, 7), (373, 3, 0)
]

set_option maxHeartbeats 0 in
def chk21 : PLift ((List.range' 776 5).all (rowCheck 776 ws21) = true) := ⟨by decide +kernel⟩

def ws22 : List (ℕ × ℕ × ℕ) := [
  (17, 18461, 0), (13, 23, 0), (7, 3, 1721), (31, 0, 0), (0, 1399, 7)
]

set_option maxHeartbeats 0 in
def chk22 : PLift ((List.range' 781 5).all (rowCheck 781 ws22) = true) := ⟨by decide +kernel⟩

def ws23 : List (ℕ × ℕ × ℕ) := [
  (109, 0, 919), (13, 0, 59), (7, 3, 1367), (157, 349, 31), (29, 19, 7)
]

set_option maxHeartbeats 0 in
def chk23 : PLift ((List.range' 787 5).all (rowCheck 787 ws23) = true) := ⟨by decide +kernel⟩

def ws24 : List (ℕ × ℕ × ℕ) := [
  (0, 3, 0), (113, 47, 127), (13, 446503, 19), (7, 3, 199), (439, 61, 0)
]

set_option maxHeartbeats 0 in
def chk24 : PLift ((List.range' 792 5).all (rowCheck 792 ws24) = true) := ⟨by decide +kernel⟩

def ws25 : List (ℕ × ℕ × ℕ) := [
  (17, 109, 7), (0, 3, 3061), (23, 809, 47), (13, 179, 117259), (7, 3, 89)
]

set_option maxHeartbeats 0 in
def chk25 : PLift ((List.range' 797 5).all (rowCheck 797 ws25) = true) := ⟨by decide +kernel⟩

def ws26 : List (ℕ × ℕ × ℕ) := [
  (43, 17, 29), (149, 1033, 7), (0, 3, 6779), (3089, 0, 31), (13, 491, 0)
]

set_option maxHeartbeats 0 in
def chk26 : PLift ((List.range' 802 5).all (rowCheck 802 ws26) = true) := ⟨by decide +kernel⟩

def ws27 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 17), (2111, 3911, 0), (89, 19, 7), (0, 3, 0), (1181, 653, 743)
]

set_option maxHeartbeats 0 in
def chk27 : PLift ((List.range' 807 5).all (rowCheck 807 ws27) = true) := ⟨by decide +kernel⟩

def ws28 : List (ℕ × ℕ × ℕ) := [
  (13, 3847, 19), (7, 3, 1087), (31, 0, 0), (47, 59, 7), (0, 3, 0)
]

set_option maxHeartbeats 0 in
def chk28 : PLift ((List.range' 812 5).all (rowCheck 812 ws28) = true) := ⟨by decide +kernel⟩

def ws29 : List (ℕ × ℕ × ℕ) := [
  (2879, 29, 6599), (13, 17, 179), (7, 3, 1297)
]

set_option maxHeartbeats 0 in
def chk29 : PLift ((List.range' 817 3).all (rowCheck 817 ws29) = true) := ⟨by decide +kernel⟩

def ws30 : List (ℕ × ℕ × ℕ) := [
  (23, 613, 7), (197, 3, 0), (43, 233, 17), (13, 1583, 0), (7, 3, 0)
]

set_option maxHeartbeats 0 in
def chk30 : PLift ((List.range' 821 5).all (rowCheck 821 ws30) = true) := ⟨by decide +kernel⟩

def ws31 : List (ℕ × ℕ × ℕ) := [
  (1667, 23, 0), (409, 19, 7), (641, 3, 131), (17, 65071, 23), (13, 11173, 19)
]

set_option maxHeartbeats 0 in
def chk31 : PLift ((List.range' 826 5).all (rowCheck 826 ws31) = true) := ⟨by decide +kernel⟩

def ws32 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 0), (0, 269, 0), (162713, 2333, 7), (787, 3, 0), (0, 0, 31)
]

set_option maxHeartbeats 0 in
def chk32 : PLift ((List.range' 831 5).all (rowCheck 831 ws32) = true) := ⟨by decide +kernel⟩

def ws33 : List (ℕ × ℕ × ℕ) := [
  (13, 1153, 4519), (7, 3, 1609), (8317, 0, 0), (9239, 47, 7), (0, 3, 0)
]

set_option maxHeartbeats 0 in
def chk33 : PLift ((List.range' 836 5).all (rowCheck 836 ws33) = true) := ⟨by decide +kernel⟩

def ws34 : List (ℕ × ℕ × ℕ) := [
  (167483, 19319, 0), (13, 0, 2081), (7, 3, 59063), (31, 0, 0), (17, 19, 7)
]

set_option maxHeartbeats 0 in
def chk34 : PLift ((List.range' 841 5).all (rowCheck 841 ws34) = true) := ⟨by decide +kernel⟩

def ws35 : List (ℕ × ℕ × ℕ) := [
  (0, 3, 59), (29, 0, 71), (13, 23, 19), (7, 3, 0), (947, 17, 31)
]

set_option maxHeartbeats 0 in
def chk35 : PLift ((List.range' 846 5).all (rowCheck 846 ws35) = true) := ⟨by decide +kernel⟩

def ws36 : List (ℕ × ℕ × ℕ) := [
  (6581, 1289, 7), (1601, 3, 38839), (71, 0, 234809), (13, 283, 61), (7, 3, 17)
]

set_option maxHeartbeats 0 in
def chk36 : PLift ((List.range' 851 5).all (rowCheck 851 ws36) = true) := ⟨by decide +kernel⟩

def ws37 : List (ℕ × ℕ × ℕ) := [
  (42841, 61, 0), (0, 0, 7), (0, 3, 29), (31, 0, 0), (13, 2423, 0)
]

set_option maxHeartbeats 0 in
def chk37 : PLift ((List.range' 856 5).all (rowCheck 856 ws37) = true) := ⟨by decide +kernel⟩

def ws38 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 2039), (0, 97, 251), (67, 19, 7), (0, 3, 257459), (23, 0, 31)
]

set_option maxHeartbeats 0 in
def chk38 : PLift ((List.range' 861 5).all (rowCheck 861 ws38) = true) := ⟨by decide +kernel⟩

def ws39 : List (ℕ × ℕ × ℕ) := [
  (13, 17, 19), (7, 3, 0), (157, 83, 0), (953, 0, 7), (0, 3, 0)
]

set_option maxHeartbeats 0 in
def chk39 : PLift ((List.range' 866 5).all (rowCheck 866 ws39) = true) := ⟨by decide +kernel⟩

def ws40 : List (ℕ × ℕ × ℕ) := [
  (127, 16381, 17), (13, 613, 3571), (7, 3, 23), (31, 569, 34631), (29, 2381, 7)
]

set_option maxHeartbeats 0 in
def chk40 : PLift ((List.range' 871 5).all (rowCheck 871 ws40) = true) := ⟨by decide +kernel⟩

def ws41 : List (ℕ × ℕ × ℕ) := [
  (0, 3, 0), (17, 131, 127), (13, 0, 0), (7, 3, 719), (283, 20743, 31)
]

set_option maxHeartbeats 0 in
def chk41 : PLift ((List.range' 876 5).all (rowCheck 876 ws41) = true) := ⟨by decide +kernel⟩

def ws42 : List (ℕ × ℕ × ℕ) := [
  (34217, 19, 7), (0, 3, 71), (509, 0, 457), (13, 373, 19), (7, 3, 22807)
]

set_option maxHeartbeats 0 in
def chk42 : PLift ((List.range' 881 5).all (rowCheck 881 ws42) = true) := ⟨by decide +kernel⟩

def ws43 : List (ℕ × ℕ × ℕ) := [
  (43, 0, 29), (23, 383, 7), (71, 3, 0), (31, 0, 89), (13, 311, 6971)
]

set_option maxHeartbeats 0 in
def chk43 : PLift ((List.range' 886 5).all (rowCheck 886 ws43) = true) := ⟨by decide +kernel⟩

def ws44 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 47), (641, 23, 0), (17, 0, 7), (0, 3, 199), (109, 0, 23)
]

set_option maxHeartbeats 0 in
def chk44 : PLift ((List.range' 891 5).all (rowCheck 891 ws44) = true) := ⟨by decide +kernel⟩

def ws45 : List (ℕ × ℕ × ℕ) := [
  (13, 22369, 0), (7, 3, 383), (1871, 17, 0), (1607, 19, 7), (83, 3, 191)
]

set_option maxHeartbeats 0 in
def chk45 : PLift ((List.range' 896 5).all (rowCheck 896 ws45) = true) := ⟨by decide +kernel⟩

def ws46 : List (ℕ × ℕ × ℕ) := [
  (0, 29, 0), (13, 197, 19), (7, 3, 17), (31, 0, 59), (113, 109, 7)
]

set_option maxHeartbeats 0 in
def chk46 : PLift ((List.range' 901 5).all (rowCheck 901 ws46) = true) := ⟨by decide +kernel⟩

def ws47 : List (ℕ × ℕ × ℕ) := [
  (151, 3, 0), (43, 0, 174943), (13, 310747, 150889), (7, 3, 4657), (151241, 0, 31)
]

set_option maxHeartbeats 0 in
def chk47 : PLift ((List.range' 906 5).all (rowCheck 906 ws47) = true) := ⟨by decide +kernel⟩

def ws48 : List (ℕ × ℕ × ℕ) := [
  (3881, 1297, 7), (653, 3, 251), (107, 709, 14969), (13, 17, 29), (7, 3, 599)
]

set_option maxHeartbeats 0 in
def chk48 : PLift ((List.range' 911 5).all (rowCheck 911 ws48) = true) := ⟨by decide +kernel⟩

def ws49 : List (ℕ × ℕ × ℕ) := [
  (42307, 61, 4409), (87403, 19, 7), (311, 3, 33391), (31, 0, 17), (13, 0, 19)
]

set_option maxHeartbeats 0 in
def chk49 : PLift ((List.range' 916 5).all (rowCheck 916 ws49) = true) := ⟨by decide +kernel⟩

def ws50 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 0), (347, 0, 1789), (71, 613, 7), (641, 3, 409), (17, 0, 31)
]

set_option maxHeartbeats 0 in
def chk50 : PLift ((List.range' 921 5).all (rowCheck 921 ws50) = true) := ⟨by decide +kernel⟩

def ws51 : List (ℕ × ℕ × ℕ) := [
  (13, 24671, 709), (7, 3, 1831), (43, 823, 1151), (67, 29, 7), (0, 3, 0)
]

set_option maxHeartbeats 0 in
def chk51 : PLift ((List.range' 926 5).all (rowCheck 926 ws51) = true) := ⟨by decide +kernel⟩

def ws52 : List (ℕ × ℕ × ℕ) := [
  (23, 47, 431), (13, 257, 569), (7, 3, 89), (31, 3947, 0), (0, 19, 7)
]

set_option maxHeartbeats 0 in
def chk52 : PLift ((List.range' 931 5).all (rowCheck 931 ws52) = true) := ⟨by decide +kernel⟩

def ws53 : List (ℕ × ℕ × ℕ) := [
  (0, 3, 41201), (59, 1223, 47), (13, 20143, 19), (7, 3, 23), (246391, 1279, 31)
]

set_option maxHeartbeats 0 in
def chk53 : PLift ((List.range' 936 5).all (rowCheck 936 ws53) = true) := ⟨by decide +kernel⟩

def ws54 : List (ℕ × ℕ × ℕ) := [
  (17, 0, 7), (557, 3, 29), (2381, 1289, 0), (13, 0, 2441), (7, 3, 257)
]

set_option maxHeartbeats 0 in
def chk54 : PLift ((List.range' 941 5).all (rowCheck 941 ws54) = true) := ⟨by decide +kernel⟩

def ws55 : List (ℕ × ℕ × ℕ) := [
  (157, 17, 439), (4079, 0, 7), (0, 3, 181), (31, 223, 12143), (13, 83, 509)
]

set_option maxHeartbeats 0 in
def chk55 : PLift ((List.range' 946 5).all (rowCheck 946 ws55) = true) := ⟨by decide +kernel⟩

def ws56 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 17), (0, 1021, 71), (23, 19, 7), (7013, 3, 0), (127, 0, 31)
]

set_option maxHeartbeats 0 in
def chk56 : PLift ((List.range' 951 5).all (rowCheck 951 ws56) = true) := ⟨by decide +kernel⟩

def ws57 : List (ℕ × ℕ × ℕ) := [
  (13, 0, 19), (7, 3, 113), (71, 23, 131), (29, 118757, 7), (1733, 3, 0)
]

set_option maxHeartbeats 0 in
def chk57 : PLift ((List.range' 956 5).all (rowCheck 956 ws57) = true) := ⟨by decide +kernel⟩

def ws58 : List (ℕ × ℕ × ℕ) := [
  (2833, 0, 23), (13, 17, 59), (7, 3, 0), (31, 6287, 269), (983, 0, 7)
]

set_option maxHeartbeats 0 in
def chk58 : PLift ((List.range' 961 5).all (rowCheck 961 ws58) = true) := ⟨by decide +kernel⟩

def ws59 : List (ℕ × ℕ × ℕ) := [
  (107, 3, 66701), (811, 587, 17), (13, 401, 491), (7, 3, 260081), (43, 12251, 29)
]

set_option maxHeartbeats 0 in
def chk59 : PLift ((List.range' 966 5).all (rowCheck 966 ws59) = true) := ⟨by decide +kernel⟩

def ws60 : List (ℕ × ℕ × ℕ) := [
  (0, 19, 7), (2441, 3, 33461), (17, 0, 0), (13, 227, 19), (7, 3, 313)
]

set_option maxHeartbeats 0 in
def chk60 : PLift ((List.range' 971 5).all (rowCheck 971 ws60) = true) := ⟨by decide +kernel⟩

def ws61 : List (ℕ × ℕ × ℕ) := [
  (293, 61, 0), (55691, 47, 7), (0, 3, 17939), (31, 0, 0), (13, 23, 0)
]

set_option maxHeartbeats 0 in
def chk61 : PLift ((List.range' 976 5).all (rowCheck 976 ws61) = true) := ⟨by decide +kernel⟩

def ws62 : List (ℕ × ℕ × ℕ) := [
  (7, 3, 0), (83, 55259, 0), (163, 16063, 7), (0, 3, 2719), (89, 29, 31)
]

set_option maxHeartbeats 0 in
def chk62 : PLift ((List.range' 981 5).all (rowCheck 981 ws62) = true) := ⟨by decide +kernel⟩

def ws63 : List (ℕ × ℕ × ℕ) := [
  (13, 229, 571), (7, 3, 71), (641, 295219, 109), (17, 19, 7)
]

set_option maxHeartbeats 0 in
def chk63 : PLift ((List.range' 986 4).all (rowCheck 986 ws63) = true) := ⟨by decide +kernel⟩

abbrev p670_0 : ℕ := qv 670 63 4
abbrev p670_1 : ℕ := 222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222209057615400103716811236948484283242304430839986505578408927900485491778364288397693284281195430217813610495453437790732796463238397441909354054161071281440520748104299404360979847780726155611500304765025023658878264263478874816973057737426145891782366865384204867936201842294935183011915008313808169782746245122295242997510560995174537
abbrev p670_2 : ℕ := 35231448774953202066592229661694945541340370603837437585726922731654878928535542824319226238466456771787445005470034736799234152859109577274757244748505939951800559559962023316736502444428378903803065784302078387718711549277593235449094572905352967678809819653032236916554877279703740156509369521950108604463993670740690477207155140841734572412956660318844478450954341957146266754470454209244071476203788345978525906371908776379191931065602010386947181891598712213267787420031353690088421566606177040857380233289318885343110022367689399441351833919134929148973571583438229614331761021101075325503734920573600709250703430657471079862147768359199615761749107123483
abbrev p670_3 : ℕ := 121118551638980494171533084190587813497271663631679424051260718127002100247987317364720047298807967340202434666293212197299384472363930560892855037569979579323031034914130798932689671636901235213360190950007832633347697189524323219733964648813110957215968632351838660485124232614044568132002342933781536985409969853070950884913419602756356294311342039436468285058338141452928914913588941432679209857645958839583855340787740366593799464239004428875644286837259352282645832511180909112405472772829299758156606728325040030995427752315342405236481160394957701589678992063386476232718801519688459949137350217865785238907189139004963923580220717263795936408553873
abbrev p670_4 : ℕ := 27667469145327333961569600368094086395463061849521027265589114467527820906729753156422677567519749706053024467521221923830259799628643519606596193020820197522103409525044658399683134163451374210046890650514895344204540970713141021655893307374161070184648901363525163828720106717949386596285484303864614406400958745252238159843092591776912847343469602979455869463946035625715519053342463435789844275225122897712585111597449890171139915767150909455364087820154005999940097433819332353847997308592718143583644079590218501289976351523822360847709688526086726905109066315097851028147333933904122060679033693022708498694325320014310789084878089460352925883
abbrev p670_5 : ℕ := 9443892670219211264672979048288704191263457374905920383108907548478746785854973842349094170099274918713889178976294334715032209276378668712611597050116606958186194535920717336155916392848947943539153968230334777119412316503786670191906897384895128628957977176181572256708547744268043083863374957417046998185991864951170419732482305819960515281915092135261795227550126516533895355277758023894474053525487677505288870923585456183414842584701352594740257723715356480140672813424182735784033719182033613617562526271210740772209503113937002853182885089731585034475226044348431107638196514611965105804529664830244985088882678232114572090711547
abbrev p670_6 : ℕ := 15226731036859960956749044768595403860035434919505593812351314454721963544842255210827635073634230091216135582934217218324899002086973723291828997304361703398137742754838971677951811125844377208560786639907798188893924904636412793875551656651201881643160916284566994599815786939863149866439501848409828476738810974449572088864890643232889477181598654792849248677977571582308460928104036580727952458077099793044805065224080238461158163349831339094524181110639629193948330217261700843421065936836469425670429570537252083600137248945569874265879953205896526507394347191485411131246379939934537960954158772084080888748607372321919166583
abbrev p670_7 : ℕ := 69467549166301511719173349249039216121187976383743904030946907071069945731788820809279695762775238563524834770129462837717156657574061659603584972555393004298230513681334043568888513841036065223916870323313798810604059019655885223345521992824564225168623472957804092301798363717029589886672423484478578035415576181865269317106171781960930274457483909162796719958934169700880688476986273240389661472712788522503534728995088875535352217083523760794800962303857085027841442351971231356831450498060211278563338466889932398782713228391446162448207408445266235983597987112348108436285711972212244862438346139801669782067869552547353
abbrev p670_8 : ℕ := 90656041904354973559361573700649917420339376913467085007160484043699588309941614782767169744028572685983685734812864865553869177129469877176872266070440682336691366663361561067929197627272764935763184966400877504455390772588317033739177519359296422135919006934582438053388548926274070813482901049332848784792393578122487693482153399632698757010186453002422437583145530444487282155606458926147859617941219037389020920474266543542702661892639245629826945967050437521376132641482426087875348748685014926280924647843426847936920705085516619223392638463373457375712473212015086552364183250406831508829059172493707607239373841
abbrev p670_9 : ℕ := 991982665176099749966577650233065018213397512287149753413380003895661586893395864264575994836262673399746832419400842414035239278607265967404038349654389380510650313221987894306024734024910519998473170330322519226607869623979885592674982607914572996566218039546825968283318295662542819428894399516947567638886875300808168960178858373681993718498451271216934587494357828706407834656789857277286604525401979920824742076779413512187742727993457790387581631467580232562806075176845627514939797962733387950183704497363120876356213224580458736212789858909030061187958220766752866636891950872010560418667076460287845197
abbrev p670_10 : ℕ := 111471251283975699513043898216997979347499439519850517295581526451922866265130448844204516781240889245954245692707140399374675725205895714957190510130844969155034308711314517845378664347107598606413436378280988788246754649284176378545340218891400494051715702837040787536051050192442164223945881505444158628745073167283503007174630475333424264492586148336402682169393687647267398599380174956441620361592290960094277017478935329245111901365707210721679689599706174827481925891266885834035719212896417661823878653046701848228608584693975897969198083787443401336181392416998610314312572685988829218231142683637661
abbrev p670_11 : ℕ := 43177461085321958210885810983847069507494844296335948133238380312167512207123387242593840020622415170606284886976465274576703615914279627748069299349593279294664100674483680460695922975987759463304580849161788274488420284806203810878622697792694927393467754904536076049134698141705916343473634235365905646534514170422178021742755424138942167797291634115248472646236941719302351385081759124024669257755178426748891178986485136920848210145754966760065721850707649280545696166854228864780223535422002188687926148272757228799762153372829695030272192628042290818714761495052934379319508043689540065381825279
abbrev p670_12 : ℕ := 1019015242474191222744624650504314288617058489732143521361062394104095662568975327783590103164748862949575252959129220919641801972498772102667894218846792320616299434004445508604063312829347502216275100841453915830175743697609953250653797901914126995389864113350742582852615777345646864653838307508513713122466917461465404329008815266784372874232205921053956796028423414026433066363069701953870663593504672813000607163545879900456582912461143638402583151752548619754227366091533433961464598458745389884653903678643177027034175969630825487763551362795183580851810262708587017976952673
abbrev p670_13 : ℕ := 76157672159667083303784348203536464900213155314795048596766358789801366914027818717227288101341316312951726545516437025171998817705233418851955154104261082876864933287508288925185683889354310849613574789261937505169955649664549025574081091978118262156485764882940352383723082689825342551475511759953925758074309105598653278756011754783025449799649754319326535423558703502149978798302980466294781106380695851321911114205191374238988649416100107154799294616304551496467749806501453402201426097710878191346995640321919213476537747120732375282073505772159972071614250835504471451
abbrev p670_14 : ℕ := 167106619651134703777752698787554531611485322461990746093228768823221348246770260250244739033493254560029943510962180494647199886131511441430707995743787798993873593862129070386568052365816503708479504433994460705199982555222019922574962406395969355879269160212971680055915467028183301886334325745328853874515754540091273872666773646318892526167471261398197761263751543446674398024312870740802091884663848433020237054505112719792332816554511620263744522227636868373070262339032037806745794730871654712838672084961723798254232660269603616053019744486883184613519734318047
abbrev p670_15 : ℕ := 615344358695708639786138999331641465851296089103484183648088231094025998019628023458121498843081534552323130877404760506626266691535922124420661122855007976638084693313101851845692434843032401558982605099228727168231607985265623261863600912473392403558016400936092365987949210480327693885520003750190486389085950551020249659817832425825221593756630592959552371752814803374721563471280502663857100578417273957217791949482803977742401286076503333015637985506782305429179623159138724489628481318569293134596896934323733288192951397502243182541346226993699324951589
abbrev p670_16 : ℕ := 1043024255418285053859054265332577567631265486604547600405718935173082826752921978612864891559131890746214023490441590476793033511680599217106903704566962219591430378749710984364809397461343662485814341918273838524309225637024447197100065480307712051119360130350042871237439134489695151117010322401771047011339074672019340826469263376087627872879490163129681697713366764322822702212922587499832611720736946075338256237689474824076941810310578219137544657188746161703944362254089316292224434796568111678123661016483836732896112051243610186588956575513203
abbrev p670_17 : ℕ := 241776600699648830287217029516128318876046705286172369125108700781892171245461747476324731469432519876266579390459339470744792190931988691958021257433231854332737686311940422894021649851957269931806755196632785935166718970103024385048693899005032927936801142872054443958608979240536724769523579923369476502590415648850449189136846123526203793829920707697152834776000327810038012270104849221272859860489776429039116202910885705885765762495612477088860921704175755898135966912297991416158933050157803467435068309784529644735466585840038234394583902323
abbrev p670_18 : ℕ := 293673386947455349900176645624266132799916803054805351646708427203604310596904285126790671833088605968616637017674750718761438569111009921191255092329295667512957480422236339943472300994501617827878053255781462940087161866504176426419915726535476127237746807750490042268049614018154992677486621107814667074569387318304312539348121873725930272731856552519474862044734297843066132408091679288304460807051710658413718631323630025305509915758779265092494520881744374308915330685027975138141372828613938121014629646377372307833476219169058816076687
abbrev p670_19 : ℕ := 1978232546746844757046624521071358694737996358806314618896252617551487664760471727923717237100961282769553261042760684464497464457312020341743059812703592215167672357262489209184122420338800825670056946664095191122164508364184918357234754175968795860177750819066617120461728686806791197121814289350454351793645977568981510000282470498834366307376807403539735716524001340108390044551532020573912870111053284648372729560328620239404244338767445393557273224322724792063502151499085411358078480733842227929846536796727655128761193299
abbrev p670_20 : ℕ := 2115872145696551102837293286662009045132939185780523449831223540055647596564595210994094049088197626575945063359349744707462615027463551853355701554527137004443742233279557718318456322578879517139498461054127220973726383325919294375666217275989167174014572793881392801896299152645868437015262851556504586322333751244261762791276546924945936368641504372531002749433966745145823437013639866110100399351719058293522406481689033959577699288672210167569269408200580256811058383647916416106923673525883762245315408037498477091109
abbrev p670_21 : ℕ := 5557304612253707206200926242356489130987556029956042661070714231039490926276700400736704049399351898714497734453858226869382934070229414001079085842618997371994668563738991938726451683244848148829559927093912788796877132804379855784609672184508656412503197109813476791167135513987946262607327245172881542783317206266084195105634483033616141977464551450013906406982066935435427748832232333674244879650870022112481801992813600428148177129048475931508256945689363249223947473443931439370342267571049539480337811299
abbrev p670_22 : ℕ := 10170683153317699340197726317431644499909117710844576779518771415729298140075632391045179000533731011139566743704178812890668387504081733361664040615193879997935573499744343938647381234907405212986726556830260130048431545456743529649395746905620592172693902020447458007169496641693597623584841221786081629194526857032625354549160648594532617136629477655322498171379648628728612575024065493871148228435236159400487847651466030034432063315187615196294073385354484867653114736543717697343296394795412609199
abbrev p670_23 : ℕ := 75694741183065258810029603547435246532122625876128190419375243479808760347811579160377485969557596342819929606300671658776463298570943948508575860805254769031414182232165299976884778155827241185583869980174311280486159620618993594864905338595466910452994084837019712396947296105128136716051286114680137929270405982919474664252884138483864773287821844222496129510375442413748315961717612160101953371396552362478791369484951689180506248981447221297993922719553059729430553009428005323999261
abbrev p670_24 : ℕ := 400501276100874385238251870621350510751971565482159737668652081903750054750325815663372941637870880120740368287305141051727319040057904489463364342884945867891080329270715872893570254792736725849650105715207996193048463601158696269126483272991950074116994102990827342859519549127789771136996079038862366203028475071212177834431907641898537523042850111535237232043916392393412941418212350694765841000811696905189893437237117102502661614245118337333530858289000744277168613058197808419991
abbrev p670_25 : ℕ := 4035253027904923910264519218527534824041781244302021612692470446412323427515528074333344990403693891302703972497023554978755080549317239272083422035250063358722335650518860076727902987473553820296882299038722126319565989931453070631639753676757928057460063386821649059478610900104072692555606806691173212165871321521938273548300725713217886589228786947250824258976074514472217444788353572271261581503607202194319083374714555677888436241330015050012279981220069005518509216582537
abbrev p670_26 : ℕ := 300222919426033870927902152848563724218292439432579414041224044540937231045070944464649051399977344545816425121809470689869386335908757542829372030713673545696965702967047640174695941052679518350384997729216214080380445258207741428941709781160762202583272556270546708096554760708264310770711851915110853553436375382680406776086317813400212615068324092056348828328422625170904757808256465635409814269183663729911303557225129793083999689394897941074948297751280690877971779
abbrev p670_27 : ℕ := 3108895395272125329328274631077920701449662308117298657345773949620864159772504058907610634882595289853021416001092179580086635834571731537339850580555598025214775994025490997884372221444557967364112683461734242669805478551167987956193821735892574371554694539688202398112587054857389866393285249910649775397622310864043704021337994307747629712117910086499716252245231727245539572933215882016802932970287731312395577256137085228665773424410256267465894492906902199529
abbrev p670_28 : ℕ := 1423043171239322839079238489538599358251681743514427547455933690780830237900715233014670645247756268921250072198887994571327206237983075019846230362721252457985579737988567588088159882925906709750898948431174766744200044017634732779312788266960226984154255265792923230793008947308638856975349645928998196608106182849289712617597822659973674789525652658314899149344531238347728062170625206627631987126948940655460809750257218826744358282744878563825171303
abbrev p670_29 : ℕ := 2344387432025243556967443969585830903215291175476816387901043971632339765899036627701269596783782980100906214495696860908282053110351029686731845737596791528806556405252994379057924024589632141270014742061243437799341093933500494684655012504252821871913891137651724923755321195955817173212490373707154202492907736129728567651314085116762896562409600178195000894364764507293365744863819331258610476784348835919313433494387666322197852643881893500444571
abbrev p670_30 : ℕ := 1561939927681036510176729759612519364223275802921270645409972484673916802793787868107077123714965301966021284780692861856810450275170985043909855700632628389661286977278355506327587232355584593793164793951288871214854889152190931921088638308168924703375454412935759385551354635052726195467948898089071867912774393006738209620211785549841274088203051599087403189700815559337474186836196201471675007338203063702635237275916591884511323524526059
abbrev p670_31 : ℕ := 22410834630246987946563883158047934977717806364394825300107574488744533243329584201433762083268568054236037129677101715051641603328337596537950387227809850524046114394039170341485488460280355599777099664632188780734189519049418447844499984878105932146439895763577236161342549096994041358163725564949540273997781048255588693178219754324674536951262903246591607482832379797095674473567240615749466510259719690389174848944308239090458691
abbrev p670_32 : ℕ := 356109305033301692691398268698031319734119314436189112208368515515008974570971589928895248817208848541994898586160653126154234090212176474854673402920249903341155328425484042717177815527353833729711444486057661374248218350178084593272904232065354407184114755087142850046290998763458486744270921109331844712621405438926951294070033739353357007392374653210897927376654799531563935524392260987818711218542057995512104825068699
abbrev p670_33 : ℕ := 14154913150222660493338034370698438657052202656657489156863364159114753739207074883889627506845092954209193838387815133403062011694577330266900127312196911652005538135999842702805382603042922081632540125846953706095165600026261030729609785677839536237778031413848658627508874033091479476813106809294542741989783521658028826479415472189947328929033520828393997195965634047614096574228999249066248525923484045315295237867
abbrev p670_34 : ℕ := 46023655329203502902068835478941596578881787280841122744731068763156100986436881919890967137045043337428012348061488455791336835810024895068946644948624293695585961715744372220411041284567334375468243700253161776160735017607614104010293387006538039100193592958798622199326675998956340167231481937345775766320419310577739740094950680861367010414928681378801835258355241646229990244564332059486037845838701607
abbrev p670_35 : ℕ := 14139562970806211482449789022936591640219341607333900287663203055020129607416162282958960777671047884342526396074628491380939353960552737139594711863577969624039760204360480516606381556176898973586200151347204905674369770910466586112699492600679403654199415517032974104175079431247284301600012345300575638878549185079878814823224302211702703954484555989168950203311065306282089029305880238252752868601
abbrev p670_36 : ℕ := 8696526301258711314837814318834343853084524795696907150065292422366883592915545375441665741122886566140895827755377784646404458885318571870366772795599526008700460914370507037673164203534342452843227960402663604125374010505230054569819539774516155393603415914759690654003643242326785587634969342812552691152048007295515053978038289517682968864409910509584547935136299836010424212539755563331
abbrev p670_37 : ℕ := 13448309525284579974194687801958259389256752382382481540257720008847220846429772462798395305590982000683713340049272976883696154043213557114953339128377999570442903791343244295602311470351327292924381340147822104006123377319075570121287833869616616811323764257157843912892230693714657649443530906569095957188842496211552486889267396256281877358469334745997232509049888855463
abbrev p670_38 : ℕ := 105239220625446677107355055263078375037223779872777424642828121645594428635159580420684221566899724549126000407309551576702790199730910235037353578805349481723189218012201805299420223106695183475611811920276549642750895445041868228898211806840012258894519158166839766424098087370258145599011256994634597599259823399635522095965901672501989141301499222340522185817117399
abbrev p670_39 : ℕ := 13240498396233503485887505206576030136015173100640297479273698513209122629856380876136826958295802231395726925759858221059634896597085404248643953571718882235184364099975241579576722454709213783079995683464597601081097902064592953968625573114257647218543193829499584868655070823624561941245445730727677356907536156430282685048808160840416067172476606179569
abbrev p670_40 : ℕ := 3591797707795804825681792918330144157549098056853890549105827936927869052247534570235799681217038506055768285017489348463465663302430919187493835584642776557743356054512786566267462683877951471166792710785567677644804553497030219839452012732373833893568867521785882746124370057684311806865158924434406413848802633809861563900653394331308877
abbrev p670_41 : ℕ := 155321976019384030033221095569828691554397756009590485124221678777787163880985468371248373015188962336094876845805947145671058275418624049463920270047253775191441487042283389749982568508919266872760320683547709228979423991553152168284599052313445242750269061613961937005668302904359320471177526212303153782694395504027050407732401269
abbrev p670_42 : ℕ := 1283652694375074628373728062560567698796675669500747810943980816345348461826326184886350190208173242447065097899222703683231886573707636772429093140886394836292904851489003071679038989522457202811424655369461627395684849051928045441201155099224113120593896417132634966054635855224872693228847006152798709931559037834346641295765737
abbrev p670_43 : ℕ := 1491278374677700756066370163422877591929233637355519266739775351032904721260342489468022427281751295075373683788694711171719965329401748151382243993258069626156067211969696268966485150054639475511770370678344074252153296836757193790290469358111143776703197635486647922821003895409752658537176618950063158408867120744277
abbrev p670_44 : ℕ := 777610649179881193295530831863506881393093873277566792023952481805902022276051085097807571962097277085038186950830762381161435067501185309699413377651162353231010298327399173030889057967577108089505998022220511746983447954844513966175041872671289498690605284229994888621776487374114462138028165387233739732158949
abbrev p670_45 : ℕ := 115753485197696628603303330321301016027827068952283656198382070465283533301913185435788161356131444456074805852480661876848892485329906274903503758693904355147436117897602479598695428092076975777919039432187718425895607458842344620484822256213958845437855261591104051026484107320488038350220986889304321
abbrev p670_46 : ℕ := 7251194628928427245720965117754228708292445309877605329025626126532415681815209500444882780785437924643611398293038182560800115699416050187753188365529169930911458454458283775107913636245112783306525960244452287046650059045675210285115674208368896014836459345582381303654638442538797483514643
abbrev p670_47 : ℕ := 84084495389779644998329778607259398034398753549840617473075665045542118601240876890950320405225575155021758622088409645057227358319700942608778000069420428221922144901388974881441851644984591611632833800420463287663384386639715814247656486735895897623358036462365689138407520484555188971
abbrev p670_48 : ℕ := 482166982207553949601368075708620543864675496604813119494968242076481922756878341742019983360770167789507234727683686910950247662883595381830307878259479977686634356071793922169156735006746197654798689843227145721351198809351246797621299991438008189185649077735461888484285029893
abbrev p670_49 : ℕ := 14702816346490681935428324494429396030390853862318459302030318114758915931116044625890462047693389359600847452734425867572838741167448046344589414646415295527966477855486203816717799588595628955517792090873323471426569793459092077874769029711042202016770164750510245619787
abbrev p670_50 : ℕ := 33382009579654122417605884314869451919212017485363517254842737994538551261109438526467670417916060356775877055972230684711135618179800222158537246482131277766512086811576315154058281427282637791169420003502082632886605064097877693930827886967762803901897170289
abbrev p670_51 : ℕ := 178489126601090221760864314418924392810514461343814943726711260639212631129529036114654974435864806019962871449027326423524086006110133046746187030270499734938842253314245845088398616248561676495798328409359354004804455091192319091220085165942545876237
abbrev p670_52 : ℕ := 181020897154949679681636339616826977389565534291000824659202842868993728622384048475077547110211501544844093796523843050088905781056133014661414153326338454776970645153013892829119182291499321491501790201128946699024327470347127042754695287
abbrev p670_53 : ℕ := 942000604588719861615821805387654066536874665793886183219444138864419594612202479965233018831029858312313489357915375540103401998405944548647406333322721460995577652500694869454821403948233421877175492050360603915140552528771
abbrev p670_54 : ℕ := 71967648850410743373829126861667347751419214554896511673721514169666113459309424246590727259443120367978564453972463484439869804642623166035079210840781858367520144501960103025193398755911093279747777738004060804772879
abbrev p670_55 : ℕ := 10787362762605380004291790912200288772433879368233577061503185473517930497003278958119632980177716707165403430529935071120887472144346464902464578799309524710926638296079593791299747633301831435279827947856699
abbrev p670_56 : ℕ := 5490970608823804143564743354596957674914266337081572070059162616885546188187494001321214807645990464023727363671663732491484249856345243305781979407915371849979860145693777698094097319309894444799
abbrev p670_57 : ℕ := 11974250049367722725208278059469554925568955005162719916716786328217782877050673263545989885597107429796950416010232150670366964912524376377749269599937113624240050497651575824193916254101
abbrev p670_58 : ℕ := 36079882655291944471165652906017944897030379136516217350788865394420821795938521933790434524300793448648463054341776574585625883463769820695259348316586468937600071128908170994541
abbrev p670_59 : ℕ := 3845235399860453957456401926575301679769645804836326934509815186308259309558493705645114359439823038498980389253813600325199901164601401268117824070108041192145110541939
abbrev p670_60 : ℕ := 924569019687534989598670704203225786074714021459827214642404892752534188218824925635431999935867279382297958371198658011460212859305889759216833694775431958100501
abbrev p670_61 : ℕ := 3042430366370108318928592908121883530583122265213193091822578007030491952054185298673624743271437800809920616262785757046636684606930446959667070399
abbrev p670_62 : ℕ := 534203762556270268244893863297237917554569382142918169867746647417168740994302189791733228015519647080709425010296431200738558997088447
abbrev p670_63 : ℕ := 3265017136405081185997817570855618921781142189625793782828892300202326853860527116268526903577452421385894278025945129263711
abbrev p670_64 : ℕ := 208760686470913119309323374095627808298026994221598067955811522654367279964568840081389099038724552069977027942927187339
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_0 : PLift (MO239499.linkOKN p670_0 p670_1 921312544883707093652745900419452854717003719306972279110033445063199009309543260276704342493331044329353420489181540262273858951447338943632666266210775811800090470901083298219830162921619522472046686698047752690899098096678702387759920326725984223272876983048594616925118000141461482507573056742807262972149451327951786570192591695275681531501457523809382412573171947551802040628458557693450126915679595012401736710907624666727688784511513779118170439287341190333201430318698942285515216270798775799760264056027780643584724584428750445288826364631333239506185269001101376808195373519931828428927552163158587225492894357790552088249300599950938935640790576324150317008 644953544735670426251287995804965071499148151424590847481374694962431803413141371504231488512520749529435317706817553586124523348097082194315639171546086130386304412472951097632992721170823660957036524287318721674406464674359824769759397543425167888396147096780067043447048539477847002819857575131486052211780772184477587263525233626008933290045903673043806823274490154248377642884065695973617396991348406352381192509359100229071291208052595259297595906689503913333152288444886235526019882809676074903727062840336305741403836442667188582942460998046683853311105685878722909843657384003934443154675900552820078376743936531471542237002055308326968936201618524265204225023 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_1 : PLift (MO239499.linkOKN p670_1 p670_2 64448749045511883104562072343790398880676916427390258207459887216297953122992670251639667181308616073261074063461766434634078166859960605322396523958926840986178737341517312053988390799375979996255056723535929665946664912829153964351681821794926957266732177034480414570655969706902059260872229998837208750491141854895150480826840060716207173855185663213315087888479163510546307948619442582209211985406975289837292828697930724469070518326843495459616311247349646901615953634719428350939723056790234284819312198317008394317767835726629137239376937548332051296228176786366475827159391218238292472306695576747956747725794006745020432798048060413046665639649526931039910879 151385298728844337941632224339832140695501038787960418904557509888758515073310399336197359716168343995417027483616001946512049386347098102532824808899795078644573560739397893692905133824835318031590895945248321295701755142647641656605447853504151376170407288824550486004921417147209963699362579269818144640414675722182915032698395089249974805302917251015321544823093050517315335174523117229244175129492088482290928483431286153645074228325009870301229377351884461721243571091239403394179151375975236571741675536274644233171232149207135728873859665030027521067606396596943562130279578798224085228626627759450247898813005955089345408643864215126573231733813026244015043180 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_2 : PLift (MO239499.linkOKN p670_2 p670_3 4406748563725020926672434742824962028851468976188127436315496787490508554558750044829396216464124372212699877358312240274018606221955793625822146972003015533240103881701160451750565586686115076450896591224923818673342342792054880338666718977741950389847767978110998597989301146430057715308593997456483483674688654857290785865904809499091834172006982072811766023066926199161520457943327934185604678022613264261524438848032991196923637798527907229129784315944885516331839032223451396783316930950303359135424365483919135998376571389304588086800025576721016566544132550797820463570774798423493918036525240195417699783534991288999477203183740688846510327255220173278 25761134299079764160314043797569665988667439622162926786856363353112216227273633756177588978283662939019974081731839874553042138339763447779112348473198782693531963013925402769840661953665441646470217779948604968190316584060875519296405209065586231934404707335999477107953687033079443653005385377369053311239837034999564936467098641932234796182193788548093102377864719138141819566660798246492680406414811661927529045087294440766654496986191171334126672366667533047342006667590978862335420422762051802417396693417591928348111206175713099046822776506699858468122057073086607695028545566998205255864207112059262429005871532760453188053521926757725624981146933379237 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_3 : PLift (MO239499.linkOKN p670_3 p670_4 104563116876984876701129684615628325621141199363920334095978444662955320139663468781932333221461102372990069977790564959391746497748483554292436489920081882773244421257237670455754536956749078025865378888720900089647310558868822921909233476353536967759064631164410851505752258910849697865031338137847513995648543209251803328534405949012675428417590600332385031747235082173995807191538352372146922742144488835454562921924968824907399593575331432851176840951693654891025727831858625870806752105752414503376969875110789578328139244720628254960216440731282495733468319195470416402140849193912466573264651402155718074362620382781787150387322177179150072489269008 25597070138081935252779122335091610020567826811592542856334665189302529211493142773073594100794841123665500335861901489316870111899839879190914130207745382821118812803727930183800738728951882296501492734156535273058696774043948789832536643560418881108465598178531571858589209294613629350721540728881287909072676937474615720923529690777051591108797520330771747504183580901493604074007369407303663382356405926392561013619703194425362499062834948475900008376574685555711136239456030251897762989782047950455833850401950618072011584988573763979324033764382386288461687851826938921586759093810771432255172015286408407072445987158037808138892642584569305392107369 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_4 : PLift (MO239499.linkOKN p670_4 p670_5 13399459345048078027407089593938688521434282771613634517547520582409220713087302979376247040079245046225398065180610014398627497918835066952113383365983385100148644627857131076714723729096843901402380918482726811783939080061235571183269513075328354029552103863029614847326294793594075160460582670014453848392691162216332261572249310589587842425337766527495913982829336540029841758965962196442055943896751455214697709547646356384589391068103120491239851406183718343106508169062320309485942012937096124022791141389523892698046455703446917674159790267578274956652000910096198420302700714629003996453576313067650403491359914803836086325112535169983043981 21151444230365865049247876581409991207353119639644994314020862506466125816633154606149500298128547732009770373913764264937959944601215376458566176947559683264147463351199625120014544984639008125369006624860357374183108495689989616212499343782724662366871499677313198502841632930066623723545179599112686541898707125408488109169049317955063879165112169069161685388621401447640851463898660602209893672400639972104125393139198703116500813338970695232589215459339862041952300852531475321465301300635639460925822829640015546899964326039389012924526265252050232438825432520260691999041254240205951853526879977977490355831993079119092910665120874762425632091 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_5 : PLift (MO239499.linkOKN p670_5 p670_6 915710104924259995457433663162599891255108160774472277728947848845698403986906571147547744194560927167096243208654393099285099908172322465944483242037493004806948131297215343056021306097286714977740785039353877547749793810007759784735273641245794684686748932274865261482304464168802648661354922249062358431826472931977632776117996760474721584814698917105699160638237132413184658196007604556204973853960045834798081559134127956564411565978596879140646127254984570216129019584982654679154428227550693335634779616565118296387797938275526913512097400226746196166852088868877527009392375061664078504289741620628552694442024536850325610861315 2869173430001090972610252884784722113129198509505163785626329861208709045991245069200048308225582452394810815462860800243285982675160304715657802345035469677228139309335846788023567276915759091867892652853855401204093100774035422233537323089951590269556180950356193281973943744740244225393182883057744854324176083749567328270093812534522721278658455196934075554965898323123564267675439205472842198915834795424253526043457069442614431576504204132723931033842718679085692791231076203329290007219208337489251655862379368998037787479761002860927624461983465602518926187310048230331212863600255805152730612158690872576756024377391602455479225 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_6 : PLift (MO239499.linkOKN p670_6 p670_7 2152249414898630484064579744469626227332203969349929333377182476169444692504546459424244918044583045689084120314327653598695428029401901320253508559894015804754527453985116501923713735231486078436153247120972738237765037641686374420139751927799897991762029037134081181368362056249770811507954317230871396103837939655063696805086759542434493687201294973828348558481281954315823970036324349659368606162142307690364637280561252656520315352061672249374659963584184922818627630454491091610586432068783003270815275644759801789640370936949307318113382766507252604506879035796480990598069975242276816904233888490819133664299858888173779640 5666549146786537305870320082413260187067442532960489032849478037495927044965007778170255197375190969379153081705983590009832948774749711905384818418951960728883615570168859772604518245585690175478102168338700814510544669481106564171752621273687168009628829702051949494170338499986893894175279023858203316984652692529042041963703601184185141777917611152677939047872755850431888947362016546445988821322372767570908969401955910409879330357499505282065558053700911655153046469454275914091092433654841077970937269996203870329543902126152514578705919623301754824313512770959029372231650740820567776643254850799295351475334246801292403395 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_7 : PLift (MO239499.linkOKN p670_7 p670_8 8497496964322603939039709138798650343583178368090478553276187710523316999418549489726320775713160440964707202954357700090941324471929281359092714491800134656115339892706782265579924346869370636987611137791036849970448057320432814615801052752448730392295038141504334464614228235743091972904116113410120516603625567159901516681024611725394361854795479030839031141627379048220001209405788888083941865553926719353057835352569208521325686696337921329726601842346855012701408173039689505550278422679534042046585487346200247004264542216163671189725268304751740267924570603468619548889676670166940633094675338896310840728229452164262 8898244209906885583880216002236813448961513433675040107583035680789955616151223353078254655554775120655364942941506523206696485984178618773348785892508239205075189654540875698319378111956945747932886801409061510447606561225138184780024271832813638202530752915526546099241914918887069194217813792038542078123299743235805396415768968756293793164814316523130589073158505295292038694086705089579974957455563721849555781002886082979274306118674279031496806596826759825818108509775097487479162154904980377350610929085610577542992135059869136048174591922650078987918847292968635133494239711407615771573935596168438070581416401468350 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_8 : PLift (MO239499.linkOKN p670_8 p670_9 1342741388417027340155469747276227592722265000706034009646552584284437482449948883106642918014635164090946885500381450611322473722056145722864474394163527278112728652252161763241448809330327466246602000121818928137318667186060211604227800733654362238329332707467115064133274602219139590610707372236198049964109347414763829235991918474619169744130338042716028833493595984124694159207848597827099547509270085754071269359613824095781401635629035695683443203571003013386101169215303135982869643824182999765556947269639288369335392317636134594066536610274268593892774405849371666377912209362273279943747363893392802754729294 37004782728080474660307550732324169814087374470033648955695798875860046869873503613471189401467607056871821091319878753399411474903895150897524060756060517337537228879320861094005428612084326167701690981436684668337139219368947334922893935033607914838948689669119385604648536190389257411638667513443091247839892313991803296117547410630013069998539613561139640041323849474896961113978284832635633752798566062310610765670820485270296395309035848067626784314467269499004696248843264653821071037385538093720646290951044820234114199233471297970933773707683145946656464628419177411837004556676943802959442134604120976732689582 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_9 : PLift (MO239499.linkOKN p670_9 p670_10 159577186103548372167518468842800441269688019965714729185465848057742385181248460918698278860051870819559515793601156069761009699345023846406439081039449317815339023480752158041669909641454619447560889383625025844129100326194673477478842603131277721007752427731308973463028934708222506844157610878190810291910132321202011872861651900554925079128499481530512521701381094648040793049572457262457684491731996160326485733408939159523962110984934155179668853003221177773617987170130078496242183655783876567786299092580195056879101997300083527388727578621183665417016106164269209268197490212322365575405372002956222211 100433367566392412244872701062787845107631631677420944896200693035587306662321527102962182922719286867720631443995207101530476622912463369312506156423237600006675619644504951405531604736822398688592292804500294557588507626924812715226630153402455134703361372620621857820629308429896777797307737555352850388292079771391255766755651514102385905918032839009465402545125893734323934521855549465293709729342469640976941939885376627653257495818799870141182722410908051677849618893015882374641128128412753268185897481822485541276076171704976314608355074334476586789771526537680514887858468139332265382065512826820754045 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_10 : PLift (MO239499.linkOKN p670_10 p670_11 15297421770984044398843147053728466512097998183040961982963043915897837980520037466227806923550870677233189777077902873733694586043245307378882877948089499732347019307676878116352423979097621873905741257710170360781743812708448388911114519430054969546930651097819846004845481324306033387655247641489283667723896972899795192956851703867616167686851121015967656261523115809313599051496634533064863818854089568944498798503455293046487708836655740993057354111258754772871854889225677861326185101770114412007795784930995643998356784215353793208536993164327681558334638606453640904269026576800476594364434690884072 92558629935735169788545312490826895531211752066943006640823401175840131217552438385901462000567392300218488515234185763963123748367453379910556120457563645501170288843397706486300007411001416363937538680875147029576199033131772856490324188938304900021654645282509106938166586553204577992796192895120688939181185963853111389227309718736262219960984275915009570396763236842031807237303950866546758786296914592032620750616237183297512149830218315972099551996362000170402939764035392108816876479031000773761342565824045028474758608948618926314590284357506577844312248230909919837818597428840455352405233116877199 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_11 : PLift (MO239499.linkOKN p670_11 p670_12 29452012217594885803136961143952691833633521440327702928077711132392691377779096866045996543584819712887855516924987703075407975611547777440647305381886352396759366668308191235022866950650051621104414644500845109531986176529908863565507575249962673193428048920932698348791997967447043403756615781848217546213675905928569197140203583013714271111456269175923880713378162046289044207768789176594096685882761879828253364896946230616346075846585601239851297490682952923396337972080789222474837287492193357825938784944642929519684570102091477165858882178649528817369563058688864283094747501146311605217116000 28572892871988175287697658334319254693909373079115549558534542145662025495726292332891618348889810098931914294811113491947799609646891063392103811492075798467373306651410757268967954728352799048843199519367956094675089379327888692802512207198879877279199209932554701642686955073524005709894237319551073008618055220594293928358658656398619618292631079656449492051608660226863270931737032828458328412655856771825646379896728550721366479033001349866917675800106127266754127994167156907735938326265772407957338893210591664070605799232306480609042607877657713517734544080936938010733135363299959004638748761 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_12 : PLift (MO239499.linkOKN p670_12 p670_13 273231739026933323374004035222639994944410435726065170016898456690909170381406646741257152417172897009143011670777087273751547245839822604323190589336927567936881537720125046283166376896832068012735876911635759466423548583220220440955326952025282549048840053762029673150687946052061245658938241132256267517307251864615214071088837101481259605037138386100146899276403064571016809228316906490381487312372596757459471781882140293461375443324148759042527508116564959477305372583122231754271950921284636028452318048592629629086902349144632222529076560903390578206048227118436900054032170 708776375883627207685857310320725060191106158917185573635363689314888020246842705952686963226738150908739384430485312902797374885774173052792231343497697011694886513782876480369073516182333650537387101051489932692542558899626581075880588775680750035884400429669324586961090059827195297424404320063750102600751767246885274004696606203157931057313433923128430759498244941384556338589528306944600034638881142633458539266809055932248628995709170313889733578864999580401387076636854295099355192418626146491209413942825525884232612360862082214185395429607118473920221993630045000046341085 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_13 : PLift (MO239499.linkOKN p670_13 p670_14 51065489399778702644298960839941785094075275086944861138047345335225860057411032959521794066700240983736352224383935753736605780108905880523165301201536579509172226556060198604398859162288920975709841648299183178607840064606410960287560016494431655009505717439975669341414200759512088434141150875895545315688889704853175881663514473602459919901827602957582090553973791360074879080208018233575839327852139970833483187356496522296550413736176124108243067262266745309521754855085758209688697251142929200077780825293260578088144056630176819602565298034014084178400936452412816764 49381409420394837184667316147913769330257234692280571712435219267225224990069204989634652373923449795728184794174802245376139395576638873910315531832721865081804342955680836459684657705123841896248263527080677462054577602082218952767826462105939342969312730316660228549899590696963945295645396280632726701418854856963366941357318837362748029910908911956328256358375982026828951134014267655696414902321801774337889700105121482335719184798177986129230960541269967003238079928224093459695034964180708663938541669464359556117627898686402307413536435365411433223024851941570352245 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_14 : PLift (MO239499.linkOKN p670_14 p670_15 61144576177102130793864691075403252262202362319632452425173595185394159518025547380428662763753015856502339649600750252625183343590949044583437988397784800619289765902008035517442822619930386437599078651501703489228073759952814284197172816338207149003353431677237933173811760401607374909804357010079461862590374042662027158278149831355694803512022975123769391556648965530256958574469756437817643310541718922453077978525790465167964007282897760312664721126561555413583533563367634991761771935163848703443774437873365398760658819401668322057063578154531804789084561853414 2959474645518110266167918357940589225147938929418769879982383478769351221492276678696488804323818535289289494539542515902853836404106674738636509596976152906908784210501693925961850773983465863413532590225055071083711565320005715789659967495362399779452804942917844242685573529789157653240902212219833961891031572955256063972498895025532756273556729317933731039586889355364999993800207409919520807354136651898638298442591311643277192779489789828661718189112874225357404439988832731889470721223443336963640712712967355920734302261019139118996418052582724213995737871990 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_15 : PLift (MO239499.linkOKN p670_15 p670_16 103590219332847600806953811511800032290092286753344354355101814154651027496910522066089135552076894212390934736169327585106921372461628917474209010002142300815373058190117448361547910046017828635375101056253591266127620615607857823098106417702898584285843745415498291196699401963100278939575799382647649684035248362984975612807270596021984974423226058550082873482395050461910367596607778026544779031271053059010283677964661753714267741457496171921611579092329764028427469677300764317369751571334886087734608704468166169986602634281639324012033264446491009628446 7889227207456400563056722456621088519929609753076458498795938561192654589421207794922530116146352388984229522907551294233675141314752186490949791891381513658125591590594572538308459914512902743645072124811731137765039756120144289375190585733696881017535287823383091739132315521149338221046385924569242125912119600047629577488855430321608412732197880947076180507649986780800699512341649649012296304153546035510098160849936442086661855862797866947258155404361200384288461324235240044771178484696625491876359175825032906776955088009077790944182576558107822332800 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_16 : PLift (MO239499.linkOKN p670_16 p670_17 864883460029269835058309983903157587516283357954238046741001107038381020025113372278881838753280547369208593446743889022240813997789641943605471399114169049840578981268835918652513218841803632141168933582580624740413762087918530592175520790551239444273536762306965930234304654665620195132359498998488408121954037393976584799476501114267605617810132380136084925803753990639797464945512401059706551967914517274438408398172973381888680777486846926798075653909909611497441145873111188719071342270841659876704081309819687044993832200031774710746524173402198 918554350669063362149416165426631117939016361429687093456529826428950848048214519065814205320856260907069828553347494137850663530768489677489568236220494836974292420372262703053847582251205419991295206287419587118806904550020534640607435750754823038188527745791056894777359088062574949861587462679106565453489403081008145711709700372552394178689347949039187808343582422984107929513951812081849593946534268707030125444476108454343718709552897041319475079421336914159049744313499754758565516488154276804484155568028625007287062294975178346565383853325099 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_17 : PLift (MO239499.linkOKN p670_17 p670_18 29056871596309940456965582262038121812151275607058195185361600153409316485670545851383294843312924045756043021996321965178002042476178327292810437425146140674571228861587416569885480896051035260228944069420553416274631980153505227427367510152401707905492290786760659075143039999143554363525613664434343626127132227413421953366662507600067980664382795191125787699934384179807782631613356530082365456567115675807103661072218190408855063036293655559371588241170032918077202292187263221246040115189454492023408524671084258015148475192564191026148051999 180238013342894153950691573111160663635376545090833130601526290962248180180474249772052888718281625425635426357268840844233898083177545777579546397874686568432920722277025336325798612796505318803277529807253904810936930518208049835726858427282861474155177152753061855439804115438194819784068750926886817377505127021460800659877937148544044482406196859843097827194248238966212009350724929430771978383184552805715879296967362595593660072238900489276683691623246535828429319752379996884951806355664986973284072588668672824770233860685797482964260866767 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_18 : PLift (MO239499.linkOKN p670_18 p670_19 253271022789838609141625220447814712266003856926345100343646918658808454937392015619970338370749155855483400421818113143797883661516946384388768278113582139260710506862867848386064189689841121249344922480477281323795648202458371452100978532323486960532216102905871387154272527670306376966551293084652996272961589608808010597711840708635274583571842955156762154336305459063211574248531467211016692735075272033996085751006052344213988042715625260700822857049822575743669636524968616418598914789426473559350852106068189270201514568494975905850928 88224871430139017081148338231089341389478329058316835841398397325686784461951526386741822274076445957740790709897736677991283337917945457041986520037149679681256075493051239950563394094216117158114165028962361072521327812222963034964424439081702706626525274174757028067880236771274671478246287261211981985769753329235510806674479370750780629903037115093807135618360624212278979740132249091443605983122946446437799746309839624274321209094817462967843488085489134542916383204880839783796138236914357809704575878125616270451541098514817883891968 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_19 : PLift (MO239499.linkOKN p670_19 p670_20 94824330270702012657281189673578676278562871210256510973579885563113882755111310916679531660701363035043178353721168102156332048690393318506478905044971292135756237280135035961866533089882052801776400163232539887964302619059017904906901258749480280247818445003280383536688418251787322862475608960574024164419838681125396232498227008108002420963209277216872170783853857629486012602188592396808220606186154413471759079801318715882706989788799222379035879919687273458398914794714935651092889309891361551704477839572098877804022357 130561693087428672347185804059679169223064334770840783628114845752424672742812796629068191924914364910453788080011029203347021245263363437476124603969341125509895889537541380636058930141886827631632224206491720974654916075689559608421812197138843013687588422921561649210800604793211621633007350694760163336605431972598026867326554209460334520505584384801253549720536284702796182020563697813064670084023856625861593869743992593221863746402246581564864454501190600949730921513462293621863307297330625042844877128481873531536380683 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_20 : PLift (MO239499.linkOKN p670_20 p670_21 1387191983590989891008349322009203007208635917996307857174483916068335602099483361026683084635704664578910688789761094667265560479181338331743267852390010312214695137612447599997360851213460874097317185643521539901473773438152948854048463227357467816547583323622950427935238362895604310334102688774625912808777676501095426392220820650644398174992396665203870685833075509015280254993475247346581967076172425658170046602976671720184812399096504559049282983677331595682372215650984436421647415487802081687373486242989198066559 898466179430923623709761577146010655686894596121482466013526313282245085027623786738110540262643772778546840221262122309055160310265717817379230316925818824728719460784298633391369230614804107900374032663756018640132604871170092446426400286309377259110301877509938987337265408953135697049671090098816731193535972780221288973787534930921797244631910372221619429558919220470633457811563846161763671873614924305421525037424075398148171523110730314953249017446884728010482425772903100606460190601137557508386685709010771912054 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_21 : PLift (MO239499.linkOKN p670_21 p670_22 1629362532449917801475103190129488605644755842664557760436942764988116555183723998882705890676579133676832592413964675017740734726179002163158253733687650662072533756518781808556568732748323373704524937465411814330213423476409423709031027168986244652256828610122310010281087453866679328885184900822790569658737700147883195245164880703155372794152929675111874642133767813318768687080693349159319634452632790536006274380074141755505592762416203998221850069408943863405871349983355812165270490785556689430178308969 763197237830394185256777885535308352453372634102939002411260723656053595605160249880394302138369584448260580849743281559754030828616348852039179389441111727250803198091532247732375162208822727388200418704187088703928464660470939626059859186667322660705589575479711799189635519083774104076240394089132665483219197067287362431594309222459686349458439351133352918436921983525301504639012022700652858629990704779575223012201749334112752127604566231062917015498738541784722846703505552155626923233599782214926989472 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_22 : PLift (MO239499.linkOKN p670_22 p670_23 2020236810291534397597022460399114802617369420987974870706321283132087173515546136819199018136099117411142454993582745086958220637824930543863909959505634575888492459200403881237781949401508907050741955491199999014778975869133044119308895338747331867826152374211379276373793316403926177295395878293193475490504556016609501425559727455635231245552336293378016184206265188909508928412787353504242239632717355127228387686465339936313596501075738073064492398726881675853702758204767754469112128030241064230 9813754834746852639413954561041358039224749148276754540901924298201892692133463213423459418102900566846936147092090103575552083720821623585825692711685101678409316321791332358222196407097894001843300813587879721621002361214649091825770019425550553991546372217072842778748555250446163687300758823146584623149162814802576488993398945990835389765032906314396317986644832420263321262702123192509304748959664532206316622505442527154993150004526190087104432145257238127301367668008523182604335368397863686740 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_23 : PLift (MO239499.linkOKN p670_23 p670_24 48453691773626106014518032795557952408956426214377930443933039216869557102010418138973029785904954612836463760302849774964865292565445164970462145167787279703833993332507069438488291187949609552374320828479221663517927105311198393329925571802692217843636008660623083354512494471350931414640631609014445485693364641595871830885756291600950114074209680211299112948862637351236534497600116586711042739119935987746169098416763779179600146800614369626956892115010082269013894644622356650653445 32828900712114764646183705869227423002478703869945587589007812650756453464075091806343660352058122402146745205018587436392589749305044228117720512941358661095846762448934372975849259947129366972432595454106819091748461838249237308651901891961652951498288264613078526903284753572452535181076892583898676534484048324989598997679756568190232065324067304297237116974914057501215845814419771910587384537261032670318965960548418462661979636149417742649324941952024774396376614408785971302561243 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_24 : PLift (MO239499.linkOKN p670_24 p670_25 221654115374569134108990436850445268619903567785877275699354563692279871761763149740557005907354256765522878986299010142668580056041831931295705780577972020370852768803775252001186060317295705195092940019153834420216746117136961377859352707314136802356478963332561555625496873893857190065643216277047785817494481458151273031631479246738961535138725828608244169284164868290298426508544755486434342833105649366056987714837962784865890504870900188011765961471835849342075865265669502652683 386200989877895395571149944615444422490018975494742787458856783465450336759429893371542786485387513157427991260475941105098890201124944565138167733720339412603804784933341882938659979477448841386215180129298580148677823571015802053556674949544264514875921746720390662435564180169505079589488501191345792154445546582441053094621178008220509384680640380601831817587728014180858016645573455083096584678026009093769773312002887376357733010135456142252185617904097803678487151352790033475486 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_25 : PLift (MO239499.linkOKN p670_25 p670_26 155101027453762253715445489089261210544754144351829460658126148656287269858111958583080385390410071800919780999111399982496960723328953213899678899907128018727973393973332240455164331051112012647296897103788877615484423757875912038961482497151550048749518307123750711204297894086212284301424732059607545979742175810319447590997906165888697460779306581344081313050603146630586602019347605569635397586756022777581949875734114687005722880918268776488600866232691003593624650869332 295389567521565956975014562858309518174900475751932674575049393333295826696000768054000180112875309803935709260683044703652300113166594199338891057479268192071854645152410965237299787927085583870324636601732211780259539703873233926058707017060082639800631137624650993275638318624018458243951362055898945578562717476888049431097966548539835536946969466556461515075232103297396084868733897341969692045977422923676494652599956946223447630176784136623114524705575150473669938954792 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_26 : PLift (MO239499.linkOKN p670_26 p670_27 204468975168501876442754335884617017654114681401708950225248830529040271208677585238912674065552495672631822351511944395765291066554019541830124782714263023284378203626451485784013010349126874428712523561715789254663602190606196872730266438856362960543629150676363771598014146587514472695109592036696470366406772111276849046493642707086922259693246872115226108318812421769900292636978264773571791132946067389402466630000148199099084950240865094292234351195257341281169379 184868149123116364100108271079265236204438898524624068608463947301553051614456935516048272133433465030513176655834714215562725599525255576187458761493032753486816935651622622421205444081489945397944789934904183602329002158284115109854070179825150113052294925137613600749275304991288053869019866728205778840845282241483320484627245135178531875953841496450189582535288880887089417553130533900620530027569736986043396236756600629209169604433093486599982097378759962429683934 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_27 : PLift (MO239499.linkOKN p670_27 p670_28 1959755486400942773336208739669683773940014697197940997003250253757311224643306299712294758701007044233456566512365780026443436108203273012889777168576781957501034289587443371273461505118012941736663140255801081759491298991956786107983252943464188688604907795863165722648486587391998419966897187098710519365578182944775594731155093781681013603939025823919636784808445787076072195595339968594915335518878776063201441628136611469492913934294866515702003244352139834766 1461147518772888213679931090890111314131288262949416982362563039469159177989214332733117228026883839315646974798331620471391354231125092553295244731004139900509620598384757139069009780984496903804705103428827985067704603109072692253195477046953282821784680223424918890606857897639937894400218772948177773639792323227458810554688734341177897556867532879304604373315038856423865775507981270038396619898713407956428496920460524202681286572329906129719530229955843186477 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_28 : PLift (MO239499.linkOKN p670_28 p670_29 1099105787950839213002859138731444687458406870831643974026611454465059143758377091519622434363016490846101883296997081652982190928048807968281789887576501518570204946018501682468130066244328043098551517479233784240488219523038509981320442921977512720648289995787684938300295709858820341122558003606656794977077489291536768819491443556792392837721767670108483425670967446495952908827843161290371901173152045301174071985033245817462060601748627200215189771 1031341324286177241035445459129633265400093251808097347144126456964705844804247911378618267756848285366346059346362020848860804416673291582531162437075565047742042755447923313323414929575105667241962566003007297294437721301213692192131907122579683936356208741428591532252322663092942608912373419130644514194855143643925208121271879479503434088579266070360186203359546147805803910314845279951339996809487135220275885374821858556059032363835032354146876725 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_29 : PLift (MO239499.linkOKN p670_29 p670_30 1101876376287824509067811168588886418590848335615439859258193248038046997314204370789784680741372164169693657910544577423493298784602375988119527474306143241074385884007909320382595610315866147122659808982920901856999597394844352299169801529991796873504499485595617678208795626039880779707059658583508382896109259678276334697838318197873976942495563295335945579470298740900347178607633202914688282066177084669042357854884534297660179210711373893610938 1630377396803040893128466936558011195872194403998003100021730945226979243743331552627128539302757599777602199018463354961842470279327065955370318314783863730366336628734592646102526348502287355611209007928439394856607999230308427487950720750153372151635938619703037950248727028652044427937568720916745698336279050932953598222647011435190231977771655215757938598183749211416575545967467443222797437424254822858622803892534396102954689063935063812475594 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_30 : PLift (MO239499.linkOKN p670_30 p670_31 1116250789719937243157148182539021562539456064179723788779556933769482533096550798197979145523041659333800793547562522216718436520126639045956478132319122009550834697409925244464416095809521107435694337019937014767123371506528901666929893512264049713553928769473439290191032244876102494187188308691415946959532349538338193619650583559169786702447282660679662557374272993952199140870226823561146993012501699278594662481369489700766946693832232 1123873263971778987111674115935013749915925093908711224783509603260280524868425217245667277622725668583257162535937571236858156792589674707431181998770622257678945933190969587477264126302362186829236007237201960194653316969373176365943514944621881214180606821389711159302001580417791225452480796942982812930766281747536927460027811303219178174490761103000163453379271797343293031060879643251904525726566622382240207774331224484300462470220128 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_31 : PLift (MO239499.linkOKN p670_31 p670_32 7828281479196450646407524938044405168476155102767317857467471336944164170868925735080656479658962999349432288846978821188311111859591909770257570048052495720119667304777269249573275355071233616777531694272591964253376827007066278227747746903905908581938679464841150907627213487217367832053091534935014704564122814020496534137338464714549418712783875016706318553792822275971828840371094308849765082188567841374814043428735655680165956 19986558620679025708017441064159846252529225700194275570757125203404023073637416519144009608599451970784958144332468184529221121247638374022806600989557599828559773499879326540899616532555017195751444858878810075673986513582302567166111385768877622005263882144719422664970011237370546136206647420267547639719528693446729258936432541288231072136177248910343379512352582648268528834227619170175146850613674169158433177064637442796929638 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_32 : PLift (MO239499.linkOKN p670_32 p670_33 25609145184546038161391651660497909586774321525190712708125180624456708302231928819871347778717803695529135442853708152458491826873943311541475765671061679957016368736288205700898622892379416530193615799839876738294023479662603430721968370491041065327300879172235252651914967840898994244851289157079027972316186107374805338464441975316991188443835843814294734935710384912674508940067756995442670025036742405991697575428454 136659042085616092283229518812807706659596257971528953450529595166493628324802632422624647972646261083904276293763384903393780879799982607585140120375839804090734621933815579189008258321026303678272053502811692807674031077501114823012560302890416587388272797170864193671376846997302338854376619679293288084280921152311553803783858009082349699407597843541740293567122067573975821870870499626919120030890271100423414707642618 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_33 : PLift (MO239499.linkOKN p670_33 p670_34 6353680023055288132734755235132824670386492443521926391012400279060508865411486471535789873156539515086402332240373701283708985486134185885564561555584223133292314062686079493128053583532145722606246255237511278199049874706233459979089208787638786556269944793191018922546630859516103610191180086378258782558502341352765418694768915505907626104405056087612021414127327286801904263444070211338877306301582040681586647356 1124049373473407223298159981666233756856943969228869152358094238458747884256052258073619469057534715899268428550035200213075202762821780383576622332426678644441616199808019344080663014420416406887508787607821723236547841116490056167211064860957066751857662379530346417253436963475912391298160083660649868065267246908143656019741583530057571296107400984843207610099032638961231721239700110953089516454759508067482316749 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_34 : PLift (MO239499.linkOKN p670_34 p670_35 42005867201519395781384119088606946225875215882562057862100363863893935117030868190238011443440511980900889664994709027742583610009092701257969725505018839703250610791138177515408704486653072670126587339445244714485985642042606125723368704560874826791632815896207706823694179608924715914002720314826957712132812128057314587634379367919070852711960727340290024750894386544165062938680922368228495924836212691 12235629872638003654860044931210759053907115790514992972508970266969196220668262278634389477180129031717261786361831072960732849734683286813549011400174815162667761150264437750770848273779677550063087240057996179578481634804961672503146320116567964263882884335418249094158853723705623413117825046871515175488770989883551865060682495498010328634711171277485760208459742663518725527169800781150846303004958445 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_35 : PLift (MO239499.linkOKN p670_35 p670_36 11678420469758991736917677780823819206956380978743709160954435683563467458889768077584146712120055183977423027504782038877479006602859403825007485454477113050451941473278213249377464804207344938114648637604521818831062498720690692879838453476828722960862558230785176554593628268490450484747270865572552629876634901029909001586142782160221495811808190374833113401214473387573172805103800448646816346209 450622931935002246934138816839322496915353096104723240221815651763541012741332665552459812686526758667845191646064845143698846869896566964597391508890184819203607483215553048997996155017665458349744681207996210037059814197909306957161887501612358500999423283032054052884821346718251887211485926363720360913608708672860309950790539745481514148132255370986909936076124804516920581575928247977348698376 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_36 : PLift (MO239499.linkOKN p670_36 p670_37 5214858883555580974814584285646060685109678800070273799932420885571718353100750149930495514026705633986727621732338034315062546573422615630942626429164352082836891601311999377006067666561487354865273905000190579279041559031819159434728654575028936162055158792542822714873968849279833810454507500824986243697437683773997051718947685239254928709355434120034616261528604932771144955790383076196 508921755498041034379446437459918158674825370127716622007846700958349486821760460427717745900870195296533908904533061429934938182289535596623243763203932004831363476295167940790910734373514092705871854174602501906194720222659739999488524724501006938259274844682211088216244316690862059041995426989097607595882960501671776913751850587358222438453591730360309565669169682097204859743785330328 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_37 : PLift (MO239499.linkOKN p670_37 p670_38 8815302612949962863312295435498446765827288185922747779058958387797862444667429750530179143945763358621854273703770590281376939077241889705346775645024850672808020894788586157368965340523143255914322865409372652936415664158129016606936482798401962772406022973825057326888529719928676546009763885377172120882062665463383789986077508440423093079688274283779878194643267876627 7993947645924017783560993190616633994421641349290348652015702711283809430496881975532731660369471211824775446319804439542777552580006565927962720694067842476684650117846076941140783856463439366715934164623606188234444524281866467002286994216775984234493463421032264530488775937212664281693276243336615929586742496745394206139477665887108214579412794182571225402248589481013 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_38 : PLift (MO239499.linkOKN p670_38 p670_39 20249681960190882115348971684359861952826979409035112784746966553399226698687849695882598536251737828205424133458073181898932714244039114989404848973587853461635272766822147114818594624774162163311678928504065197145586369322622927939420528270586070974853340839871048627146184408388187024626715142576013871698039993216130369392775205954861732365740629786776115411287139 5351858731078011574797335948945794154336010864752897884179093381364486349143480016860667038869921177337290021737142604720621386457987731995984421680749456044379084421688002000602017401341061001635976462907304000340347760635532122217864514414548311518117260165265490382609700553457610205161763611827131256911262426525768617213119372149136951003998202081736824396149539 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_39 : PLift (MO239499.linkOKN p670_39 p670_40 9931507817597129332528457712932724503618600740569832900304473309107865635325473071962220026264826877048563766145096932992981459223517305218920902430615315484981649621328258562781923960385977141391460049433753109128635271938061463072609947202105535787409894543458851632981373166219902971077324196980854329120022670571538759041075446270994130936363940711996 2229636115675204507034723612580937434886375538707844014858782686685432266988755758420715615400509889261053681101713685373325919936417208012000343379617041188229137710380292526053039029256076834505447879040835304755324471716912609247634756035248682474944100624760340417794269727975078403776276237122879667215862666836991796868837504592392839769530200821665 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_40 : PLift (MO239499.linkOKN p670_40 p670_41 2845137513239436872310774742580040914801428030679142632794518085323407523109131625824593242891159003877335289558695210915799213295086156913429805520918650668292329000074805075368607810330599211985758748705694938005456044971222829243401818530331996130390663522482307303394906957538067434241832508909817808784470609404949158577991495941596550 2044360388823019412057653312729240172116742372714643457187170174276022514433044803207965444565205044015921076232388878375419296529219558381459572033327680398048055915380705685652043015268363152375382409064680576980490831373368165596063726496081551002653599065293285351449706835089245469193271151314639906959726748016251346400081013918781794 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_41 : PLift (MO239499.linkOKN p670_41 p670_42 48169878538317845389932828821080995470874488013377916700553819941726406063724630070169510050408943317535364416229825646459157748216879367296927348189987759628629463898595246308484950598031829977421963737797858234118899285343145226938373765701294985966093449316507026621622115932912496210527051690716574636573919669328462198898323196 113227430680044149648975282519687080798809993346541477341880381315512814338140069304338598458836718273981175446514197780933171269022351789200269563474424925240376565969163953109498816651539387413515671381312990843114520756668430111755572086328265603384146623510917883640363658275725124079287614459630231979805007713285169655202482861 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_42 : PLift (MO239499.linkOKN p670_42 p670_43 199716583555559795170973863436561821191132271183671639917900075471128513567947971557289914002794911323789534182823988808035170378561879215702398688543052870315487604536589711295918227944035114155518879679226054896954126338363262382125273015294110734718846087153374271769281538083793429111912272806910851511918020856152018987676609 678541215962552580820174879462542170955928829214714608691010528586936184375906230484472467945022045805533749342104314311785802484276240368360402526563255394080352509224025714734766700279377086248504207848647634165457367354315472838680314837778648809336623758629860014938990227033642544442868590054172302400412357632023838469118596 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_43 : PLift (MO239499.linkOKN p670_43 p670_44 442083158666472195719309315377207766687595446979094043222244282782303070543015731352003863882482310944152156831185398787957205022145010879634214141063830401815223592985415894865825172459882368599577221535490320717888838698784952406695114083328753970386840715412843427679547280062319371173065980798047931800629671472637 1016376209757054448406557397682512072128905988868331973390385784826078274179880401302927912393692695918411757133029686809662767290129002645437891500894003022456896258311199795544616572437058054664905163539934950413324068876534209541972532645973909806776678757609718499074861977936166747297634143832430933885146314970387 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_44 : PLift (MO239499.linkOKN p670_44 p670_45 72442621557176576904875457720845696058171904288897189183713944416850663517575698993879698470389639661347274513063112144828280979869943272534699722319432237788255703185453377588960853006997015978893572424692119312338946750600594940875239329453232622742631894662790784489923994291008755150543140796531098907961683 339714766847083383178391748853943424859421334153572326763631749085451788356367294690022632787107288402133567967136327430516458711846950506063703644475372470834750579571942828501424059055320234631938950666704245992058592463965018857694969000434657441322809110238622687708456393826966072427264438475541168426548116 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_45 : PLift (MO239499.linkOKN p670_45 p670_46 80542404149508976601616841148995744664954910617412728291255177844310990146242613380325574948000982710947508349445132327232515381314485925932565993709139050906530807928889189977833538242587034594471754872875680138143367852888869753268986640056136594042162531949016414946063118763725989607456740116885078 67798486405529089467524073630188209308341353634042719189027626266302664342355206616876221092316477782088226971682007710000051570866445136709033520319548013020772161515290702975840172688343074649164856039796081689560953161312658089129729783822384538918468211404707971754156179527173086580279700767035792 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_46 : PLift (MO239499.linkOKN p670_46 p670_47 3860795627696822919330931921670981213642991847096958977479257681120009636026484265371121274465117961929889248647235019583592410331406039213422818226861572369622288685121411935436136561088136979983428841669198858583713429594066925256829474351698133858609843667163988310751081947773846259148657 4154231332208909479461846692299895910464108682667852626045573415120972412306655704466727765996364823040013947352729043268819496326747355408826147902260121717938695105709440459657989396402678646865756111469547807537939083526779124859161549273563991217731637298723686627026885113191728340065334 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_47 : PLift (MO239499.linkOKN p670_47 p670_48 24955338503970586367148815759120056631753714683481727153011405310512248724877000761924683954303729013720457835338162738265543733435010012965200082221373247009486646596973271805842028414590234582574201613233598848682939740851537923289252001436603347664007511311751556183891564107348599319 5522640014359291980827260171465572905064566120775803266188840231940924395608207539443627947306583705211361020559482685766687903676062010045099748900028390865096280273118832714515878003582653717795791300935570016498042066948255742664507236771700702225091059494471908764334569700259597952 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_48 : PLift (MO239499.linkOKN p670_48 p670_49 98746448525127963608212664863724702977010913267161985815255404628317654366362663090411798219051941803235172554864076646795634465044203332320272310940437645660574250709486129083776377096731438954831506905965953474175624057708204771955284443013508570296014838654242114661579145064 285237124426618014318975338386094726244397575610472113183575727037057588535163029057278760576059269339965280238250494508610444570199452194871239729576159603432350301515368833688977104561331445417235163037887740376085099529268304534552910914924529128025830084579476269062933276320 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_49 : PLift (MO239499.linkOKN p670_49 p670_50 4581370396216257417620720067146249759013861280399665185489011418498900170827092928997227442699778325637096308490092581158251517867779007893516277554292561809657220232598200062266486291667032651256883342063531736563656941598808351436193984890182521523508279610703186482433 810035912363098027311945291611180746966648124911065623933577505286602347590666088891308580904918987966905398606571566261494776658753429094862308415379217453545598733506118745716355165912942209113816716523121666102197136086566030892399695579875029680067265658236377722983 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_50 : PLift (MO239499.linkOKN p670_50 p670_51 13107258390410771822300302250930139434187124925876353653878931798057074054305157488980842796409531058438431955171628156075189252545620543235799394483143862658043658284840235477741009974332217208611900972236595522553175927447752478354697328549468639895526543210 6023288983458568735067338344629832512642901404138619585024925256186566427720665832249479867373400367175473803975167565232167044608906794196896870030072369065414117577155172068190013787997302453605932876309237327025784339867511056207045967978627261798932999074 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_51 : PLift (MO239499.linkOKN p670_51 p670_52 166919841810935232304526385402970397742740815447531284799909089766891037732876831672692082301911543569152577921778445059135167064171558397297722236469052264719827283119667728850186309703386183965569485697602399365812542334713581905010399451339126164559 125296591054383298477377916013498964280215418830026074067001729916449209863333605444219820754395813914036078424861153989656316764556638350649891671466833900557249152573455805374596773990751744160767451207385700692892435716305942047833460712687337143218 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_52 : PLift (MO239499.linkOKN p670_52 p670_53 14740878653697976128786809973701320947527668922703324763651894610105842692679312341762331191367071862676171470939516523161069472292882781311413350536025962994662606107377670359698602233117128459138187654340408001686016301965902875694806948 167762474713058736246307792609588715207909140393319948189959348438334520158723367136697980704055073894941644960297255554166419710968005986186851722237754147675008151375344314616219162099024764434710270632084028295917456439183838859466513149 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_53 : PLift (MO239499.linkOKN p670_53 p670_54 493207270182021430603171155532722000268159766581780375528349436482630452292468641545685053588737039198267583746625101599350932524303405616199044611269459177936724507953193702957030385747166864270070445594885285441718635463129 571120190756385095090915683868860911483321396002342422234408909351853678072622978519392365105047308131283169341878214747939796911601765413743265499679457715846353470286767705187447185783029983016513587811923422049019695068191 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_54 : PLift (MO239499.linkOKN p670_54 p670_55 36707650155064534710801910483337874230874563242859443151288839489334642292670019190382639036501057286744653783119635946597877383052922063070992603534263121991037945359952082597657420547519759370289748846942316608197132 38310995796404893831554603263061492397746843386173842308148365010268475920696614602236573621223213658560141779791300674447192218183263250043749766794932491402513089264706579989500746094821367268800786432509113700603276 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_55 : PLift (MO239499.linkOKN p670_55 p670_56 8675917439226531628998053803177853868195765060343027640468409970035185227569658887567811110468950793095204593762183803591039333786497281392170461255195558745616026166464803829509146027671366774793250308366909 9667255955880712618447234403978524039697979331674732360391162523459151436910521743975050786380594649061082479576096325664823530307314149680962971053482828800605370832389983020945547362912706681549522923586495 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_56 : PLift (MO239499.linkOKN p670_56 p670_57 3358518939629019229268886030540895532462125212348969226071495014934044315459400306089182447893435047178452202734587628339178523487981417727578927242734552393550310070813081397797519673328775252959 1029392166121584946203995326989862222922636691704792282411429353936897201319950864544050223123508027963677400657706259904544727608337264423750495790616987970983280701054120841192351951722637520032 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_57 : PLift (MO239499.linkOKN p670_57 p670_58 2326278213958780068602223426552261394455538964985660252544067123786538840776676121659837181756412564774677230613055378126212914401052641415890040963799833486781993028843260184565143863509 153487509149064195199445545423956535523781637847351957797996011160782395453931632404901544427408418365856154003742174095188432723033645351188558647626891963188098467801662317380141699278 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_58 : PLift (MO239499.linkOKN p670_58 p670_59 10667202812063194863995107341883559384959471086016512720469867929423094245216910575107828064346084174284667755310278496576558057491217625654991251796480345350354124337588296304394 20612028514067935095859742072810989693525900293737237825272626717179504190664873027831877695321919050112313382771467141140470552691256407614913148414715421496879994209757956337706 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_59 : PLift (MO239499.linkOKN p670_59 p670_60 2969552015791371283724579335188155868924905502903547504756186985913942911942638750094121943302757690568087052899760685528290762598707926538818363958248597946887956820712 2610947984968865883893780934098923563913053759690701692393877077675826125163659857024260527898688562275734670891305685421488039705064669492421750220385166857693736113588 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_60 : PLift (MO239499.linkOKN p670_60 p670_61 831294387621495656092444475685228930374273457758813967245780370804037132837737203019219410237305443479108729372037943671863312263181918221960518833630475352841594 324557017477694309909757703008380849156727636023016309045343954387567339775692224513787449487578818335271784658163771275146977367863044385710822364276985535256071 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_61 : PLift (MO239499.linkOKN p670_61 p670_62 1017667212191680882381047278246915213388470451010625509950735334320857085275554808530730477733662090841164021936018865205482732377755634208782659525 1742613259101459800544979000838694013454191102247396622591201458800446651585448989273565456146437629196492676252629696625168676579876735788887666586 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_62 : PLift (MO239499.linkOKN p670_62 p670_63 402842079466395880359591412360287176192271683226565331798827782252040573751931183965717063097869901873096028415762692013098338545661294 202749043082022321499034677798051240232244542463300022767735919248256899011667138000672092227592524592898238187406039834660734179539155 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l670_63 : PLift (MO239499.linkOKN p670_63 p670_64 711935534978660318147432842686476846914711426025334891314689281495682556076167334679205861828340833068289571495256113607190 969812345488535952236229772725175299196314216375035229958327058794687350534306636829924259058362623898940811517170590299061 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def tail670 : PLift (ecppChainOK p670_64 [(172033581272260722239794191698333900539623790446710695083768246579640761296983384444884776725781623585380413520083, 142591905157091823027785167421632638490680600076616088567561734451220512935045445867439379646643184071719363073802922135, 144369303525310201668936071099568278029952539004864169849742046065525087130266785021987641126245957504290492171287878821), (4752381079609240533759330368233050517055474335845177069902938781300609777078975267081136492306353930818087, 22158294256935583579577221656752388213407170860289874478417344466496415854988906024232240418505579420688737674934, 108586297979230770436045224152827072399286901961337196400853670614201036250838638986201107941017095311805054323640), (19610816217138303443728508038799917648304996914780870798873620230444666308431140765452167338681, 3148814476827578984591719884047455986366157859635445616152316835009288622275848140187898477181091752509931, 3408425399856756110635772168694550714727963720736985217932388333863217173004828745341724494614743961072060), (24589241259284417521616093519009194472849365048729193504098190490293671836611395979, 19072142362281765100531256189953251973810067103059839840661039266901716899694005022127682657784, 3697081884887999883232426726001512244361783042184884932251368254382902691612356770747151085029), (654746490478802685157801097360364753018630409105896121428998962286401, 13612191516501510059753554066713992546204962980658911546353117240255357019284331781, 5426906437191065595890051465868429695844939225616750538514730448213778362719160288), (112459784865949740238885117331586777379781264580643938483824477, 89082716936696042952943264577151471754900194535759763544079913584316, 603008913057880585470187595532819177782123439079811539427609220083639), (154184548146379684753808432916364137163405593448207993, 24155638424106340752673435574952002494958610068512345183401884, 73060626707646680551920995969589644144831464786717881431024390), (4469826040028316021016121254385438572709, 75996889534351972332228119212533685517965826039029556, 37060333749086085377848089331834115920632522200420002), (13675655742372934374942439, 650020225598853031488633685831461693049, 431306667485782971505241407778472230909), (13325501538445755871, 0, 504104546450140267700211), (12745210237, 0, 5675105814322427777), (1322129, 11654669393, 10466683548), (329977, 1127898, 424524)] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def start670 : PLift (ecppStartOK 670 3 63 4 = true) := ⟨by decide +kernel⟩
theorem prime670 : p670_0.Prime := by
  have h64 : p670_64.Prime := ecppChain_sound _ _ tail670.down
  have h63 : p670_63.Prime := MO239499.linkN h64 _ _ l670_63.down
  have h62 : p670_62.Prime := MO239499.linkN h63 _ _ l670_62.down
  have h61 : p670_61.Prime := MO239499.linkN h62 _ _ l670_61.down
  have h60 : p670_60.Prime := MO239499.linkN h61 _ _ l670_60.down
  have h59 : p670_59.Prime := MO239499.linkN h60 _ _ l670_59.down
  have h58 : p670_58.Prime := MO239499.linkN h59 _ _ l670_58.down
  have h57 : p670_57.Prime := MO239499.linkN h58 _ _ l670_57.down
  have h56 : p670_56.Prime := MO239499.linkN h57 _ _ l670_56.down
  have h55 : p670_55.Prime := MO239499.linkN h56 _ _ l670_55.down
  have h54 : p670_54.Prime := MO239499.linkN h55 _ _ l670_54.down
  have h53 : p670_53.Prime := MO239499.linkN h54 _ _ l670_53.down
  have h52 : p670_52.Prime := MO239499.linkN h53 _ _ l670_52.down
  have h51 : p670_51.Prime := MO239499.linkN h52 _ _ l670_51.down
  have h50 : p670_50.Prime := MO239499.linkN h51 _ _ l670_50.down
  have h49 : p670_49.Prime := MO239499.linkN h50 _ _ l670_49.down
  have h48 : p670_48.Prime := MO239499.linkN h49 _ _ l670_48.down
  have h47 : p670_47.Prime := MO239499.linkN h48 _ _ l670_47.down
  have h46 : p670_46.Prime := MO239499.linkN h47 _ _ l670_46.down
  have h45 : p670_45.Prime := MO239499.linkN h46 _ _ l670_45.down
  have h44 : p670_44.Prime := MO239499.linkN h45 _ _ l670_44.down
  have h43 : p670_43.Prime := MO239499.linkN h44 _ _ l670_43.down
  have h42 : p670_42.Prime := MO239499.linkN h43 _ _ l670_42.down
  have h41 : p670_41.Prime := MO239499.linkN h42 _ _ l670_41.down
  have h40 : p670_40.Prime := MO239499.linkN h41 _ _ l670_40.down
  have h39 : p670_39.Prime := MO239499.linkN h40 _ _ l670_39.down
  have h38 : p670_38.Prime := MO239499.linkN h39 _ _ l670_38.down
  have h37 : p670_37.Prime := MO239499.linkN h38 _ _ l670_37.down
  have h36 : p670_36.Prime := MO239499.linkN h37 _ _ l670_36.down
  have h35 : p670_35.Prime := MO239499.linkN h36 _ _ l670_35.down
  have h34 : p670_34.Prime := MO239499.linkN h35 _ _ l670_34.down
  have h33 : p670_33.Prime := MO239499.linkN h34 _ _ l670_33.down
  have h32 : p670_32.Prime := MO239499.linkN h33 _ _ l670_32.down
  have h31 : p670_31.Prime := MO239499.linkN h32 _ _ l670_31.down
  have h30 : p670_30.Prime := MO239499.linkN h31 _ _ l670_30.down
  have h29 : p670_29.Prime := MO239499.linkN h30 _ _ l670_29.down
  have h28 : p670_28.Prime := MO239499.linkN h29 _ _ l670_28.down
  have h27 : p670_27.Prime := MO239499.linkN h28 _ _ l670_27.down
  have h26 : p670_26.Prime := MO239499.linkN h27 _ _ l670_26.down
  have h25 : p670_25.Prime := MO239499.linkN h26 _ _ l670_25.down
  have h24 : p670_24.Prime := MO239499.linkN h25 _ _ l670_24.down
  have h23 : p670_23.Prime := MO239499.linkN h24 _ _ l670_23.down
  have h22 : p670_22.Prime := MO239499.linkN h23 _ _ l670_22.down
  have h21 : p670_21.Prime := MO239499.linkN h22 _ _ l670_21.down
  have h20 : p670_20.Prime := MO239499.linkN h21 _ _ l670_20.down
  have h19 : p670_19.Prime := MO239499.linkN h20 _ _ l670_19.down
  have h18 : p670_18.Prime := MO239499.linkN h19 _ _ l670_18.down
  have h17 : p670_17.Prime := MO239499.linkN h18 _ _ l670_17.down
  have h16 : p670_16.Prime := MO239499.linkN h17 _ _ l670_16.down
  have h15 : p670_15.Prime := MO239499.linkN h16 _ _ l670_15.down
  have h14 : p670_14.Prime := MO239499.linkN h15 _ _ l670_14.down
  have h13 : p670_13.Prime := MO239499.linkN h14 _ _ l670_13.down
  have h12 : p670_12.Prime := MO239499.linkN h13 _ _ l670_12.down
  have h11 : p670_11.Prime := MO239499.linkN h12 _ _ l670_11.down
  have h10 : p670_10.Prime := MO239499.linkN h11 _ _ l670_10.down
  have h9 : p670_9.Prime := MO239499.linkN h10 _ _ l670_9.down
  have h8 : p670_8.Prime := MO239499.linkN h9 _ _ l670_8.down
  have h7 : p670_7.Prime := MO239499.linkN h8 _ _ l670_7.down
  have h6 : p670_6.Prime := MO239499.linkN h7 _ _ l670_6.down
  have h5 : p670_5.Prime := MO239499.linkN h6 _ _ l670_5.down
  have h4 : p670_4.Prime := MO239499.linkN h5 _ _ l670_4.down
  have h3 : p670_3.Prime := MO239499.linkN h4 _ _ l670_3.down
  have h2 : p670_2.Prime := MO239499.linkN h3 _ _ l670_2.down
  have h1 : p670_1.Prime := MO239499.linkN h2 _ _ l670_1.down
  have h0 : p670_0.Prime := MO239499.linkN h1 _ _ l670_0.down
  exact h0

set_option maxHeartbeats 0 in
def comp670_7 : PLift (compOK (Nv 670 7) 97 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def comp670_9 : PLift (compOK (Nv 670 9) 31 = true) := ⟨by decide +kernel⟩

abbrev p786_0 : ℕ := qv 786 184 0
abbrev p786_1 : ℕ := 1307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189542483660130718954248366013071895424836601307189543530362199848167821772440188996359866714579556260166824307044439869698358166053745616722606528534757878994564711466345228287544764709789068875240664230995959438094095548942468265858476318983479413940176583789183158345747194468515374299691370379227084882915131599346981884343596475678492356037405050345978875411572792285726759150700595472914538956275357200143393333513612369393885184414282747
abbrev p786_2 : ℕ := 493096462640703550621258455048913888164949378899997801132232115766132845093754478875529479656327449655855423131098887447090142772636700717575956400893948670804426663510163309967338195910988259590953733409775564130755062479445964443962614052543570632266360254073106121230732562973802233073361115166489896142254030400471512127512901827346143678875651938190438417819838010183376465015560355291083659752218387364834978848932421815549118034150998951988226223496727935337232342162928229228734884859060489233293171506790377002532946029496052941460763736142594056406197139198937940312242504921345230059416768512971075333996486392272247019520489752659684840033982378408994929452934531026279087457364210662303158069812206021567802736719385949782183933029642100585962301087427189213701
abbrev p786_3 : ℕ := 1747595312856258385082409458028397645280206163661540777221607135178494515946319677855720143863715976022846942292787161023675680561703127797194784266812703385523904684973372628310760597620227823748738720247832652219429891153609662557911740571529726831928392253373588322225632415123170095029428876427844612754240386420173547307867937696581483630833422143027872476514393972308873823229394492197337122441167163972111877812875897572938085662644244579619426513977284395342800124561175578202148226702548561051086777946877641065380996111870270066803487316664023918309388431181158567559213571979719817699251525956977963878039144315357050815194583013686482194985064637051586834856149523301266746743216761938407932709465410478352877813337156247222164258237
abbrev p786_4 : ℕ := 406903622503502063996548774204997376000167214568087684571453649436197270075045392101149709283792283018770783210730391405657335417149075022228831109819499105215673860836392832160364742162957892661241748630359723283240906905205046716952727146716839822813531480136523172502972135577588876532133592253779599664585432974270319520754896651320771729117651050342670412656793469852566616365390732915707809091568697037485838331813757608121442134929968943440905984229880886265279707642498458473803576262603786463895725676574027890991002601726001132201006668186471655790982482712175097690675779573334461997939990601683896657377415988049352762346036075160460699940754840929383919147907360866268108261456908061340994167192320693526030016669042025402707
abbrev p786_5 : ℕ := 66184714135247570591501101855074394274588030996761171856124536342907818815069191948788176526316246424653673261341963468714595871364520986048931540308962118610226717767793238802922046545699071675543550525432616018744454603969591203147808579492003874888342791173800125651101518473908405421622249878623877629242913626263877605848226521034608283851277008839081069072347669047917477057233066702157973364822434113543231257973030227461223239392284296547233386724564794232525550332851878169462420243976860171360891076862445096362770519489443807610330532496650450074729376997198816964549682187638654434934936422400086491669621026825834137979198102222323592534957581166691550364211742917076459789161450789498177148553000898995894894810950924473
abbrev p786_6 : ℕ := 371824236714873992087084841882440417272966466273939167731036721027572015814995460386450429923124979913784681243494176790531437479575960595780514271398663587697902908807827184286078913178084672334514328794565258532272216876233658444650609997146089184765970736931461380062368081314092165290012639767549874321589402394740885426113632140643866763209421397972365556586222791619615583285625748905516860409925019397220592135189472397454999122236233289868655779567009720357142234088936176107321503030127368397652786591496180902320061564220603119999746144164767773489202468932175776689992063837456948422003861736972755344153609297868454370466231983891103167401789698508834139679223314883757218726560605692136249707272103678992570920191967829
abbrev p786_7 : ℕ := 706352171802393037520430763233074509192879111788657673656554394984138366257910947582868696279297052821194471954109388777172953143123181441295647719591237861176284258421985709291895037578781433808574893027135135090264986561763460852030286842138937180030967243636950921618306235489150800256836768385912938004337392876395628381687331112038930156185906395555584365313562018385443725065839525945240548763238233734691714205534681225086060092670149792215545332346482447410200519199420321104531063893959014910668427380761184429053851115431570948780692476194946675955511755058437896523497935870347483166187538702033725462164015385781112139897107727861170647104274977553903720621551736297841502589840514461144364209551666704360842661
abbrev p786_8 : ℕ := 110439097729700877739142741252206944163104342209229018943780783431330168978781552285643587262692656949842909063870251091680120418250947763782872675194835993235480617858943389282358451633954370416996339640866675813614985944028963308018718659852116047075015948966621017502910741873281356572867966442461682174773696041459204883307309412925950095808262137145503229039306013259083008808792398210084234135635060002635779679297274106810247491245977873013968069640681574998665328144758887025566584030250464740816129070870891978051946372688846404532074179481253223077875822583485770667665649796121126796572171545327115054684440615030819204125679321539233685525507741307031323512789341827737712453605697396848179885610828913
abbrev p786_9 : ℕ := 2379066695131567531890820721543329629102424142549351728330354443103807715969303713267495492566399619179121373181433487018628739780335946463994899468437001398011766272716292973497727329649314180984403586316160373012849972744342939924495397553128456431740373473594855479786613067356605775869703340469058799274405828387777247511100313265850035084030407312382928507994017532775609769032257764337395936316546819587310950544164916158021602964523324217976886132833169362697858265546447719813186502467192634733053933590779300761753958343737340527121239449432982341448924335814559870079346691823810551429445374621130947983928681188325819740518305331104771085980101458733962926778062596895916707055740237
abbrev p786_10 : ℕ := 13047304520725161095915328260668171021129131451353925247097472616037508341865506875531038884278005658099882740878920147265051998112816777720455640279023737322926148078599393046415596965667664454849889821734615970146509020586231808073045337981241498823880023540839229773376445672967165060840432903400371158668663762629300962632099367864849306618165908940840034530266900237810855327028522837334933114621255783002518630951360705205830933860098103995125153030397776614563639619695328504968999874921504519305360831289929215285407930096567345133949038858576280197297947915018058765827380155347223536305922443897458154249419353220562291629025565588141041427611062716082108178199821451893175941
abbrev p786_11 : ℕ := 58864995504335051030006128190125279495633333729249164603518487219801844764631085642301588829071527985651960609670475731147593103249962998619159867816965408560302507485607368745563558723695488640290538879174455686536741613209510152673318594198485455861956896312658715775324471211250304202434123786006589759965203567201795334738784604878918097123277129788234021022078748875011653950958726278731886770362269920519514651708378286194350193693364249088909922844826152710573037573271668479232651510287550927640563526594895958256484763653496310466176101288948732112286425112474753841153481390404713022114818762660242188830344272467687801024902336255795047938498796153151497973410610287
abbrev p786_12 : ℕ := 287327968274885094698361612455908183669000096637919686013392726490476766068245347842084247754462214844673390857556126159287624090828089804321413303914956540697236146280006848356670397872830269834592057777826926019394054156205895575345263003068029636931379707581175335023994711950799218204451897348072181769730450748044842411512971207123575240807624661793363333174134509979166362429074046468857034366583790647505653324800782225442823335583004114978499675777172411701374185038726669253625315934595504622219800488989131432946421039101253572799041984153540838773159927163646067090715821509224509943624092390172185265027984465907143597895658898227356515862167917703257713447
abbrev p786_13 : ℕ := 39300775307739720243244646759117519309123252173152740529803409450208831359355128962123409623097006544203719170777749440471566692768169854236275927221304409888830002226782498749373601131559331122225695223338384081438114369608247240506806593225007473250086131525259928193680031726275368377028025899066089696311099815079310957668304090702552042877092539276638170616157445658528696726636977839730837880231535759486758633908076755875795435517648144200286246430406956565999464931809459407515621582519106766774728738276669222660759103138276788932546060094092530518523272739336941328477389526175759890553613827541598763600722822865490141853641087627389518192606939868228153
abbrev p786_14 : ℕ := 6733799578522743559050024505790148026226175485462215942935032058362739625847487825158079064986300170043293937952556038754706065557049448562715982307511030102772847301276905118716388052895013238509165813531401563781342626909453730582330626596822695047457835092598316508938261003538922393338135663934134628251248981485096700226410856276195163080464076917999227011335280077957117900289855088525279407193081298076488959655265337092096832157939120002151541545839813898605542714738835983212773240850558624019151923149221306119044430994232790994523876995103515723359017616978234786021700620123086231627714208997454646723967460400935747165152250709711238328097
abbrev p786_15 : ℕ := 33995696536327828224487446893598219015873421003151364325846545594981470056480213982158942764902211098876674532015448655351457837604627715156231294275543119896065425242969462124599339921117000568004350879610060500314737764463765438778312718206073844886649880817649191272823135348392665481972433404689741557625021362721234565305346567587320676731092639003800337701972139932911397954747943709295854996575506350208793372151749889584744728856549230572979537165540569160926805823673885460908985278308817377748729312796270033650403899611981680176338974572937623543143697410062004395972781855681778688293752781047424234454159867824091620258336678444127
abbrev p786_16 : ℕ := 354293599926697750321833688687053050107725473078354065878824315267819728894763385109751784655304843113855359552154765031152990592139051997730141551324882265939057165044414865214575371879791782322950393369496174687232467450974091121660684504716328095542787569347103205692936297278115460308560148801609894525061450780181807233222268741002457064591964786388613521505782042952244206997912881807479826205567348298873538560547540166151796908999675302937624523041876189449678475661542938889929336529772349412120112857433072854742055677199886340576513184770364077150469344673689186158661777890348809507980310086436616944722486869
abbrev p786_17 : ℕ := 727430680814908154752524153568254944994725487961365615902985053374962574211656234292692521025274122403851357768509959633255336718190064683451396710941995965960422465149872342175091007192639981697599182114233139158572333468955926982575179922994086298672431303780735722998808659330560226083736529432435800999816225084326316752475440493271358765341371674325243101068427048232758513798633906524178071187078781536124198759161095552606272385866824463737939430765825203978165840318457146444853086023792087562033259803075732931422570635683342724703957394052210105249157742025994605170053756035245587128373621227705533
abbrev p786_18 : ℕ := 10371761643693471171785191922845834999090116809863617075948524317535708789381173824137793943737248372592969407719764022611259094238991360726978772810869796230378411816734198112272992560213460304583558498000587343870137983897450409003923555622130089720356931263914703502072570514818538243819613542772238806469990990561498442584528330888879951999723597762622272223803183714077599877409603927746391715662649933921543943142568204319863390515145116075027106421556419664496574728036305768831434057979168594964063518181745100697176603564027287066647135792492332432585954536051727852406514615571220535681
abbrev p786_19 : ℕ := 4265293907255883696014413143775552460821115421317919365483275780509029532608606215389047970335230678495453898120695960713017544462965015202338305296648630826618485044288272603564058422633003698119295469275601951532011817379971249730194449406714944877399563123817560116065612072563700512825626214303349541370613834460666999817919740836191159039050011570634092630822060650132896281076126888367320005939308645777305732665277848830197245169150608401247646274641520841779167457067169885750755192335417169216048036730630128315004250274711165521791863488422057314450024288363588588008087190466181
abbrev p786_20 : ℕ := 7663452802952128183777980264645892853484727011796986153702775147525278726730233095550379409703671517448567487855559637341562597853599535736967288019333623488289982040706520948736665653267484940276432094225410279156865939925493103781324472141657105008838978187736374037086780731766552120151832292868785157938393249116287677990737951979576869546428167594292780860764808681511119746053663931768284668107585173241884025626389521732001305452222972503478500568167988130395936217137350867232168411245693631385002758231704079943480786250120823329813609941111441537927777481349199234022880237
abbrev p786_21 : ℕ := 199989232664554056071443537216765128820887877592343575180816070896163670273494967579946782721514694593894289632371665539469484885619195131923044682369646614312667392115381383100404285630263938097775884587571443495259348890065138768781729181769218050432852805262899686027543770060642038941650286736664365481187920070784102889715330859491985838924693290951527016975806065431257766934649156435518425385912040322151700134230004116719011366122777664310334719696833611327206441283751740940187148044809674023824862631632840067509198299004004767524368317034957359164249268596115026369
abbrev p786_22 : ℕ := 5011943845101553201404417830666961970848662394139767353162154647855848135957167715905483693690224160603918487553426659321286831845408871152295194399616316512574171340103527159395613159505187192932560717759343339844624821272040800835778695300721746996681735778064860710246554032845446321689500318787259604432957826534659466741074234835376501715236108793550470111404316682227061835482659629190162771228586712710382308356524084649683789960206033883381565356304278578907864606722754203764287502393012357593971907319699909207878819523388521665028336550588703
abbrev p786_23 : ℕ := 146387352023249597916708747582499469685975528391089681546465774778077650713620567381929660255456506875446377263926842052127356899879797789026626072236317529190224151867641895004791469421135433357201691983346334357558525477074651429782007902047472822649406973521346628899744308078231536754052678778664745596169368233641360452760652087920339502268436483084316789741127962693619806554137281693530849198852784098522070379530765309881329086777991752773447956387979925123137478456908971257784123905030239914728505365118841236378723100933820974625556047
abbrev p786_24 : ℕ := 16460593569729600035150693387088964006584951515704317687756362451761283372791012701716165346587718208995827219304365973071367308111754159879888941775906741372017122686233652698910575325601779231466735375632515574149915211491891637331998058337009947221267942507441827328410359070871739169088817355154386718705716564066251819428345507891647715383754479080641567282794447760002707128912844646533273283886270689057388731323686202599015404351526153163317029067874845684448325292443029657461558636604350940857866933381775378986061179255059
abbrev p786_25 : ℕ := 18548615334247004915579583247508004237934143059191395250822603907014586657025159413504968908190826020700257863112436414302748045056588359080821041433125971579852816552755421794811574511322465159366334149538589997245399183277452315341902324218505400930746481484632250663758916116138755800576456252113796630684497156735838364755433168873870380146087723452631195539412069333537835721852475440750907632505472449994471692539475035814934039399397795976360481510899386348342386622538074831774050520521507037738706462772789474556783
abbrev p786_26 : ℕ := 163827321373927237492609537574677206939445644036917115113408416418439336190061387114972686296676452133112660213159212660475415701670990788477992636127254723128816533223026694478487198705419134734284110656402674371089698308523796918743211605195554018387067800565057159247877387505921766983010107571553219728144543754598999649164948601432017155454294233125796304681712930915547250656819237516543552342733579534639718945325861383465905362644024801175308607932494583603117334932501152619703172907129
abbrev p786_27 : ℕ := 85803574313095409145093256539119921866488249554145093251476473966722241273735742899077079604887620825695708669989220053798111623801609313832609519586671550974317631412058020369080816076053082260534255989958413664357797000266573443084515283584850309966329783312829038819120998820428387957732035457415619035365961961847078722114725295682839815344715654936265631534983317208406901223552475821243032365090572725034871100514324063611576082791311520726571418816662486721404533434214049229
abbrev p786_28 : ℕ := 96408510464152145106846355661932496479200280397915835114018510074968810419927801010198965848188338006399672662909236015503496206518662150373718561333338821319458012822537101538293051770846159843296916842649902993660446067715251059645522790534852831822241676649068542004535419351782432272795786423013388676255072843466902681308134403626027382180146286303488248526580521243640897074924544754772489044009866462112263164270188410830431406115866653813553109899251425203166395238778151
abbrev p786_29 : ℕ := 974411932041415695018425783254514138173507013038409545891640162104068644736885975034262523043726018849018816536939005100479899040011655428080537429819994816459364639265958031257780791110458144957813525750538494405701024188512609112960474134729626868121650156484500421295506241968721942204926493225109391402444334785004733322531833898694714477605724353415103814067750341858658952868789267726185636678668778525449358046562318096250608324858950976170734950175396352880981631
abbrev p786_30 : ℕ := 816435526710830982527400067535344941913017795416625073546597150756569819959164441989571103159768657723240692898686763281986671449390577369104892851200013953351897422629110909605681954283401335564929005403514957405181539458590786237701231310902091025838569406491493438718428326598136240192926882509287435549487019351769860454069083134496571380546473928066456093967216780356560227623144403573725755974854166056704201172388873881671315511831516476723094097691294113
abbrev p786_31 : ℕ := 167818886554689018768299164135380811825129352107639717644594047818607644832900534429652558316738950154623594115224885463452402979948648785628079221538426458762810417027225375973936574103778707325606478424066482782083696019015656023021810484771124795057911361701966626860661302492408298082005795561909995038314886534889103604203918069782012042967476958956902114494010644638076707013649701928226924255881360369283229670701131806111614933295998661084439149373
abbrev p786_32 : ℕ := 18610539827306198948711460987569581981472215484870293440611063177513772504425109871298154017460105805826483246158446749677086137024102459744607318169087164682059009734304599842896877396824732434354658828799805485419672677558520525827042783835858420535931438015050653045500056059265043575481641239678875758181545740388861395522074302413383882277892524962255079815023914459525580182291823245301320053546810713747765987904064100450288402200457071463837
abbrev p786_33 : ℕ := 1190683648974618122470084241546725547971781272088201988737038936638552576693486753400842385861882790477390131903926105692401643833547299088838644845993362547285202079889744378484158356786753505824543796548683387339209646931884517557929330237693633812686090022473361342134589251656281619908293649676130498933944556947454517527095743364614971480127506074878298854955069823396491761861146045352632380924209148661669115961239894139509321913
abbrev p786_34 : ℕ := 301282947403787587221215366570544560434678937295407734313561675107566467089639916595365190645242339303175389332858600254181959581975310730333082800228613043623507071860388295253423712309741888567664730741324786274758197324839947976563383016709059030711015136129410914417409712004192124135208739920609515418398861460581008013513012361324354089698291565307314119272318529975268592942168063933693269256313673760755552711989206871
abbrev p786_35 : ℕ := 177595078813404139927387245541035191183216189768935155744056255442254145154993289906844364526863197071062912967507987370278084706963506790807377008729125970328511766773391824890314957210745840495894233133303930700177340321893596753759682818036602509574639729138156368276562980779876245405408821583745329163407751955508817631280078911079810582555934123157313457170128338485604457354061009507480991366230151459730447899549
abbrev p786_36 : ℕ := 332960589916385875167063896525368303011414338151392049851802215887520193103780571728593643633806482405014561879325184596999732433392723131790275779030945051767507497307401052487473864466754944470340416392655524650691145594286751007224444410791068651711350998533214261255357756483237043360185545276428101376077159455041667434952571909136288139877314475648868889466563238655582403476451610641684219893711010129
abbrev p786_37 : ℕ := 40625220904906933890153403164304990570970081731986016600676741369717154377702183895242008965099504889954905259805819747827661967055431178184394658202943132029198543121861191437631831203072699692590173569079348020898798681783365561666023935319715694048895106881353861747286417114031526681542871477342824279281688825038109844829121787742308544485847635139920899801462650452559244963338652665740091713
abbrev p786_38 : ℕ := 35754804348070256741246366392079501850508034475325900008904871763594206215077214094172518446233253719881890786153568409997061433489227512629993173402842988767013382972668425440204403000759005619314571169239340819904607608546661683409301981647907664366633082208862967369888195269058470760995171328283306979215199232334406795056486231574357564163789402418043973115883087028937619563319497
abbrev p786_39 : ℕ := 259589390922273456040877957774870054673491567021881715810716673662616935405973849205527374442653000812292289496962075347019380797244202769283216975974639809251128121715952441193329289370672922170829355629271348844410360464846443915641523440558771341346651439242567559809814317088242120505744027368299137562797204109027935030899662721448694728343086656695901070092282080667365618473
abbrev p786_40 : ℕ := 7175660660369466427768894970125394119048455435954589585350015684617846188457905171690844492922604899255171074961548119374021880225539534275703880667276359481875343279030926708199184947930049582714684684420383680877004964811295272916529530478633734002729114683144448405518461543996197935391727187407746533651357106717869352710367402586299654279869951922947204865539996684793
abbrev p786_41 : ℕ := 315184049016488622497944463144514289394739183449111536696806132597024865730029072521843515619263597523227192558210149563310291813596167252563830343164795135476707156541782845762477512444821325200489869841473623723745930919699967073474088101313437380920550175251165438525612636478918004002886845686500437606676142834698836717428244849773882132322468213004024293343613
abbrev p786_42 : ℕ := 16381707329339325493656157128093258284549853609621181740998239739970107366425627469950286674597900079169812503025475549028601445613106406058411140497130724297126151587410750819255587994053711876115018818812175902861264137053293934898116648678330642776926812094667642476001525147828814526509138603172234853391195669775146644030582955000089012010700522869247856579
abbrev p786_43 : ℕ := 91148545566818470901299949719018239579861439608247859073388782405111961211637958636806450891586785041908029051263916633819626560965975245375270442013361002030742703075286536145779466073598501253119556111355502900760890614840596582570220001084948915429559211738660339558251373694116431724885588508028109775986709284369261515344022294475130157814573251
abbrev p786_44 : ℕ := 423696101347550094423929935794896733697062573714411346950109607620021273266785757117279247055581079463061302120084568144097259252840713047359131178189381305425462164828505113078620459095530388770210680179649345378673021844526611806201208458954744638808990758757279188353832503554635020625261167235806595484598440691606179001088368297556003
abbrev p786_45 : ℕ := 31059996546286475851786526800397004340308476774944844976702025115895668667509339172801244486151560119207186573163837185206201667720371390849924899593981580341027162820851099456127497577039936611139058057485191997829974323224707758320227216507184100801109221897442189023563282658328866231677470988546583814828769264905930879603757
abbrev p786_46 : ℕ := 15529998273143237925893263400198502170154238387472422488351012557947834333754669586400622243075780059603593286581918592603100833860185695424962449796990790170513581391958673873873926526627412982988067995167509263128737428566948215612720211776252228388481294197971990433894405682650277701375075715016143679789418072996454037960997
abbrev p786_47 : ℕ := 11615497875624981120112690093415216634499642002391564469850309175575810308306530932915387456102582312748148008309809977113053180126944016244964486758576081417812431583343642368854169603707283643108450968176113185425080873941920947041262408487868191340072659196235067657771217928781289431403736584311889584699370728359
abbrev p786_48 : ℕ := 14196719316590867363269954202961817688775532780700309350121418700837316447473090728593719912528811398286954891907194548270383724489019353205201791791642856048092870909477819995320452168958513817583235240706596072295721115654068814152681572564128731229643981614462375252511555552965713683932789365532407537601
abbrev p786_49 : ℕ := 81933243162695632311514769711056781826687777075185067187570104128143200167164993318252167594703447828050317419391734096600171866867396841320543051003518703434664917208773054388201675401332305904237742736735771242342658318585616650154847571538738888618212930901022141167347317306626142841845051
abbrev p786_50 : ℕ := 30402696820200784150661036766181363015772351613995226547461323893900615944540851585830547986268806954633391084084236583324929680576422518052745546091102135203194543896004856974060373922156663793487769082027129942387676351962912070997796862511909492879664243608019052949797077891
abbrev p786_51 : ℕ := 31694798677902849621167158308962851586394913033637527636623556418409933712185518623557100293952362934379229117518096837082262266390358252961798912597659662665205975609428501649824101717201769389688906192735017361087139903116909978312781261138255162563527823001841899435823
abbrev p786_52 : ℕ := 9596829262431471550106383334144981097660272257838161644475031259241148766534907972214169146506163306402302721889833255518573387982083717324881849067238340984005836844259051487710913395286404668768760187623190943113939342392781477357579967871825191596609
abbrev p786_53 : ℕ := 23509032260180844495140935111864531948498501813799909379957157808533707862187103543664828345900190682387334560413313617229185367707437502127228305246024862701211910917772556877014457583167714775291323830377087829943732071702338901624419
abbrev p786_54 : ℕ := 269176091005883468577360512862412630941050205683729798137755565322070919108592046253762189517617855918881282393639736012512937065806506175745424511626490015412443469707898160924757519547864531107278072808916974704931704901537329021
abbrev p786_55 : ℕ := 220261879358177636809352723634203332840388032101383748511275075538166559773811362869748868532189429074503309425725522329480105391657813821109121163876836081775569734710941266375961070343544489355703611873694540581077
abbrev p786_56 : ℕ := 3303622421815457314708181088869951846222919322262507787239124010840548083825376020102989344948405490175267501224601534684150662498561982259441676425282223042599603392402916667764915273296749768828699910033
abbrev p786_57 : ℕ := 2209562144894991876863147386660017500757730553940150264214060421336582120181664972365939254808490858546101157755721419137133313680220931943654430131785713693572184341953337550008639442428530767574587
abbrev p786_58 : ℕ := 3818180811817955705273325994971474612287527201617691986649375614678858673708369646127820794733825004828576431397004368377847991549932545951195907451691344674044197469789279640241047326664758153
abbrev p786_59 : ℕ := 119916951921325507168414817722191290022233434510988668028195908345917536964294727026691966586457430574799391536822814796145733900530125606313325615594879528925412203514693407669188819639
abbrev p786_60 : ℕ := 6250054802542360520383078172928583460954596082563292828585857927766991835646729904578934459802054437806901614738929372347396366539084922329191028435587387289397051503811791
abbrev p786_61 : ℕ := 93390335343708692253647094807969987761559322254546841620134151093284798213596466209117195885121397544378624471264078567249569269426523532645761227412980647441915590317
abbrev p786_62 : ℕ := 102755515780683563826676008726127258695873048105033296754202965359625993818095030691367443756910493241725086504947019347438092043079523938353435383979980853
abbrev p786_63 : ℕ := 10158504532041585596328576092397206374152445459561080172373733536314040551182812503992627562172454844080295223983957353880710777502904460473634539
abbrev p786_64 : ℕ := 313143834025463118248828825086437381287296241960661956404347683424201484063636594479839562262925933365826600803568695781261521690382447
abbrev p786_65 : ℕ := 60930209119014311151051155643491080679675917294428060676302554729199160997018478278562886377941049719014516993888941235939
abbrev p786_66 : ℕ := 29414506626334370851811429011733456474923129240143813742703153847044165975479540312053449879975320263825494550531509
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_0 : PLift (MO239499.linkOKN p786_0 p786_1 72119607926718678432010392181076125404681560291278453652728315087722714996473209728253152439550044931366396838707046160377155908632893326429228425366948192227302695909881521100642455072586461377412068039778059853243789691184263812876316128843754954627274104835601506520498986758841519846716774898332767524333709143272258393650144320907527562237062121603097503184618546853278085012887967744238718424294466016843906393858563420613463935840852150568905803390829617065130542064542897961115667503167399250140554098643363014009907190491885204541432793054321422515855844250672156835241637165170659379813811134958021165950147843623898565018748018673066806528756606856057785411128711143817842032460957085495131826884361530978566398105347441581679128477556560641055206441558767063998316916890234 892660960827611947147833518410219203697872566163603867577927401935370860851828325233352289977462747990423653361010543174639672672321130810018680581587095812870961457716873666046787396646560876191161815209286232785174556350161447235524650551387317904580197438404035957608225812734416461229617581982199558926119584588787604787532932003739902232961841236247373714552195652362337914499821120542063122081717835582969059607728076602959864317181390071079868453193389418139483037277504653888973137480425630905344341300579282976668167124476814226582678419879772839853067145858571294279667850885916089668513815279720404914371048348865252937129208771912546158096926570832256703220623680183799466356034083701188408784355073948982034571262521901627934652669755671704189757813601691016203981499403 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_1 : PLift (MO239499.linkOKN p786_1 p786_2 1152588439954404726850515608076470518149942615561005357170509258663801453716918806173657090200165518533859719578556039804141078148362471160056104602589042979162094818759887469997634067135843098470213609394382663046330010827399860393398360142189396528703706638363008122976794382656793192866488801300164360092766717544450179403457404256911223220093323757628711117608079950805053479694705840131891161522770859976650510493447104436648892925711102255242800010221116390176637367361211428811012081137626181469898865194617571603615022374334546763016756608111266455464444539647016947777321260264115004320369685835737052390003282794409100061504487692147695562948110797987423381375658174404013921111793919989119984012802799480052205171181037323527400070668033917528385359732258608940685845027083 1143684521686193398039637718664061080031024103584287169436608306500136038369158802757605180910190673609823044632096652960330462348348746542775049711158419783990126824185771898488541814565302369884194207688811573428823984315284978350555518205734305840289924761238061608341780542284300120885788028316771039731590703509566960748604869689028381230417861534472862485165444374647194502643797770352860836171364351268904818524078777964165808083614808565149376731541652597408816299945057908474208525779288936269895810427967833320205512568758131785830311233987989325999779312079152747062737281186920956436150278461758366978187155819826127513549120662497083156182611373107546825353669602716513025366317385884235595771898000357811297238291116130809853677483716215022003675624100969748418844150139 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_2 : PLift (MO239499.linkOKN p786_2 p786_3 395210061290959032089857423997543729906187183803691130888352593923563432614473140069929453274204654325073329992532133008285695878955513433049578264172697268088209641544020729811749097545008349578668583260951648183961424674589772098289681941956591707422752901469538448282308764055079890354908825102311935871296711600798357981412816818333784741257690706695236395620786660544659862838794930748615510976547244388726515871850284023280995661970627247428585796166644059012881338931261086131939444180688639658598468394521311670889112604565287748330058113241423705278680643590359717935409101711003699534957406735048731449890262682613923982711337125739659756640805342408228752127066872334656280443652521020786176549960902339269915558186036630050918179403150115927846919460480743841320 171897420325922483470229290023492612506200782070118765522022862545014697431897868843798547696552588349664228725407454679200529657914888737023802438992459951486325040173848272869624962245926092363865527115685144901702589805471502938926410244138225366735958974663470912020343159089242733632732717441358109608132419219783802076307177441778517028644907852688622580267869552914998735178483516254671137951960320772589674598367467681330962924151352276185371433269708681745722196411524438849374177862091154136366441458487053898999574784415077570453226669981019284781693453735685111968978506476844072456098521549542237835468239185164423144460201782153734909133962506358416243242299162897934403373351723332934759654026426841288352232258321298051082275897216851813258736240261066000259 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_3 : PLift (MO239499.linkOKN p786_3 p786_4 1459570015307821461914800561805096658951576903852137593626472157161556713760077497954078700545500784361208129996120142389355779605858118454931503245102620934515529346096930727255721964308521227163531463164125276260142965101867635354570131308348442764239552456561755522563291585707437894848311904958140582640630059621443443828094315349704212656492817469500261916632053361913244699498850853618071526381830675970624905351197161789704720473458908039232669246020925851973158603069083112264676105200152435996385416000126519197340901659320806755366527632331855312689874678205216886931615757707359718197061565633920778955179717176165686986493658384291921934506455671336435105350837116359956640128255046338399749197471134287843931034166900337467578507189 590959716575676856266399809974962636237756911722925251022385519041265957609207139159649481570571843514031765584717044690767412887652037244948266378277898036521064021524391058557131276058668879140950396657050517339725596750488802039373117072340527181263451240485122915456154439705618047578587866040918795058836966011595543218618432906867305155895515474951468506502479132729932423827061513123148360593316844828951628942842563649446531656271135766872811633758477469509042636717364190785414036343855241384423228153163236103423693845754702510413896162442223082559539429535904846940746526966017242353581073423602765392737017707953884430545390183747750025043057993946577678563849271809971760444491216849411182533177009396793703804439521346341567772675 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_4 : PLift (MO239499.linkOKN p786_4 p786_5 54688668774240026752026955773433453970553425980621330753916851799309171084176775896905005963270428210148504275910940037636089284902548812535804416744457018026528647563538405748941588243250213339923856410945545708314868080449108364202157299913593092253185701488800200349793372155981396961713390793142510000733591700898107949675769796094954847511441478849853418082631546158155841145052977045874316153647291662643221592379620769897212821510926928449794200901580591742499225056550547952109658992619912414966117758293676034145082767939033971583001912050576982090563938710091783892914701727573668265735321131412805004546130894573508983785342237102721484127854206487540119982080950466233606632915103176006472737707142886632764672492638228004522 119708805206175239161638413942858811690219894167979786743691398644296817661490609024275630225261881944848828785043522188470849733446330005086378489898866680425184190135281086240769409343685622164679534858528008841305961561117464108529030097417515304180764409608000835719396578008014894932825571011206633586718101898622007527087563386888932821278730983827817350393988812882520529493693924517286984987840319800594710815737974075551804591055657474620732987140668923762039791999840789438386941707216247160170024399448854305232088992152082246331700548770390154906329133489519395572324548192483088095916621946859358496137475010850748880848746168540444564578397615980193774506347638746532902295390983481041489763793888289574661288564273725755464 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_5 : PLift (MO239499.linkOKN p786_5 p786_6 33782390817234321752291362840041525817092819523595827436187810290261412430785387070512233046911337913144708276601684375096513690866503137527100802008874463965977029935600975099559999520299006102660024944188288192548568016384934122301406696964335644759527815841421675317406031419820341003792064681605015525907568401378613731711089452853592530356723757847608576540810416482023690876683190973140183964530665336720767111455405195538605513703649958874950439367003066685122601935923733469055369405748321735637052396015457723894263818056986437578163758864330233026296755946525447619973323483203058843932524176505442179256410234002743770868160368060795926424995358132034328485755168340204293581650880717933274133802454262312204280022846057673 31537037655450061932218841493450069192210224490725293367167378222046539560408003658705507162148467921730478233590907090731771385256770191045281035611182387952380020592517436111663666610289476565754155959002654592028640135683573895599033586126834698527467892548817342204345172122251325662930002559089045499095914493058150265875475291609631455180355548332058580886536441842800998669388946040601480127320206333311248955430506238080991436582799845383286040603968009221229450809920910746540153037718753445226227287636105261611026435378594416300277144260182512345049119262098717937789875842022916628115838700420297215628497065717536952547861144902964396639964688618892069724598771537466359571714567249657898572666446392764747397911978569934 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_6 : PLift (MO239499.linkOKN p786_6 p786_7 215980035894123417882450922868023040662333626338872005802209181395461463754831905566369200642763560566514436790673693698710548579570451351234875397387031719111669183667604846974412401717649510937835464071020242840848505359857820429362187622843325751189799174975144242847610673919248195209329460287665644264010790816852397257387784039699788859008551350169893133073656124434136659536499644614813812593781174844115077193022979432772412012580787239967440660509946677451266131166776503933682681995147775333420003427633396432112175804345494599002938431612492411925129507094964929420872807487195562027491635142764314106141852588002428269083795711788671162963500109123086810101955063142199708449358484523018235885471641189926154663163346272 159889113072970306999141908265143464699889192416662398767357164847681859614442286286663347276883026069070747226878048636685026567905229620482179144016885279476750982518665426968587672126102271094613326921373229339775800269484896205685394201545515819333380830630946421030020683521389570568224847417330100256807002014860749870704212994399441602070636865574288255210563580650054428054761010518265001531728875853430618476911741647093183070851157300049699373492937129180269096674601342474107423406886258130485907623026768207113367098890433982603394390572490211059176871048257324446945467225278224690199677192782298225678786734501548500920872654042209130369330070054869516208047662960032630671025903725730645720577792355793410585267843899 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_7 : PLift (MO239499.linkOKN p786_7 p786_8 43835029675180598658074285865911163681860281510205727145397695210016213973536305936013009179285953439021984725972717395132995356571571398206265385229478323442944165715101978970774269073219372033343308308470780747323900646612483074742892240727512159764168137711560893945344759441352060098980248255581020962714458448001446268231092834998659000211502554487046188625400986770550757292726122665428004713965996895879695108607435574809132922245731099889478846831082821044024205062880635422566974099298099918564975019129642585144148177068304922887961364112207809043895205933950018605262008161971740722473712406767398100207086984436657407148454849629435878823082544817505018206515010697620994263722415570740408811522811434248193952 363417120860766961065523590702558182562005642475946481810973336864552566013024418683156355896432617967288429048953580162633976160845350380835270415988198159506209762311555480844027715657414824684523714848939923848470135790353899521901515785476521992235424291868600049380831335259982894200257906703614553523272189691469209105726874053015970295499944130169298116890095129254528307197558684018369475390491900398263110955758191487526480383296266538473863717445863275933735428621617200846222780050611188423287609871106189641387499427227848509527444825907644315763378368842000702700717718828445299418634768550545717769975345119140010861450856822407286565737749301235318753554111653556868257620835442112032913081998039269013372184 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_8 : PLift (MO239499.linkOKN p786_8 p786_9 17639098661904269454057710081083043434079598774367548143777291715159772635722878121043983755133848499986920484255429407879076076133845043176856134574902715350363469739460825134027090127325567718447766490876496358515800958441897466306729996387332238931987443039737327540141474794977765163325003923419408144650574601432374052784504581265556856903394800588796615482493731304457444753369525997135510686494119321025176079890009217745500199189058392856057989384011921140821497176529319100896671244740573308035538669802933610167144692963922191888490273067763366399498760371524436267126011661317818858635844894272892936735390775155948081491199684609281701769799749582041963531958607928023214422909232109073346549871518180 79149499098859407053302872746235558249865829717747016996754583066806440967355798933429645854524875311737001397828577411889883808753839923379160920727800855740899828432454874655975873001590808813713678843876623795709147604200846364667778999252302119677950745676617405491944674907730483120566429276934974066916697831478945433229596915079701089425863669102933673001710736894324750205481556218815629917660618251854361046076223922560558889439790575210705099559570689333069008494551073303620120043899740815098383761163570683668553731770819003132604933893309799289296888821247547135438293254654683972466154990484992627413115744895766920082154035692035210272437395917031166201158650654828048242544645674539852338718998460 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_9 : PLift (MO239499.linkOKN p786_9 p786_10 294127556953873133490321869734822718453301180579942249112631962720382849082210441329197606298644512648028279545612757213791959163177964766059113906962131828450935431660947071879338688084394347629065853203060900437314382499282853679062592080503613755683295010446372829858490869693026371604097265653162177077334752365738966933711095030646373357498365350145474716128892228450363646586328199319425836403432532745797002557521675503645871788789051003564390326953082892123573468846728691888299271976559569002510961693245011204752266266872261506510600692268696527401474120299849082670034154542394463935756875375679994967750077296820856301636863815291280564373145002014114332414912739020414215105307894 1341767248607402470967352343666152853949066017899200140246464784167352127198363400952544591694524800797931070949510128167712161119534589626563594261231037454647432164283872946929106185535481594001675934135021271520400287335105579491264412400308395496633200176909845140971094414219523351266912225596407472325157594837985058412539056343334322143743258694741710586426032863905359164424758540799521884116646873468216014938861447171313977170307646519208213607320875105352188832326340332830286804759440636220275425700909035927057355685425941933728043114610207632205188015125738644675955463379230568420962798436083350204945996039127751619375393195316731927734490228962644418775628011658878925708282702 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_10 : PLift (MO239499.linkOKN p786_10 p786_11 1046677288700352233038615966528068053503273482033593754965749320500540125453996339190484064426155603815302978166969851138755769143748226035945636344894163240018479363936578413553738086978485747123506923904639201368713911049083781941403843830516562515897040013595955784059893589563682466614098270914897950378939640709151760527721728243304731589857554385528435959304457526356833878094996444530051280637176556055666370590224414083692236693823041361424407816937839672999976157182333624546929684697113388230113538249628607991561416483937450217886920779328760794676657439286955841399889687866319030335576866240376182701501436696778006453131362122470330334720081379159865640784093278476258534 8291215507355008466248343674737028778292271077848770536457635988679783378635999477672241777195725769197754725816045020801327990773386993983531208184030671217380117198286792367907648931651956809965941269319657448070703716366454384818591082290548958046189706384009030523969766818639965368912101405781835504807630533676521894805597712170658578829574064530932031131223664373762772802352004507859515862479659066423030782088344103834394688490017048498512426600422688496735632842739443657014560946757313493729828938433133986297707905315999375832334001857869373169468012057745557698845009405145230782214650775387338655554741982746191417166189332766200363792757844430471919562779884831660771153 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_11 : PLift (MO239499.linkOKN p786_11 p786_12 53758875046184816868604408002548051342399934428034442937216804988946319849526438089215752057753693572972495108268327116459092598509935405676294563316578493480029327599988986097049483176890858776835327013686723628544107032355588140715095644761648130230910944830741637159622132966641178839008031639635106900865136696275686666606638860778512930519362666871149761347083574224189849185708622633709099496134921079357608608762073224579261337332815106410335173785653752629519337292289584472613129191682152797309499883686491471521845799367688516750969482414956066553403409368394291083992368105081317998240743406121911482467324919755708593385396941622528236559984370421196072268728957875 24654283509157450631397028867650627772466706642756340208575088896221145794805196848938103733267346361793748778948002499513241472660732137951052916719626581323970382689528646070196675463400187845260520262335961848586433685509205590131814105579616137204625952663792358436866768946974564287472415876979881845879242492082256167081642175479146763459095446357785065129481396355295181001988416152489369895509328956299055573318195658375694444620821968142448909403845064041719367422076016507435303226548510153846839430453119575723608120188163616668180407480487986140058165197251674095691643782308140708503708911220275133040721100297025041677340593480937138225826245637019135474193285993 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_12 : PLift (MO239499.linkOKN p786_12 p786_13 0 260261619037747108192454070277541439771253865283663583919526065130699982092822160178344287067520195324740229368237344050572250080480307160972745502284572381827103127209803938192291465421991673713896229542793174987512431338538822700154089249296497166928019136611008138043997663164028945508766193008084764837298274952051321322705257974061167368095366689460287683511613944541018829663314793227354509020795443326860208639151664095785201990489054310976393635691081653994553446422705447504686611949053127188222474900106878598378301307506465343107410514217840213987814660488238081477266069490205755815430465669846739617367953577282307558633004085234931852270783068181051980881 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_13 : PLift (MO239499.linkOKN p786_13 p786_14 11612405762003684658606502501285814615312738817702545078444909016259802071142611687419755069057707708571276062502436517593894851809917202284308439638166723377178860747545681227164278446026471639881933697984192093575203243329722610498469457885558892426104926534137700430079771049947142372532325044686336516494949550166746372674710924852715637395575596699668450794326906692257159608599687021409725693828386513976401848643331251243308173816058469208074089300608209847577624676402556791521463410342083456063355185335697607244695671879255249884543527009696622224707740587969991271382872862077335531078242523496101456956844004611739047812198944085752965280973721398783803 23789161686909055249493969893350093235864380895757879045883505667376069888582877494869980544301414202329694534615747291545983021651005912720496369441203272390102956631999849436924353664216637953451384030688537141045510066519564514966139746285044576649771322192887742750512782743776163561129952606796562843082456104560205842313410141384194175422805245500248041562641314639652360574759419856918629978658349511924886299329632616605997034487419367955677383650908938172174105186357358402824671010183873567515660993179320297043395436424361443063987730762340003207899699544322638919698442923444061505617006486775000701454161853115774041231899141962693241045924353866308175 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_14 : PLift (MO239499.linkOKN p786_14 p786_15 3459260442079278674563700299667279900306507511230900551873110487916254081751127120427128621814024583211730437720573497134680863493020415235782147851495392193776413383337665330364333664903822048715536579101835514913630657035229089591153703099736058735524604087366523226185519520051436107169336718558607353154259478432173377894476767860116966397124447784177442020817618176530270910347324921505189148064531769188879894743122867595687495461378149229795751128955040557128612273700309304832721568754148732877730325610081773411231032632956017588281581395399626635327534801411902264404846168340726690846558503664672253519268225750774257742745529791325174443161 2599361623045089057489639868929489636050153440558378461102568276823525476793453537578949558969421468213149968933458552017325329664598718220932682882458267802933979066358960550736600795855010063805896534191803976570202533749635049659173714232148064820856789368103060921454012695996351713309411027946107696831450248047426755619799346815305078914985352270548833241246307507705599945040081010448365199902802514865163929716103136173276202235292207194569783586103995777921418201437498748700589078206629129222285383941692996051088884374661431724864867420697581928263500768218060428658299535590936362099743505495247742807900523915369804274411251306890213141815 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_15 : PLift (MO239499.linkOKN p786_15 p786_16 16270899907569352998365985285394177071873886087268884997004993056133697331890233014905835881965646123781474094684364739801797867275419848882039563827932751862686175950271041371736463699446333949131423470124250995222950213905974405798097374592156090244386005735323482782754802972873821522205753514524266310602094801716046849426114886530526411326046120634884623033473294081587356115462162037258977888251064268499240551452212831711271356879783289319216463390593607120976485396043326260945299000451919369850884779439256439830451340621528471046573150706181105553684109753490212010923657869843088949130248498064307975613575257615665018750727849020060 20431801476765303274878112954009003138557664510220740902491355619147846088464463221851976565845364804598723940920354362575626226985738115603710615355532352426888826476386098858936155389112625296107604804480262884616387852957836274719942929773213657088362440332755476217847619717438387564187394618815655259571824535671089306911918624361316092347244936131279297605345980213017073767533562822811908688814112172299316477806089856675020381114080259070877309314584258676389374885230951527106891910775383044421383795255663564356279851360375907119796357100123627203760301549619736909251557405810244080075484560180014624036533464758152909870253698072775 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_16 : PLift (MO239499.linkOKN p786_16 p786_17 138028640075075956974041087105663640280055358918081961754084366791792983870294020867811775513655514756911958128474186619936258341323695599211081569428149261956248410638955481037455600989732748759401714198033864931933474370514687535650622937369748978146160353916407744516933387840123711840610058639661218007235442677849988460276619595040602284924669020437874610231538278620755373517256543141089277780504015626842421363769536971902220567635628144652611916300853890391788325209775437989102676978226425968747661845883758664039004696550117008037671183237576911848811775062857071834617354183842345785186203505849537753338655801 208706279365179976714590122943350621219675719895218978772163487151767728395011428607354646512457041556017485092008847041874585133864323753656069414434944992204259437652179733115631597212182697466224235370626935332628021460493984423548638970882401792774586512420205745833772522678861309295959049432420047161829195933976232331413505273636816617905546477848616576176171681130877857478579236681885551961993427668761586639274620499667375972207657787779959892800611911184097995549114132767150784938133832149116862142944174028675382725429464574346292014377778686024022714590687605564218928310675009664956837916071433988126395543 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_17 : PLift (MO239499.linkOKN p786_17 p786_18 354199632789034891837569006808916258285153514309443851565270370391318862048693706022226426631113451454551285341249918296265225505387270535376391228789905788831663113790608512256179518012213332665205072630086430837199202146062278531738323933661990552313464183124570163848514997730217050829189013243066649362074948677592623548496512814444991341069595799153667006186058693999702217462717259386470964467757490304140628568195508521061668709078006984760637037377699275840720916221320624296601196521873574477529364289360985333647075177797466314689135025601757225677543759905327197491809509755114547596649222102493051 627868727545904612421789852336264209272951121630906040199668755360466884542673119431503927987389821910728805407860749761363260849843802888448731618513873250363316261947205479222916159169555229342100902259583497153147643318105494615015997697942253396522207522227912046511444930479808394142582983667127582950376750147075598506408925707596019248717576697055212150629931429806096077574850203245017502418038577290692540951263643026104490982046229295658354789141176891926229081788881610540067678972312672587611496351067839413676090249234166596428338065327915431641183627871820586579778502319114959052298733100998822 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_18 : PLift (MO239499.linkOKN p786_18 p786_19 619441186704618214397274667703432399662072292551800336040260800860156046291818397764915953857463723119938529340774264939491102713194018909513564673122337198214422212006568098374298483796668850381245577000080685083117287470158301714169060724352049564273500985974909888432926532011160171934802115391978734285299866693000780934551268661313131038734102508587997131464962441582426698052454687938919035047351795180173369927633396638055721815225187194730652188205011723863808855237671839400311288541620191013794009226608136964430488532688711189932382906598458609858091713224533278658875980890274625828 3014546773087162402587708489218284895563981451259804780595470000070338609883361066302608908984594712247961933210059768583226204028846082633878803387739873486568638821961796646463111136646659354350879062448736071187160200574241369540075136837504869971869324173904468061945829857778018403662419364596472736105391074209723901270317278730654582074768783363861426763529393183518944956550708765877463576549102144625084937710836490280724709546739833462602627775368068027084963072848034342599765700921375119744910548072237115217756968180138639174266812730748494134616409707534755987081373456710255024116 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_19 : PLift (MO239499.linkOKN p786_19 p786_20 2690628833641002170936070324996517841450497138769570802046940092740555150206906387360989147025587027560884425073672261378023360328619989519614523538474341777810556282036672653326926160187412029645938789228844568129295455363842333244454421546196272041745488449776203543893005486122350234981039855334400542837288094689814748635751869478019907687904737002505520173180444313951930283392725913846133240755389905083711274594429671408474696669999844300358333668287066542791675774243081175601520587185370746084964996413441342683574745976224748674441885651532490362194844706092012932016677162098577 1275551261510890206688493269825847810679986123631524658650600127737291813526933108550462690217675018200126154768229816785755821908983671524654702389117270295964703203685256155087582309768448212005452297286717375700556933815390375791777585715244181871347555238429259886543117581439616249698272909974545027169514514441961335008046206361992693488234041198876466352092161650376063494934029821035405944936714639948717405322415044962084681523869841778678727634142945593684966151807650376771928624088011971532724992242062700276095412368202773562858705469818099971743283367146466463017887745651207 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_20 : PLift (MO239499.linkOKN p786_20 p786_21 2353944257603260481291439747909188991740864637234960559418522192758356852246202461922800948537716027214241096993391417175345469783933187240846060966305637442158604805708061477526102474743565510751673198400538620621112600958929267137274954001797956137309149993191282005146949574011641204740521658968951518418849193646572280260939577390775328713193442722568270422809084866083017844553513669399768311704650491610348064436421579748610439610855789913264803867910314212650466309210624075359491872213607783696886160885202534841981546658741139256096047627537093770390360088959730370479627112 138395597869196506501066866768032539408482417928381328245497679334509387984812540408428033935048754046163957887546231894581663183542152338548386461123644160505641494263442165848587068779912995694481980256053946719460018055866731918620804091687413954448682055834483637324051631156628050569255148928286642460851510731381489807553829871066333985404663075803645159789894110195390694502332446722409968520891384551873837744779757369738422957607108323526481585120271220724081722897205658709160048441664387579781399818062018076588960533115810930856724235091086565205476034512509513919225719 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_21 : PLift (MO239499.linkOKN p786_21 p786_22 136449901847207691868395449039983283242180178608576728350692150766515186041545203507590765909527471830662744264083645991513473837352009599554988726692436390175708357948117305876900277896463196857323188161503880865280598725507217843163203932995548948296233525325852247331837325798578190672355636071487521885350905295513693520923297333326259398327192964440663092926011589127513132568317984254630933647380972633543139391211567032347406725543263470346412563115813283274953805684256356957571914851105206590260409732170261645878122058973403448821153283988130226191343463932596727709 100393618885123816440253759218526675325334794802838244618769582426765125662890107885949205209603593903118205755052043350611828831280508477561127371816021396581705200554418630501371940074909616956210013802953144503039870857867837240100785746432376599522847610260183614931605867411761907946176590978555091772257551988442293089718253173584117069591180262756346333901759162410562785114200109352905250765089667272194269434773355533597195529159304190140342980774430712568356375193905620171210716643850471554834056248995823232615816730917947601505193084612799403929259711819936556182 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_22 : PLift (MO239499.linkOKN p786_22 p786_23 1499226396933586779767130757316933899722911612553725106234868239986665258522675965319287122258874507332675262014925961199253453254158238504030471904460756881004021222713367817135500868553464739322863999177316817849309752710864759408919985127465872719037530834693520139557730900801725298182839993147928617834013868318838080828687548173329692219531805043140039457228929238377396836214354047775860674814558975002333453109494106015201992044229179692708953900541601646366398625104650764370965899445607463684454155857031219434651621066519882219730075947778666 807522543678835806766463076423821771677002076542863799737872173511191748804943421249274231402822085320971377098251945668206956842336344640514601601423323367742021586291342054831046415267665291359913321585026179462484273284949210456401026649436219977155665338740007288818375703765133146384061926016528690831338017005786268187948560334054954086584879641546844125413570219776955992522536031674989467002141887611625399132706292185226137708011011626831555473260547813019473461110830629461014301306136848746854576180037167204103446102854484724989637604143763 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_23 : PLift (MO239499.linkOKN p786_23 p786_24 112269492197703354124173647680698185215478623802383907947685910362342699486212315790875968770177861083216903207103235502047211175864970168065766887486163768795828365281162968657644574741102159863701616431514305857818637428608903168722262596305897329464683970555114373432085432737013418542240649464725764707997132157318082050824847396951960868109371861556677118445061577295048781153070825945990692613647983101263998817178644312900954742654821442607573404740024180690405249863714991776618751842300393474157031184932649704259844924903770194261515963 131637755618951862225679509082808617793017894581964842933285374606952131479147040150513718556873747165239568915625432925975835354739729843744227114841996396554202177666257295924908518214695325330690527605622394601118528372922369341251770486305387304869477604065190097221767447317854889942569184332902868556224525524781741067125448003022333265379167982810048607052014941778279923109810359428189091414755681044518322311094972992282507811931356391931475295066345951710171231286411549863207376292930510257002942652446899409108696522541484532718054537 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_24 : PLift (MO239499.linkOKN p786_24 p786_25 11777187362262807556104693518984212937091454933271155093580032737080999655315052461534944138728331556637347699124517390264536105602411682513077217642157764324301248174690633842530786796193457635291208983384703637942516734589126991092144748997790695843885456066864599517723585590179047120872505885138469501628982540647879113894006634577498396106591514753293755364809239062900783456548628433652848201444740626628441300921782521862766100695159058176416463901744017112271091841156556843274658960524508168478931581490235163278308434212125 4746747812337475408726067681041647508377150776141827089832389323092744447699888370218794962705323775627501132563357381499018509010654295867474779031656157746899572073341397448118487383567446483023799434028047692725865392300520142490164961420725565996234143476145018783402583742382131217358969337263383031334095942080440733331008791495458297848909529927180745427787988508457307414205818360329009997850205190240484406413126500357232053947200169582647015454140472246686311756011321409786826089249082088371136716291729258974233959790628 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_25 : PLift (MO239499.linkOKN p786_25 p786_26 16870484680491767221517211356504148502306136875330733417724191183988698299065661965477498949337296218101365577604170399889359898362534311837271682507694692647190746742827806681015024651001629146768116045288186131104177006048575001520510394767849129080539261748674436611966756017866911899219819151174495634815069409363386077716599503588423803081857102582150357507874683146622096825611303427018651870718705611132366112117771004263565883314707331932252946814279590318443616177644474918154373023358954770959185763369771933654495 8107036608878864845339266034330280540446624884927765228691297009668207454554403392128987912076001529750488287372776240935446416325890974180412096955503604053185693947664883449632727925803595020182303418322634855377666900057086260987631240919596617759717814451671371641480048964782146049551745874821256123451881711678819543803339359585404236921475481454966801144188246617516857398905046583113995968341764337530088548492163118796093665173845158545819219919581342433600643842547639883778955042797452511805875786579707778550363 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_26 : PLift (MO239499.linkOKN p786_26 p786_27 109922119158165938965204054678952107270801215384946786535443545825488661543846528324455326722911921875999007943792063381686403461598771733086891891885642504618750726304862103033649975557397894090119501220535796228953775117427522590769015038602267292121193122390115250510660954752857125190241545879754109931622780238555744296215749503806357693365246449015227945548580574456344214642410332513361208887493014018744171195892396257836978971661947343781465702804977624011575186695591167637250505796489 38111280581119382966322722618068552171717766551508264095477718661815659427304392391888627673068743596174401988915116257006231586743990807651440215957220974302618198158471226890250201912493174150222939476038839887658090455162923120539958321046277318794515148199912199492596829780113170950731476373715711593185217805956137294190408897986472854409017582869919786308798716607206986007219266940751277220648622352162754284506343249869387508831866726031561261435185126809397016677070594553046737738636 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_27 : PLift (MO239499.linkOKN p786_27 p786_28 56950938738350299236917503450782131759650530912974368785431131277392326899761545091568936534536438219710155901321998307398785720731958264267874498179599140948690924627139443406748980894192637308293334509017382778776143384127003470985673751749500167461476834816253476077642169211769921533554038543048087343666101553294768195493124774363367862825003646320677832273431858834921477341116838386075109467470010302071704859191067529752162358323877094404309172675259241835220977172588592399 11543795286608253945277525345686163676221637995407257038443914089835971351344244033544579587040855636432108869167163103692355586439456271003490236949259047123840148168732599803124502820953575005899276028754808041465353125589189114648007212688037217134942904334617615485211806621990051751006841260326890025195920386385977397917649824382422744382101957119511497122609830081643054625890328068364205596680659350081235866171208488160552686382188776905219058530716798386421486006634884527 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_28 : PLift (MO239499.linkOKN p786_28 p786_29 95997595689164087832087123895494226788246109569559071674664174935982148699012759384430382516097218179424387481951391312722000012672876677129155527905213634444129306081429190572071738367725349487144749893134277747383323343243657223140840535953194482324806810868635263148754051319336391221085147358596662757361195629825318109524383207833607295268401600049031564134861357124523446635008324896503930082953785575324262622663626655232789983144738243226613428764927849625406930920079892 19806421972066818600804611528620553361642337561379387972296329291883425587589765179154226401150718737426889568137193476342240850142864719024651896399139388791684495845154727164179304400013591867972884838015188388121549472817629271839809799109093807895888673337634619764676747760504686388395866522133899482134232895441079656487555531467930666945430077187483943009192671971540487706234594869184914125977148482227285149736162746641347619538118069913866791328189833401408703296678018 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_29 : PLift (MO239499.linkOKN p786_29 p786_30 966779401861331129637386573294755027667287228682574549779044906021997998541767714024572525117582857131956263151428612638385361173889777883686800301692248125869307801914822840433520628024010463850179496022455481849832753281530312901571095202947038675053396458078960320000136510919803975597288903019983078779953739086826120795602784664616321538850698425476395152630256654169630798927588469856814391861368798685678334209440879446300942383119803902614582288438612324145035041 423087328335538466201664260504213891999342863106273913745372181411237058426898877877303827497741512231934436637198521128941577495083024175281903354112031839138883742276476931372353511074753558662573719111796388910776477077870184248005627913527129488905617128484265029182054909946916800411439784608135339585320288904331951919083422462038241550913717630008886525579080407818199325012919455806927676152719610503560066927683205739166767737452798810277711518030804692987270013 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_30 : PLift (MO239499.linkOKN p786_30 p786_31 671444527923064193803172824567028099656563401691912753884842054850112606572949047368973052162807745254180923097432952319272265999385607487856792068774555492666804197367322842531055879113957594760130157607028599575981045287522767693119140625667786895507894958611978485148032537565655149744710489138554798224260771473026666963784184598426569446076942650496718371090769748151459133529538825377949928165450994631190793384184373042798927244914065457859918108308325189 611869159264586984985405398825737859420630114192758365116173097357804700750695177193558072048367665947548989367829918361641690029633016166898000802815512887557132680729726217311326905738591722027962970485290958859139975306989944024366429289443897255400790691367169667292814940163910159812996956472015023486263538756283043293906092714977052254388844408138723127966691192793616496564915533416934234471936810716145104318116508066703199681481741662850435729350027432 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_31 : PLift (MO239499.linkOKN p786_31 p786_32 53858334595238224876112059067527643798966144619427233927281832036104873728612709367836415793822934891306432462988151708036622290395620264209994403952040976004221773176661955553966588721464168115403371315225116265400823773177949615658194059742657171863304190246028385984338565004326162668121520073025986796326336216529221279780628176930673600639893332146864495344902586641146823451896577028128231835613733391663720614469386283784679545240236237376961534168 63553995657306870137965439197310565705319974341029062191169946348112653200003095764966357990845023447850963280334096954152371058093657403196329222120961203899449447450558458992499247976827772982372621955611979744125366836044166232033924042621859978537882951513819214321080262188310697894562161215352247821706608481463901307454137178402531108024861201954190361059568559899557700693234353522826261889436694469838925301659648191712071151953301721269939488857 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_32 : PLift (MO239499.linkOKN p786_32 p786_33 5130558999945128914070030235432574650934933873978544384526787055064780503819279846290812748356125052701772297887783048300669001116523749655701102401584227764307320860584720777833505093157011372735604974817257298092214674831105568235457844706436286619037847236801372892470457321477040636859143869255351656133546100869870997270873591969441899018819057122347625600538015478794659368394611972636314020077562917764254253171657587779257524434639303153314 1657366666545980206131535956487829484761587251503670721227967298552100793934341436156813408739571438475392968578803745434481250072117617772217671107295671481597389004838205722792753916301598552873415641245858671287187259954176136393232245806174909745522618946275715776760415005884075114952344988024574697136857638258555418955504957997263958271643145824906735270573252176650468324430018072632503297299686078433291046767174836930926945859692254193135 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_33 : PLift (MO239499.linkOKN p786_33 p786_34 254087316430323162835583447774636545902764123853038087972520153599182817418568528814323651014632637334029721357647416726984278116060402929201922170128075375513985038678734628700507896416391485641585789273872646445441366563925414304708664912896181574886521225224689207642537031683005792525591055233905402574334148963328503565126696813152512390291019224328732074044243979496516679221080336401117185988723916923561746909727895746273989875 277767418776038895141033469003751833596454849233302429957065139912870964339582756593995177094567917916665079446891580548707174386967481720744732204119316129768617953249747180886094386321963266192999269730300138991746334516866547055436497100724049254084870300677160051730716438676815452496305035685231947168539736475153624865946735875847465771707767650126187937602095067293979844344243050389468314601438159907883566152781042260229248068 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_34 : PLift (MO239499.linkOKN p786_34 p786_35 102128384152249947367483411798330043331445931416278223011774456777659024927345931484914818937567148951689163838561481810302741899208181834343553201139318980638699677618401506933565432336599380368536919657616521255815172753517350543409312572585736390301261628968896458858294661686347339963821526393319153687919389271553177439445072419936261456618471462492196846751652369693564129348229269211051727142408980093150496984310456490 45386968682324985491934137254585048109538607119958741694607869006128968856009814688434499907757665603777043852974466897587225836567113040050357958754659902633205690329399818978630511855534893542047711566443722066934373422702892635056350645535324613742530335529618206938452758511658430855268939900408438874645048032587084493308901881257289258659313933837485472658705257688871663386227589097032977681947495917341558098082785505 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_35 : PLift (MO239499.linkOKN p786_35 p786_36 176016304832606101792226928026215369210620601613107351950678569150604790819920693399428770117392166593064767497943190332287048139175556805663339159709704922935209154297822690022129839773236956014232366585114073191172469725012450342794570839932587021581231738806720203707201099820333019657498897525038295762879064980639558528967344551475131509475234418377742355164374472519773699161714075849940004644577536183013095042616 98956766840197025494291949589663157895462442004175163739603954882801441292391252683045365012791446850509338963007701052756004918207799491220629584862091075393434778109111576949403163544221064336337277275886225300408069471439681681745909414041807915114469476332059245798552855347695161305264378835037360976401426642607706105293046226893587630184666286052948100186209731510100555836629503441288137644212110346367445843413 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_36 : PLift (MO239499.linkOKN p786_36 p786_37 126972878127224226657399276386603684741351425365281834233784674563758095000988804682351113720735991107439344987795966114789593507470885721589246898021046312645899741865302052688965847896989783478882402308956779926838316758572841146821590561982480741140111166915142324721697043764125568234869659011855370399465189855445516134262538855646072647173620554091221825952149704907610241250876260594637642984626036861 46956351591455873437576708800840483838829131076374890729280957364771146843126396471486764153441065842606840398248036880711963961055887703247394947149383731585511795191591782448824389429937895400695697657841681458855611240930473046114597559532150608763646245894932580596755867120131375339156870615955472795106477159586323058926107773416069724103046084304138654719641141781023494620243870812500168967132458503 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_37 : PLift (MO239499.linkOKN p786_37 p786_38 26096588294076232319441212260124762415825856615955344282416029648751182771697198224841770001836902114066351515820871605645847668601072003636050075628121854314100786532720308458551483519004906593862602164298148497228121558856676696516813586292435731728367828012839110273866924962660468575684967027055167734153652508845529107337703792922381786023643455565977139451228688457504765611415532687629821366 18619140870516553467227603572461740425478733549967141879569714947164845971281518867547756471443582575474826311975220106021991806686546902241510778394414868850568903953602497472402468827978690509062728235967325733551295123591308066972500683328500260077040949000397088761490145643717656542208394706229479358194214704567354219664595310723423370304933428533318126260403621456375417428074160692114455511 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_38 : PLift (MO239499.linkOKN p786_38 p786_39 9940169511837729426325982596505723653761898808536992512619944031207069863422411601639828514069215311814485197214942700743618574885071476934080368320003505391380614333275921119736437633138443424734702853078493779384465034636174010492311047804896905844703802604200033978892708619533915472711028571581979477273678702004032955969120113991299983642574065957886347013790947752037039551067763 12145694871853176343863769202204105861159924287080545907970683573542750327782703012258062976859611365769940512236250691591155754435437669911207330179348568867054783023356863449135837791899481537896244678008283455619590133560316937484436475861443259486096393289973309776351256998513287760870879377980180844194588865887525574993954397402978287382933169365747219728253782350701793556810194 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_39 : PLift (MO239499.linkOKN p786_39 p786_40 63119726399260126420531563992567065161090802487188627029526522883152476492139325228265101215294002257583274957828267196320471529466978929478070920787865705394331819567207548063949029992565018664371711894362927955975973220187166286467518356358853095691616704808854503513118508481702501074265007345568141283426004574730840869499825565595384100583151979353373171232414697100708980892 137381363221904913059385295673221658484032714343583951657348862568126285847100755048377741637864084587559405526642631973136117418628206110478474008424699208221509834028759775291022800526278679249220316720852328744034671572693046557695391340441071559495022000857468768645563682750951151788005144524264070945348405302936284084683763278659728012438316777509762763462292270184635706359 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_40 : PLift (MO239499.linkOKN p786_40 p786_41 2105641378036554090390419314583988962741484547874855219673206373817778777285368758358677126019003219588621492448429998405810060254201606371196364518300997272542072988988401141183507611957209623479189219384301229712481118472833128863954901555506666879925639034368107886220872661768257179996439676465001782670019891230646204668399615400203142406811927898636218385571996099603 3055837984478350364816257700156866337646332069694842771492864171203902384678419130059064936142160035151311268769482554560733527238613636642560376745308047986844338425301694852230251315062678582908966011197086735219433242133622450168204838868087366952524402416787585062806998083015413263591803681900149951135015372831061748957733960363168853935390948906322313469832210316145 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_41 : PLift (MO239499.linkOKN p786_41 p786_42 68816884832847857582152307015414303099291617878782791974929573123173965898050789625316981903351478969698915800098460931424028680042970015008277603033749731086707099096559002591845209832316677591981566164127411242357223500273742944620564363488226051749744721159431309584495441690465434720535078883777401046436510146565886741032069788526488532108065599621232878181564 16575976354439683930399140365446719273078778865617232396584045741965713573299077587377917648480411677215265516681920106885409772862852938449794653780445547528811591108192852069123344127312885721237543752479667818571334878477185435899057740588032017717508112184707644341024603957543811408028845381813862856352932410737550849710611104794253581234201632499272976311243 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_42 : PLift (MO239499.linkOKN p786_42 p786_43 7998665192180396108321994540070806503779182211001101315097858254858350398130515801818413888689684716287293336936214926224670494731320742360157218009051704046620576268497099480274516026425746192086682185050687231866118679027017614568412372005563864157910068831374923920264057036654453392275585791277320243993715665668284937322623535952325949768318716414929713082 14091920434799359592349939504825433195744349216822574405039742667699957213875396738466960664572544744845835154377516444542444241701439412461114340293161645214290534717677627636859989097878094017861783088402448549979581943531459471723113922698667939099213502773445171168179803788938140639925266361462800334324266007536154761190157365960692956222532899137124440450 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_43 : PLift (MO239499.linkOKN p786_43 p786_44 11448213902508033079690074435008032380880535191838415716477292937399000184083291670640878987178766826049636017933130045662567312554609598303966652937788595691486960913616876164831635243486909472674136601328401443863070184576943122020599355390668821301720680968102924810014815079556617084064154897532293553304471054374082722036943635178735417758562791 47126433049366109100254388053256713530192693265003797960522582061308944778649753218550694060482733445353840895291590637330394909600233888335619589689654829634796434734858255904681515007468940332536207964078865762675786075727274690360038890477359904101239381512327650776129985059883735779474786193250537946376547281819258451435242615022101509088289425 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_44 : PLift (MO239499.linkOKN p786_44 p786_45 417410283142804555325935248308898096027736939792389173932322733226898084089951974354513308858413489883947907723577099494780836689859062662697939167549551780725647293633227741202893962005487586609242387071448138959302214857437109656339740756523682923493178691816626805942473972030585294288465450614727492378424327540173326224763293657614113 197995211208321858776166361291814348228088606415875303746501204485579128663835513391359990903221848211371315358910415733443460436278048029919965009694277786618298790146572345110591816800860230599703208642021688860849332709768259910926637977570684925667580760238936923421617411031114607747219350591779888484933387415277935294483684464772193 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_45 : PLift (MO239499.linkOKN p786_45 p786_46 5403818938407393288642435807244274764481171214322940048713924620956345102001081225140653560740204556386657282284744399769222873713959526530907374912821967293416706561546293720758868295277893977517950899453781305446545353118541795681708332749291700296353152657762038184854665331115915980238887870249675399683002122944481835715405 11987933149224151715448639076134760613404167444455620583070164526665434130993990819370608312809130349169958331078018315046562754517050341677521723500004925055789652293510546397044472634631861267908546119473461479290336179387648207153783881743312957817363851290340177103071473099583588179224229499714571559357631461972732232221715 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_46 : PLift (MO239499.linkOKN p786_46 p786_47 7489166257302514168210421870422141452622831395916000266689457093613131805658105704102477123185756062779893642205829711104419194759189214568001616824903127395860511264269065272914853698544300295482164022350725214579728254574749842108553775588775178806837682900308739414522070885525042347137981681384405906145756333642582357117671 5364093633832330580253950434406755181292216836562030827252064744659584414186492295646757353335175707165595733690903770742747038497150750024942277811300798394292320114059609957205159026046694175698132420277330254543970404953359126407776337181571995761307459546952724248936365977622211591860113252902723660170651640613880840210096 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_47 : PLift (MO239499.linkOKN p786_47 p786_48 11538908566521459786283147923150729701803223835578771565237930961944180047950944477276527293344452460736108421611926987544043022423382899491659060004110011419108865659906532772742701355379756386106884111402224416161297060488406617437976995405606398109582832658759366432907636287750364048133688423231228698164977451562 325113850956514673353049727271610802296844186300312549182827918166294045061367572571817991187159559264843591538935125883986059917313613272089636501393492863047456562895928509536356385224286953779203500660818247916588901898127543459396332239332203565295372208457410908613078635519620300998441772684486780702397396923 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_48 : PLift (MO239499.linkOKN p786_48 p786_49 861238850821410299174175433283018185241731882955413878950854599746411273188434145578543165923554367040402214997821489497126694575724317494789331009048508636420445137273769236129175674003551289688315633217722236430817076696812558854844054281985284215938027472171906783917695021005800724248789613003720168070 13987899668439545752253807958099618660289062087630156287235277818116835423611325999019184368864703120166421659432002859294328786170896902179068012254318216399341717535391206866956530438588240330569632576312337942045866354027882176027590789726675555245039669953880288786206536009315293591816799641701697031758 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_49 : PLift (MO239499.linkOKN p786_49 p786_50 76094002937447477813975930864182920220184955764257596499745628771282111493796084777150852000450627397557206110886841038088794185597258683438140942396472168100559809179474104374090013752058258910089245533800808715718949411442649067081698188848002760373123109994596205807168412081000110357050562 38346034901758683581744050872386166702969104782755410075889007460260919348317803382577036157212541628368430013775338956344616380025274309921922758343808598310967663588458601627139338930843905926725067549829447976725628320364109600935673771616348318529311537326576239114224971100184177646167844 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_50 : PLift (MO239499.linkOKN p786_50 p786_51 16545272461507163577847748425447952682566722144071104596554223663997830469732456010690455911188074530140849464332702661646641565672122313346166371196622837708719845060369749093243410862840864242587862264538797183532637377659537076927215935878856095577133348668529287823800039657 4953714373138594041863909445126864674347531598408868385036853138322412752448810306502265039027080350229607185097630797619191052793130069740289590806712763254448659149127080088198423153992937137954314441351944973763738481767524109972023252924576860941522525229494173361975848585 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_51 : PLift (MO239499.linkOKN p786_51 p786_52 30738077724841237686257442140165001659053111745396945940387423687379990165881600610742335175730359048991676331484708449860614898673683065191464141819946793131192965405442170951122937148912574302098989509379295279359024649624524131818376018850594602606788705422940081652687 7586879345338736022956251563871552851360352760671377831506644071056386325772396308602043753000921343444128507951382168515195234984813888006419507840695963746763847884325690662219757756473746941174279718910416319230784931863200774596294018606492021429532203129460814664267 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_52 : PLift (MO239499.linkOKN p786_52 p786_53 9256816172284647394024024268892232248406315667163126707589847956217802919102827541198343132366336958162581741302024277401462811148244058152033828836429451321930998665907877882741212520673459555114612798442259272538125619950551036200458524604294896008701 3681306818008113689823274175330124716752239213585271967759249358814939373291754160205808650286381307684143070426404518822031288260617648638530158136778095573879349428740477674364015871116417367812044352332184999791168701544418639530691050108169607835439 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_53 : PLift (MO239499.linkOKN p786_53 p786_54 6029643178885468163790271919026944765649104168785438505741642126375217891263693849617515655598795621594799509162978324757829978196439447230561500782694745318856842019100588059032225772687171248241266630352155313039528741361135143764997 21818191766119314151105905643375212393668112055111262489163676429041853918295458349793395489157614933127303557052007544945975526629425511895935046702143239605503408872966180822347456523338357986400094111265682462192581610139471206800864 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_54 : PLift (MO239499.linkOKN p786_54 p786_55 262462868982511054952059732353253444146644504831404109273751021385296502067470546066309222380689578039956048290129050948874361910383131067829114608894925862255587052954332897707895359362327576563991539826919910535967083716042562492 223195825507631905752461380698167971188269266600983607763529555315714191787887590075776608694174316512681590002533824185413938755037118492691418542476494973824881102739551785629594933608801821369663220624227957299159915475607847544 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_55 : PLift (MO239499.linkOKN p786_55 p786_56 34565260576653357868653451345730984500432856542074875978521446747340508767623887887437004436954406490938432787474254979723431497472473861614309921276876264668685547276487565472567111185340114731360015478709160836487 184499373499875642817188244032608532942069342961221941257046257143488592966922914267750346144702552718171028871603346628431550036536431292811001699651438516595826441481894542654728708114514473404941072990715731200696 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_56 : PLift (MO239499.linkOKN p786_56 p786_57 280421981714034717669947946423276327753755614438491802682333272316203748866154506278297266655792163492918034141484876259476563433380160387599280406709110823817123849130360001009279055840435517267744846457 1366858079763115437502997623255554665027827909415795966593595513808330447992359760538222017455703083492123914177118544037531807032690693512611851072259879111625972140771041981017385902636698339808356068787 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_57 : PLift (MO239499.linkOKN p786_57 p786_58 1299529533512353143936514257114351828681955627581738431709788039767381382281688711984286353472069658210436700264162190380128269860571353123979699807011425104050746783122329248189666354942711707683567 1977376948360499968654438768496106734451239606784825813228775324562718392823652833769368072154490257332984620362738589038816618998076461477439130634403990700425616595778789447980674467417605016462446 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_58 : PLift (MO239499.linkOKN p786_58 p786_59 741810957150150895290250957634133603796461717128971505162271623037975344678184865648882354119509966974864247325481983561927858605586574937589006354442047679798407515733211418587022062350387311 642943021774023207022666994464352572058354066677198891782946913696424622829658069805787347229014847327154694009656873108682413448659222008760889541195190513538594867589754855640146532787987147 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_59 : PLift (MO239499.linkOKN p786_59 p786_60 68907567085987381809961808963884792192944976664881440993601707448948702143740032470743102448921947384136059643879583539058433654003686644821388867710854982933904060608616069272178559671 117335745515738043662343472710117887578003649604772431595575457188690449104691023097813766903988998387744255487762829277548661821826203412070593930447148944615657407794145094154785439433 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_60 : PLift (MO239499.linkOKN p786_60 p786_61 2279308879918646748034221077299474979608694008333659803167175948205582111568747283685532598633627280377550907668338019641510541784086444512172857124082561857682270694502546 3702203234971764080140949641900146288598369321183663956287304456084881682568534610036288236522619423979534268345055713796796082139357530480790346281149383137928704844649514 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_61 : PLift (MO239499.linkOKN p786_61 p786_62 63113210352785664344663128172886885282243245697074428950728184209487048816221465823981023595441578158256088157685833437267849596097763405290186113399912337226078066165 10325308296380279448108815419822326694371666080260119606425449474941500454698185199949240804893535280348641281334439303581757589331826132493845575047685094781780657686 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_62 : PLift (MO239499.linkOKN p786_62 p786_63 56962274352090479120830442935341521204427190234640341286276599654586344165092536754698281810006482503793490767886245150799539495031747548330270235802808002 51455396240724778072993341000795544606222614486981032744236513514769253664308880957330163675384754322793104032142516114602223050083374750485135885811727893 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_63 : PLift (MO239499.linkOKN p786_63 p786_64 8095278610272536388142500414966920583164655430260407463426332869441432913730717316710841606931875771357560472911953854507690544473198231240521772 7894813854586361829788337006442929939775764840693347847554719201051043730468994208530375995509790421337692838784868588286848686973209020050914764 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_64 : PLift (MO239499.linkOKN p786_64 p786_65 203442707116245767794763457871937271364483164234191480420723786628242716342094267066790480121758030253208347650545645745071537890092163 50352032971500120191117776691494630356824930646715776219156596062705612444455917925567146975134571685117587451920857727492684807956794 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l786_65 : PLift (MO239499.linkOKN p786_65 p786_66 359243773053096936977854060556480800826147250628885507481285052221962938009419185587278728276144841530614423134279035717 54658798029121211648663680495098263797928075302739121113369600691204085517949028391697943651908022212736329836491777652595 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def tail786 : PLift (ecppChainOK p786_66 [(694155861710615404021781817675614973666995805101043292992373814393712152088272830857148558050837021437203, 13451918262081280553652459480788795207495262311497932247706813975800811625668470935513200988341842290214041533253727, 4591706752641884408637757068381079012743968345273730852257419562641807528550823058153406771920126450217746881405271), (633679979214317773034464649395870661240817176997143916483230325683537859486168973711428713830551589, 239199645389759706837835254393860017546672174297158841028785139762186741334584811349841638091843095810873, 491378201511217872970182532523303494613254186371625957770188220018165814051848873172041213354208831504580), (68683942777359636566728894535749367034309583387035094248286136953168250789052690010136963327, 82105129227176796151212302509003287550758156202259523512862638647124760641070662046640848647909168, 240783406888559364852960610523198032854757165736043236472771807045816881220836490269445846956048893), (415141455338664585626000304635007043138413208051890363420347282772414129306671, 63450323384807568050735816447517370030105134354405342981615224185099272681327756088091291698, 31084103945009404701481565783887533648886017008802062477461625792033350785824046781441419369), (754729442803288729791674250873490810723782584744358250127046188988061, 61754382585664212528890429724996767712688350823077033151931811024627437657891, 244018758162181544321483728896366608775363509032012586791120463979906048812220), (7702143870211753297878171623106368992447438993307307367, 0, 520656294018997249624569641486579248877475563407353950833793648122923), (598030060293276409418813134627754117480425627, 0, 294318878182587596352103206811428823699355892519726979), (393460761034128971940585812586648734401, 0, 519984692914650785366589718428312451141709097), (3609326577285768672264727, 0, 326805908313119953350309165866443725878), (3724869192461071, 0, 1667991803441769702770125), (516964639, 0, 1095332858611522), (317323, 0, 91664650)] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def start786 : PLift (ecppStartOK 786 9 184 0 = true) := ⟨by decide +kernel⟩
theorem prime786 : p786_0.Prime := by
  have h66 : p786_66.Prime := ecppChain_sound _ _ tail786.down
  have h65 : p786_65.Prime := MO239499.linkN h66 _ _ l786_65.down
  have h64 : p786_64.Prime := MO239499.linkN h65 _ _ l786_64.down
  have h63 : p786_63.Prime := MO239499.linkN h64 _ _ l786_63.down
  have h62 : p786_62.Prime := MO239499.linkN h63 _ _ l786_62.down
  have h61 : p786_61.Prime := MO239499.linkN h62 _ _ l786_61.down
  have h60 : p786_60.Prime := MO239499.linkN h61 _ _ l786_60.down
  have h59 : p786_59.Prime := MO239499.linkN h60 _ _ l786_59.down
  have h58 : p786_58.Prime := MO239499.linkN h59 _ _ l786_58.down
  have h57 : p786_57.Prime := MO239499.linkN h58 _ _ l786_57.down
  have h56 : p786_56.Prime := MO239499.linkN h57 _ _ l786_56.down
  have h55 : p786_55.Prime := MO239499.linkN h56 _ _ l786_55.down
  have h54 : p786_54.Prime := MO239499.linkN h55 _ _ l786_54.down
  have h53 : p786_53.Prime := MO239499.linkN h54 _ _ l786_53.down
  have h52 : p786_52.Prime := MO239499.linkN h53 _ _ l786_52.down
  have h51 : p786_51.Prime := MO239499.linkN h52 _ _ l786_51.down
  have h50 : p786_50.Prime := MO239499.linkN h51 _ _ l786_50.down
  have h49 : p786_49.Prime := MO239499.linkN h50 _ _ l786_49.down
  have h48 : p786_48.Prime := MO239499.linkN h49 _ _ l786_48.down
  have h47 : p786_47.Prime := MO239499.linkN h48 _ _ l786_47.down
  have h46 : p786_46.Prime := MO239499.linkN h47 _ _ l786_46.down
  have h45 : p786_45.Prime := MO239499.linkN h46 _ _ l786_45.down
  have h44 : p786_44.Prime := MO239499.linkN h45 _ _ l786_44.down
  have h43 : p786_43.Prime := MO239499.linkN h44 _ _ l786_43.down
  have h42 : p786_42.Prime := MO239499.linkN h43 _ _ l786_42.down
  have h41 : p786_41.Prime := MO239499.linkN h42 _ _ l786_41.down
  have h40 : p786_40.Prime := MO239499.linkN h41 _ _ l786_40.down
  have h39 : p786_39.Prime := MO239499.linkN h40 _ _ l786_39.down
  have h38 : p786_38.Prime := MO239499.linkN h39 _ _ l786_38.down
  have h37 : p786_37.Prime := MO239499.linkN h38 _ _ l786_37.down
  have h36 : p786_36.Prime := MO239499.linkN h37 _ _ l786_36.down
  have h35 : p786_35.Prime := MO239499.linkN h36 _ _ l786_35.down
  have h34 : p786_34.Prime := MO239499.linkN h35 _ _ l786_34.down
  have h33 : p786_33.Prime := MO239499.linkN h34 _ _ l786_33.down
  have h32 : p786_32.Prime := MO239499.linkN h33 _ _ l786_32.down
  have h31 : p786_31.Prime := MO239499.linkN h32 _ _ l786_31.down
  have h30 : p786_30.Prime := MO239499.linkN h31 _ _ l786_30.down
  have h29 : p786_29.Prime := MO239499.linkN h30 _ _ l786_29.down
  have h28 : p786_28.Prime := MO239499.linkN h29 _ _ l786_28.down
  have h27 : p786_27.Prime := MO239499.linkN h28 _ _ l786_27.down
  have h26 : p786_26.Prime := MO239499.linkN h27 _ _ l786_26.down
  have h25 : p786_25.Prime := MO239499.linkN h26 _ _ l786_25.down
  have h24 : p786_24.Prime := MO239499.linkN h25 _ _ l786_24.down
  have h23 : p786_23.Prime := MO239499.linkN h24 _ _ l786_23.down
  have h22 : p786_22.Prime := MO239499.linkN h23 _ _ l786_22.down
  have h21 : p786_21.Prime := MO239499.linkN h22 _ _ l786_21.down
  have h20 : p786_20.Prime := MO239499.linkN h21 _ _ l786_20.down
  have h19 : p786_19.Prime := MO239499.linkN h20 _ _ l786_19.down
  have h18 : p786_18.Prime := MO239499.linkN h19 _ _ l786_18.down
  have h17 : p786_17.Prime := MO239499.linkN h18 _ _ l786_17.down
  have h16 : p786_16.Prime := MO239499.linkN h17 _ _ l786_16.down
  have h15 : p786_15.Prime := MO239499.linkN h16 _ _ l786_15.down
  have h14 : p786_14.Prime := MO239499.linkN h15 _ _ l786_14.down
  have h13 : p786_13.Prime := MO239499.linkN h14 _ _ l786_13.down
  have h12 : p786_12.Prime := MO239499.linkN h13 _ _ l786_12.down
  have h11 : p786_11.Prime := MO239499.linkN h12 _ _ l786_11.down
  have h10 : p786_10.Prime := MO239499.linkN h11 _ _ l786_10.down
  have h9 : p786_9.Prime := MO239499.linkN h10 _ _ l786_9.down
  have h8 : p786_8.Prime := MO239499.linkN h9 _ _ l786_8.down
  have h7 : p786_7.Prime := MO239499.linkN h8 _ _ l786_7.down
  have h6 : p786_6.Prime := MO239499.linkN h7 _ _ l786_6.down
  have h5 : p786_5.Prime := MO239499.linkN h6 _ _ l786_5.down
  have h4 : p786_4.Prime := MO239499.linkN h5 _ _ l786_4.down
  have h3 : p786_3.Prime := MO239499.linkN h4 _ _ l786_3.down
  have h2 : p786_2.Prime := MO239499.linkN h3 _ _ l786_2.down
  have h1 : p786_1.Prime := MO239499.linkN h2 _ _ l786_1.down
  have h0 : p786_0.Prime := MO239499.linkN h1 _ _ l786_0.down
  exact h0

set_option maxHeartbeats 0 in
def comp786_3 : PLift (compOK (Nv 786 3) 431 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def comp786_7 : PLift (compOK (Nv 786 7) 3 = true) := ⟨by decide +kernel⟩

abbrev p820_0 : ℕ := qv 820 71 4
abbrev p820_1 : ℕ := 24538711173245693569409481798575536480521228537885265068692523548356163225811132519291789461974139178335775526649781533277424454526669317473603131498109280007753250397059951796328425647974508951968319992150915138775607542177859785430062204839193181068086231614517928655448120461325965774663892695541486272842400171752756747351049663649471885224405113279623921733763398418256518207075228112969320479000922636089299497037554682925261463263513349725930461971226465612159591443240724994523849263167968096633027842097992159474810102289753263468863500472270834975297559686236739030523620647679269352510780472691286299200775553860843608295500320193112135249397429202688899236722476139000573339936329162978628268074912491290506270337161571254732271852675656280636699470690787265300354033346275516343831488355898890521
abbrev p820_2 : ℕ := 76754916402040569384932404995607300935683233094853602740185488929689948255312865882989876343915405624593174681010849135076391659822353906191767135128823768605614777845799307310263625804694166083348908517748310222383176931461953498363937888900104645816540095923939416552350181356674764671709842703629764132429525367940818779298986342989676283605021865779825250875115280043293588356513523356928266609048955375644875253657348093633673305270508588326607168043590858813378998207426543911667147858877341193635478233040908103027562705529933740905591751509927432277207322905297529740329954648620093061596120749433826300452676264973369359307919941719286111174368252586756311404021166817084403467006859560037708876919489048443650845117011634779306385107783233761819837449158140292631968084220775532799655569
abbrev p820_3 : ℕ := 356808567567332503890300321784952113433456871040404258435216095784221636267127159408871463704649215002599699599961395251630720640860746885829107123875124464082825206229576666803199575266919717921398459593831194188990312198525153845366858779464408469633254856548246551638659281185403840573015997181851990970404540831713652234922376830969313581873167229121291740721350702492211604304522808880284668645186260415493920756646756135471413564934147381461988667175675227106564736879525344753103691204304666247627253142972377544863104020468662407135556370055695622537649476258227056522930064570760611854396122298561265672637612249199637639222325781542308113722828263648877343260174055680363433020851678150555762440537394416018962168737279526061592376933003625668675623191185151294029533056681394171
abbrev p820_4 : ℕ := 3136458715928106911570422945101038150509122492417307476343130641931450675683533755577330529333177855171599103793973894941942189558870578957947424934774991697015431353312466019035876293101080205616338232788692645018929816634009596233676393611157811647043464508475457321301631466275074589414864896936610409886111221639633950221685613196168416094938305341536789978648138886142175435286651100966922398307585319320007891895930821120543091196481753574842084764022135924462074352680897916190476815614943302742388839173840881861405683404491514365406508366078270334030697950706183813887564806553739407329941717528511636455108775464323100813730014621131856799470616336589891873619323080663227046677530540982958624723811625803646422014799486294639368128463119237572353879908085344478213
abbrev p820_5 : ℕ := 41916384532614728701881878272338528501052440800382076426463347718627066278118764147977074311377365572284082715513725462412556456422023906063186749293131196237040473330590188070063131083715760617263584790571067586022232241791875138707567342250083398770243068920007380191446830035864669989634035407751802621497650289499178606493483314687722270763954157948629859104824039135478990332055183715601104319482603835260527222421182462348904982932020780551691216989130816530879866299159920253354697925551598222319165959812249267587532847929355152884156008266451801765451766381408145966713987285744947452960096856584573348678892493346013638854198545508971110656072808503786756642715425783151367390535125041173664822718698054272019348234742968390865481702384135156685846323
abbrev p820_6 : ℕ := 1709208836059470946973659695562447877317659591176054904688845280856656053792804007623968465939908851687902973623952936203193383177407199573019228353405949287128321983454727588066635334600606814021858588551711516853968627840025911863583557030522097375658728853852460869175316750234207496833451588590234626334298962883122056294153272279074358741194252760481096489443177162196174986394157345668903318995047779490271230090553513454393603975150206414578506501428005922299296105143185731497011492352353794391616910470113366907987761282322349180475462272682380729987507970839273319547634696429825770392829041619986225596149668285407108932283050833011801037363332818311395358709640339395224662254810557411401820880830620707508248020884430407997507880620507832223
abbrev p820_7 : ℕ := 15847137257634910871659061114471590614501368409509483985024896907512387384965175860628694425344059224223992857364939699258208937633578100180047733583722271242474428714718954792191768048143884568515971188915883370920195703901738539011121838660084718287890602783827147948888487893433907217340264691720763113172182937278612745643759014603493164415463699381407585015605781432615478538093853850909244941318684494420079679791950830901774972767812804598218326459207890562533910391744207508113357410448692019309910790333677720729372918908001279927090840290378924876218014295557206824784728924850636830312570412728342770159218374106178029368554763146562392517951768456523129605344356054590554605588644287133811334481050206071826355083118459271663088335453529
abbrev p820_8 : ℕ := 7750242211988543645736284295256675026948018714229708785239355507193322234040506052946257118474466640171207543186643748830264434992614225549827524044138032658854590299892677555250267051727117038802212905049416534091671705919681512167448109802421015552137302753142299586491938239919396231352172363131312875439756748711130647031663387307990678669956932844567876517368462422686895387880780896027360022132931121505303164749176643750710909353447949966601936674783303541158858295358398052854438245679754726904918369474068880726285666155784261791928030704125705082877817880372570202610553558552037331729113894222500934378209021016192375539618342164805647205684473943061206158641689967118603492363729092988567060093642292126170788757179089388314492353
abbrev p820_9 : ℕ := 357976583361816165282127280872029552337314051933055825840594979846829502205673184440588462407986219613845871945377450317877298551565827435243277764669617910029975799035561730397480922694488433460694981555907179804392198880003834081522712489416712583427465773427835532415555412213265494612612981828474996075165205741220736094303241823101792491959434503456532233320395335829904049202081725898132810522601844222223724309424533276037565437957661060856395542790244638127637946539706869221455853522375938164529983360933298921179147329820718087839220383464860387237704922210086962182879160056233150474661635981832179569666656130495089507001577319535772104489497867608348850096882415821144508170708299163734749729439980105699360560307
abbrev p820_10 : ℕ := 3892826979292896379674713248135339528233694207497507838802442200209111792401674508368912573218058457272296830568057703711230111045975634912060699065547509841775330031487871967610005901547319792304040774656986665699473660584221428059795912149206296172464231208027964205567274323204783647019432586925281063911407444063819744821584221308660393788027518034934777108262118471316532173617091798930600388812315917001993889781191168126655261116930899934011667512941838168065986353494630642283526060577034474789167138078925181454083824146245143849874817183290530763263320689228477531500373688916434829652259512755845561845560378503741125272225765356292234727767618712355213017211770342233181235893406258094309845051650555200603171
abbrev p820_11 : ℕ := 383107957748879809911012022490912360795571148998568737698748349963832912918459359069343072208678321004440652388765808452711215689755416550829128322471325818349851759978984236906640602331930441366262586655896698298174766393750765710608784554169958053367315529101013057947606021999459903065896821795956442180164786074397865222152000717615621424348810809956257593694777359858146408229603859494608514499726707069498822071648679244669857178686179126892507794087805096857037275104285621997157687216625073011770341770224637189811628363738673626233743065749277801554890713209936057169978593188831389754175790967880614007125115659028621714233050010544532764389284190231748956969213272190613841728972845093127
abbrev p820_12 : ℕ := 997196553089995210409079017897399327916423465253897829688166768519939385760660512693996569904286531240003259858572844990593635071008541590195162024731121252391040149873066977905541867412653907274522916448837664922302449064254892071811196569803501056437173572890698642444671244320990936829644108426816357172104028200991358908213492764203759710422871203588519483046930125854380664839284799585198137064920826908552768874501761241231528872591739798887598779822612226517222169062664378885696795256405907577023213657302959368703213877736782766660832336346474084064518255187142849739662399432901764319131827356885887898299187040451370245448004718525684666227268436652876351455125557814693086626210483
abbrev p820_13 : ℕ := 251183010853903075669793203500604364714464348930452853825734702397969618579511464154659085618208194267003340014753865236925348884385023070578126454592221977932251926920168004510212057282784359514993177946810494942645453164799720924889470168716247117490471932718060111447020464564481344289582898848064573594988420201761047583932869713905229146202223932056093424722637314517694106736199983838982926936669006122585830971827980950577890336470950329085193128468267931538139733828503038565863508598603935834539371797597165950019997983493879481744068884771877393979432698203912603230769726514687661349114870814034149889396101600774856211416737184149481002153996553312768939449283502279200259902603
abbrev p820_14 : ℕ := 377422287015223612194114965854743971059024589109957936840074474971598506646269974088536213871662546954334980032925407066837242046959503763572995120705439553858004643423015547858544263395933710686641646318141012964106973194205443885823293939340333730288345026816059646670439584240449228603333635606712686008030125307070993900001239747940068562514752841963226174917945349690691102373793502820630146607013492172769089621686122495623147157282003522861744089348563334762447140148076560165506121395732006605684010639896258705000137215909828595299020519439688340341897357366125424491983003970727551488255141668731135435529675527005354352906322121530744644179171765148007120429209758821
abbrev p820_15 : ℕ := 4299539535744631229390242089479525803363781925855070406954891675962117604899977803981352832446762841872638276833160400057269606698632251461196015023638832139700635106367340555866013154696917856322426445711875671176496249593301634199294148652190852629434614054711766408560745599574049796679145139414506398183798167188225538201029649839361410065338170781992115460453163597778988888515441661274463975977864519284369164518949048849272051276660908904611476905648055183589345523114332476152033723461071601125474312158196757925256413680979207745679517141625302999392497693314086470938732301951006111016427149903358983570658135715891902613156952538560027119303797977724001017289
abbrev p820_16 : ℕ := 42019063544992822867255659839041046395902494953876313541673363105505759978970627469284875195930770771877498022451734491341296250888920469863457903919081765744283296663425145484047801960490847396571474900472423010949293391146302993414032550974176549545651947151002298079863231565055755585813141250374365305209288304305456623006742754783510033737835234354788521384954747075773428088154602055253752894266726826877107635375630487465606587731953866013477289966134904053155783981024385329274189674065531921844849944690883518370360506131185356386400519103235916268219738561653055273716647273098406829304337968914052523626798452497110331894229742810018622476533
abbrev p820_17 : ℕ := 3770700008731986014492791843170286557321657401245235028311023559084621090723530796176020622962424018765502735792913806577829646219473583613834999494894778162418094360907825230784656235541877531333325525362172081523407624449660050275781853455477689086152928415186653948456696917261323928797739723435028113915073602720751311193261153253075176660327315012184001406493344462391096631478241985641358070778554974886438349583048742778033112754814470109458897582723664374050771485917052083521366817126803469258395066949964606417728672261488935977415390940162008885907248416409977345600360406323491989335169747340742727455901625164795500852581534459
abbrev p820_18 : ℕ := 114737666577644880361377634631880976879132724377443051107585881410235190138167168859742849483469971770880895462744571196335389534903351076068671678088513892614769790573548265334764116613043548992970659826277028306710405288539406211884128794784825377739369022657994690585548524903536642569924313758805085234857505715108243826534683464145471282931827492087943688469844190579408099780906016823023269633522913673819387130375824129117048996750303944812023019846128632658561219827694806858788427680981674460227526566270626477394093366540972212254083217170854576657968396230779953420872109472083307840380104649374958975454453894966940993
abbrev p820_19 : ℕ := 963777123709742800179568539537009465595402976710987409555530293240110794944705324315353628588575991355572410438845621136794536202464099756981702461894278812387818484448116466482688925771050390533142879683133375108865227119188628407258536705458424004530609178143592529068026248664734502897306289448173752497753092945851422094096551148408401940173683337509321666962524595266083645701134876491529220965019034053999934125511546904103038362617537123469331317581979247312469093629128234770071637232772865201039643887894007169363266133870789439601522034257138355310545653353246467010311929002122189914385919922424001460059859939893
abbrev p820_20 : ℕ := 296073577364492839968646511125162162484855815471058851254003922403885881740376826827855242580112990765821429710234176181043202968486903210856135599630060080469107764993708698806798820831458505732685444633287480285454523687201256334828700716108295407121774328247947969408460382816259564417058552115341388640230993720188244725893327084114924636200805528402455843496878282396448681000288326722726500256367433325313764293083231615565296577176124443189234609885130941644973652326919780922837426157773226701991480987151241589090084812402260672414831535897415710031938598172946660655193240257991468311272446275817511207
abbrev p820_21 : ℕ := 603001175895097433744697578666318049867323453097879534122207581270643343666755248121904771038926661437518186782554330307623631300380658270582760895376904440873946568215292665594294950776901233671457117379404236833919600177599300070934217344416080258903817369140423562950021146265294428547980757872385720245409017529931348544786909310286673821065576062936532122037073549139551604215881822256862116686317647955508974642841405104270191901312295673452622462201351352451445443719603752714807587402662170464376709793503968850935880910903611628573215386451950331064303003844812234110751128140830430635537232172438909
abbrev p820_22 : ℕ := 164934676120103236801066077315732508169399193954562235810231832951488879558740494562884237155067467570437140804856217261385019502292302590421980551251888523214974444260200400873713060934600993892630502565482559309058971602187992360758812183921247335586383306657665088334250860575846397305246377973847297646909831432790022563794988785347876155192158590596738499427374570589467763738311642296486265015644961386149477023158425818329276247957820655910478014130356666818326613423886643340116036104198754304158059206564191467918918513884938073267539149797817547963215990376639730065524947609363637156430426266809
abbrev p820_23 : ℕ := 33192496353940601505335759823734891818914375518498508424720661647883116049442295045795458706784610607580172167202729958912549318387232649885134749755614223529311917557473513644744514968117752016765931929536129109386223200719655297408613983182096188814605513275246619984413645823755799125030590038880244903581129507710517871964955652871846445228830730189814038212254579204296889728670454203160228328631685411066370912394974625164669432840265135813185963274907550106545772907396819956296878443806293771065607690982229881651483214157072529548360753989918885960096465088147641289205482583269458544544977
abbrev p820_24 : ℕ := 65001118886781622272490203220896888873707517979219435076659247907808978937309275613773675854624270496294239965539131801765510909510976607790411635785358171585567111315049620861350869915729620414898671150282738711602430652840339761299168665476203994584506875177954586815524769308924593651226566477455427611299699466284996190755527018582237960907477135667784025187244646346998292306740333813569394215708849138091623558299735817051904244703580396950197667051589840322636431305344680029578822936482706143567811000686932018502977949573255724678495894049007834619143746134461033710226399224337859039
abbrev p820_25 : ℕ := 1475648711474632246353396483419477230919297831664532057835171707051732671200101783603088467842443016278670604931414209111023242802634127802261805744033767031303130580448710000078012883799758886578926089754353100405341431010721805003468963141350650471911046638954546016590788492169399640101887000274217695752644407438202924159878446337364789879685525691243720946062289198893380854675289530066816191723515482470512062927208353432537485092527336897106522159723148616194771177925438687999125884905664132829388351738020619277725118006954756257110386805025048475809166527496101486513
abbrev p820_26 : ℕ := 24594145191243870772556608056991287181988297194408867630586195117528877853335029726718141130707383604644510082190236818517054046710568796704363429067229450521718843007478500001300214729995981442982101495905885006755690516845363416724482719022510841198517443982575766943179808202823327335044465006951872734174430002829915856605629338703674006132556582096714664875575869416312588554399223639004798132141703008074497801107341942870714635095999437989592353314101478626003316272536467970677077470236604078190033784803232850746141113528957613173598155635670701567340036439332161239
abbrev p820_27 : ℕ := 166289014139579924087603840818061441392753868792487272688209568069836902321399795312495883236696305643302975538811607968337079423330417827615709459548542599876395152180382014883706658079756466822056129113630054136279178612882781722275069094134623672741835321045137031394048737003538386306586407889660105592289442242840369105622230613856696296746730328513606188594428083039849282566810274489908866864847272702538631205984865343167508112922519609725790535012540182860176739467629596194069382695112069793002732962345463117944527126437557335708968928774038423437528049173551
abbrev p820_28 : ℕ := 835754349666705351570043843504210660280829645141380317270845496711279860817753741606030056087326477067880816706523464334933285049024039685422738176304154547372181571774121067632009413898301128967914201216322819669649655483784903560794855669708765563814868458301297684532836090489851628416099080607982544314211349330696175302265891166218350240149430297444896065495943306270916652504516585812535859795950059183827760265103295239192574194848280349951095725902678921217625886251732982419485397683812935050350410496596073928876264647677493305583439569554207397606083
abbrev p820_29 : ℕ := 43520576268623030795694354279559764142920133200722170527433077689944513744658765131544198141777477682268943352804802018726288897482252845833697231481090299837227985278541750251358825031181614805089977703017175875309688647048786718823123074961167067309818464725021047265616871496881076635330326416963536296212642506807746594906084803941193416455359968801998221110325663748401732675697397461155466846505712477887478798847211822798102349155957517300934207686602996565246574757189535106697230812564828428342286922648161588054210843011743235095914353838956847
abbrev p820_30 : ℕ := 145308125585302046654523719040642395454600762449292185771484788782710197197105358670492990325593494389839889069148346626028193367904610771892943423955634797493848602118254407925087124143303549529974262749295086713227605978157515424295437540398611662381302753651084743233197109877546094023049597403561262809612773260576824363923129220450525972791952289055398363979413304731915882867267356405887429978973735345721085167084727375898717238423940033959213648992761248439263965096176385742956578706849967054204322691992325429412333384251553543052607529
abbrev p820_31 : ℕ := 80997850028601776317461575959598083077923856008871182204182605355446671341896450447086975252472507169458596366225011853124927988752321291332921831655079324380127405251227345875164641398189341672732423545993894689652683447512702111238537791216297765676484221809385451284169365020442823474132719942760583405459404454774224366624062588639454081318999733467052298776195947252639423603662948033962462475993651710784381010823188455167334280009329155627070037041155872928331873247554341195976540062564402367742090611
abbrev p820_32 : ℕ := 6350318780878580188198593328606024647459096528329650437574901426159591936128351553627827967334719358917389576258637058302533125089075308421428589860291562092369553680679650446549490618454391522403677990223826402816104253585709004517365666370556628819128124580980690490367029552687833667970317646617179270756139848033889534836696373286642497343133072975305911306583589223550799722459414168764154845447939236491901399212445746895072946075928326556105072428307321781796717893047377910569839134029
abbrev p820_33 : ℕ := 407181055276867627351895539680881273019985721058664434800787302831484168160819052861555450199718331987826062797159894942464558277160149505622284718652435714460091474606844776879476842753120791371713724295827027066184903983878042925588522864925500386513379837355859568402195935502172466774668641094030809261401935653282402435040994915070398296442628424327188808856211020217789617838904355112819519611641075321161596800604724423474533110341764384467829646009071181013149069638200618712571
abbrev p820_34 : ℕ := 8611288530599644621009952565309167292721875470633837951063702492308164539973990191325217199046089541854275648315281889464692500354758388014209574660785028818213923370576161741773377993281346996227483606537637531212982144418094380185632343846894310031629365321677910193273142139717040810978774575795324527738369560180344623140286916398313577077588324368379388191897831614431176654603196630142687076093794190638672100377036347101759568883368372655644505373045123477188688258549
abbrev p820_35 : ℕ := 1340376838671984092996396399129892078098480615328291502669721805603176535299401013012195946386425515128002500466225984144623931961189738454593018298120115410535049947727858255388314595761952784115421958864158974980416015685213665530858040990666764364540833631089665915422351607269068431869072890212175345152769084023754603749259290178506845701751276035602905387748409150960134031450433682938162234043322754947162792062817851879167508317812719497343192140924590206589587
abbrev p820_36 : ℕ := 851573595090205904063784243411621396504752614566894220247599622365423465882719830376236306471680759293521283650715364767867809378138334469245882019136032662347553969331549082203503555121952213542199465606200111169260492811444514314395365792747869801157517143176768581904091674762971233179656159201548035672364059125332921576620056275405005707403242962767743603294846162442852470433268232366435653726848906066699591278470146350869934587692535501152826808015745493611
abbrev p820_37 : ℕ := 5360554010733727455782756041142491578943379347589233064227399777715327802236206126744462029924091479529393498466862120405363168797379854631480555193704348148711553281411033986327327925787288355918280551418438395943718082942771235365092604064151725906919308210265579609457286963366847693369526808500625779321857107832616877377338649543211584299990404556284985529305005986033258109536435002996296781659867954115193244603130349354952762909936407775951651832863
abbrev p820_38 : ℕ := 125525272738314663358045894348487700402125938282633773145308722035059420993875845732655851735226077848099898294453216212998942858544028628968748214639153968155926769975412093323811756226341771114324904965843522877911752651945429873694020323492649192654209007204153416779004085598902819740752949350253013356530085028501940916950795643353930823504258818078117481312161925913825863142660974040142319871249582084612388419445870276786134536188709798997661
abbrev p820_39 : ℕ := 159530062805733618554689232361799416913804945176723433292124896466211118079156536407033480251773004366939187811628755144601652752698156977709365788694015545846351716446223258134791338850320738436494279635917059643222484573746485250626952096082463368590278986536090747338284673823193303289576267641210188277928550439367481415228468507659569548734052380214505838396799916601299840235182009277174944356658954276441063653657893936415054962625053821
abbrev p820_40 : ℕ := 297630714189801527154270955898879509167546539508812375545009135198155071043202493296704254201069037998020872782889468553361292449063725704681652590847043928817820366504147869654461453078956601560623656037158693364221053309332090455992693298854594516856712105525515534640253479592126154015687380500423715257650431760240982359362696246428721282047748470669409636406513102920644542422783916504259215215366800345610118032165645084025610934064563
abbrev p820_41 : ℕ := 2285254240915695710963944894058040090247651020202193889875333331083482594449922882183323693265046093987345552139684631923124126961679375082703299435051409011793413583362514931176256305484155256033895463891716140781582820762425236606966744604295523517910698605349116053482043948027414454372392865207130171093507783839172889486924414639427848193499969694418312664258177488645682989761244806128516291882940977952833532123812081
abbrev p820_42 : ℕ := 1019424482313479772083402483438839196551708546092130902429761367854098347993276178988961047332060065657317252595859555510376295888858672538354545910097834866048966011924968827800274410813372709757921002825667226773545920638443756239388430211138563404382665016736577271815398721897982319921110373832094294495751299140374699080209336728036027966507798333625999371952423476966612346241843498934603090331430298873227
abbrev p820_43 : ℕ := 86201968739512918322628317557825063127998354988341865586822371710984132250403871045912484976497553328032914983583591705595830871711370923250003882132406127688902926765175784525644715949042170620490529581065248843188029384181346949762135162293683308462078775197878069037594870037690333343677829443609415086933226837543428340241396457300571686176700193714760409755763819845049665936123328358613815646133400353
abbrev p820_44 : ℕ := 2380391871470857442929566905538737842550403922518464062283501723645580565157400260708052791591829260324559708904704311978516401124959957400519120188940425279849899748721846696921199560566560384150313662805158539914132171939671943123769916639791134666704699451562189632874585506275798913147696620618057847626099158107541434067754645995384779162048994703420114986258894954018787383036314719495171912353
abbrev p820_45 : ℕ := 1321831885927394200295401285152573062252699270845668804729547587912660490150864080694021190025826597723136084570377799533612538857103486507606012450350852652141070523515764246736056725332214061615164575519210806001955623810299513598847180748456595917181976990417831535266751116602751303785789145741186132484806357493034759874732624173798474233222930899312661711116491600073835133111818648909827
abbrev p820_46 : ℕ := 299558622943390475230681336471788869999718313552429302255594820544106591768691319289605987240287714661943037540793107637368881213121453504002489925770350886479475012847433580951502092509555028183338194094124933162119371571595958423664639041665064854509086145192974568563935199072315207206513008350747557995624595330533773642863443987974026703013487877377227969467024259367753701412461
abbrev p820_47 : ℕ := 3201063179136581317099307686993705814868896898602932983406038143180194075004124441717268516260726775712293127998652756518198401529010024921971748636462753001784988962686771460664816865982689643410180107408739199086282407687296104389942764582336892306365980183758518225718954966265185420135914436689168188857590817574719403271765054842607385550245536616390706241232200831237
abbrev p820_48 : ℕ := 1349520733194174248355526006321123867988573734655536670913169537597046405988248078295644399772650411345823409780207738835665430661471342715839691667985983558931276965719549519673194294259576243499070204970612956030173520418779235722575330376110602216201227261432680576321511309564939634916179176892646984426555965522113942928931530740461725255250565575615100982308770823
abbrev p820_49 : ℕ := 13989697159461576600731972124720749199131740862969858477199096215958222763357994502177233850427681599741447467318528194146150982299008768694723386649717980281933881599011055614145676769420456169455262693370463895382410049210891116317332845940850679608799959392447522183846311595110824215218745126547166512476707580839061761313925175529453813462653566041641779
abbrev p820_50 : ℕ := 430992419559148261697606896666352401976192032166158367332072867822429828998222680093872546110569096365596924863163974727898212799920416210740550861201508422385222881633673948382557737146249974677317881355702541345877675941055506733853382554982015887862566416695328121457742714867973234707063252935304920449835923745060573669035742921997754881956692483
abbrev p820_51 : ℕ := 8645612315884300449291025188388445607433993945280102050752700403651477984357839964973070672816374723989426989692563333291171948404654193712072994748380341866466527885773082753490158835437072258016868418051373145621371134799318281741212580761209774027927252669275917154654096048770816583305100468980711538465315312538889859846803815915662927088899
abbrev p820_52 : ℕ := 1266385281365797634289003250093517739480590881101523663505595489036396365073654601578009473094532697230031784047541135680558363615739591872282553793522827283794716256887810566824920636105076741188876701418416235051433433272008146779245115039273144604535993031745481558402236730343114384305231645287941745770160844171309521009051167881267707913
abbrev p820_53 : ℕ := 5307260095449054278085461325361031420994423381518094534966005413947635622611580422644485782123455409082389855178221871441027688666266691990224058259451950898584671543973333534841439982264628983780770664045411364871651356020048621933648585655287399022253400209491535922921092725808366016894923400961898914102110969918792218890006078193
abbrev p820_54 : ℕ := 48884790126022679507518001925200132420094717210341805555341666270836578883102219924420478448500781133205340688507574556172076985574714848976465249949635962429846798208875945202414109024593108630806186289794496544666890205162834610469554858279385338164962422899213385080951263754656428216928866598417364773920885792381035761
abbrev p820_55 : ℕ := 1182765338384451887377232651968357378656116128300205094105644954180106599367439550942381408530810287931557421426775866056139919851439975632202005973513028449617742309628033231536055169639260962811402828397458195723976907603735259569945858218677918061893916921097680917528023934997969294517008786047002868471593
abbrev p820_56 : ℕ := 11131385237254264621685875036171073160379428057975672618753422937086316873252454481599749739125785025942849008769242539702977929052185550159540783713830204537732946362615444327737303409890450746292441615423703262643952552938581091629722941518369800120317813837624337662430305096235019326579532867007328297
abbrev p820_57 : ℕ := 151414030719887825852171197481425852802884002372557666972885776014836449535598905890672716599912331408687919633632478184605215055120798008466324289386618347194604787824388364943360636486597280085426512694678963889497832470596347190159076991118797827700926636649690769348300150757774532589
abbrev p820_58 : ℕ := 130910052406219986556586264487552754452768682903821463241090974365246486718474990108349724890559963649238581857708854270198669503779555379025614384069228117425669870205997872575449129703004162207490354649576717600476176847224944950363611722910124731626333206604095855894689303
abbrev p820_59 : ℕ := 20738337823319759117369703771482136213132662085438790995641160580547520845019203288912720463058329921973216466862372687662582183219609480559153596494091258856238663778544947714660575029333853132069059836696481940580100025702953763180993173366885453984490432661602674277
abbrev p820_60 : ℕ := 96937893579799004382619467385636025933998842783176116564381746236711675869976652379078277927882215118142625492930349309477715845061595732397072035514801066086542532254359271736777605687614578032935088557509948217518670208744177608073381033066932084227
abbrev p820_61 : ℕ := 193406186996492513323175080863735745082919060824630304363770613126941622755104501416346294253118334310297465191087028491903824153245023182425551466615626710663926902069929723793204396115665446027502399630798618008210547394961971848712550881
abbrev p820_62 : ℕ := 960052493300527361230437086992200621050310035029809529744584162824857956749941861307812561352144284733546948043364598583213102315943475455170186882880360692151618332837227123953181329529047890202689745724401298712481698347
abbrev p820_63 : ℕ := 26470921703163534320517158558981421759268802154041483360991370599896741630735769566923459827646123401438092365243695024373459859884002822080156486561734371329368128950438300235121779963618673881611576134110976387
abbrev p820_64 : ℕ := 4141258088730215006338729436636642953577722489681083129066234449295485236347898868417312238367666364430240908319799488493251281859229196880035650149305803002080907276107193860374743774929009439324856873065617
abbrev p820_65 : ℕ := 3126170783600551217267234047111724691353523763561238287993175991491893814418022492543966973523486821344386979704692350403171256288184259336170115873730716047697732864679161978977470224396706101
abbrev p820_66 : ℕ := 11333603754927953912134986298968058850664619414218467205687641371566716326546031429498508773633351272362162619468249062888453043588710397419713645903921722208018431697196772919456520941
abbrev p820_67 : ℕ := 15399851552045775372519503252728482429708979255139998642699853548958607839730654638589587303066343211503798850581549804409987511374190897279676365857019515021734479740359952453
abbrev p820_68 : ℕ := 4377300677989519212134990219972417745665287686687988299049790725763052679255219168040391559128185569534074315628885387683773249756129195483143171282178580935218244150023
abbrev p820_69 : ℕ := 180695380355538543636588025744023401322777381819769432376378045634854683105069087474347689870499302793473091431167650513712100573314564273091291452213194859
abbrev p820_70 : ℕ := 16623105138863839547570253112245295349880450583200670053964196359939507931095372435785239863339983502924981517895388943519895313833350092254529077391
abbrev p820_71 : ℕ := 1059739065935067313856110818070626342428415348734420222799705187463519013430363624979627407310807468193362912435814107293380967832071651865021
abbrev p820_72 : ℕ := 20910616495831247538695119041202110764336358037142654354641700362198286103302200035145524437882143001549713061342212868194594862341291
abbrev p820_73 : ℕ := 5108245589755923185090808523758868447591213313644440812416964734051003536769996650289961585317683729763752860200481008100903
abbrev p820_74 : ℕ := 105568438244108522466124008509524436794064919270158733826919170936049263984305137180191010448781568818030526766659912599
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_0 : PLift (MO239499.linkOKN p820_0 p820_1 163663540725228547726001115723346370824306473649260200586486807817686162020723397045028419755301925085598099421280098471916167406093827594794989785796669829631526436185935292059415170929627874655920299336041434856501203786353092222318205021431969084615222881158804226401530285960530136191644843479217793875504854560636934811850539307412082093838316631760081977612544982539795061017123134643084814181500987665972821172460794168758432936546917261415072803966120661264614277606804336352493908941750645062425290330456567362756297809853265898298338638855899689584720723412151094404501353950518180918428987224436571557289763143503124725978877107919391484923600559220651045984943060034784910806657930573448535644069328310090067623889966103709971946916164931479062043201739688439989277313042230837574892820816999243500299767253 614748333637695286978229933799037595984849932872333247507755516819116111996874202639121023801379581924432433043241557080238151664009277335804468826406263622869087148266259311005386756321854138199306615478253434911072137575782330353007886354039062526242037965515233444038742570235513076624796244728876719262490474933430718316417662837955673800103684438681856533144696526426359139913877286342870270221300080069385117556979029746139952244441780008226281519559745794464817928624536442858237219498957378322060135003101082640429557900839544635694561668695522306817747951487960976925063357835807816925808278781313264180592573639773643319064769447156165703157464669019453571742816142961950197557459323074887165379780873062171656096462949189447792987108676731243789587075305428615017372653112632425601759567474149028004660952117 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_1 : PLift (MO239499.linkOKN p820_1 p820_2 6728943843703076052002756913341691076735375205392650970496751940285534229589284624191433801201714551515518444206511812735382713987612554969860678084705571344080165921633256323178715437726591328563229673754278398753145704001028807935695048093540577324751084467836394068453752249132552061446051616258943826987178038910803200829098157946977017418625313052854893214757532532219105197886265484795279168420765673347345387172093660706742065956293523999646653017565547380962650137092626122498337675269542487672194819533567671173892249192050074457675109745986049757588941893811244113281218960087665038335262724572063002259365427758936511118104417007935654365570945482284383018667520393064457313779135284477008155860298313859250069152655624632488759694959357038670166744461685019040310285438216315001571161362020835180 5344205040615793522310311022860785526053473983914391063563990883875431577452762726357584529185043920938164951815210581567233151899501027246258753331680487154228744105036967523220711875501723435240577651358101059308370356289930483446242991226249179943402671746107568157041581777464262049559117491625471709550811245366779872483739692457572011882786383808164591930629985300548549919920987969632288318821759332712266738732539092957225273718669781597726921131004596616198323324322590598720985816681258618752340404245812518780335232071892514864367634531849532036472324576142122150335021476974133671232486183789202395679708535414616798203544263443396946339690739693276629450074221400185362637216969071338052176651530077809085293651098069892730139497564393047317469780390434375474971095844191019004780315427775394606 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_2 : PLift (MO239499.linkOKN p820_2 p820_3 19056432321700362180466965318249197218613929645283635139856367364804496806538386578712419389619844017514725297340920833303872385269630732704460372066375005134673707625255531182587414264055002454066742878693671035672845128552243393680048338249680919677462471342593219691870188281517078626637894593052214671329625763758230381282765965868184284444571778697049645959548667708110849273548761517494751941319379703499004221952782657106571135725971300118841500805307130245048132923412912379279088664576686852359889621027005035940642284855387651859769767199545739165752770518739143294279471914648357193420739946171150738498982267909927251752903882091462233794460161366641083859333317843355127017085204899753452121967916777966201767141097262317720813585325275913905014533931648841614534732963626535148243561 70722292673472257427525245477435552730980080226046413231067785233822537253492065254917641417955684351335955802986629331301162969388598300046670629635925143325557524287432372747521121230346257288046636437352268976110963562880678657832430509206432679723792674534401112871401539067181982564812296452909525326576004575552687700849077938443340385826387796511071193023854681657864584263405296754535259043763867243463630102048480964985564976381848880130692378495767813457131235509209847715080219550863843274610182006128612936250932979731049904481135046140960001642959837844859412361133338631863056712980474595030303358818515569539920275388625436105041408081898961130678384801483175078815571832833693634754585337520120210782382164035822806985750948222328289895953821837941364207837261591389686346087907148 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_3 : PLift (MO239499.linkOKN p820_3 p820_4 111920704420440377571702997026731701333781463814483052000680185663761140558765626164919686213750990716127501289009027339809492738378591161604180631820942779291068618451715066138457620149119999380672035305904908594017821006771153828220557734693317303656191146489039821915275716728535921430740757833387871468859117345167860245757878508851952769619907233982389518345014049321219511893169216326934626599106973080706539306756281457236146313530323298470288229457736850379354943012381338725616574260404474927898327665243242631668731815018816164140744458617078434489791166560238083987950278934948716790041637720959221247661538864161401860786559083130006178621997393711707952748909287368046525003324607358665538426232200101919072859821071044379321494019824755275943123601172319228110150756931969111 322646448006853720266026273917178312937195311512515857630724187235522877963787615940086861490727837882543120876280983947404084164946959187410623231141950860391780595543476351409357996936160558502867127672358212068621254682006843502281881257567263651181372929225818246559169511131479307547992463325903313074727459666060593045910130583266013420042045444554920615850995161800389626601134471770868889434521042531397898960143010559590893484845546495760307196195683336220543639092314637880477687395424722768063947744946390871357898477064857341408377361428105536935772279689521873735792217425769182095808332152308979942654515693866578309285405473586994278102912257594299527342795889046195380622441618007689126215961624912716924472161858561180582324266789006692652877397391442105259316964259182438 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_4 : PLift (MO239499.linkOKN p820_4 p820_5 2462413635135806099414349273672582602310491254513097580748298179118633814341528776150078725969545300436464387951682751649350404188242153753383143789761053100362743297628626757537971617053562619984008739055732499509028973692666078533299144055325727124830856627895262556576368945346636025550739945247644094868559257552448075407271248478623474835464555546668872797649800681274542269775548112624952987416808244264773353364854504529601938959824137331880556787209259715030619627101006987567487633133361794674121683672092023052451346189523157972728630626310460565887412098752685155849234952220342026589504260159686953922002557406621802314574008539661817982459963219730165548249427198708860115698945297244547175319846496251276114644762188337030307248638345349281765306458741312666374 512508784731185470423789118997171728924446932039686474794084537437061734153685256441822332325269674971632969290170268252373595540206301652488408379813864768459614665516913218484700415214737034974544104521699221817794687247389122799810089649094789146140705196468086239695475036812075670318390532765753251839087583936558273121589479177588304835598487809064891327673000571669575267404156248265929815251828359828765643946786340789625407099172219518168052318357439437400510640154269470565215533775046936577691232721008695818696485280599463158624920788968445467351411780046651146253482049362495750584155805333856996408206578168477863213354025555731105007767297453526432460599080862205176280895198297919347831622484274143724846933971163720165627303781937622661477108882553277429205 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_5 : PLift (MO239499.linkOKN p820_5 p820_6 24077779836537742586211504831563575445519185160821753791285426691082433030144236441725816324446203742583655509092211913144372174627583964567277627524209769567081711863987676104314886939744385682965642091561992668675946787041226065969372894929117625210904497097300440044632551490665532971206669647564129898257975353258422172044855712790244643868277344505687076101492228677419303673886159914252812259844183829724288845924343621256742664656259840637362252426809139180400937529997430009643438058529845181218081759468487465254989131797936391407849256104273900225892769979129069569840972414320071016196115831357625170086150674323503085898004090284017376320601548773449391030258947844474356254090944130102320357745524342630252302514315742851709319458121627765310940689 8151009525890109692029817597465259123936203080450489347818426599004020030084985681206393859142395698339203203677008465328228715376240060367604807716416653088090666555718932283011832966185825066351097757698497924840632877697215446379037124654728706797925925805636491852499458581402972581481987273831252635214676572811303851250387871424093902886576264617216352644340556270753962988827096419746804841154865099424903227564834703000090771493575780068945140414447999722800635885159783657015394243210538199053666984465785881004763868379274730443924765606023671620526321235645170117406693806208616457760541602298888685893038196654248719163911139073278844613728325128262630591595536355961431580943370712681912061159638915025941481714802225723721656627453471401881587098 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_6 : PLift (MO239499.linkOKN p820_6 p820_7 1490349595722165857061635663843012938902164052926783209410941497650001994460949961102523561570230919356112769333482101306695672496246590117022871763891511289502097256548822313067713929341193459510041233998149152225725044240978883646899864608642802448978279184094334309007290391616035707627711123425401800777562724318513638442160136215876320647649206751070015137362339022251195869514185266283518527568746506262668462062685642093385248678383330419369837239714373447250171989345949896475320151194200131908415441412810395102459824618762540321213433903854048167630256235282146864476074817980913677051526056268210608439564002621071279375539464138819511653049225724124068541815954571552192238616318559419355814532733467397243665077822708405197663139084191849907 652161376876596551069279188472528997576979004272529441694667024480031726529112836482034051552878880854755130697697004906354759410609945590106108667514369023252059606605153926977653990125720780914388720052877305523151879195114265318375006905831265843391869444278151097622209923490191875649382915001992669496450594810631593811558149124531342552878867722843643456330262963404582417023213602414422867206638809068095215820511417536208755004622737243083631101315811388440988680144396669458682465508864930270993990599035893083641292286580693230245273018343405262610423812875186654603953764907582525701612969031103209792580814164273832733864614831969545227372892518840721771247359104830063044411283709040717891869576993797540081789499546595376197552167398474830 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_7 : PLift (MO239499.linkOKN p820_7 p820_8 5517049937873539335567536878355847993010720061479082050595603948791410687658377418151983160871390459042415815963264236928441256748562237847136699735555588231910736383740612846417020892829898096189005660797749949541904898360838979496709177339274322268996459120725324147882400947332417644028013642749614346170191541795913622244982854506240332239152698372592912955268642454015522359618802711878559524179976946436316775286491415237951523513666413924813312527883815075350240890680470844956818463620247922095906738484582555580360809280256176593749804311824827981642076908655399327687577271176870064083923235946078391926522938853359460455502790984156083985424731125882257204745654516522556458546079952471794540222082065280398516288404849513719299212040936 2051940520002665435208054887185027961146553414837456583202800232668348937837108096884308379560165398928876626901736994954312996334470077295684497053855214980415753452240925536871683104947515386452431525808660944838532884091463362936938162071215608906551487550674175596542239051306458466178337217512667265452440568108924630327315109202225212489013337792509624234663464773731484652225279267722693503455332109432051815026688784873863498977606422398841441373261681462669806704734643148243684347215498744231328970705082053720940387139041011635469057611365099723416400254232481838816095418408720714136455578455463029786807422117073674438281126546125705207861987276807707546132722674033469284272713912604869404128555215097494910262177288153384179095888043 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_8 : PLift (MO239499.linkOKN p820_8 p820_9 662220843850381839902711405831211581824996767920500487146026291992722147384057668386527328987387996044288943785303036190946797298197208278876660539488649167158352063610186688181091995757693712985239795088345536793757346186719507637419825717973324206851415522759063749929477394191267468878648275420030021675181453424736091840869540405992167669983395174285485367672716687676494197842820347409673640751415919376422536418509151824995541483680431025860226311846903163028874726811907661687381861308732214016477606696455076557954639773488219886035353222021299873100054093785071520076425163854354519427733909554678613112268586633476603288135514359508306383434708488052761804771965832941177537283955010189205408684334956184941353287833920254746762921 1630265381508061491526489042000513856275969206229962585646535224774479320260948360956147635236925891484379080744145974976993505725011426934040066360668622758071340327889670588918482095689428354098755464008573142564130964271518812139239322114756948248962328421075789143329472937467216246966878815331983221886514301887586898411491787777374838766259100104477083947499870459892971428841972771873851847377364104917806402375604993954802399004416994527114785225117911739741482874213066884788178755322681363507618116287969454446835085051822292123108122033611075495292461331892829745594510342428782839878491873371990451945278232221145951505246895904218756642354463081211743243842319658781704986283988164922550325153951944760608186526496358055380817946 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_9 : PLift (MO239499.linkOKN p820_9 p820_10 277258828235336757775488332549681250667960958355131387993519114009935554310879399956319772304245010842284121660058095754789869013652100849330825188072010903987485088109584367897181721431684495473107334044168534724127765852640407177519181262478822735229152849760996262664997956436892277953920851625794154463932395155831707861686659109957535086366458857993658848702547290614345258374671619382149558604948800955454883338895101918971304847457771696047013881469707517813296859683406773016123091887912093646375963271296303227563145899663337729027422480222111484773102419773351693609371360398158639564092155911401127188698043382502747081847728317077600764142084158549036121576214718935653261902801528030070825732071024588022205221439 184717666476994945692821389780333956471633327971108703385132345053021943172812928607996859337902211327468891391061876340361501382326638188372167815087498789690285348232343851427192261544730924286420804426486451374552722704242046764144782090196508788262278221251887764727450062171552524472236919046372760857847002087565952137331346600573219217219213542583489986501701662649244912640862208478896013499299239525295076196523221276832270514933617631566903983584646862519012952491047329831906861732071847610921690906231037179798170349444130359536943817666274469540812883417411229667553556496588548455128336604233399352373750126377455707803033789389440834513400217450356239900666215462029953680568361549304294987724997087405907079714 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_10 : PLift (MO239499.linkOKN p820_10 p820_11 3231625650644109235395916109811483149516147569160937347886504108568064475158574565589348581662445841393289796340854807976940563990755822264524153253854127139602609952358129326241082797921093807191327360024703581185110717196695283098184339319810830898709788619116846085485639058055999703314564035489489255700087634046245266467059778511339557070611069548216438903829774158670332268408118273152424535607749033610718333037107215695562667274243836508289856568221245191535758978863000478668798252280622742712631437030576310227184054773751951319750588699928661062518033109636068714976138931538400815162416682567299336132893920632851002451497547821489008648354501634491852752439287817904083297459801360416032409117903015621598886 663079736206917581392073646161420121498691875742317862237735248811141399594182083293247042716049357806828392832353452726760117613258902252205613574130216327490367315970608919292080844921416135330064618855874760635181229700361591148708146741362279096814094853195853312241514485578826189302704831860724192645541629232644737810936054050529750636954488095013658848718389115497299298136037610488151344034112987817072175435835387486008429419302732241633750529343132916445931225759731990190278876477430529132377635800447017012060214657193248500529924158870896748192391664121183825955176704585097513318819535727106769326590451776869324025864702179516500156282280242042021356475969025548164427350244337722306880153582146222376819 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_11 : PLift (MO239499.linkOKN p820_11 p820_12 39506177654751001379050492957794472412817047933990987940401260280162695474637740181500503770099301029832405991230074716733908554479003359520662323862089256229855578638837567474626760445731967655734682780278489894365519029449223232225481802135083503343462240024506574673671721411748930826793904273678198751879705889958027531458111506544125871027159050421426343419498214576260191378531746288891280338333339345267602458936114700525480694600805007112990413662575939422507281517061472686876491785427713298558912063300668151530476323361921163617493294696617725400173197078101048685464160812835159290587725081478439760912063339534551925117921681765293730705651228289143266458044313657817713277254700511575 54968260312728233461005910342705389797016076066052908461392839023004054049988586578447736306884346144688129013475331571404898547328757816792950604886216632694949182798869407076836958737804586085326811264997414054240000651351663761968616833977296611867943095925938042602200244913013453046789797104003163395967652470182215422409708639504942450363993709802000383264172142608387565152032571137885600004500259198658900477191323471191576457764364279662979306880200814191766416619526027835015485370789936472350341395743253119952664044877661407351533448878529503639157675181063086692526569255190367493753613940552371036589259415421850097739746032841937643828192643241248661982459166303960338589584136353595 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_12 : PLift (MO239499.linkOKN p820_12 p820_13 708491828588007348769775450556603409122282912018473626335385206463677099439481897064389359088977301986815037375291149371263344007347323090664941433766042060158637848340591463736682398718014158376504888642883828784673141545788352241145948959535229285625475520604666940956746952226831664838467691678336860505623708096163065851236001264514582192291901977799177837581467800873868520496422016119001985617899253087312845944859619710373122494052677391194903925699880163967067014874116795430301479405898336261370307607121064272891680950945084779908261827272944389396173047106222132388036782152730643711268424613951071989178671551585305113042576214616710180602296740136977703184808301297408873083350030 296301463531079155997519617504452969695642414883127629616779203824227208823849213431574856837594246795392414415329072833534404896535877551946997931399977619016932399706517839533401278766497621148511176396140517084545630610647558942146338718955531407820229715961473852954183292242487064678080107964603054837809177248597752688816396585323034067933126204948216788456398903645614256767099350532293092700514172384125453930785165656533590877040006180923946767291396873721933378971519336598013708666584480254774351360363645575678372239058635301639762950932374600870748773692373187276546688006484278878895220590278490522863919411577086427035671308707448352568497773483482317085826597368346892389696298 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_13 : PLift (MO239499.linkOKN p820_13 p820_14 33948730091886632791991380533132446987737127454973262631147643932756453349017803244922930743389960763932312716530609065296860515916614683677878479822726223708877465000736093661576077264994150910526626381716067364383571344455856646205865768021702072014389840082693319612809924816395517072418301376465501265370227440582967359633603824489841876588536387168854020912714517140549641064386298011436308030438262913520782219312077656171207452736122930812396663177678774594636784985015116242241753171901227764097700654915923299077256725557811369242126994210374725168344738475719826510543179558297626599905205362667164587511791580172200616124414817351931940838323674903780607033460352870793392619853 80844754429570267963686766780140289528933462174210061981642622485803248014966661986092008509644966605864378393999387610548095163822496544934080145022259202668468338824070127367709454113487562325376867290175824965251221755827184738806747887707608408567795919442187177932791106460464458039340659837790890869529697388150268482143320045944510938476623526099083448444847298114096803934873741509634427632063966863451302045579675028671774665580084817534704549279304535812845307263295343853973041684793059526499806503123949037506675418731984930614186715455110196056191206230447170351600009292337966824857230549836870064968696290313888217111035505133864238725470526141292554383208271637019342060340 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_14 : PLift (MO239499.linkOKN p820_14 p820_15 192505197493723054581757119846324136424501828070230014156267344757831371450485116907635732471786809932275203992802187156605173551100937104671009456278018681296353819240503404734024195382367463840706589264052982299441004475289130422598591670993039085032392374156882726222592237555832792862661130026490225747525157437891229803876363098829111015865732068172082606224352196212490517231046593997604460505960754861456211508948186677445586198490371872719910619560172570569556734647329849546659390340238393950813748705042961260023408184946699063939188149553703968140650654704599872012108357219413020543325707251419046848383361853002658153747506708693620242107531044399694261173723127948 170470683757108737613261151871021774563984168506599862697661493708158814533865487914324211230486749583686838798792914310335875454429535963576426303024942336662340733095306500667816508138767907413248911345548006385973627438902510156970274057076210326990047109573680029707861700081051110032990879744940667382173665519929211079934484027570829097305790659593978789566178935762854016290954037426508319301011923600114265206115451758763101468168869068571203306781115889438827662773273344344690241779234949843526127812269979330683739713870364315217937975765851714406236322740756750517967516655491339910931995951120803390844429915907038748909426176218007559191488284234854446416485054621 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_15 : PLift (MO239499.linkOKN p820_15 p820_16 913102627238469898813784108928833415979722074429758155203003577126764679297028691362731483418108186212222351587023103458491758802472963914363892509510132887650707179607923281367244599876632938132710279317579418219929232897711803892386528022890027652158719882093423211330282483378778483223886567655717023093740863701685100371582530722244299339600846202824649441200404548805146887374149217034388306962323017580295647464444027932658681883134538731056156434751865877098518087430131938333424532637891320037868207193962963364429370420474921883094132194420194732115374133063434225797370388289130004904649785026408710491252892106521224106228235308568694602446925608316475372766 3666009966214833456516065091380091180802368951141344757139685763870120785213709779940408151279532119142054813850772936251295171861066917422841077705835671588757186237491884049457358035508107114725454218595812887785361884302669078193796844584299113858073078077198273825942651294792991261226604571759856061129129996423796443801955503948373839081594757052394215527819518546720174957224683777594426728841275724181209505900153676010973996889865615118981499853925253654142986242610097659430490147974689449134822473431194549421360847967456705905710367157616646739231923878714576869524243505505058493458343359600583197794892326465416021730403233227045533396752399216802451482370 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_16 : PLift (MO239499.linkOKN p820_16 p820_17 17765491956852321354452805562295583715805477013556575429994837373585487022697695207155926732323680431491121675623620876977774603832345416827841926435554095880503031649476335264971302123828717583423718477438165799968947838473528678189263137526647532557714143814045524026427953398796728381143176816318038504233970705540858170972533901792165247847988402069675129439073561136724683054093790418301787535720302979517779188795609423696144896829754559462940345363507596892383343196994688964271315030452411493400675224260705725333257704510989767025249384011124029509307109241642723503553742151568935436023012565053548905470523158932012832153895806522188905490235 20884306748673576233603223844923751938173398130876246958255497707953926529144193536114270745065168389647853062089742953876971296709746995279213539936139599438129696202059491483695075633828428187394123146420153493920045897154975488976586774886560706643730841889880728484403659080308105043895780839485174743848224536670338166694154168331675615521561507005269233150806870316271090287518352157000027671493587173604086958127212363518743534718007678319242699658418909135211301712982821301231589141092153324598021490754660942578933698967566321026130555722616033847496847585510082300241653944850406673521492760041182605961218418122422663315647759683043902232311 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_17 : PLift (MO239499.linkOKN p820_17 p820_18 2207118127611438464231287893885530864702658613212430217645857609395648886645442564318057075606184017719321206677030190232190695836784186334571793914604168507579708061967932353461177914117880006881428952756968556753806471512461859247954625349247804131716109557373481440915938898842367267369334803285677515960379181295468799944875064576534186241522589808324542652156241978636652709613909357471800462726960410375887413462776099252591561585078350915844928742396100057607551924279067607435438771785070985842570724815172997075459972980925347534976841978566999389806279601742484025593271485402630494427438301868959874268614251898367202570758265377 2115517030636639643391921595845338143675100517459445174965239864392050869079108281278519315246640792390140851618507719487526346852441013205934547438820381096346933003801849639737959035814789530981620783765903354505343335460338964128116277029832014893885012118325343033433113462556089713190014321583155617852333763029022646373437770787863898413850798655542437053235463099142287004794372564956157872603824904609121780691230447070554116734774189456382326413389696816945095886047320562470313422082794773534918172267980285268260780690952707483515953172700445526441737511785216307392983994763028087168653672543097218834462547049061969930511644390 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_18 : PLift (MO239499.linkOKN p820_18 p820_19 86552525524356456874886272637830048677888425833840642589710203140267202633054257580776924322194597477238893438397144075521362141854128605378370587150303931462648763366995583173570515834282218092160271198397702868257850534489529174490646663366455745465526177764673761995897859161285945153609232829357197123305996807347235279424612052156474767414660114660608450748286221931632725569724657041483521316860188161539974353455642437755959315865325065244164299635114155290450505554450618205910046219040582760051476028052581610846948257476581306954469876468349140746350122458889828259937680054809567358470833335581541733290505734355836207 83374292711403129541249301847737127099369905757874191058307461593063961653037100126708735657300773978784166331232783236919715964012438464625358949402257268793441765706066403119466687872510604525002123677263838816425538178258708069739152488209957465105150721474421318776528293446746598124910258058426460189656385233383740520727155394217738040945763314772674556768300418110645006514369010779773443372430647761907702084219947700616458946623244591025774501895963356687649654993789023959787661925958370247888216036635088325265448291219887838787866615010540213982136698499667665192231303395556868650964687876121826146907027958853827045 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_19 : PLift (MO239499.linkOKN p820_19 p820_20 853565683099891132912223133561269593406834435434305311820025866410124367971660583150452532281771262719751270591392101524023382153483955327077202712049147923900022296353667201387921460694286323685933729922167402476282099484203511305922697082517794967292743113689097519471064568612944612351194073086059058265213955099882674475028246637429018027061945322147201519795211868909274138018370528369894756262134715967533621106944281740195459827871319896214630859782999640527904688427853025262343974467982150667796009946016000248113575689851068282176929484436552726972112331186694853420836862526531979908854445252801908687854532724866 507771735862621823380278249334138761904387854546518179923518210938055866102567014745388623054697418259756369454763516527365090224220689263880850176333398330627355788241729702329791466029698136966839011658013304413788787268468345512823582991888480144056308040504843756370028909927215967123122489839271203125307098968900134285362464873045981566336702863020403132204007713307744864095106781817660493690490382392022540225987055704258924314726011745454878686400355582418475561908472437068147372321214420207375374365550230848829706716395131264259336095690401159729695895874088444176161226273848443602553600541856175440574700172450 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_20 : PLift (MO239499.linkOKN p820_20 p820_21 54104316875162785990499115786886523029457300835270213266733067747729507411693118546953429144680818562345290118498575883141907065733952847906114663649949422095544122877129561701530068631639617720874358147783414391706899906914695659866257272270088640234661293969394773612737097463956944196820076839890353374637741108566630814110014673619876057629680617710750564958923912401455974324679021786240719080489346404161181576202467290027908130400361233840978712009467721637138709086603815983916880259400554677523268589860605820172090394884925315725052000130256315514751476729057800497571132475495359209113873915781853515 205317793048634773975104930460907135154359738929969553841857359959593313724166622312844593495435612414198760630221684578744932171219978598431879317365845051551928368537659414556452927208944265033643726044418291628784864769644750420542561452231662787270372059849661962905946450147496256442356057500484413798726978279326211420555482229335157694112957699729216218697159560444387031591835565248713116526416120662951005324008158969220903322820291565724027649913400310220729585448399204658025130598172310045093437907231726868639285893893221849977213857059871141820709909741838269804455440486991132275398657015809334270 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_21 : PLift (MO239499.linkOKN p820_21 p820_22 326780304392627692876650176558024059825035238799543791175920527782434752143466976416380982010585975791631626790268494650299918102048288385155907256049533790111034091461355541861428870860386906648550946644204844120393951846934850994876268108456907685698055193530025411988161252225604760498686972021815213103688445913894979505966912337817786811145681878434070160832923660603892687220371279958350434468429338999629606381554229659685494531949599836376709728989481792409495330000346233586326601198179098068265450556499293141219041579772382424361003133302819277347185380791921566762971699570837532602827398569072306 374234339806031448196055740730591458157578388870389908688578884246636144819446187023711086758751063166051234094423097609465165161981034660022116343425031757502983774002529491112779436912967714671220374756413477308444000071727098266601509860865921314668978383080620126779015946476490752222311010033721858454773814666864676068765978647834885918154628339286352145312811846711470963244681669206358552817909582285191728172943645486283938149121643256947232396368509775916824023929802129164908085745493165300128199678147510247976208187086062810598037208701525404988237852494718749025396166953609934097702128891125568 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_22 : PLift (MO239499.linkOKN p820_22 p820_23 124658785051089603119936571016094797627839953328974047072650198115407288547801644178501613677227637696805538917199446781181739123508857501709963811611274005869318549630717341517738777635002657223188502112562738612391937296099177262724151258985081582589447783598922595879287316705238867827535290138339863450624570035407551850800610542617286788032734761632600268497829194372201435793538271267112763980514080438593482338770565447461407282052752790452666027278382354366703409017590354787249657251085486896734787020673397836335516344054847980867184343330451999654219642462145584265992885440358452031432545807472 115321328334529149757339261129365357098506621440834298286578352731920276690484721398246372218435103462203373897658657847695244433237946345289247016335401462444122495581754860009245768735270509394127442305680114448795794137411057554603980823454643702629983725690468074252287843284917797155580086142534426897997806426572455679033636682593791280467307755251744372550296719171809709158725287022174250213694046768189732313596720490587091574812484730772910887954024159175831754501773648910128029171558794292635651043204195206017669417453994933256323907911089002167319684356872601227701474606325169860546106485592 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_23 : PLift (MO239499.linkOKN p820_23 p820_24 2607442617113028420482626470084871827129244014090878906909968377772822712119119936753424174874176429501693856685918984185573718528074322666789525906678669180645950159164048250326248948051448245936524062086199053039123176298886659401538115489360721436032921245596669494649817271051186178787999040816391143773838211523435614071786780301663346253015941570881534125976694952942208918192299106527424375180203021396845023555388830345769014045357069734729907593830597195127835547443300581221769118990159466679534973168850122857554030576346322569123739764184570827137548366570934932955542022284277494623001 16356514311758297276501305291656942364048955199393090272292649206749711040902820537781905962378925431205672305381129059159476938081154290069705303948342704981432038961144874509028469745545985102665722622023985062883283546936253756600961686487698718574955273916215638663714770953824348558291228893942205009865107452095123687461604637231212559063694652821475606844861891040818097263647552993468872998223255000132007898915564909894292636178662293422536599258063368267094475593966643819982398068007930292227221346219779014257015625370879412766357904622884246549250323810330650169488228310947574347040441 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_24 : PLift (MO239499.linkOKN p820_24 p820_25 59410507407484769408690588391828883861713781470967735926264084477485169716967006996075538508331434947813583529408212713814064433558171719625170892982445942871300944325995241407239813832890677184359512496252110525986033114407811799250016123571216014965205119390310233805397816052306276526732683671152852638352725891603886669168834586005939024350158262210566972627084798437974199014500621089716032021031932980905586444325927681045060090637348307281513339655502784109934105127265573454662059944697535156633012319578068586546207949385390082634439113213772377545810430798616322193641624069793795984 22000860043666512176099674832855484419154148391150633788127635405385998573004378432223482876175710292659163874975457721443098484963086750869806411480854711107607057426102354962960693174680288492312446071887658476112206705860015119992263850069234054088369591236799251193215942074613272010607862503913069855997033353028423867503004126656187816617050768981541257600736413911462775489937693080851236240545481261731043379659939987559119307907042331341194080502806367166858115312254787798696592826784485605672983920665723703838012424621058578980393763582160869588558296835001162979415659624015941349 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_25 : PLift (MO239499.linkOKN p820_25 p820_26 358282394910447003392963095575160434484052148042460991334862191377319970035742085197144151954888867286831501713326336281428038585685000804801284890757923268211438786748099503996613776466125888383227300342394047077310089089144536390176050646315554455995234601235978325644106362420105942375342453370876542383973574136048471096911951798431177556452788934717555219993843092957661912517697551137605570998887877280034166082893498022475220158388466679326928066227191205248174077923822625441425043754024697400555139515415590508423545796331316517907689222731398287746259334816030372077 340011871546629470107013692224649262727970656224311948656516029718658505381904808240465384929982722775814525469865001896922580086326861417480019904252258069678304876372714600438188419216593670883250415111978568597245357371371657918760049793631001711763425816607082368223499505654648824543707429342346259234142971845027818627720232001140587990724806562250472127217577161018971614344615178563719842723162080228541397430674390878734482653862940251710643258252504656054747653201543073965619571752597947697188395369440393587252043815720741762624583205544180224373151535844025708531 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_26 : PLift (MO239499.linkOKN p820_26 p820_27 6534456372911595421074271938681500491070243555953253666311369668047104817964294769362802868534015796550685691705759742342512741885254248438345789340475992594466219009660516882294742898353613752177183532967417234218422061494899209981923828415366878835495141448868048057847381484278817949177489830698781006675601158312800541604304840339419030201590888616388885923980360407954910609282166823394333259092079337797545891255538998496965638641653290573021997882075324255824394217030541743448319791700564650893627474742360148189526989386643050108877308169061156447405800420910020167 7949185485701154454850300020290032243490041096192270114780028161857977521690738247174678552784458994554259724828461396572861399895832481577131624763991751503490530321667863381657785877841538221494772183205107411442967773315968234770676304415813602497255506183626161569257418672384203042454801348454155535540789366684709671826057160563830010973884821071748924451049816584753804207327830114617489988559273592516752663659352672890185369090643002569167643355242901821559441431535902282761307664545655200414040124969488598303005974666128862348435320445954720299461098989682718262 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_27 : PLift (MO239499.linkOKN p820_27 p820_28 121401932570874818154654129542888406827126298257394827172786240253212349623128062927165766417989382066725964909368666076858636750320019706052051442308761988688173605186777178668818076204153150011607326081672448237299365781687733471264300252070064522748523315469827359091239153091079209476332288950391404128436617081686693913063448043852353974972525194437513085471358675943832740029318160624972039372475581936347251235096312174871527081222429006184158170632595741751497597852559412359266290784237520206642888483508153548869276444877397046123840633809011032736690323030732 18232100794157808146941706372220279850477250259455961011063202626864241080539804056311590896002170304877460111110564656044334252713000887445430073536949997158980807261970995322914068968226362903209930605732156035093887076462547871881285712615321700095294903867113481203666506448909160977562265847548009441475375532094379036853976880760091630862587133764034782417498749744903526836625190094926369543868398242132389254903298683560289172526371351543162257647802599594972694777011450646497567868020269380372402973581381710467519966824931176824796186606704835906054943456551 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_28 : PLift (MO239499.linkOKN p820_28 p820_29 415965373475974087576259169472509917073896756036379774004743360423260838115226042101941994129907386034460685701352290754006643640057553326983354966179402883577958703695785129468428137159826395856354696747632855721233461451526580821518395258184696518869380254696856853069007682720297996112496666254836696044937854343433213644161087964740256271245335009393406560915577920816953470846163395083212591909532711158292907003325206079302940978831557480556321873700745848046377402408155080002210336355040641158031407301188521792869382765880172418513220247142146356580026 470421199735501904366543621842840444849821949184392144328915320893514324364312223658432998285355463205727200849822571348853148213336595867242557377026055850150630202764467542345652615290473573492872859791125321460467700523152285211052226046662632576201072648050641567455559633526015927876117367138418674070928475023216507167830349083875529965923370461117524855248148611770356989864354568447347686815620353954340282107394367845247758820184766492301989278458920705989810299208253657309166996579858929392824339320318028123272122772222994093042139036119413184861813 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_29 : PLift (MO239499.linkOKN p820_29 p820_30 34846884018020345285478492937734182573028682239802866501928645376915540389746908474750655697779668446574030206924748635587197047877230794951188769798240833856824779048908393230300477740672405084171354829147413468246570004500039324316562806567086854086428787450084662377490603292444051378586074250978739003121950905817028975146610787202409539004194161510867438157110196281658299748354494767462231661076078864276356981218945300864211339230166320112364499492258057650514025490457564879045088728971546243859398548246170006466220236076332327533040777909337709 36340361893070466891669040162374871230267276180095916666098901058156137873973861247018023178489328993352028383186113877427114431551507310608024656122442366030028857191685553405082889056479659870870232409151234719602156804380855727172748173519377237887801157157311645850033985327613437453421790286950142489951426168922825015925683210805728967029524311078489204577893701447609717283209726966221436555956367675863939989917543348955782876041142350332404209850280095638063667469525154530596469845560058950450597995878646785844362506505683223867721116263063879 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_30 : PLift (MO239499.linkOKN p820_30 p820_31 89404255634690595958634399233510121743907994044066949436768954311211800373796297761781872987932146130055997995730873382304699435279215792511500147701225086925831799620424476903409334302384579148257731897938489814669269922720885802188944615814826030548596284116622472586991172040658524720260192323611233246748153149565326464866931000491609735730108111937957657478883032825101026474822434080159117814086263090816503791457183743662553876880776693547751395000736456969309599599554421984430068782762904994852457809305965134572016942316692465257674789 115995422734785343367295751763505785329614912274281084461432775887662031019329150264188015619062443445781966933419315373041998891884181788293488267392241634515807209736759226403624031544689811708681483680115839823505622256662661151822006022172000720460581870814659432609092847978437537764388553551643728743265419512005289749865247470724016585666350379021697002632935335878908094849860910217582838813947561785143493242275962834273765003530902057409875186701036256681428398582511949544931389315948262014174207439122810585538021321755500935768611721 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_31 : PLift (MO239499.linkOKN p820_31 p820_32 6117012419669769359453084685833305673534436284241964771482365172739394777950990150333409156100902761961341015945720249710104851749159407054065746404955718374982335388727723988490509611656723922229996490909597350258722564220943873665230424753255182781456821868359525155426902412096180108690342288611279781692504172470675159638170483035315155222984258090379260680468266154183657483393897899470296304429410034900315928419683829863099018943965727808161195046037540035674459926140907823667184325767596261383151411 47554761592593370951161891884396613637011312089470369702679764974704621558475764987727247496146947447055132867013235639403242848801875555946436653717010427294907792657566684745096063128601979858310138203344667600203461357570640061259582294977241714472210457234791039184889108260947803468129109002681403979668245870805846620652840582217604816142634690599034239475256520879747480798011720132607011861552886035662737736286258544650866373785311529507586292252364765521753959393287749783420678844796429231933413885 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_32 : PLift (MO239499.linkOKN p820_32 p820_33 3558542866863176223018675848316149329244343384600761751286661904842571542619229329756918590772250966374597283419922960030296242326568422275695605381410526813963653853591539785584719580297222119367818618654713426380265070407078706431956868297387916251794034298460077361880412965185438011385148826588263689566670914772481569211081708347921552745012392819639355932267745549676956411200613088098521043859583778708774221563739901528496498921989213227525402118837503173275539239767983386092329265823 5664045832716814439886534410792583086308005976268358405692187970958741525354544025648999071545519860888385699308760217233931866798765259595528615973033282875715150660596326112795425323151730706408088783771835822852706499602092058452304164521957243567476248248134244412895885544085668275371795531935869295872207437485592749740792355416546892931417575516846692197654514464276422344447089336115813031633074099212149678587132604368742577362234672384373892437641973719876492989095548539884022312076 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_33 : PLift (MO239499.linkOKN p820_33 p820_34 316105091074929996708558262221465810741437567226738007396951293948732125320546909461048876126426841781102996004194876501723526093814099004242893324150060463361027399776910849671424757305368995676000846664283907382774550698681280278409529389883360806439915041044610129044941533489381716055834888584697197634874705177549031552636058290961012386099541773144701705181086327743279183452327339496621374219569354267597579549170875160133585133793302511974390281743114678184629505795551687600329 322440317298872820743703388239380312907846112585913063562432111100503692279570698269573377741139530470334328317109865534383998851796069545722469318986046842001928992981776908429119347378990114596800209198332360030004244914941532387938207323058370376013777531154395865017164211474253038734147576880149753613902346031086429556008929952425713901855400612150838820714376552837518770963278629134609604271325443604854689602467736793271514786858760515551169062283393343259232071093478143847509 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_34 : PLift (MO239499.linkOKN p820_34 p820_35 2845448422056458917343840188780195452076966061876358623651242722602358561958839057185716409087790778615997608511022959442735649174283153676985244430617707909582805338546803066379372622697555442333043623991766092381448044264811514687892546984690923301363655723933521436831250918139005789781338805244110513489635703571625681931618502612568523599064877247739884542560952866297021221867813096837968341683713189769840834698891292784390744293763853456415898347371552115168400109235 3585039195007636166803981994491949462455675111167173918116927372779638654932315556019241268931312353862365946147393901275369447049104136660478727425869512110225672965440127126205228814863967826701666303718442280854048702832071758948908820885656671657358242795850434791266389303382190437440938286151607775837116411638333004969175162703672882989523175025238674675410426693462468086579988722531246749331419878773433515225568080112646609631382571145414218080589182366935715902281 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_35 : PLift (MO239499.linkOKN p820_35 p820_36 202066114589200272289269170073957167318382237991314134209932057760940214360785113429699463910707461789376327266795334266618423183613363864663188991982448852730362370937447723057769440644728062273310163028781010243362654390884862093267135275725360226981077656559782768402157626815725985560736067166706587826832733035259821271854978409771256853546652993422078175382393497253819301427547551717686280838462710258840993573414412105863945090151535463502065397390627909028644 1134539800943284930911353876563485958356342544408944782352079272885905666199506774065834185127341048570576844800702115051939515595623992539119985463894299937603984505839516800451863146938398123504755268631509312078262378849983874194335657175145151261397836715401879755086412826800600918875346646545837124609018287723743680014565344714346306732413024478399892609536526872830794226641164056865506159268821948545353323658286473468060092734765221376072400321657646178387573 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_36 : PLift (MO239499.linkOKN p820_36 p820_37 124899926665356349348108774203561220641516288928915612964016502391572848847049753586030469960190148886936768353233703891017891132059582694854546177943042631670496572731160732017199991031385250772632775130247944671058977430950918718488262521266746225254773308756937618567728101678520099781705344157993634118823820220199389670224811129754187155751492822320673364233177810527588703228373418233182655066561653432837239982612891202996736103728382020571068508876562985039 797030773950982153725463212485738972705284704565199173448545032258244958541153270906246245737644978729939440806461896527530690442922555385148333674664596567477701354455210207316064775084973680841108081684977925543731557895149555650888347379278805350587664027448918366803354915701114988200813884726714937270865596992019933878749508879151490197460242125401275806456092335599076620430215505753879854060192493442005219946879807596915225824783532131426367772282332422639 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_37 : PLift (MO239499.linkOKN p820_37 p820_38 4554237561379089123702486017028594036032329090197154912761221701596484842790504905172290079820414782696615868809112188987245587621260423104981113443031891209398869543854997352852197423318347298815382017747348938773842486378381944183060897214722127847070060268997850993587028220461387960476943191461972082153127230989151314672638842677809004833231393774532334472590125749591211729234958380422247935853395424624269184868267517142093490022744806256259692795638 1618032352365688989741227931535378952100704742395354521525083177558320280490214081513600086795777453497180389991309470185913974926782759157203441383864680614613818049878639178023497904769711468007403347609219410519474801573732732044126489326326240369099232729363715841083406826456369144599692038346693334270334101656838742399575987803263298864275923757100339407757755912107516846793206266938840945023719365301690355292537729166953411595874936956124967081319 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_38 : PLift (MO239499.linkOKN p820_38 p820_39 54626794375771671370995360581761328823483777458781816941126407318572498275285654324664505350180470931081950917948449530629687427616715364692883134699037327405447254279805259879406544168058430714535000836568060289331958701169458605248223156482508905270749375401246078116555299799258655850027445712946752240212940847179203366669381008954617048474029372396607061401508417753810509764903374332802444793804724018211167232564859981574049175134751301633272 114805063782720368458368621221608406122444672218482610744011258782099037216202193360514619159971562806509878889697260117446050760242457300155399596179690774280483961992534668594728720823544064752331343509173239272598252672509052627390893695329798975202452623052579414581256578739014689592877747469047124282837049319755925981930325459217864534266247407167306973032490463669256533587254658443217020819990026751449615928852195107078681818000267145785306 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_39 : PLift (MO239499.linkOKN p820_39 p820_40 11491998203400494593348053200339223800325747445139841886324652689700349531369679462880324697028126706869713836176142288414605325624867114236272395654811602541259609995498660726099064519610046249044545300223725520472248812807580521905770618357024536521050635740773034519675230964556921867438390216459501486690603960383707588657140195232397229731676011493505003268557737025177767193495059029649207766157712954670332131850219525477448241032505820 114942947509776289138908073385927141623269739172948670554753686476412565693272951320691062218254596313539342629350855358977354713411914974101256980810701480047758111282994418939674349602730059906509137060358712950677579870049343160723591884824782405995025114743460056495241633333949542557617115653752354739547874876668726106008348621792668208685096117389478138887653774706147705922093747850172915309451695535123898715913764202772221013809190218 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_40 : PLift (MO239499.linkOKN p820_40 p820_41 147002524775800623454418366635521282502735099093756351130576710489406588473280292990818596063280306360158700165165981489598788155551160375399055741221824184859577907882228887567938484283200614230379538553404013423849869643309987670233145925424314171409302145965544514995553293188567876656610622006577696611811972206360465816779873197443001085871730847548878334140565260186989825584173813740780145377116298842916915752518195200544401418061523 45403453880612974908313454642205388638549072134860600269777178594141396292836320562007883452310799897908490382756935978814970635411049073408204278662909127790479056544356579335498400814407441755590733263978903758334019906423378327206344416820860252731853833982695704300618463692032072651206265596207137551070872647963517984604588460828033793224612211915824953984626915581306834255247707045076013414216078896995184847921464084099564936514680 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_41 : PLift (MO239499.linkOKN p820_41 p820_42 598647073443299388503311339763233763508472769038415351517277795227905232019971170090939895470815904586186246602933803463903895979393272984106763139920015487832940188818575928300285693153976422294180153649123374674436529334026782250931494917109797439259121126539952599581494415286263439135771516155729698068750541981531487632343888472961119243573371635893258907000401643722251972953839413303100408694302021847073986282739815 1686151251546646430218797905611995100215285131054561551686053167037655790092764701396714525689136106168585410516703890893662418519630079624371372994262269473590533277520647258892228976513191884612853094167862376897479135727296270907011718940019643969281675667255475729805300901622781275511989822043692309711301663171678507738280746174486903254982455816865941351862798396463249585404231564842482918055717201844024853447413808 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_42 : PLift (MO239499.linkOKN p820_42 p820_43 869972315162982930709801111562184148124855974963015313322217481649712488624260603667119035545502273832230119931602030453970740841311221697953679495870769204616018043662113615270629460607617834341900298335218781236863113810978286750555013432815201967710489144420586097900617961988065457578224589464089932217523025666290308495452255860756943195433295834864441489940349313988414465447554975866518373399673461072763 284993772690517063507044944415758982278923557568770634970702696501088149557068752761480205081249323933442529689443937974806658406568882279841795720969265183613447687546868235997759046296821916727562797582385627039573187880759445055961094301832994534636715741679476587212662772659455064758393095388482703102612229315315769592994988010093796857935989320774006995971619151080108411310859213892291310013526163203907 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_43 : PLift (MO239499.linkOKN p820_43 p820_44 3171996651842768394088756806888237868456360271721403769041246336951905616320993346503584186997081394984609696482567824359031279488982071912810883586687135652437671645068331888848872241824368834718053212348799253595590570931437493747391908981385531657161644819862211870160653467027593804811714214267927694549220731978060172596382258583346237766717055048527911704472243910888787387243212835185635667206431783 24761321363211624941351163894117432932738057652332952015492752070365147521441959911721345544992644268336856885965619500560314081467065017817735295693023745212053359212378824578782752431513037954679797470115294219348287440719435977355462440245334498627918606569090875908819295382925763926085406556318418487275908026573257822540746045574998425055976518623669103104155873929714927793502663932411932017580246799 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_44 : PLift (MO239499.linkOKN p820_44 p820_45 209641855091307937780056010404203212535208427781175320143401559471198274730329592921135710109667374342639303314041204018478335849089866492175284711389139596710004484396423033272723338154472727606800504627178280530132086689876186862091733970444419715245705746695222404885211215616010611331502913426165308085828996950748562951007167074683677276929990961321233969309867168003801086073173065341833998761 465510094975193880061368759560516881202100520386662064620218817785213760513133533962536207771759163329769404928956939756480315453850584276842822637674005537514675399480306917611541251872130603477011227349700569261422889385029893940975544248391166175599879094337791571804833235379208460389298600514930265587102736944024490547747742992186857453142392601063220712123002403542957761625672399197448496476 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_45 : PLift (MO239499.linkOKN p820_45 p820_46 1281303846198530609839085350596171698098848928972197801814718962040775530848204509174569885285782855106174848361842808836714128444501792576597262144550012130481703680427309835718420738223131298446963497786155214734312143790691237730876298705479711268758240148830835003153888715628480885264146992392112956794067971424500418216950882783203882736292380451180157289236649390910501871653972308040315 1138711632620596138347512910603072257075340645475918682454223588679637867508565459679003370368704516468374091828386727612161025480754275783587986951579439322604528669445726224901377293180150642544275066435614129904530971011000785210166610473511250346913362006011797023364598208713198582614531101143549499027022216834745782245279236380361180522498303394542345894392518646491343278599552497460072 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_46 : PLift (MO239499.linkOKN p820_46 p820_47 267632142221087797844195329393397291480506733262792994460176331101338055876735470185411689314652412112167624647500770321248606801036528795247905243482896187270773431343494138255798653319296952117696278579809973622173419314806318717100695169902516385539000454901196454800702452986142337169672352644129452009865249555873328106795205910759713980036027621855632455374894633732424449324607 79064254241745599085497435030036629231386116702548986976353851946110328016430471195538485150810599517637164310342431839005751888618397368278346415249752660436626986898290961805778667331990111320507026843320026369891445861334164070218701325815290887559419945292927686282254681676321153646799952359418401564593165187389006218177468508124951769763872012653114282874096180536340218659549 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_47 : PLift (MO239499.linkOKN p820_47 p820_48 2333365262432325508026538720332224259402736770757752358957131581398418452329679990232695828980802507644533006147846513857565638205503618659243735283832060198972458171189875075027866899401544011198245660217279251992333369937757685669429917868579503179060716195275969574968197156694017296836286820523166171280877082943801836299061060600600805489909772790916776814760971696023 2535755846911479377891401352450587378541436720918730120249777725865253791550012055619508543019070595992693214321297387344762139921534672488971460075395635142085027453389377609684347226061835277611929630491126123119630719743514424342100276127981958775711268784199751931618226393185118392176728634085779507159096664486299239274729523854063613188070717876806563441413231419237 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_48 : PLift (MO239499.linkOKN p820_48 p820_49 705728231098130941122442593090957859466656296421572922094700938923625443521086302673311198139554138357161446501326727392130014447836963791658309941662811851499778611929252542440732239041028700682417813409606108196933190572688301343385287378902906608555437068217101602287764700295633200432402000588353225192887770957068836266064441152061534619924803117102756976977857532 1233754854906057560164118581539470555148693591244688795330245533295877364670915884817228155999321202484512765135447840624657352515996201281810859354777898124857804559019682049803811741496427807298020459146759751836596562305161975234183689132054244632734725231022198505178533459725270701358446254214392010609874734574922139445474744184736489892297262709352101480183326977 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_49 : PLift (MO239499.linkOKN p820_49 p820_50 4509543160211219636446044430451775189525132669244019667714847633216365831372232153323751307640633974089389953811507711271087592069824624712756155004762824145626368175749175840454887576145982405041233895583880253452856991716750122024765491741194001640365932262422332256145156204764067826060542833150172872313280829787380286804115115892177253164149423987662887 5219061619058429485139311693015792024785376550052816204844022616352817722463676107109841867617408616036742774628807872900447396951993542909053376838340709625854638130106580292826651559237786177932526680752817621299120068312170893564318421368167699041866094942912831672797972368305363595322879619681700305003503522683073340756422046299469830681864868253791055 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_50 : PLift (MO239499.linkOKN p820_50 p820_51 1731722414915799641429366015511997430974331170294454687119619973001038752495636121824765234225993142515284186704364628561652544619165599416094407409320365438248632718578667873969666157231671893749176793932145202723688442017008191308874360211894072032259113156729393745720460117098657301449875443961069154363275448574962584142011500576896057401060224 243378138055821539252344607910535801976642070351154995632094873548149325541139836095928662847363340540169920708224156710395236791907695284697151219635830624096797023261820142926140912315180944312833987328452383404438949294269753283587004935838790431293178244729012974995745672275534582482179494180910736598043950449678534421096237891210711939179474075 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_51 : PLift (MO239499.linkOKN p820_51 p820_52 7847559715401920557209967486469034618352068137848325206476554808816194250965910247519148737464258746866008196651643406201673877706938855138650465536908144762567814486096010829840936800657892157296922636387857184365755171326272689598424179473532140053609122324775430912464657337034438157081000127424312842510630871264739971910685998356168372597513 3684877168004321404756919310707432054732698503582768279535522314527822163291525544835672753723242666526781650994573922213618977034000684789125630355785975006872646832523673728971652274614212762614795891298240134669951250008728141228657530443857636072425350883907949856480777650583662378318574073235186041320475607905389501438415224841113735677841 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_52 : PLift (MO239499.linkOKN p820_52 p820_53 531862580431770053637400524284467420184520308209593931951499722772746023987584024873932080167212672878296165908153142038520585797889264135907537321887222638303950812019855809914680529553271617618115619398758700333998630250630752710951211593594151076281691635772507037992188583232462486717854834975992158042017905295755477479588606413923421714 72499857038021221635719436145736750547159970535205813077703304895390840191877516788193989195978091456419474176294276214565697167900849186126193134131756043124597962427651544428631076510723256451914519770180153834834482510967407357331828623954016591346468446144389918464376834568584387411688203441301406352310015653684941430093658240538849303 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_53 : PLift (MO239499.linkOKN p820_53 p820_54 4338947456787295891190491474718073725624789706779783953482279549211225105982007145945161058038368687455043197834019582975939564864929483714097162814262328620257688077736637893929046105085594745017332979586745852506724295765673516601767663299629749889174051141591569258680302248541915837597338370408415945707920530770453711292888571377 3076261940027330935635875497172964435598051650644940324236322050012312557977243038941366958949886471605448706018047591380166222164946862441093700860159318493063017251576297125012959241541234266608170965397460801092242630863338520702329748570321522649732965888951961832282062767418830643414675125375628812521495240816755761170651701455 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_54 : PLift (MO239499.linkOKN p820_54 p820_55 34263298851857816757518877675330044998156662001091420904166666527047698008189689367214127426543771307557941550978452821849773643825115829385581169563132661500353186808952745291662556924624494152737002472059156575006385509133263873973659007571402497069138873867713756528971502151988473416264062497012777867682029768401144919 48854342001235260148421279675038562277138609417409329865717762960690287298170383109904379913553011232647743408573543258469045835830425279489137513389813450912673344302602498827746186565277887155910369386512880491299180756346505433183589518086348902077719567854017116048156322164079075339960340945907787904155086652972474864 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_55 : PLift (MO239499.linkOKN p820_55 p820_56 697941447558481538334686407630419965793592280846820858694537276920988890477137062300961736669837333267109488434614192537015619004072684464002518665880285837858965022806554045759060991434192669373200938832710716489261402592393689583746911683663581064117730278007947492250601229637478621687495936158613236311146 669654664711650129685926378038426587217554597056907220532020625386747350672582238965776413747301465588498434752807615677529677351360400244131750468807432788216567665302636003594226053982731562753875218764307893151760650990851944764507486860748455017801316968900227705612564273890389731400443070499121547076402 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_56 : PLift (MO239499.linkOKN p820_56 p820_57 7626391297130950441591512441771172044440891212791241604937807450798525027013491987702803364158404886227095389499307478868969653046313542466524659203810394551453840374443398951568753552909411021608101829254612153608968077283665227300803311512800036711021959952967347481056970709223914400426451233525154085 6232593126502360991781011752340633146850275390110042335969191605889541592379113760838829815550454767406592677512430896178709372940361326413047282009852652404724008056625967402879752296741019422068598317034501020930927596006407405902628546993909976297930565512323626576978973060835566052864227681904136797 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_57 : PLift (MO239499.linkOKN p820_57 p820_58 151183497415996224906813324917806754672738499833631206764977485479867305494155536003814576470965093862059711008398443402766928565312983137433672637969834641168222215573941281959040090283104803552880261227800760099004391764696043436919872311645150459964494526002638361037721969724333498542 122180942614661875411920277168073368199649590090535526520570648151995557202842762640809309313310378198878278706522974534152992291813811078978303207995150678633878264710252934022940438402745302027553389627099878860098309360690746343887628333493565557426942843705273568966958947270813761840 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_58 : PLift (MO239499.linkOKN p820_58 p820_59 4101478407077557911352002395258414031521037313023982641285687634206351988515029660858048225615581987677587897821918156375048141430806715078004797277068101089539898337751973090577353021601749765016336772808031104410760816547108035712868602480635908418203444778247175542967290 24992287765007040112067167981889969594258676820251947733287753666371268071244243432299127931031609551113679017658554604663163459935732472980969124172362020835140230292225612272275641063733475904380735362413108196257637430929636066963412431210150244955846354295924286851583582 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_59 : PLift (MO239499.linkOKN p820_59 p820_60 1241667576285935717771648506585848321273897257691520638442484144098664810362741863029680596312101635128422551150117337409018789713850972145965770753890280505532860928950932177824501287530310237036126105468641649122805837309194107196133173817942781694347038506609383709 92512220251369370880543203452203630544630088905408389131437396773648739213472905783783552434869724531269516599786291843718018802465846595199446413631362526236314562177569927261030443522974777032163907361293354497697595423335205623411975133582474237134725113306992353 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_60 : PLift (MO239499.linkOKN p820_60 p820_61 23394360252175833353796497879163885040330105572711839404681436432525517254748708340631484245317023002923552283076888378043087319997732343179131194274752982373239415819418436305201204542437136087964950731430215165327298833907088352713720501437874496602 40068006901741369373392302748063144452899994164189122299877361482103041471922332153104678779121549737702128787393437719476734247567075658364735810395070265343571653416774805448454304243953968958890531947894347113822005766547824441444180225979344279945 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_61 : PLift (MO239499.linkOKN p820_61 p820_62 188296670915383581484244966304429654980346516084661015952956279481369091128240824194459236645466230014040537025564685200286927726174854210742544196346126531690978095012739354380294735157417051120200620775872376655627020838406505491894582754 56903106833230328551663542863347770277876372986445768733723898090669726090136425858713846230649763651144290479882045033416644141671398820186253328617215750003753979246293840604827554140718741430988465321282059802216860433618866736219142708 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_62 : PLift (MO239499.linkOKN p820_62 p820_63 544489465840088183619624000721144370927878356534663674536426175995567627127990818210968256395443955600478581208325834153875831462836522956651888875041333326302849436130681462278086637349103723433997025367630843867774148165 762285808547066881618129951145939880228448491549142784767636632340845513432442392038516884169010828605947779217718190672367135115919833085899812359442241673296643632381421310429744934794277736226691215134487950974544260693 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_63 : PLift (MO239499.linkOKN p820_63 p820_64 5064220602638234599660528120331760694823900315789102664276458718343781914923938193071003510750114238845433994425466896984987139267177974912741066598654766810013159428312986948284506064378187377134001716809309919 13314802947806201847570264719378510422295467050656510568947314604033217512944827387095772948821005780673815006274538079760255562408674001616899944509076565299952713478130865048207755930918218919787464032140886198 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_64 : PLift (MO239499.linkOKN p820_64 p820_65 2066342625709595650628577811996600001203015244590993815820271631753610553190035726889392750683562774713082531823251461235895254195091154307108627120147085477092397285776974829849882999143343356056016256222741 1311927605896510623587231858906687894687856530159838675704286375516705780932927934735648686231501587546798332371587316627602605593204752861056109132830357735598602512608699752384942680606175319907315278326497 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_65 : PLift (MO239499.linkOKN p820_65 p820_66 1034326301031586283757548800099352366935631567577809590267299171272136981210572017699299586157144399788012067496358512981868156048955674389242099211907535971590347739578044758014754872027349690 296805676791604661558039154903798463157875072534712848352820928738041855340848391118498276676509476315600559844529611089196169593755265790150916115493194539855360887963262394881469086014490200 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_66 : PLift (MO239499.linkOKN p820_66 p820_67 7053564585446391910693322448517265612317458939050582438690498048227344592620602681156619277332107553007398934014508673686969559928688627542826776652933157474432418919379943431881754897 8324873041496711349142539083174845134301895433856145282770714756549975488801973585553409649594189548622183487610323496566940037904989391628616973583313145939855080647325948364609608340 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_67 : PLift (MO239499.linkOKN p820_67 p820_68 1706433527357371034504026447030133364270219170122439806894070705369623196849075559319045495388731620319359324330947283081045828075133915599673993262542279281049291322846983314 12990394387184484233706450830734653513962222775718774827138874221795239061865326635555132425258946305080745704616647562647897217872688457757846445634475334020848570314992054398 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_68 : PLift (MO239499.linkOKN p820_68 p820_69 2246075695159963759682932392289304569517100638194898068389045882840656608275292674038475313456729178416538618184075846036755947853545549466027595996449854469387920453856 1278567753377538211649136732469209276671296652290500217196751041281335823512067379877341497108110184613353834873907993798135567858759368995772209100856124260950041675891 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_69 : PLift (MO239499.linkOKN p820_69 p820_70 45738541489929501680293466501059092546741364134052704695470956477350906541227267874814981765868484934333600601313056657934555115819555840294385711541463483 159436177689588598948742351633121605495025066525900710172810917998780638133721606808898163518771888508451826052484539925532732437937545038824252596828995928 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_70 : PLift (MO239499.linkOKN p820_70 p820_71 6458445905772511892394077037666973795464747350877629657191803798999120161033050861651465973593201242086129185556008232868166623717480180757476703171 2277883518813838263798531826711209766088305212625731749216791031455242226081594600856981473681693388438315467466110026838850232707963560306166595394 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_71 : PLift (MO239499.linkOKN p820_71 p820_72 968748231684659369329920047509599603636766700772030395003974737687218641275763583807111712794619683490682507269275798788189014093282258716540 931557563809964731701679309607565387200874460130791971812912365435199842518337331960921608025716882757866633708087003710014975514002935275592 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_72 : PLift (MO239499.linkOKN p820_72 p820_73 4486692794646115854605956111064699032909997749987873259780438109171397817392915115971945105386285252846270554275127049119860858542833 13624336945754379025597867160816758559617092470114595937614763935343425862600746490137832155130664393071668268461349516152453818030309 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l820_73 : PLift (MO239499.linkOKN p820_73 p820_74 3243315987641461870123835266191987985371275435504697901525528008156475814452607107560285507326894584629034798597396496926766 1022391797442503040771197908456272943569273073594254369346978934152121590822829172765834038682032559594362818854735268804457 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def tail820 : PLift (ecppChainOK p820_74 [(44082597120725933598864287273602534300220017208093571440790105307887608620211438885631957922379648640451, 0, 81918250332230422096129196258506786513387552995031908275403286430271419551401209442685898651565916753446945173029164696), (21209710694562152386073504928412999228369998308897483378945324817877646461714101984051463381, 17753915505551515977198604007612300055154384068377507861444694656166269926261131453076455993872434576985, 35366398293805794366148356506768909880854468163713807967918470011346603218347763916902772054317789649865), (543478409572457368100167663926329644173348923968967960411080242281673383404520758249, 0, 18833026347644733022831262593003544025079595140680650772772760354686944771442036543367005279), (44152815406989228356691604576035421186455595277397166315236463933371149, 10579007856557325247345192127494759926370303674567535665687258386103356748957895309, 334805385702743278521617682223253631757451888130529424293613445370298492460938395662), (498500480671235738649618843929440316285554570612624627707827, 24762783594921629732295308567008210780340104839764770907517960536402440, 16478450368657081339200652658217898698056572267004787741405236701767588), (96402998372681808198717832167925452009785562797, 256467633927767491926575736781243263223622407582973284607476, 34719707248340792844917656755939796195896698846177111017995), (2564523379869697752087425008000096458292507, 60591481312570368441287242948915423071018413314, 19043779728098848797765678402077262094800681949), (3948494335389853874074178755518793127, 914965919453709823839670731682905005750247, 2175657690971105468405260039989337191091006), (218348253849803269804705711, 675160682783795763411443817024891984, 2465083454966536314256821009509118025), (29633902520960178751, 102522892898594416316563774, 197464761719145445712206440), (3297049337173, 0, 27801139929210210392), (11543893, 2861292176012, 1290331836072), (577331, 9719063, 11436225)] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def start820 : PLift (ecppStartOK 820 7 71 4 = true) := ⟨by decide +kernel⟩
theorem prime820 : p820_0.Prime := by
  have h74 : p820_74.Prime := ecppChain_sound _ _ tail820.down
  have h73 : p820_73.Prime := MO239499.linkN h74 _ _ l820_73.down
  have h72 : p820_72.Prime := MO239499.linkN h73 _ _ l820_72.down
  have h71 : p820_71.Prime := MO239499.linkN h72 _ _ l820_71.down
  have h70 : p820_70.Prime := MO239499.linkN h71 _ _ l820_70.down
  have h69 : p820_69.Prime := MO239499.linkN h70 _ _ l820_69.down
  have h68 : p820_68.Prime := MO239499.linkN h69 _ _ l820_68.down
  have h67 : p820_67.Prime := MO239499.linkN h68 _ _ l820_67.down
  have h66 : p820_66.Prime := MO239499.linkN h67 _ _ l820_66.down
  have h65 : p820_65.Prime := MO239499.linkN h66 _ _ l820_65.down
  have h64 : p820_64.Prime := MO239499.linkN h65 _ _ l820_64.down
  have h63 : p820_63.Prime := MO239499.linkN h64 _ _ l820_63.down
  have h62 : p820_62.Prime := MO239499.linkN h63 _ _ l820_62.down
  have h61 : p820_61.Prime := MO239499.linkN h62 _ _ l820_61.down
  have h60 : p820_60.Prime := MO239499.linkN h61 _ _ l820_60.down
  have h59 : p820_59.Prime := MO239499.linkN h60 _ _ l820_59.down
  have h58 : p820_58.Prime := MO239499.linkN h59 _ _ l820_58.down
  have h57 : p820_57.Prime := MO239499.linkN h58 _ _ l820_57.down
  have h56 : p820_56.Prime := MO239499.linkN h57 _ _ l820_56.down
  have h55 : p820_55.Prime := MO239499.linkN h56 _ _ l820_55.down
  have h54 : p820_54.Prime := MO239499.linkN h55 _ _ l820_54.down
  have h53 : p820_53.Prime := MO239499.linkN h54 _ _ l820_53.down
  have h52 : p820_52.Prime := MO239499.linkN h53 _ _ l820_52.down
  have h51 : p820_51.Prime := MO239499.linkN h52 _ _ l820_51.down
  have h50 : p820_50.Prime := MO239499.linkN h51 _ _ l820_50.down
  have h49 : p820_49.Prime := MO239499.linkN h50 _ _ l820_49.down
  have h48 : p820_48.Prime := MO239499.linkN h49 _ _ l820_48.down
  have h47 : p820_47.Prime := MO239499.linkN h48 _ _ l820_47.down
  have h46 : p820_46.Prime := MO239499.linkN h47 _ _ l820_46.down
  have h45 : p820_45.Prime := MO239499.linkN h46 _ _ l820_45.down
  have h44 : p820_44.Prime := MO239499.linkN h45 _ _ l820_44.down
  have h43 : p820_43.Prime := MO239499.linkN h44 _ _ l820_43.down
  have h42 : p820_42.Prime := MO239499.linkN h43 _ _ l820_42.down
  have h41 : p820_41.Prime := MO239499.linkN h42 _ _ l820_41.down
  have h40 : p820_40.Prime := MO239499.linkN h41 _ _ l820_40.down
  have h39 : p820_39.Prime := MO239499.linkN h40 _ _ l820_39.down
  have h38 : p820_38.Prime := MO239499.linkN h39 _ _ l820_38.down
  have h37 : p820_37.Prime := MO239499.linkN h38 _ _ l820_37.down
  have h36 : p820_36.Prime := MO239499.linkN h37 _ _ l820_36.down
  have h35 : p820_35.Prime := MO239499.linkN h36 _ _ l820_35.down
  have h34 : p820_34.Prime := MO239499.linkN h35 _ _ l820_34.down
  have h33 : p820_33.Prime := MO239499.linkN h34 _ _ l820_33.down
  have h32 : p820_32.Prime := MO239499.linkN h33 _ _ l820_32.down
  have h31 : p820_31.Prime := MO239499.linkN h32 _ _ l820_31.down
  have h30 : p820_30.Prime := MO239499.linkN h31 _ _ l820_30.down
  have h29 : p820_29.Prime := MO239499.linkN h30 _ _ l820_29.down
  have h28 : p820_28.Prime := MO239499.linkN h29 _ _ l820_28.down
  have h27 : p820_27.Prime := MO239499.linkN h28 _ _ l820_27.down
  have h26 : p820_26.Prime := MO239499.linkN h27 _ _ l820_26.down
  have h25 : p820_25.Prime := MO239499.linkN h26 _ _ l820_25.down
  have h24 : p820_24.Prime := MO239499.linkN h25 _ _ l820_24.down
  have h23 : p820_23.Prime := MO239499.linkN h24 _ _ l820_23.down
  have h22 : p820_22.Prime := MO239499.linkN h23 _ _ l820_22.down
  have h21 : p820_21.Prime := MO239499.linkN h22 _ _ l820_21.down
  have h20 : p820_20.Prime := MO239499.linkN h21 _ _ l820_20.down
  have h19 : p820_19.Prime := MO239499.linkN h20 _ _ l820_19.down
  have h18 : p820_18.Prime := MO239499.linkN h19 _ _ l820_18.down
  have h17 : p820_17.Prime := MO239499.linkN h18 _ _ l820_17.down
  have h16 : p820_16.Prime := MO239499.linkN h17 _ _ l820_16.down
  have h15 : p820_15.Prime := MO239499.linkN h16 _ _ l820_15.down
  have h14 : p820_14.Prime := MO239499.linkN h15 _ _ l820_14.down
  have h13 : p820_13.Prime := MO239499.linkN h14 _ _ l820_13.down
  have h12 : p820_12.Prime := MO239499.linkN h13 _ _ l820_12.down
  have h11 : p820_11.Prime := MO239499.linkN h12 _ _ l820_11.down
  have h10 : p820_10.Prime := MO239499.linkN h11 _ _ l820_10.down
  have h9 : p820_9.Prime := MO239499.linkN h10 _ _ l820_9.down
  have h8 : p820_8.Prime := MO239499.linkN h9 _ _ l820_8.down
  have h7 : p820_7.Prime := MO239499.linkN h8 _ _ l820_7.down
  have h6 : p820_6.Prime := MO239499.linkN h7 _ _ l820_6.down
  have h5 : p820_5.Prime := MO239499.linkN h6 _ _ l820_5.down
  have h4 : p820_4.Prime := MO239499.linkN h5 _ _ l820_4.down
  have h3 : p820_3.Prime := MO239499.linkN h4 _ _ l820_3.down
  have h2 : p820_2.Prime := MO239499.linkN h3 _ _ l820_2.down
  have h1 : p820_1.Prime := MO239499.linkN h2 _ _ l820_1.down
  have h0 : p820_0.Prime := MO239499.linkN h1 _ _ l820_0.down
  exact h0

set_option maxHeartbeats 0 in
def comp820_3 : PLift (compOK (Nv 820 3) 0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def comp820_9 : PLift (compOK (Nv 820 9) 31 = true) := ⟨by decide +kernel⟩

theorem solve_range (n : ℕ) (hn1 : 669 < n) (hn2 : n ≤ 989) (d : ℕ)
    (hd : d = 3 ∨ d = 7 ∨ d = 9) (hp : (Nv n d).Prime) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d' : ℕ, n - 1 ≤ (Nat.digits 10 q).count d') ∧
      q < Nv n d := by
  by_cases h670 : n = 670
  · subst h670
    rcases hd with rfl | rfl | rfl
    · exact ecppStart_sound 670 3 63 4 start670.down prime670
    · exact absurd hp (comp_sound _ _ comp670_7.down)
    · exact absurd hp (comp_sound _ _ comp670_9.down)
  by_cases h786 : n = 786
  · subst h786
    rcases hd with rfl | rfl | rfl
    · exact absurd hp (comp_sound _ _ comp786_3.down)
    · exact absurd hp (comp_sound _ _ comp786_7.down)
    · exact ecppStart_sound 786 9 184 0 start786.down prime786
  by_cases h820 : n = 820
  · subst h820
    rcases hd with rfl | rfl | rfl
    · exact absurd hp (comp_sound _ _ comp820_3.down)
    · exact ecppStart_sound 820 7 71 4 start820.down prime820
    · exact absurd hp (comp_sound _ _ comp820_9.down)
  by_cases hc0 : n < 676
  · exact absurd hp (chunk_sound 671 5 ws0 chk0.down n d (by omega) hc0 hd)
  by_cases hc1 : n < 681
  · exact absurd hp (chunk_sound 676 5 ws1 chk1.down n d (by omega) hc1 hd)
  by_cases hc2 : n < 686
  · exact absurd hp (chunk_sound 681 5 ws2 chk2.down n d (by omega) hc2 hd)
  by_cases hc3 : n < 691
  · exact absurd hp (chunk_sound 686 5 ws3 chk3.down n d (by omega) hc3 hd)
  by_cases hc4 : n < 696
  · exact absurd hp (chunk_sound 691 5 ws4 chk4.down n d (by omega) hc4 hd)
  by_cases hc5 : n < 701
  · exact absurd hp (chunk_sound 696 5 ws5 chk5.down n d (by omega) hc5 hd)
  by_cases hc6 : n < 706
  · exact absurd hp (chunk_sound 701 5 ws6 chk6.down n d (by omega) hc6 hd)
  by_cases hc7 : n < 711
  · exact absurd hp (chunk_sound 706 5 ws7 chk7.down n d (by omega) hc7 hd)
  by_cases hc8 : n < 716
  · exact absurd hp (chunk_sound 711 5 ws8 chk8.down n d (by omega) hc8 hd)
  by_cases hc9 : n < 721
  · exact absurd hp (chunk_sound 716 5 ws9 chk9.down n d (by omega) hc9 hd)
  by_cases hc10 : n < 726
  · exact absurd hp (chunk_sound 721 5 ws10 chk10.down n d (by omega) hc10 hd)
  by_cases hc11 : n < 731
  · exact absurd hp (chunk_sound 726 5 ws11 chk11.down n d (by omega) hc11 hd)
  by_cases hc12 : n < 736
  · exact absurd hp (chunk_sound 731 5 ws12 chk12.down n d (by omega) hc12 hd)
  by_cases hc13 : n < 741
  · exact absurd hp (chunk_sound 736 5 ws13 chk13.down n d (by omega) hc13 hd)
  by_cases hc14 : n < 746
  · exact absurd hp (chunk_sound 741 5 ws14 chk14.down n d (by omega) hc14 hd)
  by_cases hc15 : n < 751
  · exact absurd hp (chunk_sound 746 5 ws15 chk15.down n d (by omega) hc15 hd)
  by_cases hc16 : n < 756
  · exact absurd hp (chunk_sound 751 5 ws16 chk16.down n d (by omega) hc16 hd)
  by_cases hc17 : n < 761
  · exact absurd hp (chunk_sound 756 5 ws17 chk17.down n d (by omega) hc17 hd)
  by_cases hc18 : n < 766
  · exact absurd hp (chunk_sound 761 5 ws18 chk18.down n d (by omega) hc18 hd)
  by_cases hc19 : n < 771
  · exact absurd hp (chunk_sound 766 5 ws19 chk19.down n d (by omega) hc19 hd)
  by_cases hc20 : n < 776
  · exact absurd hp (chunk_sound 771 5 ws20 chk20.down n d (by omega) hc20 hd)
  by_cases hc21 : n < 781
  · exact absurd hp (chunk_sound 776 5 ws21 chk21.down n d (by omega) hc21 hd)
  by_cases hc22 : n < 786
  · exact absurd hp (chunk_sound 781 5 ws22 chk22.down n d (by omega) hc22 hd)
  by_cases hc23 : n < 792
  · exact absurd hp (chunk_sound 787 5 ws23 chk23.down n d (by omega) hc23 hd)
  by_cases hc24 : n < 797
  · exact absurd hp (chunk_sound 792 5 ws24 chk24.down n d (by omega) hc24 hd)
  by_cases hc25 : n < 802
  · exact absurd hp (chunk_sound 797 5 ws25 chk25.down n d (by omega) hc25 hd)
  by_cases hc26 : n < 807
  · exact absurd hp (chunk_sound 802 5 ws26 chk26.down n d (by omega) hc26 hd)
  by_cases hc27 : n < 812
  · exact absurd hp (chunk_sound 807 5 ws27 chk27.down n d (by omega) hc27 hd)
  by_cases hc28 : n < 817
  · exact absurd hp (chunk_sound 812 5 ws28 chk28.down n d (by omega) hc28 hd)
  by_cases hc29 : n < 820
  · exact absurd hp (chunk_sound 817 3 ws29 chk29.down n d (by omega) hc29 hd)
  by_cases hc30 : n < 826
  · exact absurd hp (chunk_sound 821 5 ws30 chk30.down n d (by omega) hc30 hd)
  by_cases hc31 : n < 831
  · exact absurd hp (chunk_sound 826 5 ws31 chk31.down n d (by omega) hc31 hd)
  by_cases hc32 : n < 836
  · exact absurd hp (chunk_sound 831 5 ws32 chk32.down n d (by omega) hc32 hd)
  by_cases hc33 : n < 841
  · exact absurd hp (chunk_sound 836 5 ws33 chk33.down n d (by omega) hc33 hd)
  by_cases hc34 : n < 846
  · exact absurd hp (chunk_sound 841 5 ws34 chk34.down n d (by omega) hc34 hd)
  by_cases hc35 : n < 851
  · exact absurd hp (chunk_sound 846 5 ws35 chk35.down n d (by omega) hc35 hd)
  by_cases hc36 : n < 856
  · exact absurd hp (chunk_sound 851 5 ws36 chk36.down n d (by omega) hc36 hd)
  by_cases hc37 : n < 861
  · exact absurd hp (chunk_sound 856 5 ws37 chk37.down n d (by omega) hc37 hd)
  by_cases hc38 : n < 866
  · exact absurd hp (chunk_sound 861 5 ws38 chk38.down n d (by omega) hc38 hd)
  by_cases hc39 : n < 871
  · exact absurd hp (chunk_sound 866 5 ws39 chk39.down n d (by omega) hc39 hd)
  by_cases hc40 : n < 876
  · exact absurd hp (chunk_sound 871 5 ws40 chk40.down n d (by omega) hc40 hd)
  by_cases hc41 : n < 881
  · exact absurd hp (chunk_sound 876 5 ws41 chk41.down n d (by omega) hc41 hd)
  by_cases hc42 : n < 886
  · exact absurd hp (chunk_sound 881 5 ws42 chk42.down n d (by omega) hc42 hd)
  by_cases hc43 : n < 891
  · exact absurd hp (chunk_sound 886 5 ws43 chk43.down n d (by omega) hc43 hd)
  by_cases hc44 : n < 896
  · exact absurd hp (chunk_sound 891 5 ws44 chk44.down n d (by omega) hc44 hd)
  by_cases hc45 : n < 901
  · exact absurd hp (chunk_sound 896 5 ws45 chk45.down n d (by omega) hc45 hd)
  by_cases hc46 : n < 906
  · exact absurd hp (chunk_sound 901 5 ws46 chk46.down n d (by omega) hc46 hd)
  by_cases hc47 : n < 911
  · exact absurd hp (chunk_sound 906 5 ws47 chk47.down n d (by omega) hc47 hd)
  by_cases hc48 : n < 916
  · exact absurd hp (chunk_sound 911 5 ws48 chk48.down n d (by omega) hc48 hd)
  by_cases hc49 : n < 921
  · exact absurd hp (chunk_sound 916 5 ws49 chk49.down n d (by omega) hc49 hd)
  by_cases hc50 : n < 926
  · exact absurd hp (chunk_sound 921 5 ws50 chk50.down n d (by omega) hc50 hd)
  by_cases hc51 : n < 931
  · exact absurd hp (chunk_sound 926 5 ws51 chk51.down n d (by omega) hc51 hd)
  by_cases hc52 : n < 936
  · exact absurd hp (chunk_sound 931 5 ws52 chk52.down n d (by omega) hc52 hd)
  by_cases hc53 : n < 941
  · exact absurd hp (chunk_sound 936 5 ws53 chk53.down n d (by omega) hc53 hd)
  by_cases hc54 : n < 946
  · exact absurd hp (chunk_sound 941 5 ws54 chk54.down n d (by omega) hc54 hd)
  by_cases hc55 : n < 951
  · exact absurd hp (chunk_sound 946 5 ws55 chk55.down n d (by omega) hc55 hd)
  by_cases hc56 : n < 956
  · exact absurd hp (chunk_sound 951 5 ws56 chk56.down n d (by omega) hc56 hd)
  by_cases hc57 : n < 961
  · exact absurd hp (chunk_sound 956 5 ws57 chk57.down n d (by omega) hc57 hd)
  by_cases hc58 : n < 966
  · exact absurd hp (chunk_sound 961 5 ws58 chk58.down n d (by omega) hc58 hd)
  by_cases hc59 : n < 971
  · exact absurd hp (chunk_sound 966 5 ws59 chk59.down n d (by omega) hc59 hd)
  by_cases hc60 : n < 976
  · exact absurd hp (chunk_sound 971 5 ws60 chk60.down n d (by omega) hc60 hd)
  by_cases hc61 : n < 981
  · exact absurd hp (chunk_sound 976 5 ws61 chk61.down n d (by omega) hc61 hd)
  by_cases hc62 : n < 986
  · exact absurd hp (chunk_sound 981 5 ws62 chk62.down n d (by omega) hc62 hd)
  exact absurd hp (chunk_sound 986 4 ws63 chk63.down n d (by omega) (by omega) hd)

end A241100C

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 d hd hp
  have hS : (∑ j ∈ Finset.range (n - 1), 10 ^ j) = (10 ^ (n - 1) - 1) / 9 := by
    have := A241100P.geom (n - 1)
    omega
  rw [hS] at hp ⊢
  exact A241100C.solve_range n hn1 hn2 d hd hp
