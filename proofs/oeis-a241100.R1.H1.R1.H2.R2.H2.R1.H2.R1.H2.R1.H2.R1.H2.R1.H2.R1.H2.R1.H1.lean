import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Pampasgras, @survexman, @Alienchisel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb3f572b7cd/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- For 989 < n <= 1223 and d in {3, 7, 9}, all 700 non-prime 1dd...d are certified composite by small
-- prime factors or failing base-2 Fermat tests, and both primes (990,3) and (1072,7) each have a
-- smaller near-repunit prime certified by per-link pure-Nat CM-ECPP (MO239499.linkOKN).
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
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 4200) && (powMod N 4200 2 (N - 1) 1 != 1)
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

def ws0 : List (ℕ × ℕ × ℕ) := [(43, 83, 7529), (13, 5591, 19), (7, 3, 199), (31, 17, 499), (59, 283, 7)]

set_option maxHeartbeats 0 in
def chk0 : PLift ((List.range' 991 5).all (rowCheck 991 ws0) = true) := ⟨by decide +kernel⟩

def ws1 : List (ℕ × ℕ × ℕ) := [(32707, 3, 179), (23, 126473, 1399), (13, 5903, 29), (7, 3, 17), (0, 197, 31)]

set_option maxHeartbeats 0 in
def chk1 : PLift ((List.range' 996 5).all (rowCheck 996 ws1) = true) := ⟨by decide +kernel⟩

def ws2 : List (ℕ × ℕ × ℕ) := [(431, 809, 7), (13799, 3, 311), (109, 467, 127), (13, 571, 0), (7, 3, 23)]

set_option maxHeartbeats 0 in
def chk2 : PLift ((List.range' 1001 5).all (rowCheck 1001 ws2) = true) := ⟨by decide +kernel⟩

def ws3 : List (ℕ × ℕ × ℕ) := [(1999, 0, 38921), (63149, 19, 7), (587, 3, 0), (31, 12547, 881), (13, 17, 19)]

set_option maxHeartbeats 0 in
def chk3 : PLift ((List.range' 1006 5).all (rowCheck 1006 ws3) = true) := ⟨by decide +kernel⟩

def ws4 : List (ℕ × ℕ × ℕ) := [(7, 3, 3361), (43, 0, 251), (313, 29, 7), (0, 3, 3989), (29, 199, 17)]

set_option maxHeartbeats 0 in
def chk4 : PLift ((List.range' 1011 5).all (rowCheck 1011 ws4) = true) := ⟨by decide +kernel⟩

def ws5 : List (ℕ × ℕ × ℕ) := [(13, 0, 151), (7, 3, 487), (197, 263, 0), (23, 0, 7), (641, 3, 59)]

set_option maxHeartbeats 0 in
def chk5 : PLift ((List.range' 1016 5).all (rowCheck 1016 ws5) = true) := ⟨by decide +kernel⟩

def ws6 : List (ℕ × ℕ × ℕ) := [(17, 0, 89), (13, 349, 71), (7, 3, 857), (31, 23, 214141), (157127, 19, 7)]

set_option maxHeartbeats 0 in
def chk6 : PLift ((List.range' 1021 5).all (rowCheck 1021 ws6) = true) := ⟨by decide +kernel⟩

def ws7 : List (ℕ × ℕ × ℕ) := [(0, 3, 29), (3359, 977, 23), (13, 0, 19), (7, 3, 47), (839, 0, 31)]

set_option maxHeartbeats 0 in
def chk7 : PLift ((List.range' 1026 5).all (rowCheck 1026 ws7) = true) := ⟨by decide +kernel⟩

def ws8 : List (ℕ × ℕ × ℕ) := [(409, 0, 7), (16729, 3, 0), (43, 0, 0), (13, 5309, 61), (7, 3, 457)]

set_option maxHeartbeats 0 in
def chk8 : PLift ((List.range' 1031 5).all (rowCheck 1031 ws8) = true) := ⟨by decide +kernel⟩

def ws9 : List (ℕ × ℕ × ℕ) := [(9067, 61, 0), (17, 0, 7), (12653, 3, 1609), (31, 0, 433), (13, 0, 0)]

set_option maxHeartbeats 0 in
def chk9 : PLift ((List.range' 1036 5).all (rowCheck 1036 ws9) = true) := ⟨by decide +kernel⟩

def ws10 : List (ℕ × ℕ × ℕ) := [(7, 3, 337), (0, 17, 219799), (29, 19, 7), (0, 3, 631), (47, 311, 31)]

set_option maxHeartbeats 0 in
def chk10 : PLift ((List.range' 1041 5).all (rowCheck 1041 ws10) = true) := ⟨by decide +kernel⟩

def ws11 : List (ℕ × ℕ × ℕ) := [(13, 23, 19), (7, 3, 17), (10243, 336247, 0), (23371, 727, 7), (17359, 3, 38261)]

set_option maxHeartbeats 0 in
def chk11 : PLift ((List.range' 1046 5).all (rowCheck 1046 ws11) = true) := ⟨by decide +kernel⟩

def ws12 : List (ℕ × ℕ × ℕ) := [(5821, 149, 8191), (13, 0, 220559), (7, 3, 593), (31, 97, 29), (467, 233, 7)]

set_option maxHeartbeats 0 in
def chk12 : PLift ((List.range' 1051 5).all (rowCheck 1051 ws12) = true) := ⟨by decide +kernel⟩

def ws13 : List (ℕ × ℕ × ℕ) := [(151, 3, 89209), (307, 0, 71), (13, 17, 4441), (7, 3, 0), (0, 0, 31)]

set_option maxHeartbeats 0 in
def chk13 : PLift ((List.range' 1056 5).all (rowCheck 1056 ws13) = true) := ⟨by decide +kernel⟩

def ws14 : List (ℕ × ℕ × ℕ) := [(67, 19, 7), (563, 3, 251), (23, 0, 17), (13, 499, 19), (7, 3, 89)]

set_option maxHeartbeats 0 in
def chk14 : PLift ((List.range' 1061 5).all (rowCheck 1061 ws14) = true) := ⟨by decide +kernel⟩

def ws15 : List (ℕ × ℕ × ℕ) := [(5711, 787, 0), (823, 0, 7), (0, 3, 149), (17, 29, 113), (13, 373, 3121)]

set_option maxHeartbeats 0 in
def chk15 : PLift ((List.range' 1066 5).all (rowCheck 1066 ws15) = true) := ⟨by decide +kernel⟩

def ws16 : List (ℕ × ℕ × ℕ) := [(7, 3, 23)]

set_option maxHeartbeats 0 in
def chk16 : PLift ((List.range' 1071 1).all (rowCheck 1071 ws16) = true) := ⟨by decide +kernel⟩

def ws17 : List (ℕ × ℕ × ℕ) := [(89, 83, 7), (1723, 3, 1759), (43, 0, 31), (13, 613, 0), (7, 3, 167)]

set_option maxHeartbeats 0 in
def chk17 : PLift ((List.range' 1073 5).all (rowCheck 1073 ws17) = true) := ⟨by decide +kernel⟩

def ws18 : List (ℕ × ℕ × ℕ) := [(0, 0, 59), (761, 19, 7), (809, 3, 19979), (127, 167, 0), (13, 0, 19)]

set_option maxHeartbeats 0 in
def chk18 : PLift ((List.range' 1078 5).all (rowCheck 1078 ws18) = true) := ⟨by decide +kernel⟩

def ws19 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 3739, 6581), (17, 0, 7), (0, 3, 0), (229, 227, 127)]

set_option maxHeartbeats 0 in
def chk19 : PLift ((List.range' 1083 5).all (rowCheck 1083 ws19) = true) := ⟨by decide +kernel⟩

def ws20 : List (ℕ × ℕ × ℕ) := [(13, 0, 131), (7, 3, 56737), (2969, 17, 31), (47, 32987, 7), (0, 3, 71)]

set_option maxHeartbeats 0 in
def chk20 : PLift ((List.range' 1088 5).all (rowCheck 1088 ws20) = true) := ⟨by decide +kernel⟩

def ws21 : List (ℕ × ℕ × ℕ) := [(0, 877, 23), (13, 743, 61), (7, 3, 17), (43, 61, 109), (13259, 19, 7)]

set_option maxHeartbeats 0 in
def chk21 : PLift ((List.range' 1093 5).all (rowCheck 1093 ws21) = true) := ⟨by decide +kernel⟩

def ws22 : List (ℕ × ℕ × ℕ) := [(71, 3, 2221), (29, 1151, 165799), (13, 269, 19), (7, 3, 8233), (157, 18149, 2969)]

set_option maxHeartbeats 0 in
def chk22 : PLift ((List.range' 1098 5).all (rowCheck 1098 ws22) = true) := ⟨by decide +kernel⟩

def ws23 : List (ℕ × ℕ × ℕ) := [(401, 647, 7), (33329, 3, 0), (83, 59, 31), (13, 17, 5839), (7, 3, 3407)]

set_option maxHeartbeats 0 in
def chk23 : PLift ((List.range' 1103 5).all (rowCheck 1103 ws23) = true) := ⟨by decide +kernel⟩

def ws24 : List (ℕ × ℕ × ℕ) := [(0, 719, 2749), (0, 0, 7), (3511, 3, 29), (59, 327827, 17), (13, 23, 251)]

set_option maxHeartbeats 0 in
def chk24 : PLift ((List.range' 1108 5).all (rowCheck 1108 ws24) = true) := ⟨by decide +kernel⟩

def ws25 : List (ℕ × ℕ × ℕ) := [(7, 3, 25121), (31, 83, 229), (1361, 19, 7), (197, 3, 0), (17, 0, 1801)]

set_option maxHeartbeats 0 in
def chk25 : PLift ((List.range' 1113 5).all (rowCheck 1113 ws25) = true) := ⟨by decide +kernel⟩

def ws26 : List (ℕ × ℕ × ℕ) := [(13, 33037, 19), (7, 3, 0), (0, 10709, 31), (257, 109, 7), (293, 3, 150211)]

set_option maxHeartbeats 0 in
def chk26 : PLift ((List.range' 1118 5).all (rowCheck 1118 ws26) = true) := ⟨by decide +kernel⟩

def ws27 : List (ℕ × ℕ × ℕ) := [(127, 0, 181201), (13, 1741, 0), (7, 3, 40169), (0, 0, 0), (29, 613, 7)]

set_option maxHeartbeats 0 in
def chk27 : PLift ((List.range' 1123 5).all (rowCheck 1123 ws27) = true) := ⟨by decide +kernel⟩

def ws28 : List (ℕ × ℕ × ℕ) := [(877, 3, 181), (23, 983, 127), (13, 1109, 10529), (7, 3, 2287), (14479, 0, 1471)]

set_option maxHeartbeats 0 in
def chk28 : PLift ((List.range' 1128 5).all (rowCheck 1128 ws28) = true) := ⟨by decide +kernel⟩

def ws29 : List (ℕ × ℕ × ℕ) := [(17, 19, 7), (191, 3, 0), (131, 121633, 31), (13, 283, 19), (7, 3, 23)]

set_option maxHeartbeats 0 in
def chk29 : PLift ((List.range' 1133 5).all (rowCheck 1133 ws29) = true) := ⟨by decide +kernel⟩

def ws30 : List (ℕ × ℕ × ℕ) := [(43, 17, 29), (55411, 0, 7), (643, 3, 86629), (1579, 0, 0), (13, 0, 691)]

set_option maxHeartbeats 0 in
def chk30 : PLift ((List.range' 1138 5).all (rowCheck 1138 ws30) = true) := ⟨by decide +kernel⟩

def ws31 : List (ℕ × ℕ × ℕ) := [(7, 3, 17), (31, 10433, 839), (163, 0, 7), (83, 3, 431), (0, 1063, 0)]

set_option maxHeartbeats 0 in
def chk31 : PLift ((List.range' 1143 5).all (rowCheck 1143 ws31) = true) := ⟨by decide +kernel⟩

def ws32 : List (ℕ × ℕ × ℕ) := [(13, 0, 0), (7, 3, 0), (0, 97, 31), (23, 19, 7), (373, 3, 401)]

set_option maxHeartbeats 0 in
def chk32 : PLift ((List.range' 1148 5).all (rowCheck 1148 ws32) = true) := ⟨by decide +kernel⟩

def ws33 : List (ℕ × ℕ × ℕ) := [(89087, 29, 89), (13, 17, 19), (7, 3, 263), (0, 23, 0), (167, 0, 7)]

set_option maxHeartbeats 0 in
def chk33 : PLift ((List.range' 1153 5).all (rowCheck 1153 ws33) = true) := ⟨by decide +kernel⟩

def ws34 : List (ℕ × ℕ × ℕ) := [(14951, 3, 0), (31, 0, 17), (13, 563, 0), (7, 3, 0), (283, 108089, 71)]

set_option maxHeartbeats 0 in
def chk34 : PLift ((List.range' 1158 5).all (rowCheck 1158 ws34) = true) := ⟨by decide +kernel⟩

def ws35 : List (ℕ × ℕ × ℕ) := [(1109, 59, 7), (0, 3, 261451), (17, 0, 31), (13, 2647, 29), (7, 3, 47)]

set_option maxHeartbeats 0 in
def chk35 : PLift ((List.range' 1163 5).all (rowCheck 1163 ws35) = true) := ⟨by decide +kernel⟩

def ws36 : List (ℕ × ℕ × ℕ) := [(71, 401, 659), (59, 19, 7), (2729, 3, 0), (1187, 223, 127), (13, 1301, 19)]

set_option maxHeartbeats 0 in
def chk36 : PLift ((List.range' 1168 5).all (rowCheck 1168 ws36) = true) := ⟨by decide +kernel⟩

def ws37 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (31, 0, 179), (181, 4871, 7), (204707, 3, 0), (8713, 0, 0)]

set_option maxHeartbeats 0 in
def chk37 : PLift ((List.range' 1173 5).all (rowCheck 1173 ws37) = true) := ⟨by decide +kernel⟩

def ws38 : List (ℕ × ℕ × ℕ) := [(13, 23, 0), (7, 3, 0), (43, 857, 31), (17, 29, 7), (25471, 3, 11161)]

set_option maxHeartbeats 0 in
def chk38 : PLift ((List.range' 1178 5).all (rowCheck 1178 ws38) = true) := ⟨by decide +kernel⟩

def ws39 : List (ℕ × ℕ × ℕ) := [(29, 0, 56873), (13, 0, 0), (7, 3, 191), (0, 17, 2381), (83, 19, 7)]

set_option maxHeartbeats 0 in
def chk39 : PLift ((List.range' 1183 5).all (rowCheck 1183 ws39) = true) := ⟨by decide +kernel⟩

def ws40 : List (ℕ × ℕ × ℕ) := [(1279, 3, 0), (31, 0, 5351), (13, 0, 19), (7, 3, 17), (0, 0, 165779)]

set_option maxHeartbeats 0 in
def chk40 : PLift ((List.range' 1188 5).all (rowCheck 1188 ws40) = true) := ⟨by decide +kernel⟩

def ws41 : List (ℕ × ℕ × ℕ) := [(67, 6803, 7), (11719, 3, 29), (23, 439, 31), (13, 83, 0), (7, 3, 71)]

set_option maxHeartbeats 0 in
def chk41 : PLift ((List.range' 1193 5).all (rowCheck 1193 ws41) = true) := ⟨by decide +kernel⟩

def ws42 : List (ℕ × ℕ × ℕ) := [(2347, 0, 0), (5147, 149, 7), (0, 3, 4861), (43, 0, 257), (13, 17, 0)]

set_option maxHeartbeats 0 in
def chk42 : PLift ((List.range' 1198 5).all (rowCheck 1198 ws42) = true) := ⟨by decide +kernel⟩

def ws43 : List (ℕ × ℕ × ℕ) := [(7, 3, 23), (31, 0, 109), (89, 19, 7), (151, 3, 419), (127, 47, 17)]

set_option maxHeartbeats 0 in
def chk43 : PLift ((List.range' 1203 5).all (rowCheck 1203 ws43) = true) := ⟨by decide +kernel⟩

def ws44 : List (ℕ × ℕ × ℕ) := [(13, 2393, 19), (7, 3, 62929), (307, 302317, 31), (29, 0, 7), (523, 3, 251)]

set_option maxHeartbeats 0 in
def chk44 : PLift ((List.range' 1208 5).all (rowCheck 1208 ws44) = true) := ⟨by decide +kernel⟩

def ws45 : List (ℕ × ℕ × ℕ) := [(17, 199, 47), (13, 229, 61), (7, 3, 1697), (431, 61, 149), (23, 0, 7)]

set_option maxHeartbeats 0 in
def chk45 : PLift ((List.range' 1213 5).all (rowCheck 1213 ws45) = true) := ⟨by decide +kernel⟩

def ws46 : List (ℕ × ℕ × ℕ) := [(146347, 3, 131), (31, 1289, 0), (13, 0, 0), (7, 3, 17791), (43, 23, 29)]

set_option maxHeartbeats 0 in
def chk46 : PLift ((List.range' 1218 5).all (rowCheck 1218 ws46) = true) := ⟨by decide +kernel⟩

def ws47 : List (ℕ × ℕ × ℕ) := [(251, 19, 7)]

set_option maxHeartbeats 0 in
def chk47 : PLift ((List.range' 1223 1).all (rowCheck 1223 ws47) = true) := ⟨by decide +kernel⟩

abbrev p990_0 : ℕ := qv 990 12 3
abbrev p990_1 : ℕ := 0x11141145f4e715feb7969ac02033c83582678de9dea8e632769ab61ea183d1fafc4fc18e1945c31ba8a524e58065c4b3abef7d8361d80f3e9ea81d073bf43f39b47eb0895183eac781bcaafd69e95ff9b5bb526053910730ad2383e29608062aa7cf90a0874272909ab46394fbef8d83fd8414d7d8c9fbee79c912288488a725e17ac7f4a2827ef1b98b88d2dbce5f91142706d0e3569e01b10b1c4f3eafdc12b022f9f2520ab66ae932d0c09a5a0357e30a4ae75770050f2a476d8846ac79e513117b9c35aa0d94f475a00aa910bda042dd8c8adbe7fdf9df2e0615d7f2bbac39449abb530d0a2ed598ac59db71298653a9736f4ee0fce042ddc0584546d4ebfc2da57ed5df15a04a26e0a0788c0b9704f7bfd8231ee7a98921e44c20dbc6f7a81ac0248ac5769d45e0f9cbb6413d6059b67a5e6b6f9909761cf7fed51ec0d485529d62c65d6ad8ce0b55bdd5fdf9fc07c841ef09ae6a4162cb4bd60831c9919c1a64250133f661b8767cbe1dc90f044739410d4c00c94e0aaf186edb8fd1a3e7c0a291c109a545071a67de60541d1dd83
abbrev p990_2 : ℕ := 0x8b054076cc12586965e06e18c2d03cc936c81d8699526b03564f46ade79079eb17b07cfebb7f0c281b80bd922be1bb8d3c141098531d0f6c168573d90b9ed59d53267e455a8bdd578a3d4ed70a6bb2377d1db6e81787aede77752f7cb7c976203e418c6493d4aed10b481701848a31f5d1c2b0d44c2ce7f00f01e3746f31603c09a48058a9b367ed2d8a7f1854535f944fbe9234d187b7947ad49a9de92dcfa346905ea12b6858083fd2e91d791f289d09d1de57fbb496a2cddc14f934eeb57b038391321928933353ad0dcef3397b7d003cf5a69df967a3b620d6ec0807bdfa42a0a3b16d91e30e7f460ddaece199e19e6dbf9983c94b53512aa639e2e8736b01ec088174155b64a06f8c3e7226834910b60f41e57dc6f411f0b218aa396aa3ac44fc3fcb0ba7cb8f8bc2500cc03a09dd118824eb8174bbf947eaf9d55c1018462df3dda0bf20164513e1536ebf3bc3914849485405241f0a8f936aa9242e7fe320666fd6f58a4c178c08557d30e63312877d4f95a5e002850705b8a825c2b6aac8a54902b946024c33d2177
abbrev p990_3 : ℕ := 0x13ca821ccc9519ca50c5a8640ba5a2828104d232faabf5c07be5d84e91c95483d6d0459d17aabb951a3af8b6d0c149a4b5855d947e25ce29a72b851f0167b8c3cac74dcd9560e48998e4d13f52185f20b4ac12c73f2d42daf226400f7a26930159f907fe16d32597ba2419e9151c526bcffd892cfe23816ebab4fee3e8f70c98c2210721ba21281982044533674b1cdffa44e9a4a65a499ca120cb1814f3d63c9d1aa372cd69c98d38bdc1059575dc917f7e6ee06ddc47b2ab9883f6eb19559770258586cb3e18c5473591d11507f67cd64516452bfd62d5ceffba537203da2c4e45731ee5caae6e2fc694c4b4da8f53d8af2f10b68f4468668e84621a1cae62d763f7cf9f2ea364fc8043f5c24d89782561012cbc83178b49799ae78fd9298c84367c6712438d5b0231dcc868b3ab119b77e0d13eb763757ce1dd6443288113c4a1d5dddae7bdf8c05672fb01b1947b437a05a7aeb94c39198abc2f6b72ac5f4393e4980812faee85d52fcdcde31b2510f43192def64602bd4830e839d6162ea7e86fdf55fb5279f66e43
abbrev p990_4 : ℕ := 0x1c02d7a52243047adfa7c3b1834ddb919be425c9d56dcf2c6238bf816cdb233a5502af4f368ccd575d8fcb3a4c6f82f1f72f0bf77f69b2bd84c083cc5908466f29f84abc013e4cd5dab26daf6cf06d298356f86ebef7b35ddde3b188b99f820ac23798ab61f0fe2f61ae684138f27aab5844b1dfca69ce038253da568ff629891f7f3e48db8fb3b669d207b6f92961a89229467060be1014b4a32df47073d3c078738bde75b454fe5e1b9ad57b4170cb194a6340d41a9489877a45a7c786c0f84e0d1f5a1cf9e247d51319f65c3b01f1cd5c6c144b656e6f9f1d5ee65c07de7baf3cffda85f6dd4381ebc69e2e5461c52bc50adb63daca34f3a2d863a905fcf4b5a9e0fc065fe9893d53cab0d56e6b6f2e7acd3838432fec04f3d1b72ec182d883ddafd0fd471662cf3746b4a685d7093c91b22e11fe23c4407dcf7a21d288268f96458acdd67032fd6a3a6c5cc744c179a62591f66017a10c38ec45280fb5ff8849b75f942bb6b842f2adfb36b2978ff64265c990091bcfaeb5062c71c29bd2f153a788dfc0d78c6a9
abbrev p990_5 : ℕ := 0x149bd3efd5b1483fb111a55c737a65a57f4f12a0b7a0ce6e8992443bb9e7909846d6dc0553b7f36a7e17c7fe3f85ec36d1835d0f3a672acc00beef084d5f9d9dc2c5c89b1c719700fa7a6b6f211bc72a83c4fc08af5cc1e135a3af88bc42963ca6b5633309a958ac0bb4f10a1ea986178c6dbaf146f54bf484fc7b28cb85cff477de254540d3e6e14247b04a6a766b4609054d32fed8d54d2d4cf1f090575839b462e3c0a1990f215ad1112b12cec77ea2a602b83ed68038c3d220b4d9e13c51fad4dfa90f8dc05cd4d1dd412710ec60f6e3dd64ebfb7dcd7cc736080e84002c90233227c0509d87a47fa8d02580cf18e941e689e17877dc92a3e87649cf0633d71d946d51dea0aa9abbb4e7a43359366b76d2391acbc4bfc3639f556579399dc975fbbbfec1cb242db7cf3b59df7e37d0fe3a958b4cbe43712a95b1675fa4205233e9db6593201a98b1ef3b6d076617684677bab95c572abf5e34a97f4af7495e4abaf03a534e96d134425f1b38da59a8c58252ec4b9fba3deaccca983c9911f20ec3263679dd
abbrev p990_6 : ℕ := 0x204e34871bb909021ca1f2dd737fcd1d3bc3d9ff0f2c867dd2ae012748f2b537b0e9eb64e4ef42379d18f5964ca0456d87f197a158480387c5fb9fd1969c7cc32d571c197432cbf649bc989383a8c39b35212d9327a7dda406f0ddbef838cc9986a5d9135a8a2e08d4b009751bda50df4a52d179a380323a79bafc2e98a9012e6053babff6d154b3a24a0d2ceca5b905896d18d975d7ba023a31a4c1b3dab7cfe074352fb54fd2f2fc4cd64f5d22b692fdc9d6a91ccaf8bf2e857203afb927c85d06d0090f0583ab02d5be8030c77c513654134e8b41a6dc3e1433e0657de61d8daa5eabdb856c3af9ebd389d266098387d8277d8221266ebd5b06f1479e487c5fd191dfd39276b6c49e9186208214625db5cc74524aa36c853685a2308b5799e83bb58526fd393db338a8dedf08952b8514f494dc6b54b71bddbf7be8d8338c53701956ba7d4be91116d00dc4cf798d9bd21b977be959292f0e08c0280b6c8860cceeb0e8e184df5ddfc76bfcb08ebc37d830f58ffe30bf54bf1a7266cc1d10a78698f
abbrev p990_7 : ℕ := 0x1fd176cadc88b1d750376f4edb28268572e73d90ad6d2c28b5f48404052e1a4a25cad176289424686dd2ba5ae101a5a2f5e78789f74f78d3e65082a656706105e61d2162623951f177f3fac98ac7005f3cd648038f1e0752f3efa1b3364ea5833507803c7ba1552c382a71afa19b17418c4198ef24af76b58150607335c63a4ff9228254f773dd643827bc818eb6bac6d9adeed2af78f5f9635b89288befa46b395cc2c445a69563f32a94471e8ee3e47e85b0731465d0c2969e09eca151849e67a1e25b4154d594846c631af5b65651d48b5c9758f527af63b100299fd602b68dbaa5cbe7d6d31a396095db7c12db3ab45f5ca2e2da422f514cb9f2501aacb56371bb04c2b4bda2fa05f975ca5a69a2948168eec3edbc9c8da209865bfb5a6e8c9340960401a7c1eba534ec56527b6e01c1a7534bd304cbdfdeb35f3daf36ac06bd4b868f9b494c2322b164368b5f33047a9aad309af09dc48f98940227c0e50240953941bc7647266f2918f1fe58fc1b4a43b544feb
abbrev p990_8 : ℕ := 0xf542581366769ace1d35a18555790569bade98c9c3ed3fcf23b925c82bb3c83c8694d50d6794d74f0a41c7f3dbfed3b81bef4d2267867c1af766dc5a796c06ca4665feed8f25b57fcc55f6cc9c683cb71412c734f6e924098f5a398aab221be57303404a7296f7ea871f918b35e36c7cd1961c9d61d43783f4989677c8a605f40e0d9ec4ba03ff28d8f39136421553591431faf8f75cb56530b0966aa932e3d83b976bbaff965b86b9cc1c38598a3e48345b6e50dde3e68c232cab0d5d396a65d4f6f28ad13e43514ed07046e3d816366a7c43568c294a223aaa512911f0d335963eefb50ef7568067bab6c9b79d8cdc669cec2894aff66cc8020ff842d757bd0ad991ad616b7975325fbe89a61e49b6605edbd497d8b8863d6a9dbe47875051a1cf12e10ab1783a65436535b08580d5f03e37735878b792f7294a502778ec7b2bfbe089d78b7f908126cbb9be102a9039347dea6d36b425a54f7c72c06cd700c254ccba10f67cb78d
abbrev p990_9 : ℕ := 0x1544e2de4cdff7396b4ab8ac844a52557bbd46d523b8ff4a288fb59317e8bd6b3b8a7a8a873f8d77f03d34b8e06ee6a735114898d65533b1dc90e603aef3dc8351b9c177cf5cc41e821c44942c16ea355712f8fe5966c6c478a8c73eaba1d4a16d2ec3aae1014c4e9d68b8ad06c12a03e2ffd61496032408ab10b38d827c034a95af51105dd55542acd49a1f11865bde1956e481d1765945220ded218815104a40d4efac5070f10afd617bdb42bc3493ca4397c9f7c57b016645dec053bcafe06ee9c942d2555b68701de0a476a1f212a6c17ca34ba6eb493bde19da4c011075fa590de8e443bb753bec0c7125deffe13641fb3f55f2f56eade65668f6e2f3d0cfb679b4d78b884793577d78c5d02c16397e4f59fa4900ed13fff202fd97f4bee595975198f1fa30c2a1ce3a3e95c39378ee9441435a7b27410c4a332a4523366ff9e0dabca03643d113f85d2acfcc132a621dd93c2fbaffc81039baefecfb311d8a7692117db52f
abbrev p990_10 : ℕ := 0x7aa04807ad4d072bd5455035c9987fdd4fafcc3a023ac3c24ddf4a18e8139499dafc5759815fff1906ce5b523c3281ee2460daed1cb25cb1d758c1c4346d31ea1a63b665606e5b72b421b477a2a5abef7e5814aeb4ffb9794acf95ab5b46703bc0d2859dc8da1a7fba4a4a6378a0c1f3802a4c000b9a062f96cbced8efb7a5408fc2c414386c66aadd94149bcab8fcbc942a59fdbc5a907a33b51310a5267ed889f115613c0a62200e72733f5e7b4b76d9dcba0f4f6dceb7e7b4c24302f59475932e6482ab965dcb46ebdfb1910ba5c4ad4274091a8cb474fbe18b1edae8103fcfa377c118bb9c86d12edf2bd85e212fdcbca1a4cef80a88ac1681ee3d7a7f4cf7e611a8cf44cb74aec363acd2cd0a613368b7db7335245e279942a5a4ba253be75ac58efd17cb1172bed3f61b4286b92f44a5fa89932f54cbabd7725c62309d49b6c5d484ffdf0caf52cf7ed2a3af6c7fb7c56e885f797dc08c38f055dd477e47e2eabc5d87
abbrev p990_11 : ℕ := 0x16f22d2910bd4760c6664f1626d57e79890988db8ac9af513113f70f4c18c908cc01b97c476f06dda38f8954d6e0414adb9383330d74fa55c6fb2756ed56a20509575c7ba416439f81b7ae44bbebccb175d706161b7eb7b0ab165efbf7b380a31fb98d83d6ec27bd616903188c6977c72972fa3d7d598055ffc3562e91d7f2b6fb3f7a68ef447c4db35472a7de2037b685cfaee18f922bef2c677805801e680bbfc870c3dde19b213803f78e4096b0281c16d94cd535a1191d41fb4011ecaef9de652d89e33f690934a6931871354d509fc81b9eec0d061818b217eabf0c5ca4cd87cdba4d6895754b5c24e912339584de8d00910b7ec1bea96262940e47fddc88608187a47485f63a39ef901a23c7fda48b98fc1f00f2159a67e8e6d0e6b1e0b055947cf55c078c78067b0a2d3b9f109ff0bb67bb98e1c923245344f0bb6d0ab8e4933eea9220ec80355e1a43a32e1634a2cec10a6422f6825b99b0271acfa528b94a4f
abbrev p990_12 : ℕ := 0x2685ec47c6b0e7e5cf4d4cdfdba030a501df5f6e028782d3e926ca8f76ea6aed7ae8bde58de2315a7f89b397537fae3a0c8fe0db2df718ab7fd9a4ea2effc6f3a7474d61f39b65a5829ba686dbf4a5609958d5fd6652c96a497080d37b649aca5a757393f8000cfe76280cf65968b0f4f73b53602d13a66e1f0741200aa661e451f22a4adca4662f808a6b21a4c40ebb992aef4ce23d9e7699314a5a15071bf63d7dbc6614f19e7a08434f141fbb7b8733895d90cbaa9f09195f9e82699029fedf05a9af3146e3d50f4eff6af89fbc282f3bbf2e14ecb5462acb0517686dca8b79d174e600552b4ef607c4b407f101750bf02a663e9bdc9d957755c0e0ca2bea30d4c7b08e5fbb6ca924ddc7b1f8fa2bc7c1d69fcd5539e710d43d39e7a46c1ca75b0be5378674b340f5acac8a633b98e1d97158f02809d4ed54b7658070d5057f4f31019bb3266473c9f3c62a30aaf012eb754ecc64a82a723c55adfa811d85ff95
abbrev p990_13 : ℕ := 0x56dfce2c8b700f21dd5b4bc3f4449c5118557a62625b8d0f03104f7cfb6e891078dde63401f51231f17ae43c9a15d02f53c3a5dbc6dfc60830ec2042a87ae50ccf920a37d40e1be71c67f818d75593128e0fed3b3e66c76782a249a82214297e67bb09fafa9537708078c355c944408fafc2dc11c4bf489d372a20425682205e070372692b0daa1b78add00a54b9dc24c2fce6e023c76eac675bf5f9dc3eb85ba99db6495a3ed49497eeb9e3ca81c0d5014e85590b40d68e115f127946bca012989833892542762e8fbc796d2f84f39abb4d9ceb95af4e9bb680a275d82505dbb87b2735f8676d477c061e070c368c0f0c7d8eae98d0b20e9df3eb449bc9c863f7505d978daeb410519ac449f87b9c3c333a872b4e627516ec1ec1b8f0cbb37296e1d9af7a9d6abcf89924d77d1fa03834ef2af56daaa0b8485ab62bf12d19e1e10963e558389fe4592350ddffab4ee2927d0e76e82d4fe0be012a6e6f22ba7
abbrev p990_14 : ℕ := 0x1fa2b4aefdf9777d956ecf7b6e6fa74309f4283264a2fa31e4b6309c3724f977fa7d3b6e57619e7a55c03bceb1bced7ed838ae038f6e418f2e95594ffd42f7474e22f929163bc2c96ad84bc77f9353c81f57018a7796add938acb6ae1d293558a30af05591827223deab6e18af41467c6d28bbedb541a6a44fcf3fd23d5ce7bc4703cde57a6003ae3cb25df7617e4f70129142f57d8d72f42144cf8f0fbf7161d59e4d4e0ea7d024a1a8de17f5428cdc25eea69e9d6c131f4eecf74e3572240f1f91a0e3f8db4fc869b63d633399b371b083436a9b9e1c39da53fc27b3c2342e01fc1d878bc540e64d388722a8fcae57836a44abf4bf2036d176c98bc2dbffe2aa31c37ed3a8e16575ee6d067fcbe20cfef6dbd884ec85cc651d14a8e7847c03c1b6d68e0b4ac98bb613fdb261768cf72baffe85d8a06b31eb1eb615287e0111de20d48fac1fab30c14595a07efc24513d1256332e742df9bc415d2fe28eb
abbrev p990_15 : ℕ := 0x16c8029d0cc48945801959ace8409d9915baa8f70de9720d00ba1a9d70a6126e0320d462bcf9ec08f0a1afa6fab1faebbc26d855227918364549659c1661e8427ffc58530d15b8c30b9b30dd1ea4984ea3d6cd6b6bdcecae886258b9552ea18091ec599d6faa5ee7ae19bd9123e334034e3d71128714ebde6aace8a69301c19d6e911037936217662900af77b0a4c640fbe94e20d3c745478f57a1f9a3846b42384760623038e19ec1c1746ed494330c593b71aa01fe27adad637b9decab4246e86c0bdc7c8c70ece8053a18b12f4bc9e6f0bc4edc10e3c4ae9f0021d2605701b9b4c9c996cc8f26b5f59ff6f2081401816a01f7b0b7b00aef78405849858c47f414e3d773272564cd335a946bbc808f0b6ae863b53dc458e9246d470ad692a3c23e019e3f1076f82691965e8e7bea12de0c9e239925005d23efa526dde64dc191218e18cbcacbd0548cf01e182b22aab925f671d162045076a349f
abbrev p990_16 : ℕ := 0xd18674cb0fbf705814a6e157066e7accc77dc4be302edb5ea9fba37d0f3b8b3edf7c0f69c10fc0c0718fc6c22ed80c50584e504dae411d9b98f27dd494050c3d9663aaad8c917df1ffc05af7d1cb653939de0306a018e803430a45a20191aa6cff12959af9f3d20da9f33804165b2d8ca0e49edd07b86faf86bb3ea57821a274b3f655eef81b690ef76d4fd081baf4aaed44317d894be0d2310050f0f4b6b8025826ed232bc84e69950f25d73157ccb206b80643b10eb0b93113d2a5a7f8f858b272bbb729b79c7e3701ee2724930f45e04064eb08eee057f745f4e56ac9646a6322919b85e4597e3933a6d8204f272bd83a0f595cbec1eb5eeffe97924e0260e72b8488351e1bb16b0eaa8326a31fa8a34282af550afe1143b3fd1a6bbac3a619aa1fc5915218a3ffd4ad44e98294a12d6ff7cf3b4edde97c52090bd857b75545b915bfbd4325f52ca7df159e6621b708b439d04945ed3f
abbrev p990_17 : ℕ := 0x1b101d77c205843671551ea99ecced260680911f1ded3c40e3f175006079622dd32dae77085cad4a4acea034fe5d70b6841f72a0363685e2b53fda1824cb925b930a0016d439675349265a53af31fd00ab0db42081fc7a13ea1afbdbc101ec445c4823fef78a1cc1191fa20262853887f18130ffcd1cbc61606e56ccb8e1bb4adc0f974e09b4215b8b7619c828b22d13adf105164345c8b212ef235a55bb377e1dac7185280ee68ddb09686420496cbaae13bc2c629727762d7abc6c147802813ad06a95daf36d4740941024964be3be60f26072901637fe9b37ea7e5c643fa2ce30ff7e1ebe37865c425b60fb94bee35eb8ae79751302619729c4466e46e8a600af149303a575f35eeeb1f577d03832609544a421e279effa84825d80c93d26009bb021a049fceb5160e1b6a2b28a36bb60a7fe271ccc3d7da6c57ccebec619ef3d75e005a318bb9123ac9c2c245d5ffac18381f
abbrev p990_18 : ℕ := 0x2c48d5ad86e06688e213c1caeb2209f5e898e91d8e0c288ed94c57c1d297473afd052191408bc024f793972ed4acf9294f10fda24aa73eb51bb34454fcd55943d53dcb84dc6c5a471cb33e4b44dcfa6bab4262b0832f66e509fa181d4813baa7220abf1cb65811e0829857591b3a1983d9d4099fbe3e828f0ceb37ba6f90d419be9c2f7d9c7208d5b0352080354e6795d4215d6abd311c6f0bfe9bcbf19f21c1fbfd8e3d5a484dd8c55650b4ed2bc0f6681ba37006ae27218b99d8eddccfa2b4980fea5737008adbdfb2f3fb33ebf0a5e49d6fec584a072d538a8e2eb409c95af5105f475678a3de625980da8f81a087c13358711dafa17c25403562c1765423bda93d35cefa2ccbcb2d4d4fd1c672e43f984ed37a82376b894365818d07ef7e1562cce9ff5d0ce7d210e6a36d3288df7e567e75c09f73cd9d465b20b19def38ee7c5f33856cf13bb8113f61a59901
abbrev p990_19 : ℕ := 0x29b66cefae100d7c7265af7841baeac28b4e85d11f8dadd968093ecfcb4d71474dd2c62cc826f71e5c4c747a7639814e4ed9eaf11f35f5f4e1cf7912edfe628583a5b2e8845f6e1ae5b5059fe68d794e1fad55d56320818d46bcf934e24a68ac2dea31c02fe62457875eb3403f61c4ed36fa8463bfbc8ba179566e7ecbcf42c78f400759128f286c743cbe98b08296d0e369ae9391c83095ea8eee33bbfd99a8f04cdf9bf82237cc022546f30701543172ebeea1b97d9ca5daf7c1cf66a6674e21dfbeff14c96859716248c3ac656ac2d1a133a3642469370a4991a80551ade54da9954dc6a0dc492c4e1d868ca2b051fe98a02c8f33408fb6b21a8be17342a10cadb0c787bf8ee185754751d80eb59e05861f30f2aa750136841971825c6052f4035ec08fba74ea7cca35f635f470ce4e1443ad619adfa43bc653de9b005fdadc6690f98613a8211e411
abbrev p990_20 : ℕ := 0xe823c26d85ea084544fe3fd4e83cc172552f6e4908a52baec88c7ef3b955f0dabc3bf5d7d453490201a97d18d4ba769268e948063e63f4a0bc2996ac215b2f6c99dceecb39ba0bb714a18379e1af28a7a528d28d490df260257fda3170ec03be372d9a70587b398e12c11d3907b0cd8131f7bf62c6e1a4e6cfcabff94cda7ec5e590dafad69723bfbe89b56802d6c1c2294103354191c079f7fa0c414ddc624801abd14dbe47f4cb97a179f9546174bd023acf331796fee1564172767432dd49d3ee4e4f32f042d51bc6ad079823a8cbd3551c05472672545032a7f6252491a8a58a6cb83d094112abf2fa244771b77b58b181da2257d89624645b5ba8f6d09d75beadb80bd58c67b25946cd821fe3cbe6c2fb26a908401572859a75835bb59f2cb93d426d956a46bcdfd05debeb8a2b797237226d8cdf2779c32bbec67067577e4aa475e9510fb712f
abbrev p990_21 : ℕ := 0x41c9bfc76021fab74ee38a1bc8d7cdb9af3da806237ca42d06e6b956c73d7a220b76314842525ac64dff3db8e62e831f61516da0b468569342d67c948e6f0c840baf9bbdc739bbec2c276e7125e9d4864d31df24b395d76068650575dd743aae8796f2dd3356d65b9b6b7d7dc865c8cf762e356b29d3d1484f34f6b06fb904fa80d1f75f9af4d3005af6c9a74e5ec4f30bc21ae24db0be4fe8f35e94f1a8fada4958905a66e7a71395f145ebd90ddb0fdcfaf2ed4a456b2cd12441b4241f1dd0c8727c38c735ae3bc1a3263712d3a52c4023673b91e4bd4bf3f1ec443e38c37851e8c4ed0f5d8773e6bf51a938ef3f68c5e70e354a102c906b0f760d37b96a524cf89c994b4658b00a3190ae9e4f456763f3dcebe9ebeec87b745676728c0d0adc8849e8c58669c53c0dc65c36f0141e6647b0724c5004ff9b56529bc3b046aee2e5d311c94ccd
abbrev p990_22 : ℕ := 0x14a3af9debf694ee36ddf921d094044e55185cdec9e0d422345c76617fc2f923c75c4bb24700bd1b137336804836bfb987f163a5de3ed9e7eccfd6c531b46851953c1cc81658631ceab7098ce8c1d43e3655eba71f3e115f801fb1663b6fc218a3022e13333e615dfe90275ead4d1bdcb1a010c23f5182e98242cfe709f3c5539bdd7ac8a9159787a41130347cfa982417c46cd38bd30e87804c59e873f8c72b624dfb14c6f31f8841a0be85824cc4791ca6aae35dcc3a7efdd0187cac8728b4fc2c08126b221734e80151d55de6f35eb75aabee20a8dd2a4dfced65e8aed3acf788c2e45cda28ef0a0559c63b2950494598181e0fef68ed24c102f218675280e7b484bafba18a5f3c7f20fe954ef121adc9a89e5400bb9f908e84b24d8da00aceda99a9de35eeec35fe6e933a4c4c2775d5682d7139b7f701313a30770c73274eff1a4758579
abbrev p990_23 : ℕ := 0x3fa03ae551cc04ba5063f1d61fac9193c70eb49d203659f30826ea393326cb40ad40d247ce12a15388157d009a998faa3e144ba8378c9fcaaf0be0cb801218e543e2646e79bb8797992819c6707e4aff27505a958d99ca21d07480c0dff44b20771749a9386fa660512f457a4fec607a960760960c3c182876d749e85a57e7c5d83b6fd0ff5fe3c9e33ccf6fe54dacf0ccba80cfde0158dd700edd904c1e12dc997b88e18afd1db980c27551fff377acc617b4602b4407105fbb52eb52199ecd1bfcc2f704e140add5527a45f390feaa404ba3fe31991ab17a65663b55d66826f03cebfd4bf5db9a4c7b3a325471737dead7e7f150e1d158967907178f3c0a4d9aad50eeb942dffb1d2c0191567484313989824281dd7e2f59e74d8e38c9e9c749cb47d885d7998f430ab269e6fd8b1c004dad731e6f805b7b8f0d3baf1935ad51bc6b
abbrev p990_24 : ℕ := 0x2fb3b2b99d6b2ca68d4cc740d6ef89f6b8789bd1627f1bda4af6e22450ad7be1e453468d04f74a24389bd746c7d1c570248bcb62271430384c8a021a5114fb1c5284f1c2a2532d6cd8747ae6ac81d1bf20ef49d29a5a4e1c5de50ed513190de7aee5be1c66654bab938f527ca8af7fdc67ce35bc63fbbd77497a880eacfc158f605bccaaeb6059515161d6fb8324b6034fbf0f4063d9f48697c1e79d423109a925739db16f6ccdbba76687df4648d3d986a642e1df0a6c2d2b5bf21837b44e125eef91d068b86b1d78357099667a5c0985563cc6ce7c385eade1f7ae260523c970ddbb8a30d1b210e48e09875b4d9a7d2bb537ebb380f28dfe3f0dc3aef66aff23183eb1e2b5f9177fd7e7ae4f50131f467d085e6cf8101a9f351cad0b41feda8ca3243629918d167bb77f43c727077e4e22a4978c625c1cdef6243fc4bcb
abbrev p990_25 : ℕ := 0x4c52b78f6245143daee13ece24b276578d8dc61bd0cb5fc3ab249d06e77bf9696d520a7b3b25436d275fbed7a61c6f19d412df0371b9e6c07a7669c3b4ee5e93b73b1c6a9d51e247c0ba5e3de0cfb5fe9b18761dc3c3b02d630817bb51c1afd917d5fcfa3d6edf78ec1883faa77f32fa3fb055fa3992c8bedbf740177b2cef4bcd5fadde4566f54ee89c8b2c0507899ee5fe7ecd6c8feda426030c2ed04e75afcc0fc91ce41bdd0f4ba948ea454de11558ccfc5be98cd1a6b0a481f1808a8c17fe97143cc5f31d71e90a4549b3ab482de9b416e9a956c510d973c4b5f1596c9e503e81d76e1daf8467b95d905b415b27d0dff1aae3f538ba90d4c2378a0e027ce811333bc66af596074737edeab512618073f14dd46a706ab5fbf589f6c3e3d6cdb5515abc9760e4f4bded52c244c3a34e0f5eab57f232f6fc5e19ae2d29
abbrev p990_26 : ℕ := 0xec405236dfcd2ba5721c2269fa5296b3cb59e39b68a7ec4fa5e6e91c18225b54f23d8d1f3be4604f68b57450bf7c3da3dd361bff3f3caf1700e656d0210ffdeab5b30e1b262ef13ed5ffb0447ee884b2e4df54908ffb2a629b28935cbd08a7d7a9351e0fedfe8aeae9e73027f1ac8e8342cc143e692e4b8895a276331cd6593b81aa2c60fd854fd6b3f9c034aec9cd33df495b3c2c7ee21c9bc64d462eb3e7d85c6ba58d2289075fb1528b9f71168d8301ff1e7116dae27b759bb24a5d49d6b3f31ee02cf2c21943094711060d2564903a08cca51a9ff36782a843245a69a222940bc3313dc11c64c63aa4fcf04082c2de643279c0da2111b8f6500231988a9fa758d578e26dc0f9f28103f24ef31ca1d2c0c0aeef1bd4e4c8bf3ee085eea7049fde818133ec9d579edaee7a1090decc1365c3b7351283398ce95f91
abbrev p990_27 : ℕ := 0x5a49b1d93d59731ebc8e2cd0b9f60945a4dafcc53723e7a158c6ce960422c1c8a38c246de2023295f171d5b37265f5679b85b0af192cbd8081a5c479ec1a7274547297d59f2618578889917b99f78cfe145f234c79dd332624e1b17d6c0bfd497243ea3f3fdfd2c7de18476a148ffd94cb438e8d7b9c497643c66428d8ad5f0ee3063e872fa7713a9b198b19497af29b79f031ded1d4ddb8377baf9e5438a95cdaa4ea553a13c926366763cad76c1df947be67b52ceabaac4580ed53005ed3af04bb54cec5380ea4c1d4e1e7c0387bf47ebc2eb841fa459ac8b04a480080fd4212073480281d9e1099a5c71442f0b5c7b71d8ab7512716f203a5b9a9d7b65ffe38438588c26bf0bda8f87b2766b00f19d1cdac6778417f2c19b5bf2a80cc5ae5f01e1d8706f846196f285d1e6376305dbc8022d231d3d
abbrev p990_28 : ℕ := 0x10fdbe0ff2bd6b6cca8baa4ba7f2575b0b18865fe7e943fbd744f2ce2ed465b2d8fb838822001cf582923506b6491d44d7983fdd7762131cb981d4d20bceead653253ddd71d925073a2ddeed6af47d0b421cdce5551e427f9cee3e5923926d334dc455956fcb235e634277985dddca739343d05454b5c15428ca8b67dca21173f35b59b92cdeed0ac16e2466ffe651561b7b062662da906df0dc52124cb04677aa28b95f969d7dec3b66bff4adcfb2b1d11392f2829e286e2c910347e425c94165960c4ce1ba255aaffba480f17eacfb660645b15e5ea9752a9961af6a6e06937ae3cdb6cf6618a91adc0908c0fe566e37a699d1353980b98aa819453629ad208bc8410e8bd7bd389b9589df086685a43b0ef365e0ee8315e82702500b24c817ef656219467108072e9aaf6120e8044d71637
abbrev p990_29 : ℕ := 0x2f1a8e30330acb3cf1f3f3e6aeba424223cc6015e78f2252df9874ad2c473dd0c4dfa60a4e2806c21db3c11112e4d1a5296d53fbb671988aaf40f34fc1d88b27e12cc227458865906240a670526516abe12271fa5506985cad5c5f9a2d895cfdd2795aad4de725dd2467ede5a2b8bcdb841e928965d1cb1ba1a834f0bb953b92d80586ae1b946362eb69f0ae17cae81eb8c49c5914df1f961658d79ad9dd8dd425af453a70a4045f1971abe2d5bc6ed19c98aac7f38d1425f5032b85ce41aeb727ff03cf29942ac80e8d459e32aaaf036a3c882695a4fa5967042c7342a68986121b0d0f443a721d3bebf4601a309592ea466ad46445b51ccb724d0de40caca7d83270c4ae3d18fcf26e71c783cc84eb1a66903fe331f0cd78a0164769deac6e099e399cc3aee042069aeb6d61489
abbrev p990_30 : ℕ := 0x398a5e17285474daf4e55969634230b5f4a790c0344b58fbadfc36e65f49d2ae781a7bc30215dbb75320aaf2d4566a323bfcc14fe2d7b6f29a244f4e31ad34bb6bcfda8c3aec6dcf3bdd6344b5ddcc9b8bad1d4e10e9f8744dc3287fae33127397e3002021eec385ff65feedec5a7a02f313777060f87d6184cdc33d6cc24dcd815fd80f9793a3d7b93c0bd80cc395d9d6d2993027ed066730eab58110e51e4f2a01dc0a7cf1f411598772355c5197d8aa63ca73adad2d21621076a92ed9ac1e9c5b9fd4db259d8300bd20c7bdbfd96f6526d873fe6096ff2caf7c92e3d0a2425c2fbed1efbaeb3994b368ef816015600a5c811313ae162379fa73191ddeea85be8bac6d99a9fddedd36f139c276d1ba706d2f44c07b981a52dc8dd3d66ae579b9b313d462f310742a094a055
abbrev p990_31 : ℕ := 0x26ddd9da3af02cccb1d89e48bec036185ba95e4832f424c91ea6afc5b7d7eed8712853fcbd2ec2bd9b045edf9679b95ea136c27a702e8fe640e7fa6ee642a35e63a0cae207004c8960ae522463402a09347abe2c3355d4da5288a8b507cdbcb1486e88ac8338c098e8277af03cabf8210d9aad14bf803ee81de4dc53a8d021ea188a658b00e9214c85a9bf9ca7e6461d07593cb2d85584562deab34d4d298395dbe311b1759d840aaabd74f4f2a22f61b0812b5204065fbf2c35f50f08c0f9ef5a167ae99c5b345e9613a2ca170576ddba7a4684503f31821e3fd7661154e931e47921d5fbbc6049f77ed09c24460b9e827be0705d458549aa14e51a17a2e22e7558aee90605f1e4ee8a6f9c13ebe31cc2a0161398203d9bd81bc0a2199c37ab20dfbbf721bc39167005
abbrev p990_32 : ℕ := 0x16cf142936d75fe3a58af82756c0af174fcd1a1ecf8183fc007c0d69554f5209147c9457fa805ac0ea10b5312d611b9eb90760e1702c3ac3868e4d7826a8c8994335ea0c6e46f250c353693f461037ebbbce1b1b793412b4aeeef439f5f45597f80903962001b742007eb9134b88fe265e4b7ca8152bd2f13d0f3d51856120bc4ec1adfcee524113801cf833fa64ccea0eb54544702d5f98f2fe17c87a867ce9bcbaf3da913f78c7ff3e843b14061f9a291df539e99edc18905c5aa0a3fd34adf4d8615aa35cad4f92fb88e276662be628fbd81fb872ca447a280bcc1656a8606472e73a31b5e55f8dac9f01e479adce9fb230adf3cfdb6583e3e6b3e856223cf0f1c0931d88347ea833f03bacfec16cf5bd19e3b81741a9095388d4857f61d71e7fbcbd3
abbrev p990_33 : ℕ := 0x6be0363dc9beb718863301c1b0cb4bcd4d07319553633a4ca8158a8812147e32e579e36315227881a21452999e9808d7d8f0dca420369c9d0783705879f9880412f994ac9c74f8b69633558e9e63aeb90230d770ecaba5e328c8d134588e75b408c6c003e854d79b2e878046c4b4966de1b99c5817beb5342e0b5164fabd9b5f3ac0a1d8e440202ee095a9dbb4f66f33f2844e894bedddc07a911f468d38a764bad613dce01f3a22dd8f685f26d003b6096703fd81d9475a16d4a19b607d3bc8e694a540e338f6d4d1a11c958eeef0bdd983635f1c01fa9eac2d4f3821f98d5b8bd42815042f7ae0cf8fa67fb665cc988b12e0ee128ac61effd79abd3c64cb576c84a86ae29603da3cc9069a40e081f0c75e16b9971b970e4b9fdc7fac9243d081
abbrev p990_34 : ℕ := 0x5ed4a5badcec4fc425547a440e8a3f19324a9c413a518c92280d5d4a23e1a8d7fe2c0c5213a54aa98578d3595eb60dc790534b747dafb718b9f7b13d495612eb7e72e9f6074cb65a8fd24153b17c78b46176c7d834cd620ef60c99292d83a5643b3843284393f8cd473a6905c5a85582001528607eaa0ca59a02e701cdd9116e9ecb1e693b14161cf6d4b671ad1665f3d65ebc825d84595cbc232a9acad2183f7c19c4997ba117b61b722e717b0b60e2303d83ce92538e71309aa4b2743153d61b7acd8f86aafa57045077b0672f809ba81ff142b2d203dafc043cba6e880200edfa22ca02d99c6a7884e72f4594950a92c77265fc591b53ae24cecf9dc5f24cd4f41c8116b1a8c34aa7cd688d1fef0c0885ba5cca63f11cfd053c95e61
abbrev p990_35 : ℕ := 0x12f754589295a98da110e540cfb53fd1d6dbb8d9d876b5b6d4cf790ed3f9ee91993c0276d0baa8884de4f711dfbe02c18343dbe41923249e8b97f03f751136fbe616fb979b0f57abb65d4043f04c1824137e27f80a8f7a02fe0285083c4d877a723e73d4da50cb5c417215012788111a00043b467fbb9c211ecd6166c2c5037c86289faea56a6ad297c4247d229e1502be70325a49e4958fd1f621c25eb75a0928681a42d1910790b5ea95bc0855dfc30d4985e7f9445798830f1968f978b3a54800febf59ad11cc09e376ba2257eee17bd0269bfa8fcf7d9b7ac7b858941190abcbd7af948da5bdabb5f0a6de887e084270beec4eca43e7d5e983887fe8a80c7e95b108441c6d261fc1dff76dd168ce9bfd3f95d7c062b75cd58edd4dd
abbrev p990_36 : ℕ := 0x6e59308ef7c3da7dd7a81e905b645c0ab38a04f3770fc427bee5a9107439c92092d182b34a0f7776224b6ef3a168ca3758d0a24663b5322614e85e887a92b4453ab4437211cda0fe5392ea457617d24642ddffd1b1ce68cb97547a5e76202b8298b12d90991be5017cc64ba9a02eef22e8d2cd3d15b7e97ae1c236b2f8d75a1a5260b85536c83ef7d0181a1de0af11c46a6ce1906151c0abcd61b641224ea82a236766fac40da85b1c459bcc918d18afff81230c68255495b0f49427ef233cc4133143a6cca5300a2270b9e7186a3006ed7d5ffc92744af46107a355fe42bf29116b01c203694d04c772e23c0212e3e69b93f4396902924419566b27b7e2794c4740e747ceeb504c994dd8374bc1cfc06602235dc69bfae0fd72e7d53
abbrev p990_37 : ℕ := 0xac404bcc700603e3a80cac966932832fec8c849b4337d488f808d5f4388c2739172193d32eec6f8cb269430be9396d9b1400fd4ea8211615fb2c48a316bf89c9b94b568c98ab20c531493bbd991ef0d19415da41158d2075fef442230fce5067f497b1459dd420ca206dbaca57b368cc58b333e27951088ddd48236ec91e353bd1c2af594f45111eed6a4e3b2048fa460487d9b4caf2334efab13fef72ee8296e6b52a350b5d88105aaca98f7289524e0754122107372a157389a4599ae5bd0a8634db2e682431733cfcc21209f04ab07441d4b865db29232790ae5d9250abf723044612334c8642ac9571c851fee01455ddfdeb3a37f7d3434c5d35493d1d43becf2e4e407a1364265785f7d3b9be1664934a3cd98f3f66aaac049
abbrev p990_38 : ℕ := 0x17a1d511e4f77ab2bab1dadd63ec2c90b04439431cc2430674be7b3be887d581445a7c3d5128a8e1c1c5db4289bcb2dd2fb1661064fedbe9bf2260153c5aa8c128d080a1b623dd00001969cb9cf5ce918e3cc3f19f13166860271c93e31649d6513d3b3f27909e55de5cbd89c0ff6c3cef4eb5835077a38ed98db1cc03c9c37ecfe4d0192ff8a5f67b7973cb135b0c07f6a59db33ba064198c8c043f5df496f83f8060c311dd030dec9ab7b461b96a0b13d3defc4af62b59239a101fd3d36d9bc1358bc47fd80b34edbf43e9bc19785bc233737fb7fcdcd9320db7f9daf5000bda7489b2fdc70d368980cad8371e0a46f0c93a1e84e979a582eed93f7c7460b081b634c1b466507f90380fa3fedcbc125ce2bf37945f887da5
abbrev p990_39 : ℕ := 0xbbef74fd90a84bfb375ad548416da2da54288f9c3e3ab97cd5bba8504b296d6f1db63bc08d7187ebaa157e6b4c6bcdc74599769f81f0ff9b94e8637eed5a4ccb3d29f0d49f6b3819a58ede8dd1f7333dd7ef01766e054d81b91fd526ff718f001418c3c854023c044c0b57f4ba366bd2b8704f3e14b3a0dc93b408ceac3b2573f10e03220b579735019b45b7f7a8596f5a7c0011970368ab033540da0b2386a86928461f9f9f91553d3629edfd311f2577754def13bc7e2f3283640f528f6c17839857f827fc8a9365f71548b841ca53a6e90214504d447f4fbcf2f4df40adbc51d79471796952fd14da52a2daa8d500b055c8bffa342138c26d332842ed76436f52dd8cc8b6f8942a27023e3b6ab9a30d1a0c9e1b
abbrev p990_40 : ℕ := 0x103030aaafc6d495cfb521e052d097d8ec07a0def1b89187229aac4d344c9ce4b458bdd34196b328a0bd4940b6fdea7253dcfb66fa4f5511e169cf60096b5a571af99ee89fd21b929341b624559e1443588b1cb93b6fbf028f6de591a86fc4a6c4bef2330583773727484c7c71e44cd1b85f1f49e9aa2cdd9843e10f63f06bf81201e5652105220ac48806d9fc3640ce2fc7b9bf4eb045f57fe5c1fcc88c8b5905d528e93ce23688161afbc04fbb5f8fd8c77c7d7b6dc59cf6eb4b1c680181a1e9538fb02f0c4dbc81adc47fb02539d21c91c7cadea4a37cd35e86d20b5a41ffd76b289c1744d66c67874bacc1fb3e00aaa46da89a5e209a536a4031b41ab36708cd7951f5916f1651aaa52a54547be78d2b5dcf
abbrev p990_41 : ℕ := 0x13d9e3e1d3ce182ca0706e3b7ef97323b1354e994ceee822fbe4ea5c64af36209cb106224f84b893649ff2640ec2225148d033b4555012dfa9835e1fedcb993e5375421810a4e9c02f704822715154374423da36194cd665be42f5cc1801c8b003e6b1877b8203bf4a6d0ab8651419da04f7b3a341896322cfc01cb69db5873bb608adc353183ca710d63979a0aa9cc0ead932ad41cdf8814699e9ee2d0ef1774d591983ceb4081cfdab53e9c94aa6e23a162dc1868d52a2ac2bf7ec3210c80adb9e4224ea8dc2ad0d30181e76d6e66fc9004d4de27385ede9e646339b68a638cdfe4eae0b5383affad917fd9a29869607cb82ca39ff140e7cca1b7f78f077a6d89e187e450c84e31f7ff358622df09
abbrev p990_42 : ℕ := 0x892a838d9c52889a0e120cf80fa106462b84b8e8f1de140f520d43209021545bba8b8bcc92db480ae5114d8958e4c745084887c315310a04835830d649e4b74fe29b7cbe0c910df6f3e6991d27307467b7d9ed4b5f131d4004a11a9316ee1ee4625fc86bf233a503dcdff1dd7ee45d784eada998df19ed3d4190def470b6a6a0b8a20c2c8ea496aea96220a1895621be571446140e0d28fa255d8c9f1e4b7e38be9d2cad27093a74f70ad6e3d4bffd7a2bd0f92a623f6210dfe8eb51d3b92f0c52504e69ea527573043b179be7250b97899cb353f5c5c5bfb705f42e2ff676c6c74a25863b855684471abffae5333efe228c0a882a0fbec5ba720c771096010aaca65e7db968f5
abbrev p990_43 : ℕ := 0x1b6ee71c5276e81ecf9d35cb365367a7a24dbe94fd2c6a6976cf73d35006aa78bee8b58f5092419bc769dc4eab60f4a7680e818d6aa368674d7809c4752dbe432d524c260283693163faeb6c3b09b0e18b2b95dbdfd09f7334203883d162d2fa7a13281596d72100c5c66392b2fa79180fbc551e93052f72a6b692fdb02487b9be86cf3b2978f9e78fc1e9d8ceea349f776cc78c5579c1d358d7ee2e9b57677dc41d6eb33511790b428f2ee22f1a301f0d5f5b5b0396683b72e9fc36e211488de8b6ac4dbb3759623546893c3ede2f312c924cf400ed33578dd9c267f46de20fe75a0231e1e509d21939e14ad3097e0ee00a22e66737d94a95246bd74acfd8bc3cf4d50a72d2ab
abbrev p990_44 : ℕ := 0xe626423bf9609162ed005246d3cc9a197c6b3616a0c238ab490f83f83c75662e97975506fe005688d5e01d6ec43f54b23db963ccb1061a57c645f8e0edc5d78f4aece73487cb87d9f18da3c683863cb008d3f173832c0477d04adb4805d06efc96713e9ce9058bd71171234040951bf204c47ca816ab53d347df839ecc8b2e90e28d3ff3a7da21ba9f54bf09afbe30c304e58ef55f9b616969d3b767b9d9439b028c942623d6652bae8139608d7724f39274410b24171d5b9d59441deb66cc6e4c2daba29da2e58580d1fcc3f58c233ca58ca40c8bbc82c7578d34131603749c3f86d106384431c454a4153708384a5c9fdad342aa258d40256194ebfbaeebd3eef921
abbrev p990_45 : ℕ := 0x2d8e3cd1dfac4bc39c19f6690c75ec48855a225b16040188394362cf6fdbd7cd3465ae41eea752eeb95b30766dd07733c09a4b239a8d3fbd243ea86e42fc9c7b284c379ba6825d98c2d627062bd84494b9d55ba9f6aff2d54151a590a7cab0c6e62f6ff7da841c6497581dfd394a64ed56d9b00748206c0ddf276b275cd6650fb46d01d9288254fb60dcef7594fbf635c9c8122950c3ba9a00adc7125c7bf1c04b8cb990db30a4f97ef13c7dafe91cf103ed514da1c23095c2b42577ccce6ae7e7a4f8a3c157d456b0c70eefd0ba924ba81adb694f61e8e54e23655dc129bfd458333ba7eb5c927a8b36cadb7e45e2a62525251cff8dbf60c9812daeeb7b59a9
abbrev p990_46 : ℕ := 0xd95b40194d93ede723c18f32c563ae611072c06ae835208458535b9524547522ed0090a9a11d788a563cb09e21ca862f5d65745f570ee905fdbc2a4638e309a7b206442fe45e57c309c628cdd18a73dacfde6fbc82ea53d3c0bdd3ce34451803609a7e775a9eeb5321e0aa0efe8bb08b9b69ab7d0b0ee35d5eff15fafe1228cdf6e1a269d845aaddbd9117e5f1d5097a606f597b4ffab954a0a63dc6b5c95fc61b9d55d1ae50f41435607293f84bbe163b6b7f69910df8e8126aa10197feee4909b2ac7c944d62e867f55d4ebafc9b7a048b357fb560421103d564e1afc0c4eda7be54daff435dbd7c2b3e4856938b7150cd9b8fa76e377a5a07a5
abbrev p990_47 : ℕ := 0x33dde42402ecd7bd8b69674dee33408b2425b7fd1c2bde7ac4dc309921c6df8dca2200c7dee3d01df4f7c3aaca94b0c945aaf51e523d5d553c22ff15007e2ad48f135f2ec270344a21d3c87d080e93b9de48f05bd3bbdb6ae20f50fac66c44116fb6e380bc4849d9596f92820990f54b5249ff9aaa7ad41d30d72f8fee0dec70963fdd3089fd0255504fb4c46acb505a7bd2de054f9ab9cdc6b2b47f8306778b39289e2828526a085281aaba72d2403485160f4080c42fe484a975faa64177c991ede2d2b36f4b29626aa3f8225fff91948f11de61474578bab3a374e0c48c0aae17259cc4d4496e69ff14e7f0edb1ceda12b32c9
abbrev p990_48 : ℕ := 0x3c5d153aa89843d5096c6119abadbbdfdcd851436787698300577364a9fdf359b4a7929b61b846618b0d4ff9ddca9502d1c435d7fc1cc0f00eb8cbaca5b30209ff1b14720169ac7bb13658bfcf6c2118ac034329563b79710a8f8dc2602c03fa55ad63a2bc0b1f168f479aaf4a228f94c8a4907b9e5b069109e10ab6da491b39824251e537a6dfa77cea4a1b78a1ddede690bb61eafd51e732a9600620d441a4f8c4bc6cbeb00c1d3470afe948b354e07c1b79584d934cbba613215f14b232adc44451c65b6900938f19204c6dac222b43221ff367fd53843a4b33c45c3ea50f06cdf6643088d012e57d8aa973d3
abbrev p990_49 : ℕ := 0xf17454eaa2610f5425b18466aeb6ef7f7361450d9e1da60c015dcd92a7f7cd66d29e4a6d86e119862c353fe7772a540b4710d75ff07303c03ae32eb296cc0827fc6c51c805a6b1eec4d962ff3db08462b00d0ca558ede5c42a3e370980b00fe956b58e8af02c7c5a3d1e6abd288a3e53229241ee796c16cc1853b410cd4b1f68909915054a3653447ef3c9f84460b94ee06080156143d037a4f83d38e9c222edb0d49265ed2223a454806c6785096d3867a6397921e3102fcd888c69db9d779bc8800893daade1f3105d8c3199d1af089af20b5fb8fb0eea958beb837ed877a26accbecb65cc25c496a2ce3254b
abbrev p990_50 : ℕ := 0x4a454233d7c591f90a38cb6715402ae0331e4b5f0e2cfcc916a844b71a7c6f2f96bbb61767b9fc0bec1614ab1a071f92f5d2c226df8682f95080abbb989f1fbadbe38823c7b10ac8d6077bfb2a238b51d72483283a7362fe3107a3ac50827b2061b74983a25cd8ed9d989f3631d082331c622cf1610f6a1308f361a5c2ee4cc0685ad20ca467b5ba3616006011cfa7e4e235740150605b7d5c9cc8325c44b6f01a342c8c5c9903b9a8121761eacfa461bdd37a4527a3de442e1f8ce1945569d50fb7089c6946dc278cfa4fb571a285ee2f61dea8dac3395515ed9fb365c5
abbrev p990_51 : ℕ := 0x257f7ba158bbb78c5e075a89b37a8ba0a02a8c6eb279b4ae98d3224dcb24209fec870618f0a42550e91f983ee08f99e15b358f2d5f8b4c2e40b9515f8e8214aca0240d5ae5b27d94549e0686ac9b1863c0719e3e58e315e33b0f5878dd565cdd2b82b51a9e215f58a97b47bf4362648cd5e5d778f79c547d03d0fa14c5e4f5850e858a5ac0c823668d3b92143800101d2b687c3694a127b161d5e4c76922929bd7870915f54a42467a525eabb410881b3af65681a1b747ecb56795d7f8d0e29ebada2471a735abc351af2bcb27278a967c3ca26c87b6c0cbbf82b
abbrev p990_52 : ℕ := 0x77fe586ab58be4f46017881f0b21bececd54f4956e52422eb5d6d42c23a6cecc8e7ce04fceda1102e9feb3fc6831ec6abd78309131bdc09402510464fb39dbc200735defabd4c50ddb9348155b89e7a59b052d944fa3793d89cab4b5f77ac2c3be6f10552d3797821e574bfda48f89e0d381312c41eb6b92dbd03fe69fd0d06fb8b1b656c600cac4bf8b44bfa040366957d842f14b764c56035382db506546714a8d8ab9da470e4a54dc380e22cb83d80292d73aaa69f24f45a9289c77ea62a7fff85353c0aa59a5a8c109cff4a4c185648ee66aa09afd8d1005
abbrev p990_53 : ℕ := 0x9b24a608acaa87b2e8d89b4eecc6c827d32d31e2d1deb7d4f572d96f5f39eeee9e5e394abdde7841d408aaa6056c81d4ff50682aeafa820a5aea0ada7b1ed8e624c8e0e32165d7fd3aecf859aca7f533350947dc333ff742a2a3d25fa23c755a2c8541139f4fa245f8aeede316eef4471e0782224bd35f5671dd88603cfe8f2f34ee778aac8a9e560231e10ba3219c3fa0ced3c83866264eecc54351a420382757780fa9dd6a6c69a2b0bade4865f24657b43433d98f61bd2a8f92581f67f2658955dca8cbc6ce26e78d2791d52c9577d51f8ad15d5d79e197
abbrev p990_54 : ℕ := 0x903a3d9ec8427f5036b4ae9828b249d1966adb8595aae87c889c0a2a697e05484610b58d2e79fcc0bdada631fce86ac0aa6a96fd7bbd12bf23986267dea51a0d6187441b8bb328c728410c0ff7504230c4302332454216c9292687d7af573b3e54d94ebdfe328eb8bd5a39c3f68bd95166ba3e159ca828f723a1641f481aed3fa2f8ec6ec87ad8e4beb3c3c6f9bbd2a0f40a0611960f68edd43de1629c7cfb0d6766a802e9acb777f7edb3e1ecefd255be36a3efec7817433e0ddeaac7922ccc14a12f7d130fd017a50ddbb408854189dc9fdaa62127465
abbrev p990_55 : ℕ := 0x1dcc64753de9ce1519708d07ee16223ad54d527426bc67d211f139323558233f62398425ac4442573523ffcc9def4d451cb2588ff119b0575bd479e96a66041186bf5a2aeccd1ba846a2e5d0f655194ac25e6e963071491e4e30d51a7464580657aaca902f9f6cae3819c816ceab60d22fb3f96282f5ef75ad070e169545e44227427c5a9f037fd9cf344a357e2bbd578b2b57643ad42b9d052df3a152cdca9404f25a0724797a168480426fc5d79b6e0ccac9feeadb8bf8aa5b0e1a046e775622957979219929cd612fbba42edf40ebff74d855d
abbrev p990_56 : ℕ := 0x10e08164627fe3ba647f2de4c647704591ba84c9b6c9dba68d8f6b27c397dd977044d2c60b7a7ba976738a14bd21963dcc49d3023b869ec6ffe7596fcf848a3bc46350850e0bf47a7e184bca2c5d81dd50a23a1a2907864c1119644e6ab32b0eeb6c0f0b6ecb91606844e8fde4e013fac1e15d94000ba2e8352ce93a9a3c45c36fa181a2d8be1cc2924db4e49c6c3cdd6936e9a69acbb1b01cef8887e055a4a71af7c61096c474e1e3626e483dde377b40715cad85cc8d798e5522dcbec2c37826d6041b4e0c1a1dc934e24daadd8f3661dfa35
abbrev p990_57 : ℕ := 0x19d0425ac8cf3cd324a2314d6842c3d95c82185bc043b2a34a28dd915d01e5d227a2e6a39decb42d1a8ace2c4ae0e920f56bae25934ef6d48404cca7eefb430da6bf3fe10b01e81e559412c925f0bef911672c87e55538d8ba84a914d0d772d774649354ccce96b31f08e9f36cbdc099794bd846f5ea5fc964f4e0b9e8d8f461b1434f266cd9f38bdf68b5c7c86ee0f33ff74963f7417f09c5418a2ff40422671de8e24b84ba31e54ed081acb109255dcb7ccdd661e6a9d712036cb171fea6c0188fb331b38cf0bbecacb301265476a9
abbrev p990_58 : ℕ := 0x425ca6044040b87ce97ea4c0a4b890b9061aa92a1e0ef972a44147cb165d98df5b416f2e7f59196a5ee1e5c47bb84787d936ab481bed5c1ed1e57d6f4e48dcb9bd3f1ca74de3afe04843d0334674dddabe01a843c22e997f9464c8f6c981f3f053f58a0e7be995267494a418b7becd7d5b02eb52cac9e4fb090ab293ba28f07c0188a9feba3a311e0bd03ad76aad24e1e668635d913d17506484000fcc432618299dd05d35c718c6bd6fdf4fc46ae5136d1221e5e8bace9e9fc59d7dc48f5cedb7778ee29031aaf92035d257b75
abbrev p990_59 : ℕ := 0x13d0426d15881d3c403f5781040e9daec026b1d969b9a5bf4a6a881037c671cad8e626cf1f3ab033993f4b5306e39ab0a9e57d39c9e9efa72dca72f320b6d91488dc5392fd839dac6ac3f3feab6b5cf3be3b0626f3311a8266856d4d3cd4fa4256eeec63aedb4513833079596a37f7a0616efdc84249b7fc1830166268aa1494b9805630c809874d703c82fb693d82d09c51b583ccdd7292b95851f75d19b5da0bcd658cb137c661018043da1578d48910610f9d1894101b9c23864916a95ef35e763f48d2d47cf3b9fad
abbrev p990_60 : ℕ := 0x5ad44942775ce6322ceeab82801af6ee402f13ff11935f867d354e49c4f7612202f5baefa3c8947eddb30685cb6724fcfa9b750b913c185f4412ac7c1203f8f8b08aea6bf49cbc632ce262eeffbe6bdc82ae915f8638726c697b67053ce531f28c92220f52e7504fec23a2cc4056342f8bf3bbe74a414ee80faf9a0270e94b55cbe460ee800dfcf71ed4a0f9f0ef59f1aa6a729cc53d44267e786690f936f24b63c7aecf95a1f52eb7faf4649625e30c11097af9b258b467ad4962fa00a0e3bd6cc1a7ef69fb
abbrev p990_61 : ℕ := 0x4c85e482675438768697d4d361ce957aff022ca82e5f34a3705d8d22607611bed8bb19ceeb2e31fdf8136e906f47ed3bdadc919dae6771af01f8469e92e31e69463dfbc9f09623d0b28e4a1c9927fc656e74560af7917bfa5c43b7d3316e8eadafc69195a2d4357e8747f5b06d829df3cfddc7137d55afc4381ae52ef2504437699693a85a04ae078f54338cc9a5be855a28359bb8ce33e57d0612ada2933f042b27f502e9570ebd66b603c02a97fa4911dcb9e92148cce06875a4bff6d
abbrev p990_62 : ℕ := 0x4dbcd7e1ef107a6006b29f50a46015d24822b786477d294892a82dd9c794634c08de941f68d177dd6dca98f440491181e2662a46c98da850430457fe8d177c5ab10203d955eddb3da933167672f3cb93bd69fe03039ffbea04550c033e683040efa6bc0b7fb60d966a7085239c765903a6c3f3b6f7e8f69acbc077a2b47251895ad3973fdb7046680c02a94dbefbed441431cb100fc869e88404a4432a205783755f733ee8f4a70a8c97ed96c4913a8d9fc3c4157ae8bd885496574dd
abbrev p990_63 : ℕ := 0x1498a3fb5195db80f96064a17ddc551bb15031ec73edac88dc983d024081641b0405ab743f9241ede699e7b907edcfd0ac9b9a20e716f2474f1c7c6a21e11d37145e6b31aba6b9145603a25ad51808d8fbe7c9495b7ce657d56e9197db1f348f57aa9efdbbd4e562977ec4dafa387a42a52b81f9e02bc6bd3bf9b8bc829314182541042e8170f216d2bd366a9aa907bf8137dde6a0437f56481af89b0211b7b6fb84f82465d1a1a6cf456dac8f3afc00d347514c74da1dc4493
abbrev p990_64 : ℕ := 0x22c4d558e50f8157c4b30f36cb6a714bf403c7fad05560d88d48c7dc077d700b724aae84bc2f5c115a5f06c282b2b9b54aa61f8f631fed12923c1e08e22d7e3183b3f468f95c7666a04e2642c3b8c71ad0a73b058bbec410c6528c04706a3e8a061f0b4cf722a83f1f2b34b68c2f8f2d480536b01e9a9e8ba7adf8108bfdb65aa059de2efcb901fdc1ff05d830695ab58766006def764342b2d7c378d3e3f7ffc5a98b3b756ae99fca1ef00a2fb0f2c5ab1ac9059b4e7
abbrev p990_65 : ℕ := 0x37ca0398241cedf7c784d3454f517faed0c8d42b9d8c161916cc32b3f1a59e4a57b4b94b67d5b5ad374659a0d2634522df1e7476619a9dbbd98adeb4215ec7e83879711067e0a2e88dd9133cf336b39b59dccc45366c85074d6d29fd07d4051cf434d067cdb7af60ebbe376245c6e36c5ee5f9bd9dcf1801d70f332ec6022be6a0bfa856acb982648672917b0369b3341ccf400524900409762e3883f95ace147396d73991b2a3ee9de16135830e68d0fc3e5
abbrev p990_66 : ℕ := 0xd406f118d2e1fb3eff898527f462189124c536a06a97fdff45018652cde7a0aa6cbdb03d664869a90d7497cb8a7862db1c2f18f9e849204d56eb7e5e7074086f873c86ec9477858f7f27a8116335ad26af9b77f8bb5c6a48ffd9d43b7113cb08ccbfdf1b97e1d9b49407505076bbf47739121835642f67d58cb32605a039c8f657dd0f46e8a734cc497a160cf219965618d758ed2514ede227eef61fdceaed18b5aab7e9c91ebf4310d5e89263fcc55f9
abbrev p990_67 : ℕ := 0x2b89615965fd0baeec64b4e30e8e5090846bc6b336b7c6af5bf245cdff731a139fbb1dd36dfd6b8c94df962c0b1831f1d1b4f0b5bf913499cb01b3769e191f84c1aaf38bf9cf31f95fe0266c589855eec1127e11b1aeab844838e2d962e268bf7eeb6e6e043be99d919f865db172980dc7fd342d6bb19b0824228fb76c8f79f040e45d12624f1e55cc12adf524f8cb49655b73759c3734ed9650c6f8c97b08718c3d313dad025995a91f97
abbrev p990_68 : ℕ := 0x7248ff8be915b3a012f06b1b760395dbec8765a60818631d62871966bd417e32b010806ca1afa7dba9c4d537b373a93f864bdfecde1c3f16af5d991290721a5281ca9e704a6fcc458d8403f627a23806b46db0069b11b802b9fc7a33520c3c44df573c400fbc4cb42a1574879c7461354e5746244113f5f0bd8b7d8240f601b9c4930b63f591529af4855c5436a52096e9f904901ebbe82fa161ee51e54b019e006f31
abbrev p990_69 : ℕ := 0x1a459864cc0dfa6f37eda7fbb3dcc06b338f1a0f8d62d00bb73db9424443ea1cf1c548df77f82c76583375e274e7aeb8670f8da1c7e963be47974f12c578c999ea72fa37930fce1318801b99a52a96e239130165389ef446032cae6746e6c1769117ce4a2b78a25aac0e740d6326f60a4845550f8c4ee3610831c25e9cb3ed3d4bee6507970fdac8b407ed1bc76325b59ca041db153fa5e1a05818bf9c0f573
abbrev p990_70 : ℕ := 0x17c9f3655afbeb7160abc457d82ed70c798ed9844444ae3ab5cdd523ddef08e166ea0eca166901418c455b481eaa38d10bd0c5ec3aad8a6e8ac24c88b2cdc7380d5284895e57ac1f83573c9a1c5cf0c1a6e7836d1039715418264e35fb4ea962550cb7605a571e0e107e633f7f24db16145c0bd8aa4fadcfcca6b57b155629ab86e778186d9b4a74c7a4768c6f41ca0bb4de5
abbrev p990_71 : ℕ := 0x17d34acb34f0ef554de1e42a7557a0c7b35cb4c77375a8d22a443738de5465b611bf3e59b503cd97156d175aff3e830c7ced1a2e04cc64ae946897d8f51e721422458ab9d3b8d242a95d9de8bc9c602c1c8593e37cb991652df0ffca235c5ea12325538af2c2d0ecb9b9fe1cdc3ff2729cd3806ec9dc54fbd70cc44e708935975155760b6218632d83
abbrev p990_72 : ℕ := 0x2a444f091ddb5402c5437768f0a62404603f5adf1174499f31e97c74ac92f0180b892235e664e97fbcc7369c7f93384c5feb4adc7009329143c0d1e5dee555cd34ef0003471a018250119843e28e7612362d0b40fd44f997ab0c0418dddab3e8bb79876e168289327d0c09b6a9ee1bb56c6679001a082bca72dc91983c11b3b55c964c98bf99
abbrev p990_73 : ℕ := 0x1139392769193a439a08d4700b768441780ce8e76edb9a78bcb8c9020dec979de986efb7c1c5f31a36756c79ba0e9bbb35f212dd60d7e580eacefcde07b0d92a6054665f42fc5649ac9c9e4fd44f80af670de7c8797883920bd24b5a48c75355ebf82aea8d41698b23eda516bd0bd653b274a7813d107376f37147614252fc2e8d
abbrev p990_74 : ℕ := 0x2d7265849c05031cc32cce0f91d93518523490e1d2ab80426b3440e8bb0e51301aae913b536684a8d22ebf6724df533edf68e220a7c851e2e92c107ecb09b91128afab22f265818a18244a4abb75ec70d1d73dd8384ec88f7dbdb0d687c2aa8bb597b4abc42a8aa3754f09161ff7437872995908cec4b9f7a23a8325
abbrev p990_75 : ℕ := 0xc9768ebe4cf75accb8137b532386899401c8e28b577f15ed66d23f38921a1a60ef48d9d7cd9a03cf8faa69c621a9f6edaf36b8185c2df24c0ae6d1eee9f6a063ffad274df0ad6ccb849e4b8dfaf29b1baf92459ffe51a80369b4d00da6a73fc4d6678d959939dd43d9a867ef1c65bd6124e440e0d257e155b97
abbrev p990_76 : ℕ := 0x31fd21922f922214540e8d19b5912f66db89f3c14fbac3edc9c54246a14d0111d28f345b67e47cc433dcc564ba7e87acd5102817b371133ec3cb3c4803d0a19f9c8a27c29bf713676c2623aba18eb565c310cb95f0fca648de1648eab9f5c263abe6ea614f0e2a22912fdf7ac5ea9abd3e603a9d6b
abbrev p990_77 : ℕ := 0x2c32e8eb9420552b2c8c476dedd88cea74a1676793fda29bc32c3d90a7632096d7175ee554545262bfba17c06690f1bd816964ab6f37190dd98e1b87543b2a8ee48100e2c4fa18ee4874ca55f6b3b14a032819b02d382d8d803b60236edd57ceca2facb9b488576252660d5538c35c7f3661
abbrev p990_78 : ℕ := 0x562436ce7b7463f4978930528bc9cfb500106b374564a33b725e0a297a0ddc59dec1364d5c2a7adc23f4c4a304306e0081c3acf64c0493d050d4dc3f01246f2fee3d8281af3607ee377f4b94be84a8ea1a7794ed7114459ec0b700ef0be370376699718c14a4fd7abf9cc534fe529
abbrev p990_79 : ℕ := 0x68bccf720dfe11879f49018b537831a0a4050b14984e31a32c38c69f8c68468ab696e001ef51a95a28c5b7c86d4a9161a3b42675e79825b649d8b039372ed4b2c2f4a9f28517fba8202660c5f8d751690e2fbd3b0676c3d4ff14a41f7e1711177dcff0e700dad4dfee47
abbrev p990_80 : ℕ := 0x482fdd72ffcf7f54f390912030b7c14e23ed92a5889b319d110fe111982c222dd465e912f5524b33975c3fe108c0e456872cd52b7b272a1f8ba2d831bec8e4f369c9044ab9b3de2246dc31bdc8a31d400fd0be1918cfa8140cacfbabb37bf2faf01825b3a4b51
abbrev p990_81 : ℕ := 0xdadbc6ffceea946dc1aa2cb8c2b283ac4ad1cbc4392b3900643d07382f84198e2b46076cd471d38336b7cd9baca2a21733e1ee33ffe52a6bf4a9b28c40d7f35318bc29796cb21c34951e41337ba6a7341e83331b2180ebf494a85a78aabe97fc643b75ae65
abbrev p990_82 : ℕ := 0x5a747c6c280d514a76f6d657182f32f95340732b7819467e142261da82eb1cff132a31a13af3dedc44af35b501837315614452ac5d9663c3d08d741f8c60d14b6593f6513b3e8409dcdbebac4b1bd64d316aa53c49b9244554638aa8151f9
abbrev p990_83 : ℕ := 0xd320df1744dc8b5e1301c2144ec24f2e634635137850b2c2ce7d61d25a464bca0df8625f935b784fb7488fe66e824f19580b24550706eb2364982c73f93753175b4ea2aafc4ce54dac5373aae009d0847f0b088ecbfc9
abbrev p990_84 : ℕ := 0x173288d8bb4e102c4919e4688009bac49d08b284d1a8354a30010bf1cc26440db4a23a35423f9035b0faeabe3865f7ab50e88be79a29b273c3f81463af986430752895a8ea39264c634e27701a1da3614113df
abbrev p990_85 : ℕ := 0x1024b3070eb7a3b492df6af6e0f4dfc6f702a4544505dbeecf5eb55c49593a4ddfb3df7baeefc5c418981a176277118a258e836dfcdb9274f26f3abe77f5938c0c2bd2ae16cd6f48ad0bf1d31551
abbrev p990_86 : ℕ := 0x2701f7803d888247a1cae690d42493897938037762cfa43c570391ec4ad5a37861ce24a45fa19a935c6289e48027384f8687431275b5fca1c03963be0ae29201dc9b439de8b5167d
abbrev p990_87 : ℕ := 0x10e9233798d9c7894c42233f4cea3967d9e77af0dc44b974cfb187f4c26329e4385614911b68ade994ec6bf395538ca21990f11a5759506f17f1dc9f09eb4453465
abbrev p990_88 : ℕ := 0xa4e3a8558fcf64b908d96ceb9f232d87ce2f2043b3410f0f212ec50c6a3414e4de08bc8275cc71afbc0ca49ccf35bedded3c53f657d3d6645339
abbrev p990_89 : ℕ := 0x9930749e50512e592293608f10b8d6d7f971387fb6eaf284f2f4b6d0e821ea4076ecb3c83fc15c092eee324f66ca6f119fcfb01f1
abbrev p990_90 : ℕ := 0x203dd0cf9d2c4a6a224c99dba89def88bcf2e4d2487aa7038bbd74ed708d24bbdf20fe3ff3e684e45885571a70e411253d2cb
abbrev p990_91 : ℕ := 0x51bb621623e2d980c3b8f35e663cc5f47543d2c4b23ff638a3848e26cd7d9e63d360071b2a085059212aae7
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_0 : PLift (MO239499.linkOKN p990_0 p990_1 0xf64a4754b40f06db5c16857375f74acbbbe5ef66eac32818fe32cb95ab6da61d7600c01da9a837d31c8eab264c837cb2c5fd869d4a8aa236233686b699522905643ccfe6c8386c04aebc64766b1ce58f4eedc239425d762684a59b17977da6c8a04271248054a4adbab591ecd133ce54437d513d1d5036f0e4dac1d6a42d38b15aab0d982bff7d83fa32c5ee9d0288eb9c41df28c7943f6921d67e6d5a67918e19a26df05aed876db89e7ae18fa81de6198686ffa3628ec66223a8d3bd8884458b2669ff300432419bc88b627038f84b006a0830ce5d4e2a906128e71edf1146a33209cc787e7bc8af3355fe26931e9069d3d0bd8ba9a053d9a1f47e4245b840f9898765a1035a86e051e2b5d254376dc7d580b899dfb0f2c18f97c1bad9f7468a085ac24fb7499a48aabdc7a4d0f6e490fdccf5eef9a3af1d87c700a9ec79b82e755e798b5f2d4a7c4b6638c20cb7221173e44d8038a94779428c64990367cd09ed70192f5fb09bc4a01b1c670498a615a2f8f99dfb43edde03f3327bc715606ef2821d2b3c3cca52bd9e4744c158077fb1fbae41bfdaa98c843 0x1f4c82eb72e8b3d2098dcd6b51f547fc05496a0e5517fc7164efb2fd23f6e0e2a18e19a43bf020fdcb9442fc79810048b325ab10cfa64a81358bfbe1af10a55fb834578ab3e678498e457be0b2a2d3bc0c3348ea3d15b0a853e1abf76ec3714d8b6efff906ad0a06898e366a5e7c74070565846714ec84be6417b15560a68bcfe4104ce57ff54374fa6f08b60dbfe0b21c52f9059594c4c7b4107881db6fa5cd877835b64f0301949020e826e979f0ed735eb61da741ef3d563cc9c5d67b1c13735a9708adc849f1743044270dfc67f0c372ca0c548a3bca8527a68047ed6f27646ff5ccef8e642c96737414cb0f2c0839be924cca5502c1039c9822b9383da74765b02c8becfd683fa0395b33c12cb232c8a9263e87610478e0e481e736916c5f11a43285e3249d29a733504721c7e77a4573d7a5245774da43fc703c6562e6624eeaad9b2d539de2887d66fbd815b34ebbc1d474d0b800870e94b5d9e2aed5bedaccfa1ad24220fd09876d6b46fd824923e1155dd0f7790e960bba1cd64e46072207d4ae4ce1933cc1a31f71fc016f0e60e81728d92fc9275954 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_1 : PLift (MO239499.linkOKN p990_1 p990_2 0x795b0a622180bb801da57c667b41739bd2d15989a9d267a3829bc6063f22e0b446457dc42de43ff552ce001c02bdda43b802c7c514cedbf165c25a03b17a716667944e14dcf4093dfa2c0edc7a77da9302860a50a97186f4cdb2ba7a3287bf745725409f75d8aad5c3fb222e1cc6951770cfb667d7a61199a967adcc1e854d5ff7d96fdfb2d5e8645d0ea4ee6036ee7892274041aac13653a7d60ae3c8191494de81b68409fbac565536ae4ce9c5b7b8738f2b50fbb747f76521591d2cc07d9d3d85ee5d92beeab610daf5e7d827bb2c6fb81cffe8d0ec7628106089ce27ed02b5b841014ae8ac969489c5a928dfc7ad69a42cd8faf87b0fbfcc4ebf6d6fe3f2b3178f49acf51095d8db6fd34a015efff7568531747702b82fe2f26b45fe52d33db5a75f44b044142f4b197b80d19b004736669ed5f87a90a55a195d5af2b57fe1263450c1f1c658982768d80a9e4cd4cd0c324edea27bedabae51a8df1bcae42df544deb9c984a396235a9e11d615276c61a432fc7196d05d19e7ffc6e4aa0f1d6493c7fe9678b76557085a6fedf7cc3b 0x10c669fcdebbb2fb73c0b35e2ad06b6012bc4ed766f21f67b96e3a7673a62366bc7e359d28285e3e12b32eaab8d8e84d9a4ccd0527db2857884229538f2048520c2bfc6285390614545b6676e8edf1af1ea1f0de9dbc50dc8b69b2c76b16cbe12a9dabfd2244b56d4a4628034db00ecd19682a89d969366f5585f7b7930d1b272c98edf7974bf827bc2210694f149e9539e16e4a0286598a12626471237098ae5c4809e1ebaeac7fbbf7fbeda16e67dc63dfdbbdc6eb604bc904bc03f1c2c9cd3a3780c8635624e43794f524e9d60edc8058715dae3f62efc990376afc5530ee4e7417ad51b91c279dd21d3536aee17d58811dfdb802f59bb46ee7b8b6f3eccc2938f5e1c0cbc50ae649d84fe11cd150b459e0566738ed8fde8011800532ff91c2f99e036f0f1e171d17c665513e563713fe98ab223e67d4b281b625d717955038cd762d06d949ec76bcf592d33375b9673acad0ca3febea15056ee8bd1518359f52466150c229443d1fcb56d9a7c8d54321bd7f59736e2aba1932857f9673aff2508bcc42c8238069a385fa44a3cc6708d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_2 : PLift (MO239499.linkOKN p990_2 p990_3 0x61e1a19e8ae463d63248ed5826b121064e60eb20d3c7dc3fe8aecfda4802e3fad9bea08b1ab0c0ee4354770788e0b24f098a93ca3aaccb911588c9819eb8f083a94a667fb4d5d76b7033ab83555029291a651d28a5fc4982872c08d347598c5ebb703f54c2c94fb2983366060f1f1f6d9f5efbbf03e4249bf80f4b652c1252acad294cadd03f39a6106192d8218e7a0d7b158f019a019e1dcecef76d893f5a5cc9eed95e100b9b22274bcf0a6d92cd8ee0e71739f9261ae0e1f138e3a95b9f44c514fb00bff0e0c000678875749e01c8f957fccc2c86517fa664d082cdb130432779128941877c8e49961803eb6b88837f82ab434c58d93d487e0914a832bb40fe95ef4888c2c1ca33da8b986338ae59b1f226debc731e11a0886e56cc03514b26de23675220b1124d47fb2d247483f34373dc65a214537d1d8c08fe00882466350d10123f1234907358d115f744ce27300df9588c395c2ec0e8f0989719966f3484671a45afa757151cc7786ea1448b981af0cd7b67c8b9f54a3bb38b25b97f887aa5c1f134fee5b5c527827 0x5d10cee0f74c749d27820516f654bf819a7f34042414d90a93c4596d45122fd121eec861e43df6d4a3852e9fa5fc1cbe68201b44a35a8535e45e04cbda6316e4a0532a23c9382c16f3fe44ed833b019f7fde6eb34698de79058e4c20b6d77d2fe298560b8e26cf0efb8cec5a892b00988ab39cd2e514ac338ce9ca647e7abec68ae333df88be64f9e3dc7017c102c22b91a34feeeb810febb8c7ede6cf3a25789db57acb78d28756e55af9b9903230232063c413ff7320cd4636f38dfd9f4c6cb6ec4eb1e5fc32376a54e17e22dd18ff869029125c10221e5a3e476d52fa7145c7722986d8ed44e545b8b8b7aa759ee4c8398ae17c88e1b04e0a7be618d20dd5c8fa337883a170e988686395e957f1d1368a0dc1929e25669935d8f627e9dbab4d5107194c71cede541c824dd91e08874409bb2d98ceb517effef81f13524ec57d286dd2e74a39319b478ecedc7a4d1a29fb533e0bf56a103bad75c38991597d67f12f23929810c97ef50bd52ab6c699c9890cf3918d712102994cce44df9e4413e4554f51dff4ddda97919d3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_3 : PLift (MO239499.linkOKN p990_3 p990_4 0xf9db3aaf2ff79b6697d0e80548100149699dda5ae4b37b0d238d84babf296d48a69970fc5b2bcc9b507cc4a34f0a7e1c590a9ad42a4e82e6223cce57149d628ef2ff97b2a85418104a7a173b87a8427309aff976969f626f9e1c9220abb1e8e52e53b7b1e188108c6eee774c6c4eaedc0006888eb65c5bd36dcc18197f00f726d2e76557f3f5a04d64dbf568723dd9b428c30e0bb8493b318a0071adee62984f89ed19fed26670a3a1c7a3003741c4a6941b9babbc2a49632259a8b3d7f4c0015e01dba0dca093d4f62d7ce143bd1a1c49d88250a43a3bf76bd5d0bdcdbea30d4401ad17bfba991f1a9d7318a5e941d08db22469a3d73f927863e325a9a0309b24dc84427c70de86d6b8465dfc00febe5ecd2766ebfdbb65553f34ec566884417a64fad4793e3a65cff1f71894b2fd16a3c25838a9ca803232bbff35ca83d551229051882d31a3ad9c745410edadcfa5401ac73f6f29a18aa3c61b35290cbe8ce1fbae4a1301d3ab35268f9d59dc669420ce0d1e65fa52a7f6bd01195d86ece765f4123b10277b1f79ad3 0x1306eb8f2011ba341b0024cda7cda8bcc745eebcf07782438fcb502730ffc01a066e5169b0b2b4b21051e860d278fee0697db892f82ae270b3f26312578742e918e38a13766c490909b81d3c6bf78dd6060e0c6dcc52e82bf3df14610636a73b91ea5fb42a6104dd21f1f944a3651a5e11ed4df490213be3d1e8166c9ad198f62275c1c3e43e99af8d87297877608bf90c167f8e8ab42f8dbdeebf456efef01ac66b88bf9c51d7fb7317fb0f44d7f66528834bb8e8ad3a731febb56d06c98ea6afdc5ad6d4340e9d9025b95817136b6ed8f1d64b1cfe9688a07bd0281a346d006635fd625ae5ff0a6db5084b6e360d5564b825a5970bda9f639a260ae0f1ddb8116428c51c41f13924f7a1f4fd150353623796ca2baf9a1e0134081a61f1939c6ae03f3954ec7cd4500b5a3c4fa6aeb08005d64bb8ba9a4cffdfb36e662594604c7bd9b3869e6ab562ededa4260460c0bb5a65b426769c3fbf32fa9ab32583e6747d037528e9328ebc8133c4f2d29f3895553c6d906cd90a8e25e5ad7d191f2c69f6b8ffd2b74a2c58dd9c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_4 : PLift (MO239499.linkOKN p990_4 p990_5 0x1abb2e5c518ea4d98fe5d81a722ccb83ed28d53d6977d2e1be2457e8ec6c8604971731ca7e47a8fbcf1214f5b6685ef65b870192ce6d8f3cf84cd5f33a754f884406061c008da6abc63376663a1e1004629b53b5e38901ab7b900759d8135236a076f7af60f4f42957b180a11a61de0bc5a794d3414c06687316c7016fb2013960e7ce456ce6cd6a6dc7afc1fec1b36cc9d6f881ce8959cebb73500ed790487033d299546d4cb37f14fcec0d5812eb09105539007f144cf3b3efe8a2b0959a07e39f96688bf75eabb2685be1a2760c3455526a6ec9f6828892c384ae04c79aff3c6b9f769692bddab65066dd0b4b98d33cfb090f8e5ecc00c54874ee89c1cc8430b53622f162dd8dad43531d899f449c0cc8190c00a4952c78cd04758f60dd15eaeb4bac1dab0c69fafe1fb886df8d0fdfd9417f8254f6319f35e7ccd2f43fd5c1f6ae9352f50ed19928674590d3c96b06957183f7e6cd3c50d3554833d472eea715057f39c30012301c0b03775f6e69371f27ac82b65f0157d7baebfc5c209090f78b54a2ae7a47979 0x83d3cafca1c5357fb8f61fbad8b636b02350410542c96335bc5c570f9af0d5159f5c68b091d5087feb6d32280400c0effe1a8d1bc8a86e6ae8d0210482e0044491166b831eda8671bbff9c9d3374246954766633ac0da2c7539e582fb921018c0a95c0a2dfee1f23432d08e4fb801ae51a3477119d337b65390dc34270b9fffaa34c7f61aeff686411d14a30d009e1451218c21486f56276e7c37aa552d07f4b17d3ccee08fa00535d432e4f11129aed3fd60f086bdae481d341b53518dd81da282a5b5fe85599489746bb665e959033f20b38e38b3c233407683706efaa81f7ce0926be9800372de68096a366c57f7680b28b321bb7dec03e2ffb257be8f756bf5c19c0c0258959ab4675e09d7b611fc7b949afeb85701371fd08628692662a8810aa1dbe879676107a37bb78a381582eac013ff5966610776c2aab2d05cea78fb02d75e7cfb2a6abe67eb012e63eda08db389b4c40df7adaf876798064c80e834c7a3cf29494aeada1b5c28f459af45aaeca396f59321c198eec7e7d4f45fa9c27459398baea2f64 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_5 : PLift (MO239499.linkOKN p990_5 p990_6 0x131b9c08445ed337f8731a34f02636253e4fcc6caa7679b42aca58369e6120b30fa2f89ec26b5a76bc87dfbe947cfa3a07a3a1a3a455c85d1ad0221491ddf47b487db3a7a09f4207c41683faa33de28f5495f29f3605df140908204bce38f427c21117118db3159b50eb7ac9d801851a60c6edd45afc14bd228d054b95b045508f1f39d43c6d46503d06b3b412983d3b930d6357c71de842085074d054f1c9a263f32203bd546eb3cf6f0dc22c0f2a90edc103d945c451e3d101d85686ab5260bb70c101a53bc076c321bcbb21d5400393fa10fe85ae80f2554eada98a66c9af6f26a928164821e84d310630cd30016ebfb880aeea94289614ab691f866574634dcee67fbe064f7058a7c96db590db34832a17759f70ecbc409f8e7f2458c567cf0ec803b3b736a388f03cd8cf648259ac60688d3df97050aac01007fdc2667c39c8f153492db4c945c98a4f27af9753dc0367248b4f54d4a09895b27bd658f85f75a79e4e0fc3b33f31ab74706399abe888d303320e6efa5772e6f6cd9de8f7e6736d72d4eaf1 0x97f2bbfd610e6ef8b09c19eb306b9750978d33ba0ff0887aff9cde630e0f5e05c2de85f1e8387bf71bbb75384e3e0fec48803ba9da18711336b82ef8e182017b6b21334b9aeaf7ab5dd79bf58de3aac87fd9b411b2777e6859fd3d1a465ef29f2a58719499a113eb3772aa90505a3b8d1bb5d1c1fbde300ee486e668539ed2960ace5ce385d60d847aef26c4dbe877d03019191eedab4bdc70be956bba55cc7a1e0d657cf4bd0c303186394dd8ce3f3b999551267a90eff3a492e50676cd24deae31d57e1962a5103e1b9676088bf17bd768b1448249ad066fbe650b5bfc6370022f4a0811138d9c91ca6528d68c149a5bc4f78b77318bc00c88e5c3cdff5f939ee01a15a2d85756de6951064ed68dea7e43e0f1838eb8005b869c3946681e330de999481e821ea49bb1f4bb2191de707b3223e0ba00089845f141ee3ca260a5fc285e14ed89bc9a1ec055d9b7c14a468b8252382206e8c4c0cbea2f55709b5b3190d40a51d99b8749ce4401dea3b1c167bb8add5ba6d1a6f1cd16511421ad0f453f7f31dd790 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_6 : PLift (MO239499.linkOKN p990_6 p990_7 0x8169e457ac4ada024ec3b07753f69c3bda253534b01860d0dfab83fc69e8c3335f125b3271a9b7be0c49a89fed3f17cb63f87c25e1113e1fc96183347c36463e38fa040fe50da9c8848322d1f8985a3d17c8d1b470362e04ec50ba6beed6d03fd9745e6c3d64d5fd6e631ba0736be031392fbd8efebbadc274b92341301023cd16bf0e08600c49f59502c113865b4e67c6af6cfef9a8514f9bd184b5fa7c19a709e8eddc681b24a41b0d6b8d5a77a1a56f12009d6ba07f806ae4a091c4359922e9a1fa36455c2ac45d15823763b2518c3053b8564bfbbfb214fd81ea8c6e3e4470716aa851ab37de3e48e7db58c699a5498805ddfba55a86a3bc7de30d1089d6b3895e24f46060f195ced36eaf2f775d891e17b2e9b832423e7d8fb305c4f498d28b41421c66eae85b13f18d7cd03faca32f15915d03cdb5acfc7c2955546662a4caf8713f28beb47b5fc5ed022dbf30c4850036643f04d6e9816b41538367da6a9be446ca254851be4e3b2c5cbbcd481edd09b0e359f16317f77eb54797642f6c84e2 0xedf459a635b30d6db07905e520dc0f84d49cc385e9529066c93583550693b0798e6c18312cc3c085ec8237a13ec6305e73f3e38fccb44abc08b5373c77a1f14f245a8fb3169b21b2f319149e0ca6e95974a1bbca191f82f0caa3fe9887b40c6b5db29cfd232222c440f16c33f96ac54bc12c34f0287f4b6d2804d025aef5db75fab5bb880eb4a61f81d6d207f671a1313721c1b6e5b4ab38c94621e068fb37b718bbf479557d88af8504d4a98c719ed154ac1a13750d4f65aa9247a44587a5a1d687a9b62e1738173988745f57cd3965def4f54592ce300ad03de44443360910ab849806e52471d72c4fc52c3ae685ba0d2c56e2fc3c19fdf7ea19f8bfe2cde0085b3e1b494be8de00942a3bb2d88b0752856a966b9152d25ced4459902daf30960e5f4c41f7618e9ed9c7539c7db36315a9cde0a9c9e923d70483a8ae2fe998e073a17f17088e2373b20c06737e18bf86e2d4beb50cbe5832f6dbd714af6d22ee01f6c78bf6c8e254e1edc3834944db27f2377e7c391fb65b6e8e4aadb00233098c7b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_7 : PLift (MO239499.linkOKN p990_7 p990_8 0x1dc2e83b3a633d151c7606370e90e851608648564bdb8dc8e519d4c92d9a57d81629a7711ff62db1cd1c27cab0a3f3771189f9fbbe6636fae7ea6237b73f157649b627cecefaed60dbaaa1215e375eeccff67c9c7ce630758dfa2bf87b2d1abcf7a38d3487ae4769a7ac241664457079521ed8ddd3b330550fc13702d865b84ef3000d5d71b45ccca3dbaf0f8e3138bb2aa4c403800cb49bf0b3591e04ec9fd0f2f9521b62ebac3c6158a3f753e2ca606b609647cd3612f3722c479f1821ac3ea91a0c91b9dfe6f806f73a308419c7b7b6b0ad3ca351411ddb2ce50df43ef1970a0e7b2399c06e31b29fdf5fdee447d049837da089fa0821210867d8578b7cd593d17253dbdd5a2d880a74378ae23ec15176384d3bb16c71a9280459ec8735006578d5370cc9d598a834f6504acb9a4647d37eb352aa1887912739cc7e1188eb50b145dae5fa6eb55ba89fcdd203fd08f68e4ab9d648c4e501ecf5c8d7a1dbb534c41d174b30d2f9157251ca024ec2003e37273a79d2a 0x1c53069ed540da8987898f56c55746ef2aa3c53401d9978eaeda5f420bd8bf35c43a0ec850d27f209caaa5a502e5d4e31338cccff02354a83e683d06d1041d78ad539a0f7749f70f6ae0a2e2f83245f0081d49b48fb882f85a01e45100dcac1498106263eb1da8326920c6b26cc1ab4c2968fd4b0f9f3236bfd88e53377611cd7d52ecf55195af47aa13b973818d8f8ff75bdf2dcc4356f667884e88a12b60d091b3b03d778f670d1da250caab09a7ee4db5db0aee5d92a1ae58ac09e7b62842560390c0c8d054b3bd265ed60e869c4268aa83e57e413d41a6752e6a2b681f1f90becd9b21fb77f3c0d376d425e42d9df6926919257c4f3861848149c393f7a8679858f73d5b04768c4d49632c8fb72b3f35b9b51e09bdc6556890656eb35b776db262d19f3be52721d50875ae98c32edbbaafd6ee140e1bb217373d6a50b9a352b53b70fc9d115aced1b6bdb532ba6336335cfd6622618efbf27dfe8baaa0e44a64a8969e2c2764f919001c1989dd95a8669b43050ab = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_8 : PLift (MO239499.linkOKN p990_8 p990_9 0x5382dc954d68ce8981de0ef57a318a9945d32fc6b08aa3d5dad6c5425e6d7a5d482b2c8c338558ab70f4e8ac458c00322a006de833beb693ced78a465ef2e6ce15c67bc7b8453165f01772885e8bbce01370181423010c4f4ff9cf3e456a3f962a4d1223896edf7b7067401c07b52c19e6273425761cf9f20d1ffd0638357c44772680a2d4bf9efce14c4714af6c44669a6acf00a5e568e4fc5517b0e2e4f69149778f64f3edf679e5c237be44a59116f18f50515cfc3e5f44ed9bb3c096457e0d87277d098be637c1c45b132dca307afcbc5fdd7a90e77a0e6cf1227367851f015cfb82975c796a1a23679fec7123a787811bf16d989c609998a5cb534c91d9e0c4ea578f2513ef843bfd53262217ab6ab553a924824904b256e109b28c38f38bad4ed0513eb7b0d32c2de8a3440a54bd75e65b841deeea4781c49b5a5c5413d7fb842c420ccacd39d75a1f33850d4baadaf7cd416c06261d657034280c94eeac8476a3ed4e4b8711 0x6c1173b37276064e2d562043f2803a53ac64e911fb6175178783fc1b1b167ea09ffa5a60f7000ef7b6018c1eb19167c6c19be78215c6d129efe742171d2f4140ee46c56bfaf3acd7003f7a15da64ae28af180e143b63bc4e297e30f80c8450edac3e7ddc6233f66a1f84fbef79b4118ce60113d2220e023d9bbde849e54d0ba0cd8c61ee9e9121fb5bc45dabf8aab6a50eb1bbf37f23c7d372213df655ef0512457d0702c794c90f8aa6b533f741c22bba3ca9f976a96d31f33ef5276063b77c632cbf3a9900271504cb6c099e7ba084913ca56d76f466ea98e7377ccde601944b0475aba3be13350471b418eeb626ee7da38672d458674c22ed29c19e9760490ecf66294f832edce20376451ac180e2adf689b14509d5bfe014bf45ec157b67615d26d631af691845b2c62f366686b1f79b2c2c105ff21ac27d37a6d7b266ef46cedde8cf42cc6255b7f1e72aa3a4dab902e5c2d9c679435685edebf61cf21e138f3b0078e4248c65 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_9 : PLift (MO239499.linkOKN p990_9 p990_10 0 0x124e5904f6f4037c310474895ef8b8db5918846e9671e84c626f684b69ca0b14025225a401e211cfb91180357ab7a5d18694e0066572445737a64b5690e42eb011491cbeb608ee7e67fc70f104fd4d4988298e08d969d86ad5a872a8dabf9a69b76a984e993d1f6b2eaf77e47cf4239a11713771db3f2cd28af9c7a13fdc5b1eac2aa9adcbc985a380da0173ef85e07239ed38cb74fea43cec6d2427716ed58e9aafa5698bd75cc03ec42a58a0c9f4fbb7290c3b98d5358b743a0f4a6809f7def968a64cd39cc8a1b47938f04b216a3a576063491a1fd8a70d052be14b1e2eac7036b118e321f6d8d5a6f93408a74a224f77a37c51c29812c9daa72a115fcf5e27747fdf923d5b0fefb2bddd48418f5220abc9835929e1a6b8e2899499b1b03951b3a3cbed19da1583735505d19da19469ac71a28f547f13b2fed1b0441456afaff1c0070ea914277a4d79ea7d94d3c332ca17933b15634f05f23297a7a5492d6208f4ff18276f41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_10 : PLift (MO239499.linkOKN p990_10 p990_11 0x4fcdc843739b98ce582bdec9e2aeb6f706d81af75ceca6cbb8f54edec7e1f91ef875d8d3253c5525981b5756d9abedcb2af72948800708e9e99c2b8afc823db885c14408e1cdd679daea59dd72728cac4366bbe5fd8ff1eb439952352e21ed737cb0637b2b50f59b41e80fcadbbe97c9ebf19df1fb63a17f69c3d982e79347807bff75dbbc4a53f1da661162e56a226019da54007b23d36aeddd495b2b6b49dbc1e2dbbbcd68233b7681be5526599d54cbb85e39f571356f4d004f1cba5c99b386255ab9e425934672d7d5765115a926665f09cc83ad1baf9831ae631cd98eb3514d79a1a200bdd4c038667d93b963927ee2db1febe845e2e83069a3fecd80b059cacc8060688d41aca327663be0386611ecbd9131ca3cd57d66ff1ac2f54e65220da6a59fdb248492df4fdf76d8b11aa7e0ae87c06eadd54f0f284c4dbcf5c69ad40e6aa29d7c4c121d5974fd68d8cc841032aadd20adc828704497c656bef2d9d90e93d9f 0x3c031573d85151558c1156a83bbcf302c7139d9a286a0f69b8645ef77eb73afe0f981dadeba79a7d208384e46bc4f85328780f77a3cd76917668bda111f560ebbadd6f026b2a3ab1235a8bb7586a60e3b1950f8a8e1961f9781865c597b2b66ea898d9c76679cdbf72afd307b09f29ed83d413fb61f8ee7e3b0c392654d350215c074cebcea0384144370190f4184bd3d89fe3365085fe05a055f6b167c1606062ae6b45473703feb491b39b78782d8b5d63902e9436b6ce2b1a35513da9471e9c4f21dfdc3b2f543d7b2dbfb0e67ec8da68dde0ff75114ec60b234feae0065859b220f62ba73977c1fdbc0647c10235ee143d8de251e21a54d0d144e5a96e7ac4282ce0cb95790ed14e1189b35a86dd4849e02bce5557eb845e1811a4eb913f0f1e4df2d896e9a5478d2ca8aadd87ef6bbca0d63d452e0ca4f43abe8388918363bd7570a94a209580bf40f47ec746091cdb3646882e9f674d58a4346d06c8d2550404ffaf5f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_11 : PLift (MO239499.linkOKN p990_11 p990_12 0 0x22cca4f5ef7c30b0e3af7729015a8798c00e8f8e9fdee70784a916dcbeaee64b61aece6c146fb7672a0b96abbc898b3bc03f03bc69d19ff0219de43648ab90d92457c84b8c39aa52ae6d0c625c321f002438c516a078b808d63d3eb0d7b65590b4d1681a53f34ceb7d7168ab15bd141812e568be200b7266000e35d80aefd3b6aac6e46645678db44d095dde337bbc17e393112f68f0e7dab0c14f96d9169393eea361705ab9e818b21de93622ecc2c0acb90ba0d5e1d427960ae68a102b3ce657023cbb7240d113af57f2c578a96924547305bc5cea286742c8241b30fd78afc2c1ae941e81aa161b5a8f683e4a03f731bad0ceffc5fdc73b5998b4c5d1e73ba425df917e890085c10e81934832018f16e9b3d9789862297bca6d5efdb15e2380c7fba6828588ee784c2e5266b9c3c8cb61dd1d8f5ae87802de6c05e4c076e2f4a53bba17daa5f9b019b1ed89615ebaee7866e36c065adc5631baaef21234a5cdc44b6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_12 : PLift (MO239499.linkOKN p990_12 p990_13 0 0x1dc446fd8d80f760a877842e56dee0ed86a865a837d3b8e4f7580d57e2c1da4946f87918a8974dc5f831918458bce52274e446c86def1d0fbe9d650eeb9810ed9f664cd4cd9da79a50c680485fc272fa746fb7ca4c3c81db1562e4cfa9f5143c825655ebc1f99706b7709c4f5ee03367e695047328340bcffe8596c09fcec087697a52b1d52b5cc77f20a746099ef4f2433794f27015db1b6e4c98cac10aef4838d80a1dc59db23c0c0201440dc9d2125a1b7f6534d0f51c0a5c0b1fc65434a9a8fe6a68d3b5799170adb928d48c1b152fcd1e51c128c59a17e7fbc0b0f2e8691be4e5ce2df53e5747cfd97c621afca10878d3be9532b7128f180c9a1f5008252fae101ec92558dc883b2f2b4c957c263837b710923f2b6317d152333a8589bdff64b561305da50916bd12fda3a90594aaadee6af8811ef3828de73199abd4900bf1d02c2e7676bb3c02c14d6a86c8e7e41a2482becdac6a25864545574276e3b4b4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_13 : PLift (MO239499.linkOKN p990_13 p990_14 0x225dddafdf2ac0724e5b17742ddb3bd3cf841b9d98e447e317c0b9357a29ebb85615a51eae5b9547d35ec1a117feb20df81244f75d5ac5a9fdce8a602a1ea054e04fd50d4ff4685f7f626b8c6557b787e183fbcebb94f66a51f8ffbce71c63d01f9b560595e46890fe12da15d2a259c15662c1a1833d2d7200e5498bff8b0b8105d1a3042adc58e29372ba05fa0fe88c0e0ad4f39e3adba1d46e3d775ce27d48bd1449e521bf4e761ddf46fb9ea4946e1dd017d15abf1f83e6a69e8cc381642325bcbff7e16df9f4446115574c72a452991cc0270102f3364c8d85dfd4db2f182f675a6a9f5de583278b044e9f39acf92c556dd4bf8ee0cd60b04206b30f7a543a1d87ac2e489cbc3052733c90a708fb7a977803d3ccd497a4ac84eb6661a5562e4ae3d1179d43ff5769b8345840ece7036db010fd4b605fb7760faabe758bd56f4c37220cf382690c4477f80685a79dca7210d572f5d0b81de1145cce189e 0x4969f326fe828906b7f83c1f80800afd54932667c9578c4d41a3e49b15c326e5617cbf45b5239b1ceb07e4d5b8478b57246d0e6ae627fd7a7fb9e691ebd9c6b4987a85dc8a52ce8e25593a820ea6ed98c9a11bc0d43283798437c94751670b7bf6b898499490129027c064fcc6704040f883e7d83704eb84e31708e9319412f165920bdbc0cb6ca98be628e393963b4e4f03bf0955bfeca93196044fa8193f1b29b0f0b00f99cc8f85d116ca484ba16513f97742a2ce1aa8e8987fc92b87e040981e0b8882617dc186cd0a7f09b0909dc9da609898e5ea17d42f1135f7a28cf4211318dba6917eb7fd4b2dd20c4174609dc0e864b3f1adb2c5bc383cb1662a6da4c647886447a99a9de2b9d41b965e609913de7758f2256cf6775b978e8359c333eae07110becccef122c61d324d92947f700293a98aa282bed101cbf8a279edb3464a50bfe35cdc1ae9b3d192f127fb2574ab66073bea85c2c97abd74ee6ba = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_14 : PLift (MO239499.linkOKN p990_14 p990_15 0 0x100795a378156b54402f37f70473e09f992473988cee06c97fec1b6b01a76af7903145f5fe58356f48fdbad0b273f4d7da099fbc3620b938cf42bf4fb3ce93cc41784bd5bceac71c9c02298584556f0b2e7e8a63e46b031c44759a3513f1dcb436e60ed172808574d7874d3e3e3124dc2f3b0f77b6a1ba3ef066f3996689db64ede518933bb33a413d11f996919f22d06672d475916e3d55fd6fedfecb061b61a540bddf98dd37afbae25eaa0023ffdb6738657ebc58b495147183f0eb8d893fb228c79efead16346219886a89b431b557eeea791cbf64959dcc7bd36d070f6f64dcdc2f02ccdc3a0091186fbfd06bc3297addf314217f16b64f54b9ffa75de9f5674989e9fbe1a1bc22ca3fbf73d28a5686df740846891791cf014adf65189598d7f4471f5b12afb9650df610cc1782b1ef2a9e5125ac955b44ecc388ca2ac037fab5d27861bf1406385a947ca68f63ecfb973113e76d5ea8a18fb404386 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_15 : PLift (MO239499.linkOKN p990_15 p990_16 0x808446ee86d2134503a8655ff95c051b22012ec3516e8d92595f306024d0fc22712095fec9ff45b3c1f8d18e9bc282b9a571db81c5c7b73870300278fbb02de9e7a938c2c64fae5c59b60d1b5b570981d0835a558fca98b9fff10031c304f875ddf11aad25856a6ca911d0c676ef45a5282cdf7b90f8bd237362f5d785d06a51fe1db51b50a6c5861c649b839223e353acfc567e627008f45d4584596f3760a80f57c500ec4b76592c11725c1ac06abde04276c3622cbde7e9ee6e93f27d73a75a2d1681e274676aa1d223b87e323d52ce7d56ec52d2c95a12a7d75454773ffd9b62265baafcb61275e0115869c4a2322ff92a60538104ef1b31a1b712d7ffac34526d89afa5dd4ffb2b441e6a1f1b9b051814324fb7c6211a9862224f001694da4c4316b3b1c7e0f9d850623ecec7c4e992520d6fe751db4ee5dda1b8a4eb7688c1344f81fb1b3ba1e4570e9518bd51d2cc39231fd251f67c1499 0x128b2c0cd325cd452d7a862b5bef7deab55efebcf3ad2a2c35b266388c3366de12c920ff659627a68e45cecfc8107488630a2c05d2beeba3d9b21f164f16abc44534929a17e7d210378da3b04bcfc90c89047d1d3b54e0a5015b454253b751848835c0453024d7a2db69b0a2140f69fb8cadbe893d8ee47d44eaa407ca9d52dd2eae1d16d017544ae219fd7f95d7705f1f55aa2cb45f3d9b5069ec108bf4fea2d491b858eac769efdb634f55b830b8581e61b9265d87d2df7f2cbc86760b62503bb76221c40c738f007cf23abac6a52b4cdd9b8985f4ec860ee77d17b76fd2b590aee720d8cc6725fc85d27ac49f3df964131aef14fc0c4c674f0a6ae4d9186af031f44e1dec9788743350b6d99fe239cdad603b7d288576062eb95c449e568704f265feb37954318d20619e22b3d0a5201b39399992b4c3d82a0f67ef05ee7f7145a4daf9c9b63e41966c0b93da9717f91b38557b010e530a802 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_16 : PLift (MO239499.linkOKN p990_16 p990_17 0x43ba7dd9358293f2b75adca77899b5605ad2c35e2b1dfed043f10e33dc355e04dac30f55db15f4fbee9e6caa6d27ce165fe40204a5f1d745f9ae51f25385d5134a29bed6d9a8ba64ceb68aeac1e037214c60e19ec7e632ea382d5dc1460a63f153f20d536185a60aed8f8df7100c9b2c45e635a5843399f355c834181041b2d5d9f7d28f61c3b0a58abe0d333310b6d7c40d4a7da9ff46fd00870de6c77b45fdaa648b1080c7de1edcce786b2bf4b4274cb45cc46affe59367016ea9fba696d64915c8788e4f18bdee871fc86574d3aab1c0a728c7dc3b72d5cd9530a11b7f33fd63c75e2382943af695ba25237970c8d79a17e8b6579c50eaf0464cbbc9f4b1c60fe5d4c8c3ff4715300ec2d47db067e341702afeef1dc76f27da13c2ab7114675da20fbe2a95f37d7be62c6b793044eec130e5ae9af96908c6ebbba2c0bdb03d29c39c6f0baf4709a8a2d63fce74c162f03064e4d9290e 0x3ef4df8e9aa292a778b378f982df92652a6a27f59e88f9eee17d3d0a8aead91e94f0a7755c153bec03040afa63211e677999358ac4141032eb9c074f687770494531850687564a8edf52117d0eb72b13edf9c98d2017f35ea11afd2736b1a6b1a682c4e7d921415ad1ca4973578fb40db5da8c18f76a001e704cf74e75d117effc320cb288511bb3c2669a2dbd4371807cf78acc80b6a21c46c9fd8af5bc623e7892366268daca440a24cf977c97fa9dbe294af20d486ae18c9bd26141bdb20ae36b49a885325042272d409b4e645c9c45d49e87a45d89dd7afa14539c5f340837de530d526b38f0979211330725970dedaf74bb8dbd17f9ada9f32485d2b31f2332c90069b2ee5754779ce4c08d3bae799cbdf4c546e68620c8f465fe6d713613344ed5e3d45a83c21ed0a69ccfc6b31dfa699caa1229f333e2ad373d2f60b76cc79cb5a3ceb5cf2f2f19885b05fd6527e99b4d7945d5f2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_17 : PLift (MO239499.linkOKN p990_17 p990_18 0x97387c0865fd04ca4af3d42d3fbea74502d7cbc561cab1689ea8efa29a87b406b385bea6cb2353f95bd7c7342ccac4f216c9a43937d23d4aafe9db9a728a6d8faebbd93c3319cbbb3ca37f20d38ce846bea71d102d714c07d5ae3f9afb244d77e30eaf3b0910318f8dbeb2363bf3c1e8609700612750816b2197f094e2aa8e225f77206ea6e4bd425adadeaa665d420f44c7640bedc58f22402924ec95302d68a821df183c204a45df76c1a49f1e4f21d0677c70c28ad533c5afe9f86c89f5fc57312f095c2ad24cc4be7fb3c51665ea61420cb44abcd84c7590ea61c97a6352aee6b4100e7ddb4ad90af1bd35fb5714f6c4c7043be2e83ca77740726466bfa56e8d2f6000e2965c7cab9eb28d2472790e5d892deb2c733b146f03a7c8642980eb45b4713bc4852543190189b07302616122ee52f2f5a0b05bb46d236eb550164921664ffd5d7eab5a57ffd5ced6e571c13d0c03 0x14baf91c0f331f1b3ebee8097ebb7aed9c6fd66f881c2e0d79272ca1e753ceec4797633d4b3291e0f8e9349e43fd8085e2e8b2dc1cdfcbfffc18e7a5258eb15127a5b23ad6236acc05b30fb203594205e6cd99269aa0f7dd191ff066b71bc99d00ddff8cb038d1ffad1da88b97103ffd5c970c531296ee876f7d7be562336c36b9524542ffd609f566d8a76e1625a457805058a2ab347325e41bb24e9d2b45fc38e72f4d7e68dc11bdeefcf08cefc024fe7b9040fde08e7cc1c1fd29c29afd9dd1c7620ba7cf0394a04829424c142f7a851c167fc8b96673cdc82d631d39c596caa2bb0a007d7e066fee70a150929b3c4a262b3267c5997b7188857c207ce05655c14a901d5d1e688235f6449f0ba17e0a4a38acc9d9bf6af80894c702e61003552c8e401dc94c233949d54de60c1c5043e13543a56cc86366c7e2cea95a8505abc8996f0b798462f21531570cb15994695a1b7ed = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_18 : PLift (MO239499.linkOKN p990_18 p990_19 0x275d5ff133d9a6b9b7cd99dd4184bca82027fcf9d8b1a43af9b812a6562bb86c6fdc6e4639f10272de043c4e9e47d4684d23e9118eb9dbecdc025dcff07114159200b70acd2a74eda26004afb2a0f5ff97d75ee71bc1a34e48a1e686066a9ea03bdbfa73f0de4224d68e58027f1b1e52f74266b997fc917923bda6cf06ad05ae99c2a7b236ecd3c774ad1a03de26533d5a3bc50e49e6c9c28192983d62afab9acfe576e5c044d1fff4e2fd5abbf0b23ca2cb428559dd14ad1707e718975ab983822feb4714698cb35a2388d60b022d10f593e4fddcb20ccb6b6bdb0d4d47694d83772ed22c396240ac5c2033d6d28899a4e0e3968ee29175ea7159bee34a5bb9bdb23157b4d4391bf7fa6030ef89e74f8aa7babf9a2832db527cc26c1273e0b8d4fbdd211ebfb51bbb36c075ca2be4ee2f7df47c69cbb63e75f70218ec2fb01783909e07426a37f1d6822a806e3646 0x15eeb1d4ce530d379ea31aab870f79efab013a4988ddbdaa2a5fc745b11f4c1c61a063ad7333c36211863037622ff4255e075663789fb7f29a24e263a3157a0c6ea0537b2c318b6265b1a1e77bc792c65d32c193aeef50b25cc805a056b62538e215a03b43a64789771ced61e584c9dfc0445093545001254ba20431baaa2b45bb936d99100f610c87eb14509245e5ed1616abc2f91c2cb430318004e6743ab377b4e9e9ad837749203099f4c7587df687bbf4158dbfab4ae8d0da24f60815e92646c9be988eb9e8a28a4b91686ebf0227982cb3fd8ecbb2e7e4871f7d172610281d5a58653fa9f544bb59e3cb5d86814f615cb50140207929fc7da56511b86f448b4a92c25bca1f2052ef92cc61edb1904dc0250cb6f722db4231e0ccbb2ba71bc0fff540e6ec917c4feb3a50174c1b48f8d2e0896da3c45b839718c7dd9a84cefd12a10acbb115781be99c25224d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_19 : PLift (MO239499.linkOKN p990_19 p990_20 0x111bc9b8c2b88936c6f670006a983b7833e6c31400c62282ac3eec67b9ef71d6067b10560fc8572f7498bbc2cd5d0f23c7a39f157dfcc7f2ab655cee854be06a7979b8ae0a2ff7b1c8f5c94c26241f8ae694788b38d0dcd5b78a1b13433d44bbf71dde9c8d80e7a2943f3091542269c598508885fc71f384ae4dccb8726ae183b98097ac814ad3471e6f49ea5091123fb5d1a39b52c1da68ddf65d3b85e5176c668717b9ad15daa1735972dffdb1420d99f78dcb582cfd4d6e8137bee62db30ffdcac5de7ad84ea29be071541e7e980f444086bdd7c34756c7e8d318893b6e7450c63cb07205196d84d22b75cc703046ffa2a10909baaab39760a56f2ed63efdcfc009c7cdc06935fa06a13a3267c0512057ee86170d177bd69a1cf454051ce5804d9c87dc17f3234b80791750b7b689782f1f4ca6c2b18005d505a6713765210b92a1076e47b6dc89a1d 0x20588a2d3218ceab3bfd39f59311e34b0a756f06035daea46482855ae25c70676d72405b98fd88114bec9775e941148a8f5926050944a745ba0ed5235d490676e5bdc8b6ff4e421664230a72ba11deeec00d4d357347c5a66da8f3d748c75dcabd716c52433543d9d40a1204046dccae6b23b97cc1f61404760bdb19319184b9ed1de13b198f62f03a8e481e3638f32438ca2afadb2ce4829456b36f4bc061fcccf877b4a5d87fbe381090c8f22cbd839a8377e9f965c12dec99333799a6d007bf4fc4c87a6436e4a0b79a8a5badd2381ce0787ee34c73c0fd06d7891d850b541fe1d15d31deb0a900c2f20d8abbbc5ad3950aeb7933f34be55f907fe4fe748ced017a34703f41625190f6cd45255d2a6f2678714f90cd8fa6d681693b707cfe16cf8893461aaea6530bbf256e301e6af219ba6bdcda9b999c3c8d5008c8dbd1c2872f5da4283c6fab6ef = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_20 : PLift (MO239499.linkOKN p990_20 p990_21 0xbc55cee9cbb09c13b1a1395c7c12427f217541c4dd693b9cc3a3beb650a1601c035d02bae64b28c02b7f37feab17ac19c1a5438c27ad89eb5b1e173771507be135ed5dd94d4fdbe4ed34c201a843c22316b865b9b0e43eb5164b8c426b79b5fc0d315d8fff6b013eb6d2642403462b91b44f472a47b98799e350439776882c7aa6ee5d1f6b0e0f4e7ad7bc2699579062dd4ae21d95a66397a0169fd01da82999e305f22b4f19cb830b9ddffa26d1075d6c9a2363359c0e115a143cced9cf1eaf75f6882456c42c77d26aabf1c7547ca4fd6fad18fc68de18c7ae26bec38f97bedd5b95d44884a6deed1acc70d5cdc2ba07db12ce7e35f4049d2e31e180b9e505b4247581188db956b4a6a2568f2bf61aad70a2ccb2fffd127afa9ef141cb484cecf9c9fe32f53a468c60e930f90aeba9195ba2be6432bc80f060dd76d5bfe18e22c8230aa9845646d37 0x4eab7c5cc27d292ef9f02b6ac9090d93ebc62a529451c8809f107b79438fcc32317599b73ef4964913d03b312b40f64808dccf520d95ff9c12e1769cddd763637c18f889b8ad681b80d52d87fc60f26c18ec191402cf8bcde536c31f663e751dbbb13c05441615b1c2b08fb1ad596c9658799a084e0e5c8befa2559d463b06688baa98c8d15bd0edd6b237ca454810f6641a4f598c5a0b59fbf3bf719c54c550ca9138385bba7528097f238657241e81116d283374a2a4eee7ba72c9f4c0dcb59e5b884b70f764328e7fdbc6b551079614fa3c65fdb4bead565a6ed41bb1edac6ab8a95266a1b9d3349e05ab92b9a8fdcd2076479713e849f9d80b2f23b63451c20c18b3b09d6d4b189ddcf9a73af01fdf6e1fa85b55e73c646b0880100bd6a6005184ef95ac46cb6c5b1d1ebeb4a10ed45822ed3b4deaff7c97f61c0e42fc1c41c6bba370e597060d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_21 : PLift (MO239499.linkOKN p990_21 p990_22 0x9d8c5591793e2f0aabaf9d9afd09c5a233636d18f7a64309803c5307dcd042797c533a8567fa2f3ee643472ddcaf71d193c856b18f356bd2ca8ce8cf74bb440bd595acd14b6c5d16fcf786fdb7e35627e434fea8b22e9f3a0f4a1ac0143b6076eb1e7165364f16efe1f2cc0d8800dabfec016cf8f5318602a2f6e447f8984f6848b3a4081422f81d07b24ae65c13d0eed175d2ee06026d5f8ec1e0661547de5245f02012c7ffb3fda25676d402eafb84952d30ff9f4519fd23fdde48d8108fd9fdf9382eb84412b58e0658143a6195085b1ccf8a0dbc2196e45d1e47cff87f172c529477f462169d582426992fce4df58dd4c175b65962d207695f5edae028668ebbb930541320fd9735df158629ee70102716924b4cc5d8e34681acd4a8fa28217bd1fa6fdf59809c57167d3319558d7a0ec8b1e1637c9e7ded7c2e49c99d1ea413c7bf2a17c 0x12568cf3ba1aca2b4ebb18a20057a02ac316d298f9f12e75f515e530c43fa06c3354057669e4c3cae2905f41bca7bdb5374457ae802ae77d3cfdae989e0c8eb0236d7851019ec454b639e75b4526f1d9dbce903f45621220fd08b5bbdf1589ff4e27a16a51269f77bc952e7c782c2c341548fec187039c63f490dfc94a383955528a9b0f3c797404334427c79424555632dae3088f12e136c3b6102354a62234d39e7daada5416996cedef146af220e5f58cc49ba092b610e7cbace0538f393874c6a94c64762b35622df44bc98ca1a9f49af88772280e2551eeaf69d29e3a804961e88d7764edb60dc42cbe12acdf29e63767690444a8b0ddfed8c92ecec64ead2692fc4b4c9db4722396f4dfefcf3bddeb5804674b6f856180747c06e382a0037eae48d267ecd2410e7fe29bfef89a0060972bc310a66fef613a035ebcdf3f65a4708a5dcea = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_22 : PLift (MO239499.linkOKN p990_22 p990_23 0xfa3c3d6081b16c666e7e7ca020e059954041056ab8e8a94de2f9d6a30f7f762018b55aae10101d7bcb880ec8731af0078b0a768acc8aee09fef9f8ca39f647570c696c0a73b563659687e371611f17c01ff0a7a2e00ab62e5c1e362861a4ce91eaed2ebecc6df6dc49135daab8b6362cead0739b6482b25de99679f1b4d7b4ba7c854f9a6a9f6c24eb0399859e89491b39dd7e87a96adb12f8c693d0a17d9e881044f107983a9ea10182ceced992fb4c77f0abd2c6c002366d95598e3c6aed5a0d671d1cb635649b8a1e8b7162abf22bde866a1399612d712941e3447d0d80e0621cf54a09910f6804c15f67c20e644b0aee67bb8e0a3370dbfdd342c818735c92d4d3acdadd1413afa10840ec54be7e940cb884340a3643b3d7893fc7ac3ccc1710992a463a6d73a5d0ce52c228ea4f311c168bbd092ca3cd1a73abd37e897b9e677b4809e8 0x8c9ce71cb528d924476c5e3cd61097469184cb0f291bc9877d56bfd41992b9b96fbd91c3fa6b4a7df6a2b492bd2d82294a3e20a53b77a8d7f0c8a039d623f7cb60dfaf089662a2f579555691428a40c86972811d1f8534f833da2674281481df733a012f3a8a82ca54f4d1f9fb0a493f198837ca880b5950d7aaad447a3b381a61a93a7e8a779fbb8b47b94e1a268b355b01a80f7ca7557f4fa1730ae94384b519f225642663680ec0a4d13e60211f6cdba29b2ab0256e438f62a6cbc7a0870c269b8bb7085affffdbdd41bd95c9c719dbb08f8d9871746f221f4435e7be13fbe72216918d794f078f3d88e91e03b0fb30b2625ff1a0dd4d04db4904e5f63805fb200f37afc808d330db80324cb08ac209e25cfb8c4a2875fbd9b90b2ff31c6bb039a420ae3a445362144ffb70286ef200ae6c54e3ad920fcb83c645bb056e8a39c667bbdb23 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_23 : PLift (MO239499.linkOKN p990_23 p990_24 0x3d831547f743b8a4547c8ae40cd2a85a6476a6394749438735a2cb4b5783b63cbde20b473d81483930693b091bce1e0d433aaaf445226e4f13b4ac3a847fe6402eb32c518e5955988392dd5da63791160b5491831f121240ecdf48c264c4a6b1210dbc43bcab34ddc379ae069bfa6500cc28fa71d86f80a789527e6d00b021a16b421918fd692df8c06c08e0b8169dc0b6a1df24b3970aeb145bc75b6de4c464be5b6f317ac73a2038c946857cfef2662297d372776b38144cf10a78caeecbcc97bc5e06334789fd4f1127ff60b6fb74f4e26a2d189c8793ae030ae97b9d1b57d9a040b08cbd5e27d8e37d8c87df3b7a91c3ecdc5b3923e076b1333f9171c76fa6754883cdd9e71ec1ea225e14fd8ac00fbde306fea54909edf34181f4eb0bd6e6b10e82a154eadcc7240c88fd47823722813ce6fc485104c0a577788d823f4c3c422a 0x1956e1e3f70c6eb37add3838b337234c52e2cac6d1ac2c6700f6600bd8eb57d3ee0e9b370c40e6698284f93198e2eb3acdaabee98a962cd82db0c0ce9488a0833fabcb88e62c514242edb5ae68162be2f436128c8c7106c7aa6017ac831c9cb04f215c68032f7ec049f3aa8f718ab6443302521c29d82ff8dc50c5ce3fa1d15f3cd35ae1eb27c04913b4710a14fe61b172705d682a7ed85a9ed049c6fc8f14ed46d866bff70cd8405d2ba8a2d8aade9efa25c520538a30be6778685b86781978c294716b342378c85731f6acc4c19af7ce12851d216141811d5e69d23ef7f09c6c2126e9ef46435fd71a060ea3943cbf555b5a43dc53f757ebef0a67a910871367114ca532b29ff9bab4665363c9d85acca9f9d2b319953fbdc76950709c426190d16e612609cd537d7d9daea1b9dd1e14acda40010f897d81c69e86ac8c09b40f157 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_24 : PLift (MO239499.linkOKN p990_24 p990_25 0x273bee3c277a009ffab2d55a1ff630dc3d72773f7a5ec1b1a73ecfd356c3fc3969bc59fe2dd9895ea7acad0c768a5c3b618e5bfb052cdadc0800fa5dcb2383c7f711b2ac4a37b3fb0292885540fdbe04cd283b0b845c8d11043b96917ccfba2ac05360ac211f644c9e1a712c97940aa77d6e7d1cdacef5327bff1a8b47fc3bb5589cbb86da90451069f2d9a3c073254c5cc53f23037441d5972bbbc64243d243d01d3bb85454f8ef57c17f9d80c14fa37ae0594569eadd72d6a43c523ed1723c295b4569895739328dd16c707581c7117a07934d0c54908b038887d06210cdabc1cf2cd67424e09ac57872d757f7307db2dab8fac76a6e80387249df27a2331d4ee99acb8855cfad6a2b490e98c13d286609538ba10befae874a13093ae846bb60ce63f3bbfe624f1b5b427cdc00ac522c513b5612eadaf3ac18101203b31 0x6eba50e6ae6350077dde271c27a5487b2a4333257921c46e4a2748e5c7953512c2c716521ade7c7e21785c2ebe37942b6f17ca10666fd8b0d5926011ee2085f93db6eaa13baf0957bc9966551d81e6517e5ce7c7f8f2b115cd1d230314538a6859bb15c6e9f520526322c36d2ed00c64b693ddbbaad0584b6f0cdfaff981a6bf45e506de8fc842edf6615b1241322c178874ac472f2cea2ca55803490f44c8d405c33680ab1af54652375d28a86f447bcd603d58b02fed3a0fe88216037094c188d3dceba2c5b0aebcafbf8e123ba280d3ece7a6290b38c87e953e540b320235fc8ba147ca6fa90d8ba3663859a1876ac2b7de8101cb636e12ec8df0c91ee010a2523168eb9be7d831b9575f0c9b9f8dac0652118da389163d93adcfa76428186a782477d50817be3a24488e427b3765a3514e585bfb752bd280ccbd2a9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_25 : PLift (MO239499.linkOKN p990_25 p990_26 0x3bafb256cba00e56edfada1328b95f1b2d620a566bd1dbf0573a57608ae95705460ccea38e9d0a0aedad589e9ae6b1c4a3769641b2246ea33e6b6c6bef95dd23f170ac2d9248a7feddba6e04be15c77aaefe84b54f36102053a499963e9bbf786c031688c3a3a0404da45d8c751d3cb2b29fdbb7f9e1f9d7f1e8584a423cd4b57e57a53e9db0117744760636bd8948e65b8a59dbb24754e52e2dc36f82bc3f16e3dd8c96cd122f0de7d1f4f95f03472e094aa5fe82f821aec745edb7c33de31706232f24b15c12941e744f8975d2ba21be331045949b3e71c2f05317a0c23fc28406a65146e59ab7c100bccc0c7cad58f33afed58e2d594aa8911a053db8e6d425848550fa5f2f654575be0909711c487b75b57ef6ac89b7f35914d5d8f917c11161149a88d368c4c812168f741930e888207113be0316a4b965c3c13389 0x14e407178f4df17d0094c88158fbe63507be2dc1f94ea46780e1bce20bb4379cae648907db3d09cfa6a372a2e13896d6c2676bdc1fa8acad1d7753ce50d169bf901bc2485779ee059dfe2690f59008991276b2019b24478de565c49abf9d5c5880b8fbf9af309a7523b35de1d529bdae304c97a913b85bdf75c5a5b23f018acdea893528a99dbad88c554e5c06a609337daa7e289648e6248621ded5076351f5ee83bd4e7ecea63b84dc776ebd90cded5519426e9936a04b79ab13691b7517585abc19f0c796fce4a87e71918ca30524bffea1a5553f37ac05fef723c1d62553b4ce93a9b8bb095b3da3cd720351f45ccfce53936fabcd5bb3ef4517bf333aaf8672052cfeab421ba994dc1598a1ce15d19db4294e02229a9eafe0bd2de5e2989e42d41fcd99526a01c1bb9439e3c85b9ddec0f7ee4ed238f1dc82d8ff88 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_26 : PLift (MO239499.linkOKN p990_26 p990_27 0x486d7e656e3048f34bcd09430e5293b062045146b9ad00734bd4db3a955232d7a63dae6e0ffaf5d33313c3960241f8ff12d249c2f403bf0df77f6554629111e7b9cb61958d1aa1b724648fcfb327010ee74ca68a7ded770e871bb670d66535508e6ee8adb12b6c4783750342f5b5dbc86e2d5f889508c9acae731c0b4c3ed6473948893ab82442180f044b082cf8550ccb0a1afcf70f560f69f2c45bc715abc99b8ab6eedc4c56f72a468fc6e69c0cca66c07dd7e22728f5ab77d3cfdf4ddf0b9485fa01ba063b536ea61d44124a1853072cea64596f3a72718da636953589315914752f049cd77edc26cd96d27eb00ee31143d29a4e9c6464aeb139af17c99cfbfaf5ce34f56c286eceea6f878b5d875ee03d78759318d702f494752170eb8e17338b5e81f57194d9870a107f36ec6820109696c029126fd6f05989 0x5766b3a2ab797449144dec56f82e9622a3ffabd7cfd1dd1f0273fc8e55d0fc84fb3b8590509266fd37436e5329b7e27cf810adf0c17e6215522b14401d25d28261bfe2fe4cd676011d5c401ef0da2b109ca3604b93a47f29660ad8c35b0b43c225a9c1262b4b92a80f88af84bcb16c0bcadc17d6a088a4c0c686a53a3f6a5117e2f463a0fb81695e8c60f05868ee7f5ec931779795e4ff53bd043e1ff8721b4b80e2ed038f6731e152a28e634e5a52a8375e22833e5974e71c58ca8f99b5c40605889155309e6947dc8c2d58b6fc8ea561269d4af8c7f799bd530ba6d52ed587435a8b5f9acf19c8b7da44731723c34d8aa248b2386130b88525ff2f5813ee1efa2a0bc1eaa9cf96193b8635f2818648e33fef8d31c4ff676b4f56f6be20881e3217706facbb31a0dd61e100522b7b89e9de2b954641843518f9dba9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_27 : PLift (MO239499.linkOKN p990_27 p990_28 0x373593eb74f5d4ea9ebdc75b1b227dde306a5865ff8234c2e7229d07fda74da81f21fec6508ebf7b0631adcaae4208a43a119a641cda57e286c380e6bf2fec3ad927d15b2a388509f8ba4208fc7cafbc4b2375b8aee1df3bbf5b265d2ed747d3a56b2e45fd7d8ad71bc6cd7f12bf18d82c6a586cacd276c0b9eac66404e7c4c94112bc289042f9d9af0cd97b3062129e38abf84d39291836667ca0a8a92b459d3ec23da75bcbe8227783d227238b0493c4232e5b5a552973ba0ae789a012fa48a763038338a6f0578414bcb8320df20ee5f0a8e3065b55c6b740accd02f52be9e57052d792a0b7def207ef57704147994348190988c647bb113c22abb4cfa848a04d8fe248d719803f1a5bd3233ba0ee7029960e7cca48f67a5f02135ce4e63e04e63d33f5786e4f52aa1889929f131f49ce5f6de657e 0x58f9ec21c91b4825b49d0becfca67b93666a18733bf282be3d3927f4c5b160c35ad387e0c626c9c68f2890fdbb19731fa1dea97d7e351cde47e678806869b17471acd0bbe7253c577bfa9767a417ed4154f8221de3bd255fe6d285266858ba06d5281fc477ff8857f3c6e91e4e3de33061d25a67fafc4724e93d039ebf479485f193f0ddd43978769ac9178910d6aad3502568e81c2b74ad1ee81b14f62ff1b464e9643ccabf720e77fe87a94aab2cd6962aebbb2511a0a8e60f6771023e95553144304c65c031b77db0e6a01c86ebf0ff9a484eb8177c1f62b6d382d2070e86171210445857c895459754fd25057e73842d1ac0feab0f99ed1f5b76f0ab8c05594f56c5fffe7a1cba5229abd7151adc11a0dc0e1dcfc629b3ec71c8b6fdde6d928dd4d0a7a5b06b3a9fcc28e5fc2d6f698e979ccb418 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_28 : PLift (MO239499.linkOKN p990_28 p990_29 0 0x19280421788d72b6d68798d755f5581f4a2730f5fb5d55469f90ff730817c5f9be19de98cc13110fdfa26b4e82949facd94d01e39698ee8bc29d2fd52cad5a926158c96e012bd9b0bb0edbe1e8b3efc8f20991de4fa235328358a13d292e44b5c1a63c029f9443bbef23122de179c148b0369e1adc1155e5a2e82b5c5b39652f0d23d818f6474ecc1edb249f648294d78089e814dbd38047a1f5841a92d77bea509296a24f3eccb166d1c5e9bcf3408245fa13e052ae752356e7b552dbe58cd8c8444fe42917782153380deb674d9454d15aa4f92b9c28017cd4414234fba786bfd384889f7d0f4182a7fe3cd6b5d92433fe1bb6c6e9535239f5e1ede52f971f99f8ddc96c6235c2c464a5c03b66ebbe805bf81235b87eb1845a50daa0d84dd3045d7690176fcabcc0f60c0b9f642397b4a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_29 : PLift (MO239499.linkOKN p990_29 p990_30 0xd5fb786cdcb65d55c933b3f9f68d6d2d8ce4c8cf669477bda74c52ff36577e4156ecf58c54e0592935d253efa78a7958620cc8390a43356cce100342f7c5bdaf46ff0aa1b1ea0dd73a7a0a8137caab2d2f1dca9375a3704b2264708fb19ef98275076a357cffcdee7c7d5785a40e19efe32c19e6202fbb4f12aa3feaf8dbd72186e4b08a4f654de18e9b884af30d50e13349c3d488c1c84976cf69d1d429fefa5b454633e5d7481d2f041ce9bad927004e0af84b59e261d69c1fbf9c0bb2e8957e067f27e70aaba6ddb4877de8dc5ede82177c93b73f7190ee498b261620071a61a357c947a0580f520b3843d455cfb757739bc20d269c14a2fa6b9ced8d0e2f00dfcfe1f153ee58e103b91507b1248c24e60ff3e56976c6690ffe93170f606b965a717f4c0a7798f8a2e78d68e7 0xa17d017deb58d170a0abab5e3ec6bbce84a42102640fdbbaf6a4169b16efb6a57c874ff832fc3b24993e051a4ba42b77de038a059cdd1389278ef94b318eea5ce68f23aec71dce32beb716b7f54ac60a17d4e6956539402d7d473f1bdde344a215b5a206bfcace0248846e7440315516e873ae42c8291e03c638d79bc52c4a37714e3e1cf6f7e5cf887d7367dd054a8a7300e85360c6d47cc8a89dd19afe58c08e83307c5550554c45c1026dbbd18326d6260c221a655322cc77d6d959739dd8586556bcddf987212fc9c6c6f0da4eb2c688e7ae5796ac338031fc5a5cedaa48ee59d084c5eab2b416b37f9def6339a121646db625eda036aff2d07a833eccc88cd33995dfd31fd327aa89f14877bec651831365aef8876c83cf378fb03d4cfde9a8d591dff0d4f32401229d8984 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_30 : PLift (MO239499.linkOKN p990_30 p990_31 0x661a8aa83e1ba1f0fa373295fabf63901e090ca9c831d8ac10fa905d0749ece3bd611ed120c00642b0ee225f30f4e1b5703eefa7bccd22cb8f420506a53269772335b3c0fd740f817a4144fc441068b3738fcaa564ecbe01c733fc3a8549314c742c9e2102dc711e360dfbee518609d7c86055477eab8192a68abea5c5c253f441ba8e3e0db479e58854a710841cce686ca03d8c850bd1ded5ae6abd831bb278247add2b79cd59e35241f5db2f24a436f8309fda598b1156f0d4fe6cbadb49e42f0be9197b43317692b8c935d3a766fc8472c1f239f04426717d208a575ebab31323364ba126e2bd8cf68bdaf20f3c7b918b55f9a76fe491def2a8091038c443b4ff7e10c604882e968f2313f496e99ed5123a64db6be96eefb2d2d301119b1814cbdc33ef0a55888e1885a7 0x2c99644871de760080e692dfef58a3a73b18c7671efa04c71fd13e49ecd97c6580cb28c82b9cccdd5831ba41429cd174117c7ee69698c3fb775b888687e9b54f028b0d50cd2510eade46c96ac911593992d66757ddd7fbbb0f131376026c47c28b0ff34ac7290e5dfa9b6bc4a790fcf8c73c800fac7c6b30861a2aba0f8d1f4aeaef43632384b90b0fadcf4e77540a361e1af3a846b620f1a76c0105ea637199ebf9a64735a35b93c2e3a24e18c143dee6708e2d0a19463e2f79133d392f4bd4da3661ef685fe447671c5117d28d54b795b4802d4eb5394b9422c205d452e00df3f8b874513e77cfd4111ce98151adb10c714d36b684b01cc18d3d2286588255face12d2dac02358abb4d4bda884f2c0d4a57aaba93af58fbac2a0aa35e64d0f8b27c0f0ad299e86686a1beb4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_31 : PLift (MO239499.linkOKN p990_31 p990_32 0x1c3f024d9fcfd478cf25de000b56bfc9e8591426f9029c5486fc6a9036d00299a136fa6c1f5b091d24478b717e711cbab968ebef1459604c713e4491ea9cc557f62393a4322318854626aa9778cdff10eede442bca573491cb6c126334d6c5ce7cf9d43e6cb07972fc85e961dc42bb066a9caf80706b295795bde8d43549f0843b93d181823ccfed0a2e398b36a1fcef11c02d539a7953b30a467bc1464f905cab763789e7f14ef465de8c6f671a70d70c1e3a517f35019c23b039ff129a9a6ae5b0a020c8f2129fde9fd176eb686aaf2d67bec0dba07dc592b72b7923c18e7a20e458831aea6d668aff6b8c25d8b6ea7d5e536f1450c577b0133350498fc4035bd523a70ebc53ce192f3f9caceb5cfdc158df8aae677ae9d718034dfa9565ad96240a91a6a249320d76 0x15be594c7547ae71c7da6128b4ec4c6066dfdb65e3f2ef45031de87076c338efab1362145c27eeea447340f0f4aeac9ad4b3dc174403c3da0a53bfccf528acad3683a7592b7fe968cc1ac755de80b17cffe280eb0cb3c6f97a7b038f44808793a3fbe8e2d5579001a8dd1f3ec85ce570195b8111a5b0baeb83feaedf72bbc1834c25a1bf2162dbaebe7a784aaac5e04b05d3bcf1b4f5fdd86f9f24bd81aa492aebe14831913e5ae8c32f702204758203a12cad39035045c2491f0e15e6649633e9a64b38d2d412a6652f759c3a0ea8346de23f0016263e54a632d1c93dc6c5a58606ebf36f11a044462831662d2175aa825e6bc31fde88df22d4427206453304c03694e50fe227d6411fe1d6096b98454443806b38423fbf79e849320646c97f4987ab2bf5ae1f5617db = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_32 : PLift (MO239499.linkOKN p990_32 p990_33 0xdd2d3c27bad6c075afa685f5ad15322bae1808db5c4619f7c83dcd915a5f2544ad1885e18d1ba332580c3335998467fd392687b3f3be7f07fff77f98fe02c03c3a1200d11d4594749cd5ff41ed78991afb30b8fbdc4ea3df09c8bbda4bbf9853e07e873bc9e1804a63aa9afc068803e8e053630e2f1fafd2bbe98c437c753b47c29f3369bb5b35323bdbeeafad81a82bc475d48e1606b7c117e9e863ae3c4c5562f8bf2da7a9dd0314d54656f871983518d5f52d25d05e9d9bffe73602b269cb279ca748878ec38de5bc1bfd6a0fbc4f987b6114cd9a92f33b2a4009fbd80932af78b19d2895052293fe98cf72e77172e5bb9f941766c0d17db0efb86830db49c74d0204775722d142d1eeb4abbecfc28f99158ce19da148a50f3ccc8cc7a5e90e17bde3 0xeda5c1c891c8622c836bcb4a07743cb5ae7c93100bcb01a4688e9d91931e08c83c9441cbba553a4441a942fcb572c723b08689b74ec7a997287f071d59eeca95c4cd1ceb97dab4a7161b84b26f6ab5f533498a6add0c3e3cd85081f2565955c7c5b6ec211692cd5a714cca96f7127b1196b7021680a8186310a0fc8f2236d46f8b985530fc0414b9b45c830e1fad01871c9cd1af26015a1328a1b4c59c2d0826ab9502e368fee8a4d99783e4055cbf7cf10253e44d6d2d6b7793662207e170751d23e42f2c732ead389a91b0ccab1416fd4055276d0ada0d8bec0bcecbbef9bd2f4c4dc0105a3cf3d6157329ab281624a14755de2d6fde3b9923344e0142e80f76434a18736ee5bd29dac5e2f8b1959b61ef9d4d7eb50372c6b8add4753051ef5c9a98ee = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_33 : PLift (MO239499.linkOKN p990_33 p990_34 0x57e5c798396ff001b6c1fde8eec9078650724fb3ce9c43f6dd8a6061a840251b4a330df0edb8fb06b66f567b60a8e413809bd0679fa5baff1d603869aafacb7a15d8323056a7d64e8d2b601bd102f6701e6888566ee8e1f09d90d9736e3fa03d7c8485a26a388526795e8c15c421a2c0401446d243307599d9ba145061ae003d2abbd591b231c0c6e084a329264dc1c086cfc6081d5e958be82b0ca0b041c578ddf0d8975b346bfb144133915911f67ab5706b4b83df4f095cc1541435ae64824a9f6aca776b6216d59ba1cfbde9f1214bb94d9553c22fbbbaf53cbdbc91387cea0acfad1832efc30c67917958a281dc2354d043407cd28a01dab86b1e6d6be489351e36d9fc9c8f79c5902847f635b46c13feec550fc66c8785dc2363b6e0c876 0x6d1f60aa32524edcf1be222001fda0696ddce3cdca01f4be8d31276059ac1b77a22f095943e6ccf640d41b2082077d06ba3b61917cdfcd27078a3a7588b7c1ece2db6372ce27bb8f9ae4cd3513a1ef1ce4b226e19f21d0dbdb48381e2343e4439265c19d3ecf07008a789166b9727bdeca1dc58e52d07b152c9d0fb91b26cd4c7b6e461a37947889d5f62fa00098d85ed3cd4f110baa5df1f34c25b70784c75e0cba32399a75da99f7edb179080f1c0f2d71f9b76d4506b8e54c9f89a600a5ec259051ff957cc98a8c90888a41610b053763d8d76600caab21d52cbf60d068277ba584419d272da485a3a512c7b3bde9bb7563ba16eac8fc54f8bab8d47ab058b2b772e58fff96781fa8d136a17c7ff72613c2062d69af4ac6ccc9e0793045e0b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_34 : PLift (MO239499.linkOKN p990_34 p990_35 0x180ef5c20c3da15af2ef413cdbc3f58c2b1378aff22210ce4788f69164b4b45b5f749cc8b8c74889b8c5231479c3024d2745f690ed75028f2dd1b3c1632a304d6b64c6ed5ba10421864e966074ad1a82c080664a0c46ed5871956836b103e2fb980cca3f7ec35e5c749ea39072843b331a2d3b2b5f61d18f881166923a6c8c7c333ffa2d2b70eb910d5b3905768734e9f42d4d70b7cec04d92cf8a91e489974f6259d9430ee59ae8d095aa8ae3e0b60b7a2e5e0885b9f24ce88c03a2eb17eaefd60e8b746e0a74a274cef164f7673fcbf984265589818cbf6439b954a4d55e2de2620cbfbd7fb4c773a1ff1684aca543b29a882fda66f1e9039b1d82a53ba8a5395649bbd01b7955a222d7808365353a8c88083f778e6635bb769cee897 0x45fc09b4cdeb91d3b99eb1f573f40f3328bcba851d5542aa724a58097102498e3cd547e769b029329713c57fab802562c212c495ab41e6a2b801ed9cf969e7597ae8b6ada60f4e0174954a294b1efbd467661e834870021a4788536d6367bfa738ef810b04e4c6faa2d331f8529f10a151b262fbba4e1869a46051d867956d42205321e3ea60afe5925216076b979b36b862ed39f80d2ff79f4b511e81a25faa0ff4d0549f5ee0a5e2335b8a98d2a6de4cc1c4a7365492db1f237f60f451d203583fb607c2170803626325769a918141718d2e95e0ea9c902e34c61dd8d1351c4560424fc48f16f6be5d4731668858cd89b02cf045f5ee8e0f5c024cd9f44c455fd11d2bed1a8274811d92d0f0833487025cf8026dc94c0ec1f6b758c76 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_35 : PLift (MO239499.linkOKN p990_35 p990_36 0x116d4661eca253600297b397b8f78b6d19346938db11801ef73585ee500f64098a3cbf637864b724700777b77a502e47f43ada7c2cbd5bb5e5aca36b918d81d72e03059e155771538fdf112a111f503d27e7f352d5c934a54b6d9befc4e4e1a0a6e980300d7baaa6637df0dbc3b0e0dbdb37bc97256e071bd5dbd952361695c1795da126e52370de3992f9a9f456366f4e7b74bf938ce1fec05ab22ae057ebbe9c3c30c908a6027edcaafa0a3f873e85d376fa8d872ab3911dcf1136248019525dacff1bb30b553882c95f7c762cb80f70e2f5713d3ad579b37d0eee565ce90db235e8398bb91e36d00a33ed04d4d7fd45cf7c854c2fa0d9ec344b381f66652869dd49931d6a3affab70827b51ebed6a1ff985d3f32ceaee05426ea9501 0x683de1d74c8d7b91e7ffbb3f21bf3a882e72c0e4180cc4d2bfd9acc1df8d10ccc63a8bd94a7c4955236884bb7445a48711c01748a9a90ca21f5cbc40e5c3aaa190769e1c97e0a48ce491569a34002d09b849b4bf0fe0148ed78d37473241ca1a76ff1fe804268ad8ddaddcfb708684da669b8fd949c38c686190421b38d63ffc1b0c73728784ef1edc424215e34d7bf604c0a43d7fa03890de6ba174d17d19589a51feddb2acc17da3ce1ecaa9594c87ce46c26235949e0b759b75fc7be7d392fcce8b795e6160f7ba6c046098bde1b5c697eefe31082471789439579ac40b2179e59f38a33c192e72da81a8ad3e8f79acddb95e2935e8997982b7727b314b6e82b4c6286fd1c10146b2a5cb6d0a5c813b0aee724cf78ba5b872684cf9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_36 : PLift (MO239499.linkOKN p990_36 p990_37 0xb66342b59235b53e6b340c51282464fdcb88e07120000362eacec1ed9219b545bd6d2638cc83405e13d662c2314bf50486669a8b93594f6416f89766e08c169c41ea01934a8ebc27bc6b2b2f81fd65cdbb0cfd4e7ad327959d57afd73523a89fe421dc71f09689a99b5aa0d21349ca6f1a61d00f12449d11e45d01fcbc641556d1399358735c25fa7c3d2cc9e443c13a11846203bea23e3e6a1a57e2b94e08d818d772e63e3c4952ef4c975ed758bcc93da71d57d932782bd400f1ec155590e7a0aa12e46e6603465251b7598946f65c0ec848b39f05159e401bd752bddeffe8fee5b7612e7fc0fa07374b8494f446852e685915f12626e96b164f43147c329d193291162bcc8b6f3bbe6c3b1cee0bc40b378f78cb0c0625474b42fc 0x3f79c27a7a5823022d70ccd79c2975754cdf72c2b459e5845678352de3dd7641bba1186b89640119ad9f7516e00fcabe71b5c08e16731e4e7ac130a25abca8342993f3b479361b6e1411e860c055993f2be54a6338b3bce7b1525550b497189454238468e10267986804902ee0815ead05e6ca91da6e50efea0dfffff9c8e0cf82bcbd5ae82601886157ace9ac60a880e93f912c5f4c69bedd1afa7bf5076e995e160027910f5b42f3b5e9c891f7bac30f1944b45d51334ba8cbc067a4d1776feea184482685ff8857886caae7025d8a934c259ec8896f8ba16f9db829de944bf7c6da4c8094af57ff0cac1fa3aa61554956a2f9a55675bce784601190d88f7884adb89ce6a7a4321ff28474dcd2e90daf1c54952776b75df1ae72461 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_37 : PLift (MO239499.linkOKN p990_37 p990_38 0x76aba6cd95539db08edc67d65f36b03cc35ac89e18e37392d036743b49a15ddf338bd807b3eaf91581db1ec15c0b96f048e1be702599bf10d974c1a4a64e2f52d755b2ce62289a6503174ea7f200a4d7cfc72ac5d9da4475b3e6800516876a446106d6936226aeb7a5d7d1dfc70de066c98c3b7ec6a5e206aab182c284bb1a0478cd2b59381e0b7dcec0a0b8b363addf6dc9ce472cae348a5b153be599fcb648f63243bbbb2f1775b189b39834fd81cbad0994847ffb4b879d7b22c2286629dcd7809b402160036dee3492c99f875c4c2cf9ddc39cf9d943b6cd1525c15ee7d17cbd52cf8d8205efcc9f8fb17a87486a0695c094c31e5b3b87b5573823eed4ea476cb9a4c508d5b13b89016121de721640117c259eaac1d40860c06 0xc24aa51feea6c85de2c764a3700c6f96cc653ac5741de0ff9284a8e9fcba5b66f487a803f5d6878e4b4988dd05f1b1f06a7f2990042d70407d22ed4dc04dd0c080dac1ba199ced3fb65899271657af55bb8be08297abcf12a3d50f30ccfee4c36bff49ff3a8dc680b3e9e7dd416a6287a6bec300c40e0effd2f95c647bf402fa0b6a2991d291c00cb9c0cb79283cff4b8dcd3f2a2a7c3b990d3c258e46b0f74507cf0f818501591e05e343f9af2287c4302c58de66e2673bfda4f8da3a908305d9dd99b5f62b1bfd9ed5215bec6fa5f40055a45b325cf82a1538e0ef5aa3ad6dff332f8ecd7129f56d93494021aae5cebf370d75fba903fe4a229395c3c3b6e669b9325e9e4521c73c53e8a5df99062acd46922873c937566d6030 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_38 : PLift (MO239499.linkOKN p990_38 p990_39 0xd90168e4762f434aa0d008c3e21c38643d9fdf65854f92b2a3c60e84ecb23b92fe4ea1f629b0d207d5b965b76c67f99aa3203bb30d2b89e23d1106e723aca847e393519b6a98cadadeb386c37e1897871c90ca44e1c66f78966fbb85cc56f47c7035d14bc37be0eabd1b8925b0afd187f114aa6189582c3f8af88c442edb8bbee85e52205c40377ff127470eacd0c69f0ca02a3b61f58eee813a5ae313bb49ed3e82540797a0f125e4102f03a9b42b945358b04f5757c866d5bccf3b16974d2832783fc3452e35eeb402a26e0f942d90146a5e5d6448ba09f94c275a89ed9871d97635f24c7cbcd15ec6b6ebcd98d6dfcc0fed327e8f19d596944de7ae5fd476c5d99fdf27d1c40772049bca255bb7ce68da2371a85c938af 0x4c194dea3400382a3491f68514a18c77112c35b6cf3e8552ab9b001ce1ec6517c71be2797d46b2c1673a3d784dd885e50b9a413810360901ba605c71f8c1789e437a117d97a37687acbebd92a3da081a9603a33152e382ec2d8dd90aa976c6f187d7cda442785bb73f7a4c9bc9ab1553bbce839a4975661992af999788ca095bdea4099ed424e89ac59109b276d757a9c4b59251adb25c0574c62299d914453ac7f63cf2c377b4da33a9239e711301011bea01534a4baa403356f1b327e2f8d2b6fd0f2f30afc55de0307fbe43fd33ad5ee2afeb966a0803e1bcee36b0fecbd5b4f52fea215b5064eef513d1d98b2c65d2ce9205273793a922a465cde79a6d74fd4a59ff5e0f776c4e111e4b04837d831c3e091a6d5f46473 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_39 : PLift (MO239499.linkOKN p990_39 p990_40 0x86f5cfed9c6243ef281ee7972ded1e518c0bba5bdb4052b9e1ec015abb9da4c60db6a8e3f2e67c04e694bcf3ccd4309321c7b0007a1774e3de824ac6d90c678b886314598df553323c19035bf8a6607b89e0e70c43517449192ce8d67a0670eadd60c362539140b69d05c3391d385fb7b8091d9b94e7deb806cda866fddc3bdaac218bb7cd3bc9fc872c648db9d801916b5f552c280edbff8a020f959ef56cd8156e2d6d88f872db327b064cd7fa4c86279a207b088413db9d755526ff5b35aff192e256a2a7ba78853d5078d76aee0ed316c31c437271f49d6cebaec562d75513eaf8e4424cc7c5f5399586ba7c31cd573343978050206056cf02e101158ba937a7d59f9cdd4aa67438cd0a484a4d4000d86eedf8 0xaf56aaa15a55d9859273e7a51425aa176a2c96db3bde0a395873edb0b66e2e544fc0c10d53649295c991093c3de22d53e8900e741c24412ed0c4186515144b4786a79b2777ead3ae2431fceee5cf597f4edd11d4660e611c3d604a262ea9eb766c2df262b7a0c8e70df4ecf83575b20d9ce0849823d624a9833a818a51ea7f7fb49d54d72204996d31357f9554a08c6efb1b13a0e2d2fa200ea6ea3b7e03e0e007116e65fbdd894bbce71890341a85a0011958f2d6136156cbb7b47e344b5fc0ad3f6bd38adce2f6cf433f7f5c0222cdac4d1b93c1fe3b817a9d5d778241c007b42c602aabe7c3e02870ed7afb0b34457fd6003b4d4068ca019072f70ded87422fe03b7f36f4eda1a3c2a6cd6f6aa6b004e5a4ab8e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_40 : PLift (MO239499.linkOKN p990_40 p990_41 0x493e3d88a0c4d47b24426839724b484b5adfaffee447b154df6321140209378f6b68ad736418ab3963262eadde253d6c30292e2152792911c9e39bb78a0a9f1c60fb5f6810f553219829ead6cb5ea4d1fbba99ddaf3278291016668318b6fbdc72519b4db2da7963f2198deebfd9662b90902cde87dffca7aedf9108cb0897737892873146d8bdfa2540ff91512317a0246a6d2313408a1b4fc0e3f5a2ed90f65060c508353d153511ce067b6c2f3316f1c2a2174ef0f42cb722f393d3abd82aa20ab60f5ea2e47f86f85fdeb21521994469767486efca6c9d9afa6b3c23723a7c7e9def46ed2e15d9a67c583f338ae06c9526af83cb556ac6be67375b8c843c8fe8201888abeb3d08e3fea9561f32e035d53f1 0x8b404204677dec6eb2168bfc872109d7dd6053e8cb858e13d81769bfffe9c6b15eda4e66802a445d836513defd7e7e8af25af831d5aea8c5e7ea9d33d233edf137d3fb04efb9c2aca74d542b377838c9a76d92a4e547fdf2ef4ab6da4c7069bd34286ff320533b5f683b8aa1e517af53d28cc0f7ecf79ccefa1c24292781b9df116df8545bec01681ee4a887566f001bc8ff282c732a9a8d1f181e8b60b02763dbfdc8082a98c502ca24a0ef97e9abd5ad410f8211f4726cd235ec595adf9cf1f16f67c6da8893a4a7f8f484c95246d11134419076740659ed4cc34a95e6463b19b38dbbb75f883df71bc3636510bf4c0af161a9bd8ff75aabd0910ed531b0e177d7e0b1601e210dfc224d8079cdb7a53c6dc54 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_41 : PLift (MO239499.linkOKN p990_41 p990_42 0x21c7ee4f4a72ddb355bbfed450d340106115fb40dcb198891367e84a7aab082ecd31419230fd0858b566dd409faaa702a50673655a14baab66c03de051997b99c3dcf81830a3802b4af2cccb7f9f4680518db442f99db659de9e203b4886dc94f171ef6102182b80f255bd02c8d0fefc427f721c45eaf67e2a9bb05d641ddb0026820c47e91feb7d9c7b59bd2b15b15d234eac679e939e913c5b48042535ade0de318c0335c4928f09937e3cdd3daa74fff5728e56b4ace15ade909129e97bcf97382cc240cbe61579e6ef9a37d7135241199b7df58460337c1c9b6db067b4cf53f1fc785597839d4563e0a797c609956b84998a5308f833f175407755206d6cfbe70d71dbf11ea1e63e364a918c28 0x270527c11b810fdffb9002f33b4d121be84598ae8616e95291b326c7558ace82bc725fa84bde9f5ac519cfa51ec4836856a59ee24590074100a3ca8949c88b554e60518ba90e190a468d24f82ca086cad1d2b4e879454185cda944bef15357d0f9b7640cd6556f7015b4cb11e8373e75a1150120605897a0e7ff3f180bbe70db5fec29c5b12d36e2aef7b8fdce9081c8c02333017d7732c2366ee5c2f1e2e327e736b883937ff12665ff989a7bfbe20d366f2e0d0065ebeb6c32dc55cdda1abb04c2152f2e404d2c334531ffb63c059b3d7b25630b5fa611ab23a7e8893c1999b5e5642cf422a8af34fd047a7d18aeef62da14020934990fdc9b883c588ba2dfd2016a1aa5720d133201894eaea92a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_42 : PLift (MO239499.linkOKN p990_42 p990_43 0x5db683b6e61194616b3cf37161bb14f669a8a37a419ccec9b839889b4bf07a704b0448b150dba1f7493e7818852d46b8909f6231e91cbab112f896af64d832f58c29d0fbbd07ba6d4bad6b5b2149f6058eef4140958cdd304506864c701e383309aa89274dc6df68a0e7c8ba02579873d09a06762fd0002339dad11a0c6b86ba226446ded06b9d2ea4987b9c439c681946090b3c725641a1bc69f47137fba6331c41f9f86dccbe209748339598de0aaf736ef8fab90b081c32e7945b74667b6e4bb043dfc87e94ff56cc80e41dc40279538cd27850f96ec02b3392fbbe9902bee8c0404b4e6fe5bb098be184d6d1b6884c21db56d53ed8a183181857f15dc65c0fabe2f30e9f5e 0x1e2c5439855d98581b8d0603fb10aee622810814de94b18ff8aa25aa50925d577827dc8a5673bc6e981745f6b786272c87e8b17aa2314ecbb972a46f0b737d7aec3303277c6af436b3107562510991cc7d2cfcdae862a6b7ca85b670739ebdc2bd76d6f5769ba148c615cfd9c2597c3927461f1883c9ed52e8cdd94c9f778bf768059cb302a864ccd874f41441917d4e848861442dabf466410ab5e904a945b00971a0f8b732a4209713c198062d6fe0ffd4b8f8455cf921b06137ada3b9a4d956473a562d24e9a5fbf1668d66c86464cb530fedefad240de8e49d02cbfcfd8239606b69b3ebc54fafdfac8ebfe2c424d49d31e3a7a18e645b1937efd91e9cce9485221f1cd94f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_43 : PLift (MO239499.linkOKN p990_43 p990_44 0xd67caab50dd601e6d3e740044fd733a4cf496a8de569c2671658e418c7c9649a0bb86d0fe088e3af0197e9c0567c64922afadeca1330eb441715a0f658e131070ef174e91899a1010fa19dc119a3533000f047482f14a4f3f5041f1b68d408362ff620d55c8e9e27bd40c6c9ceb27a0e54887cf55c358a83c00454d5b1015111803c823aea9ee56ee394606b793dfa42b4d7b47d38448b687a7eb9b8b24463bf39a222dee5950f228a7ca0f64b3eacbdf37f923560aaa5d10da0d7decacb4d48cd1aa39b246afdf8a60d8535c87c5910b561f9c8cbc869991e5eeadf021943424891f27f3c8f6c709909b8e54a72ff0ef82b38c6d132d0928346bf83012a036f087b3343161f3 0x18d4655a9a111681f81eda1dd3d42a2af2b90b2109efc2e2ed2ca6f271bcb2bca29e033e428bd1f55e9fe4c308376da63925957945046d5093789f70b2cbb16ebd07308668cc221cd85e7395bb478ce0e77604cf0d7c475451a1244c927ecb7082801503712ab156a3c7e847d0b7be6ad9eb1f2f4226d4c9bf6532eb9150e94fd4402a41425e17298a86cd6943f0022b9893b2cf7da6519e0dbb4b884d2adb204996df82bec4e3710b5d352c369d871b7513f9a7a932e48167f8aacc939322b7b01cbb975da1d19de37417e5d682db7e325905fa92027b6580e8c058ac675b2391248a6397b2ac84ce990a07fcfd85b54ce18d16c37c2ec7ae9dde7f5767660b76c2c3f9348df5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_44 : PLift (MO239499.linkOKN p990_44 p990_45 0x805bced319ca36e1b166842ef68e48f4efe9a22a3ec4d60bd4ff65bcfbf548b9fb2d1062fa6da24c47f43c610a96e0c66cc9b0b580bd0bb2092aeac1dad62521e3fa44c81496b50d5905a7e0661a10a823ce678381949db166e8db314f54d10beb06b5a79399f162fada72fd13e90e58271965a2151cba6c2d2145a2652c9f14a990fc6ba636a657b2687fea16b326bc07f95cdf4a3a8bdc2dfe915ced04f220af359537ab946475b01c88a58a4de2e83d9c8d726ef39b8cc5d99405b442abc8f59259d781c9e318c58eef76389ca46a76be323cbcb7b875860c4f3460da1cee61f482e7d6054021634ce8c251771aaf54aad6d6e8b45ea430348c63e470d6a0ca4053 0x7a4ea6c888867da9f5a21e1df5aa80e9a955038d457602f6ba29550c77266be684af7384c6b198036b086dc160b2a289ecbd0f22d9125c6edb5fd3191f99a3dea51e68cfa48f5504d0bda5ece8220a926724f780a6a24538fa9c5404d282bddfc7c2d2c2c98e32709f75e504d19e7b9f81e59964a8f60dd20ef5b28b3f003f21f8bb6f107642facb7a5df05aa5518dbe591f75f992009a93a777bbe462327e60d6b464c8e52390e8487244cd819b319846c078a5811ca93ee93e5473aa39486a8479c8ba119e1f7df53ff48cb2e16828a1bd1e106cc6438999afa4bc19d7730d2c900dcc9c0e4516ade1ca743abd1da9b032851cce832a3a06063587fbafce84e3f26b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_45 : PLift (MO239499.linkOKN p990_45 p990_46 0x31d880416a7c85d41b26476be3795e57d06750f81ace01aa3ab4f17611515af6569dc35e7a151ceb3750e1e00fed71a2841382138ac54537142ad659240d9033c5b7b1ddfbb9e228761f5bccb38dbc9321bf2a6ab9174947fe1b04300efe8d7d9f375587f225536040629a5fb7fbf0c80994ccfef49b1efd6d24ddf22f5f7ef945f95438479ab2750381ba4164445d1b824247917287582ed71d28dc8e00b2b38a2168229c8534e675eef38f45c4a80935536e9f546e883240dd26966a05c79d5a0ee08809c8d996b18cab570bc260c80ad785de6f7a3c66a0cdb4965ab21a25bae58c889f04ec8934c57be42f127252d22c5f03d066fca35b017a68330fada 0x153a708092dc0e41a0c5722fc95e5fbc8b508213e251c8f33e2548b05159a541008e9f128c888e00ce7c3e98e50d98c43cf7933a79b8ea4f24f77717908a4b7b3a12f4c2e42b02f7e5022cbc01f2a32bddabf4559d564bbf66c397174c9912897ee5e24b1804d30234c30b4ea3a572eff83c86d1d267feea2dfb24cf3a42bd055596535db89ebd8ad830206a4e0c67934df34ec88a8a2c27c93d857b551c6d13b600afa3cc2abc664e74bef0157de3dc8319def758e8001adbeb3661ffed0f51bdbb28105e8592f08fa7fad58e5373b98ba497731a20153e5f852911b4fba79aebce1c90ac51965ffb02796c27a3ebf52fae9324122f3d1dee1b4be6fe81b1b1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_46 : PLift (MO239499.linkOKN p990_46 p990_47 0x308f7d6474f860facd088672c0b6903e4f3416b5cd904159f76c6d4164b1c90307ed85c7878c34bfceaf624104905812ad6c77c93e193da7d01c8534d9207719adf4bb43b088fff64b8464cef5d9cd7660ec56aafc7475c14560e7c9ae53823c7f79a620d23d059bfcb2179521259e514a616796ceab8abc261bc107bfdf6c6a7ced24a83a144aecc40553945aac137aed3ca0752d01f4b95006aa6b9382da79cc455c8d2f5d0f5f593e50e5e2bbbbae6374ab5c6a08b2edca83213dd8e2d2376405a0a655fd29accc778da80cc1671ff3162291bffc4bb170e350653b6545715856afc0f10b75bfc493e5b38930e0e2e97dcf72ad10673737262e 0x5c74a834b2d94d92c47dd2250dc8d04425f2bafad84571a529e6b97115cb5c2961e006f065bd949fd0f49c2dc8b210317d7a59f4d9710219711b059288ccc742f47cc9884197269a8cec646e249d28179bc31e2466b2fd43b251549d46a0cff45930b9f33949c98662210d4c9ba54c235e59c0bbe2543f5470158548047d9bbbb55748775174136db21810ff579c8faff74c8ddfd3bfa8d78b9dfc95f2c89377a2ee8b2a279f39fee4b1580010b006cb779e5494771add6f8ff1f62431cfc0242079ab101005baf6eb57c5e7c55f472b43c4c4cb7f11290664293c4c4a015417dc834d629a5e212c4558834d39658f4c2e1ed3420e8f445c40a405 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_47 : PLift (MO239499.linkOKN p990_47 p990_48 0x14ec72301b1689122013a0cb91fce89d48b0235e17732de4a516107fbcc47fbf6ec708e9837958bb718bb954bf3de9daca222bcaea106e4cf6951b66386acf8f8df9a660736808816057c1f51efe961c3a283b27cf48bb5cd3a66fcfc5f67e2f73796939eb6abf1d5f94f19b172a74f89fa2c2232b43868a94db6a8a74d79981f7f77cf520886b4458af5326a8f7257b30edb8fa508faad9ce9379a6e24c4309065cfa761387e15c13a9ec8b4f426c9d3508fd5d1df11f51d5ff30cf47e6d90e861296f8090c420e436bb07021ef2e8959e31db5c53ebb6b672d54b574a957bee4670d16d6beb9635e2d9b8856c19e024a3d3e278 0x1f15be13f3be8540c86b60ede50dff2a036d85bb8a569839861cace5c39e25096beed4f8a1539ea26ac834781fec781ff29d3ac8987768b481243d1456013a144301869de0e86671b15f03638fc7eba32a35ab762648c1309d8d171273e638bfbe885dc1b54da5eab7f741ced985302b4c412430d04702681701ed9fb26f2bc767cad8508681eb1a6b23fef647784bfb5912d55cd7aa60a5a5b0ed9d2197bdf8ec9d8bc41bed3c61961bd95f0dd3f08afd5fa473f7d35d6b4fa81632aa6620f4a1780c71a1595eaac3a5d064453ff0b8d2445564959fad0cc5e309beb7a2593984d51776d5505b7b6ee5414d053f998094659c369 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_48 : PLift (MO239499.linkOKN p990_48 p990_49 0x2e4c614c14f259423a2302b57f89e0648df15857a6fed48977b1597f2dc72d23dfd7d80452b16d626701cbc3b1cb650ecea0b0489340d6b61d0d44dbf1b91174f5d8a4d78e712b8ddc7d29f22a5ef4cbf960bd990da7bfa8c5ecc6785a629ecc20bc2c97636ea2950fcdd33ed6bf834de2d6fc3b589450d541b349df25950fcf2e90ce7b640d87478fd261dbac9b4245e77ea839f118e2c01470d2ee7c590a48cc67ff2cc17c1747c4ce6eb848e474eac17708fea6999ad13abc49bdc335ba9a1f3283f894747e129c708aa7265e514347a5b12274663e7fc977d0e293bba1447dc0884b896d81ac33fe174ee091 0x327a93f7ad74da1f6861f9f43ea24ef3224329bf690bf164d9bf0b01b8e31fb8dab7d1bebe6584cc3fe7283efea8c7a2a8df3a48194f41a53620ef034f9ec9daab8dae1fd6d50599868fc83102b131fb095136116a840775369bf4faba6616b3520420ce057b5deabf5ea2409913a4f28844f7e21782c1f2d019eb91fdae62dc283dd8ad1ee61787420fbefdc265105bd93286fc1c742a31b4c4a6ebd58d095e2faba7910a836aae104256ace1ab719660d91da068aa9be5c8c1d6b52529078604243aadd1d2d8d40203f23b895fc5325fb6d009fcb10af11261373d5fad322082a305daade9672d4bd641b6768e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_49 : PLift (MO239499.linkOKN p990_49 p990_50 0xc7f481033383655877d51caeee3c31460ff0f6ff6af73e3be4f8f1f6a4dcc5b9a58089ff70cf079f8b4c5a2004a510fde4dae1bae459338d7384e9f6d893fb72e7a7685234bdae4774046676efb6e3f57baf68b40275c1557812cb6f7c45b154fe156b75400a5a3cb76603f3f260de218bafdaad37d8938de953ddba376c512ec153b8db6c63c5d8699267fc2abdc6a54921c0d9135c89eb65e33c1e106f0d2379b922ec4147e4a5cfd34d513acf77fdc24a48723a4e2397a65d3eb5e10bc3ab3cc910c1f9eb8d4a24481ab4e21b3478e1cf14f307f5ab358af2f9144493679cc52bd6065d542984bb86cfeabc7 0x3d1149e98f481013139c8f242083a2e59917ba0df197bdfba78f4df030ff5ffa7eb464833762d4316a759cc9ac8d413b8b4d33640468da53bd41affb27c8510d8ac3bea98512d699368fa863caec8560bfe4d9ab5db4a975cfbc5f42c96bb1af452836faa80750e07d3058691f01270eccac1f99c7847bfdba5c014646af8af2007d7dd5ce5ad90792845439b4c1e86133d96140212b96e0dceb76bbe4c3da02e505c310d92d786a80b6af9275ac760bf28c46dbd38442eb8e24d0496e240a8adff8b404b09d88e242eb322e74b1700b79fda485d8cffe522d887bf1c9bf06028c3470e3f38383dd8f24f3a59ca = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_50 : PLift (MO239499.linkOKN p990_50 p990_51 0x3ee5ce582e3a0e8e5f5e0a3de7fdb64bc9ad742701d41a8d35e38327e5273d12324ef943c3ac46306bb613ea88045104deed42ae88fde2065c28b9e6c25eb932e965cb627b58320bafb2214912238ccad95b923c7734a0c1424766fa4c42e7de577bd3cb8317b9720647f261bb6e38ce347348092eb4cb9a0a6721b99f4d717dd7fe7c71b40e05000fc31e7ba0c8cba199435a643976f5e61b02329de6e5e6633f2f543c8cb9878fce95f38baceeccf36481bf29a6f6011fcdc7dc0ff42e667565aa1b506331d5476dead134f3e841a79aeaf9abff9abd9f32c496851496 0x2bb2ed586097cee87e92ef81b9874f0f7a6e0e0587c607afecc3ffa921f7bb1947ccb68a71751d07666b33317f27a9668e21e04f6035f3b6d6486b862c95b9a7c00e6292674b45e9f56e86f3877bc0395c833ad235934370e827a8d512b98ea90016c43360c00c1801e9221566533f83c5a844445fee23dc75de77349c1e7ba82cb7d3c6ffd537320f5a10203aa6225912b41e3534b7abf608669ee506f7dfb0d560fff7547d33560346c788a5b9d200244405406e7ee619e9ba047286893f1dd0a4032c9ac33f7b34f2f5b4fec15dbf4aefcb060a44d5de906477a46e28 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_51 : PLift (MO239499.linkOKN p990_51 p990_52 0x82e9570239a8d64f09bda259dacf32fa90b65e4029cf7fa8d21cba953695aac5b1d582d3ab6176cf04656efe4bd80367ce0240b554ac29d17f70b27d7bc65e52726c5485cbbaae50c80c8e7bcb61dbd062fd56c07184b3a1479e62f3d220d1c916f256faee83e91fe12f7d75205179407f77e559ba2d19289808609b37789dff4aa075b1e53a9c728cea2ac454e29cdc6c95a84dc7848c21a4b2c624ff467b4576f446f26aadbcd30b511315b3f6bc04f658317994f5c92c2fb679318f61f52a143bdc8ccc4d6e8a34d7c4bdea32c1f493ece75c7b1b8295031a 0x220e9cdd0654d56e211afe52364039b0bd65b4599bfb5940247c1dd43575787503fc737257697fcc8b3222aa69443d0470c4efd05ff0e247fcd09d0f495eded3d28a01ec8523b7a504a2154f6edffca5bf0064f0cdd06cd879ebe0a6496791ca00c627e07df2445dbd0851156bd45f16e3e8a74f6c364ff52ed6aee15361c150598bf685ce78e6ca27480f26314f8ac0f425fa252fc1b72cc8bea6ff132000361e33aac757a23bbb14256f7cfd991c15dbcf950da5ac91417d6838766847925d0cc63201ad3c0926e07f4d572b6ff451725848a20001f23e40428 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_52 : PLift (MO239499.linkOKN p990_52 p990_53 0x6c83bf3bb291883cbad6d891cb7e2f347f4368a32afce2cd771e0853bbf1a45ad2e98c946d394a0a07c9a5146e81149071a6862b4f8b0926750bd619e9ab0bf8a3d85a631cb03b703403bb501c918eae18af3c74102fd08851f5b1a059e2fd4c8c5b4ce46f9da1543b7b669dafda9e727935fc346d0653eb37ac2e1f3d7279c120989e0871d13202cd57d810d211c5bf2b4b434268ad555397ca84050cc25757af38b6ede770475b3e4a4cc68079315deecafda86f23a768ea9a31d845a2214f240cf0a9f4956e85217563d89b904f042af1d25eb4b3f01f72d0 0x27610177e015f8fc61942fda04453ed19d0e9569a6fde72b74b97d195ad50bce84ac71221abff7f8328afb4eba3a4956a88d2abdbf8ac184eb0933b6e90afc45db2ca4938fbd44637af3e61594c7b0237bf1654d54b62e2386a2d28878cee2df9b420193116fa9093951a4a3d1d0a71ec6de66b2dac56354187a69b148c495990175d3ea39b5ecce282cbf294312a0766cef1bdbdca82edaac7aa0f33f4d4920c4f1f81afc65f62bfb0f636e5b0c2210b7a0cf659ece21d404f2257d19d08f2d3153a19d5fd245b708478c6fbd635715adad1d82d4213bfbfef4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_53 : PLift (MO239499.linkOKN p990_53 p990_54 0x28d80926dac99d4a656e7cb3154db237a268f85725670652ee0fd869c4718ec6ec840d69a0b3c19553e8dc3f3691b6dcb5f6d56c14b3ac35a734207695a16155b10d30b3a9d4d51720b50d3ca25397c38d709c245b1bfacd1dcc9248da5f4007811ac139f516cb6c8e015c9e357088ce1ea5f11ce2a811926c1f63fe9f2fbde17078ce68ff74a2809a0cd818735251e3eb7af9db30d010c2291cecd0f17e5e0c0457569ca2416d5d13511a0f22789fe4e6c274b2aa23f823acec96b3769034500542e6fdb39aa7f8f76a94ab50df6ed3c5acf7f958e1839379 0x905b237db3caecdcdb3c708c6f8ec8094dd4b5f36125f3b0b0d6830e849bc5c51cd3c73f85afdae804925fddd8395c175e81de64b56d636dabd85b26724857a5aa2bdad12f76e06bc69299982f1bdee64da193411531681d03f78fd3b70e75c1333ddda847c4ecfda4f22651dd2b686c3f20617ab73b9aeeca4412b5ad0b7480c04594551590c0786a3aa14a9b72ca914740cf54dab821422bfb6a6ba2bcf69352cb018bfda7534ed97b0ad07893599bf8dc5fe558d7cc8da14c983f8210f203bf436bddc0e6d535b5336b953a86704fbc5352d83f3ef0306 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_54 : PLift (MO239499.linkOKN p990_54 p990_55 0x654f005fc50200c19070b7f82000cd9c777b21e0e393c8eeb4d21490cf569d1a5704d544729109399126b6a72cadd835fe697e1b99470a24b243b9df1fa18b99990fa0782a6e4b0be9a93caa49e22752ae8294b02cf37fa039745749a537073e2d3fa599f196888c4519950467a13dc22e8624a5ddaf7def0e17efd02cf271ccbd764694c3705f7c056504c733bea6ecb53ce77c888d734e7d89b74335771c5c4f027ee958137e578550e338362d3f0e166c6b4b440098ab6844605398bae3f754d1bd039473b619ea2dff9a7faf87f5722619942f70132 0x8804f29b64a975c6359aed7f00ff5dc932d1261b73d991844ec8277231e23cea5bcedf6832942fdd8038f5be67ee37e32ee0dcdd719114a9c617b2a68ff081df9adb5c76e39282aff5359fadfd292c509faceed028b576ae53b6589f6e17d660ee534ab7fb37a5ef8f98aee0f400cacd7de9dd643f1c18ad2ef08ca046e2adb732c77a92b1c50ab17f5bc7f8be6ccdc2ca9f214a01f1f7616019d1d19617b209796589220a16a378c658869e1f6ecfcc6857e99f4a5582b97d6c14ef858891b3afdafe9288bbacb5223f853e260936d7c2f8b1f7d43c4d6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_55 : PLift (MO239499.linkOKN p990_55 p990_56 0x100bbb0b819926993c39e6c1005840a9dc9fea68231daf06481adf84489de64f81b656e3fc9f18472f25a9acb70959fe97e6521862cbf763141cb10ce232c52592e02c4287807a19f9c841ec19b88b790c4c24c4756c33c1b010060879c3164dc3781a8895a3527412263748c95b73a9dfed59a2c383cd9051ea7b79641fd8ab287ee5b858ad67729295cd686b7462994794f53532d53d8c35ed8124c1c435a0aa838337a2db7ff9aeb297f4f4ae4075ed3e4c140cafa5a2dce5a47b40bfd3afee2204a14b6051f80edd3555a6d8a78a30ba3b52e 0x27565e937e65e35b32f3ad15a5b68065126a94824c872ff62b27cda61ab3f77bceddbdf0d907680e40ef697926b3d198c6ac8f175d7d36126be40010b6569ed57bbebccf6edef2e72885312eb6b486d1f08af03a480bf1c5459f216aac1b5e908c64fd800381ee1cd6754b231c7ff8c75b29df43eb2c02a175bab7e0ac7234a21b6b29b466803bfb7f8cc161db323b44ecbbce2604c3efdab04c8dfc0e731fe3da7a9d972ef4aaddc1403d3be9057e148389c59af74b8b13581aaa68213050b7b4cd58d96a3a90431cda7b989aacd4edbec30a70 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_56 : PLift (MO239499.linkOKN p990_56 p990_57 0xa3e1b820d520b34acd49a2a0713398382e9c18a5e4a234de8e25261fa11da99316b04032d867e6dfad04c91a756f184c838cae7a889b974b86e3e0a3c9fcd8bfb35fee5207ce99e212d354a1d4162174af18373f07a49902f89a55a2948550c96e6efc28f202e78c671c624dd254cfc235c4f42f860395b6c0030274cce604e5cded4b23b85ec655488a998ff44d4ae410217462f12628b2bd72ecd31ca06e251bad646975c717f2b23b440014680d21346a420b6d0d5bc2f7861bac0b8fa23957d39dcbf7f72dac8bac0e8f5876b6a10ceb39 0x8de87bf94e5e1f1fae222acbd73c08c2019c94c271a7dbee4c196984fe5fd448a5041ee855094f1ab2f07cc405df11bf0696c6a350b2ccec218f587b711c22f981d135008af5792d98f99dc48ab87eb5a48c82706f2cb770a27e0eff3e8384f3f52ef4b63c5bc497468556a408a24f8af5bb50a386694c4d9e507ebaea9e71b3e206910b9833ec97aee21c500397f37f0595b44c9487178b987aed23a0da381b5d888f1746a9aa867c90d38cbb29926d9fac223b0ba4b40e96726e0b251407aabbb46a0073b410ea3688580d4232ad7bf12387 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_57 : PLift (MO239499.linkOKN p990_57 p990_58 0x1812a3e6262a8f02144ab8e5fec5adf31b937f4bf7840a6c8c5dee34af2537a2afbdf129a21f7a30661bc5e28037e6b48d2c2244c8a12cdf7fd94bc536acb5ce9d92cd5fce94be26fb8d3b6ab132584c75db7559bcedb2245c6d1dc933fa54fb07e3a2897aa6c9a1517f96b4669703b8b2e4fe6bf0f8b62465323bde0a10248e53a0876bde910b87d62160ce1b698b8934b979c5703482aa2646557c01b5b8676c958111f17801dd34a0b00e90524a8fa257f94abb1ead4b92da7444bbd171b3d12333a615899fc6b674cfa48e73d13a 0xaf07c8e3d25cf122540798671ae837831f1c3c6827b1e2e68d8a5a64261a0596c233c0618e1673962dfca225bda3423358cafbb1246f3f209d9ad4646d5d4d5c61eec3e40b87440eda106ac54e6f44081fddfda15c1e740199ba2ef27c94cf647033555f04edb8ff0ee9605a4d73c92988b4f10569c3071ebb13211f0aee791e6b1544892328755831a80e3c3b2e730003a65d75fad5fd96d315a617aa65ae926321f10352ece13d7505f63f3bf8ec22f481fb838147850b2c461a78772ae6e78aafbdacf556152cce377ff85732c8f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_58 : PLift (MO239499.linkOKN p990_58 p990_59 0x2589750dc2b16cd5d9414db3d8dc1ccfb0ccee4050ab8e9132b9b615bf7f2eafaf0b60161d63882d2eb4be80feba180536723faaa7c78f17e5ee55723822a76c536268709ddb0e2c0c7afab52e97f9c7df0ffc4b9f30da1d6c47424e71263ca6b829b852bb267b63d0267e6db27978a41bd7e4626f528e088f60785ad197d8b9d8c19616cc8921a6af71465238b2cb3f24c82345f9cd8d7f8d373a1d73da239b9f6e65c0ef39e66d0aa5ae4efb00bb1db7313cbfa649803ae67540a97321e179768096a215191deda77471d22d9 0x390c59c3ea049808c2f53748cea69f9b2830b33fa8061bbadebf4b829fa4be54a7eaacf63f74a0a12bf3c263211f168c24219f57805aebff65315b805c90a3098f163782a2b72babfafb2fcf2f317be79366f1114c20007f340d0e67e354fb3b05f14c922c487bfa90c37eadd0e9d9b02c2cb0b1664a1ce68fb6014ca49ade1b36ede63093b56fe1d02953734116e6ee0d1964c6779106f43ef0888e9af612f119b918692ef28b5cfd5a12968cbb65e09e20325cef9dba3ebf1b126aab523d97ede46ca56b47e28dd7a7ba4ef5f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_59 : PLift (MO239499.linkOKN p990_59 p990_60 0x130bddd61f34c8b5dc93a22a5c98c2e280d3865a556ccf05aa133ed720bb0493196cbdf620cae18e691246efe702e354bf4a1ef3179992962e3e36b0e1ebcd642bfe45e0a70c71f849b6af100e15ffd32b790e7e2cf054d1fd1882f16c8d47196e88ee3be89fcca974a60d464216f67463c7c19e889afa61571286055c832eaa0fc9de3fdab552c79c9f62e1c7d260c75d6f9af3dd65fcf4e029287150bf5d442cc1f4162be1652b267b3fab63468873c81f2395ce576eb8e98e0cb04e3e43e46c6648ebc957128e9ff24 0x120cc8bc05aadcbce5736cf1e5bd060680803f8867b898555d0f5692d30849c1a4fa5d5664b861c10f36eb051048f42e9ab02221fe0ee4d12b9badee9ba3209a48dd05e2f65a0e0f141131217c2ba82de99bca4124d103b745d3b8f62e9eb45701b48a37f5624c73deb377b91f8a9d70d879265e8d69450e70975af8c61d2b8bbcba32d0813868d1afe7abd0a29cff4378165861ade0fa50548b3ecb86bb9a0ffd6b50b430ecbd0aee7c9888d6460593b4a863179f886cdd2279916ef9e843aacddf32238c00b8bfd4fbe = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_60 : PLift (MO239499.linkOKN p990_60 p990_61 0x13158564eb86a8b2b1b757ae63b1a8ed54c97f07f4ebb2b3aafe73eda2ddd0d4bb89e82cd1405d65b39e0e65dd6deea1a899efab168cc9f1c6660caa8e82360c7142965ed312e1669d6b44541587957a95d66d85ccc0dc56dec6902609dc2d6c517435678b1adb5fbff82a3ef2b0dedbf150d1f580dbf40331108b346e556155b847927ec762c5b8e55d19bf144b846845ad8a2cc11af99081becce33c1136207e4f91ae1f45986d0435e2e2d761d182bd2e8b3925c07b1dc7a79f0c488a7c0613291ed2e44f 0xc6cf062396d93b5b0c569d1a404c5e0ca136a9d7970cd8ba152a499bb0b30dc1c8650318e92d5bf387aec09772f18732da46bdb90471a55af841a0a53c1f7836a21a12b5d3d4b298258ecd45437eba615d2be174b96933da0536b4970b24ac83f69af4f42c1fdac9b5fc38ab7d72adaad2b564d41338b81bec995c019c496f760e786e1bcc37e7039f971f7f81e399774901dc53f7ca6134f9894b460f390a5c66052743075ab1ade2f4863aec8eeae32018eb17af98120b158b60293be2576c535b2d479a7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_61 : PLift (MO239499.linkOKN p990_61 p990_62 0x1c9f8020fa2cf84b71459670bbebc6dcbf505b0c943710a70c8c7a20c63cd0147a67b033fc0334e6ca8ede5fa8bf1fced3a3293cfafa5ce07bc2a56e69f15d37ad11c29d0373b6bfe006239be9f17f0dfe4f4cd973cf655e271f4ef4c8f97c4c26d8e23f48a648f06007b2d70e9a2421faffa2903139bb8662203d8a013670b65996d9be9681e955268dda238d6fc852a0c8e012a84934535383b496c71355eecc98be2972495730947e83f6b3fb9afc4b97f12344bbcf1d8dd08817694 0x38dc7267e0938c1694b4aa8df3b9c0869cd2fae21c2d99257dd9099ed3cf4f43f54810d97120847baa7bbdb616d7413897b69c8d0a1151cfcbfe42712c74e90df23ff657f17b50fcd31af76b5c0995208c82b3689e1fc4eb3b26853f99faa38be6b4466d92e9b2c22b392150930ad7b0a8593a54ae476c754e6a1eb1b2869fe68a99fd01c138c961630bd7867a7e11ae023e2541062948800201aee348ddb08615a3883d7d024bfa0591dfb0c01b84fa49c768b47535f8eede91200d5d4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_62 : PLift (MO239499.linkOKN p990_62 p990_63 0x9a49dc7bdc8e4e716180372a746993edad1bb78397baca21b0df273d5619f0204fc80e46e257b288ec8a091c7464fd66c3ad9975b295839bd3901549b6f78bd7059e37e40070527c9d37ab9ab0d349702aa23d1379dbd21ef019adfd49f540b9fe56eb66a985b916756156539834ef20fd3db7ff1226248b5f8c60af70bbc44e1a4a852e01077ef15fb5ef531bb8ddaa1503394d9558f52762a0b4572d8980cb5be67d92080be90d7777c10fa369c4d69631770d7d8d11a42620c3b2 0x4492bb8a6d819b6f2d9bc93a24f53c75fd7721c21632afc4c5615cb5256359f3c51bba141d908405455c27716e6a106fb8594e91045b497c401c731543fd7edd1eee967653296f93391afe37dd1a8f61ffc456dcd8e61ff40fa145064deee64c9eff92150f3a1b22d15f5c36ec236ae58291b255e22ec9506661f52e4aafdfcf581e310ec0e7f40fc99d0ced35eeed651c96373e9b43a3e91f090a183991211061f5fe1e415cada077390c1a7a511f24f2052177cebe21086f19d8bc1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_63 : PLift (MO239499.linkOKN p990_63 p990_64 0x2718cbdae4956ecca9864b1ca500148d59cb4d4538a64b64c162e2962166119c966fdfebc81d411e49af416d2131e0d8944b37fe2c65b5268b1a239ce44086a730d030544aab056ff63a8791e1ca108468b7cac90e136c93d7db78a4216fed5d6b39ea52307a6454405912549d97c8e6c44bb1b5b2d74815a86f44b0925b20f540d2be6b2132b7c94adbc3a4ff48b68e5c3795ebefe3cec417c096382e64dcd972c8e7f042cfc4a5da4cef196a68a86ac9a19a3bc08b78e35d 0x1107a35d61cd78821eaf7ada89c18e527f2db31aa54a9d45eb5e8a25b549a86324065eaec3589c1c4474f8df9ecdd1812cd764baa235f26f67e6ca924ac8d940969bd69a49e564d56a9912d3120e32342febf0fc1f4ce795a9d996ab4453525dcf55645b808af49de323fded1fc522acee988199b9661db3a8a2882df7334e871cc57dbdc907d24033136b206731c08430e38812a7586105132b221d4fb79b8e5def5ea65ec35a14a6b5942ab32d91e18b0ce183b1580598d86 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_64 : PLift (MO239499.linkOKN p990_64 p990_65 0x192717253415e445e7cd6599803b25d3a9787d95a9d89956d0e2bda301d9219d746268ad0cb60ad5401bb1798b38b4cedc2b63c2cf5161cfb4066f4fcf96242280ad506219ede862f410c3f99d0ae562bf0f2011edba79877dda54420b79a1c7e2dd1fef4b7fa88d4493523a6b33c13da54d71503c16e0d4290a1d7ff4beee88b1d96fe2e557f37a9f5ab8b7f798c7121ae7b1bb2180150f4af76a46066b50d442dd2e776a52bf096fd353e80b9598a4e3fc450d1a257 0x149375c54efc92e2dce06ccf25955b6a75869913216e8e6c1ae5ea4246ef738ddd8f7dc1fe04548771f6aa1fb91430a15028fe77653fbbf77b0acffae37ec5fda43711a5e88f398910924d487fb029671ab48be615cdc910277e11e2f85671d8801b5c5789becc3d0869dd23186e62204c6a68772e9f060c594f417f8c8d7f61cacd7fdacbe5aba4b8a96807b84f72d235e90a2468e165f57de2584a4e14fd84f4478cf4acadea7fc702b17f0ca66ed71371795974de0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_65 : PLift (MO239499.linkOKN p990_65 p990_66 0x93f23e4cc1d2f87d5180133ccf094bd0d9e2d072ec9d77af33f52b6d53eba65eef91b7ecedb95718ac4c8d1a0501928ca7393050f73ed4ca093a38a6534425ae87a46c97d8f57fd399c9c697b9bc699dbc26dff1c04464d9ef9f1234a5936588aba17bff3296104bf4baf171d46fcd38aefb3ec5d30122e7f960f1832ff1b2094fc1722a69add1d5a90a408585f72de862de58dfd21793056b09cf361cedae52a71c2a88cf3557589380cef806f58ef2fac4 0x2b4df1cf4f8b0fb3fc724d072ecc2398b66d6257a11551b9df9b725a027dc49b565ba8b3a12996a7ddafd6c6ec5fd461e852cd5002b8be834e1ed4cbc706b6da6878620278037310861d1808cdb5c5038cdff9b7eba8db1ac49f7654023c0cf5c163398d1a59ba70018adbd239fe58ea18b92b5c71c8b5257fec7f46d339ad4725b6cc85953120b7fc6e066ff27fa820a7b20edaf426bc57c520ab0859394b6423848ac7cb09d2fc9271977f6d6ab8d4a5356 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_66 : PLift (MO239499.linkOKN p990_66 p990_67 0x397bf35c32c5b853bec8fc17f015df34b32cacd574e2bdbefcbeb309121adbd5f01e1bcf81d8888034c0ae3f777807f6ac8a04dbdef258b4e9f011ce78a6143ad375e31853f1995ee8061ced1adc0886f49914fb8b7beafd2bf176b4fc3fc315c0ecca355ac5c73a7a58d1e856ab7179c1622fb2506e497e54f96bd0ad89625eca3a30ba965039d00fbc15efbfdf130f0256f7a8538f6791257d9286bf7ed59aa1452bf942c7ff1db03a223cf18d63448 0x1c3d1a01b043afa59add1d97d3831919f90866fca915e4e85b931ef763e16a3c546391521653fb2f777ee5ae1fe56553d50a902be8284d44d66a3a3bb667eeecf9ef6db1204e41eb9513eafbd5b03632c7f2326ef0661048bb13057c8f7c8c93a989b2bf7b1496cffd3a0b0b92a7f536b0a76d4ef3cb58a6bfa37c1c9292542a04a0726816a707155a0befc35c092e39034b71e8a48ab5d2e419b4384d791315a7be9b9a8fa7e896d29421548f270cb84 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_67 : PLift (MO239499.linkOKN p990_67 p990_68 0x1bd40788b81c4892551e536932044ae0cac3947305598ff28afecb50bd2755614c571e645c3ced9dd18c0e02239ffb2f55806295978b9e7151b97303b1a6c3e36c43a0909c472475fc43b3b6e74a710827ed796269f10acc383b4201ecaf3d96165f993f8e11cd8ba0ec53bacf77c6d418679308666192c41fb123d5d15fb4fd9e6c389296a1027f9b234e027a904ecadbcf5bed4c2414a357641e0b526d8132e427f94fedf9e5293378f4 0x5c943a687cd946acce3747f9ceb85efb3b30b00c1e09f57a7c178f971b8a6e51b03940a96538987f46e6ed706058cb25c7a585aa70fd711a014aedf84c3e55ca03633e2248df586e89fdf723005f8d602c8108aab1aff05d82a437344a62cc304133e01a5521d907634dff2eed28101512828939e1700c907a26776bfaf3dc6aa7d9faadb1c1cfc2d179e78bf756c4570937b74be0da87b7156a4522295b5d14afa666959d33776bcefee = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_68 : PLift (MO239499.linkOKN p990_68 p990_69 0x329b90e83ce0ae7f4e474688e798b48d176f98ce8530d127a49f66281bc24d7a889213fba986b9749f6ea1b2f6f997416d92a8a49b6f8661fea785c7fae0e069264ac011bd22ee6e63524e5343db2be6f22927d1134db7177f428517d1929994b4f2a5b2f16ed856e9b446f3c619ebe3d1ed5b48d6f8a70b16a0b2b3a61fbcc68f034480b509bfc3331b101df7055e78881014588209706d3b53e5135fcd20fe6c848a 0x624d49ec27c61b7b6ebb2a2f9719236c15247e20ca88767c5faf835f4daec3811c811c6dfad0d950dec281fd5e585cb20d51e5347d4942a5aa63833032f1b1796047195cbc66af1f37d7b19e342c6e3027b832befab15124a66ff268b50cc680585de172d9455495d3d9875c67eec1e702dce161f14d6b8370a32791aa4386bab6dcb0c9847f8018370d2fccaa30e89acbfabd295654e5bac860e99f473a796bd25370 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_69 : PLift (MO239499.linkOKN p990_69 p990_70 0x394536ead2edaf31a2405d9e77280ddc4af9ba2c1b1a2ea9b4c27b23dc47c13b261009f73b96551f71e369fb12a74ca0a333495feaf45071bdf4ea0dcab0e7f7b8c19ebe1184443243e0bdb4c324078455b48ea8108aaa4b9de0c68601970aa2a3ffbf8273639a6014445980f409d8757aa412cdc971e148cb799f98a91db08cf1853233e78d2e993c4e6a4f84380b38a47e6f08ca94e746c962b134b66783 0xa27006f854e37fd819c167ec7c6031217720f71d2194facaa6ba520a9eb1ba3cbe15386a54b6981947f70b71738c8f9d405a874822a447cd71f6a3ea412c0abe1527fb01aac5568ef66cad441ea9260828a9589ee838dac96c8406304c60cb50f21da8300a53b300b9469b49ff4538cb4c672f09d90011663b99963346ce8d1d1e3363429a4a56f6c8d49b5837e100c3c4a88408969cd57266d2ae087db03e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_70 : PLift (MO239499.linkOKN p990_70 p990_71 0x140947fc057d4961ab3dacaf3e988d989fcc2978866c98a10b17a67ec997607f785700d120c44f4277f56eed6034af2f08cf343da14f85ec021c89896885ae012a5e659aa44e7908feb61ea67055dfc6c75cd3ba99c92c1498612561eac517d78cc95a1eafb7eeced71d852b627ba2c69fcbddac2aacf82a3e781d1d2edc4ab31e6835c0f32f8a1810b616ba82157640e891c 0x152a3756bfb0cabe3fa30e10f0b081f982b8aea552e137dc648d88952903718f225286e9d87f707b8bb7e2ec902accd8ef5168cc8a5ff14128dfdc740c43277480ff3625bb63ddba93c9261695d1ea96145cf32967360114cc20681dd6bf30ceb00249bacb10d3b322b5b4ec679bf6c50ed0a6a39c89d58a6709f3e94cfe0f00678fc76dbf6f512f77f44e62702b44b9ab43c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_71 : PLift (MO239499.linkOKN p990_71 p990_72 0xb5f28628aa10081ef11c0c9d737cddffe1d7a7c7a18989322ac2e26bdfc89f2da1941724cb73c8fb78747f22ea31c8b85fedf5dc5897530e9a3410b33e34394b80176f062b1eddb03caad62a5cec745c0e7ea6ec976d10afad004cee11c04d9a3968f717c5f8099ae45dcb95c16d58f9f4ce32e50b3655f47fea0ebb9660e30b65eba5277b648bc5b 0x18bf7d7052a12952a3d9a4868bd7c38eb9d41699199b2c9d40d2bda9b12441b6e9f1a96a2c7724abad35a27c74883e3266a48aeea6fdddd10d3c4bfc0fd2c9d64f79044505a9bcae473d61432df66c2d416bd7823078d5b9a219decd7c7e9cd131b45b758e1538be9d0f6e6a57bbddbd0a83cad409bd517c0dc7714897908340cda4881e5b38348e4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_72 : PLift (MO239499.linkOKN p990_72 p990_73 0x1a78bf3f3ecad705fc288084a7e604dedb136be5863d22dbb469a9cacb8d3cec426533a34634d4b15f74644c4df7fb391c98ac8523403646c4ca3ebfb0b7a1c7d8ffe90b5465fefd66c93a2b62b0f87ce8cf94a0b0085902c9c54c0be4754859c175a43443034af157070b6672981fb1494d1e7f475b471976e7ed48d382525b69a560fc1ae8 0x21703f232ded617326a01c1c8fbf1ee2dd4cce7c141c26f47adb37a0b9c67bee601a37b2111428e8f57681c59bd2e177fbd5ecff7249d11dfff9dcf7b00de864f750ad4e87a61b0d685891103676498bd9fbd08c5662fea0c5910710573a27e2ff2bec72d9b0ac29f30e65c9295b276033503e609e3b200a7f300e87f563d468ee1b38b6d844 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_73 : PLift (MO239499.linkOKN p990_73 p990_74 0xe22d75299eb7b46f20540632cfb18130993b0ee5cec9065618c1329daa5eecbf37b3cee38d85cd23554b31f055b8bba060c4c68b9933ec56d79bc7e18b3b34495394c16d3e0d310fc66945b289eef0e8d70c59a0979c15bfab954daf52a9f461b5015c1db3c8873224f8e7630779216dbca7876a2438a192ec62cd04c3c216f3f 0x687b1de53d9e0f608d92408689fc4bfd38edd6845b0e18e816755ebe7d1eb7e57c13be8e3d1eea12c05d955d80b44148c421e8a3efe4b322281a69d5f672b1908bfb2ac6d9dce0847bb76634cbcaec3b5b1cda5b05e1a4fdf5cb4f1edada393b53f3059450e34fc097d263314da39b6d1a5631ef356c86366a769f0ca0484f1c0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_74 : PLift (MO239499.linkOKN p990_74 p990_75 0x19392b5e49ca96b4b31ea735162d4d51d1b5e7ad62d9017e05a4ff371a80f1edefb5c2cef57a5c3ee847187b6cc958b5f7d1ad04da4e7aa864a03a66bb8e1e388ba53a99c0a49bdb6809be6b37ef1c387d831d4541a7425889934a8e190c61dcfba224ed6edb97a1c8cf135ea30c7989a3c32b829bc220796c801731 0x4515af6877dff3911ffd87fc76907a0cca4bf283a798c89156f0171c12d3acce7eee5a4a3072e9bba21043fb8c607ae01148bd0f8977649dca8b5ee3ca515257136943037c4d5964bac807ffdfdf0759e01055160b2860c52e911fffde68bd30d192847fed3f96a2340e8276b37bb379573f4364f7e3db0ac5499b6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_75 : PLift (MO239499.linkOKN p990_75 p990_76 0x3e0467dacdb0d20a1b67ec52195aed1afae3a318a82c48fa55ff357b6760367965946669d95c1232ef85649d78d307877c13162aee0b92bffce35f8822124ed683c6cbc6468dc4a5f5c5d8513211925156156deac4ed9f5870641b13c3b250cdd8564632e622bbd12a841c4a86d98433c0719e00411642821df 0x7f864933e0a3e5cd4bbbbe19be1d0f9bc5182c7ea2bf54c6c92d0e11b5cf9381788227f9ba17e58b207078e1ceeb4ebe563d52c105ce1f73acf4844f9045fd71cc2e4518876dd0997c5a3e97f043d121572bec99bcb0cbbfa1cb101d56ebba696e8ce9d1a7e1cbc160c9a1cf15233fe0226c57b62117f488019 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_76 : PLift (MO239499.linkOKN p990_76 p990_77 0x118ae5c383c00b490a1d5b479c9e6062d9ea2c5633f452b99d1de78b93b6aa9e886c966d5e34f1cb52c191bcde2611fd0cd9a67d6004b7eac7418c92b448e155e45e56c5f8cd6224c14d3bed4ec12a5079b3e86b2b4ffafc26efe80c0981f913ad536ad926d5d1f36dd1e17241e86521e3e966a717 0x11d70b5c30acdba0ef2dacb52a04d2c01b732e0463f1cb61ae270a70287d02dd109916daf8226c9a5e92e4214b5e8281441728834c7a4be8e8c445d2914485ac65a98895dfae3cb3d45059bb35f43956b5ce868687babf89ab043cddefe2d669ce92bc2c4e49f7a4bba6863855efb0fa0b1ca4406a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_77 : PLift (MO239499.linkOKN p990_77 p990_78 0x136fc9745032857bc9d3d40548d3d921bf7ae8f0c56abf7ae7fc39baf1a92165c40f2c732413b6c6b269462e5d4d8d4303fefff1887fbba5ba165a4fc7d513c6399edf83e2ed9a5cae97757dbe1769b1739c3cda3fa3de9b568c3a97e59912c570f95d3595763e815cea30f4d61f825f0803 0x1bb79971b8edeb71ce02da036e988e5de5f56e133271c1e8df1ef556c40aca2d3dba79d88915e221b9a60567ca673fa15c09e302fa4570c213511f985152fffd6fd3be3c0d985387005b540a0c7b5999a325f6f33c74bbe0474af5b91a82ffb1203bc868388b5f3824bf677512476669c40e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_78 : PLift (MO239499.linkOKN p990_78 p990_79 0x3d97c25e05ce123d675a6539e717ad80670c92b9ef4725f5203dd00a8c9201002c650a50a070fe341a7f410a0dd5b98573fdfe197eda0ed0b68e60164498f394fc87a1a58fae1ae095aaba7e115d1887686ea2cb4e0e8f4c177adf71016eca00e5207a58129ee60a2126339fb59ef 0x12c0e5ce932762aaa67b5bcc6315e1e6757c6da75864011fb26e97c8257050848b7c2af28b24e45a6ab51d2533248aa810ae9458cba8c700a94440b59d293963930de924ef8d7d2bf359cc712a5299e3918c4b564a3d0b59a574cd01b348e437aedf4e5aad15f86148b62b3d8b996 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_79 : PLift (MO239499.linkOKN p990_79 p990_80 0x646a8f7fa67c8973b74cba59d0472cfc5ac2958d92fef5fe3ebbe4ec3ee60e3f8a97da1738fcaa22d7ed56b3ec4d8039d2cd1dd7e5a1ad5917daa931f5d4a7a73692b6256943bd08f10f72e16e6fee350c5a711f198f043d2bd34a226320e0d1350b0f12e7983955cbc6 0x22f477fb45091c68d5206d166d5377fdffcec315378f43ec7b5713a8d0097a32f70bd85cee5de989ed1b028e7ca2c852823ffec77d8b7c0479a4b884a6506ce0db6e05c3b53d498212019ba4d240780c715f06cdd6fa385e7a5a78c59985d6b6a649ad2d34fea39ecf6b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_80 : PLift (MO239499.linkOKN p990_80 p990_81 0x6cdefd2b127f688436e4100064ac422665080f3b7f84e40db3ef27256cc1b6a0664048facb41e4d4039b763670844548e163fc788aea282329b7e1e02d7fd130968aae3266c2f968e8b5ca16b6fd306f01cce9b901bca01934570768bb3ec587acc13d49f4a1 0x9c25fdaa7f2d9cd0ecb7cc2bf6c4c917312c413a077a65aa7489ce398dcfb7ef5b5ce7d4154805cf6f54dc23d8f98cc0915cd0d7b6f8c3ce4901f538d4f7d0c943dc4be862fb91df1c075097cf3de0667fded929f464c368d8f9b4f77155e428b184722f029c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_81 : PLift (MO239499.linkOKN p990_81 p990_82 0xa1f69c092731bb9cc68c75fdf634369af064363417f1f30015997bd7a6cd6c37b4fea9fd195c665972219527f4a2963f463f905b9d2e838622fac908b125ee688b3fca5f10f8764955266e7d0b95ac94d133cef6bb468c85237dd3003323a82ea6103dec9d 0x7112269aea18e4f27e0a0c22bacd8b9876b26df80acd8371e45181e56c7761bd5cf506f1aa6f45713d5a8de8a4e42da3622ab95fc27e61c861e0016a9802bce652d654b95894dba0620e38505aea3fe3e67ee4987d70d63c57e779dec7c25dead53a202bda = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_82 : PLift (MO239499.linkOKN p990_82 p990_83 0x4bfddc17292e6d15a7142cc10cee2b519b93fd7502902680115c6fa123718e6a0228cbb5643728eb3c47b6fc7ef58439817ce8147da6f301199ae854be7ca4236c9c6e6c79cab6de7a9e6a682ad058faa1f2896aafdcec02f7ce1e457add8 0x3677cdeea47855189d64bd46af794a1eceb83a8c4756b8a7f44e7c37c63ae833a08b947ae48bb4d4fff21aadb2caef334846afd3f116b5a73abcd2036a598341194113cc19803cadd1d8c634aced833dcfd0e4e6d92b19d14afcc98923959 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_83 : PLift (MO239499.linkOKN p990_83 p990_84 0x7311bdc00c68bcf2e4c0e4958516cec67c06c79e9a94f108d863c3a8a3a093058ac30fae871445c8a3de0de2d251edc8f509fbb0c3fe4b2857101b8be12cc9ef1c164654dd6f6932fcca994b04be46379d2da22873a55 0x28b957bee324496b50dcdd3d9311be30a1f93eccac48c4a8ad1d08decd365b397ce4ea0d72891859dfac4ef167b53deb9d6444afc5638b137261559e85ed41bad0dee47ade90724542b164366e7fe64cbd73c46b2ad29 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_84 : PLift (MO239499.linkOKN p990_84 p990_85 0x8b478192c4711e0f2d4d48c03bde020c1440ec9d73db290d98d09389a8c80ad442a5e8b6efa029373b84f65ac10df7ef57f34c2e2a44430c02e3e0978334f9f40ca81f46331f853652a08d7497334e9c7f20e 0x98111b14d742334397649ce24fa0402c63a93770f8ee8d949a74c2b258da6f69fc8904a89e548c4102dd245aaf1812c2bb9b263cba2238e48a7e766f84e6a43727ecedc91d05ae1ed5fe4b600b6206730df90 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_85 : PLift (MO239499.linkOKN p990_85 p990_86 0x9d14b2013be1abde364e38d2d8d85f53a07fd36ea2afcb74ee82a242d6b9a2764d84dd877880ac9a930525ec7e6fe01e6f36c4d5ef78055e9ed8dca258606254e4942970cd858ec4e74eea566e8 0xfaa27d8c917decf4a4b3e234165e87358c3aafb9a380da345563d7fdb1458d93c9fa52e9f978b87caadc3811665c18266fef196e913e9482c80d7c89985483a38e3d14d97773dd6d14d3b674bb2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_86 : PLift (MO239499.linkOKN p990_86 p990_87 0x9d070ffa44b749a6049c20493d0f5be782f02a5f6f1283af5e2b6d31f14c953d64458e93ef235749538caea77841a1692fde11776f53e656ea9a8f23b170aeff250bcc2ce30b8e8 0x13f13eabc4dca986963343ad2d48eeffe66b7a43bf42a6ee4d47aa6b4b98013078c04e837bd97437f55cbfdb690612c56a6c78ce72ccf5e8d8a5ddf1507e48d10ac1440f84daa880 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_87 : PLift (MO239499.linkOKN p990_87 p990_88 0x928fefdd3b1ed43cc3cf4b51bf1bc5203402c054be43db4ded2491d89e5f14545ceff631655036cfa0811ede23998637c4d5c44042148cb32004c8479441eb0b24 0xb4d3617e94cfabb39ec3c69b59371930ca3da3a3056a401e44ae4e76a4762bf7084b0453881a094dd0088463ef64838539dd51da21cf94af18301a8178832e8b7a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_88 : PLift (MO239499.linkOKN p990_88 p990_89 0x393eeace9d568ed76d729d142d0cd0467583c32f843bd32ec578d1915bc617635eca6014ecd211571c6d9c47abcabd352edf8347d749baa365de 0x7c9e490f6d17e075c5dab2701e0307ff5b9f02c2158930f584942cb28a88548b3b6f3a2e31580d4d56dce6fa80716d2f5c43c0e17c2c1c1e0ea9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_89 : PLift (MO239499.linkOKN p990_89 p990_90 0x758c4bfe810c7b1a0c3c83e25f9ef2fc640351b74acdd579a45320852d91055f982f7b51049961d5e5b56c013f483a9f3fe025a60 0x8a2bcf30afca262c05934c8ca2aa8199136eb777d4f2d1b243dea0e77856b781365242c67a521e151353dff9de865c31995b2efad = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l990_90 : PLift (MO239499.linkOKN p990_90 p990_91 0x1b6ae8368dd7063584f387dddcee2d3455c5837f7e432ffd980da0b3740bf7da38ce01c3741fbbebe8ee910f2da5a81e3d142 0xf763e4f7e72449c04aa005227eb95220c191fc85d9d6950150ee446f0d5af09ee1db982390a136d76490fdb150b3981c7f22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def tail990 : PLift (ecppChainOK p990_91 [(0x9fc74c94270943e0e3e0ca11d25fcaf775433a92d2d280588bb703436b865909408c5, 0x4eb7d7f2e9a88c637b094d91f0f7b6809313f3474550ad1dd38574f988c850f6568a8b768b43a847022e1b0, 0x32073e99fe9ca57298aea4e5a708275266238682436b83d41625614dc32f1cc227945a41b0d94676650f6d7), (0x2c875064ea1924c4361384e1e97abfc947fe5e5ed63106c13e3, 0x773ba878a0720fcff8ddb73ea93cd767cba2d2d2699d502e1e6db6a4fc4d6f8098ada, 0x453187301333c4d417b535854900a8bd8034506ef30333cf29ed68494d91ace96282f), (0x147c64667f185bfe2d9c6c463590ba8c419bf, 0x1533daa0604f585e3c805365576b82411a204e7dd63c8c37936, 0xca22a3d48e565eaa7ffc52700357cb51f13bacc14e7d1b9555), (0x281307465be97cde05c235, 0xd5d51e3841bb0b687ecb4bd3b66c86a4aca, 0x126783f9c08826e1e1a85bf373566ab89a4b1), (0x15d62f1c529f, 0x1c507c0be7d148b1aea3b4, 0x110345e9c16e21d1d75504), (9879047, 0x2a76fb277c5, 0x68f6adbdde5), (658547, 2962414, 7058292)] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def start990 : PLift (ecppStartOK 990 3 12 3 = true) := ⟨by decide +kernel⟩
theorem prime990 : p990_0.Prime := by
  have h91 : p990_91.Prime := ecppChain_sound _ _ tail990.down
  have h90 : p990_90.Prime := MO239499.linkN h91 _ _ l990_90.down
  have h89 : p990_89.Prime := MO239499.linkN h90 _ _ l990_89.down
  have h88 : p990_88.Prime := MO239499.linkN h89 _ _ l990_88.down
  have h87 : p990_87.Prime := MO239499.linkN h88 _ _ l990_87.down
  have h86 : p990_86.Prime := MO239499.linkN h87 _ _ l990_86.down
  have h85 : p990_85.Prime := MO239499.linkN h86 _ _ l990_85.down
  have h84 : p990_84.Prime := MO239499.linkN h85 _ _ l990_84.down
  have h83 : p990_83.Prime := MO239499.linkN h84 _ _ l990_83.down
  have h82 : p990_82.Prime := MO239499.linkN h83 _ _ l990_82.down
  have h81 : p990_81.Prime := MO239499.linkN h82 _ _ l990_81.down
  have h80 : p990_80.Prime := MO239499.linkN h81 _ _ l990_80.down
  have h79 : p990_79.Prime := MO239499.linkN h80 _ _ l990_79.down
  have h78 : p990_78.Prime := MO239499.linkN h79 _ _ l990_78.down
  have h77 : p990_77.Prime := MO239499.linkN h78 _ _ l990_77.down
  have h76 : p990_76.Prime := MO239499.linkN h77 _ _ l990_76.down
  have h75 : p990_75.Prime := MO239499.linkN h76 _ _ l990_75.down
  have h74 : p990_74.Prime := MO239499.linkN h75 _ _ l990_74.down
  have h73 : p990_73.Prime := MO239499.linkN h74 _ _ l990_73.down
  have h72 : p990_72.Prime := MO239499.linkN h73 _ _ l990_72.down
  have h71 : p990_71.Prime := MO239499.linkN h72 _ _ l990_71.down
  have h70 : p990_70.Prime := MO239499.linkN h71 _ _ l990_70.down
  have h69 : p990_69.Prime := MO239499.linkN h70 _ _ l990_69.down
  have h68 : p990_68.Prime := MO239499.linkN h69 _ _ l990_68.down
  have h67 : p990_67.Prime := MO239499.linkN h68 _ _ l990_67.down
  have h66 : p990_66.Prime := MO239499.linkN h67 _ _ l990_66.down
  have h65 : p990_65.Prime := MO239499.linkN h66 _ _ l990_65.down
  have h64 : p990_64.Prime := MO239499.linkN h65 _ _ l990_64.down
  have h63 : p990_63.Prime := MO239499.linkN h64 _ _ l990_63.down
  have h62 : p990_62.Prime := MO239499.linkN h63 _ _ l990_62.down
  have h61 : p990_61.Prime := MO239499.linkN h62 _ _ l990_61.down
  have h60 : p990_60.Prime := MO239499.linkN h61 _ _ l990_60.down
  have h59 : p990_59.Prime := MO239499.linkN h60 _ _ l990_59.down
  have h58 : p990_58.Prime := MO239499.linkN h59 _ _ l990_58.down
  have h57 : p990_57.Prime := MO239499.linkN h58 _ _ l990_57.down
  have h56 : p990_56.Prime := MO239499.linkN h57 _ _ l990_56.down
  have h55 : p990_55.Prime := MO239499.linkN h56 _ _ l990_55.down
  have h54 : p990_54.Prime := MO239499.linkN h55 _ _ l990_54.down
  have h53 : p990_53.Prime := MO239499.linkN h54 _ _ l990_53.down
  have h52 : p990_52.Prime := MO239499.linkN h53 _ _ l990_52.down
  have h51 : p990_51.Prime := MO239499.linkN h52 _ _ l990_51.down
  have h50 : p990_50.Prime := MO239499.linkN h51 _ _ l990_50.down
  have h49 : p990_49.Prime := MO239499.linkN h50 _ _ l990_49.down
  have h48 : p990_48.Prime := MO239499.linkN h49 _ _ l990_48.down
  have h47 : p990_47.Prime := MO239499.linkN h48 _ _ l990_47.down
  have h46 : p990_46.Prime := MO239499.linkN h47 _ _ l990_46.down
  have h45 : p990_45.Prime := MO239499.linkN h46 _ _ l990_45.down
  have h44 : p990_44.Prime := MO239499.linkN h45 _ _ l990_44.down
  have h43 : p990_43.Prime := MO239499.linkN h44 _ _ l990_43.down
  have h42 : p990_42.Prime := MO239499.linkN h43 _ _ l990_42.down
  have h41 : p990_41.Prime := MO239499.linkN h42 _ _ l990_41.down
  have h40 : p990_40.Prime := MO239499.linkN h41 _ _ l990_40.down
  have h39 : p990_39.Prime := MO239499.linkN h40 _ _ l990_39.down
  have h38 : p990_38.Prime := MO239499.linkN h39 _ _ l990_38.down
  have h37 : p990_37.Prime := MO239499.linkN h38 _ _ l990_37.down
  have h36 : p990_36.Prime := MO239499.linkN h37 _ _ l990_36.down
  have h35 : p990_35.Prime := MO239499.linkN h36 _ _ l990_35.down
  have h34 : p990_34.Prime := MO239499.linkN h35 _ _ l990_34.down
  have h33 : p990_33.Prime := MO239499.linkN h34 _ _ l990_33.down
  have h32 : p990_32.Prime := MO239499.linkN h33 _ _ l990_32.down
  have h31 : p990_31.Prime := MO239499.linkN h32 _ _ l990_31.down
  have h30 : p990_30.Prime := MO239499.linkN h31 _ _ l990_30.down
  have h29 : p990_29.Prime := MO239499.linkN h30 _ _ l990_29.down
  have h28 : p990_28.Prime := MO239499.linkN h29 _ _ l990_28.down
  have h27 : p990_27.Prime := MO239499.linkN h28 _ _ l990_27.down
  have h26 : p990_26.Prime := MO239499.linkN h27 _ _ l990_26.down
  have h25 : p990_25.Prime := MO239499.linkN h26 _ _ l990_25.down
  have h24 : p990_24.Prime := MO239499.linkN h25 _ _ l990_24.down
  have h23 : p990_23.Prime := MO239499.linkN h24 _ _ l990_23.down
  have h22 : p990_22.Prime := MO239499.linkN h23 _ _ l990_22.down
  have h21 : p990_21.Prime := MO239499.linkN h22 _ _ l990_21.down
  have h20 : p990_20.Prime := MO239499.linkN h21 _ _ l990_20.down
  have h19 : p990_19.Prime := MO239499.linkN h20 _ _ l990_19.down
  have h18 : p990_18.Prime := MO239499.linkN h19 _ _ l990_18.down
  have h17 : p990_17.Prime := MO239499.linkN h18 _ _ l990_17.down
  have h16 : p990_16.Prime := MO239499.linkN h17 _ _ l990_16.down
  have h15 : p990_15.Prime := MO239499.linkN h16 _ _ l990_15.down
  have h14 : p990_14.Prime := MO239499.linkN h15 _ _ l990_14.down
  have h13 : p990_13.Prime := MO239499.linkN h14 _ _ l990_13.down
  have h12 : p990_12.Prime := MO239499.linkN h13 _ _ l990_12.down
  have h11 : p990_11.Prime := MO239499.linkN h12 _ _ l990_11.down
  have h10 : p990_10.Prime := MO239499.linkN h11 _ _ l990_10.down
  have h9 : p990_9.Prime := MO239499.linkN h10 _ _ l990_9.down
  have h8 : p990_8.Prime := MO239499.linkN h9 _ _ l990_8.down
  have h7 : p990_7.Prime := MO239499.linkN h8 _ _ l990_7.down
  have h6 : p990_6.Prime := MO239499.linkN h7 _ _ l990_6.down
  have h5 : p990_5.Prime := MO239499.linkN h6 _ _ l990_5.down
  have h4 : p990_4.Prime := MO239499.linkN h5 _ _ l990_4.down
  have h3 : p990_3.Prime := MO239499.linkN h4 _ _ l990_3.down
  have h2 : p990_2.Prime := MO239499.linkN h3 _ _ l990_2.down
  have h1 : p990_1.Prime := MO239499.linkN h2 _ _ l990_1.down
  have h0 : p990_0.Prime := MO239499.linkN h1 _ _ l990_0.down
  exact h0

set_option maxHeartbeats 0 in
def comp990_7 : PLift (compOK (Nv 990 7) 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def comp990_9 : PLift (compOK (Nv 990 9) 479 = true) := ⟨by decide +kernel⟩

abbrev p1072_0 : ℕ := qv 1072 652 7
abbrev p1072_1 : ℕ := 0x8320c81dbd5cc97b9de310b833653478b2c21fdd10cc33aa34ff59524789859633b5955207a0b83e7ecc152eba0dc38b1782709a0e99feee952bc7bfd9a0e5306a2db839bd755f7d16655fef9ea302085cdbca16d0e9216cacd5f15913739e3da34824affb8ffcbd224c9dde65cbab42076ef81e9e5b3d24341e87a4159f015bca8d069266130e3c8317f7224ca6454488e5d7e3c6fca088e126b7e8c3849e4b0fd826638faccc43f9a4509c7f0fdfd0e983438bea17a2e584ff731f44dbbb7e0a0d7d01d731ee73c1b9acd05d158bfd50fdcffdba1a7ec916d28c5249c28cbf0490f835d39fbaa0f1b839a0bc611c5f82178bbc4b12fb3d65e02d4babf63c10e2ed856848bfe6776d289578805b3de7693aca0f51515df0618a08a88f580b51c064a10c1d68d9d5af72e842b8aa61a4e782fe6639db9e7b4e572fa30f5bc838dbacc684a8e046c6ac670e4372faf87f1ef7c659203fcbcdfe334f116a3efe6e1555238ffffcbcc4db731c29bd83c4d6ce0ad5cc5a8debbcc841028f482b3c86d9ad88025d5ac024f0844a703a0ccd2331fe845dbffe0a2b178c34d666409579f7c4f1a778ba3a7c3021be6cda42bd6423f460093ba651c86c9d
abbrev p1072_2 : ℕ := 0xbaeb7b064131d96420a9eca26c35161fa4626c07c4886270f0ec79904ded63f011805dec2a17f5e99f2170ed422e7e0a886a28ff19f35ed630d1ff230b14d5a9e9cbc96f8285f01ca70ce5e4ff89c68a0d4ab1a7fae074e5a0ce496f627d4171dcdd0465a16828b4ca08c64b3447921fe0a8507623e2d709fc0d9c1d5c1de3005313ce2d076e8992b97faefe60e1c10662ae4db7e069d9704722e37cc17782af16b26024d675228d3ea4461238f7287c6cd8fdcc6bfab153f0c978aa063217ca33b69b204b3e9ca295179a3b9c7528ebe0e6b1f6e9af4c0530b5571fe1491e746cb0f6f956ed36d81cc69981b7952ed18206da493b14ad079574e7d65b59f13af0d75287bc02b7633004f2c2853e27835d167a01d68708374ad430d3a9e1ffe62d55789c92616d0b37b9e8506c09087bbc492a137b5b6b62233b93d423d8d7166ccd749d2d094e7e2bb0538737ba453a0d138f4758f352c6b2007c914a84e17acfd6e3a1f4d7125bd3ccc784ca9688299b695129e9fe3ce920d9d0caa84385a5780fbabdb7a7553e7b2ce4a7ee84a2e344baa64fa1dd6d8a7e733b6a4ed112d98052bc9d2e6a6045005f
abbrev p1072_3 : ℕ := 0x6ec46ed44c8f516abe05e18fa86b4f7b0c1465f1a3df0aed98404809a9703b38eded4123a72aa4b05e4cb4b28608968afb8147b39d99b37572438db5f39a919418c49d4b8fb7aabba55cfa02f63eae8ab28b13f1c4133bca72415aecac244cb54082f91fc7f1df3bba1829a7d320ee4bc7802fae4e279bdffda9401165febf687d1537ced4ff221e0f1c41c62672d13330fefea5da51b04288f83af49892ac41d48fa1453cb730eb677dcab57717346fa8cc7079238b13bff6fc21942998f1a73b16e0aad7418c3a6b505b65b20c8a070a03f7aec25b3cfecbbd5e35956bcd096cb07e329905b6ebc1a48ccf95b88683e4d3e1dec4c011664645237b31caf6cf84e4d852feb8863148e7df741a3a12d73dbe862469e1de1f70e4180d826b967e83f5197fe640fe05fb989d2be6b94bafcc238c034c56338cf6efd6c00a9caa4d1a30a42c666a7c9bdeec3b9911977566ecb4645d8a85179e6f6fd546f70aa1cf97c4efdfd018a837be63474ad114417ba017e29f1db7a01d1d9db65c31fcee15b964ea1e0829b25aaeedacd7dbacb9b37f0f378a692ad638d0f67775d2ae71846718923f0fa52b7a1c5
abbrev p1072_4 : ℕ := 0x29d1b00cad447a5a516b48968a63f92f5c7addf83b411a09b928242021bf6b7bed8662bf9c6d9d253fd0aed1408c70a0023e03f07fc7040d02715edeb502699a69d0f2a07e62d414ff091eb15b5a4becc69058285bed10226ddd5d7a87ba5a358be7b176c79d44651847e5baefd1151cefd33c19e6755e1ca39df0c96a8f74d34499c1db475e65e9493b73e6142b5341e95dee3f1b6a10605e4680d66927eadfed1579bbb95c86ca82905371de1506262844ec80471cce6c2f88478a7e14a63f929931cc503d2089a3b12cdb74d905dc8c9632ec71dbd6c6e1668713a575ad58f58c5613e780b523cc838a0a7ae8772c4b7ce2e9f9865d566979a03dd6b9fce1e1aeea1541107e64feab7850baf7ac5e3584110801a5d6cca2ef8fa2a7294395350ff5d60e338b40f4a4d525007e1dc88f1de9d9e15a65f2f3ddcf2c239976d5993f456d7157ed153a7b51055ade083212b36472e2be41d017f2cebaa0ef55e6efca4b7eaa8c2732eb39affebcd401c714552c055c9a5276c7aae929a18c53c60ef6156efd5192b2830dfed331d3a66d504e964e5c94ff49383b84a58074f
abbrev p1072_5 : ℕ := 0xa746c032b511e96945ad225a298fe4bd71eb77e0ed046826e4a0908086fdadefb6198afe71b67494ff42bb450231c28008f80fc1ff1c103409c57b7ad409a669a743ca81f98b5053fc247ac56d692fb31a4160a16fb44089b77575ea1ee968d62f9ec5db1e751194611f96ebbf445473bf4cf06799d578728e77c325aa3dd34d1267076d1d7997a524edcf9850ad4d07a577b8fc6da84181791a0359a49fab7fb455e6eee5721b2a0a414dc778541898a113b2011c7339b0be211e29f85298fe4a64c73140f482268ec4b36dd3641802349515e8eb61592b2d0f32386f412f53960df417dee93fa95eec35451f4adc8b54a9abbf577bdd8f6a477d70b5670afa0d5fd8fbbff626ee7d0bb8970ead667f96b293ae09965acce1a3d5882ee7fd35e51c7ec6f83a81e3883d1148fb70fcafd3ca4178e8defbee90b10a493d689128c832852a3dbcdf301d96be5d252fbe9fecdf6fd9b1b08ab7283883f82651fd6e050cad439bc9e5c88acadf6529585d4ef9b716c4d18360c86fc691c08e4dde6224f4e1007af9f6b7210e1f297f6c47d26b22f689571e0ee39df75eb6db2f
abbrev p1072_6 : ℕ := 0x388acc0a931b1bdb29f51a79a2a3a2bfa37755327a81301cd21cbc6a4101e8314c0aa869c9c6da0adc8bdfad93d2015afbf8836d585ddc6b6296c6168d6b2b03a7852b528f0147d24b2d14f98c7a2590e15ff2efbcbbfc740a848d228ff26abfa7051eb2c09dc5a469ad85625a6cc796fa4b9fde98e7d676f23dc599c9da29ef49194119ae836732e58e5537128f68169c231eafaa2d77997b08b5a58a53c8c69157b454af82a2d52e32cec694bbedb04892256b507d963fdae20e8c77521a903f8b244bf7d67547083d558f0d5807c1eb89c69a580465358271d940cf47865bf14e1f65a4de67d291c302ddab275e919c33109e45fc4d01ded15825a3855453e5ec90ede465d48b6405c8a6daae2275f11284ce781388e94192334d48923a3624ca76f92b8775a4f0a689402ecf0834d2537b1291867903c330421ddeec09059562a811d8e2b966ac376de0a7e7b0510f907e8dbd057a8c8bda98ab12530c62e375a2b4bca627f3f0af1ca8ce539c4778db155535ede9ff3096fe76160b6099f15fd745225c3c510e6b2e1b1c89f084e82301caa6ae668cd
abbrev p1072_7 : ℕ := 0xfe500a774f17393465af57c3d38bc0c2d36a2b13e5f871474a4eb86d206968008be60e89fdac03766b04da6d192cc653885ba319dd2e06a857894f8df30ac0173e9dba8a0d2cf58a61f636fd8c90f4daf04ef64be235dbffa8cba413e74acdd6b9f53bd71b4db5e0ede4c66c8634116b8f9d6d571ae68ec7ca5a7ec1459fd0b1f6bb3e9b1d3b81b07f2729b7c7c55e8e95c4b56afa3cd5fb933629817cabd00cacfb644d0ec352164594f8de07fb8e12e6fc62e44e5771848cefac2803ce82d275fd13d39ab789f4986ba375eda7a8dad78bf1e4c8de0ef458ef191179618dac81bd1d2af32c35d293e4bb669d992e4f6461ece29f2cf0234c08d8026f3d81ae530dca4a775f123acc758e89c753425fe7db9623487e6a834394ce1d7b438b3f74a67568220d809a33d0e0dd5efb104ef539538ed8a062585f6453ff1dc2e9a3e1f2a9f46ef5df1faf75f996c27be5e5732795a65149d805ce6d554c99c808bbb1751961014a0f006074cd4e93935414e79308b367769dfd7d6e2f574ec07c6d8ff1c2f5cf5808e5651d026bbc3beb9d6f1c825b16d
abbrev p1072_8 : ℕ := 0x3ce86686669b1e9826ddd441cfc12816456ba1b03b6287fece61d61bcefb31c2f03989103976daf4404da2822dcf0730091ef9c2654adc0826d096ce7268af3dbde245918ca2d61ef8dc8f58eca80d49a14687d331d6dca291fc076132190869b6e41e034079faaa2ef5a48d23884f4c48119710d07c783fda82a54eed5e63bf5b0ed1848ddd18fdca0ebf0df26b1d18195f22118226f90da7636cc1ceabd48807fd923db01d3789a428e9207f46fe775ba27959ae5d8be78df621a316da77ed876781e416ea0809b13a681e33d419df56a8651f91ead25f0ca8c43226dbf4425d5d3c7fdde7bcdfeb5a9b115c39dd5cbdcaa1a646534ad36a2f3a99bd9cf6703b305712b86f6c11a54fd820ad23896b2a6818528e96a1b63fa3033d1e1e5f5231f7de87a205a08de385974232f5c61cf2283b9f04dda7ef0d653bd15830c0ccf06da01a2b37751596cb991a64ffe501e7312b2461584c6658840746129c0e1521ed1823fa5cd46c5ea852e0843d1ebf1ae5edea37d54c4b18f2e8404966b616fc5e8b651921ecfa490e0faefcca3e8b02177
abbrev p1072_9 : ℕ := 0x2af44b2004a8a29f7d7003009283fd3d8beed087918cb75b8b335ddf6c97c32e8082d88d3483c6d7fa926e6009bd05c632282e6030de0cb777c25ad6b4d40d91cd2428996c597309da8663aed843bd34a1b1635088b3bcbed0bd05e8dd83325ce3b6bd02ffa17be2827095e60114ab9500c0f1f10f271e803fd4bb1abf60e4515a4f903ba1670874eb96bdbf14bf32d7df1db6b4317947f8b41bcdc1cdb24df353ea8a655569f028a68c475173da9e4d1f7a56fda8cf04de8a32de991948f83108bf79edba1f0d6d1844ec82582a0b96eb26b2c49dadc133b5e32bf0c7cf5b0e7ccfd492e5dfbb65dd27d740c7f18bea0e6bf1e9882b537dc1512b248d18415f7c0ece9a1b97d564cec4dbdd9ac02aaa727dfe8aa302575cdbc37664f7773c5084346cedcfd5bb3f1c2aa60cea8b8f17e52fdfdd539767647daf865159eeadf23d5d9ef1f045e8d00b0ce9186e52b9a9411ff1e57aa4ad545b6bea4f57be0c70b7128d723f4a6c976cfb0d4d2c03abfaffa583011db1dc9a31f18edebf9efcb518b21553d6ac32e8f16a8db7b028048232b
abbrev p1072_10 : ℕ := 0x1ea9b10bb3e798c598b707b43367e82d4f09152014fe4b0404748ae8179281ac528fd2cb8ca175c1d3ba9b0fd16bbca578fd2f5d73f6658edfd99e5cf697436fd680620b34b2e23098440ae458c0216ab100f7d4e74e03fb49b7acd707c75b7044bb996cdc2f46466b19c0a9dcd76eab872e91a41539c27afe390e9b3be3bbb5ce255cb1086b4d7246eabe7a4479f47fe95de8826fe39023fd1bca53679b8b9a430ad9fa380d260a582290d7ad9213e556d02d4f2c69f097c3d38a61d4777c3283cc4bc8413ea1f9322e3e133b05c0e150479734d674fd86c06051dd0d5a1b189684de7069bb4bc9c1b8de101e08de2c39e08594cf54f2f055a04ff54c2ec653bbcd30f1215e1014639bc876daf12a1ec61d19857f943bdefa146ebb3cf045712be71c12632d51fd6db631dc4b428b7d2976edcc35d1054f18f18e57255fc5de2e3d34e1db72e0687094e57a8a793daf4843f65d5a6c2d8053f25d68f90d216e6a4eb1510dd36f2f2579f60aaa12bb3fdb4538dada9eabc39892257eaa42a5bcb6ee980e85443be2b655734e7f73
abbrev p1072_11 : ℕ := 0x4c35e9bea3cd49feff4aa34d8c317a39eeb0abce7ebd9f1b621042dfeb0dafa7536a6f55dec57e2756510a1866f2eb3cd33c1c3f430378b02764f479b1ef41b508b3e741220c234495c96d173b07c7deec203b3b692551f9426794ba7bb8cf61996ed94a37237a78573d85609737c10b4112cfe2617e28f60a7ee62ad5791f9720ac6522e0bb28e060b9c5895d252b7e899c5abdfac0c72f31fa820d6ede8f2ae7404090b31440b8c72ba89e44866821274d7d0a5f79a306df41f70210129a9667e2e917009bacccc7cc9e72da6826756bcce793251354832656a9176b6a3b6e8e2ac4e922e3aa9adab2cf31b58608cec9ae734292de7d9c711a8389307377b546f05ad37abe0b56d40d69be21b770df9e61e3161147b154efe680c963f6a8b3faec8a9a6e922b83d62ae764a59be6c717b86fec15d432cadd5c0a68bbf78ee9fefee0cbfd1d2691701a29b11d10afea88f62adc15d52ccd170ed0370ab76f956dc44dd55f65583384f64d6347754b694ecf9dc23f53cd50fff633a5834e670dc7e86dc686ca7e20c361e46785
abbrev p1072_12 : ℕ := 0x2318365f356f5c1392c70d9112c27d419968e99378640c4e6bc20ece4b6755a6d663585bac169b919522f24e355debb0ef0fcd5471b3a117728014d377bb56c7e4cd46654af0f713fc3a89ec147ec6b05f1b6272d60d2e0868ffce5f2c30323610d451b59cc3a57774e031ef9b26b5a308be9bcfc4fb3dbe454a360494a332a8480dc26313ed343bca422766d829bb3ec1caa4afaa6bdc454867d68b2d56cc1987eade5e38c043da384eb5b150d1fc5fb69aa86f849721662d5f0aef256d8fdaa46492c34e7f28150be239ec642bfc56f4428af96e05e3ec6f7747fb6dfd5a86be389ae2e9413f5d540888aaf99dea9edf670c2cb480942179e95526bbe9d7c6d50bf9c597ea9ce90ebb4b610c4454d0d2ce1ff3bd3794cd55dda1b5db1d0a65e67002225c2d2bdbfd57d3a4333dbedf52441a458c0657cfb1c37e796d3e546d803a351697f34626bdda20b31bf7c205c92b18cedc0909954fae55acad12720fc8c870ffb291cd5ad934686c01be7446f63a624264c6d526b89dbb0f0bded4429b38e63832d1066d40b97
abbrev p1072_13 : ℕ := 0x87aec90018e106b6cf85b1d0f3d9993cceea80c131f973409e8b9e4acedcab9b0811e2f7e430cde6313003d6d248b2b484f548457f1c64d0a1a825a084d48ff43b764d7e9e03f161757d45d97f19186d15fead822affc6224c24a4d844bfb66461fd2807cdea4e122a8fb689447ff8cbf4140d96b0e5c369d777ed957a458a89c3b5305426326a4985ac5aa8366505fa13a48cee1c2dcb5f60a334497a62ec033350d9349527a4361231a6e2c2563d7656086f067526a34a114af7933965be0ae8eacaef5952df831b72b59d88f693c7c1a219ff6aa636354f318dac1614bbc2bc38e9476f0c6a506ea3b6e93501ec5973ea1545d591321e3e4906eba4e0a2ffe8a627e0758e0a18f0bcd01787a0fe5791c256cc4e65d56fba4806a7497a1f4d47aa6a2059a8f3d69797e9f779982dbee14e8721a92da25a1542955de5a800fb940c9941b4616dcc65c678e8cc935e85b7251eb5088dc0269bf9eba1e23a8106706f91b6e11b0f49696eb7234a2b985a4a21d1f8ad4841e856b5a40f60d69ce9a5b3535fb4589b2dd
abbrev p1072_14 : ℕ := 0x3e6222411325c5b5bbea892991f6a47599ee2759099abb18f59bb0a2854ced697943f83a8296bb226b121807751c326c613e1b351b70417ba1d87116563d6ec2e9d24800d5578c68ba8994a66aa86207db46dcf12efbaf92199b0e96bfa9bf191c6edc73f53cb7b5d921385508aa8257cf830f351ae16fa652585a22df512cf9a799ce1e8c9ba0e2a2aaff912d65d20b1efbb0db36326020dc4f214aed1fa1311bd8d55a99eb92dcf9ee6156ec6344d042e400f282d35835b1103ff34216f8c0a85341b0ac3bf74f14d65f0f49e10cdab5d6c33e5a2e0003ea5ba9e516d26c2c1ab87d3fbd0f39bdf6b988838281a51ec0fea37af6dc2899e78fa45bf98ed03868cef269c059e01eac9f746a8d887a8321452835bbff64513e073016c921033cc4493ceb7a9c6bb6e169802e6e1484ca1a57d6a17805dcba41f806776553c16cdd6e04f801dc9eae6f638552251f6ad7fa40eae2a778499dccac4e505291431855e56948a996e75a315a5c8046935e61083e5ee38ec20fecbb9f5ccf4ba65f0148841073b069
abbrev p1072_15 : ℕ := 0x2d5ea48c6b0432b2b7363535816d8ee12a2190faefb659868414235eec9509c1125ffa591927cdea7c6a40056c71990900e7599afcaebb42a440523eca5b3947efdec0009b28661d9eefb1ed64d78d1cfc90a0af67fcdcc75870c4cab9efd0cc71c4fd6b9b14e2b2cc75403dd7c1d32896eaf3c987e9c5903be32a47e83b096fbfb5ad2d7d887501eaaae869956152f0d0b70c4255f6175db77f5e07f2458c80ce6f26cd8736f6722a21bb27f1bc8f23196000b05f25576cdddd45c83010b4e93499a3a7f813a090e6474d40cc3c04ebfdc773bf6446b3d497f354640bd55735c258a6f98cbaf1baa8828c8547aeb8c485005569d4728877998e8f9f9daef2fc652a7164e35cebdd6e31d55544987313ad9a42cba7b9cb91526d9a946094e9eee52bb1ecb6596b6663ff923313b7beaa9306ada1428d3c8b83c834a344c8d6708ce3fd498d3c7b036f50a0fe1201bb6a913ac9ce4479dd62c26eb9c10ea74c2e11e119dbd8f2f65cc14cf092e1e7b92fcc0fa9ca7e8cdb7e102f921e69f01f4c85c1e9037e5
abbrev p1072_16 : ℕ := 0x1251d2ff5c7937325bbeabb1774a1e3c3b0170a5ee1e05761d1ab4a44f608526637b8ca86b10e14743322b9e0d19ae0bb611810d51d71bf76033d073cd4454812f98204dc583cb8dfab99e412b2428d3fb61f83371dcd0aaf0d58256b41013b4448ceac4e35d3a6d5835ce073464e02a3b52c1bb2ac425c790827d4973936586c350a05fe5295ee48249db04ad60a2b39c2661035da9a0735e486d08dc939a73002ce1a2f056cc7edae7aa0e8387171235dada5285b63ec22abf19c115d4ad3022290aa9cd1a03ed69c2da15fc64d5742e9d332e85788fdbbace05fa461fed51ceafeae55fe901a402bb0848c3e993c32030bd768c752972a66f7410b87ddb5ef5eb30f3b1821d8f14954e596eb81fda90946a0bf82f0a1b6d2c95ca76097d595935519160e6aa08e87d074e76b3b2aa745d02bb50759060128c6ac97d2d275d7154c3bb6a1041ceb3422a5eea9d02e904c2ad13989576855b85c8ba3e1c836b1e998cf4177b3b075842e9c5c9dcb4e027610bf4f38a4fe00995fb2a63cc174c77ccb1185
abbrev p1072_17 : ℕ := 0x448d86614eec7d3e5d0db42eeccb2e7a3213c6464741250530aa775ca1ace68a84d488a82890dc6d4c6a1b3e79c8b964be9aaa70982db5bd7746b991e863c0a068d55a9138a9b6a44bd634d416fd0fe5848eb06665f5d22f5858ba5461a3d5f9bc70314306f6a7ac764750325d39059f66c1433e882ca51994ee1232680a365ac53a55c22b02532463523821321a0cbf1d73b95582cfed8671092f2ab741bb6aa6670705fcbf59f9908da1fadb55ec25677a28b0c151079ee9a845ba11e8303c46f97c4d9efed35a928be7da640af62b46292c2ea598d838b772765af0ab2dbf9e85c543b4e307614509ee3e2093ec1b5ed2c6a5df5cc3d4e05345b5af52fcb5a214b5874324bf13921fe7d5625c4792cca3ba235066c2faaf0726be21f341ef549c2b89f7ada3aa93f331a2615f7715d05b6871a2aedabcef496563d6d8d66c3edda4ac99f2ffcddf7f255821efa95896976c08b3cf8c5dc03de62b591bf43aa825f88d3e96386ad86d5566d21202f73acdf67c2670591318b3a264c1e5c2559b
abbrev p1072_18 : ℕ := 0x7e615577ca4b86c89d31395c882d0d3c050884fa5d6a0e4728796ec094748494a7c2af23d1d3ed06bc0647c47386ba6fa999d5e9ab2133e079cfd5012a96e7f52d50b797132957939414ef54c085e0d0e2d0ee9d0035a10d833c62428a65cf1c512f68dfe286c0e68d1b229ddb11e312070bf2c6e80f9e440cdc9df001b1eda124c76b5dc65c563ac941b5961e4ce056ad84586bea4d3c6bf73f29da8592774b049f418f0c78481a960a9f624d3cbf79ab95043f5aeff5a26cd3f787002c5c0eb101c37630c5079cb52ebe924ad68a830e36c149b04de35f3c78a0866e3ea4d79c6e5a00895b2aba9d1a4e3a49185ecca474a4d8b4d6c88dff11ceaafb24ebcd763295cc4596ca6742db62f67ab935ae3137e738c952646c2dfc4505ca87efcafedb59339a28e7f819a43c4da8cd384443365f49a6dd08bce48ad801767a70254c2e7cfdf3ad5e777f9cc4373d1a98a4bd0efe1aa3d7d818dc297eeb693dd328c89c753d673db16ec936d901b46d2126e19394950259c5af9b06671be9
abbrev p1072_19 : ℕ := 0xcc6e2bd1ce97cbc966857901261e0d9672a58161b6a64af2f4001cdbedfca1ae74fe2a0064cfbe7e3dcde53d5022def522b3ab8fd07693023007c44d35431cf1f0545f26c3f57346bc677ff9fe3c1a070187d2dfc1129c8f67f16827e7919730f5a013bebde59848e8c59d44292932a82f067b7b428d5381304710f3f34033a2e0fe39139199279528c612a32bf01de0344ff12d79a3f5bd687afe65cdd9e956cf7703029425de363bf08e34909400aee64c32698502718956efe74eceddd8f8d0fa19c78fefbba28f14b1282de0995460fff8412033b719b9bf1142b30ff19d78da2e60b4d8b1cbeb3eae2fd4ed0733b7d12a391449b741c94f719994e74eb40fc82c9356f938b9371778da0145cb320ec6aaa26126da5511cece2e1096254e28efa6edf1204751735e5e103da2a2f8ca29decbe97a35562f5ac32eb2748bc532c19b799e92a6600ec25d72266f5e7b150f0c7cbccf56b64ad028d3d86a847cdae41f72435808a4aa40b2e1b4a392d00a896e20d8f27b1bb5
abbrev p1072_20 : ℕ := 0x1f69bed1df3522b1d90cd397afce87774f637f22fda427ca5d6d1df13cd9112940620fac77fb0b23afc23647802cb2164d3ef355199437c7c9ea73998a2e93a904a915b0855f2f861b1b465f938d13ac41633cfbf78f4e7413a8efbc5fd188051089b14941c0526803ce7634e25e399201b1b4eefbc84560fd46d91dcd7be1d392bee1bd8d4e8b75e2005189dc574c326eaf2a48c140396dee3fc4bf6e9d074631b43f280a78c1f40ce5f6812993d29f063133b18f0f6f2dff38d7050aafc22e4aab88fb2c0f7586c0aff15431b1a8bd5509530d70a452af44c5c631aa388d3318348cdceabcacc39fcf3a8831c1c6791f0f95b753a6c922e384a1713e2c82c57339b1f45f1776b0be132d8f2b484913b0cf58f4469145d010b8fd24143d3219cc181e7a6304fdb16308c8248a64d9b756d27c74cda548109edb330397bd0e9524a8a88288567b63d60d09fe34538bc7ea8785894499bf96bd5433b7b64b3f2521cd3665efb1cce6fcf09c84564ff44e63e388cc005dfaff
abbrev p1072_21 : ℕ := 0x2009f0847580a5ef86ae3abd62bc347dc4389a25ba478d8e2421c6d35dad746f6d85ac08a32ae18b68ce3d7ae6ae189122ed97498942845d9e0075e70d71cca84e3005cd890c6daa6f47acbf501da7f4057eb68cb722fd67171c7e3360b5115bdbd4d988ee685c350d0fc50e292c160001ba58aa4f54ee0720eb72598d3e184d1423939faba8d7ac3f3c800a0ea06e5a31a76f760f8dff6b055a896e9792e5c300b7d657c13efce483774af8019bddf4ce384d3390e3e29b065891deebac018a16294b93c245c2d44e2942ccd9d91e964defd58e2c529d0068491b9829f2af8b7b37d580b8f97274e975f2079a28da01f7f9da1345cac90fb799eca36323ffdf5c01e19b72715b3216797d4699352d2b7b411f512386f83e361c824f80f0b81ad0d0365b61ec1abc0a0e380eab28128f836adda22bc0a835e45ad2c3e50b79c1e1e38ec6fc80e89c41443ee50a833b6fa2a9d50456a4bafd7105cef77e8313aef18aadfa0114adcd028eec66a84a465c74194f8cef58ff
abbrev p1072_22 : ℕ := 0x36ba21791209e98ee68cfacfd376757e2cb7f8e535f0dea772da4c8e6d2904d6d173b74d87957b317f75ff2f3931e10ee86a2bb215f777b06f2faa500bec1e69d5e78b15e1d965263ed692d940df6b9090a15642fdd4ba46f69021d85fdfa5cd01d3e1fec40c5dfaee8d8bb07871ef7d695c5d01fbfe59b5357093bb59b38cc320e7c23000e80a037fafe09eacd78c34449e0fd62e45cae1407eb4c51a67eded7c0c0488b1fa474af30a50a332efabfaa96e0919d0519690f27ccc65174bb23321d947ce1028d8e05eb6b66f7695397c07eb51e9aa26bdb73492babdb015486a1fd3bf518bb8e6bbb89e6984b54750790e479494033adf051fb0b2d193f3f09c0d8f3799bff0f48424ad4809f0a30923f820e03d06d7abb04fbd4879154746ab093e9417ffef5f66e9f6808765eee733ae46888d7e68a88c22ae249194c1be51754452f08a6b0a0996da3f433c8ccbdfbdb7ed6a12f2db270f3bae9476fdbfcf754c24bfc5789d12fa9a0ddee416c07f500307b91
abbrev p1072_23 : ℕ := 0x2ac789573db92f26348aae056cdeb97b31767a9b536c9a9dae77b5e536462bc1f873caf99a92dd04c3fba292074fee2ebda03203099ebd70e3552abbbaf064edb34d153dfe95f6783e8eeac9b7926dc9c58fe81fbe3575d08e4986076f9906e9b9e2267e583c2f382210fcc1f9f82e4e5892e075ab4c7d66ea3c2c46f403c73c50872c9595e34ca2fa711553dac997c235b294cf768e7a5be187b797ba7a3ece1c700add5bf922fd3845b6774e6d82a3edb15287b8510eb3790223eb6e99b8a2d54904352c5c5c2dfd0b423dc9096480983fda212b6743e3efdd0767ff260398a0f9d9fd05e3afc3317028873e39b1bec2f61c9094f836d2275781f03d94fd0108c4aeabceeb662c20306e9d3a252e430a08298a852511466fb761f85fa7a5ac3ee9b03b1c47b78b45d0410f78826c7ad756414106768f2119428fe6cc3f3dbad18081914abf5e21767508e03c00f63fd7f939867de52b9adb156e1846c01d796937dd8b3c36b0a2e5df7660ebec8f
abbrev p1072_24 : ℕ := 0x315be9e4e018713eafb6f0e17b737ec09e9adfac25fcf26eafa10dde7ef23515749f900d6374cf210ba99edf950e7c886d2df1e12ddba4c80e3abf8313fa1be5b199b21bf92d197e30d0be21ffcb6b7def0d98032a35e4f5d30b6bc515068573c90f5131006a5cd87dd75057a96df6d59074645593994cc251536ae6feb8106cd20642270a1c533b4066c8d9e6a8d9ca4d3e8b1a59c5fef8cbae549f7d04773198f3805941e14b20fe269c033cec8a9e46e489565b3a307593e98d5e7a18b2e6324af68db8cbd486d2522906ef908b904a88ebe30a37dc0fbefe21dc30055ec57c2de2ed3796756d6eafb900af38e3cba52db7c0bb86002fc3d63cf13490200f8be3869ea440696e7f4c469004b72c4123d0ecb38f2274381e885dd2d884201476e4103e1c2466609f7f782f1cde17570ae1117356898f1dd1cc123f5006c912908fda6fd4035f5e180470d2bbd17cbbac799f793cdb1fd59ae3b37ac1a0b211747ea41c5e34e0e4ca4c672d927
abbrev p1072_25 : ℕ := 0xc295f53bdfda5246378b78820636adf61f7585fa2dc81b54428aaf6835020ca6628cb09f38be725766e4a21e62495efd7e1ed3ea09c9de1f43ad3487546bdb210a7f6aa00c85718eeb508a809ce160ccbc73ae3f3bb7a3334bd15df401160342e9525017a8efef9f61aef155a48ec3f76221936d73f2660a9d7f0f2336d2abaf761e17c30d008ae429fdac221abf1a85bf6c562657508dcf64fe97c4d1fe62d3c999ffe56b332c9cad116eade78dd6946ef21979e3d277fc39bd0bf3193186ed3b3dff33d190c203723561773fd71e2b0e7a831d710df6817d869be0403e1ca47a7ae4db4c37add5abc95d17ffb15b5ca7e3119c3e6d8b3a4b9e0a2c0d798383c022296e5beb1d2fdaa0ca997fbc44b5198a31d949e9a2b1c4d6a80274e0532fe196d37d39e14ed296c194c932c4046cf0070df4bb0b84d09373a5c25b004bfb2256e444c9afd0e1b30c809cec14ed4cb831ed5cd8f8c8776ce09238f83b0db58ca18bb5d6accb3e359f077f
abbrev p1072_26 : ℕ := 0x1baca6dc2463511b0d96ae26f8eb550b1c5e1554816423be9d5ff489b357e67e104a9f6099b4af8cffd7b2eeb418169ca81fb0e988c9a6fc7b6723ea49725380b789968f5df0d8663f0c97ae2acab86f09bc41bde65c1bc3075ea145f953e9b5521ba2b7224441effbb034870f7076e49b0a76d0fd25e346ea06b15ee486a339f3377ad89c96438a43697b77c416a0c910fc10cdb3abe21b387620f6720fb30880cbf254f75a55fd406fb4b805a01e849cdd07095efae8a5859ac570f5604c44479a63a0cb3e6903e783be78e914472e22ade0ed067d16fdb83a7bdb2d4c4ed58d7fc271ee7434cb7cf16e6a514047bd7718f563bc74be30307718fca0c4512444ec52597e48b09f920f16ceac15254750e86875a105272c471b138cc5c3b81b86742059f561b0fdfb0628d70380451ce4a73c53f5f861cb7ebeb26425ef4e73f57030ecd3a8ae3a24ee3dc2293c464de95b33d1d27ccf88bd657095e454b89d9ee1110936563dcd34ada3
abbrev p1072_27 : ℕ := 0x815f2167150bb08a057304b1911f6e8dd4d4d5e418dc1f438407e02894ab384ca261f66d566c976a7c8eac7af7b9f5fc57ee13b7ef3fd829815480d32d779ad82093b6566f1ef4bf0e71f7e8327d8c690094551ab62d885838fdd89db0da9087fe788a358d90f7b3c0970d2d59bb5f730097fca9f5506b206f6b8e782148787de431e2a9c793c46ac1b4b574453f1259de97d83d99ccf672f786bf635eecc3afbcc4bfb724a3175353bccae27dc023879ea126ae2efc9be118bcc55860237996ce3020c384d07db056b64f141cd66b3bd9e73e203049dd76e580ff0a0e41e511959702ac706a55be794a65ba7478281dd9ecc0c8ef56d95e15d3cc8af65b089f8fe49bb8e0d82152677c4cbe54dd8d14c5fc5eca1acce97c9c33071dd09024874013987980875ba8b6bf792c134f44a7b2168e8a05a0040e80bfbf5401f461c07ad484e6bc0038c289430b5fe3eb2ef578b517f2fd22fea41f1c64bb2994d42aadcacabe893
abbrev p1072_28 : ℕ := 0x102be42ce2a1761140ae60963223edd1ba9a9abc831b83e87080fc0512956709944c3ecdaacd92ed4f91d58f5ef73ebf8afdc276fde7fb05302a901a65aef35b041276cacde3de97e1ce3efd064fb18d20128aa356c5b10b071fbb13b61b5210ffcf1146b1b21ef67812e1a5ab376bee6012ff953eaa0d640ded71cf04290f0fbc863c5538f2788d583696ae88a7e24b3bd2fb07b3399ece5ef0d7ec6bdd9875f79897f6e49462ea6a77995c4fb80470f3d4258bbfdc8947848b0d553aa423eb67a8fdb72d0189685d69176f17ba8080bd6c5b157a8832b48b81c212f7c41adffb3ec2c4164068faaab08f1704f53ae1e87bc9a4569a40be4e4bb701df740d810f3ebde0c61e2b6fafa7ac33dfc01e8801340c4d706e2f842c37bf00e55b8ae1025e540726790ab56aa63fee30d58a2e2943404874277a4bd1be154efb71f5c06b55cf8ba2e19c28fb64317e18943ecca692ef7a758ac1c31f61c6c3b131f3681fc2cb5b703
abbrev p1072_29 : ℕ := 0xfb10a5b8b6b3021ad0776e5972748843d49c5e8cf2b8f211d7dd78a55cb36cdc3d7b9227a9d1e5499b950772622ebd8949c45fc1323270ea7ae45f340011ab5a762bc0a1fa1b8b5869f08677a2d6792fb94660f4d77729fdefa4437255d0c5531cfd5dc995a802c7bce95877d356699da0d96b22e2c10e4cab1895b6273861cfffb226cf37568992eecf40cd720a11612c29af21d3097231a5dac0e22363f413d1617bf77cea74174450fac5a97c1d1c5438013c02b07e2c8bbee478fccab8a45b0748c63f9c398a17c4963d19160aa5c755b80466a024b100c094d116675e86cac4a66979a5f01b18d7067e13dd9b029473f3f14a673e7ba633b75b9396e3b22210032a3f2cba1d16ad8c584f88365c725178198b69361fe0039995c074a76277bffa4534d45a7031b36a72e9ef9452c28aeab6931ca06b020ee4af9f874043fe7892e100bbccdcd492a9a1e87cd127c3c28e1fd8ab7f487b1415d23fff110b15abb
abbrev p1072_30 : ℕ := 0x35acd72c64ca83a303e192dad44f7bb881271be5a3a9e26e85c6e29f29eeb19a5068739627ce7c3f24fd66915352d401d34b7b216ee7d0d76396f2c66c7c83ee319beb8ed8c779b4f7d2ae9444010283055632bd32682d6dba337fe000d0d2ddc042fe9ae1d27de6e761c33259ad457763949b4b450aa94e30862bd86d9d48b71c5b0dae90c8022759861d1d060fb38b5c6e9f466491bd5da1a92ce2612bb932db3e2486343a16631f36d1c2620bcf39e32d3057ecb2c224b9270d285a36c5af86b46928e4e56b796c3910466640bd421a15c59781fac9c7f9e3778e26e93b4a7684e06f21db91606ba521c9b266a9bbf2f3fd5c93ace1bb2d86ef76310cc4f507a9a8c22feee0747a9e7fbd414332464c942ab51839380b6b60d6cecb3963460a7bfb85c938ce2b0053d28d69e0e809c62f938a92069bfacb934e2c930ea87861b3d47d3a8b7aaeab74893bdc4df93bf541493f982f2910978ff0eead5755da49
abbrev p1072_31 : ℕ := 0x2a9929903a72d2cbf80f079467f0b0eb9cde0d12ea3dd8ddee75a561c0eb075daa656b07c98a794aba64f429d745efd7d7cc51e6f67eee705022ab64875f986c99bc2b15cf01094617e10d15403e04e422b92d2349aeac2a25c249d5baa109837b730f7a756aa269c03138ef0db3a393dbca1d44eea5249230a126f4d72acc5097b57abeace7ba318ab2d6fd668e0daa3de4d03aa9cccd7d55cd05db53f1282b066549007afeb1c10162a705868fed661a9de5e89fef8289c7863a2e6e875469d7109f561fe9c066cef671b2214211a04cf8196f3376e253049def126b07a0c749b68a919a872c6d7f8b6b35fdbccda44c10250543a95a5b665a77730458349301cf6afd1d25bc5cab937391cf235fd6ea46342b313d6ab6c21a2977f919f21ac8070da177f433b7fb48c7edbc3c17a01c0e8ff93e399e012c8a0cff88b11889c8b7a75f9fd4ebf24c14fafe338bea03896406e0bb60fdb84a04c08b1
abbrev p1072_32 : ℕ := 0x1518804b631cba799fc5153dc37dba1270e8491509303d5787252ee51adb3680487fba303dacf99d21484f907ee9a7176a183d1c9c9cd40ca8d092c7e62f86e1509f0ce316e00b8697aa1a98f67e7a34600f707406678681045e5bf7d18348a662f53a5538524617d54221358aab7a73a070f7bed82ce3778935d690b653488d2f4df4eab309dcbfcbda28e9b256c0a97c86fae1f70c7fe2f29f8913426c97fe4772426c423bd52a406260a42df66a6f78b37f5692a4b1514b451e024fb43ecd65b238c9402430d7b3ba8da9e8739bbbd3b274caec62dd7faaea5254cbb6359021cb83189b13c8edb0bf1f9c81f3c344efd0cca096a135ff3ec3be0e169adb60a3ccee214fc998b8241caeb4bc145c3c1c9163a1eb55236aaeda7a05b98f603f383cfada416881d10654dcc7a0cdc6082c5608b62ff73c0930528f6e77708acf59e5cdd8a51b49bbcf2ca1cd477da9efc03ec275bb329ac2d1ddf
abbrev p1072_33 : ℕ := 0x121ba3014a018e8801e01d937e2d0337b0e8c2f040af7b2ba231d13824b120dff5a4418f32025970cc51918db8199618f51a184ad64e82f95d6b2e39134e8db1487d6b81bff30c8fd5998d2148c12b2d629eefaf5f83c8572753437549b70883b5df6c8223b73bce9a95901cc41d99574ad281e7cf7b7b68e821ffbab52c0b886b9e78cbcfef726ef2958d117f686ebd364ebb7bc379db2349427504283c37b44269aab5a9c0fbbec12b7c9575acc0c1715fd199d7483524fde456d12c2f3ff27e23474978ed6c2f705e2a7c40f050e695b48e164d9713767cb053975280ea65ea832a37dfc0619f09e5dc99731eb1e8a6b9156eefdd4318a88ac6b2b6cd06f9c760178eec3fb07cec88cdb8eb7ef779d1301cc1852ec371dc306536b77b989987a1b4c647b4c7c39246fa5e97c2782f9e4d93db33e0d3ff3f357aee21f17c886fe0f4d82e75c9301c6e1e9d4d199d0da1d549490420ea1
abbrev p1072_34 : ℕ := 0x35bced37c9cfe8d0bb0e4565c9eef04578d48b992325d86277c23421ed6257a63f6cbfa8a9c92c5820fca38ab5a8bed2496472083ee7f68294cd3bdba957864b87aa1e37e8cde30d4c2f84c3cdc5b144e513744223f20607a1ad0ce3647d224aeb83f1c42533de28445de053b2be6b8eaebcd3b29486e7b505a9b11366dd894996f7906ed27fd5836c7279b3d1d81e8670b2a7d1e7161a39a9d6d8e814f6261b6bb4e3c34cad7127f186dae4a9b423ba1168ea2d4cf70b69af6955106d5435a9fc0db601debdcda4ce635fe55f2df37329089af05db8576b6ee31d2507603c76443cac043cd077a8732c807d078022965a97733d7afc6baae63d8c001ab4ed9c63175f8f24e46ed061a503bda86a62174e4e8c5c7319050780d2e37350e7ce267726eb981225e23d5c9159a2a35962eddeabfe0245896d91032b87e0defe6203ad209cf01049a19842f175771e2827ccf53100fdd5
abbrev p1072_35 : ℕ := 0x12cbb57c815df21d3e2b1c7ac641e53fe8225b7caf0900c5adcca0c1cefab386f4eca46ffdc3f8c3d4ec9e6c82e15bd43cd92d8fac461531f593f399b4aff7b32205801c98af35a8b304ae3a6bdaa3dea8fa33302e94335f6c8f8a5664e466c34564d3f82a4b1c67284a3b8b22cf421598c79e7f5bb654692b009c1b800a24ca391b4cd20c1a52a68cead010308d185946e53503189169481d7f5c4f983b155d778fdaaacf3331442d89b673686a888bb0d2c2a95c5474442f96928d77b78856668728cc138c52f6c3d4bfcb3559460a12d44d30ab8d6fa46827a77ef52e637ca9d679cf97d3a5e76394601c3b77ffac05f8fffba096cddd1483a3c42b3cbf7ecd8a10d396c8fe738f52eefcb60cd01e6a87d50ad96a8248475a40825840977f74749c4db112afe69cddd536af359bba660be01d1342894fb5da1076d49753556f65422f277ba1a377b87b9a321188e09
abbrev p1072_36 : ℕ := 0x101c6aba0484b50e97067a1b43d2022fa6c6828388eb125832025b507e11851e5ae2f9bf97439d1db936f4816bc48abfa1b85c97f060523b98d08a4a2d7006ed7a13d799f67a17decfd950d9ff1875e63bc6e5481aeea2cc0d3438e615a5a1dd7dd30f9f85a447c4513989bbac2469807572df503fde29cec567cf7651c342347206ae4d67a465e55d42796b892661657bf5a48c1716b4f9c98f5669338a1fc5359a2fb8caacbb4ad9d11f0185d31ca0c12a76506278c66b3ce15b8ec659c949d045f956b7e8f1d2e4c3da4b1c8b7c752a3734eb57f09c571c7b1942715f8a0a2c440678d80660276bcf8191df0b41ec96865eb61313f0fe962d76146a5b468400345e02c49f3d4f41d900785471b3d96581fde49bf7e2962b29bd5a0d7b02ed01534ed4e239414ff6fa8d100dc2874e24b74896690ebf6a7d95ce0e2a790cab7f353b2121f922aad1994f7
abbrev p1072_37 : ℕ := 0x469a9a7796921120610933b38ef6574201993e81ffb0e253cb0de2a29b9d371f537645dd48201ff900902587effa4ff5f256d54a107add15d14db240bb00d136af74aa602fba6072ee60f118e1e0d2c469760d966595f53e78e13c36fba12a55382b8d3766b32b4db39c83f2bf986ca68a7af09c8bef121dfab592c86adde673a9f3db8186c9d616e2af66c3a06993a3294a02fc90e855085979c9812679951f38783e89f8c2b8e047ee02b033b752f7428810f133b0b05b9b6a6e0c1c4a54c5f84049eb7d9155df7bb7b4685866642c6af480eb1e573c707b686c22c11be5ef719bc5c117ea150c36e69e55d6fe73869e25728a47be13d160a2739c069ef4f9ef2519b0a7420436035dcc89ee883b9ba9cfdab2ccadf88438e6e50c50ba6b63cf6b34ebe2decbbe9651cb4376c49a4092ac7386772c22dbea607c898f1a4d7a0624076d11615ce3db
abbrev p1072_38 : ℕ := 0x3064e50baebaded80de2b02fd2969b42db306768b561bf012d727c1c6885b3bb46cacb0bf5032d07ec089602f83eece2e8b8d2db38d928e6d849182ca59d36bb737fe5c89c96cd5035d622acb4ff59f8ae2ec62115b7c287c5aac5deffae601cc3daedc5c33af3e77ad7917dada657ab11d05266acd3b3a5de7811b7105e8a2d892d2f3c9412f3554c957dc15323852b5bde8c609a9d277c5ae3d6beb4d2aa27e39f45ad3205b84dc447169403b59a4020b04432cd1757d6c129ce7227ff750043720b01683d46079a62ef977369215ae2039bcf3c3903a706f06fdcab41c42de2a8e5f369d0fbe64e18d0d0addaac53ce76b857d694e81591d60b8ee1cfdfec439909ec87713e7faaa8f07499d2f8f889e3096a320ffb1c0658075e40faeb0b7f997e971a7e8ec260b51fd683efc34601769c1f8d5b670b561bf937fdbb2a58a15cce0f75
abbrev p1072_39 : ℕ := 0xff70edc4433175f07384f3ca47b94dea20ab0a13932b869f499e45344ca755ad018ac8d2e8501a8e1a919bc5c73c4e935058cd18ecb995ea1157975a81ec03dd6ed7df301839044b01c6a730990f0d0b8248b425657037953af19b07e934204360e297df13b09349ca6202975fcd062a9816cff901b9cea2f0005d81a837a1edb708e437d629f733b92f75787a226a760496b02d6a2b0a7b46ad55bf1c189f2c47e6eed3d20da1e9630c710ef2b7af034a207562ef0242754b345793d4152f0a58923495b12c91a79c8e2b660f7dc957ed1b3249adde6935f03309820c38944ccad577fb1725bd2852f6c74ba324f60c0ab2278563391f560e04229e1efad88601e8484889d86de0a6d37db62364db54cf999c2c9caf43b8a7efa6b1f2208e8e4d4a0c78e7bcf7d057d69ea9d646ece216400afd6f5a8fc53003eab60638a494d23dd5
abbrev p1072_40 : ℕ := 0x2cbc5aaf0e02eea67ea161033188b6d8ba89a54271f7a16a88618d5c653a907fa039216360e4209cf60102c528bd03769a8304a7f0f82a3dd27a05bd554736d4d628883faba1cb1f1308fd0fdbcee9aeb2a8faf65df2725ecec9bde7a7ef46d55fdfa844e1460c428ea3ff429be44b6430003a4d92d2d70d9bd6132b80cba182198e1bba883b98053ca8626d2932c528b074121fdffcd7eb2d81fd43100c7b8843df0ab538f3b546754babf9e29febabde73bd81291d60e8600e4ddd2e7efb4f427f29405e348a3521013b1d600672e0c6f2f7a78790ce6d10750cfd4bf03244c88e97985b9977a300012b298d2bd1c42c38779799cef7953a788ff9f68d5542b4c72114fca39288113676825471e2d2394176363bceb67d25eaab12a5f4f7970ec44bcb95b4fd94e9b1360d41211e45f1ec9ade6613fdf179fda3ebd867c9a9
abbrev p1072_41 : ℕ := 0x8acba1f8425245be2b2a3f354659301e16f708082b1daa1008a6cc04c5a7d2b2fc4cc9ba54b38c1ade555a186c361dc25a78b3492dc655967beb92f157329fb1e208db943f079ee1f2093af917594ac76f7d22ba4e7e480f29a8a47ba458240bd278029a4bebb68727fdaccb57224c57c29c52f6be28f46042528a0f556e5ccb66704173fad108bb92893673201ee3edafa9f59e364c405e70af8942223a7983c4e419433c3f131af94921c2f4b7e3c7d6873fe59f5c79a033f377279ae81803f728d7d0c4b6c6e6a1839165ed103664398eaf80b30f95a2ea4a22ee2553176da2c743ae03c379be0115a7b16ddf4000bb842fc60afe7972b6b99e629abce97ffa2a58309011f3da797fc29c3213bf26bec552952300d0946b558af1ef66795e6aec2c7ebc7d17bd6a130ecc76bd6b37da37e39d9566c1112ef7f699
abbrev p1072_42 : ℕ := 0x22b2e87e1094916f8aca8fcd51964c0785bdc2020ac76a840229b3013169f4acbf13326e952ce306b79556861b0d8770969e2cd24b7195659efae4bc55cca7ec788236e50fc1e7b87c824ebe45d652b1dbdf48ae939f9203ca6a291ee9160902f49e00a692faeda1c9ff6b32d5c89315f0a714bdaf8a3d181094a283d55b9732d99c105cfeb4422ee4a24d9cc807b8fb6bea7d678d9310179c2be250888ef1b7dccc4c7b2d3a461a4d2622569b11adb326d9e0d42ca303a7511f1afe1ce0f81e9e7eff1d89f8e399417d282fa21cb9c0688e14fd349a7ca0642b435326483e1812142fc931f9148a3b78a71e2672aa9d58d2c0273eb977b20422ec59908b80d21f404a26c7ab7ad0c9125ba51396d3c45a479abab4b7d6ecf9d454303005c5746f2b91b5352f4b65da3acc883c5df92381023f5ed516a1e8b05280cb
abbrev p1072_43 : ℕ := 0x476cfb059b99f19b8e57341f09ffa249629398c0ba0cabeb544b726dee68722b7955f120d98da7a912a195bd0ddc73aa77f20ca523022b634a9918e13b2196bb7408cec93eae08ac113811611eb6cc3eeb504484a68fc5b110d4439e3a931087181bc14baebc58fd0652fd2128f84b536165d9ddf5910dcb22a727d56d139c3589733472c4d6c93ccd6b05b91201ae63861361d3da9019fbd9ea8d7709a87de6beac4744581558b5115e060052d81a007810970c0d4aff11758aec729b7072f5d05785b278756d0c431aebba2134acb4de84c51f56efd4897a3387da2265de2974a61af9a0ef0c025a986d90e102c6dc4cd5d283d865c222072a8bc2ff539ef6f9f06f37193c138a6469a903740da9a07aacfd8f9f16c8e5b16228a40305b6d41d246acb54a22970dda3269688b39478002fa4c8acf
abbrev p1072_44 : ℕ := 0xfdf543a2293fccd3c1360ea73ffeb2cc09293b90ce65f17d9d7e08a34fac409a92f8aeadb0308d03d07769bca30fd42538b1f4124395ef99eccb0320d23e89b6f1e66d763431e5f2045593206d349d517d8f2c825038143cad9d623297603ac3e3f0e82989ba1ff56bd1bce7ae1d7d9a3ddbea31a203bf44096ec685120cd613afd281981134929f4c2730caeab0a4f0159a3f63091cce2a2341e854ad97a0f1fdb0d112039455eda916fc690503e6ac6c95b825350b6d2781687511e9b88dd18d96991c496066811f615260ff2be4e7b4540139a21d57f0794afd07ce9cca1f7af378930d750e40839694ff9bdc95430a792e3129261f5c241dff2745649448713a6b8057824e219e0fa1af420ab1575c665d884c19ecd8f99727137314081131a9b7c2d99059d2c80c3563d97378654ed5b9c53
abbrev p1072_45 : ℕ := 0x54b899b3d32baab7f4edbb065363a2f1c6dd19b980ba2c5032bdd5491b96094c47acb5ad1dc396045d39685cb3840cc2b62577ef76718b810fb12a148e29e610c99a7b560ff01806f8e2cdec8a8bd7d887b1c5fff2e5515048b77dfea8590aa9156e50c60ad8733a4abd31e8cb1323e840b603b023d4a7cbb255344914ca28d02a4d94669d4788e9263e8d5c5be78b974c8efdaf9debfec0c9c50919135bf3152ed0b6b16b4908409fbd5476ed85845f8ec46459f8b4a2ccd20df8720109a6245edc5233d38c23dc3780074b6a77533c770df699a2115667effb858ea42bb845cba6881306f8be254644ae91330b38cb94c010ac06eeb636006203d400b39135cdbcf2607b5b0b4471f3c9eb6eae7ef4ae5f659c66dda21955623ed6caeb33fe1065c680c381da7d04982226d88ef9946797
abbrev p1072_46 : ℕ := 0xaa5de487a8236d4670e582706976aa4ae54da40d101596cf42016608dfd21807b44f6a63066aa82eba9d2890259a4e3c6d7475ad182cf69b240e9ebb1d40eec0c16428fcdb1493b1661becc8110a00ec44441cef05c082b1e4d52a8b63487ea467c7d128e0351a9f68a5f049a2560ecfbccfe02c09ce77fdafbb7156400a3cd139e188a3b13f4eb0b382abdbd1d46f8706498e35ffc134c13ed4a71c7563c99a72ab09e5f13f8cf251159a2238f92f8fee042e09b8351518c287f4f14e17a2de88e29f327fdc3275b7505ae4bd884a5d3c28e1dce044124e8dcd096e64cfae615bd8f32606ee95c4dfd7ec47540500ee59e3a6885c07a5e24f610970a848e29f7e84f98ed1b3750b9667eae1c3d94dbca0e27ef697f6ec8b3d4077243a3fca460ee8193ce57619
abbrev p1072_47 : ℕ := 0x5b1dda52b65750cb945a29fe01f461914b1e2c6cfe57cc60468a9c165506423110e0ef13e5fdeec0600ffb0195dd133a0651bb750a3c5127396d392ed604127db7cb2ebd6c7fd80a1fa1f186bab3f3b683302d16c6939a2aba59eeba4e34bd48397b98c4213b3e7377e6cbf1bae2f1c0b72d1aebfc49a641760712126333e27ff8dc2103f000bee281674c7c3ae3d790fd17da8e164817bc92f5e7a0f9fa27da20c2a22b495fcf469560df94eca9bb4c5f993fa102d06830ae7b37579bf2fb7125cc065c6482f0de9b13c259b73687896448d29dcb72d008fca9a2942441a5536cd0956e6446e6c4a486e197b9167e6d8a063a7a9e94fa348cf7d1f5ddfed06eadbf4a7e3024fb855c12b11fd934e5afdcddcb59c76362432aa688e839107a4d01261
abbrev p1072_48 : ℕ := 0x77026b8627a110b64ed3ce5b70446a8986af3f3ffdd5f0d156e94941bd6b7093ad8e47f0319f4249a20a6c6a8f7ecabeb9e2ea649fa79904361bb866f82f1d6048df95dd49cb8d1ce565cdbfa57d533786c6c2ba7b875132955b5727952ac2fb119c353edd097623e08643d876b57a73df93baac63a41d1194ef1cd41914bf58c7a75a247d643d3cbdea2fa77bf01ec7d2c5f199b79b38f06c00fb1bec47307ea8236c5cbeb303a554f9ea0d761fe9d9e2fef5364b1b37147d7874250e310037430cfc0a8b641936cf389669e4fe21803b58e7e510c851533bd7efd649d3ecc5ea324a2b1b71a1dad14c5c36f2d44c9e12c58d53e81a09443cc7b42c7ba3a67c6c073ba1072af3fe29cd13acaab7306a259a8fb10451528781cb0ce2cd4a4ad3e01
abbrev p1072_49 : ℕ := 0x15e235e16274bb49690b0c1e7ee51fd28f93148eaa6f53004db380565d3a6b048742c9702a978ab79b28478fe9e75d0762b9972eada55ac619143229fde72af8f8b7e9fba90ea448e753d4e54e78cfcb079153e981fb1741e4b918acc30c640407dbb173673cd256a2f9cf732de01b5459badc96526202588cf4e8deaa5baeb88074db7df421a8ac638b2e5879c7e4b49d8c4421b9edf4993728927f56bb8bd79b565f93175c56b4f6bbf7ab75ce3f0575db0f7fca3c78de8d453553f6c3c2e856ba1c9afd97e7c3e1edf5e3958ba89c7cc240c4bb87cb86afab69f8dcff4a272ee095e06aa917f82bbd629a8ad334c0130cc31d5828daec87c36241b003fc191debe40a1524b1a90972ede0ccadf706c4272dc38faeacc29b87d4cfef
abbrev p1072_50 : ℕ := 0x2e5b125b493078acbbc2499b316f813c9030059df83dce0ad1903a30d665b57439da6ea40edacc03595fa2c8ee1533a2e01427e259128c39b3dcc40df18d8faa6cc0719d7e5936a850c44ba5d0c049273336bc473adf631b5d392b81ac4988808dc8a336b1edaa0161f21c0ac9abffa7f4206282302e27c09aaf140aa5e2d87ebfa04016a2c1a7b4879ae22fe9a4f4558e5853fc63f765dd0e60ff3511fa7e25e4f2169215b375f44d9d442fd18fd1aa505f75fc8dcd998efb71e189f34d68a6d793a090af06abee6722b18e12c2bf65bd420083ba4ef777bb6c28bface041bacd1670d00ed3924fa082efc6119276e9668ec238000b0cf0a6f5f44f401b4bd59c0f243c50ed3b51838c2fb51aff3d77c35c68483977a5d
abbrev p1072_51 : ℕ := 0x66bfee5f2e0e37535b91dac30cb2c2507683c4e6d635e7eca56495af9360b82a7868e296fe67d2b07cc8f4bab2fb42acd761ce60113e512cb2ce118da176394d52e9dab96e6f6fac93cf84c209fa0d0a4eb26734c0878c4b9fce8488f57afd1b613ddfdb55cb11e23dc78f762104c85e426537ece18ddfbd89b788a94da812571daf5c0513dde3965b1b77851c2d6da7573a0018bf3f4fb0478d8d02b6170718175c6542b315906e74682f64848f4f3f2de1b1bddc4bf363118bf590022f309c90dbfe9bcb7ef53e2d46fd321c2483bfd71c88ee1219282edd03f7f23a049826bb4fa1c83621805ca3f93dd213a3c9706cdae1b1491d7d01724069d410dbf066b6a87a34187bd2189099585f3971d275
abbrev p1072_52 : ℕ := 0x1faa33e57ff06ac7cfa55a61a0985be744a28f53194260f9161009acab1410d6f7c8bb1de213c403e36a266c43050194242d4790180341830e62b02119b5d980a373483bd2195c67e891b223c80ee98661116f24da85f17b42a5c36133af4288856bb834cd8d37049899b0f1a34570384970b82746d41613db36bc1ca572889f93ada36531b5e661017f971b6a09403ae4f16cc46f494793b66263aa1a9f7bc3e064d99b492c34939722e801eea5e99b9a8ce191625a0fb43f4b23dad8f0411b91906d2e5aadd49d767327b34afc87530a3f1c7e5859276be6b84aa379e8679513b8dc49dfdd8c448f223f8135900d22bfcc45c157f6dade0aac2c2ff07ac5fbfc7810b008e3b11575324622bad
abbrev p1072_53 : ℕ := 0xdc3f0a553c8cee2e6569169212dcf45c2dd2f21cdf9435c1e6e6bc53082f38bd80674fc86821fd199b83155769990a4e70fb57b79791bee13fb3a516282cb013731f2ebd03477ef98ae6c35bacbc53294e0b65fd1a03489b46871fcb32f8fa01eb9da6f9b0f6f58809d57dd26d258155dd4f0a3d3afe4d9c095c9bb7288b1753462febdebdd2a6edffdd0a67626d20854cf7c1ff9c746ac39f002304f42f958511facd7448c187dd0d0e1a8d03c04103b2c391fc29cb3145b514122d41f84817c87abceca95fdfa95c0c435783470d2fc62554d6603809f47d946b8a23715413ff88827e3ebf3fe19ca5a78b1ed4832911a9ef1c628904df25c2b368351101a2a47af38ca1a3665a723
abbrev p1072_54 : ℕ := 0xc3484eafc3184135f318b5e89e6f571b7c309e93cfc7720f0a460574b38f56220d949d48857f8601473d3ce32e5082a8c0dd6551159c2267a15396df59ecbd01d69e4bb0ae4331741ce41af6aa70b2b7669058bc5a0c508eba286d7076b9e961c50dffdd07a26366a19d99ae3129000e28cf0ae1c36144f1a28e7b39b6c2f577d7361306ac1b6fbfd8701a7e659469e0a86166fc39074c3c592665c61258326ddb7b1777b4ba43109908230070dbe0c85cc45413423a05f70d254e59e115a0274646c6c325df4f91302c32571d670f4619a96e88a4e5a94bfe9198a71154e5f8e634593309b4a013ac1e6263b74928390ef5a603c7b686022a71106ec10e583b645db3ccf38b
abbrev p1072_55 : ℕ := 0x8077eec58d0a2606fa272dabe4885c16ba3cd3ec437daab3af0ebe7123f6f85e30eb6cb3d0c19737f26caecb16df49e0a6adb58fd428ffc33bcd71d6c3ee5a7b23bc64d19b2badf14aff0d39c8ed34e25c9d7f664acd312956700e44be3aad2a64c00db9a6300d95dcd1a2ae9a64e0fbbc7c135ecaba1591d5e9e3439f6cf0f61967a5a7d272da7efbe3488d5cd1de02407bfd4f16bbe3de645de7cfe90ec62f37dafce8affb16c89d9c854f3d875e0a5e245c17bb1a596299f529a95adbd5552b084b903c91846bb7aaf9449cfbb06d24883fd89676b6bcfb3196100728ccd5b8d348ffacb32a8fd93ea0e56fb3a077588b30cb87f38c99d4dba3c66183b5ab0f467055
abbrev p1072_56 : ℕ := 0x34a03eaa6e90e2b833d5de1a0df0296eb24e663400778fd781e1288f2d7eb819e2344a7ccb822b7a8a8c6b5c4d706e4465541840fe14f1b0b5c6dbf2311f47efed29d798e183395aae7195ea89493260fde6801f362bb4444fa1814cc81a69831bffb83ebc58808dd233557cfcf1bc72e0371b50fbdc6c4500aceed3daf8d03a32bbc2cf549db17b5ad4ffb3a83794804ff91fe15471525215757c4bbe2810fa197e43baf3d25f88cf6b61233eea48184f353c192dfdc7ce6727fa56d0bd5fdbb0496f5db3a3e9b89b19e7dad8fbe6635aa2c8c68caea4cf80efcada321251dbce2d1ac6ec7e424ab41c1e3d2c7b0c033da028b439186ab1e202e739ccedff9d4f
abbrev p1072_57 : ℕ := 0xc7512d667eca19aa412039cf27739b28d3485c1f5909805033fbd51aaff58f00a50bccd5fa86d38b481d240ed579ca6cdf36f39716bc419a5128e53f7441df737c52d006a76d0be79500e556010581b243cf28bba089e206d810a30ccaa193175e5ae5a22151be86d474f4ea1930e4c21b144a7b77440c9a8c655a2d1e4e8031e4c8c08760c3b85e442fcbd2bbfab5e8c9009f2a37d3f773db58ee2fd829cbff6f68f280084d7fc20ebd1b36e6615a4db8d8741a9e09eacfbafa7cda04280facab2ea60693526dd0a7788a7f5ef483d4200380ff8738ab5e96dc5f5619f432def6daf2ee2f9ec4147e733cd4b6bd3a2ab8216628e9d88b1407b05
abbrev p1072_58 : ℕ := 0x2afa3bed4c0826bbb924ed1d51f4bdcb1513324dfb173ce86f7e7ecf946f7924353d1870bf0fcfcddc6185c7773a8ee4bcbd947a95973e5f36c6d843d66202475ddc31d850fc01b531d1af24fea036230cebb369b1a5cd4d5d42a1ff105cd41da82f46034faf7329c058aa7739c83082a67a12de491315f23126cb040143b259f3b4758efb16dd32ab608846e1c6e1a0d3e832d1cf038c037235ea0e733d8f95aa92bfa6f4b4f951f688ca0a44e5afecbe59513870d20caa8ea31b950e80763368b6bb05bdfd79ba4f463c0ed34e235cd6e5c6b25cee71a651a4a35574aee95920b6cb4ee05bc4df0ace88468c51cf43571df74f47bd6b3b
abbrev p1072_59 : ℕ := 0x9aa2601dd246c8c09fe923d2ce60fa9e905bbb76f75881b4fccd63dc7ee957bd585561e9a7ed080aa031caaa123eaef0f4db8cd0b9160e9df09981f54839c0f8055d25932ca9816a4898f14968256c9ac3ebbef1db3e97ab5eb3cb789241fb3491d13800fb22ab03e0f3605d4f705679032a810761e86db8d3914d086b8d68e3d957d08a3103b82f139728c6e9dd613c6e0649d1ef0dcc9671cd01a097fa6c4aa68b23e66726bb5224b4a385a405acdf1a6f490ae1d4a440a8e13d234b0c6e757f1f3cca8186cc0ee711667e63d632f32d8640c9da97a1ff354ff909b6e74ff7028d983dead0ead59e023a071b48b61334cac8db
abbrev p1072_60 : ℕ := 0x3044b8defe9cc330283de70c60195ddfb3b1f03280b846c1e6f3d17c38d1dd959f491d762c2b6dd4bbc7c59792267ee72e21fe6763ad42a43b3402a301bfff8abe913596c99fbbe712582ad549d533b430c50f1d75f4fa41460da0fdef32696d2b04ccdbdac85f4e5b76f63939ec8a457640a8842cfc54f61987d24b03a0feaeaaf4313c19081fa7aec1e5fa70e32d6a14624112cd8406f520b1af78928799a81fc12954058a124c4c6544cc415f08d4a6a489a3ae60efe57f710122163ad08cdfed5d7a678f8b7f48f9f916b176d2b1ebbd969396bb16089603ac71bd943f7c4c0a350aa8c119d89291e93f11f83
abbrev p1072_61 : ℕ := 0x448e1114189176c0a2ecb770f8a689f5d0a4bea97fc89f525cda052c2d6116af7888d63a033b1071cf91ea400c9ecf4743b7080299f37ce784163d42be97f81da1e230f319d0dfb68547211c2a0ffd5e0032cdf44836f23e97dcd09584fa03a57019e98ba304327acd31fddea8c31758f859467121f7126983cf8a1610a1fbbfbc1a553d9d426b5a5aff848fe75d4a66ede8dc159c8e8aaa074d51396902f1791f47e3a13e9ab4701404c4ff38a9e7db2c96afbed47921295fa13a0dbafc02cd1210d22e59bc57abe97b86d85083bc6254668f04f4647f384d297eeac43505d7cfea499a238cdcb20857
abbrev p1072_62 : ℕ := 0x467c43f43ae4f4dc701a815e9c87d8ca2d5c9aaa899a85d380c28b0a71a99ba4895ccb64153dc8d638f69e7565a715bd2c5b61bee5c341bca091fecf4596e3d313ba69fcb2c3e710713098a65762eecfee1bd1f4ce14027ae6d65f569bc4a5e94b2d2e255e9eac4d486175b856a4d46079b082fdba793130646943fddc0c668240b64d3454ccb89248f400173346dbe36aa5031afde26ef210f899d39d1e6085daee520df3fa8a3f0e08e723d5d80771616d3243bda375e0e15701ff871c9ec2a3f62954ce149eb503bb23712b7362e745abda55191bbdb7dcf273b3a0007d9b807
abbrev p1072_63 : ℕ := 0x1d435b65787483461af09a6660fa82d925bd2df7a2d3f25aeb7eeb4b07173cca6f03849fdb035ca59880e48c7ca9d0db93f3c16bc8a2c20fac8949841319707fc36bca00ee21d0c2cf3f2bad18a775d3fce5ac5e5e9da645af5c03bf458abf342f30610b0c9a90b008a401e6c4734e8cc2e3e9ddea342aa9712b35056e39e28b11a8486f0f43d295a160d25c78505e05afba0941a82f59b970ff5cf277295cacf3f73708a23f16ef5777862bd33346768b0bef64e848d85477ff6bfcd6dd3150e3320ac98d93d381c7e4aa92f449499cc24fdb3d5e7c28b5b01d0c6db
abbrev p1072_64 : ℕ := 0x118759553eec31f7d491dace3c76d25f37a4a9bf9278cc89608a0d8b8487caef792e75fe00190c9bd0af342d429a3512a46994c5c79a0d619366ba3c063e3bf06509528ac1815cd8e55201f25e8e9d5fbe9889a8d13823d0944488c93cea517bab33dcc26182afa3846b07dcf747880f39fce35a2726d344a8b77f81e3817a5233a5c0c96608483eb4adbbd58dc7830d74b8bf5d6ba417a538869b8db512483ee795e601670517c7a28dd6d6ef8d777aa516445da53709b467a94b6d5284d145f6293bb873c88cc835b6b91fce01fee7b
abbrev p1072_65 : ℕ := 0x1296b4f6b01e4f1ac8d36ec238c6af9d4e14185ba04dcf2eb7d55d4d738446fdd69a4f05428307d4a97872b9edbd9ce7d81d79ba1853767b59db6788a9f2a576a407f006ec643ec8362f111c4aac9f4fd517690e867ffabca37a5f2089fb8bd048a2c7fb78135a5bf2111290c56eba066c204daeaa87a917be4c71f8d46eeeeee9c3fce284dae117dc47826e617c8918000bad9ce4129e7a4ad2796f4e9eea02d2f189af94accbed22ae339b1fd97952b50a475829028c5e503e90df1359a5d0f0468574e613d97229e1475a7
abbrev p1072_66 : ℕ := 0x2bceff07cec9a3beae93b9e85dbddc5461fd4740394722e5b4c800b688240128912e639eced4c4635d50e3f53a033646ec88a1f890876ca95563a42aceae27639be976c8bb1acbeed2c588a803f225da7c887aaf0c13fbd8431d737c1d6b0ba393e91868cd36fb36e274124ff8fc7b6b9e502b7d074131fd04708175a54b4ff27b0d5cc7e79c6f8cd50a46fc8ed5dd46e26dc524e90f5a14bc80782250dc20a39755120400b5ff78984b14914dc24f3e6bf592a950b123b50044ce2b9e7e502f78d95cf9c4f456bf163d8f
abbrev p1072_67 : ℕ := 0xd1faa3490e11d90a5b39e77ef9866c8fa3c943580418aca302b22b213bae6a431ae3856aa08cb4eb5a2725512bdb35dba0884951ed65a4196524568e6ee56487188ccdd5bbb76ebed3251c66354bd8c09d86f53133b9de802d222da4f84c632b31b6f7d1f9dd04efbf017a86d5e26aa106821344d0c7b7525f0bb25a69b52176a863e63558a020e755643b4acba6cff2a37b9c02e6310b70d6088572ad97b465caedbe31c088dc986c89ea232aba1750484ee790056f0ce0b4b378bf5690154b5c3c55aa21a62f
abbrev p1072_68 : ℕ := 0x10ff2612155355d72f0fc3933f9bbc6874969693b34a4c635a321828ffebea902b3933528d4408aba5cc02953f8e938e3e1ce3d472a259ad198854495256f9949201b8267489d7809981cc87ba68a072ff1effd0ada8a440ea8073acf401327875caf767892644cc05e3dd10c04ebcf1e5bab48053efb055263c14ca8d0bcbb76bf579ecb5b94cbceefd4165f711ee97791b35b6020c9fac6dc1d8cfeb2680c563afdb33535e1ad149b71019b151464137cfc76c25303486bdbb54ab4a8fd9
abbrev p1072_69 : ℕ := 0xfe1eed38baea40a9f17bba48c06a4b8cb451391160e3aac5653da4c8a41027f93a279145cfba8ac0096f12f3166e8cab1414c251ca4cfad93631632da0604f6c3a2dba6de4c0a99fd657905ad7077ef7f56772e9a59c9ca7cbf5a1bf002f4e38117b0d4cb04d927b2447b53a6fd02fb83908ba2ab3dd1fc5f76a578086134bb24d82dcc6ff26a65d5a5a7cc2df79c2bd50c698d80ed464589d6c25dc81952065e13c453cf273a23e830dd61bf19565bb7a6dcdd450947f2f
abbrev p1072_70 : ℕ := 0x47b21c58a790108d0cde1a3f7af35a1ebd5474ae52d85f4bd4324297c1aaa0e0ec787d5801e5fc30f5dc1e98deb9721074d363ee0680dbbd0da1ce772a88255c5b51fd16936a3bc6d27f307358d840e1b1c06f6aef3599fb7fc2642863e9eda46295cb99417678aa4205ab2074212fa931958ba92075f09a36fe33587a3a3f2cf97a291b89affe09c64a565302c3f490a233b9a174cfb787aca3ebcef8b668694aee906af718c747b2d1b82973a58f98998b56ce11559
abbrev p1072_71 : ℕ := 0x146698fe992d7d8f1fba4aed1c41308d3fd03fb88fa13863336860a17b9d75fcbb6947a22a36a521da30bbb3a3a5e16b4739d3c798ddcf64f56099fda31f2462aaaa54543553135536279d551bf8ad04a9f73b5919c58a00fcfcfcb3e710b439f672508cfc11f2f4959e41427d4f897ac772ff0cc6936f2cff52145a4591cfcbdd449458ea1072b54c97710b937949f7f7f4b5533084137987c1325ef93ee31827c971f3dd46b4b16f6801311a731cccbebe7
abbrev p1072_72 : ℕ := 0x340854e59df915fdc23749b1dbd65c5c14cf831ed7736c74a626b938f197a948ccb36d3995c10603120679043524ff64947d0126d7b3d07952c8f70fde0a7130682a59e5b842d8842ff4c64115ce77a555cbd53cc10c056b69b9d54d27583846da8d2363515412a6dd8f03dcff1d3850c59408044d056d41723ca2c64214ca8eb05c72410f9f551dc2988b695af7aaf60af3482cc61c8c59fc7d595d7622716325454fe62bc413e69a832bb82f6bbff
abbrev p1072_73 : ℕ := 0xdf8c59a546004d4bcb16f40c6a9327a43f3a6bfe1c741346f57905b03590626d07e0ce1d910d285cf11ae7109115a3a391fdab76c80b492907917d06fb714d3d64a237bf28286bbf26d900745dd269af5707f9c502a6e8a228866fa56577a206bab50cd875e0e580ad4a5a53299e0f697fca10ef6d014cba5672ce88f79096d97e0b769386b2170d38db19cb64187c1b763890f5ab694264bb9a2ea5fccd909469ffa45a71ac8a0c857d5455d1f
abbrev p1072_74 : ℕ := 0x1e0e916e6c5eb230e9d3c22864613b1c8993afdd536c1c683236fe9d11f54b9ecb47198fcea991424723e2d50d0daa705878284399d2308f327f1fde84c3f091ef69b5bf594c6d247516b911cc13af8de4fa9e5b06cf736a8df97bba3f47b8c82bdf2aa511e3b369d0a01caae8d050f426cf0eef9a21e225c2572df580e35d5a793bc8b334bf5b7170762bd6719e6a74f3698a171cae40713239b39ed60c8c03a0e05a4def095cda8b6b8dc735
abbrev p1072_75 : ℕ := 0x31795b8e45ef2e585158f4d8d02d563845352aa82f73c1d6abc883eb5c3ae4da31e6dea91b3a26f74b878661c06bacda54c8957343c6eee938fe76633dd2505f0dafe243c3d20598c8b3d5725a76e20b0d761f7c918a2bf90bc67768b49f9201eed0155a139a7508c75ac6883e8641e004388a6b267b8d07f68318836dc68571fa4c1adac1507ecc2396852201fbf833ba4f25b85906f35fc2684965ad16b8c13ad9c1daa4268765f89e59
abbrev p1072_76 : ℕ := 0x47653c45332bc61729d85addbb259975fedc7fa8fbfd3b02af5edb3f95f0ce0629b7d46c7daf23707a02a70dace48175ae4fc6e202a7326f8b30117be6794999689302f0e78ebf9b3d85edaeea1786fe386808591da35cc8ae5a6c64e2575610fab277749bd5af7ce8906f967003fcae6e59cf032d72815564075c7a3b3a8af908097bff57d42557f1dfe0c035802e3ef72a742a9e3bb1e793b10cc2e38bcb58f22668eb4d
abbrev p1072_77 : ℕ := 0xabaaf85a79dea09724e089caa7ee9afcc7110d2567c62713950de45e621960823638c10f00778f7d4f663a87ce89a6a67f75375880cb8c3495c5d5f98bbb41e2a19ad62802d2164fab9733f2a525a88db8e5080604fbb4e3fe2092dbfc87e97063575309960ff66f40a2f6dfb7603af0ebee3d684f5d2d326de79f12d788db97a86ae8c02bea5884b59eb85e5c6816643523c3828afcc753310442fb95b7edac96a5
abbrev p1072_78 : ℕ := 0x193eec1b251ece3313d0322f154dd5dc8729056501ddedaca76d91afe7197be8dab4f37d4b373a58f047d7a7274bc9eb595348edffc7d09025d0998eedd2a579f45ec771f59d7c321774efaf599b252f7b34512386d82d0486aeb88829b3c9fd309a31ad90482dc7c3dfd6f9dec411cc8c9e4882832bccc9d75957855b412eb8762dfd14ac77954388c66573809ec4282a6096ebbc944bdc9d4227831e87
abbrev p1072_79 : ℕ := 0x3ea171aae2fbdfcc77c5c14efadc274c0d1a477fcf9b483731277ac447fd0e1167f1a443569ca1dac34fe8050c104cb1cfe16624123b33eca3d93f4bf9d6fb1a8ab8bc03754f3c19c7c0fbe38b1ff6baa0a294a5bf7fc575def250841f93829a139675fe0dc90cf7964f0fae0925b605d3ee654c418335e8c5ad07997376ee62add8c4efd36e64413221cc25c0e90d37502f838530c638e97cf
abbrev p1072_80 : ℕ := 0x29e7856fb5942530bb122df7b20533faff3f06c45fcabce25cfc6af3b193d2d59365a5ad8ed3099879e1dbeb5e3c271c1f4cbe6676d13de2b9019a40d06c44d17ca5debaa23c3edf4cafbe30564dac4737159a274d7c4e50eb053a109d413f2f3c9ef7d8811992e005777c4c9ae79bf44c08a63a9638340cd565dfa1a13fe0327ebe178d564e66c4602134cc858b1495f3fba70a46feb
abbrev p1072_81 : ℕ := 0x26239d555a692792982153aebf88802467367bc7ff2f567e5f23e5b44751603088c5028ee72c7b622736c94845ab5e10c39cee39b0c76da5926ebf4a41b3bfece000907776f3e6a7d6d0a188c5909208c557914c4aab2ed37985f2b734fb3d86964687c163abb396b15ca7a5d1e85d2591de29e6e01c164b716b80ca11d10028b79c278b9bd7647f422dccd49c8d91773bf7fb8a9
abbrev p1072_82 : ℕ := 0x2f09f6011a6f604d6b565439a756cbd59e5355ab1c5c2d948afd3a36799107aaa00baefe617be981dff0199c4387a92cd580fdb7e0434006274e8a3d2e31b7bd98cc19f0c3aeaa4ac47ad014a4b2711061eb6e1c80868b427024e7adb9ba11ff63098c0a40aaac0491431e169e2994310a602b7b10cbbff9188668e6a24769cd300f7d106483de970b720860bf8989
abbrev p1072_83 : ℕ := 0x82e410b5282ac93078972d25fe292c0fa24c0fc5df9c524f6c7dd9a2b6722b98002082c3d79b94e3d34e3100bbe8cb9e25937415ea78591c40da8bcba1ee84d7ebf526ca798cfb3bfa0bc261eb18bcc3506bb4472673b948e1cb95c77f201796999bdbb5f2afb9fcc873b5f2f520e205f06409c613c7015f6df79b7a5ea7508af19d604e5cc8030badb8c7173f67
abbrev p1072_84 : ℕ := 0x84220ae880e2008deae517ca5adda034be6a1e1426585b7435022ebe527db53f86162e0448f1632cb0c178948ee431c929f01355c0b963fc5a2af2d59ee6baef2bf3cc8eed782a98698efa87ec2ad4284dfdb79c50d8b3bf2e6377f35f0f3da7d2cbc8e9cbf633b20be46d0124324726ea69978e1425fa70179665324cc882f9d78b74e1c9f0b
abbrev p1072_85 : ℕ := 0x221ddb0f1d0b38e9eeabfb99d2b9470bd020b7f1891ecf7ca68e343885d0a965a072d2fdf2e74f179d27d79a9f327657e04899bd6ab35332ff197f024524afed4847c3a922ac21acfe813b977dcec02e98ab3e666d38ef9442e20038121db1e3497d852727f296374dac86eaded5debfc11aaa7b27a8bc263c01b8b96ce54a48052fa9
abbrev p1072_86 : ℕ := 0x589e461c30f75847c6acee88697dcc2eba594d7f8e7c0c3d1276c3a1ff349664b996f529abe64784e783e6cb21b9faf9ccd73ae8aa9b7422ff1f0e46ca96535ccf9d88dcc50f83e0c62d3db9785dae129a6c0fafc9be0950d6e04b54b39761e8e5498c9b83821c0e710856fb2f827fe415e7c3da70e4d75a52beaf39c51
abbrev p1072_87 : ℕ := 0x461ad159f3f01f790fd561285f7dcbad04953d1ad10204cb7fa4e5116782fdb5d9ab93bb4fff75802579a9fdacece2112433dd82116baacbb86c78c7a833b93554ab4053a749f21fd485c0c6acab8c7a61fa2b5e838c4b2d251cbe97704e1716d93884e1df519598902bd751c754f6b90770e199c097d
abbrev p1072_88 : ℕ := 0x2fc4a548c8220e6b15d26a44a75fe685907d8bd06e7a478d5cc453c258c0f0a32b48ba438077dd60047a483930f62e569087ae1c9d47c6d5e8ad0dd1b01f51d716d256d202fa27e640f6b2f981acef6941610c2c462f81850a14fa3ee365aff2bb2891e69fd5dad8fc8a91af5294af7c7b0d26f
abbrev p1072_89 : ℕ := 0x10a33a9d01c9af571ac1cc8b8c2594e7d0cd56a96c7cc9db8e066222f3601c1600727edf6f4543b361578579f8ac1f76f77a24431663892c33c91d46d0b7b3e4ff36a46a47c945e3811c557f842c592af21bc69d921c0d9f9a50396265a889f222c42bbba80453929c193446a179ffa7d4653
abbrev p1072_90 : ℕ := 0x11307d9656f5bbb8108df2ead487899b326d4411d74e713019d7206c305c9017aa321482a13986a4f7fa00c88ec607d1e963f3e3979728cbfbb41dc4c2900b8f5d4fb1c9a39ec77fadc89ca32cdfee2c28334586b95b15a93f9a448bd953c99208dffa09e6cd933307fd5c539b7dd
abbrev p1072_91 : ℕ := 0xa5b553684aa6c47693691b9cd069559cf42a6f473e3298edbe18d8bc74449e678528ce0c1e7ef8a9a08e449a98812d63c804a2966180610a93c47eea546405c8ca8e11461304035f8493a947878a6df90e0ffbfb1abe644a7d43fc41a987d856ca70c5633bd3859759d18f
abbrev p1072_92 : ℕ := 0x3bb1b99c8463b85a070570ce6921989b0a3c6dee82de100d4f27b7dc42cd06d5f2a62eba9bba808027b0eff315351a7d1c20033d66febcacb5a2aff9e61119aa6f57136ee6d50b5de957076472a2165cf4d92ff544705bcc3674891c14906e710b5edeef0c8019f5f
abbrev p1072_93 : ℕ := 0x48e7e04400376c80eeabaa49e648f7715871f9bcc4351b88f96576f595ce115b7081f77592385e47c0a2aa993a2e69308ed32fd0012f306e57b8d1015ccef355cedc99640f7ff7acfa470bcf56a13946c022c86f905d42d9311008bceed2a53120ae405ff7
abbrev p1072_94 : ℕ := 0x21917077b66e3d02455f9d99bce880aa0ef05584f50b8f70cb3b9c114e2efec87d789e23b75a6a0740c0c46b629da8251766c4398c4979ba5cb34272ac7e56d2a422253dca03b4342c95713eba62479445e0e2f610b90aadade84b43eb34c15738de32f9
abbrev p1072_95 : ℕ := 0x28388539ab328593320931bce7d42e0043597ea42dcc50d65d1238e91d720e5179bec6b37ccedb12eda8b79571e09aabca49cc6955b7e0218b95a74b0b93437b585cf472f88510922230a36ac0119d28561bac24501f1df16a0272a4e4ffcf
abbrev p1072_96 : ℕ := 0x9197a83def8b070e19f789fd5fc81aed6b9fc75a96ce012de910cbe771de516fbcdab547d031985047f6f3786c0af682c8309f73e7d8d422084acdd6b59c4e33752b0b11b51e166e0687383aadc4442ca32a71c98b3923e8841f68b
abbrev p1072_97 : ℕ := 0x33c4c48da387c850b710ac3f23aaa09dcde210562855ba18989bb6e5b3650c0f34f9eecfbf55b59d5f980e8c41297e1dad42ced9c09525e4d62b574bb668613e78a366ceb25b1693f943ccaebb23bcb9257ffa6dc0c3
abbrev p1072_98 : ℕ := 0x614890cec6ec8019c3f2b52fd5f465c8ad94347278a0469d11d92651e78e51d511bdc4848607eba74c0dbda71844679d40db8b983fe9eab9eb7085d866af5fa3fc562b44a5c56fb905c3eb35d36a5c07b7
abbrev p1072_99 : ℕ := 0x806dc2ab1b554a8f928f235d3c2fec9d4377edfc6efb70db532788b6c5ac200b3771df43d53b589aeacb587ae51d7e088e618a66dc5717c6d820b66ff0076b77dbe8f1d67126bd6101989
abbrev p1072_100 : ℕ := 0x1dc7c313e39a0270f900b12cfab075e44d42825502607678cc39355817d8f75959d547bc7174f01cfe1ca09549afd36662eb81866bbab3c57cc14545287381eeac66aefc19
abbrev p1072_101 : ℕ := 0xcd5d564155688ae8db86548211fdd75cd31f7bd014f5973c5f2a30bb94df089a379b0f138674335b4e57f369b6e0c031f40ae6b541716edd035f6f8c8c54ff
abbrev p1072_102 : ℕ := 0x495d696e9de5fa418a97284c1d3cd913e61499efc7c7a4590a757cc47c29d7b0a343d065f61040fbbbd4128bc48a44979ab0ad23584dc8278993
abbrev p1072_103 : ℕ := 0x1f5b534f3f4de7bf2e4b98803bcd294c25e35281f827f71ca8d06f853de7ee3f422a766595f95dd46db38ebb0a39182c4cb96c4e6d7
abbrev p1072_104 : ℕ := 0x382ae3bec2d305ed5e956a4411a0630fa52d93c154daa430bee1631567057feea6dff1fc6f6671e1e458d8a59e26bfaa5
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_0 : PLift (MO239499.linkOKN p1072_0 p1072_1 0x1a3c469aa3a1d582fa3741f7dd7efe8bd4551ffa363a962498db4497b8cac74d4a0d73ca498b021a85b2d2e1967b0a50b941a1d629ee64038908e603b24beb58731d3a1a2dbcc8d608e6c18dabe072e9b501a9d013d22aefc4d2117f9ec0f201f2867caaec9454a0134ea98158d1d026094998815a6101b1336af7b1815c245e0b11264aca50bde5441dea3d9f5437bc7ea57b40647c89d93bf86f211b8073899ef6dcf1c769a1d945dea06af1b911495e0dee03dc8d6df76cffc7d5d77f01d00cfb8e91bd922dd4d255ec62b3a26e25ce9599abda4246a2a938d04758c19d15197822724a994aa085d0bcd7174766c0cb20b9927b5ece71788196efda1059f1e5e08dcfb4c2f483ae271fb3145003d85c160f081c67a9084eb59faa57a3ca176a2c9d8fa7df78612346ca6592191d06b3ecf42ea18dffe0fb1adde7ae2e41fcb3996ffff016326dcc2f394d39dd72b2a436ac23eee35b13a6dba2906aa9256be53b0eecb94fc8168defa5fb7f82c4b8a62efe176ab3a2f73d5bfbbecf46e88150bf35f8f6a583f1f29d31dbeea0362e2fc2b12c7c199d250a9e741dc0d646fd22c84e0e719d8c5dfe70ee4ffb6b0e9db369ed11fa552a01f863ae30c7 0x230514e95b50d28b974649d7482cac8ba1d8846675a33635336470b1f6fb784ba0cb44ef34d48c4a5eabb3c2b4eeb3b45379ad80d9302a6c3b4d6a09f12e4459e1806c3509be7332375880c97d238081a17815d322e842f452024d214fd9dc46831a0006cd544dec6fec843b3c38a2b2ea13105f405f4d6e7b958beb2180ec6a10b7cc1551a239e63f17aa2ffb32f33c255966972134079af612a50f0746cdd5ae47655a274d7b29bf7cb2532e559d612709323cdad6dec729d92794a1feadb339f94ad426a38db2fd36ec61e20c850713c97747262249b93ed6a177f447359289ae205cf8d0a5878d22fd76f0e739e75a19925685f99182fdf002bcf2458e74288aead35b2350bd309b6805e0557e70e77bb206f792c97d939e732d2a5c178ed1fb576e9866a8bcf6d9d06559d4a0b7931b835ea2133a6204d7190de9e8b0d6ec81d8da37b2124938c2524578497921ee0f95bf93568989f695060f813ad33276c8a3140169933df45fc193cc07e91a5aaef59b88eb3c798fb049acd066827983828eeb351603b2eafc9f227b8ee898a010c926be64ff7354969d4e17f77c52f429e69340a0a3f83a4f2dc2bec07700230599f2626cc34dc6d483c16c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_1 : PLift (MO239499.linkOKN p1072_1 p1072_2 0x2c9a648072725cf08653fd10307fb69739d6794fb53c81fd5976c2f62e9598084de90d7d8dc63a50ffe8c03b914edbdbafd51e4029dac74774f5bfb24f2eeac0ddd6924a4a25a8ad96422cc1e4a6eb0a229c012f6685223150f44e03e0330f69bd06481ae6159864c0172e9de5b3b280aaeb2a9c2fd80a19c1e5008416aef3f3575c75bf9b0f9eac88596927ece9e8d6c76336b343a08c6fa4503ce0614384bf0d5f0f6ac2f7f29cb20fff3eebed587fdb9a1030d69016cd6b2d3a0ebf204c493ed1ef921b1321072a399de60dca4c6f191020e197248d7ff8f5592a75bd16abb5a0e8de2146b91a833efbdae359099c26bb249ac47afc37da8b166ad765b50320a8649fe47fa332a4cd704af427f483b69b6246b33f6a2e40f7869b20aa6617cb9f3054dd57cd28db248ad8688c3cfa9c30b5d5874b519256c93b5f048486f81758dd79d27ff81f338c901f72acf66e179d0cccddac9a97bfad3d6d6fd993b7bc965bf161816f178ad456429b974c13b179d97d1d60bd78b98993ff27fdaac8d55e50680cdc7fa31ea57705e5e23a05e1c7c1a3c5439c73830942950631470dd8d9782af0947b2ebc0bc31ee55991ad1020d078d80a49c392aa 0x3ef8fe87719e85b5029301d62537944e603f8c7be93be4a2685d473877a73f97d393642dcf75549a5aaf2e0bf33ccfa96e9cb0357899ae8f2e5472c818d5fd46f0bb07b00877e6288180f98ee9ec4b8d4bc0cb91c13ecc3419a5b769e852f5b4265c7c490a62069ec6222db870209dad83f96202fcd6b6ce3578473a2ca2d03a0c7b6712d4fcedd494abc96140636a38f6757c53650dbfb10d0c25a5515cb134e453771d65bcab20031b1d2f611d544f3025b66319258a6d196a7788cd22351b8f0b3425c7802d3989e1df31ec829f1bdb55602764c4276227de4abf427ca32df40212203d18ac46bf10cb6e2a7bf85b2271ba644830634b455542556d031baade080d593ec4f9fd8f1c803dedfb270a470aa4c5e6e119c39c69b9f0fc35e39e13c9fee9f0469f1499a9aeb30d4af3477fe89f82326d0423d115ad7ac6f8b4fc443d760394169dbc426d229c88a4c2603d28f9abac16cd8ab234e823d4ab1328e20e33dc6bc97d20274d91fb476e9a374a0815c93569273949fa30b205206011e93c8d28b4e917721c6826bd28f351b1facd025e39719bc69f42aedca0c8c2ba9fb800b57bb6273d4125a76a3d1d4d31ae14789c2ec25ab44fb8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_2 : PLift (MO239499.linkOKN p1072_2 p1072_3 0x59d9de610311c0cd5246a92f995716075fee748d8acb270ef64c493527949af719a3808120e87b4245bb73b44125022db4261abd34808507439387db57a1948eaf0a1eea84bb19b19b0506c6fa68866c269e0c094bfa77bebc1f9d31df6b8fdd610404dc9e21ca76b0af3eb07c3db63f1fde182bc140975850bc51df3a8540be5d7f24829ba842d3b356dcc02687349d0c36c5a0449176bb9835c881f5d781e0e9850579221f637125594af05e0446858e2ee80a2e0b702214e479e72b3843c76491fa64bfa6dc6c707b3a5084c3b6c5662c1e16265d5162a6230f574da8d2287b66c545144d3cabfcc4cf0909a608352b29cc09c2c81c361fde0753042049159bb8d2518f6d4256ee9c1b9b8846aaab18c5e2e5aa839cd28c621fee6edfe7c90fe860734082230038ab81d2587edaef7c91c61a408140cf1e4ef3a32e9ac0e30bd31a57b1a3b859c5cbc3b080fda0c87d5c886ab7316cc0149e85eb921bd46393c20df815350ed4a559d94c2ea5e9e72cd2870d20a7b11f666e580b397d166ce79307f7f44db54b2d5d776f62c9594699156c6c41a6f87d9e810da8111a6a25b7ddabcf1ac90f9df091 0x65e8bb4853e57cb00bae5b0529537d8d3fc9cd59e5d8564f8c9535fa07932cb76cfa17b4ff4d553acdfdab177c1f846f791a6ef778907251ce05d4c69e129d43b8e7eefd1cdf62e6803758ee34a718aacfd977a297af58a309c32fcfbb60b141e1a60666c32d4d09bb906aa5ec0890529f191dbea19acf429af25927e91cd8aa56d9e280592801d524e8717aec18fe790ced05426f1d96aa12c078b0c4f42df99cd97ead1cf45d63fe6b91305769ffd0f1c0612d991ef837d0e08afa0818d2b3e581ea2cf650688f2504ad6394b72102abdac795a836374824cef08c4ccfb9a56804cfe02ad89b8d02877651bd8d68c68af50ae1cbfb7e45b5d88192906bf491f9159de1dc59e978e62f7c7fa00299a99a207b0d40e3e8d2921226f7befc90cbd29c87349a620d4a06168e8f1cf78b53c34053a6c5b64099be82b24e08e033cf78e81e70a4111a2d0df1c512abe6193dde918727a7ff884f56fd3eb4064d28c54dc90f9b6ef80fefc898894f3b3a067b33eccd4ae1f385857a8283d3aa43278b0b02abd9cfa9defd42951fa64b5229542361a3392a5ac0ebf8c98e964ec77b669e37d4c49e0c879b766d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_3 : PLift (MO239499.linkOKN p1072_3 p1072_4 0x349d87909238aaa8ba8e125e467b1ad6f179835e5d905323f95b538179bc51aba7518f107e06a4e64fe7acd33c6ddf10b167ff1c13a16b4a98696a9ba994f2c9d5fac8e1433147ca2f73f7e31fb4beef41eb0bafc80dff19f1cc8f49901d40f730a7a52aaf4d3adfcbb7c67fd41c1b2d826bd057cc93fdf38b4a914255a3675378fd2134559611f1b58d1ba0a5fb27faea902731e9c1c3ceee6ff1b06069fb86d05120202b49e38b5087c579ebaeed3f796e3346aa78a65e0740fb2e37f906a47b42b55d6f3d991df188d134e585009c73a2a40f56bb962b95aa560d83fa7be0908c7ed8673628be482b6c8c352ce9ed64c9bca34a39053452f5c107f98242189751ab163929d5723d8f0625da099c086d4549e146cb7635288300754c6870737ad2cda7ba4fd17b88f2e338e64dca7407b9ca464fe84cb6d804b5c2924d6aecaf155fdef23ba10b5bf3bd1678f48048ef636d127c91a98283ebd86adee45e575e74df60acff6f785fe6da9558b8108688cc9af0d0f19120cd17c39a8542eb4a15c5cdd735a1635a53e5e2a8e0fda84eb65288bb51d2899e2ce069c2719c8f636ba637862fcb5b8530d 0x402f39a0daecd9bd73f4cfc0467a264a0356589563da3b879124963ccbd0b5f6f00bc33687399ea29034bdae66dcd7e182d018ca2c1871fd34b70bc853824861df9c0a01f2d64f09878ee45dc164f3097887373048cbeba0bfa932aa780418de098af4e590ae6e55a4e2b83e51c07f2339aa1d3bbd6a770970578afceda9746bb0f447282b25af8d6603d29ae6f09d332d94f7435933aa4987fe9a48dc7a2bcc55a80d4b1609a9614e20042a2e183a298905197c9581b85561a9dd38a25d8d0c9433ad95704e992dc27211d6cf8139f4c527cbfa30dff1522098092be24d8bf562ab9de691a4516b01d833f4253a7e9a1f4070e2dd7905b0526896d7ad60c40b515c7e6522803df0896f8e2bd7bfd8774ce2cd3c8d5cb0238a3dd5fb7b8fe2f2f01de0643b8631f2580f167a55cccf7cf86f58782820b5fd9d715d920ce39f6a93991f38ca17dd4711a2a440d645ff5c077a03813099c3be47acf6e82fdbf6fe87c815212dc1a38f1e65bc660c5358f94ebc97ae9599758dafbb4450786a6180546ea2392e543086fb9702e3be31e56a24d784d2f4b5f70e129547d304b98c66154eadcfe6eeb174599 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_4 : PLift (MO239499.linkOKN p1072_4 p1072_5 0x252452e414ab4ba34230a29b0986c230c49f36bd12a9ad08681447236e6cc80cde13293b8b1d8014e2fcd878dd6f8ffa34945c0aedb59f15f0fa03062614d7b3dfbf364ce80a96acae8f2d009fc39f68614f8915657b7a4f6b071cf749f1c4d7555c503004fc18004843c328e5fb33d39a60dfeb213a1b9c4a3b67950f2af7bb766f14158f9e1798a231388f74d94ed6c5a3d6339aa12114991fc6d212004aafd36c008d23ca09fea6ed3e5965ce0510e01ef1626663ae8fa98fb5520497353a1623b0b813e64eb1b36d999065fd51340f5aa8e24e12532d7d4ed6c44b2f5f1f425f3b5eeb0af6e484d63a62b666ee0a4b22d29a6cac4da344d4a2794cd659112bfe07c29f11d7f1de15a7cc4e19aaedd6d85842f71a94011cf834fe293e1da8042972576ff7ce7062af0a7902ab0d81fed10191ea3ba868c7eda7a0ab4ff5ff4f723cce0f8e4c444e4d5c725d6eaa191b3303175a7e3237aba303315b81a08400f54412eb4c8659aa6e026ac0dc465d996551ea8b61e2c136a649860b8fa066ae79be8c2756ff65475b582810d99fa99e2f9f5a0fb2df25ce3122e844caf 0x13fb73346725f95000bf762a05add54d08d9f7408816be84f833751dd22b13dcffb56e8f46e7fe81fe57a44177f4136f5fbfd31a5f13155238baab29586ada71968ca0bd682983886c3512ac31820eb213b004a213f4cffe8f428b34ef5a426dc68b6a334a998bbe106c13e15b32fc591f0c21c73ef053ea3ceb1dcfdd5a0d9bf270fbb26d7cb6244fefd846ae78078e6ac1dc48eafb9788bcd86ad036ec912b9f30be081cfb49aeb301a5c928a9502e6e41682f1bcb9ddff988368c8940b8e740aa8cee40c26a572bc54ced14a27ad020985983ce48b205fa26b7632f5bac97d42d60302b1337b933048cf510c4e54a7fa7c78a6540fefdc62a0d95230e8419e591c35c4a62e60949075ce553f583042d428c5c750957bb0f6e129b2a0d1298474a62c4fafce5df149c9106f769e446609760a621483a4d65986f159e84ba642c64985d7947dff2330db63c9039abdfaf069fae890e8f421e7838089ec06a2a2fa967bdd9fd4e053dd4f99274515b1cef964f3185cb34f538e96f13521ed918c2bb951811421211e5e3646e3aa099a62e09282aad0e818efef8f66b2cd80 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_5 : PLift (MO239499.linkOKN p1072_5 p1072_6 0x1a982e552d76c8155390e477166c6fd6f6f199cf2a50afbf252236835fc27047fb83f5fce488e36d57206eb225e57f4f844bce8719d8717d5f8b4241f8bc6a03d9e709dae308a7545eb7c0a3b9f5e558db037cf848e3ecf858039f90a5fd9dc853fc723b679da22ae023dacdda15962c6f4c2f28257cbfdc1a4c011a873a3da46146e78be0e3af5db13944cd85d9b20835f4a945c6c71913e5e9c528706970ffcadf2b599ddfd5f160164600692659674e1dc73abf718ddf8322c97bc3227c7eced2619d2855a6c21001de4f5c657f39b571d52a666d2175ab6f9bd0a100c2fbbb889e0815f6dd9b3a0b9bd63966d0e4a483338bc64250e129d2399e2ca151d64e486f91afaeb45e7229b2a326573d9b2de1fcac0621b171956bfae071c0fee5d3633c64dd603581d3ec359cb8da21ff3067333b9ebfe7100702102f90ff30d8276dbf050bbcc957f1b7ff56492c3413dc5c6643e7fb94904a2a989ffbab000784f2ed534d2b0a9fbc6d6baf0e0166f1f627a6ebce93c97a937d7f607321a4bcd7480c1802eb199fef1ee3b0e2b66be43456420459406ef7a20f9321dac7 0x7d5c7751e4e6989ecc0e0538faa22c36fa9e0eaa81022ca9cc0fb201dcf9185717068452deb4aecd08dc4bc3ac5828707ed09709c9ae6c172f84adcb53495edc83abb4e187ca83975257dfa83e97432c6e220d2f7b798f094f0c714ca050e61aa2a4d75632f0345f617fb0f7037cbc33b7fc29130fa6ce8b4eb47e6ae59e8f9f52a6320b2ea6b62c81cff3682ea2d7b8feb169de239b0f5195da78f70c782ef0b552429b6b9d99c66dc20f28c0645eb2ef57cb4606654a2c437fbabfe6a0c3c284b60d91e1796263bf02682f0377400c3b85606ab6ab537e5c777e23a49b89efdd107ef932a7801592255a9f771ab834e2369acbfe7a37196f01313f11666c7af11590422e8f68a86b5a1de9c7fd9fffa1472b8c099953a4706f2d2021067c96287eecbbf768bf4926fcd676dad7744ed9b2df7c1b06eefb817a3a75d9dc6e355e4f23d5525fd59471293bc014725aecf9138457fb5c306f783a68ace67563eb227a031893b85652c82de2af6139b1d162ddf7c80ef223eddc8568795687b9bb1c60d227c53596146d458732f2656daa4a7a914ac4b165d5b6383cb9fa30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_6 : PLift (MO239499.linkOKN p1072_6 p1072_7 0xba1eb7e41ac7704027d8f1a463028818508c91a3590a32329948000dc18e4a0d0d6f2e1ba246376575a107ea8609848071882e2bf7da43d5036e2507a6a4a54ebef5efef1ce7219436b33d56e6050f9e9fe8d85cbb02d75f3ce10404d9366b041c6899ac5e1b30d7371fcb059942bd8b82bbca05ca71bb429e78b33de234b87d659268bcd0cda70608b70bac781d21322de4b6a446bc03464c18f7278ea9f9a5d3ac8a13e3ce1e3412bb6313e0d8a16280ffe7d12e545a194c03157295f0f015eba57a3377bfc5f4cb8c3a4f6e44d5bf552895a04d349967c4e42ab2f08dcb3d87b216e05599bddac32bfa7c4a2d15bb3a2511548d8893100a7823b2c07498242a6d37c4cdc7cd65c365a3e4f9346921942542745eaad726335878425f8d606b2ecc32c0c8913d9c428a7ebe50ff6eaa3efea4a15c50b532b3345cbd2738f3e466adf9abb2f812863ab4e3148730d4d6ce347c9b3ed8ff56f26fcbd191b25f3bbdbdacb3ca3464484f640baf23747d81530890905397f17177d141f3a6ea1efad27e798a30f5bf472474c0c489455a79c22e870cd0f8469e 0x17fd3d9b59fcd39a7012ff36ed36339d3a320d73dfe81744c5a00dbb46e3d0d4881e01b8e92134ac9c3513c35693f4e35d52619aa2d1fe70477c4b99263b27d0e94998b94a5111ba3a2c0db0f7079edd1768ca9b5ac1d07d48111e93e6fd69c5367a4efbbce00dcffe52d13c80e70b2ba6e3301841734378e306d1bd2ee706a49b56769b0e32e40154444b1c56ec1d04c5178d42c67a5dce631047a7553d5859649876a56c2c15161858d32aca710a606e3c07a3d4e01d20128f8e8509f399ad3d3d61ba1d29e0419acdd0732d44c274a396d2d8281fc0a82b2ebe32ac3e480e3eef1854714922259d9cc93164218151688dbc2a67ff50eafb46f2656a19ca3edd4b36a3bc2187e2d6a09a15b67052c0e2639b61995d51223c8f07e450e280614dfd170fd20d5ad87bc7e10045bfd36777f6c3a348ee57527faa1d0f1c17fe1c8265bbb3e07a095a8014ec887a036183577e8d562eb57ad2f75aa5ad21a6e81770f35a1a335182b43ca3eb5c099c8280980e2aec58cba7ef2d0ee5c3b2e9d160a2912c192aee7a03bfbc80431318da4d5f190589f5e6b1cb9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_7 : PLift (MO239499.linkOKN p1072_7 p1072_8 0x4cfd82e37ead287a5f5da20fc6eaf88e6cafce5e7afad1e38614a21f8e02e7af74ae17f736ae4ffacd498096aacf30b20a1fc2ebbe17f166b02d36802f293d3e5b32a31ea4083523e0b935393fceef4d681b231d77bb37b05048630729b844310a105f0457f66204ad8892d599fa4392ba9a4e569a82618bcfc4fe49e183f2321e06e9f50ef81c327ad8fae91781a7b5119fbea545e7b0e1606b063fb208c8549aef9e100eab39f92a7d64e6c70126c3abf30946ef4b4b3681e61abc8771b63c44e9efe7a63f8cb80d402911c38b0ec284ef180c375325620c4013332272057f095825fe8d05c9096aaf79ab0e7ae68860bc4ea2c2b62f31c2432489fc151da83ae3c3837a90957f27f8c995eb1e2452bd269a3d0a77f0f4e71953d52fde180c2d880b468817f4f40fac199b82f78bed0a126fc78d12b9aca97cc6ec1e0425df58883e02f98130e89f8f1677569c419b13164baa41817ce26ab16eb5a5fc18f3eb01d091a5b9b2239ce5f479039f2344b2c6fed966087a8fa753ef23ce301bef4bac77eb5fc9db058e33d5627ba6e88365a96187c4 0xcfe0bf4fe5d92985e9c9ec404dcf996d779856193a5edeac5fcd51895243ddf12ca7de3ed73abe2a306448c214ad77b4e5afe45ec7d04e18a34787ff6ade0e1a6b6014be9cca629d97af450c9d8041e18a6cde8cae02d4eebdfc83fe7ca158d2d164e4d4af719031764ff68d0ded08c5cfda73f9f3fcf7e54ceb0d21083244edcfbce6bd8435f4eeea8c5bba640bfdeb24a46416d9910c8a2eea037844206c6d3a1fc475a3996274f196ca8b8928f83bc342f335ca95220b7c87186d592d1d37295dddf30a68012dbef8142ef0e4f590a4cf1556d3746072f8ffeb4d62e6ea31ba5445d8b7f9e3313b4d6457a4545f4ad27991e1192b32840d32228fe21a07f4e9c0dae74e6504a7eaea6c9ac4a794d8d3dcd07eba374216dc636c75a3d8d723caf93293aede49e9fa82d21390120d6581eed85679a0f7d555c4f74810cb434c20429da85e4797ad5515e7111fa39595ba9b099231e99dd097157aef68aa6c2e3aba746ccda22e47c709ae65a56d0e3e6791224dd8609cfdbdc50d4ca7c225a47294198814024c4916f45d7b3666f9b3228d02b3cbe = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_8 : PLift (MO239499.linkOKN p1072_8 p1072_9 0xd7f8d1fff62fe72ce3d13ea7c92c277b007346751a1c6b2c68a5a4b76313cf3184b24e863b766af74e1a35a02f754ee53a2cacaf4fb71e6326d4f6c80739977b798751cc120e8bc84eb65e92856a040963c714005ce9ad47f015953790ed52e0fcd4b933f989478729c42df0384c1912ae1f206b996a91eb7e2fc5c2b5d67a02eccab777d65195235dc93773cbca4c61aa5179e5383cb67e16dc6449f5cfab4970de6da7e43f9a2075b558965bd7a46247cda91cf52d75361207ea27ab1da72593623332e000f7ca15a1ab02f1f4d5126b42a3dfd228fcb94e59af35433c55915d96188d43a81e68391ff7186a2fa7e4d8210969e878c512df9c0e33ee0062f6e62ce7e0c061a8f427ea6bf3336a1a110b9d57e5210028d3838b452461bb2d398cbcfa82288d4ab44316c1388e0ad1ee4c3e9a8c32cc98479cbeae2b5d5b721f2cafd1588b4c993ddaef6fada240099e7f4776afb89df0e378cfa633fb5dea05c18dbb8ca9d46682d39aa3018f893a00d15fe2772c870d1c07bdff519c211ef32057eaf12e35ed13a2a4e0daa63c37744682 0x768d8e2d7d9e18acb9e5b7e791c5b23340a1226f8a6d9cb7aab157fcd419e388bbf6b8e1390d565692b848283b77cdd9da30dff78d129806f32ad4ecd73113be117d6a85c944d713c472c343347c0d85538d96c71badc7d594970c9fdf72e1d81aedbaf16923ef382e34886a651ad7f3c6500ac12fceb39159673082033446c934d69520e7c6c6eceb53e7b297492cae54d074e260d26e455db284362393a59dd34a0dbe5db577db9bdc7df4c0d42e0c31452ee14ff08c4f8d09b3afd5277e800cef768b8c91f5f8edd074da3e468970dba372e609e2ae23bd6f82c89511e673abe486bf2686f6309ecaf1d407f269b09d981cf415e782e7d0d5761b2c6dd1f64ba36fbd148f07d2a38e8f2174c3a75615018d9ed60eaa3a7a5d0e73d62c49570c11a5535175e294a5ad826a27eae1e000bb94e739e108ffdfb22ec69910627cd7bd52cdaa75cd2980d3112ddcdcc9c776322dfa9a5f135e575b3cc42dcf4890dd995b4ac9122e042d24794ffbcc406042026762e8f37220d922d01caa3bb8d5374c7d947ac384fc43f36e158986bb194c1d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_9 : PLift (MO239499.linkOKN p1072_9 p1072_10 0x1efd4c6a6be96e91285b602b1ab75988b63e39d11e17525c74c1650992dab143cf4c5572d938f38e0568e5403413755376244a77878dff4b663d10324be85dcf49af95d8f018a252ae41ccf48cc5802c59ef0d9833993866bf94544ac4d7e70b062564845eba0d353a11778cdcbc6e491e0653a26241e5c0d8006d777b9652baa280253d083f08b2012405d8bb459ca415ea7b47d80cff9a574f204e7140db439d01dd8755080e75aeec4a1ee9b49de9ba3069311afff9a1194c46ca19bee727ecf2f6b02e444955fa11ddeecbbe564c7b44c53a5a947da2af0ba04a147a0d67b28fd817b2d540b26c52c6df76d0ab53784311167c02c57ae201aece420ca5b24eff856b186c6a7bf1d442dc3a72b67e50b4905076d95c20feee603ef539a7e241dde0a509d028a7ee5388eee7e9b725838a441256f57de82737dc0f447148394a1aafe01ba9245432197fc7ee79925e5838bdaea3cb70671e0df88543bbf2879ddd692675d4db50e6eac37264e5e52316e269e926ea0fd410ebe32881e5778f5df9b56e87802b82bd98fd7ae1b93e3b480 0xde755edb6995eaf1797076e98cae00a294887cecb7a9243886c0f88a9be4d460818ece8255bb74596158555692a42a4884b125e00586edeea5193efff33aa0caf9421faabad34f435e7087915dc7ce143dd666d99137dd60618cc63e2a46325d7c9848322690d3ef5535ab3da6a9a4d933e4471b88b845c29e4bc7350272eee01be5fef7f7c39d0c598f3265194818b8324f2f6b1ffc6a9000f2673ae35c2c48d6c1b2c60b50ffca5ebd3caf7f7a10e9026ec7939041926ee4cc642d430d79ac76c2af052ec7a0c7029dc70c22b29787bfe6243910c165ff4a7d155035d3a5a2148461fdd243681dd713e0da3797f54dff258e46a503d4f84429a641304923727718d1e571feb2e797afa893ab080054d1085e12d49a5ec191c94fa0b8fd24c488cc96781642ad09418e423f28108153850388cb279fabc5e2d1d8177233edb2fd12381c8543cbae6b3765e0b1c3f770ecd43c9b6f6343b118a927163619a744ab52af130aec5d01df705689393987ff2c23df3e2fb9f2879190e37f981a0f188bcb4a474e5f7fee247417fa23b0635475 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_10 : PLift (MO239499.linkOKN p1072_10 p1072_11 0x21e015522bdc43649c6172c7d1edd1033a9b1efdbd8c6b7c8380f7c42e8c1e26ac74da385652322f049fda6b9bf9570a7d4a8d286591ca1bbf296290b8151ee4578eecba8d9e17f5e696640d9de0b907eaf1a021af83666ee6669de02dcf815c44831f175904b64e786c929b58dd2d8280427d8b1cfe1ff865660aaa689c8884b37f4d906a4ab0c520038ffb5ae394cc9b006fad5ffcacff5c05c3dbea7dc3c05b6982dafb7357f806b92af21e09928ef0937ba0db7dfda86c2b71f5b8820525135c0ff046e201587d3a772931cf4a8c4d3333930fd370390310b70d5bda9d176c599e529a072bce5ba6ceaedeab2f0f23f07725bf4eb054447866dc23bea29a0b30588c76b3911a441e7554df708eeda2633a262c8631641bc39990cdf5a7803243c032f1d8d305597aa5820f9b92f4841a70a7ecc5e5a6bc33ba7a2a777d0031833f2540b49d09a464992e8a1f5508c36789b91b9d2e0a359980b19ea671ab4c83a31fc057fc8d233183932e59f628598963409b187df1aa6ac79061eb3efbd14c1e9e6d6db5fe8706f3a5d94 0x1a64c0e3dd21a811a3b93fddc4b8dc2a1e39f5f66a28e756465dd121722d96233d4242b63d2d9b2011febaad9d88295e26daf16c972c5fea8dccc122b977f6427266eb57aa98f8a5ac923f986d0a59b117089f8075dc89fae82a59a3138c61614c78f2037022cd70c50e4a162c408b32896b1ecf66569921f9588e0e21f4c57f408769d65a4b45ccc2258fe5d32343cc91ae770cf419e73d95999f6b5834f46e0361ce3fdaba8543a8826ffc4d8c84f21ed14fde563c4a951c3424426f8a43b28a5020b3fbace491f56b7ef91b5d0807b518e70486021d5532ab122a0582301d7d81386e049327de69d736784679d45f33dc5f20bae448e125519ecefa5c38996ae7fa4abb6d6a395fa01062af8f786246b56fb5478cf5abaf51249dc683a5e2394403513b4eba1fc73a822d10b6bf33a20ca06065481587dddd6408fa839225a56ec39490aebc9084d8f762526dd3964123c7aec1c0119a1bd237922d6b88941788e113b07d1efe3f44799f4cb75929ee4569b1ca74ae36b3b1803333a76d06c340fa4034c7f687fdf72922113c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_11 : PLift (MO239499.linkOKN p1072_11 p1072_12 0xb18f18be4bd464663638bf19dd87568065b727c3e332f3bd183e58036c9bb5469500795082d57d225fb548b7684a0c3ee362496ea596b1b536c2d33d7185355037a69901849a0e2aa74c9011f07c280d0efa46de9f5a4aa61485579bb086375eec70f3ba0106013b1e9c10191f69d2c08f96665d5256a0f6d4c212e42cf1231df60c8e556ac57cacbdf99e3b638a1451e9ff84903776250fe82516ff6fd9801a6a43599dee28cb59fb2d6f9d937798fad590f8b3feb25bca4fd0f17c726e3168af5108d02b30c21ce93f9400a9d4699e8a641c7c894058730bbb1bfeb56acbb45a8617bde7d018009cad35c37656b490b44f721d766cfc2a5acacbcff5ab211349313d15fdb9cef37b596fa710a199ec943e1a5e56b2f70a426d4c407188cb41db6f955c49831e1716d458b36b674c67f66898a35c604ed5480a90698021d23659d37c70c0e98da0e00d2ac7da1a1d9599d4ad32b74ed9a1d8544e022dffeab8f99fec4611e1936484ce19a2cfa3756257445b3c4c37f5fb376b6c06ca2e689472d1097e6f34e2e007c19f82b 0x130270778f19c4b71e540488370251a34208cd60dbfb284ae121b8853e90cfebe5b9d7dff03cce9d38f9c9ca1d2e498781741dd6301cea02efe61538d7b94e479685114328f50da0e5e21a0475b9c989d0e63ac75daa2dbf2967e9de1ff8f88515dc8955e0693056b6266aeaf71bdaa584f923f9ecaa7310ce138000174bf48a9df94b78e50b7d09220743dc122bb9098a69795b8dc2eca7208e7c571e9b6fff2da1b5a0566152c2fe08174f27b96683442da177045cc35092207bc3bb8c016463c75da7e88c824dce337e456320d70c2a8fa86382d57c631a9a5ea0c6c8aefd324765850905fa9adb53e26a10f7f1af5c01b0c414f0248e23dcb81c2daab968f123f21d2b848f7ca637411d1c3760bfb0bc9852842ba17448cbdfeedeef1d2980d2e6df55bb566005530f5cfaad38cc7db25538a2c980e0e34169d0d0f11dd6d918601475c4ed3dc1b3a91d4dd57eaf93db887fff587e8823602a189db26cd6d43dcd7c7a9e09f68f192cea22e9ca37df3ba9ce7af744b6022a9a127a748e9dcb153d004d49209c6c8e62c155 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_12 : PLift (MO239499.linkOKN p1072_12 p1072_13 0xe3d52b911f86874f14ff3b230a07a8d412bc376e05eec5dce074f7d2862b8b43c201860573b6530df804a1c04e7b999bb2effa04296ffac5d2fe794777513028e1601c4011ae4f193a2de1648ffab642a9d17ba2a2a56cf015d603cf4c4064601f386ea5630965ed22f0a435cbae4c6ec9d9900efe67a5bc991fc66866b8f112da1c0694a9c9b397450f2595a2367ab237f7352014cf30677b04dfa9b3c40b76b5fd027877f67d1e3af82dd2c5b31a5f82f0512f9ae78f56d43f46739a2c0b3a13d43539edaaf7e9df9081556d9d025cf5349fef663d70b63495d2119c3819283fc3ce4c1dcae3757f965f90e795c51fcaf89522c4767024bf314a457a8f7c09134aede792d847ac3ae7624a9f5463966eccad83117d29f122cb88e34ba747cb88196218de9810f6b84f43cddcd1e95474cbd8f709e93a8343e8088b07ce4ad5a609d13323cb41568ae76a49f54480f0d6becbd4376e16a581ac20ef5e7ed83f9fa7b865f0e85c84e0c1a1b70a828f5b027fe32b4883cd3bd4498f92f1b991dbe8c62334ae6666621765 0x1a2ee86058a8f23ff9e7fae9a2d11a230a7b736e770319393dc7c5bd0b42e9f025b8763dd9e2f9f049fba44bbe5c8847979470b07b796dbf7d92c74143e9b94a6ca613b56dae26ddedbc344d7353b82952b28340155f06c5bd4a2e3a9f3e2033483a523f8aaf139fbe7bbd733ebbbaf56836c70bc8c1e8237c2a0f5d88a05c394d2e227ca5249c7cd8f79f3372bdd9168fe21cede03295ae3301b669ce248b04fe3f6629f291008127deee41d828b19038fb4b0c692baded42f66c4a4faf70bf7af9aeee3519ec68319819cd6376520beca89f033ff533f1793b1da7814904047495594bd61442677bdc4023c553150ed9e6c0cd708d8233818757ea3d53f62b3673c1e9497c4b591b90687b3b36dd4f56ae2996d9251317a332396f00e79c7187bda28fc9671cedb20181d94d9ee49cc740dd62c966618077e7118b00d6185322b77796e3bef94b8a19a47ab6da76be14db996295f1c20ec8e0e018d7150f3f21b0460c7077bccc7a64566eca5ce703a2d70e8b0d412b47cecffb61c690c04c547369cb5288f06ff09b1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_13 : PLift (MO239499.linkOKN p1072_13 p1072_14 0x65ac1b6f83812b054a74b81376883eeb20bd115f5ceba5b29e213615147b852fcf24a60645e50a55448ce18bfa39f908f552e99986f2a3ef28c0846cecf8a681004e2d27c832ea841e336cc6726a0c2859ca7f216a4fd416709eddd8d14df9c75e414ab0ffb063d59f413a7f3f58b0d0e06c46ec30250430ea849a6670cfce297b452461a5432e4edf737ed43e23e4495f4df01f3d6c17a44fa540f9dcf891f961f2faabe71631779590f72891dde3e60b4c8176588c714dbc05bb15a254c4e4372964928eea52c22091c83dc0df1bd72b3b1ace2cf706759095f1eb4930e56712b56428174f2a0d234d45f2b0fa98376e0fdc72e6af7351a041a4f8167a09b4b510f45fd1565fa405d4700851cf1eaf66b1c53a25acc805664d613dd0c5883392a88e35c0e2fc9535fc545345f24a85c126fe41eceb6a4489e2d43d72c5ebe5158d1de16fe59f8c6c506ad89de42f32c50b6a89b2fee1be8383b2cb6f3069111cdfdee465ab6077c5ef68d128975dd9e66ac560b713bda4712d5597b1d1abe1189806984c13c1413 0x2cc6900d685b47e7911df09d3497e088ad658c5eda5674a0a1075d052af10a065f920b75f877547a5ced3fbb99c552d85f68d36f1ec1e63293850f087ca18849ba73113174aab4716be37430328f35deb8308f6e410b81bdc6b92683e722e1c77f8e38106d71c2a9f4863ac41e05da39809fc10ebd4ecd3c150586b50de2b3f3a9b7f054f40fb3a037e86578075fcd564c491c75cb01e06891af24be38e72d5942a5ef26f5150d2057694ee113153e2659bf5be50bfb663c461f8c19ee63b41f0a351918e16b46fc437dff8e760de9bc100695dac825579fda19b81abb1d2130c075f88517ac9494f31a45aca896bce4059ffd593fa23fe0e96b78d88bd1067ec666c68a48fab898658d5b2049bbaf872e307d06f64aa3fa345640fb66fa640aa9155f5857a20b59d31a3f9a3d43d64dab232088d521f3e50cb82fb2187785863ddf883ba21ec9709615531d44022766ecc6d7c34408cefea28676410ea9791af7bde6bcfa9d20ede53bbe00b7c53cee74deced54490bf6c255b26a9693b27db2243315f226134d34 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_14 : PLift (MO239499.linkOKN p1072_14 p1072_15 0x29c2cde54a6c77432c6554e6748bf8bb8b5bdfc3ab7226983fa1acf3082c6877f6c8538a10f4d8af141a62636c622ab6f50349113e376f5aebea529474396c88cfb61785194ab56adbb529875e8ba6e42dfc4ddc322a7c246b395f967da6a6581b0dcc6c300c2710b5c40695f8063755903d3faf26a1eb0dce9b138af95c64f5e1b4bc06dd0ee08015ceb13250914edef434d295076d6e12814e74d031e4de036bf985e2de1b5b7dfd27fc5b4696ee3a1904f428dbb5a6b163e91a3b059d67593266390097640060a69c7c1bd349caf3b6820abf90ad35610692fe37d84fce7cedd40813ff21ef98dfcfc9477fc97d6a6432ee3649cc92965fe953ae02ad09a1417c09514c881d53de4434ff22cdfde916b4ff6ede5138e938f131a5b848d02cace3943ae5489e6f963abe4a0ac6439549ebea1de4cccbd991babddbbed06f0f8e1be9481a62fa35faf0b0ab15d5dd724a1597adc0d7ab1f3c781d4425b83df14de775cab9eef10aa5d9d9432f70fc1f8b444454b65a347e3873743eb8d314eb460a206ef0a9 0x9e3f6743b546d0203f6a0216409f389c39cabae5f0c53a5a0d1bd28cfd5d49cc27a5bf36bfb0b8d3a61ab6fd9b6e2dcbde9e8005de2dc6c73194d0a5c924c3bfbe8fadbf03c4517a6d2bce67a2c35812c24e35d66af5b41e5c5508a32fb28ee536def05ae447889297f870b36b5a5fc2418438bd8905639301bc18cefb9b878a9a7be2772c0608bfccc530e12b2d070399a2325197925e9e163c3fc87ea11e0e5ffc57bfb2b151947bb30592d693ab6b6bb55789d3f2fbd32f1f0a78ff1fe50711b56bffe2560e7e19514bb3c092238f5b864dbcf7695b0b0ffd18c6f30beae30dd5bf90dd1ee8fa926d3c41c0cd8337676e88f77c2adec3e4189bab5cda216953e17f984b18ba004c79377ad9ab1c56902be03758e83f8ef55f5f9e820dd1c1ec43886ff2a98ccfecb7e0ae8cd5baaca45ef4315b16392b4485e3de93116c2464a0079de9a2bdf3ef74b30207c1cb33e9402ff064adce452610a72d1881d6aaf9ef2e70d3c3225dbba338f34afba60161f83f90ec768cbdc4a431a385b14db5220823e89c7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_15 : PLift (MO239499.linkOKN p1072_15 p1072_16 0x2612414c2677f87d4689af75cb9154b874678afa7b388ab54f755d800383ae7807764e3e02047675e2306d2197a37e5881bcdfbf3a706562f297e69795fefb748903abc69348ea841879469dd098a54393a17c73526aedb1b6dce8489278ad4feb317d467d7bcad540ed14d8914a55efc5534d3707d450071c2e4880d71d3f1e4267377b7bb14341237aab7ef8727370986f50ff6f32c55b0c54404ba2716681216df5b8e851eb6879e52a11c45c2beef47f8fc156ebb70643dcbd349072812471e568f736f872a29211007b4a2bcc943f0c476335c2f5e2f63062dd4a13fcace282a4745c3498aa2964c7d43555aa4c0b09d6e4afac1762c9563e7a4e2685cbc61c67114ebabe2e0ad1b0faa487de6bd3aad08129ed0e0184d4224e8f5dfc1b0aafc0b85e631d63185f71726b73cd953d80bdf259d2e22592ab82099d5b9f9d59c1092d7d70c0bde423d21497c084936f958813c43f2e7936fc1b000c094e269b3f32e4010f93e5fb2a842abe5e6f06ef8cb0c18ddb3b26c0360a993a5848757c36e26fb90 0x2939b59005e47ed1420d6e1f4a8f028d10457dca16c1cffa5908105bbd82001b5b68728ef782ed378f53791e5f39fa1ed576dd31a04ba78d12acf4c9f217a5c1747dc92a50e99b0560ec84fd5e0a418213662df23d8d9939653ac17d92905d49ac1615a8b951c17f65484033902febf50fed87f4da0999297cdfed7a6c2baf011e3e32a86b6f59964831f290379b49a9ff95647bbec88b1af3542e6954c140a91b6a87db79f23132546682439a1ed92ad8cb85f1cb2ad23d33f31da854abd307a5aa2f2fdf38706e9d014d29f97b8617b7b6b7d22aef2773732402c168e9cd090f92c7436e8457a71a679803aed02faa0c48f6029c61348fe7d661c4cde1680b35a512319691e66b8ccd9081f9be0b85612b37726ead1c82963f12ce5ef863e60dac4842748cc2ee20d7246c17da834babc67312cee1970b39a7f2ecd04f2b9125b8826c49b92f6a9d21fd10bdc9b804672aee7cb564a386e2b36afc271e00922cc8b2fae025eead9569f7308d5597b4f688915fe43d846db8ee74d652f453428f01b7470fd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_16 : PLift (MO239499.linkOKN p1072_16 p1072_17 0x1027f8b7d86f8c58b8ee720cd1a224115e6a9f08ce124f9b6a371b37e8c3a422c4e28459071c5f961983c74317e65e2702460d07320462c8fa2281c095bf5dfc780b4250aead62599a99298d1157fdf55770ca81e41bb1fc79261a9bbac80cbddc70a362b1d8e0d5fcd44a4101035f4d24d127ca0b9cb1bdb63cae506f8a11f0abd2ef50d702791b064f4d4023ed2edf6b418d40f17a8e641260fa3f0469137f83ca6321d295b00973b66a8df95df3925db709429fd562a7b9be4a73cc901d275094a3602e05f165b79880729c53ed37b4e397017bf4212addc8d5573fbb3d5c1a14183ed3f9233a0422f4d9b56a6f63c3d7665e009f2f36203ab89449ac27d1f69c31fcfab2ba960593274e4ad40bf09850e61e646bd414bb555dac93a7099cea6cb69fa1e541ae0ef11b2875266bb0cb48684b37e3cb2a4a592155149a1ea33708cf8feaea8437e76f3421ae21796cda2518bd02113bd97ae232a359a4de3f2d095a479ab55cc898f4f6e235111654cf11d43b4216544ab8ffdcf6dc9c5ca273f409622 0xb5325eabfba5f6512b50fb74fc325d773b5e9603fd1be9fa25f10302a3051eb4d695430b53693056fbd44ffb461e9f5a1c1436ef91ba95d99f6f04b9230f8dce03915ad693aec237fb5dc96a52030e670ed66d8d968b563329b9902f6552f0ba33fdf5d07a296f5f6497c13743efdee87a467d1fb2e4f441f4c6e9c17a462bf473b7952e5015b52832dfbaf028b9234e2a8117e691ff17cd48ba0f7d58e663336c5851eb06a65ab9a1c454af4daf5d94df1e63969f009b1ede09101000be9c174e008a710de074af32069ff72b1f0794f68495c5217c2d0a1f8821ec98c376cedf29211a6ace0e54df98c0efeed7029a354b1788514080aacb4340917c0d267fac243c2fc2197cefcb0fe98c88354e246293856c7f6a419af8c077d68d7abb377082b22963994fa875bbaff51f588d7e221bc2bf120790451a6b669fc608c8d3193638309ecf38bd8dd6664e1a1993edbac26aaad8eb3316fcc4acc14efe3a9d8721b0368df63838d8b2df0cbb5f06d97500ba8136316bbb423a7aa3f966bdc39b78962a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_17 : PLift (MO239499.linkOKN p1072_17 p1072_18 0x9eb1ef85259b628c36d3a1bf44b5ff2f0da6bc739be44febb09c464eab57557833c26bcc0119c4911a2376afa83e01ac6f306786269b4dc335b12fc1b00e6606ab0b679d45c12af2a4ab7eb9054bb5e32af371d4dd9d3c86ad7e97469a738167591fc8faa25a44f152b472f1a95fc18e1601d360ef95976d30bdaa915cc326d32f1f54c2a811381ec496020eeb225e9f742e26a6321310eb028c44c2dac6cd58fe37314827a31bed1e2bce9f9b0283a1cda590a2c45df1baedff965dfd32a7dc1aaf578860b6bd4558c1797ccb7849d54107873ca04e648cf157abfe7e23e19c7e310e0afad9f43316fc49da55c1a7f7d1f05ffaf4a4a94846865bfce74ea4c24fb10be05674e31d86f076545a15c4006b8685ef55dfbf6140267383760c28a707840b073fa8e55f2363db3333974e1aebc793a2e1dcfdfd217a644fed49b1dd62d6204891e7f45e5f5851493137be515558db64c9bbc1a868c56897a3f4d2c3dc5b9e79815612a16567d5889530e2b634b1f5b04b9f2e875a8009888f804c9c2 0x376e80d0f471b3db85d2e7cb72f4b90e8235c997ce645d602674464bfce30fa020f2a20d54d558975f1c8cc8a6c701978977eeaf584755714ced03fdc653b18610e71e29b80e30b610a0f283638bc4fb4a505781c1eaa4d6f008b5919484816bf4edf3cac5682f86b4dd0982dc959abcbe988d1077519bfb55cda0af74d7537795117450a0687f68786346e62eed35b7efb1cda50415999384c98450d5257dd0f58521db83bcee40f3fa14d2d8c7b1595c075cd95e236035f486c79e614d0358773a41077d48d877b3bd809084f4f08124a48abe6e70ae68acf3899f1c545f34b02e2084bec0e203f03dc7bbc78594196f160e214641448a9c4d71e1f28ac7eb460d566d04d0ae152772f45968a5a44f88d1df793441f986bbd8b0b16c11a4adf73298949141ab7b685f33a0e256e1e30933880c6f50b4619972b2d6bdc30b50705da790a8d5ef8bd7adf94f8ec7df028047e149746d446111341bdbb9b081887fac18831ecb95061c2e19eb21aef5a4b272a8b25c494c3c3cab2a7da004153158 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_18 : PLift (MO239499.linkOKN p1072_18 p1072_19 0x9c51e07394cf026332c0fe594c3dec71d56ab3c196d60d11f7dcff72763b3f8168c7f61abc9cce7475eccdfe76721142572c14b5554975294c7310e1de009589249234d738dcee5d7ba68d7cf9abda2949322f146d559714b569919ba675a2aa45999575b8869f5209103d4a114d1b1a03f4eb6c2b2e3d689cf01b10236047071c9adb965de27e9d49e58297e45bd3d2ba069d999153ccee4eb70b4ebbf4deee4efef89f25f236f737a33af9060a2c3e78103de6cb131d7dc7741c23e2be18d9bf66c4273a09a518a46e7fd78338cca9e4cf80652b0b9aabd12558d8453738fd4dc406ff1f246113b812a9d6bd392891b767dd02bf8e496d4e34882f795bb3764a6d5699c33683db215e2a4810edfb8b93f107e6cd886bfd1aa48b19d9b033a7115ecd0e6f7a4916b74de2ee56bf5fce97bf0c1b920aa8c89ccd16e705daf829a3af451f93f74dbeffd7701c4b48c27c6afaa61ce6fa3e72bf1ab205ae1b7325091cb4694b041b039b5c10c22205b03802698b55bc57a6fb231c18b08 0x4cca6ef1fea5662cd6240972844934e95ff02243fa17e88bad6d8e4804657d9597e7cbe9c2e2ebd20bb278e6c6a9edef7aa79cce3074921089e8f1c4a31ce94220fdc8af1280519ff10d3a903a410124b14b5d3cd7bc21dc3ffb252f42fc38b14aad08d96228e20a8e54b5f1613d9b6b1de3ca9dfd895f4130f310f7685869252f8985deee61677a8a4c76cc930d2e761b0f377132dc62809b5a1f64727ae4a33f41fc1b86c1caf4f691b028815ed6058e68701fa4e12c2bcec4dcf60c650307ccb423b13695fdaf36beb133a19bf2e405f4f8d41536c375836aac3381ccc89a4299a0f03680592e2fbcd8889e0c60159424af88ab814aa8b7b31e609d912a5577e9e3e3c701da11a1741fb4e85b7887dffe889b09db53ff248189280f5a601a87f42505ff5630c706f237499e4e6457a559821ea6816fb06e769646c952ed33408d898f04899801e000bc3805b8384d5357fe01d0415483133f3913bedcd70f2fe3734a8c460c053c895cabba9eea228ce2d51c5bff7da471eb0d26d4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_19 : PLift (MO239499.linkOKN p1072_19 p1072_20 0x4726047ae00ad19eb711600732d8e758346dfaf73b5be814ac76b082e4335e1aee5e641f8b7d062e44ba9dba510b20b4d254d4376b5fe283aaa041d0d41b7c4e15606c2842e58796ad0582fee4e1bed027f1545c0beb6b46f763920de0aad88e54cdf7bc3b0d7e5942d3a8354f659cda6d5a8c435749fb8a3dc5d67f2c47f899d21ce059c1b1387d2ef02043c8b3bb5209de8ab4a2774737a73412608d25146d3083c86861b59c05fe19e2296a74410d07d09f4edc7b7be9c16e25450a6058b5f44216ecb87d5084e8d4938968452b30e44055dc66429a369d21ec2e0ed4423c2c95b2960a15455b1bd3bf2af5c773cca3fc1fe0ea7c3bcd850ae111710f83da4f8d7680862bb51445572085e05df18df5499e6be6629b396be09bc6af0e208fb0c3fa03c2daf66645a19d47e2fcf40b3d0025696b03fccddf2a9c664816c9db6c4fabbf4a0f060874452fc987a2d66611d36f396a9f52a6c09a5a735158237960144e0962fe2c73bc8818ea7653ae57637f386b1420ba62b8 0x82d92938f863ceca0a284455d1f64589ac7d5040ba45a30d4af25702da673b37089cbfa2d861cdfed72d6a2cf8db0e4bd28481e830ff891bbfa7fcffc03305ab58ea51e2cdd1365b674af76a92d1f2172c6e76c9593028a590f3bea9d003aca1be5d8b4b94712d5e1524953d86420c3afc43033c9529eaa18970055a0fc8e2815c118c14d2ef80fc05fa7d614102339af094eade199a16ff00436de66459101fc6d5d419ab98637ed54711b557913dad692ee4b5abce3bc82ebf1d056f259a39abb2e940aeb400b497ebf7db49dae095afbe0d1820e34af5ac144a1e0f27e005be95c1b6128abb77b677e63427f042f7c6c3a8566234d9b6da4a6bc26beefcd3165ef181ac6f6aa39325815997b740e44d1c886cf62cde16c6132a2e6fee36b85502bd9bba9e7c53ff993cf013ebc2ca9a4caca51229576a4b5dfc6aa322d2ac8e526c936658a06a4ef3a6e6b971d9f3f7ebe701d985c55b882c0f60882f43699b97e703a458d62a3a0ae91b1d65a4a363dc06ac3d1e0bf4fc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_20 : PLift (MO239499.linkOKN p1072_20 p1072_21 0xf7d4ac2add1b89dc6813b4df0e3d623b09e9f0dad1270cce4ce4dbdba820a9ee9fc11646d695cf7934c05d2e4a003be35edba1a32377174f0f28aebd1de4ff335319a3da0db46a9a1b443381f7114ad7acdee36a10e1001191e5cab1de5e2b085e761843efdcff122c92f85af4ba861853cd3cab2c9d8990e10d2d57d808ad9ea8adb028453cdf826a3dae4a6e74b5b07a58543d089880baa330d50fd956e6dad52fad37a4b5ee44dfa42bfed653f9a01aebff91123a95b5e5a4528fbc01a0564b53a7676a166415d7bb5a32ef0a900d3293854d5aa2f2918dff8e8f29e4dde5b4d00cd07911b024725b796c8d3807327a2bb781dfbb5b266aa7cf18b2b75ca594fe9bc45a4583c5c89f93e220842f2113fb7b3c0f81c4cbb5c23e7c3b37fb113b1988eda243cfa96723d7b501149ca69cf35980840c0abf6bac415345363f89bd8a0a325daef99aeb6e7c1a64021124cc6b3bb5c3a87c1ea5fa46e8577f173c1af2a510c74bcb31bb976825f26a10d4ac2ffc2e2986902 0xbd3f3ba23f9b64ac17a65c6c2a4e1fa2b04f8c373c2429d7e7f532a7c9fdd7703fc64490f4f0ef39df086680c156fcd1b2781e61a0d94aa67bd978f7b973b3dfc2316b379e7e3e6b6ebcd589101f01b62beb0fb626bb8d299b1a21290ec6079664ffc1ee10ade84b8b76afc1b18b736d31a7a3174933453189467c30acbce7ea3cde0a80d32e7cb3db0ebb74c1532e12dc6bb53a65d9cbcc61d02b368ae9c19393904a36b753c1aa5f25088c922aef82483141e21472ae636fef98bf5b0461172219f522029d2a8dc5808f0687ee60cfd316d74c470a6ed89856c415502a152092e21c8e0b3d46265e4bc24204ae55058dfb6d48a5b3dd4a020db040d1004626f8bc3790d3d8b32e4d50746480153904e0f0bf245422d899eac8c1d850e129bbe21f471a1f2ad9f35d695b8269788321e1869a382ab47016a56f3be3465f9f4814004fbe0b44862dbbb7b2fff4ed72b48e14abda7de9a2e38386941c03d065918cbc2adc7ad57125ce2d3b2c180bc06b2d2a07e2ebfd784 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_21 : PLift (MO239499.linkOKN p1072_21 p1072_22 0xf776cdae68c02b878e5b394c10005e4cd0a200e4fba57583884d5a72a48d8de87aab5dbb288a64299e595aba448f63e2d8dd4242350b0340a40a5d54a4b86e543cfeb343a88f6e63388b3d72c4e2789a75ef8d366250cf6931a2d5cfd7695306d0130ce060903e73c1df7a049cc029d0e2572fdd6c9c735943592c28051082fb94c226082c18900644f49db9d07c57ce8e42bc6ee7333838857312d2520dc3ff2bcc282e9184289859a935c265a0b0978e68cd877cf210c8a8212f3fc81f87762758e2ea32e57a58c9b4e0b2f0137640f3a66ee8a7fec6ebf10db072c4a6fa327de5d38eeda527698504bd907886cdfb220ffccc528428e35e07be59fa1a754e29a8b5cc38783486a653a5087cb8765bd8aeeb15ecb71a08f4abdd8ffeb806133e84d806a8d8aa732bdbcacea7a5e36042f48aa5a7f9b63cf1827f58059c6d7e18cfe11f45e623d1e0bca1fa28161da082ac0695829fdd611885e54b3e2150b4ad76d73f0d8619277c36e8260ce966066189904728417 0x1b4ba59b65dd04dbb817c64ab93233e345739f8c3550e8f20e7eaf8664ea76fb3157107e0e2ba7f02ad172092c7a282f0e8b01eb750d4e5f8d747ac8aa5775254068f5b076382e67a72acd7e12ebce0fbf464ffa97d5c27399610123ca7202a4f1698ebdd531dfad0ef0d603703aea906782085dace4342abce1d5bcd0bf267f3e673b426509ff4d78c4119e0b47041e1cd76ec3ae432e4ac30c55a489fca4a5ffe7d2a7f960f253d4763ea50dafbed81f85ba5f2a3dfc5df2895ddc7fc5f80cfa0dc839888b628b5e5a6bd9eabd440e9df4d52fab9362e70ff67d194ba87503b02f990356c8622b7850d4e0a6ffc1e15bfd47cc7ca38b69dfb8e9758b487b6d31e26a01a1b5ae5364d797c4d9cd74b3c30beb1ef1d0f88e03605edfcd5571db2131e6f33fe219017e3233772a521054d8254555c71819f16d1656007b8247933c7d8c81ea1d913c6a3a19682030c63f84c6224eea9acc6881df6f6c5ee68062d4dba66cfb911190339293f16e1946e5941fa448c487d1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_22 : PLift (MO239499.linkOKN p1072_22 p1072_23 0x2e1e4d7de3c6ef3b84ecbf07532c322a31d5092226c6e4f21eeee976f8fa7ef771a1b0e9cc01e67acbcbc914d7d57b645248477ed9539e2a68577ebf0563ef9853cb93977edf6ae1c378e33269845c1b8029373f1be7a8aeeb6f9b123e06911e5dd9f720db5e2a4c3dd9a8c68b79e2bea088c30cdddc7f8125c6c73f65f9abf73a15569b367046776218b5824f4661723e9928d01ba6339899c2954cc6393ebb13c3e13d4fa1e15a50cd0ea676a2b144c5e0b619c4b218382733bc4b26dc30ae3c88c421dcd080c3de2fc51a5fb3131f06b197b9f587536e7825fe6dc6fe970902aad38fb8e68bbdbf46435511630fc808ca87505e507efb99cfa8188cc48e64018a130f6ad24e37a2c89461a24f654a26654d78c221304b2a6f2cb0701cb7a0b7849092e5df892dfc1fb49a01db27ce2a2c489f8842987abcc5b8ea6b65cbc3bc5c7b2f197156d6e0d625350f2d5380a07077ef79f3deee815f6e353fd17b9814a2086af83234846e78d13afcfd98dc38d200f2 0x1e98bfc27afdebc34247b354708cccf044767441cf119f0adccc22e611c0efb071e118b13652884dc987818bce2512e7a886e503e18f08e9f08ddd25d4de502194546f665012862ba2846e9ca5a8a05cb5ff6a13bfd9b890b359584cf06b53e9725e33e1f1483558995e4f27ad7ed0886c3a4f4520cf7cd785270a8ce20dbf36f3bc2656039dbcf6c6f86892cd4bca37678041700ff3add3c96b0cdcb535a4be8c5c38b9fd209dfc5e6fd19eed19834198cae43a94971af069039f7dd05574435c1c73dde10f56a61409cafbf06da1e02b5def17f55554ef75fbe369cd77b51b0c50efc3341db271bdae494447dbce663e0ecf79b409a0440a699ce7eaad6b176a1848e07908fd2072bbc60ec6313976d22d871353d7b6b15638367d71331f93c6fd131e16fe0f2014189018ed3d1ee27aab9ea82fc1f15bc34d87fed350a05c332b150a2c43d71ed366f6a9dcc8854457265f257362a638d7edc7f9094cd7002cc19056b59219654cd4fa3adeaf27e62a651c11d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_23 : PLift (MO239499.linkOKN p1072_23 p1072_24 0x119fda2d8509c440eef5aee89a0032bbe86a9efd996dc3a1b166e0e21ca2e9810b93f1f893fb825a1a1e03d46c906ee03d7e84a97d8d24da2c6b7895f2a2ab45b93b04f07cdbe635c477360b01ddffa1af20680d48963acca7a3b166fbdfc4a7edcb14e056a8d5e47bdbc82f8d297226f91dd9236e1ef7a886a236ca6edf4f89f0d42319110978f2e31445ef1bada75d1da82c82a0bb25761ee575eec077db6908b963ea68519e6d44e43ccc1538bb7661c1550858a3f077b4cb55ef20035fbfab953d124acc5ed106e8e3d82b59001c30005498bd71deb5ec8e8e1c3a6ec6c571269c7b033473e43d2361e6d537a394d5030df0d063fffeb493d1b17afae904e9150c4963ba45eeb01920ab9350273a7dfbf4caf83dd142e6b7fcc9e7c2cd4aaa6fe61294b66928dbcc24d907fd15bedd32079992804e9f4ac67aa0277f2fa8569e3ca21a1fbe24bdd759a85d89d0f6f07e3e99458c5dca12f5c304c67714179a39e145af0aa98ec74efbc0ecc0cc 0x16b707d94e0d62ece8fe7fe0769ef5df13d25018183cdce307e625f303040c56dbf7eb8676f71be83d866c59ba18d123367b6f99b2bb2946937253902fae0f07c5d789172e3f3430be8d461bee0642a045471301c579124c858660e78bf92d2fa4180d84ee586d9f7d893cd515a433f47827f9220a51674814974523512f1a3d941504f93f2311a2ce4a615c98d5b57bab1e763b838a19e28fb006842c0e8c593466b78ab1f462a21f0cc00e16a09c8dd62715e2402bfc92ba6c648f86114d9e6185a0ab8343577a18dfbc4ac817761464d9b7aacf3883301acf7b2274203eb1053d283dc82a8728ceac2e45abf918191d7ab7a27f531fc355c757aec0c82a468865e3556d07bb4eec2c9e41792d2c7bea156fb0d374fcb09bea7798cc807f8ea5d22ba033d61b33ca31708969ace4066170ffb896ce04c9f6533feb82b009a118d1ef00c7bd05de10918211f7f34a71dc7edff20aed6dbcb7710de533d333c11bda47aac70bc6fcbe2a3ac6d56aae = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_24 : PLift (MO239499.linkOKN p1072_24 p1072_25 0x92ec6f71891abfebd7643ad03675cfcdb92250d8125e767f07914edad39a3edf810485edb3fcb5e2bfd3077d4fef65660e3b85418b52597c73bfd24b3f80c731ecd214d3530fe9d998b0f6a3b80860da92d6b64bbf2e49d327bbe044aafa2393c0651a3fd4d913c005350b83048d6228190461bc5cb00b312465ce4c1171729d3f7b42793de497bbe4c5d5dd8f9dad4cefb2f99eda875066f61fd14f440498b877f940acf03086d40ec25bd92aa080f87900724bc4361a8d360f3f4d3b566d055adad0a4c34460096c782810d9c4045aece59faf97b99af529e03760907a174a26c9f574244e6b05b0a259c2a978fee1bcd0eaf2050d709a3d3db23d771843d414901af89e4fbe5316fc0c4b2fa763b21ac8ab46a1e869d8d29d6a0e8b516e1b77467627cbe1e5e9351b28d0a93c42dc9bc5f2720d5cb9972df7f699d73e93c883600bf01036770f8b52538fe1fd3a4955b16f8a8955a2d6c5095adaa24ccac2c54dfe638e1cdca2161ad6da9d 0x30b9b80a12d4764fc78082eb42406ef901edbee8f964e2bd37f6d8238dba6340dfb037c6285759efb7bf865729afc842cd3ac6cb74a8deea3b4445ef24dbeb9960a75981b075fb19835050328226ac5336467e3ef3e74443a4c5e1ff3cbae968c06a798fd1ba4840292321f6e09d9e96add48664b4d0f040e879e87084d1af8dd94723d2fb0841ad7997b5295d7ad46ef9c6d87174146454af7785144e5cf3ff3b58b310b0f7af2f75703975fa86862c64cad54ef3f8553a3743a7bfc01d6fa9cd8405fc78405036cf09c12674d41aff90ac47a55343276d899dc1ef0029c496697eea7245226db15424bfb2e5fe48e1996e2e85f42f29ad8ec94cca0c4589cab5704e36162a83573a913a6edc02d65efea4f2566413cb3d291b356e1756c3839fd33114ae71bef521cb50f316a70129661816975c4b99a0e5884d6403b34b19a55e8faafcf4076bc95597e6ecf261ac93ccc3cdcc0d3112fd8daefd255215cfb539b75db7093108ee1f95c65f3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_25 : PLift (MO239499.linkOKN p1072_25 p1072_26 0x8758348a0636ee1b4475966c019f35b3593c3a4d7129b5c825760f8f1241dd84218aa89194f575240e8fe7783f8db4747c0acc9b67ec01bd5b76a8633ae70cefe3ba045c9a09f7cb9a98096eebd486912452b06b29ae07e208ca19be42cbb679fa86af7bb16d41f07d1fdeb350b2b40536041a1faedf9909ac8036c6fa97ef5ba289bd0e5d2f64f32bb3fa3a938bba9f9332168d7ed6d46ff6605636227a49a80e9ef46539757b57b18565051354cba7a3bacd807551df6e2d26231e52685782cd3d878b6ff5a30f7c73d6801e4b358e50f5bd5292e86fdae8d76a235a54e0a0cc28674df5286bd330a34e39bdcdcfd51b498cc4a033ade8151ad2cc9ac08c07d71b1f5d4a39222f21944ee985b466c33dc540b3fd05cd711a80a90b9d50a4f142293e61a2b5896d9a3473966dc39404e4b334658d58f4d186a154441bd8c662bf812850b7f358a0398564fa167fc653f6b3bf3863953349aad91db2603f2813f807ad5d4a9fa0a6b61ce631 0x86828ebc0b3794886dfbb0c1156a59928c210c12b90f692c18c1a2a5338e28b19c653219bf64dccf09debaad23b876c361fbe79ab01aea529becd9871023c7cdf67d4e8a85b0fb9558ccf9fdc965557286d3499f96f77a68d57aaa54b5fd375dc39092093e828eb85a3327e4f5de9c9aa9d8e35767aee42c515bb12d1f6cc17084063131b3995cb69d6031529d458da5849e987201eb4dfcfa797797498265e2d53761fed771b7db68aafb6b6dd46c72bee1acf60a1f28da6fe26d3505841d64ab0bbb555894b852d09e8e257a55ae8a3e80a904739f5daa2f9e2e036c6229a157006171790bfbed2e36cf14a8b1c2a6031abc4da3802e772e87a71c033792eab0550a50e395c0336286c694df8e953bbdec15d97697eb55c1d9ad33f0c8f2a4cc2bde9df6ec4e683e59450ec82f000dd23142929355ba8ec7f6796d5322d9d9fbbd079f1aaa306ecf7c9fb0e4e16eb938229e2c058caf2f9ed42b800d22f0953fa488f2f651b76bf76b9de3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_26 : PLift (MO239499.linkOKN p1072_26 p1072_27 0x40d7d316aeef7d353c4db0ef018837af8c7fbcd48ff179e78f9622d58a8853c22690f44930ea3db93517f81148bc20fd8c869d588c18732c9c393deccc489c9e5a7976ec3536fbc9ea65b0b4391eba05e0f7c1275ad45a70466da27688ecdc90fbd4c466caa7801acef1a7f61fb695f259854942260fbfb8ea12d6d869d4fe4d32236a6d656e0f88a50e836fc9ea589078c5c229bfb228e21ef0103f4ff66b6fdd36f22ebc25a7452aabbb0a151549190deba37d26c4c75be78c5e4e7505eff86f2d792d16e533d18ff860165d4b10474df8df4496b478bc16c4ce65101d05e57c47e0a291e45e9058e18abb915ee9847aa790a4f690752b6de0d5d6d294d4c4e0f2cac3e4459d28c0f63c337553ada3537c56b77fb44857b622f2c76b80a4d91fffe4e7fbb9c82e85eaaa4388cd4ae9c2d6dae5f6fcf36507b1173a27f16a56422ff47e1b8461bccfdc0d0b8dd2812e7043ffa8cee6e1768cc427f3aa43984a318cd4951c4218c1d1942 0x578a1626cf6a74a9f373f7cc48495fbba619e850d4625e8f395a395b4758e383edcc969fd54fbcbcae8732e72f689cc421ac5612075181481c35f10372b4d5bf968f503b69388374c707bdc02e8591a6c893670e9954e76226f242ab08de5321b867db8d2c1eb238259c953e66dc7c659feea5a98d3d0e784f9601173ef6088ff924f081c13eec009aa3f6597a45b9596e86413df58399ebf1e11a0945dd767396a131c3eb2100bf454fefa1487389c17629eca0468cf87c91a13331574df251065ca408202acdeb1a49c5f553477cfc897e7d05aeb75b0a9d0a325046006921ac3e79c27839ab24694484c3570cf02598e2e0b0f2274e8bdf6c389fee265b519cc03c3f992324c1296e3e028a86a505395c5700c2abf353cfbc8e04cc1badb7e6ef55dde8b5349c00d14bfc7b070a9d7e8ef0421463f5c17759594115a6a33c36845d453d6f6f0e3cda17e653e65bdb77902db385a329941102fbb610b2153118ba76331cd724c70406f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_27 : PLift (MO239499.linkOKN p1072_27 p1072_28 0x6ca19fc1b6c177c41df6ddfd233b4949d04b4b9a4750a56e352760ed1555daf62aed56e84cf0cfd89d720b060acf0c160e5cf874299dfcfec597943c2156fa2bd9292c768c64cf68acac238489f8e05754c1a0b96d97e3f4bcbd7074884905b6051c258183b4d06b12813248ea80964fa6ded41be958751088ed31f12ed0af8433ec9db4af98d3f44e1dad70e94995eea18cf0b22a13e2c2e99d4e9bf0643320c184ce4367f7a792ce75c524ba1e0acda0c69b649963a0c8be51855c68230cf662d80e99725ffe87a18fd54d80799df2b3e82fba6236749adeb7876d043be124552318178a145a8288b6bea09560cd31704dee1fe48f3986441f183f870c0cda6e00656918d6974c483e6f4956e288dabefd2c5cb2f21dc0164224850c4074c97624750d1f0e8aa29982e9bb70e04e5562f55e582cb9b44c383aa188274f1e75b8a6b7313cbb7a7392b854ffe0ef45d1bf71969e0056c9631ef6b9bcac2064fae56c816a094 0x85ecfe7c2326e6ea83101ec778047aae74be0d814290798b7171b37ee0350b896c1b52e9bab93fc30225a38db107bffd1b48c11eecdfa2fc7f6e7df2b2301fca0a84d8f7686c7bd872523aa96541f31b6281f7eae13330ca96a06b1e7e2984f605177dcf06a2204813cc85e64e493c43a9d959acf783ca9dd928e5322748aa588737b517adc58c537ce86a8424d5ffdc4142e8054fec442574c785d11d9a2f32afe28e094640d305e7bd3e8f91e4249a4a8280d1dd0055d569a1f1a9c8cb7736f8e00ffdd3d130c1410b0bd58072570a3b2ad66cd92bbf183f7252578721710431e8b38afe8f3ef936c7944f6cc833ecc449f005d2caca3f8119503f94725455c6764efac7e42f78295bf492eead9fd60e28f250c67524c3c70b723f17def0deac7a3527f8978c7a03e2ec949014055a00e97a97e70fd61526ba0852248c076e56f773d60de7e7b7cbbcd20bf7a66153193730d97847e3345155ec4ae4fec6dcbd0a7f8a22 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_28 : PLift (MO239499.linkOKN p1072_28 p1072_29 0xf08c423979a97f279b90e0c38d3c770d1044889ad635717f2a6e2febad9b37a2a97c89080295bf2cfbb10be453faf5bb507f5cc6c64544c7054b9f22b3ec256a577aa5b272604585d1c4e65203cc903a0af7bbfd195198fcfda1b7707945464d0de95565b156f79c2851d64273f86076b27e2f77309d3c6842fff1d34aef724735d73540643e6b94b3ab204232436e2dc69c24fd25cbab6136dd8f8982daf0fec216c15301a93d5abc6de00a1499654cf426206f485e78e0b79eda86db25672349a5b078a839461f270fd5797a464372988b3f945c88b96fd583837a3bfd0c8071eab8b4d9c9949f0702a774011c13698b5060d5646c93486b5838c7dc5fccaf43be7b740a3713fe2f26abd08f41e04dde661d465252371b97a95832fa35083d577450efbd8f0ae95a875433a0b896834b2ca1ce8cf9a3d000d7befe93851398556553abd57b217a96021622b11508f7c9468ee38c33ce5347e3ee82b7a9d7fb170b860975 0x9362dd8c80eb714033923f22f9a6860242536f3dff1da7d22ca2ccb906961ea4a2bf3c905ed601758e841867f8eca845fe1d1630066023fbf3781bcdc7b405db5832cc6a82ea28f7e195a6a0c0890c33494e2c06dd473424fadfa1b5633b4a40085ac72c25dc4e7382b6c9672bade726331413f96f5d75cd50488e41835fbf7f0e37126a9a4afabc78685e39c7ce00d3167d8e867d26bddd60edb2719f12fc83d8d317bec3e1926c7215cfb860e953c1691efc1328ebe880b80bc95e6d6441b64ed1682e8ad43f725cd5e411a0d345dc6db8388c258d3cafe22d23eea427461e8203071c34142f7b75ee7a3dc5e42a6fbdb0e07801c216c31e564c22bc1f4a7737394bf353ac32beaa5f0a8a92af08ced2bb046b727f35f49dd6b53cf1de48fcd6edd98906fd8c770807b3eb8930070d67268b168cb8b99739978df9bfcbf09d6aee41c44bd12aa4773f52a5c65970e82d1670baee493c539aa655392cfc2465d3d525a689 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_29 : PLift (MO239499.linkOKN p1072_29 p1072_30 0xb414d374a689aff66fe36196f2638d4f27aed41fa54dcf179d902762ea4bc9147af7e0aa55f9c9fde5a65963a5a3bec424c073cecb3428779cd92384ca8433caa67dfbfda867b7c36ddd1740264f48ba154332bc0aea4ccde4663c54f88ab5c2eebd9d31356ba7c86854c1343493c838e75805619335c2f55757354b5ed3e0957db9b9985f4c09bf7e177cfc4ae9c3a36411daaf0a790aab3f51492bbace4c6117a184ce174c9f914e68b85cdb6019faef95c07db008f6d38ed9b7840be1b5c6e3ab08bf5383fc376f8328f53fbedcd9bb33220dd32d9d77346ebc86c3dc5489be68c6efe8eeae3321cc27d3f915bb5ac06d05730c43fed44bf59f08198e480c3fda7d3cea93f99b44e91edfdcd4af908b49e42ed195c4806f723d55feb5a172e09d3b61645a9f813c77c71ed0d0854ab7bc1ac3f4ad23136a26108b56f900125e5abd946cd7fa374fe5a0927c27eb1ead0d2b6fae602df7be7169744a6974832f8fc 0x54250a62bcc20d1e1591c27a8e99ebbe380fa8a540c4d1e0db8e0a632dac3f291ff6acdb1ecd793bdc60091f0014385482f59e163efe504fe66cbc584ecffbffc24bdc1a43ea4330716d674f0ba3ed0e5b12fdcff5509387f1a4648f6995faadf101d2aadac6826785945eed8b4af0aca625a0add7c9f2eefc8ee8407ad56310e6e34dcd8d16642393c74c6154ee1bb36090f169593ce6f9701f71a73e502944024a0e2573902e107f520b4648ff2dfa8929bd4e0fa14cb71cb1023c0b928d88ecf438797fc496210844d8cf39cdbd7e2ef63aa3415b6bc2e6bb5735eab2402e9627fe1f261d8dabbb7478c8f1b03c06e13e656d8c3c2e622ca8a9104fee851a3c7d7ea9786f1d4223cbfa1369c1704f0934f92fc3063f0e2c526e015e872fe09dfa006a5da5d29d4ea0ecc611e0a0b6995a1a85265df5de3f82942736cb7326889547879ad861bac6e9cb6be46f4bf5c49a2e6ab275361095fba60a42a5b0132e3ff = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_30 : PLift (MO239499.linkOKN p1072_30 p1072_31 0 0x179e727d6b65e29a46b0b1b1ff2e07de6d7feff261328bdbf35d649212f3db1c33cb3ff9fd6ed34c93fde56e4f258dad4ab972d24f63a4b8478bd3b503afa5f9c01407b0d3c88ae47d752bd8c6690aa8c692971061f1ef5d292e1edc03e1658fd42c875d83851968be2630700177b839b15aceab4f336c7cc7a2e2df937db560b545c1b3c28723596c3dbf6d1e78d2391ff8e979bb9c9d669ed95ba57eb64cd7ea4a4943eb9faff6e265bd5d868a34202a35a3ef19ddcb365f69b98e077910033772a9042bc44eeaa5d9f6436efa9ff7d6413d6b29b2fee67be102818b78bff9786391a1504dc7996551a94092d73cd737024bd3834ff52001920dad58f0128e3b7f122e22f17e073921f884c54148138c7f0dbc2fb575112ca182eddf0c477cc4d81e42551002f94e0b78a91a650f5d3fdc5bc05344417781da870f6e54a542c2b65a00304bd1ea6d824005313a3a8238dcd7901a809b00f4b259ccdc7f0ba064 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_31 : PLift (MO239499.linkOKN p1072_31 p1072_32 0x15f9fb00308220ec2ca25842ecb985ecb8b0d04dc61c8282dce89f8bb940a9ebcc414e7c0573aaa0a6677c079a56490c61cf351cf485995ffb0c229139bc541ee9cca97f1f200039e246ada30689c9167bca63fe6482efa001c618d8acfd6c79182c402afa94d30084ae5edfc1e922f09e3542eed008b1b6c6e97db83bce8338cd7f7bff373886713ccc078e473d80382ea58b06091bf09da80f8ba697a978c73efae0905d3cc2ec789b90f4993200f7ab1fe37c0d9e61dc6feb5241f1e4feb60661991d17d4fd1474755af4b1b5ec9f2bda8d0a2d44c04244d1bb91d7ccf1c20f5e180515e5b36f861b40a891c1c46bdbac81a65e09d6cf61d67abbe4bce5de6c81603336049e6e5951be19f2073ec2f902a9284c0ba8d799ce251e408f0c9c1dbb503d9e80b72855fb793a8a4a4c37f5d861218acd7ce7cbad4abfe7fd2fa72f5b5b14ffba968fd3f7921e5d10ac4fb5676af167f80559bcfc6046d 0x76f751102cb9525854d645e589dd04f106562fe097c3cc01958cf2cbe03677926c3da41a6625954b9dd73923157434a70c5ceeae26c5b8e555d0180b2a561304b2f77197e3b41009c83b129dac1eb2bf8dae30dfde40e3623a05b59cfb878159214eadda1e8a703a2d7655d395805731d85dafdafc6be25fe938e58023fbf515cf8a6882bc5e28c5014678ca8db1f43554683058892a53232db1c5fb354d623a7eb13728c0b8ecec2393671970867b4618a7ec6e387299bd2d8ed23422eb6aefe805116b09188b2707e45b99bcf800ab218c165c525caafc36cb80e03ba435824bbc19f4e882b014874d806a950a6722a20c5a2955348236233c125d6adf2cd1ed0d4b07552683fde18c518d49e66bdde4a2ed120fb46485f921aa72f923c7a535f4eaa58900213113a181e5a8044c2b699ddcd51f3bd60bbd5c61bb7ae0e735a35728c074286ef31a891f92b9bade3250f113261d27b6a52de3fe7a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_32 : PLift (MO239499.linkOKN p1072_32 p1072_33 0x96519131aee0c711b2aedf1b4eedc50a928eeb5a5d3c753e1d5164317ba65505ada87961406dad4a0f74c5a9622e3abc8101e592448f29b5f2b91d8d5561dfa7cf8fe0caa8fb37ae3a2177d41d82b331650492904a82ac7bfdbe9e1a70f50a0bba66e6def13fc699460737571dfa6446bc9502898dea6c711901b26c1e3a15d9ecfc4cf3dfdc8dec624ca85f0754ef93fdf7c39736cc139ec6ec757dedecc0662aa2fe6553adebc58e0222bf3fd9950ff6b1a3c734882736d0f19008ec19def290fbdbab107be8f4ec521eace066302557c0a612056297bf56dc710b2006aa6053938277c6418c868c6bf00956f535aa3d08f69f6447a0c4afcf6cdac87a6b99832ecfdbd28003e2c3721f70068b05cf71577d13d1e99d39af544d4fa9fd1c4b7d361992a69312a642e26dfcd51573867f26de0ef5a380b5ad8f4ef19c42ec5e2a040ad058732ee1bcc8ee9ac6a3044c82a2a6d4682c5e038ace 0x9818cbb934d39a06ff58fec5232b388712bf568b8f2c83de927ca4ba88f9377cd1cac6bfb0b1dbaa62b5e2bb9db9b7854f80f022206ef8777b0101db4b041ea138414e2f1961d8bfdcf6a4a4be76597d1b3a1f0ebf6ed289ddddc6add03e448bcd18edd72a8fcc318d20dee7ee85ad3b464fed8e53b87e689989bc22d99610079c4647eafb1c53db2bfb9c193acfc290625c57a15fc374930a17627564a71de31dc8a7526e6fd0d6157f59a9f3ce0e2b3f710dc17077d992a586eb790628f76c90afc5acf77d020f90e89af70a1cf8ca30b9e5923327aab3f57ad531f295468f3319ef19cb571bb9687d500297326ffe298e0f1fc0ab6ec3f8f5d5e4d094566cea3b0dc3e29c72077223f6e92bfad00873295f46a740f1e81ca343ef318bce9095aaee3c762c283d75b58a827e3a0d65c5dd5f989f69568207eb0d4c16407d74c64ee810876434132d18be4df15f79b07a13e9f872896ebc08e8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_33 : PLift (MO239499.linkOKN p1072_33 p1072_34 0x76f22f429a24331a94312b0833c85c073ae72447ff4a70c29aab131d6da8f365ede1c6f2557da6057504adc463bf63a374fecb699d0f24085ac4864410f2878f0cd47fd8576783c6a9b711ac956af55e182813ac873d482a874472b07378fda9a5435fe238c24f70bcad96e2b148bf832d24aaf6d28b6624ed3b3c8d96a570aa4a8fea9abf74b432a7ab45078aeaa035e263a419f8eb4f51f8a68f6df8aa071b68379f3c7c06da2f2de4ab5c02288215140fbef03d8ccb5c2e6a44aa8383740fa425cf6490d4a60989c0669889de66b146551d0b043fe8711e054277c95d6f5cac53ec7a403c19384c5c7710699c680076e15d4c1450f1fbdd5a8aaba4c201949ee821b8b79f7488281e4eb4bff61b04e914ac647e9ea533fe94897444844952425145318049c77ea78bc61e57b0e7e37e9416918ff6801b47f19915b2c3babaa4b3f6d169062bd2299e27ee275c041eadaf2f34f30eac 0x188f897bacee16e613a1e603f6ad41f1439ac108b3d06f65a7cab03a4e3fedd757118ff955542d5d1c9382b3f574b6f9eff4a02b10b072c62bb135c18b94b019ffa14017edc131e4b5e58b6cb80c4f3a12e3e72a580e6ca0ec0f58361cdea4d6b82816ef86b804fa9ce505a5fc0aceacba3fb01fa9481f86092415f7e61e4e83128f362c636f9a877c22bcbadc12427420d46289710dcec77c83a58036d57a1da183331448505b3bc1430c87b49e9be76e6a4f0b342e384b324ea969a5e1808a56834d20f3be30ff2a6d1718506aeeae2a0534b06b8168d31f9a02730ccb884641c78153d99dcc9cae4df5a9c39b6b8840c06800793153b9cc832b42f7e316ae397b064b518db5794991dcea5118ff46994d402ec4c91910bca78a02c1343f61ac6142a9afc1a46637298b7a274caf5740c9ad46c9eb14805c5c1054dc01db896ddd6edb1c3aa8e33cb9ff27626c7fcead0cfd23e31848 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_34 : PLift (MO239499.linkOKN p1072_34 p1072_35 0x6c7b13e4f83efa7c5ec1b606316f338f8bfc226292b08804ab3ffbe18b31e0325f807866538e5c5d3e32262ff01121dac5e11ea40471f35ba42968344f4804e8a43d42cf277e2cb10e2c5f955300582701d3bda0c17f87f12c2aa94cabb0f679beb521cd92545d4ae5a18683a6fdfc85503c0ca46c4595f78f83bdc1acd4221249f64a445981ffac2d7278648c10a8858bfa89c629fdafb080ba3f58a603bd11fb0e87c7f60b379f596c158ee94385a01d5baac7ba2eb6a403bf6f09278d0bd72d58d7858ead2f9f3ad0a822f725c0627b23e0f514e8370e0eaf51c70c35b8664736c63b94b75f5f0dba7969ecd4710625c6add50e862576eacf652f3d2df2c156867d0308b44007a79faa4349e653ea5dd9e33690fc536a4fa6c796f7c9925869624926cd0e9e665119ae9e76e16e63df87d917bd77e04c4889ff253c8704190acf73fba8cc19e5faf9fb6c6a3784e276520f9a0 0xcd0dc061cf4f6d875089dc2c72c2db0aead357b0ede7c585cfe512ae24da7381256b75979675c4cb6a43e580351750be065b02144d71f23995e038fe2841b6c9550f3cf3b1d3aa718c2dd630cd747dfc9fa10582e1e15a4ac8c353ea36ac778f9f9eb83f82326238991f3d16ed39cc99e16677bc7abf357a0a73c8c38d43d52493ed82357cfbe3f2f68947f15b2d0641eb89d70a6e35868105e6c119f7f8401cbdc4fe15201b7cd835f20e3674380e127291e2d322d9f72d6abe9b0684d6a42f35455e891f2f7da57ac0af566fd8620685c7904183892644518903c09edd8a5fadd7abffbdc3ee1dae8650ab88a0c803c330e9ead218d80705b9a8ec8a8d0cb1a451ebf6012410f818218e80fe833cbc16e15da59ef141ef034afaa4d7dc8f6616cfe0a213714d4348f3624099af756e2ed55252c8c97a35694766e4a2c00914541c499b016e56f3891d2976826430f0542ee6e4a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_35 : PLift (MO239499.linkOKN p1072_35 p1072_36 0xae6c83a007f3cf240d95ec1817b23f43853457118360012d6e6f615994044ed17fd14280a1faf275e5afe79d8f87046575616f226418649a80a2aeb123382234be3db4491d5eaa0e66b266b5075c99dfb2435d8f60ea4221da9a7d35e6ccdbd280d1fa27080922a94d9d94d6119fe9f526e7ab08cdb91c6a53397fdeda364cd2c27daf352b740e2ff1c7c775ff2ae31dc8248ffbb6a87aef03a1f3499bb8869fe9dba8220f7b59984d81a08c80479ce71fdcfb1c3a4c12d8d62a0c9d918746e09a121e00994ba6cc5d17d6dc0eb5c35b4b6c8aaf66b6c7e9c07a7c905e81d9ce6306a893a1ca7fb0017a26e91d501ddf1938c153d0eb96a7eb48e33f52617e3962994edda5ad3a28c00af1f43222d3c6d5fdd0da281599fa16c4855b3439f7591dcf26f42c07112e2b7ac0975c51b6b97db04bbcb064ff17f2b73f0b9cd66d80e04685bc8b588c98a15f9e21cc536652 0x10abb9b2f3362460184260bf30efff7cc3c362e103f90e21bdf70812de3ece6bff9621dbc61948dba593bc779a73eccdaaadd43202f9bfc1e59e3c42f91baf4d52eb49a2b799244518677d5e95644e4803acd4a408f39f36efb424f113438faf274915d809441132f09175b3b53f409013ce91b4918680a5fbd063322c128d25008fcc14f0b9d37b0873c60878461f2d680efadd770765900b271f264dc311ee9c24a2ffb3d927b90ac8d73a15054ce9d8b6fdc4ede88107725ad4055ffb0276215b7d0068d5267c752fcb8d1dfdbf23f33a32900ed73cabd048c4b328dee2cc4fc9363665aca705f3597d941104d683163f5f5fa5aae241ef94cc03958196617cf8fccb4147892f022d059a09722dd4c8f7a70102d00d885de32c5fe4915052bd815016f4b906f165844d70f35fa25d8d1475cfc9a84ec936e76f35fc6a77974da793c15ba3b2e76721e1faef9e2471c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_36 : PLift (MO239499.linkOKN p1072_36 p1072_37 0x7970c91e46da7672b0ffd14cacfb5bf96c36c4b2a7fa6bf1f37b9ddb849965e311d1d8b60cf297b3c1b038ef8e1a22201d429e47246cec93e6bf6b9dbeca1e3d297d5735cf89805c95f19553fbf4b911952b9693b1fe52ff08f3bf1dbc6b59669be0406d6c577a96ad9f2e96e36e4bcce283d5184ab4d3c7cbb282f583e1f5193a5927ac39b3b66a6fd5651a81a2c3170e212b62e576961c80eb253092b68d47e2cbb0366a0d5e8c9bbb3a7a797dd9085dc9fb498cef2c9b2538354db3dffa1402668306a1ad54b23d7edece1d596ae65bc3e6ded121c079f2f73361103c58578bd0faed26bb709b979b454e906e543937f58266c450a36ca2fb3a9cfd14f6f5593de49814cab8aa1c14738792d38ae49bf0c424d873517bc9db8da7196ab7c64510c07057f1ea937dd5152721f079a1aaee08d76c9856531b60e5a8a2980b6c038bff2b131c700807f9e6 0xada28d4f1c2d7e33eb8e6993e9bf8f8aae38c91caa17fb54e34acfa596f0f9b9f27371eeadfd0c64ef4a2c7429728932d903d8a6926bf8ca26b96caa1f03a21793be157b416ef2538ec2f21d4e89ea19ecf0282a16d71cd684e941c6d7b098bde120cd5e7862c93812727301fe229a2177d1f7db550360936a997308c50b89c201a7e0abde596e5721c04009003ce16535defed53c6bf22db9836bcd5d101a108d38f0533b28dce7ed46e6fbc06c87883182b9ecf543b1e2859d47edc9ec17fbbe01a0c945e2d5a52fa402eb1541f761e349bf57fbc38daeeddc686a5ace278b3512c0375d0665b2eff7e36533a65a2fbe74602ebe6f5a31a8c78ce57a0720cbb9cc40ed7214d792c771b480af981b7baa7995c6f6622229b9e2a71d0ec4d603e37117be7165558632da98ba6eee4e8fde950307c5b31b5e9ab1321540393924cab222c106f2e1f3672e5f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_37 : PLift (MO239499.linkOKN p1072_37 p1072_38 0x1e920a75a9dcba2e22914beedddf3d5543fd531ba3be2fff384f8e97be53a1a207eff1f013a393f3c87816bde4c9e23f4f6b59a64c0daf58eb87fc5545a3b04998f77cdab45e005b6a890b180b14f1e3d33872dadd8ae1247b4ffe0eba1850cf4fea97a7335dcefb92ca1ca4c00e8e98cdae300a189f25d99bda784013dbaaf7286ffcb85b4109e5211322f3c8905976eef9fa4a1b148fe0463b6bf543b182649e61f19ad4768d136a974d4f1ba8ec01f9db1b7cf60de5175a01bd1c353b18fd0445570b1088756a4487e2736d010e154fa3189f748a567c0acc21abe8db8f6a596b69c5e748748e0bac3fcb4ce06918c2c62e786b869fc32176c19fbe6ac7fc453d6a5a8a8c1ef07addffcb085d47b5edd0f83703af27749914470722ec6e7fa44082e8db0f1bfa3d3a10b1c827460593c9259dd319c3a46fe6811227f5e371ecf61c5e18b3d0e9c3 0x2f9fdc00f015bc706b39f4947fd0205817bdfa097ba8475648add2b3dcddc4fb76efefd20ce55bbf2367eaf2c9cb4edc8a64d6873330f7a070d7daaf18fd311190ab9d7c75b45e315745efdaf9de7c826aea2cc6053ff120d5d58b44e911b7c645b930f36bd02c986e37185f20775281cbcae7363b3cd507aa864036fef523407f8faf2cedd62c81e2167409dc36004575d0c2e4222d98f7c7cf324e4d1d6f2a1f4ecf5c619ecbbbce94d20257b0562aad38bcf8aae9693d430f42a752546f982f8f466df86aab3ccdc7b4490e45e5cfd1c3e5760cfde4a8c43800c5b75950e10227820edac70d0e4d2f9f3a98fede9a41bc6bcc398f4382e2975432d129f1c7e93410c7afa5f354843111f2fcceee5b44625a4896466298bea52ff0f5ba74960ed1a9bd763d96f18b03892f8d45f80be30f702c15b30f1b3f7d7af27a357a255a970b62a7e3e27d7a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_38 : PLift (MO239499.linkOKN p1072_38 p1072_39 0x20b1c0134e7f0ab640fa1695b7020b59e3d6a32c447f27eb42d5b7d61d33cb2577ed75a023e38ddd80e1011b95986f8f6c58692b17619bfc554f98af35cbbb7b9fe6d06e61ba935fa6ffc17fc20e069e0e58db66faf4c0702d3e6c0b19d1e14722ff188a5babec89f9e6b20b0e8118940c199c54bde92fb4ea42e8c26be4b4a10db8ffad03c42ab89b07f35dadc18307517d739fa8ec06857ce9ceef8a25bc25b39139c5ef28ecae85e21bc586cd8241bee812c42b09b9edaf8341f479c5cefb1e50c4a72afdfd6d239095bb5702066e419f18ba5a9f10502d1a028b35fb54ff6e2fcb3305327f74e6c0a27d09a10f90e772e09ec7532c23cdcf9e7db722566ee8839250653228a03d8ddc371ebf4513b7a4c68602f1d3f7baefffc9ce9291a7fc8cddfd39e59189fd127c09b23666bafccf74bf2e246a0971a358ef1bef5b0572d73136f3 0x1189ce07e76c42fb368c88ebca103bd7c32d62eddf190f044bd244ed5f6d738221cb38ff6efff0d041e41fd0169ffabd6342bf8d16b2cea6944b3474adf0bd801a0dcb8ed8ba0a66cbe0fe442e18375b9778dfb9370d6d4ba8de651e0123bda41975bbb507e63d025b4b9b42ad6273807b463d297e52a938caa3b90e2894ded62749d527f5561d603a0de68dff82a11f2e31d8437e61c80270f9db52b990e33510f213f0c93a020edfceac89645402dfe08149707a30abd86dea2f8dea87cc3b9ae640ac8a3b23dbff7c9c85ef931e2346d007759bf4f6f0075f16f826fc8875f514f1a24007dac3e130077e8e62f08357bd48843a5020fb6171a29a624ca35627e2ec78c705cb6a52caa1a896ad7a406143c5bc43f0ae27f3ea3c538de97dcc5abb5f5a3d241401e430198ef15c0191384a6d18deaf22b2c94f313835570ab3662f697792 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_39 : PLift (MO239499.linkOKN p1072_39 p1072_40 0xd1a576da3d47b42c702764f70e80c618092684ac05269bb70ac1e2f9c3b16eb332935e3a7bd3f5a751191851237f73b997b4e003eae5b3cab8a153853020fd7caafe4125a56196cb5c320dbdfaab62da5cd1308c06bf4281d6b09ec370eb5db4d141c6d7bdbe62f0134309cd8b403ccc4127d9f2873e32dc2d1391be2553cde7a6da04eb6ae369e3d4e666e1760042c6cb7d84eae9bfdf29df731ea135394be05c5ebe7d1bc494be1c03b737f8b2c43578dc12e7b57cf1eeeac96868e6a0cc5a0b6333f2a47a0c12d6fa2dc13838eeb3d85c4fa28270b961349abcaa8f3e29f2abe693b0565c45820ba15e4835eb2b8544e3621d6e6665f34ff9c69d9c710f908e83ebd4d512665c397ca10bfb880d527b86bd291187ac758f86e850bf3210f34d51c85fdc30715f61545499dfa2c2084572511b1f791a869751d4617b155cf4ce7d 0x9e92fd69c6b1304d3cd2cabdf15792fda15be89a5604f7a5ed941fb126fbc0a694f775000518ebfbc0dd4c1a56342fd5228a22c62416a11c7f839942783db38b133852820a84bcc46d11b844df8c8b91eadeaad8052bde68791e61dd8cc71fdc8efb38751278028b591919189f4f54c46997dfba446e63e28513e54c619e45e86c6b59d0033d435f0c14f0a4941f325f32d53779246f9361897fcc1ee1f97f18f86ab46d3a272ea6e5f6600dcd4f46d77b69acdeb1b5fbc2850b05863f350c27966f00036ba58b419f831233cbe4a5908bf6c88a33be747653d323eb5cf2ce821540f9d1216d85dd6498858b3207fab6fa85f9c7fdc59eeb4c6a1a740d1126ae9abdd3944afe858e0ddc358a47c7b1ca0c99561b5735087c9068309ac1073b524ebb685b22d99ad45e0783afd6fe4c7336a7e52ff77c1882e0bcab3eae60b325f3413c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_40 : PLift (MO239499.linkOKN p1072_40 p1072_41 0x18317f26bdacb3fba922ac936604ceede9f5b199e0a47c199861a341840ec2711bb272b8aea4727f8c5ac5f8c5ab473c087429509b42d9da5c202a1173847be2150b132ee79bbc272b9ff33e181eb759202f1f756305f12cfe3ea099f6d3ddf950196cdf4d72a1667a0f178c78cd30aca8ec149dfa60ed670242c6689dac6a2ba96d644c0cdb0c8970f48aa469694b561871b2395e50c6f226438c59862847daac5557b82e731edc50803858c7fc1150f56ccab546d6192415eab56e6d8cb8deadf07635d2351c8c83cc2cfd054731bc6f3e9cba6c1669d7b61636384bc7ad9a58409cca878a3136bcddf65e3243afa72b0367662f96f0f6c4a2152c6e639294cbb38a577ffa56233ba5b977ec5e0147b36b07479d8b62ad967c92bbc85f2372e62281c722169fea6c27a182f530f6ed0eb2d2f852669825d08a21acad636fb 0x25fac29b5eabcadddc4b55f926d85aceb1643fd5d0eefd1f33c7a2a6e032c31f38766ff838b546dd411b53feb58424e6d2771e4188aeb782a57213f0d94f0da66a161e20a903ba05181c94dd2e27484586aae11fbaa88bed2d88650325d03a11501f539f5c43d7dcb0edc16ac69ac7375b3fe336290aedbac7859f7d6b92453d27f08733c9690ba97685478a2964b88571f6685c9e42294176d0fc2a90048ed44fa3b27362237463477b3058293ee58e42ff91a7650b88a6037389bc6fa1ec20f981a97a5812a3d1bf9398b03065fac4863033ac503f23848368d85ebf97333376b8e365c0f7fe2ca5bbe40395d4749b5ca7f0bbfc890d10d2cc2a65776f66a9d5a88d502857ca6beecfe237cbb7ecef69c40951375e962928ccc16fe99b85b13cbbef789244e6d14b3e6ba96e02dab97b72c413b221696f6476d1cfac41dab1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_41 : PLift (MO239499.linkOKN p1072_41 p1072_42 0x48f8421a8ed63970d4b4360544c0840582cf2f44ca8753489f9022d1d32c1904f0b92945e0c301bc048e0b4a9bbe5707ee4e1b08f90f14a71cbc2bd9d2f779b3faaf30667ae177dd0deb113d970bcb9798a06ce85bd06725551f1795ed350b2c67a86eca54cdf6ab664de4865ae51a7f1836177aa6b312ac6fd1cad02abbced04287dffd2613a5dbcd21640f1112fd9bc4cc826811095a2a93d15ef3b2d844b926dbf08d77300bed59cbaaf9b675038077dbc01a5153767654ed64908e0db9f52110b7f5abb545e66260414492aa83c94667ece6eed296533a27e20f2f89326ece1ccf0e21415d9a5a38a4a152f87fc5104e8c5281d5d6c98cb170ebc73958f614ecd01dbe3d5cb7c08a6def1b7e638a4eaadc527645e46453259aea766c46e2d4f2126e6d59725460ad42aadd871790d257fd06b718442f284351cd 0x5991e1c1c7ee977a2b760d94c49bea080384d463ee545a36c7990b39086d95e601c2652e718f4142f9775e962cd5a7838699dcc54c81adaba7c5a3cc33271f9e82adf02ef962e1b9f07e30affe45926891dae1c479cb9340c5343c1b21cf0a7c4cbf3a9000285e934dac31d3b40454a54e71c4d7d95ca17c85179c1eae5895884916eb711f7bc99fc8ba646753279027512bd585c5026d5855de260c5e373373b500717454a647c361757107bf879fbe0f3af8fe816258bd22a5574d1784b4d38c422a065b4c9b26be007901273843790dd97388b4b63c33e3877e9606c0652979808e84005932c9c07d08614ddd5839c8852a80f9f0ce9ffb5cda924155eff013147651ae5009bec41a585457c577062519c9b0c34f8bd19e0b8f3efc07fe412f2fa9a1ee402d5801646b5caa994cb8e946c50be0fb7686ddec620a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_42 : PLift (MO239499.linkOKN p1072_42 p1072_43 0x19eb70121d1bc3dffeafdf1f38e1745753bba5e51764e1ef12555c64526da455b4c37f68404abadf5f263e876f908b0a760605a6bc2b89614f420f215693f5dea745cb60b7e890c1b2448ea3a3a8e559883856b6a9d0543fbf099ec444e5f5b05a8747d7a254bbcac0ccf531207c9e3af4f7f2417641330f48e236f9597010ca0371352271f07cc976110e3da4205f25e62d1c990a68bb53a07da1731922b4d1e6dda8305fb140433b403e0c49ed68163c0436844b036ba4f9b094cab013ab2459cf3d90a3f08ffdf2996b255d903113f76a8055b575b34edce78db848256adbb2cd067f6834d2c4a5b2f433d4b8c9f43bbc50e8630f58efda094f6be62203f02847aa0f18e45e21c54227001785d66c2bdd8d6e528877109c599c92ac803059738986e5ba88255a896763475f6346c629b644bb769850954039b556 0x1c84949d96ddfd8dffbdad61ccf469407322d7cf9c7db0a75f53b156509d565063033abd951808cac59587459b2ad86a6fc98b28e394382a1f68bc6d7249be183bb0c953f77faf078e78c7abc4998d724940207c1de4f6f8189a6a1cd627310e5e4c0dc64ca6a5dd56396d7bfa52d88ec1091ea6efd86fb31172d5f9bfb2f02a171c5f8fa46d7c5b6255b9909b37a7c93ae9559141607656a661b90b39896f90809e72d208f150ef1c725591d6705ef518bfba8ec4d5b9b218dfb018d9fdce96be98977bb303b59def366aa69e276de9d4fdbdb80026d4771043b0074d22c4b573e0d6d898a5cc9e2f3850a51b796b492d550ee3028e135edca4154aaf423666251a36109efe801542808b53ba3d2028abf95220d085f556f6662ba85328ad300edd9a089c2a1f153dd83e6ccfbcfd96390b55cc8a9d51a5bcce1339 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_43 : PLift (MO239499.linkOKN p1072_43 p1072_44 0x275e76ebe75c5675d7812e07c1f79259ff5ffae6ee7d7126f190b73626844d0f3ab61d89f33b82bbae442b8837f85eae281ddc10342d9341fba98caf926cfeee57c209f8b1cccb076c794c5f99ab5f4b0371c88aa86fbb9a58bc620c80c366ed9ff8efdf0c31f4e5f7e2fa13c6135ec7b6877bf89a0e4f5b29e1c31ad7cceb9c16a3488d970a31f0d5f6abba5f81641d11bfc52fe54be1bc39a6c44b97c7d259d7f9394e3eb50157b8d6bf433d609f5fa6ea9ab1a7f0bb97a10c2293a4332afc4e1df2cbcee225fb63c6840c08dc5f4c506c6a108c67ce61ee7f22501edff5c9753f12c62867482355f4be080c194d629a911fd8345744b1c5879c6f27f486692d0ed8b012b89bce53c9f6aa64d7d5e84d442b0b8d1a70627846c75ace904d15bc92e1532f554266d9940c0e51d5d571a8309bff7e7 0x46b5038eabeb04256d54d47908f4b5f969adab0c13b9c7ded6780809085bd6f50d75569616504d6be59b12e738bb66455dd69b1f02acb5195732bf81d5259f502a2aea5ec86f8e4462f95b0cda790cf50e0d3bde33a7b5bdbc2b1a1d935d2bebde084b43f037d8654a9209c273d4805706951f6b0da3a9bfe8637aebfad0a62976df4a37108215613b857968c320ebd8460dfeaa126b81ac51ee4647d843e8e5bf33af6b63bf4c96d5281e5ca3ff9e2d160af244c139d0fa1fb0456f1b023e14fce598087ca320eacabb6c4982bb6715964253a121fc4a577dd885f67c1288dbadc1abd24caa0394a220ed04f8af6e19bdcd6df3c6d7226b7baeab7cdff8daab70d25c261b75b5e4bc65a0fd88f187816bed342ea7a5db0dd99d57b84596d0188e3afbfd0c75818490b0a95afb9b045c05114a1e35f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_44 : PLift (MO239499.linkOKN p1072_44 p1072_45 0x5dd7fcf85b12e5bcd197978768cd4febb3453f924ded0461d501266bb14b3ccb148003b9f25cf94d7211284b91e330090785a60f1fe86a04ec0e573fce823acb57b02d9ca00de14c2f133a2a7bc8f98ea6d5d9153164110eb58eaea7b4a886888e521c8a01083b4e31da69adcc897cd4e690917f9540c573dfd4bf4d7aac1e1cf34dc9ba22c5913b1900243c6d0f4187f01f46dabb4829bec17525d4768d6c429dbc6c217e683427a6f0c50981cf344a6fd1f16326b68c1d0e19a57a122285dc0ba7efc6cdcb92d0a6a520ff5829d2623bb24e535bcf8c0983744f42d0109a33b96f668e56bf5c886df106a450ca6357278055b43d793bddfb1c0e254ebd9206e1f83dbaf037bfe06350a51a637b6a0bcf89f20e047588bec69ebc8d5ff7b4ee8aeed81144528ce8b8697def8d7957b933f5840b7 0xc333069cb1e69e49e519a32746d57804d7f1f71f122fbdfd79317b8126eabcb688269f6d1164cab78b308f4f8e26aac3c8dc8eb5833156dcb97bef2fa6384be5dd5c72f364c279fe69ccd714eb353dfd3d8a766fbb38885a52fcd4efad0dd14a2378f37ad1e1fcc53a723b68200b1e013d9839d164030d98700e87bcd8dc9563f856a7efd5c6f334d80b0221e11993e78f7d5c6dca3e182d150372177f3a855a78ae8cd329aa5c34ae53e7ac004740baef752dac01241cdddeca70c18cd836a94f071949e35fd7c13b5c4acf053dcb9b93f857b0710d0b45d26f71fdf3c5acff0675e5526cc5683efef174c380f2dcbc32bf24cce0413e0795636be9f7a6bb3f6e2db94319c99595df418e9b0049f33c5c08879be3d4db22f765ae037a994187f34ed871c801b693d7c06dc7b905edef71dc3ea88 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_45 : PLift (MO239499.linkOKN p1072_45 p1072_46 0x3c96ed67d3b5d1afdeec5e3b2407dbce5f6df76db027ff414df48b7f0068da7104d7458419c58f7f5214a87a1d69479110c8c7839b0d22e7e031607d3be8642b169feb998f9cadcaad77e01206625f07ca1f16d1faf488b56d6940bec346822a43ad43a77d37a109373c8699abcae59ae3a79913e8e34ba952fbf448f38f2cb1f7c278834c69a658feaafce98c868d8122b80efdd9cb3978ccfe48ca357f37a362c49e4b6702ad75144f8f69c140265af099024521ba9e3d6c689cd6ccbaff5f0fc37fd788e337c459f59f64dde3c4cce483a5f9ebca0827188d47bdc8a56534f6dbea7781e26a1caf5c1b6be63b0a72b7ced2b1795310b2ced4812e805ce652a6578c4e776ee6dc9030f713f8c57eee1faf5ab64a81072d963a11610da36f23171493f8de8f1e836062abbbf97a54a884c7 0x4d7e338e379a8e997f0c69dec76c5c2d244fb343ae291d0325784235629d8eaa72ec64a6f7e5e0aeb7f66f4947d69baf215926123ef29aa8554a44ccaa71d0fa720241c306ef1b39ea7074713a83f9b88ec65a3cb577e3e22338e854249f6940494f47721595820bf35b8df396d26919c686fccd9cb05833169c58ca49675056e664188a3734bb4eae28b8d9981caad261278d47d45942f669d8f62231dda2a48e1540de74a862fa2fc9c9b393e1a2a5ef7b8119ca0d27cf2288f82071860572b942d67aab1db390774c24fdd1e4ce61fac71088564b534a052a0fc014b7501e521113f551ef150448ebac0b95610e681f1212a934591cd368fa5f8e1aca37bb077af4fc3e4ef5b4de13c24cc2a5357e6cad3d9ec0fa807135199fd7bd0570a8a38bedc7e696e1ffb2468308caaae6cf3f78 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_46 : PLift (MO239499.linkOKN p1072_46 p1072_47 0x27c646860d7704d6038d2da72bdd8ae4845d55953b0d2518a21a0c91e1400b53708d66d957cdf356a0a3c6ff56b33a0b230c333f99568a3165eaaf06f7755cfc7038cb8476f0b43b05eb139fd55d455fc8945d82fc89c7fdb075a1d9a8df281c2b5635a206ad1b96a5512ca9f6369e37fc4201e5f6a2c5407f911a9cd30ab058619fbb5c6fce574472100601c1e4c8b3420d5c55a6edb336835ab3eba4b013a3c1da5cc0c895bd6c7d95fb601e60816aa53e02c726b532d485bd27081996fe20c15a66994639b42d2a3339ebbc3c420b0857e1ffc58fa690f268574546a32f9bd9739fb89597cfdc1df2658aca034630042df890b554353087a5300a25b9d44b3c6e7641b65c5d460f922e0390eb57e8b5e7d34e9c552c0893cfaf2ad0e910f6338bd0b5bfff4b 0xa4941cfa319e6b1fda8354406be35557f54c93d2c5b02d14d64abf91c3614fa0498abe1436b37d938438290f103274fe47ac96c711f7e1307f647739ef0b1b9e8c6288846207cc5e9c44bd33358e5a9340026184805e3228483b24f9db87d5f7d56d8677f860c0d59204a99eab51475427f631ca5813e263ca3dd85777693b276a8854e65f5bd6384ae2a3ced93545d699344877fd0407156fdc088e3927ff14f486150122fb8f133996397ce4294c31398767dc0c67d9c8f9d88a35bbeac9abbca96060e38bcd8d6cfd24f864038700dd12caa78ed08eae1eac851d729f8c741078ebe32de7a4ffe55ea0fc81a0ed7b42ce3aabbcf590fc07a9bd9c5507398a133bb865411ae9eeebd60ec7c941c7253ae499979d17d73995019dc6746e9723bfe7128633ff1d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_47 : PLift (MO239499.linkOKN p1072_47 p1072_48 0x232f876987160a190165f6bca1949d40d7c8e39f73c63a8855512b1a048fa7a7d55ed62b642c51cba17afaff2fc03a073662b1598a2151d92510d1af97276bd35c547c7f67c569c1a94a6f96af28fdd05e750ab54b54cbbb9341aa0711eec327f0696b38de5c68cc50fe9e606b22541b0815c9c1613a10ac7701c6681cc1e630650792573312548678e6749a55f2468edd20eaaf7e6fa3d16cff8e887f6e58b56c2120520378d92f11e1e22c5bd882694c16f03544c59e4f1613d63abad8fe232a910043831bb25c7c03bb347e0ba9d5b3bbf2d08394af2f5b10724b993bae6048184eadc8a7c31a6e8439e9b21dcfdb3bbdef8d246090acb3aeb72a0aa71afe504acfc58b8da4cb75da34b879d21703d7581a0c459d1778861d9de326a2638ec1dd7 0x2ced3b593cdf7b1d0d32888d1161ed439a6849b95dc61ed2ab4d59180442d1cffc5e9e4694b46867ca388c8955f36bbe079c94f0435d9aa1b80c3f1ad2e8e2fb323fef1852eadc8a60c9b7e0e9ec9a67f917fa822df42c14803dd41d8c83a494e9cf4c3259b35ef4e28bbf958c49430af6d13e04e421acf28a45535b37883bd04333a6b73d1113ae6a53b81d0022aa4c823f1bd52c066156850b125026b3df03e8b3d020a66d8ae50f6d6e3efa0af31f48df7892b7c08342fd1cae70d67f41a06f057a227571423c4783e2751f33d5f8ed80c55fb9046abefc2b707e9b901eee9b770bad31dee309634290998ef26895f37ae0ef329f975c55cd618f545463e19b7c923d0ce7b91a0a554d7717fc55d20957acdb9d9eb5585a5cd3e3c60461b43eb65 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_48 : PLift (MO239499.linkOKN p1072_48 p1072_49 0x4c0ad3284b2d77222841950d183cc2bdf4d690fb4265b35e472c1976cb142ab18e6124db6a0a7f29463427c0b89d31b5f39e040ade7cf1ad60d1ef9c4ccd95eb319f6c1952c07c71ec804d49523d02d08f2cdcc5a9d3a1f32578d2e7022c84f6e290b44023a4f90d6d11b806bb9539149735cd862e42344291e0c09c40daf2faf06f52290cebd22f4a40704508532b8bf36956506f5d57c8c97b4f98748b7af8ddf7c5c304b9cd0d190f16428afb7f3d592116113bd419b33c450d06fd8fe1586e22a9e2f569634436cf9d703dbf303f4473307d51791c8bc3471d02e8726999f5c5f4afc52fed98022b738a6c953c2eacdcc365b72b0a8d8d33c704715d2704076d07b937446fec09429efff7701163d6f39905bc77e79d3be4168dd40953f6d6e 0xb0027ec6f55fc56a3e746d5d6cafb21b9a8204cce00eebd76d1f268f43a885e763225923fa63ea797d7813546ca02200e0b87cd38e6231a16d7e5e75cbe931f019572590de87329a4bb1f7a7461b22fa4847a004bd3c7108a9cd803419ac41b9fecf2c52555a7e4c1d63e812b2c4268eebecaa8ea95273d6614372ea011189331ea3953968a5ed6db78853fd80acd3a62d74e69ae641a1bb530f4f3a92ea7e1d77d374e651534a2bc908ec7ed8f35f1ffb83453e32ac22f2913a127253eaed20cee87d68689a147c5e4ca4c5eabae8c6058cc272cb42cbfa3a90c65cf45280c1650a9e1e8f2eb0536ce4c77d5716c3c30a8e48ad7a54ec2246e337941bf67cf754681f21d396dd8d6c00f62bcff0756f5e40413d03baada419b3af4de453fbe8dc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_49 : PLift (MO239499.linkOKN p1072_49 p1072_50 0x6c4a69cd090b25b529b220fa0c5faf83b6b07d524f54fbceab650c64c064a9be8ff32e831d8fe5d6887361390423cc3bc03b6ab0e6a26c9130183f8939e3d6255b64cc74afe2c6956e9d034108528d6e9e5f207312514e56478e8b1a45d7cd984d2a35045cc653bf6111f7dbdf5d00df32af3d131ab12ed5424a7125ebf9be2d5cbc1b2b716fe7a023fb3d87425d28f34deb59e5621291acd1e2afaf0a223e38a5324c7c34c97cffbf97d5998d44d4922e58fc832f175a0124c0a31335a5816f3ab05cbf66993842484aea21564e41ddcd70b98789bcb358102c36473a0fd18c70a90e861b12faf6cdb06298112a39ce3e64ec473ef3949e98b1acd41d91205e66eca5575d7318e25e88f9ab4e1755b89f5067287d6e6b704d3ee854a 0x924aba71ab56d210e0fb3486e582106efa2454a89fc0323ce5a01ca58690d5d927592958167a709d6759796e68cc0a2f8329863b2a10e1a435f179a9a1a0b6ed89b968f1f60bd15becb0284767c1face03a0211c4f96b61a3bb90e92504894869383a95ce0f1f481bc7953114ba056ae2569ea8a9f9b9b31c9cad49f2e9626ffdc32b21734e3474bff636e7d02702758903dd7fc5900fe1c7a00bae2bda2cb622601d9005f4511c11c3443d46d56d6505e14017a2fde01c6d0c33ad9aaaf03e9797d36a1f5c90213aa2364595ccf3e6019ccc74b8283146d448cbea57203a59cfc5f6a87c482a24df5d00c701bfc264e13c7944752faff012df984713b35dbdfcac88fce1f114300da05f2649d2b0ee16a2b4029940d000b6de446da1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_50 : PLift (MO239499.linkOKN p1072_50 p1072_51 0x16dba3660d5bb04d67323a340e39aee7a6fee8f7af1bddda85df910377441d34ef8b1f6b72abb04c1851d3017c1195cfa14dcdde018900bbf80605d2e96e2a01a9bc0e94de4a99b6a0bc06af15133c8641a548e4fb48cc8924b9b5536ad03cc565f430fd0acfac9f763740bda2aaff61858d3182f010b6bcd96d73f10e63a7f56a18e9db2e79161609d2b8ed2d1608a71f10226b3f77e56a630b31b4ca8832941b17042df09208996e97d66215a774ddb6abca6ef11d0ef00833e7df4d432396e72ac0a464408b24baf2887e2e6d98d6af8d40a7ece2b5dfade6ccd339cf5c93b75dcadeac29ffae0935afc82f4e0b945ac9e37b4e22b18f3579b8fb5e38ca86d7dbc33db2e795efd5e6af8d512c67d8e7077051a5b3904 0x81c4b5aa527ab4b65de0fbcbb16cc6df959900d99c37fe012ba243dfcde4c6479f8e3c513a0c162020659a0b7f323e693de31cc271054161eeff2370596511155d2ce2192d76135581cf9b350ba9f0ceed901e8998dbde54b6f12068c2dc710f6bed1386db9052e0420ae49313b351c8a91db95633914b92a4616d20aeda9669697e2e8eba1774426cb0f2a1eac363ce8989a7760089a0be3f8738e5e267b23b775cbec2f4948ee07b60fe83d4be45ec961f36f979aea9dd9c799708838f59a4c83216b5c5e918747d62cf99eed662db41b827f3f621fb079cace6ec5e35fff824d6e9032987379e94a7fbd7f047729c7bcae8e59c0d8303220938c2bc07135e8a55f118d80dfcac1f86645a9fbc3bafa16e188824398e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_51 : PLift (MO239499.linkOKN p1072_51 p1072_52 0x26773c47a28045118c5131907561f2c85f894e75c3c3c842cba3c6674624cd797dd2a81ebc7e0f0bfc26ba371b4dc52204ea17814c0b7840946e7bcb2c33f7f279f2a44826dd683a9245ea8765f246901a4dfb61ab024a89affbd762dad628879ac73da23a6ebaf613c207345340321a4c52d56475743bb3e6de08bf12bdd5f655359c68d767c8b34d4d7e36f03d860c2ce6d880d3737de66d70004138a8156c997d706953c3dbfffb76a9c2893fb1e2c675812b996205eb6a7bf52ff82341d968a277cdf6e6dc7f6b132c40a27e9987f445099e1247f356b9b518cc671d0df7a557c8f557f5ab4c163c1a1fa8fe41698c169ca6f85fb6c498450f30f713c546381d97a247833a75e868a7a840d79477 0x55dbabf833d694339c74c2793c392a947bcc5226331fa062897f858716dccb8c3b6e18b120e10f9a721c68c3f1dc781a2566a60748ee7823a3d87cd6ea918329c740a87c46c1551bb9970f2966f09672c680e05473effce5016855ccd27e7223ee5ae2a3dc38ef37b6172e3f0b8585e8d26e3a74af40704c76809abd12bb7ed66b7885d1cd98a14e37571418f8053a675fe7bc2dde6d4cc7a06d24ac3f8f4439a338a75b158ae7ac2c72fa4d37558185e25ed4f39da7abf68f32dde6dd7ccd2c92566ada9fd497fc9928e0f3e0a06d47a8ba86083b0008f83346641c6d49d40fd3f3a946e1832c0407540ac70e7599921c489a0005788e4a7613734c8c3dee7fd91320ea622082388618297d01915dd0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_52 : PLift (MO239499.linkOKN p1072_52 p1072_53 0x1e26dcd5ce64c4367583f723ef592dadb639e85eb6025fcfea0286735e6f0506c746f8dcee3478094385db3bfde1e9eab33b897b36137e7e540859aff12c72632a00cade18989f757c375c1041bd76e30e7ef573633c9428c364791534c8f0bee116de30fd492031391641f6d31316cf708093354bd2e9283b15d21aba2b5d309981e857d2c9d798ecf60879c9609c43ac4bf2c7024a56be4fcc5b029dc76957e59a356062b8938fb3c3200d619d78e6989f051f936529c73e7a339e5d2448dcafdb6d31cfc853a17e8ae9baebf4db4654c803e75bf473a55ef2fe87d1056b5a4cc911dba66d34c4061ef760911cc8a7ed5c8febfc3e89eb6aee62a2a03b6b7012c0eb7358bc30342eeaeb41aeb 0x1c37774017033fd8e537dbc71172c73ce22e01f50be6a839cba2e846e179c15935f12d2f6835af063f1806834f636127f84bd6581f3fc1c8a57ce9c8d4c279ea68d2dfbb6d246f90ed8159e6dce13ed3e15050a14df3f3c413a44e192caf8baac771c5bc737e19ce04aca7594bc792dea65a09df074867af5b8f5910723673fbae81b74f4a2c3000fffee89b2aee74e72f88e5e1f6be5cfae87825c9c7015e7ad1b9739f644bb52c8870cf620bf1387c55720b5a1cc50f70b0f063a6c3fa2694340b85890e91d11684bbe885fc53589c2ff339023ee2bf2ed89160533027fb7b19cc98ea534067cc8f1e8f441b8cc1cbcd8392b904aa84d19d4c2d8d3cb070c4c8e2e448111ef1d0777a1b3fb61 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_53 : PLift (MO239499.linkOKN p1072_53 p1072_54 0xb9a5f5105584e492bb4031678ffeb490db11493318cc2b048fb6616732ee56f6be3882b9e268460b692e1aa97b03812e00b34bf646ace90196b80ab559654164f91b5af138e72ba7b5e8401dd30133a952f12fee4a7ca5b5593de324f4ea8f877143a62fe854dabdb86b167c9d570aacc30cf679cc13019b7556df12b30727f964181d20ae449630ee0feb4c5c9a1c25c32ba8c343d8a19a9b350f543afc5de10fb6d75d61b49a7037e834116a02432d270c05ddc3c42685564dfc698504837a6c858710218020b19f8d7d3c96d92b07049d229e1a7584de0da3535f11ea7bfc46d96bcea8fd97d6c4ef07551872e72f4fb6b0dffa7b16e8007c54da7332a69aa701c584c89f9d1b565 0x7ba5e3c7114a242a622229001653cf0fba7a688ce8ab72677de1f07dcc54748c04edc5cc60d2e188c65a900159169eba0626b47b64455cf4612fdffad36ce4a378ab9b323e846bcbf2347c72c505755b2c651cb1d463c22b4d5a7ecb26bb2affc131d33f519cdae6a0a83cb420548ddf6a656a6de06cfa0e83a50fd24e147b66e21aa76042dcb4303106f70423148f1eba886044cebed078ea0ceea889cd73e5ec4142ac3c4a27b1734c814988c19725bc90831a82f8592b3aa19cb05bb15d727e53ab90af36c1784c9dfd91ca2b589144e36cfdf11a036307e6d6bd7dc749e79eac846f1bc66f29750b755a4a7dd6e0dcd698cc69c79333d818b47d2e3066eb0dad3e61ba16032a59e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_54 : PLift (MO239499.linkOKN p1072_54 p1072_55 0x3bcbb0a67ef54c71b61a7e922aa56a90d7fcf96fd58dc9f547a0cca822cacaae1f930dbf30bcf43b7a17552669fa2709db2584b8f39f2c6c7d10e62a348ffcc9bb3478e450ddacc67768222bd0d3ced43104b2b2e7036b3c82acbba54684f35a1776a84746640feb12fdd4069655ef41f27401c0d01d5031865b655a1c664fc5e27761b798763c48529245e93a53cdc4a1d84fca0c3d489641786ad70138e890abfb156f1ffbea17ee7f3b3b52f4549804fbcffa990442ae4d85e83be865ea3601f4fabd03b152e91ea65f0e6f115e957d2effbcd83372256574bfaaa000c10067fab68a542df00205cd7cce19a5764769f3e208a85621ef9c50c57a58d86d6177f20e30c059 0x2ac341f9766e7c4909c7ffb57277c3a9d121470d50b8712e5f35d09db84ebd7d78da34ee6d934c3a1827310e84bde23573d60934b95493458223b4183744ae02d701cbc3fcc8e956ad0e705f578cf034bbbecfcefa3624af3e756244d1232021f41bbc1752942800baaac52fd07539bd7e735f16a4a26dd410d54de88a6319edb3d6dc8e8677125ee704024dbd223f9cb33bd56c36b1e0c26e150c3e73d62f7df5ce9d2f2bf188256d3dd58cc70fbf7234fac14f74eabd4921920f3f49c4a811889a3e33c3a946d16e2f536a81fc5d225fc10d598a6f3ac8ad1561e91bd1edc40ae818e96e6510822c460b402653783e0636e3e428d416a7760e50f09c917c5282e1371f24c4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_55 : PLift (MO239499.linkOKN p1072_55 p1072_56 0x339bbb74b08322a8db906eeab2b0dcf351cfbbead54caaea0f5908835a0e52f623382c58f5ab4ecf1288102b543b2f3a0ad11df6589a4c99112797463c4594faf4154dabc4d23e2cf76d9d74587c65c8b7893f1d8d1ef5a193c170263025e98261ffad4eaaea43747deca0de686d2191e674e0fd36838906ba92808facb45caa71e78ca397ec418cdaecdbfe993317143d4e7aaa05fef9dc5f3d561a728eb28fca421033ec5e054f3a711c844fdbe3cd1baaba550a25e6e8b07d67a0f1d12ffd5c281f4fb398874ed2070c4994589f14f408f6e8053413b0477228f9c08f0f0555eca76d3dd739aa6509744d5d4a8a797ce84510c017def2c7d0303a2083a1613c5c6d11 0x7068f3ba0b00ad8df9f531d181c5984a8f2901602cbceca2fb7026e2a6f988f2bfbf75a0b15a9058c6a4332a304cf1b01c066c741878319599bd85f6ab55640733466e0cbd2c4a84fea2c33db9f814d3f464c3d97e0d5a28190e6123ded181f3b09a5af17b16dc89b17d46172e7d3c4aef7f4c4c60931fbc67f40bbbe9ed6c01eee64b8c1635618226cb39a88bd8f0251cf2d70d76ee3d20862ac66402f2657f227b11715ae476589a26efbdd133ca2df4968a5a33180feaf9e9f84e58f5bd0ebb45e573a97d2f2a6c8c6085f17a7823f5329dd0513990bde8e1739c3999493b1636596b37ab0a14fea8863a24cf96049a458d691e54ab0e5db79c7edbd3602e83f100e4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_56 : PLift (MO239499.linkOKN p1072_56 p1072_57 0xd5a87c785218effb981fd1db9914e50798cd489b5cf5abe81288368366abcd9a41c67b610ec785421e2a58888400bb8d11654077299e919e03bb53718c7ad412db00f7509a26fd7cb83dbf0a55f634c7d6afeca4dda30930fb2034a4b5babb3fa269485ae1a6ee724080c95ccec9aad66702069d24bb62b7f59ef12274dc080948dd58f0488c1a9601cae383c1ed95265a2628e0dd913509f99f46642a217ea90d349472d5bbad7e27b7d01cd589c60322a002af1b17455b9604ff67d3b147517349229afae0fc39cb7b614d8e816c18267fa10e6a1e905f1fce6fcd155388c9d7cb2f41111c80192e4bc42bb3bcd4829ef5e2d104fd484a8a149494efc59fbd2 0x1008e778cc2d3eda48cea5cf484f5c2524b80c80944db2ae78348ce0f8183cc7fb00813bfab5f2eb3229c404c84b40e9d080b89a76c0a7b71e854b88b7cc4f1541677b490721dc94d3f9208e73929143502e7cb32acdece8a42c09976b34be1cf0880168b4999ac3d14fca624b30e6e250cec0de366b5e9f1242118060856a66defd17286c2a259f4314461c4f14a3ad657c1f00575726f2326eb49ae61879686e9eb50fe5e6cd71c5fa2ca5920c845d94d5a9030e125cdd9d724b9fa0d23d2051280c4ec5ed23e46330767d9a5343fb153f09a5a0d90269778abba56674bff6cea13e2b7e7f4203c825b52fa316d9ba0c0f3add44a07e50efc91eb3f9c10fa94 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_57 : PLift (MO239499.linkOKN p1072_57 p1072_58 0 0x61abc8941d03475aba2d0689da8568da7e4133e0aafc5c625ffc48002f055c801427a8866f5e4b997f5dc1c13361ab7dae7053a9ac87a77c8ac1155eb1b4771c31b744611284305234acb17e03ef5effc2bfcbc427c8236b2fc554fc89c9c1680d48a4bc2c620b07d1ea5ff91465cc2d2da2282bd05f1e05e862349696278d88259a2d5d6ee6604c39244fb65a6aaf0c9a92d7df7225170f7eb0c44ccb640205b37f86aa8feb8c677707be32953ed105901dd7dd0eeb3c29a055eb15f2dd6ed8474c2fd65f806f83d7186bae5446c6e0d189bfe28f935e8f8b14c40f0986f07143e4705b998b68e7a99f431848f4b851093a92e9519677834c0fd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_58 : PLift (MO239499.linkOKN p1072_58 p1072_59 0x918251a123750f0d08542730091a26d9566f1baa41865bc7d10241a9f1714193b11caa9b37de97c73e5c55493f4ac162c8442f4afbc988254f57c3c290c84f0973eedab0f51807d3e49abb4cda6c009d8dbb7fae6b2a60ae5325c832f128008f7854a924a2892e25dbf6a2f32985da525580aaef3ee237e19523971b2d9a8027c0aa1b48ae95bf1efbe059454869dfc07b20f25294fe2be72b3744715fb977ca2d0f038fe2e504c8b47504cb93ddfb68fc93e78993bc24ad3e752303ad90cc7cb4979772862fa21858f35c97cc69069faed3729d64349224626593c66d5acc940318b754db5279753b0a82ad611a1349871b0fd34275265 0x2ab01796c1a550254e70c8e551581bee61d2013da167846fb82574aab4c974071b04d862734c7aff903659a9816748bdca17235c2699494da038a404fd05517fad4ec1037a62f58f65083105d52c95b9a03814d9ae79a3c23a2b42075f477581881196e3b84b58e3cc95057d9ebb4ce97c5dc25263a3a20685fdc2ccb8a572f67166d7dc30fce591e89834a7869eca31fe8df8ac2709f60b79261652153ea60c1e0e10a6bd7bdb6238919774d8d6e3b76566d1864926036eef65b3d02f0f3db201b3e00a4b7e7890fc1434e6af9c9c3d3710910957f87728b0d45f009613edb2c0a8cdbe240cfa020a39a0146a1eb987680160a51d897d76 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_59 : PLift (MO239499.linkOKN p1072_59 p1072_60 0x2e71613754d52219671d3fa75443c9d724574f71d858b2a3aeee7652adecb0682ef1ea94e46487ac13ccf0026ca327e29270b66576493a1e85ea5fb3f4bf6039b0a8c9a70ac6b117a2b1185a14c19db38ab14a7fe69812df6b8d24893bdccc6640d27e22c3792c22174cb26c1ce13c5d6c5ecaf637ccfbe4c1197da6e926473fc5f9ef8d5b85c257e8093cad041ad00fda4e9e3c55845c7f0f4c8f55d5ad9c2701ae713be33f470227be64b5028d3a82af9e064b92c217142688974f62a88d1ce8966b694ff770f4d18fd3cf46a7448121078a894dca76cd3a0e8bc60e3be453afeb8a683da3c47e5a2a3461aa078e18ec0315c4 0x55936a38f1e98b3c7701acda333e6fef114cb519b59aff05e61d28aebd564734a24d13b862ae3ad961c9c1f0d9d240e8788f670c920aacf4a8377a23b307013dbaa06efd04e888fec3165b8b559a722871c78224514fefe6c79abe50e512fb4d59a8e5b0fd25d1c81bdcecbf7fc56d7adba2dd601aa5819be29f8e703eb5f3f9abe3c300733c00360210ce7de34b81540e9d215f0877d6d652a3991473163b9978b8a3210b74d51bcec5145fd28579038ceb7d9593c2fb1376dbb7dec30a6391dbed59a4120c057cc7b6c8c56f83cacaaaf679cd7cf773d7b716e3dc80e5c734f22a5eb053f99ce201015af278907b7eed2f156f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_60 : PLift (MO239499.linkOKN p1072_60 p1072_61 0x862014bfda873893b407adc4d01adc0f802ada8a2df3af3c50bc07b59434172998de8d19334796de6e883889798b5cc39a5f29423e2fd5d186b251f3a76700dc8b6b107b7b7485473cd57b086d4f51b4d138e862e1c29fadc1c82eecfb08e72290afb6228894bb09c4e972ce4247c99d15eb0fbc419c9b29c4428cac2b5f4d267a344f9fbf1fa33686f151ac52a82ac452e15f56ea6541b69ef9b3f9a63b66b4af3bd1caa9dcb53c0c192275d4a1b77deec9b8144ec1bf41103b53e43bd21783ca0b2eebbc48264dc76306220fb325ed0c737e42ae34d7dbbb2982a0158bc8c150dd0753191249b180a2b56d40dd 0x191cdd2338e30b5a8f462c8efa309511942cf31bd4994f99dd48dcbb55fe16388b45328454bc665ac77006a64c814c97fd5c60fd2077f75243e4da64538211a0df71d250aff3ca39d2f877798e291de3a19a4730a315d19042163dd2b6cdff63357c74a06e90154a1ba503ffbddb9720f2c9d0629b272e84a6a44a898be2ec90a27d98f118d48ef0bab8dd8bc5d2eab36f584a87d93b4a97e98579d51ca882ccb1e8ea4c3bcc18b3ec7eea39813e42b46ace430065c6899fd1ea58059279dda70c96b07a5a5132515ca4df209e3d40773b93c903d793f9007cbc02eb20701675e84ac670abe231dfaf76e9f9ae109 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_61 : PLift (MO239499.linkOKN p1072_61 p1072_62 0x35902fa7f35a63a687b4a369e04bea779be0a0ce748b31ab101d121309bc8423eb3c65b03c7f93a4cddd567db9dfbcfe0c152845d1ecf8460be28c11f703555bb1f2547a370e741dd7e5faaabab212d9725cea3f56840d4a9a7e4ceffc2c73e996a044d1af17e273e028b898a263ce7a7d80bb442c311808df625d93105b9a920a2e670fdb5cae91f0e1c815044c95e122e72e312facd387eb379cd212a793119ce3f6f685d84bc5e9adc4c569328e4891a20d596a62e5ffb3478c3831c7c5ab7ec63c7bfad8874b64b036947c49d68c858cdd654994e4a4194d0e52c83b02a1f0d24aeb459a1be4c6bf 0x430458e6b6c7917f2411e3b1e444e75d10bc03a22f44db5e8bf67bdec1d5a30869cd7b8027dbcf963ecafc89f090a9baee34a354cc9927f8c3872509f813d3634f425f6d47da2b792b4d686a0c4511b90443acf04cda12a965595c0733dde1571e81d474617292f6a87ab55b3de9d6a3ee75b996c69fe2e22f78a72b65c5e1080324a1449b052639cd71e26d37c045c3a82399262af3fc9efdef1b1142d95f67524f490c68de2e9c1b8049b6af37d5f349230072be8f6df76a49e5f5b6861b1992a97780d67c394d17018e11af07d03863a8bc09b6f209371105d4a14e5b347052193035ca6d3a74d6bd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_62 : PLift (MO239499.linkOKN p1072_62 p1072_63 0x1b0bafead024daa88f653b4e041daa75b0acfef669b6437c29adbf9852fbe462148f951e636969143db04430f0041382369e320fb9131cfbfe98163fb189d1247fab2cec99115bed4b6088add633161b2b778c69a00f6e0c9fb1813b99df6a3f1f91d38489b8aa5226babf6ee0a9489da1392ebd9327c42fcab8cf11961ed3f5882f14856cfd04e92c8a0b042d30fbaee57f999de82962ba3a43cd00fa66024a1051a44f1f6fd173dc69d9fae24810070f86f36b53110e918f76ddfe4226611008b7adfed7b37bcaba67ecb83495de894a8ecbf35c5547bc502b9227781c577163a 0x4082ef8247ef93d42e7e219c726d27012078d9e1f933552ae60c2fe3671162bb4b0ded8956bab152181d5ebcfc29d2c9faa702b07bef2e3914d4ed3723f5f90d79a2dd27da5c6c15d04ec76c83501b540e8fd3ae1b2965d5d2115307164dd5b610aaf20b3dc3784334278643d3157649661facb69eb1d6ebd283f816297e3b51351165c278a79ff3d0a5c1e4f81a150d1ad2abb7dffc13465a3293503435dac7730a35ebb3965b01b6f555c05609c40e7342bc9c3a7a73988558bf30f24c2b5facc2f619c100fd5b3ea4009e885ff4b317b2bc45761becb37b77fa4d74a3fe6476d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_63 : PLift (MO239499.linkOKN p1072_63 p1072_64 0 0x107b6d3919f85bcc87c6eb04eb5ad74daa33150fc0a20e0c9b23cd5dbc38069105c955e564f67a4f0410ba3c5cbca363590f5533564e8b60e432127615ea6663132b9e9e0bc59a1cfd1e1b831a9ad2fe6d64ebd614273eb447ea8513cc0fcd19006ccb9ecf221cec132701139bd8e297b3a2eb36c2657d9e4afc552075121a77739afe399b5bc9df5c45594d8f107582d0343ad451a66e43cd748b8f1bd40c80939e7efa4245e0590400250c6264df777919d8448520a8712b846e1063c6f372c26ea62c2d4129a1f158893f5e9113489612726ba3cc7394b8bc6914e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_64 : PLift (MO239499.linkOKN p1072_64 p1072_65 0x7628d7aeb03c30f3c6f1d7bedd2f08dc49c5aff3e2e39d5b3863a6df0de819e8191095c4a1d43a0a43f0009ccc3051228b369b113f668e63ddffdadf593f2354078a5c4032314e32fc42d0108bd2327b15edd359fd90313e97e8c6b4fb276cd72748eea2ec064ecf356e2b3f97c44d71a6f291302399e9b471ff7c11acd413f8a3018fdfcee6075d3542486f088f881e90e6f515c3b5d0a4d68479b88ce0da4011349e9efbe06d96143734201ccc2b8910bd2db32f48b3834f2fb172495930fe61ca312f3a3c8d908b653d13d408e599 0x99889411010775918f8b30ce4e5b6742c25c13764359220269af61bfe12f77614a5e0061b0234b1f6aee08031bfbf0f0c672fd9ef435f71edfa89c398525249a885950ee9376f6c080b799befa111069b99bb70a031e378580a2910b187941c5ed1155e504a147a1ce062a2cee9894223460fa85b5eef415b28ca76bbbb6c57a4df10d777743159f47637837c6ff3b78d96ad500229b9cb15b30c567350e3089e13bb0747dff1d5f585d5ce201b21c5c49492d985855365c37fd0b3bd0a897aac672e04457f879538c5094eada763c18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_65 : PLift (MO239499.linkOKN p1072_65 p1072_66 0xe8b9eda9fd56a016c14d9f400981eac5c063b34afc5315f1168ea9d8365f356522f0a0e9ac89177b8753ea6f48dd535d6664e992ac80d79967c518c4a609c702da8547b08f73e9bd92ded313bd07c43e34b52330910ee0f89991fed266b0ae3c8580702abc6d0faf54395bd949eec7e7d84c571e4c2b7e2dbd3ae52582d5768bf73fa08708c8d4fe8174d8e6632a84e68b66c8a8a8c428c9a47f1284e654a179d9baf6efea57226d795508f93604bb4775f5f9a2c8d2c4d25d92f297b4504463f9d48545377eb3de39ab8c93 0x109e4a270df66525534638cc8609170e8aafcb9530b67b67f883bf05f40c81b8d94c7fdefbd5609e03f6e08ccfb9fd40e6b6174dd30b25e226d72c4c65ae09003dfffa24c3850d828cb80854e3bfc3e560daf7d7130de0f0dfaeb85c85dca5195fe448f1cc4a791d8bbe8c74b517e59127a1638484e1401e899db0c0fba10950953b698298891930cdb3b0f7a305e95b9c9bc1687672051b1d7238c22e8d88927f592346de8447929107e1e2800b49766350cce8c1c6c57cd79f867f87977e8a7318094826c9e863991ca3299 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_66 : PLift (MO239499.linkOKN p1072_66 p1072_67 0x1fee2798fabe1a79ec6650471a481b91ea3540d65bacf61fab4a1fb65ea92323b81faddf923f007fc88d5e34c24a14f0b50fe3b0f49025a6a494c69e746f6a7f33043c934edec7d2e98228e0a05d136fde4eaed485b0600dbe07837cc4b538fdb5a9675e5d6cdd922bd1167cf42bc11c5e1b94002562d4e92b70321630bcb6ed386b52250a72fa488b3574d6f849b8894e20aaff03512f281f6c944e750980260b4e9566c9fa6087693dba9a6e1696f323ab0dc5fb72d99fe30fcd362fea7fb9952f8659e6c80328af4363 0x13e3f41d6ab657d7c1cc0ea68839a1c67fbfaaeb0f7cd4a7b3bb5354a27a10bc2616d1f24e38221884265ba92ee8b56d268cf9e10b9666f03e2f54e1a0de522c92a969bba6b9b137a4d5ac2a7d4e6727a64076ea0b5281062eaf4ab3e0ec05049e1a50fcb64fd875d5e19eda4ed33204c5ecfa6229875fe34e3739ce023e07aebaafc72262fef30149e34dab7146b0a059e8950727730d2495ac3b4bda093f6cd5316e8e445c0ff02806283f18ec56d234542de3c4f3c11dfa19fcf105f2ba7066d74e9974064705522f87 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_67 : PLift (MO239499.linkOKN p1072_67 p1072_68 0x3197c1c1a6a905e7d8007c80e628d966e6c6ffb448402c60927aeb9da80ecfd90fa0716979cdd05a140721f928637471a4bcf2af4c28cf9354ec68925761be4e339134ec2a6b5ea221ce8f59129c37ea853c49f96d0392ebd89263f969e7d9cef9313909c6a769671cecb3f950999145d5400c02280e6ca311c0fe24dc343fe4714f3002b5e279d48b31916ebe4282412fd6d870e829fb8bf9497bc59c57831b69014658e6d003deccfcc16e7d348b3c07e50c1f8b5838a3e7ddfa171bda3fed3ba702d9e29359 0xb1949773f9b1e49420f6facdc3a9633e7f1a00cc1c877ccef67698309ec39d5fb182aaa5355119f0d0bd3660f5463626e627bc7292e135e7013e2fe89f588229da93e679308c6426ed646553f21c032d87322c3c2d32bdad70ba01faa5c11d2de4f1fc009bca43185175179c38c0c06dbae794e247cab1ad1985a02a46a5b422039c92be3bae0df29e7347360c1ea98b5ab84d354527cf5f3f7e608ced48735bd793b1f19ccb2a803f35ad3ca9659f1623283ba36c7889009e4b062882c6395216725d3bce8356 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_68 : PLift (MO239499.linkOKN p1072_68 p1072_69 0x8d0f05e2899cc4b3f0d97021e7409eefa890c8eaf2b5ded1aadd681f7f2633d5ab3f67cd8eaaeca8261c7a267e7873ecc7a9858e5fdf7530d1e7a20c59595dbd5db581073e1cf26a3749fad7d49017dd27e8251725a8a2336d18e13a9b8900734feba4a3401925b69f499545098f8b0c1e6f3954beed0b04a9de66b15d6db8a3b8f1a23dc36d646cbbb153dd8ac0228a5d9cda694ae23e6add5f5e7972d92545dc684f2aa24e3d7cdf4231c964f7520496856fd4dc0479b0cc010af442fdb 0x102a887fc91153909a5d94bb574dbf1d1473306dcb74a1185c15e90ec7de1c6d8c78e84186f4988af5265a901f93a3dedcdb20b27cf9bbbb6dcb415604773bed34b29d7270c710b4b232f157c1a1dd9568068a950881024cb7f46f79a66b2bb05179dc77f71b3b2e9c1a95f1eeae480c69af664b7c15b23fead0e1b53b43d09955d31a27e3f487bfdda9a0f1f9cbfc782f4949aeea25cb7adfc7eb315102b4f2c3cdd699153af8d319eb5b328d3144d53cf7088328cc32c0176b28e626a7a4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_69 : PLift (MO239499.linkOKN p1072_69 p1072_70 0x4d9bae1f6f4b876560c481b46ee2b9b986fd4ad01db27617e2f658a4e168f075b81a4e4952d825f494ac41d5f24b119689a17eeabb5af9d76c828d925a0f17ac44cb8a11535cc61200184804bd5a69262ed6516991234aaa06d26915339840870c8a838dc669bc6797a98fe1ebe53763705fc71865b8586ea98d9d658d8c71af8da138b712a859e4b9142e598aec2d6a62367e80439d1a61861af80bb05ce661e8ba53e59c0f9400895f3d9940358089b2613d7156fe5e09 0x44e9389fde1d07c1a91444d391cea3d276e3fbc66f074944719088c2095650d0e7710cd6bd07c08780fffb05dad873a3470d7c547a67b2005ec1690e9dd8fedf8d66c83e7e58a78d56d0f3c4425b58311179e699ee1441a25ebe338b8c28489b3334b0296215aa599230ca0e3200430cf7edf96c8d773ed72982108312f87753f6128f358db159621cfc2177fb03ba63d66be25b18d2d16546cd4b25876bacffcfa938b227404ee7aefa4c0f0056465f82e4ef4b00fc5279 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_70 : PLift (MO239499.linkOKN p1072_70 p1072_71 0x3db7bd8e6abdcf562825d0fbc9dc538a9cec83c96713a76f851812ac2000b0568902f70f9f144e4a6ba12efc62a386aa221f19abcead86370511d2d5feb6c8926e42280b2e224a449e2d872f015af0e77ecf774e326dc8685dac2d649f32b77d46245215fb411e2e59db94eb11f26ab0ef882524d2f9c9e32744f417641d47bd60a36997517c5e8c876b5b47fc7a7c8966c0432fc5ae96fecf99a3d2f7eea2355d6cbc011d0f04a36c87f9645258328b84afc45cd908 0x1f75fd9f78ae0cf2e24c0178bc9b223e3884ae8aabc4e0fb3be47721f29691abfd126da09a7ee87f10d7cbed572847253bb53e9536d0b087a7371d08562323b18a29c9bc0c387c067bfc115281e4c6b25951432cf97b098144c60156c35863384350d63d307b49ad9992ea8404a3815b4ffb8c10c6969b2db45932cc9424327fc9b13745634fc13c60ed02f99d93b52cd2fb627bcbca208649791cc56e584c3f7b5ec48cafe05e34279c4b5b036b2d04a6c68a8561126 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_71 : PLift (MO239499.linkOKN p1072_71 p1072_72 0xaa63fc9d68714ba6cf865f98d01b9a57f85c164c7c3d5eb2277d24025b1a093a5e2391271be2e59bce03896e158fecd62b120eb7f0c5290d14ffccdbad50f2e4f021861d4a366a054451dc667b61df8345a29e9e4099bd34672f228d17b952e0575c793050587233bed01560e2193c23f4f60fa72a8c5a678d7bb436f5da79632021f00d9a5396fd7ac7eafac016150085cb22e4914d4c40b29fee8af89cf18097de416656a94b97ce3322e6b67ac1c59faa 0xe095629b3319929b476d3467c6319d12d098a2c4812a3491b723d23104c0b249d4f49a121aef9694ef5db83769a2b561daa8cc0ed45e9813cde871de102a7543d831ab9d55e2909e478ce4c310d674cf07222120304db13a632183e5d10675b6ab294ab4b445e2a9011df9df21a385d222ea1bcd61139e26d845fe35b28702c6a82d01d9786a3cb85fd4735e60882022ec3077f2cf993615ca2f12c3c1243a442dd90f73c6ac9661c3e827beda6252b69aec = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_72 : PLift (MO239499.linkOKN p1072_72 p1072_73 0x52e4b21e3ea6e10513a2c562a238266eb1af737fc9db379241c5049d4caaef20ccda945e18c10bb5bc0473b2060900dd81c8eda2f8c5958c0789444b4772d3aec6cdc6f03a8b083fc49e12df26f4b62644ad6460e372dcc8764492e556995fa89969857196be7792f9a95f0fc44857e6c661340867568d750ab159b27877b2519e8846c197fbd710bbe882cc46c7713454ec141842fe634974e618e419282f913e06ba14093f5c9f54f3547c004f11 0x1a17b71c79ba48e38f598978a6b038c2b44cfc259853478a78de02f4fbdfa772e2f93352dab34c560df0025b13399e8286479fa19da73151e11009cc5e13230100b0988d00b3997464b8fad4cb85f4066f195d4971e8156c92912e08e86c5f2ceb138edbf721c090a766d1d4ba3dd40906a3ef1b3d81a46fb1a5739e24c348f7f6b777b7548542af41b9d1ea71cdb83c7dea9edf1612dd34430d215345ce0bef596e5ef7f4f4c109e95b99a73b1272e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_73 : PLift (MO239499.linkOKN p1072_73 p1072_74 0x8c42ef0fa13953e9c1095b1c3a3c037433bd20a273bc5ba4082f50d839c688944b0697b6983e91586c111b5f73cacef49610aab3aa5b5a16de184a830fcbb0ad54b7e7067defde7ba11aeb39d97c8fdb1b3c8e8fecea4e64aa9715448090d41f0972e931638e2e9a8a7862fdec11940768bc9746b9274a180c7e4fdbf541967801651010f551f85ef14544290cfc64939959ddf0e43eff3e1f085e882f808d0aff45065940c5762e952ae03e69 0x8bfe0ecacd0b19c2fade584d72d4e09d1ebe43f521238523a968d287b4db68bca8a840a9254d4fb7426db934500849d1e742c70700eaa03ed50db1af9aa60c43889dbbda2a7c5875d965eaa6b2ea2bf4f72c2c7f3ef39eb0877ef7ea4cc5dcc48e318a9ad6382d1c4ee938207e9f03cf0baa090c5c2503b3c8935673b4e574ce9a6b490aabca2ef709aa9a7bd9fd8c5aefa7254a84c38ee3169f1ba4dfbc09b790a9c0d1bc0c7b316658f61e97f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_74 : PLift (MO239499.linkOKN p1072_74 p1072_75 0x1bee654c3d1fa93713b13e98136ff8983cb3e8064fe57e613f113aa348d6ace7f5ddaf7a259fa99d80b73a08de5aebc23065ca7d3b32bf091f44f45947ab40c31f2055d84a1a48098aeaedc10d4831a01bfc989c9d1ccb9d49465f79259b4a23d9377ccc4611348acaa2013ebac47913b0f6bc9547bfcab4e1a415ac49f6fb4a7f949b6795b37f67779a8205906e75be47303ba03e42e97051a9a972ed162014199372b1b1a06c80a92c59e5d7 0x1785a003e76124bb4bc77aa8b457730c3195eaf36f8fb852bdaba74f36b3d41a52ecc075a9d4adb285f615e01ebc98ca8e0f26f61a9fabd98c80451a97a8c8fd7c39aad08a284fd4caee1be6df6cff500927853e8a8d92398a848da6a8c7fc7ca96db3c09a842529fe223937b59bc23e3336bea7fe174069742db00c3da3ff13ff0b8359ba2b8de33cf5c4964f3f1f555bbdfe95a06af14faa7403316568ebbfc11384d3c12a3a25cdea0e5ef8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_75 : PLift (MO239499.linkOKN p1072_75 p1072_76 0x20c1d8cce6be0cfda99adefb1312144ab693be7242c47352e5bf3f761ed35719a84f4f6f114041d5e82a907fa4b4db633f8794a2f88db3e461cff9e09fa5dc8c5e18ddd13dc4130d2bcb8ff33bb7506477865e754713b2b5e3bbafd784b69bc95a49bf04b0c0c5eb97dd9d107acdd71e20da88b3256bf52ffa39b7adb217281e6314a2e365e089487d8a3ae7c20f20e18517038214e5cccc64d33f0cb2fde6869a5436f90d60d46e659338 0x203b6842ec5797f5b36c452d918af22bfbed9ebdf841fa52a1d61bf878c173c877132c74a6bb6166e57e0666e1dc0674ae72d1def31a9e634b8083649deb7043a54e8692d5c9deecdf9e0cc8f80aabbd2e48f95cf374be3ba8f32cd941ac790ec3937f600a9e3f334f26a6f5b2d1e21f06bf8969b748d1fc7bcf678a87690c379fe72b5ea6e788edfd68ce95019ba6e6c5f2d7912a7268eb662036725764c30ebe970ab0d1910918e7700 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_76 : PLift (MO239499.linkOKN p1072_76 p1072_77 0x3426687c366d82d5f9835a36a5d4388e18a7b7c7e0fa0952d199c8bde7983d753db231ba0e0031a21c79e98ec928b3581e2a4787f9f3edbda6344c7f8f1dd1cda77f31be1a359b32caa3bf9462ee87a4605e1ccd2b91a8a46e84d78ba92094ea68326b89e0df6810c44685fc4185a7fc53309e5cfb8300d4f3aaf9d88bbcb79d8909c1777b170a0ad925f303557cabefcbce509459df327a66b145a4b98e75290a7b95be84 0x3b17cedc1a051f4859dc8d1053ae63a148c09bf0543ca37d04fbde4b02cc199285f2db718ed345f554efab9fab64459c5eb493b5dd89ff70e3f2d3ebf056ea7af529a176acc3317143cd86a9b8739e0742fa44f2dcab350da5b2b2167473bf030ae79cc07973a064c092269436df8b0b5f1c622c65c5051497f09230564bf746fd141df30c911b15cbf18d93fdf71af3ab8fc20f8b81f6f61c1246934c0f42e61c35bf8119 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_77 : PLift (MO239499.linkOKN p1072_77 p1072_78 0x600df3e5494ee8bc0dcbce1f323f83fa04380ffb3397238081494012927f9cf89bf6773ffff7941d4e00690417faec3f5806a5125ceabea3de009024923052e2e12654d6a9c6fb5aca7ffb39a2dca7d48841485b21e83b93ed14b45e2cd314127b32fabebef3ff5eecf723ed84a93037dac55bf22d064de4b53dc40af22a95d4fa1800adf309d36f035606a9820910ff69f1059c2805d19558a0b2683ba2f2a44641 0x60f384826e3254325611fc844aeb8ec781e16d621e5afb0baf5b8e70af14b98b0ede1f41bf16b6291c462c143b9eb69d26961d1457246d6c14245710a65134b15ca12927cccf9b24bad57dfe0aaa0601e69685dfd360e8afe4d2cc1eadab00a1a03feaf8467493af6a8d9aa9c1bcb29c42cc681ff485efe29cadceb0d2d472f9f23d43a6e0abd1ee7a4d90daa56cf4fbac2764de86f17a2902aa51b5875815c8363b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_78 : PLift (MO239499.linkOKN p1072_78 p1072_79 0x2d67e322a174d4f78ed382febe6abcd6570d3d74fee9a8bdff65e79a5abb9e49dc8cbbf237a84e6cf60f04daad51f469e21308298445b6c75be0d3ea7d5f08a47c9c41b5bc0fa8111ef63006b639f219be856a5dbfbc9edfa7433fcbb849d2bd3b1fce425be2fcd4a55d499a02b804f520ef9751d61950b30a9bba4c743c98cb3b32eacf261a2757334510e98b910bc464c96837e3a701a79e03fa5b8b4 0x85767cb0eb068f01ba483545cc30bfb23d2854ce55347d9f3f8384ad0b9461ba9b4b6c9b56dd2cbf3aca2782da9fb2a2cf0f38ac698728a526a8750ced5b225f6048c0acdd5770c9854ac640b6d5e9c20107d1b0763b68a446aa83f06f7f2d79bad575d3d0f840ab6e6135aa5f4bd0d1b94cf18f9ba64e49d48f455f8f0ab2390d24cb982c9052a0bc1f8e493c18ed7bd964e785c66ce33ad4eb9d68dd8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_79 : PLift (MO239499.linkOKN p1072_79 p1072_80 0x74cb7edea9f003155492034709c9d5f5d33f3a02e5f003c133ca3d63286a03b53ff8db34d2a38c2d7538f2a7f25a31d1054e75d3ee670c1738b6f0e359e26825ff5cae61458dd1713102b59d24b5f3497c7ddca2801239a4d6359cf928f6f5557b5a98c026ed7ad120f2c34a7dc297c33133912ed8963b91d8d5b86b95699019a5c91282bce70ed9564e90c6e37dd0b6db3dcbd5ab6935e381 0x3a8df006e41f73b50d00774c8bf1c90f7d75770c96115c657434f743c5f4d5bcac22556a379a38fe1a8a147ed20eb896d8387276a7ce404f9d9879b56c7bc7eaccb99dec946b5c31159bcb11190b7a37cc4dae241b5a3eecf6deadfa2a2456e49b9272314df395bf66b31640a50fe741025e49a21197100bb710fd0d6711ebc7392f2f19eb6e95f235a7ed398fa6d48a5b5226b5c53479cb9f6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_80 : PLift (MO239499.linkOKN p1072_80 p1072_81 0x299819036e885ee38b2eff9192f4fa6a99e9dfd9f2dc6c84ea627b6bd294822ff7522fdb0109d1825d9921b1c98079333b71d6536867b067453d88548346e2a686978c76272ec75dca92a68591d48f486786ad14b3aee47ac4fdce9e32f3dc19a64c82c88f9ae8dd7e92409923cddc1ef09dbf5fe84635947f449465f22e2069e702770e480f41d7ebf537b7d4370144adb0d5c2c84c7 0x5854107fa749bdad0106876895e4205fcf88e1b403521ecccd61cce15cc285e857e0792124796ba582ebd8851c7265cf48ac77801f9a212a9ad07332655a4cfbce87a489e7da79ed8c86e4c25d33961bc886f03734896e3af1458bc81a08b6dc63dad33f03a5e169d49bc9eacd8a482f05265099266d993d5243a91c611cb18b84067ae3294bd18545a953ceb46a017c75a66a2fb56e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_81 : PLift (MO239499.linkOKN p1072_81 p1072_82 0x1b0e033d5ec31cb60e539b960ca00e7b27a0f66da0e6c5d81d18353bbdb9f6bc0887b728cc37604909ab45af45d3338df22420a4f9273f40e81c3625f4bf9ea16f95e74ca429289c896c61d5d66108c9611997a26eefaa20309a216ec4a3c40cb6b29a159282e201c10d07f719957311a3b05ebe901daa31fb504c17edc7d39c4457f6c34bb22237d569069b5e81c85a9f82709ad 0x1a800c03296c2435207a710f47f2354e17fc2edb0632a995571f15a707dafe9dfe0d94c8fe1ee42ede68650dca4cb6825e319510a25416332db61a3f2756ae06909b2b691e7bead5e856ee9751f56e279fbba8f0268f3323dcd201e4d21f238f2fb5474eb17bf8b4b7f149bc3b61cd880b4610efcfff194e09203a43ab8cb4cec8efea536134625a8b73105a114e9ee2e02266f57 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_82 : PLift (MO239499.linkOKN p1072_82 p1072_83 0x13af04bdedef3b0902db551baf71c73b18900bec2d02cc62440206b4764f9eefbd43f200bf38f86307250d16d720ea04212d0331016bc69426767c3865764fd11622a940fc74686f1462b6d150360ee302900e79dd6a0698241b6bfce0f41e6350ed31205ec9770455fc6467f6d0a1a05b39b091c625d2831fac1dd5f453b8258b4ac99a4c9feab5869a4b68f2b587 0x210de352febe693a336af10cec3cc315df26fe37ef88429132f624dab337baedd630328444a5f525350f8d8486ad375d2bb793dacbde64b4500a82b537e6270f9faf599d2907950ba20e4ccd40444d8c74bb0b30e15aabdb4e23ab5afc030b41005857d8780cf8e917b2d3fb1d6a5181b924bc226af3658bd3d33186c37676c83fe64f46cf6ce8a86ce649000ae7bd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_83 : PLift (MO239499.linkOKN p1072_83 p1072_84 0x51292923ec0745b6e744e52db04a0435dae592bfceb3f75a12a6412f62cfd671c957ff32ac7d2c7ecd74cc3a718bb2ca88315103e37bb4bc6e82bf1ec7042c0013e302dc5cf56318820c83a1746a2f193722703c5daca434f20fca32a0b8dfbd1dd73a4d0cfae363a05589504da3724a056677ca9ae6347ec8291c2eab4f6b1551552282e4d4de710fc530eb8edb 0xc611c9366674adb8a2f4e28f94f5686b0aa212867410cab6d8678914e62317c4434fdfb2515737534e0f3f1682fe4bcc05b20a3420326dc44e5f67ac86b1b9d16221dde648b1904d366480360acbe1a0bacaec600da4b08bef841386a7491b629a16e575265fe9053a0c95b5b08c5bc4d91f0354a85aed5b79d2aa4af88ab49d274f2ca143f9bfaf272b68c74fa = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_84 : PLift (MO239499.linkOKN p1072_84 p1072_85 0x57f7747f87c28548ea2425bc46472e48118bbe5023ae78f36cfde72ec8c9f8232f59c0efefb2301ddf20aadb739ffc071d7dd9f9946f5337f6a6a10e59b62d662f93ebd21ed150e6ef71f24be466f24a2240d3867a9f9dfb15c3121168356becad3019d1ea70a01a3ea3c75663d08d6991db1422eb08a76bc5712ac489ea8ec25dcd57eae4395 0x798853fff12389892e45d13fd007efadb97711092bce3acbedf26e8544ede6fab5ab96c4e258b34d09daf01445c997c3efd4da5a0107d4eb29e65b570f31ae97edbc09cd1a479314acc7d72c1fdc34f59c3d4729a08796fe0913212a2710354cdefaadc4774e19b1c19e2e1c640aa88f7c209492c31d487326d51bb86f525affcb12f7a43118d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_85 : PLift (MO239499.linkOKN p1072_85 p1072_86 0x10899246cd82a5c28d8beb46e237ddec4aad792919e89866bd775f9a564ce84316121c04881432d641db5f0e5d73ef7d17580d2b9fc75a7b3f86d6398fd5cbf40a1ab6f39339c7d0e7e06f27ddc1c201d85acca651e9094094633c91671703a030a51cac498c207e82518e5a9e72d4beb55a82441d257c7d10b086a6fcf18e95fb7ab0 0x159a14927a5d52c49c2c8ea612b71082c51e61668077d09826c310869125665e2cf48e4be5562b2a9805fc2003472f3c4f2ac479699f5f28d5d96ea6190769fa8b65ba30b8427c5dff937b2aaa228d180931d48b65ece691204dc833fe167480482bdb2155387229c44c5fb1cfd6a780ebbf91639b1393f96fca4ac84ce641b1c62980 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_86 : PLift (MO239499.linkOKN p1072_86 p1072_87 0x320ca2839ca3d78a7b283930ac5a0c9412fa45089078e0add6209c1fad7e2277bb58e07966fd5dbef0d23f396a1e2c94b6403b1ef41133c137c654be7cc4d414ece82e4aaac9a5ccfbb7bb6a5d03cd5fbbcb282384cebef655d7ccb494be3c2eda15991b94df5095bfec6d757f6743ab9c319423413de1c63492044ceb6 0x29ce6740c16645ca060d3c91f4a66267bfafa6b671c59a4e6ba02f311167ae8292afa02889e07a475cd29e6252e7d7c6da26f3c6aaa867eaf37fbb936177fabbc5a8323f55660546fae5166f937cd99587150dbb3dbd0572b3bdd5a2b44a0647522c54e3e02ad08dcc85bd4cf4056ce84161b3e40d19c00c98ffbbb07c9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_87 : PLift (MO239499.linkOKN p1072_87 p1072_88 0x448c02f1d84d47b1cc4b2ece9e50a0dbd1a3a24bb2686d59a455f0efd0f49fd9c81c2782997a63cac4c91517b1dc1b6501e81f65d7c5e0175c882e5a90ec9e169c158a289496df6e6df5b5c9347b48f4b8956f94faa2cf54dd40e14b26ef46ac68150e751597f981416b1c5c9301a31669922a91494f4 0x246ff9ff9e0e8390333e43ab0aef842fe2b4cb9aea4c9c470882b5c59c264e5b6469d65ff2b7bf5aaaefaf7d2a8ae57de14e96d929367d037d9bd8f57f261584517614c3e49b8bcfbb3c4eaf599daa4f1c543d74718390fdc651e8b22554792b19b63812e6732c17135b14f0915de59a9f00d0e0dea18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_88 : PLift (MO239499.linkOKN p1072_88 p1072_89 0x1f6a2b117513eef4d8f5fd5b6748b585082a15c3187ea5a9581ed1f7720192b3cb7e419f85e0af8aa5eecda1a3795abf8c566c2e38a7b1b5e18681e8efbdd82e2446b4c3a26f0c4b04467ec03f90751d0ed384a0ae5d0e981001f22c51e8234eae764643f0fe4dba0df2e11f1f4414b2c447c9c 0x19a292861500b008ef21979f01bbae3230af64404056afa207f9a167a0638db3a1dc665a612d838deb20b1d7e081b1cb857e9ecb97a185d0140a099a6791b807ccefbefe83f29b590f67a351c94956efc7a0da78c04d1b85c1ab22f3af3a71b8b7f135e54c9aeff915aa793c400ead808d731a1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_89 : PLift (MO239499.linkOKN p1072_89 p1072_90 0xa2a434b9c0a82287090d07f9a27c0f642fde4bf773a813d295136ff25394c6a81e71a88dbcf87c0d7368de2d59419626565f528450af459a46f4d3063ef58d034a2ef1e2f2827b67965d991ff3b061c5d14d3b682ebc54dc4f343f1bf95897e0e49f5e1cb0319c6c5c11875b291946e4d8ea 0x60b80213e7822ad26a73ad5f7af337c9c25417e6473b62e493903441ed5a6f3af227ab93ef7fc5b3bccce94386b17f07d5d359bfb18437e3c092179404dec3a15684e1b767b0759de1fdcb541c674bec12509385b3fbdd83205cda1e7708cc375394beca8cea80a233647c5fb28823e44b04 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_90 : PLift (MO239499.linkOKN p1072_90 p1072_91 0xdcb9f56d748a7a856601824acfbe31f45634a3e0d20e83170dd231eb2d7b99654759760104dae0112ec441c2e7922523f3bdb6d6ed5bb3f899fbe83910f410c8a9d8701ef1679a91a22edaff96591cc26fcc3b9fab8569783bf3372e86b10043597245c1bc38221c7d0e1ddb2116 0x45a41250be21baaaeddd71fff4707e2ef5bdeb441adf8c9294555a71a9e61308470c829c22413b568814688d3607fe8fdad851ac97f1b3a796ab137622360d8d7b5af82aa9d5835208b4fecc6f5b381eb8b51a854d18b2c1638a7a8a8ffd4951852998e14e4622fc63b54dfaccdf = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_91 : PLift (MO239499.linkOKN p1072_91 p1072_92 0x85584324c7dd15bbd1971150b0aa057bd1db18ab4fe2dd44b54781cb53ece669876770f5a43ee26addde2b1f65f11a6bac5e3b84d4c859c62bea826b4d36c7e1f46e69a0f0504c70763f6f6ae2c40231c2f14ba762fdd864dddf860d79a6c134c8ab91114c680da95bb94c 0x85c6dfa9a94b3cbdb4c5e1a09fc5c3e30a30cca7934398cc3545c7ac3da9af20537ae8d593fceaae845476099f09bf2db0a452901bc58f70bebeddc00ff46b18fce19f1bb4669d5a4efa9cf00e2e3086748c86eeb888039d9b3380e1d39de841f824d84115ac575500eeda = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_92 : PLift (MO239499.linkOKN p1072_92 p1072_93 0x1d4eeeb85529cc041b2d0a8ca6f7fa3ad595c1a68d33d929e4dabf7cf41c80f3f50b449949c506bca2483aa24f316a710f727ac07d03c3460f20b84bf6623ff78b1ac934143687cfee9199ad30f98ad3269db5dcf7c255919539093f450952b54b31a956568f15216 0x636677a2d87566b4f178015cbeb8754dc891786eb7b71c5a7c9bd3d3e463ea52b702a982b79ee250ae9e418818993b1b8e5e8024d59d4245839cf90ae4658086c0399d898ba74222a3aa159f03517f5c567a9769e12f6fa09cd0a3860de0c3c9a79b270fbbee43bc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_93 : PLift (MO239499.linkOKN p1072_93 p1072_94 0x3e14cce1f245b2557dbeee8cf277fbd4fd1f43f37322a1406ccae632801e916c0b89a882a67050dee8ac8e96df011f6bd5b42311dec93c0a26e88098b630715625980debd6184f7fbdb21f58968c222d2d56fa3c8e2062a5da30ca46c50b46c9d969ba4173 0x2f329e59dd00b7e20da2b9e62ea8cdc433c94572983e0ee4c187a81b09d703c471b2955a8c6c35ee8e189e0f815760ed656b9590005d551e0ab433abd33751f4e263dcce6a70a053b76b03e18e51a36f2fe23729448f3e693e85527649a8741c23880729b7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_94 : PLift (MO239499.linkOKN p1072_94 p1072_95 0x13fb633ce46d0fc643acd47d54c72ff03c32be78ce35ed7ba436be5215b2c4ce30d06ca5767707e2f69a10fc5925835f2c0f42b6c9a40be11db87b9c313e8d83c3bc24b75cacf499711eb99ab3cf570238eb1968ba49e79285ad1f1a5af2161a49b48b5c 0x78bbc34a5237f8a1756ed3b6de6ab4e3926f878e52fccfd548fbaea81f6fb679574869d92ba56257ecada67ba86323ae861a10875ebaf1ce0b9d13b2d64d7d0537a6d3e61a17d45ed0c49a608ea66a166ac529b9bd9ce0de023a938de8b71b2510ca2bd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_95 : PLift (MO239499.linkOKN p1072_95 p1072_96 0x147636cb8645790106182847240f68139928d101b8a5f22fb6c15fff8cc1415b4caed8ec07bd62e36f3465860e4e2703798ae0389770b16995933e92036a747e5852e9a2631f267780ece59150b643c382a909d870f92c2a7b2b91d274463f 0x101e9d1f77d6808353bc8ae7e03b5d499711b48d42ee1968b93f01b7ee12507a120172226cbe1720238bc2c38ba77d03ed8c1bcc59bafa4a6dc7adcca9be6af918c2994dd8f666dd0b3622d349bf887ea9abe969778bb5ca9a50ac58fd6736 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_96 : PLift (MO239499.linkOKN p1072_96 p1072_97 0x26c5ee60fb96621dc56e1f68eb6ab6c13261d47a5d48f9df7838a32ecd4608735fcd3a69713aec98d1ddcafab109f9a9cb4ec67c4ed23b23fca7e27ae9d987a0f063f048937f80beb235dc1f5f8f47174c2696e15eabd44f8c80740 0x588209691411ccff8b6af8eb3667f85e59523dc7299425926063835f783cf65b5df5e64eabafe8b47dbbb2413f17928f4509826b4761137a0110cc417ba5d1bfacf67776f8ece06fc8a903555a4510eecb089b705d25464d24b45b2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_97 : PLift (MO239499.linkOKN p1072_97 p1072_98 0x9c06e2178c71077cc23381a35187d0e41c18ddb22dfcd1993c674a4db2c9f514d0a9128ffd2abf8a818ce6829ab972e3d160d141a9e2fc12bae77a1fd05afd124c2e3c901d541ec73fd039b8cb3732c8d9a6e58acc9 0xef6ac35f0c34912c4712043eb046676b82b52809e39a6787b41e92ff91ec1a6be92d56b9fcd1decec7f448492543a1ad8c390cc973fa42108d2aa4c03bc01960c309befc687b5cd07283ac27c943a8d8c9ce84af79e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_98 : PLift (MO239499.linkOKN p1072_98 p1072_99 0x57552b1c61e2b9f54ee2cc5a326ae5fe2bc8f9182e944d78770b4a078d2f23039da6f81bdc086d32811a2817fbb3d35a245b4e47929e73a0a243ce14d0c0e5179288dc2aafbbda8777842a5eb79a5284 0x5ce3f43dd1b0aa127e414e420e942a954d81876b1038538f666d58cf62dbd4dcb5cce34fc4a68537f33af3c9859d73248d048a0a5cf52b3df52ece3486d120265817e899160bcc6b3c96f6a2ed16381495 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_99 : PLift (MO239499.linkOKN p1072_99 p1072_100 0x8b3d84de8864433ede9f204816c516ac118ada9c445f002cd6bbf28576b47d219057f3c5d3d87e49dc8430a0ed36db958eaa6834b02b00e1db71aede8bd0fa9ce3394313ce436f4f8617 0x763acc9951911c2d667f0319a0d46d6e5ca46175cb479c94072e26333a370f24f0a893272d4b2d9b21bf561c32e49957316b35df61bfae9ecd3c6f15a40bf79868ab53f05c3a8a251b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_100 : PLift (MO239499.linkOKN p1072_100 p1072_101 0x7995b0594f53cd140f7d25360f52db08b8470349ff8689158ad6a793f92ae61f5f064c295de922a10ccaec5e36e28b57fa73ba78c4c4a591947f2c458de749fd04057dce0 0x132334aa9762fc2a469b82560d832e28b8e6fb21ad4960a4240f871b141733ef1cd864e47040c0329cee30cb0466fac7dbc9284fb9da98db5d3526fee9ef77765564ceb647 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_101 : PLift (MO239499.linkOKN p1072_101 p1072_102 0xae1c5e9e05cd059f93e92a62e3e1a661f79e7e3226017b142717fe9998f6b14ea5ae473be187fe85a507287dd82ceec9006cb75372d780eb903153a2e02e4a 0xb1def3ecac4ed00d56497c8c6d19c19c865623e3b5b73c8ad4ad02e53dfc9c0bede69b8b27290ead6510c7dd441bea0607d3777aeb672c45316e715672498 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_102 : PLift (MO239499.linkOKN p1072_102 p1072_103 0x45dd4a88f68d2d58c286ba1ad1855e69727b61d7f6906e7609ff792a61384c9fe9fd5420be3c5aff36333b2492df70a52dc29200f110318b291b 0x7caee9630787dbe555e6011acb740d77502a1194576da9f9299a7677385648fd981616eee22ed6c392d80c0e6827aec40eacce0a7bbab5ed61c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1072_103 : PLift (MO239499.linkOKN p1072_103 p1072_104 0x1515b2b356cd6c7d6e7a80ad6b36022b9cfc04b3841ef8ae39b462668cc04e907c2cff75b3068e5911519bff53d3ee74e489a1afc33 0x1c7a318962e2b79ab37d1fb97f11ea87cd890f7de1331d1ec9bb4fa5b64d3e39d39ca8e864617a145e986edcf38d383b8a83ed61747 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def tail1072 : PLift (ecppChainOK p1072_104 [(0x62be74dc5aaaa3e809f6ef5f619e10712eb9559653c2d60709b34b6bc152c52f51b211e9e1e59b8ea218e1, 0x10b65524221c8c0feceefeaf21e2e86abb15f5accd5a5163929a4e5b066dda321f1453a22e0434357a91d264ac29d8a76, 0x7c309e811a2df421ff22d837969b6b1ae2683b40850e9fb91632aead0577bff276e624913bec7b0cff59ef0dafbc54f4), (0xe9c548bc761821d348cd26a9d63f21e2b3c028664255f3610db38077ebd617804de06971135, 0x194b81f9e18a8dea2be345b4ffcba7ba77d75ca0911a843a51a5ce223e7752dd60b3885bf900a1a8c98a26, 0xfe06123f3d70e86f6e4f3b8a3e6febe951ae9f999aef55f200d940f7d99d41c3e30f893fb3ab5f96dd65b), (0x108f2e4d8bd340d1e295247d7adbf35fc605f69b54d364e38f7d34432b9489a65, 0x6d99994249ae2d334879e0aa75531e75632981a512e95d183deab1cf77b572ecd8cdab01e45, 0x1f24af012729330a7189eadc288b7f8af7af16ef95d8166d41905c43dfddc89ed6482984c70), (0xcc600d8c18310c4299ac0419d215adf7a785b316d8337d8ad567, 0x9794e64fbba635ab2c2cffacbbc4564a871ebcabd6f8af40b893ffff6605af10, 0x58e68a5a5be2c46ac535d6e35a8ee2704e297f66c8bd578891566e11bd61f464), (0x21ceb5991c7da73d305a8e0204119be67910fd89eb, 0x8d07dab6775b01f2304b4f9ff086cf47339b85ea827abc4b1ee9, 0xe23c7a6ac6cd7271f6cffeedf609ff7501e762e29c68f739a7b), (0x5c303ea9e8ac00f669a42c464e8b, 0x9ba824fafd90981ad1c3529d953b92a40798a5642, 0x1b1438bb36021a8bb885f1697f72b04fe5523357ec), (0x82eecf15341e2729, 0x506258c06add2d227e52511e1a4b, 0x3b9b0acfca1d08fae7a1c509e6b), (6546963103, 0x18aa798d6a03a640, 0xa71593556580858), (516931, 3874245599, 5917663043)] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def start1072 : PLift (ecppStartOK 1072 7 652 7 = true) := ⟨by decide +kernel⟩
theorem prime1072 : p1072_0.Prime := by
  have h104 : p1072_104.Prime := ecppChain_sound _ _ tail1072.down
  have h103 : p1072_103.Prime := MO239499.linkN h104 _ _ l1072_103.down
  have h102 : p1072_102.Prime := MO239499.linkN h103 _ _ l1072_102.down
  have h101 : p1072_101.Prime := MO239499.linkN h102 _ _ l1072_101.down
  have h100 : p1072_100.Prime := MO239499.linkN h101 _ _ l1072_100.down
  have h99 : p1072_99.Prime := MO239499.linkN h100 _ _ l1072_99.down
  have h98 : p1072_98.Prime := MO239499.linkN h99 _ _ l1072_98.down
  have h97 : p1072_97.Prime := MO239499.linkN h98 _ _ l1072_97.down
  have h96 : p1072_96.Prime := MO239499.linkN h97 _ _ l1072_96.down
  have h95 : p1072_95.Prime := MO239499.linkN h96 _ _ l1072_95.down
  have h94 : p1072_94.Prime := MO239499.linkN h95 _ _ l1072_94.down
  have h93 : p1072_93.Prime := MO239499.linkN h94 _ _ l1072_93.down
  have h92 : p1072_92.Prime := MO239499.linkN h93 _ _ l1072_92.down
  have h91 : p1072_91.Prime := MO239499.linkN h92 _ _ l1072_91.down
  have h90 : p1072_90.Prime := MO239499.linkN h91 _ _ l1072_90.down
  have h89 : p1072_89.Prime := MO239499.linkN h90 _ _ l1072_89.down
  have h88 : p1072_88.Prime := MO239499.linkN h89 _ _ l1072_88.down
  have h87 : p1072_87.Prime := MO239499.linkN h88 _ _ l1072_87.down
  have h86 : p1072_86.Prime := MO239499.linkN h87 _ _ l1072_86.down
  have h85 : p1072_85.Prime := MO239499.linkN h86 _ _ l1072_85.down
  have h84 : p1072_84.Prime := MO239499.linkN h85 _ _ l1072_84.down
  have h83 : p1072_83.Prime := MO239499.linkN h84 _ _ l1072_83.down
  have h82 : p1072_82.Prime := MO239499.linkN h83 _ _ l1072_82.down
  have h81 : p1072_81.Prime := MO239499.linkN h82 _ _ l1072_81.down
  have h80 : p1072_80.Prime := MO239499.linkN h81 _ _ l1072_80.down
  have h79 : p1072_79.Prime := MO239499.linkN h80 _ _ l1072_79.down
  have h78 : p1072_78.Prime := MO239499.linkN h79 _ _ l1072_78.down
  have h77 : p1072_77.Prime := MO239499.linkN h78 _ _ l1072_77.down
  have h76 : p1072_76.Prime := MO239499.linkN h77 _ _ l1072_76.down
  have h75 : p1072_75.Prime := MO239499.linkN h76 _ _ l1072_75.down
  have h74 : p1072_74.Prime := MO239499.linkN h75 _ _ l1072_74.down
  have h73 : p1072_73.Prime := MO239499.linkN h74 _ _ l1072_73.down
  have h72 : p1072_72.Prime := MO239499.linkN h73 _ _ l1072_72.down
  have h71 : p1072_71.Prime := MO239499.linkN h72 _ _ l1072_71.down
  have h70 : p1072_70.Prime := MO239499.linkN h71 _ _ l1072_70.down
  have h69 : p1072_69.Prime := MO239499.linkN h70 _ _ l1072_69.down
  have h68 : p1072_68.Prime := MO239499.linkN h69 _ _ l1072_68.down
  have h67 : p1072_67.Prime := MO239499.linkN h68 _ _ l1072_67.down
  have h66 : p1072_66.Prime := MO239499.linkN h67 _ _ l1072_66.down
  have h65 : p1072_65.Prime := MO239499.linkN h66 _ _ l1072_65.down
  have h64 : p1072_64.Prime := MO239499.linkN h65 _ _ l1072_64.down
  have h63 : p1072_63.Prime := MO239499.linkN h64 _ _ l1072_63.down
  have h62 : p1072_62.Prime := MO239499.linkN h63 _ _ l1072_62.down
  have h61 : p1072_61.Prime := MO239499.linkN h62 _ _ l1072_61.down
  have h60 : p1072_60.Prime := MO239499.linkN h61 _ _ l1072_60.down
  have h59 : p1072_59.Prime := MO239499.linkN h60 _ _ l1072_59.down
  have h58 : p1072_58.Prime := MO239499.linkN h59 _ _ l1072_58.down
  have h57 : p1072_57.Prime := MO239499.linkN h58 _ _ l1072_57.down
  have h56 : p1072_56.Prime := MO239499.linkN h57 _ _ l1072_56.down
  have h55 : p1072_55.Prime := MO239499.linkN h56 _ _ l1072_55.down
  have h54 : p1072_54.Prime := MO239499.linkN h55 _ _ l1072_54.down
  have h53 : p1072_53.Prime := MO239499.linkN h54 _ _ l1072_53.down
  have h52 : p1072_52.Prime := MO239499.linkN h53 _ _ l1072_52.down
  have h51 : p1072_51.Prime := MO239499.linkN h52 _ _ l1072_51.down
  have h50 : p1072_50.Prime := MO239499.linkN h51 _ _ l1072_50.down
  have h49 : p1072_49.Prime := MO239499.linkN h50 _ _ l1072_49.down
  have h48 : p1072_48.Prime := MO239499.linkN h49 _ _ l1072_48.down
  have h47 : p1072_47.Prime := MO239499.linkN h48 _ _ l1072_47.down
  have h46 : p1072_46.Prime := MO239499.linkN h47 _ _ l1072_46.down
  have h45 : p1072_45.Prime := MO239499.linkN h46 _ _ l1072_45.down
  have h44 : p1072_44.Prime := MO239499.linkN h45 _ _ l1072_44.down
  have h43 : p1072_43.Prime := MO239499.linkN h44 _ _ l1072_43.down
  have h42 : p1072_42.Prime := MO239499.linkN h43 _ _ l1072_42.down
  have h41 : p1072_41.Prime := MO239499.linkN h42 _ _ l1072_41.down
  have h40 : p1072_40.Prime := MO239499.linkN h41 _ _ l1072_40.down
  have h39 : p1072_39.Prime := MO239499.linkN h40 _ _ l1072_39.down
  have h38 : p1072_38.Prime := MO239499.linkN h39 _ _ l1072_38.down
  have h37 : p1072_37.Prime := MO239499.linkN h38 _ _ l1072_37.down
  have h36 : p1072_36.Prime := MO239499.linkN h37 _ _ l1072_36.down
  have h35 : p1072_35.Prime := MO239499.linkN h36 _ _ l1072_35.down
  have h34 : p1072_34.Prime := MO239499.linkN h35 _ _ l1072_34.down
  have h33 : p1072_33.Prime := MO239499.linkN h34 _ _ l1072_33.down
  have h32 : p1072_32.Prime := MO239499.linkN h33 _ _ l1072_32.down
  have h31 : p1072_31.Prime := MO239499.linkN h32 _ _ l1072_31.down
  have h30 : p1072_30.Prime := MO239499.linkN h31 _ _ l1072_30.down
  have h29 : p1072_29.Prime := MO239499.linkN h30 _ _ l1072_29.down
  have h28 : p1072_28.Prime := MO239499.linkN h29 _ _ l1072_28.down
  have h27 : p1072_27.Prime := MO239499.linkN h28 _ _ l1072_27.down
  have h26 : p1072_26.Prime := MO239499.linkN h27 _ _ l1072_26.down
  have h25 : p1072_25.Prime := MO239499.linkN h26 _ _ l1072_25.down
  have h24 : p1072_24.Prime := MO239499.linkN h25 _ _ l1072_24.down
  have h23 : p1072_23.Prime := MO239499.linkN h24 _ _ l1072_23.down
  have h22 : p1072_22.Prime := MO239499.linkN h23 _ _ l1072_22.down
  have h21 : p1072_21.Prime := MO239499.linkN h22 _ _ l1072_21.down
  have h20 : p1072_20.Prime := MO239499.linkN h21 _ _ l1072_20.down
  have h19 : p1072_19.Prime := MO239499.linkN h20 _ _ l1072_19.down
  have h18 : p1072_18.Prime := MO239499.linkN h19 _ _ l1072_18.down
  have h17 : p1072_17.Prime := MO239499.linkN h18 _ _ l1072_17.down
  have h16 : p1072_16.Prime := MO239499.linkN h17 _ _ l1072_16.down
  have h15 : p1072_15.Prime := MO239499.linkN h16 _ _ l1072_15.down
  have h14 : p1072_14.Prime := MO239499.linkN h15 _ _ l1072_14.down
  have h13 : p1072_13.Prime := MO239499.linkN h14 _ _ l1072_13.down
  have h12 : p1072_12.Prime := MO239499.linkN h13 _ _ l1072_12.down
  have h11 : p1072_11.Prime := MO239499.linkN h12 _ _ l1072_11.down
  have h10 : p1072_10.Prime := MO239499.linkN h11 _ _ l1072_10.down
  have h9 : p1072_9.Prime := MO239499.linkN h10 _ _ l1072_9.down
  have h8 : p1072_8.Prime := MO239499.linkN h9 _ _ l1072_8.down
  have h7 : p1072_7.Prime := MO239499.linkN h8 _ _ l1072_7.down
  have h6 : p1072_6.Prime := MO239499.linkN h7 _ _ l1072_6.down
  have h5 : p1072_5.Prime := MO239499.linkN h6 _ _ l1072_5.down
  have h4 : p1072_4.Prime := MO239499.linkN h5 _ _ l1072_4.down
  have h3 : p1072_3.Prime := MO239499.linkN h4 _ _ l1072_3.down
  have h2 : p1072_2.Prime := MO239499.linkN h3 _ _ l1072_2.down
  have h1 : p1072_1.Prime := MO239499.linkN h2 _ _ l1072_1.down
  have h0 : p1072_0.Prime := MO239499.linkN h1 _ _ l1072_0.down
  exact h0

set_option maxHeartbeats 0 in
def comp1072_3 : PLift (compOK (Nv 1072 3) 107 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def comp1072_9 : PLift (compOK (Nv 1072 9) 5569 = true) := ⟨by decide +kernel⟩

theorem solve_range (n : ℕ) (hn1 : 989 < n) (hn2 : n ≤ 1223) (d : ℕ)
    (hd : d = 3 ∨ d = 7 ∨ d = 9) (hp : (Nv n d).Prime) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d' : ℕ, n - 1 ≤ (Nat.digits 10 q).count d') ∧
      q < Nv n d := by
  by_cases h990 : n = 990
  · subst h990
    rcases hd with rfl | rfl | rfl
    · exact ecppStart_sound 990 3 12 3 start990.down prime990
    · exact absurd hp (comp_sound _ _ comp990_7.down)
    · exact absurd hp (comp_sound _ _ comp990_9.down)
  by_cases h1072 : n = 1072
  · subst h1072
    rcases hd with rfl | rfl | rfl
    · exact absurd hp (comp_sound _ _ comp1072_3.down)
    · exact ecppStart_sound 1072 7 652 7 start1072.down prime1072
    · exact absurd hp (comp_sound _ _ comp1072_9.down)
  by_cases hc0 : n < 996
  · exact absurd hp (chunk_sound 991 5 ws0 chk0.down n d (by omega) hc0 hd)
  by_cases hc1 : n < 1001
  · exact absurd hp (chunk_sound 996 5 ws1 chk1.down n d (by omega) hc1 hd)
  by_cases hc2 : n < 1006
  · exact absurd hp (chunk_sound 1001 5 ws2 chk2.down n d (by omega) hc2 hd)
  by_cases hc3 : n < 1011
  · exact absurd hp (chunk_sound 1006 5 ws3 chk3.down n d (by omega) hc3 hd)
  by_cases hc4 : n < 1016
  · exact absurd hp (chunk_sound 1011 5 ws4 chk4.down n d (by omega) hc4 hd)
  by_cases hc5 : n < 1021
  · exact absurd hp (chunk_sound 1016 5 ws5 chk5.down n d (by omega) hc5 hd)
  by_cases hc6 : n < 1026
  · exact absurd hp (chunk_sound 1021 5 ws6 chk6.down n d (by omega) hc6 hd)
  by_cases hc7 : n < 1031
  · exact absurd hp (chunk_sound 1026 5 ws7 chk7.down n d (by omega) hc7 hd)
  by_cases hc8 : n < 1036
  · exact absurd hp (chunk_sound 1031 5 ws8 chk8.down n d (by omega) hc8 hd)
  by_cases hc9 : n < 1041
  · exact absurd hp (chunk_sound 1036 5 ws9 chk9.down n d (by omega) hc9 hd)
  by_cases hc10 : n < 1046
  · exact absurd hp (chunk_sound 1041 5 ws10 chk10.down n d (by omega) hc10 hd)
  by_cases hc11 : n < 1051
  · exact absurd hp (chunk_sound 1046 5 ws11 chk11.down n d (by omega) hc11 hd)
  by_cases hc12 : n < 1056
  · exact absurd hp (chunk_sound 1051 5 ws12 chk12.down n d (by omega) hc12 hd)
  by_cases hc13 : n < 1061
  · exact absurd hp (chunk_sound 1056 5 ws13 chk13.down n d (by omega) hc13 hd)
  by_cases hc14 : n < 1066
  · exact absurd hp (chunk_sound 1061 5 ws14 chk14.down n d (by omega) hc14 hd)
  by_cases hc15 : n < 1071
  · exact absurd hp (chunk_sound 1066 5 ws15 chk15.down n d (by omega) hc15 hd)
  by_cases hc16 : n < 1072
  · exact absurd hp (chunk_sound 1071 1 ws16 chk16.down n d (by omega) hc16 hd)
  by_cases hc17 : n < 1078
  · exact absurd hp (chunk_sound 1073 5 ws17 chk17.down n d (by omega) hc17 hd)
  by_cases hc18 : n < 1083
  · exact absurd hp (chunk_sound 1078 5 ws18 chk18.down n d (by omega) hc18 hd)
  by_cases hc19 : n < 1088
  · exact absurd hp (chunk_sound 1083 5 ws19 chk19.down n d (by omega) hc19 hd)
  by_cases hc20 : n < 1093
  · exact absurd hp (chunk_sound 1088 5 ws20 chk20.down n d (by omega) hc20 hd)
  by_cases hc21 : n < 1098
  · exact absurd hp (chunk_sound 1093 5 ws21 chk21.down n d (by omega) hc21 hd)
  by_cases hc22 : n < 1103
  · exact absurd hp (chunk_sound 1098 5 ws22 chk22.down n d (by omega) hc22 hd)
  by_cases hc23 : n < 1108
  · exact absurd hp (chunk_sound 1103 5 ws23 chk23.down n d (by omega) hc23 hd)
  by_cases hc24 : n < 1113
  · exact absurd hp (chunk_sound 1108 5 ws24 chk24.down n d (by omega) hc24 hd)
  by_cases hc25 : n < 1118
  · exact absurd hp (chunk_sound 1113 5 ws25 chk25.down n d (by omega) hc25 hd)
  by_cases hc26 : n < 1123
  · exact absurd hp (chunk_sound 1118 5 ws26 chk26.down n d (by omega) hc26 hd)
  by_cases hc27 : n < 1128
  · exact absurd hp (chunk_sound 1123 5 ws27 chk27.down n d (by omega) hc27 hd)
  by_cases hc28 : n < 1133
  · exact absurd hp (chunk_sound 1128 5 ws28 chk28.down n d (by omega) hc28 hd)
  by_cases hc29 : n < 1138
  · exact absurd hp (chunk_sound 1133 5 ws29 chk29.down n d (by omega) hc29 hd)
  by_cases hc30 : n < 1143
  · exact absurd hp (chunk_sound 1138 5 ws30 chk30.down n d (by omega) hc30 hd)
  by_cases hc31 : n < 1148
  · exact absurd hp (chunk_sound 1143 5 ws31 chk31.down n d (by omega) hc31 hd)
  by_cases hc32 : n < 1153
  · exact absurd hp (chunk_sound 1148 5 ws32 chk32.down n d (by omega) hc32 hd)
  by_cases hc33 : n < 1158
  · exact absurd hp (chunk_sound 1153 5 ws33 chk33.down n d (by omega) hc33 hd)
  by_cases hc34 : n < 1163
  · exact absurd hp (chunk_sound 1158 5 ws34 chk34.down n d (by omega) hc34 hd)
  by_cases hc35 : n < 1168
  · exact absurd hp (chunk_sound 1163 5 ws35 chk35.down n d (by omega) hc35 hd)
  by_cases hc36 : n < 1173
  · exact absurd hp (chunk_sound 1168 5 ws36 chk36.down n d (by omega) hc36 hd)
  by_cases hc37 : n < 1178
  · exact absurd hp (chunk_sound 1173 5 ws37 chk37.down n d (by omega) hc37 hd)
  by_cases hc38 : n < 1183
  · exact absurd hp (chunk_sound 1178 5 ws38 chk38.down n d (by omega) hc38 hd)
  by_cases hc39 : n < 1188
  · exact absurd hp (chunk_sound 1183 5 ws39 chk39.down n d (by omega) hc39 hd)
  by_cases hc40 : n < 1193
  · exact absurd hp (chunk_sound 1188 5 ws40 chk40.down n d (by omega) hc40 hd)
  by_cases hc41 : n < 1198
  · exact absurd hp (chunk_sound 1193 5 ws41 chk41.down n d (by omega) hc41 hd)
  by_cases hc42 : n < 1203
  · exact absurd hp (chunk_sound 1198 5 ws42 chk42.down n d (by omega) hc42 hd)
  by_cases hc43 : n < 1208
  · exact absurd hp (chunk_sound 1203 5 ws43 chk43.down n d (by omega) hc43 hd)
  by_cases hc44 : n < 1213
  · exact absurd hp (chunk_sound 1208 5 ws44 chk44.down n d (by omega) hc44 hd)
  by_cases hc45 : n < 1218
  · exact absurd hp (chunk_sound 1213 5 ws45 chk45.down n d (by omega) hc45 hd)
  by_cases hc46 : n < 1223
  · exact absurd hp (chunk_sound 1218 5 ws46 chk46.down n d (by omega) hc46 hd)
  exact absurd hp (chunk_sound 1223 1 ws47 chk47.down n d (by omega) (by omega) hd)

end A241100C

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 d hd hp
  have hS : (∑ j ∈ Finset.range (n - 1), 10 ^ j) = (10 ^ (n - 1) - 1) / 9 := by
    have := A241100P.geom (n - 1)
    omega
  rw [hS] at hp ⊢
  exact A241100C.solve_range n hn1 hn2 d hd hp
