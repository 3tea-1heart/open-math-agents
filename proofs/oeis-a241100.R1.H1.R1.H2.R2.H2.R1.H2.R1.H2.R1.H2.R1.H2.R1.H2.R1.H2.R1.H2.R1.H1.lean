import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Pampasgras, @survexman, @Alienchisel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb3f572b7cd/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- For 1223 < n <= 1325 and d in {3, 7, 9}, all 305 non-prime 1dd...d are certified composite by small
-- prime factors or failing base-2 Fermat tests, and the single prime (1224,3) has a smaller
-- near-repunit prime certified by per-link pure-Nat CM-ECPP (MO239499.linkOKN).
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
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 4500) && (powMod N 4500 2 (N - 1) 1 != 1)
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

def ws0 : List (ℕ × ℕ × ℕ) := [(227, 0, 23), (13, 0, 19), (7, 3, 647), (83, 0, 1069), (17, 109, 7)]

set_option maxHeartbeats 0 in
def chk0 : PLift ((List.range' 1225 5).all (rowCheck 1225 ws0) = true) := ⟨by decide +kernel⟩

def ws1 : List (ℕ × ℕ × ℕ) := [(3907, 3, 0), (107, 22279, 38977), (13, 0, 71), (7, 3, 1039), (31, 17, 929)]

set_option maxHeartbeats 0 in
def chk1 : PLift ((List.range' 1230 5).all (rowCheck 1230 ws1) = true) := ⟨by decide +kernel⟩

def ws2 : List (ℕ × ℕ × ℕ) := [(409, 8761, 7), (5563, 3, 6871), (3259, 29, 1193), (13, 0, 719), (7, 3, 17)]

set_option maxHeartbeats 0 in
def chk2 : PLift ((List.range' 1235 5).all (rowCheck 1235 ws2) = true) := ⟨by decide +kernel⟩

def ws3 : List (ℕ × ℕ × ℕ) := [(0, 473411, 31), (113, 19, 7), (0, 3, 0), (43, 0, 167), (13, 23, 19)]

set_option maxHeartbeats 0 in
def chk3 : PLift ((List.range' 1240 5).all (rowCheck 1240 ws3) = true) := ⟨by decide +kernel⟩

def ws4 : List (ℕ × ℕ × ℕ) := [(7, 3, 0), (1373, 97, 919), (149, 167, 7), (0, 3, 0), (31, 73609, 2441)]

set_option maxHeartbeats 0 in
def chk4 : PLift ((List.range' 1245 5).all (rowCheck 1245 ws4) = true) := ⟨by decide +kernel⟩

def ws5 : List (ℕ × ℕ × ℕ) := [(13, 17, 29), (7, 3, 0), (1601, 1423, 59), (0, 47, 7), (4001, 3, 0)]

set_option maxHeartbeats 0 in
def chk5 : PLift ((List.range' 1250 5).all (rowCheck 1250 ws5) = true) := ⟨by decide +kernel⟩

def ws6 : List (ℕ × ℕ × ℕ) := [(56999, 0, 17), (13, 373, 971), (7, 3, 0), (157, 0, 300581), (67, 19, 7)]

set_option maxHeartbeats 0 in
def chk6 : PLift ((List.range' 1255 5).all (rowCheck 1255 ws6) = true) := ⟨by decide +kernel⟩

def ws7 : List (ℕ × ℕ × ℕ) := [(0, 3, 28549), (17, 0, 0), (13, 0, 19), (7, 3, 0), (31, 0, 27611)]

set_option maxHeartbeats 0 in
def chk7 : PLift ((List.range' 1260 5).all (rowCheck 1260 ws7) = true) := ⟨by decide +kernel⟩

def ws8 : List (ℕ × ℕ × ℕ) := [(131, 29, 7), (0, 3, 433471), (29, 131, 71), (13, 705031, 0), (7, 3, 23)]

set_option maxHeartbeats 0 in
def chk8 : PLift ((List.range' 1265 5).all (rowCheck 1265 ws8) = true) := ⟨by decide +kernel⟩

def ws9 : List (ℕ × ℕ × ℕ) := [(5323, 1171, 31), (1609, 0, 7), (1009, 3, 5101), (71, 0, 0), (13, 0, 61)]

set_option maxHeartbeats 0 in
def chk9 : PLift ((List.range' 1270 5).all (rowCheck 1270 ws9) = true) := ⟨by decide +kernel⟩

def ws10 : List (ℕ × ℕ × ℕ) := [(7, 3, 2777), (641, 61, 0), (17, 19, 7), (0, 3, 29), (31, 59, 383)]

set_option maxHeartbeats 0 in
def chk10 : PLift ((List.range' 1275 5).all (rowCheck 1275 ws10) = true) := ⟨by decide +kernel⟩

def ws11 : List (ℕ × ℕ × ℕ) := [(13, 263, 19), (7, 3, 25111), (809, 17, 0), (23, 127819, 7), (107, 3, 0)]

set_option maxHeartbeats 0 in
def chk11 : PLift ((List.range' 1280 5).all (rowCheck 1280 ws11) = true) := ⟨by decide +kernel⟩

def ws12 : List (ℕ × ℕ × ℕ) := [(43, 158359, 31), (13, 16139, 43691), (7, 3, 17), (467, 23, 1439), (226451, 0, 7)]

set_option maxHeartbeats 0 in
def chk12 : PLift ((List.range' 1285 5).all (rowCheck 1285 ws12) = true) := ⟨by decide +kernel⟩

def ws13 : List (ℕ × ℕ × ℕ) := [(99961, 3, 199), (127, 0, 23), (13, 0, 0), (7, 3, 113), (31, 197, 811)]

set_option maxHeartbeats 0 in
def chk13 : PLift ((List.range' 1290 5).all (rowCheck 1290 ws13) = true) := ⟨by decide +kernel⟩

def ws14 : List (ℕ × ℕ × ℕ) := [(29, 19, 7), (4517, 3, 0), (223, 0, 127), (13, 17, 19), (7, 3, 160711)]

set_option maxHeartbeats 0 in
def chk14 : PLift ((List.range' 1295 5).all (rowCheck 1295 ws14) = true) := ⟨by decide +kernel⟩

def ws15 : List (ℕ × ℕ × ℕ) := [(8317, 0, 31), (587, 0, 7), (253243, 3, 71), (283, 71503, 17), (13, 0, 14159)]

set_option maxHeartbeats 0 in
def chk15 : PLift ((List.range' 1300 5).all (rowCheck 1300 ws15) = true) := ⟨by decide +kernel⟩

def ws16 : List (ℕ × ℕ × ℕ) := [(7, 3, 47), (43, 0, 29), (163, 5741, 7), (71, 3, 181), (17, 0, 1511)]

set_option maxHeartbeats 0 in
def chk16 : PLift ((List.range' 1305 5).all (rowCheck 1305 ws16) = true) := ⟨by decide +kernel⟩

def ws17 : List (ℕ × ℕ × ℕ) := [(13, 23, 59), (7, 3, 0), (197, 199, 109), (10177, 19, 7), (739241, 3, 5701)]

set_option maxHeartbeats 0 in
def chk17 : PLift ((List.range' 1310 5).all (rowCheck 1310 ws17) = true) := ⟨by decide +kernel⟩

def ws18 : List (ℕ × ℕ × ℕ) := [(229, 40927, 31), (13, 1039, 19), (7, 3, 0), (258521, 0, 52189), (1861, 83, 7)]

set_option maxHeartbeats 0 in
def chk18 : PLift ((List.range' 1315 5).all (rowCheck 1315 ws18) = true) := ⟨by decide +kernel⟩

def ws19 : List (ℕ × ℕ × ℕ) := [(353677, 3, 6421), (47, 29, 0), (13, 0, 1381), (7, 3, 977), (31, 0, 19319)]

set_option maxHeartbeats 0 in
def chk19 : PLift ((List.range' 1320 5).all (rowCheck 1320 ws19) = true) := ⟨by decide +kernel⟩

def ws20 : List (ℕ × ℕ × ℕ) := [(17, 248189, 7)]

set_option maxHeartbeats 0 in
def chk20 : PLift ((List.range' 1325 1).all (rowCheck 1325 ws20) = true) := ⟨by decide +kernel⟩

abbrev p1224_0 : ℕ := qv 1224 249 5
abbrev p1224_1 : ℕ := 0x96b7c0a24169a69c3759f64fdc947908bde63c8c22b70f1e52a0e484146cab17c9f4b54c2b6fbd8dcb878c42a76831c2c5ddb0a5fb83f4385ce718eff738cb51d05511b1cf5352903b1b8857ca123d7b8e6ab6c0af0ead71e3b935ffd63b78b7e5b4205429b8437bd0e334f232ad6e938bd3162c63f752e781b9196dfb7f3f3199b6b82c3127a2aa550ec6f1a82ed90234b9016f54514c8f7212e74b6230f7f7fa01030f1562c34b4d66c1fc616b4ebc2800003347e953683075350172606197adba019773e28f759e5df370d049ad734929181b6f47646a67eb8a382ea29e277926e983643c42b0d5eb39ab64d0b8e3d71fc0e8073bee6d87aac8a33ef8a5e6cbeae4b692f56dde43ed96262fadd2504c234ea944d40fd8dee1d6883e32f329b2f23717eb9d3e80e88299171ac2a121e5a5a715bb019ff9c34e5f716c59d1e1be967849a7083ddb3e720d6593afd92b15a6819c8a26d1d5c6be39f89c07fb3049876d3be923b5af310427982e15b8ba6895c4d4b91994474c30bef0f29a03204b1c03d43fef0a285ef6db661800b7f7d7ee31e4f8312237747fac06a785065860f04b016a14f9030439c711e9e47b1df2f48cc1917c9ee528f7ea66c6d135a1fdbb8bd123cace262bd52cd59d35193bad1f9535061d551a2169c2d294d9cffe2afe418a88bb0bc3c3b27cf3f7e430808228a6d074da84a1d67fb
abbrev p1224_2 : ℕ := 0x97a3b081d2675502ac12508ed3ce661bfd52d2793cf9be72741521a4fd7241edfe90da0c6ee80cfa7d042fd6559438f19f4edf0d680fed809506f8583e04ca2595efeb8cfe227b9726b8f8032c826e2b989f9e9b25d3f8d0f659822423154ecf14465c0d431abc047a9b3894ab7e82da847147ad39ad20157d2865582a3c76648f0c8a5f3c756410961d5778d15a147a31178354db48bc2ab7493461b272ee6a8e2b56ddad2b42aa77416efb5ee76828675d539868fc2c43cfb754f0cb47aa8934543ce878564b3989536e0fff8dfc0d84f201e60378ab1a2001767edce5b0474f1a2ced6b6368ccd51e91cb9cee5475a063de4ad50a875f481aa89db89a5aa8a17f54f3b611ffe6eacc69ff91e20bc4552b06dc9697bd122ece1699fa1434efd61a2a749eb2e1a5ba2c7998243c75d074997c923469f5d8b89e9693ccba306fae5ab075f2d909092e47df43a81a22fbe519ea0ea937c287d364c835dfb51074802c24c8ec8f5ea6e7d032913122e44c463441535fc2f6f85a64e26fbe315d2b164c72fa38bed47b96b1cd1114d5e9463582f26b990782bb1ed9e62e45b369890b15f302a47c522dda71d5250c3fb0e44637dbaf80ea417ca9f2769ed8828ac2f6ec996ee9fdf162070deabdb53752970fde4dbf20e98df6696f71f09e4d274119625a0308f7dcd9fe7fc6b4de28d6694097ac4969c1fd3
abbrev p1224_3 : ℕ := 0x18c1e892954a5705a9278fc3ba173fb0fa56aa332413e0664732786e876b787a72b4624b2c3ac8a648a7de03a57b7702e08a43c37eb43bac80d21e18db1ae788bfa9c86a9c6e1ea083b5b58d9453fd16ca8cffc5bd087c3703a61fb24edee84b9ad204947372143f6cd56c80c32ec6ff1ad9067a528f344233c7e6c006e54ccc7fd8406323fe4494fe62d4cfce968b2e1276c7131420c5e7a08956eb610d8a30be651ddb0c995940670fe852d6066f0bd22e957c2609d2fb65d4c9f31183dd2612fe1464a5eebdea0bf8b9272ef29c171aee0ac249b5a8ff0a732d77fa44d8dc9f334b40e2832b3b908260f238f7e3fe4e6e58899af20ba710ff20c1e18d04f57541f9daea623b6b8be45a97f2fd77e144dab7b43f3847fc6dd70d806446b74ffa18c21036a32ab393cc896d0078e2c8dc79c25f5af2a78079562abdc75965a3a6db1704316124f54b66639ffa2304b7519fa84ba2cbf280b342dc0c5db1d85b7e82b1e633239db670be127a32003165a5992d560833c3709266425597488ce92cba7709da2e08ecb15357cc471903d3077a5a461767270cd1551058e0c2054bcff57457fadf313a83a70d1683b0fcb23e6392d137f5139786b7e59507efd898be9e462c2aba4bce6e939c31d974e3cf1a9146b0233e3ef256c727169bdfee1ef9479165be6974cb2f5c0d2d0f0723fa88a1f40c4bff93
abbrev p1224_4 : ℕ := 0x4f50441348c6edbc4e0751783c82fb29572168c0006ee15ff56302192fd78d68e845dedf095d3096d625f34454c5b130912da8ba19c788e9b8364f59b81da3350d6a7ee91b254031df8edfb2c32ac0ec24115c09923c6b25b21b32659462c04efc3d2d594ef427c5d395ac4262ac4ed96e8ea1a560ca6a653c045a182e6ae3e0934c1e25ac669b3c50665e246e984b4a37f62d36b351cac5519f955a5e027de5d4c7f60c7548b668f8b2198ef8102630f1e613fe5c86d0203e0165e29d8a734424734590f5ea52360fada9eb260f9626289b6ffaa42835113f8a20a11cd2953967f0c03401718fb88ce8eb65c22c26b78f4331074a6d6ad9ab02dbe568a2af4c9b030ebd294828de346a30ae72b86676f78369da374144ae77bb65734c4d6d0656e87aae88111af3a6045fa6f37d14ca77a26bad4b7d10f7b66fcee9a97d81ac2079c2f5b959c52488070ddc19315beba3d649d0a9143e43c2ab47eb595dca735ab3e54c637bfd33c0d31ca136cb037834a09097a6c2857cafcfc45a7fa94a90cdbd2c1255eb473162b837bfe6268b6d482c61708919d0ad0fc7a2d19aa9d2fde1b91001da124b1bbb2c707b3229a7950bb988278a7a35b0c1c7c83c7ed7a481770d015fb83f11f6eac01be57cae434a49c0c9cdf140837d0865f869c8b27ab63e05b4805f1d2631f5fb841587335c93750b797
abbrev p1224_5 : ℕ := 0x5806e6fa97bbc20cb2478c6d8802b0e88b4865810cef1046699dcc3c779d75b819e6ef011420bd78e0d786fa56aaa15d3bdd79d7def6277ba057bdc791027d780cf24df252198ad0ab6e5adbc8962355cebd365a55f4e9c6c1e7ec9cbaacaf636ed08a889926826894762636e0489d77422a0f87ef6b2cb548e07831aa926a5bd60ea9b35ad9fdc17601af4740bc5f077941623ae05c590285660237224b90d21f691c723ad0badf897fb1671de882b6fc7c8801e8ea9005170ecbb6961acf51e64e2061c4bf31174dd150d8679d593d61f991ce505cfd5141d83398bd5c766e2215c0a83be785259643b54dabab3cf29cf80509a56b754244aa30f2dc5e7d3b4018d1dc3b15ec56d69829290c856b3338fb1abaf87ff76d2620a19dddb5f52eff9b7ea3d6e82cc60fb67ac56fba14222ce5ea58989b9e50321fc0a1da7712ee8f3765524a86ca192cdb232024e147a8423dc057459c1e6d24149919c1610a567ac6f9738a9c6e14b98831e4d73b4d3e211e95c12c9a4cd4ff18e3e4c2678b4f76986c285e8c92aae63f3c56c14a2991cc91d12ddb166f7f78cb74fdbc32db5fda278fa142c675990f178cca8e8bd07ea357745985550329792c2c87339f81832310a72bf6ef087f41df9d874edd110d6516bf4697d0f113d15d2b9765e5ce812abec52f44cf0bc80fc5182a1d1
abbrev p1224_6 : ℕ := 0x128650ef84591693f7d4199550447287e5e46894ccef48b2350d1e175ed174047f1a7f6d05a17b22418de6b1c9f23b5d33cea638d7ed237bb3596211fd213c50db638e8cce68eb741d3011d8413246c6463485b57e43a18873a6cfe3201d86fd6254b1a693d0504728e635cfcb40699529ffc3b6ed29f12b746bb0efed533d57062825fb2e23f66a8a46ffd304b471c103b020f837cf7b03e088a889b79b0555976dc2413dc86e39ce4204fc5cc50a1d4a313d2053074c876f936865c62605b1eddb20055809a95b90982d6aa62f0d9b55f76c9db604be88c806c1c207d1696f4206f4110bbab66868dce9163f9317d8dff374db0d82855f7c954f0e7ea21db82370f2a57bb05626622d8ad245ea391c2cf18c608283823f8861e76d9d981744797f3f15fac4899adcb39cab961dcbf20afa23673b375f152ab85326a14e739174df3fc54116cce88319d554208be0f7364c417e0fe6f45c29cc11393bb0c48c8f1b37c63d71c47b4c44b31c8dde57769f9e321ede924435b7c8599f476ec10bfb2845e7fdb53effc702cf9ff5e9198c601e561aa6acd1f910af3a025705d59b6ea5700d293a9644166efcb525f45d5c4ed14f76a1d1fe7aeb5a3392868466c75fc5e265504f4cf202133ce987a024a9481a0165a774d02a65387a6285022e6d1a88cdacc0ef5b0a8162931
abbrev p1224_7 : ℕ := 0x361ede94515bebc6efcbb4487e684a96e44bb15b14a00db84c1c19198ccc5f005adec2cbd77b03ad7bf57c5e554c45b84879ae1d7d0bb9d57e47f770cfcf05ab967ffbc38adffe67514192b8121a5f058c77d92b7027d2d004d3433b299a8e652f5893fa620ecb20f80960f4ceb42638b80deb72171edf436db0f24df026ae182c4802ddd551541d552b74b6a6655c67c1bc734fe23b1ab40bc8f40f3e06a264548439b6efa99c98d02ecd325c1606e860f9074ebbcad32a8a43a80df28e7d7735fe2c9d4ea06d2457ec11491bed2a4f21dd735fee865fc7da18da6888c7de361256c796f5595cdad9fc162a5b841b4ee18bbdd7fba72223f09e486a28aeadbab74145aa9fe791325627ff6e47dc3527ec00020f34b69084c54899f9cd6704796d403b60fdf03f15a795fbd424ee69141e9d67fabe4c24e69da4d91132556119f6b3762d53877ff293aae1c67e524ceba3cbc8ac093bbdd4e8dbbadb371472ad33ebd9d9bec6dcd089ad95ec37c34f85084f0f7fc7fc8b6d9d4b0d6c26fcba23dc70fc4c5c424d671994ebf16feefed6364effa322db2c710f2a4f93b655d60d2628ad954cdfdc8b2dd1bb5919d8a9ed019ad1659516c14a3a51f2dc88b4f86b9ad66bed2d313515f34b9d460dcce1b1bc8f0db2385b8e5e1cb475a69a57167e4e7de697591b52744adf
abbrev p1224_8 : ℕ := 0x6d6e175993db10d4af1e75472abf79b851394a0c1aeaf8f501a4c4758065d944fd9ee78bab6ac8582d2891918758faea6cf25e514c3362952b70c078eff979303b2474ec46e52a2becad67b89dab425ba7da8a271d1891f5fdd07233f3b2e65b0bea4b970015d2f4a8877ab6ea237f2b200cfafe41639b8f8284e63c37c881d97d74f2ff8142283a8d2f95c5db1408873b96a191201776aa20bcf5a9bc207f2a56c9d4c5a506326de1fa19fcffd3923f82953db10bff039710adb336543734785ab8aad5bfbe231a5109850c41f1bcf3c9c4100c7fd03ab2f5edb1e7de726aa4bee06f63b80a972a2124596d6f660a6abbf235544af35304ec4b32b855f405fd94e0b3a659c40ca6d50effa3adada3247bde2b397fb82c4eda8baade40b81f114bba1c73171a2361a9a070c8208c235607ff623bfcbeb5636cda147409f25ef8d71e21785ab6245d3eef8d7f1563b0d207b80995d671c07aa38450aa183be08489d8ea297914036dfca9a971c576254be3d4da5f11576ca5209a137216c58af33ae3b0ed910629e4ef6abd26d7fcc43eda997a8c0e520723c5c0e7244dd39c848a08ecf2d1edb61b7782635252c4d1e6a8b9bbba4b76a58c6a6f3109185e079b1742083163f5b24dff8cbbf1ebf907951bb924fa2ea1a1b5c6c4dbc3fb5eea08effdb809d2e0eaf9
abbrev p1224_9 : ℕ := 0x4385768197a2f12ee6f278591c9c87c1ae14f0fd05a83b8b78969396f5650b719f37b890021707d8f0b1e5fa86013cac685be4209412c1783b09f35154cefb854e2ff0ce1b562ee39117832d1ae1fc99ba253c4e5185a34fdcc29d6422f74890dcc3a99fea7916ebadcfac4e684046ee2599a4cba7c1f113bda13ecfda64e3b303da83e65355a319f671895e8220499e0b072f0d815413a77491735fe2e4d46cf0d19da7b0bca694e67701c84d877f1d83e7b2ff1b33ddec2d3da2054cfc9a6e7d310f7387ebeee418c5c11edd02ddf11f6c436dc90723899ba66553130b9fc8c5de559654448c5350a6ed489d0c06bb707d784ca3886648bdd1438aa6bc5dcda36c842ef1e8d92fb751718cbe8c67ba122f8a4f58fdb99b0cb18b77c62bc8f0259d334851a8912a2cfb29757386105cb6c1a0905b33cb4381b2f091840fb12d0e0d26ac4af32eccf5883c393130b90c75fdaf1df73f2f3e63e722ce4370bb9eb5a857fd3723e0c1e770b5115bf8d0aeeaee42e5c00389bf46043153039061b7656aff93f28b6f24b250a78acf388b764792071fe692762a7399814aa7e40d550d028ce35006a29d3a36a92dd780e0e3927fc71636c0ccc6fe42de5ab7c42a036ec5c2d65617bae090c6fe4ce63d45fc7e8cb7241a503b3f20ddf33a2cf57a9901b6c343
abbrev p1224_10 : ℕ := 0x269fd6e3853e3d7c8d09ca458d6ba45cc7f68bb9c04258842d2dacac53e98be748e0aab7418c01ba2587caf31d17fe4b335f870439c12c71473057861d419b28f04e95af58b1c63cb90644142960e1f04bd779cd14426866678574449fa86d3dff77a9d1d182ec75655051de583243d266e2710ae7f32f70aa37d41d34af4f2d64bf81616a808ec7af543b885e9e4a88ba165d7fd3dafa5fe238c944024ecfd0aa8a69c219fd1afaa88986298d3d49c312eb393e60f6af27687eded981060cbcdcd564c0161f1454f9ad94aa5c4dff5199b5aa7433668892607a48a43bcff09c48fe30fd6b74c3b90aec0d0f4e725871da752fe20fc752d98f658237a2fce2070e986b1d0270b025a9d07c121c90027a7cc7e7789a74f492dd4b760ad96ad84a4fee31f632a6ce2af143e50833d28c017f4d1a21c9872ea641092cfe035d904ba6152b14330723bfa4a224d2df1ce1de103cedbe31506a9d762fe0373a170d7d8bb06fbade9f97c306b93334b14d219f3f1c6d762c6fa15e5db8ed79514667e8b85deac568de26dfd3f220fb72085644c1f5a13e3b385ad3ecba8621c4e273082c99ddc10d29df69cc5fdab799c183d5a1be6d021b328d6c06a5d2e12f60d2b55410ee7ee2d5b6bb2a8228666eb7ac3187141c41a05ad0669e4c31766993bbe4fd1b
abbrev p1224_11 : ℕ := 0xd9c9102f363877b8c83d018e9d8da66e1fc99a6131d8ac39f8bb8ae68acf43b641e3ef18fabd6abacb9b503e9013b31496365f854211c602463a62119dcfbc0e821e70694959f6ee34293441850a13068f05aa94b44cd647c3eb50dafbb28bda4f752ec3279be31353da765f9872095e72051010cb3826ec5d3b094183a2ac8276b72739ae51fac69c6e8578ba2fddf302ebb32bbbc0bf3e342474a4587dce11ef60e86e73ef89607c3dc498bd231f6f981e86d18b9999fbb6672aaff1bb341c5a4844efb539beb5b89075f18eb1b5495855b378891da032bda9ddf2788d8f78f8cd6f5c5b8618e0d1979ffd1c41b8154a26eb82b6566d381051a89fe2d2f4bcf5f53d261393b87ff728d2bb2afa2a662929229b1eb04d4e8eca4926797d5fafc1774b05ff8a2095bcbcebc870cdf363a54eae8ee3c4168f498720a21b45254019a4ef5595bca615c5a1fb36532acf809d6a95358f393872956584626281139ee655abf2d6a43c224c81f5b79b42b76c31f26702bcfe322c04425e854fa9a654c9ed5883dbb37ae723ff67a7a0c3fb73199ff1dd9aacfdd246c995626db56f2ce988281309da549570ddb31dfb7d32d15d185e2b13d66a76f20a1fd82d3f1170f90163ad8b30d6d41d87303796ba4074c3d74d14a6441
abbrev p1224_12 : ℕ := 0x72144a60862bd781d95be35138cc76704f7062ac0851ec197dcf1d5a583b2c0e116ebcfbef5ee979abfe8bf51c08f590ea96897909daa3cc30568b50a8e280c737bce28f4db2be265d7c09142d6cfe64e6c4fd6a12019e1775e3b36e9279f9b69c2cab04ccdc8f5e0e0fc4953f8f9c9b6566edd3d3578e332c143ced1f6b55f6f4752ca54795fbfae485a257aa8efcd1ee975b13d9128c93601c8c9a63eea11bfae8f643fdaf0f844720ff49a41ba9f1f64c79e21c8e48c6c52bd1234c41d71d71c7b99d228e61a538d9b8814784d17092f86d47ab0219bc0433959c395e3b90a1f4b5628da08f809f415f1089ea7b59b2467d5f4a7bf857d430f1f8f0a711ef542b978988f9082fba00ac523ff21f179859963826b5d6a8ed35a3692e6e4a17040f15db098533707f445f36f718f80b3a20934337099ca233a4feef775503ef4a871c5c0db9bc67322672293f3d7279e0a3c700fe9239ae030b7d9b553e214dd45512c7401be24e68987c84f4d9df3b5c79e66a28aa898245a34dc97229fbcc0a4cfe18df4925df59f3c7a43d91c7250d5d27b61e4d5a895d8bf7f7b5d6566d1522a6018966c6a46f9c049cef0c194299fb160e0a0805a2c512c7303c47768c73dfbbbb9b2c8267b308e73f38a1298535eca1e5
abbrev p1224_13 : ℕ := 0x72144a60862bd781d95be35138cc76704f7062ac0851ec197dcf1d5a583b2c0e116ebcfbef5ee979abfe8bf51c08f590ea96897909daa3cc30568b50a8e280c737bce28f4db2be265d7c09142d6cfe64e6c4fd6a12019e1775e3b36e9279f9b69c2cab04ccdc8f5e0e0fc4953f8f9c9b6566edd3d3578e332c143ced1f6b55f6f4752ca54795fbfae485a257aa8efcd1ee975b13d9128c93601c8c9a63eea11bfae8f643fdaf0f844720ff49a41ba9f1f64c79e21c8e48c6c52bd1234c41d71d71c7b99d228e61a538d9b8814784d17092f86d47ab0219bc0433959c395e3b90a1f4b5628da08f809f405494b66ef15315c7b62dd947eca769c2c301c9ca57916dbe27b8a728da865adbace1c8d1c93ee8efaf15aa91c4008bcc8d5035d5c1a6026ad69464939f19553fc6f6d641ddf1ec1f853e25f761ce4c63f594e3d120cc53f866f308d119abdd9f6ad524a6f860885f848bec977bbaadd0f099d187e728942042d28e2c589a8e004c0ba10f43a929a98099a75c1046d3faa791a761bcca6e594f58fc4a805c96b80c3dc167932071fa197adb8960efdd61aa15d8d97d926b9718a33dae2d632c2a7678ac5f2c9e55a91723f3e9d869edd3c4bd37dab968747561c72947710b20c439c90bcb38f6fc5eba17
abbrev p1224_14 : ℕ := 0x3a27d7ed268b94bbb905381f2e60f5a41c6c7e41faa2536d0c83abf6d0eb22b6e5d0aaec5b2d63fd5f89a5db1e4f7abdc642b0187b3a5990c6ec5ceba1ec9334750fed025ad3e07ef5b360ad42ea47a2e892b7edb46adff0977b418726d5d58ab14bd7e99b4cf77159db1252d69573d102b6ca65732770fc2f25357bb04b5fb96d5b359cd943022b13ba4b017132d1f96d31adee6c1808982e514cd7d6406a20fc3f6e93a731c4004bf7d60563363500709a13d1e2ec3d58e25e4c2addc207f511ccce5531e0374e1d32591f7c707fbdc70880493cf86561a32d0f270390ba75a24fdd2cab14ce63c2ec9e9f92cd0ab979701c9a8f9886720ae8215178823bdc5db29643214f84c26d7d458b7736f325cac0aee8412ea26f33053ce8f262f90a25b489f41d861ef4b42434d68ad5496322367c856de3132a0e0d48f8008c1f898762bfaa193fe9cbc7d34c41258b1e8bde141b9c578b6e15c9821506987f88b9c0b57a80e3a7011368fc9455122e39d0d33651b74367e2c2addb395720dbbaabdb9075f5297d15b714fd2be64c68257488a05e69236f7eed1a63a8274e594748792e0ab3c776183b1d0abba32e29bc4924336a1d524969e56323282653e86e0740c48922b7933500fd487bc2fd8e8c49
abbrev p1224_15 : ℕ := 0x7a70a3d658aed09e019e1ece0d0f59225eba624dbc6ddfafdd6c670f469f3352cf11631fa9856284213dd966502057cd673be6d01ef86e8056302508f562b9116f3e17e9d74511b66132c6a5ef00e81e306df822731603cca25a2f3b6581e5d803dd445915352650cc329e91809882ec3c5d1de721975cae246a606d3a7fca0ea0a25fa3c7075380f717da105482f36df85f73cea81e6e0e9770be902fd3071b187d70155aa571e19e085c1e6052a7626cf99d3de3713e3e62dc17a88c790685f049aa3cea0b65e65c7f9e34d6ebb953fe0f9ffea22e2f1d54f0120cf44cb511c89f4921ce722bdce0b739ea684125bc9bdc74e275d4f760a9aa81ff40cb7f37402d4118468480112d6f93f54e2800f3531080ca1588cae9690d81744421e15a41fba9d0c9e5632ac4f8de97a165e5c87c2a4f32ae3e1f93bdd89bbc00aeaee96d122d86cec656775828fefe18e41873ddfaed4ed13e17dd452881bd93c801d8d17203bb72efeba165ff20e4a6a20123310ef6078afae36f85740d5a8175a0ad793fef06908cb5ef6dbadf4f1d884ddbbf8e87a06e7688c63454c674d7fd609d3b70a6f7402bae8c54aefd2aeb5187a45ac76e8e7d939ad47707cd151a91857dfa342ea709b3a05939442fb9ab
abbrev p1224_16 : ℕ := 0x30b435d673a2eb0d552819cdb8c55874161710b04e0f2064e5e3207643ee7d44f0de37e1b4878681fbc5d5a2a7e1854e43017e5d465b6377796786e5c1f48fd565059a60cdbb097369912074aff0dee1c24a7aff8b75daf6c3b8f1ccfcffad06a84042d8d7d9ff1219130ab90ae191dbd819019a4922cfd121fc46f1be100e03cf5b029695ba5f51556822bd0e81dc396592a8a0fa0dccbd49cc318eb56262941f6eed16102241c40d960426f6834d8b0f5ca74773149c00601b67dfa83d1b6d614762579cfb8d5866042a79b264ea135f922910fab78d9e4bd6edd9cf47fff1caf700e48565d2277306586ceb92f9d6f86c69a3db3b4f222252af888a54c363c98ed50d7804a82515e00a957fac181fb3f0df9b669ac7e9d82f9330efe89166a0fe6ad9ea2534098d2a39de3198e30b34495ed38989c72b6f2fe6ff35b0df751b01b456f907eb83aa20a7526a29db8ff2ae2dacecea56e90d1639afc25629da4e745dd8a91a7cad853cf3c150512a1363552812b3768a8ce7b7a70dba6f2b57dab7c0b96b1e376a617864a2031a17b08a126b40253b54eb70a103fca86e9d9d681a31a18dd9857a686ceba7de204a4065e752c821d77e18fd6f550e02e1334229fd258469b4a6a4e3289
abbrev p1224_17 : ℕ := 0xc2d0d759ce8bac3554a06736e31561d0585c42c1383c8193978c81d90fb9f513c378df86d21e1a07ef17568a9f8615390c05f975196d8ddde59e1b9707d23f559416698336ec25cda64481d2bfc37b870929ebfe2dd76bdb0ee3c733f3feb41aa1010b635f67fc48644c2ae42b86476f60640669248b3f4487f11bc6f840380f3d6c0a5a56e97d4555a08af43a0770e5964aa283e83732f52730c63ad5898a507dbbb458408907103658109bda0d362c3d729d1dcc527001806d9f7ea0f46db5851d895e73ee35619810a9e6c993a84d7e48a443eade36792f5bb7673d1fffc72bdc03921646f7e75ca7eb579cf1988c453bba528482789eb6813a2b0117c33fe41f0dd89757a49a68904b4762f81052e68683908a340f4c6c8e8e9409815284ffb12f28bca7f3726e5d9af9010ab003c57e15466feee29de3390d56dc197a9579d50244932554142bebe537611d864462827b962d39af37610b15c48848d9696a412264be2daa6f7396c1d8c9bee29936b17b84fd2df896ed3bb7cdc2a8bed8a577da5085dcc126ccafa69f4c7bbe516312344f416406d1087b35ca0c2b974f4697d39635d5864a31a9602e4f24eccf5b966cd8fa9be0c622251e11b62a85fe235d9eb14c5703411c53
abbrev p1224_18 : ℕ := 0x1b2fcec0f41e0b35ae76f2e23934ee1f391208aa6a2eb839bf76394a89d804e3c82daefdfe21db57c24776e9961cb0c04254dea969f1f3457b3e4bfa538ac857243989337aef40dc3ff1e4d7dbbbdd64269a1665afc2f755a4d1c3dce91bc56ca7d14ca1318b85bce89aaa8a9a7c804351c38bb64d3829af43c76328591d2653950bb2672a5246a1b366b850cb0cb8e6eddab0fa4258b0aba505b9a10b40bfac801cb290adc312083691e27963ebff5660ba62f0b5cb0133c44cf0242517de27db2b2054bf2745fe8d47806be2b55871e21eb5134d7d308ebfdab0430a3f47ed0c0f5d65b3864f3aa4e811d81d01dd8be52a106180f7b05004f6171b653e96cc3ab39ff08fa6243e843c7e6aa6f7991557a990ef9f1d99b0076cc1f4bdd500ebe15ce5bdfbea6df67aa33f82e910fae071b2813537379079f298e4f57c67bb32f8712c68ee60a49721ea3ca869d2f361ce12e197da38524aa11d6e2d364e3a6e76d8ca284d4d7a0af75cb2b0dd2fbe16004d4e79c9a1d86ae088de8f5bca43d2f0ecdd381ef8aa82f4bda14f612cd3a6a3a44e859bf6c48bc98643b631ae1c1c1b0be4fde45dfb13e57ee8bdffa8c14aeba027cc5903e381ac5236588f6e95081c7d1c9884bd7
abbrev p1224_19 : ℕ := 0xf3428019968bc56d2b86173fbe4a7e50bd1ab930adce0100e5ea4d7c5f3de6258320174a2ca995ed884e29e37f1e2a92f7d1cc889736a3bd8998809de441fb663200e8d040c5712408f99575e07456c53dbbaee87e82f66c809ff98fa32bf9ef727fcd5b1a7c4daefb3b75d458e5a25a4550eaf8c140e70cffabc7ae39b19e443bce21e8de86d992a10801b067a54e58615471ecf2ab4d6b66d3d91a19c0f2acb9cbfdd2e3acaf43dba35b3aaf7b40226b19f163c9da7f55295dca09180ff6c3d57dfbbf670e3d99d4e1ebab99ef93a9b709054efe174bd84420d570da1339386b5d9b5268bb77ed300637facc7acd64d6b4d0398971719840b18561684deed692d30101e5c37095e83ba1e1ab011233888719e24fc3d1326781cd1304e0578171b13bc4537bdd7d6dd8d415cb126bfe1eeecab5a1aca7ab77a673778d5d557d20f53c73c3bf837aa8cab366885c94562317add8c058aef41d23ef33d7eeb1793e5626a83ca68267825114c5de9e26ae5ca36a3389ad20f00255ebe627e9a4c1281d6f8814be2342ca7b2f5f6a82a56cdcb5933556c6aa3d82e439b25b5bc49669d3444e6f61cf0bd27ae85f5dc7349488edbb5ccc6ec70c474201dd76fe2dc7220cf
abbrev p1224_20 : ℕ := 0x311ef217f93a35818b7a37ce3ab4b064e17955ed31e47e757d58b9200e0045904ed077f35e176dcd04f7415ff72297f47ef49ef6cde936c8373c9c7f74c7a8b84157a6f532c42f90075cf2e20b0b0c52efa2bb82643ef2e2295de1ed64261be14d37a102275e8ab21c297f1e82cf9f0a14d7a7e74f5adff38897bc542bc215d1afeac49b1dc68b82522a2b596ebc7a2e2fa34157264cfc4dd5a64a5ebf972bff57a1528a4e17379d0e9aa2d40b25d0d03ded1dcfc686057340e83f23eb83559cff08b5cd73fe9c9fdeec1f0b5115d90c1608a7c0d618f01a71834072ac9d8698b22f7bed0a1a97fb43e25daf7e23992b101d3de71cc789b7d7129111688ceed731da09b04d339984beadf551963986196bbc7ac395e0f67a179fc86b59560fc6b56a6d1b9c95173ce0fc292cc74d235d8d45767811898623cdff5a10a9f2dcf2e24da650b92f815bba9df1a7b23cde5f7ccca09e69d0f3b2d3725e4e89bcc1bbe469964a5b0109455a0347853536741a9805628bf8b6f872b0f5296eca97582431c2c4282f43145e7f891ba8c60003593812c781dd20acc92f19c9fd416f4a0782465554883d3ba20b556f73e575d8d8a1ebaec78140da82c096b4264fc4ad
abbrev p1224_21 : ℕ := 0x16a804aee9cb5e88a6aed5c096bbc980f78bae9fd0defc0dc7b8d52d123eda949f51cad531cd2fffd1f9d7c4db5acfcfb30c516ec53496ff74feff8407a1260a888029f30ceaaa52e42eb362e2f060dd8508fde1d14557fe00062fd9dff7c7180e5bb50c730b7811167ec1017863b9f3d7c7c1607150b11e66eec4f4754a21ab21e2653bf872c755ca96589f8cecd7c82a6a7aaca320e92bf0be87ff9c206197b3523b0a7c5b3b75e3cbf21730f807a10aec67c6c6a28ca67eb1ba7a943e781d7796c6dbd39874e873cdb702383b52bcd7a698b8180c9b9ac506a0b64afe92c305e8ee584f906f1620086e2676cc4361513d6007c430c529caa0d9cefdedd4cb5110dcd8682814cb9b266c4bcb07b17d8f0edb63e0b6b1889002a09df453f3bbe1721c5f405ab7685993d56c5dc6108ece81b9f9b99f4b526f26ed1d5abfa8fbfdb74e28701dd6ce56f2418d06dcb1b4329ecf5e0eab4e9c0d4c9cc23f548ce2cc5f3b5892b7250d4c8bcf5c9a42a2a96c8394aaa8ff3c124438d9eb862e85e1d7aed970ff3244a16b7cc86b8fdacedeae49723aad680770fdc26e6fbdec1577f6fc8187eac52ed593f1627dab1b61ed74f2280e91f158635415374d
abbrev p1224_22 : ℕ := 0x10924c917da7c469cd4cade61967b5080584e33310ba80c5532df52847dc0d972125e1e39dd7e8980171fce7c216895edda8761394a1588055930408cc876c4811eba3cd917e4ad7b1239f00a5fd59de00c1d290b078efe721a9d4015f0fedc873d3e66f817ee1542db5f21b6825d58adb44934aedf1e0a2abd623ce991493818f4681a25b066bc3dec8aa25b49badeba424ec03644cbc1a49afee71d147f57645b87d1aafcdb3896d90c87a49d9fccd900912da8882989ce3402ac5e8c5d432cf6cd1d10fcbabd184f9f0a576a93246d5525b391ec18aaea497222aa31b246542f30c26df60af6fc04052c6d5aa35d34f55b6a40c93d0e26754e2cc15e876ff70c02ebd8b0aa4bff3545603251fd692e1155396e9c76e373041e1645b344978807e51083e088213020bd5fa240b9530135a2ce866b515c0ee5e1bc23767586482b6893c5820fedf401a6e92c9e8684ebc107802f967f61022243cc4bb8cae4f4be364b56f660f78d09c8286a249bf3155b4f564e53d71d13d9ed2573316a23dcf689299486ed33325b0be2cc422c10875e94209291d2abdec05bbcd04b6b62de3682c127df08cf1edf420fe3f4675c3d034c2457c7ca5aa3c6d
abbrev p1224_23 : ℕ := 0xa709528cfb2ff604b747617bfa65ee1c78a03435b373ef36fdb910f80543dafa825d573185f459d0e7fb37988e7c2d0975f3a3c5edb5599383cc7013197bdb7bf1417d468c8fe2e04be5b4cefc5aaf5f2944fe1f517afdf2d68bb78bf82b4fd7e6d4f2fc2ab7d84b0d0c66a9b5762e085912a28fec10023e2f5fc5104ec01333e5e22fc1bb2a1e5bf2a24b52b8e6220783d3ac042099fd4a86ff1c858b2e118a1c277e8a38826dce2e73d3deddb88e88a4f0b9871023a6e55d2a46bbdde17ac0a79f9f7782ebb63bde8a7d8feab81a12d61163f3dc88c25c41fb33373a2c9f247e3baff25b515a66812b41a439c6cdfb000ff12fe6c8dd02b9cdcf63e30e772922c2103e69c4a92ee8200326162a6f76b232397540d6bfc4f3d74191d3ee6025965f1e562bf2edf79adb03c7ffb08372c06ae07b867a7fe909c906cfd9538a3ae1a244ab3b9df02db106ae26c09697851806f3edfab046460e0c5619ee9353f565f30e34637a4ca772fbc934217db1713f37235601149b77506d8e75aa5c153c9cabd68487afccb93d708279f960561a779f67b45d79342f02a22d93559bd4f8c3ebb66b17086d984a05b9f1bf7043393b4416d5245f
abbrev p1224_24 : ℕ := 0x4a7d49cd793883b4d4ac48a2d4e6e1ed91a85b35587b479d938306003ecd33a82b6daaceba0f6f145ea5cf20f0a4d9d4ef0b9d859cf984579ff0741ecf398943212dc2ccb2786e0d6d146aa23c83a7f647d6d78e26fd9a25d6d4bba901562070709897d4e0021cead3c3990a8769f2405a2832691377832dde66ac1cb6c657b2eaa2cb5ae41ac31828b95136257049e2269004b783b8f73a02aed4706b17da095f256f636795946f6e249a1a6bc224308cfafec169d66cd838afa996b9dc9fa278d1489b33f2080d7dbea146b3c09bcc20c7b08905fd0b6ddb0ab40869cb8b552f157e60f7d7cfd5ea2789ce2eba58ccb9a9b6e02763839dd1430b7ac167272e9402191bfe3101f013caca07fc1ef197222fe2f5e3d5be2806f570d89383f885c572ed9b470096725cc137319f0d82be749f72c5a0283b87ba20a9d9ea3d665da4222be90565b8eaecdac6053107553364f133f3bea5715465df1c4c81ecff26992e1102b6f2bb157ae41c1a72f8d7534704a8b537558e252673dcc45b3db4ac25e59c6f0090c8bb866d372521c44734f7ac68d44b37b33efa9207d82020d31e5f9d04727d1efa5ea14b62ef4d6661b1
abbrev p1224_25 : ℕ := 0xc848b40fa95d25428b62d9fda55ecf85168f5c2d021e7eb31d3029eedaa8337458913bf7312260fb38cd573f4f6c32abe747243c64cb8d8e736bbaf51ab943a00b257954036c2db822229354c50c0ada68e16df8d755878033becb1ba367bec247fb3bdbf25b1a5144e44a1dcdb528556660d228e8e02faff4094baf3852ec9db6ecd52c40fc38173c78945a17d57bee0732f0ef0ebfce7527fdf4896bcb1fb6bcf6075aa164ee94cd1cdcf157d18c780c9eddaa6d53ab88171e0eaa88bddcb4c5e8dd091fab7d0cb55745416a8ee0906ddd97789e3690510afc9d6d13b39452f837ce0f97e9038ced26df4d49cddbd1472022e165a57b0695742079cb58923cb43c5666a312ba8e03d59680ab6c3c3a005fc478978ba3aa9fb597818b4a3e0950159f119ffe99368a187d164591a09fc0f82ae4b8aaa47e2df4350283e5f4e966fb0953f3fccb5d82e5b1e2c2878f14302cb5b580094023f461f8016d6c4dc32ac4c8c1b12a9a136d1f9ff3d5a9a35ce24dec753f244968045e8d248389ea69363230ffc6416ce68b82555ab32a969f89ea1064daaae170b60a8d3b7f195770508702cd063124dcd2e1c2899
abbrev p1224_26 : ℕ := 0x4ce6a235348d531851e9e62486406d33e22159645316da59b06252d302ceac0aceaafe7f4a57718be4cd5efdc5359e9da8422d3bda55fe2a196340319476ea4807c17ad38ead0e29126af6ae723ca00b69de532f66231270d31d77a0e5c8604a3cd241fd75df56af10e0154e70872dfaae8f58bbb5efbd89146a2a98ace808144ce1ad36a15876971f0cc82fd9b9dd06b59cf5afd3ed09efe4486f2880b917c2da6bf8ecb889c0480058ec993f11b538a4023e437ba09604d82dcf8c2beb41e3c3867ba51b8c8ec620cabcfcf9f8e779097c274a529709cfdcf911407f3ea847e233b12abf0f14ad78c4a0c4f518d9409700e9ed543492dfbebadca2c2753b66864155cf9b817b1ab6275f935eaafce5b61ff4f763a699b1dc8468086141f2956747de7aa25fc29227116da051be659116bba6725ce5737a3dfff668aee25e726c532b4ad324e52655476c3e105393f675a434c106b02cc1b9857b37607f34cd63025ba8afbcbc8eb8bd8e3d196699b71b886c227e84b030cfa014379329d88a3d02c5b08ddcda096de7206c979ca2f5cc0d98a40e38d353a689bdbdf25aa7
abbrev p1224_27 : ℕ := 0xcb9faedca3e3063289ed0a98b46a6e83e8042ae0039c6661fb14ac76e0c19b92111fc50e46289743731fd061903b84b450926313edd805f352ffbff2923a4afb7143a3d5d699c8568a55ac8883f74231aa4522e3c45a704aa6396f3b27ab4d5e362e172ce49c5fe331eebbaa3c32ceb822908607fe25151ebc206dd243acfcdf84860f0d9447274c71420fcf44a6da7313b168efc77737b735a1f93eeb901010e0552496c971b73b44a4893be0b163f7eb20b1d3ed41d56688bcd05e395bf8c334f302d683e5a79894414ac9e674c3aef8faac28c24941c860b4531df87ca3b8391073b7f3cb3cf8547f69e16a580b0a6fd1d774a4408a4c6aa2d7e018599da2ba2093da6c81eb3697ea22e22d9434422792a8f7d0af8af356c5727836dfefe6d211ef77b4bc4659b91be930345fa6a17ef9a99d5b4a6b64735cad5dfb1c2cdd8acf52436cb3994238c10e6352efbceab8c70e88cd614859287f7cf498e936a69d8a2a614add3911236f5291e6a5d0434a9cbb45637b6f9a907a147e1d737b14c305c58cbab7a4a968658c57f1c2ba76e12a6c4f9747f3
abbrev p1224_28 : ℕ := 0x43dfe4f436a10210d8a458dd9178cf814d56b8f556897775fe5c397cf595de8605b541af6cb8326bd10a9acb3013d6e6c5862106a49d57511baa9550db68c3a925c1369c9cdded722e1c8ed82bfd16108e170ba141737ac38cbdcfbe628e6f1f6764b2644c341ff665fa3e8e1410ef92b6302cad54b7070a3eb579f0c139a99fd6d75a59dc17b7c425c0afefc18cf37bb13b22fa97d267e7bc8b5314f930055af571b6dcedd0926916e18313f59076a7f90ae5f14f15f1ccd83ef01f6873fd9666fbab9cd6a1e288316b18e80f78fbd000d463ab62c1a821d8d10a8878606f317c7e08a435f7a9809bee9c681c99bddbc47841874b6fa1480df02f99ea537b749d83e0fba16cdfed6fb33ee4ab1dabafb37fa0de70138f091324f4e8677f15addac5085043543fe3463bdc036e072709922ac1c92dc9f4f6810d37ee91dcea6592e686e28ceca07e16b981093fa94d5452c27552f82606c64f6894c127930209e61b2fdb7541c025506fc1b2b56e10366b9460e3f6d9791d174c7bb5324ed224e558a6924319cef3dedba79626e484263662482e82424f
abbrev p1224_29 : ℕ := 0x3858ec03d91a2262266a77275b5163fdab63d73244e3a8b584280c2844b085d513a55fd8d0d705824dde82ad75c86ba893eb6af100fafe7b9220b62c434f9d300e109e4ab2d2c1dba0ebeb7783daba1884263d0a79d1ae817d3f720932d1eeba06f2ccb578676f06d02a62c3ae16b7ce8c15c4a75bef4d7ebe11684badd4e86863d35f82d6e3b7e7d065b208e249f46566bbdad1c7758466bc3171a611170182d307d097b4cb345da305002f49282885c3a8f7e32cb3d400f94132a4406a7617c0f891c31d477f2b38d59da844b4dab0e217e8da3b7e6f61108cdab4c4419f310cedb1af640f992bc0d190413710d59fddfa64db676cf9e69987bf4ef90f702bddd1ad3bf13edc871feefc1e2ebd1b25d9a6273eda07e01c65215123629d00d33a6904964368735904f68a7084957453f6c1554df15c9ba028cf2a1451505a7a872a9f32be44a3c53cffbd0c42465e4deeb24cbe49e4e674fbbf39c97c30f96eddea10a3f6d5bd16ef243692392ceafc9908f9dde25b4b41004ea01b4d2c7955d72e8a242eb9b4e4580e4f654bec6233f93f1590b3
abbrev p1224_30 : ℕ := 0x1bcfec6c0097fb830a0ef51d5a75671cb8de4671e990bf71f6e988c0d31e1379a76e7dc840f0893002c41d4878730ab723ea62af1684e71d3d050376c235d23ac2eb237f6696514be49d96f1b7412d5d4d03503df23ceb559018de75f41db3c58e69f587ff2cce347505d0fe9ecd867d0bde34890bf76917a19b4d869dc36c2c38ab46c94ec80f49244be7c29be00e6f4c47b555e89b6993cf7f3644bd4766beeacc77e9e39ef49e54f04de7bf3ffc62a8a5f08b45477133354a0c29b6307ea3953f45b32b6795d7c9c804284b1f085fb869b49c18e325a5ef8e67dfb43fc1c7121f1a91e8a59e496e70ac926a8bfb5e1d0cf5f3020c776c0e6762eb596292ac59fbfc8e6e23fec739e6b182e62e612e0c02c3b1c5f2664826b7acbc2e3f29292902ddc57907c92103c3a3eecef8a6be01432a70149b2319d495eb0467ef3399504017d9f22c473942fd84d69334e7d65def5ddd6e51f2b49c82b6d59de159d83c9cd156f6406dd637444fff626b08029a5e1ea94f4986684719c3d524baf19d6723b8f8ade0c37b9ad463c30e72f625795f
abbrev p1224_31 : ℕ := 0x40d015d6dd38ac849cf3fe15c51a37773b6ca6532735a04e67e3dfe13b06d9d2633f10be3426e7f2363fbafd5d83077ce551920e20f79faf4ddca64f020fc24d9ff746e9dfd8badfdad38b2db84bdfca045446f2e21a688096123df11ab8f04221ad03b0d4ed09294b4daecc942f904024f6f65493f942a55b6279bcd646b6b64aae6a16b6f9c98309ef3803f95abd6633ed31b829b3ad31f749eceb8c2c0470f4ecae2e363e69ddf7ca3d06db849c502b95fb53f277d6467cb96753c967a44e7b185a7d55474ea3384ed996e0f447765925d88a85520da9aeb1d2774acff9c8ee3a6c432e304d7062d79bfdc4721d0a7a2c22f9748d377ec7157696deef852e32a7e9ccd6e97f335c27436e8a8f0f6f50b37be11cf85839026f83edeacc792ae48dff38144da11b83fecb1cbd61ae43cdcce32ee5a85c4f1da14001ea73b7e7c87b764aca87ead7ecccd64734120f21ebb11cab2e737b52b98d3ab354b44da75f2c1c2147a0e0b18b49a6b31c4e90770608467bb12985a4b5a0f2a0e00388d1b068bc0575b61524c7744155ff16b7
abbrev p1224_32 : ℕ := 0xfb5db6413518099e3c7d4b16b8f99bc7158b9d299a2e09f7525373fb12a9bdbce7eaa20a13a7d9567e44adbc70f1e7e725967f33d5170424ce40e957b48d06bb998334ca66e55c21117622ed332a5e2f10a269c78716559feec999f3341daf90337154a9f070d29798cfcc19cd5c0485f7a504381f153af6f4b20532981699bfeb0e4a4b2f41eeb526a6729b22fecb86cc99878372ac28e6efdf87ab7c84be01b4dde73f866601205cec033d838c5ddda40c81e7765d5f8eaf3c6f00e6d49a0f8cb8347026a57b75e249e7f7d7a575cddcd8f1be76384fbe312ddbdb9fb2fc3e9499a7b47adec423f66fee623ebd9e068ba1f36cf3a83a9db5a2018e63397abe7f6c57d80cf6f9de58c50e1b9f5616af2d471be3c9619c5517f17dc73a7eaba6cd3588b3b4f4a8c6969b47999ad5dfea2c4b7ee319c1028c284721ea2d06f10e0937049181882f3807858a6465dbedac072e5d67d0a795524ee26229602a4c78b9943795e776bec3477d7064838e3b584a97b5d24c09b5526aeefb931464a9a929464e209f08671caa74b67
abbrev p1224_33 : ℕ := 0x338ff0df6d5a439d2d3a858e81d74de7325e479f821692745fa817ca79fb6f202f929764875061184e69fc40e9382f91e053624c45f797d3097ce7a8f7165d474d703f577791827cefe3b8652b50e55efcd91c432f670afffc781f945975addbf04bc299035f5925a931306e51827714ea9800dd9038de258786fa808839261a3d5843c0a73b792bb928b50c216f57b2a01f7e425929e1016c481bd4684fbdf338cb0e9d70e6f9aabdba424e425e6f26e692f9d394ff761023f223e5edb574ef7f53bbfcbfb77749fe1ecede0f753fc4ec2a1625197fa47aedde504756eea77d1bd7e77347b0358a2b42ae1fc03dba86b5a9c736239899efb43e5930d75e30386de732af6347721c4e72a0846c2fb69f97f40aec0384dd87d491c4130c096959619398a9868f9afaeb8fdc56a177b53ff55643283e8ba80ead2ac6f76a3a6f46c2dcee1d518b7e06e54364934f51def3b456f9756353509c0ecdc7dc743f41a7b78f83156e0843ea8c9cadaed10e404a79bd5483a07ab0b68d7389e9e13383e85bb6136775bfa9fc73da03
abbrev p1224_34 : ℕ := 0x29e9781100a4788064d7cc0d8730f35a7af81eaf14cb4d5a4e41c790b57c2c2d08d5e77c9cfce7ec51e29779fa4a61d7510a7d77f43bc433411741100cd3f585788f8661de80ae525f08898a32e02b3a20e841712b83e122952545a0977c94f04918e02d7f4cd4d4beb964b1991ab6696e97295add04756b5369e92f08609671bac4e96247f19eb538d3a29cd5e58bfdb3224d4da9b7776e38f407b5e8a034090f1c2075f21a3babc77fa0be7c583ffbe1ec5a543dbe2baa1a8d468d7f41863e075b2b555bcbff0869e60f86b289c1d41bf99bdbeb529f62fbdf2ac853d1aa73314d99890d50b4f4626e10cad07a2276f0e8ff239c8b2046f3a7700e451b5ca832b109a6fa37259d02565782f7e222b63b5f811586b49d13a3596a21fecd871ef7a201a4240ce3861eff2e4403a3853cbcaa20ac02765ab4e35de78e08ed60fa7f2d5975df16610de89349ed5220d264f892958a6a6b5e82bb0c74cc2e7f7fc20e95f9b8e5a9a71a1148549a62dc3257d36ac370a0f4c61a30d980ea571c97
abbrev p1224_35 : ℕ := 0x1f7d7c1a4ad8c56bbd2ecb318edd99e6f56b12f2b3da18309550f56442841e5d0301d7ed77a9748fd7df62c54c0b6469a25b07985bad3778d3ab4db1f6de953596f90df2fc19d0ebee8201d530a6d87a199fbd53932c7f712c619a5daf8610fdc9db93959c6ae981151d100093772fbf746cd967142756c91f689d70a258f48a4541616c70c34343559ace4c9b9d8dae4032336505aeb4262a56ceaf992674e8ade4679c511278434930b4696cee851291fb291b867173245339fc94939b22824367d92fb16cc5bfd382867cd82ad023b0abc3734414bb8b205835bec7a388fb4d54d4dc01712673fc99d51cee32696f1a50b496a6cc2e02c74f07fb4e7d683791f2a54f7b22c2174e3859e5674d8488343fe31c7004daaedee3afaed15cea07332436430211127b41d00498974d6e971447da1a4e7083f47a00265c239b4aca8a3d0a342b44f841a097e7655c4ffb61c0228af5b6d66b6012962e846c0440e1e95e1405477db4d7a3f6df55673c032bfd72525
abbrev p1224_36 : ℕ := 0x16bb8ae8931bd02c52b647c8e127d78fcec1cbb5b9cea4036f2cacc7dada7a29f21c21985c55af94a6cfe37560b3b15f84651ff51dd46e1f749d2364089a599f87a9f4c045b12cea133120af72e1513261a1b691ac9ece327f1187e383774f75cb732a0c9287ae814089118a9d52a33420c2c2aab0554813a7d916d801dac8c33cae794ca0905ae072b401562e1dc7529199c1456d409e6553ba680191d7b352e8269149e04afb6ebc0ad434638b6d28ed99f5c4f5f39304c972711bd50276b2643e8d9f7baeb9efdcbaf8e22e37090eee01f55b354faa93abcfe2b5eb556dfd4df3ef775d5b20565a702c907e361bd23b38040e08748902b1994b278f7e4877320f3e28d5764726deef47740d8e5aef05858af728ba17674373a3a2226ba771847c447ea586b934923dbcbcdaf03bc853ac43d723717ea1cb470e5972b868de61946e3ffb36f55bc957d2b121344d14fa3d9d28f62de88e6b3752552bda8de76fe627a4c107f0ae12842a26abf
abbrev p1224_37 : ℕ := 0x180c35da8676481df62cb9f43c764feedef316f73f44615625359b45aa28b4020eed18f5cd93c45116041d0c09349152006af99ba09d045c83d2a89c98f7e854217ee54a566b075079db1c3aa81251a9a8ddd867532b2a85d07819454db7562c366d21e73791a58f139b939d364ab956e111bae31bdb45e63f4f6ee8bc24cbea092f0bf3f8223a0d2b0ed0c0b8306d4cc4567c0e341a0aff49c3130c3d305824ed1e385f1359e602e48a65c52bf2b2f22c0212cc1faf255ff976cb354b3f5b710871f9ee088218bbf8f9af8e17d553006d5bbfdf548a6f69baedb47dbd5623be42a2ada844f4a27ef1db517789428345b13416ef0a9fc843088674a6a2ac42a7217d2f89b445f24dbd3a12732645c7dce18a1f55a1cf97c50ebddfbff37530392de2c0006c0fb1b63f4c5c36d17e3f56f7623ae7f458bfce9a60aa261d7ca0a993f5f9e5fead95bec14f37a62234e65ecbdc983d3378f42a01457996fce0c25404cdeb647d866e071ffb4a3f7
abbrev p1224_38 : ℕ := 0x8c19bee377e97b402b1d443810bdb23ff6eb70ec9a78380676a8caf9cecb6ba0def040810669056bbef964fa9fb8c1d2919adaa40e26279ad2065e519f8ca670f49c9cc98ad06d05eee5498e346436642d6b5b4492a095c1280a3c6296c0a91c94609d29b6790ab5ba80bc14b6c03bfc724dafa9b871d4abb37b830702ea9c1a413a5f2b6953e9999761549cc8ded78b64fbc3dcac2c37d73cd2076bee624719d835517c6752e5f5e60b43fcccf7350d40807c304c3c9cb206f70197a6cec5771a990b0ad471453d0c54f1a944d63a429ec80180647f0319e0d920575e61622abc42bd600a76f2e1978eddd8b58bd20c65ee52e19b6bc705e77a0acf8103f86a2af52496c95c9f16663d1e6f766fd66a5a1bb2ac659a2aa44680e2864fcb280da53e6bc8e248c5d44a5cd17969f2effd15a1ff45c7ba1a8102c6bf3ac46a412c2eeeb8148e491eda8e4a96cb75414d30028f5ff0723abc64d838997ba95d9a5f361359
abbrev p1224_39 : ℕ := 0x34b6f4cfaf725478a7db39fad9da5a7dc0a9dc52107338069224e3d1758d4dcb2e35ce6dc8bfe6f2e056500ac526b5f353b6026796537e9adbd75067b4f44051a1e1d8e1f63dc5f85b043331520813562f18bb7ad48adf808173158b7c6728112661367a75aa828c568aa5ae2630e8867e71cbaaabd65bf76bef12969a84c4a2d46469fb5b821b692722210f346497464642cad9131d01de51dd1ccd39c27dcdcdf0f9a530b4f1bbf3c9badb6164662cc6af12c009a821fa568fffdb645a4e222ecc0087a55067559da705a45fa0f3266eb155df0988480fd9e215ced54cb293e3fd3ccd15ec6b42033387295fcec5631676dba180ff1a0ad2064eab6f65aa0429b71eb828d08d71d6c7b4282617a9e61879e1a5ec1220b0e2267e3c15052085693b51524376fd518fed3cbb27714fa3d378384672a4ae1d81c1e56fa96df5d421a7c76f27e69e4abd4cd2fffaf77bdf91a66381bc48f82244296b7521fbd1b9c63
abbrev p1224_40 : ℕ := 0x4afe27784b984300340eafd91ba673fe29118c0b4af6eda958634eff0ba4680e2bc5b4d5debcb4124596b19b5163f37b9bf35c8880153f2b707ef976885761bffd9cf24a753fd2d8246ab74422cf69e58dcf061eac82fdc39026c8ff329751c01f9e75c04a78aeae3edd80c67247c57663708e8652f051cbf74af665e9953d23136cb46ec2725958ab8a9d44863f0862888110214e09c8e42dc57d472c60d7db3be799d1584ebc5940510f5531b673b50ad8abd09780b0ea16399c325179cba3337ac2ef686c9ec852d8451e5c486ab55ee2d48fc0b22ab19ffd22f3fd2bb7a73a53982047daea95cd4041532862b4e168fe257edfbd25c6eb3ceee27834cfd39fbd80c6ec3175afc0ddaf50bd075081b0a58c91ccdca3979c4dd9764204bf659625f5b6fc047836aa62fb4079ce19694d3205c903ec991133ec5def81960a924d48c6f272148cc09cbda843ac80866c4d148076b60d8f6fcda27ce89891
abbrev p1224_41 : ℕ := 0x3583baaddaf4cdeb96f1ea0ecfd76e2fdc9d6eb0d2301c994b6e243646d252d5c9033e879d246624dd073c1477d8699d7aeedaff54ad1e3a8e44c7048fd2ac0305872b1056755520af9734f01c96ef6c048a014f34f4d56a95174f8fc7a742ce570ab2edddc54a742d46f1750cdade81f5ee85ca2499ea2c52c7c396f5dc2b8794bb8d59d857c782042e7107f29d4267331f6336a94e9734f3041b32bb95578b7f525c3194b8dd3fc56dd37d1da8bdaa55337d93a9ea635e8b6a44585bccdecabd90897b0b832b9e3fd51a254ab667f9b63712c3395c81f32213beae74502728b16c2468d46f0c01e1c2958852ade5a64a6b4713a0c5630bdbea991a7ad6d10d660b2c3ba5f2a0f127c107b345db54ee56764d5108e53e2ebde4de20107ecc647409c17818bfc8d361474284fa356a7421ee1c2ec7a801e4a87cb40a27e7ec12a68da913792b1c633abba50ebb5cb9ad48c9e68f76ab9e977bd
abbrev p1224_42 : ℕ := 0xe0f5d48c59038bab1ebd011073762ac1e81d67901ca3c20431c1de03763c2588cd3f53c5c2006de6ed09b087f627808889a72e10d373cd98ea2c51ea84ca1b7081e856b51025a7aade3168bbcc3965c6bbb08b7f794c2ecf0d17abec06d1a41500bbe6dfbeede1001e974acc283ec4c0cfcc12f3b1bcb5e1c4070577ac201c7fe5a75996d8d0fee23736c389ae92d75ca1b3a9cd3f9749beb1df25304d980421397a88f9ac664a0568d3d1d7e394346cf3c47392059e661d3ffe0fa8a5b54596015d37ae861ff4172b3fa4490d47de3be57a8dfac35f146e1ff1d1792c4ff3df90f612370597876a2de6f108d37b310b60713fa5517640fdfb67d4fa04c424dbbc40b9512bfec5f9f05903f0ce81673cfd376c1e6d2f27090155638ca3b1aa6a68b48760d475baadbde9b982c69940d0232827c5109d61d296cc007e75e83dadb3b190b822ac20ff06371b33fe8886fe379fc28e2f1de0b
abbrev p1224_43 : ℕ := 0xeb71ffadae8e09f7c1c37c2b89d0d1e2aee43c8c631ba07926f04854083c05d11dc108f23fbc06fc93814e298abfcc18d2a49779b46f54d15f16e03597c4d4e59d9db9524ce76397c3dff57389e92215d16c8fa2fcec9e5a55f498ed75f6fc507c4cfa750e6abcda1b150a28768a2aeb19009c6aeaa08d3be345815ade9285eba493102aa712b17eba778f9407ac515a131643193257b6b739b699640453541b95f7b9a3872eee901edb9c7c6aafa3e60eb753782b0fc865f903c81db7323e1c04fdcdcd47dd5bbf9a539a4f750c5817303e812d6db914ad1598fa38db915c65cbc3e43ebc416db70fef1396bac1c0a05f6883f8a27f08005ab994e4d18ea549c02aa57dd4a5ebfe3759766300f20caae0cd8722592676de3a81fd7f2fc103dcaf71c4a6db2b98853a390dcb5a59da823178d7c18598e5790adc4ae2a61881f781bbbda1030de914df212f56ddfd64a8ad6d52f7ed
abbrev p1224_44 : ℕ := 0x2652c8720b48cd8e9a584f90710af71681b9d37a659e926c254a92902dfd238c0c3667ca7353a08d584886aea00eaf587cca195578b2b1c111301d20170319048a41808cd06f7ba770d73f53a5fe17e87a90b9b5f227d49070a3684c995a5972a5da9ad01ef50d96f4b3ef210fcf1d1c1f879b4ae3393bb1ec7d73bf74ee1c8581e9d5d556daaed1c7b688b3b3b87c1fc1f4a56567c626d660e762bd06273cbdd595f3c7b13924d6b712c574d6fef3e5dbcd2a65fab29f944bff99d75731cce20edacc05db44f42ced104aac99e982f4b012b16feecdf4803c90c80b36859c84282a6b97a6881158fb43bb1cbea75c58065a5bd0c78130cf5e7eafaee0464167592cc4d7706d22126f205cfb344c32e66d3130c2a7411f830dd882b3ff22d7390a30de682bdb9f4edb411dc8d2c81e2dc3e3505670f51e0644e4e9182663aa6b6bdc17bc60e17ee0deb083ad12405f9cd4fb1
abbrev p1224_45 : ℕ := 0x63a8c1d1705a18feaa54f8bd9404e68b59e9b08cc0f1bce9c26eb513d15d75d65aa0130da486bcf2fd99574de284d00d82b3b65cdd58f60c3d23a09e1209ebeb3b6c3bf49fab48f4ba70e3fe1d7595243a65cee414e9d14d779ded3bbb3779c3f06ea8b5944884a6fb065b7282ab8524675dd461eab0ef1324c198f8b998cf0fec9c599d7c1149c34c31e4f6240d7076f5ffa12edcade2426f5c059458aa804364ca6c0f8fa24c36a5647a005512907e9948ac3be47afc7beb3a83118b36b7a0d879c9cb832e7a07f305df1247d1e6b1463ce1e38e0c942c278f1bf10268a96a240b379277dc32f498454e4336f30abc264223dbc8d70ef97064d2739cf9dbc29436ddbd7f02ddb3c3cfb47d4829f0c8856867b1ae97a01282a051612d74d7ba56324a46141ab0a938e0be00c73e48bc9f970d570f9528b26d2bebde76c9d98cb749c626d2fbcd9b7192c3c792ed55
abbrev p1224_46 : ℕ := 0x2e02644e60cc66c01fc45cbbd3f702e49ccd39cb2dc05a1d07d1a66f7a6428c70c2a58a8e600f54c5e9b5170507d663968f83231cfb2135f67308d96e747c6d79f6271054594246317329a039de8725e88f05d21939db9c695811134c6137ef97f4b42782323e35b20f532e6723bc631b9b5d5e593601c5d37ff5f83afcc0dfa3c61568d6b9114e92788f627326236e2ad1e8ccddb1e8fd455ea5395bf2efac064eee014ff4e3c414480a828d016cb669e7548f018efeab5273521b4622b9ec25153baf5d2ae05473e268bec5a4f27202ec30799bb06e3553dd70a39b61ef1a79f65d5b1a830e22730c65907d69c6227118488b6890cd67d644c9ea9fafc813041773bc4e95c4f62f22eb72911975210851303c08b7e97d5d7260730048a11cbdad0b9f96d61e225b134d8ce38047efc93ac37c30747ad26d050d467066bbe82213365c277f6bf108add263f
abbrev p1224_47 : ℕ := 0xe9591f5577af41c933346fd9356771cd36cea039273a968da484ac3f7438b879ee5cfde58982c722a1f9808a30138f5b2fd53a31f92d789ce2a5ce0b497ac938ce96bd842d10e25c5b0f462479518e2a04e4b24ba1b0337c69a3c0c35fd1b53d3b4a5c9583af16ad1576e2296e4b4b178e939074e01c28f8405f1d40f6800236101fb76edd54f754a31e2999144de366dfb84f04a3adb5e5626e128a0c1ebb0891bc1c9c18a6146a2d3e37386bc8be7d0677feb54ff60c1b94f66777b830a5b170aa67ee4806acb8095a4ed2970b1da7617ef13531a2f8b489e746196617f837552fab03aa6756dd23616a35c9daaa6b29b7972a53b3963299ebf8cc1cdc21abd98c37b1368db8664481f6239012753d8f65900cfdf727aae1f62a606c95d17fc3a4fe7893912d1263c2950677645c2c44f9a576c29c800b61529387bd9885c072a6efae82b42b237
abbrev p1224_48 : ℕ := 0x9935a2ab364f21d9f5b746599ef9683cba26a13f830d94fc85f2d2de0d34018300cb9d1178cfdb31509a9e5de0aa8d84dd7217964c37c7d3b76be8fd1bf31553fefd780ec1f344332ee3af4ef5cceff3c4beb91405e34a2d07aa3ec064af747a0eb62978975458d55c68bc264c6ed0d521642e311506eaab38bad754d186dd7da36bc0355c2b1255aaaecb7b35ee5fd18ea2f6ab3ddb0f829ddc751b5eeaecbc4c403e81e3c157db72a06561390ba1ef3b00e9ccb784edacd54ee4405b83fecda53f316f401bbf175d101f3754b5f0b5b3c870d7189e020690747cd7d2ec697301aa5b91490794cec9aaac4f077a22d622f89ef40b25b3c641b4e50333135ed998279fbbcccbed0efd6de2c58b8d50bf9675a14cd96278172533cfecbad3da130d52dfe17cecdc2a05eb4d9962820831bcf8fa2f24b9b30167f61516ad204b590262e44c44b7
abbrev p1224_49 : ℕ := 0x8b4978aad8f4345bb7de7c9e489995f9736b85bf0167fa638cbf6d934b9c05238cade81f5520334af5500f1c3daa10ab35dbdaf2c1a5ff6b39d8955079cf2aac5fe901320be3c12d178b64c8ce2c2d4bd27d1353abf92be76b819216da5b50d1add3da42381b8f70515e12fe9a8b5dcf34ce4887e399b92037d54d419f6af4296f34d31c303065c47058e826154229cad4aae04f1b7406ab97e1790f0ba22307d09d065abcbbd3769e2cda32573a7dee839af634947aaf5f612441a88a40ed117eb3fc2b2713e910035010a2960029928170fbebf1e8365f31115874f468ec45267a62a94e1cc974caa7f782d120e42e13b217e6c01d6faeabf60680d0328d15b153781cdfa9d1b8d9e52189d2af23bfd6b6312e686fd842277a8c6f4f8e7fc60db21327cec0f683ffb510d9fbda732cc1ca7ba5044b274d72e0e58d690c528edb0f5
abbrev p1224_50 : ℕ := 0x4cd9166fea75140f4af65668fbeace54a99c6d19ef1ee26be3b910514432c50ac933cf840ba7d5adc52357c8f5e23e297ed193482438464cd0777e84ad22d9c034ea7c3eec13ba073920c4d8b85efe821bdb137d9cacc8c64cf809faf40f121b68bb813f047923002ce474692920c0ff8fe491f2b289c73de9d6c9854f2086b5c1c4de67d3f7644911d8c6b3e86b1fe2aa4c9f1129a11e29b4e654723b62484aee9812d00f2c90668b35fc987bb2bdaf39dd4ba544570f8ebdf8c2f670e13d7f7cf1ee8898277da9f0b8e31e5a9bc845798558e441145e78e2f09d8ec6edf28f660f54d9ee0e6e8b77dacb67f7f8aff3c24c73b70d84fc915e37437b5473bf37cc4930f574e514bd193db2ed4b7677329536094f1d67f961ae914c83dc1a36ed81d1980eb86fb52f97d75cb3de5727a3eb0252a4260e61719fa4bc305b80a79755f3
abbrev p1224_51 : ℕ := 0x87066dca2177586356acd56237a53d9abe1d0547507bdf6bcac12bbafc321381f952156b66db4150e08a39257d33ccc9fc1e6d5ca8ab011562edb7f0bd21a298e1a2dcee4cec83db0f3c98b9e2c600eae9813a8e05f62e35377255eca96d6c2c86ed66e0be10b745ea2371d79da692479ab4fd5ec74d4672c62a1929d86d21c6a3781484cf375ad7a2adcde18bb1adad0184b487ca1b396d153cc2f49153854d54707674b4413add740fe2ae6826f1ee37cfc213bc451100d71c8fe34fbd1a596ef8012946f7a2cd300b9975cc149e4d6513415a334cf4cdd3907db96f8694e64c1a4d2bc540d06e12d7ce06147156e86bb5d1cd7f4b0d5d40b0fdb99b907284f46a5ce9443447bf741897c2c4d8f4fd17bcf9e55defc3e3b0ed53f36bb04aa15e9b97ed4c8f9f6d9f8c973268a371928ef3a3dc434d9c1815a4fd062eb
abbrev p1224_52 : ℕ := 0x1e0e3f70892c6ff6313f1612ea170715d9f78f5739008df5d2780802cf90c9308167521c529189e63c5c775ea794b2d3033ac0f8679c6ab5ef3b1ecd4e51c350ffacaefa175d3a998421d0e68d608eebda03632fde61195b1532bf987766f62e3c50672c8e13fe075f0fc8994355e884394663ef4b111fc44c712026c5a21979950c7ed20925d5ae15bf14780410e62b0a38ccdc898031b55774ff108979ea7a2676f9fc21e6f412abbd1accf9189c03fa607baee58ea3bc34f216c3842fe2bf90beb5cc54e8de4b2ae4dde9df3d6bdc929eab46d04fd219ac5d7430d6f4a523bb975b02e9295806181d503b4a39fecde5a51d8c47354c689fd7dfe35f4a0cfe414c1b15dbed6fac6abfeb4a7f9d4f2c9f7b33f6235446df2ea9891bb573ee8717e3ef554d2e9729daba2a3f461af0b81913058d3ed2353
abbrev p1224_53 : ℕ := 0x3647c8ced9efa204dcc6d0b9dcf20db2fa122b0e660aef3904e907b2001e50b583364ec2ba243094847d74b3f9d3356938da14b722f74575b91488e5ea007992bc238c5fe1f4aca71575824dc0917cec514b32743fe516c419a457c3703f23fe9e97875003c0c6b62c5bb7090db31458e5dbae9cbf8e72427548eb0d95afd0188789b2ebbf40440ccb9e9edf11ba49724d27d29993a43eaee548af4ee925cfe1a75308f4cbe88dd2aec8451a06d03c71018a36534e39286e632f083160df15c233377299ceb8d3d366e1df990be774777a174a8286a5905228394d2c9213a145c8b3424cf8628d1764705f6192046538595f33945c8b8782701b771a940b0e1a8967aab7c9a4986a8d428958ab66ff8312c80046a892b9704873e386bf2ac4405635d5057d288b6cb4d4a8b5b1d57a2ace3997d2cbd3
abbrev p1224_54 : ℕ := 0x31c250cd6524b3995f4c94509782b1f92ddbf9e612c2e4d43e1610556de80adf1fa6f7c766410be13cd1c4e990fa5e75958bbc8cddf14f1273ca373f65b92d637da5f8777de67c0dc8957271e80f7b4c2c1a12b4bea1f197641fbf81a74193fd3c28eee56f9be633ff35605be9ac325c325a2a5b1cc5d60caa119de2f8cc8267d9edca25591addac015645299ee200358f4744ba4e27da818f2b699a442e79c53d62773445283f5f3141519465c71eabdc22e12da1f42ced079d801a08c7b8acd28b3b30b7a7f7d6adbab54687980b102a0a693e93b469e7d68c99a0f371593aa2ff4053ce8e0199c9091e44cf7339d1d3596c9e2dee327ffe276dbb946104823c013fc7976ccb06c0666ac3d36f7a15d4f2a4e5f0a58a2fd07039a60ccadf4da1526bac7258b54d87d10409e37864f5918f8f1
abbrev p1224_55 : ℕ := 0x148a36c770c169f5f1b084eb074ed8f88b5d790a0c1f64562cfd56485e09cdf5131c0177efe47569a70df81a4ba0421b94aa15809623272c55da00f29c7f111ebed7d8412501880aefa2b4815d55181a2a080795ed2d4ceacb9dd8bf1b1bb36348d32bfafb6ea289cbc18a6899a22839362ed00ce3718f778666bdf7484adfa55fc9591222269efff7c06b083b07b1343c3fd01da04af1fef0dcffca4a3a6a5bcaa563903a5c2c7c3e482e8b3b252a2742ea49b7d21158a3881334e2ff0f95dd738839db039a1c29da3f43ccd40a5193ad14c7a4b7c2ff4bda75ae1bc24b8d723fee781997ef2793d68726e8bd12417224830d1f4276d136402dc538bcb136fbd309a02fcb394ae4463992942f257ca31c247d0be47750a1353c881dc28a9f447b82c6c8898001f6ff1c60bb2fb
abbrev p1224_56 : ℕ := 0x6d0e152787be0355cfba06c07dd8acebb793ab22f257daf97cfaa36e4f565fe9cf391f53a5f2ecff9268175fff183edcd7c0f528757c15cba13929808406b378c6802adbdf0a1b1dcd8270e766e45b66a27dac2c584d8441912a7c42c5a8e68976e1f3467884f841c5e9153cac8a7721e4b60b8be286f7f9f81f755b4c701696732cef9e3e3d74c0d36b13f8d11316ccbb75409ce4aa53bf3dbc999682cfa55f37e0fe3e4d002160e843d38edf1886ed5ae57ae0b31092d84e301a1eaca73ff8ba2d7a4714655ffc0e8c6c17f09dff1cfa64c7c915ad4f140cc2abbc3bfac81ccbca7b8a8b3af3e72126c74e34d8d2cffc90af43b765d3df82097bc25db70c7aa261fa0dfecd832c44e1deea47797a9f657ae73c614b5be99e9e375d07777825acfecffe1195f7fd
abbrev p1224_57 : ℕ := 0x621512a16a10b064e752229509cd16a1f80a7d57042635aa9a191dfab38d7363669600ec8b9e6c6e340e82c56c79a2538c2e0f48e8112fb780385e8d789221bbb0b8d3824d0a5267cd8e0f571fff418f4fe6569ba135f8f770063a518df4126e47d3a1aade51dc98f6ff114f557fd523004239a7923193d22788838b39819b845616bbb38400899599ba7b234b25712fafde42343a3667a3a0cb1b9491990c28831a5f57e19eec9d46c9b298f810e41a80c80799db208c2df86f351c6a57920fa7093d392d6eb873d3507d0a1ea6bd7485af9cbaaecb2116d8944cf55dd341c1802c271aa5869e681d24c68cdd698edc6af2fbd78f2d8e89fbe21f9768e8cd7785bc947d7cf8516fce0b7216a70d0e5f0cd49bbd4ded71bd5906197654b8903db
abbrev p1224_58 : ℕ := 0x621512a16a10b064e752229509cd16a1f80a7d57042635aa9a191dfab38d7363669600ec8b9e6c6e340e82c56c79a2538c2e0f48e8112fb780385e8d789221bbb0b8d3824d0a5267cd8e0f571fff418f4fe6569ba135f8f770063a518df4126e47d3a1aade51dc98f6ff114f557fd523004239a7923193d22788838b39819b845616bbb38400899599ba7b234b25712f740ec55810b43fefb31e1f7f4a7ae3a03ead869b5ecb6ee8e5c64a6fc97a4198b6864d281bf0ae94a4ba8854979b31c03b004b4f4ed6374313f714e5648e8d247b82daab8d1ae3c0688c0069bd6767cc56ce6efb376d5183489522c64e0aea65a029b33c799b6213b013c43991de3e6ab43b961013969d2bf1aa52126c94bc8a7379f706554d93340a80458f4d8a802e3
abbrev p1224_59 : ℕ := 0x14839436ba0691d343dfda1608379a11cd71303dc23d25f679a629b3351b2e146d9cdbb37abfcdabe448aaecf299cb754233844f7d6bebe9a97f781e443ac0a3376127a4f716fac85ef4af34d4d1ff78db88707b3defb7ad7ccd5f6d244c34f28206489b9836c3546f58884c75228b5d0b5bbec97d25387490c0b7ae4a49fa84b27dcf3cd9f991928060d6f82c5cfe15fef3efc4c6fbf902881e151131c86054b6d3c3a0914e41d237c3cc7c5dd7105ef7a383af00eef96d03ebccb6c7f3879b1655499da97fc744e3b58a1b3dfe85c2b8a6720bd9a495a6cf4ffd75b10223c9832885da540336314c6d266a18eb526bb57445840124727c0897d39aee4c18bbf74ccdd6514f57fff36564e71cc7c2e182a71c4879c7d6039dcf2e82399
abbrev p1224_60 : ℕ := 0x388f028e435f5a516fef29df9723f2bacae64d236ad6bb48a024bd2474a9c6d6ce01b3334fa20fbdc6ad77256e4dafe2b3981693b1beaa4a13618b7d60e0faf3906132ad6eced6245f89ed854c8a1818a5e03e7500fed60c50e8f63ca05919f3ac7da653aec7626a89816db54ccbba5f62e6ee2ef9323e6d83ef4c434fb6cd03217d0adfaf0c480e6f1724b9240c2b875c2006d93057adff0a33822d00ca1649a170f09ba6899e78b413e78fe14a5a5ad0327b37ee992d34ead698862579b88d57195220c30ac79eaa9e6424a7a987c491eae4d1467ae8f643636e4b02419d3a1a787588376d627acf2c0fd88bacff19ef40f923c251f0fca103a237b3084cace004438cfabe228f0b11f22b54e083f78a124bc2e17d2d
abbrev p1224_61 : ℕ := 0x5a7e6a7d389890824cb1dc98f1d31df7ab0a150577bdf874336dfb6d87760af1499c51ebb29ce5fc71158b6f16e2b304528cf0ec4f9776dcebcf459567ce5e52809b8448b14af03a327648d5474359c10966ca54ce6489ad4e4189fa9a282985e0c90a1f7e0bd0aa759be2bbae12c3cbd1717d17f51d30af397ee06bb2be14d1cf2e77cc4b46d9b0b1bea1382e9bbb1abc42cf77a2d056d67fb8ad1a198f0f1735f449d3a4714777901a4626b764c6b3b8abbb87af646828f20927038fcd8441d2d473876731b716cc5fa05414a17b3d9ba148ad6a8c33d02f4e67106df138d1a65f7a3cf127d2f4bc57141328b5967256822d3fe6512062782e7c7072389aaaf5cbdb980ca27fcc41402bb77d42944c58f62ab39ba2d
abbrev p1224_62 : ℕ := 0x982bb67fcbff3327618f8c306e8e00f1272b7171f9508e5e2615bed3a708f29a00c9c2a7ff0a29ebc985b7b90ab4a74be614c152d9842c8ac2b56c194016c3911f44a083932f69f3efb65771a427c5e09f60cda4e569d35c9830848afffc824a231a127eb1ce21e3ed1ad3cf5052d07288f269c0a22533bb6072e3d176954a041b07cd0eca36f90b3bacca34fc71bc54ac53ba55783c0e5afe5d0bbc4e52904f036b0db9713e93d4e805be598379f53b6ee79ad20e70920330b6c3eeff5a482bc9f390adfb6b27b668e4ed7dab694990d2c16c914024a833f09731cc4d0c4939e3760f2ffea322a3d1ca2df47c42eaabf18b74a25cb31b3a8313787ab4ed9d11ce78cf8db7fc14303a48646a32f6bda17ae5bfb
abbrev p1224_63 : ℕ := 0x2b616a30f9ba367e65eec4300426339523aee10dad21cc387ce36b6cccfb23856ad8055187fe56122f2fd007238d03ca6061244c12ad6082c853a5f1884ae88008e9f1528d2a9837db6d913b31a5d9c3bdaf445137b54286b9ecc325ea548735a23d06fba30251804397e5b7f6f83ffc2952385ff77d34f2b5700116a738d01c89b38ad9745f7e4d5292d03ec9502b4d20f6b388a4be7c24a93218ab9cc3a0b7c73c772554bdda70d4323b937e836fab1786c47b89a5dff52403962187956856533ba0dec1ecb28829ab7ce619131b5d0bf08462cbe88e188508c336d92115060bfb0d5c90b3623d09b770842b401a1b50c7d28f8333086dc1db9d168f2780f41f42b79640750ddf651afdf1a83d2d432727
abbrev p1224_64 : ℕ := 0x19671755f4b47862e057341c47f92a1ef70e4b2555caa878e1f87ba4094c5cbe42b3bc80dcf47f6eca4a3b32a9de7bb45b6c2746120721a92ca2162fc2136e62fd0d657cf4c81c5f2e9067e93079cafa2aa2c504147e82eec466dbdb5e1364ed56fd73379479d3fde63984558bf8630d05e54a6e075edff40ee025dae0384f48855141d8c6bbf55da79984d0174255435592b0e04fbe39d2995301a7ea3c70c78ab49f8f5141eebec878882a0535a9349869062f837d2ef51bad023e20296ed2f152222d5a623ab83ae9ba2075ef8769e22f2896ad3e56ff650931ccbbe63e774f1e2b88ebf06f952abf60123e56d7b652e1875517aec93634434a7e700e8b21de149fd156feb799befe6db37
abbrev p1224_65 : ℕ := 0x469e7a9b44c212239de634757c8e2915f75d570c9355d9c4bef1c5eb5d7902b7066297783431faae9d88751d2cc0f4af8e5eb0d14256953f2c390634c850c10627b353e6b798149a21dbb93899e555b09bed206f55c0db9aefd220f4e0d04aa3c37f3073cf0e243592471add1c8764f6415ee98bc57d1b5a3e00b87737421b3c40eb732701a6c4faeef7a9fa76dbc81e0c71c9e25b3e197825dfa0cad4092bd257d32a8db3876d66857198d35374eb01596114b40927a4c5fca8c8bd31fe0131779160ceb87764e517eb0983f1161786e71d4384b8707cddd461b740d8cb87fd94a41033b0172574c7cd907aab318512a95a3658625fc1fc5a0c7e9195da8d31187440d597e8088a896f
abbrev p1224_66 : ℕ := 0x9da489d441317996c6d615675ec710e76190af8ffc3d68313f8ab918b97837e5b56feb1314d0c50e20fabfea187a4a7ff2d13138fb108e8a7e2366e8273d8e445f1209c88bf7d42e836b77c967fb7cdc7b3a06a68216daa6616b0a87571f1f63ae70099501e37ea6c916c50d5ec2a715bd4178494103f5794931b061a3309fff7405efcd56e4978f29c9e328fbeb69d98daf3616a70fce31d7991cf36be4380e203dda292a0b0fd5db7e58382e59a09ea6cfbb72c5f8daec5518ab57f9b34b315baa0481d916be5fa7f8adc5ec8de9e50728f024619ab6d87feb22a430e5b66ace51d8d4b07d0f41f71ed0c8256100c51c64210d1405081858753348ab4825064c4f452b5a4b29
abbrev p1224_67 : ℕ := 0x5eb3975c2bca9aa01b75da5d0802f310fa0ebff5540028f72ec348a2fd8b2955c6557c39c42fb92f178a6cb6ea64013ac118cf1b121e9c50774a9ceb4071b8fcc6a1d9c65a523175670828a0c58e621f6dc8354fce749750d52c9bb12dfae0d43e5ac1c81cd32088769ad18877021319d3d83fb7ea06b0fb0427b712229869bf33503cdcf1e32a78debd842c95e4e34007c523da18e61218ed94abc8d4d0bcd0a355bb69fdd58bc61c1cdeace1c40112a7693420299c7e54ec7f4e7907e504430ad548e7755d94f6bb44fcde4a8d5c31a889e121191597da6a8cf686ff1a4a8eb91d750e35b03e99889e55ef9f22ba0875a4708b628d4530ba897e3b8e54363a9bca0d1c1
abbrev p1224_68 : ℕ := 0x70805f492468bef1e55ce6295ebe886ce00de7d0cc59a2b9e099312f94596b2537c0677cacabd607efe95ef43f6d25d9fd56193ca7c583e7d0778b69ed3c990b21e5a39060407c8f5aaecebfea33b990534bb9a97613c139adb965efc52d132c25f4563035f1a51997697feb8fa5dba946748586ee23349dcc88e174080e52718c9f6f92e4d5147d3b345713011db6789fe5dfd4ed97aa0cb97938e1677c4907c458a211a7690b80148791aaa47db34e62fa170e914230542866c0a7cff6419c274400241601c29909c45785dbd651f98b05d21f5697e0f3582438d5b758d5506db2d7b962a6a1aa0446098f475b93744feeb1b1cfb287c0eb84ed54e49f37f77eb
abbrev p1224_69 : ℕ := 0x1c926157a7b9140cac0756e5ef6d57791c754f30f6f23174494b7a34b7f63397aca2a470eee68fc0fffa40c0101bb857ded0c974fde9050e2cd127785cc22efec38787001871e6bed1f381b6d5e48065ab80f2332a2da6ea13bd4eb6cc7d39b1d0c015e39bec19ad1a436db1aa93c6025b09467baa31937548434572cd3876763ae2c03592e4610e34ac248820ba0faa4e8f3141b8617566534a150cb8ec95d0a584e808fed322bf3b837b9059fb6e73317b3840618886885efbd2b774be0af043d6e36ec69d705cc0f6a6d86a496fd632004a93ee5e795e47b7fb547e25316decc4938894468ace312ef3e3a8ffdee5d497631d5024616094ce48068345b11fc3
abbrev p1224_70 : ℕ := 0xbaf7bcaf1d7f1c1c8797de99271e0cd9bafc7978fa49a491dc4747c559de5825fee5380c9ae337711f9ffadbcf78d6888de2403b91d4b7933cf1bd8cb5d9057c98a740c9d9479e2140b22caf8fa728c76b89f5c6a12054db5be5a77f511c7e9de61885bbec3b6308a440b8d6ebdc7259943086d465dc901a2661fcf8963e4bddf95a3a945f2dfd69f9fa00b51678210439d890c52444d0415d6e0c54d899c70df5243d592430554bc48b211f2cd9ebcebd89c1e0105339a942b257db3eb39d20c3ef582d62086ac10580e654bfa518c0d536a35eaaf63231c3f0ab886d34f247e3637d09cfe028f8824773b462ff3b30e242243c799881315f
abbrev p1224_71 : ℕ := 0x2465f59ee0f2c889ef2db9410d42c8aec46d1c83cab6ed3a2e6325237fe0878621a8a1fb0e625a9c597a72a31a2db7af1f5201fdf82e1554ece92c1a9d44eb75819656fab6db21b451e6562e3f65a6fd5b36b247c37ae7d50bdaf1b0d406537116680f220dac2b6b644eca3ceb247dd44f770cd0c56015d2dd3a34c0715e9516a18ac171119912ccb2d32c41900d4d64442c2ecfa58e00104aeca804dd5f1475a5da45afc7e8a3243fc749046f2dded744b3758784f4139689087e7e24d6a84bcd79b070a86ff92565520ec9649ebdcd99af8809410c61c66d4e2515d74d5c81d62451d9f4d3d035215f32a24b1f2c63c4dbaee6d1a5ba2f
abbrev p1224_72 : ℕ := 0xbdba25fa2650420f908fe833539b35d608f9ea56bb7a47f2e7425de964e880d115b722e88abe134f5d3739def19b9d7952fcd4f0194fb1ef669ba429b11c55c821e37e76cd4f8dfde0e827126d7e2a0d0e41a31403b3a3f2bfbc1e3b94bd0c6251356bb10579d65aff92184fd0fcc458ee01f2e7eeb9896bed304cf5ee4461bd9a77916d3b6b884c494887486bed5d04fc4bfaf6a2a2828f363e862e666b59bd5bbc409e5c8d5539e8bd2f1036b429a1d2ab8b684c0d8b31e717b16a1d6011f69f3dea2c01363aa9eb6b31e0d88acf25a1854d1d2ea72923c5c0753b9e40c406063f73dca46b69961b1a05183f93b00411
abbrev p1224_73 : ℕ := 0x7c880714fe91ea1a4ebbc61ab47ffc9c4d0162a9a1266716a3449f0ce8c44c490e716d20cf688288bbbd9699372648956a003a6050c61b1ac248eb4af272a4d23a652b62520e32f9e27e95bb05fac3b96a47a50558fe6513f113ffd857bdb280be7c086450d2039102bd10fcfe11998ea87a17a8f20faa0bd6c6cc38ccf26e638b6b0dad0788765e7713a4f1aa480b03c2896bf2f2949f1581f1ab0f99170fcb7f347d9e8784933faa28816894cc4acf09552ec216092a960a5197b139ea76882048c3e1c44e69f0ed722373470f3c6412e5228be1d31d9e368852c0899e89ef3a86be923f20f9f5f003907ec8891
abbrev p1224_74 : ℕ := 0x1c937afd170afc969f996def67c383b231b84c05584b41c53cb076765a949a66116ee513cd028be363567be659e9bb3c8cfa82c6c834324f30c212633f914dca59338ae9bd84f588018b3ca7a17cbdbca3880c5fdb78b5a41a0aaf9cbecd24044fc74ea89b12db11496be10a2118d3ed9fe2c7bf183ae85ef61c6723f5b3e56288cf4c2e958732549e4d609a39bee96595654a636fcbc042d60cef4d404d47aa1bde9136f64e33a85491b3a1ddf90b22b15f6b2f4ad80ad7ca99e0324b18a3fb396fb5181d552f389c7c08dc986cf02133b73e143be01d908eabf1e796a0e2b22f67a8a67d2f79c7ff843
abbrev p1224_75 : ℕ := 0x10a1f4aa877029c6de0340430e1d9d6ee229680228d5ae6c9606c240495b134c7ec858e69d497af1de341ad1bd3f7f7ae674ae6e57ddd431de43c43ec2a11694305337351335409b3c9569c604f51f20e62eac5780feac077d0b69e1ad6b20da4801fe176517d036fca91877a08c4bb3029689e060e7b71cad83a38de6fbaa55216e580748f9d133b3cbb4228a19f8ae5516c6716a4d32c3bfe9275d577c346c4cc9333aec040cb15f7e64a8fdfcaba98a3af342de906de0f17d28f0b6d992a66cb2f78c6aa7a60d654895a1d905bc6d33b5d41d3b459bff7b6ec9be09fa46e680317acfe3d93
abbrev p1224_76 : ℕ := 0x488f9ea25134050dde4254bfd86c0c8177aac8a4b7feb7bf7fea5595b6258346d76d198839c57b526ab4ff0fa9c771c01a4de4cf10c9d133c24b3b3d380ae35cfd1cd1dcfb84962d07a1a3e438e7c7c7dcce1af8b2a536a027630f312088d813fdf861e17d960a3292b1385994412cad1b10118cbe395163bea71b3bc531ad069b783732a08cb17b22a30c911b671b9e8711ae40dccfc8c741851b8bb28cc868543f216c97032d207cd182511ce10e4450aa7a6ccc31e8f363cf7c24e0da5259423be365be43cbfd547fa75fb339c5f13a091bd90e3d12b3d7481ecf7ba5045
abbrev p1224_77 : ℕ := 0x4f6958950f2a59525e4d1e5d338d474fbf42bab9872b08a96c60ef723deeac769f61e657e0fc3f40670770b2d30925601c0f4c5ded31f15b2cea9143afe17217fcb31bfdcc6f43d3564b593791de694d433fb408308e82fecb3d0e33b17009e9e09e2cc19f13c0ab1fb8639a0f56347115da644334b57e033993d4e3fb86566db3a7795134e4218a68b2e22864d7a94aff2d2f6aaa66043f6cd1d4fb82b91665ddaee55e73c9f04e432e6f28777db269659dee64d3b7273a02085376e9c7a99789f7cb1c575321a513dbebfc13beff9b311a3f
abbrev p1224_78 : ℕ := 0x72108106e572f5d6fd736dd67054078e121f45c342f9c0901693de4035ec80bbefd497485dad4dda826225d7e5c30412b1b7e587cf376197e0f1c7163fda03e55cc05fcc53a34d1687b9cd24a506ce4dcd45838741b6e552901bade9cba5ce8df996a84dc4f202330e7486351b724542c7532eb7c290f5d90749d43e1dfb9b820ef2efff5cfb33e3fb58839cee40f42affb22533a1cb08fb2918ecbb1aa3a1738787b0d9dfeff04afd77f9cc4a149483b09cdd6bc55526c030c73bf340bb8ab58616d1a884b95122e0c67c25dcfb5877b
abbrev p1224_79 : ℕ := 0x55e9c6ff7c018d9143d1e66c18a0b6cf82866585051cea1feabd9388814e11605275d73b005a0a8af523ec134ad88589f02dcc7f3aee2152e1173e76b287b59a3693d95e30184656faf4d7c5a4097510103cae460fa6d23b9c19682f980ef584d0680b5851f9a4056261f2ca31f72a0e9a6e0f2c4ef0f86460e6e06911df99d9a38eda51ad9e43abdf5b035d111d62a769b831a88b900055e824a1b6a117e247bee6e01bc5ad5bb23ac60d3dbc8dd8790331ae38cfbe2c1627fc6d27b15144dac27d880f7b9a03fead745ec605
abbrev p1224_80 : ℕ := 0x3c6eceb7242fb19dcbbb85b9fd5d38b6312b3b3b95b0039ad348492dc50a1d8b5f10b9dd450ce90982a06990cd4a18080bbb737d808b5e440f02f0fb9c4fcf2f3c271bfff4cfe095d06696a28022ca034c4488d4d3a8d38a6e3e195daa22e0d7d18235164041e8bf197db9faa7d99901e12911758b5f1a20895d8d814db110fc1e061a2b91199ca75b0ec9401325b3001cda2c6915d6ebb29bd248c125cb62a956e8993a366f38c79d40266f82277797fc6ebab0238846467e5910b0ebe9b9664151e7b8739b12b5462e53
abbrev p1224_81 : ℕ := 0x31e7e4836b82397d5a9e291081f3cbbc7146627692bc4ba5d7c4c72ac0720e7d00e1380af54e60a66891aeb656f2dd5792c5bd83b7c752ccd93253646d438f0452b4f122a5d4f4ec06eff8442124fcb518feca2eed8d11c9da3695c5eaa43c277d1de678c66181e9b6cbedc700118443798c1cda2aeca7d9e085e4ccc101eecbe277484a04339aaee135682ffb28a256b2f61b9b1e35f26ab7f683e1b6c5fa856c75254b18628f28454f4a2c72fb9be48b915bf60e7b90a3e37c5c60275433c9d75fef6cb8f1e028d20d
abbrev p1224_82 : ℕ := 0x33915373e7b9f7b9116df42f05e4681730974259f902a158f5afb09bc58ff209d1e4d800fd798b6464d16e8629cbadb082fe70a509544a30ecd429bcc28874c7c2bb7be0a3166df73eb55018eed76e009e1708328ea5ea994ae0505ce927c43a5eaae876986c580366519f28159ff7ced0d6dd95c038c3e614c4a86ab4f60401e027444a396cae653641b163c2ebf22ea98f905a0d710cb8488ca99cfc34d6e742916bd828b5c1e8721023aa7e632ba543f531efc81a340f6deb125050948c3aacae328ea9bfa8813
abbrev p1224_83 : ℕ := 0xa5043e3fb25318b69e2ca6fcdfa7b37d684a6decb66ed11cabcbcebf44ffd3529fa9199cc4b8247475d161ad528bc56809949ba9b774209c8f73b8c26e8175b26f24bf9ba37af97d957766b62f7e2ccec6b01a3b6212eeb756010129507f40bac8894e485cad84d6d2f1943d007dffa9bbe52e7d39944c85b24b41aa316ec1febf7ffe2b058a58d62e3b95bbbafdba8ed837d997802b8e5cf8f1885e6f5e27f1c6c107ece601636381bb86a54e148563372a30f67d596944d90bd385ee80f19205e8f972c251516b
abbrev p1224_84 : ℕ := 0x5aa758358ff504365b8cdbe2a11defe419ea7544060ee2163d8907c2f266b4ab42d03ddbc19e03642cbaae41bde8b822c670ec806230a31ffe3a1328ba27f4bb44c36af150d0691f530a4389f0352445e64e365942ec192c0d989dffb57dc5875eb702b2b5bc26e0d2629f161c029c59c1d8f8582f7e0e75e2b3f88e524fbbe8de05ff82c0bc99d7f13e27d0a5f29a0205845c3ff732e4cbccb5fdff17b89f4b447b9d9233d1d31f2328d20c7c9690f6d519d2118a8f3a0d88cf26f3b814cb6c1c10175a4d
abbrev p1224_85 : ℕ := 0x224888de71fba45a224f29acf19a1a8802c05e8ff03911a93c542e38fe30a00b43f681d8336950ca994c7d08259de6b11dc0d688cb063313d781619d801be9917063ed69386a3d23ced62c05ddcd4584a66a79d2e04a0e8851907c4ba978c5c96d444e14d846a4cc76a046d3c331600023bd2100c38c0afe2adb1426db395f458f701bf2700134b0f12a81d1b4921ae2a176550ab7b0dd5dbe1e806806180bbf5f54a0aab09c26510ff5d53a7b5d4b6bee6f5548eaf801e79d134580d3f832547
abbrev p1224_86 : ℕ := 0x89894a719d246cba14cc3fe3b12d4c191dd7dc24dc89ade75ed7dac80ecd9a60d87c64ac4ee06b7b01730a6864c32d2653c22bc3ff181e662aa58297f265725b86345cea9196252b1bad722d1907dbf79358699ab5301e37f03619c1f75c9c9b7640762c9e2fc252a1a95f7fce79f6cd56b6c5a45766480e8399d9051c93cd37b70e597a817aa02e68e9cf8e2d8ef85cd8abeb816ad82a167b15a366ffe9bb0cd636f2fb3096eea79cb3cc3ec2fb70f916961c2b127a4cf5809fdcfe469783
abbrev p1224_87 : ℕ := 0x20f0fdb7f047856781567d9b908e7433cd3e6c76501cc2f7a816a98c5ce5a9b94a124822d11371c9c57b933c610d03e2b0277f250c3a78eb23063ea919ea3b15765c3bbca15a0dea5e83d6c14618527b14d3880d51b4f0815ccea95bc000e86faaf0369af70b62723dfb95d43b3f4e1b6f1f6436e8e65abbda79f29e8053bb2b4cdd0871973cb726fadf154b2205210dfa7ae743e4494e0a02a5473eb61ea904b91e90c57907d69999e23d529e0d79104d685
abbrev p1224_88 : ℕ := 0x1d5e68da15733cb660ce1f166416d1da18f5726aa196a276bbcc501b78fed4c5b16378bdcc8b25b6c8cdca1182ca8f52076ab78564ca9c62a605e28eb775dc32fc111500d45cbe85666ac538460a884551b8e9a4cbd1f1be6808a45132d554c455a71d50a228a150970fcc5fddda3e33baeedc6b54e1726d4f4328e72d8755ccca26151401c4a9d7ab47feecc1ba624fd684c59f376949504e001a4611a3cbdb4a51aa7034bbc7be190557
abbrev p1224_89 : ℕ := 0x1ed9be313b82459c9fe180351044bcd6ecd10dedfd368933efc96b831272b5e045673dcd55bf72a5a77bd1143ce6e282a68da058494a567cae4bd999b16176c44c164e47371cdd7ae99d52b3a7c669e33eccf2916902db54c7094fbeaf7909a6d2efcb3bb3f0bea8ea428490e147e1488c0728b20abb62adfe35842270a0c5e2fbeb0816d0e5e45c69ded9bd45382a5d016fb2273a4ebf7b693269c8c52d0799ef48a42cadb6955
abbrev p1224_90 : ℕ := 0x23b01cdb98c0deafd979b2d4172ca30d08a6af655797f7cbc1679e3e70c0df922c6e60118818183af14951655c4b71a9d3bb67e0eec119af19ffd6e7b3876c88bd2c11f23161cb175b20c60048c34794a76552c969fdc210a3c2ee2b0acebb3deeade0b822a533123e078334f7328df3f272b876313c36f81faae4d764bad7d96bfe5f56169b502a2565d483806382668911e77541a939a8ee94bb92f54ab09681d79373a9
abbrev p1224_91 : ℕ := 0xf52880135fa62c939c6b5ff4f64fa7c27f56c57e8cec1b7f2bb1a239efa4c847e2a9898174c976e57056fa7b2882a901df13c35287a2a22b160e44587c09d174ea5e2f8f009162906198eb8af30994affe9898fec8f518d879f9031190545abd253549d735aa200cf1c6fa0caba970ac307f5c2c05983f75e5d475aa857b57f39e3a5bb47e977172dac772dc234793453a0d53004725e77db07e3acf6fcfd75
abbrev p1224_92 : ℕ := 0x45e0f480fd5d16ee20c6463fd56a0a3402b6c552e56d2fbcba09b3abeb491b1fbb3aa6cf596f74309528d0fbd585a8fe485040dd0a468a53e9aeb0e5d25b40238ac94b0890ebeb506f851ca790efe80d6932df099c7362b716e009fac76d937a5c2a4ff6a2d0403ab7e194bba12e589f13a85ce6589c393f5c360b2d4bcfcdbd294f189dc1b0a1d757b70caca508bd2768f571ca1e52eaff6e665
abbrev p1224_93 : ℕ := 0x3d7eee0f8e1ddca45a31d21bcb1bcf8b9fdef757bd11b0d00689242de0ebc9eabb854af12097c36599368d06f458c0d24d5ea472c483e604e1aa2139745e74b53fd4e6b4a80a3b76d96dda13d3cd6c5803838ac0e8bd6e9eec1d8e766428e36ff4ca7c25cb9f676631531697f8fcde942296f36766769960815dddce3053e0de92c706d21a1a35ff91c9d1b66414b4100085491a7
abbrev p1224_94 : ℕ := 0x285ec095e016cdbf66598bfbdfcfdf154fd52f27a51013f0b91b56bcffb6fe42bcf5748f3ec58f527832659c9248230642073258f7e3854353628073824059e8a373f40aa8502e227152723f6dc73b839d1b5e6ec5c66cf3dcb551003427f5581b179e34f9af9901232e353dcf2b7aa5d5ef5e9a9ae907904b1c7f60f126221d39b22ff0c5572e8184155e437ab36df0f3703
abbrev p1224_95 : ℕ := 0x6bbdfa64b730d1d597d99fba112735a9ac5863ae8e8150919f768fb8c99b37b1a049783a0c44308c2254da443d67f7104d6187b4d515ca44059d30e9195c6f82843a19e0f9e65a84fe075619a48bf0d006b2a25bcb679a79f68f79e82c425591bc205e8d9cf7120d96ba81512b0470b04e9e8b6ad77017abf9cc7f924bde914f07424f0cb2b4e6ad6dd36b5361
abbrev p1224_96 : ℕ := 0x7cbc06f8f2d408ac1c91b167e3acaecedff657dbf3b213152c005fae1395419ba44b97609c3211906902f9d9c074cccf3c8dd224ee885f83ec8b792cb2faa9aa75d4c881bf33fb15f4079850badbae0230c229fd0f26351008a12a96bcc8c1ce0d722f22838006a42adf07c04763c3deeb0e8ad745bb839c96428a1a7b41ed4695d1e2f5ade9b22a03
abbrev p1224_97 : ℕ := 0x16f8d7e5b18ea74c916c860c36bdfc1f068c76d61f5717f7ab09d2b20155b7fbe6a9f3ad23885f05605e230a4cf6e7ec06bdfd965a5da65b28742b67c992dba59ead9bdf3b262b65059689b3af93843d54370f277aea465f0a39aa1f4cacd8399c7f15ef0beadf47037eff92a77abc71f5f05bca5ecf609d190bc9510869a93941a2958c1
abbrev p1224_98 : ℕ := 0xa6ebee4406e097c8d87743100be90749a08a91d90443e49c925546f4671b580ff4fcf96e817826a25f2afba86b9d2bdf22063a2d2b0bf7e12877f1ef2bf6f8507c5c4d1ae6c2cadb597cfb93ed8ff9406ac3f0690bbe6c6d8c4b2537874bedbe2bf97d90374863f78d7239866e906c32c1be28371b88aca67282c873
abbrev p1224_99 : ℕ := 0x2b7f38d86363e2e39b553d4ccd945cacc34b4f62ac983a0c08dd2a53c17ec8d6d71272e7d5cbdec1a55a93559a14bb2a91e76ea4a2f661604e9050e947a974dcdc22e7fe7fa4e31fc12fbf671b935f527bec7761ff8295cbb2422ad93978dc92d1bfeea6db0e7e354c79c0d6ddfb934de5b0cae826b1407d815
abbrev p1224_100 : ℕ := 0x5eda30043990f3906f59ce9d05acedfb93d09a6e46705f753eb32972c6226e4313c366a60b5daf6cfc881e8899225f2b4dcc68b7d6dc782c97ba595b8407c350d54ecf2ac839284a64ba044bbe13bcbc1b329609e2ae35978f31dbd0ebb6d6148f1895d1fe58ddcaccc5fc44e71fd973fff77f16e707
abbrev p1224_101 : ℕ := 0xf91a91606305310b40881fe652108b7b833f1e6e12b0fcac1f2f722c2af9134f77efb387538e2e9f2a502f0b97098ffe5b2aed4d2563fe822e2e4ac669ad65fb153092eaf05aafbacb1b51709ab855cce01e904d7ea16e515d670b4371852f789e4d7a7872810f8a8fce71b558606d589f
abbrev p1224_102 : ℕ := 0x22017f47dd6b0017921e624cbb943cf4323616cd81fcf6b0db2a0cf6883a9f6b55ae91a5fb1ab3ae8ea9698b1070c37293d0d5c629638a249dff6ce1b69e62ed80639d5b49781dd5839ea033384050bb65f40c33e7ee2e2799142fe5f1a77267ae9ff66bd3b0d88e0f507cf85
abbrev p1224_103 : ℕ := 0x521bcd0530069c4f342a7b46327505e876a82bafbd50bd721a3e985b431b0340abd631a98a36673aad1855eb2db59ed6c47f226f9c1134c31f73d69b93a67342071ffb1e8cd11ab376bb148f2a0e21ff518ca78e5ff37874213b19d0958df4941b44cf1cdc677
abbrev p1224_104 : ℕ := 0x307f33f1da30e64672cc541dc97957a509b03630dfc81abffa62b9d5835e0d2128098be1d60e582a0ee435a7837ac2d9746ac12e0d3629e6dcfda50048a0469d5ea7acd21d0182bbcbb8b1f48d76da1a9c5588449e2010ba517fc4109a57540bac16e9ce5
abbrev p1224_105 : ℕ := 0xa5c230dc90107baf16e6de2d109707e09cb74cc65ef1a67a38a69d67f378e3c5ec95e27da86c675e4e412c6c40169e90efe369dc32333c8c4b79d9c542e52600ec2fa8b6ef01dca98f40b85ee4e7db5c84360850b2cbd49e36d03a5741eaad723b
abbrev p1224_106 : ℕ := 0x2e8f8d71658347d99bcf03a631080fefa4aeaa256f52e89f64ed599dfc092f65d3307ef8b66172c8e55ba314c27d6b05dd47fbfde6104d52c1b6de742e0f26fe050c9fca19fab104d73d5c093283faa3d35e41de9e41ab48126ad54397
abbrev p1224_107 : ℕ := 0x1492e91c8d07d0da795085836051f932d900014b4049dc5343cee6f1921a30df4576f6b918dd057ceebc85167489dc2cb29ed3bcf8ba5cb806d7e272e3e1c40f5fd7a69ad9ce511fc2e79c0ef339b95726e9c746c6991969
abbrev p1224_108 : ℕ := 0x9bc13ef34f363e2ff7ac95751a352f79466dfd86fc88329e3c2ef61bd79b8b1defd7174fb59771515a53cb61377a848d6b59c299f7e64effdef45a36923514e83ddb127e2b7aa94dbda0856d65106becd5
abbrev p1224_109 : ℕ := 0x192d67199984e23da886153b8745caeed75d53dc277307352415c0d91a28d524d884cb72cba2e2010d742e759803e1bf65ebd8f35c3c2ebb10e47fe7a4bd77d8a632b1d806f299d2a4087fdae047
abbrev p1224_110 : ℕ := 0xd38b70c87411fb08d2fafb6d7e09d3df2872253caf7681ffe2cdd037a579d59115371bacd33e5b299cfb07cc8b9b856afe35e67b51919bca4feedfe1104023787d757808fa796847d
abbrev p1224_111 : ℕ := 0x443a9ea9a149d04a4121197430522fe9535d88eb0bb0eb093f26237a5cf002e93907e959a941f9b2907421eaf1cb0575affb286733a39b5f2651b8ce9d5b3f9e0ab0008281
abbrev p1224_112 : ℕ := 0xa5c4896466b94eb963135ed0b1717c2906870642b73a40b17346d329eb683e228ae688a951a612fae656b362af2157a9ec395e939ba86398cc00144d2e116f9
abbrev p1224_113 : ℕ := 0xbfee02e897f009a8f2a05e912830fa30cb5e4fe2f8b27990ab9e5da7885749595ceb88acebcddfa9147be01d9a178241c332d7eb1107f41e238021
abbrev p1224_114 : ℕ := 0x947cc267932cefadd5665a29913be9ef861c793848213a12ac914f4a3d1ddefb8463747eb4715166c21a71f241836171e7ef13629
abbrev p1224_115 : ℕ := 0x2c962470073c72361adfb655a151f95f25f7be29ffacec4d9c15410ce4ef3381432330e4b839a2b39bc7192cf546d
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_0 : PLift (MO239499.linkOKN p1224_0 p1224_1 0x4ea3076256103b24826fe8835c1ffdf9d0a0c135ec8847421c8cf8c9b3a9a263e40f28f5e3a4df9b83eaf8397f5569229a64a9b93e28fad220cc2ed5aa1e21694641251029fb1444e0d3506baf434a9197684ba6860de78d0525e67190c0d767b0e245d78c7276a96e4ace23526e73bb292aad1fd5c85f5e11c4a7deb11e9e348dddb3b222e4a6067fb397a4b543af38cab5394b294341a4268276fcefbd76795d45f475bcc9ddafc4b8472a269113e8418ccd944958acfef9055700f0f4611ad55d352596e030066351b13c59a765f3b93d86f12dd1f16e9576bb10447896f4a9e30c46fe95c5c2e6b2d53651c164e719397061b92a402adc2f348d2769212d8da678c03f8772aed3c7859c39e68c4e84387a14ed4dac6410a6b049d193b3f3ed4cd19562895c88df28e119c6d011ad56e8ffd4023a2841d32d3669a4a388585d8c0e59a80a2af02f63484489afd245335169dbe676ed98be7338f0468249748d64acd4c45e9708d0510d2de9796ab22d021e5e632a56e90d4e9808dede701933664bd6b6c0222b4ded8d9943b3b760aced7175ac60b2384f8a68c56579dfa9bb41fa115eb37fe7a7e58199fc64b2245fcf32a8839a2453391a7773602fd23c8429d6e64b07695b5ff8052b5ce5467055bd548c86c79b9a9c4f444061e2adb12822d2f57820b27946419b8bd623a187e4a814318b55aa2415163ec7 0xa43a2daa09ebd1d0329565fd0a7e809f91014902bb0e1e33efbbbcef5f67bcc945491d1a014bd29dcdd1e13b17cbcf7ae42082a13bbd74f544c6c4575fab03fcf936c9e543bc3da3861e31387134dc2c7ee7a9fe320dfccc0f56de4262335c91813a317380567012d794be3f9e80ab3d199ea65e5d1635e75882ee0b71c2c5c8f80fd1cbd31ab2a6ca0fe5266e1b9728cf2c2638b4498adb881ff724cc557017ab218a4aec7cb3ed6d9dabf9fc9f89d02db9243424433841b46142373936aab2dd34c199fafa7b895bb3cf4343bac774a933e5e2a37fbc7f45accae5446adb282e273af31d679911fc3e1f3492e14ce9c7c246fa41fe13d5c07a49a5a975bdbf31251b9857657693662d9d54543f11d2ff96210236b6dfd5595d3e8da88cfcc380609298f7055cb428348c1d68ec3d091017da45f9e53c50cd5553042811262658796db3a31f0860283d22ff8e346a25f155eddf87c12b38caa99e4e8a6fb90dbbc3ca369056a1dc9ece9afba3b14e14da83a880476d962fc83dbc980000b55991a9ea04c90b6de65eed0256674b5505cb88eb182109c40be60e0f8dc613e01373889848f022c2fecad8481975cbee758e2c4201b0865344da4a161acc3857794638a8cca0f227b706bbc226ddc4d6e1fc02d201fcab75bcb71c806392c6e22b272dc63ca2dcea681975669689fd9ae1672fa75805627971fafa94f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_1 : PLift (MO239499.linkOKN p1224_1 p1224_2 0xe8f237e90dc10ec521697a5e31f897f24d2fd0d0caf54bb08fa2dff76851b0f5172c9d3b3fb96644b87961b3c0baee78f83a2248a89ef20ff86100220e313c4df2316cf52edcd7f4408b843c4dfb2374eb0b6fcd66170ffec68cc5cf406ca8573ae4bfa536249d05b6fd8c2eb0049f67ab6b5c3e61ce08e13a09f9ed2c4d1978cdad79be34fd1d67f860e2f66d669b200a9d996f29991ffec65a29508e7bac729f03991ae8a5946361e99a7e4c05237b8ae184f0bda40f62b6d74ada768afb83304d36ef092d3fd69b237d62aea15fc69b5c988dbd8905f15d144bd0462e4d898e86e6c8b5d152cbd84b4efabc9fa32b88e73f9d0a83a86b835c3ba830d9f8695836231ce986cf6352e0ffdd53ded2a7d926fbbd0b63f614d2fba17a189fa53cb5e5feed1e9cc90a0ebb18efc4e94a17de78c7bea75ddbbbfbd0d83e6076d32eb582a11168d870d11c66498bed38b5f929ba2851a668de8cea947a65ad11193ccde86d15751f22e37baba9ad03e1b6ab24684278398d6ef431bc4fae0b76148e9ee08b8e6f6fde5ad1406985d2877c690a8c597d0829dba95cdbe8389721f93fa82f9d08c16884c659fc8188d2211fa3f35c5ead596f9cd2a8d23245cb30380ca93e2e0e71ac34610eb03f960834dc9f345f0310a510c285d337a0c855aa3ed28e77bd2a2ee8e7800a04abbfc7887d59e470e354bda0b092b016 0x69e8d0b4832eaffdb9d8414541dbaf8d374a777030f71bbbbec3227e5c04cf57e6f656752cc7daed2a96e4806852110fe17c2cd1aa50bb0f9cb93d798a57983671c87971bcaca9491ea8854f5fc169d2fbce85d0e16017837cfa8acda1c448ab8c3784eec2a8d22946d21be1ed01fce40b706c9eda838cbef03b53ce999240b294bed89f89a5430596e3c0071bf5b1fadf5c72e74f74c34eb03ae18e34a6b83b3833318f50ba6fa465f3c52f8f936c86eba39ecb451ac8cd8fb56729abfb65aec22b9dc14f94c0f00db42fb43d0e73922a508d7c14a3a4e2b79f7b7aae49a4b3ecc6a8df5be90e122eb376fb80c9338293114a09816a8aa0920b1a917484c158b1c81f262f182d13b393f9d40ebf8526ff4e19993dc5b7c906948f0f4af767deff6a568421746bbc8a30b6cc87b2db8f084fb1365f4d228750f6f48ec0ec1fd4a88a72647b3ceab478ba951d04640ff7f911c47ef534c9a0e680218790a298c5dee217c7d53bae83ce81f0416b828ec8621a869190ce8e81cc7d52010e9312c8cee804de1db851d733df6dcc8af6b63a4979db128a13b471d297d3f9c5175360e73480c27a7ac19774d3a0836385565db9f9179f83d89767daaee09084afe0688c7f848dbbe041e5d3fd7c91cba2a2a8473325b33c0e37d578b949848cb9391e7c29c064957dae89d4907f54aede59bcde492d3fa7470c76edacf = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_2 : PLift (MO239499.linkOKN p1224_2 p1224_3 0x42f841b379e42e25454a93b5c9ad1f625a70190ca2ab9b66210fa185cff5034d561f8243dddf5fd86a655c0d98c74d2e90ddf89b9b3312608955e9e48401d48e75468145b88001b6f7770950d2f8b0721a4ef6db84985ce50357084eaed21cb160ece7f544a759df38ebeeaaf98a6d5edc1e95a5a6f87df030713b76ac40395625517965359a42a6c8f48829507eb2b87d90861c199ae4210fc81f5a312ebe8ad8e4e44ba95b58cd6962f18e5160214af83a3b4d1b8b407a0749689542abcdca16901b704cf6b042ab4950f33b1108eb5688d7fddd6a7a9962b775bfbd12bc34e27ee7baeead348bafa11e7937fdd0af26e37f90f082581c8ef26375455e67d0c715bd905a2ac747bd1ea3c47e8c3c0c2cd0912c2be496fa6cff902dde5d93e1f9110426433ec345b311f2514d81e9af42e547d0cc828414ba5991bf0a06970a21049b9bb1b2f2db2980bbac0e6226275c597636af921ff438ffe24b95089029347bc3a4f945aa99113da60912def9273946c5f69773859fe50523a7a04f7058a35d1ab724c17a97c77bfec1848c5abef4184dd782d897493096f79cf06e2fa6fdad49727cb863c13dfa351578a1f5a721c75ad0e8b82b5d4aeb28174d6d56a45a5eafdeb6df32ee6c584f6cfb0966f48214074642f18c32ccd7ab391dd9c2c6c9cf1d31ac1bd3ad299aa39f5ffe09f4f7af01fae3e6037 0x4c5cd07d82faac5572a78b401575b321047ba7d01eec82cb30daaa8898f5e29b88caba6a77732a699103114a0215328857664116e8ba26a704ad1d093f9379ec5e9a99becd9125d6944eab2cb22ab1c63d5f305b4097ee650159c16d78acce3cc4f441d81382f727aaf6548bf46c1d38da933f975e8cfe4fecefe7467c31288021f19c22800d76178df59c9ef9971335dbe64d52480bb2c7566536b28baa5df3f0855f338be680ef99838e8007041710513f55a49ed70539b6e6f1d11654eba8e4173f0b83069d413a4e712953658180609a61385cddcec438f4450e1ee4c26ec7b6e806cb195997e185079aeadae3d0499e513265947ffbfd9f11f6de8a5a43a51530e6123e0419700f5a5d90caef733d1249a0c9436c9d9ae3d75c8509770a2a48932682dbdccf7bd36f9a95baa4142349a1bfcf6dcc93fc0a6c0bd6dfaae38e8ea68b07ca0bf07691c389cadbfab148c5fe935012c7797dea68c2bd8a5fc8af22a33c61eb3cacd3280fb25a3ffe5285b9c0901e1a58c17933f15fa667123c42e6d523154d8d1d06d0389fdf7a96550b3d70a2c30c8ea6109126ed1ef62d3ca07cb0a90fad0039a823d41671aef50679bcc2704a9b4c392b2baf839e5ead7d2864062cd542815fec70929d0eae70c264ecd2e5d2d123952483c9d10c679123778a60d7fa47dca5278041089218b8bda2da761dd876c63 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_3 : PLift (MO239499.linkOKN p1224_3 p1224_4 0x161fdf4ffa18f0814716649718bd805a6de9a9503addeb148204ed135a65d6e3df21965d0aa2c4d4824a24b5a65ec4af48d1b6edb452423f102050714397c80489d3148fe990d4b92bc2646cf81ad1eed6b577963b4b37a24ae4100ad934073795ab17191d9aba48dbef7dd507dc82cf014ec40ae757cbdea2942924c1206f06b9260936d591ee13498548ef46a5e43b3c73f0164210a0ef425ab651b762cb3a7e96fc1fc50218c817164207e65486d276602e0a9c1aa155bbd2d89db874d717fa254c22b03994dd5964b6001d0c44d1b9bbf33cbeb0142551770664fa5a1bd614f1e7dfa08853a7788d8b7475b05529ee5d945eebb0c79e4a9d1b94fc9f27e149fa5173034e3ebaeb472bc81526bef2fc9ef5c6defe4517c12c8163e36edc4fd1c909d630823ee24bbf38718596c77a95cd72889f11aaf7746ffa918dbfd1c3e11c65d42945d70d1c913340f9c3a6fcbca14a61f6c952cde4aab68a497ab966b6fb2bb054ca845aeb8e01d07206d48ce7fb164696cb8fbe32f38c22e0c9ea613cba53790d87e9aca25e253fe68c791d0adbfa9b37c15377761598bbba6cefa0cb7c4cfc858bf45be5bda805250369028a8da75da1fecf31de1dd0a4e61ffe909a9f89cf6c3ee29da888a7ee6cf50481a93820087d10cce23d1a77d1927d3824e81f8d9e98c01ab2767513e1df4062100034f419075ef5 0x15b91375bf74eb274551b7b17eed0154ec66e7e621f9ca558c71f09a975173ed9a43529fe043e40003982a12727c9465ec41c7a4b4651dd0b621ab39d37c4d0f7c6c728dd448a87ad26f75b02f253de6c9d80f7adabaf16b0032410838ec7e7eb61ef5408d525a4b19bf4d887911c643b71a5a22a7b124a4552049219bf8b1838321f5befc88123e0b6c33ec7d0a82d93a2d2e365fb7e6e7ff075b83a44a8f87a8c52cada026b13b984104f44a197180252945f3ebacdf540f8b81e3bf513d1fbfe6856b3b391f86d6bebb813fe6ec5805dc6d1f8f52a70c08b3b0358010702d94bfc017918e27a4677b12c6c55617a64e5c1502c7ed47a287f19bc30f2bdde1a91246cf3d93505108817b6be7894ee6e75a4e209b7664d7ba4c7ca500afe460cdc6960dca6566f90a46e604a38d1b914ef133365ba557eda0364514183e96ad9df5be7904cfa4e85f1d554dd0853cc5842dbaf7eaed4bf6a4e78b396a292bf180d1f647b95a5aca3ff7ddaae4dfc0ede976cb9ac73e4f4c58305c5b548f3d8ef62213f31b9f1b9dcd11083a086db2b13db7c825e830ad47d0c11745feff2b8978e658fb15679885cb6819c2f391e2af88c174e846b241b3644b5ff5e23e45890df2701a558faca7ebad486ede44b9838b98b49c4f595dc7e883661e3491f00688f17cbbc9ac4f625ddae27651b58eb76b740da01531fb = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_4 : PLift (MO239499.linkOKN p1224_4 p1224_5 0x74103e2ade65014e1f09d97aeabbfeb3fdbd2995a3e5280d8872ec7b166617f23106e558b8191118b26e3e64de83f2bb18a4d44eecf7273731495a80d53da3c9918e9d470b6ebaf6acddec81b22d1e300edb197b6d63c35d78e8123199bb366019018100cef9c63e6bea84058e3b9023852a30f799f8605bcf577fbfca4ae2b01c7139c1c45c45d8ce066872948a71a9746d62ef59fb0a436b66367cd6ee15085900b333a397558cba39b1da227dd6de5f4efec71145c909c9bc9cf10d095e370d2ab75f5c8c020e4c7269d1a4faca6cd96274d272cd2f7e8bd2f59501c33785598a8b5d386698699065b64bf6efbcbe10451753ed54ee5a711afd0af519531e81a4ac7c2b1cb17f753a1e9941a1bb367690d182c44f4549e2fc78470b236ef70ffe1a422d18d534f51b7eea611a75a37be0c7668cfbc3cfbd940a8d786884ca47e12d3c66ad00c23a99c8f681208c2de445e210faf759c084a7a6c5e7bd64b8ad6df790cd074df554f98386e9c5c4f13233c482b80a8df264541fc5adbfee8c3486e1515539fcf369608bdd18e011f49dfbf74c058a262a8b2d8e06de93b8d321e610edda711e452c799faa47f678af4ae7bdf0d881286049440bb86804a8f5d3407bbfad1126d3f3fa08ce3f8426a939c9be839018b97bfadac328433e83524c933a6dd7fe2ac4e8028c050092cd80b2adde 0x53955c2a899d3a1d25ce6b7f3d2e32969f9f9f16620535eb6ab290ca221d3a7d52a1d4446c4a1632f8d209e6e32a218698860515abb32ba2ec326da3dcfa7c570e9e0ca037d0242416c1b3db595399d9da9f49210c47813e54506fea9e7ea87604a80ebfd902aa6cc761f06950f081ce67fabc96853739743c38a171b7c082ce9d15c919e6c950475615b1677ab13fc7037f894331eea403e7f3795276c75932eaff61cfefcba5809bf32c31533490ac0c57107555ef8f5ea6398b9f0b9edefe760b0e1f60030265252d303e84c6dbf18948266b4cdee1243aa8770de8dab6de015a0f7d936c071405c4841285161683d3b4706edaa7b25c5de6ae6374a84a8ae18af6f2b8345d553a7185284926535f77591cb46891e8c3ea1dc0bc3432922fc79dfa8a610c666dc57b55159686b95d1c8ec89bc7b4ee3226650182d827f0d7b697b98fd9f3ddb29b4135dbdf66dc9ae09ae85a31d2883fab7e88ba4179e0c01bf3260796124f850a4073d25376cb82315388d8286995b0d33142edef444aad45645704f43af3e4b4330030144034e2712c7dc24a24cbb32a60fe592442fa9e18d3f267ee67e9c24abf712c64bbbec1e3e09cf834ec510ba99bf95d0ddba36244acaaed73e9f15eb71ee872680d3d7523e2018de6ee2a0683fda0172c48a5a206f34c21b4d4557d825d526e8effe67f927356 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_5 : PLift (MO239499.linkOKN p1224_5 p1224_6 0x155499813d7f78dc1e1218a5d10b747ca638cc9747595ccf9a479585f6a309466d9cddb8a02f9b59b9e48beafe95953b0f1e0f40d4fb8140964a9eb3dbef83f7d696fa14638b8a5950d93885783c4ca7d4b53fcbc560b3c483ab0a283cc57cca4be7d04f8ccb541bab386ecced2d614bfaf0036e8367f83fc2343bfba1df30b5178a95084533ca0e5fe213f9c903be18bea0dcafbacf4e10b76d0b217de06880326ebcf96d42bf7de528ae713e29d7e019a1b0a27182cb8afa96e917d23939b25e79c6cf41b29071ab51d13690e71bfbe54eb93f575064fbeb00991a8934f11fd73c41d839cae4c260f864da5433c8d729196a2ed77a3e3d8ec1721f6dcc6ccdd65e2c34b8233896b77af6fb7afcb8d9052f343214d9c96928f1d2165f8cbf1689127d717744ec8282310d36e3b068b686be452ba078b20884a1d56378186aaa94e2e173f9d36c03a62cf04c538a31502ea8b8b0ca36ecb93c8a898d78e7ea2de47c3272a1e75f40b7919b5f50d8fe38e0bbb13e0bdbf60860f7759fd53b172660f4f2afbe3aa18b5a552dd75e204362bdceaf21fbfd8f37eb24510f0141503c2c9403c1997fccc433b68564a1f4931e181cfb659d3faf18212aa000abe77d2a9554d2afb20c57bf1d1c42487dafa768fbdd55bae1ce82edc15c9c70213c8eb6402cbeea587012e4c116f57f6ee 0x39685489ee1293b91188b60ce19c9a81a313d84abd843613220a2220daa8d59239d13551bb934c60989151f6085815127cff1154399b9be83d84dda4f3c93c7d7e063279e5d67514691d3edfba6fdb693fd27f8150aa3072432950d60e7f26eed7277f7f74e1efade26072194cf121b95d0a0e58ed2b1b3472c5a2868440fb80de1e3be11f7c3f2727c478ed4563dfba50ce7d88c17458e108c9e158b89d41884d57036b39530edae298049ac4903df29fe8c0dbbc3fc76bb1d3dfb834536370751108480f3a1a7880ad084899386d0698a6892739e79fa9e69999b31cb920e874745bb08004865ba5a865d0175a75460f7bccc14ec7a1b1b57669cdeddbf631a01ceb5402a777d064ab1f7d6aa803362123b4a812634020ea0db1ef8f78089ae74b604674b433dd066e405188d6715b9997fed9ef8d54ccf7b8f5bd44d00e91c462c0f3dcfe6fa1d18547f2aab66e3ab619f33d6810f81896fcbc98dac0d5735f66770d82cc1370998ce88f086f79fd480741e1adcdf13329cdcf51149a20850888d3db382b3973381deb2f6846c0c16ba302f423f3d45a2ff712456091599d82ed3f5ed4151243ec4f5011983b49f81b652930f74496c39bc351cd2b6377306f71b943e6ed87ba86efaf37d0e09892ebccd676d675a75fd937ae5424bdfe741136b5dcc7589b2411de3e5c256 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_6 : PLift (MO239499.linkOKN p1224_6 p1224_7 0x9ca4ab322e27a3a9ea641c135285684f0327c273fc8a5f0a5164a5a251c0551a6e0fa364c97f246008b101f4dea21e38eebf4b22cce19f2c651342cbcc71d5b40d6aa0ec96de0aa2d0d842d5892c2dc180dbd6d9adc2e6814e2e9aa55e5d66e338c385bc2fe5069fa584a732989fdecf6581061776e56e77c389ca055b07a40b6374cc0b2f6f6aa9e31f410297613cc54cfb6866f48dd66d19d108779ed973d4e5d1ca7e98f270ea76345d9986ab3ada0c277de7e85e5a90975844cc17928169562e1271a29159b18670777e2b4985b7a66ee34ff6cb1073985b5633c99dc9ddcb6fa32a32f429ffae9a79e32ce7107d3f795e1ccc06bfb0c9cc2844149e3d77224a89cdff65ca28522482f9ee8319c8995132575ec18bdc451391f30b1928723ade5688525ad19c63a164cb671f28911a800f565d93e3815a9abf6e95c1be493dd0f1324eeb323325e4f8432c8d81c9b3d4e66bc934e23ce9bd793df9fcc5c382877387e475b826e51e318678bc7f62089a1a0eea5238e3f2f2c95c3a1fc23d62323dad6d7840f93fac8fa9763e256a4e853a6658db192271884294526c8d2b8c5868d774842043edc04db0dfd664ba1131694ae232b6c137fda831157632b82340f9c76c8673cfe85b0f6addf6f0ec7cca455ab894a63196191cf50e3fcfea6b537c3a6a95cfbb071473 0x3c69d99562254f37f7c305e9e57be041ac050520f73d56e85859ce9e9dc74f85a9f2c25112b281488e641f965e518eb1f6f3426c4cdcd5fc055b9cf1100c17486e79ea572cd7e4bb7ea26cd4f4e786bc702ae852c02cff5e15ee78381d92a61b45c99e03194abcfaf7a10206f065527d7f27fa1844545e1a57fb3c5d05d69855e5b0f6d41e0e0a9541140483159b70715a6f449d6833bf78ca2557e49c96d8612e15b68688fe389ba50b7f8df59714aaa554c3f13d8720c2ada391563417ff2e53bca968b7ed5bd8ac7270a1c6e49335cb34c0845e9e39916e4b40cd168186617ff117dc341ceb641099c3d5c38dfdb082f1bc913046e1827a91bbdfbc21373bc49dfa499477ae2e46ee7eee9c21a40638e5995bb309ad88a9a1ceb4f933cb29efe8895c12f8307e51cf6e23394f37255267af211328519394c986d1e39153ce5bdc2e92ee134003dbc255ab81092110f43261f44f089c19ecbe1f0d051ad6a718e8a959edce75b898301d0606f4e64ad03440460ea615290589f1fc789c08162c544f678ac049e7c2b8f86bfc87b33bed88658b208d430cfd3f2026fd4b1b00cc7e7cf9610adf4097aec92ddb3ec68940dd08f736528e48f40f6cbfbf10bb4fbd5bea7c2fc941da7a714b95417b5f342cf2d49fc4eccba7aad21f525833fecb5b3ba01f301b180c4f9168 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_7 : PLift (MO239499.linkOKN p1224_7 p1224_8 0 0xf10f3f86c26ba977efc700c984381cfc7f34a6616c45510ee418613d1df187c15620e272cfccdc7901c1108fd7172b092fd58097911b23e447ab1bca690ec5e626f9cc3ad277b587decea8a93a928942e41bd43c34dab53fb422a5c57cf20f74ce45ae9c449be36bd228faa669e40d435b53f8abc9ffdf4cb731b488bf24a4b42a714863b026c1c9e5949ee04ec3233da36f003f9fa03cb4a8479004188412fb1234b9ccf8b98830bc4ff5683c420481c37aef98745d6b2bfaf8478735aa9331ec749dd343526f2aaad64b6a984a9e214af10f5b8f57640ada53aa3b5dc1ecffb2d96667b6cfed48038de47d5b474ae2f3d2b5859e9201c99a8ecd1b40d9856c3b54ca933072523086d484e19b88229f522fb373322457bda3955ddb848a96cdfd836c7bcf714fe902ff187304ecabc4ab3e7025f53690856a72bdd7bac2b9a977f2244eefebdaca0e7022462645b638fdeb70b6ad230ce9969a543693170fe5fce6565f50e1e59f08ac59ccc601d365061c6cbca2d2201f3245d3d36ddf053b4ddb9932415219445065a3794d08bd1dde66381930680889c96507fff56191ea23102d10af3baf503f4fe9fa5963a27c16ae0540aeb1f7c2edcfd68eb4209708300fd8f6c33f1af62acff20796a46677ba28e96778c93447674db49ac35e10e22090fc7f97eeb3d5120 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_8 : PLift (MO239499.linkOKN p1224_8 p1224_9 0x40d592e58de158a0a631086668111672f59d0f00a99f9e61fff363286f05d4e6d189921a925e55cd058cf194627a40e16e61204f7df73138a6877e0424c55f4d3341a4c3e25aa44967fc440075bb530c608b790339d64dda2a632c64a58139482f4dd3b4891b99b076fbb5699a1f4803f162221c9cd771dd2b816b4a13d4c3675708506d443f21ee742c8977220d80e7170dfd02288671c692755a6f9c0f627b767ce39de062062cd080fc708b97eae68576458a7a5f0c916c726b40ca6739779fdd0c822557d3f862658edfe0bab9f72bc3209da0095106ddbb84ade9f5508c2a80d42b8f06df6dfc5b1b6fb8ed7eb23de6aeada3ece1ffd8238e9266a0ff55676ef1bbc452cf048defe82d98c99b05debb60b7300889ec6122a1a9ee1f824712b8d738f19b4804635ec169009d7eb55298430be1dc9d89d18dcde7be77d5d47ea57b364060c55ef1c18d19c15f452c6e5052597dbbb678e085e2d7150bda6e68e2b49504473359a2ff5395f9740596089845a3d97c2b5452bd6584a7b1edb22d5cfd18dfe2bb7afd8c4b0b2c4419fd0b59e1453d2ea240b77c44b7bd86a6a147901a0deeb838318e0610e1f8a8ff39afd99bb32ba55f0a363a4c3f3699aff9e1b31608f90a7cca332f006332dddb3f4364e31a82403a10a1b837261b5f4a63481c171102cd7c1 0x5d2e582ede057979f53509330a522b21ff691acfb3900b3477eca6d7bf60ef6bbcfacfaa95fcbc121b3786311a7ebece44b1ae01c350c2c221bc22947b4a05bda8513366ae76457863d73fc44487b90f03f75b29e628ae90a3a4a02853229b3f6e695d6a1f47438adbe95446447016af713253a449d45a0fc9735de44b5f47dff62eda784ddef31949cc662488b3195f60ea98546dacc2738e9ee172c67d79c42577a4c48eb592edd712d14edae8126507b30730225706427c4432b6462ab23da2a23139b8f7eceef808c96410a1a1400ce07fe26f1b67d16bc95dda197199e08c95e84a8c0a8512351560c98a7bbb95737eec9382a5bdb8e54947cbd2ae2c3741fa70c57dffaf4b77b79dd8502cc413de15ec446d481508ca92dafeee54cde61ae047d9d1b972c159aad3079220df957ae26c8bc9c34b2fcc82c4c65f627c3ad86f9d2bc004f0ce2dcfc7e6eab6b0e96e28cdb199cc417c9d05d49bc963a64acdb2f4f511e36f9de59e743b4ae36c0020daa38eb115241d30a95bb2d74612b785e411ed2cf1bf60fe258d33bce4403651d01344cd86716c916e0b5154e50e15e522b101a0c83b9da1f683c8387c92420df178b0bd0840771ae767ab4801ea41384fd9dc7f4ba83c8c5373349582546aa26b6a1bbed3cea1d1e6461fe6264175680fc225ffb90a1e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_9 : PLift (MO239499.linkOKN p1224_9 p1224_10 0x3ce013820f689e2efba2c76c54a1e7afbc7c9d561e40a57eb2ebff2470a5e169c46a32cbc52d3acb1efd90ac5b4948a9d1ce5b18740ddf99daafc60f38c8d949a8bec3e4fd41dd98f58ca9cfbdbe5bf2e9e8ef26dc8a407bf65cbf51e2a60261013092cf902fabf181f0a1bf230e817e3670c99134bb0d8f4a9f5e49d311a22d86314afc10f7452d3532373eb2ee744d4bdc9f724be9c6f3f263fa8ef08b4bc969bcdf1635eeca5633971d2a9d75498210450ffb18584a104912271a10688894bcd24286e7245aa02c170c422820d8d85656715da1e9b47e145115310ed034a44090b7bde01aed484dc49bee05c0f1fb618ae1dad8f22e01d027583875ba83f2e99638e7e82e2cc9aac70ddeefc0f09857bb9acf120910e583ad268699d0d5d50a76d3302d3dd0389a93daacecbaf7a9a6fa80787f496df3fe31208759074b831a9a549a9b6c9d13efe029b8d9b8e8c9a6c02663f281678687dbdfc363646be310b05a04ab0e16595be3939fcce76f76747cf645730739194924d1a95fe235913a92a180e75b0854859ad017b0c037f80f8af712648a030e3b77bc376323109ac5a3ad81dc1cf6b3a5b13c4e4886a22492e08c57b3e442c80605845448c94d8f7c80d79c921499361185ae710ee3963ca9470d7a9ab7bff7b2a3f8a9afd0a86171f68e79 0x16751edee7cf2a6c3d337af947e106cf420b81f9a59edaf500c174df4909014f62588912039a2aeae55a5e47590f43707e4db6bef1fd00ecf14e59df1fca0d7e6f2b73503651132c690f21986f5e0544c26e366302e459dea496c64a94074ce00cce3d58e5980f1f111211dc10668632ecbbb0a956be6db6bb2e075cd61dfc8c5a4a2b79bc05de2dda349041d1b530314258a1a6a73e8b8cdbe15ab30e5f8d03b0bf46b34e502062718fd2fe7abaada01c1047d683d6c042b716ce54d0a52d499e3bd548015d23c896dab80e6fbf755f0abc8e27968e486a8980c474143f813fdd5589f1ad0a48faef237bcff6da2e628458303d33e6034ee04e7020e205c894e0eecee02fd64201d53f9860194e4630bfb9f79e1a3ff1c92022588e876871247f24926e3c6439cacea74424a20a86001fe8aac9bbfa1ebe0ac26acff3f638433fa31f142a0fdea783211aa174efc29cef34e6d284c2151de6117bd6c814e1ddc03703033408157edf668575795d8a06bc5c609696ee6e75fd1ae980ccbdc647d1491832011ed701c271c34e4fb7c881080709a9f2c78355e4abc1ce70cd270d38787690c4f02d49f0bbe29cb97c21228653869f0ff057ef107395d96fa4e1961f51329018c7ca0c8ca56e3aa26d31220879ce3d8a8faba37230ab384fd91bcd3c29dbb1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_10 : PLift (MO239499.linkOKN p1224_10 p1224_11 0xc9ead69a9e1ed61e2486ec8db6d02f0cc6b505a940b76e2a225c77c32882d41a09e14624987c7d582662ad6d2779115a1471e4eb0b501c5ddd28d421b89b381674b926d7722f45170cf6241b3cd139d9d6d5d8af2c98adee749b3778d808dd60ec08ba40a9975b895da27b24fc4420339ce7f6db9ba889aad7dfa7517d8afd11b3ad925e9b10ab83e6c4d7770931d07fb3f247b6c239c14d1d768d33878baac79b78176fb304b107eb6c5e1ca0e62948205b52fd3a0075a1f43fee1e11b186bde78f7a7f9c069f9194b3e66f9829c392a852067e28f46d587f8f53bbe56db0d9b8e4d063fd1a298a2bfaebad98fea7ae9ea4d70b27804b391b11e83e79b02b890e45ab0a5aee95f6fc7be6c5903c7525786963b90ae57c76683d288c86e2155564b958be0c7db0221ed0b885e751d7c12a5430ee200e53c6658220cc855953aa4d9cb71c4ab21c070860726fee8d5b55171504f27ed4b437afd02158b0e7e9d259ee80eaf5349293e02e59eb5222dc6864d46e370ed16f12ffb5b8832ca4554bfa29ebf44ac2e19c02a2bc1b645bbf61b9cc04d49dc88287647a504505eae893ca203408186039bf590853d628472d771ce93409e9eed697584fb14612ecb124062e238f75504e956e1c0e32c7cf9df9c61c63d58a4d27d8d060e4fba6a8b2f1974 0xb5849dbd2343e43ff116ef0bc4218564547ee8505a278f68fd6cb224b132c30aed4aa9ee42aa1f0f56b0b1b89d112ecc3bc3c12c3cf1dd37b7f4e4cdea7138a0cf2ecdff183c138aac76b796c77d84c111393d7b461e5b60f747ccdeb45dd6d22d46f535e15f6db27316c981f993d14c6e3ef8057d0f50f560cfbe865c95bba3d2cc69aebdc15f423cced74bbe923d42979ac9f69414f76695bccb9e3b67cc64ca003372c408c1bd690949d255844fb9450cfdc249869d49ae9c4bab8a13343a73786084ec1fc1630bc963ef504689fd07ed6dff6d45e7a1bc1e2157fc6633de4fb77f3e82822b7d64c9428c942bdf2fb052ac59e8d509901136d8d03b5f8967896d0da6623b03dbd78dface5e36e04396d749c62926233cd85ca35dfec88b3be9827a425aebad563b2b042db4c9dbd7eff08bb1481270a6670cab08b2230ef6ed848ab5bba8dfbd765908e4c61157f1eb2dc9432eaa394e8711bf34cf1a17fe9da55413142fb0ab33ad82416b368b76f008beb4aa53c799f33948fc6a50247f5dfb4cafb9c67aaf4ec5db89999a72107b707a3e9a588a0b0030f18b32372ebbcda132f41c0a91c4f30a7367134d4d1b3f4bbf68edb1f8a2f35779b2b9b49ca6f7025482dc6a85d5888d0e9608f8e97146bb75fa8ef126e77d7f5937eb64c6acec9 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_11 : PLift (MO239499.linkOKN p1224_11 p1224_12 0xcbc7e8b4d4511ed98032f1a1d116975d8b1b7e22002ec95a5201d9a32d56599f5a1782327f44578c00305dafc28d236ca545bedbfe15631f075c9242e0f96aecb8c14b9e30c0366e8f765bb4cf6e623b5b50396e0c8a7258c5ccedfb5a2a07521de7d1f7c8bdaa6e85272a63ae19ab8afca3f09b8b4f18be94345792e15eec5c095cc36489832e4f029ce4e93a5425fa2add9e449bb2146944d3663ff35ef7f93f18f743671c23d07f12d4dcfed089dd0614ae2bf565eb5d8a90ada753a01c061289138224e4e96207e04597550100e91b6021bd918e3bf0c551dfa018dadd6d2e7bd5ef05cac9520ea8f7a7021347d5bc65f6b1b2182af0f80c016953b189fa9e73b6b715563f1a9ae379a0994bdc7876b574dfaccb9d86d249ef87536783dcad98f5a3818f95db08edde5d069356d23efb6ab7ced77e1b2ed97340bbd51f71ff717bb57378ac3d59948fefbca9c4ba209a19df39941da8e280c6925bfa504930edc9ccdc0c3c4aa44247799bac7acb82fbd4fc593e9913af1e17032834417a6ac9ffae60e943690d43dee1a5108af03bdf0e4c4c7a44b620784529a0be80c88657756ed8464ca5409f5e8169a046b62538b8a0fe7123bcdf3c0bb2fc443e268ae2ce37ad02659952134a5e385385670e6923f53a488 0xa21933ad15276ea4111f75a1c4a6fb3dbc6b06e75b15d950b818cccfd2f981b9149a506f8f1423ffe07008e7a7ee89058243f4734e27db06da37de28c96383053771684caf555f0d0886897e240cb95c006057d180773be198e0b17857df9e856462fda86afb73e0c9100a8980a01b8bbba76c9378c059b3a32df3288db23145cdf2d60d66617e1982ea5dc1ff55126777aab2e345c3ad39c25f2ea77f47657212e87059cc728640b132d1731082c4ecd3b2af5245be8298f0fa61f19c355a9f67d9aba309281d493f9eb28fbd93a918415bbae81426fd142e70bc6888d41bca32997881829319ead9bde9106b020f81187da2f2a0c1e8ae61b41058ae25f198cac2b34663c9b2e022155d61b54fc2ec5a4481f7b8dfc6c3095e19bace0a8aa1aea677ad838fcb3309e30e2772e3b5123a09d23eb042454ab459d28c9cc3a5fc1da4a7e1b5b25d46919bbdb99050778df5b277cdea24fb47fbea07c271c6580c296a1ad45b24ed09cfbce213bcdc22a1ac9c5d2b22c0f89ff926889770c6f72fabc2f91e043a078881da9c6838e4a0cefe98b74c390922f75b1b3fad8307173bad57ff2dbe5a223c79c1d3b0836e4674b893b6546080aa4ecee97c73fb1f835e8cc5840ff5fcf782b35152b86f88f96e7c9a9b781793d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_12 : PLift (MO239499.linkOKN p1224_12 p1224_13 0xaa4e596b0efef99d21915342b22cdd293255f095d4d78b661f2480166f81d85384324fc2f63169fdf106e29b7e1c06b01b0496531e855385f0a6e044be34d84d8ac8263215fd05fb2003bce3b3ab05b18a5d5fdfad04f4543b89ba274d6d55644d2a9f93d39abd5ee55263fef6ed4f36617e309e81528147e4ddcc55a6a9804f628b7d12ea1ce316a47c4b5f8ee364d65d9a7130193809af296b5dcd7e42ca26420e7670733748c160df375a525ddf4f1df98719afd76735aaccc0ebeadf1c9fca336b4709a4fe18327cced1f171e56a365bd121332264b67f7db19aff6345d24119c797f5be7cd207b8e93d9a4bf42ef91eb6ebd6f83b7e7fba469560ace3527bf9ba6840dd5976356a366fc8dc862994a8893b23b367a4a740d8e8b98e7ecfa6cbf0fe01ebd4850bd25f7839a3d83b38e29aeda7738d01a0573c5d11a3ed7cdfb714199d5f008808761c80e8e6c7b2364759d9e293aa0c97bf5aef7f9210b6c446f77b9ab1ee07441cbf7349290fbbe1f023a27d71d5831d30ff16b29d43ad4a70b27e6560193f59efb899b92847638ed18d22e0c3b6615af72b426055b9752306eb238b85f3282ef23378178efc02d873fd2941c41d36819bd7c35411444d085cfdd35571cb966dd357fcad2715755bb0c5c 0x46466fbbea99bb33cd34f97f99435e1474fa3b71a0406e66c1e7dcc53ee8d5a57f5eed9515f272149806ae0b9570931a1f021e8b38a5db26330af490200b0c3275215dc12c91c99a41f3da8f7236464511da074930fbefa58b52b16eabbd4d9c097419fc4d04d81bbe92dd7bccb5174299a2ec938520337f0872e9513f169663c23198c9c47a2f5364f18a4b178638c9058e9560e2f98b8d1921c41f732d9a95ff0e354e202a2782f68214cb091ccfac832385d0e27efcd6cab63855e2493ac8f834307cc75abbb429dfbdef647d46c2222f5643d2b0054b014963088869909cb9547b080410368bca7062244c70f507146c151bf2b32025eb096f387575fdd88c66dcfd86dd14238292a024a9e4bac0eb0bed0c6df2ab8cb8bb3edf500c37c9c8101b160e19e48d36d151f7747f3b3c14eef648b3f52ba82126235c39514a624dd22b4883e7014e82016beae13ddf945af09e3aa5d52b168cf2d6c1333cb63e078c949ee0c85521827fac9c00397431a9061d127977f3a072991a0929ba05af89d61e2e4762a351421a967f9403da24f29df1a3efa36779998ff4434950af9ac4c1e55c8ecf7e09d0484898fde14a9f0487d802fe26919013c982b93456adb9224bb68e770abd8b6940c8bb28c10d4b46df7198 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_13 : PLift (MO239499.linkOKN p1224_13 p1224_14 0x205144b501ef64bd53eced01a14db55b360e9e9505fb6e9df9bcb451c2f691d291ff80ad196920425f37e61f23aa1c760ab37b67dae27d977a0f50ce432eec4b5bfda2cdfe4c5ef42a7849c24f59af2dfdecb97b5bc6440893a6307ef20a611a39d645e8127a1eda94435be954a087812f60bf2de139f3e9fd9205ca4e22b8995afa939c2bcfcdc1995b3fa12bc34ac094c04d07ae7f9736d6c87fcc4ace8eaebdbfb2b0c9ce2e3da9f6db93e3b40a6e5ed92986115744cdb8bac37dd1557da9123901b60598697e8232b9c4c0a19e2be3c417b8e7ca9c1afafbf626f2008f72aeef561b959cea417202ed31cf954fd2ce59c538eda0680069980d7ee9c921820780079331cf016cd488c32d52bea1ded6a19046b5c85f2fb18c3bc7b11ad5326de7df31467989064d6a6721b9a84ee076afad28fe50dc415203cb61c77f080c3b32891aa02d98461894f398b07b43714e536175b16a89a8f61c074eba53c69122aae06de429758303987723ded40db707603497ae43c143fc8c462503fed9ebe99b12c790920f90f39a8376f1e7a4ad3dbb415f7d2ecf68b24750c68101113283e23687d0b506ef74d1f8d1c13fa5170d871d914255ca2c3f2ca5f1645616352fe23d924c5628dd0559c6d40011994a5bd3510d 0x4cc619f17d7154c54f9565a51affe0bf213d1d0185f1bea1a71bbb7a7998fcc8e76f75c152ae9bc48d45f8ae219cb80a37b0e397f397bca5eaf22f1298137fc18e965773f400128fb86fee8becc892c94e511ceac2654941f2692c7e5e618ac2037e096d94f87cbf52693a31dceee79bb13535b66c122c481439d586cc5f92d3ccb30db75c4c394c254c18162338c05a0774e3a574f8f9aafeab8b4db6992084b11a167b6c551c7116e31812da24ddb02f22928680b40ee3e88acda5f9f562c8102653a203930583a04dc64798f4a0dd38752930833f151bccea9f6b8d68626adfafa4a369342629ef07b7f38922a386f2a5dc668df1a0b8930ec16f28f1391efa7d317ef5eba606e213461fbe8def49c9ec9b57f70cbaef6cb6d7d165aa7721141c784ac8c2b714be6f264c12a13bc45e9ebece34ae85a9d9a888b6ba2dcd319e0669f595ac3ca3d31810c617f971d65668c541f3988ff1bcb7045256739bbda9b0997f0f8be01112757623b4167f22f467036dc5d3a43582bbcd6779f70a982c6dd39b889a69b355658917acb5a5770d15d56876ac44f1744bc5de5eebe4809ddda0371cdf55dfaebfff9ce0507a3068cfac736435c5839569a74884bcfb4e35c2add93012ffa591ed5fd258616dfa85926c76 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_14 : PLift (MO239499.linkOKN p1224_14 p1224_15 0x15d6789d9297f5d43be723fe356c967fcdadb2c9eac0d48a93d8a833ee3fd7abfd1993c350850cea0d97d6e12d8a59051f51669ea33c93cf043c524ad7d6293da6889d016815c233a41a1a62541d04a255c2354b1d8a3d601590c3963ed0e5d8d35915a684122317a68150e34cb8e2fc80602238007955143701c316d143e12f575471fe0a7cebad8bb9a4451017a1d1ec6bd6245761c716b9709fb724c3d5eb9ac43f9b00d788adf9f3478593fdb698f651279376efc504709b0f484efb722dd7e66105c9f0e09f04331e765fa3db75c104802d740afc0bb7c34fcb8a88fe828d46dc1fca0beb077050d13536259deca353c1671e62189ae5a0cab88f3aab958e1c9c64186a0e4e5e6a0620871d062a6d78dc39e79dea07b05b5d3baab9a2b8b2461f078bec4cda6260a0dfc24fef3bc53e59a222fceaf1e767bf2d9208ee16dee0d2316a56a0a3d5e120e3faf2e6ce40a78c1fac61b4123b9248d255f9ef9023599446902380355e49ff3a4cdf9874beb08e6cc8cd87e84d5098a825ca65b61d50df05596c0393ea0d36bddba9859abb5887fb27063441cfa5e9459db3e0216cf7ee91ea3e9e4d1f51b95f3fc37d5c4fc679d55808afa6edace52d91ac1caa0772c716af2f9900cac8839addd73d7e 0xb8fa041c80d281612b57cf97fb03fbd38174c1a66a5f90df29245cf2172281a7757b7d0ece30cc041d87adcbc472a91e04bcd90258113c09b860c313f0bb9c7fcc1de8d5b20ae50c5b74adf782eaeb3c4913f99a55d930e6dc106fb77bf6f05d01ee13ff0d6970f2898bb215ca7c85c06f60bcc2e75e90c0e84c512330e5ac5d9f4fd64e3361836fbafaa06669eda2cdb1fed653efc026c1d1b407c1d0d5e7ca8458c81e8bce7e5ff921b907f2637f42d17757b7ede4c8e2e80ecc38152e02c1d8c66d1399923f70908e1f0cc2213f0459de383040dfa18666f7e16a872df635d4a043faf16db1e951df8a7a09e9a547eb450dfd664c4641bd625abce85c542d91772fb8bbf68d0fdd3c10e9dd1bc4ef2aae4d54bc4c90b45939e34348b1e465f29c010cfbd64215ff22bda18f32ec47ec8cb9915cec96de3ffb71d3d4ae998f13f89d07246e00db29cab9e9e71a5fa470a43db260f33bca78d33607118f6122c1bf19fda0675d0de541e083858ab67171fea6d38a2c989e8737c4cbe0087370de9b2f306cf5b41f84bc41cf1ae9ee38d6f5cb802329e72b3db83b5e9395aedbaaebf71b6a26b9175e28b8d86a7970fa967f05c07297bac068c9a27acc7fb92eb19e9fc0df97744d1de04230c9da258 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_15 : PLift (MO239499.linkOKN p1224_15 p1224_16 0x158bc2d5db92006c1213207a5a1076eb05923f0bebb05112ec0129cc72c72697186232ca9e9173bb1850331465788fec91c09557d4d865f5327ef6d27dbda6756448d8d0fd88719e9cb1479c2ef165290c4a147293049d392a528b455186ab882b29202372b7556c87dcc2ea22e31891583db102ee6c93fc6f709be2098ae5341f15877cf678feecbc69d08461d5eaa15a781f49253525cd9229c256ff2ecad85d373b687337f28a75690054df4c72665c423e10bf1dc8e2564035433872e39fdd522088bcf9630f9fd57463bbff9c1af4949994dd18ee5311c25e667ef9b0f91513e8579f38d8fa0646b8a4c1317b47eb42884dfee6cc95e1117bd38005576d95e16a7c749b097761f75e6a6d8e8b5b7fca55b715bfb63f9dae6e5606f5dbfd6570ae19dc9fd1386b4906c7988c6081cd2dd70d4a18c33e3205597ecbdf68ea990cc581fa7061bd3b9bcab7208b8724743e3e8c2449de6b5bdce1d872e9900a1d756cda5a33a70f2648df6cd4e2570e7b6fdd41892312cbc6bad45980ea94904105caa63e2e77602ce0c839b69a159633b7ed07b02b43d1c0cb7d59eeda27de17973edb2d80ecedc6a8243383c6f36d26a57cbc0f189c815f819a589db8f524bb33d8db0afc059187e4b05524 0x29494e13690ce6669511f66319e443a59c17c0d76b1b20d6074f57b88335997fbd6be0917d2d067c96d27e439d3209f0bd95879e6132e215c65bdf0aff5d65a243dc910be8d0535d120e4772eb59b21cac1edeca8907fdade5ff66d7839beee351ffadbc6b577095e3626a41b2f660bbc56e93419e5fe040a6f31209266b2151e100d173fb6ad2c669de068cd42f912cfc8efee16d1efdb52ffa2351ecfa8521dbdcc1c486e385322ad60dd792b36e1a101c850cc378373696b177a907498e1f97fbf4b726f8b8cd1e525ee1dc48129a79db50cc21561e659c385efd6afa8238e0fc678d579572b6d290b4e4adbd2e4baf51372f0cd4b121bc853c24d54f23783e9566f16c6e660ad1de508e3cbc53a040bcd75d1b459a74eb5b403081af2d3dc03eb7b11ed15db9a4802c906ebd9da92f558028e91d99f14d8f97a88749e6c166faa8dbb444ef6132694f6f4c51088be9f24b468ecda566770e6789ec8f55e58770cf7fec5b9452e1cef913ded2b39b35a04d2b42f96edded830c959f24cdb0f76463a69cfb0b7f206f5afb276332815cf0f635a9de3ee64159e6a749b8e6a76fe5a4b3407f1019c2f7b284a47d42f8e5bac96f00e969472928bc150b624c0a5833e6d26fda7e0d98961baacd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_16 : PLift (MO239499.linkOKN p1224_16 p1224_17 0x24c7ee948904ecf2e5b4113478cba10013602f09304daf507fef3e7e8af751bd20953958a5e5229eacd8258103f8ff93b8ee2bc8678dec3c17c4987751927c3b4d6b5517991083eee6c87e90b4e0ca2a337437b326bf1b6b98a9b2c1da9cc2019fb38d89e798ab9f278e0b1b18c1a358adb0761a1951f57ab98918f5b0ff147ac41fb09e20f52e1bbcd140f2de101ec6e42fa6b1b0a0deb06a1d81f1d744dd2a6176c083812a00ea521625b2cd4258c742e579269bedb9d5343f57c18f2d5268264b49bf88bc12e22ce3f40f2d111a845937688e6e9f0c41e72bc14d565ece3997bc73de460ba1df281d4a929461862bd2ae3fde3b94d86202e1b844956a70b8ce80c687756a5f42bcc5704a3bd8f873f1ab5938359e46d867970b1f07ccabb46ed403ca9123320232fe071e6b8e654548911dc3145378fb8d246d688b417e66a1644faf54b8377d42ccdad5db60b9d4b4b4afddddf72130881873445f3c030985acbf5e6ff1b809d3ff1a80992ecb3c57cfe93b4890a7d3f436d7517d08f6459d17df8740862bc50e5215c9a8885cd9171a4fbf629d053188e22a8f755cca087ce35e98d5d8362b2899084ceabe13fadfc41f08895e593562e89559a612daa5a825612f6474108ee2451 0x2afeaf4de7da63752e20ee871410c651c8dd6e6df1fc8679a0796345673239b14d5679cd7ee88b0263a4183d935c63008701a0cb22e5016350b44488859d0ea99911c53769a9d9a01f5bcff33467295a67a17a729fee532d48de8625c6b7a9b444bf70f04539b413eaff9c2d412e6e4b9ccb7053dd30f852f80f01b5d543ca34c96fdb426a10f9b887ba9c8da39512bedd84df7792234e1acc45f1c98b482e530f986474fbea3149d61e2084a3dc6059e7076ccdb7709faf2c51322a726ba14abcd26bc6ba9403ba5950b4439dcf988d6c76fad2f9fb714c632f4b65699faf14b134f11c0f18d5f75f2f53806c5f080d8b0c7f0a0dab004bc701e9c5631f29fc2fd239cbfcea2ab896d0e2edbf50989f00060f9f1fb5f5b14f86c1029b563aa8800fa6aa9b0be14ee310e6dd5b43345392761faf72e5bbfe3eae8399a0083f526f990b22f0366afb6d3a7f287f1fd98cd83a167b1d843de55d9c53e8a116683865e86de1a5ade048333b672bc4dd59876400f4d64d1755d4c670e86444ca85cac28c8dcab0b9c2d554e76eec5d8be867ff30d764bd2ce80bd9c1844617fbef66cada4dcce5e19600cb6983d63021db4dcc35c436495f7c088b70e00e990719d9229253b249f564c21989a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_17 : PLift (MO239499.linkOKN p1224_17 p1224_18 0xb2d8ae9b22d01c05eb25d9988eaa8a592900a91a98ff41edc61552712d5bf81bfceb7fc32616ef2f4a26484a41e72c22ef1b41fc1e2dffd92bf4d4c701d938710fb45f2d6d2e79e52fff81956e1a4767b869547f6a49b0ee0de431b0c43a78d206476dfe2d706e24a3107ad043a99f3fca9372156658c90605a974c3900496c3fd4c82ee7e2876b208d34a80095ee2e3695c59e8cc81933cc974f249fd015c8a1d9c5e903463a537dbe6ad9e3080aa85ae0bbfb646269ea990732ff59972b82bcf18f9176429f8b0373245cc6216a85caa4af80f5edbfad864acd8afd89ca5ea9dc6e07a722ac79540b5778d7083a61f865a754f3a8e507ab0bed3a74d2c4ddc359a6490f36661d87753be0fa163784fd614caa090171cfbcaceb660bb768226fd94bf0a75767592e6c6d3658d5fa92f7e1d3d870298a40b9a0aee2e33ea27de9a7853837d3461000fe4c42182dc663f616fc1cd4d29dc68bd11bf8e4ab5ef1038ddb0803a8ec420da3e8477c2aebcd93ef6c8934b35e39039ceb0917be368c1a101b0b70c0160ffcfba7a47859195e1b307846af60db87b008ca3fb23709aeaee2488d48728d650485e553fcf1f958a89cb8249923881588240119d1206bcb97912e5dfd5cffbf6fd0 0xbe7209592cea87eba7e0d416022383194713458437cebd858eca302f6c44e458ac05fdc72dd07921954d914569eadeaa30967ca8ab79fc3addd845eeabce829c3b713312920cb29bf0f0ca5f503b99c3f8cd03c6924d75b3e26598bac4776e046d4ff1ca1e65afea3c99659a9179fd7d1b3f76be7219b958c5ce1706b462436bf7cadba851ba794ddb5d28b318ff910a732a10ae417f5b4402754f6a94fe8fd24216d8cd57fcfa902c7c4639ec7ce7f670d844f350630d7931982bfe361ff6aa41b681a1e2a66343c15c430e05a93890ad826c68c0f7d80a279d53dc9dff0e09f2c82706f1d5166d84d312a6d791de08b03b4cfdfd3bee816b98e14edcfc596524126892c06862378a497abc1128dd8055c19b046931a86ec68c39250e5354b99c07129716206a249f4af67f0cf5d241d8c7c8225356106462af36f912a0e1c4b15fd5f1fed05102d8210ae999cc628548dd6c204b46c470e8d53d858df204ea67fe4c855b4d126dfc8376ccf802c9f6ae4e35eb2a359e4aafd741028ea19d9ee7b69355da4a1f81a7a98a35f5a5d71c9d58f7c0441f1bba5a4175452dcea9c3f8e5ac67d13820b8fa6bc9f4bcf071bbd01b4a39fb6abf4de66c2db7a0321d7cc00dfccc653d7fa74d0e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_18 : PLift (MO239499.linkOKN p1224_18 p1224_19 0x1af74ce38847dc5737b7c583c024d433c8018806411c109d2efe7d16ea593a533341683a7491023e7878eebae9015c3eece350d1c705a838511d5710dd8e4caea6c0ea658ce82873c37238c3587fbf53dfb36b3af23d06dfdb9432a9d9757eab38907b61e9a1668befb310a744d90d3aba2b4c94a9f24708bcbfbe80fb6d7c492030ac34c292ab997b3ece5beec1ffc4ec4283a5dd133353c0fbdd62f80fe7fb8b4a88539163949628182fcd43bc06b55e9868e6d20c417c4b227ef2fb13e0caa709bfdba40dd4e70aba397301196d7387a4ed26e605db9a7c38726f29e319451fd20cbd3acc8be38dcd01313a8d5fbb81517aebbc9e1a15cb2fc326679aa1164a3814e92e819aa96c8282e4e5cf88fb8486933aad885904ed92e2b7186f42e1f3b297f4a8dc49cc2cfa976de15c7e8bbb111909183cd928da45c0b27c9bbca9f0751a9a505895936970d1c95d13ea0c17a8878731839762cef9e083719599e7c3e879896e93a4a15abb11e294528dbf6db68503c0f1227dd91dade865b643afb9841fcd8a56dd39ef402951de2cb9a28a08a2ca30ec530aca952319ed2c8a1adf17655e0c05eda3e4748b521b8dcb30ecdd9130e2fde108cbdd09cae7cf52fa9300d71b27d51 0x140681ac405ff35d98d720d1cb779b7438dfd07b6c939dda686821015e051c8c4c6f226c69ad5de9bf8120db396a76f7e15f6cd88bd601f9c824ab4ef74b9961354289bca475404fdb99eb8c4e07f7ba36be13abbe517580a64bdd505d5a66d4035c2b0bdbf799df438ea9ae7a382a89a3ad5b4f175db6869bc7e8a91a3577879c107d80133ba5d7858496eea0fedfc8a76d55eb8f1ae7af9354f82458eb690c858f7dc3a7f46ff9db24e39133d15888c3d7ce353a366dae3d790f3d24df8d7bd8998a3e6771f2a461805a555a405f5b34dd46498a5529598a9682a5e0adca680ac5719592f872fee5eb09d661d1141b174fefb87dc50dde2ce2413b2ee0a61f88a268fadd341b543aafb283c6eb5dbf263cc02445f709115d66f60274959468177e7cbad8aab729f4d587d2325c8e45ef389e6af04ccef0f875c8e63395225f04cbbb42fafaa64bd774a70db2deeef8c65d3fa8dde488984341791be858b81467f097a9cd79893b6fcc964f27a1bbc2c7448101d8fba9b845e1162e58991ec847c1fbb4761f732bb08d066ebd8e5dc80322e5ffd04a44c712180f9a1dc5d610fea4fc243295c0543f4083f721707a42bfb56a772d24cdb7a9fb62bf708e5fb568f0b34e7c008 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_19 : PLift (MO239499.linkOKN p1224_19 p1224_20 0xb3388b79c77478deef66d6f5d3a82c4c0813783fb14e1120f555879f56b432fdbafc14c39566ea1e84bf13b66ae814827316ca21f5f651789bdb1d41af67bfc41aecab732dd1730cb7d3a7b979820b4448003b131baeb2bf2671474237dc48092cc81018cd770f70d341d96fad2f04006ffbacb97d57a1c9c41d46cc0bdf9362cc4a71c2a9dd55fb7aa9eefc3f37ced4b178bafc8ea69f520d6ea5ee136d04409b4bb14bac8cd5b23e49c0f1a558d166974530a2450cc839dc7474837f694be6e4d7a95c18c987ddaa4d6c48ff8302277fde0094c896a933ad618161069fbfbf46e78fdd6da05843dacbc66817726690234701228da78fb916c061daaec3fb96f00e92e987622a731e15e46ed4c80f7d91af6335386376c514b2970819009424756356e6ad440cfdec3cbad026ea83c79bef03561506255304b277650d4e285d9796712f77c50d932cb7e39e5fcc6b03f785eff93c7b39384eb1db7613136e736cd29efe669c7862830c77f62788e86a2d815defaaabb63ae799bfdd26fe3e1e8d6459ea485d49a801203db1f98137d8317ddee10893dd9613385de6b78667ffcf28ed78a3a564c6b9ffde31fb8600602c16d67082c4b4fe3e92be827acc67f37d8af 0x70e41bfd9468db8cd8cb97a5363f310dec071981117bf1ca07409f75ca8a9a70f55747261f80d1c6ebaaac2600bfdeb402185042e75fdb223e0697f12f70bd15084aa4389e3490eb021efb84565da7e272f1f0bd9bc93255be8cc2ad606439d74a65f51bd0720c22415587f1e22bdf8693f6f8e43515cef8c671a4807d65283b9931ba00a2abf174dd3dda32500bb0e38dc64e451ea9b27159e6d7f60b1e3debc46e1c94bb89d5ab535518a48f500b2f5b42479097a638664ec7155cc190e3787d8f6a1be06412c463c8cdf627fe173ff184648fa819c2febb5cfc115a73aedefaffbccbfbdd403296c7c8534e26a7f06a307f1c4e5702395346d4b206a7a50c9b0cd4e4ceefe26692327e737ddc2b2cf8924c03830e92b2903705ad7bfcf5eca058d5b62c3b6bf833d21becf1b0741cef57cac4de41653f47886dc13d3137fcb2d801ed2696d2cbd0415f14027a5c10343445352ad3a425072c97a142ffc29a74eda8b208619c0a7709b7f353db80134f21e8e260c8742958e7bf24762e1c47f878f90bb244b404df19b8b9cf3a0509b31b77f695099422f601e4b058557a4f76713df7621441688cea8971f27516e7b588d11165ab41271404b2e419e9eb516cc67 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_20 : PLift (MO239499.linkOKN p1224_20 p1224_21 0x2cc35da952d490206f3b9931f1f0f9096d77ad495107d2e575b999ae686c664fe0a448f4d7f9f5087ac6f3c167bea838d074f4847d1adf93c984c2a8effb337a9204549762be282e72526df4de6ad9b1a256be2ac434a87b8db111c7f66e636277a69aadc2455dea50acab78153898a6c4b257aaba28030f46141ef4856f2c7a181d200c160c7115a5608c8de78ebc376575910c060f6e2da98113744bb88f120840edaeb7711c90275f404438ac7616154939425a11b59e50150a5369e625b530d4e8045bdc6f5fb18df5e249962f32bd137d4e1d8161bb84732cfccde50b953ef0273ab73b8c39ccc80b4b18935afbbbfed8eb9aae9ccdb55870899752c7003d2644d79c05e5054f1cacbe8a2ad94d5889dbc5f51c864661034ef63f7c2acad89adad16dabbd41a54d1cf53aa58d432bcf8daea61f0e6c6dadc86784c125b3ab470787d3afc88cbec0afd9bae9e96a7e8217f8dc939fb7d3783820dd040f90cd1034dd95b6e28469b8184c962eaa3c094ac963aa9b76d52ce16df132b13d18ce5f133d02deeefdbabc9eb68d441e8f7e3247ec324bc0d39c1b937d86c4fad769ac75b0e2b0b7eec570899b3ce51b68bb2d6869d993c3a40f9bd4b5ee020d 0xd9a9b828a647d26d54c5da7e6aa4566ae2ed9fa62c03f89e05d85f6355cebfa86573e1b4a430d56bbcf0fc4c4c709c6fa94926b8cfd081f8f61bfecc6fc0a4d12acfc64f2da016dec3e5f9c7bf63baf1846838c3494844d1ddc0880add08c1bae8608e8a7a90e65dac9faaab541bcc35e50c0e88e09789590c7f4a88292256673a6d3605e7d99b8776f8c624d4ca4e0b922a0f522c282feb7f84e19267b384d44e73f4dae26f09b500b4d85c48414b263a47597054de3180e731ef43ab29a81570ad5e5ca4977b1b888ce19ed83cbb60222504667a137cd137c8e2e7ee9f7d54cc68527e8e266f8689bb7c43a7db2a053a68a036000f9b764cd503e9f38da4f07af18f87525bb3f80e165899814f38d91c80a83c5d0e00cb0d8888bf6bdb1d8fa135eddecea70068002897abfff23c43e225ca994a38614ed3ef54aba3c32651f4bf31e16ddfb0bf2bc222f45a91383fc8784522b410aa7ad6e66a922ecce8828520850311eed151365b0e86eaa95c979e4adb250276d6622c5f2bde904e6676e2d5f38cce0822d9396893970b2f1837f44a0ba3b38f2bd6b8b06ca42deef721b195c86de430f7f75c8405554c1301c3dbbdb8564487941019e3da98ce58f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_21 : PLift (MO239499.linkOKN p1224_21 p1224_22 0x1ece1f9417ff11ebc0377d8e46b80305cb25ee6b4028f802b9322260e9f62c912b6334bb2e0632eab03fba9699a388d1b286088b0b58178ea5647d4bc44f8a01fbb4d6b380d6aab4b1b50813a901c21a9adecb895880d94bab3965773babd4c845a3d218b66d9d09b270d1ae0c3002ce1dfc2bb512bd1d9026c0c968d43b99bbea8abb78418d2a9b8a3ff19da6aa76430b85558e7f2828a9a1b1a2936a426d99d45c02bd53bdeebef44813f3f419ffe3915527592863e744c16561f30691fbd52f79c8735b49610c7cdb896d370c6bce6e32c67eb6a81f5a164c6fc68ca95ec575990fccb911c5433cbbe03f86801d234c37c51477f9de6cf2d7de108bdf1e18a465978fed9a237f1b140f23c30f0cab45be85d5faf85303a0a11a52aa18e2d2d3b81a59b79b7c03ab63d12ad28460de12b84c192fbe02d3178aa274009ee2f3184413d534d03fbcbffc208376bfdea5904b3e027a50f954b134a0786d52b2d852200ebf8a2f89d3fcf90277ee9bafdd516a50775467849fa4daaf603a84a2aab8b2e8bf7a8736cebb5876cf29bbfd373dc8eb5cd1237add8b077dfd48ea24e947d081371113bed7454f3e5805cd569071fbda9dc9b91ae0a02d7ea 0x4afdf196f30531a5c37889ec38de1d375003658139c97587c9cbd2c7daacb35b9f031adb85821d48f6fb7c9409c6465889b23e650ccd9e209a2b3dfe8a1f9fefa5e5470f2b645c4330cd2b478ed8304d9e5d810c9ca28ab8cfb026fc23b4fde358464101a0d9101d72b9479ed5af455bd3251f1d75b2f9fcb68fb2786da06ffb3be75bcaa49da2a229b66f12bca9cee9965a745f449d37dac459624184c021a8b65040a19a2baa2bedded85732f84bfa3c3738227c837afc4edab4490ba669c76633abbeca5fcf4527e34d20eb403213a01056dfea2b87f1def8d55667ceb64799885d9620be56bde0f899f2e2c95f355e9122eaef703fd2ec24cff2bedb2fc68f904cbf3001d25b8bc24b8220410cd4497085d2fef3acb320fda4047ae7e865040358ac80d99a46e57bf56c5eb51e18ba853b721002addf0550518ffc09d739a44c66dd32e5999c107dcc4e9def1ffee2b0f7c670e148054bcc0c7a20b1dbd13f676c8a6ba7e6e8fab149243c91fbabfde8545c397bf668dd5f103b7d916af12143ed7d6d83daf35d35718dabc9454f65d5666bf4021b7e4510759a226803b59ae8d52bf4deea7a62ef2cbe92c93894df8f1ba5fa6865adecb6d16 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_22 : PLift (MO239499.linkOKN p1224_22 p1224_23 0xa11f1d6c72020bc904b603b1d53c8ea6be06ddeeb59d6eb9f3aa8d910db406087c61b3f9c69a3af23b0d3966a2b790ee1d59211cf438cbe0926ea915a0b4cfeb2c54227bea133b3844e7d54825176cdad4253365ffeff0c56a447551467c72b318b2b6b473cfd45791968ca4ecb8054f1e550f3886d797b99e7866b2ccab3e60ff87c270b7d941c267c8eb4f1d55a94d2d4bb56ea2ba8b3aba8bcdb83858e14dcace2e364e0d1c5b6194f43aaa1e11c31117da7f22082fdf2019799b91e42f23799e6c5156bcab780d0a34d5e1acef69be5fb1da40729980bc4653c001ebb40bd74552efc4f69decdb4a5ecc0f4318ba199e72a67882621d59b3574ad2f7a3c5560b2da979c4e57c8db591b195e6af02e411f6be1887b93366f8d587a266289045e58e9db1193aef3e94e30b8695ef9e06a43d6432fc7fb29680443c13a13fdc7deb971ae8e0a8a78b91248def22ad9d7f8d0411875caf6f34f0802e5f73fe3607ebb0f304c13812217e805d481b592cbef4b30eed10899c6f363b3bbbc846be54f10e41f2489628df86b37a8562e519f96d48a340fe7af082ddffe42626ffc3defd1f08a83f031e15d94d96da66b6d6fda06b5342d675ca194 0x81b0447703a2ad3d3c1b3c355daef43ac84c372e3095ebbae6aeaef8c47c0b478a07d61a418309c2f997bbfe5c20535ba75d71eaa8c29d61fac9ff71109224fc7bf30978127d8bc2404812441308d1a5a5980830e373039c0b1248e5ef6515c0d8849d6f9d01e397127f83c4756e45056d5a4a27b133a94fba8b8de2beeddca10529e63129e003ee1bd7a954ba327dec8265c7e7624aab2547398161a3f279a1bb2e7170ff1b888764c0899a2ab7307227ff441f004af7c0e6629ec8c485817bf354dac58c4f4b22892ca797927bb8afe42b028a587fbaaf795645427cd24598466aafb571f891e9abcde7a344feedf6cedc3faf5ca607fa16b5d267df278dd13e96d80fc3d9e1b6e29177e095ab09dcd5ede55739c89bfe5536fb7e83b86de1d10de25edbe93b0a4e8d0772b5b2e04c8f50904f1aae5d872d225cf55e992fcc6050793eb2559cc9cb5c74980a83423d3d840f9e6c38466ea272bd477c02b7daab96e5cfff3792c79b2f76dbf9a4360eeee876a2afaf00bf5cd6325dd0543739664c41ccd363ce75de5ef088598557a7076d8ef50675fb3eb4108197854f60cf36915b5869d3bd89a3c25765d024414391d8829f73911faac9d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_23 : PLift (MO239499.linkOKN p1224_23 p1224_24 0x743b2479a8389b374f3b8f0359fe85055b4b99bcbc106d3c4bd0b63e5c316b5474a253fbcab1352a4a5438cd44a8b59b396c1456b85497f79900f3c782bed5a151e9c62f54e5f13c2d9f7df5dd465e85d6c95fc6017f7d47017471475451d5f0e83c60011f3b2a3d1d0994dce3e2cb9f769924f36b65145d1c4c17ac25f649b501992211e3acbbca8e3ffe7d87b3b5a0a5ced81a5d2c121df6f8bf8992b038b043bdfe03c8537dda865ee1d399ebad837ebdb9ab4e9a3deab3cb7d7fc532834ef03ce68a649bde17761e19c4510286cff3261c6ea86d6bb714e6e39011f9349ea88fac90f1b8ce875e55fc86d09bd5a6011cce93147bc928d5f7d18dc7429ff80e2c1d57e60bc1c89ae6d32ef335d15957c44f9c9b023047ee843ffbb667f5c2850c24f19ad29a8af6a7c81a7e6fb0e4de710c152ac3cf9c4e83c119db687c51cbb6105e25424bd41699cc47173b015aa616d1fa8ffdb8cafba6fc877c29196ed9b64e4ed93eaae7371229fa612353d61110d8962695016595ae2abb8cda67b8cbb9a4532e840bbe731c44cccca55bbead8704f07f20417abbaf9930ad1be4061de1e9db12527986743aaa3a3ffa47ea3ccce6454a30 0x3ac3767577349d19ca83159d449aec7b45865dc856d7a505b2342725f369feb940325a3afa0bfedd919002098727ec855b4ac6b361f7cee4912e43b45e291cbd564dd66ab859e851ffda52237b1bb81cb875b8dbe70c440dc868b7e038de452b97f13c05b01abcaab49528127b10faf3fdd5adb3522162ad7f673cb2130884de91c51c15e4f69ad596e300f0e0810c545dc967e16537840efe5c87ec94026113b6616b7f07fd90a9e40b6c15bc2a84aa4dd691b9d0725d84df612ed216ce145947e7aa381d71a242e35bb070762568f2e6f7659a1cef620f0f7302e6086548f8d3ec9ef03b224ce2e6557686d91887a3632e2505e42ae66e46eae78825ab3f17fc8b5ea95dd301acd09abd4865384066dbd31a761b59969ba803b07f5b9ff48a6466352f8e5db4bc23b463ab429eeba0fbb8d75ae101f4181cf3e4f491f88ade841f53315cfa31c552fd079ef66a2655b63e306736bc4cb22d32ebfa795e567146618118a47831444b6d5b8f7746d7aeb236909a8bd79f1e6037a2abd7b7aef65e9f4a09cebb2282c85090f4bddaf5709584f6f8ec72fa88eb73b194c9a2c8598cafd6808f462e771257a04737635132e08ceab57ea7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_24 : PLift (MO239499.linkOKN p1224_24 p1224_25 0x22275a224fab29544992f6ab07ecaea002b7c0661708f1cab7325b84758ab873f6ea99286a990f482ddd065c959e129b7b86c251a73b924c5cdf99bfa276ba74a1c88d0c3af1ca73c327c93841be932ebfa7aa90f1b22a8541c56048dc194a0313ab5a8625a356d7513498b356d1d8cab9ebaf413088709e896ae257ef86a59b9ce3d4d3ea44cae00fc7f1e0598a93b7d77fce9c53a6caae02f94a06c0d084e0fbc97de4597631c6e4e5d6a6bbcb31cc9cd914f39d52cee8bfe18443600b3a6df0bbbb86d2fae529603d7fe9c702cf6045d1f8b6a77b5c0f4b4756c706c0717e0e866d74db8b54dbe69bf244acfef6757ce4be75109038570948f7730125f41f01fd5922bc5a16066a8266f0f9e4bd7e19cb2bf56e7724f819a2b3809058e98f77114764304b204d9c62dd30b1b682bdc1a657c427b5b45b518dc9fabb851beaeb4c3e19e3d19c5038f4cbc81fae954a934ec6f7dca216988bee5887131451c4395be1cc2c715fecb494f6110d9d12768694893d19c0f74d7614e5a480cb011d9566846024c3d9d2a765dee5b4ebd702e9bcebe07c0649592e852782785ea0b160c1310a3801857c83202ae3e11952d4 0x2b69708ad7173e788962162af37b3e62b1e03f087739dafb90c69d87a599e58ec1876063a737e26940ca121134972359d583af5ae360681f1b4880e549e6185f68ae88c6ed0a767dc2c0cdb3cda329feedb1e29c9860a5a51a106034c9083e90ab04ecb7cf960f9e619d432780c7200eeba1738994ab306db36fc066267372ed1abf0ac2eafd1c88c57f8be677638c989f493304eaa41c79639ede59c94bf10661423a15b1f1bc4f5e654cc1c9059380cf2bdc8eebf4b522f2a5e7724d8b92af8dcf97900f83d12f7fcbcafafae9a665c5c1bb1b7b3dd2f98e55f66c4c957615047cb13a531b9d8070fd46199d66a5f9ca3cbd762dbf0b727637153c025e6490402e98a164128081e60666fa9db0dd59fe3b97fe82e4b3381c3f974a70f17bf844d72a022f8d5a821d82c283bded335139d8d89cf1bcde607abcc37e9f67df0e58a3c7b6298052453cecd593e11ccb89efcabd67dd4f1e34a7342fc99cfcbd2687ac533e21422d2ed6143a0885953ebfaabf24a0bb1b3a8ec09f08e889eebaac30bc5cf56dca97b32464792d5c3652f3051caa92dc16de3825bc5e79b7b84c33f7a3ab39d79982a24d7ddf99a24a2270 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_25 : PLift (MO239499.linkOKN p1224_25 p1224_26 0x63cb92378d174f448113358759132ca12bfa0ed78b94d4711d8c44632f4b703c4e5bb0ddf8d14ba62a672faf946c6f97944d84085d1e89b7accb6eef9580b5e963ab3ebe40f0693031a6b6ce8bdf48484f64a3a69c5517c3b9d18422a15e976d0928c51edf951a56ca5aaeb91ffdd1d06768eeb5440a31bc7bcdbbfc783b7ee8490f2020830a84fcf8a7e69f77c08f1bbe68cc734e42abbd31dea69188a9a1e142fabe2193be6e1c3c8932efc10acc64e4de3813ad81bb588930071464570d7748e8c0bc13c40ebae4428d5c938317d5e66d1f1c414a018944323074b64f4efb5e3b29ef3157411c67ec295ddbebe5822d3eaec47cc8033cf2de9fccca353a9e4df7dfda480c45bae23bedf171a2de092d6bbeb968cd209a4b00977953b2f8934dcffb27c002c150824c91dc54615a6cab5f1348a3fd83476437d7359462471da6550ce568c0218904fedf112372db30ade92828ec6fcc6bc840a467b65914da0dd0a53526fa0b3f0c9b141a05597d48c588b30b885eb8e67d80524c9404d6979363b91b2a4ca94a70a4c60a692aab6066acba2099056e3363564f5e0a74d85952177f558d68b5f5096fc4b59 0x267edd4ccd64478d394672d2da3b97c78c1a90d294f4e2a801a7ed223a46a652a8c0f28ccd8b62486457826ddd64d381cba4361e6cf9ecb87428308ae07a2b1153d72203dc2944377bc874946c72c3c155c76929ccaca13124db19ad087f1abe053987078a654179e9ee9ca53321bfbb92ef442d8b124209641d476061f15f0e44d5d348ebc44a60f9717bc73a967814f0293b3feabba44e8e0e7755419d48e4998fc21eb4a6b90fd8b32a63da5f2c165a34723cf4bf4042009b10e4e78b1aef2a1afac1093ac2c346d338522418147d34e2f2782973a494d5ac1e167cfbebd516e86e36d2bd4a245651fa35a6409794772a7520ab81c86c8e062249917f6f417a757a27131b298bdcb5d4b403a08f48a6fca8a0e0de53b671b57f2824eb022d4ea337efe725fbfc22c0a320a37c65120d8708aba136cb20fabfeda976d4526d9027e9a6285dd4a4f5eed6b0fb3b089144d638ef8f125975d17895f40770a19718cf33640137d2c6cef6178ec5f39e79cd6fdeb8313b0bd147596199a580e5d1e2baf9313c6191d2a7451afc03ae0337fb3f71b031380ce3f2a6ff75a51c94361f751483c7a26e4447aab4ae3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_26 : PLift (MO239499.linkOKN p1224_26 p1224_27 0x32c9a2aea98613e90ea3c9ef55f0aa57ce18a6f69bba86cfb1efd96b3e0643a85648beb5ff0dc96e072ce384abbf8197dccf260ffa91339f60c853dc89102f39e44ced3ad5c7c7fb72bb17315211eda09892b258f410a7517b512009e3cef54f80e5d59c99e919fb0eb36c4350c8b151c8b6caacf75bf2cfe9aa83cc74695901e8c79e211a1fb0cc13d6127f5c1a869d9f2cb76bb57eb433299b9e517796156d336b39f2f9467e8eac52c3e5e6eca9f07b31b64490e441f2075359693e167a74b9444a112c8330f4a9f8b59a403dba39b2c3a4a83c7c620fce8624db1847904538220c463b22388d7fd2e014bcb6fa3654add5acae871232c3d77a6afd9a5e39ab29b12651e354f9f4a9ed9b62f56e8abbeacc36bf97eddd38808a53eecc99406acf0efa372262fb041d1141aff96b09656ba8343b787b82ef13c9e5b5028bdf0994dee7d31dc40bdd725c3acc4b9e89c0ccf0f3373c12acf3bbd02132c8885b242d32039860e4b1f1ad2a318f7a608b2085ab4d64d295104c7fdf122f67fc68b8227ee05ca27812791eae76ea9291f64b28d937032960ab0b2dd1c5763f8 0x2de009296b78b0a9f7df84f6734b3927e4c9a44b40ce430e0000f350f16aaf00aeb5e897314dc31f9d5e32ac6878353850a7476593dc203727321f63ab62318a1965bb20d9c4ca1e79a1fbc585fbd1a04c3662cdd1265c22dc8806d61ccd8dd9ad9ec2a62f2ce0500178ebfe8415b5bf7807188980697fbbf8a5ea1085b04fe1d6a15098c29653a08d8469855bbf9535ca95dfc1137ec94263bb96c1844a470bd319318cf67a0d07b67c267241a8ad615ed0f0788defa638d4f4e3215255f21d70de9eaedd487560a15de11adff84300a96e100500eb8547b9612eb089ef4ee41c334d261c9b15c352a07c44108f4b21111a7def6ff15e07fc93001330f5b1ac8391c4a0a426920154420b1015eb701bd92366e65e8a437790fec809659d00c5ef6fb6f1bcc3bee0afdfa6905241294c4445b694078faa50fe2414bed77a75e9354ee7b213998cd103be8f53767effe9413ed78673b5624f5f51b61298aedb12ee9918d198017bcec34d872dc9ed8369047320f00e36e364138d4927125dcc862a25e1300f653b2a9a11ebc690dcc31bc1800b3c1ac1a1264f4277afc2a547 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_27 : PLift (MO239499.linkOKN p1224_27 p1224_28 0x33587e6af2d741df2b7d7e72bef89122f9504b6044e8e6e16b6ce5a9f99a0e65462667c637b03e4d724b7eda4c0a8a228a5661c86127fb3fef7bbdb32e4b7ecf96a4412c5573949de62e67655c3dab2eb582505a372ec3684538dbffefadfd5a13e30323d66e0c6ec121ee9d1fda73cab70c8e0705d245b21ed5397b32741860262b0a05578d5ffea076148968fea2e4635376c8de920cf90e435c43a0798c8e71edae311913b7c316e4e9f533aeb9dd26602d9fae846f260a3a78b27daa080ff422351ca015dfe3951f57be22321e456a84c2aad556ebdf536a430161cf6959377bb09866b61c7686404a6ea4e328586f624ca95ea8ab2ef6de495d20ca8bcacfbe7b22a2db82900d9e3ebb3759bac3deb46aa4bbf390607282d7af5ae70b217a693df244e76e338c83da29512120681fc82062b7122dcdde6abdcc99dd6a1e41a2d803ba84a32fb5ec16c89fb5a23aa1f558051f10ccf9ebec16894eeecfa5e8704287c09c4f399801a7d2f4a067ac61f7f75afa059036b462bda1d38fd2427ebc19002db9c0875cf086ba79fe178768e468c046ca21 0x47f2b907202973c20e5e94f7b665dc2ee20f5f9e457d7b8c3c5949b312282e3172a11bdd43c9933ae9354b0a0c8e88719fafdb8aa7e55a5d122291efb3843656f6178d334e6961aa30c806fef6e3ed5cc587a832ce5987dfd300523999d27ba2d99d626b558d9bb60dfc4b2a1fe2265d40c7ec1b8d6fba3e5427adbdcc280817aa637eab929e545af0d73483bf7dc57685a92e6ba6657cb70b9f4cc046128567ef9b71b5a3a3d01a36dd2c781c8d5f00244bcfbe89b36aebaab513a0b6067ed029d50df938fa177c963f67d78d077d483fe5a2b5373c7b6603deaa05ba8cefaffe8c4ef66316b805106dae10579d4ac90814e8806acf641c7de8ed553bf03cec8eb4f96627b409a6fd384d35eef6e62817ea16385b0d36ecfb6942fc9ed564b24102bf49efe74ed80c04b48633388bbc4efe316e523abd27c39f2044711bdb93b68179cd21d11ed6c7e14d085caf2fa49fea75dfc659952e0302d562e66e7a5f9f1eedebc9864dfb50e39e6a8cf778b98c75863bdc918a054e4d322f35215890ef8ec2077e4d8bafedec9fcf3621df3fc142f7432af8fc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_28 : PLift (MO239499.linkOKN p1224_28 p1224_29 0x7e9f34f1b9ceecc9e8f75c0f2ffffc420d1c03f4febcf7506a2f5def5f45a421e7c478248d0b7372804447d440bf34ef10a3ee1848c67dea5f1054e252e2909381d66ae55ee75f2195c1521ef636da9ef2fca5e123139243b5eed26af3d09fcd2c9f691c957f076d5e2797ece873656e1fb5767b5ebff09e2aadc541720bc22cca985d5d11e2f29aa8b11682ff062a1fc6c9f351610c3d8fb24d55f1c7ef433094de2df9f4f29399f5dcc876a740f3e2f1aaba7d6cb34e5644f14b683d3e698d117c10374f6d72220550a03b7332ca78637f38b3e83f27981d389216eefcd17f730c1dcfadf94cace15a4fa683d0a804e865186c7a3a2f2a02e46afedc2264420ca840511545df83e7ca43778b624b2ba728d2d792bbc92433acae41a21cf599bfdba5353b90912e3b3059e9a7ff1b89c5841d8be788ff16d893b2cea5686efb8faeba9985c487d9dd1e40e80efaa63b78cdb5d963f82f840dc46a01a3822fb59267c84a5a76904d5103d927a26aa045b0622f877fd36c44179bb74df9eb5806f5d69b4e44f8c8ea15083540444bdad37c6317b5d9161 0x30dd19960bfbca2660982d6c583832be691c134d6845b1819b2d083834fa5ad18e5c4da27ec409ab360743d92ea2e034448d01ff2ce826225c591366ffd40bbe0891f61ac039905f870ae70d00b4c533c4579e4a5798adb8f581875bcaf8d9d5ca60265ca77a1c0631f9624ebe66594c7253e1862b11b5578c1d8933d0e0d84325f207b9f3032e0bcced55390d97f202298a42858a81c628cade10ae63cf30c99fb800426fa2fa6636936b27c595715018309478d47b22428346a00780ac437128288b568df70ebdcff7784cb03622f37c585d156fa43b67fb958c48007fd50c681a1ab56bd3b554282c09a07a812698d7d6efd342cfb23cd56733d547e1fa6b98367087bbd3fc230cf4c289e7e2d93142f54072ba8bd36d97f353f6c8ddd167230d1c9b91fe814bde2348633907bbd7661a7cffb6824a595c2b79edaf8543af3f23d45efea4e809ddda6f11d364b13b5a56ffb26efab6b22ba94e50db0ccfbc954cb1e6a829971240d98db7af25e89121975a127d3e53a545e6fe34376d31cb58d8e7cd9d6adffade19d47ec8038b52df1bb3b83a16bc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_29 : PLift (MO239499.linkOKN p1224_29 p1224_30 0x10b160b44de7339e7fc1ab6be7d637d428d7933e792b77ce2c3f0fa3e05e6441d7ed16b2932debb4075111a72040ac2127be217e6ff74fcbb4ca1d9de501364a62be8d6fe5ffa29ce7d86f8dc8ef3767b5e16ce83d3924385c52acf8bd7391fd2192439260992eda1b12eaff3d0d7ce1fff4a38979513ba884949d44723a972c0b800853bfaddda80af563e7f78221cb542af0934421d02198e5b9096987dbdf02658e9f32c910c24a45560440a20b2dac5f720be5e01fcb29a63610abc4f8b937f0ea1a6f085d788b6ebe63d5c8a2f5dc08db094761b65bc4b4dcfdd16d9ba5b68a4e6747d8ee77e94fa42fe54aac6079633d3ec06aad5d348e8d84d6f5b0253ae55193a18e49b9f9fff55f8a1bee9a9a7c3b23bf5ac3fc68c2c81461afb20d8d9e3e4d0c45a985c336c2b06e47014cdcdea47b64ffbf0c4317d8a3e3b021ee0d3137adc1f197624ba60d3a0f07401bbe4e66025096aef827a6520bb87b283edf9326b2624d14e9912c21fca0b4cef3bf4fe4d19e01ac84ce51b0a6ea980c3255a70c9b3532a30e3dd3ce5cdb51aff6e1b5032403 0x2c01beabe6f87f25e1e6398a8ce53e8123d9b14ff1bbf3f05b5e8b13088cbb1dd029b96e85d1810ecbb35a972d2d4e38e8d73ad43af901415e0223bf7e2a4aedc409bf2b1bb918f11f5869cc2bd3da6c0e67068e1c8df9b4969306af8bba00a62db860aeb4396cbbfdaf07b2864efd64c829ae8191c45a3ebe659bb4c0f75d45ee5fa02eabf4585cdd3c77f50b5e9f521bbbc47ade0e4849cd2e235f0085de0e34db3b690f7d9f9a87618a5dd2299648d98fca15da3ba8e8a0057e4cac104274e3967b62c8001710c41fe25551f38f20f20812f3ec96762ffe09399f4fe6d2e780310962e60759b17a7be73dfbf7abc1b849622d7855bc4d54b48d6a6bd77ea3b366027591cdf2ec74db45632a3902dd76ffe70ea4ce2ab70e676a01fa80ac20c940406526fbf48b015857396d47e5b75aae8e2e142f5195d60473688a2470c0f3e08822d4ae810c214c4d6c5d774abf5a05450e011804d5692db8b84caa758a1d41c7814b5d9fd121809eb2f1e250765bdb5a5ac15e38f2f1515719e98b4deae1d30c819502e159e825d8ee9b8add1a60f6a8a6e5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_30 : PLift (MO239499.linkOKN p1224_30 p1224_31 0x10dc916484faaf94e3c8e4069652bc72b08820266e9a7a2976d53a4afa83eacfc67827389af902074d1d8ac5cd01f4eb5f4f40badd9dfe542784262c0c5f401e7df06756e99f45b3217f2f15cdfd8a6ba1ae8912969c66e379853b094f433d9f682484d3c2b70691120dfdb271fa62b8ad0c77d4e32b704adba3a42fa03119176994a0721235954d1dad3de4b5335708a6597a05e9f6707c2cbc8e265d2a0702585b7ce36d237bcb45c7a13b7481f16797595b48573ea72fb8d56af856b4dd17d4075dcf36df938a1f88ac2e4ce4eee32775a299271ebef89c9f1b713f118a443be07071bc48682040803aca5f4b3dcd80dca970accd137ed5ab69f70aa3c4f25723b9122e04a65da4f6702488794c4b3822cbf733b15ec9523f781cd82363c2d739b8c2ae95ca5d9e080c3cb6bb7721b18044b259e9c30430c2ad3e0721e1259f3c5e54cd9c0428c81c10d7449b88ceedc488590d51629972cab091cc7dd11d0b3218acfed5cd7e8de79161ce14d7ad7d2976e978e23760e92750a4104cfcd2400d150136067e54876ed154e11820969ae6 0x1a933b988972b054fd2c13d12efaa62add53c460271e4047febde1085e43e4333f6160f1e4792544e890e77583bca370bb2baf91024ac6086a1aeec84b626b98c6e13d77777468faad0f3cfc683aae8fd2bd256a6dab8de740b671ab14b0c1198068c2e9edc6ca379de550e0bff97a7fdbde4ac957b90142ed2721298e90eaa7ca6e61c229522321eb434d92fd1a4ee14a90cac902a34cf981a42ebe69e4caafe985cf1ab70740abe65423eeeb07be555a793ae514a21d5c23cb23390e40dd7eb58da142be8be495f2117113a1a5d9b9789980e0965c80259a7d3d633f9d4a8c2ee2073623777c19283d91536aac5dc104a5599caa9145d25daec82ee3dfe32017cfcc3593dd24fea369802b8fae1e205c35d6108915dcc3d314125c3457a03ced8ba2d5219a4fa44bbb7c710fea94e52e7fa22f4a0716b12208e15fb392a9b7a16e4568f610dc97a56bfb6f8ed7c62042adddc7bec2dfefc2c139f7fca71a9c0686b72721d2526f1a40f3714d9dc26b471b7642a1c06ff5c0ed933a161d410957e7356aa36626647492ad09a0cd2d84f2c3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_31 : PLift (MO239499.linkOKN p1224_31 p1224_32 0x249363b8151ac0ee5d7ee7418d08f4ff8e16f68f57aec31dee6d69b486796861a5d3d7f755a68c4a05c44f28e644934586ae37dca0bdad2c9a20840c5a483a29e2032579928f9d60626cbd4a581c7ad15bb7da16ba8b169e73f6dac033d3ec90808a29ec27a7406c7e41dbff7804394feb284099f062e24c6f4fca184873aad068af3457cb1be6e3a7e36df17604940925d4fe5dbddfe89116253e3bf4e47eebe0776b1aa9296e315537d26995a0b7efd94495c47ff8f986c0f51f1ca51036b4f2f08801989d8d5e548fc1e0b9d1b1d414d5e198178e731a5cd3f7893c70e3c78b3e40e62b2b8f7fc95474f9e10af6ad985c3e1ec0b49bddd4884657d13b49d8eaff80f6b8c58acaae0c443a1ef07b96ce9078b5200c35cc0d616156148453c137ca05f89a59a8d13308baac5f3c37e8d2cf17aeb023eaf770001579f8e6c563b79c35aea35aeb202ed178b6026ec31a58b9c32fc2e8bdc1d6135697cf615ad35407272ae07b44041cb05515915eaf836b1e78e9c8d0e889407140d4cfc3d61ffb8cc9527288f5a5d39087c92bd480 0x268f348681e73df32c8c40da43d6dcdb5b177b945f76d836d5cbcf9354c9fa5d6df53ed91338c9692d4e75508e3a8d819bc32dfc3a02fec0e2e43aecee37f5f95a9aea26152608004edd3ccfb94b5cb875b9d24e76e6a713d91f4bcbe91bd9274ea106e64209a79d6155eaec4b139bc95766d70ab1e654051f38a01cd10cb3145f0b05d822ad523bf11fe592e936089aeaf169ce64113574f01305698a046a8b43d91ba8717396674d2dbf82f495bb4c55583ab3e978aeb46af1c61483acdd6d25abcd9000971188eee0d510ab2fecb55cee8c2e742e9dc9a298475d20b5b033dc6dcc4a50bc9ee6358ba54873e3b2622deaccd5dc90f60db2736736e7476a839daa09d14a570b8d01903b573c4b97442d5c6f2ab276613b4999bc35eca58933cef39409ed28ce1fa1ac730a7df60330fb58ad8bfcd1ae4ebe1c4c42e766e9f85995bf1bb1ae6c0619ac954aa28f6c3bfdb7b895c51c936262d9c2cb15e4d75ed9f3e96108ec3a1c7476ab56f75514654cd2f7158f1e71aa4df8bbd026d034236b7fa5c766e6c38a845c199ad0c51d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_32 : PLift (MO239499.linkOKN p1224_32 p1224_33 0x173baf227d10f389e1dcf02e6bb685dfb17a16b23f4f8b94bb5a726c7650f75ea9ffc8fd44f17cd5d07c754e9caa227532d1690f84f30b176466836a77744d6d690db57d1f19e8263720c40a14eceaa0d762731f1a582287625778b29c03f9ae1e740d9dd151b5b8dc58f4fc8370d7a3be565e5d2aa5c839d221473560d805874dd74187b0455a4c7f97c1b33de5b7676c23f8250776123a120f8d02e8ab90472257ba55caac5c9eea45be6dc6d0c020adad4c87e8fc5d9607e7b3b1f00ad27c917fa0548bbbcd7772018b160aef54dd9ae472c09959a888a816917baad3a9938fa5721f5e84f0278973dfc37b131ce092f4a8f2f290ec2bbfe656613681940c2d32ae15452fb50eca1cab93001246edd19c999caa3407c57a38863328b51650e1142fa17c7ad0fb15f8d9aa6412695dc4eecd94bbbc4fd993ee534b79a7d400755eed000fb9258848cdb5ca6806acd8f1c0a9984af72a1f9b26edb2dbb37b16f676d3f52d16cc419c65b8289af499d2d0b69fa9ad833c6005d1d29ec99a68fdb945207937c05c2ffc2f926 0xd5373cc7612c8efc62530e0290e04681629dce56a022b1d2a3ccefaf262a05e42b9d63a4c16cc36c1ef86d6af15736a2c27bb696f7a30795dce861fe136ec0f6ae053c88301ad76a82f971f0814a84897fab11ab9f2f29c575d51b4a18de7f095503550f0131d5a54260ddc6d7a095bf92d976f9f41aade48fb2cf2152e8be46e5379f114703943cd4ececc20a4c193bb15e1330c83aad3f52affa0e30a60eb76bffc7bc604c6a21c35c1e3403dba9b7b23397218d4b582694f4f3c97bba29c5cd22d0256cccc49f9fb1be48d1d167198d5c2f51e82e0a76eaf3ab1ad0df616b26499950f534f4f40a18fa607f8f9e86e06a4ab2cd82d99829910cf2600e9ab1093b7e446ff378ad6f2e689d94a33a01629f9a4363f0ce79244a7beb7016563ab621d81d0028d11d2db4b7cdd6ed507d24b2c4e40d9f856133da532383d33509acaf26d61a0c582e170b486b3f0292d56acac26281128aa82b6d03f269612ac57a2a28d09ca620a33cfa14af4b56854b5e51a53745287dfb47e6fb4871bac092cc9931bea4463f502c5a1cc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_33 : PLift (MO239499.linkOKN p1224_33 p1224_34 0x315c433da915522f83754db25a701f4c8ffcc6152da58fc256fdbbcadecca4d83446120fe894b28d9e45d637cd58ec8fb72758282a1e50b8898a99203682e27250d6875423fd1aaff4cfd8c56a9f7241f2aa17c988b930137ae39cfe1efa683fddda8a335914f53d1e004330718e708e7da10b9a4253f25c7cab903023561a46db4d9079aa0db0a1c532ff52a9e9d1e30d1cfdb583698e9961f8a8036daa1479014b56fae17cf25837201b39b0c7114bb095b1bd8a96528b2febda6a81b3cc40dd008481e8b3f65ad8f9fc9a5ee120cb5b9de8beb38fbe97ad3be384df69819c1642ad26fb2e8ecf92f1fe2cdf9c5ebd35190190bf92b07f0972dbee5e8e94cc164c63815012347fcdb2d23583747e2c7543fab18add680a8173e1ef28bc4992f1b7001e61f396dc9bc4aa66ca456054dca68cf603d241166bf1636dfe7fc2cbd66e535f3c2a41673d4602836b82f110f1dc013ee9d81546179feffff64860b3fd455797b04920529c39457f90dcbaaf9f1d0011790516a7b1bfca59adce42aa0ef3e7105244057d23e254 0xaf08dd714c209043b7df561917d6ec04c937a35a5131f73000142a9e4853eb40d15dfe18c9e2b4f03bb204f18b7effe2430540ac75263d582d7a85af16500d6f263c51a5654fb6927ead10a01d67cc50a70df9c9ae226abd1167aee1d79e0e680e7b5ae369f7b62c5fb25675896bb1033e1c94964ab0558e27575b704368cc504af34f7668c40f555b8aec8821df19f60dd03e02a76efc3528cbc252054c504a7c66cb2118f7147e9a45be33b713e76b3974cdc4cbaa8977a3780cf28014bb68f85fad558d6d5bbb12e836396a9e2b88352cf03ba754cf99b7a0beb51dc2d55f58835aca6308e68fdfc05a2d462b2f610a479f34bdc46a0a93e42c6e01a8c921439ee18554c1abe2f68833d3f1b3ed131753fd8b91294373fa78b25156d0d9f50f0c5d3c0f8f3a3af205f9cb1c9b23450d378c643469cbe8d15dec0de722ff4dd89bd69d0a99546e43a0e7e169f6c80e7085d50e7ada42757227905dee39d10f3d4c3e042fbd4ca63454a24aed6ee4ce71857a326e236e816a9e1b121d86d4bcbacf28c20b4dcaf1e4cf4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_34 : PLift (MO239499.linkOKN p1224_34 p1224_35 0x116d446f75a3772113734bb9103ecd7dc86c26c86762917b44e8d98a33e599a54ac62764a21d1b415e7ebbc3cb68f4337b30631655d815263e325dad7e2e22d00d5125ea394408b28f2732f3276c275b073ed2ed27d618f3bed4ad0794d1ae30baf67b917cefca926c36009f83f743f0d0c26bc5617c563d2325a3a5a18a21ccc0a0f24a2698d8f9b6e70b47cd64397000a8f24dcc0289617fa2b8bf057827ba502ecd635c42d36e9aca337cdd94056d9537365df53d3b01cb0d455c4d97df8ae36774ffc8b035e1a72c39807a009420eeef9312694bdd7bc44cab1571a15b4ce8506f1e1b0c2915bf303848c59974fdb4e0d9c9bddb5faf057ccda48a1b14589eb6b83483263bfd142f9a3567e1ee7ff1b75ffbc61ac696a930f34fa735d789bf3860e1ca6ee5f1838a678b5b8eeb85a8c9d28d0018bd3788c69dc10e0f18146f18e9e21f5f64e9f4f37856809facec7f245d20fba88c32e57d9f1f3e8641e8455bccbb7a371fcfa8e56482038faaed5f6eb1a16b9793ad04ddbd636e8d54 0x237e231f0d63c44ae00a96a072b4908d3a18eb99b90c83d02505e009304bd8202c032f6ebd84e4b2697bfdc12323ab1b4ab409e86b9336920a338d01aa5af9b7da0674562bb15b5630ac5af89a4db6bc251500604955d9d0450a9f2724f5235b8ecbe51af3256e6083f19f870103b1586701fd88f164751d49b36af558f2d3568feb1c87afada9942f941c56dd5d94ca277bdaa5c91d7079fc25cfd6fd46b540774a7c6cffd41fb25cc23d51be762a1a243c9916d5fdb4f516684386bec11d9ec093094b13f892e61597a054a55e01ab10a7b3d3a7a2ab27bf6211436fa06161b1a04cca3c527c45732edb6fb26f1549ba9fe675d4887c86f7a16cb5d5351dff964545a8e196e534603d19a4fb101604848062e8c5f5d36f50f785f4752f9ecfa14d9c004b8dd780129c33bc092ab6d3148aa94d7d96fdf3bd43d53ab0df96889a7e8e9e64d78039e01357fa5a12503632fe2c09bd4421661b46b454128373be700f4fcf101d22d198c4f662c5335345ffbd75c1318df252799f30ba178c4d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_35 : PLift (MO239499.linkOKN p1224_35 p1224_36 0xfe456c5129eac7d96f1fe5b4bcb5c40af8e28a9f566028179f216e68e78c08a1ce54dfc4ec96f92beefe9006bfd923cf0b42044f7c6422a92d12d4214c18fcd6fed6b6a47bfaed9aab7c86a7d23c816a90546a988eb0139fa81b266f5b627a6346940a10081e5c976f7ae3d5e5084cea88124f86a7702ea2771d7a666d4ecc3df8151617cffc22b1f07f687e4f034b330bc3305c9c80a37cd79f04ea1b1f20ab9cc749b514a97fcf17bea999e36ccf4d7e02ddc155c7acc751079a6606f6ee3bec9a56c2869137eb8ff8a02f95028b73866266f0d02c33e44a6945c543875b2a34c211b258933dec6fc98b27efb778bc1e6a990748c22f1dc44c17a5db2024886551d39050543922ef8aa9812dac49537826d71aaa4b267b3d9b9516a353c8074aee34c4f4f091effede27608546f18a4936975825dd3de4f63cda650eb425c2892b4da790783e079640c7ff7985821d5182a0e17d8ee3a72f05084b36f427e0c73b0e263549433c55f2b37ba104dae3bb0402 0x588a5d008937270e124efacae2e41a465ec46131f3fd473c05a12ef3f285e5228c82249305b0e740a386cc9798845c0e6ca83ac88be518cfade01f7c87dbf489eb1af5ebaa8d81d105bc54373030cc46a5ed9abab1f219cc1ef9a6e7300ab72e707bd29ca71fb23de7d95c079afbbd6b1af05f1d9b475ec39ae17ea67dca16494272898e47730dc0bc6c54bf5f57226ad3be9dc54afff3dc9d5a48701078b4616dc337626948bf2169ddd6dd78f4c7145889210c630809e50e7c258696a9f593aece8624f316052f7c5613c3b9df86c67aa1b44cdaed94287ac7087ef720a92760784f99b60a13fbdc0d1ebf51f77b2339e67301ba116b1605010a0c5abfe4571d275371aed748df9607f8bbdf2013ff42ebf6480d85362e8475c9cebbfa03b572f4f06a9a64f33b541cd2171d34aace3cf755fbf69ca61b87d665ff5388513cff991bc972f0c2087a3fcb4d86e20cae32b5c0d98abec1dd118c7cce91df5c2eb3e8bc60228004a180e4d65afb70d44a2fab97 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_36 : PLift (MO239499.linkOKN p1224_36 p1224_37 0xbe38ee0a62483b0fc88abaa47277eeadc45968f04fe0fe8c2d774b291cb78f12b8975d878219d3dfe2014d0f2d0dfb58c7d0d3e6d650e9643b2ae5027b362b51635ab538432b680cccf0d484d1c1509bd40cc9e9289b2f252228d640b7cd6adc9725d8d4a40a48cc1ed64128d6e705280b08af50d1bd93579a7b648a1feb9b993fceadb88711d609698cc34502b98e1fa05e1235f28577fe089bfd9c71ab2980b024a47064efb93138b6c524ccfe0197a6ed3b344c6b457c8b01cb4cf34f97fa1cbcf571b78472fa225bda1402d3cce147b8596d65e941522e96b6a1c01897b5dc52e36b33544641ca2cf9e930d6943bcfc1c97fab47e64e6613a4adf03b255a18f6574c2a79bdadfc0cb185b7d4e1f8f96af5a9e13c449d4535d1e44f6aecea8078e7287b4beb72ec1b0ba143cc34193727b533294198fd8f8964cc60b29de88d4a3f07dbcac6062e51c57f3f35c1617a7915bd20f26a27886b6a083f4a07bb3b5e83a22321834ff85d3eb94 0x12a622f3d05c59aad3d7de822dbcbc12ea01a7b3a20cc6fbecc398d2a30c30822fcaca8d6aca61a6194a68a700275cb9d6ad75437aaa97575d2b5c56466f90af7fb81da87120164de8c93da8c64a71163fed243b9b8ab65fe67403c701f9aa2636d63dccd294435cbdebc5f862ff6e676c5a0be11fe7ec0ffa7d1d4f5dccf8cfef1581bdb5c4c516d27765098450fd5ec760e42c4d7d9b034c6e663c76103364814a36e78d0efa6063d511c845bc8052680caa4edf94745a477b923dd9ce760e569e206db881c9a29952ce3d534f64cc9f9c8ae9e2f85fbcddf63217fc8c60743069aad2059b6fb46e464197bf7b497cea17ea20203a1efc646090268bf0373d76d2ddb8091c699624b6d24bbc865c4c31f4d44b7fb265cadd69ff77a7a74d091ee906b640eb6c75a64e29bef1d6067a6b6e8b006f416ce6b355464df2bdf22d393d072d4a99bc0e408481381654c0198d5868e96df56c5a2f6b727d85cae3fd25ee05bf230f876f686991ecb63 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_37 : PLift (MO239499.linkOKN p1224_37 p1224_38 0x12f39801bdfa41b39c1532e9d7b018f5f8c0d16843297567fea0c73f8a0a41f54ac642360f3d66b9dd22b4ed29492cef81a834246ff3ce38b23a5affeabab23fba1cfec969bcaaae1332124a9fd9b00eb024d51ffc7f042ce090626a85d9f35702e9d425ed0a53cf9321cab9a615c9055446644921bc16e885399ceb3d7852246472be8c36c42ea9e079e903e90b48f0bad1429eb0d11a1de0f5b4dcabdb46d9a3b7fea826433e2c6396869c6471b13423d230a520c8a4a3654126425d24c2b18eeea6305785854e33716872f953f01d7d62348ec7e3f04bd3f427a52315ac5c40d7409b7b679d5cc977cdce98ef64315360271b69b5d4eddccd920089373b4045f600d039f43f222146b95e3326040b2807f9c337131a35c2544f5a82150a2c998bec21a8465d4d597f4c08530313d6af5db0ff9b990fbbe7016fa761f6a73aaef6e079a7b3559a040ff34f5cbbf621bde93d86d80b709e08785d2f58feb00b010487d7baf7dc26fb0eb3799 0xb180d3ef0e612465ad76bb69ddb4d06a8502579fa1ee194d8ad55c2729a1b08ab90a29a85a9f71f9de7d88d8b6279816533eed1f4bd4b3b67eb14252e741e07600b1bdcd4e0e50ca80fc4e7218372ac191b748c532810357e62d85304f44acdeed773475864c6b302b759662cee9fca5b32433208e041baec2d5f9f1aa62598604d2fd09709fb33e34cbc87a9ad15626caef3eebd57f0437c5cbaf6fffcf559a7c71f77f9b1664dae1d1da8f2577d436cb261ed46d41727c05db06ca5183e8a04e8c9703fc68979db5d2b6741bb4c3c662ce3e3336eca10e3ac75f690e2a8ce2f534fc31a42d60d0a7a5a9b56406f5e59082abc4ee4aeab65973af4c330ade53eb45331f7a4dfd9bdd9427575c5a584d6ee27b99b1d56c77909fe625bd3466fe4cfbb1776e30de054fcd2703d2e269316de364aadd8e6973cccc4ebe2f7fd3106a9bbc699ce1f292b6e36ab4f3104c32b44adb752f2f28386f7c9b034f0208479854f4d6a01e6b16ac450474 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_38 : PLift (MO239499.linkOKN p1224_38 p1224_39 0x449ced1315f83b630b4ee30779ffffe1098a7513149eeec4b58d335dfb885ee68b6134f8c83e6ed4c4fb720b40ec2b226a2bfaf50fa383db54075b4c29c6edfce6ab7f5b5162434316100ffc36175568d1e5bb64a780d980d51a7972d8d3e4535e3b81aadaf6ab7e8c50a4eb1afd0bd6a3c23837453e4ad730099b90759c33316f061721f689c1c03d9091f67082d326f2854d461c2bb53db2ef4ef30523a1bd065b8d807c0df7139b0558fc0f2a08d07ecbc52988e9c9e8cfae73df67087a5bc8f2c1c36e7fbcc36a3ab000b413c98081a7c133b51df19740e2244da4c684396dff1f519070508e316b616942904092ae2a0a6948e4ec7bc1b5473b8a7ba3d1be82bb7e4e3e00910a61002ff539b653d5d9ffddc7649adbbb1b97d2360fd5c83db84a1236a4426325401dcda84e7d6a74e53e5eeecf3d086649f3c12b812f8d0e2c2ef5f0d045d3f42236d04082fb1da5df5dffac80d7efcfb4da29ffdb4d734a163c 0x37a3e9483d8e6c37b577d0331b49396a4076b190695752bae01e2c286ca492c5a02d1de17058904c406029ba76dee1020f6d9b13cda224d4e8f5ea7a96af1f0948bc79237a9cb9a8f36b0b318836bc67fcf80eb2b8ca3a2815cf6d42169e7b21542cea3d205aab47ad1a44156bbd94ce7eb36d976afbeda6f55ca0e0c20fd845117ae17d923a4bd84fce9555aec2c911db5e18f84ccc34c2d334597ae195370e451bd81853a1fe7626c68d928258b7d6eb4ac982c4bc82a60a60a3f552c163d82f87cf9a0c0753f90172dbfed14ae1bfb224cffdd480dd0583d2bbeeb94dd132d853432d5e6aa1c44e1dc9de774fa808e47eeae0eb77b5e6c45dd1965ba96f826beb6c3beba511d48a6ffaea640a6c531ad026fa9f93bd7ea9eac71aea6a2e299218068ee4208140981b1d83c478876686b1f09654387f137f7bc401f41b74fe48a8d53ed79983e496c408e1a069481ed7da65e62649c0198a619bd038dffc642cfca3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_39 : PLift (MO239499.linkOKN p1224_39 p1224_40 0x260339d75059491f0ac45d7c9d2930931d140aebc2f51ea350ff6ba6a0961b473cb23daa3baa9a0233fb3d58eeeec68ea55a21c4d619933d286254f3ac74b41c6e9d89f44434be5a38fb1c384c1303541aa2c670f352a9c07b4c2cc4f72e6fda99dc9a62277a67c2ffb22c7ff2bea8475fd7bd714776b2490ebb5bd30425c06c4b9acb8cdec57d7e841a4c0ccc34f575e07c9542d4914a4cecd08c2e7cceb47e6a180d93cbc159605d9f6763b609f17911bccba0e66b1b61dc551418bac9078878520c33bc85d2fc5d12cb8392d36bf73388461fd723d3aa107445f92d17bce8f916fd3150136d3fa40223f01e508e9e1f1ea83d9512ee4f9dab78dc62784e0b551fd0248393cdc4d22391e17bde6732d37b8c34d457d6958576def487255c3e5cfeb7742de2230818b3b18e924f42040fd48edada0a8e9df62f1585215f3c511e21c50fc545093f82f6c4546207e9f9a2748c6b6e89e7437befed63241b787f50b 0x2217538a585fc86fc78d3f84301cf1ea26442cad7e4f7d4df75ae20c85210d8c8b1a966dad83739a6fbec70993ef05c1ae4038fdbd8f75b38a88436187ebae41b2a613dfa3e64ea7e9f7a878f10f8665137d1e9e5f8379a2e897bfcf5afe622cd853561054cac4741c60767bec078b435cd691ef6576416a333abfb043af6948f80352d57bb9545df0b928ccc750778513a7805c39712f2f34c881659b3f260863c452f0f684057d919b318c8118ecac5b61df0d97a4d846e195e313f7e52ed07566abe58b7ca4eecf1be33fb6cb5f61b95332569a7f8df28e2acd3a276a8406186f6f005286ffd446f9e77c3995323438c85c8e5fa56b36f62f789019d5d87747e4fef695aa4b26b265214b47512b4a45c2b961a4a13a77c93ae8c159dcadcdec6906714ab1b3c598f752d73759544985843ca9f6a55bbc14fa6222a324499c46da467a73fa52e4eaef712577770c043e07ea105dfe9dca993f4e1bfaf44b46a2d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_40 : PLift (MO239499.linkOKN p1224_40 p1224_41 0x373e210effe41596bdbaea36e234e2e018a4ae4c37de07a3da34232504557d74aaa49e1357099629657d0d66b37a7ecd16e3d710fee9385048b885e680dfebaa8beb566b9f20b8cc4a4405cc8b8257144441e1683552ad6d1d0eb480e7d842ce93f05b38370df9b727478d631a3ed7f9af1510eca143dce61b5e7c9e3eb41cd699c35152db46d269275d897b9ab99e0a7c40aafd6ff732c85dac04960a361c154594f82bd36bd7ebf9b1e68ce1e3f708632d67ceab32c0372d74033f8fa4bcc4acb71f662767d44a8239af1944d3bef8eb92a6d5d57f6ecfe6badded7c0f24849d2d860e129a31a88b4813c8138655ff6967b2799580d9b1714fed164bd6866611a1e536734f171667249373789f1e103aa951a47c509603878741282c360be27d287a55d6328b30d8c9f39ae036b2f01ab469e1651f13ec2e750224ffcfbb373bfb81bcf2897c3a1b886ed26a757a3d37a8c22ccdfc5cdd6af4d0abd5a2 0x34f0be6eef368078751042e46fa23d43051266f09cbc190013635046d30bde2dcf71defb7083f8ccfdebac669ffa42cbddab484bb1b6263f531c9f64a82df0ed62a52c21fef4f4828c6b859efbf2e4017eb42fccb43a433e0e9e762b44b73b15a0b35aeba006a259f24239b745b15ca09eefa67d5842265bc075111a76b0cbda1765ccf1e7fb6301c9c664fab35e66233cb0a759cfe0513ab471a6ad67fbd8eb577f2f5075c282c81ca1ea94be9628b50dc11bc32a92c06954278ebba6e588684a48e6ba2698b050475b5d0ad205103a7a7a852f0479c30599dcab5e06d11df4166d37201800f6cb9278d8b1b28f33b56efa8a088376446e429c43afe50201f040fe9d49a2b2b235ef01851589afea594f84f40b4a45d0fe5c36c0603e45cfe64021fb7509b3ff526a0fb714cfea21ccea4a515f5fd5449e00a2c86421096d3fadbbd01bfbf4253b2ab247557610dedd9648322da3661462768b1478a465 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_41 : PLift (MO239499.linkOKN p1224_41 p1224_42 0x17659a328a5cfce7ca10ab5f9d214863ae639182818f591d06aaf83378ccbc7a4a2544a7fe2f2c6926a3de6f0742ad13fbf5cba68e873e14665c4966ca9e31ffdf1545fea3d8f8e94ff1ebc0b4a470ebe80fc1ebc4c1a274912fda82b2510c7b596e342adbdc3e5aa77c9210879ee2e35396456dc08807d6b8252e5de9302f7000b99f9e25e24bd6e07ef70acb8d76c19fc3fb5541198b8ab5b86f5cfcd001a0035ade6e41ce17d865bc25907f099b4e68fca35a72c3e5f8c97943309afe8567b2a7b5555dcf1ce345d6753b47bf273aa2e9d3aef344e5d7b56e48bbdd1695edb3ae6c26468fd7d6c6751304927261619e52e7cbaac74cad1d48b8b3e0c22887f044dfd57dd525d5f7fb30c391fb6a2007299e7a38675a9dba6cc65bd80d84b938635848b7aff97809deae8b1e57676c437eaf88895f855c92b9e7c9cbc0ef113db67060e1d3a3c75bb871e2bf1ce35a6b87b84422f3732bb7c 0x18719685262da28eac206651530596a29d3d5d300cafb4c5031e28ffc7109ab4f5c4b266c0ba09963c584c2b76f3e10189595b0054b665fd939d5a361662b20f4b49b6a169ebcb82566e004364e5ea095ff6dd0287823bf2e652be4c846a898400caf8d483a15953e96fa1a88f99afcce614031496c7248567eec3afb68672170142f97a76560553f227cf66b2a01686af26f5dc25d5932de877e79ad7858892f540f7c1b986896a82e738025819247f634fffa4092bda6d7022242c702489ece74dee01f6d422842a9497d6db0190ec0a0fe6b90bc8b025b4dc92559e200fd63fa983e8fd367b6394c1f07be016d4c337d0e28700495c42c50e4b1760ffa7792cf9ffea543f039255214b9a92f5aa02afe90678149ab83bfbf23fde9c022a04504ce9711da96c96f8f5a0bbf2e2af8cbc204dc281809c0143faa12ce6a3f2f0880b13e1d0b47d6daf4c72b4b34a12f8d62988dfeb558abb531 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_42 : PLift (MO239499.linkOKN p1224_42 p1224_43 0x72ed2b80870fc648044b92e95c1a8c36c09c197c603918787f002dbb9d8ae34c479db8040ef016a16e9ef3fb9755b651d6dc34c5d35561b20e51b2566c181016f9fb491d6416950426c39fe28da242a872db893c5eeb212421a3f6cccc1a94e46a1acb8fbbdd3d99f2f36a90ee6e3ba01aa1b2ef8d2f7e99c0f8ec4f52fe9b31a7f8693e6f7970f6d170e14c67b6a4d36f04ca39eb02ca726d05721ffbf0970f43d904266a56c4f6d6317639072d7a1bd887413c9ec5f49799b0c09d51331dcbe1a64e5f13b8d52c94f72b158c821dd55659b8923c5e16d30fea3cf9d3cca2a39cad387f8672cd471daedadbc3cada968d5b063cb0e94b77f393a6a311310c880bed0a6bb063bd75a51b049f755ed38d21ca763a968de696e4f352aaa5a390c46420ee1fb9db4bce22f198fda4521409d047e7ee4d70a072862409d72538144333ee515319a640902280875752d9b513462c0e32bb929f3 0x440792ac071fe277955009ff017d124c4c6fdc1b9df57d73cbf37735f1528fd780a5d31f734d22abc2aecea54c8a1f818ebfca511ce87f7d5e4a6e56acac464908f9dc0e329a54fb07e6258a41938c198c4591382a93325441dea85cad9ec9403f4f6b9ba76fbdedca8698cc989d3364cb826fb9451b1fa89d0f8f89f1e05a72ea76827730d6f7f81a617984aed22d09b582ef7e3dad238cb396ae1990914e2eacbdc090cc9c2302bdb0917710b28b1856581f0eb286942c69640f9253684521e26b548c8b202ab8fecf2c6804e42945c7fb98d9e8b47dc606af57377277868a03c26a407702f738920cef108fb1934a9d167d228072c1d46914003a7eb9265b96115d28d042bc4d519603a98c181ec76397a03e5d23bf1d416398f5491c28688afff691f92f7792388fa3b4ff239fd0213b69af87bd4c60d4def7decfc0cd7201aa22d5becd185ddd68b465f4a90de1ff2373cd80b1bf3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_43 : PLift (MO239499.linkOKN p1224_43 p1224_44 0x1467defaf22c06a454b9d262a8d3360ad297f3b1bcb7b9dcd396153fc2e352189a7a8ba4fafb5d6929582ecd9a1c5455534cfc08a45748001174ccb05c58f586ba4f73c7e433fa915c0ba63e265825a0fb286229b2d95b1b5330670abf6f1a9125d9e024771df67582075da3a04fd527d678015c56e426327e291ed59ea76278ca2f35858e78ceebb9d8b4ff1add0c0f0a6b0694dc8cc941c77bf46a89f6b58012520ea448912457821840a7b8d9439d79b12b7508f890d3f59943891ff71fa5e4b24860fe195906c34c983c6a5a404f7d3134aa013eb1469ecb2ac77439ed5a2b01a1f8d66f4454430599ce1cf471148fd19328de2485a269d9575fa9f4dbef2a7d3edb0c06ade386f245070bea2ec3194682d37f2377bf48bd1b52010e78307ec71b104a1962b3b5f7307a7d6300a3005e9f3bdefb57b95ebbaaa195dce236dd094dcc1c598b673c195e4c52f2c94ca85931bee 0x478297563c8f66da001a91102da48e4c7424fe9da3fea2a52db91efe35d9d2b8be9550197a559773801ce8c8ebe14a6a0d0e6b26e139006729747016e9d04f52518b984578b8f61b57556b7060d9d2e0a773a4633730a2784c1f636606da1893df33cbb539503f7d2cbcdd5a4f0537ca9a2f2684f57ce924e10139037fad82d964ef4de5f868f644d83d5b81e935d29aa7b9f4e89f9596113348b5cfbe01c3e71f35659b7c3c1cd637693d37d0da1d06701c0ea0c9d3f7f6ea3aff8e6ed7bfcc669d863300fb10d730f596fb9a6db3a87209dd50efad39b29dd7bfb222adf37f8d427ee4a85ce904cfb9c1692ab64ec3f563c6bff80a8c6660d35eaa6ad668916ee7b1b4d1177584d50227c0b4f47b886e5b8f03ebc7dd9f120eff5d36a14b07fa341316763226614103d0565adbf876612b0f529314b01dc0d06291a6a260d60f552e55071775621cff6fa349673f253683d6be4f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_44 : PLift (MO239499.linkOKN p1224_44 p1224_45 0xc5b209f3373ad01c55aca381f4109f0cdae3621be328ee1ee1366ce115c5b078719f6d67e46791e45f70006294a1d66d3a2761163a599f320ff612f85176ebebc39fc693c38f29c5637f8b8f0b842bf1cb2973c586767ce936defbea0612f4d4b2cd7f8d1abd5d25dfa20d60a17c79d583cebff567e3bac80d13cd24b0895a8e5e4023cfa649343f7b10b44facb68b764fffd5da0e8291f778a04e7bf160c25cce70f6af060377ee4116b4ae4c5314b748b19acaeabf29e0bf5eb2c342bdb0027a8ebcd6fcf8e4368ecb0570e00c16d78540e429261559f441dcf38a4a21dd1781d05dc0a988fb2def8c604de59a2e6a736c85754f90be037636ac5e58473dd2c7c1f2bad60225ded9cbf1150a229be50bfc3b099ff9169f10e5b1763e58c933368684b265398fd15c079baba9ec3e6139085b43d810deaf1ee6c97a176a466a05687dc62fe7fd3bb6aac38f69bceecbad54 0x90ff40df2d1159bafacf649b62ae8c3488da3464bf43f272cb1504b4bbd9883da7c0a80602849e176f80dd3c73b03b4695e349850560eaeb803d261ee2f9fdf3dba63c0b0aa81b925fd24568d0ca9b86fbc42b59d41058a7b7b8596dd70153803145a89db7e70629fa78211a990da5bc75ebe8c96bc7367ad7f03c7e8deaeaa91cb0649e4fc80e2f473e28e62d5ac052a283e4aabb58d82573d64dc6f1dbbfe0e9de8afb342f85e6e399c1d741f7daddab757c1d835866e82261e716577b1e9e5de8b2631e2f110bc75268e6163b0caf21fec4145d27271183c4cd9ad31b2b0eae78a64381a2c6b6ac95285b6a55108e931d3ba93c81b1988014a7ce187be3cd8491027b7821f49f6e48b1f9c6407443ebbef8e2b269f9fd1d5da1428330c6e3605822ffed954f940fd89da7d52c9cd02e6cc313a6e82c6ddf591ebaed5fe29ef8da9309122affb7e0a3cd08ff2e688b8771 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_45 : PLift (MO239499.linkOKN p1224_45 p1224_46 0x3124b8850f8d7531564ed8c8e36f8cbe0d412ee65a5022c83e4cd496531e92d2ed879e5d22de2fdcabf8d15f0cc2fc69136ac24cc271e7afd76d06ba37a751601c17ea81ed35e2a781172d3100d9ad6213843b95359548ff460807c7316c5f303e93f2f611ced097172f5a21c5c809bd5c5061cdf545fe369352605c3c123e8d41edd5d7e5ce89371ecb03fa1e7914aaa895f5b16ce183b45b4b17a46e3e18be373e52fe1ce892cfc6bc7c9259b88254975e54f2110990e0ae1ce92961e80920aa3f96bee4c72629f192d4c33a4ce20ec4228af747cb3068d0d099ff8755741797f28836fb410ac1b81ce38862542d536a7ec69873648b7f75acab444ccc756915bef01e280d600930871a785d4da607ea52a19d600b0a2567c97f86a81ad788c67a8d04b5424498f3825b43589fac09841412b2a1a1c60e004560e937ccdea8d76c4cab8951957aca13130404742f 0x1d20a25ec032735a456dca2d36d3e9fc5ccb104453ea948ea8a6baf4df79d2e8990cb9e863d785f7691120840668ae9007d389127270de79d861bea17c079eaf81f7a48327c2859f45ce3f8268a2c64a63e26b1f5c3ae56dc880dffd2a9c574ee0454e7f067a6604417aa4f85719aa45d922a86b2ff7ddbf333ff33f35bb7531c7e954bca1ad15e209f322c338002c53fc83170e735294a08de9861008f5b44839387cd21a7729f343e0c276474f45c04670a545a8d63bebde62611053104ad8bceec200d961a4a0c6ddcbc4ce44e61847f8166f480f9adf0e4cc327554d5a318ec6d8f773490b7776dcb11ca862feb9257a94dbd09f5faeadd55b2bad225e6f062666701b8d8674c33d16122d32cabd15cff55cf1a632c6e94ed3206d481b3dc34257894cb54e62ec3c6569fa38035fc1ba58b8110125219fd7ae50e7afcd7e4fec7de7beb89dd50e8f0bd93e333c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_46 : PLift (MO239499.linkOKN p1224_46 p1224_47 0x26adfe21ff3850bdad4564fa095479c63e6dd83a7e1daee97c3007ee2013b75be108793469f98b8284a17a470f280e81b1493e7381fd4ce02cf91ada2e718f722641cd879c12d52d37c0a12a1ae1fef3d68f11e0d200e480475e1ea5918c6fa504b418b7244509b3363ce0cda15b089e7b6f1b6fd5312e60f2ff2bedb3e6f7c3db25836a810e5639f98cfb1808b29b3d0152fb864ddf8fa31d19002971c1c7badf0fcc5abeda0149898360a3268c568b93658b5945d53434eedca40c788e3e3e8c8e953a78dcc8db6b2b0b05f2c8942e669392a00106071bb608c4f9db54c6645d9bc8c3fc3bdc1c2ea6a9fdd613695e621f44557ac37c2d4760b81e7a6a6fb79aaa862df7d5ac8a156799b8685d5f7f347a26a634e8891bd1d6f9c31343f286b4cf2f516238a85d905a619436971afa6629c40b317300996c4bc2fd8d5a1d0a4bb67c0c8c3a5ce952ab948d 0xaec5d81f046c6d5237b070f81da5ae44aaa04369aa8e9165370e944d8d49862624bacf10c00353fd96fdaee3d2d8b993ca85a9379a889d673d272c26caf627fce013421c9f1dab20990241da336b2b3eefbbdc06e4b63f347658c605b7a2f3ddc07412ea7ee329427186284dec5038e7c4f0272a86e304c6352293bd5da1a44bb2a5290338a2a91470b43635ac753e286741ebd93dedd7bee33d6b996f557d678c63b0e94a33954e7e447f454462ad130dc3ab842b091644cb281b1db03a24f25d7706c20e1050131de6f87d988f49e5742ee04fcdbb44eea8b1c526c2fa8b18d5adc221be5291126588365882e1fefa7a7c34923adffca5d29a4f7ac43a4ab4de32de6646766d9dff014dd5e4ad5d93441aff0392d75861036bef2ca8e94d4e95dbabec8d091090ec536d1b1b8b572580ae1be7c479964c4f64220cd0e016ab9c4c3977869adfdb3ec276b = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_47 : PLift (MO239499.linkOKN p1224_47 p1224_48 0x953953b182b8c33b16f3a4803f6fa51110ee3b8c55afe518b7269b9d875883f3c18a2954463b69669fd81c493af72be70d313e8ebd3ae510a4296e48afc0f0450152d9737a04c057e939a1780979a1871459ebd6fd9972bcc6a798adb587f5f0f801b4fd9ad7f11e34fe73502fcf3be65be1d8305d6e5cc0bc2a75cf9510a19ed9da89afbb2140aff9830d7f16dc04742a2c9de52cbcd93c3f9bdf9ef5b2e1b19c23eb2356549776c91565514e72dc4375b536d1bad73c3718e8d8424f91dd2819b73700da6e349ef16aefe438e7248d43d0ccd2a554a0ef5f0aa197492ae6742994226db9e807ea8ccef4bf25a4cc0fec9e0f6bfb718396344305e4866642efdbf4a8357adf2c9b5019d39f605bba7a2cfb422e153d35910f81590ad5cec427ad8f38337fdc52d5be0827a1d61676e478d9f5e4df148c467b1b7f2d9e6020603ac6e5c865d774dae 0x6e55d83a89d31b2c80dc9e0ba4c7a5483d0c64cdf9fb34759ad0068be69b3f707e73a414e2b9d264fa1a7145fcab2d12d7f8d3380c11b9a70ae11fadfcbcde73610954a4c790bcfb7d6eabe64c5c2524812eab451805c10f1c5ea88966a18739260b9eef49f6748cc5a1ebc074809b6d366d0421e3b664c388f2c76babd93727b9be70ffdd2ce5a48e3812bb9266b8060b63906865fb7aa22e1637ad90fb35c197000f5b249a3b71cadc5ce243719143da0331e743c704f58ce17aa70d1266c71f5ee04813e1b96dc7238778cafa922ad7fdd06e6fb193482cca837a24aa854bb24e2e53c07d179abf8a2ebfc18bf123a4f99c69e2daba56a66709db1aafa618aadc105bd7e2c9755279360fa7b8088e93b1cf93ef5fee154473810bafdb5cfe4a90ad5ca6ddc555e0d8f4983e7730fbc4d678a9063d761e20e98e2f18ae0e53923c1d4b9c6ce6dd2 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_48 : PLift (MO239499.linkOKN p1224_48 p1224_49 0x29c24318a9116c796fc26c344351cc96b403af54fb38bb51a973975605672d0ec7313b5f16dca9ebc4c36d8ede95c318613d93c97b05e77be23c6ebda0f774beccd472effbd99a1f577cc7704ad90d1cd5d69ee636824e4161e9f470ef249368659af0eca7c937f572deb8188f5addc6dba21ae8dd5ab928e387fa105981300deec7e7d8bcff89b7dd6f80fac7076458f98b28926673bddea324c2781abf7a28ff09523f3ee67a89352992d941a7892fff01e1a61e258f3852ec754440ff935cccd21d94cfe3bd96a40a1d52e69d6d96b497b5c0758e3445a0c6501898ae3a8d241955d5f35179b280d2c02b54a91ae678d290a75314594f6ff60700f95ae1751404ee258ed3b777606280f66d2d3f80d9738842d419eda1138051c7ea27c6190719545904203d7f9239e81040fd6e6ba78069c5c4152b928e5758e1755394f7d0835d46ac25 0x28878758909886f3fc71cb6620c792beee5d964f4d9ac40eec91705a60f8155a71c49950d22ec91687553c053e302baefb6d95f6dbd4907b4f35f9461b2dbe460cec4a2322df557b0a243987c5858f2ca8cdd160727ec915275822b7d9481f1ed70e0fb35480dac4aab9cdfd6fded644ee5f8d7775082f5a40c34d9189ed158c7f157b5c5a545d0e2774fe8bd2b5422c412c02a642d0e169a0b645adc16cbc75c0a1f320f8dba6af86ccd7db73ddfa9bf73c20145f59df7f8169f3c36cbc73d5ffdd6598d060f923e50245a9f54df16ef08760f2a8501a62c4aa519ec16c65deb5ce3856c03df4ae3295f0ffa5113ff65d976f5673ebfd2ce218c135f4fc5a7f22b297892a85b57e01af046c7794f5f33e28a7f6f203e3eca00d166baaa9a2efaa3f84e9ee2436df35192bb8500b75ec8ad94c22b929d8b8fb2411a4ad2041b9e9aa64b8e542 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_49 : PLift (MO239499.linkOKN p1224_49 p1224_50 0x692b29eb2e2389afffb0ae2d45baac40783bd31961f2ed9e95656ad0327c0b34b2ee69044e1d1f94d0221e11be093004d4f6a0640040d6fe9725f0c3f95f7e88dcf3810605f3eec0d6e9044b8a40220de3557d7a8c3a48b73861c4718ae18bf0dc819103e7e0536cd9e519c86e74d61767ce72dab713552496581cb47ebced1a7adcbb473e6ca9f1e70a15301f91da0533d243063b63811b72515ebe908c74400b573eff788c193ffc4499b0b8e18d4cd65e21b3012eb9578bd1c2329b39f051bdbe6b0d610d4fc8b45b4d418915d5f9f2446a02a0d9d3994ee090fad93e398fdaf8dfa21d413842c9c2aed08fe2535b96daee06194d7f438d0c340266da9761804fab91e042c6a68b4b787c955c7daf00fdbe4fca79d7ec43ec9410d057e9e5c054a2a21d0ead5a36c49c4a365d9a3e053cb071a5d25f5fad5a1884e8b5e3eee9222 0x3f225308cf3d306ee348f50f3d7a6430805363f4d536a9e69de42e75e12bad6661b3feaf0405a16023039f29d874121b29dcb6c68df8abd914986bb787f0a4d89c3e9d11abd89fadbd726550109146db0b42f4ac7df405022084d340fd8e5e29c9d28fc12360d20ba9c61772ab53c76be7e8211d8d1a709bebda5d63c69eb968623d5a9284a78aeb1c356cd01c7bdcc97fd082dcc79e4e351de1626a3519b5de139b610b34d833da8159f04e30efc2fd299cb7f0979635b6a56b73f19fc625410f6b4d4acdd95dcb8490a850d1bbc96ecda9d48cae80376c3c64ca0bc61bb53fb0465912ba6282c9315ab9ee90a4872da4c21700e81d106fda8e269fa12eb29fcb13ea33d7532dd522d6b5dd0eaf37cc879fc0c28d9e7b63ad64eea0f2bd008a49d864c7f7deae93b51a6b18b51c5440c17d799a624cc682b35754ace133536eacda0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_50 : PLift (MO239499.linkOKN p1224_50 p1224_51 0x33fa1f935634f57ee314c3d4e0b66d4ee4474ee0dfcf34eecf716f8f9ed8536752db0458718e1e5f0098062a693a559a0068efec483bcb9eeacfee8ef9604bce1769a70646284cf9fc6d03d1da8dcf58a3668b1ba495d152ef31d05ec0a39da69a64c699a48420a6a96c1ac582139e266cc5d5d97a570091b541632039ad586f0b8abf61a82b6be5602248e4dff60de7ad40097c54731c2cb4b40cc8e4a9b63f442f767a140c6a1f22683b6cc63062acda1ae9bd0607d4adfa84316d839f152dc456bb3ef170c8a88f1839e15bb9953959eea8ab00e1c281df654cebd93440fff22d0d5b718582e5342673985535f1c7df2250c4ef5e9940f988ae571254086a7e00072dbb10bd654e6a5062050682f0e7bb6cd4ea1b9610088fd56670671ead2dfa0ac10e02048582997bae8582a070c4ad000c900d7a43393563b3b7600aeca75c 0x9491962fb9fbcb24a4e5f3aed1fda3aadb2b3fdc5708b9be0ee0a930e794bd62c00dc532e4152d941b3b3e906a7349aec4bad5b7a4161bef833fb9847e8f5cab1563bf25da4a113507c5b91fe8ae00f952a37aed4ee51860ec5c665063d51cbe28fef0b8043fa193e4e3ec9ea94646ddb51d4cc6eef72100e5f8a44385c9d526243b6185bfd774dca386d1e934db9493fe3df0bc02469c2b223c725cfd0c83f300a013cc0fced57428267e0a9846e9ddcc7d6666f91b51f0dd5382e95dc8ce0f7c0b93643d0b7ae46a63561248510981877eefca3b728fb5edf1648f77596c4662b970c0aeef6a712dec76cb7a83e89c23fe13dfcba3168296562448eae92af82e1c6c41d9f90e822fed6b2c1a16af491b9f4d62fac9ad0b6f8b753670bd3c8e19e7cc2f753619006c687c76167fcf0578f32245c3b2980f8c888d77fd34d911b18 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_51 : PLift (MO239499.linkOKN p1224_51 p1224_52 0x41b066dd61f3531c1f8e1ebad7cee333eba313f0a3a85d0cf7b24bc262a099a00a982536b1829bf94ddc7d2d9c81e3b232bcc30fb37fb75840bd2b40d21fe21358c5d60290c77c4c02dab9589e0fb856a896fe2ba8b32fbb8247493f67bac76aa7c703ccd2e522a5ef569a64bf427575863d8e4b38b2ea23a001578ad179d2c1bea956416ce1816205f2cc72a3a5f13b55a611f6487a16706e803305db9d6d678b4c61d191fe8823841c67be4578764e6322e2830edad188e0865f7b332aff3469e3e3f852de2315f06e0987e742cfdf25edea02694260db8cd3690a762af4547c729d0d00b4e9c802f6c0eafe59150ea405ee19c72cdc4338e2c38807bd5fd3a4d7d0da8f0155eaba34513df45e8c6a7984f334ba045d1b2f198464872f61ae64dcbd6f5087b783c52759b5f59faa4c833e087c3d435ef2f3d16aeb847 0x216b84eaa018037cf84580d7084d0c908562d8003d5dcd9a314990a4db63becf9b383ba59d75e1fcf05e46cd491bdfa0543177f9e9f1277a9ca2d8c8d1cefd5e225734ff4ae4bdadc3cedc6de295ba714c6bd3e1a5fae668cf108c8a601565bd974673df467e979342ce46dac5ab2d9893a5e97344dc6ed53781e4f452a299c5dbf1a0c2e1d8704200fc9865f5344ec9039709b1afe1a02b611da1281d31c71749c503cd4c00b15e288c322c5930b33a8dcd209e439c42cc8e25abfd15427d425af681254a9be13f9c252d7e3a0684ef156d69d15f9934e8e16b573c4e7d5162ff39eee57fc3fd4b8602a8a9e79daf015c54791ee4dfd301e07684bff834a02cd7257d404306ea79c1b19ce4f14ec7a84ab5cd1c584ba968ec80005b3556f76542aa2e98a7fcf831c861703f55f04fd57c8ab8f77291f66a09fd050dd01 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_52 : PLift (MO239499.linkOKN p1224_52 p1224_53 0x7f76b72d82079e975fc123cc9e6d8335efedb19f1602613f07dcf2bf739122338454b3a794fac9ff1d804280417e485cc32877f15f0c1ed74af04ac0db7b5c09207ed1691a503e4e9f805f86b4eac6574903122842c995108980549de789b0c3644b25f273dd2289a3c20157701b975aa583da9366ac30694231c876eecfb6b47486dd9695d69d1a310c5d087e7307d924da3a9322a4d4d4309bff2dc6feb17d5a908d004986ef4dd52d63e685b0f965f2d3ed7d1e1f06e2164d641b6024a91f50f879efd14a4ce96db674d735c52eaf50be5fe3dc4c203ace483b2e8b9f9b4513ba07653fe86ad65ca4e86cbe73ea73942e2518cbb170fe0b37da511a81e3f3e9e65539066626efe9e084884ee230857cfba338c97245088bcde592ca71e496096783f47a2f7b7497f09e2479505a304a75bd3e38fc04 0xd9192cc96342b8947f6225caf9a7e29b3424a02e02d9ff36f2eeeb282f5d7aad96316cab7ca4092c0094de0e65bb5a800b72f167b8f5c3c359663d4482b0b2039a00f10dd49f6f1a6d817f4e2aade99ac7325dde012019eb80a87c8e39885df32f035470e652b61edf38ea20eca4b6e7248c0903899bbb2fee4efe0af8711fefa358120ec2ac4753050ee30c1e6db77230bda431544936a3c160fca3c0886793e8e19996431bbc1a3a339ab7c52fbbe6350f7dcfe5896aec55eb610c36da1644c25ce55ff24d14a0eef5ccba9699a85f5cc2fa7375e748b649fd15b6f4c85e999e980636840e4b659980f5406953d944028a40cb24d70ae384d0ae47b1399c2e255b8b4b6acb711060a84475c8cfae33352d328bafbaefa00b0802ffa28501b5ee6cd5e0dd159e60192a76ceeea7801ab151e8de9720a1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_53 : PLift (MO239499.linkOKN p1224_53 p1224_54 0x10f2fa6b0650bd941dbf3b4125d83d486dffb54629f585ac7c3c14d7695b64de3aad73c029ac00ae89d6259e95f15d83a1ff898a3d10b197fe6d37aacd9dbee7f64714c6ce6fc6928824b18be600e4ba320b85a85b903dbe64d8237c9edecf9b48b83fe244688d6b8e013c9ec849d459ae42c50216419edea3c4bf65988e82b8fef93d82296acc9a2407897336eefb9bcaecee99ab1d32e3278eb133fef72672462e6354ef0e80574547e623262ae9e641c85a83129694fcffc670ab56dbe11a555548c32e5813c903dad57eae8301d7854bfac8ff1e28317394adc69655d88b226821ace51048ed4feefacbc2f54defc0501ca5e860a4f48e5d0fbf6e6a558ce49b3f750c996e474f5d7ac7d780e1d69c4eeb7bba944a6956d5ae6ed6912265708dae08e5a10862b2b760e0ac462377b929dae8111f 0xb2264440cf1ceebb4483490f147caf4b7c90a3b54da032603012a7414bccf11b159063a5633b07d274eb175eda1037f9eb98e812da05acd74124828077d5c7904aff6cf4f903619621a18319dc4f943e3c962ebc37642bdd54c47ae03a81aa371e1296114b94687f533a811db1c9c63748a4b5fc1fb65d8f1b555e631d8c8e242ac3cc44a0d5701cb3636eddeeed80e477a975ead5381b56813752f9cfb38f6e891bb9a2562cad54e27abc0f0e8e0cdf7a274f4e08d6da8ac4f35f764e271a7b087cf887eca002923468dfe92e09d844345a264141cb3c09ddb2d236561a5df6302c835b4642fc1188736488c70e049b1ec7bde18f77889462241b6d348d44d872485ddc32964254b972051cbbb7e8cb187dcb82ffa71b68233fe069cdbb3a4dbd09704c802be2db812e6504d1c415d28caf574dbf8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_54 : PLift (MO239499.linkOKN p1224_54 p1224_55 0x261de11b0dc62bb62ccbe86faf1bd56bf02c263c0c7d1228ab07da0fa106afaefb3993f422fcbd6f5cbeee2493ed89f8118d584a16173ba19156aba2e717f7ed1eecab5f8cc85c3332d77725aac378c6c6399a9b7322c55153a3ea0881d9eab55a989ef912e50d41a6f6ae64271b4d0b501bf17556c7955a723c56f24e767a67f20dea4635534861a4e208d90346f28dc4435db181ad0b02dabcb111f43b7664ab4fbc18bec2c9d8d683fbb7dad505686a4edb2b9ca292c830f24e422d6d887611c2466f749cce8246d5894003b0ad719e8306ffeae339f6d48d7a2bdd12d0f12033abd3814468407d582e3fcf647dd91539021a3ef479bc0a52251e53a427edfbf9e10097082b7dd1f2eee7eb75ddb6687dc62850aedee8afa4975bd5e85d02e332300b965ce57cc0d2849ca7f8ac63e68f919 0x361916caf1eef95a839dbd45f8df787025f00782f6835644ea7ad90d0097d61b0297a8b3da33a974d6e54612bb5a3adc0261006e16b8f58c61b45254efa0db9ee3584a90ddad74a30c9fe203b2300ead9461f90048e7f98de92145c8e5058c39764e9ab801d8d4890dc1e6ac97f6183b80c0d65c1433b5f33b54ea3473ee31f34dea1d307e9d46f9aea0d6d382ae60d8597fd3c4073f5d5d5b6076eccc2e41965068974a175b68f70d9c9d2b4d04af0f74d1fc4eee7993da64390963c2693cfb65a6bea2617287ea29a7eaab483388ef7a76d56d3073412000c013779e1914060bd643c90fb357ae90e00f9836ebb12d4e5962f0ba5b6023fbfd536e6c0bd367d0e3a0419b8b8cd5b06977223fb3b34d076e3206e1a765789e8a111a88dd8a73124f2d1a3fc6ad4b1584483b0bb4f8084e7958 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_55 : PLift (MO239499.linkOKN p1224_55 p1224_56 0x5cb36dab4f44bbd805748a15657d1c97bd2fbaa741b4ce2fd3401cae88ea567a0aed1bb906e0ae06dbbd4c2105f8e70515feaa11c5a365959619649fdd24272c2b7af6cce2517441aa0fd4cecfd77d498fd98ac5af8b565772ce3c9b1e3adb9c71db884f2f693fe227d521ec0000fe4ea195c3043edc9d96fe31c4c53275dab1d2d29e41e2e64b7cb8ef029cfe3cb1cdccf269d5109b2c6197bce5da91f1598897f778f941e6dd2c8afdbcc9cb0df7208a21f17fc3eeabf5ef025a13d57186ea3d5619c61eaf35c35e6e88c1e4221fe861597a36e0c7ac60c21e8edab450ff030239801ec286c433b139b8816cb234fb2a79a7fdb24a78237ac82e77018a635302472b53f31da766b923dfebc883d7012d0e96a78810bf763771f5a5e73b0bb3d5382e5b2350870a0c17f261cc 0x12a8a0d96a9be47403be2e738e89ba0128c7429f4c4b27859ba5d18444c29de32f6d4ca6e50c13f56df730a6540b8d4d95b24de31550961b04bf1fa62e514a999c69b45dac6bd5f1c58afcbee6509f418ccb0689946838fde3948454389d3fe5abc75d85b0c74157c67dd5f730ffecabe8b79215e24d917b147002d3ee208ca23d096d70a8ed25c8b64c887b5af2bd5f60d6219a7315acec7b7c05e6c6acc32e289f51859170f7a568e5c26d81d492af83b0014fb0bab006d505750f6ef1e9034c461fedbf4a04ed6ef398d207ead2d3a127b25c03c2eb31317fbe262626d4dd54a17798c929a275bd95f1ee84172b55940406bd6f3130d74e5b9a36b4c66e77ce29bd0491399600fe8e4acd3eda3ba42c863bc21ec8fa5331d6f40e3cf24a5317b6ec90915235ff49e8ebf352f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_56 : PLift (MO239499.linkOKN p1224_56 p1224_57 0x2d75ea35262926a1088629b685e64e9625cfbae568ac1e409d6220062f023629610010f1d8f8581b25455e376964c397dcd2f5462c7d6e9617a4534bcbe43b688fa4901acbabd6682c8db79513988b6939822f80ad4b1ea99685ad0604fc6620532020c676f0971ab33a51c2483611a2d51c94c5a8dc71c08b2b4c70308ea45f98a528c5d2df66e6542fa5519b89caa134a91c1b97801d3baca69de5ef2fc128399c46b0fd3ab2fd9ec7e07644b9c63903e2ef794a2f29e7ea8460366947735e40fb9fa830a7fdde5d65bd06f94e7817b0ae35e60a953b351e6f7a5d446312661cc489414fa0b9ef34302b97a3425706db700e2d2b389b2adab3c5ae0264e55ef07712a71bbda4df5350c21fbb5475fed44c4c9e522da20c55699d529b21b3888718c784336ee6bd 0x7fac03b3a9353b95315b0173d6f985d71e04e9b500040a952726f6b543354a9ab45ae89aae88555dd5b7ba87c624e171d49bb45ced173f27dc764b4e2cf539e83d082007574fe50f35dfe6630365b0fa437cd1ffbe600362e68a6f421365a2a68fe08c15d85a17c0c70a944359671c342fb18bf481eb17a02cd884388972e038e153defdb153804519b0a3d95f22bd9b6bd6886fef575be03667f2836133069ba06991de36bfdfe757d4ef8349f2eef81b09e03c72010a113c5fea7a0181d42056b47e6da7f7967f2cb405ea3bb0519895839742b03e53baeb0dfe16d1a851e5ffd4136a811bedefdd1498060431cfab88d521070b99dd5b4348d2c031e5aea5d66a3c41bca04eb61ff60caa4ca926216dd75f82d8d73640efa7ec1a1d7c17401587cd1f6f238f8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_57 : PLift (MO239499.linkOKN p1224_57 p1224_58 0x3fbb46b16ea2097593e05512137206585af59051dd285cd3ba46518ded2d71b61a6e45f634c5b223ca935ad162a41658c406b72cb8e585a925cda172b7472b1d2b470382bd837cd8bede88e5d8c8e0b7bda19ec539b5e587f401993b3c98faea644caad743f605da16137fbe056a07bf37a86feeb6733823809907b0efd9957b770ff65960cbb51d6de3163d0b277db8d62c6d0fb09d754a07620d7bd7af229d92da44472786e10a4ed475bbcc614e70cdc986f7110e223cfd34ecfa97cf316d84896750afe59c396f625ef2d17485827f31f73d964f874da53c3ac2d4570e34d2ce8e7265531a07b9c2d5f82c2a6d8c52f13da4522b0a9ed1f328365c41ae6ab35709434f5c01a07b9e84727589b5490aed84bc6d244e3b52f8796aa38027eaa 0x2208093d454f8b5ba8c663f5683c9df8eaabd90677868fccaad935a183e316d2a8bce4703a93bc4cffb7a942941cd46e4455302bd0a819a831d30302146be256956335d91c29042bd713aae3fde0d09b2b51cebb9c23c4d6f34aaa6f0b475350328a5c887ac144d6eb7e3b6608de64685aeba2487f4f1d0d689716dbe2d7d7b012b9a1e05b6741e0e2dd8e6234e55c240ce3d257791773e75f754a7c13e67872fc452baa7a31eb1b95375d5eda5640764d9df952804f6c3deb9b1d63400736b5587b35492a452f7b6e4952f93e0534d94dadca6425924c2abc2f3de3e23cba4f0ca0246fe7f46db98e3f7ff7985e371ee375e2ba7b422815642d3dbea8f48f5bdc3faa338f3455c4ff6a50a711f3f0a510046ea6f43c897a9ea2b12b8eb896fd5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_58 : PLift (MO239499.linkOKN p1224_58 p1224_59 0x2aeb66754da56b0832cc153eb9897e592ea08cbff0c3d0c60c020bcf8f150fe8960a98f5a631f867f2fff588b3646d7dcb5136499bf06de1b3b3fb783dc82a7423bbe9d8f5a332666769379f8e0395e5c6ed8fdc628f048770fd5af59a2368d6e60b9871cbf6bce4cb18ddfe54f5f01e927fd6b5720c1930e86f7ca90366b102d26d2421253ea6a505c1ffdb0f5cf7d35129eeb728ce4f88b983ae062ace19f6678b5d1e58eb63a778da924cc7cc1abc4a42a6e9d24a78ebf422d6fc4ae8e6b333da0169613845dddd6a25cb157785ee65281fa69cbc7af27b1d72809609599e52b85963c70857541acf5faa47ad1e5baa95ec4b8efe6ac7cb6ca388de03ba38ba02dcdbea7519c4341108f6cc60afe656d6d86152ce355880dcb60901368c482 0x4e0037493b1cd103f490c2732637197b82c3225c0a129f5cb3cbe3b69efedfcde125847380975549a00ff1aa703ca4c3894c9897a5f4ad298d06d9ca59098730f297bb6f903597b51e730bbb272c9f3fb953e3d6e1afe359ba3e2178c6e87e7aad2629762b936cb52aac73326e60d021c56fa8b11abad7d60da270b2973b0be1736f49988f21022e67e48aa80e5010eff0217c278dcb082b991d731cde2f272df59ba046468a78809b48a0889dc7497a14d77db3ae7a7ecc29b68ee2f561628deeb4029bf7f2f48fb9e2a9c7d1428f728ae88c441293e954984045603828b938297bd9021cad851421eafb232139cd8f0c3bdee2ba4098f5b20e5f0be6bd1e2480d50eacd21ee6f818a8dadc0946b5dcf4735151344814abfbe5c4638099a1556 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_59 : PLift (MO239499.linkOKN p1224_59 p1224_60 0x12237da1d4c51e6cf91f3b8e8adb1f841f0f5b5d7142a1c52a094678701b5e06f38c447dfb5557278a9f474e2ef0dfce4aa446ca7e5e87048b46a0a785b2e0b53394fb92fde0a74710cb7a562d9f80ee816c3019c44b335d13631c53057fa587fcfd6cb448df87a630635bc68a5c2cec9aae44397474fc95199d1b0b2f4354e04d4e701a630197c7821e302b1ddc5224e55de2df231d4a24ade55e34b6fbed81364db89d462b2be4ded922143c652430f7867b0f0943ca257e905d0cb1f9e473c931bc03a3600b2df8cce9ebf688ea55c299adc3a5131c97e990242ab57a18c4b28c2d42bcb202f1c0cde2af1e550037f2e82beea638e4cb931f609a78bb6804fb5b04a5a4be91b66a12567c926e5de4458231ae39f14f3ed512da3094 0x1309fdbbe2e583b4e988427c23dc05e06aa0d191d83bb1a7540b268a030b93c305a79f52375353e547a19928357e9cccb290fbe335b7480395fe4579d05c91ec025345915d8e1312485d4fea988145b80e915edc072b33d106cbb0b61130490a8447550c6f860c87f5c9af21ecb01d31c5412ce5134367a2101da132563ec7e1f2f4dae38cbc76d0f3a905ced6b19b2bfac8c16fa51724e69217781e33c8508dadcd94f58241f5a1a86bb93783a47ee6764c8a28d72ba9cd6e0db9169dc0d6668fd166029e5de39efb0e9da6d2385cab941c1196d13174d75f5c55bef96c39ab76b9fa7eefe3c8812695cb2567632324409b5c2ee1be357c6efa4361dfda554e2e571ee228d050e9c72947f2900a6e7095da9882e83bbb01616e881f8e5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_60 : PLift (MO239499.linkOKN p1224_60 p1224_61 0x29a1018bcd5cbd6853df687aa7196194299687ecff27e9182c59355ed36a97e5cf642225e015db8d692d67f99fe0bea7398e2b9349a66f6e84c2b63ee83d331eea829260c5f575ff9a517f210d7527d27e675606ff154ff444a77f597130497752b620c4c9b700985e327f8545e52c9fa0a63874706c938d2b9f10b4ced7dac73fd90763d0cabab24de0ba42af4cedb5cad8872a8168b0de74bd2c766b4def07f368a815e20300d1e3cddbffbc1c14119cfbc10b3d880c5d8ff561d97c5a28bbca217a728e2a5f85f448bc506e66e8e1f2e4248d9f865add901dbe062a5f50535a81075cd53e3c684bbb2c102550795683410f912c3c305ff26e15fe04dff28f72c9b34066b3fce27d05185d7b99fe7c255973879b8854 0x1f7310a0099730f5a405646b36e9acbea322baef0416c9d2fd646facf81665ac625cb0f97e4299bf88233d08f3be6d4c537897caac092f050bda320cf8fb28a57ef46f93ff362679c78d060a3ede24dddb8f4757d56dbf30e4e90d392f04815beceea8a6700558c83f51ed6208ef5191a52c44790c5efb4956a6f706c9f1167f12d00137cab97689f07c8e3d07ab3b932edc9d1c210ebbec803faa1002f79f3fd2b445ecd08bf3d66bba3a8bd5dd5bc919c0cf74f08088637e8ec0521ec80ef08d0ff9cddb7caa1c4f82d8ab835966741f1a65fe31645243727b459d958dc42d12e746820388581d7e45c88f6ab59f21cd20ba75f6b26cb62f8893ed494d847292fc6aeced95c16a9f960f7d25dffd67e929503ba6c583 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_61 : PLift (MO239499.linkOKN p1224_61 p1224_62 0x29a2a9fd0478734533a7975dbc7d2250e90baf43b24db39ff5814378569c03a264271110803e011227fd5d97bfd79723cb6ac928956fe77c8287c199364596cf84a97d98e5333e26dfd947b3df2e6a17db720fb0285b65552f6d05eebff33b8fae63dfd35fc40072df01f932b2e9d7ba1b549e20a486d68d49132dcb5357c33e0acb36eff5d982332039bf2b1e8d34720a17fe9b6ea3241e7ed1f03eda2b153eeb5b8c3402b8f408cd8a253674a56fe9b53a1732f88d37655fb581705c7a137e1a14d7b1bf0c56df35dfc88a53829283a6415b6e01d6225554bf12bfa62db07af3122c2c8497eac913b82f83479dbf8a3bde33529a9ed29b89f0c161fe18af1e4ec71f41d3297b3f6ba11d420f70b469ac905d5c68f5f 0x3ca11bf64d60573a0f890bfc03503f950589c263b9b4c5073ff528471c654c0de9ca360c4711e9902095f59baefcc9a0b851b2728ab17446e9ecdbb69103590ebb4ea2fb9b98b2cdd2e33e6020b164b383b5268bf3547a02868eeea39c742d341858b631263263eaab07d52911cad3356b5dfe71cf4a77cacfbe927501948d372dda71ab807c125960918fcdc5efc9b3ed879436a6ec08681881734cd7cc1a5e6b74dd1ca5131d4e2890fd1fe836d357e48154d58a09029b9e66cf5119478cefd65eef1e21e87d7fe7f9d6d3ec9f9163906d497c05c27596476f571e77cf2fe94238aef7891e54b3474f4138b60bd3fc82dbe9bd87dbde0693f633522a9677d7c61a84aa0395f12b1ec94a466b5febd63bd04732be7f5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_62 : PLift (MO239499.linkOKN p1224_62 p1224_63 0x4004557b5dca94ff57e6d24214629ff561119e81a36caaa9d9fbec4d58a635ffc142ae1e345968bf955e06cb0e4bd540bb6422985178aaf96d5491f094d7682ea1d0c7cac39108b056d84e3140105bafd79db3f90859f2258c152cc307af500fa663b57263c5f62bb00f127c97d1791605e7d092f362301b9b141c96ef8ed0760458e04653e7676b08c82cb6819121e113ef237660bb3717d3f89b1e088d66c53d1549206c7731054d8dd0ae06132be3fb12afc5c1878ae30439ad313384a8bb147f729799b9b56bcc3eb1e2fc067f532ad96f0b7dd2da1bf522943736fe82cc7b5368172d5db86f317651df6e43986e5a9b1c9c3610f557bcaeec2dc57fc2c93b4673a731860385c109a07f17990eb7d1a3ead 0x844f377a62c91e5183082d48380549a73cc446623b81c81a646fad7c20b2f1a4d5a631d97efc797ce9036de71636bc66e0dfbac3dac215ea351da13e2033f2c487622dc4c38c14a2d7a4ff1ecfd0b42047ec6225a120e9ae7d312187745f851609880dae398df3f9071d89008bb9ef56ae0048ada48d9d016cd4498ec6d7f10ffac35012ba75fae47ebfebbf831bcb48c84b095abba794371e30a5aad0ff6d15af5a0e4790a254216d92fcd34ae049b31e4a18507e744a8714f7f5796bf34f9722258fc97dc633c0e7e66d269a90bcaac0a369b5469d5bc23c74aaaf36e37c72f6ec3b4981338c7ab9e0abcd11b27d5797a7c899a20c6c0c7072679268d8ef4f5f1ad69473f999ab1756a33c322f1e0fe8fdbc6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_63 : PLift (MO239499.linkOKN p1224_63 p1224_64 0x1c0aaf3fff839d87041371b0f49ba63e3b2b6e8bfbca714ea6d659b2fda51087f07afd7148019038064128105b992ce325313818b8c762d962e524baf92049704d215de02c3cf499dc2ec867cc9ccbd59474c854bd76319bf34464c3679227bcfef48cfaeae07bb4bde7c973696f52393a0110d12bb02e12dba93ac6144feab9d5420c2b0f58ea7d4d789dc04ca7c84c415783337c4251b850854f19681084e3f5fcf20ebf125732ca99ba6824beaf8d597443498375cf43c102a2b9829595b49efc01e53de1e21fa4496cdefe86f4b7d74bd5e0f647928a0107dffd4665ace5d5cce8760ed18f6ddf19cd56a47415901e43b56412aa965718d08ddfdc8ddedb2efc4d4ff3e07500c1aef917ccbcf0580439 0x1692d1ceac057b2eef6fb88beb4f62d6ff37d97a29a2a96316759b642f249f99e925ce21465e7d1f3edece766d5a3c8b2453ed5339eebc062a2001164568a211c6cadcf9187ab7bbb3347e54e79674616c75d6610f028c8165aa4fb845f71bdc53218ed9e77e687369b448d51473e66b7ab97b5a8196e5d79be7127e5dea058bcbff83bb6abeb7a9db47a85cc2b75c497db9f7656e8c78e5d04abe819582220fc6f9c1404a3d791e716f74cad33b4599b64c2be34272817e0df09c49f63c484fdab16480cfb76424b756fae76562cc5c08f9bb1e34bd7bf3efaf28350b433e33478a6b0e15d710e6ed4aac5c7c207d7d92ec2e6ff19bf1a5cb009a586c7ab02b35cf742304a8ca274f9eded44a27c22d4f30 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_64 : PLift (MO239499.linkOKN p1224_64 p1224_65 0xe63d7de684e7dc1928f79816f2b2c2de10f0f5af2874bfb6ab16195d6b229d6ba936cac3c5738496409d010a14a40ecb6d87c68894304a5dbc50ce7db2c3bcf96822a1f80fefe1b0033a5e0a074c9c0adf47251384585ae4814a42bb711d77610bda2c641d1ee34fb3575f2987ae7abb521882ce8d348a7af0e1b8a2767fbde4b95d5e00dac924df880afc6804d91f447682f9fc9cb93a2345ac81b686f743ae56d4de37d4f8e424adc69ed7da8ad44ec90598f336ff37d56a1b860bc882f4612414fb3eddb24184f2befaba31b2086c3581d52d926f1f8be3b464f855b9d41c7dfa625d6861c57ae08046dff1a618f19d5445b6f2945c5372184b5a6537979adc440f5d7fab76da64a00efa 0x7bf716ba87c9a4d485ad5015c7d63104c734898b7a991b01929c8a7a61b84e22ae0253d2b4bc6eecc9ba4755b9924c0ebaa7502bae7ce605838cf302815cc57f85ad76c3a4ae54851c897682c8d9aef34f9764ba60b396c96c867090b59b443c96fbc280f2ed7cb33c551091c464c46d33b444a5cea043076a46244f0950d61b9443a5c5c09d6bc955abd8f2a9eab331e66b9c082c1e61b35846e37cac925e0761e55352162800af818f408d611ec8bddfc060933c6edb304b040a5749811f86ddc318570cc9952e7eaec6594eed5bcf39f8593ee105c462a1ee97751708420b51e227277bd94b9816c95226274c21ecb351f7840294b9b577663de27e9a91d63bfae6d2a4e0bade746d60ba = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_65 : PLift (MO239499.linkOKN p1224_65 p1224_66 0x33760b39420b0a2bdbd7c6082a6e9338fd6f68195293fd3459c449cf592be1ea9e4a992fa2f108198d0fcce8a7033740057d6eb26d1d130d7ad6ef5551053ae1faa473b177faccc158b55ee7d62e8aebcc72358728e85807b279ee5ec6ba4c942f76d3b0974e37063240ef745c995b1970cfd4065b37ef2d3aca69ab1402507831d9d2099c73304e4998a59cdad4584434209d6d3d2751a2db00e77cfc4a024167597d5250f034eb33339b3ef7af22ea40c43e4ea1792cea1fa5f66a22fc021a71018234633ddccb9c55a00dd9a5e91194e5e87863b26f1ccf43a2918f9767ddaf9a1a0d1d198480d18e926af28d4339b17401ef75ca1d593a58942a76b787f7cbc5bbefefa358d701b1 0x137957be79526224c4ab7a20d0b71227d23e95f0d3ec4e55b36fdd366082ae025ebcf22ec028afd57a69501a6ca0907b014ff99c99dd122e35ded3cdf0db3d5ae5991eb6b310064e6ab0b4dec860e3f14419739cc7e6bb7bbeb639289de58b5082979a3e4c81fe43bf1b987de282252e59e4ab77470fd8f343a0e77ec09a410d4bff873834e6be2c7bffaa3794c7caac4bc2c039455d2acab39e8ed5d1f490f14bb1dcea6ca7417da8f39c2587905f575884905a35091e6d2db7c6b45418ebdf1bac77dd38eb67df7b4fa6d6f393b5c0360fb37d959827edaa92bdc2beb0522544d0dcef5bec0bb817e88064a9e20dcad7ad26ec55c7930b226158bb36a96346c66f978b81cb5b0f4c25 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_66 : PLift (MO239499.linkOKN p1224_66 p1224_67 0x44af59374d35ac665f6b493f95494085235c1deb3994a7c393ed487e2eefd65c530223471ade1e6f1da846de335ee321e7659e8fca5a3bfd0fca76cca304654db5b23e084e519a248f0db8072a62a32b90335be7866b72c7fab726074031bb2f186526cb74bbeeb0ea99e204f04347c219e524fe03605a790e2b01506e10ae471366ae027ec569aaba4ca6a5281202a7d9d0bc2570d05e9974a65974fb04c34281b96854577f589639a402bb897b540b6a85b99324a0a5ae33aab2f831014cb2c6858549c157949e7d5824527f1302df2e3306cdcca8ec768a3a0bb5ca6a8e05ce64dcf8ebf85e397a06c9860d7a1db473f54d38b515279371a721ed33f3cfc39c495c92c77477 0x3cb05a4afc993dbd2345186dd2e7778f79479f529ce0392dabb5c67a4f50691bed042ebc5ff7b521688bac827bc5ff7796727589d8ce6c2ef84a5efd2e401ebf39abbf33b82040afee1f1b3808367431b8cdbde0b63edb77fc9be2ee132864a17c217685cb6d0e6938cc4e25190e52b557d09e27648a5eb9fe14bd69644291f00978b1868b44870463ea061e3f1da3e3ac39cd7173cf5a34f4a5aa38aea204a94f5a324d884818e07432d8f28b6e6c9b948454fa40b2bf1f91539624018d87d066ddee8372bc502b0ffdaf151be196ff81641f4db4397bdb905ae4021e40d00bad3877d9598ce0b3b135c03edeb97f541112f91444a1278efdeb2f0b196bf41e57efa2b1716334 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_67 : PLift (MO239499.linkOKN p1224_67 p1224_68 0x11afb62993478d01eb23891c9b2cdc0caa417176b090be119684216a366fb5053d87996101223d64701b1aa942fc55d97699781dace043fa623df6f48ac56b39056a8c3b84a7c4d44ac1d4eef104c562103107bf8daf62ab086ded05b0876cd9946e541f97d00a46915c91cef276ea8064883482451d2cc28724aeaf856070c357497f348e2cdeab8dd30a97d2900fac06aa1722f43be86488971e8a1fe476d3c18e1a83d2e4d2fba2e83b4063181e552530f648a02efc61d2f77cceb3af117d55d4d6ca514a208bd0a4ab19730fee42e1087487d139fe6af8e357305ce41d37c78ed2eaf04ee3a0c83b99cfaa0e291341a4624c61ea8f8c3573ff7ee9bf0d94966d0e7ed 0x2f981708208a4759642a86bf612198f62b7bf2772992ff276d7212e9cf0009d48ca6d2bb2478c1ddfc3941ca40b01e4b5c0ee2354d1e3603e8f9087d39fa26cbf3d77e8117e686d9b25fc8bbcc2ed9f9e6a1489592a718cb06710c69934f32a93674701bff59e4ade225fb1001e7e05b2ea5803590fa02235e44e77a2af91d9aff5e9cbac4507d92ffd4f7fde674aefde4e2df76b4618ca1f81e9cb8858c5a8d90fa99acfc28e9d880d816a72090550d4331b910b63930ae0a365c878c4f652e6044d7b1e2767f58ea460a233310eb14535e91e164ae091cb0fb8bbb35ce3a7c2bc42d1db9b81f1b1503ae2a4015fa7cbfac34b5146ebec00c4ed3e8cb4a5f01f0fee7cbc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_68 : PLift (MO239499.linkOKN p1224_68 p1224_69 0x4dbc751e75c3d075ccc440540ba6ddaffabd8c5c8c099484621d57d320be37c341716bf30c8ee6f4881a94da20ff1cbc758d2b649decf84cdf420faa05a28f36a7bbb23a9fb7b1f6793e0de891e47f12309bfd60ec904f6831a8c21508d9474a23a763f9f32084e21fb228f8ea0bad8216da115b17695ccc660b3c7b994c7bbda924f1bfe8b3d055b96a45dfee7ef4653efccc7d7ea58cad891b624e0c4b1b2f7267af93655926bbe1c6422c2f955b0a676628f47a79bf26bc453769a6f9f268039706eadf8b4ece31b8feff7ad3a0d16d3f5d3cb1d019f17804a93d5c35ce1848e4e1abe84ffc877f30e12e0980b554643635960c88cf93335f80e98d591dd76b8 0x20258117d91eeb501e65f981dac5b3984b83cdd85d532d702e1ae47d6e31e04ef885de2739ef21570fc6cfc60b340cd398e8f139d9728ea82fbc7176e57b48a79a32ff14af030146aa4a23f2ff8cd9050c017db822bc0491186321d7475c2b3e84ee527f7e7e1f709e0170ba227c92ed34f5b8edb67421da31e52e2e3de55efd7e11bd2030c96a2589896843d5489f694632e87c63e5be9deb2924e52ca0cf3ff93f2cc81b3f6fbcff5adea1fcb291fc28d6ec1867af074e1a1c9208b3ffe12aea1e15a6c41d7abf452528bfcdb30066cdc59f7e7f41829d936ef4054c07dbc3948cda447c8ebf7fa70e09ed94b5398974d58b2c7459e26a7c5280dabd86e23fdb = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_69 : PLift (MO239499.linkOKN p1224_69 p1224_70 0xc4af70bb0145a8fbf8d5c2dd117b6d8432aca941e09c37d52c2926e09638b0c057e7294c38bda9ef879c21363e424fca27b00545b0f11c53c91cb90425c2cb29a0174101711d5fc69b37a5efd240ae18d3b0a54cb67a290469543819295ddc54be3954dc3e946aa88283eba2cd921b45f0e39d34d69cd10f545b9291afffee2a55b78f50e88d422831419be99c3fc5d4494b07b55726335f89ad4c464e0ca73aa4db90432cc6154dcf6a6af07afd675d94806d66173d36acf7f250aa40b9e328bb9728f066e6a9587cefa2b544e0c7a76e3b4c8f43681e678a5a3ce782f6d70e3d4a3d82a1c0f9b5baac1bffcb066fd0ceeacf3b715a1f91a1c616f4941179d17 0x330617dd80dc9a3d873517eab5bd6c515b450969f224f1a9d85330d1c435bfc081a29ecdfadba3d126da44a4cd24a8cd367927571d6a91dd31cba89ad293769559842025b61608c481fc468632873697ade460c9edf536e14f34a6608a008034c8b77c6c279acdcd887da9a95c0df196df07e2f664a64562493232224c2a8896499d7ece8337ba8d4f80e4bd221ad78cefa301db2eaeadc8cfa6c0b9355ea3e41212f4cec6f19b4416796b345e3f03e767ec07928b3a69aa2841ad66f5030676059889cccda3c37698fa3f2342f6b0642714e7d25a203bbb319a0f68ae67756aa716ab81ece58503b95d1902f028ddf17ac8d456cfe33e3dec663e9bff3a67bb = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_70 : PLift (MO239499.linkOKN p1224_70 p1224_71 0xa6fbf3864c98de53acc8476b001d2a06712ec89692621a6cb9ae5fae370c9154bbb890665185597f66e3ddb5d09e72d4fe14eac76410bad462e5017067112ad07aa463f443dde8db6a8fecdd81cb50e73f7997aedea18e737371fedb036ded03540a2465d49f9ce90e41430f1e25f0963482e8c8cb08fcc764f34272040be64a323d4c87d13961048dedffe6c67b4350166c4dc1708cf1e438011410b0b1a33184e642ecef2af1ec4f919a6096eff8512fb971fe152ea41a916e088a2076b52fdc5188cf52a6c12fb9756ca38be232d6b7e018a923ba742cd6dbc670b17d1bece4ddb95dd1a689d341f6f1f937971ab317dc607925756cc8cd 0x50dd83d1bcdf2665c1eee1d87e87319e09bb88798efb9438dd58bc0135f68354388a69c6332dfaedc3b6fd01c432f98fe79a360f886de77506aff43972d3bd145b7349303fb10bd16262b01859c24d9ae02ade6bfaa098fe8918bd0aa8d7cff8400f23031166a2f2c135825baf46a5032e3c6098615adfdc4dd17393143db97cfba87229b938454e5fdf8466bda0750fe538a5a1f8dfa5d16161df9361893066af8c9c0d715f93af054b4fe5120a5e2f821b845d49d8e5de1b2b3e8c9a8a597b4ed2ce7480c56acb58c699a2759e154942029b32e0147268f32fdba52488534347aec3027ec756a3b542ac7bf58ac1809e8fb84191e197c270 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_71 : PLift (MO239499.linkOKN p1224_71 p1224_72 0x77b699fb287c5fb71b8fffc0aacfca393b8258127d1088d6a42b18a121d7a41fd435e81b8f733566715f152468739ae146ef765312f44b95b7aadb10940bc813f69ea3525f3ca74ab91bb84131ec8012aed0a15043737e2ed7c176cb13809769111a287db903e88a3212abe3498d25f1df75fa3e628c9d802c50e65df1a41457a3443403aaf6a9b57297def769a400db07c05daafa2d84a1fa6d0e72a0d009b66e0e6ece2087537d46bad45b01eab75140c9461cac84e1e2ae299becc4f5be6cf91f60bf00e2f727e0bafe91ddd319f60c32b095d95d59f1c8bbd658a8534df5ec848471daf048bd3aceb426a19d1555bff5e0689fa5f41 0x1622aeb851b74c4fb622ac30481ee3a892560fbbae50577e665714e1ef23c50be2233a0454fb991fe5a3f70631f0f7412a1d292baab0126ca3af355ab443e7c58a4978c33d00259f0c3efac398cbe711fbb5198ef3735ca9b690fec05b2cb4445c1c53f3b1abb29756dff8a4171c438c7d630bee048f3b863ca6a4263f7320eae2dca6c4ec22c668d23c9591fbec601349fe7393e03f56f9b1bf6d7b4bb26ee4124680973fa939eaed689a14099b2882e85d14ac63576425e1255e1702358fdbc13f5ae7f3c16509e50dccb71c63daa5e47cdb68536c0dc64357ce3a511df08e1bb70f7a13cec0d32da854c1db399eedb69efdda3011c7ec = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_72 : PLift (MO239499.linkOKN p1224_72 p1224_73 0xbbc22d2db483c3015f99049cc11aab57c79c1c7f4195917b30bcefe207272dac82e0d732bdbdb3a66aa32fa7d1640395edb66fade479eb0fa1b1435e1f5778d48a9fc36491d1fec9361ea5a305044488b650247862f0b2433087bedaeb17bb14ecea9005f67158f6db11420ad71051bd9d26f59f583673b98a659f94079103f4454d47f3d0d6168bb02e9211049e0b84c2144572a9d69899dfaf684691912560e3bcd756d2a5895bb251e5ad2dbf39e2232d6b25c539cc984ccb1897b9d0686be97dea86ded71639ed40ee1b383c603877d2dd75961fb2ce0456109c40b0125ee24e336668662c384f4c95eb549be5f471 0x807dba1d8dc7442cbef75fa92d18f0836d1b6ff8f747f2193c0a10d5f25da8a40e0b8ebb0722cc55539d3052f6fd821c8511d246b9ff6cd86790ec32b688ba04bafa543ff889b62d51c7d18dd106e3c200bf79f9a34e3425b9f9afc7dc9d8284942d0c09b957f823be22a15196ffb61d61e081c1667119beb82160432a617676379e9d53a7818fa6a8a1cfea4d4ee1941eaed79a69f9707562d8717b5e2935249b683b7f0849f3ca573272355b01415f236a693b840b6b14a036b9881f479552d842beea3721c82f8aad4aacf4147deec82022581e6cd024b4e74889a3902333d004f110c6fd9c7049ec9ed61a53853862 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_73 : PLift (MO239499.linkOKN p1224_73 p1224_74 0x3d6530098a958ac0fa5496bc0e022e5348ff1cf029433249f2d178a0cb0d898dd913e7435bbe4553ce6a3ad3f354cf6dca5843cec9dba76dcced49887812cc1b76c81b2f18f0f3477480b19bca0ef3ffb82f689ffb0d175840576b5373d93cd0ad7cfb9fc6bf8c672937e8a30432addefc8341a9dc679c24c17a35a6af8b9b3e9f8e3154d3b53b7128ed2fa2f6186f0753511daf12ada4f2ddf53e8206f46ddbb05b374a41739326eea89c7812b3eb1ac262341bab3d721acfb22a37090d48db86e2bee7ada96871443d2d4c0c0e27fcc2ffe8ecf90ad9914b727b4b9dba47c080d88370a7e051cca87bd360929ec 0xf3e55a2ea448305b49a0cbf4a799a4719091ff988993ae4e1fbcecb952f23fc8ef9610c51368eaa44b1b8a41c514a15f514ea140f8a61e552b5f39079f36b0a3943db59e8a3916fbb95ec8ae467bf723d8ca911ffa132832624f3ede9e57d0cad69b22110226bdfd782a56d888c9a4b73572ca80ce740b0a5bb47b943bfccaa37d2132d6a8c5a7c93b41bbe8a22ab0a741dc4070156d5553a354da5232f6ef1eb072e66da226175348c3825205b7be51451c256ca6781c9aff68e1a958ee48672d266e043d4583c7c5cecdbe6e179a0653f1160ac9c79827819fc555e8de294d3bef2eb253ab57572655f8108d2a = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_74 : PLift (MO239499.linkOKN p1224_74 p1224_75 0x1a325aa0462e12a44d0bd0124d412aed04a1e145052c6fa891e2715d4ac41e0fa3d4ee1ccb48a1e2ffd606546da1b9bdc50ae780341f36ea5c133cbf69264c5e1ffc2bb541bf550376b1e6e50e8e1237b5b7b53fa8cf69bc7b61cbaabf5422c5c97ace21dcc58fcd991543cb018d9ff33676aa036659e3965c6fe1e6c4d14f1e33afad7248c712b13b04f6fdff17dd0593fcae3f81056b2b65ef0ab73678cae3f71f20d368c701ba822b04dca037631b92c60ebdfee3ac502b2099720445707885a870139e69ea4735d0f1c9ac3b98654fe0125ca9e4400a7fe46d336b6abe3bfa68e717a292efd8a0c50 0x112bac1c11ae2bf129b498b5d545e6fe2ff8ca8271134f684eb64c9a241732c5bc8032110d4cd053a87fb0a0ecc491058924ca796b583f7cbf7ff153d1092eb777e7130d7711cced349952c3d596f0c51818dd46db08cb57f23d3aaa24c12725cc9e1244e210140e296a787068c8fa8de810ecae723da217ae096addcd328cde601b9a7886712995db5508faeff5d06714396ff200c8c490caf7cb405b99029564e9b20ececd0ca0f2590040c0e1d59af0af439f72f3f0979273e79d3aeb3999f780ef7b1a43349a0cc7d18f9628208b1d77873569c63474e8aa58c3aa1d1590373df768a1a040fd483b6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_75 : PLift (MO239499.linkOKN p1224_75 p1224_76 0xaecbcb1242957ffa98ade67105f592d1b236492e5ea2f75cc3d73ed2cb40718e1f8ad215fd86b944efd74c42bb3d339f3e9d5ece9c338c735c8658de8607758a71e203c465c5fad28e814df5049594fabc601fe33ddef70ba28e99c6a4a9fce2ea1d9abb0c20d0e6ea2df93408eb7c0de3d351512178e56d850758e98980509bf3d8ef500471282639015b3a7d2f4ff41a32630e42132e9b57e247118653e6a1e06cc4a120a9eb434371a0998310396ab46d9778877a866b3239dbc0830ccf6fbc3de30f6b1dc95bc89cf2d8aef0635abbd678e0ceb2390e50c6e2f49f7364834e647cd3697a 0x4fcebec6511eff588e7f2eadb7ecb03e6617f5a9d927f21570f042f3a118caadbf742bf78a06f22a762c93e3b320049253291c1d4efbf26d4d666b54ab54e94800b484d606cbb7dce66056f0b158be612c3e828de60ca125dfd4e283857718083484753028f0cf5e7b6df1e54c1ac07aa8eadfa00f68ec141cf2e46d6c97adebbd1a47d1b8aead3a0dd16a819551ae297e7140b2ed03319e3125850060fed0730c043b455713a7ee61d3362b45bdc113f6aa2c7c7eb1d2569f2d8eafcd91e200bf6b556306896ebd66c560222de84e1b5536647ca79545a4890450dbd09ce8cc793f433012fd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_76 : PLift (MO239499.linkOKN p1224_76 p1224_77 0xfcb08a01d51ccc6f8ebac698002c2a53e940648c32b49a121e584630e14896b909a0866c9789359063d82580707427fc37428d8639d08200dce9f2545c344756cbc912af248cb63d2badb3f5947cebf6ef2941ae12ae102cd93991c0a14b765511bfdd963175dc7f0147393daf61e969a9a0cb42b3574df1d4bb957495d39eec0d670d62ce4405ab5f30eb8e7d7f0593116e6a8442c5ced5802255e46e01198453b5ea05fadc83c39d68d928226cc16fe0e5205e913636c6ae414f970e75210b27b1c286ec3098dc9d4490a514b3f2d08044e87125e3780ff800a22a14de47 0x1546d4efd260b3faaa0a030de46d064bc2cf0c7ca8eab91a3caba31409ec8749326ea1626575c83592da17206d5b6320f5f2940f290b134eced920cb7c0d522b4e2cdca7d27f983ca5297f93ce32754f628328675b8874ccec2ffa95dabb64894be4d25cface84f498a8f323d19b858956336631ec31d9f7cc46facc19097aaae77bf152208ba9fa49e211648c96d50f1e317e1e51d035e30e3275e7c57b330665438ac8a714f3a74dd4459c8fa6a46b3f5c83558c42c51c2103a8eb84be39b5280c0e66ca01490f346ab766460eee9f65bae87cacc1205b2c87ebb0538a438 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_77 : PLift (MO239499.linkOKN p1224_77 p1224_78 0x5eead7551f6ef58ce39ed229b7edef56f7e6585946480fdb79e202296be8f1d556d707a0fb93d3b7f183c3f35a846d8384ca894ac5d21e9b1a7cae3beafadb29111d5f182b0913169108a3cbf8f680808bb811a15effe5195e43053eae4f98922b6aa0d6ca4c3509db21870e3321a25f4b3da06d93585d94d590516811636b7c948c8e43591ec368caf30661b97b5d046795452c1d1fb37378392db4fa5d91e33202c3882fb4d3e590fe6fcf09529a775ece70315a7b773a9c384c5ad48f78b116d61cbb0973c6d4bcbf5529dc187ea4e1793 0x54dfee6df7394cdbdc9503b7c2002dff7f3a52752a8a155655e305029a84347ebd467675f55ee1d68edea564d2b78f0f669604d1aa2d0d7c889ad211bd5c430151773a4ff2a4aa998d6b2e09ab111c3826074030197afbf46d5bc84922c5819d278b9462ad312898d0fd3b5357507f84c59554851113ef2771bf88c4dccf44219602f29b5da5eb45a57a8ef5f39fd5114bfe9c4f82dcc7dad499107013a1af173d4848d050934c9546561a9e358e856a740d8c43c683a7c801d1cd4d6f1e993001a1c4b77f564c6494f2901d636da36328834 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_78 : PLift (MO239499.linkOKN p1224_78 p1224_79 0x18144f00d184b9708e3d48f6c3f06f3bb6c5eac136358226522b95d20ad04efe3a0b933ee690979015521ddf006d10a6cba57803fd16b7be8142cd487aed05726b276f07823d8d13ae3ffb1f1d303add6426f24ec1a89e9bf17339f430d48d74265d5b526866bb4975fb302c38bae31fdf59aae96c34882e519e4f6d9e80f74b6e70b995d51395539d23f0870bd60ca13cc40156ab4c672625e55c7f61998a3d386486594176485133f78f79a067889411d67791b19991530ed4c0f93eeae715c657bc46b4168d7e076aedb2ee29ecb57 0x1583ec7f6fce4739a2b9fdb1b343290ed1512fecef8983518ce7d8aab71564c69ccb0863f116a20a496d787f919e27286dd3c5b94256e031750cd4a8801de0c7038250a94f43b972efa20604b0a344cd813e9fe606c410835604ffd3f0c7e16257e54e248e470b918bb834744a2595faf0221d9135f83fe3aec305a0a6a49514c210e7042ad4a1876fc8d5d80ac6848c020ae2b5441852d98dc361875ff986c79ad8bc96bb9012dca39e952f15604a072d772b10625f5a4d5af81f7353ade8130884734cf14e7bc4bfbdff591e8f3ec50 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_79 : PLift (MO239499.linkOKN p1224_79 p1224_80 0x1ad22cd1673d5a225ef763a7d09760808228cd37f91122bb74dd2119b55c45235ae834a7f44088bb3606ec0350392fda9a3cac95f68b928d534012c2c30ac158f967be770159ce5f1c4d63c18fc80fb59c84dd44dccf877c2adbc0242948c5d47f31172b4069d720c20dc6c52f48b3c3be4b48521d70d02ce3d38717e44cc73c1e9f612c32a48220f32dac435fbed543845a2666aaa25239c1254f2a29fc79f6855c405d19d880ea8870beb6f5f7ac950387465f87886d2df405a0c75145a15087c88a5e25d73ee1ed0f07d636 0x5192da8b6a7e50906f9f281e2f68e090f873dac6f79fadf2efd6d91e7f236742f02ef547d7d7c3905ce006d6fd50df4c41db2399ae8b5fb4e1c00bfdad6f43df4e466eebcf750dec8a90afe052eb3b3190b14c0e607348287661d13fdd4a25b58b8438c987bcd08afb311b26882b5cb4ea9f7a34d754861a3b4858910752bce3d3050e8480ab4aec8e3bc53219813c033b2a072028ace73419d4f322ed1ee605cb9852ebe6d6b44b428019495a26a7a02f468c9b6a56f18a04302ef39395f8fe848f7131a03598a16211eec562 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_80 : PLift (MO239499.linkOKN p1224_80 p1224_81 0x45fd9be319036dd418762a1dc08a650dca98f49088db7ef0b95932babdf73d5e653b737680507d8a5fa9e53dea14c3c743b8110b6804c8f5954227865935a02d83a1384eb102260f1dc0c3ff66906ba810ada4b9f0e97e76d6c3e280409a4671eb985ea7566132115f2c88164051bc2184b3432bf7d9d9294489b8b26c96f6b458d03526683c3079f40c6e1e550d820c020018a97e8987d2a1dae520bd731ccd630aab04c79d8e5d1e4569be33fa3c47e548ef8fc3711dd2678ecee7ebbfdfcaf2d9745c31fface4cc6fa 0x35b2e722cb923c9c119c2bf20e2eeb438c631a468deb27ce870a87d2314c12ff6665b61038c7c22496750e502da4baea8eff7247b438c2f35935f34fa3409e587a98d40c7671a66f924cfe7d5b7a6cd440916db72a53982a32b5e7aa7683a696c94c426891d750db590e7260eac2628d6e4f3a5359c44d3301b0182798edc01a095735ae2afccff703af828c52b5efcfd22c9c2333b7820a766937a36572d33f2a89373a428f9a2062f7c11587035c6c03e34c036fe23c5d7f4c2d5c212780b7dc98c155392be15a0d1e26 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_81 : PLift (MO239499.linkOKN p1224_81 p1224_82 0x1a847fefcd3f0ea4a7531d0f1ce68afb7c0619179bad472bfb8ff6e657eabc1c4b78167a77324c43f8fc989ffe0adf60acc3a6cad1d9230274fa041c9e9f7f6cea7098cd7995fa9e5bb2c35d50e038309fc655fa06f6ad7b9cc9d17aca33440285822769f2d81bcef1c7f72c1e4775b38b434eab6c834faedf04cae0a860da9dc33069952ed9ec18d50d9a5657bf0f4b45b519d7432d1f1c80ba2a552d78e291a960e860b4426173337fa7dfd42e0761758c026dbb23ab6d00c99532247fd62f57619b58871b6d170efb 0x20bc5b778879e5a39d817e97e32f3c0c029694cf4d8da18ddec658baaff9f1d4c972711b638ef0597f1b8cbaf4acdb1e260297937d2ddce98d21ee0ee47b7034c878ef188832e1b6ba9dba9906591cd957c63c034e6d460fba9738077ce8f1990f4c287ce0c8f776dbecc6729e9c75a96a09ddb17eef62474e93917e75580aa38a01a9ca7f117503e569fc3fb9afc8ee28eea5ca0bf16297fd0bcca94cb2ed6bd9a12252e65674cc4be7c5732a13d3aee92a840d3de21b37a501d501b49c84293ea9ea59087bbfcb55eb = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_82 : PLift (MO239499.linkOKN p1224_82 p1224_83 0x910c9fbcbba6d0bbefde6904444d61b9de1fabcf9a437bd5b1f07a8cad93ca6623f50320d5d8ee668b62836dfd20632adf85a9feb10c806319d3d97fa51e461fe51a6552f8f5cca8b22fa79a4bfa833309e847e7707feae48dec2efdadded3d18ec6a4af88927797721672a5d9656fa9f90fb25a4e5702a0cf75b087e4951a8bcbfec35514c2833bc2e884781e36ebcacdbf1eacd897a79f36aabb6c5b81d60321dcfbe2bc2b0401f04c4bd8c931d2f5fdbe2cb96ab723f6eb6276e15b944c6e9acc56955e144fe7 0x10026f9b24a4250c7d8a35d12b2cca59c1d6d2ff280d213589792e47b769f1abdb527d71fb0e55058c802f11cde5eb222b7ad19fc915935d85aca09473e05411239cdf39acbaab9d79d58903c37a48f9dbba77446402a620d7e8c38f4768dece783ecdd5f0018bdbd6416aa91231736c9dae128bebf22c8cabfcf0775125accf49a96b219f1cfb4b106ac8015241361591750efae071b1ef5eb91f25ae56639f6992124de5a1c912f7dd14ad9c43990d18d0226f97e3b6bc8fac38c220a865c9a3571c758c29097fd = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_83 : PLift (MO239499.linkOKN p1224_83 p1224_84 0xa42987859a094135bbf11532d83392af16fd3e4f6368af202ed3b4e2885437c476bab48a82b29ac0c1368e7f0cd8e15504f9cc8f9af20a8afad3a64cf69aa3bec8de5fdec6a2eee7968d43b47dae54baacf60ab62ceed008693341121e5a22f2032f080ea6dd50d9cc4f5a51b0d7bcaea1f3e595fe29a9da5cee2de4a8afde8e23cd346d9ea6197cf96f0a8e087f1cd400e1be057de1821ce06a7e604db5897004915bf0b4759c5e91df61256f6f5df07ed60259daa2611753033c5837113e03c2798abafad7d408 0x5bd4d3d1a7f76a5c607b70fad1125c86301fbaeac11a68f9967e970f4c4e12bcfcd4577345166128d20eba8bcdf9ebb1b8c88d3e8d37fe67e0bf1ad55971cc7a883ee0efc5402f85a421f51af19aabf2d8483e975da97f880cf19b3807afa01dd3cbe29b9ea6a799a4a35dfd9c8fa17fabdea826a384c502b56d528e710b4d71b9b53742660a15f9c7e6094519465bb72e180faf154405796129d49e39613456477d20535bb53a025500fe9a6def9a091b07ec52bab83c29d9f6658c35484ca8fe3e4ce8d9b107e1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_84 : PLift (MO239499.linkOKN p1224_84 p1224_85 0x2a36387bcde5b33737260011f744fd735921463cbc7caf7c3bc459eccd7f16174171049208192d7f7ebb8e447b5a9deb9ed9f78a78c8727996fb704f1d082bc4cc9cc17367957b0163998628b4b6f5435a6fabebf3b4319ad53e3cd9ed4cf9ce0e906d48eea82b8923fe15fc1d7d38359b227c3a59a0dbab6118ffb76a904b0b27e0491d095c1c97fa29abbad171a339754594c02aa4b4b7589637106059ec18c988b65b9df9ad60c0749e3af27213ede996ace3c39c465e045c1e5b9c3d2bef12b09c8b5d 0xadf6fb543c1c3dc3e7229f0e0a1d4afcab659a954ff99ce9472ee6d68052738de11e183867eb29223677c0a6bc1ad7789c252ba0b95c69549c598105cfca7bd226df798130b22032063b84b704f921782e5fdb7d876f9823d48bfa4624300d6ddd17308b4b9aca3b25df2c36f3a39742949a3ff1862918705382950340034485a8620dd28f7d7c37a699320834b2c464d791dae936f779a172b72873e925528dd014f43b32e762f91521578f191fc2b014c45650619a81f9029425b1e005262cc69127542 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_85 : PLift (MO239499.linkOKN p1224_85 p1224_86 0x7817d4dbf02fb8b35dab1b11e99accaa29926d404422170428d428b9671ac8483a3c2c5b2e04a09cf35486b432134cfb592d666eb886a3874df3d326c93975456486f604c164be77dde94bb68c3392406059124340cea7dfb0aff660dc01ed46fb1ca85c651a935dfe6df57cc24b86ab3051560d84103e82c884b2f9f9e5ba9e04c5f48b98af14d807232ebc775d26e137706c91d581466a97d74f7f924053d7da3f6809ac4d4911573a1f0e7b460a33f8b32ff82c421bcaca5f4e5d0f8d9d3c 0x1f9bd05435f27ca5307dd6f32d80b3a128fe90ecb1ab5e7a374339f14439b0c7add11414a0a874d2ee00a0c1955a04d07ed231ea9f18e0017d15a13fd92e4208714c1804275f235a46e0e8ff77573134aa933a9e132a06d6822c1439a46f8bc5afa83bb927feebca90f2d3b4dfd14540c2814e911918c42fd2267d2f5aa5ebdca98611ec5b3e05a64942837fcf15e69b08d3432087bc6b075eb914796ec1f2125b81a61610499da03883aae3cc21a4c9f8e9efaf5a7e6d3f3bd6eb4f9b74907a3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_86 : PLift (MO239499.linkOKN p1224_86 p1224_87 0x3fbb4eb42496f896014c83778ec8bf33c59cde12bb4c393617b9cf0ef50eaa6811f9a9724f65b9587f546b4eef03f3d5e669a9db12c45afc8c4c62b7c7845208d42abcb1f4b28b57d9b0ba2ffb4b01fb5f028c76a173ed6de1778d455f4af79a14bd9a8f088c770121f4ea8ef15ad643d67e111b1185c87851e9bbd81f10fbac291ee0bff43a873b82562642cb8290989678653abfd3b641c4b1e49d1b87ba5adea25cd0bf1db9a9929d4d33168d2ba03082471dd46a28151166f8af656fc3 0x1a0b80b79a9b77ed551c5ab01afae2c0b88873d44f6ce9197f72f187fb5022ef3c9fe3503f8e1c7c387713c0af881d4300f2e352b1c440c749aaf4809486ca5ef0f6ecb71d47872c815b57a7dc9fc4e2851cb5387378c31115f71637ca2083071a3b0bdf4ddc792b58e86de40976fbfdd1c7681eb0ee01f0fa9d5e4a855e3069923d7e40a37054fc607b24b23b3a358f25026fbfc39b3fa6f8f0829e407d63f0638aabc726d0fe8d5ab597daf7487f90c1c4fe3f8ad4d4abd7cb1459afaee5 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_87 : PLift (MO239499.linkOKN p1224_87 p1224_88 0x19c770b779f036f8add1c7ffb708527c0d167d48623356a1714a51acff972b3c09ca4564aaf180f0ab334043ffeee680b42ab8443bbf2c46b3ae328abba686f527038714ba618c9d5b12508893fbb6a7c5566ee43d8be31ca491b0e1185b7a982c54506d7d81999bf4016990e84e95bc8bb28f8f6e5c36e003360452d3214a693cd4927487010b8a069afd5e705644e52fa986bef854faeaa782e6f352eddb02bb0ac1ded08f0c5ea0f660ad816a961346b0e 0x4c408c9de68b1152962a9fb8bc8cf0bd57cc1a2fa091338a03960590fc2b606af252267c9897acfdf90f69e99366ec4c829c1dc66c9db009b2b1aae7b28b2edd375a7b34399f9afe9e98758a1eee2d0d4095a27f5fb3360b29cbbb0cd0bea5fc78e4084aa2803e49d6bb8d38ec2e4d13e5263c359baf16e854ca50500a01b09a88e1017511b6e7256a2f004b08ab444dfffcae0bb111561bd82881afd38c3e92dc1a7c16a26767193e739d01447e1e6bd8c8 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_88 : PLift (MO239499.linkOKN p1224_88 p1224_89 0x4e71779981ec548daec91c5b1cdd6f95f6d5336793f9f4d5082019793c5411394aec71b2ca698ca6a9631629933d534ebaf4339a4d0bebbb71e184b4f3057a06a25c7d17115e0dccebcab80b128b0304ab35e3cf39c92d1e0c2deaddf65d367c62dc9ddd0d29fc54f992992cc76e6f9ae8c4a718b7903cb8f3032b79dab494ed41cac5439c3f9b98b8d1dc22e0ab9b4651526fa3c2d5d585d091f3705fc7f9c4df80b94595980377b0d0b 0x1a1124a5b27af9fa9f7e54a5236a32d1bff8cb88f30a81f1cee81398febaf76a78a86a762f88408bebeb391129411d9342d6862759ae968065e749c1907f42200380af418a78f6969d8d1334b4cfcb48de0ff0b3e5a1cf947d335bc0dbf4ce8b86ebd3b51827fc3be7a22c4eae08077bd557b7b9f83b1adbfffe8799b2b88943b4d1fdc1f0b9b98bd595d1de35b43d8f81428f05adf555a54f43137f17cb3ecb9da7dce3da74286117d5eb = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_89 : PLift (MO239499.linkOKN p1224_89 p1224_90 0x18d1b6096fe0d2f64135f7e7a3d538f3e773dfba40495f8d37d61e7972e5e490cd3d3d9266570643009c547b972ec402eed7cebd07d40fb51458161b839504081e2a3e052b53bdbe5702282185cbc540bd2395f4af198a04fb5a3a5b170f137f321ace09b20827cd35790752d42675d87eb89b872e89cb9803c48c45904aec822976905abc7d8413e63cad368e9970b8f988070c5bfd2f250d4edc83b75a361359a3fe1c630589a 0x1d63ca8927faf7b654e9a31a2d23e00c16f08b56427b4bb7a99750d34d9a631f7f783cade7094af238eaafc0f7f1fb86aa9d7bb2feef024e49b8785608cf39cc341491789a3b3aa081387806e5713bebef14df8e9b991c16719502991aa6b426a00af07b59a4df51430170aeaafa572a6597261966261b84ec62d61b8a0604a003951e34ff3751ceb4bfd029756bcf124a0d7b84471f7bd05a0b438d3095b2fbbe2adde90e5d5fc = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_90 : PLift (MO239499.linkOKN p1224_90 p1224_91 0xc5eb4665cd6edd9b0cdd2dbc4b9c0926111090aa12b2f96957d1c02036e1f14c9c80f21fc04bb88552e27349a6ae729a7a01fcc2256118056b83c5ec8478c14dd8ff9ea525f75535d04a60fbe62e9355da0a3057c0bda4b316f21dc8b6c5b23f2dee066ff572d3a6ce81ce3b4adadf1d73940f49cc723752afc34c8ecaed687f8a09ea04c3def9e2bc33a58b4ba780517bd66cc0add607c3ed6ca4a8c9d05f20f1cd3daf4 0x154197d79a0c2c7de9069d038423b7a2fdd56ed9d787dacdcc822e703a7bc35629f177f716dc55a3f361af3b5bc9f68dc26358565688fb64291a647620ffee388a2a6e95ee2f52215eef455c813bef3fc0df23b1e88829a88b84508e4b2c0a8535f98f49896719c178dc66d0d8e90951333fc455401968abbe0b029ff7191ba8c2d3769081edc79e19c9cab155d35085ff1f19103a19325f3400f4c228af1ef663a78d6167 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_91 : PLift (MO239499.linkOKN p1224_91 p1224_92 0x41e0e11d82a0b95f389f32de2b975f88f203bf62b8863c3688cda1389267e9e65f586a534c9550975938fd199ce78adae25e130ac7c73bc6c266b9309b97f1a6ba7d1b49e327d1cc6d64669dfd68af5e23aa2bfea40634faae13895b5ba74f344c32bf40d741c0c31430fe0b0a39e0a033e92c801bde6bbf92308c896feb68306d7843b863140c700766a0478090dff0280e3929fb064067ea29f241ff6fc7e 0x6b74b000ee92cfb8aabeb0485e400db0e83b83b5d825134d244e7633de38d22325ee09bfa1c0ef2d860e7045de0ed65564cd7356eea4053698fc48dc0915f609512b362ef4d8544ee29dd0c2a56c3240bbe2488b68aac6984b8686768b6978f71431d2d3011a7c3b6069613b4022d2544858e7f0e990af329d7b1fda7ad4520951170d483406f9d4779c6a60d99b798601411b59965f0fe6d9f0eb44658155c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_92 : PLift (MO239499.linkOKN p1224_92 p1224_93 0xb6822d8c9543b170c818aeb6ac5d0941502cb085de7cf4d0d8c95a8be920e88f9a8a037c3ad43c2aff3743593d84634eda36944fff8e273b853ac984ab7f02af00c9f2c90bcfcbec026ea007b8f332b06da8f58dbd1056b0b72eee7e877050aae9d3573f44c43da9d23cf7ac3dffaac2fbd9ab52de89640e83aaf8a0df9578c73917f7f164de37939ed256233f6d84651b4a8f287348f61904b2 0x37e10790f4e7392e89813c116d89a596a5eeaad442b75b4c1f43d24ee8ea2c5908cba15f8292cf90a84097bef91fc2eee91b07a4156d8290a47cc62f4e8ea10cfb3f6d0ebe60dd6e6061c47576cf31b38f06449cccb08922d5f3c3d9438b6edba72829b43c60f01b985a17602f234f45a975e2846d1aeb73da50ac6645f7fa42e40cf7c8954050feaa8a5956f00108bb29a50578a5ced88bc53c1 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_93 : PLift (MO239499.linkOKN p1224_93 p1224_94 0x133d2512b81a97ce80ebd61cc72e4a63a6911256b4cddc5475ec29686524d6c9378d051b338644083e8db578374dd85b8a0705ef1e631142361ed2aaee2625bdd2fe58363b135132c1decf5e07a7f289a20672184840af314e39b01e0b2a5b21baa8c4fcedfdb02319ddd0eff25bf4e8c43e1c459a0b1dde264c2ac16a96bb7982397f3059fd1d40d4bff1fda547c79719bd86e9e 0x2d71d1e8bab4a72df941aeaeb36e69932621a085353e97cb5b89b8d1043f5d9167aaf3b372456bee898e6c8e6adc0086c1f44d833ca4ee24563df35b3b99a521610d9b01d93bf328a6f2bf4a1322cc3db83eb78f44e3a3d0f43387436e20a2cbfbc4857369522d1711ed98f568bfe74004cbb930c24e109678f51ec15daf1a0f720d3bfb47571e4339b6f18f3ce964b26d6def18d = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_94 : PLift (MO239499.linkOKN p1224_94 p1224_95 0x231d8245ccdc295cf1cc3011e57aeebbf02331a86d34b138167e3b9bf8c8ee38fe8bb20352898fb3e59e83e5a5e3ea9695219851e33512d0cefddebedc6e740d9cbec15c928f16d1595fdda283de75f1900443f354844be79139601fead76c7d97a359886f52814e0426800e685f879170ca204789e9f76b792d563cdeb6c2ff9f64993e0b67a6b80cee6a82ba619fa54c897 0x9ae821b19a794059c63d68da007c982af47909df8d3fb7a8213ae00baaf1ba77b3fbc9853de4e8e2fb20bae1a6b6fc9018cc69a82b08fa71a37873014485f32194139ece772a6a7d03809356942fe4af1fee5b3764766454e2b7cf9984bd8768f0c68ee60c132ff5a60e51da4f551328aae2305b75a5e5732fe0c07ed578b679aea43deaffa4b7779a4073da5e05245a2a8e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_95 : PLift (MO239499.linkOKN p1224_95 p1224_96 0x42bfdb654282f4c12ef4fd72fd42964911e3e07172eec310c69444533f474e0c1da9c816a78667d50e7364cefec7c918616a91bc1201f6a05f1dc38dbb5ce7d92057158faf66dd6f7630b2f6625600c8a67f19bb701a60d0e30e194db35283b95012a84f04205e42302c1afd5f795f425b87d303d8380d945d58c1f60b89b27992bae90479f2a31b9a55f2ebf6 0x2ba45b12bbdcbf9b10892d0d17b45d52e898616f472efc012c0e2815cc7431f519190b5beb88a0a24518793627e54e90941dd7e21bdda9c21d7cafa5c9985da06b440ec38cf2a3a35a8bff57ad650afdf43459eaeed9e9139f662f53ad4b864c2a36988868f8f53ee509e67facc77540d4c8e550dee620d3c859eee1b30b82b7bcd28571479274a97ca4f73940 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_96 : PLift (MO239499.linkOKN p1224_96 p1224_97 0x69bad3be129c3d0b15d838ea83c6303c7a71cf43e45dc3212b3343f91f4c0b4c02655634a67cb804ee064a70caba59d39d658c2c1e9b48d28b31fa66e05c156341754123c9e3baff78e4300d5742e1a123f8464e3f53fc5acfee1782049113f19c49284c8a01421e0a40e409336ea79a6b85071614e1a7a91cbe505d21f40fafa0ae57cb8d7aae7966 0x59d4572c54dcdd8aa4cb4f189a316394d02221c16ebae39f4c15d6c79600bffca1f36151062185460ddffdcf3df5e6bd1f423b7fbeb97ecbc7f7f030ba14345ea2b14b0baa6e731913e01cb966f072779da84093f24767f7c7a1c2918e2c066873adaf46d92e05180be1e67a2c5ad7245b0626e34fd60e7fffd0bd3f3872e487120ffed5e87e483e6f = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_97 : PLift (MO239499.linkOKN p1224_97 p1224_98 0x10b93d3ca17e794d15d018270ae1038269da9b848455c431014155860038699d76efbb1deee13021203d0c4f337aae2882c5bf5918dece934f9a118a6620a8d0d4c7b6c4852371fbbede2321f11b474d820b4f145c56fc8592f7c947d9d1894a59c9a0367947156d3ea5d76e20247e31c3bbb1647c42c0dabb53942754e2c598f59c391fb 0x11acea118c83112390898229727bb4687058df5e83254e3ac2ee6ddd30780fc9ea030b132ab8fcd9f15f7123dfdabbf70bf8a1e54de328c14928ded35938a9056170870bbdd0fae2b939120538d4244c40c017f5db5fc97642ae0b36cd059898a4a033161c84ca8c1717fa3173f3ea7c6f7ceb9f3b658206feb0e38eb01d76d72500acd73 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_98 : PLift (MO239499.linkOKN p1224_98 p1224_99 0x91401e447ba27076972233a30195531516336cf56b7e8436b9ef4e23f8f4d50136505a5137317667b0bf22fdb9370edae997a2eb3365a860f899f11244f243b223f567ccd52430e36b4a86e1e47f80c8c97a38793863753411c22dd5690ad895213fc4e24caebc54fa11bb9e74b19329c1a1225e590371dc0f87959 0x2db227ae52073367d33c6407fba950ae22ea46fe0710c15afb0986be168618ed2ac474109e045937da1756143f74dee38c26cb4f9424b0ca9f9c37ae980d5d563df24dc2e8f7fb75bdd1b0bc143695d9f17fa1f45e2b347455ea3999b31a3cc256145640809612a4af6572c3fbfa42716bd06f0a410a82de29505f41 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_99 : PLift (MO239499.linkOKN p1224_99 p1224_100 0x159a015f1c596a8514e2ff0fd654e121b59ea0bf8ca7baf1dea2bbab1009cd2c3081cb85525ece7f3a403c3265136642f6e8bee7305eec2b84a5a23b7121d31d1a3cb45bb3ef26d8048dc515b3439b2b20bf133db5930e47f67d64e103e6e50816a5c23fd3e19da83ce67d20a4890c7b03b30b225c7caff7653 0x25aef5d513ab53efe5f09ae361a1bf911238edb0756c2effbe22e97eb79e739215e846a7f9ea57e8c0c33377737060a863fee8af5071bb87f8613be4c2e1bc1a5d76514f726b0a01f32e2d56cdfb1447c1e64cbc17ad6c0e10879e44b5309a603af8ffcd30fcb55b0d0f0af979976723e1373a45a9527ddf881 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_100 : PLift (MO239499.linkOKN p1224_100 p1224_101 0x5d37906bf90df0518cfd0c14e0b0ac1f8a2662f3aead518334c81e81a83ef68b402c5d22b628af424aba70966198c5bcb1b35e111ed4684b96536b775c4ed2dd982b9c60b114d58234da9be02df4824e172586a9bd7a5b19ccd995bba179f09192629c2154c10ee93877442a0305e41b9cdbd865e8b0 0x5dd7f04e42cc1855cfd4bceb3498ef55b77196253ae59c44c5642f0fcdd60b53572b2ab1525c37411bb6b0fb639f6ff4c8e59fc8a1fc9c6d7c3a3ae72fa028ab2c35af21d64952fc54c82c64b9577dbd12ae0225f0a11bab7893346024ef8f6c1e0f3323f0f0d760553543a3895a47ded6c444cde00e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_101 : PLift (MO239499.linkOKN p1224_101 p1224_102 0x6fb02bfe9a66c6568e3fac8b487e9df34a98a6f2563546e440d2359944d50f0315055a7d83169ec811383be2fefeb710fff01db306db8bc3e72fa7857472204e5ddc65e789bcff9a717d3ebdbb8b85ffdc4c44cb55e5a33adac5fea7953babeb6050e1ffd0bad07e2f6693e20ee73c45b5 0x52494ded21d16bbdfc6c9f428d47d088c15a05fbefcb59952b73749f958e8ce4a8150de2f350c384219ec522a9dca9460990ad2c3b973deeebced6e7840ba28db9c3cfa0945d2ba5c4ac5f5f28cf29ea5121791f0c995bc111f4fbbbd6f6b2290cf3374be4a1b4a37256f0edf94194b0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_102 : PLift (MO239499.linkOKN p1224_102 p1224_103 0x8766609f3e1854e9aaf5721ccf4f65286cfa4556eeda7a26cb909a06f3cd7a81770155c45955f8fecbe1784142dc60932393513bab7270948a63b683ff460f003569393b37087efd593cb9583cc3a0f5b906bcee75211b783a83ee49d73779ca50c2c80723e4908aa8ba29c9 0x1326b698bfb5bc49e1311e7214c323e05e5349feca5de602640e15e8c914492391d6035e978291b8eb84fa4471d7b28fff896b5af81eb5f65939cd52c10a464df29a9fca048c625bd5c280e1b94f094b6714206e90aa7ba2c5b6a78cfc275b36a268a053bef770b472db2802e = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_103 : PLift (MO239499.linkOKN p1224_103 p1224_104 0x38913d754cdf704de749dfad6e55edb02a2324d29f9039cbc2a23cdf161a2a58f09546cb0613e51e0378f4196640e583bea8bc01bd8886a0e5a40297d2a2589173c356f8c20430bf3ec6713bf11eb755921aaf5bbf262f8d3db7457c9fa195e9bbea2a5a6c062 0x2b7887490078cd7dcd8c424c5288d354e0e700c7bbefacec7ec2c8b66c5377afaa3c9a85c8eba4364beb8688ce9cbb4ab538117b92b82d62f258a4bd2b3362d7f50369f255c52992502fa08f0a7f008040b37e4b8b219b3a8ba185c4d1acb37255e01310190c7 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_104 : PLift (MO239499.linkOKN p1224_104 p1224_105 0x2952655e68151ce1b30b7a248c9cbd4a0ede378727f4e948cdde81a7e07ce5a00c33a4791cb3422dd580a9e4b18ab4830cf5fb06aa9ac97493fdf1f195919cc1636fdcad9cd5323663a2c523d1d8a615a48902f279f17e2639018b21b91cadd4d7e97860d 0x4d6c40847690c58b3961092eef3495a7b6f5dcb02ad798d5cd9f3aaeb49ab170cb31211593610febd7f03cd684d99228e322c7fe34029d1e40212c0f937399e66f0dbfcc877e0efc654506811bec27518580d1671f627ee1a1c7fe5a4807345c11cb3691 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_105 : PLift (MO239499.linkOKN p1224_105 p1224_106 0x9d911952705dd131d6563e4dde95135bcbe6c92443417dcd49935b2fcdc93dceaf12233b47ad936cd51638987fd9f8823d058a817738bfdd8aaf22d82c428fc07344f0db3020c1f018195f5d636d779e158035d125daa51e8ec72d5421106f1fd5 0x4b2c70fa92c1620b7061e3eb475f0204f295dbcabf21e985bf6f3b8ec65c236ebb4650e3ed0a560ba7fdd11530abb3b80b6d3a9f524bb7d6a797a63453a491dc4f5dcb8102487ceb13b4113629a585b836eec504db501f1a068427994dda0449b3 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_106 : PLift (MO239499.linkOKN p1224_106 p1224_107 0x17ac129308474c2b52c7d7b355fd7120891048d7d6503f47c345a41ce6847887d3f9e07785ca72fa6a57f1fb5d90404dd8a72b56778b3bce084a6df821caf64ff53b648066ec868355c1e92f8aeea17f8ba0bd00524a4ab7b49844d3e6 0x242ab8ccb84478960fdd5481bd644b6ad817f5095eb4f8e53f880db420bd678eeb4d859eeae058b1694730467ab59ca43e8c5788d846164fc3e29a394ac7c1c7cab94b09848b1f78346cb5d77dd07fd37ddedce401e3b4d8e4f9f18660 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_107 : PLift (MO239499.linkOKN p1224_107 p1224_108 0x136e0e37ac203fcff4f66eafdb0d0fba63d26ae6310ff900136f7453e184fb76f885776b7aef07e8bb91bd136b63865378a150d31bcd2bb6429ef20d8b6d6ae8b26ccd89c70dcc442d324c98a50b99dc4f9adb066ae5229b 0x1441e0c5144b54aaccad5e9f44c78b845679eb8d93db800c867976a837ea611387eb4d7a5891a1271db04ac49657992c2ef38ee97704a898e44460f8a4c648045a331af558bbca5f9c1d899b398525e243fbec4c77fffc32 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_108 : PLift (MO239499.linkOKN p1224_108 p1224_109 0x80c137b7843db73fab7583a5c873389da4dd8d0d668b5a35ae2866048fa5acf6f55dfcecb1a0de4139159fce43296e92c0b7942a7fcee019468854060a2c957f5c348b834e22eacc0975a45cbe5505d86c 0x33b2aef1db4d4881108e1379ea963bf8a209d77e558d745116a61e02e795c3d4001c75c779d68307eaa228a82ee624fa2c58399e7ef8be2add47cd2d90642afce48a6a01708b897b0cc903b2f7e4609c74 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_109 : PLift (MO239499.linkOKN p1224_109 p1224_110 0xb4acb64229fb3f3d3768003ff0bb3f5ebeffba8aec2e641e3130c6617174fddad013d2866e2179c07fd0353e8e911320ad8e10b70bf600266050324a7c7659d7d2ef87ed8aaaa1ecccd7dff810f 0x6cf83fdcfaef4f703955d25d2555f0c1a24c6467ec3cc14db35887256ef5cbd83d3242edff6c7b5df8aacb096412a8e80d0368ddc04c83a099a0937a6f0f1ce12def1f16c6848976be968e84047 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_110 : PLift (MO239499.linkOKN p1224_110 p1224_111 0 0x61d77908417d4a823f88d5393a6e9a9942d5018539ab4c910c0bb8574e7749dcd944b099c2a39a70757175e5d54499e1829f982c350f41ce1edcf43906a10ff807d087c5e6e765aa4 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_111 : PLift (MO239499.linkOKN p1224_111 p1224_112 0x1d91d81117072cb05765f1b1f817f0fb9fb6b323461abd5b287430271cd15e923c34545b295105c9063043ab2288f926871a3b46e7bc1b6f2402b7272c4b9bd80a4cc4d71f 0x2f643503ef91bd84b0dcd0a11644727d4471f3414307a53c78f01b1ab295c03fc06440b2bb3e9227fd11dd8a06c61b46b145731a2ef284fe7733daa5a155741fa2453140ec = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_112 : PLift (MO239499.linkOKN p1224_112 p1224_113 0x5bc46f7c86843b52dec6d6df62d93a3f9eb10113f93f4ced44ccfc385c1ae21bb9a3ce6ad93b5fcb4eb71f13d8e8bdd2c48385042f68660be11a4a7935d72af 0x3242c8575a3bd95faef2bd2171902d4dc9a64208e78e74b078f8b7b2ae009cb8d5b08bf280f277a0496828bdb65ff0c65fccf648b6b3ca87d2717e0b780541c = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_113 : PLift (MO239499.linkOKN p1224_113 p1224_114 0xa477b9446cc012ddb21b0c401e56f243970234f378f57ce2658e970dba140f24c5be931516cdb9f1e69a1450c58aa9c061909c4e9539783441677d 0x6ab292c54c1ca4df16c046d00705be9db900fbb610b2ea38a52ec37059f3bc0b90a5d1ea678009e726688d69a822c72c42b82e33b05de1166ad4a6 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def l1224_114 : PLift (MO239499.linkOKN p1224_114 p1224_115 0x21babb2565615cf88421bafeedaed22a47e06621607612fc951e06f1a2d5af87589c3a7b3e29bd81251235f63576ad9b221f5f6c4 0x4695cb1d31bec0b46cf209fc5ba996bbca1dad87c55f21fd5585339f0fc7d932cc05149dfbf62cb318474960ac769ee27cd51c31 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def tail1224 : PLift (ecppChainOK p1224_115 [(0x1b121a2d17831005c2b6b006c9dd97c7ceb547f4308e0ff048216cc9640d2601c32fe69a853, 0x191b1239a1f2bc774e884e9042a83005a6640ae6c09c60396124c17c5c3ad7fb9f4964d9e97430b86a85113aeaedb, 0x22505230a19e164b40e23ad8e9f66c0fea2f400d15bbe5a3519f8ead0712196f70fe689e21f672744b688d65d6398), (0x10cbb2b85c731a0ff3f918c48e9f0ba44b7d29064a23e91052f60a503f2619, 0xbefe2e039c4494cc22d27e5e40cdcb909a20c816b5cfa309314e8282f97e4974ed24b8e528, 0x18fb7e78f4ec26a4bc8a2b72c19680fee6d525dc9b0359c6974e7e78a4159ccd990ca9b4af4), (0x67168a2edc93579315758380ad00885944454fedc5a0b5, 0xe625cb20c944cc3d8cf49ff34392edeb629515ac8231a4789ee36cdad0d66, 0xecf7f9c66403d4b8c65f25914e6806ed36b4b9e6bbf6a03e11266cee56706), (0x2485a6019ecdbc8cdaa8b83fc6d, 0x537aadf395abd82eeb98a356a2f6cd44eb75953460c317, 0x148e3b693b1f92891c43ad7093ee68d931faf6c0297a6e), (0x5b76cb099a7e71, 0x157318b40119a3578796dd6ae77, 0x21d44a64d19250b5485781389c7), (808912777, 0, 0x15429462e15369), (953917, 89506734, 289483619)] = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def start1224 : PLift (ecppStartOK 1224 3 249 5 = true) := ⟨by decide +kernel⟩
theorem prime1224 : p1224_0.Prime := by
  have h115 : p1224_115.Prime := ecppChain_sound _ _ tail1224.down
  have h114 : p1224_114.Prime := MO239499.linkN h115 _ _ l1224_114.down
  have h113 : p1224_113.Prime := MO239499.linkN h114 _ _ l1224_113.down
  have h112 : p1224_112.Prime := MO239499.linkN h113 _ _ l1224_112.down
  have h111 : p1224_111.Prime := MO239499.linkN h112 _ _ l1224_111.down
  have h110 : p1224_110.Prime := MO239499.linkN h111 _ _ l1224_110.down
  have h109 : p1224_109.Prime := MO239499.linkN h110 _ _ l1224_109.down
  have h108 : p1224_108.Prime := MO239499.linkN h109 _ _ l1224_108.down
  have h107 : p1224_107.Prime := MO239499.linkN h108 _ _ l1224_107.down
  have h106 : p1224_106.Prime := MO239499.linkN h107 _ _ l1224_106.down
  have h105 : p1224_105.Prime := MO239499.linkN h106 _ _ l1224_105.down
  have h104 : p1224_104.Prime := MO239499.linkN h105 _ _ l1224_104.down
  have h103 : p1224_103.Prime := MO239499.linkN h104 _ _ l1224_103.down
  have h102 : p1224_102.Prime := MO239499.linkN h103 _ _ l1224_102.down
  have h101 : p1224_101.Prime := MO239499.linkN h102 _ _ l1224_101.down
  have h100 : p1224_100.Prime := MO239499.linkN h101 _ _ l1224_100.down
  have h99 : p1224_99.Prime := MO239499.linkN h100 _ _ l1224_99.down
  have h98 : p1224_98.Prime := MO239499.linkN h99 _ _ l1224_98.down
  have h97 : p1224_97.Prime := MO239499.linkN h98 _ _ l1224_97.down
  have h96 : p1224_96.Prime := MO239499.linkN h97 _ _ l1224_96.down
  have h95 : p1224_95.Prime := MO239499.linkN h96 _ _ l1224_95.down
  have h94 : p1224_94.Prime := MO239499.linkN h95 _ _ l1224_94.down
  have h93 : p1224_93.Prime := MO239499.linkN h94 _ _ l1224_93.down
  have h92 : p1224_92.Prime := MO239499.linkN h93 _ _ l1224_92.down
  have h91 : p1224_91.Prime := MO239499.linkN h92 _ _ l1224_91.down
  have h90 : p1224_90.Prime := MO239499.linkN h91 _ _ l1224_90.down
  have h89 : p1224_89.Prime := MO239499.linkN h90 _ _ l1224_89.down
  have h88 : p1224_88.Prime := MO239499.linkN h89 _ _ l1224_88.down
  have h87 : p1224_87.Prime := MO239499.linkN h88 _ _ l1224_87.down
  have h86 : p1224_86.Prime := MO239499.linkN h87 _ _ l1224_86.down
  have h85 : p1224_85.Prime := MO239499.linkN h86 _ _ l1224_85.down
  have h84 : p1224_84.Prime := MO239499.linkN h85 _ _ l1224_84.down
  have h83 : p1224_83.Prime := MO239499.linkN h84 _ _ l1224_83.down
  have h82 : p1224_82.Prime := MO239499.linkN h83 _ _ l1224_82.down
  have h81 : p1224_81.Prime := MO239499.linkN h82 _ _ l1224_81.down
  have h80 : p1224_80.Prime := MO239499.linkN h81 _ _ l1224_80.down
  have h79 : p1224_79.Prime := MO239499.linkN h80 _ _ l1224_79.down
  have h78 : p1224_78.Prime := MO239499.linkN h79 _ _ l1224_78.down
  have h77 : p1224_77.Prime := MO239499.linkN h78 _ _ l1224_77.down
  have h76 : p1224_76.Prime := MO239499.linkN h77 _ _ l1224_76.down
  have h75 : p1224_75.Prime := MO239499.linkN h76 _ _ l1224_75.down
  have h74 : p1224_74.Prime := MO239499.linkN h75 _ _ l1224_74.down
  have h73 : p1224_73.Prime := MO239499.linkN h74 _ _ l1224_73.down
  have h72 : p1224_72.Prime := MO239499.linkN h73 _ _ l1224_72.down
  have h71 : p1224_71.Prime := MO239499.linkN h72 _ _ l1224_71.down
  have h70 : p1224_70.Prime := MO239499.linkN h71 _ _ l1224_70.down
  have h69 : p1224_69.Prime := MO239499.linkN h70 _ _ l1224_69.down
  have h68 : p1224_68.Prime := MO239499.linkN h69 _ _ l1224_68.down
  have h67 : p1224_67.Prime := MO239499.linkN h68 _ _ l1224_67.down
  have h66 : p1224_66.Prime := MO239499.linkN h67 _ _ l1224_66.down
  have h65 : p1224_65.Prime := MO239499.linkN h66 _ _ l1224_65.down
  have h64 : p1224_64.Prime := MO239499.linkN h65 _ _ l1224_64.down
  have h63 : p1224_63.Prime := MO239499.linkN h64 _ _ l1224_63.down
  have h62 : p1224_62.Prime := MO239499.linkN h63 _ _ l1224_62.down
  have h61 : p1224_61.Prime := MO239499.linkN h62 _ _ l1224_61.down
  have h60 : p1224_60.Prime := MO239499.linkN h61 _ _ l1224_60.down
  have h59 : p1224_59.Prime := MO239499.linkN h60 _ _ l1224_59.down
  have h58 : p1224_58.Prime := MO239499.linkN h59 _ _ l1224_58.down
  have h57 : p1224_57.Prime := MO239499.linkN h58 _ _ l1224_57.down
  have h56 : p1224_56.Prime := MO239499.linkN h57 _ _ l1224_56.down
  have h55 : p1224_55.Prime := MO239499.linkN h56 _ _ l1224_55.down
  have h54 : p1224_54.Prime := MO239499.linkN h55 _ _ l1224_54.down
  have h53 : p1224_53.Prime := MO239499.linkN h54 _ _ l1224_53.down
  have h52 : p1224_52.Prime := MO239499.linkN h53 _ _ l1224_52.down
  have h51 : p1224_51.Prime := MO239499.linkN h52 _ _ l1224_51.down
  have h50 : p1224_50.Prime := MO239499.linkN h51 _ _ l1224_50.down
  have h49 : p1224_49.Prime := MO239499.linkN h50 _ _ l1224_49.down
  have h48 : p1224_48.Prime := MO239499.linkN h49 _ _ l1224_48.down
  have h47 : p1224_47.Prime := MO239499.linkN h48 _ _ l1224_47.down
  have h46 : p1224_46.Prime := MO239499.linkN h47 _ _ l1224_46.down
  have h45 : p1224_45.Prime := MO239499.linkN h46 _ _ l1224_45.down
  have h44 : p1224_44.Prime := MO239499.linkN h45 _ _ l1224_44.down
  have h43 : p1224_43.Prime := MO239499.linkN h44 _ _ l1224_43.down
  have h42 : p1224_42.Prime := MO239499.linkN h43 _ _ l1224_42.down
  have h41 : p1224_41.Prime := MO239499.linkN h42 _ _ l1224_41.down
  have h40 : p1224_40.Prime := MO239499.linkN h41 _ _ l1224_40.down
  have h39 : p1224_39.Prime := MO239499.linkN h40 _ _ l1224_39.down
  have h38 : p1224_38.Prime := MO239499.linkN h39 _ _ l1224_38.down
  have h37 : p1224_37.Prime := MO239499.linkN h38 _ _ l1224_37.down
  have h36 : p1224_36.Prime := MO239499.linkN h37 _ _ l1224_36.down
  have h35 : p1224_35.Prime := MO239499.linkN h36 _ _ l1224_35.down
  have h34 : p1224_34.Prime := MO239499.linkN h35 _ _ l1224_34.down
  have h33 : p1224_33.Prime := MO239499.linkN h34 _ _ l1224_33.down
  have h32 : p1224_32.Prime := MO239499.linkN h33 _ _ l1224_32.down
  have h31 : p1224_31.Prime := MO239499.linkN h32 _ _ l1224_31.down
  have h30 : p1224_30.Prime := MO239499.linkN h31 _ _ l1224_30.down
  have h29 : p1224_29.Prime := MO239499.linkN h30 _ _ l1224_29.down
  have h28 : p1224_28.Prime := MO239499.linkN h29 _ _ l1224_28.down
  have h27 : p1224_27.Prime := MO239499.linkN h28 _ _ l1224_27.down
  have h26 : p1224_26.Prime := MO239499.linkN h27 _ _ l1224_26.down
  have h25 : p1224_25.Prime := MO239499.linkN h26 _ _ l1224_25.down
  have h24 : p1224_24.Prime := MO239499.linkN h25 _ _ l1224_24.down
  have h23 : p1224_23.Prime := MO239499.linkN h24 _ _ l1224_23.down
  have h22 : p1224_22.Prime := MO239499.linkN h23 _ _ l1224_22.down
  have h21 : p1224_21.Prime := MO239499.linkN h22 _ _ l1224_21.down
  have h20 : p1224_20.Prime := MO239499.linkN h21 _ _ l1224_20.down
  have h19 : p1224_19.Prime := MO239499.linkN h20 _ _ l1224_19.down
  have h18 : p1224_18.Prime := MO239499.linkN h19 _ _ l1224_18.down
  have h17 : p1224_17.Prime := MO239499.linkN h18 _ _ l1224_17.down
  have h16 : p1224_16.Prime := MO239499.linkN h17 _ _ l1224_16.down
  have h15 : p1224_15.Prime := MO239499.linkN h16 _ _ l1224_15.down
  have h14 : p1224_14.Prime := MO239499.linkN h15 _ _ l1224_14.down
  have h13 : p1224_13.Prime := MO239499.linkN h14 _ _ l1224_13.down
  have h12 : p1224_12.Prime := MO239499.linkN h13 _ _ l1224_12.down
  have h11 : p1224_11.Prime := MO239499.linkN h12 _ _ l1224_11.down
  have h10 : p1224_10.Prime := MO239499.linkN h11 _ _ l1224_10.down
  have h9 : p1224_9.Prime := MO239499.linkN h10 _ _ l1224_9.down
  have h8 : p1224_8.Prime := MO239499.linkN h9 _ _ l1224_8.down
  have h7 : p1224_7.Prime := MO239499.linkN h8 _ _ l1224_7.down
  have h6 : p1224_6.Prime := MO239499.linkN h7 _ _ l1224_6.down
  have h5 : p1224_5.Prime := MO239499.linkN h6 _ _ l1224_5.down
  have h4 : p1224_4.Prime := MO239499.linkN h5 _ _ l1224_4.down
  have h3 : p1224_3.Prime := MO239499.linkN h4 _ _ l1224_3.down
  have h2 : p1224_2.Prime := MO239499.linkN h3 _ _ l1224_2.down
  have h1 : p1224_1.Prime := MO239499.linkN h2 _ _ l1224_1.down
  have h0 : p1224_0.Prime := MO239499.linkN h1 _ _ l1224_0.down
  exact h0

set_option maxHeartbeats 0 in
def comp1224_7 : PLift (compOK (Nv 1224 7) 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def comp1224_9 : PLift (compOK (Nv 1224 9) 0 = true) := ⟨by decide +kernel⟩

theorem solve_range (n : ℕ) (hn1 : 1223 < n) (hn2 : n ≤ 1325) (d : ℕ)
    (hd : d = 3 ∨ d = 7 ∨ d = 9) (hp : (Nv n d).Prime) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d' : ℕ, n - 1 ≤ (Nat.digits 10 q).count d') ∧
      q < Nv n d := by
  by_cases h1224 : n = 1224
  · subst h1224
    rcases hd with rfl | rfl | rfl
    · exact ecppStart_sound 1224 3 249 5 start1224.down prime1224
    · exact absurd hp (comp_sound _ _ comp1224_7.down)
    · exact absurd hp (comp_sound _ _ comp1224_9.down)
  by_cases hc0 : n < 1230
  · exact absurd hp (chunk_sound 1225 5 ws0 chk0.down n d (by omega) hc0 hd)
  by_cases hc1 : n < 1235
  · exact absurd hp (chunk_sound 1230 5 ws1 chk1.down n d (by omega) hc1 hd)
  by_cases hc2 : n < 1240
  · exact absurd hp (chunk_sound 1235 5 ws2 chk2.down n d (by omega) hc2 hd)
  by_cases hc3 : n < 1245
  · exact absurd hp (chunk_sound 1240 5 ws3 chk3.down n d (by omega) hc3 hd)
  by_cases hc4 : n < 1250
  · exact absurd hp (chunk_sound 1245 5 ws4 chk4.down n d (by omega) hc4 hd)
  by_cases hc5 : n < 1255
  · exact absurd hp (chunk_sound 1250 5 ws5 chk5.down n d (by omega) hc5 hd)
  by_cases hc6 : n < 1260
  · exact absurd hp (chunk_sound 1255 5 ws6 chk6.down n d (by omega) hc6 hd)
  by_cases hc7 : n < 1265
  · exact absurd hp (chunk_sound 1260 5 ws7 chk7.down n d (by omega) hc7 hd)
  by_cases hc8 : n < 1270
  · exact absurd hp (chunk_sound 1265 5 ws8 chk8.down n d (by omega) hc8 hd)
  by_cases hc9 : n < 1275
  · exact absurd hp (chunk_sound 1270 5 ws9 chk9.down n d (by omega) hc9 hd)
  by_cases hc10 : n < 1280
  · exact absurd hp (chunk_sound 1275 5 ws10 chk10.down n d (by omega) hc10 hd)
  by_cases hc11 : n < 1285
  · exact absurd hp (chunk_sound 1280 5 ws11 chk11.down n d (by omega) hc11 hd)
  by_cases hc12 : n < 1290
  · exact absurd hp (chunk_sound 1285 5 ws12 chk12.down n d (by omega) hc12 hd)
  by_cases hc13 : n < 1295
  · exact absurd hp (chunk_sound 1290 5 ws13 chk13.down n d (by omega) hc13 hd)
  by_cases hc14 : n < 1300
  · exact absurd hp (chunk_sound 1295 5 ws14 chk14.down n d (by omega) hc14 hd)
  by_cases hc15 : n < 1305
  · exact absurd hp (chunk_sound 1300 5 ws15 chk15.down n d (by omega) hc15 hd)
  by_cases hc16 : n < 1310
  · exact absurd hp (chunk_sound 1305 5 ws16 chk16.down n d (by omega) hc16 hd)
  by_cases hc17 : n < 1315
  · exact absurd hp (chunk_sound 1310 5 ws17 chk17.down n d (by omega) hc17 hd)
  by_cases hc18 : n < 1320
  · exact absurd hp (chunk_sound 1315 5 ws18 chk18.down n d (by omega) hc18 hd)
  by_cases hc19 : n < 1325
  · exact absurd hp (chunk_sound 1320 5 ws19 chk19.down n d (by omega) hc19 hd)
  exact absurd hp (chunk_sound 1325 1 ws20 chk20.down n d (by omega) (by omega) hd)

end A241100C

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 d hd hp
  have hS : (∑ j ∈ Finset.range (n - 1), 10 ^ j) = (10 ^ (n - 1) - 1) / 9 := by
    have := A241100P.geom (n - 1)
    omega
  rw [hS] at hp ⊢
  exact A241100C.solve_range n hn1 hn2 d hd hp
