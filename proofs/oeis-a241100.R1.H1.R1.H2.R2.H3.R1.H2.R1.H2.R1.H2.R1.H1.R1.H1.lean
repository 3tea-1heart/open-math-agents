import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Pampasgras, @Cameron-Lyons, @survexman, @Alienchisel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0940c95fbce/proofs/oeis-a241100.R1.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb3f572b7cd/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- For each n with 250 < n <= 300 the file names one prime q_n with n digits: all digits 1 except
-- one digit e at place j (leading digit 1, so q_n < 2 * 10^(n-1)), contradicting the premise of H3.
-- Primality is certified by combined (N - 1, N + 1) BLS certificates and CM-ECPP chains (MO239499.linkOK),
-- checked in the kernel (decide +kernel) via fuel-bounded powMod, ppow, oddNoDiv, and projective EC arithmetic.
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


namespace A241100BLS

open QuadraticAlgebra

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

/-- Fuel-bounded power in `Z[sqrt D] / N`: `(a1 + a2 sqrt D) * (b1 + b2 sqrt D) ^ e`. -/
def ppow (N D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, a1, a2 => (a1 % N, a2 % N)
  | fuel + 1, b1, b2, e, a1, a2 =>
    match e == 0 with
    | true => (a1 % N, a2 % N)
    | false =>
      match e % 2 == 1 with
      | true =>
        ppow N D fuel ((b1 * b1 + D * (b2 * b2)) % N) ((b1 * b2 + b2 * b1) % N) (e / 2)
          ((a1 * b1 + D * (a2 * b2)) % N) ((a1 * b2 + a2 * b1) % N)
      | false =>
        ppow N D fuel ((b1 * b1 + D * (b2 * b2)) % N) ((b1 * b2 + b2 * b1) % N) (e / 2) a1 a2

theorem castmod {K : Type*} [CommRing K] (N : ℕ) (hN : ((N : ℕ) : K) = 0) (m : ℕ) :
    ((m % N : ℕ) : K) = (m : K) := by
  conv_rhs => rw [← Nat.div_add_mod m N]
  rw [Nat.cast_add, Nat.cast_mul, hN, zero_mul, zero_add]

theorem pm {K : Type*} [CommRing K] (w : K) (D : ℕ) (hw : w * w = ((D : ℕ) : K))
    (x1 x2 y1 y2 : ℕ) :
    ((x1 * y1 + D * (x2 * y2) : ℕ) : K) + ((x1 * y2 + x2 * y1 : ℕ) : K) * w =
      ((x1 : K) + (x2 : K) * w) * ((y1 : K) + (y2 : K) * w) := by
  push_cast
  linear_combination (-(x2 : K) * (y2 : K)) * hw

theorem ppow_eq {K : Type*} [CommRing K] (w : K) (N D : ℕ) (hw : w * w = ((D : ℕ) : K))
    (hN : ((N : ℕ) : K) = 0) : ∀ fuel b1 b2 e a1 a2, e < 2 ^ fuel →
    (((ppow N D fuel b1 b2 e a1 a2).1 : ℕ) : K) + (((ppow N D fuel b1 b2 e a1 a2).2 : ℕ) : K) * w =
      ((a1 : K) + (a2 : K) * w) * ((b1 : K) + (b2 : K) * w) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b1 b2 e a1 a2 he
    have : e = 0 := by simpa using he
    subst this
    simp [ppow, castmod N hN]
  | succ f ih =>
    intro b1 b2 e a1 a2 he
    by_cases h0 : e = 0
    · subst h0; simp [ppow, castmod N hN]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      have hlt : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      by_cases h1 : e % 2 = 1
      · have hb1 : (e % 2 == 1) = true := beq_iff_eq.2 h1
        have he' : e = 2 * (e / 2) + 1 := by omega
        simp only [ppow, hbeq0, hb1]
        have hB : ((b1 : K) + (b2 : K) * w) ^ e =
            (((b1 : K) + (b2 : K) * w) * ((b1 : K) + (b2 : K) * w)) ^ (e / 2) *
              ((b1 : K) + (b2 : K) * w) := by
          conv_lhs => rw [he']
          rw [pow_succ, pow_mul, pow_two]
        rw [ih _ _ _ _ _ hlt, castmod N hN, castmod N hN, castmod N hN, castmod N hN,
          pm w D hw, pm w D hw, hB]
        ring
      · have hb1 : (e % 2 == 1) = false := beq_false_of_ne h1
        have he' : e = 2 * (e / 2) := by omega
        simp only [ppow, hbeq0, hb1]
        have hB : ((b1 : K) + (b2 : K) * w) ^ e =
            (((b1 : K) + (b2 : K) * w) * ((b1 : K) + (b2 : K) * w)) ^ (e / 2) := by
          conv_lhs => rw [he']
          rw [pow_mul, pow_two]
        rw [ih _ _ _ _ _ hlt, castmod N hN, castmod N hN, pm w D hw, hB]

/-- Frobenius on the quadratic algebra over `ZMod q`: a norm-1 element has order dividing
`q - 1` or `q + 1`. -/
theorem frob (q : ℕ) [Fact q.Prime] (hq2 : q % 2 = 1) (D a b : ZMod q) (hD : D ≠ 0)
    (hnorm : a * a = 1 + D * (b * b)) :
    (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (q - 1) = 1 ∨
      (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (q + 1) = 1 := by
  have hαβ : (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) * ⟨a, -b⟩ = 1 := by
    ext
    · simp; linear_combination hnorm
    · simp; ring
  have : CharP (QuadraticAlgebra (ZMod q) D 0) q :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective q
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  have hc : (D ^ (q / 2) - 1) * (D ^ (q / 2) + 1) = 0 := by
    have h1 : D ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hD
    have h2 : q - 1 = q / 2 * 2 := by omega
    rw [h2, pow_mul] at h1
    linear_combination h1
  have hpowD : ∀ k : ℕ, (⟨D, 0⟩ : QuadraticAlgebra (ZMod q) D 0) ^ k = ⟨D ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => ext <;> simp
    | succ k ih => rw [pow_succ, ih]; ext <;> simp [pow_succ]
  have hww : (⟨0, 1⟩ : QuadraticAlgebra (ZMod q) D 0) * ⟨0, 1⟩ = ⟨D, 0⟩ := by ext <;> simp
  have hwk : ∀ k : ℕ, (⟨0, 1⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (2 * k + 1) = ⟨0, D ^ k⟩ := by
    intro k
    rw [pow_succ, pow_mul, pow_two, hww, hpowD]
    ext <;> simp
  have hwp : (⟨0, 1⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q = ⟨0, D ^ (q / 2)⟩ := by
    have h := hwk (q / 2)
    rw [← hq1] at h
    exact h
  have hc1 : ∀ c : ZMod q, (⟨c, 0⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q = ⟨c, 0⟩ := by
    intro c
    have h := (algebraMap (ZMod q) (QuadraticAlgebra (ZMod q) D 0)).map_pow c q
    rw [ZMod.pow_card] at h
    exact h.symm
  have hαp : (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q = ⟨a, b * D ^ (q / 2)⟩ := by
    have h1 : (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) = ⟨a, 0⟩ + ⟨b, 0⟩ * ⟨0, 1⟩ := by
      ext <;> simp
    rw [h1, add_pow_char, mul_pow, hc1, hc1, hwp]
    ext <;> simp
  rcases mul_eq_zero.1 hc with h | h
  · left
    have h' : D ^ (q / 2) = 1 := sub_eq_zero.1 h
    have hp : (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q = ⟨a, b⟩ := by
      rw [hαp, h', mul_one]
    calc (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (q - 1)
        = (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (q - 1) * (⟨a, b⟩ * ⟨a, -b⟩) := by
          rw [hαβ, mul_one]
      _ = (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ (q - 1 + 1) * ⟨a, -b⟩ := by
          rw [pow_succ, mul_assoc]
      _ = 1 := by rw [show q - 1 + 1 = q by omega, hp, hαβ]
  · right
    have h' : D ^ (q / 2) = -1 := eq_neg_of_add_eq_zero_left h
    have hp : (⟨a, b⟩ : QuadraticAlgebra (ZMod q) D 0) ^ q = ⟨a, -b⟩ := by
      rw [hαp, h']; ext <;> simp
    rw [pow_succ, hp, mul_comm, hαβ]

/-- Product of prime powers `f ^ e`. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington `N - 1` divisibility check (empty list trivially holds). -/
def pockPartOK (p a : ℕ) (fs1 : List (ℕ × ℕ)) : Bool :=
  match fs1 with
  | [] => true
  | _ =>
    ((p - 1) % prodF fs1 == 0) && copChain fs1 &&
      (powMod p 1024 a (p - 1) 1 == 1) &&
      fs1.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pockPart_dvd {p q a : ℕ} {fs1 : List (ℕ × ℕ)} (hp3 : 3 ≤ p) (hbig : p < 2 ^ 1024)
    (hq : q.Prime) (hqp : q ∣ p) (h : pockPartOK p a fs1 = true)
    (hfs : ∀ x ∈ fs1, x.1.Prime) : prodF fs1 ∣ q - 1 := by
  cases fs1 with
  | nil => exact one_dvd _
  | cons y r =>
    simp only [pockPartOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hdiv, hcop⟩, hpow⟩, hall⟩ := h
    have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
      rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
    have : Fact q.Prime := ⟨hq⟩
    have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD q] := fun k hk => by
      rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
    have hapow : (a : ZMod q) ^ (p - 1) = 1 := by
      have h1 : a ^ (p - 1) ≡ 1 [MOD q] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
      push_cast at h2; exact h2
    have hne : (a : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
    have hoq : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one hne
    have hop : orderOf (a : ZMod q) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
    have key : ∀ x ∈ y :: r, x.1 ^ x.2 ∣ q - 1 := by
      intro x hx
      have hg := hall x hx
      obtain ⟨t, ht⟩ := hop
      have hnd : ¬ x.1 ∣ t := by
        rintro ⟨s, rfl⟩
        have hdivk : (p - 1) / x.1 = orderOf (a : ZMod q) * s := by
          rw [ht, show orderOf (a : ZMod q) * (x.1 * s) =
            (orderOf (a : ZMod q) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
        have hone : (a : ZMod q) ^ ((p - 1) / x.1) = 1 := by
          rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
        have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD q] := by
          have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
            push_cast; exact hone
          exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
        have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
        have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD q] := by
          apply Nat.ModEq.add_right_cancel' 1
          rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
            powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
          calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD q] :=
                h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
            _ = 0 + 1 := by ring
        have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
        rw [hg] at h4
        exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
      have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
      have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod q) * t :=
        ht ▸ (pow_dvd_prodF (y :: r) x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
      exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
    exact prodF_dvd _ (y :: r) hcop key

/-- Morrison `N + 1` divisibility check (empty list trivially holds). -/
def lucPartOK (p D u v : ℕ) (fs2 : List (ℕ × ℕ)) : Bool :=
  match fs2 with
  | [] => true
  | _ =>
    ((p + 1) % prodF fs2 == 0) && copChain fs2 && (Nat.gcd D p == 1) &&
      ((u * u) % p == (1 + D * (v * v)) % p) &&
      (ppow p D 1024 u v (p + 1) 1 0 == (1, 0)) &&
      fs2.all (fun x =>
        let r := ppow p D 1024 u v ((p + 1) / x.1) 1 0
        Nat.gcd (Nat.gcd (r.1 + p - 1) r.2) p == 1)

theorem lucPart_dvd {p q D u v : ℕ} {fs2 : List (ℕ × ℕ)} (hp3 : 3 ≤ p) (hbig : p + 1 < 2 ^ 1024)
    (hq : q.Prime) (hq2 : q % 2 = 1) (hqp : q ∣ p) (h : lucPartOK p D u v fs2 = true)
    (hfs : ∀ x ∈ fs2, x.1.Prime) : prodF fs2 ∣ q - 1 ∨ prodF fs2 ∣ q + 1 := by
  cases fs2 with
  | nil => exact Or.inl (one_dvd _)
  | cons y r =>
    simp only [lucPartOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hdiv, hcop⟩, hD⟩, hnorm⟩, hpow⟩, hall⟩ := h
    have : Fact q.Prime := ⟨hq⟩
    have hNp : ((p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p q).2 hqp
    have hDp : ((D : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have h1 : q ∣ D := (ZMod.natCast_eq_zero_iff D q).1 h0
      have h2 := Nat.dvd_gcd h1 hqp
      rw [hD] at h2
      exact hq.one_lt.ne' (Nat.dvd_one.1 h2)
    have hw : (⟨0, 1⟩ : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) * ⟨0, 1⟩ =
        ((D : ℕ) : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) := by ext <;> simp
    have hNK : ((p : ℕ) : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) = 0 := by
      ext <;> simp [hNp]
    have hαeq : ((u : ℕ) : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) +
        ((v : ℕ) : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) * ⟨0, 1⟩ =
        ⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ := by ext <;> simp
    have hev : ∀ k, k < 2 ^ 1024 →
        (((ppow p D 1024 u v k 1 0).1 : ℕ) : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) +
          (((ppow p D 1024 u v k 1 0).2 : ℕ) : QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) *
            ⟨0, 1⟩ =
        (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
          QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) ^ k := by
      intro k hk
      rw [ppow_eq _ p D hw hNK 1024 u v k 1 0 hk, hαeq]
      simp
    have hnormq : ((u : ℕ) : ZMod q) * ((u : ℕ) : ZMod q) =
        1 + ((D : ℕ) : ZMod q) * (((v : ℕ) : ZMod q) * ((v : ℕ) : ZMod q)) := by
      have h1 : u * u ≡ 1 + D * (v * v) [MOD q] := Nat.ModEq.of_dvd hqp hnorm
      have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
      push_cast at h2; exact h2
    have hα1 : (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
        QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) ^ (p + 1) = 1 := by
      rw [← hev (p + 1) hbig, hpow]; simp
    have hop := orderOf_dvd_of_pow_eq_one hα1
    have hord : orderOf (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
          QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) ∣ q - 1 ∨
        orderOf (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
          QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) ∣ q + 1 := by
      rcases frob q hq2 _ _ _ hDp hnormq with h | h
      · exact Or.inl (orderOf_dvd_of_pow_eq_one h)
      · exact Or.inr (orderOf_dvd_of_pow_eq_one h)
    have key : ∀ x ∈ y :: r, x.1 ^ x.2 ∣ orderOf (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
          QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) := by
      intro x hx
      have hg := hall x hx
      obtain ⟨t, ht⟩ := hop
      have hnd : ¬ x.1 ∣ t := by
        rintro ⟨s, rfl⟩
        have hdivk : (p + 1) / x.1 = orderOf (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
            QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) * s := by
          rw [ht, ← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ (hfs x hx).pos]
        have hone : (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
            QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) ^ ((p + 1) / x.1) = 1 := by
          rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
        have hk : (p + 1) / x.1 < 2 ^ 1024 := lt_of_le_of_lt (Nat.div_le_self _ _) hbig
        rw [← hev _ hk] at hone
        have hre := congrArg QuadraticAlgebra.re hone
        have him := congrArg QuadraticAlgebra.im hone
        simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hre him
        have d2 : q ∣ (ppow p D 1024 u v ((p + 1) / x.1) 1 0).2 :=
          (ZMod.natCast_eq_zero_iff _ _).1 him
        have d1 : q ∣ (ppow p D 1024 u v ((p + 1) / x.1) 1 0).1 + p - 1 := by
          apply (ZMod.natCast_eq_zero_iff _ _).1
          rw [Nat.cast_sub (by omega), Nat.cast_add, hre, hNp]; simp
        have h4 := Nat.dvd_gcd (Nat.dvd_gcd d1 d2) hqp
        rw [hg] at h4
        exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
      have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
      have h1 : x.1 ^ x.2 ∣ orderOf (⟨((u : ℕ) : ZMod q), ((v : ℕ) : ZMod q)⟩ :
          QuadraticAlgebra (ZMod q) ((D : ℕ) : ZMod q) 0) * t :=
        ht ▸ (pow_dvd_prodF (y :: r) x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
      exact hcopt.dvd_of_dvd_mul_right h1
    have hFo := prodF_dvd _ (y :: r) hcop key
    exact hord.imp (hFo.trans ·) (hFo.trans ·)

/-- Certify `d` is not a perfect square using floor-sqrt witness `k`: `k^2 < d < (k+1)^2`. -/
def notSqOK (d k : ℕ) : Bool :=
  Nat.blt (k * k) d && Nat.blt d ((k + 1) * (k + 1))

theorem notSq_sound {d k : ℕ} (h : notSqOK d k = true) : ∀ m : ℕ, m * m ≠ d := by
  simp only [notSqOK, Bool.and_eq_true, Nat.blt_eq] at h
  intro m hm
  rcases le_or_gt m k with hmk | hmk
  · have : m * m ≤ k * k := Nat.mul_le_mul hmk hmk
    omega
  · have : (k + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul hmk hmk
    omega

/-- Product of numbers each `≡ 1 (mod F)` is `≡ 1 (mod F)`. -/
theorem mod_one_of_primeFactors {n F : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → F ∣ q - 1) : F ∣ n - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · have hq : n.minFac.Prime := Nat.minFac_prime h1
      have hqp : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_pos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqp) hq.pos
      have hm_lt : n / n.minFac < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hq.one_lt
      have hm_dvd : F ∣ n / n.minFac - 1 :=
        ih (n / n.minFac) hm_lt (by omega) (fun r hr hrd => h r hr (hrd.trans (Nat.div_dvd_of_dvd hqp)))
      have hq_dvd : F ∣ n.minFac - 1 := h n.minFac hq hqp
      obtain ⟨u, hu⟩ := hq_dvd
      obtain ⟨v, hv⟩ := hm_dvd
      have hq1 : n.minFac = F * u + 1 := by have := hq.two_le; omega
      have hm1 : n / n.minFac = F * v + 1 := by omega
      have hprod : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hqp).symm
      rw [hprod, hm1, hq1]
      refine ⟨F * u * v + u + v, ?_⟩
      have : (F * u + 1) * (F * v + 1) = F * (F * u * v + u + v) + 1 := by ring
      omega

/-- Check `S_j^2 < 4*p` or `S_j^2 - 4*p` non-square for `S_j = w + j * M`, `j = 0 .. ks.length - 1`. -/
def notSqSList (p M w : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    (Nat.blt (w * w) (4 * p) || notSqOK (w * w - 4 * p) k) &&
      notSqSList p M (w + M) ks

theorem notSqSList_sound (p M : ℕ) : ∀ (ks : List ℕ) (w j : ℕ),
    notSqSList p M w ks = true → j < ks.length →
    (w + j * M) * (w + j * M) < 4 * p ∨
      ∀ m, m * m ≠ (w + j * M) * (w + j * M) - 4 * p
  | [], _, _, _, hj => absurd hj (by simp)
  | k :: ks, w, 0, h, _ => by
    simp only [notSqSList, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, zero_mul, add_zero] at h ⊢
    exact h.1.imp id (fun hnsq => notSq_sound hnsq)
  | k :: ks, w, j + 1, h, hj => by
    simp only [notSqSList, Bool.and_eq_true] at h
    simp only [List.length_cons] at hj
    have ih := notSqSList_sound p M ks (w + M) j h.2 (by omega)
    have heq : w + (j + 1) * M = w + M + j * M := by ring
    rwa [heq]

/-- Check `d_j^2 + 4*p` non-square for `d_j = d + j * M`, `j = 0 .. ks.length - 1`. -/
def notSqDList (p M d : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => notSqOK (d * d + 4 * p) k && notSqDList p M (d + M) ks

theorem notSqDList_sound (p M : ℕ) : ∀ (ks : List ℕ) (d j : ℕ),
    notSqDList p M d ks = true → j < ks.length →
    ∀ m, m * m ≠ (d + j * M) * (d + j * M) + 4 * p
  | [], _, _, _, hj => absurd hj (by simp)
  | k :: ks, d, 0, h, _ => by
    simp only [notSqDList, Bool.and_eq_true, zero_mul, add_zero] at h ⊢
    exact notSq_sound h.1
  | k :: ks, d, j + 1, h, hj => by
    simp only [notSqDList, Bool.and_eq_true] at h
    simp only [List.length_cons] at hj
    have ih := notSqDList_sound p M ks (d + M) j h.2 (by omega)
    have heq : d + (j + 1) * M = d + M + j * M := by ring
    rwa [heq]

/-- Closing check across 5 BLS modes:
  0 = combined quadratic (`L^2 > p`),
  1 = Pocklington cubic (`F1^3 > p`),
  2 = Morrison cubic (`F2^3 > p`),
  3 = BLS Thm 20 combined cubic S (`M1 = lcm(F1^2, F2)`, `L^2 + p < K * L * M1`),
  4 = BLS Thm 20 combined cubic D (`M2 = lcm(F1, F2^2)`, `p < K * L * M2`). -/
def blsBoundOK (p F1 F2 mode r w : ℕ) (ks1 ks2 : List ℕ) : Bool :=
  let L := F1 * F2 / Nat.gcd F1 F2
  let crtOK := Nat.ble 1 r && Nat.blt r L &&
    ((r - 1) % F1 == 0) && ((r + 1) % F2 == 0) &&
    (Nat.blt r 2 || r == p || p % r != 0)
  match mode with
  | 0 => crtOK && Nat.blt p (L * L)
  | 1 =>
    Nat.blt 1 F1 && Nat.blt p (F1 * F1 * F1) &&
      let R := (p - 1) / F1
      let s := R / F1
      let t := R % F1
      (Nat.blt (t * t) (4 * s) || notSqOK (t * t - 4 * s) (ks1.headD 0))
  | 2 =>
    Nat.blt 2 F2 && Nat.blt p (F2 * F2 * F2) &&
      (F2 - 1 == p || p % (F2 - 1) != 0) &&
      let R := (p + 1) / F2
      let s := R / F2
      let t := R % F2
      notSqOK (t * t + 4 * s) (ks1.headD 0) &&
        (t == 0 || notSqOK ((F2 - t) * (F2 - t) + 4 * (s + 1)) (ks2.headD 0))
  | 3 =>
    let F1sq := F1 * F1
    let M1 := F1sq * F2 / Nat.gcd F1sq F2
    let K := ks1.length
    Nat.blt 2 F2 && crtOK && Nat.blt p (L * L * L) &&
      Nat.blt (L * L + p) (K * L * M1) && Nat.blt w M1 &&
      ((p + 1) % F1sq == w % F1sq) && (w % F2 == 0) &&
      notSqSList p M1 w ks1
  | _ =>
    let F2sq := F2 * F2
    let M2 := F1 * F2sq / Nat.gcd F1 F2sq
    let K := ks1.length
    Nat.blt 2 F2 && crtOK && Nat.blt p (L * L * L) &&
      Nat.blt p (K * L * M2) && Nat.blt w M2 &&
      (w % F1 == 0) && ((w + p - 1) % F2sq == 0) &&
      notSqDList p M2 w ks1 &&
      (if w == 0 then (ks2.length == K - 1 && notSqDList p M2 M2 ks2)
       else (ks2.length == K && notSqDList p M2 (M2 - w) ks2))

/-- Combined `(N - 1, N + 1)` BLS primality test (quadratic + single/combined cubic). -/
def blsOK (p a : ℕ) (fs1 : List (ℕ × ℕ)) (D u v : ℕ) (fs2 : List (ℕ × ℕ))
    (mode r w : ℕ) (ks1 ks2 : List ℕ) : Bool :=
  Nat.ble 3 p && (p % 2 == 1) && Nat.blt (p + 1) (2 ^ 1024) &&
    pockPartOK p a fs1 && lucPartOK p D u v fs2 &&
    blsBoundOK p (prodF fs1) (prodF fs2) mode r w ks1 ks2

/-- Common lemma for CRT witness: every prime factor of composite `p` is `≥ L`. -/
theorem prime_ge_lcm_of_crt {p F1 F2 r : ℕ} (hp3 : 3 ≤ p) (hnp : ¬ p.Prime)
    (hF1_all : ∀ q : ℕ, q.Prime → q ∣ p → F1 ∣ q - 1)
    (hF2_all : ∀ q : ℕ, q.Prime → q ∣ p → F2 ∣ q - 1 ∨ F2 ∣ q + 1)
    (hr1 : 1 ≤ r) (hrL : r < Nat.lcm F1 F2)
    (hrF1 : F1 ∣ r - 1) (hrF2 : F2 ∣ r + 1)
    (hrbad : r < 2 ∨ r = p ∨ p % r ≠ 0) :
    ∀ q : ℕ, q.Prime → q ∣ p → Nat.lcm F1 F2 ≤ q := by
  intro q hq hqp
  by_contra hlt
  push Not at hlt
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq_lt_p : q < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqp) (fun heq => hnp (heq ▸ hq))
  have hF1_q : F1 ∣ q - 1 := hF1_all q hq hqp
  rcases hF2_all q hq hqp with hF2m | hF2p
  · have hL_dvd : Nat.lcm F1 F2 ∣ q - 1 := Nat.lcm_dvd hF1_q hF2m
    have hL_le : Nat.lcm F1 F2 ≤ q - 1 := Nat.le_of_dvd (by omega) hL_dvd
    omega
  · have hqr : q = r := by
      rcases le_total r q with hrq | hqr'
      · have h1 : F1 ∣ q - r := by
          have : q - r = (q - 1) - (r - 1) := by omega
          rw [this]; exact Nat.dvd_sub hF1_q hrF1
        have h2 : F2 ∣ q - r := by
          have : q - r = (q + 1) - (r + 1) := by omega
          rw [this]; exact Nat.dvd_sub hF2p hrF2
        have hL_dvd : Nat.lcm F1 F2 ∣ q - r := Nat.lcm_dvd h1 h2
        by_contra hne
        have hL_le : Nat.lcm F1 F2 ≤ q - r := Nat.le_of_dvd (by omega) hL_dvd
        omega
      · have h1 : F1 ∣ r - q := by
          have : r - q = (r - 1) - (q - 1) := by omega
          rw [this]; exact Nat.dvd_sub hrF1 hF1_q
        have h2 : F2 ∣ r - q := by
          have : r - q = (r + 1) - (q + 1) := by omega
          rw [this]; exact Nat.dvd_sub hrF2 hF2p
        have hL_dvd : Nat.lcm F1 F2 ∣ r - q := Nat.lcm_dvd h1 h2
        by_contra hne
        have hL_le : Nat.lcm F1 F2 ≤ r - q := Nat.le_of_dvd (by omega) hL_dvd
        omega
    subst hqr
    rcases hrbad with h1 | h2 | h3
    · omega
    · omega
    · exact h3 (Nat.mod_eq_zero_of_dvd hqp)

/-- Common lemma for cubic `p < B^3` with all prime factors `≥ B` and `F2 > 2`:
`p = q1 * q2` with `q1, q2 ≥ B`, `F1 ∣ q1 - 1`, `F1 ∣ q2 - 1`, `F2 ∣ q1 - 1`, `F2 ∣ q2 + 1`. -/
theorem cubic_two_primes {p F1 F2 B : ℕ} (hp3 : 3 ≤ p) (hnp : ¬ p.Prime)
    (hF2_gt2 : 2 < F2) (hF2_dvd_p1 : F2 ∣ p + 1) (hp_lt_B3 : p < B * B * B)
    (hF1_all : ∀ q : ℕ, q.Prime → q ∣ p → F1 ∣ q - 1)
    (hF2_all : ∀ q : ℕ, q.Prime → q ∣ p → F2 ∣ q - 1 ∨ F2 ∣ q + 1)
    (hgeB : ∀ q : ℕ, q.Prime → q ∣ p → B ≤ q) :
    ∃ q1 q2 : ℕ, p = q1 * q2 ∧ B ≤ q1 ∧ B ≤ q2 ∧ 2 ≤ q1 ∧ 2 ≤ q2 ∧
      F1 ∣ q1 - 1 ∧ F1 ∣ q2 - 1 ∧ F2 ∣ q1 - 1 ∧ F2 ∣ q2 + 1 := by
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  set q := p.minFac
  have hq_ge : B ≤ q := hgeB q hq hqp
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq_lt_p : q < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqp) (fun heq => hnp (heq ▸ hq))
  set q2 := p / q
  have hp_eq : p = q * q2 := (Nat.mul_div_cancel' hqp).symm
  have hq2_ge2 : 2 ≤ q2 := by
    by_contra hlt
    have : q * q2 ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
    omega
  have hq2_prime : q2.Prime := by
    by_contra hnp2
    have hr1 : q2.minFac.Prime := Nat.minFac_prime (by omega)
    have hr1d : q2.minFac ∣ q2 := Nat.minFac_dvd q2
    have hr1_ge : B ≤ q2.minFac := hgeB _ hr1 (hr1d.trans (Nat.div_dvd_of_dvd hqp))
    have hsq2 : q2.minFac * q2.minFac ≤ q2 := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp2
    have h1 : B * B ≤ q2 := (Nat.mul_le_mul hr1_ge hr1_ge).trans hsq2
    have h2 : B * (B * B) ≤ q * q2 := Nat.mul_le_mul hq_ge h1
    have h3 : B * B * B = B * (B * B) := by ring
    omega
  have hq2_dvd : q2 ∣ p := Nat.div_dvd_of_dvd hqp
  have hq2_ge : B ≤ q2 := hgeB q2 hq2_prime hq2_dvd
  have hF2_p1_z : (F2 : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast hF2_dvd_p1
  have hnot_same : ¬ (F2 ∣ q - 1 ∧ F2 ∣ q2 - 1) ∧ ¬ (F2 ∣ q + 1 ∧ F2 ∣ q2 + 1) := by
    have hpxy : (p : ℤ) = (q : ℤ) * (q2 : ℤ) := by exact_mod_cast hp_eq
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hx : (q : ℤ) = (F2 : ℤ) * a + 1 := by zify [show 1 ≤ q by omega] at ha; linarith
      have hy : (q2 : ℤ) = (F2 : ℤ) * b + 1 := by zify [show 1 ≤ q2 by omega] at hb; linarith
      have hpm1 : (F2 : ℤ) ∣ (p : ℤ) - 1 := ⟨(F2 : ℤ) * a * b + a + b, by rw [hpxy, hx, hy]; ring⟩
      have h2z : (F2 : ℤ) ∣ 2 := (show (p : ℤ) + 1 - ((p : ℤ) - 1) = 2 by ring) ▸ dvd_sub hF2_p1_z hpm1
      have h2 : F2 ∣ 2 := Int.ofNat_dvd.1 h2z
      have := Nat.le_of_dvd (by decide) h2; omega
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hx : (q : ℤ) = (F2 : ℤ) * a - 1 := by zify at ha; linarith
      have hy : (q2 : ℤ) = (F2 : ℤ) * b - 1 := by zify at hb; linarith
      have hpm1 : (F2 : ℤ) ∣ (p : ℤ) - 1 := ⟨(F2 : ℤ) * a * b - a - b, by rw [hpxy, hx, hy]; ring⟩
      have h2z : (F2 : ℤ) ∣ 2 := (show (p : ℤ) + 1 - ((p : ℤ) - 1) = 2 by ring) ▸ dvd_sub hF2_p1_z hpm1
      have h2 : F2 ∣ 2 := Int.ofNat_dvd.1 h2z
      have := Nat.le_of_dvd (by decide) h2; omega
  rcases hF2_all q hq hqp with hq1 | hqm1 <;> rcases hF2_all q2 hq2_prime hq2_dvd with hq21 | hq2m1
  · exact absurd ⟨hq1, hq21⟩ hnot_same.1
  · exact ⟨q, q2, hp_eq, hq_ge, hq2_ge, hq_ge2, hq2_ge2, hF1_all q hq hqp, hF1_all q2 hq2_prime hq2_dvd, hq1, hq2m1⟩
  · exact ⟨q2, q, hp_eq.trans (mul_comm q q2), hq2_ge, hq_ge, hq2_ge2, hq_ge2, hF1_all q2 hq2_prime hq2_dvd, hF1_all q hq hqp, hq21, hqm1⟩
  · exact absurd ⟨hqm1, hq2m1⟩ hnot_same.2

theorem bls_sound (p a : ℕ) (fs1 : List (ℕ × ℕ)) (D u v : ℕ) (fs2 : List (ℕ × ℕ))
    (mode r w : ℕ) (ks1 ks2 : List ℕ) (h : blsOK p a fs1 D u v fs2 mode r w ks1 ks2 = true)
    (hfs1 : ∀ x ∈ fs1, x.1.Prime) (hfs2 : ∀ x ∈ fs2, x.1.Prime) : p.Prime := by
  simp only [blsOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hp3, hpodd⟩, hbig⟩, hpock⟩, hluc⟩, hbound⟩ := h
  have hF2_dvd_p1 : prodF fs2 ∣ p + 1 := by
    cases fs2 with
    | nil => exact one_dvd _
    | cons y r =>
      simp only [lucPartOK, Bool.and_eq_true, beq_iff_eq] at hluc
      exact Nat.dvd_of_mod_eq_zero hluc.1.1.1.1.1
  set F1 := prodF fs1
  set F2 := prodF fs2
  have hF1_all : ∀ q : ℕ, q.Prime → q ∣ p → F1 ∣ q - 1 :=
    fun q hq hqp => pockPart_dvd hp3 (by omega) hq hqp hpock hfs1
  have hF2_all : ∀ q : ℕ, q.Prime → q ∣ p → F2 ∣ q - 1 ∨ F2 ∣ q + 1 := by
    intro q hq hqp
    have hq2 : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | ho
      · have : 2 ∣ p := h2 ▸ hqp; omega
      · exact ho
    exact lucPart_dvd hp3 hbig hq hq2 hqp hluc hfs2
  clear hbig
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq : p.minFac * p.minFac ≤ p := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  set q := p.minFac
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq_lt_q2 : q < q * q := lt_mul_of_one_lt_left (by omega) (by omega)
  have hq_lt_p : q < p := by omega
  unfold blsBoundOK at hbound
  dsimp only at hbound
  match mode with
  | 0 =>
    -- Mode 0: Combined quadratic bound L^2 > p
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
      beq_iff_eq, bne_iff_ne, ne_eq] at hbound
    obtain ⟨⟨⟨⟨⟨hr1, hrL⟩, hrF1⟩, hrF2⟩, hrbad⟩, hL2⟩ := hbound
    have hgeL := prime_ge_lcm_of_crt hp3 hnp hF1_all hF2_all hr1 hrL
      (Nat.dvd_of_mod_eq_zero hrF1) (Nat.dvd_of_mod_eq_zero hrF2) (by tauto) q hq hqp
    have : Nat.lcm F1 F2 * Nat.lcm F1 F2 ≤ q * q := Nat.mul_le_mul hgeL hgeL
    change p < Nat.lcm F1 F2 * Nat.lcm F1 F2 at hL2
    omega
  | 1 =>
    -- Mode 1: Pocklington cubic bound F1^3 > p
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hbound
    obtain ⟨⟨hF1_gt1, hp_lt_F13⟩, hdisc⟩ := hbound
    set q2 := p / q
    have hp_eq : p = q * q2 := (Nat.mul_div_cancel' hqp).symm
    have hq2_ge2 : 2 ≤ q2 := by
      by_contra hlt
      have : q * q2 ≤ q * 1 := Nat.mul_le_mul_left q (by omega)
      omega
    have hF1_q : F1 ∣ q - 1 := hF1_all q hq hqp
    have hF1_q2 : F1 ∣ q2 - 1 :=
      mod_one_of_primeFactors (by omega) (fun r hr hrq2 => hF1_all r hr (hrq2.trans (Nat.div_dvd_of_dvd hqp)))
    obtain ⟨a, ha⟩ := hF1_q
    obtain ⟨b, hb⟩ := hF1_q2
    have ha_pos : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      rw [ha0, mul_zero] at ha; omega
    have hb_pos : 1 ≤ b := by
      by_contra h0; have hb0 : b = 0 := by omega
      rw [hb0, mul_zero] at hb; omega
    have hq_eq : q = F1 * a + 1 := by omega
    have hq2_eq : q2 = F1 * b + 1 := by omega
    have hp_exp : p = (a * b * F1 + (a + b)) * F1 + 1 := by
      rw [hp_eq, hq_eq, hq2_eq]; ring
    have hab_lt : a + b < F1 := by
      by_contra hge
      have hab_ge : F1 - 1 ≤ a * b := by
        have hmul : (a - 1) * (b - 1) ≥ 0 := Nat.zero_le _
        have : a * b + 1 = (a - 1) * (b - 1) + a + b := by zify [ha_pos, hb_pos]; ring
        omega
      have h1 : (F1 - 1) * F1 + F1 ≤ a * b * F1 + (a + b) := by
        have := Nat.mul_le_mul_right F1 hab_ge; omega
      have h2 : F1 * F1 ≤ a * b * F1 + (a + b) := by
        have : (F1 - 1) * F1 + F1 = F1 * F1 := by zify [show 1 ≤ F1 by omega]; ring
        omega
      have h3 : F1 * F1 * F1 ≤ (a * b * F1 + (a + b)) * F1 := Nat.mul_le_mul_right F1 h2
      omega
    have hR_eq : (p - 1) / F1 = a * b * F1 + (a + b) := by
      rw [show p - 1 = (a * b * F1 + (a + b)) * F1 by omega, Nat.mul_div_cancel _ (by omega)]
    have hs_eq : (p - 1) / F1 / F1 = a * b := by
      rw [hR_eq, mul_comm (a * b) F1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hab_lt, add_zero]
    have ht_eq : (p - 1) / F1 % F1 = a + b := by
      rw [hR_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hab_lt]
    rw [hs_eq, ht_eq] at hdisc
    have h4ab : 4 * (a * b) ≤ (a + b) * (a + b) := by
      rcases le_total a b with hab | hba
      · have : (a + b) * (a + b) = (b - a) * (b - a) + 4 * (a * b) := by zify [hab]; ring
        omega
      · have : (a + b) * (a + b) = (a - b) * (a - b) + 4 * (a * b) := by zify [hba]; ring
        omega
    rcases hdisc with hlt | hnsq
    · omega
    · rcases le_total a b with hab | hba
      · exact notSq_sound hnsq (b - a) (by zify [hab, h4ab]; ring)
      · exact notSq_sound hnsq (a - b) (by zify [hba, h4ab]; ring)
  | 2 =>
    -- Mode 2: Morrison cubic bound F2^3 > p
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hbound
    obtain ⟨⟨⟨hF2_gt2, hp_lt_F23⟩, hne_m1⟩, ⟨hnsq1, hnsq2⟩⟩ := hbound
    have hpf_gt : ∀ r : ℕ, r.Prime → r ∣ p → F2 + 1 ≤ r := by
      intro r hr hrp
      have hr_lt_p : r < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hrp) (fun heq => hnp (heq ▸ hr))
      have hr_ne_m1 : r ≠ F2 - 1 := by
        intro heq; subst heq
        rcases hne_m1 with h1 | h2
        · omega
        · exact h2 (Nat.mod_eq_zero_of_dvd hrp)
      rcases hF2_all r hr hrp with hm | hp'
      · have : F2 ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hm; omega
      · obtain ⟨k, hk⟩ := hp'
        have hk2 : 2 ≤ k := by
          by_contra hlt; have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have : F2 * 2 ≤ F2 * k := Nat.mul_le_mul_left F2 hk2; omega
    have hgeF2 : ∀ r : ℕ, r.Prime → r ∣ p → F2 ≤ r := fun r hr hrp => le_trans (by omega) (hpf_gt r hr hrp)
    obtain ⟨q1, q2, hp_eq, _, _, hq1_ge2, hq2_ge2, _, _, hq1_F2, hq2_F2⟩ :=
      cubic_two_primes hp3 hnp hF2_gt2 hF2_dvd_p1 hp_lt_F23 hF1_all hF2_all hgeF2
    obtain ⟨a, ha⟩ := hq1_F2
    obtain ⟨b, hb⟩ := hq2_F2
    have hq1_ge : F2 + 1 ≤ q1 := by
      have : F2 ≤ q1 - 1 := Nat.le_of_dvd (by omega) ⟨a, ha⟩; omega
    have hq2_ge : F2 + 1 ≤ q2 := by
      have hq2_p : q2 ∣ p := ⟨q1, by rw [hp_eq, mul_comm]⟩
      by_cases h1 : q2 = F2 - 1
      · rcases hne_m1 with h2 | h2
        · have : q1 * q2 ≥ 2 * q2 := Nat.mul_le_mul_right q2 hq1_ge2; omega
        · exact absurd (Nat.mod_eq_zero_of_dvd (h1 ▸ hq2_p)) h2
      · have hk2 : 2 ≤ b := by
          by_contra hlt; have hb01 : b = 0 ∨ b = 1 := by omega
          rcases hb01 with hb0 | hb1
          · rw [hb0, mul_zero] at hb; omega
          · rw [hb1, mul_one] at hb; omega
        have : F2 * 2 ≤ F2 * b := Nat.mul_le_mul_left F2 hk2; omega
    have ha1 : 1 ≤ a := by
      by_contra h0; have ha0 : a = 0 := by omega
      rw [ha0, mul_zero] at ha; omega
    have hb2 : 2 ≤ b := by
      by_contra h0; have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with hb0 | hb1
      · rw [hb0, mul_zero] at hb; omega
      · rw [hb1, mul_one] at hb; omega
    have hp_uv : p = (a * F2 + 1) * (b * F2 - 1) := by
      rw [hp_eq, show q1 = a * F2 + 1 by rw [mul_comm]; omega, show q2 = b * F2 - 1 by rw [mul_comm]; omega]
    have hp1_eq : (p + 1 : ℤ) = (a * b * F2 + (b - a)) * F2 := by
      have h1 : (p : ℤ) = ((a : ℤ) * F2 + 1) * ((b : ℤ) * F2 - 1) := by
        have hbf : 1 ≤ b * F2 := le_trans (by omega : 1 ≤ 2 * 3) (Nat.mul_le_mul hb2 (by omega))
        zify [hbf] at hp_uv; exact hp_uv
      linarith
    have hR_int : (((p + 1) / F2 : ℕ) : ℤ) = (a : ℤ) * b * F2 + (b - a) := by
      have hmul : ((p + 1) / F2 : ℕ) * F2 = p + 1 := Nat.div_mul_cancel hF2_dvd_p1
      have hmulz : (((p + 1) / F2 : ℕ) : ℤ) * F2 = (p + 1 : ℤ) := by exact_mod_cast hmul
      exact mul_right_cancel₀ (by omega : (F2 : ℤ) ≠ 0) (hmulz.trans hp1_eq)
    have hba_lt : b < a + F2 := by
      by_contra hge
      have h1 : F2 + 1 ≤ b := by omega
      have h2 : F2 + 1 ≤ a * b := le_trans h1 (Nat.le_mul_of_pos_left b ha1)
      have h3z : ((F2 : ℤ) + 1) * F2 ≤ (a : ℤ) * b * F2 := by exact_mod_cast Nat.mul_le_mul_right F2 h2
      have h4z : (F2 : ℤ) * F2 + F2 ≤ (a : ℤ) * b * F2 + (b - a) := by
        have : (0 : ℤ) ≤ (b : ℤ) - a := by omega
        linarith
      have h5z : ((F2 : ℤ) * F2 + F2) * F2 ≤ ((a : ℤ) * b * F2 + (b - a)) * F2 :=
        mul_le_mul_of_nonneg_right h4z (by omega)
      have hpz : (p : ℤ) < (F2 : ℤ) * F2 * F2 := by exact_mod_cast hp_lt_F23
      have hF22 : (9 : ℤ) ≤ (F2 : ℤ) * F2 := by exact_mod_cast Nat.mul_le_mul (by omega : 3 ≤ F2) (by omega : 3 ≤ F2)
      linarith
    have hab_lt : a < b + F2 := by
      by_contra hge
      have ha_ge : F2 + 2 ≤ a := by omega
      have hab_ge : 2 * a ≤ a * b := by rw [mul_comm 2 a]; exact Nat.mul_le_mul_left a hb2
      have h1z : (2 : ℤ) * a * F2 ≤ (a : ℤ) * b * F2 := by exact_mod_cast Nat.mul_le_mul_right F2 hab_ge
      have h2z : ((F2 : ℤ) + 2) * (2 * F2 - 1) ≤ (a : ℤ) * (2 * F2 - 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hF22 : (9 : ℤ) ≤ (F2 : ℤ) * F2 := by exact_mod_cast Nat.mul_le_mul (by omega : 3 ≤ F2) (by omega : 3 ≤ F2)
      have h3z : (F2 : ℤ) * F2 + 1 ≤ (a : ℤ) * b * F2 + (b - a) := by
        have hbz : (2 : ℤ) ≤ b := by omega
        have hFz : (3 : ℤ) ≤ F2 := by omega
        linarith
      have h4z : ((F2 : ℤ) * F2 + 1) * F2 ≤ ((a : ℤ) * b * F2 + (b - a)) * F2 :=
        mul_le_mul_of_nonneg_right h3z (by omega)
      have hpz : (p : ℤ) < (F2 : ℤ) * F2 * F2 := by exact_mod_cast hp_lt_F23
      have hFz : (3 : ℤ) ≤ F2 := by omega
      linarith
    rcases le_or_gt a b with hab | hba
    · have hR_nat : (p + 1) / F2 = a * b * F2 + (b - a) := by
        apply Nat.cast_injective (R := ℤ)
        rw [hR_int, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab]
      have hs_eq : (p + 1) / F2 / F2 = a * b := by
        rw [hR_nat, mul_comm (a * b) F2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have ht_eq : (p + 1) / F2 % F2 = b - a := by
        rw [hR_nat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hs_eq, ht_eq] at hnsq1
      exact notSq_sound hnsq1 (a + b) (by zify [hab]; ring)
    · have hab_ge2 : 2 ≤ a * b := le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul ha1 hb2)
      have hR_nat : (p + 1) / F2 = (a * b - 1) * F2 + (F2 - (a - b)) := by
        apply Nat.cast_injective (R := ℤ)
        rw [hR_int, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ a * b), Nat.cast_mul,
          Nat.cast_sub (by omega : a - b ≤ F2), Nat.cast_sub (by omega : b ≤ a)]
        push_cast; ring
      have ht_pos : 0 < F2 - (a - b) := by omega
      have ht_lt : F2 - (a - b) < F2 := by omega
      have hs_eq : (p + 1) / F2 / F2 = a * b - 1 := by
        rw [hR_nat, mul_comm (a * b - 1) F2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht_lt, add_zero]
      have ht_eq : (p + 1) / F2 % F2 = F2 - (a - b) := by
        rw [hR_nat, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht_lt]
      rw [hs_eq, ht_eq] at hnsq2
      rcases hnsq2 with ht0 | hnsq2'
      · omega
      · rw [Nat.sub_sub_self (by omega : a - b ≤ F2), Nat.sub_add_cancel (by omega : 1 ≤ a * b)] at hnsq2'
        exact notSq_sound hnsq2' (a + b) (by zify [show b ≤ a by omega]; ring)
  | 3 =>
    -- Mode 3: BLS Thm 20 Combined Cubic S (M1 = lcm(F1^2, F2), L^2 + p < K * L * M1)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
      beq_iff_eq, bne_iff_ne, ne_eq] at hbound
    obtain ⟨⟨⟨⟨⟨⟨⟨hF2_gt2, ⟨⟨⟨⟨hr1, hrL⟩, hrF1⟩, hrF2⟩, hrbad⟩⟩, hp_lt_L3⟩, hLM1⟩, hwM1⟩, hwF1sq⟩, hwF2⟩, hdisc⟩ := hbound
    set L := Nat.lcm F1 F2
    set M1 := Nat.lcm (F1 * F1) F2
    set K := ks1.length
    change r < L at hrL
    change p < L * L * L at hp_lt_L3
    change L * L + p < K * L * M1 at hLM1
    change w < M1 at hwM1
    change notSqSList p M1 w ks1 = true at hdisc
    have hL_pos : 0 < L := by omega
    have hgeL := prime_ge_lcm_of_crt hp3 hnp hF1_all hF2_all hr1 hrL
      (Nat.dvd_of_mod_eq_zero hrF1) (Nat.dvd_of_mod_eq_zero hrF2) (by tauto)
    obtain ⟨q1, q2, hp_eq, hq1L, hq2L, hq1_2, hq2_2, hF1_q1, hF1_q2, hF2_q1, hF2_q2⟩ :=
      cubic_two_primes hp3 hnp hF2_gt2 hF2_dvd_p1 hp_lt_L3 hF1_all hF2_all hgeL
    set S := q1 + q2
    have hLS : L * S ≤ L * L + p := by
      have hnonneg : (0 : ℤ) ≤ ((q1 : ℤ) - L) * ((q2 : ℤ) - L) := mul_nonneg (by omega) (by omega)
      have hpz : (p : ℤ) = (q1 : ℤ) * q2 := by exact_mod_cast hp_eq
      dsimp only [S]; zify; linarith
    have hS_lt_KM1 : S < K * M1 := by
      by_contra hge
      have h1 : L * (K * M1) ≤ L * S := Nat.mul_le_mul_left L (by omega)
      have h2 : K * L * M1 = L * (K * M1) := by ring
      omega
    have hS_le : S ≤ p + 1 := by
      have hnonneg : (0 : ℤ) ≤ ((q1 : ℤ) - 1) * ((q2 : ℤ) - 1) := mul_nonneg (by omega) (by omega)
      have hpz : (p : ℤ) = (q1 : ℤ) * q2 := by exact_mod_cast hp_eq
      dsimp only [S]; zify; linarith
    have hF1sq_Sp : F1 * F1 ∣ p + 1 - S := by
      have hmul : F1 * F1 ∣ (q1 - 1) * (q2 - 1) := mul_dvd_mul hF1_q1 hF1_q2
      have heq : (q1 - 1) * (q2 - 1) = p + 1 - S := by
        have hS_le' : q1 + q2 ≤ p + 1 := hS_le
        dsimp only [S]
        zify [show 1 ≤ q1 by omega, show 1 ≤ q2 by omega, hS_le']
        have hpz : (p : ℤ) = (q1 : ℤ) * q2 := by exact_mod_cast hp_eq
        linarith
      exact heq ▸ hmul
    have hF1sq_Sw : ((F1 * F1 : ℕ) : ℤ) ∣ (S : ℤ) - w := by
      have h1 : ((F1 * F1 : ℕ) : ℤ) ∣ (p + 1 : ℤ) - S := by
        have hcast : ((F1 * F1 : ℕ) : ℤ) ∣ ((p + 1 - S : ℕ) : ℤ) := by exact_mod_cast hF1sq_Sp
        zify [hS_le] at hcast; exact hcast
      have h2 : ((F1 * F1 : ℕ) : ℤ) ∣ (p + 1 : ℤ) - w := by
        have hmod : (p + 1 : ℕ) ≡ w [MOD F1 * F1] := hwF1sq
        exact Int.ModEq.dvd (Int.natCast_modEq_iff.2 hmod.symm)
      exact (show ((p + 1 : ℤ) - w) - ((p + 1 : ℤ) - S) = (S : ℤ) - w by ring) ▸ dvd_sub h2 h1
    have hF2_S : F2 ∣ S := by
      have heq : S = (q1 - 1) + (q2 + 1) := by omega
      rw [heq]; exact dvd_add hF2_q1 hF2_q2
    have hF2_Sw : (F2 : ℤ) ∣ (S : ℤ) - w := by
      have h1 : (F2 : ℤ) ∣ (S : ℤ) := by exact_mod_cast hF2_S
      have h2 : (F2 : ℤ) ∣ (w : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hwF2
      exact dvd_sub h1 h2
    have hw_le_S : w ≤ S := by
      by_contra hlt
      have hSw' : S ≤ w := by omega
      have h1 : F1 * F1 ∣ w - S := Int.ofNat_dvd.1 (by
        rw [Nat.cast_sub hSw']; exact (show -((S : ℤ) - w) = (w : ℤ) - S by ring) ▸ dvd_neg.2 hF1sq_Sw)
      have h2 : F2 ∣ w - S := Int.ofNat_dvd.1 (by
        rw [Nat.cast_sub hSw']; exact (show -((S : ℤ) - w) = (w : ℤ) - S by ring) ▸ dvd_neg.2 hF2_Sw)
      have hM : M1 ∣ w - S := Nat.lcm_dvd h1 h2
      have := Nat.le_of_dvd (by omega) hM; omega
    have hM1_dvd : M1 ∣ S - w := by
      have h1 : F1 * F1 ∣ S - w := Int.ofNat_dvd.1 (by rwa [Nat.cast_sub hw_le_S])
      have h2 : F2 ∣ S - w := Int.ofNat_dvd.1 (by rwa [Nat.cast_sub hw_le_S])
      exact Nat.lcm_dvd h1 h2
    obtain ⟨j, hj⟩ := hM1_dvd
    have hS_eq : S = w + j * M1 := by rw [mul_comm] at hj; omega
    have hj_lt : j < ks1.length := by
      by_contra hge
      have : K * M1 ≤ j * M1 := Nat.mul_le_mul_right M1 (by omega)
      omega
    have h4p : 4 * p ≤ S * S := by
      dsimp only [S]; rw [hp_eq]
      rcases le_total q1 q2 with hle | hle
      · have : (q1 + q2) * (q1 + q2) = (q2 - q1) * (q2 - q1) + 4 * (q1 * q2) := by zify [hle]; ring
        omega
      · have : (q1 + q2) * (q1 + q2) = (q1 - q2) * (q1 - q2) + 4 * (q1 * q2) := by zify [hle]; ring
        omega
    rcases notSqSList_sound p M1 ks1 w j hdisc hj_lt with hlt | hnsq
    · rw [← hS_eq] at hlt; omega
    · rw [← hS_eq] at hnsq
      rcases le_total q1 q2 with hle | hle
      · refine hnsq (q2 - q1) ?_
        have h4p' : 4 * (q1 * q2) ≤ (q1 + q2) * (q1 + q2) := by simpa [S, hp_eq] using h4p
        dsimp only [S]; rw [hp_eq]; zify [hle, h4p']; ring
      · refine hnsq (q1 - q2) ?_
        have h4p' : 4 * (q1 * q2) ≤ (q1 + q2) * (q1 + q2) := by simpa [S, hp_eq] using h4p
        dsimp only [S]; rw [hp_eq]; zify [hle, h4p']; ring
  | _ + 4 =>
    -- Mode 4: BLS Thm 20 Combined Cubic D (M2 = lcm(F1, F2^2), p < K * L * M2)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
      beq_iff_eq, bne_iff_ne, ne_eq] at hbound
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hF2_gt2, ⟨⟨⟨⟨hr1, hrL⟩, hrF1⟩, hrF2⟩, hrbad⟩⟩, hp_lt_L3⟩, hpLM2⟩, hwM2⟩, hwF1⟩, hwF2sq⟩, hnsq1⟩, hnsq2⟩ := hbound
    set L := Nat.lcm F1 F2
    set M2 := Nat.lcm F1 (F2 * F2)
    set K := ks1.length
    change r < L at hrL
    change p < L * L * L at hp_lt_L3
    change p < K * L * M2 at hpLM2
    change w < M2 at hwM2
    change notSqDList p M2 w ks1 = true at hnsq1
    change (if w = 0 then (ks2.length == K - 1 && notSqDList p M2 M2 ks2)
      else (ks2.length == K && notSqDList p M2 (M2 - w) ks2)) = true at hnsq2
    have hL_pos : 0 < L := by omega
    have hgeL := prime_ge_lcm_of_crt hp3 hnp hF1_all hF2_all hr1 hrL
      (Nat.dvd_of_mod_eq_zero hrF1) (Nat.dvd_of_mod_eq_zero hrF2) (by tauto)
    obtain ⟨q1, q2, hp_eq, hq1L, hq2L, hq1_2, hq2_2, hF1_q1, hF1_q2, hF2_q1, hF2_q2⟩ :=
      cubic_two_primes hp3 hnp hF2_gt2 hF2_dvd_p1 hp_lt_L3 hF1_all hF2_all hgeL
    have hq1_lt_KM2 : q1 < K * M2 := by
      by_contra hge
      have h1 : (K * M2) * L ≤ q1 * q2 := Nat.mul_le_mul (by omega) hq2L
      have h2 : K * L * M2 = (K * M2) * L := by ring
      omega
    have hq2_lt_KM2 : q2 < K * M2 := by
      by_contra hge
      have h1 : L * (K * M2) ≤ q1 * q2 := Nat.mul_le_mul hq1L (by omega)
      have h2 : K * L * M2 = L * (K * M2) := by ring
      omega
    have hF1_Dw : (F1 : ℤ) ∣ ((q1 : ℤ) - q2) - w := by
      have h1 : (F1 : ℤ) ∣ (q1 : ℤ) - 1 := by
        have hc : (F1 : ℤ) ∣ ((q1 - 1 : ℕ) : ℤ) := by exact_mod_cast hF1_q1
        zify [show 1 ≤ q1 by omega] at hc; exact hc
      have h2 : (F1 : ℤ) ∣ (q2 : ℤ) - 1 := by
        have hc : (F1 : ℤ) ∣ ((q2 - 1 : ℕ) : ℤ) := by exact_mod_cast hF1_q2
        zify [show 1 ≤ q2 by omega] at hc; exact hc
      have h3 : (F1 : ℤ) ∣ (w : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hwF1
      have hD : (F1 : ℤ) ∣ (q1 : ℤ) - q2 :=
        (show ((q1 : ℤ) - 1) - ((q2 : ℤ) - 1) = (q1 : ℤ) - q2 by ring) ▸ dvd_sub h1 h2
      exact dvd_sub hD h3
    have hF2sq_Dw : ((F2 * F2 : ℕ) : ℤ) ∣ ((q1 : ℤ) - q2) - w := by
      have hmul : ((F2 * F2 : ℕ) : ℤ) ∣ ((q1 - 1 : ℕ) : ℤ) * ((q2 + 1 : ℕ) : ℤ) := by
        exact_mod_cast mul_dvd_mul hF2_q1 hF2_q2
      have h1 : ((F2 * F2 : ℕ) : ℤ) ∣ (p : ℤ) - 1 + ((q1 : ℤ) - q2) := by
        zify [show 1 ≤ q1 by omega] at hmul
        have hpz : (p : ℤ) = (q1 : ℤ) * q2 := by exact_mod_cast hp_eq
        exact (show ((q1 : ℤ) - 1) * ((q2 : ℤ) + 1) = (p : ℤ) - 1 + ((q1 : ℤ) - q2) by rw [hpz]; ring) ▸ hmul
      have h2 : ((F2 * F2 : ℕ) : ℤ) ∣ (w : ℤ) + (p : ℤ) - 1 := by
        have hc : ((F2 * F2 : ℕ) : ℤ) ∣ ((w + p - 1 : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hwF2sq
        zify [show 1 ≤ w + p by omega] at hc; exact hc
      exact (show ((p : ℤ) - 1 + ((q1 : ℤ) - q2)) - ((w : ℤ) + (p : ℤ) - 1) = ((q1 : ℤ) - q2) - w by ring) ▸ dvd_sub h1 h2
    rcases le_or_gt q2 q1 with h21 | h12
    · -- Case 5a: q1 >= q2 -> q1 - q2 = w + j * M2 with 0 <= j < K
      have hw_le_D : w ≤ q1 - q2 := by
        by_contra hlt
        have hle : q1 - q2 ≤ w := by omega
        have h1 : F1 ∣ w - (q1 - q2) := Int.ofNat_dvd.1 (by
          rw [Nat.cast_sub hle, Nat.cast_sub h21]
          exact (show -(((q1 : ℤ) - q2) - w) = (w : ℤ) - ((q1 : ℤ) - q2) by ring) ▸ dvd_neg.2 hF1_Dw)
        have h2 : F2 * F2 ∣ w - (q1 - q2) := Int.ofNat_dvd.1 (by
          rw [Nat.cast_sub hle, Nat.cast_sub h21]
          exact (show -(((q1 : ℤ) - q2) - w) = (w : ℤ) - ((q1 : ℤ) - q2) by ring) ▸ dvd_neg.2 hF2sq_Dw)
        have hM : M2 ∣ w - (q1 - q2) := Nat.lcm_dvd h1 h2
        have := Nat.le_of_dvd (by omega) hM; omega
      have hM2_dvd : M2 ∣ (q1 - q2) - w := by
        have h1 : F1 ∣ (q1 - q2) - w := Int.ofNat_dvd.1 (by rw [Nat.cast_sub hw_le_D, Nat.cast_sub h21]; exact hF1_Dw)
        have h2 : F2 * F2 ∣ (q1 - q2) - w := Int.ofNat_dvd.1 (by rw [Nat.cast_sub hw_le_D, Nat.cast_sub h21]; exact hF2sq_Dw)
        exact Nat.lcm_dvd h1 h2
      obtain ⟨j, hj⟩ := hM2_dvd
      have hD_eq : q1 - q2 = w + j * M2 := by rw [mul_comm] at hj; omega
      have hj_lt : j < ks1.length := by
        by_contra hge
        have : K * M2 ≤ j * M2 := Nat.mul_le_mul_right M2 (by omega)
        omega
      exact notSqDList_sound p M2 ks1 w j hnsq1 hj_lt (q1 + q2) (by rw [← hD_eq, hp_eq]; zify [h21]; ring)
    · -- Case 5b: q1 < q2 -> (q2 - q1) + w = t * M2 with 1 <= t <= K (or t < K if w = 0)
      have hsum_dvd : M2 ∣ (q2 - q1) + w := by
        have h1 : F1 ∣ (q2 - q1) + w := Int.ofNat_dvd.1 (by
          rw [Nat.cast_add, Nat.cast_sub (by omega : q1 ≤ q2)]
          exact (show -(((q1 : ℤ) - q2) - w) = ((q2 : ℤ) - q1) + w by ring) ▸ dvd_neg.2 hF1_Dw)
        have h2 : F2 * F2 ∣ (q2 - q1) + w := Int.ofNat_dvd.1 (by
          rw [Nat.cast_add, Nat.cast_sub (by omega : q1 ≤ q2)]
          exact (show -(((q1 : ℤ) - q2) - w) = ((q2 : ℤ) - q1) + w by ring) ▸ dvd_neg.2 hF2sq_Dw)
        exact Nat.lcm_dvd h1 h2
      obtain ⟨t, ht⟩ := hsum_dvd
      have ht_pos : 1 ≤ t := by
        by_contra h0; have ht0 : t = 0 := by omega
        rw [ht0, mul_zero] at ht; omega
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hnsq2
        obtain ⟨hks2_len, hnsq2'⟩ := hnsq2
        have ht_lt : t < K := by
          by_contra hge
          have : M2 * K ≤ M2 * t := Nat.mul_le_mul_left M2 (by omega)
          have hcomm : K * M2 = M2 * K := mul_comm K M2
          omega
        have hD_eq : q2 - q1 = M2 + (t - 1) * M2 := by
          have : M2 * t = M2 + (t - 1) * M2 := by zify [ht_pos]; ring
          omega
        exact notSqDList_sound p M2 ks2 M2 (t - 1) hnsq2' (by omega) (q1 + q2)
          (by rw [← hD_eq, hp_eq]; zify [show q1 ≤ q2 by omega]; ring)
      · simp only [hw0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hnsq2
        obtain ⟨hks2_len, hnsq2'⟩ := hnsq2
        have ht_le : t ≤ K := by
          by_contra hge
          have : M2 * (K + 1) ≤ M2 * t := Nat.mul_le_mul_left M2 (by omega)
          have hexp : M2 * (K + 1) = K * M2 + M2 := by ring
          omega
        have hD_eq : q2 - q1 = (M2 - w) + (t - 1) * M2 := by
          have : M2 * t = M2 + (t - 1) * M2 := by zify [ht_pos]; ring
          omega
        exact notSqDList_sound p M2 ks2 (M2 - w) (t - 1) hnsq2' (by omega) (q1 + q2)
          (by rw [← hD_eq, hp_eq]; zify [show q1 ≤ q2 by omega]; ring)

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

structure Cert where
  p : ℕ
  a : ℕ
  fs1 : List (ℕ × ℕ)
  D : ℕ
  u : ℕ
  v : ℕ
  fs2 : List (ℕ × ℕ)
  mode : ℕ
  r : ℕ
  w : ℕ
  ks1 : List ℕ
  ks2 : List ℕ

/-- Entries checked in order; every factor in `fs1` and `fs2` is small or earlier (`acc`). -/
def seqOK : List Cert → List ℕ → Bool
  | [], _ => true
  | c :: rest, acc =>
    blsOK c.p c.a c.fs1 c.D c.u c.v c.fs2 c.mode c.r c.w c.ks1 c.ks2 &&
      c.fs1.all (fun f => smallOK f.1 || acc.contains f.1) &&
      c.fs2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK rest (c.p :: acc)

theorem seq_sound : ∀ (L : List Cert) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ c ∈ L, c.p.Prime
  | [], _, _, _ => fun _ hc => absurd hc List.not_mem_nil
  | c :: rest, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨⟨hb, hfs1⟩, hfs2⟩, hr⟩ := h
    have hc : c.p.Prime := bls_sound _ _ _ _ _ _ _ _ _ _ _ _ hb
      (fun f hf => (hfs1 f hf).elim (small_sound _) (hacc _))
      (fun f hf => (hfs2 f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hc
    · exact seq_sound rest (c.p :: acc) hr
        (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hc) (hacc p)) y hy

/-- Decimal value of a little-endian digit list. -/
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

/-- The `n`-digit number with all digits `1` except digit `e` at place `j` (from the right). -/
def qv (n j e : ℕ) : ℕ := ofD ((List.replicate n 1).set j e)

/-- One length `n`: leading-1 near-repunit prime below `2 * 10 ^ (n - 1)` certified by BLS. -/
def rowOK (n j e : ℕ) (L : List Cert) : Bool :=
  let q := qv n j e
  Nat.blt (j + 1) n && Nat.blt e 10 && Nat.blt q (2 * 10 ^ (n - 1)) &&
    seqOK L [] && (L.map (·.p)).contains q

theorem row_sound (n j e : ℕ) (L : List Cert) (h : rowOK n j e L = true) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      q < 2 * 10 ^ (n - 1) := by
  simp only [rowOK, Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨⟨⟨hj, he⟩, hlt⟩, hseq⟩, ⟨c, hc, hcq⟩⟩ := h
  have hprime : (qv n j e).Prime := hcq ▸ seq_sound L [] hseq (by simp) c hc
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

end A241100BLS

namespace A241100BLS

def ecppChainOK : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | q, [] => smallOK q
  | N, (q, A, V) :: rest => MO239499.linkOKN N q A V && ecppChainOK q rest

theorem ecppChain_sound : ∀ (L : List (ℕ × ℕ × ℕ)) (N : ℕ),
    ecppChainOK N L = true → N.Prime
  | [], q, h => small_sound q h
  | (q, A, V) :: rest, N, h => by
    simp only [ecppChainOK, Bool.and_eq_true] at h
    exact MO239499.linkN (ecppChain_sound rest q h.2) A V h.1

def ecppRowOK (n j e : ℕ) (L : List (ℕ × ℕ × ℕ)) : Bool :=
  let q := qv n j e
  Nat.blt (j + 1) n && Nat.blt e 10 && Nat.blt q (2 * 10 ^ (n - 1)) &&
    ecppChainOK q L

theorem ecppRow_sound (n j e : ℕ) (L : List (ℕ × ℕ × ℕ)) (h : ecppRowOK n j e L = true) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      q < 2 * 10 ^ (n - 1) := by
  simp only [ecppRowOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hj, he⟩, hlt⟩, hc⟩ := h
  have hprime : (qv n j e).Prime := ecppChain_sound L (qv n j e) hc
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

set_option maxHeartbeats 0 in
def r251 : PLift (rowOK 251 115 3 [⟨22296395055774786138030237811, 2, [(44449, 1), (3343, 1), (661, 1)], 0, 0, 0, [], 1, 0, 0, [47521931407], []⟩, ⟨626137509731245637, 2, [(883, 1), (563, 1), (151, 1)], 0, 0, 0, [], 1, 0, 0, [8727514], []⟩, ⟨120016594417948427, 2, [(20549, 1), (12539, 1)], 0, 0, 0, [], 1, 0, 0, [208123454], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(22296395055774786138030237811, 1), (626137509731245637, 1), (120016594417948427, 1), (276277, 1), (1669, 1), (353, 1), (107, 1), (97, 1), (3, 2), (7, 1), (5, 1)], 3, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(9091, 1)], 3, 1040539010538619110724014893998677048660692445817631783510255467569098308637452041196, 1154182412030361373246779954022632368925314599519604048451486303489834753201524692743298591369174530988883173160442114129863153334938465953313061154361839256457660437, [1154182412030361373246779954022632368925314599519604048451486303489834753201524673489650302681116598455478760793956176263441510320774082284547089890943943532699759111], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r252 : PLift (rowOK 252 144 0 [⟨169308548739149, 2, [(188159, 1)], 0, 0, 0, [], 1, 0, 0, [40033], []⟩, ⟨335002603813, 0, [], 5, 167501301905, 167501301906, [(726337, 1)], 0, 726336, 0, [], []⟩, ⟨6794422013, 0, [], 3, 6794422011, 6794422012, [(106319, 1)], 0, 106318, 0, [], []⟩, ⟨30142813, 2, [(1567, 1)], 0, 0, 0, [], 1, 0, 0, [431], []⟩, ⟨94655786701943648911, 2, [(47, 1)], 3, 94655786701943648909, 94655786701943648910, [(31393, 1), (2, 4)], 4, 22602959, 1936078639474, [1936176417936], [9921722483427]⟩, ⟨999999000001, 2, [(5, 6)], 0, 0, 0, [], 1, 0, 0, [15560], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(169308548739149, 1), (335002603813, 1), (6794422013, 1), (30142813, 1), (1291, 1)], 17, 97222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221347222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221, 97222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221347222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222, [(94655786701943648911, 1), (999999000001, 1), (333667, 1), (52579, 1), (9901, 1), (101, 1), (37, 1), (19, 1), (13, 1), (11, 1)], 4, 502578772002926582878474311988975200266851869761206281321018917905204693410463538130047029980400949, 51388938800721632109940889440999842369871359237759007337731892279456871598137494443376285421340896731914885350808633325903216224460748355388541723268003, [51388938800721632109940889440999842369871359237759011662052016576354280323495389137886508020091060928812392325593379306810926524537092659580655384737480], [366554806549435854670732054141929994533591221886328686605333080628303315700228221119529656679240937750769259442601416993644587203841406484614559980179572]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r253 : PLift (rowOK 253 183 7 [⟨23800726429112881, 11, [(3, 4), (59, 1), (2, 4), (13, 1)], 0, 0, 0, [], 1, 0, 0, [373180], []⟩, ⟨263550142154710196813, 0, [], 3, 263550142154710196811, 263550142154710196812, [(597803, 1), (22067, 1)], 2, 0, 0, [6786734813], [6404983988]⟩, ⟨2244074642017789146141757897, 2, [(263550142154710196813, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨36421676140481719, 0, [], 3, 36421676140481717, 36421676140481718, [(970213, 1)], 2, 0, 0, [395044], [575169]⟩, ⟨391430270338279, 2, [(99277, 1)], 0, 0, 0, [], 1, 0, 0, [23155], []⟩, ⟨3014645797, 2, [(41231, 1)], 0, 0, 0, [], 1, 0, 0, [31884], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(23800726429112881, 1), (191, 1), (89, 1)], 3, 1111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 1111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(2244074642017789146141757897, 1), (36421676140481719, 1), (391430270338279, 1), (3014645797, 1), (17, 2)], 4, 2129982807990188354100320925753308584764146223847564584800513464198088432703740235809750086, 260164856246875128414856050059044944603827341335055640029446918788685193260697037472532365660518180764802293103779339036477881931632860924015750903685207230631257, [260164856246875128414856050059044944603827341335055640029446918788685201802289680998203033048555093861548582671194742578482056853210672547097009138372283109660433], [54164632003462294731905913042295103971865491867608342176728339263806245218294538282974927219776809885084463978481259623153675811420910494178802888780124582217787]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r254 : PLift (rowOK 254 45 6 [⟨2250269963912188277, 2, [(146273, 1), (94999, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨31503779494770635879, 2, [(2250269963912188277, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨147512291163847583, 5, [(42131, 1), (7, 1), (2, 1)], 0, 0, 0, [], 1, 0, 0, [401452], []⟩, ⟨5972341957211081, 2, [(2531, 1), (11, 2)], 0, 0, 0, [], 1, 0, 0, [9889], []⟩, ⟨7194859503701, 2, [(47, 1), (5, 2), (11, 1), (2, 2)], 0, 0, 0, [], 1, 0, 0, [40860], []⟩, ⟨3453532561776481, 2, [(7194859503701, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨2447209, 2, [(829, 1)], 0, 0, 0, [], 1, 0, 0, [464], []⟩, ⟨1332517, 2, [(111043, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨129090890314052317956026479123421218411459140151397796160320558498827854715948404952959279569559335336823951007425308010864289328830643079179188483027129741508401235141638524852578203261352252894217760841053026665014303270646796996829527733886875071, 0, [], 3, 129090890314052317956026479123421218411459140151397796160320558498827854715948404952959279569559335336823951007425308010864289328830643079179188483027129741508401235141638524852578203261352252894217760841053026665014303270646796996829527733886875069, 129090890314052317956026479123421218411459140151397796160320558498827854715948404952959279569559335336823951007425308010864289328830643079179188483027129741508401235141638524852578203261352252894217760841053026665014303270646796996829527733886875070, [(31503779494770635879, 1), (147512291163847583, 1), (5972341957211081, 1), (3453532561776481, 1), (2447209, 1), (1332517, 1), (228409, 1)], 2, 0, 0, [44737808584723667353912379358019138474363559708700415811029119096620325179909403022763], [26655271791139913869085304893455208572048995404027901429239611991037844464080364795066]⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111111, 0, [], 3, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111109, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111110, [(129090890314052317956026479123421218411459140151397796160320558498827854715948404952959279569559335336823951007425308010864289328830643079179188483027129741508401235141638524852578203261352252894217760841053026665014303270646796996829527733886875071, 1)], 0, 129090890314052317956026479123421218411459140151397796160320558498827854715948404952959279569559335336823951007425308010864289328830643079179188483027129741508401235141638524852578203261352252894217760841053026665014303270646796996829527733886875070, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r255 : PLift (rowOK 255 244 8 [⟨44005471, 2, [(50581, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1997760372457, 0, [], 5, 998880186227, 998880186228, [(44005471, 1)], 0, 44005470, 0, [], []⟩, ⟨1589119318019, 0, [], 7, 1059412878678, 1059412878679, [(562333, 1), (3623, 1)], 0, 2037332458, 0, [], []⟩, ⟨6785280162282866303593, 5, [(47, 1), (13, 1), (3, 2), (2, 3)], 5, 3392640081141433151795, 3392640081141433151796, [(3877, 1), (823, 1)], 0, 137043614449, 0, [], []⟩, ⟨1214250905041, 2, [(9967, 1), (4657, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨310653912125321210799806222715967985215200798527258657343132753603338759137144978139985032997749302496014168678337612464972777171114443091327, 2, [(1997760372457, 1), (1589119318019, 1), (881, 1), (3, 3)], 3, 310653912125321210799806222715967985215200798527258657343132753603338759137144978139985032997749302496014168678337612464972777171114443091325, 310653912125321210799806222715967985215200798527258657343132753603338759137144978139985032997749302496014168678337612464972777171114443091326, [(6785280162282866303593, 1), (1214250905041, 1), (151423, 1), (4877, 1)], 0, 59021069978006456721834992702742735817588949595842915214207961273564288, 0, [], []⟩, ⟨58069570239160924321580275532641119597059155455406465439499158085033321223095716755955602921175838756701610045408085033519723289079896554258752503289773490444087917, 2, [(310653912125321210799806222715967985215200798527258657343132753603338759137144978139985032997749302496014168678337612464972777171114443091327, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨12664672064244680775371664640653910000670942695593011400717890172961731731666485463995994213146179484841378657724962807016370514477226164191394021662394801867739318512976428527204619380423524714385184350889, 0, [], 3, 12664672064244680775371664640653910000670942695593011400717890172961731731666485463995994213146179484841378657724962807016370514477226164191394021662394801867739318512976428527204619380423524714385184350887, 12664672064244680775371664640653910000670942695593011400717890172961731731666485463995994213146179484841378657724962807016370514477226164191394021662394801867739318512976428527204619380423524714385184350888, [(58069570239160924321580275532641119597059155455406465439499158085033321223095716755955602921175838756701610045408085033519723289079896554258752503289773490444087917, 1)], 0, 58069570239160924321580275532641119597059155455406465439499158085033321223095716755955602921175838756701610045408085033519723289079896554258752503289773490444087916, 0, [], []⟩, ⟨1409303104240822361777253912386086358091985018688984676198457770288789613474863650765898373735873917861984041213795359024074535308627765675235329319645386402011270222955719812652935480721110807659337158893476966666913, 0, [], 3, 1409303104240822361777253912386086358091985018688984676198457770288789613474863650765898373735873917861984041213795359024074535308627765675235329319645386402011270222955719812652935480721110807659337158893476966666911, 1409303104240822361777253912386086358091985018688984676198457770288789613474863650765898373735873917861984041213795359024074535308627765675235329319645386402011270222955719812652935480721110807659337158893476966666912, [(12664672064244680775371664640653910000670942695593011400717890172961731731666485463995994213146179484841378657724962807016370514477226164191394021662394801867739318512976428527204619380423524714385184350889, 1)], 0, 12664672064244680775371664640653910000670942695593011400717890172961731731666485463995994213146179484841378657724962807016370514477226164191394021662394801867739318512976428527204619380423524714385184350888, 0, [], []⟩, ⟨21657764226678936698952646276422607958286495275526934076231153857960275608473023824238905628841274438014626493969737504418578525156822618100502073209466240354825421540559290833544268422303583212196087568773192702370718913057, 2, [(1409303104240822361777253912386086358091985018688984676198457770288789613474863650765898373735873917861984041213795359024074535308627765675235329319645386402011270222955719812652935480721110807659337158893476966666913, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(21657764226678936698952646276422607958286495275526934076231153857960275608473023824238905628841274438014626493969737504418578525156822618100502073209466240354825421540559290833544268422303583212196087568773192702370718913057, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r256 : PLift (rowOK 256 195 5 [⟨508046399964350773541, 3, [(4567, 1), (457, 1), (7, 1)], 0, 0, 0, [], 1, 0, 0, [12322111], []⟩, ⟨658880010032703950811771699861094873408104503412007718249324423, 2, [(508046399964350773541, 1), (58199, 1)], 0, 0, 0, [], 1, 0, 0, [29372982261579363407464415], []⟩, ⟨11793151955317855779862965612925139537337229253177245198224923565703129193, 0, [], 3, 11793151955317855779862965612925139537337229253177245198224923565703129191, 11793151955317855779862965612925139537337229253177245198224923565703129192, [(658880010032703950811771699861094873408104503412007718249324423, 1)], 0, 658880010032703950811771699861094873408104503412007718249324422, 0, [], []⟩, ⟨7054860271053181843928912737922374424483542267284256692625984584255688518680686144231, 0, [], 3, 7054860271053181843928912737922374424483542267284256692625984584255688518680686144229, 7054860271053181843928912737922374424483542267284256692625984584255688518680686144230, [(11793151955317855779862965612925139537337229253177245198224923565703129193, 1)], 0, 11793151955317855779862965612925139537337229253177245198224923565703129192, 0, [], []⟩, ⟨627275846140422610471095347179629999578529677153312399568146793324510288949974527828155133, 0, [], 3, 627275846140422610471095347179629999578529677153312399568146793324510288949974527828155131, 627275846140422610471095347179629999578529677153312399568146793324510288949974527828155132, [(7054860271053181843928912737922374424483542267284256692625984584255688518680686144231, 1)], 0, 7054860271053181843928912737922374424483542267284256692625984584255688518680686144230, 0, [], []⟩, ⟨3367557545838728857480851434667830264149579886422910401563378626895567427688518239489875898060394962232230816101, 0, [], 3, 3367557545838728857480851434667830264149579886422910401563378626895567427688518239489875898060394962232230816099, 3367557545838728857480851434667830264149579886422910401563378626895567427688518239489875898060394962232230816100, [(627275846140422610471095347179629999578529677153312399568146793324510288949974527828155133, 1)], 0, 627275846140422610471095347179629999578529677153312399568146793324510288949974527828155132, 0, [], []⟩, ⟨114631658860350330308648182836092942191651699333835870069217408459525115238517160872235375569975844514385136980078041, 2, [(3367557545838728857480851434667830264149579886422910401563378626895567427688518239489875898060394962232230816101, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨57455211605604734425856926734887234504424539973912606974972206696927868093799470081484760661231569431416955251668552583509126077141330860727999194481222549709, 2, [(114631658860350330308648182836092942191651699333835870069217408459525115238517160872235375569975844514385136980078041, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨6021765817960221005705212777230061273939727185585832511832887039491615999174934860300254795382358328967948246016877659172424485893028604851180139575187972989900873, 2, [(57455211605604734425856926734887234504424539973912606974972206696927868093799470081484760661231569431416955251668552583509126077141330860727999194481222549709, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨5170108310007949902744544081168044825007595384667506434162943791362494930925235839753643431326247452368921205357690344621824657104499432325612361343293090877404689274491975292706365812869479455065920301611908121501683475447, 0, [], 5, 2585054155003974951372272040584022412503797692333753217081471895681247465462617919876821715663123726184460602678845172310912328552249716162806180671646545438702344637245987646353182906434739727532960150805954060750841737722, 2585054155003974951372272040584022412503797692333753217081471895681247465462617919876821715663123726184460602678845172310912328552249716162806180671646545438702344637245987646353182906434739727532960150805954060750841737723, [(6021765817960221005705212777230061273939727185585832511832887039491615999174934860300254795382358328967948246016877659172424485893028604851180139575187972989900873, 1)], 0, 6021765817960221005705212777230061273939727185585832511832887039491615999174934860300254795382358328967948246016877659172424485893028604851180139575187972989900872, 0, [], []⟩, ⟨2267573696145124716553287981859410430839002267573696145124724716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839, 0, [], 3, 2267573696145124716553287981859410430839002267573696145124724716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430837, 2267573696145124716553287981859410430839002267573696145124724716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430838, [(5170108310007949902744544081168044825007595384667506434162943791362494930925235839753643431326247452368921205357690344621824657104499432325612361343293090877404689274491975292706365812869479455065920301611908121501683475447, 1)], 0, 5170108310007949902744544081168044825007595384667506434162943791362494930925235839753643431326247452368921205357690344621824657104499432325612361343293090877404689274491975292706365812869479455065920301611908121501683475446, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(2267573696145124716553287981859410430839002267573696145124724716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839002267573696145124716553287981859410430839, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r257 : PLift (rowOK 257 12 4 [⟨165370730321431769, 3, [(1009, 1), (79, 1), (2, 3), (7, 1)], 3, 165370730321431767, 165370730321431768, [(167, 1)], 0, 142842113, 0, [], []⟩, ⟨225482813, 2, [(526829, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨3542138248384531, 2, [(3, 2)], 3, 3542138248384529, 3542138248384530, [(149111, 1), (137, 1)], 0, 163425655, 0, [], []⟩, ⟨10307622302798985211, 2, [(3542138248384531, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨59012285646914651, 2, [(4049, 1)], 7, 39341523764609766, 39341523764609767, [(73757, 1)], 0, 34813303, 0, [], []⟩, ⟨67326319, 2, [(379, 1), (139, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨290638763125819077948041125163788690815857110768332788356483469872724170894687576840886676201653688942699434231527248649602124485056925408550429079299, 2, [(165370730321431769, 1), (225482813, 1), (1231, 1), (3, 1)], 3, 156497795529287195818175990472809295054692290413717655268875714546851476635601002914323594877813524815299695355437749272862682415030652143065615658083, 178854623462042509506486846254639194348219760472820177450143673767830259012115431902084108431786885503199651834785999168985922760035031020646417894953, [(10307622302798985211, 1), (59012285646914651, 1), (67326319, 1), (5, 2), (2, 2)], 0, 230083512119155125517270289184123909406941344989178288585416208095706234299, 0, [], []⟩, ⟨219854854726239402339953208438197884591395155703103039199791652067721613343677549352304693545862466718065009169902926164085269373188928406509955660688424870826471227920379576949951, 0, [], 11, 43970970945247880467990641687639576918279031140620607839958330413544322668735509870460938709172493343613001833980585232817053874637785681301991132137684974165294245584075915389989, 43970970945247880467990641687639576918279031140620607839958330413544322668735509870460938709172493343613001833980585232817053874637785681301991132137684974165294245584075915389990, [(290638763125819077948041125163788690815857110768332788356483469872724170894687576840886676201653688942699434231527248649602124485056925408550429079299, 1)], 0, 290638763125819077948041125163788690815857110768332788356483469872724170894687576840886676201653688942699434231527248649602124485056925408550429079298, 0, [], []⟩, ⟨32098808790030952741633168431976891150343692732653043723169581201887355548176922205436485257695920140837491338805827219956449328485583547350453526460510031140664799276375418234692847, 2, [(219854854726239402339953208438197884591395155703103039199791652067721613343677549352304693545862466718065009169902926164085269373188928406509955660688424870826471227920379576949951, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨783194210171784180089225130452628512535903645517834333792771799781995910586904828078042639078043622131625864049738102670051038515715612932298875870681061729116283302911991029122549598472600622830107826297004283997, 2, [(32098808790030952741633168431976891150343692732653043723169581201887355548176922205436485257695920140837491338805827219956449328485583547350453526460510031140664799276375418234692847, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111111, 0, [], 11, 2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222822222222221, 2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222822222222222, [(783194210171784180089225130452628512535903645517834333792771799781995910586904828078042639078043622131625864049738102670051038515715612932298875870681061729116283302911991029122549598472600622830107826297004283997, 1)], 0, 783194210171784180089225130452628512535903645517834333792771799781995910586904828078042639078043622131625864049738102670051038515715612932298875870681061729116283302911991029122549598472600622830107826297004283996, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r258 : PLift (rowOK 258 129 0 [⟨2182600451, 0, [], 11, 436520089, 436520090, [(162251, 1)], 0, 162250, 0, [], []⟩, ⟨1265011073, 2, [(227, 1), (197, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨57009401, 2, [(947, 1), (43, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨6187457, 3, [(11, 2), (2, 6)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨5882353, 2, [(61, 1), (7, 2)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨210769832431, 2, [(9829, 1), (1847, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨8330682589, 2, [(211, 1), (2, 2)], 7, 2776894195, 2776894196, [(59, 1), (5, 1)], 0, 60769, 0, [], []⟩, ⟨340584949, 2, [(860063, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨281988929, 2, [(19937, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1527791, 2, [(43, 1), (19, 1), (17, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 3, [(2182600451, 1), (1265011073, 1), (57009401, 1), (6187457, 1), (5882353, 1), (976193, 1), (69857, 1), (19841, 1), (1409, 1), (641, 1), (449, 1), (353, 1), (137, 1), (11, 2), (101, 1), (73, 1), (17, 1), (13, 1), (7, 1), (5, 1)], 7, 74074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074073407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 74074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074073407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(210769832431, 1), (8330682589, 1), (340584949, 1), (281988929, 1), (1527791, 1), (173, 1), (79, 1), (37, 1), (2, 3)], 0, 444261796871103480023024990683763735430918272838972410663810628853029127908968023005823776091716540792721100821281566559756225071, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r259 : PLift (rowOK 259 166 8 [⟨59155283532478373, 2, [(4651, 1), (1847, 1), (139, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨7623104767696358015017, 0, [], 5, 3811552383848179007507, 3811552383848179007508, [(59155283532478373, 1)], 0, 59155283532478372, 0, [], []⟩, ⟨17533140965701623434539099, 0, [], 3, 17533140965701623434539097, 17533140965701623434539098, [(7623104767696358015017, 1)], 0, 7623104767696358015016, 0, [], []⟩, ⟨79499705506150085669, 2, [(643, 1)], 3, 79499705506150085667, 79499705506150085668, [(19889, 1), (4651, 1)], 0, 43384253590, 0, [], []⟩, ⟨3034087076093349929, 3, [(2749, 1), (29, 1), (2, 3)], 3, 1654956586960009051, 275826097826668175, [(673, 1), (5, 1)], 0, 1815087729, 0, [], []⟩, ⟨62795110607, 0, [], 5, 31397555302, 31397555303, [(317609, 1)], 0, 317608, 0, [], []⟩, ⟨1965415087, 2, [(4133, 1), (911, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1842541764362636892223, 2, [(61007, 1), (8467, 1), (193, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨5548858270321, 2, [(623641, 1), (283, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨10368587, 0, [], 5, 5184292, 5184293, [(864049, 1)], 0, 864048, 0, [], []⟩, ⟨1355506115683, 0, [], 3, 1355506115681, 1355506115682, [(10368587, 1)], 0, 10368586, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(17533140965701623434539099, 1), (79499705506150085669, 1), (3034087076093349929, 1), (62795110607, 1), (1965415087, 1)], 7, 740740740740740740740740740740740740740740740740740740740740740740740740740740740740740740787407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 740740740740740740740740740740740740740740740740740740740740740740740740740740740740740740787407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(1842541764362636892223, 1), (5548858270321, 1), (1355506115683, 1)], 0, 2690348103748149788128151054102975162432248664495072400631094920333669189201113646117765154594839412320924462087698140788857222256, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r260 : PLift (rowOK 260 57 7 [⟨5359231, 2, [(863, 1)], 0, 0, 0, [], 1, 0, 0, [168], []⟩, ⟨3243100387423708899979, 2, [(41, 1)], 3, 3243100387423708899977, 3243100387423708899978, [(5359231, 1)], 4, 214369239, 608071741978271, [608071752645105], [569503902776742]⟩, ⟨114670919687, 2, [(14177, 1)], 0, 0, 0, [], 1, 0, 0, [7627], []⟩, ⟨246448363904041211041375601, 2, [(5, 2)], 3, 246448363904041211041375599, 246448363904041211041375600, [(68891, 1), (61, 1), (53, 1)], 4, 2004521426, 411908805351494525, [411908806548110670], [828247414781303779]⟩, ⟨18317782531378196713093493, 2, [(317, 1), (101, 1)], 3, 18317782531378196713093491, 18317782531378196713093492, [(25111, 1), (131, 1)], 3, 73712034727, 3232803674477446, [3232792342014060], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111, 2, [(3243100387423708899979, 1), (114670919687, 1), (74219, 1), (1543, 1), (347, 1), (67, 1), (5, 1)], 11, 2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222223422222222222222222222222222222222222222222222222222222221, 2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222223422222222222222222222222222222222222222222222222222222222, [(246448363904041211041375601, 1), (18317782531378196713093493, 1), (4457, 1), (2, 3)], 4, 483059701009683626684064708160259212804850553624894459955904177264097366714505436637582242589349997951, 16423514819764721799789515389411629092826111685251128613384381623649492738299443427090900667375617348607565258525941899747434453425077138507221395019766008250, [16423514819764721799789515389411629092826111685251128614737455095807785034558605355477959391555127043310723624868488009814239851500461477523326507984236145856], [111848498862511404792516114076233171479583513545068832280632998134229670420225386840746953885101111466909236578854584899396011609965322043607145164151349702619]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r261 : PLift (rowOK 261 150 3 [⟨5623031847821985731601834161, 3, [(35977, 1), (3581, 1), (2, 4)], 0, 0, 0, [], 1, 0, 0, [947200764], []⟩, ⟨64635786506264896655810431, 3, [(1847, 1), (17, 1), (5, 1)], 3, 64635786506264896655810429, 64635786506264896655810430, [(2687, 1), (563, 1), (2, 7)], 0, 5616217615871, 0, [], []⟩, ⟨4055501219603, 0, [], 5, 2027750609800, 2027750609801, [(421, 1), (79, 1)], 2, 0, 0, [9462], [23797]⟩, ⟨5304595595240723, 0, [], 5, 2652297797620360, 2652297797620361, [(4055501219603, 1)], 0, 4055501219602, 0, [], []⟩, ⟨3838089232319, 2, [(1217, 1), (37, 1)], 0, 0, 0, [], 1, 0, 0, [41073], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111113111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 7, 74074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074075407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 74074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074075407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(5623031847821985731601834161, 1), (64635786506264896655810431, 1), (5304595595240723, 1), (3838089232319, 1), (27961, 1), (3541, 1)], 2, 0, 0, [98520803671876123441580321149121610755580575042528859654965494308544749819791308563244460], [634117389548100434916361501430469611013631157012266948095813953854187329692678936836054907]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r262 : PLift (rowOK 262 183 2 [⟨190478419, 2, [(6547, 1), (373, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1900381976777332243781, 0, [], 3, 1900381976777332243779, 1900381976777332243780, [(190478419, 1), (1627, 1)], 0, 309908387712, 0, [], []⟩, ⟨1829868947, 0, [], 5, 914934472, 914934473, [(891749, 1)], 0, 891748, 0, [], []⟩, ⟨182928994880096828194921, 2, [(17041, 1), (5081, 1), (839, 1), (3, 3)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨205975571786525158557604375582672883, 2, [(182928994880096828194921, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨2709214623443, 2, [(2203, 1)], 5, 1354607311720, 1354607311721, [(29059, 1)], 0, 16156803, 0, [], []⟩, ⟨37929004728203, 2, [(2709214623443, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨258284083002671768544121, 2, [(37929004728203, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨2027932327, 2, [(12703, 1), (181, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨55119200647859, 0, [], 17, 20669700242946, 20669700242947, [(2027932327, 1)], 0, 2027932326, 0, [], []⟩, ⟨1984291223322923, 0, [], 5, 992145611661460, 992145611661461, [(55119200647859, 1)], 0, 55119200647858, 0, [], []⟩, ⟨409287844887479389673, 2, [(1984291223322923, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨344240249, 0, [], 3, 344240247, 344240248, [(458987, 1)], 0, 458986, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 3, [(1900381976777332243781, 1), (1829868947, 1), (19709, 1), (521, 1), (101, 1), (5, 1)], 7, 740740740740740740740740740740740740740740740740740740740740740740740740740741407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 740740740740740740740740740740740740740740740740740740740740740740740740740741407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(205975571786525158557604375582672883, 1), (258284083002671768544121, 1), (409287844887479389673, 1), (344240249, 1), (11, 1), (2, 3), (3, 1)], 0, 10849485095608065995086592349026669748510183593594699407395152748408771668006204607775325533895193128159345870056772927598407209751, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r263 : PLift (rowOK 263 76 6 [⟨2113254511781407, 3, [(17, 1), (7, 1)], 3, 2113254511781405, 2113254511781406, [(33317, 1), (2, 5)], 0, 60770207, 0, [], []⟩, ⟨10118262602409376717, 2, [(2113254511781407, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨190270245190721052150060011, 0, [], 17, 71351341946520394556272503, 71351341946520394556272504, [(10118262602409376717, 1)], 0, 10118262602409376716, 0, [], []⟩, ⟨52082938485583, 2, [(2999, 1)], 3, 52082938485581, 52082938485582, [(509, 1), (2, 4)], 0, 18095967, 0, [], []⟩, ⟨5598019877, 0, [], 3, 5598019875, 5598019876, [(19739, 1), (4297, 1)], 0, 84818482, 0, [], []⟩, ⟨1191788963, 0, [], 5, 595894480, 595894481, [(1283, 1), (3, 4)], 0, 103922, 0, [], []⟩, ⟨23314772383147363, 2, [(73721, 1), (13, 1)], 3, 23314772383147361, 23314772383147362, [(179, 1)], 0, 97754047, 0, [], []⟩, ⟨1139084547420821, 2, [(313783, 1), (1013, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1812819301, 2, [(5, 2)], 7, 604273099, 604273100, [(17477, 1)], 0, 17476, 0, [], []⟩, ⟨146603661916733259260446603062991338060834584950109482754992112195013858516076374366654993299979753977105307450754201650939134001773190122807108322306721376619719339666381544981120162351987019326251669548177, 2, [(190270245190721052150060011, 1), (52082938485583, 1), (5598019877, 1), (1191788963, 1), (10103, 1)], 5, 73301830958366629630223301531495669030417292475054741377496056097506929258038187183327496649989876988552653725377100825469567000886595061403554161153360688309859669833190772490560081175993509663125834774087, 73301830958366629630223301531495669030417292475054741377496056097506929258038187183327496649989876988552653725377100825469567000886595061403554161153360688309859669833190772490560081175993509663125834774088, [(23314772383147363, 1), (1139084547420821, 1), (1812819301, 1)], 0, 4310104666411637299173395716902711368939852726242355165800656422625613705823609142648115176951173683401, 0, [], []⟩, ⟨323736964330727049225395003654461961288082417031390456471573377795525075741495328508571451044397522398994569516728374730574017017951705899699096097315039502235279052427794206656180511397751759840392749961256273603249233652901447709361, 0, [], 3, 323736964330727049225395003654461961288082417031390456471573377795525075741495328508571451044397522398994569516728374730574017017951705899699096097315039502235279052427794206656180511397751759840392749961256273603249233652901447709359, 323736964330727049225395003654461961288082417031390456471573377795525075741495328508571451044397522398994569516728374730574017017951705899699096097315039502235279052427794206656180511397751759840392749961256273603249233652901447709360, [(146603661916733259260446603062991338060834584950109482754992112195013858516076374366654993299979753977105307450754201650939134001773190122807108322306721376619719339666381544981120162351987019326251669548177, 1)], 0, 146603661916733259260446603062991338060834584950109482754992112195013858516076374366654993299979753977105307450754201650939134001773190122807108322306721376619719339666381544981120162351987019326251669548176, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(323736964330727049225395003654461961288082417031390456471573377795525075741495328508571451044397522398994569516728374730574017017951705899699096097315039502235279052427794206656180511397751759840392749961256273603249233652901447709361, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r264 : PLift (rowOK 264 152 5 [⟨7866447926358949023215989, 3, [(2579, 1), (3, 4)], 19, 874049769595438780357331, 874049769595438780357332, [(118903, 1)], 3, 6909334426, 681283261070543, [681260167647579], []⟩, ⟨1531180332691, 0, [], 3, 1531180332689, 1531180332690, [(389, 1), (109, 1)], 2, 0, 0, [28641], [13760]⟩, ⟨37454929, 2, [(5867, 1)], 0, 0, 0, [], 1, 0, 0, [516], []⟩, ⟨14881787, 0, [], 5, 7440892, 7440893, [(21757, 1)], 0, 21756, 0, [], []⟩, ⟨10954847, 2, [(782489, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨29662610153401, 19, [(5, 2), (3, 2), (2, 3), (7, 1)], 17, 3707826269174, 3707826269175, [(47, 1)], 3, 289801, 2273153402, [2273127303], []⟩, ⟨3279559, 2, [(2287, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨12772225118348522826273802973554884954284919529902636506912493304657219602769441510461911392868832141741513404766981883685861291571186096666325456692170548470794365060979794457783660437765289879442040144842807314394312884135158497755483, 2, [(7866447926358949023215989, 1), (1531180332691, 1), (37454929, 1), (14881787, 1), (10954847, 1)], 5, 6386112559174261413136901486777442477142459764951318253456246652328609801384720755230955696434416070870756702383490941842930645785593048333162728346085274235397182530489897228891830218882644939721020072421403657197156442067579248877740, 6386112559174261413136901486777442477142459764951318253456246652328609801384720755230955696434416070870756702383490941842930645785593048333162728346085274235397182530489897228891830218882644939721020072421403657197156442067579248877741, [(29662610153401, 1), (3279559, 1), (34843, 1), (2069, 1), (3, 2), (7, 1)], 3, 22721095994303993764006641851157130234204085292723401789145113765777383293007718336972261, 847285245398512218287219094350716577300763236394392876698406642518624633585326807060238046370188319110496206926077556567012249104312628210569856392, [847285245398512218287219094350716577300763236394392876698376493934808940599149598649298366788705148926223416185978071959263363412455427619961915105], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(12772225118348522826273802973554884954284919529902636506912493304657219602769441510461911392868832141741513404766981883685861291571186096666325456692170548470794365060979794457783660437765289879442040144842807314394312884135158497755483, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r265 : PLift (rowOK 265 116 7 [⟨261523067492745388352336268797, 2, [(16927, 1), (12967, 1), (2999, 1)], 0, 0, 0, [], 1, 0, 0, [446730293159], []⟩, ⟨73749505032954199515358827800753, 0, [], 3, 73749505032954199515358827800751, 73749505032954199515358827800752, [(261523067492745388352336268797, 1)], 0, 261523067492745388352336268796, 0, [], []⟩, ⟨6904768718308756045501873, 10, [(166741, 1), (2, 4), (11, 1), (3, 2)], 0, 0, 0, [], 1, 0, 0, [244874484], []⟩, ⟨406896038351237927, 2, [(4049, 1), (31, 1)], 5, 203448019175618962, 203448019175618963, [(1427, 1), (23, 1)], 0, 3400058673, 0, [], []⟩, ⟨2003359, 2, [(47699, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨4115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337450781893004115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337448559670781893, 0, [], 5, 2057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168725390946502057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168724279835390945, 2057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168725390946502057613168724279835390946502057613168724279835390946502057613168724279835390946502057613168724279835390946, [(73749505032954199515358827800753, 1), (6904768718308756045501873, 1), (406896038351237927, 1), (2003359, 1), (19163, 1), (15013, 1)], 2, 0, 0, [82291457616931561891486461205076530918405280316481818097992336037498880241379372357262169], [37129753984378947927951971152852012947642891139274501092432394417842336026542815735083254]⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(4115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337450781893004115226337448559670781893004115226337448559670781893004115226337448559670781893004115226337448559670781893, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r266 : PLift (rowOK 266 49 7 [⟨187435373, 0, [], 3, 187435371, 187435372, [(16111, 1)], 0, 16110, 0, [], []⟩, ⟨1503983677284399094029095061769, 2, [(187435373, 1), (17359, 1)], 0, 0, 0, [], 1, 0, 0, [483546244161], []⟩, ⟨16186699, 2, [(2819, 1)], 0, 0, 0, [], 1, 0, 0, [103], []⟩, ⟨13202997625089481211, 0, [], 7, 8801998416726320806, 8801998416726320807, [(16186699, 1)], 2, 0, 0, [5609079], [10577620]⟩, ⟨240319297, 2, [(3137, 1)], 0, 0, 0, [], 1, 0, 0, [1319], []⟩, ⟨4886227, 2, [(769, 1)], 0, 0, 0, [], 1, 0, 0, [201], []⟩, ⟨6517555085780396353, 2, [(4886227, 1)], 0, 0, 0, [], 1, 0, 0, [734007], []⟩, ⟨39579013383206725764143333, 0, [], 3, 39579013383206725764143331, 39579013383206725764143332, [(6517555085780396353, 1)], 0, 6517555085780396352, 0, [], []⟩, ⟨36016902178718120445370433029, 0, [], 7, 12005634059572706815123477675, 12005634059572706815123477676, [(39579013383206725764143333, 1)], 0, 39579013383206725764143332, 0, [], []⟩, ⟨360169021787181204453704330291, 2, [(36016902178718120445370433029, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨96584447, 2, [(405817, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨39406454377, 2, [(96584447, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111111111111111111, 2, [(1503983677284399094029095061769, 1), (13202997625089481211, 1), (240319297, 1)], 7, 7407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407447407407407407407407407407407407407407407407407406, 7407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407447407407407407407407407407407407407407407407407407, [(360169021787181204453704330291, 1), (39406454377, 1), (13693, 1), (233, 1)], 3, 194888854823074030932354047373932405348624984904402581225397801930115137093291495391409029609824887652071, 98643929740766778864270930081921479753846099263578839572165719158286999141681810775946560705164870506975364224452055645357076841655784294498809167629749012372817, [98643929740766778864270930081921479753846099263578839571940442019788750536994599232811395558560961594683820561618527241628145785711006253898584808271841140585745], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r267 : PLift (rowOK 267 84 6 [⟨26740484840977, 2, [(139, 1), (71, 1), (17, 1)], 0, 0, 0, [], 1, 0, 0, [558], []⟩, ⟨37917307, 2, [(300931, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨413774503, 2, [(17579, 1)], 0, 0, 0, [], 1, 0, 0, [5958], []⟩, ⟨3920715726977573743332317629, 2, [(413774503, 1), (29, 1)], 0, 0, 0, [], 1, 0, 0, [5965092763], []⟩, ⟨18251935915225739682299873, 3, [(2339, 1), (373, 1), (2, 5), (19, 1)], 0, 0, 0, [], 1, 0, 0, [302541018], []⟩, ⟨19200673, 2, [(313, 1)], 0, 0, 0, [], 1, 0, 0, [307], []⟩, ⟨94486355035012692581721861529217750556187283148749924358856830187205822016649675634623009937548688770512230413204189824308856162928341913951477497574170205865827903368384336432578329788775591184056761141551477276578902648977178019006312364423148211, 3, [(26740484840977, 1), (37917307, 1), (24889, 1), (59, 1), (5, 1), (3, 1), (2, 1)], 3, 94486355035012692581721861529217750556187283148749924358856830187205822016649675634623009937548688770512230413204189824308856162928341913951477497574170205865827903368384336432578329788775591184056761141551477276578902648977178019006312364423148209, 94486355035012692581721861529217750556187283148749924358856830187205822016649675634623009937548688770512230413204189824308856162928341913951477497574170205865827903368384336432578329788775591184056761141551477276578902648977178019006312364423148210, [(3920715726977573743332317629, 1), (18251935915225739682299873, 1), (19200673, 1), (163, 1), (17, 1)], 4, 56742933916033173469977712715364542039139338875085515154891248250097259170875344427961059911, 259366348162411799156802025921477020194456969715994317562368391003309069876413687160359779653677696232163358685463947843557230614422897693471399188426434500, [259366348162411799156802025921477020194456969715994317562368391731902857809508065351474964102810328259320198865912696981805260130672659505550189114232211950], [388136988245184397980603128707317221955833137849872557225524256497887891207013550433511852118830706775058245686654594630976090008220072434388589465453723367]⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(94486355035012692581721861529217750556187283148749924358856830187205822016649675634623009937548688770512230413204189824308856162928341913951477497574170205865827903368384336432578329788775591184056761141551477276578902648977178019006312364423148211, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r268 : PLift (rowOK 268 63 2 [⟨1221751, 2, [(181, 1)], 0, 0, 0, [], 1, 0, 0, [51], []⟩, ⟨157785363675809239, 2, [(1221751, 1)], 0, 0, 0, [], 1, 0, 0, [496531], []⟩, ⟨157442319323109964654694305027, 2, [(10103, 1), (53, 1), (3, 1)], 3, 76593560751783226048229661904, 68083165112696200931759699471, [(229, 2), (2, 2)], 3, 245489745895, 326875432731522884, [326874469413172508], []⟩, ⟨12802601248942376297, 2, [(2521, 1), (587, 1), (359, 1)], 0, 0, 0, [], 1, 0, 0, [192050886], []⟩, ⟨33416389399, 2, [(347, 1), (7, 1), (3, 1)], 0, 0, 0, [], 1, 0, 0, [2230], []⟩, ⟨1374997522053537452249406253742038519796291412089391143768307076071073877085404786050522486303881239822600488124878810768025176381800942794787767941305748135604407008922268895666190920415669773620832266087572767792957261598869982898703758551266059, 2, [(157785363675809239, 1)], 7, 916665014702358301499604169161359013197527608059594095845538050714049251390269857367014990869254159881733658749919207178683450921200628529858511960870498757069604672614845930444127280277113182413888177391715178528638174399246655265802505700844038, 916665014702358301499604169161359013197527608059594095845538050714049251390269857367014990869254159881733658749919207178683450921200628529858511960870498757069604672614845930444127280277113182413888177391715178528638174399246655265802505700844039, [(157442319323109964654694305027, 1), (12802601248942376297, 1), (33416389399, 1), (988693, 1), (2551, 1), (227, 1)], 4, 763853210996180185769978206358651475437728186636034194414506442080422613216470482377005, 131463902837907803450398825894486485937102568628090897038218558901065549353638949501795700595346466775722596086914988757452349914215132896341192637866038832077, [131463902837907803450398825894486485937102568628090897038218558901065570271890916338352453222453588373751923537910944097943982611710858632513653884652714626700], [103186177668083524066122355430850982486728388606479531015051863732890682711380132271473876712406685976095738992666553738193765099218679721312677939903378549435]⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111111111111111111111111111111111111111111, 0, [], 3, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111111111111111111111111111111111111111109, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111111111111111111111111111111111111111110, [(1374997522053537452249406253742038519796291412089391143768307076071073877085404786050522486303881239822600488124878810768025176381800942794787767941305748135604407008922268895666190920415669773620832266087572767792957261598869982898703758551266059, 1)], 0, 1374997522053537452249406253742038519796291412089391143768307076071073877085404786050522486303881239822600488124878810768025176381800942794787767941305748135604407008922268895666190920415669773620832266087572767792957261598869982898703758551266058, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111, 2, [(111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111111111111111111111111111111111111111111, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r269 : PLift (rowOK 269 247 6 [⟨373309917297686207, 2, [(2113, 1), (811, 1)], 0, 0, 0, [], 1, 0, 0, [639709], []⟩, ⟨52842018793487482600849, 0, [], 7, 17614006264495827533615, 17614006264495827533616, [(373309917297686207, 1)], 0, 373309917297686206, 0, [], []⟩, ⟨424448080614221368643, 0, [], 5, 212224040307110684320, 212224040307110684321, [(108881, 1), (34607, 1)], 2, 0, 0, [3370820089], [397224678]⟩, ⟨64030847191343378506973663, 0, [], 5, 32015423595671689253486830, 32015423595671689253486831, [(76343, 1), (37, 1), (2, 5), (29, 1)], 2, 0, 0, [1913205273], [708107975]⟩, ⟨2363374719907897, 2, [(1667, 1), (307, 1)], 0, 0, 0, [], 1, 0, 0, [358096], []⟩, ⟨84673681639, 12, [(13, 2), (7, 1), (3, 1), (2, 1)], 0, 0, 0, [], 1, 0, 0, [4590], []⟩, ⟨11111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(52842018793487482600849, 1), (424448080614221368643, 1), (81299, 1)], 3, 11111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 11111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(64030847191343378506973663, 1), (2363374719907897, 1), (84673681639, 1), (6067, 1), (199, 1)], 4, 10857546363773422136603970176462668151743394327418684032723473217501803266063304438493801869347201774998726, 218045210321844158423166326313448473789401974841415815088419808715572801790900373333237185905400983895257549904460774453012203197343833189306784274803208263368134166, [218045210321844158423166326313448473789401974841415815088419910631236023290979933254249989101634196158679779457627320744576567897254149820935188022648948568447595469], [218353919540552494742512152835990011379919694418507111377423306765895510516924044208271982808081194458512198949279309166561098605395347682871544358896727901387524726]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r270 : PLift (rowOK 270 225 2 [⟨89708887310533, 2, [(102679, 1)], 5, 44854443655265, 44854443655266, [(17293, 1)], 0, 612172199, 0, [], []⟩, ⟨848255131, 2, [(71947, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨2906161, 2, [(12109, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨25325405369633, 2, [(30103, 1), (15809, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨132682179319612032503, 2, [(25325405369633, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1328079808564037671, 2, [(12853, 1), (1321, 1), (17, 1), (5, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨8985695684401, 11, [(251, 1), (5, 2), (2, 4)], 11, 1797139136879, 1797139136880, [(127, 1)], 0, 2911601, 0, [], []⟩, ⟨3762091, 2, [(41801, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(89708887310533, 1), (848255131, 1), (2906161, 1), (333667, 1), (238681, 1), (271, 1), (41, 1), (37, 1), (31, 1), (3, 3), (5, 1)], 3, 90909090909090909090909090909090909090909091727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272727272726, 70707070707070707070707070707070707070707071343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343434343, [(132682179319612032503, 1), (1328079808564037671, 1), (8985695684401, 1), (3762091, 1), (52579, 1), (29611, 1), (9091, 1), (2161, 1), (241, 1), (211, 1), (13, 2), (19, 1), (11, 1), (2, 3), (7, 1)], 0, 297117603164662925211840041910674979854474076905400372529016106280431640755988319195830228608282769364353181068591598845313339341356151, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def r271 : PLift (ecppRowOK 271 265 4 [(107799719631790166905509375757806129485096359510695201959190687085121906483113025178431628528678559565215294596834444518845552758711715867356304919599449719425720691781051550444022515496906989715656747649531894597309151811, 0, 745264139201934303876457432478942953370851003272005641605339130896501504160972717566558063555963388300919505702680907717909215003671083595554533519263723202355176981240269795106392553215936021339854133994976690952374887559336172034013253807729078756342091224695954068480), (19922404229011793501651412345016216971213349992148456623884471172408166313375981188466200809579012459169466027331107943061438916134043046382454129079485784654077782440353209431398269764455959, 0, 62234393821654771608399753933595156389123401563509378611034024571520960222249113250634920105801154317223080877713753068423394454213371103927152393837539715099714444463091732537856335609186643569487251141534172293355193630), (3417406383970930819445110068905351312431386617463648969655838954933803846350729338571837148571165792465499921896140165270262195144248209242080069908315185091956769957939693301, 0, 9941941851211781222187459301407835511171724815486704239373033377479618885906431093915241552704534673396936827314481113864376237199368564529044613899460894503242307544652625108670021298630409), (51562756188042457422671665324167841639646513440091541293904082542831927174566299904052728980173167287302977489325046426779489527065535819357541095395762789784313130561, 0, 1553634281358150137728309515961300889600454853005377691403279424031910610787963658696251609082980212653318364408182185284565417133585783870873604076175211006980442983203316832), (39343125266902661302026731765960081260258045494732240153419815890808274997864838874496858852100455326058060653360448955326642905714609143375608536755357, 0, 17862577945091891305364927962975451269315342763525377766220318674931708298361735462807673636470671070361086214725211462627890692188577513993758579604719193730976906883), (287441354787562469618112401396655173865847163668656785997081451799419416893306115018157658204276448801388832070650087845421599, 0, 16648351531984895057765537602851376784883856949989636283302519724739755365192822458114054789018051794433011108499742152085936931592696886310585381023583), (2781543496044751375452480248016486397256870167556631635266385977820361073752776769597695841350608554996481, 0, 92167738852641464870155015098689858998009968865663731910731279358095464536910319274772067576760994188079460636405242183885464), (99223692852622675759957259555308228970446369954001455415986068786749910207559570025579899, 0, 457611544714691607139622353674618299616446888631760583188486788412825179129338343250772140021985593357108), (324332215566457747961298718956051535276077281697091, 0, 20966418858583788031818328795845412500094212584807625511335420579701251996020404061827865), (11113416237289083052892956687, 0, 171435943282190860832252447053901947989347761769432), (50528321433277972057, 0, 5205374647932056025411849069), (88601410905331, 0, 5477981808767378804), (9239899189, 0, 65213098421836), (421081, 0, 8655710120)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r272 : PLift (rowOK 272 154 3 [⟨353869100555591713, 2, [(74077, 1), (29153, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨352453624153369346149, 2, [(353869100555591713, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨396956533460718680009849633, 0, [], 3, 396956533460718680009849631, 396956533460718680009849632, [(352453624153369346149, 1)], 0, 352453624153369346148, 0, [], []⟩, ⟨274301578751, 2, [(611257, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11098894714022887381, 2, [(274301578751, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1420658523394929584767, 0, [], 3, 1420658523394929584765, 1420658523394929584766, [(11098894714022887381, 1)], 0, 11098894714022887380, 0, [], []⟩, ⟨42239723, 2, [(2029, 1), (1487, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨26222082120617, 2, [(42239723, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11996791244483, 2, [(11, 1)], 5, 5998395622240, 5998395622241, [(1361, 1), (83, 1), (2, 2)], 0, 3162963, 0, [], []⟩, ⟨606730370759, 0, [], 7, 404486913838, 404486913839, [(2971, 1), (1607, 1)], 0, 4774396, 0, [], []⟩, ⟨67909727, 2, [(13697, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨272997102541, 2, [(67909727, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨823347115186757014525500972653434979120259047141145094082968413246767270869834357243278942934909970907847223864855934944009429339471820278755850964674516739271536756481781127812605742587207901, 2, [(396956533460718680009849633, 1), (1420658523394929584767, 1), (26222082120617, 1), (11996791244483, 1), (606730370759, 1)], 3, 823347115186757014525500972653434979120259047141145094082968413246767270869834357243278942934909970907847223864855934944009429339471820278755850964674516739271536756481781127812605742587207899, 823347115186757014525500972653434979120259047141145094082968413246767270869834357243278942934909970907847223864855934944009429339471820278755850964674516739271536756481781127812605742587207900, [(272997102541, 1)], 0, 6030089828128422585003477313797017152077401640941737849573554258027348237252522936720559959911042, 0, [], []⟩, ⟨2991844075208647366477877772711894433474155234694413282470756157189213714017144310509310042671231321315058033743042101489312431135093530895062231095256121293761360554337153244739424788264760060273969821109173261442853716732666292844619377449, 0, [], 3, 2991844075208647366477877772711894433474155234694413282470756157189213714017144310509310042671231321315058033743042101489312431135093530895062231095256121293761360554337153244739424788264760060273969821109173261442853716732666292844619377447, 2991844075208647366477877772711894433474155234694413282470756157189213714017144310509310042671231321315058033743042101489312431135093530895062231095256121293761360554337153244739424788264760060273969821109173261442853716732666292844619377448, [(823347115186757014525500972653434979120259047141145094082968413246767270869834357243278942934909970907847223864855934944009429339471820278755850964674516739271536756481781127812605742587207901, 1)], 0, 823347115186757014525500972653434979120259047141145094082968413246767270869834357243278942934909970907847223864855934944009429339471820278755850964674516739271536756481781127812605742587207900, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(2991844075208647366477877772711894433474155234694413282470756157189213714017144310509310042671231321315058033743042101489312431135093530895062231095256121293761360554337153244739424788264760060273969821109173261442853716732666292844619377449, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r273 : PLift (rowOK 273 207 6 [⟨867211773793655377, 2, [(6803, 1), (157, 1)], 0, 0, 0, [], 1, 0, 0, [899680], []⟩, ⟨19056111517341783254197, 0, [], 5, 9528055758670891627097, 9528055758670891627098, [(867211773793655377, 1)], 0, 867211773793655376, 0, [], []⟩, ⟨66817621188029, 2, [(61, 1), (2, 2)], 3, 18222987596734, 36445975193470, [(239, 1), (5, 1)], 4, 93209, 262620372, [263128733], [87361049]⟩, ⟨2126491927426364947, 2, [(906013, 1), (124897, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨7643119308198599390740809956962569451576918887214265787198260625046767095340554714880238618614024094566996752615765160998334422081720241717978749564984319374549364604572070173596805078685933, 5, [(19056111517341783254197, 1), (66817621188029, 1), (19273, 1), (709, 1), (13, 1), (3, 2), (7, 1), (2, 2)], 5, 3821559654099299695370404978481284725788459443607132893599130312523383547670277357440119309307012047283498376307882580499167211040860120858989374782492159687274682302286035086798402539342965, 3821559654099299695370404978481284725788459443607132893599130312523383547670277357440119309307012047283498376307882580499167211040860120858989374782492159687274682302286035086798402539342966, [(2126491927426364947, 1), (14029, 1), (29, 1), (11, 1)], 3, 486445113367560933906272709237378317190490520771171491327470395732657161, 11196709655521516647864179326274397150169383944793415485118765486826291337547618352642220840839310891646743304113734366, [11196709655521516647864179326274397150169383943428171669150117740100349268556418159898445594643554913649362460532932663], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 7, 74074074074074074074074074074074074074074074074074074074074074077407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 74074074074074074074074074074074074074074074074074074074074074077407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(7643119308198599390740809956962569451576918887214265787198260625046767095340554714880238618614024094566996752615765160998334422081720241717978749564984319374549364604572070173596805078685933, 1)], 0, 7643119308198599390740809956962569451576918887214265787198260625046767095340554714880238618614024094566996752615765160998334422081720241717978749564984319374549364604572070173596805078685932, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r274 : PLift (rowOK 274 239 8 [⟨5709904957, 6, [(3, 2), (7, 1), (2, 2)], 5, 2854952477, 2854952478, [(829, 1)], 0, 31501, 0, [], []⟩, ⟨1701769046843852936986633, 5, [(2, 3)], 5, 850884523421926468493315, 850884523421926468493316, [(5709904957, 1), (193, 1)], 0, 2204023313401, 0, [], []⟩, ⟨27333814430405965873879299247, 2, [(1701769046843852936986633, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨73765971372060377, 3, [(241, 1), (103, 1), (83, 1), (71, 1), (2, 3)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨737659713720603769, 0, [], 11, 590127770976483014, 590127770976483015, [(73765971372060377, 1)], 0, 73765971372060376, 0, [], []⟩, ⟨8851916564647245227, 0, [], 5, 4425958282323622612, 4425958282323622613, [(737659713720603769, 1)], 0, 737659713720603768, 0, [], []⟩, ⟨53295740161880353, 2, [(787, 1), (131, 1)], 5, 26647870080940175, 26647870080940176, [(14969, 1)], 0, 737762133, 0, [], []⟩, ⟨2076990177362270357132597856094682244888686491444665223961859087880339935335726043833276840987609400974540148134663408529768498086921, 2, [(617, 1)], 3, 2076990177362270357132597856094682244888686491444665223961859087880339935335726043833276840987609400974540148134663408529768498086919, 2076990177362270357132597856094682244888686491444665223961859087880339935335726043833276840987609400974540148134663408529768498086920, [(27333814430405965873879299247, 1), (8851916564647245227, 1), (53295740161880353, 1)], 0, 2243774973440814734615166669089162637024319194004613365561036886117, 0, [], []⟩, ⟨1602276503483815243523349852866508038348677593667350617000320762652183762084535857285192131304943927866172360188750905724976996344201413630795400329118619562845386426018605871, 2, [(2076990177362270357132597856094682244888686491444665223961859087880339935335726043833276840987609400974540148134663408529768498086921, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨115514402518982604016427955513781111957598052186769983989858362219027610604794144065583935679522322680737736133925489821217469104136650517793338011906526413891204560680713564124746019698933003126309113117643658269, 2, [(1602276503483815243523349852866508038348677593667350617000320762652183762084535857285192131304943927866172360188750905724976996344201413630795400329118619562845386426018605871, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1285802610471131327199886788131321033994146159442341309090856723164443641424371140561065536424325197452773875782098857253593069594129673633183062755320762886341901475926792096956737265722088945512361491632702222690692003644364087887333883, 0, [], 5, 642901305235565663599943394065660516997073079721170654545428361582221820712185570280532768212162598726386937891049428626796534797064836816591531377660381443170950737963396048478368632861044472756180745816351111345346001822182043943666940, 642901305235565663599943394065660516997073079721170654545428361582221820712185570280532768212162598726386937891049428626796534797064836816591531377660381443170950737963396048478368632861044472756180745816351111345346001822182043943666941, [(115514402518982604016427955513781111957598052186769983989858362219027610604794144065583935679522322680737736133925489821217469104136650517793338011906526413891204560680713564124746019698933003126309113117643658269, 1)], 0, 115514402518982604016427955513781111957598052186769983989858362219027610604794144065583935679522322680737736133925489821217469104136650517793338011906526413891204560680713564124746019698933003126309113117643658268, 0, [], []⟩, ⟨1111111111111111111111111111111111811111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(1285802610471131327199886788131321033994146159442341309090856723164443641424371140561065536424325197452773875782098857253593069594129673633183062755320762886341901475926792096956737265722088945512361491632702222690692003644364087887333883, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r275 : PLift (rowOK 275 95 4 [⟨1472484405599631572878481, 3, [(29, 1), (2, 4)], 3, 1472484405599631572878479, 1472484405599631572878480, [(337, 1), (163, 1), (107, 1)], 4, 105797105, 14369629251746272, [14369629456690236], [1659893584237705]⟩, ⟨805537318927334448258901815859, 0, [], 3, 805537318927334448258901815857, 805537318927334448258901815858, [(1472484405599631572878481, 1)], 0, 1472484405599631572878480, 0, [], []⟩, ⟨45531833, 0, [], 3, 45531831, 45531832, [(128621, 1)], 0, 128620, 0, [], []⟩, ⟨14938414925027363989, 0, [], 11, 11950731940021891190, 11950731940021891191, [(45531833, 1)], 2, 0, 0, [30416265], [15115568]⟩, ⟨410763576926409859, 2, [(46261, 1), (3, 4)], 0, 0, 0, [], 1, 0, 0, [1665723], []⟩, ⟨182174052475193, 3, [(27409, 1), (2, 3)], 0, 0, 0, [], 1, 0, 0, [210774], []⟩, ⟨12122360769476544760753560081032950703047832764727993616979742693429454514021889596435074038359386027059357690675924901755045244814588944116830399171041554555426210331995179479176088882031572229417579835892957112958676634481870281173114610711578677745529557583, 2, [(805537318927334448258901815859, 1), (14938414925027363989, 1), (413267, 1), (1307, 1), (277, 1), (41, 1), (3, 2)], 3, 12122360769476544760753560081032950703047832764727993616979742693429454514021889596435074038359386027059357690675924901755045244814588944116830399171041554555426210331995179479176088882031572229417579835892957112958676634481870281173114610711578677745529557581, 12122360769476544760753560081032950703047832764727993616979742693429454514021889596435074038359386027059357690675924901755045244814588944116830399171041554555426210331995179479176088882031572229417579835892957112958676634481870281173114610711578677745529557582, [(410763576926409859, 1), (182174052475193, 1), (2777, 1)], 3, 40551514892964386950726999474286619362660914166459640926746053735473849227183498676240831009833435, 35866757998137373384259189454201307556932547162089182151329902639058129085055490512447986165064524080585790686564122293246450780659252873300128640030534047968565, [35866757998137373384259189454201307556932547162089182151329901963091777729514450564339065016203610453660132414901186116305729390854047867879503749970342275801584], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 11, 2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222282222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221, 2222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222282222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222, [(12122360769476544760753560081032950703047832764727993616979742693429454514021889596435074038359386027059357690675924901755045244814588944116830399171041554555426210331995179479176088882031572229417579835892957112958676634481870281173114610711578677745529557583, 1)], 0, 12122360769476544760753560081032950703047832764727993616979742693429454514021889596435074038359386027059357690675924901755045244814588944116830399171041554555426210331995179479176088882031572229417579835892957112958676634481870281173114610711578677745529557582, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r276 : PLift (rowOK 276 214 9 [⟨10703444549852183, 0, [], 5, 5351722274926090, 5351722274926091, [(18553, 1), (13, 1)], 2, 0, 0, [19231], [221978]⟩, ⟨2391962974222766448109, 2, [(10703444549852183, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨70643400649367629871, 2, [(1741, 1), (331, 1), (23, 1)], 0, 0, 0, [], 1, 0, 0, [2964031], []⟩, ⟨17585074363942304819, 0, [], 13, 14654228636618587348, 14654228636618587349, [(135101, 1), (24413, 1)], 2, 0, 0, [2033464427], [1264756286]⟩, ⟨195827752893029, 2, [(32707, 1), (443, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨144545923, 0, [], 3, 144545921, 144545922, [(1237, 1)], 2, 0, 0, [574], [663]⟩, ⟨143145787, 2, [(109943, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 7, 74074074074074074074074074074074074074074074074074074074074127407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 74074074074074074074074074074074074074074074074074074074074127407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(2391962974222766448109, 1), (70643400649367629871, 1), (17585074363942304819, 1), (195827752893029, 1), (144545923, 1), (143145787, 1), (2, 3)], 2, 0, 0, [80759165929764676495759091073142027719315863192865820964374807018335539807199740469799746181], [15561373020340128731367722665271880657459623587395258451972056278864945346335680045392988132]⟩] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def r277 : PLift (ecppRowOK 277 76 7 [(651699679302439666832947417376824958814898664729221346286999614594772147087821396173582116120502789583331232136874289490358954654004636885813377943078985761750274204093283464368829002264869474951256503560495682055300335744477975114628879427440747, 0, 97624447130554881402209909321281913980828742606564506001957309698805419062239121897483708753092093202553482950220188818309401866578964221695406097663815318888860596854803795142119900811874945381546662295694134812656612125579432924253454576261344222181628871063246887327424793), (7972982656543043410390891606381982320611248773346871866386019534324803483618757224318910972609216335827187600049028851462432429922632438442704443898152708181067921796083330604740698903879774619705253, 0, 429074585203265800910875532719349313558883424537935174250632840983437042650513184153968955128370256510328001050401074525957289572256237308774929451485862216837547151869622132272482122942201614709528399438123446510450757490116682352363884274825611), (9075625600213135879205098995433383759368245734101971563975893761162233056866956215839514837821913299552757269471194106875562609832839990712268376529474638608714578103121360802714854876333, 0, 7361558263846385423088006729864807797159652929382993447375206142746835096944538613252680951021830056116193701455353737781733743084738040518171962285791666579239111872557776241650896982332938537934449), (15758771232394398424312997990209741261538347928848922261629260118557370496508043391749460264394971479886608648217084762357365832147076696149449119749656594688631040060710883213, 5394332050775390242099337834452018518060909555147555998949097032090520098796195426180489962906103567908577021403936432350345412094120281858298172890390731682611753459479614000080980958813, 7765956721087332077419413949177523707410795856142302874282912428977313879198588990895133848187776937567836717014169339023502880152245520442534434608278663968779070028944154934611961405146), (393477434017338287748139775036447971573991209209710917893364796967724606654383105911347520672851062210067707726930426717424093274514993704493067529402549271737763603780797, 6718476864627016887025486366078160825530100622478370815942514056472348831640711569425567843407383600243529069056172304089378509361927772939672920176095819436803234606435944131, 4632519927207890406261982250473039480334730316641674930258805346907122208252710097033109716772336082003819857547700475298961089440726481534501633424958796295749573836659143160), (14367078958345753380088129070248163236713301251793284938391724272356221958943694549852678185158640936426070835534328251243369660221750479749, 317828451747021216247487119169727622845770476478565771546677556789927155605645726076888809462140520273339424116477734232042164778168817689126223594916440915037622059098909, 52724607756499378218822310985155361443424192730009360919381983164908298670248565016213596934334588801962163156031441216863732938151403800701174981627812042275188343680992), (139158299630561063317344251552220753253075660922278995672017107365698597440911626010570471262239569914681390289, 1867199367222819654869070266442134227849770426881509281709415736673926647285214247488327044660135859446234437028169408821050364073092146052, 4781719751171183566573591782584138626832319055769463363043208030856378538488752045383867136121788126453106145586480503066297963020904058265), (280713543249223311596954134364193415569450900412409458735926348794880459360058122724166688689, 108770579416904923733655711566087367038767228312762481882637671044837024172274824122946124401544417801306956512, 11045311386357035219817504807858055217293471846065067027098073097329762585344040342504615121715875633892327927), (65086738678816711514113067627146585705917839482719806953, 145289864861958963916000466857966211163457081668157580014489404589106306850391783237918616564, 1551413286159186856510922944075412885334329263409752393834538367886931470164096426363262671), (5626854597421278574131932071426206347304649589509, 6420763214894023934804166250521771705638639884727338207, 47790948127340718651708146124091591401082527064384971835), (2189838213118033875007922425759, 0, 4547203335677575442727357377939796337434260608292), (262783654887252834859207, 0, 1673774137759207202908035466620), (20360767109907703, 0, 256736114695675732662123), (1223254843, 0, 17805496298323855), (142297, 0, 972956200)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r278 : PLift (rowOK 278 127 0 [⟨945920448201595771528343131, 2, [(331613, 1), (10133, 1)], 0, 0, 0, [], 1, 0, 0, [1001646401], []⟩, ⟨25143380263, 2, [(11927, 1)], 0, 0, 0, [], 1, 0, 0, [8953], []⟩, ⟨503296477799113118914074497, 0, [], 3, 503296477799113118914074495, 503296477799113118914074496, [(25143380263, 1)], 2, 0, 0, [9754186338], [15389193925]⟩, ⟨8784715254851, 2, [(223, 1)], 7, 5856476836566, 5856476836567, [(1021, 1)], 3, 208283, 18878290, [17923475], []⟩, ⟨109922719651, 2, [(443, 1), (5, 2)], 0, 0, 0, [], 1, 0, 0, [2101], []⟩, ⟨36759031, 2, [(15913, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(945920448201595771528343131, 1), (503296477799113118914074497, 1), (8784715254851, 1), (109922719651, 1), (991, 1), (37, 1), (13, 1), (11, 1)], 3, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(36759031, 1), (857, 1), (179, 1)], 3, 4992352121971393430982647159658752190093455108755341274413231040894274791466042746218225362120525, 5081831484538973627762935900982991751020551193754735329387633826587034372075675877536110858819854450490506045097830830470323276875619192178769329404581276396318085471153596169986209, [5081831484538973627762935900982991751020551193754735329387633826587034372075675877531737982172954335171356937284272339464901631959551633902020589930029600769133575892649349060069147], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r279 : PLift (rowOK 279 101 5 [⟨567763903729383593, 2, [(189989, 1), (30097, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨54490498927164825261907, 2, [(128389, 1), (929, 1), (13, 1)], 3, 54490498927164825261905, 54490498927164825261906, [(1021, 1)], 0, 62022158121, 0, [], []⟩, ⟨436003277732959, 2, [(307, 1)], 3, 436003277732957, 436003277732958, [(576431, 1)], 0, 9222895, 0, [], []⟩, ⟨529346113, 2, [(563, 1), (83, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1999894835322635711921436766606698996764566867281036141992643225821701536102651360491952885865156457025217159339755518716448190640839986739957852403238423, 2, [(567763903729383593, 1), (1129, 1), (109, 1)], 5, 999947417661317855960718383303349498382283433640518070996321612910850768051325680245976442932578228512608579669877759358224095320419993369978926201619210, 999947417661317855960718383303349498382283433640518070996321612910850768051325680245976442932578228512608579669877759358224095320419993369978926201619211, [(54490498927164825261907, 1), (436003277732959, 1), (529346113, 1), (7993, 1), (89, 1), (17, 1), (13, 1)], 0, 83250142805933418307435848038076373434212715426524622414646395417584029126376, 0, [], []⟩, ⟨244487986649684954086078918531899026707814328916770264990776755692383958630964346215145504932276696028558145743101724223855367746368518457263818044797347708118748853419849417022312079542073, 0, [], 5, 122243993324842477043039459265949513353907164458385132495388377846191979315482173107572752466138348014279072871550862111927683873184259228631909022398673854059374426709924708511156039771035, 122243993324842477043039459265949513353907164458385132495388377846191979315482173107572752466138348014279072871550862111927683873184259228631909022398673854059374426709924708511156039771036, [(1999894835322635711921436766606698996764566867281036141992643225821701536102651360491952885865156457025217159339755518716448190640839986739957852403238423, 1)], 0, 1999894835322635711921436766606698996764566867281036141992643225821701536102651360491952885865156457025217159339755518716448190640839986739957852403238422, 0, [], []⟩, ⟨31039775691298828338848232813880772551012076047868475113346206087243974636988069645209209607100845403476426515078262045844809134673228187933850121268748279466817809693764354299691859023344812281777000549815903016008740490456230552934129, 2, [(244487986649684954086078918531899026707814328916770264990776755692383958630964346215145504932276696028558145743101724223855367746368518457263818044797347708118748853419849417022312079542073, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 3, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(31039775691298828338848232813880772551012076047868475113346206087243974636988069645209209607100845403476426515078262045844809134673228187933850121268748279466817809693764354299691859023344812281777000549815903016008740490456230552934129, 1)], 0, 31039775691298828338848232813880772551012076047868475113346206087243974636988069645209209607100845403476426515078262045844809134673228187933850121268748279466817809693764354299691859023344812281777000549815903016008740490456230552934128, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r280 : PLift (rowOK 280 210 2 [⟨171804335401, 2, [(12577, 1), (7589, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨149126163128069, 2, [(171804335401, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨102598800232111471, 0, [], 3, 102598800232111469, 102598800232111470, [(149126163128069, 1)], 0, 149126163128068, 0, [], []⟩, ⟨4147571, 2, [(307, 1), (193, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨848654483879497562821, 3, [(539351, 1), (1213, 1), (29, 1), (3, 2)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨60368344121, 3, [(2, 3)], 3, 60368344119, 60368344120, [(163901, 1)], 0, 327801, 0, [], []⟩, ⟨121499449, 2, [(9907, 1), (73, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨13489841, 3, [(109, 1), (17, 1), (2, 4)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨3471301, 3, [(29, 1), (5, 2), (19, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(102598800232111471, 1), (4147571, 1), (967877, 1), (909091, 1), (123551, 1), (74933, 1), (9091, 1), (4649, 1), (271, 1), (239, 1), (71, 1), (41, 1), (11, 1), (5, 1)], 11, 222222222222222222222222222222222222222222222222222222222222222222222422222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221, 222222222222222222222222222222222222222222222222222222222222222222222422222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222, [(848654483879497562821, 1), (60368344121, 1), (121499449, 1), (13489841, 1), (3471301, 1), (122069, 1), (27961, 1), (3541, 1), (421, 1), (281, 1), (101, 1), (29, 1), (2, 3), (7, 1)], 0, 5549437371438396014570484199904768944505626285616039854295158000952320554943737143839601457048419990476894450562628561603985429515800095231, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r281 : PLift (rowOK 281 159 7 [⟨69090331364785394718696751007, 2, [(277, 1)], 5, 34545165682392697359348375502, 34545165682392697359348375503, [(48383, 1), (83, 1), (2, 5)], 4, 13107535295, 1008087682793802850, [1008087819865860860], [3566179213454731447]⟩, ⟨9949007716529096839492332145007, 0, [], 5, 4974503858264548419746166072502, 4974503858264548419746166072503, [(69090331364785394718696751007, 1)], 0, 69090331364785394718696751006, 0, [], []⟩, ⟨28563906220032133447017239713, 5, [(7, 2), (2, 5)], 5, 14281953110016066723508619855, 14281953110016066723508619856, [(3119, 1), (113, 1), (79, 1)], 4, 25003295073, 1071278447603762720, [1071278500930524913], [144314071837752494]⟩, ⟨80025748287704861, 2, [(28909, 1), (5, 1), (2, 2)], 0, 0, 0, [], 1, 0, 0, [394485], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 29, [(9949007716529096839492332145007, 1), (28563906220032133447017239713, 1), (80025748287704861, 1), (117851, 1), (5, 1), (2, 1)], 29, 4057971014492753623188405797101449275362318840579710144927536231884057971014492753623188405797101449275362318840579710147118840579710144927536231884057971014492753623188405797101449275362318840579710144927536231884057971014492753623188405797101449275362318840579710144927536231883, 8115942028985507246376811594202898550724637681159420289855072463768115942028985507246376811594202898550724637681159420294237681159420289855072463768115942028985507246376811594202898550724637681159420289855072463768115942028985507246376811594202898550724637681159420289855072463768, [(207941, 1), (40471, 1), (8803, 1), (3, 3), (17, 1)], 3, 815574001028827196363323072375376563031186968014592052674959394450710926843660158175121429788594261, 20824030634639270509762345526484761684251295393705053633253643700583936290831991503040499118168938405954592312333256937551254600374864646894863757485242071193492349080892349142776212, [20824030634639270509762345526484761684251295393705053633253643700583936290831991501973355940552921984036077468005943752335042464036649503195064041956919008314996325611724980785722651], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r282 : PLift (rowOK 282 188 0 [⟨10438829, 2, [(137353, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨297262705009139006771611927, 2, [(10438829, 1), (47, 1), (43, 1)], 0, 0, 0, [], 1, 0, 0, [19176883621], []⟩, ⟨9222317745680573, 0, [], 3, 9222317745680571, 9222317745680572, [(967, 1), (353, 1)], 2, 0, 0, [203077], [138275]⟩, ⟨71989412322782552837, 0, [], 3, 71989412322782552835, 71989412322782552836, [(9222317745680573, 1)], 0, 9222317745680572, 0, [], []⟩, ⟨4855067598095567, 0, [], 5, 860391726244783, 3441566904979136, [(3, 5), (101, 1), (7, 2)], 2, 0, 0, [1169932], [32675]⟩, ⟨25949093300233, 0, [], 5, 12974546650115, 12974546650116, [(349, 1), (79, 1), (31, 1)], 2, 0, 0, [445899], [408802]⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 17, 97222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222134722222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221, 97222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222134722222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222, [(297262705009139006771611927, 1), (71989412322782552837, 1), (4855067598095567, 1), (25949093300233, 1), (423389, 1), (71597, 1), (19181, 1), (6299, 1)], 2, 0, 0, [1742846034963925938449834847031596065409377743877265963702966559314265503285342581743221218159], [8131396077176391573115201072571606020090198961976021911963891161255930310456143984566320003445]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r283 : PLift (rowOK 283 237 7 [⟨229388360376766111230656417, 3, [(13103, 1), (2, 5)], 3, 229388360376766111230656415, 229388360376766111230656416, [(4523, 1), (2383, 1), (31, 1)], 0, 59824206509633, 0, [], []⟩, ⟨733016462549671723, 2, [(245419, 1), (1321, 1)], 0, 0, 0, [], 1, 0, 0, [315820283], []⟩, ⟨112375264491109, 0, [], 17, 70234540306942, 70234540306943, [(1031, 1), (151, 1)], 2, 0, 0, [93194], [62487]⟩, ⟨18923449339, 2, [(104701, 1)], 0, 0, 0, [], 1, 0, 0, [76036], []⟩, ⟨9547203319, 2, [(230977, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨53874283, 2, [(10601, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11845937272947872719630709537, 2, [(9479, 1), (337, 1)], 3, 11845937272947872719630709535, 11845937272947872719630709536, [(28541, 1), (1627, 1)], 0, 16269435920726, 0, [], []⟩, ⟨192235708591301, 3, [(503, 1), (41, 1), (5, 2)], 0, 0, 0, [], 1, 0, 0, [96198], []⟩, ⟨4321201427, 0, [], 5, 2160600712, 2160600713, [(794923, 1)], 0, 794922, 0, [], []⟩, ⟨1714729, 2, [(1931, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨30865123, 2, [(1714729, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(229388360376766111230656417, 1), (733016462549671723, 1), (112375264491109, 1), (18923449339, 1), (9547203319, 1), (53874283, 1)], 3, 1111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 1111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(11845937272947872719630709537, 1), (192235708591301, 1), (4321201427, 1), (30865123, 1)], 0, 8080699601085345068918420643555786855275896614475533632917924888431331112567234002218691132710036194916864963608812838130882374021898979915355522, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def r284 : PLift (ecppRowOK 284 54 6 [(20404036636342293518725259019063484083881415751319342760417766316716136539147991466094925319312012350716814333495560931660098186950273373731748297041259797916587289162548729602818411306059730345449417259297745312737234173259357193589243756374711613900971832006014564160524611, 0, 1025299270883531998352455708676678138892929636473511801167285818660976959068249235360725440478830708581810320906723519559781910665350859967128685399531489384971829471882357068098644314553558559594835810611846717708017395381696389108123462813752034636763724390950348750101928011238563), (50918946676305147582640221551082272941138900745963082982505730534134241056379060147573157346629563957308453701613015032242531336283735548341076624736067747006011175965478594925376139976223008956226200163818873356497918829721787018910188665943840292678827024881219025961, 0, 16535301831330275767033663281896347818959515840065393159033509406422502328895603166302309127535723602146679235878255620294797892431813107817864983600147482735895428983670562963252514132787307724895947252620276837444387489254876195714799842568223926813491112737500958944316921), (51139614443048725673719159582513332838936807755457143626199237525594794620552312960594067327404062774137314363808525431471391402225746146410740490082745732365411619647289719604000016640370749307659859355676702229983377104909745604443184721, 6656976116291471597582449736670431818219161257267287536219325369559432740838444121611521362683489429386383153533904909358720263603683282283220770801781083217249063278692924933910913942041955407687988409533858053633294589666116273600616206920080915460399311743573291213, 20190068302200024849149446299469749038574053728033024310243025784931468011072296671711384322261509276257575601181326404550423139402208265264077665894152328528448343322101848001347260405627046153955815119413867083028258738706853567563626409598882176350993543368523170625), (2047057949341938302292434336484651605029989779107610594003915372776726108689663027315233900041162044780593994621421357523134319621553910707828241755339477729088365890096705171513221493589271197003522347761484513702133379, 0, 16605060888994881823609919646408578953163453817839106867314077772790641657323807165927885328782339521436997772754089956862845694722542332523582641982891154842663910142221202995892827742801315261053690737927584697759580484427104014576204615), (36069736602605233957580466895645075970758507560581260021192762655358446227173984849379316599804422199839887290612208085942379426584068386912572265497948258132389175197860727166828974621393730431571991, 457660276911896512509951010349485942447599577992474829176336172538240309143359908140198801487425889986080051974298793409783495491347091208015381420774459130738450724406374216650079939701314551017126728074815717087431628, 384545625853937356566139610899270968170236979157769601037408156278688752259830370776256513424695359574287479361591414314346446167097243653535886772800793432429144228799444841534907089219534297671858787799371589537770850), (46734136752803775083355150454315203818558495983914789017217750006148296383353485136871534389445919318841595121260251574571585491165467075793540012918245185802749505104334887707, 34940855862310056678452111441806184087984624873656005550760399764767299977821937340562676573294448327407528242206787501865336475665677318560828632653042868744714569276338315170900715266766691671719890, 28670778875085891847666454257037569064297799495836522662551404883899134777456058890078985750454132787735107564438177606681180696110250165193991347603405794217066360756299873785534951473729856498626036), (10970918196732203492953962950151697446971584711071075542444927251890525041751408542349569470199502529616819975530217971515628743220534621595809323307370453869267142608477, 3138863554645890307234492982011892952228283105701621314684833730149920851132627041598561318668007052938324954253664980763154927409789230058687293929559991853024459811777862365, 44561349563898634268883097307038418699428231727508203307836019446855682818482130656352288785302806852743509767511048345384514601167579984601632193182504464171515804839580478978), (5959216836899621669176514367274143099930246991347678187096647067838416644080069822022285642601435689116530176755567232030954924365223651415313891742268363283079569831, 10857444658767513387569036823823903518543146190319670252115697339308592677117230176058156446611738590284076583085215481695219694110518395072389047750776518675245945896883, 2066494432198097954206893100680072220853907914682819691323230354456418651937339351001914227653965893600407674209787962647491277312168346930458696720963671267981304064548), (741103946884668781143702818962087190639254693613689614114742826494020226847415722190138462140049568458023360790344369667566243941198580582191010283124974092533429, 465457389193233176881946773200757351961672340156886568210455894074596183121999744823919822045150822447565434725156057702115446640681189907306519684577872363371066333, 479248570098160070986673680082716662746398513869287301904563681982303894410822740382713928192144156634822611818629880020142256903743922213566434363704150886419728916), (30288667406316758397271157674988021777161841202749131295053860919900042267277815232941887529519809824015346012139194802433212131779120368661086055325217, 672133978085685715797034060155713601195549103950145722335744378726764637244439581455610216966453699902766287061963592593116822753070315281638721022439469513961878, 594334194408264502250901357420416901316667585519366875015603230569573224242948111269725615503587595622701578458684576530821037368479644410361109485577315570479778), (33994015046371221545758875056103279211180517623736398759880876453310934082246167045922564282938744626661198207137154131690189486282710688702376241987, 2905661788138785590814992832727613415635718199369554426244842970996033858327926433916760697200688961810027562346803893852550526633338013511444778689392, 24424885956321983296372782760775130430856358736580302437002442817622527493035397044998503374268565055771905666297388927414681626263310946777310927376259), (47908421348512977809514024918090276848423458220182658500682064690578247636198233177032998297031058829129109310752452816781955095604767, 22718572132685288640629743206970044041146493569352534084818452606448492163455036864588797228619007073232457118280230788434900768740317648069416575082, 32216547678737167297260194169439263710212358630120690687998773828160823788575305555160233417146186894254842673806814707903811566230028640289938488438), (100593723358596707411940053979539723277817727645491255768200388280557788001884746401056864381392094714816367591441007991897607, 0, 11908119979560843787951574634404468433303911235771749009364399248864106783573829927908881589698070422304704511363693051189249811612391), (242980008112552433362174043428839911299076636824858105720290792828679629829424036897511933521063068473895019989454891823733, 76739064549690080784699709659429409082753778122489090073429186498147210255473988214557571465532543655142946846606984408733058, 6596221532280693596409871441058892074304219048722712459230320112132001734786827612914488664081997847362559551534944422618834), (34449849459366581692662610165530273640505367051061557042691924201081005971111704147344164990194212173407981076521, 0, 51025035878434232507360725638634772474300502281709179736124340616672900596304366666395927304476641347030421927719623655954), (3418220281135368235978548978054857827263066891346909403603109304500026878946962556792677670737167212217199, 21869176570872438910079192665340854190219566670051775150511032854114360061710431563269333988339033797525600483333, 4676659235111073258019442888152883035399105831995447806952979068100120004854972970009561991660528378291876979872), (6540610539687938871303300415424384566848928082144708338293488673233892427921534174414983018517219, 0, 668746801271582626938722201627407454662262605913174009463156042275856775435524799745486667921415933259612), (63596905004779175943546869032452903709384837357877792025985531199535640393039345638023, 2661821739435660251772400437320237669785527187616674463194548654095914925049973976754273911806159, 1691885154149388637296905432799821969980449659345125142899176160609117547038749642985005409323619), (282652911132351893082430529033124016486154791713043161906175008619669185471830247857, 18543834825595794894633801685662352101926760190070680547910803284735671407544524477155, 39845604427528109116909169640170174343232470773007708834470662025417235452109544335273), (8477901418494474981178158782338264707264931032008405841308429401066629631787, 112995790519129768472016028954841092117537681563179910704533499915924524526223037450, 7652553299371673890812257235402342402619320304289041666294452168924449946422615739), (128086563146215971492025608943462944460461784938050580914218941051793, 2510638301890115166316976853894842886295354518514314955208304685602666178349, 1182103685884686954608705898225366757536044466993115603884457495436998263873), (41603255315922651887146106713463468546193024743614243898803607, 106936867671906854841453829023684931960596649192301415724401900173617, 9814203441353769622251899999673797391014790824102437054335960581347), (268222938461337347038793263447015382671418596488316242089, 113346389368009351077875704894902018506641450410517636447135, 28216351186559131883358214184619461896615534258032002602807235), (3444515695890277926997070064439683345104939, 110852387321716475093111262789144587443308203031370148588, 70511271185806777728590933872090263762749615533219310983), (26237332296567551983124040452060366297, 3381996529713300405494889680886392894634777, 1786855608419399563726149865627872623939650), (37588980285238949622961, 14654428909379597584876141841043105940, 25091803184057461363647702759896117379), (18714208424767, 32565393886370627085041, 23222826107149486322791), (14902787, 12460855548150, 5435504060101), (14561, 7775848, 12234920)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r285 : PLift (rowOK 285 28 8 [⟨22367704687, 0, [], 3, 22367704685, 22367704686, [(1069, 1), (823, 1)], 0, 879786, 0, [], []⟩, ⟨7604213, 2, [(3527, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨229909629655211234131263588137, 3, [(2, 3)], 3, 229909629655211234131263588135, 229909629655211234131263588136, [(7604213, 1), (109, 1)], 4, 1657718433, 221394183418859136, [221396260334771830, 5717455076689448683, 11213515850118314972, 16709576649477640248, 22205637455513478836, 27701698264251938292, 33197759074350720006], [5274666716603001993, 10770727484966359716, 16266788283388981101, 21762849089097073083, 27258909897683850188, 32754970707700241192, 38251031518530008211]⟩, ⟨2507578577081, 2, [(55381, 1)], 0, 0, 0, [], 1, 0, 0, [32402], []⟩, ⟨452810186715866325061113379482687615146137535117546651097853132137515175994883198571271696220321334244017927627472384753725757361995324196284005687434952236640610678995283837666031482536109, 2, [(22367704687, 1), (3, 2), (7, 1), (2, 2)], 11, 362248149372693060048890703586150092116910028094037320878282505710012140795906558857017356976257067395214342101977907802980605889596259357027204549947961789312488543196227070132825186028886, 362248149372693060048890703586150092116910028094037320878282505710012140795906558857017356976257067395214342101977907802980605889596259357027204549947961789312488543196227070132825186028887, [(229909629655211234131263588137, 1), (2507578577081, 1), (946487, 1), (187513, 1), (5, 1)], 4, 2677818475770521543549282177104442164303836911432207717589903528229, 408379403985123909930156253322543113649108038497315505282149123311017877461105874807491843574571008020536616722589919892, [408379403985123909930156253322543113649108038497317722877758976157079019388257849079769507953885432770978169532557889986, 1883669632995581190543625326439994505381067281563597201360882320610836384958834279929225878232252938667510354566492506699, 3358959862006038471157094399557445897113026524629878205503900988512999634883398854047706118347108801207315055086274873878, 4834250091016495751770563472674897288844985767696159338528973130232925872204468859369959910657744247258842767988035913928, 6309540320026953032384032545792348680576945010762440510030891136011948542416493619141199920043173415512060210086539225301, 7784830549037410312997501618909800072308904253828721698134606709491179377391406344571192454436844531993231769877777159321, 9260120778047867593610970692027251464040863496895002894905297944124934934059051875887500308887558550552404292451627181001, 10735411007058324874224439765144702855772822739961284096769844677238687743463225011667830121077800018745780198545622525810, 12210701236068782154837908838262154247504781983027565301881936422739958054095405300995952220708307025547733423357134368879, 13685991465079239435451377911379605639236741226093846509191359587275636995692090460832443459212738074049522240984494634119, 15161281694089696716064846984497057030968700469160127718056670728700027702764204578127177702608889309495100882106592886907, 16636571923100153996678316057614508422700659712226408928063952904205053902408361205541195587257165531200208678880549574647, 18111862152110611277291785130731959814432618955292690138934150537796978776685584505440679247950591997962936489030162012801, 19587152381121068557905254203849411206164578198358971350472281114558824668261916005893509100701405036908910149308671845073, 21062442610131525838518723276966862597896537441425252562537991262908876227251056251530893451651817306330602452644765576193, 22537732839141983119132192350084313989628496684491533775027676996694917505642348452412309888283167592584832311022307977149, 24013023068152440399745661423201765381360455927557814987863194838926465328921570454423340420395912192661306099422856857955, 25488313297162897680359130496319216773092415170624096200984493417291896635244981170599831558148583002782951432667283753897, 26963603526173354960972599569436668164824374413690377414344663994917616503882853219805053013916888972229963688339850337610, 28438893755183812241586068642554119556556333656756658627906531547044232444849149822830369546267809561774614247408443204561, 29914183984194269522199537715671570948288292899822939841640254553422417349189662970348816400360072584833427515063648071355, 31389474213204726802813006788789022340020252142889221055521601642344182830866829976856569720577040261299311955891741845653, 32864764442215184083426475861906473731752211385955502269530692400524403449877799109040385342763044670646164114290912332600, 34340054671225641364039944935023925123484170629021783483651062760953349890265401740457131742751465550607310306400115008639, 35815344900236098644653414008141376515216129872088064697868961379590387232210046969031782451186889663882373067039220809763, 37290635129246555925266883081258827906948089115154345912172813032316528001857187145234039915091148672022043511074786963147, 38765925358257013205880352154376279298680048358220627126552804538857582161004750280915137933368750217674490349057626253279, 40241215587267470486493821227493730690412007601286908341000561769799305503983110598234624873074446564859331147639190749829, 41716505816277927767107290300611182082143966844353189555508895188833665789827640278719886226563146777540495555051186948897, 43191796045288385047720759373728633473875926087419470770071597543663717917194454227921766576443128505794327592306203615362, 44667086274298842328334228446846084865607885330485751984683281648795750824394853944108939036353659212958186521466990415832, 46142376503309299608947697519963536257339844573552033199339249287334813750236615268127212960613804925284564893154994767414, 47617666732319756889561166593080987649071803816618314414035384482882354572915003287497336628910313281287097607000943799143, 49092956961330214170174635666198439040803763059684595628768066015122116610673926594145503888060551327118333446718103842655, 50568247190340671450788104739315890432535722302750876843534095249154304926423987458799113435843132223600951856809605305078, 52043537419351128731401573812433341824267681545817158058330636239861397891780419106756749354947190889445013341791403149426, 53518827648361586012015042885550793215999640788883439273155165742706639881335540402533978192033946218367315206011511385741, 54994117877372043292628511958668244607731600031949720488005431270692747414885130663583466446754607621276889124282912976814, 56469408106382500573241981031785695999463559275016001702879415726012407277195182729804062737256024216670599067037174159500, 57944698335392957853855450104903147391195518518082282917775307434634532556432534743410265260971605445743329017183149755456, 59419988564403415134468919178020598782927477761148564132691474644810809425184505830861848693127716244191462663327214163394, 60895278793413872415082388251138050174659437004214845347626443732480860250052543388457199574007501719342907127811206303593, 62370569022424329695695857324255501566391396247281126562578880499804820358090265450418431069474076805165549977762831866653, 63845859251434786976309326397372952958123355490347407777547574066511719724888788323369336642191867121226368218961426242162, 65321149480445244256922795470490404349855314733413688992531422944149101770567630608526782098277315871745244849674065909879, 66796439709455701537536264543607855741587273976479970207529422955747477891746620816429414090900841142886946238745773644237, 68271729938466158818149733616725307133319233219546251422540656721755419294767031495692258569694974512189534341857428430689, 69747020167476616098763202689842758525051192462612532637564284480336792669991825291472679413858897103857715988617713908152, 71222310396487073379376671762960209916783151705678813852599536048551439666712738812306797460561895344415309964291593945435, 72697600625497530659990140836077661308515110948745095067645703762351511435902003613810802859864249788356927088011058259839, 74172890854507987940603609909195112700247070191811376282702136259113746246084938881978275702465909902182132010206858188529, 75648181083518445221217078982312564091979029434877657497768232987689785098910883408686262864711454953636187262576547300656, 77123471312528902501830548055430015483710988677943938712843439348557984797599695181554439390075801997795383748546205593350, 78598761541539359782444017128547466875442947921010219927927242381288171120568074582555212424574986497010528853026157703366, 80074051770549817063057486201664918267174907164076501143019166928733194590507788574308622293143874003246538749606687595070, 81549341999560274343670955274782369658906866407142782358118772217576810847053917757632418917566309074756614282600919380529, 83024632228570731624284424347899821050638825650209063573225648803449340381634135504558602884360632799635824054995676300225, 84499922457581188904897893421017272442370784893275344788339415836056001908509317491486545964107666353075026441750248198761, 85975212686591646185511362494134723834102744136341626003459718605879154398292324527914516750882322957771426202103465156525, 87450502915602103466124831567252175225834703379407907218586226339203379381981801335147307805005123469807534043595996867463, 88925793144612560746738300640369626617566662622474188433718630212625450794876619320657121921582640841232230403121987402500, 90401083373623018027351769713487078009298621865540469648856641561976181225609881474728858750770287965423566318726594709136, 91876373602633475307965238786604529401030581108606750863999990263801980483681598299868744670754346032227592695265219040664, 93351663831643932588578707859721980792762540351673032079148423270316701301337170955171956922794902609362559148183612142984, 94826954060654389869192176932839432184494499594739313294301703281110248878140248068300126092697173644136631252395120160977, 96302244289664847149805646005956883576226458837805594509459607536948756872740728984873151085572958992120816130753466353839, 97777534518675304430419115079074334967958418080871875724621926722771307775924833333116734570047528856715163214149118448965, 99252824747685761711032584152191786359690377323938156939788463968521544556951649649816073190345720877721374439441734160051, 100728114976696218991646053225309237751422336567004438154959033937783766339913381855566121557884052420057175266751100185904, 102203405205706676272259522298426689143154295810070719370133461995351399791961606095488666310943119587481682972947059535539, 103678695434717133552872991371544140534886255053137000585311583445865699279282640505263524768278890085466344981243721103955, 105153985663727590833486460444661591926618214296203281800493242836544964143283800520027287026052210293397712485157179057849, 106629275892738048114099929517779043318350173539269563015678293317797114788764628406191970650221998764201873201149331372681, 108104566121748505394713398590896494710082132782335844230866596056186136118650746954347449286653608427999123148498493345113, 109579856350758962675326867664013946101814092025402125446058019694818451909127950051292496412257610488431119594768286796748, 111055146579769419955940336737131397493546051268468406661252439856739644972944869344981294909137646126366126930109734482808, 112530436808779877236553805810248848885278010511534687876449738687394420328653941773227757509141021482570946656084295144433, 114005727037790334517167274883366300277009969754600969091649804432611328217772374590409799597711831554701941102092379583852, 115481017266800791797780743956483751668741928997667250306852531048935401750414868059934018788370390663667772747312121010444, 116956307495811249078394213029601203060473888240733531522057817843452446496227238041515347883841794269131403426046359425767, 118431597724821706359007682102718654452205847483799812737265569140533360700661952488499010015065140429998867306092380586225, 119906887953832163639621151175836105843937806726866093952475693973179987066469490891712218156156873731657936797827523952727, 121382178182842620920234620248953557235669765969932375167688105796879431057732744700491426599229762136649091795165416250799, 122857468411853078200848089322071008627401725212998656382902722224074851302989521408368675200298332295329131176670089999047, 124332758640863535481461558395188460019133684456064937598119464777540325772946374253968394958964912158611744028442742019647, 125808048869873992762075027468305911410865643699131218813338258661108040965732910795103257775092203418833087942222003971183, 127283339098884450042688496541423362802597602942197500028559032546339937293606675654962654486217484709366207368579774309739, 128758629327894907323301965614540814194329562185263781243781718373864992280871798333512447592030768576306280463164493696323, 130233919556905364603915434687658265586061521428330062459006251168219214851072018631920558475101657860162315883112759791022, 131709209785915821884528903760775716977793480671396343674232568865129632604907819307213560547668077613237126046058138570509, 133184500014926279165142372833893168369525439914462624889460612150277373704536943794626713922762369106192967691381999099235, 134659790243936736445755841907010619761257399157528906104690324308659513961100580852393634175917010150252273360688704993520, 136135080472947193726369310980128071152989358400595187319921651083745680468580825780271341740589196370688885584971260867934, 137610370701957651006982780053245522544721317643661468535154540545694359913389870168625089550385488117739350929831860482977, 139085660930968108287596249126362973936453276886727749750388942967956233615217349765781406904792681595586693740160438598042, 140560951159978565568209718199480425328185236129794030965624810711648343340053696988177165663138858058758950741449796244675, 142036241388989022848823187272597876719917195372860312180862098117134093950168283041620547511825500237273041098633449296642, 143511531617999480129436656345715328111649154615926593396100761402290563795137363223689078943017990564685498966727553802788, 144986821847009937410050125418832779503381113858992874611340758566986803427429135384955430874596555316608824083178786422545, 146462112076020394690663594491950230895113073102059155826582049303335186361245202940179748862181918498103582359830848146810, 147937402305030851971277063565067682286845032345125437041824594911312813782398542864221926975862761354066814742837411349340, 149412692534041309251890532638185133678576991588191718257068358219381808511490353989601286952979776818433324545738703386913, 150887982763051766532504001711302585070308950831257999472313303509766365690321093634813161273832848154376285491925571752923, 152363272992062223813117470784420036462040910074324280687559396448070929837157791100085080106674118703474822829503865563386, 153838563221072681093730939857537487853772869317390561902806604016948082722860812525232700070287666767279043852758946412598, 155313853450083138374344408930654939245504828560456843118054894453546871228847566965108911803924427631232601706152076744082, 156789143679093595654957878003772390637236787803523124333304237190492573742980316657132055097628980417584191959495132415903], [1066910825025333370683312819794908278082851204568966558846864277265226554708184806489029863290307154093726154172962233968, 2542201054035790651296781892912359669814810447635247281561023366474182240488329169306014781101558917851236087374839773749, 4017491283046247931910250966029811061546769690701528366049849712744443553413145478725190772542113933326104774743638854322, 5492781512056705212523720039147262453278728933767809520809322701205781418968310171834015206711214636647950381152408632973, 6968071741067162493137189112264713845010688176834090701206033450683002471407110243902474326926555569916445125159248941603, 8443361970077619773750658185382165236742647419900371893801365980355981599528764954627378569283103770273094148804959648318, 9918652199088077054364127258499616628474606662966653093152088541044657428405891777737740403247388442207601767463176291731, 11393942428098534334977596331617068020206565906032934296634132869598616831242042007602339279860508603991194811093914130004, 12869232657108991615591065404734519411938525149099215502826691960792953937639089570203337750597295002997177929845327146504, 14344522886119448896204534477851970803670484392165496710893461398651295603424490235033925770387961945070355798582501643297, 15819813115129906176818003550969422195402443635231777920310097907165035957170668962235935857811981331397025078122056821116, 17295103344140363457431472624086873587134402878298059130731166308496584375937760734619024002723865469474025260135706772004, 18770393573150820738044941697204324978866362121364340341919831628769815103143349833732174309029858123380584310379774420698, 20245683802161278018658410770321776370598321364430621553708290955709820487866006928799370175031790600068246559669642249993, 21720974031171735299271879843439227762330280607496902765974330123941053855111081678411283040145092608068463750560926178053, 23196264260182192579885348916556679154062239850563183978626826416607928785789503472707198556529207941553368193742250701706, 24671554489192649860498817989674130545794199093629465191596452655336525453475458687041072342534810681818152640827608182234, 26146844718203107141112287062791581937526158336695746404829528323514555948576577437271846393251182175548428468520267044169, 27622134947213564421725756135909033329258117579762027618283841147921879103138821584709441777522985485468079943364060655956, 29097425176224021702339225209026484720990076822828308831925739798974958442216864758319916556091112404126313838707694517352, 30572715405234478982952694282143936112722036065894590045728068343664590158474596987856108305558562466960801710073301186867, 32048005634244936263566163355261387504453995308960871259668671207891309486584140752823070429452251761067499172616679111858, 33523295863255393544179632428378838896185954552027152473729292899709910756660487673641433704110997082931081674437692758160, 34998586092265850824793101501496290287917913795093433687894756011395109699770474219599258011116753381456835556389036216609, 36473876321276308105406570574613741679649873038159714902152338709849510810427379500528678456978927615366996138500178549235, 37949166550286765386020039647731193071381832281225996116491297428986017137988078015635441670013377037752233649510456031748, 39424456779297222666633508720848644463113791524292277330902496729181949667812463085709532174360150020356512731986085533204, 40899747008307679947246977793966095854845750767358558545378119264524139691403670072181143807604549677715108696637157535413, 42375037237318137227860446867083547246577710010424839759911436335132025269586513556170246840061280076805915650565139594088, 43850327466328594508473915940200998638309669253491120974496624756386736349312410610709869147155307859799667986352528281348, 45325617695339051789087385013318450030041628496557402189128619492178503186667070274907229225072169793065959638871400372880, 46800907924349509069700854086435901421773587739623683403802994160527463693865954215076008039216982945140069840772456227350, 48276198153359966350314323159553352813505546982689964618515863449242558446469599320693732043312230860657284300229257394770, 49751488382370423630927792232670804205237506225756245833263802893701192429371425290349464439260814215298460644256874819414, 51226778611380880911541261305788255596969465468822527048043782516643377028451746737361664220288089011603280378792630789167, 52702068840391338192154730378905706988701424711888808262853111613702514043049591884922870974400358546727177076950639577779, 54177359069401795472768199452023158380433383954955089477689392560125288971623404067387875204629950621362208773965375321472, 55652649298412252753381668525140609772165343198021370692550481964688398212347765265673541522718385817325196264801016134121, 57127939527422710033995137598258061163897302441087651907434457842657541232267272510142896062962532642666109986130933026328, 58603229756433167314608606671375512555629261684153933122339591747116084250546894577111120065819626233987644515444419312345, 60078519985443624595222075744492963947361220927220214337264325006358107125583530390437509103557428304012286512196740560638, 61553810214454081875835544817610415339093180170286495552207248378461481659054714990140978459020080859517764814424545971347, 63029100443464539156449013890727866730825139413352776767167084563151566276196573918997244373655839466275883018364652461596, 64504390672474996437062482963845318122557098656419057982142673113508664443905258348114486184167718115539500661428441107474, 65979680901485453717675952036962769514289057899485339197132957371899631030661947050240659924260180139477606869422682265858, 67454971130495910998289421110080220906021017142551620412136973120234646634535894957377360892627015139593388777185337080443, 68930261359506368278902890183197672297752976385617901627153838687711454082455551193236171377128696590613068677702054731452, 70405551588516825559516359256315123689484935628684182842182746302263928592731756591203447541217380265777295049354198970833, 71880841817527282840129828329432575081216894871750464057222954507033518865268607685206234791311053794834106728016268456798, 73356132046537740120743297402550026472948854114816745272273781491930287821085074575084176314380196964120463783020466286562, 74831422275548197401356766475667477864680813357883026487334599213997576754798927964409145697028483130781790951493669765297, 76306712504558654681970235548784929256412772600949307702404828199826906726901619720358492783604586940682788842976264891800, 77782002733569111962583704621902380648144731844015588917483932939468051662405519757084352581463982458050320739156074832560, 79257292962579569243197173695019832039876691087081870132571417794763907636465900902523170808959975749707804457760722432865, 80732583191590026523810642768137283431608650330148151347666823356306725363542755020270328240415560424879827006419763022299, 82207873420600483804424111841254734823340609573214432562769723192659461617570622554392379117994963107991336571038842693484, 83683163649610941085037580914372186215072568816280713777879720943434253239386576815027395666817896908224262580483885834034, 85158453878621398365651049987489637606804528059346994992996447714529001946141368438628011931173059436189813042939838690134, 86633744107631855646264519060607088998536487302413276208119559739503814105796477580308832505199874871491603577625473084525, 88109034336642312926877988133724540390268446545479557423248736275903732708096000359442571746179440976075490656743319511560, 89584324565652770207491457206841991782000405788545838638383677709443806874748196539869430512321017060981202344447624926129, 91059614794663227488104926279959443173732365031612119853524103842482920943473779273337861059795794013847105423160770995511, 92534905023673684768718395353076894565464324274678401068669752346219486302245745196804434902274217152642438400518792993370, 94010195252684142049331864426194345957196283517744682283820377358624129053800512165902254788289164770100060045574393083642, 95485485481694599329945333499311797348928242760810963498975748212347495628313490940666918803528864559725534813921707097887, 96960775710705056610558802572429248740660202003877244714135648278759875887684805912108682559934694749333767045746243615510, 98436065939715513891172271645546700132392161246943525929299873915939132140500348842102869483538303654194041260323696097455, 99911356168725971171785740718664151524124120490009807144468233509862635507526285786532490321117608135820346918583234749806, 101386646397736428452399209791781602915856079733076088359640546599309644522010738903286070552413380377877499655381407082105, 102861936626746885733012678864899054307588038976142369574816643076069847270303246910758283227297603752815346859287688522297, 104337226855757343013626147938016505699319998219208650789996362453004455794986152183657055542903752756784587288904117815600, 105812517084767800294239617011133957091051957462274932005179553193337616839196958490679946587705262452517491181707164976645, 107287807313778257574853086084251408482783916705341213220366072095284389886900029104949387034517700758648759749705501452266, 108763097542788714855466555157368859874515875948407494435555783726761097903867860736804602555378381097993200043233386072898, 110238387771799172136080024230486311266247835191473775650748559905486379791696011073262339425726554028581809149432582380892, 111713678000809629416693493303603762657979794434540056865944279220276939021198314653858205606620356445374009563772362869838, 113188968229820086697306962376721214049711753677606338081142826589779504416423648327079117065574280872477059841439123130891, 114664258458830543977920431449838665441443712920672619296344092855267377517602874855048032009357551899507577781524561267398, 116139548687841001258533900522956116833175672163738900511547974404472571954674721319518506281715224380701432849980559768211, 117614838916851458539147369596073568224907631406805181726754372823728501440055267806999610250513047299072418867521840808064, 119090129145861915819760838669191019616639590649871462941963194575968236002443705649568209111677332005699168124415436762557, 120565419374872373100374307742308471008371549892937744157174350702363667633908929648834682652349517527717301325458431169341, 122040709603882830380987776815425922400103509136004025372387756545605101909700384956646795761193998441616396946693960772763, 123515999832893287661601245888543373791835468379070306587603331493011944293932550904944781257718540341512483649947237449452, 124991290061903744942214714961660825183567427622136587802820998737835996229970142373514483095827503812717961836998778704116, 126466580290914202222828184034778276575299386865202869018040685057271785492266637690816226397778171180979379061446208684053, 127941870519924659503441653107895727967031346108269150233262320605825395952459365367232215024713716432590979989808034594366, 129417160748935116784055122181013179358763305351335431448485838722816242838518209033087941416612688799089984175773731259742, 130892450977945574064668591254130630750495264594401712663711175752896745417629804492787856141705521279274066263326926022303, 132367741206956031345282060327248082142227223837467993878938270878574270207059511609802982687182983434937492708727521192918, 133843031435966488625895529400365533533959183080534275094167065963809276125622382114071942801876807258153386619851834736586, 135318321664976945906508998473482984925691142323600556309397505407844363727533074567963961137995122670777885139935483064674, 136793611893987403187122467546600436317423101566666837524629536008491861532165943046172089714037079006379729930088580081116, 138268902122997860467735936619717887709155060809733118739863106834173509968334075093053070538885131407591483916020072741561, 139744192352008317748349405692835339100887020052799399955098169104065466940918329038893328130727465550725030634316511876387, 141219482581018775028962874765952790492618979295865681170334676075755912889604466050216386615648812113377929260350688227597, 142694772810029232309576343839070241884350938538931962385572582939871557411286956808326908504635721111713768299294722455612, 144170063039039689590189812912187693276082897781998243600811846721173858743785883184434838460704641659634069386189157867748, 145645353268050146870803281985305144667814857025064524816052426185666218995806569938864585555043055281495656987252126390691, 147120643497060604151416751058422596059546816268130806031294281753290218846755312583358313750200428210046039701639587299321, 148595933726071061432030220131540047451278775511197087246537375415822467983750872390879919600747208040507248437052921340605, 150071223955081518712643689204657498843010734754263368461781670659614195051076379880548111693603137994283174832044654262343, 151546514184091975993257158277774950234742693997329649677027132392843572002685414967020046292818506210882260995621985733469, 153021804413102433273870627350892401626474653240395930892273726876976220503440229771804445016470915056197261791031461971506, 154497094642112890554484096424009853018206612483462212107521421662152613348349198576707149012245480175464389836030760160258, 155972384871123347835097565497127304409938571726528493322770185526242368662956652173056387401282682844830900903601396781630, 157447675100133805115711034570244755801670530969594774538019988417324924488547975495971565677119584280599827222223604387571]⟩, ⟨112327114155749865547055356931967139354534837066460904800361810787585775560339536840699889441672420343238916767583779480375432261219564977254130180332155633978212721047323137570921519047157720735506244325842117271050319913, 2, [(452810186715866325061113379482687615146137535117546651097853132137515175994883198571271696220321334244017927627472384753725757361995324196284005687434952236640610678995283837666031482536109, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨29888336127189192218275593571745559411829618461465274683313468192001682402096565201396928083668198798070103617930510150408926220740775349154032843190533605045710885521589330441751748076038153717425140688533944219921533652762997880879943822083228326243456828190037, 0, [], 3, 29888336127189192218275593571745559411829618461465274683313468192001682402096565201396928083668198798070103617930510150408926220740775349154032843190533605045710885521589330441751748076038153717425140688533944219921533652762997880879943822083228326243456828190035, 29888336127189192218275593571745559411829618461465274683313468192001682402096565201396928083668198798070103617930510150408926220740775349154032843190533605045710885521589330441751748076038153717425140688533944219921533652762997880879943822083228326243456828190036, [(112327114155749865547055356931967139354534837066460904800361810787585775560339536840699889441672420343238916767583779480375432261219564977254130180332155633978212721047323137570921519047157720735506244325842117271050319913, 1)], 0, 112327114155749865547055356931967139354534837066460904800361810787585775560339536840699889441672420343238916767583779480375432261219564977254130180332155633978212721047323137570921519047157720735506244325842117271050319912, 0, [], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111, 2, [(29888336127189192218275593571745559411829618461465274683313468192001682402096565201396928083668198798070103617930510150408926220740775349154032843190533605045710885521589330441751748076038153717425140688533944219921533652762997880879943822083228326243456828190037, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r286 : PLift (rowOK 286 166 8 [⟨3254570755848791, 2, [(211, 1)], 7, 2169713837232526, 2169713837232527, [(79973, 1)], 3, 8477137, 1965896286, [1962582463], []⟩, ⟨3767207, 2, [(99137, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1431062785454124228331, 2, [(24809, 1), (3881, 1)], 0, 0, 0, [], 1, 0, 0, [42222955], []⟩, ⟨51179951633263, 0, [], 3, 51179951633261, 51179951633262, [(123931, 1)], 2, 0, 0, [33252], [90679]⟩, ⟨1884752898846543239, 2, [(51179951633263, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨3705937401097, 0, [], 5, 1852968700547, 1852968700548, [(567011, 1)], 2, 0, 0, [298797], [268214]⟩, ⟨1203192889, 0, [], 7, 401064295, 401064296, [(96487, 1)], 0, 96486, 0, [], []⟩, ⟨1492789, 2, [(263, 1)], 0, 0, 0, [], 1, 0, 0, [152], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(3254570755848791, 1), (3767207, 1), (1609, 1), (337, 1), (13, 1), (5, 1)], 19, 246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580262469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802468, 246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580246913580262469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469135802469, [(1431062785454124228331, 1), (1884752898846543239, 1), (3705937401097, 1), (1203192889, 1), (1492789, 1), (84443, 1), (53, 1), (23, 1)], 4, 28271006199386096687223830549659592763785549563260013678766946890416377675564380736099762367010576720761, 1245186959774329172707410091479346766101081576383789087544368243259112595966750006494942579495154748494158923949705214608882846377345097069143250377423250927692868757242982165696265, [1245186959774329172707410091479346766101081576383789087544368243259112595968534655944391492403708355184436327435921509200440254477465725735488645525649462620272105712359840111722294], [230645176946518947608780690660655209936680388737700897507691461468079544759740799214354538800865815727108571919487222877817674603137729526185154577590926683286950092958003455258132]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r287 : PLift (rowOK 287 192 7 [⟨5827539366709, 0, [], 13, 971256561117, 971256561118, [(593, 1), (97, 1)], 2, 0, 0, [17029], [40492]⟩, ⟨53122082821, 2, [(5479, 1)], 0, 0, 0, [], 1, 0, 0, [3227], []⟩, ⟨46580983, 2, [(4217, 1)], 0, 0, 0, [], 1, 0, 0, [2611], []⟩, ⟨2615273077837249493574329, 3, [(7643, 1), (523, 1), (11, 1), (2, 3)], 0, 0, 0, [], 1, 0, 0, [4031642], []⟩, ⟨10084792656705785874887, 2, [(21787, 1)], 5, 5042396328352892937442, 5042396328352892937443, [(937, 1), (683, 1)], 3, 78716432, 216089439363579, [216089346024498], []⟩, ⟨2871387601333, 2, [(1549, 1), (373, 1)], 0, 0, 0, [], 1, 0, 0, [347499], []⟩, ⟨11583177583777321, 0, [], 13, 1930529597296219, 1930529597296220, [(2871387601333, 1)], 0, 2871387601332, 0, [], []⟩, ⟨1243141, 2, [(20719, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 7, [(5827539366709, 1), (53122082821, 1), (46580983, 1), (7, 1), (5, 1), (2, 1)], 7, 7407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407411407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 7407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407411407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(2615273077837249493574329, 1), (10084792656705785874887, 1), (11583177583777321, 1), (1243141, 1), (91423, 1)], 4, 4880391135036863519371599938147505684220347148320231830359009854367924557547556958502121077983694263389151, 880934755124405880110537983874003375330160480155515808832867228308244310088380473398133953887398691186501823924037463309628509214853534484519324811873070264361486615471310255548200, [880934755124405880110537983874003375330160480155515808832867228308244310113606203332110725059691807010184563026020623722038728177489162862645149596052039921929105633590158692093518], [335929627000931089752984546490229222814652607227156904514998485760983894956985105836592095840488833514784620437064638213989962172497535444571504611570704390549022619606313401727728]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r288 : PLift (rowOK 288 49 9 [⟨246755140464680329, 7, [(43, 1), (13, 1), (2, 3), (3, 1)], 7, 82251713488226775, 82251713488226776, [(95131, 1)], 0, 364351729, 0, [], []⟩, ⟨1274356511, 2, [(24049, 1), (757, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨967547837, 2, [(89, 1)], 3, 967547835, 967547836, [(26641, 1)], 0, 159845, 0, [], []⟩, ⟨205946407, 2, [(137849, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨712137135911134103229661526170588971936026087575351936703396458356069642983638390448705042213971661504937439, 2, [(246755140464680329, 1), (1274356511, 1), (967547837, 1), (53, 1)], 3, 712137135911134103229661526170588971936026087575351936703396458356069642983638390448705042213971661504937437, 712137135911134103229661526170588971936026087575351936703396458356069642983638390448705042213971661504937438, [(205946407, 1), (23, 2), (71, 1), (59, 1), (2, 5), (11, 1)], 0, 2481906810811493190848765210595992030312056979290977663, 0, [], []⟩, ⟨84668615747772827689906546236445419070045753328626644272915669321021951157206155908429530579037982004640980269457482776301621, 2, [(712137135911134103229661526170588971936026087575351936703396458356069642983638390448705042213971661504937439, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨6615717325024717995549543582260114921541737960661847503810631193407435446885062159828479618813117641500147131012161200453817975922648609, 2, [(84668615747772827689906546236445419070045753328626644272915669321021951157206155908429530579037982004640980269457482776301621, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨21779974705620725788487125007313686966655719902859886210280454213524655480285866696663057305430383770719977390548694150708324199533313279494428726116865684731120641536845992737550814277, 2, [(6615717325024717995549543582260114921541737960661847503810631193407435446885062159828479618813117641500147131012161200453817975922648609, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨724840303325674200170376134891259436308879876650993000131456832653362597418520630605571673968156823516999481626751352455604007257924869103724492199075425862950333072395407274342653312511207223633019, 2, [(21779974705620725788487125007313686966655719902859886210280454213524655480285866696663057305430383770719977390548694150708324199533313279494428726116865684731120641536845992737550814277, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨593407383487927503281903670424450242753720711436166203747963281312187939086271011137140327577889685352600922925726833703833264137198922373950388565408856277293303085437453297963752567217373197526628084056029333576310874242869614184302313137662339, 2, [(724840303325674200170376134891259436308879876650993000131456832653362597418520630605571673968156823516999481626751352455604007257924869103724492199075425862950333072395407274342653312511207223633019, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111111, 0, [], 11, 22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238222222222222222222222222222222222222222222222221, 22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222238222222222222222222222222222222222222222222222222, [(593407383487927503281903670424450242753720711436166203747963281312187939086271011137140327577889685352600922925726833703833264137198922373950388565408856277293303085437453297963752567217373197526628084056029333576310874242869614184302313137662339, 1)], 0, 593407383487927503281903670424450242753720711436166203747963281312187939086271011137140327577889685352600922925726833703833264137198922373950388565408856277293303085437453297963752567217373197526628084056029333576310874242869614184302313137662338, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r289 : PLift (rowOK 289 226 7 [⟨4984555225268128717799, 2, [(4793, 1)], 7, 3323036816845419145198, 3323036816845419145199, [(1493, 1), (1103, 1)], 3, 2685896548, 15914997578501, [15914371168940], []⟩, ⟨24165123732099888023889553, 2, [(4984555225268128717799, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨31083617681709168963691, 3, [(778693, 1), (3, 3), (17, 1)], 0, 0, 0, [], 1, 0, 0, [238916290], []⟩, ⟨272332282841796053, 0, [], 3, 272332282841796051, 272332282841796052, [(11069, 1), (97, 1)], 2, 0, 0, [91307], [982391]⟩, ⟨14498955495311129, 0, [], 3, 14498955495311127, 14498955495311128, [(151, 1), (71, 1), (31, 1)], 2, 0, 0, [41323], [291034]⟩, ⟨2763526931443927759952388854475228084007246682024877691408108928848800724962593733465248745628271582157934517044644001489693450679160318859557952400857599170425552114485542308426471877637657515037689213137558820695218328997553155868641739983691599025569139693617291, 5, [(3467, 1), (13, 1)], 7, 1842351287629285173301592569650152056004831121349918460938739285899200483308395822310165830418847721438623011363096000993128967119440212573038634933905066113617034742990361538950981251758438343358459475425039213796812219331702103912427826655794399350379426462411526, 1842351287629285173301592569650152056004831121349918460938739285899200483308395822310165830418847721438623011363096000993128967119440212573038634933905066113617034742990361538950981251758438343358459475425039213796812219331702103912427826655794399350379426462411527, [(24165123732099888023889553, 1), (31083617681709168963691, 1), (272332282841796053, 1), (14498955495311129, 1), (6703, 1)], 4, 294965852249540776765631009297824407141620896988435341691792901873272362430996494204373860, 1815224717738236201664723219971002669788538901280894336250784802173241593998845694557399479906681890215570212780573284137376126221652747760376286162023365629930021538403353766, [1815224717738236201664723219971002669788538901280894336250784802173241593998845694560444311661603421779556388287046576737923981449920164137812370464063465174104430336321282837], [15998243494950817471964328486626872557384185249715219648721047830945811265475849209674391655359280917074788757182987626961215302755571940006481501699813960821174991491646251329]⟩, ⟨1111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(2763526931443927759952388854475228084007246682024877691408108928848800724962593733465248745628271582157934517044644001489693450679160318859557952400857599170425552114485542308426471877637657515037689213137558820695218328997553155868641739983691599025569139693617291, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r290 : PLift (rowOK 290 149 0 [⟨131845843, 0, [], 3, 131845841, 131845842, [(4793, 1), (23, 2)], 0, 2535496, 0, [], []⟩, ⟨3305503, 2, [(1493, 1), (41, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨9999999900000001, 7, [(5, 8), (2, 8)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨11596203271, 0, [], 3, 11596203269, 11596203270, [(387263, 1)], 0, 387262, 0, [], []⟩, ⟨3199044596370769, 0, [], 7, 1066348198790255, 1066348198790256, [(11596203271, 1)], 0, 11596203270, 0, [], []⟩, ⟨12725033492209, 2, [(237733, 1), (38453, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨999999000001, 17, [(5, 6), (2, 6)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨99990001, 2, [(5, 4), (101, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨8316437, 0, [], 3, 8316435, 8316436, [(106621, 1)], 0, 106620, 0, [], []⟩, ⟨5882353, 2, [(61, 1), (7, 2)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1641583, 2, [(91199, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨111122223333444455556666777788890000111122223333444455556666777788890000111122223333444455556666777788890000111122223333444455556666777788889000011112222333344445555666677778889000011112222333344445555666677778889000011112222333344445555666677778889000011112222333344445555666677778889, 7, [(131845843, 1), (3305503, 1), (31, 1), (2, 3)], 7, 32925103209909468313086452678189629662554732839539097942716082307819259292184362469168727572345711937448888921813992098798357201975341567078222225514732543213169053530867490041185188477695506176132016493830453004148151440658469139094979456793415967111114403621432102057942419756378929, 65850206419818936626172905356379259325109465679078195885432164615638518584368724938337455144691423874897777843627984197596714403950683134156444451029465086426338107061734980082370376955391012352264032987660906008296302881316938278189958913586831934222228807242864204115884839512757860, [(9999999900000001, 1), (3199044596370769, 1), (12725033492209, 1), (999999000001, 1), (99990001, 1), (8316437, 1), (5882353, 1), (1641583, 1), (333667, 1), (98641, 1), (52579, 1), (9901, 1), (8929, 1), (3169, 1), (137, 1), (107, 1), (73, 1), (37, 1), (19, 1), (17, 1), (13, 1), (11, 1), (7, 1), (5, 1)], 0, 9010947791593501166836622539710636294004459378262471434889682779297919955541062965037717510586675345633453670547551378368747242533615106046169, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(111122223333444455556666777788890000111122223333444455556666777788890000111122223333444455556666777788890000111122223333444455556666777788889000011112222333344445555666677778889000011112222333344445555666677778889000011112222333344445555666677778889000011112222333344445555666677778889, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r291 : PLift (rowOK 291 118 8 [⟨3653521873, 2, [(76039, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨160096751, 2, [(58217, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨125948666728346608407847, 2, [(313, 1)], 3, 125948666728346608407845, 125948666728346608407846, [(3089, 1), (2129, 1)], 4, 217023872, 12271387392001288, [12271387412528496], [1265894840458286]⟩, ⟨453731835170202853641786527357, 0, [], 3, 453731835170202853641786527355, 453731835170202853641786527356, [(125948666728346608407847, 1)], 0, 125948666728346608407846, 0, [], []⟩, ⟨373944587817869, 2, [(618971, 1)], 0, 0, 0, [], 1, 0, 0, [23411], []⟩, ⟨183980737206391549, 2, [(373944587817869, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨7800783257551001677601, 2, [(183980737206391549, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨27688067561544757, 2, [(92831, 1), (751, 1)], 0, 0, 0, [], 1, 0, 0, [48574270], []⟩, ⟨3755787449833, 2, [(36493, 1)], 0, 0, 0, [], 1, 0, 0, [7763], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(3653521873, 1), (160096751, 1)], 3, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(453731835170202853641786527357, 1), (7800783257551001677601, 1), (27688067561544757, 1), (3755787449833, 1), (227219, 1)], 4, 37195776978136133513494741228314409514879427538794473585841710866407045085001226786324666424933087345650, 589073478409813795113365650540677956117082858835827078346870906355582053905429603919427662074181387391000375324421098196124363376219954687108621499782805905781437972039661427423304059188769, [589073478409813795113365650540677956117082858835827078346870906355582053905429603919428039314424526675513387847515519745921914991149789071046765924368192004604135916103458302995581684033567], [3502079784873661725653797159509384281293395206295707795122227218732714212087486146731914189685147940797929149026042551540022600387826676256658296280196079699701301422854366592495208432230193]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r292 : PLift (rowOK 292 134 5 [⟨37889817595064884714703470733, 2, [(101, 1), (53, 1), (7, 2)], 3, 37889817595064884714703470731, 37889817595064884714703470732, [(1399, 1), (619, 1)], 4, 153374760890, 118216600780703047, [118217241802600438], [78486942088525075]⟩, ⟨370632159166460717, 2, [(38603, 1), (947, 1)], 0, 0, 0, [], 1, 0, 0, [12161318], []⟩, ⟨2458564343, 2, [(8969, 1)], 0, 0, 0, [], 1, 0, 0, [5047], []⟩, ⟨54567151358972847778419492629000052490440995723130943348657982357216103416392720861329049706398813781734834474823633790592619095134266977642904178087139193717687608296551097353097684982615700004527, 2, [(37889817595064884714703470733, 1), (370632159166460717, 1), (57667, 1), (83, 1)], 5, 27283575679486423889209746314500026245220497861565471674328991178608051708196360430664524853199406890867417237411816895296309547567133488821452089043569596858843804148275548676548842491307850002262, 27283575679486423889209746314500026245220497861565471674328991178608051708196360430664524853199406890867417237411816895296309547567133488821452089043569596858843804148275548676548842491307850002263, [(2458564343, 1), (515677, 1), (127, 1), (2, 4), (3, 2)], 3, 440693671318422583346506435734745029000045957116952958226379011706926159, 51316296358034951469234771671766108140315865429080050197873615921329609978058700097126724956576835813236024876057305592323680, [51316296358034951469234771671766108140315865429080048071174877639182044099425127997190264594360015269893476496535171166932212], []⟩, ⟨5349966979358894460728530929656895221677089756188983386433074708098675667441945351701935813851517472868275981418136322802108848820464554725669511210065990490326308297385015962765476409767654235572121109756049775556332219, 0, [], 7, 3566644652905929640485687286437930147784726504125988924288716472065783778294630234467957209234344981912183987612090881868072565880309703150446340806710660326884205531590010641843650939845102823714747406504033183704221478, 3566644652905929640485687286437930147784726504125988924288716472065783778294630234467957209234344981912183987612090881868072565880309703150446340806710660326884205531590010641843650939845102823714747406504033183704221479, [(54567151358972847778419492629000052490440995723130943348657982357216103416392720861329049706398813781734834474823633790592619095134266977642904178087139193717687608296551097353097684982615700004527, 1)], 0, 54567151358972847778419492629000052490440995723130943348657982357216103416392720861329049706398813781734834474823633790592619095134266977642904178087139193717687608296551097353097684982615700004526, 0, [], []⟩, ⟨2340124260273574851468697050270531197271627416469606003643994696730116003211758653980015675372508337695268911236597240358096836417819064550171423900759850657742635426148323689729174650127928676831955182222121780996444289238562835561761609056253643788437714211, 2, [(5349966979358894460728530929656895221677089756188983386433074708098675667441945351701935813851517472868275981418136322802108848820464554725669511210065990490326308297385015962765476409767654235572121109756049775556332219, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 0, [], 11, 222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222302222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222221, 222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222302222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222, [(2340124260273574851468697050270531197271627416469606003643994696730116003211758653980015675372508337695268911236597240358096836417819064550171423900759850657742635426148323689729174650127928676831955182222121780996444289238562835561761609056253643788437714211, 1)], 0, 2340124260273574851468697050270531197271627416469606003643994696730116003211758653980015675372508337695268911236597240358096836417819064550171423900759850657742635426148323689729174650127928676831955182222121780996444289238562835561761609056253643788437714210, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r293 : PLift (rowOK 293 187 6 [⟨228469620346489262125365426431, 2, [(71, 1)], 13, 90600021861538845325575944963, 43330445238127273851362408461, [(24109, 1), (2, 8), (3, 2), (7, 1)], 4, 23718627071, 6791729451079862018, [6791729518358637140], [3942670606450893430]⟩, ⟨40917096976300278707, 2, [(239, 1), (113, 1)], 5, 20458548488150139352, 20458548488150139353, [(1579, 1)], 3, 22361797, 422667571081, [422473913106], []⟩, ⟨11505563399441, 2, [(110039, 1)], 0, 0, 0, [], 1, 0, 0, [21909], []⟩, ⟨7142413969, 7, [(2, 4), (3, 2)], 7, 2380804655, 2380804656, [(101, 1)], 3, 1009, 728210, [708322], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(12437, 1), (2477, 1), (433, 1)], 3, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111161111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(228469620346489262125365426431, 1), (40917096976300278707, 1), (11505563399441, 1), (7142413969, 1), (981373, 1), (6529, 1), (4657, 1), (2897, 1), (1987, 1)], 4, 431288764376966539372133502418912917656049732857997751996466667153387830889942213011800083413464172249, 147315798943294693777380108558971645712708933862694308439088083292888084328996179876973567714921974382346268994524235424598331584352073071409431538642394381017917534093792381912210821987524730794, [147315798943294693777380108558971645712708933862694308439088083292888084328996179876973567714922125229861482051046199507384566689886844946800481057214620680782815684890623640732139772395055513396], [84941113358089418614497280653064596552189623161825163675027502479489225608675994441740560107511466799626262569621349782649078520610178155213496095670901525482015803990807337428854164796340960904]⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r294 : PLift (rowOK 294 68 3 [⟨5106749443016439495649, 13, [(7, 2), (2, 5)], 13, 851124907169406582607, 851124907169406582608, [(159337, 1)], 3, 28361985, 275602340834, [235647305312, 651867966014, 1049414029783, 1443794838220, 1837050089685, 2229775391677, 2622208864835, 3014464485193, 3406603690236, 3798662533096, 4190663568761, 4582621631873, 4974546880215, 5366446503430, 5758325733498, 6150188468668, 6542037673033, 6933875640564, 7325704174371, 7717524711342, 8109338410630, 8501146217672, 8892948911275, 9284747138776, 9676541442668, 10068332280993, 10460120043168, 10851905062369, 11243687625331, 11635467980169, 12027246342669, 12419022901385, 12810797821805, 13202571249776, 13594343314328, 13986114130036, 14377883798986, 14769652412432, 15161420052197, 15553186791859, 15944952697763, 16336717829893, 16728482242611, 17120245985304, 17512009102941, 17903771636552, 18295533623656, 18687295098623, 19079056093001, 19470816635799, 19862576753737, 20254336471469, 20646095811776], []⟩, ⟨1623946322879227759616383, 2, [(5106749443016439495649, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨8516847995087, 2, [(46093, 1)], 0, 0, 0, [], 1, 0, 0, [34557], []⟩, ⟨715415231587307, 0, [], 5, 357707615793652, 357707615793653, [(8516847995087, 1)], 0, 8516847995086, 0, [], []⟩, ⟨415431899053, 2, [(59, 1)], 5, 207715949525, 207715949526, [(167, 1)], 3, 7848, 510352, [0, 0, 1066405, 1849402, 2525715, 3164501, 3784810, 4394471, 4997385, 5595732, 6190837, 6783553, 7374455, 7963949, 8552324, 9139798, 9726533, 10312655, 10898264, 11483438, 12068240, 12652721, 13236925, 13820886, 14404634, 14988194, 15571587, 16154831, 16737941, 17320932, 17903814, 18486599, 19069294, 19651909, 20234449, 20816922, 21399332, 21981685, 22563985, 23146236, 23728442, 24310605, 24892730, 25474818, 26056872, 26638895, 27220888, 27802852, 28384791, 28966705, 29548596, 30130466, 30712314, 31294144, 31875955, 32457748, 33039525, 33621287, 34203034, 34784767, 35366486, 35948193, 36529888, 37111571, 37693243, 38274905, 38856557, 39438199, 40019832, 40601456, 41183072, 41764679, 42346279], []⟩, ⟨3926429231, 2, [(10369, 1)], 0, 0, 0, [], 1, 0, 0, [5385], []⟩, ⟨195609592660359803, 2, [(163, 1), (47, 1), (41, 1), (2, 1)], 0, 0, 0, [], 1, 0, 0, [456862], []⟩, ⟨1087591, 2, [(5179, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨859222487821027506317086430012277530972712609574745299123304569561071338581028470266304464287004748468960636529491173719706527516999725707096398928494890051900342207982175207604243007076172023909913091660925915946036007330687284272150960671821728817, 7, [(1623946322879227759616383, 1), (715415231587307, 1), (415431899053, 1), (3926429231, 1), (1847, 1), (2, 4), (13, 1), (3, 1)], 5, 429611243910513753158543215006138765486356304787372649561652284780535669290514235133152232143502374234480318264745586859853263758499862853548199464247445025950171103991087603802121503538086011954956545830462957973018003665343642136075480335910864407, 429611243910513753158543215006138765486356304787372649561652284780535669290514235133152232143502374234480318264745586859853263758499862853548199464247445025950171103991087603802121503538086011954956545830462957973018003665343642136075480335910864408, [(195609592660359803, 1), (1087591, 1), (7, 1)], 3, 2614816842588196680255276697747817739929700844507245642990651261860830400167132978357247569, 3685256956727697026414139004004575204108027021030793543741454217450778622063960111724247485655170538294751263670417154921816058613849263827934470393208824370, [3685256956727697026414139004004575204108027021030793543741454216984476001698530162479446887825454369090557851359211140377204993728612704749321343364283224048, 10789400029291775185763717735512576802402130756647899443297235441113570071086021775572914201617623955587809539080305472602094115778174468445245955453138583812, 17893543101855853345113296467020578400696234492265005342853016664998867559352593111664374668833172442108424345459030171142013763035391045104925483576823615713, 24997686174419931504462875198528579998990338227882111242408797888848223599265369027850387385438147204227937800890017134354537812410480085539300569646424046203, 32101829246984009663812453930036581597284441963499217141964579112685499746131001471075266128449969045681034161136886774662925094437974858317688724799810400754, 39205972319548087823162032661544583195578545699116323041520360336517262649117790047451324569634655279579036041391613606490006564803198814473942055851589431149, 46310115392112165982511611393052584793872649434733428941076141560346049564264352798254300311994766732403391789774363877425076139130571909340243867568385420643, 53414258464676244141861190124560586392166753170350534840631922784173047918524102735367765723898560788407474134804151350332273902193754244456356452361951368985, 60518401537240322301210768856068587990460856905967640740187704007998887579446966379462163516741217194531542332637116502025238912671811512541418802878328207611, 67622544609804400460560347587576589588754960641584746639743485231823933729530436147396013898652389848496810947839610987484794162546252401405646741795294267099, 74726687682368478619909926319084591187049064377201852539299266455648412682078668350439587384883953527667960333892813469412694998692900853215765200557501884676, 81830830754932556779259505050592592785343168112818958438855047679472472160843342870480193547531246646465858965363058473669126448365593291028230093176910834173, 88934973827496634938609083782100594383637271848436064338410828903296212688767639420120179992669992059932307929025221994503726012181127789959022241238372481766, 96039116900060713097958662513608595981931375584053170237966610127119705045523725878812472753004731313076901844335893909119428886791846635492109142017493079175, 103143259972624791257308241245116597580225479319670276137522391350943000510569491723217116151931398558589598987234643437399032135942565994963171494364916619584, 110247403045188869416657819976624599178519583055287382037078172574766137145941083405466235765872900421915505132377107716046805567881001934202650396818651935756, 117351546117752947576007398708132600776813686790904487936633953798589143796986521388166205917268491370149237897875476453200314918054035098998380226494009362869, 124455689190317025735356977439640602375107790526521593836189735022412042722887114159689576347073459099986901068987473885584416676058517476164347819892339557899, 131559832262881103894706556171148603973401894262138699735745516246234851374900475758345670711225319113589258045526757019186547398089881357079926282217276628087, 138663975335445182054056134902656605571695997997755805635301297470057583627977379562852059697390927483873684910455172698733427878662518737777770526333328725741, 145768118408009260213405713634164607169990101733372911534857078693880250652234743774713966568904057676189988674169086002525998385813999508390045482665931435039, 152872261480573338372755292365672608768284205468990017434412859917702861541438735828105972688054053707467305665938377143334661356333014968723528169271027985874, 159976404553137416532104871097180610366578309204607123333968641141525423774031910844449441011014943684652017666469694731805048794577115786108675338889499889492, 167080547625701494691454449828688611964872412940224229233524422365347943556545123235328179477851141747797006757595394265402755205005703674896993762341044875165, 174184690698265572850804028560196613563166516675841335133080203589170426082972867362118555286363750054309396339011066086653268736395265004834034841600234445451, 181288833770829651010153607291704615161460620411458441032635984812992875733163962123408179851206677602603171075896047885306551882395558972815278925876822121225, 188392976843393729169503186023212616759754724147075546932191766036815296226325345451669324876737569965222260926344937366009869691470142095909940396742358446586, 195497119915957807328852764754720618358048827882692652831747547260637690741056948589890962251088026860334727158537124209262055274434993827945997562404904238318, 202601262988521885488202343486228619956342931618309758731303328484460062010132682767122747417941561306387747124473101469113873745790721325395821591926660162098, 209705406061085963647551922217736621554637035353926864630859109708282412396016180331258470261338701577858459896502599549843686864912961589140701382956464426148, 216809549133650041806901500949244623152931139089543970530414890932104743951530105969990259893767831426866008174548849610698560226718924341588188161056630831827, 223913692206214119966251079680752624751225242825161076429970672155927058468976282275961757432668351224398673896262786245996471841986505177207741270802551222052, 231017835278778198125600658412260626349519346560778182329526453379749357520192712473924525265211036405633197818354570206602662062302801041127071085159004979233, 238121978351342276284950237143768627947813450296395288229082234603571642489440223769604717580387855845579813905557198762594075924964932415368841217653371469588, 245226121423906354444299815875276629546107554032012394128638015827393914600572800751566837895556554094222030375818090788755878941124200269816413973472711974156, 252330264496470432603649394606784631144401657767629500028193797051216174939618173614441421422900602966191440693134411661229505880915987754404007564988262939293, 259434407569034510762998973338292632742695761503246605927749578275038424473648434426537410025574262012316628018606665475366245248705762516654389680544668164812, 266538550641598588922348552069800634340989865238863711827305359498860664066632863494045692015083819371311665488059571806357935339527869334428887977360407314693], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111111111111, 0, [], 7, 74074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074207407407407407407407407407407407407407407407407407407407407407407406, 74074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074074207407407407407407407407407407407407407407407407407407407407407407407, [(859222487821027506317086430012277530972712609574745299123304569561071338581028470266304464287004748468960636529491173719706527516999725707096398928494890051900342207982175207604243007076172023909913091660925915946036007330687284272150960671821728817, 1)], 0, 859222487821027506317086430012277530972712609574745299123304569561071338581028470266304464287004748468960636529491173719706527516999725707096398928494890051900342207982175207604243007076172023909913091660925915946036007330687284272150960671821728816, 0, [], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r295 : PLift (rowOK 295 273 5 [⟨10637629095490578401867923, 0, [], 3, 10637629095490578401867921, 10637629095490578401867922, [(185369, 1), (1283, 1)], 2, 0, 0, [213743052], [24085391]⟩, ⟨8174486078429734972915405429351, 2, [(10637629095490578401867923, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨270810336423509, 2, [(47, 1), (23, 1)], 3, 270810336423507, 270810336423508, [(827, 1)], 3, 302681, 911275435, [910680886], []⟩, ⟨334799096213, 2, [(571, 1), (127, 1)], 0, 0, 0, [], 1, 0, 0, [48264], []⟩, ⟨109510873063, 2, [(37, 1)], 3, 109510873061, 109510873062, [(53, 1), (41, 1)], 3, 47805, 1173420, [968953], []⟩, ⟨151569905267116109882071, 3, [(859, 1), (31, 1)], 3, 151569905267116109882069, 151569905267116109882070, [(100447, 1)], 3, 1907488529, 48833114032258, [48826905968599], []⟩, ⟨170061433709704275287683663, 2, [(151569905267116109882071, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨1111111111111111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 2, [(8174486078429734972915405429351, 1), (270810336423509, 1), (334799096213, 1), (109510873063, 1), (751, 1), (109, 1), (19, 1), (5, 1)], 7, 740740740740740740743407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407406, 740740740740740740743407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407407, [(170061433709704275287683663, 1), (206077, 1), (607, 1), (2, 3)], 3, 15878058275700075269170734809159869809267652985029545992105535298836452529448546585433805669696500900961207071, 56047222717757979227656929423188552712530253832699232054599570719838338462682152796484945746509032089851133738140414725309900627513333479366577832727877275808282704629687153872138219512, [56047222717757979227656929423188552712530253832699232054599570719838338462642503691418440207813284552857451248667468793016838799443404773211874245505473580723634638701660519328975163488], []⟩] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def r296 : PLift (ecppRowOK 296 107 6 [(189852389766956191561061274858797285110826332526460676823769519198822915183444871612321420095875456832312876738335943803692628980967297925862641795917717451790810570249989628408572339951558489927736830912131472028159318646112072537441989077317082502287331001653733098157239653735945254238489, 0, 7149827433322065184016681873602063219793445740105023229658057700217173969569803364254655683036340849751404639288466043181669837194068763140979047368840381301345335075581926248706837909944990611562574560370745961109106178437184247581642801984753749344215496646889279832292958830269274452286292609), (42414764881275047867885931490862405221078193327228456614334450498073523775526703117880825527240158788584523449995206488984727968273953691269670455495141950027557843817562311401711329072950619757775117335068496056113848924743195767482400153741079702652043684766897823249245064281722483, 100476726163202784384100942318573411691427274290402849085487479437720128596312290036757777596267791280962201034498695323552064437653227707388518894765905304095089464094823022386722012899038619935927431801975426461657568285367718406597880075862571801841185062254057787094115489638539657893967, 80335326965858232195238087109219434047085957918110393139757127340523306048122914777716535704646731672125931270134086446444521744223338464391155845137849757499223201990466043529612470485868437662776367010424855945886807047363551873793989154960284866167749991799171319884118290131176171663552), (1262988591012369465324691032806997462433999370714123440099553376973234758034693046230433379132137374936849316703481444926833111532491621727155850507666283887040134979866293881022110168026606321967561057919153688888750127287247177327310509474547555091991366038996774863, 35255647539867258671227150769825555868221350762320633534351369167424600754789685798111097220515764513665484687806168255885522530137215235639921959039978111568979025048376630216076675702668199383044460905644503442147435107355432676126415749024793684245226565599505113085345235656639596, 11254451691700522644717426168954052175890376060524046644112899015657478423939119389577098365803568329237233695540346360825477029499973968862564551184181150728443871358221550877348217672369566389214109288471375736379692061196686574776430581225832245695988996365309372947459001330054034), (247251438394243156989732816792310253443390567245313733812651267185222674568529322338396074347891101515804256120178087923218369920814296284383574818892046421889379347992813164359004087863662648280742383024588179987092443761394935953383, 929079369828354014442905226605378022790120268774099399626583945355101301221643068066687518787293965038385111044399313925812873325035380783190099531642228179448636585936661201490917430407895447537149382330330375171080784379717378937447849759116956428520702996567338732, 1010383312597761216335128991816549765741876814364387665989837532740303626463979629222962947220191292971673605094349811306070448379225238695894258468132281198536089190658404608408710373494012903076952138693037601825286143297751597859129801644265351675807375261524134405), (69002105486602093386481496296653806590256946939126329459552887968448202605451440119673673219929536013354882288033839620430814480267123168571376734792054844147591692683514652400998830715992414923970826560541545549, 28531371661555139860126358666860576747631193488722045318866986367567919051980242074697994873940292319513743921659184300696866277968344323974194878275693935111517817616830282703760978433414999843605307253739780240791060641741092029277, 12484741502751655077685551835795411009579463766616101664540963444768692413570966032302827281791945983695851097646168064916178680283799852049195376917636346214560174880546493349875530261533024873321544298119065865315165307024339443675), (552888195689222962480721587595280614971250265932119656254680480184356166161482016615575532799127713383130898608238235831684945616892312762759490035489287156022032623492433661380037168691168972924106186841023, 53794070863221543073848218755669567981850792189954238499398583037693067170040243164322927198524152779960243185558132433106791954404829461573412197209617101149628274020146986730299100744069876901296827734156153339, 22586077488706494167233590971912529847790169100905994917156312872588379230819511275521262202895381816770752612243450592388675975038386093052687904078206947112123874096088761268081026628623584564105567047058328035), (175567161694915414385166771892647390518899143976829057138043632291317285413892594294194092686765043554383429637242201783415873892409958757847859888341739885015619667842358175026270317, 26223660889496849677783318316552908244390004583019151960628327690302405704140082085894751368601157289058475115869193739713363910357320508199863860135616414573805073327119426774505556305854824775110732298807, 320686787984217617767184809773600007391317180528090328480256005596297622931973923213316588759465738916283825180937228393787240448750398583357666447906209033038867663383805000513635996889163264666420828094201), (11509723420301460398160069542797474136110975266775109457207465656269980403628514909631187716471860998463281526178130696827157518814220491473923667907768988968638448266349, 34921201789442373501326403799632137712237822017802784193855561676060367236713038970642027048393037885436169595954471072191480299979209942970144337531193280060828232145914898774400595, 148235316479234511902079512284113893468994154796822243664339127464464850933405562578960350078012624171523218871618438710185476810025407724674666761633620270036636639324009282031407636), (33779402639908961876665735953175733820454126019203096442974142893153505991889563967098074338448190693020580760544524845241134235798242796195580818952297606393165933, 7445666733659631036626689753002387576580722993047032990400674551207024354059859105179031779081449236559988048483518448819424078832976487519743905922283781225628181392504, 3032510033215022398016511049865007842724748101135514783326975373867747819944547461904149722445816132412572866472389115115771484453478002299442944192207559065949212538391), (503221899565127517810557303776118842994801313622078114397294867804589891343334379046158519271854065336459753847461267217688952094038137, 33344313876632517701711399658889004985480689799946767623490267981749799366727139795600015868926163047533264364700744640241947379551185655416132496391398041491264648, 10306030071959886092735487043230888631592968295928755337540120774345119822874760560598886343066703009032132845968688804413138313925485930424037230046743302474825132), (66458254036598985447775660826217491150924632015594045747133500766583342212251022846611120605395532408715232678401360896895934032763, 4404696591232246299837273846033326506841623859277765817250391130240574039362242349377549521374104967400839134319072570792291573278388, 305627437138788836004945782362314145026277114620290223542180116531946535415049940165247585825592094082656314437005340628871227006050526), (58536284332435587525811411774690218332756067975090316364158479813868265504979354778966454163844493282118560900050823, 12111767105848576574908919678302709409372744639491889764877828875778639320899701849928866009694186005999554231286374919400365017294, 3640933679519762346340477493304969894853929828471524144242086372800171402454059671811772545657715641755698584257700542024704949454), (7578493569709423553315822342657977515892810457676115531350066448030978040985608888883474522353879746996424651207, 40024394629422745639971096456569122091259331380948746248967210893072395799320688009632298916819136172767983350783721, 24313105964357334829277641921042874048639347189789894579450314820118798041345384289491511828508574831913030259971577), (85151613142802511835009239805145814785312477052540623946977112208574358789723145000818479913288273788591141071, 4106898544776719339834331392598348446529969140881216144371404459541653392978344279009145972299494110394910850460, 254750999629271390851968634560527534960513710310253926791754633049761151030961168279733742677089077317927761962), (712929722643378727509517325204881276511964074151161881310185056953378277269286870630198340786142151808321, 50943699893036137203590969774353581856771023087483744565146560009087864218802986132151623444133281095827457921, 4376224446632944088843131363390433604532625004531981856336761151284356897719428203362477224071023385257019465), (10484260627108510698669372429483548183999471678693556553062445910880015931378424927727938961152498429297, 356286955925418577383765458669950321780212602564001706603976519986204975827428825930036102061755487227339, 420888131605187262378193323004442041904001832972731375900165889895795856690241657930082075074587121964560), (290721229596572940445045158799991415417488604791442351910317291176919972797497, 4611731427093599035529949380433579409747714393042797797104887835806339343039370186097931500686974865528, 4950987246873449280539248774212087566123630378154382524870799839448875506519650563063277834505059324301), (487687469337774718002430976880557025941451952914498243191279297306333233, 193779981485204501914308903611066494129366611106944222733789416540337288105274, 155175321129979358911224507251881068820200928157598001518957912670738533694782), (63850023414363674767233814397633866796987775257, 179091137058188628525049651105620152358576879407884349220183908120775749, 265078408187992927969193907139622179673628520309023164360839879506972950), (19646161050573438389918213092680406437403981, 6857897633982392108144550157848075355432945202, 10552385039838897656850030125337903045919835606), (467735122071016045633920410788369, 4185739194798746466216330814665642853488638, 3359842108752154020600256827814117113019247), (79579905370252327759, 305419386334964512085787776501610, 454312962269408946144791610341198), (56412602209, 71751093606057011185, 50960889833158082485), (488611, 47837041934, 47605301331)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r297 : PLift (rowOK 297 208 2 [⟨1068774476957599, 2, [(814687, 1)], 0, 0, 0, [], 1, 0, 0, [237483], []⟩, ⟨164211983411393, 3, [(2, 6)], 3, 164211983411391, 164211983411392, [(8563, 1)], 4, 462401, 3097562496, [3097668520], [1595441384]⟩, ⟨31166833037703322251933181861, 2, [(53051, 1)], 7, 10388944345901107417311060619, 10388944345901107417311060620, [(35393, 1), (4019, 1)], 3, 3233358979376, 259804540419155, [0], []⟩, ⟨1574428449478543, 2, [(487, 1), (109, 1), (7, 1)], 0, 0, 0, [], 1, 0, 0, [340419], []⟩, ⟨11685407952029746147, 2, [(1574428449478543, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨8774373011744444567, 5, [(1217, 1), (17, 1), (11, 1), (7, 1), (2, 1)], 0, 0, 0, [], 1, 0, 0, [3099644], []⟩, ⟨111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111, 5, [(1068774476957599, 1), (164211983411393, 1), (706309, 1), (97, 1), (3, 2), (5, 1)], 3, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111109, 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110, [(31166833037703322251933181861, 1), (11685407952029746147, 1), (8774373011744444567, 1), (1223, 1), (139, 1), (31, 1)], 4, 3583947815650157760213897167068932951696812627092999658031064365030196593918374273914732625318455552990762280671, 149739832123293097377516644409734326381517166215179128827136310807243959053737831288270992970533423680231293846507217576616446177968995183034120463415409398219576334125202720121548050660, [149739832123293097377516644409734326381517166215179128827136310807243959055221886793550633075219395868306955652252499051563025895799461376662183744957038068815993591649538752906131214655], [3715189078114266018403087883006192688683534190250684564597850705500775065393340084934557017695631659969168417648491830348877483862227319413749460768465200353958674609343759130153817383]⟩] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def r298 : PLift (ecppRowOK 298 24 4 [(53617285570834070441483974684059498068970327308415049215218755844956387449561492051207371822570863011991685202324185897785951763374775807593666764129708774200593264384314031448733974985086148094502314183547150073532294111989804710146580763111707903439416968208848156462999938429073241, 1107363507423195360174014572997442070461095341286339522009232726006516206641003556149379427703533394441158921283414798702076073090949345543473330140559715111519724783073893257206179787651651484270945229780041085269754328665204995788767558875697044186316940185378210698988667106907527198874592921352, 1106917095165118899641707789320216456306288131157475072532192282325011239503844110274434603859591750431105499318695048823317215759246689051691593205186989143349450984233537769923953388356627502166149011363323489956279318063965478895815383868074585493153948779376157747055648664618320271999849767307), (190164551451837813807935163320540788296281464739817857764556420714878798030366853633886452980576118633015446415051651669977254477569424332506394613594031101310813753108088233051588550747410724956031128896963874118531427791570373719774469747290595767172024683707, 2321049429620883541095074640256857225118938216176612234525198299758844177380837534697733034838817876751259729496666149939260914965907262921769288253985372288633672391651061181527821873455448851325048100872622936766498065992516379541597226618721717046867892609781079823172317071008542, 45859289249763056245729220655636535091031258098448366935756936403340162679352200398899313675928035928198470949893262565061992787247714527560841191481362875749836150138279422692404108407125649407726141350096062152046423141262617789655185995127631760377711080411053957494255101757309841), (39560508780462086531293236123084385571995189966708699921751663659579102916679818152039791081198111269249419227040059999313471212842069714347298468937160729654504894309425800778363658887168081146801725488564776839060807614911831466356189344142081, 109152379960245382233697368213420226205838713160197349102471723090910047142896830432127220974090916115901558864041045015405185152153785710098417647244564268333698138399491194425721749097326320098073213123584752187217423129111826565384765676018151131852966202318, 82943614451762292818544337304744529684200199754380434152222111138547488374143155918195385582365817784502433658621347025441147309289300818216029005825380535668281523926368996232974633278915529349750950585633912989665718125836127130738976871485626649304674756327), (5671842547899708881126416901788024015757137974979782660649295275039442048795128269921205927351658191414097716266135573302946029398219822143513736750717388465309269302088130162556834170399461927716565646200053079360098498573370560187543, 25377735491368832468206852208272583584828345296791461124333597970402941353224695438071159916747556103501228522713996599488448046313320598985218164827494627780280955180270747859105126711524629177639096097588101523487296347637571261897534904263029, 31494834728346495615640808214499737556314166249158740553397136279384380904918860858746885174400701546742254017611668734773089642894755679548719285361054646820837542918220263303026364220824084619271105206679059766514344676094105510529704433666895), (1109471351480711606930296557436208842435144866174471674020112210605872270141848282320374879827329817908589839952629808521477788185946273027095239042203807243419409036619234855801690533559603362523181489108744542971371152943, 22653496053069293422588109321774663178861653802127091482080372507668703067287948374561121668113253042690032632794868926503797920336644579171083185827361599327694511758009190702410458576713648969077636168385696088786575097381853555997, 4023032613112556505960887211501157291534217018640094735038717939261989060005023652286502292471109507904095508486276329903412005042531239284889578661590948650266089697454208991018133257063199145794911952128558192685781069741539562901370), (1714306663154101356271764764630609365219215376290644808022404931265432308772962403521386020768618783069699777741973760182798579243082681412432214732349173627252963829010217250497264596615228319758529247181575038623, 85672385118813755022532763015398527340728900939774815850728932608020566915562246025583557223041458977465590444501891361068920314428941582377581496915684078145910854021080460804956689288132406285146837395958764192720800017, 461778959541208600144823385533666765201027553005831313725701212966111627102199158798196882529711641117052258928242998613823581864608488362123527046998860299191822279663049941780612997044982356160919855307314476931779937884), (71040801833721338854177575171148689162601809321582912549861319697835875392877593076189641165354921530032790973001692848527805488584895117684903527361421748522419538528581211087805636277838045066297, 302705574073698529292433917084999371060122414617561784097758950181799887103966079622456722468127849733561804009455801348953562851380064650811609833660212460115650822175080512863221955379317695890963768818148634325, 1489435690112131152379407908861865661304318358436454759198767757208406559033117477933055072946560623818127343117853342770131859340041961887861607787819754315618574886693820279992496550109063609251210717616762715700), (108931690484910492771240401679830821123199753846572651781784274630037639005426914456094224758822141796379727379740845365798571338697074538142702575339374737053849983501258997522315418689003, 50840468941649972458589723037512136222743264303760038597308226232326964883430746031677557789173369769622295184964711553510759225066082637955591371871972510107860787665607616824396533760324170126010, 32681756382851512308028302962916954766150948169429002630749005778318232364752101947469590858350155720101815247772292668433479388356779777484433153735669062835982242295855880209325368228888259611318), (216218793253174948339538165468096682111213789332693248195093037444069117567477716779978388298854927951147592846214812565114666672692873040537243513015458077830858051113811343, 0, 105299430715146990315051285770977364529400546534729388193495500539683047043845375866165878848281874306771735406809313888962410789235571521604312906364733962248732360608910927853507342735585), (579675048936125866862032615195969657134621419122502005884967928804474846025409428364550989896035126951014009567472205885149451213083921176685793788874050324999053376466289, 0, 43913695198779817594328297971944860416966768916337750738146976469614574355979363149635790346438417012702400804821381674384460851103806065014734126307925242912482526514892880), (3151944692934349663229846883364962004614660043087933712106785393299084807591038510813474926566906559710034808753168435646831377148516738274392337084904463831, 231964784108800968475623007558375691150380003515653187230614366509836695477255231221701647266800490648348255946054566177358534826400866872594895738312758931369930752011806, 267435738121836016031040287089357150509740268141273415244633792979514599493605804501749297381821088254619920510618194091944749915713889482896607977198002284285584781835462), (1050648230978116554409948961121654001538220014362644570702261797766361602530347208531657019745889764223193260297066903590915090995402499643121237915706090031, 3070608348852724672336928082951013299776867161097530244259443704521531469152274902074808834899379215464901182633950695454252755339738484389053123767892635295, 1975449823053901297653787736717721366012154407400725530194033296190194702890477492344723437120107518487943760815349825643411613822962568306399485625359234599), (522462157360115085620311207404200672706707793773186567114078582164225520267875158855782655943520072265306664896345135617447110235028392873, 965620777483268781740202685464972777548435300111818359460031002585672488171775424015628880329618384781671703548547257982078293017251469624650030044736812825, 397811258810700980170846702773426628922519058577673599226995734354857775914272957466002851036001016711429566220018028002954619564282999246835588194668427858), (31540124199222160315141032743990381690715834215103324305105860680001545854174356980497059423505943083942650367884028839738581760250621, 428718326809015580519135443505199748284182687859339201156615018364489716835767005907733270820128339611875116368155007494694958370085805641, 68058791696887402539320230514025943979816874437596097453635909514712521808452704836987162544859749280283481622549989683572097223642671720), (25375725968358638144007910971289805652566192018909688279748062578200861647378796301540292928919068888408106012005877229675249389, 29429942436287073506346874569538768694513963313368083033344391676344406425545433030522602542009739289839788149016328272802001753992401, 12125088982828936962750606847415087267720469523564536203656927453247097332760144462433444219345734492205045321773590054055812277054834), (632518853529216840029401650576216432376326460496836468748594011716980429270230503818893456538283984228080424706794679781, 6948761610948942419628264731017552039153606638620900440946356284929640642891886441038550940182556608079016548964380970703527661, 11305966043549480472332507924368900767281960004681131367895682954896442217284670307365527677268680580247800311709084181873535858), (2832979874912838066369262872417519032575703296133441024096983778952425313329885313080875468884064090530468083, 165754569699879812052362542072286773156629322061934884632917415256581928791075312771108894848963109854590076135198555605, 13892286912373898010647271019544063872699757230432958795099864252894504683457912451770826778369755384497202226892622169), (630887362331187913138722471166056213315267058991375086519877716319598641781049854465877367284589059, 1481370309914081343544708775431094440093017911558873237614882521027207908382786405859342786541475747684175790, 795535552452900839920891091972181936574659074512911207266130146710323375082018487941442244809095339093253253), (2145904578059524323932034691513000902445159318464933186093403218551512594050480982476357685123, 292119349618004499891446818349062473336491231376320542730847016726432683693896256601986611313851052, 118929993142654532025906140925025325059734248763245424355553118618775988889889242989559292613199359), (3791259820900738699282420746815322312774295103432332278392382736512135251344893644621, 1787712889382836896244685603606387437990854487586523228996291387552271598966759870940341237349, 1777575010148624270310757125473205147528795287522945219790933343191640840317391063831918645689), (56998059106793004832270077341167128382243754470611005823134053662713, 2556071436803282464421303591962303631946606977826793784962436316155350364627738402313, 3751950502280267807703863136262496233375496637366215313019465088506066553437457741379), (211137593604938136668800562374797087131333, 39183214378507914394523133813810681569513539032689770691936658617285, 14944143859150039335900488403224991591503251981411574261696668924330), (71438506324105482581329309927, 185287060400642822104993641688318038269959, 64420754632332749654704535369400461319621), (353771119146765462827, 35209947967829426912313048385, 13798602763834989983620101412), (3904535896169, 268336988827914014988, 330608517036550149344), (25294811, 3872868425012, 80864009511), (17317, 3729935, 21235571)] = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def r299 : PLift (rowOK 299 28 9 [⟨138347866482429911, 2, [(333821, 1), (431, 1)], 0, 0, 0, [], 1, 0, 0, [98310303], []⟩, ⟨2596242083, 2, [(354581, 1)], 0, 0, 0, [], 0, 1, 0, [], []⟩, ⟨3746816324975366041552997, 2, [(4259, 1), (499, 1), (163, 1)], 0, 0, 0, [], 1, 0, 0, [142979753], []⟩, ⟨37866672251943877, 2, [(104347, 1), (3, 5)], 0, 0, 0, [], 1, 0, 0, [22715337], []⟩, ⟨3682864523797, 2, [(151057, 1)], 0, 0, 0, [], 1, 0, 0, [60450], []⟩, ⟨207847605479, 2, [(17, 1)], 13, 173206337898, 173206337899, [(167, 1), (2, 3)], 4, 9351, 3533722, [3649463], [26825011]⟩, ⟨2007937223, 0, [], 5, 1003968610, 1003968611, [(526189, 1)], 0, 526188, 0, [], []⟩, ⟨11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111, 3, [(138347866482429911, 1), (2596242083, 1), (40699, 1), (19429, 1), (23, 1), (3, 2)], 3, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111109, 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111110, [(3746816324975366041552997, 1), (37866672251943877, 1), (3682864523797, 1), (207847605479, 1), (2007937223, 1)], 4, 10902177684892526188718060485567810231430340338951681946353076248043342589910158803590553191142714320044555146793, 2008158679076447611180187807787551348840801321323751754676162886289901342578412838154350286118061159205066485684423719324054738812130500029884206069170546753420901010569289853415715200744, [2008158679076447611180187807787551348840801321323751754676162886289901342589478807419509264775896315281244926569803734460700160051362682110419901261265143019475795002554902006321468167910], [787750576893902107662727596372535701685619440921886297976167638413302826412112658786668394394076246842301177915190638431078616101280821678996393045887139148947123229952132655281997176410]⟩] = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
def r300 : PLift (ecppRowOK 300 217 2 [(41765630327728218680830895473491103837208933233964545657602355447900466822803299087604746112580425986040589844302742013868528144104121382281983827345386970638940078729383220284140567126820011084293472818090696271910524554125635773449621933514011274196491874500773557874807933257590006021957901, 102630405146972934363771527029468280371417137623322620461507699193668278599322501752455037057905867676504566802863126496939254055928919002786092743520801349710787413089911169962551389469465309212099773363411131606323436675780233941342306426329379000606332509701244417886005797508176856193823082892226, 606083504646151165724562026580536609878746432433915773821120507884138898925310991036307147007372922763984611734769669475015308587582569428563561914896717008837396500467159978308624085217147783675270207744505375775688111327013192266531394438672720265951099273006258162350667737251095725579550831256), (5966518618246888382975842210498729119601276176280649379657479349700066688971899869657820873225775140862941406328963144838361163443445911754569118216520788498233876930668910174154173101530689155520530994704618715711210871688446814089426843149682049630642846445140418654653563740589259515586097, 0, 26483459485921965504316153817622449195660081867868981518114914572582519677677482736111959224460107588732792314441587368784538903695784012667847218866145629593431101868154015396466302800406846746815703947053440062932169132815011613324963155907793313680609538686039944821179787043572829466263584), (6002533821173931974824790956236145995574724523421176438287202565090610351078370090199014963003797928433542662302779823781047448132239347841618831082166555850910933065089309390673815942232897126010509438511644866667031082931470421924995926741683195551199909163899275307413719026358716209847, 1870635908211615886354629422014844837735983953903329625195965371755183515872135703331319935889898690232052796987632503973912878994321798755391456534630926396426817060829691365435332322195926331777933607192634671860376194477275809972506148963976583732177986117140417559887430156736984597261490, 1285793420314247473174591213288631919081389872089105313549601312262358895528036812298248630100349722738260717233415306416875975989338486337844930992912231573609242732006490938177506805234187429163495124835185636130340647879502165887133644959886787145698785986528636047593553394783629013162400), (160084644260025922093684418504271015456974731262566045399167979653579324490035472855745011814694845541752257902250368673486437170157866114828750677681078861672278270186128547024649360904027062983953725937833220193456273548048732508511931664220480649435191734004960339429223727298681723, 5200928546848356477236839594972929240316770542714931656825552870868215363273588997098524417441025938507446953470439762637951347648911462774256487649502212370780188598576785160189634191998512214012878219109517515518119152711363999520257084813936428084435742432114811979044179302292905813801, 5866183047408898425827972939093096209451271677800324047528242624991062220672011468128868063105231226185855941119006346477125149615309877304836024675594703054445824769707995499459979770526807362489543177803992013314945610784934983622032096470660470687054173016381251413655192215222315336596), (7961818093040324408625101791391795522022274505754459144270136928216017155573704175768583630273051839249599080004678039558889584158022255032118498917801391776094271184051353896818010499818881340012828176098653077778923942488175411825381005977890395260808962067904955929, 0, 13344547015620233228034185104811771189307686620189492944494232967267203537966786473380870941701179630510903005768801895390926804435148250612407006012092059460773991484275887656963717111695183354329124510112399847712112861080383908777556960573794935029635643263213680636575700299257777), (135463650727058027893850112449849835095732802711935684436292227329465149581586135170300919082372081573807106243235221509718345276219486477799922979382404499680712935687663254021377553550472740584929352062381237825904062918188019641555483060356685876551499921211, 3617744489171982925932988988098173704756972677203599023569001730194006795153616383334082922212967589845819458767493751633703917062569929788130592681109997715088633472370582567039051047792188284139744791227437427702562927891932445073284783006579943162912536469880149909, 7157993441174342566801836970542734443772142168660659966752771714672114631591212155804942076526315578176162287807227009385475575532223619525769525605587186686928682559528773635890232303928639367433005162668702528330848536629362306407553194719620791844580622807070415596), (15051516747450891988205568049983315010636978079103964937365803036607238842398459463366768786930231285978567360359469056635371697355226881447326403669488269217610749373113832888471144685997336204792762100766231795911916836223243803023021456953147001652112475827, 43626530216388226511251772519735389545943808560974952951828630357380175708477960542133263409553399601986171176403567327204006667243941038455828290658198902063556387467977453123161204603087869784866681750895709958783155128267788169271197783727860015694693386483, 64673242321828899250050497393259932041220124503872217024095466374443226668812116407591026666127407850880936750479510463946688522348638439860224809380527370338451931812305362634281034100184494427636229135784719995764503294368307064734047818382990091538997880317), (9799324225779371039224850858525690370388317325542299977935946466213925157701068474178837688538098314986557867478212731571280787122955164654603280812024767764036188717470363387007157902631022986672911685475452508036695322050070753090646489, 2215427351787822171775456079293216341848242172268579390700192205739798047103069893415907783564802862287095472724221531099569171743299117811487132625147752670640675322464760157624539231988196876590381293549293705400780127321419958966989133526924986623869066565, 13281157999886025410734550176250533972197266387956165415090769354108297746470145314074637280209511690320850092799266740561477021077275931442182099839980483299061319041877253673181530088136218046228488202863005276919982690801390850439988974616404050067068676027), (80205308859036578101007144154640691207814150874480675554813030711043929002775200724998262277481202139391362335921464841243672812889493586833640134842109647798565782471046064608841089612398038235128441468117584032828965919982505547047, 4341310318579321530837987843159746585427550469543062321411758249656495758488003044182269873139249406809458087690306486904187937641546430946726943816153972846541579351111502146604642606660742283980232132794542506195147301590963480722591004, 4924692988561973811654679283595416928049204235520865999102673758002749902045888889499029860651716905345044694020378880881516580645410957633702934648151788345159846513902160544714054353454422169854897085928626620689286069753129996631814427), (80205308859036578101007144154640691207814150874480675554813030711043929002775200724998262277481202139391362335921464418734132658309016346291290986853994959539978152010284088831690499556309908267893950987840921152534819111457615712317, 30216595141461391724974112830813266091806676665829971683304949971683225013344026338259948175751615507467544852786622980002164736025871843491816344894031087438203103199123375193713939366951700504935557921265257866210815439050763979932, 20254598684135334023729177771779271228872991329622631496897472985374671959382346301331799725573385993968760323228564765734244610575230393994984501125045628365725284708057477485556918126602419247052624561110273821444723938942056287487), (3007559266625750123085065295206191120405869240320443835194052630021824856783872929237627743135858585202955303961714414103906120557203700382529855862199094676103020968141639570583820244436274734153924771559881998355340581, 10838226429698318959622911162839024173477914794591704229184504831529422410164941658699920269155961867401740972610926257704816065386446139150812224321832868977820733318970030000159657298821581718229048643813474358948067798451050772590, 22716237569677148591006994864922855419104017303593451343527611842132239319173554178363717863202367308064372364354371583902522016985195057062172989521534428686358902924060091591052581233096642154159374901901318344553775688704426055671), (51830007244438510669922003109845846385535606949658567791392470019914305218595067056499242695983724667933976056433013867638577228585483188214648794776998546266930834922789785618857826319255039590179212300808717711, 2285900480221730064611840825207334092439304930233539395452013695811100455669100696992719840317164366299307129875155972018264415292525794812153822842548630535338725821757875896031918697604902524701338457781502903802385621, 240332894487148129104246601810859442650049541309870030817696624670949381344959432408726858877680065791740149131017963595322825253245087903004785785718892292952914556070738514420817158176105823803624746368170541232562526), (9445026221469941545839337182644192431790005464190263296790829835531820304011509536890850663007744759763318559552753842749425928959311986105218933067779354159419225499011899356083503, 24927808241797642605043421206854661858274168851763925866240587141938154619415604237113206595787152690131742807984251532030652867974003331415871897740594975350884906549703031687046913459999433432654937228008357313, 35872512798227361797596620118483067979933602257009281410271431420732390367673891690088011318089823152777193327137188886845728607506492513192161397621756917874877093571628616385886892774561337960819257067218401875), (28496706483721139583053149482539692299934631736395701183112776836043570688570960202747215044802881020024627615379423582311979615946924414642794073891506171396400709795641371, 6576075550296336572147100801335795314185432734487065294601498932784552296831355779023060760371958050823377770703444936007133092686718104361000782172108691812915684660696060313128114, 6423897995283183855119175195891784716129853539030506838215539241343853725179025593425866497006404364362144268338478986629716663559580048451401758581427984812874912387469953257927823), (180459427400997736083205083006299056897556100868302478378551259581860422297480089807025122727460229027044480530322824738442773750562595231336238333, 3442128932530284997046803478144393631650051309288528760554518395155956935103194918991108539055406537780338268856463734748587545499965133793457553768403933528282231625115038, 6445483341209497468341964445790596413723591365714653100407271181218798702960762461417649199060822861509737688242128622152245889220478101237345791922060570596804456241707495), (103387488114613092652819872284789635753257516201186901292476295899812363664402810612621028984055280351821571965975815536807338881, 127828833281869257099509305318737577322993548604011376020881941929002634151155104903179923719638794692446763245317238773223788253407793370013280377, 176182509301109914069301015275484537047312322270770724087212353069495507470425023616410011762848873312305671350476958430062962284669884775553108027), (6461718007163318290801242017799352234578594762574181330779768492750711602979862665332732071962249933962175548123113911407922277, 14314058365331505191833215019390258183560393369385057928205958028332577523593602870075826839202098296065917462209786833690266850, 43377869353417353863626218620846960001829389972839120566317289704258108436372537789548561526932683889748578966205654800532711715), (3428687409749378803611391049684364585121646119064897098159490531846086073802136988572866076757140826437438806769685549141, 4265507347612892681636480830108939475830855160212648075728111404335188440910575631331157173234895986608570008729016799321094188, 927206522121399921274731149876614118439074642682211629380640434823555289969631292079519412860144765408962934052842129171732272), (6632228489790544109618120591259601606927214158245700641136771234667863855597, 3163527230233706183488271496328132371941771268328664687384384109635685908879870482499888587725749484168821167142994353125, 2026283593066177056061288988419432005400252862817270784478791774537193583371669908974382196664416953565904647115088078295), (359715957031785594322102700211001265080459030430547741587800802681, 4136571604578347265265419432210803078453075092647593256883281532518009317080, 1792982531140585685239226276716138032848902310079018528018849272522746381242), (179857978515892797161051350105500491572977838010984401865760169301, 342847654473227371823444644743015912087095766577396430839794339980, 38561345476041188012505416275064481609132828457214129152270310920), (368698493538939924857991163931416465815896848228236630043, 149903810688622165548497458657999414361748003432355103466897852451, 136749612800385039137087006384893228626869045749775127594673025066), (29796374730416454717810220475098374922302840983129, 37068696639600866954767241935541707713967774162700912359, 364987299568707408928060032567618034252468484905572133168), (22779372411441716180337938686753, 23325633961006987456026508536662359684851782111004, 6509575636471499181856135071694328855450082078369), (35702453417266959919, 11500192381688605213479796906220, 7410523718214763953969652843581), (13720148341, 22284837726185874220, 11241177470489650293), (280537, 584153028, 5114988855)] = true) := ⟨by decide +kernel⟩

theorem core (n : ℕ) (h1 : 250 < n) (h2 : n ≤ 300) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      q < 2 * 10 ^ (n - 1) := by
  interval_cases n
  · exact row_sound _ _ _ _ r251.down
  · exact row_sound _ _ _ _ r252.down
  · exact row_sound _ _ _ _ r253.down
  · exact row_sound _ _ _ _ r254.down
  · exact row_sound _ _ _ _ r255.down
  · exact row_sound _ _ _ _ r256.down
  · exact row_sound _ _ _ _ r257.down
  · exact row_sound _ _ _ _ r258.down
  · exact row_sound _ _ _ _ r259.down
  · exact row_sound _ _ _ _ r260.down
  · exact row_sound _ _ _ _ r261.down
  · exact row_sound _ _ _ _ r262.down
  · exact row_sound _ _ _ _ r263.down
  · exact row_sound _ _ _ _ r264.down
  · exact row_sound _ _ _ _ r265.down
  · exact row_sound _ _ _ _ r266.down
  · exact row_sound _ _ _ _ r267.down
  · exact row_sound _ _ _ _ r268.down
  · exact row_sound _ _ _ _ r269.down
  · exact row_sound _ _ _ _ r270.down
  · exact ecppRow_sound _ _ _ _ r271.down
  · exact row_sound _ _ _ _ r272.down
  · exact row_sound _ _ _ _ r273.down
  · exact row_sound _ _ _ _ r274.down
  · exact row_sound _ _ _ _ r275.down
  · exact row_sound _ _ _ _ r276.down
  · exact ecppRow_sound _ _ _ _ r277.down
  · exact row_sound _ _ _ _ r278.down
  · exact row_sound _ _ _ _ r279.down
  · exact row_sound _ _ _ _ r280.down
  · exact row_sound _ _ _ _ r281.down
  · exact row_sound _ _ _ _ r282.down
  · exact row_sound _ _ _ _ r283.down
  · exact ecppRow_sound _ _ _ _ r284.down
  · exact row_sound _ _ _ _ r285.down
  · exact row_sound _ _ _ _ r286.down
  · exact row_sound _ _ _ _ r287.down
  · exact row_sound _ _ _ _ r288.down
  · exact row_sound _ _ _ _ r289.down
  · exact row_sound _ _ _ _ r290.down
  · exact row_sound _ _ _ _ r291.down
  · exact row_sound _ _ _ _ r292.down
  · exact row_sound _ _ _ _ r293.down
  · exact row_sound _ _ _ _ r294.down
  · exact row_sound _ _ _ _ r295.down
  · exact ecppRow_sound _ _ _ _ r296.down
  · exact row_sound _ _ _ _ r297.down
  · exact ecppRow_sound _ _ _ _ r298.down
  · exact row_sound _ _ _ _ r299.down
  · exact ecppRow_sound _ _ _ _ r300.down

end A241100BLS

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 hall
  exfalso
  obtain ⟨q, hq, hlt⟩ := A241100BLS.core n h1 h2
  have := hall q hq
  omega
