import OMAReductions.R_oeis_a030063_R1_H1_R1

/-!
Source: OEIS A030063 and the ordered regularity assertion in Theorem 3 of
He, Togbé and Ziegler, arXiv:1610.04020 (attributed there to Fujita).
Credit: @Daikine-yurp

Pass from a finite set to its increasing enumeration. For the first three
entries, the difference k of two products of roots is positive. Either k is
one, giving a regular triple, or k squared is at least the third entry plus
one. In the latter case a product estimate forces c > 4ab. The two remaining
tasks concern the fourth entry in these restricted ranges.
-/

namespace OMA.R_oeis_a030063_R1_H1_R1_H1_R1

set_option maxHeartbeats 1200000 in
lemma triple_gap (x y z : ℕ) (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (h₁ : IsSquare (x*y+1)) (h₂ : IsSquare (x*z+1)) (h₃ : IsSquare (y*z+1)) :
    (∃ r : ℕ, x*y+1 = r*r ∧ z = x+y+2*r) ∨ 4*x*y < z := by
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨s, hs⟩ := h₂
  obtain ⟨t, ht⟩ := h₃
  have hz : 0 < z := by omega
  have hst : (s*t)^2 = (x*z+1)*(y*z+1) := by
    rw [hs, ht]
    ring
  have bal : (r*z)^2 + (x+y)*z + 1 = (s*t)^2 + z*z := by
    rw [hst, mul_pow, pow_two r, ← hr]
    ring
  have hxr : x ≤ r := by
    by_contra! h
    have hlt := Nat.mul_self_lt_mul_self h
    have hle := Nat.mul_le_mul_left x hxy.le
    omega
  have strict : s*t < r*z := by
    by_contra! h
    rcases h.eq_or_lt with he | hl
    · rw [he] at bal
      have heq : (x+y)*z+1 = z*z := by omega
      by_cases small : z ≤ x+y
      · have := Nat.mul_le_mul_right z small
        omega
      · have := Nat.mul_le_mul_right z (show x+y+1 ≤ z by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    · have hsq := Nat.mul_self_le_mul_self (show r*z+1 ≤ s*t by omega)
      have hpos := Nat.mul_lt_mul_of_pos_right (show x+y < z+2*r by omega) hz
      nlinarith only [bal, hsq, hpos]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le strict.le
  have hkpos : 0 < k := by omega
  have residue : (x+y+2*r*k)*z + 1 = z*z + k*k := by
    rw [hk] at bal
    nlinarith only [bal, congrArg (fun u : ℕ => u*k) hk]
  by_cases one : k = 1
  · left
    refine ⟨r, hr, ?_⟩
    rw [one, Nat.mul_one, Nat.mul_one] at residue
    exact Nat.eq_of_mul_eq_mul_right hz (by omega)
  right
  have hbig : z < k*k := by
    have hk2 : 1 < k*k := by
      have := Nat.mul_self_le_mul_self (show 2 ≤ k by omega)
      omega
    have hgt : z < x+y+2*r*k := by
      by_contra! h
      have := Nat.mul_le_mul_right z h
      omega
    have hmul := Nat.mul_le_mul_right z (show z+1 ≤ x+y+2*r*k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hbound : 2*k*(s*t) < z*z := by
    rw [hk] at bal
    nlinarith only [bal, Nat.zero_le ((x+y)*z), Nat.zero_le (k*k)]
  have roots : x*y*(z*z) ≤ (s*t)^2 := by
    rw [hst]
    nlinarith only [Nat.zero_le (x*z), Nat.zero_le (y*z)]
  by_contra! hsmall
  have hle : z*z ≤ 4*x*y*(k*k) := Nat.mul_le_mul hsmall hbig.le
  have impossible : (z*z)*(z*z) ≤ (2*k*(s*t))*(2*k*(s*t)) := by
    calc
      _ ≤ 4*x*y*(k*k)*(z*z) := Nat.mul_le_mul_right _ hle
      _ = 4*(k*k)*(x*y*(z*z)) := by ring
      _ ≤ 4*(k*k)*(s*t)^2 := Nat.mul_le_mul_left _ roots
      _ = _ := by ring
  exact (Nat.not_le_of_gt (Nat.mul_self_lt_mul_self hbound)) impossible

def H1 : Prop :=
  ∀ a b c d e : ℕ, 0 < a → a < b → b < c → c < d → d < e →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (a*d+1) → IsSquare (a*e+1) →
    IsSquare (b*c+1) → IsSquare (b*d+1) → IsSquare (b*e+1) →
    IsSquare (c*d+1) → IsSquare (c*e+1) → IsSquare (d*e+1) →
    (∃ r : ℕ, a*b+1 = r*r ∧ c = a+b+2*r) →
    d = a + b + c + 2*a*b*c +
      2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

def H2 : Prop :=
  ∀ a b c d e : ℕ, 0 < a → a < b → b < c → c < d → d < e →
    IsSquare (a*b+1) → IsSquare (a*c+1) → IsSquare (a*d+1) → IsSquare (a*e+1) →
    IsSquare (b*c+1) → IsSquare (b*d+1) → IsSquare (b*e+1) →
    IsSquare (c*d+1) → IsSquare (c*e+1) → IsSquare (d*e+1) →
    4*a*b < c →
    d = a + b + c + 2*a*b*c +
      2 * Nat.sqrt (a*b+1) * Nat.sqrt (a*c+1) * Nat.sqrt (b*c+1)

theorem main : H1 → H2 → OMA.R_oeis_a030063_R1_H1_R1.H1 := by
  intro regular large S _ hS
  let f : Fin 5 ↪o ℕ := S.orderEmbOfFin hS.1
  have mem (i : Fin 5) : f i ∈ S := S.orderEmbOfFin_mem hS.1 i
  have pos : 0 < f 0 := hS.2.1 _ (mem 0)
  have inc (i j : Fin 5) (h : i < j) : f i < f j := f.strictMono h
  have sq (i j : Fin 5) (h : i < j) : IsSquare (f i * f j + 1) :=
    hS.2.2 _ (mem i) _ (mem j) (inc i j h).ne
  have ab := inc 0 1 (by decide)
  have bc := inc 1 2 (by decide)
  have cd := inc 2 3 (by decide)
  have de := inc 3 4 (by decide)
  refine ⟨f 0, mem 0, f 1, mem 1, f 2, mem 2, f 3, mem 3, f 4, mem 4, ab, bc, cd, de, ?_⟩
  rcases triple_gap (f 0) (f 1) (f 2) pos ab bc
      (sq 0 1 (by decide)) (sq 0 2 (by decide)) (sq 1 2 (by decide)) with h | h
  · exact regular _ _ _ _ _ pos ab bc cd de
      (sq 0 1 (by decide)) (sq 0 2 (by decide)) (sq 0 3 (by decide)) (sq 0 4 (by decide))
      (sq 1 2 (by decide)) (sq 1 3 (by decide)) (sq 1 4 (by decide))
      (sq 2 3 (by decide)) (sq 2 4 (by decide)) (sq 3 4 (by decide)) h
  · exact large _ _ _ _ _ pos ab bc cd de
      (sq 0 1 (by decide)) (sq 0 2 (by decide)) (sq 0 3 (by decide)) (sq 0 4 (by decide))
      (sq 1 2 (by decide)) (sq 1 3 (by decide)) (sq 1 4 (by decide))
      (sq 2 3 (by decide)) (sq 2 4 (by decide)) (sq 3 4 (by decide)) h

end OMA.R_oeis_a030063_R1_H1_R1_H1_R1
