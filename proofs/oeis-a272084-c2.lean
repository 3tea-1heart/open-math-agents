import OMAStatements.S_oeis_a272084_c2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Upstream: lefttosolve statements/oeis-a272084-c2.lean (declaration OMA.S_oeis_a272084_c2.main)
-- Credit: @TataSatyaPratheek
-- Counterexample n = 3013 = 23*131: its only representation is (22,48,0,15) (4*22^2+5*48^2 = 116^2),
-- found by computer search, yet 3013 is not Listed; uniqueness is certified by a kernel-checked search.
namespace OMA.A272084C2

/-- Binary search for the integer square root (its correctness is certified at each use). -/
def bs : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | f + 1, lo, hi, r =>
    if lo + 1 < hi then
      (if ((lo + hi) / 2) ^ 2 ≤ r then bs f ((lo + hi) / 2) hi r else bs f lo ((lo + hi) / 2) r)
    else lo

def g (r : ℕ) : ℕ := bs 16 0 256 r

/-- Certified non-square. -/
abbrev NS (q : ℕ) : Prop := g q * g q ≤ q ∧ q < (g q + 1) * (g q + 1) ∧ g q * g q ≠ q

abbrev Q (x z w y r : ℕ) : Prop :=
  y * y ≤ r ∧ r < (y + 1) * (y + 1) ∧
    (y * y = r → (x = 22 ∧ y = 48 ∧ z = 0 ∧ w = 15) ∨ NS (4 * x ^ 2 + 5 * y ^ 2 + 20 * z * w))

abbrev P (x z w : ℕ) : Prop :=
  x ^ 2 + z ^ 2 + w ^ 2 ≤ 3013 →
    Q x z w (g (3013 - (x ^ 2 + z ^ 2 + w ^ 2))) (3013 - (x ^ 2 + z ^ 2 + w ^ 2))

instance instNS (q : ℕ) : Decidable (NS q) :=
  inferInstanceAs (Decidable (g q * g q ≤ q ∧ q < (g q + 1) * (g q + 1) ∧ ¬ g q * g q = q))

instance instQ (x z w y r : ℕ) : Decidable (Q x z w y r) :=
  inferInstanceAs (Decidable (y * y ≤ r ∧ r < (y + 1) * (y + 1) ∧
    (y * y = r → (x = 22 ∧ y = 48 ∧ z = 0 ∧ w = 15) ∨ NS (4 * x ^ 2 + 5 * y ^ 2 + 20 * z * w))))

instance instP (x z w : ℕ) : Decidable (P x z w) :=
  inferInstanceAs (Decidable (x ^ 2 + z ^ 2 + w ^ 2 ≤ 3013 →
    Q x z w (g (3013 - (x ^ 2 + z ^ 2 + w ^ 2))) (3013 - (x ^ 2 + z ^ 2 + w ^ 2))))

/-- `allLt n f` checks `f i` for every `i < n`. -/
def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allLt n f

theorem allLt_spec : ∀ (n : ℕ) (f : ℕ → Bool), allLt n f = true → ∀ i < n, f i = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, f, h, i, hi => by
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact allLt_spec n f h.2 i hi
    · exact h.1

/-- All checks for a fixed `w`. -/
def rowW (w : ℕ) : Bool := allLt w fun z => allLt 55 fun x => decide (P x z w)

theorem step {f : ℕ → Bool} {n : ℕ} (h1 : f n = true) (h2 : allLt n f = true) :
    allLt (n + 1) f = true := by
  simp only [allLt, h1, h2, Bool.and_self]

theorem r0 : rowW 0 = true := by decide +kernel
theorem r1 : rowW 1 = true := by decide +kernel
theorem r2 : rowW 2 = true := by decide +kernel
theorem r3 : rowW 3 = true := by decide +kernel
theorem r4 : rowW 4 = true := by decide +kernel
theorem r5 : rowW 5 = true := by decide +kernel
theorem r6 : rowW 6 = true := by decide +kernel
theorem r7 : rowW 7 = true := by decide +kernel
theorem r8 : rowW 8 = true := by decide +kernel
theorem r9 : rowW 9 = true := by decide +kernel
theorem r10 : rowW 10 = true := by decide +kernel
theorem r11 : rowW 11 = true := by decide +kernel
theorem r12 : rowW 12 = true := by decide +kernel
theorem r13 : rowW 13 = true := by decide +kernel
theorem r14 : rowW 14 = true := by decide +kernel
theorem r15 : rowW 15 = true := by decide +kernel
theorem r16 : rowW 16 = true := by decide +kernel
theorem r17 : rowW 17 = true := by decide +kernel
theorem r18 : rowW 18 = true := by decide +kernel
theorem r19 : rowW 19 = true := by decide +kernel
theorem r20 : rowW 20 = true := by decide +kernel
theorem r21 : rowW 21 = true := by decide +kernel
theorem r22 : rowW 22 = true := by decide +kernel
theorem r23 : rowW 23 = true := by decide +kernel
theorem r24 : rowW 24 = true := by decide +kernel
theorem r25 : rowW 25 = true := by decide +kernel
theorem r26 : rowW 26 = true := by decide +kernel
theorem r27 : rowW 27 = true := by decide +kernel
theorem r28 : rowW 28 = true := by decide +kernel
theorem r29 : rowW 29 = true := by decide +kernel
theorem r30 : rowW 30 = true := by decide +kernel
theorem r31 : rowW 31 = true := by decide +kernel
theorem r32 : rowW 32 = true := by decide +kernel
theorem r33 : rowW 33 = true := by decide +kernel
theorem r34 : rowW 34 = true := by decide +kernel
theorem r35 : rowW 35 = true := by decide +kernel
theorem r36 : rowW 36 = true := by decide +kernel
theorem r37 : rowW 37 = true := by decide +kernel
theorem r38 : rowW 38 = true := by decide +kernel
theorem r39 : rowW 39 = true := by decide +kernel
theorem r40 : rowW 40 = true := by decide +kernel
theorem r41 : rowW 41 = true := by decide +kernel
theorem r42 : rowW 42 = true := by decide +kernel
theorem r43 : rowW 43 = true := by decide +kernel
theorem r44 : rowW 44 = true := by decide +kernel
theorem r45 : rowW 45 = true := by decide +kernel
theorem r46 : rowW 46 = true := by decide +kernel
theorem r47 : rowW 47 = true := by decide +kernel
theorem r48 : rowW 48 = true := by decide +kernel
theorem r49 : rowW 49 = true := by decide +kernel
theorem r50 : rowW 50 = true := by decide +kernel
theorem r51 : rowW 51 = true := by decide +kernel
theorem r52 : rowW 52 = true := by decide +kernel
theorem r53 : rowW 53 = true := by decide +kernel
theorem r54 : rowW 54 = true := by decide +kernel

theorem checkAll_true : allLt 55 rowW = true :=
  step r54 <| step r53 <| step r52 <| step r51 <| step r50 <| step r49 <| step r48 <| step r47 <|
  step r46 <| step r45 <| step r44 <| step r43 <| step r42 <| step r41 <| step r40 <| step r39 <|
  step r38 <| step r37 <| step r36 <| step r35 <| step r34 <| step r33 <| step r32 <| step r31 <|
  step r30 <| step r29 <| step r28 <| step r27 <| step r26 <| step r25 <| step r24 <| step r23 <|
  step r22 <| step r21 <| step r20 <| step r19 <| step r18 <| step r17 <| step r16 <| step r15 <|
  step r14 <| step r13 <| step r12 <| step r11 <| step r10 <| step r9 <| step r8 <| step r7 <|
  step r6 <| step r5 <| step r4 <| step r3 <| step r2 <| step r1 <| step r0 <| rfl

theorem allP : ∀ w < 55, ∀ z < w, ∀ x < 55, P x z w := by
  intro w hw z hz x hx
  have h1 : rowW w = true := allLt_spec _ _ checkAll_true w hw
  have h2 := allLt_spec w _ h1 z hz
  have h3 := allLt_spec _ _ h2 x hx
  exact of_decide_eq_true h3

theorem sq_unique {y a r : ℕ} (h1 : a * a ≤ r) (h2 : r < (a + 1) * (a + 1)) (hy : y * y = r) :
    y = a := by
  apply le_antisymm
  · by_contra h
    have : a + 1 ≤ y := by omega
    have := Nat.mul_le_mul this this
    omega
  · by_contra h
    have : y + 1 ≤ a := by omega
    have := Nat.mul_le_mul this this
    nlinarith

theorem bound {t s : ℕ} (h : t ^ 2 ≤ s) (hs : s = 3013) : t < 55 := by
  subst hs
  by_contra hc
  have : 55 ≤ t := by omega
  nlinarith

end OMA.A272084C2

open OMA.S_oeis_a272084_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272084_c2.main) := by
  intro h
  have rep0 : Represents 3013 (22, 48, 0, 15) := by
    refine ⟨by norm_num, by norm_num, ⟨116, by norm_num⟩⟩
  have uniq : ∀ v, Represents 3013 v → v = (22, 48, 0, 15) := by
    rintro ⟨x, y, z, w⟩ ⟨hzw, hsum, hsq⟩
    have hw : w < 55 := OMA.A272084C2.bound (s := 3013) (by nlinarith) rfl
    have hx : x < 55 := OMA.A272084C2.bound (s := 3013) (by nlinarith) rfl
    have hs : x ^ 2 + z ^ 2 + w ^ 2 ≤ 3013 := by nlinarith
    obtain ⟨h1, h2, h3⟩ := OMA.A272084C2.allP w hw z hzw x hx hs
    have hyr : y * y = 3013 - (x ^ 2 + z ^ 2 + w ^ 2) :=
      Nat.eq_sub_of_add_eq (by rw [hsum]; ring)
    have hy := OMA.A272084C2.sq_unique h1 h2 hyr
    rw [← hy] at h3
    rcases h3 hyr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨a1, a2, a3⟩
    · rfl
    · exfalso
      obtain ⟨k, hk⟩ := hsq
      have := OMA.A272084C2.sq_unique a1 a2 hk.symm
      subst this
      exact a3 hk.symm
  have hL := (h 3013 (by norm_num)).2 ⟨(22, 48, 0, 15), rep0, uniq⟩
  rcases hL with ⟨k, q, hq, hk⟩ | ⟨k, m, hm, hk⟩
  · rcases k with _ | k
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num at hk
    · have : (2 : ℕ) ∣ 3013 := ⟨2 ^ k * q, by rw [hk]; ring⟩
      norm_num at this
  · rcases k with _ | k
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hk
    · have : (4 : ℕ) ∣ 3013 := ⟨4 ^ k * m, by rw [hk]; ring⟩
      norm_num at this
