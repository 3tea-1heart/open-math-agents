import OMAStatements.S_oeis_a338162_c2
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
Counterexample to the second conjecture of Zhi-Wei Sun, OEIS A338162.
https://oeis.org/A338162
Credit: @MOAI-cloud

Set m = 4238849180. If x,y are even then z,w are even and we can
divide the whole equation by four. Since m/4 is 3 modulo 4, we cannot
do that again. For each of the two targets only the odd solutions of
the norm equation and one exponent-zero case have to be checked.

If x,y and a,b are odd solutions of the same norm equation, the two
odd numbers x*b and a*y have congruent squares modulo the norm. Their
sum is less than half that modulus, forcing equality. The table gives
one such pair per exponent and rules out the remaining sum of two
squares using a prime congruent to 3 modulo 4 of odd valuation.
-/

namespace Sun338162

/-- Two odd numbers this small cannot have equal squares modulo this power
of two unless they coincide. One of their sum and difference has valuation one. -/
private theorem short_congr {u v j : ℕ} (hu : Odd u) (hv : Odd v)
    (huv : v ≤ u) (hs : u + v < 2 ^ j)
    (hd : 2 ^ (j + 1) ∣ u ^ 2 - v ^ 2) : u = v := by
  rw [Nat.sq_sub_sq, pow_succ, Nat.mul_comm (2 ^ j) 2] at hd
  rw [Nat.odd_iff] at hu hv
  obtain ⟨s, es⟩ : ∃ s, u + v = 2*s := ⟨(u+v)/2, by omega⟩
  obtain ⟨d, ed⟩ : ∃ d, u - v = 2*d := ⟨(u-v)/2, by omega⟩
  have h : Odd s ∨ Odd d := by rw [Nat.odd_iff, Nat.odd_iff]; omega
  rcases h with h | h
  · rw [es, Nat.mul_assoc] at hd
    have e := ((Nat.coprime_two_left.mpr h).pow_left j).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
    by_contra he
    have := Nat.le_of_dvd (by omega : 0 < u - v) e
    omega
  · rw [ed, Nat.mul_comm (u + v), Nat.mul_assoc] at hd
    have e := ((Nat.coprime_two_left.mpr h).pow_left j).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hs e).elim

private theorem compare_cross {x y a b j : ℕ}
    (hx : Odd x) (hy : Odd y) (ha : Odd a) (hb : Odd b)
    (hxy : x^2 + 7*y^2 = 2^(j+1)) (hab : a^2 + 7*b^2 = 2^(j+1))
    (h : a*y ≤ x*b) : x*b = a*y := by
  apply short_congr (j := j) (hx.mul hb) (ha.mul hy) h
  · apply Nat.mul_self_lt_mul_self_iff.mp
    have key : 7 * ((x*b + a*y)*(x*b + a*y)) + (x*a)^2 + (7*y*b)^2 =
        (2 ^ (j+1))^2 + 2 * (x*a) * (7*y*b) := by
      rw [sq (2 ^ (j+1)), ← hxy, show (x^2 + 7*y^2)*(x^2 + 7*y^2) =
        (x^2 + 7*y^2)*(a^2 + 7*b^2) from by rw [hxy, hab]]
      ring
    rw [pow_succ 2 j] at key
    have gap : 2 * (x*a) * (7*y*b) ≤ (x*a)^2 + (7*y*b)^2 := by
      nlinarith [two_mul_le_add_sq (x*a) (7*y*b)]
    have pos : 0 < 2 ^ j := by positivity
    nlinarith only [key, gap, show 0 < 2 ^ j * 2 ^ j from Nat.mul_pos pos pos]
  · have H : 2 ^ (j+1) ∣ (x*b)^2 + 7*(y*b)^2 := by
      exact ⟨b^2, by rw [← hxy]; ring⟩
    have H' : 2 ^ (j+1) ∣ (a*y)^2 + 7*(y*b)^2 := by
      exact ⟨y^2, by rw [← hab]; ring⟩
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub H H'

/-- The positive odd representation of each power, when present, is unique. -/
private theorem unique_odd {x y a b j : ℕ}
    (hx : Odd x) (hy : Odd y) (ha : Odd a) (hb : Odd b)
    (hxy : x^2 + 7*y^2 = 2^(j+1)) (hab : a^2 + 7*b^2 = 2^(j+1)) :
    x = a ∧ y = b := by
  have hc : x*b = a*y := by
    rcases le_total (a*y) (x*b) with h | h
    · exact compare_cross hx hy ha hb hxy hab h
    · exact (compare_cross ha hb hx hy hab hxy h).symm
  have e : 2^(j+1) * b^2 = 2^(j+1) * y^2 := by
    calc
      _ = (x*b)^2 + 7*(b*y)^2 := by rw [← hxy]; ring
      _ = _ := by rw [hc, ← hab]; ring
  have hby := Nat.eq_of_mul_eq_mul_left (by positivity) e
  have hxa : x^2 = a^2 := by omega
  exact ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) hxa,
    Nat.pow_left_injective (by decide : 2 ≠ 0) hby.symm⟩

private def factors : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 83, 103, 139, 179, 191, 199, 311, 331, 607, 1951, 2851, 3947, 4019, 4339, 14543]

set_option maxHeartbeats 1000000 in
private theorem prime_of_mem (p : ℕ) (h : p ∈ factors) : p.Prime := by
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- A checkable obstruction to completing a partial sum of squares. -/
private def blocks (m c p e : ℕ) : Bool :=
  decide (m < c ∨
    (p ∈ factors ∧ p % 4 = 3 ∧ e % 2 = 1 ∧ p ^ e ∣ m - c ∧ ¬ p ^ (e+1) ∣ m - c))

private theorem blocked {m c p e : ℕ} (h : blocks m c p e = true)
    (z w : ℕ) (hz : m = c + z^2 + w^2) : False := by
  unfold blocks at h
  rcases of_decide_eq_true h with ht | ⟨hp, hp4, he, hd, hn⟩
  · omega
  have hnz : m - c ≠ 0 := by intro H; exact hn (by rw [H]; exact dvd_zero _)
  have hprime := prime_of_mem p hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have he1 : 1 ≤ e := by omega
  have hpm := (Nat.pow_dvd_pow p he1).trans hd
  rw [pow_one] at hpm
  have hh := Nat.eq_sq_add_sq_iff.mp
    (show ∃ r s, m - c = r^2 + s^2 from ⟨z, w, by omega⟩)
    p (Nat.mem_primeFactors.mpr ⟨hprime, hpm, hnz⟩) hp4
  rw [padicValNat_dvd_iff_le hnz] at hn hd
  obtain ⟨t, ht⟩ := hh
  omega

/-- Row i has an odd solution of the norm equation for exponent i+3,
followed by obstruction primes and their exponents for m and m/4.
A zero pair is used when the partial sum already exceeds the target. -/
private def row : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  |  0 => (1, 1, 3, 3, 3, 1)
  |  1 => (3, 1, 23, 1, 311, 1)
  |  2 => (5, 1, 3, 1, 3, 1)
  |  3 => (1, 3, 23, 1, 311, 1)
  |  4 => (11, 1, 3, 1, 3, 3)
  |  5 => (9, 5, 3947, 1, 23, 1)
  |  6 => (13, 7, 3, 3, 3, 1)
  |  7 => (31, 3, 14543, 1, 179, 1)
  |  8 => (5, 17, 3, 1, 3, 1)
  |  9 => (57, 11, 191, 1, 11, 3)
  | 10 => (67, 23, 3, 1, 607, 1)
  | 11 => (47, 45, 7, 1, 31, 1)
  | 12 => (181, 1, 23, 1, 3, 1)
  | 13 => (87, 91, 199, 1, 103, 1)
  | 14 => (275, 89, 3, 1, 3, 1)
  | 15 => (449, 93, 4339, 1, 7, 1)
  | 16 => (101, 271, 3, 1, 23, 1)
  | 17 => (999, 85, 139, 1, 7, 1)
  | 18 => (797, 457, 1951, 1, 3, 1)
  | 19 => (1201, 627, 2851, 1, 11, 1)
  | 20 => (2795, 287, 3, 1, 3, 1)
  | 21 => (393, 1541, 331, 1, 43, 1)
  | 22 => (5197, 967, 3, 1, 11, 1)
  | 23 => (5983, 2115, 23, 1, 7, 1)
  | 24 => (4411, 4049, 4019, 1, 3, 1)
  | 25 => (16377, 181, 23, 1, 19, 1)
  | 26 => (7555, 8279, 3, 1, 3, 1)
  | 27 => (25199, 7917, 47, 1, 23, 1)
  | 28 => (40309, 8641, 3, 1, 0, 0)
  | 29 => (10089, 24475, 7, 1, 11, 1)
  | 30 => (90707, 7193, 0, 0, 0, 0)
  | 31 => (70529, 41757, 0, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0, 0)

private def valid (i : ℕ) : Bool :=
  let (x,y,p,e,q,d) := row i
  decide (x % 2 = 1 ∧ y % 2 = 1 ∧ x^2 + 7*y^2 = 2^(i+3)) &&
    blocks 4238849180 (x^2 + y^2) p e && blocks 1059712295 (x^2 + y^2) q d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_ok : ∀ i : Fin 32, valid i.val = true := by decide +kernel

private theorem odd_case {m x y z w k : ℕ}
    (hm : m = 4238849180 ∨ m = 1059712295)
    (hx : Odd x) (hy : Odd y)
    (hxy : x^2 + 7*y^2 = 2^k) (hs : m = x^2+y^2+z^2+w^2) : False := by
  have lo : 3 ≤ k := by
    by_contra! h
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    have hxp : 0 < x := by rw [Nat.odd_iff] at hx; omega
    have hyp : 0 < y := by rw [Nat.odd_iff] at hy; omega
    have : 0 < x^2 := by positivity
    have : 0 < y^2 := by positivity
    omega
  have hi : k < 35 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  obtain ⟨i, rfl⟩ : ∃ i, k = i+3 := ⟨k-3, by omega⟩
  have H := table_ok ⟨i, by omega⟩
  change valid i = true at H
  unfold valid at H
  generalize hr : row i = tuple at H
  obtain ⟨a,b,p,e,q,d⟩ := tuple
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨ha,hb,hab⟩,hp⟩,hq⟩ := H
  obtain ⟨rfl, rfl⟩ := unique_odd (j:=i+2) hx hy
    (Nat.odd_iff.mpr ha) (Nat.odd_iff.mpr hb) hxy hab
  rcases hm with rfl | rfl
  · exact blocked hp z w hs
  · exact blocked hq z w hs

private theorem residue (n : ℕ) : n^2 % 4 = n % 2 := by
  have h : ∀ i : Fin 4, i.val^2 % 4 = i.val % 2 := by decide
  rw [Nat.pow_mod]
  have hi : (n%4)^2 % 4 = n%4%2 := h ⟨n%4, by omega⟩
  omega

private theorem reduced {x y z w k : ℕ} (h : x^2 + 7*y^2 = 2^k)
    (s : 1059712295 = x^2+y^2+z^2+w^2) : False := by
  by_cases hk : k = 0
  · rw [hk, pow_zero] at h
    have H : x^2+y^2 = 1 := by omega
    rw [H] at s
    exact blocked (m:=1059712295) (c:=1) (p:=83) (e:=1) (by decide) z w s
  have hd : 2 ∣ 2 ^ k := by
    exact dvd_pow_self 2 hk
  have rx := residue x
  have ry := residue y
  have rz := residue z
  have rw' := residue w
  exact odd_case (Or.inr rfl) (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega)) h s

theorem counterexample {x y z w k : ℕ} (hk : 0 < k)
    (h : x^2 + 7*y^2 = 2^k) (s : 4238849180 = x^2+y^2+z^2+w^2) : False := by
  have hd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have rx := residue x
  have ry := residue y
  by_cases hx : x % 2 = 1
  · exact odd_case (Or.inl rfl) (Nat.odd_iff.mpr hx) (Nat.odd_iff.mpr (by omega)) h s
  have rz := residue z
  have rw' := residue w
  obtain ⟨a, ha⟩ : 2 ∣ x := by omega
  obtain ⟨b, hb⟩ : 2 ∣ y := by omega
  obtain ⟨c, hc⟩ : 2 ∣ z := by omega
  obtain ⟨d, hd'⟩ : 2 ∣ w := by omega
  have hk2 : 2 ≤ k := by
    by_contra! hlt
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
    have ht : 1 < 2 ^ k := one_lt_pow₀ (by decide) (by omega)
    omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  rw [ha, hb, pow_add] at h
  rw [ha, hb, hc, hd'] at s
  exact reduced (x:=a) (y:=b) (z:=c) (w:=d) (k:=j)
    (by linarith only [h]) (by linarith only [s])

end Sun338162

/-- The second assertion fails with a = 2 and b = 529856147. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338162_c2.main) := by
  intro h
  obtain ⟨x,y,z,w,k,hk,hxy,hs⟩ :=
    h.2 4238849180 2 529856147 (by decide) (by decide) (by decide)
  exact Sun338162.counterexample hk hxy hs
