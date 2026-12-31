import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

-- The target is H1 of walterreade's reduction in receipt 143135.
-- https://lefttosolve.com/r/143135

/-!
For the bounded Pell subproblem of Erdős 373, a table gives just one
positive solution and a few integer brackets for each admissible d.

A positive solution is a power of the fundamental solution. Bracketing
the x-coordinates of all possible higher powers proves that each row
really gives the fundamental solution. In the main scan only residues
are needed: when g = gcd(Y,M) and g * 100! divides M, a Y with no
prime divisor over 100 must equal g. Hence the divisibility test can
be performed on d*g²/4. The kernel checks the brackets, the coverage
of the table, all residue steps, and the prime witnesses.
-/

open Pell Pell.Solution₁

namespace FactorialPell

-- The second component is the coefficient of the initial y-coordinate.
private def coords (t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | i+1 =>
    let a := coords t i
    (a.1*t + (t*t-1)*a.2, a.1 + a.2*t)

private theorem coord_eq {d : ℕ} {u : Solution₁ (d : ℤ)}
    (hu : IsFundamental u) {t : ℕ} (ht : u.x = (t : ℤ)) (i : ℕ) :
    (u^i).x = ((coords t i).1 : ℤ) ∧ (u^i).y = ((coords t i).2 : ℤ) * u.y := by
  have hp := hu.1
  have h : 1 ≤ t*t := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have he : ((t*t-1 : ℕ) : ℤ) = (d:ℤ)*u.y^2 := by
    rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_one, ← ht, ← pow_two]
    have e := u.prop
    omega
  induction i with
  | zero => simp [coords]
  | succ i ih =>
    rw [pow_succ, x_mul, y_mul, ih.1, ih.2, ht, coords]
    dsimp only
    simp only [Nat.cast_add, Nat.cast_mul, he]
    constructor
    · ring
    · ring

private theorem coord_mono {s t : ℕ} (h : s ≤ t) (i : ℕ) :
    (coords s i).1 ≤ (coords t i).1 ∧ (coords s i).2 ≤ (coords t i).2 := by
  induction i with
  | zero => simp [coords]
  | succ i ih =>
    rw [coords, coords]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul ih.1 h)
      (Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul h h) 1) ih.2),
      Nat.add_le_add ih.1 (Nat.mul_le_mul ih.2 h)⟩

private theorem grow {i j : ℕ} (h : i ≤ j) : (coords 2 i).1 ≤ (coords 2 j).1 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact ih.trans (le_trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 2))
      (Nat.le_add_right _ ((2*2-1) * (coords 2 j).2)))

-- Each entry z certifies that x is strictly between the i-th powers
-- corresponding to z and z+1. The last check excludes every higher power.
private def brackets (x : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (x < (coords 2 i).1)
  | i, z::zs => decide ((coords z i).1 < x ∧ x < (coords (z+1) i).1) &&
    brackets x (i+1) zs

private theorem brackets_sound {x i t k : ℕ} {zs : List ℕ}
    (ok : brackets x i zs = true) (ht : 2 ≤ t) (hk : i ≤ k) :
    x ≠ (coords t k).1 := by
  induction zs generalizing i with
  | nil =>
    have h : x < (coords 2 i).1 := of_decide_eq_true ok
    exact ne_of_lt (h.trans_le ((grow hk).trans (coord_mono ht k).1))
  | cons z zs ih =>
    simp only [brackets, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases h : i = k
    · subst k
      rcases le_or_gt t z with htz | htz
      · exact ne_of_gt (lt_of_le_of_lt (coord_mono htz i).1 ok.1.1)
      · exact ne_of_lt (ok.1.2.trans_le (coord_mono htz i).1)
    · exact ih ok.2 (by omega)

private theorem base_eq {d x y : ℕ} {zs : List ℕ}
    (hx : 1 < x) (he : x*x = 1 + d*(y*y)) (hb : brackets x 2 zs = true)
    {u : Solution₁ (d : ℤ)} (hu : IsFundamental u) :
    u.x = (x:ℤ) ∧ u.y = (y:ℤ) := by
  have hh : (x:ℤ)^2 - (d:ℤ)*(y:ℤ)^2 = 1 := by
    have : (x:ℤ)*x = 1 + (d:ℤ)*(y*y) := by exact_mod_cast he
    rw [pow_two, pow_two, this]
    omega
  let v := Solution₁.mk (x:ℤ) (y:ℤ) hh
  obtain ⟨i, hv⟩ := hu.eq_pow_of_nonneg (a := v)
    (show 0 < (x:ℤ) by omega) (show 0 ≤ (y:ℤ) by omega)
  have heq : (x:ℤ) = (u^i).x := congrArg Solution₁.x hv
  have hux := hu.1
  have hi : i = 1 := by
    by_cases h0 : i = 0
    · rw [h0, pow_zero, x_one] at heq
      omega
    by_contra hn
    have tx : u.x = (u.x.toNat : ℤ) := (Int.toNat_of_nonneg hu.x_pos.le).symm
    rw [(coord_eq hu tx i).1] at heq
    exact brackets_sound hb (show 2 ≤ u.x.toNat by omega) (show 2 ≤ i by omega)
      (by exact_mod_cast heq)
  rw [hi, pow_one] at hv
  exact ⟨congrArg Solution₁.x hv.symm, congrArg Solution₁.y hv.symm⟩



-- A common multiple of the prime powers needed in the scan. Its size is
-- not a hypothesis. Every row and exponent checks its own gcd bound.
private def cap : ℕ :=
  1992778535308495849093366607645441037372444251528453126492221806499992474987808845860606495185126880424960000000

private def modulus : ℕ := cap * (100 : ℕ).factorial

private theorem recover {Y : ℕ} (small : ∀ p : ℕ, p.Prime → p ∣ Y → p < 101)
    (test : (Y % modulus).gcd modulus ∣ cap) :
    Y % modulus = Y ∧ Y.gcd modulus = Y := by
  have eq : Y.gcd modulus = (Y % modulus).gcd modulus := by
    rw [Nat.gcd_comm Y, Nat.gcd_rec modulus Y]
  rw [← eq] at test
  have hpos : 0 < Y.gcd modulus :=
    Nat.gcd_pos_of_pos_right Y (by decide +kernel)
  have hq : Y / Y.gcd modulus = 1 := by
    by_contra ne
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd ne
    have hpy : p ∣ Y := by
      have g := Nat.gcd_dvd_left Y modulus
      exact dvd_trans hdiv (by
        exact ⟨Y.gcd modulus, (Nat.div_mul_cancel g).symm⟩)
    have hpf : p ∣ (100 : ℕ).factorial :=
      Nat.dvd_factorial hp.pos (Nat.le_of_lt_succ (small p hp hpy))
    have hpm : p ∣ modulus / Y.gcd modulus :=
      Nat.dvd_div_of_mul_dvd (Nat.mul_dvd_mul test hpf)
    have h := Nat.dvd_gcd hdiv hpm
    rw [Nat.coprime_iff_gcd_eq_one.mp (Nat.coprime_div_gcd_div_gcd hpos)] at h
    exact hp.not_dvd_one h
  have hy := Nat.div_mul_cancel (Nat.gcd_dvd_left Y modulus)
  rw [hq, one_mul] at hy
  rw [hy] at test
  have hlt : cap < modulus := by decide +kernel
  exact ⟨Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by decide +kernel) test) hlt), hy⟩

private def witness (a : ℕ) : Bool :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97].any
    fun p : ℕ => decide (p ∣ a ∧ ¬ p.factorial ∣ a ∧ p.Prime)

private def testY (d r : ℕ) : Bool :=
  let g := r.gcd modulus
  let z := d*g*g
  (cap % g == 0) && (if g = r ∧ z % 4 = 0 ∧ 4*226*225 ≤ z then
    witness (z/4) else true)

private theorem testY_sound {d Y n : ℕ} (ok : testY d (Y % modulus) = true)
    (small : ∀ p : ℕ, p.Prime → p ∣ Y → p < 101)
    (eq : d*Y*Y = 4*(n*(n-1))) (hn : 225 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n*(n-1) ∧ ¬ p.factorial ∣ n*(n-1) := by
  simp only [testY, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨hy, hg⟩ := recover small (Nat.dvd_of_mod_eq_zero ok.1)
  have h := ok.2
  rw [hy, hg, eq] at h
  have hbound := Nat.mul_le_mul (show 226 ≤ n by omega) (show 225 ≤ n-1 by omega)
  have hc : Y = Y ∧ 4*(n*(n-1)) % 4 = 0 ∧ 4*226*225 ≤ 4*(n*(n-1)) := by
    exact ⟨rfl, by omega, by omega⟩
  rw [if_pos hc, Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h
  simp only [witness, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨p,_,hp,hf,hprime⟩ := h
  exact ⟨p, hprime, hp, hf⟩

private def scan (d x y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, a, b => testY d ((b*y) % modulus) &&
    scan d x y j ((a*x+(x*x-1)*b)%modulus) ((a+b*x)%modulus)

private theorem scan_sound {d x y k j i : ℕ}
    (ok : scan d x y j ((coords x i).1 % modulus) ((coords x i).2 % modulus) = true)
    (lo : i ≤ k) (hi : k < i+j) :
    testY d (((coords x k).2*y) % modulus) = true := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [scan] at ok
    simp only [Bool.and_eq_true] at ok
    by_cases h : i = k
    · subst k
      simpa only [Nat.mod_mul_mod] using ok.1
    · apply ih (i := i+1) _ (by omega) (by omega)
      rw [coords]
      dsimp only
      have add (a b c d : ℕ) (e : a % modulus = c % modulus)
          (f : b % modulus = d % modulus) : (a+b)%modulus = (c+d)%modulus := by
        rw [Nat.add_mod, e, f, ← Nat.add_mod]
      have left := add _ _ _ _
        (Nat.mod_mul_mod (coords x i).1 x modulus)
        (Nat.mul_mod_mod (x*x-1) (coords x i).2 modulus)
      have right := add _ _ _ _ (Nat.mod_mod (coords x i).1 modulus)
        (Nat.mod_mul_mod (coords x i).2 x modulus)
      rw [← left, ← right]
      exact ok.2

private def row (d x y : ℕ) (zs : List ℕ) : Bool :=
  decide (1 < x ∧ x*x = 1 + d*(y*y)) && brackets x 2 zs &&
    scan d x y 1100 (x % modulus) (1 % modulus)

private def goal (d : ℕ) : Prop :=
  ∀ (u : Solution₁ (d : ℤ)), IsFundamental u → ∀ k ≤ 1100,
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (u^k).y → p < 101) →
    ∀ n : ℕ, (u^k).x = 2*(n : ℤ)-1 → 225 < n →
      ∃ p : ℕ, p.Prime ∧ p ∣ n*(n-1) ∧ ¬ p.factorial ∣ n*(n-1)

private theorem row_sound {d x y : ℕ} {zs : List ℕ} (ok : row d x y zs = true) : goal d := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro u hu k hk hp n hnx hn
  obtain ⟨hx, hy⟩ := base_eq ok.1.1.1 ok.1.1.2 ok.1.2 hu
  have hk1 : 1 ≤ k := by
    by_contra h
    rw [show k = 0 by omega, pow_zero, x_one] at hnx
    omega
  have sc := scan_sound (d := d) (x := x) (y := y) (j := 1100) (i := 1)
    (by simpa only [coords, zero_mul, mul_zero, one_mul, add_zero] using ok.2)
    hk1 (by omega)
  let Y := (coords x k).2*y
  have hY : (u^k).y = (Y:ℤ) := by
    rw [(coord_eq hu hx k).2, hy, Nat.cast_mul]
  refine testY_sound sc ?_ ?_ hn
  · intro p prime dvd
    apply hp p prime
    rw [hY]
    exact_mod_cast dvd
  · have h := (u^k).prop
    rw [hY, hnx] at h
    change d*Y*Y = _
    have he : (d:ℤ)*Y*Y = 4*((n:ℤ)*((n:ℤ)-1)) := by
      linear_combination -h
    have hn' : 1 ≤ n := by omega
    exact_mod_cast (show (d:ℤ)*Y*Y = 4*((n:ℤ)*((n - 1 : ℕ):ℤ)) by
      rw [Nat.cast_sub hn', Nat.cast_one]
      exact he)



private def excluded (d : ℕ) : Bool :=
  (List.range 18).any (fun p => decide (1 < p ∧ p*p ∣ d)) ||
    [101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,
     197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293].any
      (fun p : ℕ => decide (p ∣ d ∧ p.Prime ∧ 101 ≤ p))

private theorem excluded_false {d : ℕ} (hs : Squarefree d)
    (hp : ∀ p : ℕ, p.Prime → p ∣ d → p < 101) (h : excluded d = true) : False := by
  simp only [excluded, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨p,_,hlt,hd⟩ | ⟨p,_,hd,prime,hle⟩
  · have he : p = 1 := Nat.isUnit_iff.mp (hs p hd)
    omega
  · exact (Nat.not_le_of_lt (hp p prime hd)) hle

private theorem cons {d : ℕ} {ds : List ℕ} (first : goal d)
    (rest : ∀ e ∈ ds, goal e) : ∀ e ∈ d::ds, goal e := by
  intro e he
  rcases List.mem_cons.mp he with h|h
  · exact h.symm ▸ first
  · exact rest e h

private theorem empty : ∀ e ∈ ([] : List ℕ), goal e := by simp

private def targets : List ℕ := [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43, 46, 47, 51, 53, 55, 57, 58, 59, 61, 62, 65, 66, 67, 69, 70, 71, 73, 74, 77, 78, 79, 82, 83, 85, 86, 87, 89, 91, 93, 94, 95, 97, 102, 105, 106, 110, 111, 114, 115, 118, 119, 122, 123, 129, 130, 133, 134, 138, 141, 142, 143, 145, 146, 154, 155, 158, 159, 161, 165, 166, 170, 174, 177, 178, 182, 183, 185, 186, 187, 190, 194, 195, 201, 203, 205, 209, 210, 213, 215, 217, 219, 221, 222, 230, 231, 235, 237, 238, 246, 247, 249, 253, 255, 258, 259, 265, 266, 267, 273, 282, 285, 286, 287, 290, 291, 295, 299]

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem cover : ∀ d : Fin 301,
    d.val ≤ 1 ∨ d.val ∈ targets ∨ excluded d.val = true := by decide +kernel

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify2 : goal 2 :=
  row_sound (x := 3) (y := 2) (zs := []) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify3 : goal 3 :=
  row_sound (x := 2) (y := 1) (zs := []) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify5 : goal 5 :=
  row_sound (x := 9) (y := 4) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify6 : goal 6 :=
  row_sound (x := 5) (y := 2) (zs := []) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify7 : goal 7 :=
  row_sound (x := 8) (y := 3) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify10 : goal 10 :=
  row_sound (x := 19) (y := 6) (zs := [3]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify11 : goal 11 :=
  row_sound (x := 10) (y := 3) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify13 : goal 13 :=
  row_sound (x := 649) (y := 180) (zs := [18, 5, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify14 : goal 14 :=
  row_sound (x := 15) (y := 4) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify15 : goal 15 :=
  row_sound (x := 4) (y := 1) (zs := []) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify17 : goal 17 :=
  row_sound (x := 33) (y := 8) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify19 : goal 19 :=
  row_sound (x := 170) (y := 39) (zs := [9, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify21 : goal 21 :=
  row_sound (x := 55) (y := 12) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify22 : goal 22 :=
  row_sound (x := 197) (y := 42) (zs := [9, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify23 : goal 23 :=
  row_sound (x := 24) (y := 5) (zs := [3]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify26 : goal 26 :=
  row_sound (x := 51) (y := 10) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify29 : goal 29 :=
  row_sound (x := 9801) (y := 1820) (zs := [70, 13, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify30 : goal 30 :=
  row_sound (x := 11) (y := 2) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify31 : goal 31 :=
  row_sound (x := 1520) (y := 273) (zs := [27, 7, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify33 : goal 33 :=
  row_sound (x := 23) (y := 4) (zs := [3]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify34 : goal 34 :=
  row_sound (x := 35) (y := 6) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify35 : goal 35 :=
  row_sound (x := 6) (y := 1) (zs := []) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify37 : goal 37 :=
  row_sound (x := 73) (y := 12) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify38 : goal 38 :=
  row_sound (x := 37) (y := 6) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify39 : goal 39 :=
  row_sound (x := 25) (y := 4) (zs := [3]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify41 : goal 41 :=
  row_sound (x := 2049) (y := 320) (zs := [32, 8, 4, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify42 : goal 42 :=
  row_sound (x := 13) (y := 2) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify43 : goal 43 :=
  row_sound (x := 3482) (y := 531) (zs := [41, 9, 4, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify46 : goal 46 :=
  row_sound (x := 24335) (y := 3588) (zs := [110, 18, 7, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify47 : goal 47 :=
  row_sound (x := 48) (y := 7) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify51 : goal 51 :=
  row_sound (x := 50) (y := 7) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify53 : goal 53 :=
  row_sound (x := 66249) (y := 9100) (zs := [182, 25, 9, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify55 : goal 55 :=
  row_sound (x := 89) (y := 12) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify57 : goal 57 :=
  row_sound (x := 151) (y := 20) (zs := [8, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify58 : goal 58 :=
  row_sound (x := 19603) (y := 2574) (zs := [99, 17, 7, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify59 : goal 59 :=
  row_sound (x := 530) (y := 69) (zs := [16, 5, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify61 : goal 61 :=
  row_sound (x := 1766319049) (y := 226153980) (zs := [29718, 761, 121, 40, 19, 11, 7, 5, 4, 3, 3, 2, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify62 : goal 62 :=
  row_sound (x := 63) (y := 8) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify65 : goal 65 :=
  row_sound (x := 129) (y := 16) (zs := [8, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify66 : goal 66 :=
  row_sound (x := 65) (y := 8) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify67 : goal 67 :=
  row_sound (x := 48842) (y := 5967) (zs := [156, 23, 8, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify69 : goal 69 :=
  row_sound (x := 7775) (y := 936) (zs := [62, 12, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify70 : goal 70 :=
  row_sound (x := 251) (y := 30) (zs := [11, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify71 : goal 71 :=
  row_sound (x := 3480) (y := 413) (zs := [41, 9, 4, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify73 : goal 73 :=
  row_sound (x := 2281249) (y := 267000) (zs := [1068, 82, 23, 10, 6, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify74 : goal 74 :=
  row_sound (x := 3699) (y := 430) (zs := [43, 9, 4, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify77 : goal 77 :=
  row_sound (x := 351) (y := 40) (zs := [13, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify78 : goal 78 :=
  row_sound (x := 53) (y := 6) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify79 : goal 79 :=
  row_sound (x := 80) (y := 9) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify82 : goal 82 :=
  row_sound (x := 163) (y := 18) (zs := [9, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify83 : goal 83 :=
  row_sound (x := 82) (y := 9) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify85 : goal 85 :=
  row_sound (x := 285769) (y := 30996) (zs := [378, 41, 13, 7, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify86 : goal 86 :=
  row_sound (x := 10405) (y := 1122) (zs := [72, 13, 6, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify87 : goal 87 :=
  row_sound (x := 28) (y := 3) (zs := [3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify89 : goal 89 :=
  row_sound (x := 500001) (y := 53000) (zs := [500, 50, 15, 7, 5, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify91 : goal 91 :=
  row_sound (x := 1574) (y := 165) (zs := [28, 7, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify93 : goal 93 :=
  row_sound (x := 12151) (y := 1260) (zs := [77, 14, 6, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify94 : goal 94 :=
  row_sound (x := 2143295) (y := 221064) (zs := [1035, 81, 22, 10, 6, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify95 : goal 95 :=
  row_sound (x := 39) (y := 4) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify97 : goal 97 :=
  row_sound (x := 62809633) (y := 6377352) (zs := [5604, 250, 52, 20, 11, 7, 5, 4, 3, 2, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify102 : goal 102 :=
  row_sound (x := 101) (y := 10) (zs := [7, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify105 : goal 105 :=
  row_sound (x := 41) (y := 4) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify106 : goal 106 :=
  row_sound (x := 32080051) (y := 3115890) (zs := [4005, 200, 44, 18, 10, 6, 4, 3, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify110 : goal 110 :=
  row_sound (x := 21) (y := 2) (zs := [3]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify111 : goal 111 :=
  row_sound (x := 295) (y := 28) (zs := [12, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify114 : goal 114 :=
  row_sound (x := 1025) (y := 96) (zs := [22, 6, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify115 : goal 115 :=
  row_sound (x := 1126) (y := 105) (zs := [23, 6, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify118 : goal 118 :=
  row_sound (x := 306917) (y := 28254) (zs := [391, 42, 14, 7, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify119 : goal 119 :=
  row_sound (x := 120) (y := 11) (zs := [7, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify122 : goal 122 :=
  row_sound (x := 243) (y := 22) (zs := [11, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify123 : goal 123 :=
  row_sound (x := 122) (y := 11) (zs := [7, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify129 : goal 129 :=
  row_sound (x := 16855) (y := 1484) (zs := [91, 16, 6, 4, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify130 : goal 130 :=
  row_sound (x := 6499) (y := 570) (zs := [57, 11, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify133 : goal 133 :=
  row_sound (x := 2588599) (y := 224460) (zs := [1137, 86, 23, 11, 6, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify134 : goal 134 :=
  row_sound (x := 145925) (y := 12606) (zs := [270, 33, 11, 6, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify138 : goal 138 :=
  row_sound (x := 47) (y := 4) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify141 : goal 141 :=
  row_sound (x := 95) (y := 8) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify142 : goal 142 :=
  row_sound (x := 143) (y := 12) (zs := [8, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify143 : goal 143 :=
  row_sound (x := 12) (y := 1) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify145 : goal 145 :=
  row_sound (x := 289) (y := 24) (zs := [12, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify146 : goal 146 :=
  row_sound (x := 145) (y := 12) (zs := [8, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify154 : goal 154 :=
  row_sound (x := 21295) (y := 1716) (zs := [103, 17, 7, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify155 : goal 155 :=
  row_sound (x := 249) (y := 20) (zs := [11, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify158 : goal 158 :=
  row_sound (x := 7743) (y := 616) (zs := [62, 12, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify159 : goal 159 :=
  row_sound (x := 1324) (y := 105) (zs := [25, 6, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify161 : goal 161 :=
  row_sound (x := 11775) (y := 928) (zs := [76, 14, 6, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify165 : goal 165 :=
  row_sound (x := 1079) (y := 84) (zs := [23, 6, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify166 : goal 166 :=
  row_sound (x := 1700902565) (y := 132015642) (zs := [29162, 751, 120, 40, 19, 11, 7, 5, 4, 3, 3, 2, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify170 : goal 170 :=
  row_sound (x := 339) (y := 26) (zs := [13, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify174 : goal 174 :=
  row_sound (x := 1451) (y := 110) (zs := [26, 7, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify177 : goal 177 :=
  row_sound (x := 62423) (y := 4692) (zs := [176, 24, 9, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify178 : goal 178 :=
  row_sound (x := 1601) (y := 120) (zs := [28, 7, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify182 : goal 182 :=
  row_sound (x := 27) (y := 2) (zs := [3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify183 : goal 183 :=
  row_sound (x := 487) (y := 36) (zs := [15, 5, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify185 : goal 185 :=
  row_sound (x := 9249) (y := 680) (zs := [68, 13, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify186 : goal 186 :=
  row_sound (x := 7501) (y := 550) (zs := [61, 12, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify187 : goal 187 :=
  row_sound (x := 1682) (y := 123) (zs := [29, 7, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify190 : goal 190 :=
  row_sound (x := 52021) (y := 3774) (zs := [161, 23, 9, 5, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify194 : goal 194 :=
  row_sound (x := 195) (y := 14) (zs := [9, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify195 : goal 195 :=
  row_sound (x := 14) (y := 1) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify201 : goal 201 :=
  row_sound (x := 515095) (y := 36332) (zs := [507, 50, 15, 8, 5, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify203 : goal 203 :=
  row_sound (x := 57) (y := 4) (zs := [5, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify205 : goal 205 :=
  row_sound (x := 39689) (y := 2772) (zs := [140, 21, 8, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify209 : goal 209 :=
  row_sound (x := 46551) (y := 3220) (zs := [152, 22, 8, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify210 : goal 210 :=
  row_sound (x := 29) (y := 2) (zs := [3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify213 : goal 213 :=
  row_sound (x := 194399) (y := 13320) (zs := [311, 36, 12, 6, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify215 : goal 215 :=
  row_sound (x := 44) (y := 3) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify217 : goal 217 :=
  row_sound (x := 3844063) (y := 260952) (zs := [1386, 98, 26, 11, 7, 4, 3, 2, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify219 : goal 219 :=
  row_sound (x := 74) (y := 5) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify221 : goal 221 :=
  row_sound (x := 1665) (y := 112) (zs := [28, 7, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify222 : goal 222 :=
  row_sound (x := 149) (y := 10) (zs := [8, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify230 : goal 230 :=
  row_sound (x := 91) (y := 6) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify231 : goal 231 :=
  row_sound (x := 76) (y := 5) (zs := [6, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify235 : goal 235 :=
  row_sound (x := 46) (y := 3) (zs := [4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify237 : goal 237 :=
  row_sound (x := 228151) (y := 14820) (zs := [337, 38, 13, 6, 4, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify238 : goal 238 :=
  row_sound (x := 11663) (y := 756) (zs := [76, 14, 6, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify246 : goal 246 :=
  row_sound (x := 88805) (y := 5662) (zs := [210, 28, 10, 5, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify247 : goal 247 :=
  row_sound (x := 85292) (y := 5427) (zs := [206, 27, 10, 5, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify249 : goal 249 :=
  row_sound (x := 8553815) (y := 542076) (zs := [2068, 128, 32, 14, 8, 5, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify253 : goal 253 :=
  row_sound (x := 3222617399) (y := 202604220) (zs := [40141, 930, 141, 45, 21, 12, 8, 6, 4, 3, 3, 2, 2, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify255 : goal 255 :=
  row_sound (x := 16) (y := 1) (zs := [2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify258 : goal 258 :=
  row_sound (x := 257) (y := 16) (zs := [11, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify259 : goal 259 :=
  row_sound (x := 847225) (y := 52644) (zs := [650, 59, 18, 8, 5, 3, 3, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify265 : goal 265 :=
  row_sound (x := 73738369) (y := 4529712) (zs := [6072, 264, 55, 21, 11, 7, 5, 4, 3, 2, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify266 : goal 266 :=
  row_sound (x := 685) (y := 42) (zs := [18, 5, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify267 : goal 267 :=
  row_sound (x := 2402) (y := 147) (zs := [34, 8, 4, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify273 : goal 273 :=
  row_sound (x := 727) (y := 44) (zs := [19, 5, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify282 : goal 282 :=
  row_sound (x := 2351) (y := 140) (zs := [34, 8, 4, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify285 : goal 285 :=
  row_sound (x := 2431) (y := 144) (zs := [34, 8, 4, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify286 : goal 286 :=
  row_sound (x := 561835) (y := 33222) (zs := [530, 51, 16, 8, 5, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify287 : goal 287 :=
  row_sound (x := 288) (y := 17) (zs := [12, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify290 : goal 290 :=
  row_sound (x := 579) (y := 34) (zs := [17, 5, 3, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify291 : goal 291 :=
  row_sound (x := 290) (y := 17) (zs := [12, 4, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify295 : goal 295 :=
  row_sound (x := 2024999) (y := 117900) (zs := [1006, 79, 22, 10, 6, 4, 3, 2, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem verify299 : goal 299 :=
  row_sound (x := 415) (y := 24) (zs := [14, 4, 2, 2]) (by decide +kernel)

set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ e ∈ targets, goal e :=
  (cons verify2 (cons verify3 (cons verify5 (cons verify6 (cons verify7 (cons verify10 (cons verify11 (cons verify13 (cons verify14 (cons verify15 (cons verify17 (cons verify19 (cons verify21 (cons verify22 (cons verify23 (cons verify26 (cons verify29 (cons verify30 (cons verify31 (cons verify33 (cons verify34 (cons verify35 (cons verify37 (cons verify38 (cons verify39 (cons verify41 (cons verify42 (cons verify43 (cons verify46 (cons verify47 (cons verify51 (cons verify53 (cons verify55 (cons verify57 (cons verify58 (cons verify59 (cons verify61 (cons verify62 (cons verify65 (cons verify66 (cons verify67 (cons verify69 (cons verify70 (cons verify71 (cons verify73 (cons verify74 (cons verify77 (cons verify78 (cons verify79 (cons verify82 (cons verify83 (cons verify85 (cons verify86 (cons verify87 (cons verify89 (cons verify91 (cons verify93 (cons verify94 (cons verify95 (cons verify97 (cons verify102 (cons verify105 (cons verify106 (cons verify110 (cons verify111 (cons verify114 (cons verify115 (cons verify118 (cons verify119 (cons verify122 (cons verify123 (cons verify129 (cons verify130 (cons verify133 (cons verify134 (cons verify138 (cons verify141 (cons verify142 (cons verify143 (cons verify145 (cons verify146 (cons verify154 (cons verify155 (cons verify158 (cons verify159 (cons verify161 (cons verify165 (cons verify166 (cons verify170 (cons verify174 (cons verify177 (cons verify178 (cons verify182 (cons verify183 (cons verify185 (cons verify186 (cons verify187 (cons verify190 (cons verify194 (cons verify195 (cons verify201 (cons verify203 (cons verify205 (cons verify209 (cons verify210 (cons verify213 (cons verify215 (cons verify217 (cons verify219 (cons verify221 (cons verify222 (cons verify230 (cons verify231 (cons verify235 (cons verify237 (cons verify238 (cons verify246 (cons verify247 (cons verify249 (cons verify253 (cons verify255 (cons verify258 (cons verify259 (cons verify265 (cons verify266 (cons verify267 (cons verify273 (cons verify282 (cons verify285 (cons verify286 (cons verify287 (cons verify290 (cons verify291 (cons verify295 (cons verify299 empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


private theorem finish {d : ℕ} (le : d ≤ 300) (hs : Squarefree d)
    (hp : ∀ p : ℕ, p.Prime → p ∣ d → p < 101)
    (useRows : ∀ e ∈ targets, goal e) : goal d := by
  intro u hu
  have hc : d ≤ 1 ∨ d ∈ targets ∨ excluded d = true := cover ⟨d, by omega⟩
  rcases hc with h|h|h
  · have hd := hu.d_pos
    have h1 : (d:ℤ) = 1 := by omega
    exact (hu.d_nonsquare ⟨1, by rw [h1, one_mul]⟩).elim
  · exact useRows d h u hu
  · exact (excluded_false hs hp h).elim

end FactorialPell


theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1
  intro d hle hs hp
  exact FactorialPell.finish hle hs hp FactorialPell.checked
