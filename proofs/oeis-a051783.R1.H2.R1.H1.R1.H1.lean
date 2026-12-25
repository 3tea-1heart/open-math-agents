import OMAReductions.R_oeis_a051783_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
In this residue class through 390 the congruence holds exactly three times.
Use repeated squaring both in the sieve and in the recursive Lucas tests.
PARI/GP suggested factorizations and generators; each prime and each
order comparison is checked here, with no primality oracle.
-/
namespace ExponentSieve
open OMA.S_oeis_a051783

-- Repeated squaring with a fuel bound on the bit length of the exponent.
private def fast (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, e =>
    if e = 0 then 1 else
      let y := fast p a d (e/2)
      (y*y*(if e%2 = 0 then 1 else a)) % p

private theorem fast_spec (p a d e : ℕ) (h : e < 2^d) :
    (fast p a d e : ZMod p) = (a : ZMod p)^e := by
  induction d generalizing e with
  | zero =>
    rw [show e = 0 by simpa using h, fast, pow_zero, Nat.cast_one]
  | succ d ih =>
    rw [pow_succ] at h
    rw [fast]
    split
    · subst e
      simp
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ (by omega), ← sq, ← pow_mul]
      split
      · rw [Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]
      · rw [← pow_succ, show e / 2 * 2 + 1 = e by omega]

private theorem same {p a d e : ℕ} (h : e < 2^d) :
    (a : ZMod p)^e = 1 ↔ fast p a d e % p = 1 % p := by
  rw [← fast_spec p a d e h, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  rfl

private def orderTest (p a d : ℕ) (fs : List ℕ) : Bool :=
  decide (p < 2^d ∧ fs.prod = p-1 ∧ fast p a d (p-1) % p = 1 % p) &&
  fs.all fun q => decide (fast p a d ((p-1)/q) % p ≠ 1 % p)

private def AllPrime : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ AllPrime qs

private theorem lucas {p a d : ℕ} {fs : List ℕ}
    (check : orderTest p a d fs = true) (hp : AllPrime fs) : p.Prime := by
  simp only [orderTest, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨hd, eq, ha⟩, all⟩ := check
  refine lucas_primality p (a : ZMod p) ((same (d := d) (by omega)).mpr ha) ?_
  intro q hq dvd
  rw [← eq] at dvd
  have mem : q ∈ fs := by
    clear all eq
    induction fs with
    | nil => exact (hq.not_dvd_one dvd).elim
    | cons x xs ih =>
      rw [List.prod_cons] at dvd
      change x.Prime ∧ AllPrime xs at hp
      rcases hp with ⟨h,h'⟩
      rcases hq.dvd_mul.mp dvd with t|t
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq h).mp t))
      · exact List.mem_cons.mpr (.inr (ih h' t))
  have w := List.all_eq_true.mp all q mem
  exact fun h => (of_decide_eq_true w) ((same (d := d) (by have := Nat.div_le_self (p-1) q; omega)).mp h)

private theorem nil : AllPrime [] := True.intro

private theorem put {x : ℕ} {l : List ℕ} (hx : x.Prime) (hl : AllPrime l) :
    AllPrime (x :: l) := And.intro hx hl

set_option maxRecDepth 12000 in
private theorem node0 : Nat.Prime 10427 :=
  lucas (a := 2) (d := 14) (fs := [2, 13, 401]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 13) (put (by decide : Nat.Prime 401) nil)))

set_option maxRecDepth 12000 in
private theorem node1 : Nat.Prime 83417 :=
  lucas (a := 3) (d := 17) (fs := [2, 2, 2, 10427]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put node0 nil))))

set_option maxRecDepth 12000 in
private theorem node2 : Nat.Prime 26436515641 :=
  lucas (a := 11) (d := 35) (fs := [2, 2, 2, 3, 5, 19, 139, 83417]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 19) (put (by decide : Nat.Prime 139) (put node1 nil))))))))

set_option maxRecDepth 12000 in
private theorem node3 : Nat.Prime 503 :=
  lucas (a := 5) (d := 9) (fs := [2, 251]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 251) nil))

set_option maxRecDepth 12000 in
private theorem node4 : Nat.Prime 3019 :=
  lucas (a := 2) (d := 12) (fs := [2, 3, 503]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put node3 nil)))

set_option maxRecDepth 12000 in
private theorem node5 : Nat.Prime 29221 :=
  lucas (a := 2) (d := 15) (fs := [2, 2, 3, 5, 487]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 487) nil)))))

set_option maxRecDepth 12000 in
private theorem node6 : Nat.Prime 611361763 :=
  lucas (a := 2) (d := 30) (fs := [2, 3, 11, 317, 29221]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 11) (put (by decide : Nat.Prime 317) (put node5 nil)))))

set_option maxRecDepth 12000 in
private theorem node7 : Nat.Prime 3668170579 :=
  lucas (a := 2) (d := 32) (fs := [2, 3, 611361763]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put node6 nil)))

set_option maxRecDepth 12000 in
private theorem node8 : Nat.Prime 9214444494449 :=
  lucas (a := 3) (d := 44) (fs := [2, 2, 2, 2, 157, 3668170579]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 157) (put node7 nil))))))

set_option maxRecDepth 12000 in
private theorem node9 : Nat.Prime 1113626506203380968993 :=
  lucas (a := 10) (d := 70) (fs := [2, 2, 2, 2, 2, 3, 3, 139, 3019, 9214444494449]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 139) (put node4 (put node8 nil))))))))))

set_option maxRecDepth 12000 in
private theorem node10 : Nat.Prime 1424809 :=
  lucas (a := 17) (d := 21) (fs := [2, 2, 2, 3, 3, 7, 11, 257]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 7) (put (by decide : Nat.Prime 11) (put (by decide : Nat.Prime 257) nil))))))))

set_option maxRecDepth 12000 in
private theorem node11 : Nat.Prime 374753 :=
  lucas (a := 3) (d := 19) (fs := [2, 2, 2, 2, 2, 7, 7, 239]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 7) (put (by decide : Nat.Prime 7) (put (by decide : Nat.Prime 239) nil))))))))

set_option maxRecDepth 12000 in
private theorem node12 : Nat.Prime 5143849184917 :=
  lucas (a := 5) (d := 43) (fs := [2, 2, 3, 3, 13, 139, 211, 374753]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 13) (put (by decide : Nat.Prime 139) (put (by decide : Nat.Prime 211) (put node11 nil))))))))

set_option maxRecDepth 12000 in
private theorem node13 : Nat.Prime 1069920630462737 :=
  lucas (a := 5) (d := 50) (fs := [2, 2, 2, 2, 13, 5143849184917]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 13) (put node12 nil))))))

set_option maxRecDepth 12000 in
private theorem node14 : Nat.Prime 802440472847052751 :=
  lucas (a := 15) (d := 60) (fs := [2, 3, 5, 5, 5, 1069920630462737]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 5) (put node13 nil))))))

set_option maxRecDepth 12000 in
private theorem node15 : Nat.Prime 17735794220172313692220944999595159 :=
  lucas (a := 11) (d := 114) (fs := [2, 3, 3, 3, 31, 139, 163, 409, 1424809, 802440472847052751]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 31) (put (by decide : Nat.Prime 139) (put (by decide : Nat.Prime 163) (put (by decide : Nat.Prime 409) (put node10 (put node14 nil))))))))))

set_option maxRecDepth 12000 in
private theorem node16 : Nat.Prime 2088595827392656793085408064780643444068898148936888424953199350269 :=
  lucas (a := 2) (d := 221) (fs := [2, 2, 26436515641, 1113626506203380968993, 17735794220172313692220944999595159]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put node2 (put node9 (put node15 nil)))))

set_option maxRecDepth 12000 in
private theorem node17 : Nat.Prime 16921 :=
  lucas (a := 17) (d := 15) (fs := [2, 2, 2, 3, 3, 5, 47]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 47) nil)))))))

set_option maxRecDepth 12000 in
private theorem node18 : Nat.Prime 256057 :=
  lucas (a := 11) (d := 18) (fs := [2, 2, 2, 3, 47, 227]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 47) (put (by decide : Nat.Prime 227) nil))))))

set_option maxRecDepth 12000 in
private theorem node19 : Nat.Prime 21341 :=
  lucas (a := 2) (d := 15) (fs := [2, 2, 5, 11, 97]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 11) (put (by decide : Nat.Prime 97) nil)))))

set_option maxRecDepth 12000 in
private theorem node20 : Nat.Prime 1534179947851 :=
  lucas (a := 10) (d := 41) (fs := [2, 3, 3, 3, 5, 5, 11, 47, 103, 21341]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 11) (put (by decide : Nat.Prime 47) (put (by decide : Nat.Prime 103) (put node19 nil))))))))))

set_option maxRecDepth 12000 in
private theorem node21 : Nat.Prime 2543 :=
  lucas (a := 5) (d := 12) (fs := [2, 31, 41]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 31) (put (by decide : Nat.Prime 41) nil)))

set_option maxRecDepth 12000 in
private theorem node22 : Nat.Prime 5197 :=
  lucas (a := 7) (d := 13) (fs := [2, 2, 3, 433]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 433) nil))))

set_option maxRecDepth 12000 in
private theorem node23 : Nat.Prime 717838945155421 :=
  lucas (a := 7) (d := 50) (fs := [2, 2, 3, 5, 11, 17, 47, 103, 2543, 5197]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 11) (put (by decide : Nat.Prime 17) (put (by decide : Nat.Prime 47) (put (by decide : Nat.Prime 103) (put node21 (put node22 nil))))))))))

set_option maxRecDepth 12000 in
private theorem node24 : Nat.Prime 521 :=
  lucas (a := 3) (d := 10) (fs := [2, 2, 2, 5, 13]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 13) nil)))))

set_option maxRecDepth 12000 in
private theorem node25 : Nat.Prime 1381 :=
  lucas (a := 2) (d := 11) (fs := [2, 2, 3, 5, 23]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 23) nil)))))

set_option maxRecDepth 12000 in
private theorem node26 : Nat.Prime 111717377 :=
  lucas (a := 3) (d := 27) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 79, 1381]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 79) (put node25 nil))))))))))))

set_option maxRecDepth 12000 in
private theorem node27 : Nat.Prime 1641374046359401 :=
  lucas (a := 11) (d := 51) (fs := [2, 2, 2, 3, 5, 5, 47, 521, 111717377]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 47) (put node24 (put node26 nil)))))))))

set_option maxRecDepth 12000 in
private theorem node28 : Nat.Prime 14153 :=
  lucas (a := 3) (d := 14) (fs := [2, 2, 2, 29, 61]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 29) (put (by decide : Nat.Prime 61) nil)))))

set_option maxRecDepth 12000 in
private theorem node29 : Nat.Prime 10513 :=
  lucas (a := 7) (d := 14) (fs := [2, 2, 2, 2, 3, 3, 73]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 73) nil)))))))

set_option maxRecDepth 12000 in
private theorem node30 : Nat.Prime 10723261 :=
  lucas (a := 2) (d := 24) (fs := [2, 2, 3, 5, 17, 10513]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 17) (put node29 nil))))))

set_option maxRecDepth 12000 in
private theorem node31 : Nat.Prime 7061686540772491 :=
  lucas (a := 11) (d := 53) (fs := [2, 3, 3, 5, 11, 47, 14153, 10723261]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 11) (put (by decide : Nat.Prime 47) (put node28 (put node30 nil))))))))

set_option maxRecDepth 12000 in
private theorem node32 : Nat.Prime 577 :=
  lucas (a := 5) (d := 10) (fs := [2, 2, 2, 2, 2, 2, 3, 3]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) nil))))))))

set_option maxRecDepth 12000 in
private theorem node33 : Nat.Prime 17208449 :=
  lucas (a := 3) (d := 25) (fs := [2, 2, 2, 2, 2, 2, 2, 233, 577]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 233) (put node32 nil)))))))))

set_option maxRecDepth 12000 in
private theorem node34 : Nat.Prime 2917 :=
  lucas (a := 5) (d := 12) (fs := [2, 2, 3, 3, 3, 3, 3, 3]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) nil))))))))

set_option maxRecDepth 12000 in
private theorem node35 : Nat.Prime 245029 :=
  lucas (a := 2) (d := 18) (fs := [2, 2, 3, 7, 2917]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 7) (put node34 nil)))))

set_option maxRecDepth 12000 in
private theorem node36 : Nat.Prime 2450291 :=
  lucas (a := 2) (d := 22) (fs := [2, 5, 245029]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 5) (put node35 nil)))

set_option maxRecDepth 12000 in
private theorem node37 : Nat.Prime 102912223 :=
  lucas (a := 13) (d := 27) (fs := [2, 3, 7, 2450291]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 7) (put node36 nil))))

set_option maxRecDepth 12000 in
private theorem node38 : Nat.Prime 1029122231 :=
  lucas (a := 7) (d := 30) (fs := [2, 5, 102912223]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 5) (put node37 nil)))

set_option maxRecDepth 12000 in
private theorem node39 : Nat.Prime 563 :=
  lucas (a := 2) (d := 10) (fs := [2, 281]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 281) nil))

set_option maxRecDepth 12000 in
private theorem node40 : Nat.Prime 883 :=
  lucas (a := 2) (d := 10) (fs := [2, 3, 3, 7, 7]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 7) (put (by decide : Nat.Prime 7) nil)))))

set_option maxRecDepth 12000 in
private theorem node41 : Nat.Prime 19427 :=
  lucas (a := 2) (d := 15) (fs := [2, 11, 883]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 11) (put node40 nil)))

set_option maxRecDepth 12000 in
private theorem node42 : Nat.Prime 699373 :=
  lucas (a := 2) (d := 20) (fs := [2, 2, 3, 3, 19427]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 3) (put node41 nil)))))

set_option maxRecDepth 12000 in
private theorem node43 : Nat.Prime 279862498427 :=
  lucas (a := 2) (d := 39) (fs := [2, 7, 101, 283, 699373]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 7) (put (by decide : Nat.Prime 101) (put (by decide : Nat.Prime 283) (put node42 nil)))))

set_option maxRecDepth 12000 in
private theorem node44 : Nat.Prime 464179380166025347 :=
  lucas (a := 2) (d := 59) (fs := [2, 3, 491, 563, 279862498427]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 491) (put node39 (put node43 nil)))))

set_option maxRecDepth 12000 in
private theorem node45 : Nat.Prime 984743307245363285977763833773659863079671 :=
  lucas (a := 13) (d := 140) (fs := [2, 3, 5, 7, 47, 53, 229, 17208449, 1029122231, 464179380166025347]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 3) (put (by decide : Nat.Prime 5) (put (by decide : Nat.Prime 7) (put (by decide : Nat.Prime 47) (put (by decide : Nat.Prime 53) (put (by decide : Nat.Prime 229) (put node33 (put node38 (put node44 nil))))))))))

set_option maxRecDepth 12000 in
private theorem node46 : Nat.Prime 13289078263368535010350719491824534628404827374597126975388693711018284879396957772210874852435860862184279107709 :=
  lucas (a := 2) (d := 373) (fs := [2, 2, 61, 16921, 256057, 1534179947851, 717838945155421, 1641374046359401, 7061686540772491, 984743307245363285977763833773659863079671]) (by decide +kernel)
    (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 2) (put (by decide : Nat.Prime 61) (put node17 (put node18 (put node20 (put node23 (put node27 (put node31 (put node45 nil))))))))))

private def qualifies (k : ℕ) : Bool :=
  decide (n k < 2^640 ∧
    (fast (n k) 2 640 ((n k - 1)/2) % n k = (n k - 1) % n k ↔ k = 1 ∨ k = 139 ∨ k = 235))

set_option maxRecDepth 12000 in
private theorem test0 : (List.range' 0 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test1 : (List.range' 5 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test2 : (List.range' 10 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test3 : (List.range' 15 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test4 : (List.range' 20 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test5 : (List.range' 25 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test6 : (List.range' 30 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test7 : (List.range' 35 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test8 : (List.range' 40 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test9 : (List.range' 45 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test10 : (List.range' 50 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test11 : (List.range' 55 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
private theorem test12 : (List.range' 60 5).all (fun i => qualifies (6*i+1)) = true := by
  decide +kernel

private theorem sieve {k : ℕ} (hk : k ≤ 390) (hm : k % 6 = 1) :
    2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] ↔ k = 1 ∨ k = 139 ∨ k = 235 := by
  have yes : qualifies k = true := by
    have g : ∀ i < 65, qualifies (6*i+1) = true := by
      intro i hi
      have h : i / 5 ≤ 12 := by omega
      generalize hu : i / 5 = u at *
      interval_cases u
      · exact List.all_eq_true.mp test0 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test1 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test2 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test3 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test4 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test5 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test6 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test7 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test8 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test9 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test10 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test11 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)
      · exact List.all_eq_true.mp test12 i (List.mem_range'.mpr ⟨i % 5, by omega, by omega⟩)

    simpa only [show 6*(k/6)+1 = k by omega] using g (k/6) (by omega)
  unfold qualifies at yes
  obtain ⟨h,l⟩ := of_decide_eq_true yes
  have lt : (n k - 1)/2 < 2^640 := by omega
  have r : fast (n k) 2 640 ((n k - 1)/2) ≡ 2 ^ ((n k - 1)/2) [MOD n k] := by
    rw [← ZMod.natCast_eq_natCast_iff, fast_spec _ _ _ _ lt, Nat.cast_pow]
  unfold Nat.ModEq at r ⊢
  rw [← r]
  exact l

private theorem verified {k : ℕ} (hk : k ≤ 390) (hm : k % 6 = 1)
    (h : 2 ^ ((n k - 1)/2) ≡ n k - 1 [MOD n k]) : (n k).Prime := by
  rcases (sieve hk hm).mp h with rfl|rfl|rfl
  · exact (by decide : Nat.Prime 5)
  · exact node16
  · exact node46

end ExponentSieve

theorem OMA.solution : OMA.R_oeis_a051783_R1_H2_R1_H1_R1.H1 := by
  intro k hk hm h
  exact ExponentSieve.verified (by omega) hm h
