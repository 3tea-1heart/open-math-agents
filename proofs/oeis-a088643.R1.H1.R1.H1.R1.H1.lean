import OMAReductions.R_oeis_a088643_R1_H1_R1_H1_R1
open Finset (Icc)

-- Step oeis-a088643.R1.H1.R1.H1.R1.H1
-- Credit: @sturdy4days
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a088643.R1.H2.R1.H1.R1.H1.lean

/-!
We verify the even rows through 302 for which twice the starting label
minus one is composite. This includes all 64 cases selected by H1 without
using its induction hypothesis. The OEIS entry A088643 reports prior
numerical checks on a larger interval.

The sibling proof linked above suggests intersecting available labels with
a shifted table of primes. Here we start with the single label n, use the
reduction's maximal-choice lemma at every step, and accept only when the
set of unused labels is empty.
-/

namespace PrimeRowCheck

open OMA.S_oeis_a088643 (next build row)
open OMA.R_oeis_a088643_R1_H1_R1 (next_eq_of_best)

private def primes : ℕ := 10406714049599392738196111719240953780304122914246723632014597423769630478259151911842972744756056589682367790073694646845742305937676347237159161941747095118439351241622629282097324

/-- Above 24, every composite through 604 shares a divisor with 24 factorial. -/
private theorem prime_bit (i : ℕ) (hi : i ≤ 604) :
    primes.testBit i = true ↔ i.Prime := by
  have cert : ∀ j : Fin 605, primes.testBit j.val = true ↔
      if j.val ≤ 24 then j.val.Prime else j.val.Coprime (Nat.factorial 24) := by
    decide +kernel
  have h := cert ⟨i, by omega⟩
  dsimp only at h
  rw [h]
  split_ifs with small
  · rfl
  · refine ⟨fun hc => Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩,
        fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    intro d hd hle hdvd
    have hs : i.sqrt < 25 := Nat.sqrt_lt.2 (by omega)
    have hfac : d ∣ Nat.factorial 24 := Nat.dvd_factorial (by omega) (by omega)
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hfac
    omega

private def walk (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun a _ => decide (a = 0))
    (fun _ prev a x =>
      let choices := a &&& (primes >>> x)
      if choices = 0 then decide (a = 0)
      else prev (a ^^^ (1 <<< choices.log2)) choices.log2) fuel

private theorem walk_succ (k a x : ℕ) :
    walk (k+1) a x =
      if (a &&& (primes >>> x)) = 0 then decide (a = 0)
      else let y := (a &&& (primes >>> x)).log2
           walk k (a ^^^ (1 <<< y)) y := by rfl

private def initial (n : ℕ) : ℕ := ((1 <<< n) - 1) ^^^ 1

private def Available (n a : ℕ) (r : List ℕ) : Prop :=
  ∀ i : ℕ, a.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r

private theorem finished {n a : ℕ} {r : List ℕ} (fuel : ℕ) (top : n ∈ r)
    (inside : ∀ i ∈ r, 1 ≤ i ∧ i ≤ n) (free : Available n a r) (ha : a = 0) :
    (build n fuel r).toFinset = Icc 1 n := by
  have used (i : ℕ) (pos : 1 ≤ i) (lt : i < n) : i ∈ r := by
    by_contra h
    have := (free i).2 ⟨pos, lt, h⟩
    simp [ha] at this
  have stop : next n r = none := by
    unfold next
    rw [List.head?_filter, List.find?_eq_none]
    intro i hi
    have lt := List.mem_range.1 (List.mem_reverse.1 hi)
    by_cases pos : 1 ≤ i
    · simp [used i pos lt]
    · simp [pos]
  have same : build n fuel r = r := by cases fuel <;> simp [build, stop]
  rw [same]
  ext i
  rw [List.mem_toFinset, Finset.mem_Icc]
  refine ⟨inside i, ?_⟩
  rintro ⟨pos, le⟩
  rcases le.eq_or_lt with rfl | lt
  · exact top
  · exact used i pos lt

private theorem sound {n : ℕ} (hn : n ≤ 302) (fuel a x : ℕ) (r : List ℕ)
    (hx : x ≤ n) (last : r.getLast! = x) (top : n ∈ r)
    (inside : ∀ i ∈ r, 1 ≤ i ∧ i ≤ n) (free : Available n a r)
    (ok : walk fuel a x = true) :
    (build n fuel r).toFinset = Icc 1 n := by
  induction fuel generalizing a x r with
  | zero =>
    change decide (a = 0) = true at ok
    exact finished 0 top inside free (of_decide_eq_true ok)
  | succ k ih =>
    let b := a &&& (primes >>> x)
    have good (i : ℕ) :
        b.testBit i = true ↔ 1 ≤ i ∧ i < n ∧ i ∉ r ∧ (i + r.getLast!).Prime := by
      unfold b
      rw [Nat.testBit_and, Bool.and_eq_true, free i, Nat.testBit_shiftRight, last]
      by_cases hi : i < n
      · rw [prime_bit (x + i) (by omega), Nat.add_comm x i]
        tauto
      · simp [hi]
    by_cases empty : b = 0
    · rw [walk_succ, if_pos empty] at ok
      exact finished (k + 1) top inside free (of_decide_eq_true ok)
    let y := b.log2
    obtain ⟨yp, yn, fresh, prime⟩ := (good y).1 (Nat.testBit_log2 empty)
    have step : next n r = some y := by
      apply next_eq_of_best yp yn fresh prime
      intro z hz zn zu zp
      have setBit := (good z).2 ⟨by omega, zn, zu, zp⟩
      have high : b < 2 ^ z := lt_of_not_ge (fun he => hz.not_ge ((Nat.le_log2 empty).2 he))
      rw [Nat.testBit_lt_two_pow high] at setBit
      contradiction
    rw [walk_succ, if_neg empty] at ok
    rw [build, step]
    refine ih (a ^^^ (1 <<< y)) y (r ++ [y]) yn.le (by simp) (by simp [top]) ?_ ?_ ok
    · intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with old | rfl
      · exact inside i old
      · exact ⟨yp, yn.le⟩
    · intro i
      rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases eq : y = i
      · subst i
        simp [free y, yp, yn, fresh]
      · simp [free i, eq, Ne.symm eq]

/-- Check eight even starting labels at a time to bound peak kernel memory. -/
private def checkBlock (j : ℕ) : Prop :=
  ∀ i : Fin 8, let n := 16 * j + 2 * i.val + 2
    n ≤ 302 → primes.testBit (2*n-1) = false → walk n (initial n) n = true

theorem ckd1 (ν0 : _) (h : checkBlock ν0 := by unfold checkBlock; decide +kernel) :
    checkBlock ν0 := h

private def done0 := ckd1 0
private def done1 := ckd1 1
private def done2 := ckd1 2
private def done3 := ckd1 3
private def done4 := ckd1 4
private def done5 := ckd1 5
private def done6 := ckd1 6
private def done7 := ckd1 7
private def done8 := ckd1 8
private def done9 := ckd1 9
private def done10 := ckd1 10
private def done11 := ckd1 11
private def done12 := ckd1 12
private def done13 := ckd1 13
private def done14 := ckd1 14
private def done15 := ckd1 15
private def done16 := ckd1 16
private def done17 := ckd1 17
private def done18 := ckd1 18

private theorem block (j : ℕ) (hj : j < 19) : checkBlock j := by
  interval_cases j
  exacts [done0, done1, done2, done3, done4, done5, done6, done7, done8, done9, done10, done11, done12, done13, done14, done15, done16, done17, done18]

theorem even_rows (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 302)
    (even : Even n) (comp : ¬ (2*n-1).Prime) :
    (row n).toFinset = Icc 1 n := by
  obtain ⟨u, eu⟩ := even
  have flag : primes.testBit (2*n-1) = false := by
    apply Bool.eq_false_iff.2
    exact fun h => comp ((prime_bit _ (by omega)).1 h)
  have ok := block ((u - 1) / 8) (by omega) ⟨(u - 1) % 8, by omega⟩
  dsimp only at ok
  rw [show 16 * ((u - 1) / 8) + 2 * ((u - 1) % 8) + 2 = n by omega] at ok
  refine sound hi n (initial n) n [n] le_rfl (by simp) (by simp)
    (by simp; omega) ?_ (ok hi flag)
  intro i
  rw [initial, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have bit : (1 : ℕ).testBit i = decide (0 = i) := by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i))
  rw [bit]
  by_cases he : i = 0
  · subst i
    simp [show 0 < n by omega]
  · simp [Ne.symm he]
    omega

end PrimeRowCheck

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R1_H1_R1.H1 := by
  intro m lo hi even comp _ _
  exact PrimeRowCheck.even_rows m lo hi even comp
