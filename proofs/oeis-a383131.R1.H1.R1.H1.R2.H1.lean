import OMAReductions.R_oeis_a383131_R1_H1_R1_H1_R2

-- Credit: @Rahpaka
-- Source: https://oeis.org/A383131
-- The pairing of odd steps with halvings and the block check build on
-- https://github.com/lefttosolve2/open-math-agents/pull/398088

/-!
A signed integer is represented by a sign bit (0 negative, 1 positive)
and a natural magnitude. One accelerated step takes one or two original
steps and flips the sign bit.

The checker works with an original magnitude a*t+b and current magnitude
c*t+d. It can discharge a whole progression by comparing the two slopes
and intercepts. Otherwise it splits t by parity, until a singleton remains.
For singletons a table speeds up evaluation. Its contents are checked
against the recurrence for both signs and every remainder.
-/

namespace Window383131

open OMA.S_oeis_a383131 (f)
open OMA.R_oeis_a383131_R1 (f_even f_odd)

def signed (s y : ℕ) : ℤ := if s = 0 then -(y : ℤ) else (y : ℤ)

def step (s y : ℕ) : ℕ :=
  if y % 2 == 0 then y / 2 else (3 * y + s) / 2

lemma signed_abs (s y : ℕ) : (signed s y).natAbs = y := by
  unfold signed
  split <;> simp

lemma accelerated {s : ℕ} (hs : s ≤ 1) (y : ℕ) :
    ∃ j : ℕ, f^[j] (signed s y) = signed (1 - s) (step s y) := by
  by_cases even : y % 2 = 0
  · refine ⟨1, ?_⟩
    change f _ = _
    rw [f_even (by unfold signed; split <;> omega)]
    simp only [step, even, beq_self_eq_true, ↓reduceIte]
    unfold signed
    split <;> split <;> omega
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, y = 2*t + 1 := ⟨y / 2, by omega⟩
    refine ⟨2, ?_⟩
    change f (f (signed s (2*t+1))) = _
    have par : signed s (2*t+1) % 2 = 1 := by
      unfold signed
      split <;> push_cast <;> omega
    rw [f_odd par, f_even (by rw [Int.add_emod, Int.mul_emod, par]; decide)]
    simp only [step, beq_iff_eq, if_neg even]
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · rw [show (3*(2*t+1)+0)/2 = 3*t+1 by omega]
      simp [signed]
      omega
    · rw [show (3*(2*t+1)+1)/2 = 3*t+2 by omega]
      simp [signed]
      omega

def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, y => y
  | k + 1, s, y => run k (1-s) (step s y)

lemma run_pair (k : ℕ) {s : ℕ} (hs : s ≤ 1) (y : ℕ) :
    ∃ j : ℕ, f^[j] (signed s y) = signed s (run (2*k) s y) := by
  induction k generalizing y with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := accelerated hs y
    obtain ⟨j, hj⟩ := accelerated (s := 1-s) (by omega) (step s y)
    obtain ⟨l, hl⟩ := ih (step (1-s) (step s y))
    refine ⟨l + (j+i), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hi, hj,
      show 1 - (1 - s) = s by omega, hl, Nat.mul_succ, run, run, show 1 - (1 - s) = s by omega]

def rate (v : ℕ) : ℕ := if v % 2 == 0 then 1 else 3

lemma step_add (s v t : ℕ) : step s (2*t + v) = rate v * t + step s v := by
  unfold step rate
  rw [show (2*t+v)%2 = v%2 by omega]
  split <;> omega

/-- After k steps the result is affine on each residue class modulo 2^k. -/
lemma affine (k s r : ℕ) :
    ∃ m : ℕ, ∀ t : ℕ, run k s (2^k*t + r) = m*t + run k s r := by
  induction k generalizing s r with
  | zero => exact ⟨1, fun t => by simp [run]⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih (1-s) (step s r)
    refine ⟨m * rate r, fun t => ?_⟩
    rw [run, run, pow_succ', Nat.mul_assoc, step_add, Nat.mul_left_comm (rate r),
      hm, Nat.mul_assoc]

/-- Each row stores the slope and intercept of eight steps in two 13-bit fields.
For each sign the 256 rows are packed in increasing order, low end first. -/
def row (s r : ℕ) : ℕ :=
  let tab := if s == 0 then
    0x2881400a2050028814003601a00d806803601a00d806803601a00d806803601a445a0a80a204d02881340a204d16c8ab8012008079838c1e60e316c8a880120080048020012008028812801200816c8a405b229007983680120080048020012008028811c01200816c89e05b227816c89d403601700d805c03601700d805c03601702881100a204416c89741e60c807983201e60c816c89500a204102881040a2041cd0d2040a204102881040a204107982fc0a204107982f01e60bc02880f80a203e02880f80a203e16c889c00600200d805003601407982cc03601400d805003601400d805003601407982b41e60ad16c880c1e60aa07982a81e60aa02880e000600202880e00a20380798290006002001800800600202880d400600207982781e609e16c875803601100d804403601100d804400600202880c80a203207982541e609207982481e609207982481e6092079823c1e608f02880bc0a202f02880bc0a202f16c8674012005004801401200516c8644012005004801401200516c861401200507982001e608000d803803600e00d803803600e02880a400600207981dc1e607707981dc0a202602880980a202602880980a202602880980a202616c85301e606e07981b81e606e07981ac03600b028808c0a20234458e8403600b00d802c03600b00d802c03600b4458dad11636b028808003600b00d802c03600b079817003600b07981641e60594458c680a201d02880740a201d02880740a201d079814c1e605307981400a201a02880680a201a079813403600800d80200360084458a4003600800d8020036008028805c03600816c83205b20c807981041e604107981041e604107980f801200202880500a201416c82b40120020048008012002004800801200202880440a201107980c85b209216c82485b209207980bc01200200d801403600516c82000120020048008012002079809801200216c81b85b206e079808c0a200b028802c0a200b028802c01200207980741e601d16c814c0a200802880200a200802880200a200816c81045b2041079805003600200d8008036002445824803600200d800803600244581b803600200d8008036002079802003600202880080a200202880080a200202880080a20020798008002000
  else
    0x7983c40a204f028813c0a204f028813c0a204f028813c03601907983ac03601900d8064036019445a07403601900d80640360194459fe403601900d8064036019079837c5b229816c8a600a204902881240a204902881240a204916c8a181e60d6079835801200702881180a204602881180a204607983405b226b16c89ac0120070798334012007004801c01200716c896403601600d805801200707983105b224716c891c5b224707983040a20400288100012007004801c012007004801c01200716c88b00a203d02880f401200707982d41e60b207982c81e60b207982c85b221116c884403601302880e803601300d804c03601344597ec03601300d804c03601307982980a203702880dc0a2037079828c1e60a007982800a203402880d00a203402880d00a203444595c41e609a0798268036010079825c03601000d804003601002880c5116520445948003601000d804003601000d804003601044593a80a202e02880b803601007982201e608507982141e608516c86340a202b02880ac0a202b02880ac0a202b02880ac0a202b07981f01e607c07981f000600102880a003600d00d803403600d00d80341e607307981cc01200416c8550012004004801001200416c8520012004004801001200416c84f00a202202880880a202202880881e606407981901e606107981841e606107981841e606107981780a201f028807c00600100d802803600a00d802803600a16c840c1e6055079815400600102880700060010018004006001079813c0a2019028806400600102880641e604907981241e604916c83581e6046079811803600700d801c03600700d801c036007079810003600700d801c00600116c82c80a2013028804c0a2013028804c1e603707980dc0a201007980d00a201002880400a2010cd094800a201002880400a201016c82141e602b07980ac1e602b16c81f00a200d028803403600400d801003600400d801003600416c81905b206116c81840120010288028012001004800401200107980645b204916c8124012001028801c012001004800401200116c80dc1e6010079804001200116c80ac0a200402880100a2004445818403600100d800403600100d800403600100d800403600102880040a20010288004002000
  (tab >>> (26 * r)) % 67108864

def jump (s y : ℕ) : ℕ :=
  let w := row s (y % 256)
  w / 8192 * (y / 256) + w % 8192

set_option maxHeartbeats 0 in
private theorem table :
    ∀ s : Fin 2, ∀ r : Fin 256,
      row s r % 8192 = run 8 s r ∧
      row s r / 8192 + row s r % 8192 = run 8 s (256 + r.val) := by
  decide +kernel

lemma jump_eq {s : ℕ} (hs : s ≤ 1) (y : ℕ) : jump s y = run 8 s y := by
  let r := y % 256
  obtain ⟨m, hm⟩ := affine 8 s r
  obtain ⟨h0, h1⟩ := table ⟨s, by omega⟩ ⟨r, Nat.mod_lt _ (by decide)⟩
  change row s r % 8192 = run 8 s r at h0
  change row s r / 8192 + row s r % 8192 = run 8 s (256 + r) at h1
  have slope := hm 1
  rw [Nat.mul_one, Nat.mul_one] at slope
  change run 8 s (256+r) = m + run 8 s r at slope
  have hm' : row s r / 8192 = m := by omega
  change row s r / 8192 * (y / 256) + row s r % 8192 = run 8 s y
  rw [hm', h0, ← hm, show 2^8 * (y / 256) + r = y by unfold r; omega]

def finish (k : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => false)
    (fun _ prev x s y =>
      if y < x then true else prev x s (jump s y)) k

def tree (lim k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ _ _ => false)
    (fun _ prev a b c d s =>
      if b ≥ lim then true
      else if c ≤ a && d < b then true
      else if a + b ≥ lim then finish 70 b s d
      else
        let child := fun u v => prev (a+a) u (if v%2 == 0 then c else 3*c) (step s v) (1-s)
        child b d && child (a+b) (c+d)) k

def verify (lo hi : ℕ) : Bool :=
  tree hi 24 2 lo 3 (step 0 lo) 1 && tree hi 24 2 lo 3 (step 1 lo) 0

/-- Carry a strict decrease back over any verified prefix of the orbit. -/
lemma pull {x : ℕ} {u v : ℤ} (h : ∃ i : ℕ, f^[i] u = v)
    (hv : ∃ j : ℕ, (f^[j] v).natAbs < x) :
    ∃ j : ℕ, (f^[j] u).natAbs < x := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := hv
  exact ⟨j+i, by rw [Function.iterate_add_apply, hi]; exact hj⟩

lemma finish_sound {k x s y : ℕ} (hs : s ≤ 1) (ok : finish k x s y = true) :
    ∃ j : ℕ, (f^[j] (signed s y)).natAbs < x := by
  induction k generalizing y with
  | zero => contradiction
  | succ k ih =>
    change (if y < x then true else finish k x s (jump s y)) = true at ok
    split at ok
    · exact ⟨0, by simpa only [Function.iterate_zero_apply, signed_abs]⟩
    · rw [jump_eq hs] at ok
      exact pull (run_pair 4 hs y) (ih ok)

/-- Splitting the parameter into even and odd values gives the two
children. The sign alternates and the new slope depends only on the
current intercept modulo two. -/
lemma tree_sound {lim k a b c d s : ℕ} (hs : s ≤ 1)
    (ok : tree lim k a b c d s = true) (t : ℕ) (small : a*t+b < lim) :
    ∃ j : ℕ, (f^[j] (signed s (c*t+d))).natAbs < a*t+b := by
  induction k generalizing a b c d s t with
  | zero => contradiction
  | succ k ih =>
    change (if b ≥ lim then true
      else if c ≤ a && d < b then true
      else if a + b ≥ lim then finish 70 b s d
      else
        let child := fun u v => tree lim k (a+a) u (if v%2 == 0 then c else 3*c)
          (step s v) (1-s)
        child b d && child (a+b) (c+d)) = true at ok
    split at ok
    · omega
    split at ok
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨0, by rw [Function.iterate_zero_apply, signed_abs]
                   exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t h.1) h.2⟩
    split at ok
    · have zero : t = 0 := by
        by_contra ne
        have hl := Nat.mul_le_mul_left a (show 1 ≤ t by omega)
        rw [Nat.mul_one] at hl
        omega
      subst t
      simpa only [Nat.mul_zero, Nat.zero_add] using finish_sound hs ok
    · have lift (u v z : ℕ)
          (pass : tree lim k (a+a) u (if v%2 == 0 then c else 3*c)
            (step s v) (1-s) = true)
          (start : a*t+b = (a+a)*z + u) (cur : c*t+d = 2*(c*z) + v) :
          ∃ j : ℕ, (f^[j] (signed s (c*t+d))).natAbs < a*t+b := by
        apply pull (accelerated hs _)
        rw [cur, step_add, start]
        have slope : rate v * (c*z) = (if v%2 == 0 then c else 3*c)*z := by
          unfold rate
          split <;> ring
        rw [slope]
        exact ih (by omega) pass z (start ▸ small)
      have pair := Bool.and_eq_true_iff.mp ok
      rcases (show ∃ z : ℕ, t = 2*z ∨ t = 2*z+1 from ⟨t/2, by omega⟩) with ⟨z, h | h⟩
      · exact lift b d z pair.1 (by rw [h]; ring) (by rw [h]; ring)
      · exact lift (a+b) (c+d) z pair.2 (by rw [h]; ring) (by rw [h]; ring)

lemma verify_sound {lo hi : ℕ} (odd : lo % 2 = 1) (ok : verify lo hi = true)
    (x : ℤ) (hx : x % 2 = 1) (left : lo ≤ x.natAbs) (right : x.natAbs < hi) :
    ∃ j : ℕ, (f^[j] x).natAbs < x.natAbs := by
  obtain ⟨t, eq⟩ : ∃ t : ℕ, x.natAbs = 2*t+lo := ⟨(x.natAbs-lo)/2, by omega⟩
  obtain ⟨s, hs, ex⟩ : ∃ s : ℕ, s ≤ 1 ∧ x = signed s x.natAbs := by
    by_cases h : x < 0
    · exact ⟨0, by decide, by change x = -(x.natAbs : ℤ); omega⟩
    · exact ⟨1, by decide, by change x = (x.natAbs : ℤ); omega⟩
  have pair := Bool.and_eq_true_iff.mp ok
  have pass : tree hi 24 2 lo 3 (step s lo) (1-s) = true := by
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · exact pair.1
    · exact pair.2
  rw [ex, signed_abs, eq]
  apply pull (accelerated hs _)
  rw [step_add, show rate lo = 3 by simp [rate, odd]]
  exact tree_sound (by omega) pass t (by omega)

-- Each block covers both signs of every odd magnitude in
-- [10000+50900*i, 10000+50900*(i+1)). Split the kernel checks to bound memory.
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem blocks : ∀ i : ℕ, i < 100 →
    verify (10001 + 50900*i) (60900 + 50900*i) = true
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
  | 5, _ => by decide +kernel
  | 6, _ => by decide +kernel
  | 7, _ => by decide +kernel
  | 8, _ => by decide +kernel
  | 9, _ => by decide +kernel
  | 10, _ => by decide +kernel
  | 11, _ => by decide +kernel
  | 12, _ => by decide +kernel
  | 13, _ => by decide +kernel
  | 14, _ => by decide +kernel
  | 15, _ => by decide +kernel
  | 16, _ => by decide +kernel
  | 17, _ => by decide +kernel
  | 18, _ => by decide +kernel
  | 19, _ => by decide +kernel
  | 20, _ => by decide +kernel
  | 21, _ => by decide +kernel
  | 22, _ => by decide +kernel
  | 23, _ => by decide +kernel
  | 24, _ => by decide +kernel
  | 25, _ => by decide +kernel
  | 26, _ => by decide +kernel
  | 27, _ => by decide +kernel
  | 28, _ => by decide +kernel
  | 29, _ => by decide +kernel
  | 30, _ => by decide +kernel
  | 31, _ => by decide +kernel
  | 32, _ => by decide +kernel
  | 33, _ => by decide +kernel
  | 34, _ => by decide +kernel
  | 35, _ => by decide +kernel
  | 36, _ => by decide +kernel
  | 37, _ => by decide +kernel
  | 38, _ => by decide +kernel
  | 39, _ => by decide +kernel
  | 40, _ => by decide +kernel
  | 41, _ => by decide +kernel
  | 42, _ => by decide +kernel
  | 43, _ => by decide +kernel
  | 44, _ => by decide +kernel
  | 45, _ => by decide +kernel
  | 46, _ => by decide +kernel
  | 47, _ => by decide +kernel
  | 48, _ => by decide +kernel
  | 49, _ => by decide +kernel
  | 50, _ => by decide +kernel
  | 51, _ => by decide +kernel
  | 52, _ => by decide +kernel
  | 53, _ => by decide +kernel
  | 54, _ => by decide +kernel
  | 55, _ => by decide +kernel
  | 56, _ => by decide +kernel
  | 57, _ => by decide +kernel
  | 58, _ => by decide +kernel
  | 59, _ => by decide +kernel
  | 60, _ => by decide +kernel
  | 61, _ => by decide +kernel
  | 62, _ => by decide +kernel
  | 63, _ => by decide +kernel
  | 64, _ => by decide +kernel
  | 65, _ => by decide +kernel
  | 66, _ => by decide +kernel
  | 67, _ => by decide +kernel
  | 68, _ => by decide +kernel
  | 69, _ => by decide +kernel
  | 70, _ => by decide +kernel
  | 71, _ => by decide +kernel
  | 72, _ => by decide +kernel
  | 73, _ => by decide +kernel
  | 74, _ => by decide +kernel
  | 75, _ => by decide +kernel
  | 76, _ => by decide +kernel
  | 77, _ => by decide +kernel
  | 78, _ => by decide +kernel
  | 79, _ => by decide +kernel
  | 80, _ => by decide +kernel
  | 81, _ => by decide +kernel
  | 82, _ => by decide +kernel
  | 83, _ => by decide +kernel
  | 84, _ => by decide +kernel
  | 85, _ => by decide +kernel
  | 86, _ => by decide +kernel
  | 87, _ => by decide +kernel
  | 88, _ => by decide +kernel
  | 89, _ => by decide +kernel
  | 90, _ => by decide +kernel
  | 91, _ => by decide +kernel
  | 92, _ => by decide +kernel
  | 93, _ => by decide +kernel
  | 94, _ => by decide +kernel
  | 95, _ => by decide +kernel
  | 96, _ => by decide +kernel
  | 97, _ => by decide +kernel
  | 98, _ => by decide +kernel
  | 99, _ => by decide +kernel
  | i+100, h => by omega

end Window383131

theorem OMA.solution : OMA.R_oeis_a383131_R1_H1_R1_H1_R2.H1 := by
  intro x odd lo hi
  let i := (x.natAbs - 10000) / 50900
  have bound : i < 100 := by unfold i; omega
  exact Window383131.verify_sound (by omega) (Window383131.blocks i bound)
    x odd (by unfold i; omega) (by unfold i; omega)
