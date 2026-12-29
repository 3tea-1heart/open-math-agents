import OMAReductions.R_oeis_a203529_R1_H2_R1

/-!
# Complementary residue pairs in the first 300 nonprimes

Credit: @Aranduil
Source: https://oeis.org/A203529 (Clark Kimberling), statement by @JeremyDevs.
The split at 300 is due to @walterreade. The root note by @istamenkovic
on 2026-12-11 described counting earlier complementary residues numerically.

This proof works for every modulus q at least 3. It proves that a single
pass over a list checks all prefix inequalities. The digit in position a
of h in base 512 is the number of earlier terms congruent to a modulo q.
Appending x increases the pair count by the digit at the residue of -x.
No carry can occur since the list has only 300 entries.

Both the identification of the list and the finite scan for q < 300
are checked by kernel reduction. For q at least n the left side vanishes.
-/

open Finset OMA.S_oeis_a203529

private def nonprime203 (i : ℕ) : Prop := 0 < i ∧ ¬i.Prime

private instance dec203 : DecidablePred nonprime203 :=
  fun i => inferInstanceAs (Decidable (0 < i ∧ ¬i.Prime))

private def digit203 (h a : ℕ) : ℕ := h / 512 ^ a % 512

private def terms203 : List ℕ :=
  [1, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35,
   36, 38, 39, 40, 42, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64,
   65, 66, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92,
   93, 94, 95, 96, 98, 99, 100, 102, 104, 105, 106, 108, 110, 111, 112, 114, 115, 116, 117,
   118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130, 132, 133, 134, 135, 136, 138,
   140, 141, 142, 143, 144, 145, 146, 147, 148, 150, 152, 153, 154, 155, 156, 158, 159, 160,
   161, 162, 164, 165, 166, 168, 169, 170, 171, 172, 174, 175, 176, 177, 178, 180, 182, 183,
   184, 185, 186, 187, 188, 189, 190, 192, 194, 195, 196, 198, 200, 201, 202, 203, 204, 205,
   206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 224, 225,
   226, 228, 230, 231, 232, 234, 235, 236, 237, 238, 240, 242, 243, 244, 245, 246, 247, 248,
   249, 250, 252, 253, 254, 255, 256, 258, 259, 260, 261, 262, 264, 265, 266, 267, 268, 270,
   272, 273, 274, 275, 276, 278, 279, 280, 282, 284, 285, 286, 287, 288, 289, 290, 291, 292,
   294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 308, 309, 310, 312, 314,
   315, 316, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 332, 333, 334,
   335, 336, 338, 339, 340, 341, 342, 343, 344, 345, 346, 348, 350, 351, 352, 354, 355, 356,
   357, 358, 360, 361, 362, 363, 364, 365, 366, 368, 369, 370, 371, 372, 374]

private def scan203 (q : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | i::xs, n, h, s, t =>
    let a := i % q
    let ns := s + n / q
    let nt := t + digit203 h ((q - a) % q)
    decide (ns ≤ nt) && scan203 q xs (n+1) (h + 512^a) ns nt

private def cert203 (q : ℕ) : Bool := scan203 q terms203 0 0 0 0

private def batch203 (n : ℕ) : Bool :=
  ((List.range' 3 n).all cert203)

private lemma digit203_add (h a b : ℕ) (bound : digit203 h b + 1 < 512) :
    digit203 (h + 512^b) a = digit203 h a + if b = a then 1 else 0 := by
  unfold digit203 at *
  have up : (h + 512^b) / 512^b = h / 512^b + 1 := by
    simp [Nat.add_div_of_dvd_left (dvd_refl (512^b))]
  rcases lt_trichotomy b a with lt | eq | gt
  · rw [if_neg lt.ne, Nat.add_zero]
    have carry : (h + 512^b) / 512^(b+1) = h / 512^(b+1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, up,
        Nat.add_div_eq_of_add_mod_lt (by simpa using bound)]
      simp
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ a from lt)
    rw [hd, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, carry]
  · subst a
    rw [if_pos rfl, up, Nat.add_mod, Nat.mod_eq_of_lt (by decide : 1 < 512),
      Nat.mod_eq_of_lt bound]
  · rw [if_neg gt.ne', Nat.add_zero]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from gt)
    rw [hd, pow_add, pow_succ, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]

private lemma complement203 (x y q : ℕ) (hq : 0 < q) :
    q ∣ x+y ↔ x%q = (q-y%q)%q := by
  have hx := Nat.mod_lt x hq
  have hy := Nat.mod_lt y hq
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  by_cases z : y%q = 0
  · simp [z]
  rw [Nat.mod_eq_of_lt (show q-y%q < q by omega)]
  by_cases z' : x%q + y%q < q
  · rw [Nat.mod_eq_of_lt z']
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ x%q+y%q by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private def hist203 (q n h : ℕ) : Prop :=
  ∀ a : ℕ, digit203 h a = ∑ i ∈ Ico 1 (n+1), if c i % q = a then 1 else 0

private lemma hist203_succ {q n h : ℕ} (hh : hist203 q n h) (hn : n < 300) :
    hist203 q (n+1) (h + 512^(c (n+1) % q)) := by
  have bound (b : ℕ) : digit203 h b + 1 < 512 := by
    have le : digit203 h b ≤ n := by
      rw [hh]
      calc
        _ ≤ ∑ _i ∈ Ico 1 (n+1), (1:ℕ) := Finset.sum_le_sum fun i _ => by split <;> simp
        _ = n := by simp
    omega
  intro a
  rw [digit203_add _ _ _ (bound _), hh, Finset.sum_Ico_succ_top (show 1 ≤ n+1 by omega)]

private def seq203 (m : ℕ) : List ℕ :=
  (List.range m).filter fun i => decide (nonprime203 i)

private lemma seq203_spec (m : ℕ) :
    (seq203 m).length = Nat.count nonprime203 m ∧
    ∀ j (hj : j < (seq203 m).length), (seq203 m)[j] = c (j+1) := by
  induction m with
  | zero => simp [seq203]
  | succ m ih =>
    rw [Nat.count_succ]
    by_cases hm : nonprime203 m
    · have eq : seq203 (m+1) = seq203 m ++ [m] := by
        simp [seq203, List.range_succ, hm]
      rw [eq, if_pos hm]
      refine ⟨by simp [ih.1], ?_⟩
      intro j hj
      by_cases hj' : j < (seq203 m).length
      · rw [List.getElem_append_left hj']
        exact ih.2 j hj'
      · simp only [List.length_append, List.length_cons, List.length_nil] at hj
        have hje : j = (seq203 m).length := by omega
        subst j
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero, ih.1]
        unfold c
        rw [Nat.add_sub_cancel]
        exact (Nat.nth_count hm).symm
    · have eq : seq203 (m+1) = seq203 m := by
        simp [seq203, List.range_succ, hm]
      rw [eq, if_neg hm, Nat.add_zero]
      exact ih

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
private lemma seq203_data : seq203 375 = terms203 ∧ terms203.length = 300 := by
  decide +kernel

private def burden203 (q n : ℕ) : ℕ :=
  ∑ j ∈ range n, j / q

private noncomputable def pairs203 (q n : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ c i + c j then 1 else 0

private lemma pairs203_succ {q n h : ℕ} (hq : 0 < q) (hh : hist203 q n h) :
    pairs203 q (n+1) =
      pairs203 q n + digit203 h ((q - c (n+1)%q)%q) := by
  unfold pairs203
  rw [Finset.sum_Icc_succ_top (show 1 ≤ n+1 by omega), hh]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [complement203 (c i) (c (n+1)) q hq]

private lemma scan203_sound {q : ℕ} (hq : 0 < q) (xs : List ℕ)
    (n h : ℕ) (hh : hist203 q n h) (bound : n + xs.length ≤ 300)
    (seq : ∀ j (hj : j < xs.length), xs[j] = c (n+j+1))
    (ok : scan203 q xs n h (burden203 q n) (pairs203 q n) = true)
    (init : burden203 q n ≤ pairs203 q n) :
    ∀ k : ℕ, n ≤ k → k ≤ n + xs.length → burden203 q k ≤ pairs203 q k := by
  induction xs generalizing n h with
  | nil =>
    intro k hnk hk
    simp only [List.length_nil, Nat.add_zero] at hk
    exact (le_antisymm hnk hk) ▸ init
  | cons x xs ih =>
    intro k hnk hk
    by_cases ek : k = n
    · exact ek.symm ▸ init
    have ex : x = c (n+1) := seq 0 (Nat.zero_lt_succ _)
    subst x
    have seq' : ∀ j (hj : j < xs.length), xs[j] = c (n+1+j+1) := by
      intro j hj
      have hh' := seq (j+1) (by simpa using hj)
      simpa only [List.getElem_cons_succ, show n + (j+1) = n+1+j by omega] using hh'
    have hb : burden203 q (n+1) = burden203 q n + n/q := by
      exact Finset.sum_range_succ _ _
    simp only [scan203, Bool.and_eq_true, decide_eq_true_eq, ← hb,
      ← pairs203_succ hq hh] at ok
    rw [List.length_cons] at bound hk
    exact ih (n+1) _ (hist203_succ hh (by omega)) (by omega) seq' ok.2 ok.1 k
      (by omega) (by omega)

private theorem estimate203 (data : seq203 375 = terms203 ∧ terms203.length = 300)
    (cert : batch203 297 = true) (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (hn : n ≤ 300) :
    burden203 q n ≤ pairs203 q n := by
  by_cases large : n ≤ q
  · have zero : burden203 q n = 0 := by
      exact Finset.sum_eq_zero fun j hj => Nat.div_eq_of_lt ((mem_range.mp hj).trans_le large)
    exact zero ▸ Nat.zero_le _
  have mem : q ∈ List.range' 3 297 := by
    rw [List.mem_range']
    refine ⟨q-3, by omega, ?_⟩
    simp
    omega
  have ok : cert203 q = true := List.all_eq_true.mp cert q mem
  have seq := (seq203_spec 375).2
  rw [data.1] at seq
  have hh : hist203 q 0 0 := by simp [hist203, digit203]
  have init : burden203 q 0 ≤ pairs203 q 0 := by simp [burden203]
  have chk : scan203 q terms203 0 0 (burden203 q 0) (pairs203 q 0) = true := by
    simpa [burden203, pairs203] using (show scan203 q terms203 0 0 0 0 = true from ok)
  exact scan203_sound (by omega) terms203 0 0 hh (by rw [data.2])
    (fun j hj => by simpa only [Nat.zero_add] using seq j hj) chk init n (Nat.zero_le _)
    (by rw [data.2]; omega)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3000 in
private theorem checked203 : batch203 297 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a203529_R1_H2_R1.H1 := by
  intro n p r hn _ _ hp hr _
  have ge : 3 ≤ p^r := hp.trans (Nat.le_self_pow (by omega) _)
  exact estimate203 seq203_data checked203 (p^r) ge n hn
