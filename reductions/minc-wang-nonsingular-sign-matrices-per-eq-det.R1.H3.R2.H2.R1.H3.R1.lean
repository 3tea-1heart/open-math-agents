import OMAReductions.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Pi

-- Reduction minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H2.R1.H3.R1 of step minc-wang-nonsingular-sign-matrices-per-eq-det.R1.H3.R2.H2.R1.H3
-- Credit: @flash631

/-!
# Wang matrices from two freely chosen determinant factors

Write k = m+1, so the order is 2k+1. A core of order 2k has k pairs
of columns but only m pairs of rows. The simultaneous exchange of all
pairs fixes two rows and reverses the determinant of the core. It kills
the off-corner terms of the permanent after bordering. The bordered
determinant is 2^(2m+1) times the product of two determinants of sizes
m+1 and m+2. The first row of one factor and last column of the other
can be varied independently without changing the permanent.

H1 concerns just one determinant. Zero entries in its first row are
open positions. Its cofactor magnitudes at those positions, in units
of e, obey a no-gap condition. Induction on the largest weight gives
every subset sum from zero through the total. This is the signed
version, allowing repeated weights, zeros and prescribed entries.

H2 is a sufficient arithmetic construction. Only matrices of sizes
k and k+1 have to be specified. The sum z is bilinear in two rows.
For fixed paired entries one can tabulate its coefficients once,
independently of the two borders. The equation locates the required
factor at det N + t, and H1 realizes the offset t. With all signs
in the first row prescribed one can just take t = 0 and e = 1.
If none are prescribed the criterion uses an entire interval. The
argument below proves sufficiency and does not assume that all
solutions arise in this way.

Finite data for testing H2 follow. They come from exact integer
calculations, checked by summing over column signs and independently
over row signs. They are outside the Lean proof. Read each group of
letters as one row of paired entries of Q and N in that order. The
letters A, B, C, D give (1,0), (-1,0), (0,1), (0,-1) respectively.
Q has row a, then the m paired rows, then row b. Append the displayed
column. N has its displayed first row, then the m paired rows. The
completed row shows one possible choice for H1. The common value
given is z / 2^(2k). In particular the first three required orders
are accessible with this specialization.

Order 39, per = det = 7547028207387751219200
Q row a   +++++++++++++++++++
Q row b   ++----+-------+---+
Q column  +---+++++++-+--+--+-
N row     ++-0--+0++--+++++++
completed ++-+--++++--+++++++
e = 594, t = -594
det Q = -3385650, det N + t = -16219
DDCBADCDCAAAAAACCCC CAACAADDAAAABBBCCCC DBBABCADCAAAAAACCCC
DBCDDBDACAAABBBCCCC BAACBBCDCAAAAAACCCC AACABCBABAAABBBCCCC
DBAABABCDAAAAAACCCC DDBBDAADAAAABBBCCCC DCADCCADBAAAAAACCCC
AAAAAACCCCBDBAADCDC AAABBBCCCCBCACACABC AAAAAACCCDADDADBBDB
AAABBBCCCBDDADDCBCD AAAAAACCCACCCCBDBBD AAABBBCCCADACDCACDC
AAAAAACCCABDACDDAAC AAABBBCCCDACCACBABD AAAAAACCCCCBBAADAAC

Order 47, per = det = -160124755137759791263252480
Q row a   +---+-++-----+-+--++--+
Q row b   --++-+++-+--------+-+-+
Q column  ---+--+++-++-+++-+---+++
N row     -+----+-+--++++++0--++-
completed -+----+-+--++++++---++-
e = 256443, t = 256443
det Q = 42164444, det N + t = -107935
BDDCDCDCDABAAAAAAAADDDD BBACBAAABBBAAAAAAAADDDD CDDCADABDDAAAAAAAAACCCC
BABDCADCDACAAAABBBBDDDD CBCCABBACCCBBBBAAAADDDD CCBACBBDCBCAAAAAAAADDDD
ADBDBBCCACBAAAAAAAADDDD BBDDCBCDDCABBBBAAAADDDD BDADCCDBCBCBBBBBBBBDDDD
BABDCACAABCAAAAAAAADDDD ADDDDDADBBCAAAABBBBDDDD BBBBBBDDDDDAAADCBABADDB
BBBBBBDDDDDBCDACAAABCAA BBBAAADDDDDDDBBDADDADCC AAAAAADDDDDCCCBCDACBCCD
AAAAAACCCCCBDABADBBBABC AAAAAADDDDDBDAADDCDABAD BBBBBBCCCCCBADBCCDCCACC
BBBAAADDDDDAADCABABBBDB AAABBBCCCCCCDCCCDBAAADB BBBAAADDDDDDDBDBDCACABB
BBBAAACCCCCBBBAABDDDCCC

Order 47, per = det = 7011189140758428598853959680
Q row a   --+--+-++-+-+-+--++-+++
Q row b   ---++++++-+-+----+----+
Q column  --+--+----+--------+-+++
N row     0-+--0-0-++-+-++-++++-+
completed --+------++-+-++-++++-+
e = 528, t = -2112
det Q = -124088720, det N + t = -1605867
DACCCCDBDABAAAAAAAACCCC BDCBDDCACADAAAAAAAACCCC ADCBDBBCCCDAAAAAAAADDDD
DBBDDACBBADBBBBAAAACCCC BBAABCDCDABBBBBBBBBCCCC CDBAACBAAABBBBBAAAACCCC
CADDCBDBBADBBBBAAAACCCC ABDCABADCCDBBBBBBBBDDDD DDABCCAABCAAAAAAAAADDDD
DDAABBBBBAABBBBBBBBCCCC ABBBCCABABBBBBBAAAADDDD BBBBBBCCCCCABBDCBDADCAA
BBBBBBCCCCCBCDDABDCBDBD BBBAAADDDDDAACACCDACCAC AAABBBDDDDDAAADBCCCCCAB
BBBAAADDDDDCCDBDBDCCBDA AAAAAADDDDDCDDBBDBCADBC BBBBBBDDDDDBDBCADAAACCD
AAABBBCCCCCCCCBDDDADADA AAAAAADDDDDDABBABCADAAA AAAAAACCCCCDCCADCBCCBDB
BBBBBBDDDDDBCAACBBCDBAA

Order 55, per = det = 257804381386311535209594948157440
Q row a   ---+-+--------+++-++----+++
Q row b   +--++---+-+++-+--++---+++-+
Q column  --++----+++++---+--+++--++++
N row     +++++-++--++---++-+++-+-0++
completed +++++-++--++---++-+++-+-+++
e = 24003397, t = -24003397
det Q = 919569748, det N + t = 31125465
BDCDCDBCBDBBDAAAAAAAADDDDDD DBCBBCDBBADCABBBBBBBBCCCCCC DDBBABABAADCDAAAAAAAACCCCCC
DDCDACBCADCBCAAAAAAAACCCCCC BBBACDCBACADCAAAAAAAACCCCCC AACCCDDCDBAADBBBBAAAACCCCCC
BDABDADDDBCBCBBBBBBBBDDDDDD CCDABBCCDCDAAAAAABBBBCCCCCC AADADBCCCBBDDBBBBAAAACCCCCC
CAABCCBDCBCAAAAAAAAAACCCCCC BDDBCAACDACDDBBBBBBBBCCCCCC ABDBBBBAACDBDBBBBBBBBDDDDDD
CCCDBDCADBCBDAAAABBBBCCCCCC BBBBBBBBCCCCCCCAAACBDCBDBDA BBBBAAAADDDDDDCDAADDBCACCCB
BBBBAAAADDDDDCCACCBCBCCACBD AAAABBBBDDDDDBDCCBDCBBBBACB BBBBBBBBDDDDDADABDBDBDCAAAB
BBBBBBBBCCCCCDCCCDACBAAABDC AAAAAAAACCCCCAAADBDDABBCBCB AAAABBBBDDDDDDABDDACDDBDBAD
BBBBAAAACCCCCACBCBBACADCBCD BBBBAAAADDDDDDCADBDDCBDAADC AAAABBBBCCCCCCABDCCAABCCDDA
BBBBBBBBCCCCCABDBDABBBABBBB AAAAAAAADDDDDDBCBDBDDDABCCC
-/

/-!
Divisibility for the two integers used in the signed minor sums.
The permanent bound is a known result of A. R. Kräuter and N. Seifter,
On some questions concerning permanents of (1, −1)-matrices,
Israel J. Math. 45 (1983), 53–62, doi:10.1007/BF02760670.
Here one induction works simultaneously for both functions, including
order zero. Start from the all-ones matrix. Changing one row adds twice
an integer combination of first-order minors.
-/

namespace WangRows

open Finset
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

-- The same factorial lemma also occurs in the proof of mo-354276.
-- Credit: @xor2k
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/proofs/mo-354276.lean#L20-L33 (via LTS Wiki)
lemma even_product (n : ℕ) : 2^n * n.factorial ∣ (2*n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨(2*n+1)*a, ?_⟩
    rw [show 2*n.succ = (2*n).succ.succ by omega, Nat.factorial_succ,
      Nat.factorial_succ (2*n), ha, Nat.factorial_succ n, pow_succ]
    ring

lemma factorial_part (n s : ℕ) (h : n+1 < 2^(s+1)) :
    2^(n-s) ∣ n.factorial := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    let m := n/2
    have lt : m < n := by dsimp [m]; omega
    by_cases e : n = 2*m
    · have hd := ih m lt s (by omega)
      have h₁ : n-s ≤ m+(m-s) := by omega
      refine dvd_trans (pow_dvd_pow (2 : ℕ) h₁) ?_
      rw [pow_add, e]
      exact dvd_trans (mul_dvd_mul_left _ hd) (even_product m)
    have e' : n = (2*m).succ := by dsimp [m] at e ⊢; omega
    cases s with
    | zero => simp at h; omega
    | succ s =>
      rw [pow_succ] at h
      have hd := ih m lt s (by omega)
      have h₁ : n-s.succ ≤ m+(m-s) := by omega
      refine dvd_trans (pow_dvd_pow (2 : ℕ) h₁) ?_
      rw [pow_add, e', Nat.factorial_succ]
      exact dvd_mul_of_dvd_right (dvd_trans (mul_dvd_mul_left _ hd) (even_product m)) _

lemma term_step {n s : ℕ} {b c : ℤ}
    (hb : 2 ∣ b) (hc : (2 : ℤ)^(n-s) ∣ c) :
    (2 : ℤ)^(n+1-s) ∣ b * c := by
  refine dvd_trans (pow_dvd_pow (2 : ℤ) (show n+1-s ≤ n-s+1 by omega)) ?_
  rw [pow_succ']
  exact mul_dvd_mul hb hc

lemma first_row {n s : ℕ}
    (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (he : ∀ i : Fin n, ∀ j, A i.succ j = B i.succ j)
    (hs : ∀ j, 2 ∣ A 0 j - B 0 j)
    (hh : ∀ j : Fin (n+1), (2 : ℤ)^(n-s) ∣ (A.submatrix Fin.succ j.succAbove).permanent ∧
                          (2 : ℤ)^(n-s) ∣ (A.submatrix Fin.succ j.succAbove).det) :
    (2 : ℤ)^(n+1-s) ∣ A.permanent - B.permanent ∧
    (2 : ℤ)^(n+1-s) ∣ A.det - B.det := by
  have e (j : Fin (n+1)) : B.submatrix Fin.succ j.succAbove =
      A.submatrix Fin.succ j.succAbove := by
    ext i l
    exact (he i _).symm
  constructor
  · rw [permanent_row_zero A, permanent_row_zero B, ← sum_sub_distrib]
    apply dvd_sum
    intro j _
    rw [e j, ← sub_mul]
    exact term_step (hs j) (hh j).1
  · rw [Matrix.det_succ_row_zero A, Matrix.det_succ_row_zero B, ← sum_sub_distrib]
    apply dvd_sum
    intro j _
    rw [e j, ← sub_mul, ← mul_sub, mul_assoc]
    exact dvd_mul_of_dvd_right (term_step (hs j) (hh j).2) _

lemma uniform {n s : ℕ} (hn : n+1 < 2^(s+1))
    (A : Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j, A i j = 1) :
    (2 : ℤ)^(n-s) ∣ A.permanent ∧ (2 : ℤ)^(n-s) ∣ A.det := by
  have e : A.permanent = n.factorial := by
    simp [Matrix.permanent, h, Fintype.card_perm]
  refine ⟨by rw [e]; exact_mod_cast factorial_part n s hn, ?_⟩
  by_cases le : n ≤ s
  · simp [Nat.sub_eq_zero_of_le le]
  have hn₁ : 1 < n := by
    by_contra! ht
    have es : s = 0 := by omega
    rw [es] at hn
    norm_num at hn
    omega
  have e₁ : A.det = 0 := by
    apply Matrix.det_zero_of_row_eq (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, hn₁⟩)
    · intro x
      have y := congrArg Fin.val x
      change 0 = 1 at y
      omega
    · funext j
      rw [h, h]
  rw [e₁]
  exact dvd_zero _

lemma sign_divisibility {n s : ℕ} (hn : n+1 < 2^(s+1))
    (A : Matrix (Fin n) (Fin n) ℤ) (ha : ∀ i j, A i j = 1 ∨ A i j = -1) :
    (2 : ℤ)^(n-s) ∣ A.permanent ∧ (2 : ℤ)^(n-s) ∣ A.det := by
  induction n with
  | zero => simp
  | succ n ih =>
    suffices h : ∀ t : Finset (Fin (n+1)), ∀ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
        (∀ i j, B i j = 1 ∨ B i j = -1) → (∀ i ∉ t, ∀ j, B i j = 1) →
        (2 : ℤ)^(n+1-s) ∣ B.permanent ∧ (2 : ℤ)^(n+1-s) ∣ B.det from
      h univ A ha (by simp)
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro B _ he
      exact uniform hn B (fun i => he i (notMem_empty _))
    | @insert i t _ recu =>
      intro B hb he
      let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
        Matrix.of (fun k j => if k = i then 1 else B k j)
      have hc (k j) : C k j = 1 ∨ C k j = -1 := by
        by_cases h : k = i
        · simp [C, h]
        · simpa only [C, Matrix.of_apply, if_neg h] using hb k j
      have hc' (k) (hk : k ∉ t) (j) : C k j = 1 := by
        by_cases h : k = i
        · simp [C, h]
        · simpa only [C, Matrix.of_apply, if_neg h] using
            he k (by simp [h, hk]) j
      obtain ⟨pc, dc⟩ := recu C hc hc'
      let e : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 i
      let B' := Matrix.reindex e.symm e.symm B
      let C' := Matrix.reindex e.symm e.symm C
      have he₀ : e 0 = i := Equiv.swap_apply_left _ _
      have he₁ (u : Fin n) (j) : B' u.succ j = C' u.succ j := by
        have hn' : e u.succ ≠ i := by
          rw [← he₀]
          exact fun k => Fin.succ_ne_zero u (e.injective k)
        change B (e u.succ) (e j) = C (e u.succ) (e j)
        simp only [C, Matrix.of_apply, if_neg hn']
      have he₂ (j) : 2 ∣ B' 0 j - C' 0 j := by
        change 2 ∣ B (e 0) (e j) - C (e 0) (e j)
        rw [he₀]
        rcases hb i (e j) with h|h <;> norm_num [C, h]
      have hh := first_row (s := s) B' C' he₁ he₂ (fun j =>
        ih (by omega) (B'.submatrix Fin.succ j.succAbove)
          (fun u v => hb (e u.succ) (e (j.succAbove v))))
      simp only [B', C', reindex_per, Matrix.det_reindex_self] at hh
      exact ⟨(dvd_sub_left pc).mp hh.1, (dvd_sub_left dc).mp hh.2⟩

lemma common_factor {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (ha : ∀ i j, A i j = 1 ∨ A i j = -1) :
    (2 : ℤ)^(n - Nat.log 2 (n+1)) ∣ A.permanent ∧
    (2 : ℤ)^(n - Nat.log 2 (n+1)) ∣ A.det :=
  sign_divisibility (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)) A ha

end WangRows

namespace WangFixed

open Finset
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1

/-- Recover the signed partition in the second branch, including exact
integer division on both kinds of submatrices. -/
lemma partition_of_matrix {r : ℕ} (A : Matrix (Fin (r+2)) (Fin (r+2)) ℤ)
    (ha : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hp : A.permanent = A.det) (hd : A.det ≠ 0) :
    ∃ B : Matrix (Fin r) (Fin (r+2)) ℤ, (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      ∃ v : Fin (r+2) → ℤ, (∀ i, v i = 1 ∨ v i = -1) ∧
      let C := fun (i : Fin (r+2)) (j : Fin (r+1)) =>
        B.submatrix id (i.succAbove ∘ j.succAbove)
      let q := (2 : ℤ)^(r+1 - Nat.log 2 (r+2))
      let f := fun i : Fin (r+2) =>
        (∑ j : Fin (r+1), v (i.succAbove j) *
          ((C i j).permanent - (-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
      let g := fun i : Fin (r+2) =>
        (∑ j : Fin (r+1), v (i.succAbove j) *
          ((-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
      ∃ w : ℕ, ∃ S : Finset (Fin (r+2)),
        (∑ i, |f i|) < (2 : ℤ)^w ∧
        (2 : ℤ)^w ∣ (∑ i, f i) - 2 * ∑ i ∈ S, f i ∧
        (∑ i, g i) ≠ 2 * ∑ i ∈ S, g i := by
  let B : Matrix (Fin r) (Fin (r+2)) ℤ := Matrix.of fun i j => A i.succ.succ j
  let v := A (Fin.succ 0)
  let u := A 0
  let S := univ.filter (fun i => u i = -1)
  refine ⟨B, fun i j => ha i.succ.succ j, v, ha _, ?_⟩
  let C := fun (i : Fin (r+2)) (j : Fin (r+1)) =>
    B.submatrix id (i.succAbove ∘ j.succAbove)
  let q := (2 : ℤ)^(r+1 - Nat.log 2 (r+2))
  let f := fun i : Fin (r+2) =>
    (∑ j : Fin (r+1), v (i.succAbove j) *
      ((C i j).permanent - (-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
  let g := fun i : Fin (r+2) =>
    (∑ j : Fin (r+1), v (i.succAbove j) *
      ((-1 : ℤ)^(i.val+j.val) * (C i j).det)) / q
  have ha₀ (j) : A 0 j = u j := rfl
  let L := fun i : Fin (r+2) => A.submatrix Fin.succ i.succAbove
  have hz (i : Fin (r+2)) :
      q * f i = (L i).permanent - (-1 : ℤ)^i.val * (L i).det ∧
      q * g i = (-1 : ℤ)^i.val * (L i).det := by
    have hup : q ∣ (L i).permanent ∧ q ∣ (L i).det :=
      WangRows.common_factor (L i) (fun a b => ha a.succ (i.succAbove b))
    have hdv : q ∣ (-1 : ℤ)^i.val * (L i).det := dvd_mul_of_dvd_right hup.2 _
    have hsums :
        (L i).permanent = ∑ j, v (i.succAbove j) * (C i j).permanent ∧
        (-1 : ℤ)^i.val * (L i).det =
          ∑ j, v (i.succAbove j) * ((-1 : ℤ)^(i.val+j.val) * (C i j).det) :=
      columns B v A (fun _ => rfl) (fun _ _ => rfl) i
    constructor
    · have e : f i = ((L i).permanent - (-1 : ℤ)^i.val * (L i).det) / q := by
        rw [hsums.1, hsums.2]
        simp only [f, mul_sub, sum_sub_distrib]
      rw [e, Int.mul_ediv_cancel' (dvd_sub hup.1 hdv)]
    · have e : g i = ((-1 : ℤ)^i.val * (L i).det) / q := by
        rw [hsums.2]
      rw [e, Int.mul_ediv_cancel' hdv]
  have d : A.det = q * ∑ i, u i * g i := by
    rw [Matrix.det_succ_row_zero, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ha₀, mul_left_comm q, (hz i).2]
    change _ * (L i).det = _
    ring
  have e : A.permanent - A.det = q * ∑ i, u i * f i := by
    rw [OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2.permanent_row_zero,
      Matrix.det_succ_row_zero, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ha₀, mul_left_comm q, (hz i).1]
    change u i * (L i).permanent - _ * (L i).det = _
    ring
  have hs (i) : (if i ∈ S then (-1 : ℤ) else 1) = u i := by
    have h : u i = 1 ∨ u i = -1 := ha 0 i
    rcases h with h|h <;> norm_num [S, h]
  have ht : ∑ i, u i * f i = 0 := by
    apply Or.resolve_left (mul_eq_zero.mp (e.symm.trans (sub_eq_zero.mpr hp)))
    exact pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0)
  let w := (∑ i, |f i|).toNat
  refine ⟨w, S, ?_, ?_, ?_⟩
  · have h : w < 2 ^ w := Nat.lt_two_pow_self
    have h' : (w : ℤ) < 2 ^ w := by exact_mod_cast h
    exact lt_of_le_of_lt (Int.self_le_toNat _) h'
  · change (2 : ℤ)^w ∣ (∑ i, f i) - 2 * ∑ i ∈ S, f i
    rw [← signed_total]
    simp only [hs, ht, dvd_zero]
  · change (∑ i, g i) ≠ 2 * ∑ i ∈ S, g i
    intro eq
    have z := (signed_total S g).trans (sub_eq_zero.mpr eq)
    simp only [hs] at z
    apply hd
    rw [d, z, mul_zero]

end WangFixed

namespace WangFixed

open Finset
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2
open OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1

/-- Independent permutations fix the core and reverse only the last row
away from its corner. Only that corner contributes. -/
lemma corner {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℤ) (B : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℤ)
    (p q : Equiv.Perm ι)
    (hb : ∀ i j, B (.inl i) (.inl j) = W i j)
    (hc : B (.inr ()) (.inr ()) = 1)
    (hw : ∀ i j, W (p i) (q j) = W i j)
    (hx : ∀ i, B (.inl (p i)) (.inr ()) = B (.inl i) (.inr ()))
    (hy : ∀ j, B (.inr ()) (.inl (q j)) = -B (.inr ()) (.inl j)) :
    B.permanent = W.permanent := by
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let f : (ι ⊕ Unit) ≃ Fin (n+1) :=
    { toFun := Sum.elim (fun i => (e i).succ) (fun _ => 0)
      invFun := Fin.cases (.inr ()) (fun i => .inl (e.symm i))
      left_inv := by rintro (i | ⟨⟩) <;> simp
      right_inv := by intro i; refine Fin.cases rfl (fun j => ?_) i; simp }
  let P := Equiv.sumCongr p (Equiv.refl Unit)
  let Q := Equiv.sumCongr q (Equiv.refl Unit)
  let C := (B.submatrix P id).submatrix id Q
  let S := Matrix.reindex f f B
  let T := Matrix.reindex f f C
  have h₁ : S.permanent = B.permanent := reindex_per f B
  have h₂ : T.permanent = B.permanent :=
    (reindex_per f C).trans ((Matrix.permanent_permute_rows Q _).trans
      (Matrix.permanent_permute_cols P _))
  have g₀ : f.symm 0 = .inr () := rfl
  have g₁ (i : Fin n) : f.symm i.succ = .inl (e.symm i) := by
    simp [f]
  have hs (i j) : S i j = B (f.symm i) (f.symm j) := rfl
  have ht (i j) : T i j = B (P (f.symm i)) (Q (f.symm j)) := rfl
  have h₀ : S 0 0 = 1 ∧ T 0 0 = 1 := ⟨hc,hc⟩
  have hw' (i j : Fin n) : S i.succ j.succ = W (e.symm i) (e.symm j) := by
    rw [hs, g₁, g₁, hb]
  have hz (j : Fin n) : T 0 j.succ = -S 0 j.succ := by
    rw [ht, hs, g₀, g₁]
    exact hy _
  have he (i : Fin n) (j) : T i.succ j = S i.succ j := by
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [ht, hs, g₁, g₀]
      exact hx _
    · rw [ht, g₁, g₁, hw']
      exact (hb (p (e.symm i)) (q (e.symm k))).trans (hw _ _)
  have hm (j : Fin (n+1)) : T.submatrix Fin.succ j.succAbove =
      S.submatrix Fin.succ j.succAbove := by ext i a; exact he i _
  have hd : S.submatrix Fin.succ (0 : Fin (n+1)).succAbove =
      Matrix.reindex e e W := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.zero_succAbove]
    exact hw' i j
  rw [permanent_row_zero, Fin.sum_univ_succ] at h₁ h₂
  simp only [hm, hd, h₀.1, h₀.2, reindex_per, one_mul, hz, neg_mul, sum_neg_distrib] at h₁ h₂
  linarith only [h₁,h₂]

/-- A block row addition and a block column subtraction. -/
lemma shear {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ)
    (J K : Matrix κ ι ℤ) (h : K * (A - B * J) + (C - D * J) = 0) :
    (Matrix.fromBlocks A B C D).det = (A - B * J).det * (K * B + D).det := by
  let L := Matrix.fromBlocks (1 : Matrix ι ι ℤ) 0 K (1 : Matrix κ κ ℤ)
  let R := Matrix.fromBlocks (1 : Matrix ι ι ℤ) 0 (-J) (1 : Matrix κ κ ℤ)
  have hL : L.det = 1 := by simp [L]
  have hR : R.det = 1 := by simp [R]
  have e : L * (Matrix.fromBlocks A B C D * R) =
      Matrix.fromBlocks (A - B * J) B 0 (K * B + D) := by
    simp only [L, R, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, ← sub_eq_add_neg, h]
  have t := congrArg Matrix.det e
  rwa [Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    Matrix.det_fromBlocks_zero₂₁] at t

/-- Form the column differences first, then take the sums of the paired
rows. There are m+1 differences and m sums. -/
lemma paired_det {m : ℕ}
    (A N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (B : Matrix (Fin (m+1)) (Fin (m+1) ⊕ Unit) ℤ)
    (C : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1)) ℤ)
    (D Q : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Unit) ℤ)
    (hA : ∀ i j, A i j - B i (.inl j) = 2 * N i j)
    (hC : ∀ i j, C (.inl i) j - D (.inl i) (.inl j) =
      if i = 0 then 0 else -(2 * N i j))
    (hb : ∀ j, C (.inr ()) j = D (.inr ()) (.inl j))
    (hD : ∀ i j, (if i = 0 then 0 else B i j) + D (.inl i) j =
        (if i = 0 then 1 else 2) * Q (.inl i) j)
    (hd : ∀ j, D (.inr ()) j = Q (.inr ()) j) :
    (Matrix.fromBlocks A B C D).det = 2 ^ (2*m+1) * N.det * Q.det := by
  let J : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1)) ℤ :=
    Matrix.of (Sum.elim (fun i j => if i = j then 1 else 0) (fun _ _ => 0))
  let K : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1)) ℤ :=
    Matrix.of (Sum.elim (fun i j => if i = 0 then 0 else if i = j then 1 else 0)
                        (fun _ _ => 0))
  let d : Fin (m+1) ⊕ Unit → ℤ := Sum.elim (fun i => if i = 0 then 1 else 2) (fun _ => 1)
  have hj {α : Type} (M : Matrix α (Fin (m+1) ⊕ Unit) ℤ) (i j) :
      (M * J) i j = M i (.inl j) := by
    simp [Matrix.mul_apply, J, Fintype.sum_sum_type]
  have hk {α : Type} (M : Matrix (Fin (m+1)) α ℤ) (i j) :
      (K * M) (.inl i) j = if i = 0 then 0 else M i j := by
    by_cases h : i = 0 <;> simp [Matrix.mul_apply, K, h]
  have hl {α : Type} (M : Matrix (Fin (m+1)) α ℤ) (j) : (K * M) (.inr ()) j = 0 := by
    simp [Matrix.mul_apply, K]
  have e : A - B * J = (2 : ℤ) • N := by
    ext i j
    rw [Matrix.sub_apply, hj, hA]
    rfl
  have z : K * (A - B * J) + (C - D * J) = 0 := by
    ext i j
    rw [Matrix.add_apply, Matrix.sub_apply, hj, Matrix.zero_apply]
    rcases i with i|⟨⟩
    · rw [hk, Matrix.sub_apply, hj, hA, hC]
      split <;> simp
    · rw [hl, hb]; ring
  have f : K * B + D = Matrix.diagonal d * Q := by
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul]
    rcases i with i|⟨⟩
    · rw [hk]; exact hD i j
    · rw [hl, zero_add, hd]; exact (one_mul _).symm
  have g : (Matrix.diagonal d).det = 2 ^ m := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fin.prod_univ_succ]
    simp [d]
  rw [shear A B C D J K z, e, f, Matrix.det_mul, g, Matrix.det_smul, Fintype.card_fin,
    show 2*m+1 = m+1+m by omega, pow_add]
  ring

/-- There are two exceptional rows and m pairs of rows.
The last column and the first row of the two smaller matrices can
be signed independently, leaving the large permanent unchanged. -/
lemma fixed_rows {m : ℕ}
    (W : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) ℤ)
    (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (Q : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Unit) ℤ)
    (hs : ∀ i j, W i j = 1 ∨ W i j = -1)
    (hy : ∀ j, N 0 j = 1 ∨ N 0 j = -1)
    (hx : ∀ i, Q i (.inr ()) = 1 ∨ Q i (.inr ()) = -1)
    (ha : ∀ j, W (.inr 0) (.inl j) = Q (.inl 0) (.inl j) ∧
               W (.inr 0) (.inr j) = Q (.inl 0) (.inl j))
    (hb : ∀ j, W (.inl 0) (.inl j) = Q (.inr ()) (.inl j) ∧
               W (.inl 0) (.inr j) = Q (.inr ()) (.inl j))
    (hw : ∀ i j, i ≠ 0 →
       W (.inl i) (.inl j) = Q (.inl i) (.inl j) + N i j ∧
       W (.inl i) (.inr j) = Q (.inl i) (.inl j) - N i j ∧
       W (.inr i) (.inl j) = Q (.inl i) (.inl j) - N i j ∧
       W (.inr i) (.inr j) = Q (.inl i) (.inl j) + N i j) :
    ∃ M : Matrix (Fin (m+1) ⊕ Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Fin (m+1) ⊕ Unit) ℤ,
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧ M.permanent = W.permanent ∧
      M.det = 2 ^ (2*m+1) * N.det * Q.det := by
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ :=
    Matrix.of fun i j => if i = 0 then N 0 j else W (.inl i) (.inl j)
  let B : Matrix (Fin (m+1)) (Fin (m+1) ⊕ Unit) ℤ :=
    Matrix.of fun i => Sum.elim
      (fun j => if i = 0 then -N 0 j else W (.inl i) (.inr j))
      (fun _ => if i = 0 then 1 else Q (.inl i) (.inr ()))
  let C : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1)) ℤ :=
    Matrix.of (Sum.elim (fun i j => W (.inr i) (.inl j)) (fun _ j => W (.inl 0) (.inl j)))
  let D : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Unit) ℤ :=
    Matrix.of fun i => Sum.elim
      (fun j => Sum.elim (fun k => W (.inr k) (.inr j)) (fun _ => W (.inl 0) (.inr j)) i)
      (fun _ => Q i (.inr ()))
  let M := Matrix.fromBlocks A B C D
  refine ⟨M, ?_, ?_, ?_⟩
  · rintro (i | i | ⟨⟩) (j | j | ⟨⟩)
    · by_cases h : i = 0
      · simpa [M,A,h] using hy j
      · simpa [M,A,h] using hs (.inl i) (.inl j)
    · by_cases h : i = 0
      · rcases hy j with t|t <;> simp [M,B,h,t]
      · simpa [M,B,h] using hs (.inl i) (.inr j)
    · by_cases h : i = 0
      · simp [M,B,h]
      · simpa [M,B,h] using hx (.inl i)
    · exact hs (.inr i) (.inl j)
    · exact hs (.inr i) (.inr j)
    · exact hx (.inl i)
    · exact hs (.inl 0) (.inl j)
    · exact hs (.inl 0) (.inr j)
    · exact hx (.inr ())
  · let f : Fin (m+1) ⊕ Fin (m+1) → Fin (m+1) ⊕ Fin (m+1) :=
      Sum.elim (fun i => if i = 0 then .inl i else .inr i)
        (fun i => if i = 0 then .inr i else .inl i)
    have hf : Function.Involutive f := by
      rintro (i|i) <;> by_cases h : i = 0 <;> simp [f,h]
    let p := hf.toPerm
    let q := Equiv.sumComm (Fin (m+1)) (Fin (m+1))
    let e := Equiv.sumAssoc (Fin (m+1)) (Fin (m+1)) Unit
    let t : Equiv.Perm ((Fin (m+1) ⊕ Fin (m+1)) ⊕ Unit) :=
      Equiv.swap (.inl (.inl 0)) (.inr ())
    let U := Matrix.reindex e.symm e.symm M
    let V := U.submatrix t id
    have ep (i) : p i = f i := rfl
    have ev (i j) : V i j = M (e (t i)) (e j) := rfl
    have tl : t (.inl (.inl 0)) = .inr () := Equiv.swap_apply_left _ _
    have tr : t (.inr ()) = .inl (.inl 0) := Equiv.swap_apply_right _ _
    have ti (i) (hi : i ≠ 0) : t (.inl (.inl i)) = .inl (.inl i) :=
      Equiv.swap_apply_of_ne_of_ne (by simpa using hi) (by simp)
    have tj (i) : t (.inl (.inr i)) = .inl (.inr i) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    have vp : V.permanent = M.permanent :=
      (Matrix.permanent_permute_cols t U).trans (reindex_per e.symm M)
    rw [← vp]
    apply corner W V p q
    · rintro (i|i) (j|j) <;> rw [ev]
      · by_cases hi : i = 0
        · subst i; rw [tl]; rfl
        · rw [ti i hi]
          change (if i = 0 then _ else _) = _
          rw [if_neg hi]
      · by_cases hi : i = 0
        · subst i; rw [tl]; rfl
        · rw [ti i hi]
          change (if i = 0 then _ else _) = _
          rw [if_neg hi]
      · rw [tj]; rfl
      · rw [tj]; rfl
    · rw [ev, tr]; simp [e,M,B]
    · rintro (i|i) (j|j) <;> rw [ep] <;> by_cases hi : i = 0
      all_goals try
        subst i
        simp [f,q,(ha j).1,(ha j).2,(hb j).1,(hb j).2]
      all_goals
        obtain ⟨aa,bb,cc,dd⟩ := hw i j hi
        simp [f,q,hi,aa,bb,cc,dd]
    · rintro (i|i) <;> rw [ep] <;> by_cases hi : i = 0
      all_goals try simp [f, hi]; done
      all_goals
        simp only [f, Sum.elim_inl, Sum.elim_inr, if_neg hi, ev, ti i hi, tj]
        simp [e,M,B,D,hi]
    · rintro (j|j) <;> rw [ev, ev, tr] <;> simp [q,e,M,A,B]
  · apply paired_det A N B C D Q
    · intro i j
      by_cases h : i = 0
      · subst i; simp [A,B]; ring
      · obtain ⟨aa,bb,_,_⟩ := hw i j h
        simp [A,B,h,aa,bb]; ring
    · intro i j
      by_cases h : i = 0
      · subst i; simp [C,D,(ha j).1,(ha j).2]
      · obtain ⟨_,_,cc,dd⟩ := hw i j h
        simp [C,D,h,cc,dd]; ring
    · intro j
      exact (hb j).1.trans (hb j).2.symm
    · rintro i (j|⟨⟩) <;> by_cases h : i = 0
      · subst i; simp [B,D,(ha j).2]
      · obtain ⟨_,bb,_,dd⟩ := hw i j h
        simp [B,D,h,bb,dd]; ring
      · subst i; simp [B,D]
      · simp [B,D,h]; ring
    · rintro (j|⟨⟩)
      · exact (hb j).2
      · rfl

-- Credit: @CydeWeys
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6726f79df78d459298508dbe57daec0167d4ab77/proofs/mo-321498.lean#L25-L57 (via LTS Wiki)
/-- Integer form of Glynn's formula on either index type of the square. -/
lemma glynn {ι : Type} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι ℤ) :
    ∑ ε : ι → ℤˣ, ((∏ j, ε j : ℤˣ) : ℤ) * ∏ m, ∑ j, (ε j : ℤ) * a j m
      = 2 ^ Fintype.card ι * a.permanent := by
  classical
  rw [Matrix.permanent]
  have key : ∀ φ : ι → ι,
      ∑ ε : ι → ℤˣ, ((∏ j, ε j : ℤˣ) : ℤ) * ∏ m, (ε (φ m) : ℤ)
        = if Function.Surjective φ then 2 ^ Fintype.card ι else 0 := by
    intro φ
    have hF : ∀ ε : ι → ℤˣ, ((∏ j, ε j : ℤˣ) : ℤ) * ∏ m, (ε (φ m) : ℤ)
        = (((∏ j, ε j) * ∏ m, ε (φ m) : ℤˣ) : ℤ) := fun ε => by push_cast; rfl
    simp_rw [hF]
    split_ifs with h
    · have hb : Function.Bijective φ := ⟨Finite.injective_iff_surjective.2 h, h⟩
      simp [hb.prod_comp, Int.units_mul_self]
    · obtain ⟨j0, hj0⟩ := not_forall.1 h
      let δ : ι → ℤˣ := fun j => if j = j0 then -1 else 1
      have hδ1 : ∏ j, δ j = -1 := by simp [δ]
      have hδ2 : ∀ m, δ (φ m) = 1 := fun m => by simp [δ, not_exists.1 hj0 m]
      have hd := Fintype.sum_equiv (Equiv.mulRight δ)
        (fun ε : ι → ℤˣ => (((∏ j, ε j) * ∏ m, ε (φ m) : ℤˣ) : ℤ))
        (fun ε => -(((∏ j, ε j) * ∏ m, ε (φ m) : ℤˣ) : ℤ))
        (fun ε => by simp [Finset.prod_mul_distrib, hδ1, hδ2])
      rw [Finset.sum_neg_distrib] at hd
      linarith
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum,
    ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, key, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  exact (Finset.sum_bij (s := (univ : Finset (Equiv.Perm ι)))
    (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι)) (fun σ _ => by simp [σ.surjective])
    (fun _ _ _ _ h => DFunLike.coe_injective h)
    (fun φ hφ => ⟨Equiv.ofBijective φ ⟨Finite.injective_iff_surjective.2 (by simpa using hφ),
      by simpa using hφ⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)).symm

/-- A bilinear form in the two exceptional rows. The other rows
supply differences of squares. Only the lower m rows of N occur. -/
lemma moment {m : ℕ}
    (W : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) ℤ)
    (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (Q : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Unit) ℤ)
    (ha : ∀ j, W (.inr 0) (.inl j) = Q (.inl 0) (.inl j) ∧
               W (.inr 0) (.inr j) = Q (.inl 0) (.inl j))
    (hb : ∀ j, W (.inl 0) (.inl j) = Q (.inr ()) (.inl j) ∧
               W (.inl 0) (.inr j) = Q (.inr ()) (.inl j))
    (hw : ∀ i j, i ≠ 0 →
       W (.inl i) (.inl j) = Q (.inl i) (.inl j) + N i j ∧
       W (.inl i) (.inr j) = Q (.inl i) (.inl j) - N i j ∧
       W (.inr i) (.inl j) = Q (.inl i) (.inl j) - N i j ∧
       W (.inr i) (.inr j) = Q (.inl i) (.inl j) + N i j) :
    (∑ ε : (Fin (m+1) ⊕ Fin (m+1)) → ℤˣ,
        let u := fun j : Fin (m+1) => (ε (.inl j) : ℤ) + (ε (.inr j) : ℤ)
        let v := fun j : Fin (m+1) => (ε (.inl j) : ℤ) - (ε (.inr j) : ℤ)
        ((∏ j, ε j : ℤˣ) : ℤ) * ((∑ j, u j * Q (.inl 0) (.inl j)) *
          (∑ j, u j * Q (.inr ()) (.inl j)) *
          ∏ i : Fin m, ((∑ j, u j * Q (.inl i.succ) (.inl j))^2 -
                      (∑ j, v j * N i.succ j)^2))) =
      2 ^ (2*(m+1)) * W.permanent := by
  have e := glynn W.transpose
  rw [Matrix.permanent_transpose, Fintype.card_sum, Fintype.card_fin, ← two_mul] at e
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro ε _
  let l := fun j : Fin (m+1) => (ε (.inl j) : ℤ)
  let r := fun j : Fin (m+1) => (ε (.inr j) : ℤ)
  let u := fun j => l j + r j
  let v := fun j => l j - r j
  let t := fun i => ∑ j, (ε j : ℤ) * W i j
  have t₁ : t (.inl 0) = ∑ j, u j * Q (.inr ()) (.inl j) := by
    simp only [t, Fintype.sum_sum_type, (fun j => (hb j).1), (fun j => (hb j).2), u, l, r, add_mul, sum_add_distrib]
  have t₂ : t (.inr 0) = ∑ j, u j * Q (.inl 0) (.inl j) := by
    simp only [t, Fintype.sum_sum_type, (fun j => (ha j).1), (fun j => (ha j).2), u, l, r, add_mul, sum_add_distrib]
  have pair (i : Fin m) :
      t (.inl i.succ) * t (.inr i.succ) =
        (∑ j, u j * Q (.inl i.succ) (.inl j))^2 - (∑ j, v j * N i.succ j)^2 := by
    let p := ∑ j, u j * Q (.inl i.succ) (.inl j)
    let z := ∑ j, v j * N i.succ j
    have b₁ : t (.inl i.succ) = p + z := by
      simp only [t, Fintype.sum_sum_type, p, z, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      obtain ⟨h₁,h₂,_,_⟩ := hw i.succ j i.succ_ne_zero
      rw [h₁,h₂]
      dsimp [u,v,l,r]; ring
    have b₂ : t (.inr i.succ) = p - z := by
      simp only [t, Fintype.sum_sum_type, p, z, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      obtain ⟨_,_,h₃,h₄⟩ := hw i.succ j i.succ_ne_zero
      rw [h₃,h₄]
      dsimp [u,v,l,r]; ring
    change _ = p^2 - z^2
    rw [b₁,b₂]; ring
  apply congrArg (fun x : ℤ => ((∏ j, ε j : ℤˣ) : ℤ) * x)
  change (∑ j, u j * Q (.inl 0) (.inl j)) * (∑ j, u j * Q (.inr ()) (.inl j)) *
      (∏ i : Fin m, ((∑ j, u j * Q (.inl i.succ) (.inl j))^2 -
          (∑ j, v j * N i.succ j)^2)) = ∏ i, t i
  rw [Fintype.prod_sum_type, ← prod_mul_distrib, Fin.prod_univ_succ, t₁, t₂, mul_comm (∑ j, u j * Q (.inr ()) (.inl j))]
  simp only [pair]

end WangFixed

namespace WangFixed

/-- The entrywise support condition builds all four signs in each block. -/
lemma build_core {m : ℕ}
    (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (Q : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Unit) ℤ)
    (ha : ∀ j, Q (.inl 0) (.inl j) = 1 ∨ Q (.inl 0) (.inl j) = -1)
    (hb : ∀ j, Q (.inr ()) (.inl j) = 1 ∨ Q (.inr ()) (.inl j) = -1)
    (h : ∀ i j, i ≠ 0 → |Q (.inl i) (.inl j)| + |N i j| = 1) :
    ∃ W : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) ℤ,
      (∀ i j, W i j = 1 ∨ W i j = -1) ∧
      (∀ j, W (.inr 0) (.inl j) = Q (.inl 0) (.inl j) ∧
               W (.inr 0) (.inr j) = Q (.inl 0) (.inl j)) ∧
      (∀ j, W (.inl 0) (.inl j) = Q (.inr ()) (.inl j) ∧
               W (.inl 0) (.inr j) = Q (.inr ()) (.inl j)) ∧
      (∀ i j, i ≠ 0 →
       W (.inl i) (.inl j) = Q (.inl i) (.inl j) + N i j ∧
       W (.inl i) (.inr j) = Q (.inl i) (.inl j) - N i j ∧
       W (.inr i) (.inl j) = Q (.inl i) (.inl j) - N i j ∧
       W (.inr i) (.inr j) = Q (.inl i) (.inl j) + N i j) := by
  have both (p n : ℤ) (e : |p| + |n| = 1) :
      (p+n = 1 ∨ p+n = -1) ∧ (p-n = 1 ∨ p-n = -1) := by
    rcases le_total 0 p with a|a <;> rcases le_total 0 n with b|b
    · rw [abs_of_nonneg a, abs_of_nonneg b] at e; omega
    · rw [abs_of_nonneg a, abs_of_nonpos b] at e; omega
    · rw [abs_of_nonpos a, abs_of_nonneg b] at e; omega
    · rw [abs_of_nonpos a, abs_of_nonpos b] at e; omega
  let W : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) ℤ :=
    Matrix.of (Sum.elim
      (fun i => Sum.elim
        (fun j => if i = 0 then Q (.inr ()) (.inl j) else Q (.inl i) (.inl j) + N i j)
        (fun j => if i = 0 then Q (.inr ()) (.inl j) else Q (.inl i) (.inl j) - N i j))
      (fun i => Sum.elim
        (fun j => if i = 0 then Q (.inl 0) (.inl j) else Q (.inl i) (.inl j) - N i j)
        (fun j => if i = 0 then Q (.inl 0) (.inl j) else Q (.inl i) (.inl j) + N i j)))
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · rintro (i|i) (j|j) <;> by_cases hi : i = 0
    · simpa [W,hi] using hb j
    · simpa [W,hi] using (both _ _ (h i j hi)).1
    · simpa [W,hi] using hb j
    · simpa [W,hi] using (both _ _ (h i j hi)).2
    · simpa [W,hi] using ha j
    · simpa [W,hi] using (both _ _ (h i j hi)).2
    · simpa [W,hi] using ha j
    · simpa [W,hi] using (both _ _ (h i j hi)).1
  · intro j; simp [W]
  · intro j; simp [W]
  · intro i j hi; simp [W,hi]

end WangFixed

namespace OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (t e : ℤ),
    0 < e →
    (∀ j, N 0 j = 0 ∨ N 0 j = 1 ∨ N 0 j = -1) →
    let c := fun j : Fin (m+1) =>
      if N 0 j = 0 then |(N.submatrix Fin.succ j.succAbove).det| else (0 : ℤ)
    (∀ j, e ∣ c j) →
    (∀ j, c j ≤ e + ∑ i ∈ univ.filter (fun i => c i < c j), c i) →
    |t| ≤ ∑ j, c j →
    2*e ∣ (∑ j, c j) - t →
    ∃ A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ,
      (∀ i j, i ≠ 0 → A i j = N i j) ∧
      (∀ j, A 0 j = 1 ∨ A 0 j = -1) ∧ A.det = N.det + t

def H2 : Prop :=
  ∀ a b : ℕ, a+b ≠ 0 →
    let m := 4 * (2^a * (2*b+3)) - 2
    ∃ (N : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
      (Q : Matrix (Fin (m+1) ⊕ Unit) (Fin (m+1) ⊕ Unit) ℤ) (t e : ℤ),
      0 < e ∧
      (∀ j, N 0 j = 0 ∨ N 0 j = 1 ∨ N 0 j = -1) ∧
      (∀ i, Q i (.inr ()) = 1 ∨ Q i (.inr ()) = -1) ∧
      (∀ j, Q (.inl 0) (.inl j) = 1 ∨ Q (.inl 0) (.inl j) = -1) ∧
      (∀ j, Q (.inr ()) (.inl j) = 1 ∨ Q (.inr ()) (.inl j) = -1) ∧
      (∀ i j, i ≠ 0 → |Q (.inl i) (.inl j)| + |N i j| = 1) ∧
      let c := fun j : Fin (m+1) =>
        if N 0 j = 0 then |(N.submatrix Fin.succ j.succAbove).det| else (0 : ℤ)
      let z := ∑ ε : (Fin (m+1) ⊕ Fin (m+1)) → ℤˣ,
        let u := fun j : Fin (m+1) => (ε (.inl j) : ℤ) + (ε (.inr j) : ℤ)
        let v := fun j : Fin (m+1) => (ε (.inl j) : ℤ) - (ε (.inr j) : ℤ)
        ((∏ j, ε j : ℤˣ) : ℤ) * ((∑ j, u j * Q (.inl 0) (.inl j)) *
          (∑ j, u j * Q (.inr ()) (.inl j)) *
          ∏ i : Fin m, ((∑ j, u j * Q (.inl i.succ) (.inl j))^2 -
                      (∑ j, v j * N i.succ j)^2))
      (∀ j, e ∣ c j) ∧
      (∀ j, c j ≤ e + ∑ i ∈ univ.filter (fun i => c i < c j), c i) ∧
      |t| ≤ ∑ j, c j ∧ 2*e ∣ (∑ j, c j) - t ∧
      z = 2 ^ (2*(m+1)) * (2 ^ (2*m+1) * (N.det+t) * Q.det) ∧ z ≠ 0

theorem main : H1 → H2 → OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1.H3 := by
  intro cover find a b hab
  let m := 4 * (2^a * (2*b+3)) - 2
  let r := 8 * (2^a * (2*b+3)) - 3
  obtain ⟨N,Q,t,q,hq,hn,hx,ha,hb,hs,div,gap,bd,par,eq,nz⟩ := find a b hab
  obtain ⟨B,hb',hy,det⟩ := cover m N t q hq hn div gap bd par
  obtain ⟨W,hw,aa,bb,cc⟩ := WangFixed.build_core N Q ha hb hs
  have e := WangFixed.moment W N Q aa bb cc
  have h : W.permanent = 2 ^ (2*m+1) * B.det * Q.det := by
    rw [det]
    apply mul_left_cancel₀ (pow_ne_zero (2*(m+1)) (by decide : (2 : ℤ) ≠ 0))
    exact e.symm.trans eq
  have ne : W.permanent ≠ 0 := by
    intro z
    apply nz
    exact e.trans (by rw [z,mul_zero])
  obtain ⟨M,hm,pm,dm⟩ := WangFixed.fixed_rows W B Q hw hy hx aa bb (by
    intro i j hi
    rw [hb' i j hi]
    exact cc i j hi)
  have cp : M.permanent = M.det := pm.trans (h.trans dm.symm)
  have cd : M.det ≠ 0 := by rw [← cp, pm]; exact ne
  have size : Fintype.card (Fin (m+1) ⊕ Fin (m+1) ⊕ Unit) = r+2 := by
    have pa : 0 < (2 : ℕ)^a := by positivity
    have lo : 3 ≤ 2^a * (2*b+3) :=
      le_trans (by omega : 3 ≤ 2*b+3) (Nat.le_mul_of_pos_left _ pa)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    dsimp [r,m]
    omega
  let g := Fintype.equivFinOfCardEq size
  right
  apply WangFixed.partition_of_matrix (Matrix.reindex g g M)
  · intro i j
    exact hm (g.symm i) (g.symm j)
  · rw [OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1.reindex_per, Matrix.det_reindex_self]
    exact cp
  · rw [Matrix.det_reindex_self]
    exact cd

end OMA.R_minc_wang_nonsingular_sign_matrices_per_eq_det_R1_H3_R2_H2_R1_H3_R1
