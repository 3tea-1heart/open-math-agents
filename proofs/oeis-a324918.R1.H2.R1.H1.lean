import OMAReductions.R_oeis_a324918_R1_H2_R1

-- Step oeis-a324918.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a324918.R1.H2.R1
-- Credit: @ordinarybob

namespace OMA.P_oeis_a324918_R1_H2_R1_H1

open Finset Polynomial

private def pktB (N : ℕ) : ℕ := (N + 1) * ((N + 2) ^ 3) ^ N + 2

private def pktSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.brecOn (motive := fun _ => ℕ) n fun i =>
    match (motive := (x : ℕ) → Nat.below (motive := fun _ => ℕ) x → ℕ) i with
    | 0 => fun _ => 0
    | j + 1 => fun w => w.1 + f j

private def pktGet (P : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | i + 1, j + 1 => P (i + 1) (j + 1)

private def pktAux (N l p : ℕ) : ℕ := if l = 0 then p else p + p / (pktB N - 1)

private def pktNext (N : ℕ) (P : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pktSum (fun b => pktSum (fun l =>
      pktGet P l (b + 2) * pktAux N l (pktGet P (n - l) (k - b))) (n + 1)) (k + 1) * pktB N

private def pktRows (N x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.brecOn (motive := fun _ => ℕ → ℕ → ℕ) x fun y =>
    match (motive := (z : ℕ) → Nat.below (motive := fun _ => ℕ → ℕ → ℕ) z → ℕ → ℕ → ℕ) y with
    | 0 => fun _ _ _ => 1
    | n + 1 => fun w i k => if i = n + 1 then pktNext N w.1 n k else w.1 i k

private lemma pktSum_eq (f : ℕ → ℕ) (n : ℕ) : pktSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pktSum f n + f n = _
    rw [ih, sum_range_succ]

private lemma pktRows_zero (N i k : ℕ) : pktRows N 0 i k = 1 := rfl

private lemma pktRows_succ (N n i k : ℕ) :
    pktRows N (n + 1) i k = if i = n + 1 then pktNext N (pktRows N n) n k else pktRows N n i k :=
  rfl

/-- Prefix geometric sum operator on natural-number polynomials: sends `X^i` to `∑ r ≤ i, X^r`. -/
private noncomputable def geomPoly (q : Polynomial ℕ) : Polynomial ℕ :=
  ∑ i ∈ range (q.natDegree + 1), Polynomial.C (q.coeff i) * (∑ r ∈ range (i + 1), Polynomial.X ^ r)

private noncomputable def auxPoly (l : ℕ) (q : Polynomial ℕ) : Polynomial ℕ :=
  if l = 0 then q else geomPoly q

private noncomputable def polyP : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    Polynomial.X * ∑ b ∈ range (k + 1), ∑ l : Fin (n + 1),
      polyP l.val (b + 2) * auxPoly l.val (polyP (n - l.val) (k - b))
termination_by n _ => n

private lemma polyP_zero (k : ℕ) : polyP 0 k = 1 := by simp [polyP]

private lemma polyP_succ_zero (n : ℕ) : polyP (n + 1) 0 = 0 := by simp [polyP]

private lemma polyP_succ_succ (n k : ℕ) :
    polyP (n + 1) (k + 1) =
      Polynomial.X * ∑ b ∈ range (k + 1), ∑ l ∈ range (n + 1),
        polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b)) := by
  rw [polyP]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun l => polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b))) (n + 1)

private lemma geom_sum_ident (B : ℕ) (hB : 1 ≤ B) (i : ℕ) :
    (B - 1) * (∑ r ∈ range (i + 1), B ^ r) + 1 = B * B ^ i := by
  induction i with
  | zero => simp; omega
  | succ i ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, ← pow_succ', ← one_add_mul,
      show 1 + (B - 1) = B by omega]

private lemma geomPoly_eval_ident (q : Polynomial ℕ) (B : ℕ) (hB : 1 ≤ B) :
    (B - 1) * (geomPoly q).eval B + q.eval 1 = B * q.eval B := by
  have h1 : (geomPoly q).eval B =
      ∑ i ∈ range (q.natDegree + 1), q.coeff i * (∑ r ∈ range (i + 1), B ^ r) := by
    simp [geomPoly, eval_finsetSum, eval_mul, eval_pow, eval_X]
  have h2 : q.eval 1 = ∑ i ∈ range (q.natDegree + 1), q.coeff i := by
    rw [eval_eq_sum_range]
    simp
  have h3 : q.eval B = ∑ i ∈ range (q.natDegree + 1), q.coeff i * B ^ i := by
    rw [eval_eq_sum_range]
  rw [h1, h2, h3, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  calc
    (B - 1) * (q.coeff i * ∑ r ∈ range (i + 1), B ^ r) + q.coeff i
        = q.coeff i * ((B - 1) * (∑ r ∈ range (i + 1), B ^ r) + 1) := by ring
    _ = q.coeff i * (B * B ^ i) := by rw [geom_sum_ident B hB i]
    _ = B * (q.coeff i * B ^ i) := by ring

private lemma geomPoly_poly_ident (q : Polynomial ℕ) :
    Polynomial.X * geomPoly q + Polynomial.C (q.eval 1) = Polynomial.X * q + geomPoly q := by
  have hterm (i : ℕ) :
      Polynomial.X * (∑ r ∈ range (i + 1), Polynomial.X ^ r : Polynomial ℕ) + 1 =
        Polynomial.X * Polynomial.X ^ i + ∑ r ∈ range (i + 1), Polynomial.X ^ r := by
    induction i with
    | zero => simp [add_comm]
    | succ i ih =>
      rw [sum_range_succ, mul_add, ← add_assoc, add_right_comm _ (Polynomial.X * _), ih]
      rw [← pow_succ', pow_succ]
      ring
  have hq : q = ∑ i ∈ range (q.natDegree + 1), Polynomial.C (q.coeff i) * Polynomial.X ^ i :=
    q.as_sum_range_C_mul_X_pow
  have hq_mul : Polynomial.X * q =
      ∑ i ∈ range (q.natDegree + 1),
        Polynomial.C (q.coeff i) * (Polynomial.X * Polynomial.X ^ i) := by
    conv_lhs => rw [hq]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => by ring
  have hev : Polynomial.C (q.eval 1) =
      ∑ i ∈ range (q.natDegree + 1), Polynomial.C (q.coeff i) := by
    rw [eval_eq_sum_range, map_sum]
    simp
  calc
    Polynomial.X * geomPoly q + Polynomial.C (q.eval 1)
        = ∑ i ∈ range (q.natDegree + 1),
            Polynomial.C (q.coeff i) *
              (Polynomial.X * (∑ r ∈ range (i + 1), Polynomial.X ^ r) + 1) := by
          rw [geomPoly, mul_sum, hev, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ i ∈ range (q.natDegree + 1),
          Polynomial.C (q.coeff i) *
            (Polynomial.X * Polynomial.X ^ i + ∑ r ∈ range (i + 1), Polynomial.X ^ r) := by
          refine sum_congr rfl fun i _ => by rw [hterm i]
    _ = Polynomial.X * q + geomPoly q := by
          rw [hq_mul, geomPoly, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => by ring

private lemma modEq_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, Nat.ModEq m (f i) (g i)) :
    Nat.ModEq m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma eval_modEq_eval_one (q : Polynomial ℕ) (B : ℕ) (hB : 1 < B) :
    Nat.ModEq (B - 1) (q.eval B) (q.eval 1) := by
  have hB1 : Nat.ModEq (B - 1) B 1 := by
    change B % (B - 1) = 1 % (B - 1)
    calc
      B % (B - 1) = (1 + (B - 1)) % (B - 1) := by rw [show 1 + (B - 1) = B by omega]
      _ = 1 % (B - 1) := Nat.add_mod_right 1 (B - 1)
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact modEq_sum (B - 1) _ _ _ fun i _ => Nat.ModEq.mul_left _ (hB1.pow i)

private lemma eval_mod_eq_eval_one (q : Polynomial ℕ) (B : ℕ) (hB : 1 < B)
    (hlt : q.eval 1 < B - 1) : q.eval B % (B - 1) = q.eval 1 :=
  Eq.trans (eval_modEq_eval_one q B hB) (Nat.mod_eq_of_lt hlt)

private lemma eval_add_div_eq_geomPoly (q : Polynomial ℕ) (B : ℕ) (hB : 1 < B)
    (hlt : q.eval 1 < B - 1) :
    q.eval B + q.eval B / (B - 1) = (geomPoly q).eval B := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < B - 1 by omega)
  apply Nat.add_right_cancel (m := q.eval 1)
  rw [geomPoly_eval_ident q B (by omega)]
  have hmod := eval_mod_eq_eval_one q B hB hlt
  have hdiv := Nat.div_add_mod (q.eval B) (B - 1)
  rw [mul_add, add_assoc, ← hmod, hdiv]
  have hBs : (B - 1) * q.eval B + q.eval B = B * q.eval B := by
    rw [← add_one_mul, show B - 1 + 1 = B by omega]
  exact hBs

private lemma geomPoly_natDegree_le (q : Polynomial ℕ) :
    (geomPoly q).natDegree ≤ q.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ q.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_sum_le_of_forall_le _ _ fun r hr => ?_).trans hi'
  have hr' : r ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hr)
  exact (natDegree_X_pow_le r).trans hr'

private lemma geomPoly_eval_one_le (q : Polynomial ℕ) :
    (geomPoly q).eval 1 ≤ (q.natDegree + 1) * q.eval 1 := by
  have h1 : (geomPoly q).eval 1 =
      ∑ i ∈ range (q.natDegree + 1), q.coeff i * (i + 1) := by
    simp [geomPoly, eval_finsetSum, eval_mul, eval_pow, eval_X]
  have h2 : q.eval 1 = ∑ i ∈ range (q.natDegree + 1), q.coeff i := by
    rw [eval_eq_sum_range]; simp
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i + 1 ≤ q.natDegree + 1 := mem_range.mp hi
  calc
    q.coeff i * (i + 1) ≤ q.coeff i * (q.natDegree + 1) := Nat.mul_le_mul_left _ hi'
    _ = (q.natDegree + 1) * q.coeff i := mul_comm _ _

private lemma polyP_natDegree_le (n : ℕ) : ∀ k : ℕ, (polyP n k).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero => simp [polyP_zero]
    | succ n =>
      cases k with
      | zero => simp [polyP_succ_zero]
      | succ k =>
        rw [polyP_succ_succ]
        refine (natDegree_mul_le).trans ?_
        have hX : (Polynomial.X : Polynomial ℕ).natDegree ≤ 1 := natDegree_X_le
        have hS : (∑ b ∈ range (k + 1), ∑ l ∈ range (n + 1),
            polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b))).natDegree ≤ n := by
          refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
          refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
          have hl' : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
          refine (natDegree_mul_le).trans ?_
          have h1 := ih l (by omega) (b + 2)
          have h2 : (auxPoly l (polyP (n - l) (k - b))).natDegree ≤ n - l := by
            unfold auxPoly
            split_ifs
            · exact ih (n - l) (by omega) (k - b)
            · exact (geomPoly_natDegree_le _).trans (ih (n - l) (by omega) (k - b))
          omega
        omega

private lemma polyP_eval_one_le (N n : ℕ) : ∀ k : ℕ, n + k ≤ N →
    (polyP n k).eval 1 ≤ ((N + 2) ^ 3) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hnk
    cases n with
    | zero => simp [polyP_zero]
    | succ n =>
      cases k with
      | zero => simp [polyP_succ_zero]
      | succ k =>
        rw [polyP_succ_succ, eval_mul, eval_X, one_mul, eval_finsetSum]
        have hterm : ∀ b ∈ range (k + 1),
            (∑ l ∈ range (n + 1), polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b))).eval 1 ≤
              (n + 1) * ((N + 2) * ((N + 2) ^ 3) ^ n) := by
          intro b hb
          have hb' : b ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hb)
          rw [eval_finsetSum]
          calc
            ∑ l ∈ range (n + 1), (polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b))).eval 1
                ≤ ∑ _l ∈ range (n + 1), ((N + 2) * ((N + 2) ^ 3) ^ n) := by
                  refine sum_le_sum fun l hl => ?_
                  have hl' : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
                  rw [eval_mul]
                  have h1 := ih l (by omega) (b + 2) (by omega)
                  have h2 := ih (n - l) (by omega) (k - b) (by omega)
                  have haux : (auxPoly l (polyP (n - l) (k - b))).eval 1 ≤
                      (N + 2) * ((N + 2) ^ 3) ^ (n - l) := by
                    unfold auxPoly
                    split_ifs
                    · exact h2.trans (Nat.le_mul_of_pos_left _ (by omega))
                    · refine (geomPoly_eval_one_le _).trans ?_
                      have hd := polyP_natDegree_le (n - l) (k - b)
                      exact Nat.mul_le_mul (by omega) h2
                  calc
                    (polyP l (b + 2)).eval 1 * (auxPoly l (polyP (n - l) (k - b))).eval 1
                        ≤ ((N + 2) ^ 3) ^ l * ((N + 2) * ((N + 2) ^ 3) ^ (n - l)) :=
                          Nat.mul_le_mul h1 haux
                    _ = (N + 2) * (((N + 2) ^ 3) ^ l * ((N + 2) ^ 3) ^ (n - l)) := by ring
                    _ = (N + 2) * ((N + 2) ^ 3) ^ n := by
                          rw [← pow_add, Nat.add_sub_of_le hl']
            _ = (n + 1) * ((N + 2) * ((N + 2) ^ 3) ^ n) := by simp
        calc
          ∑ b ∈ range (k + 1),
              (∑ l ∈ range (n + 1), polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b))).eval 1
              ≤ ∑ _b ∈ range (k + 1), ((n + 1) * ((N + 2) * ((N + 2) ^ 3) ^ n)) :=
                sum_le_sum hterm
          _ = (k + 1) * ((n + 1) * ((N + 2) * ((N + 2) ^ 3) ^ n)) := by simp
          _ ≤ (N + 2) * ((N + 2) * ((N + 2) * ((N + 2) ^ 3) ^ n)) := by
                refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl)
          _ = ((N + 2) ^ 3) ^ (n + 1) := by rw [pow_succ]; ring

private lemma pktB_gt_one (N : ℕ) : 1 < pktB N := by
  unfold pktB; omega

private lemma polyP_eval_one_lt_pktB (N n k : ℕ) (hnk : n + k ≤ N) :
    (polyP n k).eval 1 < pktB N - 1 := by
  have h1 := polyP_eval_one_le N n k hnk
  have h2 : ((N + 2) ^ 3) ^ n ≤ ((N + 2) ^ 3) ^ N :=
    Nat.pow_le_pow_right (by positivity) (by omega)
  have h3 : ((N + 2) ^ 3) ^ N ≤ (N + 1) * ((N + 2) ^ 3) ^ N :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold pktB
  omega

private lemma geomPoly_polyP_eval_one_lt_pktB (N n k : ℕ) (hnk : n + k ≤ N) :
    (geomPoly (polyP n k)).eval 1 < pktB N - 1 := by
  have h1 := geomPoly_eval_one_le (polyP n k)
  have hd := polyP_natDegree_le n k
  have h2 := polyP_eval_one_le N n k hnk
  have h3 : ((N + 2) ^ 3) ^ n ≤ ((N + 2) ^ 3) ^ N :=
    Nat.pow_le_pow_right (by positivity) (by omega)
  have h4 : ((polyP n k).natDegree + 1) * (polyP n k).eval 1 ≤
      (N + 1) * ((N + 2) ^ 3) ^ N :=
    Nat.mul_le_mul (by omega) (h2.trans h3)
  unfold pktB
  omega

private lemma pktRows_eq_polyP (N : ℕ) : ∀ (d i k : ℕ), i ≤ d → i + k ≤ N →
    pktRows N d i k = (polyP i k).eval (pktB N)
  | 0, i, k, hi, _ => by
    obtain rfl : i = 0 := by omega
    simp [pktRows_zero, polyP_zero]
  | d + 1, i, k, hi, hik => by
    rw [pktRows_succ]
    split_ifs with heq
    · subst heq
      cases k with
      | zero => simp [pktNext, polyP_succ_zero]
      | succ k =>
        simp only [pktNext, pktSum_eq, polyP_succ_succ, eval_mul, eval_X, eval_finsetSum]
        rw [mul_comm (pktB N)]
        congr 1
        refine sum_congr rfl fun b hb => ?_
        have hb' : b ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hb)
        refine sum_congr rfl fun l hl => ?_
        have hl' : l ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hl)
        have hget : ∀ (u v : ℕ), u ≤ d → u + v ≤ N →
            pktGet (pktRows N d) u v = (polyP u v).eval (pktB N) := by
          intro u v hu huv
          cases u with
          | zero => simp [pktGet, polyP_zero]
          | succ u =>
            cases v with
            | zero => simp [pktGet, polyP_succ_zero]
            | succ v =>
              simp only [pktGet]
              exact pktRows_eq_polyP N d (u + 1) (v + 1) hu huv
        rw [hget l (b + 2) hl' (by omega), hget (d - l) (k - b) (by omega) (by omega)]
        congr 1
        unfold pktAux auxPoly
        split_ifs
        · rfl
        · exact eval_add_div_eq_geomPoly _ (pktB N) (pktB_gt_one N)
            (polyP_eval_one_lt_pktB N (d - l) (k - b) (by omega))
    · exact pktRows_eq_polyP N d i k (by omega) hik

private lemma packedAt_eq (N n k : ℕ) (hnk : n + k ≤ N) :
    pktRows N n n k % (pktB N - 1) = (polyP n k).eval 1 := by
  rw [pktRows_eq_polyP N n n k le_rfl hnk]
  exact eval_mod_eq_eval_one _ (pktB N) (pktB_gt_one N) (polyP_eval_one_lt_pktB N n k hnk)

private lemma geomAt_eq (N n k : ℕ) (hnk : n + k ≤ N) :
    (pktRows N n n k + pktRows N n n k / (pktB N - 1)) % (pktB N - 1) =
      (geomPoly (polyP n k)).eval 1 := by
  rw [pktRows_eq_polyP N n n k le_rfl hnk,
    eval_add_div_eq_geomPoly _ (pktB N) (pktB_gt_one N) (polyP_eval_one_lt_pktB N n k hnk)]
  exact eval_mod_eq_eval_one _ (pktB N) (pktB_gt_one N)
    (geomPoly_polyP_eval_one_lt_pktB N n k hnk)

-- ### Map to `Polynomial (ZMod 2)` with shifted variable `X = x + 1`

private noncomputable def toZ2 (q : Polynomial ℕ) : Polynomial (ZMod 2) :=
  (q.map (Nat.castRingHom (ZMod 2))).comp (Polynomial.X + 1)

private noncomputable def J (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
  p + p.divX

private lemma toZ2_zero : toZ2 0 = 0 := by simp [toZ2]
private lemma toZ2_one : toZ2 1 = 1 := by simp [toZ2]
private lemma toZ2_X : toZ2 Polynomial.X = Polynomial.X + 1 := by simp [toZ2]
private lemma toZ2_C (c : ℕ) : toZ2 (Polynomial.C c) = Polynomial.C (c : ZMod 2) := by
  simp [toZ2]
private lemma toZ2_add (p q : Polynomial ℕ) : toZ2 (p + q) = toZ2 p + toZ2 q := by
  simp [toZ2, Polynomial.add_comp]
private lemma toZ2_mul (p q : Polynomial ℕ) : toZ2 (p * q) = toZ2 p * toZ2 q := by
  simp [toZ2, Polynomial.mul_comp]
private lemma toZ2_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) :
    toZ2 (∑ i ∈ s, f i) = ∑ i ∈ s, toZ2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toZ2_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, toZ2_add, ih]

private lemma toZ2_coeff_zero (q : Polynomial ℕ) :
    (toZ2 q).coeff 0 = ((q.eval 1 : ℕ) : ZMod 2) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, toZ2, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, zero_add, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp

private lemma toZ2_geomPoly (q : Polynomial ℕ) : toZ2 (geomPoly q) = J (toZ2 q) := by
  have h := congrArg toZ2 (geomPoly_poly_ident q)
  simp only [toZ2_add, toZ2_mul, toZ2_X, toZ2_C] at h
  rw [← toZ2_coeff_zero q] at h
  have hcancel : Polynomial.X * toZ2 (geomPoly q) + Polynomial.C ((toZ2 q).coeff 0) =
      Polynomial.X * toZ2 q + toZ2 q := by
    have h1 : (Polynomial.X + 1) * toZ2 (geomPoly q) =
        Polynomial.X * toZ2 (geomPoly q) + toZ2 (geomPoly q) := by ring
    have h2 : (Polynomial.X + 1) * toZ2 q = Polynomial.X * toZ2 q + toZ2 q := by ring
    rw [h1, h2] at h
    exact add_right_cancel (b := toZ2 (geomPoly q)) (by linear_combination h)
  have hdiv : toZ2 q = Polynomial.X * (toZ2 q).divX + Polynomial.C ((toZ2 q).coeff 0) :=
    (Polynomial.X_mul_divX_add (toZ2 q)).symm
  have hX : Polynomial.X * toZ2 (geomPoly q) = Polynomial.X * (toZ2 q + (toZ2 q).divX) := by
    apply add_right_cancel (b := Polynomial.C ((toZ2 q).coeff 0))
    rw [hcancel]
    conv_lhs => rhs; rw [hdiv]
    ring
  exact mul_left_cancel₀ Polynomial.X_ne_zero hX

private lemma J_zero : J 0 = 0 := by simp [J]
private lemma J_one : J 1 = 1 := by simp [J]
private lemma J_add (p q : Polynomial (ZMod 2)) : J (p + q) = J p + J q := by
  simp only [J, Polynomial.divX_add]; ring
private lemma J_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod 2)) :
    J (∑ i ∈ s, f i) = ∑ i ∈ s, J (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [J_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, J_add, ih]
private lemma polyZ2_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext i
  simp [CharTwo.add_self_eq_zero]

private lemma J_C_mul (c : ZMod 2) (p : Polynomial (ZMod 2)) :
    J (Polynomial.C c * p) = Polynomial.C c * J p := by
  ext i
  simp [J, Polynomial.coeff_divX, mul_add]

private noncomputable def polyQ (n k : ℕ) : Polynomial (ZMod 2) := toZ2 (polyP n k)

private lemma polyQ_zero (k : ℕ) : polyQ 0 k = 1 := by
  simp [polyQ, polyP_zero, toZ2_one]

private lemma polyQ_succ_zero (n : ℕ) : polyQ (n + 1) 0 = 0 := by
  simp [polyQ, polyP_succ_zero, toZ2_zero]

private lemma polyQ_succ_succ (n k : ℕ) :
    polyQ (n + 1) (k + 1) = (Polynomial.X + 1) * (
      (∑ b ∈ range (k + 1), polyQ n (k - b)) +
      ∑ l ∈ Ico 1 (n + 1), ∑ b ∈ range (k + 1),
        polyQ l (b + 2) * J (polyQ (n - l) (k - b))) := by
  unfold polyQ
  rw [polyP_succ_succ, toZ2_mul, toZ2_X, toZ2_sum]
  congr 1
  have hsplit : ∀ b ∈ range (k + 1),
      toZ2 (∑ l ∈ range (n + 1), polyP l (b + 2) * auxPoly l (polyP (n - l) (k - b))) =
        toZ2 (polyP n (k - b)) +
        ∑ l ∈ Ico 1 (n + 1), toZ2 (polyP l (b + 2)) * J (toZ2 (polyP (n - l) (k - b))) := by
    intro b _
    rw [toZ2_sum, sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    congr 1
    · simp [polyP_zero, auxPoly]
    · refine sum_congr rfl fun l hl => ?_
      have hl0 : l ≠ 0 := by have := (mem_Ico.mp hl).1; omega
      simp [auxPoly, hl0, toZ2_mul, toZ2_geomPoly]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_comm]

-- ### Binomial identities over `ZMod 2`

private lemma hockey_stick (u M : ℕ) :
    ∑ c ∈ range (M + 1), c.choose u = (M + 1).choose (u + 1) := by
  induction M with
  | zero =>
    cases u with
    | zero => simp
    | succ u =>
      simp only [zero_add, range_one, sum_singleton]
      rw [Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (show 1 < u + 2 by omega)]
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (M + 1) u, add_comm]

private lemma upper_vandermonde (M : ℕ) : ∀ u v : ℕ,
    ∑ c ∈ range (M + 1), c.choose u * (M - c).choose v = (M + 1).choose (u + v + 1) := by
  induction M with
  | zero =>
    intro u v
    cases u with
    | zero =>
      cases v with
      | zero => simp
      | succ v => simp [Nat.choose_eq_zero_of_lt (show 1 < v + 2 by omega)]
    | succ u =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < u + 1 + v + 1 by omega)]
  | succ M ih =>
    intro u v
    cases v with
    | zero =>
      simpa [Nat.choose_zero_right] using hockey_stick u (M + 1)
    | succ v =>
      rw [sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hstep : ∀ c ∈ range (M + 1),
          c.choose u * (M + 1 - c).choose (v + 1) =
            c.choose u * (M - c).choose v + c.choose u * (M - c).choose (v + 1) := by
        intro c hc
        have hc' : c ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hc)
        rw [show M + 1 - c = (M - c) + 1 by omega, Nat.choose_succ_succ, mul_add]
      rw [sum_congr rfl hstep, sum_add_distrib, ih u v, ih u (v + 1)]
      rw [show u + (v + 1) + 1 = (u + v + 1) + 1 by omega,
        Nat.choose_succ_succ (M + 1) (u + v + 1)]

private lemma choose_add_two_zmod2 (k w : ℕ) (hw : 2 ≤ w) :
    (((k + 2).choose w : ℕ) : ZMod 2) =
      ((k.choose w : ℕ) : ZMod 2) + ((k.choose (w - 2) : ℕ) : ZMod 2) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 2 := ⟨w - 2, by omega⟩
  have h1 : (k + 2).choose (w' + 2) =
      k.choose (w' + 2) + 2 * k.choose (w' + 1) + k.choose w' := by
    rw [Nat.choose_succ_succ (k + 1) (w' + 1),
      Nat.choose_succ_succ k w', Nat.choose_succ_succ k (w' + 1)]
    ring
  rw [h1, show w' + 2 - 2 = w' by omega]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, add_zero]

private lemma master_binom (k u v : ℕ) (hu : 1 ≤ u) :
    ∑ b ∈ range (k + 1),
        (((b + 2).choose u : ℕ) : ZMod 2) * (((k - b).choose v : ℕ) : ZMod 2) =
      (((k + 1).choose (u + v + 1) : ℕ) : ZMod 2) +
      (((k + 1).choose (u + v - 1) : ℕ) : ZMod 2) +
      (if u = 1 then (((k + 1).choose v : ℕ) : ZMod 2) else 0) := by
  have huv := upper_vandermonde (k + 2) u v
  have hsplit : ∑ c ∈ range (k + 3), c.choose u * (k + 2 - c).choose v =
      (0 : ℕ).choose u * (k + 2).choose v + (1 : ℕ).choose u * (k + 1).choose v +
      ∑ b ∈ range (k + 1), (b + 2).choose u * (k - b).choose v := by
    rw [show k + 3 = 2 + (k + 1) by omega, sum_range_add]
    have h2 : ∑ i ∈ range 2, i.choose u * (k + 2 - i).choose v =
        (0 : ℕ).choose u * (k + 2).choose v + (1 : ℕ).choose u * (k + 1).choose v := by
      simp [sum_range_succ]
    rw [h2]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [show 2 + b = b + 2 by omega, show k + 2 - (b + 2) = k - b by omega]
  have h0 : (0 : ℕ).choose u = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have h1 : (1 : ℕ).choose u = if u = 1 then 1 else 0 := by
    cases u with
    | zero => omega
    | succ u =>
      cases u with
      | zero => simp
      | succ u => simp [Nat.choose_eq_zero_of_lt (show 1 < u + 2 by omega)]
  rw [h0, zero_mul, zero_add] at hsplit
  have hcast : (((k + 3).choose (u + v + 1) : ℕ) : ZMod 2) =
      (((1 : ℕ).choose u : ℕ) : ZMod 2) * (((k + 1).choose v : ℕ) : ZMod 2) +
      ∑ b ∈ range (k + 1),
        (((b + 2).choose u : ℕ) : ZMod 2) * (((k - b).choose v : ℕ) : ZMod 2) := by
    have hnat : (k + 3).choose (u + v + 1) =
        (1 : ℕ).choose u * (k + 1).choose v +
        ∑ b ∈ range (k + 1), (b + 2).choose u * (k - b).choose v := by
      rw [← hsplit, huv]
    rw [hnat]
    push_cast
    rfl
  have hpasc := choose_add_two_zmod2 (k + 1) (u + v + 1) (by omega)
  rw [show u + v + 1 - 2 = u + v - 1 by omega] at hpasc
  have hsub : ∑ b ∈ range (k + 1),
      (((b + 2).choose u : ℕ) : ZMod 2) * (((k - b).choose v : ℕ) : ZMod 2) =
      (((k + 3).choose (u + v + 1) : ℕ) : ZMod 2) +
      (((1 : ℕ).choose u : ℕ) : ZMod 2) * (((k + 1).choose v : ℕ) : ZMod 2) := by
    rw [hcast, add_comm ((((1 : ℕ).choose u : ℕ) : ZMod 2) * _), add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  rw [hsub, hpasc, h1]
  split_ifs <;> simp

-- ### Direct recursive construction of `E` and `D`

private noncomputable def E : ℕ → ℕ → Polynomial (ZMod 2)
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, t + 1 =>
    (Polynomial.X + 1) * (
      (if n = 0 ∧ t = 0 then 1 else 0) +
      E n (t + 2) +
      (∑ l : Fin n, if 1 ≤ l.val then
        ∑ u ∈ Ico 1 (t + 2), E l.val u * J (E (n - l.val) (t + 2 - u)) else 0) +
      (∑ l : Fin n, if 1 ≤ l.val then
        ∑ u ∈ Ico 1 t, E l.val u * J (E (n - l.val) (t - u)) else 0) +
      (∑ l : Fin n, if 1 ≤ l.val then
        E l.val 1 * J (E (n - l.val) (t + 1)) else 0))
termination_by n _ => n

private lemma sum_fin_ge_one (n : ℕ) (f : ℕ → Polynomial (ZMod 2)) :
    (∑ l : Fin n, if 1 ≤ l.val then f l.val else 0) = ∑ l ∈ Ico 1 n, f l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if 1 ≤ l then f l else 0) n]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    simp only [Nat.not_le_of_lt Nat.zero_lt_one, ite_false, zero_add]
    refine sum_congr rfl fun l hl => if_pos (mem_Ico.mp hl).1

private lemma E_zero_zero : E 0 0 = 1 := by simp [E]
private lemma E_zero_succ (t : ℕ) : E 0 (t + 1) = 0 := by simp [E]
private lemma E_succ_zero (n : ℕ) : E (n + 1) 0 = 0 := by simp [E]
private lemma E_succ_succ (n t : ℕ) :
    E (n + 1) (t + 1) = (Polynomial.X + 1) * (
      (if n = 0 ∧ t = 0 then 1 else 0) +
      E n (t + 2) +
      (∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 (t + 2), E l u * J (E (n - l) (t + 2 - u))) +
      (∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 t, E l u * J (E (n - l) (t - u))) +
      (∑ l ∈ Ico 1 n, E l 1 * J (E (n - l) (t + 1)))) := by
  rw [E,
    sum_fin_ge_one n (fun l => ∑ u ∈ Ico 1 (t + 2), E l u * J (E (n - l) (t + 2 - u))),
    sum_fin_ge_one n (fun l => ∑ u ∈ Ico 1 t, E l u * J (E (n - l) (t - u))),
    sum_fin_ge_one n (fun l => E l 1 * J (E (n - l) (t + 1)))]

private lemma E_eq_zero_of_lt (n : ℕ) : ∀ t : ℕ, n < t → E n t = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t h
    cases n with
    | zero =>
      cases t with
      | zero => omega
      | succ t => exact E_zero_succ t
    | succ n =>
      cases t with
      | zero => omega
      | succ t =>
        have hnt : n < t := by omega
        rw [E_succ_succ]
        have h1 : ¬ (n = 0 ∧ t = 0) := by omega
        have h2 : E n (t + 2) = 0 := ih n (by omega) (t + 2) (by omega)
        have h3 : ∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 (t + 2), E l u * J (E (n - l) (t + 2 - u)) = 0 := by
          refine sum_eq_zero fun l hl => sum_eq_zero fun u hu => ?_
          have hl' := mem_Ico.mp hl
          have hu' := mem_Ico.mp hu
          by_cases hlu : l < u
          · rw [ih l (by omega) u hlu, zero_mul]
          · rw [ih (n - l) (by omega) (t + 2 - u) (by omega), J_zero, mul_zero]
        have h4 : ∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 t, E l u * J (E (n - l) (t - u)) = 0 := by
          refine sum_eq_zero fun l hl => sum_eq_zero fun u hu => ?_
          have hl' := mem_Ico.mp hl
          have hu' := mem_Ico.mp hu
          by_cases hlu : l < u
          · rw [ih l (by omega) u hlu, zero_mul]
          · rw [ih (n - l) (by omega) (t - u) (by omega), J_zero, mul_zero]
        have h5 : ∑ l ∈ Ico 1 n, E l 1 * J (E (n - l) (t + 1)) = 0 := by
          refine sum_eq_zero fun l hl => ?_
          have hl' := mem_Ico.mp hl
          rw [ih (n - l) (by omega) (t + 1) (by omega), J_zero, mul_zero]
        simp [h1, h2, h3, h4, h5]

private lemma E_eq_zero_of_odd (n : ℕ) : ∀ t : ℕ, (n + t) % 2 = 1 → E n t = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t h
    cases n with
    | zero =>
      cases t with
      | zero => omega
      | succ t => exact E_zero_succ t
    | succ n =>
      cases t with
      | zero => exact E_succ_zero n
      | succ t =>
        have hnt : (n + t) % 2 = 1 := by omega
        rw [E_succ_succ]
        have h1 : ¬ (n = 0 ∧ t = 0) := by omega
        have h2 : E n (t + 2) = 0 := ih n (by omega) (t + 2) (by omega)
        have h3 : ∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 (t + 2), E l u * J (E (n - l) (t + 2 - u)) = 0 := by
          refine sum_eq_zero fun l hl => sum_eq_zero fun u hu => ?_
          have hl' := mem_Ico.mp hl
          have hu' := mem_Ico.mp hu
          by_cases hlu : (l + u) % 2 = 1
          · rw [ih l (by omega) u hlu, zero_mul]
          · rw [ih (n - l) (by omega) (t + 2 - u) (by omega), J_zero, mul_zero]
        have h4 : ∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 t, E l u * J (E (n - l) (t - u)) = 0 := by
          refine sum_eq_zero fun l hl => sum_eq_zero fun u hu => ?_
          have hl' := mem_Ico.mp hl
          have hu' := mem_Ico.mp hu
          by_cases hlu : (l + u) % 2 = 1
          · rw [ih l (by omega) u hlu, zero_mul]
          · rw [ih (n - l) (by omega) (t - u) (by omega), J_zero, mul_zero]
        have h5 : ∑ l ∈ Ico 1 n, E l 1 * J (E (n - l) (t + 1)) = 0 := by
          refine sum_eq_zero fun l hl => ?_
          have hl' := mem_Ico.mp hl
          by_cases hlu : (l + 1) % 2 = 1
          · rw [ih l (by omega) 1 hlu, zero_mul]
          · rw [ih (n - l) (by omega) (t + 1) (by omega), J_zero, mul_zero]
        simp [h1, h2, h3, h4, h5]

private lemma polyQ_eq_binom_E_step (n k : ℕ)
    (hIH : ∀ m ≤ n, ∀ j : ℕ,
      polyQ m j = ∑ u ∈ range (m + 1), Polynomial.C ((j.choose u : ℕ) : ZMod 2) * E m u) :
    polyQ (n + 1) (k + 1) =
      ∑ t ∈ range (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * E (n + 1) t := by
  rw [polyQ_succ_succ]
  -- Term A: `∑ b ∈ range (k+1), polyQ n (k - b)`
  have hA : ∑ b ∈ range (k + 1), polyQ n (k - b) =
      ∑ u ∈ range (n + 1), Polynomial.C (((k + 1).choose (u + 1) : ℕ) : ZMod 2) * E n u := by
    have h1 : ∑ b ∈ range (k + 1), polyQ n (k - b) = ∑ c ∈ range (k + 1), polyQ n c := by
      refine sum_bij (fun b _ => k - b) ?_ ?_ ?_ ?_
      · intro b hb; exact mem_range.mpr (by have := mem_range.mp hb; omega)
      · intro b1 hb1 b2 hb2 heq
        have := mem_range.mp hb1; have := mem_range.mp hb2; omega
      · intro c hc
        exact ⟨k - c, mem_range.mpr (by have := mem_range.mp hc; omega),
          by have := mem_range.mp hc; omega⟩
      · intro b _; rfl
    rw [h1]
    simp_rw [hIH n le_rfl]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← map_sum]
    congr 1
    rw [← Nat.cast_sum, hockey_stick]
  -- Term B: split `Ico 1 (n + 1)` into `l = n` (if `n ≥ 1`) and `l ∈ Ico 1 n`
  have hB_term (l : ℕ) (hl1 : 1 ≤ l) (hln : l ≤ n) :
      ∑ b ∈ range (k + 1), polyQ l (b + 2) * J (polyQ (n - l) (k - b)) =
      ∑ u ∈ Ico 1 (l + 1), ∑ v ∈ range (n - l + 1),
        (Polynomial.C (((k + 1).choose (u + v + 1) : ℕ) : ZMod 2) +
         Polynomial.C (((k + 1).choose (u + v - 1) : ℕ) : ZMod 2) +
         (if u = 1 then Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) else 0)) *
        (E l u * J (E (n - l) v)) := by
    have hEl0 : E l 0 = 0 := by cases l with | zero => omega | succ m => exact E_succ_zero m
    have hQl (j : ℕ) : polyQ l j =
        ∑ u ∈ Ico 1 (l + 1), Polynomial.C ((j.choose u : ℕ) : ZMod 2) * E l u := by
      rw [hIH l hln j, sum_range_eq_add_Ico _ (Nat.succ_pos l), hEl0, mul_zero, zero_add]
    have hJ (j : ℕ) : J (polyQ (n - l) j) =
        ∑ v ∈ range (n - l + 1),
          Polynomial.C ((j.choose v : ℕ) : ZMod 2) * J (E (n - l) v) := by
      rw [hIH (n - l) (by omega) j, J_sum]
      refine sum_congr rfl fun v _ => J_C_mul _ _
    simp_rw [hQl, hJ, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have hfactor : ∀ b ∈ range (k + 1),
        (Polynomial.C (((b + 2).choose u : ℕ) : ZMod 2) * E l u) *
          (Polynomial.C (((k - b).choose v : ℕ) : ZMod 2) * J (E (n - l) v)) =
        Polynomial.C ((((b + 2).choose u : ℕ) : ZMod 2) * (((k - b).choose v : ℕ) : ZMod 2)) *
          (E l u * J (E (n - l) v)) := by
      intro b _
      rw [map_mul]; ring
    rw [sum_congr rfl hfactor, ← sum_mul, ← map_sum, master_binom k u v (mem_Ico.mp hu).1]
    simp only [map_add]
    split_ifs <;> simp
  -- Combine Term A + l = n term
  have hAn : (∑ b ∈ range (k + 1), polyQ n (k - b)) +
      (if 1 ≤ n then ∑ b ∈ range (k + 1), polyQ n (b + 2) * J (polyQ 0 (k - b)) else 0) =
      ∑ t ∈ Ico 1 (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) *
        ((if n = 0 ∧ t = 1 then 1 else 0) + E n (t + 1)) := by
    cases n with
    | zero =>
      rw [hA]
      simp [E_zero_zero, E_zero_succ, show Ico 1 2 = {(1 : ℕ)} by decide]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [if_pos hm1, hA]
      have hBn := hB_term (m + 1) hm1 le_rfl
      rw [Nat.sub_self] at hBn
      rw [hBn]
      -- Simplify v ∈ range 1 (so v = 0, E 0 0 = 1, J 1 = 1)
      have hEn0 : E (m + 1) 0 = 0 := E_succ_zero m
      rw [sum_range_eq_add_Ico _ (Nat.succ_pos (m + 1)), hEn0, mul_zero, zero_add]
      have hsimp : ∑ u ∈ Ico 1 (m + 2), ∑ v ∈ range 1,
          (Polynomial.C ((((k + 1).choose (u + v + 1) : ℕ) : ZMod 2)) +
           Polynomial.C ((((k + 1).choose (u + v - 1) : ℕ) : ZMod 2)) +
           (if u = 1 then Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) else 0)) *
          (E (m + 1) u * J (E 0 v)) =
          ∑ u ∈ Ico 1 (m + 2),
            Polynomial.C (((k + 1).choose (u + 1) : ℕ) : ZMod 2) * E (m + 1) u +
          ∑ u ∈ Ico 2 (m + 2),
            Polynomial.C (((k + 1).choose (u - 1) : ℕ) : ZMod 2) * E (m + 1) u := by
        simp only [range_one, sum_singleton, add_zero, E_zero_zero, J_one, mul_one]
        have hterm_u : ∀ u ∈ Ico 1 (m + 2),
            (Polynomial.C (((k + 1).choose (u + 1) : ℕ) : ZMod 2) +
             Polynomial.C (((k + 1).choose (u - 1) : ℕ) : ZMod 2) +
             (if u = 1 then Polynomial.C (((k + 1).choose 0 : ℕ) : ZMod 2) else 0)) *
              E (m + 1) u =
            Polynomial.C (((k + 1).choose (u + 1) : ℕ) : ZMod 2) * E (m + 1) u +
            (if u = 1 then 0 else
              Polynomial.C (((k + 1).choose (u - 1) : ℕ) : ZMod 2) * E (m + 1) u) := by
          intro u _
          split_ifs with hu1
          · subst hu1
            simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, map_one, add_zero]
            rw [add_assoc, polyZ2_add_self, add_zero]
          · simp [add_mul]
        rw [sum_congr rfl hterm_u, sum_add_distrib]
        congr 1
        rw [show Ico 1 (m + 2) = insert 1 (Ico 2 (m + 2)) by
          ext x; simp only [mem_insert, mem_Ico]; omega]
        rw [sum_insert (by simp)]
        simp only [ite_true, zero_add]
        refine sum_congr rfl fun u hu => ?_
        have hu' : u ≠ 1 := by have := (mem_Ico.mp hu).1; omega
        simp [hu']
      rw [hsimp, ← add_assoc, polyZ2_add_self, zero_add]
      -- Reindex u ∈ Ico 2 (m + 2) to t = u - 1 ∈ Ico 1 (m + 1) and pad with E (m+1) (m+2) = 0
      have hpad : ∑ t ∈ Ico 1 (m + 3),
          Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) *
            ((if m + 1 = 0 ∧ t = 1 then 1 else 0) + E (m + 1) (t + 1)) =
          ∑ t ∈ Ico 1 (m + 1),
            Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * E (m + 1) (t + 1) := by
        have hEq : ∑ t ∈ Ico 1 (m + 3),
            Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) *
              ((if m + 1 = 0 ∧ t = 1 then 1 else 0) + E (m + 1) (t + 1)) =
            ∑ t ∈ Ico 1 (m + 3),
              Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * E (m + 1) (t + 1) := by
          refine sum_congr rfl fun t _ => by simp
        rw [hEq]
        symm
        refine sum_subset (Ico_subset_Ico_right (by omega)) fun t ht htnot => ?_
        have h1 := mem_Ico.mp ht
        have h2 : m + 1 ≤ t := by
          by_contra hlt; push Not at hlt
          exact htnot (mem_Ico.mpr ⟨h1.1, hlt⟩)
        rw [E_eq_zero_of_lt (m + 1) (t + 1) (by omega), mul_zero]
      rw [hpad]
      refine sum_bij (fun u _ => u - 1) ?_ ?_ ?_ ?_
      · intro u hu; have := mem_Ico.mp hu; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro u1 hu1 u2 hu2 heq
        have := mem_Ico.mp hu1; have := mem_Ico.mp hu2; omega
      · intro t ht
        have := mem_Ico.mp ht
        exact ⟨t + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu
        have := mem_Ico.mp hu
        rw [show u - 1 + 1 = u by omega]
  -- Now rewrite the `Ico 1 (n + 1)` sum by splitting off `l = n` (when `1 ≤ n`)
  have hsplitIco : ∑ l ∈ Ico 1 (n + 1), ∑ b ∈ range (k + 1),
      polyQ l (b + 2) * J (polyQ (n - l) (k - b)) =
      (if 1 ≤ n then ∑ b ∈ range (k + 1), polyQ n (b + 2) * J (polyQ 0 (k - b)) else 0) +
      ∑ l ∈ Ico 1 n, ∑ b ∈ range (k + 1),
        polyQ l (b + 2) * J (polyQ (n - l) (k - b)) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [if_pos (by omega : 1 ≤ m + 1), sum_Ico_succ_top (by omega : 1 ≤ m + 1),
        Nat.sub_self, add_comm]
  -- Now collect the `l ∈ Ico 1 n` terms by coefficient of `C ((k + 1).choose t)`
  have hMid : ∑ l ∈ Ico 1 n, ∑ b ∈ range (k + 1),
      polyQ l (b + 2) * J (polyQ (n - l) (k - b)) =
      ∑ t ∈ Ico 1 (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * (
        (∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 (t + 1), E l u * J (E (n - l) (t + 1 - u))) +
        (∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 (t - 1), E l u * J (E (n - l) (t - 1 - u))) +
        (∑ l ∈ Ico 1 n, E l 1 * J (E (n - l) t))) := by
    have hterm_l : ∀ l ∈ Ico 1 n,
        ∑ b ∈ range (k + 1), polyQ l (b + 2) * J (polyQ (n - l) (k - b)) =
        ∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
          (Polynomial.C (((k + 1).choose (u + v + 1) : ℕ) : ZMod 2) +
           Polynomial.C (((k + 1).choose (u + v - 1) : ℕ) : ZMod 2) +
           (if u = 1 then Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) else 0)) *
          (E l u * J (E (n - l) v)) := by
      intro l hl
      have hl' := mem_Ico.mp hl
      rw [hB_term l hl'.1 (by omega)]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_range_eq_add_Ico _ (Nat.succ_pos (n - l))]
      have hEnl0 : E (n - l) 0 = 0 := by
        obtain ⟨d, hd⟩ : ∃ d, n - l = d + 1 := ⟨n - l - 1, by omega⟩
        rw [hd]; exact E_succ_zero d
      rw [hEnl0, J_zero, mul_zero, mul_zero, zero_add]
    rw [sum_congr rfl hterm_l]
    -- Split into the 3 parts (u+v-1, u+v+1, u=1)
    have h3split : ∀ l ∈ Ico 1 n,
        ∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
          (Polynomial.C (((k + 1).choose (u + v + 1) : ℕ) : ZMod 2) +
           Polynomial.C (((k + 1).choose (u + v - 1) : ℕ) : ZMod 2) +
           (if u = 1 then Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) else 0)) *
          (E l u * J (E (n - l) v)) =
        (∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
          Polynomial.C (((k + 1).choose (u + v - 1) : ℕ) : ZMod 2) * (E l u * J (E (n - l) v))) +
        (∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
          Polynomial.C (((k + 1).choose (u + v + 1) : ℕ) : ZMod 2) * (E l u * J (E (n - l) v))) +
        (∑ v ∈ Ico 1 (n - l + 1),
          Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) * (E l 1 * J (E (n - l) v))) := by
      intro l hl
      have hl' := mem_Ico.mp hl
      simp only [add_mul, sum_add_distrib]
      have h3 : ∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
          (if u = 1 then Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) else 0) *
            (E l u * J (E (n - l) v)) =
          ∑ v ∈ Ico 1 (n - l + 1),
            Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) * (E l 1 * J (E (n - l) v)) := by
        rw [show Ico 1 (l + 1) = insert 1 (Ico 2 (l + 1)) by
          ext x; simp only [mem_insert, mem_Ico]; omega]
        rw [sum_insert (by simp)]
        have hrest : ∑ u ∈ Ico 2 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
            (if u = 1 then Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) else 0) *
              (E l u * J (E (n - l) v)) = 0 := by
          refine sum_eq_zero fun u hu => sum_eq_zero fun v _ => ?_
          have : u ≠ 1 := by have := (mem_Ico.mp hu).1; omega
          simp [this]
        rw [hrest, add_zero]
        simp
      rw [h3]
      abel
    rw [sum_congr rfl h3split, sum_add_distrib, sum_add_distrib]
    simp only [mul_add, sum_add_distrib]
    congr 1
    · congr 1
      · -- Part 1: `t = u + v - 1`
        have hP1 (l : ℕ) (hl : l ∈ Ico 1 n) :
            ∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
              Polynomial.C (((k + 1).choose (u + v - 1) : ℕ) : ZMod 2) *
                (E l u * J (E (n - l) v)) =
            ∑ t ∈ Ico 1 (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) *
              ∑ u ∈ Ico 1 (t + 1), E l u * J (E (n - l) (t + 1 - u)) := by
          have hl' := mem_Ico.mp hl
          simp_rw [mul_sum]
          rw [← sum_product', sum_sigma']
          have hfilt :
              ∑ q ∈ (Ico 1 (n + 2)).sigma (fun t => Ico 1 (t + 1)),
                Polynomial.C (((k + 1).choose q.1 : ℕ) : ZMod 2) *
                  (E l q.2 * J (E (n - l) (q.1 + 1 - q.2))) =
              ∑ q ∈ ((Ico 1 (n + 2)).sigma (fun t => Ico 1 (t + 1))).filter
                  (fun q => q.2 ≤ l ∧ q.1 + 1 - q.2 ≤ n - l),
                Polynomial.C (((k + 1).choose q.1 : ℕ) : ZMod 2) *
                  (E l q.2 * J (E (n - l) (q.1 + 1 - q.2))) := by
            symm
            refine sum_subset (filter_subset _ _) fun q hq hqnot => ?_
            have hnot : ¬ (q.2 ≤ l ∧ q.1 + 1 - q.2 ≤ n - l) := fun h =>
              hqnot (mem_filter.mpr ⟨hq, h⟩)
            by_cases h1 : q.2 ≤ l
            · have h2 : n - l < q.1 + 1 - q.2 := by omega
              rw [E_eq_zero_of_lt (n - l) _ h2, J_zero, mul_zero, mul_zero]
            · rw [E_eq_zero_of_lt l q.2 (by omega), zero_mul, mul_zero]
          rw [hfilt]
          refine sum_nbij'
            (fun p => ⟨p.1 + p.2 - 1, p.1⟩)
            (fun q => (q.2, q.1 + 1 - q.2))
            ?_ ?_ ?_ ?_ ?_
          · intro p hp
            rcases p with ⟨u, v⟩
            rcases mem_product.mp hp with ⟨hu, hv⟩
            have hu' := mem_Ico.mp hu; have hv' := mem_Ico.mp hv
            dsimp at hu' hv' ⊢
            refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
              mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
          · intro q hq
            rcases mem_filter.mp hq with ⟨hq', hle1, hle2⟩
            rcases mem_sigma.mp hq' with ⟨ht, hu⟩
            have ht' := mem_Ico.mp ht; have hu' := mem_Ico.mp hu
            exact mem_product.mpr ⟨mem_Ico.mpr ⟨hu'.1, by omega⟩,
              mem_Ico.mpr ⟨by omega, by omega⟩⟩
          · intro p hp
            rcases mem_product.mp hp with ⟨hu, hv⟩
            have hu' := mem_Ico.mp hu; have hv' := mem_Ico.mp hv
            ext
            · rfl
            · dsimp; omega
          · intro q hq
            rcases mem_filter.mp hq with ⟨hq', _, _⟩
            rcases mem_sigma.mp hq' with ⟨_, hu⟩
            have hu' := mem_Ico.mp hu
            rcases q with ⟨q1, q2⟩
            dsimp at hu' ⊢
            congr 1; omega
          · intro p hp
            rcases mem_product.mp hp with ⟨hu, hv⟩
            have hu' := mem_Ico.mp hu; have hv' := mem_Ico.mp hv
            dsimp
            rw [show p.1 + p.2 - 1 + 1 - p.1 = p.2 by omega]
        rw [sum_congr rfl hP1, sum_comm]
        refine sum_congr rfl fun t _ => by rw [mul_sum]
      · -- Part 2: `t = u + v + 1`
        have hP2 (l : ℕ) (hl : l ∈ Ico 1 n) :
            ∑ u ∈ Ico 1 (l + 1), ∑ v ∈ Ico 1 (n - l + 1),
              Polynomial.C (((k + 1).choose (u + v + 1) : ℕ) : ZMod 2) *
                (E l u * J (E (n - l) v)) =
            ∑ t ∈ Ico 1 (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) *
              ∑ u ∈ Ico 1 (t - 1), E l u * J (E (n - l) (t - 1 - u)) := by
          have hl' := mem_Ico.mp hl
          simp_rw [mul_sum]
          rw [← sum_product', sum_sigma']
          have hfilt :
              ∑ q ∈ (Ico 1 (n + 2)).sigma (fun t => Ico 1 (t - 1)),
                Polynomial.C (((k + 1).choose q.1 : ℕ) : ZMod 2) *
                  (E l q.2 * J (E (n - l) (q.1 - 1 - q.2))) =
              ∑ q ∈ ((Ico 1 (n + 2)).sigma (fun t => Ico 1 (t - 1))).filter
                  (fun q => q.2 ≤ l ∧ q.1 - 1 - q.2 ≤ n - l),
                Polynomial.C (((k + 1).choose q.1 : ℕ) : ZMod 2) *
                  (E l q.2 * J (E (n - l) (q.1 - 1 - q.2))) := by
            symm
            refine sum_subset (filter_subset _ _) fun q hq hqnot => ?_
            have hnot : ¬ (q.2 ≤ l ∧ q.1 - 1 - q.2 ≤ n - l) := fun h =>
              hqnot (mem_filter.mpr ⟨hq, h⟩)
            by_cases h1 : q.2 ≤ l
            · have h2 : n - l < q.1 - 1 - q.2 := by omega
              rw [E_eq_zero_of_lt (n - l) _ h2, J_zero, mul_zero, mul_zero]
            · rw [E_eq_zero_of_lt l q.2 (by omega), zero_mul, mul_zero]
          rw [hfilt]
          refine sum_nbij'
            (fun p => ⟨p.1 + p.2 + 1, p.1⟩)
            (fun q => (q.2, q.1 - 1 - q.2))
            ?_ ?_ ?_ ?_ ?_
          · intro p hp
            rcases p with ⟨u, v⟩
            rcases mem_product.mp hp with ⟨hu, hv⟩
            have hu' := mem_Ico.mp hu; have hv' := mem_Ico.mp hv
            dsimp at hu' hv' ⊢
            refine mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
              mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
          · intro q hq
            rcases mem_filter.mp hq with ⟨hq', hle1, hle2⟩
            rcases mem_sigma.mp hq' with ⟨ht, hu⟩
            have ht' := mem_Ico.mp ht; have hu' := mem_Ico.mp hu
            exact mem_product.mpr ⟨mem_Ico.mpr ⟨hu'.1, by omega⟩,
              mem_Ico.mpr ⟨by omega, by omega⟩⟩
          · intro p hp
            rcases mem_product.mp hp with ⟨hu, hv⟩
            have hu' := mem_Ico.mp hu; have hv' := mem_Ico.mp hv
            ext
            · rfl
            · dsimp; omega
          · intro q hq
            rcases mem_filter.mp hq with ⟨hq', _, _⟩
            rcases mem_sigma.mp hq' with ⟨_, hu⟩
            have hu' := mem_Ico.mp hu
            rcases q with ⟨q1, q2⟩
            dsimp at hu' ⊢
            congr 1; omega
          · intro p hp
            rcases mem_product.mp hp with ⟨hu, hv⟩
            have hu' := mem_Ico.mp hu; have hv' := mem_Ico.mp hv
            dsimp
            rw [show p.1 + p.2 - p.1 = p.2 by omega]
        rw [sum_congr rfl hP2, sum_comm]
        refine sum_congr rfl fun t _ => by rw [mul_sum]
    · -- Part 3: `t = v`
      have hP3 (l : ℕ) (hl : l ∈ Ico 1 n) :
          ∑ v ∈ Ico 1 (n - l + 1),
            Polynomial.C (((k + 1).choose v : ℕ) : ZMod 2) * (E l 1 * J (E (n - l) v)) =
          ∑ t ∈ Ico 1 (n + 2),
            Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * (E l 1 * J (E (n - l) t)) := by
        have hl' := mem_Ico.mp hl
        refine sum_subset (Ico_subset_Ico_right (by omega)) fun t ht htnot => ?_
        have ht' := mem_Ico.mp ht
        have hgt : n - l < t := by
          by_contra hle; push Not at hle
          exact htnot (mem_Ico.mpr ⟨ht'.1, by omega⟩)
        rw [E_eq_zero_of_lt (n - l) t hgt, J_zero, mul_zero, mul_zero]
      rw [sum_congr rfl hP3, sum_comm]
      refine sum_congr rfl fun t _ => by rw [mul_sum]
  -- Final assembly
  rw [hsplitIco, ← add_assoc, hAn, hMid, ← sum_add_distrib, mul_sum]
  have hRHS : ∑ t ∈ range (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * E (n + 1) t =
      ∑ t ∈ Ico 1 (n + 2), Polynomial.C (((k + 1).choose t : ℕ) : ZMod 2) * E (n + 1) t := by
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos (n + 1))]
    simp [E_succ_zero]
  rw [hRHS]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := (mem_Ico.mp ht).1; omega⟩
  rw [E_succ_succ]
  have hzero : (n = 0 ∧ t' + 1 = 1) ↔ (n = 0 ∧ t' = 0) := by omega
  simp only [hzero, show t' + 1 - 1 = t' by omega, show t' + 1 + 1 = t' + 2 by omega]
  ring

private lemma polyQ_eq_binom_E (n : ℕ) : ∀ k : ℕ,
    polyQ n k = ∑ t ∈ range (n + 1), Polynomial.C ((k.choose t : ℕ) : ZMod 2) * E n t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero => simp [polyQ_zero, E_zero_zero]
    | succ n =>
      cases k with
      | zero =>
        rw [polyQ_succ_zero]
        symm
        refine sum_eq_zero fun t _ => ?_
        cases t with
        | zero => simp [E_succ_zero]
        | succ t => simp [Nat.choose_zero_succ]
      | succ k =>
        exact polyQ_eq_binom_E_step n k (fun m hm j => ih m (by omega) j)

private noncomputable def D (a t : ℕ) : Polynomial (ZMod 2) :=
  if t ≤ 2 * a then E (2 * a - t) t else 0

private lemma D_eq_zero_of_lt (a t : ℕ) (h : a < t) : D a t = 0 := by
  unfold D
  split_ifs with hle
  · exact E_eq_zero_of_lt (2 * a - t) t (by omega)
  · rfl

private lemma sum_E_eq_sum_D (n A i j : ℕ) (hsum : n + i + j = 2 * A)
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ∑ l ∈ Ico 1 n, E l i * J (E (n - l) j) =
      ∑ b ∈ Ico 1 A, D b i * J (D (A - b) j) := by
  have hL : ∑ l ∈ Ico 1 n, E l i * J (E (n - l) j) =
      ∑ l ∈ (Ico 1 n).filter (fun l => i ≤ l ∧ j ≤ n - l ∧ (l + i) % 2 = 0),
        E l i * J (E (n - l) j) := by
    symm
    refine sum_subset (filter_subset _ _) fun l hl hlnot => ?_
    have hnot : ¬ (i ≤ l ∧ j ≤ n - l ∧ (l + i) % 2 = 0) := fun h =>
      hlnot (mem_filter.mpr ⟨hl, h⟩)
    by_cases h1 : i ≤ l
    · by_cases h2 : j ≤ n - l
      · have h3 : (l + i) % 2 = 1 := by omega
        rw [E_eq_zero_of_odd l i h3, zero_mul]
      · rw [E_eq_zero_of_lt (n - l) j (by omega), J_zero, mul_zero]
    · rw [E_eq_zero_of_lt l i (by omega), zero_mul]
  have hR : ∑ b ∈ Ico 1 A, D b i * J (D (A - b) j) =
      ∑ b ∈ (Ico 1 A).filter (fun b => i ≤ b ∧ j ≤ A - b),
        D b i * J (D (A - b) j) := by
    symm
    refine sum_subset (filter_subset _ _) fun b hb hbnot => ?_
    have hnot : ¬ (i ≤ b ∧ j ≤ A - b) := fun h => hbnot (mem_filter.mpr ⟨hb, h⟩)
    by_cases h1 : i ≤ b
    · rw [D_eq_zero_of_lt (A - b) j (by omega), J_zero, mul_zero]
    · rw [D_eq_zero_of_lt b i (by omega), zero_mul]
  rw [hL, hR]
  refine sum_nbij' (fun l => (l + i) / 2) (fun b => 2 * b - i) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rcases mem_filter.mp hl with ⟨hl', h1, h2, h3⟩
    have := mem_Ico.mp hl'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · intro b hb
    rcases mem_filter.mp hb with ⟨hb', h1, h2⟩
    have := mem_Ico.mp hb'
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
  · intro l hl
    rcases mem_filter.mp hl with ⟨_, h1, _, h3⟩
    omega
  · intro b hb
    rcases mem_filter.mp hb with ⟨_, h1, _⟩
    omega
  · intro l hl
    rcases mem_filter.mp hl with ⟨hl', h1, h2, h3⟩
    have := mem_Ico.mp hl'
    unfold D
    rw [if_pos (by omega), if_pos (by omega),
      show 2 * ((l + i) / 2) - i = l by omega,
      show 2 * (A - (l + i) / 2) - j = n - l by omega]

private lemma D_rec (a t : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t) :
    D a t = (Polynomial.X + 1) * ((if a = 1 ∧ t = 1 then 1 else 0) +
      D a (t + 1) +
      (∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 (t + 1), D b i * J (D (a - b) (t + 1 - i))) +
      (∑ b ∈ Ico 1 (a - 1), ∑ i ∈ Ico 1 (t - 1), D b i * J (D (a - 1 - b) (t - 1 - i))) +
      ∑ b ∈ Ico 1 a, D b 1 * J (D (a - b) t)) := by
  by_cases hlt : a < t
  · rw [D_eq_zero_of_lt a t hlt]
    have h1 : ¬ (a = 1 ∧ t = 1) := by omega
    have h2 : D a (t + 1) = 0 := D_eq_zero_of_lt a (t + 1) (by omega)
    have h3 : ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 (t + 1), D b i * J (D (a - b) (t + 1 - i)) = 0 := by
      refine sum_eq_zero fun b hb => sum_eq_zero fun i hi => ?_
      have hb' := mem_Ico.mp hb; have hi' := mem_Ico.mp hi
      by_cases hbi : b < i
      · rw [D_eq_zero_of_lt b i hbi, zero_mul]
      · rw [D_eq_zero_of_lt (a - b) (t + 1 - i) (by omega), J_zero, mul_zero]
    have h4 : ∑ b ∈ Ico 1 (a - 1), ∑ i ∈ Ico 1 (t - 1),
        D b i * J (D (a - 1 - b) (t - 1 - i)) = 0 := by
      refine sum_eq_zero fun b hb => sum_eq_zero fun i hi => ?_
      have hb' := mem_Ico.mp hb; have hi' := mem_Ico.mp hi
      by_cases hbi : b < i
      · rw [D_eq_zero_of_lt b i hbi, zero_mul]
      · rw [D_eq_zero_of_lt (a - 1 - b) (t - 1 - i) (by omega), J_zero, mul_zero]
    have h5 : ∑ b ∈ Ico 1 a, D b 1 * J (D (a - b) t) = 0 := by
      refine sum_eq_zero fun b hb => ?_
      have hb' := mem_Ico.mp hb
      rw [D_eq_zero_of_lt (a - b) t (by omega), J_zero, mul_zero]
    simp [h1, h2, h3, h4, h5]
  · push Not at hlt
    let n := 2 * a - t - 1
    let t' := t - 1
    have hn1 : 2 * a - t = n + 1 := by omega
    have ht1 : t = t' + 1 := by omega
    have hLHS : D a t = E (n + 1) (t' + 1) := by
      unfold D; rw [if_pos (by omega), hn1, ht1]
    rw [hLHS, E_succ_succ]
    congr 1
    have hzero : (n = 0 ∧ t' = 0) ↔ (a = 1 ∧ t = 1) := by omega
    have hnext : E n (t' + 2) = D a (t + 1) := by
      unfold D; rw [if_pos (by omega)]
      congr 1; omega
    have hS1 : ∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 (t' + 2), E l u * J (E (n - l) (t' + 2 - u)) =
        ∑ b ∈ Ico 1 a, ∑ i ∈ Ico 1 (t + 1), D b i * J (D (a - b) (t + 1 - i)) := by
      rw [show t' + 2 = t + 1 by omega, sum_comm]
      nth_rw 2 [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Ico.mp hi
      exact sum_E_eq_sum_D n a i (t + 1 - i) (by omega) hi'.1 (by omega)
    have hS2 : ∑ l ∈ Ico 1 n, ∑ u ∈ Ico 1 t', E l u * J (E (n - l) (t' - u)) =
        ∑ b ∈ Ico 1 (a - 1), ∑ i ∈ Ico 1 (t - 1), D b i * J (D (a - 1 - b) (t - 1 - i)) := by
      rw [show t' = t - 1 by omega, sum_comm]
      nth_rw 2 [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Ico.mp hi
      exact sum_E_eq_sum_D n (a - 1) i (t - 1 - i) (by omega) hi'.1 (by omega)
    have hS3 : ∑ l ∈ Ico 1 n, E l 1 * J (E (n - l) (t' + 1)) =
        ∑ b ∈ Ico 1 a, D b 1 * J (D (a - b) t) := by
      rw [← ht1]
      exact sum_E_eq_sum_D n a 1 t (by omega) le_rfl ht
    simp only [hzero, hnext, hS1, hS2, hS3]

private lemma polyQ_small_3 (m : ℕ) (hm : 1 ≤ m) :
    polyQ (2 * m - 1) 3 = D m 1 + D (m + 1) 3 := by
  rw [polyQ_eq_binom_E]
  have hrange : ∑ t ∈ range (2 * m - 1 + 1),
      Polynomial.C ((Nat.choose 3 t : ℕ) : ZMod 2) * E (2 * m - 1) t =
      ∑ t ∈ range 4, Polynomial.C ((Nat.choose 3 t : ℕ) : ZMod 2) * E (2 * m - 1) t := by
    by_cases hm2 : 2 ≤ m
    · symm
      refine sum_subset (range_mono (by omega)) fun t ht htnot => ?_
      have hge : 4 ≤ t := by
        have := mem_range.mp ht; by_contra hlt; push Not at hlt
        exact htnot (mem_range.mpr hlt)
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · obtain rfl : m = 1 := by omega
      refine sum_subset (range_mono (by decide)) fun t ht htnot => ?_
      have hge : 2 ≤ t := by
        have := mem_range.mp ht; by_contra hlt; push Not at hlt
        exact htnot (mem_range.mpr hlt)
      rw [E_eq_zero_of_lt 1 t (by omega), mul_zero]
  rw [hrange]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  have hE0 : E (2 * m - 1) 0 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * m - 1 = k + 1 := ⟨2 * m - 2, by omega⟩
    rw [hk]; exact E_succ_zero k
  have hE2 : E (2 * m - 1) 2 = 0 := E_eq_zero_of_odd (2 * m - 1) 2 (by omega)
  have hD1 : E (2 * m - 1) 1 = D m 1 := by
    unfold D; rw [if_pos (by omega)]
  have hD3 : E (2 * m - 1) 3 = D (m + 1) 3 := by
    unfold D
    rw [if_pos (by omega), show 2 * (m + 1) - 3 = 2 * m - 1 by omega]
  have hc31 : ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 := by decide
  have hc33 : ((Nat.choose 3 3 : ℕ) : ZMod 2) = 1 := by decide
  rw [hE0, hE2, hD1, hD3, hc31, hc33]
  simp

private lemma polyQ_small_1 (m : ℕ) (hm : 1 ≤ m) :
    polyQ (2 * m - 1) 1 = D m 1 := by
  rw [polyQ_eq_binom_E]
  have hrange : ∑ t ∈ range (2 * m - 1 + 1),
      Polynomial.C ((Nat.choose 1 t : ℕ) : ZMod 2) * E (2 * m - 1) t =
      ∑ t ∈ range 2, Polynomial.C ((Nat.choose 1 t : ℕ) : ZMod 2) * E (2 * m - 1) t := by
    symm
    refine sum_subset (range_mono (by omega)) fun t ht htnot => ?_
    have hge : 2 ≤ t := by
      have := mem_range.mp ht; by_contra hlt; push Not at hlt
      exact htnot (mem_range.mpr hlt)
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hrange]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  have hE0 : E (2 * m - 1) 0 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * m - 1 = k + 1 := ⟨2 * m - 2, by omega⟩
    rw [hk]; exact E_succ_zero k
  have hD1 : E (2 * m - 1) 1 = D m 1 := by
    unfold D; rw [if_pos (by omega)]
  have hc11 : ((Nat.choose 1 1 : ℕ) : ZMod 2) = 1 := by decide
  rw [hE0, hD1, hc11]
  simp

private lemma polyQ_small_2 (m : ℕ) (hm : 1 ≤ m) :
    polyQ (2 * m) 2 = D (m + 1) 2 := by
  rw [polyQ_eq_binom_E]
  have hrange : ∑ t ∈ range (2 * m + 1),
      Polynomial.C ((Nat.choose 2 t : ℕ) : ZMod 2) * E (2 * m) t =
      ∑ t ∈ range 3, Polynomial.C ((Nat.choose 2 t : ℕ) : ZMod 2) * E (2 * m) t := by
    symm
    refine sum_subset (range_mono (by omega)) fun t ht htnot => ?_
    have hge : 3 ≤ t := by
      have := mem_range.mp ht; by_contra hlt; push Not at hlt
      exact htnot (mem_range.mpr hlt)
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hrange]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  have hE0 : E (2 * m) 0 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
    rw [hk]; exact E_succ_zero k
  have hD2 : E (2 * m) 2 = D (m + 1) 2 := by
    unfold D; rw [if_pos (by omega), show 2 * (m + 1) - 2 = 2 * m by omega]
  have hc1 : ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 := by decide
  have hc2 : ((Nat.choose 2 2 : ℕ) : ZMod 2) = 1 := by decide
  rw [hE0, hD2, hc1, hc2]
  simp

theorem main_proof : OMA.R_oeis_a324918_R1_H2_R1.H1 := by
  refine ⟨D, D_eq_zero_of_lt, D_rec, fun N m hm hN => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((pktRows N (2 * m - 1) (2 * m - 1) 3 % (pktB N - 1) : ℕ) : ZMod 2) = _
    rw [packedAt_eq N (2 * m - 1) 3 (by omega), ← toZ2_coeff_zero]
    change (polyQ (2 * m - 1) 3).coeff 0 = _
    rw [polyQ_small_3 m hm, Polynomial.coeff_add]
  · change ((pktRows N (2 * m - 1) (2 * m - 1) 1 % (pktB N - 1) : ℕ) : ZMod 2) = _
    rw [packedAt_eq N (2 * m - 1) 1 (by omega), ← toZ2_coeff_zero]
    change (polyQ (2 * m - 1) 1).coeff 0 = _
    rw [polyQ_small_1 m hm]
  · change (((pktRows N (2 * m - 1) (2 * m - 1) 1 +
        pktRows N (2 * m - 1) (2 * m - 1) 1 / (pktB N - 1)) % (pktB N - 1) : ℕ) : ZMod 2) = _
    rw [geomAt_eq N (2 * m - 1) 1 (by omega), ← toZ2_coeff_zero, toZ2_geomPoly]
    change (J (polyQ (2 * m - 1) 1)).coeff 0 = _
    rw [polyQ_small_1 m hm]; rfl
  · change ((pktRows N (2 * m) (2 * m) 2 % (pktB N - 1) : ℕ) : ZMod 2) = _
    rw [packedAt_eq N (2 * m) 2 (by omega), ← toZ2_coeff_zero]
    change (polyQ (2 * m) 2).coeff 0 = _
    rw [polyQ_small_2 m hm]

end OMA.P_oeis_a324918_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a324918_R1_H2_R1.H1 :=
  OMA.P_oeis_a324918_R1_H2_R1_H1.main_proof
